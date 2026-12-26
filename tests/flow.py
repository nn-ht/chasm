"""Differential tests with mutable state live across input-dependent loops."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

from check import ROOT, TARGETS, run
from stress import evaluate

DATA = (b"\1\2\3", b"abc\0\0\xff\n", bytes(range(256))*2, random.Random(1999).randbytes(1403))


def flow(seed, count):
    rng = random.Random(92103 + seed)
    code = ["read a", "read b", "read c", "pair p a b", "pair q b c", "mov t p",
            "push c", "cycle:", "read x", "beq x eof exit"]
    for i in range(count):
        dst, src, ptr = rng.choice("abc"), rng.choice("abcx"), rng.choice("pqt")
        label, op = f"done{i}", rng.randrange(9)
        guard = rng.choice([f"beq {src} {rng.randrange(256)}", "bump f", "jbit g", "bump h"])
        if op < 4:
            code.append(f"{guard} {label}")
        if op == 0:
            code += ["flip g", "mov t " + rng.choice("pq")]
        else:
            code += [None, [f"mov {dst} {src}"], [f"push {src}", f"pop {dst}"],
                     [f"write {src}"], [f"setright {ptr} {src}"], [f"setleft {ptr} {src}"],
                     [f"cdr {dst} {ptr}"], [f"car {dst} {ptr}"],
                     [f"swap {dst} {'x' if src == dst else src}"]][op]
        if op < 4:
            code.append(label + ":")
    return code + ["setright t x", "car v p", "cdr w q", "write v", "write w", "write a",
                   "write b", "write c", "jmp cycle", "exit:", "pop d", "write d", "halt"]


def branches(count, extra=0):
    rng = random.Random(254)
    code = ["loop:", "read a", "beq a eof exit", "read b"]
    for i in range(count):
        test = rng.choice([f"bump f{i%5}", f"jbit f{i%5}", f"beq a {rng.randrange(256)}"])
        body = rng.choice(["write a", "write b", f"flip f{rng.randrange(5)}"])
        code += [f"{test} c{i}", body, f"c{i}:"]
    rng.seed(800)
    code += ["write " + rng.choice("ab") for _ in range(extra)]
    return code + ["jmp loop", "exit:", "halt"]


def programs():
    yield "swap", ["read x", "read y", "push y", "loop:", "read c", "beq c eof done", "swap x c",
                       "write x", "jmp loop", "done:", "pop q", "write q", "halt"], TARGETS, DATA
    yield "stack", ["mov p N", "loop:", "read c", "beq c eof end", "beq c 0 pop", "push c",
                       "pair p c p", "jmp loop", "pop:", "null K loop", "pop d", "write d",
                       "jmp loop", "end:", "null p fin", "car b p", "write b", "cdr p p", "jmp end",
                       "fin:", "halt"], TARGETS, DATA
    yield "nested", ["read a", "read b", "pair p a b", "pair q p p", "loop:", "read x",
                       "beq x eof done", "car k q", "bump f one", "setleft k x", "jmp next",
                       "one:", "setright k x", "next:", "cdr t q", "car u t", "cdr v t", "write u",
                       "write v", "jmp loop", "done:", "halt"], TARGETS, DATA
    yield "nil", ["read a", "mov p N", "loop:", "read x", "beq x eof done", "pair p x p",
                       "null p done", "car y p", "write y", "cdr p p", "null p loop", "out 33",
                       "done:", "halt"], TARGETS, DATA
    yield "bypass", ["read a", "read b", "pair p a b", "mov q p", "loop:", "read c",
                       "beq c eof end", "beq c 10 one", "setright q c", "jmp next", "one:",
                       "setleft p c", "next:", "car v p", "cdr w q", "write v", "write w",
                       "jmp loop", "end:", "halt"], TARGETS, DATA
    for i in range(24):
        yield f"f{i}", flow(i, [8, 15, 23, 36, 55, 80][i//4]), TARGETS, DATA
    # A delimiter scanner exercises string escapes, the stack
    # and three different EOF paths on complete and truncated forms.
    inputs = (b'', b'(', b')', b'()()()()())(', b'("())")', b'"oops', b'"oops\\',
              b'("a\\" ) b";(\n)', b'(;\n);and more)', b'('*256+b')'*256,
              (ROOT / 'examples/limitlisp.lisp').read_bytes(),
              b'(defun f(x) ; ")\n (list "a(\\"b" x))\n'*70)
    code = [s for s in (ROOT / "tests/delimiters.chasm").read_text().splitlines()
            if not s.lstrip().startswith(";")]
    assert b"".join(evaluate(code, data) for data in inputs) == b"YNNNYNNYYYNY"
    yield "delimiters", code, TARGETS, inputs
    # Trial layouts used to overwrite the comparison page in the first case.
    for n in (46, 110, 125, 148, 151, 298, 400):
        yield f"branches{n}", branches(n, 600 if n == 46 else 0), TARGETS, (bytes(range(256)),)
    # A discarded trailing label has no entry in the packed program.
    code = ["mov p N", "loop:", "read x", "beq x eof exit", "pair p x p"]
    code += ["write x"] * 160 + ["jmp loop", "exit:", "null p done", "car a p",
                                 "write a", "done:", "halt", "dead:", "read y", "halt"]
    yield "dead", code, TARGETS, (b"", b"abc", bytes(range(256)))
    rng = random.Random(243)
    code = [f"read r{i}" for i in range(5)]
    for i in range(2414):
        x = rng.randrange(5)
        op = "read" if i and rng.randrange(3) == 0 else "write"
        code.append(f"{op} r{x if i else 0}")
    yield "bank", code + ["halt"], TARGETS, (random.Random(55).randbytes(1800),)


def sweep(seed):
    """Vary the branch count, live flags, comparison values and output lengths."""
    rng = random.Random(seed)
    for i in range(1, 149):
        code, data = branches(i), rng.randbytes(94)
        j = code.index("jmp loop")
        code[j:j] = ["write " + rng.choice("ab") for _ in range(rng.randrange(700))]
        for k, line in enumerate(code):
            label = line.split()[-1]
            if line.startswith("beq a ") and "eof" not in line:
                code[k] = f"beq a {rng.randrange(256)} {label}"
            elif line.startswith(("bump ", "jbit ")):
                test = rng.choice(("bump", "jbit"))
                code[k] = f"{test} f{rng.randrange(5)} {label}"
        yield f"sweep{i}", code, TARGETS, (data,)


def exercise(folder, program):
    name, code, targets, inputs = program
    base = folder / name
    source = base.with_suffix(".chasm")
    source.write_text("\n".join(code) + "\n")
    cases = [(data, evaluate(code, data)) for data in inputs]
    total = 0
    for mode in targets:
        proc = subprocess.run([ROOT / "chasm", "-t", mode, source],
                              capture_output=True, text=True, timeout=900)
        if proc.returncode:
            raise AssertionError((name, mode, proc.stderr))
        steps = [run(base, mode, data, answer, "large-machine") for data, answer in cases]
        bounds = {"bank": (26533, 29358, 76931),
                  "delimiters": (794077, 4683002, 5319516),
                  "branches400": (4389408, 154571333, 12342131)}
        if name in bounds:
            assert steps[-1] <= bounds[name][TARGETS.index(mode)], (name, mode, steps)
        print(name, mode, "steps", *steps, flush=True)
        total += len(cases)
    return total


if __name__ == "__main__":
    os.environ.setdefault("OMP_THREAD_LIMIT", "2")
    with TemporaryDirectory() as work, ThreadPoolExecutor(4) as pool:
        suite = sweep(int(sys.argv[1])) if len(sys.argv) > 1 else programs()
        count = sum(pool.map(lambda p: exercise(Path(work), p), suite))
    print(count, "native executions passed")
