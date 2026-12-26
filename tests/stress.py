"""Cross-check generated assembly before optimization and after native lowering."""
import os
import random
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

from check import build, run, TARGETS

DATA = bytes(range(256))
INPUTS = (b"abc", b"\0\xff\x80", b"ABC", b"\xff\x01\x02", b"\x0a(\x03", b"\x01\xc8\x7a")


def generate(seed):
    rng = random.Random(127345 + seed)
    values = ["a", "b", "c"]
    code = ["read " + name for name in values]
    labels = 0

    def reg():
        return rng.choice(values)

    def ptr():
        return rng.choice(["p", "q"])

    def conditional(op):
        nonlocal labels
        labels += 1
        body = rng.choice(["out 33", "write " + reg(), f"mov {reg()} {reg()}", "flip x"])
        code.extend([op + f" L{labels}", body, f"L{labels}:"])

    if seed % 4 == 0:
        code.extend(["pair p a b", "pair q b c"])
        for _ in range(7):
            op = rng.choice(["car", "cdr", "setleft", "setright", "mov", "alias", "write", "pair"])
            if op in ("car", "cdr"):
                code.append(f"{op} {reg()} {ptr()}")
            elif op in ("setleft", "setright"):
                code.append(f"{op} {ptr()} {reg()}")
            elif op == "alias":
                code.append(f"mov {ptr()} {ptr()}")
            elif op == "pair":
                code.append(f"pair {ptr()} {reg()} {reg()}")
            elif op == "mov":
                code.append(f"mov {reg()} {reg()}")
            else:
                code.append("write " + reg())
        code.extend(["car u p", "cdr w q", "write u", "write w"])
    elif seed % 4 == 1:
        code.extend(["push " + reg(), "push " + reg()])
        for _ in range(rng.randrange(1, 6)):
            x, y = rng.sample(values, 2)
            code.extend(rng.choice([
                [f"swap {x} {y}"],
                ["pop " + x, "write " + y, "push " + reg()],
                ["push " + reg(), "write " + reg(), "pop " + reg()],
                ["push " + reg(), "pop " + reg()]
            ]))
        code.extend(["pop u", "pop w", "write u", "write w", "null K empty", "out 33", "empty:"])
    elif seed % 4 == 2:
        for _ in range(6):
            name = rng.choice("xyz")
            mode = rng.randrange(6)
            if mode <= 1:
                table = [0, 10, 40, 65, 122, 128, 255, 1, 2, 3, 200]
                conditional(f"beq {reg()} {rng.choice(table)}")
            elif mode == 2:
                code.append("flip " + name)
            elif mode == 3:
                conditional("bump " + name)
            elif mode == 4:
                conditional("jbit " + name)
            else:
                code.append(f"lit {reg()} {rng.randrange(256)}")
    else:
        code.extend(["mov p N", "pair q a b"])
        for _ in range(4):
            code.append(f"pair p {reg()} p")
            if rng.randrange(2):
                code.extend(["mov t p", "cdr p p", "mov p t"])
            else:
                code.append(f"car {reg()} p")
        code.extend(["l:", "null p end", "car h p", "write h", "cdr p p", "jmp l", "end:"])
    return code + ["write a", "write b", "write c", "halt"]


def evaluate(code, data):
    """Interpreter for the generated subset, with shared mutable pair objects."""
    labels = {s[:-1]: i for i, s in enumerate(code) if s.endswith(":")}
    regs = {"N": None, "Y": [None, None]}
    pc, flags, stack, out, inp = 0, {}, [], bytearray(), iter(data)
    for _ in range(max(5000, (len(data)+5)*len(code))):
        op, *args = code[pc].split()
        pc += 1
        if op.endswith(":"):
            continue
        if op == "halt":
            return bytes(out)
        x = args[0]
        y = args[1] if len(args) > 1 else None
        if op == "mov":
            regs[x] = regs[y]
        elif op == "read":
            regs[x] = next(inp, 59048)
        elif op == "lit":
            regs[x] = int(y)
        elif op == "out":
            out.append(int(x))
        elif op == "write":
            out.append(regs[x])
        elif op == "pair":
            regs[x] = [regs[y], regs[args[2]]]
        elif op in ("car", "cdr"):
            regs[x] = regs[y][op == "cdr"]
        elif op in ("setleft", "setright"):
            regs[x][op == "setright"] = regs[y]
        elif op == "push":
            stack.append(regs[x])
        elif op == "pop":
            regs[x] = stack.pop()
        elif op == "swap":
            regs[x], stack[-1] = stack[-1], regs[y]
        else:
            if op in ("flip", "bump"):
                flags[x] = not flags.get(x, False)
            if op == "flip":
                continue
            if op == "jmp":
                take = True
            elif op == "beq":
                take = regs[x] == (59048 if y == "eof" else int(y))
            elif op in ("bump", "jbit"):
                take = flags.get(x, False)
            elif op == "null":
                take = not stack if x == "K" else regs[x] is None
            else:
                raise ValueError(op)
            if take:
                pc = labels[args[-1]]
    raise AssertionError("generated program did not halt")


def boundaries():
    def lines(pattern, numbers):
        return "".join(pattern.format(i=i, c=i+32) + "\n" for i in numbers)

    for name, count, prefix in [("join", 45, ""), ("large", 26, "pair p x N\n")]:
        program = "read x\n" + prefix + lines("beq x {i} hit", range(count))
        program += "out 78\nhalt\nhit: out 89\nhalt\n"
        yield name, program, [(DATA[i:i+1], b"Y" if i < count else b"N") for i in range(257)]

    code = "read x\n" + lines("beq x {i} e{i}", range(20)) + "out 42\nhalt\n"
    code += lines("e{i}: out {c}\nhalt", range(20))
    yield "casefold", code, [(DATA[i:i+1], bytes([i+32]) if i < 20 else b"*") for i in range(257)]

    def single(name, program, expected):
        return name, program, [(DATA, expected)]

    yield single("byte", "read x\n" + lines("out {i}", DATA) + "write x\n", DATA + b"\0")
    yield single("long", "read ch\nbeq ch eof done\n" + lines("out {i}", range(65))
                 + "done: halt\n", DATA[:65])
    yield single("compare", "read x\n" + lines("beq x {i} e", range(21)) + "out 42\ne: halt\n", b"")
    yield single("regs", lines("read r{i}", range(32)) + lines("write r{i}", reversed(range(32))),
                 DATA[:32][::-1])
    yield single("thirtytwo", lines("flip f{i}", range(32))
                 + lines("jbit f{i} y{i}\nout 45\ny{i}: out 43", range(32)), b"+"*32)
    yield single("emit", "read x\n" + "out 42\n"*95 + "write x\n", b"*"*95 + b"\0")
    yield single("parens", "read c\n" + "out (\nout )\n"*36 + "write c\n", b"()"*36 + b"\0")
    yield single("alias", "mov p N\npair p p p\nnull p bad\ncar x p\nnull x ok\n"
                 "bad: out 33\nhalt\nok: out 65\n", b"A")
    yield single("repeat", "read c\n" + "write c\n"*60, bytes(60))
    yield single("constant", "out 0\n"*59048 + "halt\n", bytes(59048))
    yield single("longstream", "read a\n" + "write a\n"*59047 + "halt\n", bytes(59047))
    yield single("singleleft", "read a\nread b\npair x a b\nsetleft x b\ncar c x\nwrite c\n", b"\x01")
    yield single("singleright", "read a\nread b\npair x b b\nsetright x a\ncdr c x\nwrite c\n", b"\0")
    yield single("flags", "flip f\n"*1021 + "halt\n", b"")


def programs():
    yield from boundaries()
    for seed in range(72):
        code = generate(seed)
        yield "s" + str(seed), "\n".join(code)+"\n", [(d, evaluate(code, d)) for d in INPUTS]


def check_all(folder):
    def exercise(program):
        name, code, tests = program
        base = folder / name
        source = base.with_suffix(".chasm")
        source.write_text(code)
        build(source, base)
        for target in TARGETS:
            for data, expected in tests:
                run(base, target, data, expected)
        print("passed", name, flush=True)
        return len(tests) * len(TARGETS)

    os.environ.setdefault("OMP_THREAD_LIMIT", "2")
    workers = min(4, os.cpu_count() or 1)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        count = sum(pool.map(exercise, programs()))
    print(count, "native executions passed")


if __name__ == "__main__":
    with TemporaryDirectory() as work:
        check_all(Path(work))
