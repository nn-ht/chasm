"""Generate large programs locally and check their native output."""
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory

from check import ROOT, TARGETS
from stress import evaluate, generate
from flow import flow


def exercise(folder, name, source, data, expected, targets=TARGETS):
    base = folder / name
    asm = base.with_suffix(".chasm")
    asm.write_text(source)
    mode = "all" if targets == TARGETS else targets[0]
    subprocess.run([ROOT / "chasm", "-t", mode, asm], check=True)
    for target in targets:
        path = base.with_suffix("." + target)
        result = subprocess.run([ROOT / "tests/large-machine", target, path],
                                input=data, capture_output=True, check=True)
        if result.stdout != expected:
            raise AssertionError((name, target, result.stdout[:80], expected[:80]))
        print(name, target, path.stat().st_size, "cells,", int(result.stderr), "steps", flush=True)
        limits = {"full": ((59049, 59049),) * 3,
                  "literal": ((39402, 39280), (59004, 4859917), (508130, 507766)),
                  "bank": ((58289, 2742462), (59004, 7472855), (912668, 890671)),
                  "branches": ((20412, 60337), (59004, 20456), (449679, 445221)),
                  "delay": ((3514, 7500492), (59004, 19863703), (97002, 20313417)),
                  "repeat": ((3465, 1724963), (59004, 6921923), (92901, 7316631)),
                  "cross": ((20412, 359498), (59004, 4563439), (13211138, 14163214)),
                  "mixed": ((23782190, 31902935),),
                  "paged": ((167897162, 172077929),),
                  "stateful": ((23785010, 70868811),)}
        size, steps = limits[name][targets.index(target)]
        assert path.stat().st_size <= size and int(result.stderr) <= steps
        path.unlink()


def mixed():
    # Keep state live across separately generated blocks. Give every
    # local label its own name before evaluating the entire program.
    code = []
    for i in range(1200):
        for line in generate(i)[:-1]:
            if line.endswith(":"):
                line = f"g{i}_" + line
            elif line.split()[0] in ("bump", "jbit", "beq", "null", "jmp"):
                op, label = line.rsplit(" ", 1)
                line = f"{op} g{i}_{label}"
            code.append(line)
    code.append("halt")
    data = bytes(i % 256 for i in range(3600))
    return "\n".join(code), data, evaluate(code, data)


def paged():
    rng = random.Random(44)
    code = ["mov p N", "read a", "again: beq a eof dump"]
    flags, out, pairs = [0]*8, bytearray(), bytearray()
    for i in range(190000):
        x, y = rng.randrange(8), rng.randrange(8)
        code.extend([f"bump f{x} L{i}", f"flip f{y}", f"L{i}:"])
        flags[x] ^= 1
        if not flags[x]:
            flags[y] ^= 1
        if i % 100 == 0:
            c = rng.randrange(33, 126)
            code.extend([f"jbit f{y} S{i}", f"out {c}", f"S{i}: lit z {c}", "pair p z p"])
            if not flags[y]:
                out.append(c)
            pairs.append(c)
    code.extend(["read a", "jmp again", "dump: null p done", "car c p", "write c",
                 "cdr p p", "jmp dump", "done: halt"])
    return "\n".join(code), b"Z", out + pairs[::-1]


with TemporaryDirectory() as work:
    folder = Path(work)
    # The same heap loop first favors native code, then a smaller
    # (slower) token image, then outgrows the token table entirely.
    for count, size, steps in [(2200, 816992, 821995), (3000, 850000, 25000000),
                               (4000, 1476908, 1495404)]:
        rng = random.Random(995)
        lines = ["mov xs N", "read x", "again: beq x eof finish", "pair xs x xs"]
        for i in range(count):
            lines.extend([f"bump s{rng.randrange(7)} L{i}", f"flip s{rng.randrange(7)}", f"L{i}:"])
        lines.extend(["read x", "jmp again", "finish: null xs done", "car c xs",
                      "write c", "cdr xs xs", "jmp finish", "done: halt"])
        asm = folder / f"wide-golf-{count}.chasm"
        asm.write_text("\n".join(lines) + "\n")
        subprocess.run([ROOT / "chasm", "-golf", "-t", "mu", asm], check=True)
        image = asm.with_suffix(".mu")
        result = subprocess.run([ROOT / "tests/large-machine", "mu", image],
                                input=b"abc", capture_output=True, check=True)
        print(asm.stem, image.stat().st_size, "cells,", int(result.stderr), "steps", flush=True)
        assert image.stat().st_size <= size
        assert result.stdout == b"cba" and int(result.stderr) <= steps

    # No repeated body is needed to fill either fixed machine.
    rng = random.Random(310)
    program, stream, answer = ["read x"], bytearray(b"X"), bytearray()
    for _ in range(59047):
        if rng.randrange(2):
            program.append("write x")
            answer.append(stream[-1])
        else:
            program.append("read x")
            stream.append(rng.randrange(33, 127))
    exercise(folder, "full", "\n".join(program + ["halt"]), stream, answer)
    data = random.Random(0).randbytes(8100)
    exercise(folder, "literal", "".join(f"out {b}\n" for b in data) + "halt", b"!", data)
    # Five live registers. The seven-symbol decoder has 19 spare data cells.
    rng = random.Random(40144)
    code = [f"read r{i}" for i in range(5)]
    for _ in range(40000):
        op = rng.choice(["read"] + ["write"] * 4)
        code.append(f"{op} r{rng.randrange(5)}")
    code.append("halt")
    data = random.Random(995 + len(code)).randbytes(sum(c.startswith("read ") for c in code))
    exercise(folder, "bank", "\n".join(code), data, evaluate(code, data))
    # Both fields of this private pair can live in registers.
    # Delay each input byte by one position, then flush the last byte.
    delay = ("read x\nsetleft p x\ncdr last p\nwrite last\ncar a p\nsetright p a\n"
             "read y\nsetright p y\ncar a p\nwrite a\n")
    data = bytes((i*73+i//13)%94+33 for i in range(131073))
    exercise(folder, "delay", "read seed\npair p seed seed\n" + delay*65536 +
             "cdr last p\nwrite last\nhalt\n", data, data)
    body = "".join(f"bump g L{i}\nsetleft p y\nL{i}: car b p\nwrite b\nsetleft p x\n"
                   for i in range(76000))
    exercise(folder, "repeat", "read x\nread y\npair p x N\n" + body + "halt", b"Zc", b"Zc"*38000)
    cases = "".join(f"beq x {i} L{i}\nout 46\nL{i}:\n" for i in range(50))
    exercise(folder, "branches", "read x\n" + cases + "halt", b"0", b"."*49)
    # A short Dis branch crosses an action ending in a second branch.
    rng = random.Random(2)
    chunks = [["write " + rng.choice("abc") for _ in range(10)] for _ in range(6)]
    code = ["read a", "read b", "read c", "beq a 0 near", "read d", "beq d 1 done",
            "write b", "near:", "write c"]
    for i in range(2020):
        code.extend(rng.choice(chunks))
        if i % 992 == 991:
            code.extend(["read d", "beq d 1 done"])
    code.extend(["done:", "write c", "halt"])
    data = bytes([0, 66, 67, 1, 1])
    exercise(folder, "cross", "\n".join(code), data, evaluate(code, data))
    exercise(folder, "mixed", *mixed(), targets=("mu",))
    exercise(folder, "paged", *paged(), targets=("mu",))
    code = flow(707, 12000)
    data = b"abcdefghijklmn"
    exercise(folder, "stateful", "\n".join(code), data, evaluate(code, data), targets=("mu",))
