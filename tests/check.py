"""Rebuild real target images, run byte and capacity checks, and count steps."""
import argparse
import os
from pathlib import Path
import random
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples"
TARGETS = ("dis", "mb", "mu")
SELF = (EXAMPLES / "limitlisp.lisp").read_bytes()


def run(prefix, mode, data, expected, counter="machine", timeout=90):
    target = "mb" if mode == "spec" else mode
    result = subprocess.run(
        [ROOT / "tests" / counter, mode, prefix.with_suffix("." + target)],
        input=data, capture_output=True, timeout=timeout)
    if result.returncode or result.stdout != expected:
        raise AssertionError((prefix.name, mode, data[:80], result.stderr[:100],
                              result.stdout[:80], expected[:80]))
    # Optional independent interpreters. Each receives the image as argv[1].
    for exe in os.getenv("CHASM_" + mode.upper(), "").split(os.pathsep):
        if not exe:
            continue
        raw, answer = data, expected
        if mode == "mu":
            raw, answer = (b.decode("latin1").encode("utf8") for b in (data, expected))
        proc = subprocess.run([exe, prefix.with_suffix("." + target)], input=raw,
                              capture_output=True, timeout=1800 if counter == "large-machine" else 600)
        if proc.returncode or proc.stdout != answer:
            raise AssertionError((exe, prefix.name, data[:80], proc.stderr[:100],
                                  proc.stdout[:80], answer[:80]))
    return int(result.stderr)


def build(source, prefix, valid=True):
    result = subprocess.run([ROOT / "chasm", "-t", "all", "-o", prefix, source],
                            capture_output=True, text=True, timeout=600)
    if valid != (result.returncode == 0) or result.returncode < 0:
        raise AssertionError((source, result.returncode, result.stderr))
    return {name.lower(): int(size) for name, size in
            re.findall(r"^(Dis|MB|MU) .*?(\d+) available slots", result.stderr, re.M)}


# Canonical tree constructors for an independent LimitLISP evaluator.
X = None
Y = (None, None)


def car(e): return (None, e)
def cdr(e): return (Y, e)
def quote(e): return ((None, Y), e)
def cons(a, b): return ((Y, None), (a, b))
def cond(p, a, b): return ((Y, Y), (p, (a, b)))
def recur(e): return (((Y, None), Y), e)


def encode(tree):
    return b")" if tree is None else b"(" + encode(tree[0]) + encode(tree[1])


def evaluate(program, original):
    def go(e, x):
        if not e:
            return x
        tag, r = e
        if not tag:
            return (go(r, x) or Y)[0]
        if not tag[0]:
            return (r or original) if tag[1] else (go(r, x) or Y)[1]
        if not tag[1]:
            return (go(r[0], x), go(r[1], x))
        if not tag[0][0]:
            return go(r[1][0 if go(r[0], x) else 1], x)
        return go(program, go(r, x))
    return go(program, original)


def cases():
    rng = random.Random(64)
    original = quote(None)

    def tree(depth):
        if not depth or not rng.randrange(3):
            return None
        return (tree(depth-1), tree(depth-1))

    def expression(depth):
        if not depth or not rng.randrange(6):
            return rng.choice([X, original, quote(tree(3))])
        op = rng.choice([car, cdr, cons, cond, cons, cond])
        return op(*(expression(depth-1) for _ in range(op.__code__.co_argcount)))

    for _ in range(65):
        yield expression(4), tree(4)
    for n in range(14):
        value = None
        for _ in range(n):
            value = (tree(2), value)
        yield cond(X, cons(car(X), recur(cdr(X))), original), value
        yield cond(X, recur(cdr(X)), original), value
        yield cond(cdr(X), recur(cdr(X)), car(X)), value
    for _ in range(10):
        yield cond(X, cons(quote(Y), X), cons(X, quote(Y))), tree(4)


def budget(name, mode, actual, maximum):
    if actual > maximum:
        raise AssertionError(f"{name} {mode} took {actual} instructions, budget {maximum}")


def benchmark(base, strict=False):
    for mode in TARGETS:
        steps = [0, 0]
        for program, arg in cases():
            data = encode((program, arg))
            answer = encode(evaluate(program, arg))
            for depth in (0, 1):
                request = (b"(" + SELF)*depth + data
                steps[depth] += run(base, mode, request, answer)
                if strict and mode == "mb":
                    run(base, "spec", request, b"\n"+answer)
        limits = {"dis": (7866689, 42129544), "mb": (29755397, 220290945), "mu": (37937813, 228707084)}
        for part, count, limit in zip(("direct", "self"), steps, limits[mode]):
            budget("limitlisp " + part, mode, count, limit)
        print(mode, "117 direct", steps[0], "117 self-interpreted", steps[1],
              "total instructions", sum(steps), flush=True)


def arithmetic(folder):
    source, prefix = folder/'math.chasm', folder/'math'
    source.write_text(r'out "A;\x00\n\t\"\\"'+'\n')
    build(source, prefix)
    for mode in TARGETS:
        run(prefix, mode, b'', b'A;\0\n\t"\\')
    source.write_text('again: read x\nbeq x eof stop\nadd x x 1\nwrite x\nadd x x 1\nwrite x\njmp again\nstop: halt')
    build(source, prefix)
    for mode in TARGETS:
        run(prefix, mode, bytes(range(256)),
            bytes((x + n) & 255 for x in range(256) for n in (1, 2)))
    functions = dict(add=lambda x,y: (x+y)&255, sub=lambda x,y: (x-y)&255,
                     mul=lambda x,y: x*y&255, div=lambda x,y: x//y if y else 0,
                     mod=lambda x,y: x%y if y else x, beq=lambda x,y: x==y, blt=lambda x,y: x<y)
    for op, fn in functions.items():
        body = (f'{op} a b hit\nout 0\nhalt\nhit: out 1' if op.startswith('b')
                else f'{op} b a b\nwrite b')
        source.write_text('read a\nread b\n'+body+'\n')
        build(source, prefix)
        for mode in TARGETS:
            for a,b in [(0,0), (1,2), (10,10), (27,3), (81,0), (243,1), (255,7)]:
                run(prefix, mode, bytes([a,b]), bytes([fn(a,b)]))
    source.write_text("read x '0' '1'\nsub x 97 x\nwrite x\n")
    build(source, prefix)
    for mode in TARGETS:
        for x,y in [(b'0',b'1'), (b'1',b'0')]:
            run(prefix, mode, x, y)
    source.write_text('.input 1 "abc" "a"\nread r 3\nbeq r eof end\nwrite r\nend: halt')
    build(source, prefix)
    for mode in TARGETS:
        run(prefix, mode, b'abc', b'c')
        run(prefix, mode, b'a', b'')
    source.write_text('.input 1 4 9\nread x\npair p x N\nmov q p\nmul x x x\n'
                      'setleft p x\ncar y q\nwrite y\nhalt')
    build(source, prefix)
    for mode in TARGETS:
        for i in (4,9):
            run(prefix, mode, bytes([i]), bytes([i*i]))
    source.write_text('.input 1 "10" "100" "20"\nread a\nread b\nread c\n'
                      'beq c eof short\nout "!"\nhalt\nshort: sub a a 48\nwrite a')
    build(source, prefix)
    for mode in TARGETS:
        for x,y in [(b'10', b'\1'), (b'100', b'!'), (b'20', b'\2')]:
            run(prefix, mode, x, y)
    source.write_text("read c '0' '9'\nsub x c '0'\nwrite x\n")
    build(source, prefix)
    for mode in TARGETS:
        for i in range(10):
            assert run(prefix, mode, bytes([48+i]), bytes([i])) <= 46
    source.write_text("read c\nbeq c eof end\nmul x c c\nwrite x\nend: halt\n")
    for flags in ([], ['-golf']):
        subprocess.run([ROOT/'chasm', *flags, '-t', 'both', '-o', prefix, source], check=True)
        for mode,limit in [('dis', 46), ('mb', 166 if flags else 136)]:
            if flags:
                assert prefix.with_suffix('.'+mode).stat().st_size <= 8869
            for b in range(256):
                assert run(prefix, mode, bytes([b]), bytes([b*b % 256])) <= limit
            run(prefix, mode, b'', b'')
    source.write_text("read c 0 255\nadd c c 0\nwrite c\n")
    build(source, prefix)
    for mode in TARGETS:
        assert run(prefix, mode, b'Z', b'Z') == 3
    source.write_text('copy t 5\nout "!"\n')
    build(source, prefix)
    for mode in TARGETS:
        run(prefix, mode, b'bytes', b'bytes!')
    source.write_text('lit n 0\nloop: mod d n 3\nwrite d\nadd n n 1\nblt n 9 loop\nhalt')
    build(source, prefix)
    for mode in TARGETS:
        run(prefix, mode, b'', bytes(range(3))*3)
    print("passed arithmetic and strings", flush=True)


def check(folder):
    arithmetic(folder)
    examples = ("hello", "replace", "reverse", "cat", "counter", "unary", "limitlisp")
    stream = bytes(range(256))*2
    line = stream.replace(b"\n", b"")
    # Measure the first input per example against the instruction budget.
    limits = {"hello": (49, 43, 10599), "counter": (104, 87, 108), "cat": (1068, 146508, 235333),
              "replace": (90797, 344961, 453280), "reverse": (191182, 1128312, 1440936),
              "unary": (140108, 506881, 546457)}
    inputs = {
        "hello": [(b"", b"Hello, world!\n")],
        "counter": [(b"", b"".join(b"%s\n" % f"{i:03b}".encode() for i in range(8)))],
        "cat": [(stream, stream), (b"", b"")],
        "replace": [(stream, stream.replace(b"a", b"A"))],
        "reverse": [(line+b"\n", line[::-1]+b"\n"), (b"", b"\n"), (line, line[::-1]+b"\n"),
                    (b"a"*80+b"\n", b"a"*80+b"\n")],
        "unary": [((b"("*256+b")")*2, b"("*512+b")"), (b"))", b")"), (b"(()(()", b"(((()")],
        "limitlisp": [((b"("+SELF)*i + b"(((()))())())", b"(())())") for i in range(3)]
    }
    for name in examples:
        base = folder / name
        capacity = build(EXAMPLES / (name+".chasm"), base)
        for mode in TARGETS:
            if name == "limitlisp":
                file = base.with_suffix("."+mode)
                if file.read_bytes() != (EXAMPLES / file.name).read_bytes():
                    raise AssertionError("Rebuild differs from " + file.name)
            for i, (data, answer) in enumerate(inputs[name]):
                steps = run(base, mode, data, answer)
                if i == 0 and name in limits:
                    budget(name, mode, steps, limits[name][TARGETS.index(mode)])
                    print(name, mode, steps, "instructions", flush=True)
            if name in ("limitlisp", "unary", "reverse"):
                # Exercise a growing heap on both sides of page boundaries.
                count = 60000 if mode == "mu" else capacity[mode]
                slots = {"limitlisp": (16941, 17398), "reverse": (26447, 17398),
                         "unary": (27310, 17884)}
                if mode != "mu" and count != slots[name][TARGETS.index(mode)]:
                    raise AssertionError((name, mode, count))
                if name == "limitlisp":
                    for v in (b"()"*(count-1)+b")", b"("*(count//2)+b")"*(count//2+1)):
                        run(base, mode, b"()"+v, v)
                    if mode == "mb":
                        # One more pair than the entire pool can hold.
                        run(base, mode, b"()" + b"()"*count + b")", b"(")
                elif name == "unary":
                    run(base, mode, b"("*count+b"))", b"("*count+b")")
                    if mode == "mb":
                        run(base, mode, b"("*(count+1)+b"))", b"")
                else:
                    v = (line*(count//len(line)+1))[:count]
                    run(base, mode, v+b"\n", v[::-1]+b"\n")
                    if mode == "mb":
                        run(base, mode, b"x"+v+b"\n", b"")
        if name == "limitlisp":
            for data, answer in inputs[name]:
                run(base, "spec", data, b"\n"+answer)
        for width in ("11", "20", "27", "37"):
            os.environ["MU_WIDTH"] = width
            run(base, "mu", *inputs[name][0])
        os.environ["MU_WIDTH"] = "10"
        os.environ["MU_JUMP_ONLY"] = "1"
        run(base, "mu", *inputs[name][0])
        del os.environ["MU_JUMP_ONLY"]
        print("passed", name, flush=True)

    source = folder / "test.chasm"
    base = folder / "test"
    extra = [
        ("read x\nwrite x\nhalt", b"A", b"A"),
        ("".join(f"read t{i}\nwrite t{i}\n" for i in range(61)), stream[:61], stream[:61]),
        ("l: read c\nbeq c eof z\nbeq c 42 rep\nmov t c\njbit f send\nflip f\n"
         "rep: jbit f send\njmp l\nsend: write t\njmp l\nz:", b"*A**B*", b"AAABB"),
        ("l: read c\nbeq c eof z\n" + "".join(f"beq c {i} yes\n" for i in range(246,256))
         + "jmp l\nyes: write c\njmp l\nz:", bytes(range(256)), bytes(range(246,256))),
        ("l: " + "".join(f"read r{i}\nbeq r{i} eof z\n" for i in range(80))
         + "".join(f"write r{i}\n" for i in range(1,80,2)) + "jmp l\nz:",
         bytes(range(201)), bytes(range(1,160,2))),
        ("read a\nread b\n" + "write b\n"*97 + "write a", b"AB", b"B"*97 + b"A"),
        ("read a\nread b\npush a\npop x\npush b\npop y\nwrite x\nwrite y", b"ab", b"ab"),
        ("read a\npush a\nread b\npop x\npush b\nwrite x\npop y\nwrite y", b"ab", b"ab"),
        ("lit x 64\nadd y x 1\npush y\nswap a x\npop b\nnull K ok\nout 0\nok:\n"
         + "".join(f"flip u{i}\n" for i in range(48))
         + "jbit u0 first\nout 0\nfirst: bump u47 fail\nwrite a\nwrite b\nhalt\nfail: out 0", b"", b"A@"),
        ("flip f\njbit f ok\nout 33\nok: out 65", b"", b"A"),
        ("lit x 10\nmov y x\nbeq y 10 ok\nout 1\nok: write y", b"", b"\n"),
        ("read a\nread b\npair p a b\nsetleft p b\nsetright p a\n"
         "car x p\ncdr y p\nwrite x\nwrite y", b"ab", b"ba"),
        # Aliases must observe mutations. A private handle may be split across a join.
        ("read a\nread b\npair p a b\nmov q p\nsetright q a\ncdr v p\nwrite v", b"XY", b"X"),
        ("read a\nread b\npair p a b\nbeq a 65 join\nsetright p a\n"
         "join: cdr v p\nwrite v", b"AB", b"B"),
        ("read a\nread b\npair p a b\nmov q p\nbeq a 65 join\nsetright q a\n"
         "join: cdr t p\nwrite t", b"XB", b"X"),
        ("read a\nread b\npush a\nswap c b\nwrite c\npop d\nwrite d", b"XY", b"XY"),
        ("\n".join(f"out {b}" for b in stream), b"", stream)
    ]
    for code, data, answer in extra:
        source.write_text(code+"\n")
        build(source, base)
        for mode in TARGETS:
            steps = run(base, mode, data, answer)
            if code == extra[0][0] and steps != 3:
                raise AssertionError("stream was not lowered directly")
    # Repeated guards and an implicit final halt. Both paths must work.
    source.write_text("read c\nbeq c eof end\nmov x c\nflip f\nend: jbit f emit\n"
                      "jmp done\nemit: write x\njmp done\ndone:\n")
    build(source, base)
    for mode in TARGETS:
        for data in (b"", b"Z"):
            run(base, mode, data, data)
    # Nil, the unit pair and the reader marker are distinct.
    source.write_text("input bad (\npending N bad\npending Y bad\n"
                      "pending M good\nbad: out 33\nhalt\ngood: out 65\nhalt\n")
    build(source, base)
    for mode in TARGETS:
        run(base, mode, b"(", b"A")
    run(base, "spec", b"(", b"\nA")
    # Two flags are correlated only on the paths where x is still unset.
    guards = ("read a\nbeq a eof end\nbeq a 65 init\nbeq a 66 other\njmp use\n"
              "other: flip f\nflip g\njmp use\ninit: mov x a\nflip f\n"
              "use: jbit f maybe\nhalt\nmaybe: jbit g end\nwrite x\nend: halt\n")
    source.write_text(guards)
    build(source, base)
    for mode in TARGETS:
        for data in (b"", b"A", b"B", b"C"):
            run(base, mode, data, b"A" if data == b"A" else b"")
    source.write_text(guards.replace("flip g\n", ""))
    build(source, base, False)
    source.write_text("null K ok\nwrite x\nok: out 65\n")
    build(source, base)
    for mode in TARGETS:
        run(base, mode, b"", b"A")
    source.write_text("push Y\nnull K ok\nwrite x\nok: halt\n")
    build(source, base, False)
    # A branch within each lifetime permits recycling. One outside edge
    # bypassing a definition must invalidate the proof, in either direction.
    body = "".join(f"read r{i}\nbeq r{i} eof done\nbeq r{i} 65 L{i}\n"
                   f"out 46\nL{i}: write r{i}\n" for i in range(1000))
    loop = "cycle: " + body + "jmp cycle\ndone: halt\n"
    source.write_text(loop)
    build(source, base)
    data = bytes(range(256))*5
    for mode in TARGETS:
        run(base, mode, data, b"".join((b"" if x == 65 else b".")+bytes([x]) for x in data))
    source.write_text("read c\nbeq c 65 L38\n"+loop)
    build(source, base, False)
    source.write_text(loop.replace("done: halt", "done: jmp L38"))
    build(source, base, False)
    # A complete record can use a counter. A short read must stay silent.
    for width in (22, 33):
        source.write_text("".join(f"read r{i}\nbeq r{i} eof done\n" for i in range(width)) +
                          "".join(f"write r{i}\n" for i in reversed(range(width))) + "done:\n")
        build(source, base)
        for mode in TARGETS:
            run(base, mode, stream[:width-1], b"")
            steps = run(base, mode, stream[:width], stream[:width][::-1])
            if width == 22:
                budget("record", mode, steps, {"dis": 22079, "mb": 58616, "mu": 203071}[mode])
    # An irregular set includes line feed and EOF. Repeat a comparison
    # to exercise a long block before folding the table.
    values = {(73*i+10) % 256 for i in range(187)}
    tests = "".join(f"beq x {v} hit\n" for v in sorted(values))
    source.write_text("read x\n" + "beq x 10 hit\n"*9100 + tests +
                      "beq x eof hit\nout 78\nhalt\nhit: out 89\nhalt\n")
    build(source, base)
    for mode in TARGETS:
        for i in range(256):
            run(base, mode, bytes([i]), b"Y" if i in values else b"N")
        run(base, mode, b"", b"Y")
    # Each input pair can reuse the same two byte registers.
    source.write_text(("read a\nread b\npush a\npush b\nswap t a\npop u\npop v\n"
                       "write u\nwrite t\n")*20)
    assert not any(build(source, base).values())
    for mode in TARGETS:
        run(base, mode, stream[:40], stream[:40])
    # Nonperiodic register traffic needs earlier input bytes.
    rng = random.Random(243)
    data = bytearray(range(3))
    regs, answer = list(data), bytearray()
    code = [f"read r{i}" for i in regs]
    for i in range(596):
        j = rng.randrange(3)
        if i and rng.randrange(3) == 0:
            regs[j] = rng.randrange(256)
            data.append(regs[j])
            code.append(f"read r{j}")
        else:
            j = j if i else 0
            answer.append(regs[j])
            code.append(f"write r{j}")
    source.write_text("\n".join(code + ["halt"]))
    build(source, base)
    for mode, bound in zip(TARGETS, (7063, 11721, 39303)):
        budget("saved bytes", mode, run(base, mode, data, answer), bound)
    # Both private handles must survive a join, with no runtime allocation.
    source.write_text("read a\nread b\npair p a b\npair q b a\nbeq a 65 join\n"
                      "setleft p b\nsetright q b\njoin: car x p\ncdr y q\nwrite x\nwrite y\n")
    assert not any(build(source, base).values())
    for mode in TARGETS:
        run(base, mode, b"AB", b"AA")
        run(base, mode, b"XB", b"BB")
    # A fresh pair per input record would exhaust both fixed heaps.
    source.write_text("again: read a\nread b\npair p a b\nbeq a eof stop\ncdr y p\n"
                      "write y\ncar x p\nwrite x\njmp again\nstop: halt\n")
    capacity = build(source, base)
    assert not any(capacity.values())
    for mode in TARGETS:
        run(base, mode, bytes(range(256))*512, bytes(i^1 for i in range(256))*512)
    # Exercise the entire stack without a byte comparison table.
    source.write_text("next: input drain\nread b\npush b\njmp next\n"
                      "drain: null K done\npop v\nwrite v\njmp drain\ndone: halt\n")
    capacity = build(source, base)
    for mode, count in zip(TARGETS, (27241, 17884, 20001)):
        if mode != "mu" and capacity[mode] != count:
            raise AssertionError((mode, capacity))
        data = bytes((17*i+137) % 256 for i in range(count))
        run(base, mode, b"".join(b"("+bytes([x]) for x in data)+b")", data[::-1])
    # Several hundred output instructions used to displace the
    # compact selectors. Exercise the chosen layout to its last slot.
    source.write_text(source.read_text().replace("done: halt", "done: " + "out 65\nout 66\n"*500 + "halt"))
    result = subprocess.run([ROOT / "chasm", "-t", "dis", source], capture_output=True, check=True)
    count = int(re.search(rb"(\d+) available slots", result.stderr)[1])
    assert count >= 26794
    for size in (4000, count):
        values = bytes(i % 256 for i in range(size))
        steps = run(base, "dis", b"".join(b"("+bytes([v]) for v in values)+b")", values[::-1]+b"AB"*500)
        if size == 4000:
            budget("packed stack", "dis", steps, 988070)
    # A backward jump from a pop can reach another allocation.
    # Run more iterations than the pool could hold without recycling.
    source.write_text("next: input stop\nread a\npush a\njmp more\n"
                      "back: flip f\njmp next\nmore: pop v\nwrite v\njmp back\nstop: halt\n")
    capacity = build(source, base)
    data = bytes(range(256))*120
    for mode in TARGETS:
        if mode != "mu":
            assert 0 < capacity[mode] < len(data)
        run(base, mode, b"".join(b"("+bytes([x]) for x in data)+b")", data)
    # Explicit nonempty continuation, even on a reused stack frame.
    source.write_text("input bad (\npush N\npush Y\npop t\nnull t bad\n"
                      "pop t\nnull t ok\nbad: out 33\nhalt\nok: out 65\nhalt\n")
    build(source, base)
    for mode in TARGETS:
        run(base, mode, b"(", b"A")
    run(base, "spec", b"(", b"\nA")
    # More instructions than a ten-trit address can name.
    source.write_text("read c\nwrite c\n"*50000)
    subprocess.run([ROOT / "chasm", "-t", "mu", "-o", base, source], check=True)
    data = b"abcde"*10000
    assert run(base, "mu", data, data) == 100001
    source.write_text("read a\nread b\nwrite b\nwrite a\nout 33\n"*12000)
    subprocess.run([ROOT / "chasm", "-t", "mu", "-o", base, source], check=True)
    run(base, "mu", b"ab"*12000, b"ba!"*12000)
    for code in (".normalized mb\nv", ".tree\ninput a\na: halt", ".native mu\nhalt",
                 'out "unterminated', r'out "\q"', 'read x 0', 'mul r x 2\nwrite r',
                 "badop", "jmp nowhere", "x: halt\nx: halt", "write uninitialized",
                 "flip f\njbit f end\nlit x 65\nend: write x",
                 "read c\nbeq c eof l\nmov x c\nl: read c\nbeq c eof z\nwrite x\nz:",
                 "l: jbit f show\nflip f\njmp l\nshow: write x",
                 "read t\nbeq t 65 init\njmp l\ninit: mov x t\nl: read t\nbeq t 65 show\nhalt\nshow: write x",
                 "lit a 256", "read K", "out eof", "null x", "setleft Y N",
                 "mov K N\ninput bad\nbad: halt", "input end\npush K\nend: halt"):
        source.write_text(code+"\n")
        build(source, folder / "invalid", valid=False)
        if list(folder.glob("invalid.*")):
            raise AssertionError("invalid input created an image")
    print("passed code generation and diagnostics", flush=True)


if __name__ == "__main__":
    os.environ["MU_WIDTH"] = "10"
    parser = argparse.ArgumentParser()
    parser.add_argument("--bench", action="store_true", help="use the bundled images")
    args = parser.parse_args()
    if args.bench:
        benchmark(EXAMPLES / "limitlisp")
    else:
        with TemporaryDirectory() as work:
            check(Path(work))
            benchmark(Path(work) / "limitlisp", strict=True)
