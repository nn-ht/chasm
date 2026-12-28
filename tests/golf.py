"""Check both objectives, the literal boundary and the ordinary linker fallback."""
from pathlib import Path
import json
import os
import random
import subprocess as sp
from tempfile import TemporaryDirectory
from check import ROOT, run
from flow import branches
from stress import evaluate


def check(tmp):
    source, prefix, weights = tmp/'q.chasm', tmp/'out', tmp/'weights'
    cc = [ROOT/'chasm', '-o', prefix]
    cmd = [*cc, '-golf=' + str(weights), '-t', 'mb', source]
    loop = 'again:\n    out "' + 'ABCDEFGH'*4 + '"\n    bump f again\n'
    source.write_text(loop + '    halt\n')
    weights.write_text('counts\n' + '120 '*94 + '\n')
    sp.run(cmd, check=True, capture_output=True)
    b = prefix.with_suffix('.mb').read_bytes()
    assert len(b) == 11280 and all(b.count(x) == 120 for x in range(33,127))
    run(prefix, 'mb', b'', b'ABCDEFGH'*8)
    weights.write_text('counts\n' + '1 '*94 + '\n')
    assert sp.run(cmd, capture_output=True).returncode
    source.write_text(loop + '    out "' + '0123456789'*7 + '"\n    halt\n')
    sp.run([*cc, '-golf', '-t', 'mb', source], check=True, capture_output=True)
    assert prefix.with_suffix('.mb').stat().st_size < 9000
    run(prefix, 'mb', b'', b'ABCDEFGH'*8 + b'0123456789'*7)
    # The same timing constraints must synthesize different programs.
    weights.write_text('schedule 3\n2 1end\n')
    source.write_text('out 0\nhalt\n')
    sp.run(cmd, check=True, capture_output=True)
    run(prefix, 'mb', b'', b'\0')
    source.write_text('.input 1 97 98\nread a\nwrite a\nhalt\n')
    weights.write_text('schedule 3\n2/1 1end\n2/1 1end\n')
    sp.run(cmd, check=True, capture_output=True)
    for letter in (b'a', b'b'):
        run(prefix, 'mb', letter, letter)
    source.write_text('.input 1 97 98\nout 97\nhalt\n')
    assert sp.run(cmd, capture_output=True).returncode
    source.write_text('read tmp eof eof\nout 51\nhalt\n')
    weights.write_text('schedule 6\n2d40 2 2/1end\n')
    sp.run(cmd, check=True, capture_output=True)
    run(prefix, 'mb', b'', b'3')
    for bad in ('1', '3 0', '3 3/3', '3 1c0', '3 1d59049', '3 2 1end junk'):
        weights.write_text('schedule ' + bad + '\n')
        assert sp.run(cmd, capture_output=True).returncode
    # Checkpoints alone cannot satisfy an incompatible output.
    weights.write_text('schedule 4\n1-sync 1~0sync loop 0a0 0c2 0d2 1end\n')
    source.write_text('read tmp eof eof\nout 0\nhalt\n')
    sp.run(cmd, check=True, capture_output=True)
    run(prefix, 'mb', b'', b'\0')
    source.write_text('read tmp eof eof\nout 1\nhalt\n')
    assert sp.run(cmd, capture_output=True).returncode
    for bad in ('1~81sync', '1-sync loop 2c1 1end', 'loop 0a59049 2end'):
        weights.write_text('schedule 4 ' + bad + '\n')
        assert sp.run(cmd, capture_output=True).returncode
    # An unshackled schedule must work with different rotation widths.
    weights.write_text('schedule 3\n2/1 1end\n')
    source.write_text('.input 1 97\nread a\nwrite a\nhalt\n')
    sp.run([*cc, '-golf=' + str(weights), '-t', 'mu', source], capture_output=True, check=True)
    run(prefix, 'mu', b'a', b'a')
    # A valid narrow beam must still compete with the wider joined prefix.
    abundant = '\n'.join(str(i) for i in range(12, 201)
                         if sum(j for j in range(1, i) if not i % j) > i)
    source.write_text('read tmp eof eof\nout ' + json.dumps(abundant) + '\nhalt\n')
    sp.run([*cc, '-golf', '-t', 'mb', source], capture_output=True, check=True)
    assert prefix.with_suffix('.mb').stat().st_size <= 850
    run(prefix, 'mb', b'', abundant.encode())
    # Input bytes can serve as operands at different code/data offsets.
    values = (9, 3, 7, 1, 15)
    data = '\n'.join(map(str, values))
    reply = '\n'.join('[' * i + '0' + ']' * i for i in values)
    source.write_text(f'.input 1 {json.dumps(data)}\n.input {len(data)+1} eof\n'
                      f'out {json.dumps(reply)}\nhalt\n')
    sp.run([*cc, '-golf', '-t', 'mb', source], capture_output=True, check=True)
    assert prefix.with_suffix('.mb').stat().st_size <= 200
    run(prefix, 'mb', data.encode(), reply.encode())
    # Multiple input positions select a single reply. Short keys end
    # at EOF. The LF branch exercises the adjacent remote operand.
    keys = [str(x) for x in range(24)] + [str(x) + '\n' for x in range(10)]
    source.write_text('.input 1 ' + ' '.join(map(json.dumps, keys)) + """
read a
read b
beq b eof single
beq b 10 single
add a a b
single:
mod a a 10
write a
halt
""")
    for flags in ([], ['-golf']):
        proc = sp.run([*cc, *flags, '-t', 'mu', source], capture_output=True, check=True)
        assert b'input table' in proc.stderr
        for key in keys:
            run(prefix, 'mu', key.encode(), bytes([sum(key.strip().encode()) % 10]))
    # The source and output both cross a ten-trit address boundary.
    source.write_text('read tmp eof eof\n'+('out "'+'A'*1000+'"\n')*65+'halt\n')
    sp.run([*cc, '-golf', '-t', 'mu', source], capture_output=True, check=True)
    assert prefix.with_suffix('.mu').stat().st_size < 65100
    run(prefix, 'mu', b'', b'A'*65000)
    # Exercise the decimal carry into the fifth place and the
    # last tape cell, with a final newline.
    seq = ''.join(f'{i}\n' for i in range(0, 20000, 4))
    source.write_text('read tmp eof eof\n' + ''.join(
        'out ' + json.dumps(seq[i:i+100]) + '\n' for i in range(0, len(seq), 100)))
    sp.run([*cc, '-golf', '-t', 'mu', source], capture_output=True, check=True)
    assert prefix.with_suffix('.mu').stat().st_size < 150000
    run(prefix, 'mu', b'', seq.encode())
    # The last symbol can end with a digit. Exercise the shared
    # suffixes of bitmap phrases and the full five-digit range.
    for stop, step in [(20000, 4), (99999, 11)]:
        seq = '\n'.join(map(str, range(0, stop, step)))
        source.write_text('read tmp eof eof\n' + ''.join(
            'out ' + json.dumps(seq[i:i+100]) + '\n' for i in range(0, len(seq), 100)))
        sp.run([*cc, '-golf', '-t', 'dis', source], capture_output=True, check=True)
        assert prefix.with_suffix('.dis').stat().st_size < 7000 + stop // 2
        run(prefix, 'dis', b'', seq.encode())
    # Reuse EOF for high trits even if the shorter operand banks fail.
    source.write_text('read tmp eof eof\nout "Hello, world!\\n"\n')
    sp.run([*cc, '-t', 'mu', source], capture_output=True, check=True)
    assert run(prefix, 'mu', b'', b'Hello, world!\n') <= 58
    # A full memory of writes and halt is already optimal in normal mode.
    source.write_text('out 0\n'*59048+'halt\n')
    sp.run([*cc, '-t', 'dis', source], capture_output=True, check=True)
    assert run(prefix, 'dis', b'', bytes(59048)) == 59049
    # Four phrases and eleven literal bytes share all fifteen keys.
    words = [(2, 'ab'), (3, 'cd'), (5, 'ef'), (7, 'gh')]
    data = '\n'.join(''.join(s for k, s in words if i % k == 0) or str(i)
                     for i in range(1, 1001)).encode()
    source.write_text(''.join(f'out {x}\n' for x in data) + 'halt\n')
    sp.run([*cc, '-golf', '-t', 'dis', source], capture_output=True, check=True)
    assert prefix.with_suffix('.dis').stat().st_size <= 9638
    run(prefix, 'dis', b'', data)
    # A four-byte phrase can skip the three-byte entry point.
    # This stream would not fit in Dis at one selector per byte.
    source.write_text(('out "'+'ab'*500+'"\n')*120+'halt\n')
    sp.run([*cc, '-golf', '-t', 'dis', source], capture_output=True, check=True)
    assert prefix.with_suffix('.dis').stat().st_size <= 40011
    run(prefix, 'dis', b'', b'ab'*60000)
    # Choosing the accumulator path and a shared dispatch together saves 149 bytes.
    data = b'90333918281' * 50
    source.write_text('read tmp eof eof\nout "' + data.decode() + '"\n')
    sp.run([*cc, '-golf', '-t', 'dis', source], capture_output=True, check=True)
    assert prefix.with_suffix('.dis').stat().st_size <= 2129
    run(prefix, 'dis', b'', data)
    # Exercise both carry intervals, an escaped symbol and an escaped halt.
    for count, limit in [(3000, 10000), (30000, 54000)]:
        data = bytes(random.Random(15).choices(b'0123456789', k=count))
        source.write_text(''.join(f'out "{data[i:i+100].decode()}"\n' for i in range(0, count, 100)))
        sp.run([*cc, '-golf', '-t', 'dis', source], capture_output=True, check=True)
        assert prefix.with_suffix('.dis').stat().st_size <= limit
        run(prefix, 'dis', b'', data)
    # A two-way bounded loop should avoid a threaded startup in either objective.
    source.write_text("read x '0' '1'\nagain: write x\nbeq x '1' again\nhalt")
    for flags in ([], ['-golf']):
        sp.run([*cc, *flags, '-t', 'all', source], capture_output=True, check=True)
        for t in ('dis', 'mb', 'mu'):
            assert run(prefix, t, b'0', b'0') <= 29
    # Match the recurrence with two alternating ten-trit masks.
    masks = [29542, 76] * 5 + [29542]
    source.write_text(''.join(f'read c\nmix c c {v}\nwrite c\n' for v in masks))
    sp.run([*cc, '-golf', '-t', 'mb', source], capture_output=True, check=True)
    assert prefix.with_suffix('.mb').stat().st_size <= 42
    table = ((1, 1, 2), (0, 0, 2), (0, 2, 1))
    for raw in (b'', b'-2147483648', bytes(range(11)), bytes(range(245, 256))):
        values = list(raw) + [59048] * (11 - len(raw))
        expected = bytes(sum(p * table[a//p%3][b//p%3] for p in (3**i for i in range(10)))
                         % 256 for a, b in zip(values, masks))
        run(prefix, 'mb', raw, expected)
    source.write_text('read c\nmix c c 59049\nwrite c\n')
    assert sp.run([*cc, source], capture_output=True).returncode == 1
    # Synthesize a unary trit map across the whole declared domain.
    source.write_text("read x '0' '9'\nmod x x 3\nwrite x\n")
    sp.run([*cc, '-golf', '-t', 'all', source], capture_output=True, check=True)
    for t in ('dis', 'mb', 'mu'):
        for x in range(48, 58):
            run(prefix, t, bytes([x]), bytes([x % 3]))
        if t != 'dis':
            assert prefix.with_suffix('.'+t).stat().st_size <= 39
    # Correlated alternatives, a free middle byte, and EOF.
    sparse = (".input 3 49 50 eof\n.input 1 65 66 65\n"
              "read tag\nread unused\nread v\nbeq v eof short\nbeq tag 65 one\n"
              "out 50\nhalt\none: out 49\nhalt\nshort: out 63\nhalt\n")
    source.write_text(sparse)
    sp.run([*cc, '-golf', '-t', 'all', source], capture_output=True, check=True)
    for t in ('dis', 'mb', 'mu'):
        for x, y in [(b'Ax1', b'1'), (b'By2', b'2'), (b'A', b'?'), (b'A!', b'?')]:
            run(prefix, t, x, y)
    # A distinguishing byte can follow a shared prefix of known operands.
    source.write_text('.input 8 " while" "++b" "++c"\n.input 1 "prefix " "prefix " "prefix "\n'
                      'read tmp 7\nread a\nread b 2\nbeq a 32 first\nbeq b 98 second\n'
                      'out "right"\nhalt\nfirst: out "left"\nhalt\nsecond: out "middle"\nhalt\n')
    sp.run([*cc, '-t', 'mb', source], capture_output=True, check=True)
    for x, y in [(b' while', b'left'), (b'++b', b'middle'), (b'++c', b'right')]:
        assert run(prefix, 'mb', b'prefix ' + x, y) < 200
    # Fold a closed loop without changing the size search for a native loop.
    source.write_text('read tmp eof eof\nloop: jbit last end\nout 65\nflip last\njmp loop\nend: halt\n')
    sp.run([*cc, '-t', 'mb', source], capture_output=True, check=True)
    assert run(prefix, 'mb', b'', b'A') < 10
    # A branch can advance to a known EOF to synthesize high bytes.
    source.write_text('.input 1 "abcdefghijklmnopqrst" "xxxxxxxxxxxxxxxxxxxx"\n'
                      '.input 21 eof eof\nread tag\nbeq tag 97 other\n'
                      'out "\\xaf#"\nhalt\nother: out "\\xae#"\nhalt\n')
    sp.run([*cc, '-golf', '-t', 'mb', source], capture_output=True, check=True)
    run(prefix, 'mb', b'abcdefghijklmnopqrst', b'\xae#')
    run(prefix, 'mb', b'x'*20, b'\xaf#')
    assert prefix.with_suffix('.mb').stat().st_size <= 522
    # The first literal runs once, returns to a counter, then halts.
    source.write_text('.input 1 97 98\nread c\nbeq c 98 other\nout "xxxxxxxx"\n'
                      'loop: out "abcd"\n' +
                      ''.join(f'bump f{k} loop\n' for k in range(10)) +
                      'halt\nother: out "' + 'word'*12 + '"\nhalt\n')
    sp.run([*cc, '-golf', '-t', 'mb', source], check=True, capture_output=True)
    run(prefix, 'mb', b'a', b'x'*8 + b'abcd'*1024)
    run(prefix, 'mb', b'b', b'word'*12)

    # Prefer the short input filter to a threaded switch with 15 flags.
    # A second visit to a letter toggles its flag back without printing.
    keys = b'abcdefghijklmno'
    stream = keys + b'!' + keys[::-1] + b'!a'
    source.write_text('.input 1 "' + stream.decode() + '"\n' +
                      f'.input {len(stream)+1} eof\nagain: read c\nbeq c eof done\n' +
                      ''.join(f'beq c {k} test{k}\n' for k in keys) +
                      'out "!"\njmp again\n' +
                      ''.join(f'test{k}: bump f{k} send{k}\njmp again\n'
                              f'send{k}: out {k}\njmp again\n' for k in keys) +
                      'done: halt\n')
    sp.run([*cc, '-golf', '-t', 'mb', source], check=True, capture_output=True)
    run(prefix, 'mb', stream, keys + b'!!a')
    assert prefix.with_suffix('.mb').stat().st_size <= 50
    for rows in ['.input 0 1', '.input 1 1 2\n.input 2 3',
                 '.input 2 1\n.input 1 eof', '.input 1 2\n.input 1 3',
                 '.input 1 2\nread x 1 3']:
        source.write_text(rows+'\nhalt\n')
        assert sp.run([*cc, '-t', 'mb', source], capture_output=True).returncode == 1
    # Exercise a common prefix and two different values with one reply.
    common = b'0123456789abcdef' * 8
    source.write_text('.input 1 36 83 105\nread x\n' +
                      ''.join(f'out {v}\n' for v in common) +
                      'beq x 83 other\nout 65\nhalt\nother: out 66\nhalt\n')
    sp.run([*cc, '-golf', '-t', 'mb', source], capture_output=True, check=True)
    for x, y in [(b'$', b'A'), (b'S', b'B'), (b'i', b'A')]:
        run(prefix, 'mb', x, common+y)
    # Different replies can share a filter that skips an unknown byte.
    source.write_text('.input 1 65 66\n.input 3 88 89\nread t\nbeq t 66 second\n'
                      'out 65\nout 65\nout 88\nhalt\nsecond: out 66\nout 66\nout 89\nhalt\n')
    sp.run([*cc, '-golf', '-t', 'all', source], capture_output=True, check=True)
    for t in ('dis', 'mb', 'mu'):
        run(prefix, t, b'A!X', b'AAX')
        run(prefix, t, b'B?Y', b'BBY')
        assert prefix.with_suffix('.'+t).stat().st_size <= 7
    # Mix computed bytes and distant input matches on two paths.
    pairs = [(bytes(range(65, 123)), b'abc'), (bytes(range(122, 64, -1)), b'xyz')]
    source.write_text(''.join(f'.input {j} {a} {b}\n' for j, (a, b) in
                              enumerate(zip(*(x for x, _ in pairs)), 1)) +
                      'read t\nbeq t 122 next\n' + 'next: '.join(
                          ''.join(f'out {v}\n' for v in x[:13]+y+x[21:])+'halt\n'
                          for x, y in pairs))
    sp.run([*cc, '-golf', '-t', 'mb', source], capture_output=True, check=True)
    for x, y in pairs:
        run(prefix, 'mb', x, x[:13]+y+x[21:])
    # The repeated operand must remain usable after the first pass.
    source.write_text("again: out 65\nout 65\nout 33\n"
                      + "".join(f"bump bit{j} again\n" for j in range(13)) + "halt\n")
    sp.run([*cc, '-golf', '-t', 'mb', source], capture_output=True, check=True)
    run(prefix, 'mb', b'', b'AA!' * 8192)
    assert prefix.with_suffix('.mb').stat().st_size < 8000
    for values in [[48+(i>>j&1) for j in range(4)] for i in range(16)] + [[255, 0, 7, 126]]:
        a,b,c,d = values
        source.write_text(f'input r\ninput s\nout {a}\nhalt\ns: out {b}\nhalt\n'
                          f'r: input u\nout {c}\nhalt\nu: out {d}\nhalt\n')
        sp.run([*cc,'-golf','-t','all',source], capture_output=True, check=True)
        for t in ('dis','mb','mu'):
            if t == 'dis' or max(values) < 50:
                assert prefix.with_suffix('.'+t).stat().st_size <= (68 if t=='dis' else 49)
            for x,y in zip((b'((', b'()', b')(', b'))'), values):
                run(prefix,t,x,bytes([y]))
    for start in (40, 48):
        for a,b in [(49,48),(48,49),(49,49),(48,48)]:
            source.write_text(f'read x {start} {start+1}\nbeq x {start} left\n'
                              f'out {b}\nhalt\nleft: out {a}\nhalt\n')
            sp.run([*cc,'-golf','-t','all',source], capture_output=True, check=True)
            for t in ('dis','mb','mu'):
                for j,byte in enumerate((a,b)):
                    run(prefix,t,bytes([start+j]),bytes([byte]))
                if start==48 and (a,b)==(49,48):
                    assert prefix.with_suffix('.'+t).stat().st_size <= (45 if t=='dis' else 53)
    source.write_text('again: jmp again\n')
    sp.run([*cc,'-golf','-t','all',source], capture_output=True, check=True)
    assert prefix.with_suffix('.dis').read_bytes() == b''
    assert prefix.with_suffix('.mb').read_bytes() == prefix.with_suffix('.mu').read_bytes()
    assert prefix.with_suffix('.mb').stat().st_size <= 21
    # Exercise both constant passes and both dispatch arms.
    for t,body,x,y,limit in [('mb','out 65',b'',65,42), ('mu','out 6',b'',6,42),
                             ('mu','out 0',b'',0,42), ('mu','out 80',b'',80,51),
                             ('mb','out 218',b'',218,51),
                             ('dis','write x',b'1',49,21)]:
        source.write_text(('read x 48 49\n' if x else '')+f'again: {body}\n'+
                          ('beq x 49 again\nhalt\n' if x else 'jmp again\n'))
        sp.run([*cc,'-golf','-t',t,source], capture_output=True, check=True)
        f = prefix.with_suffix('.'+t)
        assert f.stat().st_size <= limit
        if x:
            run(prefix,t,b'0',b'0')
        with sp.Popen([ROOT/'tests/machine',t,f],stdin=sp.PIPE,stdout=sp.PIPE,stderr=sp.PIPE) as p:
            try:
                p.stdin.write(x)
                p.stdin.close()
                assert p.stdout.read(4096) == bytes([y])*4096
            finally:
                p.kill()
    # Exercise all arms, including the independent operand bank.
    source.write_text('read x 49 52\nbeq x 49 one\nbeq x 52 long\n'
                      'out 51\nout 51\nhalt\none: out 49\nout 48\nhalt\n'
                      'long: out 49\nout 52\nout 54\nhalt\n')
    for t in ('mb', 'mu'):
        sp.run([*cc,'-golf','-t',t,source], capture_output=True, check=True)
        for x, expected in enumerate((b'10', b'33', b'33', b'146'), 49):
            run(prefix,t,bytes([x]),expected)
        assert prefix.with_suffix('.'+t).stat().st_size <= (114 if t=='mb' else 117)
    # Revisit the bounded read. Only the last byte chooses the bank.
    source.write_text('again: read x 48 50\nbump f again\nbeq x 48 a\nbeq x 49 b\n'
                      + 'out 67\n'*128+'halt\na: out 65\nhalt\nb: '+'out 66\n'*128+'halt\n')
    sp.run([*cc,'-golf','-t','mb',source], capture_output=True, check=True)
    for x, expected in enumerate((b'A', b'B'*128, b'C'*128), 48):
        run(prefix,'mb',bytes([49,x]),expected)
    assert prefix.with_suffix('.mb').stat().st_size < 9000
    # An unknown input stays live until written. A singleton may be reused.
    for bounds in ('0 255', '50 50'):
        source.write_text(f'read x {bounds}\nwrite x\nout 54\nhalt\n')
        sp.run([*cc,'-golf','-t','all',source], capture_output=True, check=True)
        for t in ('dis','mb','mu'):
            for x in ([0, 10, 50, 128, 255] if bounds[0]=='0' else [50]):
                run(prefix,t,bytes([x]),bytes([x,54]))
        assert prefix.with_suffix('.mb').stat().st_size <= (9 if bounds[0]=='0' else 7)
    for pattern in (b'Hi ##!\n#', b'###:###', b'[#] # (#)'):
        source.write_text('read x 32 126 eof\n' + ''.join(
            'write x\n' if v == 35 else f'out {v}\n' for v in pattern) + 'halt\n')
        for flags in ([], ['-golf']):
            sp.run([*cc,*flags,'-t','all',source], capture_output=True, check=True)
            for t in ('dis','mb','mu'):
                assert prefix.with_suffix('.'+t).stat().st_size < 300
                for x in (b' ', b'#', b'~'):
                    run(prefix,t,x,pattern.replace(b'#',x))
    for code, data, expected, limit in (
        ("out 62\nread x\nwrite x\nout 10\nread y\nwrite y\n", b'AB', b'>A\nB', 64),
        ("read x\nwrite x\n"*11 + "out 43\n", b'0123456789A', b'0123456789A+', 48),
        ("out 58\n" + "read x\nwrite x\n"*50, b'AB'*25, b':' + b'AB'*25, 131),
    ):
        source.write_text(code+'halt\n')
        for flags in ([], ['-golf']):
            sp.run([*cc,*flags,'-t','all',source], capture_output=True, check=True)
            for t in ('dis','mb','mu'):
                assert prefix.with_suffix('.'+t).stat().st_size < limit
                run(prefix,t,data,expected)
    for data,target,limit in [(b'Hello, world!','mb',67), (b'Puppy Hog!','mb',51),
                              (b'hello','mu',51), (b'golf','mu',51), (b'abcd','mb',22), (b'ThiRTY','mb',30),
                              (b'-1073741824','mb',47), (b'Hello, World!', 'dis', 107),
                              (b'.','dis',12), (b'Z'*1025,'mu',1078),
                              (b'0123456789'*7,'dis',534), (b'00000A'*60,'dis',1031),
                              (bytes(range(48,87)), 'mb', 207), (bytes(range(39)), 'mu', 223),
                              (b' '.join(b'%x'%x for x in range(1,49)), 'mb', 645),
                              (b'1\n4\n7\n8\n9\n6\n3\n2\n5','mb',77)]:
        source.write_text('read x eof eof\n'+''.join(f'out {v}\n' for v in data)+'halt\n')
        sp.run([*cc,'-golf','-t',target,source], capture_output=True, check=True)
        run(prefix,target,b'',data)
        assert prefix.with_suffix('.'+target).stat().st_size <= limit
    # A short weighted literal can use EOF even above the glyph-only range.
    weights.write_text('sum\n'+' '.join('65535' if i==81 else '1' for i in range(33,127)))
    source.write_text('read x eof eof\nout 81\nhalt\n')
    sp.run([*cc,'-golf='+str(weights),'-t','all',source], capture_output=True, check=True)
    for t, limit in [('mb',7), ('mu',9), ('dis',11)]:
        run(prefix,t,b'',b'Q')
        raw = prefix.with_suffix('.'+t).read_bytes()
        assert len(raw) <= limit and b'Q' not in raw
    # The first three passes print different runs. EOF stops the fourth.
    data = bytes([0]*3+[2]*3+[123]*3)
    source.write_text('read x eof eof\n'+''.join(f'out {v}\n' for v in data)+'halt\n')
    sp.run([*cc,'-golf','-t','dis',source], capture_output=True, check=True)
    run(prefix,'dis',b'',data)
    assert prefix.with_suffix('.dis').stat().st_size <= 12
    source.write_text('again: read x\nread x\nbeq x eof stop\nwrite x\nwrite x\njmp again\nstop: halt\n')
    sp.run([*cc,'-golf','-t','dis',source], capture_output=True, check=True)
    assert prefix.with_suffix('.dis').stat().st_size <= 4
    run(prefix,'dis',b'abcde',b'bbdd')
    # Without the promise of empty input the program must ignore stdin.
    source.write_text(''.join(f'out {v}\n' for v in data)+'halt\n')
    sp.run([*cc,'-golf','-t','dis',source], capture_output=True, check=True)
    run(prefix,'dis',b'abc',data)
    for bounds in ('0 eof', 'eof 0', 'eof eof eof', '64 63 eof'):
        source.write_text(f'read x {bounds}\nhalt\n')
        assert sp.run([*cc,source], capture_output=True).returncode == 1
    source.write_text('read x eof eof\nout 49\nhalt\n')
    sp.run([*cc,'-golf','-t','all',source], capture_output=True, check=True)
    for t in ('dis','mb','mu'):
        run(prefix,t,b'',b'1')
    assert prefix.with_suffix('.mb').stat().st_size <= 5
    source.write_text("read x '-' '9'\nbeq x 48 z\nbeq x 45 neg\nout 49\nhalt\n"
                      "z: out 48\nhalt\nneg: out 45\nout 49\nhalt\n")
    sp.run([*cc,'-golf','-t','all',source], capture_output=True, check=True)
    for t in ('dis','mb','mu'):
        for x in range(45,58):
            run(prefix,t,bytes([x]),b'-1' if x==45 else b'0' if x==48 else b'1')
    source.write_text('read x eof eof\nout 97\nout 98\nout 99\nhalt\n')
    sp.run([*cc,'-golf','-t','mu',source], capture_output=True, check=True)
    run(prefix,'mu',b'',b'abc')
    assert prefix.with_suffix('.mu').stat().st_size <= 27
    source.write_text('read x 50 49\nhalt\n')
    assert sp.run([*cc,source], capture_output=True).returncode == 1
    for data, t, bounds in [
        (b'()', 'mb', (12, 11)),
        (b'()', 'mu', (12, 11)),
        (b'03', 'mb', (7, 8)),
        (b'9999', 'mb', (7, 9)),
        (b'8888', 'mu', (8, 9)),
        (b'Hello, World!', 'mb', (40, 80)),
        (b'Hello World!', 'mb', (65, 59)),
        (b'Hello World', 'dis', (41, 81)),
        (b'Hello, world!\n', 'mu', (18884, 19248)),
        (b'# Iteration 1\nHello world\n'*16, 'dis', (1700, 3400)),
        (b'12345\n'*180, 'mb', (5000, 11500)),
        (random.Random(0).randbytes(8000), 'dis', (29520, 40000)),
        (random.Random(0).randbytes(12000), 'dis', (58102, 58224)),
        (bytes([192,176]), 'mb', (26,58)),
        # Cell 41 is read before execution reaches the pre-rotation pass.
        (bytes.fromhex('a9 c0 ce a6 9d ce ad b5 c9 be bb ae b0'), 'mb', (84,165)),
        (b'\1', 'mu', (5, 7)),
        (b'\n'.join([b'*'*10]*10), 'mb', (152, 216)),
    ]:
        source.write_text(''.join(f'out {x}\n' for x in data)+'halt\n')
        results = []
        for flags in ([], ['-golf']):
            sp.run([*cc,*flags,'-t',t,source], capture_output=True, check=True)
            steps = run(prefix,t,b'',data)
            results.append((steps,prefix.with_suffix('.'+t).stat().st_size))
        (fast,normal),(slow,small) = results
        assert fast <= slow and small <= normal, (t,results)
        assert fast <= bounds[0] and small <= bounds[1], (t,results)
    # Changing the worker count must preserve the order of tied layouts.
    data = b'abc123\x00\xff' * 5
    source.write_text('read c eof eof\n' + ''.join(f'out {x}\n' for x in data) + 'halt\n')
    images = []
    for workers in ('1', '4'):
        sp.run([*cc, '-golf', '-t', 'all', source], capture_output=True, check=True,
               env=dict(os.environ, OMP_NUM_THREADS=workers))
        images.append([prefix.with_suffix('.'+t).read_bytes() for t in ('dis','mb','mu')])
    assert images[0] == images[1]
    for t in ('dis','mb','mu'):
        run(prefix,t,b'',data)
    source.write_text('out 40\nhalt\n')
    weights.write_text('sum\n'+' '.join('65535' if i==40 else '1' for i in range(33,127)))
    weighted = [*cc,'-golf='+str(weights),'-t','mb',source]
    sp.run(weighted,capture_output=True,check=True)
    run(prefix,'mb',b'',b'(')
    assert b'(' not in prefix.with_suffix('.mb').read_bytes()
    for bad in ('sum 1','sum '+'1 '*93+'0','unique '+'1 '*94+'3','sum '+'65536 '*94):
        weights.write_text(bad)
        prefix.with_suffix('.mb').unlink(missing_ok=True)
        assert sp.run(weighted,capture_output=True).returncode == 1
        assert not prefix.with_suffix('.mb').exists()
    # The short Dis prefix adds rotations. With expensive '>' the
    # original layout can win even when it needs far more padding.
    data = b'A'*125 + b'B'*30
    source.write_text(''.join(f'out {x}\n' for x in data)+'halt\n')
    for kind in ('sum', 'unique'):
        weights.write_text(kind+'\n'+' '.join('65535' if i==62 else '1' for i in range(33,127)))
        costs = []
        for flags in ([], ['-golf'], ['-golf='+str(weights)]):
            sp.run([*cc,*flags,'-t','dis',source], capture_output=True, check=True)
            run(prefix,'dis',b'',data)
            raw = prefix.with_suffix('.dis').read_bytes()
            costs.append(sum(65535 if c==62 else 1 for c in (set(raw) if kind=='unique' else raw)))
        assert costs[-1] == min(costs[:2])
    source.write_text((ROOT/'examples'/'cat.chasm').read_text())
    for flags in ([], ['-golf']):
        sp.run([*cc,*flags,'-t','all',source], capture_output=True, check=True)
        images = [prefix.with_suffix('.'+t).read_bytes() for t in ('dis','mb','mu')]
        for data in (b'', bytes(range(256))*2):
            run(prefix,'dis',data,data)
        data = bytes(range(256))
        run(prefix,'mb',data,data)
        steps = run(prefix,'mu',data,data)
        assert len(images[0]) == (2 if flags else 147)
        if flags:
            assert len(images[1]) <= 6459 < len(normal_images[1])
            assert len(images[2]) <= 81340 < len(normal_images[2])
            assert steps <= 158766
        else:
            normal_images = images
    for copies in (2, 6, 49):
        source.write_text('again: read x\nbeq x eof done\n'+'write x\n'*copies+
                          'jmp again\ndone: halt\n')
        for flags in ([], ['-golf']):
            sp.run([*cc,*flags,'-t','dis',source], capture_output=True, check=True)
            data = bytes(range(256))
            run(prefix,'dis',data,b''.join(bytes([x])*copies for x in data))
    # A packed EOF test must handle every byte, including 242 and 243,
    # repeat the test after each write and reach the suffix exactly once.
    source.write_text('read x\nout 65\nnext: read x\nbeq x eof stop\n'
                      'write x\nwrite x\njmp next\nstop: out 90\nhalt\n')
    sp.run([*cc,'-golf','-t','mb',source], capture_output=True, check=True)
    for data in (b'', bytes(range(256))*2):
        run(prefix,'mb',b'!'+data,b'A'+b''.join(bytes([x,x]) for x in data)+b'Z')
    # Shorter initializers must still handle a stack in remote cells.
    source.write_text((ROOT/'examples'/'reverse.chasm').read_text())
    for flags in ([], ['-golf']):
        sp.run([*cc,*flags,'-t','mu',source], capture_output=True, check=True)
        steps = run(prefix,'mu',b'abc',b'cba\n')
        size = prefix.with_suffix('.mu').stat().st_size
        if flags:
            assert original_steps <= 77745 and steps <= 63677
            assert size <= 67718 and size < original_size
        else:
            original_size, original_steps = size, steps
    # Fill both heap banks, then check the first failed allocation.
    for name,slots,limit in [('reverse',17398,36284),('unary',17884,42939)]:
        source.write_text((ROOT/'examples'/(name+'.chasm')).read_text())
        sp.run([*cc,'-golf','-t','mb',source], capture_output=True, check=True)
        assert prefix.with_suffix('.mb').stat().st_size <= limit
        src,term = (b'x',b'\n') if name=='reverse' else (b'(',b'))')
        run(prefix,'mb',src*slots+term,src*slots+term[:1])
        run(prefix,'mb',src*(slots+1)+term,b'')
    # Both pair fields and the stack must survive the reconstructed tail.
    source.write_text('mov list N\nloop: read a\nbeq a 0 loop\nbeq a eof emit\npush a\npair list a list\njmp loop\n'
                      'emit: null list done\ncar a list\npop b\nwrite b\nwrite a\ncdr list list\njmp emit\ndone: halt\n')
    sp.run([*cc,'-golf','-t','dis',source], capture_output=True, check=True)
    data = (bytes(range(256))*36)[:9000]
    run(prefix,'dis',data,b''.join(bytes([x,x]) for x in data[::-1] if x))
    assert prefix.with_suffix('.dis').stat().st_size <= 4944
    # A wide counter moves the stack register past the low flags.
    stack = source.read_text()
    source.write_text(stack.replace('jmp loop', '\n'.join(f'bump b{i} loop' for i in range(15))))
    sp.run([*cc,'-golf','-t','dis',source], capture_output=True, check=True)
    # At two slots per nonzero byte, 8,789 bytes use 17,578 slots.
    batch = data[:8824]
    run(prefix,'dis',batch,b''.join(bytes([x,x]) for x in batch[::-1] if x))
    assert prefix.with_suffix('.dis').stat().st_size <= 4944
    # Extra comparisons put a live literal next to the short return.
    source.write_text(stack.replace('beq a 0 loop', 'beq a 0 loop\nbeq a 1 loop\nbeq a 2 loop'))
    sp.run([*cc,'-golf','-t','dis',source], capture_output=True, check=True)
    run(prefix,'dis',data,b''.join(bytes([x,x]) for x in data[::-1] if x>2))
    # Make the stack and pairs meet, in both allocation orders. A
    # collision must reach the silent loop before any result is printed.
    for order in ['push a\npair list a list','pair list a list\npush a']:
        source.write_text('.onfull loop\n'+stack.replace('push a\npair list a list',order))
        sp.run([*cc,'-golf','-t','dis',source], capture_output=True, check=True)
        run(prefix,'dis',b'abc',b'ccbbaa')
        p = sp.run([ROOT/'tests/machine','dis',prefix.with_suffix('.dis')],
                   input=b'x'*10000, capture_output=True, timeout=90)
        assert not p.stdout and p.returncode==2 and b'instruction budget exceeded' in p.stderr
    # Cross the old high-bank limit and check the compact EOF branch.
    data = b'\n'.join(str(i).encode() for i in range(1,10001)
                      if not i % sum(map(int,str(i))))
    source.write_text(''.join(f'out {x}\n' for x in data)+'halt\n')
    for flags in ([], ['-golf']):
        sp.run([*cc,*flags,'-t','mb',source], capture_output=True, check=True)
        steps = run(prefix,'mb',b'',data)
        # Golf can trade the direct walk for a bitmap and a decimal
        # counter. Require the smaller image when taking that trade.
        size = prefix.with_suffix('.mb').stat().st_size
        if flags:
            assert size <= 19900 and steps <= 871854
        else:
            assert size <= 50304 and steps <= 25049
    # Construct the entire list independently of the literal encoders.
    # It crosses both fixed machines' previous thread budgets.
    total, count = [0]*10001, [0]*10001
    for i in range(1,10001):
        for j in range(i,10001,i):
            total[j] += i
            count[j] += 1
    data = b'\n'.join(str(i).encode() for i in range(1,10001) if total[i]%count[i]==0)
    assert len(data) == 37641
    source.write_text(''.join(f'out {x}\n' for x in data)+'halt\n')
    for flags in ([], ['-golf']):
        sp.run([*cc,*flags,'-t','all',source], capture_output=True, check=True)
        for t in ('dis','mb','mu'):
            run(prefix,t,b'',data)
    source.write_text((ROOT/'examples'/'replace.chasm').read_text())
    sp.run([*cc,'-golf','-t','dis',source],capture_output=True,check=True)
    data = bytes(range(256))
    run(prefix,'dis',data,data.replace(b'a',b'A'))
    assert prefix.with_suffix('.dis').stat().st_size <= 2919
    # Compare every byte. ASCII replacements also work with byte-only runners.
    source.write_text('again: read x\nbeq x eof stop\n'+
                      ''.join(f'beq x {c} hit\n' for c in (0,10,42,127))+
                      'write x\njmp again\nhit: out 65\njmp again\nstop: halt\n')
    sp.run([*cc,'-golf','-t','mu',source], capture_output=True, check=True)
    run(prefix,'mu',data,bytes(65 if x in (0,10,42,127) else x for x in data))
    assert prefix.with_suffix('.mu').stat().st_size <= 130017
    # The table has a gap and a second interval ending at byte 255.
    keys = [0, *range(97, 109), 254, 255]
    source.write_text('again: read c\n' +
                      ''.join(f'beq c {x} t{x}\n' for x in keys) + 'halt\n' +
                      ''.join(f't{x}: out {65+i}\njmp again\n' for i,x in enumerate(keys)))
    sp.run([*cc,'-golf','-t','mu',source], capture_output=True, check=True)
    for end in (b'', b'\na', b'ya'):
        run(prefix,'mu',bytes(keys)+end,bytes(range(65,65+len(keys))))
    # Exercise shared calls across a byte test and a growing list.
    source.write_text('mov list N\nagain: read c\nbeq c eof drain\nbeq c 0 again\n'
                      'pair list c list\njmp again\ndrain: null list stop\n'
                      'car x list\nwrite x\ncdr list list\njmp drain\nstop: halt\n')
    sp.run([*cc,'-golf','-t','mu',source], capture_output=True, check=True)
    run(prefix,'mu',data*2,(data[1:]*2)[::-1])
    assert prefix.with_suffix('.mu').stat().st_size <= 192962
    # The extra return gates for a wide thread precede the comparison page.
    code = branches(298, 0)
    source.write_text('\n'.join(code)+'\n')
    sp.run([*cc,'-golf','-t','mu',source], capture_output=True, check=True)
    run(prefix,'mu',bytes(range(256)),evaluate(code,bytes(range(256))))
    # Revisit data cells in golf mode and price separate code and data
    # in normal mode. Assemble all targets together to catch leaked state.
    data = '\n'.join(str(i) for i in range(2, 100)
                     if all(i % d for d in range(2, i)))
    source.write_text('read x eof eof\n' + ''.join(f'out {ord(c)}\n' for c in data) + 'halt\n')
    for flags, bounds in [
            ([], [(19987, 266), (19952, 256), (408, 310)]),
            (['-golf'], [(414, 320), (402, 356), (408, 310)])]:
        sp.run([*cc, *flags, '-t', 'all', source], check=True, capture_output=True)
        for target, (size, steps) in zip(('dis', 'mb', 'mu'), bounds):
            assert run(prefix, target, b'', data.encode()) <= steps
            assert prefix.with_suffix('.' + target).stat().st_size <= size
    # Generate the reference independently of the arithmetic example.
    data = '\n'.join('Fizz' * (i % 3 == 0) + 'Buzz' * (i % 5 == 0) or str(i)
                     for i in range(1, 101))
    source.write_text('read x eof eof\n' + ''.join(f'out {ord(c)}\n' for c in data) + 'halt\n')
    sp.run([*cc, '-golf', '-t', 'mb', source], check=True, capture_output=True)
    assert run(prefix, 'mb', b'', data.encode()) <= 1616
    assert prefix.with_suffix('.mb').stat().st_size <= 1714
    # The same suffix search works with Dis zero fill and the
    # width-independent subset of Unshackled rotations.
    def happy(x):
        while x not in (1, 4):
            x = sum(int(d)**2 for d in str(x))
        return x == 1

    sequences = [
        ('dis', [i for i in range(1, 51) if bin(i).count('1') in (2, 3, 5)], 541, 447),
        ('mu', [i for i in range(1, 194) if happy(i)], 587, 489),
    ]
    for mode, numbers, size, steps in sequences:
        data = '\n'.join(map(str, numbers))
        source.write_text('read x eof eof\n' + ''.join(f'out {ord(c)}\n' for c in data) + 'halt\n')
        sp.run([*cc, '-golf', '-t', mode, source], check=True, capture_output=True)
        assert run(prefix, mode, b'', data.encode()) <= steps
        assert prefix.with_suffix('.' + mode).stat().st_size <= size
    print('passed performance and golf selection')


if __name__ == '__main__':
    with TemporaryDirectory() as work:
        check(Path(work))
