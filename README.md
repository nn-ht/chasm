# chasm

chasm assembles one register program into standalone **Dis**, **Malbolge** and **Malbolge Unshackled** source. The C99 assembler optimizes control flow, allocates registers, links native instructions and synthesizes startup code. The resulting programs need only the interpreter for the chosen machine.

[LimitLISP](examples/limitlisp.chasm) is the largest example. Its [445-byte evaluator](examples/limitlisp.lisp) can interpret another copy of itself. The same assembler builds a [binary counter](examples/counter.chasm), [byte copier](examples/cat.chasm), [byte substitution filter](examples/replace.chasm), [line reverser](examples/reverse.chasm), [unary adder](examples/unary.chasm) and [literal output program](examples/hello.chasm).

## Build and run

A C99 compiler is sufficient. With the interpreters installed as `dis`, `mb` and `Unshackled`, each pipeline prints `desserts` followed by a newline.

```sh
cc -std=c99 -O3 chasm.c -o chasm
./chasm -t all examples/reverse.chasm
printf 'stressed\n' | dis examples/reverse.dis
printf 'stressed\n' | mb examples/reverse.mb
printf 'stressed\n' | Unshackled examples/reverse.mu
```

```text
chasm [-golf[=weights]] [-t both|all|dis|mb|mu] [-o output-prefix] source.chasm
```

The default and `-t both` write `.dis` and `.mb` files. Use `-t all` for all three or `-t mu` for Unshackled alone. For example, `./chasm -t mu -o copy examples/cat.chasm` writes `copy.mu`. The output prefix defaults to the source path without the `.chasm` suffix. Output directories must exist. Diagnostics and size reports go to standard error.

`make` enables parallel search when the compiler supports OpenMP. Set `OMP_NUM_THREADS` to limit the number of workers (up to eight), or use `make OPENMP=` for a serial build. Both search the same candidates.

## Choosing speed or size

The default favors fewer executed instructions. Plain `-golf` ranks complete candidates by source bytes, including data, initialization and padding. A smaller file can win even if it runs much longer. Only `-golf=weights.txt` changes the scoring rule. The searches have finite depth and width. A result is the best found among the layouts tried, with no claim of global minimality.

For Unshackled, plain `-golf` can fit a native decoder to the linked thread. It counts walks between masks, prices the instructions needed to install each shortcut and repacks the initializer at complete writes. When the exit fits in unused space, the loader can move it there within the saved instruction budget. In both normal mode and plain `-golf`, a wide native thread can also update a pointer within its current page without rebuilding the page selector. The loader uses the shorter sequence only when it saves instructions.

For eligible large heap programs, plain `-golf` also tries a compact token stream with a shared dictionary of actions. It compares the complete source sizes, including the on-machine decoder, and keeps the native thread on a tie. The native thread remains available if the dictionary, handlers or cursors do not fit. The compact version can take more instructions to start and run. Normal mode keeps its existing linker selection and compact startup code.

For fixed output with empty input, plain `-golf` can keep the start of a straight-line program and search for a shorter ending. Malbolge initializes the rest of memory from the last two source bytes. The assembler can place two legal bytes after halt and rank the resulting memory patterns by how often they can supply the requested output bytes. Dis starts unused cells at zero, so the search can preserve earlier writes beyond the file and halt as soon as the output is complete. Unshackled uses only rotations and addresses that work across widths. The assembler replays each candidate and checks the full output and halt before accepting a shorter file.

```sh
./chasm -t all -o fast examples/counter.chasm
./chasm -golf -t all -o small examples/counter.chasm
make tests/machine
./tests/machine mu fast.mu
./tests/machine mu small.mu
```

The counter writes program output to standard output and the instruction count to standard error.

For a weighted contest, `-golf=weights.txt` reads `sum` or `unique` followed by 94 whitespace-separated integers in 1..65535, one per graphic ASCII character in ascending order from `!` to `~`. The cost applies to every occurrence or once per distinct byte, respectively. All padding and data count. A large weight discourages a character. Verify any hard exclusions on the finished file. The weighted search can also delay a write to get a cheaper instruction glyph.

For Malbolge, a file with `counts` followed by 94 integers in 0..65535 sets exact byte counts in the same order. Use `-golf=file -t mb` with a closed flag loop. The assembler matches unused positions after the program to legal characters. It fails if the loop or suffix cannot fit.

For either Malbolge target, a `-golf=file` cost file may instead set a fixed I/O schedule. The solver gets the required writes from the assembly. It searches all eight legal glyphs at each source position, propagating constraints through the changing memory, accumulator and input position on every path. A conflict or exhausted search fails the build.

* Start with `schedule` and the byte budget, optionally followed by `!` and forbidden characters.
* Give one whitespace-separated sequence per input column, or one for a closed program. A number counts steps through the next write, including the write. Append `c99` or `d41` for a transfer to that next address, `read` for a read, `sync` for a calculation boundary or `end` for a halt.
* Between the count and suffix, `/n` specifies n reads before the event (zero by default). Use `=v` for the accumulator, `~v` for its low four trits (0..80), or `-` to disallow rotation and crazy operations in the interval. Values apply before an event or after the last calculation for `sync`.
* For empty-input Malbolge, `loop` ends initialization before any output. Give sparse register samples such as `18a0 73c65 201d123` and the halt offset such as `400end`. Offsets count instructions from zero at loop entry. The solver tries unresolved cells as execution reaches them, checking samples, every write and termination. Both pointers must stay within the source during this search.

For example, `schedule 3 2/1 1end` requires one read, a write on step two and a halt on step three. Changing the assembly to require a different result can make that schedule impossible. Ordinary `-golf` searches without a schedule. Unshackled schedules keep both pointers in the source region and discard width-dependent rotations before any use.

The optimizer evaluates closed loops over bytes and pairs, propagates constants, traces bounded inputs and allocates registers. A single-byte function can become a sequence of trit operations or a table indexed by the input. Consecutive `mix` operations can use masks from Malbolge’s memory fill. It can share code and data, reuse encrypted instructions as operands and choose among alternative startup sequences. Dis can encode recurring sequences of up to four output bytes per symbol and share the decoder across phrases. All three targets can print increasing decimal lists from a membership bitmap and a counter. Search is bounded and input-dependent execution costs can vary.

For fixed output with empty input, `read x eof eof` allows the assembler to use EOF as a constant repeatedly. Omit that declaration when the program must ignore arbitrary input. Both modes can reuse operand cells when printing fixed output. The search tracks how each instruction changes the cells available for later reads. It models ternary subtraction on Dis and uses only width-independent rotations on Unshackled. Normal mode can also separate code and data to reduce setup and redirect costs. Searching long outputs can add minutes to assembly time.

For short fixed output with empty input, Malbolge golf mode can search straight-line programs whose data pointer visits any of the 59,049 memory cells. Trials with the same ending share the initial memory fill. Each trial records its own writes so a later instruction can reuse a changed word.

For long, repetitive fixed output, Malbolge golf mode can place two data bytes after the halt. These bytes determine a repeating six-word pattern in memory beyond the file. When a pattern saves space, the assembler also looks for shorter lengths that produce that pattern at different offsets. It widens the search for the final 128 instructions and replays the complete program before accepting a shorter result.

If that search succeeds, the assembler can also revisit the data bank skipped by the opening jump. It preserves every cell the retained instructions read or modified. For each unused cell, it can choose any of the eight legal bytes when the rest of the program first needs the value. It tries up to two memory patterns and, when there are spare instructions before the last output, up to two shorter alignments. This extra search is limited to suffixes of at most 2,048 bytes.

Run `make check` for functional and golf tests. The additional targets are `make stress`, `make flow`, `make scale` and `make bench`. To test external interpreters, set `CHASM_DIS`, `CHASM_MB` and `CHASM_MU` to their executable paths.

## Write a program

```asm
; Copy every byte including zero. Stop at EOF.
again:
    read ch
    beq ch eof done
    write ch
    jmp again
done:
    halt
```

Use one instruction per line. A label ending in a colon may appear alone or before an instruction. Whitespace and commas separate operands. A semicolon starts a comment. Names are case sensitive and use letters, digits and underscores, beginning with a letter or underscore. Labels, registers and flags have separate namespaces. The assembler supplies a final halt on fallthrough. A trailing label also names a halt, even after an unconditional jump.

Assign each register before reading it on every reachable path. Destinations come first. A byte is a decimal number in 0..255, a single quoted byte like `'A'`, or a bare parenthesis. Double quoted strings support `\`, `\"`, `\n`, `\r`, `\t` and `\xHH`. For example, `out "Hi!\n"` emits four bytes.

### Data and control

| Instruction | Effect |
|---|---|
| `lit d value` | Load a byte or the distinct value `eof`. |
| `mov d s` | Copy a scalar or a reference. |
| `read d` | Read a byte or `eof`. |
| `read d count` | Read 1..65535 times and keep the last result. |
| `copy d count` | Read and write each of `count` bytes, keeping the last in `d`. Supply all the bytes. |
| `read d low high` | Optional first instruction. The caller guarantees a byte in the inclusive range on every visit. For example, `read x '0' '1'` accepts ASCII zero or one. No runtime check is emitted. Use plain `read d` when EOF or other bytes are possible. |
| `read d low high eof` | As above, with exactly one byte in the input stream. |
| `read d eof eof` | Optional first instruction for an empty input stream. All reads return EOF. Use only when the caller provides no input. |
| `write s` | Output a byte. Guard with `beq r eof done` if input can end. |
| `out byte`, `newline` | Output a literal byte or a line feed. |
| `out "text"` | Emit a byte string. |
| `add d x y`, `sub d x y`, `mul d x y` | Unsigned byte arithmetic with wraparound modulo 256. |
| `mix d x mask` | Apply Malbolge’s crazy operation to register `x` and a decimal ten-trit word (0..59048). Store the low byte. Here `eof` represents 59048. |
| `div d x y`, `mod d x y` | Integer quotient and remainder. A zero divisor gives quotient 0 and remainder `x`. |
| `beq r s label`, `jeq r s label`, `blt r s label` | Branch on equality (`beq` or `jeq`) or unsigned less-than. The second operand can be a register or byte. |
| `beq s value label` | Branch if a scalar equals a byte or `eof`. |
| `input label` | Read from a stream containing only parentheses. Branch on `)` and fall through on `(`. Supply a character for every read. |
| `jmp label`, `halt` | Jump unconditionally or stop. |
| `flip f` | Toggle flag `f`. Every flag starts at zero. |
| `jbit f label` | Branch on a set flag, preserving it. |
| `bump f label` | Toggle the flag and branch if the new value is one. Chain these to propagate a carry. |

`add`, `sub`, `mul`, `div` and `mod` accept registers and byte literals in either operand position. Check for EOF before arithmetic and register comparisons. The destination may alias a source. The assembler evaluates constant expressions and lowers dynamic byte updates to ternary carry tests. This example increments every input byte.

```asm
next:
    read x
    beq x eof done
    add x x 1
    write x
    jmp next
done: halt
```

### Pairs and stack

| Instruction | Effect |
|---|---|
| `pair d a b` | Allocate a pair whose fields hold the old values of `a` and `b`. |
| `car d p`, `cdr d p` | Read the left or right field of a nonempty pair. |
| `setleft p s`, `setright p s` | Replace one field of a writable pair. Aliases see the update. |
| `null p label` | Branch if the reference is nil. |
| `push s`, `pop d` | Push a value or remove the top value and return it in `d`. |
| `swap d s` | Replace the top with `s` and put its old value in `d`. Use distinct operands. |
| `null K label` | Branch if the stack is empty. |

`N` denotes nil, `Y` is the shared immutable pair of two nils, and `K` names the initially empty stack. `M` is reserved for a reader marker. There are no dynamic type or underflow checks. Use byte comparisons only on scalars. Use `null` on references or `K`, guard projections of possibly empty references, mutate only allocated pairs and pop or swap only on a nonempty stack. The LimitLISP evaluator implements its own nil projection semantics.

Use `read` for arbitrary data. The ordinary Malbolge target follows the reference interpreter's I/O direction and low-byte output. The written Malbolge rules exchange input and output. A general byte program cannot assume a known first byte to distinguish these conventions.

[Malbolge Unshackled](https://esolangs.org/wiki/Malbolge_Unshackled) uses Unicode characters. chasm maps its byte domain to U+0000 through U+00FF. A UTF-8 interpreter such as [Unshackled.c](https://malbolge.org/unshackled/interpreter.html) expects the UTF-8 encoding of those characters. For example, the scalar 255 is U+00FF, encoded as two bytes. A line ending read as `...21` compares equal to 10, and `...22` is EOF.

The first instruction `input leaf (` guarantees an opening parenthesis on entry. This lets Malbolge probe the I/O convention. Under the written convention the probe emits a leading newline. Unshackled skips the probe. [LimitLISP](examples/limitlisp.chasm) links unfinished pairs with `pair K M K` and `pair K N K`. The right field holds the parent. `pending r label` tests for marker `M`. Fill each marked field once and restore the empty stack before ordinary stack operations.

Unshackled can turn a chain of `beq` tests after a `read` into a jump table when each branch emits constants and then stops or returns to the read. An immediate `halt` on unmatched input lets the loader skip unused table entries.

### Sparse input contracts

Place `.input position value ...` before the first label or instruction. Positions count from 1. Each column describes one permitted input. All rows must have the same number of columns, up to 512. A value is a byte literal or `eof`. Unlisted positions are unconstrained. An `eof` at a position means the stream has ended by then. In normal mode, put the input position you want to test first on the first row. Later rows can supply earlier bytes. The assembler falls back to the earliest position if the proposed key cannot separate the replies.

A row can also hold one quoted segment per column, up to 62 bytes each. For instance, `.input 1 "AB" "C"` specifies either `AB` or `C` followed by EOF at position 2. A shorter segment is padded with EOF to the longest segment. Use explicit EOF rows to constrain the end of the longest input.

```
.input 1 'A' 'B' 'A'
.input 3 '1' '2' eof
read tag
read unused
read value
beq value eof short
beq tag 'A' one
out '2'
halt
one:
out '1'
halt
short:
out '?'
halt
```

For example, `Ax1`, `By2` and `A` print `1`, `2` and `?` respectively. The middle byte is free. The first and third bytes must match the **same column**. Like a range on `read`, the contract is a caller guarantee. The declaration performs no reads or runtime validation. For batch input, the optimizer can omit reads or reorder them relative to output. Omit the declaration if interaction or input consumption matters. Omit bounds on `read` when using this declaration.

The assembler can compare a shared input filter with separate output paths for small sets of inputs. For larger sets of short keys, Unshackled can combine trits from multiple reads into one jump address. The optimizer checks every declared column for conflicting outputs. Use only contracts that hold for every permitted input.

### What can the register language express?

A register can hold the head of a stack. Initialize it with `mov left N`, push a symbol with `pair left symbol left`, and test for an empty stack with `null left empty`. For a nonempty stack, `car symbol left` followed by `cdr left left` pops the symbol. A second register gives an independent stack.

These stacks can represent the tape on either side of a Turing machine’s head. Keep the scanned symbol in a register. On a right move, push the written symbol onto the left stack and pop the right stack for the new symbol, using a blank if empty. A left move exchanges the roles. Labels and byte tests encode the finite control. This proves universality of the abstract register language with unbounded pairs and program space. Actual builds have the [limits below](#staying-within-budget).

## Run LimitLISP

The input encodes one pair of a program and an argument. Nil is `)`. A pair is `(` followed by its two subtrees with no extra closing delimiter. The example below duplicates its argument. Each invocation returns `(())())`.

```sh
cd examples
t='(((()))())())'
p=$(cat limitlisp.lisp)
printf '%s' "$t" | dis limitlisp.dis
printf '(%s%s' "$p" "$t" | mb limitlisp.mb
printf '(%s(%s%s' "$p" "$p" "$t" | mb limitlisp.mb
```

The first invocation executes the program directly. The second runs the evaluator on it. The third runs one evaluator on another evaluator on the program. The assembly comments give the complete tree encoding, the evaluator in conventional notation and a two-stack simulation. The abstract language permits unbounded trees. The Dis and Malbolge programs have fixed pools. The Unshackled program can acquire new pages.

## Staying within budget

- Prefer flags for finite state, `bump` for carry chains and `input` for guaranteed parenthesis streams. Reuse a pair with a field update when its old value can be discarded. A stack is a good fit for temporary storage because entries are reclaimed.
- Put common paths in fallthrough order. Keep related accesses to the same pair together so the Malbolge backend can reuse its pointer. Minimize simultaneously live values and distinct constants.
- The general register allocator recycles local names. Arithmetic uses up to four additional temporaries within a limit of 60 names before allocation.
- Compact Unshackled programs have 54 gates and up to 7,553 thread cells. The compact linker uses a 16,384-item buffer and up to 60 blocks.
- Use `-t mu` for programs that exceed the fixed layouts. Unshackled can emit direct streams and straight-line byte I/O without a thread. Larger linked programs can use 128 gates and up to 512 code pages of 59,049 cells each. Host memory, call depth and the current 1 GiB output buffer limit can bind first. These limits apply at assembly time. Heap pages grow independently at runtime.
- The assembler reports slots for each fixed pool. Zero means no pool was requested. Keep allocated pairs plus peak live stack entries within the reported capacity, including traversal during output. There is no pair garbage collector. By default Malbolge halts on exhaustion and Dis leaves collisions unchecked.
- Put `.onfull loop` before an ordinary heap listing to loop silently on exhaustion. This preserves any output already written. Dis reserves a slot and marks the next pair’s right field with zero. When the descending stack reaches it, that zero replaces the normal carry selector. This check needs the direct Dis layout. Malbolge uses its existing allocator limit. Unshackled keeps growing.

## Interpreter compatibility

Both modes require legal source instructions and defined execution on the declared input domain. A finite task must halt normally. An intentional loop may run forever. The input promises above apply in both modes, including repeated reads at EOF.

- [Dis](https://malbolge.org/dis/) uses 59,049 cells. Uninitialized cells are zero, unrecognized runtime opcodes do nothing and the pointers wrap. Input returns 59048 at EOF. Output of 59048 halts.
- [Malbolge](https://www.lscheffer.com/malbolge_interp.html) uses 59,049 cells and Olmstead’s reference I/O convention. `/` reads a byte or 59048 at EOF and `<` writes the low byte. The [written description](https://www.lscheffer.com/malbolge_spec.html) exchanges the two instructions. See the tree reader for the limited dual convention.
- [Malbolge Unshackled](https://esolangs.org/wiki/Malbolge_Unshackled) uses character I/O and variable rotation widths. Observable results must be independent of the permitted width choices. A discarded intermediate value may vary. A fixed 20-trit run alone cannot establish portability.

For both Malbolges, chasm requires at least two source instructions after whitespace removal. Instruction fetches and translation table lookups must use graphic ASCII (33 through 126). This includes the cell at the jump destination before the pointer advances. Ordinary data can lie outside this range.

The tests exercise particular inputs and width choices. They cannot certify every path or interpreter.

## Provenance and license

The assembler builds from the C files in this repository and the standard C library. OpenMP is optional. No external assembler, interpreter implementation or generated code template is bundled. The instruction residues and [substitution table](cipher.h) are machine constants from the [Malbolge instruction set](https://www.lscheffer.com/malbolge_spec.html). The three bundled LimitLISP images are generated from the included assembly source. External interpreters used for validation remain separate.

The assembler, tests, examples and bundled example images are distributed under the [GNU General Public License, version 3 only](LICENSE), without warranty. The assembler source headers identify the copyright holder. The example images and the parentheses-only evaluator use the same license. Their formats have no comment syntax for a license header.
