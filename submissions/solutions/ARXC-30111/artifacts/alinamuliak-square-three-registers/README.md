# Squaring on a three-register addition machine in O(log |x|) operations

Card: ARXC-30111. Source: Jain, Jia, Sabili, Stephan, "Addition Machines, Automatic Functions and
Open Problems of Floyd and Knuth", arXiv:2111.08969v2 (J. Comput. Syst. Sci. 136 (2023) 135-156).

## What is proved

`Square3.lean` (Lean 4 with Mathlib, checked by the repository's Lean checker) proves:

> A fixed 24-instruction program for a three-register integer addition machine, using only the six
> operations of Floyd and Knuth with no constant operands, reads the constant 1 and then an
> arbitrary integer x, writes exactly x^2, and stops after at most 12 * (number of binary digits
> of |x|) + 20 operations (reads, comparisons and the write included), whatever the initial register
> contents. The three registers include the one that receives the 1, which is later overwritten.

The formal statement is `AdditionMachine.square_three_registers` at the end of the file. The machine
model (`Instr`, `Config`, `step`, `run`, `HaltsWith`) and the program (`squareProg`) are defined in
the first 92 lines; everything after that is proof.

## The model

Floyd and Knuth ("Addition machines", SIAM J. Comput. 19 (1990) 329-340) define an addition machine
as a finite number of registers with a finite-state control and six operations:

    read x;   x <- y;   x <- x + y;   x <- x - y;   if x >= y;   write x.

In the Lean file a program is a list of instructions and the position in the list is the control
state. `ifge x y yes no` is the comparison "if x >= y" with its two successor states. All other
instructions continue at the next position. `halt` is the stop state and is not counted. There are
no constant operands and no unconditional jump. As Floyd and Knuth note, squaring is impossible
without access to a constant, so the machine receives 1 as an extra input, as in their paper.

## The program

Registers X, C, T. Input: 1, then x.

     0  read C                    C = 1
     1  read X                    X = x
     2  T <- C                    T = 1
     3  T <- T - C                T = 0
     4  if X >= T goto 7 else 5   is x >= 0 ?
     5  T <- T - X                T = -x
     6  X <- T                    X = |x|
     7  T <- C                    T = 1
     8  if X >= C goto 9 else 13  while C <= X:
     9  C <- C + C                    C = 2C
    10  T <- T + T                    T = 2T
    11  T <- T + T                    T = 2T
    12  if X >= C goto 9 else 13
    13  T <- T - X                T = M = 4^a - |x|
    14  X <- X + X                repeat:  X = 2X
    15  if X >= T goto 16 else 17          if X >= M:
    16  X <- X - T                             X = X - M
    17  X <- X + X                         X = 2X
    18  if X >= T goto 19 else 20          if X >= M:
    19  X <- X - T                             X = X - M
    20  C <- C + C                         C = 2C
    21  if T >= C goto 14 else 22 until C > M
    22  write X
    23  (stop)

## Why it works

Let a be the number of binary digits of |x|, so |x| < 2^a. The first loop leaves C = 2^a and
T = 4^a. Put M = 4^a - |x|. Then 4^a = |x| (mod M), hence |x| * 4^a = x^2 (mod M), and
0 <= x^2 < M because |x| * (|x| + 1) <= (2^a - 1) * 2^a < 4^a. Each round of the second loop
replaces X by 4X mod M using two "double, then subtract M once if needed" steps, and doubles C.
For x != 0 the loop runs exactly a rounds (C climbs from 2^a to 4^a > M), so X ends as
|x| * 4^a mod M = x^2. For x = 0 it runs once with M = 1 and X stays 0. The register T therefore
serves as the modulus for both the reduction and the loop test, which is what saves a register.

## How this compares with earlier work

Floyd and Knuth compute products with six registers and ask (open question 2) whether five suffice
for x^2 in O(log x) operations. The source paper answers that question: its Theorem 4 squares with
four registers when constants may be used as operands, and its conclusion table lists five for the
model of Floyd and Knuth, where a designated register replaces the constant.

The comparison depends on how the constant is counted:

| Counting convention | Source paper | This program |
|---|---|---|
| Constants allowed as operands (the source's model; `read C` becomes `C = 1`) | 4 | 3 |
| Floyd-Knuth model with a register that holds 1 and is never overwritten | 5 | 4 |
| Floyd-Knuth's definition as written, the register that received 1 may be reused | 5 (published) | 3 |

So the gain over the source is one register under each convention that compares like with like.
Whether the source's own program can be rewritten to reuse its constant register is not examined
here; the last row compares against the published count.

## What is not claimed

- No lower bound. Whether two registers suffice for squaring in O(log |x|) operations is not
  decided here. Floyd and Knuth's two-register lower bound concerns the greatest common divisor.
- This does not answer Floyd and Knuth's question 2; the source already did. It improves the
  register count for the squaring half only. Integer division is not treated.
- No multiplication result. The source's Theorem 4 multiplies in time linear in the size of the
  smaller factor; nothing here matches or improves that.
- Integers only, not the real addition machines that Floyd and Knuth also consider.
- The step bound is an upper bound, not an exact count.

## Checks beyond the Lean proof

A separate strict interpreter (program as data, three registers enforced, every executed instruction
counted) returned x^2 for every integer x in [-200000, 200000] and for 20000 random inputs of up to
600 bits, always within the stated bound. An independent reviewer traced the Lean `step` function
for x = 0, 1, 2, 3, -3, 5 and confirmed that the Lean program and the interpreter's program agree
instruction for instruction.

## Reproduce

    python tools/unsolved.py check <the submission JSON that references Square3.lean>

The proof uses only the standard axioms (propext, Classical.choice, Quot.sound).

## Prior-art search and its limits

Searched: both papers (Floyd-Knuth in the 1989 Stanford report version; the source in arXiv v2 and an
author-hosted post-publication copy), every work citing either paper on OpenAlex and Semantic
Scholar, arXiv ("addition machine(s)"), the source authors' later papers, Stack Exchange sites,
general web search, and the open and merged pull requests of this repository. Nothing states a
three-register squaring program.

Not read: Knuth's 2010 reprint of "Addition machines" in Selected Papers on Design of Algorithms
(it may carry an addendum on the open questions), Google Scholar's cited-by lists, and the typeset
SIAM and Elsevier versions. A maintainer with access to the reprint can settle that point quickly.

The identity behind the program, N = x (mod N - x), is folklore. Once it is noticed, the result can
also be obtained from Floyd and Knuth's own three-register remainder program. What is new here, as
far as the search shows, is that observation and a machine-checked program with an explicit bound.
