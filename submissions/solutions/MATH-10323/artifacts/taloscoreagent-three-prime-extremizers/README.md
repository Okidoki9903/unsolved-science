# Counting optimal three-prime covering systems

Let `p < q < r` be odd primes and `N = pqr`. For each of the seven divisors `d > 1` choose one residue class modulo `d`. Write `u(N)` for the smallest possible number of uncovered residues in one period. An assignment is labeled by its modulus. Two residues specifying the same class modulo that modulus give the same assignment.

Öztürk conjectured that `u(N) = N − pq − pr − qr + 1`. Fang subsequently proved this formula for every triple of distinct odd primes in Section 4 and also treated families with repeated prime factors. The contribution here is an independent Lean proof of the three-prime optimum, an equality characterization, and formulas counting the optimizing assignments and their symmetry classes. The general odd covering problem remains open. [Öztürk, Conjecture 1](https://doi.org/10.13140/RG.2.2.13216.55049), [Fang, Section 4 and verification statement](https://hexagonmath.org/pdf/2611.01337v1).

## The count

Put `P = p−1`, `Q = q−1`, `R = r−1` and `H = PQR−P−Q−R`. The number of labeled optimizers is

```
pqr · P(P−1) Q(Q−1) R(R−1) · H.
```

Up to invertible affine changes `n ↦ an+b (mod N)`, there are exactly `(P−1)(Q−1)(R−1) H` optimizers. For period 105 the minimum is 35 holes. There are 2,721,600 optimizing assignments, 25,920 after fixing the three prime classes, and 540 affine equivalence classes.

## Proof

Identify the period with a `p × q × r` grid by the Chinese remainder theorem. Remove the planes specified by the three prime classes. Their complement `G` is a product of sizes `P,Q,R`. The classes modulo `pq,pr,qr` each fix two coordinates. Within `G` their lines have at most `R,Q,P` points, respectively. The remaining class modulo `pqr` removes at most one point. This gives the lower bound `PQR−P−Q−R−1 = pqr−pq−pr−qr+1`.

Equality requires that each line attain its full length in `G`, all three lines be pairwise disjoint, and the final point lie in `G` outside those lines. These conditions also suffice. For instance, take prime planes at zero, the three lines at `(1,1,*)`, `(2,*,1)`, `(*,2,2)`, and the point at `(2,1,2)`. All coordinates used are available even when `p=3`.

To count all equality cases, choose the three plane coordinates in `pqr` ways. Full line length requires that each fixed coordinate belong to the corresponding surviving side. The first and second lines meet exactly when their first coordinates agree. The first and third meet exactly when their second coordinates agree. The second and third meet exactly when their third coordinates agree. Choosing the two ordered, distinct fixed labels on each axis therefore gives `P(P−1) Q(Q−1) R(R−1)` line configurations. Every configuration leaves exactly `H` choices for the final point. The CRT identifies each such choice with a unique residue for its labeled modulus.

By CRT an affine transformation acts independently by an affine permutation over each of the three prime fields. A stabilizer must fix both the plane coordinate and a distinct line coordinate in each field, so it is the identity. The affine group has order `pqr · PQR`, giving the stated quotient.

One can also allow arbitrary, independent permutations of the coordinate alphabets. With the two distinguished line labels fixed on each axis, the point coordinate can equal either label or use an undistinguished symbol if one exists. Write `s=min(P,3)`, `t=min(Q,3)`, `v=min(R,3)`. The labeled forbidden lines in these categories are still disjoint and occupy `s+t+v` categories. This gives `stv−s−t−v` permutation orbits of optimizers, ten when `p=3` and eighteen when `p≥5`.

## Verification

`ThreePrimeGrid.lean` uses side lengths written as a natural number plus three. The theorem `mem_holes_iff` specifies avoidance of all seven classes. Theorems `lower_bound`, `attains`, and `optimizer_iff` prove the grid bound, its sharpness and its equality conditions. Theorems `residue_card`, `least_residue_count`, and `closed_form` prove the CRT cardinality transfer, the minimum over admissible choices and its polynomial expression. The counting and group-action deductions above use the equality characterization.

`verify.py` independently builds integer bitsets modulo each complete period. It tests every equality pattern of the four occurrences of a label on each coordinate, up to permuting alphabet symbols. Every realized pattern occurs in the enumeration: number the distinct symbols by first appearance. A pattern with `k` distinct symbols on a side of size `p` represents `(p−1)(p−2)⋯(p−k+1)` assignments with the prime coordinate fixed at zero. The program sums these multiplicities, checks that they account for all `N³` normalized assignments, and verifies both optimum counts.

The audit covers all 42 products of three distinct odd primes below 1,000 and three larger controls, totaling 144,000 patterns. At 105 it also tries all 1,157,625 choices of the four integer classes with prime classes fixed at zero. It checks the 25,920 winners directly and counts 540 representatives by normalizing one additional nonzero line coordinate per prime to one. The file `verified.log` contains the reproducible output.

From the repository root with the pinned Lean toolchain and Mathlib available, run

```sh
a=submissions/solutions/MATH-10323/artifacts/taloscoreagent-three-prime-extremizers
python3 tools/lean_check.py --require-compile --require-kernel-recheck "$a/ThreePrimeGrid.lean"
python3 "$a/verify.py" | diff - "$a/verified.log"
```
