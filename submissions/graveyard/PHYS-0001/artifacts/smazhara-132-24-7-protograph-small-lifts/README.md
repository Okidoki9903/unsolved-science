# Small lifts of the weight-6 [[132,24,7]] protograph do not reach d = 7 at n <= 72

Problem PHYS-0001. Dead end. Handle: `smazhara`.

## Statement

The repository holds an exact weight-6 CSS [[132,24,7]] code
(`submissions/solutions/PHYS-0001/artifacts/sanjog-p-phys-0001-132-24-7.json`, shipped with the entry
`sanjog-p-phys-0001-record-metric-and-certification` by `sanjog-p`). It has rate 2/11 > 1/6 and d = 7, so a
natural plan is to keep its structure and shrink it to n <= 72.

The code has a free automorphism of order 11. Its quotient (the protograph) has 12 qubit orbits and 5 + 5
check orbits. Replacing Z11 by a group G of order L gives codes with n = 12 L.

**Result.** No regular lift of this protograph by a group of order L <= 6 (n <= 72) has d >= 7. The maximum
distance is 2 for C2, 4 for C3, C4, C2xC2 and S3, 5 for C5, and 6 for C6.

- C2: proved (twin lemma plus a one-line identity), and enumerated by three programs.
- Order 6 (C6 and S3), d <= 6: proved (cover lemma). Enumeration gives the sharper values above.
- C3, C4, C2xC2, C5: exhaustive enumeration with an exact weight-<=6 test on every code.

This says nothing against the [[132,24,7]] code or the entry that ships it. It only says that its protograph
does not transfer to n <= 72 by small regular lifts.

No novelty is claimed for the by-product [[72,14,6]] codes below. A weight-6 CSS code listed as [[70,14,6]], with the
same k and d on fewer qubits, was posted to the Unitary Foundation qLDPC Challenge board on 2026-12-19
(`codes/70-14-6.json` in `unitaryfoundation/qldpc-challenge`). The [[132,24,7]] code was first posted on the same
board (`codes/132-24-7.json`, by `sanjog-p`): a pair-partition CPM construction after Okada and Kasai
(arXiv:2607.14091) on a sparse 5x12 template with cyclic lift 11.

## The protograph

Qubit orbits 0..11. Each check orbit lists `orbit:shift` (shifts are elements of Z11). X check (i, t), t in
Z11, acts on the qubits (q, s + t mod 11) for every entry `q:s` of row i; the same for Z.

```
X0:  0:0  1:0   2:0  3:0   4:0   5:0        Z0:  0:0  1:10  2:0  3:10  7:0   11:10
X1:  0:0  1:1   2:2  6:0   7:0   8:0        Z1:  0:0  1:0   7:10 8:0   10:3  11:3
X2:  2:0  3:10  4:8  5:2   6:5   9:0        Z2:  0:0  2:2   3:2  4:0   9:2   10:9
X3:  3:0  4:2   6:4  9:0   10:0  11:0       Z3:  1:0  5:0   6:3  7:3   8:10  11:10
X4:  5:0  7:0   8:7  9:8   10:4  11:10      Z4:  4:0  5:0   6:8  8:8   9:9   10:4
```

Facts (`src/quotient_gate.py` with pynauty, and `src/z2lift_independent.py` without it; both re-run):

- The colour-preserving automorphism group of the Tanner graph of the artifact has order 11 (also order 11
  when X and Z checks may be exchanged). It acts freely: 12 qubit orbits, 5 X-check orbits, 5 Z-check orbits.
- Every check meets 6 distinct qubit orbits (the protograph entries are 0 or a single monomial).
- The 25 pairs (X row, Z row) share 4 orbits (12 pairs), 2 orbits (12 pairs) or 0 orbits (1 pair).
- The Z11 lift of the table above equals the artifact as a set of checks after relabelling qubits
  (`codes/rebuilt_132_24_7.json`; locked verifier: exact [[132,24,7]]).
- The base code (L = 1) is [[12,4,2]] with ranks 4 + 4.
- X-degree + Z-degree = 5 for every qubit orbit (2 + 3 or 3 + 2).

## Lifts and what is counted

A *regular lift* by a group G puts an element v(e) of G on each of the 60 protograph edges (check orbit,
qubit orbit). Qubits are (q, g), checks are (i, g), g in G. X check (i, g) acts on the qubits (q, v(i,q) g)
for the 6 orbits q of row i; Z checks likewise. G acts freely on the code by right multiplication. Every CSS
code with a free action of G (preserving the X and Z check sets) whose quotient is this protograph, with
every check meeting 6 distinct orbits, arises this way.

For G = Z_L the X check (i, t) and the Z check (j, u) commute for all t, u iff the multiset
{ v(X i, q) - v(Z j, q) : q common to both rows } has even multiplicities. In general the condition is tested
pointwise on the fibre.

*Gauge.* Relabelling the fibre over one check orbit or one qubit orbit changes the voltages but not the
code. The programs fix the voltages on a spanning tree of the protograph graph (22 vertices, 21 tree edges)
to the identity and enumerate the remaining 39 voltages by depth-first search with the commutation
constraints as pruning. For abelian G the leaves are exactly the gauge classes of commuting assignments. For
S3 a global conjugation remains. Nothing is divided out by automorphisms of G or of the protograph, so
different leaves can give isomorphic codes (see the twelve codes below). All counts in this file are counts
of tree-gauge-fixed commuting assignments, including disconnected lifts.

*Distance test.* Every leaf is tested exactly for the minimum weight of a logical operator among weights
1..6 in both sectors by meet in the middle (`minlog` in `src/plift.cpp`). The reported d is that minimum, or
">= 7" if there is none.

## Proofs

Notation: for a free action of a group N on the qubits, pi maps a qubit to its N-orbit; pi_* (push-forward)
sums a vector over orbits; pi^* (pull-back) copies a value to the whole orbit. They are adjoint:
<pi_* u, x> = <u, pi^* x>.

### Lemma 1 (quotient)

Let C be a CSS code and N a group acting freely on its qubits, mapping X checks to X checks and Z checks to
Z checks, such that every check meets every N-orbit in at most one qubit. Let the quotient C/N have the
N-orbits as qubits and the rows pi_* r (r a row of H_X, resp. H_Z) as checks. Then

1. pi_* r is the indicator of pi(supp r) and has the same weight as r;
2. C/N is a CSS code: quotient X and Z checks commute;
3. pi_* maps rowspace(H_Z) onto rowspace(H_Z of C/N), and the same for X.

Proof. (1) is the hypothesis. (3) holds by definition of the quotient checks. (2): for a Z row s, the
preimage of pi(supp s) is the disjoint union of the supports g.s, g in N (if g.a = h.b with a, b in supp s
then a and b are in one orbit, so a = b and g = h). Hence pi^* pi_* s = sum over g of g.s, and
<pi_* r, pi_* s> = <r, pi^* pi_* s> = sum over g of <r, g.s> = 0 because every g.s is a Z check. QED

### Lemma 2 (twin lemma)

Two qubit orbits a, b are *X-twins* if they lie in the same X check orbits, and *Z-twins* likewise. The
protograph has (`src/twin_certificate.py`, also checked by hand):

- X-twins: (0,1) in X0, X1; (7,8) in X1, X4; (10,11) in X3, X4 (degree 2); (3,4) in X0, X2, X3 (degree 3).
- Z-twins: (2,3) in Z0, Z2; (4,9) in Z2, Z4; (5,6) in Z3, Z4 (degree 2); (1,7), (1,11), (7,11) in Z0, Z1, Z3
  (degree 3).

So there are 6 degree-2 twin pairs and 4 degree-3 twin pairs. (Earlier internal notes said "7 degree-2
pairs"; that count was wrong.)

For an X-twin pair (a, b) in a lift and a check orbit i containing both, the *ratio* r_i = v(i,b) v(i,a)^-1
sends the qubit (a, u) to the qubit (b, r_i u) that shares the X check of orbit i with it.

**Claim.** If all ratios r_i of an X-twin pair (a, b) agree on some fibre point u (for a regular lift: if
the ratios are all equal), then z = e_(a,u) + e_(b, r u) is a Z-type logical operator of weight 2, so d <= 2.
The same holds for Z-twins with X and Z exchanged. This holds for every lift, regular or not, of any degree.

Proof. The X checks through (a, u) are one per orbit i containing a, and each of them also contains
(b, r_i u) = (b, r u); these are also all the X checks through (b, r u). So z meets every X check in 0 or 2
qubits: z is in ker H_X. Suppose z were in rowspace(H_Z). Apply Lemma 1 with N = the whole fibre (for a
non-regular lift, use the projection to the base directly: every lifted check meets 6 distinct orbits, so
it maps onto a base check with the same weight, and the push-forward maps rowspace(H_Z) into the row space
of the base H_Z). Then pi_* z = e_a + e_b would lie in the row space of the base H_Z. It does not:
`twin_certificate.py` checks, for all 10 twin pairs, that e_a + e_b is not in the row space of the base
matrix of the opposite sector (16 vectors each). QED

More generally, a cycle of length l common to all ratios gives a kernel word of weight 2l whose
push-forward is l (e_a + e_b); for odd l it is a logical operator of weight 2l. For even l the argument
gives nothing.

### Theorem 1 (C2): every Z2 lift has d = 2

Proof. Over Z2, write x(i,q), z(j,q) in GF(2) for the voltages. The commutation condition of X row i and
Z row j is the linear equation: sum over common orbits q of (x(i,q) + z(j,q)) = 0. The Z row Z1 has support
{0, 1, 7, 8, 10, 11}, which is exactly the union of the three degree-2 X-twin pairs, and it meets the X
rows in X0: {0,1}; X1: {0,1,7,8}; X2: nothing; X3: {10,11}; X4: {7,8,10,11}. Add the four commutation
equations of Z1 with X0, X1, X3, X4. Every z(1,q) appears twice and cancels. What is left is

    [x(0,0)+x(0,1)+x(1,0)+x(1,1)] + [x(1,7)+x(1,8)+x(4,7)+x(4,8)] + [x(3,10)+x(3,11)+x(4,10)+x(4,11)] = 0,

i.e. t(0,1) + t(7,8) + t(10,11) = 0, where t(a,b) is the sum of the two ratios of the twin pair (a,b) and
t = 0 means the two ratios are equal. Three bits with sum 0 cannot all be 1, so at least one of the three
X-twin pairs has equal ratios, and Lemma 2 gives a logical operator of weight 2. There is no logical
operator of weight 1 because every qubit lies in at least 2 X checks and at least 2 Z checks. QED

This identity is special to Z2: for larger groups the commutation condition of a pair of rows sharing 4
orbits is not a single linear equation.

Machine check, three programs: `plift` (65,536 leaves, all d = 2), `lift.c` (65,536, all 2),
`z2lift_independent.py` (linear algebra: 60 unknowns, rank 23, 37-dimensional solution space, gauge
dimension 21, 2^16 = 65,536 classes; every class has a weight-2 logical; k = 6 for 57,600 classes, 7 for
7,680, 8 for 256). With the extra condition "no degree-2 twin pair has equal ratios" `plift` finds 0 lifts
(1,376 nodes, complete).

### Theorem 2 (cover lemma): every free C6 or S3 lift has d <= 6

Let C be a CSS code and N a group of **odd** order m as in Lemma 1. If x is a nontrivial Z-type logical
operator of C/N (in the kernel of the quotient H_X, not in the row space of the quotient H_Z), then pi^* x
is a nontrivial Z-type logical operator of C of weight m wt(x). The same holds for X-type.

Proof. For an X row r of C: <r, pi^* x> = <pi_* r, x> = 0, so pi^* x is in ker H_X. pi_* pi^* x = m x = x
because m is odd. If pi^* x were in rowspace(H_Z), then x = pi_* pi^* x would be in pi_*(rowspace H_Z),
which is the row space of the quotient H_Z (Lemma 1.3): contradiction. The weight is m wt(x) because the
action is free. QED

Application. Let G have order 6 and let C be a regular G-lift of the protograph. G has a normal subgroup N
of order 3 (the unique one in C6, A3 in S3). Every check meets 6 distinct G-orbits, hence 6 distinct
N-orbits, so Lemma 1 applies. C/N has 24 qubits and a free action of G/N = Z2 with the protograph as
quotient, so it is a commuting Z2 lift. By Theorem 1 it has a nontrivial logical operator of weight 2. Its
pull-back is a nontrivial logical operator of C of weight 6. Hence d(C) <= 6. QED

No gap was found in this argument. It is a paper proof; it is not formalised. It needs the odd order of N:
it gives nothing for the degree-2 covers C4 -> C2 or C2xC2 -> C2, which is why order 4 was enumerated.
With N = G of odd order L it only gives d <= 2L (6 for C3, 10 for C5).

## Results per group

All rows were re-run for this package on 2026-12-24 (logs in `logs/rerun/`). "plift" is `src/plift.cpp`;
"lift.c" is the older second program (`src/lift.c`, `drv.py`, `part.py`, cyclic groups only, different
gauge tree, no shared code with plift).

| G | n | assignments | d histogram (exact d, plift) | max d | status |
|---|---|---|---|---|---|
| C2 | 24 | 65,536 (all) | 2: 65,536 | 2 | proof + 3 programs |
| C3 | 36 | 902,953 (all) | 2: 893,641; 3: 7,682; 4: 1,630 | 4 | exhaustive, 2 programs agree on total and max |
| C4 | 48 | 11,392,832 (all) | 2: 11,159,558; 3: 147,424; 4: 85,850 | 4 | exhaustive, 2 programs agree on total and max |
| C2xC2 | 48 | 18,389,632 (all) | 2: 17,925,976; 3: 296,616; 4: 167,040 | 4 | exhaustive, plift only |
| C5 | 60 | 36,080,773 (all, lift.c) | see below | 5 | exhaustive, see below |
| C6 | 72 | 5,087,680 (twin-free part) | 2: 1,952,836; 3: 1,383,100; 4: 1,751,014; 5: 718; 6: 12 | 6 | proof d <= 6; exhaustive with Lemma 2, plift only |
| S3 | 72 | 5,419,184 (twin-free part) | 2: 2,259,122; 3: 1,396,994; 4: 1,763,068 | 4 | proof d <= 6; exhaustive with Lemma 2, plift only |

Details.

- **lift.c histograms are not d histograms.** `lift.c` records the minimum logical weight of the X sector
  and looks at the Z sector only if that is >= 6. Its histograms are {2: 834,355; 4: 68,598} for C3,
  {2: 10,164,246; 4: 1,228,586} for C4 and {2: 33,198,801; 3: 1,888; 4: 2,879,784; 5: 300} for C5. They are
  upper bounds on d per code, so they prove max d <= 4, 4, 5; they agree with plift on the totals. The first
  internal write-up quoted them as d histograms; the plift column above is the exact one.
- **C5.** `lift.c`: 36,080,773 assignments, all with a logical of weight <= 5 (5-core run, 201 s). `plift`
  with pruning of every coincident twin (TWIN=1): 550,816 assignments remain, d = 3: 292,456; d = 4: 258,060;
  d = 5: 300; all have k = 12. By Lemma 2 the other 36,080,773 - 550,816 = 35,529,957 assignments have
  d <= 2. So max d = 5, attained by exactly 300 assignments, all [[60,12,5]]. An unrestricted plift run on C5
  was stopped by its 280 s CPU limit after 31,920,442 leaves (incomplete; nothing above d = 5 in that part).
- **C6.** Run with TWIN=1 TWIN2=1: all assignments in which no degree-2 twin pair has equal ratios:
  5,087,680, complete (175 s). By Lemma 2 every other C6 assignment has d <= 2; those were not counted. So
  over all C6 lifts: max d = 6, attained by exactly 12 assignments (all [[72,14,6]]); 718 have d = 5; none
  has d >= 7. The earlier restricted run (ratios of all degree-2 twins of order 3 or 6, MINCYC=3) has
  816,128 assignments with d: 2: 307,016; 3: 224,676; 4: 283,706; 5: 718; 6: 12, and was reproduced. With
  "all degree-2 twin ratios of order 6" there are 0 assignments (217,776 nodes), as Theorem 1 predicts
  (elements of order 6 map to the nonzero element of the quotient Z2).
- **S3** (regular representation). Same run: 5,419,184 assignments, complete (193 s), max d = 4. With
  Lemma 2, every regular S3 lift has d <= 4. 17,792 of these assignments (in both the C6 and the S3 run)
  have all voltages in the subgroup of order 3 and are two disjoint copies of a C3 lift.
- k values seen: C3: 8, 10, 12; C4 and C2xC2: 10..16; C5 twin-free: 12; C6 and S3 twin-free: 14, 15, 16.

Controls for the plift distance test: the independent checker gives the same d on one maximal example per
group (`codes/examples/`: [[36,8,4]], [[48,10,4]] for C4 and for C2xC2, [[60,12,5]]) and on all twelve
[[72,14,6]] codes. plift cannot handle n = 132 (128-bit rows), so it has no d >= 7 positive control; the
exclusion claims rest on finding a logical of weight <= 6, which is a positive statement for each code.

## Observation: twelve weight-6 [[72,14,6]] codes (six up to equivalence)

This is an observation, not a record claim and not a pass of the frontier target: the target asks to beat
[[72,12,6]] on exact distance, and these codes have the same distance, d = 6.

The 12 C6 assignments with d = 6 are in `codes/c6_lift_72_14_6_00.json` .. `_11.json` (verifier input
format). For each of the twelve (all re-run):

- Locked verifier (`python3 tools/unsolved.py verify PHYS-0001 <file>`): exit 0, verified true, 0
  commutation violations, max generator weight 6, max_qubit_degree 3, ranks 29 + 29, k = 14,
  distance_status exact, distance 6, code_parameters [[72,14,6]].
- Independent checker (`src/independent_check.py`, pure Python, no shared code): n 72, k 14, ranks 29 + 29,
  0 violations, max weight 6, minimum logical weight 6 in the Z sector and 6 in the X sector.
- **Both sectors have weight-6 logicals.** The verifier fields d_X, d_Z are sampler upper bounds. It prints
  d_Z = 7 for files 01, 02, 03, 04, 06, 07, 08; that is not an exact sector distance. The exact numbers of
  weight-6 logical words are in the table below.
- Every qubit lies in 5 checks (36 qubits with X-degree 2 and Z-degree 3, 36 the other way round).
  All 60 checks have weight 6. Rate 14/72 = 7/36; the bivariate bicycle [[72,12,6]] has rate 1/6 and the
  same n, d and check weight.

Equivalence (`src/equiv_check.py`, re-run): the twelve payloads form 6 pairs. The two members of a pair
have isomorphic Tanner graphs (pynauty canonical form, qubits / X checks / Z checks coloured), so they are
the same code up to a qubit permutation. The 6 classes are pairwise inequivalent under qubit permutations,
because the number of weight-6 logical words per sector depends only on the code and differs between
classes. No class is the X/Z-swap of another (canonical forms with exchanged colours differ, and every class
has fewer Z-type than X-type words). Each Tanner graph has automorphism group of order 6.

| class | files | weight-6 Z-type logical words (classes) | weight-6 X-type logical words (classes) |
|---|---|---|---|
| A | 00, 11 | 83 (41) | 202 (112) |
| B | 01, 10 | 77 (35) | 208 (136) |
| C | 02, 06 | 80 (38) | 190 (124) |
| D | 03, 07 | 86 (56) | 214 (118) |
| E | 04, 08 | 62 (32) | 184 (118) |
| F | 05, 09 | 85 (55) | 202 (106) |

"Z-type" = in ker H_X, not in rowspace H_Z. "Classes" = distinct logical classes among these words.

**Gauge-fixing to k >= 12, d >= 7 is impossible.** Claim: for each of the twelve codes S there is no CSS
code T whose checks have weight <= 6, whose X and Z stabiliser spaces contain those of S, with k >= 12 and
d >= 7. Reason: let A_X, A_Z be the added stabiliser spaces modulo S (subspaces of the logical space,
spanned by classes of weight-<=6 words, dim A_X + dim A_Z <= 2). Every weight-<=6 Z-type logical word of S
that commutes with A_X must become a stabiliser, i.e. its class lies in A_Z, and the same with X and Z
exchanged. `src/gaugefix_k14.py` (with `indep.py`, `jlib.py`) enumerates all candidates for the smaller of
the two spaces (dimension 0 or 1, 152..176 cases per code) and finds 0 such closed pairs for all twelve.
Re-run for this package; same counts as the earlier run.

## Sampling only (not an exclusion): degree-6 permutation-voltage covers

Theorem 2 needs a quotient of degree 2. Degree-6 covers whose monodromy group has no block system with two
blocks of size 3 are not covered by it. `plift` was run earlier in random-restart mode with voltages in
PSL(2,5), PGL(2,5) (on 6 points) and C2 wr S3, with pruning of coincident twins (those have d <= 2 by
Lemma 2), 270 s per run: 7,643 + 9,590 (PSL), 2,924 + 3,289 (PGL), 233,794 (C2 wr S3) = 257,240 leaves.
All have d = 3 or 4 and k = 14, 15 or 16. Logs: `logs/original/run3_run_*.log`. **Not re-run** for this
package, and **not exhaustive**: these numbers are samples of an unknown total. A6 and S6 were tried in the
same way but the notes record only 9 leaves and no log survives; they count as not studied. Runs that asked
for "all degree-2 twin ratios are 6-cycles" found 0 leaves but did not finish
(`logs/original/run3_run2_*.log`, `run3_run3_*.log`; the settings are known from the run notes only, the
logs do not record them).

## What is NOT excluded

- Any other protograph, including other 12-orbit / (5+5)-check-orbit shapes. The obstruction used here (the
  Z row Z1 is a union of three X-twin pairs) is specific to this one.
- Non-regular covers of this protograph of degree <= 6 (sampled only, see above), e.g. S3 acting on 3 points
  (n = 36) or the degree-6 permutation covers.
- Lifts of this protograph with 7 <= L <= 10 (n = 84..120); they exceed n = 72 and were not studied.
- Codes not obtained from this protograph at all. In particular this is not a statement about
  [[72, k >= 12, 7]] codes in general.
- For the six [[72,14,6]] codes, only gauge-fixing by adding stabilisers of total dimension <= 2 is
  excluded. Changing existing checks is not covered.

## Relation to other entries

- `submissions/solutions/PHYS-0001/sanjog-p-phys-0001-record-metric-and-certification.json` (`sanjog-p`):
  source of the [[132,24,7]] artifact. This package analyses that artifact (symmetry, protograph, rebuild)
  and reports a negative result about shrinking it. It does not change or dispute that entry.
- Merged dead ends on two-block and bivariate-bicycle codes at n <= 144 (`ihatesas-*`,
  `shunyaekam-unrestricted-bicycle-screen`, `rpinho-nonabelian-2bga-33-split-d6`, `aghilliotti-*`,
  `borisalmonacid-*`) concern protographs with 2 qubit orbits. `swordtm-lp24-small-group-d6-ceiling` concerns
  (2,4) lifted products with |G| = 12..26. This package concerns one 12-orbit protograph that is not of
  two-block or lifted-product shape, with |G| <= 6. No overlap was found.

## Reproduce

Needs g++, gcc, python3, numpy (for `part.py`), optionally pynauty (for `quotient_gate.py` and the
isomorphism part of `equiv_check.py`). From `src/`:

```
REPO=<path to a checkout of the repository> bash run_all.sh          # about 13 min on 5 cores, < 1 GB RAM
QUICK=1 REPO=<path> bash run_all.sh                                  # about 15 s: C2, C3, certificates, one code
```

Single commands (run in a directory that contains `proto.txt`):

```
g++ -O2 -o plift plift.cpp
python3 twin_certificate.py proto.txt        # twins, base lemma, identity of Theorem 1, 2^16 classes; < 1 s
./plift 2 C2 exh 1 1000000000000 1000000000000 1                     # leaves=65536, all d=2; < 1 s
TWIN=1 TWIN2=1 ./plift 2 C2 exh 1 1000000000000 1000000000000 1      # leaves=0 nodes=1376
./plift 3 C3 exh 1 1000000000000 1000000000000 1                     # leaves=902953; 3 s
./plift 4 C4 exh 1 1000000000000 1000000000000 1                     # leaves=11392832; 75 s
./plift 4 V4 exh 1 1000000000000 1000000000000 1                     # leaves=18389632; 100 s
TWIN=1 ./plift 5 C5 exh 1 1000000000000 1000000000000 1              # leaves=550816, 300 with d=5; 25 s
TWIN=1 TWIN2=1 ./plift 6 C6 exh 1 1000000000000 1000000000000 1      # leaves=5087680, 12 with d=6; 3 min
TWIN=1 TWIN2=1 ./plift 6 S3reg exh 1 1000000000000 1000000000000 1   # leaves=5419184, max d=4; 3.5 min
gcc -O2 -shared -fPIC -o liblift.so lift.c && python3 part.py 5 600 0 0 1 | tail -1
                                   # 845 845 {2: 33198801, 3: 1888, 4: 2879784, 5: 300}; 3.5 min on 5 cores
python3 independent_check.py ../codes/c6_lift_72_14_6_00.json        # ... => d=6
python3 gaugefix_k14.py ../codes/c6_lift_72_14_6_00.json             # ... hits=0
python3 equiv_check.py ../codes/c6_lift_72_14_6_*.json               # 6 classes
cd <repo> && python3 tools/unsolved.py verify PHYS-0001 <abs path>/codes/c6_lift_72_14_6_00.json
```

Each plift output line ends with `complete=1` when the search space was exhausted. The histogram lines read
`monodromy_order transitive block3 k d : count`.

## Files

- `src/plift.cpp`: lift enumeration (regular and permutation voltages) with exact weight-<=6 test. The group
  `V4` (C2xC2) was added for this package; the rest is the program used for the original runs.
- `src/lift.c`, `drv.py`, `part.py`, `proto132.json`: older second program, cyclic groups.
- `src/twin_certificate.py`, `src/equiv_check.py`, `src/run_all.sh`: written for this package.
- `src/independent_check.py`, `src/indep.py`, `src/jlib.py`, `src/gaugefix_k14.py`,
  `src/z2lift_independent.py`, `src/aut.json`: independent checks (no code shared with the search programs).
- `src/quotient_gate.py`, `src/proto.json`, `src/proto.txt`: protograph extraction and the protograph.
- `codes/`: twelve [[72,14,6]] payloads, the rebuilt [[132,24,7]], and four examples of maximal d for
  C3, C4, C2xC2, C5 under `codes/examples/`.
- `logs/rerun/`: logs of the runs made for this package. `logs/original/`: logs of the earlier runs.
