# PHYS-0001 dead end: free cyclic orbit codes at n = 65 (Z13 x 5) and n = 66 (Z11 x 6)

Status: negative result. No code was found, no record is claimed. This folder documents a finite computer
exclusion and the checks behind it.

## 1. What was searched

Target: a CSS code with every check of weight <= 6, n <= 72, k >= 12 and exact distance d >= 7, which would beat
the known [[72,12,6]] bivariate bicycle code.

Family: Z_N acts freely on the n = N*M qubits with M orbits ("blocks"), and both stabiliser spaces
S_X = rowspace(H_X) and S_Z = rowspace(H_Z) are invariant under this action. Two cases:

| case | N | M | n |
|---|---|---|---|
| A | 13 | 5 | 65 |
| B | 11 | 6 | 66 |

Nothing else is assumed. In particular there is no two-block structure: the number of check orbits per sector is
free, H_Z is not derived from H_X, checks may have any weight from 1 to 6, and rows need not be regular.

### How this differs from the dead ends already merged for PHYS-0001

All merged finite screens are two-block families H_X = [A | B], H_Z = [B^T | A^T] over a group G, where the Z
checks are determined by the X checks and n = 2|G|:

- `shunyaekam-unrestricted-bicycle-screen`: abelian G of order <= 72, 3 + 3 supports.
- `ihatesas-bb-weight6-rate-floor-frontier`, `ihatesas-weight6-d6-rate-line-n144`: bivariate / generalized bicycle
  normal forms.
- `rpinho-nonabelian-2bga-33-split-d6`: non-abelian G, 3 + 3 split.
- `aghilliotti-*`, `borisalmonacid-*`: two-block bounds; `swordtm-*` (lifted product, n = 20|G|) and `brean0-*`
  (hypergraph product) are different product constructions.

Case A cannot be two-block at all (n = 65 is odd). Case B contains the two-block codes over Z33 (n = 66, where
Z11 is a subgroup acting freely with 6 orbits), which the merged screens already cover for 3 + 3 supports; the
family here is much larger than that subfamily, but the result for case B is only partial (section 4).

## 2. Method

Notation. A word is a binary vector of length n, written as M blocks of length N. A *low word* is a non-zero word
of weight <= 6. R = F2[x]/(x^N - 1); the group generator shifts every block cyclically (multiplication by x on
R^M). For N = 13 and N = 11 the number 2 is a primitive root mod N, so

    R = F2 x F,   F = GF(2^(N-1))   (GF(2^12) for N = 13, GF(2^10) for N = 11).

For a word w, par(w) in F2^M is its vector of block parities and Phi(w) in F^M is its image in the second factor.
For an invariant subspace S write T(S) = par(S) (a subspace of F2^M, dimension t) and U(S) = Phi(S) (an F-subspace
of F^M, dimension r, called the *Phi-rank*).

**Lemma 1 (structure and k).** Every invariant S is T(S) (+) U(S), with dim S = t + (N-1) r. Its orthogonal
complement is invariant with T(S^perp) = T(S)^perp and U(S^perp) = U(S)^perp (for the Hermitian form
sum_b v_b(x) w_b(1/x) on F^M). Hence

    k = n - dim S_X - dim S_Z = (N-1)(M - rX - rZ) + (M - tX - tZ),   0 <= M - tX - tZ <= M.

*Proof.* R is a product of two fields, so every R-submodule of R^M splits along the idempotents
e0 = 1 + x + ... + x^(N-1) and 1 + e0; e0*w is the word with block b equal to par_b(w) times the all-ones block.
A word w is orthogonal to all shifts of v iff sum_b v_b(x) w_b(1/x) = 0 in R; its F2-component is par(v).par(w)
and its F-component is the Hermitian product of Phi(v) and Phi(w). The dimension formula follows. []

Consequences: k comes in blocks of N - 1 (12 for Z13, 10 for Z11) plus a small parity term.

- Case A: k >= 12 iff rX + rZ <= 4. For rX + rZ = 5, k <= 5. So "k >= 12" and "k >= 6" are the same condition.
- Case B: rX + rZ <= 4 gives k >= 20; rX + rZ = 5 gives k = 16 - tX - tZ (10..16); rX + rZ = 6 gives k <= 6.

**Lemma 2 (closure).** If all checks have weight <= 6, k >= 1 and d >= 7, then S_Z is the span of the low words
of S_X^perp, and S_X is the span of the low words of S_Z^perp.

*Proof.* S_Z is spanned by its checks, which are low words of S_X^perp. Conversely a low word of S_X^perp that is
not in S_Z is a Z logical of weight <= 6. Same with X and Z exchanged. []

A low word w has Phi(w) != 0 (a word with Phi(w) = 0 is a union of full blocks, weight >= N > 6). So rX = 0 means
S_X = 0, then every weight-1 word lies in S_X^perp and must be in S_Z, so k = 0. Hence rX, rZ >= 1.

**Lemma 3 (common empty blocks).** Assume the conditions of Lemma 2 and rX + rZ < M. Let j be the number of
blocks on which every low word of S_X vanishes. Then j <= rZ - 1.

*Proof.* On such a block i every weight-2 word inside the block is block-even and Phi-orthogonal to U_X, so it is
in S_X^perp and, by Lemma 2, in S_Z. These words span the unit line F*e_i, so U_Z contains j independent unit
lines and j <= rZ. If j = rZ then U_Z is exactly those lines, S_Z vanishes (modulo full blocks) on the other M - j
blocks, and the same argument gives M - rZ unit lines in U_X, so rX + rZ >= M. []

**Symmetry.** Gamma = Z_N^M x| (Z_N^* x S_M): independent cyclic shifts of each block, multipliers x -> x^u applied
to all blocks, and block permutations. Each is a qubit permutation that maps Z_N-invariant codes to Z_N-invariant
codes and keeps n, k, d, check weights, rX, rZ. |Gamma| = 534,661,920 (case A) and 12,755,239,200 (case B).
The earlier program (`qc.cpp`) used only the subgroup of order 18,720 = 13 * 12 * 120 with diagonal shifts.

**Enumeration, rX = 1** (`zq single`). U_X = F*Phi(a1) for any low word a1 of S_X; a1 runs over the Gamma-classes
of low words. T_X is any subspace of F2^M containing par(a1); equivalently P = T_X^perp runs over the subspaces of
par(a1)^perp. For each (a1, P): K_P = low words w with Phi(w) orthogonal to Phi(a1) and par(w) in P, i.e. the low
words of S_X^perp. By Lemma 2, S_Z = span(K_P), so its Phi-rank must equal rZ exactly; if it does, S_Z is known and
the program tests exactly whether span(low words of S_Z^perp) = S_X. Words a1 with more than rZ - 1 empty blocks
are skipped by Lemma 3.

**Enumeration, rX = rZ = 2** (`zq run`). Let a1 be a low word of S_X with the fewest non-empty blocks and a2 any
low word of S_X with Phi(a2) independent of Phi(a1) (it exists because low words span S_X). Then
U_X = span_F(Phi(a1), Phi(a2)) and #blocks(a2) >= #blocks(a1). The program enumerates all ordered pairs of
shift-orbits (a1, a2) with #blocks(a2) >= #blocks(a1) modulo Gamma (a1 over class representatives, a2 in a
canonical form under the stabiliser of a1). Each pair class falls in exactly one bin:

| bin | meaning | why it is dead |
|---|---|---|
| dep | Phi(a1), Phi(a2) dependent | not a basis; a real code always supplies an independent pair |
| dead2 | a1 and a2 share >= 2 empty blocks | Lemma 3 with rZ = 2 |
| deadA | block-even low words Phi-orthogonal to U_X span rank >= 3 | they lie in K_P for every P, so rZ >= 3 |
| deadB | rank < 2 for the largest allowed P = {par a1, par a2}^perp | K_P only shrinks with P |
| noP | no subspace P gives Phi-rank exactly 2 | Lemma 2 |
| st2fail | some P gives Z rank 2, but for every such P span(low words of S_Z^perp) != S_X | Lemma 2 |
| surv | closed pair: a code with d >= 7 | would be written to `cand_*.json` |

Listing K_P: every low word is the symmetric difference of two sets of size <= 3 with equal syndrome, so a 3 + 3
meet-in-the-middle over shift-orbit representatives of subsets (3,525 for case A, 4,361 for case B) with
rotation-canonical syndromes lists all low words Phi-orthogonal to U_X up to shift. Within one syndrome group only
differences to one head per parity class are emitted; these span the same space as all differences for every P.
Blocks empty in both a1 and a2 are handled analytically. The final closure test uses a separate generic lister on
the explicit stabiliser rows.

## 3. Results

Every number below was re-run for this package unless marked "log only". Log files are in `logs/rerun/`
(this package's runs) and `logs/original/` (the logs of the original search and of its first reviewer).

### Case A: Z13 x 5, n = 65: fully excluded

Low words: 91,581,633; shift orbits: 7,044,741; Gamma-classes of low words: 188.

| rank pattern (rX, rZ) | enumeration | result |
|---|---|---|
| (0, *) and (*, 0) | none needed | weight-1 logical (after Lemma 2) |
| (1, 1) | 188 classes, 186 skipped by Lemma 3, 134 (a1, P) tested | Z rank = 1 in 0 cases |
| (1, 2) | 177 skipped, 737 (a1, P) tested | Z rank = 2 in 0 cases |
| (1, 3) | 137 skipped, 6,487 (a1, P) tested | Z rank = 3 in 19 cases, 0 close |
| (2, 1), (3, 1) | X/Z exchange of the above | excluded |
| (2, 2) | 12,052,893 pair classes | 0 survivors |

(2, 2) bins: dep 9,379; dead2 7,918,458; deadA 372,814; deadB 954,297; noP 50,760; st2fail 2,747,185; surv 0
(sum 12,052,893). Since rX + rZ <= 4 is necessary for k >= 6, there is no weight-<=6 code with d >= 7 and k >= 6
in this family.

Second route for rX = 1 (older programs `qc.cpp`, `qc6.cpp`, smaller symmetry group, 8,273 classes): the block-even
low words orthogonal to the orbit of a1 span Phi-rank 4 for 8,215 classes (so rZ >= 4 and rX + rZ >= 5) and
Phi-rank 3 for 58 classes; for those 58 the Z side is forced, and the block-even low X words orthogonal to it span
Phi-rank 2 > 1. Both routes agree that rX = 1 is impossible.

### Case B: Z11 x 6, n = 66: partial

Low words: 100,564,387; shift orbits: 9,142,217; Gamma-classes of low words: 119.

| rank pattern (rX, rZ) | enumeration | result |
|---|---|---|
| (1, 1) | 119 classes, 118 skipped by Lemma 3, 374 (a1, P) tested | Z rank = 1 in 0 cases |
| (1, 2) | 116 skipped, 1,122 tested | Z rank = 2 in 0 cases |
| (1, 3) | 109 skipped, 3,740 tested | Z rank = 3 in 0 cases |
| (1, 4) | 81 skipped, 31,369 tested | Z rank = 4 in 0 cases |
| (2, 2) | 3,820,939 pair classes | 0 survivors |
| (2, 3), (3, 2) | timed out: 4 of 119 a1 classes in 170 s (log only) | **NOT excluded** |

(2, 2) bins: dep 2,630; dead2 3,447,007; deadA 314,559; deadB 0; noP 47; st2fail 56,696; surv 0 (sum 3,820,939).
With the X/Z exchange this excludes every pattern with rX + rZ <= 4 and the patterns (1, 4), (4, 1). So in this
family there is no weight-<=6, d >= 7 code with k >= 17, and a code with 10 <= k <= 16 would have ranks (2, 3) or
(3, 2). That last pattern is open, so case B does not settle the k >= 12 target.

## 4. What was checked, and how

| check | by whom | outcome |
|---|---|---|
| Full case A (2, 2) run, generalised engine `zq.cpp` | original reviewer (148 s); this package (278 s on a shared machine) | per-class counters identical in both runs |
| Full case A (2, 2) run, first engine `zq_v1_z13x5.cpp` | original search (144 s); this package (242 s) | per-class counters identical; bins deadA, deadB, noP, st2fail equal to `zq.cpp` |
| Case A and B rX = 1 (`single`), case B (2, 2) | this package (each < 20 s) | as in the tables; case B (2, 2) per-class counters identical to the original log |
| rX = 1 by the older programs (`qc dim1`, `qc6 dim1b`) | original reviewer; this package (41 s + 53 s) | 58 / 8,215 histogram, 58 of 58 dead |
| Engine's internal orbit-size identities | every run | MATCH (sum of class sizes = 7,044,741; sum of pair-class sizes = 34,429,211,572,656; case B: 9,142,217 and 56,935,631,424,028) |
| Independent recount of the enumeration layer (`src/check_counts.py`, written for this package, shares no code with the engines) | this package | Burnside over Gamma gives 188 and 12,052,893 (case A), 119 and 3,820,939 (case B), and 4,125,067 for case A pairs with at most one common empty block (the number of pairs the first engine enumerates); closed forms give the two orbit-size sums. The script agrees with brute-force orbit counting on four tiny cases (`logs/rerun/check_counts_vs_bruteforce_tiny.out`) |
| Reviewer's Burnside scripts (`judge_burn2.py`, `judge_burn.py`) | original reviewer; re-run here | 188 classes (full group); 8,273 classes (order-18,720 group) |
| Fast path vs slow path (generic lister on explicit rows) per (pair, P): ranks, parity spans, verdicts | this package | `zq selftest 300`: 9,239 comparisons; `zq4 selftest 400` (n = 52): 5,113 comparisons, 4,572 verdicts, 415 positive; `zq11 selftest 150`: 15,883; `RZ=3 zq11 selftest 100`: 13,449. 0 mismatches in all |
| Generic lister vs brute force over all supports of weight <= 6 on 65 qubits | this package | `zq brute 3`: 3 of 3 equal; `qc selftest`: 3 of 3; `qc6 selftest2`: 3 of 3 |
| End-to-end positive control at n = 52 (Z13 x 4, same engine with M = 4) | this package | `KMIN=2 zq4 run 0 12 ctl`, stopped at 60 s: 27 closed pairs with k >= 2 in the first 4 classes. Two of them have the same matrices as `controls/control_52_k3.json` and `controls/control_52_k2.json`; the repo verifier (`tools/unsolved.py verify PHYS-0001`) reports exact [[52,3,7]] (d_X = 7, d_Z = 8) and exact [[52,2,7]] (d_X = d_Z = 7), max check weight 6, 0 commutation violations |

Two engine versions: `zq.cpp` was produced from `zq_v1_z13x5.cpp` by a mechanical patch (N and M as parameters,
`single` mode, the dead2 bin). They are **not** independent implementations. `zq.cpp` counts pairs with >= 2
common empty blocks (bin dead2) that the first engine never enumerates:
12,052,893 - 7,918,458 - (9,379 - 11) = 4,125,067, the first engine's pair count (11 of its pairs are dependent).

## 5. Limits and what is NOT excluded

- Both S_X and S_Z must be invariant under the same free Z13 (5 orbits) or Z11 (6 orbits). Codes with only one
  invariant sector, with a non-free action, with another group, or with no symmetry are not covered. This says
  nothing about n = 65 or n = 66 codes in general.
- Case B pattern (2, 3) / (3, 2) is open. Z17 x 4, Z23 x 3, Z7 x 10 and composite orders were not run.
- Check weight <= 6 and d >= 7 only. No statement about weight 7 checks or about d <= 6 codes.
- The pair enumeration and the closure tests exist in one implementation (two versions sharing code). What is
  independent: the class and pair-class counts and orbit-size sums (so the enumeration visits the right number of
  classes with the right sizes), the slow-path comparison on random samples, the n = 52 positive control, and for
  rX = 1 in case A the older program. A bug that makes the fast and slow paths agree on a wrong verdict for a
  rare configuration would not be caught.
- Lemmas 1 to 3 are short hand proofs given above; they are not formalised.
- The original reviewer also reported an independent pure-Python re-derivation of the 58 rank-3 classes and 400
  random rank-4 words (`src/judge_j1.py`). No raw output of that check was saved, and a re-run attempt for this
  package did not finish within 200 s, so it is **not** counted as evidence here.
- A sampling attempt at the (2, 2) case made before the exhaustive run (819,000 random trials, 0 hits) is
  superseded and not used.

## 6. How to reproduce

Requirements: g++ with OpenMP (tested with g++ 13.3), Python 3. Run from `src/`. Memory use is small (well under
1 GB). Times are for 5 threads; the lower figure is from the original runs, the higher from this package's runs
on a machine shared with other jobs.

```
g++ -O2 -march=native -fopenmp -o zq zq.cpp
g++ -O2 -march=native -fopenmp -DM=6 -DN=11 -o zq11 zq.cpp
g++ -O2 -march=native -fopenmp -DM=4 -o zq4 zq.cpp
g++ -O2 -march=native -fopenmp -o zqv1 zq_v1_z13x5.cpp
g++ -O2 -march=native -fopenmp -o qc qc.cpp
g++ -O2 -march=native -fopenmp -o qc6 qc6.cpp
export OMP_NUM_THREADS=5

./zq run                     # case A (2,2): 150-280 s
#   TOTAL classes 0..188 pairs=12052893 dep=9379 dead2=7918458 deadA(block-even rank>=3)=372814
#     deadB(rank<2)=954297 noP=50760 st2fail=2747185 surv=0 survP=0 FOUND=0 ...
#   ORBIT CHECK a1: sum over classes 7044741, expected 7044741 (MATCH)
#   ORBIT CHECK pairs: sum 34429211572656, expected 34429211572656 (MATCH)
./zqv1 run                   # same with the first engine: 145-245 s
#   TOTAL classes 0..188 pairs=4125067 dep=11 dead2=0 deadA(...)=372814 deadB(rank<2)=954297 noP=50760
#     st2fail=2747185 surv=0 survP=0 FOUND=0 ...
for r in 1 2 3; do RZ=$r ./zq single; done        # case A rX = 1: < 2 s
#   SINGLE N=13 M=5 RZ=3: a1 classes 188 (paper-dead by >DMAX dead blocks: 137), (a1,P) tested 6487,
#     with Z rank==RZ 19, closed pairs 0, FOUND(k>=12)=0
for r in 1 2 3 4; do RZ=$r ./zq11 single; done    # case B rX = 1: < 2 s, "with Z rank==RZ 0" four times
RZ=2 ./zq11 run              # case B (2,2): 10-15 s
#   TOTAL classes 0..119 pairs=3820939 dep=2630 dead2=3447007 deadA(...)=314559 deadB(rank<2)=0 noP=47
#     st2fail=56696 surv=0 survP=0 FOUND=0 ...
RZ=3 ./zq11 run              # case B (2,3): does NOT finish in minutes (open case)

./zq selftest 300            # 48 s (single thread): "... 9239 (pair,P) comparisons ... 0 mismatches"
./zq brute 3                 # 1 s: three lines ending in OK
./zq4 selftest 400           # 30 s: "... 4572 verdict comparisons (415 positive), 0 mismatches"
./zq11 selftest 150          # 60 s
./qc selftest; ./qc dim1     # 41 s: "dim1 histogram of rphi(E): 0:0 1:0 2:0 3:58 4:8215 5:0"
./qc6 dim1b                  # 53 s: 58 lines, all "-> dead (needs <=1)"

python3 check_counts.py 13 5 # < 1 s: 188, 12052893, 4125067, 34429211572656, 33692138180051
python3 check_counts.py 11 6 # < 1 s: 119, 3820939, 56935631424028
python3 check_counts_bruteforce_tiny.py 7 3 3 && python3 check_counts.py 7 3 3   # tiny case: both print 7, 147, 122
python3 judge_burn2.py       # 6 s: "classes under full group: 188.0"
python3 judge_burn.py        # < 1 s: "group order 18720 orbits 8273"

# positive control (writes cand_ctl_*.json into the current directory; stop it after a minute)
KMIN=2 timeout 60 ./zq4 run 0 12 ctl
# from the repository root:
python3 tools/unsolved.py verify PHYS-0001 <this folder>/controls/control_52_k3.json   # "[[52,3,7]]", exact
python3 tools/unsolved.py verify PHYS-0001 <this folder>/controls/control_52_k2.json   # "[[52,2,7]]", exact
```

The run modes write `cand_*.json` only when a closed pair with k >= KMIN (default 12) is found; none was.

## 7. Files

- `src/zq.cpp`: engine (parameters N, M at compile time; RZ, KMIN from the environment; modes `run`, `single`,
  `selftest`, `brute`). `src/zq_v1_z13x5.cpp`: its first version, N = 13 hard-coded.
- `src/qc.cpp`, `src/qc6.cpp`: older programs for the rX = 1 route in case A (only the modes `selftest`,
  `selftest2`, `dim1`, `dim1b` are used here; their sampling modes are not part of this result).
- `src/check_counts.py`, `src/check_counts_bruteforce_tiny.py`: independent recount and its brute-force test.
- `src/judge_burn2.py`, `src/judge_burn.py`, `src/judge_j1.py`: the original reviewer's scripts (`judge_j1.py`
  not re-run, see section 5; it expects the `dim1` output at `b1/dim1.out`).
- `controls/`: the two n = 52 control codes in verifier payload format (they fail k >= 12; they are controls,
  not results).
- `logs/rerun/`: output of every command above as run for this package. `logs/original/`: logs of the original
  search (first engine, case B runs including the timed-out (2, 3) run) and of its reviewer (second full run,
  `dim1`, `dim1b`).
