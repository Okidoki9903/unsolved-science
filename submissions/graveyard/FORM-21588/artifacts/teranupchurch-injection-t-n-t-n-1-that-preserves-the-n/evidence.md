# FORM-21588 — structural facts and failed approaches (monotonicity of Wilf partitions)

Notation. A Wilf partition is a finite set S of pairs (p, m) — part p with multiplicity m — with all p distinct and all
m distinct (a rook placement on rows = parts, columns = multiplicities); w(S) = Σ p·m; T(n) = {S : w(S) = n};
f(n) = |T(n)|. Target (Newman, in Fill–Janson–Ward 2012, §5): prove f(n) ≤ f(n+1).

## 1. Exact identity

Let b(S) be the part with multiplicity 1 (b = 0 if none). Define α(S) = S with (b,1) replaced by (b+1,1) (for
b = 0: add the pair (1,1)). α(S) is a Wilf partition iff b+1 is not a part of S, and α is injective (undo by
moving the multiplicity-1 part down by one, or deleting (1,1)). Hence, with

* Blk(n) = {S ∈ T(n) : b(S)+1 is a part of S}  (α blocked),
* Unr(n+1) = T(n+1) \ α(T(n) \ Blk(n)) = {T : T has no multiplicity-1 part, or its multiplicity-1 part c ≥ 2 has c−1 a part},

we get **f(n+1) − f(n) = |Unr(n+1)| − |Blk(n)|**, so monotonicity ⇔ |Blk(n)| ≤ |Unr(n+1)| for all n.

## 2. Reformulation through the involution σ(p, m) = (m, p)

σ is a weight-preserving involution of T(n+1) that maps "multiplicity-1 part c" to "part 1 with multiplicity c".
Therefore |Unr(n+1)| = |Unr*(n+1)| with Unr*(n+1) = {T : 1 is not a part, or part 1 has multiplicity a' ≥ 2 and
a'−1 is the multiplicity of another part}. **An injection Blk(n) → Unr*(n+1) proves monotonicity** (it need not be
compatible with α). `star.py`: the moves merge b + (b+1)^m → (b+1)^(m+1), collapse 1^m → (m+1)^1 (no
multiplicity-1 part) and 1^a → 1^(a+1) already send all but a few blocked partitions injectively into Unr* for n ≤ 25;
the residue (mostly partitions containing both 1 and a multiplicity-1 part b ≥ 2) is where a proof must work.

## 3. Hook decomposition and the balance lemma

Remove from S the pair in column 1 (multiplicity-1 part x) and the pair in row 1 (part 1 with multiplicity y); the
rest is a core C with all parts and multiplicities ≥ 2, rows R and columns M (|R| = |M|). Whether a hook state
(x, y) (or the rook (1,1)) is α-blocked, β-blocked, α-unreachable or β-unreachable depends only on (R, M) and the
hook, not on how C matches R to M. So

f(n+1) − f(n) = Σ_{(R,M)} Σ_W N_{R,M}(W) · s'_{R,M}(n − W),  N_{R,M}(W) = #{matchings of weight W},

and pairing (R, M) with (M, R) (same N) gives the per-level paired surplus
s(R,M,d) = #unreachable(α) + #unreachable(β) at level d+1 − #blocked(α) − #blocked(β) at level d.

**Balance lemma.** For a nonempty support and d ≥ 2·max(R ∪ M) + 1 (so that every complementary hook value d − x
exceeds all entries of R and M), blocked moves per level are 1 + (#runs of R not containing 2) for α and
1 + (#runs of M not containing 2) for β; unreachable ones are 1 + #runs(R) + [2 ∉ R] for α^{-1} and
1 + #runs(M) + [2 ∉ M] for β^{-1}. Hence s(R,M,d) = [2∉R] + [2∉M] + [2∈R] + [2∈M] = **2 > 0** (empty support: s = 2 for d ≥ 3). Checked exactly for all
supports with entries ≤ 8 and ≤ 3 core rooks (36,765 cases); the threshold is sharp (471 exceptions at d = 2·max).

**Obstruction.** For small d the paired surplus is negative in 1316 cases with entries ≤ 7 (`paired.py 7 25`), the
first ((2),(2), d = 1, s = −2), i.e. S = 1^1 2^2. Deficits therefore always sit on cores carrying almost all of n, and
any proof must transfer weight between cores (support-wise monotonicity of N * h also fails: `support.py 30`).

## 4. Block counts

R_k(n) = #{S ∈ T(n) with k blocks}. R_1 = d(n) and R_2 are not monotone (`wilf_blocks.py 70`), so a block-preserving
injection cannot exist; R_3, R_4, R_5 are nondecreasing for n ≤ 70.

## 5. Greedy injections tested (all fail)

`rooks.py`, `recursive.py`: top-column rules R1 ((1,C) → (1,C+1) for the largest multiplicity C), R2
((v,C) → (v−1,C) + (1,C+1)), the column-1 move α; recursion on the largest-part block; merges, splits
(x,c) → (x−1,c)+(1,c+1) and (x,c) → (x,c−1)+(x+1,1), and σ-mirrors. The injective-by-construction schemes leave
growing stuck sets; adding merges/mirrors creates collisions (from n = 8 / n = 11).

Reproduce (standard library only): `python wilf_blocks.py 70`, `python star.py 25`, `python paired.py 7 25`,
`python support.py 30`, `python rooks.py 32`, `python recursive.py 30` (run inside this folder).
