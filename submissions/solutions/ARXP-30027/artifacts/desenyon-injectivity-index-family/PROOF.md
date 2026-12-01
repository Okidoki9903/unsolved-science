# Proof: i(A) = p(E_A) = D² − D + 1 for the family, for every D ≥ 4

**Family** (d = 2, D ≥ 4, basis e_0, …, e_{D−1} of C^D):

```
A1:  e_k -> e_{k-1} (4 <= k <= D-1),  e_3 -> e_0,  e_0 -> e_1 + e_2,  e_2 -> e_1,  e_1 -> 0
A2 = e_{D-1} e_1^T
```

S_n is the span of all words of length n in A1, A2. The injectivity index is i(A) = min{n : S_n = M_D}. The
primitivity index p of T(X) = A1 X A1ᵀ + A2 X A2ᵀ is the least n with T^n(ρ) ≻ 0 for every PSD ρ ≠ 0. Note that
T^n(vvᵀ) = Σ_{|W|=n} (Wv)(Wv)ᵀ, which is ≻ 0 iff {Wv : |W| = n} spans C^D.

## Lemma 1 (orbits under A1 and A1ᵀ)

Let u_a := A1^a e_{D−1} and w_b := (A1ᵀ)^b e_1. Directly from the definition of A1:

- **u-orbit.** u_a = e_{D−1−a} for 0 ≤ a ≤ D−4 (this ends at e_3). Then u_{D−3} = e_0, u_{D−2} = e_1 + e_2,
  u_{D−1} = e_1, and u_a = 0 for a ≥ D.
- **w-orbit.** A1ᵀ has e_1 ↦ e_0 + e_2, e_2 ↦ e_0, e_0 ↦ e_3, e_k ↦ e_{k+1} (3 ≤ k ≤ D−2) and e_{D−1} ↦ 0.
  So w_0 = e_1, w_1 = e_0 + e_2, w_2 = e_0 + e_3, w_b = e_b + e_{b+1} (3 ≤ b ≤ D−2), w_{D−1} = e_{D−1}, and w_b = 0
  for b ≥ D. (For D = 4: w_3 = e_3.)

Consequences:
- (a) {u_a}_{a<D} is a basis of C^D (it consists of e_{D−1}, …, e_3, e_0, e_1 + e_2, e_1), and so is
  {w_b}_{b<D} (triangular in the order e_{D−1}, …, e_3, e_0, e_2, e_1).
- (b) A1^D = 0. Every e_i is a combination of the u_a, and A1^D u_a = u_{a+D} = 0.
- (c) c(m) := e_1ᵀ A1^m e_{D−1} = (coefficient of e_1 in u_m) equals 1 if m ∈ {D−2, D−1}, and 0 otherwise.

## Lemma 2 (words factor through rank one)

Let a word W of length n contain A2 exactly k ≥ 1 times:
W = A1^a A2 A1^{m_1} A2 ⋯ A2 A1^{m_{k−1}} A2 A1^b. Since A2 = e_{D−1} e_1ᵀ,

  W = c(m_1) ⋯ c(m_{k−1}) · u_a w_bᵀ,  where  n = a + b + 1 + Σ_i (m_i + 1).

By Lemma 1(c), W ≠ 0 iff a, b ≤ D−1 and every m_i + 1 ∈ {D−1, D}. The only word without A2 is A1^n, which is 0
for n ≥ D. Let L := ⟨D−1, D⟩ be the numerical semigroup (containing 0). For n ≥ D:

  **S_n = span{u_a w_bᵀ : (a, b) ∈ P_n},  P_n := {(a, b) ∈ [0, D−1]² : n − 1 − a − b ∈ L}.**

Every (a, b) ∈ P_n is realized: write n − 1 − a − b as a sum of parts in {D−1, D} and take m_i = part − 1. The
D² matrices u_a w_bᵀ are linearly independent (tensor products of two bases), so dim S_n = |P_n|.

## Lemma 3 (the semigroup ⟨D−1, D⟩)

L = ⋃_{k ≥ 0} [k(D−1), kD]. The gap between block k and block k+1 is (k+1)(D−1) − kD − 1 = D − k − 2. It is ≥ 1
exactly when k ≤ D−3, and it is 1 at k = D−3. Hence:
- the Frobenius number is F = (D−3)D + 1 = D² − 3D + 1;
- every integer ≥ c := D² − 3D + 2 lies in L;
- every run of consecutive elements of L below F has length ≤ D − 2 (block k has length k + 1 ≤ D − 2).

So **a set of r ≥ D − 1 consecutive integers lies in L iff its least element is ≥ c.**

## Theorem 1. i(A) = D² − D + 1.

- *Small n.* For n < D, dim S_n ≤ |{(a, b) : a + b = n − 1}| + 1 ≤ D + 1 < D², so S_n ≠ M_D.
- *General n.* For n ≥ D, S_n = M_D iff P_n = [0, D−1]², i.e. iff the 2D − 1 consecutive integers
  n − 1 − s (s = 0, …, 2D−2) all lie in L.
- By Lemma 3 (2D − 1 ≥ D − 1), that holds iff n − 1 − (2D − 2) ≥ c = D² − 3D + 2, i.e. **n ≥ D² − D + 1**. ∎

## Theorem 2. p(E_A) = D² − D + 1 (and E_A rescales to a primitive CPTP channel with the same index).

- *Upper bound:* p ≤ i(A). If S_n = M_D then {Wv} spans M_D v = C^D.
- *Lower bound, setup.* For n ≥ D, Wv = c · u_a (w_bᵀ v). Since {u_a} is a basis, {Wv : |W| = n} spans C^D iff
  for every a there is b with (a, b) ∈ P_n and w_bᵀ v ≠ 0.
- *Lower bound, witness.* Take v with w_bᵀ v = 0 for b ≤ D−2 and w_{D−1}ᵀ v ≠ 0 (possible since {w_b} is a basis).
  Explicitly, v = e_0 − e_2 + Σ_{k≥3} (−1)^k e_k up to sign.
- *Lower bound, conclusion.* Spanning then requires the D consecutive integers n − D − a (a = 0, …, D−1) to lie
  in L. By Lemma 3 this means n − 2D + 1 ≥ c, i.e. n ≥ D² − D + 1. So T^n(vvᵀ) is singular for D ≤ n ≤ D² − D.
- *Small n.* If T^m were ≻ 0 on all PSD inputs for some m < D, then so would T^{D²−D} be, because positivity
  persists under further applications of T and T^k(vvᵀ) ≠ 0 for every k. That contradicts the singularity just
  shown. Hence p ≥ D² − D + 1.
- *Primitivity and rescaling.* E_A is primitive because the MPS is normal (Theorem 1). Rescaling by the Perron
  eigenvector of E_A* gives a CPTP channel. That is a similarity, so it preserves every rank and hence p. ∎

## Remarks

- dim S_n = |P_n| explains the observed growth: +1 per step, plus D − 2 jumps of +2. The jumps occur as new
  blocks of L enter the window.
- Comparison with the classical Wielandt bound (D−1)² + 1, attained by stochastic matrices, which correspond to
  the semigroup ⟨D−1, D⟩ as well: here the rank-one structure forces a window of length D (for p) or 2D − 1 (for i)
  in L, instead of a single element. That is why the index exceeds the classical one by D − 1.
- For D = 3 the same A1 with A2 = e_0 e_1ᵀ gives i = p = 7 by exact computation (`verify_family.py`,
  `verify_primitivity.py`).
- `check_proof.py` machine-checks Lemmas 1–3 and the formula dim S_n = |P_n| against the exact spans, for D = 4..10.
