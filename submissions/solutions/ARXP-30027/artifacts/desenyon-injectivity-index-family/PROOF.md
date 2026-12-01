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

## Theorem 3 (optimality within the class "nilpotent + rank one"). If A1 is nilpotent, A2 = x yᵀ has rank one and the MPS (A1, A2) is normal, then i(A) ≤ D² − D + 1 (hence p(E_A) ≤ D² − D + 1). So the family above is optimal in this class.

*Proof.*
- **Setup.** Let r be the nilpotency index of A1. Put u_a = A1^a x and w_b = (A1ᵀ)^b y (zero for a, b ≥ r), and
  G = {m + 1 : yᵀ A1^m x ≠ 0, 0 ≤ m < r} ⊆ [1, D].
- **Words factor.** Exactly as in Lemma 2, for n ≥ r every word is c · u_a w_bᵀ, and
  S_n = span{u_a w_bᵀ : n − 1 − a − b ∈ ⟨G⟩}.
- **Normality forces structure.** If {u_a} does not span C^D, every u_a w_bᵀ maps into a proper subspace, so
  S_n ≠ M_D for all n ≥ r. For n < r, dim S_n ≤ D + 1 < D². Normality therefore forces {u_a}_{a<r} to span
  C^D, so r = D, and likewise {w_b}. If g = gcd(G) > 1, then n − 1 − a − b ∈ ⟨G⟩ fails for some (a, b) at every
  n, so S_n ≠ M_D. Hence gcd(G) = 1 and the D² matrices u_a w_bᵀ form a basis.
- **Schur's bound.** For a set of positive integers with gcd 1, minimum a_1 and maximum a_k, the Frobenius number
  is at most (a_1 − 1)(a_k − 1) − 1. Here a_k ≤ D, and a_1 ≤ D − 1 because gcd(G) = 1 rules out G = {D}. So every
  integer ≥ (D − 2)(D − 1) lies in ⟨G⟩.
- **Conclusion.** At n = D² − D + 1 ≥ D, all 2D − 1 integers n − 1 − s (0 ≤ s ≤ 2D − 2) are ≥ (D − 1)(D − 2),
  hence in ⟨G⟩. So S_n = M_D. ∎

*Remark.* Equality holds for our family, which has G = {D − 1, D}: two consecutive maximal generators, the extremal
case of Schur's bound. Beating D² − D + 1 with d = 2 therefore needs A1 non-nilpotent or A2 of rank ≥ 2. The
searches in the README, which allow arbitrary 0/1 or {−1, 0, 1} entries, found nothing above D² − D + 1 in those
wider classes either.

## Theorem 4 (general A1, rank-one A2). Let A2 = x yᵀ have rank one, let A1 be ARBITRARY, and let the MPS (A1, A2) be normal. Put s_b = yᵀ A1^b x and G_small = {b + 1 : s_b ≠ 0, 0 ≤ b ≤ D − 1} ⊆ [1, D]. If gcd(G_small) = 1, then i(A) ≤ D² − D + 1 (hence p(E_A) ≤ D² − D + 1).

*Proof.*
- **Words.** Put u_a = A1^a x and w_c = (A1ᵀ)^c y for all a, c ≥ 0 (no truncation: A1 need not be nilpotent).
  - A word with k ≥ 1 letters A2 equals (∏ s_{b_i}) u_a w_cᵀ, where a + c + Σ_{i<k} (b_i + 1) + 1 = n.
  - Let G be the numerical semigroup generated by {b + 1 : s_b ≠ 0, b ≥ 0}. Then
    S_n = span{A1ⁿ} + T_n, where T_n = span{u_a w_cᵀ : n − 1 − a − c ∈ G}. Moreover G ⊇ ⟨G_small⟩.
- **Normality forces cyclicity.** If {u_a} spans a proper subspace U, then S_n ⊆ U ⊗ C^D + C·A1ⁿ, which has
  dimension ≤ (D − 1)D + 1 < D². So x is cyclic for A1, and likewise y is cyclic for A1ᵀ. Hence
  {u_a w_cᵀ : 0 ≤ a, c ≤ D − 1} is a basis of M_D.
- **Filtration lemma.** Let F_j = span{u_a w_cᵀ : a, c ≤ D − 1, a + c ≤ j} and
  V_j = span{u_a w_cᵀ : a + c = j, a, c ≥ 0}. Then V_j ⊆ F_j and V_j + F_{j−1} = F_j for 0 ≤ j ≤ 2D − 2.
  Indeed, for a ≥ D, u_a ∈ span{u_0, …, u_{D−1}}, whose indices are all < a; the same holds for w_c. So a term with
  a ≥ D or c ≥ D reduces into F_{j−1}, and the terms with a, c ≤ D − 1 are exactly the new basis elements of F_j.
- **Schur's bound.** gcd(G_small) = 1, max G_small ≤ D, and min G_small ≤ D − 1 (G_small = {D} would have gcd D). So
  the Frobenius number of ⟨G_small⟩ is ≤ (D − 2)(D − 1) − 1, and every integer ≥ (D − 1)(D − 2) lies in G.
- **Conclusion.** Let n = D² − D + 1. For 0 ≤ j ≤ 2D − 2 we have n − 1 − j ≥ D² − 3D + 2 = (D − 1)(D − 2), so
  n − 1 − j ∈ G and V_j ⊆ T_n. By induction on j with the filtration lemma, F_{2D−2} ⊆ T_n ⊆ S_n, and
  F_{2D−2} = M_D. ∎

*What is left (case B).* gcd(G_small) = m ≥ 2. Then the terms that make the MPS normal come from s_b with b ≥ D
(through the recurrence of the characteristic polynomial) or from A1ⁿ, which is wrap-around that the filtration does not
see. Exact exhaustive data (`caseB_mD.py`, `caseB_climb.py`):
- the subcase m = D (s_0 = … = s_{D−2} = 0) has maximum index exactly D² − D + 1 for D = 3 (all integer
  characteristic polynomials with coefficients in [−3, 3]) and for D = 4 (coefficients in [−2, 2]);
- the subcases 2 ≤ m < D stay below that.

Case B is therefore **open (conjectured)**. Note that its semigroup alone does not imply the bound: for
χ(t) = t³ − t² + t − 3 the semigroup is G = ⟨3, 4⟩, which would only give i ≤ F(G) + 2D = 11, while the true index is 7.

*Checks.* `check_theorem4.py` re-checks the filtration lemma exactly over Q on random non-nilpotent instances. It also
checks the bound over GF(p) on instances of the theorem's class. This check is rigorous for integer matrices, because
rank over GF(p) is at most rank over Q. It includes a negative control: with G = {D} the MPS is never normal.
`caseA_stress.py` tests the extremal pattern G_small = {D − 1, D} over every integer characteristic polynomial with
coefficients in [−3, 3] (D = 3) and [−2, 2] (D = 4). The maximum index is exactly D² − D + 1 in both cases, and it is
attained by non-nilpotent A1 too.

## Remark (Question 4, PEPS). A normal PEPS with injectivity index D² − D + 1

Take the PEPS tensor that acts as our MPS tensor A on the horizontal bonds (dimension D) and is trivial on the
vertical bonds (dimension 1). The maximum bond dimension is therefore D. For an n × n region R, the boundary space
consists of the left and right horizontal bonds of each row, and Γ_R = ⊗_{rows} Γ_row^{(n)}, where Γ_row^{(n)} is the
n-site MPS map of A. A tensor product of linear maps is injective iff every factor is. So Γ_R is injective iff
n ≥ i(A) = D² − D + 1 (Theorem 1), and this PEPS is normal with injectivity index exactly D² − D + 1.

This is a lower bound for Question 4 only under the convention "bond dimension = maximum bond dimension". If all
bonds are required to have dimension exactly D, padding the vertical bonds destroys injectivity, and the remark
does not apply.
