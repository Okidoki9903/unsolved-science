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

*What is left (case B).* gcd(G_small) = m ≥ 2. Theorems 5, 6, 9 and 12 and Proposition 8 below settle this case for
D ≤ 7, for m = 2 in every dimension, and in general when m is small compared with D (roughly m ≲ √D). Section "Status of
case B" below lists exactly what remains open.

*Checks.* `check_theorem4.py` re-checks the filtration lemma exactly over Q on random non-nilpotent instances. It also
checks the bound over GF(p) on instances of the theorem's class. This check is rigorous for integer matrices, because
rank over GF(p) is at most rank over Q. It includes a negative control: with G = {D} the MPS is never normal.
`caseA_stress.py` tests the extremal pattern G_small = {D − 1, D} over every integer characteristic polynomial with
coefficients in [−3, 3] (D = 3) and [−2, 2] (D = 4). The maximum index is exactly D² − D + 1 in both cases, and it is
attained by non-nilpotent A1 too.

## Lemma 5 (the index depends only on the span; normal form)

Let f(z) := Σ_{b≥0} s_b z^{b+1} = z yᵀ(I − zA1)^{-1}x, where s_b = yᵀA1^b x.
- **Span invariance.** S_n depends only on 𝒜 = span{A1, A2}. So (A1 + τA2, A2) and (αA1, κA2), with α, κ ≠ 0, have
  the same index as (A1, A2). The pair (A1 + τxyᵀ, x, y) has transfer function f/(1 − τf) (Sherman–Morrison).
- **Normal form.** If the MPS is normal, x is cyclic for A1 and y for A1ᵀ (proof of Theorem 4). In the basis
  u_a = A1^a x (a < D), A1 = comp(c), the companion matrix of its characteristic polynomial
  χ(t) = t^D + c_{D−1}t^{D−1} + … + c_0 (comp(c) e_a = e_{a+1}, comp(c) e_{D−1} = −(c_0, …, c_{D−1})). Also x = e_0 and
  yᵀ = (s_0, …, s_{D−1}). So every instance is similar to (comp(c), e_0 sᵀ).
- **Only f matters.** (A1, x, y) is a minimal realization of f, since it is controllable and observable. By
  Kalman's uniqueness theorem, f determines it up to similarity. So i(A) depends only on the class of f under
  f ↦ f/(1 − τf) (equivalently 1/f ↦ 1/f − τ) and f(z) ↦ κ f(αz).
- **m is an invariant.** In case B, f mod z^{D+1} is a power series in z^m. That is preserved by f ↦ f + τf² + …,
  so the case and m do not depend on the representative.
- **The subcase m = D.** Here s_0 = … = s_{D−2} = 0, so f = s_{D−1} z^D/χ̃(z) with χ̃(z) = z^Dχ(1/z), that is,
  1/f = χ(1/z)/s_{D−1}. Adding τA2 changes only c_0. **So for m = D the index depends only on χ modulo its constant
  term** (checked numerically: `caseB/mD_explore.py`, 0 failures for D = 3, 4, 5).

## Lemma 6 (gradings obstruct normality). If supp f ⊆ dℤ for some d ≥ 2, the MPS is not normal. Hence a normal MPS has gcd(G) = 1, where G is the semigroup generated by supp f.

*Proof.*
- Let ζ = e^{2πi/d}. Then (ζA1, x, ζy) realizes Σ_b ζ^{b+1}s_b z^{b+1} = f(ζz) = f(z). Both realizations are minimal.
- By Kalman's theorem there is an invertible P with P A1 P^{-1} = ζA1, P x = x and yᵀP^{-1} = ζyᵀ. It is given
  explicitly by P u_a = ζ^a u_a. Then P A2 P^{-1} = ζA2.
- So P W P^{-1} = ζⁿ W for every word W of length n, and S_n ⊆ {X : PXP^{-1} = ζⁿX}.
- That space is proper. For n ≢ 0 (mod d) it does not contain I. For n ≡ 0 it is the commutant of P, and P is not
  scalar because P u_0 = u_0 and P u_1 = ζu_1. ∎

## Lemma 7 (a lower bound for singular A1). If A1 is singular, then S_n ≠ M_D for every n ≥ 1 with n − 1 ∉ G. In particular i(A) ≥ F(G) + 2, where F is the Frobenius number.

*Proof.*
- Take v ≠ 0 with A1 v = 0 and ξ ≠ 0 with ξᵀA1 = 0. Put ψ(M) = ξᵀ M v, a nonzero functional on M_D.
- A word that begins or ends with A1 is killed by ψ.
- Any other word has the form A2 A1^{m_1} A2 ⋯ A1^{m_k} A2 = (∏ s_{m_i}) x yᵀ. Its length is
  n = 1 + Σ(m_i + 1), so the product can be nonzero only if n − 1 ∈ G.
- So ψ vanishes on S_n whenever n − 1 ∉ G. ∎

## Theorem 5 (an extremal family inside case B). For every D ≥ 2 let A1 = comp(0, 1, 1, …, 1), whose characteristic polynomial is t^D + t^{D−1} + ⋯ + t, and A2 = e_0 e_{D−1}ᵀ. This MPS is in case B with m = D, A1 is diagonalizable and not nilpotent, and i(A) = D² − D + 1 exactly.

*Proof.*
- **Spectrum and s_b.**
  - χ(t) = t(t^D − 1)/(t − 1). So the eigenvalues are 0 and ω^i (1 ≤ i ≤ D−1, ω = e^{2πi/D}), all simple.
  - In R = ℂ[t]/(χ) we have t^{D+1} = t, because (t − 1)χ = t^{D+1} − t.
  - s_b = λ(t^b), where λ is the coefficient of t^{D−1}. So s_b = δ_{b,D−1} for b ≤ D − 1, and s_D = −1.
  - For b ≥ 1, s_{b+D} = s_b. Hence supp f = {kD, kD + 1 : k ≥ 1} and **G = ⟨D, D+1⟩ = ⋃_k [kD, kD + k]**, with
    Frobenius number D² − D − 1. In particular G_small = {D}, so m = D.
- **Lower bound.** A1 is singular and n − 1 = D² − D − 1 = F(G) ∉ G, so S_{D²−D} ≠ M_D by Lemma 7.
- **Upper bound: coordinates.**
  - Expand x = Σ_θ ξ_θ and y = Σ_φ η_φ in eigenvectors of A1 and of A1ᵀ. Then
    u_a w_cᵀ = Σ_{θ,φ} θ^a φ^c ξ_θ η_φᵀ, with 0⁰ = 1, and the D² matrices ξ_θη_φᵀ form a basis.
  - A functional Y ⊥ T_n corresponds to Z(θ, φ) := Y(ξ_θη_φᵀ) with h(a, c) := Σ Z(θ,φ)θ^aφ^c = 0 whenever
    n − 1 − a − c ∈ G.
  - Take n = D² − D + 1. Then J := {j : n − 1 − j ∈ G} = {0} ∪ ⋃_{ℓ=1}^{D−1} [(ℓ−1)D + ℓ + 1, ℓD]. Its first block
    is [2, D], and its second block [D+3, 2D] covers the residues {3, …, D−1, 0} mod D.
- **Upper bound: the nonzero eigenvalues.**
  - For a, c ≥ 1, h(a,c) = F(a mod D, c mod D), where F(α,γ) = Σ_{i,k≥1} Z(ω^i, ω^k) ω^{iα+kγ}. These F are exactly
    the functions on (ℤ/D)² with zero row and column sums, and the map Z ↦ F is a bijection on that block.
  - An anti-diagonal j ∈ J with j ≥ D + 1 meets every residue α (a = 1, …, j−1). So F vanishes on the classes
    {α + γ ≡ r} for r ∈ {3, …, D−1, 0}. Also j = 2 gives F(1,1) = 0.
  - So F is supported on the classes r = 1 and r = 2. Row and column sums force F ≡ x on class 1 and F ≡ −x on class 2.
    Then F(1,1) = 0 gives x = 0.
  - Hence Z(ω^i, ω^k) = 0 for all i, k ≥ 1.
- **Upper bound: the zero eigenvalue.**
  - With that block gone, h(0, j) = g(j mod D) for j ≥ 1, where g(γ) = Σ_{k≥1} Z(0, ω^k)ω^{kγ} is a zero-sum
    function. The residues {2, …, D−1, 0} of J ∩ [2, D] force g ≡ 0. Likewise Z(ω^i, 0) = 0.
  - Finally h(0,0) = Z(0,0) = 0, because 0 ∈ J.
- So T_n = M_D. For D = 2, J = {0, 2} and the same steps apply directly. ∎

*Remarks.*
- Together with Theorem 1, the bound D² − D + 1 is attained in **both** cases: by a nilpotent A1 with G = ⟨D−1, D⟩
  (case A) and by a diagonalizable A1 with G = ⟨D, D+1⟩ (case B).
- In the exhaustive m = D scans (`caseB/mD_explore.py`, D = 3, 4, 5), every maximizer is this polynomial up to a
  scaling A1 ↦ αA1.
- `caseB/check_thm5_prop8.py` confirms i(A) = D² − D + 1 for D = 2..8. It also checks the ψ-functional
  ingredients exactly.

## Theorem 6 (the rank-one bound holds unconditionally for D ≤ 3). For D ≤ 3, every normal MPS with d = 2 and rank-one A2 has i(A) ≤ D² − D + 1.

*Proof.* Case A is Theorem 4. In case B we use Lemma 5's normal form (comp(c), e_0 sᵀ).
- **D = 2.** Here m = 2 = D, so χ matters only modulo its constant term: χ ≡ t² + c_1 t. Scaling A1 reduces to
  c_1 ∈ {0, 1}.
  - c_1 = 0 gives supp f ⊆ 2ℤ, which is not normal (Lemma 6).
  - c_1 = 1 is Theorem 5 with D = 2: i = 3.
- **D = 3, m = 3.** Here s = (0, 0, s_2), and we scale to s_2 = 1. By Lemma 5 take c_0 = 0. Scaling acts by
  (c_1, c_2) ↦ (α²c_1, αc_2). So the instance is equivalent to one of:
  - II(γ) = comp(0, γ, 1);
  - II' = comp(0, 1, 0);
  - comp(0, 0, 0), where χ = t³ gives supp f ⊆ 3ℤ, not normal.
- **D = 3, m = 2.** Here s = (0, 1, 0) after scaling, and f = z²(1 + c_2 z)/χ̃(z). Then
  1/f ≡ z^{−2} + κz/(1 + c_2z) modulo constants, with κ = c_0 − c_1c_2.
  - κ = 0 gives f = z²/(1 + c_1z²), supp f ⊆ 2ℤ, not normal.
  - Otherwise z ↦ αz with α³ = 1/κ gives the representative I(β) = comp(1, 0, β), β = c_2α, which realizes
    z²(1 + βz)/(1 + βz + z³).
- **Exact verification (`caseB/d3_complete.py`).**
  - For the one-parameter families I(p) and II(p), the 9 × 2⁷ word matrix W(p) has polynomial entries. det(W(p)C)
    is computed exactly (degree ≤ 63, by exact rational interpolation at 64 points) for three fixed integer matrices
    C.
  - **In both families the three determinants have gcd 1**, so they have no common complex root. By Cauchy–Binet,
    rank W(p) = 9 for **every** p ∈ ℂ.
  - II' is checked directly: rank 9.
  - Negative controls (κ = 0, χ = t³) stay at rank 3.
  - So S_7 = M_3 for every normal case-B instance with D = 3.
- `caseB/d3_reduction_check.py` cross-checks the reduction. For 300 random rational case-B instances, conjugated by
  random similarities, the exact index equals that of the normal form and is ≤ 7. ∎

## Proposition 8 (case B with small gcd). Let the MPS be normal with rank-one A2, in case B with gcd(G_small) = m. Put K = ⌊D/m⌋, and let c' = 0 if K ≤ 2, c' = (K−1)² otherwise. Then

  **i(A) ≤ (m − 1)(mD − 1) + m c' + 2D − m.**

*Proof.*
- **The multiples of m.** Γ := ⟨G_small⟩ = m⟨G'⟩, where G' = G_small/m ⊆ [1, K] has gcd 1.
  - By Schur's bound, every integer ≥ (a_1 − 1)(a_k − 1) lies in ⟨G'⟩.
  - If K ≤ 2, then 1 ∈ G' and the threshold is 0. Otherwise it is ≤ (K−1)². So m·[c', ∞) ⊆ G.
- **One element per residue class.**
  - For β ∈ [0, m−2], the subsequence k ↦ s_{β+mk} = yᵀA1^β(A1^m)^k x is annihilated by the characteristic
    polynomial of A1^m, which has degree D.
  - So either it vanishes identically, or it is nonzero for some k ≤ D − 1. In the second case G contains an element
    ≡ β + 1 (mod m) of size ≤ mD − 1.
  - Let Σ be the set of residues obtained this way. If Σ ∪ {0} lay in a proper subgroup dℤ/mℤ, then supp f ⊆ dℤ,
    which contradicts normality (Lemma 6). So Σ generates ℤ/m.
  - In a cyclic group of order m the sumsets of Σ ∪ {0} grow strictly until they are everything. So every residue r
    has an element g_r ∈ G with g_r ≤ (m − 1)(mD − 1).
- **Conductor.** G ⊇ g_r + m·[c', ∞) for every r. So every integer ≥ max_r g_r + mc' − m + 1 lies in G.
- **Conclusion.** As in Theorem 4, once n − 1 − (2D − 2) is at least that threshold, V_0, …, V_{2D−2} ⊆ T_n and
  S_n = M_D. That gives the stated bound. ∎

*Consequences.* The bound is ≤ D² − D + 1:
- for **m = 2 and every D ≥ 4**, where it reads i(A) ≤ 4D − 3 + 2c', about D²/2;
- for m = 3 and D ≥ 10;
- for m = 4 and D ≥ 17;
- in general once D is roughly m² or larger. A table for D ≤ 25 is printed in the PR description.

`caseB/check_thm5_prop8.py` tests the m = 2 bound on random normal instances with D = 5, 6, 7. The observed maxima
are 10, 18 and 16, against bounds 17, 29 and 33.

## Theorem 9 (the rank-one bound holds unconditionally for D = 4). Every normal MPS with D = 4, d = 2 and rank-one A2 has i(A) ≤ 13 = D² − D + 1.

*Proof.* m = 1 is Theorem 4 and m = 2 is Proposition 8 (K = 2, so c' = 0 and i ≤ 4D − 3 = 13). The two remaining
cases are m = 4 and m = 3. Use Lemma 5's normal form A1 = comp(c_0, c_1, c_2, c_3), x = e_0.
- **m = 4** (y = e_3, so s_0 = s_1 = s_2 = 0 and s_3 = 1; c_0 is free by Lemma 5).
  - s_4 = −c_3, s_5 = c_3² − c_2 and s_6 = −c_3³ + 2c_2c_3 − c_1.
  - If all three are nonzero, G ⊇ {4, 5, 6, 7}. Then every integer ≥ 4 lies in G, J ⊇ [0, 6] at n = 11, and
    i ≤ 11 by the argument of Theorem 4.
  - Otherwise, after scaling A1 (weights c_k ↦ α^{4−k}c_k), the instance lies in one of three one-parameter families:
    (a) c_3 = 0, c_2 = 1, c_1 = p; (b) c_3 = 1, c_2 = 1 (s_5 = 0), c_1 = p; (c) c_3 = 1, c_1 = 2p − 1, c_2 = p (s_6 = 0).
  - The isolated points are c_3 = c_2 = 0 with c_1 ∈ {0, 1}. For c_1 = 0, χ = t⁴ and supp f ⊆ 4ℤ, which is not
    normal (Lemma 6).
- **m = 3** (y = e_2, so s_0 = s_1 = s_3 = 0 and s_2 = 1).
  - Adding τA2 maps (c_0, c_1, c_2, c_3) ↦ (c_0 − τc_3, c_1 − τ, c_2, c_3) and keeps y = e_2 in the new companion
    basis, so c_1 = 0.
  - Then s_4 = −c_2 and s_6 = c_2² − c_2c_3² − c_0. If both are nonzero, G ⊇ ⟨3, 5, 7⟩ ⊇ [5, ∞) and i ≤ 12.
  - Otherwise, after scaling: (i) c_2 = 0, c_3 = 1, c_0 = p; (ii) c_3 = 1, c_2 = p, c_0 = p² − p.
  - The isolated points are c_3 = 0 with (c_2, c_0) ∈ {(0, 1), (1, 1), (0, 0)}. The last has χ = t⁴, not normal.
- **Exact verification (`caseB/d4_complete.py`).** The method is the same as in Theorem 6. W(p) is a fixed set of
  378 words of length 13 (those with at most three letters A2). det(W(p)C) is interpolated exactly from integer
  evaluations, degree ≤ 208, for three integer matrices C.
  **Results (`caseB/d4_complete.log`):**
  - Families (b) and (c): the determinants have gcd 1, so S_13 = M_4 for every complex p.
  - Family (a): gcd p⁸. At p = 0, χ ≡ t⁴ + t² is even, so supp f ⊆ 2ℤ and the instance is not normal (Lemma 6).
  - Families (i) and (ii): gcd p¹² and p²¹. At p = 0 the Hankel determinant vanishes, so y is not cyclic and the
    instance is not normal.
  - Isolated points: full span at n = 12, 12 and 10.
  - Controls (χ = t⁴ for m = 4, and c = 0 for m = 3): never full up to n = 20.
- `caseB/d4_normalform_check.py` is a cross-check:
  - the τ-shift invariance holds on 200 random instances;
  - 3000 random integer case-B instances with D = 4 have maximum index 12 (m = 3) and 13 (m = 4);
  - the generic-stratum bounds 11 and 12 hold whenever the relevant s_b are nonzero. ∎

## Theorem 10 (the optimal primitivity index for qutrits is 7). Let T(X) = Σ_i K_i X K_i^† be a primitive CP map on M_3, with any number of Kraus operators. Then p(T) ≤ 7. Equality holds for A1 = e_1e_0ᵀ + e_2e_0ᵀ + e_1e_2ᵀ, A2 = e_0e_1ᵀ (the D = 3 entry of the table in README.md). So the optimal quantum Wielandt bound for the primitivity index at D = 3 is exactly 7 = D² − D + 1.

For comparison, the classical Wielandt value is 5. The best general upper bound we know of gives 8 = 2(D−1)² at D = 3.
This theorem is about the primitivity index (strict positivity of T^n). It does not settle the injectivity index
i(A) = min{n : S_n = M_3} for arbitrary normal MPS with D = 3.

*Proof.* Let 𝒜 = span{K_i} ⊆ M_3, and write 𝒜^n x = span{K_{i1}⋯K_{in} x}.

- **Reformulation.** T^n(xx^†) has range 𝒜^n x, so p(T) is the least n with 𝒜^n x = C³ for every x ≠ 0. It depends
  only on 𝒜; write p(𝒜).
- **Basic facts.** If 𝒜 is primitive, then 𝒜C³ = C³, 𝒜^k x ≠ 0 for every k, and dim 𝒜 ≥ 2 (one Kraus operator maps
  rank one to rank one).
- **Duality.** 𝒜ᵀ = {Kᵀ} is primitive iff 𝒜 is (T* is primitive iff T is, and entrywise conjugation changes nothing).

*Step 1 (chains).* A chain of length m is a sequence U_0, …, U_{m−1} of nonzero proper subspaces of C³ with
𝒜U_k ⊆ U_{k+1}.

- **Chains measure p.** For primitive 𝒜, p(𝒜) > n iff there is a chain of length n + 1.
  - (⇒) Take x with 𝒜^n x ≠ C³ and U_k = 𝒜^k x.
  - (⇐) Take x ∈ U_0; then 𝒜^n x ⊆ U_n.
  - So we must exclude chains of length 8.
- **Distinct elements.** In a chain of a primitive 𝒜 the U_k are pairwise distinct. A repetition would give a periodic
  chain of every length, so some 𝒜^n x would never be C³.
- **Duality reverses chains.** U_0, …, U_{m−1} is a chain for 𝒜 iff U_{m−1}^⊥, …, U_0^⊥ is a chain for 𝒜ᵀ (⊥ for the
  bilinear form xᵀy).
- **Types.** Call U_k a *point* (dim 1) or a *line* (dim 2).

*Step 2 (a line followed by a point forces short chains).* Suppose a chain of the primitive 𝒜 has U_k = V (a line) and
U_{k+1} = [q] (a point), so 𝒜V ⊆ [q].

- **Normal form.**
  - If q ∈ V, then 𝒜q ⊆ [q], which is impossible for primitive 𝒜. So q ∉ V.
  - In a basis with V = span(e_1, e_2) and q = e_3, every K ∈ 𝒜 has the form K = [[0,0,a],[0,0,b],[c,d,e]].
  - The vectors (c, d) span C²; otherwise some nonzero v ∈ V has 𝒜v = 0.
  - The vectors (a, b) span C²; otherwise a covector (ξ_1, ξ_2, 0) kills 𝒜C³.
- **Which points and lines can be followed.**
  - Points: if x ∉ V, the first two coordinates of 𝒜x are x_3·(a, b), which span C², so dim 𝒜x ≥ 2. If x ∈ V,
    then 𝒜x = [e_3]. So a point is followed by a point only if it lies in V, and then the next point is e_3.
  - Lines followed by points: if 𝒜L is one-dimensional, then L ⊆ V, so L = V.
  - Lines followed by lines: let L ≠ V be a line. It contains a vector x ∉ V, and also some v ∈ V. The space 𝒜x has
    dimension ≥ 2 and projects onto C² in the first two coordinates, so it meets [e_3] trivially. Hence
    𝒜L ⊇ 𝒜x + [e_3] = C³.
  - So every line that is not the last element of a chain equals V.
- **Counting.** Every non-last point has a successor in {e_3, V, U_last}. These successors are distinct chain
  elements, so there are at most 3 non-last points. There is at most 1 non-last line (V). So the chain has length ≤ 5.

*Step 3 (shape of a long chain).* By Step 2, a chain of length 8 has no line-to-point step. So it is
p_0, …, p_{a−1}, L_0, …, L_{b−1} with a + b = 8. By duality we may assume a ≥ 4, so 𝒜p_i ⊆ [p_{i+1}] for
i = 0, 1, 2.

*Step 4 (normal form).*

- **The first three points are independent.** The points p_0, p_1, p_2 are distinct. If they were collinear, the span
  M of p_0 and p_1 would satisfy 𝒜M ⊆ M, which contradicts primitivity.
- **The space 𝒦(q).** In the basis e_i := p_{i−1} (i = 1, 2, 3), we get 𝒜 ⊆ 𝒦(q) = {K(a)}, where
  K(a)e_1 = a_0e_2, K(a)e_2 = a_1e_3, K(a)e_3 = a_2q, and q is the coordinate vector of p_3.
- **Normalizing q.**
  - q is not a multiple of a basis vector, because the points are distinct.
  - Rescaling the basis vectors preserves the form and turns q into a 0/1 vector.
  - If q_1 = 0, then span(e_2, e_3) is invariant, which contradicts primitivity.
  - So q ∈ {(1,1,0), (1,0,1), (1,1,1)}, and 𝒜 = {K(a) : a ∈ Λ} with dim Λ ∈ {2, 3}.

*Step 5 (exact check).* The chain gives 𝒜^k q ⊆ U_{3+k}, so 𝒜^4 q ⊆ U_7 ≠ C³.

`prim3/qutrit_optimal.py` proves the opposite: for these three q and every Λ with dim Λ ≥ 2 and 𝒜 primitive,
𝒜^4 q = C³.

- **dim Λ = 3:** a nonzero 3 × 3 minor.
- **dim Λ = 2:** Λ = {l·a = 0}. In the charts l = (x, y, 1), (x, 1, 0) and (1, 0, 0), the script computes all 3 × 3
  minors of [K_w q] (16 words of length 4). Their Groebner basis shows that the rank drops only at the points
  l = (0,0,1), (0,1,0) and (1,0,0), plus l = (1,0,1) when q = (1,1,1).
- **The bad points are not primitive:**
  - the first three have a common kernel vector (e_3, e_2 or e_1);
  - the last one has the common eigenvector e_1 + e_3 (an invariant line).

This contradiction proves p ≤ 7. The value 7 for the example is recomputed exactly by the same script. ∎

- `prim3/climb_p.py` is search evidence only: hill-climbing over integer Kraus operators in {−1, 0, 1} with d = 2
  and d = 3 (9 workers each) never exceeded 7.

## Lemma 11 (general D: tight point runs). Let 𝒜 ⊆ M_D be primitive and contain an invertible K. Then in every chain (Theorem 10, Step 1) the dimensions are nondecreasing, and the run of points at the start of a chain has length at most 2D − 1. Dually, a run of hyperplanes has length at most 2D − 1. Both bounds are sharp.

This is a step toward the general case of Question 2; it does not by itself prove p ≤ D² − D + 1.

- **Monotone dimensions.** dim U_{k+1} ≥ dim 𝒜U_k ≥ dim KU_k = dim U_k.
  - Equality holds iff U_k is *tight*: 𝒜U_k = KU_k, equivalently 𝒩U_k ⊆ U_k with 𝒩 = K⁻¹𝒜 ∋ I.
  - Hence p(𝒜) ≤ D + (tight steps) − 1. The conjecture p ≤ D² − D + 1 in this case is equivalent to: every chain
    has at most (D−1)² + 1 tight steps, the classical Wielandt number.
- **Sharpness.** The extremal family has runs of lengths 2D−1, D−1, …, D−1 in dimensions 1, 2, …, D−1. This was
  computed for D = 4..7, with total D² − D + 1.

*Proof of the run bound.* The tight points are the joint eigenvectors of 𝒩, and their joint eigenspaces E_σ form a
direct sum. Let x_0, x_1 = Kx_0, … be a run with x_0, …, x_{s−1} tight, and suppose s ≥ 2D − 1.

- **Windows.** If x_{t+1} ∈ span(x_a, …, x_t) with x_a, …, x_t tight, the span is 𝒜-invariant. So any D
  consecutive tight points form a basis.
  - Hence ⊕E_σ = C^D, and every window of D consecutive tight points meets each E_σ in exactly dim E_σ points.
  - So the class labels are D-periodic: σ_t = τ(t mod D) for t ≤ 2D − 2.
- **Coordinates.** In the basis x_0, …, x_{D−1}, K is a companion matrix: Kx_{D−1} = x_D = Σ c_i x_i. Also
  𝒜 ⊆ K𝒟_τ, where 𝒟_τ = diagonal matrices constant on the classes.
- **Refinement.** Let T_k(i) = (τ(i), …, τ(i+k)) (indices mod D) and A_T = span{x_j : T_k(j) = T}. By induction on
  k, x_{i+D} ∈ A_{T_k(i)} for 0 ≤ i ≤ D − 2 − k.
  - K maps the part of A_{T_k(i)} whose successors have k-type S into A_S. These A_S are independent and K is
    invertible, so K(A_{T_k(i)}) ∩ A_S is the image of exactly that part.
  - Apply this to x_{i+D} ↦ x_{i+1+D} ∈ A_{T_k(i+1)}.
- **Conclusion.**
  - At k = D − 2, i = 0: x_D lies in the span of those x_j for which rotation by j fixes the cyclic word τ on D − 1
    consecutive places. By counting letters, such a rotation fixes all D places.
  - Hence supp(c) ⊆ eℤ, where e ≥ 2 is the minimal period of τ (one class would give dim 𝒜 = 1).
  - Then P x_i = ζ^i x_i (ζ a primitive e-th root of unity) satisfies KP = ζ⁻¹PK and commutes with 𝒟_τ. So 𝒜 is
    ℤ_e-graded and not primitive. ∎

**Checks** (`general/tight_points.py`, exact integer orbits, primitivity by dim S_n → D² mod p):

- Over all class partitions and companion columns c ∈ {−2..2}^D, the maximum number of tight points is exactly
  2D − 2 for D = 3, 4, 5, 6.
- `general/s1_search.py` and `general/s1_runs.py` test the class 𝒜 ⊆ K·Diag that a run of D + 1 points forces.
  - 𝒜^n x_0 always fills C^D by n = D² − D + 1, and that value is attained (random search, D = 4, 5, with
    dim Λ = 2, 3).
  - Middle-dimension runs never exceeded D − 1.

**Remaining for the general case** (open):

1. the class 𝒜 ⊆ K·Diag (it contains Theorem 3's class);
2. a bound for middle-dimension runs;
3. maps with no invertible element in the Kraus span.

## Theorem 12 (the rank-one bound holds unconditionally for D = 5, 6, 7). Every normal MPS with D ∈ {5, 6, 7}, d = 2 and rank-one A2 has i(A) ≤ D² − D + 1 (21, 31 and 43).

*Proof.* m = 1 is Theorem 4, and the m covered by Proposition 8 (m = 2 for these D) are done. The cases left are
3 ≤ m ≤ D.
- **Normal form.**
  - Lemma 5 puts A1 = comp(c) and x = e_0, and in that basis y = (s_0, …, s_{D−1}).
  - Write f = N/χ̃, with χ̃(z) = 1 + c_{D−1}z + ⋯ + c_0z^D. Then N = χ̃f has degree ≤ D, and any such N with
    N(0) = 0 comes from exactly one y.
  - In case B, f ≡ P(z^m) mod z^{D+1} with P(w) = p_1w + ⋯ + p_Kw^K, where K = ⌊D/m⌋ and p_k = s_{km−1}. So
    **N = (χ̃ · P(z^m)) truncated at degree D**. For K = 1 this is N = z^m(1 + c_{D−1}z + ⋯ + c_m z^{D−m}).
  - Let k_0 be the first k with p_k ≠ 0. Scaling f ↦ f/p_{k_0} gives p_{k_0} = 1. Then k_0 = 1, except possibly
    when K ≥ 3; we treat every k_0 ≤ K anyway.
  - The span shift f ↦ f/(1 − τf) keeps N and replaces χ̃ by χ̃ − τN, so we may take c_{D−k_0 m} = 0.
    (This is where a naive normal form "y = e_{m−1}" is wrong once 2m ≤ D: there the shift also moves the
    coefficients of N.)
  - Weighted scaling z ↦ αz (weights D − k for c_k and (k − k_0)m for p_k) reduces to charts "first nonzero
    parameter = 1". The remaining point, χ = t^D with P = w^{k_0}, is graded.
- **Where the semigroup argument works.**
  - As in Theorem 4, i ≤ D² − D + 1 once [D² − 3D + 2, D² − D] ⊆ G.
  - The failure locus is a finite union of varieties {s_{g−1} = 0 : g ∈ S}, one for each minimal hitting set S of
    the partitions.
- **Decomposition (`caseB/rank1_auto.py D`).**
  - The decomposition is exhaustive and exact. Lex Groebner bases are split along the factors of any reducible
    generator, since V(I) = ∪ V(I + f_i) when ∏ f_i^{e_i} ∈ I.
  - Prime components come in two kinds:
    - graphs (each generator is v − g(later variables)), which give rational families;
    - zero-dimensional systems, solved triangularly; algebraic points are computed over Q[r]/(h).
- **Certificates.**
  - Every positive-dimensional component is graded identically in its parameters, by the progression test of
    Proposition 8, so it is not normal (Lemma 6).
  - Every point is either graded, or the full span S_n is computed exactly and reaches M_D by n = D² − D + 1.
  - The non-graded points are:
    - D = 5: t⁵ + 1 (m = 4); t⁵ + t², t⁵ + t, t⁵ + t³ + φt with φ² − 3φ + 1 = 0, and Theorem 5's polynomial (m = 5);
      first full at n = 20; 16, 20, 16, 21;
    - D = 6: t⁶ + t⁵ + t⁴ + t³ + t² and t⁶ + 1 (m = 5), first full at n = 27 and 30; t⁶ + t and Theorem 5's
      polynomial (m = 6), first full at n = 30 and 31;
    - D = 7: listed in `caseB/auto_d7.log`; the largest value is 43, attained only by Theorem 5's polynomial.
  - Logs: `caseB/auto_d5.log`, `caseB/auto_d6.log`, `caseB/auto_d7.log`. Run times are seconds to about four
    minutes. The hand-written D = 5 check `caseB/d5_complete.py` agrees.
- **Cross-checks (`caseB/rank1_crosscheck.py D trials`).**
  - s_b = yᵀA1^b e_0 matches the series of N/χ̃.
  - The general span shift preserves the index. This test caught, and now confirms the fix of, the naive normal
    form for 2m ≤ D.
  - Random normal case-B integer instances stay ≤ D² − D + 1.
  - Logs: `caseB/crosscheck_d{5,6,7}.log`. ∎

So the rank-one bound i(A) ≤ D² − D + 1 holds unconditionally for every D ≤ 7, and it is sharp there (Theorems 1
and 5).

## Status of case B (gcd ≥ 2)

- **Proved:**
  - all of case B for D ≤ 7 (Theorems 6, 9 and 12). Together with Theorem 4, **the rank-one bound
    i(A) ≤ D² − D + 1 holds unconditionally for every D ≤ 7**;
  - m = 2 for every D (Proposition 8 for D ≥ 4);
  - every m with (m−1)(mD−1) + mc' + 2D − m ≤ D² − D + 1 (Proposition 8). For 5 ≤ D ≤ 25 the uncovered values
    are m ≥ 3 (D ≤ 9), m ≥ 4 (10 ≤ D ≤ 16) and m ≥ 5 (17 ≤ D ≤ 25).
- **Sharpness:** case B attains D² − D + 1 for every D (Theorem 5), so no better bound is possible there.
- **Open:** case B with m ≥ 3 for D ∈ {8, 9} (and the larger m listed above for D ≥ 10). Theorem 12's method is
  automatic: `caseB/rank1_auto.py D` computes the failure locus of the semigroup argument for any (m, D) as minimal
  hitting sets plus Groebner bases. For D = 5, 6, 7 that locus turned out to be finitely many points plus graded
  families, with no family needing a rank computation. The cost grows quickly with D. For m = D the question is a (D−1)-parameter problem in χ modulo its
  constant term (Lemma 5). Exhaustive data for D = 3, 4, 5, with coefficients in [−4, 4]², [−3, 3]³ and [−2, 2]⁴, never
  exceed D² − D + 1.

## Remark (Question 4, PEPS). A normal PEPS with injectivity index D² − D + 1

Take the PEPS tensor that acts as our MPS tensor A on the horizontal bonds (dimension D) and is trivial on the
vertical bonds (dimension 1). The maximum bond dimension is therefore D. For an n × n region R, the boundary space
consists of the left and right horizontal bonds of each row, and Γ_R = ⊗_{rows} Γ_row^{(n)}, where Γ_row^{(n)} is the
n-site MPS map of A. A tensor product of linear maps is injective iff every factor is. So Γ_R is injective iff
n ≥ i(A) = D² − D + 1 (Theorem 1), and this PEPS is normal with injectivity index exactly D² − D + 1.

This is a lower bound for Question 4 only under the convention "bond dimension = maximum bond dimension". If all
bonds are required to have dimension exactly D, padding the vertical bonds destroys injectivity, and the remark
does not apply.
