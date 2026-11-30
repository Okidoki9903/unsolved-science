# Open Problem 6.1 of "Seven open problems in applied combinatorics" is false, even for symmetric M

Source: S. G. Aksoy et al., *Seven open problems in applied combinatorics*, arXiv:2303.11464v1, Section 6
("Price of Asynchrony", C. Ortiz Marrero and S. J. Young), Open Problem 6.1. Published in J. Comb. 14(4) (2023).

## The problem, as stated

The model takes the iteration x^(t+1) = M x^(t), with M a real n×n matrix and ρ(M) < 1, partitioned into an
ℓ×ℓ array of blocks. The asynchronous update is x̃_i^(t+1) = Σ_j M_ij x̃_j^(t−δ_ji), with δ_ii = 0. For
κ ≥ max δ, the update is the linear map M^(δ,κ) sending (x̃^(κ),…,x̃^(0)) to (x̃^(κ+1),…,x̃^(1)). By Lemma 6.1,
ρ(M^(δ,κ)) does not depend on κ ≥ max δ, and the paper writes M^(δ).

> **Open Problem 6.1.** Let M be a n × n real matrix with ρ(M) = λ < 1 partitioned into an ℓ × ℓ array of
> blocks. Is it the case that for all elements δ of [k]^{ℓ×ℓ} with zero diagonals, ρ(M^(δ)) ≤ λ^{1/(k+1)}?
> If not, is there some function f : (0,1) × ℕ → (0,1) such that ρ(M^(δ)) ≤ f(λ, k)?

The paper's experiments use Gaussian, GOE (symmetric) and Wishart (positive semidefinite) matrices, rescaled
to unit spectral radius, and block-Jacobi iteration matrices with zero diagonal blocks. The authors attribute
the violations they observe near ρ(M) → 1 to numerical instability.

## Credit: what was already known

- **Classical theory of asynchronous iterations.** Chazan and Miranker (1969, *Chaotic relaxation*); Bertsekas
  and Tsitsiklis (1989, *Parallel and Distributed Computation*, Sec. 6.3, Prop. 3.1); Frommer and Szyld (2000,
  *On asynchronous iterations*, Thm 4.1).
  - The iteration converges under every bounded-delay schedule when ρ(|M|) < 1.
  - When ρ(|M|) ≥ 1, some schedule makes it fail to converge. The published constructions use time-varying
    delays or update orders, not one fixed delay matrix.
- **A fixed-delay counterexample for general M.** It was posted publicly on 2026-10-25 in
  [the-omega-institute/trureturing#21351](https://github.com/the-omega-institute/trureturing/issues/21351).
  - The witness: M = [[7/4, 5/4], [−5/4, −3/4]], δ = [[0,1],[1,0]], k = 1.
  - Then ρ(M) = 1/2, since det(zI − M) = (z − 1/2)², and the delayed operator has eigenvalue 5/4.
  - We checked this by hand: (5/4 − 7/4)(5/4 + 3/4) + (25/16)/(5/4)² = −1 + 1 = 0.
  - This M is neither symmetric nor normal. ‖M‖₂ is far above ρ(M), and its diagonal is nonzero.

So the answer to both questions for general (non-normal) M is not new here, and we do not claim it. The
results below are ours. Each was found by search, certified in exact rational arithmetic by
`verify_op61.py`, and re-checked by a separate agent with its own checker.

## Result 1: a symmetric orthogonal-scaled family (all λ ∈ (0,1), all k ≥ 1)

Let R = (1/3)·[[−1,2,2],[2,−1,2],[2,2,−1]]. R is symmetric and orthogonal (RᵀR = I), with eigenvalues 1, −1,
−1. For λ ∈ (0,1) put M = λR, so **ρ(M) = ‖M‖₂ = λ**. Take 1×1 blocks (ℓ = 3) and δ_ij = k for all i ≠ j.

**Theorem 1.**
(a) For every λ ∈ (0,1) and every k ≥ 1, ρ(M^(δ)) > λ^{1/(k+1)}.
(b) For k = 1 and every λ ∈ (3/5, 1), ρ(M^(δ)) > 1: the delayed iteration diverges.

*Proof.* Write M = D + O, where D = −(λ/3)I is the (undelayed) diagonal and O = M − D is the off-diagonal part
(delayed by k). D is a scalar matrix, so O has the eigenvectors of R:
- O = λR + (λ/3)I has eigenvalue ν = 4λ/3 on the all-ones vector;
- and ν = −2λ/3 on its orthogonal complement.

For an eigenvector w of O with eigenvalue ν and a nonzero z, the sequence x̃^(t) = z^t w satisfies the update
exactly when q_ν(z) := z^{k+1} + (λ/3) z^k − ν = 0. The history
vector (z^k w, …, z w, w) is then an eigenvector of M^(δ,k) with eigenvalue z.

(Substituting x̃^(t) = z^t w gives z^{t+1} w = −(λ/3) z^t w + ν z^{t−k} w. Dividing by z^{t−k} gives
z^{k+1} = −(λ/3) z^k + ν.)

(a) Put r = λ^{1/(k+1)} ∈ (0,1). Then q_{4λ/3}(r) = λ + (λ/3) r^k − 4λ/3 = (λ/3)(r^k − 1) < 0. Also q_{4λ/3}(z)
→ +∞ as z → +∞. So q_{4λ/3} has a real root z* > r, and ρ(M^(δ)) ≥ z* > λ^{1/(k+1)}.

(b) For k = 1, q_{4λ/3}(z) = z² + (λ/3) z − 4λ/3. Then q(−1) = 1 − 5λ/3 < 0 for λ > 3/5, and q(z) → +∞ as
z → −∞. So there is a real root below −1. ∎

For small λ the gap is a constant factor: as λ → 0, ρ(M^(δ))/λ^{1/(k+1)} → (4/3)^{1/(k+1)}. (b) answers the
second question negatively even within symmetric matrices with ‖M‖₂ = λ: no value f(λ, 1) < 1 works for
λ > 3/5. The threshold 3/5 is exactly where ρ(|M|) = 5λ/3 crosses 1, which agrees with the classical criterion.

`verify_op61.py`, part A, checks Theorem 1 exactly for:
- λ ∈ {1/100, 1/10, 1/2, 61/100, 7/10, 9/10, 99/100} and k = 1..5 (35 checks);
- (b) at λ ∈ {61/100, 7/10, 9/10, 99/100}.

Each check builds the 3(k+1) × 3(k+1) operator explicitly and certifies an exact sign change of its
characteristic polynomial.

## Result 2: the block-Jacobi shape (zero diagonal blocks) also fails

The Jacobi experiments in the paper use M with zero diagonal blocks, and R above has diagonal −1/3. To show
the counterexample does not depend on a nonzero diagonal, `zero_diag_instances.json` gives 16 rational
symmetric matrices M (n = 4 or 5, 1×1 blocks, zero diagonal) with delay matrices δ ∈ {0,…,k}, k = 1, 2, 3.
`verify_op61.py`, part B, certifies exactly for each one:
- λ₀I − M and λ₀I + M are positive definite, so ρ(M) < λ₀;
- r^{k+1} ≥ λ₀, and the characteristic polynomial of M^(δ,k) changes sign beyond ±r, so
  ρ(M^(δ)) > r ≥ λ₀^{1/(k+1)} > ρ(M)^{1/(k+1)}.

Two instances, with k = 1 and ρ(M) < 81/100, certify ρ(M^(δ)) > 1. These are rounded from a numerical search;
we have no closed form for them.

## Result 3: no f exists at all for general M

Let N = [[1,−1],[1,−1]], so N² = 0. For T > 0 put M = λI + T N, so det(zI − M) = (z − λ)² and ρ(M) = λ for
every T. With δ = [[0,k],[k,0]], the eigenvalues of M^(δ) are the nonzero roots of
p(z) = z^{2k}((z − λ)² − T²) + T².

For T ≥ max(1, 1/λ), p(T) = λ²T^{2k} − 2λT^{2k+1} + T² < 0, so ρ(M^(δ)) > T. Hence sup ρ(M^(δ)) = ∞ for every
fixed λ ∈ (0,1) and k ≥ 1. `verify_op61.py`, part C, checks this exactly for λ ∈ {1/10, 1/2, 9/10},
k ∈ {1,2,3} and T ∈ {10, 100, 1000}.

## Result 4: positive semidefinite M (the Wishart case) also fails, for one exact instance

Take n = ℓ = 3 (scalar blocks), k = 5, λ = 99/100, s = 1, and δ = [[0,5,5],[3,0,4],[3,5,0]] (zero diagonal, all
entries ≤ k). Let u = (573600, −522800, 552921)/952921, a rational unit vector (stereographic image of
(1434/1000, −1307/1000)), and

  M = (99/100)(I − u uᵀ).

M is symmetric, M² = (99/100)M and tr M = 2·(99/100), so its eigenvalues are 99/100, 99/100 and 0: M is positive
semidefinite of rank 2 with ρ(M) = 99/100 exactly. The reduced characteristic polynomial of M^(δ) (zero roots
removed) has degree 16. An exact Schur–Cohn count over ℚ finds 14 roots in |z| < 1 and none on |z| = 1, so two
roots have |z| > 1 and ρ(M^(δ)) > 1 (numerically about 1.0386). Hence ρ(M^(δ)) > 1 > λ^{1/(k+1)} and the iteration
diverges, although ρ(M) < 1. This answers Open Problem 6.1 negatively within positive semidefinite M, for this
instance. The check is `certify_psd.py` (with `schur_cohn.py`), and its output is stored in
`psd_certificate.json`; all arithmetic uses Python `fractions`.

This is one instance. It is not a family, it does not cover k = 1 or 2, and the Schur–Cohn count certifies that a
root lies outside the unit disk, not the value 1.0386.

## What does hold

If ρ(M) is replaced by μ = ρ(|M|), where |M| is the entrywise absolute value (for blocks, the ℓ×ℓ matrix of
block operator norms), the conjectured bound holds: ρ(M^(δ)) ≤ μ^{1/(k+1)} whenever μ < 1.

*Proof sketch.* For ε > 0 with μ + ε < 1, there is v > 0 with |M|v ≤ (μ + ε)v. Put ‖x‖_v = maxᵢ |xᵢ|/vᵢ and
m(t) = max_{0≤s≤k} ‖x̃^(t−s)‖_v. Then ‖x̃^(t+1)‖_v ≤ (μ + ε) m(t). So m is non-increasing, and
m(t + k + 1) ≤ (μ + ε) m(t). Letting ε → 0 gives the bound.

This is the quantitative form of the classical sufficiency theorem, and we make no novelty claim for it.

## Scope

**Claimed:** Theorem 1, the 16 certified block-Jacobi-shape instances, the unbounded family, and the single
positive semidefinite instance of Result 4. Together they
answer both questions of Open Problem 6.1 negatively, including within symmetric matrices with ‖M‖₂ = ρ(M).
The general-M answer was first given publicly in trureturing#21351, credited above.

**Not claimed:**
- *Positive semidefinite M with k = 1 or k = 2.* The certificate below has k = 5. For k = 1, 2 no PSD violation
  was found and nothing is proved either way; the question stays open there. Whether the PSD violation extends to
  every λ ∈ (0,1) and every k ≥ 1 is also not shown.
- *The other problems in the paper* (2.1, 3.1, 3.2, 4.2; Sections 1, 5 and 7).
- *A closed form for the block-Jacobi instances.*

## Reproduce

```
python3 verify_op61.py            # stdlib only; exit 0 = all 78 exact checks pass
python3 certify_psd.py            # stdlib only; exit 0 = the PSD certificate (Result 4) checks exactly
```
