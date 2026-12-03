# ARXB-30011, Question 1: steady states of the heterogeneous stem cell model

Source: J. Lei, *Evolutionary dynamics of cancer: from epigenetic regulation to cell population
dynamics — mathematical model framework, applications, and open problems*, arXiv:1908.07048v1,
Section 5.1 ("Question 1: Existence and uniqueness of the steady state solution"). The same
question is still listed as open in Lei, arXiv:2309.08064v3, Section 9.1. There, uniqueness
and stability are known when β does not depend on the epigenetic state (Situ & Lei, MBE 2017;
Su, Li, Lou & Wang, principal spectral theory for nonlocal systems), and are open for general
β(Q̂, x) and p(x, y).

This note covers the finite-state version, which the paper itself uses ("in the case of finite
discrete epigenetic state … from the Perron–Frobenius theorem"). Uniqueness and an exact
existence criterion are proved below for **state-dependent** β and **any irreducible** transition
kernel. Stability is shown to **fail** in general, by an exact example. `stem_steady_state.py`
checks every claim (exit 0).

## Setting

States j = 1..n. Equation (18) with Ω finite:

    dQ_i/dt = −(β_i(Q̂) + κ_i) Q_i + 2 Σ_j p_ij e_j β_j(Q̂) Q_j,   Q̂ = Σ_j ζ_j Q_j,

with e_j = e^{−μ_j}, p_ij ≥ 0 and Σ_i p_ij = 1 (p_ij is the probability that a daughter of a
state-j mother is in state i). With the delay of (11) restored, the steady-state equations are
the same with e_j = e^{−μ_j τ_j}, so (i)–(iii) below hold for (11) as well. Stability does not
carry over.

Write M(s) = F(s) − V(s), where F(s) = 2 P E B(s) ≥ 0, V(s) = diag(β_j(s) + κ_j), E = diag(e_j),
B = diag(β_j), and

    T(s)_ij = 2 p_ij e_j β_j(s) / (β_j(s) + κ_j)      (T = F V^{−1}).

Assumptions:
(H1) P is irreducible (every state can reach every state through inheritance);
(H2) μ_j < ∞, so e_j > 0;
(H3) each β_j is continuous, positive and nonincreasing in Q̂ (growth inhibition), and β_j + κ_j > 0;
(H4) ζ_j ≥ 0, not all zero;
(H5) for some j, κ_j > 0 and β_j is strictly decreasing.

## Theorem

Under (H1)–(H5):

1. **Uniqueness.** There is at most one nonzero nonnegative steady state. It is strictly positive.
2. **Existence.** Let ρ(s) = ρ(T(s)) and ρ_∞ = lim_{s→∞} ρ(s). A nonzero steady state exists
   iff ρ(0) > 1 > ρ_∞. Then Q̂* = s* is the unique root of ρ(s) = 1, and
   Q* = s* V(s*)^{−1} v / (ζ · V(s*)^{−1} v), where v > 0 is the Perron vector of T(s*).
3. When ρ(0) > 1, the zero state is unstable, because the spectral abscissa of M(0) is positive.

## Proof

*Reduction.* M(s)Q = 0 ⇔ F Q = V Q ⇔ T(s) u = u with u = V(s) Q. So Q ≠ 0, Q ≥ 0 is a steady
state with Q̂ = s exactly when T(s) has eigenvalue 1 with a nonnegative eigenvector u, and
ζ·V^{−1}u = s.

*Perron–Frobenius.* The zero pattern of T(s) is the pattern of P, because e_j β_j(s)/(β_j+κ_j) > 0
by (H2)–(H3). So T(s) is irreducible by (H1). For an irreducible nonnegative matrix, the only
eigenvalue that has a nonnegative eigenvector is ρ(T(s)), it is simple, and its eigenvector v is
strictly positive (Perron–Frobenius; Berman & Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Ch. 2). So a steady state with
Q̂ = s needs ρ(s) = 1, and then Q = α V^{−1} v with α > 0 fixed by α ζ·V^{−1}v = s. That is one
steady state per root s > 0, and it is strictly positive. Q̂ = s > 0 holds automatically because
ζ ≥ 0, ζ ≠ 0 and Q > 0.

*Monotonicity.* x ↦ x/(x + κ) is nondecreasing on x > 0 (strictly if κ > 0), and every β_j is
nonincreasing. So for s₁ < s₂, T(s₁) ≥ T(s₂) entrywise. If T(s₁) ≥ T(s₂), T(s₁) ≠ T(s₂) and T(s₁)
is irreducible, then ρ(T(s₁)) > ρ(T(s₂)) (Berman & Plemmons, Ch. 2). By (H5), column j of
T(s) strictly decreases (column j of P is nonzero because it sums to 1). So ρ is strictly
decreasing and continuous, and ρ(s) = 1 has at most one root. This gives 1.

*Existence.* If ρ(0) > 1 > ρ_∞, the intermediate value theorem gives a root s* > 0. If ρ(0) ≤ 1,
then ρ(s) < 1 for all s > 0. If ρ_∞ ≥ 1, then ρ(s) > ρ_∞ ≥ 1 for all s. Either way there is no
root. This gives 2.

*Zero state.* For F ≥ 0 and V a positive diagonal matrix, the spectral abscissa of F − V has the
sign of ρ(F V^{−1}) − 1 (Varga; van den Driessche & Watmough 2002, Lemma 1). At Q = 0 the
Jacobian is M(0). This gives 3. ∎

## The hypotheses are needed

* **Irreducibility (H1).** Take p(x, y) = δ(x − y), the no-transition case the paper uses in
  Question 2, so P = I. With two states, β_i(s) = c_i/(1+s), c = (3, 5), κ = (1, 1), μ = 0 and
  ζ = 1, both Q = (2, 0) and Q = (0, 4) are steady states (checked exactly).
* **Strict monotonicity (H5).** If every κ_j = 0, then T(s) = 2PE does not depend on s. Either no
  positive steady state exists, or (when ρ(2PE) = 1) every s > 0 gives one.

## Stability fails in general (exact counterexample)

Two states, irreducible P, ζ = (1, 1), Hill exponent 6:

    β_1 = 1/2 (constant),  β_2(s) = 1/(1 + s^6),   e = (1, 1/8)  (μ_2 = ln 8),
    P = [[1/2, 1/10], [1/2, 9/10]],   κ = (1/70, 1/20).

All of (H1)–(H5) hold, so the positive steady state is unique: Q* = (7/15, 8/15), Q̂* = 1.
The residual is exactly 0. The Jacobian of the ODE at Q* is

    J = M(1) + (∂_s M(1) Q*) ζᵀ = [[−6/175, −3/400], [28/25, 73/400]],

with trace 83/560 > 0 and determinant 3/1400 > 0. Both eigenvalues (≈ 0.0162 and 0.1320) are
real and positive, so the unique positive steady state is linearly unstable. The zero state is
unstable too (ρ(0) ≈ 1.0016 > 1). Numerically, solutions from two different starts approach the
same periodic orbit: Q̂ oscillates between about 0.295 and 3.233 with period about 1355. This
part is numerical evidence (LSODA, rtol 1e−10), not a proof.

Mechanism: a division in state 2 is a net loss (2e_2 = 1/4 < 1). When crowding (Q̂) shuts off
proliferation in that state, fewer cells are lost, so crowding feeds back positively on growth.
A steep Hill response makes this feedback destabilizing. Lei (2023, Section 9.1) reports
oscillations only with a positive delay τ. Here they occur with no delay.

## What remains open

* **Stability with the paper's own Michaelis–Menten feedback** (15), β = β̄ g(x) θ/(θ + Q̂) + β₁,
  which is Hill exponent 1. In 3000 seeded random instances (885 with a positive steady state) and
  in an earlier adversarial Nelder–Mead search, every steady state was stable. Part A also found
  8 unstable instances among 874 when Hill exponents 1–6 were mixed. We do not have a proof for
  exponent 1.
* **The continuum Ω ⊂ ℝ.** For compact Ω and a continuous, strictly positive kernel p (e.g. the
  Beta kernel (14) on a closed subinterval), the same argument should go through with Jentzsch's
  theorem and strict monotonicity of the spectral radius for positive integral operators. That
  version is not written out or checked here. The script checks only a 120-state discretization
  of the paper's 1-D example.
* Questions 2–4 of the paper are not addressed.
