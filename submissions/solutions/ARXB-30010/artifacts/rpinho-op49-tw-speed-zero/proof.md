# ARXB-30010, Open Problem 49: travelling waves of the nonlocal aggregation model (2.9)

Source: H. Wang and Y. Salmaniw, *Open problems in PDE models for knowledge-based animal movement via
nonlocal perception and cognitive mapping*, arXiv:2201.09150v3, Section 4.5.

> Open Problem 49. Do travelling wave solutions exist solving the nonlocal problem (2.9) when the
> detection function is chosen to be any of the forms defined in 2.3? In cases where the answer is
> affirmative, is it possible to then compute or estimate the wave speed depending on the form of
> detection function or perceptual radius? What role do the rates of advection and/or diffusion play?

Model (2.9) on Ω = ℝ:  u_t = d u_xx − γ (u (g∗u)_x)_x,  d > 0, γ ∈ ℝ.

The kernels in (2.3) (top-hat, Gaussian, exponential) are even, integrable and have integral 1.
The paper's hypotheses i) and ii) require that of every admissible kernel. That is all that is used
below.

## Answer

The speed is always zero. For every even kernel, every travelling wave of (2.9) is a standing wave
with c = 0, whatever d, γ and R are. So "travelling waves" of (2.9) are exactly the nonconstant
steady states, d ln w − γ g∗w ≡ const. Nonconstant ones can only exist with enough attraction:
sup w ≥ d/γ. With γ ≤ 0 and the Gaussian or exponential kernel there are none.

This is the standard fact that a gradient flow has no moving coherent structures, made explicit for
(2.9). (2.9) is the Wasserstein gradient flow of E[u] = ∫ d(u ln u − u) − (γ/2) u (g∗u) when g is
even. We don't claim the principle is new. As far as we can find, it has not been written down
for this open problem.

## Theorem

Let g ∈ L¹(ℝ) be even with ∫g = 1. Let u(x,t) = w(x − ct) solve (2.9), with w ∈ C²(ℝ),
0 < m ≤ w ≤ M, and w′, w″ bounded. Put μ = d ln w − γ g∗w.

(a) **Fronts.** If w → u_± as x → ±∞ with u_− ≠ u_+ and w′ → 0, then c = 0 and μ is constant.
(b) **Pulses.** If w → u_∞ at both ends, w′ → 0, and v = w − u_∞ ∈ L²(ℝ) with v′ ∈ L²(ℝ), then c = 0
    and μ is constant.
(c) **Wave trains.** If w is periodic, then c = 0 and μ is constant.

## Proof

Substitute u = w(x − ct). Since d w′ = w (d ln w)′,

    −c w′ = (d w′ − γ w (g∗w)′)′ = (w μ′)′.                                    (TW)

(g∗w)′ = g∗w′ is bounded. It tends to 0 at ±∞ when w′ → 0, by dominated convergence (g ∈ L¹).

(a) Integrate (TW) over [−A, A]: −c (w(A) − w(−A)) = [w μ′]_{−A}^{A}. As A → ∞, w μ′ = d w′ − γ w (g∗w′)
tends to 0 at both ends. So c (u_+ − u_−) = 0, hence c = 0. Then (TW) gives w μ′ ≡ const = 0.

(b) Multiply (TW) by μ and integrate over [−A, A]:

    −c ∫ w′ μ = [w μ′ μ]_{−A}^{A} − ∫ w (μ′)².

μ is bounded (|ln w| and |g∗w| ≤ M are), and w μ′ → 0, so the boundary term vanishes as A → ∞.
On the left, ∫ w′ μ = d [w ln w − w]_{−A}^{A} − γ u_∞ [v]_{−A}^{A} − γ ∫ v′ (g∗v). The first two terms
tend to 0 because the limits at the two ends are equal. The last integral converges absolutely
(v′, g∗v ∈ L²). By Plancherel it equals (1/2π) ∫ iξ ĝ(ξ) |v̂(ξ)|² dξ. Here ĝ is real because g is
even, so this number is purely imaginary. It is also real, so it is 0. Therefore ∫_ℝ w (μ′)² = 0,
so μ′ ≡ 0. Then (TW) gives c w′ ≡ 0: either c = 0 or w is constant.

(c) Do the same over one period. The boundary terms cancel by periodicity, and
∫_0^P v′ (g∗v) = 0 by the same argument with Fourier series. ∎

## Systems (2.10) under detailed balance (part of Open Problem 52)

For n species, u_{i,t} = d_i u_{i,xx} − (u_i Σ_j γ_ij (g∗u_j)_x)_x. Suppose there are weights a_i > 0
with a_i γ_ij = a_j γ_ji (detailed balance; self-interaction γ_ii = 0 is allowed). Then every
travelling wave (w_1, …, w_n)(x − ct) has c = 0, under the same assumptions as (a)–(c) for each
species.

Proof. With μ_i = d_i ln w_i − Σ_j γ_ij g∗w_j, each species satisfies −c w_i′ = (w_i μ_i′)′. If some
species has different limits, integrating its equation gives c = 0 as in (a). Otherwise, multiply
equation i by a_i μ_i, integrate and sum over i:

    −c Σ_i a_i ∫ w_i′ μ_i = −Σ_i a_i ∫ w_i (μ_i′)².

The entropy and constant terms on the left vanish as in (b), which leaves Σ_ij S_ij B_ij with
S_ij = a_i γ_ij and B_ij = ∫ v_i′ (g∗v_j). Here B is antisymmetric: integrate by parts, and use that
g is even. S is symmetric by detailed balance. So the sum is 0, every μ_i is constant, and c = 0. ∎

Without detailed balance, for example pursuit–evasion with γ_12 > 0 > γ_21, the pairing does not
vanish (check 5 in the script), so this argument says nothing. A short scan with self-attraction
plus pursuit–evasion (top-hat, L = 20) gave irregular moving patterns but no clean constant-speed
wave. We did not pursue it, and make no claim either way.

## Which standing waves can exist

A standing pulse on the background u_∞ satisfies d (ln w − ln u_∞) = γ g∗v. Multiply by v and
integrate:

    d ∫ (ln w − ln u_∞)(w − u_∞) = γ ∫ v (g∗v) = (γ/2π) ∫ ĝ |v̂|².

By the mean value theorem, the left side is at least (d / sup w) ∫ v². Also |ĝ| ≤ 1. So:

* if γ > 0 and the pulse is nonconstant, then sup w ≥ d/γ;
* if γ ≤ 0 and ĝ ≥ 0 (the Gaussian ĝ = e^{−ξ²R²/2} and the exponential ĝ = 1/(1 + ξ²R²)), the left
  side is > 0 unless v ≡ 0 and the right side is ≤ 0. So there is no nonconstant standing pulse.
  The top-hat (ĝ = sin(ξR)/(ξR) changes sign) is not covered.

## Numerical companion (tw_speed_zero.py, exit 0)

Periodic grid (L = 20, 512 points), FFT convolution with the exact kernel transforms:

1. ∫ v′ (g∗v) = 0 to ≤ 1e−16 relative for all three kernels. For a non-even kernel (top-hat on
   [0, 2R]) it is 0.55: the evenness hypothesis matters.
2. ∫ w′ μ = 0 for a localized profile (≤ 1.4e−16).
3. With γ = 1.1, d = 1, R = 1 and a bump on background 1, the flow of (2.9) settles for each kernel
   on a nonconstant standing pulse. Zero-flux residual ≤ 9e−10 of d·max|u_x|, peak position fixed
   over the second half of the run, mass conserved, sup w (21.6, 22.6, 46.7) ≥ d/γ.
4. With γ = −3, the Gaussian and exponential kernels return to the constant state (oscillation
   ≤ 1.2e−13).

Points 3 and 4 are on a torus and are numerical evidence, not proofs.

## What this does not settle

* Existence of standing fronts (u_− ≠ u_+) on ℝ for γ > 0. In the local limit, w″ ∝ d ln w − γ w − C
  has u_− as a saddle and u_+ as a centre, so it has no front, only pulses. For the nonlocal kernels
  this is not proved here.
* A rigorous existence proof for standing pulses on ℝ (only computed on a torus), and the γ < 0
  top-hat case.
* Open Problems 50, 51, 53 (delay, distributed delay, system (2.11)), and Open Problem 52 for (2.10) without
  detailed balance: those systems are not gradient flows, and travelling waves may well exist
  there.

## Open Problems 50, 51 and 53: memory and marks, with f ≡ 0

The same flux argument covers the three scalar models where the map lags behind the population:
(2.20) (discrete delay), (2.28) (distributed delay, weak or strong kernel (2.27)) and (2.11) with n = 1
(one species and its marks, p_t = αu − μp). In all three, for u = w(x − ct), the advective potential is
a(x,t) = A(x − ct) with

    A(ξ) = ∫_0^∞ (k_s ∗ w)(ξ + cs) dν(s),

where ν is a finite positive measure on [0, ∞) and each k_s is an even probability kernel:
(2.20) ν = δ_τ, k = δ; (2.28) ν = G(s) ds, k_s = heat kernel at time d₃s; (2.11) ν = α e^{−μs} ds, k = g.

**Lemma.** Take f ≡ 0, and let w ∈ C² with 0 < m ≤ w ≤ M, w′ bounded, w → u_± and w′ → 0 at ±∞.

(a) If u_− ≠ u_+, then c = 0.
(b) If u_− = u_+ = u_∞, w − u_∞ ∈ L¹, and w − u_∞ has one sign (a hump or a dip), then c = 0.
(c) If c = 0, the memory drops out: A = ν([0,∞)) K ∗ w with K = ∫ k_s dν / ν([0,∞)), an even probability
    kernel. So the wave is a standing wave of (2.9) with kernel K: d ln w − γ ν([0,∞)) K ∗ w ≡ const.

Proof. The profile satisfies −c w′ = (d w′ − γ w A′)′. A′ is bounded and tends to 0 at ±∞, and A has
limits at ±∞ (dominated convergence). (a) Integrate over ℝ: c (u_+ − u_−) = 0. (b) Integrating from −∞
gives −c (w − u_∞) = d w′ − γ w A′. Divide by w and integrate over [−L, L]:
−c ∫ (w − u_∞)/w = d ln(w(L)/w(−L)) − γ (A(L) − A(−L)) → 0. The integrand on the left has one sign and is
not identically 0, so c = 0. (c) With c = 0, w(ξ + cs) = w(ξ). ∎

Consequences:
- **OP50, (2.20) with f ≡ 0:** K = δ. Then d ln w − γ w is constant along w, and d ln u − γ u is
  strictly monotone on each side of u = d/γ, so a continuous w is constant. (2.20) with f ≡ 0 has no
  travelling fronts and no hump or dip pulses, for any τ, d, γ.
- **OP51, (2.28) with f ≡ 0:** K is the Laplace kernel e^{−|x|/ℓ}/(2ℓ) for the weak kernel and
  (1 + |x|/ℓ) e^{−|x|/ℓ}/(4ℓ) for the strong kernel, ℓ = √(d₃τ). Fronts and hump or dip pulses are
  standing waves of (2.9) with these kernels, so the OP49 theorem applies.
- **OP53, (2.11) with n = 1:** fronts and hump or dip pulses are standing waves of (2.9) with kernel g
  and advection rate γα/μ.

Not covered: sign-changing pulses and wave trains of the delay models. With a delay the pairing
∫ v′(ξ) v(ξ + cτ) dξ is no longer zero, so the OP49 argument for (b)-(c) there does not carry over, and
moving wave trains may exist.

## Open Problem 50 with logistic growth: wave speed (numerical)

`op50_51_53_check.py` integrates (2.20) with f(u) = u(1 − u), d = 1, from a step (history u = step for
t ≤ 0), with conservative finite differences, and measures the speed of the u = 1/2 level between
t = 50 and t = 100. For |γ| < d the constant states 0 and 1 are linearly stable for every τ (the
characteristic equation is λ = −dk² + γk² e^{−λτ}, and |γ| < d gives Re λ < 0); this is the range checked.

- γ ∈ {−0.9, −0.5, 0, 0.5, 0.9}, τ ∈ {0, 1, 5}: all 15 speeds are 1.9770-1.9800. The pulled-front value
  for this window, 2 − (3/2) ln 2 / 50 = 1.9792 (Bramson's correction), is within 0.0025 of every one.
  At h = 0.05 the two extreme cases give 1.9798 and 1.9799. So within |γ| < d, the front speed is the
  linear speed 2√(d f′(0)) and does not depend on τ or γ, to 3 decimals.
- Behind the front, γ = 0.9 with τ = 5 overshoots (max u = 1.18 at h = 0.1, 1.67 at h = 0.05). That part
  is not grid-converged, and no claim is made about it.
- Without delay and with strong repulsion the front is pushed: τ = 0, γ = −3 gives 2.041 and γ = −6 gives
  2.309 (D(u) = d + |γ|u). With τ > 0 and |γ| > d the constant state u = 1 is linearly unstable at
  short wavelengths, so that case was not run.

The kernel reductions in (c) are checked by quadrature (max error 1.2e-12).
