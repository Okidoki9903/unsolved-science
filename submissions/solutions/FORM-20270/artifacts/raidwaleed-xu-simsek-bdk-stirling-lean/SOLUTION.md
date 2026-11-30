# FORM-20270: Lean 4 formalization of Xu's answer to Simsek's open problem on B(d, k)

**This is a formalization of a published result, not a new one.** The problem was solved by
Aimin Xu, *On an open problem of Simsek concerning the computation of a family of special numbers*,
Applicable Analysis and Discrete Mathematics 13 (2019), 61–72, doi:10.2298/AADM180804021X
(open-access PDF: http://pefmath.etf.rs/vol13num1/AADM-Vol13-No1-61-72.pdf). All mathematical credit
belongs to the author. The problem is due to Y. Simsek, AADM 12 (2018), 1–35.

## The problem (verbatim, Xu p. 62)

Simsek conjectured "B(d,k) = (kᵈ + x₁kᵈ⁻¹ + x₂kᵈ⁻² + ··· + x_{d−1}k) 2^{k−d}, where x₁, …, x_{d−1}, d
are positive integers, and proposed the following open problem: (I) How can we compute the
coefficients x₁, x₂, …, x_{d−1}? (II) We assume that for |x| < r, Σ_{k=1}^{∞} B(d,k) xᵏ = f_d(x). Is it
possible to find f_d(x) function?" Here B(n,k) = dⁿ/dtⁿ (eᵗ+1)ᵏ |_{t=0} (Golombek's identity).

## The answer (Xu)

* (I), Corollary 1: B(d,k) = (kᵈ + x₁kᵈ⁻¹ + ··· + x_{d−1}k) 2^{k−d} with
  x_{d−i} = Σ_{j=i}^{d} s(j,i) S(d,j) 2^{d−j} (s signed Stirling numbers of the first kind, S of the
  second kind). The xᵢ are integers, not always positive (x₃ = −2 for d = 4, Remark 4).
* (II), Corollary 3: f_d(x) = 2x/(1−2x) for d = 0 and Σ_{j=1}^{d} j! S(d,j) xʲ/(1−2x)^{j+1} for d ≥ 1.

## Coverage: whole answer or part?

**This package covers only part of the published answer.** The paper names Corollaries 1, 3, 4 and 5
as its answer (p. 62, Remarks 3 and 6). Formalized: Corollary 1 (answer to part I), Corollary 3 (the
explicit answer to part II), and Theorem 1 (the general-λ form of Corollary 1).
**Not formalized:** Theorem 2 / Corollary 2 (recurrences for Y and B), Lemma 1, Theorems 3–6 for general λ
(generating function in λ, its exponential generating function (30), recurrence (31), Eulerian form (37)),
Corollary 4 (a recurrence for f_d) and Corollary 5 (f_d via Eulerian polynomials). Corollaries 4–5 are
alternative forms of the answer to (II); Corollary 3 alone answers it. Proposition 1 / (17) is proved
only in the real, divided form `B_eq_sum_ff_real` (B(d,k) = Σ_m S(d,m) (k)_m 2^{k−m}).

## What `Form20270.lean` proves

Definitions: `stirling2`, `stirling1` (signed), by the standard recurrences; `ff x n` the falling factorial
(x)ₙ; `Y d k λ = Σ_{j=0}^{k} C(k,j) jᵈ λʲ` (Xu's (2) and p. 65); `B d k = Σ_{j=0}^{k} C(k,j) jᵈ` (Xu's (3));
`coef d i λ` = Xu's (20) coefficient of kⁱ; `xcoef d i` = Xu's (22) x_{d−i}, the coefficient of kⁱ.

* `pow_eq_sum_stirling2`, `ff_eq_sum_stirling1`: Xu's (13) and (12), which pin the recurrence
  definitions to the paper's Stirling numbers (and fix the sign convention of s).
* `B_eq_iteratedDeriv`: B(d,k) = `iteratedDeriv d (fun t => (exp t + 1)^k) 0` (Golombek's identity,
  the paper's definition of B); `Y_eq_iteratedDeriv` likewise for (λeᵗ+1)ᵏ.
* `theorem1_all`, `theorem1` (d ≥ 1): (λ+1)ᵈ Y(d,k;λ) = (λ+1)ᵏ Σ_{i=1}^{d} x_{d−i}(λ) kⁱ, all k, any
  commutative ring; `theorem1_ge`: Y(d,k;λ) = (Σ x_{d−i}(λ)kⁱ)(λ+1)^{k−d} for k ≥ d (domain, λ+1 ≠ 0);
  `coef_self`: x₀(λ) = λᵈ; `coef_zero`: no constant term.
* `corollary1` (d ≥ 1, all k): 2ᵈ B(d,k) = 2ᵏ Σ_{i=1}^{d} x_{d−i} kⁱ in ℤ; `corollary1_ge`:
  B(d,k) = (Σ x_{d−i}kⁱ) 2^{k−d} for k ≥ d; `corollary1_zpow`: the same for every k in ℚ with an integer
  exponent; `xcoef_self`: x₀ = 1 (monic, as conjectured); `B_zero`: B(0,k) = 2ᵏ.
* `corollary3` (d ≥ 1, |2x| < 1): `HasSum (fun k => B d (k+1) * x^(k+1)) (Σ_{j ∈ Icc 1 d} j! S(d,j) xʲ/(1−2x)^(j+1))`;
  `corollary3_zero`: the d = 0 case, sum 2x/(1−2x). Supporting: `hasSum_ff_geometric`,
  `hasSum_B_from_zero` (the series from k = 0).
* Checked instances: `xcoef_three` (1, 3, 0) and `xcoef_four` (1, 6, 3, −2) reproduce Remark 4;
  `remark4_d4`: 16·B(4,k) = 2ᵏ(k⁴+6k³+3k²−2k) for all k; an `example` evaluates B(4,6) directly; an
  `example` applies `corollary1_ge` at d = 4, k = 6; an `example` applies `corollary3` at d = 2, x = 1/4; an `example`
  applies `theorem1_ge` over ℤ at λ = 2, d = 2, k = 3; an `example` applies `corollary3_zero` at
  x = 1/4. Together these show the hypotheses of every main theorem can hold.

42 theorems, no `sorry`/`axiom`/`native_decide`; every theorem depends only on `propext`,
`Classical.choice`, `Quot.sound`. Compiled with Lean 4.33.1 / Mathlib v4.33.1 (exit 0, no messages).

## Reading choices and limits

* 2^{k−d} is a fraction when k < d; the all-k statement is the multiplied form 2ᵈB = 2ᵏP (and a `zpow`
  form in ℚ); the natural-exponent form is stated for k ≥ d.
* Corollary 1 is stated for d ≥ 1: for d = 0 the bracket "kᵈ + … + x_{d−1}k" is degenerate, and the
  paper's own value B(0,k) = 2ᵏ is proved separately.
* The radius r in (II) is not named in the paper; we prove convergence for |x| < 1/2.
* Stirling numbers are defined by recurrence, not combinatorially; (12) and (13) are proved, which
  determine them uniquely.
* The site uses Lean 4.36 / Mathlib v4.36, not installed here. Lemmas used whose names are recent and
  may drift: `Nat.add_one_mul_choose_eq`, `hasSum_choose_mul_geometric_of_norm_lt_one`,
  `hasSum_nat_add_iff`, `HasDerivAt.congr_deriv`; the derivative of a finite sum is proved locally. Untested on 4.36: `decide` on the Stirling sums
  (`xcoef_three`, `xcoef_four`, the `B 4 6` example), one `field_simp` in `B_eq_sum_ff_real`, and the
  `push_cast; rfl` steps in `B_eq_iteratedDeriv` / `B_eq_sum_ff_real`.
