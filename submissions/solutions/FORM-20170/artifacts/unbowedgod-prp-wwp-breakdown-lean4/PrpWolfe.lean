import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Strong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-
FORM-20170: specification audit.

The cataloged problem is "the two open problems" of unconstrained optimization: global convergence of
the Polak–Ribière–Polyak (PRP) conjugate gradient method, and of BFGS, for nonconvex functions under the
weak Wolfe–Powell (WWP) line search.

This file shows that the PRP half is not well posed without a descent safeguard. Already for the
strongly convex quadratic `f x = ‖x‖² / 2`, in every nonzero inner product space, from every nonzero
starting point and for all WWP parameters `0 < δ < 1/2`, `δ < σ < 1`, some admissible first step leads
to a nonstationary point at which the next PRP direction is an ascent direction. No step length
satisfies the WWP conditions there, so the method has no second iterate.

Conversely (`one_dim_convergence`), in dimension one every WWP method with descent directions (so also
BFGS, whose matrices stay positive) satisfies `liminf |f'(x_k)| = 0` for every `C¹` function bounded below,
convex or not.  The audit asks that the dimension and the descent property be part of the statement.
-/

open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace PRPWolfe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weak Wolfe–Powell conditions for the step `α` along `d` from `x`; `g` is the gradient of `f`. -/
def WWP (f : E → ℝ) (g : E → E) (δ σ : ℝ) (x d : E) (α : ℝ) : Prop :=
  0 < α ∧ f (x + α • d) ≤ f x + δ * α * ⟪g x, d⟫_ℝ ∧ σ * ⟪g x, d⟫_ℝ ≤ ⟪g (x + α • d), d⟫_ℝ

/-- The PRP parameter. -/
noncomputable def beta (g₀ g₁ : E) : ℝ := ⟪g₁, g₁ - g₀⟫_ℝ / ‖g₀‖ ^ 2

/-- A run of the PRP method with a WWP line search: `x k`, `d k`, `α k` for all `k`. -/
structure Run (f : E → ℝ) (g : E → E) (δ σ : ℝ) (x d : ℕ → E) (α : ℕ → ℝ) : Prop where
  start : d 0 = -g (x 0)
  wwp : ∀ k, WWP f g δ σ (x k) (d k) (α k)
  next : ∀ k, x (k + 1) = x k + α k • d k
  dir : ∀ k, d (k + 1) = -g (x (k + 1)) + beta (g (x k)) (g (x (k + 1))) • d k

/-- The quadratic `‖x‖² / 2`, with gradient the identity. -/
noncomputable def q (x : E) : ℝ := ‖x‖ ^ 2 / 2

theorem hasFDerivAt_q (x : E) : HasFDerivAt (q : E → ℝ) (innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1 / 2 : ℝ)
  have e1 : (fun y : E => ‖y‖ ^ 2 * (1 / 2 : ℝ)) = q := by funext y; unfold q; ring
  rw [e1] at h
  convert h using 1
  ext y
  simp

theorem strongConvexOn_q : StrongConvexOn (Set.univ : Set E) 1 (q : E → ℝ) := by
  rw [strongConvexOn_iff_convex]
  have : (fun x : E => q x - 1 / (2 : ℝ) * ‖x‖ ^ 2) = fun _ => 0 := by
    funext x; unfold q; ring
  rw [this]
  exact convexOn_const 0 convex_univ

theorem q_bounded_below (x : E) : 0 ≤ q x := by unfold q; positivity

/-- Values after the first step `1 + c` along `-v`. -/
theorem first_step (v : E) (c : ℝ) : v + (1 + c) • (-v) = -(c • v) := by
  rw [smul_neg, add_smul, one_smul]; abel

theorem beta_val {v : E} (hv : v ≠ 0) (c : ℝ) : beta v (-(c • v)) = c * (1 + c) := by
  have hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hv)
  unfold beta
  rw [div_eq_iff hn]
  have e : -(c • v) - v = -((1 + c) • v) := by rw [add_smul, one_smul]; abel
  rw [e, inner_neg_neg, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- The second PRP direction is `-c² v`. -/
theorem dir_val {v : E} (hv : v ≠ 0) (c : ℝ) :
    -(-(c • v)) + beta v (-(c • v)) • (-v) = -(c ^ 2 • v) := by
  rw [beta_val hv, neg_neg, smul_neg, ← sub_eq_add_neg, ← sub_smul, ← neg_smul]
  congr 1
  ring

/-- The overshooting step is admissible for every `δ < 1/2` and every `σ > 0`. -/
theorem first_step_wwp {δ σ c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 - 2 * δ) (hσ : 0 < σ) {v : E} :
    WWP (q : E → ℝ) id δ σ v (-v) (1 + c) := by
  refine ⟨by linarith, ?_, ?_⟩
  · rw [first_step]
    unfold q
    simp only [id, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have h := sq_nonneg ‖v‖
    have key : c ^ 2 / 2 ≤ 1 / 2 - δ * (1 + c) := by nlinarith
    nlinarith
  · rw [first_step]
    simp only [id, inner_neg_right, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h := sq_nonneg ‖v‖
    nlinarith [mul_nonneg hc0.le h, mul_nonneg hσ.le h]

/-- At the next point the PRP direction is an ascent direction. -/
theorem ascent {v : E} (hv : v ≠ 0) {c : ℝ} (hc : 0 < c) :
    0 < ⟪(id (-(c • v)) : E), -(c ^ 2 • v)⟫_ℝ := by
  have hn : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) _
  simp only [id, inner_neg_neg, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  positivity

/-- Along an ascent direction of `q` no step satisfies even the sufficient decrease condition, if
`δ ≤ 1`. -/
theorem no_step {δ σ : ℝ} (hδ : δ ≤ 1) {x d : E} (h : 0 < ⟪(id x : E), d⟫_ℝ) (α : ℝ) :
    ¬ WWP (q : E → ℝ) id δ σ x d α := by
  rintro ⟨hα, h1, -⟩
  have e : q (x + α • d) = q x + α * ⟪(id x : E), d⟫_ℝ + α ^ 2 * ‖d‖ ^ 2 / 2 := by
    unfold q
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [id]
    ring
  rw [e] at h1
  have h2 : δ * α * ⟪(id x : E), d⟫_ℝ ≤ α * ⟪(id x : E), d⟫_ℝ := by
    have : 0 ≤ α * ⟪(id x : E), d⟫_ℝ := by positivity
    nlinarith
  have hd : d ≠ 0 := by rintro rfl; simp at h
  have h3 : 0 < α ^ 2 * ‖d‖ ^ 2 / 2 := by
    have := norm_pos_iff.2 hd
    positivity
  linarith

/-- **Breakdown of PRP under WWP.** For `q = ‖·‖²/2`, all `0 < δ < 1/2`, `δ < σ < 1` and every nonzero
starting point `v`, there is an admissible WWP step after which the iterate is not stationary, the PRP
direction is an ascent direction, and no WWP step exists. -/
theorem prp_breakdown {δ σ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (h2 : δ < σ) (_h3 : σ < 1) {v : E}
    (hv : v ≠ 0) : ∃ α : ℝ, WWP (q : E → ℝ) id δ σ v (-v) α ∧
      v + α • (-v) ≠ 0 ∧
      0 < ⟪(id (v + α • (-v)) : E), -(id (v + α • (-v))) +
        beta (id v) (id (v + α • (-v))) • (-v)⟫_ℝ ∧
      ∀ α' : ℝ, ¬ WWP (q : E → ℝ) id δ σ (v + α • (-v))
        (-(id (v + α • (-v))) + beta (id v) (id (v + α • (-v))) • (-v)) α' := by
  have hc : 0 < 1 - 2 * δ := by linarith
  refine ⟨1 + (1 - 2 * δ), first_step_wwp hc le_rfl (by linarith), ?_, ?_, ?_⟩
  · rw [first_step, neg_ne_zero]
    exact smul_ne_zero hc.ne' hv
  · rw [first_step]
    have := ascent hv hc
    rw [← dir_val hv] at this
    exact this
  · intro α'
    rw [first_step]
    have := ascent hv hc
    rw [← dir_val hv] at this
    exact no_step (by linarith) this α'

/-- Consequently no infinite run starts with that step: "PRP with any WWP line search converges" is not
even a statement about a well-defined iteration, for the simplest strongly convex function. -/
theorem no_run {δ σ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (h2 : δ < σ) (h3 : σ < 1) {v : E}
    (hv : v ≠ 0) : ∃ α₀ : ℝ, WWP (q : E → ℝ) id δ σ v (-v) α₀ ∧
      ∀ (x d : ℕ → E) (α : ℕ → ℝ), x 0 = v → α 0 = α₀ →
        ¬ Run (q : E → ℝ) id δ σ x d α := by
  obtain ⟨α₀, hw, -, -, hno⟩ := prp_breakdown h0 h1 h2 h3 hv
  refine ⟨α₀, hw, fun x d α hx hα hrun => ?_⟩
  have hd0 : d 0 = -v := by rw [hrun.start, hx]; rfl
  have hx1 : x 1 = v + α₀ • (-v) := by rw [hrun.next 0, hx, hα, hd0]
  have hd1 : d 1 = -(id (v + α₀ • (-v))) + beta (id v) (id (v + α₀ • (-v))) • (-v) := by
    rw [hrun.dir 0, hx1, hx, hd0]
  have := hrun.wwp 1
  rw [hx1, hd1] at this
  exact hno _ this

/-- A run always has descent directions, so any convergence theorem for `Run` silently assumes the
descent property that PRP does not provide. -/
theorem Run.descent {δ σ : ℝ} (hδ : δ ≤ 1) {x d : ℕ → E} {α : ℕ → ℝ}
    (h : Run (q : E → ℝ) id δ σ x d α) (k : ℕ) : ⟪(id (x k) : E), d k⟫_ℝ ≤ 0 := by
  by_contra hcon
  push Not at hcon
  exact no_step hδ hcon _ (h.wwp k)

/-- **Dimension one.** For every differentiable `f : ℝ → ℝ` with continuous derivative and bounded
below, every sequence produced by descent directions and WWP steps has `inf |f'(x_k)| = 0`. Convexity
is not needed. -/
theorem one_dim_convergence {f f' : ℝ → ℝ} (hf' : Continuous f') {m : ℝ} (hm : ∀ x, m ≤ f x)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ < 1) {x d α : ℕ → ℝ}
    (hw : ∀ k, 0 < α k ∧ f (x k + α k * d k) ≤ f (x k) + δ * α k * (f' (x k) * d k) ∧
      σ * (f' (x k) * d k) ≤ f' (x k + α k * d k) * d k)
    (hnext : ∀ k, x (k + 1) = x k + α k * d k) (hdesc : ∀ k, f' (x k) * d k < 0) :
    ∀ ε > 0, ∃ k, |f' (x k)| < ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  -- the steps are summable
  have hstep : ∀ k, δ * ε * |x (k + 1) - x k| ≤ f (x k) - f (x (k + 1)) := by
    intro k
    obtain ⟨hα, h1, -⟩ := hw k
    rw [← hnext] at h1
    have e : |x (k + 1) - x k| = α k * |d k| := by
      rw [hnext, add_sub_cancel_left, abs_mul, abs_of_pos hα]
    have e2 : f' (x k) * d k = -(|f' (x k)| * |d k|) := by
      rw [← abs_mul, abs_of_neg (hdesc k), neg_neg]
    rw [e2] at h1
    rw [e]
    have h3 : ε * |d k| ≤ |f' (x k)| * |d k| := mul_le_mul_of_nonneg_right (hcon k) (abs_nonneg _)
    have h4 : δ * α k * (ε * |d k|) ≤ δ * α k * (|f' (x k)| * |d k|) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have hsum : Summable fun k => |x (k + 1) - x k| := by
    refine summable_of_sum_range_le (c := (f (x 0) - m) / (δ * ε)) (fun k => abs_nonneg _) fun n => ?_
    rw [le_div_iff₀ (by positivity), Finset.sum_mul]
    have h : ∀ n, ∑ k ∈ Finset.range n, |x (k + 1) - x k| * (δ * ε) ≤ f (x 0) - f (x n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        linarith [hstep n]
    linarith [h n, hm (x n)]
  have hcauchy : CauchySeq x := cauchySeq_of_summable_dist (by
    refine hsum.congr fun k => ?_
    rw [Real.dist_eq, abs_sub_comm])
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hg : Filter.Tendsto (fun k => f' (x k)) Filter.atTop (nhds (f' y)) :=
    (hf'.tendsto y).comp hy
  have hg1 : Filter.Tendsto (fun k => f' (x (k + 1))) Filter.atTop (nhds (f' y)) :=
    hg.comp (Filter.tendsto_add_atTop_nat 1)
  have hyne : f' y ≠ 0 := by
    have habs : Filter.Tendsto (fun k => |f' (x k)|) Filter.atTop (nhds |f' y|) := hg.abs
    have : ε ≤ |f' y| := ge_of_tendsto' habs hcon
    intro h0
    rw [h0, abs_zero] at this
    linarith
  -- the curvature condition bounds the gradient ratio
  have hratio : ∀ k, f' (x (k + 1)) / f' (x k) ≤ σ := by
    intro k
    obtain ⟨hα, -, h2⟩ := hw k
    rw [← hnext] at h2
    have hne : f' (x k) ≠ 0 := by
      intro h0; have := hdesc k; rw [h0, zero_mul] at this; exact lt_irrefl _ this
    have e : f' (x (k + 1)) * d k = f' (x (k + 1)) / f' (x k) * (f' (x k) * d k) := by
      field_simp
    rw [e] at h2
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_neg_right hlt (hdesc k)
    linarith
  have hlim : Filter.Tendsto (fun k => f' (x (k + 1)) / f' (x k)) Filter.atTop
      (nhds (f' y / f' y)) := hg1.div hg hyne
  rw [div_self hyne] at hlim
  have := le_of_tendsto' hlim hratio
  linarith

end PRPWolfe
