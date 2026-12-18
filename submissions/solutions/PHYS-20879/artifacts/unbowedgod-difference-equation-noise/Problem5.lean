import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.BorelCantelli

/-!
# PHYS-20879, Problem 5 (Shaikhet, Mathematics 10(3):474, 2022, Section 3.1)

Equation (24): `x_{i+1} = a x_i + b x_{i-1} + σ_i x_i ξ_{i+1}`.

* (1) `problem5_1`: if `|b| < 1`, `|a| < 1 - b` and `σ_i² → 0`, then the zero solution is
  asymptotically mean square stable. No summability of `σ_i²` is needed.
* (2) `stable_of_avg`, `problem5_2`, `c0_pos`: conditions on `limsup (1/n) Σ_{i<n} σ_i²`.
  `const_iff`: `T(a,b)` is the exact threshold for constant `σ`.
  `avg_sg_lt`, `not_stable`: `limsup (1/n) Σ σ_i² < T(a,b)` does not imply mean square stability.
* (3) `stabilization`, `stabilized_by_noise`: a stabilization-by-noise condition.
* `exists_noise`, `slow_fading_exists`: the hypotheses are not vacuous.
-/

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace ShaikhetDiff

set_option linter.unusedSectionVars false

/-- The noise of Problem 5: `F_i`-adapted, independent of the past, identically distributed,
`E ξ_i = 0`, `E ξ_i² = 1`. -/
structure Noise {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℕ mΩ)
    (ξ : ℕ → Ω → ℝ) : Prop where
  adapted : ∀ i, Measurable[F i] (ξ i)
  indep : ∀ i, Indep (MeasurableSpace.comap (ξ (i + 1)) inferInstance) (F i) P
  ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P
  mean : ∀ i, ∫ ω, ξ i ω ∂P = 0
  second : ∀ i, ∫ ω, ξ i ω ^ 2 ∂P = 1

/-- Equation (24): `x_{i+1} = a x_i + b x_{i-1} + σ_i x_i ξ_{i+1}`. The state is the pair
`(x_i, x_{i-1})`, the initial pair is `(φ₀, φ₋₁)`. -/
def pairs {Ω : Type*} (a b : ℝ) (σ : ℕ → ℝ) (ξ : ℕ → Ω → ℝ) (φ₀ φ₁ : Ω → ℝ) :
    ℕ → Ω → ℝ × ℝ
  | 0, ω => (φ₀ ω, φ₁ ω)
  | n + 1, ω =>
    let p := pairs a b σ ξ φ₀ φ₁ n ω
    (a * p.1 + b * p.2 + σ n * p.1 * ξ (n + 1) ω, p.1)

/-- The solution `x_n`. -/
def sol {Ω : Type*} (a b : ℝ) (σ : ℕ → ℝ) (ξ : ℕ → Ω → ℝ) (φ₀ φ₁ : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (pairs a b σ ξ φ₀ φ₁ n ω).1

/-- Initial data: `F_0`-measurable and square integrable. -/
structure Init {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℕ mΩ)
    (φ : Ω → ℝ) : Prop where
  meas : Measurable[F 0] φ
  sq : MemLp φ 2 P

/-- Mean square stability of the zero solution. -/
def MSStable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℕ mΩ)
    (ξ : ℕ → Ω → ℝ) (a b : ℝ) (σ : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ φ₀ φ₁, Init P F φ₀ → Init P F φ₁ →
    (∫ ω, φ₀ ω ^ 2 ∂P < δ) → (∫ ω, φ₁ ω ^ 2 ∂P < δ) →
    ∀ n, ∫ ω, sol a b σ ξ φ₀ φ₁ n ω ^ 2 ∂P < ε

/-- Asymptotic mean square stability of the zero solution. -/
def AMSStable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℕ mΩ)
    (ξ : ℕ → Ω → ℝ) (a b : ℝ) (σ : ℕ → ℝ) : Prop :=
  MSStable P F ξ a b σ ∧ ∀ φ₀ φ₁, Init P F φ₀ → Init P F φ₁ →
    Tendsto (fun n => ∫ ω, sol a b σ ξ φ₀ φ₁ n ω ^ 2 ∂P) atTop (𝓝 0)

/-- The averaged noise power `μ(n) = (1/n) Σ_{i<n} σ_i²`, the analogue of (19). -/
noncomputable def avg (σ : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ range n, σ i ^ 2) / n

section moments
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {a b : ℝ} {σ : ℕ → ℝ} {φ₀ φ₁ : Ω → ℝ}

lemma Noise.memLp (h : Noise P F ξ) (i : ℕ) : MemLp (ξ i) 2 P := by
  have hm : Measurable (ξ i) := (h.adapted i).mono (F.le i) le_rfl
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  by_contra hcon
  have := integral_undef hcon
  rw [h.second i] at this
  norm_num at this

lemma meas_pairs (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) (n : ℕ) :
    Measurable[F n] (fun ω => (pairs a b σ ξ φ₀ φ₁ n ω).1) ∧
    Measurable[F n] (fun ω => (pairs a b σ ξ φ₀ φ₁ n ω).2) := by
  induction n with
  | zero => exact ⟨h₀.meas, h₁.meas⟩
  | succ n ih =>
    have m1 := ih.1.mono (F.mono (Nat.le_succ n)) le_rfl
    have m2 := ih.2.mono (F.mono (Nat.le_succ n)) le_rfl
    refine ⟨?_, m1⟩
    simp only [pairs]
    exact ((m1.const_mul a).add (m2.const_mul b)).add
      ((m1.const_mul (σ n)).mul (h.adapted (n + 1)))

lemma indepFun_next (h : Noise P F ξ) (n : ℕ) {g : Ω → ℝ} (hg : Measurable[F n] g) :
    IndepFun g (ξ (n + 1)) P :=
  (indep_of_indep_of_le_right (h.indep n) hg.comap_le).symm

lemma memLp_mul_next (h : Noise P F ξ) (n : ℕ) {g : Ω → ℝ} (hg : Measurable[F n] g)
    (hg2 : MemLp g 2 P) : MemLp (fun ω => g ω * ξ (n + 1) ω) 2 P := by
  have hgm : Measurable g := hg.mono (F.le n) le_rfl
  have hξm : Measurable (ξ (n + 1)) := (h.adapted (n + 1)).mono (F.le _) le_rfl
  refine (memLp_two_iff_integrable_sq (f := fun ω => g ω * ξ (n + 1) ω)
    (hgm.mul hξm).aestronglyMeasurable).2 ?_
  have hind := (indepFun_next h n hg).comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2)
    (by fun_prop) (by fun_prop)
  have := hind.integrable_mul hg2.integrable_sq (h.memLp (n + 1)).integrable_sq
  refine this.congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply, Function.comp]
  ring

lemma memLp_pairs (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) (n : ℕ) :
    MemLp (fun ω => (pairs a b σ ξ φ₀ φ₁ n ω).1) 2 P ∧
    MemLp (fun ω => (pairs a b σ ξ φ₀ φ₁ n ω).2) 2 P := by
  induction n with
  | zero => exact ⟨h₀.sq, h₁.sq⟩
  | succ n ih =>
    refine ⟨?_, ih.1⟩
    have hx := (meas_pairs (a := a) (b := b) (σ := σ) h h₀ h₁ n).1
    have m3 : MemLp (fun ω => σ n * ((pairs a b σ ξ φ₀ φ₁ n ω).1 * ξ (n + 1) ω)) 2 P :=
      (memLp_mul_next h n hx ih.1).const_mul (σ n)
    have m12 : MemLp (fun ω => a * (pairs a b σ ξ φ₀ φ₁ n ω).1
        + b * (pairs a b σ ξ φ₀ φ₁ n ω).2) 2 P := (ih.1.const_mul a).add (ih.2.const_mul b)
    have := m12.add m3
    refine this.ae_eq (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, pairs]
    ring

lemma int_mul_next (h : Noise P F ξ) (n : ℕ) {g : Ω → ℝ} (hg : Measurable[F n] g) :
    ∫ ω, g ω * ξ (n + 1) ω ∂P = 0 := by
  have hgm : Measurable g := hg.mono (F.le n) le_rfl
  have hξm : Measurable (ξ (n + 1)) := (h.adapted (n + 1)).mono (F.le _) le_rfl
  have := (indepFun_next h n hg).integral_mul_eq_mul_integral
    hgm.aestronglyMeasurable hξm.aestronglyMeasurable
  simp only [Pi.mul_apply] at this
  rw [this, h.mean, mul_zero]

lemma int_sq_mul_next (h : Noise P F ξ) (n : ℕ) {g : Ω → ℝ} (hg : Measurable[F n] g) :
    ∫ ω, (g ω * ξ (n + 1) ω) ^ 2 ∂P = ∫ ω, g ω ^ 2 ∂P := by
  have hgm : Measurable g := hg.mono (F.le n) le_rfl
  have hξm : Measurable (ξ (n + 1)) := (h.adapted (n + 1)).mono (F.le _) le_rfl
  have hind := (indepFun_next h n hg).comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2)
    (by fun_prop) (by fun_prop)
  have := hind.integral_mul_eq_mul_integral
    ((hgm.pow_const 2).aestronglyMeasurable) ((hξm.pow_const 2).aestronglyMeasurable)
  simp only [Pi.mul_apply, Function.comp] at this
  rw [h.second, mul_one] at this
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only; ring

/-- For every quadratic form, the conditional second-moment identity of one step of (24). -/
lemma step (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) (n : ℕ) (p q r : ℝ) :
    ∫ ω, (p * (pairs a b σ ξ φ₀ φ₁ (n + 1) ω).1 ^ 2
        + q * ((pairs a b σ ξ φ₀ φ₁ (n + 1) ω).1 * (pairs a b σ ξ φ₀ φ₁ (n + 1) ω).2)
        + r * (pairs a b σ ξ φ₀ φ₁ (n + 1) ω).2 ^ 2) ∂P
      = ∫ ω, (p * (a * (pairs a b σ ξ φ₀ φ₁ n ω).1 + b * (pairs a b σ ξ φ₀ φ₁ n ω).2) ^ 2
        + q * ((a * (pairs a b σ ξ φ₀ φ₁ n ω).1 + b * (pairs a b σ ξ φ₀ φ₁ n ω).2)
            * (pairs a b σ ξ φ₀ φ₁ n ω).1)
        + r * (pairs a b σ ξ φ₀ φ₁ n ω).1 ^ 2) ∂P
        + p * σ n ^ 2 * ∫ ω, (pairs a b σ ξ φ₀ φ₁ n ω).1 ^ 2 ∂P := by
  set x : Ω → ℝ := fun ω => (pairs a b σ ξ φ₀ φ₁ n ω).1 with hx
  set y : Ω → ℝ := fun ω => (pairs a b σ ξ φ₀ φ₁ n ω).2 with hy
  set z : Ω → ℝ := ξ (n + 1) with hz
  obtain ⟨mx, my⟩ := meas_pairs (a := a) (b := b) (σ := σ) h h₀ h₁ n
  obtain ⟨Lx, Ly⟩ := memLp_pairs (a := a) (b := b) (σ := σ) h h₀ h₁ n
  have Lxz : MemLp (fun ω => x ω * z ω) 2 P := memLp_mul_next h n mx Lx
  have Lm : MemLp (fun ω => a * x ω + b * y ω) 2 P := (Lx.const_mul a).add (Ly.const_mul b)
  have i1 : Integrable (fun ω => p * (a * x ω + b * y ω) ^ 2
      + q * ((a * x ω + b * y ω) * x ω) + r * x ω ^ 2) P :=
    ((Lm.integrable_sq.const_mul p).add ((Lm.integrable_mul Lx).const_mul q)).add
      (Lx.integrable_sq.const_mul r)
  -- the cross terms
  set g : Ω → ℝ := fun ω => 2 * p * σ n * ((a * x ω + b * y ω) * x ω) + q * σ n * (x ω) ^ 2
    with hg
  have mg : Measurable[F n] g := by
    have m1 : Measurable[F n] fun ω => (a * x ω + b * y ω) * x ω :=
      ((mx.const_mul a).add (my.const_mul b)).mul mx
    exact (m1.const_mul _).add ((mx.pow_const 2).const_mul _)
  have i2 : Integrable (fun ω => g ω * z ω) P := by
    have j1 : Integrable (fun ω => (a * x ω + b * y ω) * (x ω * z ω)) P := Lm.integrable_mul Lxz
    have j2 : Integrable (fun ω => x ω * (x ω * z ω)) P := Lx.integrable_mul Lxz
    refine ((j1.const_mul (2 * p * σ n)).add (j2.const_mul (q * σ n))).congr
      (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, hg]; ring
  have i3 : Integrable (fun ω => p * σ n ^ 2 * (x ω * z ω) ^ 2) P :=
    Lxz.integrable_sq.const_mul _
  have e : (fun ω => p * (pairs a b σ ξ φ₀ φ₁ (n + 1) ω).1 ^ 2
        + q * ((pairs a b σ ξ φ₀ φ₁ (n + 1) ω).1 * (pairs a b σ ξ φ₀ φ₁ (n + 1) ω).2)
        + r * (pairs a b σ ξ φ₀ φ₁ (n + 1) ω).2 ^ 2)
      = fun ω => ((p * (a * x ω + b * y ω) ^ 2 + q * ((a * x ω + b * y ω) * x ω) + r * x ω ^ 2)
        + g ω * z ω) + p * σ n ^ 2 * (x ω * z ω) ^ 2 := by
    ext ω
    simp only [pairs, hg, hx, hy, hz]
    ring
  have i12 : Integrable (fun ω => (p * (a * x ω + b * y ω) ^ 2
      + q * ((a * x ω + b * y ω) * x ω) + r * x ω ^ 2) + g ω * z ω) P := i1.add i2
  rw [e, integral_add i12 i3, integral_add i1 i2, int_mul_next h n mg, integral_const_mul,
    int_sq_mul_next h n mx, add_zero]

end moments

end ShaikhetDiff

end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace ShaikhetDiff

set_option linter.unusedSectionVars false

section
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {a b : ℝ} {σ : ℕ → ℝ} {φ₀ φ₁ : Ω → ℝ}

/-- The second moments `E x_n²`, `E x_n x_{n-1}`, `E x_{n-1}²`. -/
noncomputable def mu (P : Measure Ω) (a b : ℝ) (σ : ℕ → ℝ) (ξ : ℕ → Ω → ℝ) (φ₀ φ₁ : Ω → ℝ)
    (n : ℕ) : ℝ := ∫ ω, (pairs a b σ ξ φ₀ φ₁ n ω).1 ^ 2 ∂P

noncomputable def mv (P : Measure Ω) (a b : ℝ) (σ : ℕ → ℝ) (ξ : ℕ → Ω → ℝ) (φ₀ φ₁ : Ω → ℝ)
    (n : ℕ) : ℝ := ∫ ω, (pairs a b σ ξ φ₀ φ₁ n ω).1 * (pairs a b σ ξ φ₀ φ₁ n ω).2 ∂P

noncomputable def mw (P : Measure Ω) (a b : ℝ) (σ : ℕ → ℝ) (ξ : ℕ → Ω → ℝ) (φ₀ φ₁ : Ω → ℝ)
    (n : ℕ) : ℝ := ∫ ω, (pairs a b σ ξ φ₀ φ₁ n ω).2 ^ 2 ∂P

lemma int_quad (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) (n : ℕ) (p q r : ℝ) :
    ∫ ω, (p * (pairs a b σ ξ φ₀ φ₁ n ω).1 ^ 2
        + q * ((pairs a b σ ξ φ₀ φ₁ n ω).1 * (pairs a b σ ξ φ₀ φ₁ n ω).2)
        + r * (pairs a b σ ξ φ₀ φ₁ n ω).2 ^ 2) ∂P
      = p * mu P a b σ ξ φ₀ φ₁ n + q * mv P a b σ ξ φ₀ φ₁ n + r * mw P a b σ ξ φ₀ φ₁ n := by
  obtain ⟨Lx, Ly⟩ := memLp_pairs (a := a) (b := b) (σ := σ) h h₀ h₁ n
  have i1 : Integrable (fun ω => p * (pairs a b σ ξ φ₀ φ₁ n ω).1 ^ 2) P :=
    Lx.integrable_sq.const_mul p
  have i2 : Integrable (fun ω => q * ((pairs a b σ ξ φ₀ φ₁ n ω).1
      * (pairs a b σ ξ φ₀ φ₁ n ω).2)) P := (Lx.integrable_mul Ly).const_mul q
  have i3 : Integrable (fun ω => r * (pairs a b σ ξ φ₀ φ₁ n ω).2 ^ 2) P :=
    Ly.integrable_sq.const_mul r
  have i12 : Integrable (fun ω => p * (pairs a b σ ξ φ₀ φ₁ n ω).1 ^ 2
      + q * ((pairs a b σ ξ φ₀ φ₁ n ω).1 * (pairs a b σ ξ φ₀ φ₁ n ω).2)) P := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul]
  rfl

/-- One step of (24) at the level of second moments. -/
lemma step_moments (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) (n : ℕ) :
    mu P a b σ ξ φ₀ φ₁ (n + 1) = (a ^ 2 + σ n ^ 2) * mu P a b σ ξ φ₀ φ₁ n
      + 2 * a * b * mv P a b σ ξ φ₀ φ₁ n + b ^ 2 * mw P a b σ ξ φ₀ φ₁ n ∧
    mv P a b σ ξ φ₀ φ₁ (n + 1) = a * mu P a b σ ξ φ₀ φ₁ n + b * mv P a b σ ξ φ₀ φ₁ n ∧
    mw P a b σ ξ φ₀ φ₁ (n + 1) = mu P a b σ ξ φ₀ φ₁ n := by
  have key : ∀ p q r : ℝ, p * mu P a b σ ξ φ₀ φ₁ (n + 1) + q * mv P a b σ ξ φ₀ φ₁ (n + 1)
      + r * mw P a b σ ξ φ₀ φ₁ (n + 1)
      = (p * a ^ 2 + q * a + r) * mu P a b σ ξ φ₀ φ₁ n
        + (p * (2 * a * b) + q * b) * mv P a b σ ξ φ₀ φ₁ n
        + (p * b ^ 2) * mw P a b σ ξ φ₀ φ₁ n + p * σ n ^ 2 * mu P a b σ ξ φ₀ φ₁ n := by
    intro p q r
    rw [← int_quad h h₀ h₁, step h h₀ h₁, ← int_quad h h₀ h₁ n]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only; ring
  refine ⟨?_, ?_, ?_⟩
  · have := key 1 0 0; linarith
  · have := key 0 1 0; linarith
  · have := key 0 0 1; linarith

lemma mu_nonneg (n : ℕ) : 0 ≤ mu P a b σ ξ φ₀ φ₁ n := integral_nonneg fun _ => sq_nonneg _

lemma mw_nonneg (n : ℕ) : 0 ≤ mw P a b σ ξ φ₀ φ₁ n := integral_nonneg fun _ => sq_nonneg _

lemma abs_mv_le (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) (n : ℕ) :
    |mv P a b σ ξ φ₀ φ₁ n| ≤ (mu P a b σ ξ φ₀ φ₁ n + mw P a b σ ξ φ₀ φ₁ n) / 2 := by
  have e1 := int_quad (a := a) (b := b) (σ := σ) h h₀ h₁ n 1 (-2) 1
  have e2 := int_quad (a := a) (b := b) (σ := σ) h h₀ h₁ n 1 2 1
  have n1 : 0 ≤ ∫ ω, (1 * (pairs a b σ ξ φ₀ φ₁ n ω).1 ^ 2
        + (-2) * ((pairs a b σ ξ φ₀ φ₁ n ω).1 * (pairs a b σ ξ φ₀ φ₁ n ω).2)
        + 1 * (pairs a b σ ξ φ₀ φ₁ n ω).2 ^ 2) ∂P := integral_nonneg fun ω => by
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg ((pairs a b σ ξ φ₀ φ₁ n ω).1 - (pairs a b σ ξ φ₀ φ₁ n ω).2)]
  have n2 : 0 ≤ ∫ ω, (1 * (pairs a b σ ξ φ₀ φ₁ n ω).1 ^ 2
        + 2 * ((pairs a b σ ξ φ₀ φ₁ n ω).1 * (pairs a b σ ξ φ₀ φ₁ n ω).2)
        + 1 * (pairs a b σ ξ φ₀ φ₁ n ω).2 ^ 2) ∂P := integral_nonneg fun ω => by
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg ((pairs a b σ ξ φ₀ φ₁ n ω).1 + (pairs a b σ ξ φ₀ φ₁ n ω).2)]
  rw [e1] at n1
  rw [e2] at n2
  rw [abs_le]; constructor <;> linarith

/-- The Lyapunov functional `V_n = E(x_n² + 2β x_n x_{n-1} + γ x_{n-1}²)`. -/
noncomputable def V (P : Measure Ω) (a b : ℝ) (σ : ℕ → ℝ) (ξ : ℕ → Ω → ℝ) (φ₀ φ₁ : Ω → ℝ)
    (β γ : ℝ) (n : ℕ) : ℝ :=
  mu P a b σ ξ φ₀ φ₁ n + 2 * β * mv P a b σ ξ φ₀ φ₁ n + γ * mw P a b σ ξ φ₀ φ₁ n

lemma V_int (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) (β γ : ℝ) (n : ℕ) :
    ∫ ω, (1 * (pairs a b σ ξ φ₀ φ₁ n ω).1 ^ 2
        + (2 * β) * ((pairs a b σ ξ φ₀ φ₁ n ω).1 * (pairs a b σ ξ φ₀ φ₁ n ω).2)
        + γ * (pairs a b σ ξ φ₀ φ₁ n ω).2 ^ 2) ∂P = V P a b σ ξ φ₀ φ₁ β γ n := by
  rw [int_quad h h₀ h₁, V]; ring

lemma integrable_quad (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) (n : ℕ)
    (p q r : ℝ) : Integrable (fun ω => p * (pairs a b σ ξ φ₀ φ₁ n ω).1 ^ 2
        + q * ((pairs a b σ ξ φ₀ φ₁ n ω).1 * (pairs a b σ ξ φ₀ φ₁ n ω).2)
        + r * (pairs a b σ ξ φ₀ φ₁ n ω).2 ^ 2) P := by
  obtain ⟨Lx, Ly⟩ := memLp_pairs (a := a) (b := b) (σ := σ) h h₀ h₁ n
  exact ((Lx.integrable_sq.const_mul p).add ((Lx.integrable_mul Ly).const_mul q)).add
    (Ly.integrable_sq.const_mul r)

/-- Pointwise comparison of quadratic forms gives comparison of their expectations. -/
lemma quad_mono (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) (n : ℕ)
    {p q r p' q' r' : ℝ}
    (hle : ∀ x y : ℝ, p * x ^ 2 + q * (x * y) + r * y ^ 2
      ≤ p' * x ^ 2 + q' * (x * y) + r' * y ^ 2) :
    p * mu P a b σ ξ φ₀ φ₁ n + q * mv P a b σ ξ φ₀ φ₁ n + r * mw P a b σ ξ φ₀ φ₁ n
      ≤ p' * mu P a b σ ξ φ₀ φ₁ n + q' * mv P a b σ ξ φ₀ φ₁ n + r' * mw P a b σ ξ φ₀ φ₁ n := by
  rw [← int_quad h h₀ h₁, ← int_quad h h₀ h₁]
  exact integral_mono (integrable_quad h h₀ h₁ n p q r) (integrable_quad h h₀ h₁ n p' q' r')
    fun ω => hle _ _

lemma sol_sq (n : ℕ) : ∫ ω, sol a b σ ξ φ₀ φ₁ n ω ^ 2 ∂P = mu P a b σ ξ φ₀ φ₁ n := rfl

lemma V_zero_le (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) (β γ : ℝ) :
    V P a b σ ξ φ₀ φ₁ β γ 0 ≤ (1 + |β|) * ∫ ω, φ₀ ω ^ 2 ∂P + (|γ| + |β|) * ∫ ω, φ₁ ω ^ 2 ∂P := by
  have e := quad_mono (a := a) (b := b) (σ := σ) h h₀ h₁ 0 (p := 1) (q := 2 * β) (r := γ)
    (p' := 1 + |β|) (q' := 0) (r' := |γ| + |β|) (fun x y => by
      have h1 : 2 * β * (x * y) ≤ |β| * (x ^ 2 + y ^ 2) := by
        have : 2 * β * (x * y) ≤ |β| * |2 * (x * y)| := by
          rw [← abs_mul]; exact le_trans (le_abs_self _) (le_of_eq (by ring_nf))
        have h2 : |2 * (x * y)| ≤ x ^ 2 + y ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
        exact this.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      have h3 : γ * y ^ 2 ≤ |γ| * y ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      nlinarith)
  simp only [V]
  have e0 : mu P a b σ ξ φ₀ φ₁ 0 = ∫ ω, φ₀ ω ^ 2 ∂P := rfl
  have e1 : mw P a b σ ξ φ₀ φ₁ 0 = ∫ ω, φ₁ ω ^ 2 ∂P := rfl
  rw [e0, e1] at e ⊢
  linarith

/-- **A stability condition of the type of (20), (19) for equation (24).** If the quadratic form
`x² + 2βxy + γy²` is positive definite and contracts by the factor `q` along the noise-free
equation, then `limsup μ(n) < (1-q)(γ-β²)/γ` implies asymptotic mean square stability. -/
theorem stable_of_avg {β γ q : ℝ} (hq : 0 ≤ q) (hD : β ^ 2 < γ)
    (hL : ∀ x y : ℝ, (a * x + b * y) ^ 2 + 2 * β * ((a * x + b * y) * x) + γ * x ^ 2
      ≤ q * (x ^ 2 + 2 * β * (x * y) + γ * y ^ 2))
    (hlim : limsup (fun n => ((avg σ n : ℝ) : EReal)) atTop
      < (((1 - q) * (γ - β ^ 2) / γ : ℝ) : EReal))
    (h : Noise P F ξ) : AMSStable P F ξ a b σ := by
  have hγ : 0 < γ := lt_of_le_of_lt (sq_nonneg β) hD
  set k := γ / (γ - β ^ 2) with hk
  have hd : 0 < γ - β ^ 2 := sub_pos.2 hD
  have hk0 : 0 < k := div_pos hγ hd
  obtain ⟨c', hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlim
  have hc2 : c' < (1 - q) * (γ - β ^ 2) / γ := by exact_mod_cast hc2
  have hev : ∀ᶠ n in atTop, avg σ n < c' := by
    filter_upwards [eventually_lt_of_limsup_lt hc1] with n hn
    exact_mod_cast hn
  set η := 1 - q - k * c' with hη
  have hη0 : 0 < η := by
    have : k * c' < k * ((1 - q) * (γ - β ^ 2) / γ) := mul_lt_mul_of_pos_left hc2 hk0
    have e : k * ((1 - q) * (γ - β ^ 2) / γ) = 1 - q := by rw [hk]; field_simp
    rw [hη]; linarith
  -- bound of `x²` by the form
  have hx2 : ∀ φ₀ φ₁, Init P F φ₀ → Init P F φ₁ → ∀ n,
      mu P a b σ ξ φ₀ φ₁ n ≤ k * V P a b σ ξ φ₀ φ₁ β γ n := by
    intro φ₀ φ₁ h₀ h₁ n
    have := quad_mono (a := a) (b := b) (σ := σ) h h₀ h₁ n (p := 1) (q := 0) (r := 0)
      (p' := k) (q' := k * (2 * β)) (r' := k * γ) (fun x y => by
        have : 0 ≤ k * (γ * (y + β / γ * x) ^ 2) := by positivity
        have e : k * (1 - β ^ 2 / γ) = 1 := by rw [hk]; field_simp
        have e2 : k * (γ * (y + β / γ * x) ^ 2)
            = k * x ^ 2 + k * (2 * β) * (x * y) + k * γ * y ^ 2 - k * (1 - β ^ 2 / γ) * x ^ 2 := by
          field_simp; ring
        rw [e] at e2
        linarith)
    simp only [V]; linarith
  have hV0 : ∀ φ₀ φ₁, Init P F φ₀ → Init P F φ₁ → ∀ n, 0 ≤ V P a b σ ξ φ₀ φ₁ β γ n := by
    intro φ₀ φ₁ h₀ h₁ n
    have h1 := hx2 φ₀ φ₁ h₀ h₁ n
    have h2 := mu_nonneg (P := P) (a := a) (b := b) (σ := σ) (ξ := ξ) (φ₀ := φ₀) (φ₁ := φ₁) n
    by_contra hcon
    rw [not_le] at hcon
    have := mul_neg_of_pos_of_neg hk0 hcon
    linarith
  -- one step
  have hstep : ∀ φ₀ φ₁, Init P F φ₀ → Init P F φ₁ → ∀ n,
      V P a b σ ξ φ₀ φ₁ β γ (n + 1) ≤ (q + k * σ n ^ 2) * V P a b σ ξ φ₀ φ₁ β γ n := by
    intro φ₀ φ₁ h₀ h₁ n
    obtain ⟨e1, e2, e3⟩ := step_moments (a := a) (b := b) (σ := σ) h h₀ h₁ n
    have hm := quad_mono (a := a) (b := b) (σ := σ) h h₀ h₁ n
      (p := a ^ 2 + 2 * β * a + γ) (q := 2 * a * b + 2 * β * b) (r := b ^ 2)
      (p' := q) (q' := q * (2 * β)) (r' := q * γ) (fun x y => by
        have := hL x y
        nlinarith)
    have hx := mul_le_mul_of_nonneg_left (hx2 φ₀ φ₁ h₀ h₁ n) (sq_nonneg (σ n))
    have e : V P a b σ ξ φ₀ φ₁ β γ (n + 1)
        = ((a ^ 2 + 2 * β * a + γ) * mu P a b σ ξ φ₀ φ₁ n
          + (2 * a * b + 2 * β * b) * mv P a b σ ξ φ₀ φ₁ n + b ^ 2 * mw P a b σ ξ φ₀ φ₁ n)
          + σ n ^ 2 * mu P a b σ ξ φ₀ φ₁ n := by
      simp only [V]; rw [e1, e2, e3]; ring
    rw [e]
    have e' : (q + k * σ n ^ 2) * V P a b σ ξ φ₀ φ₁ β γ n
        = (q * mu P a b σ ξ φ₀ φ₁ n + q * (2 * β) * mv P a b σ ξ φ₀ φ₁ n
          + q * γ * mw P a b σ ξ φ₀ φ₁ n) + σ n ^ 2 * (k * V P a b σ ξ φ₀ φ₁ β γ n) := by
      simp only [V]; ring
    rw [e']
    linarith
  have hexp : ∀ φ₀ φ₁, Init P F φ₀ → Init P F φ₁ → ∀ n, V P a b σ ξ φ₀ φ₁ β γ n
      ≤ V P a b σ ξ φ₀ φ₁ β γ 0 * Real.exp (∑ i ∈ range n, (q - 1 + k * σ i ^ 2)) := by
    intro φ₀ φ₁ h₀ h₁ n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Real.exp_add]
      have hb : q + k * σ n ^ 2 ≤ Real.exp (q - 1 + k * σ n ^ 2) := by
        have := Real.add_one_le_exp (q - 1 + k * σ n ^ 2)
        linarith
      have hn : 0 ≤ q + k * σ n ^ 2 := by positivity
      calc V P a b σ ξ φ₀ φ₁ β γ (n + 1) ≤ (q + k * σ n ^ 2) * V P a b σ ξ φ₀ φ₁ β γ n :=
            hstep φ₀ φ₁ h₀ h₁ n
        _ ≤ (q + k * σ n ^ 2) * (V P a b σ ξ φ₀ φ₁ β γ 0
            * Real.exp (∑ i ∈ range n, (q - 1 + k * σ i ^ 2))) := mul_le_mul_of_nonneg_left ih hn
        _ ≤ Real.exp (q - 1 + k * σ n ^ 2) * (V P a b σ ξ φ₀ φ₁ β γ 0
            * Real.exp (∑ i ∈ range n, (q - 1 + k * σ i ^ 2))) :=
            mul_le_mul_of_nonneg_right hb
              (mul_nonneg (hV0 φ₀ φ₁ h₀ h₁ 0) (Real.exp_pos _).le)
        _ = _ := by ring
  have hsum : ∀ n : ℕ, 0 < n → ∑ i ∈ range n, (q - 1 + k * σ i ^ 2)
      = (n : ℝ) * (q - 1 + k * avg σ n) := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, avg, nsmul_eq_mul]
    field_simp
  have hdecay : ∀ᶠ n : ℕ in atTop, Real.exp (∑ i ∈ range n, (q - 1 + k * σ i ^ 2))
      ≤ Real.exp (-η * n) := by
    filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
    rw [hsum n hn0]
    apply Real.exp_le_exp.2
    have h1 : k * avg σ n ≤ k * c' := mul_le_mul_of_nonneg_left hn.le hk0.le
    have h2 : (n : ℝ) * (q - 1 + k * avg σ n) ≤ (n : ℝ) * (q - 1 + k * c') :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    have e : -η * (n : ℝ) = (n : ℝ) * (q - 1 + k * c') := by rw [hη]; ring
    rw [e]; exact h2
  have htend : Tendsto (fun n : ℕ => Real.exp (-η * n)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hη0)
    exact this
  have hE : Tendsto (fun n : ℕ => Real.exp (∑ i ∈ range n, (q - 1 + k * σ i ^ 2))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun n => (Real.exp_pos _).le) hdecay
  obtain ⟨M, hM⟩ := hE.bddAbove_range
  have hM' : ∀ n : ℕ, Real.exp (∑ i ∈ range n, (q - 1 + k * σ i ^ 2)) ≤ M := fun n =>
    hM ⟨n, rfl⟩
  have hM0 : 0 < M := lt_of_lt_of_le (Real.exp_pos _) (hM' 0)
  constructor
  · intro ε hε
    set A := 1 + |γ| + 2 * |β| with hA
    have hA0 : 0 < A := by positivity
    refine ⟨ε / (k * (A * M)), by positivity, fun φ₀ φ₁ h₀ h₁ hd0 hd1 n => ?_⟩
    set δ := ε / (k * (A * M)) with hδ
    rw [sol_sq]
    have hb0 := V_zero_le (a := a) (b := b) (σ := σ) h h₀ h₁ β γ
    have hlt : V P a b σ ξ φ₀ φ₁ β γ 0 < A * δ := by
      have t1 : (1 + |β|) * ∫ ω, φ₀ ω ^ 2 ∂P < (1 + |β|) * δ :=
        mul_lt_mul_of_pos_left hd0 (by positivity)
      have t2 : (|γ| + |β|) * ∫ ω, φ₁ ω ^ 2 ∂P ≤ (|γ| + |β|) * δ :=
        mul_le_mul_of_nonneg_left hd1.le (by positivity)
      calc V P a b σ ξ φ₀ φ₁ β γ 0 ≤ _ := hb0
        _ < (1 + |β|) * δ + (|γ| + |β|) * δ := add_lt_add_of_lt_of_le t1 t2
        _ = A * δ := by rw [hA]; ring
    calc mu P a b σ ξ φ₀ φ₁ n ≤ k * V P a b σ ξ φ₀ φ₁ β γ n := hx2 φ₀ φ₁ h₀ h₁ n
      _ ≤ k * (V P a b σ ξ φ₀ φ₁ β γ 0 * M) := by
          refine mul_le_mul_of_nonneg_left ((hexp φ₀ φ₁ h₀ h₁ n).trans ?_) hk0.le
          exact mul_le_mul_of_nonneg_left (hM' n) (hV0 φ₀ φ₁ h₀ h₁ 0)
      _ < k * (A * δ * M) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt hM0) hk0
      _ = ε := by rw [hδ]; field_simp
  · intro φ₀ φ₁ h₀ h₁
    have hup : Tendsto (fun n : ℕ => k * (V P a b σ ξ φ₀ φ₁ β γ 0
        * Real.exp (∑ i ∈ range n, (q - 1 + k * σ i ^ 2)))) atTop (𝓝 0) := by
      have := (hE.const_mul (V P a b σ ξ φ₀ φ₁ β γ 0)).const_mul k
      simpa using this
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hup
    · rw [sol_sq]; exact mu_nonneg n
    · rw [sol_sq]
      exact (hx2 φ₀ φ₁ h₀ h₁ n).trans (mul_le_mul_of_nonneg_left (hexp φ₀ φ₁ h₀ h₁ n) hk0.le)

end

end ShaikhetDiff

end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace ShaikhetDiff

set_option linter.unusedSectionVars false

section
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {a b : ℝ} {σ : ℕ → ℝ} {φ₀ φ₁ : Ω → ℝ}

/-- The sharp threshold for constant intensity, the last condition of (26):
`σ² < T(a,b) = (1+b)/(1-b) ((1-b)² - a²)`. -/
noncomputable def T (a b : ℝ) : ℝ := (1 + b) / (1 - b) * ((1 - b) ^ 2 - a ^ 2)

/-- An explicit sufficient threshold for the averaged power of a variable intensity. -/
noncomputable def c0 (a b : ℝ) : ℝ :=
  T a b * (b ^ 2 + T a b / 2 - (a * b / (1 - b)) ^ 2)
    / (2 * (b ^ 2 + T a b / 2) * (1 + (b ^ 2 + T a b / 2)))

lemma T_pos (hb : |b| < 1) (ha : |a| < 1 - b) : 0 < T a b := by
  have h1 := (abs_lt.1 hb).1
  have h2 := (abs_lt.1 hb).2
  have h3 := (abs_lt.1 ha).1
  have h4 := (abs_lt.1 ha).2
  unfold T
  refine mul_pos (div_pos (by linarith) (by linarith)) ?_
  nlinarith

lemma T_eq (hb : |b| < 1) :
    T a b = 1 - b ^ 2 - a ^ 2 - 2 * a ^ 2 * b / (1 - b) := by
  have h2 := (abs_lt.1 hb).2
  have : (1 - b) ≠ 0 := by linarith
  unfold T
  field_simp
  ring

lemma det_pos (hb : |b| < 1) (ha : |a| < 1 - b) :
    (a * b / (1 - b)) ^ 2 < b ^ 2 + T a b / 2 := by
  have hT := T_pos hb ha
  have h2 := (abs_lt.1 hb).2
  have h1b : 0 < 1 - b := by linarith
  have e : (a * b / (1 - b)) ^ 2 = b ^ 2 * (a ^ 2 / (1 - b) ^ 2) := by
    field_simp
  have h : a ^ 2 / (1 - b) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := abs_lt.1 ha
    nlinarith
  rw [e]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg b)
  linarith

/-- `c0(a,b) > 0` throughout the region `|b| < 1`, `|a| < 1 - b` of Theorem 4. -/
theorem c0_pos (hb : |b| < 1) (ha : |a| < 1 - b) : 0 < c0 a b := by
  have hT := T_pos hb ha
  have hd := det_pos hb ha
  have hγ : 0 < b ^ 2 + T a b / 2 := by positivity
  unfold c0
  exact div_pos (mul_pos hT (by linarith)) (by positivity)

/-- **Problem 5 (2).** Under the conditions of Theorem 4 (`|b| < 1`, `|a| < 1 - b`),
`limsup (1/n) Σ_{i<n} σ_i² < c0(a,b)` implies asymptotic mean square stability of (24). -/
theorem problem5_2 (hb : |b| < 1) (ha : |a| < 1 - b)
    (hlim : limsup (fun n => ((avg σ n : ℝ) : EReal)) atTop < ((c0 a b : ℝ) : EReal))
    (h : Noise P F ξ) : AMSStable P F ξ a b σ := by
  have hT := T_pos hb ha
  have hTe := T_eq (a := a) hb
  have h2 := (abs_lt.1 hb).2
  have h1b : (1 - b) ≠ 0 := by linarith
  set γ := b ^ 2 + T a b / 2 with hγ
  set β := a * b / (1 - b) with hβ
  have hγ0 : 0 < γ := by positivity
  have hD : β ^ 2 < γ := det_pos hb ha
  have hβe : β * (1 - b) = a * b := by rw [hβ]; field_simp
  have hTe' : T a b = 1 - b ^ 2 - a ^ 2 - 2 * a * β := by rw [hTe, hβ]; ring
  set q := 1 - T a b / (2 * (1 + γ)) with hq
  have hq0 : 0 ≤ q := by
    rw [hq, sub_nonneg, div_le_one (by positivity)]
    have : 0 ≤ b ^ 2 := sq_nonneg b
    rw [hγ]; linarith
  refine stable_of_avg (β := β) (γ := γ) (q := q) hq0 hD ?_ ?_ h
  · intro x y
    have e1 : (a * x + b * y) ^ 2 + 2 * β * ((a * x + b * y) * x) + γ * x ^ 2
        = (x ^ 2 + 2 * β * (x * y) + γ * y ^ 2) - T a b / 2 * (x ^ 2 + y ^ 2) := by
      have e2 : β * b = β - a * b := by linarith
      have e3 : b ^ 2 = γ - T a b / 2 := by rw [hγ]; ring
      have : (a * x + b * y) ^ 2 + 2 * β * ((a * x + b * y) * x) + γ * x ^ 2
          = (a ^ 2 + 2 * a * β + γ) * x ^ 2 + (2 * a * b + 2 * (β * b)) * (x * y)
            + b ^ 2 * y ^ 2 := by ring
      rw [this, e2]
      have e4 : a ^ 2 + 2 * a * β + γ = 1 - T a b / 2 := by rw [hγ]; linarith
      rw [e4]
      nth_rewrite 1 [e3]
      ring
    have e5 : (x ^ 2 + 2 * β * (x * y) + γ * y ^ 2) ≤ (1 + γ) * (x ^ 2 + y ^ 2) := by
      have h3 : 0 ≤ γ * x ^ 2 - 2 * β * (x * y) + y ^ 2 := by
        have : γ * x ^ 2 - 2 * β * (x * y) + y ^ 2
            = (γ - β ^ 2) * x ^ 2 + (y - β * x) ^ 2 := by ring
        rw [this]
        have := mul_nonneg (sub_nonneg.2 hD.le) (sq_nonneg x)
        positivity
      nlinarith
    have e6 : T a b / (2 * (1 + γ)) * (x ^ 2 + 2 * β * (x * y) + γ * y ^ 2)
        ≤ T a b / 2 * (x ^ 2 + y ^ 2) := by
      calc T a b / (2 * (1 + γ)) * (x ^ 2 + 2 * β * (x * y) + γ * y ^ 2)
          ≤ T a b / (2 * (1 + γ)) * ((1 + γ) * (x ^ 2 + y ^ 2)) :=
            mul_le_mul_of_nonneg_left e5 (by positivity)
        _ = T a b / 2 * (x ^ 2 + y ^ 2) := by field_simp
    rw [e1, hq]
    linarith
  · have e : (1 - q) * (γ - β ^ 2) / γ = c0 a b := by
      unfold c0
      rw [← hγ, ← hβ, hq]
      field_simp
      ring
    rw [e]; exact hlim

/-- **Problem 5 (1).** Under the conditions of Theorem 4, `σ_i² → 0` is already sufficient for
asymptotic mean square stability, whether or not `Σ σ_i²` converges. -/
theorem problem5_1 (hb : |b| < 1) (ha : |a| < 1 - b)
    (hσ : Tendsto (fun i => σ i ^ 2) atTop (𝓝 0)) (h : Noise P F ξ) :
    AMSStable P F ξ a b σ := by
  refine problem5_2 hb ha ?_ h
  have h1 : Tendsto (avg σ) atTop (𝓝 0) := by
    refine (Filter.Tendsto.cesaro hσ).congr fun n => ?_
    rw [avg, div_eq_inv_mul]
  have h2 : Tendsto (fun n => ((avg σ n : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp h1
  rw [h2.limsup_eq]
  exact_mod_cast c0_pos hb ha

/-- The regime asked about in Problem 5 (1) is nonempty: `σ_i² → 0` with `Σ σ_i² = ∞`. -/
theorem slow_fading_exists : ∃ σ : ℕ → ℝ,
    Tendsto (fun i => σ i ^ 2) atTop (𝓝 0) ∧ ¬ Summable fun i => σ i ^ 2 := by
  refine ⟨fun i => Real.sqrt (1 / ((i : ℝ) + 1)), ?_, ?_⟩
  · have e : (fun i : ℕ => Real.sqrt (1 / ((i : ℝ) + 1)) ^ 2) = fun i : ℕ => 1 / ((i : ℝ) + 1) := by
      ext i; exact Real.sq_sqrt (by positivity)
    rw [e]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  · have e : (fun i : ℕ => Real.sqrt (1 / ((i : ℝ) + 1)) ^ 2) = fun i : ℕ => 1 / ((i : ℝ) + 1) := by
      ext i; exact Real.sq_sqrt (by positivity)
    rw [e]
    intro hs
    have := (summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ)) 1).1 (by
      refine hs.congr fun i => ?_
      push_cast; ring)
    exact Real.not_summable_one_div_natCast this

/-- For constant intensity, `T(a,b)` is the exact threshold. -/
theorem const_iff (hb : |b| < 1) (ha : |a| < 1 - b) (s : ℝ) (h : Noise P F ξ) :
    AMSStable P F ξ a b (fun _ => s) ↔ s ^ 2 < T a b := by
  have hTe := T_eq (a := a) hb
  have h2 := (abs_lt.1 hb).2
  have h1b : 0 < 1 - b := by linarith
  set β := a * b / (1 - b) with hβ
  have hβe : β * (1 - b) = a * b := by rw [hβ]; field_simp
  have hTe' : T a b = 1 - b ^ 2 - a ^ 2 - 2 * a * β := by rw [hTe, hβ]; ring
  set d := 1 - a ^ 2 / (1 - b) ^ 2 with hd
  have hd0 : 0 < d := by
    rw [hd, sub_pos, div_lt_one (by positivity)]
    have := abs_lt.1 ha
    nlinarith
  have hstep : ∀ φ₀ φ₁, Init P F φ₀ → Init P F φ₁ → ∀ n,
      V P a b (fun _ => s) ξ φ₀ φ₁ β (b ^ 2) (n + 1) = V P a b (fun _ => s) ξ φ₀ φ₁ β (b ^ 2) n
        + (s ^ 2 - T a b) * mu P a b (fun _ => s) ξ φ₀ φ₁ n := by
    intro φ₀ φ₁ h₀ h₁ n
    obtain ⟨e1, e2, e3⟩ := step_moments (a := a) (b := b) (σ := fun _ => s) h h₀ h₁ n
    simp only [V]
    rw [e1, e2, e3, hTe']
    linear_combination (-2 * mv P a b (fun _ => s) ξ φ₀ φ₁ n) * hβe
  have hlow : ∀ φ₀ φ₁, Init P F φ₀ → Init P F φ₁ → ∀ n,
      d * mu P a b (fun _ => s) ξ φ₀ φ₁ n ≤ V P a b (fun _ => s) ξ φ₀ φ₁ β (b ^ 2) n := by
    intro φ₀ φ₁ h₀ h₁ n
    have := quad_mono (a := a) (b := b) (σ := fun _ => s) h h₀ h₁ n (p := d) (q := 0) (r := 0)
      (p' := 1) (q' := 2 * β) (r' := b ^ 2) (fun x y => by
        have e : 1 * x ^ 2 + 2 * β * (x * y) + b ^ 2 * y ^ 2
            = (b * y + a / (1 - b) * x) ^ 2 + d * x ^ 2 := by
          rw [hd, hβ]; field_simp; ring
        rw [e]
        nlinarith [sq_nonneg (b * y + a / (1 - b) * x)])
    simp only [V]; linarith
  constructor
  · intro hst
    by_contra hcon
    rw [not_lt] at hcon
    have hi : Init P F (fun _ : Ω => (1:ℝ)) := ⟨measurable_const, memLp_const 1⟩
    have hmono : ∀ n, V P a b (fun _ => s) ξ (fun _ => 1) (fun _ => 1) β (b ^ 2) 0
        ≤ V P a b (fun _ => s) ξ (fun _ => 1) (fun _ => 1) β (b ^ 2) n := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [hstep _ _ hi hi n]
        have := mul_nonneg (sub_nonneg.2 hcon)
          (mu_nonneg (P := P) (a := a) (b := b) (σ := fun _ => s) (ξ := ξ)
            (φ₀ := fun _ => (1:ℝ)) (φ₁ := fun _ => (1:ℝ)) n)
        linarith
    have hpos : 0 < V P a b (fun _ => s) ξ (fun _ => 1) (fun _ => 1) β (b ^ 2) 0 := by
      refine lt_of_lt_of_le ?_ (hlow _ _ hi hi 0)
      have : mu P a b (fun _ => s) ξ (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) 0 = 1 := by
        simp [mu, pairs]
      rw [this]; linarith
    have hu : Tendsto (fun n => mu P a b (fun _ => s) ξ (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) n)
        atTop (𝓝 0) := hst.2 _ _ hi hi
    have hu1 := hu.comp (tendsto_add_atTop_nat 1)
    have hVle : ∀ n, V P a b (fun _ => s) ξ (fun _ => 1) (fun _ => 1) β (b ^ 2) (n + 1)
        ≤ (1 + |β|) * mu P a b (fun _ => s) ξ (fun _ => 1) (fun _ => 1) (n + 1)
          + (b ^ 2 + |β|) * mu P a b (fun _ => s) ξ (fun _ => 1) (fun _ => 1) n := by
      intro n
      have h3 := abs_mv_le (a := a) (b := b) (σ := fun _ => s) h hi hi (n + 1)
      have h4 := (step_moments (a := a) (b := b) (σ := fun _ => s) h hi hi n).2.2
      rw [h4] at h3
      have h5 : β * mv P a b (fun _ => s) ξ (fun _ => 1) (fun _ => 1) (n + 1)
          ≤ |β| * ((mu P a b (fun _ => s) ξ (fun _ => 1) (fun _ => 1) (n + 1)
            + mu P a b (fun _ => s) ξ (fun _ => 1) (fun _ => 1) n) / 2) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      simp only [V]
      rw [h4]
      linarith
    have hlim : Tendsto (fun n => (1 + |β|) * mu P a b (fun _ => s) ξ (fun _ => 1) (fun _ => 1)
          (n + 1) + (b ^ 2 + |β|) * mu P a b (fun _ => s) ξ (fun _ => 1) (fun _ => 1) n)
        atTop (𝓝 0) := by
      have := (hu1.const_mul (1 + |β|)).add (hu.const_mul (b ^ 2 + |β|))
      simpa using this
    have := ge_of_tendsto hlim (Eventually.of_forall fun n => (hmono (n + 1)).trans (hVle n))
    linarith
  · intro hs
    set e := T a b - s ^ 2 with he
    have he0 : 0 < e := sub_pos.2 hs
    have hV0 : ∀ φ₀ φ₁, Init P F φ₀ → Init P F φ₁ → ∀ n,
        0 ≤ V P a b (fun _ => s) ξ φ₀ φ₁ β (b ^ 2) n := fun φ₀ φ₁ h₀ h₁ n =>
      (mul_nonneg hd0.le (mu_nonneg n)).trans (hlow φ₀ φ₁ h₀ h₁ n)
    have hdec : ∀ φ₀ φ₁, Init P F φ₀ → Init P F φ₁ → ∀ n,
        V P a b (fun _ => s) ξ φ₀ φ₁ β (b ^ 2) n ≤ V P a b (fun _ => s) ξ φ₀ φ₁ β (b ^ 2) 0 := by
      intro φ₀ φ₁ h₀ h₁ n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [hstep φ₀ φ₁ h₀ h₁ n]
        have := mul_nonneg he0.le (mu_nonneg (P := P) (a := a) (b := b) (σ := fun _ => s)
          (ξ := ξ) (φ₀ := φ₀) (φ₁ := φ₁) n)
        rw [he] at this
        linarith
    constructor
    · intro ε hε
      set A := 1 + |b ^ 2| + 2 * |β| with hA
      have hA0 : 0 < A := by positivity
      refine ⟨d * ε / A, by positivity, fun φ₀ φ₁ h₀ h₁ hd0' hd1 n => ?_⟩
      rw [sol_sq]
      have hb0 := V_zero_le (a := a) (b := b) (σ := fun _ => s) h h₀ h₁ β (b ^ 2)
      have hlt : V P a b (fun _ => s) ξ φ₀ φ₁ β (b ^ 2) 0 < A * (d * ε / A) := by
        have t1 : (1 + |β|) * ∫ ω, φ₀ ω ^ 2 ∂P < (1 + |β|) * (d * ε / A) :=
          mul_lt_mul_of_pos_left hd0' (by positivity)
        have t2 : (|b ^ 2| + |β|) * ∫ ω, φ₁ ω ^ 2 ∂P ≤ (|b ^ 2| + |β|) * (d * ε / A) :=
          mul_le_mul_of_nonneg_left hd1.le (by positivity)
        calc _ ≤ _ := hb0
          _ < (1 + |β|) * (d * ε / A) + (|b ^ 2| + |β|) * (d * ε / A) :=
            add_lt_add_of_lt_of_le t1 t2
          _ = A * (d * ε / A) := by rw [hA]; ring
      have e1 : A * (d * ε / A) = d * ε := by field_simp
      rw [e1] at hlt
      have h3 := (hlow φ₀ φ₁ h₀ h₁ n).trans ((hdec φ₀ φ₁ h₀ h₁ n))
      exact lt_of_mul_lt_mul_left (h3.trans_lt hlt) hd0.le
    · intro φ₀ φ₁ h₀ h₁
      have hsum : ∀ n, e * ∑ i ∈ range n, mu P a b (fun _ => s) ξ φ₀ φ₁ i
          = V P a b (fun _ => s) ξ φ₀ φ₁ β (b ^ 2) 0 - V P a b (fun _ => s) ξ φ₀ φ₁ β (b ^ 2) n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ, mul_add, ih, hstep φ₀ φ₁ h₀ h₁ n, he]; ring
      have hs' : Summable fun n => mu P a b (fun _ => s) ξ φ₀ φ₁ n := by
        refine summable_of_sum_range_le (c := V P a b (fun _ => s) ξ φ₀ φ₁ β (b ^ 2) 0 / e)
          (fun n => mu_nonneg n) fun n => ?_
        rw [le_div_iff₀ he0, mul_comm, hsum n]
        linarith [hV0 φ₀ φ₁ h₀ h₁ n]
      exact hs'.tendsto_atTop_zero

end

end ShaikhetDiff

end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace ShaikhetDiff

set_option linter.unusedSectionVars false

section
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {φ₀ φ₁ : Ω → ℝ}

/-! ### The sharp constant-intensity threshold is not a valid averaged threshold -/

/-- Intensity with period 20: `σ² = 4/5` for 6 steps, then `σ² = 0` for 14 steps. -/
noncomputable def sg (n : ℕ) : ℝ := if n % 20 < 6 then Real.sqrt (4 / 5) else 0

lemma sg_sq (n : ℕ) : sg n ^ 2 = if n % 20 < 6 then 4 / 5 else 0 := by
  unfold sg
  split_ifs
  · exact Real.sq_sqrt (by norm_num)
  · norm_num

lemma sum_sg (n : ℕ) :
    ∑ i ∈ range n, sg i ^ 2 = 4 / 5 * ((6 * (n / 20) + min (n % 20) 6 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sg_sq]
    split_ifs with h
    · have : 6 * ((n + 1) / 20) + min ((n + 1) % 20) 6 = (6 * (n / 20) + min (n % 20) 6) + 1 := by
        omega
      rw [this]; push_cast; ring
    · have : 6 * ((n + 1) / 20) + min ((n + 1) % 20) 6 = 6 * (n / 20) + min (n % 20) 6 := by
        omega
      rw [this]; ring

/-- The averaged power tends to `6/25`, strictly below `T(1/4,2/3) = 35/144`. -/
theorem avg_sg_lt : limsup (fun n => ((avg sg n : ℝ) : EReal)) atTop
    < ((T (1 / 4) (2 / 3) : ℝ) : EReal) := by
  have hT : T (1 / 4) (2 / 3) = 35 / 144 := by unfold T; norm_num
  have hev : ∀ᶠ n in atTop, ((avg sg n : ℝ) : EReal) ≤ ((97 / 400 : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 2000] with n hn
    have hn' : (2000 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 20 * (6 * (n / 20) + min (n % 20) 6) ≤ 6 * n + 120 := by omega
    have h2 : (20 : ℝ) * ((6 * (n / 20) + min (n % 20) 6 : ℕ) : ℝ) ≤ 6 * n + 120 := by
      exact_mod_cast h1
    have : avg sg n ≤ 97 / 400 := by
      rw [avg, sum_sg, div_le_iff₀ (by linarith)]
      linarith
    exact_mod_cast this
  refine (limsup_le_of_le (by isBoundedDefault) hev).trans_lt ?_
  rw [hT]
  have : (97 / 400 : ℝ) < 35 / 144 := by norm_num
  exact_mod_cast this

/-- Lower bounds for the second moments at time `n`, up to a factor `c`. -/
def Lo (P : Measure Ω) (ξ : ℕ → Ω → ℝ) (φ₀ φ₁ : Ω → ℝ) (n : ℕ) (c U V W : ℝ) : Prop :=
  c * U ≤ mu P (1 / 4) (2 / 3) sg ξ φ₀ φ₁ n ∧ c * V ≤ mv P (1 / 4) (2 / 3) sg ξ φ₀ φ₁ n ∧
    c * W ≤ mw P (1 / 4) (2 / 3) sg ξ φ₀ φ₁ n

lemma lo_step (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) {n : ℕ} {s c : ℝ}
    (hc : 0 ≤ c) (hs0 : 0 ≤ s) (hs : sg n ^ 2 = s) {U V W U' V' W' : ℝ}
    (hL : Lo P ξ φ₀ φ₁ n c U V W) (hU : U' ≤ (1 / 16 + s) * U + 1 / 3 * V + 4 / 9 * W)
    (hV : V' ≤ 1 / 4 * U + 2 / 3 * V) (hW : W' ≤ U) : Lo P ξ φ₀ φ₁ (n + 1) c U' V' W' := by
  obtain ⟨e1, e2, e3⟩ := step_moments (a := 1 / 4) (b := 2 / 3) (σ := sg) h h₀ h₁ n
  obtain ⟨l1, l2, l3⟩ := hL
  rw [hs] at e1
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    have k1 := mul_le_mul_of_nonneg_left hU hc
    have k2 := mul_le_mul_of_nonneg_left l1 (show (0:ℝ) ≤ 1 / 16 + s by positivity)
    have k3 := mul_le_mul_of_nonneg_left l2 (show (0:ℝ) ≤ 1 / 3 by norm_num)
    have k4 := mul_le_mul_of_nonneg_left l3 (show (0:ℝ) ≤ 4 / 9 by norm_num)
    nlinarith
  · rw [e2]
    have k1 := mul_le_mul_of_nonneg_left hV hc
    linarith
  · rw [e3]
    exact (mul_le_mul_of_nonneg_left hW hc).trans l1

lemma sg_on {n : ℕ} (h : n % 20 < 6) : sg n ^ 2 = 4 / 5 := by rw [sg_sq, ite_eq_left h]

lemma sg_off {n : ℕ} (h : ¬ n % 20 < 6) : sg n ^ 2 = 0 := by rw [sg_sq, ite_eq_right h]

/-- Over one period the lower bounds gain the factor `106/100`. -/
lemma lo_period (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) {k : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hL : Lo P ξ φ₀ φ₁ (20 * k) c 1 1 1) :
    Lo P ξ φ₀ φ₁ (20 * (k + 1)) (c * (106 / 100)) 1 1 1 := by
  have p : (0:ℝ) ≤ 4 / 5 := by norm_num
  have z : (0:ℝ) ≤ 0 := le_rfl
  have s1 := lo_step (U' := 41/25) (V' := 229/250) (W' := 1) h h₀ h₁ hc p (sg_on (by omega)) hL
    (by norm_num) (by norm_num) (by norm_num)
  have s2 := lo_step (U' := 541/250) (V' := 51/50) (W' := 41/25) h h₀ h₁ hc p (sg_on (by omega)) s1
    (by norm_num) (by norm_num) (by norm_num)
  have s3 := lo_step (U' := 587/200) (V' := 1221/1000) (W' := 541/250) h h₀ h₁ hc p
    (sg_on (by omega)) s2 (by norm_num) (by norm_num) (by norm_num)
  have s4 := lo_step (U' := 39/10) (V' := 1547/1000) (W' := 587/200) h h₀ h₁ hc p
    (sg_on (by omega)) s3 (by norm_num) (by norm_num) (by norm_num)
  have s5 := lo_step (U' := 5183/1000) (V' := 1003/500) (W' := 39/10) h h₀ h₁ hc p
    (sg_on (by omega)) s4 (by norm_num) (by norm_num) (by norm_num)
  have s6 := lo_step (U' := 859/125) (V' := 2633/1000) (W' := 5183/1000) h h₀ h₁ hc p
    (sg_on (by omega)) s5 (by norm_num) (by norm_num) (by norm_num)
  have s7 := lo_step (U' := 361/100) (V' := 3473/1000) (W' := 859/125) h h₀ h₁ hc z
    (sg_off (by omega)) s6 (by norm_num) (by norm_num) (by norm_num)
  have s8 := lo_step (U' := 4437/1000) (V' := 3217/1000) (W' := 361/100) h h₀ h₁ hc z
    (sg_off (by omega)) s7 (by norm_num) (by norm_num) (by norm_num)
  have s9 := lo_step (U' := 1477/500) (V' := 3253/1000) (W' := 4437/1000) h h₀ h₁ hc z
    (sg_off (by omega)) s8 (by norm_num) (by norm_num) (by norm_num)
  have s10 := lo_step (U' := 81/25) (V' := 2907/1000) (W' := 1477/500) h h₀ h₁ hc z
    (sg_off (by omega)) s9 (by norm_num) (by norm_num) (by norm_num)
  have s11 := lo_step (U' := 621/250) (V' := 687/250) (W' := 81/25) h h₀ h₁ hc z
    (sg_off (by omega)) s10 (by norm_num) (by norm_num) (by norm_num)
  have s12 := lo_step (U' := 2511/1000) (V' := 2453/1000) (W' := 621/250) h h₀ h₁ hc z
    (sg_off (by omega)) s11 (by norm_num) (by norm_num) (by norm_num)
  have s13 := lo_step (U' := 1039/500) (V' := 2263/1000) (W' := 2511/1000) h h₀ h₁ hc z
    (sg_off (by omega)) s12 (by norm_num) (by norm_num) (by norm_num)
  have s14 := lo_step (U' := 2) (V' := 507/250) (W' := 1039/500) h h₀ h₁ hc z
    (sg_off (by omega)) s13 (by norm_num) (by norm_num) (by norm_num)
  have s15 := lo_step (U' := 431/250) (V' := 463/250) (W' := 2) h h₀ h₁ hc z
    (sg_off (by omega)) s14 (by norm_num) (by norm_num) (by norm_num)
  have s16 := lo_step (U' := 1613/1000) (V' := 333/200) (W' := 431/250) h h₀ h₁ hc z
    (sg_off (by omega)) s15 (by norm_num) (by norm_num) (by norm_num)
  have s17 := lo_step (U' := 711/500) (V' := 1513/1000) (W' := 1613/1000) h h₀ h₁ hc z
    (sg_off (by omega)) s16 (by norm_num) (by norm_num) (by norm_num)
  have s18 := lo_step (U' := 131/100) (V' := 341/250) (W' := 711/500) h h₀ h₁ hc z
    (sg_off (by omega)) s17 (by norm_num) (by norm_num) (by norm_num)
  have s19 := lo_step (U' := 146/125) (V' := 309/250) (W' := 131/100) h h₀ h₁ hc z
    (sg_off (by omega)) s18 (by norm_num) (by norm_num) (by norm_num)
  have s20 := lo_step (U' := 106/100) (V' := 106/100) (W' := 106/100) h h₀ h₁ hc z
    (sg_off (by omega)) s19 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨l1, l2, l3⟩ := s20
  have hk : 20 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
      = 20 * (k + 1) := by ring
  rw [hk] at l1 l2 l3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The sharp constant threshold fails for averages.** For `a = 1/4`, `b = 2/3`, whatever the
noise, the zero solution of (24) with the 20-periodic intensity `sg` is not mean square stable,
although its averaged power is eventually below the exact constant-intensity threshold
`T(1/4,2/3)` (`avg_sg_lt`, `const_iff`). -/
theorem not_stable (h : Noise P F ξ) : ¬ MSStable P F ξ (1 / 4) (2 / 3) sg := by
  intro hst
  obtain ⟨δ, hδ, H⟩ := hst 1 one_pos
  set e := Real.sqrt (δ / 2) with he
  have he2 : e ^ 2 = δ / 2 := Real.sq_sqrt (by positivity)
  have hi : Init P F (fun _ : Ω => e) := ⟨measurable_const, memLp_const e⟩
  have hint : ∫ _ω : Ω, e ^ 2 ∂P < δ := by
    rw [integral_const, probReal_univ, one_smul, he2]; linarith
  have hb := H _ _ hi hi hint hint
  have hlo : ∀ k : ℕ, Lo P ξ (fun _ => e) (fun _ => e) (20 * k) (e ^ 2 * (106 / 100) ^ k) 1 1 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [mu, mv, mw, pairs, sq]
    | succ k ih =>
      have := lo_period h hi hi (by positivity) ih
      rwa [mul_assoc, ← pow_succ] at this
  have htop : Tendsto (fun k : ℕ => e ^ 2 * (106 / 100 : ℝ) ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by rw [he2]; positivity)
  obtain ⟨k, hk⟩ := (htop.eventually_ge_atTop 1).exists
  have h1 := (hlo k).1
  have h2 := hb (20 * k)
  rw [sol_sq] at h2
  linarith

/-! ### Problem 5 (3): stabilization by noise -/

/-- Stability in probability of the zero solution: the supremum over all times is inside the
probability, and initial data are bounded by a deterministic `δ`. -/
def StableInProb (P : Measure Ω) (F : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) (a b : ℝ) (σ : ℕ → ℝ) :
    Prop :=
  ∀ ε₁ > 0, ∀ ε₂ > 0, ∃ δ > 0, ∀ φ₀ φ₁, Init P F φ₀ → Init P F φ₁ →
    (∀ᵐ ω ∂P, |φ₀ ω| < δ) → (∀ᵐ ω ∂P, |φ₁ ω| < δ) →
    P.real {ω | ∃ n, ε₁ < |sol a b σ ξ φ₀ φ₁ n ω|} < ε₂

lemma measurable_sol (h : Noise P F ξ) (h₀ : Init P F φ₀) (h₁ : Init P F φ₁) {a b : ℝ}
    {σ : ℕ → ℝ} (n : ℕ) : Measurable (sol a b σ ξ φ₀ φ₁ n) :=
  ((meas_pairs (a := a) (b := b) (σ := σ) h h₀ h₁ n).1).mono (F.le n) le_rfl

lemma rpow_add_le {x y p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    |x + y| ^ p ≤ |x| ^ p + |y| ^ p :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le x y) hp.le).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp.le hp1)

lemma integrable_rpow {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    Integrable (fun ω => |f ω| ^ p) P := by
  have h1 : Integrable (fun ω => 1 + |f ω|) P :=
    (integrable_const 1).add (hf.integrable one_le_two).abs
  refine h1.mono' ?_ (Eventually.of_forall fun ω => ?_)
  · have hm : Measurable fun x : ℝ => |x| ^ p := by fun_prop
    exact (hm.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    rcases le_total (|f ω|) 1 with h | h
    · have := Real.rpow_le_one (abs_nonneg (f ω)) h hp.le
      linarith [abs_nonneg (f ω)]
    · have := Real.rpow_le_rpow_of_exponent_le h hp1
      rw [Real.rpow_one] at this
      linarith

/-- **A condition of the type "stabilization by noise" for (24).** If for some `p ∈ (0,1]`
`E|a + σξ|^p + |b|^p < 1`, then the zero solution of (24) with constant intensity `σ` is stable in
probability. -/
theorem stabilization {a b s p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (h : Noise P F ξ)
    (hc : ∫ ω, |a + s * ξ 0 ω| ^ p ∂P + |b| ^ p < 1) :
    StableInProb P F ξ a b (fun _ => s) := by
  set r := ∫ ω, |a + s * ξ 0 ω| ^ p ∂P with hr
  set t := |b| ^ p with ht
  have hr0 : 0 ≤ r := integral_nonneg fun ω => by positivity
  have ht0 : 0 ≤ t := by positivity
  have hη : 0 < 1 - r - t := by linarith
  intro ε₁ hε₁ ε₂ hε₂
  -- choose `δ` with `δ^p (1+t) / ((1-r-t) ε₁^p) < ε₂`
  set A := ε₂ / 2 * ((1 - r - t) * ε₁ ^ p) / (1 + t) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A ^ (1 / p), by positivity, fun φ₀ φ₁ h₀ h₁ hd0 hd1 => ?_⟩
  have hδp : (A ^ (1 / p)) ^ p = A := by
    rw [← Real.rpow_mul hA0.le, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  set m : ℕ → ℝ := fun n => ∫ ω, |sol a b (fun _ => s) ξ φ₀ φ₁ n ω| ^ p ∂P with hm
  set mP : ℝ := ∫ ω, |φ₁ ω| ^ p ∂P with hmP
  have Lx := fun n => (memLp_pairs (a := a) (b := b) (σ := fun _ => s) h h₀ h₁ n).1
  have hm0 : ∀ n, 0 ≤ m n := fun n => integral_nonneg fun ω => by positivity
  have hb0 : m 0 ≤ A := by
    have : ∫ ω, |sol a b (fun _ => s) ξ φ₀ φ₁ 0 ω| ^ p ∂P ≤ ∫ _ω : Ω, A ∂P := by
      refine integral_mono_ae (integrable_rpow hp hp1 (Lx 0)) (integrable_const _) ?_
      filter_upwards [hd0] with ω hω
      rw [← hδp]
      exact Real.rpow_le_rpow (abs_nonneg _) hω.le hp.le
    simpa using this
  have hbP : mP ≤ A := by
    have : ∫ ω, |φ₁ ω| ^ p ∂P ≤ ∫ _ω : Ω, A ∂P := by
      refine integral_mono_ae (integrable_rpow hp hp1 h₁.sq) (integrable_const _) ?_
      filter_upwards [hd1] with ω hω
      rw [← hδp]
      exact Real.rpow_le_rpow (abs_nonneg _) hω.le hp.le
    simpa using this
  -- moment recursion
  have hrec : ∀ n, m (n + 1) ≤ r * m n + t * (∫ ω, |(pairs a b (fun _ => s) ξ φ₀ φ₁ n ω).2| ^ p ∂P)
      := by
    intro n
    obtain ⟨mx, my⟩ := meas_pairs (a := a) (b := b) (σ := fun _ => s) h h₀ h₁ n
    obtain ⟨Lxn, Lyn⟩ := memLp_pairs (a := a) (b := b) (σ := fun _ => s) h h₀ h₁ n
    set x : Ω → ℝ := fun ω => (pairs a b (fun _ => s) ξ φ₀ φ₁ n ω).1 with hx
    set y : Ω → ℝ := fun ω => (pairs a b (fun _ => s) ξ φ₀ φ₁ n ω).2 with hy
    have hξm : Measurable (ξ (n + 1)) := (h.adapted (n + 1)).mono (F.le _) le_rfl
    have hid : ∫ ω, |a + s * ξ (n + 1) ω| ^ p ∂P = r := by
      have := ((h.ident (n + 1)).comp (u := fun v : ℝ => |a + s * v| ^ p) (by fun_prop)).integral_eq
      simpa [Function.comp] using this
    have Lξ : MemLp (fun ω => a + s * ξ (n + 1) ω) 2 P :=
      (memLp_const a).add ((h.memLp (n + 1)).const_mul s)
    have iξ : Integrable (fun ω => |a + s * ξ (n + 1) ω| ^ p) P := integrable_rpow hp hp1 Lξ
    have ix : Integrable (fun ω => |x ω| ^ p) P := integrable_rpow hp hp1 Lxn
    have iy : Integrable (fun ω => |y ω| ^ p) P := integrable_rpow hp hp1 Lyn
    have hind : IndepFun (fun ω => |x ω| ^ p) (fun ω => |a + s * ξ (n + 1) ω| ^ p) P :=
      (indepFun_next h n mx).comp (φ := fun v : ℝ => |v| ^ p) (ψ := fun v : ℝ => |a + s * v| ^ p)
        (by fun_prop) (by fun_prop)
    have iprod : Integrable (fun ω => |x ω| ^ p * |a + s * ξ (n + 1) ω| ^ p) P :=
      hind.integrable_mul ix iξ
    have eprod : ∫ ω, |x ω| ^ p * |a + s * ξ (n + 1) ω| ^ p ∂P = m n * r := by
      have := hind.integral_mul_eq_mul_integral ix.aestronglyMeasurable iξ.aestronglyMeasurable
      simp only [Pi.mul_apply] at this
      rw [this, hid]; rfl
    have ity : Integrable (fun ω => t * |y ω| ^ p) P := iy.const_mul t
    calc m (n + 1) ≤ ∫ ω, (|x ω| ^ p * |a + s * ξ (n + 1) ω| ^ p + t * |y ω| ^ p) ∂P := by
          refine integral_mono (integrable_rpow hp hp1 (Lx (n + 1))) (iprod.add ity) fun ω => ?_
          have e : sol a b (fun _ => s) ξ φ₀ φ₁ (n + 1) ω
              = x ω * (a + s * ξ (n + 1) ω) + b * y ω := by
            simp only [sol, pairs, hx, hy]; ring
          simp only
          rw [e, ht, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
            ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, ← abs_mul]
          exact rpow_add_le hp hp1
      _ = r * m n + t * ∫ ω, |y ω| ^ p ∂P := by
          rw [integral_add iprod ity, eprod, integral_const_mul]; ring
  -- sum of the moments
  have hsum : ∀ n, ∑ i ∈ range n, m i ≤ (m 0 + t * mP) / (1 - r - t) := by
    intro n
    have hkey : ∀ n, ∑ i ∈ range (n + 1), m i ≤ m 0 + t * mP + (r + t) * ∑ i ∈ range n, m i := by
      intro n
      cases n with
      | zero =>
        have : 0 ≤ t * mP := mul_nonneg ht0 (integral_nonneg fun ω => by positivity)
        simp; linarith
      | succ n =>
        have h1 : ∀ n, ∑ i ∈ range n, m (i + 1) ≤ r * ∑ i ∈ range n, m i
            + t * (mP + ∑ i ∈ range (n - 1), m i) := by
          intro n
          induction n with
          | zero =>
            have : 0 ≤ t * mP := mul_nonneg ht0 (integral_nonneg fun ω => by positivity)
            simpa using this
          | succ n ih =>
            rw [sum_range_succ, sum_range_succ]
            have hr := hrec n
            cases n with
            | zero =>
              have e : ∫ ω, |(pairs a b (fun _ => s) ξ φ₀ φ₁ 0 ω).2| ^ p ∂P = mP := rfl
              rw [e] at hr
              simpa using hr
            | succ k =>
              have e : ∫ ω, |(pairs a b (fun _ => s) ξ φ₀ φ₁ (k + 1) ω).2| ^ p ∂P = m k := rfl
              rw [e] at hr
              simp only [Nat.add_sub_cancel] at ih ⊢
              have e6 : t * (mP + ∑ i ∈ range (k + 1), m i)
                  = t * (mP + ∑ i ∈ range k, m i) + t * m k := by
                rw [sum_range_succ]; ring
              rw [e6]
              linarith
        have h2 := h1 (n + 1)
        rw [Nat.add_sub_cancel] at h2
        rw [sum_range_succ']
        have h3 : ∑ i ∈ range n, m i ≤ ∑ i ∈ range (n + 1), m i :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ n)) fun i _ _ => hm0 i
        have h4 := mul_le_mul_of_nonneg_left h3 ht0
        linarith
    rw [le_div_iff₀ hη]
    have h5 := hkey n
    rw [sum_range_succ] at h5
    have h6 := hm0 n
    linarith
  -- from the sum to the supremum
  have hbound : (m 0 + t * mP) / (1 - r - t) ≤ ε₂ / 2 * ε₁ ^ p := by
    rw [div_le_iff₀ hη]
    calc m 0 + t * mP ≤ A + t * A := add_le_add hb0 (mul_le_mul_of_nonneg_left hbP ht0)
      _ = A * (1 + t) := by ring
      _ = ε₂ / 2 * ε₁ ^ p * (1 - r - t) := by
          rw [hA]; field_simp
  have hN : ∀ N : ℕ, P.real (⋃ n ∈ Finset.range N, {ω | ε₁ < |sol a b (fun _ => s) ξ φ₀ φ₁ n ω|})
      ≤ ε₂ / 2 := by
    intro N
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hmk : ∀ n, P.real {ω | ε₁ < |sol a b (fun _ => s) ξ φ₀ φ₁ n ω|} ≤ m n / ε₁ ^ p := by
      intro n
      rw [le_div_iff₀ (by positivity), mul_comm]
      have hmar := mul_meas_ge_le_integral_of_nonneg
        (μ := P) (f := fun ω => |sol a b (fun _ => s) ξ φ₀ φ₁ n ω| ^ p)
        (Eventually.of_forall fun ω => by positivity) (integrable_rpow hp hp1 (Lx n)) (ε₁ ^ p)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hmar
      refine measureReal_mono fun ω hω => ?_
      exact Real.rpow_le_rpow hε₁.le (le_of_lt hω) hp.le
    calc ∑ n ∈ range N, P.real {ω | ε₁ < |sol a b (fun _ => s) ξ φ₀ φ₁ n ω|}
        ≤ ∑ n ∈ range N, m n / ε₁ ^ p := sum_le_sum fun n _ => hmk n
      _ = (∑ n ∈ range N, m n) / ε₁ ^ p := by rw [sum_div]
      _ ≤ (ε₂ / 2 * ε₁ ^ p) / ε₁ ^ p :=
          div_le_div_of_nonneg_right ((hsum N).trans hbound) (by positivity)
      _ = ε₂ / 2 := by field_simp
  have hset : {ω | ∃ n, ε₁ < |sol a b (fun _ => s) ξ φ₀ φ₁ n ω|}
      = ⋃ N : ℕ, ⋃ n ∈ Finset.range N, {ω | ε₁ < |sol a b (fun _ => s) ξ φ₀ φ₁ n ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n + 1, n, Nat.lt_succ_self n, hn⟩
    · rintro ⟨N, n, -, hn⟩; exact ⟨n, hn⟩
  have hmono : Monotone fun N : ℕ =>
      ⋃ n ∈ Finset.range N, {ω | ε₁ < |sol a b (fun _ => s) ξ φ₀ φ₁ n ω|} := by
    intro N M hNM
    exact Set.biUnion_subset_biUnion_left fun n hn =>
      Finset.mem_range.2 ((Finset.mem_range.1 hn).trans_le hNM)
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [← hset] at hlim
  have hlim' := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hlim
  have := le_of_tendsto hlim' (Eventually.of_forall hN)
  exact lt_of_le_of_lt this (by linarith)

end

end ShaikhetDiff

end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace ShaikhetDiff

set_option linter.unusedSectionVars false

/-- The fair-coin law on `{-1, 1}`. -/
noncomputable def coin : Measure ℝ :=
  (2⁻¹ : NNReal) • Measure.dirac (1 : ℝ) + (2⁻¹ : NNReal) • Measure.dirac (-1 : ℝ)

instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, FunLike.coe_add, Measure.coe_nnreal_smul_apply, Pi.add_apply, measure_univ,
    mul_one]
  rw [← ENNReal.coe_add, ← two_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.coe_one]⟩

lemma integral_coin (f : ℝ → ℝ) : ∫ x, f x ∂coin = (f 1 + f (-1)) / 2 := by
  have i1 : Integrable f ((2⁻¹ : NNReal) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure_nnreal
  have i2 : Integrable f ((2⁻¹ : NNReal) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure_nnreal
  rw [coin, integral_add_measure i1 i2, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul]
  ring

/-- **Non-vacuity**: there is a probability space carrying a fair-coin noise in the sense of
`Noise`. -/
theorem exists_noise : ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (F : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ), IsProbabilityMeasure P ∧ Noise P F ξ ∧
      P.map (ξ 0) = coin := by
  obtain ⟨Ω, mΩ, P, ξ, hm, hlaw, hind, hP⟩ := exists_iid ℕ coin
  have hsm : ∀ i, StronglyMeasurable (ξ i) := fun i => (hm i).stronglyMeasurable
  have hint : ∀ (i : ℕ) (f : ℝ → ℝ), Measurable f → ∫ ω, f (ξ i ω) ∂P = (f 1 + f (-1)) / 2 := by
    intro i f hf
    rw [← integral_coin, ← (hlaw i).map_eq, integral_map (hm i).aemeasurable
      hf.aestronglyMeasurable]
  refine ⟨Ω, mΩ, P, Filtration.natural ξ hsm, ξ, hP, ?_, (hlaw 0).map_eq⟩
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact (Filtration.stronglyAdapted_natural hsm i).measurable
  · exact hind.indep_comap_natural_of_lt hsm (Nat.lt_succ_self i)
  · exact ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hlaw i).map_eq.trans (hlaw 0).map_eq.symm⟩
  · have := hint i (fun x => x) measurable_id
    rw [this]; norm_num
  · have := hint i (fun x => x ^ 2) (by fun_prop)
    rw [this]; norm_num

/-- With `σ = 0` the coefficients `a = 2`, `b = 10⁻⁴` give an unstable zero solution. -/
theorem unstable_without_noise {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} :
    ¬ StableInProb P F ξ 2 (1 / 10 ^ 4) (fun _ => 0) := by
  intro hst
  obtain ⟨δ, hδ, H⟩ := hst 1 one_pos 1 one_pos
  set e := δ / 2 with he
  have he0 : 0 < e := by positivity
  have hi : Init P F (fun _ : Ω => e) := ⟨measurable_const, memLp_const e⟩
  have hlt : ∀ᵐ _ω : Ω ∂P, |e| < δ := Eventually.of_forall fun _ => by
    rw [abs_of_pos he0, he]; linarith
  have hb := H _ _ hi hi hlt hlt
  have hgrow : ∀ (n : ℕ) (ω : Ω),
      e * 2 ^ n ≤ (pairs 2 (1 / 10 ^ 4) (fun _ => 0) ξ (fun _ => e) (fun _ => e) n ω).1 ∧
      0 ≤ (pairs 2 (1 / 10 ^ 4) (fun _ => 0) ξ (fun _ => e) (fun _ => e) n ω).2 := by
    intro n ω
    induction n with
    | zero => exact ⟨by simp [pairs], by simpa [pairs] using he0.le⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨?_, ?_⟩
      · simp only [pairs, zero_mul, add_zero]
        have : (0:ℝ) ≤ 1 / 10 ^ 4 * (pairs 2 (1 / 10 ^ 4) (fun _ => 0) ξ (fun _ => e)
            (fun _ => e) n ω).2 := mul_nonneg (by norm_num) h2
        rw [pow_succ]
        linarith
      · simp only [pairs]
        exact (by positivity : (0:ℝ) ≤ e * 2 ^ n).trans h1
  have htop : Tendsto (fun n : ℕ => e * (2:ℝ) ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop he0
  obtain ⟨n, hn⟩ := (htop.eventually_gt_atTop 1).exists
  have hall : {ω | ∃ n, 1 < |sol 2 (1 / 10 ^ 4) (fun _ => 0) ξ (fun _ => e) (fun _ => e) n ω|}
      = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨n, lt_of_lt_of_le hn ?_⟩
    exact (hgrow n ω).1.trans (le_abs_self _)
  rw [hall, probReal_univ] at hb
  exact lt_irrefl _ hb

/-- **Stabilization by noise actually occurs for (24) with `b ≠ 0`**: for `a = 2`, `b = 10⁻⁴` the
zero solution is unstable with `σ = 0` and stable in probability with fair-coin noise of intensity
`σ = 2`. This answers Problem 5 (3) affirmatively. -/
theorem stabilized_by_noise {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} (h : Noise P F ξ)
    (hcoin : P.map (ξ 0) = coin) :
    StableInProb P F ξ 2 (1 / 10 ^ 4) (fun _ => 2) ∧
    ¬ StableInProb P F ξ 2 (1 / 10 ^ 4) (fun _ => 0) := by
  refine ⟨stabilization (p := 1 / 4) (by norm_num) (by norm_num) h ?_, unstable_without_noise⟩
  have hm : Measurable (ξ 0) := (h.adapted 0).mono (F.le 0) le_rfl
  have e1 : ∫ ω, |2 + 2 * ξ 0 ω| ^ (1 / 4 : ℝ) ∂P
      = ((4:ℝ) ^ (1 / 4 : ℝ) + 0) / 2 := by
    have := integral_map (μ := P) (φ := ξ 0) (f := fun x : ℝ => |2 + 2 * x| ^ (1 / 4 : ℝ))
      hm.aemeasurable (by fun_prop)
    rw [← this, hcoin, integral_coin]
    norm_num
  have e2 : (4:ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have e3 : |(1 / 10 ^ 4 : ℝ)| ^ (1 / 4 : ℝ) = 1 / 10 := by
    rw [abs_of_pos (by norm_num), show (1 / 10 ^ 4 : ℝ) = (1 / 10) ^ (4:ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e1, e2, e3]
  have : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end ShaikhetDiff

end
