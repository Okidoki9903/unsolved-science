import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

open Filter Set Topology Metric ContinuousLinearMap

noncomputable section

namespace AbateCone

abbrev C2 := ℂ × ℂ

def exampleF (p : C2) : C2 := (p.1 ^ 2, p.2 ^ 3)

def leadingH (p : C2) : C2 := (p.1 ^ 2, 0)

def cubicR (p : C2) : C2 := (0, p.2 ^ 3)

def derivativeF (p : C2) : C2 →L[ℂ] C2 :=
  ((2 * p.1) • fst ℂ ℂ ℂ).prod ((3 * p.2 ^ 2) • snd ℂ ℂ ℂ)

theorem analytic_example (p : C2) : AnalyticAt ℂ exampleF p :=
  (analyticAt_fst.pow 2).prod (analyticAt_snd.pow 3)

theorem derivative_example (p : C2) : HasFDerivAt exampleF (derivativeF p) p := by
  have hf := (hasFDerivAt_fst (𝕜 := ℂ) (p := p)).pow 2
  have hs := (hasFDerivAt_snd (𝕜 := ℂ) (p := p)).pow 3
  unfold exampleF derivativeF
  simpa using hf.prodMk hs

def critical (g : C2 → C2) : Set C2 := {p | ¬ Function.Injective (fderiv ℂ g p)}

def postcritical (g : C2 → C2) : Set C2 := ⋃ n : ℕ, g^[n] '' critical g

def axes : Set C2 := {p | p.1 * p.2 = 0}

theorem mem_critical_example (p : C2) : p ∈ critical exampleF ↔ p ∈ axes := by
  rw [critical, mem_ofPred_eq, (derivative_example p).fderiv]
  change ¬ Function.Injective (derivativeF p) ↔ p.1 * p.2 = 0
  constructor
  · intro hh
    by_contra hn
    have h₁ : 2 * p.1 ≠ 0 := mul_ne_zero (by norm_num) (left_ne_zero_of_mul hn)
    have h₂ : 3 * p.2 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (right_ne_zero_of_mul hn))
    apply hh
    intro x y hxy
    have he₁ : (2 * p.1) * x.1 = (2 * p.1) * y.1 := congrArg Prod.fst hxy
    have he₂ : (3 * p.2 ^ 2) * x.2 = (3 * p.2 ^ 2) * y.2 := congrArg Prod.snd hxy
    exact Prod.ext (mul_left_cancel₀ h₁ he₁) (mul_left_cancel₀ h₂ he₂)
  · intro hzero hinj
    rcases mul_eq_zero.mp hzero with h | h
    · have hEq : derivativeF p (1,0) = derivativeF p 0 := by
        ext <;> simp [derivativeF, h, smul_eq_mul]
      have hp := congrArg Prod.fst (hinj hEq)
      exact one_ne_zero hp
    · have hEq : derivativeF p (0,1) = derivativeF p 0 := by
        ext <;> simp [derivativeF, h, smul_eq_mul]
      have hp := congrArg Prod.snd (hinj hEq)
      exact one_ne_zero hp

theorem postcritical_is_axes : postcritical exampleF = axes := by
  have hcrit : critical exampleF = axes := Set.ext mem_critical_example
  rw [postcritical, hcrit]
  apply le_antisymm
  · apply iUnion_subset
    intro n
    rintro _ ⟨p, hp, rfl⟩
    induction n with
    | zero => exact hp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (exampleF^[n] p).1 ^ 2 * (exampleF^[n] p).2 ^ 3 = 0
      rcases mul_eq_zero.mp ih with h | h <;> simp [h]
  · intro p hp
    exact mem_iUnion.mpr ⟨0, p, hp, rfl⟩

theorem only_zero_fiber (p : C2) : exampleF p = 0 ↔ p = 0 := by
  constructor
  · intro h
    apply Prod.ext
    · by_contra hn
      exact (pow_ne_zero 2 hn) (congrArg Prod.fst h)
    · by_contra hn
      exact (pow_ne_zero 3 hn) (congrArg Prod.snd h)
  · rintro rfl
    simp [exampleF]

/-- Every local homeomorphism fixing zero is injective on some neighborhood. This stronger
obstruction already rules out a local semiconjugacy with that injectivity property. -/
theorem no_local_conjugacy (u : C2 → C2) (hu : u 0 = 0)
    (S : Set C2) (hS : S ∈ 𝓝 (0 : C2)) (hi : InjOn u S) :
    ¬ (u ∘ leadingH =ᶠ[𝓝 (0 : C2)] exampleF ∘ u) := by
  intro he
  have hm : S ∩ {p | u (leadingH p) = exampleF (u p)} ∈ 𝓝 (0 : C2) := inter_mem hS he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hm
  let z : C2 := (0, (r/2 : ℝ))
  have hz : z ∈ ball (0 : C2) r := by
    change dist ((0 : ℂ), (↑(r/2) : ℂ)) 0 < r
    rw [dist_eq_norm, sub_zero, Prod.norm_def, norm_zero, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), max_eq_right (by positivity)]
    linarith
  have h0 : (0 : C2) ∈ S := mem_of_mem_nhds hS
  have hh : leadingH z = 0 := by simp [leadingH, z]
  obtain ⟨hzS, hzeq⟩ := hball hz
  have hzeq' : u (leadingH z) = exampleF (u z) := hzeq
  rw [hh, hu] at hzeq'
  have huz : u z = 0 := (only_zero_fiber (u z)).mp hzeq'.symm
  have hz0 : z = 0 := hi hzS h0 (huz.trans hu.symm)
  have hc : (↑(r/2) : ℂ) = 0 := congrArg Prod.snd hz0
  have hd : (r/2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp hc
  linarith

/-- Abate (OP7): the example has a superattracting germ with a degenerate lowest
homogeneous part and a postcritical set cut out by the homogeneous equation zw=0. -/
theorem abate_op7 :
    (∀ p, AnalyticAt ℂ exampleF p) ∧ exampleF 0 = 0 ∧ fderiv ℂ exampleF 0 = 0 ∧
    (∀ p, exampleF p = leadingH p + cubicR p) ∧
    (∀ t : ℂ, ∀ p, leadingH (t • p) = t^2 • leadingH p) ∧
    (∀ t : ℂ, ∀ p, cubicR (t • p) = t^3 • cubicR p) ∧
    leadingH (1,0) ≠ 0 ∧ (∃ p ≠ 0, leadingH p = 0) ∧
    postcritical exampleF = {p | p.1 * p.2 = 0} ∧
    (∀ u : C2 → C2, u 0 = 0 → ∀ S ∈ 𝓝 (0 : C2), InjOn u S →
      ¬ (u ∘ leadingH =ᶠ[𝓝 (0 : C2)] exampleF ∘ u)) := by
  refine ⟨analytic_example, by simp [exampleF], ?_, ?_, ?_, ?_, ?_, ?_, postcritical_is_axes,
    fun u hu S hS hi ↦ no_local_conjugacy u hu S hS hi⟩
  · rw [(derivative_example 0).fderiv]
    ext <;> simp [derivativeF, smul_eq_mul]
  · intro p
    simp [exampleF, leadingH, cubicR]
  · intro t p
    exact Prod.ext (by simp [leadingH, smul_eq_mul, mul_pow]) (by simp [leadingH])
  · intro t p
    exact Prod.ext (by simp [cubicR]) (by simp [cubicR, smul_eq_mul, mul_pow])
  · intro h
    have hz : (1 : ℂ) = 0 := by simpa [leadingH] using congrArg Prod.fst h
    exact one_ne_zero hz
  · refine ⟨(0,1), ?_, by simp [leadingH]⟩
    intro h
    exact one_ne_zero (congrArg Prod.snd h)

#print axioms abate_op7

end AbateCone
