import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

noncomputable section

open Set

namespace DirectionalIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def saturate (b : E) (A : Set E) : Set E :=
  {z | ∃ a ∈ A, ∃ t : ℂ, z = a + t • b}

def jet (b : E) (F : E → ℂ) : ℕ → E → ℂ
  | 0 => F
  | n + 1 => fun z => fderiv ℂ (jet b F n) z b

def normalized (b : E) (F : E → ℂ) (L : E → ℝ) (n : ℕ) (z : E) : ℝ :=
  ‖jet b F n z‖ / (n.factorial * L z ^ n)

def boundAt (b : E) (F : E → ℂ) (L : E → ℝ) (N : ℕ) (z : E) : Prop :=
  ∀ n : ℕ, ∃ k ≤ N, normalized b F L n z ≤ normalized b F L k z

theorem analytic_jet (b : E) (F : E → ℂ) (hF : ∀ z, AnalyticAt ℂ F z) :
    ∀ n z, AnalyticAt ℂ (jet b F n) z := by
  intro n
  induction n with
  | zero => exact hF
  | succ n ih =>
      intro z
      exact ((ContinuousLinearMap.apply ℂ ℂ b).analyticAt _).comp (ih z).fderiv

theorem slice_derivative (b : E) (F : E → ℂ) (hF : ∀ z, AnalyticAt ℂ F z) (a : E) :
    ∀ n, iteratedDeriv n (fun t : ℂ => F (a + t • b)) = fun t : ℂ => jet b F n (a + t • b) := by
  intro n
  induction n with
  | zero => simp [jet]
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have hline : HasDerivAt (fun t : ℂ => a + t • b) b t := by
        simpa using ((hasDerivAt_id t).smul_const b).const_add a
      exact ((analytic_jet b F hF n (a + t • b)).differentiableAt.hasFDerivAt.comp_hasDerivAt
        t hline).deriv

theorem dense_implies_bound (b : E) (A : Set E) (hd : Dense (saturate b A))
    (F : E → ℂ) (hF : ∀ z, AnalyticAt ℂ F z) (L : E → ℝ) (hL : Continuous L)
    (hpos : ∀ z, 0 < L z) (N : ℕ)
    (htest : ∀ a ∈ A, ∀ t : ℂ, boundAt b F L N (a + t • b)) :
    ∀ z, boundAt b F L N z := by
  have hn (n : ℕ) : Continuous (normalized b F L n) :=
    (continuous_iff_continuousAt.mpr fun z => (analytic_jet b F hF n z).continuousAt).norm.div
      (continuous_const.mul (hL.pow n)) fun z => mul_ne_zero (by positivity) (pow_ne_zero _ (hpos z).ne')
  intro z n
  let S := ⋃ k : Fin (N + 1), {x : E | normalized b F L n x ≤ normalized b F L k x}
  have hclosed : IsClosed S := isClosed_iUnion_of_finite fun k => isClosed_le (hn n) (hn k)
  have hsub : saturate b A ⊆ S := by
    rintro x ⟨a, ha, t, rfl⟩
    obtain ⟨k, hk, hineq⟩ := htest a ha t n
    exact mem_iUnion.2 ⟨⟨k, by omega⟩, hineq⟩
  rcases mem_iUnion.1 (closure_minimal hsub hclosed (hd z)) with ⟨k, hk⟩
  exact ⟨k, by have := k.isLt; omega, hk⟩

def projection (b : E) (f : E →L[ℂ] ℂ) (z : E) : E := z - f z • b

theorem projection_shift (b : E) (f : E →L[ℂ] ℂ) (hf : f b = 1) (z : E) (t : ℂ) :
    projection b f (z + t • b) = projection b f z := by
  simp [projection, hf, add_smul]

theorem weight_for_missing_region (b : E) (A : Set E) (f : E →L[ℂ] ℂ) (hf : f b = 1)
    (h : ¬ Dense (saturate b A)) :
    ∃ (L : E → ℝ) (z₀ : E), Continuous L ∧
      (∀ z, (2 / 3 : ℝ) ≤ L z ∧ L z ≤ 1) ∧
      (∀ (z : E) (t : ℂ), L (z + t • b) = L z) ∧
      (∀ a ∈ A, L a = 1) ∧ L z₀ = 2 / 3 := by
  obtain ⟨z₀, hz₀⟩ := not_forall.mp h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z₀ hz₀
  let p := projection b f
  let L (z : E) : ℝ := 2 / 3 + (1 / 3) * min 1 (‖p z - p z₀‖ / r)
  have hp : Continuous p := continuous_id.sub (f.continuous.smul continuous_const)
  refine ⟨L, z₀, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [L]
    have hcont : Continuous (fun z : E => ‖p z - p z₀‖ / r) :=
      ((hp.sub continuous_const).norm).div_const r
    exact (continuous_const (y := (2 / 3 : ℝ))).add
      ((continuous_const (y := (1 / 3 : ℝ))).mul ((continuous_const (y := (1 : ℝ))).min hcont))
  · intro z
    have hl : 0 ≤ min (1 : ℝ) (‖p z - p z₀‖ / r) := le_min (by norm_num) (by positivity)
    have hu : min (1 : ℝ) (‖p z - p z₀‖ / r) ≤ 1 := min_le_left _ _
    dsimp [L]
    constructor <;> linarith
  · intro z t
    dsimp [L, p]
    rw [projection_shift b f hf]
  · intro a ha
    have hn : r ≤ ‖p a - p z₀‖ := by
      by_contra! hh
      let x := a + (f z₀ - f a) • b
      have hxs : x ∈ saturate b A := ⟨a, ha, _, rfl⟩
      have hd : x - z₀ = p a - p z₀ := by
        simp [x, p, projection, sub_smul]
        abel
      have hxb : x ∈ Metric.ball z₀ r := by rwa [Metric.mem_ball, dist_eq_norm, hd]
      exact (hball hxb) (subset_closure hxs)
    dsimp only [L]
    rw [min_eq_left ((le_div_iff₀ hr).2 (by simpa using hn))]
    norm_num
  · dsimp [L]
    rw [sub_self, norm_zero, zero_div, min_eq_right (by norm_num)]
    ring

theorem exp_jet (b : E) (f : E →L[ℂ] ℂ) (hf : f b = 1) :
    ∀ n, jet b (fun z => Complex.exp (f z)) n = fun z => Complex.exp (f z) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      funext z
      simp only [jet, ih]
      rw [f.hasFDerivAt.cexp.fderiv]
      simp [hf]

/-- A missed region cannot detect even the gap between finite indices zero and one. -/
theorem missing_region_has_index_gap (b : E) (hb : b ≠ 0) (A : Set E)
    (hd : ¬ Dense (saturate b A)) :
    ∃ (F : E → ℂ) (L : E → ℝ), (∀ z, AnalyticAt ℂ F z) ∧ Continuous L ∧
      (∀ z, 0 < L z) ∧ (∀ (z : E) (t : ℂ), L (z + t • b) = L z) ∧
      (∀ a ∈ A, ∀ t : ℂ, boundAt b F L 0 (a + t • b)) ∧
      (∀ z, boundAt b F L 1 z) ∧ ∃ z, ¬ boundAt b F L 0 z := by
  obtain ⟨f₀, _, hf₀⟩ := exists_dual_vector ℂ b (norm_ne_zero_iff.mpr hb)
  let f : E →L[ℂ] ℂ := (f₀ b)⁻¹ • f₀
  have hf : f b = 1 := by
    have h : f₀ b ≠ 0 := by simpa [hf₀] using (norm_ne_zero_iff.mpr hb)
    simp [f, h]
  obtain ⟨L, z₀, hL, hLbounds, hshift, htest, hsmall⟩ := weight_for_missing_region b A f hf hd
  let F (z : E) : ℂ := Complex.exp (f z)
  have hF (z : E) : AnalyticAt ℂ F z := (f.analyticAt z).cexp'
  have hpos (z : E) : 0 < L z := lt_of_lt_of_le (by norm_num) (hLbounds z).1
  have ht : ∀ a ∈ A, ∀ t : ℂ, boundAt b F L 0 (a + t • b) := by
    intro a ha t n
    refine ⟨0, by omega, ?_⟩
    simp only [normalized, F, exp_jet b f hf, hshift, htest a ha, one_pow, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos n)
  refine ⟨F, L, hF, hL, hpos, hshift, ht, ?_, z₀, ?_⟩
  · intro z n
    by_cases hn : n = 0
    · exact ⟨0, by omega, by rw [hn]⟩
    refine ⟨1, by omega, ?_⟩
    simp only [normalized, F, exp_jet b f hf]
    have hfactor : ∀ k : ℕ, L z ≤ ((k + 1).factorial : ℝ) * L z ^ (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
          have hsize : (2 : ℝ) ≤ (↑(k + 1 + 1) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1 + 1)
          have hfz : 1 ≤ (↑(k + 1 + 1) : ℝ) * L z := by
            nlinarith [mul_le_mul hsize (hLbounds z).1 (by norm_num : (0 : ℝ) ≤ 2 / 3) (by positivity : (0 : ℝ) ≤ ↑(k + 1 + 1))]
          calc
            L z ≤ ↑(k + 1).factorial * L z ^ (k + 1) := ih
            _ ≤ (↑(k + 1).factorial * L z ^ (k + 1)) * (↑(k + 1 + 1) * L z) :=
              le_mul_of_one_le_right (mul_nonneg (by positivity) (pow_nonneg (hpos z).le _)) hfz
            _ = _ := by ring
    simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact div_le_div_of_nonneg_left (norm_nonneg _) (hpos z) (hfactor k)
  · intro hzero
    obtain ⟨k, hk, hle⟩ := hzero 1
    have hkzero : k = 0 := by omega
    subst k
    simp only [normalized, F, exp_jet b f hf, hsmall, Nat.factorial_one, Nat.factorial_zero,
      Nat.cast_one, pow_one, pow_zero, one_mul, div_one] at hle
    have hexp : 0 < ‖Complex.exp (f z₀)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    linarith [(div_le_iff₀ (show (0 : ℝ) < 2 / 3 by norm_num)).mp hle]

/-- Universal equality of directional and sampled index bounds, exactly when the tested
lines are dense. -/
theorem problem_twelve (b : E) (hb : b ≠ 0) (A : Set E) :
    Dense (saturate b A) ↔
      ∀ (F : E → ℂ), (∀ z, AnalyticAt ℂ F z) →
      ∀ (L : E → ℝ), Continuous L → (∀ z, 0 < L z) →
      ∀ N : ℕ, (∀ a ∈ A, ∀ t : ℂ, boundAt b F L N (a + t • b)) ↔
      ∀ z, boundAt b F L N z := by
  refine ⟨fun hd F hF L hL hp N => ⟨dense_implies_bound b A hd F hF L hL hp N, ?_⟩, ?_⟩
  · intro hall a _ t
    exact hall (a + t • b)
  · intro h
    by_contra hd
    obtain ⟨F, L, hF, hL, hpos, _, ht, _, z₀, hz₀⟩ := missing_region_has_index_gap b hb A hd
    exact hz₀ ((h F hF L hL hpos 0).mp ht z₀)

end DirectionalIndex
