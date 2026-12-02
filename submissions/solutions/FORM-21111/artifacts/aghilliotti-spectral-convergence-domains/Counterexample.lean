import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

namespace SpectralDomains

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Derivative := Plane →L[ℝ] Plane

def fixedPoint : Plane := (0, 0)
def start : Plane := (-1, 0)
def next : Plane := (1, 0)

def f (z : Plane) : Plane :=
  (1 / 2 * z.1 - 7 / 2 * z.1 ^ 3 + 2 * z.1 ^ 5 + (z.1 + 1) * z.2,
   1 / 4 * (z.1 ^ 2 * (z.1 + 1) * (z.1 - 1) ^ 2))

def derivative (a b c d : ℝ) : Derivative :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
  (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem derivative_apply (a b c d : ℝ) (z : Plane) :
    derivative a b c d z = (a * z.1 + b * z.2, c * z.1 + d * z.2) := by
  simp [derivative, smul_eq_mul]

theorem fixed_eq : f fixedPoint = fixedPoint := by norm_num [f, fixedPoint]
theorem start_eq : f start = next := by norm_num [f, start, next]
theorem next_eq : f next = start := by norm_num [f, start, next]

theorem hasFDerivAt_f (z : Plane) :
    HasFDerivAt f (derivative
      (1 / 2 - 21 / 2 * z.1 ^ 2 + 10 * z.1 ^ 4 + z.2)
      (z.1 + 1)
      ((2 * z.1 * (z.1 + 1) * (z.1 - 1)^2 +
        z.1^2 * (z.1 - 1)^2 + z.1^2 * (z.1 + 1) * (2 * (z.1 - 1))) / 4)
      0) z := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hx1 := hfst.add_const 1
  have hx2 := hfst.sub_const 1
  have h₁ := (((hfst.const_mul (1/2)).sub ((hfst.pow 3).const_mul (7 / 2))).add
    ((hfst.pow 5).const_mul 2)).add (hx1.mul hsnd)
  have h₂ := (((hfst.pow 2).mul hx1).mul (hx2.pow 2)).const_mul (1/4)
  convert h₁.prodMk h₂ using 1
  · ext w <;> simp [f]
  · apply ContinuousLinearMap.ext
    intro w
    ext <;> norm_num [derivative, smul_eq_mul] <;> ring

def A : Derivative := derivative 0 0 1 0
def B : Derivative := derivative 0 2 0 0
def P (a : ℝ) : Derivative := derivative a (2*a) 0 0
def E (a : ℝ) : Derivative := derivative a 0 0 0
def O (a : ℝ) : Derivative := derivative 0 0 a 0

theorem fixed_deriv : HasFDerivAt f (P (1/2)) fixedPoint := by
  simpa [P, fixedPoint] using hasFDerivAt_f fixedPoint

theorem start_deriv : HasFDerivAt f A start := by
  have h := hasFDerivAt_f start
  norm_num [A, start] at h ⊢
  exact h

theorem next_deriv : HasFDerivAt f B next := by
  have h := hasFDerivAt_f next
  norm_num [B, next] at h ⊢
  exact h


theorem fixed_iterate (n : ℕ) : (f^[n]) fixedPoint = fixedPoint := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, fixed_eq]

theorem alternating_iterates (n : ℕ) :
    (f^[2*n]) start = start ∧ (f^[2*n+1]) start = next := by
  induction n with
  | zero => simpa using start_eq
  | succ n h =>
    have he : 2*(n+1) = 2*n+1+1 := by omega
    refine ⟨?_, ?_⟩
    · rw [he, Function.iterate_succ_apply', h.2, next_eq]
    · rw [Function.iterate_succ_apply', he, Function.iterate_succ_apply',
        h.2, next_eq, start_eq]

theorem comp_fixed (a : ℝ) : (P (1/2)).comp (P a) = P (a/2) := by
  ext <;> simp [P, derivative_apply] <;> ring

theorem comp_start (a : ℝ) : A.comp (E a) = O a := by
  ext <;> simp [A, E, O, derivative_apply]

theorem comp_next (a : ℝ) : B.comp (O a) = E (2*a) := by
  ext <;> simp [B, E, O, derivative_apply]

theorem fixed_iterate_derivative (n : ℕ) :
    HasFDerivAt (f^[n+1]) (P ((1/2)^(n+1))) fixedPoint := by
  induction n with
  | zero => simpa using fixed_deriv
  | succ n ih =>
    have hd : HasFDerivAt f (P (1/2)) ((f^[n+1]) fixedPoint) := by
      rw [fixed_iterate]
      exact fixed_deriv
    have h := hd.comp fixedPoint ih
    rw [comp_fixed] at h
    convert h using 1
    · exact Function.iterate_succ' f (n+1)
    · rw [pow_succ]
      ring_nf

theorem odd_even_iterate_derivatives (n : ℕ) :
    HasFDerivAt (f^[2*n+1]) (O ((2 : ℝ)^n)) start ∧
    HasFDerivAt (f^[2*n+2]) (E ((2 : ℝ)^(n+1))) start := by
  induction n with
  | zero =>
    have ho : HasFDerivAt (f^[2*0+1]) (O ((2 : ℝ)^0)) start := by
      simpa [A, O] using start_deriv
    refine ⟨ho, ?_⟩
    have hd : HasFDerivAt f B ((f^[2*0+1]) start) := by
      rw [(alternating_iterates 0).2]
      exact next_deriv
    have h₁ := hd.comp start ho
    rw [comp_next] at h₁
    simpa [Function.iterate_succ' f (2*0+1)] using h₁
  | succ n ih =>
    have he : 2*(n+1) = 2*n+2 := by omega
    have hd : HasFDerivAt f A ((f^[2*n+2]) start) := by
      rw [← he, (alternating_iterates (n+1)).1]
      exact start_deriv
    have h₁ := hd.comp start ih.2
    rw [← he, comp_start] at h₁
    have ho : HasFDerivAt (f^[2*(n+1)+1]) (O ((2 : ℝ)^(n+1))) start := by
      simpa only [Function.iterate_succ' f (2*(n+1))] using h₁
    refine ⟨ho, ?_⟩
    have hdn : HasFDerivAt f B ((f^[2*(n+1)+1]) start) := by
      rw [(alternating_iterates (n+1)).2]
      exact next_deriv
    have h₂ := hdn.comp start ho
    rw [comp_next] at h₂
    have hm : (2 : ℝ) * 2^(n+1) = 2^((n+1)+1) := by simp only [pow_succ]; ring
    rw [hm] at h₂
    simpa only [Function.iterate_succ' f (2*(n+1)+1)] using h₂


/-- The characteristic polynomial of a real planar derivative, evaluated over ℂ. -/
def characteristic (D : Derivative) (rval : ℂ) : ℂ :=
  (rval - ((D (1, 0)).1 : ℂ)) * (rval - ((D (0, 1)).2 : ℂ)) -
    ((D (1, 0)).2 : ℂ) * ((D (0, 1)).1 : ℂ)

/-- The maximum modulus of the complex characteristic roots. -/
def SpectralRadius (D : Derivative) (r : ℝ) : Prop :=
  (∃ rval : ℂ, characteristic D rval = 0 ∧ ‖rval‖ = r) ∧
  ∀ rval : ℂ, characteristic D rval = 0 → ‖rval‖ ≤ r

theorem triangular_radius (a b c : ℝ) (h : b = 0 ∨ c = 0) :
    SpectralRadius (derivative a b c 0) |a| := by
  have heq (rval : ℂ) : characteristic (derivative a b c 0) rval = (rval - (a : ℂ)) * rval := by
    rcases h with hb | hc
    · simp [characteristic, derivative_apply, hb]
    · simp [characteristic, derivative_apply, hc]
  constructor
  · refine ⟨(a : ℂ), ?_, ?_⟩
    · rw [heq, sub_self, zero_mul]
    · simp [Real.norm_eq_abs]
  · intro rval hrval
    rw [heq, mul_eq_zero, sub_eq_zero] at hrval
    rcases hrval with rfl | rfl
    · simp [Real.norm_eq_abs]
    · simp

theorem P_radius (a : ℝ) : SpectralRadius (P a) |a| :=
  triangular_radius _ _ _ (Or.inr rfl)
theorem E_radius (a : ℝ) : SpectralRadius (E a) |a| :=
  triangular_radius _ _ _ (Or.inl rfl)
theorem O_radius (a : ℝ) : SpectralRadius (O a) 0 := by
  simpa [O] using triangular_radius 0 0 a (Or.inl rfl)

def C (k : ℕ) (z : Plane) : Prop :=
  ∃ r < 1, SpectralRadius (fderiv ℝ (f^[k]) z) r

theorem sequence_decreases :
    ∀ n : ℕ, SpectralRadius (fderiv ℝ (f^[n+1]) fixedPoint) ((1/2)^(n+1)) ∧
        (1/2 : ℝ)^(n+2) < (1/2 : ℝ)^(n+1) := by
  intro n
  constructor
  · rw [(fixed_iterate_derivative n).fderiv]
    have hp : 0 ≤ (1/2 : ℝ)^(n+1) := pow_nonneg (by norm_num) _
    simpa only [abs_of_nonneg hp] using P_radius ((1/2 : ℝ)^(n+1))
  · rw [show n+2 = (n+1)+1 by omega, pow_succ]
    linarith [pow_pos (show 0 < (1/2 : ℝ) by norm_num) (n+1)]

theorem odd_membership (n : ℕ) : C (2*n+1) start := by
  refine ⟨0, by norm_num, ?_⟩
  rw [(odd_even_iterate_derivatives n).1.fderiv]
  apply O_radius

theorem even_radius (n : ℕ) :
    SpectralRadius (fderiv ℝ (f^[2*n+2]) start) ((2 : ℝ)^(n+1)) := by
  rw [(odd_even_iterate_derivatives n).2.fderiv]
  have hp : 0 ≤ (2 : ℝ)^(n+1) := pow_nonneg (by norm_num) _
  simpa only [abs_of_nonneg hp] using E_radius ((2 : ℝ)^(n+1))

theorem no_even_membership (n : ℕ) : ¬ C (2*n+2) start := by
  rintro ⟨r, hr, hroots⟩
  have hlarge : 1 < (2 : ℝ)^(n+1) := one_lt_pow₀ (by norm_num) (by omega)
  obtain ⟨rval, hval, hnorm⟩ := (even_radius n).1
  have hbound := hroots.2 rval hval
  linarith

/-- A smooth polynomial on the whole real plane answers Problem 2.4 negatively. -/
theorem counterexample :
    f fixedPoint = fixedPoint ∧ ContDiff ℝ ⊤ f ∧
    (∀ n : ℕ, SpectralRadius (fderiv ℝ (f^[n+1]) fixedPoint) ((1/2)^(n+1)) ∧
        (1/2 : ℝ)^(n+2) < (1/2 : ℝ)^(n+1)) ∧
    ¬ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ z : Plane, C (k-1) z → C k z := by
  refine ⟨fixed_eq, ?_, sequence_decreases, ?_⟩
  · unfold f
    fun_prop
  · rintro ⟨k₀, hk₀⟩
    have hn : 2*k₀+2 ≥ k₀ := by omega
    apply no_even_membership k₀
    apply hk₀ (2*k₀+2) hn start
    rw [show 2*k₀+2-1 = 2*k₀+1 by omega]
    exact odd_membership k₀

end

end SpectralDomains
