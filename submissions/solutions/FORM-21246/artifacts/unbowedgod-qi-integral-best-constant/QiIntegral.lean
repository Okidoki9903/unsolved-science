import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Belaidi, El Farissi, Latreuch, "On open problems of F. Qi" (JIPAM 10(3), 2009, Art. 90)

Problem 4.1 of the paper: for `p ≥ 1` determine the best possible constant `α ∈ ℝ` such that
`(e^p / p^p) α ∫_a^b |f|^p dx ≤ exp (∫_a^b |f| dx)`.

* `admissible_eq`, `problem_4_1`: the admissible constants are exactly `α ≤ 1` when `p = 1` and
  exactly `α ≤ 0` when `p > 1`, for every class of functions containing the polynomials that are
  positive on `[a, b]`, in particular for the continuous functions of the paper's Theorem 1.5.
* `left_analogue`, `exists_pos_left_iff`, `right_analogue`: the integral analogue of the paper's
  double inequality (1.5) (its Problem 1.2) for every real exponent.
* `halim_senouci_not_best`: the constant stated to be best in a 2019 partial answer is not best.
-/

open Real MeasureTheory intervalIntegral Set Filter

namespace QiIntegral

/-- The inequality displayed in Problem 4.1, for one function `f`. -/
def Ineq (a b p α : ℝ) (f : ℝ → ℝ) : Prop :=
  rexp p / p ^ p * α * (∫ x in a..b, |f x| ^ p) ≤ rexp (∫ x in a..b, |f x|)

/-- Constants `α` for which the inequality of Problem 4.1 holds on all of the class `F`. -/
def Admissible (F : Set (ℝ → ℝ)) (a b p : ℝ) : Set ℝ := {α | ∀ f ∈ F, Ineq a b p α f}

/-- Continuous functions on `[a, b]`, the class of the source's Theorem 1.5. -/
def Cont (a b : ℝ) : Set (ℝ → ℝ) := {f | ContinuousOn f (Icc a b)}

/-- Polynomials that are strictly positive on `[a, b]`. -/
def PosPoly (a b : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ P : Polynomial ℝ, (f = fun x => P.eval x) ∧ ∀ x ∈ Icc a b, 0 < f x}

/-- Continuous functions that are strictly positive on `[a, b]`. -/
def PosCont (a b : ℝ) : Set (ℝ → ℝ) := {f | ContinuousOn f (Icc a b) ∧ ∀ x ∈ Icc a b, 0 < f x}

theorem posPoly_sub_posCont (a b : ℝ) : PosPoly a b ⊆ PosCont a b := by
  rintro f ⟨P, rfl, h⟩
  exact ⟨P.continuous.continuousOn, h⟩

theorem posCont_sub_cont (a b : ℝ) : PosCont a b ⊆ Cont a b := fun _ h => h.1

theorem const_mem_posPoly (a b : ℝ) {c : ℝ} (hc : 0 < c) : (fun _ => c) ∈ PosPoly a b :=
  ⟨Polynomial.C c, by simp, fun _ _ => hc⟩

/-- A spike: total mass `2`, arbitrarily large `p`-th power integral. -/
theorem exists_spike {a b p : ℝ} (hab : a < b) (hp : 1 < p) (K : ℝ) :
    ∃ f ∈ PosPoly a b, (∫ x in a..b, f x) = 2 ∧ K ≤ ∫ x in a..b, f x ^ p := by
  set L := b - a with hL
  have hL0 : 0 < L := sub_pos.2 hab
  have hp0 : 0 < p := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, K * p / L ^ (1 - p) ≤ ((n : ℝ) + 1) ^ (p - 1) := by
    have h1 := (tendsto_rpow_atTop (show 0 < p - 1 by linarith)).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    obtain ⟨n, hn⟩ := (h1.eventually_ge_atTop (K * p / L ^ (1 - p))).exists
    exact ⟨n, hn⟩
  set c : ℝ := ((n : ℝ) + 1) / L ^ (n + 1) with hc
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc0 : 0 < c := by positivity
  set f : ℝ → ℝ := fun x => 1 / L + c * (x - a) ^ n with hf
  have hfc : Continuous f := by fun_prop
  have hpos : ∀ x ∈ Icc a b, 0 < f x := by
    intro x hx
    have : 0 ≤ x - a := by linarith [hx.1]
    simp only [hf]; positivity
  refine ⟨f, ⟨Polynomial.C (1 / L) + Polynomial.C c * (Polynomial.X - Polynomial.C a) ^ n,
    by funext x; simp [hf], hpos⟩, ?_, ?_⟩
  · have h1 : (∫ x in a..b, c * (x - a) ^ n) = 1 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u => u ^ n) a, integral_pow, sub_self,
        zero_pow (Nat.succ_ne_zero n), ← hL, hc]
      field_simp
      ring
    simp only [hf]
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      h1, intervalIntegral.integral_const, smul_eq_mul, ← hL]
    field_simp
    norm_num
  · have hnp : 0 ≤ (n : ℝ) * p := by positivity
    have hpw : ∀ x ∈ Icc a b, c ^ p * (x - a) ^ ((n : ℝ) * p) ≤ f x ^ p := by
      intro x hx
      have hx0 : 0 ≤ x - a := by linarith [hx.1]
      rw [Real.rpow_natCast_mul hx0, ← Real.mul_rpow hc0.le (pow_nonneg hx0 n)]
      refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
      simp only [hf]
      have : 0 < 1 / L := by positivity
      linarith
    have hint : (∫ x in a..b, c ^ p * (x - a) ^ ((n : ℝ) * p))
        = c ^ p * (L ^ ((n : ℝ) * p + 1) / ((n : ℝ) * p + 1)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u => u ^ ((n : ℝ) * p)) a,
        integral_rpow (Or.inl (by linarith)), sub_self, Real.zero_rpow (by positivity), sub_zero,
        ← hL]
    have hmono : (∫ x in a..b, c ^ p * (x - a) ^ ((n : ℝ) * p)) ≤ ∫ x in a..b, f x ^ p := by
      refine intervalIntegral.integral_mono_on hab.le ?_ ?_ hpw
      · refine Continuous.intervalIntegrable ?_ _ _
        exact continuous_const.mul
          ((continuous_id.sub continuous_const).rpow_const fun _ => Or.inr hnp)
      · exact (hfc.rpow_const fun _ => Or.inr hp0.le).intervalIntegrable _ _
    refine le_trans ?_ hmono
    rw [hint, hc, Real.div_rpow hn1.le (by positivity), ← Real.rpow_natCast_mul hL0.le]
    have e1 : L ^ ((n : ℝ) * p + 1) = L ^ (((n + 1 : ℕ) : ℝ) * p) * L ^ (1 - p) := by
      rw [← Real.rpow_add hL0]; congr 1; push_cast; ring
    have e2 : ((n : ℝ) + 1) ^ p = ((n : ℝ) + 1) ^ (p - 1) * ((n : ℝ) + 1) := by
      rw [Real.rpow_sub_one hn1.ne']; field_simp
    have hLp : 0 < L ^ (((n + 1 : ℕ) : ℝ) * p) := Real.rpow_pos_of_pos hL0 _
    have hL1 : 0 < L ^ (1 - p) := Real.rpow_pos_of_pos hL0 _
    have e3 : ((n : ℝ) + 1) ^ p / L ^ (((n + 1 : ℕ) : ℝ) * p)
        * (L ^ ((n : ℝ) * p + 1) / ((n : ℝ) * p + 1))
        = L ^ (1 - p) * ((n : ℝ) + 1) ^ (p - 1) * (((n : ℝ) + 1) / ((n : ℝ) * p + 1)) := by
      rw [e1, e2]
      field_simp
    rw [e3]
    have h4 : 1 / p ≤ ((n : ℝ) + 1) / ((n : ℝ) * p + 1) := by
      rw [div_le_div_iff₀ hp0 (by positivity)]; nlinarith
    have h5 : K * p ≤ L ^ (1 - p) * ((n : ℝ) + 1) ^ (p - 1) := by
      rw [div_le_iff₀ hL1] at hn; linarith
    have h6 : 0 ≤ L ^ (1 - p) * ((n : ℝ) + 1) ^ (p - 1) := by positivity
    calc K = K * p * (1 / p) := by field_simp
      _ ≤ L ^ (1 - p) * ((n : ℝ) + 1) ^ (p - 1) * (1 / p) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 h6

theorem integral_abs_pos {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ∀ x ∈ Icc a b, 0 < f x) :
    (∫ x in a..b, |f x|) = ∫ x in a..b, f x :=
  intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le hab.le] at hx; simp only [abs_of_pos (hf x hx)]

theorem integral_abs_rpow_pos {a b p : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, 0 < f x) :
    (∫ x in a..b, |f x| ^ p) = ∫ x in a..b, f x ^ p :=
  intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le hab.le] at hx; simp only [abs_of_pos (hf x hx)]

/-- If `β ∫ f^p ≤ exp ∫ f` for all positive polynomials and `p > 1`, then `β ≤ 0`. -/
theorem nonpos_of_gt_one {a b p β : ℝ} (hab : a < b) (hp : 1 < p)
    (h : ∀ f ∈ PosPoly a b, β * (∫ x in a..b, f x ^ p) ≤ rexp (∫ x in a..b, f x)) : β ≤ 0 := by
  by_contra hβ
  rw [not_le] at hβ
  obtain ⟨f, hf, h2, hK⟩ := exists_spike hab hp ((rexp 2 + 1) / β)
  have h3 := h f hf
  rw [h2] at h3
  rw [div_le_iff₀ hβ] at hK
  linarith

/-- **Problem 4.1, answered.** For `p ≥ 1`, on every class of functions containing the positive
polynomials, the admissible constants are exactly `α ≤ 1` if `p = 1`, and `α ≤ 0` if `p > 1`. -/
theorem admissible_eq {a b p : ℝ} (hab : a < b) (hp : 1 ≤ p) (F : Set (ℝ → ℝ))
    (hF : PosPoly a b ⊆ F) : Admissible F a b p = Iic (if p = 1 then 1 else 0) := by
  have hp0 : 0 < p := by linarith
  have hk : 0 < rexp p / p ^ p := div_pos (exp_pos p) (Real.rpow_pos_of_pos hp0 p)
  ext α
  simp only [Admissible, Ineq, mem_ofPred_eq, mem_Iic]
  rcases eq_or_lt_of_le hp with h1 | h1
  · subst h1
    simp only [ite_true, Real.rpow_one, div_one]
    constructor
    · intro h
      have hL : 0 < b - a := sub_pos.2 hab
      have hc : 0 < 1 / (b - a) := by positivity
      have h2 := h _ (hF (const_mem_posPoly a b hc))
      simp only [abs_of_pos hc, intervalIntegral.integral_const, smul_eq_mul] at h2
      rw [mul_one_div_cancel hL.ne', mul_one] at h2
      have := exp_pos (1 : ℝ)
      nlinarith
    · intro h f _
      have h0 : 0 ≤ ∫ x in a..b, |f x| :=
        intervalIntegral.integral_nonneg hab.le fun _ _ => abs_nonneg _
      have h2 : rexp 1 * (∫ x in a..b, |f x|) ≤ rexp (∫ x in a..b, |f x|) := by
        have h3 := add_one_le_exp ((∫ x in a..b, |f x|) - 1)
        have h4 : rexp (∫ x in a..b, |f x|) = rexp 1 * rexp ((∫ x in a..b, |f x|) - 1) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h4]
        exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos 1).le
      refine le_trans ?_ h2
      have := mul_nonneg (exp_pos (1 : ℝ)).le h0
      nlinarith
  · rw [ite_eq_right h1.ne']
    constructor
    · intro h
      have h2 : rexp p / p ^ p * α ≤ 0 := nonpos_of_gt_one hab h1 fun f hf => by
        have h3 := h f (hF hf)
        obtain ⟨-, -, hpos⟩ := hf
        rwa [integral_abs_pos hab hpos, integral_abs_rpow_pos hab hpos] at h3
      by_contra hα
      rw [not_le] at hα
      exact absurd (mul_pos hk hα) (not_lt.2 h2)
    · intro h f _
      have h0 : 0 ≤ ∫ x in a..b, |f x| ^ p :=
        intervalIntegral.integral_nonneg hab.le fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
      have h2 : rexp p / p ^ p * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le h
      exact (mul_nonpos_of_nonpos_of_nonneg h2 h0).trans (exp_pos _).le

/-- The best possible constant of Problem 4.1 on the source's class. -/
theorem problem_4_1 {a b p : ℝ} (hab : a < b) (hp : 1 ≤ p) :
    IsGreatest (Admissible (Cont a b) a b p) (if p = 1 then 1 else 0) := by
  rw [admissible_eq hab hp _ ((posPoly_sub_posCont a b).trans (posCont_sub_cont a b))]
  exact isGreatest_Iic

/-! ### The integral analogue of (1.5) for every real exponent (Problem 1.2) -/

/-- Constants `β` with `β ∫ f^r ≤ exp ∫ f` on all of `F`. -/
def LeftAdm (F : Set (ℝ → ℝ)) (a b r : ℝ) : Set ℝ :=
  {β | ∀ f ∈ F, β * (∫ x in a..b, f x ^ r) ≤ rexp (∫ x in a..b, f x)}

open Classical in
/-- The best left constant: the source's constant for `0 ≤ r ≤ 1`, and `0` otherwise. -/
noncomputable def bestLeft (a b r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ 1 then rexp r / r ^ r * (b - a) ^ (r - 1) else 0

theorem left_const {F : Set (ℝ → ℝ)} {a b r β c : ℝ} (hF : PosPoly a b ⊆ F)
    (h : β ∈ LeftAdm F a b r) (hc : 0 < c) :
    β * ((b - a) * c ^ r) ≤ rexp ((b - a) * c) := by
  have h1 := h _ (hF (const_mem_posPoly a b hc))
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h1

theorem left_upper {a b r : ℝ} (hab : a < b) (hr0 : 0 < r) (hr1 : r ≤ 1) {f : ℝ → ℝ}
    (hf : f ∈ PosCont a b) :
    rexp r / r ^ r * (b - a) ^ (r - 1) * (∫ x in a..b, f x ^ r) ≤ rexp (∫ x in a..b, f x) := by
  obtain ⟨hcont, hpos⟩ := hf
  set L := b - a with hL
  have hL0 : 0 < L := sub_pos.2 hab
  set c := r / L with hc
  have hc0 : 0 < c := div_pos hr0 hL0
  have hpt : ∀ x ∈ Icc a b, f x ^ r ≤ c ^ r * (1 - r + L * f x) := by
    intro x hx
    have hx0 := hpos x hx
    have h1 := rpow_one_add_le_one_add_mul_self (s := f x / c - 1)
      (by have : 0 < f x / c := div_pos hx0 hc0
          linarith) hr0.le hr1
    rw [add_sub_cancel, Real.div_rpow hx0.le hc0.le,
      div_le_iff₀ (Real.rpow_pos_of_pos hc0 r)] at h1
    have h2 : 1 + r * (f x / c - 1) = 1 - r + L * f x := by
      rw [hc]; field_simp; ring
    rw [h2] at h1
    linarith
  have hfi : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hab.le]
  have hfr : IntervalIntegrable (fun x => f x ^ r) volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab.le]
    exact hcont.rpow_const fun x hx => Or.inl (hpos x hx).ne'
  have hlin : IntervalIntegrable (fun x => 1 - r + L * f x) volume a b :=
    intervalIntegrable_const.add (hfi.const_mul L)
  have h3 : (∫ x in a..b, f x ^ r) ≤ c ^ r * (L * (1 + ((∫ x in a..b, f x) - r))) := by
    refine (intervalIntegral.integral_mono_on hab.le hfr (hlin.const_mul _) hpt).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hfi.const_mul L),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, ← hL]
    ring
  set I := ∫ x in a..b, f x with hI
  have h4 : 1 + (I - r) ≤ rexp (I - r) := by linarith [add_one_le_exp (I - r)]
  have hcr : 0 < c ^ r := Real.rpow_pos_of_pos hc0 r
  have hk : 0 < rexp r / r ^ r * L ^ (r - 1) :=
    mul_pos (div_pos (exp_pos r) (Real.rpow_pos_of_pos hr0 r)) (Real.rpow_pos_of_pos hL0 _)
  calc rexp r / r ^ r * L ^ (r - 1) * (∫ x in a..b, f x ^ r)
      ≤ rexp r / r ^ r * L ^ (r - 1) * (c ^ r * (L * rexp (I - r))) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h4 hL0.le) hcr.le)) hk.le
    _ = rexp r * rexp (I - r) := by
        rw [hc, Real.div_rpow hr0.le hL0.le, Real.rpow_sub_one hL0.ne']
        have := (Real.rpow_pos_of_pos hr0 r).ne'
        have := (Real.rpow_pos_of_pos hL0 r).ne'
        field_simp
    _ = rexp I := by rw [← Real.exp_add]; congr 1; ring

/-- **Problem 1.2, left inequality, every real exponent.** On any class between the positive
polynomials and the positive continuous functions, `β ∫ f^r ≤ exp ∫ f` holds exactly for
`β ≤ bestLeft a b r`. -/
theorem left_analogue {a b : ℝ} (hab : a < b) (r : ℝ) (F : Set (ℝ → ℝ))
    (hF : PosPoly a b ⊆ F) (hF' : F ⊆ PosCont a b) :
    LeftAdm F a b r = Iic (bestLeft a b r) := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hint0 : ∀ f ∈ F, 0 ≤ ∫ x in a..b, f x ^ r := fun f hf =>
    intervalIntegral.integral_nonneg hab.le fun x hx =>
      Real.rpow_nonneg ((hF' hf).2 x hx).le _
  ext β
  rw [mem_Iic]
  constructor
  · intro h
    unfold bestLeft
    split_ifs with hr
    · rcases eq_or_lt_of_le hr.1 with h0 | h0
      · subst h0
        by_contra hβ
        rw [not_le, Real.exp_zero, Real.rpow_zero, div_one, one_mul, zero_sub, Real.rpow_neg_one,
          inv_lt_iff_one_lt_mul₀ hL] at hβ
        have hlog : 0 < Real.log (β * (b - a)) := Real.log_pos (by linarith)
        have h1 := left_const (c := Real.log (β * (b - a)) / (2 * (b - a))) hF h (by positivity)
        have h2 : (b - a) * (Real.log (β * (b - a)) / (2 * (b - a)))
            = Real.log (β * (b - a)) / 2 := by field_simp
        rw [Real.rpow_zero, mul_one, h2] at h1
        have h3 : rexp (Real.log (β * (b - a)) / 2) < rexp (Real.log (β * (b - a))) :=
          Real.exp_lt_exp.2 (by linarith)
        rw [Real.exp_log (by linarith)] at h3
        linarith
      · have hc : 0 < r / (b - a) := div_pos h0 hL
        have h1 := left_const hF h hc
        have hrr := Real.rpow_pos_of_pos h0 r
        have hLr := Real.rpow_pos_of_pos hL r
        have e1 : (b - a) * (r / (b - a)) = r := by field_simp
        have e2 : (b - a) * (r / (b - a)) ^ r = r ^ r / (b - a) ^ (r - 1) := by
          rw [Real.div_rpow h0.le hL.le, Real.rpow_sub_one hL.ne']; field_simp
        rw [e1, e2] at h1
        have hq : 0 < r ^ r / (b - a) ^ (r - 1) :=
          div_pos hrr (Real.rpow_pos_of_pos hL _)
        have h2 := (le_div_iff₀ hq).2 h1
        refine h2.trans_eq ?_
        have := (Real.rpow_pos_of_pos hL (r - 1)).ne'
        field_simp
    · rcases lt_or_ge r 0 with h0 | h0
      · by_contra hβ
        rw [not_le] at hβ
        set K := (rexp (b - a) + 1) / (β * (b - a)) with hK
        have hK0 : 0 < K := by positivity
        have hε0 : 0 < (K + 1) ^ (1 / r) := Real.rpow_pos_of_pos (by linarith) _
        have hε1 : (K + 1) ^ (1 / r) ≤ 1 :=
          (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (one_div_neg.2 h0)).le
        have h1 := left_const hF h hε0
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel h0.ne, Real.rpow_one] at h1
        have h2 : rexp ((b - a) * (K + 1) ^ (1 / r)) ≤ rexp (b - a) :=
          Real.exp_le_exp.2 (by nlinarith)
        have h3 : β * ((b - a) * K) = rexp (b - a) + 1 := by rw [hK]; field_simp
        have h4 : 0 < β * (b - a) := by positivity
        nlinarith
      · have hr1 : 1 < r := by
          by_contra h1
          exact hr ⟨h0, not_lt.1 h1⟩
        exact nonpos_of_gt_one hab hr1 fun f hf => h f (hF hf)
  · intro hβ f hf
    refine (mul_le_mul_of_nonneg_right hβ (hint0 f hf)).trans ?_
    unfold bestLeft
    split_ifs with hr
    · rcases eq_or_lt_of_le hr.1 with h0 | h0
      · subst h0
        have hI : 0 ≤ ∫ x in a..b, f x :=
          intervalIntegral.integral_nonneg hab.le fun x hx => ((hF' hf).2 x hx).le
        simp only [Real.rpow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
          Real.exp_zero, div_one, one_mul, zero_sub, Real.rpow_neg_one]
        rw [inv_mul_cancel₀ hL.ne']
        exact Real.one_le_exp hI
      · exact left_upper hab h0 hr.2 (hF' hf)
    · rw [zero_mul]; exact (exp_pos _).le

/-- A positive left constant exists exactly for exponents in `[0, 1]`. -/
theorem exists_pos_left_iff {a b : ℝ} (hab : a < b) (r : ℝ) :
    (∃ β ∈ LeftAdm (PosCont a b) a b r, 0 < β) ↔ 0 ≤ r ∧ r ≤ 1 := by
  rw [left_analogue hab r _ (posPoly_sub_posCont a b) subset_rfl]
  have hL : 0 < b - a := sub_pos.2 hab
  unfold bestLeft
  constructor
  · rintro ⟨β, hβ, h0⟩
    by_contra hr
    rw [ite_eq_right hr, mem_Iic] at hβ
    exact absurd h0 (not_lt.2 hβ)
  · intro hr
    rw [ite_eq_left hr]
    refine ⟨_, mem_Iic.2 le_rfl, mul_pos (div_pos (exp_pos r) ?_) (Real.rpow_pos_of_pos hL _)⟩
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · rw [← h0, Real.rpow_zero]; exact one_pos
    · exact Real.rpow_pos_of_pos h0 r

/-- **Problem 1.2, right inequality.** For no exponent `r` and no finite `μ` does
`exp ∫ f ≤ μ ∫ f^r` hold, even for positive polynomials only. -/
theorem right_analogue {a b : ℝ} (hab : a < b) (r μ : ℝ) :
    ¬ ∀ f ∈ PosPoly a b, rexp (∫ x in a..b, f x) ≤ μ * ∫ x in a..b, f x ^ r := by
  intro h
  have hL : 0 < b - a := sub_pos.2 hab
  obtain ⟨t, ht, ht0⟩ := (((tendsto_exp_mul_div_rpow_atTop r (b - a) hL).eventually_gt_atTop
    (μ * (b - a))).and (eventually_gt_atTop 0)).exists
  have h1 := h _ (const_mem_posPoly a b ht0)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos ht0 r)] at ht
  linarith

/-! ### The sharpness claim of Halim and Senouci (2019), Theorem 3.18, fails for all `m < M` -/

/-- The class of Halim and Senouci's Theorem 3.18. -/
def HSClass (a b p m M : ℝ) : Set (ℝ → ℝ) :=
  {f | ContinuousOn f (Icc a b) ∧ ∀ x ∈ Icc a b, 0 ≤ f x ∧ m ≤ f x ^ p ∧ f x ^ p ≤ M}

theorem hsClass_nonempty (a b : ℝ) {p m M : ℝ} (hp : 1 < p) (hm : 0 < m) (hmM : m ≤ M) :
    (HSClass a b p m M).Nonempty :=
  ⟨fun _ => m ^ (1 / p), continuousOn_const, fun _ _ => by
    have h : (m ^ (1 / p)) ^ p = m := by
      rw [← Real.rpow_mul hm.le, one_div_mul_cancel (by linarith), Real.rpow_one]
    exact ⟨(Real.rpow_pos_of_pos hm _).le, h.ge, h.le.trans hmM⟩⟩

theorem rpow_le_exp {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    rexp p / p ^ p * (t ^ p * rexp (-t)) ≤ 1 := by
  have h1 : t / p ≤ rexp (t / p - 1) := by linarith [add_one_le_exp (t / p - 1)]
  have h2 := Real.rpow_le_rpow (div_pos ht hp).le h1 hp.le
  rw [← Real.exp_mul, Real.div_rpow ht.le hp.le] at h2
  have h3 : (t / p - 1) * p = t - p := by field_simp
  rw [h3] at h2
  calc rexp p / p ^ p * (t ^ p * rexp (-t)) = t ^ p / p ^ p * (rexp p * rexp (-t)) := by ring
    _ ≤ rexp (t - p) * (rexp p * rexp (-t)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show t - p + (p + -t) = 0 by ring, Real.exp_zero]

/-- The constant `(b-a)^(1-p) (M/m)^(1-1/p)`, stated there to be best, can be lowered for
every `p > 1` and all `0 < m < M`. -/
theorem halim_senouci_not_best {a b p m M : ℝ} (hab : a < b) (hp : 1 < p) (hm : 0 < m)
    (hmM : m < M) :
    ∃ α' < (b - a) ^ (1 - p) * (M / m) ^ (1 - 1 / p), ∀ f ∈ HSClass a b p m M,
      (∫ x in a..b, f x ^ p) ≤ α' * (p ^ p / rexp p) * rexp (∫ x in a..b, f x) := by
  have hM : 0 < M := hm.trans hmM
  have hp0 : 0 < p := by linarith
  set L := b - a with hL
  have hL0 : 0 < L := sub_pos.2 hab
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 < A ∧ A ^ p = m := ⟨m ^ (1 / p), Real.rpow_pos_of_pos hm _, by
    rw [← Real.rpow_mul hm.le, one_div_mul_cancel hp0.ne', Real.rpow_one]⟩
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ B ^ p = M := ⟨M ^ (1 / p), Real.rpow_pos_of_pos hM _, by
    rw [← Real.rpow_mul hM.le, one_div_mul_cancel hp0.ne', Real.rpow_one]⟩
  have hAB : A < B := by
    rw [← hA, ← hB] at hmM
    exact (Real.rpow_lt_rpow_iff hA0.le hB0.le hp0).1 hmM
  have hBA : 0 < B - A := sub_pos.2 hAB
  set G : ℝ → ℝ := fun I => ((B * L - I) * m + (I - A * L) * M) / (B - A) with hG
  have hALBL : A * L < B * L := mul_lt_mul_of_pos_right hAB hL0
  obtain ⟨I0, hI0, hmax⟩ := (isCompact_Icc (a := A * L) (b := B * L)).exists_isMaxOn
    ⟨A * L, le_rfl, hALBL.le⟩
    (f := fun I => G I * rexp (-I)) (by simp only [hG]; fun_prop)
  refine ⟨G I0 * rexp (-I0) * (rexp p / p ^ p), ?_, ?_⟩
  · have hI : 0 < I0 := (mul_pos hA0 hL0).trans_le hI0.1
    set u := A ^ (p - 1) with hu
    set v := B ^ (p - 1) with hv
    have hu0 : 0 < u := Real.rpow_pos_of_pos hA0 _
    have hv0 : 0 < v := Real.rpow_pos_of_pos hB0 _
    have huv : u < v := Real.rpow_lt_rpow hA0.le hAB (by linarith)
    have hmu : m = u * A := by rw [← hA, hu, Real.rpow_sub_one hA0.ne']; field_simp
    have hMv : M = v * B := by rw [← hB, hv, Real.rpow_sub_one hB0.ne']; field_simp
    have hc : (M / m) ^ (1 - 1 / p) = v / u := by
      rw [← hA, ← hB, ← Real.div_rpow hB0.le hA0.le, ← Real.rpow_mul (div_pos hB0 hA0).le,
        show p * (1 - 1 / p) = p - 1 by field_simp, Real.div_rpow hB0.le hA0.le]
    have hstep1 : v * I0 - G I0 = A * (B * L - I0) * (v - u) / (B - A) := by
      simp only [hG]; rw [hmu, hMv]; field_simp; ring
    set w := (I0 / L) ^ (p - 1) with hw
    have hAI : A ≤ I0 / L := (le_div_iff₀ hL0).2 hI0.1
    have huw : u ≤ w := Real.rpow_le_rpow hA0.le hAI (by linarith)
    have hIp : L ^ (1 - p) * I0 ^ p = w * I0 := by
      rw [hw, Real.div_rpow hI.le hL0.le, Real.rpow_sub_one hI.ne',
        show (1 - p) = -(p - 1) by ring, Real.rpow_neg hL0.le]
      have := (Real.rpow_pos_of_pos hL0 (p - 1)).ne'
      field_simp
    have key : G I0 < L ^ (1 - p) * (v / u) * I0 ^ p := by
      have h1 : L ^ (1 - p) * (v / u) * I0 ^ p = v / u * (w * I0) := by rw [← hIp]; ring
      rw [h1]
      have h2 : v * I0 ≤ v / u * (w * I0) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hu0]
        have := mul_le_mul_of_nonneg_left huw (mul_pos hv0 hI).le
        linarith
      rcases lt_or_eq_of_le hI0.2 with hlt | heq
      · have : 0 < A * (B * L - I0) * (v - u) / (B - A) :=
          div_pos (mul_pos (mul_pos hA0 (by linarith)) (by linarith)) hBA
        linarith
      · have hlt : u < w := by
          refine Real.rpow_lt_rpow hA0.le ?_ (by linarith)
          rw [lt_div_iff₀ hL0, heq]; exact hALBL
        have h3 : G I0 = v * I0 := by
          have : v * I0 - G I0 = 0 := by rw [hstep1, heq]; simp
          linarith
        rw [h3, div_mul_eq_mul_div, lt_div_iff₀ hu0]
        have := mul_lt_mul_of_pos_left hlt (mul_pos hv0 hI)
        linarith
    rw [hc]
    have hk : 0 < rexp (-I0) * (rexp p / p ^ p) :=
      mul_pos (exp_pos _) (div_pos (exp_pos p) (Real.rpow_pos_of_pos hp0 p))
    have hC : 0 < L ^ (1 - p) * (v / u) :=
      mul_pos (Real.rpow_pos_of_pos hL0 _) (div_pos hv0 hu0)
    calc G I0 * rexp (-I0) * (rexp p / p ^ p) = G I0 * (rexp (-I0) * (rexp p / p ^ p)) := by ring
      _ < L ^ (1 - p) * (v / u) * I0 ^ p * (rexp (-I0) * (rexp p / p ^ p)) :=
          mul_lt_mul_of_pos_right key hk
      _ = L ^ (1 - p) * (v / u) * (rexp p / p ^ p * (I0 ^ p * rexp (-I0))) := by ring
      _ ≤ L ^ (1 - p) * (v / u) * 1 :=
          mul_le_mul_of_nonneg_left (rpow_le_exp hp0 hI) hC.le
      _ = L ^ (1 - p) * (v / u) := mul_one _
  · rintro f ⟨hcont, hf⟩
    have hfA : ∀ x ∈ Icc a b, A ≤ f x := fun x hx =>
      (Real.rpow_le_rpow_iff hA0.le (hf x hx).1 hp0).1 (hA.trans_le (hf x hx).2.1)
    have hfB : ∀ x ∈ Icc a b, f x ≤ B := fun x hx =>
      (Real.rpow_le_rpow_iff (hf x hx).1 hB0.le hp0).1 ((hf x hx).2.2.trans_eq hB.symm)
    have hpt : ∀ x ∈ Icc a b, f x ^ p ≤ (B * m - A * M) / (B - A) + (M - m) / (B - A) * f x := by
      intro x hx
      have hcx := (convexOn_rpow hp.le).2 (mem_Ici.2 hA0.le) (mem_Ici.2 hB0.le)
        (show 0 ≤ (B - f x) / (B - A) from div_nonneg (by linarith [hfB x hx]) hBA.le)
        (show 0 ≤ (f x - A) / (B - A) from div_nonneg (by linarith [hfA x hx]) hBA.le)
        (by field_simp; ring)
      simp only [smul_eq_mul] at hcx
      rw [hA, hB, show (B - f x) / (B - A) * A + (f x - A) / (B - A) * B = f x by
        field_simp; ring] at hcx
      refine hcx.trans_eq ?_
      field_simp
      ring
    have hfi : IntervalIntegrable f volume a b := by
      apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hab.le]
    have hfr : IntervalIntegrable (fun x => f x ^ p) volume a b := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab.le]
      exact hcont.rpow_const fun x _ => Or.inr hp0.le
    have hle : (∫ x in a..b, f x ^ p) ≤ G (∫ x in a..b, f x) := by
      refine (intervalIntegral.integral_mono_on hab.le hfr
        (intervalIntegrable_const.add (hfi.const_mul _)) hpt).trans_eq ?_
      rw [intervalIntegral.integral_add intervalIntegrable_const (hfi.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, ← hL]
      simp only [hG]
      field_simp
      ring
    have hI1 : A * L ≤ ∫ x in a..b, f x := by
      have h := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hfi hfA
      rw [intervalIntegral.integral_const, smul_eq_mul, ← hL] at h
      linarith
    have hI2 : (∫ x in a..b, f x) ≤ B * L := by
      have h := intervalIntegral.integral_mono_on hab.le hfi intervalIntegrable_const hfB
      rw [intervalIntegral.integral_const, smul_eq_mul, ← hL] at h
      linarith
    set I := ∫ x in a..b, f x with hIdef
    have hmx : G I * rexp (-I) ≤ G I0 * rexp (-I0) := hmax ⟨hI1, hI2⟩
    refine hle.trans ?_
    have e1 : G I0 * rexp (-I0) * (rexp p / p ^ p) * (p ^ p / rexp p) * rexp I
        = G I0 * rexp (-I0) * rexp I := by
      have := (Real.rpow_pos_of_pos hp0 p).ne'
      field_simp
    rw [e1]
    calc G I = G I * rexp (-I) * rexp I := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hmx (exp_pos I).le

/-- Every `PosPoly` class is nonempty, so `admissible_eq` and `left_analogue` are not vacuous. -/
theorem posPoly_nonempty (a b : ℝ) : (PosPoly a b).Nonempty :=
  ⟨_, const_mem_posPoly a b one_pos⟩

end QiIntegral
