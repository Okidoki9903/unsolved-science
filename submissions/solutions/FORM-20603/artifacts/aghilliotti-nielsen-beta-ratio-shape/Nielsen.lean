import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Filter Set
open scoped Topology
namespace Nielsen
noncomputable section

def w (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹
def f (t : ℝ) : ℝ := t / (1 + Real.exp t)

def kernel (n : ℕ) (x t : ℝ) : ℝ := t^n * Real.exp (-(x*t))
def moment (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), kernel n x t * g t

def beta := moment w 0

theorem kernel_cont (n : ℕ) (x : ℝ) : Continuous (kernel n x) := by
  unfold kernel
  fun_prop

theorem w_cont : Continuous w := by
  unfold w
  apply Continuous.inv₀ (f := fun t : ℝ => 1 + Real.exp (-t)) (by fun_prop)
  intro t
  positivity

theorem f_cont : Continuous f := by
  unfold f
  apply Continuous.div (f := id) (g := fun t : ℝ => 1 + Real.exp t) continuous_id (by fun_prop)
  intro t
  positivity

theorem w_pos (t : ℝ) : 0 < w t := by unfold w; positivity

theorem w_le (t : ℝ) : w t ≤ 1 := by
  unfold w
  rw [inv_le_one₀ (by positivity)]
  have := Real.exp_pos (-t)
  linarith

theorem f_pos {t : ℝ} (_ht : 0 < t) : 0 < f t := by unfold f; positivity

theorem f_le {t : ℝ} (_ht : 0 ≤ t) : f t ≤ 1 := by
  unfold f
  rw [div_le_one (by positivity)]
  have := Real.add_one_le_exp t
  linarith

theorem kernel_pos (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < kernel n x t := by unfold kernel; positivity

theorem kernel_integrable (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (kernel n x) (Ioi (0:ℝ)) := by
  change IntegrableOn (fun t => t^n * Real.exp (-(x*t))) (Ioi (0:ℝ))
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n:ℝ)) (p := 1) (b := x) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)) (by norm_num) hx)

theorem moment_integrable {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ}
    (hB : ∀ t > 0, |g t| ≤ B) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => kernel n x t * g t) (Ioi (0:ℝ)) := by
  apply (kernel_integrable n hx |>.const_mul B).mono'
  · exact ((kernel_cont n x).mul hg).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_pos n x ht'), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB t ht') (kernel_pos n x ht').le

theorem moment_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ}
    (hB : ∀ t > 0, |g t| ≤ B) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (moment g n) (-(moment g (n+1) x)) x := by
  let G := fun y t => kernel n y t * g t
  let G' := fun y t => -(kernel (n+1) y t * g t)
  have hG (y : ℝ) : Continuous (G y) := (kernel_cont n y).mul hg
  have hG' (y : ℝ) : Continuous (G' y) := ((kernel_cont (n+1) y).mul hg).neg
  have hx2 : 0 < x/2 := by positivity
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ y ∈ Ioi (x/2), ‖G' y t‖ ≤ B * kernel (n+1) (x/2) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y hy
    have ht' : 0 < t := ht
    have hy' : x/2 < y := hy
    have hk : kernel (n+1) y t ≤ kernel (n+1) (x/2) t := by
      unfold kernel
      gcongr
    simp only [G', norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_pos (n+1) y ht')]
    rw [mul_comm B]
    have : 0 ≤ B := le_trans (abs_nonneg _) (hB t ht')
    exact mul_le_mul hk (hB t ht') (abs_nonneg _) (kernel_pos (n+1) (x/2) ht').le
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ y ∈ Ioi (x/2), HasDerivAt (G · t) (G' y t) y := by
    filter_upwards [] with t
    intro y _
    have hE := (((hasDerivAt_id y).mul_const t).neg.exp.const_mul (t^n)).mul_const (g t)
    change HasDerivAt (fun z => t^n * Real.exp (-(z*t)) * g t) (G' y t) y
    convert hE using 1
    · rfl
    · change -(kernel (n+1) y t * g t) =
        t^n * (Real.exp (-(y*t)) * -(1*t)) * g t
      unfold kernel
      simp only [pow_succ, one_mul]
      ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (by linarith : x/2 < x))
    (Eventually.of_forall fun y => (hG y).aestronglyMeasurable)
    (moment_integrable hg hB n hx)
    (hG' x).aestronglyMeasurable hbound
    ((kernel_integrable (n+1) hx2).const_mul B) hdiff
  unfold moment
  simpa only [G, G', integral_neg] using h.2

theorem beta_derivatives (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n beta x = (-1:ℝ)^n * moment w n x := by
  induction n generalizing x with
  | zero => simp [beta]
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have ht : iteratedDeriv n beta =ᶠ[𝓝 x] fun z => (-1:ℝ)^n * moment w n z := by
        filter_upwards [Ioi_mem_nhds hx] with z hz using ih hz
      have hm := moment_hasDerivAt w_cont (B := 1)
        (fun t _ => by rw [abs_of_pos (w_pos t)]; exact w_le t) n hx
      rw [ht.deriv_eq, (hm.const_mul _).deriv, pow_succ]
      ring

def m (n : ℕ) := moment w n
def j (n : ℕ) := moment (fun t => w t * f t) n
def gap (n : ℕ) (x : ℝ) := j n x / m n x

theorem w_bound (t : ℝ) (_ : 0 < t) : |w t| ≤ 1 := by
  rw [abs_of_pos (w_pos t)]
  exact w_le t

theorem wf_bound (t : ℝ) (ht : 0 < t) : |w t * f t| ≤ 1 := by
  rw [abs_of_pos (mul_pos (w_pos t) (f_pos ht))]
  exact (mul_le_of_le_one_left (f_pos ht).le (w_le t)).trans (f_le ht.le)

theorem w_deriv (t : ℝ) : HasDerivAt w (w t / (1 + Real.exp t)) t := by
  have h := (((hasDerivAt_id t).neg.exp).const_add 1).inv
    (by dsimp; positivity : 1 + Real.exp (-t) ≠ 0)
  convert h using 1
  · rfl
  · change w t / (1 + Real.exp t) =
      -(Real.exp (-t) * (-1)) / (1 + Real.exp (-t))^2
    unfold w
    rw [Real.exp_neg]
    have hp := Real.exp_pos t
    field_simp
    ring

theorem kernel_succ (n : ℕ) (x t : ℝ) : kernel (n+1) x t = kernel n x t * t := by
  unfold kernel
  rw [pow_succ]
  ring

theorem kernel_hasDerivAt (n : ℕ) (x t : ℝ) :
    HasDerivAt (kernel (n+1) x)
      ((n+1:ℝ) * kernel n x t - x * kernel (n+1) x t) t := by
  have hp := hasDerivAt_pow (n+1) t
  have he := (((hasDerivAt_id t).const_mul x).neg.exp)
  unfold kernel
  convert hp.mul he using 1
  · rfl
  · change _ = (↑(n+1:ℕ) * t^(n+1-1)) * Real.exp (-(x*t)) +
      t^(n+1) * (Real.exp (-(x*t)) * -(x*1))
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring

theorem gap_identity (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x * m (n+1) x = (n+1:ℝ) * m n x + j n x := by
  have hw := moment_integrable w_cont w_bound
  have hj := moment_integrable (w_cont.mul f_cont) wf_bound n hx
  let U := kernel (n+1) x
  let Ud := fun t => (n+1:ℝ) * kernel n x t - x * U t
  let Wd := fun t => w t / (1 + Real.exp t)
  have heq (t : ℝ) : U t * Wd t = kernel n x t * (w t * f t) := by
    dsimp [U, Wd]
    rw [kernel_succ]
    unfold f
    ring
  have heq' (t : ℝ) : Ud t * w t =
      (n+1:ℝ) * (kernel n x t * w t) - x * (U t * w t) := by
    dsimp [Ud]
    ring
  have huvw : IntegrableOn (U * Wd) (Ioi (0:ℝ)) := by
    simpa only [Pi.mul_def, heq] using hj
  have hudw : IntegrableOn (Ud * w) (Ioi (0:ℝ)) := by
    change IntegrableOn (fun t => Ud t * w t) (Ioi (0:ℝ))
    simp only [heq', U]
    exact ((hw n hx).const_mul (n+1:ℝ)).sub ((hw (n+1) hx).const_mul x)
  have hzero : Tendsto (U * w) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (U * w) := (kernel_cont (n+1) x).mul w_cont
    have h := hc.continuousAt.continuousWithinAt (s := Ioi (0:ℝ)) (x := (0:ℝ))
    simpa [ContinuousWithinAt, U, kernel] using h
  have htop : Tendsto (U * w) atTop (𝓝 0) := by
    have hu : Tendsto U atTop (𝓝 0) := by
      change Tendsto (fun t => t^(n+1) * Real.exp (-(x*t))) atTop (𝓝 0)
      simpa only [Real.rpow_natCast, neg_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(n+1:ℕ)) x hx
    apply squeeze_zero' _ _ hu
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact (mul_pos (kernel_pos (n+1) x ht) (w_pos t)).le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact mul_le_of_le_one_right (kernel_pos (n+1) x ht).le (w_le t)
  have hb := integral_Ioi_mul_deriv_eq_deriv_mul
    (a := (0:ℝ)) (fun t _ => kernel_hasDerivAt n x t) (fun t _ => w_deriv t)
    huvw hudw hzero htop
  change (∫ t in Ioi (0:ℝ), U t * Wd t) =
    (0:ℝ) - 0 - ∫ t in Ioi (0:ℝ), Ud t * w t at hb
  simp only [heq, heq', sub_self, zero_sub, U] at hb
  rw [integral_sub ((hw n hx).const_mul (n+1:ℝ)) ((hw (n+1) hx).const_mul x),
    integral_const_mul, integral_const_mul] at hb
  unfold j m moment
  linarith

theorem set_integral_pos {g : ℝ → ℝ} (hg : Continuous g)
    (hgi : IntegrableOn g (Ioi (0:ℝ))) (hn : ∀ t > 0, 0 ≤ g t)
    {t : ℝ} (ht : 0 < t) (hp : 0 < g t) :
    0 < ∫ u in Ioi (0:ℝ), g u := by
  have hae : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hn u hu
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae hgi]
  have ho : IsOpen (Function.support g ∩ Ioi (0:ℝ)) :=
    (isOpen_ne_fun hg continuous_const).inter isOpen_Ioi
  have hm : t ∈ Function.support g ∩ Ioi (0:ℝ) := ⟨hp.ne', ht⟩
  exact ho.measure_pos volume ⟨t, hm⟩

theorem m_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < m n x := by
  unfold m moment
  refine set_integral_pos ((kernel_cont n x).mul w_cont)
    (moment_integrable w_cont w_bound n hx)
    (fun t ht => (mul_pos (kernel_pos n x ht) (w_pos t)).le) zero_lt_one ?_
  exact mul_pos (kernel_pos n x zero_lt_one) (w_pos 1)

theorem j_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < j n x := by
  unfold j moment
  refine set_integral_pos ((kernel_cont n x).mul (w_cont.mul f_cont))
    (moment_integrable (w_cont.mul f_cont) wf_bound n hx)
    (fun t ht => (mul_pos (kernel_pos n x ht) (mul_pos (w_pos t) (f_pos ht))).le)
    zero_lt_one ?_
  exact mul_pos (kernel_pos n x zero_lt_one) (mul_pos (w_pos 1) (f_pos zero_lt_one))

theorem gap_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < gap n x :=
  div_pos (j_pos n hx) (m_pos n hx)

def gamma (n : ℕ) (x : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), kernel n x t

theorem gamma_formula (n : ℕ) {x : ℝ} (hx : 0 < x) :
    gamma n x = n.factorial / x^(n+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (↑(n+1:ℕ):ℝ))
    (by positivity) hx
  rw [show (↑(n+1:ℕ):ℝ) - 1 = (n:ℝ) by push_cast; ring] at h
  have hg : Real.Gamma (↑(n+1:ℕ):ℝ) = n.factorial := by
    push_cast
    exact Real.Gamma_nat_eq_factorial n
  rw [hg] at h
  simp only [Real.rpow_natCast, one_div_pow] at h
  unfold gamma
  change (∫ t in Ioi (0:ℝ), t^n * Real.exp (-(x*t))) = _
  rw [mul_comm, mul_one_div] at h
  exact h

theorem w_half {t : ℝ} (ht : 0 < t) : (1/2:ℝ) ≤ w t := by
  unfold w
  have hp := Real.exp_pos (-t)
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)

theorem gamma_le_m (n : ℕ) {x : ℝ} (hx : 0 < x) : gamma n x / 2 ≤ m n x := by
  have h := integral_mono_ae
    ((kernel_integrable n hx).const_mul (1/2:ℝ))
    (moment_integrable w_cont w_bound n hx) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      calc
        (1/2:ℝ) * kernel n x t = kernel n x t * (1/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (w_half ht) (kernel_pos n x ht).le)
  rw [integral_const_mul] at h
  unfold gamma m moment
  linarith

theorem j_le_gamma (n : ℕ) {x : ℝ} (hx : 0 < x) (shift : Bool) :
    j n x ≤ gamma (n+1) (x + if shift then 1 else 0) := by
  have hx' : 0 < x + if shift then 1 else 0 := by cases shift <;> simp <;> linarith
  apply integral_mono_ae (moment_integrable (w_cont.mul f_cont) wf_bound n hx)
    (kernel_integrable (n+1) hx')
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hwf : w t * f t ≤ f t := mul_le_of_le_one_left (f_pos ht).le (w_le t)
  calc
    kernel n x t * (w t * f t) ≤ kernel n x t * f t :=
      mul_le_mul_of_nonneg_left hwf (kernel_pos n x ht).le
    _ ≤ kernel (n+1) (x + if shift then 1 else 0) t := by
      cases shift
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, kernel_succ]
        apply mul_le_mul_of_nonneg_left _ (kernel_pos n x ht).le
        unfold f
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg ht.le (Real.exp_pos t).le]
      · simp only [↓reduceIte, kernel_succ]
        have he : kernel n (x+1) t = kernel n x t * Real.exp (-t) := by
          unfold kernel
          rw [show -((x+1)*t) = -(x*t) + -t by ring, Real.exp_add, mul_assoc]
        rw [he, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (kernel_pos n x ht).le
        unfold f
        rw [Real.exp_neg, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left ht.le (Real.exp_pos _) (by linarith)

theorem gap_le_gamma (n : ℕ) {x : ℝ} (hx : 0 < x) (shift : Bool) :
    gap n x ≤ 2 * gamma (n+1) (x + if shift then 1 else 0) / gamma n x := by
  have hg : 0 < gamma n x := by rw [gamma_formula n hx]; positivity
  have hj := j_le_gamma n hx shift
  have hm := gamma_le_m n hx
  unfold gap
  calc
    j n x / m n x ≤ j n x / (gamma n x / 2) :=
      div_le_div_of_nonneg_left (j_pos n hx).le (by positivity) hm
    _ ≤ gamma (n+1) (x + if shift then 1 else 0) / (gamma n x / 2) :=
      div_le_div_of_nonneg_right hj (by positivity)
    _ = _ := by ring

theorem gap_bound_large (n : ℕ) {x : ℝ} (hx : 0 < x) :
    gap n x ≤ 2 * (n+1:ℝ) / x := by
  refine (gap_le_gamma n hx false).trans_eq ?_
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [gamma_formula (n+1) hx, gamma_formula n hx, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, pow_succ x (n+1)]
  have hnf : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem gap_bound_small (n : ℕ) {x : ℝ} (hx : 0 < x) :
    gap n x ≤ 2 * (n+1:ℝ) * x := by
  have hx' : 0 < x+1 := by positivity
  have h := gap_le_gamma n hx true
  simp only [↓reduceIte] at h
  rw [gamma_formula (n+1) hx', gamma_formula n hx, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ] at h
  refine h.trans ?_
  have hnf : (n.factorial:ℝ) ≠ 0 := by positivity
  have he : 2 * ((n+1:ℝ) * n.factorial / (x+1)^(n+1+1)) /
      (n.factorial / x^(n+1)) = 2 * (n+1) * x * (x^n / (x+1)^(n+1+1)) := by
    rw [pow_succ x n]
    field_simp
  rw [he]
  apply mul_le_of_le_one_right (by positivity)
  apply (div_le_one (by positivity)).2
  calc
    x^n ≤ (x+1)^n := pow_le_pow_left₀ hx.le (by linarith) _
    _ ≤ (x+1)^(n+1+1) := pow_le_pow_right₀ (by linarith) (by omega)

def sourceRatio (n : ℕ) (x : ℝ) :=
  x * iteratedDeriv (n+1) beta x / iteratedDeriv n beta x

theorem source_ratio_gap (n : ℕ) {x : ℝ} (hx : 0 < x) :
    sourceRatio n x = -(n+1:ℝ) - gap n x := by
  unfold sourceRatio gap
  rw [beta_derivatives (n+1) hx, beta_derivatives n hx, pow_succ]
  change x * ((-1:ℝ)^n * -1 * m (n+1) x) / ((-1:ℝ)^n * m n x) = _
  have hm := (m_pos n hx).ne'
  have hp : (-1:ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  linear_combination -gap_identity n hx

/-- Full answer to Nantomah's Problem 1 for every derivative order. -/
theorem open_problem_one (n : ℕ) :
    ¬ MonotoneOn (sourceRatio n) (Ioi (0:ℝ)) ∧
    ¬ AntitoneOn (sourceRatio n) (Ioi (0:ℝ)) := by
  let q := gap n 1
  let c : ℝ := 2 * (n+1)
  have hq : 0 < q := gap_pos n zero_lt_one
  have hc : 0 < c := by dsimp [c]; positivity
  let a := min (1/2:ℝ) (q/(2*c))
  let b := max (2:ℝ) (2*c/q)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have hb₂ : 2 ≤ b := le_max_left _ _
  have hb : 0 < b := by linarith
  have ha₁ : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hb₁ : 1 < b := by linarith
  have hag : gap n a < q := by
    refine (gap_bound_small n ha).trans_lt ?_
    change c * a < q
    calc
      c * a ≤ c * (q/(2*c)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
      _ = q/2 := by field_simp
      _ < q := by linarith
  have hbg : gap n b < q := by
    refine (gap_bound_large n hb).trans_lt ?_
    change c / b < q
    rw [div_lt_iff₀ hb]
    have h := (div_le_iff₀ hq).1 (le_max_right (2:ℝ) (2*c/q))
    nlinarith
  constructor
  · intro hm
    have hh := hm (show a ∈ Ioi (0:ℝ) from ha) (show 1 ∈ Ioi (0:ℝ) from (zero_lt_one : (0:ℝ) < 1)) ha₁.le
    rw [source_ratio_gap n ha, source_ratio_gap n zero_lt_one] at hh
    change gap n a < gap n 1 at hag
    linarith
  · intro hm
    have hh := hm (show 1 ∈ Ioi (0:ℝ) from (zero_lt_one : (0:ℝ) < 1)) (show b ∈ Ioi (0:ℝ) from hb) hb₁.le
    rw [source_ratio_gap n hb, source_ratio_gap n zero_lt_one] at hh
    change gap n b < gap n 1 at hbg
    linarith

end
end Nielsen
