import Mathlib

/-!
# Domains of convergence need not be ascending

Problem 2.4 of V. Berinde, Şt. Măruşter, I. A. Rus, *On an open problem regarding the spectral radius
of the derivatives of a function and of its iterates*, Creat. Math. Inform. 28 (2019), 33-39.

The answer is negative in every dimension (`CMI24.problem24_false`,
`CMI24.problem24_counterexample`).
-/

open scoped ENNReal NNReal Topology
open Filter Function

namespace CMI24

/-- The complexified Jacobian matrix of `f : ℝ^m → ℝ^m` at `x`. -/
noncomputable def jac {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  (LinearMap.toMatrix' (fderiv ℝ f x : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))).map (algebraMap ℝ ℂ)

/-- `ρ(df(x))`: the (complex) spectral radius of the differential of `f` at `x`. -/
noncomputable def rho {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (jac f x)

/-- The "domain of convergence" `C_k = {x ∈ Ω : ρ(df^k(x)) < 1}` of Berinde–Măruşter–Rus. -/
def domC {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) (Ω : Set (Fin m → ℝ)) (k : ℕ) :
    Set (Fin m → ℝ) :=
  {x ∈ Ω | rho (f^[k]) x < 1}

/-- `f` is a Picard operator on `Ω` with fixed point `p`. -/
def IsPicardOn {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) (Ω : Set (Fin m → ℝ)) (p : Fin m → ℝ) :
    Prop :=
  (∀ x ∈ Ω, f x = x ↔ x = p) ∧ ∀ x ∈ Ω, Tendsto (fun n => f^[n] x) atTop (𝓝 p)

/-! ### The one-dimensional map -/

noncomputable def q (x : ℝ) : ℝ := -(7 * x + 3 * x ^ 2 + x ^ 3 - 3 * x ^ 4) / 8

lemma q_zero : q 0 = 0 := by simp [q]
lemma q_one : q 1 = -1 := by norm_num [q]
lemma q_neg_one : q (-1) = 1 := by norm_num [q]

lemma q_hasDerivAt (x : ℝ) : HasDerivAt q (-(7 + 6 * x + 3 * x ^ 2 - 12 * x ^ 3) / 8) x := by
  have h := ((((hasDerivAt_id x).const_mul (7 : ℝ)).add (((hasDerivAt_id x).pow 2).const_mul
    (3 : ℝ))).add ((hasDerivAt_id x).pow 3)).sub (((hasDerivAt_id x).pow 4).const_mul (3 : ℝ))
  have h2 := (h.neg).div_const 8
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp; ring
  · exact Eventually.of_forall fun y => by simp [q]

lemma q_contDiff : ContDiff ℝ ⊤ q := by
  unfold q; fun_prop

/-- `q` maps `(0,1)` to `(-1,0)`. -/
lemma q_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : -1 < q x ∧ q x < 0 := by
  have e1 : q x = -(x * (7 + 3 * x + x ^ 2 + -3 * x ^ 3)) / 8 := by unfold q; ring
  have e2 : 1 + q x = (1 - x) * (8 + x - 2 * x ^ 2 - 3 * x ^ 3) / 8 := by unfold q; ring
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hx3 : x ^ 3 < 1 := by nlinarith [pow_pos h0 2]
  constructor
  · have : 0 < (1 - x) * (8 + x - 2 * x ^ 2 - 3 * x ^ 3) / 8 := by
      have : 0 < 1 - x := by linarith
      have : 0 < 8 + x - 2 * x ^ 2 - 3 * x ^ 3 := by linarith
      positivity
    linarith
  · have : 0 < x * (7 + 3 * x + x ^ 2 + -3 * x ^ 3) / 8 := by
      have : 0 < 7 + 3 * x + x ^ 2 + -3 * x ^ 3 := by nlinarith [pow_pos h0 2]
      positivity
    rw [e1]; linarith

/-- `q` maps `(-1,0)` to `(0,1)`. -/
lemma q_neg {x : ℝ} (h0 : -1 < x) (h1 : x < 0) : 0 < q x ∧ q x < 1 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = -y := ⟨-x, by ring⟩
  have hy0 : 0 < y := by linarith
  have hy1 : y < 1 := by linarith
  have e1 : q (-y) = y * (7 - 3 * y + y ^ 2 + 3 * y ^ 3) / 8 := by unfold q; ring
  have e2 : 1 - q (-y) = (1 - y) * (8 + y + 4 * y ^ 2 + 3 * y ^ 3) / 8 - 0 := by unfold q; ring
  constructor
  · have : 0 < 7 - 3 * y + y ^ 2 + 3 * y ^ 3 := by nlinarith [pow_pos hy0 2, pow_pos hy0 3]
    rw [e1]; positivity
  · have : 0 < (1 - y) * (8 + y + 4 * y ^ 2 + 3 * y ^ 3) / 8 := by
      have : 0 < 1 - y := by linarith
      positivity
    linarith

lemma qq_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    q (q x) ≤ x * (1 - (1 - x) ^ 2 / 5) := by
  have hy : 0 ≤ 1 - x := by linarith
  have key : x * (1 - (1 - x) ^ 2 / 5) - q (q x) = x * (1 - x) ^ 2 * (
      5632 * x ^ 0 * (1 - x) ^ 13
      + 143296 * x ^ 1 * (1 - x) ^ 12
      + 1390696 * x ^ 2 * (1 - x) ^ 11
      + 7623857 * x ^ 3 * (1 - x) ^ 10
      + 27374320 * x ^ 4 * (1 - x) ^ 9
      + 69090544 * x ^ 5 * (1 - x) ^ 8
      + 126940552 * x ^ 6 * (1 - x) ^ 7
      + 172172832 * x ^ 7 * (1 - x) ^ 6
      + 172122464 * x ^ 8 * (1 - x) ^ 5
      + 124790400 * x ^ 9 * (1 - x) ^ 4
      + 63428992 * x ^ 10 * (1 - x) ^ 3
      + 21268736 * x ^ 11 * (1 - x) ^ 2
      + 4194816 * x ^ 12 * (1 - x) ^ 1
      + 366592 * x ^ 13 * (1 - x) ^ 0) / 163840 := by
    unfold q; ring
  have : 0 ≤ x * (1 - x) ^ 2 * (
      5632 * x ^ 0 * (1 - x) ^ 13
      + 143296 * x ^ 1 * (1 - x) ^ 12
      + 1390696 * x ^ 2 * (1 - x) ^ 11
      + 7623857 * x ^ 3 * (1 - x) ^ 10
      + 27374320 * x ^ 4 * (1 - x) ^ 9
      + 69090544 * x ^ 5 * (1 - x) ^ 8
      + 126940552 * x ^ 6 * (1 - x) ^ 7
      + 172172832 * x ^ 7 * (1 - x) ^ 6
      + 172122464 * x ^ 8 * (1 - x) ^ 5
      + 124790400 * x ^ 9 * (1 - x) ^ 4
      + 63428992 * x ^ 10 * (1 - x) ^ 3
      + 21268736 * x ^ 11 * (1 - x) ^ 2
      + 4194816 * x ^ 12 * (1 - x) ^ 1
      + 366592 * x ^ 13 * (1 - x) ^ 0) / 163840 := by
    positivity
  linarith

lemma qq_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 ≤ q (q x) := by
  rcases h0.eq_or_lt with rfl | h0
  · simp [q_zero]
  · obtain ⟨a, b⟩ := q_pos h0 h1
    exact (q_neg a b).1.le

lemma abs_q_lt {x : ℝ} (h : |x| < 1) : |q x| < 1 := by
  rw [abs_lt] at h
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have := q_neg h.1 hx
    rw [abs_lt]; constructor <;> linarith
  · simp [q_zero]
  · have := q_pos hx h.2
    rw [abs_lt]; constructor <;> linarith

lemma abs_q_le {x : ℝ} (h : |x| < 1) : |q x| ≤ 2 * |x| := by
  have e : q x = x * (-(7 + 3 * x + x ^ 2 - 3 * x ^ 3) / 8) := by unfold q; ring
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
  rw [abs_lt] at h
  have h2 : x ^ 2 < 1 := by nlinarith
  have h2' : 0 ≤ x ^ 2 := sq_nonneg x
  have h3 : x ^ 3 < 1 := by nlinarith
  have h3' : -1 < x ^ 3 := by nlinarith
  rw [abs_le]; constructor <;> linarith

/-- Two steps of the orbit contract by a factor depending only on the starting point. -/
lemma orbit_even {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (j : ℕ) :
    0 ≤ q^[2 * j] y ∧ q^[2 * j] y ≤ y * (1 - (1 - y) ^ 2 / 5) ^ j ∧ q^[2 * j] y ≤ y := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    obtain ⟨a, b, c⟩ := ih
    have e : q^[2 * (j + 1)] y = q (q (q^[2 * j] y)) := by
      rw [show 2 * (j + 1) = (2 * j).succ.succ by omega, iterate_succ_apply', iterate_succ_apply']
    set z := q^[2 * j] y with hz
    have hz1 : z < 1 := lt_of_le_of_lt c h1
    have hq := qq_le a hz1.le
    have hr : 1 - (1 - z) ^ 2 / 5 ≤ 1 - (1 - y) ^ 2 / 5 := by nlinarith
    have hy' : 0 ≤ 1 - (1 - y) ^ 2 / 5 := by nlinarith
    rw [e]
    refine ⟨qq_nonneg a hz1, ?_, ?_⟩
    · calc q (q z) ≤ z * (1 - (1 - z) ^ 2 / 5) := hq
        _ ≤ z * (1 - (1 - y) ^ 2 / 5) := by gcongr
        _ ≤ (y * (1 - (1 - y) ^ 2 / 5) ^ j) * (1 - (1 - y) ^ 2 / 5) := by gcongr
        _ = y * (1 - (1 - y) ^ 2 / 5) ^ (j + 1) := by ring
    · have : z * (1 - (1 - z) ^ 2 / 5) ≤ z := by nlinarith [mul_nonneg a (sq_nonneg (1 - z))]
      linarith

lemma orbit_tendsto_nonneg {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    Tendsto (fun n => q^[n] y) atTop (𝓝 0) := by
  have hr0 : 0 ≤ 1 - (1 - y) ^ 2 / 5 := by nlinarith
  have hr1 : 1 - (1 - y) ^ 2 / 5 < 1 := by
    have : 0 < (1 - y) ^ 2 := by have : 0 < 1 - y := by linarith
                                 positivity
    linarith
  have hb : ∀ n, |q^[n] y| ≤ 2 * (1 - (1 - y) ^ 2 / 5) ^ (n / 2) := by
    intro n
    obtain ⟨a, b, c⟩ := orbit_even h0 h1 (n / 2)
    have hb' : q^[2 * (n / 2)] y ≤ (1 - (1 - y) ^ 2 / 5) ^ (n / 2) :=
      b.trans (mul_le_of_le_one_left (by positivity) h1.le)
    have hab : |q^[2 * (n / 2)] y| = q^[2 * (n / 2)] y := abs_of_nonneg a
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have e : 2 * (n / 2) = n := by omega
      rw [e] at hab hb'
      rw [hab]
      have : 0 ≤ (1 - (1 - y) ^ 2 / 5) ^ (n / 2) := by positivity
      linarith
    · have e : n = (2 * (n / 2)).succ := by omega
      have e2 : q^[n] y = q (q^[2 * (n / 2)] y) := by
        conv_lhs => rw [e]
        rw [iterate_succ_apply']
      rw [e2]
      refine (abs_q_le (by rw [hab]; linarith)).trans ?_
      rw [hab]; linarith
  have ht : Tendsto (fun n : ℕ => 2 * (1 - (1 - y) ^ 2 / 5) ^ (n / 2)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      (Nat.tendsto_div_const_atTop (two_ne_zero))
    simpa using h.const_mul 2
  exact squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hb n) ht

lemma orbit_tendsto {y : ℝ} (h : |y| < 1) : Tendsto (fun n => q^[n] y) atTop (𝓝 0) := by
  rw [abs_lt] at h
  rcases lt_or_ge y 0 with hy | hy
  · have hq := q_neg h.1 hy
    have := orbit_tendsto_nonneg hq.1.le hq.2
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simpa [iterate_succ_apply] using this
  · exact orbit_tendsto_nonneg hy h.2

lemma q_iter_contDiff (n : ℕ) : ContDiff ℝ ⊤ (q^[n]) := by
  induction n with
  | zero => simpa using contDiff_id
  | succ n ih => rw [iterate_succ']; exact q_contDiff.comp ih

lemma q_iter_diff (n : ℕ) : Differentiable ℝ (q^[n]) :=
  (q_iter_contDiff n).differentiable (by simp)

lemma qq_hasDerivAt_one : HasDerivAt (q^[2]) 1 1 := by
  have h1 := q_hasDerivAt 1
  have h2 := q_hasDerivAt (q 1)
  have h := h2.comp (1 : ℝ) h1
  have e : q^[2] = q ∘ q := rfl
  rw [e]
  refine h.congr_deriv ?_
  rw [q_one]; norm_num

lemma qq_one : q^[2] 1 = 1 := by simp [q_one, q_neg_one]

lemma iter_even_one (j : ℕ) : q^[2 * j] 1 = 1 := by
  rw [iterate_mul]; exact iterate_fixed qq_one j

lemma iter_even_deriv_one (j : ℕ) : HasDerivAt (q^[2 * j]) 1 1 := by
  have := HasDerivAt.iterate _ qq_hasDerivAt_one qq_one j
  rw [iterate_mul]; simpa using this

lemma iter_odd_deriv_one (j : ℕ) : HasDerivAt (q^[2 * j + 1]) (-(1 / 2)) 1 := by
  have h := iter_even_deriv_one j
  have h2 := q_hasDerivAt (q^[2 * j] 1)
  have h3 := h2.comp (1 : ℝ) h
  rw [iterate_succ']
  refine h3.congr_deriv ?_
  rw [iter_even_one]; norm_num

/-- For every `j` there is a point of the basin at which `|(q^{2j+1})'| < 1 ≤ |(q^{2j+2})'|`. -/
lemma bad_point (j : ℕ) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ |deriv (q^[2 * j + 1]) t| < 1 ∧
    1 ≤ |deriv (q^[2 * (j + 1)]) t| := by
  have hcont : Continuous (deriv (q^[2 * j + 1])) :=
    (q_iter_contDiff _).continuous_deriv (by simp)
  have h1 : |deriv (q^[2 * j + 1]) 1| < 1 := by
    rw [(iter_odd_deriv_one j).deriv]; norm_num [abs_lt]
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), |deriv (q^[2 * j + 1]) t| < 1 :=
    (hcont.abs.tendsto 1).eventually (gt_mem_nhds h1)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set x : ℝ := max (1 / 2) (1 - δ / 2) with hx
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hx1 : x < 1 := max_lt (by norm_num) (by linarith)
  have hxδ : 1 - δ / 2 ≤ x := le_max_right _ _
  obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope (q^[2 * (j + 1)]) hx1
    (q_iter_diff _).continuous.continuousOn (q_iter_diff _).differentiableOn
  refine ⟨t, hx0.trans ht.1, ht.2, hball ?_, ?_⟩
  · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  · have hlt : q^[2 * (j + 1)] x ≤ x := (orbit_even hx0.le hx1 (j + 1)).2.2
    rw [hslope, iter_even_one]
    refine le_trans ?_ (le_abs_self _)
    rw [le_div_iff₀ (by linarith)]; linarith

/-! ### Diagonal maps of `ℝ^m` -/

/-- The diagonal (product) map `x ↦ (g i (x i))ᵢ`. -/
def diagMap {m : ℕ} (g : Fin m → ℝ → ℝ) : (Fin m → ℝ) → (Fin m → ℝ) := fun x i => g i (x i)

lemma diagMap_iterate {m : ℕ} (g : Fin m → ℝ → ℝ) (n : ℕ) :
    (diagMap g)^[n] = diagMap (fun i => (g i)^[n]) := by
  induction n with
  | zero => ext x i; simp [diagMap]
  | succ n ih => ext x i; rw [iterate_succ', ih]; simp [diagMap, iterate_succ_apply']

lemma diagMap_hasFDerivAt {m : ℕ} {g : Fin m → ℝ → ℝ} {c : Fin m → ℝ} {x : Fin m → ℝ}
    (h : ∀ i, HasDerivAt (g i) (c i) (x i)) :
    HasFDerivAt (diagMap g)
      (ContinuousLinearMap.pi fun i => c i • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin m => ℝ) i) x := by
  rw [hasFDerivAt_pi']
  intro i
  have := (h i).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) i x)
  have e1 : (fun x => diagMap g x i) = g i ∘ fun f : Fin m → ℝ => f i := rfl
  rw [e1]
  refine this.congr_fderiv ?_
  ext v
  simp

lemma spectrum_diag {m : ℕ} (c : Fin m → ℂ) :
    spectrum ℂ (Matrix.diagonal c) = Set.range c := by
  ext r
  rw [spectrum.mem_iff, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_sub,
    Matrix.isUnit_diagonal, Pi.isUnit_iff]
  simp [sub_eq_zero, eq_comm]

lemma rho_diagMap {m : ℕ} {g : Fin m → ℝ → ℝ} {c : Fin m → ℝ} {x : Fin m → ℝ}
    (h : ∀ i, HasDerivAt (g i) (c i) (x i)) :
    rho (diagMap g) x = ⨆ i, (‖c i‖₊ : ℝ≥0∞) := by
  have hj : jac (diagMap g) x = Matrix.diagonal (fun i => ((c i : ℝ) : ℂ)) := by
    unfold jac
    rw [(diagMap_hasFDerivAt h).fderiv]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [LinearMap.toMatrix'_apply]
    · simp [LinearMap.toMatrix'_apply, hij]
  unfold rho
  rw [spectralRadius_eq_of_unital, hj, spectrum_diag, iSup_range]
  simp

lemma rho_diagMap_lt {m : ℕ} {g : Fin m → ℝ → ℝ} {c : Fin m → ℝ} {x : Fin m → ℝ}
    (h : ∀ i, HasDerivAt (g i) (c i) (x i)) :
    rho (diagMap g) x < 1 ↔ ∀ i, |c i| < 1 := by
  rw [rho_diagMap h]
  have key : ∀ i, (‖c i‖₊ : ℝ≥0∞) < 1 ↔ |c i| < 1 := by
    intro i
    rw [ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe]; simp
  constructor
  · intro hlt i
    exact (key i).1 (lt_of_le_of_lt (le_iSup (fun i => (‖c i‖₊ : ℝ≥0∞)) i) hlt)
  · intro hall
    rcases isEmpty_or_nonempty (Fin m) with he | hne
    · simp
    · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => (‖c i‖₊ : ℝ≥0∞))
      rw [← hi]; exact (key i).2 (hall i)

/-! ### The counterexample in every dimension -/

/-- Component maps: the quartic `q` in coordinate `0`, the halving map in the others. -/
noncomputable def comp (m : ℕ) : Fin (m + 1) → ℝ → ℝ :=
  fun i => if i = 0 then q else fun y => y / 2

/-- The counterexample on `ℝ^(m+1)`. -/
noncomputable def F (m : ℕ) : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := diagMap (comp m)

/-- The domain `Ω = {x : |x 0| < 1}`. -/
def Om (m : ℕ) : Set (Fin (m + 1) → ℝ) := {x | |x 0| < 1}

lemma half_iterate (n : ℕ) : (fun y : ℝ => y / 2)^[n] = fun y => y / 2 ^ n := by
  induction n with
  | zero => ext y; simp
  | succ n ih => ext y; rw [iterate_succ', ih]; simp [pow_succ]; ring

lemma comp_iter_hasDerivAt (m n : ℕ) (i : Fin (m + 1)) (y : ℝ) :
    HasDerivAt ((comp m i)^[n]) (if i = 0 then deriv (q^[n]) y else 1 / 2 ^ n) y := by
  by_cases hi : i = 0
  · simp only [comp, hi, ite_true]
    exact (q_iter_diff n y).hasDerivAt
  · simp only [comp, hi, ite_false]
    rw [half_iterate]
    simpa using (hasDerivAt_id y).div_const ((2 : ℝ) ^ n)

lemma rho_F_lt (m n : ℕ) (x : Fin (m + 1) → ℝ) :
    rho ((F m)^[n + 1]) x < 1 ↔ |deriv (q^[n + 1]) (x 0)| < 1 := by
  unfold F
  rw [diagMap_iterate, rho_diagMap_lt (fun i => comp_iter_hasDerivAt m (n + 1) i (x i))]
  constructor
  · intro h; simpa using h 0
  · intro h i
    by_cases hi : i = 0
    · subst hi; simpa using h
    · simp only [hi, ite_false]
      rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]
      exact one_lt_pow₀ (by norm_num) (by omega)

lemma deriv_q_iter_zero (n : ℕ) : deriv (q^[n]) 0 = (-(7 / 8)) ^ n := by
  have h0 : HasDerivAt q (-(7 / 8)) 0 := by
    refine (q_hasDerivAt 0).congr_deriv ?_; norm_num
  exact (HasDerivAt.iterate _ h0 q_zero n).deriv

lemma rho_F_zero (m n : ℕ) : rho ((F m)^[n]) 0 = (((7 / 8 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
  unfold F
  rw [diagMap_iterate, rho_diagMap (fun i => comp_iter_hasDerivAt m n i ((0 : Fin (m + 1) → ℝ) i))]
  have h78 : ‖(-(7 / 8) : ℝ) ^ n‖₊ = (7 / 8 : ℝ≥0) ^ n := by
    rw [nnNorm_pow, nnNorm_neg]
    congr 1
    ext; simp
  apply le_antisymm
  · refine iSup_le fun i => ?_
    by_cases hi : i = 0
    · simp only [hi, ite_true, Pi.zero_apply, deriv_q_iter_zero, h78, le_refl]
    · simp only [hi, ite_false]
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      simp only [coe_nnNorm, Real.norm_eq_abs, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat]
      rw [abs_of_nonneg (by positivity), one_div, ← inv_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
  · refine le_trans ?_ (le_iSup _ 0)
    simp only [ite_true, Pi.zero_apply, deriv_q_iter_zero, h78, le_refl]

lemma cdapply (m : ℕ) (i : Fin (m + 1)) : ContDiff ℝ ⊤ (fun x : Fin (m + 1) → ℝ => x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) i).contDiff

lemma F_contDiff (m : ℕ) : ContDiff ℝ ⊤ (F m) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = 0
  · have : (fun x : Fin (m + 1) → ℝ => F m x i) = fun x => q (x i) := by
      ext x; simp [F, diagMap, comp, hi]
    rw [this]; exact q_contDiff.comp (cdapply m i)
  · have : (fun x : Fin (m + 1) → ℝ => F m x i) = fun x => x i / 2 := by
      ext x; simp [F, diagMap, comp, hi]
    rw [this]; exact (cdapply m i).div_const 2

lemma Om_isOpen (m : ℕ) : IsOpen (Om m) :=
  isOpen_lt (continuous_apply 0).abs continuous_const

lemma Om_convex (m : ℕ) : Convex ℝ (Om m) := by
  intro x hx y hy a b ha hb hab
  have hx' : |x 0| < 1 := hx
  have hy' : |y 0| < 1 := hy
  show |a * x 0 + b * y 0| < 1
  have h1 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases ha.eq_or_lt with h0 | h0
  · have : b = 1 := by linarith
    rw [← h0, this] at h1 ⊢; linarith
  · have h2 : a * |x 0| < a * 1 := mul_lt_mul_of_pos_left hx' h0
    have h3 : b * |y 0| ≤ b * 1 := mul_le_mul_of_nonneg_left hy'.le hb
    linarith

lemma F_mapsTo (m : ℕ) : Set.MapsTo (F m) (Om m) (Om m) := by
  intro x hx
  simp only [Om, Set.mem_ofPred_eq, F, diagMap, comp, ite_true] at *
  exact abs_q_lt hx

lemma F_zero (m : ℕ) : F m 0 = 0 := by
  ext i
  by_cases hi : i = 0
  · simp [F, diagMap, comp, hi, q_zero]
  · simp [F, diagMap, comp, hi]

lemma F_tendsto (m : ℕ) {x : Fin (m + 1) → ℝ} (hx : x ∈ Om m) :
    Tendsto (fun n => (F m)^[n] x) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have e : ∀ n, (F m)^[n] x i = (comp m i)^[n] (x i) := by
    intro n; unfold F; rw [diagMap_iterate]; rfl
  simp only [e, Pi.zero_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [comp, ite_true]
    exact orbit_tendsto hx
  · simp only [comp, hi, ite_false, half_iterate]
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h2 := h.const_mul (x i)
    simpa [div_eq_mul_inv] using h2

lemma F_picard (m : ℕ) : IsPicardOn (F m) (Om m) 0 := by
  refine ⟨fun x hx => ⟨fun h => ?_, fun h => by rw [h]; exact F_zero m⟩, fun x hx => F_tendsto m hx⟩
  have h1 := F_tendsto m hx
  have h2 : (fun n => (F m)^[n] x) = fun _ => x := by
    ext n : 1; exact iterate_fixed h n
  rw [h2] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- **Problem 2.4 of Berinde–Măruşter–Rus (2019).**  For every `m ≥ 1`, every open `Ω ⊆ ℝ^m`, every
`C¹` self-map `f` of `Ω` and every fixed point `p ∈ Ω`: if the sequence `(ρ(df^k(p)))_{k ≥ 1}` is
strictly decreasing then the domains of convergence are ascending from some `k₀` on. -/
def Problem24 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (Ω : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → (Fin m → ℝ)) (p : Fin m → ℝ),
    IsOpen Ω → ContDiffOn ℝ 1 f Ω → Set.MapsTo f Ω Ω → p ∈ Ω → f p = p →
    StrictAnti (fun k : ℕ => rho (f^[k + 1]) p) →
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k ≥ k₀, domC f Ω (k - 1) ⊆ domC f Ω k

/-- **Negative answer, in every dimension and in a strong form.**  In every `ℝ^(m+1)` there are an
open convex `Ω`, a smooth (indeed polynomial) self-map `F` of `Ω` and a fixed point `0 ∈ Ω` which
is the unique fixed point and attracts all of `Ω` (so `F` is a Picard operator on `Ω`), with
`ρ(dF^k(0)) = (7/8)^k` strictly decreasing, and nevertheless `C_k ⊄ C_{k+1}` for every odd `k`. -/
theorem problem24_counterexample (m : ℕ) :
    IsOpen (Om m) ∧ Convex ℝ (Om m) ∧ ContDiff ℝ ⊤ (F m) ∧ Set.MapsTo (F m) (Om m) (Om m) ∧
    (0 : Fin (m + 1) → ℝ) ∈ Om m ∧ F m 0 = 0 ∧ IsPicardOn (F m) (Om m) 0 ∧
    StrictAnti (fun k : ℕ => rho ((F m)^[k + 1]) 0) ∧
    ∀ j : ℕ, ¬ domC (F m) (Om m) (2 * j + 1) ⊆ domC (F m) (Om m) (2 * j + 2) := by
  refine ⟨Om_isOpen m, Om_convex m, F_contDiff m, F_mapsTo m, by simp [Om], F_zero m,
    F_picard m, ?_, ?_⟩
  · refine strictAnti_nat_of_succ_lt fun k => ?_
    simp only [rho_F_zero]
    rw [ENNReal.coe_lt_coe]
    refine pow_lt_pow_right_of_lt_one₀ (by norm_num) ?_ (by omega)
    rw [← NNReal.coe_lt_coe]; norm_num
  · intro j hsub
    obtain ⟨t, ht0, ht1, hlt, hge⟩ := bad_point j
    have hx : (fun i : Fin (m + 1) => if i = 0 then t else 0) ∈ domC (F m) (Om m) (2 * j + 1) := by
      refine ⟨?_, ?_⟩
      · simp only [Om, Set.mem_ofPred_eq, ite_true]
        rw [abs_of_pos ht0]; exact ht1
      · rw [rho_F_lt]; simpa using hlt
    have h2 := (hsub hx).2
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, rho_F_lt] at h2
    simp only [ite_true] at h2
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring] at hge
    linarith

/-- **Problem 2.4 has a negative answer.** -/
theorem problem24_false : ¬ Problem24 := by
  intro h
  obtain ⟨ho, -, hs, hm, h0, hf, -, ha, hbad⟩ := problem24_counterexample 0
  obtain ⟨k₀, hk, hall⟩ := h 1 le_rfl (Om 0) (F 0) 0 ho
    ((hs.of_le (by simp)).contDiffOn) hm h0 hf ha
  have := hall (2 * k₀ + 2) (by omega)
  exact hbad k₀ (by simpa using this)

end CMI24
