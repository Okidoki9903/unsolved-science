import Mathlib

/-!
# The fastest Chen-Mortici sequence towards the Euler-Mascheroni constant

Chen and Mortici (2011) asked: for a given positive integer `s`, find the constants `a_i`
(`i = 0, 1, …, s`) such that `∑_{k ≤ n} 1/k - log (n + ∑_{i ≤ s} a_i n^{-i})` is the fastest sequence
which would converge to `γ`. Yang (J. Math. Anal. Appl. 396 (2012), 689-693) answered the question.

This file makes the question precise and proves that it is well posed for every `s`: there is exactly
one choice of constants that is faster than every other choice (`existsUnique_fastest`), and its error
is `O(n^{-(s+2)})` (`fastest_error`), while every other choice has error at least of the order
`n^{-(s+1)}` (`other_error`).
-/

open Filter Topology Asymptotics

namespace ChenMortici

local notation "γ" => Real.eulerMascheroniConstant

/-! ## The question -/

/-- The sequence of Chen and Mortici with constants `a_0, …, a_s`. -/
noncomputable def seq (s : ℕ) (a : Fin (s + 1) → ℝ) (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log (n + ∑ i : Fin (s + 1), a i * ((n : ℝ)⁻¹) ^ (i : ℕ))

/-- The constants `a` give the fastest sequence: it converges to `γ`, and faster than the sequence of
any other choice of constants. -/
def IsFastest (s : ℕ) (a : Fin (s + 1) → ℝ) : Prop :=
  Tendsto (seq s a) atTop (𝓝 γ) ∧
    ∀ b, b ≠ a → (fun n => seq s a n - γ) =o[atTop] fun n => seq s b n - γ

/-! ## Polynomials and Taylor expansions at `0` -/

/-- The polynomial `∑_{i < k} c_i x^i`. -/
def poly (c : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range k, c i * x ^ i

theorem poly_succ (c : ℕ → ℝ) (k : ℕ) (x : ℝ) : poly c (k + 1) x = poly c k x + c k * x ^ k :=
  Finset.sum_range_succ _ _

theorem poly_succ' (c : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    poly c (k + 1) x = c 0 + x * poly (fun i => c (i + 1)) k x := by
  simp only [poly, Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem continuous_poly (c : ℕ → ℝ) (k : ℕ) : Continuous (poly c k) := by
  unfold poly
  fun_prop

theorem poly_zero (c : ℕ → ℝ) (k : ℕ) : poly c (k + 1) 0 = c 0 := by
  rw [poly_succ']; ring

theorem taylor {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ c : ℕ → ℝ, c 0 = f 0 ∧ HasDerivAt f (c 1) 0 ∧
      ∀ k, (fun x => f x - poly c k x) =O[𝓝 0] fun x => x ^ k := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨p.coeff, hp.coeff_zero 1, hp.hasDerivAt, fun k => ?_⟩
  have h := hp.isBigO_sub_partialSum_pow k
  simp only [zero_add, ← norm_pow] at h
  refine (isBigO_norm_right.mp h).congr_left fun x => ?_
  simp only [FormalMultilinearSeries.partialSum, poly]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]

/-- A nonzero polynomial of degree at most `k` is at least of the order `x^k` at `0`. -/
theorem pow_isBigO_poly (k : ℕ) : ∀ d : ℕ → ℝ, (∃ i, i ≤ k ∧ d i ≠ 0) →
    (fun x : ℝ => x ^ k) =O[𝓝[>] 0] poly d (k + 1) := by
  have const : ∀ (k : ℕ) (d : ℕ → ℝ), d 0 ≠ 0 →
      (fun x : ℝ => x ^ k) =O[𝓝[>] 0] poly d (k + 1) := by
    intro k d hd
    have h1 : Tendsto (poly d (k + 1)) (𝓝[>] 0) (𝓝 (d 0)) := by
      have := ((continuous_poly d (k + 1)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [poly_zero] at this
    have h2 : Tendsto (fun x : ℝ => x ^ k * (poly d (k + 1) x)⁻¹) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) ^ k * (d 0)⁻¹)) :=
      (((continuous_pow k).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul (h1.inv₀ hd)
    have h3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), poly d (k + 1) x ≠ 0 := h1.eventually_ne hd
    refine isBigO_of_div_tendsto_nhds ?_ ((0 : ℝ) ^ k * (d 0)⁻¹) ?_
    · filter_upwards [h3] with x hx h0
      exact absurd h0 hx
    · exact h2.congr fun x => by simp [div_eq_mul_inv]
  induction k with
  | zero =>
    rintro d ⟨i, hi, hd⟩
    obtain rfl : i = 0 := by omega
    exact const 0 d hd
  | succ k ih =>
    rintro d ⟨i, hi, hd⟩
    by_cases h0 : d 0 = 0
    · have hi0 : i ≠ 0 := by rintro rfl; exact hd h0
      have h1 := ih (fun j => d (j + 1)) ⟨i - 1, by omega, by
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)]; exact hd⟩
      refine ((isBigO_refl (fun x : ℝ => x) _).mul h1).congr (fun x => by ring) fun x => ?_
      rw [poly_succ' d (k + 1), h0, zero_add]
    · exact const _ _ h0

theorem not_pow_isBigO (k : ℕ) : ¬ (fun x : ℝ => x ^ k) =O[𝓝[>] 0] fun x : ℝ => x ^ (k + 1) := by
  intro h
  have h1 : (fun x : ℝ => x ^ (k + 1)) =o[𝓝[>] 0] fun x : ℝ => x ^ k :=
    (isLittleO_pow_pow (Nat.lt_succ_self k)).mono nhdsWithin_le_nhds
  refine isLittleO_irrefl ?_ (h.trans_isLittleO h1)
  refine Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  have hne : x ^ k ≠ 0 := (pow_pos hx0 k).ne'
  simpa using hne

theorem poly_coeff_zero {d : ℕ → ℝ} {k : ℕ}
    (h : poly d (k + 1) =O[𝓝[>] 0] fun x : ℝ => x ^ (k + 1)) : ∀ i, i ≤ k → d i = 0 := by
  intro i hi
  by_contra hd
  exact not_pow_isBigO k ((pow_isBigO_poly k d ⟨i, hi, hd⟩).trans h)

/-! ## The difference equation -/

/-- The increment of `harmonic n - log n`, as a function of `x = 1/n`. -/
noncomputable def g (x : ℝ) : ℝ := Real.log (1 + x) - x / (1 + x)

theorem analyticAt_one_add : AnalyticAt ℝ (fun x : ℝ => 1 + x) 0 := by fun_prop

theorem one_add_zero_ne : (1 : ℝ) + 0 ≠ 0 := by norm_num

theorem analyticAt_shift : AnalyticAt ℝ (fun x : ℝ => x / (1 + x)) 0 :=
  analyticAt_id.div analyticAt_one_add one_add_zero_ne

theorem analyticAt_g : AnalyticAt ℝ g 0 := by
  have h : AnalyticAt ℝ (fun x : ℝ => Real.log (1 + x)) 0 :=
    analyticAt_one_add.log (by norm_num)
  exact h.sub analyticAt_shift

theorem g_isBigO : g =O[𝓝[>] 0] fun x : ℝ => x ^ 2 := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  have h1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
    linarith
  have h2 : x / (1 + x) ≤ Real.log (1 + x) := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + x)
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  have h3 : x - x / (1 + x) ≤ x ^ 2 := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
    nlinarith [pow_pos hx0 3]
  change ‖Real.log (1 + x) - x / (1 + x)‖ ≤ 1 * ‖x ^ 2‖
  rw [Real.norm_of_nonneg (sub_nonneg.mpr h2), Real.norm_of_nonneg (by positivity), one_mul]
  linarith

theorem pow_diff (j : ℕ) :
    (fun x : ℝ => x ^ j - (x / (1 + x)) ^ j - j * x ^ (j + 1)) =O[𝓝[>] 0]
      fun x : ℝ => x ^ (j + 2) := by
  have hφ : AnalyticAt ℝ (fun x : ℝ => 1 - ((1 + x)⁻¹) ^ j) 0 :=
    analyticAt_const.sub ((analyticAt_one_add.inv one_add_zero_ne).pow j)
  obtain ⟨c, hc0, hc1, hc⟩ := taylor hφ
  have hd : HasDerivAt (fun x : ℝ => 1 - ((1 + x)⁻¹) ^ j) j 0 := by
    have h1 : HasDerivAt (fun x : ℝ => (1 + x)⁻¹) (-1) 0 := by
      have h0 : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := (hasDerivAt_id 0).const_add 1
      exact (h0.inv one_add_zero_ne).congr_deriv (by norm_num)
    have h2 := (h1.pow j).const_sub 1
    refine h2.congr_deriv ?_
    simp
  have e1 : c 1 = j := hc1.unique hd
  have e0 : c 0 = 0 := by rw [hc0]; simp
  have h := ((isBigO_refl (fun x : ℝ => x ^ j) (𝓝 0)).mul (hc 2)).mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine (h.congr' ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [poly, Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, div_eq_mul_inv, mul_pow]
    ring
  · exact Eventually.of_forall fun x => by ring

theorem exists_primitive (m : ℕ) : ∃ P : ℝ → ℝ, AnalyticAt ℝ P 0 ∧ P 0 = 0 ∧
    (fun x => P x - P (x / (1 + x)) - g x) =O[𝓝[>] 0] fun x : ℝ => x ^ (m + 2) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0, analyticAt_const, rfl, ?_⟩
    simpa using g_isBigO.neg_left
  | succ m ih =>
    obtain ⟨P, hP, hP0, hPO⟩ := ih
    have hcomp : AnalyticAt ℝ (fun x : ℝ => P (x / (1 + x))) 0 :=
      hP.comp_of_eq' analyticAt_shift (by simp)
    obtain ⟨c, -, -, hc⟩ := taylor ((hP.sub hcomp).sub analyticAt_g)
    have hl : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
    have h2 : poly c (m + 1 + 1) =O[𝓝[>] 0] fun x : ℝ => x ^ (m + 1 + 1) := by
      have := hPO.sub ((hc (m + 2)).mono hl)
      refine this.congr_left fun x => ?_
      simp only [Pi.sub_apply]
      ring
    have hz := poly_coeff_zero h2
    have hpoly : ∀ x, poly c (m + 3) x = c (m + 2) * x ^ (m + 2) := by
      intro x
      rw [show m + 3 = m + 2 + 1 from rfl, poly_succ]
      have : poly c (m + 2) x = 0 := Finset.sum_eq_zero fun i hi => by
        rw [hz i (by have := Finset.mem_range.mp hi; omega), zero_mul]
      rw [this, zero_add]
    have hj : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmon : AnalyticAt ℝ (fun x : ℝ => c (m + 2) / ((m + 1 : ℕ) : ℝ) * x ^ (m + 1)) 0 := by
      fun_prop
    refine ⟨fun x => P x - c (m + 2) / ((m + 1 : ℕ) : ℝ) * x ^ (m + 1), hP.sub hmon,
      by simp [hP0], ?_⟩
    have h3 := ((hc (m + 3)).mono hl).sub
      ((pow_diff (m + 1)).const_mul_left (c (m + 2) / ((m + 1 : ℕ) : ℝ)))
    refine h3.congr_left fun x => ?_
    rw [hpoly]
    simp only [Pi.sub_apply]
    have : c (m + 2) / ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * x ^ (m + 1 + 1)) =
        c (m + 2) * x ^ (m + 2) := by
      field_simp
    linear_combination this

/-- Telescoping. -/
theorem telescope (r : ℕ → ℝ) (m : ℕ) (hr : Tendsto r atTop (𝓝 0))
    (h : (fun n => r n - r (n + 1)) =O[atTop] fun n : ℕ => ((n : ℝ)⁻¹) ^ (m + 2)) :
    r =O[atTop] fun n : ℕ => ((n : ℝ)⁻¹) ^ (m + 1) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC.bound
  set b : ℕ → ℝ := fun n => ((n : ℝ)⁻¹) ^ (m + 1) with hb
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (m + 1)
    simpa [hb] using this
  have hdiff : ∀ n : ℕ, 1 ≤ n → ((n : ℝ)⁻¹) ^ (m + 2) ≤ 2 * (b n - b (n + 1)) := by
    intro n hn
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set y := (n : ℝ)⁻¹ with hy
    set z := ((n + 1 : ℕ) : ℝ)⁻¹ with hz
    have hy0 : 0 < y := by positivity
    have hz0 : 0 < z := by positivity
    have hzy : z ≤ y := inv_anti₀ (by positivity) (by push_cast; linarith)
    have hyz : y - z = y * z := by
      rw [hy, hz]
      push_cast
      field_simp
      ring
    have hhalf : y ≤ 2 * z := by
      rw [hy, hz, inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      push_cast
      linarith
    have h1 : z ^ m ≤ y ^ m := pow_le_pow_left₀ hz0.le hzy m
    have h2 : b n - b (n + 1) = y ^ m * y - z ^ m * z := by simp only [hb, pow_succ, hy, hz]
    rw [h2]
    have h3 : y ^ m * y - y ^ m * z ≤ y ^ m * y - z ^ m * z := by
      have := mul_le_mul_of_nonneg_right h1 hz0.le
      linarith
    have h4 : y ^ m * y - y ^ m * z = y ^ m * (y * z) := by rw [← hyz]; ring
    have h5 : y ^ (m + 2) ≤ 2 * (y ^ m * (y * z)) := by
      have h6 : y * y ≤ y * (2 * z) := mul_le_mul_of_nonneg_left hhalf hy0.le
      have h7 := mul_le_mul_of_nonneg_left h6 (pow_nonneg hy0.le m)
      calc y ^ (m + 2) = y ^ m * (y * y) := by ring
        _ ≤ y ^ m * (y * (2 * z)) := h7
        _ = 2 * (y ^ m * (y * z)) := by ring
    linarith
  have key : ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) →
      (∀ n, N + 1 ≤ n → e n - e (n + 1) ≤ C * ((n : ℝ)⁻¹) ^ (m + 2)) →
      ∀ n, N + 1 ≤ n → e n ≤ 2 * C * b n := by
    intro e he hstep n hn
    have hmono : Monotone fun k => e (n + k) - 2 * C * b (n + k) := monotone_nat_of_le_succ fun k => by
      have h1 := hstep (n + k) (by omega)
      have h2 := mul_le_mul_of_nonneg_left (hdiff (n + k) (by omega)) hC0.le
      rw [show n + (k + 1) = n + k + 1 by ring]
      linarith
    have hlim : Tendsto (fun k => e (n + k) - 2 * C * b (n + k)) atTop (𝓝 0) := by
      have := (he.sub (hb0.const_mul (2 * C))).comp (tendsto_add_atTop_nat n)
      simpa [Function.comp_def, add_comm] using this
    have := hmono.ge_of_tendsto hlim 0
    simp only [add_zero] at this
    linarith
  have hstep : ∀ n, N + 1 ≤ n → |r n - r (n + 1)| ≤ C * ((n : ℝ)⁻¹) ^ (m + 2) := by
    intro n hn
    have := hN n (by omega)
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at this
  refine IsBigO.of_bound (2 * C) (eventually_atTop.mpr ⟨N + 1, fun n hn => ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le]
  constructor
  · have := key (fun n => -r n) (by simpa using hr.neg) (fun n hn => by
      have := (abs_le.mp (hstep n hn)).1
      linarith) n hn
    simp only [hb] at this
    linarith
  · exact key r hr (fun n hn => (abs_le.mp (hstep n hn)).2) n hn

/-! ## The expansion of `exp (harmonic n - γ) / n` -/

/-- `harmonic n - log n - γ`. -/
noncomputable def err (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log n - γ

theorem err_tendsto : Tendsto err atTop (𝓝 0) := by
  have := Real.tendsto_harmonic_sub_log.sub_const γ
  rw [sub_self] at this
  exact this

theorem tendsto_inv_pos : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop

theorem shift_inv {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ / (1 + (n : ℝ)⁻¹) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  field_simp

theorem err_sub {n : ℕ} (hn : 1 ≤ n) : err n - err (n + 1) = g ((n : ℝ)⁻¹) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : Real.log (1 + (n : ℝ)⁻¹) = Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp
  rw [g, shift_inv hn, h2, err, err, harmonic_succ]
  push_cast
  ring

theorem exp_expansion (m : ℕ) : ∃ c : ℕ → ℝ, c 0 = 1 ∧
    (fun n : ℕ => Real.exp (err n) - poly c (m + 1) ((n : ℝ)⁻¹)) =O[atTop]
      fun n : ℕ => ((n : ℝ)⁻¹) ^ (m + 1) := by
  obtain ⟨P, hP, hP0, hPO⟩ := exists_primitive m
  have hPlim : Tendsto (fun n : ℕ => P ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    have := hP.continuousAt.tendsto.comp (tendsto_inv_pos.mono_right nhdsWithin_le_nhds)
    rwa [hP0] at this
  set r : ℕ → ℝ := fun n => err n - P ((n : ℝ)⁻¹) with hr
  have hr0 : Tendsto r atTop (𝓝 0) := by simpa using err_tendsto.sub hPlim
  have hrO : r =O[atTop] fun n : ℕ => ((n : ℝ)⁻¹) ^ (m + 1) := by
    refine telescope r m hr0 ?_
    have h1 := (hPO.comp_tendsto tendsto_inv_pos).neg_left
    refine h1.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h2 := err_sub hn
    simp only [Function.comp, shift_inv hn, hr]
    linarith
  obtain ⟨c, hc0, -, hc⟩ := taylor hP.rexp
  refine ⟨c, by rw [hc0]; simp [hP0], ?_⟩
  have h1 : (fun n : ℕ => Real.exp (P ((n : ℝ)⁻¹)) - poly c (m + 1) ((n : ℝ)⁻¹)) =O[atTop]
      fun n : ℕ => ((n : ℝ)⁻¹) ^ (m + 1) :=
    (hc (m + 1)).comp_tendsto (tendsto_inv_pos.mono_right nhdsWithin_le_nhds)
  have h2 : (fun n : ℕ => Real.exp (r n) - 1) =O[atTop] fun n : ℕ => ((n : ℝ)⁻¹) ^ (m + 1) := by
    have h3 : (fun x : ℝ => Real.exp x - Real.exp 0) =O[𝓝 0] fun x : ℝ => x - 0 :=
      (Real.hasDerivAt_exp 0).isBigO_sub
    have h4 := (h3.comp_tendsto hr0)
    simp only [Function.comp_def, Real.exp_zero, sub_zero] at h4
    exact h4.trans hrO
  have h3 : (fun n : ℕ => Real.exp (P ((n : ℝ)⁻¹))) =O[atTop] fun _ : ℕ => (1 : ℝ) :=
    (Real.continuous_exp.tendsto 0 |>.comp hPlim).isBigO_one ℝ
  have h4 := (h3.mul h2).congr_right (g₂ := fun n : ℕ => ((n : ℝ)⁻¹) ^ (m + 1)) fun n => one_mul _
  refine (h1.add h4).congr_left fun n => ?_
  have : Real.exp (err n) = Real.exp (P ((n : ℝ)⁻¹)) * Real.exp (r n) := by
    rw [← Real.exp_add]; congr 1; simp [hr]
  rw [this]
  ring

/-! ## The answer -/

/-- Extension of the constants by zero. -/
def ext (s : ℕ) (a : Fin (s + 1) → ℝ) (i : ℕ) : ℝ := if h : i < s + 1 then a ⟨i, h⟩ else 0

theorem ext_coe {s : ℕ} (a : Fin (s + 1) → ℝ) (i : Fin (s + 1)) : ext s a i = a i := dif_pos i.2

/-- `1 + x ∑ a_i x^i`. -/
def W (s : ℕ) (a : Fin (s + 1) → ℝ) (x : ℝ) : ℝ := 1 + x * poly (ext s a) (s + 1) x

theorem sum_eq_poly (s : ℕ) (a : Fin (s + 1) → ℝ) (x : ℝ) :
    ∑ i : Fin (s + 1), a i * x ^ (i : ℕ) = poly (ext s a) (s + 1) x := by
  rw [poly, ← Fin.sum_univ_eq_sum_range (fun i => ext s a i * x ^ i)]
  exact Finset.sum_congr rfl fun i _ => by rw [ext_coe]

theorem W_tendsto (s : ℕ) (a : Fin (s + 1) → ℝ) :
    Tendsto (fun n : ℕ => W s a ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hc : Continuous (W s a) := by
    unfold W
    exact continuous_const.add (continuous_id.mul (continuous_poly _ _))
  have := (hc.tendsto 0).comp (tendsto_inv_pos.mono_right nhdsWithin_le_nhds)
  simpa [W, Function.comp_def] using this

theorem seq_sub (s : ℕ) (a : Fin (s + 1) → ℝ) :
    (fun n => seq s a n - γ) =ᶠ[atTop] fun n => err n - Real.log (W s a ((n : ℝ)⁻¹)) := by
  filter_upwards [eventually_ge_atTop 1,
    (W_tendsto s a).eventually (lt_mem_nhds (zero_lt_one))] with n hn hW
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) + ∑ i : Fin (s + 1), a i * ((n : ℝ)⁻¹) ^ (i : ℕ) = n * W s a ((n : ℝ)⁻¹) := by
    rw [sum_eq_poly, W, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [seq, h2, Real.log_mul (by positivity) hW.ne', err]
  ring

/-- `log` is bi-Lipschitz between `1/2` and `2`. -/
theorem log_bounds {u v : ℝ} (hu : 1 / 2 ≤ u) (hu2 : u ≤ 2) (hv : 1 / 2 ≤ v) (hv2 : v ≤ 2) :
    |Real.log u - Real.log v| ≤ 2 * |u - v| ∧ |u - v| ≤ 2 * |Real.log u - Real.log v| := by
  wlog h : v ≤ u generalizing u v
  · have := this hv hv2 hu hu2 (le_of_not_ge h)
    rwa [abs_sub_comm, abs_sub_comm v u] at this
  have hv0 : 0 < v := by linarith
  have hu0 : 0 < u := by linarith
  have hlog : Real.log v ≤ Real.log u := Real.log_le_log hv0 h
  rw [abs_of_nonneg (sub_nonneg.mpr hlog), abs_of_nonneg (sub_nonneg.mpr h),
    ← Real.log_div hu0.ne' hv0.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
  have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hu0 hv0)
  rw [inv_div] at h2
  have e1 : u / v - 1 = (u - v) / v := by field_simp
  have e2 : 1 - v / u = (u - v) / u := by field_simp
  rw [e1] at h1
  rw [e2] at h2
  constructor
  · refine h1.trans ?_
    rw [div_le_iff₀ hv0]
    nlinarith
  · rw [div_le_iff₀ hu0] at h2
    nlinarith [mul_nonneg (sub_nonneg.mpr hu2) ((sub_nonneg.mpr h).trans h2 |> fun _ =>
      (Real.log_nonneg ((one_le_div hv0).mpr h)))]

theorem ext_ne {s : ℕ} {a b : Fin (s + 1) → ℝ} (h : a ≠ b) :
    ∃ i, i ≤ s ∧ ext s a i - ext s b i ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine ⟨i, by omega, ?_⟩
  rw [ext_coe, ext_coe]
  exact sub_ne_zero.mpr hi

/-- Different constants give logarithms that differ at least by the order `n^{-(s+1)}`. -/
theorem log_sub_lower {s : ℕ} {a b : Fin (s + 1) → ℝ} (h : a ≠ b) :
    (fun n : ℕ => ((n : ℝ)⁻¹) ^ (s + 1)) =O[atTop]
      fun n : ℕ => Real.log (W s a ((n : ℝ)⁻¹)) - Real.log (W s b ((n : ℝ)⁻¹)) := by
  have h1 := ((isBigO_refl (fun x : ℝ => x) (𝓝[>] 0)).mul
    (pow_isBigO_poly s (fun i => ext s a i - ext s b i) (ext_ne h))).comp_tendsto tendsto_inv_pos
  have h2 : (fun n : ℕ => ((n : ℝ)⁻¹) ^ (s + 1)) =O[atTop]
      fun n : ℕ => W s a ((n : ℝ)⁻¹) - W s b ((n : ℝ)⁻¹) := by
    refine h1.congr (fun n => ?_) fun n => ?_
    · simp only [Function.comp]; ring
    · simp only [Function.comp, W, poly, sub_mul, Finset.sum_sub_distrib]; ring
  refine h2.trans (IsBigO.of_bound 2 ?_)
  have e1 : ∀ c, ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ W s c ((n : ℝ)⁻¹) ∧ W s c ((n : ℝ)⁻¹) ≤ 2 := fun c =>
    ((W_tendsto s c).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      ((W_tendsto s c).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))) |>.mono
        fun n hn => ⟨hn.1.le, hn.2.le⟩
  filter_upwards [e1 a, e1 b] with n ha hb
  exact (log_bounds ha.1 ha.2 hb.1 hb.2).2

theorem exists_good (s : ℕ) : ∃ a : Fin (s + 1) → ℝ,
    (fun n => seq s a n - γ) =O[atTop] fun n : ℕ => ((n : ℝ)⁻¹) ^ (s + 2) := by
  obtain ⟨c, hc0, hc⟩ := exp_expansion (s + 1)
  refine ⟨fun i => c (i + 1), ?_⟩
  set a : Fin (s + 1) → ℝ := fun i => c (i + 1) with ha
  have hW : ∀ x, W s a x = poly c (s + 1 + 1) x := by
    intro x
    rw [poly_succ', hc0, W]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    simp [ext, ha, this]
  refine (IsBigO.trans ?_ hc).congr' (seq_sub s a).symm (Eventually.of_forall fun _ => rfl)
  refine IsBigO.of_bound 2 ?_
  have he : Tendsto (fun n => Real.exp (err n)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp err_tendsto
    simpa [Function.comp_def] using this
  filter_upwards [he.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    he.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    (W_tendsto s a).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    (W_tendsto s a).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n h1 h2 h3 h4
  have := (log_bounds h1.le h2.le h3.le h4.le).1
  rw [Real.log_exp] at this
  rw [← hW, Real.norm_eq_abs, Real.norm_eq_abs]
  exact this

/-- Every other choice of constants has an error of order at least `n^{-(s+1)}`. -/
theorem other_error {s : ℕ} {a b : Fin (s + 1) → ℝ}
    (ha : (fun n => seq s a n - γ) =O[atTop] fun n : ℕ => ((n : ℝ)⁻¹) ^ (s + 2)) (hb : b ≠ a) :
    (fun n : ℕ => ((n : ℝ)⁻¹) ^ (s + 1)) =O[atTop] fun n => seq s b n - γ := by
  have h1 := log_sub_lower hb.symm
  have hsmall : (fun n : ℕ => ((n : ℝ)⁻¹) ^ (s + 2)) =o[atTop] fun n : ℕ => ((n : ℝ)⁻¹) ^ (s + 1) :=
    ((isLittleO_pow_pow (show s + 1 < s + 2 by omega)).mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).comp_tendsto tendsto_inv_pos
  have h2 := (ha.trans_isLittleO hsmall).trans_isBigO h1
  refine (h1.trans h2.right_isBigO_add).congr' (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [seq_sub s a, seq_sub s b] with n e1 e2
  rw [e1, e2]
  ring

theorem isFastest_of_good {s : ℕ} {a : Fin (s + 1) → ℝ}
    (ha : (fun n => seq s a n - γ) =O[atTop] fun n : ℕ => ((n : ℝ)⁻¹) ^ (s + 2)) :
    IsFastest s a := by
  have hsmall : (fun n : ℕ => ((n : ℝ)⁻¹) ^ (s + 2)) =o[atTop] fun n : ℕ => ((n : ℝ)⁻¹) ^ (s + 1) :=
    ((isLittleO_pow_pow (show s + 1 < s + 2 by omega)).mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).comp_tendsto tendsto_inv_pos
  refine ⟨?_, fun b hb => (ha.trans_isLittleO hsmall).trans_isBigO (other_error ha hb)⟩
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) ^ (s + 2)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (s + 2)
    simpa using this
  have := (ha.trans_tendsto h0).add_const γ
  simpa using this

/-- **The question of Chen and Mortici is well posed for every `s`**: there is exactly one choice of
constants whose sequence is faster than that of every other choice. -/
theorem existsUnique_fastest (s : ℕ) : ∃! a : Fin (s + 1) → ℝ, IsFastest s a := by
  obtain ⟨a, ha⟩ := exists_good s
  refine ⟨a, isFastest_of_good ha, fun b hb => ?_⟩
  by_contra hne
  have h1 := hb.2 a (Ne.symm hne)
  have h2 := (isFastest_of_good ha).2 b hne
  refine isLittleO_irrefl ?_ (h1.trans h2)
  obtain ⟨C, hC⟩ := (other_error ha hne).bound
  refine Eventually.frequently ?_
  filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1 h0
  rw [h0, norm_zero, mul_zero] at hn
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpos : 0 < ‖((n : ℝ)⁻¹) ^ (s + 1)‖ := norm_pos_iff.mpr (by positivity)
  linarith

/-- The fastest sequence has error `O(n^{-(s+2)})`. -/
theorem fastest_error {s : ℕ} {a : Fin (s + 1) → ℝ} (h : IsFastest s a) :
    (fun n => seq s a n - γ) =O[atTop] fun n : ℕ => ((n : ℝ)⁻¹) ^ (s + 2) := by
  obtain ⟨b, hb⟩ := exists_good s
  rw [(existsUnique_fastest s).unique h (isFastest_of_good hb)]
  exact hb

end ChenMortici
