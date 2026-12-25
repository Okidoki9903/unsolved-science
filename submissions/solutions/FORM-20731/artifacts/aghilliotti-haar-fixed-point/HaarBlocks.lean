import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Tactic

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace HaarBlocks

def grid (d j : ℕ) : ℝ := (j : ℝ) / (2 : ℝ) ^ d

theorem grid_mono (d : ℕ) : Monotone (grid d) := by
  intro i j h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem grid_zero (d : ℕ) : grid d 0 = 0 := by simp [grid]

theorem grid_last (d : ℕ) : grid d (2 ^ d) = 1 := by
  unfold grid
  push_cast
  exact div_self (by positivity)

theorem grid_mul (d e j : ℕ) : grid (d + e) (j * 2 ^ e) = grid d j := by
  unfold grid
  push_cast
  rw [pow_add]
  field_simp

theorem grid_dbl (d j : ℕ) : grid (d + 1) (2*j) = grid d j := by
  simpa [Nat.mul_comm] using grid_mul d 1 j

def copy (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ (m+1)),
    (Ioc (grid (m+1) i) (grid (m+1) (i+1))).indicator
      (fun x => (-1 : ℝ)^i * f (2^(m+1) * x - i)) x

theorem copy_on (m i : ℕ) (f : ℝ → ℝ) {x : ℝ} (hi : i < 2 ^ (m+1))
    (hx : x ∈ Ioc (grid (m+1) i) (grid (m+1) (i+1))) :
    copy m f x = (-1 : ℝ)^i * f (2^(m+1)*x-i) := by
  unfold copy
  rw [Finset.sum_eq_single i, indicator_of_mem hx]
  · intro j _ hji
    apply indicator_of_notMem
    intro hj
    rcases lt_or_gt_of_ne hji with h | h
    · exact (not_lt_of_ge (hj.2.trans (grid_mono _ h))) hx.1
    · exact (not_lt_of_ge (hx.2.trans (grid_mono _ h))) hj.1
  · simp [hi]

theorem affine_grid (d i : ℕ) : (2 : ℝ)^d * grid d i - i = 0 := by
  unfold grid
  field_simp
  ring

theorem affine_grid_next (d i : ℕ) :
    (2 : ℝ)^d * grid d (i+1) - i = 1 := by
  have h := affine_grid d (i+1)
  push_cast at h
  linarith

theorem local_signed (m i : ℕ) (f : ℝ → ℝ) (hi : i < 2 ^ (m+1)) :
    (∫ x in grid (m+1) i..grid (m+1) (i+1), copy m f x) =
      ((2:ℝ)^(m+1))⁻¹ * ((-1:ℝ)^i * ∫ x in (0:ℝ)..1, f x) := by
  calc
    _ = ∫ x in grid (m+1) i..grid (m+1) (i+1), ((-1:ℝ)^i * f (2^(m+1)*x-i)) := by
      apply intervalIntegral.integral_congr_ae'
      · exact Filter.Eventually.of_forall fun x h => copy_on m i f hi h
      · exact Filter.Eventually.of_forall fun x h => False.elim
          ((not_lt_of_ge (h.2.trans (grid_mono _ (Nat.le_succ i)))) h.1)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_sub _
        (by positivity : (2:ℝ)^(m+1) ≠ 0), affine_grid, affine_grid_next]
      simp [smul_eq_mul, mul_left_comm]

theorem local_abs (m i : ℕ) (f : ℝ → ℝ) (hi : i < 2 ^ (m+1)) :
    (∫ x in grid (m+1) i..grid (m+1) (i+1), |copy m f x|) =
      ((2:ℝ)^(m+1))⁻¹ * (∫ x in (0:ℝ)..1, |f x|) := by
  calc
    _ = ∫ x in grid (m+1) i..grid (m+1) (i+1), |f (2^(m+1)*x-i)| := by
      apply intervalIntegral.integral_congr_ae'
      · apply Filter.Eventually.of_forall
        intro x h
        rw [copy_on m i f hi h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      · exact Filter.Eventually.of_forall fun x h => False.elim
          ((not_lt_of_ge (h.2.trans (grid_mono _ (Nat.le_succ i)))) h.1)
    _ = _ := by
      rw [intervalIntegral.integral_comp_mul_sub (fun x => |f x|)
        (by positivity : (2:ℝ)^(m+1) ≠ 0), affine_grid, affine_grid_next]
      rfl

theorem local_integrable (m i : ℕ) {f : ℝ → ℝ} (hi : i < 2 ^ (m+1))
    (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (copy m f) volume (grid (m+1) i) (grid (m+1) (i+1)) := by
  have h := (hf.comp_sub_right i).comp_mul_left (c := (2:ℝ)^(m+1))
  simp only [zero_add, grid] at h ⊢
  have heq : (1+(i:ℝ)) / (2:ℝ)^(m+1) = ((i+1:ℕ):ℝ) / (2:ℝ)^(m+1) := by push_cast; ring
  rw [heq] at h
  have hh := h.const_mul ((-1:ℝ)^i)
  apply IntervalIntegrable.congr _ hh
  intro x hx
  change x ∈ uIoc (grid (m+1) i) (grid (m+1) (i+1)) at hx
  rw [uIoc_of_le (grid_mono (m+1) (Nat.le_succ i))] at hx
  exact (copy_on m i f hi hx).symm

theorem block_integrable (m j : ℕ) {f : ℝ → ℝ} (hj : j < 2 ^ m)
    (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (copy m f) volume (grid m j) (grid m (j+1)) := by
  have h1 : 2*j < 2^(m+1) := by rw [pow_succ]; omega
  have h2 : 2*j+1 < 2^(m+1) := by rw [pow_succ]; omega
  have h := (local_integrable m (2*j) h1 hf).trans (local_integrable m (2*j+1) h2 hf)
  rw [show 2*j+1+1=2*(j+1) by omega, grid_dbl, grid_dbl] at h
  exact h

theorem block_signed (m j : ℕ) {f : ℝ → ℝ} (hj : j < 2 ^ m)
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ x in grid m j..grid m (j+1), copy m f x) = 0 := by
  have h1 : 2*j < 2^(m+1) := by rw [pow_succ]; omega
  have h2 : 2*j+1 < 2^(m+1) := by rw [pow_succ]; omega
  have h := intervalIntegral.integral_add_adjacent_intervals
    (local_integrable m (2*j) h1 hf) (local_integrable m (2*j+1) h2 hf)
  rw [local_signed m (2*j) f h1, local_signed m (2*j+1) f h2,
    show 2*j+1+1=2*(j+1) by omega, grid_dbl, grid_dbl] at h
  rw [← h, pow_succ]
  ring

theorem block_abs (m j : ℕ) {f : ℝ → ℝ} (hj : j < 2 ^ m)
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ x in grid m j..grid m (j+1), |copy m f x|) =
      ((2:ℝ)^m)⁻¹ * (∫ x in (0:ℝ)..1, |f x|) := by
  have h1 : 2*j < 2^(m+1) := by rw [pow_succ]; omega
  have h2 : 2*j+1 < 2^(m+1) := by rw [pow_succ]; omega
  have h := intervalIntegral.integral_add_adjacent_intervals
    (local_integrable m (2*j) h1 hf).norm (local_integrable m (2*j+1) h2 hf).norm
  simp only [Real.norm_eq_abs] at h
  rw [local_abs m (2*j) f h1, local_abs m (2*j+1) f h2,
    show 2*j+1+1=2*(j+1) by omega, grid_dbl, grid_dbl] at h
  rw [←h, pow_succ]
  ring

theorem signed_range (m i j : ℕ) {f : ℝ → ℝ} (hij : i ≤ j) (hj : j ≤ 2^m)
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ x in grid m i..grid m j, copy m f x) = 0 := by
  have h := intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=grid m) hij
    (f:=copy m f) (μ:=volume) (fun k hk => block_integrable m k (lt_of_lt_of_le hk.2 hj) hf)
  rw [←h]
  apply Finset.sum_eq_zero
  intro k hk
  exact block_signed m k (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hj) hf

theorem abs_total (m : ℕ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    (∫ x in (0:ℝ)..1, |copy m f x|) = ∫ x in (0:ℝ)..1, |f x| := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (a:=grid m) (n:=2^m)
    (f:=fun x => |copy m f x|) (μ:=volume)
    (fun k hk => by simpa only [Real.norm_eq_abs] using (block_integrable m k hk hf).norm)
  rw [grid_zero, grid_last] at h
  rw [←h]
  calc
    _ = ∑ _k ∈ Finset.range (2^m), ((2:ℝ)^m)⁻¹ * (∫ x in (0:ℝ)..1, |f x|) := by
      apply Finset.sum_congr rfl
      exact fun j hj => block_abs m j (Finset.mem_range.mp hj) hf
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← mul_assoc, mul_inv_cancel₀ (by positivity : (2:ℝ)^m ≠ 0), one_mul]

theorem copy_integrable (m : ℕ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (copy m f) volume 0 1 := by
  have h := IntervalIntegrable.trans_iterate_Ico (a:=grid m) (m:=0) (n:=2^m)
    (Nat.zero_le _) (fun k hk => block_integrable m k hk.2 hf)
  simpa only [grid_zero, grid_last] using h

theorem constant_zero (m : ℕ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    (∫ x in (0:ℝ)..1, copy m f x) = 0 := by
  simpa only [grid_zero, grid_last] using signed_range m 0 (2^m) (Nat.zero_le _) le_rfl hf

def haar (d j : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in grid (d+1) (2*j)..grid (d+1) (2*j+1), f x) -
    (∫ x in grid (d+1) (2*j+1)..grid (d+1) (2*j+2), f x)

theorem coarse_zero (m d j : ℕ) {f : ℝ → ℝ} (h : d < m) (hj : j < 2^d)
    (hf : IntervalIntegrable f volume 0 1) : haar d j (copy m f) = 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ m from h)
  unfold haar
  have htop : (2*j+2) * 2^e ≤ 2^(d+1+e) := by
    rw [pow_add, pow_succ (a:=2) (n:=d)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hmid : (2*j+1) * 2^e ≤ 2^(d+1+e) :=
    (Nat.mul_le_mul_right _ (by omega : 2*j+1 ≤ 2*j+2)).trans htop
  have hl := signed_range (d+1+e) ((2*j)*2^e) ((2*j+1)*2^e)
    (Nat.mul_le_mul_right _ (by omega)) hmid hf
  have hr := signed_range (d+1+e) ((2*j+1)*2^e) ((2*j+2)*2^e)
    (Nat.mul_le_mul_right _ (by omega)) htop hf
  rw [grid_mul, grid_mul] at hl hr
  rw [hl, hr, sub_zero]

theorem finest_parent (m e j : ℕ) (hj : j < 2^(m+e)) :
    ∃ k < 2^m, grid m k ≤ grid (m+e) j ∧ grid (m+e) (j+1) ≤ grid m (k+1) := by
  let a : ℕ := 2^e
  let k := j / a
  have hp : 0 < a := by unfold a; positivity
  have hl : k * a ≤ j := Nat.div_mul_le_self j a
  have hu : j+1 ≤ (k+1)*a := by
    have hrem := Nat.div_add_mod j a
    have hsmall := Nat.mod_lt j hp
    rw [Nat.add_mul, Nat.one_mul]
    change a*k+j%a=j at hrem
    rw [Nat.mul_comm a k] at hrem
    omega
  have hk : k < 2^m := by
    by_contra! hb
    have hmul := Nat.mul_le_mul_right a hb
    rw [pow_add] at hj
    exact (not_lt_of_ge (hmul.trans hl)) hj
  exact ⟨k, hk, by
    have p := grid_mono (m+e) hl
    rwa [grid_mul] at p, by
    have p := grid_mono (m+e) hu
    rwa [grid_mul] at p⟩

theorem fine_bound (m d j : ℕ) {f : ℝ → ℝ} (h : m ≤ d) (hj : j < 2^d)
    (hf : IntervalIntegrable f volume 0 1) :
    |haar d j (copy m f)| ≤ ((2:ℝ)^m)⁻¹ * (∫ x in (0:ℝ)..1, |f x|) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨k, hk, hl, hu⟩ := finest_parent m e j hj
  let d := m+e
  let a := grid (d+1) (2*j)
  let c := grid (d+1) (2*j+1)
  let v := grid (d+1) (2*j+2)
  have hac : a ≤ c := grid_mono _ (by omega)
  have hcv : c ≤ v := grid_mono _ (by omega)
  have hka : grid m k ≤ a := by dsimp [a, d]; rwa [grid_dbl]
  have hvk : v ≤ grid m (k+1) := by
    dsimp [v, d]
    rw [show 2*j+2=2*(j+1) by omega, grid_dbl]
    exact hu
  have hkint := (block_integrable m k hk hf).norm
  simp only [Real.norm_eq_abs] at hkint
  have hsub : ∀ {l r : ℝ}, grid m k ≤ l → l ≤ r → r ≤ grid m (k+1) →
      IntervalIntegrable (fun x => |copy m f x|) volume l r := by
    intro l r hkl hlr hrk
    refine hkint.mono_set ?_
    rw [uIcc_of_le hlr, uIcc_of_le (grid_mono m (Nat.le_succ k))]
    exact Icc_subset_Icc hkl hrk
  have habs_left := hsub hka hac (hcv.trans hvk)
  have habs_right := hsub (hka.trans hac) hcv hvk
  have hsum := intervalIntegral.integral_add_adjacent_intervals habs_left habs_right
  have hleft := intervalIntegral.norm_integral_le_integral_norm (f:=copy m f) (μ:=volume) hac
  have hright := intervalIntegral.norm_integral_le_integral_norm (f:=copy m f) (μ:=volume) hcv
  simp only [Real.norm_eq_abs] at hleft hright
  calc
    _ ≤ |∫ x in a..c, copy m f x| + |∫ x in c..v, copy m f x| := by
      unfold haar
      exact abs_sub _ _
    _ ≤ (∫ x in a..c, |copy m f x|) + ∫ x in c..v, |copy m f x| := add_le_add hleft hright
    _ = ∫ x in a..v, |copy m f x| := hsum
    _ ≤ ∫ x in grid m k..grid m (k+1), |copy m f x| :=
      intervalIntegral.integral_mono_interval hka (hac.trans hcv) hvk
        (Filter.Eventually.of_forall fun x => abs_nonneg _) hkint
    _ = _ := block_abs m k hk hf

def coefficients (f : ℝ → ℝ) : Set ℝ :=
  { |∫ x in (0:ℝ)..1, f x| } ∪ {r | ∃ d j : ℕ, j < 2^d ∧ r = |haar d j f|}

def mass (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, |f x|

def surveyNorm (b : ℝ) (f : ℝ → ℝ) : ℝ :=
  max (mass f) (b * sSup (coefficients f))

theorem mass_nonneg (f : ℝ → ℝ) : 0 ≤ mass f := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  exact abs_nonneg _

theorem full_bound (m : ℕ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    sSup (coefficients (copy m f)) ≤ ((2:ℝ)^m)⁻¹ * mass f := by
  apply csSup_le
  · exact ⟨_, Or.inl rfl⟩
  intro r hr
  rcases hr with h | ⟨d,j,hj,rfl⟩
  · change r = _ at h
    rw [h, constant_zero m hf, abs_zero]
    exact mul_nonneg (by positivity) (mass_nonneg f)
  · by_cases h : m ≤ d
    · exact fine_bound m d j h hj hf
    · rw [coarse_zero m d j (by omega) hj hf, abs_zero]
      exact mul_nonneg (by positivity) (mass_nonneg f)

theorem copy_sub (m : ℕ) (f g : ℝ → ℝ) :
    copy m (f-g) = copy m f - copy m g := by
  funext x
  simp only [copy, Pi.sub_apply, ← Finset.sum_sub_distrib]
  congr 1
  funext i
  by_cases h : x ∈ Ioc (grid (m+1) i) (grid (m+1) (i+1))
  · simp [h, mul_sub]
  · simp [h]

theorem copy_smul (m : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    copy m (fun x => a * f x) = fun x => a * copy m f x := by
  funext x
  simp only [copy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x ∈ Ioc (grid (m+1) i) (grid (m+1) (i+1))
  · simp [h, mul_left_comm]
  · simp [h]

theorem exact_norm (m : ℕ) {b : ℝ} (hb : 0 ≤ b) (hm : b ≤ 2^m)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    surveyNorm b (copy m f) = mass f := by
  have h : b * sSup (coefficients (copy m f)) ≤ mass f := calc
    _ ≤ b * (((2:ℝ)^m)⁻¹ * mass f) := mul_le_mul_of_nonneg_left (full_bound m hf) hb
    _ ≤ ((2:ℝ)^m) * (((2:ℝ)^m)⁻¹ * mass f) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg (by positivity) (mass_nonneg f))
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  unfold surveyNorm
  have heq : mass (copy m f) = mass f := abs_total m hf
  rw [heq, max_eq_left h]

/-- Exact distances under the source's added coefficient seminorm, for every
positive parameter and all real Lebesgue-integrable inputs. -/
theorem all_parameters (b : ℝ) (hb : 0 < b) :
    ∃ m : ℕ, ∀ {f g : ℝ → ℝ},
      IntervalIntegrable f volume 0 1 → IntervalIntegrable g volume 0 1 →
      IntervalIntegrable (copy m f) volume 0 1 ∧
      surveyNorm b (copy m f - copy m g) = mass (f-g) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
  refine ⟨m, fun hf hg => ⟨copy_integrable m hf, ?_⟩⟩
  rw [← copy_sub]
  exact exact_norm m hb.le hm.le (hf.sub hg)

abbrev unitMeasure : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
abbrev UnitL1 := Lp ℝ 1 unitMeasure

theorem unit_le : (0:ℝ) ≤ 1 := zero_le_one

def bundle {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) : UnitL1 :=
  (memLp_one_iff_integrable.mpr ((intervalIntegrable_iff_integrableOn_Ioc_of_le unit_le).mp h)).toLp f

theorem ae_bundle {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) :
    (bundle h : ℝ → ℝ) =ᵐ[unitMeasure] f := MemLp.coeFn_toLp _

theorem rep_integrable (f : UnitL1) : IntervalIntegrable (f : ℝ → ℝ) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le unit_le).mpr (L1.integrable_coeFn f)

theorem norm_rep (f : UnitL1) : ‖f‖ = mass (f : ℝ → ℝ) := by
  rw [mass, intervalIntegral.integral_of_le unit_le, L1.norm_def]
  simpa only [Real.norm_eq_abs] using
    (integral_norm_eq_lintegral_eNorm (L1.aestronglyMeasurable_coeFn f)).symm

theorem mass_congr {f g : ℝ → ℝ} (h : f =ᵐ[unitMeasure] g) : mass f = mass g := by
  unfold mass
  simp only [intervalIntegral.integral_of_le unit_le]
  exact integral_congr_ae (h.mono fun _ hx => congrArg abs hx)

theorem norm_bundle {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) :
    ‖bundle h‖ = mass f := (norm_rep _).trans (mass_congr (ae_bundle h))

theorem bundle_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    bundle (hf.sub hg) = bundle hf - bundle hg := by
  apply Lp.ext
  filter_upwards [ae_bundle (hf.sub hg), ae_bundle hf, ae_bundle hg,
    Lp.coeFn_sub (bundle hf) (bundle hg)] with x h h1 h2 h3
  simpa only [Pi.sub_apply, h, h1, h2] using h3.symm

theorem copy_ae {f g : ℝ → ℝ} (m : ℕ) (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (h : f =ᵐ[unitMeasure] g) :
    copy m f =ᵐ[unitMeasure] copy m g := by
  have h₀ : mass (f-g) = 0 := by
    rw [mass_congr (g := fun _ => 0) (h.mono fun x hx => by simp [hx]), mass]
    simp
  have hz : ‖bundle (copy_integrable m hf) - bundle (copy_integrable m hg)‖ = 0 := by
    rw [← bundle_sub, norm_bundle]
    change mass (copy m f - copy m g) = 0
    rw [← copy_sub, show mass (copy m (f-g)) = mass (f-g) from abs_total m (hf.sub hg), h₀]
  have heq := sub_eq_zero.mp (norm_eq_zero.mp hz)
  exact ((ae_bundle (copy_integrable m hf)).symm.trans
    (show (bundle (copy_integrable m hf) : ℝ → ℝ) =ᵐ[unitMeasure] bundle (copy_integrable m hg)
      by rw [heq])).trans (ae_bundle (copy_integrable m hg))

theorem copy_add (m : ℕ) (f g : ℝ → ℝ) :
    copy m (f+g) = copy m f + copy m g := by
  funext x
  simp only [copy, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x ∈ Ioc (grid (m+1) i) (grid (m+1) (i+1))
  · simp [h, mul_add]
  · simp [h]

def copyL (m : ℕ) (f : UnitL1) : UnitL1 := bundle (copy_integrable m (rep_integrable f))

theorem copyL_norm (m : ℕ) (f : UnitL1) : ‖copyL m f‖ = ‖f‖ := by
  rw [copyL, norm_bundle, norm_rep]
  exact abs_total m (rep_integrable f)

def embedding (m : ℕ) : UnitL1 →L[ℝ] UnitL1 :=
  LinearMap.mkContinuous
    { toFun := copyL m
      map_add' := by
        intro f g
        apply Lp.ext
        have h : copy m ((f+g : UnitL1) : ℝ → ℝ) =ᵐ[unitMeasure]
            copy m ((f : ℝ → ℝ) + (g : ℝ → ℝ)) :=
          copy_ae m (rep_integrable (f+g)) ((rep_integrable f).add (rep_integrable g)) (Lp.coeFn_add f g)
        rw [copy_add] at h
        filter_upwards [h, ae_bundle (copy_integrable m (rep_integrable (f+g))),
          ae_bundle (copy_integrable m (rep_integrable f)),
          ae_bundle (copy_integrable m (rep_integrable g)), Lp.coeFn_add (copyL m f) (copyL m g)]
          with x hx he hf hg hfg
        change copyL m (f+g) x = (copyL m f + copyL m g) x
        rw [hfg, Pi.add_apply]
        change bundle (copy_integrable m (rep_integrable (f+g))) x =
          bundle (copy_integrable m (rep_integrable f)) x + bundle (copy_integrable m (rep_integrable g)) x
        rw [he, hf, hg, hx, Pi.add_apply]
      map_smul' := by
        intro a f
        apply Lp.ext
        have hi : IntervalIntegrable (fun x => a * f x) volume 0 1 := (rep_integrable f).const_mul a
        have h : copy m ((a • f : UnitL1) : ℝ → ℝ) =ᵐ[unitMeasure] copy m (fun x => a * f x) :=
          copy_ae m (rep_integrable (a • f)) hi (Lp.coeFn_smul a f)
        rw [copy_smul] at h
        filter_upwards [h, ae_bundle (copy_integrable m (rep_integrable (a • f))),
          ae_bundle (copy_integrable m (rep_integrable f)), Lp.coeFn_smul a (copyL m f)] with x hx he hf hs
        change copyL m (a • f) x = (a • copyL m f) x
        rw [hs]
        change bundle (copy_integrable m (rep_integrable (a • f))) x =
          a * bundle (copy_integrable m (rep_integrable f)) x
        rw [he, hf, hx] }
    1 (fun f => by
      change ‖copyL m f‖ ≤ 1 * ‖f‖
      rw [copyL_norm, one_mul])

theorem integral_congr_unit {l r : ℝ} {f g : ℝ → ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (h : f =ᵐ[unitMeasure] g) :
    (∫ x in l..r, f x) = ∫ x in l..r, g x := by
  rw [intervalIntegral.integral_of_le hlr, intervalIntegral.integral_of_le hlr]
  exact integral_congr_ae (h.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hl hr) le_rfl)))

theorem survey_congr (b : ℝ) {f g : ℝ → ℝ} (h : f =ᵐ[unitMeasure] g) :
    surveyNorm b f = surveyNorm b g := by
  have h₀ := integral_congr_unit le_rfl unit_le le_rfl h
  have h₁ : ∀ d j, j < 2^d → haar d j f = haar d j g := by
    intro d j hj
    have ha : grid (d+1) 0 ≤ grid (d+1) (2*j) := grid_mono _ (Nat.zero_le _)
    rw [grid_zero] at ha
    have hl : grid (d+1) (2*j) ≤ grid (d+1) (2*j+1) := grid_mono _ (by omega)
    have hr : grid (d+1) (2*j+1) ≤ grid (d+1) (2*j+2) := grid_mono _ (by omega)
    have hb : grid (d+1) (2*j+2) ≤ grid (d+1) (2^(d+1)) :=
      grid_mono _ (by rw [pow_succ]; omega)
    rw [grid_last] at hb
    unfold haar
    rw [integral_congr_unit ha hl (hr.trans hb) h, integral_congr_unit (ha.trans hl) hr hb h]
  unfold surveyNorm
  rw [mass_congr h]
  have heq : coefficients f = coefficients g := by
    ext r
    change r = |∫ x in (0:ℝ)..1, f x| ∨ (∃ d j, j < 2^d ∧ r = |haar d j f|) ↔
      r = |∫ x in (0:ℝ)..1, g x| ∨ (∃ d j, j < 2^d ∧ r = |haar d j g|)
    rw [h₀]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨d,j,hj,haj⟩
      exact ⟨d,j,hj, by rwa [← h₁ d j hj]⟩
    · rintro ⟨d,j,hj,haj⟩
      exact ⟨d,j,hj, by rwa [h₁ d j hj]⟩
  rw [heq]

/-- The concrete signed block map is an isometry from ordinary L¹ to the
given normalized Haar coefficient norm, on actual L¹ equivalence classes. -/
theorem class_isometry (b : ℝ) (hb : 0 < b) :
    ∃ J : UnitL1 →L[ℝ] UnitL1, Function.Injective J ∧
      ∀ f g : UnitL1,
        surveyNorm b ((J f - J g : UnitL1) : ℝ → ℝ) = ‖f - g‖ := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
  refine ⟨embedding m, ?_, ?_⟩
  · intro f g hfg
    have h : embedding m (f-g) = 0 := by rw [map_sub, hfg, sub_self]
    change copyL m (f-g) = 0 at h
    rw [← sub_eq_zero, ← norm_eq_zero, ← copyL_norm m, h, norm_zero]
  · intro f g
    rw [← map_sub, norm_rep]
    change surveyNorm b (copyL m (f-g) : ℝ → ℝ) = mass ((f-g : UnitL1) : ℝ → ℝ)
    unfold copyL
    rw [survey_congr b (ae_bundle (copy_integrable m (rep_integrable (f-g))))]
    exact exact_norm m hb.le hm.le (rep_integrable (f-g))

def WeaklyCompact (K : Set UnitL1) : Prop :=
  IsCompact ((toWeakSpace ℝ UnitL1) '' K)

def HasWitness (delta : UnitL1 → UnitL1 → ℝ) : Prop :=
  ∃ K : Set UnitL1, K.Nonempty ∧ Convex ℝ K ∧ WeaklyCompact K ∧
    ∃ T : K → K, (∀ x y, delta (T x) (T y) ≤ delta x y) ∧ ∀ x, T x ≠ x

/-- From Alspach's witness in ordinary real L¹, construct a witness for every
positive coefficient parameter while retaining genuine weak compactness. -/
theorem fixed_point_counterexample (b : ℝ) (hb : 0 < b)
    (alspach : HasWitness (fun f g => ‖f - g‖)) :
    HasWitness (fun f g => surveyNorm b ((f - g : UnitL1) : ℝ → ℝ)) := by
  obtain ⟨J, hinj, hnorm⟩ := class_isometry b hb
  obtain ⟨K, hne, hconvex, hcompact, T, hnonexp, hfixed⟩ := alspach
  let Q : Set UnitL1 := J '' K
  have hQ : WeaklyCompact Q := by
    unfold WeaklyCompact at hcompact ⊢
    have h := hcompact.image (WeakSpace.map J).cont
    dsimp only [Q]
    rw [Set.image_image] at h ⊢
    exact h
  have hpre : ∀ x : Q, ∃ y : K, J y = x := by
    rintro ⟨x,hx⟩
    obtain ⟨y,hy,hyx⟩ := hx
    exact ⟨⟨y,hy⟩,hyx⟩
  choose pre hpre using hpre
  let S (x : Q) : Q := ⟨J (T (pre x)), ⟨_, (T (pre x)).property, rfl⟩⟩
  refine ⟨Q, hne.image J, hconvex.linear_image J.toLinearMap, hQ, S, ?_, ?_⟩
  · intro x y
    have hxy := hnonexp (pre x) (pre y)
    change ‖(T (pre x) : UnitL1) - (T (pre y) : UnitL1)‖ ≤
      ‖(pre x : UnitL1) - (pre y : UnitL1)‖ at hxy
    rw [← hnorm (pre x) (pre y), ← hnorm (T (pre x)) (T (pre y)), hpre x, hpre y] at hxy
    exact hxy
  · intro x h
    apply hfixed (pre x)
    apply Subtype.ext
    apply hinj
    rw [hpre x]
    exact congrArg Subtype.val h

end HaarBlocks
