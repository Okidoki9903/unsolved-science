import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace HolderSpectrum

noncomputable section
open scoped Real

def period : ℝ := 24 / 5
abbrev Y := AddCircle period

def source : Finset ℝ := {0, 1, 2, 4}

def Bound {Z : Type*} [MetricSpace Z] (s : Finset ℝ) (f : ℝ → Z) (K a : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * (dist x y) ^ a

def Good (C a : ℝ) : Prop :=
  ∀ s ⊆ source, ∀ (f : ℝ → Y) (K : ℝ), 0 < K → Bound s f K a →
    ∃ g : ℝ → Y, (∀ x ∈ s, g x = f x) ∧ Bound source g (C * K) a

def AlmostGood (C a : ℝ) : Prop := ∀ e > 0, Good (C + e) a

theorem norm_small {u : ℝ} (hu : |u| ≤ period / 2) :
    ‖(u : Y)‖ = |u| := by
  apply (AddCircle.norm_coe_eq_abs_iff period (by norm_num [period])).2
  rwa [abs_of_pos (show 0 < period by norm_num [period])]

lemma rep_optimal (x : Y) : ∃ u : ℝ, (u : Y) = x ∧ |u| = ‖x‖ := by
  obtain ⟨v⟩ := x
  change ∃ u : ℝ, (u : Y) = (v : Y) ∧ |u| = ‖(v : Y)‖
  let n : ℤ := round (period⁻¹ * v)
  refine ⟨v - (n : ℝ) * period, ?_, ?_⟩
  · rw [AddCircle.coe_sub]
    have hz : (((n : ℝ) * period : ℝ) : Y) = 0 := by
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    simp [hz]
  · rw [AddCircle.norm_eq]

lemma norm_le_abs (u : ℝ) : ‖(u : Y)‖ ≤ |u| := by
  have hp : 0 < period := by norm_num [period]
  rw [AddCircle.norm_eq' period hp]
  have h := round_le (period⁻¹ * u) 0
  simp only [Int.cast_zero, sub_zero] at h
  refine (mul_le_mul_of_nonneg_left h hp.le).trans_eq ?_
  rw [← abs_of_pos hp, ← abs_mul, ← mul_assoc, abs_of_pos hp, mul_inv_cancel₀ hp.ne', one_mul]

lemma circle_interp (u v : Y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ z : Y, dist z u ≤ t * dist u v ∧ dist z v ≤ (1 - t) * dist u v := by
  obtain ⟨w, hw, hn⟩ := rep_optimal (v - u)
  refine ⟨u + ((t * w : ℝ) : Y), ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, dist_comm u v, dist_eq_norm, ← hn]
    exact (norm_le_abs _).trans (by rw [abs_mul, abs_of_nonneg ht])
  · rw [dist_eq_norm, dist_comm u v, dist_eq_norm, ← hn]
    have hv : v = u + (w : Y) := by rw [hw]; abel
    conv_lhs => rw [hv]
    rw [add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
    refine (norm_le_abs _).trans ?_
    rw [show t * w - w = -(1 - t) * w by ring, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht')]

def C : ℝ := 101 / 100
def Cbad : ℝ := 51 / 50
def low : ℝ := Real.log C / Real.log 4

lemma low_pos : 0 < low := by
  exact div_pos (Real.log_pos (by norm_num [C])) (Real.log_pos (by norm_num))

lemma low_lt : low < 1 / 2 := by
  have h : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h' : Real.log C < Real.log 2 := Real.log_lt_log (by norm_num [C]) (by norm_num [C])
  have he : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  exact (div_lt_iff₀ h).2 (by linarith)

lemma pow_low : (4 : ℝ) ^ low = C := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [low, mul_comm, div_mul_cancel₀ _ h, Real.exp_log (by norm_num [C])]

lemma gap_bounds {x y : ℝ} (hx : x ∈ source) (hy : y ∈ source) (hxy : x ≠ y) :
    1 ≤ dist x y ∧ dist x y ≤ 4 := by
  simp [source] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    norm_num [Real.dist_eq, abs_of_nonneg, abs_of_nonpos] at *

lemma good_low : Good C low := by
  classical
  intro s hs f K hK hf
  by_cases hn : s.Nonempty
  · obtain ⟨q, hq⟩ := hn
    let r (x : ℝ) := if x ∈ s then x else q
    have hr (x : ℝ) : r x ∈ s := by dsimp [r]; split_ifs <;> assumption
    refine ⟨f ∘ r, fun x hx => by simp [r, hx], ?_⟩
    intro x hx y hy
    by_cases he : r x = r y
    · simp only [Function.comp_apply, he, dist_self]
      exact mul_nonneg (mul_nonneg (by norm_num [C]) hK.le) (Real.rpow_nonneg dist_nonneg _)
    · have hd : dist (r x) (r y) ≤ 4 := (gap_bounds (hs (hr x)) (hs (hr y)) he).2
      have hxy : x ≠ y := fun h => he (congrArg r h)
      have hb := (gap_bounds hx hy hxy).1
      have h1 := Real.rpow_le_rpow dist_nonneg hd low_pos.le
      have h2 := Real.rpow_le_rpow zero_le_one hb low_pos.le
      rw [pow_low] at h1
      rw [Real.one_rpow] at h2
      have hc : 0 ≤ C * K := mul_nonneg (by norm_num [C]) hK.le
      calc
        _ ≤ K * (dist (r x) (r y)) ^ low := hf _ (hr x) _ (hr y)
        _ ≤ C * K := by simpa [mul_comm] using (mul_le_mul_of_nonneg_left h1 hK.le)
        _ ≤ _ := le_mul_of_one_le_right hc h2
  · rw [Finset.not_nonempty_iff_eq_empty] at hn
    subst s
    exact ⟨fun _ => 0, by simp, fun x hx y hy => by
      simp only [dist_self]
      exact mul_nonneg (mul_nonneg (by norm_num [C]) hK.le) (Real.rpow_nonneg dist_nonneg _)⟩

def LinearBound (s : Finset ℝ) (f : ℝ → Y) (K : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y

lemma one_point (s : Finset ℝ) (f : ℝ → Y) (K p : ℝ)
    (hK : 0 ≤ K) (hf : LinearBound s f K) :
    ∃ g : ℝ → Y, (∀ x ∈ s, g x = f x) ∧ LinearBound (insert p s) g K := by
  classical
  by_cases hp : p ∈ s
  · exact ⟨f, fun _ _ => rfl, by rwa [Finset.insert_eq_of_mem hp]⟩
  let lset := s.filter (· ≤ p)
  let rset := s.filter (p ≤ ·)
  suffices hz : ∃ z : Y, ∀ y ∈ s, dist z (f y) ≤ K * dist p y by
    obtain ⟨z, hz⟩ := hz
    let g (y : ℝ) := if y = p then z else f y
    have hg : ∀ y ∈ s, g y = f y := by
      intro y hy
      have hne : y ≠ p := fun h => hp (h ▸ hy)
      simp [g, hne]
    refine ⟨g, hg, ?_⟩
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      rcases Finset.mem_insert.mp hy with hy | hy
      · subst y
        simp
      · rw [hg y hy]
        simpa [g] using hz y hy
    · rcases Finset.mem_insert.mp hy with hy | hy
      · subst y
        rw [hg x hx, dist_comm, dist_comm x p]
        simpa [g] using hz x hx
      · simpa [hg x hx, hg y hy] using hf x hx y hy
  by_cases hl : lset.Nonempty <;> by_cases hr : rset.Nonempty
  · let l := lset.max' hl
    let r := rset.min' hr
    have hm₁ : l ∈ lset := Finset.max'_mem _ _
    have hm₂ : r ∈ rset := Finset.min'_mem _ _
    have hs₁ : l ∈ s ∧ l ≤ p := Finset.mem_filter.mp hm₁
    have hs₂ : r ∈ s ∧ p ≤ r := Finset.mem_filter.mp hm₂
    have hlt : l < r := by
      have hne : l ≠ p := fun h => hp (h ▸ hs₁.1)
      exact lt_of_lt_of_le (lt_of_le_of_ne hs₁.2 hne) hs₂.2
    let t := (p - l) / (r - l)
    have ht : 0 ≤ t := div_nonneg (by linarith [hs₁.2]) (by linarith)
    have ht' : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hs₂.2])
    obtain ⟨z, hzl, hzr⟩ := circle_interp (f l) (f r) ht ht'
    have hd : dist (f l) (f r) ≤ K * (r - l) := by
      simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlt.le), neg_sub] using hf l hs₁.1 r hs₂.1
    have hlz : dist z (f l) ≤ K * (p - l) := by
      refine hzl.trans ((mul_le_mul_of_nonneg_left hd ht).trans_eq ?_)
      dsimp [t]
      field_simp [show r - l ≠ 0 by linarith]
    have hrz : dist z (f r) ≤ K * (r - p) := by
      refine hzr.trans ((mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht')).trans_eq ?_)
      dsimp [t]
      field_simp [show r - l ≠ 0 by linarith]
      ring
    refine ⟨z, ?_⟩
    intro y hy
    rcases le_total y p with hy' | hy'
    · have hyl : y ≤ l := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hy, hy'⟩)
      have hbound := (dist_triangle z (f l) (f y)).trans (add_le_add hlz (hf l hs₁.1 y hy))
      simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyl), abs_of_nonneg (sub_nonneg.mpr hy'),
        ← mul_add, show p - l + (l - y) = p - y by ring] using hbound
    · have hry : r ≤ y := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy, hy'⟩)
      have hbound := (dist_triangle z (f r) (f y)).trans (add_le_add hrz (hf r hs₂.1 y hy))
      simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hry), abs_of_nonpos (sub_nonpos.mpr hy'),
        neg_sub, ← mul_add, show r - p + (y - r) = y - p by ring] using hbound
  · let l := lset.max' hl
    have hm : l ∈ lset := Finset.max'_mem _ _
    have hs' : l ∈ s ∧ l ≤ p := Finset.mem_filter.mp hm
    refine ⟨f l, ?_⟩
    intro y hy
    have hy' : y ≤ p := by
      by_contra! h
      exact hr ⟨y, Finset.mem_filter.mpr ⟨hy, h.le⟩⟩
    have hyl : y ≤ l := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hy, hy'⟩)
    refine (hf l hs'.1 y hy).trans (mul_le_mul_of_nonneg_left ?_ hK)
    simp only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyl), abs_of_nonneg (sub_nonneg.mpr hy')]
    linarith [hs'.2]
  · let r := rset.min' hr
    have hm : r ∈ rset := Finset.min'_mem _ _
    have hs' : r ∈ s ∧ p ≤ r := Finset.mem_filter.mp hm
    refine ⟨f r, ?_⟩
    intro y hy
    have hy' : p ≤ y := by
      by_contra! h
      exact hl ⟨y, Finset.mem_filter.mpr ⟨hy, h.le⟩⟩
    have hry : r ≤ y := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy, hy'⟩)
    refine (hf r hs'.1 y hy).trans (mul_le_mul_of_nonneg_left ?_ hK)
    simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hry), abs_of_nonpos (sub_nonpos.mpr hy')]
    linarith [hs'.2]
  · refine ⟨0, ?_⟩
    intro y hy
    rcases le_total y p with h | h
    · exact False.elim (hl ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩⟩)
    · exact False.elim (hr ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩⟩)

lemma good_one : Good 1 1 := by
  classical
  intro s hs f K hK hf
  have hlinear : LinearBound s f K := by simpa [Bound, LinearBound, Real.rpow_one] using hf
  have hfill (t : Finset ℝ) :
      ∃ g : ℝ → Y, (∀ x ∈ s, g x = f x) ∧ LinearBound (s ∪ t) g K := by
    induction t using Finset.induction_on with
    | empty => exact ⟨f, fun _ _ => rfl, by simpa⟩
    | @insert p t hpt ih =>
      obtain ⟨g, hg, hb⟩ := ih
      obtain ⟨w, hw, hb'⟩ := one_point (s ∪ t) g K p hK.le hb
      refine ⟨w, fun x hx => (hw x (Finset.mem_union_left _ hx)).trans (hg x hx), ?_⟩
      rwa [Finset.union_insert]
  obtain ⟨g, hg, hb⟩ := hfill source
  refine ⟨g, hg, ?_⟩
  simpa [LinearBound, Bound, Finset.union_eq_right.mpr hs, Real.rpow_one] using hb

lemma norm_arc {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ period) :
    ‖(u : Y)‖ = min u (period - u) := by
  by_cases h : u ≤ period / 2
  · rw [norm_small (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0, min_eq_left (by linarith)]
  · have he : ((u - period : ℝ) : Y) = (u : Y) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [← he, norm_small, abs_of_nonpos (sub_nonpos.mpr h1), neg_sub, min_eq_right (by linarith)]
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    linarith

lemma dist_arc {u v : ℝ} (h0 : u ≤ v) (h1 : v - u ≤ period) :
    dist (v : Y) (u : Y) = min (v - u) (period - (v - u)) := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact norm_arc (sub_nonneg.mpr h0) h1

def anchors : Finset ℝ := {0, 2, 4}

def fixture (x : ℝ) : Y := if x = 0 then 0 else
  if x = 2 then ((7 / 5 : ℝ) : Y) else ((14 / 5 : ℝ) : Y)

lemma fixture_zero : fixture 0 = ((0 : ℝ) : Y) := by simp [fixture]
lemma fixture_two : fixture 2 = ((7 / 5 : ℝ) : Y) := by norm_num [fixture]
lemma fixture_four : fixture 4 = ((14 / 5 : ℝ) : Y) := by norm_num [fixture]

lemma base_gap : (7 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

lemma fixture_bound : Bound anchors fixture 1 (1 / 2) := by
  have d20 : dist (fixture 2) (fixture 0) = 7 / 5 := by
    rw [fixture_two, fixture_zero, dist_arc (by norm_num) (by norm_num [period])]
    norm_num [period, min_def]
  have d42 : dist (fixture 4) (fixture 2) = 7 / 5 := by
    rw [fixture_four, fixture_two, dist_arc (by norm_num) (by norm_num [period])]
    norm_num [period, min_def]
  have d40 : dist (fixture 4) (fixture 0) = 2 := by
    rw [fixture_four, fixture_zero, dist_arc (by norm_num) (by norm_num [period])]
    norm_num [period, min_def]
  have d02 := (dist_comm (fixture 0) (fixture 2)).trans d20
  have d24 := (dist_comm (fixture 2) (fixture 4)).trans d42
  have d04 := (dist_comm (fixture 0) (fixture 4)).trans d40
  have sqrtfour : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    norm_num
  intro x hx y hy
  simp [anchors] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    norm_num [d20, d42, d40, d02, d24, d04, Real.dist_eq, abs_of_nonpos, abs_of_nonneg, sqrtfour] <;>
    exact base_gap

lemma bad_middle : ¬Good Cbad (1 / 2) := by
  intro h
  have hs : anchors ⊆ source := by simp [anchors, source, Finset.insert_subset_iff]
  obtain ⟨g, hg, hb⟩ := h anchors hs fixture 1 one_pos fixture_bound
  have hg0 : g 0 = (0 : Y) := by rw [hg 0 (by simp [anchors]), fixture_zero, AddCircle.coe_zero]
  have hg2 : g 2 = ((7 / 5 : ℝ) : Y) := by rw [hg 2 (by simp [anchors]), fixture_two]
  have hg4 : g 4 = ((14 / 5 : ℝ) : Y) := by rw [hg 4 (by simp [anchors]), fixture_four]
  obtain ⟨u, hu, hn⟩ := rep_optimal (g 1)
  have hnear0 := hb 1 (by simp [source]) 0 (by simp [source])
  rw [hg0, dist_zero_right, ← hn] at hnear0
  have hu' : |u| ≤ Cbad := by
    have hdist : dist (1 : ℝ) 0 = 1 := by norm_num [Real.dist_eq]
    simpa [hdist] using hnear0
  have hnear2 := hb 2 (by simp [source]) 1 (by simp [source])
  have hnear4 := hb 4 (by simp [source]) 1 (by simp [source])
  rw [hg2, ← hu] at hnear2
  rw [hg4, ← hu] at hnear4
  have hu0 : 0 ≤ u := by
    by_contra! hneg
    have hbnds := abs_le.mp hu'
    rw [dist_arc (by norm_num [Cbad] at hbnds ⊢; linarith)
      (by norm_num [Cbad, period] at hbnds ⊢; linarith)] at hnear2
    have dd : dist (2 : ℝ) 1 = 1 := by norm_num [Real.dist_eq]
    rw [dd, Real.one_rpow, mul_one, mul_one, min_le_iff] at hnear2
    norm_num [Cbad, period] at *
    rcases hnear2 with h | h <;> linarith
  have hub := le_trans (le_abs_self u) hu'
  rw [dist_arc (by norm_num [Cbad] at hub ⊢; linarith)
    (by norm_num [period]; linarith)] at hnear4
  have dd : dist (4 : ℝ) 1 = 3 := by norm_num [Real.dist_eq]
  rw [dd, ← Real.sqrt_eq_rpow, mul_one, min_le_iff] at hnear4
  have sqrt_hi : Real.sqrt 3 ≤ 87 / 50 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  rcases hnear4 with h | h <;> norm_num [Cbad, period] at * <;> linarith

lemma good_mono {a c d : ℝ} (hcd : c ≤ d) (hc : Good c a) : Good d a := by
  intro s hs f K hK hf
  obtain ⟨g, hg, hb⟩ := hc s hs f K hK hf
  exact ⟨g, hg, fun x hx y hy =>
    (hb x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcd hK.le) (Real.rpow_nonneg dist_nonneg _))⟩

def Spectrum (c : ℝ) : Set ℝ := {a | a ∈ Set.Ioc 0 1 ∧ Good c a}
def AlmostSpectrum (c : ℝ) : Set ℝ := {a | a ∈ Set.Ioc 0 1 ∧ AlmostGood c a}

theorem both_spectra_have_a_gap :
    low ∈ Spectrum C ∧ 1 ∈ Spectrum C ∧ (1 / 2 : ℝ) ∉ Spectrum C ∧
    low ∈ AlmostSpectrum C ∧ 1 ∈ AlmostSpectrum C ∧ (1 / 2 : ℝ) ∉ AlmostSpectrum C := by
  have hlo : low ∈ Set.Ioc (0 : ℝ) 1 := ⟨low_pos, by linarith [low_lt]⟩
  have hhi : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨one_pos, le_rfl⟩
  have hpos : 0 < Cbad - C := by norm_num [C, Cbad]
  have hgood : Good C 1 := good_mono (by norm_num [C]) good_one
  refine ⟨⟨hlo, good_low⟩, ⟨hhi, hgood⟩, ?_, ⟨hlo, ?_⟩, ⟨hhi, ?_⟩, ?_⟩
  · rintro ⟨_, h⟩
    exact bad_middle (good_mono (by linarith) h)
  · exact fun e he => good_mono (by linarith) good_low
  · exact fun e he => good_mono (by linarith) hgood
  · rintro ⟨_, h⟩
    exact bad_middle (by simpa using h (Cbad - C) hpos)

theorem problem_five_five :
    ¬(Spectrum C).OrdConnected ∧ ¬(AlmostSpectrum C).OrdConnected := by
  obtain ⟨hlo, hhi, hmid, hlo', hhi', hmid'⟩ := both_spectra_have_a_gap
  have hr : (1 / 2 : ℝ) ∈ Set.Icc low 1 := ⟨low_lt.le, by norm_num⟩
  exact ⟨fun h => hmid (h.out hlo hhi hr), fun h => hmid' (h.out hlo' hhi' hr)⟩

#print axioms problem_five_five

end
end HolderSpectrum
