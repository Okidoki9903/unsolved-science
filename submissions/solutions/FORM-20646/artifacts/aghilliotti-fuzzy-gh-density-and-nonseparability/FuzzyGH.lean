import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-! Exact finite approximation and nonseparability in the George–Veeramani convention. -/
namespace FuzzyGH

open Set Filter
open scoped Topology

/-- The continuous t-norm axioms used below. The finite-net argument only needs the right coordinate. -/
structure Norm where
  op : ℝ → ℝ → ℝ
  one_right : ∀ {a}, a ∈ Icc (0 : ℝ) 1 → op a 1 = a
  mono_right : ∀ {a b c}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
    c ∈ Icc (0 : ℝ) 1 → b ≤ c → op a b ≤ op a c
  continuous_right : ∀ {a}, a ∈ Icc (0 : ℝ) 1 → ContinuousWithinAt (op a) (Icc 0 1) 1

structure Space (X : Type*) (T : Norm) where
  proximity : X → X → ℝ → ℝ
  positive : ∀ x y {t}, 0 < t → 0 < proximity x y t
  le_one : ∀ x y {t}, 0 < t → proximity x y t ≤ 1
  diagonal : ∀ x y {t}, 0 < t → (proximity x y t = 1 ↔ x = y)
  symmetric : ∀ x y {t}, 0 < t → proximity x y t = proximity y x t
  triangle : ∀ x y z {s t}, 0 < s → 0 < t →
    T.op (proximity x y s) (proximity y z t) ≤ proximity x z (s + t)
  continuous_time : ∀ x y, ContinuousOn (proximity x y) (Ioi 0)

variable {X : Type*} {T : Norm}

lemma Space.mem_unit (M : Space X T) (x y : X) {t : ℝ} (ht : 0 < t) :
    M.proximity x y t ∈ Icc (0 : ℝ) 1 := ⟨(M.positive x y ht).le, M.le_one x y ht⟩

lemma Space.refl (M : Space X T) (x : X) {t : ℝ} (ht : 0 < t) :
    M.proximity x x t = 1 := (M.diagonal x x ht).2 rfl

lemma Space.mono_time (M : Space X T) (x y : X) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    M.proximity x y s ≤ M.proximity x y t := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  have h := M.triangle x y y hs (sub_pos.mpr hlt)
  rwa [M.refl y (sub_pos.mpr hlt), T.one_right (M.mem_unit x y hs), add_sub_cancel] at h

def Space.ball (M : Space X T) (x : X) (t c : ℝ) : Set X :=
  {y | c < M.proximity x y t}

def Space.openSet (M : Space X T) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ t > 0, ∃ c ∈ Ioo (0 : ℝ) 1, M.ball x t c ⊆ U

@[instance_reducible] def Space.topology (M : Space X T) : TopologicalSpace X where
  IsOpen := M.openSet
  isOpen_univ := fun _ _ => ⟨1, by norm_num, 1 / 2, by norm_num, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨t, ht, c, hc, hcU⟩ := hU x hx.1
    obtain ⟨u, hu, d, hd, hdV⟩ := hV x hx.2
    refine ⟨min t u, lt_min ht hu, max c d, ⟨hc.1.trans_le (le_max_left ..), max_lt hc.2 hd.2⟩, ?_⟩
    intro y hy
    exact ⟨hcU ((le_max_left c d).trans_lt (hy.trans_le (M.mono_time x y (lt_min ht hu) (min_le_left ..)))),
      hdV ((le_max_right c d).trans_lt (hy.trans_le (M.mono_time x y (lt_min ht hu) (min_le_right ..))))⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    obtain ⟨t, ht, c, hc, hball⟩ := hS U hU x hxU
    exact ⟨t, ht, c, hc, hball.trans (subset_sUnion_of_mem hU)⟩

lemma Space.ball_open (M : Space X T) (x : X) {t c : ℝ} (ht : 0 < t) :
    @IsOpen X M.topology (M.ball x t c) := by
  intro y hy
  change c < M.proximity x y t at hy
  have he : ∀ᶠ s in 𝓝 t, c < M.proximity x y s := by
    have hc := (M.continuous_time x y).continuousAt (Ioi_mem_nhds ht)
    exact hc.eventually (lt_mem_nhds hy)
  have hb : ∀ᶠ s in 𝓝[<] t, 0 < s ∧ s < t ∧ c < M.proximity x y s :=
    (((show ∀ᶠ z in 𝓝 t, 0 < z from Ioi_mem_nhds ht).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Iio t ∈ 𝓝[<] t)).and (he.filter_mono nhdsWithin_le_nhds)
    |>.mono (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
  obtain ⟨s, hs, hst, hcs⟩ := hb.exists
  let a := M.proximity x y s
  have ha := M.mem_unit x y hs
  have hd : ∀ᶠ q in 𝓝[Icc 0 1] (1 : ℝ), c < T.op a q := by
    apply (T.continuous_right ha).eventually
    exact lt_mem_nhds (by rwa [T.one_right ha])
  have hq : ∀ᶠ q in 𝓝[<] (1 : ℝ), q ∈ Ioo 0 1 ∧ c < T.op a q := by
    have hsub : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] (1 : ℝ) := by
      apply le_inf nhdsWithin_le_nhds
      apply le_principal_iff.mpr
      filter_upwards [(show ∀ᶠ z in 𝓝 (1:ℝ), 0 < z from Ioi_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (a := (1:ℝ)) (s := Iio 1)] with z hz0 hz1
      exact ⟨hz0.le, hz1.le⟩
    filter_upwards [(show ∀ᶠ z in 𝓝 (1:ℝ), 0 < z from Ioi_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (a := (1:ℝ)) (s := Iio 1), hd.filter_mono hsub] with q hq0 hq1 hqc
    exact ⟨⟨hq0, hq1⟩, hqc⟩
  obtain ⟨q, hq0, hqc⟩ := hq.exists
  refine ⟨t - s, sub_pos.mpr hst, q, hq0, ?_⟩
  intro z hz
  change q < M.proximity y z (t - s) at hz
  change c < M.proximity x z t
  have hmono := T.mono_right ha ⟨hq0.1.le, hq0.2.le⟩ (M.mem_unit y z (sub_pos.mpr hst)) hz.le
  have htri := M.triangle x y z hs (sub_pos.mpr hst)
  rw [add_sub_cancel] at htri
  exact hqc.trans_le (hmono.trans htri)

/-- At every time and tolerance compactness yields a finite fuzzy net in the original ambient. -/
theorem finite_approximation (M : Space X T)
    (hcompact : @IsCompact X M.topology univ) {t c : ℝ} (ht : 0 < t) (hc : c < 1) :
    ∃ F : Finset X, ∀ x : X, ∃ y ∈ F, c < M.proximity x y t := by
  classical
  let : TopologicalSpace X := M.topology
  have hcvr : (univ : Set X) ⊆ ⋃ x : X, M.ball x t c := by
    intro x _
    exact mem_iUnion.mpr ⟨x, by show c < M.proximity x x t; rwa [M.refl x ht]⟩
  obtain ⟨F, hF⟩ := hcompact.elim_finite_subcover (M.ball · t c)
    (fun x => M.ball_open x ht) hcvr
  refine ⟨F, ?_⟩
  intro x
  simpa [Space.ball, M.symmetric _ x ht] using hF (mem_univ x)


universe u v

def Isometric {X : Type u} {Y : Type v} {T : Norm} (M : Space X T) (N : Space Y T) (f : X → Y) :=
  ∀ x y t, 0 < t → N.proximity (f x) (f y) t = M.proximity x y t

/-- A witness at threshold c in an arbitrary time-dependent ambient space. -/
def Near {X : Type u} {Y : Type v} {T : Norm} (M : Space X T) (N : Space Y T) (t c : ℝ) :=
  ∃ (Z : Type (max u v)) (A : Space Z T) (f : X → Z) (g : Y → Z),
    Isometric M A f ∧ Isometric N A g ∧
      (∀ x, ∃ y, c < A.proximity (f x) (g y) t) ∧
      (∀ y, ∃ x, c < A.proximity (f x) (g y) t)

def restrict (M : Space X T) (S : Set X) : Space S T where
  proximity x y := M.proximity x y
  positive x y := M.positive x y
  le_one x y := M.le_one x y
  diagonal x y {_} ht := (M.diagonal x y ht).trans Subtype.coe_injective.eq_iff
  symmetric x y := M.symmetric x y
  triangle x y z := M.triangle x y z
  continuous_time x y := M.continuous_time x y

/-- Question 2. Every compact fuzzy space admits an arbitrarily close finite
subspace in its original ambient space, at each positive time. -/
theorem question_two {X : Type u} {T : Norm} (M : Space X T)
    (hcompact : @IsCompact X M.topology univ) {t c : ℝ} (ht : 0 < t) (hc : c < 1) :
    ∃ F : Finset X, Near M (restrict M (F : Set X)) t c := by
  obtain ⟨F, hF⟩ := finite_approximation M hcompact ht hc
  refine ⟨F, X, M, id, Subtype.val, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := hF x
    exact ⟨⟨y, hy⟩, hxy⟩
  · intro y
    exact ⟨y, (M.refl y ht) ▸ hc⟩

def minNorm : Norm where
  op := min
  one_right h := min_eq_left h.2
  mono_right _ _ _ h := min_le_min_left _ h
  continuous_right _ := (continuous_const.min continuous_id).continuousWithinAt

def twoPoint (a : ℝ) (ha : 0 < a) (hb : a < 1) : Space Bool minNorm where
  proximity x y _ := if x = y then 1 else a
  positive x y _ := by by_cases h : x = y <;> simp [h, ha, zero_lt_one]
  le_one x y _ := by by_cases h : x = y <;> simp [h, hb.le]
  diagonal x y _ := by by_cases h : x = y <;> simp [h, hb.ne]
  symmetric x y _ := by simp [eq_comm]
  triangle x y z _ _ := by
    dsimp [minNorm]
    by_cases h : x = z
    · subst z
      by_cases hxy : x = y <;> simp [hxy, Ne.symm, hb.le]
    · by_cases hxy : x = y
      · subst y
        simp [h, hb.le]
      · simp [h, hxy]
  continuous_time x y := continuousOn_const

lemma twoPoint_compact {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    @IsCompact Bool (twoPoint a ha hb).topology univ := by
  let : TopologicalSpace Bool := (twoPoint a ha hb).topology
  exact Set.finite_univ.isCompact

lemma twoPoint_off {a : ℝ} {ha : 0 < a} {hb : a < 1} {x y : Bool} (hne : x ≠ y)
    (t : ℝ) : (twoPoint a ha hb).proximity x y t = a := by
  simp [twoPoint, hne]

lemma bridge {Z : Type u} (M : Space Z minNorm) (x y z w : Z) {t a r : ℝ}
    (ht : 0 < t) (ha : a ≤ r) (hxy : r ≤ M.proximity x y t)
    (hyz : a ≤ M.proximity y z (t + t + t)) (hzw : r ≤ M.proximity z w t) :
    a ≤ M.proximity x w (t + (t + t + t) + t) := by
  have h₁ := M.triangle x y z ht (show 0 < t + t + t by positivity)
  have h₂ := M.triangle x z w (show 0 < t + (t + t + t) by positivity) ht
  change min (M.proximity x y t) (M.proximity y z (t + t + t)) ≤ _ at h₁
  change min (M.proximity x z (t + (t + t + t))) (M.proximity z w t) ≤ _ at h₂
  exact (le_min (c := a) ((le_min (ha.trans hxy) hyz).trans h₁) (ha.trans hzw)).trans h₂

lemma bridge_same {Z : Type u} (M : Space Z minNorm) (x y z w : Z) {t a r : ℝ}
    (ht : 0 < t) (ha : a ≤ r) (hxy : r ≤ M.proximity x y t)
    (hyz : a ≤ M.proximity y z t) (hzw : r ≤ M.proximity z w t) :
    a ≤ M.proximity x w (t + t + t) := by
  have h₁ := M.triangle x y z ht ht
  have h₂ := M.triangle x z w (show 0 < t + t by positivity) ht
  change min (M.proximity x y t) (M.proximity y z t) ≤ _ at h₁
  change min (M.proximity x z (t + t)) (M.proximity z w t) ≤ _ at h₂
  exact (le_min (c := a) ((le_min (ha.trans hxy) hyz).trans h₁) (ha.trans hzw)).trans h₂

/-- Different two-point degrees cannot have a common close approximant,
even when the two proximity comparisons use different ambient spaces. -/
theorem separated {W : Type u} (C : Space W minNorm) {a b t r : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (ht : 0 < t) (har : a < r) (hbr : b < r) (hr : r ≤ 1)
    (hA : Near (twoPoint a ha ha') C t r)
    (hB : Near (twoPoint b hb hb') C t r) :
    a = b := by
  obtain ⟨Z, A, f, p, hf, hp, hAZ, _⟩ := hA
  obtain ⟨V, B, g, q, hg, hq, _, hBV⟩ := hB
  obtain ⟨w₀, hw₀⟩ := hAZ false
  obtain ⟨w₁, hw₁⟩ := hAZ true
  obtain ⟨b₀, hb₀⟩ := hBV w₀
  obtain ⟨b₁, hb₁⟩ := hBV w₁
  have ht3 : 0 < t + t + t := by positivity
  have ht5 : 0 < t + (t + t + t) + t := by positivity
  have hArec : A.proximity (f false) (f true) t = a :=
    (hf false true t ht).trans (twoPoint_off (by decide) t)
  have hAmid : a ≤ C.proximity w₀ w₁ (t + t + t) := by
    rw [← hp w₀ w₁ _ ht3]
    apply bridge_same A _ (f false) (f true) _ ht har.le
      (by rw [A.symmetric _ _ ht]; exact hw₀.le) hArec.ge hw₁.le
  have hneq : b₀ ≠ b₁ := by
    intro he
    have hBdiag : r ≤ B.proximity (g b₀) (g b₁) t := by
      rw [he, B.refl _ ht]; exact hr
    have hBw : r ≤ C.proximity w₀ w₁ (t + t + t) := by
      rw [← hq w₀ w₁ _ ht3]
      exact bridge_same B _ (g b₀) (g b₁) _ ht le_rfl
        (by rw [B.symmetric _ _ ht]; exact hb₀.le) hBdiag hb₁.le
    rw [← hp w₀ w₁ _ ht3] at hBw
    have htA := bridge A (f false) (p w₀) (p w₁) (f true) ht le_rfl hw₀.le hBw
      (by rw [A.symmetric _ _ ht]; exact hw₁.le)
    rw [hf false true _ ht5, twoPoint_off (by decide)] at htA
    exact (not_le_of_gt har) htA
  have hBrec : B.proximity (g b₀) (g b₁) t = b :=
    (hg b₀ b₁ t ht).trans (twoPoint_off hneq t)
  have hBmid : b ≤ C.proximity w₀ w₁ (t + t + t) := by
    rw [← hq w₀ w₁ _ ht3]
    exact bridge_same B _ (g b₀) (g b₁) _ ht hbr.le
      (by rw [B.symmetric _ _ ht]; exact hb₀.le) hBrec.ge hb₁.le
  apply le_antisymm
  · rw [← hq w₀ w₁ _ ht3] at hAmid
    have h := bridge B (g b₀) (q w₀) (q w₁) (g b₁) ht har.le hb₀.le hAmid
      (by rw [B.symmetric _ _ ht]; exact hb₁.le)
    rwa [hg b₀ b₁ _ ht5, twoPoint_off hneq] at h
  · rw [← hp w₀ w₁ _ ht3] at hBmid
    have h := bridge A (f false) (p w₀) (p w₁) (f true) ht hbr.le hw₀.le hBmid
      (by rw [A.symmetric _ _ ht]; exact hw₁.le)
    rwa [hf false true _ ht5, twoPoint_off (by decide)] at h

/-- Question 1. No countable family approximates all of these stationary
two-point spaces, even at one fixed time and tolerance. -/
theorem question_one (W : ℕ → Type u) (C : ∀ n, Space (W n) minNorm) :
    ∃ a : Ioo (0 : ℝ) (1/2), ∀ n,
      ¬ Near (twoPoint a.val a.property.1 (a.property.2.trans (by norm_num)))
        (C n) 1 (3/4) := by
  classical
  by_contra! h
  choose k hk using h
  have hi : Function.Injective k := by
    intro a b hab
    apply Subtype.ext
    have hb := hk b
    rw [← hab] at hb
    exact separated (C (k a)) _ _ _ _ one_pos
      (a.property.2.trans (by norm_num)) (b.property.2.trans (by norm_num))
      (by norm_num) (hk a) hb
  have hcnt : (Ioo (0 : ℝ) (1/2)).Countable := hi.countable
  have hle := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1/2)] at hle
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hle

#print axioms question_one
#print axioms question_two


noncomputable def directedScore {X : Type u} {Y : Type v} (k : X → Y → ℝ) : ℝ :=
  sInf (range (fun x => sSup (range (k x))))

noncomputable def score {X : Type u} {Y : Type v} (k : X → Y → ℝ) : ℝ :=
  min (directedScore k) (directedScore (Function.swap k))

lemma directedScore_bounds {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    {k : X → Y → ℝ} (h : ∀ x y, k x y ∈ Icc (0 : ℝ) 1) :
    directedScore k ∈ Icc (0 : ℝ) 1 := by
  unfold directedScore
  have hzero (x : X) : 0 ≤ sSup (range (k x)) := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact (h x y).1.trans (le_csSup ⟨1, by rintro _ ⟨y', rfl⟩; exact (h x y').2⟩ (mem_range_self y))
  have hone (x : X) : sSup (range (k x)) ≤ 1 :=
    csSup_le (range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact (h x y).2)
  obtain ⟨x⟩ := ‹Nonempty X›
  have hlow : BddBelow (range (fun x => sSup (range (k x)))) := ⟨0, by
    rintro _ ⟨z, rfl⟩
    exact hzero z⟩
  refine ⟨le_csInf (range_nonempty _) ?_, (csInf_le hlow (mem_range_self x)).trans (hone x)⟩
  rintro _ ⟨z, rfl⟩
  exact hzero z

lemma directedScore_gt {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    {k : X → Y → ℝ} {r : ℝ} (h : ∀ x y, k x y ∈ Icc (0 : ℝ) 1)
    (hr : r < directedScore k) (x : X) : ∃ y, r < k x y := by
  have hzero (z : X) : 0 ≤ sSup (range (k z)) := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact (h z y).1.trans (le_csSup ⟨1, by rintro _ ⟨y', rfl⟩; exact (h z y').2⟩ (mem_range_self y))
  have hlow : BddBelow (range (fun z => sSup (range (k z)))) := ⟨0, by
    rintro _ ⟨z, rfl⟩
    exact hzero z⟩
  have outer : directedScore k ≤ sSup (range (k x)) := csInf_le hlow (mem_range_self x)
  have hu : BddAbove (range (k x)) := ⟨1, by rintro _ ⟨y, rfl⟩; exact (h x y).2⟩
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (lt_csSup_iff hu (range_nonempty _)).mp (hr.trans_le outer)
  exact ⟨y, hy⟩

lemma directedScore_ge {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    {k : X → Y → ℝ} {r : ℝ} (k_le_one : ∀ x y, k x y ≤ 1)
    (h : ∀ x, ∃ y, r ≤ k x y) : r ≤ directedScore k := by
  apply le_csInf (range_nonempty _)
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := h x
  exact hy.trans (le_csSup ⟨1, by rintro _ ⟨z, rfl⟩; exact k_le_one x z⟩ (mem_range_self y))

def ambientScores {X : Type u} {Y : Type v} {T : Norm}
    (M : Space X T) (N : Space Y T) (t : ℝ) : Set ℝ :=
  {s | ∃ (Z : Type (max u v)) (A : Space Z T) (f : X → Z) (g : Y → Z),
    Isometric M A f ∧ Isometric N A g ∧ s = score (fun x y => A.proximity (f x) (g y) t)}

noncomputable def GH {X : Type u} {Y : Type v} {T : Norm}
    (M : Space X T) (N : Space Y T) (t : ℝ) : ℝ := sSup (insert 0 (ambientScores M N t))

lemma ambient_bounded {X : Type u} {Y : Type v} {T : Norm} [Nonempty X] [Nonempty Y]
    (M : Space X T) (N : Space Y T) {t : ℝ} (ht : 0 < t) :
    BddAbove (insert 0 (ambientScores M N t)) := by
  refine ⟨1, ?_⟩
  intro s hs
  rcases mem_insert_iff.mp hs with rfl | hs
  · norm_num
  obtain ⟨Z, A, f, g, _, _, rfl⟩ := hs
  exact (min_le_left ..).trans (directedScore_bounds (fun x y => A.mem_unit (f x) (g y) ht)).2

lemma near_of_GH_gt {X : Type u} {Y : Type v} {T : Norm} [Nonempty X] [Nonempty Y]
    {M : Space X T} {N : Space Y T} {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (h : r < GH M N t) : Near M N t r := by
  obtain ⟨s, hs, hrs⟩ :=
    (lt_csSup_iff (ambient_bounded M N ht) (insert_nonempty _ _)).mp h
  rcases mem_insert_iff.mp hs with rfl | hs
  · exact False.elim ((not_lt_of_ge hr) hrs)
  obtain ⟨Z, A, f, g, hf, hg, rfl⟩ := hs
  have h1 := hrs.trans_le (min_le_left ..)
  have h2 := hrs.trans_le (min_le_right ..)
  refine ⟨Z, A, f, g, hf, hg, ?_, ?_⟩
  · exact directedScore_gt (fun x y => A.mem_unit (f x) (g y) ht) h1
  · exact directedScore_gt (fun y x => A.mem_unit (f x) (g y) ht) h2

lemma near_le_GH {X : Type u} {Y : Type v} {T : Norm} [Nonempty X] [Nonempty Y]
    {M : Space X T} {N : Space Y T} {t r : ℝ} (ht : 0 < t)
    (h : Near M N t r) : r ≤ GH M N t := by
  obtain ⟨Z, A, f, g, hf, hg, h1, h2⟩ := h
  let k (x : X) (y : Y) := A.proximity (f x) (g y) t
  have h1' : r ≤ directedScore k :=
    directedScore_ge (fun x y => A.le_one (f x) (g y) ht)
      (fun x => (h1 x).imp (fun _ hxy => hxy.le))
  have h2' : r ≤ directedScore (Function.swap k) :=
    directedScore_ge (fun y x => A.le_one (f x) (g y) ht)
      (fun y => (h2 y).imp (fun _ hxy => hxy.le))
  have hm : score k ∈ insert 0 (ambientScores M N t) :=
    mem_insert_of_mem _ ⟨Z, A, f, g, hf, hg, rfl⟩
  exact (le_min h1' h2').trans (le_csSup (ambient_bounded M N ht) hm)

/-- Literal fuzzy Gromov–Hausdorff statement of Question 1. -/
theorem question_one_GH (W : ℕ → Type u) [∀ n, Nonempty (W n)]
    (C : ∀ n, Space (W n) minNorm) :
    ∃ a : Ioo (0 : ℝ) (1/2), ∀ n,
      GH (twoPoint a.val a.property.1 (a.property.2.trans (by norm_num))) (C n) 1 ≤ 3/4 := by
  obtain ⟨a, h⟩ := question_one W C
  refine ⟨a, fun n => le_of_not_gt (fun hg => ?_)⟩
  exact h n (near_of_GH_gt one_pos (by norm_num) hg)

/-- Literal fuzzy Gromov–Hausdorff statement of Question 2. -/
theorem question_two_GH {X : Type u} {T : Norm} [Nonempty X] (M : Space X T)
    (hcompact : @IsCompact X M.topology univ) {t r : ℝ} (ht : 0 < t) (hr : r < 1) :
    ∃ F : Finset X, F.Nonempty ∧ r < GH M (restrict M (F : Set X)) t := by
  obtain ⟨q, hrq, hq⟩ := exists_between hr
  obtain ⟨F, hF⟩ := finite_approximation M hcompact ht hq
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy, _⟩ := hF x
  let : Nonempty (↑(F : Set X)) := ⟨⟨y, hy⟩⟩
  have hn : Near M (restrict M (F : Set X)) t q := by
    refine ⟨X, M, id, Subtype.val, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro z
      obtain ⟨w, hw, hz⟩ := hF z
      exact ⟨⟨w, hw⟩, hz⟩
    · intro z
      exact ⟨z, (M.refl z ht) ▸ hq⟩
  exact ⟨F, ⟨y, hy⟩, hrq.trans_le (near_le_GH ht hn)⟩

#print axioms question_one_GH
#print axioms question_two_GH

end FuzzyGH
