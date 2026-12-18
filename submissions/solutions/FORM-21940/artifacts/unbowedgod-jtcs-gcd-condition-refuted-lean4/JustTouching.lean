import Mathlib

/-!
# The gcd condition of De Koninck and Kátai does not characterise just touching covering systems

Source: J.-M. De Koninck and I. Kátai, *On an open question regarding generalized number systems in
Euclidean spaces*, Annales Univ. Sci. Budapest., Sect. Comp. 52 (2021), 93-96.

Let `M = diag(m_1, …, m_k)` with `|m_j| > 1`, and let `A ∋ 0` be a complete residue system modulo
`M ℤ^k`.  The source shows that if `(A, M)` is a just touching covering system (JTCS), then the gcd
of the `j`-th coordinates of `A` is `1` for every `j`, and asks: *"Is this condition sufficient?"*

The answer is no, for every `k ≥ 2` and every such `M` (`gcd_condition_never_sufficient`).  It stays
no if the digits generate `ℤ^k` as a group (`generating_not_sufficient`, some `|m_j| ≥ 3`) and under
the source's hypothesis of distinct eigenvalues (`question_answer_distinct_eigenvalues`).  JTCS is
the definition of the source (Lebesgue measure of the overlaps of `H`), and the arithmetic form
`Γ - Γ ≠ ℤ^k` is proved separately.
-/

open MeasureTheory Set Filter Topology

namespace JustTouching

variable {k : ℕ}

/-- `A` is a complete residue system modulo `M ℤ^k` containing `0`. -/
structure IsDigitSystem (M : Matrix (Fin k) (Fin k) ℤ) (A : Finset (Fin k → ℤ)) : Prop where
  zero_mem : (0 : Fin k → ℤ) ∈ A
  residues : ∀ n : Fin k → ℤ, ∃! a, a ∈ A ∧ ∃ z : Fin k → ℤ, n - a = M.mulVec z

/-- The set `H = { ∑_{ν ≥ 1} M^{-ν} c_ν : c_ν ∈ A }`. -/
def tile (M : Matrix (Fin k) (Fin k) ℤ) (A : Finset (Fin k → ℤ)) : Set (Fin k → ℝ) :=
  {x | ∃ c : ℕ → Fin k → ℤ, (∀ ν, c ν ∈ A) ∧
    HasSum (fun ν => (((M.map (Int.cast : ℤ → ℝ))⁻¹) ^ (ν + 1)).mulVec
      (fun j => ((c ν j : ℤ) : ℝ))) x}

/-- The translate `S + n` of a set by an integer vector. -/
def shift (n : Fin k → ℤ) (S : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  {x | (fun j => x j - (n j : ℝ)) ∈ S}

/-- Just touching covering system: different integer translates of `H` overlap in measure `0`. -/
def IsJTCS (M : Matrix (Fin k) (Fin k) ℤ) (A : Finset (Fin k → ℤ)) : Prop :=
  ∀ n₁ n₂ : Fin k → ℤ, n₁ ≠ n₂ →
    volume (shift n₁ (tile M A) ∩ shift n₂ (tile M A)) = 0

/-- The set `Γ - Γ`: all `∑_{j=0}^{h} M^j d_j` with `d_j ∈ A - A`. -/
def diffReps (M : Matrix (Fin k) (Fin k) ℤ) (A : Finset (Fin k → ℤ)) : Set (Fin k → ℤ) :=
  {n | ∃ h : ℕ, ∃ c d : ℕ → Fin k → ℤ, (∀ ν, c ν ∈ A) ∧ (∀ ν, d ν ∈ A) ∧
    n = ∑ ν ∈ Finset.range (h + 1), (M ^ ν).mulVec (c ν - d ν)}

/-! ### One-dimensional expansions with digits `0, …, |m| - 1` -/

lemma exists_interval (m : ℤ) (hm : 2 ≤ |m|) :
    ∃ l : ℝ, ∀ y : ℝ, l ≤ y → y ≤ l + 1 →
      ∃ c : ℤ, 0 ≤ c ∧ c < |m| ∧ l ≤ m * y - c ∧ m * y - c ≤ l + 1 := by
  have key : ∀ l : ℝ, (∀ y : ℝ, l ≤ y → y ≤ l + 1 → l ≤ m * y ∧ m * y ≤ l + (|m| : ℤ)) →
      ∀ y : ℝ, l ≤ y → y ≤ l + 1 →
      ∃ c : ℤ, 0 ≤ c ∧ c < |m| ∧ l ≤ m * y - c ∧ m * y - c ≤ l + 1 := by
    intro l hl y hy1 hy2
    obtain ⟨h1, h2⟩ := hl y hy1 hy2
    rcases lt_or_ge ⌊m * y - l⌋ |m| with h | h
    · refine ⟨⌊m * y - l⌋, Int.floor_nonneg.2 (by linarith), h, ?_, ?_⟩
      · have := Int.floor_le (m * y - l); linarith
      · have := Int.lt_floor_add_one (m * y - l); linarith
    · refine ⟨|m| - 1, by linarith, by linarith, ?_, ?_⟩
      · have h3 : ((|m| : ℤ) : ℝ) ≤ m * y - l := Int.le_floor.1 h
        push_cast at h3 ⊢; linarith
      · push_cast at h2 ⊢; linarith
  rcases le_or_gt 0 m with h0 | h0
  · refine ⟨0, key 0 ?_⟩
    intro y h1 h2
    rw [abs_of_nonneg h0]
    have : (0 : ℝ) ≤ m := by exact_mod_cast h0
    constructor
    · positivity
    · nlinarith
  · set a : ℝ := -(m : ℝ) with ha
    have hm' : |m| = -m := abs_of_neg h0
    have ha2 : (2 : ℝ) ≤ a := by
      rw [ha]; rw [hm'] at hm; exact_mod_cast hm
    refine ⟨-(a / (a + 1)), key _ ?_⟩
    intro y h1 h2
    have hma : (m : ℝ) = -a := by rw [ha]; ring
    have e1 : a / (a + 1) * (a + 1) = a := by field_simp
    rw [hm']; push_cast; rw [hma]
    set t := a / (a + 1)
    constructor
    · nlinarith
    · nlinarith

/-- Every real is an integer plus `∑ c_ν m^{-(ν+1)}` with digits `0 ≤ c_ν < |m|`. -/
lemma exists_expansion (m : ℤ) (hm : 2 ≤ |m|) (x : ℝ) :
    ∃ (n : ℤ) (c : ℕ → ℤ), (∀ ν, 0 ≤ c ν ∧ c ν < |m|) ∧
      HasSum (fun ν => (c ν : ℝ) / (m : ℝ) ^ (ν + 1)) (x - n) := by
  obtain ⟨l, hl⟩ := exists_interval m hm
  have hm0 : (m : ℝ) ≠ 0 := by
    have : m ≠ 0 := by rintro rfl; simp at hm
    exact_mod_cast this
  have hmabs : (2 : ℝ) ≤ |(m : ℝ)| := by
    have : ((2 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast hm
    simpa using this
  choose! dg hdg using hl
  let s : ℕ → ℝ := fun N => Nat.rec (x - ⌊x - l⌋) (fun _ y => m * y - dg y) N
  have s0 : s 0 = x - ⌊x - l⌋ := rfl
  have sS : ∀ N, s (N + 1) = m * s N - dg (s N) := fun N => rfl
  have hs : ∀ N, l ≤ s N ∧ s N ≤ l + 1 := by
    intro N
    induction N with
    | zero =>
      rw [s0]
      have h1 := Int.floor_le (x - l)
      have h2 := Int.lt_floor_add_one (x - l)
      constructor <;> linarith
    | succ N ih =>
      rw [sS]
      exact ⟨(hdg _ ih.1 ih.2).2.2.1, (hdg _ ih.1 ih.2).2.2.2⟩
  have hc : ∀ ν, 0 ≤ dg (s ν) ∧ dg (s ν) < |m| := fun ν =>
    ⟨(hdg _ (hs ν).1 (hs ν).2).1, (hdg _ (hs ν).1 (hs ν).2).2.1⟩
  refine ⟨⌊x - l⌋, fun ν => dg (s ν), hc, ?_⟩
  have hsum : Summable (fun ν => (dg (s ν) : ℝ) / (m : ℝ) ^ (ν + 1)) := by
    have hg : Summable (fun ν : ℕ => (1 / |(m : ℝ)|) ^ ν) :=
      summable_geometric_of_lt_one (by positivity) (by
        rw [div_lt_one (by linarith)]; linarith)
    refine Summable.of_norm_bounded hg ?_
    intro ν
    rw [Real.norm_eq_abs, abs_div, abs_pow, div_pow, one_pow, pow_succ]
    have h1 : |(dg (s ν) : ℝ)| ≤ |(m : ℝ)| := by
      rw [abs_of_nonneg (by exact_mod_cast (hc ν).1)]
      have : ((dg (s ν) : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast (hc ν).2.le
      simpa using this
    have hp : 0 < |(m : ℝ)| := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (|(m : ℝ)| ^ ν)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [hsum.hasSum_iff_tendsto_nat]
  have hpart : ∀ N, ∑ ν ∈ Finset.range N, (dg (s ν) : ℝ) / (m : ℝ) ^ (ν + 1)
      = (x - ⌊x - l⌋) - s N / (m : ℝ) ^ N := by
    intro N
    induction N with
    | zero => simp [s0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, sS]
      field_simp
      ring
  simp_rw [hpart]
  have hz : Tendsto (fun N => s N / (m : ℝ) ^ N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N => (|l| + 1) * (1 / |(m : ℝ)|) ^ N) ?_ ?_
    · intro N
      rw [Real.norm_eq_abs, abs_div, abs_pow, div_pow, one_pow, mul_one_div]
      gcongr
      rw [abs_le]
      have := neg_abs_le l
      have := le_abs_self l
      constructor <;> linarith [(hs N).1, (hs N).2]
    · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / |(m : ℝ)|) (by positivity)
        (by rw [div_lt_one (by linarith)]; linarith)).const_mul (|l| + 1)
      simpa using this
  simpa using (tendsto_const_nhds (x := x - (⌊x - l⌋ : ℝ))).sub hz

/-! ### The construction -/

section Construction

variable (m : Fin k → ℤ) (i₀ i₁ : Fin k)

/-- Extra term of the digit in coordinate `i₁`: `1` when the digit in coordinate `i₀` is the
largest one, `0` otherwise. -/
def bump (a : ℤ) : ℤ := if a = |m i₀| - 1 then 1 else 0

/-- Replace coordinate `i₁` of a standard digit by `bump + (|m i₁| + 1) * digit`. -/
def twist (d : Fin k → ℤ) : Fin k → ℤ :=
  Function.update d i₁ (bump m i₀ (d i₀) + (|m i₁| + 1) * d i₁)

/-- Standard digits: `0 ≤ d_j < |m_j|` in every coordinate. -/
def box : Finset (Fin k → ℤ) := Fintype.piFinset (fun j => Finset.Ico 0 |m j|)

/-- The digit set of the counterexample. -/
def digits : Finset (Fin k → ℤ) := (box m).image (twist m i₀ i₁)

variable {m i₀ i₁}

lemma mem_box {d : Fin k → ℤ} : d ∈ box m ↔ ∀ j, 0 ≤ d j ∧ d j < |m j| := by
  simp [box, Fintype.mem_piFinset]

lemma twist_of_ne {d : Fin k → ℤ} {j : Fin k} (h : j ≠ i₁) : twist m i₀ i₁ d j = d j := by
  simp [twist, h]

lemma twist_self (d : Fin k → ℤ) :
    twist m i₀ i₁ d i₁ = bump m i₀ (d i₀) + (|m i₁| + 1) * d i₁ := by
  simp [twist]

lemma mem_digits {a : Fin k → ℤ} : a ∈ digits m i₀ i₁ ↔ ∃ d ∈ box m, twist m i₀ i₁ d = a := by
  simp [digits]

lemma twist_injective (h01 : i₀ ≠ i₁) : Function.Injective (twist m i₀ i₁) := by
  intro d e h
  have hne : ∀ j, j ≠ i₁ → d j = e j := fun j hj => by
    have := congrFun h j
    rwa [twist_of_ne hj, twist_of_ne hj] at this
  funext j
  by_cases hj : j = i₁
  · subst hj
    have := congrFun h j
    rw [twist_self, twist_self, hne i₀ h01] at this
    have h2 : (|m j| + 1) * d j = (|m j| + 1) * e j := by linarith
    exact mul_left_cancel₀ (by positivity) h2
  · exact hne j hj

lemma card_digits (h01 : i₀ ≠ i₁) :
    ((digits m i₀ i₁).card : ℤ) = |(Matrix.diagonal m).det| := by
  rw [digits, Finset.card_image_of_injective _ (twist_injective h01), box,
    Fintype.card_piFinset, Matrix.det_diagonal, Finset.abs_prod]
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

lemma zero_mem_digits (hm : ∀ j, 2 ≤ |m j|) : (0 : Fin k → ℤ) ∈ digits m i₀ i₁ := by
  refine mem_digits.2 ⟨0, mem_box.2 fun j => ⟨le_rfl, by have := hm j; simp only [Pi.zero_apply]; omega⟩, ?_⟩
  funext j
  by_cases hj : j = i₁
  · subst hj
    rw [twist_self]
    have := hm i₀
    have h : (0 : ℤ) ≠ |m i₀| - 1 := by omega
    simp [bump, h]
  · rw [twist_of_ne hj]

lemma mulVec_diag_iff {n a : Fin k → ℤ} :
    (∃ z : Fin k → ℤ, n - a = (Matrix.diagonal m).mulVec z) ↔ ∀ j, m j ∣ n j - a j := by
  constructor
  · rintro ⟨z, hz⟩ j
    have := congrFun hz j
    rw [Matrix.mulVec_diagonal, Pi.sub_apply] at this
    exact ⟨z j, this⟩
  · intro h
    choose z hz using h
    refine ⟨z, funext fun j => ?_⟩
    rw [Matrix.mulVec_diagonal, Pi.sub_apply, hz j]

lemma twist_sub_dvd (d : Fin k → ℤ) :
    m i₁ ∣ twist m i₀ i₁ d i₁ - (bump m i₀ (d i₀) + d i₁) := by
  rw [twist_self]
  have : bump m i₀ (d i₀) + (|m i₁| + 1) * d i₁ - (bump m i₀ (d i₀) + d i₁) = |m i₁| * d i₁ := by
    ring
  rw [this]
  exact Dvd.dvd.mul_right ((dvd_abs _ _).2 dvd_rfl) _

theorem isDigitSystem (h01 : i₀ ≠ i₁) (hm : ∀ j, 2 ≤ |m j|) :
    IsDigitSystem (Matrix.diagonal m) (digits m i₀ i₁) := by
  refine ⟨zero_mem_digits hm, fun n => ?_⟩
  have hpos : ∀ j, (0 : ℤ) < |m j| := fun j => by have := hm j; omega
  set d : Fin k → ℤ := Function.update (fun j => n j % |m j|) i₁
    ((n i₁ - bump m i₀ (n i₀ % |m i₀|)) % |m i₁|) with hd
  have hd_ne : ∀ j, j ≠ i₁ → d j = n j % |m j| := fun j hj => by simp [hd, hj]
  have hd_self : d i₁ = (n i₁ - bump m i₀ (n i₀ % |m i₀|)) % |m i₁| := by simp [hd]
  have hdbox : d ∈ box m := mem_box.2 fun j => by
    by_cases hj : j = i₁
    · subst hj
      rw [hd_self]
      exact ⟨Int.emod_nonneg _ (hpos j).ne', Int.emod_lt_of_pos _ (hpos j)⟩
    · rw [hd_ne j hj]
      exact ⟨Int.emod_nonneg _ (hpos j).ne', Int.emod_lt_of_pos _ (hpos j)⟩
  refine ⟨twist m i₀ i₁ d, ⟨mem_digits.2 ⟨d, hdbox, rfl⟩, mulVec_diag_iff.2 fun j => ?_⟩, ?_⟩
  · by_cases hj : j = i₁
    · subst hj
      have h1 := twist_sub_dvd (m := m) (i₀ := i₀) (i₁ := j) d
      have h2 : m j ∣ n j - (bump m i₀ (d i₀) + d j) := by
        rw [hd_self, hd_ne i₀ h01]
        have := Int.emod_emod_of_dvd
        have h3 : |m j| ∣ (n j - bump m i₀ (n i₀ % |m i₀|))
            - (n j - bump m i₀ (n i₀ % |m i₀|)) % |m j| := Int.dvd_self_sub_emod
        have h4 := (abs_dvd _ _).1 h3
        have e : n j - (bump m i₀ (n i₀ % |m i₀|) + (n j - bump m i₀ (n i₀ % |m i₀|)) % |m j|)
          = (n j - bump m i₀ (n i₀ % |m i₀|))
            - (n j - bump m i₀ (n i₀ % |m i₀|)) % |m j| := by ring
        rw [e]; exact h4
      have := dvd_sub h2 h1
      have e : n j - (bump m i₀ (d i₀) + d j) - (twist m i₀ j d j - (bump m i₀ (d i₀) + d j))
        = n j - twist m i₀ j d j := by ring
      rwa [e] at this
    · rw [twist_of_ne hj, hd_ne j hj]
      exact (abs_dvd _ _).1 Int.dvd_self_sub_emod
  · rintro a ⟨ha, hz⟩
    obtain ⟨e, he, rfl⟩ := mem_digits.1 ha
    have hz' := mulVec_diag_iff.1 hz
    have hebox := mem_box.1 he
    have huniq : ∀ (j : Fin k) (u v : ℤ), 0 ≤ v → v < |m j| → m j ∣ u - v → v = u % |m j| := by
      intro j u v h1 h2 h3
      have h4 : |m j| ∣ u - v := (abs_dvd _ _).2 h3
      refine (Int.emod_eq_of_lt h1 h2).symm.trans ?_
      exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h4)).symm
    have hne : ∀ j, j ≠ i₁ → e j = d j := fun j hj => by
      rw [hd_ne j hj]
      have := hz' j
      rw [twist_of_ne hj] at this
      exact huniq j _ _ (hebox j).1 (hebox j).2 this
    congr 1
    funext j
    by_cases hj : j = i₁
    · subst hj
      rw [hd_self]
      refine huniq j _ _ (hebox j).1 (hebox j).2 ?_
      have h1 := hz' j
      have h2 := twist_sub_dvd (m := m) (i₀ := i₀) (i₁ := j) e
      have := dvd_add h1 h2
      rw [hne i₀ h01, hd_ne i₀ h01] at this
      have e : n j - twist m i₀ j e j + (twist m i₀ j e j - (bump m i₀ (n i₀ % |m i₀|) + e j))
        = n j - bump m i₀ (n i₀ % |m i₀|) - e j := by ring
      rwa [e] at this
    · exact hne j hj

/-- The gcd condition of De Koninck and Kátai holds in every coordinate. -/
theorem gcd_digits (h01 : i₀ ≠ i₁) (hm : ∀ j, 2 ≤ |m j|) (j : Fin k) :
    (digits m i₀ i₁).gcd (fun a => a j) = 1 := by
  have hone : ∃ a ∈ digits m i₀ i₁, a j = 1 := by
    by_cases hj : j = i₁
    · subst hj
      refine ⟨_, mem_digits.2 ⟨Function.update 0 i₀ (|m i₀| - 1), mem_box.2 fun i => ?_, rfl⟩, ?_⟩
      · by_cases hi : i = i₀
        · subst hi; have := hm i; simp; omega
        · rw [Function.update_of_ne hi]
          exact ⟨le_rfl, by have := hm i; simp only [Pi.zero_apply]; omega⟩
      · rw [twist_self]; simp [bump, h01.symm]
    · refine ⟨_, mem_digits.2 ⟨Function.update 0 j 1, mem_box.2 fun i => ?_, rfl⟩, ?_⟩
      · by_cases hi : i = j
        · subst hi; have := hm i; simp; omega
        · rw [Function.update_of_ne hi]
          exact ⟨le_rfl, by have := hm i; simp only [Pi.zero_apply]; omega⟩
      · rw [twist_of_ne hj]; simp
  obtain ⟨a, ha, h1⟩ := hone
  have := Finset.gcd_dvd (f := fun a : Fin k → ℤ => a j) ha
  rw [h1] at this
  have hn : normalize ((digits m i₀ i₁).gcd fun a => a j) = (digits m i₀ i₁).gcd fun a => a j :=
    Finset.normalize_gcd
  rw [← hn]
  exact normalize_eq_one.2 (isUnit_of_dvd_one this)

/-- If `|m i₀| ≥ 3`, the digits even generate `ℤ^k` as a group. -/
theorem closure_digits (h01 : i₀ ≠ i₁) (hm : ∀ j, 2 ≤ |m j|) (h3 : 3 ≤ |m i₀|) :
    AddSubgroup.closure ((digits m i₀ i₁ : Finset (Fin k → ℤ)) : Set (Fin k → ℤ)) = ⊤ := by
  set G := AddSubgroup.closure ((digits m i₀ i₁ : Finset (Fin k → ℤ)) : Set (Fin k → ℤ))
  have hbox : ∀ (j : Fin k) (v : ℤ), 0 ≤ v → v < |m j| →
      twist m i₀ i₁ (Function.update 0 j v) ∈ G := fun j v h0 h1 => by
    refine AddSubgroup.subset_closure (Finset.mem_coe.2 (mem_digits.2 ⟨_, mem_box.2 fun i => ?_, rfl⟩))
    by_cases hi : i = j
    · subst hi; simp [h0, h1]
    · rw [Function.update_of_ne hi]
      exact ⟨le_rfl, by have := hm i; simp only [Pi.zero_apply]; omega⟩
  have hb0 : bump m i₀ 0 = 0 := by
    have h : (0 : ℤ) ≠ |m i₀| - 1 := by omega
    simp [bump, h]
  have hb1 : bump m i₀ 1 = 0 := by
    have h : (1 : ℤ) ≠ |m i₀| - 1 := by omega
    simp [bump, h]
  -- unit vectors away from `i₁`
  have hunit : ∀ j, j ≠ i₁ → Pi.single j (1 : ℤ) ∈ G := by
    intro j hj
    have h := hbox j 1 (by norm_num) (by have := hm j; omega)
    have e : twist m i₀ i₁ (Function.update 0 j 1) = Pi.single j (1 : ℤ) := by
      funext i
      by_cases hi : i = i₁
      · subst hi
        rw [twist_self]
        have h1 : (Function.update (0 : Fin k → ℤ) j 1) i = 0 := by simp [hj.symm]
        rw [h1]
        have h2 : bump m i₀ ((Function.update (0 : Fin k → ℤ) j 1) i₀) = 0 := by
          by_cases hj0 : j = i₀
          · subst hj0; simpa using hb1
          · rw [Function.update_of_ne (Ne.symm hj0)]; simpa using hb0
        rw [h2]; simp [hj.symm]
      · rw [twist_of_ne hi]; rfl
    rwa [e] at h
  have hone : Pi.single i₁ (1 : ℤ) ∈ G := by
    have h := hbox i₀ (|m i₀| - 1) (by omega) (by omega)
    have h' := G.sub_mem h (G.zsmul_mem (hunit i₀ h01) (|m i₀| - 1))
    have e : twist m i₀ i₁ (Function.update 0 i₀ (|m i₀| - 1))
        - (|m i₀| - 1) • Pi.single i₀ (1 : ℤ) = Pi.single i₁ (1 : ℤ) := by
      funext i
      rw [Pi.sub_apply, Pi.smul_apply]
      by_cases hi : i = i₁
      · subst hi
        rw [twist_self]; simp [bump, h01.symm]
      · rw [twist_of_ne hi]
        by_cases hi0 : i = i₀
        · subst hi0; simp [hi]
        · simp [hi, hi0]
    rwa [e] at h'
  rw [eq_top_iff]
  intro v _
  have : v = ∑ j, v j • Pi.single j (1 : ℤ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  refine AddSubgroup.sum_mem _ fun j _ => G.zsmul_mem ?_ _
  by_cases hj : j = i₁
  · subst hj; exact hone
  · exact hunit j hj

end Construction

/-! ### The tile of a diagonal matrix, coordinate by coordinate -/

lemma mem_tile_diagonal {m : Fin k → ℤ} (hm : ∀ j, m j ≠ 0) {A : Finset (Fin k → ℤ)}
    {x : Fin k → ℝ} :
    x ∈ tile (Matrix.diagonal m) A ↔ ∃ c : ℕ → Fin k → ℤ, (∀ ν, c ν ∈ A) ∧
      ∀ j, HasSum (fun ν => (c ν j : ℝ) / (m j : ℝ) ^ (ν + 1)) (x j) := by
  have hmap : (Matrix.diagonal m).map (Int.cast : ℤ → ℝ)
      = Matrix.diagonal (fun j => (m j : ℝ)) := by
    rw [Matrix.diagonal_map (by simp)]
  have hinv : (Matrix.diagonal (fun j => (m j : ℝ)))⁻¹
      = Matrix.diagonal (fun j => (m j : ℝ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    exact mul_inv_cancel₀ (by exact_mod_cast hm j)
  have hterm : ∀ (c : ℕ → Fin k → ℤ) (ν : ℕ) (j : Fin k),
      (((((Matrix.diagonal m).map (Int.cast : ℤ → ℝ))⁻¹) ^ (ν + 1)).mulVec
        (fun j => ((c ν j : ℤ) : ℝ))) j = (c ν j : ℝ) / (m j : ℝ) ^ (ν + 1) := by
    intro c ν j
    rw [hmap, hinv, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply, inv_pow]
    field_simp
  simp only [tile, mem_ofPred_eq]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [Pi.hasSum]
  refine forall_congr' fun j => ?_
  simp_rw [hterm]

/-! ### Covering by a proper sublattice -/

section Coordinates

variable {m : Fin k → ℤ} {i₀ i₁ : Fin k}

/-- Integer vectors whose coordinate `i₁` is a multiple of `|m i₁| + 1`. -/
def sub (m : Fin k → ℤ) (i₁ : Fin k) (n : Fin k → ℤ) : Fin k → ℤ :=
  Function.update n i₁ ((|m i₁| + 1) * n i₁)

/-- The translates of `H` by a proper sublattice already cover the whole space. -/
theorem covering (h01 : i₀ ≠ i₁) (hm : ∀ j, 2 ≤ |m j|) (x : Fin k → ℝ) :
    ∃ n : Fin k → ℤ, x ∈ shift (sub m i₁ n) (tile (Matrix.diagonal m) (digits m i₀ i₁)) := by
  have hm0 : ∀ j, m j ≠ 0 := fun j h => by have := hm j; rw [h] at this; simp at this
  choose N c hc hcs using fun j => exists_expansion (m j) (hm j) (x j)
  set q : ℝ := ((|m i₁| + 1 : ℤ) : ℝ) with hq
  have hq0 : q ≠ 0 := by
    have : (|m i₁| + 1 : ℤ) ≠ 0 := by positivity
    rw [hq]
    exact Int.cast_ne_zero.2 this
  -- the contribution of the extra terms
  have hbs : Summable (fun ν => (bump m i₀ (c i₀ ν) : ℝ) / (m i₁ : ℝ) ^ (ν + 1)) := by
    have hmabs : (2 : ℝ) ≤ |(m i₁ : ℝ)| := by
      have : ((2 : ℤ) : ℝ) ≤ ((|m i₁| : ℤ) : ℝ) := by exact_mod_cast hm i₁
      simpa using this
    have hg : Summable (fun ν : ℕ => (1 / |(m i₁ : ℝ)|) ^ ν) :=
      summable_geometric_of_lt_one (by positivity) (by
        rw [div_lt_one (by linarith)]; linarith)
    refine Summable.of_norm_bounded hg fun ν => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, div_pow, one_pow, pow_succ]
    have h1 : |(bump m i₀ (c i₀ ν) : ℝ)| ≤ |(m i₁ : ℝ)| := by
      unfold bump; split_ifs <;> simp <;> linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (|(m i₁ : ℝ)| ^ ν)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  set g : ℝ := ∑' ν, (bump m i₀ (c i₀ ν) : ℝ) / (m i₁ : ℝ) ^ (ν + 1) with hg
  obtain ⟨n₁, e, he, hes⟩ := exists_expansion (m i₁) (hm i₁) ((x i₁ - g) / q)
  -- the standard digits that get twisted
  let d : ℕ → Fin k → ℤ := fun ν => Function.update (fun j => c j ν) i₁ (e ν)
  have hd_ne : ∀ ν j, j ≠ i₁ → d ν j = c j ν := fun ν j hj => by simp [d, hj]
  have hd_self : ∀ ν, d ν i₁ = e ν := fun ν => by simp [d]
  refine ⟨Function.update N i₁ n₁, ?_⟩
  simp only [shift, mem_ofPred_eq]
  rw [mem_tile_diagonal hm0]
  refine ⟨fun ν => twist m i₀ i₁ (d ν), fun ν => mem_digits.2 ⟨d ν, mem_box.2 fun j => ?_, rfl⟩,
    fun j => ?_⟩
  · by_cases hj : j = i₁
    · subst hj; rw [hd_self]; exact he ν
    · rw [hd_ne ν j hj]; exact hc j ν
  · by_cases hj : j = i₁
    · subst hj
      have h1 := hbs.hasSum.add (hes.mul_left q)
      have e1 : g + q * ((x j - g) / q - n₁)
          = x j - ((sub m j (Function.update N j n₁)) j : ℝ) := by
        simp only [sub, Function.update_self]
        rw [Int.cast_mul, ← hq]
        field_simp
        ring
      rw [← hg, e1] at h1
      refine h1.congr_fun ?_
      intro ν
      beta_reduce
      rw [twist_self, hd_self, hd_ne ν i₀ h01]
      rw [Int.cast_add, Int.cast_mul, ← hq]
      ring
    · have e1 : x j - ((sub m i₁ (Function.update N i₁ n₁)) j : ℝ) = x j - N j := by
        simp [sub, hj]
      rw [e1]
      refine (hcs j).congr_fun ?_
      intro ν
      beta_reduce
      rw [twist_of_ne hj, hd_ne ν j hj]

lemma volume_shift (n : Fin k → ℤ) (S : Set (Fin k → ℝ)) : volume (shift n S) = volume S := by
  have : shift n S = (fun x => x + fun j => -(n j : ℝ)) ⁻¹' S := by
    ext x
    simp only [shift, mem_ofPred_eq, mem_preimage]
    rfl
  rw [this, measure_preimage_add_right]

/-- The unit vector `e_{i₁}` is not in the sublattice. -/
lemma single_ne_sub (hm : ∀ j, 2 ≤ |m j|) (n : Fin k → ℤ) :
    (Pi.single i₁ (1 : ℤ) : Fin k → ℤ) ≠ sub m i₁ n := by
  intro h
  have h1 := congrFun h i₁
  simp only [Pi.single_eq_same, sub, Function.update_self] at h1
  have h2 : (|m i₁| + 1) ∣ (1 : ℤ) := ⟨_, h1⟩
  have h3 := Int.le_of_dvd one_pos h2
  have := hm i₁
  omega

theorem not_isJTCS (h01 : i₀ ≠ i₁) (hm : ∀ j, 2 ≤ |m j|) :
    ¬ IsJTCS (Matrix.diagonal m) (digits m i₀ i₁) := by
  intro hJ
  set H := tile (Matrix.diagonal m) (digits m i₀ i₁) with hH
  have hcov : (⋃ n : Fin k → ℤ, shift (sub m i₁ n) H) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 (covering h01 hm x)
  have h0 : volume (shift (Pi.single i₁ (1 : ℤ)) H) = 0 := by
    have : shift (Pi.single i₁ (1 : ℤ)) H
        = ⋃ n : Fin k → ℤ, (shift (Pi.single i₁ (1 : ℤ)) H ∩ shift (sub m i₁ n) H) := by
      rw [← inter_iUnion, hcov, inter_univ]
    rw [this, measure_iUnion_null_iff]
    exact fun n => hJ _ _ (single_ne_sub hm n)
  rw [volume_shift] at h0
  have h1 : volume (univ : Set (Fin k → ℝ)) = 0 := by
    rw [← hcov, measure_iUnion_null_iff]
    intro n
    rw [volume_shift, h0]
  exact IsOpen.measure_ne_zero volume isOpen_univ univ_nonempty h1

/-! ### The arithmetic form: `Γ - Γ ≠ ℤ^k` -/

lemma sum_pow_eq_zero {b : ℤ} (hb : 2 ≤ |b|) : ∀ (N : ℕ) (u v : ℕ → ℤ),
    (∀ ν, 0 ≤ u ν ∧ u ν < |b|) → (∀ ν, 0 ≤ v ν ∧ v ν < |b|) →
    ∑ ν ∈ Finset.range N, b ^ ν * (u ν - v ν) = 0 → ∀ ν < N, u ν = v ν := by
  intro N
  induction N with
  | zero => intro u v _ _ _ ν hν; omega
  | succ N ih =>
    intro u v hu hv hs
    rw [Finset.sum_range_succ'] at hs
    have e : ∑ ν ∈ Finset.range N, b ^ (ν + 1) * (u (ν + 1) - v (ν + 1))
        = b * ∑ ν ∈ Finset.range N, b ^ ν * (u (ν + 1) - v (ν + 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [e, pow_zero, one_mul] at hs
    have hd : |b| ∣ u 0 - v 0 := by
      rw [abs_dvd]
      exact ⟨-∑ ν ∈ Finset.range N, b ^ ν * (u (ν + 1) - v (ν + 1)), by linarith⟩
    have h00 : u 0 = v 0 := by
      have := Int.eq_zero_of_abs_lt_dvd hd (by
        rw [abs_lt]
        constructor <;> linarith [(hu 0).1, (hu 0).2, (hv 0).1, (hv 0).2])
      linarith
    rw [h00, sub_self, add_zero] at hs
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    have hs' := (mul_eq_zero.1 hs).resolve_left hb0
    have := ih (fun ν => u (ν + 1)) (fun ν => v (ν + 1)) (fun ν => hu _) (fun ν => hv _) hs'
    intro ν hν
    cases ν with
    | zero => exact h00
    | succ ν => exact this ν (by omega)

theorem single_notMem_diffReps (h01 : i₀ ≠ i₁) (hm : ∀ j, 2 ≤ |m j|) :
    (Pi.single i₁ (1 : ℤ) : Fin k → ℤ) ∉ diffReps (Matrix.diagonal m) (digits m i₀ i₁) := by
  rintro ⟨h, c, d, hc, hd, hn⟩
  choose u hu huc using fun ν => mem_digits.1 (hc ν)
  choose v hv hvd using fun ν => mem_digits.1 (hd ν)
  have hcoord : ∀ j, (Pi.single i₁ (1 : ℤ) : Fin k → ℤ) j
      = ∑ ν ∈ Finset.range (h + 1), m j ^ ν * (c ν j - d ν j) := by
    intro j
    rw [hn, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply, Pi.sub_apply]
  have h0 := hcoord i₀
  rw [Pi.single_eq_of_ne h01] at h0
  have huv : ∀ ν < h + 1, u ν i₀ = v ν i₀ := by
    refine sum_pow_eq_zero (hm i₀) (h + 1) (fun ν => u ν i₀) (fun ν => v ν i₀)
      (fun ν => mem_box.1 (hu ν) i₀) (fun ν => mem_box.1 (hv ν) i₀) ?_
    rw [h0]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← huc ν, ← hvd ν, twist_of_ne h01, twist_of_ne h01]
  have h1 := hcoord i₁
  rw [Pi.single_eq_same] at h1
  have hdvd : (|m i₁| + 1) ∣ ∑ ν ∈ Finset.range (h + 1), m i₁ ^ ν * (c ν i₁ - d ν i₁) := by
    refine Finset.dvd_sum fun ν hν => ?_
    rw [← huc ν, ← hvd ν, twist_self, twist_self, huv ν (Finset.mem_range.1 hν)]
    refine Dvd.dvd.mul_left ?_ _
    exact ⟨u ν i₁ - v ν i₁, by ring⟩
  rw [← h1] at hdvd
  have h3 := Int.le_of_dvd one_pos hdvd
  have := hm i₁
  omega

end Coordinates

/-! ### Answers to the question of De Koninck and Kátai -/

/-- For every dimension `k ≥ 2` and every integer diagonal matrix with `|m_j| > 1` there is a
complete residue system whose coordinates satisfy all the gcd conditions, but which is not a just
touching covering system. -/
theorem gcd_condition_never_sufficient (k : ℕ) (hk : 2 ≤ k) (m : Fin k → ℤ)
    (hm : ∀ j, 1 < |m j|) :
    ∃ A : Finset (Fin k → ℤ),
      IsDigitSystem (Matrix.diagonal m) A ∧
      (A.card : ℤ) = |(Matrix.diagonal m).det| ∧
      (∀ j, A.gcd (fun a => a j) = 1) ∧
      ¬ IsJTCS (Matrix.diagonal m) A ∧
      diffReps (Matrix.diagonal m) A ≠ univ := by
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
  have hm' : ∀ j, 2 ≤ |m j| := fun j => hm j
  refine ⟨digits m ⟨0, by omega⟩ ⟨1, by omega⟩, isDigitSystem h01 hm', card_digits h01,
    gcd_digits h01 hm', not_isJTCS h01 hm', fun h => ?_⟩
  exact single_notMem_diffReps h01 hm' (h ▸ mem_univ _)

/-- Even the stronger condition that the digits generate the whole group `ℤ^k` is not sufficient,
for every diagonal matrix with an entry of absolute value at least `3`. -/
theorem generating_not_sufficient (k : ℕ) (hk : 2 ≤ k) (m : Fin k → ℤ)
    (hm : ∀ j, 1 < |m j|) (h3 : ∃ j, 3 ≤ |m j|) :
    ∃ A : Finset (Fin k → ℤ),
      IsDigitSystem (Matrix.diagonal m) A ∧
      AddSubgroup.closure (A : Set (Fin k → ℤ)) = ⊤ ∧
      (∀ j, A.gcd (fun a => a j) = 1) ∧
      ¬ IsJTCS (Matrix.diagonal m) A ∧
      diffReps (Matrix.diagonal m) A ≠ univ := by
  obtain ⟨i₀, hi₀⟩ := h3
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  obtain ⟨i₁, hi₁⟩ := exists_ne i₀
  have hm' : ∀ j, 2 ≤ |m j| := fun j => hm j
  refine ⟨digits m i₀ i₁, isDigitSystem hi₁.symm hm', closure_digits hi₁.symm hm' hi₀,
    gcd_digits hi₁.symm hm', not_isJTCS hi₁.symm hm', fun h => ?_⟩
  exact single_notMem_diffReps hi₁.symm hm' (h ▸ mem_univ _)

/-- The question as asked: "Is this condition sufficient?"  No. -/
theorem question_answer :
    ¬ ∀ (k : ℕ) (m : Fin k → ℤ) (A : Finset (Fin k → ℤ)),
      (∀ j, 1 < |m j|) → IsDigitSystem (Matrix.diagonal m) A →
      (∀ j, A.gcd (fun a => a j) = 1) → IsJTCS (Matrix.diagonal m) A := by
  intro h
  obtain ⟨A, hA, -, hg, hJ, -⟩ := gcd_condition_never_sufficient 2 le_rfl ![3, 2]
    (by intro j; fin_cases j <;> simp)
  exact hJ (h 2 ![3, 2] A (by intro j; fin_cases j <;> simp) hA hg)

/-- The answer stays negative under the standing hypotheses of Section 2 of the source: `M` has
`k` distinct eigenvalues with `|λ₁| > ⋯ > |λ_k| > 1`, in every dimension `k ≥ 2`, and with digits
generating `ℤ^k`. -/
theorem question_answer_distinct_eigenvalues (k : ℕ) (hk : 2 ≤ k) :
    ∃ (m : Fin k → ℤ) (A : Finset (Fin k → ℤ)),
      StrictAnti (fun j => |m j|) ∧ (∀ j, 1 < |m j|) ∧
      IsDigitSystem (Matrix.diagonal m) A ∧
      AddSubgroup.closure (A : Set (Fin k → ℤ)) = ⊤ ∧
      (∀ j, A.gcd (fun a => a j) = 1) ∧
      ¬ IsJTCS (Matrix.diagonal m) A ∧
      diffReps (Matrix.diagonal m) A ≠ univ := by
  set m : Fin k → ℤ := fun j => (k : ℤ) + 1 - (j : ℕ) with hmdef
  have habs : ∀ j, |m j| = (k : ℤ) + 1 - (j : ℕ) := fun j => by
    have := j.isLt
    rw [hmdef]; exact abs_of_nonneg (by simp only; omega)
  have hm : ∀ j, 1 < |m j| := fun j => by
    have := j.isLt
    rw [habs]; omega
  obtain ⟨A, h1, h2, h3, h4, h5⟩ := generating_not_sufficient k hk m hm
    ⟨⟨0, by omega⟩, by rw [habs]; simp only; omega⟩
  refine ⟨m, A, ?_, hm, h1, h2, h3, h4, h5⟩
  intro i j hij
  simp only [habs]
  have : (i : ℕ) < (j : ℕ) := hij
  omega

/-- The smallest instance: `M = diag(3, 2)` and six digits. -/
theorem smallest_instance :
    digits ![3, 2] (0 : Fin 2) 1 = {![0, 0], ![1, 0], ![2, 1], ![0, 3], ![1, 3], ![2, 4]} ∧
    ¬ IsJTCS (Matrix.diagonal ![3, 2]) {![0, 0], ![1, 0], ![2, 1], ![0, 3], ![1, 3], ![2, 4]} := by
  have h : digits ![3, 2] (0 : Fin 2) 1
      = {![0, 0], ![1, 0], ![2, 1], ![0, 3], ![1, 3], ![2, 4]} := by decide
  refine ⟨h, ?_⟩
  rw [← h]
  exact not_isJTCS (by decide) (by intro j; fin_cases j <;> simp)

/-- A positive case: for a product digit set, the one-dimensional representations in every
coordinate combine, so `Γ - Γ = ℤ^k`.  By Theorem A (Michalek) of the source, the gcd conditions
are therefore sufficient for product digit sets `A = A₁ × ⋯ × A_k`. -/
theorem product_digits_suffice {k : ℕ} (m : Fin k → ℤ) (A : Fin k → Finset ℤ)
    (h0 : ∀ j, (0 : ℤ) ∈ A j)
    (hA : ∀ j (n : ℤ), ∃ h : ℕ, ∃ c d : ℕ → ℤ, (∀ ν, c ν ∈ A j) ∧ (∀ ν, d ν ∈ A j) ∧
      n = ∑ ν ∈ Finset.range (h + 1), m j ^ ν * (c ν - d ν)) :
    diffReps (Matrix.diagonal m) (Fintype.piFinset A) = univ := by
  refine eq_univ_of_forall fun n => ?_
  choose h c d hc hd hn using fun j => hA j (n j)
  set L := Finset.univ.sup h
  refine ⟨L, fun ν j => if ν ≤ h j then c j ν else 0, fun ν j => if ν ≤ h j then d j ν else 0,
    fun ν => Fintype.mem_piFinset.2 fun j => ?_, fun ν => Fintype.mem_piFinset.2 fun j => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hc j ν
    · exact h0 j
  · dsimp only; split_ifs
    · exact hd j ν
    · exact h0 j
  · funext j
    rw [Finset.sum_apply]
    have hj : h j ≤ L := Finset.le_sup (f := h) (Finset.mem_univ j)
    rw [hn j, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj))]
    · refine Finset.sum_congr rfl fun ν hν => ?_
      have : ν ≤ h j := by have := Finset.mem_range.1 hν; omega
      rw [Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply, Pi.sub_apply]
      simp [this]
    · intro ν _ hν
      have : ¬ ν ≤ h j := by
        intro h'; exact hν (Finset.mem_range.2 (by omega))
      rw [Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply, Pi.sub_apply]
      simp [this]

end JustTouching
