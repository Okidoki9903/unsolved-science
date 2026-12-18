import Mathlib

/-!
# FORM-21160: Hutník's open problems 9.4 and 9.5 on seminormed fuzzy integrals

Source: M. Boczek, M. Kaluszka, "Convergence theorems for seminormed fuzzy integrals: Solutions to
Hutník's open problems", arXiv:1501.03136, Theorems 2.1 and 2.2.
-/

open Filter Topology

namespace Form21160

/-- A capacity on a measurable space: a non-decreasing set function on measurable sets with
`μ ∅ = 0` and `μ X = 1`. -/
structure Capacity (X : Type*) [MeasurableSpace X] where
  toFun : Set X → ℝ
  mono : ∀ A B : Set X, MeasurableSet A → MeasurableSet B → A ⊆ B → toFun A ≤ toFun B
  empty : toFun ∅ = 0
  univ : toFun Set.univ = 1

/-- A semicopula (t-seminorm) `S : [0,1]² → [0,1]`: non-decreasing in each argument with neutral
element `1`. (Defined as a real function whose values on `[0,1]²` are the relevant ones.) -/
structure Semicopula where
  toFun : ℝ → ℝ → ℝ
  maps : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → toFun x y ∈ Set.Icc (0 : ℝ) 1
  mono_left : ∀ x x' y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → x' ∈ Set.Icc (0 : ℝ) 1 →
    y ∈ Set.Icc (0 : ℝ) 1 → x ≤ x' → toFun x y ≤ toFun x' y
  mono_right : ∀ x y y' : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
    y' ∈ Set.Icc (0 : ℝ) 1 → y ≤ y' → toFun x y ≤ toFun x y'
  one_left : ∀ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 → toFun 1 y = y
  one_right : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → toFun x 1 = x

variable {X : Type*} [MeasurableSpace X]

/-- The class `F(X, A)`: measurable functions `X → [0,1]`. -/
def IsUnitFn (f : X → ℝ) : Prop := Measurable f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1

/-- Generalized Sugeno (seminormed fuzzy) integral `I_S(μ, f) = sup_{t ∈ [0,1]} S(t, μ{f ≥ t})`. -/
noncomputable def sugeno (S : Semicopula) (μ : Capacity X) (f : X → ℝ) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) 1, S.toFun t (μ.toFun {x | (t : ℝ) ≤ f x})

/-- Convergence in `μ`: `μ{|f_n - f| ≥ t} → 0` for every `t ∈ (0, 1]`. -/
def ConvInMeasure (μ : Capacity X) (fn : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 →
    Tendsto (fun n => μ.toFun {x | t ≤ |fn n x - f x|}) atTop (𝓝 0)

/-- Strict convergence in `μ`: `μ{|f_n - f| > 0} → 0`. -/
def StrictConvInMeasure (μ : Capacity X) (fn : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  Tendsto (fun n => μ.toFun {x | 0 < |fn n x - f x|}) atTop (𝓝 0)

/-- Convergence in mean with respect to `I_S`: `I_S(μ, |f_n - f|) → 0`. -/
def ConvInMean (S : Semicopula) (μ : Capacity X) (fn : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  Tendsto (fun n => sugeno S μ (fun x => |fn n x - f x|)) atTop (𝓝 0)

/-! ### Basic facts -/

lemma Capacity.nonneg (μ : Capacity X) (A : Set X) (hA : MeasurableSet A) : 0 ≤ μ.toFun A := by
  have := μ.mono ∅ A MeasurableSet.empty hA (Set.empty_subset A)
  rwa [μ.empty] at this

lemma Capacity.le_one (μ : Capacity X) (A : Set X) (hA : MeasurableSet A) : μ.toFun A ≤ 1 := by
  have := μ.mono A Set.univ hA MeasurableSet.univ (Set.subset_univ A)
  rwa [μ.univ] at this

lemma unit_mem_of_nonneg_le_one {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : a ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, h1⟩

lemma Semicopula.nonneg (S : Semicopula) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ S.toFun x y := (S.maps x y hx hy).1

lemma Semicopula.le_right (S : Semicopula) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : S.toFun x y ≤ x := by
  have h := S.mono_right x y 1 hx hy ⟨zero_le_one, le_refl 1⟩ hy.2
  rwa [S.one_right x hx] at h

lemma Semicopula.le_left (S : Semicopula) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : S.toFun x y ≤ y := by
  have h := S.mono_left x 1 y hx ⟨zero_le_one, le_refl 1⟩ hy hx.2
  rwa [S.one_left y hy] at h

lemma measurable_absdiff {fn f : X → ℝ} (hfn : Measurable fn) (hf : Measurable f) :
    Measurable (fun x => |fn x - f x|) :=
  (hfn.sub hf).abs

lemma measurableSet_ge_absdiff {fn f : X → ℝ} (hfn : Measurable fn) (hf : Measurable f) (t : ℝ) :
    MeasurableSet {x | t ≤ |fn x - f x|} :=
  measurableSet_le measurable_const (measurable_absdiff hfn hf)

lemma measurableSet_pos_absdiff {fn f : X → ℝ} (hfn : Measurable fn) (hf : Measurable f) :
    MeasurableSet {x | 0 < |fn x - f x|} :=
  measurableSet_lt measurable_const (measurable_absdiff hfn hf)

/-- If `g` takes values in `[0,1]` then `I_S(μ, g) ≥ 0`. -/
lemma sugeno_nonneg (S : Semicopula) (μ : Capacity X) {g : X → ℝ} (hg : Measurable g) :
    0 ≤ sugeno S μ g := by
  unfold sugeno
  apply Real.iSup_nonneg
  intro t
  apply S.nonneg t.2
  have hm : MeasurableSet {x | (t : ℝ) ≤ g x} := measurableSet_le measurable_const hg
  exact ⟨μ.nonneg _ hm, μ.le_one _ hm⟩

/-- Key bound: for `g` measurable (and `S` any semicopula), `I_S(μ, g) ≤ μ{g > 0}`. -/
lemma sugeno_le_pos (S : Semicopula) (μ : Capacity X) {g : X → ℝ} (hg : Measurable g) :
    sugeno S μ g ≤ μ.toFun {x | 0 < g x} := by
  have hmpos : MeasurableSet {x | 0 < g x} := measurableSet_lt measurable_const hg
  unfold sugeno
  apply Real.iSup_le _ (μ.nonneg _ hmpos)
  intro t
  have hm : MeasurableSet {x | (t : ℝ) ≤ g x} := measurableSet_le measurable_const hg
  have hmem : μ.toFun {x | (t : ℝ) ≤ g x} ∈ Set.Icc (0 : ℝ) 1 := ⟨μ.nonneg _ hm, μ.le_one _ hm⟩
  rcases eq_or_lt_of_le t.2.1 with h0 | hpos
  · -- t = 0: S(0, ·) = 0
    have h1 : S.toFun t (μ.toFun {x | (t : ℝ) ≤ g x}) ≤ t := S.le_right t.2 hmem
    have ht : (t : ℝ) = 0 := h0.symm
    linarith [μ.nonneg _ hmpos]
  · have h1 : S.toFun t (μ.toFun {x | (t : ℝ) ≤ g x}) ≤ μ.toFun {x | (t : ℝ) ≤ g x} :=
      S.le_left t.2 hmem
    have h2 : μ.toFun {x | (t : ℝ) ≤ g x} ≤ μ.toFun {x | 0 < g x} := by
      apply μ.mono _ _ hm hmpos
      intro x hx
      exact lt_of_lt_of_le hpos hx
    linarith

/-! ### Theorem 2.1 (answer to Problem 9.4) -/

/-- Theorem 2.1, first part: strict convergence in `μ` implies convergence in `μ`. -/
theorem strict_imp_inMeasure (μ : Capacity X) {fn : ℕ → X → ℝ} {f : X → ℝ}
    (hfn : ∀ n, IsUnitFn (fn n)) (hf : IsUnitFn f) (h : StrictConvInMeasure μ fn f) :
    ConvInMeasure μ fn f := by
  intro t ht _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro n
    exact μ.nonneg _ (measurableSet_ge_absdiff (hfn n).1 hf.1 t)
  · intro n
    apply μ.mono _ _ (measurableSet_ge_absdiff (hfn n).1 hf.1 t)
      (measurableSet_pos_absdiff (hfn n).1 hf.1)
    intro x hx
    exact lt_of_lt_of_le ht hx

/-- Constant sequence `a_n = 1/(n+2) ∈ (0, 1]` used for the counterexample. -/
noncomputable def a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

lemma a_pos (n : ℕ) : 0 < a n := by unfold a; positivity

lemma a_le_one (n : ℕ) : a n ≤ 1 := by
  unfold a
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma a_tendsto : Tendsto a atTop (𝓝 0) := by
  unfold a
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop h

lemma const_isUnitFn (n : ℕ) : IsUnitFn (fun _ : X => a n) :=
  ⟨measurable_const, fun _ => ⟨(a_pos n).le, a_le_one n⟩⟩

lemma zero_isUnitFn : IsUnitFn (fun _ : X => (0 : ℝ)) :=
  ⟨measurable_const, fun _ => ⟨le_refl 0, zero_le_one⟩⟩

/-- The constant sequence `a_n` does not converge strictly in `μ` to `0`: `μ{|a_n - 0| > 0} = μ X = 1`. -/
lemma const_not_strict (μ : Capacity X) :
    ¬ StrictConvInMeasure μ (fun n (_ : X) => a n) (fun _ => 0) := by
  intro h
  have hset : ∀ n, {x : X | 0 < |a n - 0|} = Set.univ := by
    intro n
    ext x
    constructor
    · intro _
      trivial
    · intro _
      show 0 < |a n - 0|
      rw [sub_zero, abs_of_pos (a_pos n)]
      exact a_pos n
  have h1 : Tendsto (fun n => μ.toFun {x : X | 0 < |a n - 0|}) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro n
    rw [hset n, μ.univ]
  exact one_ne_zero (tendsto_nhds_unique h1 h)

/-- Theorem 2.1, second part (answer to Problem 9.4): for every capacity `μ` (on any measurable
space), convergence in `μ` does not imply strict convergence in `μ`. Hence no capacity makes the two
notions equivalent. -/
theorem inMeasure_not_imp_strict (μ : Capacity X) :
    ∃ (fn : ℕ → X → ℝ) (f : X → ℝ), (∀ n, IsUnitFn (fn n)) ∧ IsUnitFn f ∧
      ConvInMeasure μ fn f ∧ ¬ StrictConvInMeasure μ fn f := by
  refine ⟨fun n _ => a n, fun _ => 0, fun n => const_isUnitFn n, zero_isUnitFn, ?_,
    const_not_strict μ⟩
  intro t ht _
  have hev : ∀ᶠ n in atTop, a n < t := a_tendsto.eventually (gt_mem_nhds ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [hev] with n hn
  have : {x : X | t ≤ |a n - 0|} = ∅ := by
    ext x
    constructor
    · intro hx
      have hx' : t ≤ |a n - 0| := hx
      rw [sub_zero, abs_of_pos (a_pos n)] at hx'
      exact absurd hx' (not_le.2 hn)
    · intro hx
      exact hx.elim
  rw [this, μ.empty]

/-- Problem 9.4, packaged: for no capacity are strict convergence in measure and convergence in
measure equivalent. -/
theorem no_capacity_strict_iff_inMeasure (μ : Capacity X) :
    ¬ (∀ (fn : ℕ → X → ℝ) (f : X → ℝ), (∀ n, IsUnitFn (fn n)) → IsUnitFn f →
      (ConvInMeasure μ fn f ↔ StrictConvInMeasure μ fn f)) := by
  intro h
  obtain ⟨fn, f, hfn, hf, h1, h2⟩ := inMeasure_not_imp_strict μ
  exact h2 ((h fn f hfn hf).1 h1)

/-! ### Theorem 2.2 (answer to Problem 9.5) -/

/-- Theorem 2.2, first part: strict convergence in `μ` implies convergence in mean w.r.t. `I_S`,
for every semicopula `S`. -/
theorem strict_imp_inMean (S : Semicopula) (μ : Capacity X) {fn : ℕ → X → ℝ} {f : X → ℝ}
    (hfn : ∀ n, IsUnitFn (fn n)) (hf : IsUnitFn f) (h : StrictConvInMeasure μ fn f) :
    ConvInMean S μ fn f := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro n
    exact sugeno_nonneg S μ (measurable_absdiff (hfn n).1 hf.1)
  · intro n
    exact sugeno_le_pos S μ (measurable_absdiff (hfn n).1 hf.1)

/-- Theorem 2.2, second part (answer to Problem 9.5): for every semicopula `S` and every capacity `μ`,
convergence in mean w.r.t. `I_S` does not imply strict convergence in `μ`. Hence for no pair `(S, μ)`
are the two notions equivalent. -/
theorem inMean_not_imp_strict (S : Semicopula) (μ : Capacity X) :
    ∃ (fn : ℕ → X → ℝ) (f : X → ℝ), (∀ n, IsUnitFn (fn n)) ∧ IsUnitFn f ∧
      ConvInMean S μ fn f ∧ ¬ StrictConvInMeasure μ fn f := by
  refine ⟨fun n _ => a n, fun _ => 0, fun n => const_isUnitFn n, zero_isUnitFn, ?_,
    const_not_strict μ⟩
  have hbound : ∀ n, sugeno S μ (fun _ : X => |a n - 0|) ≤ a n := by
    intro n
    unfold sugeno
    apply Real.iSup_le _ (a_pos n).le
    intro t
    have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
    by_cases htn : (t : ℝ) ≤ a n
    · have hset : {x : X | (t : ℝ) ≤ |a n - 0|} = Set.univ := by
        ext x
        constructor
        · intro _
          trivial
        · intro _
          show (t : ℝ) ≤ |a n - 0|
          rw [sub_zero, abs_of_pos (a_pos n)]
          exact htn
      rw [hset, μ.univ]
      have h := S.le_right t.2 (⟨zero_le_one, le_refl 1⟩ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
      linarith
    · have hset : {x : X | (t : ℝ) ≤ |a n - 0|} = ∅ := by
        ext x
        constructor
        · intro hx
          have hx' : (t : ℝ) ≤ |a n - 0| := hx
          rw [sub_zero, abs_of_pos (a_pos n)] at hx'
          exact absurd hx' htn
        · intro hx
          exact hx.elim
      rw [hset, μ.empty]
      have h := S.le_left t.2 hmem0
      linarith [a_pos n]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a_tendsto
  · intro n
    exact sugeno_nonneg S μ (measurable_const)
  · exact hbound

/-- Problem 9.5, packaged: for no semicopula `S` and no capacity `μ` are strict convergence in
measure and convergence in mean equivalent. -/
theorem no_pair_strict_iff_inMean (S : Semicopula) (μ : Capacity X) :
    ¬ (∀ (fn : ℕ → X → ℝ) (f : X → ℝ), (∀ n, IsUnitFn (fn n)) → IsUnitFn f →
      (ConvInMean S μ fn f ↔ StrictConvInMeasure μ fn f)) := by
  intro h
  obtain ⟨fn, f, hfn, hf, h1, h2⟩ := inMean_not_imp_strict S μ
  exact h2 ((h fn f hfn hf).1 h1)


/-! ### Checked instances: the quantified hypotheses are satisfiable -/

/-- A concrete capacity on the one-point space: `μ A = 0` for `A = ∅` and `1` otherwise. -/
noncomputable def diracCap : Capacity Unit where
  toFun A := if A = ∅ then 0 else 1
  mono := by
    intro A B _ _ hAB
    by_cases hB : B = ∅
    · have hA : A = ∅ := Set.subset_eq_empty hAB hB
      simp [hA, hB]
    · by_cases hA : A = ∅
      · simp [hA, hB]
      · simp [hA, hB]
  empty := by simp
  univ := by
    have : (Set.univ : Set Unit) ≠ ∅ := Set.univ_nonempty.ne_empty
    simp [this]

/-- The minimum semicopula `M(a, b) = min a b`. -/
def minSC : Semicopula where
  toFun := fun x y => min x y
  maps := fun _ _ hx hy => ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩
  mono_left := fun _ _ _ _ _ _ h => min_le_min h (le_refl _)
  mono_right := fun _ _ _ _ _ _ h => min_le_min (le_refl _) h
  one_left := fun _ hy => min_eq_right hy.2
  one_right := fun _ hx => min_eq_left hx.2

/-- The product semicopula `Π(a, b) = a * b` (Shilkret integral). -/
def prodSC : Semicopula where
  toFun := fun x y => x * y
  maps := fun _ _ hx hy => ⟨mul_nonneg hx.1 hy.1, by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩
  mono_left := fun _ _ _ _ _ hy h => mul_le_mul_of_nonneg_right h hy.1
  mono_right := fun _ _ _ hx _ _ h => mul_le_mul_of_nonneg_left h hx.1
  one_left := fun _ _ => one_mul _
  one_right := fun _ _ => mul_one _

/-- The hypothesis of Theorems 2.1/2.2 is satisfiable: the zero sequence converges strictly. -/
example : StrictConvInMeasure diracCap (fun _ (_ : Unit) => (0 : ℝ)) (fun _ => 0) := by
  have h : ∀ n : ℕ, diracCap.toFun {x : Unit | 0 < |(fun _ (_ : Unit) => (0 : ℝ)) n x - (fun _ => (0 : ℝ)) x|} = 0 := by
    intro n
    have : {x : Unit | 0 < |(fun _ (_ : Unit) => (0 : ℝ)) n x - (fun _ => (0 : ℝ)) x|} = ∅ := by
      ext x
      constructor
      · intro hx
        have hx' : 0 < |(0 : ℝ) - 0| := hx
        simp at hx'
      · intro hx
        exact hx.elim
    rw [this]
    exact diracCap.empty
  exact tendsto_const_nhds.congr (fun n => (h n).symm)

example (S : Semicopula) : ¬ (∀ (fn : ℕ → Unit → ℝ) (f : Unit → ℝ), (∀ n, IsUnitFn (fn n)) →
    IsUnitFn f → (ConvInMean S diracCap fn f ↔ StrictConvInMeasure diracCap fn f)) :=
  no_pair_strict_iff_inMean S diracCap

example : ¬ (∀ (fn : ℕ → Unit → ℝ) (f : Unit → ℝ), (∀ n, IsUnitFn (fn n)) →
    IsUnitFn f → (ConvInMean minSC diracCap fn f ↔ StrictConvInMeasure diracCap fn f)) :=
  no_pair_strict_iff_inMean minSC diracCap

example : ¬ (∀ (fn : ℕ → Unit → ℝ) (f : Unit → ℝ), (∀ n, IsUnitFn (fn n)) →
    IsUnitFn f → (ConvInMean prodSC diracCap fn f ↔ StrictConvInMeasure diracCap fn f)) :=
  no_pair_strict_iff_inMean prodSC diracCap

end Form21160
