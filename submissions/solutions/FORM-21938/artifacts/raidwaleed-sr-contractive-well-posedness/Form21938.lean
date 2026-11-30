import Mathlib

/-!
# FORM-21938: well-posedness of the fixed point problem for `(1, r)`-contractive multi-valued operators

Source: F. Khojasteh, "On the (s, r)-contractive multi-valued operator and affirmative answers to an open
question", arXiv:2209.03404, Theorem 2.1 (answer to the open question of O. Popescu, Bull. Sci. Math. 137
(2013), 30-44, Theorem 4.4 / Question 1.6).

Distances `D(x, A)` and the Pompeiu-Hausdorff distance `H` are taken in `ℝ≥0∞` (`Metric.infEDist`, `Metric.hausdorffEDist`), because `T x` is only assumed closed (not bounded), so `H` can be infinite.
-/

open Filter Topology ENNReal Metric

namespace Form21938

variable {X : Type*} [MetricSpace X]

/-- `M_T(x, y) = max { d(x,y), D(x,Tx), D(y,Ty), (D(x,Ty) + D(y,Tx)) / 2 }`. -/
noncomputable def MT (T : X → Set X) (x y : X) : ℝ≥0∞ :=
  max (edist x y) (max (infEDist x (T x)) (max (infEDist y (T y))
    ((infEDist x (T y) + infEDist y (T x)) / 2)))

/-- `T` is an `(s, r)`-contractive multi-valued operator with `s = 1`:
`r ∈ [0,1)` and `D(y, Tx) ≤ d(y, x) → H(Tx, Ty) ≤ r M_T(x, y)` for all `x, y`. -/
def IsContractiveOne (T : X → Set X) (r : ℝ≥0∞) : Prop :=
  r < 1 ∧ ∀ x y : X, infEDist y (T x) ≤ edist y x → hausdorffEDist (T x) (T y) ≤ r * MT T x y

/-- `Fix(T) = {x | x ∈ T x}`. -/
def Fix (T : X → Set X) : Set X := {x | x ∈ T x}

/-- `SFix(T) = {x | T x = {x}}` (strict fixed points, endpoints). -/
def SFix (T : X → Set X) : Set X := {x | T x = {x}}

/-- The fixed point problem is well-posed for `T` w.r.t. `H` (Popescu, Definition 4.2): `SFix(T) = {z}`
and every sequence `x_n` in `Y` with `H({x_n}, T x_n) → 0` converges to `z`. -/
def WellPosed (T : X → Set X) (z : X) (Y : Set X) : Prop :=
  SFix T = {z} ∧ ∀ x : ℕ → X, (∀ n, x n ∈ Y) →
    Tendsto (fun n => hausdorffEDist {x n} (T (x n))) atTop (𝓝 0) → Tendsto x atTop (𝓝 z)

/-! ### Arithmetic helpers in `ℝ≥0∞` -/

lemma eq_zero_of_le_mul {e r : ℝ≥0∞} (hr : r < 1) (he : e ≠ ⊤) (h : e ≤ r * e) : e = 0 := by
  have hr' : r ≠ ⊤ := ne_top_of_lt hr
  have h1 : e.toReal ≤ r.toReal * e.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hr' he) h
    rwa [ENNReal.toReal_mul] at this
  have h2 : r.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hr' ENNReal.one_ne_top).2 hr
    rwa [ENNReal.toReal_one] at this
  have h3 : 0 ≤ e.toReal := ENNReal.toReal_nonneg
  have h4 : e.toReal = 0 := by nlinarith
  rcases (ENNReal.toReal_eq_zero_iff e).1 h4 with h5 | h5
  · exact h5
  · exact absurd h5 he

lemma real_bound {u h r : ℝ≥0∞} (hr : r < 1) (hu : u ≠ ⊤) (hh : h ≠ ⊤)
    (H : u ≤ r * (h + u)) : (u.toReal + h.toReal) * (1 - r.toReal) ≤ h.toReal := by
  have hr' : r ≠ ⊤ := ne_top_of_lt hr
  have h1 : u.toReal ≤ r.toReal * (h.toReal + u.toReal) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hr' (ENNReal.add_ne_top.2 ⟨hh, hu⟩)) H
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add hh hu] at this
  nlinarith

/-! ### Part (a): `Fix(T) = SFix(T) = {z}` -/

lemma fix_subsingleton (T : X → Set X) (r : ℝ≥0∞) (hT : IsContractiveOne T r) {z : X}
    (hz : T z = {z}) {y : X} (hy : y ∈ Fix T) : y = z := by
  have hy' : y ∈ T y := hy
  have hcond : infEDist y (T z) ≤ edist y z := by
    rw [hz, infEDist_singleton]
  have h1 := hT.2 z y hcond
  rw [hz] at h1
  have hM : MT T z y ≤ edist z y := by
    unfold MT
    refine max_le le_rfl (max_le ?_ (max_le ?_ ?_))
    · rw [hz, infEDist_singleton, edist_self]
      exact zero_le
    · rw [infEDist_zero_of_mem hy']
      exact zero_le
    · apply ENNReal.div_le_of_le_mul
      have a1 : infEDist z (T y) ≤ edist z y := infEDist_le_edist_of_mem hy'
      have a2 : infEDist y (T z) ≤ edist z y := by
        rw [hz, infEDist_singleton, edist_comm]
      calc infEDist z (T y) + infEDist y (T z) ≤ edist z y + edist z y := add_le_add a1 a2
        _ = edist z y * 2 := (mul_two _).symm
  have h2 : edist y z ≤ hausdorffEDist {z} (T y) := by
    have := infEDist_le_hausdorffEDist_of_mem (t := ({z} : Set X)) hy'
    rw [infEDist_singleton] at this
    rwa [hausdorffEDist_comm] at this
  have h3 : edist y z ≤ r * edist y z := by
    calc edist y z ≤ hausdorffEDist {z} (T y) := h2
      _ ≤ r * MT T z y := h1
      _ ≤ r * edist z y := by gcongr
      _ = r * edist y z := by rw [edist_comm]
  have h4 : edist y z = 0 := eq_zero_of_le_mul hT.1 (edist_ne_top y z) h3
  exact edist_eq_zero.1 h4

theorem fix_eq_sfix (T : X → Set X) (r : ℝ≥0∞) (hT : IsContractiveOne T r) {z : X}
    (hz : z ∈ SFix T) : Fix T = SFix T ∧ SFix T = {z} := by
  have hz' : T z = {z} := hz
  have hFix : ∀ y, y ∈ Fix T → y = z := fun y hy => fix_subsingleton T r hT hz' hy
  have hzFix : z ∈ Fix T := by
    show z ∈ T z
    rw [hz']
    exact Set.mem_singleton z
  have hSF : SFix T ⊆ Fix T := by
    intro x hx
    have hx' : T x = {x} := hx
    show x ∈ T x
    rw [hx']
    exact Set.mem_singleton x
  have hS : SFix T = {z} := by
    apply Set.Subset.antisymm
    · intro x hx
      exact hFix x (hSF hx)
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact hz
  refine ⟨?_, hS⟩
  apply Set.Subset.antisymm
  · intro x hx
    rw [hFix x hx, hS]
    exact Set.mem_singleton z
  · exact hSF

/-! ### Part (b): well-posedness -/

theorem well_posed (T : X → Set X) (r : ℝ≥0∞) (hT : IsContractiveOne T r) {z : X}
    (hz : z ∈ SFix T) (Y : Set X) : WellPosed T z Y := by
  have hz' : T z = {z} := hz
  refine ⟨(fix_eq_sfix T r hT hz).2, ?_⟩
  intro x _ hh
  -- notation: h n = H({x n}, T (x n)), u n = H({z}, T (x n))
  have key : ∀ n, hausdorffEDist {z} (T (x n)) ≤
      r * (hausdorffEDist {x n} (T (x n)) + hausdorffEDist {z} (T (x n))) := by
    intro n
    set h := hausdorffEDist {x n} (T (x n)) with hh_def
    set u := hausdorffEDist {z} (T (x n)) with hu_def
    have hcond : infEDist (x n) (T z) ≤ edist (x n) z := by
      rw [hz', infEDist_singleton]
    have h1 := hT.2 z (x n) hcond
    rw [hz'] at h1
    have h5 : edist (x n) z ≤ h + u := by
      have e1 : edist (x n) z ≤ hausdorffEDist {x n} {z} := by
        have := infEDist_le_hausdorffEDist_of_mem (t := ({z} : Set X)) (Set.mem_singleton (x n))
        rwa [infEDist_singleton] at this
      have e2 : hausdorffEDist {x n} {z} ≤ h + hausdorffEDist (T (x n)) {z} :=
        hausdorffEDist_triangle
      rw [hausdorffEDist_comm (s := T (x n))] at e2
      exact e1.trans e2
    have hM : MT T z (x n) ≤ h + u := by
      unfold MT
      refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
      · rw [edist_comm]
        exact h5
      · rw [hz', infEDist_singleton, edist_self]
        exact zero_le
      · have := infEDist_le_hausdorffEDist_of_mem (t := T (x n)) (Set.mem_singleton (x n))
        exact this.trans le_self_add
      · apply ENNReal.div_le_of_le_mul
        have a1 : infEDist z (T (x n)) ≤ u :=
          infEDist_le_hausdorffEDist_of_mem (t := T (x n)) (Set.mem_singleton z)
        have a2 : infEDist (x n) (T z) ≤ h + u := by
          rw [hz', infEDist_singleton]
          exact h5
        calc infEDist z (T (x n)) + infEDist (x n) (T z) ≤ (h + u) + (h + u) :=
              add_le_add (a1.trans le_add_self) a2
          _ = (h + u) * 2 := (mul_two _).symm
    calc u ≤ r * MT T z (x n) := h1
      _ ≤ r * (h + u) := by gcongr
  -- finiteness: eventually `h n < 1`, hence `u n < ∞`
  have hev : ∀ᶠ n in atTop, hausdorffEDist {x n} (T (x n)) < 1 :=
    hh.eventually (gt_mem_nhds (by norm_num))
  have hfin : ∀ᶠ n in atTop, hausdorffEDist {z} (T (x n)) ≠ ⊤ := by
    filter_upwards [hev] with n hn
    have e1 : hausdorffEDist {z} (T (x n)) ≤ hausdorffEDist {z} {x n} +
        hausdorffEDist {x n} (T (x n)) := hausdorffEDist_triangle
    have e2 : hausdorffEDist {z} {x n} ≤ edist z (x n) := by
      apply hausdorffEDist_le_of_mem_edist
      · intro a ha
        exact ⟨x n, Set.mem_singleton _, by rw [Set.mem_singleton_iff.1 ha]⟩
      · intro a ha
        exact ⟨z, Set.mem_singleton _, by rw [Set.mem_singleton_iff.1 ha, edist_comm]⟩
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨edist_ne_top z (x n), ne_top_of_lt hn⟩) (e1.trans ?_)
    exact add_le_add e2 le_rfl
  -- real estimate
  have hr1 : r.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal (ne_top_of_lt hT.1) ENNReal.one_ne_top).2 hT.1
    rwa [ENNReal.toReal_one] at this
  have hpos : 0 < 1 - r.toReal := by linarith
  have hhreal : Tendsto (fun n => (hausdorffEDist {x n} (T (x n))).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh
    rw [ENNReal.toReal_zero] at this
    exact this
  rw [tendsto_iff_dist_tendsto_zero]
  have hg : Tendsto (fun n => (hausdorffEDist {x n} (T (x n))).toReal / (1 - r.toReal)) atTop (𝓝 0) := by
    have := hhreal.div_const (1 - r.toReal)
    simpa using this
  apply squeeze_zero' (Eventually.of_forall (fun n => dist_nonneg)) _ hg
  filter_upwards [hev, hfin] with n hn hu
  have hhn : hausdorffEDist {x n} (T (x n)) ≠ ⊤ := ne_top_of_lt hn
  have hb := real_bound hT.1 hu hhn (key n)
  -- `d(x n, z) ≤ H({x n}, T x n) + H({z}, T x n)`
  have h5 : edist (x n) z ≤ hausdorffEDist {x n} (T (x n)) + hausdorffEDist {z} (T (x n)) := by
    have e1 : edist (x n) z ≤ hausdorffEDist {x n} {z} := by
      have := infEDist_le_hausdorffEDist_of_mem (t := ({z} : Set X)) (Set.mem_singleton (x n))
      rwa [infEDist_singleton] at this
    have e2 : hausdorffEDist {x n} {z} ≤
        hausdorffEDist {x n} (T (x n)) + hausdorffEDist (T (x n)) {z} :=
      hausdorffEDist_triangle
    rw [hausdorffEDist_comm (s := T (x n))] at e2
    exact e1.trans e2
  have hd : dist (x n) z ≤ (hausdorffEDist {z} (T (x n))).toReal +
      (hausdorffEDist {x n} (T (x n))).toReal := by
    have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hhn, hu⟩) h5
    rw [ENNReal.toReal_add hhn hu, ← dist_edist] at h6
    linarith
  rw [le_div_iff₀ hpos]
  nlinarith

/-- Theorem 2.1 of Khojasteh (answer to Popescu's open question, `s = 1`): if `T : X → CL(X)` is a
`(1, r)`-contractive multi-valued operator on a complete metric space with a strict fixed point, then
`Fix(T) = SFix(T) = {z}` and the fixed point problem is well-posed for `T` with respect to `H`. -/
theorem khojasteh_theorem_2_1 [CompleteSpace X] (T : X → Set X) (_hcl : ∀ x, IsClosed (T x))
    (r : ℝ≥0∞) (hT : IsContractiveOne T r) (hS : (SFix T).Nonempty) :
    ∃ z, Fix T = SFix T ∧ SFix T = {z} ∧ ∀ Y : Set X, WellPosed T z Y := by
  obtain ⟨z, hz⟩ := hS
  exact ⟨z, (fix_eq_sfix T r hT hz).1, (fix_eq_sfix T r hT hz).2, well_posed T r hT hz⟩

/-! ### A checked instance: the hypotheses can hold -/

/-- On `ℝ`, the constant map `T x = {0}` is `(1, r)`-contractive for every `r ∈ [0,1)`, has the strict
fixed point `0`, and has closed values. -/
example : ∃ z : ℝ, Fix (fun _ : ℝ => ({0} : Set ℝ)) = SFix (fun _ : ℝ => ({0} : Set ℝ)) ∧
    SFix (fun _ : ℝ => ({0} : Set ℝ)) = {z} ∧
    ∀ Y : Set ℝ, WellPosed (fun _ : ℝ => ({0} : Set ℝ)) z Y := by
  have hcl : ∀ x : ℝ, IsClosed ((fun _ : ℝ => ({0} : Set ℝ)) x) := fun _ => isClosed_singleton
  have hC : IsContractiveOne (fun _ : ℝ => ({0} : Set ℝ)) (1 / 2) := by
    refine ⟨by norm_num, ?_⟩
    intro x y _
    simp
  have hS : (SFix (fun _ : ℝ => ({0} : Set ℝ))).Nonempty := ⟨0, rfl⟩
  exact khojasteh_theorem_2_1 _ hcl _ hC hS

end Form21938
