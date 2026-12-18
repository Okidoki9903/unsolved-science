import Mathlib

/-!
# Event-triggered NMPC without terminal constraint: a complete nominal stability proof

Source: Püttschneider, Golembiewski, Wagner, Wietfeld, Faulwasser, "Towards Event-Triggered NMPC for
Efficient 6G Communications: Experimental Results and Open Problems", arXiv:2409.18589v2, Section II.

Theorem 2 of the source is only sketched, and false as printed (companion spec audit in this folder: the
origin may be reachable in finite time, but not within the horizon). This file proves the repaired
statement, in continuous time, for Carathéodory solutions, with arbitrary plan activation times, hence for
all delays and triggering thresholds.

* `theorem2_repaired`: if some admissible pair on `[0, T]` from `x₀` ends where `Vf < γ`, then with
  `β₀ = max 1 (cost of that pair / (γ - Vf (its endpoint)))`, for every `β ≥ β₀` every closed loop
  converges to the origin, and every plan satisfies the terminal constraint without imposing it.
* `theorem2_repaired_printed`: the same with the printed terminal conditions (3a)-(3c) and the origin
  reachable at the horizon.
* `LocalControl.localDecrease`: (3a)-(3c) imply the integrated decrease that the proof uses.
* `value_decrease`, `invariant`, `tendsto_zero`: the steps.
-/

namespace ETNMPC

open MeasureTheory Set Filter Topology intervalIntegral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The data of OCP (2) of the source: dynamics, state and input constraints, stage cost and terminal
penalty. -/
structure Problem (E F : Type*) where
  f : E → F → E
  X : Set E
  U : Set F
  ℓ : E → F → ℝ
  Vf : E → ℝ

/-- `(x, u)` is admissible on `[0, τ]` from `x₀`: inputs in `U`, states in `X`, and `x` solves
`ẋ = f(x, u)`, `x(0) = x₀` in the sense of Carathéodory. -/
structure Adm (P : Problem E F) (τ : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → F) : Prop where
  input : ∀ t ∈ Icc (0 : ℝ) τ, u t ∈ P.U
  state : ∀ t ∈ Icc (0 : ℝ) τ, x t ∈ P.X
  intf : IntervalIntegrable (fun t => P.f (x t) (u t)) volume 0 τ
  sol : ∀ t ∈ Icc (0 : ℝ) τ, x t = x₀ + ∫ s in (0 : ℝ)..t, P.f (x s) (u s)
  intl : IntervalIntegrable (fun t => P.ℓ (x t) (u t)) volume 0 τ

/-- The accumulated stage cost on `[0, τ]`. -/
noncomputable def run (P : Problem E F) (τ : ℝ) (x : ℝ → E) (u : ℝ → F) : ℝ :=
  ∫ t in (0 : ℝ)..τ, P.ℓ (x t) (u t)

/-- The objective of OCP (2) with terminal penalty `β Vf`. -/
noncomputable def J (P : Problem E F) (β T : ℝ) (x : ℝ → E) (u : ℝ → F) : ℝ :=
  run P T x u + β * P.Vf (x T)

/-- `(x, u)` solves the OCP without terminal constraint from `x₀`. -/
def IsOptimal (P : Problem E F) (β T : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → F) : Prop :=
  Adm P T x₀ x u ∧ ∀ y w, Adm P T x₀ y w → J P β T x u ≤ J P β T y w

/-- A nominal closed loop of Algorithm 1. The plan `(xb k, ub k)` becomes active at time `s k` (the
measurement time plus the round-trip time). Since the delay compensation is exact in the nominal case,
it is an optimal solution of the OCP from the true state `x (s k)`, and the plant follows it until the
next plan becomes active. Condition ii) of Theorem 1 is `δ ≤ s (k+1) - s k < T`. Event-triggering
thresholds and delays only influence the times `s`, which are arbitrary here. -/
structure ClosedLoop (P : Problem E F) (β T δ : ℝ) (x₀ : E) (s : ℕ → ℝ) (xb : ℕ → ℝ → E)
    (ub : ℕ → ℝ → F) (x : ℝ → E) : Prop where
  s0 : s 0 = 0
  lo : ∀ k, δ ≤ s (k + 1) - s k
  hi : ∀ k, s (k + 1) - s k < T
  init : x 0 = x₀
  opt : ∀ k, IsOptimal P β T (x (s k)) (xb k) (ub k)
  follow : ∀ k, ∀ t ∈ Icc (0 : ℝ) (s (k + 1) - s k), x (s k + t) = xb k t

/-! ### Elementary facts on admissible pairs -/

theorem Adm.start {P : Problem E F} {τ : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → F} (h : Adm P τ x₀ x u)
    (hτ : 0 ≤ τ) : x 0 = x₀ := by
  have := h.sol 0 ⟨le_rfl, hτ⟩
  simpa using this

theorem sub_uIcc {a b c d : ℝ} (h1 : c ≤ a) (h2 : a ≤ b) (h3 : b ≤ d) :
    uIcc a b ⊆ uIcc c d := by
  rw [uIcc_of_le h2, uIcc_of_le (h1.trans (h2.trans h3))]
  exact Icc_subset_Icc h1 h3

/-- The tail of an admissible pair. -/
theorem Adm.tail {P : Problem E F} {τ : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → F} (h : Adm P τ x₀ x u)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ τ) :
    Adm P (τ - r) (x r) (fun t => x (r + t)) (fun t => u (r + t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact h.input _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht; exact h.state _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have h1 : IntervalIntegrable (fun t => P.f (x t) (u t)) volume r τ :=
      h.intf.mono_set (sub_uIcc hr0 hr le_rfl)
    simpa using h1.comp_add_left r
  · intro t ht
    have h1 := h.sol r ⟨hr0, hr⟩
    have h2 := h.sol (r + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have i1 : IntervalIntegrable (fun t => P.f (x t) (u t)) volume 0 r :=
      h.intf.mono_set (sub_uIcc le_rfl hr0 hr)
    have i2 : IntervalIntegrable (fun t => P.f (x t) (u t)) volume r (r + t) :=
      h.intf.mono_set (sub_uIcc hr0 (by linarith [ht.1]) (by linarith [ht.2]))
    have h3 := integral_add_adjacent_intervals i1 i2
    have h4 : (∫ s in (0 : ℝ)..t, P.f (x (r + s)) (u (r + s)))
        = ∫ s in r..(r + t), P.f (x s) (u s) := by
      have := integral_comp_add_left (a := (0 : ℝ)) (b := t) (fun s => P.f (x s) (u s)) r
      simpa using this
    change x (r + t) = x r + ∫ s in (0 : ℝ)..t, P.f (x (r + s)) (u (r + s))
    rw [h4, h2, ← h3, h1, add_assoc]
  · have h1 : IntervalIntegrable (fun t => P.ℓ (x t) (u t)) volume r τ :=
      h.intl.mono_set (sub_uIcc hr0 hr le_rfl)
    simpa using h1.comp_add_left r

theorem run_tail {P : Problem E F} {τ : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → F} (h : Adm P τ x₀ x u)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ τ) :
    run P r x u + run P (τ - r) (fun t => x (r + t)) (fun t => u (r + t)) = run P τ x u := by
  have i1 : IntervalIntegrable (fun t => P.ℓ (x t) (u t)) volume 0 r :=
    h.intl.mono_set (sub_uIcc le_rfl hr0 hr)
  have i2 : IntervalIntegrable (fun t => P.ℓ (x t) (u t)) volume r τ :=
    h.intl.mono_set (sub_uIcc hr0 hr le_rfl)
  have h3 := integral_add_adjacent_intervals i1 i2
  have h4 : (∫ s in (0 : ℝ)..(τ - r), P.ℓ (x (r + s)) (u (r + s))) = ∫ s in r..τ, P.ℓ (x s) (u s) := by
    have := integral_comp_add_left (a := (0 : ℝ)) (b := τ - r) (fun s => P.ℓ (x s) (u s)) r
    simpa using this
  simp only [run]
  rw [h4, h3]

/-- Switch from the function `x` to the function `y` at time `a`. -/
noncomputable def join {G : Type*} (a : ℝ) (x y : ℝ → G) : ℝ → G :=
  fun t => if t ≤ a then x t else y (t - a)

theorem integrable_join {G : Type*} [NormedAddCommGroup G] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {g h : ℝ → G} (hg : IntervalIntegrable g volume 0 a) (hh : IntervalIntegrable h volume 0 b) :
    IntervalIntegrable (join a g h) volume 0 (a + b) := by
  have h1 : IntervalIntegrable (join a g h) volume 0 a := by
    refine hg.congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le ha] at ht
    simp [join, ht.2]
  have h2 : IntervalIntegrable (join a g h) volume a (a + b) := by
    have h3 : IntervalIntegrable (fun t => h (t - a)) volume a (a + b) := by
      have := hh.comp_sub_right a
      simpa [add_comm] using this
    refine h3.congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le (by linarith)] at ht
    simp [join, not_le.2 ht.1]
  exact h1.trans h2

theorem integral_join_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {a t : ℝ}
    (ht : 0 ≤ t) (hta : t ≤ a) (g h : ℝ → G) :
    ∫ s in (0 : ℝ)..t, join a g h s = ∫ s in (0 : ℝ)..t, g s := by
  refine integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp [join, hs.2.trans hta]

theorem integral_join {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {a t : ℝ} (ha : 0 ≤ a)
    (ht : 0 ≤ t) {g h : ℝ → G} (hg : IntervalIntegrable g volume 0 a)
    (hh : IntervalIntegrable h volume 0 t) :
    ∫ s in (0 : ℝ)..(a + t), join a g h s = (∫ s in (0 : ℝ)..a, g s) + ∫ s in (0 : ℝ)..t, h s := by
  have hj := integrable_join ha ht hg hh
  have i1 : IntervalIntegrable (join a g h) volume 0 a :=
    hj.mono_set (sub_uIcc le_rfl ha (by linarith))
  have i2 : IntervalIntegrable (join a g h) volume a (a + t) :=
    hj.mono_set (sub_uIcc ha (by linarith) le_rfl)
  rw [← integral_add_adjacent_intervals i1 i2, integral_join_left ha le_rfl]
  congr 1
  have h1 : ∫ s in a..(a + t), join a g h s = ∫ s in a..(a + t), h (s - a) := by
    refine integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le (by linarith)] at hs
    simp [join, not_le.2 hs.1]
  rw [h1, integral_comp_sub_right (fun s => h s) a]
  simp

/-- Concatenation of admissible pairs. -/
theorem Adm.concat {P : Problem E F} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x₀ : E} {x y : ℝ → E}
    {u w : ℝ → F} (h1 : Adm P a x₀ x u) (h2 : Adm P b (x a) y w) :
    Adm P (a + b) x₀ (join a x y) (join a u w) := by
  have ef : (fun t => P.f (join a x y t) (join a u w t))
      = join a (fun t => P.f (x t) (u t)) (fun t => P.f (y t) (w t)) := by
    funext t; by_cases h : t ≤ a <;> simp [join, h]
  have el : (fun t => P.ℓ (join a x y t) (join a u w t))
      = join a (fun t => P.ℓ (x t) (u t)) (fun t => P.ℓ (y t) (w t)) := by
    funext t; by_cases h : t ≤ a <;> simp [join, h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases h : t ≤ a
    · simpa [join, h] using h1.input t ⟨ht.1, h⟩
    · simpa [join, h] using h2.input (t - a) ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩
  · intro t ht
    by_cases h : t ≤ a
    · simpa [join, h] using h1.state t ⟨ht.1, h⟩
    · simpa [join, h] using h2.state (t - a) ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩
  · rw [ef]; exact integrable_join ha hb h1.intf h2.intf
  · intro t ht
    rw [ef]
    by_cases h : t ≤ a
    · rw [integral_join_left ht.1 h]
      simpa [join, h] using h1.sol t ⟨ht.1, h⟩
    · have h0 : 0 ≤ t - a := by linarith [not_le.1 h]
      have i2 : IntervalIntegrable (fun t => P.f (y t) (w t)) volume 0 (t - a) :=
        h2.intf.mono_set (sub_uIcc le_rfl h0 (by linarith [ht.2]))
      have h3 := integral_join ha h0 h1.intf i2
      rw [add_sub_cancel] at h3
      have h4 : join a x y t = y (t - a) := by simp [join, h]
      rw [h3, h4, h2.sol (t - a) ⟨h0, by linarith [ht.2]⟩, h1.sol a ⟨ha, le_rfl⟩, add_assoc]
  · rw [el]; exact integrable_join ha hb h1.intl h2.intl

theorem run_concat {P : Problem E F} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x₀ : E} {x y : ℝ → E}
    {u w : ℝ → F} (h1 : Adm P a x₀ x u) (h2 : Adm P b (x a) y w) :
    run P (a + b) (join a x y) (join a u w) = run P a x u + run P b y w := by
  have el : (fun t => P.ℓ (join a x y t) (join a u w t))
      = join a (fun t => P.ℓ (x t) (u t)) (fun t => P.ℓ (y t) (w t)) := by
    funext t; by_cases h : t ≤ a <;> simp [join, h]
  simp only [run]
  rw [el]
  exact integral_join ha hb h1.intl h2.intl

theorem join_end {P : Problem E F} {a b : ℝ} (hb : 0 ≤ b) {x y : ℝ → E} {w : ℝ → F}
    (h2 : Adm P b (x a) y w) : join a x y (a + b) = y b := by
  by_cases h : a + b ≤ a
  · have : b = 0 := by linarith
    subst this
    simp [join, h2.start le_rfl]
  · simp [join, h]

/-- The times at which plans become active cover `[0, ∞)`. -/
theorem ClosedLoop.cover {P : Problem E F} {β T δ : ℝ} {x₀ : E} {s : ℕ → ℝ} {xb : ℕ → ℝ → E}
    {ub : ℕ → ℝ → F} {x : ℝ → E} (h : ClosedLoop P β T δ x₀ s xb ub x) (hδ : 0 < δ) {t : ℝ} {n : ℕ}
    (ht : s n ≤ t) : ∃ k, n ≤ k ∧ s k ≤ t ∧ t < s (k + 1) := by
  have hgrow : ∀ m, s n + m * δ ≤ s (n + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := h.lo (n + m)
      push_cast
      rw [← add_assoc]
      linarith
  by_contra hcon
  push Not at hcon
  have hall : ∀ m, s (n + m) ≤ t := by
    intro m
    induction m with
    | zero => simpa using ht
    | succ m ih => exact hcon (n + m) (by omega) ih
  obtain ⟨m, hm⟩ := exists_nat_gt ((t - s n) / δ)
  have h1 := hgrow m
  have h2 := hall m
  rw [div_lt_iff₀ hδ] at hm
  linarith

/-! ### Standing assumptions and the terminal conditions -/

/-- Assumptions on the data. The source states nonnegativity; positive definiteness of the stage cost and
boundedness of the dynamics (for example continuous `f` on compact `X × U`) are needed and added. -/
structure Standing (P : Problem E F) (M : ℝ) : Prop where
  cost_nonneg : ∀ x ∈ P.X, ∀ u ∈ P.U, 0 ≤ P.ℓ x u
  cost_posdef : ∀ ε > 0, ∃ c > 0, ∀ x ∈ P.X, ∀ u ∈ P.U, ε ≤ ‖x‖ → c ≤ P.ℓ x u
  Vf_nonneg : ∀ x ∈ P.X, 0 ≤ P.Vf x
  bounded : ∀ x ∈ P.X, ∀ u ∈ P.U, ‖P.f x u‖ ≤ M

/-- Condition iv) of Theorem 1 in integrated form: from every point of `{x ∈ X | Vf x ≤ γ}` and for every
duration `τ ≤ T` there is an admissible pair along which `Vf` pays for the stage cost. -/
def LocalDecrease (P : Problem E F) (T γ : ℝ) : Prop :=
  ∀ z ∈ P.X, P.Vf z ≤ γ → ∀ τ ∈ Icc (0 : ℝ) T,
    ∃ x u, Adm P τ z x u ∧ P.Vf (x τ) + run P τ x u ≤ P.Vf z

/-- Condition iv) of Theorem 1 as printed, (3a)-(3c), for continuous inputs. -/
def LocalControl [TopologicalSpace F] (P : Problem E F) (T γ : ℝ) : Prop :=
  ∀ z ∈ P.X, P.Vf z ≤ γ → ∃ (x : ℝ → E) (u : ℝ → F), x 0 = z ∧ ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc (0 : ℝ) T, u t ∈ P.U ∧ x t ∈ P.X ∧ P.Vf (x t) ≤ γ ∧
      HasDerivWithinAt x (P.f (x t) (u t)) (Icc 0 T) t ∧
      fderiv ℝ P.Vf (x t) (P.f (x t) (u t)) + P.ℓ (x t) (u t) ≤ 0

theorem int_of {G : Type*} [NormedAddCommGroup G] {g : ℝ → G} {t T : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) : IntervalIntegrable g volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le h0]
  exact hg.mono (Icc_subset_Icc le_rfl h1)

/-- The printed condition (3a)-(3c) implies the integrated one, for continuous data and `Vf` of class
`C¹`. -/
theorem LocalControl.localDecrease [CompleteSpace E] [TopologicalSpace F] {P : Problem E F} {T γ : ℝ}
    (hf : Continuous fun z : E × F => P.f z.1 z.2) (hl : Continuous fun z : E × F => P.ℓ z.1 z.2)
    (hV : ContDiff ℝ 1 P.Vf) (h : LocalControl P T γ) : LocalDecrease P T γ := by
  intro z hz hzγ τ hτ
  obtain ⟨x, u, hx0, hu, hxu⟩ := h z hz hzγ
  have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hxu t ht).2.2.2.1.continuousWithinAt
  have hpair : ContinuousOn (fun t => (x t, u t)) (Icc 0 T) := hxc.prodMk hu
  have hfc : ContinuousOn (fun t => P.f (x t) (u t)) (Icc 0 T) := hf.comp_continuousOn hpair
  have hlc : ContinuousOn (fun t => P.ℓ (x t) (u t)) (Icc 0 T) := hl.comp_continuousOn hpair
  refine ⟨x, u, ⟨fun t ht => (hxu t (hsub ht)).1, fun t ht => (hxu t (hsub ht)).2.1,
    int_of hτ.1 hτ.2 hfc, ?_, int_of hτ.1 hτ.2 hlc⟩, ?_⟩
  · intro t ht
    have htT : t ≤ T := ht.2.trans hτ.2
    have h1 := integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hxc.mono (Icc_subset_Icc le_rfl htT))
      (fun r hr => ((hxu r ⟨hr.1.le, hr.2.le.trans htT⟩).2.2.2.1).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le htT)))
      (int_of ht.1 htT hfc)
    rw [h1, hx0]; abel
  · have hVd : ∀ y, HasFDerivAt P.Vf (fderiv ℝ P.Vf y) y := fun y =>
      (hV.differentiable (by norm_num) y).hasFDerivAt
    have hgc : ContinuousOn (fun t => fderiv ℝ P.Vf (x t) (P.f (x t) (u t))) (Icc 0 T) := by
      have h1 : ContinuousOn (fun t => fderiv ℝ P.Vf (x t)) (Icc 0 T) :=
        (hV.continuous_fderiv (by norm_num)).comp_continuousOn hxc
      exact h1.clm_apply hfc
    have h1 := integral_eq_sub_of_hasDerivAt_of_le hτ.1
      (f := fun t => P.Vf (x t))
      (hV.continuous.comp_continuousOn (hxc.mono hsub))
      (fun r hr => (hVd (x r)).comp_hasDerivAt r
        (((hxu r ⟨hr.1.le, hr.2.le.trans hτ.2⟩).2.2.2.1).hasDerivAt
          (Icc_mem_nhds hr.1 (hr.2.trans_le hτ.2))))
      (int_of hτ.1 hτ.2 hgc)
    have h2 : run P τ x u ≤ ∫ t in (0 : ℝ)..τ, -(fderiv ℝ P.Vf (x t) (P.f (x t) (u t))) := by
      refine integral_mono_on hτ.1 (int_of hτ.1 hτ.2 hlc) (int_of hτ.1 hτ.2 hgc).neg ?_
      intro t ht
      have := (hxu t (hsub ht)).2.2.2.2
      linarith
    rw [intervalIntegral.integral_neg, h1, hx0] at h2
    linarith

/-! ### One step of the closed loop -/

theorem run_nonneg {P : Problem E F} {M τ : ℝ} (hP : Standing P M) (hτ : 0 ≤ τ) {z : E} {x : ℝ → E}
    {u : ℝ → F} (h : Adm P τ z x u) : 0 ≤ run P τ x u :=
  integral_nonneg hτ fun t ht => hP.cost_nonneg _ (h.state t ht) _ (h.input t ht)

/-- If the terminal constraint happens to hold, the optimal value decreases by the stage cost that was
spent, for every switching time `τ ≤ T`. -/
theorem value_decrease {P : Problem E F} {M β T γ τ : ℝ} (hP : Standing P M)
    (hloc : LocalDecrease P T γ) (hβ : 1 ≤ β) (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) {z : E} {x y : ℝ → E}
    {u w : ℝ → F} (hx : Adm P T z x u) (hend : P.Vf (x T) ≤ γ) (hy : IsOptimal P β T (x τ) y w) :
    J P β T y w + run P τ x u ≤ J P β T x u := by
  have hT : 0 ≤ T := hτ0.trans hτ
  obtain ⟨y', w', hy', hdec⟩ := hloc (x T) (hx.state T ⟨hT, le_rfl⟩) hend τ ⟨hτ0, hτ⟩
  have ht := hx.tail hτ0 hτ
  have hst : (fun t => x (τ + t)) (T - τ) = x T := by simp
  have hy'' : Adm P τ ((fun t => x (τ + t)) (T - τ)) y' w' := by rw [hst]; exact hy'
  have hc := ht.concat (sub_nonneg.2 hτ) hτ0 hy''
  have hr := run_concat (sub_nonneg.2 hτ) hτ0 ht hy''
  have he := join_end (a := T - τ) (x := fun t => x (τ + t)) hτ0 hy''
  rw [sub_add_cancel] at hc hr he
  have h1 := hy.2 _ _ hc
  have h2 : J P β T (join (T - τ) (fun t => x (τ + t)) y') (join (T - τ) (fun t => u (τ + t)) w')
      = run P (T - τ) (fun t => x (τ + t)) (fun t => u (τ + t)) + run P τ y' w'
        + β * P.Vf (y' τ) := by
    simp only [J]; rw [hr, he]
  have h3 := run_tail hx hτ0 hτ
  have h4 : 0 ≤ run P τ y' w' := run_nonneg hP hτ0 hy'
  have h5 : β * P.Vf (y' τ) + run P τ y' w' ≤ β * P.Vf (x T) := by nlinarith
  rw [h2] at h1
  have h6 : J P β T x u = run P T x u + β * P.Vf (x T) := rfl
  rw [h6]
  linarith

/-- A pair with bounded dynamics is Lipschitz in time. -/
theorem Adm.lipschitz {P : Problem E F} {M τ : ℝ} (hP : Standing P M) {z : E} {x : ℝ → E} {u : ℝ → F}
    (h : Adm P τ z x u) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ τ) :
    ‖x b - x a‖ ≤ M * (b - a) := by
  have h1 := h.sol a ⟨ha, hab.trans hb⟩
  have h2 := h.sol b ⟨ha.trans hab, hb⟩
  have i1 : IntervalIntegrable (fun t => P.f (x t) (u t)) volume 0 a :=
    h.intf.mono_set (sub_uIcc le_rfl ha (hab.trans hb))
  have i2 : IntervalIntegrable (fun t => P.f (x t) (u t)) volume a b :=
    h.intf.mono_set (sub_uIcc ha hab hb)
  have h3 := integral_add_adjacent_intervals i1 i2
  have h4 : x b - x a = ∫ s in a..b, P.f (x s) (u s) := by rw [h2, h1, ← h3]; abel
  rw [h4]
  have h5 := norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
    (f := fun s => P.f (x s) (u s)) (fun t ht => by
      rw [uIoc_of_le hab] at ht
      have hm : t ∈ Icc (0 : ℝ) τ := ⟨ha.trans ht.1.le, ht.2.trans hb⟩
      exact hP.bounded _ (h.state t hm) _ (h.input t hm))
  rwa [abs_of_nonneg (sub_nonneg.2 hab)] at h5

/-- If the state is far from the origin at some time of a stretch of length at least `δ`, the stretch
costs at least a fixed amount. -/
theorem run_lower {P : Problem E F} {M T δ : ℝ} (hP : Standing P M) (hM : 0 < M) (hδ : 0 < δ) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ (z : E) (x : ℝ → E) (u : ℝ → F) (τ : ℝ), Adm P T z x u → δ ≤ τ → τ ≤ T →
      ∀ t ∈ Icc (0 : ℝ) τ, 2 * ε ≤ ‖x t‖ → η ≤ run P τ x u := by
  obtain ⟨c, hc, hcl⟩ := hP.cost_posdef ε hε
  set h := min (δ / 2) (ε / M) with hh
  have hh0 : 0 < h := lt_min (by linarith) (div_pos hε hM)
  have hh1 : h ≤ δ / 2 := min_le_left _ _
  have hh2 : M * h ≤ ε := by
    have : h ≤ ε / M := min_le_right _ _
    rw [le_div_iff₀ hM] at this; linarith
  refine ⟨c * h, mul_pos hc hh0, ?_⟩
  intro z x u τ hx hδτ hτT t ht hbig
  have hτ0 : 0 ≤ τ := by linarith
  -- a window `[a, a + h]` inside `[0, τ]` on which the state stays outside the `ε`-ball
  obtain ⟨a, ha0, haτ, hwin⟩ : ∃ a, 0 ≤ a ∧ a + h ≤ τ ∧ ∀ r ∈ Icc a (a + h), ε ≤ ‖x r‖ := by
    by_cases hc2 : t + h ≤ τ
    · refine ⟨t, ht.1, hc2, fun r hr => ?_⟩
      have h1 := hx.lipschitz hP ht.1 hr.1 (hr.2.trans (hc2.trans hτT))
      have h2 : M * (r - t) ≤ ε := le_trans (by
        apply mul_le_mul_of_nonneg_left _ hM.le; linarith [hr.2]) hh2
      have h3 : ‖x t‖ ≤ ‖x r‖ + ‖x r - x t‖ := by
        have := norm_sub_norm_le (x t) (x r)
        rw [norm_sub_rev] at this; linarith
      linarith
    · push Not at hc2
      refine ⟨t - h, by linarith, by linarith [ht.2], fun r hr => ?_⟩
      have hr2 : r ≤ t := by linarith [hr.2]
      have h1 := hx.lipschitz hP (a := r) (b := t) (by linarith [hr.1]) hr2 (ht.2.trans hτT)
      have h2 : M * (t - r) ≤ ε := le_trans (by
        apply mul_le_mul_of_nonneg_left _ hM.le; linarith [hr.1]) hh2
      have h3 : ‖x t‖ ≤ ‖x r‖ + ‖x t - x r‖ := by
        have := norm_sub_norm_le (x t) (x r)
        linarith
      linarith
  have il : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ τ →
      IntervalIntegrable (fun t => P.ℓ (x t) (u t)) volume p q := fun h0 h1 h2 =>
    hx.intl.mono_set (sub_uIcc h0 h1 (h2.trans hτT))
  have nn : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ τ → 0 ≤ ∫ t in p..q, P.ℓ (x t) (u t) := by
    intro p q h0 h1 h2
    refine integral_nonneg h1 fun r hr => ?_
    have hm : r ∈ Icc (0 : ℝ) T := ⟨h0.trans hr.1, hr.2.trans (h2.trans hτT)⟩
    exact hP.cost_nonneg _ (hx.state r hm) _ (hx.input r hm)
  have hmid : c * h ≤ ∫ t in a..(a + h), P.ℓ (x t) (u t) := by
    have h1 : ∫ _ in a..(a + h), c = c * h := by simp [mul_comm]
    rw [← h1]
    refine integral_mono_on (by linarith) (by simp) (il ha0 (by linarith) haτ) fun r hr => ?_
    have hm : r ∈ Icc (0 : ℝ) T := ⟨ha0.trans hr.1, hr.2.trans (haτ.trans hτT)⟩
    exact hcl _ (hx.state r hm) _ (hx.input r hm) (hwin r hr)
  have e1 := integral_add_adjacent_intervals (il le_rfl ha0 (by linarith))
    (il ha0 (by linarith : a ≤ a + h) haτ)
  have e2 := integral_add_adjacent_intervals (il le_rfl (by linarith : (0 : ℝ) ≤ a + h) haτ)
    (il (by linarith) haτ le_rfl)
  have n1 := nn le_rfl ha0 (by linarith)
  have n2 := nn (by linarith : (0 : ℝ) ≤ a + h) haτ le_rfl
  simp only [run]
  linarith

/-! ### The repaired theorem -/

/-- Along every nominal closed loop the optimal values stay below `β γ`, hence every plan satisfies the
terminal constraint although it is not imposed, and the values decrease by the cost that was spent. -/
theorem invariant {P : Problem E F} {M β T γ δ : ℝ} (hP : Standing P M) (hloc : LocalDecrease P T γ)
    (hβ : 1 ≤ β) (hδ : 0 < δ) {x₀ : E} {y : ℝ → E} {w : ℝ → F} (hy : Adm P T x₀ y w)
    (hyγ : J P β T y w ≤ β * γ) {s : ℕ → ℝ} {xb : ℕ → ℝ → E} {ub : ℕ → ℝ → F} {x : ℝ → E}
    (h : ClosedLoop P β T δ x₀ s xb ub x) (k : ℕ) :
    P.Vf (xb k T) ≤ γ ∧ J P β T (xb (k + 1)) (ub (k + 1)) + run P (s (k + 1) - s k) (xb k) (ub k)
      ≤ J P β T (xb k) (ub k) := by
  have hT : 0 ≤ T := by linarith [h.lo 0, h.hi 0]
  have hterm : ∀ k, J P β T (xb k) (ub k) ≤ β * γ → P.Vf (xb k T) ≤ γ := by
    intro k hk
    have h1 := run_nonneg hP hT (h.opt k).1
    have h2 : J P β T (xb k) (ub k) = run P T (xb k) (ub k) + β * P.Vf (xb k T) := rfl
    have h3 : β * P.Vf (xb k T) ≤ β * γ := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  have hstep : ∀ k, P.Vf (xb k T) ≤ γ →
      J P β T (xb (k + 1)) (ub (k + 1)) + run P (s (k + 1) - s k) (xb k) (ub k)
        ≤ J P β T (xb k) (ub k) := by
    intro k hk
    have hτ0 : 0 ≤ s (k + 1) - s k := hδ.le.trans (h.lo k)
    have h1 := h.follow k (s (k + 1) - s k) ⟨hτ0, le_rfl⟩
    rw [add_sub_cancel] at h1
    have h2 := h.opt (k + 1)
    rw [h1] at h2
    exact value_decrease hP hloc hβ hτ0 (h.hi k).le (h.opt k).1 hk h2
  have hJ : ∀ k, J P β T (xb k) (ub k) ≤ β * γ := by
    intro k
    induction k with
    | zero =>
      have h1 := h.opt 0
      rw [h.s0, h.init] at h1
      exact (h1.2 _ _ hy).trans hyγ
    | succ k ih =>
      have h1 := hstep k (hterm k ih)
      have h2 := run_nonneg hP (hδ.le.trans (h.lo k))
        (z := x (s k)) (x := xb k) (u := ub k) (by
          have h3 := (h.opt k).1
          have hle := (h.hi k).le
          exact ⟨fun t ht => h3.input t ⟨ht.1, ht.2.trans hle⟩,
            fun t ht => h3.state t ⟨ht.1, ht.2.trans hle⟩,
            h3.intf.mono_set (sub_uIcc le_rfl (hδ.le.trans (h.lo k)) hle),
            fun t ht => h3.sol t ⟨ht.1, ht.2.trans hle⟩,
            h3.intl.mono_set (sub_uIcc le_rfl (hδ.le.trans (h.lo k)) hle)⟩)
      linarith
  exact ⟨hterm k (hJ k), hstep k (hterm k (hJ k))⟩

/-- Every closed loop whose first value is at most `β γ` converges to the origin. -/
theorem tendsto_zero {P : Problem E F} {M β T γ δ : ℝ} (hP : Standing P M) (hM : 0 < M)
    (hloc : LocalDecrease P T γ) (hβ : 1 ≤ β) (hδ : 0 < δ) {x₀ : E} {y : ℝ → E} {w : ℝ → F}
    (hy : Adm P T x₀ y w) (hyγ : J P β T y w ≤ β * γ) {s : ℕ → ℝ} {xb : ℕ → ℝ → E}
    {ub : ℕ → ℝ → F} {x : ℝ → E} (h : ClosedLoop P β T δ x₀ s xb ub x) :
    Tendsto x atTop (𝓝 0) := by
  have hT : 0 ≤ T := by linarith [h.lo 0, h.hi 0]
  have hinv := invariant hP hloc hβ hδ hy hyγ h
  set V : ℕ → ℝ := fun k => J P β T (xb k) (ub k) with hV
  have hV0 : ∀ k, 0 ≤ V k := by
    intro k
    have h1 := run_nonneg hP hT (h.opt k).1
    have h2 := hP.Vf_nonneg _ ((h.opt k).1.state T ⟨hT, le_rfl⟩)
    have h3 : 0 ≤ β * P.Vf (xb k T) := mul_nonneg (by linarith) h2
    change 0 ≤ run P T (xb k) (ub k) + β * P.Vf (xb k T)
    linarith
  have hrest : ∀ k, Adm P (s (k + 1) - s k) (x (s k)) (xb k) (ub k) := by
    intro k
    have h3 := (h.opt k).1
    have hle := (h.hi k).le
    exact ⟨fun t ht => h3.input t ⟨ht.1, ht.2.trans hle⟩,
      fun t ht => h3.state t ⟨ht.1, ht.2.trans hle⟩,
      h3.intf.mono_set (sub_uIcc le_rfl (hδ.le.trans (h.lo k)) hle),
      fun t ht => h3.sol t ⟨ht.1, ht.2.trans hle⟩,
      h3.intl.mono_set (sub_uIcc le_rfl (hδ.le.trans (h.lo k)) hle)⟩
  have hanti : Antitone V := antitone_nat_of_succ_le fun k => by
    have h1 := (hinv k).2
    have h2 := run_nonneg hP (hδ.le.trans (h.lo k)) (hrest k)
    change V (k + 1) ≤ V k
    simp only [hV]; linarith
  have hlim : Tendsto V atTop (𝓝 (⨅ k, V k)) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact hV0 k⟩
  have hdiff : Tendsto (fun k => V k - V (k + 1)) atTop (𝓝 0) := by
    have := hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
    simpa using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hlow⟩ := run_lower (T := T) hP hM hδ (ε := ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hdiff) η hη
  refine ⟨s K, fun t ht => ?_⟩
  obtain ⟨k, hKk, hk1, hk2⟩ := h.cover hδ ht
  have hm : t - s k ∈ Icc (0 : ℝ) (s (k + 1) - s k) := ⟨by linarith, by linarith⟩
  have hfol := h.follow k _ hm
  rw [add_sub_cancel] at hfol
  rw [dist_zero_right, hfol]
  by_contra hcon
  push Not at hcon
  have h1 := hlow (x (s k)) (xb k) (ub k) _ (h.opt k).1 (h.lo k) (h.hi k).le _ hm
    (by linarith)
  have h2 := hK k hKk
  rw [Real.dist_0_eq_abs] at h2
  have h3 := (hinv k).2
  have h4 := le_abs_self (V k - V (k + 1))
  simp only [hV] at h2 h4
  linarith

/-- **Theorem 2, repaired.** Suppose that from `x₀` some admissible pair reaches, at the horizon `T`
itself, a point where `Vf` is smaller than `γ` (for instance the origin). Then there is an explicit `β₀`
such that for every `β ≥ β₀`, every nominal closed loop of the event-triggered scheme without terminal
constraint converges to the origin, for all plan activation times with `δ ≤ s (k+1) - s k < T`, that is,
for all triggering thresholds and all delays; moreover every plan satisfies the terminal constraint. -/
theorem theorem2_repaired {P : Problem E F} {M T γ : ℝ} (hP : Standing P M) (hM : 0 < M)
    (hloc : LocalDecrease P T γ) {x₀ : E} {y : ℝ → E} {w : ℝ → F} (hy : Adm P T x₀ y w)
    (hyγ : P.Vf (y T) < γ) {β : ℝ}
    (hβ : max 1 (run P T y w / (γ - P.Vf (y T))) ≤ β) {δ : ℝ} (hδ : 0 < δ) {s : ℕ → ℝ}
    {xb : ℕ → ℝ → E} {ub : ℕ → ℝ → F} {x : ℝ → E} (h : ClosedLoop P β T δ x₀ s xb ub x) :
    Tendsto x atTop (𝓝 0) ∧ ∀ k, P.Vf (xb k T) ≤ γ := by
  have h1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have h2 : run P T y w / (γ - P.Vf (y T)) ≤ β := (le_max_right _ _).trans hβ
  have h3 : J P β T y w ≤ β * γ := by
    rw [div_le_iff₀ (by linarith)] at h2
    simp only [J]; nlinarith
  exact ⟨tendsto_zero hP hM hloc h1 hδ hy h3 h, fun k => (invariant hP hloc h1 hδ hy h3 h k).1⟩

/-- The form in which Theorem 2 is presumably meant: the origin is reachable **at the horizon `T`**, the
terminal conditions are the printed ones (3a)-(3c), and `β` is large. -/
theorem theorem2_repaired_printed [CompleteSpace E] [TopologicalSpace F] {P : Problem E F} {M T γ : ℝ}
    (hP : Standing P M) (hM : 0 < M) (hγ : 0 < γ)
    (hf : Continuous fun z : E × F => P.f z.1 z.2) (hl : Continuous fun z : E × F => P.ℓ z.1 z.2)
    (hV : ContDiff ℝ 1 P.Vf) (hV0 : P.Vf 0 = 0) (hloc : LocalControl P T γ) {x₀ : E}
    (hreach : ∃ y w, Adm P T x₀ y w ∧ y T = 0) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ δ > 0, ∀ s xb ub x, ClosedLoop P β T δ x₀ s xb ub x →
      Tendsto x atTop (𝓝 0) := by
  obtain ⟨y, w, hy, hy0⟩ := hreach
  have h1 : P.Vf (y T) < γ := by rw [hy0, hV0]; exact hγ
  exact ⟨_, fun β hβ δ hδ s xb ub x h =>
    (theorem2_repaired hP hM (hloc.localDecrease hf hl hV) hy h1 hβ hδ h).1⟩

end ETNMPC
