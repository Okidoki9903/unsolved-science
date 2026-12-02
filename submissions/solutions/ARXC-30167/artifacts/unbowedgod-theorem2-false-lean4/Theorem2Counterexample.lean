import Mathlib

/-!
# Audit of ARXC-30167: Theorem 2 of the source is false as printed

Source: Püttschneider, Golembiewski, Wagner, Wietfeld, Faulwasser, "Towards Event-Triggered NMPC for
Efficient 6G Communications: Experimental Results and Open Problems", arXiv:2409.18589v2, Section II.

Theorem 2 removes the terminal constraint of the event-triggered scheme. It claims: if the terminal
conditions of Theorem 1 hold for `{x ∈ X | Vf x ≤ γ}`, `γ > 0`, then "for any initial condition from which
x = 0 can be reached in finite time, there exists β < ∞" such that the scheme with terminal penalty `β Vf`
and without terminal constraint converges. The source gives "a brief sketch of the proof".

* `theorem2_false`: for every horizon `T > 0` there is a plant that satisfies every hypothesis (two
  integrators with a state-dependent effectiveness of one input, globally Lipschitz dynamics, no state
  constraints, compact convex inputs, and the cost design of Section III-A: quadratic stage cost, terminal
  penalty from the Riccati equation) and for which the conclusion fails.
* `closedLoop_rests`, `no_closedLoop_converges`: from the state `(T + 2, 0)`, for every `β ≥ 0`, every
  closed loop rests there forever, for all delays and all triggering thresholds.
* `theorem1_false`: Theorem 1 as printed admits `ℓ = 0` and fails for it.

The gap: "in finite time" has to be "at the horizon `T`". The companion reduction in this folder proves
the corrected theorem in full.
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

/-! ### The statements of the source -/

section Statements

/-- Conditions i) and iv) of Theorem 1 for the terminal region `{x ∈ X | Vf x ≤ γ}`; iv) is stated with
continuous inputs. -/
structure TerminalConditions [TopologicalSpace F] (P : Problem E F) (T γ : ℝ) : Prop where
  smooth : ContDiff ℝ 1 P.Vf
  zero : P.Vf 0 = 0
  nonneg : ∀ x ∈ P.X, 0 ≤ P.Vf x
  closed : IsClosed {x | x ∈ P.X ∧ P.Vf x ≤ γ}
  connected : IsConnected {x | x ∈ P.X ∧ P.Vf x ≤ γ}
  origin : (0 : E) ∈ {x | x ∈ P.X ∧ P.Vf x ≤ γ}
  control : ∀ z ∈ P.X, P.Vf z ≤ γ → ∃ (x : ℝ → E) (u : ℝ → F), x 0 = z ∧ ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc (0 : ℝ) T, u t ∈ P.U ∧ x t ∈ P.X ∧ P.Vf (x t) ≤ γ ∧
      HasDerivWithinAt x (P.f (x t) (u t)) (Icc 0 T) t ∧
      fderiv ℝ P.Vf (x t) (P.f (x t) (u t)) + P.ℓ (x t) (u t) ≤ 0

/-- **Theorem 2 as printed**: if the terminal conditions hold, then for every initial condition from which
`x = 0` can be reached in finite time there is a weight `β` such that the scheme without terminal
constraint converges. -/
def Theorem2AsPrinted [TopologicalSpace F] (P : Problem E F) (T : ℝ) : Prop :=
  ∀ γ > 0, TerminalConditions P T γ → ∀ x₀, (∃ τ ≥ 0, ∃ x u, Adm P τ x₀ x u ∧ x τ = 0) →
    ∃ β : ℝ, 0 ≤ β ∧ ∀ δ > 0, ∀ s xb ub x, ClosedLoop P β T δ x₀ s xb ub x →
      Tendsto x atTop (𝓝 0)

/-- `(x, u)` solves OCP (2), with the terminal constraint `Vf (x T) ≤ γ`. -/
def IsOptimalTC (P : Problem E F) (T γ : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → F) : Prop :=
  Adm P T x₀ x u ∧ P.Vf (x T) ≤ γ ∧
    ∀ y w, Adm P T x₀ y w → P.Vf (y T) ≤ γ → J P 1 T x u ≤ J P 1 T y w

/-- **Theorem 1 as printed** (conditions i)-v), nonnegative stage cost, nominal closed loop): every closed
loop of the scheme with terminal constraint converges to the origin. -/
def Theorem1AsPrinted [TopologicalSpace F] (P : Problem E F) (T : ℝ) : Prop :=
  (∀ x ∈ P.X, ∀ u ∈ P.U, 0 ≤ P.ℓ x u) → ∀ γ > 0, TerminalConditions P T γ → ∀ x₀,
    (∃ y w, Adm P T x₀ y w ∧ P.Vf (y T) ≤ γ) → ∀ δ > 0, ∀ (s : ℕ → ℝ) (xb : ℕ → ℝ → E)
      (ub : ℕ → ℝ → F) (x : ℝ → E), s 0 = 0 → (∀ k, δ ≤ s (k + 1) - s k ∧ s (k + 1) - s k < T) →
      x 0 = x₀ → (∀ k, IsOptimalTC P T γ (x (s k)) (xb k) (ub k)) →
      (∀ k, ∀ t ∈ Icc (0 : ℝ) (s (k + 1) - s k), x (s k + t) = xb k t) → Tendsto x atTop (𝓝 0)

theorem Adm.continuousOn {P : Problem E F} {τ : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → F} (hτ : 0 ≤ τ)
    (h : Adm P τ x₀ x u) : ContinuousOn x (Icc 0 τ) := by
  have h1 := continuousOn_primitive_interval' h.intf (left_mem_uIcc)
  rw [uIcc_of_le hτ] at h1
  exact (continuousOn_const.add h1).congr h.sol

end Statements

/-! ### The plant

Two integrators `ṗ = c(p, s) v`, `ṡ = w` with inputs `|v|, |w| ≤ 1`. The effectiveness `c` of the first
input is `1` near the origin and `1` once the second state has left `[-T, T]` by one unit, and it
vanishes for `|p| ≥ 2`, `|s| ≤ T`. Costs are those of Section III-A of the source: `ℓ = ½ xᵀQx + ½ uᵀRu`,
`Vf = ½ xᵀPx` with `Q = R = I`, and `P = I` solves the Riccati equation of the linearization `ẋ = u`. -/

/-- Effectiveness of the first input. -/
noncomputable def eff (T : ℝ) (x : ℝ × ℝ) : ℝ := min 1 (max 0 (2 - |x.1|) + max 0 (|x.2| - T))

/-- The plant with its constraints and costs. -/
noncomputable def plant (T : ℝ) : Problem (ℝ × ℝ) (ℝ × ℝ) where
  f x u := (eff T x * u.1, u.2)
  X := univ
  U := {u | |u.1| ≤ 1 ∧ |u.2| ≤ 1}
  ℓ x u := (x.1 ^ 2 + x.2 ^ 2) / 2 + (u.1 ^ 2 + u.2 ^ 2) / 2
  Vf x := (x.1 ^ 2 + x.2 ^ 2) / 2

/-- The initial state from which every weight fails. -/
noncomputable def bad (T : ℝ) : ℝ × ℝ := (T + 2, 0)

theorem eff_nonneg (T : ℝ) (x : ℝ × ℝ) : 0 ≤ eff T x :=
  le_min zero_le_one (add_nonneg (le_max_left _ _) (le_max_left _ _))

theorem eff_le_one (T : ℝ) (x : ℝ × ℝ) : eff T x ≤ 1 := min_le_left _ _

theorem abs_eff_mul_le (T : ℝ) (x : ℝ × ℝ) {v : ℝ} (hv : |v| ≤ 1) : |eff T x * v| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (eff_nonneg T x)]
  calc eff T x * |v| ≤ 1 * 1 := mul_le_mul (eff_le_one T x) hv (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-! The plant is as regular as one can ask for. -/

theorem continuous_f (T : ℝ) : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => (plant T).f z.1 z.2 := by
  simp only [plant, eff]; fun_prop

theorem continuous_l (T : ℝ) : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => (plant T).ℓ z.1 z.2 := by
  simp only [plant]; fun_prop

theorem convex_isCompact_U (T : ℝ) : Convex ℝ (plant T).U ∧ IsCompact (plant T).U := by
  have h : (plant T).U = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    ext u
    change (|u.1| ≤ 1 ∧ |u.2| ≤ 1) ↔ ((-1 ≤ u.1 ∧ u.1 ≤ 1) ∧ (-1 ≤ u.2 ∧ u.2 ≤ 1))
    rw [abs_le, abs_le]
  rw [h]
  exact ⟨(convex_Icc _ _).prod (convex_Icc _ _), isCompact_Icc.prod isCompact_Icc⟩

/-- The dynamics are globally Lipschitz in the state, uniformly in the input. -/
theorem lipschitz_f (T : ℝ) {u : ℝ × ℝ} (hu : u ∈ (plant T).U) (x y : ℝ × ℝ) :
    ‖(plant T).f x u - (plant T).f y u‖ ≤ 2 * ‖x - y‖ := by
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    simpa using abs_max_sub_max_le_abs a b (0 : ℝ) |> fun h => by simpa [max_comm] using h
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
    have := abs_min_sub_min_le_max 1 a 1 b
    simpa using this
  have h1 : |x.1 - y.1| ≤ ‖x - y‖ := norm_fst_le (x - y)
  have h2 : |x.2 - y.2| ≤ ‖x - y‖ := norm_snd_le (x - y)
  have h3 : |eff T x - eff T y| ≤ 2 * ‖x - y‖ := by
    refine (hmin _ _).trans ?_
    have e : max 0 (2 - |x.1|) + max 0 (|x.2| - T) - (max 0 (2 - |y.1|) + max 0 (|y.2| - T))
        = (max 0 (2 - |x.1|) - max 0 (2 - |y.1|)) + (max 0 (|x.2| - T) - max 0 (|y.2| - T)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a1 := hmax (2 - |x.1|) (2 - |y.1|)
    have a2 := hmax (|x.2| - T) (|y.2| - T)
    have e1 : 2 - |x.1| - (2 - |y.1|) = |y.1| - |x.1| := by ring
    have e2 : |x.2| - T - (|y.2| - T) = |x.2| - |y.2| := by ring
    rw [e1] at a1
    rw [e2] at a2
    have b1 := abs_abs_sub_abs_le y.1 x.1
    have b2 := abs_abs_sub_abs_le x.2 y.2
    rw [abs_sub_comm y.1 x.1] at b1
    linarith
  have e : (plant T).f x u - (plant T).f y u = ((eff T x - eff T y) * u.1, 0) := by
    simp [plant, sub_mul]
  rw [e, Prod.norm_mk, norm_zero, Real.norm_eq_abs, abs_mul]
  refine max_le ?_ (by positivity)
  calc |eff T x - eff T y| * |u.1| ≤ (2 * ‖x - y‖) * 1 :=
        mul_le_mul h3 hu.1 (abs_nonneg _) (by positivity)
    _ = 2 * ‖x - y‖ := mul_one _

/-- The stage cost is positive definite. -/
theorem cost_posdef (T : ℝ) (x u : ℝ × ℝ) : ‖x‖ ^ 2 / 2 ≤ (plant T).ℓ x u := by
  have h : ‖x‖ ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2 := by
    rw [Prod.norm_def]
    rcases max_choice ‖x.1‖ ‖x.2‖ with h | h <;> rw [h, Real.norm_eq_abs, sq_abs] <;>
      nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  simp only [plant]
  nlinarith [sq_nonneg u.1, sq_nonneg u.2]

/-- The gradient of `Vf`. -/
theorem fderiv_Vf (T : ℝ) (x h : ℝ × ℝ) :
    fderiv ℝ (plant T).Vf x h = x.1 * h.1 + x.2 * h.2 := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have h3 := ((h1.mul h1).add (h2.mul h2)).mul_const (1 / 2 : ℝ)
  have e : (plant T).Vf = fun y : ℝ × ℝ => (y.1 * y.1 + y.2 * y.2) * (1 / 2 : ℝ) := by
    funext y; simp only [plant]; ring
  have h4 : HasFDerivAt (plant T).Vf ((1 / 2 : ℝ) •
      (x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) x := by
    rw [e]; exact h3
  rw [h4.fderiv]
  change (1 / 2 : ℝ) * (x.1 * h.1 + x.1 * h.1 + (x.2 * h.2 + x.2 * h.2)) = _
  ring

/-- All terminal conditions of the source hold, with terminal region the closed unit disc. -/
theorem terminalConditions (T : ℝ) : TerminalConditions (plant T) T (1 / 2) := by
  have hset : {x | x ∈ (plant T).X ∧ (plant T).Vf x ≤ 1 / 2}
      = {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ 1} := by
    ext x
    simp only [plant, mem_univ, true_and, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [plant]; fun_prop
  · simp [plant]
  · intro x _; simp only [plant]; positivity
  · rw [hset]
    exact isClosed_le (by fun_prop) continuous_const
  · rw [hset]
    have hconv : Convex ℝ {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ 1} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hx hy ⊢
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg ha hb, sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2),
        mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (x.1 - y.1)) (sq_nonneg (x.2 - y.2)))]
    exact ⟨⟨0, by simp⟩, hconv.isPreconnected⟩
  · simp [plant]
  · intro z _ hz
    have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ 1 := by
      simp only [plant] at hz; linarith
    refine ⟨fun t => (Real.exp (-t) * z.1, Real.exp (-t) * z.2),
      fun t => (-(Real.exp (-t) * z.1), -(Real.exp (-t) * z.2)), by simp, ?_, ?_⟩
    · exact Continuous.continuousOn (by fun_prop)
    · intro t ht
      have he0 : 0 < Real.exp (-t) := Real.exp_pos _
      have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
      have he2 : Real.exp (-t) ^ 2 ≤ 1 := by nlinarith
      have hp : |Real.exp (-t) * z.1| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]
        rw [mul_pow]
        nlinarith [sq_nonneg z.1, sq_nonneg z.2, sq_nonneg (Real.exp (-t))]
      have hs : |Real.exp (-t) * z.2| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]
        rw [mul_pow]
        nlinarith [sq_nonneg z.1, sq_nonneg z.2, sq_nonneg (Real.exp (-t))]
      have heff : eff T (Real.exp (-t) * z.1, Real.exp (-t) * z.2) = 1 := by
        refine min_eq_left ?_
        have h1 : 1 ≤ max 0 (2 - |Real.exp (-t) * z.1|) := le_max_of_le_right (by linarith)
        have h2 := le_max_left (0 : ℝ) (|Real.exp (-t) * z.2| - T)
        linarith
      have hf : (plant T).f (Real.exp (-t) * z.1, Real.exp (-t) * z.2)
          (-(Real.exp (-t) * z.1), -(Real.exp (-t) * z.2))
          = (-(Real.exp (-t) * z.1), -(Real.exp (-t) * z.2)) := by
        change (eff T _ * _, _) = _
        rw [heff, one_mul]
      refine ⟨?_, mem_univ _, ?_, ?_, ?_⟩
      · change |_| ≤ 1 ∧ |_| ≤ 1
        exact ⟨by rw [abs_neg]; exact hp, by rw [abs_neg]; exact hs⟩
      · simp only [plant]
        rw [mul_pow, mul_pow]
        nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      · rw [hf]
        have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        have h1 := (hexp.mul_const z.1).prodMk (hexp.mul_const z.2)
        simpa [neg_mul] using h1.hasDerivWithinAt
      · rw [hf, fderiv_Vf]
        simp only [plant]
        nlinarith

/-! ### The origin is reachable in finite time -/

/-- Straight segments driven by a constant input. -/
theorem adm_segment (T : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (z e u : ℝ × ℝ) (hu : u ∈ (plant T).U)
    (h : ∀ t ∈ Icc (0 : ℝ) τ, (plant T).f (z + t • e) u = e) :
    Adm (plant T) τ z (fun t => z + t • e) (fun _ => u) := by
  refine ⟨fun _ _ => hu, fun _ _ => mem_univ _, ?_, ?_, ?_⟩
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hτ]
    exact continuousOn_const.congr h
  · intro t ht
    have h1 : ∫ s in (0 : ℝ)..t, (plant T).f (z + s • e) u = ∫ _ in (0 : ℝ)..t, e := by
      refine integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      exact h s ⟨hs.1, hs.2.trans ht.2⟩
    rw [h1]; simp
  · refine Continuous.intervalIntegrable ?_ _ _
    exact (continuous_l T).comp (by fun_prop : Continuous fun t : ℝ => (z + t • e, u))

/-- From the bad state the origin is reached in time `3T + 4`. -/
theorem reachable {T : ℝ} (hT : 0 < T) :
    ∃ τ ≥ 0, ∃ x u, Adm (plant T) τ (bad T) x u ∧ x τ = 0 := by
  have h1 := adm_segment T (τ := T + 1) (by linarith) (bad T) (0, 1) (0, 1) (by simp [plant])
    (by intro t _; simp [plant])
  have h2 : Adm (plant T) (T + 2) ((fun t : ℝ => bad T + t • ((0, 1) : ℝ × ℝ)) (T + 1))
      (fun t => (T + 2, T + 1) + t • ((-1, 0) : ℝ × ℝ)) (fun _ => (-1, 0)) := by
    have e : (fun t : ℝ => bad T + t • ((0, 1) : ℝ × ℝ)) (T + 1) = (T + 2, T + 1) := by
      simp [bad]
    rw [e]
    refine adm_segment T (by linarith) _ _ _ (by simp [plant]) ?_
    intro t _
    have heff : eff T ((T + 2, T + 1) + t • ((-1, 0) : ℝ × ℝ)) = 1 := by
      refine min_eq_left ?_
      have e1 : |(((T + 2, T + 1) : ℝ × ℝ) + t • ((-1, 0) : ℝ × ℝ)).2| = T + 1 := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
        exact abs_of_pos (by linarith)
      rw [e1]
      have h3 := le_max_left (0 : ℝ) (2 - |(((T + 2, T + 1) : ℝ × ℝ) + t • ((-1, 0) : ℝ × ℝ)).1|)
      have h4 : (1 : ℝ) ≤ max 0 (T + 1 - T) := le_max_of_le_right (by linarith)
      linarith
    change (eff T _ * _, _) = _
    rw [heff]; simp
  have h12 := h1.concat (by linarith) (by linarith) h2
  have e12 := join_end (a := T + 1) (b := T + 2)
    (x := fun t : ℝ => bad T + t • ((0, 1) : ℝ × ℝ)) (by linarith) h2
  have h3 : Adm (plant T) (T + 1)
      (join (T + 1) (fun t : ℝ => bad T + t • ((0, 1) : ℝ × ℝ))
        (fun t => (T + 2, T + 1) + t • ((-1, 0) : ℝ × ℝ)) (T + 1 + (T + 2)))
      (fun t => (0, T + 1) + t • ((0, -1) : ℝ × ℝ)) (fun _ => (0, -1)) := by
    rw [e12]
    have e : ((T + 2, T + 1) : ℝ × ℝ) + (T + 2) • ((-1, 0) : ℝ × ℝ) = (0, T + 1) := by
      simp
    change Adm (plant T) (T + 1) (((T + 2, T + 1) : ℝ × ℝ) + (T + 2) • ((-1, 0) : ℝ × ℝ)) _ _
    rw [e]
    exact adm_segment T (by linarith) _ _ _ (by simp [plant]) (by intro t _; simp [plant])
  refine ⟨T + 1 + (T + 2) + (T + 1), by linarith, _, _,
    h12.concat (by linarith) (by linarith) h3, ?_⟩
  rw [join_end (x := join (T + 1) (fun t : ℝ => bad T + t • ((0, 1) : ℝ × ℝ))
    (fun t => (T + 2, T + 1) + t • ((-1, 0) : ℝ × ℝ))) (by linarith) h3]
  simp

/-! ### Every closed loop from the bad state is stuck -/

/-- Within the horizon, the first state cannot move at all. -/
theorem stuck {T : ℝ} {y w : ℝ → ℝ × ℝ} (h : Adm (plant T) T (bad T) y w) :
    ∀ t ∈ Icc (0 : ℝ) T, (y t).1 = T + 2 := by
  have hcomp : ∀ t ∈ Icc (0 : ℝ) T,
      (y t).1 = T + 2 + ∫ s in (0 : ℝ)..t, eff T (y s) * (w s).1 ∧
      (y t).2 = ∫ s in (0 : ℝ)..t, (w s).2 := by
    intro t ht
    have i : IntervalIntegrable (fun s => (plant T).f (y s) (w s)) volume 0 t :=
      h.intf.mono_set (sub_uIcc le_rfl ht.1 ht.2)
    have e1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm i
    have e2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm i
    have hs := h.sol t ht
    constructor
    · rw [hs]
      change T + 2 + (ContinuousLinearMap.fst ℝ ℝ ℝ) (∫ s in (0 : ℝ)..t, (plant T).f (y s) (w s)) = _
      rw [← e1]; rfl
    · rw [hs]
      change 0 + (ContinuousLinearMap.snd ℝ ℝ ℝ) (∫ s in (0 : ℝ)..t, (plant T).f (y s) (w s)) = _
      rw [← e2, zero_add]; rfl
  have hb : ∀ t ∈ Icc (0 : ℝ) T, 2 ≤ (y t).1 ∧ |(y t).2| ≤ T := by
    intro t ht
    obtain ⟨h1, h2⟩ := hcomp t ht
    have b1 := norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
      (f := fun s => eff T (y s) * (w s).1) (fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact abs_eff_mul_le T _ (h.input s ⟨hs.1.le, hs.2.trans ht.2⟩).1)
    have b2 := norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
      (f := fun s => (w s).2) (fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact (h.input s ⟨hs.1.le, hs.2.trans ht.2⟩).2)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1, one_mul] at b1 b2
    rw [h1, h2]
    have := (abs_le.1 b1).1
    exact ⟨by linarith [ht.2], b2.trans ht.2⟩
  intro t ht
  rw [(hcomp t ht).1]
  have h0 : ∫ s in (0 : ℝ)..t, eff T (y s) * (w s).1 = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    obtain ⟨b1, b2⟩ := hb s ⟨hs.1, hs.2.trans ht.2⟩
    have heff : eff T (y s) = 0 := by
      have a1 : max 0 (2 - |(y s).1|) = 0 := max_eq_left (by
        have := le_abs_self (y s).1; linarith)
      have a2 : max 0 (|(y s).2| - T) = 0 := max_eq_left (by linarith)
      simp [eff, a1, a2]
    simp [heff]
  rw [h0]; simp

/-- Resting at the bad state is admissible. -/
theorem adm_rest (T τ : ℝ) : Adm (plant T) τ (bad T) (fun _ => bad T) (fun _ => 0) := by
  have hf : (plant T).f (bad T) 0 = 0 := by simp [plant]
  refine ⟨fun _ _ => by simp [plant], fun _ _ => mem_univ _, ?_, ?_, ?_⟩
  · simp [hf]
  · intro t _; simp [hf]
  · simp

theorem J_rest (T β : ℝ) :
    J (plant T) β T (fun _ => bad T) (fun _ => 0) = T * ((T + 2) ^ 2 / 2) + β * ((T + 2) ^ 2 / 2) := by
  simp only [J, run, plant, bad, intervalIntegral.integral_const, smul_eq_mul]
  simp

/-- The cost of any admissible pair exceeds the cost of resting by at least the energy of the second
state. -/
theorem run_ge {T : ℝ} (hT : 0 ≤ T) {y w : ℝ → ℝ × ℝ} (h : Adm (plant T) T (bad T) y w) :
    T * ((T + 2) ^ 2 / 2) + ∫ t in (0 : ℝ)..T, (y t).2 ^ 2 / 2 ≤ run (plant T) T y w := by
  have hcont : ContinuousOn (fun t => (y t).2 ^ 2 / 2) (Icc 0 T) :=
    ((continuous_snd.comp_continuousOn (h.continuousOn hT)).pow 2).div_const 2
  have i2 : IntervalIntegrable (fun t => (y t).2 ^ 2 / 2) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hT]
  have e : T * ((T + 2) ^ 2 / 2) + ∫ t in (0 : ℝ)..T, (y t).2 ^ 2 / 2
      = ∫ t in (0 : ℝ)..T, ((T + 2) ^ 2 / 2 + (y t).2 ^ 2 / 2) := by
    rw [integral_add (by simp) i2, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [e]
  refine integral_mono_on hT ((by simp : IntervalIntegrable (fun _ : ℝ => (T + 2) ^ 2 / 2) volume 0 T).add
    i2) h.intl fun t ht => ?_
  have h1 := stuck h t ht
  simp only [plant]
  rw [h1]
  nlinarith [sq_nonneg (w t).1, sq_nonneg (w t).2]

/-- For every weight, resting is optimal. -/
theorem rest_optimal {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β) :
    IsOptimal (plant T) β T (bad T) (fun _ => bad T) (fun _ => 0) := by
  refine ⟨adm_rest T T, fun y w h => ?_⟩
  rw [J_rest]
  have h1 := run_ge hT h
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..T, (y t).2 ^ 2 / 2 :=
    integral_nonneg hT fun t _ => by positivity
  have h3 : (T + 2) ^ 2 / 2 ≤ (plant T).Vf (y T) := by
    have := stuck h T ⟨hT, le_rfl⟩
    simp only [plant]; rw [this]; nlinarith [sq_nonneg (y T).2]
  have h4 := mul_le_mul_of_nonneg_left h3 hβ
  simp only [J]
  linarith

/-- For every weight, resting is the only optimal motion. -/
theorem optimal_is_rest {T β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) {y w : ℝ → ℝ × ℝ}
    (h : IsOptimal (plant T) β T (bad T) y w) : ∀ t ∈ Icc (0 : ℝ) T, y t = bad T := by
  intro t ht
  have h1 := h.2 _ _ (adm_rest T T)
  rw [J_rest] at h1
  have h2 := run_ge hT.le h.1
  have h3 : (T + 2) ^ 2 / 2 ≤ (plant T).Vf (y T) := by
    have := stuck h.1 T ⟨hT.le, le_rfl⟩
    simp only [plant]; rw [this]; nlinarith [sq_nonneg (y T).2]
  have h4 := mul_le_mul_of_nonneg_left h3 hβ
  simp only [J] at h1
  have h5 : ∫ t in (0 : ℝ)..T, (y t).2 ^ 2 / 2 ≤ 0 := by linarith
  have hcont : ContinuousOn (fun t => (y t).2 ^ 2 / 2) (Icc 0 T) :=
    ((continuous_snd.comp_continuousOn (h.1.continuousOn hT.le)).pow 2).div_const 2
  have hzero : (y t).2 = 0 := by
    by_contra hne
    have := integral_pos hT hcont (fun r _ => by positivity) ⟨t, ht, by positivity⟩
    linarith
  have h6 := stuck h.1 t ht
  exact Prod.ext h6 hzero

/-- For every weight `β ≥ 0`, all delays and all triggering thresholds, every closed loop from the bad
state rests there forever. -/
theorem closedLoop_rests {T β δ : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) (hδ : 0 < δ) {s : ℕ → ℝ}
    {xb ub : ℕ → ℝ → ℝ × ℝ} {x : ℝ → ℝ × ℝ} (h : ClosedLoop (plant T) β T δ (bad T) s xb ub x) :
    ∀ t ≥ 0, x t = bad T := by
  have hk : ∀ k, x (s k) = bad T := by
    intro k
    induction k with
    | zero => rw [h.s0, h.init]
    | succ k ih =>
      have h1 := h.opt k
      rw [ih] at h1
      have hm : s (k + 1) - s k ∈ Icc (0 : ℝ) (s (k + 1) - s k) := ⟨hδ.le.trans (h.lo k), le_rfl⟩
      have h2 := h.follow k _ hm
      rw [add_sub_cancel] at h2
      rw [h2]
      exact optimal_is_rest hT hβ h1 _ ⟨hm.1, (h.hi k).le⟩
  intro t ht
  obtain ⟨k, _, h1, h2⟩ := h.cover hδ (n := 0) (t := t) (by rw [h.s0]; exact ht)
  have h3 := h.follow k (t - s k) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel] at h3
  rw [h3]
  have h4 := h.opt k
  rw [hk k] at h4
  exact optimal_is_rest hT hβ h4 _ ⟨by linarith, by linarith [h.hi k]⟩

/-- Such closed loops exist: the statement is not vacuous. -/
theorem exists_closedLoop {T β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) :
    ClosedLoop (plant T) β T (T / 2) (bad T) (fun k => k * (T / 2)) (fun _ _ => bad T)
      (fun _ _ => 0) (fun _ => bad T) := by
  refine ⟨by simp, fun k => ?_, fun k => ?_, rfl, fun _ => rest_optimal hT.le hβ, fun _ _ _ => rfl⟩
  · push_cast; linarith
  · push_cast; linarith

theorem bad_ne_zero {T : ℝ} (hT : 0 < T) : bad T ≠ 0 := by
  intro h
  have := congrArg Prod.fst h
  simp only [bad, Prod.fst_zero] at this
  linarith

/-- **Theorem 2 of the source is false as printed, for every horizon `T > 0`.** The plant has bounded,
globally Lipschitz dynamics, no state constraints, a compact convex input set, the quadratic stage cost
and the Riccati terminal penalty of Section III-A, and satisfies all terminal conditions. The origin is
reachable in finite time from `(T + 2, 0)`, yet for every weight `β ≥ 0` every nominal closed loop rests
at `(T + 2, 0)` forever. -/
theorem theorem2_false {T : ℝ} (hT : 0 < T) : ¬ Theorem2AsPrinted (plant T) T := by
  intro h
  obtain ⟨β, hβ, hconv⟩ := h (1 / 2) (by norm_num) (terminalConditions T) (bad T) (reachable hT)
  have h1 := hconv (T / 2) (by linarith) _ _ _ _ (exists_closedLoop hT hβ)
  exact bad_ne_zero hT (tendsto_nhds_unique tendsto_const_nhds h1)

/-- No closed loop converges, whatever the weight. -/
theorem no_closedLoop_converges {T β δ : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) (hδ : 0 < δ) {s : ℕ → ℝ}
    {xb ub : ℕ → ℝ → ℝ × ℝ} {x : ℝ → ℝ × ℝ} (h : ClosedLoop (plant T) β T δ (bad T) s xb ub x) :
    ¬ Tendsto x atTop (𝓝 0) := by
  intro hx
  have h1 : Tendsto x atTop (𝓝 (bad T)) := tendsto_const_nhds.congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (closedLoop_rests hT hβ hδ h t ht).symm)
  exact bad_ne_zero hT (tendsto_nhds_unique h1 hx)

/-! ### Theorem 1 needs a positive definite stage cost -/

/-- The integrator with zero costs. -/
def zeroCost : Problem ℝ ℝ where
  f _ u := u
  X := univ
  U := Icc (-1) 1
  ℓ _ _ := 0
  Vf _ := 0

/-- **Theorem 1 is false as printed**: conditions i)-v) and `ℓ : X × U → ℝ₊` do not exclude `ℓ = 0`, for
which a closed loop may rest anywhere. (The source uses positive definite costs in its experiments, so
this only concerns the statement.) -/
theorem theorem1_false {T : ℝ} (hT : 0 < T) : ¬ Theorem1AsPrinted zeroCost T := by
  intro h
  have hterm : TerminalConditions zeroCost T 1 := by
    have hset : {x | x ∈ zeroCost.X ∧ zeroCost.Vf x ≤ 1} = univ := by
      ext x; simp [zeroCost]
    refine ⟨contDiff_const, rfl, fun _ _ => le_rfl, by rw [hset]; exact isClosed_univ,
      by rw [hset]; exact isConnected_univ, by rw [hset]; exact mem_univ _, ?_⟩
    intro z _ _
    refine ⟨fun _ => z, fun _ => 0, rfl, continuousOn_const, fun t _ => ⟨by simp [zeroCost],
      mem_univ _, by simp [zeroCost], ?_, ?_⟩⟩
    · simpa [zeroCost] using hasDerivWithinAt_const t (Icc 0 T) z
    · simp [zeroCost]
  have hadm : Adm zeroCost T (1 : ℝ) (fun _ => 1) (fun _ => 0) :=
    ⟨fun _ _ => by simp [zeroCost], fun _ _ => mem_univ _, by simp [zeroCost],
      fun _ _ => by simp [zeroCost], by simp [zeroCost]⟩
  have hlim := h (fun _ _ _ _ => le_rfl) 1 one_pos hterm 1 ⟨_, _, hadm, by simp [zeroCost]⟩ (T / 2)
    (by linarith) (fun k => k * (T / 2)) (fun _ _ => 1) (fun _ _ => 0) (fun _ => 1) (by simp)
    (fun k => by push_cast; exact ⟨by linarith, by linarith⟩) rfl
    (fun _ => ⟨hadm, by simp [zeroCost], fun _ _ _ _ => by simp [J, run, zeroCost]⟩)
    (fun _ _ _ => rfl)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end ETNMPC
