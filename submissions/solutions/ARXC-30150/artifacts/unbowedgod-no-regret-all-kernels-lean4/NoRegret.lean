import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-
ARXC-30150: no-regret learning is possible for every continuous kernel on a compact domain.

Source: S. Vakili, "Open Problem: Order Optimal Regret Bounds for Kernel-Based Reinforcement Learning",
COLT 2024 (arXiv:2406.15250).  Section 4 asks, under Assumption 1, (a) "Can a no-regret learning algorithm
be designed?" and (b) for the minimum regret growth rate and an order-optimal algorithm.

This file answers (a) affirmatively for compact metric state and action spaces, every continuous kernel
(given by a feature map), transition densities with respect to a finite reference measure, continuous known
rewards, and adversarially chosen initial states (`no_regret_uniform`, `no_regret`).  Question (b) is not
addressed.

Proof idea: by Assumption 1 all optimal state-action values share one modulus of continuity, so finitely many
policies (constant on cells of the state space, actions from a finite net) contain a near-optimal one for
every model (`exists_net`).  Exponential weights over these policies, fed with one coin per episode whose bias
is the normalised return, competes with the best of them (`exp3_regret`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open MeasureTheory
open scoped InnerProductSpace

namespace KernelRL

/-- What the learner knows: the horizon `H`, rewards `r`, a finite reference measure `μ` on the state
space, the feature map `Φ` of the kernel `k(z, z') = ⟪Φ z, Φ z'⟫` and the norm bound `u`.
Stages are indexed by the number `m` of steps that remain after the current one, so `m = 0` is the last
step and `m = H - 1` the first. -/
structure Setting (S A ℋ : Type*) [TopologicalSpace S] [MeasurableSpace S] [TopologicalSpace A]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] where
  H : ℕ
  hH : 1 ≤ H
  r : ℕ → S × A → ℝ
  r_cont : ∀ m, Continuous (r m)
  r_mem : ∀ m z, 0 ≤ r m z ∧ r m z ≤ 1
  μ : Measure S
  μ_fin : IsFiniteMeasure μ
  Φ : S × A → ℋ
  k_cont : Continuous fun q : (S × A) × (S × A) => ⟪Φ q.1, Φ q.2⟫_ℝ
  u : ℝ

variable {S A ℋ : Type*} [MetricSpace S] [CompactSpace S] [Nonempty S] [MeasurableSpace S]
  [BorelSpace S] [MetricSpace A] [CompactSpace A] [Nonempty A]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]

/-- An unknown episodic MDP satisfying Assumption 1 of the source: the transition densities
`p m s' z` (next state `s'`, state-action pair `z`) satisfy `p m s' · ∈ H_k` with norm at most `u`. -/
structure Model (E : Setting S A ℋ) where
  p : ℕ → S → S × A → ℝ
  meas : ∀ m z, Measurable fun s' => p m s' z
  nonneg : ∀ m s' z, 0 ≤ p m s' z
  total : ∀ m z, ∫ s', p m s' z ∂E.μ = 1
  rkhs : ∀ m, ∃ θ : S → ℋ, ∀ s', ‖θ s'‖ ≤ E.u ∧ ∀ z, p m s' z = ⟪θ s', E.Φ z⟫_ℝ

namespace Setting
variable (E : Setting S A ℋ)

/-- A continuous kernel has a continuous feature map. -/
theorem Φ_cont : Continuous E.Φ := by
  rw [continuous_iff_continuousAt]
  intro z0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Filter.Tendsto (fun z => ‖E.Φ z - E.Φ z0‖ ^ 2) (nhds z0) (nhds 0) := by
    have e : (fun z => ‖E.Φ z - E.Φ z0‖ ^ 2) =
        fun z => ⟪E.Φ z, E.Φ z⟫_ℝ - 2 * ⟪E.Φ z, E.Φ z0⟫_ℝ + ⟪E.Φ z0, E.Φ z0⟫_ℝ := by
      funext z
      rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hc : Continuous fun z =>
        ⟪E.Φ z, E.Φ z⟫_ℝ - 2 * ⟪E.Φ z, E.Φ z0⟫_ℝ + ⟪E.Φ z0, E.Φ z0⟫_ℝ := by
      have h1 : Continuous fun z => ⟪E.Φ z, E.Φ z⟫_ℝ :=
        E.k_cont.comp (continuous_id.prodMk continuous_id)
      have h2 : Continuous fun z => ⟪E.Φ z, E.Φ z0⟫_ℝ :=
        E.k_cont.comp (continuous_id.prodMk continuous_const)
      exact (h1.sub (h2.const_mul 2)).add continuous_const
    rw [e]
    have := hc.tendsto z0
    convert this using 2
    ring
  have hroot := hsq.sqrt
  rw [Real.sqrt_zero] at hroot
  refine hroot.congr fun z => ?_
  rw [Real.sqrt_sq (norm_nonneg _)]

end Setting

namespace Model
variable {E : Setting S A ℋ} (M : Model E)

theorem p_le (m : ℕ) (s' : S) (z : S × A) : |M.p m s' z| ≤ E.u * ‖E.Φ z‖ := by
  obtain ⟨θ, hθ⟩ := M.rkhs m
  rw [(hθ s').2 z]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hθ s').1 (norm_nonneg _))

theorem p_int (m : ℕ) (z : S × A) : Integrable (fun s' => M.p m s' z) E.μ := by
  have := E.μ_fin
  exact ⟨(M.meas m z).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := E.u * ‖E.Φ z‖)
    (Filter.Eventually.of_forall fun s' => by rw [Real.norm_eq_abs]; exact M.p_le m s' z)⟩

theorem mul_int {V : S → ℝ} (hV : Measurable V) {c : ℝ} (hc : ∀ s, |V s| ≤ c) (m : ℕ) (z : S × A) :
    Integrable (fun s' => V s' * M.p m s' z) E.μ :=
  (M.p_int m z).bdd_mul hV.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hc s)

/-- `[P V](z)`. -/
noncomputable def next (m : ℕ) (V : S → ℝ) (z : S × A) : ℝ := ∫ s', V s' * M.p m s' z ∂E.μ

theorem next_const (m : ℕ) (c : ℝ) (z : S × A) : M.next m (fun _ => c) z = c := by
  unfold next
  rw [integral_const_mul, M.total, mul_one]

theorem next_affine (m : ℕ) {V : S → ℝ} (hV : Measurable V) {c : ℝ} (hc : ∀ s, |V s| ≤ c)
    (α β : ℝ) (z : S × A) : M.next m (fun s => α + β * V s) z = α + β * M.next m V z := by
  unfold next
  have e : (fun s' => (α + β * V s') * M.p m s' z) =
      fun s' => α * M.p m s' z + β * (V s' * M.p m s' z) := by funext s'; ring
  rw [e, integral_add ((M.p_int m z).const_mul α) ((M.mul_int hV hc m z).const_mul β),
    integral_const_mul, integral_const_mul, M.total, mul_one]

theorem next_mono (m : ℕ) {V W : S → ℝ} (hV : Measurable V) (hW : Measurable W) {c : ℝ}
    (hc : ∀ s, |V s| ≤ c) (hc' : ∀ s, |W s| ≤ c) (h : ∀ s, V s ≤ W s) (z : S × A) :
    M.next m V z ≤ M.next m W z :=
  integral_mono (M.mul_int hV hc m z) (M.mul_int hW hc' m z) fun s' =>
    mul_le_mul_of_nonneg_right (h s') (M.nonneg m s' z)

theorem next_lip (m : ℕ) {V : S → ℝ} (hV : Measurable V) {c : ℝ} (hc : ∀ s, |V s| ≤ c)
    (hc0 : 0 ≤ c) (z z' : S × A) :
    |M.next m V z - M.next m V z'| ≤ c * (E.u * ‖E.Φ z - E.Φ z'‖) * E.μ.real Set.univ := by
  have := E.μ_fin
  unfold next
  rw [← integral_sub (M.mul_int hV hc m z) (M.mul_int hV hc m z'), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun s' => ?_)
  obtain ⟨θ, hθ⟩ := M.rkhs m
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, (hθ s').2 z, (hθ s').2 z', ← inner_sub_right]
  refine mul_le_mul (hc s') ?_ (abs_nonneg _) hc0
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hθ s').1 (norm_nonneg _))

theorem next_cont (m : ℕ) {V : S → ℝ} (hV : Measurable V) {c : ℝ} (hc : ∀ s, |V s| ≤ c)
    (hc0 : 0 ≤ c) : Continuous (M.next m V) := by
  rw [continuous_iff_continuousAt]
  intro z0
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Filter.Tendsto (fun z => c * (E.u * ‖E.Φ z - E.Φ z0‖) * E.μ.real Set.univ) (nhds z0)
      (nhds 0) := by
    have : Continuous fun z => c * (E.u * ‖E.Φ z - E.Φ z0‖) * E.μ.real Set.univ :=
      ((((E.Φ_cont.sub continuous_const).norm).const_mul _).const_mul _).mul_const _
    simpa using this.tendsto z0
  refine squeeze_zero (fun z => dist_nonneg) (fun z => ?_) h1
  rw [Real.dist_eq]
  exact M.next_lip m hV hc hc0 z z0

/-- Optimal value with `m` steps to go (Bellman optimality equation). -/
noncomputable def Vopt : ℕ → S → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun s => ⨆ a : A, (E.r m (s, a) + M.next m (Vopt m) (s, a))

/-- Optimal state-action value at the stage with `m` further steps. -/
noncomputable def Qopt (m : ℕ) (z : S × A) : ℝ := E.r m z + M.next m (M.Vopt m) z

theorem Vopt_succ (m : ℕ) (s : S) : M.Vopt (m + 1) s = ⨆ a : A, M.Qopt m (s, a) := rfl

/-- Value of the policy `π` with `m` steps to go. -/
noncomputable def Vpol (π : ℕ → S → A) : ℕ → S → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun s => E.r m (s, π m s) + M.next m (Vpol π m) (s, π m s)

theorem next_mem (m : ℕ) {V : S → ℝ} (hV : Measurable V) {c : ℝ} (h0 : ∀ s, 0 ≤ V s)
    (hc : ∀ s, V s ≤ c) (z : S × A) : 0 ≤ M.next m V z ∧ M.next m V z ≤ c := by
  have hc0 : 0 ≤ c := (h0 (Classical.arbitrary S)).trans (hc _)
  have habs : ∀ s, |V s| ≤ c := fun s => by rw [abs_of_nonneg (h0 s)]; exact hc s
  constructor
  · have := M.next_mono m (V := fun _ => 0) (W := V) measurable_const hV (c := c)
      (fun s => by simpa using hc0) habs h0 z
    rwa [M.next_const] at this
  · have := M.next_mono m (V := V) (W := fun _ => c) hV measurable_const (c := c)
      habs (fun s => by rw [abs_of_nonneg hc0]) hc z
    rwa [M.next_const] at this

theorem Vopt_spec : ∀ m, Continuous (M.Vopt m) ∧ ∀ s, 0 ≤ M.Vopt m s ∧ M.Vopt m s ≤ m := by
  intro m
  induction m with
  | zero => exact ⟨continuous_const, fun s => by simp [Vopt]⟩
  | succ m ih =>
    obtain ⟨hcont, hmem⟩ := ih
    have habs : ∀ s, |M.Vopt m s| ≤ m := fun s => by
      rw [abs_of_nonneg (hmem s).1]; exact (hmem s).2
    have hQ : Continuous (M.Qopt m) :=
      (E.r_cont m).add (M.next_cont m hcont.measurable habs (Nat.cast_nonneg m))
    have hQm : ∀ z, 0 ≤ M.Qopt m z ∧ M.Qopt m z ≤ m + 1 := by
      intro z
      have h1 := E.r_mem m z
      have h2 := M.next_mem m hcont.measurable (fun s => (hmem s).1) (fun s => (hmem s).2) z
      unfold Qopt
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    constructor
    · have h := (isCompact_univ (X := A)).continuous_sSup
        (f := fun (s : S) (a : A) => M.Qopt m (s, a)) (hQ.comp continuous_id)
      refine h.congr fun s => ?_
      rw [Set.image_univ, Vopt_succ]
      rfl
    · intro s
      rw [Vopt_succ]
      push_cast
      exact ⟨Real.iSup_nonneg fun a => (hQm (s, a)).1, ciSup_le fun a => (hQm (s, a)).2⟩

theorem Vopt_abs (m : ℕ) (s : S) : |M.Vopt m s| ≤ m := by
  have := (M.Vopt_spec m).2 s
  rw [abs_of_nonneg this.1]; exact this.2

theorem Vopt_meas (m : ℕ) : Measurable (M.Vopt m) := (M.Vopt_spec m).1.measurable

theorem Qopt_cont (m : ℕ) : Continuous (M.Qopt m) :=
  (E.r_cont m).add (M.next_cont m (M.Vopt_meas m) (M.Vopt_abs m) (Nat.cast_nonneg m))

theorem Qopt_le (m : ℕ) (z : S × A) : M.Qopt m z ≤ m + 1 := by
  have h1 := (E.r_mem m z).2
  have h2 := (M.next_mem m (M.Vopt_meas m) (fun s => ((M.Vopt_spec m).2 s).1)
    (fun s => ((M.Vopt_spec m).2 s).2) z).2
  unfold Qopt
  linarith

theorem Qopt_le_Vopt (m : ℕ) (s : S) (a : A) : M.Qopt m (s, a) ≤ M.Vopt (m + 1) s := by
  rw [Vopt_succ]
  exact le_ciSup (f := fun a => M.Qopt m (s, a))
    ⟨m + 1, by rintro _ ⟨a, rfl⟩; exact M.Qopt_le m (s, a)⟩ a

/-- A policy that is constant on the cells of a finite measurable partition of the state space. -/
def cellPol (f : SimpleFunc S ℕ) (ρ : ℕ → ℕ → A) : ℕ → S → A := fun m s => ρ m (f s)

theorem Vpol_spec (f : SimpleFunc S ℕ) (ρ : ℕ → ℕ → A) :
    ∀ m, Measurable (M.Vpol (cellPol f ρ) m) ∧
      ∀ s, 0 ≤ M.Vpol (cellPol f ρ) m s ∧ M.Vpol (cellPol f ρ) m s ≤ m := by
  intro m
  induction m with
  | zero => exact ⟨measurable_const, fun s => by simp [Vpol]⟩
  | succ m ih =>
    obtain ⟨hmeas, hmem⟩ := ih
    have habs : ∀ s, |M.Vpol (cellPol f ρ) m s| ≤ m := fun s => by
      rw [abs_of_nonneg (hmem s).1]; exact (hmem s).2
    constructor
    · refine f.measurable_bind (fun i s => E.r m (s, ρ m i) +
        M.next m (M.Vpol (cellPol f ρ) m) (s, ρ m i)) fun i => ?_
      have h1 : Continuous fun s : S => (s, ρ m i) := continuous_id.prodMk continuous_const
      exact (((E.r_cont m).add (M.next_cont m hmeas habs (Nat.cast_nonneg m))).comp h1).measurable
    · intro s
      have h1 := E.r_mem m (s, cellPol f ρ m s)
      have h2 := M.next_mem m hmeas (fun s => (hmem s).1) (fun s => (hmem s).2)
        (s, cellPol f ρ m s)
      show 0 ≤ E.r m _ + M.next m _ _ ∧ E.r m _ + M.next m _ _ ≤ _
      push_cast
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- No policy with measurable values beats `Vopt`. -/
theorem Vpol_le_Vopt (π : ℕ → S → A) (hπ : ∀ m, Measurable (M.Vpol π m))
    (hb : ∀ m s, 0 ≤ M.Vpol π m s ∧ M.Vpol π m s ≤ m) :
    ∀ m s, M.Vpol π m s ≤ M.Vopt m s := by
  intro m
  induction m with
  | zero => intro s; exact le_rfl
  | succ m ih =>
    intro s
    refine le_trans ?_ (M.Qopt_le_Vopt m s (π m s))
    show E.r m _ + M.next m _ _ ≤ E.r m _ + M.next m _ _
    have := M.next_mono m (hπ m) (M.Vopt_meas m) (c := m)
      (fun s => by rw [abs_of_nonneg (hb m s).1]; exact (hb m s).2) (M.Vopt_abs m) ih (s, π m s)
    linarith

/-- A cell policy that is greedy up to `e` at every stage loses at most `e` per step. -/
theorem gap (f : SimpleFunc S ℕ) (ρ : ℕ → ℕ → A) {e : ℝ} (n : ℕ)
    (h : ∀ m < n, ∀ s, M.Vopt (m + 1) s - e ≤ M.Qopt m (s, cellPol f ρ m s)) :
    ∀ m ≤ n, ∀ s, M.Vopt m s - m * e ≤ M.Vpol (cellPol f ρ) m s := by
  intro m
  induction m with
  | zero => intro _ s; simp [Vopt, Vpol]
  | succ m ih =>
    intro hm s
    have ih' := ih (by omega)
    obtain ⟨hmeas, hmem⟩ := M.Vpol_spec f ρ m
    have h1 := M.next_mono m (V := fun s => (-(m * e)) + 1 * M.Vopt m s)
      (W := M.Vpol (cellPol f ρ) m) (c := m + |(m : ℝ) * e|)
      (measurable_const.add ((M.Vopt_meas m).const_mul 1)) hmeas
      (fun s => by
        have := M.Vopt_abs m s
        calc |-(↑m * e) + 1 * M.Vopt m s| ≤ |-(↑m * e)| + |1 * M.Vopt m s| := abs_add_le _ _
          _ ≤ _ := by rw [abs_neg, one_mul]; linarith)
      (fun s => by
        rw [abs_of_nonneg (hmem s).1]
        linarith [(hmem s).2, abs_nonneg ((m : ℝ) * e)])
      (fun s => by have := ih' s; linarith) (s, cellPol f ρ m s)
    rw [M.next_affine m (M.Vopt_meas m) (M.Vopt_abs m)] at h1
    have h2 := h m (by omega) s
    show _ ≤ E.r m _ + M.next m _ _
    unfold Qopt at h2
    push_cast
    linarith

/-- Expected value of `φ(G)`, where `G` is the total reward collected when the policy `π` is run for
`m` steps from `s`. -/
noncomputable def roll (π : ℕ → S → A) : ℕ → (ℝ → ℝ) → S → ℝ
  | 0 => fun φ _ => φ 0
  | m + 1 => fun φ s =>
      M.next m (fun s' => roll π m (fun g => φ (E.r m (s, π m s) + g)) s') (s, π m s)

theorem roll_affine (f : SimpleFunc S ℕ) (ρ : ℕ → ℕ → A) (m : ℕ) (α β : ℝ) (s : S) :
    M.roll (cellPol f ρ) m (fun g => α + β * g) s = α + β * M.Vpol (cellPol f ρ) m s := by
  induction m generalizing α β s with
  | zero => simp [roll, Vpol]
  | succ m ih =>
    obtain ⟨hmeas, hmem⟩ := M.Vpol_spec f ρ m
    have habs : ∀ s, |M.Vpol (cellPol f ρ) m s| ≤ m := fun s => by
      rw [abs_of_nonneg (hmem s).1]; exact (hmem s).2
    show M.next m (fun s' => M.roll (cellPol f ρ) m
      (fun g => α + β * (E.r m (s, cellPol f ρ m s) + g)) s') (s, cellPol f ρ m s) = _
    have e : (fun s' => M.roll (cellPol f ρ) m
        (fun g => α + β * (E.r m (s, cellPol f ρ m s) + g)) s') =
        fun s' => (α + β * E.r m (s, cellPol f ρ m s)) + β * M.Vpol (cellPol f ρ) m s' := by
      funext s'
      have : (fun g => α + β * (E.r m (s, cellPol f ρ m s) + g)) =
          fun g => (α + β * E.r m (s, cellPol f ρ m s)) + β * g := by funext g; ring
      rw [this, ih]
    rw [e, M.next_affine m hmeas habs]
    show _ = α + β * (E.r m _ + M.next m _ _)
    ring

end Model

/-! ### Learners and regret -/

/-- A randomized learner: in each episode it draws one of finitely many policies (index `i`) from a
distribution that depends on its internal state, plays it for the whole episode, and observes the total
reward `g ∈ [0, H]`. It then flips a coin that shows `true` with probability `1 - g/H` and updates its
state with `i` and the coin. -/
structure Learner (S A : Type*) where
  ι : Type
  fin : Fintype ι
  pol : ι → ℕ → S → A
  σ : Type
  init : σ
  prob : σ → ι → ℝ
  prob_nonneg : ∀ w i, 0 ≤ prob w i
  prob_sum : ∀ w, ∑ i, prob w i = 1
  upd : σ → ι → Bool → σ

/-- Expected regret over `T` further episodes. The environment picks the initial state of each episode
arbitrarily, as a function of everything the learner did so far (`hist`). -/
noncomputable def regret {E : Setting S A ℋ} (L : Learner S A) (M : Model E)
    (adv : List (L.ι × Bool) → S) : ℕ → L.σ → List (L.ι × Bool) → ℝ
  | 0, _, _ => 0
  | T + 1, w, hist =>
      haveI := L.fin
      ∑ i, L.prob w i * ((M.Vopt E.H (adv hist) - M.Vpol (L.pol i) E.H (adv hist)) +
        M.roll (L.pol i) E.H (fun g =>
          (1 - g / E.H) * regret L M adv T (L.upd w i true) ((i, true) :: hist) +
          (g / E.H) * regret L M adv T (L.upd w i false) ((i, false) :: hist)) (adv hist))

/-! ### Exponential weights -/

section Exp3
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- positive weight vectors -/
abbrev Wt (ι : Type) := {w : ι → ℝ // ∀ i, 0 < w i}

noncomputable def pr (w : Wt ι) (i : ι) : ℝ := w.1 i / ∑ j, w.1 j

theorem sum_pos (w : Wt ι) : 0 < ∑ j, w.1 j :=
  Finset.sum_pos (fun j _ => w.2 j) Finset.univ_nonempty

theorem pr_pos (w : Wt ι) (i : ι) : 0 < pr w i := div_pos (w.2 i) (sum_pos w)

theorem pr_sum (w : Wt ι) : ∑ i, pr w i = 1 := by
  unfold pr
  rw [← Finset.sum_div, div_self (sum_pos w).ne']

noncomputable def up (η : ℝ) (w : Wt ι) (i : ι) : Bool → Wt ι
  | false => w
  | true => ⟨Function.update w.1 i (w.1 i * Real.exp (-(η / pr w i))), fun j => by
      by_cases h : j = i
      · subst h; rw [Function.update_self]; exact mul_pos (w.2 j) (Real.exp_pos _)
      · rw [Function.update_of_ne h]; exact w.2 j⟩

/-- potential: `log (∑ w / w_j) / η` -/
noncomputable def pot (η : ℝ) (j : ι) (w : Wt ι) : ℝ :=
  (Real.log (∑ i, w.1 i) - Real.log (w.1 j)) / η

theorem one_sub_exp {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
  -- `exp(-x) ≤ 1 - x + x²/2` for `x ≥ 0`
  have h := Real.quadratic_le_exp_of_nonneg hx
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have h1 : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos h
  have h2 : 1 / (1 + x + x ^ 2 / 2) ≤ 1 - x + x ^ 2 / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [pow_nonneg hx 4, sq_nonneg (x ^ 2)]
  linarith

theorem pot_step {η : ℝ} (hη : 0 < η) (j : ι) (w : Wt ι) (i : ι) :
    pot η j (up η w i true) ≤ pot η j w - 1 + η / (2 * pr w i) +
      (if i = j then 1 / pr w j else 0) := by
  have hp := pr_pos w i
  have hW := sum_pos w
  set x := η / pr w i with hx
  have hx0 : 0 < x := div_pos hη hp
  have hsum : ∑ k, (up η w i true).1 k = (∑ k, w.1 k) * (1 - pr w i * (1 - Real.exp (-x))) := by
    show ∑ k, Function.update w.1 i (w.1 i * Real.exp (-(η / pr w i))) k = _
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hwi : w.1 i = pr w i * ∑ k, w.1 k := by unfold pr; field_simp
    have hS : ∑ k ∈ Finset.univ.erase i, w.1 k = (∑ k, w.1 k) - w.1 i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]; ring
    rw [Finset.sdiff_singleton_eq_erase, hS, sub_add_cancel]
    rw [← hx]
    linear_combination (Real.exp (-x) - 1) * hwi
  have hfac : 0 < 1 - pr w i * (1 - Real.exp (-x)) := by
    have h1 : 0 < ∑ k, (up η w i true).1 k := sum_pos _
    rw [hsum] at h1
    exact (mul_pos_iff_of_pos_left hW).1 h1
  have hlog : Real.log (∑ k, (up η w i true).1 k) ≤
      Real.log (∑ k, w.1 k) - η + η ^ 2 / (2 * pr w i) := by
    rw [hsum, Real.log_mul hW.ne' hfac.ne']
    have h1 := Real.log_le_sub_one_of_pos hfac
    have h2 := mul_le_mul_of_nonneg_left (one_sub_exp hx0.le) hp.le
    have h3 : pr w i * (x - x ^ 2 / 2) = η - η ^ 2 / (2 * pr w i) := by
      rw [hx]; field_simp
    linarith
  have hj : Real.log ((up η w i true).1 j) =
      Real.log (w.1 j) - (if i = j then η / pr w j else 0) := by
    show Real.log (Function.update w.1 i (w.1 i * Real.exp (-(η / pr w i))) j) = _
    by_cases h : i = j
    · subst h
      rw [Function.update_self, if_pos rfl, Real.log_mul (w.2 i).ne' (Real.exp_pos _).ne',
        Real.log_exp]
      ring
    · rw [Function.update_of_ne (Ne.symm h), if_neg h, sub_zero]
  unfold pot
  rw [hj]
  have e : (Real.log (∑ i, w.1 i) - Real.log (w.1 j)) / η - 1 + η / (2 * pr w i) +
      (if i = j then 1 / pr w j else 0) =
      (Real.log (∑ i, w.1 i) - η + η ^ 2 / (2 * pr w i) -
        (Real.log (w.1 j) - (if i = j then η / pr w j else 0))) / η := by
    split_ifs
    · field_simp; ring
    · field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hη.le

/-- One round of exponential weights: for losses `ℓ_i ∈ [0,1]`, revealed through one coin. -/
theorem exp3_step {η : ℝ} (hη : 0 < η) (j : ι) (w : Wt ι) (l : ι → ℝ) (h0 : ∀ i, 0 ≤ l i)
    (h1 : ∀ i, l i ≤ 1) :
    ∑ i, pr w i * ((l i - l j) + (l i * pot η j (up η w i true) + (1 - l i) * pot η j w)) ≤
      pot η j w + η * Fintype.card ι / 2 := by
  have hpt : ∀ i, pr w i * ((l i - l j) +
      (l i * pot η j (up η w i true) + (1 - l i) * pot η j w)) ≤
      pr w i * (pot η j w - l j) + η / 2 * l i + (if i = j then l j else 0) := by
    intro i
    have hp := pr_pos w i
    have h := mul_le_mul_of_nonneg_left (pot_step hη j w i) (mul_nonneg hp.le (h0 i))
    have e1 : pr w i * l i * (pot η j w - 1 + η / (2 * pr w i) +
        (if i = j then 1 / pr w j else 0)) =
        pr w i * l i * (pot η j w - 1) + η / 2 * l i + (if i = j then l j else 0) := by
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]; field_simp
      · rw [if_neg hij, if_neg hij]; field_simp; ring
    rw [e1] at h
    nlinarith
  refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, pr_sum, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
  have hs : ∑ i, l i ≤ Fintype.card ι := by
    calc ∑ i, l i ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => h1 i
      _ = Fintype.card ι := by simp
  nlinarith

/-- The exponential-weights learner over finitely many policies. -/
noncomputable def exp3 {S A : Type*} (pol : ι → ℕ → S → A) (η : ℝ) : Learner S A where
  ι := ι
  fin := inferInstance
  pol := pol
  σ := Wt ι
  init := ⟨fun _ => 1, fun _ => one_pos⟩
  prob := pr
  prob_nonneg w i := (pr_pos w i).le
  prob_sum := pr_sum
  upd := up η

end Exp3

section Bound
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Regret of exponential weights against a comparator policy `j` whose loss is at most `e` from every
initial state. -/
theorem exp3_regret {E : Setting S A ℋ} (M : Model E) (f : SimpleFunc S ℕ) (ρ : ι → ℕ → ℕ → A)
    {η : ℝ} (hη : 0 < η) (j : ι) {e : ℝ}
    (hj : ∀ s, M.Vopt E.H s - e ≤ M.Vpol (Model.cellPol f (ρ j)) E.H s)
    (adv : List (ι × Bool) → S) (T : ℕ) (w : Wt ι) (hist : List (ι × Bool)) :
    regret (exp3 (fun i => Model.cellPol f (ρ i)) η) M adv T w hist ≤
      E.H * (pot η j w + η * Fintype.card ι / 2 * T) + T * e := by
  have hH : (0 : ℝ) < E.H := by exact_mod_cast E.hH
  induction T generalizing w hist with
  | zero =>
    show (0 : ℝ) ≤ _
    have : 0 ≤ pot η j w := by
      refine div_nonneg (sub_nonneg.2 (Real.log_le_log (w.2 j) ?_)) hη.le
      exact Finset.single_le_sum (f := w.1) (fun i _ => (w.2 i).le) (Finset.mem_univ j)
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_mul]
    positivity
  | succ T ih =>
    set s := adv hist with hs
    set V : ι → ℝ := fun i => M.Vpol (Model.cellPol f (ρ i)) E.H s with hV
    set l : ι → ℝ := fun i => 1 - V i / E.H with hl
    have hVm : ∀ i, 0 ≤ V i ∧ V i ≤ E.H := fun i => (M.Vpol_spec f (ρ i) E.H).2 s
    have hl0 : ∀ i, 0 ≤ l i := fun i => by
      have := (div_le_one hH).2 (hVm i).2
      rw [hl]; linarith
    have hl1 : ∀ i, l i ≤ 1 := fun i => by
      have := div_nonneg (hVm i).1 hH.le
      rw [hl]; linarith
    set R : ℝ := η * Fintype.card ι / 2 * T with hR
    have hstep : ∀ i : ι, pr w i * ((M.Vopt E.H s - V i) +
        M.roll (Model.cellPol f (ρ i)) E.H (fun g =>
          (1 - g / E.H) * regret (exp3 (fun i => Model.cellPol f (ρ i)) η) M adv T (up η w i true)
            ((i, true) :: hist) +
          (g / E.H) * regret (exp3 (fun i => Model.cellPol f (ρ i)) η) M adv T (up η w i false)
            ((i, false) :: hist)) s) ≤
        E.H * (pr w i * ((l i - l j) +
          (l i * pot η j (up η w i true) + (1 - l i) * pot η j w))) +
        pr w i * (E.H * R + T * e + e) := by
      intro i
      set a := regret (exp3 (fun i => Model.cellPol f (ρ i)) η) M adv T (up η w i true)
            ((i, true) :: hist) with ha
      set b := regret (exp3 (fun i => Model.cellPol f (ρ i)) η) M adv T (up η w i false)
            ((i, false) :: hist) with hb
      have e1 : (fun g : ℝ => (1 - g / E.H) * a + (g / E.H) * b) =
          fun g => a + ((b - a) / E.H) * g := by
        funext g; field_simp; ring
      have e2 : M.roll (Model.cellPol f (ρ i)) E.H
          (fun g => (1 - g / E.H) * a + (g / E.H) * b) s = l i * a + (1 - l i) * b := by
        rw [e1, M.roll_affine, hl]
        show a + (b - a) / E.H * V i = _
        field_simp
        ring
      rw [e2, ← mul_assoc, mul_comm (E.H : ℝ) (pr w i), mul_assoc, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (pr_pos w i).le
      have ha' : a ≤ E.H * (pot η j (up η w i true) + R) + T * e := ih (up η w i true) _
      have hb' : b ≤ E.H * (pot η j w + R) + T * e := ih (up η w i false) _
      have h1 := mul_le_mul_of_nonneg_left ha' (hl0 i)
      have h2 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.2 (hl1 i))
      have h3 : M.Vopt E.H s - V i ≤ E.H * (l i - l j) + e := by
        have h4 := hj s
        have h5 : (E.H : ℝ) * (l i - l j) = V j - V i := by
          rw [hl]; field_simp; ring
        rw [h5]
        have : M.Vpol (Model.cellPol f (ρ j)) E.H s = V j := rfl
        linarith
      nlinarith
    have hsum : regret (exp3 (fun i => Model.cellPol f (ρ i)) η) M adv (T + 1) w hist ≤
        ∑ i : ι, (E.H * (pr w i * ((l i - l j) +
          (l i * pot η j (up η w i true) + (1 - l i) * pot η j w))) +
        pr w i * (E.H * R + T * e + e)) := Finset.sum_le_sum fun i _ => hstep i
    refine hsum.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pr_sum, one_mul]
    have h := mul_le_mul_of_nonneg_left (exp3_step hη j w l hl0 hl1) hH.le
    push_cast
    rw [hR] at *
    nlinarith

/-- Finite nets in compact metric spaces, indexed by natural numbers. -/
theorem finite_net (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℕ) (y : ℕ → X), ∀ x, ∃ i ≤ c, dist (y i) x < δ := by
  classical
  obtain ⟨t, -, htf, ht⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hδ
  refine ⟨htf.toFinset.toList.length,
    fun i => (htf.toFinset.toList[i]?).getD (Classical.arbitrary X), fun x => ?_⟩
  have := ht (Set.mem_univ x)
  simp only [Set.mem_iUnion] at this
  obtain ⟨y, hy, hxy⟩ := this
  have hmem : y ∈ htf.toFinset.toList := by
    rw [Finset.mem_toList]; exact htf.mem_toFinset.2 hy
  obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨i, hi.le, ?_⟩
  beta_reduce
  rw [List.getElem?_eq_getElem hi, Option.getD_some, hiy, dist_comm]
  exact hxy

/-- A finite family of cell policies that contains, for every model, a near-optimal one. -/
theorem exists_net (E : Setting S A ℋ) {e : ℝ} (he : 0 < e) :
    ∃ (c a : ℕ) (f : SimpleFunc S ℕ) (α : Fin (a + 1) → A), ∀ M : Model E,
      ∃ ρ : Fin E.H → Fin (c + 1) → Fin (a + 1), ∀ s,
        M.Vopt E.H s - E.H * e ≤
          M.Vpol (Model.cellPol f fun m i =>
            if h : m < E.H ∧ i < c + 1 then α (ρ ⟨m, h.1⟩ ⟨i, h.2⟩) else α 0) E.H s := by
  classical
  -- a common modulus of continuity
  obtain ⟨δ, hδ, hmod⟩ : ∃ δ > 0, ∀ z z' : S × A, dist z z' < δ → ∀ M : Model E, ∀ m < E.H,
      |M.Qopt m z - M.Qopt m z'| ≤ e / 3 := by
    have hμ : 0 ≤ E.μ.real Set.univ := measureReal_nonneg
    set B : ℝ := E.H * |E.u| * E.μ.real Set.univ + 1 with hB
    have hB0 : 0 < B := by positivity
    have hΦ := CompactSpace.uniformContinuous_of_continuous E.Φ_cont
    rw [Metric.uniformContinuous_iff] at hΦ
    obtain ⟨δ0, hδ0, h0⟩ := hΦ (e / (6 * B)) (by positivity)
    have hr : ∀ m, ∃ δ > 0, ∀ z z' : S × A, dist z z' < δ → |E.r m z - E.r m z'| < e / 6 := by
      intro m
      have := CompactSpace.uniformContinuous_of_continuous (E.r_cont m)
      rw [Metric.uniformContinuous_iff] at this
      obtain ⟨δ, hδ, h⟩ := this (e / 6) (by positivity)
      exact ⟨δ, hδ, fun z z' hz => by have := h hz; rwa [Real.dist_eq] at this⟩
    choose δr hδr hr using hr
    obtain ⟨δ1, hδ1, h1⟩ : ∃ δ1 > 0, ∀ m < E.H, δ1 ≤ δr m := by
      have hne : (Finset.range E.H).Nonempty := ⟨0, Finset.mem_range.2 (by have := E.hH; omega)⟩
      refine ⟨(Finset.range E.H).inf' hne δr, ?_, fun m hm =>
        Finset.inf'_le _ (Finset.mem_range.2 hm)⟩
      rw [gt_iff_lt, Finset.lt_inf'_iff]
      exact fun m _ => hδr m
    refine ⟨min δ0 δ1, lt_min hδ0 hδ1, fun z z' hz M m hm => ?_⟩
    have a1 := hr m z z' (lt_of_lt_of_le hz ((min_le_right _ _).trans (h1 m hm)))
    have a2 : ‖E.Φ z - E.Φ z'‖ < e / (6 * B) := by
      have := h0 (lt_of_lt_of_le hz (min_le_left _ _))
      rwa [dist_eq_norm] at this
    have a3 := M.next_lip m (M.Vopt_meas m) (M.Vopt_abs m) (Nat.cast_nonneg m) z z'
    have a4 : (m : ℝ) * (E.u * ‖E.Φ z - E.Φ z'‖) * E.μ.real Set.univ ≤ e / 6 := by
      have hmH : (m : ℝ) ≤ E.H := by exact_mod_cast hm.le
      have b1 : E.u * ‖E.Φ z - E.Φ z'‖ ≤ |E.u| * (e / (6 * B)) :=
        mul_le_mul (le_abs_self _) a2.le (norm_nonneg _) (abs_nonneg _)
      have b2 : (m : ℝ) * (E.u * ‖E.Φ z - E.Φ z'‖) ≤ E.H * (|E.u| * (e / (6 * B))) :=
        (mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg m)).trans
          (mul_le_mul_of_nonneg_right hmH (by positivity))
      have b3 := mul_le_mul_of_nonneg_right b2 hμ
      refine b3.trans ?_
      have b4 : (E.H : ℝ) * (|E.u| * (e / (6 * B))) * E.μ.real Set.univ =
          (B - 1) / B * (e / 6) := by
        rw [hB]; field_simp; ring
      rw [b4]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one hB0]; linarith
    unfold Model.Qopt
    have : E.r m z + M.next m (M.Vopt m) z - (E.r m z' + M.next m (M.Vopt m) z') =
        (E.r m z - E.r m z') + (M.next m (M.Vopt m) z - M.next m (M.Vopt m) z') := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    linarith
  -- finite nets
  obtain ⟨c, y, hy⟩ := finite_net S hδ
  obtain ⟨a, b, hb⟩ := finite_net A hδ
  refine ⟨c, a, SimpleFunc.nearestPtInd y c, fun i => b i, fun M => ?_⟩
  -- greedy table
  have hex : ∀ (m : Fin E.H) (i : Fin (c + 1)), ∃ k : Fin (a + 1), ∀ k' : Fin (a + 1),
      M.Qopt m (y i, b k') ≤ M.Qopt m (y i, b k) := by
    intro m i
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
      (fun k : Fin (a + 1) => M.Qopt m (y i, b k)) Finset.univ_nonempty
    exact ⟨k, fun k' => hk k' (Finset.mem_univ _)⟩
  choose ρ hρ using hex
  refine ⟨ρ, fun s => ?_⟩
  refine M.gap _ _ E.H (fun m hm s => ?_) E.H le_rfl s
  set i := SimpleFunc.nearestPtInd y c s with hi
  have hic : i < c + 1 := Nat.lt_succ_of_le (SimpleFunc.nearestPtInd_le y c s)
  have hclose : dist (y i) s < δ := by
    obtain ⟨k, hk, hks⟩ := hy s
    have h1 : edist (y i) s ≤ edist (y k) s := SimpleFunc.edist_nearestPt_le y s hk
    rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
    exact lt_of_le_of_lt h1 hks
  have hact : Model.cellPol (SimpleFunc.nearestPtInd y c) (fun m i =>
      if h : m < E.H ∧ i < c + 1 then b (ρ ⟨m, h.1⟩ ⟨i, h.2⟩) else b (0 : Fin (a + 1))) m s =
      b (ρ ⟨m, hm⟩ ⟨i, hic⟩) := by
    unfold Model.cellPol
    beta_reduce
    rw [dif_pos ⟨hm, hic⟩]
  rw [hact]
  rw [Model.Vopt_succ, sub_le_iff_le_add]
  refine ciSup_le fun a' => ?_
  obtain ⟨k, hk, hka⟩ := hb a'
  have hkc : k < a + 1 := Nat.lt_succ_of_le hk
  -- move the action to the net, the state to the cell centre, use greediness, and move back
  have d1 : dist (s, a') (s, b k) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]; exact hka
  have d2 : ∀ x : A, dist (s, x) (y i, x) < δ := by
    intro x
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]; exact hclose
  have q1 := abs_le.1 (hmod _ _ d1 M m hm)
  have q2 := abs_le.1 (hmod _ _ (d2 (b k)) M m hm)
  have q3 := hρ ⟨m, hm⟩ ⟨i, hic⟩ ⟨k, hkc⟩
  have q4 := abs_le.1 (hmod _ _ (d2 (b (ρ ⟨m, hm⟩ ⟨i, hic⟩))) M m hm)
  simp only at q3
  linarith [q1.1, q1.2, q2.1, q2.2, q4.1, q4.2]

/-- **Question (a), uniform form.** For every compact state and action space, every continuous kernel,
every finite reference measure, horizon, continuous known rewards and norm bound `u`, and every `ε > 0`,
one learner (independent of the number of episodes) has expected regret at most `C + ε T` over `T`
episodes, for all `T`, all models satisfying Assumption 1 and all choices of initial states. -/
theorem no_regret_uniform (E : Setting S A ℋ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : Learner S A) (C : ℝ), 0 ≤ C ∧
      ∀ (T : ℕ) (M : Model E) (adv : List (L.ι × Bool) → S),
        regret L M adv T L.init [] ≤ C + ε * T := by
  classical
  have hH : (0 : ℝ) < E.H := by exact_mod_cast E.hH
  obtain ⟨c, a, f, α, hnet⟩ := exists_net E (e := ε / (2 * E.H)) (by positivity)
  let ι : Type := Fin E.H → Fin (c + 1) → Fin (a + 1)
  let ρ : ι → ℕ → ℕ → A := fun t m i =>
    if h : m < E.H ∧ i < c + 1 then α (t ⟨m, h.1⟩ ⟨i, h.2⟩) else α 0
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn1 : 1 ≤ n := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    rw [hn]; exact_mod_cast this
  -- constant step size
  set η : ℝ := ε / (E.H * n) with hη
  have hη0 : 0 < η := by positivity
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  refine ⟨exp3 (fun t => Model.cellPol f (ρ t)) η, E.H * (Real.log n / η), by positivity,
    fun T M adv => ?_⟩
  obtain ⟨j, hj⟩ := hnet M
  have hj' : ∀ s, M.Vopt E.H s - ε / 2 ≤ M.Vpol (Model.cellPol f (ρ j)) E.H s := by
    intro s
    have := hj s
    have e : (E.H : ℝ) * (ε / (2 * E.H)) = ε / 2 := by field_simp
    rwa [e] at this
  have h := exp3_regret M f ρ hη0 j hj' adv T ⟨fun _ => 1, fun _ => one_pos⟩ []
  refine h.trans ?_
  have hpot : pot η j (⟨fun _ => 1, fun _ => one_pos⟩ : Wt ι) = Real.log n / η := by
    have h1 : (∑ _i : ι, (1 : ℝ)) = n := by
      rw [hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    show (Real.log (∑ _i : ι, (1 : ℝ)) - Real.log 1) / η = _
    rw [h1, Real.log_one, sub_zero]
  rw [hpot]
  have h1 : (E.H : ℝ) * (η * Fintype.card ι / 2 * T) = ε / 2 * T := by
    rw [← hn, hη]; field_simp
  linarith

/-- **Question (a): no-regret learning is possible.** For every `ε > 0` there is a learner whose expected
regret over `T` episodes is at most `ε T` for all large `T`, simultaneously for all models satisfying
Assumption 1 and all choices of initial states. -/
theorem no_regret (E : Setting S A ℋ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Learner S A, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ (M : Model E) (adv : List (L.ι × Bool) → S),
      regret L M adv T L.init [] ≤ ε * T := by
  obtain ⟨L, C, hC, h⟩ := no_regret_uniform E (ε := ε / 2) (by positivity)
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨L, T₀, fun T hT M adv => (h T M adv).trans ?_⟩
  have hTr : (T₀ : ℝ) ≤ T := by exact_mod_cast hT
  rw [div_lt_iff₀ (by positivity)] at hT₀
  have := mul_le_mul_of_nonneg_right hTr (by positivity : 0 ≤ ε / 2)
  linarith

/-- The benchmark `Vopt` is the supremum of the values of policies. -/
theorem isLUB_values (E : Setting S A ℋ) (M : Model E) (s : S) :
    IsLUB {v | ∃ π : ℕ → S → A, (∀ m, Measurable (M.Vpol π m)) ∧
      (∀ m s, 0 ≤ M.Vpol π m s ∧ M.Vpol π m s ≤ m) ∧ v = M.Vpol π E.H s} (M.Vopt E.H s) := by
  constructor
  · rintro v ⟨π, h1, h2, rfl⟩
    exact M.Vpol_le_Vopt π h1 h2 E.H s
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hH : (0 : ℝ) < E.H := by exact_mod_cast E.hH
    obtain ⟨c, a, f, α, hnet⟩ := exists_net E (e := ε / E.H) (by positivity)
    obtain ⟨ρ, hρ⟩ := hnet M
    have h1 := hρ s
    set ρ' : ℕ → ℕ → A := fun m i =>
      if h : m < E.H ∧ i < c + 1 then α (ρ ⟨m, h.1⟩ ⟨i, h.2⟩) else α 0 with hρ'
    have h2 := hb ⟨Model.cellPol f ρ', fun m => (M.Vpol_spec f ρ' m).1,
      fun m => (M.Vpol_spec f ρ' m).2, rfl⟩
    have e : (E.H : ℝ) * (ε / E.H) = ε := by field_simp
    rw [e] at h1
    linarith

end Bound

end KernelRL
