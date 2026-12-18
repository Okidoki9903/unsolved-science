import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-
ARXC-30150: specification audit of Assumption 1.

Source: S. Vakili, "Open Problem: Order Optimal Regret Bounds for Kernel-Based Reinforcement Learning",
COLT 2024 (arXiv:2406.15250).  Assumption 1 bounds the RKHS norm of `P_h(s' | ·)` separately for every next
state `s'`.  It does not bound the RKHS norm of `[P_h V]`, the function that has to be learned.

Read literally, with no normalisation of the state space, Assumption 1 is compatible with linear regret
for every algorithm: on the action space `[0,1]` with the continuous kernel `k(a, b) = 1 + min a b`
(a Sobolev kernel), horizon 2, one initial state and known rewards, for every `u > 0` and every `T ≥ 1`
there are finite state spaces and transition laws satisfying Assumption 1 with constant `u` such that every
algorithm has expected regret at least `T/2` on one of them.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open scoped InnerProductSpace
open MeasureTheory

namespace KernelRLAudit

/-- The kernel `1 + min a b` on `[0,1]`. -/
def k (a b : ℝ) : ℝ := 1 + min a b

theorem k_cont : Continuous fun q : ℝ × ℝ => k q.1 q.2 := by
  unfold k
  exact continuous_const.add (continuous_fst.min continuous_snd)

/-- The kernel has a feature map (so it is positive definite): indicators of `[-1, a]` in `L²(ℝ)`. -/
theorem exists_feature : ∃ Φ : ℝ → Lp ℝ 2 (volume : Measure ℝ),
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ⟪Φ a, Φ b⟫_ℝ = k a b := by
  have hfin : ∀ a : ℝ, volume (Set.Icc (-1) a) ≠ ⊤ := fun a => by simp [Real.volume_Icc]
  refine ⟨fun a => indicatorConstLp 2 measurableSet_Icc (hfin a) (1 : ℝ), fun a ha b hb => ?_⟩
  rw [L2.inner_indicatorConstLp_one]
  have hcongr : ∫ x in Set.Icc (-1) a,
      (indicatorConstLp 2 measurableSet_Icc (hfin b) (1 : ℝ) : ℝ → ℝ) x =
      ∫ x in Set.Icc (-1) a, (Set.Icc (-1) b).indicator (fun _ => (1 : ℝ)) x :=
    integral_congr_ae (ae_restrict_of_ae indicatorConstLp_coeFn)
  rw [hcongr, setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Set.Icc_inter_Icc, max_self]
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal]
  · unfold k; ring
  · have := le_min ha.1 hb.1
    linarith

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]

/-- Tent of height one and half-width `h` centred at `x`. -/
noncomputable def tent (h x a : ℝ) : ℝ := max 0 (1 - |a - x| / h)

theorem tent_nonneg (h x a : ℝ) : 0 ≤ tent h x a := le_max_left _ _

theorem tent_le {h : ℝ} (hh : 0 < h) (x a : ℝ) : tent h x a ≤ 1 := by
  unfold tent
  have : 0 ≤ |a - x| / h := by positivity
  exact max_le zero_le_one (by linarith)

theorem tent_self (h x : ℝ) : tent h x x = 1 := by unfold tent; simp

/-- Tents belong to the RKHS: they are combinations of three kernel sections. -/
theorem tent_eq {h : ℝ} (hh : 0 < h) (x a : ℝ) :
    tent h x a = (2 * k x a - k (x - h) a - k (x + h) a) / h := by
  have key : ∀ t : ℝ, max 0 (1 - |t| / h) = (2 * min 0 t - min (-h) t - min h t) / h := by
    intro t
    rw [eq_div_iff hh.ne', max_mul_of_nonneg _ _ hh.le, zero_mul, sub_mul, one_mul,
      div_mul_cancel₀ _ hh.ne']
    rcases le_total t 0 with h0 | h0
    · rw [abs_of_nonpos h0, min_eq_right h0, min_eq_right (by linarith : t ≤ h)]
      rcases le_total t (-h) with h1 | h1
      · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
      · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonneg h0, min_eq_left h0, min_eq_left (by linarith : -h ≤ t)]
      rcases le_total t h with h1 | h1
      · rw [min_eq_right h1, max_eq_right (by linarith)]; ring
      · rw [min_eq_left h1, max_eq_left (by linarith)]; ring
  unfold tent
  rw [key (a - x)]
  unfold k
  have e1 : min x a = x + min 0 (a - x) := by rw [← min_add_add_left]; simp
  have e2 : min (x - h) a = x + min (-h) (a - x) := by
    rw [← min_add_add_left]; congr 1; ring
  have e3 : min (x + h) a = x + min h (a - x) := by
    rw [← min_add_add_left]; congr 1; ring
  rw [e1, e2, e3]
  congr 1
  ring

/-- `f` lies in the RKHS of `k` on `[0,1]`, with norm at most `u`. -/
def InBall (Φ : ℝ → ℋ) (u : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ θ : ℋ, ‖θ‖ ≤ u ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1, f a = ⟪θ, Φ a⟫_ℝ

/-- Centres `(2j+1) h`, `h = 1/(2M)`: disjoint tents inside `[0,1]`. -/
noncomputable def ctr (M : ℕ) (j : Fin M) : ℝ := (2 * (j : ℝ) + 1) / (2 * M)

theorem ctr_mem {M : ℕ} (j : Fin M) :
    0 ≤ ctr M j - 1 / (2 * M) ∧ ctr M j + 1 / (2 * M) ≤ 1 := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) j.2
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hj : (j : ℝ) + 1 ≤ M := by exact_mod_cast j.2
  unfold ctr
  constructor
  · rw [← sub_div]; apply div_nonneg <;> [(have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; linarith); positivity]
  · rw [← add_div, div_le_one (by positivity)]; linarith

/-- The needle `f_j`. -/
noncomputable def needle (M : ℕ) (j : Fin M) (a : ℝ) : ℝ := tent (1 / (2 * M)) (ctr M j) a

/-- At most one needle is nonzero at any action. -/
theorem needle_unique {M : ℕ} {i j : Fin M} {a : ℝ} (hi : needle M i a ≠ 0)
    (hj : needle M j a ≠ 0) : i = j := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) j.2
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hh : (0 : ℝ) < 1 / (2 * M) := by positivity
  have key : ∀ l : Fin M, needle M l a ≠ 0 → |a - ctr M l| < 1 / (2 * M) := by
    intro l hl
    by_contra hcon
    push Not at hcon
    apply hl
    unfold needle tent
    refine max_eq_left ?_
    have : 1 ≤ |a - ctr M l| / (1 / (2 * M)) := by rwa [one_le_div hh]
    linarith
  have h1 := abs_lt.1 (key i hi)
  have h2 := abs_lt.1 (key j hj)
  have hd : |(i : ℝ) - j| < 1 := by
    have e : ∀ l : Fin M, ctr M l = (l : ℝ) * (1 / M) + 1 / (2 * M) := fun l => by
      unfold ctr; field_simp
    rw [e] at h1 h2
    have e2 : (1 : ℝ) / M = 2 * (1 / (2 * M)) := by field_simp
    set t : ℝ := 1 / (2 * M) with ht
    rw [e2] at h1 h2
    rw [abs_lt]
    constructor
    · by_contra hc
      push Not at hc
      have : ((i : ℝ) - j) * (2 * t) ≤ -1 * (2 * t) :=
        mul_le_mul_of_nonneg_right hc (by linarith)
      linarith [h1.1, h1.2, h2.1, h2.2]
    · by_contra hc
      push Not at hc
      have : 1 * (2 * t) ≤ ((i : ℝ) - j) * (2 * t) :=
        mul_le_mul_of_nonneg_right hc (by linarith)
      linarith [h1.1, h1.2, h2.1, h2.2]
  have : |((i : ℤ) - j)| < 1 := by
    have h3 : ((|((i : ℤ) - j)| : ℤ) : ℝ) < 1 := by push_cast; exact hd
    exact_mod_cast h3
  rw [Int.abs_lt_one_iff, sub_eq_zero] at this
  exact Fin.ext (by exact_mod_cast this)

/-- Transition law from the initial state: next states are `(i, good)` with probability `f_j(a)/N` and
`(i, bad)` with probability `(1 - f_j(a))/N`, for `i < N`. -/
noncomputable def P (M N : ℕ) (j : Fin M) (s : Fin N × Bool) (a : ℝ) : ℝ :=
  if s.2 then needle M j a / N else (1 - needle M j a) / N

theorem P_nonneg {M N : ℕ} (j : Fin M) (s : Fin N × Bool) (a : ℝ) : 0 ≤ P M N j s a := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) j.2
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := tent_nonneg (1 / (2 * M)) (ctr M j) a
  have h2 := tent_le (by positivity : (0 : ℝ) < 1 / (2 * M)) (ctr M j) a
  unfold P needle
  split_ifs
  · positivity
  · exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem P_sum {M N : ℕ} (hN : 0 < N) (j : Fin M) (a : ℝ) : ∑ s, P M N j s a = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  unfold P
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Assumption 1 holds** with any prescribed constant `u > 0` once `N` is large. -/
theorem assumption_one {Φ : ℝ → ℋ}
    (hΦ : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ⟪Φ a, Φ b⟫_ℝ = k a b) {u : ℝ}
    (hu : 0 < u) (M : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ (j : Fin M) (s : Fin N × Bool),
      InBall Φ u (P M N j s) := by
  classical
  set h : ℝ := 1 / (2 * M) with hh
  set θ : Fin M → ℋ := fun j =>
    (1 / h) • ((2 : ℝ) • Φ (ctr M j) - Φ (ctr M j - h) - Φ (ctr M j + h)) with hθ
  have hval : ∀ j : Fin M, ∀ a ∈ Set.Icc (0 : ℝ) 1, needle M j a = ⟪θ j, Φ a⟫_ℝ := by
    intro j a ha
    have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) j.2
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hh0 : 0 < h := by rw [hh]; positivity
    obtain ⟨c1, c2⟩ := ctr_mem j
    rw [← hh] at c1 c2
    have m1 : ctr M j ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have m2 : ctr M j - h ∈ Set.Icc (0 : ℝ) 1 := ⟨c1, by linarith⟩
    have m3 : ctr M j + h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, c2⟩
    unfold needle
    rw [← hh, tent_eq hh0, hθ]
    beta_reduce
    rw [real_inner_smul_left, inner_sub_left, inner_sub_left, real_inner_smul_left, hΦ _ m1 _ ha,
      hΦ _ m2 _ ha, hΦ _ m3 _ ha]
    ring
  have h1mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : ∀ a ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) = ⟪Φ 0, Φ a⟫_ℝ := by
    intro a ha
    rw [hΦ 0 h1mem a ha]
    unfold k
    rw [min_eq_left ha.1]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ j, ‖θ j‖ + ‖Φ 0‖) / u)
  have hC : 0 ≤ ∑ j, ‖θ j‖ + ‖Φ 0‖ :=
    add_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _) (norm_nonneg _)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hC hu.le) hN
  rw [div_lt_iff₀ hu] at hN
  have hle : ∀ j, ‖θ j‖ ≤ ∑ j, ‖θ j‖ := fun j =>
    Finset.single_le_sum (f := fun j => ‖θ j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)
  refine ⟨N, by exact_mod_cast hN0, fun j s => ?_⟩
  by_cases hs : s.2 = true
  · refine ⟨(1 / (N : ℝ)) • θ j, ?_, fun a ha => ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hN0]
      linarith [hle j, norm_nonneg (Φ 0)]
    · unfold P
      rw [if_pos hs, real_inner_smul_left, ← hval j a ha]
      ring
  · refine ⟨(1 / (N : ℝ)) • (Φ 0 - θ j), ?_, fun a ha => ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hN0]
      linarith [hle j, norm_sub_le (Φ 0) (θ j)]
    · unfold P
      rw [if_neg hs, real_inner_smul_left, inner_sub_left, ← hval j a ha, ← hone a ha]
      ring

/-- Expected regret over `T` further episodes of a deterministic algorithm, i.e. a map from the observed
history of next states to the next action in `[0,1]`. The optimal value is `1` (play the needle), the value
of action `a` is `f_j(a)`: the second-step reward is `1` in good states and `0` in bad ones. -/
noncomputable def regret {M N : ℕ} (alg : List (Fin N × Bool) → Set.Icc (0 : ℝ) 1) (j : Fin M) :
    ℕ → List (Fin N × Bool) → ℝ
  | 0, _ => 0
  | T + 1, hist => (1 - needle M j (alg hist)) +
      ∑ s, P M N j s (alg hist) * regret alg j T (s :: hist)

/-- The value gap used in `regret` is the true one: the expected second-step reward of `a` is `f_j(a)`,
and the maximum over actions is `1`. -/
theorem value {M N : ℕ} (hN : 0 < N) (j : Fin M) (a : ℝ) :
    ∑ s, P M N j s a * (if s.2 then 1 else 0) = needle M j a := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  unfold P
  simp only [if_true, Bool.false_eq_true, if_false, mul_one, mul_zero, add_zero]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem value_max {M : ℕ} (j : Fin M) : needle M j (ctr M j) = 1 ∧ ∀ a, needle M j a ≤ 1 := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) j.2
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact ⟨tent_self _ _, fun a => tent_le (by positivity) _ _⟩

theorem regret_nonneg {M N : ℕ} (alg : List (Fin N × Bool) → Set.Icc (0 : ℝ) 1) (j : Fin M) (T : ℕ)
    (hist : List (Fin N × Bool)) : 0 ≤ regret alg j T hist := by
  induction T generalizing hist with
  | zero => exact le_rfl
  | succ T ih =>
    refine add_nonneg ?_ (Finset.sum_nonneg fun s _ => mul_nonneg (P_nonneg j s _) (ih _))
    linarith [(value_max j).2 (alg hist)]

/-- Sum over the alive needles: an algorithm removes at most one of them per episode. -/
theorem regret_sum {M N : ℕ} (hN : 0 < N) (alg : List (Fin N × Bool) → Set.Icc (0 : ℝ) 1) (T : ℕ) :
    ∀ (J : Finset (Fin M)) (hist : List (Fin N × Bool)),
      (T : ℝ) * ((J.card : ℝ) - T) ≤ ∑ j ∈ J, regret alg j T hist := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  induction T with
  | zero => intro J hist; simp [regret]
  | succ T ih =>
    intro J hist
    set J' := J.filter fun j => needle M j (alg hist) = 0 with hJ'
    have hcard : J.card ≤ J'.card + 1 := by
      have h1 : (J.filter fun j => ¬ needle M j (alg hist) = 0).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        exact needle_unique (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      have h2 := Finset.card_filter_add_card_filter_not (s := J)
        (fun j => needle M j (alg hist) = 0)
      rw [← hJ'] at h2
      omega
    have hcard' : (J.card : ℝ) ≤ J'.card + 1 := by exact_mod_cast hcard
    have hpt : ∀ j ∈ J', 1 + ∑ i : Fin N, 1 / (N : ℝ) * regret alg j T ((i, false) :: hist) ≤
        regret alg j (T + 1) hist := by
      intro j hj
      have h0 : needle M j (alg hist) = 0 := (Finset.mem_filter.1 hj).2
      show _ ≤ (1 - needle M j (alg hist)) +
        ∑ s, P M N j s (alg hist) * regret alg j T (s :: hist)
      rw [Fintype.sum_prod_type, h0, sub_zero]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
      rw [Fintype.sum_bool]
      have e1 : P M N j (i, true) (alg hist) = 0 := by unfold P; rw [if_pos rfl, h0, zero_div]
      have e2 : P M N j (i, false) (alg hist) = 1 / N := by
        unfold P; rw [if_neg (by simp), h0, sub_zero]
      rw [e1, e2, zero_mul, zero_add]
    have hsub : ∑ j ∈ J', regret alg j (T + 1) hist ≤ ∑ j ∈ J, regret alg j (T + 1) hist :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j _ _ => regret_nonneg alg j _ _
    have hsum : (J'.card : ℝ) + T * ((J'.card : ℝ) - T) ≤
        ∑ j ∈ J', regret alg j (T + 1) hist := by
      refine le_trans ?_ (Finset.sum_le_sum hpt)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm]
      refine add_le_add le_rfl ?_
      calc (T : ℝ) * ((J'.card : ℝ) - T)
          = ∑ _i : Fin N, 1 / (N : ℝ) * ((T : ℝ) * ((J'.card : ℝ) - T)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
        _ ≤ ∑ i : Fin N, ∑ j ∈ J', 1 / (N : ℝ) * regret alg j T ((i, false) :: hist) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (ih J' _) (by positivity)
    push_cast
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    nlinarith

/-- **Linear regret under literal Assumption 1.** For the continuous kernel `1 + min` on `[0,1]`, every
`u > 0` and every `T ≥ 1` there are `N` and `2T` transition laws that satisfy Assumption 1 with constant
`u`, such that the average regret of every deterministic algorithm is at least `T/2`. -/
theorem linear_regret {Φ : ℝ → ℋ}
    (hΦ : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ⟪Φ a, Φ b⟫_ℝ = k a b) {u : ℝ}
    (hu : 0 < u) {T : ℕ} (hT : 1 ≤ T) : ∃ N : ℕ, 0 < N ∧
      (∀ (j : Fin (2 * T)) (s : Fin N × Bool), InBall Φ u (P (2 * T) N j s)) ∧
      ∀ alg : List (Fin N × Bool) → Set.Icc (0 : ℝ) 1,
        (T : ℝ) / 2 ≤ (∑ j : Fin (2 * T), regret alg j T []) / (2 * T) := by
  obtain ⟨N, hN, hball⟩ := assumption_one hΦ hu (2 * T)
  refine ⟨N, hN, hball, fun alg => ?_⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h := regret_sum hN alg T (Finset.univ : Finset (Fin (2 * T))) []
  rw [Finset.card_univ, Fintype.card_fin] at h
  push_cast at h
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Randomized algorithms (mixtures of deterministic ones): some instance has regret at least `T/2`. -/
theorem linear_regret_randomized {Φ : ℝ → ℋ}
    (hΦ : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ⟪Φ a, Φ b⟫_ℝ = k a b) {u : ℝ}
    (hu : 0 < u) {T : ℕ} (hT : 1 ≤ T) : ∃ N : ℕ, 0 < N ∧
      (∀ (j : Fin (2 * T)) (s : Fin N × Bool), InBall Φ u (P (2 * T) N j s)) ∧
      ∀ {Ω : Type} [Fintype Ω] (q : Ω → ℝ), (∀ ω, 0 ≤ q ω) → ∑ ω, q ω = 1 →
        ∀ alg : Ω → List (Fin N × Bool) → Set.Icc (0 : ℝ) 1,
        ∃ j : Fin (2 * T), (T : ℝ) / 2 ≤ ∑ ω, q ω * regret (alg ω) j T [] := by
  obtain ⟨N, hN, hball, h⟩ := linear_regret hΦ hu hT
  refine ⟨N, hN, hball, fun {Ω} _ q hq hq1 alg => ?_⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  by_contra hcon
  push Not at hcon
  have hne : (Finset.univ : Finset (Fin (2 * T))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h1 : ∑ j : Fin (2 * T), ∑ ω, q ω * regret (alg ω) j T [] <
      ∑ _j : Fin (2 * T), (T : ℝ) / 2 := Finset.sum_lt_sum_of_nonempty hne fun j _ => hcon j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm] at h1
  push_cast at h1
  have h2 : ∀ ω, q ω * ((2 * T) * ((T : ℝ) / 2)) ≤ ∑ j : Fin (2 * T), q ω * regret (alg ω) j T [] := by
    intro ω
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hq ω)
    have := h (alg ω)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h3 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => h2 ω
  rw [← Finset.sum_mul, hq1, one_mul] at h3
  linarith

end KernelRLAudit
