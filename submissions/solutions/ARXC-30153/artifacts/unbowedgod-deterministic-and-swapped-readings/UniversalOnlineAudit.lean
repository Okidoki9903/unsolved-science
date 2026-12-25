import Mathlib

/-!
# Spec audit of the optimistically universal online learning problem (arXiv:2107.09542)

Hanneke (COLT 2021) asks whether one online learner is universally consistent under every process `𝕏`
under which some learner is (Problem 1), and whether the condition "every disjoint sequence of measurable
sets is visited sublinearly often" characterises those processes (Problem 2).  Both were answered yes by
Blanchard (arXiv:2201.05947, COLT 2022).

This file proves that three natural formalizations of the catalog text are much easier than the problem:

* deterministic sequences, on any space with measurable points: memorization answers both problems
  (`memo_optimistically_universal`, `possible_iff_visits`);
* swapped quantifiers ("for each concept some learner is sublinear"): the hypothesis holds for every
  sequence (`swapped_hypothesis_always`) and the answer becomes trivially "no" (`swapped_reading_no`);
* on a path without repetitions memorization errs at every step (`memo_fails`), so the random,
  uncountable case is the whole content of the problem and must be part of any specification.

Learners may be randomized: they output the probability of predicting `true`, and mistakes are counted in
expectation over that randomness.  The first bullet is due to Hanneke (JMLR 2021), who calls it an easy
exercise; nothing here is claimed as a new solution of the open problem.
-/

open Filter Topology Finset

namespace UniversalOnlineAudit

variable {α : Type*}

/-- A possibly randomized online learner: from the labelled past and the new point, the probability of
predicting `true`. -/
abbrev Learner (α : Type*) := List (α × Bool) → α → Set.Icc (0 : ℝ) 1

/-- The labelled past before time `t`. -/
def past (X : ℕ → α) (f : α → Bool) (t : ℕ) : List (α × Bool) :=
  (List.range t).map fun s => (X s, f (X s))

/-- Probability of a mistake at time `t`. -/
noncomputable def err (A : Learner α) (X : ℕ → α) (f : α → Bool) (t : ℕ) : ℝ :=
  if f (X t) then 1 - (A (past X f t) (X t) : ℝ) else (A (past X f t) (X t) : ℝ)

/-- Expected number of mistakes before time `T`. -/
noncomputable def mistakes (A : Learner α) (X : ℕ → α) (f : α → Bool) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, err A X f t

/-- `a T = o(T)`. -/
def Sublinear (a : ℕ → ℝ) : Prop := Tendsto (fun T : ℕ => a T / T) atTop (𝓝 0)

/-- Universal consistency: sublinear mistakes for every measurable concept. -/
def UniversallyConsistent [MeasurableSpace α] (A : Learner α) (X : ℕ → α) : Prop :=
  ∀ f : α → Bool, Measurable f → Sublinear (mistakes A X f)

/-- Universal online learning is possible under `X`. -/
def Possible [MeasurableSpace α] (X : ℕ → α) : Prop :=
  ∃ A : Learner α, UniversallyConsistent A X

open Classical in
/-- Memorization: repeat the label seen at this point, otherwise say `false`. -/
noncomputable def memo : Learner α := fun h x => if (x, true) ∈ h then 1 else 0

open Classical in
/-- `X t` was not seen before time `t`. -/
noncomputable def new (X : ℕ → α) (t : ℕ) : ℝ := if ∃ s < t, X s = X t then 0 else 1

/-- Number of distinct points before time `T`. -/
noncomputable def distinct (X : ℕ → α) (T : ℕ) : ℝ := ∑ t ∈ range T, new X t

theorem err_nonneg (A : Learner α) (X : ℕ → α) (f : α → Bool) (t : ℕ) : 0 ≤ err A X f t := by
  have h := (A (past X f t) (X t)).2
  rw [err]
  split_ifs
  · linarith [h.2]
  · exact h.1

theorem sublinear_of_le {a b : ℕ → ℝ} (ha : ∀ T, 0 ≤ a T) (h : ∀ T, a T ≤ b T) (hb : Sublinear b) :
    Sublinear a :=
  squeeze_zero (fun T => div_nonneg (ha T) (Nat.cast_nonneg T))
    (fun T => div_le_div_of_nonneg_right (h T) (Nat.cast_nonneg T)) hb

/-! ### Upper bound: memorization -/

theorem err_memo_le (X : ℕ → α) (f : α → Bool) (t : ℕ) : err memo X f t ≤ new X t := by
  have hmem : (X t, true) ∈ past X f t ↔ (∃ s < t, X s = X t) ∧ f (X t) = true := by
    simp only [past, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨s, hs, hX, hf⟩
      exact ⟨⟨s, hs, hX⟩, hX ▸ hf⟩
    · rintro ⟨⟨s, hs, hX⟩, hf⟩
      exact ⟨s, hs, hX, hX ▸ hf⟩
  by_cases h1 : ∃ s < t, X s = X t <;> by_cases h2 : f (X t) = true <;>
    simp [err, memo, new, hmem, h1, h2]

theorem mistakes_memo_le (X : ℕ → α) (f : α → Bool) (T : ℕ) :
    mistakes memo X f T ≤ distinct X T :=
  sum_le_sum fun t _ => err_memo_le X f t

theorem memo_fails {X : ℕ → α} (hX : Function.Injective X) (T : ℕ) :
    mistakes memo X (fun _ => true) T = T := by
  have h : ∀ t, err memo X (fun _ => true) t = 1 := by
    intro t
    have hn : (X t, true) ∉ past X (fun _ => true) t := by
      simp only [past, List.mem_map, List.mem_range, Prod.mk.injEq, not_exists, not_and]
      intro s hs hXs
      exact absurd (hX hXs) hs.ne
    simp [err, memo, hn]
  simp [mistakes, h]

/-! ### Lower bound: an adversarial concept for every learner -/

section Adversary

open scoped Classical

variable (A : Learner α) (X : ℕ → α)

/-- Labels decided before time `t`; a new point gets the label the learner finds less likely. -/
noncomputable def stage : ℕ → α → Bool
  | 0 => fun _ => false
  | t + 1 => if ∃ s < t, X s = X t then stage t
      else Function.update (stage t) (X t)
        (decide ((A (past X (stage t) t) (X t) : ℝ) < 1 / 2))

/-- The adversarial concept. -/
noncomputable def adv (x : α) : Bool := decide (∃ t, stage A X t x = true)

theorem stage_seen {t : ℕ} {x : α} (h : stage A X t x = true) : ∃ s < t, X s = x := by
  induction t with
  | zero => simp [stage] at h
  | succ t ih =>
    rw [stage] at h
    split_ifs at h with hs
    · obtain ⟨s, h1, h2⟩ := ih h
      exact ⟨s, h1.trans (Nat.lt_succ_self t), h2⟩
    · by_cases hx : x = X t
      · exact ⟨t, Nat.lt_succ_self t, hx.symm⟩
      · rw [Function.update_of_ne hx] at h
        obtain ⟨s, h1, h2⟩ := ih h
        exact ⟨s, h1.trans (Nat.lt_succ_self t), h2⟩

theorem stage_succ {t : ℕ} {x : α} (hx : ∃ s < t, X s = x) :
    stage A X (t + 1) x = stage A X t x := by
  rw [stage]
  split_ifs with hs
  · rfl
  · refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact hs hx

theorem stage_stable {t u : ℕ} (htu : t ≤ u) {x : α} (hx : ∃ s < t, X s = x) :
    stage A X u x = stage A X t x := by
  obtain ⟨s, h1, h2⟩ := hx
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u hu ih => rw [stage_succ A X ⟨s, h1.trans_le hu, h2⟩, ih]

theorem adv_eq {t : ℕ} {x : α} (hx : ∃ s < t, X s = x) : adv A X x = stage A X t x := by
  rw [adv, Bool.eq_iff_iff, decide_eq_true_iff]
  refine ⟨?_, fun h => ⟨t, h⟩⟩
  rintro ⟨u, hu⟩
  rcases le_total u t with h | h
  · rw [stage_stable A X h (stage_seen A X hu)]; exact hu
  · rw [← stage_stable A X h hx]; exact hu

theorem past_adv (t : ℕ) : past X (adv A X) t = past X (stage A X t) t := by
  refine List.map_congr_left fun s hs => ?_
  rw [adv_eq A X ⟨s, List.mem_range.1 hs, rfl⟩]

theorem half_new_le_err (t : ℕ) : new X t / 2 ≤ err A X (adv A X) t := by
  by_cases h : ∃ s < t, X s = X t
  · simpa [new, h] using err_nonneg A X (adv A X) t
  · have h1 : adv A X (X t) = decide ((A (past X (stage A X t) t) (X t) : ℝ) < 1 / 2) := by
      rw [adv_eq A X ⟨t, Nat.lt_succ_self t, rfl⟩, stage, ite_eq_right h, Function.update_self]
    rw [err, past_adv, h1, new, ite_eq_right h]
    by_cases hp : (A (past X (stage A X t) t) (X t) : ℝ) < 1 / 2
    · rw [ite_eq_left (by simpa using hp)]; linarith
    · rw [ite_eq_right (by simpa using hp)]; linarith

theorem half_distinct_le (T : ℕ) : distinct X T / 2 ≤ mistakes A X (adv A X) T := by
  rw [distinct, sum_div]
  exact sum_le_sum fun t _ => half_new_le_err A X t

theorem measurable_adv [MeasurableSpace α] [MeasurableSingletonClass α] : Measurable (adv A X) := by
  refine measurable_to_bool ?_
  refine Set.Countable.measurableSet ((Set.countable_range X).mono fun x hx => ?_)
  obtain ⟨t, ht⟩ := of_decide_eq_true (show decide (∃ t, stage A X t x = true) = true from hx)
  obtain ⟨s, -, hs⟩ := stage_seen A X ht
  exact ⟨s, hs⟩

end Adversary

/-! ### Deterministic sequences: both problems are easy -/

theorem new_nonneg (X : ℕ → α) (t : ℕ) : 0 ≤ new X t := by
  rw [new]; split_ifs <;> norm_num

theorem distinct_nonneg (X : ℕ → α) (T : ℕ) : 0 ≤ distinct X T :=
  sum_nonneg fun t _ => new_nonneg X t

section Deterministic

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem possible_iff_distinct (X : ℕ → α) : Possible X ↔ Sublinear (distinct X) := by
  constructor
  · rintro ⟨A, hA⟩
    have h := (hA (adv A X) (measurable_adv A X)).const_mul 2
    rw [mul_zero] at h
    refine squeeze_zero (fun T => div_nonneg (distinct_nonneg X T) (Nat.cast_nonneg T))
      (fun T => ?_) h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [half_distinct_le A X T]) (Nat.cast_nonneg T)
  · exact fun h => ⟨memo, fun f _ => sublinear_of_le
      (fun T => sum_nonneg fun t _ => err_nonneg _ _ _ t) (mistakes_memo_le X f) h⟩

/-- **Problem 1 for deterministic sequences**: one fixed learner, memorization, is universally consistent
under every sequence under which some learner is. -/
theorem memo_optimistically_universal (X : ℕ → α) (h : Possible X) : UniversallyConsistent memo X :=
  fun f _ => sublinear_of_le (fun T => sum_nonneg fun t _ => err_nonneg _ _ _ t)
    (mistakes_memo_le X f) ((possible_iff_distinct X).1 h)

/-- Number of sets of the sequence `S` visited before time `T`. -/
noncomputable def visits (X : ℕ → α) (S : ℕ → Set α) (T : ℕ) : ℝ :=
  ({i | ∃ s < T, X s ∈ S i}.ncard : ℝ)

/-- Hanneke's condition (Definition 5), for a deterministic sequence. -/
def SublinearVisits (X : ℕ → α) : Prop :=
  ∀ S : ℕ → Set α, (∀ i, MeasurableSet (S i)) → Pairwise (Function.onFun Disjoint S) →
    Sublinear (visits X S)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
open Classical in
theorem distinct_eq (X : ℕ → α) (T : ℕ) : distinct X T = (((range T).image X).card : ℝ) := by
  induction T with
  | zero => simp [distinct]
  | succ T ih =>
    rw [distinct, sum_range_succ, ← distinct, ih, range_add_one, image_insert, new]
    by_cases h : ∃ s < T, X s = X T
    · have h' : X T ∈ (range T).image X := by simpa using h
      rw [ite_eq_left h, insert_eq_of_mem h', add_zero]
    · have h' : X T ∉ (range T).image X := by simpa using h
      rw [ite_eq_right h, card_insert_of_notMem h']
      push_cast
      ring

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem visits_le_distinct (X : ℕ → α) (S : ℕ → Set α)
    (hS : Pairwise (Function.onFun Disjoint S)) (T : ℕ) : visits X S T ≤ distinct X T := by
  classical
  rw [visits, distinct_eq]
  have key : {i | ∃ s < T, X s ∈ S i}.ncard ≤ (((range T).image X : Finset α) : Set α).ncard := by
    choose! φ hφ using fun i (hi : i ∈ {i | ∃ s < T, X s ∈ S i}) => hi
    refine Set.ncard_le_ncard_of_injOn (fun i => X (φ i)) (fun i hi => ?_) (fun i hi j hj hij => ?_)
      (Finset.finite_toSet _)
    · simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨φ i, (hφ i hi).1, rfl⟩
    · by_contra hne
      refine Set.disjoint_left.1 (hS hne) (hφ i hi).2 ?_
      have : X (φ i) = X (φ j) := hij
      rw [this]
      exact (hφ j hj).2
  rw [Set.ncard_coe_finset] at key
  exact_mod_cast key

/-- **Problem 2 for deterministic sequences**: universal online learning is possible iff every disjoint
sequence of measurable sets is visited sublinearly often. -/
theorem possible_iff_visits (X : ℕ → α) : Possible X ↔ SublinearVisits X := by
  classical
  rw [possible_iff_distinct]
  constructor
  · exact fun h S _ hd => sublinear_of_le (fun _ => Nat.cast_nonneg _)
      (visits_le_distinct X S hd) h
  · intro h
    let S : ℕ → Set α := fun i => if ∃ s < i, X s = X i then ∅ else {X i}
    have hmem : ∀ {i x}, x ∈ S i ↔ (¬ ∃ s < i, X s = X i) ∧ x = X i := by
      intro i x
      by_cases hi : ∃ s < i, X s = X i <;> simp [S, hi]
    have hm : ∀ i, MeasurableSet (S i) := by
      intro i
      by_cases hi : ∃ s < i, X s = X i
      · simp [S, hi]
      · simp only [S, ite_eq_right hi]; exact measurableSet_singleton _
    have hd : Pairwise (Function.onFun Disjoint S) := by
      intro i j hij
      refine Set.disjoint_left.2 fun x hi hj => ?_
      obtain ⟨hi1, rfl⟩ := hmem.1 hi
      obtain ⟨hj1, hj2⟩ := hmem.1 hj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hj1 ⟨i, hlt, hj2⟩
      · exact hi1 ⟨j, hlt, hj2.symm⟩
    refine sublinear_of_le (distinct_nonneg X) (fun T => ?_) (h S hm hd)
    have h1 : distinct X T = (((range T).filter fun t => ¬ ∃ s < t, X s = X t).card : ℝ) := by
      rw [distinct, card_filter]
      push_cast
      refine sum_congr rfl fun t _ => ?_
      rw [new]
      by_cases ht : ∃ s < t, X s = X t
      · rw [ite_eq_left ht, ite_eq_right (not_not.2 ht)]
      · rw [ite_eq_right ht, ite_eq_left ht]
    rw [h1, visits]
    have hfin : {i | ∃ s < T, X s ∈ S i}.Finite := by
      refine (Set.finite_Iio T).subset ?_
      rintro i ⟨s, hs, hsi⟩
      obtain ⟨hi1, hi2⟩ := hmem.1 hsi
      by_contra hi
      exact hi1 ⟨s, lt_of_lt_of_le hs (not_lt.1 hi), hi2⟩
    have h2 : ((((range T).filter fun t => ¬ ∃ s < t, X s = X t) : Finset ℕ) : Set ℕ).ncard
        ≤ {i | ∃ s < T, X s ∈ S i}.ncard := by
      refine Set.ncard_le_ncard (fun i hi => ?_) hfin
      obtain ⟨hi1, hi2⟩ := mem_filter.1 (mem_coe.1 hi)
      exact ⟨i, mem_range.1 hi1, hmem.2 ⟨hi2, rfl⟩⟩
    rw [Set.ncard_coe_finset] at h2
    exact_mod_cast h2

end Deterministic

/-! ### The swapped quantifiers -/

/-- With the learner allowed to depend on the concept, every sequence is "learnable". -/
theorem swapped_hypothesis_always (X : ℕ → α) (f : α → Bool) :
    ∃ A : Learner α, ∀ T, mistakes A X f T = 0 := by
  classical
  refine ⟨fun _ x => if f x then 1 else 0, fun T => sum_eq_zero fun t _ => ?_⟩
  by_cases h : f (X t) = true <;> simp [err, h]

/-- Under `1, 2, 3, …` every learner errs at least `T / 2` times for some concept. -/
theorem not_possible_of_injective [MeasurableSpace α] [MeasurableSingletonClass α] {X : ℕ → α}
    (hX : Function.Injective X) : ¬ Possible X := by
  intro h
  have h1 := (possible_iff_distinct X).1 h
  have h2 : (fun T : ℕ => distinct X T / T) =ᶠ[atTop] fun _ => (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    have h3 : distinct X T = T := by
      have : ∀ t, new X t = 1 := fun t => ite_eq_right (by rintro ⟨s, hs, he⟩; exact hs.ne (hX he))
      simp [distinct, this]
    rw [h3, div_self (by positivity)]
  exact zero_ne_one (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2.symm))

/-- **The swapped reading is trivially false**: no learner is consistent under every sequence under which
each concept has some consistent learner. -/
theorem swapped_reading_no :
    ¬ ∃ A : Learner ℕ, ∀ X : ℕ → ℕ, (∀ f, ∃ B : Learner ℕ, Sublinear (mistakes B X f)) →
      UniversallyConsistent A X := by
  rintro ⟨A, hA⟩
  refine not_possible_of_injective (X := fun n : ℕ => n) (fun _ _ h => h) ⟨A, hA _ fun f => ?_⟩
  obtain ⟨B, hB⟩ := swapped_hypothesis_always (fun n : ℕ => n) f
  exact ⟨B, by simp [Sublinear, hB]⟩

end UniversalOnlineAudit
