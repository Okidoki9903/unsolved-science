import Mathlib

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology

namespace Fisher

noncomputable section

/-! ## 1. Workload model (source, Section 2.1) -/

/-- A sporadic task: WCET `C`, relative deadline `D`, minimum inter-arrival separation `T`. -/
structure Task where
  C : ℝ
  D : ℝ
  T : ℝ
  C_pos : 0 < C
  D_pos : 0 < D
  T_pos : 0 < T

/-- Jobs: the `k`-th job of task `i`. -/
abbrev Job (n : ℕ) := Fin n × ℕ

variable {n : ℕ} (τ : Fin n → Task)

/-- A legal job-arrival sequence. Jobs that never materialize are modelled by `e = 0`. -/
structure Arrivals where
  a : Job n → ℝ
  e : Job n → ℝ
  a_nonneg : ∀ i, 0 ≤ a (i, 0)
  sep : ∀ i k, a (i, k) + (τ i).T ≤ a (i, k + 1)
  e_nonneg : ∀ j, 0 ≤ e j
  e_le : ∀ j, e j ≤ (τ j.1).C

variable {τ}

namespace Arrivals
variable (ω : Arrivals τ)

/-- Absolute deadline. -/
def d (j : Job n) : ℝ := ω.a j + (τ j.1).D

lemma sep' (i : Fin n) (k m : ℕ) : ω.a (i, k) + m * (τ i).T ≤ ω.a (i, k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := ω.sep i (k + m)
    push_cast
    rw [← add_assoc]
    linarith

lemma a_ge (i : Fin n) (k : ℕ) : k * (τ i).T ≤ ω.a (i, k) := by
  have := ω.sep' i 0 k
  rw [zero_add] at this
  linarith [ω.a_nonneg i]

lemma a_pos (j : Job n) : 0 ≤ ω.a j := by
  have := ω.a_ge j.1 j.2
  exact (mul_nonneg (Nat.cast_nonneg _) (τ j.1).T_pos.le).trans this

lemma finite_arr (t : ℝ) : {j : Job n | ω.a j < t}.Finite := by
  have : {j : Job n | ω.a j < t} ⊆ ⋃ i : Fin n, (fun k => (i, k)) '' {k : ℕ | k ≤ ⌈t / (τ i).T⌉₊} := by
    rintro ⟨i, k⟩ h
    simp only [mem_ofPred_eq] at h
    refine mem_iUnion.2 ⟨i, k, ?_, rfl⟩
    have h1 := ω.a_ge i k
    have : (k : ℝ) ≤ t / (τ i).T := by
      rw [le_div_iff₀ (τ i).T_pos]; linarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  refine Finite.subset (finite_iUnion fun i => ?_) this
  exact (finite_le_nat _).image _

/-- Jobs arrived strictly before `t`. -/
def arr (t : ℝ) : Finset (Job n) := (ω.finite_arr t).toFinset

@[simp] lemma mem_arr {t : ℝ} {j : Job n} : j ∈ ω.arr t ↔ ω.a j < t := by simp [arr]

end Arrivals

/-! ## 2. Speed functions, schedules and priority-driven algorithms -/

/-- Work capacity delivered by speed function `s` on `[0,t]`. -/
def W (s : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, s x

/-- Admissible speed functions for exponent `γ`: nonnegative, `s` and `s^γ` locally integrable.
No continuity, periodicity or upper bound is imposed. -/
structure Speed (γ : ℝ) (s : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ s t
  int : ∀ a b, IntervalIntegrable s volume a b
  intp : ∀ a b, IntervalIntegrable (fun t => s t ^ γ) volume a b

lemma W_sub {s : ℝ → ℝ} (hi : ∀ a b, IntervalIntegrable s volume a b) (u t : ℝ) :
    W s t - W s u = ∫ x in u..t, s x := by
  unfold W
  rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]

/-- `R j t` is the cumulative service of job `j` in `[0,t]`.  The processor may be shared, so every
single-processor preemptive schedule is an instance. -/
structure Valid (ω : Arrivals τ) (s : ℝ → ℝ) (R : Job n → ℝ → ℝ) : Prop where
  before : ∀ j t, t ≤ ω.a j → R j t = 0
  mono : ∀ j, Monotone (R j)
  le_e : ∀ j t, R j t ≤ ω.e j
  capacity : ∀ (F : Finset (Job n)) u t, 0 ≤ u → u ≤ t →
    ∑ j ∈ F, (R j t - R j u) ≤ W s t - W s u

/-- Job `j` has arrived and is unfinished at time `x`. -/
def Pending (ω : Arrivals τ) (R : Job n → ℝ → ℝ) (j : Job n) (x : ℝ) : Prop :=
  ω.a j ≤ x ∧ R j x < ω.e j

variable {β : Type*} [LinearOrder β]

/-- Work-conserving preemptive scheduling by a job priority `key` (smaller key first): whenever some
job of priority at least that of `j` is pending throughout `[u,t)`, the whole capacity of `[u,t]`
is spent on jobs of priority at least that of `j`. -/
structure PriorityDriven (key : Job n → β) (ω : Arrivals τ) (s : ℝ → ℝ)
    (R : Job n → ℝ → ℝ) : Prop extends Valid ω s R where
  prio : ∀ j u t, 0 ≤ u → u ≤ t → (∀ x ∈ Ico u t, ∃ k, key k ≤ key j ∧ Pending ω R k x) →
    ∃ F : Finset (Job n), (∀ k ∈ F, key k ≤ key j) ∧
      ∑ k ∈ F, (R k t - R k u) = W s t - W s u

/-- A scheduling algorithm: which schedules it may produce on a given sequence and speed. -/
abbrev Alg (τ : Fin n → Task) := Arrivals τ → (ℝ → ℝ) → (Job n → ℝ → ℝ) → Prop

/-- `τ` is `A`-schedulable under speed function `s`: on every legal arrival sequence the algorithm
produces a schedule, and every schedule it produces meets all deadlines. -/
def Schedulable (A : Alg τ) (s : ℝ → ℝ) : Prop :=
  ∀ ω : Arrivals τ, (∃ R, A ω s R) ∧ ∀ R, A ω s R → ∀ j, ω.e j ≤ R j (ω.d j)

/-- EDF priority: absolute deadline, ties broken by job index. -/
def edfKey (ω : Arrivals τ) (j : Job n) : ℝ ×ₗ (Fin n ×ₗ ℕ) := toLex (ω.d j, toLex j)

/-- Fixed (task-level) priority: lower task index first, FIFO within a task. -/
def fpKey (j : Job n) : Fin n ×ₗ ℕ := toLex j

/-- Earliest Deadline First. -/
def EDF : Alg τ := fun ω s R => PriorityDriven (edfKey ω) ω s R

/-- Preemptive fixed priority. -/
def FP : Alg τ := fun ω s R => PriorityDriven fpKey ω s R

/-! ## 3. Existence of priority-driven schedules -/

section construct
variable (ω : Arrivals τ) (s : ℝ → ℝ) {key : Job n → β}
  (hwf : WellFounded fun k j : Job n => key k < key j)

open Classical in
/-- Highest-priority-first service, by recursion on the priority order. -/
def Rfun : Job n → ℝ → ℝ :=
  hwf.fix fun j rec t =>
    if t ≤ ω.a j then 0 else
      min (ω.e j)
        ((W s t - ∑ k ∈ ω.arr t, if h : key k < key j then rec k h t else 0)
          - (W s (ω.a j) - ∑ k ∈ ω.arr (ω.a j), if h : key k < key j then rec k h (ω.a j) else 0))

open Classical in
lemma Rfun_eq (j : Job n) (t : ℝ) : Rfun ω s hwf j t =
    if t ≤ ω.a j then 0 else
      min (ω.e j)
        ((W s t - ∑ k ∈ ω.arr t, if key k < key j then Rfun ω s hwf k t else 0)
          - (W s (ω.a j) - ∑ k ∈ ω.arr (ω.a j),
              if key k < key j then Rfun ω s hwf k (ω.a j) else 0)) := by
  conv_lhs => unfold Rfun; rw [WellFounded.fix_eq]
  rfl

lemma Rfun_before (j : Job n) {t : ℝ} (h : t ≤ ω.a j) : Rfun ω s hwf j t = 0 := by
  rw [Rfun_eq, ite_eq_left h]

open Classical in
/-- Within a horizon `H` the recursion only involves the finitely many jobs arrived before `H`. -/
lemma Rfun_H (j : Job n) {t H : ℝ} (htH : t ≤ H) (h : ω.a j < t) : Rfun ω s hwf j t =
    min (ω.e j) ((W s t - ∑ k ∈ (ω.arr H).filter (fun k => key k < key j), Rfun ω s hwf k t)
      - (W s (ω.a j) - ∑ k ∈ (ω.arr H).filter (fun k => key k < key j),
          Rfun ω s hwf k (ω.a j))) := by
  have aux : ∀ x ≤ H, ∑ k ∈ ω.arr x, (if key k < key j then Rfun ω s hwf k x else 0)
      = ∑ k ∈ (ω.arr H).filter (fun k => key k < key j), Rfun ω s hwf k x := by
    intro x hx
    rw [Finset.sum_filter]
    refine Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_
    · rw [Arrivals.mem_arr] at hk ⊢; linarith
    · rw [Arrivals.mem_arr, not_lt] at hk
      rw [Rfun_before ω s hwf k hk, ite_self]
  rw [Rfun_eq, ite_eq_right (not_le.2 h), aux t htH, aux _ (h.le.trans htH)]

variable (hs0 : ∀ t, 0 ≤ s t) (hi : ∀ a b, IntervalIntegrable s volume a b)

/-- Capacity left over by the jobs in `P`. -/
def left (P : Finset (Job n)) (t : ℝ) : ℝ := W s t - ∑ k ∈ P, Rfun ω s hwf k t

include hs0 hi in
lemma W_mono : Monotone (W s) := by
  intro u t h
  have := W_sub hi u t
  have h2 : 0 ≤ ∫ x in u..t, s x := intervalIntegral.integral_nonneg h fun x _ => hs0 x
  linarith

include hi in
lemma W_cont : Continuous (W s) := intervalIntegral.continuous_primitive hi 0

/-- The inductive invariant for a priority-closed finite set `P` of jobs on `[0,H]`. -/
def Inv (H : ℝ) (P : Finset (Job n)) : Prop :=
  MonotoneOn (left ω s hwf P) (Icc 0 H) ∧ ContinuousOn (left ω s hwf P) (Icc 0 H) ∧
  ∀ y z, 0 ≤ y → y < z → z ≤ H → left ω s hwf P y < left ω s hwf P z →
    ∃ x ∈ Ico y z, ∀ k ∈ P, ¬ Pending ω (Rfun ω s hwf) k x

open Classical in
include hs0 hi in
lemma inv_all (hinj : Function.Injective key) (H : ℝ) : ∀ (m : ℕ) (P : Finset (Job n)),
    P.card = m → P ⊆ ω.arr H → (∀ k ∈ P, ∀ l ∈ ω.arr H, key l < key k → l ∈ P) →
    Inv ω s hwf H P := by
  intro m
  induction m with
  | zero =>
    intro P hP _ _
    rw [Finset.card_eq_zero] at hP
    subst hP
    have hl : left ω s hwf ∅ = W s := by funext t; simp [left]
    refine ⟨?_, ?_, ?_⟩
    · rw [hl]; exact (W_mono s hs0 hi).monotoneOn _
    · rw [hl]; exact (W_cont s hi).continuousOn
    · intro y z _ hyz _ _
      exact ⟨y, ⟨le_rfl, hyz⟩, by simp⟩
  | succ m ih =>
    intro P hP hPA hcl
    have hne : P.Nonempty := by
      rw [← Finset.card_pos, hP]; omega
    obtain ⟨j, hjP, hjmax⟩ := P.exists_max_image key hne
    set Q := P.erase j with hQ
    have hQc : Q.card = m := by rw [hQ, Finset.card_erase_of_mem hjP, hP]; rfl
    have hQcl : ∀ k ∈ Q, ∀ l ∈ ω.arr H, key l < key k → l ∈ Q := by
      intro k hk l hl hlk
      have hkP := Finset.mem_of_mem_erase hk
      refine Finset.mem_erase.2 ⟨?_, hcl k hkP l hl hlk⟩
      rintro rfl
      exact absurd (hjmax k hkP) (not_le.2 hlk)
    obtain ⟨vm, vc, vi⟩ := ih Q hQc ((Finset.erase_subset _ _).trans hPA) hQcl
    have hQeq : (ω.arr H).filter (fun k => key k < key j) = Q := by
      ext k
      rw [Finset.mem_filter, hQ, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => by subst h; exact lt_irrefl _ h2, hcl j hjP k h1 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hPA h2, lt_of_le_of_ne (hjmax k h2) fun h => h1 (hinj h)⟩
    set v := left ω s hwf Q with hv
    have haH : ω.a j < H := by simpa using hPA hjP
    have ha0 := ω.a_pos j
    have he := ω.e_nonneg j
    have hR1 : ∀ t ≤ ω.a j, Rfun ω s hwf j t = 0 := fun t ht => Rfun_before ω s hwf j ht
    have hR2 : ∀ t, ω.a j < t → t ≤ H → Rfun ω s hwf j t = min (ω.e j) (v t - v (ω.a j)) := by
      intro t h1 h2
      rw [Rfun_H ω s hwf j h2 h1, hQeq]; rfl
    have hleft : ∀ t, left ω s hwf P t = v t - Rfun ω s hwf j t := by
      intro t
      rw [hv]; unfold left
      rw [← Finset.add_sum_erase P _ hjP]; ring
    -- closed form on the whole interval
    have hcf : ∀ t ∈ Icc 0 H, left ω s hwf P t
        = v t - min (ω.e j) (v (max t (ω.a j)) - v (ω.a j)) := by
      intro t ht
      rw [hleft]
      rcases le_or_gt t (ω.a j) with h | h
      · rw [hR1 t h, max_eq_right h, sub_self, min_eq_right he]
      · rw [hR2 t h ht.2, max_eq_left h.le]
    have hmaxI : ∀ t ∈ Icc 0 H, max t (ω.a j) ∈ Icc 0 H := fun t ht =>
      ⟨ht.1.trans (le_max_left _ _), max_le ht.2 haH.le⟩
    have haI : ω.a j ∈ Icc 0 H := ⟨ha0, haH.le⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [hcf x hx, hcf y hy]
      have h1 := vm hx hy hxy
      rcases le_or_gt y (ω.a j) with h | h
      · rw [max_eq_right h, max_eq_right (hxy.trans h)]; linarith
      · rw [max_eq_left h.le]
        rcases le_or_gt x (ω.a j) with h' | h'
        · rw [max_eq_right h', sub_self, min_eq_right he]
          have := vm hx haI h'
          have := min_le_right (ω.e j) (v y - v (ω.a j))
          linarith
        · rw [max_eq_left h'.le]
          rcases min_cases (ω.e j) (v x - v (ω.a j)) with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
          rcases min_cases (ω.e j) (v y - v (ω.a j)) with ⟨q3, q4⟩ | ⟨q3, q4⟩ <;> linarith
    · refine ContinuousOn.congr ?_ hcf
      have hcm : ContinuousOn (fun t : ℝ => max t (ω.a j)) (Icc 0 H) :=
        (continuous_id.max continuous_const).continuousOn
      have hvm : ContinuousOn (fun t => v (max t (ω.a j)) - v (ω.a j)) (Icc 0 H) :=
        (vc.comp hcm hmaxI).sub continuousOn_const
      exact vc.sub (ContinuousOn.inf (continuousOn_const (c := ω.e j)) hvm)
    · -- an idle instant for the larger set
      -- first: both end points after the arrival of `j`
      have post : ∀ y z, ω.a j ≤ y → y < z → z ≤ H →
          left ω s hwf P y < left ω s hwf P z →
          ∃ x ∈ Ico y z, ∀ k ∈ P, ¬ Pending ω (Rfun ω s hwf) k x := by
        intro y z hy hyz hz hlt
        have hyI : y ∈ Icc 0 H := ⟨ha0.trans hy, hyz.le.trans hz⟩
        have hzI : z ∈ Icc 0 H := ⟨ha0.trans (hy.trans hyz.le), hz⟩
        rw [hcf y hyI, hcf z hzI, max_eq_left hy, max_eq_left (hy.trans hyz.le)] at hlt
        have hvy := vm haI hyI hy
        have hvz := vm hyI hzI hyz.le
        set g := max (v y) (v (ω.a j) + ω.e j) with hg
        have hgz : g < v z := by
          rcases min_cases (ω.e j) (v y - v (ω.a j)) with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
          rcases min_cases (ω.e j) (v z - v (ω.a j)) with ⟨q3, q4⟩ | ⟨q3, q4⟩ <;>
          rw [q1, q3] at hlt <;> refine max_lt ?_ ?_ <;> linarith
        obtain ⟨w, hw, hwg⟩ := intermediate_value_Icc hyz.le
          (vc.mono (Icc_subset_Icc hyI.1 hz)) ⟨le_max_left _ _, hgz.le⟩
        have hwz : w < z := by
          refine lt_of_le_of_ne hw.2 fun h => ?_
          rw [h] at hwg; linarith
        obtain ⟨x, hx, hxQ⟩ := vi w z (hyI.1.trans hw.1) hwz hz (by rw [hwg]; exact hgz)
        refine ⟨x, ⟨hw.1.trans hx.1, hx.2⟩, fun k hk => ?_⟩
        by_cases hkj : k = j
        · subst hkj
          rintro ⟨h1, h2⟩
          have hxI : x ∈ Icc 0 H := ⟨h1.trans' ha0, hx.2.le.trans hz⟩
          have h3 : g ≤ v x :=
            hwg.symm.le.trans (vm ⟨hyI.1.trans hw.1, hw.2.trans hz⟩ hxI hx.1)
          have h4 : v (ω.a k) + ω.e k ≤ v x := (le_max_right _ _).trans h3
          rcases eq_or_lt_of_le h1 with h5 | h5
          · rw [← h5] at h4 h2
            rw [hR1 _ le_rfl] at h2
            linarith
          · rw [hR2 x h5 hxI.2, min_eq_left (by linarith)] at h2
            exact lt_irrefl _ h2
        · exact hxQ k (Finset.mem_erase.2 ⟨hkj, hk⟩)
      -- then: both end points up to the arrival
      have pre : ∀ y z, 0 ≤ y → y < z → z ≤ ω.a j →
          left ω s hwf P y < left ω s hwf P z →
          ∃ x ∈ Ico y z, ∀ k ∈ P, ¬ Pending ω (Rfun ω s hwf) k x := by
        intro y z hy hyz hz hlt
        rw [hleft, hleft, hR1 y (hyz.le.trans hz), hR1 z hz, sub_zero, sub_zero] at hlt
        obtain ⟨x, hx, hxQ⟩ := vi y z hy hyz (hz.trans haH.le) hlt
        refine ⟨x, hx, fun k hk => ?_⟩
        by_cases hkj : k = j
        · subst hkj
          rintro ⟨h1, -⟩
          linarith [hx.2]
        · exact hxQ k (Finset.mem_erase.2 ⟨hkj, hk⟩)
      intro y z hy hyz hz hlt
      rcases le_or_gt (ω.a j) y with h1 | h1
      · exact post y z h1 hyz hz hlt
      · rcases le_or_gt z (ω.a j) with h2 | h2
        · exact pre y z hy hyz h2 hlt
        · rcases lt_or_ge (left ω s hwf P y) (left ω s hwf P (ω.a j)) with h3 | h3
          · obtain ⟨x, hx, hk⟩ := pre y _ hy h1 le_rfl h3
            exact ⟨x, ⟨hx.1, hx.2.trans h2⟩, hk⟩
          · obtain ⟨x, hx, hk⟩ := post _ z le_rfl h2 hz (h3.trans_lt hlt)
            exact ⟨x, ⟨h1.le.trans hx.1, hx.2⟩, hk⟩

open Classical in
include hs0 hi in
/-- A priority-driven schedule always exists. -/
theorem exists_schedule (hinj : Function.Injective key) :
    PriorityDriven key ω s (Rfun ω s hwf) := by
  have hmono : ∀ j, Monotone (Rfun ω s hwf j) := by
    intro j x y hxy
    rcases le_or_gt y (ω.a j) with h | h
    · rw [Rfun_before ω s hwf j h, Rfun_before ω s hwf j (hxy.trans h)]
    · set Q := (ω.arr y).filter (fun k => key k < key j)
      have hinv : Inv ω s hwf y Q := inv_all ω s hwf hs0 hi hinj y _ Q rfl
        (Finset.filter_subset _ _) fun k hk l hl hlk =>
          Finset.mem_filter.2 ⟨hl, hlk.trans (Finset.mem_filter.1 hk).2⟩
      have hy0 : 0 ≤ y := (ω.a_pos j).trans h.le
      rw [Rfun_H ω s hwf j le_rfl h]
      have haI : ω.a j ∈ Icc 0 y := ⟨ω.a_pos j, h.le⟩
      rcases le_or_gt x (ω.a j) with h' | h'
      · rw [Rfun_before ω s hwf j h']
        have := hinv.1 haI ⟨hy0, le_rfl⟩ h.le
        refine le_min (ω.e_nonneg j) ?_
        unfold left at this
        linarith
      · rw [Rfun_H ω s hwf j hxy h']
        have := hinv.1 ⟨(ω.a_pos j).trans h'.le, hxy⟩ ⟨hy0, le_rfl⟩ hxy
        unfold left at this
        exact min_le_min_left _ (by linarith)
  refine ⟨⟨fun j t h => Rfun_before ω s hwf j h, hmono, ?_, ?_⟩, ?_⟩
  · intro j t
    rcases le_or_gt t (ω.a j) with h | h
    · rw [Rfun_before ω s hwf j h]; exact ω.e_nonneg j
    · rw [Rfun_H ω s hwf j le_rfl h]; exact min_le_left _ _
  · intro F u t hu hut
    set P := (ω.arr t).filter (fun k => ∃ f ∈ F, key k ≤ key f)
    have hinv : Inv ω s hwf t P := inv_all ω s hwf hs0 hi hinj t _ P rfl
      (Finset.filter_subset _ _) fun k hk l hl hlk => by
        obtain ⟨f, hf, hkf⟩ := (Finset.mem_filter.1 hk).2
        exact Finset.mem_filter.2 ⟨hl, f, hf, hlk.le.trans hkf⟩
    have h1 := hinv.1 ⟨hu, hut⟩ ⟨hu.trans hut, le_rfl⟩ hut
    unfold left at h1
    have h2 : ∑ j ∈ F, (Rfun ω s hwf j t - Rfun ω s hwf j u)
        ≤ ∑ k ∈ P, (Rfun ω s hwf k t - Rfun ω s hwf k u) := by
      calc ∑ j ∈ F, (Rfun ω s hwf j t - Rfun ω s hwf j u)
          = ∑ j ∈ F.filter (fun k => k ∈ P), (Rfun ω s hwf j t - Rfun ω s hwf j u) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k hk => ?_
            split_ifs with hkP
            · rfl
            · have hka : t ≤ ω.a k := by
                by_contra hc
                exact hkP (Finset.mem_filter.2 ⟨by simpa using hc, k, hk, le_rfl⟩)
              rw [Rfun_before ω s hwf k hka, Rfun_before ω s hwf k (hut.trans hka), sub_self]
        _ ≤ _ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => (Finset.mem_filter.1 hk).2) fun k _ _ => ?_
            exact sub_nonneg.2 (hmono k hut)
    have h3 : ∑ k ∈ P, (Rfun ω s hwf k t - Rfun ω s hwf k u)
        = ∑ k ∈ P, Rfun ω s hwf k t - ∑ k ∈ P, Rfun ω s hwf k u := Finset.sum_sub_distrib _ _
    linarith
  · intro j u t hu hut hp
    set P := (ω.arr t).filter (fun k => key k ≤ key j)
    have hinv : Inv ω s hwf t P := inv_all ω s hwf hs0 hi hinj t _ P rfl
      (Finset.filter_subset _ _) fun k hk l hl hlk =>
        Finset.mem_filter.2 ⟨hl, hlk.le.trans (Finset.mem_filter.1 hk).2⟩
    refine ⟨P, fun k hk => (Finset.mem_filter.1 hk).2, ?_⟩
    have h1 := hinv.1 ⟨hu, hut⟩ ⟨hu.trans hut, le_rfl⟩ hut
    have h2 : left ω s hwf P t ≤ left ω s hwf P u := by
      by_contra hc
      rw [not_le] at hc
      have hlt : u < t := lt_of_le_of_ne hut fun h => by rw [h] at hc; exact lt_irrefl _ hc
      obtain ⟨x, hx, hno⟩ := hinv.2.2 u t hu hlt le_rfl hc
      obtain ⟨k, hk1, hk2⟩ := hp x hx
      refine hno k (Finset.mem_filter.2 ⟨?_, hk1⟩) hk2
      rw [Arrivals.mem_arr]
      exact hk2.1.trans_lt hx.2
    unfold left at h1 h2
    rw [Finset.sum_sub_distrib]
    linarith

end construct



/-! ## 4. General facts about priority-driven schedules -/

variable {n : ℕ} {τ : Fin n → Task} {β : Type*} [LinearOrder β]

lemma Valid.nonneg {ω : Arrivals τ} {s : ℝ → ℝ} {R : Job n → ℝ → ℝ} (h : Valid ω s R)
    (j : Job n) (t : ℝ) : 0 ≤ R j t := by
  rcases le_total t (ω.a j) with h1 | h1
  · rw [h.before j t h1]
  · rw [← h.before j _ le_rfl]; exact h.mono j h1

lemma Valid.cont {ω : Arrivals τ} {s : ℝ → ℝ} {R : Job n → ℝ → ℝ} (h : Valid ω s R)
    (hi : ∀ a b, IntervalIntegrable s volume a b) (j : Job n) :
    ContinuousOn (R j) (Ici 0) := by
  have hW := W_cont s hi
  intro x hx
  have hx : 0 ≤ x := hx
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun y => |W s y - W s x|) (𝓝[Ici 0] x) (𝓝 0) := by
    have : Continuous fun y => |W s y - W s x| := (hW.sub continuous_const).abs
    simpa using (this.tendsto x).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun y => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy : 0 ≤ y := hy
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · have h1 := h.capacity {j} x y hx hxy
    rw [Finset.sum_singleton] at h1
    rw [abs_of_nonneg (sub_nonneg.2 (h.mono j hxy))]
    exact h1.trans (le_abs_self _)
  · have h1 := h.capacity {j} y x hy hxy
    rw [Finset.sum_singleton] at h1
    rw [abs_of_nonpos (sub_nonpos.2 (h.mono j hxy))]
    have := neg_le_abs (W s y - W s x)
    linarith

open Classical in
/-- Busy periods: all capacity goes to the jobs of priority at least `key j` that have arrived. -/
lemma PriorityDriven.busy {key : Job n → β} {ω : Arrivals τ} {s : ℝ → ℝ} {R : Job n → ℝ → ℝ}
    (h : PriorityDriven key ω s R) (hi : ∀ a b, IntervalIntegrable s volume a b)
    (j : Job n) {u t : ℝ} (hu : 0 ≤ u) (hut : u < t)
    (hp : ∀ x ∈ Ioo u t, ∃ k, key k ≤ key j ∧ Pending ω R k x) :
    W s t - W s u ≤ ∑ k ∈ (ω.arr t).filter (fun k => key k ≤ key j), (R k t - R k u) := by
  set Q := (ω.arr t).filter (fun k => key k ≤ key j)
  have step : ∀ y ∈ Ioo u t, W s t - W s y ≤ ∑ k ∈ Q, (R k t - R k y) := by
    intro y hy
    obtain ⟨F, hF, hsum⟩ := h.prio j y t (hu.trans hy.1.le) hy.2.le fun x hx =>
      hp x ⟨hy.1.trans_le hx.1, hx.2⟩
    rw [← hsum]
    calc ∑ k ∈ F, (R k t - R k y) = ∑ k ∈ F.filter (fun k => k ∈ Q), (R k t - R k y) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k hk => ?_
          split_ifs with hkQ
          · rfl
          · have hka : t ≤ ω.a k := by
              by_contra hc
              exact hkQ (Finset.mem_filter.2 ⟨by simpa using hc, hF k hk⟩)
            rw [h.before k t hka, h.before k y (hy.2.le.trans hka), sub_self]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => (Finset.mem_filter.1 hk).2) fun k _ _ => sub_nonneg.2 (h.mono k hy.2.le)
  have hlim1 : Tendsto (fun y => W s t - W s y) (𝓝[>] u) (𝓝 (W s t - W s u)) :=
    ((continuous_const.sub (W_cont s hi)).tendsto u).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun y => ∑ k ∈ Q, (R k t - R k y)) (𝓝[>] u)
      (𝓝 (∑ k ∈ Q, (R k t - R k u))) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    have hc : ContinuousWithinAt (R k) (Ioi u) u :=
      (h.toValid.cont hi k u hu).mono fun y hy => hu.trans (le_of_lt hy)
    exact tendsto_const_nhds.sub hc
  exact le_of_tendsto_of_tendsto hlim1 hlim2 (by
    filter_upwards [Ioo_mem_nhdsGT hut] with y hy
    exact step y hy)

/-- A finite set of naturals of small diameter is small. -/
lemma card_le_of_diam (G : Finset ℕ) (N : ℕ)
    (h : ∀ a ∈ G, ∀ b ∈ G, a ≤ b → b - a + 1 ≤ N) : G.card ≤ N := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hmin := G.min'_mem hne
    have hmax := G.max'_mem hne
    have hle : G.min' hne ≤ G.max' hne := G.min'_le _ hmax
    have hsub : G ⊆ Finset.Icc (G.min' hne) (G.max' hne) := fun x hx =>
      Finset.mem_Icc.2 ⟨G.min'_le x hx, G.le_max' x hx⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 := h _ hmin _ hmax hle
    omega

open Classical in
/-- Demand counting, task by task. -/
lemma sum_le_count (F : Finset (Job n)) (N : Fin n → ℕ) (e : Job n → ℝ)
    (he : ∀ j, e j ≤ (τ j.1).C)
    (h : ∀ i k m, (i, k) ∈ F → (i, m) ∈ F → k ≤ m → m - k + 1 ≤ N i) :
    ∑ j ∈ F, e j ≤ ∑ i, (N i : ℝ) * (τ i).C := by
  calc ∑ j ∈ F, e j ≤ ∑ j ∈ F, (τ j.1).C := Finset.sum_le_sum fun j _ => he j
    _ = ∑ i, ∑ j ∈ F.filter (fun j => j.1 = i), (τ j.1).C :=
        (Finset.sum_fiberwise F (fun j : Job n => j.1) fun j => (τ j.1).C).symm
    _ ≤ ∑ i, (N i : ℝ) * (τ i).C := by
        refine Finset.sum_le_sum fun i _ => ?_
        have e1 : ∑ j ∈ F.filter (fun j => j.1 = i), (τ j.1).C
            = (F.filter (fun j => j.1 = i)).card * (τ i).C := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [(Finset.mem_filter.1 hj).2]
        rw [e1]
        refine mul_le_mul_of_nonneg_right ?_ (τ i).C_pos.le
        have hcard : (F.filter (fun j => j.1 = i)).card
            = ((F.filter (fun j => j.1 = i)).image Prod.snd).card := by
          refine (Finset.card_image_of_injOn ?_).symm
          rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb hab
          have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
          have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
          change a1 = i at h1
          change b1 = i at h2
          change a2 = b2 at hab
          rw [h1, h2, hab]
        rw [hcard]
        refine Nat.cast_le.2 (card_le_of_diam _ _ fun a ha b hb hab => ?_)
        obtain ⟨⟨a1, a2⟩, ha', rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨⟨b1, b2⟩, hb', rfl⟩ := Finset.mem_image.1 hb
        obtain ⟨ha1, rfl⟩ := Finset.mem_filter.1 ha'
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb'
        simp only at hb2
        subst hb2
        exact h _ _ _ ha1 hb1 hab

/-- The synchronous periodic arrival sequence started at `t₀`. -/
def sync (τ : Fin n → Task) (t₀ : ℝ) (h : 0 ≤ t₀) : Arrivals τ where
  a j := t₀ + j.2 * (τ j.1).T
  e j := (τ j.1).C
  a_nonneg i := by simpa using h
  sep i k := by push_cast; linarith
  e_nonneg j := (τ j.1).C_pos.le
  e_le j := le_rfl

/-! ## 5. EDF -/

/-- Number of jobs of one task released and due inside an interval of length `L`. -/
def njobs (k : Task) (L : ℝ) : ℕ := if k.D ≤ L then ⌊(L - k.D) / k.T⌋₊ + 1 else 0

/-- Demand bound function of the sporadic task system. -/
def dbf (τ : Fin n → Task) (L : ℝ) : ℝ := ∑ i, (njobs (τ i) L : ℝ) * (τ i).C

/-- The minimum EDF-schedulable constant speed, `sup_{L>0} dbf(L)/L`. -/
def sEDF (τ : Fin n → Task) : ℝ := sSup ((fun L => dbf τ L / L) '' Ioi 0)

lemma dbf_nonneg (L : ℝ) : 0 ≤ dbf τ L :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (τ i).C_pos.le

lemma dbf_le {L : ℝ} (hL : 0 < L) :
    dbf τ L ≤ (∑ i, (1 / (τ i).T + 1 / (τ i).D) * (τ i).C) * L := by
  unfold dbf
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hD := (τ i).D_pos
  have hT := (τ i).T_pos
  have : (njobs (τ i) L : ℝ) ≤ (1 / (τ i).T + 1 / (τ i).D) * L := by
    unfold njobs
    split_ifs with h
    · push_cast
      have h1 : (⌊(L - (τ i).D) / (τ i).T⌋₊ : ℝ) ≤ (L - (τ i).D) / (τ i).T :=
        Nat.floor_le (div_nonneg (by linarith) hT.le)
      have h2 : (L - (τ i).D) / (τ i).T ≤ 1 / (τ i).T * L := by
        rw [one_div_mul_eq_div]; gcongr; linarith
      have h3 : 1 ≤ 1 / (τ i).D * L := by rw [one_div_mul_eq_div, le_div_iff₀ hD]; linarith
      linarith
    · push_cast; positivity
  calc (njobs (τ i) L : ℝ) * (τ i).C ≤ ((1 / (τ i).T + 1 / (τ i).D) * L) * (τ i).C :=
        mul_le_mul_of_nonneg_right this (τ i).C_pos.le
    _ = _ := by ring

lemma sEDF_bdd : BddAbove ((fun L => dbf τ L / L) '' Ioi 0) := by
  refine ⟨∑ i, (1 / (τ i).T + 1 / (τ i).D) * (τ i).C, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  have hL : 0 < L := hL
  change dbf τ L / L ≤ _
  rw [div_le_iff₀ hL]
  exact dbf_le hL

lemma dbf_le_sEDF {L : ℝ} (hL : 0 < L) : dbf τ L ≤ sEDF τ * L := by
  have : dbf τ L / L ≤ sEDF τ := le_csSup sEDF_bdd ⟨L, hL, rfl⟩
  rwa [div_le_iff₀ hL] at this

lemma sEDF_nonneg : 0 ≤ sEDF τ := by
  have := dbf_le_sEDF (τ := τ) one_pos
  have h2 := dbf_nonneg (τ := τ) 1
  linarith

/-- **Demand-bound necessity for every scheduling algorithm**: if the synchronous sequence started
at `t₀` meets its deadlines, the capacity of `[t₀, t₀+L]` is at least `dbf(L)`. -/
lemma demand_le {s : ℝ → ℝ} {t₀ : ℝ} (h0 : 0 ≤ t₀) {R : Job n → ℝ → ℝ}
    (hV : Valid (sync τ t₀ h0) s R)
    (hm : ∀ j, (sync τ t₀ h0).e j ≤ R j ((sync τ t₀ h0).d j)) {L : ℝ} (hL : 0 ≤ L) :
    dbf τ L ≤ W s (t₀ + L) - W s t₀ := by
  classical
  set F : Finset (Job n) := Finset.univ.sigma (fun i => Finset.range (njobs (τ i) L)) |>.map
    ⟨fun p : (_ : Fin n) × ℕ => (p.1, p.2), by
      rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl⟩ with hF
  have h1 := hV.capacity F t₀ (t₀ + L) h0 (by linarith)
  refine le_trans ?_ h1
  rw [hF, Finset.sum_map, Finset.sum_sigma]
  unfold dbf
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← nsmul_eq_mul, ← Finset.card_range (njobs (τ i) L), ← Finset.sum_const, Finset.card_range]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk : k < njobs (τ i) L := Finset.mem_range.1 hk
  have hT := (τ i).T_pos
  have hd : (sync τ t₀ h0).d (i, k) ≤ t₀ + L := by
    unfold njobs at hk
    split_ifs at hk with hDL
    · have : k ≤ ⌊(L - (τ i).D) / (τ i).T⌋₊ := by omega
      have h2 : (k : ℝ) ≤ (L - (τ i).D) / (τ i).T :=
        (Nat.cast_le.2 this).trans (Nat.floor_le (div_nonneg (by linarith) hT.le))
      rw [le_div_iff₀ hT] at h2
      change t₀ + k * (τ i).T + (τ i).D ≤ t₀ + L
      linarith
    · omega
  have ha : t₀ ≤ (sync τ t₀ h0).a (i, k) := by
    change t₀ ≤ t₀ + k * (τ i).T
    have : 0 ≤ (k : ℝ) * (τ i).T := by positivity
    linarith
  change (τ i).C ≤ R (i, k) (t₀ + L) - R (i, k) t₀
  rw [hV.before (i, k) t₀ ha, sub_zero]
  exact (hm (i, k)).trans (hV.mono _ hd)

lemma edf_inj (ω : Arrivals τ) : Function.Injective (edfKey ω) := by
  intro x y h
  have h1 : (edfKey ω x) = (edfKey ω y) := h
  unfold edfKey at h1
  have h2 := congrArg (fun p => (ofLex p).2) h1
  exact h2

lemma edf_le {ω : Arrivals τ} {k j : Job n} (h : edfKey ω k ≤ edfKey ω j) : ω.d k ≤ ω.d j := by
  unfold edfKey at h
  rcases (Prod.Lex.toLex_le_toLex).1 h with h | h
  · exact h.le
  · exact h.1.le

lemma edf_wf (ω : Arrivals τ) : WellFounded fun k j : Job n => edfKey ω k < edfKey ω j := by
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  constructor
  intro f
  have hf : ∀ m m', m < m' → edfKey ω (f m') < edfKey ω (f m) := fun m m' h =>
    f.map_rel_iff.2 h
  have hmem : ∀ m, f m ∈ {j : Job n | ω.a j < ω.d (f 0) + 1} := by
    intro m
    have h1 : edfKey ω (f m) ≤ edfKey ω (f 0) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact le_rfl
      · exact (hf 0 m hm).le
    have h2 := edf_le h1
    have h3 := (τ (f m).1).D_pos
    change ω.a (f m) < ω.d (f 0) + 1
    have h4 : ω.d (f m) = ω.a (f m) + (τ (f m).1).D := rfl
    linarith
  exact (Set.infinite_of_injective_forall_mem f.injective hmem) (ω.finite_arr _)

open Classical in
/-- The latest quiet instant before `H` for a finite job set. -/
lemma exists_quiet {ω : Arrivals τ} {s : ℝ → ℝ} {R : Job n → ℝ → ℝ} (h : Valid ω s R)
    (hi : ∀ a b, IntervalIntegrable s volume a b) (Q : Finset (Job n)) {H : ℝ} (hH : 0 ≤ H) :
    ∃ u ∈ Icc 0 H, (∀ k ∈ Q, u ≤ ω.a k ∨ ω.e k ≤ R k u) ∧
      ∀ x ∈ Icc 0 H, (∀ k ∈ Q, x ≤ ω.a k ∨ ω.e k ≤ R k x) → x ≤ u := by
  have hcl : IsClosed (Icc 0 H ∩ ⋂ k ∈ Q, {x | x ∈ Icc 0 H ∧ (x ≤ ω.a k ∨ ω.e k ≤ R k x)}) := by
    refine isClosed_Icc.inter (isClosed_biInter fun k _ => ?_)
    have e : {x | x ∈ Icc 0 H ∧ (x ≤ ω.a k ∨ ω.e k ≤ R k x)}
        = (Icc 0 H ∩ Iic (ω.a k)) ∪ (Icc 0 H ∩ (R k) ⁻¹' Ici (ω.e k)) := by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_Iic, mem_preimage, mem_Ici]
      tauto
    rw [e]
    refine (isClosed_Icc.inter isClosed_Iic).union ?_
    exact ((h.cont hi k).mono (Icc_subset_Ici_self)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hcomp := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  have hne : (Icc 0 H ∩ ⋂ k ∈ Q, {x | x ∈ Icc 0 H ∧ (x ≤ ω.a k ∨ ω.e k ≤ R k x)}).Nonempty :=
    ⟨0, ⟨le_rfl, hH⟩, mem_iInter₂.2 fun k _ => ⟨⟨le_rfl, hH⟩, Or.inl (ω.a_pos k)⟩⟩
  obtain ⟨u, ⟨hu1, hu2⟩, hmax⟩ := hcomp.exists_isGreatest hne
  refine ⟨u, hu1, fun k hk => (mem_iInter₂.1 hu2 k hk).2, fun x hx hq => ?_⟩
  exact hmax ⟨hx, mem_iInter₂.2 fun k hk => ⟨hx, hq k hk⟩⟩

lemma W_const (c t : ℝ) : W (fun _ => c) t = c * t := by
  unfold W; simp [mul_comm]

lemma const_int (c : ℝ) : ∀ a b, IntervalIntegrable (fun _ : ℝ => c) volume a b :=
  fun _ _ => intervalIntegrable_const

/-- **EDF sufficiency**: any constant speed `c` with `dbf(L) ≤ c L` for all `L > 0` works. -/
theorem edf_suff {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ L, 0 < L → dbf τ L ≤ c * L) :
    Schedulable (EDF (τ := τ)) (fun _ => c) := by
  classical
  intro ω
  refine ⟨⟨_, exists_schedule ω (fun _ => c) (edf_wf ω) (fun _ => hc0) (const_int c)
    (edf_inj ω)⟩, ?_⟩
  intro R hR j
  by_contra hmiss
  rw [not_le] at hmiss
  have hV := hR.toValid
  have hd0 : ω.a j < ω.d j := by
    unfold Arrivals.d; linarith [(τ j.1).D_pos]
  have hdpos : 0 ≤ ω.d j := (ω.a_pos j).trans hd0.le
  set Q := (ω.arr (ω.d j)).filter (fun k => edfKey ω k ≤ edfKey ω j) with hQ
  have hjQ : j ∈ Q := Finset.mem_filter.2 ⟨by simpa using hd0, le_rfl⟩
  obtain ⟨u, hu, hq, hmax⟩ := exists_quiet hV (const_int c) Q hdpos
  have hau : u ≤ ω.a j := by
    rcases hq j hjQ with h | h
    · exact h
    · exact absurd (h.trans (hV.mono j hu.2)) (not_le.2 hmiss)
  have hud : u < ω.d j := hau.trans_lt hd0
  have hb := hR.busy (const_int c) j hu.1 hud (by
    intro x hx
    by_contra hno
    push Not at hno
    have hxI : x ∈ Icc 0 (ω.d j) := ⟨hu.1.trans hx.1.le, hx.2.le⟩
    refine absurd (hmax x hxI fun k hk => ?_) (not_le.2 hx.1)
    rcases le_or_gt x (ω.a k) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      by_contra hlt
      exact hno k (Finset.mem_filter.1 hk).2 ⟨h.le, not_le.1 hlt⟩)
  rw [W_const, W_const] at hb
  have h1 : ∑ k ∈ Q, (R k (ω.d j) - R k u)
      ≤ ∑ k ∈ Q.filter (fun k => u ≤ ω.a k), R k (ω.d j) := by
    rw [Finset.sum_filter (s := Q)]
    refine Finset.sum_le_sum fun k hk => ?_
    split_ifs with h
    · linarith [hV.nonneg k u]
    · rcases hq k hk with h' | h'
      · exact absurd h' h
      · linarith [hV.le_e k (ω.d j)]
  have h2 : ∑ k ∈ Q.filter (fun k => u ≤ ω.a k), R k (ω.d j)
      < ∑ k ∈ Q.filter (fun k => u ≤ ω.a k), ω.e k :=
    Finset.sum_lt_sum (fun k _ => hV.le_e k _) ⟨j, Finset.mem_filter.2 ⟨hjQ, hau⟩, hmiss⟩
  have h3 : ∑ k ∈ Q.filter (fun k => u ≤ ω.a k), ω.e k ≤ dbf τ (ω.d j - u) := by
    refine sum_le_count _ (fun i => njobs (τ i) (ω.d j - u)) _ ω.e_le ?_
    intro i k m hk hm hkm
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
    have hmd := edf_le (Finset.mem_filter.1 hm1).2
    have hsep := ω.sep' i k (m - k)
    rw [Nat.add_sub_cancel' hkm, Nat.cast_sub hkm] at hsep
    have hT := (τ i).T_pos
    have hdm : ω.d (i, m) = ω.a (i, m) + (τ i).D := rfl
    have hkmR : (k : ℝ) ≤ m := Nat.cast_le.2 hkm
    have hnn : 0 ≤ ((m : ℝ) - k) * (τ i).T := mul_nonneg (by linarith) hT.le
    have hDL : (τ i).D ≤ ω.d j - u := by linarith
    unfold njobs
    rw [ite_eq_left hDL]
    have : m - k ≤ ⌊(ω.d j - u - (τ i).D) / (τ i).T⌋₊ := by
      refine Nat.le_floor ?_
      rw [Nat.cast_sub hkm, le_div_iff₀ hT]
      linarith
    omega
  have h4 := hc (ω.d j - u) (by linarith)
  have h5 : c * ω.d j - c * u = c * (ω.d j - u) := by ring
  linarith

/-! ## 6. Fixed priority -/

/-- Request bound function of task `i` (its own job plus all higher-priority requests). -/
def rbf (τ : Fin n → Task) (i : Fin n) (x : ℝ) : ℝ :=
  (τ i).C + ∑ l ∈ Finset.univ.filter (fun l => l < i), (⌈x / (τ l).T⌉₊ : ℝ) * (τ l).C

/-- Minimum constant speed at which task `i` is schedulable: `min_{0<x≤D_i} rbf_i(x)/x`. -/
def sTask (τ : Fin n → Task) (i : Fin n) : ℝ :=
  sInf ((fun x => rbf τ i x / x) '' Ioc 0 (τ i).D)

/-- Minimum FP-schedulable constant speed. -/
def sFP (τ : Fin n → Task) : ℝ := ⨆ i, sTask τ i

lemma rbf_pos (i : Fin n) (x : ℝ) : 0 < rbf τ i x := by
  have : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l => l < i), (⌈x / (τ l).T⌉₊ : ℝ) * (τ l).C :=
    Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (τ l).C_pos.le
  have := (τ i).C_pos
  unfold rbf; linarith

lemma sTask_bdd (i : Fin n) : BddBelow ((fun x => rbf τ i x / x) '' Ioc 0 (τ i).D) :=
  ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (div_pos (rbf_pos i x) hx.1).le⟩

lemma sTask_le {i : Fin n} {x : ℝ} (hx : x ∈ Ioc 0 (τ i).D) : sTask τ i * x ≤ rbf τ i x := by
  have : sTask τ i ≤ rbf τ i x / x := csInf_le (sTask_bdd i) ⟨x, hx, rfl⟩
  rwa [le_div_iff₀ hx.1] at this

lemma sTask_nonneg (i : Fin n) : 0 ≤ sTask τ i :=
  Real.sInf_nonneg (by rintro _ ⟨x, hx, rfl⟩; exact (div_pos (rbf_pos i x) hx.1).le)

lemma rbf_lsc (i : Fin n) : LowerSemicontinuous (rbf τ i) := by
  unfold rbf
  refine LowerSemicontinuous.add lowerSemicontinuous_const ?_
  refine lowerSemicontinuous_sum fun l _ => ?_
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  have hT := (τ l).T_pos
  have hC := (τ l).C_pos
  by_cases hy : 0 ≤ y
  · have e : (fun x => (⌈x / (τ l).T⌉₊ : ℝ) * (τ l).C) ⁻¹' Iic y
        = Iic (⌊y / (τ l).C⌋₊ * (τ l).T) := by
      ext x
      simp only [mem_preimage, mem_Iic]
      rw [← le_div_iff₀ hC, ← Nat.le_floor_iff (div_nonneg hy hC.le), Nat.ceil_le,
        div_le_iff₀ hT]
    rw [e]; exact isClosed_Iic
  · have e : (fun x => (⌈x / (τ l).T⌉₊ : ℝ) * (τ l).C) ⁻¹' Iic y = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      have : 0 ≤ (⌈x / (τ l).T⌉₊ : ℝ) * (τ l).C := by positivity
      linarith
    rw [e]; exact isClosed_empty

/-- The infimum defining `sTask` is attained. -/
lemma sTask_attained (i : Fin n) : ∃ x ∈ Ioc 0 (τ i).D, rbf τ i x ≤ sTask τ i * x := by
  have hD := (τ i).D_pos
  set f : ℝ → ℝ := fun x => rbf τ i x + -(sTask τ i * x) with hf
  have hlsc : LowerSemicontinuousOn f (Icc 0 (τ i).D) := by
    refine LowerSemicontinuous.lowerSemicontinuousOn (LowerSemicontinuous.add (rbf_lsc i) ?_) _
    exact (by fun_prop : Continuous fun x => -(sTask τ i * x)).lowerSemicontinuous
  have hne : (Icc 0 (τ i).D).Nonempty := ⟨0, le_rfl, hD.le⟩
  obtain ⟨x, hx, hmin⟩ := hlsc.exists_isMinOn hne isCompact_Icc
  have hmin' : ∀ y ∈ Icc 0 (τ i).D, f x ≤ f y := fun y hy => hmin hy
  by_cases hfx : f x ≤ 0
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp only [hf, mul_zero, neg_zero, add_zero] at hfx
      exact absurd hfx (not_le.2 (rbf_pos i 0))
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩, ?_⟩
    simp only [hf] at hfx; linarith
  · rw [not_le] at hfx
    exfalso
    have : sTask τ i + f x / (τ i).D ≤ sTask τ i := by
      refine le_csInf ⟨_, (τ i).D, ⟨hD, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      change _ ≤ rbf τ i y / y
      rw [le_div_iff₀ hy.1]
      have h1 := hmin' y ⟨hy.1.le, hy.2⟩
      have h2 : f x / (τ i).D * y ≤ f x := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hD]
        exact mul_le_mul_of_nonneg_left hy.2 hfx.le
      simp only [hf] at h1 h2 ⊢
      nlinarith
    have := div_pos hfx hD
    linarith

lemma fp_inj : Function.Injective (fpKey (n := n)) := fun _ _ h => h

lemma fp_wf : WellFounded fun k j : Job n => fpKey k < fpKey j :=
  InvImage.wf fpKey wellFounded_lt

lemma fp_le {k j : Job n} (h : fpKey k ≤ fpKey j) : k.1 < j.1 ∨ (k.1 = j.1 ∧ k.2 ≤ j.2) := by
  unfold fpKey at h
  exact (Prod.Lex.toLex_le_toLex).1 h

lemma fp_lt_of {k j : Job n} (h : k.1 < j.1) : fpKey k < fpKey j := by
  unfold fpKey
  exact (Prod.Lex.toLex_lt_toLex).2 (Or.inl h)

/-- **FP necessity** for an arbitrary speed function: from every instant, within some `x ≤ D_i`,
the processor must deliver `rbf_i(x)`. -/
theorem fp_nec {s : ℝ → ℝ} (hi : ∀ a b, IntervalIntegrable s volume a b)
    (hS : Schedulable (FP (τ := τ)) s) (i : Fin n) {t₀ : ℝ} (h0 : 0 ≤ t₀) :
    ∃ x ∈ Ioc 0 (τ i).D, rbf τ i x ≤ W s (t₀ + x) - W s t₀ := by
  classical
  obtain ⟨⟨R, hR⟩, hall⟩ := hS (sync τ t₀ h0)
  have hm := hall R hR (i, 0)
  have hV := hR.toValid
  set ω := sync τ t₀ h0 with hω
  have haj : ω.a (i, 0) = t₀ := by change t₀ + ((0 : ℕ) : ℝ) * _ = t₀; simp
  have hej : ω.e (i, 0) = (τ i).C := rfl
  have hD := (τ i).D_pos
  -- completion time of the first job of task `i`
  have hcl : IsClosed (Icc t₀ (t₀ + (τ i).D) ∩ (R (i, 0)) ⁻¹' Ici (τ i).C) :=
    ((hV.cont hi (i, 0)).mono (fun x (hx : x ∈ Icc t₀ (t₀ + (τ i).D)) =>
      (show (0:ℝ) ≤ x from h0.trans hx.1))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hne : (Icc t₀ (t₀ + (τ i).D) ∩ (R (i, 0)) ⁻¹' Ici (τ i).C).Nonempty := by
    refine ⟨t₀ + (τ i).D, ⟨by linarith, le_rfl⟩, ?_⟩
    have : ω.d (i, 0) = t₀ + (τ i).D := by unfold Arrivals.d; rw [haj]
    rw [this, hej] at hm
    exact hm
  obtain ⟨f, ⟨hf1, hf2⟩, hfmin⟩ :=
    (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).exists_isLeast hne
  have hf2 : (τ i).C ≤ R (i, 0) f := hf2
  have hft : t₀ < f := by
    refine lt_of_le_of_ne hf1.1 fun h => ?_
    rw [← h, hV.before _ _ haj.ge] at hf2
    linarith [(τ i).C_pos]
  have hbefore : ∀ x ∈ Ico t₀ f, R (i, 0) x < (τ i).C := by
    intro x hx
    by_contra hc
    exact absurd (hfmin ⟨⟨hx.1, hx.2.le.trans hf1.2⟩, not_lt.1 hc⟩) (not_le.2 hx.2)
  -- every higher-priority job released before `f` is complete at `f`
  have hdone : ∀ l : Fin n, l < i → ∀ m : ℕ, ω.a (l, m) < f → (τ l).C ≤ R (l, m) f := by
    intro l hl m hlm
    by_contra hc
    rw [not_le] at hc
    have hge : t₀ ≤ ω.a (l, m) := by
      change t₀ ≤ t₀ + m * (τ l).T
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (τ l).T_pos.le
      linarith
    have hb := hR.busy hi (l, m) (h0.trans hge) hlm (fun x hx =>
      ⟨(l, m), le_rfl, hx.1.le, (hV.mono _ hx.2.le).trans_lt hc⟩)
    set Q := (ω.arr f).filter (fun k => fpKey k ≤ fpKey ((l, m) : Job n)) with hQ
    have hnot : ((i, 0) : Job n) ∉ Q := by
      intro h
      rcases fp_le (Finset.mem_filter.1 h).2 with h | h
      · exact absurd h (not_lt.2 hl.le)
      · exact absurd h.1 hl.ne'
    have hcap := hV.capacity (insert (i, 0) Q) (ω.a (l, m)) f (h0.trans hge) hlm.le
    rw [Finset.sum_insert hnot] at hcap
    have := hbefore (ω.a (l, m)) ⟨hge, hlm⟩
    linarith
  set x := f - t₀ with hx
  refine ⟨x, ⟨by rw [hx]; linarith, by rw [hx]; linarith [hf1.2]⟩, ?_⟩
  have htx : t₀ + x = f := by rw [hx]; ring
  rw [htx]
  set F : Finset (Job n) := (Finset.univ.filter (fun l => l < i)).sigma
    (fun l => Finset.range ⌈x / (τ l).T⌉₊) |>.map
    ⟨fun p : (_ : Fin n) × ℕ => (p.1, p.2), by
      rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl⟩ with hF
  have hnF : ((i, 0) : Job n) ∉ F := by
    intro h
    rw [hF, Finset.mem_map] at h
    obtain ⟨⟨l, m⟩, hp, hpe⟩ := h
    change (l, m) = (i, 0) at hpe
    rw [Prod.mk.injEq] at hpe
    have := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).1).2
    exact absurd hpe.1 this.ne
  have hcap := hV.capacity (insert (i, 0) F) t₀ f h0 hft.le
  refine le_trans ?_ hcap
  rw [Finset.sum_insert hnF, hV.before (i, 0) t₀ haj.ge, sub_zero]
  unfold rbf
  refine add_le_add hf2 ?_
  rw [hF, Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl : l < i := (Finset.mem_filter.1 hl).2
  rw [← nsmul_eq_mul, ← Finset.card_range ⌈x / (τ l).T⌉₊, ← Finset.sum_const, Finset.card_range]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk : (k : ℝ) < x / (τ l).T := Nat.lt_ceil.1 (Finset.mem_range.1 hk)
  rw [lt_div_iff₀ (τ l).T_pos] at hk
  have ha : ω.a (l, k) = t₀ + k * (τ l).T := rfl
  have hge : t₀ ≤ ω.a (l, k) := by
    rw [ha]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (τ l).T_pos.le
    linarith
  change (τ l).C ≤ R (l, k) f - R (l, k) t₀
  rw [hV.before (l, k) t₀ hge, sub_zero]
  exact hdone l hl k (by rw [ha]; linarith)

/-- **FP sufficiency** (constrained deadlines `D_i ≤ T_i`): a constant speed `c` works as soon as
for each task some `x ≤ D_i` has `rbf_i(x) ≤ c x`. -/
theorem fp_suff (hDT : ∀ i, (τ i).D ≤ (τ i).T) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ i, ∃ x ∈ Ioc 0 (τ i).D, rbf τ i x ≤ c * x) :
    Schedulable (FP (τ := τ)) (fun _ => c) := by
  classical
  intro ω
  refine ⟨⟨_, exists_schedule ω (fun _ => c) fp_wf (fun _ => hc0) (const_int c) fp_inj⟩, ?_⟩
  intro R hR j
  obtain ⟨i, m⟩ := j
  by_contra hmiss
  rw [not_le] at hmiss
  have hV := hR.toValid
  obtain ⟨x, hx, hxc⟩ := hc i
  have hdd : ω.d (i, m) = ω.a (i, m) + (τ i).D := rfl
  have hD := (τ i).D_pos
  set d := ω.d (i, m) with hd
  set Q := (ω.arr d).filter (fun k => fpKey k ≤ fpKey ((i, m) : Job n)) with hQ
  have hjQ : ((i, m) : Job n) ∈ Q := Finset.mem_filter.2 ⟨by simp; linarith, le_rfl⟩
  obtain ⟨u, hu, hq, hmax⟩ := exists_quiet hV (const_int c) Q (ω.a_pos (i, m))
  set y := u + x with hy
  have huy : u < y := by rw [hy]; linarith [hx.1]
  have hyd : y ≤ d := by rw [hy, hdd]; linarith [hx.2, hu.2]
  have hb := hR.busy (const_int c) (i, m) hu.1 huy (by
    intro z hz
    rcases le_or_gt z (ω.a (i, m)) with hza | hza
    · by_contra hno
      push Not at hno
      refine absurd (hmax z ⟨hu.1.trans hz.1.le, hza⟩ fun k hk => ?_) (not_le.2 hz.1)
      rcases le_or_gt z (ω.a k) with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        by_contra hlt
        exact hno k (Finset.mem_filter.1 hk).2 ⟨h.le, not_le.1 hlt⟩
    · exact ⟨(i, m), le_rfl, hza.le, (hV.mono _ (hz.2.le.trans hyd)).trans_lt hmiss⟩)
  set P := (ω.arr y).filter (fun k => fpKey k ≤ fpKey ((i, m) : Job n)) with hP
  have hPQ : ∀ k ∈ P, k ∈ Q := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    rw [Arrivals.mem_arr] at h1
    exact Finset.mem_filter.2 ⟨by rw [Arrivals.mem_arr]; linarith, h2⟩
  rw [W_const, W_const] at hb
  have h1 : ∑ k ∈ P, (R k y - R k u) ≤ ∑ k ∈ P.filter (fun k => u ≤ ω.a k), R k y := by
    rw [Finset.sum_filter (s := P)]
    refine Finset.sum_le_sum fun k hk => ?_
    split_ifs with h
    · linarith [hV.nonneg k u]
    · rcases hq k (hPQ k hk) with h' | h'
      · exact absurd h' h
      · linarith [hV.le_e k y]
  have h3 : ∑ k ∈ P.filter (fun k => u ≤ ω.a k), ω.e k ≤ rbf τ i x := by
    have hcount : ∑ k ∈ P.filter (fun k => u ≤ ω.a k), ω.e k
        ≤ ∑ l, ((if l < i then ⌈x / (τ l).T⌉₊ else if l = i then 1 else 0 : ℕ) : ℝ) * (τ l).C := by
      refine sum_le_count _ _ _ ω.e_le ?_
      intro l k k' hk hk' hkk
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      obtain ⟨hk1', hk2'⟩ := Finset.mem_filter.1 hk'
      have hay : ω.a (l, k') < y := by simpa using (Finset.mem_filter.1 hk1').1
      have hsep := ω.sep' l k (k' - k)
      rw [Nat.add_sub_cancel' hkk, Nat.cast_sub hkk] at hsep
      have hT := (τ l).T_pos
      have hdiff : ((k' : ℝ) - k) * (τ l).T < x := by
        have : y - u = x := by rw [hy]; ring
        linarith
      rcases fp_le (Finset.mem_filter.1 hk1').2 with h | h
      · have h : l < i := h
        rw [ite_eq_left h]
        have : k' - k < ⌈x / (τ l).T⌉₊ := by
          rw [Nat.lt_ceil, Nat.cast_sub hkk, lt_div_iff₀ hT]
          exact hdiff
        omega
      · have h : l = i := h.1
        rw [ite_eq_right (by rw [h]; exact lt_irrefl _), ite_eq_left h]
        subst h
        have hlt : ((k' : ℝ) - k) < 1 := by
          by_contra hc'
          rw [not_lt] at hc'
          have := mul_le_mul_of_nonneg_right hc' hT.le
          linarith [hx.2, hDT l]
        have : k' - k < 1 := by
          rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub hkk]; simpa using hlt
        omega
    refine hcount.trans (le_of_eq ?_)
    unfold rbf
    have e : ∀ l, ((if l < i then ⌈x / (τ l).T⌉₊ else if l = i then 1 else 0 : ℕ) : ℝ) * (τ l).C
        = (if l < i then (⌈x / (τ l).T⌉₊ : ℝ) * (τ l).C else 0)
          + (if l = i then (τ l).C else 0) := by
      intro l
      by_cases h1 : l < i
      · simp [h1, h1.ne]
      · by_cases h2 : l = i
        · subst h2; simp
        · simp [h1, h2]
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, ← Finset.sum_filter]
    simp [add_comm]
  have hcy : c * y - c * u = c * x := by rw [hy]; ring
  -- everything released before `y` is complete at `y`
  have hall : ∀ k ∈ P.filter (fun k => u ≤ ω.a k), ω.e k ≤ R k y := by
    intro k hk
    by_contra hlt
    have h2 : ∑ k ∈ P.filter (fun k => u ≤ ω.a k), R k y
        < ∑ k ∈ P.filter (fun k => u ≤ ω.a k), ω.e k :=
      Finset.sum_lt_sum (fun k _ => hV.le_e k _) ⟨k, hk, not_le.1 hlt⟩
    linarith
  rcases le_or_gt y (ω.a (i, m)) with hya | hya
  · refine absurd (hmax y ⟨hu.1.trans huy.le, hya⟩ fun k hk => ?_) (not_le.2 huy)
    rcases le_or_gt y (ω.a k) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have hkP : k ∈ P := Finset.mem_filter.2 ⟨by simpa using h, (Finset.mem_filter.1 hk).2⟩
      by_cases huk : u ≤ ω.a k
      · exact hall k (Finset.mem_filter.2 ⟨hkP, huk⟩)
      · rcases hq k hk with h' | h'
        · exact absurd h' huk
        · exact h'.trans (hV.mono k huy.le)
  · have hjP : ((i, m) : Job n) ∈ P := Finset.mem_filter.2 ⟨by simpa using hya, le_rfl⟩
    have := hall _ (Finset.mem_filter.2 ⟨hjP, hu.2⟩)
    exact absurd (this.trans (hV.mono _ hyd)) (not_le.2 hmiss)

/-! ## 7. Power and temperature model (source, Section 2.2) -/

/-- Constants of equations (2)-(9): `h s^γ + δ Θ + ρ` is the power, and
`Θ' = α s^γ - β Θ + σ` the cooling law. -/
structure Chip where
  γ : ℝ
  h : ℝ
  δ : ℝ
  ρ : ℝ
  α : ℝ
  β : ℝ
  σ : ℝ
  γ_ge : 1 ≤ γ
  h_pos : 0 < h
  δ_nonneg : 0 ≤ δ
  α_pos : 0 < α
  β_pos : 0 < β

namespace Chip
variable (c : Chip)

/-- Adjusted temperature, equation (9) with `t₀ = 0`. -/
def theta (θ0 : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..t, s x ^ c.γ * Real.exp (-c.β * (t - x))) + θ0 * Real.exp (-c.β * t)

/-- Absolute temperature, inverting equation (7): `θ = Θ/α - σ/(αβ)`. -/
def Temp (θ0 : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ := c.α * c.theta θ0 s t + c.σ / c.β

/-- Power, equation (4). -/
def power (θ0 : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ := c.h * s t ^ c.γ + c.δ * c.Temp θ0 s t + c.ρ

/-- Energy over `[0,T]` (source, below equation (4)). -/
def energy (θ0 : ℝ) (s : ℝ → ℝ) (T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, c.power θ0 s t

/-- Limiting temperature and long-run power at constant speed `v`. -/
def tempLim (v : ℝ) : ℝ := c.α * (v ^ c.γ / c.β) + c.σ / c.β
def powLim (v : ℝ) : ℝ := c.h * v ^ c.γ + c.δ * c.tempLim v + c.ρ

/-- Sanity check: equation (1), `P = C_ef V² s`, forces `γ ≥ 1` whenever the voltage needed does not
decrease with speed, so `γ_ge` is implied by the source's model rather than an extra assumption. -/
theorem gamma_ge_one {h γ Cef : ℝ} (hh : 0 < h) (hC : 0 < Cef) (V : ℝ → ℝ)
    (hV0 : ∀ s, 0 < s → 0 ≤ V s) (hV : ∀ s s', 0 < s → s ≤ s' → V s ≤ V s')
    (hP : ∀ s, 0 < s → Cef * V s ^ 2 * s = h * s ^ γ) : 1 ≤ γ := by
  have h1 := hP 1 one_pos
  have h2 := hP 2 two_pos
  rw [Real.one_rpow] at h1
  have h3 : V 1 ^ 2 ≤ V 2 ^ 2 := pow_le_pow_left₀ (hV0 1 one_pos) (hV 1 2 one_pos (by norm_num)) 2
  have h4 : Cef * V 1 ^ 2 ≤ Cef * V 2 ^ 2 := mul_le_mul_of_nonneg_left h3 hC.le
  have h5 : h * (2 : ℝ) ^ (1 : ℝ) ≤ h * (2 : ℝ) ^ γ := by rw [Real.rpow_one]; linarith
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 (le_of_mul_le_mul_left h5 hh)

variable {c} {θ0 : ℝ} {s : ℝ → ℝ}

lemma theta_eq (s : ℝ → ℝ) (t : ℝ) : c.theta θ0 s t = Real.exp (-c.β * t) *
    (θ0 + ∫ x in (0 : ℝ)..t, s x ^ c.γ * Real.exp (c.β * x)) := by
  unfold theta
  rw [mul_add, ← intervalIntegral.integral_const_mul, mul_comm (Real.exp _) θ0, add_comm]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2; ring

lemma G_int (hs : Speed c.γ s) (a b : ℝ) :
    IntervalIntegrable (fun x => s x ^ c.γ * Real.exp (c.β * x)) volume a b :=
  (hs.intp a b).mul_continuousOn (by fun_prop)

lemma theta_cont (hs : Speed c.γ s) : Continuous (c.theta θ0 s) := by
  have e : c.theta θ0 s = fun t => Real.exp (-c.β * t) *
      (θ0 + ∫ x in (0 : ℝ)..t, s x ^ c.γ * Real.exp (c.β * x)) := funext fun t => theta_eq s t
  rw [e]
  have := intervalIntegral.continuous_primitive (G_int hs) 0
  fun_prop

/-- Integrated heat balance: `β ∫₀ᵀ θ = ∫₀ᵀ s^γ + θ(0) - θ(T)`. -/
lemma heat_balance (hs : Speed c.γ s) {T : ℝ} (_hT : 0 ≤ T) :
    c.β * ∫ t in (0 : ℝ)..T, c.theta θ0 s t
      = (∫ t in (0 : ℝ)..T, s t ^ c.γ) + θ0 - c.theta θ0 s T := by
  set p := fun x => s x ^ c.γ * Real.exp (c.β * x) with hp
  set g : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, p x with hg
  set f : ℝ → ℝ := fun t => Real.exp (-c.β * t) with hf
  have hfac : AbsolutelyContinuousOnInterval f 0 T := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    exact (by fun_prop : ContDiff ℝ 1 f).contDiffOn
  have hgac : AbsolutelyContinuousOnInterval g 0 T :=
    (G_int hs 0 T).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hibp := hfac.integral_mul_deriv_eq_deriv_mul hgac
  have hfd : ∀ x, deriv f x = -c.β * f x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -c.β * t) (-c.β) x := by
      simpa using (hasDerivAt_id x).const_mul (-c.β)
    have := h1.exp
    rw [this.deriv]; ring
  have e1 : ∫ x in (0 : ℝ)..T, f x * deriv g x = ∫ x in (0 : ℝ)..T, s x ^ c.γ := by
    refine intervalIntegral.integral_congr_ae ?_
    have := (G_int hs 0 T).ae_hasDerivAt_integral
    filter_upwards [this] with x hx hxm
    have h2 := (hx (uIoc_subset_uIcc hxm) 0 (by simp)).deriv
    rw [show deriv g x = p x from h2, hp, hf]
    simp only
    rw [mul_left_comm, ← Real.exp_add]
    simp
  have e2 : ∫ x in (0 : ℝ)..T, deriv f x * g x = -c.β * ∫ x in (0 : ℝ)..T, f x * g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hfd]; ring
  have hgc : Continuous g := intervalIntegral.continuous_primitive (G_int hs) 0
  have hfc : Continuous f := by fun_prop
  have e3 : ∫ t in (0 : ℝ)..T, c.theta θ0 s t
      = (∫ t in (0 : ℝ)..T, f t * θ0) + ∫ t in (0 : ℝ)..T, f t * g t := by
    rw [← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [theta_eq, hf, hg, hp]; ring
    · exact (hfc.mul continuous_const).intervalIntegrable _ _
    · exact (hfc.mul hgc).intervalIntegrable _ _
  have e4 : c.β * ∫ t in (0 : ℝ)..T, f t * θ0 = θ0 - θ0 * f T := by
    have hder : ∀ x ∈ uIcc 0 T, HasDerivAt (fun t => -(f t * θ0)) (c.β * (f x * θ0)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -c.β * t) (-c.β) x := by
        simpa using (hasDerivAt_id x).const_mul (-c.β)
      refine ((h1.exp.mul_const θ0).neg).congr_deriv ?_
      simp only [hf]; ring
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [hf, mul_zero, Real.exp_zero]; ring
  have e5 : c.theta θ0 s T = f T * θ0 + f T * g T := by rw [theta_eq]; simp only [hf, hg, hp]; ring
  have e6 : g 0 = 0 := by simp [hg]
  rw [e1, e2, e6] at hibp
  rw [e3, mul_add, e4, e5]
  linarith

/-- Tangent-line (Jensen) bound for `x ↦ x^γ`. -/
lemma tangent {γ v x : ℝ} (hγ : 1 ≤ γ) (hv : 0 < v) (hx : 0 ≤ x) :
    v ^ γ * (1 - γ) + v ^ γ * γ / v * x ≤ x ^ γ := by
  have h := one_add_mul_self_le_rpow_one_add (s := x / v - 1) (p := γ)
    (by have := div_nonneg hx hv.le; linarith) hγ
  have e : 1 + (x / v - 1) = x / v := by ring
  rw [e, Real.div_rpow hx hv.le, le_div_iff₀ (Real.rpow_pos_of_pos hv _)] at h
  calc v ^ γ * (1 - γ) + v ^ γ * γ / v * x = (1 + γ * (x / v - 1)) * v ^ γ := by ring
    _ ≤ _ := h

/-- A long-run speed requirement forces a long-run dynamic-power requirement. -/
lemma dyn_lower (hs : Speed c.γ s) {v B : ℝ} (hv : 0 < v)
    (hW : ∀ T, 0 ≤ T → v * (T - B) ≤ W s T) {T : ℝ} (hT : 0 ≤ T) :
    v ^ c.γ * (T - c.γ * B) ≤ ∫ t in (0 : ℝ)..T, s t ^ c.γ := by
  have h1 : ∫ t in (0 : ℝ)..T, (v ^ c.γ * (1 - c.γ) + v ^ c.γ * c.γ / v * s t)
      ≤ ∫ t in (0 : ℝ)..T, s t ^ c.γ :=
    intervalIntegral.integral_mono_on hT
      (intervalIntegrable_const.add ((hs.int 0 T).const_mul _)) (hs.intp 0 T)
      fun x _ => tangent c.γ_ge hv (hs.nonneg x)
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hs.int 0 T).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
    smul_eq_mul] at h1
  have h2 := hW T hT
  have hvp : 0 < v ^ c.γ := Real.rpow_pos_of_pos hv _
  have hγ : 0 < c.γ := lt_of_lt_of_le one_pos c.γ_ge
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg (mul_pos hvp hγ).le hv.le)
  change v ^ c.γ * c.γ / v * (v * (T - B)) ≤ v ^ c.γ * c.γ / v * (∫ x in (0 : ℝ)..T, s x) at h3
  have e : v ^ c.γ * c.γ / v * (v * (T - B)) = v ^ c.γ * c.γ * (T - B) := by field_simp
  rw [e] at h3
  linarith

/-- `s` delivers long-run speed at least every `v < S`. -/
def Rate (s : ℝ → ℝ) (S : ℝ) : Prop := ∀ v, v < S → ∃ B, ∀ T, 0 ≤ T → v * (T - B) ≤ W s T

/-- **Peak temperature lower bound.** -/
lemma theta_lower (hs : Speed c.γ s) {S : ℝ} (hS : 0 ≤ S) (hr : Rate s S) {M : ℝ}
    (hM : ∀ t, 0 ≤ t → c.theta θ0 s t ≤ M) : S ^ c.γ / c.β ≤ M := by
  have hβ := c.β_pos
  have hγ : 0 < c.γ := lt_of_lt_of_le one_pos c.γ_ge
  have gen : ∀ q K : ℝ, (∀ T, 0 ≤ T → q * T - K ≤ ∫ t in (0 : ℝ)..T, s t ^ c.γ) → q ≤ c.β * M := by
    intro q K hq
    by_contra hc
    rw [not_le] at hc
    set T := max 0 ((K + M - θ0) / (q - c.β * M) + 1) with hTd
    have hT0 : 0 ≤ T := le_max_left _ _
    have hT1 : (K + M - θ0) / (q - c.β * M) < T := by
      have := le_max_right 0 ((K + M - θ0) / (q - c.β * M) + 1)
      linarith
    rw [div_lt_iff₀ (by linarith)] at hT1
    have h1 := heat_balance (θ0 := θ0) hs hT0
    have h2 : ∫ t in (0 : ℝ)..T, c.theta θ0 s t ≤ ∫ _ in (0 : ℝ)..T, M :=
      intervalIntegral.integral_mono_on hT0 ((theta_cont hs).intervalIntegrable _ _)
        intervalIntegrable_const fun x hx => hM x hx.1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
    have h4 := hq T hT0
    have h5 := hM T hT0
    nlinarith
  rw [div_le_iff₀ hβ, mul_comm]
  have hM0 : 0 ≤ c.β * M := gen 0 0 fun T hT => by
    rw [zero_mul, sub_zero]
    exact intervalIntegral.integral_nonneg hT fun x _ => Real.rpow_nonneg (hs.nonneg x) _
  have hv : ∀ v, 0 < v → v < S → v ^ c.γ ≤ c.β * M := by
    intro v hv0 hvS
    obtain ⟨B, hB⟩ := hr v hvS
    refine gen _ (v ^ c.γ * (c.γ * B)) fun T hT => ?_
    have := dyn_lower hs hv0 hB hT
    linarith
  have hle : S ≤ (c.β * M) ^ (1 / c.γ) := by
    refine le_of_forall_lt fun v hvS => ?_
    obtain ⟨w, hw1, hw2⟩ := exists_between hvS
    rcases le_or_gt w 0 with h | h
    · exact (hw1.trans_le h).trans_le (Real.rpow_nonneg hM0 _)
    · refine hw1.trans_le ?_
      have := Real.rpow_le_rpow (Real.rpow_nonneg h.le _) (hv w h hw2)
        (by positivity : 0 ≤ 1 / c.γ)
      rwa [← Real.rpow_mul h.le, mul_one_div_cancel hγ.ne', Real.rpow_one] at this
  have := Real.rpow_le_rpow hS hle hγ.le
  rwa [← Real.rpow_mul hM0, one_div_mul_cancel hγ.ne', Real.rpow_one] at this

/-- Adjusted temperature at constant speed. -/
lemma theta_const (v t : ℝ) : c.theta θ0 (fun _ => v) t
    = v ^ c.γ / c.β + (θ0 - v ^ c.γ / c.β) * Real.exp (-c.β * t) := by
  have hβ := c.β_pos.ne'
  rw [theta_eq]
  have hder : ∀ x ∈ uIcc 0 t, HasDerivAt (fun x => v ^ c.γ / c.β * Real.exp (c.β * x))
      (v ^ c.γ * Real.exp (c.β * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => c.β * t) c.β x := by
      simpa using (hasDerivAt_id x).const_mul c.β
    refine (h1.exp.const_mul (v ^ c.γ / c.β)).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (by apply Continuous.intervalIntegrable; fun_prop), mul_zero, Real.exp_zero, mul_add, mul_sub]
  have e : Real.exp (-c.β * t) * (v ^ c.γ / c.β * Real.exp (c.β * t)) = v ^ c.γ / c.β := by
    rw [mul_left_comm, ← Real.exp_add]; simp
  rw [e]; ring

lemma speed_const {v : ℝ} (hv : 0 ≤ v) (γ : ℝ) : Speed γ (fun _ : ℝ => v) :=
  ⟨fun _ => hv, fun _ _ => intervalIntegrable_const, fun _ _ => intervalIntegrable_const⟩

lemma theta_const_le {v t : ℝ} (ht : 0 ≤ t) :
    c.theta θ0 (fun _ => v) t ≤ max θ0 (v ^ c.γ / c.β) := by
  rw [theta_const]
  have h1 : Real.exp (-c.β * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [c.β_pos]
  have h2 := Real.exp_pos (-c.β * t)
  have h3 := le_max_left θ0 (v ^ c.γ / c.β)
  have h4 := le_max_right θ0 (v ^ c.γ / c.β)
  nlinarith

lemma energy_eq (hs : Speed c.γ s) {T : ℝ} (hT : 0 ≤ T) : c.energy θ0 s T
    = (c.h + c.δ * c.α / c.β) * (∫ t in (0 : ℝ)..T, s t ^ c.γ)
      + c.δ * c.α / c.β * (θ0 - c.theta θ0 s T) + (c.δ * (c.σ / c.β) + c.ρ) * T := by
  have hb := heat_balance (θ0 := θ0) hs hT
  have hβ := c.β_pos
  have hI : IntervalIntegrable (c.theta θ0 s) volume 0 T :=
    (theta_cont hs).intervalIntegrable _ _
  have e : ∀ t, c.power θ0 s t = c.h * s t ^ c.γ + (c.δ * c.α * c.theta θ0 s t
      + (c.δ * (c.σ / c.β) + c.ρ)) := by
    intro t; unfold power Temp; ring
  unfold energy
  simp_rw [e]
  rw [intervalIntegral.integral_add ((hs.intp 0 T).const_mul _)
      ((hI.const_mul _).add intervalIntegrable_const),
    intervalIntegral.integral_add (hI.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have : ∫ t in (0 : ℝ)..T, c.theta θ0 s t
      = ((∫ t in (0 : ℝ)..T, s t ^ c.γ) + θ0 - c.theta θ0 s T) / c.β := by
    rw [eq_div_iff hβ.ne', ← hb]; ring
  rw [this]
  field_simp
  ring

/-- **Long-run energy lower bound** for any speed function whose temperature stays bounded. -/
lemma energy_lower (hs : Speed c.γ s) {S : ℝ} (hS : 0 ≤ S) (hr : Rate s S) {M : ℝ}
    (hM : ∀ t, 0 ≤ t → c.theta θ0 s t ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, c.powLim S - ε ≤ c.energy θ0 s T / T := by
  have hβ := c.β_pos
  have hγ : 0 < c.γ := lt_of_lt_of_le one_pos c.γ_ge
  set A := c.h + c.δ * c.α / c.β with hA
  have hA0 : 0 < A := by
    have h1 := c.h_pos
    have h2 := c.δ_nonneg
    have h3 := c.α_pos
    have : 0 ≤ c.δ * c.α / c.β := by positivity
    rw [hA]; linarith
  -- dynamic power, up to an arbitrarily small loss and a bounded term
  have hdyn : ∃ q K : ℝ, S ^ c.γ - ε / (2 * A) ≤ q ∧
      ∀ T, 0 ≤ T → q * T - K ≤ ∫ t in (0 : ℝ)..T, s t ^ c.γ := by
    rcases eq_or_lt_of_le hS with h | h
    · refine ⟨0, 0, ?_, fun T hT => ?_⟩
      · rw [← h, Real.zero_rpow hγ.ne']
        have : 0 < ε / (2 * A) := by positivity
        linarith
      · rw [zero_mul, sub_zero]
        exact intervalIntegral.integral_nonneg hT fun x _ => Real.rpow_nonneg (hs.nonneg x) _
    · have hcont : Tendsto (fun v : ℝ => v ^ c.γ) (𝓝[<] S) (𝓝 (S ^ c.γ)) :=
        ((Real.continuous_rpow_const hγ.le).tendsto S).mono_left nhdsWithin_le_nhds
      have h1 : ∀ᶠ v in 𝓝[<] S, S ^ c.γ - ε / (2 * A) < v ^ c.γ :=
        hcont.eventually (lt_mem_nhds (by
          have : 0 < ε / (2 * A) := by positivity
          linarith))
      have h2 : ∀ᶠ v in 𝓝[<] S, v ∈ Ioo 0 S := Ioo_mem_nhdsLT h
      obtain ⟨v, hv1, hv2⟩ := (h1.and h2).exists
      obtain ⟨B, hB⟩ := hr v hv2.2
      refine ⟨v ^ c.γ, v ^ c.γ * (c.γ * B), hv1.le, fun T hT => ?_⟩
      have := dyn_lower hs hv2.1 hB hT
      linarith
  obtain ⟨q, K, hq, hdyn⟩ := hdyn
  have hδα : 0 ≤ c.δ * c.α / c.β := by
    have := c.δ_nonneg; have := c.α_pos; positivity
  set K' := A * K + c.δ * c.α / c.β * (M - θ0) with hK'
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * K' / ε)] with T hT0 hT1
  rw [le_div_iff₀ hT0, energy_eq hs hT0.le, ← hA]
  have h1 := mul_le_mul_of_nonneg_left (hdyn T hT0.le) hA0.le
  have h2 := mul_le_mul_of_nonneg_left (hM T hT0.le) hδα
  have h3 : A * (S ^ c.γ - ε / (2 * A)) * T ≤ A * q * T := by gcongr
  have h4 : A * (S ^ c.γ - ε / (2 * A)) = A * S ^ c.γ - ε / 2 := by field_simp
  rw [h4] at h3
  rw [div_le_iff₀ hε] at hT1
  have h5 : c.powLim S = A * S ^ c.γ + (c.δ * (c.σ / c.β) + c.ρ) := by
    unfold powLim tempLim; rw [hA]; ring
  rw [h5]
  nlinarith

/-- Long-run power of a constant speed. -/
lemma energy_const {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun T => c.energy θ0 (fun _ => v) T / T) atTop (𝓝 (c.powLim v)) := by
  have hβ := c.β_pos
  set b := v ^ c.γ / c.β with hb
  have e : ∀ᶠ T : ℝ in atTop, c.powLim v
      + c.δ * c.α / c.β * (θ0 - b) * (1 - Real.exp (-c.β * T)) / T
      = c.energy θ0 (fun _ => v) T / T := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [energy_eq (speed_const hv _) hT.le, theta_const, ← hb]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    unfold powLim tempLim
    rw [← hb]
    have hvb : v ^ c.γ = b * c.β := by rw [hb]; field_simp
    rw [hvb]
    field_simp
    ring
  refine Tendsto.congr' e ?_
  have h0 : Tendsto (fun T : ℝ =>
      c.δ * c.α / c.β * (θ0 - b) * (1 - Real.exp (-c.β * T)) / T) atTop (𝓝 0) := by
    have hexp : Tendsto (fun T : ℝ => Real.exp (-c.β * T)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_id.const_mul_atTop_of_neg (by linarith)
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul
      (c.δ * c.α / c.β * (θ0 - b))
    exact h1.div_atTop tendsto_id
  simpa using h0.const_add (c.powLim v)

end Chip

/-! ## 8. Problems 1 and 2 -/

/-- Peak (supremum over time) system temperature, as an extended real. -/
def Chip.peak (c : Chip) (θ0 : ℝ) (s : ℝ → ℝ) : EReal :=
  ⨆ t : {t : ℝ // 0 ≤ t}, ((c.Temp θ0 s t : ℝ) : EReal)

/-- `s` is a solution of Problem 1 for `(τ, A)`. -/
def SolvesProblem1 {n : ℕ} {τ : Fin n → Task} (A : Alg τ) (c : Chip) (θ0 : ℝ)
    (s : ℝ → ℝ) : Prop :=
  Speed c.γ s ∧ Schedulable A s ∧
    ∀ s', Speed c.γ s' → Schedulable A s' → c.peak θ0 s ≤ c.peak θ0 s'

/-- The constraints of Problem 2. -/
def Feasible2 {n : ℕ} {τ : Fin n → Task} (A : Alg τ) (c : Chip) (θ0 Tthresh : ℝ)
    (s : ℝ → ℝ) : Prop :=
  Speed c.γ s ∧ Schedulable A s ∧ ∀ t, 0 ≤ t → c.Temp θ0 s t ≤ Tthresh

/-- `s` is a solution of Problem 2: feasible, and of least long-run energy consumption, in the strong
sense that its average power converges and no feasible speed function has smaller lower limit. -/
def SolvesProblem2 {n : ℕ} {τ : Fin n → Task} (A : Alg τ) (c : Chip) (θ0 Tthresh : ℝ)
    (s : ℝ → ℝ) : Prop :=
  Feasible2 A c θ0 Tthresh s ∧ ∃ P, Tendsto (fun T => c.energy θ0 s T / T) atTop (𝓝 P) ∧
    ∀ s', Feasible2 A c θ0 Tthresh s' → ∀ ε > 0, ∀ᶠ T in atTop, P - ε ≤ c.energy θ0 s' T / T

section abstract
variable {n : ℕ} {τ : Fin n → Task} {A : Alg τ} {S : ℝ} (hS0 : 0 ≤ S)
  (hS : Schedulable A (fun _ => S))
  (hnec : ∀ s, (∀ t, 0 ≤ s t) → (∀ a b, IntervalIntegrable s volume a b) → Schedulable A s →
    Chip.Rate s S)
  (c : Chip) (θ0 : ℝ)
include hnec hS0

lemma peak_lower {s : ℝ → ℝ} (hs : Speed c.γ s) (hA : Schedulable A s) {M : ℝ}
    (hM : ∀ t, 0 ≤ t → c.Temp θ0 s t ≤ M) : max (c.Temp θ0 s 0) (c.tempLim S) ≤ M := by
  refine max_le (hM 0 le_rfl) ?_
  have hα := c.α_pos
  have h1 : ∀ t, 0 ≤ t → c.theta θ0 s t ≤ (M - c.σ / c.β) / c.α := by
    intro t ht
    have := hM t ht
    unfold Chip.Temp at this
    rw [le_div_iff₀ hα]; linarith
  have h2 := Chip.theta_lower hs hS0 (hnec s hs.nonneg hs.int hA) h1
  rw [le_div_iff₀ hα] at h2
  unfold Chip.tempLim
  linarith

lemma Temp_zero (s : ℝ → ℝ) : c.Temp θ0 s 0 = c.α * θ0 + c.σ / c.β := by
  unfold Chip.Temp Chip.theta; simp

lemma Temp_const_le {t : ℝ} (ht : 0 ≤ t) :
    c.Temp θ0 (fun _ => S) t ≤ max (c.α * θ0 + c.σ / c.β) (c.tempLim S) := by
  have h := Chip.theta_const_le (c := c) (θ0 := θ0) (v := S) ht
  have h2 := mul_le_mul_of_nonneg_left h c.α_pos.le
  rw [mul_max_of_nonneg _ _ c.α_pos.le] at h2
  unfold Chip.Temp Chip.tempLim
  rw [max_add_add_right]
  linarith

include hS

theorem problem1 : SolvesProblem1 A c θ0 (fun _ => S) ∧
    c.peak θ0 (fun _ => S) = ((max (c.α * θ0 + c.σ / c.β) (c.tempLim S) : ℝ) : EReal) := by
  have hlow : ∀ s', Speed c.γ s' → Schedulable A s' →
      ((max (c.α * θ0 + c.σ / c.β) (c.tempLim S) : ℝ) : EReal) ≤ c.peak θ0 s' := by
    intro s' h1 h2
    have hb : ∀ t : {t : ℝ // 0 ≤ t}, ((c.Temp θ0 s' t : ℝ) : EReal) ≤ c.peak θ0 s' :=
      fun t => le_iSup (fun t : {t : ℝ // 0 ≤ t} => ((c.Temp θ0 s' t : ℝ) : EReal)) t
    induction hP : c.peak θ0 s' with
    | bot =>
      have := hb ⟨0, le_rfl⟩
      rw [hP, le_bot_iff] at this
      exact absurd this (EReal.coe_ne_bot _)
    | top => exact le_top
    | coe M =>
      rw [EReal.coe_le_coe_iff, ← Temp_zero hS0 hnec c θ0 s']
      refine peak_lower hS0 hnec c θ0 h1 h2 fun t ht => ?_
      have := hb ⟨t, ht⟩
      rw [hP, EReal.coe_le_coe_iff] at this
      exact this
  have hup : c.peak θ0 (fun _ => S)
      ≤ ((max (c.α * θ0 + c.σ / c.β) (c.tempLim S) : ℝ) : EReal) :=
    iSup_le fun t => EReal.coe_le_coe_iff.2 (Temp_const_le hS0 hnec c θ0 t.2)
  have hsp := Chip.speed_const hS0 c.γ
  exact ⟨⟨hsp, hS, fun s' h1 h2 => hup.trans (hlow s' h1 h2)⟩,
    le_antisymm hup (hlow _ hsp hS)⟩

theorem problem2 (Tthresh : ℝ) :
    ((∃ s, Feasible2 A c θ0 Tthresh s) ↔
      max (c.α * θ0 + c.σ / c.β) (c.tempLim S) ≤ Tthresh) ∧
    ((∃ s, Feasible2 A c θ0 Tthresh s) → SolvesProblem2 A c θ0 Tthresh (fun _ => S)) ∧
    Tendsto (fun T => c.energy θ0 (fun _ => S) T / T) atTop (𝓝 (c.powLim S)) := by
  have hfwd : (∃ s, Feasible2 A c θ0 Tthresh s) →
      max (c.α * θ0 + c.σ / c.β) (c.tempLim S) ≤ Tthresh := by
    rintro ⟨s, h1, h2, h3⟩
    rw [← Temp_zero hS0 hnec c θ0 s]
    exact peak_lower hS0 hnec c θ0 h1 h2 h3
  have hbwd : max (c.α * θ0 + c.σ / c.β) (c.tempLim S) ≤ Tthresh →
      Feasible2 A c θ0 Tthresh (fun _ => S) := fun h =>
    ⟨Chip.speed_const hS0 c.γ, hS, fun t ht => (Temp_const_le hS0 hnec c θ0 ht).trans h⟩
  refine ⟨⟨hfwd, fun h => ⟨_, hbwd h⟩⟩, fun h => ⟨hbwd (hfwd h), c.powLim S,
    Chip.energy_const hS0, ?_⟩, Chip.energy_const hS0⟩
  rintro s' ⟨h1, h2, h3⟩ ε hε
  have h4 : ∀ t, 0 ≤ t → c.theta θ0 s' t ≤ (Tthresh - c.σ / c.β) / c.α := by
    intro t ht
    have := h3 t ht
    unfold Chip.Temp at this
    rw [le_div_iff₀ c.α_pos]; linarith
  exact Chip.energy_lower h1 hS0 (hnec s' h1.nonneg h1.int h2) h4 hε

end abstract

/-! ## 9. EDF, fixed priority, arbitrary algorithms, adaptive policies -/

section final
variable {n : ℕ} {τ : Fin n → Task}

/-- Repeated-window argument: if from every instant some window of length `x ∈ (0,B]` receives
capacity at least `v x`, then `W(T) ≥ v (T-B)`. -/
lemma rate_of_windows {s : ℝ → ℝ} (hs0 : ∀ t, 0 ≤ s t)
    (hi : ∀ a b, IntervalIntegrable s volume a b) {v B : ℝ} (hv : 0 ≤ v)
    (h : ∀ t, 0 ≤ t → ∃ x ∈ Ioc 0 B, v * x ≤ W s (t + x) - W s t) {T : ℝ} (hT : 0 ≤ T) :
    v * (T - B) ≤ W s T := by
  have hWc := W_cont s hi
  have hcomp : IsCompact (Icc 0 T ∩ {z | v * z ≤ W s z}) :=
    isCompact_Icc.inter_right (isClosed_le (by fun_prop) hWc)
  have hW0 : W s 0 = 0 := by simp [W]
  have hne : (Icc 0 T ∩ {z | v * z ≤ W s z}).Nonempty :=
    ⟨0, ⟨le_rfl, hT⟩, by change v * 0 ≤ W s 0; rw [hW0, mul_zero]⟩
  obtain ⟨z, ⟨hz, hz2⟩, hmax⟩ := hcomp.exists_isGreatest hne
  have hz2 : v * z ≤ W s z := hz2
  obtain ⟨x, hx, hxw⟩ := h z hz.1
  have hlt : T < z + x := by
    by_contra hc
    rw [not_lt] at hc
    have : z + x ≤ z := hmax ⟨⟨by linarith [hz.1, hx.1], hc⟩, by
      change v * (z + x) ≤ W s (z + x); linarith⟩
    linarith [hx.1]
  have hmono := W_mono s hs0 hi hz.2
  have : v * (T - B) ≤ v * z := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hv
  linarith

/-- For **every** scheduling algorithm, schedulability forces long-run speed `sEDF`. -/
lemma rate_any {A : Alg τ} (hA : ∀ ω s R, A ω s R → Valid ω s R) {s : ℝ → ℝ}
    (hs0 : ∀ t, 0 ≤ s t) (hi : ∀ a b, IntervalIntegrable s volume a b) (hS : Schedulable A s) :
    Chip.Rate s (sEDF τ) := by
  intro v hv
  have hne : ((fun L => dbf τ L / L) '' Ioi (0 : ℝ)).Nonempty :=
    ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩
  obtain ⟨_, ⟨L, hL, rfl⟩, hvL⟩ := exists_lt_of_lt_csSup hne hv
  have hL : 0 < L := hL
  change v < dbf τ L / L at hvL
  have hnn : 0 ≤ dbf τ L / L := div_nonneg (dbf_nonneg L) hL.le
  have key : ∀ T, 0 ≤ T → dbf τ L / L * (T - L) ≤ W s T := fun T hT =>
    rate_of_windows hs0 hi hnn (fun t ht => by
      obtain ⟨⟨R, hR⟩, hall⟩ := hS (sync τ t ht)
      refine ⟨L, ⟨hL, le_rfl⟩, ?_⟩
      rw [div_mul_cancel₀ _ hL.ne']
      exact demand_le ht (hA _ _ _ hR) (hall R hR) hL.le) hT
  rcases le_or_gt 0 v with h | h
  · refine ⟨L, fun T hT => ?_⟩
    have hW : 0 ≤ W s T := intervalIntegral.integral_nonneg hT fun x _ => hs0 x
    rcases le_or_gt L T with h1 | h1
    · exact (mul_le_mul_of_nonneg_right hvL.le (by linarith)).trans (key T hT)
    · nlinarith
  · refine ⟨0, fun T hT => ?_⟩
    have hW : 0 ≤ W s T := intervalIntegral.integral_nonneg hT fun x _ => hs0 x
    nlinarith

/-- **Problem 1 for EDF** (arbitrary deadlines): the constant speed `sup_{L>0} dbf(L)/L` minimizes
peak temperature over all admissible EDF-schedulable speed functions. -/
theorem problem1_EDF (c : Chip) (θ0 : ℝ) :
    SolvesProblem1 (EDF (τ := τ)) c θ0 (fun _ => sEDF τ) ∧
    c.peak θ0 (fun _ => sEDF τ)
      = ((max (c.α * θ0 + c.σ / c.β) (c.tempLim (sEDF τ)) : ℝ) : EReal) :=
  problem1 sEDF_nonneg (edf_suff sEDF_nonneg fun _ hL => dbf_le_sEDF hL)
    (fun _ h1 h2 h3 => rate_any (fun _ _ _ h => h.toValid) h1 h2 h3) c θ0

/-- **Problem 2 for EDF.** -/
theorem problem2_EDF (c : Chip) (θ0 Tthresh : ℝ) :
    ((∃ s, Feasible2 (EDF (τ := τ)) c θ0 Tthresh s) ↔
      max (c.α * θ0 + c.σ / c.β) (c.tempLim (sEDF τ)) ≤ Tthresh) ∧
    ((∃ s, Feasible2 (EDF (τ := τ)) c θ0 Tthresh s) →
      SolvesProblem2 (EDF (τ := τ)) c θ0 Tthresh (fun _ => sEDF τ)) ∧
    Tendsto (fun T => c.energy θ0 (fun _ => sEDF τ) T / T) atTop (𝓝 (c.powLim (sEDF τ))) :=
  problem2 sEDF_nonneg (edf_suff sEDF_nonneg fun _ hL => dbf_le_sEDF hL)
    (fun _ h1 h2 h3 => rate_any (fun _ _ _ h => h.toValid) h1 h2 h3) c θ0 Tthresh

/-- No scheduling algorithm whatsoever admits a schedulable speed function with lower peak
temperature than EDF at its minimum constant speed. -/
theorem EDF_universally_optimal {A : Alg τ} (hA : ∀ ω s R, A ω s R → Valid ω s R) (c : Chip)
    (θ0 : ℝ) {s : ℝ → ℝ} (hs : Speed c.γ s) (hS : Schedulable A s) {M : ℝ}
    (hM : ∀ t, 0 ≤ t → c.Temp θ0 s t ≤ M) :
    max (c.α * θ0 + c.σ / c.β) (c.tempLim (sEDF τ)) ≤ M := by
  have h := peak_lower (A := A) sEDF_nonneg
    (fun _ h1 h2 h3 => rate_any hA h1 h2 h3) c θ0 hs hS hM
  have e : c.Temp θ0 s 0 = c.α * θ0 + c.σ / c.β := by unfold Chip.Temp Chip.theta; simp
  rwa [e] at h

lemma sTask_le_sFP (i : Fin n) : sTask τ i ≤ sFP τ :=
  le_ciSup (Set.finite_range (sTask τ)).bddAbove i

lemma sFP_nonneg : 0 ≤ sFP τ := Real.iSup_nonneg fun i => sTask_nonneg i

lemma rate_FP {s : ℝ → ℝ} (hs0 : ∀ t, 0 ≤ s t)
    (hi : ∀ a b, IntervalIntegrable s volume a b) (hS : Schedulable (FP (τ := τ)) s) :
    Chip.Rate s (sFP τ) := by
  intro v hv
  by_cases hv0 : 0 ≤ v
  · have hne : Nonempty (Fin n) := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      unfold sFP at hv
      rw [Real.iSup_of_isEmpty] at hv
      linarith
    obtain ⟨i, hi'⟩ := exists_lt_of_lt_ciSup hv
    refine ⟨(τ i).D, fun T hT => rate_of_windows hs0 hi hv0 (fun t ht => ?_) hT⟩
    obtain ⟨x, hx, hxr⟩ := fp_nec hi hS i ht
    refine ⟨x, hx, le_trans ?_ ((sTask_le hx).trans hxr)⟩
    exact mul_le_mul_of_nonneg_right hi'.le hx.1.le
  · refine ⟨0, fun T hT => ?_⟩
    have hW : 0 ≤ W s T := intervalIntegral.integral_nonneg hT fun x _ => hs0 x
    nlinarith

lemma FP_schedulable (hDT : ∀ i, (τ i).D ≤ (τ i).T) :
    Schedulable (FP (τ := τ)) (fun _ => sFP τ) :=
  fp_suff hDT sFP_nonneg fun i => by
    obtain ⟨x, hx, h⟩ := sTask_attained (τ := τ) i
    exact ⟨x, hx, h.trans (mul_le_mul_of_nonneg_right (sTask_le_sFP i) hx.1.le)⟩

/-- **Problem 1 for preemptive fixed priority** with constrained deadlines (any priority order, e.g.
rate or deadline monotonic, by indexing the tasks): the optimum is the constant speed
`max_i min_{0<x≤D_i} rbf_i(x)/x`. -/
theorem problem1_FP (hDT : ∀ i, (τ i).D ≤ (τ i).T) (c : Chip) (θ0 : ℝ) :
    SolvesProblem1 (FP (τ := τ)) c θ0 (fun _ => sFP τ) ∧
    c.peak θ0 (fun _ => sFP τ)
      = ((max (c.α * θ0 + c.σ / c.β) (c.tempLim (sFP τ)) : ℝ) : EReal) :=
  problem1 sFP_nonneg (FP_schedulable hDT) (fun _ h1 h2 h3 => rate_FP h1 h2 h3) c θ0

/-- **Problem 2 for preemptive fixed priority** with constrained deadlines. -/
theorem problem2_FP (hDT : ∀ i, (τ i).D ≤ (τ i).T) (c : Chip) (θ0 Tthresh : ℝ) :
    ((∃ s, Feasible2 (FP (τ := τ)) c θ0 Tthresh s) ↔
      max (c.α * θ0 + c.σ / c.β) (c.tempLim (sFP τ)) ≤ Tthresh) ∧
    ((∃ s, Feasible2 (FP (τ := τ)) c θ0 Tthresh s) →
      SolvesProblem2 (FP (τ := τ)) c θ0 Tthresh (fun _ => sFP τ)) ∧
    Tendsto (fun T => c.energy θ0 (fun _ => sFP τ) T / T) atTop (𝓝 (c.powLim (sFP τ))) :=
  problem2 sFP_nonneg (FP_schedulable hDT) (fun _ h1 h2 h3 => rate_FP h1 h2 h3) c θ0 Tthresh

/-- Total utilization. -/
def util (τ : Fin n → Task) : ℝ := ∑ i, (τ i).C / (τ i).T

/-- **Workload-adaptive policies.** Even a speed function chosen with full knowledge of the arrivals
(in particular by any online or clairvoyant speed-scaling policy) that meets the deadlines of the
single synchronous periodic sequence has peak temperature at least that of constant speed `U`. -/
theorem adaptive_lower (c : Chip) (θ0 : ℝ) {s : ℝ → ℝ} (hs : Speed c.γ s)
    {R : Job n → ℝ → ℝ} (hV : Valid (sync τ 0 le_rfl) s R)
    (hm : ∀ j, (sync τ 0 le_rfl).e j ≤ R j ((sync τ 0 le_rfl).d j)) {M : ℝ}
    (hM : ∀ t, 0 ≤ t → c.Temp θ0 s t ≤ M) :
    max (c.α * θ0 + c.σ / c.β) (c.tempLim (util τ)) ≤ M := by
  have hU : 0 ≤ util τ := Finset.sum_nonneg fun i _ => div_nonneg (τ i).C_pos.le (τ i).T_pos.le
  have hrate : Chip.Rate s (util τ) := by
    intro v hv
    have key : ∀ T, 0 ≤ T → util τ * T - ∑ i, (τ i).D * ((τ i).C / (τ i).T) ≤ W s T := by
      intro T hT
      have h1 := demand_le le_rfl hV hm hT
      have hW0 : W s 0 = 0 := by simp [W]
      rw [zero_add, hW0, sub_zero] at h1
      refine le_trans ?_ h1
      unfold util dbf
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hTi := (τ i).T_pos
      have hCi := (τ i).C_pos
      have hn : (T - (τ i).D) / (τ i).T ≤ (njobs (τ i) T : ℝ) := by
        unfold njobs
        split_ifs with h
        · push_cast; exact (Nat.lt_floor_add_one _).le
        · rw [div_le_iff₀ hTi]; push_cast; linarith
      calc (τ i).C / (τ i).T * T - (τ i).D * ((τ i).C / (τ i).T)
          = (T - (τ i).D) / (τ i).T * (τ i).C := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hn hCi.le
    by_cases hv0 : 0 < v
    · have hK : 0 ≤ ∑ i, (τ i).D * ((τ i).C / (τ i).T) := Finset.sum_nonneg fun i _ =>
        mul_nonneg (τ i).D_pos.le (div_nonneg (τ i).C_pos.le (τ i).T_pos.le)
      refine ⟨(∑ i, (τ i).D * ((τ i).C / (τ i).T)) / v, fun T hT => ?_⟩
      have h1 := key T hT
      have h2 : v * (T - (∑ i, (τ i).D * ((τ i).C / (τ i).T)) / v)
          = v * T - ∑ i, (τ i).D * ((τ i).C / (τ i).T) := by field_simp
      rw [h2]
      have := mul_le_mul_of_nonneg_right hv.le hT
      linarith
    · refine ⟨0, fun T hT => ?_⟩
      have hW : 0 ≤ W s T := intervalIntegral.integral_nonneg hT fun x _ => hs.nonneg x
      nlinarith
  have e : c.Temp θ0 s 0 = c.α * θ0 + c.σ / c.β := by unfold Chip.Temp Chip.theta; simp
  refine max_le (e ▸ hM 0 le_rfl) ?_
  have hα := c.α_pos
  have h1 : ∀ t, 0 ≤ t → c.theta θ0 s t ≤ (M - c.σ / c.β) / c.α := by
    intro t ht
    have := hM t ht
    unfold Chip.Temp at this
    rw [le_div_iff₀ hα]; linarith
  have h2 := Chip.theta_lower hs hU hrate h1
  rw [le_div_iff₀ hα] at h2
  unfold Chip.tempLim
  linarith

/-- For deadlines `D_i ≥ T_i` (in particular implicit deadlines) the EDF optimum is exactly the
utilization, so by `adaptive_lower` EDF at constant speed `U` is worst-case optimal even among
workload-adaptive policies. -/
theorem sEDF_eq_util (hTD : ∀ i, (τ i).T ≤ (τ i).D) : sEDF τ = util τ := by
  have hle : ∀ L, 0 < L → dbf τ L ≤ util τ * L := by
    intro L hL
    unfold dbf util
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hT := (τ i).T_pos
    have hC := (τ i).C_pos
    have : (njobs (τ i) L : ℝ) ≤ L / (τ i).T := by
      unfold njobs
      split_ifs with h
      · push_cast
        have h1 : (⌊(L - (τ i).D) / (τ i).T⌋₊ : ℝ) ≤ (L - (τ i).D) / (τ i).T :=
          Nat.floor_le (div_nonneg (by linarith) hT.le)
        have h2 : (L - (τ i).D) / (τ i).T + 1 ≤ L / (τ i).T := by
          rw [div_add_one hT.ne']
          gcongr
          linarith [hTD i]
        linarith
      · push_cast; positivity
    calc (njobs (τ i) L : ℝ) * (τ i).C ≤ L / (τ i).T * (τ i).C :=
          mul_le_mul_of_nonneg_right this hC.le
      _ = _ := by ring
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
    rintro _ ⟨L, hL, rfl⟩
    have hL : 0 < L := hL
    change dbf τ L / L ≤ _
    rw [div_le_iff₀ hL]
    exact hle L hL
  · -- `U L - K ≤ dbf(L) ≤ sEDF L` for all `L`
    by_contra hc
    rw [not_le] at hc
    set K := ∑ i, (τ i).D * ((τ i).C / (τ i).T) with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ =>
      mul_nonneg (τ i).D_pos.le (div_nonneg (τ i).C_pos.le (τ i).T_pos.le)
    have hg : 0 < util τ - sEDF τ := by linarith
    set L := K / (util τ - sEDF τ) + 1 with hL
    have hL0 : 0 < L := by
      have := div_nonneg hK0 hg.le
      rw [hL]; linarith
    have h1 := dbf_le_sEDF (τ := τ) hL0
    have h2 : util τ * L - K ≤ dbf τ L := by
      unfold util dbf
      rw [hK, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hTi := (τ i).T_pos
      have hn : (L - (τ i).D) / (τ i).T ≤ (njobs (τ i) L : ℝ) := by
        unfold njobs
        split_ifs with h
        · push_cast; exact (Nat.lt_floor_add_one _).le
        · rw [div_le_iff₀ hTi]; push_cast; linarith
      calc (τ i).C / (τ i).T * L - (τ i).D * ((τ i).C / (τ i).T)
          = (L - (τ i).D) / (τ i).T * (τ i).C := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hn (τ i).C_pos.le
    have h3 : (util τ - sEDF τ) * L = K + (util τ - sEDF τ) := by
      rw [hL, mul_add, mul_div_cancel₀ _ hg.ne', mul_one]
    nlinarith

end final

end
end Fisher
