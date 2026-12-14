import Mathlib.Data.Int.Basic
import Mathlib.Tactic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Vector.Basic
import Mathlib.Data.Finset.Card

/-! Counter semantics for fixed-order three-machine flow-shop makespan.
The Parikh-language preprocessing and ILP construction are in the manuscript. -/

namespace ThreeMachineFlowShop

structure Job where
  a : ℤ
  b : ℤ
  c : ℤ

def canonicalTest (limit : ℤ) : List Job → ℤ → ℤ → ℤ → Prop
  | [], _, _, _ => True
  | j :: jobs, x, y, peak =>
    let next := max peak (x + j.a)
    next + y + j.b ≤ limit ∧
      canonicalTest limit jobs (x + j.a - j.b) (y + j.b - j.c) next

/-- A legal route records cumulative shift totals immediately before jobs. -/
def legalTotals (limit : ℤ) : List Job → ℤ → ℤ → ℤ → Prop
  | [], _, _, _ => True
  | j :: jobs, x, y, shifts =>
    ∃ next : ℤ, shifts ≤ next ∧ x + j.a ≤ next ∧ next + y + j.b ≤ limit ∧
      legalTotals limit jobs (x + j.a - j.b) (y + j.b - j.c) next

theorem canonical_gives_totals (limit : ℤ) (jobs : List Job) :
    ∀ x y peak, canonicalTest limit jobs x y peak → legalTotals limit jobs x y peak := by
  induction jobs with
  | nil =>
    simp [canonicalTest, legalTotals]
  | cons j jobs ih =>
    intro x y peak h
    change max peak (x + j.a) + y + j.b ≤ limit ∧
      canonicalTest limit jobs (x + j.a - j.b) (y + j.b - j.c) (max peak (x + j.a)) at h
    exact ⟨max peak (x + j.a), le_max_left _ _, le_max_right _ _, h.1,
      ih _ _ _ h.2⟩

theorem totals_give_canonical (limit : ℤ) (jobs : List Job) :
    ∀ x y peak shifts, peak ≤ shifts →
      legalTotals limit jobs x y shifts → canonicalTest limit jobs x y peak := by
  induction jobs with
  | nil =>
    simp [canonicalTest]
  | cons j jobs ih =>
    intro x y peak shifts hPeak hLegal
    obtain ⟨next, hShift, hFirst, hSecond, hRest⟩ := hLegal
    have hNext : max peak (x + j.a) ≤ next := max_le (hPeak.trans hShift) hFirst
    constructor
    · omega
    · exact ih _ _ _ _ hNext hRest

theorem canonical_iff_legal_totals (limit : ℤ) (jobs : List Job) :
    canonicalTest limit jobs 0 0 0 ↔ legalTotals limit jobs 0 0 0 :=
  ⟨canonical_gives_totals limit jobs 0 0 0,
    totals_give_canonical limit jobs 0 0 0 0 le_rfl⟩

/-- The legal totals correspond to nonnegative shift counts plus the two guards. -/
theorem two_counter_step (limit x y shifts next : ℤ) (j : Job) :
    (shifts ≤ next ∧ x + j.a ≤ next ∧ next + y + j.b ≤ limit) ↔
      (0 ≤ next - shifts ∧ j.a ≤ (shifts - x) + (next - shifts) ∧
        j.b ≤ (limit - shifts - y) - (next - shifts)) := by
  omega

/-- A single job's displacements preserve the two counter representations. -/
theorem job_update (limit x y shifts : ℤ) (j : Job) :
    (shifts - x + (j.b - j.a), limit - shifts - y + (j.c - j.b)) =
      (shifts - (x + j.a - j.b), limit - shifts - (y + j.b - j.c)) := by
  ext <;> omega

/-- Each remaining shift is enabled when enough stock remains for the batch. -/
theorem each_shift_enabled (v count used : ℤ) (hCount : count ≤ v) (hStep : used < count) :
    1 ≤ v - used := by
  omega


def thirdLoad : List Job → ℤ
  | [] => 0
  | j :: jobs => j.c + thirdLoad jobs

/-- Machine completion times after left-justifying a common order. -/
def finish (jobs : List Job) (a b c : ℤ) : ℤ :=
  match jobs with
  | [] => c
  | j :: rest =>
      let ea := a + j.a
      let eb := max b ea + j.b
      let ec := max c eb + j.c
      finish rest ea eb ec

theorem finish_le_iff_canonical (jobs : List Job) :
    ∀ (limit la lb lc peak rc : ℤ),
      finish jobs la (lb + peak) (lc + rc) ≤ lc + thirdLoad jobs + limit ↔
        rc ≤ limit ∧ canonicalTest limit jobs (la - lb) (lb - lc) peak := by
  induction jobs with
  | nil =>
    intro limit la lb lc peak rc
    simp only [finish, thirdLoad, add_zero, canonicalTest, and_true]
    omega
  | cons j jobs ih =>
    intro limit la lb lc peak rc
    let next := max peak (la - lb + j.a)
    let nxtc := max rc (next + (lb - lc) + j.b)
    have hB : max (lb + peak) (la + j.a) + j.b = (lb + j.b) + next := by
      dsimp [next]
      omega
    have hC : max (lc + rc) (max (lb + peak) (la + j.a) + j.b) + j.c =
      (lc + j.c) + nxtc := by
      rw [hB]
      dsimp [nxtc]
      omega
    change
      finish jobs (la + j.a) (max (lb + peak) (la + j.a) + j.b)
        (max (lc + rc) (max (lb + peak) (la + j.a) + j.b) + j.c) ≤
        lc + (j.c + thirdLoad jobs) + limit ↔
      rc ≤ limit ∧ next + (lb - lc) + j.b ≤ limit ∧
      canonicalTest limit jobs (la - lb + j.a - j.b) (lb - lc + j.b - j.c) next
    rw [hC, hB]
    rw [show lc + (j.c + thirdLoad jobs) + limit = (lc + j.c) + thirdLoad jobs + limit by omega]
    rw [ih limit (la + j.a) (lb + j.b) (lc + j.c) next nxtc]
    rw [show la + j.a - (lb + j.b) = la - lb + j.a - j.b by omega]
    rw [show lb + j.b - (lc + j.c) = lb - lc + j.b - j.c by omega]
    dsimp [nxtc]
    rw [max_le_iff]
    exact and_assoc

/-- A schedule bound for a fixed order is exactly the existence of legal shift totals. -/
theorem left_justified_schedule_iff (jobs : List Job) {T : ℤ}
    (hT : thirdLoad jobs ≤ T) :
    finish jobs 0 0 0 ≤ T ↔ legalTotals (T - thirdLoad jobs) jobs 0 0 0 := by
  have h := finish_le_iff_canonical jobs (T - thirdLoad jobs) 0 0 0 0 0
  have hVanishing : 0 + thirdLoad jobs + (T - thirdLoad jobs) = T := by omega
  rw [hVanishing] at h
  simp only [zero_add, sub_zero] at h
  rw [canonical_iff_legal_totals] at h
  exact h.trans ⟨And.right, fun hs => ⟨by omega, hs⟩⟩


/-- A path uses an arbitrary natural number of unit shifts before each job. -/
def counterRun : List Job → ℤ → ℤ → Prop
  | [], _, _ => True
  | j :: jobs, u, v =>
    ∃ n : ℕ, j.a ≤ u + n ∧ j.b ≤ v - n ∧
      counterRun jobs (u + n + j.b - j.a) (v - n + j.c - j.b)

theorem counters_iff_totals (jobs : List Job) :
    ∀ limit x y shifts, counterRun jobs (shifts - x) (limit - shifts - y) ↔
      legalTotals limit jobs x y shifts := by
  induction jobs with
  | nil =>
    simp [counterRun, legalTotals]
  | cons j jobs ih =>
    intro limit x y shifts
    change (∃ n : ℕ, j.a ≤ (shifts - x) + n ∧ j.b ≤ (limit - shifts - y) - n ∧
      counterRun jobs ((shifts - x) + n + j.b - j.a)
        ((limit - shifts - y) - n + j.c - j.b)) ↔
      (∃ next : ℤ, shifts ≤ next ∧ x + j.a ≤ next ∧ next + y + j.b ≤ limit ∧
        legalTotals limit jobs (x + j.a - j.b) (y + j.b - j.c) next)
    constructor
    · intro h
      obtain ⟨n, hu, hv, hRest⟩ := h
      refine ⟨shifts + n, by omega, by omega, by omega, ?_⟩
      apply (ih _ _ _ _).mp
      convert hRest using 1 <;> omega
    · intro h
      obtain ⟨next, hShift, hFirst, hSecond, hRest⟩ := h
      let n := (next - shifts).toNat
      have hcast : (n : ℤ) = next - shifts := Int.toNat_of_nonneg (by omega)
      refine ⟨n, by omega, by omega, ?_⟩
      have h := (ih _ _ _ _).mpr hRest
      convert h using 1 <;> omega

theorem schedule_iff_counterRun (jobs : List Job) {T : ℤ} (hT : thirdLoad jobs ≤ T) :
    finish jobs 0 0 0 ≤ T ↔ counterRun jobs 0 (T - thirdLoad jobs) := by
  rw [left_justified_schedule_iff jobs hT]
  simpa using (counters_iff_totals jobs (T - thirdLoad jobs) 0 0 0).symm

end ThreeMachineFlowShop

/-! First and last high points of a labeled counter path.
The result is generic in the step relation and the region. -/

namespace GuardedPath

variable {Q A : Type}
variable (step : Q → A → Q → Prop) (high : Q → Prop)

inductive Run : Q → List A → Q → Prop
  | nil (q) : Run q [] q
  | cons {s j u w t} : step s j u → Run u w t → Run s (j :: w) t

inductive Low : Q → List A → Q → Prop
  | nil {q} : ¬ high q → Low q [] q
  | cons {s j u w t} : ¬ high s → step s j u → Low u w t → Low s (j :: w) t

inductive First : Q → List A → Q → Prop
  | nil {q} : high q → First q [] q
  | cons {s j u w t} : ¬ high s → step s j u → First u w t → First s (j :: w) t

inductive Last : Q → List A → Q → Prop
  | nil {q} : high q → Last q [] q
  | cons {s j u w t} : high s → step s j u → Low step high u w t → Last s (j :: w) t

theorem Run.append {s u t : Q} {v w : List A}
    (h₁ : Run step s v u) (h₂ : Run step u w t) : Run step s (v ++ w) t := by
  induction h₁ with
  | nil => exact h₂
  | cons hj _ ih => exact .cons hj (ih h₂)

theorem Low.toRun {s t : Q} {w : List A}
    (h : Low step high s w t) : Run step s w t := by
  induction h with
  | nil => exact .nil _
  | cons _ hj _ ih => exact .cons hj ih

theorem First.toRun {s t : Q} {w : List A}
    (h : First step high s w t) : Run step s w t := by
  induction h with
  | nil => exact .nil _
  | cons _ hj _ ih => exact .cons hj ih

theorem Last.toRun {s t : Q} {w : List A}
    (h : Last step high s w t) : Run step s w t := by
  cases h with
  | nil => exact .nil _
  | cons _ hj ht => exact .cons hj (ht.toRun step high)

theorem First.finalHigh {s t : Q} {w : List A}
    (h : First step high s w t) : high t := by
  induction h with
  | nil ht => exact ht
  | cons _ _ _ ih => exact ih

theorem Last.initialHigh {s t : Q} {w : List A}
    (h : Last step high s w t) : high s := by
  cases h with
  | nil hs => exact hs
  | cons hs _ _ => exact hs

theorem first_or_low {s t : Q} {w : List A} (run : Run step s w t) :
    Low step high s w t ∨
      ∃ u v rest, w = v ++ rest ∧ First step high s v u ∧ Run step u rest t := by
  induction run with
  | nil q =>
    by_cases hh : high q
    · exact .inr ⟨q, [], [], rfl, .nil hh, .nil q⟩
    · exact .inl (.nil hh)
  | @cons s j u w t hj ht ih =>
    by_cases hs : high s
    · exact .inr ⟨s, [], j :: w, rfl, .nil hs, .cons hj ht⟩
    · rcases ih with hLow | ⟨q, v, rest, heq, hf, hr⟩
      · exact .inl (.cons hs hj hLow)
      · exact .inr ⟨q, j :: v, rest, congrArg (List.cons j) heq, .cons hs hj hf, hr⟩

theorem last_or_low {s t : Q} {w : List A} (run : Run step s w t) :
    Low step high s w t ∨
      ∃ u v rest, w = v ++ rest ∧ Run step s v u ∧ Last step high u rest t := by
  induction run with
  | nil q =>
    by_cases hh : high q
    · exact .inr ⟨q, [], [], rfl, .nil q, .nil hh⟩
    · exact .inl (.nil hh)
  | @cons s j u w t hj _ ih =>
    rcases ih with hLow | ⟨q, v, rest, heq, hr, hl⟩
    · by_cases hs : high s
      · exact .inr ⟨s, [], j :: w, rfl, .nil s, .cons hs hj hLow⟩
      · exact .inl (.cons hs hj hLow)
    · exact .inr ⟨q, j :: v, rest, congrArg (List.cons j) heq, .cons hj hr, hl⟩

theorem decompose {s t : Q} {w : List A} :
    Run step s w t ↔ Low step high s w t ∨
      ∃ first last front middle back,
        w = front ++ middle ++ back ∧
        First step high s front first ∧
        Run step first middle last ∧
        Last step high last back t := by
  constructor
  · intro run
    rcases first_or_low step high run with hLow | ⟨first, front, rest, hw, hp, hr⟩
    · exact .inl hLow
    · rcases last_or_low step high hr with hLow | ⟨last, middle, back, heq, hm, hs⟩
      · have hs : high first := hp.finalHigh step high
        cases hLow with
        | nil hNot => exact False.elim (hNot hs)
        | cons hNot _ _ => exact False.elim (hNot hs)
      · exact .inr ⟨first, last, front, middle, back, by simpa [heq, List.append_assoc] using hw,
          hp, hm, hs⟩
  · rintro (hLow | ⟨first, last, front, middle, back, rfl, hp, hm, hs⟩)
    · exact hLow.toRun step high
    · exact ((hp.toRun step high).append step hm).append step (hs.toRun step high)

/-- Combine the phase languages and any exact middle count/endpoint criterion.
Only the distinguished job labels constrain the total count. -/
theorem counts_iff_phase_join [DecidableEq A] (start : Q)
    (job : A → Prop) (target : A → ℕ) (mid : Q → Q → (A → ℕ) → Prop)
    (midSound : ∀ {s t c}, high s → high t → mid s t c →
      ∃ w, Run step s w t ∧ ∀ a, w.count a = c a)
    (midComplete : ∀ {s t w}, high s → high t → Run step s w t →
      mid s t (fun a => w.count a)) :
    (∃ t w, Run step start w t ∧ ∀ a, job a → w.count a = target a) ↔
    (∃ t w, Low step high start w t ∧ ∀ a, job a → w.count a = target a) ∨
    (∃ (first last t : Q) (front back : List A) (c : A → ℕ),
      First step high start front first ∧ Last step high last back t ∧
      mid first last c ∧ ∀ a, job a → front.count a + c a + back.count a = target a) := by
  constructor
  · rintro ⟨t,w,hRun,hCounts⟩
    rcases (decompose step high).mp hRun with hLow |
      ⟨first,last,front,middle,back,rfl,hFront,hMid,hBack⟩
    · exact .inl ⟨t,w,hLow,hCounts⟩
    · refine .inr ⟨first,last,t,front,back,(fun a => middle.count a),hFront,hBack,?_,?_⟩
      · exact midComplete (hFront.finalHigh step high) (hBack.initialHigh step high) hMid
      · intro a ha
        simpa only [List.count_append] using hCounts a ha
  · rintro (⟨t,w,hLow,hCounts⟩ |
      ⟨first,last,t,front,back,c,hFront,hBack,hMid,hCounts⟩)
    · exact ⟨t,w,hLow.toRun step high,hCounts⟩
    · obtain ⟨middle,hMiddle,hMiddleCount⟩ :=
        midSound (hFront.finalHigh step high) (hBack.initialHigh step high) hMid
      refine ⟨t,front++middle++back,?_,?_⟩
      · exact (decompose step high).mpr (.inr ⟨first,last,front,middle,back,rfl,hFront,hMiddle,hBack⟩)
      · intro a ha
        simpa only [List.count_append,hMiddleCount] using hCounts a ha

end GuardedPath
/-! From common-order schedules to the exact labelled reachability problem
used by the compiler. This section is included after OrderSemantics and
PathDecomposition in the combined proof. -/

namespace ThreeMachineFlowShop

abbrev Point := ℤ × ℤ
abbrev Label := Option Job

/-- A missing job label denotes one unit shift. -/
def labelledStep (s : Point) (label : Label) (t : Point) : Prop :=
  match label with
  | none => 1 ≤ s.2 ∧ t = (s.1+1,s.2-1)
  | some j => j.a ≤ s.1 ∧ j.b ≤ s.2 ∧ t = (s.1 + j.b - j.a, s.2 + j.c - j.b)

def jobWord (word : List Label) : List Job := word.filterMap id

theorem unit_prefix (n : ℕ) (u v : ℤ) (h : (n : ℤ) ≤ v) :
    GuardedPath.Run labelledStep (u,v) (List.replicate n none) (u+n,v-n) := by
  induction n generalizing u v with
  | zero => simp only [Nat.cast_zero, add_zero, sub_zero, List.replicate_zero]; exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    refine .cons (u := (u+1,v-1)) ⟨by omega,rfl⟩ ?_
    convert ih (u+1) (v-1) (by omega) using 1
    push_cast
    congr 1 <;> omega

theorem run_of_counterRun (jobs : List Job) :
    ∀ u v, (∀ j ∈ jobs, 0 ≤ j.b) → counterRun jobs u v →
      ∃ t word, GuardedPath.Run labelledStep (u,v) word t ∧ jobWord word = jobs := by
  induction jobs with
  | nil =>
    intro u v _ _
    exact ⟨(u,v),[], .nil _,rfl⟩
  | cons j tail ih =>
    intro u v hb test
    obtain ⟨n, hA, hB, hTail⟩ := test
    have enough : (n : ℤ) ≤ v := by
      have hc := hb j (by simp)
      omega
    obtain ⟨dest,word,run,he⟩ := ih _ _ (fun k hk => hb k (List.mem_cons_of_mem _ hk)) hTail
    have jobStep : labelledStep (u+n,v-n) (some j) (u+n+j.b-j.a,v-n+j.c-j.b) :=
      ⟨hA,hB,rfl⟩
    refine ⟨dest, List.replicate n none ++ some j :: word,
      (unit_prefix n u v enough).append labelledStep (.cons jobStep run), ?_⟩
    simpa [jobWord] using he

theorem carry_one_more_shift (jobs : List Job) (u v : ℤ) :
    counterRun jobs (u+1) (v-1) → counterRun jobs u v := by
  cases jobs with
  | nil => simp [counterRun]
  | cons j tail =>
    rintro ⟨n, hA, hB, hTail⟩
    refine ⟨n+1, by omega, by omega, ?_⟩
    convert hTail using 1 <;> omega

theorem counterRun_of_run {s t : Point} {word : List Label}
    (hRun : GuardedPath.Run labelledStep s word t) :
    counterRun (jobWord word) s.1 s.2 := by
  induction hRun with
  | nil => trivial
  | @cons s label u word t hStep _ ih =>
    cases label with
    | none =>
      obtain ⟨_,rfl⟩ := hStep
      exact carry_one_more_shift _ _ _ ih
    | some j =>
      obtain ⟨ha,hb,rfl⟩ := hStep
      exact ⟨0, by simpa using ha, by simpa using hb, by simpa [jobWord] using ih⟩

theorem thirdLoad_perm {before after : List Job} (h : before.Perm after) :
    thirdLoad before = thirdLoad after := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [thirdLoad, ih]
  | swap => simp [thirdLoad, add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem finish_ge_last_load (order : List Job) :
    ∀ a b c, c + thirdLoad order ≤ finish order a b c := by
  induction order with
  | nil => simp [thirdLoad, finish]
  | cons j tail ih =>
    intro a b c
    have h := ih (a+j.a) (max b (a+j.a)+j.b) (max c (max b (a+j.a)+j.b)+j.c)
    simp only [thirdLoad, finish]
    omega

/-- The unrestricted job order is captured by the multiset of job labels;
shift labels are projected out and remain unconstrained. -/
theorem feasible_iff_labelled (jobs : List Job) (T : ℤ) (hb : ∀ j ∈ jobs, 0 ≤ j.b) :
    (∃ order, order.Perm jobs ∧ finish order 0 0 0 ≤ T) ↔
    thirdLoad jobs ≤ T ∧
      ∃ t word, GuardedPath.Run labelledStep (0,T-thirdLoad jobs) word t ∧
        (jobWord word).Perm jobs := by
  constructor
  · rintro ⟨order,hPerm,hTime⟩
    have hBefore : thirdLoad order ≤ finish order 0 0 0 := by
      simpa using finish_ge_last_load order 0 0 0
    have hl := hBefore.trans hTime
    have hLoad := thirdLoad_perm hPerm
    refine ⟨hLoad ▸ hl, ?_⟩
    have hCounter := (schedule_iff_counterRun order hl).mp hTime
    rw [hLoad] at hCounter
    obtain ⟨t,w,hw,hJobs⟩ :=
      run_of_counterRun order _ _ (fun j hj => hb j (hPerm.mem_iff.mp hj)) hCounter
    exact ⟨t,w,hw,hJobs ▸ hPerm⟩
  · rintro ⟨hLoad,t,w,hRun,hPerm⟩
    have hEqual := thirdLoad_perm hPerm
    have hCounter := counterRun_of_run hRun
    rw [← hEqual] at hCounter
    exact ⟨jobWord w,hPerm,(schedule_iff_counterRun _ (hEqual ▸ hLoad)).mpr hCounter⟩

end ThreeMachineFlowShop

/-! Equal-spacing order of prescribed transition copies, with the discrepancy
bound for every prefix. -/

namespace EqualSpacing

open scoped BigOperators

variable {I : Type} [DecidableEq I] [Fintype I]

def allEvents (multiplicity : I → ℕ) : Finset (I × ℕ) :=
  Finset.univ.biUnion fun i => (Finset.range (multiplicity i)).image (Prod.mk i)

def timestamp (multiplicity : I → ℕ) (event : I × ℕ) : ℚ :=
  ((event.2 : ℚ) + 1) / multiplicity event.1

theorem inEvents (m : I → ℕ) (i : I) (k : ℕ) : (i,k) ∈ allEvents m ↔ k < m i := by
  simp [allEvents]

theorem valid_timestamp {m : I → ℕ} {event : I × ℕ} (he : event ∈ allEvents m) :
    0 ≤ timestamp m event ∧ timestamp m event ≤ 1 := by
  obtain ⟨i,k⟩ := event
  rw [inEvents] at he
  have hn : (0 : ℚ) < m i := by exact_mod_cast (show 0 < m i by omega)
  constructor
  · exact div_nonneg (by positivity) hn.le
  · apply (div_le_iff₀ hn).mpr
    simp only [one_mul]
    exact_mod_cast (show k+1 ≤ m i by omega)

theorem lower_finset (u : Finset ℕ) (closed : ∀ a ∈ u, ∀ b ≤ a, b ∈ u) :
    u = Finset.range u.card := by
  by_cases h : u.Nonempty
  · let greatest := u.max' h
    have hG : greatest ∈ u := Finset.max'_mem _ _
    have heq : u = Finset.range (greatest+1) := by
      ext a
      rw [Finset.mem_range]
      constructor
      · intro ha
        have hMax := Finset.le_max' u a ha
        omega
      · intro ha
        exact closed greatest hG a (by omega)
    have hc : u.card = greatest+1 := by rw [heq, Finset.card_range]
    rw [hc]
    exact heq
  · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hEmpty]

def prefixCount (m : I → ℕ) (chosen : Finset (I × ℕ)) (i : I) : ℕ :=
  ((Finset.range (m i)).filter (fun k => (i,k) ∈ chosen)).card

theorem chosen_rank_iff {m : I → ℕ} {chosen : Finset (I × ℕ)}
    (subset : chosen ⊆ allEvents m)
    (cross : ∀ x ∈ chosen, ∀ y ∈ allEvents m, y ∉ chosen → timestamp m x ≤ timestamp m y)
    (i : I) (k : ℕ) :
    (i,k) ∈ chosen ↔ k < prefixCount m chosen i := by
  let slots := (Finset.range (m i)).filter (fun j => (i,j) ∈ chosen)
  have slotsMem (j : ℕ) : j ∈ slots ↔ (i,j) ∈ chosen := by
    simp only [slots, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨(inEvents _ _ _).mp (subset h), h⟩⟩
  have hClosed : ∀ a ∈ slots, ∀ b ≤ a, b ∈ slots := by
    intro a hA b hBA
    by_cases hEq : b=a
    · simpa [hEq] using hA
    have hChosen := (slotsMem a).mp hA
    have ha := (inEvents _ _ _).mp (subset hChosen)
    have hb : (i,b) ∈ allEvents m := (inEvents _ _ _).mpr (by omega)
    by_contra hOmit
    have hCross := cross (i,a) hChosen (i,b) hb (fun h => hOmit ((slotsMem b).mpr h))
    have hM : (0 : ℚ) < m i := by exact_mod_cast (show 0 < m i by omega)
    dsimp [timestamp] at hCross
    have hLe := (div_le_div_iff_of_pos_right hM).mp hCross
    have hInt : a ≤ b := by exact_mod_cast (show (a : ℚ) ≤ b by linarith)
    omega
  have hRange := lower_finset slots hClosed
  change (i,k) ∈ chosen ↔ k < slots.card
  rw [← slotsMem, ← Finset.mem_range, ← hRange]

theorem cut_discrepancy {m : I → ℕ} {chosen : Finset (I × ℕ)}
    (subset : chosen ⊆ allEvents m)
    (cross : ∀ x ∈ chosen, ∀ y ∈ allEvents m, y ∉ chosen → timestamp m x ≤ timestamp m y) :
    ∃ factor : ℚ, 0 ≤ factor ∧ factor ≤ 1 ∧ ∀ i, |(prefixCount m chosen i : ℚ) - factor * m i| ≤ 1 := by
  have bounds (h : chosen.Nonempty) :
      ∃ factor : ℚ, 0 ≤ factor ∧ factor ≤ 1 ∧
        (∀ x ∈ chosen, timestamp m x ≤ factor) ∧
        ∀ y ∈ allEvents m, y ∉ chosen → factor ≤ timestamp m y := by
    let s := chosen.image (timestamp m)
    have hs : s.Nonempty := h.image _
    let factor := s.max' hs
    have hMember := Finset.max'_mem s hs
    obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp hMember
    change timestamp m e = factor at hEq
    have hGood := valid_timestamp (subset he)
    refine ⟨factor, by simpa only [hEq] using hGood.1, by simpa only [hEq] using hGood.2, ?_, ?_⟩
    · intro x hx
      exact Finset.le_max' s _ (Finset.mem_image_of_mem _ hx)
    · intro y hy hOmit
      simpa only [hEq] using cross e he y hy hOmit
  by_cases hChosen : chosen.Nonempty
  · obtain ⟨factor, h0, h1, before, after⟩ := bounds hChosen
    refine ⟨factor, h0, h1, ?_⟩
    intro i
    let k := prefixCount m chosen i
    have hCount : k ≤ m i := by
      unfold k prefixCount
      simpa using Finset.card_filter_le (s := Finset.range (m i)) (p := fun j => (i,j) ∈ chosen)
    have hLower : (k : ℚ) ≤ factor * m i := by
      by_cases h : k=0
      · simpa [h] using mul_nonneg h0 (by positivity : (0 : ℚ) ≤ m i)
      have hA : (i,k-1) ∈ chosen := (chosen_rank_iff subset cross i _).mpr (by omega)
      have hTime := before _ hA
      have hM : (0 : ℚ) < m i := by exact_mod_cast (show 0 < m i by omega)
      have hFormula : ((k-1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
        exact_mod_cast (show k-1+1 = k by omega)
      dsimp [timestamp] at hTime
      rw [hFormula] at hTime
      exact (div_le_iff₀ hM).mp hTime
    have hUpper : factor * m i ≤ (k : ℚ) + 1 := by
      by_cases h : k < m i
      · have hOmit : (i,k) ∉ chosen := fun hc => (Nat.lt_irrefl k) ((chosen_rank_iff subset cross i k).mp hc)
        have hTime := after _ ((inEvents _ _ _).mpr h) hOmit
        have hM : (0 : ℚ) < m i := by exact_mod_cast (show 0 < m i by omega)
        exact (le_div_iff₀ hM).mp hTime
      · have hEq : k = m i := by omega
        have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ m i)
        rw [hEq]
        linarith
    change |(k : ℚ) - factor * m i| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hChosen
    exact ⟨0, by norm_num, by norm_num, by simp [prefixCount,hEmpty]⟩

theorem exists_spacing_order (m : I → ℕ) :
    ∃ order : List (I × ℕ), order.Nodup ∧
      (∀ e, e ∈ order ↔ e ∈ allEvents m) ∧
      ∀ n, ∃ factor : ℚ, 0 ≤ factor ∧ factor ≤ 1 ∧
        ∀ i, |(prefixCount m (order.take n).toFinset i : ℚ) - factor * m i| ≤ 1 := by
  let all := (allEvents m).toList
  let order := all.mergeSort (fun x y => decide (timestamp m x ≤ timestamp m y))
  have hPerm : order.Perm all := List.mergeSort_perm _ _
  have hSort : order.Pairwise (fun x y => timestamp m x ≤ timestamp m y) := by
    simpa [order] using List.pairwise_mergeSort
      (le := fun x y => decide (timestamp m x ≤ timestamp m y))
      (by intro a b c hab hbc; simpa using le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
      (by intro a b; simpa using le_total (timestamp m a) (timestamp m b)) all
  have allMem (e : I × ℕ) : e ∈ order ↔ e ∈ allEvents m := by
    rw [hPerm.mem_iff]
    simp [all]
  refine ⟨order, hPerm.nodup_iff.mpr (Finset.nodup_toList _), allMem, ?_⟩
  intro n
  apply cut_discrepancy
  · intro x hx
    exact (allMem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  · intro x hx y hy hyNot
    have hY : y ∈ order.drop n := by
      have hFull := (allMem y).mpr hy
      rw [← List.take_append_drop n order, List.mem_append] at hFull
      exact hFull.resolve_left (fun hf => hyNot (List.mem_toFinset.mpr hf))
    exact hSort.rel_of_mem_take_of_mem_drop (List.mem_toFinset.mp hx) hY

theorem weighted_sum_by_type (m : I → ℕ) (chosen : Finset (I × ℕ))
    (subset : chosen ⊆ allEvents m) (weight : I → ℚ) :
    (∑ event ∈ chosen, weight event.1) =
      ∑ i, (prefixCount m chosen i : ℚ) * weight i := by
  rw [← Finset.sum_fiberwise' chosen Prod.fst weight]
  refine Finset.sum_congr rfl fun i _ => ?_
  let ids := (Finset.range (m i)).filter (fun k => (i,k) ∈ chosen)
  have filter_eq : chosen.filter (fun event => event.1 = i) = ids.image (Prod.mk i) := by
    ext event
    obtain ⟨j,k⟩ := event
    simp only [ids, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hChoice, rfl⟩
      exact ⟨k, ⟨(inEvents _ _ _).mp (subset hChoice), hChoice⟩, rfl, rfl⟩
    · rintro ⟨l, ⟨_, hChoice⟩, rfl, rfl⟩
      exact ⟨hChoice, rfl⟩
  rw [filter_eq, Finset.sum_const, Finset.card_image_of_injective _ (by
    intro a b hab
    exact (Prod.mk.inj hab).2)]
  rfl

theorem high_region_reorder (m : I → ℕ) (p : ℚ) (weight : I → Fin 2 → ℚ)
    (source target : Fin 2 → ℚ)
    (hWeights : ∀ i coord, |weight i coord| ≤ p)
    (hSource : ∀ coord, (Fintype.card I + 1 : ℚ) * p ≤ source coord)
    (hTarget : ∀ coord, (Fintype.card I + 1 : ℚ) * p ≤ target coord)
    (hNet : ∀ coord, target coord = source coord + ∑ i, (m i : ℚ) * weight i coord) :
    ∃ order : List (I × ℕ), order.Nodup ∧
      (∀ e, e ∈ order ↔ e ∈ allEvents m) ∧
      (∀ coord, target coord = source coord + ∑ e ∈ order.toFinset, weight e.1 coord) ∧
      ∀ n coord, p ≤ source coord + ∑ e ∈ (order.take n).toFinset, weight e.1 coord := by
  obtain ⟨order, nodup, hMem, hCuts⟩ := exists_spacing_order m
  have hWhole : order.toFinset = allEvents m := by ext; simpa using hMem _
  refine ⟨order, nodup, hMem, ?_, ?_⟩
  · intro coord
    rw [hWhole, weighted_sum_by_type m (allEvents m) (by rfl) (fun i => weight i coord), hNet]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    simp only [prefixCount, inEvents]
    rw [Finset.filter_eq_self.mpr (fun _ h => Finset.mem_range.mp h), Finset.card_range]
  · intro n coord
    let chosen := (order.take n).toFinset
    have sub : chosen ⊆ allEvents m := by
      intro e he
      exact (hMem e).mp (List.mem_of_mem_take (List.mem_toFinset.mp he))
    obtain ⟨factor, hF0, hF1, hDisc⟩ := hCuts n
    rw [weighted_sum_by_type m chosen sub (fun i => weight i coord)]
    let err (i : I) := ((prefixCount m chosen i : ℚ) - factor * m i) * weight i coord
    have bound : |∑ i, err i| ≤ Fintype.card I * p := by
      calc
        |∑ i, err i| ≤ ∑ i, |err i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : I, p := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp [err, chosen]
          rw [abs_mul]
          simpa only [one_mul] using
            mul_le_mul (hDisc i) (hWeights i coord) (abs_nonneg _) (by norm_num)
        _ = Fintype.card I * p := by simp [nsmul_eq_mul]
    have lowError := (abs_le.mp bound).1
    have hSum : (∑ i, err i) = (∑ i, (prefixCount m chosen i : ℚ) * weight i coord) -
        factor * (∑ i, (m i : ℚ) * weight i coord) := by
      simp only [err, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hSum] at lowError
    have hInterp : (Fintype.card I + 1 : ℚ) * p ≤
        (1-factor)*source coord + factor*target coord := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hF1) (sub_nonneg.mpr (hSource coord)),
        mul_nonneg hF0 (sub_nonneg.mpr (hTarget coord))]
    rw [hNet coord] at hInterp
    nlinarith

end EqualSpacing
/-! Exact middle-path algebraic reachability by a concrete ordering of copies.
This section follows PathDecomposition and EventOrdering in the combined proof. -/

namespace FlowMiddle

open scoped BigOperators

abbrev Point := Fin 2 → ℤ

variable {A : Type} [Fintype A] [DecidableEq A]

def step (need delta : A → Point) (s : Point) (a : A) (t : Point) : Prop :=
  ∀ c, need a c ≤ s c ∧ t c = s c + delta a c

def high (limit : ℤ) (s : Point) : Prop := ∀ c, limit ≤ s c

def net (delta : A → Point) (s t : Point) (counts : A → ℕ) : Prop :=
  ∀ c, t c = s c + ∑ a, (counts a : ℤ) * delta a c

theorem net_of_run {need delta : A → Point} {s t : Point} {w : List A}
    (run : GuardedPath.Run (step need delta) s w t) :
    net delta s t (fun a => w.count a) := by
  induction run with
  | nil => simp [net]
  | @cons s a u w t hStep _ ih =>
    intro c
    have hSplit : (∑ b, ((a::w).count b : ℤ) * delta b c) =
        delta a c + ∑ b, (w.count b : ℤ) * delta b c := by
      have heq (b : A) : ((a::w).count b : ℤ) * delta b c =
          (if a=b then delta a c else 0) + (w.count b : ℤ) * delta b c := by
        by_cases eq : a=b
        · subst b
          simp
          ring
        · simp [eq]
      simp_rw [heq]
      rw [Finset.sum_add_distrib]
      simp
    rw [hSplit]
    linarith [(hStep c).2, ih c]

theorem node_count {m : A → ℕ} {order : List (A × ℕ)}
    (hNd : order.Nodup) (hMem : ∀ e, e ∈ order ↔ e ∈ EqualSpacing.allEvents m) (a : A) :
    (order.map Prod.fst).count a = m a := by
  let chosen := order.filter (fun e => decide (e.1 = a))
  have hCount : (order.map Prod.fst).count a = chosen.length := by
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro e _
    change (e.1 == a) = decide (e.1 = a)
    by_cases he : e.1 = a <;> simp [he]
  have hSet : chosen.toFinset = (Finset.range (m a)).image (Prod.mk a) := by
    ext e
    obtain ⟨b,k⟩ := e
    simp [chosen, hMem, EqualSpacing.inEvents, and_comm, eq_comm]
    grind
  rw [hCount, ← List.toFinset_card_of_nodup (hNd.filter _), hSet,
    Finset.card_image_of_injective _ (by intro k l hl; exact (Prod.mk.inj hl).2), Finset.card_range]

theorem run_of_net {need delta : A → Point} (p : ℤ)
    (needBound : ∀ a c, need a c ≤ p)
    (deltaBound : ∀ a c, |delta a c| ≤ p)
    {s t : Point} {m : A → ℕ}
    (hs : high ((Fintype.card A + 1 : ℤ)*p) s)
    (ht : high ((Fintype.card A + 1 : ℤ)*p) t) (he : net delta s t m) :
    ∃ word, GuardedPath.Run (step need delta) s word t ∧ ∀ a, word.count a = m a := by
  have hWeights (a : A) (c : Fin 2) : |(delta a c : ℚ)| ≤ (p : ℚ) := by exact_mod_cast deltaBound a c
  have hS (c : Fin 2) : (Fintype.card A + 1 : ℚ) * (p : ℚ) ≤ (s c : ℚ) := by
    exact_mod_cast hs c
  have hT (c : Fin 2) : (Fintype.card A + 1 : ℚ) * (p : ℚ) ≤ (t c : ℚ) := by
    exact_mod_cast ht c
  have hNet (c : Fin 2) : (t c : ℚ) = s c + ∑ a, (m a : ℚ) * (delta a c : ℚ) := by
    exact_mod_cast he c
  obtain ⟨order, hNd, hMem, hEnd, hEvery⟩ :=
    EqualSpacing.high_region_reorder m (p : ℚ) (fun a c => (delta a c : ℚ))
      (fun c => (s c : ℚ)) (fun c => (t c : ℚ)) hWeights hS hT hNet
  let point (l : List (A × ℕ)) : Point :=
    fun c => s c + ∑ e ∈ l.toFinset, delta e.1 c
  have suffixRun : ∀ (rest front : List (A × ℕ)), order = front ++ rest →
      GuardedPath.Run (step need delta) (point front) (rest.map Prod.fst) (point order) := by
    intro rest
    induction rest with
    | nil =>
      intro front hs
      have he : order = front := by simpa using hs
      simpa [he] using (GuardedPath.Run.nil (step := step need delta) (point front))
    | cons e rest ih =>
      intro front hsplit
      have taken : order.take front.length = front := by rw [hsplit, List.take_left]
      have hp (c : Fin 2) : p ≤ point front c := by
        have h := hEvery front.length c
        rw [taken] at h
        dsimp [point]
        exact_mod_cast h
      have absent : e ∉ front.toFinset := by
        have hx := hNd
        rw [hsplit, List.nodup_append] at hx
        exact fun he => hx.2.2 e (List.mem_toFinset.mp he) e (by simp) rfl
      have hStep : step need delta (point front) e.1 (point (front ++ [e])) := by
        intro c
        refine ⟨(needBound e.1 c).trans (hp c), ?_⟩
        dsimp [point]
        have he : [e].toFinset = {e} := by simp
        rw [List.toFinset_append, he, Finset.union_comm, Finset.singleton_union, Finset.sum_insert absent]
        ring
      exact .cons hStep (ih (front ++ [e]) (by simpa [List.append_assoc] using hsplit))
  have hStart : point [] = s := by ext; simp [point]
  have hFinal : point order = t := by
    funext c
    dsimp [point]
    exact_mod_cast (hEnd c).symm
  refine ⟨order.map Prod.fst, ?_, node_count hNd hMem⟩
  simpa [hStart, hFinal] using suffixRun order [] rfl

/-- Exact phase decomposition with concrete net-displacement middle test. -/
theorem counts_iff_actual_phase_formula (need delta : A → Point) (p : ℤ)
    (needBound : ∀ a c, need a c ≤ p) (deltaBound : ∀ a c, |delta a c| ≤ p)
    (start : Point) (job : A → Prop) (target : A → ℕ) :
    let region := high ((Fintype.card A + 1 : ℤ)*p)
    let move := step need delta
    (∃ t w, GuardedPath.Run move start w t ∧ ∀ a, job a → w.count a = target a) ↔
    (∃ t w, GuardedPath.Low move region start w t ∧ ∀ a, job a → w.count a = target a) ∨
    (∃ (first last t : Point) (front back : List A) (mid : A → ℕ),
      GuardedPath.First move region start front first ∧ GuardedPath.Last move region last back t ∧
      net delta first last mid ∧ ∀ a, job a → front.count a + mid a + back.count a = target a) := by
  dsimp only
  exact GuardedPath.counts_iff_phase_join _ _ start job target (net delta)
    (fun hs ht hb => run_of_net p needBound deltaBound hs ht hb)
    (fun _ _ hb => net_of_run hb)

end FlowMiddle

/-! Bounded job types, exact typed moves, and the source schedule-to-phase
theorem. This file follows ScheduleBridge and MiddleBridge. -/

namespace ThreeMachineFlowShop

abbrev Kind (p : ℕ) := Fin (p+1) × Fin (p+1) × Fin (p+1)

def asJob {p : ℕ} (t : Kind p) : Job := ⟨t.1.val,t.2.1.val,t.2.2.val⟩

theorem asJob_injective (p : ℕ) : Function.Injective (@asJob p) := by
  intro a b h
  have h₁ := congrArg Job.a h
  have h₂ := congrArg Job.b h
  have h₃ := congrArg Job.c h
  obtain ⟨a₁,a₂,a₃⟩ := a
  obtain ⟨b₁,b₂,b₃⟩ := b
  simp only [asJob] at h₁ h₂ h₃
  exact Prod.ext (Fin.ext (by exact_mod_cast h₁))
    (Prod.ext (Fin.ext (by exact_mod_cast h₂)) (Fin.ext (by exact_mod_cast h₃)))

def twice (a b : ℤ) : FlowMiddle.Point := fun i => if i = 0 then a else b

def need {p : ℕ} (label : Option (Kind p)) : FlowMiddle.Point :=
  match label with
  | none => twice 0 1
  | some t => twice (asJob t).a (asJob t).b

def effect {p : ℕ} (label : Option (Kind p)) : FlowMiddle.Point :=
  match label with
  | none => twice 1 (-1)
  | some t =>
    let j := asJob t
    twice (j.b-j.a) (j.c-j.b)

theorem move_bounds {p : ℕ} (label : Option (Kind p)) (i : Fin 2) :
    need label i ≤ (p+1 : ℤ) ∧ |effect label i| ≤ (p+1 : ℤ) := by
  cases label with
  | none =>
    fin_cases i <;> simp [twice,need,effect]
    positivity
  | some t =>
    have hA := t.1.isLt
    have hB := t.2.1.isLt
    have hC := t.2.2.isLt
    fin_cases i <;> simp [twice,need,effect,asJob,abs_le] <;> omega

def vec (x : Point) : FlowMiddle.Point := twice x.1 x.2
def pair (x : FlowMiddle.Point) : Point := (x 0,x 1)

theorem pair_vec (x : Point) : pair (vec x) = x := rfl

theorem vec_pair (x : FlowMiddle.Point) : vec (pair x) = x := by
  funext i
  fin_cases i <;> rfl

def typedWord {p : ℕ} (w : List (Option (Kind p))) : List (Kind p) := w.filterMap id

theorem count_typedWord {p : ℕ} (w : List (Option (Kind p))) (a : Kind p) :
    (typedWord w).count a = w.count (some a) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | none => simpa [typedWord, List.filterMap_cons] using ih
    | some b =>
      by_cases hab : a=b
      · subst b
        simp [typedWord] at ih ⊢
        exact ih
      · have hba : b ≠ a := Ne.symm hab
        simpa [typedWord, List.filterMap_cons, hab, hba] using ih

theorem lift_list {A B : Type} (f : A → B) (l : List B)
    (h : ∀ b ∈ l, ∃ a, f a = b) : ∃ w : List A, w.map f = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons b rest ih =>
    obtain ⟨a,ha⟩ := h b (by simp)
    obtain ⟨w,hw⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨a::w, by simp [ha,hw]⟩

theorem some_mem_jobs {j : Job} {w : List Label} (h : some j ∈ w) :
    j ∈ jobWord w := by
  apply List.mem_filterMap.mpr
  exact ⟨some j,h,rfl⟩

theorem project_jobs {p : ℕ} (w : List (Option (Kind p))) :
    jobWord (w.map (Option.map (@asJob p))) = (typedWord w).map asJob := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [jobWord,typedWord] at ih ⊢ <;> exact ih

theorem typed_from_untyped {p : ℕ} (w : List (Option (Kind p))) :
    ∀ s t, 0 ≤ s.1 →
      GuardedPath.Run labelledStep s (w.map (Option.map (@asJob p))) t →
      GuardedPath.Run (FlowMiddle.step (@need p) (@effect p)) (vec s) w (vec t) := by
  induction w with
  | nil =>
    intro s t _ run
    cases run
    exact .nil _
  | cons a tail ih =>
    intro s t hStart run
    cases run with
    | @cons _ _ u _ _ move rest =>
      have edge : FlowMiddle.step (@need p) (@effect p) (vec s) a (vec u) := by
        cases a with
        | none =>
          obtain ⟨hv,rfl⟩ := move
          intro i
          fin_cases i <;> simp [vec,twice,need,effect,hStart,hv]
          omega
        | some j =>
          obtain ⟨ha,hb,rfl⟩ := move
          intro i
          fin_cases i <;> simp [vec,twice,need,effect,ha,hb] <;> omega
      have hNext : 0 ≤ u.1 := by
        cases a with
        | none =>
          obtain ⟨_,rfl⟩ := move
          simp
          omega
        | some j =>
          obtain ⟨ha,_,rfl⟩ := move
          have hh : 0 ≤ (asJob j).b := by simp [asJob]
          simp
          omega
      exact .cons edge (ih _ _ hNext rest)

theorem untyped_from_typed {p : ℕ} {w : List (Option (Kind p))}
    {s t : FlowMiddle.Point} (run : GuardedPath.Run (FlowMiddle.step (@need p) (@effect p)) s w t) :
    GuardedPath.Run labelledStep (pair s) (w.map (Option.map (@asJob p))) (pair t) := by
  induction run with
  | nil => exact .nil _
  | @cons s a u tail t move _ ih =>
    have h₀ := move 0
    have h₁ := move 1
    refine .cons ?_ ih
    cases a with
    | none =>
      simp [twice,need,effect] at h₀ h₁
      exact ⟨h₁.1, Prod.ext h₀.2 (by change u 1 = s 1 - 1; omega)⟩
    | some j =>
      simp [twice,need,effect] at h₀ h₁
      exact ⟨h₀.1,h₁.1,Prod.ext (by change u 0 = s 0+(asJob j).b-(asJob j).a; omega)
        (by change u 1 = s 1+(asJob j).c-(asJob j).b; omega)⟩

/-- The exact job-count path condition for every list of bounded-size types. -/
theorem feasible_bounded_iff {p : ℕ} (jobs : List (Kind p)) (T : ℤ) :
    let actual := jobs.map asJob
    let start := vec (0,T-thirdLoad actual)
    (∃ order, order.Perm actual ∧ finish order 0 0 0 ≤ T) ↔
      thirdLoad actual ≤ T ∧ ∃ t word,
        GuardedPath.Run (FlowMiddle.step (@need p) (@effect p)) start word t ∧
          ∀ a : Kind p, word.count (some a) = jobs.count a := by
  dsimp only
  have hNonneg : ∀ j ∈ jobs.map asJob, 0 ≤ j.b := by
    intro j hj
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
    simp [asJob]
  rw [feasible_iff_labelled _ T hNonneg]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨t,w,hRun,hPerm⟩
    have lift : ∀ b ∈ w, ∃ a : Option (Kind p), Option.map asJob a = b := by
      intro b hb
      cases b with
      | none => exact ⟨none,rfl⟩
      | some j =>
        have hJob : j ∈ jobs.map asJob := hPerm.mem_iff.mp (some_mem_jobs hb)
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hJob
        exact ⟨some a,rfl⟩
    obtain ⟨coded,hCode⟩ := lift_list (Option.map asJob) w lift
    rw [← hCode] at hRun hPerm
    rw [project_jobs] at hPerm
    have hp := (List.map_perm_map_iff (asJob_injective p)).mp hPerm
    exact ⟨vec t,coded,typed_from_untyped coded _ _ (by simp) hRun,
      fun a => (count_typedWord coded a).symm.trans ((List.perm_iff_count.mp hp) a)⟩
  · rintro ⟨t,w,hRun,hCount⟩
    have hPerm : (typedWord w).Perm jobs := List.perm_iff_count.mpr
      (fun a => (count_typedWord w a).trans (hCount a))
    refine ⟨pair t,w.map (Option.map asJob), ?_, ?_⟩
    · simpa only [pair_vec] using untyped_from_typed hRun
    · rw [project_jobs]
      exact hPerm.map asJob

end ThreeMachineFlowShop

namespace ThreeMachineFlowShop

def prescribed {p : ℕ} (jobs : List (Kind p)) (label : Option (Kind p)) : ℕ :=
  match label with
  | none => 0
  | some a => jobs.count a

/-- Exact two-phase plus middle-count criterion for the scheduling threshold.
All transition types and all guard bounds are fixed by the parameter p. -/
theorem actual_schedule_iff_phase_plan {p : ℕ} (jobs : List (Kind p)) (T : ℤ) :
    let actual := jobs.map asJob
    let start := vec (0,T-thirdLoad actual)
    let move := FlowMiddle.step (@need p) (@effect p)
    let high := FlowMiddle.high ((Fintype.card (Option (Kind p)) + 1 : ℤ) * (p+1))
    (∃ order, order.Perm actual ∧ finish order 0 0 0 ≤ T) ↔
    thirdLoad actual ≤ T ∧
    ((∃ t w, GuardedPath.Low move high start w t ∧
      ∀ a : Kind p, w.count (some a) = jobs.count a) ∨
    (∃ (first last t : FlowMiddle.Point) (front back : List (Option (Kind p))) (mid : Option (Kind p) → ℕ),
      GuardedPath.First move high start front first ∧ GuardedPath.Last move high last back t ∧
      FlowMiddle.net (@effect p) first last mid ∧
      ∀ a : Kind p, front.count (some a) + mid (some a) + back.count (some a) = jobs.count a)) := by
  dsimp only
  have hBounded := feasible_bounded_iff jobs T
  dsimp only at hBounded
  rw [hBounded]
  have hCount (g : Option (Kind p) → ℕ) :
      (∀ a, a.isSome = true → g a = prescribed jobs a) ↔
      (∀ a : Kind p, g (some a) = jobs.count a) := by
    constructor
    · intro h a
      exact h (some a) rfl
    · intro h a ha
      cases a with
      | none => cases ha
      | some b => exact h b
  have hBeq : (@instBEqOfDecidableEq (Option (Kind p)) inferInstance) =
      (inferInstance : BEq (Option (Kind p))) := by
    have extBEq (u v : BEq (Option (Kind p)))
        (h : ∀ a b, @BEq.beq _ u a b = @BEq.beq _ v a b) : u = v := by
      cases u
      cases v
      congr 1
      exact funext (fun a => funext (h a))
    apply extBEq
    intro a b
    apply Bool.eq_iff_iff.mpr
    exact (@beq_iff_eq _ (instBEqOfDecidableEq : BEq (Option (Kind p))) inferInstance a b).trans
      (@beq_iff_eq _ (inferInstance : BEq (Option (Kind p))) inferInstance a b).symm
  have phase := FlowMiddle.counts_iff_actual_phase_formula (@need p) (@effect p) (p+1)
    (fun a i => (move_bounds a i).1) (fun a i => (move_bounds a i).2)
    (vec (0,T-thirdLoad (jobs.map asJob))) (fun a => a.isSome = true) (prescribed jobs)
  dsimp only at phase
  rw [hBeq] at phase
  simp only [hCount] at phase
  exact and_congr_right (fun _ => phase)

end ThreeMachineFlowShop

/-! The packing inequalities and left-justified recurrences behind three-machine
permutation dominance. -/

namespace ThreeMachinePermutation

structure Interval where
  start : ℤ
  finish : ℤ

def Interval.length (x : Interval) : ℤ := x.finish - x.start

def Interval.separate (x y : Interval) : Prop :=
  x.finish ≤ y.start ∨ y.finish ≤ x.start

def Interval.earlier (x y : Interval) : Prop :=
  x.start < y.start ∨ (x.start = y.start ∧ x.finish ≤ y.finish)

instance (x y : Interval) : Decidable (x.earlier y) := by
  unfold Interval.earlier
  infer_instance

theorem Interval.earlier_trans {x y z : Interval} (hxy : x.earlier y) (hyz : y.earlier z) :
    x.earlier z := by
  unfold Interval.earlier at *
  omega

theorem Interval.earlier_total (x y : Interval) : x.earlier y ∨ y.earlier x := by
  unfold Interval.earlier
  omega

theorem Interval.finished_before {x y : Interval} (order : x.earlier y)
    (separate : x.separate y) (duration : y.start ≤ y.finish) : x.finish ≤ y.start := by
  unfold Interval.earlier at order
  unfold Interval.separate at separate
  omega

def load (xs : List Interval) : ℤ := (xs.map Interval.length).sum

theorem sorted_packing (xs : List Interval) :
    ∀ (lower upper : ℤ),
      lower ≤ upper →
      xs.Pairwise Interval.earlier →
      xs.Pairwise Interval.separate →
      (∀ x ∈ xs, x.start ≤ x.finish ∧ lower ≤ x.start ∧ x.finish ≤ upper) →
      load xs ≤ upper-lower := by
  induction xs with
  | nil =>
    intro lower upper h _ _ _
    simp [load]
    omega
  | cons x tail ih =>
    intro lower upper h hSorted hSep hUnit
    rw [List.pairwise_cons] at hSorted hSep
    have hx := hUnit x (by simp)
    have ht : ∀ y ∈ tail, y.start ≤ y.finish ∧ x.finish ≤ y.start ∧ y.finish ≤ upper := by
      intro y hy
      have good := hUnit y (List.mem_cons_of_mem _ hy)
      have hStarts := hSorted.1 y hy
      have hSeparation := hSep.1 y hy
      exact ⟨good.1, Interval.finished_before hStarts hSeparation good.1, good.2.2⟩
    have hTail := ih x.finish upper hx.2.2 hSorted.2 hSep.2 ht
    change x.length + load tail ≤ upper - lower
    dsimp [Interval.length]
    omega

theorem packing (xs : List Interval) (lower upper : ℤ)
    (hRange : lower ≤ upper)
    (hSep : xs.Pairwise Interval.separate)
    (hUnit : ∀ x ∈ xs, x.start ≤ x.finish ∧ lower ≤ x.start ∧ x.finish ≤ upper) :
    load xs ≤ upper - lower := by
  let ys := xs.mergeSort (fun x y => decide (x.earlier y))
  have hPerm : ys.Perm xs := List.mergeSort_perm _ _
  have hSort : ys.Pairwise Interval.earlier := by
    have hSortB := List.pairwise_mergeSort
      (le := fun (x y : Interval) => decide (x.earlier y))
      (by
        intro x y z hxy hyz
        exact decide_eq_true (Interval.earlier_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz)))
      (by
        intro x y
        simpa [decide_eq_true_eq] using Interval.earlier_total x y) xs
    simpa [ys] using hSortB
  have hSep' : ys.Pairwise Interval.separate := by
    apply (hPerm.pairwise_iff ?_).mpr hSep
    intro x y h
    exact h.symm
  have hUnit' : ∀ x ∈ ys, x.start ≤ x.finish ∧ lower ≤ x.start ∧ x.finish ≤ upper :=
    fun x hx => hUnit x (hPerm.mem_iff.mp hx)
  have hLoad : load ys = load xs := (hPerm.map Interval.length).sum_eq
  exact hLoad ▸ sorted_packing ys lower upper hRange hSort hSep' hUnit'

structure TimedJob where
  first : Interval
  second : Interval
  third : Interval

def thirdLoad (jobs : List TimedJob) : ℤ := load (jobs.map TimedJob.third)

def finish (jobs : List TimedJob) (a b c : ℤ) : ℤ :=
  match jobs with
  | [] => c
  | j :: tail =>
      let ea := a + j.first.length
      let eb := max b ea + j.second.length
      let ec := max c eb + j.third.length
      finish tail ea eb ec

/-- The numerical inequalities needed by the earliest common-order schedule. -/
def BWindows (bound : ℤ) : List TimedJob → ℤ → ℤ → Prop
  | [], _, _ => True
  | j :: tail, firstUsed, secondDone =>
      firstUsed+j.first.length ≤ j.second.start ∧
      secondDone ≤ j.second.start ∧
      j.second.finish + thirdLoad (j :: tail) ≤ bound ∧
      BWindows bound tail (firstUsed+j.first.length) j.second.finish

theorem finish_from_windows (bound : ℤ) (jobs : List TimedJob) :
    ∀ a b c secondDone,
      b ≤ secondDone → c + thirdLoad jobs ≤ bound →
      BWindows bound jobs a secondDone → finish jobs a b c ≤ bound := by
  induction jobs with
  | nil =>
    intro a b c secondDone hb hc hw
    simpa [thirdLoad, load, finish] using hc
  | cons j tail ih =>
    intro a b c secondDone hb hc hw
    obtain ⟨hA, hB, hC, hTail⟩ := hw
    let ea := a+j.first.length
    let eb := max b ea + j.second.length
    let ec := max c eb + j.third.length
    have hEB : eb ≤ j.second.finish := by
      dsimp [eb, Interval.length]
      have hBefore : max b ea ≤ j.second.start :=
        max_le (hb.trans hB) hA
      omega
    have hLoad : thirdLoad (j :: tail) = j.third.length+thirdLoad tail := rfl
    rw [hLoad] at hc hC
    have hEC : ec + thirdLoad tail ≤ bound := by
      have hWindow := max_le (show c ≤ bound-j.third.length-thirdLoad tail by omega)
        (show eb ≤ bound-j.third.length-thirdLoad tail by omega)
      dsimp [ec]
      omega
    exact ih ea eb ec j.second.finish hEB hEC hTail

def TimedJob.legal (bound : ℤ) (j : TimedJob) : Prop :=
  0 ≤ j.first.start ∧ j.first.start ≤ j.first.finish ∧
  j.first.finish ≤ j.second.start ∧ j.second.start ≤ j.second.finish ∧
  j.second.finish ≤ j.third.start ∧ j.third.start ≤ j.third.finish ∧ j.third.finish ≤ bound

def middleSequence (jobs : List TimedJob) : Prop :=
  jobs.Pairwise fun x y => x.second.finish ≤ y.second.start

theorem windows_of_schedule (bound : ℤ) (rest : List TimedJob) :
    ∀ before previous,
      middleSequence (before ++ rest) →
      ((before ++ rest).map TimedJob.first).Pairwise Interval.separate →
      ((before ++ rest).map TimedJob.third).Pairwise Interval.separate →
      (∀ j ∈ before ++ rest, j.legal bound) →
      (∀ j ∈ rest, previous ≤ j.second.start) →
      BWindows bound rest (load (before.map TimedJob.first)) previous := by
  induction rest with
  | nil => simp [BWindows]
  | cons j tail ih =>
    intro before previous hB hA hC hLegal hPrev
    have hj := hLegal j (by simp [List.mem_append])
    unfold TimedJob.legal at hj
    have hPrefix : List.Sublist (before ++ [j]) (before ++ (j::tail)) :=
      (List.Sublist.cons_cons j (List.nil_sublist tail)).append_left before
    have hAList : ((before ++ [j]).map TimedJob.first).Pairwise Interval.separate :=
      hA.sublist (hPrefix.map _)
    have hBOpen := hB
    unfold middleSequence at hBOpen
    rw [List.pairwise_append, List.pairwise_cons] at hBOpen
    have hTimeA : ∀ x ∈ (before ++ [j]).map TimedJob.first,
        x.start ≤ x.finish ∧ 0 ≤ x.start ∧ x.finish ≤ j.second.start := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have hIn : k ∈ before ++ (j::tail) := hPrefix.subset hk
      have hLegalK := hLegal k hIn
      unfold TimedJob.legal at hLegalK
      rcases List.mem_append.mp hk with hOld | hCurrent
      · have hF := hBOpen.2.2 k hOld j (by simp)
        exact ⟨hLegalK.2.1, hLegalK.1, by omega⟩
      · simp at hCurrent
        subst k
        exact ⟨hj.2.1, hj.1, hj.2.2.1⟩
    have hFinishA := packing _ 0 j.second.start (by omega) hAList hTimeA
    have hASum : load (before.map TimedJob.first) + j.first.length ≤ j.second.start := by
      simpa [load, List.sum_append, List.map_append] using hFinishA
    have hCSuffix : ((j::tail).map TimedJob.third).Pairwise Interval.separate := by
      rw [List.map_append, List.pairwise_append] at hC
      exact hC.2.1
    have hTimeC : ∀ x ∈ (j::tail).map TimedJob.third,
        x.start ≤ x.finish ∧ j.second.finish ≤ x.start ∧ x.finish ≤ bound := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have hLegalK := hLegal k (List.mem_append_right _ hk)
      unfold TimedJob.legal at hLegalK
      have hStart : j.second.finish ≤ k.third.start := by
        rcases List.mem_cons.mp hk with he | hl
        · subst k
          exact hj.2.2.2.2.1
        · have hF := hBOpen.2.1.1 k hl
          omega
      exact ⟨hLegalK.2.2.2.2.2.1, hStart, hLegalK.2.2.2.2.2.2⟩
    have hFinishC := packing _ j.second.finish bound (by omega) hCSuffix hTimeC
    have hRemaining : j.second.finish + thirdLoad (j::tail) ≤ bound := by
      change load ((j::tail).map TimedJob.third) ≤ bound-j.second.finish at hFinishC
      unfold thirdLoad
      omega
    refine ⟨hASum, hPrev j (by simp), hRemaining, ?_⟩
    have hTail := ih (before ++ [j]) j.second.finish
      (by simpa [List.append_assoc] using hB)
      (by simpa [List.append_assoc] using hA)
      (by simpa [List.append_assoc] using hC)
      (by simpa [List.append_assoc] using hLegal)
      (fun k hk => hBOpen.2.1.1 k hk)
    simpa [load, List.map_append, List.sum_append] using hTail

theorem common_order_feasible (bound : ℤ) (jobs : List TimedJob)
    (hBound : 0 ≤ bound) (hB : middleSequence jobs)
    (hA : (jobs.map TimedJob.first).Pairwise Interval.separate)
    (hC : (jobs.map TimedJob.third).Pairwise Interval.separate)
    (hLegal : ∀ j ∈ jobs, j.legal bound) :
    finish jobs 0 0 0 ≤ bound := by
  have hPrev : ∀ j ∈ jobs, 0 ≤ j.second.start := by
    intro j hj
    have h := hLegal j hj
    unfold TimedJob.legal at h
    omega
  have hW := windows_of_schedule bound jobs [] 0
    (by simpa using hB) (by simpa using hA) (by simpa using hC) (by simpa using hLegal) hPrev
  have hTotal : thirdLoad jobs ≤ bound := by
    have h := packing (jobs.map TimedJob.third) 0 bound hBound hC (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hp := hLegal j hj
      unfold TimedJob.legal at hp
      exact ⟨hp.2.2.2.2.2.1, by omega, hp.2.2.2.2.2.2⟩)
    simpa [thirdLoad] using h
  exact finish_from_windows bound jobs 0 0 0 0 (by omega)
    (by simpa using hTotal) (by simpa [load] using hW)

/-- Any valid integer-time schedule with nonnegative operation times has a
permutation schedule no longer than it. -/
theorem exists_common_order (bound : ℤ) (jobs : List TimedJob)
    (hBound : 0 ≤ bound)
    (hA : (jobs.map TimedJob.first).Pairwise Interval.separate)
    (hB : (jobs.map TimedJob.second).Pairwise Interval.separate)
    (hC : (jobs.map TimedJob.third).Pairwise Interval.separate)
    (hLegal : ∀ j ∈ jobs, j.legal bound) :
    ∃ order : List TimedJob, order.Perm jobs ∧ finish order 0 0 0 ≤ bound := by
  let ys := jobs.mergeSort (fun x y => decide (x.second.earlier y.second))
  have hPerm : ys.Perm jobs := List.mergeSort_perm _ _
  have hSort : ys.Pairwise (fun x y => x.second.earlier y.second) := by
    simpa [ys] using List.pairwise_mergeSort
      (le := fun (x y : TimedJob) => decide (x.second.earlier y.second))
      (by
        intro x y z hxy hyz
        simpa using Interval.earlier_trans
          (of_decide_eq_true hxy : x.second.earlier y.second)
          (of_decide_eq_true hyz : y.second.earlier z.second))
      (by
        intro x y
        simpa [decide_eq_true_eq] using Interval.earlier_total x.second y.second) jobs
  have sep : ∀ f : TimedJob → Interval, (jobs.map f).Pairwise Interval.separate →
      (ys.map f).Pairwise Interval.separate := by
    intro f hSep
    exact ((hPerm.map f).pairwise_iff (fun h => h.symm)).mpr hSep
  have hB' := sep TimedJob.second hB
  rw [List.pairwise_map] at hB'
  have hValid : ∀ j ∈ ys, j.legal bound := fun j hj => hLegal j (hPerm.mem_iff.mp hj)
  have hSequence : middleSequence ys := by
    unfold middleSequence
    have both :
        ys.Pairwise (fun x y => x.second.earlier y.second ∧ Interval.separate x.second y.second) :=
      hSort.and hB'
    have hWhere :
        ys.Pairwise (fun _ y => y.second.start ≤ y.second.finish) := by
      apply List.pairwise_of_forall_mem_list
      intro x hx y hy
      exact (hValid y hy).2.2.2.1
    exact (both.and hWhere).imp (fun h => by
      obtain ⟨⟨hs, hp⟩, hd⟩ := h
      exact Interval.finished_before hs hp hd)
  exact ⟨ys, hPerm, common_order_feasible bound ys hBound hSequence
    (sep TimedJob.first hA) (sep TimedJob.third hC) hValid⟩

end ThreeMachinePermutation

/-! Flooring schedules with integral operation lengths preserves all constraints. -/

namespace ThreeMachineRealSchedule

open ThreeMachinePermutation

structure Operation (K : Type) where
  start : K
  duration : ℤ

variable {K : Type} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

def Operation.stop (x : Operation K) : K := x.start + (x.duration : K)

def Operation.round (x : Operation K) : Interval :=
  ⟨⌊x.start⌋, ⌊x.start⌋ + x.duration⟩

theorem Operation.round_stop (x : Operation K) : x.round.finish = ⌊x.stop⌋ := by
  simp [Operation.round, Operation.stop]

omit [IsStrictOrderedRing K] in
theorem Operation.round_length (x : Operation K) : x.round.length = x.duration := by
  simp [Operation.round, Interval.length]

def Operation.separate (x y : Operation K) : Prop :=
  x.stop ≤ y.start ∨ y.stop ≤ x.start

theorem Operation.round_separate {x y : Operation K} (h : x.separate y) :
    x.round.separate y.round := by
  rw [Interval.separate, x.round_stop, y.round_stop]
  exact h.imp (fun h => Int.floor_mono h) (fun h => Int.floor_mono h)

structure ScheduledJob (K : Type) where
  first : Operation K
  second : Operation K
  third : Operation K

def ScheduledJob.round (j : ScheduledJob K) : TimedJob :=
  ⟨j.first.round, j.second.round, j.third.round⟩

def ScheduledJob.job (j : ScheduledJob K) : ThreeMachineFlowShop.Job :=
  ⟨j.first.duration, j.second.duration, j.third.duration⟩

def ScheduledJob.legal (bound : ℤ) (j : ScheduledJob K) : Prop :=
  0 ≤ j.first.start ∧ 0 ≤ j.first.duration ∧
  j.first.stop ≤ j.second.start ∧ 0 ≤ j.second.duration ∧
  j.second.stop ≤ j.third.start ∧ 0 ≤ j.third.duration ∧ j.third.stop ≤ (bound : K)

theorem ScheduledJob.round_legal {bound : ℤ} {j : ScheduledJob K} (h : j.legal bound) :
    j.round.legal bound := by
  obtain ⟨h0,hA,hAB,hB,hBC,hC,hT⟩ := h
  unfold TimedJob.legal ScheduledJob.round
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · change 0 ≤ ⌊j.first.start⌋
    exact Int.floor_nonneg.mpr h0
  · change ⌊j.first.start⌋ ≤ ⌊j.first.start⌋ + j.first.duration
    omega
  · rw [j.first.round_stop]
    exact Int.floor_mono hAB
  · change ⌊j.second.start⌋ ≤ ⌊j.second.start⌋ + j.second.duration
    omega
  · rw [j.second.round_stop]
    exact Int.floor_mono hBC
  · change ⌊j.third.start⌋ ≤ ⌊j.third.start⌋ + j.third.duration
    omega
  · rw [j.third.round_stop]
    simpa only [Int.floor_intCast] using Int.floor_mono hT

def durations (j : TimedJob) : ThreeMachineFlowShop.Job :=
  ⟨j.first.length,j.second.length,j.third.length⟩

omit [IsStrictOrderedRing K] in
theorem ScheduledJob.round_durations (j : ScheduledJob K) :
    durations j.round = j.job := by
  simp [durations,ScheduledJob.round,ScheduledJob.job,Operation.round_length]

theorem finish_durations (jobs : List TimedJob) (a b c : ℤ) :
    ThreeMachineFlowShop.finish (jobs.map durations) a b c = finish jobs a b c := by
  induction jobs generalizing a b c with
  | nil => rfl
  | cons j rest ih => exact ih _ _ _

/-- Every arbitrary real-time feasible schedule gives a feasible permutation of the input jobs. -/
theorem real_schedule_gives_permutation (bound : ℤ) (jobs : List (ScheduledJob K))
    (hBound : 0 ≤ bound)
    (hA : (jobs.map ScheduledJob.first).Pairwise Operation.separate)
    (hB : (jobs.map ScheduledJob.second).Pairwise Operation.separate)
    (hC : (jobs.map ScheduledJob.third).Pairwise Operation.separate)
    (hLegal : ∀ j ∈ jobs, j.legal bound) :
    ∃ order : List ThreeMachineFlowShop.Job, order.Perm (jobs.map ScheduledJob.job) ∧
      ThreeMachineFlowShop.finish order 0 0 0 ≤ bound := by
  have hSep (a : ScheduledJob K → Operation K) (b : TimedJob → Interval)
      (hf : ∀ j, b j.round = (a j).round)
      (h : (jobs.map a).Pairwise Operation.separate) :
      ((jobs.map ScheduledJob.round).map b).Pairwise Interval.separate := by
    rw [List.pairwise_map] at h
    simp only [List.map_map, List.pairwise_map, Function.comp_apply, hf]
    exact h.imp (fun hh => Operation.round_separate hh)
  obtain ⟨order,hPerm,hFinish⟩ := exists_common_order bound (jobs.map ScheduledJob.round) hBound
    (hSep _ _ (fun _ => rfl) hA) (hSep _ _ (fun _ => rfl) hB) (hSep _ _ (fun _ => rfl) hC)
    (by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      exact ScheduledJob.round_legal (hLegal k hk))
  refine ⟨order.map durations,?_ ,?_⟩
  · simpa [List.map_map, Function.comp_def, ScheduledJob.round_durations] using hPerm.map durations
  · simpa only [finish_durations] using hFinish

def build : List ThreeMachineFlowShop.Job → ℤ → ℤ → ℤ → List (ScheduledJob K)
  | [], _, _, _ => []
  | j :: jobs, a, b, c =>
      let sb := max b (a+j.a)
      let sc := max c (sb+j.b)
      ⟨⟨(a : K),j.a⟩, ⟨(sb : K),j.b⟩, ⟨(sc : K),j.c⟩⟩ ::
        build jobs (a+j.a) (sb+j.b) (sc+j.c)

def nonnegative (j : ThreeMachineFlowShop.Job) : Prop :=
  0 ≤ j.a ∧ 0 ≤ j.b ∧ 0 ≤ j.c

theorem build_spec (order : List ThreeMachineFlowShop.Job)
    (hPositive : ∀ j ∈ order, nonnegative j) (bound a b c : ℤ)
    (hA : 0 ≤ a) (hFinish : ThreeMachineFlowShop.finish order a b c ≤ bound) :
    let schedule : List (ScheduledJob K) := build order a b c
    schedule.map ScheduledJob.job = order ∧ c ≤ bound ∧
      (schedule.map ScheduledJob.first).Pairwise Operation.separate ∧
      (schedule.map ScheduledJob.second).Pairwise Operation.separate ∧
      (schedule.map ScheduledJob.third).Pairwise Operation.separate ∧
      (∀ j ∈ schedule, (a : K) ≤ j.first.start ∧
        (b : K) ≤ j.second.start ∧ (c : K) ≤ j.third.start ∧ j.legal bound) := by
  induction order generalizing a b c with
  | nil =>
    simpa [build,ThreeMachineFlowShop.finish] using hFinish
  | cons j jobs ih =>
    let sb := max b (a+j.a)
    let sc := max c (sb+j.b)
    let first : ScheduledJob K := ⟨⟨(a : K),j.a⟩,⟨(sb : K),j.b⟩,⟨(sc : K),j.c⟩⟩
    let rest : List (ScheduledJob K) := build jobs (a+j.a) (sb+j.b) (sc+j.c)
    obtain ⟨pa,pb,pc⟩ := hPositive j (by simp)
    have secondReady : a+j.a ≤ sb := le_max_right _ _
    have secondFree : b ≤ sb := le_max_left _ _
    have thirdReady : sb+j.b ≤ sc := le_max_right _ _
    have thirdFree : c ≤ sc := le_max_left _ _
    have hTail : ∀ k ∈ jobs, nonnegative k := fun k hk => hPositive k (by simp [hk])
    obtain ⟨hJobs,hDone,hS1,hS2,hS3,hTimes⟩ :=
      ih hTail (a+j.a) (sb+j.b) (sc+j.c) (by omega) hFinish
    change (first :: rest).map ScheduledJob.job = j :: jobs ∧ c ≤ bound ∧
      ((first :: rest).map ScheduledJob.first).Pairwise Operation.separate ∧
      ((first :: rest).map ScheduledJob.second).Pairwise Operation.separate ∧
      ((first :: rest).map ScheduledJob.third).Pairwise Operation.separate ∧ _
    have hFirstLegal : first.legal bound := by
      refine ⟨?_,pa,?_,pb,?_,pc,?_⟩
      · change (0 : K) ≤ (a : K)
        exact_mod_cast hA
      · change ((a : K) + (j.a : K)) ≤ (sb : K)
        exact_mod_cast secondReady
      · change ((sb : K) + (j.b : K)) ≤ (sc : K)
        exact_mod_cast thirdReady
      · change ((sc : K) + (j.c : K)) ≤ (bound : K)
        exact_mod_cast hDone
    have hStop1 : first.first.stop = ((a+j.a : ℤ) : K) := by simp [first,Operation.stop]
    have hStop2 : first.second.stop = ((sb+j.b : ℤ) : K) := by simp [first,Operation.stop]
    have hStop3 : first.third.stop = ((sc+j.c : ℤ) : K) := by simp [first,Operation.stop]
    refine ⟨?_,by omega, ?_,?_,?_,?_⟩
    · rw [List.map_cons]
      congr 1
    · rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,hS1⟩
      intro k hk
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
      exact .inl (hStop1 ▸ (hTimes x hx).1)
    · rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,hS2⟩
      intro k hk
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
      exact .inl (hStop2 ▸ (hTimes x hx).2.1)
    · rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,hS3⟩
      intro k hk
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
      exact .inl (hStop3 ▸ (hTimes x hx).2.2.1)
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        refine ⟨le_rfl,?_,?_,hFirstLegal⟩
        · change (b : K) ≤ (sb : K)
          exact_mod_cast secondFree
        · change (c : K) ≤ (sc : K)
          exact_mod_cast thirdFree
      · obtain ⟨ha,hb,hc,hl⟩ := hTimes x hx
        have ha0 : (a : K) ≤ ((a+j.a : ℤ) : K) := by exact_mod_cast (show a ≤ a+j.a by omega)
        have hb0 : (b : K) ≤ ((sb+j.b : ℤ) : K) := by exact_mod_cast (show b ≤ sb+j.b by omega)
        have hc0 : (c : K) ≤ ((sc+j.c : ℤ) : K) := by exact_mod_cast (show c ≤ sc+j.c by omega)
        exact ⟨ha0.trans ha,hb0.trans hb,hc0.trans hc,hl⟩

/-- Source-level feasibility for an input multiset and a fixed deadline. -/
def feasible {K : Type} [Ring K] [LinearOrder K] (jobs : List ThreeMachineFlowShop.Job)
    (bound : ℤ) : Prop :=
  ∃ schedule : List (ScheduledJob K),
    (schedule.map ScheduledJob.job).Perm jobs ∧
    (schedule.map ScheduledJob.first).Pairwise Operation.separate ∧
    (schedule.map ScheduledJob.second).Pairwise Operation.separate ∧
    (schedule.map ScheduledJob.third).Pairwise Operation.separate ∧
    ∀ j ∈ schedule, j.legal bound

theorem feasible_iff_permutation (jobs : List ThreeMachineFlowShop.Job) (bound : ℤ)
    (hBound : 0 ≤ bound) (hPositive : ∀ j ∈ jobs, nonnegative j) :
    feasible (K := K) jobs bound ↔
      ∃ order, order.Perm jobs ∧ ThreeMachineFlowShop.finish order 0 0 0 ≤ bound := by
  constructor
  · rintro ⟨schedule,hInput,hA,hB,hC,hLegal⟩
    obtain ⟨order,hPerm,hFinish⟩ :=
      real_schedule_gives_permutation bound schedule hBound hA hB hC hLegal
    exact ⟨order,hPerm.trans hInput,hFinish⟩
  · rintro ⟨order,hPerm,hFinish⟩
    have hAll : ∀ j ∈ order, nonnegative j := fun j hj => hPositive j (hPerm.mem_iff.mp hj)
    obtain ⟨hJobs,_,hA,hB,hC,hLegal⟩ :=
      build_spec (K := K) order hAll bound 0 0 0 le_rfl hFinish
    refine ⟨build order 0 0 0,?_ ,hA,hB,hC,fun j hj => (hLegal j hj).2.2.2⟩
    rw [hJobs]
    exact hPerm

end ThreeMachineRealSchedule
/-! Exact equivalence to the phase plan for arbitrary real start times. -/

namespace ThreeMachineFlowShop

variable {K : Type} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- The nonnegative-duration three-machine instance has a feasible real-time
schedule exactly when its guarded phase and middle-count constraints hold. -/
theorem source_feasible_iff_phase_plan {p : ℕ} (jobs : List (Kind p)) (T : ℤ)
    (hT : 0 ≤ T) (hDurations : ∀ j ∈ jobs.map asJob, ThreeMachineRealSchedule.nonnegative j) :
    let actual := jobs.map asJob
    let start := vec (0,T-thirdLoad actual)
    let move := FlowMiddle.step (@need p) (@effect p)
    let high := FlowMiddle.high ((Fintype.card (Option (Kind p)) + 1 : ℤ) * (p+1))
    ThreeMachineRealSchedule.feasible (K := K) actual T ↔
    thirdLoad actual ≤ T ∧
    ((∃ t w, GuardedPath.Low move high start w t ∧
       ∀ a : Kind p, w.count (some a) = jobs.count a) ∨
    (∃ (first last t : FlowMiddle.Point) (front back : List (Option (Kind p))) (mid : Option (Kind p) → ℕ),
      GuardedPath.First move high start front first ∧ GuardedPath.Last move high last back t ∧
      FlowMiddle.net (@effect p) first last mid ∧
      ∀ a : Kind p, front.count (some a) + mid (some a) + back.count (some a) = jobs.count a)) := by
  exact (ThreeMachineRealSchedule.feasible_iff_permutation _ T hT hDurations).trans
    (actual_schedule_iff_phase_plan jobs T)

end ThreeMachineFlowShop

/-! The balanced grammar's semantics for arbitrary one-counter control graphs. -/

namespace CounterGrammar

inductive Action
  | stay | zero | push | pop
  deriving DecidableEq

structure Edge (Q A : Type) where
  source : Q
  target : Q
  action : Action
  label : A

def Action.step : Action → ℕ → ℕ → Prop
  | .stay, h, k => h = k
  | .zero, h, k => h = 0 ∧ k = 0
  | .push, h, k => k = h+1
  | .pop, h, k => h = k+1

variable {Q A : Type}

inductive Trace (allowed : Edge Q A → Prop) (base : ℕ) :
    Q → ℕ → List (Edge Q A) → Q → ℕ → Prop
  | nil {q h} : base ≤ h → Trace allowed base q h [] q h
  | cons {edge w t h k l} : allowed edge → base ≤ h →
      edge.action.step h k → Trace allowed base edge.target k w t l →
      Trace allowed base edge.source h (edge::w) t l

inductive Grammar (allowed : Edge Q A → Prop) :
    Bool → Q → List (Edge Q A) → Q → Prop
  | nil (positive q) : Grammar allowed positive q [] q
  | same {positive edge w t} : allowed edge →
      (edge.action = .stay ∨ (edge.action = .zero ∧ positive = false)) →
      Grammar allowed positive edge.target w t →
      Grammar allowed positive edge.source (edge::w) t
  | bracket {positive push pop inner back t} :
      allowed push → allowed pop → push.action = .push → pop.action = .pop →
      Grammar allowed true push.target inner pop.source →
      Grammar allowed positive pop.target back t →
      Grammar allowed positive push.source (push :: (inner ++ pop :: back)) t

variable (allowed : Edge Q A → Prop)

theorem Trace.append {base s t u h k l front back}
    (hf : Trace allowed base s h front t k)
    (hb : Trace allowed base t k back u l) :
    Trace allowed base s h (front ++ back) u l := by
  induction hf with
  | nil => exact hb
  | cons han hh hs _ ih => exact .cons han hh hs (ih hb)

theorem Trace.start_ge {base s h w t k}
    (tr : Trace allowed base s h w t k) : base ≤ h := by
  cases tr <;> assumption

theorem Trace.weaken {base lower s h w t k}
    (tr : Trace allowed base s h w t k) (le : lower ≤ base) :
    Trace allowed lower s h w t k := by
  induction tr with
  | nil h => exact .nil (le.trans h)
  | cons a h step _ ih => exact .cons a (le.trans h) step ih

theorem Grammar.toTrace {positive s w t}
    (g : Grammar allowed positive s w t) :
    ∀ base : ℕ, positive = decide (0 < base) → Trace allowed base s base w t base := by
  induction g with
  | nil => exact fun _ _ => .nil le_rfl
  | @same positive edge w t hEdge hAct _ ih =>
    intro base hBase
    apply Trace.cons hEdge le_rfl _ (ih base hBase)
    rcases hAct with hAct | ⟨hAct, hFalse⟩
    · simp [hAct, Action.step]
    · simp [hFalse] at hBase
      have hZero : base = 0 := by omega
      simp [hAct, hZero, Action.step]
  | @bracket positive push pop inner back t hPush hPop hPlus hMinus _ _ iI iB =>
    intro base hBase
    have innerTrace := (iI (base+1) (by simp)).weaken allowed (Nat.le_succ base)
    have tailTrace := iB base hBase
    have fullTail : Trace allowed base pop.source (base+1) (pop :: back) t base :=
      .cons hPop (by omega) (by simp [hMinus, Action.step]) tailTrace
    exact .cons hPush le_rfl (by simp [hPlus, Action.step])
      (innerTrace.append allowed fullTail)

/-- Split at the first descent to the base. -/
theorem Trace.firstPop {base s h w t k}
    (tr : Trace allowed base s h w t k) (above : base < h) (hk : k = base) :
    ∃ (front : List (Edge Q A)) (edge : Edge Q A) (back : List (Edge Q A)),
      w = front ++ (edge :: back) ∧ allowed edge ∧ edge.action = .pop ∧
      Trace allowed (base+1) s h front edge.source (base+1) ∧
      Trace allowed base edge.target base back t base := by
  induction tr with
  | nil => omega
  | @cons first w t h j k hAllowed hs hAct ht ih =>
    by_cases hNext : j = base
    · subst j
      have hPop : first.action = .pop := by
        cases he : first.action <;> simp [he, Action.step] at hAct ⊢ <;> omega
      have hHeight : h = base+1 := by simpa [hPop, Action.step] using hAct
      subst h
      subst k
      exact ⟨[], first, w, rfl, hAllowed, hPop, .nil le_rfl, ht⟩
    · have hAbove : base < j := by
        have hBound := ht.start_ge allowed
        omega
      obtain ⟨front, edge, back, heq, ha, hp, hi, hBack⟩ := ih hAbove hk
      exact ⟨first :: front, edge, back, congrArg (List.cons first) heq, ha, hp,
        .cons hAllowed (by omega) hAct hi, hBack⟩

theorem Trace.toGrammar {base s w t} (tr : Trace allowed base s base w t base) :
    Grammar allowed (decide (0 < base)) s w t := by
  induction len : w.length using Nat.strong_induction_on generalizing base s w t with
  | ind n ih =>
    cases tr with
    | nil => exact .nil _ _
    | @cons edge tail t h k l hAllowed _ hAct hTail =>
      rcases hEdge : edge.action with _ | _ | _ | _
      · have hk : k = base := by simpa [hEdge, Action.step, eq_comm] using hAct
        subst k
        exact .same hAllowed (.inl hEdge) (ih _ (by simp at len; omega) hTail rfl)
      · have hZero : base = 0 ∧ k = 0 := by simpa [hEdge, Action.step] using hAct
        obtain ⟨hh, hk⟩ := hZero
        subst base
        subst k
        exact .same hAllowed (.inr ⟨hEdge, by simp⟩) (ih _ (by simp at len; omega) hTail rfl)
      · have hk : k = base+1 := by simpa [hEdge, Action.step] using hAct
        subst k
        obtain ⟨inner, pop, back, hsplit, hPop, hMinus, hInner, hBack⟩ :=
          hTail.firstPop allowed (by omega) rfl
        have hLenInner : inner.length < n := by
          simp [hsplit] at len
          omega
        have hLenBack : back.length < n := by
          simp [hsplit] at len
          omega
        rw [hsplit]
        exact .bracket hAllowed hPop hEdge hMinus
          (by simpa using ih _ hLenInner hInner rfl)
          (ih _ hLenBack hBack rfl)
      · have hk : base = k+1 := by simpa [hEdge, Action.step] using hAct
        have hs := hTail.start_ge allowed
        omega

theorem grammar_exact {base s w t} :
    Grammar allowed (decide (0 < base)) s w t ↔ Trace allowed base s base w t base :=
  ⟨fun g => g.toTrace allowed base rfl, fun tr => tr.toGrammar allowed⟩

end CounterGrammar
/-! Phase macros use disjoint internal control states. -/

namespace FlowMacroExpansion

open CounterGrammar

structure Macro (Q A : Type) where
  source : Q
  target : Q
  actions : List (Action × Option A)

variable {I Q A : Type} (macros : I → Macro Q A)

abbrev State := Q ⊕ ((i : I) × Fin (macros i).actions.length.succ)
abbrev Arc := Edge (State macros) (Option A)

def entry (i : I) : Arc macros :=
  ⟨.inl (macros i).source,.inr ⟨i,⟨0,Nat.zero_lt_succ _⟩⟩,.stay,none⟩

def operation (i : I) (idx : Fin (macros i).actions.length) : Arc macros :=
  ⟨.inr ⟨i,idx.castSucc⟩,.inr ⟨i,idx.succ⟩,
    ((macros i).actions.get idx).1,((macros i).actions.get idx).2⟩

def exit (i : I) : Arc macros :=
  ⟨.inr ⟨i,Fin.last _⟩,.inl (macros i).target,.stay,none⟩

inductive Expanded : Arc macros → Prop
  | entry (i : I) : Expanded (entry macros i)
  | operation (i : I) (idx : Fin (macros i).actions.length) : Expanded (operation macros i idx)
  | exit (i : I) : Expanded (exit macros i)

inductive ActionsRun : List (Action × Option A) → ℕ → ℕ → Prop
  | nil (h : ℕ) : ActionsRun [] h h
  | cons {act tail h top last} : act.1.step h top →
      ActionsRun tail top last → ActionsRun (act::tail) h last

abbrev projected (word : List (Arc macros)) : List A := word.filterMap Edge.label

private theorem list_drop_step (xs : List (Action × Option A)) (k : Fin xs.length) :
    xs.drop k.val = xs.get k :: xs.drop (k.val+1) := by
  simpa only [List.get_eq_getElem] using (List.drop_eq_getElem_cons (l := xs) k.isLt)

private theorem from_private_sound (i : I) (idx : Fin (macros i).actions.length.succ)
    (s t : ℕ) (effects : ActionsRun ((macros i).actions.drop idx.val) s t) :
    ∃ word, Trace (Expanded macros) 0 (.inr ⟨i,idx⟩) s word (.inl (macros i).target) t ∧
      projected macros word = ((macros i).actions.drop idx.val).filterMap Prod.snd := by
  induction height : ((macros i).actions.length-idx.val) using Nat.strong_induction_on
      generalizing idx s t with
  | ind k ih =>
    by_cases hLast : idx.val = (macros i).actions.length
    · have hIdx : idx = Fin.last _ := Fin.ext hLast
      subst idx
      simp [List.drop_length] at effects
      cases effects
      refine ⟨[exit macros i],?_,by simp [projected,exit]⟩
      exact Trace.cons (Expanded.exit (macros := macros) i) (Nat.zero_le _) rfl (.nil (Nat.zero_le _))
    · let next : Fin (macros i).actions.length := ⟨idx.val,by have h := idx.isLt; omega⟩
      have hPrevious : next.castSucc = idx := Fin.ext rfl
      have hDrop := list_drop_step (macros i).actions next
      rw [hDrop] at effects
      cases effects with
      | cons hMove tail =>
        obtain ⟨word,hTrace,hEmit⟩ := ih ((macros i).actions.length-next.succ.val)
          (by
            change (macros i).actions.length - (idx.val+1) < k
            have hi := idx.isLt
            omega)
          next.succ _ _ tail rfl
        refine ⟨operation macros i next :: word, ?_, ?_⟩
        · rw [← hPrevious]
          exact Trace.cons (Expanded.operation (macros := macros) i next) (Nat.zero_le _) hMove hTrace
        · rw [← hPrevious]
          change projected macros (operation macros i next :: word) =
            ((macros i).actions.drop next.val).filterMap Prod.snd
          calc
            _ = (((macros i).actions.get next) ::
                  (macros i).actions.drop (next.val+1)).filterMap Prod.snd := by
                change word.filterMap Edge.label = _ at hEmit
                simp only [projected,List.filterMap_cons,operation,hEmit]
                rfl
            _ = _ := congrArg (List.filterMap Prod.snd) hDrop.symm

/-- Executing a macro emits exactly its declared terminal sequence, including
the empty sequence on the private entry and exit. -/
theorem macro_sound (i : I) (s t : ℕ) (effects : ActionsRun (macros i).actions s t) :
    ∃ word, Trace (Expanded macros) 0 (.inl (macros i).source) s word
      (.inl (macros i).target) t ∧
      projected macros word = (macros i).actions.filterMap Prod.snd := by
  obtain ⟨word,trace,output⟩ := from_private_sound macros i ⟨0,Nat.zero_lt_succ _⟩ s t effects
  refine ⟨entry macros i :: word,Trace.cons (Expanded.entry (macros := macros) i) (Nat.zero_le _) rfl trace,?_⟩
  simpa [projected,entry] using output

private theorem trace_cases {p q : State macros} {s t : ℕ} {word : List (Arc macros)}
    (path : Trace (Expanded macros) 0 p s word q t) :
    (word = [] ∧ p = q ∧ s = t) ∨
    ∃ edge rest mid, word = edge :: rest ∧ Expanded macros edge ∧ edge.source = p ∧
      edge.action.step s mid ∧ Trace (Expanded macros) 0 edge.target mid rest q t := by
  cases path with
  | nil _ => exact .inl ⟨rfl,rfl,rfl⟩
  | cons hEdge _ hMove hRest => exact .inr ⟨_,_,_,rfl,hEdge,rfl,hMove,hRest⟩

private theorem external_shape {edge : Arc macros} {q : Q}
    (hUse : Expanded macros edge) (hSource : edge.source = .inl q) :
    ∃ i, edge = entry macros i ∧ (macros i).source = q := by
  cases hUse with
  | entry i => exact ⟨i,rfl,Sum.inl.inj hSource⟩
  | operation i idx => simp [operation] at hSource
  | exit i => simp [exit] at hSource

private theorem internal_shape {edge : Arc macros} {i : I}
    {idx : Fin (macros i).actions.length.succ}
    (hUse : Expanded macros edge) (hSource : edge.source = .inr ⟨i,idx⟩) :
    (∃ j : Fin (macros i).actions.length, j.castSucc = idx ∧ edge = operation macros i j) ∨
    (idx = Fin.last _ ∧ edge = exit macros i) := by
  cases hUse with
  | entry j => simp [entry] at hSource
  | operation j k =>
    have hPair := Sum.inr.inj hSource
    have hIndex : j = i := congrArg Sigma.fst hPair
    subst j
    have hK : k.castSucc = idx := eq_of_heq (Sigma.mk.inj_iff.mp hPair).2
    exact .inl ⟨k,hK,rfl⟩
  | exit j =>
    have hPair := Sum.inr.inj hSource
    have hIndex : j = i := congrArg Sigma.fst hPair
    subst j
    have hLast : Fin.last _ = idx := eq_of_heq (Sigma.mk.inj_iff.mp hPair).2
    exact .inr ⟨hLast.symm,rfl⟩

private theorem from_private_complete {i : I} {idx : Fin (macros i).actions.length.succ}
    {s t : ℕ} {q : Q} {word : List (Arc macros)}
    (path : Trace (Expanded macros) 0 (.inr ⟨i,idx⟩) s word (.inl q) t) :
    ∃ h remaining, ActionsRun ((macros i).actions.drop idx.val) s h ∧
      Trace (Expanded macros) 0 (.inl (macros i).target) h remaining (.inl q) t ∧
      projected macros word = ((macros i).actions.drop idx.val).filterMap Prod.snd ++ projected macros remaining ∧
      remaining.length < word.length := by
  induction bound : word.length using Nat.strong_induction_on generalizing idx s word with
  | ind n ih =>
    rcases trace_cases macros path with ⟨_,hImpossible,_⟩ |
      ⟨edge,rest,mid,rfl,hUse,hSource,hMove,hTail⟩
    · cases hImpossible
    rcases internal_shape macros hUse hSource with ⟨j,hJ,rfl⟩ | ⟨hLast,rfl⟩
    · subst idx
      obtain ⟨h,remaining,hEffects,hRest,hOutput,hSmaller⟩ :=
        ih rest.length (by change rest.length+1 = n at bound; omega) hTail rfl
      have hDrop := list_drop_step (macros i).actions j
      refine ⟨h,remaining,?_,hRest,?_,by change rest.length + 1 = n at bound; omega⟩
      · change ActionsRun ((macros i).actions.drop j.val) s h
        rw [hDrop]
        exact .cons hMove hEffects
      · change projected macros (operation macros i j :: rest) =
          ((macros i).actions.drop j.val).filterMap Prod.snd ++ projected macros remaining
        calc
          _ = (((macros i).actions.get j) ::
                (macros i).actions.drop (j.val+1)).filterMap Prod.snd ++ projected macros remaining := by
            change rest.filterMap Edge.label = _ at hOutput
            simp only [projected,operation,List.filterMap_cons,hOutput]
            cases (((macros i).actions.get j).2) <;> rfl
          _ = _ := congrArg (fun a => a.filterMap Prod.snd ++ projected macros remaining) hDrop.symm
    · subst idx
      have hSame : s = mid := hMove
      subst mid
      refine ⟨s,rest,?_,hTail,?_,by change rest.length+1 = n at bound; omega⟩
      · change ActionsRun ((macros i).actions.drop (macros i).actions.length) s s
        rw [List.drop_length]
        exact .nil _
      · simp [projected,exit,List.drop_length]

inductive MacroRun : Q → ℕ → List A → Q → ℕ → Prop
  | nil (q : Q) (h : ℕ) : MacroRun q h [] q h
  | cons {i : I} {s h t : ℕ} {back : List A} {q : Q} :
      ActionsRun (macros i).actions s h →
      MacroRun (macros i).target h back q t →
      MacroRun (macros i).source s ((macros i).actions.filterMap Prod.snd ++ back) q t

theorem macro_run_sound {s t : Q} {h k : ℕ} {output : List A}
    (path : MacroRun macros s h output t k) :
    ∃ word, Trace (Expanded macros) 0 (.inl s) h word (.inl t) k ∧
      projected macros word = output := by
  induction path with
  | nil q h => exact ⟨[],.nil (Nat.zero_le _),rfl⟩
  | @cons i s h t back q effects _ ih =>
    obtain ⟨word,hFront,hOutput⟩ := macro_sound macros i s h effects
    obtain ⟨tail,hTail,hBack⟩ := ih
    exact ⟨word ++ tail,hFront.append _ hTail,by
      change (word ++ tail).filterMap Edge.label = _
      rw [List.filterMap_append]
      change projected macros word ++ projected macros tail = _
      rw [hOutput,hBack]⟩

theorem macro_run_complete {s t : Q} {h k : ℕ} {word : List (Arc macros)}
    (path : Trace (Expanded macros) 0 (.inl s) h word (.inl t) k) :
    MacroRun macros s h (projected macros word) t k := by
  induction bound : word.length using Nat.strong_induction_on generalizing s h word with
  | ind n ih =>
    rcases trace_cases macros path with ⟨rfl,hNodes,rfl⟩ |
      ⟨edge,rest,mid,rfl,hUse,hSource,hMove,hTail⟩
    · cases Sum.inl.inj hNodes
      exact .nil _ _
    obtain ⟨i,rfl,hs⟩ := external_shape macros hUse hSource
    have hSame : h = mid := hMove
    subst mid
    obtain ⟨cross,remaining,hEffects,hRest,hEmit,hSmaller⟩ :=
      from_private_complete macros hTail
    have decision := ih remaining.length (by simp at bound; omega) hRest rfl
    have eq : projected macros (entry macros i :: rest) =
        (macros i).actions.filterMap Prod.snd ++ projected macros remaining := by
      simpa [projected,entry] using hEmit
    rw [eq,← hs]
    exact .cons (by simpa using hEffects) decision

/-- Private macro expansion preserves the full labelled path language. -/
theorem macro_run_exact {s t : Q} {h k : ℕ} {output : List A} :
    MacroRun macros s h output t k ↔
    ∃ word, Trace (Expanded macros) 0 (.inl s) h word (.inl t) k ∧
      projected macros word = output := by
  constructor
  · exact macro_run_sound macros
  · rintro ⟨word,path,rfl⟩
    exact macro_run_complete macros path

end FlowMacroExpansion
/-! Serial connection of independent finite macro graphs. Every run between
parts uses exactly one connecting arc. -/

namespace FlowMacroExpansion

variable {I Q A : Type} {arcs : I → Macro Q A}

theorem MacroRun.append {s u t : Q} {a b c : ℕ} {x y : List A}
    (first : MacroRun arcs s a x u b) (second : MacroRun arcs u b y t c) :
    MacroRun arcs s a (x ++ y) t c := by
  induction first with
  | nil _ _ => exact second
  | cons hMove _ ih =>
    rw [List.append_assoc]
    exact .cons hMove (ih second)

def Macro.mapControls (arc : Macro Q A) (f : Q → I) : Macro I A :=
  ⟨f arc.source,f arc.target,arc.actions⟩

variable {IL IR X L R : Type}
    (left : IL → Macro L A) (right : IR → Macro R A)
    (links : X → L × R × List (CounterGrammar.Action × Option A))

def joined : (IL ⊕ (X ⊕ IR)) → Macro (L ⊕ R) A
  | .inl i => (left i).mapControls Sum.inl
  | .inr (.inl j) =>
    let link := links j
    ⟨.inl link.1,.inr link.2.1,link.2.2⟩
  | .inr (.inr i) => (right i).mapControls Sum.inr

theorem join_left {s t : L} {h k : ℕ} {w : List A}
    (run : MacroRun left s h w t k) :
    MacroRun (joined left right links) (.inl s) h w (.inl t) k := by
  induction run with
  | nil => exact .nil _ _
  | @cons arc h x k suffix t step _ ih =>
    exact MacroRun.cons (macros := joined left right links) (i := Sum.inl arc) step ih

theorem join_right {s t : R} {h k : ℕ} {w : List A}
    (run : MacroRun right s h w t k) :
    MacroRun (joined left right links) (.inr s) h w (.inr t) k := by
  induction run with
  | nil => exact .nil _ _
  | @cons arc h x k suffix t step _ ih =>
    exact MacroRun.cons (macros := joined left right links) (i := Sum.inr (Sum.inr arc)) step ih

def split (s : L) (h : ℕ) (w : List A) (t : R) (k : ℕ) : Prop :=
  ∃ bridge : X, ∃ u v front back,
    w = front ++ ((links bridge).2.2.filterMap Prod.snd ++ back) ∧
    MacroRun left s h front (links bridge).1 u ∧
    ActionsRun (links bridge).2.2 u v ∧
    MacroRun right (links bridge).2.1 v back t k

private theorem join_complete_general {s t : L ⊕ R} {h k : ℕ} {w : List A}
    (run : MacroRun (joined left right links) s h w t k) :
    match s,t with
    | .inl s',.inl t' => MacroRun left s' h w t' k
    | .inr s',.inr t' => MacroRun right s' h w t' k
    | .inl s',.inr t' => split left right links s' h w t' k
    | .inr _,.inl _ => False := by
  induction run with
  | nil q height => cases q <;> exact .nil _ _
  | @cons arc h x k suffix t step _ ih =>
    rcases arc with (l|j|r)
    · cases t with
      | inl t => exact .cons (i := l) step ih
      | inr t =>
        obtain ⟨bridge,u,v,first,last,heq,hFirst,hBridge,hLast⟩ := ih
        refine ⟨bridge,u,v,(left l).actions.filterMap Prod.snd ++ first,last,?_,?_,hBridge,hLast⟩
        · change (left l).actions.filterMap Prod.snd ++ suffix = _
          rw [heq,List.append_assoc]
        · exact .cons (i := l) step hFirst
    · cases t with
      | inl t => exact ih.elim
      | inr t => exact ⟨j,h,x,[],suffix,rfl,.nil _ _,step,ih⟩
    · cases t with
      | inl t => exact ih
      | inr t => exact .cons (i := r) step ih

theorem serial_exact (s : L) (h : ℕ) (w : List A) (t : R) (k : ℕ) :
    MacroRun (joined left right links) (.inl s) h w (.inr t) k ↔
      split left right links s h w t k := by
  constructor
  · exact join_complete_general left right links
  · rintro ⟨bridge,u,v,front,back,rfl,hFront,hBridge,hBack⟩
    have hF := join_left left right links hFront
    have hB := join_right left right links hBack
    exact hF.append (MacroRun.cons (macros := joined left right links)
      (i := Sum.inr (Sum.inl bridge)) hBridge hB)

end FlowMacroExpansion
/-! Relabel a macro graph while preserving the underlying exact runs. -/

namespace FlowMacroExpansion

open CounterGrammar

variable {I Q A B : Type} (arcs : I → Macro Q A) (f : A → B)

def mapActions (f : A → B) (word : List (Action × Option A)) : List (Action × Option B) :=
  word.map (fun arc => (arc.1,arc.2.map f))

def mapLabels (i : I) : Macro Q B :=
  ⟨(arcs i).source,(arcs i).target,mapActions f (arcs i).actions⟩

theorem actions_map_exact (word : List (Action × Option A)) (h k : ℕ) :
    ActionsRun (mapActions f word) h k ↔ ActionsRun word h k := by
  induction word generalizing h with
  | nil =>
    simp only [mapActions,List.map_nil]
    constructor <;> intro h <;> cases h <;> exact .nil _
  | cons arc tail ih =>
    constructor
    · intro run
      cases run with
      | cons hMove hTail => exact .cons hMove ((ih _).mp hTail)
    · intro run
      cases run with
      | cons hMove hTail => exact .cons hMove ((ih _).mpr hTail)

theorem mapActions_emit (word : List (Action × Option A)) :
    (mapActions f word).filterMap Prod.snd = (word.filterMap Prod.snd).map f := by
  induction word with
  | nil => rfl
  | cons arc tail ih =>
    obtain ⟨action,label⟩ := arc
    cases label with
    | none => exact ih
    | some label => exact congrArg (List.cons (f label)) ih

theorem map_run_sound {s t : Q} {u v : ℕ} {word : List A}
    (run : MacroRun arcs s u word t v) :
    MacroRun (mapLabels arcs f) s u (word.map f) t v := by
  induction run with
  | nil => exact .nil _ _
  | @cons i h k j back q hRun _ ih =>
    have move := MacroRun.cons (macros := mapLabels arcs f) (i := i)
      ((actions_map_exact f _ _ _).mpr hRun) ih
    simpa [mapLabels,mapActions_emit,List.map_append] using move

theorem map_run_complete {s t : Q} {u v : ℕ} {word : List B}
    (run : MacroRun (mapLabels arcs f) s u word t v) :
    ∃ original, word = original.map f ∧ MacroRun arcs s u original t v := by
  induction run with
  | nil => exact ⟨[],rfl,.nil _ _⟩
  | @cons i h k j back q hRun _ ih =>
    obtain ⟨tail,hTail,runTail⟩ := ih
    refine ⟨(arcs i).actions.filterMap Prod.snd ++ tail, ?_,?_⟩
    · simp [mapLabels,mapActions_emit,List.map_append,hTail]
    · exact .cons (i := i) ((actions_map_exact f _ _ _).mp hRun) runTail

theorem map_run_exact {s t : Q} {u v : ℕ} {word : List B} :
    MacroRun (mapLabels arcs f) s u word t v ↔
    ∃ original, word = original.map f ∧ MacroRun arcs s u original t v := by
  constructor
  · exact map_run_complete arcs f
  · rintro ⟨original,rfl,hRun⟩
    exact map_run_sound arcs f hRun

end FlowMacroExpansion
/-! Exact loading and draining of unary counters and boundary labels. -/

namespace FlowMacroExpansion

open CounterGrammar

variable {A : Type}

theorem actions_append {front tail : List (Action × Option A)} {s t : ℕ} :
    ActionsRun (front ++ tail) s t ↔
      ∃ mid, ActionsRun front s mid ∧ ActionsRun tail mid t := by
  induction front generalizing s with
  | nil =>
    constructor
    · intro h
      exact ⟨s,.nil _,h⟩
    · rintro ⟨mid,hStart,hRest⟩
      cases hStart
      exact hRest
  | cons first front ih =>
    constructor
    · intro h
      cases h with
      | cons hMove hRest =>
        obtain ⟨mid,hFront,hTail⟩ := ih.mp hRest
        exact ⟨mid,.cons hMove hFront,hTail⟩
    · rintro ⟨mid,hFront,hTail⟩
      cases hFront with
      | cons hMove hRest => exact .cons hMove (ih.mpr ⟨mid,hRest,hTail⟩)

theorem repeat_push_exact (label : Option A) (count s t : ℕ) :
    ActionsRun (List.replicate count (.push,label)) s t ↔ t = s + count := by
  induction count generalizing s with
  | zero =>
    constructor
    · intro h
      cases h
      simp
    · intro h
      simp at h
      subst t
      exact .nil _
  | succ count ih =>
    rw [List.replicate_succ]
    constructor
    · intro h
      cases h with
      | cons hStep hRest =>
        have h0 : _ = s + 1 := hStep
        have hT := (ih _).mp hRest
        omega
    · intro h
      refine .cons (show s+1=s+1 from rfl) ?_
      apply (ih (s+1)).mpr
      omega

theorem repeat_pop_exact (label : Option A) (count s t : ℕ) :
    ActionsRun (List.replicate count (.pop,label)) s t ↔ s = t + count := by
  induction count generalizing s with
  | zero =>
    constructor
    · intro h
      cases h
      simp
    · intro h
      simp at h
      subst t
      exact .nil _
  | succ count ih =>
    rw [List.replicate_succ]
    constructor
    · intro h
      cases h with
      | cons hStep hRest =>
        have h0 : s = _ + 1 := hStep
        have hT := (ih _).mp hRest
        omega
    · intro h
      refine .cons (top := t+count) ?_ ((ih (t+count)).mpr rfl)
      change s = t+count+1
      omega

theorem repeat_stay_exact (label : Option A) (count s t : ℕ) :
    ActionsRun (List.replicate count (.stay,label)) s t ↔ s = t := by
  induction count generalizing s with
  | zero =>
    constructor
    · intro h
      cases h
      rfl
    · intro h
      subst t
      exact .nil _
  | succ count ih =>
    rw [List.replicate_succ]
    constructor
    · intro h
      cases h with
      | cons hStep hRest =>
        exact (show s = _ from hStep).trans ((ih _).mp hRest)
    · intro h
      exact .cons (rfl : s=s) ((ih s).mpr h)

theorem repeat_label_exact (action : Action) (label : A) (count : ℕ) :
    (List.replicate count (action,some label)).filterMap Prod.snd = List.replicate count label := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [List.replicate_succ,List.filterMap_cons,ih]

theorem zero_exact (label : Option A) (s t : ℕ) :
    ActionsRun [(.zero,label)] s t ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    cases h with
    | cons hs ht =>
      cases ht
      exact hs
  · rintro ⟨rfl,rfl⟩
    exact .cons ⟨rfl,rfl⟩ (.nil _)

end FlowMacroExpansion
/-! Read the initial slack by unary tallies in a two-control graph. -/

namespace FlowPhaseLoader

open CounterGrammar FlowMacroExpansion

inductive State
  | start | high
  deriving DecidableEq

inductive Arc
  | high | more
  deriving DecidableEq

instance : Finite State :=
  Finite.of_injective (fun s : State => decide (s = .high))
    (by intro x y h; cases x <;> cases y <;> simp_all)

instance : Finite Arc :=
  Finite.of_injective (fun a : Arc => decide (a = .more))
    (by intro x y h; cases x <;> cases y <;> simp_all)

variable {A : Type}

def preload (threshold : ℕ) (label : Option A) : Arc → Macro State A
  | .high => ⟨.start,.high,List.replicate threshold (.stay,label)⟩
  | .more => ⟨.high,.high,[(.push,label)]⟩

theorem silent_or_label (action : Action) (k : ℕ) (tag : Option A) :
    (List.replicate k (action,tag)).filterMap Prod.snd =
      tag.elim [] (List.replicate k) := by
  cases tag with
  | none =>
    change (List.replicate k (action,none)).filterMap Prod.snd = []
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      exact ih
  | some label => exact repeat_label_exact action label k

private theorem preload_shape (threshold : ℕ) (tag : Option A) {s t : State} {h k : ℕ}
    {w : List A} (path : MacroRun (preload threshold tag) s h w t k) :
    match s,t with
    | .start,.start => h=k ∧ w=[]
    | .start,.high => h ≤ k ∧ w = tag.elim [] (List.replicate (threshold + (k-h)))
    | .high,.high => h ≤ k ∧ w = tag.elim [] (List.replicate (k-h))
    | .high,.start => False := by
  induction path with
  | nil s h =>
    cases s <;> cases tag <;> simp
  | @cons arc h mid k suffix t hStep _ ih =>
    cases arc with
    | high =>
      have he : h=mid := (repeat_stay_exact tag threshold h mid).mp hStep
      subst mid
      cases t with
      | start => exact ih.elim
      | high =>
        obtain ⟨hLe,hWord⟩ := ih
        refine ⟨hLe,?_⟩
        change (List.replicate threshold (Action.stay,tag)).filterMap Prod.snd ++ suffix = _
        rw [silent_or_label,hWord]
        cases tag with
        | none => rfl
        | some a =>
          change List.replicate threshold a ++ List.replicate (k-h) a =
            List.replicate (threshold+(k-h)) a
          rw [List.replicate_add]
    | more =>
      have hOne : mid=h+1 := by
        exact (repeat_push_exact tag 1 h mid).mp hStep
      subst mid
      cases t with
      | start => exact ih
      | high =>
        obtain ⟨hLe,hWord⟩ := ih
        refine ⟨by omega,?_⟩
        have hDiff : k-h = (k-(h+1))+1 := by omega
        change (List.replicate 1 (Action.push,tag)).filterMap Prod.snd ++ suffix = _
        rw [silent_or_label,hWord,hDiff]
        cases tag with
        | none => rfl
        | some a =>
          change a :: List.replicate (k-(h+1)) a =
            List.replicate ((k-(h+1))+1) a
          rw [List.replicate_succ]

theorem repeat_more (threshold : ℕ) (tag : Option A) (h k : ℕ) :
    MacroRun (preload threshold tag) .high h (tag.elim [] (List.replicate k)) .high (h+k) := by
  induction k generalizing h with
  | zero => cases tag <;> exact .nil _ _
  | succ k ih =>
    have hStep : ActionsRun [(Action.push,tag)] h (h+1) := .cons rfl (.nil _)
    have move := MacroRun.cons (macros := preload threshold tag) (i := Arc.more) hStep (ih (h+1))
    change MacroRun (preload threshold tag) .high h
      ((List.replicate 1 (Action.push,tag)).filterMap Prod.snd ++ tag.elim [] (List.replicate k))
      .high (h+1+k) at move
    rw [silent_or_label,show h+1+k = h+(k+1) by omega] at move
    cases tag <;> simpa [List.replicate_succ] using move

theorem start_high_exact (threshold : ℕ) (tag : Option A) (w : List A) (k : ℕ) :
    MacroRun (preload threshold tag) .start 0 w .high k ↔
      w = tag.elim [] (List.replicate (threshold+k)) := by
  constructor
  · intro run
    have shape := preload_shape threshold tag run
    exact shape.2
  · intro hw
    have hStep : ActionsRun (List.replicate threshold (Action.stay,tag)) 0 0 :=
      (repeat_stay_exact tag threshold 0 0).mpr rfl
    have move := MacroRun.cons (macros := preload threshold tag) (i := Arc.high)
      hStep (repeat_more threshold tag 0 k)
    change MacroRun (preload threshold tag) .start 0
      ((List.replicate threshold (Action.stay,tag)).filterMap Prod.snd ++ tag.elim [] (List.replicate k))
      .high (0+k) at move
    rw [silent_or_label] at move
    rw [hw]
    cases tag with
    | none => simpa only [Option.elim, List.nil_append,Nat.zero_add] using move
    | some a =>
      change MacroRun (preload threshold (some a)) .start 0
        (List.replicate (threshold+k) a) .high k
      rw [List.replicate_add]
      simpa only [Option.elim,Nat.zero_add] using move

theorem start_start_exact (threshold : ℕ) (tag : Option A) (w : List A) (k : ℕ) :
    MacroRun (preload threshold tag) .start 0 w .start k ↔ k=0 ∧ w=[] := by
  constructor
  · intro run
    have test := preload_shape threshold tag run
    exact ⟨test.1.symm,test.2⟩
  · rintro ⟨rfl,rfl⟩
    exact .nil _ _

end FlowPhaseLoader
/-! Terminate at counter zero while emitting the exact remaining height. -/

namespace FlowPhaseDrainer

open CounterGrammar FlowMacroExpansion

variable {B A : Type}

def drain (tag : B → Option A) (arc : B × Bool) : Macro (Option B) A :=
  if arc.2 then ⟨some arc.1,some arc.1,[(.pop,tag arc.1)]⟩
  else ⟨some arc.1,none,[(.zero,none)]⟩

private theorem drain_shape (tag : B → Option A) {s t : Option B} {k last : ℕ}
    {w : List A} (path : MacroRun (drain tag) s k w t last) :
    t = none → last = 0 →
      match s with
      | none => k = 0 ∧ w=[]
      | some side => w = (tag side).elim [] (List.replicate k) := by
  induction path with
  | nil q h =>
    rintro rfl rfl
    exact ⟨rfl,rfl⟩
  | @cons arc h mid k suffix t hStep hTail ih =>
    obtain ⟨side,pop⟩ := arc
    cases pop with
    | false =>
      intro hFinal hHeight
      obtain ⟨rfl,rfl⟩ := (zero_exact (none : Option A) h mid).mp hStep
      have he : suffix=[] := (ih hFinal hHeight).2
      subst suffix
      cases hTag : tag side <;> simp [drain,hTag]
    | true =>
      intro hFinal hHeight
      have hS : h=mid+1 := (repeat_pop_exact (tag side) 1 h mid).mp hStep
      have rwTail := ih hFinal hHeight
      change (List.replicate 1 (Action.pop,tag side)).filterMap Prod.snd ++ suffix = _
      rw [FlowPhaseLoader.silent_or_label,hS,rwTail]
      generalize tag side = marker
      cases marker with
      | none => rfl
      | some m =>
        change m :: List.replicate mid m = List.replicate (mid+1) m
        rw [List.replicate_succ]

theorem drain_exact (tag : B → Option A) (side : B) (h : ℕ) (word : List A) :
    MacroRun (drain tag) (some side) h word none 0 ↔ word = (tag side).elim [] (List.replicate h) := by
  constructor
  · intro run
    exact drain_shape tag run rfl rfl
  · intro hw
    subst word
    induction h with
    | zero =>
      change MacroRun (drain tag) (some side) 0 ((tag side).elim [] (List.replicate 0)) none 0
      have hStep := (zero_exact (none : Option A) 0 0).mpr ⟨rfl,rfl⟩
      have hMove := MacroRun.cons (macros := drain tag) (i := (side,false))
        hStep (.nil none 0)
      cases tag side <;> exact hMove
    | succ h ih =>
      have hStep := (repeat_pop_exact (tag side) 1 (h+1) h).mpr rfl
      have hMove := MacroRun.cons (macros := drain tag) (i := (side,true)) hStep ih
      change MacroRun (drain tag) (some side) (h+1)
        ((List.replicate 1 (Action.pop,tag side)).filterMap Prod.snd ++ (tag side).elim [] (List.replicate h)) none 0 at hMove
      rw [FlowPhaseLoader.silent_or_label] at hMove
      have hWord : (tag side).elim [] (List.replicate 1) ++
          (tag side).elim [] (List.replicate h) = (tag side).elim [] (List.replicate (h+1)) := by
        cases hTag : tag side <;> simp [hTag,List.replicate_succ]
      exact hWord ▸ hMove

end FlowPhaseDrainer
/-! Exact unary data labels for the initialization and high-port drain. -/

namespace CounterGrammar

variable {Q A : Type}

theorem loop_pushes {allowed : Edge Q A → Prop} (edge : Edge Q A)
    (hAllowed : allowed edge) (hLoop : edge.target = edge.source)
    (hPush : edge.action = .push) (height k : ℕ) :
    Trace allowed 0 edge.source height (List.replicate k edge) edge.source (height+k) := by
  induction k generalizing height with
  | zero => exact .nil (by omega)
  | succ k ih =>
    rw [List.replicate_succ,show height+(k+1) = height+1+k by omega]
    refine Trace.cons (k := height+1) hAllowed (by omega) (by simp [hPush,Action.step]) ?_
    rw [hLoop]
    exact ih (height+1)

private theorem nil_heights {allowed : Edge Q A → Prop} {base s t h k}
    (tr : Trace allowed base s h [] t k) : h=k := by
  cases tr
  rfl

private theorem cons_tail {allowed : Edge Q A → Prop} {base s t h k edge tail}
    (tr : Trace allowed base s h (edge::tail) t k) :
    ∃ next, edge.action.step h next ∧ Trace allowed base edge.target next tail t k := by
  cases tr with
  | cons _ _ hMove hTail => exact ⟨_,hMove,hTail⟩

theorem loop_pops_exact {allowed : Edge Q A → Prop} (edge : Edge Q A)
    (hAllowed : allowed edge) (hLoop : edge.target = edge.source)
    (hPop : edge.action = .pop) (height k rest : ℕ) :
    Trace allowed 0 edge.source height (List.replicate k edge) edge.source rest ↔
      height = rest+k := by
  induction k generalizing height with
  | zero =>
    constructor
    · intro trace
      simpa using nil_heights trace
    · intro h
      simp at h
      subst rest
      exact .nil (by omega)
  | succ k ih =>
    rw [List.replicate_succ]
    constructor
    · intro trace
      obtain ⟨next,hMove,hTail⟩ := cons_tail trace
      have hM : height = next+1 := by simpa [Action.step,hPop] using hMove
      rw [hLoop] at hTail
      have ht := (ih _).mp hTail
      omega
    · intro h
      let next := rest+k
      have hMove : edge.action.step height next := by
        simp only [hPop,Action.step,next]
        omega
      refine .cons hAllowed (by omega) hMove ?_
      rw [hLoop]
      exact (ih next).mpr rfl

theorem loop_drain_exact {allowed : Edge Q A → Prop} (edge : Edge Q A)
    (hAllowed : allowed edge) (hLoop : edge.target = edge.source)
    (hPop : edge.action = .pop) (height k : ℕ) :
    Trace allowed 0 edge.source height (List.replicate k edge) edge.source 0 ↔
      k = height := by
  rw [loop_pops_exact edge hAllowed hLoop hPop]
  omega

end CounterGrammar

namespace FlowBoundaryTallies

inductive Marker
  | slack | first | second
  deriving DecidableEq

private def markerID : Marker → Fin 3
  | .slack => 0
  | .first => 1
  | .second => 2

instance : Finite Marker := Finite.of_injective markerID (by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction)

def jobs {A : Type} (moves : List A) : List (A ⊕ Marker) := moves.map Sum.inl

def inputs {A : Type} (slack : ℕ) : List (A ⊕ Marker) :=
  List.replicate slack (.inr .slack)

def endpoint {A : Type} (first second : ℕ) : List (A ⊕ Marker) :=
  List.replicate first (.inr .first) ++ List.replicate second (.inr .second)

def phase {A : Type} (slack : ℕ) (moves : List A) (first second : ℕ) :
    List (A ⊕ Marker) := inputs slack ++ jobs moves ++ endpoint first second

variable {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]

private theorem count_iff_countP (x : A ⊕ Marker) (w : List (A ⊕ Marker)) :
    w.count x = w.countP (fun y => decide (y = x)) := by
  rw [List.count_eq_countP]
  congr 1
  funext y
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq]

theorem exact_counts (slack : ℕ) (moves : List A) (first second : ℕ) :
    (∀ a : A, (phase slack moves first second).count (.inl a) = moves.count a) ∧
    (phase (A := A) slack moves first second).count (.inr .slack) = slack ∧
    (phase (A := A) slack moves first second).count (.inr .first) = first ∧
    (phase (A := A) slack moves first second).count (.inr .second) = second := by
  simp only [phase,inputs,jobs,endpoint,List.count_append,List.count_replicate]
  have hMap (a : A) : (moves.map (Sum.inl : A → A ⊕ Marker)).count (.inl a) = moves.count a := by
    rw [count_iff_countP,List.countP_map,List.count_eq_countP]
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq]
  have hZero (m : Marker) : (moves.map (Sum.inl : A → A ⊕ Marker)).count (.inr m) = 0 := by
    rw [count_iff_countP,List.countP_map]
    simp
  refine ⟨fun a => ?_,?_⟩
  · simp [hMap]
  · simp [hZero]

end FlowBoundaryTallies

/-! The exact one-counter macros used by the strip compiler. -/

namespace CounterMacros

inductive Instruction
  | idle | zero | push | pop

def next : Instruction → ℕ → Option ℕ
  | .idle, height => some height
  | .zero, 0 => some 0
  | .zero, _+1 => none
  | .push, height => some (height+1)
  | .pop, 0 => none
  | .pop, height+1 => some height

def run : List Instruction → ℕ → Option ℕ
  | [], height => some height
  | action::tail, height => (next action height).bind (run tail)

theorem append_run (xs ys : List Instruction) (h : ℕ) :
    run (xs ++ ys) h = (run xs h).bind (run ys) := by
  induction xs generalizing h with
  | nil => rfl
  | cons n xs ih =>
    cases hg : next n h <;> simp [run, hg, ih]

theorem push_exact (k h : ℕ) :
    run (List.replicate k .push) h = some (h+k) := by
  induction k generalizing h with
  | zero => simp [run]
  | succ k ih =>
    rw [List.replicate_succ]
    simp [run, next, ih, Nat.add_comm, Nat.add_left_comm]

theorem pop_exact (k h : ℕ) :
    run (List.replicate k .pop) h = if k ≤ h then some (h-k) else none := by
  induction k generalizing h with
  | zero => simp [run]
  | succ k ih =>
    cases h with
    | zero => simp [List.replicate_succ, run, next]
    | succ h => simp [List.replicate_succ, run, next, ih]

def reset (before after : ℕ) : List Instruction :=
  List.replicate before .pop ++ [.zero] ++ List.replicate after .push

theorem reset_exact (before after h : ℕ) :
    run (reset before after) h = if h = before then some after else none := by
  rw [reset, List.append_assoc, append_run, pop_exact]
  by_cases he : h = before
  · subst h
    simp [run, next, push_exact]
  · by_cases hd : before ≤ h
    · have hn : 0 < h-before := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h-before ≠ 0)
      simp [he, hd, hk, run, next]
    · simp [he, hd]

theorem reset_bound {before after p : ℕ} (hb : before ≤ p) (ha : after ≤ p) :
    (reset before after).length ≤ 2*p+1 := by
  simp only [reset, List.length_append, List.length_replicate, List.length_singleton]
  omega

end CounterMacros

/-! The low region of the two-counter path is represented by finite control plus one
nonnegative counter. Across different control modes, the old and new offsets are bounded. -/

namespace BoundaryEncoding

inductive Mode
  | finite (u v : ℤ)
  | first (small : ℤ)
  | second (small : ℤ)
  deriving DecidableEq

structure Code where
  mode : Mode
  offset : ℤ

def encode (h : ℤ) (x : ℤ × ℤ) : Option Code :=
  if x.1 < h then
    if x.2 < h then some ⟨.finite x.1 x.2, 0⟩ else some ⟨.second x.1, x.2-h⟩
  else
    if x.2 < h then some ⟨.first x.2, x.1-h⟩ else none

def decode (h : ℤ) (p : Code) : ℤ × ℤ :=
  match p.mode with
  | .finite u v => (u, v)
  | .first small => (h+p.offset, small)
  | .second small => (small, h+p.offset)

def valid (h : ℤ) (p : Code) : Prop :=
  match p.mode with
  | .finite u v => 0 ≤ u ∧ u < h ∧ 0 ≤ v ∧ v < h ∧ p.offset = 0
  | .first small | .second small => 0 ≤ small ∧ small < h ∧ 0 ≤ p.offset

theorem decode_encode (h : ℤ) (x : ℤ × ℤ) (low : x.1 < h ∨ x.2 < h) :
    (encode h x).map (decode h) = some x := by
  obtain ⟨u,v⟩ := x
  simp only [encode] at *
  split <;> split <;> simp_all [decode]

theorem encode_decode (h : ℤ) (p : Code) (good : valid h p) :
    encode h (decode h p) = some p := by
  obtain ⟨mode, off⟩ := p
  cases mode with
  | finite u v =>
    obtain ⟨_, hu, _, hv, rfl⟩ := good
    simp [encode, decode, hu, hv]
  | first v =>
    obtain ⟨_, hv, ho⟩ := good
    change 0 ≤ off at ho
    have hf : ¬ h + off < h := by omega
    simp [encode, decode, hf, hv]
  | second u =>
    obtain ⟨_, hu, ho⟩ := good
    change 0 ≤ off at ho
    have hf : ¬ h + off < h := by omega
    simp [encode, decode, hf, hu]

theorem decode_nonnegative (h : ℤ) (p : Code) (_hh : 0 ≤ h) (good : valid h p) :
    0 ≤ (decode h p).1 ∧ 0 ≤ (decode h p).2 := by
  obtain ⟨mode, off⟩ := p
  cases mode <;> simp [valid, decode] at * <;> omega

theorem high_crossing (h p : ℤ) (before after : ℤ × ℤ)
    (low : before.1 < h ∨ before.2 < h)
    (high : h ≤ after.1 ∧ h ≤ after.2)
    (delta : after.1 - before.1 ≤ p ∧ after.2 - before.2 ≤ p) :
    (h ≤ after.1 ∧ after.1 < h+p) ∨ (h ≤ after.2 ∧ after.2 < h+p) := by
  rcases low with hFirst | hSecond
  · exact .inl ⟨high.1, by omega⟩
  · exact .inr ⟨high.2, by omega⟩

/-- Moving in the same unbounded strip is a signed offset change. Every other
low-region step has bounded offsets at both ends. -/
theorem low_transition (h p : ℤ) (before after : Code) (hp : 0 ≤ p)
    (hBefore : valid h before) (hAfter : valid h after)
    (hDelta : |(decode h after).1 - (decode h before).1| ≤ p ∧
      |(decode h after).2 - (decode h before).2| ≤ p) :
    (∃ a b, before.mode = .first a ∧ after.mode = .first b ∧
        after.offset - before.offset = (decode h after).1 - (decode h before).1) ∨
    (∃ a b, before.mode = .second a ∧ after.mode = .second b ∧
        after.offset - before.offset = (decode h after).2 - (decode h before).2) ∨
    (0 ≤ before.offset ∧ before.offset ≤ p ∧ 0 ≤ after.offset ∧ after.offset ≤ p) := by
  obtain ⟨m,k⟩ := before
  obtain ⟨n,l⟩ := after
  cases m <;> cases n <;>
    simp [valid, decode, abs_le] at hBefore hAfter hDelta ⊢ <;> omega

end BoundaryEncoding

/-! All counter-region crossings reduce the newly finite counter to a bounded
set of offsets and set any newly unbounded counter to a bounded initial value. -/

namespace StripBounds

theorem downCross {threshold p before delta : ℤ}
    (hStart : threshold ≤ before) (hEnd : before + delta < threshold)
    (hDelta : -p ≤ delta) : 0 ≤ before - threshold ∧ before - threshold < p := by
  omega

theorem upCross {threshold p before delta : ℤ}
    (hStart : before < threshold) (hEnd : threshold ≤ before + delta)
    (hDelta : delta ≤ p) :
    0 ≤ before + delta - threshold ∧ before + delta - threshold < p := by
  omega

theorem stripGuard {threshold need offset : ℤ}
    (hOffset : 0 ≤ offset) (hNeed : need ≤ threshold) :
    need ≤ threshold + offset := by
  omega

theorem stripStep {threshold before after delta : ℤ} :
    ((threshold + after = threshold + before + delta) ∧ threshold ≤ threshold + after) ↔
      after = before + delta ∧ 0 ≤ after := by
  omega

theorem reversedGuard {before after input change : ℤ} :
    (input ≤ before ∧ after = before + change) ↔
      (input + change ≤ after ∧ before = after - change) := by
  omega

end StripBounds

/-! An exact finite rule table for movement within the low region. This
section follows BoundaryEncoding and CounterMacros in the combined proof. -/

namespace FlowStripCompiler

open BoundaryEncoding

inductive Rule where
  | drift (delta : ℤ)
  | reset (before after : ℤ)
  deriving DecidableEq

def applies : Rule → ℤ → ℤ → Prop
  | .drift d, old, new => new = old + d
  | .reset old new, a, b => a = old ∧ b = new

def permitted (need delta old new : ℤ × ℤ) : Prop :=
  need.1 ≤ old.1 ∧ need.2 ≤ old.2 ∧ new.1 = old.1 + delta.1 ∧ new.2 = old.2 + delta.2

/-- Each drift rule compares only bounded control fields. All other rules
check both offsets against fixed, parameter-bounded constants. -/
def ruleTable (h p : ℤ) (need delta : ℤ × ℤ) (source target : Mode) (rule : Rule) : Prop :=
  match rule with
  | .drift d => match source, target with
    | .first old, .first new => d = delta.1 ∧ need.2 ≤ old ∧ new = old + delta.2
    | .second old, .second new => d = delta.2 ∧ need.1 ≤ old ∧ new = old + delta.1
    | _, _ => False
  | .reset old new => 0 ≤ old ∧ old ≤ p ∧ 0 ≤ new ∧ new ≤ p ∧
    permitted need delta (decode h ⟨source, old⟩) (decode h ⟨target, new⟩)

def finiteRules (p : ℤ) (delta : ℤ × ℤ) : Finset Rule :=
  {Rule.drift delta.1, Rule.drift delta.2} ∪
     ((Finset.Icc 0 p) ×ˢ (Finset.Icc 0 p)).image (fun xy => Rule.reset xy.1 xy.2)

theorem rules_covered {h p : ℤ} {need delta : ℤ × ℤ} {source target : Mode} {rule : Rule}
    (hr : ruleTable h p need delta source target rule) :
    rule ∈ finiteRules p delta := by
  cases rule with
  | drift d =>
    cases source <;> cases target <;> simp [ruleTable] at hr
    all_goals simp [finiteRules, hr.1]
  | reset old new =>
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨(old,new), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hr.1,hr.2.1⟩, Finset.mem_Icc.mpr ⟨hr.2.2.1,hr.2.2.2.1⟩⟩,rfl⟩

theorem compiler_step_exact (h p : ℤ) (need delta : ℤ × ℤ) (source target : Code)
    (hp : 0 ≤ p) (hNeed : need.1 ≤ h ∧ need.2 ≤ h)
    (hDelta : |delta.1| ≤ p ∧ |delta.2| ≤ p)
    (sourceValid : valid h source) (targetValid : valid h target) :
    permitted need delta (decode h source) (decode h target) ↔
      ∃ rule, ruleTable h p need delta source.mode target.mode rule ∧
        applies rule source.offset target.offset := by
  constructor
  · intro hStep
    have hSteps : |(decode h target).1 - (decode h source).1| ≤ p ∧
        |(decode h target).2 - (decode h source).2| ≤ p := by
      have h1 : (decode h target).1 - (decode h source).1 = delta.1 := by
        have h := hStep.2.2.1
        omega
      have h2 : (decode h target).2 - (decode h source).2 = delta.2 := by
        have h := hStep.2.2.2
        omega
      rw [h1,h2]
      exact hDelta
    rcases BoundaryEncoding.low_transition h p source target hp sourceValid targetValid hSteps
      with hFirst | hSecond | hReset
    · obtain ⟨a,b,hs,ht,hDiff⟩ := hFirst
      have hExpr : decode h source = (h+source.offset,a) := by simp [decode,hs]
      have htExpr : decode h target = (h+target.offset,b) := by simp [decode,ht]
      rw [hExpr,htExpr] at hStep
      have hOffset : target.offset = source.offset + delta.1 := by
        have he := hStep.2.2.1
        change h+target.offset = h+source.offset+delta.1 at he
        omega
      exact ⟨.drift delta.1, by simpa [ruleTable,hs,ht] using ⟨hStep.2.1,hStep.2.2.2⟩,hOffset⟩
    · obtain ⟨a,b,hs,ht,hDiff⟩ := hSecond
      have hExpr : decode h source = (a,h+source.offset) := by simp [decode,hs]
      have htExpr : decode h target = (b,h+target.offset) := by simp [decode,ht]
      rw [hExpr,htExpr] at hStep
      have hOffset : target.offset = source.offset + delta.2 := by
        have he := hStep.2.2.2
        change h+target.offset = h+source.offset+delta.2 at he
        omega
      exact ⟨.drift delta.2, by simpa [ruleTable,hs,ht] using ⟨hStep.1,hStep.2.2.1⟩,hOffset⟩
    · exact ⟨.reset source.offset target.offset,
        ⟨hReset.1,hReset.2.1,hReset.2.2.1,hReset.2.2.2,hStep⟩,rfl,rfl⟩
  · rintro ⟨rule,hTable,hApplies⟩
    cases rule with
    | reset old new =>
      obtain ⟨hs,ht⟩ := hApplies
      change 0 ≤ old ∧ old ≤ p ∧ 0 ≤ new ∧ new ≤ p ∧ _ at hTable
      simpa [← hs,← ht] using hTable.2.2.2.2
    | drift d =>
      obtain ⟨sm,so⟩ := source
      obtain ⟨tm,targetOffset⟩ := target
      cases sm <;> cases tm <;>
        simp [ruleTable,permitted,decode,valid,applies] at hTable hApplies sourceValid targetValid ⊢
      all_goals omega

end FlowStripCompiler
/-! Exact low paths through the finite strip table, including their emitted
job labels. This section follows PathDecomposition and StripCompiler. -/

namespace FlowStripCompiler

open BoundaryEncoding

def nonnegative (q : ℤ × ℤ) : Prop := 0 ≤ q.1 ∧ 0 ≤ q.2

def isHigh (h : ℤ) (q : ℤ × ℤ) : Prop := h ≤ q.1 ∧ h ≤ q.2

/-- This is the finite control for a given threshold. The counter is separate. -/
def modes (h : ℤ) : Set Mode :=
  {m | match m with
    | .finite u v => 0 ≤ u ∧ u < h ∧ 0 ≤ v ∧ v < h
    | .first small | .second small => 0 ≤ small ∧ small < h}

theorem modes_finite (h : ℤ) : (modes h).Finite := by
  let range := Finset.Icc (0 : ℤ) h
  let all := (range ×ˢ range).image (fun xy => Mode.finite xy.1 xy.2)
  let all := (↑all : Set Mode) ∪ (↑(range.image Mode.first) : Set Mode) ∪
    (↑(range.image Mode.second) : Set Mode)
  have finite : all.Finite := (Finset.finite_toSet _).union (Finset.finite_toSet _) |>.union (Finset.finite_toSet _)
  apply finite.subset
  intro m hm
  cases m with
  | finite u v =>
    have hu : u ∈ range := Finset.mem_Icc.mpr ⟨hm.1,le_of_lt hm.2.1⟩
    have hv : v ∈ range := Finset.mem_Icc.mpr ⟨hm.2.2.1,le_of_lt hm.2.2.2⟩
    exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩))
  | first small =>
    have hs : small ∈ range := Finset.mem_Icc.mpr ⟨hm.1,le_of_lt hm.2⟩
    exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hs))
  | second small =>
    have hs : small ∈ range := Finset.mem_Icc.mpr ⟨hm.1,le_of_lt hm.2⟩
    exact Or.inr (Finset.mem_image_of_mem _ hs)

abbrev Register (h : ℤ) := {c : Code // valid h c}

theorem code_below {h : ℤ} (q : Register h) : ¬ isHigh h (decode h q) := by
  obtain ⟨⟨m,k⟩,hv⟩ := q
  cases m <;> simp [valid,decode,isHigh] at hv ⊢ <;> omega

theorem exists_code {h : ℤ} {q : ℤ × ℤ} (hn : nonnegative q) (hl : ¬ isHigh h q) :
    ∃ s : Register h, decode h s = q := by
  obtain ⟨u,v⟩ := q
  have hu : 0 ≤ u := hn.1
  have hv : 0 ≤ v := hn.2
  by_cases hFirst : u < h
  · by_cases hSecond : v < h
    · exact ⟨⟨⟨.finite u v,0⟩,hu,hFirst,hv,hSecond,rfl⟩,rfl⟩
    · refine ⟨⟨⟨.second u,v-h⟩,hu,hFirst,by change 0 ≤ v-h; omega⟩,?_⟩
      simp [decode]
  · have hSecond : v < h := by
      have hLow : ¬ (h ≤ u ∧ h ≤ v) := hl
      omega
    refine ⟨⟨⟨.first v,u-h⟩,hv,hSecond,by change 0 ≤ u-h; omega⟩,?_⟩
    simp [decode]

theorem decode_injective (h : ℤ) : Function.Injective (fun q : Register h => decode h q) := by
  intro x y hEq
  apply Subtype.ext
  exact Option.some.inj ((encode_decode h x x.property).symm.trans
    ((congrArg (encode h) hEq).trans (encode_decode h y y.property)))

variable {A : Type}

def realStep (need delta : A → ℤ × ℤ) (s : ℤ × ℤ) (a : A) (t : ℤ × ℤ) : Prop :=
  permitted (need a) (delta a) s t

def compiledStep (h p : ℤ) (need delta : A → ℤ × ℤ) (s : Register h) (a : A) (t : Register h) : Prop :=
  ∃ rule ∈ finiteRules p (delta a),
    ruleTable h p (need a) (delta a) s.val.mode t.val.mode rule ∧
      applies rule s.val.offset t.val.offset

theorem low_path_exact (h p : ℤ) (need delta : A → ℤ × ℤ)
    (hp : 0 ≤ p) (hNeed : ∀ a, (need a).1 ≤ h ∧ (need a).2 ≤ h)
    (hDelta : ∀ a, |(delta a).1| ≤ p ∧ |(delta a).2| ≤ p)
    (hStock : ∀ a, 0 ≤ (need a).1+(delta a).1 ∧ 0 ≤ (need a).2+(delta a).2)
    (before after : Register h) (word : List A) :
    GuardedPath.Run (compiledStep h p need delta) before word after ↔
      GuardedPath.Low (realStep need delta) (isHigh h) (decode h before) word (decode h after) := by
  have edge {s t : Register h} {a : A} :
      compiledStep h p need delta s a t ↔ realStep need delta (decode h s) a (decode h t) := by
    have one := compiler_step_exact h p (need a) (delta a) s.val t.val hp
      (hNeed a) (hDelta a) s.property t.property
    constructor
    · rintro ⟨r,_,hRule,hApply⟩
      exact one.mpr ⟨r,hRule,hApply⟩
    · intro move
      obtain ⟨r,hRule,hApply⟩ := one.mp move
      exact ⟨r,rules_covered hRule,hRule,hApply⟩
  constructor
  · intro run
    induction run with
    | nil q => exact .nil (code_below q)
    | @cons s a t w z hEdge _ ih =>
      exact .cons (code_below s) (edge.mp hEdge) ih
  · intro path
    generalize hs : (decode h before) = s at path
    generalize ht : (decode h after) = t at path
    induction path generalizing before after with
    | @nil s hsLow =>
      have hEq := (decode_injective h) (hs.trans ht.symm)
      subst after
      exact .nil _
    | @cons s a t w z sLow move rest ih =>
      have htLow : ¬ isHigh h t := by cases rest <;> assumption
      have hNonneg : nonnegative t := by
        have hStockN := hStock a
        have hMove : permitted (need a) (delta a) s t := move
        unfold permitted at hMove
        unfold nonnegative
        omega
      obtain ⟨code,hCode⟩ := exists_code hNonneg htLow
      have hEdge : realStep need delta (decode h before) a (decode h code) := by
        rw [hs,hCode]
        exact move
      exact .cons (edge.mpr hEdge) (ih code after hCode ht)

end FlowStripCompiler
/-! Exact first/last boundary languages. This section follows PathDecomposition
and LowPathBridge in the combined proof. -/

namespace GuardedPath

variable {Q A : Type}

def reverseStep (step : Q → A → Q → Prop) (s : Q) (a : A) (t : Q) : Prop := step t a s

theorem Low.snoc {step : Q → A → Q → Prop} {high : Q → Prop} {s u t : Q}
    {w : List A} {a : A} (hw : Low step high s w u) (edge : step u a t)
    (ht : ¬ high t) : Low step high s (w ++ [a]) t := by
  induction hw with
  | nil hu => exact .cons hu edge (.nil ht)
  | cons hs ha _ ih => exact .cons hs ha (ih edge)

theorem Low.reverse {step : Q → A → Q → Prop} {high : Q → Prop} {s t : Q}
    {w : List A} (hw : Low step high s w t) :
    Low (reverseStep step) high t w.reverse s := by
  induction hw with
  | nil h => exact .nil h
  | cons hl edge _ ih =>
    rw [List.reverse_cons]
    exact ih.snoc edge hl

theorem first_snoc {step : Q → A → Q → Prop} {high : Q → Prop} {s u t : Q}
    {front : List A} {edge : A}
    (inside : Low step high s front u) (cross : step u edge t) (outside : high t) :
    First step high s (front ++ [edge]) t := by
  induction inside with
  | nil h => exact .cons h cross (.nil outside)
  | cons h a _ ih => exact .cons h a (ih cross)

theorem first_split {step : Q → A → Q → Prop} {high : Q → Prop} {s t : Q}
    {w : List A} (first : First step high s w t) :
    (s=t ∧ w=[]) ∨
    ∃ u front label, w = front ++ [label] ∧ Low step high s front u ∧ step u label t := by
  induction first with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons s a u w t hl ha tail ih =>
    rcases ih with ⟨he,hNil⟩ | ⟨mid,front,label,heq,hPath,hCross⟩
    · subst u
      subst w
      exact .inr ⟨s,[],a,rfl,.nil hl,ha⟩
    · exact .inr ⟨mid,a::front,label, congrArg (List.cons a) heq, .cons hl ha hPath, hCross⟩

theorem last_iff_reverse_first {step : Q → A → Q → Prop} {high : Q → Prop}
    {s t : Q} {w : List A} :
    Last step high s w t ↔ First (reverseStep step) high t w.reverse s := by
  constructor
  · intro h
    cases h with
    | nil hs => exact .nil hs
    | cons hs hEdge hRest =>
      rw [List.reverse_cons]
      exact first_snoc hRest.reverse hEdge hs
  · intro h
    have hs := First.finalHigh _ _ h
    rcases first_split h with ⟨he,hNil⟩ | ⟨u,front,label,hSplit,hLow,hCross⟩
    · subst t
      have hw : w = [] := by simpa using congrArg List.reverse hNil
      subst w
      exact .nil hs
    · have hw : w = label :: front.reverse := by simpa using congrArg List.reverse hSplit
      rw [hw]
      simpa only [reverseStep] using (Last.cons hs (step := step) (j := label) hCross hLow.reverse)

end GuardedPath

namespace FlowStripCompiler

open BoundaryEncoding

/-- The first high crossing has one bounded control coordinate and one
unbounded nonnegative offset. This is the precise representation used for
the two endpoint tallies. -/
def outlet (h : ℤ) (firstUnbounded : Bool) (small offset : ℤ) : ℤ × ℤ :=
  if firstUnbounded then (h+offset,small) else (small,h+offset)

theorem outlet_shape (h p : ℤ) (before : Register h) (target : ℤ × ℤ)
    (high : isHigh h target)
    (dx : target.1 - (decode h before).1 ≤ p)
    (dy : target.2 - (decode h before).2 ≤ p) :
    ∃ firstUnbounded small offset, h ≤ small ∧ small < h+p ∧ 0 ≤ offset ∧
      outlet h firstUnbounded small offset = target := by
  have low : (decode h before).1 < h ∨ (decode h before).2 < h := by
    have one := code_below before
    unfold isHigh at one
    omega
  rcases BoundaryEncoding.high_crossing h p (decode h before) target low high ⟨dx,dy⟩ with hA | hB
  · refine ⟨false,target.1,target.2-h,hA.1,hA.2,by have hv := high.2; omega,?_⟩
    simp [outlet]
  · refine ⟨true,target.2,target.1-h,hB.1,hB.2,by have hu := high.1; omega,?_⟩
    simp [outlet]

variable {A : Type}

theorem low_terminal {h : ℤ} {need delta : A → ℤ × ℤ} {s t : ℤ × ℤ} {w : List A}
    (hStock : ∀ a, 0 ≤ (need a).1+(delta a).1 ∧ 0 ≤ (need a).2+(delta a).2)
    (path : GuardedPath.Low (realStep need delta) (isHigh h) s w t)
    (hStart : nonnegative s) : nonnegative t ∧ ¬ isHigh h t := by
  induction path with
  | nil hl => exact ⟨hStart,hl⟩
  | @cons s a mid w t _ move _ ih =>
    apply ih
    have hStockN := hStock a
    change permitted (need a) (delta a) s mid at move
    unfold permitted at move
    unfold nonnegative
    omega

theorem entrance_iff_table_prefix (h p : ℤ) (need delta : A → ℤ × ℤ)
    (hp : 0 ≤ p) (hNeed : ∀ a, (need a).1 ≤ h ∧ (need a).2 ≤ h)
    (hDelta : ∀ a, |(delta a).1| ≤ p ∧ |(delta a).2| ≤ p)
    (hStock : ∀ a, 0 ≤ (need a).1+(delta a).1 ∧ 0 ≤ (need a).2+(delta a).2)
    (start : Register h) (target : ℤ × ℤ) (word : List A) :
    GuardedPath.First (realStep need delta) (isHigh h) (decode h start) word target ↔
    ∃ before front label, word = front ++ [label] ∧
      GuardedPath.Run (compiledStep h p need delta) start front before ∧
      realStep need delta (decode h before) label target ∧ isHigh h target := by
  constructor
  · intro first
    have ht := GuardedPath.First.finalHigh _ _ first
    rcases GuardedPath.first_split first with ⟨he,_⟩ | ⟨u,front,label,hw,hLow,hEdge⟩
    · exact (code_below start (he.symm ▸ ht)).elim
    · have hnStart : nonnegative (decode h start) := by
        have hs : 0 ≤ h := by
          obtain ⟨⟨m,off⟩,hValid⟩ := start
          cases m <;> simp [valid] at hValid <;> omega
        exact decode_nonnegative h start hs start.property
      obtain ⟨hn,hl⟩ := low_terminal hStock hLow hnStart
      obtain ⟨code,hDecode⟩ := exists_code hn hl
      refine ⟨code,front,label,hw,?_, by rwa [hDecode],ht⟩
      apply (low_path_exact h p need delta hp hNeed hDelta hStock start code front).mpr
      rwa [hDecode]
  · rintro ⟨before,front,label,rfl,hLow,hEdge,hHigh⟩
    exact GuardedPath.first_snoc
      ((low_path_exact h p need delta hp hNeed hDelta hStock start before front).mp hLow)
      hEdge hHigh

end FlowStripCompiler
/-! The first-high transition in the same finite-control model as low moves. -/

namespace FlowStripCompiler

open BoundaryEncoding

def outletRule (h : ℤ) (delta : ℤ × ℤ) :
    Mode → Bool × ℤ × Rule
  | .finite u v => (true,v+delta.2,.reset 0 (u+delta.1-h))
  | .first v => (true,v+delta.2,.drift delta.1)
  | .second u => (false,u+delta.1,.drift delta.2)

def outletGuard (need : ℤ × ℤ) : Mode → Prop
  | .finite u v => need.1 ≤ u ∧ need.2 ≤ v
  | .first v => need.2 ≤ v
  | .second u => need.1 ≤ u

/-- One bounded port tag and one counter operation suffice for each source
control and move. The output coordinates are exactly those of the first
high point. -/
theorem outlet_table_exact (h p : ℤ) (need delta target : ℤ × ℤ)
    (source : Register h) (hNeed : need.1 ≤ h ∧ need.2 ≤ h)
    (hDelta : |delta.1| ≤ p ∧ |delta.2| ≤ p) :
    (permitted need delta (decode h source) target ∧ isHigh h target) ↔
    let (side,small,rule) := outletRule h delta source.val.mode
    outletGuard need source.val.mode ∧ h ≤ small ∧ small < h+p ∧
      rule ∈ finiteRules p delta ∧
      ∃ offset : ℤ, 0 ≤ offset ∧ applies rule source.val.offset offset ∧
        outlet h side small offset = target := by
  obtain ⟨⟨mode,old⟩,hSource⟩ := source
  obtain ⟨u,v⟩ := target
  have hX := abs_le.mp hDelta.1
  have hY := abs_le.mp hDelta.2
  have hp : 0 ≤ p := by omega
  have hNeedX := hNeed.1
  have hNeedY := hNeed.2
  cases mode with
  | finite x y =>
    change 0 ≤ x ∧ x < h ∧ 0 ≤ y ∧ y < h ∧ old = 0 at hSource
    obtain ⟨hx0,hx,hy0,hy,rfl⟩ := hSource
    simp only [decode,permitted,isHigh,outletRule,outletGuard,
      applies,outlet,ite_true,Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨⟨hNX,hNY,rfl,rfl⟩,hU,hV⟩
      refine ⟨⟨hNX,hNY⟩,hV,by omega,?_,x+delta.1-h,by omega,rfl,by omega,rfl⟩
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(0,x+delta.1-h),Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl,hp⟩,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,rfl⟩
    · rintro ⟨⟨hNX,hNY⟩,hSmall,_,_,offset,hOffset,rfl,hU,hV⟩
      exact ⟨⟨hNX,hNY,by omega,hV.symm⟩,by omega,by omega⟩
  | first y =>
    change 0 ≤ y ∧ y < h ∧ 0 ≤ old at hSource
    obtain ⟨hy0,hy,ho⟩ := hSource
    simp only [decode,permitted,isHigh,outletRule,outletGuard,
      applies,outlet,ite_true,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hNX,hNY,rfl,rfl⟩,hU,hV⟩
      exact ⟨hNY,hV,by omega,by simp [finiteRules],old+delta.1,by omega,rfl,by omega,rfl⟩
    · rintro ⟨hNY,hSmall,_,_,offset,hOffset,rfl,hU,hV⟩
      exact ⟨⟨by omega,hNY,by omega,hV.symm⟩,by omega,by omega⟩
  | second x =>
    change 0 ≤ x ∧ x < h ∧ 0 ≤ old at hSource
    obtain ⟨hx0,hx,ho⟩ := hSource
    simp only [decode,permitted,isHigh,outletRule,outletGuard,
      applies,outlet,Bool.false_eq_true,ite_false,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hNX,hNY,rfl,rfl⟩,hU,hV⟩
      exact ⟨hNX,hU,by omega,by simp [finiteRules],old+delta.2,by omega,rfl,rfl,by omega⟩
    · rintro ⟨hNX,hSmall,_,_,offset,hOffset,rfl,hU,hV⟩
      exact ⟨⟨hNX,by omega,hU.symm,by omega⟩,by omega,by omega⟩

variable {A : Type}

/-- A native high transition, with its unique emitted boundary coordinate
tags, has a parameter-bounded strip table representation. -/
def compiledOutlet (h p : ℤ) (need delta : A → ℤ × ℤ)
    (source : Register h) (label : A) (target : ℤ × ℤ) : Prop :=
  let (side,small,rule) := outletRule h (delta label) source.val.mode
  outletGuard (need label) source.val.mode ∧ h ≤ small ∧ small < h+p ∧
    rule ∈ finiteRules p (delta label) ∧
    ∃ offset : ℤ, 0 ≤ offset ∧ applies rule source.val.offset offset ∧
      outlet h side small offset = target

theorem entrance_iff_tables (h p : ℤ) (need delta : A → ℤ × ℤ)
    (hp : 0 ≤ p) (hNeed : ∀ a, (need a).1 ≤ h ∧ (need a).2 ≤ h)
    (hDelta : ∀ a, |(delta a).1| ≤ p ∧ |(delta a).2| ≤ p)
    (hStock : ∀ a, 0 ≤ (need a).1+(delta a).1 ∧ 0 ≤ (need a).2+(delta a).2)
    (start : Register h) (target : ℤ × ℤ) (word : List A) :
    GuardedPath.First (realStep need delta) (isHigh h) (decode h start) word target ↔
      ∃ before front label, word = front ++ [label] ∧
        GuardedPath.Run (compiledStep h p need delta) start front before ∧
        compiledOutlet h p need delta before label target := by
  rw [entrance_iff_table_prefix h p need delta hp hNeed hDelta hStock]
  simp only [realStep,compiledOutlet]
  simp_rw [outlet_table_exact h p _ _ target _ (hNeed _) (hDelta _)]

end FlowStripCompiler
/-! The finite strip and outlet rules execute as bounded unit-action macros. -/

namespace FlowStripCompiler

def actions : Rule → List CounterMacros.Instruction
  | .drift d => List.replicate d.toNat .push ++ List.replicate (-d).toNat .pop
  | .reset u v => CounterMacros.reset u.toNat v.toNat

theorem reset_nonnegative {r : Rule} {p : ℤ} {delta : ℤ × ℤ}
    (hr : r ∈ finiteRules p delta) :
    match r with
    | .drift _ => True
    | .reset old new => 0 ≤ old ∧ 0 ≤ new := by
  cases r with
  | drift => trivial
  | reset old new =>
    rcases Finset.mem_union.mp hr with hDrift | hReset
    · simp at hDrift
    · obtain ⟨⟨u,v⟩,hUV,hEq⟩ := Finset.mem_image.mp hReset
      cases hEq
      obtain ⟨hOld,hNew⟩ := Finset.mem_product.mp hUV
      exact ⟨(Finset.mem_Icc.mp hOld).1,(Finset.mem_Icc.mp hNew).1⟩

theorem unit_actions_exact {r : Rule} {p : ℤ} {delta : ℤ × ℤ}
    (hr : r ∈ finiteRules p delta) (s t : ℕ) :
    CounterMacros.run (actions r) s = some t ↔ applies r (s : ℤ) (t : ℤ) := by
  cases r with
  | drift d =>
    by_cases h : 0 ≤ d
    · have hOpp : (-d).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      have hd : (d.toNat : ℤ) = d := Int.toNat_of_nonneg h
      rw [actions,hOpp,List.replicate_zero,List.append_nil,CounterMacros.push_exact]
      simp only [Option.some.injEq,applies]
      omega
    · have hOpp : d.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      have hd : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega)
      rw [actions,hOpp,List.replicate_zero,List.nil_append,CounterMacros.pop_exact]
      by_cases hLe : (-d).toNat ≤ s
      · simp only [ite_eq_left hLe,Option.some.injEq,applies]
        omega
      · simp only [ite_eq_right hLe,reduceCtorEq,applies,false_iff]
        omega
  | reset old new =>
    have h := reset_nonnegative hr
    have hOld : (old.toNat : ℤ) = old := Int.toNat_of_nonneg h.1
    have hNew : (new.toNat : ℤ) = new := Int.toNat_of_nonneg h.2
    rw [actions,CounterMacros.reset_exact]
    by_cases hs : s = old.toNat
    · simp only [ite_eq_left hs,Option.some.injEq,applies]
      omega
    · simp only [ite_eq_right hs,reduceCtorEq,applies,false_iff]
      omega

end FlowStripCompiler
/-! Turn exact strip updates into the action lists of a counter macro. -/

namespace FlowMacroExpansion

open CounterGrammar CounterMacros

def translate : CounterMacros.Instruction → Action
  | .idle => .stay
  | .zero => .zero
  | .push => .push
  | .pop => .pop

theorem translate_exact (instruction : CounterMacros.Instruction) (u v : ℕ) :
    (translate instruction).step u v ↔ CounterMacros.next instruction u = some v := by
  cases instruction <;> cases u <;> simp [translate,Action.step,CounterMacros.next] <;> omega

variable {A : Type}

def silent (program : List CounterMacros.Instruction) : List (Action × Option A) :=
  program.map (fun action => (translate action,none))

theorem silent_exact (program : List CounterMacros.Instruction) (u v : ℕ) :
    ActionsRun (silent (A := A) program) u v ↔ CounterMacros.run program u = some v := by
  induction program generalizing u with
  | nil =>
    constructor
    · intro h
      cases h
      rfl
    · intro h
      have he : u=v := Option.some.inj h
      subst v
      exact .nil _
  | cons act tail ih =>
    constructor
    · intro h
      cases h with
      | cons hStep hRest =>
        have he := (translate_exact act _ _).mp hStep
        have ht := (ih _).mp hRest
        simp [CounterMacros.run,he,ht]
    · intro h
      cases he : CounterMacros.next act u with
      | none => simp [CounterMacros.run,he] at h
      | some k =>
        have ht : CounterMacros.run tail k = some v := by simpa [CounterMacros.run,he] using h
        exact .cons ((translate_exact act u k).mpr he) ((ih k).mpr ht)

theorem silent_empty (program : List CounterMacros.Instruction) :
    (silent (A := A) program).filterMap Prod.snd = [] := by
  simp [silent,List.filterMap_map]

def labeled (label : A) (program : List CounterMacros.Instruction) : List (Action × Option A) :=
  (.stay,some label) :: silent program

theorem labeled_exact (label : A) (program : List CounterMacros.Instruction) (u v : ℕ) :
    ActionsRun (labeled label program) u v ↔ CounterMacros.run program u = some v := by
  constructor
  · intro h
    cases h with
    | cons hs ht =>
      have he : u = _ := hs
      subst_vars
      exact (silent_exact program _ _).mp ht
  · intro h
    exact .cons (rfl : u=u) ((silent_exact program _ _).mpr h)

theorem labeled_output (label : A) (program : List CounterMacros.Instruction) :
    (labeled label program).filterMap Prod.snd = [label] := by
  simp [labeled,silent_empty]

end FlowMacroExpansion

namespace FlowStripCompiler

open FlowMacroExpansion

theorem unit_macro_exact {A : Type} (label : A) {p : ℤ} {delta : ℤ × ℤ} {rule : Rule}
    (h : rule ∈ finiteRules p delta) (u v : ℕ) :
    ActionsRun (labeled label (actions rule)) u v ↔ applies rule (u : ℤ) (v : ℤ) :=
  (labeled_exact _ _ _ _).trans (unit_actions_exact h u v)

end FlowStripCompiler
/-! The finite strip rule table as a macro graph with a natural counter. -/

namespace FlowStripCompiler

open BoundaryEncoding FlowMacroExpansion CounterGrammar

abbrev Control (h : ℤ) := {mode : Mode // mode ∈ modes h}

noncomputable instance (h : ℤ) : Fintype (Control h) := (modes_finite h).fintype

variable {A : Type}

def ValidReset (h : ℤ) (source target : Mode) : Rule → Prop
  | .drift _ => True
  | .reset u v => valid h ⟨source,u⟩ ∧ valid h ⟨target,v⟩

structure StripEdge (h p : ℤ) (need delta : A → ℤ × ℤ) where
  source : Control h
  target : Control h
  label : A
  rule : Rule
  finite : rule ∈ finiteRules p (delta label)
  table : ruleTable h p (need label) (delta label) source.val target.val rule
  resets : ValidReset h source.val target.val rule

instance [Finite A] {h p : ℤ} {need delta : A → ℤ × ℤ} : Finite (StripEdge h p need delta) :=
  Finite.of_injective (fun arc : StripEdge h p need delta =>
    ((arc.source,arc.target,⟨arc.label,⟨arc.rule,arc.finite⟩⟩) :
      Control h × Control h × ((a : A) × {r : Rule // r ∈ finiteRules p (delta a)})))
    (by
      rintro ⟨s,t,a,r,hr,hs,ht⟩ ⟨u,v,b,q,hq,hu,hv⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,hArc⟩ := he
      have hLabel : a=b := congrArg Sigma.fst hArc
      subst b
      have hRule : r=q := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp hArc).2)
      subst q
      rfl)

def StripEdge.macro {h p : ℤ} {need delta : A → ℤ × ℤ}
    (arc : StripEdge h p need delta) : Macro (Control h) A :=
  ⟨arc.source,arc.target,labeled arc.label (actions arc.rule)⟩

def registerControl {h : ℤ} (state : Register h) : Control h := by
  refine ⟨state.val.mode,?_⟩
  obtain ⟨⟨mode,offset⟩,hValid⟩ := state
  cases mode with
  | finite => exact ⟨hValid.1,hValid.2.1,hValid.2.2.1,hValid.2.2.2.1⟩
  | first => exact ⟨hValid.1,hValid.2.1⟩
  | second => exact ⟨hValid.1,hValid.2.1⟩

theorem register_nat {h : ℤ} (state : Register h) : 0 ≤ state.val.offset := by
  obtain ⟨⟨mode,offset⟩,hValid⟩ := state
  cases mode
  · exact hValid.2.2.2.2.ge
  · exact hValid.2.2
  · exact hValid.2.2

theorem strip_move_exact (h p : ℤ) (need delta : A → ℤ × ℤ)
    (source target : Register h) (label : A) :
    compiledStep h p need delta source label target ↔
      ∃ arc : StripEdge h p need delta, arc.source = registerControl source ∧
        arc.target = registerControl target ∧ arc.label = label ∧
        ActionsRun arc.macro.actions source.val.offset.toNat target.val.offset.toNat := by
  have hS : (source.val.offset.toNat : ℤ) = source.val.offset :=
    Int.toNat_of_nonneg (register_nat source)
  have hT : (target.val.offset.toNat : ℤ) = target.val.offset :=
    Int.toNat_of_nonneg (register_nat target)
  constructor
  · rintro ⟨rule,hFinite,hTable,hApplies⟩
    have hReset : ValidReset h source.val.mode target.val.mode rule := by
      cases rule with
      | drift => trivial
      | reset u v =>
        obtain ⟨hu,hv⟩ := hApplies
        exact ⟨by simpa [← hu] using source.property, by simpa [← hv] using target.property⟩
    let arc : StripEdge h p need delta :=
      ⟨registerControl source,registerControl target,label,rule,hFinite,hTable,hReset⟩
    refine ⟨arc,rfl,rfl,rfl,?_⟩
    apply (unit_macro_exact label hFinite _ _).mpr
    rwa [hS,hT]
  · rintro ⟨arc,hFrom,hTo,hTag,hExec⟩
    have hApply := (unit_macro_exact arc.label arc.finite _ _).mp hExec
    rw [hS,hT] at hApply
    refine ⟨arc.rule,by simpa [hTag] using arc.finite,?_,hApply⟩
    have hTab := arc.table
    rwa [hFrom,hTo,hTag] at hTab

theorem strip_arc_valid {h p : ℤ} {need delta : A → ℤ × ℤ}
    (arc : StripEdge h p need delta) {u v : ℕ}
    (hRun : ActionsRun arc.macro.actions u v) :
    valid h ⟨arc.source.val,(u:ℤ)⟩ ∧ valid h ⟨arc.target.val,(v:ℤ)⟩ := by
  have hStep := (unit_macro_exact arc.label arc.finite u v).mp hRun
  have hTable := arc.table
  have hResets := arc.resets
  cases er : arc.rule with
  | reset old new =>
    rw [er] at hStep hResets
    change valid h ⟨arc.source.val,old⟩ ∧ valid h ⟨arc.target.val,new⟩ at hResets
    obtain ⟨hOld,hNew⟩ := hStep
    simpa [hOld,hNew] using hResets
  | drift amount =>
    rw [er] at hTable
    have hFrom := arc.source.property
    have hTo := arc.target.property
    cases es : arc.source.val <;> cases et : arc.target.val <;>
      simp [ruleTable,valid,modes,es,et] at hTable hFrom hTo ⊢
    all_goals exact ⟨hFrom,hTo⟩

theorem strip_macro_exact (h p : ℤ) (need delta : A → ℤ × ℤ)
    (source target : Register h) (word : List A) :
    GuardedPath.Run (compiledStep h p need delta) source word target ↔
      MacroRun (StripEdge.macro (h := h) (p := p) (need := need) (delta := delta))
        (registerControl source) source.val.offset.toNat word
        (registerControl target) target.val.offset.toNat := by
  constructor
  · intro hRun
    induction hRun with
    | nil q => exact .nil _ _
    | @cons s label u rest t hMove _ ih =>
      obtain ⟨arc,hs,hu,ha,hDo⟩ := (strip_move_exact h p need delta s u label).mp hMove
      have hSuffix : MacroRun StripEdge.macro arc.target u.val.offset.toNat rest
          (registerControl t) t.val.offset.toNat := hu.symm ▸ ih
      have all := MacroRun.cons (macros := StripEdge.macro) (i := arc) hDo hSuffix
      simpa [StripEdge.macro,labeled_output,hs,ha] using all
  · intro hRun
    generalize hs : registerControl source = startCtrl at hRun
    generalize hu : source.val.offset.toNat = u at hRun
    generalize ht : registerControl target = finalCtrl at hRun
    generalize hv : target.val.offset.toNat = v at hRun
    induction hRun generalizing source target with
    | nil q height =>
      have hSame : source = target := by
        apply decode_injective h
        have hMode : source.val.mode = target.val.mode := congrArg Subtype.val (hs.trans ht.symm)
        have hOffset : source.val.offset = target.val.offset := by
          have hA := Int.toNat_of_nonneg (register_nat source)
          have hB := Int.toNat_of_nonneg (register_nat target)
          rw [hu] at hA
          rw [hv] at hB
          exact hA.symm.trans hB
        simp [decode,hMode,hOffset]
      subst target
      exact .nil _
    | @cons arc before after last back finish hExec _ ih =>
      have hCode := (strip_arc_valid arc hExec).2
      let middle : Register h := ⟨⟨arc.target.val,(after : ℤ)⟩,hCode⟩
      have hMControl : registerControl middle = arc.target := by apply Subtype.ext; rfl
      have hMOffset : middle.val.offset.toNat = after := by simp [middle]
      have hFirst : compiledStep h p need delta source arc.label middle := by
        apply (strip_move_exact h p need delta source middle arc.label).mpr
        exact ⟨arc,hs.symm,hMControl.symm,rfl,by simpa only [hu,hMOffset] using hExec⟩
      have hTail := ih middle target hMControl hMOffset ht hv
      simpa [StripEdge.macro,labeled_output] using (GuardedPath.Run.cons hFirst hTail)

theorem strip_macro_retains_valid (h p : ℤ) (need delta : A → ℤ × ℤ) (s t : Control h)
    (u v : ℕ) (word : List A)
    (run : MacroRun (StripEdge.macro (h := h) (p := p) (need := need) (delta := delta)) s u word t v)
    (start_valid : valid h ⟨s.val,(u : ℤ)⟩) :
    valid h ⟨t.val,(v : ℤ)⟩ := by
  induction run with
  | nil _ _ => exact start_valid
  | @cons arc a b c suffix final hArc _ ih =>
    exact ih (strip_arc_valid arc hArc).2

end FlowStripCompiler
/-! Each first-high move is one native finite macro to a bounded port. -/

namespace FlowStripCompiler

open BoundaryEncoding FlowMacroExpansion

abbrev HighPort (h p : ℤ) := Bool × {small : ℤ // small ∈ Finset.Ico h (h+p)}

def HighPort.point {h p : ℤ} (port : HighPort h p) (offset : ℕ) : ℤ × ℤ :=
  outlet h port.1 port.2.val offset

theorem HighPort.is_high {h p : ℤ} (port : HighPort h p) (offset : ℕ) :
    isHigh h (port.point offset) := by
  have hSmall := (Finset.mem_Ico.mp port.2.property).1
  cases hSide : port.1 <;> simp [HighPort.point,outlet,hSide,isHigh,hSmall]

variable {A : Type}

def admissibleExit (h p : ℤ) (need delta : A → ℤ × ℤ)
    (source : Control h) (label : A) : Prop :=
  let (side,small,rule) := outletRule h (delta label) source.val
  outletGuard (need label) source.val ∧ h ≤ small ∧ small < h+p ∧
    rule ∈ finiteRules p (delta label)

abbrev ExitEdge (h p : ℤ) (need delta : A → ℤ × ℤ) :=
  {x : Control h × A // admissibleExit h p need delta x.1 x.2}

def ExitEdge.port {h p : ℤ} {need delta : A → ℤ × ℤ}
    (arc : ExitEdge h p need delta) : HighPort h p := by
  let code := outletRule h (delta arc.val.2) arc.val.1.val
  exact ⟨code.1,⟨code.2.1,Finset.mem_Ico.mpr ⟨arc.property.2.1,arc.property.2.2.1⟩⟩⟩

def ExitEdge.rule {h p : ℤ} {need delta : A → ℤ × ℤ}
    (arc : ExitEdge h p need delta) : Rule :=
  (outletRule h (delta arc.val.2) arc.val.1.val).2.2

theorem ExitEdge.rule_valid {h p : ℤ} {need delta : A → ℤ × ℤ}
    (arc : ExitEdge h p need delta) : arc.rule ∈ finiteRules p (delta arc.val.2) :=
  arc.property.2.2.2

theorem outlet_macro_exact (h p : ℤ) (need delta : A → ℤ × ℤ) (source : Register h)
    (label : A) (target : ℤ × ℤ) :
    compiledOutlet h p need delta source label target ↔
      ∃ (arc : ExitEdge h p need delta) (offset : ℕ),
        arc.val = (registerControl source,label) ∧
        ActionsRun (labeled label (actions arc.rule)) source.val.offset.toNat offset ∧
        arc.port.point offset = target := by
  let code := outletRule h (delta label) source.val.mode
  change outletGuard (need label) source.val.mode ∧ h ≤ code.2.1 ∧ code.2.1 < h+p ∧
    code.2.2 ∈ finiteRules p (delta label) ∧
    (∃ o : ℤ, 0 ≤ o ∧ applies code.2.2 source.val.offset o ∧
      outlet h code.1 code.2.1 o = target) ↔ _
  have hSource : (source.val.offset.toNat : ℤ) = source.val.offset :=
    Int.toNat_of_nonneg (register_nat source)
  constructor
  · rintro ⟨hGuard,hSmall,hLarge,hRule,o,hOff,hApply,hPoint⟩
    let arc : ExitEdge h p need delta :=
      ⟨(registerControl source,label),hGuard,hSmall,hLarge,hRule⟩
    refine ⟨arc,o.toNat,rfl,?_,?_⟩
    · apply (unit_macro_exact label hRule _ _).mpr
      rwa [hSource,Int.toNat_of_nonneg hOff]
    · change outlet h code.1 code.2.1 (o.toNat : ℤ) = target
      rwa [Int.toNat_of_nonneg hOff]
  · rintro ⟨⟨⟨mode,a⟩,allowed⟩,offset,he,hExec,hPoint⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    refine ⟨allowed.1,allowed.2.1,allowed.2.2.1,allowed.2.2.2,offset,by positivity,?_,hPoint⟩
    have hRun := (unit_macro_exact a allowed.2.2.2 _ _).mp hExec
    rwa [hSource] at hRun

end FlowStripCompiler
/-! Loader connections to the low-region control graph. -/

namespace FlowStripCompiler

open CounterGrammar FlowMacroExpansion FlowPhaseLoader BoundaryEncoding

variable {A : Type}

def FixedChoice (h : ℕ) := Option (Fin h)

instance (h : ℕ) : Finite (FixedChoice h) := inferInstanceAs (Finite (Option (Fin h)))

def shortRegister (h : ℕ) (positive : 0 < h) (v : Fin h) : Register h :=
  ⟨⟨.finite 0 v.val,0⟩,by
    refine ⟨le_rfl,?_,by positivity,?_,rfl⟩
    · exact_mod_cast positive
    · exact_mod_cast v.isLt⟩

def longRegister (h : ℕ) (positive : 0 < h) (offset : ℕ) : Register h :=
  ⟨⟨.second 0,offset⟩,⟨le_rfl,by exact_mod_cast positive,by positivity⟩⟩

def fixedLinks (h : ℕ) (positive : 0 < h) (tag : A) :
    FixedChoice h → State × Control h × List (Action × Option A)
  | none => (.high,registerControl (longRegister h positive 0),[])
  | some v => (.start,registerControl (shortRegister h positive v),
      List.replicate v.val (.stay,some tag))

def freeLinks (h : ℕ) (mode : Control h) : State × Control h × List (Action × Option A) :=
  let flag := match mode.val with | .finite _ _ => State.start | _ => State.high
  (flag,mode,[])

def grounded {I : Type} (leader : Arc → Macro State A)
    (links : I → State × C × List (Action × Option A))
    (state : C) (height : ℕ) (word : List A) : Prop :=
  ∃ i : I, ∃ front mid,
    (links i).2.1 = state ∧ word = front ++ (links i).2.2.filterMap Prod.snd ∧
    MacroRun leader .start 0 front (links i).1 mid ∧
    ActionsRun (links i).2.2 mid height

theorem fixed_loader_exact (h : ℕ) (positive : 0 < h) (tag : A)
    (state : Control h) (height : ℕ) (word : List A) :
    grounded (preload h (some tag)) (fixedLinks h positive tag) state height word ↔
      ∃ (s : ℕ) (r : Register h), decode h r = (0,(s : ℤ)) ∧
        state = registerControl r ∧ height = r.val.offset.toNat ∧ word = List.replicate s tag := by
  constructor
  · rintro ⟨choice,front,mid,hState,hWord,hPath,hAction⟩
    cases choice with
    | none =>
      have hEmit := (start_high_exact h (some tag) front mid).mp hPath
      have hSame : mid=height := by cases hAction; rfl
      subst mid
      refine ⟨h+height,longRegister h positive height,?_,hState.symm,?_,?_⟩
      · simp [decode,longRegister]
      · simp [longRegister]
      · simpa [fixedLinks,hEmit] using hWord
    | some v =>
      obtain ⟨rfl,rfl⟩ := (start_start_exact h (some tag) front mid).mp hPath
      have hFinal := (repeat_stay_exact (some tag) v.val 0 height).mp hAction
      subst height
      exact ⟨v.val,shortRegister h positive v,rfl,hState.symm,rfl,
        by simpa [fixedLinks,repeat_label_exact] using hWord⟩
  · rintro ⟨s,r,hPoint,rfl,rfl,rfl⟩
    by_cases hSmall : s<h
    · let v : Fin h := ⟨s,hSmall⟩
      have he : r = shortRegister h positive v := decode_injective h (hPoint.trans rfl)
      subst r
      exact ⟨some v,[],0,rfl,by simp [fixedLinks,v],
        .nil _ _,(repeat_stay_exact (some tag) v.val 0 0).mpr rfl⟩
    · let u := s-h
      have hEq : h+u=s := by dsimp [u]; omega
      have he : r = longRegister h positive u := by
        apply decode_injective h
        change decode h r = decode h (longRegister h positive u)
        rw [hPoint]
        change (0,(s : ℤ)) = (0,(h : ℤ) + (u : ℤ))
        have he : (s : ℤ) = (h : ℤ) + (u : ℤ) := by exact_mod_cast hEq.symm
        exact congrArg (fun i : ℤ => ((0 : ℤ),i)) he
      subst r
      refine ⟨none,List.replicate s tag,u,rfl,by simp [fixedLinks],?_,?_⟩
      · apply (start_high_exact h (some tag) _ u).mpr
        rw [hEq]
        rfl
      · change ActionsRun ([] : List (Action × Option A)) u (Int.toNat (u : ℤ))
        simpa using (ActionsRun.nil u : ActionsRun ([] : List (Action × Option A)) u u)

theorem free_loader_exact (h : ℕ) (state : Control h) (height : ℕ) (word : List A) :
    grounded (preload 0 none) (freeLinks h) state height word ↔
      ∃ r : Register h, state = registerControl r ∧ height = r.val.offset.toNat ∧ word = [] := by
  constructor
  · rintro ⟨mode,front,mid,hState,hWord,hPath,hAction⟩
    have he : mid=height := by cases hAction; rfl
    subst mid
    subst state
    have hMode := mode.property
    cases hm : mode.val with
    | finite u v =>
      simp only [freeLinks,hm] at hPath
      obtain ⟨rfl,rfl⟩ := (start_start_exact 0 none front height).mp hPath
      have hValid : valid h ⟨mode.val,0⟩ := by
        simp [hm,valid,modes] at hMode ⊢
        exact hMode
      refine ⟨⟨⟨mode.val,0⟩,hValid⟩,?_,rfl,?_⟩
      · apply Subtype.ext
        rfl
      · simpa [freeLinks] using hWord
    | first u | second u =>
      simp only [freeLinks,hm] at hPath
      have hEmpty := (start_high_exact 0 none front height).mp hPath
      have hValid : valid h ⟨mode.val,(height : ℤ)⟩ := by
        simp [hm,valid,modes] at hMode ⊢
        exact hMode
      refine ⟨⟨⟨mode.val,height⟩,hValid⟩,?_,by simp,?_⟩
      · apply Subtype.ext
        rfl
      · simpa [freeLinks,hEmpty] using hWord
  · rintro ⟨r,rfl,rfl,rfl⟩
    refine ⟨registerControl r,[],r.val.offset.toNat,rfl,rfl,?_,.nil _⟩
    obtain ⟨⟨mode,offset⟩,valid⟩ := r
    cases mode with
    | finite =>
      have hz : offset = 0 := valid.2.2.2.2
      subst offset
      exact .nil _ _
    | first | second =>
      apply (start_high_exact 0 (none : Option A) [] _).mpr
      rfl

end FlowStripCompiler
/-! The native links from the low loop to exact unary endpoint drains. -/

namespace FlowStripCompiler

open CounterGrammar FlowMacroExpansion FlowPhaseLoader FlowPhaseDrainer FlowBoundaryTallies
open BoundaryEncoding

variable {A : Type}

def silentEnd (h : ℤ) (mode : Control h) :
    Control h × Option Unit × List (Action × Option A) :=
  (mode,some (),[])

def axisTag (side : Bool) : A ⊕ Marker :=
  if side then .inr .first else .inr .second

def exitLink (h p : ℤ) (need delta : A → ℤ × ℤ) (arc : ExitEdge h p need delta) :
    Control h × Option Bool × List (Action × Option (A ⊕ Marker)) :=
  (arc.val.1,some arc.port.1,
    labeled (.inl arc.val.2) (actions arc.rule) ++
      List.replicate arc.port.2.val.toNat (.stay,some (axisTag (!arc.port.1))) ++
      List.replicate h.toNat (.stay,some (axisTag arc.port.1)))

def draining {I B C : Type}
    (links : I → C × Option B × List (Action × Option A)) (tag : B → Option A)
    (fromMode : C) (height : ℕ) (word : List A) : Prop :=
  ∃ arc : I, ∃ after finish,
    (links arc).1 = fromMode ∧ word = (links arc).2.2.filterMap Prod.snd ++ finish ∧
    ActionsRun (links arc).2.2 height after ∧
    MacroRun (drain tag) (links arc).2.1 after finish none 0

theorem silent_end_exact (h : ℤ) (mode : Control h) (height : ℕ) (word : List A) :
    draining (silentEnd h) (fun _ => none) mode height word ↔ word = [] := by
  constructor
  · rintro ⟨arc,after,finish,_,hWord,_,hFinal⟩
    have he := (drain_exact (fun _ : Unit => (none : Option A)) () _ _).mp hFinal
    simpa [silentEnd,he] using hWord
  · rintro rfl
    refine ⟨mode,height,[],rfl,rfl,.nil _,?_⟩
    exact (drain_exact (fun _ : Unit => (none : Option A)) () height []).mpr rfl

def endpointWord (side : Bool) (point : ℤ × ℤ) : List (A ⊕ Marker) :=
  if side then List.replicate point.2.toNat (.inr .second) ++
    List.replicate point.1.toNat (.inr .first)
  else List.replicate point.1.toNat (.inr .first) ++
    List.replicate point.2.toNat (.inr .second)

theorem exit_link_run {h p : ℤ} {need delta : A → ℤ × ℤ}
    (arc : ExitEdge h p need delta) (u v : ℕ) :
    ActionsRun (exitLink h p need delta arc).2.2 u v ↔
      ActionsRun (labeled (.inl arc.val.2 : A ⊕ Marker) (actions arc.rule)) u v := by
  unfold exitLink
  rw [List.append_assoc,actions_append]
  constructor
  · rintro ⟨mid,hRun,hTallies⟩
    obtain ⟨last,hB,hC⟩ := actions_append.mp hTallies
    have h1 := (repeat_stay_exact _ _ _ _).mp hB
    have h2 := (repeat_stay_exact _ _ _ _).mp hC
    simpa [h1.trans h2] using hRun
  · intro run
    refine ⟨v,run,actions_append.mpr ⟨v,?_,?_⟩⟩ <;>
      exact (repeat_stay_exact _ _ _ _).mpr rfl

theorem exit_link_emit {h p : ℤ} {need delta : A → ℤ × ℤ}
    (hH : 0 ≤ h) (arc : ExitEdge h p need delta) (after : ℕ) :
    (exitLink h p need delta arc).2.2.filterMap Prod.snd ++
      List.replicate after (axisTag arc.port.1) =
    .inl arc.val.2 :: endpointWord arc.port.1 (arc.port.point after) := by
  have hCast : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hH
  have hTall : (h+(after:ℤ)).toNat = h.toNat + after := by omega
  have hSmall := arc.port.2.property
  cases hs : arc.port.1 <;>
    simp [exitLink,endpointWord,HighPort.point,outlet,hs,axisTag,List.filterMap_append,
      labeled_output,hTall,List.append_assoc]

theorem outlet_drain_sound (h p : ℤ) (hH : 0 ≤ h) (need delta : A → ℤ × ℤ)
    (source : Register h) (word : List (A ⊕ Marker))
    (accepted : draining (exitLink h p need delta) (fun side => some (axisTag side))
      (registerControl source) source.val.offset.toNat word) :
    ∃ label point side, compiledOutlet h p need delta source label point ∧
      word = .inl label :: endpointWord side point := by
  obtain ⟨arc,after,finish,hFrom,hWord,hExec,hDrain⟩ := accepted
  have hFinal := (drain_exact (fun side : Bool => some (axisTag side : A ⊕ Marker))
    arc.port.1 after finish).mp hDrain
  refine ⟨arc.val.2,arc.port.point after,arc.port.1,?_,?_⟩
  · apply (outlet_macro_exact h p need delta source arc.val.2 _).mpr
    have hRun := (exit_link_run arc _ _).mp hExec
    have hReset := (labeled_exact (.inl arc.val.2 : A ⊕ Marker) _ _ _).mp hRun
    exact ⟨arc,after,Prod.ext hFrom rfl,(labeled_exact arc.val.2 _ _ _).mpr hReset,rfl⟩
  · rw [hWord,hFinal]
    exact exit_link_emit hH arc after

theorem outlet_drain_complete (h p : ℤ) (hH : 0 ≤ h) (need delta : A → ℤ × ℤ)
    (source : Register h) (label : A) (point : ℤ × ℤ)
    (step : compiledOutlet h p need delta source label point) :
    ∃ side : Bool, draining (exitLink h p need delta) (fun side => some (axisTag side))
      (registerControl source) source.val.offset.toNat (.inl label :: endpointWord side point) := by
  obtain ⟨arc,after,hEq,hExec,hPoint⟩ :=
    (outlet_macro_exact h p need delta source label point).mp step
  refine ⟨arc.port.1,arc,after,List.replicate after (axisTag arc.port.1),?_,?_,?_,?_⟩
  · exact congrArg Prod.fst hEq
  · have he := exit_link_emit hH arc after
    simpa only [congrArg Prod.snd hEq,hPoint] using he.symm
  · apply (exit_link_run arc _ _).mpr
    apply (labeled_exact (.inl arc.val.2 : A ⊕ Marker) _ _ _).mpr
    exact (labeled_exact label _ _ _).mp hExec
  · exact (drain_exact (fun side : Bool => some (axisTag side : A ⊕ Marker)) arc.port.1 _ _).mpr rfl

end FlowStripCompiler
/-! Compose the loader, guarded strip, and terminal drain. -/

namespace FlowStripCompiler

open CounterGrammar FlowMacroExpansion FlowPhaseLoader FlowPhaseDrainer

variable {A B C I J K : Type}

def outerLink (links : K → C × Option B × List (Action × Option A)) (i : K) :
    (State ⊕ C) × Option B × List (Action × Option A) :=
  (Sum.inr (links i).1,(links i).2)

def buildPhase (loader : Arc → Macro State A) (core : J → Macro C A)
    (inputs : I → State × C × List (Action × Option A))
    (outputs : K → C × Option B × List (Action × Option A)) (tag : B → Option A) :=
  joined (joined loader core inputs) (drain tag) (outerLink outputs)

abbrev initialPhase : (State ⊕ C) ⊕ Option B := .inl (.inl .start)
abbrev finalPhase : (State ⊕ C) ⊕ Option B := .inr none

/-- A composed phase has exactly a loader output, a strip word, and a
drained output, with the same current height through the connections. -/
theorem composed_exact (loader : Arc → Macro State A) (core : J → Macro C A)
    (inputs : I → State × C × List (Action × Option A))
    (outputs : K → C × Option B × List (Action × Option A)) (tag : B → Option A)
    (word : List A) :
    MacroRun (buildPhase loader core inputs outputs tag) initialPhase 0 word finalPhase 0 ↔
    ∃ s t : C, ∃ h k setup mid teardown,
      word = setup ++ (mid ++ teardown) ∧
      grounded loader inputs s h setup ∧
      MacroRun core s h mid t k ∧
      draining outputs tag t k teardown := by
  unfold buildPhase
  rw [serial_exact]
  constructor
  · rintro ⟨out,k,done,body,tail,hWord,hBody,hOut,hDrain⟩
    have hCorePart := (serial_exact loader core inputs .start 0 body (outputs out).1 k).mp hBody
    obtain ⟨selected,u,v,lead,mid,hSplit,hLead,hInput,hCore⟩ := hCorePart
    let setup := lead ++ (inputs selected).2.2.filterMap Prod.snd
    let teardown := (outputs out).2.2.filterMap Prod.snd ++ tail
    refine ⟨(inputs selected).2.1,(outputs out).1,v,k,setup,mid,teardown,?_,
      ⟨selected,lead,u,rfl,rfl,hLead,hInput⟩,hCore,⟨out,done,tail,rfl,rfl,hOut,hDrain⟩⟩
    change word = setup ++ (mid ++ teardown)
    rw [hWord,hSplit]
    simp only [outerLink,setup,teardown,List.append_assoc]
  · rintro ⟨s,t,h,k,setup,mid,teardown,rfl,hSetup,hCore,hTeardown⟩
    obtain ⟨selected,lead,u,hS,rfl,hLead,hInput⟩ := hSetup
    obtain ⟨out,done,tail,hT,rfl,hOut,hDrain⟩ := hTeardown
    subst s
    subst t
    let body := lead ++ ((inputs selected).2.2.filterMap Prod.snd ++ mid)
    refine ⟨out,k,done,body,tail,?_,?_,hOut,hDrain⟩
    · simp only [body,outerLink,List.append_assoc]
    · apply (serial_exact loader core inputs .start 0 body (outputs out).1 k).mpr
      exact ⟨selected,u,h,lead,mid,rfl,hLead,hInput,hCore⟩

end FlowStripCompiler
/-! Accepted macro transcripts of the three compiled scheduling phases. -/

namespace FlowStripCompiler

open CounterGrammar FlowMacroExpansion FlowPhaseLoader FlowPhaseDrainer FlowBoundaryTallies
open BoundaryEncoding

variable {A : Type}

def coreMacros (h p : ℤ) (need delta : A → ℤ × ℤ)
    (arc : StripEdge h p need delta) : Macro (Control h) (A ⊕ Marker) :=
  mapLabels StripEdge.macro Sum.inl arc

theorem core_from_reg (h p : ℤ) (need delta : A → ℤ × ℤ)
    (source : Register h) (target : Control h) (height : ℕ) (word : List (A ⊕ Marker))
    (run : MacroRun (coreMacros h p need delta)
      (registerControl source) source.val.offset.toNat word target height) :
    ∃ (r : Register h) (moves : List A), target = registerControl r ∧
      height = r.val.offset.toNat ∧ word = moves.map Sum.inl ∧
      GuardedPath.Run (compiledStep h p need delta) source moves r := by
  obtain ⟨moves,hWord,hRun⟩ := map_run_complete StripEdge.macro Sum.inl run
  have hInit : valid h ⟨(registerControl source).val,(source.val.offset.toNat : ℤ)⟩ := by
    have hCast := Int.toNat_of_nonneg (register_nat source)
    change valid h ⟨source.val.mode,(source.val.offset.toNat : ℤ)⟩
    rw [hCast]
    exact source.property
  let r : Register h := ⟨⟨target.val,(height : ℤ)⟩,
    strip_macro_retains_valid h p need delta _ _ _ _ moves hRun hInit⟩
  have hr : registerControl r = target := by apply Subtype.ext; rfl
  have hH : r.val.offset.toNat = height := by simp [r]
  refine ⟨r,moves,hr.symm,hH.symm,hWord,?_⟩
  apply (strip_macro_exact h p need delta source r moves).mpr
  rwa [hr,hH]

theorem core_to_reg (h p : ℤ) (need delta : A → ℤ × ℤ)
    (start finish : Register h) (moves : List A)
    (run : GuardedPath.Run (compiledStep h p need delta) start moves finish) :
    MacroRun (coreMacros h p need delta) (registerControl start) start.val.offset.toNat
      (moves.map Sum.inl) (registerControl finish) finish.val.offset.toNat :=
  map_run_sound StripEdge.macro Sum.inl ((strip_macro_exact h p need delta start finish moves).mp run)

structure Parameters (A : Type) where
  H : ℕ
  p : ℤ
  need : A → ℤ × ℤ
  delta : A → ℤ × ℤ
  positive : 0 < H
  hp : 0 ≤ p
  hNeed : ∀ a, (need a).1 ≤ H ∧ (need a).2 ≤ H
  hDelta : ∀ a, |(delta a).1| ≤ p ∧ |(delta a).2| ≤ p
  hStock : ∀ a, 0 ≤ (need a).1+(delta a).1 ∧ 0 ≤ (need a).2+(delta a).2

def Parameters.cores (g : Parameters A) := coreMacros g.H g.p g.need g.delta

def lowNative (g : Parameters A) :=
  buildPhase (preload g.H (some (.inr .slack)))
    g.cores (fixedLinks g.H g.positive (.inr .slack)) (silentEnd g.H) (fun _ => none)

def entryNative (g : Parameters A) :=
  buildPhase (preload g.H (some (.inr .slack)))
    g.cores (fixedLinks g.H g.positive (.inr .slack))
    (exitLink g.H g.p g.need g.delta) (fun side => some (axisTag side))

def suffixNative (g : Parameters A) :=
  buildPhase (preload 0 none) g.cores (freeLinks g.H)
    (exitLink g.H g.p g.need g.delta) (fun side => some (axisTag side))

def Parameters.low (g : Parameters A) (s : ℕ) (moves : List A) (point : ℤ × ℤ) : Prop :=
  GuardedPath.Low (realStep g.need g.delta) (isHigh g.H) (0,(s : ℤ)) moves point

def Parameters.first (g : Parameters A) (start : ℤ × ℤ) (moves : List A) (point : ℤ × ℤ) : Prop :=
  GuardedPath.First (realStep g.need g.delta) (isHigh g.H) start moves point

private theorem Parameters.initial (g : Parameters A) (s : ℕ) :
    ∃ r : Register g.H, decode g.H r = (0,(s : ℤ)) := by
  apply exists_code
  · exact ⟨le_rfl,by positivity⟩
  · intro h
    have h0 := h.1
    have hp : (0:ℤ) < g.H := by exact_mod_cast g.positive
    omega

theorem low_native_exact (g : Parameters A) (word : List (A ⊕ Marker)) :
    MacroRun (lowNative g) initialPhase 0 word finalPhase 0 ↔
      ∃ s moves point, g.low s moves point ∧
        word = List.replicate s (.inr .slack) ++ moves.map Sum.inl := by
  unfold lowNative
  rw [composed_exact]
  constructor
  · rintro ⟨c,d,h,k,prep,inner,out,hWord,hLoad,hCore,hDrain⟩
    obtain ⟨s,start,hPoint,rfl,rfl,rfl⟩ := (fixed_loader_exact _ _ _ c h prep).mp hLoad
    obtain ⟨finish,moves,rfl,rfl,rfl,hPath⟩ := core_from_reg _ _ _ _ start d k inner hCore
    have hEnd := (silent_end_exact _ _ _ _).mp hDrain
    have hActual := (low_path_exact g.H g.p g.need g.delta g.hp g.hNeed g.hDelta g.hStock _ _ _).mp hPath
    rw [hPoint] at hActual
    exact ⟨s,moves,decode g.H finish,hActual,by simpa [hEnd] using hWord⟩
  · rintro ⟨s,moves,point,hActual,rfl⟩
    obtain ⟨start,hStart⟩ := g.initial s
    have hNonnegative : nonnegative (0,(s : ℤ)) := ⟨le_rfl,by positivity⟩
    have hGood := low_terminal g.hStock hActual hNonnegative
    obtain ⟨finish,hFinish⟩ := exists_code hGood.1 hGood.2
    have hPath := (low_path_exact g.H g.p g.need g.delta g.hp g.hNeed g.hDelta g.hStock start finish moves).mpr
      (by rwa [hStart,hFinish])
    exact ⟨registerControl start,registerControl finish,start.val.offset.toNat,finish.val.offset.toNat,
      List.replicate s (.inr .slack),moves.map Sum.inl,[],by simp,
      (fixed_loader_exact _ _ _ _ _ _).mpr ⟨s,start,hStart,rfl,rfl,rfl⟩,
      core_to_reg _ _ _ _ _ _ _ hPath,(silent_end_exact _ _ _ _).mpr rfl⟩

/-- An accepting strip suffix reaches the stated boundary point on its
first high visit and emits the two coordinates exactly. -/
theorem high_tail_sound (g : Parameters A) (start : Register g.H) (out : List (A ⊕ Marker))
    (accept : ∃ q height inner finish, out = inner ++ finish ∧
      MacroRun g.cores (registerControl start) start.val.offset.toNat inner q height ∧
      draining (exitLink g.H g.p g.need g.delta) (fun side => some (axisTag side)) q height finish) :
    ∃ moves point side, g.first (decode g.H start) moves point ∧
      out = moves.map Sum.inl ++ endpointWord side point := by
  have hPos : (0:ℤ) ≤ g.H := by positivity
  obtain ⟨q,height,inner,finish,rfl,hCore,hDrain⟩ := accept
  obtain ⟨before,moves,rfl,rfl,rfl,hBody⟩ := core_from_reg _ _ _ _ start q height inner hCore
  obtain ⟨label,point,side,hCross,rfl⟩ := outlet_drain_sound _ _ hPos _ _ before finish hDrain
  refine ⟨moves ++ [label],point,side,?_,by simp [List.map_append,List.append_assoc]⟩
  apply (entrance_iff_tables g.H g.p g.need g.delta g.hp g.hNeed g.hDelta g.hStock start point _).mpr
  exact ⟨before,moves,label,rfl,hBody,hCross⟩

theorem high_tail_complete (g : Parameters A) (start : Register g.H)
    (moves : List A) (point : ℤ × ℤ) (path : g.first (decode g.H start) moves point) :
    ∃ side, ∃ q height inner finish, moves.map Sum.inl ++ endpointWord side point = inner ++ finish ∧
      MacroRun g.cores (registerControl start) start.val.offset.toNat inner q height ∧
      draining (exitLink g.H g.p g.need g.delta) (fun s => some (axisTag s)) q height finish := by
  have hPos : (0:ℤ) ≤ g.H := by positivity
  obtain ⟨before,front,label,hTail,hBody,hCross⟩ :=
    (entrance_iff_tables g.H g.p g.need g.delta g.hp g.hNeed g.hDelta g.hStock start point moves).mp path
  obtain ⟨side,hDrain⟩ := outlet_drain_complete _ _ hPos _ _ before label point hCross
  have native := core_to_reg _ _ _ _ _ _ _ hBody
  refine ⟨side,registerControl before,before.val.offset.toNat,front.map Sum.inl,
    .inl label :: endpointWord side point,?_,native,hDrain⟩
  rw [hTail,List.map_append]
  simp [List.append_assoc]

theorem entry_native_sound (g : Parameters A) (word : List (A ⊕ Marker))
    (accept : MacroRun (entryNative g) initialPhase 0 word finalPhase 0) :
    ∃ (slack : ℕ) (moves : List A) (point : ℤ × ℤ) (side : Bool), g.first (0,(slack : ℤ)) moves point ∧
      word = List.replicate slack (.inr .slack) ++ (moves.map Sum.inl ++ endpointWord side point) := by
  obtain ⟨c,d,h,k,prep,inner,out,hWord,hLoad,hCore,hDrain⟩ :=
    (composed_exact _ g.cores _ _ _ word).mp accept
  obtain ⟨slack,start,hStart,rfl,rfl,rfl⟩ := (fixed_loader_exact _ _ _ c h prep).mp hLoad
  obtain ⟨moves,point,side,hPath,hOut⟩ :=
    high_tail_sound g start (inner ++ out) ⟨d,k,inner,out,rfl,hCore,hDrain⟩
  rw [hStart] at hPath
  exact ⟨slack,moves,point,side,hPath,by rwa [hOut] at hWord⟩

theorem entry_native_complete (g : Parameters A) (slack : ℕ) (moves : List A) (point : ℤ × ℤ)
    (path : g.first (0,(slack : ℤ)) moves point) :
    ∃ side, MacroRun (entryNative g) initialPhase 0
      (List.replicate slack (.inr .slack) ++ (moves.map Sum.inl ++ endpointWord side point)) finalPhase 0 := by
  obtain ⟨start,hStart⟩ := g.initial slack
  have hPath : g.first (decode g.H start) moves point := by rwa [hStart]
  obtain ⟨side,d,k,inner,out,hWord,hCore,hDrain⟩ := high_tail_complete g start moves point hPath
  refine ⟨side,(composed_exact _ g.cores _ _ _ _).mpr ?_⟩
  exact ⟨registerControl start,d,start.val.offset.toNat,k,List.replicate slack (.inr .slack),
    inner,out,by rw [hWord],(fixed_loader_exact _ _ _ _ _ _).mpr ⟨slack,start,hStart,rfl,rfl,rfl⟩,
    hCore,hDrain⟩

theorem suffix_native_sound (g : Parameters A) (word : List (A ⊕ Marker))
    (accept : MacroRun (suffixNative g) initialPhase 0 word finalPhase 0) :
    ∃ start : Register g.H, ∃ moves point side, g.first (decode g.H start) moves point ∧
      word = moves.map Sum.inl ++ endpointWord side point := by
  obtain ⟨c,d,h,k,prep,inner,out,hWord,hLoad,hCore,hDrain⟩ :=
    (composed_exact _ g.cores _ _ _ word).mp accept
  obtain ⟨start,rfl,rfl,rfl⟩ := (free_loader_exact _ c h prep).mp hLoad
  obtain ⟨moves,point,side,path,hOut⟩ :=
    high_tail_sound g start (inner ++ out) ⟨d,k,inner,out,rfl,hCore,hDrain⟩
  exact ⟨start,moves,point,side,path,by simpa [hOut] using hWord⟩

theorem suffix_native_complete (g : Parameters A) (start : Register g.H)
    (moves : List A) (point : ℤ × ℤ) (path : g.first (decode g.H start) moves point) :
    ∃ side, MacroRun (suffixNative g) initialPhase 0
      (moves.map Sum.inl ++ endpointWord side point) finalPhase 0 := by
  obtain ⟨side,d,k,inner,out,hWord,hCore,hDrain⟩ := high_tail_complete g start moves point path
  refine ⟨side,(composed_exact _ g.cores _ _ _ _).mpr ?_⟩
  exact ⟨registerControl start,d,start.val.offset.toNat,k,[],inner,out,by simpa using hWord,
    (free_loader_exact _ _ _ _).mpr ⟨start,rfl,rfl,rfl⟩,hCore,hDrain⟩

end FlowStripCompiler
/-! Reversing a schedule suffix transposes its guards exactly. -/

namespace FlowStripCompiler

open GuardedPath

variable {A : Type}

def reverseNeed (g : Parameters A) (a : A) : ℤ × ℤ :=
  ((g.need a).1+(g.delta a).1,(g.need a).2+(g.delta a).2)

def reverseDelta (g : Parameters A) (a : A) : ℤ × ℤ :=
  (-(g.delta a).1,-(g.delta a).2)

def Parameters.reverse (g : Parameters A)
    (hNeed : ∀ a, 0 ≤ (g.need a).1 ∧ 0 ≤ (g.need a).2)
    (hRev : ∀ a, (reverseNeed g a).1 ≤ g.H ∧ (reverseNeed g a).2 ≤ g.H) : Parameters A :=
  ⟨g.H,g.p,reverseNeed g,reverseDelta g,g.positive,g.hp,hRev,
    by intro a; simpa [reverseDelta,abs_neg] using g.hDelta a,
    by
      intro a
      have h0 := hNeed a
      constructor <;> simp [reverseNeed,reverseDelta,h0]⟩

theorem reverse_step (g : Parameters A) :
    realStep (reverseNeed g) (reverseDelta g) = reverseStep (realStep g.need g.delta) := by
  funext s a t
  apply propext
  unfold realStep reverseStep reverseNeed reverseDelta permitted
  simp only [Prod.fst,Prod.snd]
  omega

theorem reverse_first_iff (g : Parameters A)
    (hNeed : ∀ a, 0 ≤ (g.need a).1 ∧ 0 ≤ (g.need a).2)
    (hRev : ∀ a, (reverseNeed g a).1 ≤ g.H ∧ (reverseNeed g a).2 ≤ g.H)
    (s t : ℤ × ℤ) (moves : List A) :
    (g.reverse hNeed hRev).first t moves.reverse s ↔
      Last (realStep g.need g.delta) (isHigh g.H) s moves t := by
  unfold Parameters.first
  change First (realStep (reverseNeed g) (reverseDelta g)) (isHigh g.H) t moves.reverse s ↔ _
  rw [reverse_step]
  exact last_iff_reverse_first.symm

theorem high_to_last_nonnegative (g : Parameters A)
    {s t : ℤ × ℤ} {w : List A} (run : Last (realStep g.need g.delta) (isHigh g.H) s w t) :
    nonnegative t := by
  have stock {x y : ℤ × ℤ} {a : A} (edge : realStep g.need g.delta x a y) : nonnegative y := by
    change permitted (g.need a) (g.delta a) x y at edge
    obtain ⟨ha,hb,hu,hv⟩ := edge
    have hPos := g.hStock a
    exact ⟨by omega,by omega⟩
  cases run with
  | nil hh =>
    exact ⟨by have h := hh.1; omega,by have h := hh.2; omega⟩
  | cons _ step rest =>
    exact (low_terminal g.hStock rest (stock step)).1

end FlowStripCompiler

/-! Parent-pointer swaps used to join the components of a production matching. -/

namespace ParentSwap

open Function

variable {V : Type} [DecidableEq V]

def moved (f : V → V) (u v : V) (x : V) : V :=
  if x = u then f v else if x = v then f u else f x

def Rooted (f : V → V) (root x : V) : Prop := ∃ n : ℕ, (f^[n]) x = root

def Cyclic (f : V → V) (x : V) : Prop := ∃ n : ℕ, 0 < n ∧ (f^[n]) x = x

omit [DecidableEq V] in
theorem iterates_of_unchanged {f g : V → V} {u v x : V}
    (hPointwise : ∀ y, y ≠ u → y ≠ v → g y = f y)
    (n : ℕ) (avoid : ∀ i < n, (f^[i]) x ≠ u ∧ (f^[i]) x ≠ v) :
    (g^[n]) x = (f^[n]) x := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply',
      ih (fun j hj => avoid j (by omega))]
    exact hPointwise _ (avoid i (by omega)).1 (avoid i (by omega)).2

omit [DecidableEq V] in
theorem rooted_of_iterate {f : V → V} {root x : V}
    (fixed : f root = root) (h : Rooted f root x) (n : ℕ) :
    Rooted f root ((f^[n]) x) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, hm]
  exact iterate_fixed fixed n

omit [DecidableEq V] in
theorem rooted_of_suffix {f : V → V} {root x : V} (n : ℕ) :
    Rooted f root ((f^[n]) x) → Rooted f root x := by
  rintro ⟨m, hm⟩
  exact ⟨m+n, by simpa only [iterate_add_apply] using hm⟩

omit [DecidableEq V] in
theorem cyclic_of_iterate {f : V → V} {x : V} (h : Cyclic f x) (n : ℕ) :
    Cyclic f ((f^[n]) x) := by
  obtain ⟨m, hm, hReturn⟩ := h
  refine ⟨m, hm, ?_⟩
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, hReturn]

theorem not_cyclic_of_rooted_ne {f : V → V} {root x : V} (fixed : f root = root)
    (hne : x ≠ root) (hroot : Rooted f root x) : ¬Cyclic f x := by
  classical
  rintro ⟨i, hi, hperiod⟩
  let m := Nat.find hroot
  have hm : (f^[m]) x = root := Nat.find_spec hroot
  have hNotSmall : i ≤ m := by
    by_contra! hLarge
    have hf : (f^[i]) x = root := by
      rw [show i = (i-m)+m by omega, iterate_add_apply, hm]
      exact iterate_fixed fixed _
    exact hne (hperiod.symm.trans hf)
  have hf : (f^[m-i]) x = root := by
    conv at hm => lhs; rw [show m = (m-i)+i by omega, iterate_add_apply, hperiod]
    exact hm
  have hmin := Nat.find_min' hroot hf
  dsimp [m] at hNotSmall ⊢
  omega

theorem becomes_rooted {f : V → V} {root u v : V} (fixed : f root = root)
    (hu : Rooted f root u) (huRoot : u ≠ root) (hv : ¬ Rooted f root v) :
    Rooted (moved f u v) root v := by
  have hne : v ≠ u := by rintro rfl; exact hv hu
  have hvStep : moved f u v v = f u := by simp [moved, hne]
  obtain ⟨m, hm⟩ := hu
  cases m with
  | zero =>
    simp at hm
    exact (huRoot hm).elim
  | succ m =>
    refine ⟨m+1, ?_⟩
    rw [iterate_succ_apply, hvStep]
    calc
      ((moved f u v)^[m]) (f u) = (f^[m]) (f u) := by
        apply iterates_of_unchanged (u := u) (v := v) (fun y hy hz => by simp [moved, hy, hz])
        intro i hi
        rw [← iterate_succ_apply]
        constructor
        · intro hEq
          exact not_cyclic_of_rooted_ne fixed huRoot ⟨m+1, hm⟩ ⟨i+1, by omega, hEq⟩
        · intro hEq
          exact hv (hEq ▸ rooted_of_iterate fixed ⟨m+1, hm⟩ (i+1))
      _ = root := by simpa only [iterate_succ_apply] using hm

theorem swap_cyclic_subset {f : V → V} {root u v : V} (fixed : f root = root)
    (hu : Rooted f root u) (huRoot : u ≠ root) (hv : ¬ Rooted f root v) :
    ∀ w, Cyclic (moved f u v) w → Cyclic f w ∧ w ≠ v := by
  classical
  let g := moved f u v
  have hvRoot : v ≠ root := by
    intro h
    exact hv ⟨0, by simpa using h⟩
  have hgFixed : g root = root := by simp [g, moved, fixed, Ne.symm huRoot, Ne.symm hvRoot]
  have hvG : Rooted g root v := becomes_rooted fixed hu huRoot hv
  have hvNot : ¬ Cyclic g v := not_cyclic_of_rooted_ne hgFixed hvRoot hvG
  have hEq : ∀ x, x ≠ u → x ≠ v → g x = f x := fun x hx hy => by simp [g, moved, hx, hy]
  have hgU : g u = f v := by simp [g, moved]
  have noU (i : ℕ) : (f^[i]) v ≠ u := by
    intro h
    exact hv (rooted_of_suffix i (h ▸ hu))
  have huNot : ¬ Cyclic g u := by
    by_cases hC : Cyclic f v
    · let n := Nat.find hC
      have hn : 0 < n ∧ (f^[n]) v = v := Nat.find_spec hC
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hToV : (g^[m+1]) u = v := by
        rw [iterate_succ_apply, hgU]
        calc
          (g^[m]) (f v) = (f^[m]) (f v) := by
            apply iterates_of_unchanged hEq
            intro i hi
            rw [← iterate_succ_apply]
            refine ⟨noU _, ?_⟩
            intro hiV
            have hMin := Nat.find_min' hC ⟨by omega, hiV⟩
            change n ≤ i+1 at hMin
            omega
          _ = v := by simpa only [hm, iterate_succ_apply] using hn.2
      exact not_cyclic_of_rooted_ne hgFixed huRoot (rooted_of_suffix (m+1) (hToV ▸ hvG))
    · rintro ⟨n, hn, hReturn⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hm, iterate_succ_apply, hgU] at hReturn
      have hSame : (g^[m]) (f v) = (f^[m]) (f v) := by
        apply iterates_of_unchanged hEq
        intro i _
        rw [← iterate_succ_apply]
        exact ⟨noU _, fun h => hC ⟨i+1, by omega, h⟩⟩
      exact noU (m+1) (by simpa only [hSame, iterate_succ_apply] using hReturn)
  intro w hw
  obtain ⟨n, hn, hReturn⟩ := hw
  have avoid (i : ℕ) : (g^[i]) w ≠ u ∧ (g^[i]) w ≠ v := by
    have h := cyclic_of_iterate (f := g) ⟨n, hn, hReturn⟩ i
    exact ⟨fun huEq => huNot (huEq ▸ h), fun hvEq => hvNot (hvEq ▸ h)⟩
  have preserved : (f^[n]) w = (g^[n]) w := by
    apply iterates_of_unchanged (fun x hu hv => (hEq x hu hv).symm)
    exact fun i _ => avoid i
  exact ⟨⟨n, hn, preserved.trans hReturn⟩, by simpa using (avoid 0).2⟩

theorem attach_child {f : V → V} {root u v child : V} (fixed : f root = root)
    (hu : Rooted f root u) (huRoot : u ≠ root) (hv : ¬ Rooted f root v)
    (hvCyclic : ¬ Cyclic f v) (hParent : f child = v) :
    Rooted (moved f u v) root child := by
  have hneU : child ≠ u := by
    intro he
    subst child
    exact hv (hParent ▸ rooted_of_iterate fixed hu 1)
  have hneV : child ≠ v := by
    intro he
    subst child
    exact hvCyclic ⟨1, by decide, by simpa using hParent⟩
  have hNew : moved f u v child = v := by simpa [moved, hneU, hneV] using hParent
  exact rooted_of_suffix 1 (by simpa [hNew] using becomes_rooted fixed hu huRoot hv)

omit [DecidableEq V] in
theorem all_rooted_of_no_cycles [Fintype V] {f : V → V} {root : V}
    (hCycle : ∀ i, i ≠ root → ¬ Cyclic f i) : ∀ a, Rooted f root a := by
  intro a
  by_contra ha
  let seq (i : Fin (Fintype.card V + 1)) := (f^[i.val]) a
  have hInjective : Injective seq := by
    intro i j h
    by_contra hne
    wlog hOrder : i < j generalizing i j with hSwap
    · exact hSwap (i := j) (j := i) h.symm (Ne.symm hne) (by omega)
    have hPeriod : (f^[j.val-i.val]) ((f^[i.val]) a) = (f^[i.val]) a := by
      rw [← iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hOrder)]
      exact h.symm
    exact hCycle _ (fun hRoot => ha ⟨i.val, hRoot⟩) ⟨j.val-i.val, by omega, hPeriod⟩
  have hBad := Fintype.card_le_of_injective seq hInjective
  simp at hBad

inductive ReachType {I : Type} (link : I → I → Prop) (start : I) : I → Prop
  | source : ReachType link start start
  | extend {a b} : ReachType link start a → link a b → ReachType link start b

/-- Balanced slots already give an admissible matching. Connected type support
lets matching swaps eliminate every nonroot cycle while preserving admissibility. -/
theorem assemble_rooted [Fintype V] {I : Type} (root : V) (tag : V → I)
    (start : I) (link : I → I → Prop) (good : (V → V) → Prop)
    (hExists : ∃ f, good f)
    (hFixed : ∀ f, good f → f root = root)
    (hRootChild : ∀ f, good f → ∃ child, child ≠ root ∧ tag child = start ∧ f child = root)
    (hLink : ∀ f, good f → ∀ a b, link a b →
      ∃ node child, node ≠ root ∧ child ≠ root ∧ tag node = a ∧ tag child = b ∧ f child = node)
    (hReach : ∀ node, node ≠ root → ReachType link start (tag node))
    (hSwap : ∀ f, good f → ∀ u v, u ≠ root → v ≠ root → tag u = tag v → good (moved f u v)) :
    ∃ f, good f ∧ ∀ node, Rooted f root node := by
  classical
  let cycles (f : V → V) : Finset V :=
    Finset.univ.filter fun x => x ≠ root ∧ Cyclic f x
  have memCycles (f : V → V) (x : V) : x ∈ cycles f ↔ x ≠ root ∧ Cyclic f x := by
    simp [cycles]
  let feasible (n : ℕ) := ∃ f, good f ∧ (cycles f).card = n
  have hFeasible : ∃ n, feasible n := by
    obtain ⟨f, hf⟩ := hExists
    exact ⟨_, f, hf, rfl⟩
  let n := Nat.find hFeasible
  obtain ⟨f, hf, hCard⟩ : feasible n := Nat.find_spec hFeasible
  have minimum {g : V → V} (hg : good g) : n ≤ (cycles g).card :=
    Nat.find_min' hFeasible ⟨g, hg, rfl⟩
  have exchange {g : V → V} (hg : good g) (hcount : (cycles g).card = n) {u v : V}
      (hu : Rooted g root u) (huNe : u ≠ root) (hv : ¬ Rooted g root v) (same : tag u = tag v) :
      good (moved g u v) ∧ cycles (moved g u v) = cycles g ∧ ¬Cyclic g v := by
    have hvNe : v ≠ root := by
      intro h
      exact hv ⟨0, by simpa using h⟩
    have hGood := hSwap g hg u v huNe hvNe same
    have hSubset : cycles (moved g u v) ⊆ cycles g := by
      intro x hx
      rw [memCycles] at hx ⊢
      exact ⟨hx.1, (swap_cyclic_subset (hFixed g hg) hu huNe hv x hx.2).1⟩
    have hEq : cycles (moved g u v) = cycles g :=
      Finset.eq_of_subset_of_card_le hSubset (hcount ▸ minimum hGood)
    refine ⟨hGood, hEq, ?_⟩
    intro hV
    have hMember := (memCycles g v).mpr ⟨hvNe, hV⟩
    rw [← hEq, memCycles] at hMember
    exact (swap_cyclic_subset (hFixed g hg) hu huNe hv v hMember.2).2 rfl
  have acyclic : ∀ v, v ≠ root → ¬ Cyclic f v := by
    intro v hv hCycle
    have rootedType (a : I) (ha : ReachType link start a) :
        ∃ g, good g ∧ cycles g = cycles f ∧
          ∃ u, u ≠ root ∧ tag u = a ∧ Rooted g root u := by
      induction ha with
      | source =>
        obtain ⟨u, hu, hTag, hParent⟩ := hRootChild f hf
        exact ⟨f, hf, rfl, u, hu, hTag, ⟨1, by simpa using hParent⟩⟩
      | @extend a b reach hAb ih =>
        obtain ⟨g, hg, hSame, u, hu, hTag, hRooted⟩ := ih
        obtain ⟨node, child, hNode, hChild, hSource, hTarget, hParent⟩ :=
          hLink g hg a b hAb
        by_cases hRootNode : Rooted g root node
        · exact ⟨g, hg, hSame, child, hChild, hTarget,
            rooted_of_suffix 1 (by simpa [hParent] using hRootNode)⟩
        · have hCount : (cycles g).card = n := by simpa [hSame] using hCard
          obtain ⟨hGood, hEqual, hNodeCycle⟩ :=
            exchange hg hCount hRooted hu hRootNode (hTag.trans hSource.symm)
          exact ⟨moved g u node, hGood, hEqual.trans hSame, child, hChild, hTarget,
            attach_child (hFixed g hg) hRooted hu hRootNode hNodeCycle hParent⟩
    obtain ⟨g, hg, hSame, u, hu, hTag, huRooted⟩ := rootedType (tag v) (hReach v hv)
    have hCycleG : Cyclic g v := by
      apply ((memCycles g v).mp ?_).2
      rw [hSame, memCycles]
      exact ⟨hv, hCycle⟩
    have hNotRootedG : ¬ Rooted g root v := fun h =>
      not_cyclic_of_rooted_ne (hFixed g hg) hv h hCycleG
    have hCount : (cycles g).card = n := by simpa [hSame] using hCard
    exact (exchange hg hCount huRooted hu hNotRootedG hTag).2.2 hCycleG
  exact ⟨f, hf, all_rooted_of_no_cycles acyclic⟩

/-- Balanced typed slots with connected production support admit a rooted
matching. Slots are distinguishable, so the rule child orders are preserved. -/
theorem matching_of_balance [Fintype V] {I Slot : Type} [DecidableEq I] [Fintype Slot]
    (root : V) (tag : V → I) (owner : Slot → V) (kind : Slot → I) (startSlot : Slot)
    (hStart : owner startSlot = root)
    (hBalance : ∀ i,
      Fintype.card {slot : Slot // kind slot = i} =
        Fintype.card {v : {v : V // v ≠ root} // tag v = i})
    (hReach : ∀ v, v ≠ root →
      ReachType (fun a b => ∃ slot, owner slot ≠ root ∧ tag (owner slot) = a ∧ kind slot = b)
        (kind startSlot) (tag v)) :
    ∃ (e : Slot ≃ {v : V // v ≠ root}) (f : V → V),
      (∀ slot, tag (e slot) = kind slot) ∧ f root = root ∧
      (∀ slot, f (e slot) = owner slot) ∧ ∀ v, Rooted f root v := by
  classical
  let good (f : V → V) : Prop := ∃ e : Slot ≃ {v : V // v ≠ root},
    (∀ slot, tag (e slot) = kind slot) ∧ f root = root ∧
      ∀ slot, f (e slot) = owner slot
  let matching : Slot ≃ {v : V // v ≠ root} :=
    Equiv.ofFiberEquiv (fun i => Fintype.equivOfCardEq (hBalance i))
  have hGood : ∃ f, good f := by
    let f (v : V) := if h : v ≠ root then owner (matching.symm ⟨v, h⟩) else root
    refine ⟨f, matching, ?_, ?_, ?_⟩
    · intro slot
      exact Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hBalance i)) slot
    · simp [f]
    · intro slot
      simp only [f, dite_eq_left (matching slot).property, Subtype.coe_eta, Equiv.symm_apply_apply]
  suffices h : ∃ f, good f ∧ ∀ v, Rooted f root v by
    obtain ⟨f, ⟨e, hTag, hRoot, hParent⟩, hRooted⟩ := h
    exact ⟨e, f, hTag, hRoot, hParent, hRooted⟩
  refine assemble_rooted root tag (kind startSlot)
    (fun a b => ∃ slot, owner slot ≠ root ∧ tag (owner slot) = a ∧ kind slot = b)
    good hGood (fun _ h => h.choose_spec.2.1) ?_ ?_ hReach ?_
  · intro f hf
    obtain ⟨e, hTag, _, hParent⟩ := hf
    exact ⟨e startSlot, (e startSlot).property, hTag startSlot, (hParent startSlot).trans hStart⟩
  · intro f hf a b hLink
    obtain ⟨slot, hOwner, hSource, hTarget⟩ := hLink
    obtain ⟨e, hTag, _, hParent⟩ := hf
    exact ⟨owner slot, e slot, hOwner, (e slot).property, hSource,
      (hTag slot).trans hTarget, hParent slot⟩
  · intro f hf u v hu hv same
    obtain ⟨e, hTag, hRoot, hParent⟩ := hf
    let u' : {v : V // v ≠ root} := ⟨u, hu⟩
    let v' : {v : V // v ≠ root} := ⟨v, hv⟩
    refine ⟨e.trans (Equiv.swap u' v'), ?_, by simp [moved, hRoot, Ne.symm hu, Ne.symm hv], ?_⟩
    · intro slot
      change tag ((Equiv.swap u' v' (e slot) : {v : V // v ≠ root}) : V) = kind slot
      by_cases hU : e slot = u'
      · rw [hU, Equiv.swap_apply_left]
        have hOrigin := hTag slot
        rw [hU] at hOrigin
        exact same.symm.trans hOrigin
      · by_cases hV : e slot = v'
        · rw [hV, Equiv.swap_apply_right]
          have hOrigin := hTag slot
          rw [hV] at hOrigin
          exact same.trans hOrigin
        · rw [Equiv.swap_apply_of_ne_of_ne hU hV]
          exact hTag slot
    · intro slot
      change moved f u v (((Equiv.swap u' v' (e slot) : {v : V // v ≠ root}) : V)) = owner slot
      by_cases hUV : u = v
      · subst v
        have hSwapId : u' = v' := Subtype.ext rfl
        rw [hSwapId, Equiv.swap_self, Equiv.refl_apply]
        by_cases he : (e slot : V) = u <;> simpa [moved, he] using hParent slot
      · by_cases hU : e slot = u'
        · rw [hU, Equiv.swap_apply_left]
          have hOld := hParent slot
          rw [hU] at hOld
          simpa [moved, v', Ne.symm hUV] using hOld
        · by_cases hV : e slot = v'
          · rw [hV, Equiv.swap_apply_right]
            have hOld := hParent slot
            rw [hV] at hOld
            simpa [moved, u'] using hOld
          · rw [Equiv.swap_apply_of_ne_of_ne hU hV]
            have hNu : (e slot : V) ≠ u := fun h => hU (Subtype.ext h)
            have hNv : (e slot : V) ≠ v := fun h => hV (Subtype.ext h)
            simpa [moved, hNu, hNv] using hParent slot

theorem balance_and_reach_of_matching [Fintype V] {I Slot : Type} [DecidableEq I] [Fintype Slot]
    (root : V) (tag : V → I) (owner : Slot → V) (kind : Slot → I) (start : I)
    (rootKinds : ∀ slot, owner slot = root → kind slot = start)
    (e : Slot ≃ {v : V // v ≠ root}) (f : V → V)
    (hTag : ∀ slot, tag (e slot) = kind slot)
    (hOwner : ∀ slot, f (e slot) = owner slot)
    (hTree : ∀ v, Rooted f root v) :
    (∀ i, Fintype.card {slot : Slot // kind slot = i} =
      Fintype.card {v : {v : V // v ≠ root} // tag v = i}) ∧
    (∀ v, v ≠ root →
      ReachType (fun a b => ∃ slot, owner slot ≠ root ∧ tag (owner slot) = a ∧ kind slot = b)
        start (tag v)) := by
  constructor
  · intro i
    exact Fintype.card_congr (Equiv.subtypeEquiv e (fun slot => by rw [hTag slot]))
  · let link (a b : I) := ∃ slot, owner slot ≠ root ∧ tag (owner slot) = a ∧ kind slot = b
    have hPath : ∀ n v, (f^[n]) v = root → v ≠ root → ReachType link start (tag v) := by
      intro n
      induction n with
      | zero =>
        intro v h hne
        exact (hne (by simpa using h)).elim
      | succ n ih =>
        intro v he hne
        let access := e.symm ⟨v, hne⟩
        have hereTag : tag v = kind access := by simpa [access] using hTag access
        have hereParent : f v = owner access := by simpa [access] using hOwner access
        by_cases hRoot : f v = root
        · rw [hereTag, rootKinds access (hereParent.symm.trans hRoot)]
          exact .source
        · have hPred := ih (f v) (by simpa only [iterate_succ_apply] using he) hRoot
          apply hPred.extend
          exact ⟨access, by simpa [← hereParent] using hRoot, by rw [← hereParent], hereTag.symm⟩
    intro v hne
    obtain ⟨n, hn⟩ := hTree v
    exact hPath n v hn hne

end ParentSwap
/-! Every rooted parent assignment supports bottom-up evaluation. -/

namespace ParentSwap

open Function
open scoped BigOperators

variable {V : Type} [Fintype V]

/-- Distance from a vertex to the root, measured by its first parent walk. -/
noncomputable def depth (f : V → V) (root : V) (reaches : ∀ v, Rooted f root v) (v : V) := by
  classical
  exact Nat.find (reaches v)

omit [Fintype V] in
theorem depth_root (f : V → V) (root : V) (reaches : ∀ v, Rooted f root v) :
    depth f root reaches root = 0 := by
  classical
  unfold depth
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (reaches root) (m := 0) (by simp))

omit [Fintype V] in
theorem depth_parent (f : V → V) (root : V) (reaches : ∀ v, Rooted f root v)
    (v : V) (different : v ≠ root) :
    depth f root reaches v = depth f root reaches (f v)+1 := by
  classical
  unfold depth
  apply Nat.le_antisymm
  · apply Nat.find_min'
    rw [Function.iterate_succ_apply]
    exact Nat.find_spec (reaches (f v))
  · have hwalk := Nat.find_spec (reaches v)
    cases hStep : Nat.find (reaches v) with
    | zero => exact (different (by simpa [hStep] using hwalk)).elim
    | succ steps =>
      rw [hStep,Function.iterate_succ_apply] at hwalk
      exact Nat.succ_le_succ (Nat.find_min' (reaches (f v)) hwalk)

theorem child_before_parent (f : V → V) (root : V) (reaches : ∀ v, Rooted f root v) :
    WellFounded (fun child parent => child ≠ root ∧ f child = parent) := by
  classical
  let bound := Finset.univ.sup (depth f root reaches)
  let rem (v : V) := bound-depth f root reaches v
  apply (measure rem).wf.mono
  intro child parent h
  obtain ⟨hNe,hParent⟩ := h
  have hc : depth f root reaches child ≤ bound :=
    Finset.le_sup (Finset.mem_univ child)
  have ht := depth_parent f root reaches child hNe
  rw [hParent] at ht
  change rem child < rem parent
  unfold rem
  omega

/-- Local recurrences count the terminal contributions of every occurrence
once, via the bijection between child slots and nonroot vertices. -/
theorem telescoping_count [DecidableEq V] {S : Type} [Fintype S] (root : V)
    (childOf : S ≃ {v : V // v ≠ root}) (owner : S → V) (amount immediate : V → ℕ)
    (localCount : ∀ v, amount v = immediate v +
      ∑ s ∈ Finset.univ.filter (fun s => owner s = v), amount (childOf s).val) :
    amount root = ∑ v, immediate v := by
  classical
  let subtotal := ∑ s : S, amount (childOf s).val
  have hSum : (∑ v, amount v) = (∑ v, immediate v) + subtotal := by
    have hCon := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => localCount v)
    rw [Finset.sum_add_distrib] at hCon
    rw [hCon]
    congr 1
    exact Finset.sum_fiberwise Finset.univ owner _
  have hDecomp : (∑ v, amount v) = subtotal + amount root := by
    let rest := (Finset.univ : Finset V).erase root
    have hRest : rest = Finset.univ.filter (fun v => v ≠ root) := by
      ext v
      simp [rest]
    have hSubtotal : subtotal = ∑ v ∈ rest, amount v := by
      unfold subtotal
      rw [hRest, ← Finset.sum_subtype_eq_sum_filter]
      have hUniv : (Finset.univ : Finset {v : V // v ≠ root}) =
          Finset.univ.subtype (fun v : V => v ≠ root) := by ext v; simp
      rw [← hUniv]
      exact Equiv.sum_comp childOf (fun v => amount v.val)
    rw [hSubtotal]
    exact (Finset.sum_erase_add (Finset.univ : Finset V) amount (Finset.mem_univ root)).symm
  omega

end ParentSwap

/-! Exact rank certificates for the support-reachability condition in grammar counts. -/

namespace ProductionRanks

variable {V : Type}
variable (root : V) (edge : V → V → Prop)

inductive PathLength : Nat → V → Prop
  | origin : PathLength 0 root
  | next {n a b} : PathLength n a → edge a b → PathLength (n+1) b

def Reached (v : V) : Prop := ∃ n, PathLength root edge n v

theorem ranked_iff (used : V → Prop)
    (hSource : ∀ a b, edge a b → used a) :
    (∀ b, used b → Reached root edge b) ↔
      (∃ rank : V → Nat,
        ∀ b, used b → b ≠ root → ∃ a, edge a b ∧ rank a < rank b) := by
  classical
  constructor
  · intro h
    let dist (b : V) := if hd : Reached root edge b then Nat.find hd else 0
    refine ⟨dist, ?_⟩
    intro b hb hr
    have hd := h b hb
    have shortest : PathLength root edge (Nat.find hd) b := Nat.find_spec hd
    cases hPath : Nat.find hd with
    | zero =>
      rw [hPath] at shortest
      cases shortest
      exact (hr rfl).elim
    | succ distance =>
      rw [hPath] at shortest
      cases shortest with
      | next hp he =>
        rename_i a
        have ha : Reached root edge a := ⟨distance, hp⟩
        refine ⟨a, he, ?_⟩
        simp only [dist, dite_eq_left hd, dite_eq_left ha, hPath]
        exact Nat.lt_succ_of_le (Nat.find_min' ha hp)
  · rintro ⟨rank, hr⟩
    have h : ∀ n b, rank b = n → used b → Reached root edge b := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro b hEq hb
        by_cases hRoot : b = root
        · subst b
          exact ⟨0, .origin⟩
        · obtain ⟨a, hEdge, hLesser⟩ := hr b hb hRoot
          obtain ⟨j, hPath⟩ := ih (rank a) (by omega) a rfl (hSource a b hEdge)
          exact ⟨j+1, .next hPath hEdge⟩
    exact fun b hb => h (rank b) b rfl hb

end ProductionRanks
/-! Compile connected production-count constraints to the finite list of
affine systems. Each support gives parameter-only coefficient rows. -/

namespace FlowRuleCountsAffine

open scoped BigOperators

variable {Rule NT Term : Type} [Fintype Rule] [DecidableEq Rule]
  [Fintype NT] [DecidableEq NT] [Fintype Term] [DecidableEq Term]

structure GrammarShape (Rule NT Term : Type) where
  lhs : Rule → NT
  child : Rule → List NT
  terminal : Rule → List Term
  start : NT

def link (grammar : GrammarShape Rule NT Term) (support : Finset Rule) (a b : NT) : Prop :=
  ∃ r ∈ support, grammar.lhs r = a ∧ b ∈ grammar.child r

def connected (grammar : GrammarShape Rule NT Term) (support : Finset Rule) : Prop :=
  ∀ r ∈ support, ParentSwap.ReachType (link grammar support) grammar.start (grammar.lhs r)

/-- One row per nonterminal balance and per observed terminal count. -/
def coefficients (grammar : GrammarShape Rule NT Term) (row : Sum NT Term) (r : Rule) : ℤ :=
  match row with
  | .inl n => (if grammar.lhs r = n then 1 else 0) - ((grammar.child r).count n : ℤ)
  | .inr a => (grammar.terminal r).count a

def expected (grammar : GrammarShape Rule NT Term) (row : Sum NT Term) (observed : Term → ℕ) : ℤ :=
  match row with
  | .inl n => if n = grammar.start then 1 else 0
  | .inr a => observed a

def productionFeasible (grammar : GrammarShape Rule NT Term) (observed : Term → ℕ) : Prop :=
  ∃ m : Rule → ℕ, connected grammar (Finset.univ.filter (fun r => 0 < m r)) ∧
    ∀ row, (∑ r, coefficients grammar row r * m r) = expected grammar row observed

def supportedMatrix (grammar : GrammarShape Rule NT Term) (support : Finset Rule)
    (row : Sum NT Term) (r : Rule) : ℤ :=
  if r ∈ support then coefficients grammar row r else 0

def constantRow (grammar : GrammarShape Rule NT Term) (support : Finset Rule)
    (row : Sum NT Term) : ℤ :=
  (∑ r, supportedMatrix grammar support row r) - expected grammar row 0

def observedMatrix (row : Sum NT Term) (terminal : Term) : ℤ :=
  match row with
  | .inl _ => 0
  | .inr a => if a = terminal then -1 else 0

omit [Fintype Rule] [DecidableEq Rule] [Fintype NT] in
theorem expected_affine (grammar : GrammarShape Rule NT Term) (row : Sum NT Term)
    (observed : Term → ℕ) :
    expected grammar row observed = expected grammar row 0 -
      ∑ a, observedMatrix row a * observed a := by
  cases row with
  | inl n => simp [expected,observedMatrix]
  | inr a =>
    simp [expected,observedMatrix]

omit [Fintype NT] in
theorem systems_exact (grammar : GrammarShape Rule NT Term) (observed : Term → ℕ) :
    productionFeasible grammar observed ↔
    ∃ support : Finset Rule, connected grammar support ∧ ∃ x : Rule → ℕ,
      ∀ row, constantRow grammar support row +
        (∑ a, observedMatrix row a * observed a) +
        (∑ r, supportedMatrix grammar support row r * x r) = 0 := by
  have expanded (support : Finset Rule) (x : Rule → ℕ) (row : Sum NT Term) :
      (∑ r, coefficients grammar row r * ((if r ∈ support then x r + 1 else 0) : ℕ)) =
        (∑ r, supportedMatrix grammar support row r * x r) +
        (∑ r, supportedMatrix grammar support row r) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r ∈ support <;> simp [supportedMatrix,hr,mul_add]
  constructor
  · rintro ⟨m,hCon,hRow⟩
    let support := Finset.univ.filter (fun r => 0 < m r)
    let x (r : Rule) := m r - 1
    have hComp (r : Rule) : (if r ∈ support then x r + 1 else 0) = m r := by
      have hm : r ∈ support ↔ 0 < m r := by simp [support]
      by_cases hr : r ∈ support
      · have hp := hm.mp hr
        simp [x,hr]
        omega
      · have hz : m r = 0 := by
          have hh : ¬ 0 < m r := fun h => hr (hm.mpr h)
          omega
        simp [hr,hz]
    refine ⟨support,hCon,x,?_⟩
    intro row
    have hsum := expanded support x row
    simp_rw [hComp] at hsum
    have hExp := expected_affine grammar row observed
    have hBalanced := hRow row
    unfold constantRow
    omega
  · rintro ⟨support,hCon,x,hRows⟩
    let m (r : Rule) : ℕ := if r ∈ support then x r + 1 else 0
    have hSupp : Finset.univ.filter (fun r => 0 < m r) = support := by
      ext r
      by_cases hr : r ∈ support <;> simp [m,hr]
    refine ⟨m,by simpa only [hSupp] using hCon,?_⟩
    intro row
    have hsum := expanded support x row
    have hExp := expected_affine grammar row observed
    have hBalanced := hRows row
    unfold constantRow at hBalanced
    change (∑ r, coefficients grammar row r * (m r : ℤ)) = _
    change (∑ r, coefficients grammar row r * (m r : ℤ)) = _ at hsum
    omega

end FlowRuleCountsAffine

/-! The linear grammar balances are exactly the site-by-site cardinality
requirements of the verified rooted ordered tree construction. -/

namespace FlowGrammarMatchingBridge

open scoped BigOperators
open FlowRuleCountsAffine ParentSwap

set_option linter.unusedSectionVars false

variable {R N T : Type} [Fintype R] [DecidableEq R] [Fintype N] [DecidableEq N]

abbrev Copy (m : R → ℕ) := (r : R) × Fin (m r)
abbrev Node (m : R → ℕ) := Option (Copy m)
abbrev ChildIndex (g : GrammarShape R N T) (m : R → ℕ) :=
  (c : Copy m) × Fin (g.child c.1).length
abbrev Slot (g : GrammarShape R N T) (m : R → ℕ) := Unit ⊕ ChildIndex g m

def nodeTag (g : GrammarShape R N T) {m : R → ℕ} (x : Node m) : N :=
  match x with
  | none => g.start
  | some c => g.lhs c.1

abbrev owner (g : GrammarShape R N T) {m : R → ℕ} (s : Slot g m) : Node m :=
  match s with
  | .inl _ => none
  | .inr b => some b.1

def kind (g : GrammarShape R N T) {m : R → ℕ} (s : Slot g m) : N :=
  match s with
  | .inl _ => g.start
  | .inr b => (g.child b.1.1).get b.2

theorem card_fiber_sigma {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (f : ∀ i, J i → N) (t : N) :
    Fintype.card {i : Sigma J // f i.1 i.2 = t} =
      ∑ i : I, Fintype.card {j : J i // f i j = t} := by
  let e : {i : Sigma J // f i.1 i.2 = t} ≃ ((i : I) × {j : J i // f i j = t}) := {
    toFun x := ⟨x.1.1,⟨x.1.2,x.2⟩⟩
    invFun x := ⟨⟨x.1,x.2.1⟩,x.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Fintype.card_congr e).trans Fintype.card_sigma

theorem card_fiber_sum {I J : Type} [Fintype I] [Fintype J]
    (f : I → N) (g : J → N) (t : N) :
    Fintype.card {s : I ⊕ J // s.elim f g = t} =
      Fintype.card {i : I // f i = t} + Fintype.card {j : J // g j = t} := by
  let e : {s : I ⊕ J // s.elim f g = t} ≃
      ({i : I // f i = t} ⊕ {j : J // g j = t}) := {
    toFun x := match x with
      | ⟨.inl a,ha⟩ => .inl ⟨a,ha⟩
      | ⟨.inr b,hb⟩ => .inr ⟨b,hb⟩
    invFun x := match x with
      | .inl a => ⟨.inl a.1,a.2⟩
      | .inr b => ⟨.inr b.1,b.2⟩
    left_inv := by rintro ⟨x,_⟩; cases x <;> rfl
    right_inv := by intro x; cases x <;> rfl }
  exact (Fintype.card_congr e).trans Fintype.card_sum

theorem card_constant_fiber {I : Type} [Fintype I] (a t : N) :
    Fintype.card {_i : I // a = t} = if a=t then Fintype.card I else 0 := by
  by_cases ha : a=t
  · rw [ite_eq_left ha]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => ha))
  · rw [ite_eq_right ha]
    let : IsEmpty {_i : I // a = t} := ⟨fun i => ha i.property⟩
    exact Fintype.card_of_isEmpty

theorem card_child_indices (l : List N) (t : N) :
    Fintype.card {i : Fin l.length // l.get i = t} = l.count t := by
  rw [Fintype.card_subtype]
  let v : List.Vector N l.length := ⟨l,rfl⟩
  exact (List.Vector.count_toList t v).symm

theorem slots_card (g : GrammarShape R N T) (m : R → ℕ) (t : N) :
    Fintype.card {s : Slot g m // kind g s = t} =
      (if g.start=t then 1 else 0) + ∑ r, m r * (g.child r).count t := by
  have hKind : (kind g : Slot g m → N) = Sum.elim (fun _ => g.start)
      (fun b => (g.child b.1.1).get b.2) := by
    funext s
    cases s <;> rfl
  rw [hKind]
  change Fintype.card {s : Unit ⊕ ChildIndex g m //
    s.elim (fun _ => g.start) (fun b => (g.child b.1.1).get b.2) = t} = _
  rw [card_fiber_sum,card_constant_fiber,
    card_fiber_sigma (I := Copy m) (J := fun c => Fin (g.child c.1).length)
      (fun c k => (g.child c.1).get k) t]
  simp only [Fintype.card_unit]
  congr 1
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  change (∑ _j : Fin (m r), Fintype.card {k : Fin (g.child r).length //
    (g.child r).get k = t}) = _
  rw [card_child_indices]
  simp

theorem nodes_card (g : GrammarShape R N T) (m : R → ℕ) (t : N) :
    Fintype.card {v : {v : Node m // v ≠ none} // nodeTag g v.val = t} =
      ∑ r, if g.lhs r=t then m r else 0 := by
  let e : {v : {v : Node m // v ≠ none} // nodeTag g v.val = t} ≃
      {v : Copy m // g.lhs v.1 = t} := {
    toFun v := match v with
      | ⟨⟨some a,_⟩,ht⟩ => ⟨a,ht⟩
      | ⟨⟨none,h⟩,_⟩ => (h rfl).elim
    invFun v := ⟨⟨some v.1,by simp⟩,v.2⟩
    left_inv := by
      rintro ⟨⟨a,hn⟩,ht⟩
      cases a with
      | none => exact (hn rfl).elim
      | some c => rfl
    right_inv _ := rfl }
  rw [Fintype.card_congr e]
  exact (card_fiber_sigma (fun r _ => g.lhs r) t).trans (by simp [card_constant_fiber])

variable [Fintype T] [DecidableEq T]

theorem arithmetic_balance_iff (g : GrammarShape R N T) (m : R → ℕ) (t : N) :
    (∑ r, coefficients g (.inl t) r * m r) = expected g (.inl t) 0 ↔
    Fintype.card {s : Slot g m // kind g s = t} =
      Fintype.card {v : {v : Node m // v ≠ none} // nodeTag g v.val = t} := by
  rw [slots_card,nodes_card]
  simp only [coefficients,expected,sub_mul, Finset.sum_sub_distrib]
  have hNow : (∑ r, (if g.lhs r = t then (1:ℤ) else 0) * (m r : ℤ)) =
      ((∑ r, if g.lhs r = t then m r else 0 : ℕ) : ℤ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp
  rw [hNow]
  have hLater : (∑ r, ((g.child r).count t : ℤ) * (m r : ℤ)) =
      ((∑ r, m r * (g.child r).count t : ℕ) : ℤ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hLater]
  have hIndicator : (if t = g.start then (1 : ℤ) else 0) =
      ((if g.start = t then (1 : ℕ) else 0 : ℕ) : ℤ) := by
    by_cases hs : g.start = t
    · rw [ite_eq_left hs, ite_eq_left hs.symm]
      rfl
    · rw [ite_eq_right hs, ite_eq_right (Ne.symm hs)]
      rfl
  rw [hIndicator]
  generalize (∑ r, if g.lhs r = t then m r else 0 : ℕ) = parents
  generalize (∑ r, m r * (g.child r).count t : ℕ) = children
  generalize (if g.start = t then (1 : ℕ) else 0) = rootCount
  omega

def dependency (g : GrammarShape R N T) (m : R → ℕ) (a b : N) : Prop :=
  ∃ s : Slot g m, owner g s ≠ none ∧ nodeTag g (owner g s) = a ∧ kind g s = b

theorem dependency_exact (g : GrammarShape R N T) (m : R → ℕ) (a b : N) :
    dependency g m a b ↔ link g (Finset.univ.filter (fun r => 0 < m r)) a b := by
  constructor
  · rintro ⟨s,hs,hA,hB⟩
    cases s with
    | inl u => exact (hs rfl).elim
    | inr child =>
      obtain ⟨⟨r,j⟩,k⟩ := child
      refine ⟨r,by simpa using (Nat.zero_lt_of_lt j.isLt),hA,?_⟩
      have hm := List.get_mem (g.child r) k
      change (g.child r).get k = b at hB
      rwa [hB] at hm
  · rintro ⟨r,hr,hA,hB⟩
    have hp : 0 < m r := by simpa using hr
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hB
    exact ⟨.inr ⟨⟨r,⟨0,hp⟩⟩,k⟩,by simp [owner],hA,hk⟩

theorem reach_congr {f h : N → N → Prop} (equiv : ∀ a b, f a b ↔ h a b)
    {start a : N} : ReachType f start a ↔ ReachType h start a := by
  constructor
  · intro he
    induction he with
    | source => exact .source
    | @extend a b _ edge ih => exact .extend ih ((equiv a b).mp edge)
  · intro he
    induction he with
    | source => exact .source
    | @extend a b _ edge ih => exact .extend ih ((equiv a b).mpr edge)

theorem connected_exact (g : GrammarShape R N T) (m : R → ℕ) :
    connected g (Finset.univ.filter (fun r => 0 < m r)) ↔
      ∀ v : Node m, v ≠ none → ReachType (dependency g m) g.start (nodeTag g v) := by
  constructor
  · intro h v hn
    cases v with
    | none => exact (hn rfl).elim
    | some c =>
      apply (reach_congr (dependency_exact g m)).mpr
      exact h c.1 (by simpa using Nat.zero_lt_of_lt c.2.isLt)
  · intro h r hr
    have hpos : 0 < m r := by simpa using hr
    exact (reach_congr (dependency_exact g m)).mp (h (some ⟨r,⟨0,hpos⟩⟩) (by simp))

def rootedParse (g : GrammarShape R N T) (m : R → ℕ) : Prop :=
  ∃ (e : Slot g m ≃ {v : Node m // v ≠ none}) (f : Node m → Node m),
    (∀ s, nodeTag g (e s).val = kind g s) ∧ f none = none ∧
    (∀ s, f (e s).val = owner g s) ∧ ∀ v, Rooted f none v

/-- The production counts have an ordered rooted tree realization exactly
when their nonterminal balances and support constraints hold. -/
theorem rooted_parse_iff (g : GrammarShape R N T) (m : R → ℕ) :
    rootedParse g m ↔
      connected g (Finset.univ.filter (fun r => 0 < m r)) ∧
      ∀ t : N, (∑ r, coefficients g (.inl t) r * m r) = expected g (.inl t) 0 := by
  constructor
  · rintro ⟨e,f,hTags,_,hParents,hRooted⟩
    have h := balance_and_reach_of_matching none (nodeTag g) (owner g) (kind g) g.start
      (by intro s hs; cases s <;> simp [owner,kind] at hs ⊢)
      e f hTags hParents hRooted
    exact ⟨(connected_exact g m).mpr h.2,
      fun t => (arithmetic_balance_iff g m t).mpr (h.1 t)⟩
  · rintro ⟨hCon,hBal⟩
    exact matching_of_balance none (nodeTag g) (owner g) (kind g) (.inl ()) rfl
      (fun t => (arithmetic_balance_iff g m t).mp (hBal t)) ((connected_exact g m).mp hCon)

/-- For every terminal count vector, the fixed finite family of affine
systems has a solution exactly when an ordered rooted parse realizes the vector. -/
theorem rooted_observed_iff_systems (g : GrammarShape R N T) (observed : T → ℕ) :
    (∃ m : R → ℕ, rootedParse g m ∧
      ∀ a : T, (∑ r, (g.terminal r).count a * m r) = observed a) ↔
    ∃ support : Finset R, connected g support ∧ ∃ x : R → ℕ,
      ∀ row, constantRow g support row +
        (∑ a, observedMatrix row a * observed a) +
        (∑ r, supportedMatrix g support row r * x r) = 0 := by
  rw [← systems_exact]
  constructor
  · rintro ⟨m,hm,hObserve⟩
    obtain ⟨hCon,hBalance⟩ := (rooted_parse_iff g m).mp hm
    refine ⟨m,hCon,?_⟩
    intro row
    cases row with
    | inl t => exact hBalance t
    | inr a =>
      simp only [coefficients,expected]
      exact_mod_cast hObserve a
  · rintro ⟨m,hCon,hRows⟩
    refine ⟨m,(rooted_parse_iff g m).mpr ⟨hCon,fun t => hRows (.inl t)⟩,?_⟩
    intro a
    have h := hRows (.inr a)
    simp only [coefficients,expected] at h
    exact_mod_cast h

end FlowGrammarMatchingBridge
/-! The finite production alphabet for the balanced one-counter grammar. -/

namespace FlowCounterProduction

open CounterGrammar FlowRuleCountsAffine

variable {Q A : Type}

/-- The first component records whether the base is positive. -/
abbrev Nonterminal (Q : Type) := Bool × Q × Q

inductive Production (Q A : Type)
  | empty (positive : Bool) (q : Q)
  | flat (positive : Bool) (arc : Edge Q A) (target : Q)
  | wrap (positive : Bool) (push pop : Edge Q A) (target : Q)

def Production.enabled (allowed : Edge Q A → Prop) : Production Q A → Prop
  | .empty _ _ => True
  | .flat positive arc _ => allowed arc ∧
      (arc.action = .stay ∨ (arc.action = .zero ∧ positive = false))
  | .wrap _ push pop _ => allowed push ∧ allowed pop ∧
      push.action = .push ∧ pop.action = .pop

def Production.lhs : Production Q A → Nonterminal Q
  | .empty positive q => (positive,q,q)
  | .flat positive arc target => (positive,arc.source,target)
  | .wrap positive push _ target => (positive,push.source,target)

abbrev Production.children : Production Q A → List (Nonterminal Q)
  | .empty _ _ => []
  | .flat positive arc target => [(positive,arc.target,target)]
  | .wrap positive push pop target =>
      [(true,push.target,pop.source),(positive,pop.target,target)]

def Production.terminals : Production Q A → List (Edge Q A)
  | .empty _ _ => []
  | .flat _ arc _ => [arc]
  | .wrap _ push pop _ => [push,pop]

/-- The summaries preserve the ordered child slots. The action labels of a
wrap occur before the first child and between its two children. -/
def shape (allowed : Edge Q A → Prop) (start final : Q) :
    GrammarShape {r : Production Q A // r.enabled allowed} (Nonterminal Q) (Edge Q A) :=
  ⟨fun r => r.val.lhs, fun r => r.val.children, fun r => r.val.terminals,(false,start,final)⟩

def actionID : Action → Fin 4
  | .stay => 0
  | .zero => 1
  | .push => 2
  | .pop => 3

theorem actionID_injective : Function.Injective actionID := by
  intro x y h
  cases x <;> cases y <;> (try decide) <;> contradiction

instance [Finite Q] [Finite A] : Finite (Edge Q A) :=
  Finite.of_injective (fun e : Edge Q A => (e.source,e.target,actionID e.action,e.label))
    (by
      rintro ⟨s,t,m,a⟩ ⟨s',t',m',a'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,hm,rfl⟩ := he
      exact congrArg (fun act => Edge.mk s t act a) (actionID_injective hm))

instance [Finite Q] [Finite A] : Finite (Production Q A) :=
  Finite.of_injective (fun r : Production Q A =>
    (match r with
    | .empty b q => .inl (b,q)
    | .flat b arc q => .inr (.inl (b,arc,q))
    | .wrap b push pop q => .inr (.inr (b,push,pop,q)) :
      (Bool × Q) ⊕ ((Bool × Edge Q A × Q) ⊕ (Bool × Edge Q A × Edge Q A × Q))))
    (by
      intro x y h
      cases x <;> cases y <;> simp_all)

end FlowCounterProduction
/-! Production inventory accounting for genuine balanced one-counter runs. -/

namespace FlowCounterProduction

open scoped BigOperators
open CounterGrammar FlowRuleCountsAffine ParentSwap

set_option linter.unusedSectionVars false

variable {R N T : Type} [Fintype R] [DecidableEq R] [DecidableEq N] [DecidableEq T]

def support (m : R → ℕ) : Finset R := Finset.univ.filter (fun r => 0 < m r)

def indicator (a n : N) : ℤ := if n = a then 1 else 0

def consumes (g : GrammarShape R N T) (m : R → ℕ) (n : N) : ℤ :=
  ∑ r, coefficients g (.inl n) r * m r

def emits (g : GrammarShape R N T) (m : R → ℕ) (t : T) : ℕ :=
  ∑ r, (g.terminal r).count t * m r

def single (r : R) (q : R) : ℕ := if q=r then 1 else 0
def combine (m n : R → ℕ) (r : R) : ℕ := m r+n r

theorem consumes_single (g : GrammarShape R N T) (r : R) (n : N) :
    consumes g (single r) n = coefficients g (.inl n) r := by
  classical
  unfold consumes single
  simp [mul_ite]

theorem emits_single (g : GrammarShape R N T) (r : R) (t : T) :
    emits g (single r) t = (g.terminal r).count t := by
  classical
  unfold emits single
  simp [mul_ite]

theorem consumes_combine (g : GrammarShape R N T) (x y : R → ℕ) (n : N) :
    consumes g (combine x y) n = consumes g x n + consumes g y n := by
  simp [consumes,combine,mul_add,Finset.sum_add_distrib]

theorem emits_combine (g : GrammarShape R N T) (x y : R → ℕ) (t : T) :
    emits g (combine x y) t = emits g x t + emits g y t := by
  simp [emits,combine,mul_add,Finset.sum_add_distrib]

@[simp] theorem mem_support (m : R → ℕ) (q : R) : q ∈ support m ↔ 0 < m q := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

theorem support_single (r : R) : support (single r) = {r} := by
  ext q
  simp only [mem_support,Finset.mem_singleton,single]
  by_cases h : q=r <;> simp [h]

theorem support_combine (x y : R → ℕ) : support (combine x y) = support x ∪ support y := by
  ext r
  rw [Finset.mem_union]
  simp only [mem_support,combine]
  exact Nat.add_pos_iff_pos_or_pos

def reached (g : GrammarShape R N T) (start : N) (inventory : R → ℕ) : Prop :=
  ∀ r ∈ support inventory, ReachType (link g (support inventory)) start (g.lhs r)

theorem reachable_mono {g : GrammarShape R N T} {small big : Finset R}
    (hSubset : small ⊆ big) {start target : N} :
    ReachType (link g small) start target → ReachType (link g big) start target := by
  intro h
  induction h with
  | source => exact .source
  | extend _ step ih =>
    obtain ⟨rule,hn,hLeft,hRight⟩ := step
    exact .extend ih ⟨rule,hSubset hn,hLeft,hRight⟩

theorem reach_trans {step : N → N → Prop} {a b c : N}
    (first : ReachType step a b) (last : ReachType step b c) : ReachType step a c := by
  induction last with
  | source => exact first
  | extend _ e ih => exact .extend ih e

theorem combined_rooted (g : GrammarShape R N T) (r : R) (left right : R → ℕ)
    {lhs a b : N} (hLhs : g.lhs r = lhs)
    (hLeft : a ∈ g.child r) (hRight : b ∈ g.child r)
    (leftReached : reached g a left) (rightReached : reached g b right) :
    reached g lhs (combine (single r) (combine left right)) := by
  let all := support (combine (single r) (combine left right))
  have hAll : all = {r} ∪ (support left ∪ support right) := by simp [all,support_combine,support_single]
  have hRoot : r ∈ all := by simp [hAll]
  have hLe : support left ⊆ all := fun v hv => by simp [hAll,hv]
  have hRi : support right ⊆ all := fun v hv => by simp [hAll,hv]
  have ha : ReachType (link g all) lhs a := .extend .source ⟨r,hRoot,hLhs,hLeft⟩
  have hb : ReachType (link g all) lhs b := .extend .source ⟨r,hRoot,hLhs,hRight⟩
  intro s hs
  change s ∈ all at hs
  rw [hAll,Finset.mem_union,Finset.mem_union,Finset.mem_singleton] at hs
  rcases hs with h | h | h
  · simpa [h,hLhs] using (ReachType.source : ReachType (link g all) lhs lhs)
  · exact reach_trans ha (reachable_mono hLe (leftReached _ h))
  · exact reach_trans hb (reachable_mono hRi (rightReached _ h))

theorem combine_unary_rooted (g : GrammarShape R N T) (r : R) (tail : R → ℕ)
    {lhs a : N} (hLhs : g.lhs r = lhs) (hTail : a ∈ g.child r)
    (tailReached : reached g a tail) :
    reached g lhs (combine (single r) tail) := by
  have hZero : reached g a (fun _ => 0) := by simp [reached,support]
  have hAll : combine tail (fun _ => 0) = tail := by funext x; simp [combine]
  simpa only [hAll] using combined_rooted g r tail (fun _ => 0) hLhs hTail hTail tailReached hZero

variable {Q A : Type} (allowed : Edge Q A → Prop) (start final : Q)

abbrev Enabled {S B : Type} (permitted : Edge S B → Prop) :=
  Subtype (Production.enabled permitted)

local notation "Code" => Enabled allowed
local notation "G" => shape allowed start final

/-- Every exact grammar derivation yields the claimed production inventory,
including support reachability and each edge's observed multiplicity. -/
theorem grammar_inventory [Fintype Code] [DecidableEq Code] [DecidableEq Q]
    [DecidableEq (Edge Q A)] {positive : Bool} {s t : Q} {word : List (Edge Q A)}
    (parse : Grammar allowed positive s word t) :
    ∃ m : Code → ℕ, reached G (positive,s,t) m ∧
      (∀ n, consumes G m n = indicator (positive,s,t) n) ∧
      ∀ arc, emits G m arc = word.count arc := by
  induction parse with
  | nil b q =>
    let prod : Code := ⟨.empty b q,trivial⟩
    refine ⟨single prod, ?_, ?_, ?_⟩
    · intro r hr
      have he : r = prod := by simpa [support_single] using hr
      subst r
      exact .source
    · intro n
      simp [consumes_single,shape,prod,Production.lhs,Production.children,coefficients,
        indicator,eq_comm]
    · intro arc
      simp [emits_single,shape,prod,Production.terminals]
  | @same b arc rest t hUse hAction _ ih =>
    obtain ⟨tail,hReach,hNet,hOut⟩ := ih
    let prod : Code := ⟨.flat b arc t,hUse,hAction⟩
    refine ⟨combine (single prod) tail,?_,?_,?_⟩
    · exact combine_unary_rooted G prod tail rfl (by simp [shape,prod,Production.children]) hReach
    · intro n
      rw [consumes_combine,consumes_single,hNet]
      simp only [shape,prod,Production.lhs,Production.children,coefficients,indicator]
      simp only [List.count_cons,List.count_nil,beq_iff_eq]
      by_cases hL : n = (b,arc.source,t) <;>
        by_cases hT : n = (b,arc.target,t) <;> simp_all [eq_comm]
    · intro e
      rw [emits_combine,emits_single,hOut]
      simp [shape,prod,Production.terminals,List.count_cons,Nat.add_comm]
  | @bracket b up down l r t hUp hDown hPush hPop _ _ iL iR =>
    obtain ⟨left,hReachL,hNetL,hOutL⟩ := iL
    obtain ⟨right,hReachR,hNetR,hOutR⟩ := iR
    let prod : Code := ⟨.wrap b up down t,hUp,hDown,hPush,hPop⟩
    refine ⟨combine (single prod) (combine left right),?_,?_,?_⟩
    · exact combined_rooted G prod left right rfl
        (by simp [shape,prod,Production.children])
        (by simp [shape,prod,Production.children]) hReachL hReachR
    · intro n
      rw [consumes_combine,consumes_combine,consumes_single,hNetL,hNetR]
      simp only [shape,prod,Production.lhs,Production.children,coefficients,indicator]
      simp only [List.count_cons,List.count_nil,beq_iff_eq, Nat.cast_add]
      by_cases hL : n = (b,up.source,t) <;>
        by_cases hI : n = (true,up.target,down.source) <;>
          by_cases hT : n = (b,down.target,t) <;> simp_all [eq_comm] <;> omega
    · intro e
      rw [emits_combine,emits_combine,emits_single,hOutL,hOutR]
      simp [shape,prod,Production.terminals,List.count_append,List.count_cons]
      omega

end FlowCounterProduction
/-! Interpret a rooted production matching as actual ordered grammar words. -/

namespace FlowCounterProduction

open CounterGrammar FlowRuleCountsAffine FlowGrammarMatchingBridge ParentSwap

variable {Q A : Type}

def Production.yield (r : Production Q A) :
    (Fin r.children.length → List (Edge Q A)) → List (Edge Q A) :=
  match r with
  | .empty _ _ => fun _ => []
  | .flat _ arc _ => fun words => arc :: words ⟨0,by simp [Production.children]⟩
  | .wrap _ up down _ => fun words => up :: (words ⟨0,by simp [Production.children]⟩ ++ down :: words ⟨1,by simp [Production.children]⟩)

def parses (allowed : Edge Q A → Prop) (n : Nonterminal Q) (w : List (Edge Q A)) : Prop :=
  Grammar allowed n.1 n.2.1 w n.2.2

theorem Production.yield_parses {allowed : Edge Q A → Prop} (r : Production Q A)
    (hUse : r.enabled allowed) (words : Fin r.children.length → List (Edge Q A))
    (hChildren : ∀ k : Fin r.children.length, parses allowed (r.children.get k) (words k)) :
    parses allowed r.lhs (r.yield words) := by
  cases r with
  | empty p q => exact .nil p q
  | flat p arc t =>
    exact .same hUse.1 hUse.2 (hChildren ⟨0,by simp [Production.children]⟩)
  | wrap p up down t =>
    exact .bracket hUse.1 hUse.2.1 hUse.2.2.1 hUse.2.2.2 (hChildren ⟨0,by simp [Production.children]⟩) (hChildren ⟨1,by simp [Production.children]⟩)

variable {allowed : Edge Q A → Prop} {start final : Q}

local notation "G" => shape allowed start final

structure Matching (m : Enabled allowed → ℕ) where
  slots : Slot G m ≃ {v : Node m // v ≠ none}
  parent : Node m → Node m
  tags : ∀ s, nodeTag G (slots s).val = kind G s
  parents : ∀ s, parent (slots s).val = owner G s
  rooted : ∀ v, Rooted parent none v

namespace Matching

variable [Fintype (Enabled allowed)] {m : Enabled allowed → ℕ}

abbrev step (matchings : Matching (start := start) (final := final) m)
    (child parent : Node m) : Prop :=
  child ≠ none ∧ matchings.parent child = parent

omit [Fintype (Enabled allowed)] in
theorem lt_of_slot (matchings : Matching (start := start) (final := final) m)
    (s : Slot G m) : matchings.step (matchings.slots s).val (owner G s) :=
  ⟨(matchings.slots s).property,matchings.parents s⟩

def frame (matchings : Matching (start := start) (final := final) m) (u : Node m) :
    (∀ v, matchings.step v u → List (Edge Q A)) → List (Edge Q A) := by
  cases u with
  | none =>
    intro sub
    exact sub (matchings.slots (.inl ())).val (matchings.lt_of_slot (.inl ()))
  | some copy =>
    intro sub
    exact copy.1.val.yield (fun k =>
      sub (matchings.slots (.inr ⟨copy,k⟩)).val (matchings.lt_of_slot (.inr ⟨copy,k⟩)))

noncomputable def words (matchings : Matching (start := start) (final := final) m) :
    Node m → List (Edge Q A) :=
  (child_before_parent matchings.parent none matchings.rooted).fix matchings.frame

theorem words_at_root (matchings : Matching (start := start) (final := final) m) :
    matchings.words none = matchings.words (matchings.slots (.inl ())).val := by
  unfold words
  rw [WellFounded.fix_eq]
  rfl

theorem words_at_copy (matchings : Matching (start := start) (final := final) m) (copy : Copy m) :
    matchings.words (some copy) =
      copy.1.val.yield (fun k => matchings.words (matchings.slots (.inr ⟨copy,k⟩)).val) := by
  unfold words
  rw [WellFounded.fix_eq]
  rfl

theorem words_parse (matchings : Matching (start := start) (final := final) m) (node : Node m) :
    parses allowed (nodeTag G node) (matchings.words node) := by
  induction node using (child_before_parent matchings.parent none matchings.rooted).induction with
  | h node ih =>
    cases node with
    | none =>
      rw [matchings.words_at_root]
      have hChild := ih (matchings.slots (.inl ())).val (matchings.lt_of_slot (.inl ()))
      rw [matchings.tags] at hChild
      exact hChild
    | some copy =>
      rw [matchings.words_at_copy]
      apply Production.yield_parses _ copy.1.property
      intro k
      have hChild := ih (matchings.slots (.inr ⟨copy,k⟩)).val
        (matchings.lt_of_slot (.inr ⟨copy,k⟩))
      rw [matchings.tags] at hChild
      exact hChild

end Matching

end FlowCounterProduction
/-! Exact multiplicities for the ordered words assembled from a rooted matching. -/

namespace FlowCounterProduction

open scoped BigOperators
open CounterGrammar FlowRuleCountsAffine FlowGrammarMatchingBridge ParentSwap

variable {Q A : Type} {allowed : Edge Q A → Prop} {start final : Q}

local notation "G" => shape allowed start final

theorem Production.yield_counts [DecidableEq (Edge Q A)] (r : Production Q A)
    (sub : Fin r.children.length → List (Edge Q A)) (arc : Edge Q A) :
    (r.yield sub).count arc = r.terminals.count arc + ∑ k, (sub k).count arc := by
  cases r with
  | empty =>
    change (0 : ℕ) = 0 + ∑ k : Fin 0, (sub k).count arc
    simp
  | flat _ one _ =>
    change (one :: sub (0 : Fin 1)).count arc =
      [one].count arc + ∑ k : Fin 1, (sub k).count arc
    simp [Fin.sum_univ_one,List.count_cons] <;> omega
  | wrap _ up down _ =>
    change (up :: (sub (0 : Fin 2) ++ down :: sub (1 : Fin 2))).count arc =
      [up,down].count arc + ∑ k : Fin 2, (sub k).count arc
    simp [Fin.sum_univ_two,List.count_cons,List.count_append] <;> omega

section Slots

variable {R N T : Type} [Fintype R] [DecidableEq R] (g : GrammarShape R N T)
    (m : R → ℕ)

theorem slot_sum_root (v : Slot g m → ℕ) :
    (∑ s ∈ Finset.univ.filter (fun s => owner g s = none), v s) = v (.inl ()) := by
  have h : (Finset.univ.filter (fun s : Slot g m => owner g s = none)) = {Sum.inl ()} := by
    ext s
    rw [Finset.mem_filter,Finset.mem_singleton]
    simp only [Finset.mem_univ,true_and]
    cases s with
    | inl x => cases x; simp [owner]
    | inr k => simp [owner]
  rw [h,Finset.sum_singleton]

theorem slot_sum_copy (v : Slot g m → ℕ) (copy : Copy m) :
    (∑ s ∈ Finset.univ.filter (fun s => owner g s = some copy), v s) =
      ∑ k, v (.inr ⟨copy,k⟩) := by
  rw [Finset.sum_filter,Fintype.sum_sum_type]
  change ((∑ u : Unit, if (none : Node m) = some copy then v (.inl u) else 0) +
    ∑ idx : ChildIndex g m, if some idx.1 = some copy then v (.inr idx) else 0) = _
  simp only [reduceCtorEq,Option.some.injEq,ite_false,Finset.sum_const_zero,zero_add]
  rw [Fintype.sum_sigma]
  have h (c : Copy m) :
      (∑ k : Fin (g.child c.fst).length, if c = copy then v (.inr ⟨c,k⟩) else 0) =
        if c = copy then (∑ k : Fin (g.child copy.fst).length, v (.inr ⟨copy,k⟩)) else 0 := by
    by_cases hEq : c = copy
    · subst c
      simp
    · simp [hEq]
  simp_rw [h]
  simp

end Slots

namespace Matching

variable [Fintype (Enabled allowed)] [DecidableEq (Enabled allowed)]
    [DecidableEq (Edge Q A)] {m : Enabled allowed → ℕ}

def own (arc : Edge Q A) : Node m → ℕ
  | none => 0
  | some c => c.1.val.terminals.count arc

theorem words_count (matchings : Matching (start := start) (final := final) m) (arc : Edge Q A) :
    (matchings.words none).count arc = emits G m arc := by
  let amount (v : Node m) := (matchings.words v).count arc
  have localCount (v : Node m) :
      amount v = own arc v +
      ∑ s ∈ Finset.univ.filter (fun s => owner G s = v), amount (matchings.slots s).val := by
    cases v with
    | none =>
      rw [slot_sum_root]
      simpa only [amount,own,zero_add] using congrArg (List.count arc) matchings.words_at_root
    | some copy =>
      rw [slot_sum_copy]
      unfold amount
      rw [matchings.words_at_copy]
      exact Production.yield_counts _ _ _
  have h := telescoping_count none matchings.slots (owner G) amount (own arc) localCount
  change (matchings.words none).count arc = _ at h
  rw [h, Fintype.sum_option,Fintype.sum_sigma]
  simp [own,emits,shape,mul_comm]

end Matching

end FlowCounterProduction

/-! Each visible tally is a linear function of the accepting arc inventory. -/

namespace FlowEmissionCounts

open scoped BigOperators

variable {E T : Type} [Fintype E] [DecidableEq E] [DecidableEq T]

def coefficient (emit : E → Option T) (t : T) (e : E) : ℕ :=
  if emit e = some t then 1 else 0

theorem tally_linear (emit : E → Option T) (t : T) (word : List E) :
    (word.filterMap emit).count t = ∑ e, coefficient emit t e * word.count e := by
  classical
  induction word with
  | nil => simp
  | cons a word ih =>
    have head :
        (∑ e, coefficient emit t e * if a = e then 1 else 0) = coefficient emit t a := by
      simp [mul_ite]
    have hAdd :
        (∑ e, coefficient emit t e * (a :: word).count e) =
          coefficient emit t a + ∑ e, coefficient emit t e * word.count e := by
      simp only [List.count_cons,beq_iff_eq,mul_add,Finset.sum_add_distrib,head,Nat.add_comm]
    rw [hAdd,← ih]
    cases h : emit a with
    | none => simp [coefficient,h]
    | some value =>
      simp [coefficient,h,List.count_cons,beq_iff_eq, Nat.add_comm]

end FlowEmissionCounts

/-! Exact least-significant-first digit semantics for a row of a fixed
Presburger system. The implementation handles all rows synchronously. -/

namespace BinaryCarries

def value : List ℤ → ℤ
  | [] => 0
  | e :: tail => e + 2 * value tail

def accepted (bound : ℤ) (c : ℤ) : List ℤ → Prop
  | [] => c = 0
  | e :: tail =>
    ∃ next : ℤ, -bound ≤ next ∧ next ≤ bound ∧ c + e = 2 * next ∧
      accepted bound next tail

theorem accept_iff (bound : ℤ) (effects : List ℤ) :
    ∀ c : ℤ, -bound ≤ c → c ≤ bound →
      (∀ e ∈ effects, -bound ≤ e ∧ e ≤ bound) →
      (accepted bound c effects ↔ c + value effects = 0) := by
  induction effects with
  | nil =>
    simp [accepted, value]
  | cons e effects ih =>
    intro c hc₁ hc₂ hEffects
    have he := hEffects e (by simp)
    have hTail : ∀ d ∈ effects, -bound ≤ d ∧ d ≤ bound :=
      fun d hd => hEffects d (List.mem_cons_of_mem _ hd)
    change
      (∃ next : ℤ, -bound ≤ next ∧ next ≤ bound ∧ c + e = 2 * next ∧
        accepted bound next effects) ↔ c + (e + 2 * value effects) = 0
    constructor
    · rintro ⟨next, h₁, h₂, hStep, hAccept⟩
      have hCancel := (ih next h₁ h₂ hTail).mp hAccept
      omega
    · intro h
      let next := -value effects
      have hStep : c + e = 2 * next := by dsimp [next]; omega
      have h₁ : -bound ≤ next := by omega
      have h₂ : next ≤ bound := by omega
      exact ⟨next, h₁, h₂, hStep, (ih next h₁ h₂ hTail).mpr (by simp [next])⟩

/-- Carry semantics extend to an arbitrary number of simultaneous equations. -/
theorem simultaneous_rows {R : Type} (bound offset : R → ℤ)
    (effects : R → List ℤ)
    (hOffset : ∀ i, -bound i ≤ offset i ∧ offset i ≤ bound i)
    (hEffect : ∀ i e, e ∈ effects i → -bound i ≤ e ∧ e ≤ bound i) :
    (∀ i, accepted (bound i) (offset i) (effects i)) ↔
      (∀ i, offset i + value (effects i) = 0) := by
  constructor <;> intro h i
  · exact (accept_iff _ _ _ (hOffset i).1 (hOffset i).2 (hEffect i)).mp (h i)
  · exact (accept_iff _ _ _ (hOffset i).1 (hOffset i).2 (hEffect i)).mpr (h i)

section CarryMachine

variable {R A X : Type}

abbrev State (bound : R → ℤ) := ∀ r, ↥(Set.Icc (-(bound r)) (bound r))

instance [Fintype R] (bound : R → ℤ) : Finite (State bound) := by
  have : ∀ r, Finite ↑(Set.Icc (-(bound r)) (bound r)) := fun r =>
    (Set.finite_Icc (a := -(bound r)) (b := bound r)).to_subtype
  infer_instance

def zero (bound : R → ℤ) (nonnegative : ∀ r, 0 ≤ bound r) : State bound :=
  fun r => ⟨0, by simpa using And.intro (neg_nonpos.mpr (nonnegative r)) (nonnegative r)⟩

structure FiniteMachine (A S : Type) where
  step : S → A → S → Prop
  start : S
  accept : S → Prop

def canReach {S : Type} (machine : FiniteMachine A S) : S → List A → S → Prop
  | state, [], dest => dest = state
  | state, symbol :: word, dest =>
    ∃ next, machine.step state symbol next ∧ canReach machine next word dest

theorem canReach_append {S : Type} (machine : FiniteMachine A S) (before after : List A)
    (s t : S) : canReach machine s (before ++ after) t ↔
      ∃ u, canReach machine s before u ∧ canReach machine u after t := by
  induction before generalizing s with
  | nil => simp [canReach]
  | cons a tail ih =>
    constructor
    · rintro ⟨v, hFirst, hRest⟩
      obtain ⟨u, hFront, hBack⟩ := (ih v).mp hRest
      exact ⟨u, ⟨v, hFirst, hFront⟩, hBack⟩
    · rintro ⟨u, ⟨v, hFirst, hFront⟩, hBack⟩
      exact ⟨v, hFirst, (ih v).mpr ⟨u, hFront, hBack⟩⟩

def advanced (bound : R → ℤ) (aEffect : A → R → ℤ) (xEffect : X → R → ℤ)
    (start : State bound) (nonnegative : ∀ r, 0 ≤ bound r) :
    FiniteMachine A (State bound) where
  step s a t := ∃ x, ∀ r, (s r : ℤ) + aEffect a r + xEffect x r = 2*(t r : ℤ)
  start := start
  accept := fun state => state = zero bound nonnegative

mutual
  def wordEffect (aEffect : A → R → ℤ) (xEffect : X → R → ℤ) :
      List A → List X → R → ℤ
    | a::as, x::xs, r => aEffect a r + xEffect x r + 2*wordEffect aEffect xEffect as xs r
    | _, _, _ => 0
end

theorem reachesZero_exact
    (bound : R → ℤ) (nonnegative : ∀ r, 0 ≤ bound r)
    (aEffect : A → R → ℤ) (xEffect : X → R → ℤ)
    (hEffect : ∀ a x r, -bound r ≤ aEffect a r + xEffect x r ∧
      aEffect a r + xEffect x r ≤ bound r)
    (start s : State bound) (input : List A) :
    canReach (advanced bound aEffect xEffect start nonnegative) s input (zero bound nonnegative) ↔
      ∃ guesses : List X, guesses.length = input.length ∧
        ∀ r, (s r : ℤ) + wordEffect aEffect xEffect input guesses r = 0 := by
  induction input generalizing s with
  | nil =>
    simp only [canReach]
    constructor
    · intro hs
      exact ⟨[], rfl, fun r => by simp [← hs, zero, wordEffect]⟩
    · rintro ⟨guesses, hLen, he⟩
      have hNil : guesses = [] := List.length_eq_zero_iff.mp hLen
      subst guesses
      funext r
      apply Subtype.ext
      simpa [wordEffect, zero] using (he r).symm
  | cons a tail ih =>
    simp only [canReach, advanced]
    constructor
    · rintro ⟨next, ⟨x,hStep⟩,hTail⟩
      obtain ⟨xs,hLen,hEq⟩ := (ih next).mp hTail
      refine ⟨x::xs, by simp [hLen], ?_⟩
      intro r
      simp only [wordEffect]
      have hs := hStep r
      have he := hEq r
      omega
    · rintro ⟨guesses,hLen,hSum⟩
      cases guesses with
      | nil => simp at hLen
      | cons x xs =>
        have hNext (r : R) :
            -bound r ≤ -wordEffect aEffect xEffect tail xs r ∧
            -wordEffect aEffect xEffect tail xs r ≤ bound r := by
          have hS : -bound r ≤ (s r : ℤ) ∧ (s r : ℤ) ≤ bound r := (s r).property
          have hE := hEffect a x r
          have he := hSum r
          simp only [wordEffect] at he
          omega
        let next : State bound := fun r =>
          ⟨-wordEffect aEffect xEffect tail xs r, hNext r⟩
        refine ⟨next, ⟨x,?_⟩, (ih next).mpr ⟨xs, by simpa using hLen, ?_⟩⟩
        · intro r
          have h := hSum r
          simp only [wordEffect] at h
          change (s r : ℤ)+aEffect a r+xEffect x r = 2*(-wordEffect aEffect xEffect tail xs r)
          omega
        · intro r
          simp [next]

/-- Computing zero-input co-reachability in advance accounts for all higher
bits of the existential witnesses, including witnesses longer than the data. -/
theorem accepts_with_padding
    (bound : R → ℤ) (nonnegative : ∀ r, 0 ≤ bound r)
    (aEffect : A → R → ℤ) (xEffect : X → R → ℤ)
    (hEffect : ∀ a x r, -bound r ≤ aEffect a r + xEffect x r ∧
      aEffect a r + xEffect x r ≤ bound r)
    (s : State bound) (input : List A) (zeroSymbol : A) :
    (∃ t, canReach (advanced bound aEffect xEffect s nonnegative) s input t ∧
      ∃ n, canReach (advanced bound aEffect xEffect s nonnegative) t
        (List.replicate n zeroSymbol) (zero bound nonnegative)) ↔
    (∃ (n : ℕ) (guesses : List X), guesses.length = input.length + n ∧
      ∀ r, (s r : ℤ) + wordEffect aEffect xEffect
        (input ++ List.replicate n zeroSymbol) guesses r = 0) := by
  constructor
  · rintro ⟨t,hInput,n,hExtra⟩
    have hRun := (canReach_append _ _ _ _ _).mpr ⟨t,hInput,hExtra⟩
    obtain ⟨guesses,hLen,hSum⟩ := (reachesZero_exact bound nonnegative aEffect xEffect
      hEffect s s (input ++ List.replicate n zeroSymbol)).mp hRun
    exact ⟨n,guesses,by simpa using hLen,hSum⟩
  · rintro ⟨n,guesses,hLen,hSum⟩
    have hRun := (reachesZero_exact bound nonnegative aEffect xEffect
      hEffect s s (input ++ List.replicate n zeroSymbol)).mpr
      ⟨guesses,by simpa using hLen,hSum⟩
    obtain ⟨t,hInput,hExtra⟩ := (canReach_append _ _ _ _ _).mp hRun
    exact ⟨t,hInput,n,hExtra⟩

end CarryMachine

end BinaryCarries

/-! Connect the carry machine to the actual integer coefficient equations,
including witnesses of arbitrary binary length. -/

namespace FlowAffineDigits

open scoped BigOperators
open BinaryCarries

abbrev Bits (I : Type) := I → Fin 2

def decode {I : Type} : List (Bits I) → I → ℕ
  | [], _ => 0
  | bits :: more, i => (bits i).val + 2 * decode more i

def zeros {I : Type} : Bits I := fun _ => 0

def encode {I : Type} : ℕ → (I → ℕ) → List (Bits I)
  | 0, _ => []
  | width+1, vector => (fun i => ⟨vector i % 2, Nat.mod_lt _ (by decide)⟩) ::
      encode width (fun i => vector i / 2)

theorem encode_length {I : Type} (n : ℕ) (v : I → ℕ) :
    (encode n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [encode, ih]

theorem decode_encode {I : Type} (n : ℕ) (v : I → ℕ) (bounded : ∀ i, v i < 2^n) :
    decode (encode n v) = v := by
  induction n generalizing v with
  | zero =>
    funext i
    have hh := bounded i
    simp at hh
    simpa [decode,encode] using hh.symm
  | succ n ih =>
    have hRest (i : I) : v i / 2 < 2^n := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      have hi := bounded i
      simpa [pow_succ] using hi
    funext i
    simp only [encode, decode, ih _ hRest]
    exact Nat.mod_add_div (v i) 2

theorem zero_extends {I : Type} (input : List (Bits I)) (n : ℕ) :
    decode (input ++ List.replicate n zeros) = decode input := by
  induction input with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change decode (List.replicate n (zeros : Bits I)) = decode [] at ih
      simp [List.replicate_succ, decode, zeros, ih]
  | cons a rest ih => simp [decode, ih]

def rowEffect {R I : Type} [Fintype I] (matrix : R → I → ℤ) (bits : Bits I) (r : R) : ℤ :=
  ∑ i, matrix r i * (bits i).val

def rowValue {R I : Type} [Fintype I] (matrix : R → I → ℤ) (numbers : I → ℕ) (r : R) : ℤ :=
  ∑ i, matrix r i * numbers i

theorem affine_word {R D W : Type} [Fintype D] [Fintype W]
    (A : R → D → ℤ) (B : R → W → ℤ)
    (input : List (Bits D)) (witness : List (Bits W))
    (lengths : input.length = witness.length) (r : R) :
    wordEffect (rowEffect A) (rowEffect B) input witness r =
      rowValue A (decode input) r + rowValue B (decode witness) r := by
  induction input generalizing witness with
  | nil =>
    have h : witness = [] := List.length_eq_zero_iff.mp lengths.symm
    subst witness
    simp [wordEffect, decode, rowValue]
  | cons a tail ih =>
    cases witness with
    | nil => simp at lengths
    | cons b rest =>
      simp only [List.length_cons, Nat.succ.injEq] at lengths
      rw [wordEffect, ih rest lengths]
      simp only [rowValue, rowEffect, decode, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      simp only [mul_add, Finset.sum_add_distrib]
      have left : (∑ i, A r i * (2 * (decode tail i : ℤ))) = 2 * ∑ i, A r i * decode tail i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have right : (∑ i, B r i * (2 * (decode rest i : ℤ))) = 2 * ∑ i, B r i * decode rest i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [left,right]
      ring

/-- The precomputed zero-symbol closure recognizes exactly existence of
nonnegative integer solutions to the specified affine equations. -/
theorem machine_recognizes_affine {R D W : Type} [Fintype D] [Fintype W]
    (bound : R → ℤ) (nonnegative : ∀ r, 0 ≤ bound r)
    (A : R → D → ℤ) (B : R → W → ℤ)
    (hBound : ∀ a x r, -bound r ≤ rowEffect A a r + rowEffect B x r ∧
      rowEffect A a r + rowEffect B x r ≤ bound r)
    (offset : State bound) (input : List (Bits D)) :
    let machine := advanced bound (rowEffect A) (rowEffect B) offset nonnegative
    (∃ t, canReach machine offset input t ∧
      ∃ n, canReach machine t (List.replicate n zeros) (zero bound nonnegative)) ↔
    (∃ x : W → ℕ, ∀ r, (offset r : ℤ) + rowValue A (decode input) r + rowValue B x r = 0) := by
  dsimp only
  rw [accepts_with_padding _ _ _ _ hBound]
  constructor
  · rintro ⟨n,bits,hLen,hEffects⟩
    refine ⟨decode bits, ?_⟩
    intro r
    have h := hEffects r
    rw [affine_word A B _ _ (by simpa using hLen.symm), zero_extends] at h
    omega
  · rintro ⟨values,hValues⟩
    let n := Finset.univ.sup values
    let width := input.length+n
    have hFit (i : W) : values i < 2^width := by
      have hm : values i ≤ n := Finset.le_sup (f := values) (Finset.mem_univ i)
      have hh : n ≤ width := by dsimp [width]; omega
      exact (hm.trans hh).trans_lt (Nat.lt_two_pow_self)
    refine ⟨n, encode width values, by simp [encode_length,width], ?_⟩
    intro r
    have hLen : (input ++ List.replicate n zeros).length = (encode width values).length := by
      simp [encode_length,width]
    rw [affine_word A B _ _ hLen, zero_extends, decode_encode _ _ hFit]
    have h := hValues r
    omega

end FlowAffineDigits

/-! An exact synchronous-table running-time model. The parameter-dependent
transition and completion tables are precomputed. The input phase only reads
symbols and evaluates fixed-size Boolean frontier updates. -/

namespace FlowTableRuntime

structure Table (n : ℕ) (A : Type) where
  initial : Fin n → Bool
  next : A → Fin n → Fin n → Bool
  final : Fin n → Bool

def frontier {n : ℕ} {A : Type} (table : Table n A)
    (states : Fin n → Bool) (symbol : A) : Fin n → Bool :=
  fun dest => (List.finRange n).any (fun source => states source && table.next symbol source dest)

def consume {n : ℕ} {A : Type} (table : Table n A) :
    (Fin n → Bool) → List A → (Fin n → Bool)
  | now, [] => now
  | now, a :: rest => consume table (frontier table now a) rest

def evaluate {n : ℕ} {A : Type} (table : Table n A) (input : List A) : Bool :=
  (List.finRange n).any (fun q => consume table table.initial input q && table.final q)

/-- A run starting in a selected frontier, expressed by extensions at the end. -/
inductive Run {n : ℕ} {A : Type} (table : Table n A) (start : Fin n → Bool) :
    List A → Fin n → Prop
  | nil {q} : start q = true → Run table start [] q
  | snoc {word a q next} : Run table start word q → table.next a q next = true →
      Run table start (word ++ [a]) next

theorem frontier_exact {n : ℕ} {A : Type} (table : Table n A)
    (states : Fin n → Bool) (symbol : A) (dest : Fin n) :
    frontier table states symbol dest = true ↔
      ∃ source, states source = true ∧ table.next symbol source dest = true := by
  simp [frontier, List.any_eq_true]

theorem consume_append {n : ℕ} {A : Type} (table : Table n A) (front back : List A)
    (start : Fin n → Bool) :
    consume table start (front ++ back) = consume table (consume table start front) back := by
  induction front generalizing start with
  | nil => rfl
  | cons a rest ih => exact ih (frontier table start a)

theorem consume_exact {n : ℕ} {A : Type} (table : Table n A)
    (start : Fin n → Bool) (input : List A) (dest : Fin n) :
    consume table start input dest = true ↔ Run table start input dest := by
  constructor
  · induction input using List.reverseRecOn generalizing dest with
    | nil => exact Run.nil
    | append_singleton word a ih =>
      rw [consume_append]
      change frontier table (consume table start word) a dest = true →
        Run table start (word ++ [a]) dest
      intro h
      obtain ⟨q, hq, hs⟩ := (frontier_exact table _ _ _).mp h
      exact .snoc (ih q hq) hs
  · intro run
    induction run with
    | nil h => exact h
    | snoc _ hstep ih =>
      rw [consume_append]
      apply (frontier_exact table _ _ _).mpr
      exact ⟨_, ih, hstep⟩

theorem evaluate_exact {n : ℕ} {A : Type} (table : Table n A) (input : List A) :
    evaluate table input = true ↔
      ∃ q, Run table table.initial input q ∧ table.final q = true := by
  simp [evaluate, List.any_eq_true, consume_exact]

/-- Materialize each frontier before processing the next symbol. -/
def tabulateFrontier {n : ℕ} {A : Type} (table : Table n A)
    (states : Vector Bool n) (symbol : A) : Vector Bool n :=
  Vector.ofFn (frontier table states.get symbol)

def tabulateInput {n : ℕ} {A : Type} (table : Table n A) :
    Vector Bool n → List A → Vector Bool n
  | now, [] => now
  | now, a :: rest => tabulateInput table (tabulateFrontier table now a) rest

def runTable {n : ℕ} {A : Type} (table : Table n A) (input : List A) : Bool :=
  let reached := tabulateInput table (Vector.ofFn table.initial) input
  (List.finRange n).any (fun q => reached.get q && table.final q)

theorem lookup_ofFn {n : ℕ} (f : Fin n → Bool) (q : Fin n) :
    (Vector.ofFn f).get q = f q := by
  change (Vector.ofFn f)[q.val] = f q
  exact Vector.getElem_ofFn q.isLt

theorem tabulateInput_exact {n : ℕ} {A : Type} (table : Table n A) (input : List A)
    (start : Vector Bool n) (dest : Fin n) :
    (tabulateInput table start input).get dest = consume table start.get input dest := by
  induction input generalizing start with
  | nil => rfl
  | cons a rest ih =>
    rw [tabulateInput, ih, consume]
    congr 1
    funext q
    exact lookup_ofFn _ q

theorem runTable_exact {n : ℕ} {A : Type} (table : Table n A) (input : List A) :
    runTable table input = true ↔
      ∃ q, Run table table.initial input q ∧ table.final q = true := by
  rw [← evaluate_exact]
  have h (q : Fin n) : (tabulateInput table (Vector.ofFn table.initial) input).get q =
      consume table table.initial input q := by
    have hStart : (Vector.ofFn table.initial).get = table.initial := funext (lookup_ofFn table.initial)
    have h := tabulateInput_exact table input (Vector.ofFn table.initial) q
    rwa [hStart] at h
  simp only [runTable, evaluate, h]

/-- Fully tabulating a frontier update visits each ordered state pair once.
A final scan visits at most n states. This counts cell probes and does not
charge the parameter-only table construction to any input position. -/
def probes {A : Type} (n : ℕ) : List A → ℕ
  | [] => n
  | _ :: rest => (List.finRange n).length * (List.finRange n).length + probes n rest

theorem probes_exact {A : Type} (n : ℕ) (input : List A) :
    probes n input = n*n*input.length+n := by
  induction input with
  | nil => simp [probes]
  | cons a rest ih =>
    simp [probes, ih, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm]

theorem probes_linear {A : Type} (n : ℕ) (input : List A) :
    probes n input ≤ (n*n+n)*(input.length+1) := by
  rw [probes_exact, Nat.mul_succ, Nat.add_mul]
  omega

end FlowTableRuntime

/-! Exact finite precomputation of the zero-letter completion table. -/

namespace FlowZeroClosure

variable {S : Type} [Fintype S] [DecidableEq S]

def grow (edge : S → S → Bool) (selected : Finset S) : Finset S :=
  selected ∪ Finset.univ.filter (fun s => ∃ t ∈ selected, edge s t = true)

def closure (edge : S → S → Bool) (final : Finset S) : ℕ → Finset S
  | 0 => final
  | n+1 => grow edge (closure edge final n)

theorem grow_mem (edge : S → S → Bool) (selected : Finset S) (s : S) :
    s ∈ grow edge selected ↔ s ∈ selected ∨ ∃ t ∈ selected, edge s t = true := by
  simp [grow]

theorem includes_next (edge : S → S → Bool) (final : Finset S) (n : ℕ) :
    closure edge final n ⊆ closure edge final (n+1) := by
  intro s hs
  exact (grow_mem _ _ _).mpr (.inl hs)

theorem stable_after_card (edge : S → S → Bool) (final : Finset S) :
    closure edge final (Fintype.card S+1) = closure edge final (Fintype.card S) := by
  let C := closure edge final
  let n := Fintype.card S
  have stableFor {k : ℕ} (h : C (k+1) = C k) :
      ∀ m, C (k+m+1) = C (k+m) := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      change grow edge (C (k+m+1)) = C (k+m+1)
      exact (congrArg (grow edge) ih).trans (by rfl)
  have someStable : ∃ k ≤ n, C (k+1) = C k := by
    by_contra h
    push Not at h
    have lower : ∀ k ≤ n+1, k ≤ (C k).card := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk
        have hs : C k ⊆ C (k+1) := includes_next edge final k
        have strict : (C k).card < (C (k+1)).card :=
          Finset.card_lt_card (ssubset_of_subset_of_ne hs (Ne.symm (h k (by omega))))
        have old := ih (by omega)
        omega
    have hLarge := lower (n+1) le_rfl
    have hCard := Finset.card_le_univ (C (n+1))
    change (C (n+1)).card ≤ n at hCard
    omega
  obtain ⟨k,hk,hEq⟩ := someStable
  have hN : k+(n-k) = n := Nat.add_sub_of_le hk
  simpa only [hN] using stableFor hEq (n-k)

inductive CanFinish (edge : S → S → Bool) (final : Finset S) : S → Prop
  | done {s} : s ∈ final → CanFinish edge final s
  | step {s t} : edge s t = true → CanFinish edge final t → CanFinish edge final s

theorem closure_sound {edge : S → S → Bool} {final : Finset S}
    (n : ℕ) {s : S} (h : s ∈ closure edge final n) : CanFinish edge final s := by
  induction n generalizing s with
  | zero => exact .done h
  | succ n ih =>
    rcases (grow_mem edge _ s).mp h with hOld | ⟨t,ht,hEdge⟩
    · exact ih hOld
    · exact .step hEdge (ih ht)

theorem closure_exact (edge : S → S → Bool) (final : Finset S) (s : S) :
    s ∈ closure edge final (Fintype.card S) ↔ CanFinish edge final s := by
  refine ⟨closure_sound _, ?_⟩
  intro hFinish
  induction hFinish with
  | @done s hf =>
    have hf' : ∀ n, s ∈ closure edge final n := by
      intro n
      induction n with
      | zero => exact hf
      | succ n h => exact includes_next edge final n h
    exact hf' _
  | @step s t hEdge _ ih =>
    rw [← stable_after_card edge final]
    exact (grow_mem edge _ s).mpr (.inr ⟨t,ih,hEdge⟩)

end FlowZeroClosure
/-! Connect the bounded-carry semantics to the executable finite table.
Extend the precomputed acceptance table by exact zero-letter closure. -/

namespace FlowFiniteTableBridge

open BinaryCarries FlowTableRuntime FlowZeroClosure

variable {A S : Type} {n : ℕ}

def tableWithClosure (machine : FiniteMachine A S) (e : S ≃ Fin n) (zeroSymbol : A)
    (final : Finset (Fin n)) (edge : A → Fin n → Fin n → Bool) : Table n A where
  initial q := decide (q = e machine.start)
  next := edge
  final q := decide (q ∈ closure (edge zeroSymbol) final n)

theorem state_transport (machine : FiniteMachine A S) (e : S ≃ Fin n) (zeroSymbol : A)
    (final : Finset (Fin n)) (edge : A → Fin n → Fin n → Bool)
    (exactEdge : ∀ a s t, edge a (e s) (e t) = true ↔ machine.step s a t)
    (input : List A) (q : Fin n) :
    Run (tableWithClosure machine e zeroSymbol final edge)
        (tableWithClosure machine e zeroSymbol final edge).initial input q ↔
      canReach machine machine.start input (e.symm q) := by
  constructor
  · intro h
    induction h with
    | nil hStart =>
      have he : _ = e machine.start := of_decide_eq_true hStart
      simp [canReach, he]
    | @snoc word a mid dest _ hEdge ih =>
      apply (canReach_append _ _ _ _ _).mpr
      refine ⟨e.symm mid,ih,?_⟩
      refine ⟨e.symm dest,?_ ,rfl⟩
      apply (exactEdge _ _ _).mp
      change edge a mid dest = true at hEdge
      simpa using hEdge
  · induction input using List.reverseRecOn generalizing q with
    | nil =>
      intro hc
      apply Run.nil
      change decide (q = e machine.start) = true
      have he : e.symm q = machine.start := hc
      simpa using congrArg e he
    | append_singleton rest a ih =>
      intro hc
      obtain ⟨mid,hBefore,hAfter⟩ := (canReach_append _ _ _ _ _).mp hc
      obtain ⟨next,hMove,rfl⟩ := hAfter
      refine .snoc (q := e mid) (ih _ (by simpa using hBefore)) ?_
      have hExact := (exactEdge a mid (e.symm q)).mpr hMove
      change edge a (e mid) q = true
      simpa using hExact

theorem completion_transport (machine : FiniteMachine A S) (e : S ≃ Fin n) (z : A)
    (final : Finset (Fin n)) (edge : A → Fin n → Fin n → Bool)
    (exactEdge : ∀ a s t, edge a (e s) (e t) = true ↔ machine.step s a t)
    (q : Fin n) :
    CanFinish (edge z) final q ↔
      ∃ k t, t ∈ final ∧ canReach machine (e.symm q) (List.replicate k z) (e.symm t) := by
  constructor
  · intro hf
    induction hf with
    | done h => exact ⟨0,_,h,rfl⟩
    | @step s t hEdge _ ih =>
      obtain ⟨k,last,hLast,hCan⟩ := ih
      refine ⟨k+1,last,hLast,?_⟩
      rw [List.replicate_succ]
      refine ⟨e.symm t,(exactEdge _ _ _).mp (by simpa using hEdge),hCan⟩
  · rintro ⟨k,t,ht,hRun⟩
    induction k generalizing q with
    | zero =>
      have eq : e.symm t = e.symm q := hRun
      have htq : t = q := e.symm.injective eq
      exact .done (htq ▸ ht)
    | succ k ih =>
      rw [List.replicate_succ] at hRun
      obtain ⟨next,hMove,hTail⟩ := hRun
      have edge' : edge z q (e next) = true := by
        simpa using (exactEdge z _ _).mpr hMove
      exact .step edge' (ih (e next) (by simpa using hTail))

theorem table_recognizes (machine : FiniteMachine A S) (e : S ≃ Fin n) (z : A)
    (final : Finset (Fin n)) (edge : A → Fin n → Fin n → Bool)
    (exactEdge : ∀ a s t, edge a (e s) (e t) = true ↔ machine.step s a t)
    (input : List A) :
    runTable (tableWithClosure machine e z final edge) input = true ↔
    ∃ k q, q ∈ final ∧ canReach machine machine.start
      (input ++ List.replicate k z) (e.symm q) := by
  rw [runTable_exact]
  constructor
  · rintro ⟨q,hFront,hEnd⟩
    have hr := (state_transport machine e z final edge exactEdge input q).mp hFront
    have hf : q ∈ closure (edge z) final n := of_decide_eq_true hEnd
    have hf' : q ∈ closure (edge z) final (Fintype.card (Fin n)) := by simpa using hf
    have hComplete := (closure_exact _ _ _).mp hf'
    obtain ⟨k,t,ht,hTail⟩ := (completion_transport machine e z final edge exactEdge q).mp hComplete
    exact ⟨k,t,ht,(canReach_append _ _ _ _ _).mpr ⟨e.symm q,hr,hTail⟩⟩
  · rintro ⟨k,q,hFinal,hRun⟩
    obtain ⟨s,hInput,hTail⟩ := (canReach_append _ _ _ _ _).mp hRun
    refine ⟨e s, (state_transport machine e z final edge exactEdge input (e s)).mpr (by simpa using hInput), ?_⟩
    have hFinish := (completion_transport machine e z final edge exactEdge (e s)).mpr
      ⟨k,q,hFinal,by simpa using hTail⟩
    have hf := (closure_exact _ _ _).mpr hFinish
    change decide (e s ∈ closure (edge z) final n) = true
    simpa using hf

end FlowFiniteTableBridge
/-! Every finite natural-witness affine system has an exact table accepting
its binary data. The table is fixed before reading the data. -/

namespace FlowAffineTable

open scoped BigOperators
open BinaryCarries FlowAffineDigits FlowFiniteTableBridge FlowTableRuntime

variable {R D W : Type} [Fintype R] [Fintype D] [Fintype W]

omit [Fintype R] in
theorem digit_effect_bound {I : Type} [Fintype I] (matrix : R → I → ℤ)
    (bits : Bits I) (r : R) :
    |rowEffect matrix bits r| ≤ ∑ i, |matrix r i| := by
  unfold rowEffect
  calc
    |∑ i, matrix r i * (bits i).val| ≤ ∑ i, |matrix r i * (bits i).val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((bits i).val : ℤ))]
      have hb : ((bits i).val : ℤ) ≤ 1 := by
        have h := (bits i).isLt
        omega
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (abs_nonneg (matrix r i))

/-- The number of states and all transition queries are independent of the
input. The runtime clause is the exact bound for a materialized frontier. -/
theorem finite_linear_recognizer (A : R → D → ℤ) (B : R → W → ℤ)
    (constant : R → ℤ) :
    ∃ (n : ℕ) (table : Table n (Bits D)), ∀ input : List (Bits D),
      (runTable table input = true ↔
        ∃ x : W → ℕ, ∀ r, constant r + rowValue A (decode input) r + rowValue B x r = 0) ∧
      probes n input ≤ (n*n+n)*(input.length+1) := by
  classical
  let bound (r : R) := |constant r| + (∑ i, |A r i|) + (∑ i, |B r i|)
  have hBoundNonneg (r : R) : 0 ≤ bound r := by
    unfold bound
    positivity
  let offset : State bound := fun r => ⟨constant r, by
    have hc := abs_nonneg (constant r)
    have hA : 0 ≤ ∑ i, |A r i| := by positivity
    have hB : 0 ≤ ∑ i, |B r i| := by positivity
    change -bound r ≤ constant r ∧ constant r ≤ bound r
    have absbounds := abs_le.mp (le_refl |constant r|)
    dsimp [bound]
    omega⟩
  have hEffect (a : Bits D) (x : Bits W) (r : R) :
      -bound r ≤ rowEffect A a r + rowEffect B x r ∧
      rowEffect A a r + rowEffect B x r ≤ bound r := by
    have hA := abs_le.mp (digit_effect_bound A a r)
    have hB := abs_le.mp (digit_effect_bound B x r)
    have hc := abs_nonneg (constant r)
    dsimp [bound]
    omega
  let machine := advanced bound (rowEffect A) (rowEffect B) offset hBoundNonneg
  let : Fintype (State bound) := Fintype.ofFinite _
  let n := Fintype.card (State bound)
  let e : State bound ≃ Fin n := Fintype.equivFin _
  let accept : Finset (Fin n) := {e (zero bound hBoundNonneg)}
  let edge (letter : Bits D) (s t : Fin n) : Bool :=
    decide (machine.step (e.symm s) letter (e.symm t))
  have hEdge a s t : edge a (e s) (e t) = true ↔ machine.step s a t := by
    simp [edge]
  let table := tableWithClosure machine e (zeros : Bits D) accept edge
  refine ⟨n,table,?_⟩
  intro input
  refine ⟨?_,probes_linear n input⟩
  have htable := table_recognizes machine e (zeros : Bits D) accept edge hEdge input
  have hComplete := machine_recognizes_affine bound hBoundNonneg A B hEffect offset input
  rw [htable]
  refine Iff.trans ?_ hComplete
  constructor
  · rintro ⟨k,q,hq,hqPath⟩
    have h : q = e (zero bound hBoundNonneg) := by simpa [accept] using hq
    rw [h,Equiv.symm_apply_apply] at hqPath
    obtain ⟨mid,hm,ht⟩ := (canReach_append _ _ _ _ _).mp hqPath
    exact ⟨mid,hm,k,ht⟩
  · rintro ⟨mid,hm,k,ht⟩
    refine ⟨k,e (zero bound hBoundNonneg),by simp [accept],?_⟩
    rw [Equiv.symm_apply_apply]
    exact (canReach_append _ _ _ _ _).mpr ⟨mid,hm,ht⟩

end FlowAffineTable
/-! A finite union of affine feasibility plans compiles to an exact
binary recognizer with a single linear input-scan bound. -/

namespace FlowPlanUnion

open FlowAffineDigits FlowTableRuntime

structure Plan (D : Type) where
  rows : ℕ
  witnesses : ℕ
  data : Fin rows → D → ℤ
  auxiliary : Fin rows → Fin witnesses → ℤ
  affineOffset : Fin rows → ℤ

def feasible {D : Type} [Fintype D] (plan : Plan D) (values : D → ℕ) : Prop :=
  ∃ witness : Fin plan.witnesses → ℕ, ∀ row : Fin plan.rows,
    plan.affineOffset row + rowValue plan.data values row +
      rowValue plan.auxiliary witness row = 0

abbrev Program (D : Type) := List ((n : ℕ) × Table n (Bits D))

def execute {D : Type} (program : Program D) (word : List (Bits D)) : Bool :=
  program.any (fun machine => runTable machine.2 word)

def cost {D : Type} (program : Program D) (word : List (Bits D)) : ℕ :=
  (program.map (fun machine => probes machine.1 word)).sum

def fixedBudget {D : Type} (program : Program D) : ℕ :=
  (program.map (fun machine => machine.1*machine.1+machine.1)).sum

theorem linear_scan {D : Type} (program : Program D) (word : List (Bits D)) :
    cost program word ≤ fixedBudget program * (word.length+1) := by
  induction program with
  | nil => simp [cost,fixedBudget]
  | cons machine tail ih =>
    simp only [cost,fixedBudget,List.map_cons,List.sum_cons] at ih ⊢
    rw [Nat.add_mul]
    exact Nat.add_le_add (probes_linear _ _) ih

/-- The machine family and its scan bound are fixed by the list of plans,
before any of the binary input symbols are read. -/
theorem union_recognizes {D : Type} [Fintype D] (plans : List (Plan D)) :
    ∃ program : Program D, ∀ input : List (Bits D),
      (execute program input = true ↔ ∃ plan ∈ plans, feasible plan (decode input)) ∧
      cost program input ≤ fixedBudget program * (input.length+1) := by
  induction plans with
  | nil => exact ⟨[],fun input => ⟨by simp [execute],linear_scan _ _⟩⟩
  | cons plan rest ih =>
    obtain ⟨programTail,hTail⟩ := ih
    obtain ⟨n,table,hTable⟩ := FlowAffineTable.finite_linear_recognizer
      plan.data plan.auxiliary plan.affineOffset
    let program : Program D := ⟨n,table⟩ :: programTail
    refine ⟨program, fun input => ⟨?_,linear_scan _ _⟩⟩
    simp only [program,execute,List.any_cons, Bool.or_eq_true,List.mem_cons,
      exists_eq_or_imp]
    change (runTable table input = true ∨ execute programTail input = true) ↔ _
    rw [(hTable input).1,(hTail input).1]
    rfl

/-- Encoding an explicit bounded vector preserves the decision and yields
the same fixed-parameter bound in the ordinary binary length. -/
theorem union_recognizes_numbers {D : Type} [Fintype D] (plans : List (Plan D)) :
    ∃ program : Program D, ∀ (numbers : D → ℕ) (digits : ℕ),
      (∀ d, numbers d < 2^digits) →
      (execute program (encode digits numbers) = true ↔ ∃ plan ∈ plans, feasible plan numbers) ∧
      cost program (encode digits numbers) ≤ fixedBudget program * (digits+1) := by
  obtain ⟨program,hProgram⟩ := union_recognizes plans
  refine ⟨program, fun numbers digits hDigits => ?_⟩
  have h := hProgram (encode digits numbers)
  have hDecoded : decode (encode digits numbers) = numbers :=
    decode_encode digits numbers hDigits
  simpa only [hDecoded,encode_length] using h

end FlowPlanUnion
/-! Closure of finite affine plan lists under conjunction and existential
projection, preserving the same fixed binary runner. -/

namespace FlowPlanUnion

open scoped BigOperators
open FlowAffineDigits

variable {D : Type}

private theorem sum_equivFin {U : Type} [Fintype U] (f : U → ℤ)
    (e : U ≃ Fin (Fintype.card U)) : ∑ j, f (e.symm j) = ∑ i, f i :=
  Equiv.sum_comp e.symm f

/-- A matrix on named finite row and witness types can be used as a plan. -/
noncomputable def Plan.ofMatrix {R W : Type} [Fintype R] [Fintype W]
    (data : R → D → ℤ) (witness : R → W → ℤ) (constant : R → ℤ) : Plan D :=
  let row := Fintype.equivFin R
  let var := Fintype.equivFin W
  ⟨Fintype.card R, Fintype.card W,
    fun i => data (row.symm i), fun i j => witness (row.symm i) (var.symm j),
    fun i => constant (row.symm i)⟩

theorem Plan.matrix_feasible {R W : Type} [Fintype R] [Fintype W] [Fintype D]
    (data : R → D → ℤ) (witness : R → W → ℤ) (constant : R → ℤ) (values : D → ℕ) :
    feasible (Plan.ofMatrix data witness constant) values ↔
      ∃ x : W → ℕ, ∀ r, constant r + rowValue data values r + rowValue witness x r = 0 := by
  let row := Fintype.equivFin R
  let var := Fintype.equivFin W
  change (∃ y : Fin (Fintype.card W) → ℕ, ∀ i : Fin (Fintype.card R),
    constant (row.symm i) + rowValue data values (row.symm i) +
      (∑ j, witness (row.symm i) (var.symm j) * y j) = 0) ↔ _
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y ∘ var, fun i => ?_⟩
    have h := hy (row i)
    simp only [Equiv.symm_apply_apply] at h
    let term (j : W) := witness i j * y (var j)
    have hSum := sum_equivFin term var
    simp only [term,Equiv.apply_symm_apply] at hSum
    rw [hSum] at h
    exact h
  · rintro ⟨x,hx⟩
    refine ⟨x ∘ var.symm, fun i => ?_⟩
    exact (by
      simp only [Function.comp_apply]
      rw [sum_equivFin (fun j => witness (row.symm i) j * x j) var]
      exact hx (row.symm i))

noncomputable def Plan.conjoin (a b : Plan D) : Plan D :=
  .ofMatrix (Sum.elim a.data b.data)
    (Sum.elim
      (fun i => Sum.elim (a.auxiliary i) (fun _ => 0))
      (fun j => Sum.elim (fun _ => 0) (b.auxiliary j)))
    (Sum.elim a.affineOffset b.affineOffset)

theorem Plan.conjoin_exact [Fintype D] (a b : Plan D) (values : D → ℕ) :
    feasible (a.conjoin b) values ↔ feasible a values ∧ feasible b values := by
  unfold Plan.conjoin
  rw [Plan.matrix_feasible]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨⟨fun i => x (.inl i), fun r => ?_⟩, ⟨fun j => x (.inr j), fun r => ?_⟩⟩
    · have h := hx (.inl r)
      simpa [rowValue,Fintype.sum_sum_type] using h
    · have h := hx (.inr r)
      simpa [rowValue,Fintype.sum_sum_type] using h
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨Sum.elim x y, fun r => ?_⟩
    cases r with
    | inl i => simpa [rowValue,Fintype.sum_sum_type] using hx i
    | inr j => simpa [rowValue,Fintype.sum_sum_type] using hy j

variable {E : Type} [Fintype E]

noncomputable def Plan.hide (p : Plan (D ⊕ E)) : Plan D :=
  .ofMatrix (fun i d => p.data i (.inl d))
    (fun i => Sum.elim (p.auxiliary i) (fun e => p.data i (.inr e))) p.affineOffset

theorem Plan.hide_exact [Fintype D] (p : Plan (D ⊕ E)) (values : D → ℕ) :
    feasible p.hide values ↔ ∃ observations : E → ℕ, feasible p (Sum.elim values observations) := by
  unfold Plan.hide
  rw [Plan.matrix_feasible]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun e => x (.inr e),fun j => x (.inl j),fun r => ?_⟩
    have h := hx r
    simp [rowValue,Fintype.sum_sum_type] at h ⊢
    omega
  · rintro ⟨observations,aux,h⟩
    refine ⟨Sum.elim aux observations,fun r => ?_⟩
    have ha := h r
    simp [rowValue,Fintype.sum_sum_type] at ha ⊢
    omega

def Plan.selectData [DecidableEq D] (plan : Plan E) (pick : E → D) : Plan D :=
  ⟨plan.rows, plan.witnesses,
    fun r d => ∑ e, if pick e = d then plan.data r e else 0,
    plan.auxiliary,plan.affineOffset⟩

theorem Plan.select_exact [Fintype D] [DecidableEq D] (plan : Plan E) (pick : E → D)
    (values : D → ℕ) :
    feasible (plan.selectData pick) values ↔ feasible plan (values ∘ pick) := by
  have hRow (r : Fin plan.rows) :
      rowValue (plan.selectData pick).data values r =
        rowValue plan.data (values ∘ pick) r := by
    unfold rowValue Plan.selectData
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [ite_mul]
  change (∃ x : Fin plan.witnesses → ℕ, ∀ r : Fin plan.rows,
    plan.affineOffset r + rowValue (plan.selectData pick).data values r +
      rowValue plan.auxiliary x r = 0) ↔ feasible plan (values ∘ pick)
  simp only [hRow,feasible]

/-- Join terminal counts to other constraints, then existentially hide them.
A second phase can be joined by repeating this construction. -/
noncomputable def joinPlans [DecidableEq D] [DecidableEq E]
    (ties : List (Plan (D ⊕ E))) (sentences : List (Plan E)) : List (Plan D) :=
  ties.flatMap (fun tie => sentences.map (fun sentence =>
    (tie.conjoin (sentence.selectData Sum.inr)).hide))

theorem joinPlans_exact [Fintype D] [DecidableEq D] [DecidableEq E]
    (ties : List (Plan (D ⊕ E))) (sentences : List (Plan E)) (values : D → ℕ) :
    (∃ plan ∈ joinPlans ties sentences, feasible plan values) ↔
      ∃ observations : E → ℕ,
        (∃ tie ∈ ties, feasible tie (Sum.elim values observations)) ∧
        (∃ sentence ∈ sentences, feasible sentence observations) := by
  constructor
  · rintro ⟨plan,hPlan,hFeasible⟩
    obtain ⟨tie,hTie,hMem⟩ := List.mem_flatMap.mp hPlan
    obtain ⟨sentence,hSentence,rfl⟩ := List.mem_map.mp hMem
    obtain ⟨observations,hCombined⟩ := (Plan.hide_exact _ _).mp hFeasible
    obtain ⟨hTieFeasible,hSentenceFeasible⟩ := (Plan.conjoin_exact _ _ _).mp hCombined
    exact ⟨observations,⟨tie,hTie,hTieFeasible⟩,
      ⟨sentence,hSentence,(Plan.select_exact sentence (Sum.inr : E → D ⊕ E) (Sum.elim values observations)).mp hSentenceFeasible⟩⟩
  · rintro ⟨obs,⟨tie,hTie,hTieFeasible⟩,⟨sentence,hSentence,hSentenceFeasible⟩⟩
    let plan := (tie.conjoin (sentence.selectData Sum.inr)).hide
    refine ⟨plan,List.mem_flatMap.mpr ⟨tie,hTie,List.mem_map.mpr ⟨sentence,hSentence,rfl⟩⟩,?_⟩
    apply (Plan.hide_exact _ _).mpr
    refine ⟨obs,(Plan.conjoin_exact _ _ _).mpr ⟨hTieFeasible,?_⟩⟩
    exact (Plan.select_exact sentence (Sum.inr : E → D ⊕ E) (Sum.elim values obs)).mpr hSentenceFeasible

end FlowPlanUnion
/-! Compile ordered rooted parses to a parameter-only binary table family. -/

namespace FlowGrammarTable

open scoped BigOperators
open FlowRuleCountsAffine FlowGrammarMatchingBridge FlowPlanUnion FlowAffineDigits

variable {R N T : Type} [Fintype R] [DecidableEq R] [Fintype N] [DecidableEq N]
    [Fintype T] [DecidableEq T]

/-- The affine plan list depends only on the production grammar. -/
theorem rooted_parse_plans (g : GrammarShape R N T) :
    ∃ plans : List (Plan T), ∀ observations : T → ℕ,
      (∃ plan ∈ plans, feasible plan observations) ↔
      ∃ m : R → ℕ, rootedParse g m ∧
        ∀ a : T, (∑ r, (g.terminal r).count a * m r) = observations a := by
  classical
  let rows := Fintype.card (N ⊕ T)
  let count := Fintype.card R
  let rowIndex : (N ⊕ T) ≃ Fin rows := Fintype.equivFin _
  let ruleIndex : R ≃ Fin count := Fintype.equivFin _
  let compile (support : Finset R) : Plan T :=
    ⟨rows, count, fun i a => observedMatrix (rowIndex.symm i) a,
      fun i j => supportedMatrix g support (rowIndex.symm i) (ruleIndex.symm j),
      fun i => constantRow g support (rowIndex.symm i)⟩
  let candidates : Finset (Finset R) := Finset.univ.filter (connected g)
  let plans := candidates.toList.map compile
  have hPlan (support : Finset R) (values : T → ℕ) :
      feasible (compile support) values ↔
        ∃ x : R → ℕ, ∀ row, constantRow g support row +
          (∑ a, observedMatrix row a * values a) +
          (∑ r, supportedMatrix g support row r * x r) = 0 := by
    have hConvert (x : Fin count → ℕ) (row : N ⊕ T) :
        (∑ j : Fin count, supportedMatrix g support row (ruleIndex.symm j) * x j) =
        ∑ r, supportedMatrix g support row r * x (ruleIndex r) := by
      symm
      let term (j : Fin count) := supportedMatrix g support row (ruleIndex.symm j) * x j
      simpa only [term, Equiv.symm_apply_apply, Function.comp_apply] using (Equiv.sum_comp ruleIndex term)
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x ∘ ruleIndex, fun row => ?_⟩
      have h := hx (rowIndex row)
      change constantRow g support (rowIndex.symm (rowIndex row)) + _ + _ = 0 at h
      simpa [compile, rowValue, hConvert, Function.comp_def] using h
    · rintro ⟨x,hx⟩
      refine ⟨x ∘ ruleIndex.symm, fun i => ?_⟩
      have h := hx (rowIndex.symm i)
      simpa [compile, rowValue, hConvert, Function.comp_def] using h
  refine ⟨plans, fun observations => ?_⟩
  rw [rooted_observed_iff_systems]
  constructor
  · rintro ⟨plan,hp,hfeas⟩
    obtain ⟨support,hs,rfl⟩ := List.mem_map.mp hp
    exact ⟨support,by simpa [candidates] using hs,(hPlan _ _).mp hfeas⟩
  · rintro ⟨support,hs,hx⟩
    exact ⟨compile support,List.mem_map.mpr ⟨support,by simpa [candidates] using hs,rfl⟩,
      (hPlan _ _).mpr hx⟩

/-- One synchronous binary coordinate supplies the count of each terminal type. -/
theorem rooted_parses_recognized (g : GrammarShape R N T) :
    ∃ program : Program T, ∀ input : List (Bits T),
      (execute program input = true ↔
        ∃ m : R → ℕ, rootedParse g m ∧
          ∀ a : T, (∑ r, (g.terminal r).count a * m r) = decode input a) ∧
      cost program input ≤ fixedBudget program * (input.length+1) := by
  obtain ⟨plans,hPlans⟩ := rooted_parse_plans g
  obtain ⟨program,hProgram⟩ := union_recognizes plans
  exact ⟨program,fun input => ⟨(hProgram input).1.trans (hPlans (decode input)),(hProgram input).2⟩⟩

end FlowGrammarTable
/-! Exact end-to-end binary recognition of terminal counts of balanced
one-counter runs. -/

namespace FlowCounterProduction

open scoped BigOperators
open CounterGrammar FlowRuleCountsAffine FlowGrammarMatchingBridge ParentSwap
open FlowTableRuntime FlowPlanUnion FlowAffineDigits

variable {Q A : Type} [Fintype Q] [DecidableEq Q]
    [Fintype (Edge Q A)] [DecidableEq (Edge Q A)]
    {allowed : Edge Q A → Prop} [Fintype (Enabled allowed)] [DecidableEq (Enabled allowed)]
    {start final : Q}

local notation "G" => shape allowed start final

theorem trace_inventory_iff (observed : Edge Q A → ℕ) :
    (∃ w, Trace allowed 0 start 0 w final 0 ∧ ∀ arc, w.count arc = observed arc) ↔
    (∃ inventory : Enabled allowed → ℕ, rootedParse G inventory ∧
      ∀ arc, emits G inventory arc = observed arc) := by
  constructor
  · rintro ⟨word,tr,hCounts⟩
    have hParse : Grammar allowed false start word final := (grammar_exact allowed).mpr tr
    obtain ⟨inventory,hReach,hBalance,hEmits⟩ := grammar_inventory allowed start final hParse
    refine ⟨inventory,?_,fun arc => (hEmits arc).trans (hCounts arc)⟩
    exact (rooted_parse_iff G inventory).mpr
      ⟨hReach,fun n => hBalance n⟩
  · rintro ⟨inventory,⟨slots,parent,tags,_,parents,rooted⟩,hCount⟩
    let edgeTree : Matching (start := start) (final := final) inventory :=
      ⟨slots,parent,tags,parents,rooted⟩
    refine ⟨edgeTree.words none,?_,fun arc => (edgeTree.words_count arc).trans (hCount arc)⟩
    apply (grammar_exact allowed).mp
    exact edgeTree.words_parse none

theorem trace_parikh_plans :
    ∃ plans : List (Plan (Edge Q A)), ∀ obs : Edge Q A → ℕ,
      (∃ plan ∈ plans, feasible plan obs) ↔
      ∃ w, Trace allowed 0 start 0 w final 0 ∧ ∀ arc, w.count arc = obs arc := by
  obtain ⟨plans,hPlans⟩ := FlowGrammarTable.rooted_parse_plans G
  exact ⟨plans,fun obs => (hPlans obs).trans (trace_inventory_iff obs).symm⟩

/-- For each fixed finite one-counter graph, a finite family of fixed tables
decides exactly which given multiplicities occur on an accepting run. -/
theorem trace_parikh_recognized :
    ∃ program : Program (Edge Q A), ∀ input : List (Bits (Edge Q A)),
      (execute program input = true ↔
        ∃ w, Trace allowed 0 start 0 w final 0 ∧ ∀ arc, w.count arc = decode input arc) ∧
      cost program input ≤ fixedBudget program * (input.length+1) := by
  obtain ⟨tables,hTables⟩ := FlowGrammarTable.rooted_parses_recognized G
  refine ⟨tables,fun input => ⟨?_,(hTables input).2⟩⟩
  exact (hTables input).1.trans (trace_inventory_iff (decode input)).symm

end FlowCounterProduction
/-! Join the exact accepted counter languages to the scheduling equations. -/

namespace FlowCounterProduction

open CounterGrammar FlowPlanUnion FlowAffineDigits

variable {Q A D : Type} [Fintype Q] [DecidableEq Q]
    [Fintype (Edge Q A)] [DecidableEq (Edge Q A)] [Fintype D] [DecidableEq D]
    {allowed : Edge Q A → Prop} [Fintype (Enabled allowed)] [DecidableEq (Enabled allowed)]
    {start final : Q}

/-- Attach a counter phase to a list of affine join plans. Its edge counts are
hidden from the external data. Repeating this operation attaches another
phase while retaining a finite list of affine plans. -/
theorem trace_join_plans (ties : List (Plan (D ⊕ Edge Q A))) :
    ∃ plans : List (Plan D), ∀ values : D → ℕ,
      (∃ plan ∈ plans, feasible plan values) ↔
        ∃ w, Trace allowed 0 start 0 w final 0 ∧
          ∃ tie ∈ ties, feasible tie (Sum.elim values (fun arc => w.count arc)) := by
  obtain ⟨language,hLanguage⟩ := trace_parikh_plans (start := start) (final := final) (allowed := allowed)
  refine ⟨joinPlans ties language,fun values => ?_⟩
  rw [joinPlans_exact]
  constructor
  · rintro ⟨observations,hTie,hWords⟩
    obtain ⟨word,hTrace,hCounts⟩ := (hLanguage observations).mp hWords
    exact ⟨word,hTrace,by simpa only [funext hCounts] using hTie⟩
  · rintro ⟨word,hTrace,hTie⟩
    exact ⟨fun arc => word.count arc,hTie,(hLanguage _).mpr ⟨word,hTrace,fun _ => rfl⟩⟩

theorem trace_join_recognized (ties : List (Plan (D ⊕ Edge Q A))) :
    ∃ program : Program D, ∀ input : List (Bits D),
      (execute program input = true ↔
        ∃ w, Trace allowed 0 start 0 w final 0 ∧
          ∃ tie ∈ ties, feasible tie (Sum.elim (decode input) (fun arc => w.count arc))) ∧
      cost program input ≤ fixedBudget program * (input.length+1) := by
  obtain ⟨plans,hPlans⟩ := trace_join_plans (start := start) (final := final) (allowed := allowed) ties
  obtain ⟨program,hProgram⟩ := union_recognizes plans
  exact ⟨program,fun input => ⟨(hProgram input).1.trans (hPlans (decode input)),(hProgram input).2⟩⟩

end FlowCounterProduction
/-! The concrete low-only and high-middle scheduling equations. -/

namespace FlowPhaseRows

open scoped BigOperators
open FlowPlanUnion FlowAffineDigits FlowBoundaryTallies FlowEmissionCounts

abbrev Data (J : Type) := Unit ⊕ J

def dataTag {J : Type} : Data J → (Option J ⊕ Marker)
  | .inl _ => .inr .slack
  | .inr j => .inl (some j)

def coordTag {J : Type} (i : Fin 2) : Option J ⊕ Marker :=
  if i = 0 then .inr .first else .inr .second

variable {J E F : Type} [Fintype J] [DecidableEq J]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

abbrev Emitter (U J : Type) := U → Option (Option J ⊕ Marker)

def visible {U : Type} [DecidableEq U] (emit : Emitter U J)
    (word : List U) (marker : Option J ⊕ Marker) : ℕ :=
  @List.count _ (instBEqOfDecidableEq : BEq (Option J ⊕ Marker)) marker (word.filterMap emit)

def inventory {U : Type} [DecidableEq U] (word : List U) : U → ℕ :=
  fun e => word.count e

def countCoeff {U : Type} (emit : Emitter U J) (tag : Option J ⊕ Marker) (arc : U) : ℤ :=
  (coefficient emit tag arc : ℤ)

theorem matrix_emits {U : Type} [Fintype U] [DecidableEq U]
    (emit : Emitter U J) (tag : Option J ⊕ Marker) (word : List U) :
    ∑ arc, countCoeff emit tag arc * (inventory word arc : ℤ) = visible emit word tag := by
  unfold countCoeff inventory visible
  exact_mod_cast (tally_linear emit tag word).symm

def readColumn (row col : Data J) : ℤ := if col = row then -1 else 0

theorem readColumn_sum (d : Data J) (input : Data J → ℕ) :
    ∑ j, readColumn d j * (input j : ℤ) = -(input d : ℤ) := by
  simp [readColumn,ite_mul]

theorem split_dot {U V : Type} [Fintype U] [Fintype V]
    (left : U → ℤ) (right : V → ℤ) (x : U → ℕ) (y : V → ℕ) :
    (∑ i : U ⊕ V, Sum.elim left right i * ((Sum.elim x y i : ℕ) : ℤ)) =
      (∑ i, left i * (x i : ℤ)) + (∑ i, right i * (y i : ℤ)) := by
  exact Fintype.sum_sum_type _

theorem witness_dot (delta : Option J → Fin 2 → ℤ) (mid : Option J → ℕ) (i : Fin 2) :
    (∑ a, delta a i * (mid a : ℤ)) = ∑ a, (mid a : ℤ) * delta a i := by
  apply Finset.sum_congr rfl
  intro a _
  ring

noncomputable def lowPlan (emit : Emitter E J) : Plan (Data J ⊕ E) :=
  .ofMatrix
    (fun d => Sum.elim (readColumn d) (countCoeff emit (dataTag d)))
    (fun (_ : Data J) (_ : Fin 0) => 0) (fun _ => 0)

theorem lowPlan_exact (emit : Emitter E J) (input : Data J → ℕ) (word : List E) :
    feasible (lowPlan emit) (Sum.elim input (inventory word)) ↔
      ∀ d, visible emit word (dataTag d) = input d := by
  unfold lowPlan
  rw [Plan.matrix_feasible]
  simp only [rowValue,split_dot,readColumn_sum,matrix_emits,Finset.univ_eq_empty,
    Finset.sum_empty,zero_add,add_zero]
  constructor
  · rintro ⟨_,h⟩ d
    have e := h d
    omega
  · intro h
    refine ⟨Fin.elim0,fun d => ?_⟩
    have e := h d
    omega

def bulkCount (key : Data J) (a : Option J) : ℤ :=
  match key with
  | .inl _ => 0
  | .inr j => if a = some j then 1 else 0

theorem bulkCount_sum (key : Data J) (mid : Option J → ℕ) :
    ∑ a, bulkCount key a * (mid a : ℤ) =
      match key with | .inl _ => 0 | .inr j => (mid (some j) : ℤ) := by
  cases key <;> simp [bulkCount,ite_mul]

abbrev JoinedData (J E F : Type) := (Data J ⊕ E) ⊕ F
abbrev JoinedRow (J : Type) := Data J ⊕ Fin 2

def suffixCount (key : Data J) (emit : Emitter F J) (arc : F) : ℤ :=
  match key with
  | .inl _ => 0
  | .inr j => countCoeff emit (.inl (some j)) arc

noncomputable def middlePlan (front : Emitter E J) (back : Emitter F J)
    (delta : Option J → Fin 2 → ℤ) : Plan (JoinedData J E F) :=
  .ofMatrix
    (fun row => match row with
      | .inl d => Sum.elim (Sum.elim (readColumn d) (countCoeff front (dataTag d)))
          (suffixCount d back)
      | .inr i => Sum.elim (Sum.elim (fun _ => 0) (countCoeff front (coordTag i)))
          (fun f => -countCoeff back (coordTag i) f))
    (fun row => match row with
      | .inl d => bulkCount d
      | .inr i => fun a => delta a i)
    (fun _ : JoinedRow J => 0)

theorem middlePlan_exact (front : Emitter E J) (back : Emitter F J)
    (delta : Option J → Fin 2 → ℤ) (input : Data J → ℕ)
    (w : List E) (v : List F) :
    feasible (middlePlan front back delta)
      (Sum.elim (Sum.elim input (inventory w)) (inventory v)) ↔
    ∃ mid : Option J → ℕ,
      visible front w (.inr .slack) = input (.inl ()) ∧
      (∀ j, visible front w (.inl (some j)) + mid (some j) +
        visible back v (.inl (some j)) = input (.inr j)) ∧
      (∀ i : Fin 2, (visible back v (coordTag i) : ℤ) =
        (visible front w (coordTag i) : ℤ) + ∑ a, (mid a : ℤ) * delta a i) := by
  unfold middlePlan
  rw [Plan.matrix_feasible]
  apply exists_congr
  intro mid
  have hNeg (i : Fin 2) :
      (∑ f, -countCoeff back (coordTag i) f * (inventory v f : ℤ)) =
        -(visible back v (coordTag i) : ℤ) := by
    simp only [neg_mul, Finset.sum_neg_distrib, matrix_emits]
  constructor
  · intro h
    have hSlack := h (.inl (.inl ()))
    simp only [rowValue,split_dot,readColumn_sum,matrix_emits,bulkCount_sum,
      suffixCount,dataTag,zero_mul,Finset.sum_const_zero,zero_add,add_zero] at hSlack
    refine ⟨by omega,fun j => ?_,fun i => ?_⟩
    · have e := h (.inl (.inr j))
      simp only [rowValue,split_dot,readColumn_sum,matrix_emits,bulkCount_sum,
        suffixCount,dataTag,zero_add] at e
      omega
    · have e := h (.inr i)
      simp only [rowValue,split_dot,matrix_emits,hNeg,witness_dot,zero_mul,
        Finset.sum_const_zero,zero_add] at e
      omega
  · rintro ⟨hSlack,hJob,hNet⟩ row
    rcases row with (d|i)
    · rcases d with (u|j)
      · cases u
        change visible front w (.inr .slack) = input (.inl PUnit.unit) at hSlack
        simp only [rowValue,split_dot,readColumn_sum,matrix_emits,bulkCount_sum,
          suffixCount,dataTag,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
        omega
      · have e := hJob j
        simp only [rowValue,split_dot,readColumn_sum,matrix_emits,bulkCount_sum,
          suffixCount,dataTag,zero_add]
        omega
    · have e := hNet i
      simp only [rowValue,split_dot,matrix_emits,hNeg,witness_dot,zero_mul,
        Finset.sum_const_zero,zero_add]
      omega

def finalWitness (row : JoinedRow J) (delta : Option J → Fin 2 → ℤ) :
    (Option J ⊕ Fin 2) → ℤ :=
  match row with
  | .inl d => Sum.elim (bulkCount d) (fun _ => 0)
  | .inr i => Sum.elim (fun a => delta a i) (fun j => if j=i then -1 else 0)

noncomputable def endHighPlan (emit : Emitter E J)
    (delta : Option J → Fin 2 → ℤ) (H : ℤ) : Plan (Data J ⊕ E) :=
  .ofMatrix
    (fun row => match row with
      | .inl d => Sum.elim (readColumn d) (countCoeff emit (dataTag d))
      | .inr i => Sum.elim (fun _ => 0) (countCoeff emit (coordTag i)))
    (fun row => finalWitness row delta)
    (fun row => match row with | .inl _ => 0 | .inr _ => -H)

theorem endHighPlan_exact (emit : Emitter E J)
    (delta : Option J → Fin 2 → ℤ) (H : ℤ) (input : Data J → ℕ) (word : List E) :
    feasible (endHighPlan emit delta H) (Sum.elim input (inventory word)) ↔
    ∃ mid : Option J → ℕ,
      visible emit word (.inr .slack) = input (.inl ()) ∧
      (∀ j, visible emit word (.inl (some j)) + mid (some j) = input (.inr j)) ∧
      (∀ i : Fin 2, H ≤ (visible emit word (coordTag i) : ℤ) +
        ∑ a, (mid a : ℤ) * delta a i) := by
  unfold endHighPlan
  rw [Plan.matrix_feasible]
  have hOffset (i : Fin 2) (offset : Fin 2 → ℕ) :
      (∑ j, (if j=i then (-1:ℤ) else 0) * (offset j : ℤ)) = -(offset i : ℤ) := by
    simp [ite_mul]
  constructor
  · rintro ⟨x,h⟩
    let mid (a : Option J) := x (.inl a)
    let offsets (i : Fin 2) := x (.inr i)
    have view : x = Sum.elim mid offsets := by
      funext a
      cases a <;> rfl
    rw [view] at h
    have hSlack := h (.inl (.inl ()))
    simp only [rowValue,split_dot,readColumn_sum,matrix_emits,bulkCount_sum,
      dataTag,finalWitness,zero_mul,Finset.sum_const_zero,zero_add,add_zero] at hSlack
    refine ⟨mid,by omega,fun j => ?_,fun i => ?_⟩
    · have e := h (.inl (.inr j))
      simp only [rowValue,split_dot,readColumn_sum,matrix_emits,bulkCount_sum,
        dataTag,finalWitness,zero_mul,Finset.sum_const_zero,zero_add,add_zero] at e
      omega
    · have e := h (.inr i)
      simp only [rowValue,split_dot,matrix_emits,finalWitness,witness_dot,hOffset,zero_mul,
        Finset.sum_const_zero,zero_add] at e
      omega
  · rintro ⟨mid,hSlack,hJob,hNet⟩
    let offsets (i : Fin 2) := ((visible emit word (coordTag i) : ℤ) +
      (∑ a, (mid a : ℤ) * delta a i) - H).toNat
    have offsets_cast (i : Fin 2) : (offsets i : ℤ) =
        (visible emit word (coordTag i) : ℤ) +
        (∑ a, (mid a : ℤ) * delta a i) - H :=
      Int.toNat_of_nonneg (by have e := hNet i; omega)
    refine ⟨Sum.elim mid offsets,?_⟩
    rintro (d|i)
    · rcases d with (u|j)
      · cases u
        change visible emit word (.inr .slack) = input (.inl PUnit.unit) at hSlack
        simp only [rowValue,split_dot,readColumn_sum,matrix_emits,bulkCount_sum,
          dataTag,finalWitness,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
        omega
      · have e := hJob j
        simp only [rowValue,split_dot,readColumn_sum,matrix_emits,bulkCount_sum,
          dataTag,finalWitness,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
        omega
    · have e := offsets_cast i
      simp only [rowValue,split_dot,matrix_emits,finalWitness,witness_dot,hOffset,zero_mul,
        Finset.sum_const_zero,zero_add]
      omega

end FlowPhaseRows
/-! Combine all three scheduling cases. The phase graphs are the only
remaining instance-dependent inputs to this theorem. -/

namespace FlowScheduleRunner

open scoped BigOperators
open CounterGrammar FlowPlanUnion FlowAffineDigits FlowPhaseRows FlowCounterProduction

variable {J Q A QE AE QF AF : Type}

structure Phase (J Q A : Type) where
  allow : Edge Q A → Prop
  initial : Q
  final : Q
  emits : Emitter (Edge Q A) J

def Phase.accepts (phase : Phase J Q A) (word : List (Edge Q A)) : Prop :=
  Trace phase.allow 0 phase.initial 0 word phase.final 0

private noncomputable instance [Finite Q] [Finite A] : Fintype (Edge Q A) := Fintype.ofFinite _
private noncomputable instance : DecidableEq (Edge Q A) := Classical.decEq _
private noncomputable instance [Finite Q] [Finite A] (phase : Phase J Q A) :
    Fintype (Enabled phase.allow) := Fintype.ofFinite _
private noncomputable instance (phase : Phase J Q A) : DecidableEq (Enabled phase.allow) :=
  Classical.decEq _

variable [Fintype J] [DecidableEq J]

def lowCase (phase : Phase J Q A) (input : Data J → ℕ) : Prop :=
  ∃ word, phase.accepts word ∧
    ∀ d, visible phase.emits word (dataTag d) = input d

def terminalHighCase (enter : Phase J Q A) (delta : Option J → Fin 2 → ℤ)
    (H : ℤ) (input : Data J → ℕ) : Prop :=
  ∃ word, enter.accepts word ∧ ∃ mid : Option J → ℕ,
    visible enter.emits word (.inr .slack) = input (.inl ()) ∧
    (∀ j, visible enter.emits word (.inl (some j)) + mid (some j) = input (.inr j)) ∧
    (∀ i : Fin 2, H ≤ (visible enter.emits word (coordTag i) : ℤ) +
      ∑ a, (mid a : ℤ) * delta a i)

def middleCase (enter : Phase J QE AE) (leave : Phase J QF AF) (delta : Option J → Fin 2 → ℤ)
    (input : Data J → ℕ) : Prop :=
  ∃ w v, enter.accepts w ∧ leave.accepts v ∧ ∃ mid : Option J → ℕ,
    visible enter.emits w (.inr .slack) = input (.inl ()) ∧
    (∀ j, visible enter.emits w (.inl (some j)) + mid (some j) +
      visible leave.emits v (.inl (some j)) = input (.inr j)) ∧
    (∀ i : Fin 2, (visible leave.emits v (coordTag i) : ℤ) =
      (visible enter.emits w (coordTag i) : ℤ) + ∑ a, (mid a : ℤ) * delta a i)

def threeCases (low : Phase J Q A) (enter : Phase J QE AE) (leave : Phase J QF AF) (delta : Option J → Fin 2 → ℤ)
    (H : ℤ) (input : Data J → ℕ) : Prop :=
  lowCase low input ∨ terminalHighCase enter delta H input ∨ middleCase enter leave delta input

/-- The actual affine scheduling join is handled by fixed binary tables
when supplied with the three finite counter phase graphs. -/
theorem phase_runner [Fintype Q] [DecidableEq Q] [Finite A]
    [Fintype QE] [DecidableEq QE] [Finite AE] [Fintype QF] [DecidableEq QF] [Finite AF]
    (low : Phase J Q A) (enter : Phase J QE AE) (leave : Phase J QF AF) (delta : Option J → Fin 2 → ℤ) (H : ℤ) :
    ∃ program : Program (Data J), ∀ input : List (Bits (Data J)),
      (execute program input = true ↔ threeCases low enter leave delta H (decode input)) ∧
      cost program input ≤ fixedBudget program * (input.length+1) := by
  have attach {D S L : Type} [Fintype D] [DecidableEq D]
      [Fintype S] [DecidableEq S] [Finite L]
      (phase : Phase J S L) (ties : List (Plan (D ⊕ Edge S L))) :
      ∃ plans : List (Plan D), ∀ data : D → ℕ,
        (∃ plan ∈ plans, feasible plan data) ↔
          ∃ w, phase.accepts w ∧ ∃ tie ∈ ties, feasible tie (Sum.elim data (inventory w)) :=
    trace_join_plans (start := phase.initial) (final := phase.final) (allowed := phase.allow) ties
  obtain ⟨lowPlans,hLow⟩ := attach low [lowPlan low.emits]
  obtain ⟨endPlans,hEnd⟩ := attach enter [endHighPlan enter.emits delta H]
  obtain ⟨afterLeave,hAfter⟩ := attach leave [middlePlan enter.emits leave.emits delta]
  obtain ⟨bothPlans,hBoth⟩ := attach enter afterLeave
  obtain ⟨program,hProgram⟩ := union_recognizes (lowPlans ++ endPlans ++ bothPlans)
  refine ⟨program,fun input => ⟨?_,(hProgram input).2⟩⟩
  rw [(hProgram input).1]
  have hA : (∃ plan ∈ lowPlans, feasible plan (decode input)) ↔ lowCase low (decode input) := by
    rw [hLow]
    simp only [List.mem_singleton, exists_eq_left, lowPlan_exact, lowCase]
  have hB : (∃ plan ∈ endPlans, feasible plan (decode input)) ↔ terminalHighCase enter delta H (decode input) := by
    rw [hEnd]
    simp only [List.mem_singleton, exists_eq_left, endHighPlan_exact, terminalHighCase]
  have hC : (∃ plan ∈ bothPlans, feasible plan (decode input)) ↔ middleCase enter leave delta (decode input) := by
    rw [hBoth]
    simp_rw [hAfter]
    simp only [List.mem_singleton,exists_eq_left,middlePlan_exact,middleCase]
    constructor
    · rintro ⟨w,hw,v,hv,hm⟩
      exact ⟨w,v,hw,hv,hm⟩
    · rintro ⟨w,v,hw,hv,hm⟩
      exact ⟨w,hw,v,hv,hm⟩
  simp only [List.mem_append,or_and_right,exists_or,hA,hB,hC,threeCases,or_assoc]

end FlowScheduleRunner
/-! Read the exact scheduling observations from an emitted macro word. -/

namespace FlowScheduleRunner

open CounterGrammar FlowMacroExpansion FlowStripCompiler FlowPhaseRows FlowBoundaryTallies

variable {J : Type} [DecidableEq J]

def macroPhase {I Q : Type} (program : I → Macro Q (Option J ⊕ Marker))
    (s t : Q) : Phase J (FlowMacroExpansion.State program) (Option (Option J ⊕ Marker)) :=
  ⟨Expanded program,.inl s,.inl t,Edge.label⟩

theorem projected_accepts {I Q : Type} {program : I → Macro Q (Option J ⊕ Marker)}
    {s t : Q} {word : List (FlowMacroExpansion.Arc program)}
    (h : (macroPhase program s t).accepts word) :
    MacroRun program s 0 (projected program word) t 0 :=
  macro_run_complete program h

theorem lift_macro_accepts {I Q : Type} {program : I → Macro Q (Option J ⊕ Marker)}
    {s t : Q} {word : List (Option J ⊕ Marker)} (h : MacroRun program s 0 word t 0) :
    ∃ native, (macroPhase program s t).accepts native ∧ projected program native = word :=
  macro_run_sound program h

theorem any_count {T : Type} [DecidableEq T] [BEq T] [LawfulBEq T]
    (word : List T) (token : T) :
    @List.count T instBEqOfDecidableEq token word = word.count token := by
  change List.countP (fun a => @BEq.beq T instBEqOfDecidableEq a token) word =
    List.countP (fun a => a == token) word
  congr 1
  funext a
  apply Bool.eq_iff_iff.mpr
  exact (@beq_iff_eq T instBEqOfDecidableEq inferInstance a token).trans (beq_iff_eq.symm)

theorem visible_on_macro {I Q : Type} {program : I → Macro Q (Option J ⊕ Marker)}
    {s t : Q} (word : List (FlowMacroExpansion.Arc program)) (tag : Option J ⊕ Marker) :
    visible (macroPhase program s t).emits word tag = (projected program word).count tag := by
  unfold visible macroPhase
  exact any_count _ _

theorem data_tallies (s : ℕ) (moves : List (Option J)) :
    (∀ d : Data J,
      (List.replicate s (Sum.inr Marker.slack : Option J ⊕ Marker) ++ moves.map Sum.inl).count (dataTag d) =
      match d with | .inl _ => s | .inr j => moves.count (some j)) := by
  intro d
  have h := FlowBoundaryTallies.exact_counts s moves 0 0
  cases d with
  | inl _ => simpa [FlowBoundaryTallies.phase,FlowBoundaryTallies.inputs,FlowBoundaryTallies.jobs,
      FlowBoundaryTallies.endpoint,dataTag] using h.2.1
  | inr j => simpa [FlowBoundaryTallies.phase,FlowBoundaryTallies.inputs,FlowBoundaryTallies.jobs,
      FlowBoundaryTallies.endpoint,dataTag] using h.1 (some j)

theorem port_tallies (s : ℕ) (moves : List (Option J)) (side : Bool) (point : ℤ × ℤ) :
    let word := List.replicate s (Sum.inr Marker.slack : Option J ⊕ Marker) ++ (moves.map Sum.inl ++ endpointWord side point)
    (∀ j : J, word.count (.inl (some j)) = moves.count (some j)) ∧
      word.count (.inr .slack) = s ∧
      word.count (.inr .first) = point.1.toNat ∧ word.count (.inr .second) = point.2.toNat := by
  have h := FlowBoundaryTallies.exact_counts s moves point.1.toNat point.2.toNat
  have observed :
      (∀ j : J, (FlowBoundaryTallies.phase s moves point.1.toNat point.2.toNat).count (.inl (some j)) =
          moves.count (some j)) ∧
      (FlowBoundaryTallies.phase s moves point.1.toNat point.2.toNat).count (.inr .slack) = s ∧
      (FlowBoundaryTallies.phase s moves point.1.toNat point.2.toNat).count (.inr .first) =
          point.1.toNat ∧
      (FlowBoundaryTallies.phase s moves point.1.toNat point.2.toNat).count (.inr .second) =
          point.2.toNat := ⟨fun j => h.1 (some j),h.2⟩
  cases side <;> simpa [FlowBoundaryTallies.phase,FlowBoundaryTallies.inputs,FlowBoundaryTallies.jobs,
    FlowBoundaryTallies.endpoint,endpointWord,List.count_append,Nat.add_assoc,Nat.add_comm,
    Nat.add_left_comm] using observed

end FlowScheduleRunner
/-! Identify the accepted phase observations with the guarded path plans. -/

namespace FlowScheduleRunner

open scoped BigOperators
open CounterGrammar FlowMacroExpansion FlowStripCompiler FlowPhaseRows FlowBoundaryTallies
open FlowPlanUnion FlowAffineDigits

variable {J : Type} [Fintype J] [DecidableEq J]

def coord (point : ℤ × ℤ) (i : Fin 2) : ℤ :=
  if i = 0 then point.1 else point.2

def stock0 (values : Data J → ℕ) : ℤ × ℤ := (0,(values (.inl ()) : ℤ))

def deltaCoord (g : Parameters (Option J)) (a : Option J) (i : Fin 2) : ℤ :=
  coord (g.delta a) i

def lowPlanPath (g : Parameters (Option J)) (values : Data J → ℕ) : Prop :=
  ∃ w p, g.low (values (.inl ())) w p ∧ ∀ j, w.count (some j) = values (.inr j)

def otherPlanPath (g : Parameters (Option J)) (values : Data J → ℕ) : Prop :=
  ∃ (w v : List (Option J)) (entry leave finish : ℤ × ℤ) (mid : Option J → ℕ),
    g.first (stock0 values) w entry ∧
    GuardedPath.Last (realStep g.need g.delta) (isHigh g.H) leave v finish ∧
    (∀ i, coord leave i = coord entry i + ∑ a, (mid a : ℤ) * deltaCoord g a i) ∧
    ∀ j, w.count (some j) + mid (some j) + v.count (some j) = values (.inr j)

def lowCounter (g : Parameters (Option J)) := macroPhase (lowNative g) initialPhase finalPhase
def entryCounter (g : Parameters (Option J)) := macroPhase (entryNative g) initialPhase finalPhase
def suffixCounter (g : Parameters (Option J)) := macroPhase (suffixNative g) initialPhase finalPhase

theorem low_counter_iff (g : Parameters (Option J)) (values : Data J → ℕ) :
    lowCase (lowCounter g) values ↔ lowPlanPath g values := by
  constructor
  · rintro ⟨trace,hTrace,hData⟩
    obtain ⟨s,w,t,hPath,hWord⟩ :=
      (low_native_exact g _).mp (projected_accepts hTrace)
    have hDataMatch (d : Data J) :
        values d = match d with | .inl _ => s | .inr j => w.count (some j) := by
      rw [← hData d,lowCounter,visible_on_macro,hWord]
      exact data_tallies s w d
    have hSlack := hDataMatch (.inl ())
    change values (.inl ()) = s at hSlack
    refine ⟨w,t, hSlack.symm ▸ hPath,?_⟩
    exact fun j => (hDataMatch (.inr j)).symm
  · rintro ⟨w,t,hPath,hCounts⟩
    let s := values (.inl ())
    obtain ⟨trace,hTrace,hWord⟩ := lift_macro_accepts
      ((low_native_exact g _).mpr ⟨s,w,t,hPath,rfl⟩)
    refine ⟨trace,hTrace,fun d => ?_⟩
    rw [lowCounter,visible_on_macro,hWord,data_tallies]
    rcases d with (u|j)
    · cases u
      rfl
    · exact hCounts j

theorem port_data_for {I Q : Type} {macrograph : I → Macro Q (Option J ⊕ Marker)}
    {s t : Q} (word : List (FlowMacroExpansion.Arc macrograph))
    (slack : ℕ) (moves : List (Option J)) (side : Bool) (point : ℤ × ℤ)
    (hPoint : nonnegative point)
    (hWord : projected macrograph word =
      List.replicate slack (.inr .slack) ++ (moves.map Sum.inl ++ endpointWord side point)) :
    let phase := macroPhase macrograph s t
    (∀ j, visible phase.emits word (.inl (some j)) = moves.count (some j)) ∧
      visible phase.emits word (.inr .slack) = slack ∧
      ∀ i, (visible phase.emits word (coordTag i) : ℤ) = coord point i := by
  dsimp only
  have h := port_tallies slack moves side point
  simp only [visible_on_macro,hWord]
  refine ⟨h.1,h.2.1,?_⟩
  intro i
  fin_cases i
  · change (List.count (Sum.inr Marker.first : Option J ⊕ Marker) _ : ℤ) = point.1
    rw [h.2.2.1,Int.toNat_of_nonneg hPoint.1]
  · change (List.count (Sum.inr Marker.second : Option J ⊕ Marker) _ : ℤ) = point.2
    rw [h.2.2.2,Int.toNat_of_nonneg hPoint.2]

private theorem first_target_nonnegative (g : Parameters (Option J))
    {s point : ℤ × ℤ} {w : List (Option J)} (path : g.first s w point) : nonnegative point := by
  have upper := GuardedPath.First.finalHigh _ _ path
  exact ⟨by have h := upper.1; omega,by have h := upper.2; omega⟩

theorem entry_summary_sound (g : Parameters (Option J))
    (w : List (FlowMacroExpansion.Arc (entryNative g))) (accept : (entryCounter g).accepts w) :
    ∃ (slack : ℕ) (moves : List (Option J)) (point : ℤ × ℤ), g.first (0,(slack : ℤ)) moves point ∧
      (∀ j, visible (entryCounter g).emits w (.inl (some j)) = moves.count (some j)) ∧
      visible (entryCounter g).emits w (.inr .slack) = slack ∧
      ∀ i, (visible (entryCounter g).emits w (coordTag i) : ℤ) = coord point i := by
  obtain ⟨slack,moves,point,side,hPath,hWord⟩ :=
    entry_native_sound g _ (projected_accepts accept)
  exact ⟨slack,moves,point,hPath,
    port_data_for w slack moves side point (first_target_nonnegative g hPath) hWord⟩

theorem entry_summary_complete (g : Parameters (Option J)) (slack : ℕ)
    (moves : List (Option J)) (point : ℤ × ℤ) (path : g.first (0,(slack : ℤ)) moves point) :
    ∃ w, (entryCounter g).accepts w ∧
      (∀ j, visible (entryCounter g).emits w (.inl (some j)) = moves.count (some j)) ∧
      visible (entryCounter g).emits w (.inr .slack) = slack ∧
      ∀ i, (visible (entryCounter g).emits w (coordTag i) : ℤ) = coord point i := by
  obtain ⟨side,hPath⟩ := entry_native_complete g slack moves point path
  obtain ⟨w,hTrace,hWord⟩ := lift_macro_accepts hPath
  exact ⟨w,hTrace,port_data_for w slack moves side point (first_target_nonnegative g path) hWord⟩

theorem suffix_summary_sound (g : Parameters (Option J))
    (w : List (FlowMacroExpansion.Arc (suffixNative g))) (accept : (suffixCounter g).accepts w) :
    ∃ start : BoundaryEncoding.Code, ∃ (_hStart : BoundaryEncoding.valid g.H start) (moves : List (Option J)) (point : ℤ × ℤ),
      g.first (BoundaryEncoding.decode g.H start) moves point ∧
      (∀ j, visible (suffixCounter g).emits w (.inl (some j)) = moves.count (some j)) ∧
      ∀ i, (visible (suffixCounter g).emits w (coordTag i) : ℤ) = coord point i := by
  obtain ⟨start,moves,point,side,hPath,hWord⟩ :=
    suffix_native_sound g _ (projected_accepts accept)
  have hWord' : projected (suffixNative g) w =
      List.replicate 0 (.inr .slack) ++ (moves.map Sum.inl ++ endpointWord side point) := hWord
  have hTall := port_data_for (s := initialPhase) (t := finalPhase)
    w 0 moves side point (first_target_nonnegative g hPath) hWord'
  exact ⟨start.val,start.property,moves,point,hPath,hTall.1,hTall.2.2⟩

theorem suffix_summary_complete (g : Parameters (Option J)) (start : Register g.H)
    (moves : List (Option J)) (point : ℤ × ℤ)
    (path : g.first (BoundaryEncoding.decode g.H start) moves point) :
    ∃ w, (suffixCounter g).accepts w ∧
      (∀ j, visible (suffixCounter g).emits w (.inl (some j)) = moves.count (some j)) ∧
      ∀ i, (visible (suffixCounter g).emits w (coordTag i) : ℤ) = coord point i := by
  obtain ⟨side,hPath⟩ := suffix_native_complete g start moves point path
  obtain ⟨w,hTrace,hWord⟩ := lift_macro_accepts hPath
  have hWord' : projected (suffixNative g) w =
    List.replicate 0 (.inr .slack) ++ (moves.map Sum.inl ++ endpointWord side point) := hWord
  have hTall := port_data_for (s := initialPhase) (t := finalPhase)
    w 0 moves side point (first_target_nonnegative g path) hWord'
  exact ⟨w,hTrace,hTall.1,hTall.2.2⟩

private theorem coord_pair (f : Fin 2 → ℤ) (i : Fin 2) :
    coord (f 0,f 1) i = f i := by fin_cases i <;> rfl

private theorem coords_high {H : ℤ} {pt : ℤ × ℤ} :
    (∀ i : Fin 2, H ≤ coord pt i) ↔ isHigh H pt := by
  constructor
  · intro h
    exact ⟨h 0,h 1⟩
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2

private theorem low_at_end {Q S : Type} {move : Q → S → Q → Prop} {high : Q → Prop}
    {s t : Q} {w : List S} (path : GuardedPath.Low move high s w t) : ¬ high t := by
  induction path with
  | nil h => exact h
  | cons _ _ _ ih => exact ih

theorem native_cases_exact (g : Parameters (Option J))
    (hNeed : ∀ a, 0 ≤ (g.need a).1 ∧ 0 ≤ (g.need a).2)
    (hRev : ∀ a, (reverseNeed g a).1 ≤ g.H ∧ (reverseNeed g a).2 ≤ g.H)
    (values : Data J → ℕ) :
    threeCases (lowCounter g) (entryCounter g) (suffixCounter (g.reverse hNeed hRev))
      (deltaCoord g) g.H values ↔ lowPlanPath g values ∨ otherPlanPath g values := by
  constructor
  · intro h
    rcases h with low | endHigh | interior
    · exact .inl ((low_counter_iff g values).mp low)
    · obtain ⟨word,accept,mid,slack,counts,net⟩ := endHigh
      obtain ⟨s,front,point,hPath,hCounts,hSlack,hCoord⟩ := entry_summary_sound g word accept
      have hS : s = values (.inl ()) := hSlack.symm.trans slack
      rw [hS] at hPath
      let v (i : Fin 2) := coord point i + ∑ a, (mid a : ℤ) * deltaCoord g a i
      let last := (v 0,v 1)
      have hNet (i : Fin 2) : coord last i = v i := coord_pair v i
      have hHigh : isHigh g.H last := by
        apply coords_high.mp
        intro i
        rw [hNet]
        dsimp [v]
        simpa only [hCoord] using net i
      apply Or.inr
      refine ⟨front,[],point,last,last,mid,hPath,.nil hHigh,hNet,?_⟩
      intro j
      simpa only [hCounts,List.count_nil,add_zero] using counts j
    · obtain ⟨w,v,hW,hV,mid,hSlack,hJobs,hEq⟩ := interior
      obtain ⟨s,front,first,hPath,hCountFront,hs,coFront⟩ := entry_summary_sound g w hW
      obtain ⟨start,hStart,back,last,hBack,hCountBack,coBack⟩ :=
        suffix_summary_sound (g.reverse hNeed hRev) v hV
      have hS : s = values (.inl ()) := hs.symm.trans hSlack
      rw [hS] at hPath
      let out := BoundaryEncoding.decode g.H start
      have hLast : GuardedPath.Last (realStep g.need g.delta) (isHigh g.H) last back.reverse out := by
        apply (reverse_first_iff g hNeed hRev last out back.reverse).mp
        change (g.reverse hNeed hRev).first out back last at hBack
        simpa only [List.reverse_reverse] using hBack
      apply Or.inr
      refine ⟨front,back.reverse,first,last,out,mid,hPath,hLast,?_,?_⟩
      · intro i
        simpa only [coFront,coBack] using hEq i
      · intro j
        simpa only [hCountFront,hCountBack,List.count_reverse] using hJobs j
  · rintro (low|other)
    · exact .inl ((low_counter_iff g values).mpr low)
    · obtain ⟨front,back,entry,leave,finish,mid,hFront,hLast,net,jobs⟩ := other
      obtain ⟨w,hw,hCounts,hSlack,hCoords⟩ :=
        entry_summary_complete g (values (.inl ())) front entry hFront
      have finale := hLast
      cases hLast with
      | nil hHigh =>
        apply Or.inr
        apply Or.inl
        refine ⟨w,hw,mid,hSlack,?_,?_⟩
        · intro j
          simpa only [hCounts,List.count_nil,add_zero] using jobs j
        · intro i
          have hI := coords_high.mpr hHigh i
          rw [net i] at hI
          simpa only [hCoords] using hI
      | cons lowStart move tail =>
        obtain ⟨code,hCode⟩ := exists_code (high_to_last_nonnegative g finale) (low_at_end tail)
        have reversed := (reverse_first_iff g hNeed hRev _ _ _).mpr finale
        have exactBack := reversed
        rw [← hCode] at exactBack
        obtain ⟨v,hV,cBack,xBack⟩ := suffix_summary_complete
          (g.reverse hNeed hRev) code _ _ exactBack
        apply Or.inr
        apply Or.inr
        refine ⟨w,v,hw,hV,mid,hSlack,?_,?_⟩
        · intro j
          simpa only [hCounts,cBack,List.count_reverse] using jobs j
        · intro i
          simpa only [hCoords,xBack] using net i

/-- Every guarded two-counter planning instance associated to a fixed
duration bound has a fixed executable deadline recognizer. -/
theorem native_runner (g : Parameters (Option J))
    (hNeed : ∀ a, 0 ≤ (g.need a).1 ∧ 0 ≤ (g.need a).2)
    (hRev : ∀ a, (reverseNeed g a).1 ≤ g.H ∧ (reverseNeed g a).2 ≤ g.H) :
    ∃ program : Program (Data J), ∀ input : List (Bits (Data J)),
      (execute program input = true ↔ lowPlanPath g (decode input) ∨ otherPlanPath g (decode input)) ∧
      cost program input ≤ fixedBudget program * (input.length+1) := by
  classical
  let : Fintype (FlowMacroExpansion.State (lowNative g)) := Fintype.ofFinite _
  let : Fintype (FlowMacroExpansion.State (entryNative g)) := Fintype.ofFinite _
  let : Fintype (FlowMacroExpansion.State (suffixNative (g.reverse hNeed hRev))) := Fintype.ofFinite _
  obtain ⟨program,h⟩ := phase_runner (lowCounter g) (entryCounter g)
    (suffixCounter (g.reverse hNeed hRev)) (deltaCoord g) g.H
  exact ⟨program,fun input => ⟨(h input).1.trans (native_cases_exact g hNeed hRev _),(h input).2⟩⟩

end FlowScheduleRunner
/-! Guarded paths are invariant under a bijective change of coordinates. -/

namespace GuardedPath

variable {P Q A : Type}

section Forward

variable (map : P → Q)
    {step : P → A → P → Prop} {move : Q → A → Q → Prop}
    {high : P → Prop} {above : Q → Prop}
    (edges : ∀ s a t, step s a t → move (map s) a (map t))
    (levels : ∀ s, high s ↔ above (map s))

include edges levels

theorem Low.map_points {s t : P} {w : List A}
    (path : Low step high s w t) : Low move above (map s) w (map t) := by
  induction path with
  | nil hx => exact .nil (hx ∘ (levels _).mpr)
  | cons hLow hMove _ ih => exact .cons (hLow ∘ (levels _).mpr) (edges _ _ _ hMove) ih

theorem First.map_points {s t : P} {w : List A}
    (path : First step high s w t) : First move above (map s) w (map t) := by
  induction path with
  | nil hx => exact .nil ((levels _).mp hx)
  | cons hLow hMove _ ih => exact .cons (hLow ∘ (levels _).mpr) (edges _ _ _ hMove) ih

theorem Last.map_points {s t : P} {w : List A}
    (path : Last step high s w t) : Last move above (map s) w (map t) := by
  cases path with
  | nil hx => exact .nil ((levels _).mp hx)
  | cons hHigh hMove tail =>
    exact .cons ((levels _).mp hHigh) (edges _ _ _ hMove) (Low.map_points map edges levels tail)

end Forward

variable {step : P → A → P → Prop} {move : Q → A → Q → Prop}
    {high : P → Prop} {above : Q → Prop}

variable (e : P ≃ Q)
    (edge_equiv : ∀ s a t, step s a t ↔ move (e s) a (e t))
    (level_equiv : ∀ s, high s ↔ above (e s))

include edge_equiv in
private theorem inverse_edges (s : Q) (a : A) (t : Q) (h : move s a t) :
    step (e.symm s) a (e.symm t) := by
  apply (edge_equiv _ _ _).mpr
  simpa using h

include level_equiv in
private theorem inverse_levels (s : Q) : above s ↔ high (e.symm s) := by
  simpa using (level_equiv (e.symm s)).symm

include edge_equiv level_equiv

theorem low_map_iff {s t : P} {w : List A} :
    Low step high s w t ↔ Low move above (e s) w (e t) := by
  constructor
  · exact Low.map_points e (fun s a t => (edge_equiv s a t).mp) level_equiv
  · intro h
    simpa using Low.map_points e.symm (inverse_edges e edge_equiv) (inverse_levels e level_equiv) h

theorem first_map_iff {s t : P} {w : List A} :
    First step high s w t ↔ First move above (e s) w (e t) := by
  constructor
  · exact First.map_points e (fun s a t => (edge_equiv s a t).mp) level_equiv
  · intro h
    simpa using First.map_points e.symm (inverse_edges e edge_equiv) (inverse_levels e level_equiv) h

theorem last_map_iff {s t : P} {w : List A} :
    Last step high s w t ↔ Last move above (e s) w (e t) := by
  constructor
  · exact Last.map_points e (fun s a t => (edge_equiv s a t).mp) level_equiv
  · intro h
    simpa using Last.map_points e.symm (inverse_edges e edge_equiv) (inverse_levels e level_equiv) h

end GuardedPath
/-! Source deadline inputs for the formal fixed-parameter recognizer. -/

namespace ThreeMachineFlowShop

open scoped BigOperators
open FlowStripCompiler FlowScheduleRunner FlowPhaseRows FlowPlanUnion FlowAffineDigits

def threshold (p : ℕ) := (Fintype.card (Option (Kind p)) + 1) * (p+1)

def pointEquiv : Point ≃ FlowMiddle.Point :=
  ⟨vec,pair,pair_vec,vec_pair⟩

theorem magnitude_le_threshold (p : ℕ) : (p+1 : ℤ) ≤ (threshold p : ℤ) := by
  have hu : p+1 ≤ threshold p := by
    unfold threshold
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact_mod_cast hu

def concrete (p : ℕ) : Parameters (Option (Kind p)) where
  H := threshold p
  p := p+1
  need := fun a => pair (need a)
  delta := fun a => pair (effect a)
  positive := by unfold threshold; positivity
  hp := by positivity
  hNeed := fun a =>
    ⟨le_trans (move_bounds a 0).1 (magnitude_le_threshold p),
      le_trans (move_bounds a 1).1 (magnitude_le_threshold p)⟩
  hDelta := fun a => ⟨(move_bounds a 0).2,(move_bounds a 1).2⟩
  hStock := by
    intro label
    cases label with
    | none => norm_num [need,effect,pair,twice]
    | some j =>
      simp [need,effect,pair,twice,asJob]

theorem concrete_nonnegative (p : ℕ) (a : Option (Kind p)) :
    0 ≤ ((concrete p).need a).1 ∧ 0 ≤ ((concrete p).need a).2 := by
  cases a <;> simp [concrete,need,pair,twice,asJob]

theorem concrete_reverse_bound (p : ℕ) (a : Option (Kind p)) :
    (reverseNeed (concrete p) a).1 ≤ threshold p ∧ (reverseNeed (concrete p) a).2 ≤ threshold p := by
  have h := magnitude_le_threshold p
  cases a with
  | none => simp [reverseNeed,concrete,need,effect,pair,twice]; omega
  | some j =>
    have hB := j.2.1.isLt
    have hC := j.2.2.isLt
    simp [reverseNeed,concrete,need,effect,pair,twice,asJob]
    omega

theorem native_move (p : ℕ) (s : Point) (a : Option (Kind p)) (t : Point) :
    realStep (concrete p).need (concrete p).delta s a t ↔
      FlowMiddle.step (@need p) (@effect p) (pointEquiv s) a (pointEquiv t) := by
  constructor
  · intro h i
    fin_cases i
    · exact ⟨h.1,h.2.2.1⟩
    · exact ⟨h.2.1,h.2.2.2⟩
  · intro h
    exact ⟨(h 0).1,(h 1).1,(h 0).2,(h 1).2⟩

theorem native_level (p : ℕ) (s : Point) :
    isHigh (concrete p).H s ↔ FlowMiddle.high (threshold p) (pointEquiv s) := by
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h 0,h 1⟩

theorem native_bulk (p : ℕ) (entry leave : Point) (mid : Option (Kind p) → ℕ) :
    (∀ i, coord leave i = coord entry i + ∑ a, (mid a : ℤ) * deltaCoord (concrete p) a i) ↔
      FlowMiddle.net (@effect p) (pointEquiv entry) (pointEquiv leave) mid := by
  constructor <;> intro h i <;> fin_cases i <;> first | exact h 0 | exact h 1

def deadlineData {p : ℕ} (jobs : List (Kind p)) (T : ℤ) : Data (Kind p) → ℕ
  | .inl _ => (T - thirdLoad (jobs.map asJob)).toNat
  | .inr a => jobs.count a

theorem deadline_paths {p : ℕ} (jobs : List (Kind p)) (T : ℤ)
    (hLoad : thirdLoad (jobs.map asJob) ≤ T) :
    (∃ order, order.Perm (jobs.map asJob) ∧ finish order 0 0 0 ≤ T) ↔
      lowPlanPath (concrete p) (deadlineData jobs T) ∨ otherPlanPath (concrete p) (deadlineData jobs T) := by
  let g := concrete p
  have exactPhase := actual_schedule_iff_phase_plan jobs T
  dsimp only at exactPhase
  rw [exactPhase]
  simp only [hLoad,true_and]
  have hSlack : (stock0 (deadlineData jobs T) : Point) =
      (0,T-thirdLoad (jobs.map asJob)) := by
    unfold stock0 deadlineData
    rw [Int.toNat_of_nonneg (by omega)]
  have hS0 : ((deadlineData jobs T (.inl ())) : ℤ) = T-thirdLoad (jobs.map asJob) := by
    exact Int.toNat_of_nonneg (by omega)
  have hLevel (s : Point) : isHigh g.H s ↔
      FlowMiddle.high ((Fintype.card (Option (Kind p)) + 1 : ℤ) * (p+1)) (pointEquiv s) := by
    simpa [g,threshold] using native_level p s
  have hLow {s t : Point} {w : List (Option (Kind p))} :=
    GuardedPath.low_map_iff pointEquiv (native_move p) hLevel (s := s) (t := t) (w := w)
  have hFirst {s t : Point} {w : List (Option (Kind p))} :=
    GuardedPath.first_map_iff pointEquiv (native_move p) hLevel (s := s) (t := t) (w := w)
  have hLast {s t : Point} {w : List (Option (Kind p))} :=
    GuardedPath.last_map_iff pointEquiv (native_move p) hLevel (s := s) (t := t) (w := w)
  constructor
  · rintro (⟨t,w,hRun,hCount⟩|⟨first,last,t,front,back,mid,hF,hL,hN,hCount⟩)
    · apply Or.inl
      refine ⟨w,pair t,?_,hCount⟩
      apply hLow.mpr
      simpa [Parameters.low,hS0,pointEquiv,vec_pair] using hRun
    · apply Or.inr
      refine ⟨front,back,pair first,pair last,pair t,mid,?_,?_,?_,hCount⟩
      · apply hFirst.mpr
        simpa [hSlack,pointEquiv,vec_pair] using hF
      · apply hLast.mpr
        simpa [pointEquiv,vec_pair] using hL
      · apply (native_bulk p _ _ _).mpr
        simpa [pointEquiv,vec_pair] using hN
  · rintro (⟨w,t,hPath,hCount⟩|⟨front,back,first,last,t,mid,hF,hL,hN,hCount⟩)
    · exact .inl ⟨vec t,w,by
        have h := (hLow (s := (0,((deadlineData jobs T (.inl ())) : ℤ)))).mp hPath
        simpa [hS0,pointEquiv] using h,hCount⟩
    · exact .inr ⟨vec first,vec last,vec t,front,back,mid,
        by simpa [hSlack,pointEquiv] using hFirst.mp hF,
        by simpa [pointEquiv] using hLast.mp hL,
        by simpa [pointEquiv] using (native_bulk p _ _ _).mp hN,hCount⟩

/-- For every operation-duration bound, one fixed program decides all
feasible deadline instances encoded in binary totals and job multiplicities. -/
theorem fixed_parameter_deadline (p : ℕ) :
    ∃ program : Program (Data (Kind p)),
      ∀ jobs : List (Kind p), ∀ T : ℤ, ∀ digits : ℕ,
        thirdLoad (jobs.map asJob) ≤ T →
        (∀ d, deadlineData jobs T d < 2^digits) →
        let word := encode digits (deadlineData jobs T)
        (execute program word = true ↔
          ∃ order, order.Perm (jobs.map asJob) ∧ finish order 0 0 0 ≤ T) ∧
        cost program word ≤ fixedBudget program * (digits+1) := by
  obtain ⟨program,compiled⟩ := native_runner (concrete p)
    (concrete_nonnegative p) (concrete_reverse_bound p)
  refine ⟨program,fun jobs T digits load bound => ?_⟩
  have result := compiled (encode digits (deadlineData jobs T))
  rw [decode_encode digits _ bound,encode_length] at result
  exact ⟨result.1.trans (deadline_paths jobs T load).symm,result.2⟩

def decideDeadline {p : ℕ} (program : Program (Data (Kind p)))
    (jobs : List (Kind p)) (T : ℤ) (digits : ℕ) : Bool :=
  if thirdLoad (jobs.map asJob) ≤ T then
    execute program (encode digits (deadlineData jobs T))
  else false

/-- The deadline recognizer is exact for ordinary real-time schedules with
nonnegative integral durations. The input scan is linear in the largest binary
summary coordinate's bit length after parameter-only preprocessing. -/
theorem real_fixed_parameter_deadline {K : Type} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K] (p : ℕ) :
    ∃ program : Program (Data (Kind p)),
      ∀ jobs : List (Kind p), ∀ T : ℤ, ∀ digits : ℕ,
        (∀ j ∈ jobs.map asJob, ThreeMachineRealSchedule.nonnegative j) →
        0 ≤ T → (∀ d, deadlineData jobs T d < 2^digits) →
        (decideDeadline program jobs T digits = true ↔
          ThreeMachineRealSchedule.feasible (K := K) (jobs.map asJob) T) ∧
        cost program (encode digits (deadlineData jobs T)) ≤ fixedBudget program * (digits+1) := by
  obtain ⟨program,hProgram⟩ := fixed_parameter_deadline p
  refine ⟨program,fun jobs T digits positive hT bounded => ⟨?_,?_⟩⟩
  · have physical := ThreeMachineRealSchedule.feasible_iff_permutation (K := K)
      (jobs.map asJob) T hT positive
    rw [physical]
    by_cases hLoad : thirdLoad (jobs.map asJob) ≤ T
    · simp only [decideDeadline,ite_eq_left hLoad]
      exact (hProgram jobs T digits hLoad bounded).1
    · simp only [decideDeadline,ite_eq_right hLoad,reduceCtorEq,false_iff]
      intro feasible
      have info := (feasible_bounded_iff jobs T).mp feasible
      exact hLoad info.1
  · simpa only [encode_length] using linear_scan program (encode digits (deadlineData jobs T))

def summaryDigits {p : ℕ} (jobs : List (Kind p)) (T : ℤ) : ℕ :=
  (max jobs.length T.toNat).log2 + 1

theorem summaryFits {p : ℕ} (jobs : List (Kind p)) (T : ℤ) (d : Data (Kind p)) :
    deadlineData jobs T d < 2^(summaryDigits jobs T) := by
  have load : 0 ≤ thirdLoad (jobs.map asJob) := by
    induction jobs with
    | nil => simp [thirdLoad]
    | cons a rest ih =>
      simp only [List.map_cons,thirdLoad]
      have h : 0 ≤ (asJob a).c := by simp [asJob]
      omega
  have hMax : deadlineData jobs T d ≤ max jobs.length T.toNat := by
    cases d with
    | inl u =>
      cases u
      exact (Int.toNat_le_toNat (show T-thirdLoad (jobs.map asJob) ≤ T by omega)).trans (le_max_right _ _)
    | inr j => exact List.count_le_length.trans (le_max_left _ _)
  exact lt_of_le_of_lt hMax Nat.lt_log2_self

/-- All deadlines use a canonical finite bit width determined by the input. -/
theorem exact_deadline_scan {K : Type} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    (p : ℕ) :
    ∃ program : Program (Data (Kind p)),
      ∀ jobs : List (Kind p), ∀ T : ℤ,
        0 ≤ T →
        (decideDeadline program jobs T (summaryDigits jobs T) = true ↔
          ThreeMachineRealSchedule.feasible (K := K) (jobs.map asJob) T) ∧
        cost program (encode (summaryDigits jobs T) (deadlineData jobs T)) ≤
          fixedBudget program * (summaryDigits jobs T+1) := by
  obtain ⟨program,hProg⟩ := real_fixed_parameter_deadline (K := K) p
  refine ⟨program,fun jobs T hT => hProg jobs T _ ?_ hT (summaryFits jobs T)⟩
  intro job hJob
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hJob
  simp [ThreeMachineRealSchedule.nonnegative,asJob]

end ThreeMachineFlowShop

/-! Exact logarithmic threshold search. -/

namespace FlowDeadlineMinimize

def search (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, low, _ => low
  | fuel+1, low, high =>
    if low < high then
      let middle := low + (high-low)/2
      if test middle then search test fuel low middle
      else search test fuel (middle+1) high
    else low

theorem search_exact (test : ℕ → Bool) (increasing : ∀ a b, a ≤ b → test a = true → test b = true)
    (budget low high : ℕ) (interval : low ≤ high) (width : high-low < 2^budget)
    (hFinal : test high = true) (hEarlier : ∀ t < low, test t = false) :
    test (search test budget low high) = true ∧
      ∀ t < search test budget low high, test t = false := by
  induction budget generalizing low high with
  | zero =>
    have hEqual : low=high := by simp at width; omega
    subst high
    exact ⟨hFinal,hEarlier⟩
  | succ budget ih =>
    by_cases hopen : low < high
    · let mid := low + (high-low)/2
      have hLow : low ≤ mid := by dsimp [mid]; omega
      have hHigh : mid < high := by dsimp [mid]; omega
      have hBudget : (high-low)/2 < 2^budget := by rw [pow_succ] at width; omega
      have hLeft : mid-low < 2^budget := by dsimp [mid]; omega
      have hRight : high-(mid+1) < 2^budget := by dsimp [mid] at *; omega
      rw [search,ite_eq_left hopen]
      change (test (if test mid then search test budget low mid
        else search test budget (mid+1) high) = true) ∧
        ∀ t < (if test mid then search test budget low mid
          else search test budget (mid+1) high), test t = false
      cases hMid : test mid with
      | true =>
        simp only [hMid,ite_true]
        exact ih low mid hLow hLeft hMid hEarlier
      | false =>
        simp only [hMid,Bool.false_eq_true,ite_false]
        apply ih (mid+1) high (by omega) hRight hFinal
        intro t ht
        cases he : test t with
        | false => rfl
        | true =>
          have hContradiction := increasing t mid (by omega) he
          simp [hMid] at hContradiction
    · have he : low=high := by omega
      subst high
      simpa [search] using And.intro hFinal hEarlier

def calls (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | fuel+1,low,high =>
    if low < high then
      let middle := low + (high-low)/2
      1 + if test middle then calls test fuel low middle
        else calls test fuel (middle+1) high
    else 0

theorem call_bound (test : ℕ → Bool) (budget low high : ℕ) :
    calls test budget low high ≤ budget := by
  induction budget generalizing low high with
  | zero => rfl
  | succ budget ih =>
    unfold calls
    split
    · dsimp only
      split
      · exact Nat.add_le_add_left (ih _ _) 1 |>.trans (by omega)
      · exact Nat.add_le_add_left (ih _ _) 1 |>.trans (by omega)
    · exact Nat.zero_le _

end FlowDeadlineMinimize
/-! Compute the optimum from the verified deadline oracle. -/

namespace ThreeMachineFlowShop

open FlowPlanUnion FlowAffineDigits FlowPhaseRows

def serialLoad : List Job → ℤ
  | [] => 0
  | j :: rest => j.a + j.b + j.c + serialLoad rest

theorem finish_le_serial (jobs : List Job)
    (nonnegative : ∀ j ∈ jobs, ThreeMachineRealSchedule.nonnegative j)
    (a b c : ℤ) (hA : a ≤ c) (hB : b ≤ c) :
    finish jobs a b c ≤ c + serialLoad jobs := by
  induction jobs generalizing a b c with
  | nil => simp [finish,serialLoad]
  | cons j jobs ih =>
    obtain ⟨ha,hb,hc⟩ := nonnegative j (by simp)
    have hLater (k : Job) (hk : k ∈ jobs) : ThreeMachineRealSchedule.nonnegative k :=
      nonnegative k (List.mem_cons_of_mem _ hk)
    let ea := a+j.a
    let eb := max b ea + j.b
    let ec := max c eb + j.c
    have hEA : ea ≤ eb := by
      have h := le_max_right b ea
      dsimp [eb]
      omega
    have hEB : eb ≤ ec := by
      have h := le_max_right c eb
      dsimp [ec]
      omega
    have upperA : ea ≤ c+j.a := by dsimp [ea]; omega
    have upperB : eb ≤ c+j.a+j.b := by
      dsimp [eb]
      have upper := max_le (show b ≤ c+j.a by omega) upperA
      omega
    have upperC : ec ≤ c+j.a+j.b+j.c := by
      dsimp [ec]
      have upper := max_le (show c ≤ c+j.a+j.b by omega) upperB
      omega
    have hTail := ih hLater ea eb ec (hEA.trans hEB) hEB
    change finish jobs ea eb ec ≤ c + (j.a+j.b+j.c+serialLoad jobs)
    omega

theorem typed_jobs_nonnegative {p : ℕ} (jobs : List (Kind p)) :
    ∀ j ∈ jobs.map asJob, ThreeMachineRealSchedule.nonnegative j := by
  intro j hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
  simp [ThreeMachineRealSchedule.nonnegative,asJob]

def serialBound {p : ℕ} (jobs : List (Kind p)) : ℕ := (3*p)*jobs.length

theorem serialBound_valid {p : ℕ} (jobs : List (Kind p)) :
    finish (jobs.map asJob) 0 0 0 ≤ serialBound jobs := by
  have each : serialLoad (jobs.map asJob) ≤ (serialBound jobs : ℤ) := by
    induction jobs with
    | nil => simp [serialLoad,serialBound]
    | cons j rest ih =>
      have hA := j.1.isLt
      have hB := j.2.1.isLt
      have hC := j.2.2.isLt
      simp only [serialLoad,List.map_cons,serialBound,List.length_cons,Nat.mul_succ,
        Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,asJob] at ih ⊢
      omega
  have exact := finish_le_serial (jobs.map asJob) (typed_jobs_nonnegative jobs) 0 0 0 le_rfl le_rfl
  simpa only [zero_add] using exact.trans (by simpa only [zero_add] using each)

def deadlineTest {p : ℕ} (program : Program (Data (Kind p))) (jobs : List (Kind p))
    (time : ℕ) : Bool :=
  decideDeadline program jobs time (summaryDigits jobs time)

def minimizeMakespan {p : ℕ} (program : Program (Data (Kind p)))
    (jobs : List (Kind p)) : ℕ :=
  let upper := serialBound jobs
  FlowDeadlineMinimize.search (deadlineTest program jobs) (upper.log2+1) 0 upper

/-- One fixed parameter-program plus logarithmic deadline search computes
the exact makespan on all bounded-duration explicit instances. -/
theorem exact_minimization {K : Type} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorRing K] (p : ℕ) :
    ∃ program : Program (Data (Kind p)), ∀ jobs : List (Kind p),
      ThreeMachineRealSchedule.feasible (K := K) (jobs.map asJob) (minimizeMakespan program jobs) ∧
      (∀ t : ℕ, t < minimizeMakespan program jobs →
        ¬ ThreeMachineRealSchedule.feasible (K := K) (jobs.map asJob) t) ∧
      FlowDeadlineMinimize.calls (deadlineTest program jobs) ((serialBound jobs).log2+1) 0
        (serialBound jobs) ≤ (serialBound jobs).log2+1 := by
  obtain ⟨program,hProgram⟩ := exact_deadline_scan (K := K) p
  refine ⟨program,fun jobs => ?_⟩
  let test := deadlineTest program jobs
  have oracle (t : ℕ) : test t = true ↔
      ThreeMachineRealSchedule.feasible (K := K) (jobs.map asJob) t :=
    (hProgram jobs t (by positivity)).1
  have physical (t : ℕ) := ThreeMachineRealSchedule.feasible_iff_permutation (K := K)
    (jobs.map asJob) (t : ℤ) (by positivity) (typed_jobs_nonnegative jobs)
  have monotone (s t : ℕ) (hST : s ≤ t) (hS : test s = true) : test t = true := by
    obtain ⟨order,perm,early⟩ := (physical s).mp ((oracle s).mp hS)
    exact (oracle t).mpr ((physical t).mpr ⟨order,perm,early.trans (by exact_mod_cast hST)⟩)
  have hUpper := (oracle (serialBound jobs)).mpr ((physical (serialBound jobs)).mpr
    ⟨jobs.map asJob,.refl _,serialBound_valid jobs⟩)
  have hWidth : serialBound jobs - 0 < 2 ^ ((serialBound jobs).log2+1) := by
    simpa only [Nat.sub_zero] using (Nat.lt_log2_self (n := serialBound jobs))
  obtain ⟨yes,excluded⟩ := FlowDeadlineMinimize.search_exact test monotone _ _
    (serialBound jobs) (Nat.zero_le _) hWidth hUpper (fun t h => (Nat.not_lt_zero _ h).elim)
  refine ⟨(oracle _).mp yes,?_ , FlowDeadlineMinimize.call_bound test _ _ _⟩
  intro t ht feasible
  have hNo := excluded t ht
  exact Bool.false_ne_true (hNo.symm.trans ((oracle t).mpr feasible))

end ThreeMachineFlowShop
