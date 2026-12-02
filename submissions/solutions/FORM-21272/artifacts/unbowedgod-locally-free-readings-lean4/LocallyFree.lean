import Mathlib

/-!
# Readings of "locally free substitutions" are not equivalent

FORM-21272 gives only a title ("Locally free substitutions are not so free: an open problem in
sequence alignment") and a two-page source that is not available online.  This file formalises
three readings of the title for global alignments with unit gap cost and shows:

* if every substitution is free, the optimal cost of aligning `u` and `v` is `||u| - |v||` for all
  words, so nothing is open (`isLeast_free`);
* if a substitution is free when it touches a matching column, or when it lies between two matching
  columns, the optimal costs differ from the first reading and from each other
  (`readings_differ`).
-/

namespace LocallyFree

variable {α : Type*}

/-- A column of an alignment. -/
inductive Col (α : Type*)
  | pair (a b : α)
  | del (a : α)
  | ins (b : α)
  deriving DecidableEq

open Col

/-- First row of an alignment. -/
def top : List (Col α) → List α
  | [] => []
  | pair a _ :: c => a :: top c
  | del a :: c => a :: top c
  | ins _ :: c => top c

/-- Second row of an alignment. -/
def bot : List (Col α) → List α
  | [] => []
  | pair _ b :: c => b :: bot c
  | del _ :: c => bot c
  | ins b :: c => b :: bot c

/-- `c` is a global alignment of `u` and `v`. -/
def IsAlignment (u v : List α) (c : List (Col α)) : Prop := top c = u ∧ bot c = v

/-- Alignments of `a :: u` with a word, given all alignments `E` of `u` with any word. -/
def step (a : α) (E : List α → List (List (Col α))) : List α → List (List (Col α))
  | [] => (E []).map (del a :: ·)
  | b :: v => (E v).map (pair a b :: ·) ++ (E (b :: v)).map (del a :: ·)
      ++ (step a E v).map (ins b :: ·)

/-- All alignments of two words. -/
def enum : List α → List α → List (List (Col α))
  | [] => fun v => [v.map ins]
  | a :: u => step a (enum u)

theorem mem_enum (c : List (Col α)) : ∀ u v : List α, IsAlignment u v c ↔ c ∈ enum u v := by
  induction c with
  | nil =>
    intro u v
    cases u <;> cases v <;> simp [IsAlignment, top, bot, enum, step]
  | cons x c ih =>
    intro u v
    have h0 : ∀ w : List α, (top c = [] ∧ bot c = w) ↔ c = w.map ins := fun w => by
      have := ih [] w
      simpa [IsAlignment, enum] using this
    cases x with
    | pair a b =>
      cases u with
      | nil => cases v <;> simp [IsAlignment, top, bot, enum]
      | cons a' u =>
        cases v with
        | nil => simp [IsAlignment, top, bot, enum, step]
        | cons b' v =>
          have h := ih u v
          simp only [IsAlignment] at h
          simp only [IsAlignment, top, bot, enum, step, List.cons.injEq, List.mem_append,
            List.mem_map, pair.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false]
          constructor
          · rintro ⟨⟨rfl, h1⟩, rfl, h2⟩
            exact ⟨c, h.1 ⟨h1, h2⟩, ⟨rfl, rfl⟩, rfl⟩
          · rintro ⟨c', hc', ⟨rfl, rfl⟩, rfl⟩
            exact ⟨⟨rfl, (h.2 hc').1⟩, rfl, (h.2 hc').2⟩
    | del a =>
      cases u with
      | nil => cases v <;> simp [IsAlignment, top, bot, enum]
      | cons a' u =>
        have h := ih u v
        simp only [IsAlignment] at h
        cases v with
        | nil =>
          simp only [IsAlignment, top, bot, enum, step, List.cons.injEq, List.mem_map, del.injEq]
          constructor
          · rintro ⟨⟨rfl, h1⟩, h2⟩
            exact ⟨c, h.1 ⟨h1, h2⟩, rfl, rfl⟩
          · rintro ⟨c', hc', rfl, rfl⟩
            exact ⟨⟨rfl, (h.2 hc').1⟩, (h.2 hc').2⟩
        | cons b' v =>
          simp only [IsAlignment, top, bot, enum, step, List.cons.injEq, List.mem_append,
            List.mem_map, del.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false,
            false_or]
          constructor
          · rintro ⟨⟨rfl, h1⟩, h2⟩
            exact ⟨c, h.1 ⟨h1, h2⟩, rfl, rfl⟩
          · rintro ⟨c', hc', rfl, rfl⟩
            exact ⟨⟨rfl, (h.2 hc').1⟩, (h.2 hc').2⟩
    | ins b =>
      cases u with
      | nil =>
        cases v with
        | nil => simp [IsAlignment, top, bot, enum]
        | cons b' v =>
          simp only [IsAlignment, top, bot, enum, List.cons.injEq, List.map_cons,
            List.mem_singleton, ins.injEq]
          have := h0 v
          tauto
      | cons a' u =>
        cases v with
        | nil => simp [IsAlignment, top, bot, enum, step]
        | cons b' v =>
          have h := ih (a' :: u) v
          simp only [IsAlignment, enum] at h
          simp only [IsAlignment, top, bot, enum, step, List.cons.injEq, List.mem_append,
            List.mem_map, ins.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or]
          constructor
          · rintro ⟨h1, rfl, h2⟩
            exact ⟨c, h.1 ⟨h1, h2⟩, rfl, rfl⟩
          · rintro ⟨c', hc', rfl, rfl⟩
            exact ⟨(h.2 hc').1, rfl, (h.2 hc').2⟩

variable [DecidableEq α]

/-- The column matches two equal letters. -/
def isMatch : Col α → Bool
  | pair a b => a == b
  | _ => false

/-- Cost of one column, given whether a substitution in it is free. -/
def colCost (free : Bool) : Col α → ℕ
  | pair a b => if a = b then 0 else if free then 0 else 1
  | del _ => 1
  | ins _ => 1

/-- Cost of an alignment when `rule left right` says whether a substitution is free, `left` and
`right` telling whether the neighbouring columns are matches. -/
def costAux (rule : Bool → Bool → Bool) : Bool → List (Col α) → ℕ
  | _, [] => 0
  | l, x :: c => colCost (rule l (match c with | [] => false | y :: _ => isMatch y)) x
      + costAux rule (isMatch x) c

/-- Total cost of an alignment under a rule. -/
def cost (rule : Bool → Bool → Bool) (c : List (Col α)) : ℕ := costAux rule false c

/-- Reading 1: every substitution is free. -/
def allFree : Bool → Bool → Bool := fun _ _ => true
/-- Reading 2: a substitution is free if at least one neighbouring column is a match. -/
def touching : Bool → Bool → Bool := fun l r => l || r
/-- Reading 3: a substitution is free if both neighbouring columns are matches. -/
def between : Bool → Bool → Bool := fun l r => l && r

/-- `n` is the optimal cost of aligning `u` and `v` under a rule. -/
def IsOptimal (rule : Bool → Bool → Bool) (u v : List α) (n : ℕ) : Prop :=
  IsLeast {k | ∃ c : List (Col α), IsAlignment u v c ∧ cost rule c = k} n

lemma costAux_allFree_ge (c : List (Col α)) : ∀ l, (top c).length ≤ (bot c).length + costAux allFree l c ∧
    (bot c).length ≤ (top c).length + costAux allFree l c := by
  induction c with
  | nil => intro l; simp [top, bot]
  | cons x c ih =>
    intro l
    have h := ih (isMatch x)
    cases x <;> simp only [top, bot, costAux, colCost, List.length_cons] <;>
      (try simp only [allFree, ite_true, ite_self]) <;> omega

lemma costAux_del (u : List α) : ∀ l, costAux allFree l (u.map del) = u.length := by
  induction u with
  | nil => intro l; rfl
  | cons a u ih => intro l; simp [costAux, colCost, ih]; omega

lemma costAux_ins (u : List α) : ∀ l, costAux allFree l (u.map ins) = u.length := by
  induction u with
  | nil => intro l; rfl
  | cons a u ih => intro l; simp [costAux, colCost, ih]; omega

omit [DecidableEq α] in
lemma top_bot_del (u : List α) : top (u.map del) = u ∧ bot (u.map del) = [] := by
  induction u with
  | nil => exact ⟨rfl, rfl⟩
  | cons a u ih => simp [top, bot, ih.1, ih.2]

omit [DecidableEq α] in
lemma top_bot_ins (u : List α) : top (u.map ins) = [] ∧ bot (u.map ins) = u := by
  induction u with
  | nil => exact ⟨rfl, rfl⟩
  | cons a u ih => simp [top, bot, ih.1, ih.2]

lemma exists_allFree : ∀ u v : List α, ∃ c : List (Col α), IsAlignment u v c ∧
    ∀ l, costAux allFree l c = (u.length - v.length) + (v.length - u.length) := by
  intro u
  induction u with
  | nil =>
    intro v
    exact ⟨v.map ins, top_bot_ins v, fun l => by rw [costAux_ins]; simp⟩
  | cons a u ih =>
    intro v
    cases v with
    | nil => exact ⟨(a :: u).map del, top_bot_del _, fun l => by rw [costAux_del]; simp⟩
    | cons b v =>
      obtain ⟨c, ⟨h1, h2⟩, h3⟩ := ih v
      refine ⟨pair a b :: c, ⟨by simp [top, h1], by simp [bot, h2]⟩, fun l => ?_⟩
      have : ∀ l r, colCost (allFree l r) (pair a b) = 0 := fun l r => by
        simp [colCost, allFree]
      simp only [costAux, this, h3, List.length_cons]
      omega

/-- Reading 1 has a closed form for all words: the optimal cost is `||u| - |v||`. -/
theorem isLeast_free (u v : List α) :
    IsOptimal allFree u v ((u.length - v.length) + (v.length - u.length)) := by
  constructor
  · obtain ⟨c, hc, h⟩ := exists_allFree u v
    exact ⟨c, hc, h false⟩
  · rintro k ⟨c, ⟨h1, h2⟩, rfl⟩
    have h := costAux_allFree_ge c false
    rw [h1, h2] at h
    unfold cost
    omega

lemma isOptimal_of_enum {rule : Bool → Bool → Bool} {u v : List α} {n : ℕ}
    (h1 : ∃ c ∈ enum u v, cost rule c = n) (h2 : ∀ c ∈ enum u v, n ≤ cost rule c) :
    IsOptimal rule u v n := by
  constructor
  · obtain ⟨c, hc, h⟩ := h1
    exact ⟨c, (mem_enum c u v).2 hc, h⟩
  · rintro k ⟨c, hc, rfl⟩
    exact h2 c ((mem_enum c u v).1 hc)

/-- The three readings give pairwise different optima: on `(01, 23)` and `(01, 02)` the costs are
`0, 0` (all free), `2, 0` (touching a match) and `2, 1` (between two matches). -/
theorem readings_differ :
    (IsOptimal allFree [0, 1] [2, 3] 0 ∧ IsOptimal allFree [0, 1] [0, 2] 0) ∧
    (IsOptimal touching [0, 1] [2, 3] 2 ∧ IsOptimal touching [0, 1] [0, 2] 0) ∧
    (IsOptimal between [0, 1] [2, 3] 2 ∧ IsOptimal between [0, 1] [0, 2] 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    exact isOptimal_of_enum (by decide) (by decide)

end LocallyFree
