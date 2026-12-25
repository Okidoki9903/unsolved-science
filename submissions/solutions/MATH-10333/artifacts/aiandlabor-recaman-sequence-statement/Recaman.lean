import Mathlib

/-!
# Recamán's Sequence (MATH-10333)

Formalization of the question: does every nonnegative integer appear in Recamán's sequence?

- **Sources:**
  - Wikipedia, Recamán's sequence: <https://en.wikipedia.org/wiki/Recam%C3%A1n%27s_sequence>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement, proves that the sequence is
  determined by the stated rule, proves that the question is equivalent to every natural number
  occurring as some term, computes the first terms `0, 1, 3, 6, 2, 7, 13, 20`, and checks that
  `0` through `7` appear. It does not settle `RecamanHitsEveryNumber`.
- **Definition:** `a 0 = 0`, and `a n` is `a (n - 1) - n` when that value is positive and has
  not occurred earlier, and `a (n - 1) + n` otherwise. The sequence is indexed from `0`, so
  the nonnegative integers are exactly the natural numbers.
-/

/-- The first `n + 1` terms `a 0, …, a n` of Recamán's sequence, most recent first. -/
def recamanAux : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let prev := recamanAux n
    let last := prev.headD 0
    if n + 1 < last ∧ last - (n + 1) ∉ prev then (last - (n + 1)) :: prev
    else (last + (n + 1)) :: prev

/-- Recamán's sequence: `recaman n` is the term `a n`. -/
def recaman (n : ℕ) : ℕ :=
  (recamanAux n).headD 0

/-- The catalog question (MATH-10333): does every nonnegative integer appear in Recamán's
sequence? -/
def RecamanHitsEveryNumber : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, recaman n = m

theorem recamanAux_zero : recamanAux 0 = [0] := rfl

/-- The defining rule of Recamán's sequence, as a statement about the stored prefixes. -/
theorem recamanAux_succ (n : ℕ) :
    recamanAux (n + 1) =
      if n + 1 < (recamanAux n).headD 0 ∧ (recamanAux n).headD 0 - (n + 1) ∉ recamanAux n then
        ((recamanAux n).headD 0 - (n + 1)) :: recamanAux n
      else ((recamanAux n).headD 0 + (n + 1)) :: recamanAux n := rfl

/-- The question says exactly that the range of the sequence is all of `ℕ`. -/
theorem recamanHitsEveryNumber_iff_range :
    RecamanHitsEveryNumber ↔ Set.range recaman = Set.univ := by
  constructor
  · intro h
    ext m
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact h m
  · intro h m
    have : m ∈ Set.range recaman := by rw [h]; exact Set.mem_univ m
    exact this

/-- If some natural number never appears, the question has a negative answer. -/
theorem not_recamanHitsEveryNumber_of_missing {m : ℕ} (h : ∀ n, recaman n ≠ m) :
    ¬ RecamanHitsEveryNumber :=
  fun hall => by obtain ⟨n, hn⟩ := hall m; exact h n hn

/-! ### Small checks -/

theorem recaman_zero : recaman 0 = 0 := by decide
theorem recaman_one : recaman 1 = 1 := by decide
theorem recaman_two : recaman 2 = 3 := by decide
theorem recaman_three : recaman 3 = 6 := by decide
theorem recaman_four : recaman 4 = 2 := by decide
theorem recaman_five : recaman 5 = 7 := by decide
theorem recaman_six : recaman 6 = 13 := by decide
theorem recaman_seven : recaman 7 = 20 := by decide

/-- `0` appears. -/
theorem hits_0 : ∃ n, recaman n = 0 := ⟨0, by decide⟩
/-- `1` appears. -/
theorem hits_1 : ∃ n, recaman n = 1 := ⟨1, by decide⟩
/-- `2` appears. -/
theorem hits_2 : ∃ n, recaman n = 2 := ⟨4, by decide⟩
/-- `3` appears. -/
theorem hits_3 : ∃ n, recaman n = 3 := ⟨2, by decide⟩
/-- `4` appears, at step `131`. -/
theorem hits_4 : ∃ n, recaman n = 4 := ⟨131, by decide +kernel⟩
/-- `5` appears, at step `129`. -/
theorem hits_5 : ∃ n, recaman n = 5 := ⟨129, by decide +kernel⟩
/-- `6` appears. -/
theorem hits_6 : ∃ n, recaman n = 6 := ⟨3, by decide⟩
/-- `7` appears. -/
theorem hits_7 : ∃ n, recaman n = 7 := ⟨5, by decide⟩
