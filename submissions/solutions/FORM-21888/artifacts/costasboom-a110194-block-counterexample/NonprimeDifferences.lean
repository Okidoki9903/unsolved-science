import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# The block conjecture for OEIS A110194

A110095 starts at 1. Each next term is the least greater nonprime whose
positive difference from the current term is nonprime. A110194 lists those
differences. The block conjecture fails because ten successive differences
are one. The counterexample was documented in *Answers to Seven Open
Questions in the OEIS*, Section 8.1.
-/

namespace NonprimeDifferences

/-- The admissibility conditions in the greedy definition of A110095. -/
def Allowed (n d : ℕ) : Prop := 0 < d ∧ ¬d.Prime ∧ ¬(n + d).Prime

private instance (n d : ℕ) : Decidable (Allowed n d) := by
  unfold Allowed
  infer_instance

def increment (n : ℕ) : ℕ :=
  if n = 1 then 8 else if (n + 1).Prime then 4 else 1

def sequence : ℕ → ℕ
  | 0 => 1
  | k + 1 => sequence k + increment (sequence k)

/-- The positive difference from A110095 term `j` to term `j+1`, indexed from zero. -/
def difference (j : ℕ) : ℕ := increment (sequence j)

private theorem initial_admissible : Allowed 1 8 := by decide

private theorem initial_minimal : ∀ i : Fin 8, ¬Allowed 1 i.val := by decide

private theorem four_allowed {n : ℕ} (hn : 9 ≤ n) (hp : (n + 1).Prime) :
    Allowed n 4 := by
  have hn2 : (n + 1) % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  refine ⟨by decide, by decide, ?_⟩
  intro hp'
  have h4 : (n + 4) % 2 = 1 := hp'.eq_two_or_odd.resolve_left (by omega)
  omega

private theorem four_minimal {n e : ℕ} (hp : (n + 1).Prime) (he : Allowed n e) : 4 ≤ e := by
  obtain ⟨hepos, hnot, hsum⟩ := he
  have hcases : e = 1 ∨ e = 2 ∨ e = 3 ∨ 4 ≤ e := by omega
  rcases hcases with rfl | rfl | rfl | h
  · exact (hsum hp).elim
  · exact (hnot Nat.prime_two).elim
  · exact (hnot (by decide : Nat.Prime 3)).elim
  · exact h

private theorem greedy_at {n : ℕ} (hn : n = 1 ∨ 9 ≤ n) :
    Allowed n (increment n) ∧ ∀ e, Allowed n e → increment n ≤ e := by
  rcases hn with rfl | hn
  · rw [show increment 1 = 8 by decide]
    refine ⟨initial_admissible, ?_⟩
    intro e he
    by_contra h
    exact initial_minimal ⟨e, by omega⟩ he
  · have hn1 : n ≠ 1 := by omega
    by_cases h : (n + 1).Prime
    · simpa only [increment, if_neg hn1, if_pos h] using
        And.intro (four_allowed hn h) (fun _ => four_minimal h)
    · simp only [increment, if_neg hn1, if_neg h]
      exact ⟨⟨by decide, by decide, h⟩, fun _ he => he.1⟩

private theorem sequence_domain (k : ℕ) : sequence k = 1 ∨ 9 ≤ sequence k := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    right
    rw [sequence]
    rcases ih with h | h
    · rw [h]; decide
    · omega

/-- Every step of the computed sequence satisfies the defining least-choice rule. -/
theorem sequence_is_greedy (k : ℕ) :
    sequence (k + 1) = sequence k + difference k ∧ Allowed (sequence k) (difference k) ∧
      ∀ e, Allowed (sequence k) e → difference k ≤ e :=
  ⟨rfl, greedy_at (sequence_domain k)⟩

/-- The first difference is the initial `1`, followed by the successive differences. -/
def a110194 : ℕ → ℕ
  | 0 => 1
  | j + 1 => difference j

/-- Terms 56–65 in the usual one-based indexing of A110194 are all ones. -/
theorem ten_successive_ones : ∀ i : Fin 10, a110194 (55 + i.val) = 1 := by decide

/-- A word passes if it has no five consecutive ones, given the preceding run length. -/
private def runOfOnes : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, k => if d = 1 then decide (k < 4) && runOfOnes ds (k + 1) else runOfOnes ds 0

private def blocks (bs : List Bool) : List ℕ :=
  bs.flatMap (fun b => if b then [1, 1, 1, 1, 4, 4] else [1, 1, 4])

private theorem block_runs (bs : List Bool) : runOfOnes (blocks bs) 0 = true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simpa [blocks, List.flatMap, runOfOnes] using ih

private theorem runOfOnes_append_left (xs ys : List ℕ) (k : ℕ)
    (h : runOfOnes (xs ++ ys) k = true) : runOfOnes xs k = true := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 1
    · simp only [List.cons_append, runOfOnes, hx, if_pos, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (k + 1) h.2⟩
    · simp only [List.cons_append, runOfOnes, hx, if_false] at h ⊢
      exact ih 0 h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The prefix from term 5 through term 65 cannot be extended to a concatenation
    of the two proposed blocks. This rules out the conjectured infinite tiling. -/
theorem no_block_concatenation (tail : List ℕ) (bs : List Bool) :
    (List.ofFn fun i : Fin 61 => a110194 (4 + i.val)) ++ tail ≠ blocks bs := by
  intro h
  have hprefix := runOfOnes_append_left _ tail 0 (h.symm ▸ block_runs bs)
  have hfail : runOfOnes (List.ofFn fun i : Fin 61 => a110194 (4 + i.val)) 0 = false := by decide
  rw [hfail] at hprefix
  contradiction

end NonprimeDifferences
