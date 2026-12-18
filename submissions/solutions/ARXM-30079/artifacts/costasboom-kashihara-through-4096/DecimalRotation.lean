import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Arithmetic for testing cyclic decimal concatenations

The widths are lengths of decimal tokens, so a rotation moves one whole
integer token. The result gives the transition used by the exact search.
-/

namespace DecimalRotation

structure Token where
  value : ℕ
  width : ℕ

def width : List Token → ℕ
  | [] => 0
  | x :: xs => x.width + width xs

def concatenate : List Token → ℕ
  | [] => 0
  | x :: xs => x.value * 10 ^ width xs + concatenate xs

private theorem width_append (xs ys : List Token) :
    width (xs ++ ys) = width xs + width ys := by
  induction xs with
  | nil => simp [width]
  | cons x xs ih => simp [width, ih, Nat.add_assoc]

private theorem concatenate_append (xs ys : List Token) :
    concatenate (xs ++ ys) = concatenate xs * 10 ^ width ys + concatenate ys := by
  induction xs with
  | nil => simp [concatenate]
  | cons x xs ih =>
    simp only [List.cons_append, concatenate, width_append, ih, pow_add]
    ring

/-- The arithmetic update for rotating the first whole token to the end. -/
theorem rotate_first (x : Token) (xs : List Token) :
    concatenate (xs ++ [x]) =
      concatenate (x :: xs) * 10 ^ x.width - x.value * (10 ^ width (x :: xs) - 1) := by
  have hpos : 1 ≤ (10 : ℕ) ^ width (x :: xs) := Nat.one_le_of_lt (Nat.pow_pos (by decide))
  have hsplit : 10 ^ width (x :: xs) = 10 ^ width (x :: xs) - 1 + 1 := by omega
  have heq : concatenate (xs ++ [x]) + x.value * 10 ^ width (x :: xs) =
      concatenate (x :: xs) * 10 ^ x.width + x.value := by
    rw [concatenate_append]
    simp only [width, concatenate, Nat.add_zero, pow_zero, Nat.mul_one, pow_add]
    ring
  rw [hsplit, Nat.mul_add, Nat.mul_one] at heq
  omega

/-- A nontrivial perfect power is a power with a prime exponent. -/
theorem prime_exponent_of_power (a k : ℕ) (hk : 2 ≤ k) :
    ∃ b p : ℕ, p.Prime ∧ a ^ k = b ^ p := by
  obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  exact ⟨a ^ t, p, hp, by rw [ht, Nat.mul_comm p t, pow_mul]⟩

end DecimalRotation
