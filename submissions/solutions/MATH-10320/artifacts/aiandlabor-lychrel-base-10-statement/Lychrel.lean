import Mathlib

/-!
# Lychrel Numbers in Base 10 (MATH-10320)

Formalization of the question: do any Lychrel numbers exist in base 10?

- **Sources:**
  - Wikipedia, Lychrel number: <https://en.wikipedia.org/wiki/Lychrel_number>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement, proves that the reverse-and-add
  step commutes with iteration in the sense that one step of the `k`-th iterate is the
  `(k + 1)`-st iterate, proves that a number whose trajectory ever reaches a palindrome is not
  Lychrel, proves that every palindrome fails to be Lychrel, and checks that `10`, `19`, `47`,
  `79` and `89` reach palindromes while `196` is not itself a palindrome. It does not settle
  `ExistsBase10Lychrel`.
- **Definition:** The reverse of `n` in base 10 is the number written with the decimal digits
  of `n` in reverse order, and the reverse-and-add step sends `n` to `n` plus its reverse.
  A number is a base-10 Lychrel number if no term of its reverse-and-add trajectory is a
  palindrome. The starting value counts: a palindrome is not Lychrel.
-/

/-- The base-10 reverse of `n`: the number formed by writing the decimal digits of `n` in
reverse order. -/
def reverseDigits10 (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- One reverse-and-add step in base 10. -/
def reverseAddStep (n : ℕ) : ℕ :=
  n + reverseDigits10 n

/-- `n` is a base-10 palindrome when its decimal digit list reads the same forwards and
backwards. -/
def IsPalindrome10 (n : ℕ) : Prop :=
  (Nat.digits 10 n).reverse = Nat.digits 10 n

instance (n : ℕ) : Decidable (IsPalindrome10 n) :=
  inferInstanceAs (Decidable (_ = _))

/-- `n` is a base-10 Lychrel number if no iterate of the reverse-and-add step, starting from
`n` itself, is a palindrome. -/
def IsLychrel10 (n : ℕ) : Prop :=
  ∀ k : ℕ, ¬ IsPalindrome10 (reverseAddStep^[k] n)

/-- The catalog question (MATH-10320): do any Lychrel numbers exist in base 10? -/
def ExistsBase10Lychrel : Prop :=
  ∃ n : ℕ, IsLychrel10 n

/-- Taking one more reverse-and-add step after `k` steps gives the `(k + 1)`-st iterate. -/
theorem reverseAddStep_iterate_succ (n k : ℕ) :
    reverseAddStep (reverseAddStep^[k] n) = reverseAddStep^[k + 1] n :=
  (Function.iterate_succ_apply' reverseAddStep k n).symm

/-- If some term of the trajectory of `n` is a palindrome, then `n` is not Lychrel. -/
theorem not_isLychrel10_of_iterate_palindrome {n k : ℕ}
    (h : IsPalindrome10 (reverseAddStep^[k] n)) : ¬ IsLychrel10 n :=
  fun hL => hL k h

/-- A palindrome is not a Lychrel number, since the trajectory starts at the number itself. -/
theorem not_isLychrel10_of_palindrome {n : ℕ} (h : IsPalindrome10 n) : ¬ IsLychrel10 n :=
  not_isLychrel10_of_iterate_palindrome (k := 0) (by simpa using h)

/-- If Lychrel numbers exist, then some non-palindrome is Lychrel. -/
theorem exists_nonpalindrome_lychrel (h : ExistsBase10Lychrel) :
    ∃ n : ℕ, IsLychrel10 n ∧ ¬ IsPalindrome10 n := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn, fun hp => not_isLychrel10_of_palindrome hp hn⟩

/-- The question is equivalent to the existence of a number whose whole reverse-and-add
trajectory avoids palindromes. -/
theorem existsBase10Lychrel_iff :
    ExistsBase10Lychrel ↔ ∃ n : ℕ, ∀ k : ℕ, ¬ IsPalindrome10 (reverseAddStep^[k] n) :=
  Iff.rfl

/-! ### Small checks -/

/-- `10 + 01 = 11`, a palindrome, so `10` is not Lychrel. -/
theorem not_lychrel_10 : ¬ IsLychrel10 10 :=
  not_isLychrel10_of_iterate_palindrome (k := 1) (by decide)

/-- `19 + 91 = 110`, `110 + 011 = 121`, a palindrome, so `19` is not Lychrel. -/
theorem not_lychrel_19 : ¬ IsLychrel10 19 :=
  not_isLychrel10_of_iterate_palindrome (k := 2) (by decide)

/-- `47` reaches the palindrome `363` after two steps. -/
theorem not_lychrel_47 : ¬ IsLychrel10 47 :=
  not_isLychrel10_of_iterate_palindrome (k := 2) (by decide)

/-- `79` reaches the palindrome `44044` after six steps. -/
theorem not_lychrel_79 : ¬ IsLychrel10 79 :=
  not_isLychrel10_of_iterate_palindrome (k := 6) (by decide)

/-- `89` reaches the palindrome `8813200023188` after twenty-four steps. -/
theorem not_lychrel_89 : ¬ IsLychrel10 89 :=
  not_isLychrel10_of_iterate_palindrome (k := 24) (by decide)

/-- `121` is a palindrome, hence not Lychrel. -/
theorem not_lychrel_121 : ¬ IsLychrel10 121 :=
  not_isLychrel10_of_palindrome (by decide)

/-- `196`, the best-known candidate, is not itself a palindrome. -/
theorem not_palindrome_196 : ¬ IsPalindrome10 196 := by decide

/-- The reverse of `196` is `691`, and `196 + 691 = 887`. -/
theorem reverseAddStep_196 : reverseAddStep 196 = 887 := by decide
