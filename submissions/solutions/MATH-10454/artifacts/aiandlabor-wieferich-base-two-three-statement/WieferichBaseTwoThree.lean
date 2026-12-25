import Mathlib

/-!
# Can a Prime Be Wieferich to Both Base 2 and Base 3? (MATH-10454)

Formalization of the open question whether some prime `p` satisfies both
`2^(p-1) ≡ 1 (mod p^2)` and `3^(p-1) ≡ 1 (mod p^2)`.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - Wikipedia, Wieferich prime: <https://en.wikipedia.org/wiki/Wieferich_prime>
  - OEIS A001220 (Wieferich primes, base 2): <https://oeis.org/A001220>
  - OEIS A014127 (Wieferich primes, base 3): <https://oeis.org/A014127>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks small cases:
  no prime `p ≤ 100` satisfies both congruences, `1093` and `3511` are Wieferich to
  base 2 but not to base 3, and `11` is Wieferich to base 3 but not to base 2.
  It does not settle `ExistsPrimeWieferichBaseTwoAndThree`.
- **Definition:** A prime `p` is Wieferich to base `a` when `p^2 ∣ a^(p-1) - 1`,
  i.e. `a^(p-1) ≡ 1 (mod p^2)`. The subtraction is in `ℕ`; it is harmless because
  `a^(p-1) ≥ 1` whenever the congruence can hold, and if `p ∣ a` then
  `a^(p-1) ≡ 0 (mod p)`, so the congruence fails anyway.
-/

/-- `p` is a prime that is Wieferich to base `a`: `p` is prime and `p^2 ∣ a^(p-1) - 1`. -/
def IsWieferichToBase (a p : ℕ) : Prop :=
  p.Prime ∧ p ^ 2 ∣ a ^ (p - 1) - 1

/-- The catalog question (MATH-10454): some prime is Wieferich to base 2 and to base 3. -/
def ExistsPrimeWieferichBaseTwoAndThree : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1 ∧ p ^ 2 ∣ 3 ^ (p - 1) - 1

theorem existsPrimeWieferichBaseTwoAndThree_iff :
    ExistsPrimeWieferichBaseTwoAndThree ↔
      ∃ p : ℕ, IsWieferichToBase 2 p ∧ IsWieferichToBase 3 p := by
  constructor
  · rintro ⟨p, hp, h2, h3⟩
    exact ⟨p, ⟨hp, h2⟩, ⟨hp, h3⟩⟩
  · rintro ⟨p, ⟨hp, h2⟩, ⟨_, h3⟩⟩
    exact ⟨p, hp, h2, h3⟩

/-- The congruence `a^(p-1) ≡ 1 (mod p^2)`, stated with modular equivalence, agrees with
the divisibility `p^2 ∣ a^(p-1) - 1` used above, for `a ≥ 1`. -/
theorem wieferich_dvd_iff_modEq {a p : ℕ} (ha : 1 ≤ a) :
    p ^ 2 ∣ a ^ (p - 1) - 1 ↔ a ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have hpos : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ ha
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hpos]

/-- `2` is not Wieferich to base 2. -/
theorem not_wieferich_two_base_two : ¬ IsWieferichToBase 2 2 := by
  rintro ⟨_, h⟩
  revert h; decide

/-- `3` is not Wieferich to base 3. -/
theorem not_wieferich_three_base_three : ¬ IsWieferichToBase 3 3 := by
  rintro ⟨_, h⟩
  revert h; decide

/-- `1093` is a Wieferich prime to base 2. -/
theorem wieferich_1093_base_two : IsWieferichToBase 2 1093 := by
  refine ⟨by norm_num, ?_⟩
  set_option exponentiation.threshold 2000 in decide

/-- `1093` is not Wieferich to base 3. -/
theorem not_wieferich_1093_base_three : ¬ IsWieferichToBase 3 1093 := by
  rintro ⟨_, h⟩
  revert h
  set_option exponentiation.threshold 2000 in decide

/-- `3511` is a Wieferich prime to base 2. -/
theorem wieferich_3511_base_two : IsWieferichToBase 2 3511 := by
  refine ⟨by norm_num, ?_⟩
  set_option exponentiation.threshold 4000 in decide

/-- `3511` is not Wieferich to base 3. -/
theorem not_wieferich_3511_base_three : ¬ IsWieferichToBase 3 3511 := by
  rintro ⟨_, h⟩
  revert h
  set_option exponentiation.threshold 4000 in decide

/-- `11` is a Wieferich prime to base 3. -/
theorem wieferich_eleven_base_three : IsWieferichToBase 3 11 := by
  refine ⟨by norm_num, ?_⟩
  decide

/-- `11` is not Wieferich to base 2. -/
theorem not_wieferich_eleven_base_two : ¬ IsWieferichToBase 2 11 := by
  rintro ⟨_, h⟩
  revert h; decide

/-- No prime `p ≤ 100` is Wieferich to both base 2 and base 3. -/
theorem no_simultaneous_wieferich_le_hundred :
    ∀ p ≤ 100, ¬ (p.Prime ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1 ∧ p ^ 2 ∣ 3 ^ (p - 1) - 1) := by
  decide
