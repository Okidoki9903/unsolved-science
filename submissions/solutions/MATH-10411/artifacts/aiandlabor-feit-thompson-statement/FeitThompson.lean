import Mathlib

/-!
# The Feit–Thompson Conjecture (MATH-10411)

Formalization of the Feit–Thompson conjecture: for all distinct primes `p` and `q`,
`(p^q - 1)/(p - 1)` does not divide `(q^p - 1)/(q - 1)`.

- **Sources:**
  - Wikipedia, Feit–Thompson conjecture:
    <https://en.wikipedia.org/wiki/Feit%E2%80%93Thompson_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - DeepMind formal-conjectures, `Wikipedia/FeitThompsonPrimeConjecture.lean`:
    <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/FeitThompsonPrimeConjecture.lean>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement, proves that every pair
  containing the prime `2` satisfies it, and checks all ordered pairs of distinct primes
  `p, q ≤ 30`. It does not prove `FeitThompsonConjecture`.
- **Definition:** `feitThompsonQuotient p q = (p^q - 1)/(p - 1)`. Since `p - 1` divides
  `p^q - 1`, the natural-number division is exact (`feitThompsonQuotient_mul`).
  The quantifiers range over all ordered pairs of distinct primes, so both `(p, q)` and
  `(q, p)` are covered.
-/

/-- `(p^q - 1)/(p - 1)`, the repunit of length `q` in base `p`. -/
def feitThompsonQuotient (p q : ℕ) : ℕ :=
  (p ^ q - 1) / (p - 1)

/-- The catalog statement (MATH-10411): for distinct primes `p` and `q`,
`(p^q - 1)/(p - 1)` does not divide `(q^p - 1)/(q - 1)`. -/
def FeitThompsonConjecture : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ¬ feitThompsonQuotient p q ∣ feitThompsonQuotient q p

/-- `p - 1` divides `p^q - 1`, so the quotient is exact. -/
theorem pred_dvd_pow_sub_one (p q : ℕ) : p - 1 ∣ p ^ q - 1 :=
  by simpa using Nat.sub_dvd_pow_sub_pow p 1 q

theorem feitThompsonQuotient_mul {p : ℕ} (q : ℕ) :
    feitThompsonQuotient p q * (p - 1) = p ^ q - 1 :=
  Nat.div_mul_cancel (pred_dvd_pow_sub_one p q)

theorem feitThompsonQuotient_two_left (q : ℕ) : feitThompsonQuotient 2 q = 2 ^ q - 1 := by
  simp [feitThompsonQuotient]

theorem feitThompsonQuotient_right_two {p : ℕ} (hp : 2 ≤ p) :
    feitThompsonQuotient p 2 = p + 1 := by
  have h := feitThompsonQuotient_mul (p := p) 2
  have hsq : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    have h1 : 2 + k - 1 = k + 1 := by omega
    rw [h1, pow_two]
    have hk : 1 ≤ (2 + k) * (2 + k) := Nat.mul_pos (by omega) (by omega)
    zify [hk]
    ring
  rw [hsq] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

/-- For `q ≥ 3`, `2^q - 1` is larger than `q + 1`. -/
theorem add_one_lt_two_pow_sub_one {q : ℕ} (hq : 3 ≤ q) : q + 1 < 2 ^ q - 1 := by
  have hle : q + 3 ≤ 2 ^ q := by
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      omega
  have hpos : 1 ≤ 2 ^ q := by omega
  generalize 2 ^ q = m at *
  omega

/-- The case `p = 2`: for every odd prime `q`, `2^q - 1` does not divide `q + 1`,
because `2^q - 1 > q + 1`. -/
theorem feitThompson_two_left {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ feitThompsonQuotient 2 q ∣ feitThompsonQuotient q 2 := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hq1 : 2 ≤ q := hq.two_le
  rw [feitThompsonQuotient_two_left, feitThompsonQuotient_right_two hq1]
  intro hdvd
  have hle : 2 ^ q - 1 ≤ q + 1 := Nat.le_of_dvd (by omega) hdvd
  have := add_one_lt_two_pow_sub_one hq3
  omega

/-- `2^p - 1` is odd for `p ≥ 1`. -/
theorem odd_two_pow_sub_one {p : ℕ} (hp : 1 ≤ p) : Odd (2 ^ p - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm, pow_succ]
  have hk : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.odd_iff]
  omega

/-- The case `q = 2`: for every odd prime `p`, `p + 1` is even and `2^p - 1` is odd,
so `p + 1` does not divide `2^p - 1`. -/
theorem feitThompson_two_right {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ feitThompsonQuotient p 2 ∣ feitThompsonQuotient 2 p := by
  have hp1 : 2 ≤ p := hp.two_le
  rw [feitThompsonQuotient_right_two hp1, feitThompsonQuotient_two_left]
  intro hdvd
  have heven : Even (p + 1) := (hp.odd_of_ne_two hp2).add_odd odd_one
  have hodd : Odd (2 ^ p - 1) := odd_two_pow_sub_one hp.one_le
  have he : (p + 1) % 2 = 0 := Nat.even_iff.1 heven
  have ho : (2 ^ p - 1) % 2 = 1 := Nat.odd_iff.1 hodd
  obtain ⟨s, hs⟩ := hdvd
  have hmod : (2 ^ p - 1) % 2 = 0 := by
    rw [hs, Nat.mul_mod, he]
    simp
  omega

/-- Every pair of distinct primes containing `2` satisfies the conjecture. -/
theorem feitThompson_of_eq_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h2 : p = 2 ∨ q = 2) :
    ¬ feitThompsonQuotient p q ∣ feitThompsonQuotient q p := by
  rcases h2 with rfl | rfl
  · exact feitThompson_two_left hq (Ne.symm hpq)
  · exact feitThompson_two_right hp hpq

/-- All ordered pairs of distinct primes `p, q ≤ 30` satisfy the conjecture. -/
theorem feitThompson_le_thirty :
    ∀ p ∈ Finset.range 31, ∀ q ∈ Finset.range 31, p.Prime → q.Prime → p ≠ q →
      ¬ feitThompsonQuotient p q ∣ feitThompsonQuotient q p := by
  decide
