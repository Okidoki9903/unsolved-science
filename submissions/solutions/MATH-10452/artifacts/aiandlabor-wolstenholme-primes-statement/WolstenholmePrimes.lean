import Mathlib

/-!
# Wolstenholme Primes (MATH-10452)

Formalization of the open problem asking whether there are infinitely many Wolstenholme primes,
i.e. primes `p > 3` such that `Nat.choose (2 * p - 1) (p - 1) ≡ 1 [MOD p ^ 4]`.

- **Sources:**
  - Wikipedia, Wolstenholme prime: <https://en.wikipedia.org/wiki/Wolstenholme_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `IsWolstenholmePrime` and
  `InfinitelyManyWolstenholmePrimes`, proves the divisibility characterization
  `p ^ 4 ∣ Nat.choose (2 * p - 1) (p - 1) - 1` and the unboundedness equivalence, and checks
  small primes `p = 2, 3, 5, 7, 11`. It does not settle `InfinitelyManyWolstenholmePrimes`.
-/

/-- A natural number `p` is a Wolstenholme prime if `p` is prime, `p > 3`, and
`Nat.choose (2 * p - 1) (p - 1) ≡ 1 [MOD p ^ 4]`. -/
def IsWolstenholmePrime (p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ Nat.choose (2 * p - 1) (p - 1) ≡ 1 [MOD p ^ 4]

/-- Open problem (MATH-10452): are there infinitely many Wolstenholme primes? -/
def InfinitelyManyWolstenholmePrimes : Prop :=
  Set.Infinite {p : ℕ | IsWolstenholmePrime p}

/-- For `p > 3`, the congruence `Nat.choose (2 * p - 1) (p - 1) ≡ 1 [MOD p ^ 4]` is equivalent
to `p ^ 4 ∣ Nat.choose (2 * p - 1) (p - 1) - 1`. -/
theorem isWolstenholmePrime_iff_dvd (p : ℕ) :
    IsWolstenholmePrime p ↔ p.Prime ∧ 3 < p ∧ p ^ 4 ∣ Nat.choose (2 * p - 1) (p - 1) - 1 := by
  unfold IsWolstenholmePrime
  constructor
  · rintro ⟨hp, h3, hmod⟩
    refine ⟨hp, h3, ?_⟩
    have hpos : 1 ≤ Nat.choose (2 * p - 1) (p - 1) := Nat.choose_pos (by omega)
    exact (Nat.modEq_iff_dvd' hpos).mp hmod.symm
  · rintro ⟨hp, h3, hdvd⟩
    refine ⟨hp, h3, ?_⟩
    have hpos : 1 ≤ Nat.choose (2 * p - 1) (p - 1) := Nat.choose_pos (by omega)
    exact ((Nat.modEq_iff_dvd' hpos).mpr hdvd).symm

/-- Infinitely many Wolstenholme primes is equivalent to having arbitrarily large Wolstenholme
primes. -/
theorem infinitelyManyWolstenholmePrimes_iff_unbounded :
    InfinitelyManyWolstenholmePrimes ↔ ∀ N : ℕ, ∃ p ≥ N, IsWolstenholmePrime p := by
  unfold InfinitelyManyWolstenholmePrimes
  constructor
  · intro hinf N
    obtain ⟨p, hp, hgt⟩ := hinf.exists_gt N
    exact ⟨p, le_of_lt hgt, hp⟩
  · intro hunb
    refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
    obtain ⟨p, hpge, hp⟩ := hunb (B + 1)
    have hle : p ≤ B := hB hp
    omega

/-! ### Small checks -/

theorem not_isWolstenholmePrime_two : ¬ IsWolstenholmePrime 2 := by
  intro ⟨_, h3, _⟩
  omega

theorem not_isWolstenholmePrime_three : ¬ IsWolstenholmePrime 3 := by
  intro ⟨_, h3, _⟩
  omega

theorem not_isWolstenholmePrime_five : ¬ IsWolstenholmePrime 5 := by
  intro ⟨_, _, hmod⟩
  revert hmod
  decide

theorem not_isWolstenholmePrime_seven : ¬ IsWolstenholmePrime 7 := by
  intro ⟨_, _, hmod⟩
  revert hmod
  decide

theorem not_isWolstenholmePrime_eleven : ¬ IsWolstenholmePrime 11 := by
  intro ⟨_, _, hmod⟩
  revert hmod
  decide
