import Mathlib

/-!
# Infinitely Many Cousin Primes (MATH-10432)

Formalization of the cousin prime conjecture: there are infinitely many primes `p` such
that `p + 4` is also prime.

- **Sources:**
  - Wikipedia, Cousin prime: <https://en.wikipedia.org/wiki/Cousin_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - OEIS A023200 (lesser of cousin primes): <https://oeis.org/A023200>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement, proves that counting
  cousin prime pairs `(p, p + 4)` is equivalent to counting primes that belong to a
  cousin pair, proves that `(3, 7)` is the unique cousin prime pair with a prime strictly
  between them (since `p + 2` is divisible by `3` whenever `p > 3`), and checks the
  first five cousin prime pairs. It does not prove `InfinitelyManyCousinPrimes`.
- **Definition:** A cousin prime pair is `(p, p + 4)` where both `p` and `p + 4` are
  prime; `p` and `p + 4` are not required to be consecutive primes, though `(3, 7)` is
  the only non-consecutive pair.
-/

/-- `p` is the lesser member of a cousin prime pair: both `p` and `p + 4` are prime. -/
def IsCousinPrimeLesser (p : ℕ) : Prop :=
  p.Prime ∧ (p + 4).Prime

/-- `p` belongs to at least one cousin prime pair: `p` is prime and either `p + 4` or
`p - 4` is prime. -/
def HasCousinPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q : ℕ, q.Prime ∧ (p + 4 = q ∨ q + 4 = p)

/-- The catalog statement (MATH-10432): there are infinitely many cousin prime pairs. -/
def InfinitelyManyCousinPrimes : Prop :=
  Set.Infinite {p : ℕ | IsCousinPrimeLesser p}

/-- The individual-prime form: infinitely many primes belong to a cousin prime pair. -/
def InfinitelyManyPrimesWithCousin : Prop :=
  Set.Infinite {p : ℕ | HasCousinPrime p}

/-- The pair-counting and individual-prime infinitude statements are equivalent. -/
theorem infinitelyManyCousinPrimes_iff_withCousin :
    InfinitelyManyCousinPrimes ↔ InfinitelyManyPrimesWithCousin := by
  constructor
  · intro hinf
    refine hinf.mono ?_
    intro p ⟨hp, hp4⟩
    exact ⟨hp, p + 4, hp4, Or.inl rfl⟩
  · intro hinf
    have hsub : {p : ℕ | HasCousinPrime p} ⊆
        {p : ℕ | IsCousinPrimeLesser p} ∪ (fun q => q + 4) '' {q : ℕ | IsCousinPrimeLesser q} := by
      rintro p ⟨hp, q, hq, rfl | rfl⟩
      · exact Or.inl ⟨hp, hq⟩
      · exact Or.inr ⟨q, ⟨hq, hp⟩, rfl⟩
    by_contra hfin
    rw [InfinitelyManyCousinPrimes, Set.not_infinite] at hfin
    have hunion : ({p : ℕ | IsCousinPrimeLesser p} ∪
        (fun q => q + 4) '' {q : ℕ | IsCousinPrimeLesser q}).Finite :=
      hfin.union (hfin.image _)
    exact hinf (hunion.subset hsub)

/-- For every cousin prime pair `(p, p + 4)` with `p > 3`, the number `p + 2` is
divisible by `3` and greater than `3`, hence composite. Thus `(3, 7)` is the unique
non-consecutive cousin prime pair. -/
theorem cousin_mid_not_prime_of_gt_three {p : ℕ} (h : IsCousinPrimeLesser p) (hgt : 3 < p) :
    ¬ (p + 2).Prime := by
  rcases h with ⟨hp, hp4⟩
  have hmod_ne0 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h3 <;> omega
  have hmod_ne2 : p % 3 ≠ 2 := by
    intro h2
    have hd : 3 ∣ p + 4 := by omega
    rcases hp4.eq_one_or_self_of_dvd 3 hd with h1 | h3 <;> omega
  have hmod1 : p % 3 = 1 := by omega
  have hd3 : 3 ∣ p + 2 := by omega
  intro hp2
  rcases hp2.eq_one_or_self_of_dvd 3 hd3 with h1 | h3 <;> omega

/-- The first five cousin prime pairs: `(3, 7), (7, 11), (13, 17), (19, 23), (37, 41)`. -/
theorem cousin_3 : IsCousinPrimeLesser 3 := ⟨by decide, by decide⟩
theorem cousin_7 : IsCousinPrimeLesser 7 := ⟨by decide, by decide⟩
theorem cousin_13 : IsCousinPrimeLesser 13 := ⟨by decide, by decide⟩
theorem cousin_19 : IsCousinPrimeLesser 19 := ⟨by decide, by decide⟩
theorem cousin_37 : IsCousinPrimeLesser 37 := ⟨by decide, by decide⟩

/-- The pair `(3, 7)` is non-consecutive because `5` is prime between `3` and `7`. -/
theorem cousin_3_has_prime_between : Nat.Prime (3 + 2) := by decide
