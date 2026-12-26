import Mathlib

/-!
# Sexy Primes (MATH-10447)

Formalization of the open problem asking whether there are infinitely many sexy prime pairs,
i.e. pairs of primes `(p, p + 6)` differing by 6.

- **Sources:**
  - Wikipedia, Sexy prime: <https://en.wikipedia.org/wiki/Sexy_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `IsSexyPrimePair` and `InfinitelyManySexyPrimes`,
  proves the unboundedness equivalence and the equivalence with ordered pairs `(p, q)` of primes
  satisfying `q = p + 6`, and checks small examples `p = 2, 3, 5, 7, 11, 13, 17`. It does not
  settle `InfinitelyManySexyPrimes`.
-/

/-- A natural number `p` is the lower element of a sexy prime pair if both `p` and `p + 6`
are prime. -/
def IsSexyPrimePair (p : ℕ) : Prop :=
  p.Prime ∧ (p + 6).Prime

/-- Open problem (MATH-10447): are there infinitely many sexy prime pairs? -/
def InfinitelyManySexyPrimes : Prop :=
  Set.Infinite {p : ℕ | IsSexyPrimePair p}

/-- Infinitely many sexy prime pairs is equivalent to having arbitrarily large sexy prime pairs. -/
theorem infinitelyManySexyPrimes_iff_unbounded :
    InfinitelyManySexyPrimes ↔ ∀ N : ℕ, ∃ p ≥ N, IsSexyPrimePair p := by
  unfold InfinitelyManySexyPrimes
  constructor
  · intro hinf N
    obtain ⟨p, hp, hgt⟩ := hinf.exists_gt N
    exact ⟨p, le_of_lt hgt, hp⟩
  · intro hunb
    refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
    obtain ⟨p, hpge, hp⟩ := hunb (B + 1)
    have hle : p ≤ B := hB hp
    omega

/-- Infinitely many lower elements `p` of sexy prime pairs is equivalent to infinitely many
ordered prime pairs `(p, q)` with `q = p + 6`. -/
theorem infinitelyManySexyPrimes_iff_pairs :
    InfinitelyManySexyPrimes ↔
      Set.Infinite {x : ℕ × ℕ | x.1.Prime ∧ x.2.Prime ∧ x.2 = x.1 + 6} := by
  unfold InfinitelyManySexyPrimes IsSexyPrimePair
  have hset :
      {x : ℕ × ℕ | x.1.Prime ∧ x.2.Prime ∧ x.2 = x.1 + 6} =
        (fun p : ℕ => (p, p + 6)) '' {p : ℕ | p.Prime ∧ (p + 6).Prime} := by
    ext ⟨p, q⟩
    constructor
    · rintro ⟨hp, hq, hEq⟩
      dsimp only at hp hq hEq
      subst hEq
      exact ⟨p, ⟨hp, hq⟩, rfl⟩
    · rintro ⟨r, ⟨hr, hr6⟩, h⟩
      cases h
      exact ⟨hr, hr6, rfl⟩
  have hinj : Function.Injective (fun p : ℕ => (p, p + 6)) := fun _ _ h => congrArg Prod.fst h
  rw [hset, Set.infinite_image_iff hinj.injOn]

/-! ### Small checks -/

theorem not_isSexyPrimePair_two : ¬ IsSexyPrimePair 2 := by
  intro ⟨_, h8⟩
  norm_num at h8

theorem not_isSexyPrimePair_three : ¬ IsSexyPrimePair 3 := by
  intro ⟨_, h9⟩
  norm_num at h9

theorem isSexyPrimePair_five : IsSexyPrimePair 5 :=
  ⟨by norm_num, by norm_num⟩

theorem isSexyPrimePair_seven : IsSexyPrimePair 7 :=
  ⟨by norm_num, by norm_num⟩

theorem isSexyPrimePair_eleven : IsSexyPrimePair 11 :=
  ⟨by norm_num, by norm_num⟩

theorem isSexyPrimePair_thirteen : IsSexyPrimePair 13 :=
  ⟨by norm_num, by norm_num⟩

theorem isSexyPrimePair_seventeen : IsSexyPrimePair 17 :=
  ⟨by norm_num, by norm_num⟩
