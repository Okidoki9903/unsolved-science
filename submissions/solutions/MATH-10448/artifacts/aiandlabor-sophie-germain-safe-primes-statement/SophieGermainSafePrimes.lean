import Mathlib

/-!
# Safe and Sophie Germain Primes (MATH-10448)

Formalization of the question: are there infinitely many safe and Sophie Germain primes?

- **Sources:**
  - Wikipedia, Safe and Sophie Germain primes:
    <https://en.wikipedia.org/wiki/Safe_and_Sophie_Germain_primes>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines Sophie Germain primes and safe primes, proves
  that the map `p ↦ 2 * p + 1` bijects Sophie Germain primes onto safe primes, proves that
  there are infinitely many Sophie Germain primes if and only if there are infinitely many
  safe primes, and checks small examples (`2, 3, 5, 11` are Sophie Germain primes giving
  safe primes `5, 7, 11, 23`; `7` is not a Sophie Germain prime and `13` is not a safe prime).
  It does not settle `InfinitelyManySophieGermainPrimes`.
-/

/-- `p` is a Sophie Germain prime if both `p` and `2 * p + 1` are prime. -/
def IsSophieGermainPrime (p : ℕ) : Prop :=
  p.Prime ∧ (2 * p + 1).Prime

/-- `q` is a safe prime if `q` is prime and `q = 2 * p + 1` for some prime `p`. -/
def IsSafePrime (q : ℕ) : Prop :=
  q.Prime ∧ ∃ p : ℕ, p.Prime ∧ q = 2 * p + 1

/-- The catalog question (MATH-10448): are there infinitely many Sophie Germain primes? -/
def InfinitelyManySophieGermainPrimes : Prop :=
  {p : ℕ | IsSophieGermainPrime p}.Infinite

/-- The companion question: are there infinitely many safe primes? -/
def InfinitelyManySafePrimes : Prop :=
  {q : ℕ | IsSafePrime q}.Infinite

/-- Safe primes are precisely the image of Sophie Germain primes under `p ↦ 2 * p + 1`. -/
theorem safePrimes_eq_image_sophieGermain :
    {q : ℕ | IsSafePrime q} = (fun p : ℕ => 2 * p + 1) '' {p : ℕ | IsSophieGermainPrime p} := by
  ext q
  constructor
  · rintro ⟨hq, p, hp, rfl⟩
    exact ⟨p, ⟨hp, hq⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
    exact ⟨hq, p, hp, rfl⟩

/-- There are infinitely many Sophie Germain primes iff there are infinitely many safe primes. -/
theorem infinitelyManySophieGermain_iff_safe :
    InfinitelyManySophieGermainPrimes ↔ InfinitelyManySafePrimes := by
  unfold InfinitelyManySophieGermainPrimes InfinitelyManySafePrimes
  rw [safePrimes_eq_image_sophieGermain, Set.infinite_image_iff]
  intro a _ b _ h
  dsimp only at h
  omega

/-- Infinitely many Sophie Germain primes is equivalent to unboundedness. -/
theorem infinitelyManySophieGermain_iff_unbounded :
    InfinitelyManySophieGermainPrimes ↔ ∀ N : ℕ, ∃ p : ℕ, N < p ∧ IsSophieGermainPrime p := by
  unfold InfinitelyManySophieGermainPrimes
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨p, hp, hNp⟩ := h N
    exact ⟨p, hNp, hp⟩
  · intro h N
    obtain ⟨p, hNp, hp⟩ := h N
    exact ⟨p, hp, hNp⟩

/-! ### Small checks -/

theorem isSophieGermainPrime_2 : IsSophieGermainPrime 2 := ⟨by norm_num, by norm_num⟩

theorem isSophieGermainPrime_3 : IsSophieGermainPrime 3 := ⟨by norm_num, by norm_num⟩

theorem isSophieGermainPrime_5 : IsSophieGermainPrime 5 := ⟨by norm_num, by norm_num⟩

theorem isSophieGermainPrime_11 : IsSophieGermainPrime 11 := ⟨by norm_num, by norm_num⟩

theorem not_isSophieGermainPrime_7 : ¬ IsSophieGermainPrime 7 := by
  rintro ⟨-, h⟩
  norm_num at h

theorem isSafePrime_5 : IsSafePrime 5 := ⟨by norm_num, 2, by norm_num, by norm_num⟩

theorem isSafePrime_23 : IsSafePrime 23 := ⟨by norm_num, 11, by norm_num, by norm_num⟩

theorem not_isSafePrime_13 : ¬ IsSafePrime 13 := by
  rintro ⟨-, p, hp, hq⟩
  have hp6 : p = 6 := by omega
  subst hp6
  norm_num at hp
