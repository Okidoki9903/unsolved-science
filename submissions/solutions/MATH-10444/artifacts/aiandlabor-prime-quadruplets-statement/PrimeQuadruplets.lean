import Mathlib

/-!
# Prime Quadruplets (MATH-10444)

Formalization of the open problem asking whether there are infinitely many prime quadruplets,
i.e. 4-tuples of primes of the form `(p, p + 2, p + 6, p + 8)`.

- **Sources:**
  - Wikipedia, Prime quadruplet: <https://en.wikipedia.org/wiki/Prime_quadruplet>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `IsPrimeQuadruplet` and
  `InfinitelyManyPrimeQuadruplets`, proves the unboundedness equivalence and the classical
  congruence `p % 30 = 11` for every prime quadruplet with `p > 5`, and checks small examples
  `p = 3, 5, 7, 11, 101`. It does not settle `InfinitelyManyPrimeQuadruplets`.
-/

/-- A natural number `p` starts a prime quadruplet if `p`, `p + 2`, `p + 6`, and `p + 8`
are all prime. -/
def IsPrimeQuadruplet (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime

/-- Open problem (MATH-10444): are there infinitely many prime quadruplets? -/
def InfinitelyManyPrimeQuadruplets : Prop :=
  Set.Infinite {p : ℕ | IsPrimeQuadruplet p}

/-- Infinitely many prime quadruplets is equivalent to having arbitrarily large prime
quadruplets. -/
theorem infinitelyManyPrimeQuadruplets_iff_unbounded :
    InfinitelyManyPrimeQuadruplets ↔ ∀ N : ℕ, ∃ p ≥ N, IsPrimeQuadruplet p := by
  unfold InfinitelyManyPrimeQuadruplets
  constructor
  · intro hinf N
    obtain ⟨p, hp, hgt⟩ := hinf.exists_gt N
    exact ⟨p, le_of_lt hgt, hp⟩
  · intro hunb
    refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
    obtain ⟨p, hpge, hp⟩ := hunb (B + 1)
    have hle : p ≤ B := hB hp
    omega

private lemma mod_ne_zero_of_prime_gt {q d : ℕ} (hq : q.Prime) (hd : 1 < d) (hgt : d < q) :
    q % d ≠ 0 := by
  intro hmod
  have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

/-- Every prime quadruplet with `p > 5` satisfies `p ≡ 11 [MOD 30]`. -/
theorem isPrimeQuadruplet_mod_thirty {p : ℕ} (hp : IsPrimeQuadruplet p) (h5 : 5 < p) :
    p % 30 = 11 := by
  rcases hp with ⟨hp0, hp2, hp6, hp8⟩
  have h2 : p % 2 ≠ 0 := mod_ne_zero_of_prime_gt hp0 (by omega) (by omega)
  have h3_0 : p % 3 ≠ 0 := mod_ne_zero_of_prime_gt hp0 (by omega) (by omega)
  have h3_2 : (p + 2) % 3 ≠ 0 := mod_ne_zero_of_prime_gt hp2 (by omega) (by omega)
  have h5_0 : p % 5 ≠ 0 := mod_ne_zero_of_prime_gt hp0 (by omega) (by omega)
  have h5_2 : (p + 2) % 5 ≠ 0 := mod_ne_zero_of_prime_gt hp2 (by omega) (by omega)
  have h5_6 : (p + 6) % 5 ≠ 0 := mod_ne_zero_of_prime_gt hp6 (by omega) (by omega)
  have h5_8 : (p + 8) % 5 ≠ 0 := mod_ne_zero_of_prime_gt hp8 (by omega) (by omega)
  have hm2 : p % 2 = 1 := by omega
  have hm3 : p % 3 = 2 := by omega
  have hm5 : p % 5 = 1 := by
    have hlt : p % 5 < 5 := Nat.mod_lt p (by decide)
    have h5a : (p % 5 + 2 % 5) % 5 ≠ 0 := by rwa [← Nat.add_mod]
    have h5b : (p % 5 + 6 % 5) % 5 ≠ 0 := by rwa [← Nat.add_mod]
    have h5c : (p % 5 + 8 % 5) % 5 ≠ 0 := by rwa [← Nat.add_mod]
    clear h2 h3_0 h3_2 h5_2 h5_6 h5_8 hm2 hm3 hp0 hp2 hp6 hp8 h5
    interval_cases (p % 5) <;> simp_all
  omega

/-! ### Small checks -/

theorem not_isPrimeQuadruplet_three : ¬ IsPrimeQuadruplet 3 := by
  intro ⟨_, _, h9, _⟩
  norm_num at h9

theorem isPrimeQuadruplet_five : IsPrimeQuadruplet 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem not_isPrimeQuadruplet_seven : ¬ IsPrimeQuadruplet 7 := by
  intro ⟨_, h9, _, _⟩
  norm_num at h9

theorem isPrimeQuadruplet_eleven : IsPrimeQuadruplet 11 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem isPrimeQuadruplet_oneHundredOne : IsPrimeQuadruplet 101 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
