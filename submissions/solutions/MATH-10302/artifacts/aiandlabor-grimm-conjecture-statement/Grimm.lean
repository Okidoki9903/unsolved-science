import Mathlib

/-!
# Grimm's Conjecture (MATH-10302)

Formalization of Grimm's conjecture: each element of a set of consecutive composite
numbers can be assigned a distinct prime number that divides it.

- **Sources:**
  - Wikipedia, Grimm's conjecture: <https://en.wikipedia.org/wiki/Grimm%27s_conjecture>
  - Erdős Problem #375: <https://www.erdosproblems.com/375>
  - DeepMind formal-conjectures, `Wikipedia/Grimm.lean`:
    <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Grimm.lean>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement, proves that the
  assignment form is equivalent to the matching form (an injective function from the run
  into the primes dividing its members), proves that the conjecture implies its weak
  form (the product of the run has at least `k` distinct prime divisors), proves the
  cases `k = 1` and `k = 2`, and checks the run `8, 9, 10` with the primes `2, 3, 5`. It
  does not prove `GrimmConjecture`.
- **Definition:** A run is `n + 1, …, n + k` with `n ≥ 1` and `k ≥ 1`, all composite.
  "Composite" means `1 < m ∧ ¬ m.Prime`. The assigned primes need not divide only one
  member, and they need not be the largest prime factors.
-/

open Finset

/-- `m` is composite: `m > 1` and `m` is not prime. -/
def IsComposite (m : ℕ) : Prop := 1 < m ∧ ¬ m.Prime

/-- The catalog statement (MATH-10302): if `n + 1, …, n + k` are all composite, there are
distinct primes `p 1, …, p k` with `p i ∣ n + i`. -/
def GrimmConjecture : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → (∀ i : ℕ, 1 ≤ i → i ≤ k → IsComposite (n + i)) →
    ∃ p : ℕ → ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ k → (p i).Prime ∧ p i ∣ n + i) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → p i = p j → i = j)

/-- Matching formulation: an injective map from the positions `1, …, k` to primes, each
dividing the corresponding member of the run. -/
def GrimmMatching : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → (∀ i : ℕ, 1 ≤ i → i ≤ k → IsComposite (n + i)) →
    ∃ f : ℕ → ℕ, Set.InjOn f (Set.Icc 1 k) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k → (f i).Prime ∧ f i ∣ n + i

/-- The assignment and matching formulations are equivalent. -/
theorem grimmConjecture_iff_matching : GrimmConjecture ↔ GrimmMatching := by
  constructor
  · intro h n k hn hk hcomp
    obtain ⟨p, hp, hinj⟩ := h n k hn hk hcomp
    refine ⟨p, ?_, hp⟩
    intro i hi j hj hij
    exact hinj i j hi.1 hi.2 hj.1 hj.2 hij
  · intro h n k hn hk hcomp
    obtain ⟨f, hinj, hf⟩ := h n k hn hk hcomp
    refine ⟨f, hf, ?_⟩
    intro i j hi hik hj hjk hij
    exact hinj ⟨hi, hik⟩ ⟨hj, hjk⟩ hij

/-- Weak form of Grimm's conjecture: the product of a run of `k` consecutive composite
numbers has at least `k` distinct prime divisors. -/
def WeakGrimmConjecture : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → (∀ i : ℕ, 1 ≤ i → i ≤ k → IsComposite (n + i)) →
    k ≤ (∏ i ∈ Finset.Icc 1 k, (n + i)).primeFactors.card

/-- Grimm's conjecture implies its weak form. -/
theorem weakGrimm_of_grimm (h : GrimmConjecture) : WeakGrimmConjecture := by
  intro n k hn hk hcomp
  obtain ⟨p, hp, hinj⟩ := h n k hn hk hcomp
  have hprod_ne : (∏ i ∈ Finset.Icc 1 k, (n + i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have := (hcomp i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).1
    omega
  have himg : (Finset.Icc 1 k).image p ⊆ (∏ i ∈ Finset.Icc 1 k, (n + i)).primeFactors := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hprime, hdvd⟩ := hp i hi1 hik
    exact Nat.mem_primeFactors.mpr ⟨hprime, hdvd.trans (Finset.dvd_prod_of_mem _ hi), hprod_ne⟩
  have hcard : ((Finset.Icc 1 k).image p).card = k := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj hij
      obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hi)
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
      exact hinj i j hi1 hik hj1 hjk hij
  calc k = ((Finset.Icc 1 k).image p).card := hcard.symm
    _ ≤ _ := Finset.card_le_card himg

/-- A composite number is divisible by its least prime factor. -/
theorem exists_prime_dvd_of_isComposite {m : ℕ} (hm : IsComposite m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m :=
  ⟨m.minFac, Nat.minFac_prime (show m ≠ 1 by have := hm.1; omega), Nat.minFac_dvd m⟩

/-- The case `k = 1`: a single composite number has a prime divisor. -/
theorem grimm_k_one (n : ℕ) (h : IsComposite (n + 1)) :
    ∃ p : ℕ → ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ 1 → (p i).Prime ∧ p i ∣ n + i) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ 1 → 1 ≤ j → j ≤ 1 → p i = p j → i = j) := by
  obtain ⟨p, hp, hdvd⟩ := exists_prime_dvd_of_isComposite h
  refine ⟨fun _ => p, fun i hi hik => ?_, fun i j hi hik hj hjk _ => by omega⟩
  have : i = 1 := by omega
  subst this
  exact ⟨hp, hdvd⟩

/-- The case `k = 2`: two consecutive composite numbers `a, a + 1` are coprime, so their
least prime factors are distinct. -/
theorem grimm_k_two (n : ℕ) (h1 : IsComposite (n + 1)) (h2 : IsComposite (n + 2)) :
    ∃ p : ℕ → ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ 2 → (p i).Prime ∧ p i ∣ n + i) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ 2 → 1 ≤ j → j ≤ 2 → p i = p j → i = j) := by
  let p : ℕ → ℕ := fun i => if i = 1 then (n + 1).minFac else (n + 2).minFac
  have hp1 : (p 1).Prime ∧ p 1 ∣ n + 1 := by
    simp only [p, ↓reduceIte]
    exact ⟨Nat.minFac_prime (show n + 1 ≠ 1 by have := h1.1; omega), Nat.minFac_dvd _⟩
  have hp2 : (p 2).Prime ∧ p 2 ∣ n + 2 := by
    simp only [p, ite_eq_right (show ¬ (2 = 1) by norm_num)]
    exact ⟨Nat.minFac_prime (show n + 2 ≠ 1 by have := h2.1; omega), Nat.minFac_dvd _⟩
  have hne : p 1 ≠ p 2 := by
    intro heq
    have hd1 : p 1 ∣ n + 1 := hp1.2
    have hd2 : p 1 ∣ n + 2 := heq ▸ hp2.2
    have : p 1 ∣ 1 := by
      have := Nat.dvd_sub hd2 hd1
      simpa using this
    exact hp1.1.ne_one (Nat.dvd_one.mp this)
  refine ⟨p, ?_, ?_⟩
  · intro i hi hik
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl
    · exact hp1
    · exact hp2
  · intro i j hi hik hj hjk hij
    have hi' : i = 1 ∨ i = 2 := by omega
    have hj' : j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl

/-- The run `8, 9, 10` is assigned the distinct primes `2, 3, 5`. -/
theorem grimm_run_eight_nine_ten :
    IsComposite 8 ∧ IsComposite 9 ∧ IsComposite 10 ∧
    (Nat.Prime 2 ∧ 2 ∣ 8) ∧ (Nat.Prime 3 ∧ 3 ∣ 9) ∧ (Nat.Prime 5 ∧ 5 ∣ 10) ∧
    (2 : ℕ) ≠ 3 ∧ (2 : ℕ) ≠ 5 ∧ (3 : ℕ) ≠ 5 := by
  refine ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num⟩
