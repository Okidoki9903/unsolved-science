import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Group.Nat.Even

/-!
# Dubner's conjecture (MATH-10408) implies the twin prime conjecture (MATH-10417)

Card statements, copied from `web/data/shards/formal-sciences.json` at upstream
`3659cd2a572de338338ebf9c51543e7b9771a236`:

* MATH-10408 (Dubner's conjecture): "every even number greater than 4208 is the sum of
  two primes which both have a twin."
* MATH-10417 (Twin prime conjecture): "there are infinitely many twin primes."

"A prime `p` has a twin" means `p - 2` or `p + 2` is prime; it is written below without
natural-number subtraction. "Infinitely many twin primes" is written as infinitely many
primes `p` with `p + 2` prime (the lower members of twin pairs).
-/

namespace RX

/-- A number `p` has a twin: some prime lies exactly 2 below or 2 above it. -/
def HasTwin (p : ℕ) : Prop := ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r)

/-- MATH-10408, Dubner's conjecture, as stated on the card. -/
def DubnerConjecture : Prop :=
  ∀ n : ℕ, Even n → 4208 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ HasTwin p ∧ HasTwin q

/-- MATH-10417, the twin prime conjecture, as stated on the card. -/
def TwinPrimeConjecture : Prop :=
  {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite

/-- A prime greater than `M + 2` that has a twin yields a twin pair whose lower member exceeds `M`. -/
theorem twin_pair_above_of_hasTwin {M r : ℕ} (hr : r.Prime) (hbig : M + 2 < r)
    (ht : HasTwin r) : ∃ p : ℕ, M < p ∧ p.Prime ∧ (p + 2).Prime := by
  obtain ⟨s, hs, h | h⟩ := ht
  · refine ⟨s, by omega, hs, ?_⟩
    rw [h]; exact hr
  · refine ⟨r, by omega, hr, ?_⟩
    rw [h]; exact hs

/-- Key lemma: under Dubner's conjecture every bound `M` has a twin pair
above it. The witness comes from the even number `2 * M + 4210`: one of its two summands
exceeds `M + 2` (the larger is at least `M + 2105`), and it has a twin. -/
theorem dubner_twin_above (hD : DubnerConjecture) (M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ (p + 2).Prime := by
  have heven : Even (2 * M + 4210) := ⟨M + 2105, by omega⟩
  obtain ⟨p, q, hp, hq, hsum, htp, htq⟩ := hD (2 * M + 4210) heven (by omega)
  by_cases hpq : M + 2 < p
  · exact twin_pair_above_of_hasTwin hp hpq htp
  · exact twin_pair_above_of_hasTwin hq (by omega) htq

/-- MATH-10408 ⇒ MATH-10417. -/
theorem dubner_implies_twin_prime : DubnerConjecture → TwinPrimeConjecture := by
  intro hD
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨p, hMp, hp, hp2⟩ := dubner_twin_above hD M
  exact ⟨p, ⟨hp, hp2⟩, hMp⟩

end RX
