import Mathlib

/-! # MATH-10421 — Polignac's conjecture: loophole-free statement (spec audit)

Self-contained (Mathlib only). "Prime gap of size `g`" means two CONSECUTIVE primes `p < p + g`.
Only `PolignacConjecture` itself is open; everything proved below is a guard-rail. -/

namespace UnsolvedScience.MATH10421

/-- `p` and `p + g` are consecutive primes. -/
def ConsecutiveGap (g p : ℕ) : Prop :=
  p.Prime ∧ (p + g).Prime ∧ ∀ q, p < q → q < p + g → ¬ q.Prime

/-- The open statement: every even gap `2k` (`k ≥ 1`) occurs infinitely often. -/
def PolignacConjecture : Prop :=
  ∀ k ≥ 1, {p : ℕ | ConsecutiveGap (2 * k) p}.Infinite

/-- The weakening without "consecutive" (infinitely many pairs `p`, `p + 2k` both prime).
It is implied by Polignac but is NOT a solution: a proof of it does not give consecutive gaps. -/
def WeakPolignac : Prop :=
  ∀ k ≥ 1, {p : ℕ | p.Prime ∧ (p + 2 * k).Prime}.Infinite

theorem weak_of_polignac (h : PolignacConjecture) : WeakPolignac :=
  fun k hk => (h k hk).mono fun _ hp => ⟨hp.1, hp.2.1⟩

/-- For `k = 1` consecutiveness is automatic: the case `k = 1` is exactly the twin prime
conjecture (MATH-10417). -/
theorem gap_two_iff (p : ℕ) : ConsecutiveGap 2 p ↔ p.Prime ∧ (p + 2).Prime := by
  constructor
  · rintro ⟨hp, hp2, -⟩
    exact ⟨hp, hp2⟩
  · rintro ⟨hp, hp2⟩
    refine ⟨hp, hp2, fun q hq1 hq2 hq => ?_⟩
    obtain rfl : q = p + 1 := by omega
    rcases hp.eq_two_or_odd' with rfl | hodd
    · norm_num at hp2
    · have h2 := (hq.even_iff).mp hodd.add_one
      have := hp.two_le
      omega

/-- Why "even" is required: an odd gap such as 3 occurs only once (`2, 5`). -/
theorem odd_gap_three : {p : ℕ | p.Prime ∧ (p + 3).Prime} = {2} := by
  ext p
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hp3⟩
    rcases hp.eq_two_or_odd' with rfl | hodd
    · rfl
    · have h2 := (hp3.even_iff).mp (by
        rcases hodd with ⟨m, rfl⟩
        exact ⟨m + 2, by ring⟩)
      have := hp.two_le
      omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num⟩

end UnsolvedScience.MATH10421
