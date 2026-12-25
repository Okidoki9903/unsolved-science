import Mathlib

/-!
# Infinitely Many Prime Triplets (MATH-10445)

Formalization of the question: are there infinitely many prime triplets?

- **Sources:**
  - Wikipedia, Prime triplet: <https://en.wikipedia.org/wiki/Prime_triplet>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - DeepMind formal-conjectures, `Wikipedia/PrimeTriplets.lean`:
    <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/PrimeTriplets.lean>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement, proves that a prime triplet
  starting above `3` has one of the two forms `(p, p + 2, p + 6)` or `(p, p + 4, p + 6)`
  and never both, proves that if there are infinitely many prime
  triplets then one of the two forms occurs infinitely often, and checks the triplets starting at `5`, `7`,
  `11`, `13` and `17`. It does not prove `InfinitelyManyPrimeTriplets`.
- **Definition:** A prime triplet is a set of three primes whose smallest and largest
  members differ by `6`. Apart from `(2, 3, 5)` and `(3, 5, 7)`, such triples have the form
  `(p, p + 2, p + 6)` or `(p, p + 4, p + 6)`. The catalog statement does not spell out the
  pattern, so this file pins it to the union of both forms, matching formal-conjectures.
-/

/-- `p` starts a prime triplet of the first kind: `p`, `p + 2` and `p + 6` are prime. -/
def IsPrimeTripletA (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime

/-- `p` starts a prime triplet of the second kind: `p`, `p + 4` and `p + 6` are prime. -/
def IsPrimeTripletB (p : ℕ) : Prop :=
  p.Prime ∧ (p + 4).Prime ∧ (p + 6).Prime

/-- `p` starts a prime triplet: `p` and `p + 6` are prime and at least one of `p + 2`,
`p + 4` is prime. -/
def IsPrimeTripletStart (p : ℕ) : Prop :=
  p.Prime ∧ (p + 6).Prime ∧ ((p + 2).Prime ∨ (p + 4).Prime)

/-- The catalog question (MATH-10445): are there infinitely many prime triplets? -/
def InfinitelyManyPrimeTriplets : Prop :=
  Set.Infinite {p : ℕ | IsPrimeTripletStart p}

/-- The start predicate is the union of the two kinds. -/
theorem isPrimeTripletStart_iff (p : ℕ) :
    IsPrimeTripletStart p ↔ IsPrimeTripletA p ∨ IsPrimeTripletB p := by
  unfold IsPrimeTripletStart IsPrimeTripletA IsPrimeTripletB
  tauto

/-- A prime greater than `3` is not divisible by `3`. -/
theorem mod_three_ne_zero_of_prime_gt_three {q : ℕ} (hq : q.Prime) (h3 : 3 < q) :
    q % 3 ≠ 0 := by
  intro h
  have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
  rcases hq.eq_one_or_self_of_dvd 3 hd with h1 | h1 <;> omega

/-- For `p > 3`, no prime triplet contains both `p + 2` and `p + 4`, because then one of
`p`, `p + 2`, `p + 4` is divisible by `3`. -/
theorem not_both_kinds_of_gt_three {p : ℕ} (hp : 3 < p) :
    ¬ (IsPrimeTripletA p ∧ IsPrimeTripletB p) := by
  rintro ⟨⟨h1, h2, _⟩, ⟨_, h4, _⟩⟩
  have m1 := mod_three_ne_zero_of_prime_gt_three h1 hp
  have m2 := mod_three_ne_zero_of_prime_gt_three h2 (by omega)
  have m4 := mod_three_ne_zero_of_prime_gt_three h4 (by omega)
  omega

/-- Consequently, for `p > 3` a prime triplet start is of exactly one of the two kinds. -/
theorem exactly_one_kind_of_gt_three {p : ℕ} (hp : 3 < p) (h : IsPrimeTripletStart p) :
    (IsPrimeTripletA p ∧ ¬ IsPrimeTripletB p) ∨ (IsPrimeTripletB p ∧ ¬ IsPrimeTripletA p) := by
  rw [isPrimeTripletStart_iff] at h
  have hnb := not_both_kinds_of_gt_three hp
  rcases h with hA | hB
  · exact Or.inl ⟨hA, fun hB => hnb ⟨hA, hB⟩⟩
  · exact Or.inr ⟨hB, fun hA => hnb ⟨hA, hB⟩⟩

/-- If there are infinitely many prime triplets, then at least one of the two forms occurs
infinitely often. -/
theorem infinite_one_kind_of_infinite (h : InfinitelyManyPrimeTriplets) :
    Set.Infinite {p : ℕ | IsPrimeTripletA p} ∨ Set.Infinite {p : ℕ | IsPrimeTripletB p} := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hB⟩ := hcon
  apply h
  apply Set.Finite.subset (hA.union hB)
  intro p hp
  rcases (isPrimeTripletStart_iff p).mp hp with h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1

/-- `(5, 7, 11)` is a prime triplet of the first kind. -/
theorem triplet_5 : IsPrimeTripletA 5 := ⟨by decide, by decide, by decide⟩

/-- `(7, 11, 13)` is a prime triplet of the second kind. -/
theorem triplet_7 : IsPrimeTripletB 7 := ⟨by decide, by decide, by decide⟩

/-- `(11, 13, 17)` is a prime triplet of the first kind. -/
theorem triplet_11 : IsPrimeTripletA 11 := ⟨by decide, by decide, by decide⟩

/-- `(13, 17, 19)` is a prime triplet of the second kind. -/
theorem triplet_13 : IsPrimeTripletB 13 := ⟨by decide, by decide, by decide⟩

/-- `(17, 19, 23)` is a prime triplet of the first kind. -/
theorem triplet_17 : IsPrimeTripletA 17 := ⟨by decide, by decide, by decide⟩

/-- `9` does not start a prime triplet, since `9` is not prime. -/
theorem not_triplet_9 : ¬ IsPrimeTripletStart 9 := by
  rintro ⟨h, _, _⟩
  revert h
  decide
