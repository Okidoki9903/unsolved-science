import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Permanents of Hadamard matrices (FORM-20399, Question 9)

X. Zhan, *Open problems in matrix theory*, Section 5, Question 9 (Wang 1974, Minc's Problem 5):
"Can the permanent of a Hadamard matrix of order n vanish for n > 2?"

This file proves, for every Hadamard matrix `H` of order `n > 2` in the stated ranges, that the
same power of two divides `per H` and `n!`, so `per H ≠ 0`.

* Theorem A (`emultiplicity_permanent`): all orders satisfying the explicit condition `Good n`.
* Theorem B (`permanent_ne_zero_of_lt_64`, `emultiplicity_permanent_of_lt_128`):
  all orders `2 < n < 64`, and all orders `n < 128` except 64, 68, 72.
* Theorem C (`permanent_ne_zero_family`): orders `2 ^ K a - c`, `c ∈ {4, 8, 12, 16, 20}`,
  with `a = 1` or `log₂ n < (2 ^ K - c + 3) / 4`.
* Theorem D (`permanent_ne_zero_mod_128`): orders `n < 2 ^ 24` with
  `n ≡ 108, 112, 116, 120, 124 (mod 128)`.

The question for all orders stays open. See SOLUTION.md for prior art; in particular Y. Lavi's web
page announces (without proof text) the statement for all `n < 512` and for all `n` with at most
six binary zeros.

Method: normalise `H = J - 2B`; expand `per H` over injections of row sets; pass to cumulants and
remove the parts of sizes one and two, which are determined by orthogonality; bound what is left
two-adically.
-/

open Finset

namespace HadamardPermanent

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The injections of the row set `R` into the column set `S`, encoded as maps `α → α`
that are the identity outside `R`. -/
def injs (R S : Finset α) : Finset (α → α) :=
  univ.filter fun f => (∀ i ∈ R, f i ∈ S) ∧ (∀ i ∈ R, ∀ k ∈ R, f i = f k → i = k) ∧
    ∀ i, i ∉ R → f i = i

/-- The weighted number of injections of `R` into `S`. -/
def P (b : α → α → ℤ) (R S : Finset α) : ℤ := ∑ f ∈ injs R S, ∏ i ∈ R, b i (f i)

lemma mem_injs {R S : Finset α} {f : α → α} :
    f ∈ injs R S ↔ (∀ i ∈ R, f i ∈ S) ∧ (∀ i ∈ R, ∀ k ∈ R, f i = f k → i = k) ∧
      ∀ i, i ∉ R → f i = i := by simp [injs]

lemma P_empty (b : α → α → ℤ) (S : Finset α) : P b ∅ S = 1 := by
  have : injs (∅ : Finset α) S = {id} := by
    ext f
    simp only [mem_injs, mem_singleton]
    constructor
    · rintro ⟨-, -, h⟩
      funext i
      exact h i (by simp)
    · rintro rfl
      simp
  simp [P, this]

lemma P_insert (b : α → α → ℤ) {i : α} {R S : Finset α} (hi : i ∉ R) :
    P b (insert i R) S = ∑ j ∈ S, b i j * P b R (S.erase j) := by
  simp only [P, mul_sum]
  rw [sum_sigma']
  refine sum_bij' (fun f _ => ⟨f i, Function.update f i i⟩)
    (fun p _ => Function.update p.2 i p.1) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_injs] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    simp only [mem_sigma, mem_injs, mem_erase]
    refine ⟨h1 i (mem_insert_self _ _), ?_, ?_, ?_⟩
    · intro k hk
      have hki : k ≠ i := fun h => hi (h ▸ hk)
      rw [Function.update_of_ne hki]
      refine ⟨fun h => hki (h2 k (mem_insert_of_mem hk) i (mem_insert_self _ _) h),
        h1 k (mem_insert_of_mem hk)⟩
    · intro k hk l hl hkl
      have hki : k ≠ i := fun h => hi (h ▸ hk)
      have hli : l ≠ i := fun h => hi (h ▸ hl)
      rw [Function.update_of_ne hki, Function.update_of_ne hli] at hkl
      exact h2 k (mem_insert_of_mem hk) l (mem_insert_of_mem hl) hkl
    · intro k hk
      by_cases hki : k = i
      · subst hki; simp
      · rw [Function.update_of_ne hki]
        exact h3 k (by simp [hki, hk])
  · rintro ⟨j, f⟩ hp
    simp only [mem_sigma, mem_injs, mem_erase] at hp
    obtain ⟨hj, h1, h2, h3⟩ := hp
    rw [mem_injs]
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      by_cases hki : k = i
      · subst hki; simpa using hj
      · rw [Function.update_of_ne hki]
        exact (h1 k (by simpa [hki] using hk)).2
    · intro k hk l hl hkl
      by_cases hki : k = i <;> by_cases hli : l = i
      · rw [hki, hli]
      · exfalso
        subst hki
        rw [Function.update_self, Function.update_of_ne hli] at hkl
        exact (h1 l (by simpa [hli] using hl)).1 hkl.symm
      · exfalso
        subst hli
        rw [Function.update_self, Function.update_of_ne hki] at hkl
        exact (h1 k (by simpa [hki] using hk)).1 hkl
      · rw [Function.update_of_ne hki, Function.update_of_ne hli] at hkl
        exact h2 k (by simpa [hki] using hk) l (by simpa [hli] using hl) hkl
    · intro k hk
      rw [mem_insert, not_or] at hk
      rw [Function.update_of_ne hk.1]
      exact h3 k hk.2
  · intro f _
    simp
  · rintro ⟨j, f⟩ hp
    simp only [mem_sigma, mem_injs, mem_erase] at hp
    simp only [Function.update_self, Function.update_idem, Sigma.mk.injEq, heq_eq_eq, true_and]
    conv_rhs => rw [← Function.update_eq_self i f]
    rw [hp.2.2.2 i hi]
  · intro f _
    rw [prod_insert hi]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    simp only [Function.update_of_ne hki]

lemma P_erase (b : α → α → ℤ) (R : Finset α) : ∀ (S : Finset α) {j : α}, j ∈ S →
    P b R S = P b R (S.erase j) + ∑ k ∈ R, b k j * P b (R.erase k) (S.erase j) := by
  induction R using Finset.induction_on with
  | empty => intro S j _; simp [P_empty]
  | insert i R hi ih =>
    intro S j hj
    rw [P_insert b hi, P_insert b hi, sum_insert hi, erase_insert hi,
      ← add_sum_erase S _ hj]
    have h1 : ∀ j' ∈ S.erase j, b i j' * P b R (S.erase j') =
        b i j' * P b R ((S.erase j).erase j') +
          ∑ k ∈ R, b k j * (b i j' * P b (R.erase k) ((S.erase j).erase j')) := by
      intro j' hj'
      rw [mem_erase] at hj'
      rw [ih (S.erase j') (mem_erase.2 ⟨hj'.1.symm, hj⟩), erase_right_comm, mul_add, mul_sum]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_comm]
    have h2 : ∀ k ∈ R, b k j * P b ((insert i R).erase k) (S.erase j) =
        ∑ j' ∈ S.erase j, b k j * (b i j' * P b (R.erase k) ((S.erase j).erase j')) := by
      intro k hk
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      rw [erase_insert_of_ne hik, P_insert b (fun h => hi (mem_of_mem_erase h)), mul_sum]
    rw [sum_congr rfl h2]
    ring

/-- Summing over the removed column. -/
lemma sum_P_erase (b : α → α → ℤ) (R S : Finset α) :
    ∑ j ∈ S, P b R (S.erase j) = ((S.card : ℤ) - R.card) * P b R S := by
  have h : ∀ j ∈ S, P b R (S.erase j) =
      P b R S - ∑ k ∈ R, b k j * P b (R.erase k) (S.erase j) := fun j hj => by
    rw [P_erase b R S hj]; ring
  rw [sum_congr rfl h, sum_sub_distrib, sum_comm]
  have h2 : ∀ k ∈ R, ∑ j ∈ S, b k j * P b (R.erase k) (S.erase j) = P b R S := fun k hk => by
    rw [← P_insert b (notMem_erase k R), insert_erase hk]
  rw [sum_congr rfl h2]
  simp
  ring

omit [Fintype α] in
/-- Reindexing pairs `(k, T)` with `k ∉ T` by the set `insert k T`. -/
lemma sum_pairs (R : Finset α) (F : α → Finset α → ℤ) :
    ∑ k ∈ R, ∑ T ∈ (R.erase k).powerset, F k T = ∑ T ∈ R.powerset, ∑ k ∈ T, F k (T.erase k) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.1 p.2, p.1⟩) (fun p _ => ⟨p.2, p.1.erase p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, T⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    refine ⟨insert_subset h.1 (h.2.trans (erase_subset _ _)), mem_insert_self _ _⟩
  · rintro ⟨T, k⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨h.1 h.2, erase_subset_erase _ h.1⟩
  · rintro ⟨k, T⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have : k ∉ T := fun hk => (mem_erase.1 (h.2 hk)).1 rfl
    simp [erase_insert this]
  · rintro ⟨T, k⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [insert_erase h.2]
  · rintro ⟨k, T⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have : k ∉ T := fun hk => (mem_erase.1 (h.2 hk)).1 rfl
    simp [erase_insert this]

/-- Inclusion-exclusion over the rows that use column `j`. -/
lemma P_erase_col (b : α → α → ℤ) (S : Finset α) {j : α} (hj : j ∈ S) (R : Finset α) :
    P b R (S.erase j) = ∑ T ∈ R.powerset,
      (-1) ^ T.card * (T.card.factorial : ℤ) * (∏ k ∈ T, b k j) * P b (R \ T) S := by
  induction R using Finset.strongInduction with
  | H R ih =>
    have h0 : P b R (S.erase j) =
        P b R S - ∑ k ∈ R, b k j * P b (R.erase k) (S.erase j) := by
      rw [P_erase b R S hj]; ring
    have h1 : ∀ k ∈ R, b k j * P b (R.erase k) (S.erase j) =
        ∑ T ∈ (R.erase k).powerset, b k j * ((-1) ^ T.card * (T.card.factorial : ℤ) *
          (∏ k ∈ T, b k j) * P b (R.erase k \ T) S) := fun k hk => by
      rw [ih _ (erase_ssubset hk), mul_sum]
    rw [h0, sum_congr rfl h1, sum_pairs R (fun k T => b k j * ((-1) ^ T.card *
      (T.card.factorial : ℤ) * (∏ k ∈ T, b k j) * P b (R.erase k \ T) S))]
    have h2 : ∀ T ∈ R.powerset, ∑ k ∈ T, b k j * ((-1) ^ (T.erase k).card *
        ((T.erase k).card.factorial : ℤ) * (∏ k ∈ T.erase k, b k j) *
          P b (R.erase k \ T.erase k) S) =
        if T = ∅ then 0 else
          -((-1) ^ T.card * (T.card.factorial : ℤ) * (∏ k ∈ T, b k j) * P b (R \ T) S) := by
      intro T hT
      rw [mem_powerset] at hT
      split_ifs with hT0
      · simp [hT0]
      · have hc : ∀ k ∈ T, b k j * ((-1) ^ (T.erase k).card *
            ((T.erase k).card.factorial : ℤ) * (∏ k ∈ T.erase k, b k j) *
              P b (R.erase k \ T.erase k) S) =
            (-1) ^ (T.card - 1) * ((T.card - 1).factorial : ℤ) * (∏ k ∈ T, b k j) *
              P b (R \ T) S := by
          intro k hk
          have hs : R.erase k \ T.erase k = R \ T := by
            ext x
            simp only [mem_sdiff, mem_erase]
            constructor
            · rintro ⟨⟨hx, hxR⟩, h⟩
              exact ⟨hxR, fun hxT => h ⟨hx, hxT⟩⟩
            · rintro ⟨hxR, hxT⟩
              exact ⟨⟨fun h => hxT (h ▸ hk), hxR⟩, fun h => hxT h.2⟩
          rw [hs, card_erase_of_mem hk, ← mul_prod_erase T (fun k => b k j) hk]
          ring
        rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
        obtain ⟨m, hm⟩ : ∃ m, T.card = m + 1 :=
          ⟨T.card - 1, (Nat.succ_pred_eq_of_pos (card_pos.2 (nonempty_iff_ne_empty.2 hT0))).symm⟩
        rw [hm]
        simp only [Nat.add_sub_cancel, Nat.factorial_succ]
        push_cast
        ring
    rw [sum_congr rfl h2]
    have h3 : (∅ : Finset α) ∈ R.powerset := empty_mem_powerset R
    rw [← add_sum_erase _ _ h3, ← add_sum_erase (R.powerset) _ h3]
    have h4 : ∀ T ∈ R.powerset.erase ∅, (if T = ∅ then (0 : ℤ) else
          -((-1) ^ T.card * (T.card.factorial : ℤ) * (∏ k ∈ T, b k j) * P b (R \ T) S)) =
          -((-1) ^ T.card * (T.card.factorial : ℤ) * (∏ k ∈ T, b k j) * P b (R \ T) S) :=
      fun T hT => ite_eq_right (mem_erase.1 hT).1
    rw [sum_congr rfl h4, sum_neg_distrib]
    simp

/-- Number of columns in which all rows of `T` and row `i` have a one (weighted). -/
def N (b : α → α → ℤ) (i : α) (T : Finset α) : ℤ := ∑ j, b i j * ∏ k ∈ T, b k j

/-- The recurrence for `P`, all columns allowed. -/
lemma P_rec (b : α → α → ℤ) {i : α} {R : Finset α} (hi : i ∉ R) :
    P b (insert i R) univ = ∑ T ∈ R.powerset,
      (-1) ^ T.card * (T.card.factorial : ℤ) * N b i T * P b (R \ T) univ := by
  rw [P_insert b hi]
  have h : ∀ j ∈ (univ : Finset α), b i j * P b R (univ.erase j) = ∑ T ∈ R.powerset,
      b i j * ((-1) ^ T.card * (T.card.factorial : ℤ) * (∏ k ∈ T, b k j) * P b (R \ T) univ) :=
    fun j hj => by rw [P_erase_col b univ hj, mul_sum]
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [N, mul_sum, sum_mul]
  exact sum_congr rfl fun j _ => by ring

/-- Expansion of the injection sum of `1 - 2 b`. -/
lemma P_one_sub_two_mul (b : α → α → ℤ) (R : Finset α) : ∀ S : Finset α, R.card ≤ S.card →
    P (fun i j => 1 - 2 * b i j) R S = ∑ T ∈ R.powerset,
      (-2) ^ T.card * ((S.card - T.card).descFactorial (R.card - T.card) : ℤ) * P b T S := by
  induction R using Finset.induction_on with
  | empty => intro S _; simp [P_empty]
  | insert i R hi ih =>
    intro S hS
    rw [card_insert_of_notMem hi] at hS
    rw [P_insert _ hi, sum_powerset_insert hi]
    have h1 : ∀ j ∈ S, (1 - 2 * b i j) * P (fun i j => 1 - 2 * b i j) R (S.erase j) =
        ∑ T ∈ R.powerset, ((-2) ^ T.card *
          ((S.card - 1 - T.card).descFactorial (R.card - T.card) : ℤ) * P b T (S.erase j) +
          (-2) ^ (T.card + 1) * ((S.card - 1 - T.card).descFactorial (R.card - T.card) : ℤ) *
            (b i j * P b T (S.erase j))) := by
      intro j hj
      rw [ih (S.erase j) (by rw [card_erase_of_mem hj]; omega), card_erase_of_mem hj, mul_sum]
      exact sum_congr rfl fun T _ => by ring
    rw [sum_congr rfl h1, sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun T hT => ?_
    rw [mem_powerset] at hT
    have hTi : i ∉ T := fun h => hi (hT h)
    have hTc : T.card ≤ R.card := card_le_card hT
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_P_erase, ← P_insert b hTi,
      card_insert_of_notMem hi, card_insert_of_notMem hTi]
    have e1 : S.card - T.card = (S.card - 1 - T.card) + 1 := by omega
    have e2 : R.card + 1 - T.card = (R.card - T.card) + 1 := by omega
    have e3 : S.card - (T.card + 1) = S.card - 1 - T.card := by omega
    have e4 : R.card + 1 - (T.card + 1) = R.card - T.card := by omega
    have e5 : ((S.card : ℤ) - T.card) = ((S.card - 1 - T.card + 1 : ℕ) : ℤ) := by
      rw [← e1]; push_cast [show T.card ≤ S.card by omega]; ring
    rw [e1, e2, e3, e4, e5, Nat.succ_descFactorial_succ]
    push_cast
    ring

/-- The permanent is the injection sum over all rows and columns. -/
lemma permanent_eq_P (H : Matrix α α ℤ) : H.permanent = P (fun i j => H i j) univ univ := by
  rw [← Matrix.permanent_transpose, Matrix.permanent, P]
  symm
  refine sum_bij' (fun f hf => Equiv.ofBijective f
      (Finite.injective_iff_bijective.1 fun a c h => ((mem_injs.1 hf).2.1 a (mem_univ _) c
        (mem_univ _) h)))
    (fun σ _ => (σ : α → α)) ?_ ?_ ?_ ?_ ?_
  · intro f _; simp
  · intro σ _
    simp only [mem_injs, mem_univ, forall_true_left, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, and_true, true_and]
    exact fun i k h => σ.injective h
  · intro f _; rfl
  · intro σ _; ext; rfl
  · intro f _
    exact prod_congr rfl fun i _ => rfl

/-- `per (J - 2B) = ∑_T (-2)^|T| (n - |T|)! P(T)`. -/
lemma permanent_expansion (b : α → α → ℤ) :
    (Matrix.of fun i j => 1 - 2 * b i j).permanent = ∑ T ∈ (univ : Finset α).powerset,
      (-2) ^ T.card * ((Fintype.card α - T.card).factorial : ℤ) * P b T univ := by
  rw [permanent_eq_P]
  have := P_one_sub_two_mul b univ univ le_rfl
  simp only [Matrix.of_apply]
  rw [this]
  refine sum_congr rfl fun T _ => ?_
  rw [card_univ, Nat.descFactorial_self]

/-! ## Normalised data -/

lemma two_pow_dvd_factorial : ∀ t : ℕ, 2 ≤ t → 2 ^ ((t + 4) / 4) ∣ t.factorial
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | t + 6, _ => by
    have ih := two_pow_dvd_factorial (t + 2) (by omega)
    have e : (t + 6 + 4) / 4 = (t + 2 + 4) / 4 + 1 := by omega
    rw [e, pow_succ]
    have h2 : 2 ∣ (t + 6) * (t + 5) := by
      rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Dvd.dvd.mul_right ⟨k + 3, by omega⟩ _
      · exact Dvd.dvd.mul_left ⟨k + 3, by omega⟩ _
    have e2 : (t + 6).factorial = (t + 2).factorial * ((t + 6) * (t + 5)) * ((t + 4) * (t + 3)) := by
      simp only [Nat.factorial_succ]; ring
    rw [e2]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul ih h2) _


/-- The zero-one matrix `b` of a normalised Hadamard matrix `1 - 2b` of order `4m`. -/
structure Data (b : α → α → ℤ) (r₀ c₀ : α) (m : ℕ) : Prop where
  card : Fintype.card α = 4 * m
  zo : ∀ i j, b i j = 0 ∨ b i j = 1
  row0 : ∀ j, b r₀ j = 0
  col0 : ∀ i, b i c₀ = 0
  row : ∀ i, i ≠ r₀ → ∑ j, b i j = 2 * m
  rows : ∀ i k, i ≠ r₀ → k ≠ r₀ → i ≠ k → ∑ j, b i j * b k j = m
  col : ∀ j, j ≠ c₀ → ∑ i, b i j = 2 * m
  cols : ∀ j k, j ≠ c₀ → k ≠ c₀ → j ≠ k → ∑ i, b i j * b i k = m

/-- `σ_r`: the sum of `P` over all row sets of size `r`. -/
def sig (b : α → α → ℤ) (r : ℕ) : ℤ := ∑ T ∈ powersetCard r (univ : Finset α), P b T univ

lemma permanent_eq_sum_sig (b : α → α → ℤ) :
    (Matrix.of fun i j => 1 - 2 * b i j).permanent =
      ∑ r ∈ range (Fintype.card α + 1),
        (-2) ^ r * ((Fintype.card α - r).factorial : ℤ) * sig b r := by
  rw [permanent_expansion, sum_powerset, card_univ]
  refine sum_congr rfl fun r _ => ?_
  rw [sig, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [(mem_powersetCard.1 hT).2]

/-- Rows of zeros do not contribute. -/
lemma P_eq_zero (b : α → α → ℤ) {r₀ : α} (h : ∀ j, b r₀ j = 0) {T : Finset α} (hT : r₀ ∈ T) :
    P b T univ = 0 := by
  rw [← insert_erase hT, P_insert b (notMem_erase _ _)]
  exact sum_eq_zero fun j _ => by rw [h, zero_mul]

lemma sig_eq (b : α → α → ℤ) {r₀ : α} (h : ∀ j, b r₀ j = 0) (r : ℕ) :
    sig b r = ∑ T ∈ powersetCard r (univ.erase r₀), P b T univ := by
  rw [sig]
  symm
  refine sum_subset (powersetCard_mono (subset_univ _)) fun T hT hT' => ?_
  refine P_eq_zero b h ?_
  by_contra hr
  refine hT' (mem_powersetCard.2 ⟨fun x hx => mem_erase.2 ⟨fun h => hr (h ▸ hx), mem_univ _⟩,
    (mem_powersetCard.1 hT).2⟩)

omit [DecidableEq α] in
/-- The number of ones of column `j`. -/
lemma Data.card_col {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {j : α}
    (hj : j ≠ c₀) : (univ.filter fun i => b i j = 1).card = 2 * m := by
  have h1 := h.col j hj
  have h2 : ∑ i, b i j = ∑ i, if b i j = 1 then (1 : ℤ) else 0 := sum_congr rfl fun i _ => by
    rcases h.zo i j with h0 | h0 <;> simp [h0]
  rw [h2, sum_boole] at h1
  exact_mod_cast h1


/-- Sum over `s`-sets of rows of the number of common ones. -/
lemma Data.sum_common {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {s : ℕ}
    (hs : 1 ≤ s) : ∑ T ∈ powersetCard s (univ.erase r₀), ∑ j, ∏ k ∈ T, b k j =
      ((4 * m - 1 : ℕ) : ℤ) * ((2 * m).choose s : ℤ) := by
  rw [sum_comm]
  have hcol : ∀ j, j ≠ c₀ → ∑ T ∈ powersetCard s (univ.erase r₀), ∏ k ∈ T, b k j =
      ((2 * m).choose s : ℤ) := by
    intro j hj
    have e : ∀ T ∈ powersetCard s (univ.erase r₀), ∏ k ∈ T, b k j =
        if T ∈ powersetCard s (univ.filter fun i => b i j = 1) then (1 : ℤ) else 0 := by
      intro T hT
      obtain ⟨hT1, hT2⟩ := mem_powersetCard.1 hT
      split_ifs with hT3
      · refine prod_eq_one fun k hk => ?_
        exact (mem_filter.1 ((mem_powersetCard.1 hT3).1 hk)).2
      · have : ∃ k ∈ T, b k j ≠ 1 := by
          by_contra hcon
          push Not at hcon
          exact hT3 (mem_powersetCard.2 ⟨fun k hk => mem_filter.2 ⟨mem_univ _, hcon k hk⟩, hT2⟩)
        obtain ⟨k, hk, hk1⟩ := this
        exact prod_eq_zero hk ((h.zo k j).resolve_right hk1)
    rw [sum_congr rfl e, sum_boole]
    have : (powersetCard s (univ.erase r₀)).filter
        (fun T => T ∈ powersetCard s (univ.filter fun i => b i j = 1)) =
        powersetCard s (univ.filter fun i => b i j = 1) := by
      ext T
      simp only [mem_filter, mem_powersetCard]
      refine ⟨fun hT => hT.2, fun hT => ⟨⟨fun k hk => mem_erase.2 ⟨?_, mem_univ _⟩, hT.2⟩, hT⟩⟩
      rintro rfl
      have := (mem_filter.1 (hT.1 hk)).2
      rw [h.row0 j] at this
      exact zero_ne_one this
    rw [this, card_powersetCard, h.card_col hj]
  have hcol0 : ∑ T ∈ powersetCard s (univ.erase r₀), ∏ k ∈ T, b k c₀ = 0 := by
    refine sum_eq_zero fun T hT => ?_
    have : T.Nonempty := card_pos.1 (by rw [(mem_powersetCard.1 hT).2]; omega)
    obtain ⟨k, hk⟩ := this
    exact prod_eq_zero hk (h.col0 k)
  rw [← add_sum_erase univ _ (mem_univ c₀), hcol0, zero_add,
    sum_congr rfl fun j hj => hcol j (ne_of_mem_erase hj), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, h.card, nsmul_eq_mul]

/-! ## Subset convolution -/

section Conv
omit [Fintype α]

/-- Subset convolution. -/
def conv (f g : Finset α → ℤ) (R : Finset α) : ℤ := ∑ S ∈ R.powerset, f S * g (R \ S)

lemma conv_congr {f f' g g' : Finset α → ℤ} {R : Finset α} (hf : ∀ S, S ⊆ R → f S = f' S)
    (hg : ∀ S, S ⊆ R → g S = g' S) : conv f g R = conv f' g' R :=
  sum_congr rfl fun S hS => by rw [hf S (mem_powerset.1 hS), hg _ sdiff_subset]

lemma conv_insert (f g : Finset α → ℤ) {i : α} {R : Finset α} (hi : i ∉ R) :
    conv f g (insert i R) =
      conv (fun S => f (insert i S)) g R + conv f (fun S => g (insert i S)) R := by
  rw [conv, sum_powerset_insert hi, add_comm, conv, conv]
  congr 1
  · refine sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h => hi (mem_powerset.1 hS h)
    congr 2
    ext x
    simp only [mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨h | h, h1, h2⟩
      · exact absurd h h1
      · exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩
      exact ⟨Or.inr h, fun hx => hi (hx ▸ h), h2⟩
  · refine sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h => hi (mem_powerset.1 hS h)
    rw [insert_sdiff_of_notMem _ hiS]

lemma sum_powerset_swap (R : Finset α) (F : Finset α → Finset α → ℤ) :
    ∑ S ∈ R.powerset, ∑ T ∈ S.powerset, F T (S \ T) =
      ∑ T ∈ R.powerset, ∑ L ∈ (R \ T).powerset, F T L := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, p.1 \ p.2⟩) (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, T⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, sdiff_subset_sdiff h.1 (Subset.refl _)⟩
  · rintro ⟨T, L⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨union_subset h.1 (h.2.trans sdiff_subset), subset_union_left⟩
  · rintro ⟨S, T⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [union_sdiff_of_subset h.2]
  · rintro ⟨T, L⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have hd : Disjoint T L := (disjoint_sdiff.mono_right h.2)
    simp [union_sdiff_cancel_left hd]
  · rintro ⟨S, T⟩ h
    rfl

lemma conv_assoc (f g k : Finset α → ℤ) (R : Finset α) :
    conv (conv f g) k R = conv f (conv g k) R := by
  have h := sum_powerset_swap R (fun T L => f T * g L * k (R \ (T ∪ L)))
  simp only [conv]
  calc ∑ S ∈ R.powerset, (∑ T ∈ S.powerset, f T * g (S \ T)) * k (R \ S)
      = ∑ S ∈ R.powerset, ∑ T ∈ S.powerset, f T * g (S \ T) * k (R \ (T ∪ (S \ T))) := by
        refine sum_congr rfl fun S _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun T hT => ?_
        rw [union_sdiff_of_subset (mem_powerset.1 hT)]
    _ = ∑ T ∈ R.powerset, ∑ L ∈ (R \ T).powerset, f T * g L * k (R \ (T ∪ L)) := h
    _ = _ := by
        refine sum_congr rfl fun T _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun L _ => ?_
        rw [sdiff_sdiff_left, mul_assoc]

lemma conv_comm (f g : Finset α → ℤ) (R : Finset α) : conv f g R = conv g f R := by
  simp only [conv]
  refine sum_bij' (fun S _ => R \ S) (fun S _ => R \ S) ?_ ?_ ?_ ?_ ?_
  · intro S _; exact mem_powerset.2 sdiff_subset
  · intro S _; exact mem_powerset.2 sdiff_subset
  · intro S hS; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)
  · intro S hS; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)
  · intro S hS
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS), mul_comm]

lemma conv_small (f : Finset α → ℤ) (hf : ∀ T, 2 ≤ T.card → f T = 0) (R : Finset α) :
    ∀ k : Finset α → ℤ, conv f k R = f ∅ * k R + ∑ i ∈ R, f {i} * k (R.erase i) := by
  induction R using Finset.induction_on with
  | empty => intro k; simp [conv]
  | insert i R hi ih =>
    intro k
    rw [conv_insert f k hi, ih (fun S => k (insert i S)), sum_insert hi, erase_insert hi]
    have h1 : conv (fun S => f (insert i S)) k R = f {i} * k R := by
      rw [conv, sum_eq_single ∅]
      · simp
      · intro S hS hS0
        have hiS : i ∉ S := fun h => hi (mem_powerset.1 hS h)
        rw [hf (insert i S), zero_mul]
        rw [card_insert_of_notMem hiS]
        have := card_pos.2 (nonempty_iff_ne_empty.2 hS0)
        omega
      · intro h; exact absurd (empty_mem_powerset R) h
    have h2 : ∀ x ∈ R, f {x} * k (insert i (R.erase x)) = f {x} * k ((insert i R).erase x) := by
      intro x hx
      have hix : i ≠ x := fun h => hi (h ▸ hx)
      rw [erase_insert_of_ne hix]
    rw [h1, sum_congr rfl h2]
    ring

end Conv

/-! ## Removing the singleton and pair parts -/

/-- `p_l`: the value of `P` on `l` rows if only row sums `2m` and overlaps `m` contributed. -/
def p (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => 2 * m
  | l + 2 => 2 * m * p m (l + 1) - m * (l + 1) * p m l

/-- The inverse of `p` under subset convolution. -/
def g (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => -(2 * m)
  | l + 2 => -(2 * m * g m (l + 1)) + m * (l + 1) * g m l

/-- The (negated) singleton and pair part. -/
def gam (m : ℕ) (T : Finset α) : ℤ := if T.card = 0 then -(2 * m) else if T.card = 1 then m else 0

omit [Fintype α] [DecidableEq α] in
lemma gam_big (m : ℕ) (T : Finset α) (h : 2 ≤ T.card) : gam m T = 0 := by
  rw [gam, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma p_succ (m : ℕ) : ∀ l : ℕ, p m (l + 1) = 2 * m * p m l - m * l * p m (l - 1)
  | 0 => by simp [p]
  | l + 1 => by rw [p]; push_cast; simp

lemma g_succ (m : ℕ) : ∀ l : ℕ, g m (l + 1) = -(2 * m * g m l) + m * l * g m (l - 1)
  | 0 => by simp [g]
  | l + 1 => by rw [g]; push_cast; simp

omit [Fintype α] in
lemma p_conv (m : ℕ) {i : α} {R : Finset α} (hi : i ∉ R) :
    p m (insert i R).card = conv (fun T => -gam m T) (fun S => p m S.card) R := by
  rw [conv_small (fun T => -gam m T) (fun T hT => by rw [gam_big m T hT, neg_zero]),
    card_insert_of_notMem hi, p_succ]
  have : ∀ x ∈ R, -gam m {x} * p m (R.erase x).card = -(m * p m (R.card - 1)) := by
    intro x hx
    rw [card_erase_of_mem hx]
    simp [gam]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  simp [gam]
  ring

omit [Fintype α] in
lemma g_conv (m : ℕ) {i : α} {R : Finset α} (hi : i ∉ R) :
    g m (insert i R).card = conv (gam m) (fun S => g m S.card) R := by
  rw [conv_small (gam m) (gam_big m), card_insert_of_notMem hi, g_succ]
  have : ∀ x ∈ R, gam m {x} * g m (R.erase x).card = m * g m (R.card - 1) := by
    intro x hx
    rw [card_erase_of_mem hx]
    simp [gam]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  simp [gam]
  ring

omit [Fintype α] in
lemma p_conv_g (m : ℕ) (R : Finset α) :
    conv (fun S => g m S.card) (fun S => p m S.card) R = if R = ∅ then 1 else 0 := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp [conv, p, g]
  · rw [ite_eq_right (ne_empty_of_mem hi), ← insert_erase hi, conv_insert _ _ (notMem_erase i R)]
    have hne : ∀ S, S ⊆ R.erase i → i ∉ S := fun S hS h => notMem_erase i R (hS h)
    rw [conv_congr (f' := conv (gam m) (fun S => g m S.card)) (g' := fun S => p m S.card)
        (fun S hS => g_conv m (hne S hS)) (fun _ _ => rfl),
      conv_congr (f := fun S => g m S.card) (f' := fun S => g m S.card)
        (g' := conv (fun T => -gam m T) (fun S => p m S.card)) (fun _ _ => rfl)
        (fun S hS => p_conv m (hne S hS)), conv_assoc, ← conv_assoc (fun S => g m S.card),
      conv_congr (f := conv (fun S => g m S.card) fun T => -gam m T)
        (f' := conv (fun T => -gam m T) (fun S => g m S.card)) (fun S _ => conv_comm _ _ S)
        (fun _ _ => rfl), conv_assoc]
    rw [conv, conv, ← sum_add_distrib]
    exact sum_eq_zero fun S _ => by ring

/-- `Q`: the part of `P` coming from set partitions without singletons and pairs. -/
def Q (b : α → α → ℤ) (m : ℕ) : Finset α → ℤ := conv (fun S => P b S univ) (fun S => g m S.card)

lemma P_eq_conv_Q (b : α → α → ℤ) (m : ℕ) (R : Finset α) :
    P b R univ = conv (Q b m) (fun S => p m S.card) R := by
  rw [Q, conv_assoc, conv, sum_eq_single R]
  · rw [p_conv_g]; simp
  · intro S hS hne
    rw [p_conv_g, ite_eq_right, mul_zero]
    intro h
    exact hne (Subset.antisymm (mem_powerset.1 hS) (sdiff_eq_empty_iff_subset.1 h))
  · intro h; exact absurd (mem_powerset_self R) h

lemma Q_empty (b : α → α → ℤ) (m : ℕ) : Q b m ∅ = 1 := by
  simp [Q, conv, P_empty, g]

/-- The recurrence for `Q`: only blocks with at least three rows occur. -/
lemma Data.Q_rec {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {i : α} {R : Finset α}
    (hi : i ∉ R) (hi0 : i ≠ r₀) (hR : r₀ ∉ R) :
    Q b m (insert i R) = ∑ T ∈ R.powerset.filter (fun T => 2 ≤ T.card),
      (-1) ^ T.card * (T.card.factorial : ℤ) * N b i T * Q b m (R \ T) := by
  have hne : ∀ S, S ⊆ R → i ∉ S := fun S hS h => hi (hS h)
  have e1 : Q b m (insert i R) = conv (fun T => (-1) ^ T.card * (T.card.factorial : ℤ) * N b i T
      + gam m T) (Q b m) R := by
    rw [Q, conv_insert _ _ hi]
    rw [conv_congr (f' := conv (fun T => (-1) ^ T.card * (T.card.factorial : ℤ) * N b i T)
        (fun S => P b S univ)) (g' := fun S => g m S.card)
        (fun S hS => P_rec b (hne S hS)) (fun _ _ => rfl),
      conv_congr (f := fun S => P b S univ) (f' := fun S => P b S univ)
        (g' := conv (gam m) (fun S => g m S.card)) (fun _ _ => rfl)
        (fun S hS => g_conv m (hne S hS)), conv_assoc,
      ← conv_assoc (fun S => P b S univ) (gam m),
      conv_congr (f := conv (fun S => P b S univ) (gam m))
        (f' := conv (gam m) (fun S => P b S univ)) (fun S _ => conv_comm _ _ S)
        (fun _ _ => rfl), conv_assoc]
    rw [conv, conv, conv, ← sum_add_distrib]
    exact sum_congr rfl fun S _ => by ring
  rw [e1, conv, sum_filter]
  refine sum_congr rfl fun T hT => ?_
  have hTR := mem_powerset.1 hT
  split_ifs with h2
  · rw [gam_big m T h2, add_zero]
  · have : (-1 : ℤ) ^ T.card * (T.card.factorial : ℤ) * N b i T + gam m T = 0 := by
      rcases Nat.lt_or_ge T.card 1 with h0 | h1
      · have : T = ∅ := card_eq_zero.1 (by omega)
        subst this
        simp [gam, N, h.row i hi0]
      · obtain ⟨k, rfl⟩ := card_eq_one.1 (show T.card = 1 by omega)
        have hk : k ∈ R := hTR (mem_singleton_self k)
        have hk0 : k ≠ r₀ := fun hh => hR (hh ▸ hk)
        have hik : i ≠ k := fun hh => hi (hh ▸ hk)
        simp [gam, N, h.rows i k hi0 hk0 hik]
    rw [this, zero_mul]

lemma Data.Q_dvd {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) (R : Finset α)
    (hR : r₀ ∉ R) : (2 : ℤ) ^ ((R.card + 3) / 4) ∣ Q b m R := by
  induction R using Finset.strongInduction with
  | H R ih =>
    rcases R.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have hni : i ∉ R.erase i := notMem_erase i R
      have hi0 : i ≠ r₀ := fun hh => hR (hh ▸ hi)
      have hrec := h.Q_rec hni hi0 (fun hh => hR (mem_of_mem_erase hh))
      rw [insert_erase hi] at hrec
      rw [hrec]
      have hcard : R.card = (R.erase i).card + 1 := by
        rw [card_erase_of_mem hi]
        have := card_pos.2 ⟨i, hi⟩
        omega
      refine dvd_sum fun T hT => ?_
      rw [mem_filter, mem_powerset] at hT
      obtain ⟨hT, ht⟩ := hT
      have hTc : T.card ≤ (R.erase i).card := card_le_card hT
      have hss : R.erase i \ T ⊂ R := lt_of_le_of_lt sdiff_subset (erase_ssubset hi)
      have hP := ih _ hss (fun hh => hR (hss.1 hh))
      rw [card_sdiff_of_subset hT] at hP
      have hf : (2 : ℤ) ^ ((T.card + 4) / 4) ∣ (T.card.factorial : ℤ) := by
        exact_mod_cast two_pow_dvd_factorial _ ht
      have : (2 : ℤ) ^ ((R.card + 3) / 4) ∣
          (T.card.factorial : ℤ) * Q b m (R.erase i \ T) :=
        (pow_dvd_pow 2 (by omega :
          (R.card + 3) / 4 ≤ (T.card + 4) / 4 + ((R.erase i).card - T.card + 3) / 4)).trans
          (by rw [pow_add]; exact mul_dvd_mul hf hP)
      have e : (-1 : ℤ) ^ T.card * (T.card.factorial : ℤ) * N b i T * Q b m (R.erase i \ T) =
          ((-1) ^ T.card * N b i T) * ((T.card.factorial : ℤ) * Q b m (R.erase i \ T)) := by ring
      rw [e]
      exact Dvd.dvd.mul_left this _

/-- `Q` of sets of size 1 and 2 vanishes. -/
lemma Data.Q_small {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {R : Finset α}
    (hR : r₀ ∉ R) (h1 : 1 ≤ R.card) (h2 : R.card ≤ 2) : Q b m R = 0 := by
  obtain ⟨i, hi⟩ := card_pos.1 h1
  have hi0 : i ≠ r₀ := fun hh => hR (hh ▸ hi)
  rw [← insert_erase hi, h.Q_rec (notMem_erase i R) hi0 (fun hh => hR (mem_of_mem_erase hh))]
  refine sum_eq_zero fun T hT => ?_
  rw [mem_filter, mem_powerset] at hT
  have := card_le_card hT.1
  rw [card_erase_of_mem hi] at this
  omega

/-- `Q` of sets of size 3, 4, 5 is a single block. -/
lemma Data.Q_block {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {R : Finset α}
    (hR : r₀ ∉ R) (h1 : 3 ≤ R.card) (h2 : R.card ≤ 5) :
    Q b m R = (-1) ^ (R.card - 1) * ((R.card - 1).factorial : ℤ) * ∑ j, ∏ k ∈ R, b k j := by
  obtain ⟨i, hi⟩ := card_pos.1 (show 0 < R.card by omega)
  have hi0 : i ≠ r₀ := fun hh => hR (hh ▸ hi)
  have hcard : (R.erase i).card = R.card - 1 := card_erase_of_mem hi
  have hrec := h.Q_rec (notMem_erase i R) hi0 (fun hh => hR (mem_of_mem_erase hh))
  rw [insert_erase hi] at hrec
  rw [hrec, sum_eq_single (R.erase i)]
  · rw [hcard, sdiff_self, bot_eq_empty, Q_empty, mul_one, N]
    congr 1
    exact sum_congr rfl fun j _ => mul_prod_erase R (fun k => b k j) hi
  · intro T hT hne
    rw [mem_filter, mem_powerset] at hT
    have hlt : T.card < (R.erase i).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hT.1, hne⟩)
    rw [h.Q_small (R := R.erase i \ T), mul_zero]
    · exact fun hh => hR (mem_of_mem_erase (sdiff_subset hh))
    · rw [card_sdiff_of_subset hT.1]; omega
    · rw [card_sdiff_of_subset hT.1]; omega
  · intro hh
    exfalso
    refine hh (mem_filter.2 ⟨mem_powerset_self _, ?_⟩)
    omega

/-- The sum of `Q` over row sets of size `s` avoiding `r₀`. -/
def q (b : α → α → ℤ) (m : ℕ) (r₀ : α) (s : ℕ) : ℤ :=
  ∑ S ∈ powersetCard s (univ.erase r₀), Q b m S

lemma Data.q_block {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {s : ℕ}
    (h1 : 3 ≤ s) (h2 : s ≤ 5) : q b m r₀ s =
      (-1) ^ (s - 1) * ((s - 1).factorial : ℤ) *
        (((4 * m - 1 : ℕ) : ℤ) * ((2 * m).choose s : ℤ)) := by
  rw [q, ← h.sum_common (by omega : 1 ≤ s), mul_sum]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
  rw [h.Q_block (fun hh => notMem_erase r₀ univ (hS1 hh)) (by omega) (by omega), hS2]

lemma Data.q_small {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {s : ℕ}
    (h1 : 1 ≤ s) (h2 : s ≤ 2) : q b m r₀ s = 0 := by
  refine sum_eq_zero fun S hS => ?_
  obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
  exact h.Q_small (fun hh => notMem_erase r₀ univ (hS1 hh)) (by omega) (by omega)

lemma q_zero (b : α → α → ℤ) (m : ℕ) (r₀ : α) : q b m r₀ 0 = 1 := by
  simp [q, Q_empty]

lemma Data.q_dvd {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) (s : ℕ) :
    (2 : ℤ) ^ ((s + 3) / 4) ∣ q b m r₀ s := by
  refine dvd_sum fun S hS => ?_
  obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
  have := h.Q_dvd S (fun hh => notMem_erase r₀ univ (hS1 hh))
  rwa [hS2] at this

/-- The weight with which `q s` enters the permanent; here `z = n - 1 - s`. -/
def W (m : ℕ) (z : ℕ) : ℤ :=
  ∑ l ∈ range (z + 1), (z.choose l : ℤ) * ((-2) ^ l * ((z + 1 - l).factorial : ℤ) * p m l)

/-- The permanent as a sum over sets without singleton and pair blocks. -/
lemma Data.permanent_eq {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) :
    (Matrix.of fun i j => 1 - 2 * b i j).permanent =
      ∑ s ∈ range (4 * m - 1 + 1), (-2) ^ s * q b m r₀ s * W m (4 * m - 1 - s) := by
  have hU : (univ.erase r₀ : Finset α).card = 4 * m - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, h.card]
  have e1 : (Matrix.of fun i j => 1 - 2 * b i j).permanent =
      ∑ R ∈ (univ.erase r₀).powerset, (-2) ^ R.card * ((4 * m - R.card).factorial : ℤ) *
        P b R univ := by
    rw [permanent_expansion, h.card]
    symm
    refine sum_subset (powerset_mono.2 (subset_univ _)) fun R _ hR => ?_
    rw [P_eq_zero b h.row0, mul_zero]
    by_contra hr
    exact hR (mem_powerset.2 fun x hx => mem_erase.2 ⟨fun hh => hr (hh ▸ hx), mem_univ _⟩)
  have e2 : ∀ R ∈ (univ.erase r₀).powerset, (-2 : ℤ) ^ R.card *
      ((4 * m - R.card).factorial : ℤ) * P b R univ = ∑ S ∈ R.powerset,
        ((-2) ^ S.card * Q b m S) * ((-2) ^ (R \ S).card *
          ((4 * m - (S.card + (R \ S).card)).factorial : ℤ) * p m (R \ S).card) := by
    intro R _
    rw [P_eq_conv_Q b m R, conv, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hc : R.card = S.card + (R \ S).card := by
      rw [card_sdiff_of_subset (mem_powerset.1 hS)]
      have := card_le_card (mem_powerset.1 hS)
      omega
    rw [hc, pow_add]
    ring
  rw [e1, sum_congr rfl e2, sum_powerset_swap (univ.erase r₀) (fun S L =>
    ((-2) ^ S.card * Q b m S) * ((-2) ^ L.card *
      ((4 * m - (S.card + L.card)).factorial : ℤ) * p m L.card))]
  have e3 : ∀ S ∈ (univ.erase r₀).powerset, ∑ L ∈ ((univ.erase r₀) \ S).powerset,
      ((-2 : ℤ) ^ S.card * Q b m S) * ((-2) ^ L.card *
        ((4 * m - (S.card + L.card)).factorial : ℤ) * p m L.card) =
      (-2) ^ S.card * Q b m S * W m (4 * m - 1 - S.card) := by
    intro S hS
    have hSc := card_le_card (mem_powerset.1 hS)
    rw [hU] at hSc
    have hm : 1 ≤ m := by
      have : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨r₀⟩
      rw [h.card] at this; omega
    rw [← mul_sum]
    congr 1
    rw [sum_powerset_apply_card (fun l => (-2 : ℤ) ^ l *
      ((4 * m - (S.card + l)).factorial : ℤ) * p m l), card_sdiff_of_subset (mem_powerset.1 hS),
      hU, W]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl
    rw [nsmul_eq_mul, show 4 * m - (S.card + l) = 4 * m - 1 - S.card + 1 - l by omega]
  rw [sum_congr rfl e3, sum_powerset, hU]
  refine sum_congr rfl fun s _ => ?_
  rw [q, mul_sum, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [(mem_powersetCard.1 hS).2]

/-! ## Two-adic size of the weights -/

lemma dvd_of_odd_mul {k : ℕ} {o x : ℤ} (ho : Odd o) (h : (2 : ℤ) ^ k ∣ o * x) :
    (2 : ℤ) ^ k ∣ x := by
  obtain ⟨t, rfl⟩ := ho
  have hc : IsCoprime (2 : ℤ) (2 * t + 1) := ⟨-t, 1, by ring⟩
  exact (hc.pow_left (m := k)).dvd_of_dvd_mul_left h

lemma factorial_two_part (l : ℕ) : ∃ a o : ℕ, Odd o ∧ l.factorial = 2 ^ a * o ∧ (1 ≤ l → a < l) := by
  obtain ⟨a, o, ho, h⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_ne_zero l)
  refine ⟨a, o, ho, h, fun hl => ?_⟩
  have h1 := Nat.emultiplicity_two_factorial_lt (n := l) (by omega)
  have h2 : (a : ℕ∞) ≤ emultiplicity 2 l.factorial :=
    le_emultiplicity_of_pow_dvd (by rw [h]; exact dvd_mul_right _ _)
  exact_mod_cast h2.trans_lt h1

/-- The terms of the weight, without the linear factor. -/
def A (m z l : ℕ) : ℤ := (z.descFactorial (z - l) : ℤ) * (-2) ^ l * p m l

lemma A_zero (m z : ℕ) : A m z 0 = (z.factorial : ℤ) := by
  simp [A, p, Nat.descFactorial_self]

lemma W_eq_A (m z : ℕ) : W m z = ∑ l ∈ range (z + 1), ((z : ℤ) + 1 - l) * A m z l := by
  rw [W]
  refine sum_congr rfl fun l hl => ?_
  have hlz : l ≤ z := by rw [mem_range] at hl; omega
  have e1 : z.descFactorial (z - l) = (z - l).factorial * z.choose l := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hlz]
  have e2 : (z + 1 - l).factorial = (z + 1 - l) * (z - l).factorial := by
    rw [show z + 1 - l = (z - l) + 1 by omega, Nat.factorial_succ]
  have e3 : ((z + 1 - l : ℕ) : ℤ) = (z : ℤ) + 1 - l := by
    push_cast [show l ≤ z + 1 by omega]; ring
  rw [A, e1, e2]
  push_cast [e3]
  ring

lemma A_succ (m z l : ℕ) (hl : l + 1 ≤ z) :
    ((l : ℤ) + 1) * A m z (l + 1) =
      -(4 * m * A m z l) - 4 * m * (if l = 0 then 0 else A m z (l - 1)) := by
  have e1 : ((l : ℤ) + 1) * (z.descFactorial (z - (l + 1)) : ℤ) = z.descFactorial (z - l) := by
    have : z - l = (z - (l + 1)) + 1 := by omega
    rw [this, Nat.descFactorial_succ, show z - (z - (l + 1)) = l + 1 by omega]
    push_cast; ring
  have key : ((l : ℤ) + 1) * A m z (l + 1) =
      (z.descFactorial (z - l) : ℤ) * (-2) ^ (l + 1) * p m (l + 1) := by
    rw [A, ← e1]; ring
  rw [key]
  rcases l with _ | l
  · rw [ite_eq_left rfl, p_succ, A]
    simp
    ring
  · rw [ite_eq_right (by omega), p_succ, A, A]
    have e2 : ((l : ℤ) + 1) * (z.descFactorial (z - (l + 1)) : ℤ) = z.descFactorial (z - l) := by
      have : z - l = (z - (l + 1)) + 1 := by omega
      rw [this, Nat.descFactorial_succ, show z - (z - (l + 1)) = l + 1 by omega]
      push_cast; ring
    simp only [Nat.add_sub_cancel]
    rw [← e2]
    push_cast
    ring

/-- Partial sums of `A`. -/
def S (m z k : ℕ) : ℤ := ∑ l ∈ range k, A m z l

lemma sum_mul_A (m z : ℕ) : ∑ l ∈ range (z + 1), (l : ℤ) * A m z l =
    -(4 * m * (S m z z + S m z (z - 1))) := by
  rw [sum_range_succ']
  have h : ∀ l ∈ range z, ((l + 1 : ℕ) : ℤ) * A m z (l + 1) =
      -(4 * m * A m z l) - 4 * m * (if l = 0 then 0 else A m z (l - 1)) := by
    intro l hl
    rw [mem_range] at hl
    rw [← A_succ m z l (by omega)]
    push_cast; ring
  rw [sum_congr rfl h, sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum]
  have h2 : ∑ l ∈ range z, (if l = 0 then 0 else A m z (l - 1)) = S m z (z - 1) := by
    rcases z with _ | z
    · simp [S]
    · rw [sum_range_succ', S]
      simp
  rw [h2]
  simp only [S]
  push_cast
  ring

lemma W_eq_S (m z : ℕ) : W m z =
    ((z : ℤ) + 1) * S m z (z + 1) + 4 * m * (S m z z + S m z (z - 1)) := by
  have h : ∑ l ∈ range (z + 1), ((z : ℤ) + 1 - l) * A m z l =
      ((z : ℤ) + 1) * ∑ l ∈ range (z + 1), A m z l - ∑ l ∈ range (z + 1), (l : ℤ) * A m z l := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by ring
  rw [W_eq_A, h, sum_mul_A]
  simp only [S]
  ring

lemma A_dvd (m : ℕ) {z l vz oz : ℕ} (hz : z.factorial = 2 ^ vz * oz) (hl : 1 ≤ l)
    (hlz : l ≤ z) : (2 : ℤ) ^ (vz + 1) ∣ A m z l := by
  obtain ⟨a, o, ho, hlf, hal⟩ := factorial_two_part l
  have hal := hal hl
  have h1 : l.factorial * z.descFactorial (z - l) = z.factorial := by
    have := Nat.factorial_mul_descFactorial (n := z) (k := z - l) (by omega)
    rwa [show z - (z - l) = l by omega] at this
  have h2 : (2 : ℤ) ^ vz ∣ (o : ℤ) * (2 ^ a * z.descFactorial (z - l)) := by
    refine ⟨oz, ?_⟩
    have : (l.factorial : ℤ) * z.descFactorial (z - l) = 2 ^ vz * oz := by
      exact_mod_cast h1.trans hz
    rw [hlf] at this
    push_cast at this
    rw [← this]; ring
  have h3 := dvd_of_odd_mul (by exact_mod_cast ho) h2
  have e : A m z l = (2 ^ a * (z.descFactorial (z - l) : ℤ)) * 2 * (2 ^ (l - (a + 1)) * (-1) ^ l * p m l) := by
    have : (-2 : ℤ) ^ l = 2 ^ a * 2 * 2 ^ (l - (a + 1)) * (-1) ^ l := by
      rw [← pow_succ, ← pow_add, show a + 1 + (l - (a + 1)) = l by omega, ← mul_pow]
      norm_num
    rw [A, this]; ring
  rw [e, pow_succ]
  exact Dvd.dvd.mul_right (mul_dvd_mul_right h3 2) _

lemma S_odd (m : ℕ) {z vz oz : ℕ} (hoz : Odd oz) (hz : z.factorial = 2 ^ vz * oz) {k : ℕ}
    (hk : 1 ≤ k) (hkz : k ≤ z + 1) : ∃ c : ℤ, Odd c ∧ S m z k = 2 ^ vz * c := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h : (2 : ℤ) ^ (vz + 1) ∣ ∑ l ∈ range k, A m z (l + 1) :=
    dvd_sum fun l hl => by
      rw [mem_range] at hl
      exact A_dvd m hz (by omega) (by omega)
  obtain ⟨y, hy⟩ := h
  refine ⟨oz + 2 * y, ?_, ?_⟩
  · have : Odd (oz : ℤ) := by exact_mod_cast hoz
    exact this.add_even ⟨y, by ring⟩
  · rw [S, sum_range_succ', hy, A_zero, hz]
    push_cast
    ring

lemma W_dvd (m : ℕ) {s vz oz e : ℕ} (hs : s + 1 ≤ 4 * m) (hoz : Odd oz)
    (hz : (4 * m - 1 - s).factorial = 2 ^ vz * oz) (hem : 2 ^ e ∣ 4 * m) (hes : 2 ^ e ∣ s) :
    (2 : ℤ) ^ (vz + e) ∣ W m (4 * m - 1 - s) := by
  have hS : ∀ k, k ≤ 4 * m - 1 - s + 1 → (2 : ℤ) ^ vz ∣ S m (4 * m - 1 - s) k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [S]
    · obtain ⟨c, -, hc⟩ := S_odd m hoz hz hk0 hk
      rw [hc]; exact dvd_mul_right _ _
  have hc4 : (2 : ℤ) ^ e ∣ 4 * m := by exact_mod_cast hem
  have hcs : (2 : ℤ) ^ e ∣ (s : ℤ) := by exact_mod_cast hes
  have hz1 : (((4 * m - 1 - s : ℕ) : ℤ) + 1) = 4 * m - s := by
    rw [Nat.sub_sub]; push_cast [show 1 + s ≤ 4 * m by omega]; ring
  rw [W_eq_S, hz1, pow_add, mul_comm ((2 : ℤ) ^ vz)]
  refine dvd_add (mul_dvd_mul (dvd_sub hc4 hcs) (hS _ (by omega))) ?_
  exact mul_dvd_mul hc4 (dvd_add (hS _ (by omega)) (hS _ (by omega)))

/-! ## The main theorem for normalised data -/

/-- The condition under which the terms with `s ≥ 6` do not disturb the main term: the power of
two in the `s`-th term exceeds the one in `n (n-1) ... (n-s)`. -/
def Terms (b : α → α → ℤ) (m : ℕ) (r₀ : α) : Prop :=
  ∀ s, 6 ≤ s → s + 1 ≤ 4 * m → ∃ e₁ e₂ : ℕ, (2 : ℤ) ^ e₁ ∣ q b m r₀ s ∧ 2 ^ e₂ ∣ 4 * m ∧
    2 ^ e₂ ∣ s ∧ ¬ 2 ^ (s + e₁ + e₂) ∣ (4 * m).descFactorial (s + 1)

/-- Every term with `s ≥ 1` is divisible by one more power of two than `n!`. -/
lemma Data.term_dvd {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m)
    (hterms : Terms b m r₀) {v : ℕ} (hv : 2 ^ v ∣ (4 * m).factorial) {s : ℕ} (hs1 : 1 ≤ s)
    (hs : s + 1 ≤ 4 * m) :
    (2 : ℤ) ^ (v + 1) ∣ (-2) ^ s * q b m r₀ s * W m (4 * m - 1 - s) := by
  obtain ⟨vz, oz, hoz, hz⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.factorial_ne_zero (4 * m - 1 - s))
  have hfac : (4 * m).factorial = (4 * m - 1 - s).factorial * (4 * m).descFactorial (s + 1) := by
    rw [← Nat.factorial_mul_descFactorial hs, show 4 * m - (s + 1) = 4 * m - 1 - s by omega]
  have hozZ : Odd (oz : ℤ) := by exact_mod_cast hoz
  -- `2 ^ v` divides `2 ^ vz` times the falling factorial
  have hvd : (2 : ℤ) ^ v ∣ 2 ^ vz * ((4 * m).descFactorial (s + 1) : ℤ) := by
    refine dvd_of_odd_mul hozZ ?_
    have : (2 : ℤ) ^ v ∣ ((4 * m).factorial : ℤ) := by exact_mod_cast hv
    rw [hfac, hz] at this
    push_cast at this
    have e : (oz : ℤ) * (2 ^ vz * ((4 * m).descFactorial (s + 1) : ℤ)) =
        2 ^ vz * oz * ((4 * m).descFactorial (s + 1) : ℤ) := by ring
    rw [e]; exact this
  rcases Nat.lt_or_ge s 3 with hs3 | hs3
  · rw [h.q_small hs1 (by omega)]; simp
  rcases Nat.lt_or_ge s 6 with hs6 | hs6
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [h.q_block hs3 (by omega)]
    have hs345 : s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases hs345 with rfl | rfl | rfl
    · -- `s = 3`
      obtain ⟨w, hw⟩ := W_dvd (e := 0) _ hs hoz hz (one_dvd _) (one_dvd _)
      rw [hw]
      have hd : ((4 * (k + 1)).descFactorial (3 + 1) : ℤ) =
          8 * (k + 1) * ((4 * k + 3) * (2 * k + 1) * (4 * k + 1)) := by
        have : (4 * (k + 1)).descFactorial 4 =
            (4 * (k + 1) - 3) * ((4 * (k + 1) - 2) * ((4 * (k + 1) - 1) * ((4 * (k + 1) - 0) * 1))) := rfl
        rw [show 3 + 1 = 4 from rfl, this, show 4 * (k + 1) - 3 = 4 * k + 1 by omega,
          show 4 * (k + 1) - 2 = 4 * k + 2 by omega, show 4 * (k + 1) - 1 = 4 * k + 3 by omega,
          Nat.sub_zero]
        push_cast; ring
      have hch : 3 * ((2 * (k + 1)).choose 3 : ℤ) = 2 * (k + 1) * (2 * k + 1) * k := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 * (k + 1)) 3
        have h2 : (2 * (k + 1)).descFactorial 3 =
            (2 * (k + 1) - 2) * ((2 * (k + 1) - 1) * ((2 * (k + 1) - 0) * 1)) := rfl
        rw [h2, show 2 * (k + 1) - 2 = 2 * k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
          Nat.sub_zero, show Nat.factorial 3 = 6 from rfl] at h1
        have h3 : (2 * k * ((2 * k + 1) * (2 * (k + 1) * 1)) : ℤ) =
            6 * ((2 * (k + 1)).choose 3 : ℤ) := by exact_mod_cast h1
        linarith
      rw [hd] at hvd
      have hvd2 : (2 : ℤ) ^ v ∣ 2 ^ vz * (8 * (k + 1)) := by
        refine dvd_of_odd_mul (o := (4 * k + 3) * (2 * k + 1) * (4 * k + 1)) ?_ ?_
        · refine Odd.mul (Odd.mul ⟨2 * k + 1, by ring⟩ ⟨k, by ring⟩) ⟨2 * k, by ring⟩
        · have e : ((4 * k + 3) * (2 * k + 1) * (4 * k + 1) : ℤ) * (2 ^ vz * (8 * (k + 1))) =
            2 ^ vz * (8 * (k + 1) * ((4 * k + 3) * (2 * k + 1) * (4 * k + 1))) := by ring
          rw [e]; exact hvd
      obtain ⟨y, hy⟩ := hvd2
      refine dvd_of_odd_mul (o := 3) ⟨1, by norm_num⟩ ?_
      refine ⟨-(2 * y * (2 * k + 1) * k * ((4 * (k + 1) - 1 : ℕ) : ℤ) * w), ?_⟩
      rw [show (3 - 1 : ℕ) = 2 from rfl, show Nat.factorial 2 = 2 from rfl, pow_succ]
      push_cast
      linear_combination (-16 * ((4 * (k + 1) - 1 : ℕ) : ℤ) * 2 ^ vz * w) * hch
        - (4 * (2 * k + 1) * k * ((4 * (k + 1) - 1 : ℕ) : ℤ) * w) * hy
    · -- `s = 4`
      obtain ⟨w, hw⟩ := W_dvd (e := 2) _ hs hoz hz (dvd_mul_right _ _) (by norm_num)
      rw [hw]
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hd : ((4 * (k + 1 + 1)).descFactorial (4 + 1) : ℤ) =
          32 * (k + 2) * (k + 1) * ((4 * k + 7) * (2 * k + 3) * (4 * k + 5)) := by
        have : (4 * (k + 1 + 1)).descFactorial 5 = (4 * (k + 1 + 1) - 4) *
            ((4 * (k + 1 + 1) - 3) * ((4 * (k + 1 + 1) - 2) * ((4 * (k + 1 + 1) - 1) *
              ((4 * (k + 1 + 1) - 0) * 1)))) := rfl
        rw [show 4 + 1 = 5 from rfl, this, show 4 * (k + 1 + 1) - 4 = 4 * (k + 1) by omega,
          show 4 * (k + 1 + 1) - 3 = 4 * k + 5 by omega,
          show 4 * (k + 1 + 1) - 2 = 4 * k + 6 by omega,
          show 4 * (k + 1 + 1) - 1 = 4 * k + 7 by omega, Nat.sub_zero]
        push_cast; ring
      have hch : 6 * ((2 * (k + 1 + 1)).choose 4 : ℤ) =
          (k + 2) * (2 * k + 3) * (k + 1) * (2 * k + 1) := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 * (k + 1 + 1)) 4
        have h2 : (2 * (k + 1 + 1)).descFactorial 4 = (2 * (k + 1 + 1) - 3) *
            ((2 * (k + 1 + 1) - 2) * ((2 * (k + 1 + 1) - 1) * ((2 * (k + 1 + 1) - 0) * 1))) := rfl
        rw [h2, show 2 * (k + 1 + 1) - 3 = 2 * k + 1 by omega,
          show 2 * (k + 1 + 1) - 2 = 2 * (k + 1) by omega,
          show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega, Nat.sub_zero,
          show Nat.factorial 4 = 24 from rfl] at h1
        have h3 : ((2 * k + 1) * (2 * (k + 1) * ((2 * k + 3) * (2 * (k + 1 + 1) * 1))) : ℤ) =
            24 * ((2 * (k + 1 + 1)).choose 4 : ℤ) := by exact_mod_cast h1
        linarith
      rw [hd] at hvd
      have hvd2 : (2 : ℤ) ^ v ∣ 2 ^ vz * (32 * (k + 2) * (k + 1)) := by
        refine dvd_of_odd_mul (o := (4 * k + 7) * (2 * k + 3) * (4 * k + 5)) ?_ ?_
        · refine Odd.mul (Odd.mul ⟨2 * k + 3, by ring⟩ ⟨k + 1, by ring⟩) ⟨2 * k + 2, by ring⟩
        · have e : ((4 * k + 7) * (2 * k + 3) * (4 * k + 5) : ℤ) *
              (2 ^ vz * (32 * (k + 2) * (k + 1))) =
            2 ^ vz * (32 * (k + 2) * (k + 1) * ((4 * k + 7) * (2 * k + 3) * (4 * k + 5))) := by ring
          rw [e]; exact hvd
      obtain ⟨y, hy⟩ := hvd2
      refine ⟨-(y * (2 * k + 3) * (2 * k + 1) * ((4 * (k + 1 + 1) - 1 : ℕ) : ℤ) * w), ?_⟩
      rw [show (4 - 1 : ℕ) = 3 from rfl, show Nat.factorial 3 = 6 from rfl, pow_succ, pow_add]
      push_cast
      linear_combination (-64 * ((4 * (k + 1 + 1) - 1 : ℕ) : ℤ) * 2 ^ vz * w) * hch
        - (2 * (2 * k + 3) * (2 * k + 1) * ((4 * (k + 1 + 1) - 1 : ℕ) : ℤ) * w) * hy
    · -- `s = 5`
      obtain ⟨w, hw⟩ := W_dvd (e := 0) _ hs hoz hz (one_dvd _) (one_dvd _)
      rw [hw]
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hd : ((4 * (k + 1 + 1)).descFactorial (5 + 1) : ℤ) =
          32 * (k + 2) * (k + 1) * ((4 * k + 7) * (2 * k + 3) * (4 * k + 5) * (4 * k + 3)) := by
        have : (4 * (k + 1 + 1)).descFactorial 6 = (4 * (k + 1 + 1) - 5) *
            ((4 * (k + 1 + 1) - 4) * ((4 * (k + 1 + 1) - 3) * ((4 * (k + 1 + 1) - 2) *
              ((4 * (k + 1 + 1) - 1) * ((4 * (k + 1 + 1) - 0) * 1))))) := rfl
        rw [show 5 + 1 = 6 from rfl, this, show 4 * (k + 1 + 1) - 5 = 4 * k + 3 by omega,
          show 4 * (k + 1 + 1) - 4 = 4 * (k + 1) by omega,
          show 4 * (k + 1 + 1) - 3 = 4 * k + 5 by omega,
          show 4 * (k + 1 + 1) - 2 = 4 * k + 6 by omega,
          show 4 * (k + 1 + 1) - 1 = 4 * k + 7 by omega, Nat.sub_zero]
        push_cast; ring
      have hch : 15 * ((2 * (k + 1 + 1)).choose 5 : ℤ) =
          (k + 2) * (2 * k + 3) * (k + 1) * (2 * k + 1) * k := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 * (k + 1 + 1)) 5
        have h2 : (2 * (k + 1 + 1)).descFactorial 5 = (2 * (k + 1 + 1) - 4) *
            ((2 * (k + 1 + 1) - 3) * ((2 * (k + 1 + 1) - 2) * ((2 * (k + 1 + 1) - 1) *
              ((2 * (k + 1 + 1) - 0) * 1)))) := rfl
        rw [h2, show 2 * (k + 1 + 1) - 4 = 2 * k by omega,
          show 2 * (k + 1 + 1) - 3 = 2 * k + 1 by omega,
          show 2 * (k + 1 + 1) - 2 = 2 * (k + 1) by omega,
          show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega, Nat.sub_zero,
          show Nat.factorial 5 = 120 from rfl] at h1
        have h3 : (2 * k * ((2 * k + 1) * (2 * (k + 1) * ((2 * k + 3) * (2 * (k + 1 + 1) * 1)))) : ℤ) =
            120 * ((2 * (k + 1 + 1)).choose 5 : ℤ) := by exact_mod_cast h1
        linarith
      rw [hd] at hvd
      have hvd2 : (2 : ℤ) ^ v ∣ 2 ^ vz * (32 * (k + 2) * (k + 1)) := by
        refine dvd_of_odd_mul
          (o := (4 * k + 7) * (2 * k + 3) * (4 * k + 5) * (4 * k + 3)) ?_ ?_
        · exact Odd.mul (Odd.mul (Odd.mul ⟨2 * k + 3, by ring⟩ ⟨k + 1, by ring⟩)
            ⟨2 * k + 2, by ring⟩) ⟨2 * k + 1, by ring⟩
        · have e : ((4 * k + 7) * (2 * k + 3) * (4 * k + 5) * (4 * k + 3) : ℤ) *
              (2 ^ vz * (32 * (k + 2) * (k + 1))) =
            2 ^ vz * (32 * (k + 2) * (k + 1) *
              ((4 * k + 7) * (2 * k + 3) * (4 * k + 5) * (4 * k + 3))) := by ring
          rw [e]; exact hvd
      obtain ⟨y, hy⟩ := hvd2
      refine dvd_of_odd_mul (o := 15) ⟨7, by norm_num⟩ ?_
      refine ⟨-(12 * y * (2 * k + 3) * (2 * k + 1) * k * ((4 * (k + 1 + 1) - 1 : ℕ) : ℤ) * w), ?_⟩
      rw [show (5 - 1 : ℕ) = 4 from rfl, show Nat.factorial 4 = 24 from rfl, pow_succ]
      push_cast
      linear_combination (-768 * ((4 * (k + 1 + 1) - 1 : ℕ) : ℤ) * 2 ^ vz * w) * hch
        - (24 * (2 * k + 3) * (2 * k + 1) * k * ((4 * (k + 1 + 1) - 1 : ℕ) : ℤ) * w) * hy
  · -- `s ≥ 6`: the arithmetic condition
    obtain ⟨e₁, e₂, hq, hem, hes, hstar⟩ := hterms s hs6 hs
    have hW := W_dvd m hs hoz hz hem hes
    have hne : (4 * m).descFactorial (s + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    obtain ⟨a, o1, ho1, ha⟩ := Nat.exists_eq_two_pow_mul_odd hne
    have hlt : a + 1 ≤ s + e₁ + e₂ := by
      by_contra hcon
      exact hstar (by rw [ha]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _)
    have hva : (2 : ℤ) ^ v ∣ 2 ^ (vz + a) := by
      refine dvd_of_odd_mul (o := (o1 : ℤ)) (by exact_mod_cast ho1) ?_
      rw [ha] at hvd
      push_cast at hvd
      have e : (o1 : ℤ) * 2 ^ (vz + a) = 2 ^ vz * (2 ^ a * o1) := by rw [pow_add]; ring
      rw [e]; exact hvd
    have hva2 : (2 : ℤ) ^ (v + 1) ∣ 2 ^ (vz + (s + e₁ + e₂)) := by
      rw [show vz + (s + e₁ + e₂) = (vz + a) + 1 + (s + e₁ + e₂ - (a + 1)) by
        omega, pow_add _ (vz + a + 1), pow_succ, pow_succ]
      exact Dvd.dvd.mul_right (mul_dvd_mul_right hva 2) _
    refine hva2.trans ?_
    have e : (2 : ℤ) ^ (vz + (s + e₁ + e₂)) = 2 ^ s * 2 ^ e₁ * 2 ^ (vz + e₂) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [e]
    refine mul_dvd_mul (mul_dvd_mul ?_ hq) hW
    exact ⟨(-1) ^ s, by rw [← mul_pow]; norm_num⟩

/-- **Main theorem, normalised form.**  The permanent and `n!` have the same power of two. -/
theorem Data.permanent_two_part {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m)
    (hterms : Terms b m r₀) : ∃ (v : ℕ) (c : ℤ) (o : ℕ), Odd c ∧ Odd o ∧
      (Matrix.of fun i j => 1 - 2 * b i j).permanent = 2 ^ v * c ∧
      (4 * m).factorial = 2 ^ v * o := by
  have hm : 1 ≤ m := by
    have : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨r₀⟩
    rw [h.card] at this; omega
  obtain ⟨vz, oz, hoz, hz⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_ne_zero (4 * m - 1))
  obtain ⟨t, o1, ho1, ht⟩ := Nat.exists_eq_two_pow_mul_odd (show 4 * m ≠ 0 by omega)
  have hfac : (4 * m).factorial = 2 ^ (t + vz) * (o1 * oz) := by
    have : (4 * m).factorial = (4 * m) * (4 * m - 1).factorial := by
      conv_lhs => rw [show 4 * m = (4 * m - 1) + 1 by omega, Nat.factorial_succ]
      rw [show 4 * m - 1 + 1 = 4 * m by omega]
    rw [this, hz, pow_add]
    nth_rewrite 1 [ht]
    ring
  -- the main term
  have hW : ∃ c : ℤ, Odd c ∧ W m (4 * m - 1) = 2 ^ (t + vz) * c := by
    obtain ⟨c1, hc1, e1⟩ := S_odd m hoz hz (k := 4 * m - 1 + 1) (by omega) (by omega)
    obtain ⟨c2, hc2, e2⟩ := S_odd m hoz hz (k := 4 * m - 1) (by omega) (by omega)
    obtain ⟨c3, hc3, e3⟩ := S_odd m hoz hz (k := 4 * m - 1 - 1) (by omega) (by omega)
    have hz1 : (((4 * m - 1 : ℕ) : ℤ) + 1) = 4 * m := by
      push_cast [show 1 ≤ 4 * m by omega]; ring
    have htZ : (4 * m : ℤ) = 2 ^ t * o1 := by exact_mod_cast ht
    refine ⟨o1 * (c1 + (c2 + c3)), ?_, ?_⟩
    · have : Odd (o1 : ℤ) := by exact_mod_cast ho1
      exact this.mul (hc1.add_even (hc2.add_odd hc3))
    · rw [W_eq_S, hz1, e1, e2, e3, htZ, pow_add]; ring
  obtain ⟨c, hc, hWc⟩ := hW
  -- the remaining terms
  have hrest : (2 : ℤ) ^ (t + vz + 1) ∣ ∑ s ∈ range (4 * m - 1),
      (-2) ^ (s + 1) * q b m r₀ (s + 1) * W m (4 * m - 1 - (s + 1)) := by
    refine dvd_sum fun s hs => ?_
    rw [mem_range] at hs
    exact h.term_dvd hterms (by rw [hfac]; exact dvd_mul_right _ _) (by omega) (by omega)
  obtain ⟨y, hy⟩ := hrest
  refine ⟨t + vz, c + 2 * y, o1 * oz, hc.add_even ⟨y, by ring⟩, ho1.mul hoz, ?_, hfac⟩
  rw [h.permanent_eq, sum_range_succ', hy, q_zero, Nat.sub_zero, hWc, pow_succ]
  ring

/-! ## Counting lemmas -/

section Count
omit [Fintype α]

/-- Choosing a `k`-subset of `Z` is choosing its parts inside and outside `X`. -/
lemma sum_powersetCard_split (Z X : Finset α) (k : ℕ) (Ψ : Finset α → ℤ) :
    ∑ C ∈ powersetCard k Z, Ψ C = ∑ i ∈ range (k + 1),
      ∑ A ∈ powersetCard i (Z ∩ X), ∑ B ∈ powersetCard (k - i) (Z \ X), Ψ (A ∪ B) := by
  have h : ∀ i, ∑ A ∈ powersetCard i (Z ∩ X), ∑ B ∈ powersetCard (k - i) (Z \ X), Ψ (A ∪ B) =
      ∑ c ∈ powersetCard i (Z ∩ X) ×ˢ powersetCard (k - i) (Z \ X), Ψ (c.1 ∪ c.2) :=
    fun i => (sum_product' _ _ (fun A B => Ψ (A ∪ B))).symm
  have hunion : ∀ C : Finset α, C ∩ X ∪ C \ X = C := by
    intro C
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  rw [sum_congr rfl fun i _ => h i, sum_sigma']
  refine sum_bij' (fun C _ => ⟨(C ∩ X).card, (C ∩ X, C \ X)⟩) (fun c _ => c.2.1 ∪ c.2.2)
    ?_ ?_ ?_ ?_ ?_
  · intro C hC
    obtain ⟨hC1, hC2⟩ := mem_powersetCard.1 hC
    have hc : (C ∩ X).card + (C \ X).card = k := by rw [card_inter_add_card_sdiff, hC2]
    simp only [mem_sigma, mem_range, mem_product, mem_powersetCard]
    refine ⟨by omega, ⟨inter_subset_inter hC1 (Subset.refl _), ?_⟩,
      sdiff_subset_sdiff hC1 (Subset.refl _), by omega⟩
    trivial
  · rintro ⟨i, A, B⟩ hc
    simp only [mem_sigma, mem_range, mem_product, mem_powersetCard] at hc
    obtain ⟨hi, ⟨hA1, hA2⟩, hB1, hB2⟩ := hc
    have hd : Disjoint A B := by
      rw [disjoint_left]
      intro x hxA hxB
      exact (mem_sdiff.1 (hB1 hxB)).2 (mem_inter.1 (hA1 hxA)).2
    rw [mem_powersetCard, card_union_of_disjoint hd]
    exact ⟨union_subset (hA1.trans inter_subset_left) (hB1.trans sdiff_subset), by omega⟩
  · intro C _
    exact hunion C
  · rintro ⟨i, A, B⟩ hc
    simp only [mem_sigma, mem_range, mem_product, mem_powersetCard] at hc
    obtain ⟨hi, ⟨hA1, hA2⟩, hB1, hB2⟩ := hc
    have e1 : (A ∪ B) ∩ X = A := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hX⟩
        · exact hx
        · exact absurd hX (mem_sdiff.1 (hB1 hx)).2
      · intro hx
        exact ⟨Or.inl hx, (mem_inter.1 (hA1 hx)).2⟩
    have e2 : (A ∪ B) \ X = B := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx | hx, hX⟩
        · exact absurd (mem_inter.1 (hA1 hx)).2 hX
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, (mem_sdiff.1 (hB1 hx)).2⟩
    simp only [e1, e2, hA2]
  · intro C _
    rw [hunion]

lemma sum_powersetCard_inter (Z X : Finset α) (k : ℕ) (φ : ℕ → ℤ) :
    ∑ C ∈ powersetCard k Z, φ (C ∩ X).card = ∑ i ∈ range (k + 1),
      ((Z ∩ X).card.choose i : ℤ) * ((Z \ X).card.choose (k - i) : ℤ) * φ i := by
  rw [sum_powersetCard_split Z X k]
  refine sum_congr rfl fun i _ => ?_
  have h : ∀ A ∈ powersetCard i (Z ∩ X), ∀ B ∈ powersetCard (k - i) (Z \ X),
      φ ((A ∪ B) ∩ X).card = φ i := by
    intro A hA B hB
    obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
    obtain ⟨hB1, -⟩ := mem_powersetCard.1 hB
    have e1 : (A ∪ B) ∩ X = A := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hX⟩
        · exact hx
        · exact absurd hX (mem_sdiff.1 (hB1 hx)).2
      · intro hx
        exact ⟨Or.inl hx, (mem_inter.1 (hA1 hx)).2⟩
    rw [e1, hA2]
  rw [sum_congr rfl fun A hA => sum_congr rfl fun B hB => h A hA B hB]
  simp only [sum_const, card_powersetCard, nsmul_eq_mul]
  ring

/-- Two-column count. -/
def d2 (k x e f : ℕ) : ℤ := ∑ i ∈ range (k + 1),
  (e.choose i : ℤ) * (f.choose (k - i) : ℤ) * ((x - i).choose 3 : ℤ)

lemma count_two (X Y : Finset α) (k : ℕ) :
    ∑ B ∈ powersetCard k Y, ((X \ B).card.choose 3 : ℤ) =
      d2 k X.card (Y ∩ X).card (Y \ X).card := by
  rw [d2, ← sum_powersetCard_inter Y X k (fun i => ((X.card - i).choose 3 : ℤ))]
  refine sum_congr rfl fun B _ => ?_
  rw [card_sdiff, inter_comm]

/-- Three-column count. -/
def d3 (x e f z11 z10 z01 z00 : ℕ) : ℤ := ∑ i ∈ range 4, ∑ u ∈ range (i + 1),
  ∑ y ∈ range (3 - i + 1), (z11.choose u : ℤ) * (z10.choose (i - u) : ℤ) *
    ((z01.choose y : ℤ) * (z00.choose (3 - i - y) : ℤ) * d2 3 (x - i) (e - u) (f - y))

lemma count_three (X Y Z : Finset α) :
    ∑ A ∈ powersetCard 3 Z, ∑ B ∈ powersetCard 3 (Y \ A), (((X \ A) \ B).card.choose 3 : ℤ) =
      d3 X.card (Y ∩ X).card (Y \ X).card ((Z ∩ X) ∩ Y).card ((Z ∩ X) \ Y).card
        ((Z \ X) ∩ Y).card ((Z \ X) \ Y).card := by
  have h1 : ∀ A ∈ powersetCard 3 Z, ∑ B ∈ powersetCard 3 (Y \ A),
      (((X \ A) \ B).card.choose 3 : ℤ) =
        d2 3 (X.card - (A ∩ X).card) ((Y ∩ X).card - (A ∩ (Y ∩ X)).card)
          ((Y \ X).card - (A ∩ (Y \ X)).card) := by
    intro A _
    rw [count_two, card_sdiff]
    congr 2
    · have : (Y \ A) ∩ (X \ A) = (Y ∩ X) \ A := by
        ext x; simp only [mem_inter, mem_sdiff]; tauto
      rw [this, card_sdiff]
    · have : (Y \ A) \ (X \ A) = (Y \ X) \ A := by
        ext x; simp only [mem_sdiff]; tauto
      rw [this, card_sdiff]
  rw [sum_congr rfl h1, sum_powersetCard_split Z X 3, d3]
  refine sum_congr rfl fun i _ => ?_
  have h2 : ∀ A ∈ powersetCard i (Z ∩ X), ∀ B ∈ powersetCard (3 - i) (Z \ X),
      d2 3 (X.card - ((A ∪ B) ∩ X).card) ((Y ∩ X).card - ((A ∪ B) ∩ (Y ∩ X)).card)
          ((Y \ X).card - ((A ∪ B) ∩ (Y \ X)).card) =
        d2 3 (X.card - i) ((Y ∩ X).card - (A ∩ Y).card) ((Y \ X).card - (B ∩ Y).card) := by
    intro A hA B hB
    obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
    obtain ⟨hB1, -⟩ := mem_powersetCard.1 hB
    have hAX : ∀ x ∈ A, x ∈ X := fun x hx => (mem_inter.1 (hA1 hx)).2
    have hBX : ∀ x ∈ B, x ∉ X := fun x hx => (mem_sdiff.1 (hB1 hx)).2
    have e1 : (A ∪ B) ∩ X = A := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hX⟩
        · exact hx
        · exact absurd hX (hBX x hx)
      · intro hx; exact ⟨Or.inl hx, hAX x hx⟩
    have e2 : (A ∪ B) ∩ (Y ∩ X) = A ∩ Y := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hY, hX⟩
        · exact ⟨hx, hY⟩
        · exact absurd hX (hBX x hx)
      · rintro ⟨hx, hY⟩; exact ⟨Or.inl hx, hY, hAX x hx⟩
    have e3 : (A ∪ B) ∩ (Y \ X) = B ∩ Y := by
      ext x; simp only [mem_inter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hx | hx, hY, hX⟩
        · exact absurd (hAX x hx) hX
        · exact ⟨hx, hY⟩
      · rintro ⟨hx, hY⟩; exact ⟨Or.inr hx, hY, hBX x hx⟩
    rw [e1, e2, e3, hA2]
  rw [sum_congr rfl fun A hA => sum_congr rfl fun B hB => h2 A hA B hB]
  have h3 : ∀ A ∈ powersetCard i (Z ∩ X), ∑ B ∈ powersetCard (3 - i) (Z \ X),
      d2 3 (X.card - i) ((Y ∩ X).card - (A ∩ Y).card) ((Y \ X).card - (B ∩ Y).card) =
      (fun u => ∑ y ∈ range (3 - i + 1), (((Z \ X) ∩ Y).card.choose y : ℤ) *
        (((Z \ X) \ Y).card.choose (3 - i - y) : ℤ) *
          d2 3 (X.card - i) ((Y ∩ X).card - u) ((Y \ X).card - y)) (A ∩ Y).card := by
    intro A _
    exact sum_powersetCard_inter (Z \ X) Y (3 - i)
      (fun y => d2 3 (X.card - i) ((Y ∩ X).card - (A ∩ Y).card) ((Y \ X).card - y))
  rw [sum_congr rfl h3]
  refine (sum_powersetCard_inter (Z ∩ X) Y i (fun u => ∑ y ∈ range (3 - i + 1),
    (((Z \ X) ∩ Y).card.choose y : ℤ) * (((Z \ X) \ Y).card.choose (3 - i - y) : ℤ) *
      d2 3 (X.card - i) ((Y ∩ X).card - u) ((Y \ X).card - y))).trans ?_
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]

lemma sum_powersetCard_swap (R : Finset α) (a c : ℕ) (F : Finset α → Finset α → ℤ) :
    ∑ S ∈ powersetCard (a + c) R, ∑ A ∈ powersetCard a S, F A (S \ A) =
      ∑ A ∈ powersetCard a R, ∑ C ∈ powersetCard c (R \ A), F A C := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, p.1 \ p.2⟩) (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, A⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    refine ⟨⟨h3.trans h1, h4⟩, sdiff_subset_sdiff h1 (Subset.refl _), ?_⟩
    rw [card_sdiff_of_subset h3]; omega
  · rintro ⟨A, C⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hd : Disjoint A C := disjoint_sdiff.mono_right h3
    refine ⟨⟨union_subset h1 (h3.trans sdiff_subset), ?_⟩, subset_union_left, h2⟩
    rw [card_union_of_disjoint hd]; omega
  · rintro ⟨S, A⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    simp [union_sdiff_of_subset h.2.1]
  · rintro ⟨A, C⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    have hd : Disjoint A C := disjoint_sdiff.mono_right h.2.1
    simp [union_sdiff_cancel_left hd]
  · rintro ⟨S, A⟩ h
    rfl

end Count

/-! ## Extra divisibility for small row sets -/

/-- The number of common ones of the rows of `A`. -/
def M (b : α → α → ℤ) (A : Finset α) : ℤ := ∑ j, ∏ k ∈ A, b k j

/-- The support of column `j`. -/
def supp (b : α → α → ℤ) (j : α) : Finset α := univ.filter fun i => b i j = 1

omit [DecidableEq α] in
lemma sum_col {b : α → α → ℤ} (hzo : ∀ i j, b i j = 0 ∨ b i j = 1) {U : Finset α} {j : α}
    (hU : supp b j ⊆ U) (k : ℕ) (φ : Finset α → ℤ) (D : Finset α) [DecidableEq α] :
    ∑ A ∈ powersetCard k (U \ D), (∏ i ∈ A, b i j) * φ A =
      ∑ A ∈ powersetCard k (supp b j \ D), φ A := by
  symm
  have hsub : powersetCard k (supp b j \ D) ⊆ powersetCard k (U \ D) :=
    powersetCard_mono (sdiff_subset_sdiff hU (Subset.refl _))
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun A hA => ?_
    have : ∏ i ∈ A, b i j = 1 := prod_eq_one fun i hi =>
      (mem_filter.1 (mem_sdiff.1 ((mem_powersetCard.1 hA).1 hi)).1).2
    rw [this, one_mul]
  · intro A hA hA'
    have : ∃ i ∈ A, b i j ≠ 1 := by
      by_contra hcon
      push Not at hcon
      refine hA' (mem_powersetCard.2 ⟨fun i hi => mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hcon i hi⟩,
        (mem_sdiff.1 ((mem_powersetCard.1 hA).1 hi)).2⟩, (mem_powersetCard.1 hA).2⟩)
    obtain ⟨i, hi, hi1⟩ := this
    rw [prod_eq_zero hi ((hzo i j).resolve_right hi1), zero_mul]

lemma sum_M {b : α → α → ℤ} (hzo : ∀ i j, b i j = 0 ∨ b i j = 1) {U : Finset α}
    (hU : ∀ j, supp b j ⊆ U) (k : ℕ) (φ : Finset α → ℤ) (D : Finset α) :
    ∑ A ∈ powersetCard k (U \ D), M b A * φ A =
      ∑ j, ∑ A ∈ powersetCard k (supp b j \ D), φ A := by
  simp only [M, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_col hzo (hU j) k φ D

lemma sum_M_three {b : α → α → ℤ} (hzo : ∀ i j, b i j = 0 ∨ b i j = 1) {U : Finset α}
    (hU : ∀ j, supp b j ⊆ U) (D : Finset α) :
    ∑ A ∈ powersetCard 3 (U \ D), M b A = ∑ j, ((supp b j \ D).card.choose 3 : ℤ) := by
  have := sum_M hzo hU 3 (fun _ => 1) D
  simp only [mul_one] at this
  rw [this]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_one]

/-- `|S| Q(S)` as a sum over the block containing a marked row. -/
lemma Data.card_mul_Q {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {S : Finset α}
    (hS : r₀ ∉ S) : (S.card : ℤ) * Q b m S = ∑ A ∈ S.powerset, if 3 ≤ A.card then
      (-1) ^ (A.card - 1) * (A.card.factorial : ℤ) * M b A * Q b m (S \ A) else 0 := by
  have h1 : ∀ i ∈ S, Q b m S = ∑ T ∈ (S.erase i).powerset, if 2 ≤ T.card then
      (-1) ^ T.card * (T.card.factorial : ℤ) * N b i T * Q b m (S.erase i \ T) else 0 := by
    intro i hi
    have hi0 : i ≠ r₀ := fun hh => hS (hh ▸ hi)
    have := h.Q_rec (notMem_erase i S) hi0 (fun hh => hS (mem_of_mem_erase hh))
    rw [insert_erase hi, sum_filter] at this
    exact this
  have h2 : (S.card : ℤ) * Q b m S = ∑ _i ∈ S, Q b m S := by
    rw [sum_const, nsmul_eq_mul]
  rw [h2, sum_congr rfl h1, sum_pairs S (fun i T => if 2 ≤ T.card then
      (-1) ^ T.card * (T.card.factorial : ℤ) * N b i T * Q b m (S.erase i \ T) else 0)]
  refine sum_congr rfl fun A hA => ?_
  have hAS := mem_powerset.1 hA
  have h3 : ∀ i ∈ A, (if 2 ≤ (A.erase i).card then (-1) ^ (A.erase i).card *
      ((A.erase i).card.factorial : ℤ) * N b i (A.erase i) * Q b m (S.erase i \ A.erase i) else 0) =
      if 3 ≤ A.card then (-1) ^ (A.card - 1) * ((A.card - 1).factorial : ℤ) * M b A *
        Q b m (S \ A) else 0 := by
    intro i hi
    have hs : S.erase i \ A.erase i = S \ A := by
      ext x
      simp only [mem_sdiff, mem_erase]
      constructor
      · rintro ⟨⟨hx, hxR⟩, hh⟩
        exact ⟨hxR, fun hxT => hh ⟨hx, hxT⟩⟩
      · rintro ⟨hxR, hxT⟩
        exact ⟨⟨fun hh => hxT (hh ▸ hi), hxR⟩, fun hh => hxT hh.2⟩
    have hn : N b i (A.erase i) = M b A :=
      sum_congr rfl fun j _ => mul_prod_erase A (fun k => b k j) hi
    have hpos := card_pos.2 ⟨i, hi⟩
    rw [hs, hn, card_erase_of_mem hi]
    by_cases h3 : 3 ≤ A.card
    · rw [ite_eq_left h3, ite_eq_left (by omega)]
    · rw [ite_eq_right h3, ite_eq_right (by omega)]
  rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
  split_ifs with h4
  · have : (A.card : ℤ) * ((A.card - 1).factorial : ℤ) = (A.card.factorial : ℤ) := by
      obtain ⟨k, hk⟩ : ∃ k, A.card = k + 1 := ⟨A.card - 1, by omega⟩
      rw [hk, Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; ring
    rw [← this]; ring
  · rw [mul_zero]

lemma Data.Q_three {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {R : Finset α}
    (hR : r₀ ∉ R) (h1 : R.card = 3) : Q b m R = 2 * M b R := by
  rw [h.Q_block hR (by omega) (by omega), h1, M]; norm_num [Nat.factorial]

lemma Data.Q_four {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {R : Finset α}
    (hR : r₀ ∉ R) (h1 : R.card = 4) : Q b m R = -6 * M b R := by
  rw [h.Q_block hR (by omega) (by omega), h1, M]; norm_num [Nat.factorial]

lemma Data.Q_five {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {R : Finset α}
    (hR : r₀ ∉ R) (h1 : R.card = 5) : Q b m R = 24 * M b R := by
  rw [h.Q_block hR (by omega) (by omega), h1, M]; norm_num [Nat.factorial]

/-- `card_mul_Q` sorted by the size of the marked block. -/
lemma Data.card_mul_Q' {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {S : Finset α}
    (hS : r₀ ∉ S) : (S.card : ℤ) * Q b m S = ∑ k ∈ range (S.card + 1), if 3 ≤ k then
      (-1) ^ (k - 1) * (k.factorial : ℤ) * ∑ A ∈ powersetCard k S, M b A * Q b m (S \ A) else 0 := by
  rw [h.card_mul_Q hS, sum_powerset]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [mul_sum]
    refine sum_congr rfl fun A hA => ?_
    rw [(mem_powersetCard.1 hA).2, ite_eq_left hk]; ring
  · refine sum_eq_zero fun A hA => ?_
    rw [(mem_powersetCard.1 hA).2, ite_eq_right hk]

lemma Data.sum_MQ_zero {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {S : Finset α}
    (hS : r₀ ∉ S) {k : ℕ} (h1 : k + 1 = S.card ∨ k + 2 = S.card) :
    ∑ A ∈ powersetCard k S, M b A * Q b m (S \ A) = 0 := by
  refine sum_eq_zero fun A hA => ?_
  obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
  rw [h.Q_small (fun hh => hS (sdiff_subset hh)), mul_zero] <;>
    rw [card_sdiff_of_subset hA1] <;> omega

lemma sum_MQ_self (b : α → α → ℤ) (m : ℕ) {S : Finset α} {k : ℕ} (hk : S.card = k) :
    ∑ A ∈ powersetCard k S, M b A * Q b m (S \ A) = M b S := by
  subst hk
  rw [powersetCard_self, sum_singleton, sdiff_self, bot_eq_empty, Q_empty, mul_one]

/-- Sum over complementary pairs. -/
lemma Data.sum_MQ {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (_h : Data b r₀ c₀ m) {S : Finset α}
    {k : ℕ} {t : ℤ} (hq : ∀ A ∈ powersetCard k S, Q b m (S \ A) = t * M b (S \ A)) :
    ∑ A ∈ powersetCard k S, M b A * Q b m (S \ A) =
      t * ∑ A ∈ powersetCard k S, M b A * M b (S \ A) := by
  rw [mul_sum]
  exact sum_congr rfl fun A hA => by rw [hq A hA]; ring

lemma Data.Q_six {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {S : Finset α}
    (hS : r₀ ∉ S) (hc : S.card = 6) :
    Q b m S = -120 * M b S + 2 * ∑ A ∈ powersetCard 3 S, M b A * M b (S \ A) := by
  have h1 := h.card_mul_Q' hS
  have e3 := h.sum_MQ (S := S) (k := 3) (t := 2) fun A hA => by
    obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
    exact h.Q_three (fun hh => hS (sdiff_subset hh)) (by rw [card_sdiff_of_subset hA1]; omega)
  rw [hc] at h1
  simp only [sum_range_succ, sum_range_zero] at h1
  rw [e3, h.sum_MQ_zero hS (k := 4) (by omega), h.sum_MQ_zero hS (k := 5) (by omega),
    sum_MQ_self b m hc] at h1
  norm_num [Nat.factorial] at h1
  linarith

lemma Data.Q_seven {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {S : Finset α}
    (hS : r₀ ∉ S) (hc : S.card = 7) :
    7 * Q b m S = 5040 * M b S - 36 * ∑ A ∈ powersetCard 3 S, M b A * M b (S \ A)
      - 48 * ∑ A ∈ powersetCard 4 S, M b A * M b (S \ A) := by
  have h1 := h.card_mul_Q' hS
  have e3 := h.sum_MQ (S := S) (k := 3) (t := -6) fun A hA => by
    obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
    exact h.Q_four (fun hh => hS (sdiff_subset hh)) (by rw [card_sdiff_of_subset hA1]; omega)
  have e4 := h.sum_MQ (S := S) (k := 4) (t := 2) fun A hA => by
    obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
    exact h.Q_three (fun hh => hS (sdiff_subset hh)) (by rw [card_sdiff_of_subset hA1]; omega)
  rw [hc] at h1
  simp only [sum_range_succ, sum_range_zero] at h1
  rw [e3, e4, h.sum_MQ_zero hS (k := 5) (by omega), h.sum_MQ_zero hS (k := 6) (by omega),
    sum_MQ_self b m hc] at h1
  norm_num [Nat.factorial] at h1
  linarith

lemma Data.Q_nine {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {S : Finset α}
    (hS : r₀ ∉ S) (hc : S.card = 9) : ∃ y : ℤ, 9 * Q b m S = 16 * y +
      12 * ∑ A ∈ powersetCard 3 S, M b A * ∑ B ∈ powersetCard 3 (S \ A),
        M b B * M b ((S \ A) \ B) := by
  have h1 := h.card_mul_Q' hS
  have e3 : ∑ A ∈ powersetCard 3 S, M b A * Q b m (S \ A) =
      -120 * ∑ A ∈ powersetCard 3 S, M b A * M b (S \ A) +
      2 * ∑ A ∈ powersetCard 3 S, M b A * ∑ B ∈ powersetCard 3 (S \ A),
        M b B * M b ((S \ A) \ B) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
    rw [h.Q_six (fun hh => hS (sdiff_subset hh)) (by rw [card_sdiff_of_subset hA1]; omega)]
    ring
  have e4 := h.sum_MQ (S := S) (k := 4) (t := 24) fun A hA => by
    obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
    exact h.Q_five (fun hh => hS (sdiff_subset hh)) (by rw [card_sdiff_of_subset hA1]; omega)
  have e5 := h.sum_MQ (S := S) (k := 5) (t := -6) fun A hA => by
    obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
    exact h.Q_four (fun hh => hS (sdiff_subset hh)) (by rw [card_sdiff_of_subset hA1]; omega)
  have e6 := h.sum_MQ (S := S) (k := 6) (t := 2) fun A hA => by
    obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
    exact h.Q_three (fun hh => hS (sdiff_subset hh)) (by rw [card_sdiff_of_subset hA1]; omega)
  rw [hc] at h1
  simp only [sum_range_succ, sum_range_zero] at h1
  rw [e3, e4, e5, e6, h.sum_MQ_zero hS (k := 7) (by omega), h.sum_MQ_zero hS (k := 8) (by omega),
    sum_MQ_self b m hc] at h1
  norm_num [Nat.factorial] at h1
  refine ⟨-45 * ∑ A ∈ powersetCard 3 S, M b A * M b (S \ A)
    - 36 * ∑ A ∈ powersetCard 4 S, M b A * M b (S \ A)
    - 45 * ∑ A ∈ powersetCard 5 S, M b A * M b (S \ A)
    - 90 * ∑ A ∈ powersetCard 6 S, M b A * M b (S \ A) + 22680 * M b S, ?_⟩
  linarith

/-! ## The sums over columns -/

lemma Data.col_subset {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) (j : α) :
    supp b j ⊆ univ.erase r₀ := by
  intro i hi
  refine mem_erase.2 ⟨?_, mem_univ _⟩
  rintro rfl
  have := (mem_filter.1 hi).2
  rw [h.row0] at this
  exact zero_ne_one this

omit [DecidableEq α] in
lemma Data.col_zero {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) :
    supp b c₀ = ∅ := by
  ext i
  simp [supp, h.col0]

omit [DecidableEq α] in
lemma Data.card_col' {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {j : α}
    (hj : j ≠ c₀) : (supp b j).card = 2 * m := h.card_col hj

lemma Data.card_inter {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {j k : α}
    (hj : j ≠ c₀) (hk : k ≠ c₀) (hjk : j ≠ k) : (supp b j ∩ supp b k).card = m := by
  have h1 := h.cols j k hj hk hjk
  have h2 : ∀ i ∈ (univ : Finset α), b i j * b i k =
      if i ∈ supp b j ∩ supp b k then (1 : ℤ) else 0 := by
    intro i _
    rcases h.zo i j with h0 | h0 <;> rcases h.zo i k with h0' | h0' <;>
      simp [supp, h0, h0']
  rw [sum_congr rfl h2, sum_boole] at h1
  have h3 : univ.filter (fun i => i ∈ supp b j ∩ supp b k) = supp b j ∩ supp b k := by
    ext i; simp
  rw [h3] at h1
  exact_mod_cast h1

/-- Two columns: all possible values of the pair count. -/
lemma Data.pair_count {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {k : ℕ} {t : ℤ}
    (hk : 1 ≤ k) (h1 : t ∣ d2 k (2 * m) m m) (h2 : t ∣ d2 k (2 * m) (2 * m) 0) (j l : α) :
    t ∣ ∑ B ∈ powersetCard k (supp b j), ((supp b l \ B).card.choose 3 : ℤ) := by
  by_cases hj : j = c₀
  · rw [hj, h.col_zero, powersetCard_eq_empty.2 (by rw [card_empty]; omega)]; simp
  by_cases hl : l = c₀
  · rw [hl, h.col_zero]; simp
  rw [count_two, h.card_col' hl]
  by_cases hjl : j = l
  · subst hjl
    rw [inter_self, sdiff_self, bot_eq_empty, card_empty, h.card_col' hj]; exact h2
  · have e : (supp b j \ supp b l).card = m := by
      have := card_inter_add_card_sdiff (supp b j) (supp b l)
      rw [h.card_inter hj hl hjl, h.card_col' hj] at this
      omega
    rw [h.card_inter hj hl hjl, e]; exact h1

/-- Three columns: all possible values of the triple count. -/
lemma Data.triple_count {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {t : ℤ}
    (h1 : ∀ c ≤ m, t ∣ d3 (2 * m) m m c (m - c) (m - c) c)
    (h2 : t ∣ d3 (2 * m) (2 * m) 0 m 0 0 m) (h3 : t ∣ d3 (2 * m) m m m m 0 0)
    (h4 : t ∣ d3 (2 * m) m m m 0 m 0) (h5 : t ∣ d3 (2 * m) (2 * m) 0 (2 * m) 0 0 0) (j k l : α) :
    t ∣ ∑ A ∈ powersetCard 3 (supp b j), ∑ B ∈ powersetCard 3 (supp b k \ A),
      (((supp b l \ A) \ B).card.choose 3 : ℤ) := by
  by_cases hj : j = c₀
  · rw [hj, h.col_zero, powersetCard_eq_empty.2 (by simp)]; simp
  by_cases hk : k = c₀
  · refine dvd_sum fun A _ => ?_
    rw [hk, h.col_zero, empty_sdiff, powersetCard_eq_empty.2 (by simp)]; simp
  by_cases hl : l = c₀
  · rw [hl, h.col_zero]; simp
  have hcj := h.card_col' hj
  have hck := h.card_col' hk
  have hcl := h.card_col' hl
  rw [count_three]
  by_cases hkl : k = l
  · subst hkl
    by_cases hjk : j = k
    · subst hjk
      simp only [inter_self, sdiff_self, bot_eq_empty, card_empty, empty_inter, empty_sdiff, hcj]
      exact h5
    · have e1 := h.card_inter hj hk hjk
      have e2 : (supp b j \ supp b k).card = m := by
        have := card_inter_add_card_sdiff (supp b j) (supp b k)
        omega
      have e3 : (supp b j ∩ supp b k) ∩ supp b k = supp b j ∩ supp b k := by
        rw [inter_assoc, inter_self]
      have e4 : (supp b j ∩ supp b k) \ supp b k = ∅ := by
        ext x; simp only [mem_sdiff, mem_inter, notMem_empty]; tauto
      have e5 : (supp b j \ supp b k) ∩ supp b k = ∅ := by
        ext x; simp only [mem_sdiff, mem_inter, notMem_empty]; tauto
      have e6 : (supp b j \ supp b k) \ supp b k = supp b j \ supp b k := by
        ext x; simp only [mem_sdiff]; tauto
      rw [e3, e4, e5, e6, inter_self, sdiff_self, bot_eq_empty, card_empty, e1, e2, hck]
      exact h2
  · have ekl := h.card_inter hk hl hkl
    have ekl' : (supp b k \ supp b l).card = m := by
      have := card_inter_add_card_sdiff (supp b k) (supp b l)
      omega
    rw [ekl, ekl', hcl]
    by_cases hjl : j = l
    · subst hjl
      have e1 : (supp b j ∩ supp b k).card = m := by rw [inter_comm]; exact ekl
      have e2 : (supp b j \ supp b k).card = m := by
        have := card_inter_add_card_sdiff (supp b j) (supp b k)
        omega
      simp only [inter_self, sdiff_self, bot_eq_empty, empty_inter, empty_sdiff, card_empty, e1, e2]
      exact h3
    by_cases hjk : j = k
    · subst hjk
      have e3 : (supp b j ∩ supp b l) ∩ supp b j = supp b j ∩ supp b l := by
        ext x; simp only [mem_inter]; tauto
      have e4 : (supp b j ∩ supp b l) \ supp b j = ∅ := by
        ext x; simp only [mem_sdiff, mem_inter, notMem_empty]; tauto
      have e5 : (supp b j \ supp b l) ∩ supp b j = supp b j \ supp b l := by
        ext x; simp only [mem_sdiff, mem_inter]; tauto
      have e6 : (supp b j \ supp b l) \ supp b j = ∅ := by
        ext x; simp only [mem_sdiff, notMem_empty]; tauto
      rw [e3, e4, e5, e6, ekl, ekl', card_empty]
      exact h4
    · have e1 := h.card_inter hj hl hjl
      have e2 : (supp b j \ supp b l).card = m := by
        have := card_inter_add_card_sdiff (supp b j) (supp b l)
        omega
      have e3 := card_inter_add_card_sdiff (supp b j ∩ supp b l) (supp b k)
      have e4 := card_inter_add_card_sdiff (supp b j \ supp b l) (supp b k)
      have e5 : ((supp b j ∩ supp b l) ∩ supp b k).card + ((supp b j \ supp b l) ∩ supp b k).card = m := by
        have e6 := card_inter_add_card_sdiff (supp b j ∩ supp b k) (supp b l)
        have e7 : (supp b j ∩ supp b k) ∩ supp b l = (supp b j ∩ supp b l) ∩ supp b k := by
          ext x; simp only [mem_inter]; tauto
        have e8 : (supp b j ∩ supp b k) \ supp b l = (supp b j \ supp b l) ∩ supp b k := by
          ext x; simp only [mem_inter, mem_sdiff]; tauto
        rw [e7, e8, h.card_inter hj hk hjk] at e6
        exact e6
      have hc := h1 ((supp b j ∩ supp b l) ∩ supp b k).card (by omega)
      have f1 : ((supp b j ∩ supp b l) \ supp b k).card =
        m - ((supp b j ∩ supp b l) ∩ supp b k).card := by omega
      have f2 : ((supp b j \ supp b l) ∩ supp b k).card =
        m - ((supp b j ∩ supp b l) ∩ supp b k).card := by omega
      have f3 : ((supp b j \ supp b l) \ supp b k).card =
        ((supp b j ∩ supp b l) ∩ supp b k).card := by omega
      rw [f1, f2, f3]
      exact hc

lemma Data.theta_two {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {k : ℕ} {t : ℤ}
    (hk : 1 ≤ k) (h1 : t ∣ d2 k (2 * m) m m) (h2 : t ∣ d2 k (2 * m) (2 * m) 0) :
    t ∣ ∑ S ∈ powersetCard (k + 3) (univ.erase r₀), ∑ A ∈ powersetCard k S,
      M b A * M b (S \ A) := by
  rw [sum_powersetCard_swap (univ.erase r₀) k 3 (fun A C => M b A * M b C)]
  have e : ∀ A ∈ powersetCard k (univ.erase r₀), ∑ C ∈ powersetCard 3 (univ.erase r₀ \ A),
      M b A * M b C = M b A * ∑ l, ((supp b l \ A).card.choose 3 : ℤ) := by
    intro A _
    rw [← mul_sum, sum_M_three h.zo h.col_subset]
  rw [sum_congr rfl e]
  have e2 := sum_M h.zo h.col_subset k (fun A => ∑ l, ((supp b l \ A).card.choose 3 : ℤ)) ∅
  simp only [sdiff_empty] at e2
  rw [e2]
  refine dvd_sum fun j _ => ?_
  rw [sum_comm]
  exact dvd_sum fun l _ => h.pair_count hk h1 h2 j l

lemma Data.theta_three {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m) {t : ℤ}
    (h1 : ∀ c ≤ m, t ∣ d3 (2 * m) m m c (m - c) (m - c) c)
    (h2 : t ∣ d3 (2 * m) (2 * m) 0 m 0 0 m) (h3 : t ∣ d3 (2 * m) m m m m 0 0)
    (h4 : t ∣ d3 (2 * m) m m m 0 m 0) (h5 : t ∣ d3 (2 * m) (2 * m) 0 (2 * m) 0 0 0) :
    t ∣ ∑ S ∈ powersetCard 9 (univ.erase r₀), ∑ A ∈ powersetCard 3 S,
      M b A * ∑ B ∈ powersetCard 3 (S \ A), M b B * M b ((S \ A) \ B) := by
  rw [show 9 = 3 + 6 from rfl, sum_powersetCard_swap (univ.erase r₀) 3 6
    (fun A C => M b A * ∑ B ∈ powersetCard 3 C, M b B * M b (C \ B))]
  have e : ∀ A ∈ powersetCard 3 (univ.erase r₀), ∑ C ∈ powersetCard 6 (univ.erase r₀ \ A),
      M b A * ∑ B ∈ powersetCard 3 C, M b B * M b (C \ B) =
      M b A * ∑ k, ∑ B ∈ powersetCard 3 (supp b k \ A), ∑ l,
        (((supp b l \ A) \ B).card.choose 3 : ℤ) := by
    intro A _
    rw [← mul_sum, show 6 = 3 + 3 from rfl, sum_powersetCard_swap (univ.erase r₀ \ A) 3 3
      (fun B C => M b B * M b C)]
    congr 1
    rw [← sum_M h.zo h.col_subset 3 (fun B => ∑ l, (((supp b l \ A) \ B).card.choose 3 : ℤ)) A]
    refine sum_congr rfl fun B _ => ?_
    rw [← mul_sum, sdiff_sdiff_left, sum_M_three h.zo h.col_subset]
    congr 1
    exact sum_congr rfl fun l _ => by rw [sdiff_sdiff_left]
  rw [sum_congr rfl e]
  have e2 := sum_M h.zo h.col_subset 3 (fun A => ∑ k, ∑ B ∈ powersetCard 3 (supp b k \ A), ∑ l,
        (((supp b l \ A) \ B).card.choose 3 : ℤ)) ∅
  simp only [sdiff_empty] at e2
  rw [e2]
  refine dvd_sum fun j _ => ?_
  rw [sum_comm]
  refine dvd_sum fun k _ => ?_
  have e3 : ∀ A ∈ powersetCard 3 (supp b j), ∑ B ∈ powersetCard 3 (supp b k \ A), ∑ l,
      (((supp b l \ A) \ B).card.choose 3 : ℤ) = ∑ l, ∑ B ∈ powersetCard 3 (supp b k \ A),
        (((supp b l \ A) \ B).card.choose 3 : ℤ) := fun A _ => sum_comm
  rw [sum_congr rfl e3, sum_comm]
  exact dvd_sum fun l _ => h.triple_count h1 h2 h3 h4 h5 j k l

lemma Data.q_six_dvd {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m)
    (h1 : (4 : ℤ) ∣ d2 3 (2 * m) m m) (h2 : (4 : ℤ) ∣ d2 3 (2 * m) (2 * m) 0) :
    (2 : ℤ) ^ 3 ∣ q b m r₀ 6 := by
  have e : q b m r₀ 6 = ∑ S ∈ powersetCard 6 (univ.erase r₀), (-120 * M b S) +
      2 * ∑ S ∈ powersetCard (3 + 3) (univ.erase r₀), ∑ A ∈ powersetCard 3 S,
        M b A * M b (S \ A) := by
    rw [q, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
    rw [h.Q_six (fun hh => notMem_erase r₀ univ (hS1 hh)) hS2]
  obtain ⟨y, hy⟩ := h.theta_two (k := 3) (by norm_num) h1 h2
  rw [e, hy, ← mul_sum]
  exact ⟨-15 * ∑ S ∈ powersetCard 6 (univ.erase r₀), M b S + y, by ring⟩

lemma Data.q_seven_dvd {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m)
    (h1 : (2 : ℤ) ∣ d2 4 (2 * m) m m) (h2 : (2 : ℤ) ∣ d2 4 (2 * m) (2 * m) 0) :
    (2 : ℤ) ^ 3 ∣ q b m r₀ 7 := by
  have e : 7 * q b m r₀ 7 = ∑ S ∈ powersetCard 7 (univ.erase r₀), (5040 * M b S) -
      36 * ∑ S ∈ powersetCard 7 (univ.erase r₀), ∑ A ∈ powersetCard 3 S, M b A * M b (S \ A) -
      48 * ∑ S ∈ powersetCard 7 (univ.erase r₀), ∑ A ∈ powersetCard 4 S, M b A * M b (S \ A) := by
    rw [q, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
    rw [h.Q_seven (fun hh => notMem_erase r₀ univ (hS1 hh)) hS2]
  -- the two complementary sums agree
  have e34 : ∑ S ∈ powersetCard 7 (univ.erase r₀), ∑ A ∈ powersetCard 3 S, M b A * M b (S \ A) =
      ∑ S ∈ powersetCard 7 (univ.erase r₀), ∑ A ∈ powersetCard 4 S, M b A * M b (S \ A) := by
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
    refine sum_bij' (fun A _ => S \ A) (fun A _ => S \ A) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
      exact mem_powersetCard.2 ⟨sdiff_subset, by rw [card_sdiff_of_subset hA1]; omega⟩
    · intro A hA
      obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
      exact mem_powersetCard.2 ⟨sdiff_subset, by rw [card_sdiff_of_subset hA1]; omega⟩
    · intro A hA; exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.1 hA).1
    · intro A hA; exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.1 hA).1
    · intro A hA
      rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.1 hA).1, mul_comm]
  obtain ⟨y, hy⟩ := h.theta_two (k := 4) (by norm_num) h1 h2
  rw [e34, show 7 = 4 + 3 from rfl, hy, ← mul_sum] at e
  refine dvd_of_odd_mul (o := 7) ⟨3, by norm_num⟩ ?_
  rw [e]
  exact ⟨630 * ∑ S ∈ powersetCard (4 + 3) (univ.erase r₀), M b S - 9 * y - 12 * y, by ring⟩

lemma Data.q_nine_dvd {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m)
    (h1 : ∀ c ≤ m, (4 : ℤ) ∣ d3 (2 * m) m m c (m - c) (m - c) c)
    (h2 : (4 : ℤ) ∣ d3 (2 * m) (2 * m) 0 m 0 0 m) (h3 : (4 : ℤ) ∣ d3 (2 * m) m m m m 0 0)
    (h4 : (4 : ℤ) ∣ d3 (2 * m) m m m 0 m 0)
    (h5 : (4 : ℤ) ∣ d3 (2 * m) (2 * m) 0 (2 * m) 0 0 0) : (2 : ℤ) ^ 4 ∣ q b m r₀ 9 := by
  obtain ⟨y, hy⟩ := h.theta_three h1 h2 h3 h4 h5
  refine dvd_of_odd_mul (o := 9) ⟨4, by norm_num⟩ ?_
  have e : (2 : ℤ) ^ 4 ∣ 9 * q b m r₀ 9 - 12 * ∑ S ∈ powersetCard 9 (univ.erase r₀),
      ∑ A ∈ powersetCard 3 S, M b A * ∑ B ∈ powersetCard 3 (S \ A), M b B * M b ((S \ A) \ B) := by
    rw [q, mul_sum, mul_sum, ← sum_sub_distrib]
    refine dvd_sum fun S hS => ?_
    obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
    obtain ⟨z, hz⟩ := h.Q_nine (fun hh => notMem_erase r₀ univ (hS1 hh)) hS2
    exact ⟨z, by rw [hz]; ring⟩
  rw [hy] at e
  have e2 : (2 : ℤ) ^ 4 ∣ 12 * (4 * y) := ⟨3 * y, by ring⟩
  have := dvd_add e e2
  rwa [sub_add_cancel] at this

/-! ## Arbitrary Hadamard matrices -/

section Hadamard

variable {H : Matrix α α ℤ}

lemma entry_sq (hH : H.IsHadamard) (i j : α) : H i j * H i j = 1 := by
  have := (Unitary.mem_iff.1 (hH.apply_mem i j)).2
  simpa using this

lemma entry_cases (hH : H.IsHadamard) (i j : α) : H i j = 1 ∨ H i j = -1 :=
  mul_self_eq_one_iff.1 (entry_sq hH i j)

lemma row_inner (hH : H.IsHadamard) (i k : α) :
    ∑ j, H i j * H k j = if i = k then (Fintype.card α : ℤ) else 0 := by
  have := congrFun (congrFun hH.mul_conjTranspose i) k
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

lemma col_inner (hH : H.IsHadamard) (j k : α) :
    ∑ i, H i j * H i k = if j = k then (Fintype.card α : ℤ) else 0 := by
  have := congrFun (congrFun hH.conjTranspose_mul j) k
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-- The zero-one matrix of the normalisation of `H` with respect to row and column `x`. -/
def nb (H : Matrix α α ℤ) (x i j : α) : ℤ := (1 - H i j * H x j * (H i x * H x x)) / 2

lemma one_sub_nb (hH : H.IsHadamard) (x i j : α) :
    1 - 2 * nb H x i j = H i j * H x j * (H i x * H x x) := by
  unfold nb
  rcases entry_cases hH i j with h1 | h1 <;> rcases entry_cases hH x j with h2 | h2 <;>
    rcases entry_cases hH i x with h3 | h3 <;> rcases entry_cases hH x x with h4 | h4 <;>
    simp [h1, h2, h3, h4]

lemma nb_zo (hH : H.IsHadamard) (x i j : α) : nb H x i j = 0 ∨ nb H x i j = 1 := by
  unfold nb
  rcases entry_cases hH i j with h1 | h1 <;> rcases entry_cases hH x j with h2 | h2 <;>
    rcases entry_cases hH i x with h3 | h3 <;> rcases entry_cases hH x x with h4 | h4 <;>
    simp [h1, h2, h3, h4]

/-- The normalised entries have the same inner products up to sign. -/
lemma data_of_hadamard (hH : H.IsHadamard) (x : α) {m : ℕ} (hm : Fintype.card α = 4 * m) :
    Data (nb H x) x x m := by
  have key : ∀ i j, 2 * nb H x i j = 1 - H i j * H x j * (H i x * H x x) := fun i j => by
    rw [← one_sub_nb hH]; ring
  have hcard : ∑ _j : α, (1 : ℤ) = 4 * m := by
    rw [sum_const, card_univ, hm]; simp
  -- sums of normalised entries along a row
  have hrow : ∀ i, i ≠ x → ∑ j, H i j * H x j * (H i x * H x x) = 0 := by
    intro i hi
    rw [← sum_mul, row_inner hH, ite_eq_right hi, zero_mul]
  refine ⟨hm, nb_zo hH x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h1 := key x j
    rw [entry_sq hH, entry_sq hH] at h1
    linarith
  · intro i
    have h1 := key i x
    have : H i x * H x x * (H i x * H x x) = (H i x * H i x) * (H x x * H x x) := by ring
    rw [this, entry_sq hH, entry_sq hH] at h1
    linarith
  · intro i hi
    have h1 : 2 * ∑ j, nb H x i j = 4 * m := by
      rw [mul_sum, sum_congr rfl fun j _ => key i j, sum_sub_distrib, hrow i hi, hcard]; ring
    linarith
  · intro i k hi hk hik
    have h1 : 4 * ∑ j, nb H x i j * nb H x k j = 4 * m := by
      have e : ∀ j ∈ (univ : Finset α), 4 * (nb H x i j * nb H x k j) =
          1 - H i j * H x j * (H i x * H x x) - H k j * H x j * (H k x * H x x) +
            H i j * H k j * (H i x * H k x) := by
        intro j _
        have : 4 * (nb H x i j * nb H x k j) = (2 * nb H x i j) * (2 * nb H x k j) := by ring
        rw [this, key, key]
        linear_combination (H i j * H k j * H i x * H k x * H x x * H x x) * entry_sq hH x j +
          (H i j * H k j * H i x * H k x) * entry_sq hH x x
      rw [mul_sum, sum_congr rfl e, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hcard,
        hrow i hi, hrow k hk, ← sum_mul, row_inner hH, ite_eq_right hik]
      ring
    linarith
  · intro j hj
    have h1 : 2 * ∑ i, nb H x i j = 4 * m := by
      have e : ∀ i ∈ (univ : Finset α), H i j * H x j * (H i x * H x x) =
          H i j * H i x * (H x j * H x x) := fun i _ => by ring
      rw [mul_sum, sum_congr rfl fun i _ => key i j, sum_sub_distrib, hcard, sum_congr rfl e,
        ← sum_mul, col_inner hH, ite_eq_right hj]
      ring
    linarith
  · intro j k hj hk hjk
    have hcolz : ∀ j, j ≠ x → ∑ i, H i j * H x j * (H i x * H x x) = 0 := by
      intro j hj
      have e : ∀ i ∈ (univ : Finset α), H i j * H x j * (H i x * H x x) =
          H i j * H i x * (H x j * H x x) := fun i _ => by ring
      rw [sum_congr rfl e, ← sum_mul, col_inner hH, ite_eq_right hj, zero_mul]
    have h1 : 4 * ∑ i, nb H x i j * nb H x i k = 4 * m := by
      have e : ∀ i ∈ (univ : Finset α), 4 * (nb H x i j * nb H x i k) =
          1 - H i j * H x j * (H i x * H x x) - H i k * H x k * (H i x * H x x) +
            H i j * H i k * (H x j * H x k) := by
        intro i _
        have : 4 * (nb H x i j * nb H x i k) = (2 * nb H x i j) * (2 * nb H x i k) := by ring
        rw [this, key, key]
        linear_combination (H i j * H i k * H x j * H x k * H x x * H x x) * entry_sq hH i x +
          (H i j * H i k * H x j * H x k) * entry_sq hH x x
      rw [mul_sum, sum_congr rfl e, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hcard,
        hcolz j hj, hcolz k hk, ← sum_mul, col_inner hH, ite_eq_right hjk]
      ring
    linarith

/-- The normalised permanent is the original one up to sign. -/
lemma permanent_nb (hH : H.IsHadamard) (x : α) : ∃ u : ℤ, u * u = 1 ∧
    H.permanent = u * (Matrix.of fun i j => 1 - 2 * nb H x i j).permanent := by
  have hprod : ∀ f : α → ℤ, (∀ i, f i * f i = 1) → (∏ i, f i) * ∏ i, f i = 1 := by
    intro f hf
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => hf i
  refine ⟨(∏ j, H x j) * ((∏ i, H i x) * ∏ _i : α, H x x), ?_, ?_⟩
  · have h1 := hprod (fun j => H x j) (fun j => entry_sq hH x j)
    have h2 := hprod (fun i => H i x) (fun i => entry_sq hH i x)
    have h3 := hprod (fun _ => H x x) (fun _ => entry_sq hH x x)
    linear_combination ((∏ i, H i x) * ∏ i, H i x) * ((∏ _i : α, H x x) * ∏ _i : α, H x x) * h1 +
      ((∏ _i : α, H x x) * ∏ _i : α, H x x) * h2 + h3
  · rw [Matrix.permanent, Matrix.permanent, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have e : ∀ i ∈ (univ : Finset α), (Matrix.of fun i j => 1 - 2 * nb H x i j) (σ i) i =
        H (σ i) i * H x i * (H (σ i) x * H x x) := fun i _ => by
      rw [Matrix.of_apply, one_sub_nb hH]
    rw [prod_congr rfl e, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
      Equiv.prod_comp σ (fun i => H i x)]
    have h1 := hprod (fun j => H x j) (fun j => entry_sq hH x j)
    have h2 := hprod (fun i => H i x) (fun i => entry_sq hH i x)
    have h3 := hprod (fun _ => H x x) (fun _ => entry_sq hH x x)
    linear_combination (-(∏ i, H (σ i) i)) * (((∏ i, H i x) * ∏ i, H i x) *
      ((∏ _i : α, H x x) * ∏ _i : α, H x x) * h1 +
      ((∏ _i : α, H x x) * ∏ _i : α, H x x) * h2 + h3)

/-- From the term condition to the two-adic statement about `H`. -/
theorem emultiplicity_permanent_of_terms (hH : H.IsHadamard) (hpos : 0 < Fintype.card α) {m : ℕ}
    (hm : Fintype.card α = 4 * m)
    (hT : ∀ (b : α → α → ℤ) (x : α), Data b x x m → Terms b m x) :
    emultiplicity 2 H.permanent = emultiplicity 2 ((Fintype.card α).factorial : ℤ) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.1 hpos
  obtain ⟨u, hu, hper⟩ := permanent_nb hH x
  have hD := data_of_hadamard hH x hm
  obtain ⟨v, c, o, hc, ho, h1, h2⟩ := hD.permanent_two_part (hT _ _ hD)
  have hu1 : Odd u := by
    rcases mul_self_eq_one_iff.1 hu with rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  have key : ∀ y : ℤ, Odd y → emultiplicity (2 : ℤ) (2 ^ v * y) = v := by
    intro y hy
    rw [emultiplicity_eq_coe]
    refine ⟨dvd_mul_right _ _, fun hd => ?_⟩
    rw [pow_succ] at hd
    have := Int.dvd_of_mul_dvd_mul_left (by positivity : (2 : ℤ) ^ v ≠ 0) hd
    obtain ⟨t, rfl⟩ := hy
    omega
  rw [hper, h1, hm, h2]
  have e : u * (2 ^ v * c) = 2 ^ v * (u * c) := by ring
  have e2 : ((2 ^ v * o : ℕ) : ℤ) = 2 ^ v * (o : ℤ) := by push_cast; ring
  rw [e, e2, key _ (hu1.mul hc), key _ (by exact_mod_cast ho)]

/-- Equal two-adic size with `n!` excludes permanent zero. -/
lemma ne_zero_of_emultiplicity {x : ℤ} {n : ℕ}
    (h : emultiplicity 2 x = emultiplicity 2 (n.factorial : ℤ)) : x ≠ 0 := by
  rintro rfl
  rw [emultiplicity_zero_right, eq_comm, emultiplicity_eq_top] at h
  refine h (Int.finiteMultiplicity_iff.2 ⟨by decide, ?_⟩)
  exact_mod_cast Nat.factorial_ne_zero _

end Hadamard

/-! ## The general arithmetic criterion -/

/-- The power of two common to `s` and `4`. -/
def cc (s : ℕ) : ℕ := if s % 4 = 0 then 2 else if s % 2 = 0 then 1 else 0

lemma two_pow_cc_dvd (s : ℕ) : 2 ^ cc s ∣ s := by
  unfold cc
  split_ifs with h1 h2
  · exact Nat.dvd_of_mod_eq_zero h1
  · exact Nat.dvd_of_mod_eq_zero h2
  · exact one_dvd _

/-- The arithmetic condition on the order `n`: for `6 ≤ s < n`, the product
`n (n-1) ... (n-s)` is not divisible by `2 ^ (s + ⌈s/4⌉ + cc s)`. -/
def Good (n : ℕ) : Prop :=
  ∀ s, 6 ≤ s → s + 1 ≤ n → ¬ 2 ^ (s + (s + 3) / 4 + cc s) ∣ n.descFactorial (s + 1)

lemma Data.terms_of_good {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m)
    (hgood : Good (4 * m)) : Terms b m r₀ := by
  intro s h6 hs
  have hcc4 : 2 ^ cc s ∣ 2 ^ 2 := pow_dvd_pow 2 (by unfold cc; split_ifs <;> omega)
  exact ⟨(s + 3) / 4, cc s, h.q_dvd s, Dvd.dvd.mul_right (by simpa using hcc4) m,
    two_pow_cc_dvd s, hgood s h6 hs⟩

/-- **Theorem A.**  If `H` is a Hadamard matrix of order `n > 2` and `n` satisfies the arithmetic
condition `Good n`, then exactly the same power of two divides `per H` and `n!`. -/
theorem emultiplicity_permanent {H : Matrix α α ℤ} (hH : H.IsHadamard)
    (h2 : 2 < Fintype.card α) (hgood : Good (Fintype.card α)) :
    emultiplicity 2 H.permanent = emultiplicity 2 ((Fintype.card α).factorial : ℤ) := by
  obtain ⟨m, hm⟩ := hH.four_dvd_card h2
  refine emultiplicity_permanent_of_terms hH (by omega) hm fun b x hD => hD.terms_of_good ?_
  rwa [hm] at hgood

/-- A Hadamard matrix of such an order does not have permanent zero. -/
theorem permanent_ne_zero {H : Matrix α α ℤ} (hH : H.IsHadamard)
    (h2 : 2 < Fintype.card α) (hgood : Good (Fintype.card α)) : H.permanent ≠ 0 :=
  ne_zero_of_emultiplicity (emultiplicity_permanent hH h2 hgood)

/-! ## Orders that satisfy the condition -/

/-- Decidable form of `Good`. -/
def goodB (n : ℕ) : Bool :=
  (List.range n).all fun s => s < 6 || n.descFactorial (s + 1) % 2 ^ (s + (s + 3) / 4 + cc s) != 0

lemma good_of_goodB {n : ℕ} (h : goodB n = true) : Good n := by
  intro s h6 hs hd
  rw [goodB, List.all_eq_true] at h
  have := h s (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  rcases this with h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hd)

/-- `x` and `y` have the same power of two. -/
def Same (x y : ℕ) : Prop := ∃ a o₁ o₂ : ℕ, Odd o₁ ∧ Odd o₂ ∧ x = 2 ^ a * o₁ ∧ y = 2 ^ a * o₂

lemma Same.mul {x y x' y' : ℕ} (h : Same x y) (h' : Same x' y') : Same (x * x') (y * y') := by
  obtain ⟨a, o₁, o₂, h1, h2, rfl, rfl⟩ := h
  obtain ⟨a', o₁', o₂', h1', h2', rfl, rfl⟩ := h'
  exact ⟨a + a', o₁ * o₁', o₂ * o₂', h1.mul h1', h2.mul h2', by rw [pow_add]; ring,
    by rw [pow_add]; ring⟩

lemma same_mul_two_pow_sub {K a x : ℕ} (ha : 0 < a) (h0 : 0 < x) (hx : x < 2 ^ K) :
    Same (2 ^ K * a - x) x := by
  obtain ⟨t, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd h0.ne'
  have htK : t < K := by
    by_contra hcon
    have h1 : 2 ^ K ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ t ≤ 2 ^ t * o := Nat.le_mul_of_pos_right _ ho.pos
    omega
  have hK : 2 ^ K = 2 ^ t * (2 * 2 ^ (K - t - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  refine ⟨t, 2 * 2 ^ (K - t - 1) * a - o, o, ?_, ho, ?_, rfl⟩
  · obtain ⟨u, rfl⟩ := ho
    have h1 : 2 * u + 1 < 2 * 2 ^ (K - t - 1) := by
      rw [hK] at hx
      exact Nat.lt_of_mul_lt_mul_left hx
    have h2 : 2 * 2 ^ (K - t - 1) ≤ 2 * (2 ^ (K - t - 1) * a) := by
      rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ ha
    rw [mul_assoc]
    exact ⟨2 ^ (K - t - 1) * a - u - 1, by omega⟩
  · rw [hK, Nat.mul_sub, mul_assoc (2 ^ t)]

lemma same_descFactorial {K a c : ℕ} (ha : 0 < a) (hc : 0 < c) : ∀ k : ℕ, k + c ≤ 2 ^ K →
    Same ((2 ^ K * a - c).descFactorial k * (c - 1).factorial) ((k + c - 1).factorial)
  | 0, _ => by
    obtain ⟨t, o, ho, h⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_ne_zero (c - 1))
    exact ⟨t, o, o, ho, ho, by rw [Nat.descFactorial_zero, one_mul, h], by rw [Nat.zero_add, h]⟩
  | k + 1, hk => by
    have ih := same_descFactorial (K := K) ha hc k (by omega)
    have h1 := (same_mul_two_pow_sub (K := K) (x := k + c) ha (by omega) (by omega)).mul ih
    have e1 : (2 ^ K * a - c).descFactorial (k + 1) * (c - 1).factorial =
        (2 ^ K * a - (k + c)) * ((2 ^ K * a - c).descFactorial k * (c - 1).factorial) := by
      rw [Nat.descFactorial_succ, show 2 ^ K * a - c - k = 2 ^ K * a - (k + c) by omega, mul_assoc]
    have e2 : (k + 1 + c - 1).factorial = (k + c) * (k + c - 1).factorial := by
      obtain ⟨j, hj⟩ : ∃ j, k + c = j + 1 := ⟨k + c - 1, by omega⟩
      rw [show k + 1 + c - 1 = j + 1 by omega, hj, Nat.factorial_succ, Nat.add_sub_cancel]
    rw [e1, e2]
    exact h1

/-- The falling factorial `n (n-1) ... (n-k+1)` has at most `k - 1 + log₂ n` factors two. -/
lemma not_dvd_descFactorial {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ¬ 2 ^ (k + Nat.log 2 n) ∣ n.descFactorial k := by
  intro hd
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
  obtain ⟨t, o, ho, hf, ht⟩ := factorial_two_part k
  have ht := ht hk
  have hne : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  obtain ⟨u, o', ho', hc⟩ := Nat.exists_eq_two_pow_mul_odd hne
  have hu : u ≤ Nat.log 2 n := by
    have h1 : 2 ^ u ≤ 2 ^ (n.choose k).factorization 2 := by
      refine Nat.pow_le_pow_right (by norm_num) ?_
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).1 (by rw [hc]; exact dvd_mul_right _ _)
    have h2 := Nat.factorization_choose_le_log (p := 2) (n := n) (k := k)
    have h3 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h1
    omega
  rw [hf, hc, show 2 ^ t * o * (2 ^ u * o') = 2 ^ (t + u) * (o * o') by rw [pow_add]; ring] at hd
  have h4 := Nat.Coprime.dvd_of_dvd_mul_right
    (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 (ho.mul ho'))) hd
  have h5 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h4
  omega

/-- A finite check that makes all orders `n = 2 ^ K a - c` good, as long as `log₂ n` is at most
about `2 ^ K / 4` (no condition if `a = 1`). -/
theorem good_mul_two_pow_sub {c w : ℕ} (hc : 0 < c) (hw : 2 ^ w ∣ (c - 1).factorial)
    (hcheck : ∀ s, 6 ≤ s → s ≤ 4 * (c - w) → ¬ 2 ^ (s + (s + 3) / 4 + cc s + w) ∣ (s + c).factorial)
    {K a : ℕ} (ha : 0 < a)
    (hlog : a = 1 ∨ Nat.log 2 (2 ^ K * a - c) < (2 ^ K - c + 3) / 4) : Good (2 ^ K * a - c) := by
  intro s hs6 hs hd
  rcases Nat.lt_or_ge (2 ^ K) ((s + 1) + c) with hbig | hsc
  · -- `s` is large: Kummer's bound suffices
    rcases hlog with rfl | hlog
    · rw [mul_one] at hs; omega
    · refine not_dvd_descFactorial (k := s + 1) (by omega) hs ((pow_dvd_pow 2 ?_).trans hd)
      omega
  have hsame := same_descFactorial ha hc (s + 1) hsc
  have hd2 : 2 ^ (s + (s + 3) / 4 + cc s + w) ∣ (s + c).factorial := by
    obtain ⟨t, o₁, o₂, h1, h2, e1, e2⟩ := hsame
    rw [show s + 1 + c - 1 = s + c by omega] at e2
    rw [e2]
    refine Dvd.dvd.mul_right ?_ _
    have h3 : 2 ^ (s + (s + 3) / 4 + cc s + w) ∣ 2 ^ t * o₁ := by
      rw [← e1, pow_add]; exact Nat.mul_dvd_mul hd hw
    exact Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 h1)) h3
  rcases Nat.lt_or_ge (4 * (c - w)) s with hlt | hge
  · obtain ⟨t, o, ho, hf, ht⟩ := factorial_two_part (s + c)
    have ht := ht (by omega)
    have h4 : 2 ^ (s + (s + 3) / 4 + cc s + w) ∣ 2 ^ t := by
      rw [hf] at hd2
      exact Nat.Coprime.dvd_of_dvd_mul_right
        (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 ho)) hd2
    have h5 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h4
    omega
  · exact hcheck s hs6 hge hd2

/-! ## All orders below 64 -/

/-- Decidable check of the term condition with prescribed exponents. -/
def chk (n : ℕ) (e₁ e₂ : ℕ → ℕ) : Bool :=
  (List.range n).all fun s => s < 6 || n.descFactorial (s + 1) % 2 ^ (s + e₁ s + e₂ s) != 0

lemma chk_spec {n : ℕ} {e₁ e₂ : ℕ → ℕ} (h : chk n e₁ e₂ = true) {s : ℕ} (h6 : 6 ≤ s)
    (hs : s + 1 ≤ n) : ¬ 2 ^ (s + e₁ s + e₂ s) ∣ n.descFactorial (s + 1) := by
  intro hd
  rw [chk, List.all_eq_true] at h
  have := h s (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  rcases this with h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hd)

/-- Exponent for `q s`. -/
def ex1 (six nine : Bool) (s : ℕ) : ℕ :=
  if six && (s == 6 || s == 7) then 3 else if nine && s == 9 then 4 else (s + 3) / 4

/-- Exponent for the weight. -/
def ex2 (eight : Bool) (s : ℕ) : ℕ := if eight && s == 8 then 3 else cc s

lemma Data.terms_special {b : α → α → ℤ} {r₀ c₀ : α} {m : ℕ} (h : Data b r₀ c₀ m)
    (six nine : Bool)
    (h6 : six = true → (2 : ℤ) ^ 3 ∣ q b m r₀ 6 ∧ (2 : ℤ) ^ 3 ∣ q b m r₀ 7)
    (h9 : nine = true → (2 : ℤ) ^ 4 ∣ q b m r₀ 9 ∧ 8 ∣ 4 * m)
    (hc : chk (4 * m) (ex1 six nine) (ex2 nine) = true) : Terms b m r₀ := by
  intro s hs6 hs
  refine ⟨ex1 six nine s, ex2 nine s, ?_, ?_, ?_, chk_spec hc hs6 hs⟩
  · unfold ex1
    split_ifs with h1 h2
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1.2 with rfl | rfl
      · exact (h6 h1.1).1
      · exact (h6 h1.1).2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h2
      rw [h2.2]; exact (h9 h2.1).1
    · exact h.q_dvd s
  · unfold ex2
    split_ifs with h1
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact (h9 h1.1).2
    · have hcc4 : 2 ^ cc s ∣ 2 ^ 2 := pow_dvd_pow 2 (by unfold cc; split_ifs <;> omega)
      exact Dvd.dvd.mul_right (by simpa using hcc4) m
  · unfold ex2
    split_ifs with h1
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rw [h1.2]; norm_num
    · exact two_pow_cc_dvd s

lemma Data.terms_32 {b : α → α → ℤ} {r₀ c₀ : α} (h : Data b r₀ c₀ 8) : Terms b 8 r₀ := by
  refine h.terms_special true true (fun _ => ⟨h.q_six_dvd (by decide +kernel) (by decide +kernel),
    h.q_seven_dvd (by decide +kernel) (by decide +kernel)⟩) (fun _ => ⟨h.q_nine_dvd ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide⟩)
    (by decide +kernel)
  have : ∀ c ∈ Finset.range 9, (4 : ℤ) ∣ d3 (2 * 8) 8 8 c (8 - c) (8 - c) c := by decide +kernel
  exact fun c hc => this c (mem_range.2 (by omega))

lemma Data.terms_36 {b : α → α → ℤ} {r₀ c₀ : α} (h : Data b r₀ c₀ 9) : Terms b 9 r₀ :=
  h.terms_special true false (fun _ => ⟨h.q_six_dvd (by decide +kernel) (by decide +kernel),
    h.q_seven_dvd (by decide +kernel) (by decide +kernel)⟩) (fun hf => by simp at hf)
    (by decide +kernel)

lemma Data.terms_40 {b : α → α → ℤ} {r₀ c₀ : α} (h : Data b r₀ c₀ 10) : Terms b 10 r₀ := by
  refine h.terms_special false true (fun hf => by simp at hf) (fun _ => ⟨h.q_nine_dvd ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide⟩)
    (by decide +kernel)
  have : ∀ c ∈ Finset.range 11, (4 : ℤ) ∣ d3 (2 * 10) 10 10 c (10 - c) (10 - c) c := by
    decide +kernel
  exact fun c hc => this c (mem_range.2 (by omega))

lemma Data.terms_96 {b : α → α → ℤ} {r₀ c₀ : α} (h : Data b r₀ c₀ 24) : Terms b 24 r₀ := by
  refine h.terms_special true true (fun _ => ⟨h.q_six_dvd (by decide +kernel) (by decide +kernel),
    h.q_seven_dvd (by decide +kernel) (by decide +kernel)⟩) (fun _ => ⟨h.q_nine_dvd ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide⟩)
    (by decide +kernel)
  have : ∀ c ∈ Finset.range 25, (4 : ℤ) ∣ d3 (2 * 24) 24 24 c (24 - c) (24 - c) c := by
    decide +kernel
  exact fun c hc => this c (mem_range.2 (by omega))

lemma Data.terms_100 {b : α → α → ℤ} {r₀ c₀ : α} (h : Data b r₀ c₀ 25) : Terms b 25 r₀ :=
  h.terms_special true false (fun _ => ⟨h.q_six_dvd (by decide +kernel) (by decide +kernel),
    h.q_seven_dvd (by decide +kernel) (by decide +kernel)⟩) (fun hf => by simp at hf)
    (by decide +kernel)

lemma Data.terms_104 {b : α → α → ℤ} {r₀ c₀ : α} (h : Data b r₀ c₀ 26) : Terms b 26 r₀ := by
  refine h.terms_special false true (fun hf => by simp at hf) (fun _ => ⟨h.q_nine_dvd ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide⟩)
    (by decide +kernel)
  have : ∀ c ∈ Finset.range 27, (4 : ℤ) ∣ d3 (2 * 26) 26 26 c (26 - c) (26 - c) c := by
    decide +kernel
  exact fun c hc => this c (mem_range.2 (by omega))

/-- **Theorem B.**  For every Hadamard matrix of order `n` with `2 < n < 128` and
`n ∉ {64, 68, 72}`, exactly the same power of two divides `per H` and `n!`. -/
theorem emultiplicity_permanent_of_lt_128 {H : Matrix α α ℤ} (hH : H.IsHadamard)
    (h2 : 2 < Fintype.card α) (h128 : Fintype.card α < 128) (h64 : Fintype.card α ≠ 64)
    (h68 : Fintype.card α ≠ 68) (h72 : Fintype.card α ≠ 72) :
    emultiplicity 2 H.permanent = emultiplicity 2 ((Fintype.card α).factorial : ℤ) := by
  obtain ⟨m, hm⟩ := hH.four_dvd_card h2
  refine emultiplicity_permanent_of_terms hH (by omega) hm fun b x hD => ?_
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≤ 31 := by omega
  have h16 : m ≠ 16 := by omega
  have h17 : m ≠ 17 := by omega
  have h18 : m ≠ 18 := by omega
  clear hm
  interval_cases m
  all_goals first
    | exact absurd rfl h16
    | exact absurd rfl h17
    | exact absurd rfl h18
    | exact hD.terms_32
    | exact hD.terms_36
    | exact hD.terms_40
    | exact hD.terms_96
    | exact hD.terms_100
    | exact hD.terms_104
    | exact hD.terms_of_good (good_of_goodB (by decide +kernel))

/-- **Theorem B.**  For every Hadamard matrix of order `n` with `2 < n < 64`, exactly the same
power of two divides `per H` and `n!`. -/
theorem emultiplicity_permanent_of_lt_64 {H : Matrix α α ℤ} (hH : H.IsHadamard)
    (h2 : 2 < Fintype.card α) (h64 : Fintype.card α < 64) :
    emultiplicity 2 H.permanent = emultiplicity 2 ((Fintype.card α).factorial : ℤ) := by
  exact emultiplicity_permanent_of_lt_128 hH h2 (by omega) (by omega) (by omega) (by omega)

/-- **Theorem B.**  No Hadamard matrix of order `n` with `2 < n < 64` has permanent zero. -/
theorem permanent_ne_zero_of_lt_64 {H : Matrix α α ℤ} (hH : H.IsHadamard)
    (h2 : 2 < Fintype.card α) (h64 : Fintype.card α < 64) : H.permanent ≠ 0 :=
  ne_zero_of_emultiplicity (emultiplicity_permanent_of_lt_64 hH h2 h64)

/-- **Theorem C.**  All orders `n = 2 ^ K a - c` with `c ∈ {4, 8, 12, 16, 20}` and either `a = 1`
or `log₂ n < (2 ^ K - c + 3) / 4` satisfy the criterion. -/
theorem good_family {K a c : ℕ} (hc : c ∈ [4, 8, 12, 16, 20]) (ha : 0 < a)
    (hlog : a = 1 ∨ Nat.log 2 (2 ^ K * a - c) < (2 ^ K - c + 3) / 4) : Good (2 ^ K * a - c) := by
  have key : ∀ c w : ℕ, 0 < c → 2 ^ w ∣ (c - 1).factorial →
      ((List.range (4 * (c - w) + 1)).all fun s =>
        s < 6 || (s + c).factorial % 2 ^ (s + (s + 3) / 4 + cc s + w) != 0) = true →
      (a = 1 ∨ Nat.log 2 (2 ^ K * a - c) < (2 ^ K - c + 3) / 4) → Good (2 ^ K * a - c) := by
    intro c w hc hw hchk hlog
    refine good_mul_two_pow_sub hc hw (fun s h6 hs hd => ?_) ha hlog
    rw [List.all_eq_true] at hchk
    have := hchk s (List.mem_range.2 (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
    rcases this with h1 | h1
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd hd)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact key 4 1 (by norm_num) (by decide) (by decide +kernel) hlog
  · exact key 8 4 (by norm_num) (by decide) (by decide +kernel) hlog
  · exact key 12 8 (by norm_num) (by decide +kernel) (by decide +kernel) hlog
  · exact key 16 11 (by norm_num) (by decide +kernel) (by decide +kernel) hlog
  · exact key 20 16 (by norm_num) (by decide +kernel) (by decide +kernel) hlog

/-- **Theorem C.**  Hadamard matrices of these orders satisfy Wanless's two-adic statement. -/
theorem emultiplicity_permanent_family {H : Matrix α α ℤ} (hH : H.IsHadamard) {K a c : ℕ}
    (hc : c ∈ [4, 8, 12, 16, 20]) (ha : 0 < a)
    (hlog : a = 1 ∨ Nat.log 2 (2 ^ K * a - c) < (2 ^ K - c + 3) / 4)
    (hcard : Fintype.card α = 2 ^ K * a - c) (h2 : 2 < Fintype.card α) :
    emultiplicity 2 H.permanent = emultiplicity 2 ((Fintype.card α).factorial : ℤ) :=
  emultiplicity_permanent hH h2 (hcard ▸ good_family hc ha hlog)

/-- **Theorem C.**  No Hadamard matrix of such an order `n > 2` has permanent zero. -/
theorem permanent_ne_zero_family {H : Matrix α α ℤ} (hH : H.IsHadamard) {K a c : ℕ}
    (hc : c ∈ [4, 8, 12, 16, 20]) (ha : 0 < a)
    (hlog : a = 1 ∨ Nat.log 2 (2 ^ K * a - c) < (2 ^ K - c + 3) / 4)
    (hcard : Fintype.card α = 2 ^ K * a - c) (h2 : 2 < Fintype.card α) : H.permanent ≠ 0 :=
  ne_zero_of_emultiplicity (emultiplicity_permanent_family hH hc ha hlog hcard h2)

/-- **Theorem D** (a special case of C in plain terms).  Let `n < 2 ^ 24` and
`n ≡ 108, 112, 116, 120` or `124 (mod 128)`.  Then every Hadamard matrix of order `n` has nonzero
permanent.  There is no restriction on the other binary digits of `n`. -/
theorem permanent_ne_zero_mod_128 {H : Matrix α α ℤ} (hH : H.IsHadamard)
    (hmod : Fintype.card α % 128 ∈ [108, 112, 116, 120, 124]) (hlt : Fintype.card α < 2 ^ 24) :
    H.permanent ≠ 0 := by
  have hc : 128 - Fintype.card α % 128 ∈ [4, 8, 12, 16, 20] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmod ⊢
    omega
  have hcard : Fintype.card α =
      2 ^ 7 * (Fintype.card α / 128 + 1) - (128 - Fintype.card α % 128) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmod
    omega
  refine permanent_ne_zero_family hH (K := 7) hc (Nat.succ_pos _) (Or.inr ?_) hcard ?_
  · rw [← hcard]
    have h1 : Nat.log 2 (Fintype.card α) < 24 := by
      refine Nat.log_lt_of_lt_pow ?_ hlt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmod
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmod
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmod
    omega

/-! ## The theorems are not vacuous: Paley's Hadamard matrices -/

section Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Paley's matrix of order `|F| + 1`. -/
def paley (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Matrix (Option F) (Option F) ℤ
  | none, _ => 1
  | some _, none => -1
  | some x, some y => if x = y then 1 else quadraticChar F (y - x)

omit [DecidableEq F] in
lemma ringChar_ne_two (h : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro h2
  have := FiniteField.even_card_of_char_two h2
  omega

lemma sum_char (h : Fintype.card F % 4 = 3) (x : F) : ∑ y, quadraticChar F (y - x) = 0 := by
  rw [← quadraticChar_sum_zero (ringChar_ne_two h)]
  exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => rfl

lemma char_neg (h : Fintype.card F % 4 = 3) (x : F) :
    quadraticChar F (-x) = -quadraticChar F x := by
  have h1 : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one (ringChar_ne_two h), ZMod.χ₄_nat_three_mod_four h]
  rw [← neg_one_mul, map_mul, h1, neg_one_mul]

/-- Jacobsthal's sum. -/
lemma sum_char_mul (h : Fintype.card F % 4 = 3) {x z : F} (hxz : x ≠ z) :
    ∑ y, quadraticChar F (y - x) * quadraticChar F (y - z) = -1 := by
  have hc : z - x ≠ 0 := sub_ne_zero.2 hxz.symm
  have h1 : quadraticChar F ≠ 1 := quadraticChar_ne_one (ringChar_ne_two h)
  have h2 := jacobiSum_nontrivial_inv h1
  rw [(quadraticChar_isQuadratic F).inv, jacobiSum, char_neg h 1, map_one, neg_neg] at h2
  have h3 : ∑ y, quadraticChar F (y - x) * quadraticChar F (y - z) =
      ∑ t, -(quadraticChar F t * quadraticChar F (1 - t)) := by
    symm
    refine Fintype.sum_bijective (fun t => x + (z - x) * t) ?_ _ _ ?_
    · refine (Finite.injective_iff_bijective).1 fun a c hac => ?_
      exact mul_left_cancel₀ hc (add_left_cancel hac)
    · intro t
      have e1 : x + (z - x) * t - x = (z - x) * t := by ring
      have e2 : x + (z - x) * t - z = -((z - x) * (1 - t)) := by ring
      rw [e1, e2, char_neg h, map_mul, map_mul]
      have e3 := quadraticChar_sq_one hc
      linear_combination (quadraticChar F t * quadraticChar F (1 - t)) * e3
  rw [h3, sum_neg_distrib, h2]

/-- Paley's matrix is a Hadamard matrix. -/
theorem paley_isHadamard (h : Fintype.card F % 4 = 3) : (paley F).IsHadamard := by
  have hcard : (Fintype.card (Option F) : ℤ) = Fintype.card F + 1 := by
    rw [Fintype.card_option]; push_cast; ring
  have hsq : ∀ i j, paley F i j * paley F i j = 1 := by
    rintro (_ | x) (_ | y)
    · simp [paley]
    · simp [paley]
    · simp [paley]
    · simp only [paley]
      split_ifs with hxy
      · norm_num
      · have := quadraticChar_sq_one (F := F) (a := y - x) (sub_ne_zero.2 fun hh => hxy hh.symm)
        rw [← sq]; exact this
  -- the row of the core as a character plus a point mass
  have hcore : ∀ x y : F, paley F (some x) (some y) =
      quadraticChar F (y - x) + if x = y then 1 else 0 := by
    intro x y
    simp only [paley]
    split_ifs with hxy
    · subst hxy; simp
    · simp
  have hrow : ∀ x : F, ∑ y : F, paley F (some x) (some y) = 1 := by
    intro x
    rw [sum_congr rfl fun y _ => hcore x y, sum_add_distrib, sum_char h]
    simp
  refine Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ ?_
  · intro i j
    rw [Unitary.mem_iff]
    exact ⟨by simpa using hsq i j, by simpa using hsq i j⟩
  · ext i k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik
      rw [sum_congr rfl fun j _ => hsq i j]
      simp
    · rw [ite_eq_right hik, mul_zero, Fintype.sum_option]
      rcases i with _ | x <;> rcases k with _ | z
      · exact absurd rfl hik
      · simp only [paley, one_mul]
        have := hrow z
        simp only [paley] at this
        rw [this]; norm_num
      · simp only [paley, mul_one]
        have := hrow x
        simp only [paley] at this
        rw [this]; norm_num
      · have hxz : x ≠ z := fun hh => hik (by rw [hh])
        have e : ∀ y ∈ (univ : Finset F), paley F (some x) (some y) * paley F (some z) (some y) =
            quadraticChar F (y - x) * quadraticChar F (y - z) +
            (if x = y then quadraticChar F (y - z) else 0) +
            (if z = y then quadraticChar F (y - x) else 0) := by
          intro y _
          rw [hcore, hcore]
          by_cases h1 : x = y
          · subst h1
            rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hxz.symm, ite_eq_right hxz.symm]
            ring
          · by_cases h2 : z = y
            · subst h2
              rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl]
              ring
            · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
              ring
        rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_char_mul h hxz]
        simp only [paley, sum_ite_eq, mem_univ, ite_true]
        have : quadraticChar F (z - x) = -quadraticChar F (x - z) := by
          rw [← char_neg h, neg_sub]
        rw [this]; ring
  · exact IsRegular.of_ne_zero (by rw [hcard]; positivity)

instance : Fact (Nat.Prime 31) := ⟨by decide +kernel⟩
instance : Fact (Nat.Prime 59) := ⟨by decide +kernel⟩
instance : Fact (Nat.Prime 8311) := ⟨by norm_num⟩

/-- Order 32, the first order beyond Wanless's computation: an instance of Theorem B. -/
theorem paley_32 : (paley (ZMod 31)).IsHadamard ∧ Fintype.card (Option (ZMod 31)) = 32 ∧
    (paley (ZMod 31)).permanent ≠ 0 := by
  have h : Fintype.card (ZMod 31) % 4 = 3 := by rw [ZMod.card]
  have hc : Fintype.card (Option (ZMod 31)) = 32 := by rw [Fintype.card_option, ZMod.card]
  exact ⟨paley_isHadamard h, hc,
    permanent_ne_zero_of_lt_64 (paley_isHadamard h) (by omega) (by omega)⟩

/-- Order 60: an instance of Theorems A, B and C. -/
theorem paley_60 : (paley (ZMod 59)).IsHadamard ∧ Fintype.card (Option (ZMod 59)) = 60 ∧
    (paley (ZMod 59)).permanent ≠ 0 := by
  have h : Fintype.card (ZMod 59) % 4 = 3 := by rw [ZMod.card]
  have hc : Fintype.card (Option (ZMod 59)) = 60 := by rw [Fintype.card_option, ZMod.card]
  exact ⟨paley_isHadamard h, hc,
    permanent_ne_zero_family (paley_isHadamard h) (K := 6) (a := 1) (c := 4) (by decide)
      (by norm_num) (Or.inl rfl) (by rw [hc]; norm_num) (by omega)⟩

/-- Order 8312 = 10000001111000₂ (nine zero digits): an instance of Theorem D. -/
theorem paley_8312 : (paley (ZMod 8311)).IsHadamard ∧ Fintype.card (Option (ZMod 8311)) = 8312 ∧
    (paley (ZMod 8311)).permanent ≠ 0 := by
  have h : Fintype.card (ZMod 8311) % 4 = 3 := by rw [ZMod.card]
  have hc : Fintype.card (Option (ZMod 8311)) = 8312 := by rw [Fintype.card_option, ZMod.card]
  exact ⟨paley_isHadamard h, hc, permanent_ne_zero_mod_128 (paley_isHadamard h)
    (by rw [hc]; decide) (by rw [hc]; norm_num)⟩

end Paley

/-! ## Faithfulness checks -/

/-- Mathlib's `IsHadamard` over `ℤ` is the classical definition. -/
theorem isHadamard_iff_classical {H : Matrix α α ℤ} (hpos : 0 < Fintype.card α) :
    H.IsHadamard ↔ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      H * H.transpose = (Fintype.card α : ℤ) • (1 : Matrix α α ℤ) := by
  rw [Matrix.isHadamard_iff_mul_conjTranspose (IsRegular.of_ne_zero (by exact_mod_cast hpos.ne')),
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Unitary.mem_iff_eq_one_or_eq_neg_one]

/-- Wanless's two properties in one: `2 ^ v` divides `per H` exactly when it divides `n!`. -/
theorem two_pow_dvd_permanent_iff {H : Matrix α α ℤ} (hH : H.IsHadamard)
    (h2 : 2 < Fintype.card α) (h64 : Fintype.card α < 64) (v : ℕ) :
    (2 : ℤ) ^ v ∣ H.permanent ↔ 2 ^ v ∣ (Fintype.card α).factorial := by
  rw [emultiplicity_eq_emultiplicity_iff.1 (emultiplicity_permanent_of_lt_64 hH h2 h64) v]
  exact_mod_cast Iff.rfl

/-- The condition `2 < n` cannot be dropped: the Hadamard matrix of order 2 has permanent 0. -/
theorem order_two : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ).IsHadamard ∧
    (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ).permanent = 0 := by
  constructor
  · rw [isHadamard_iff_classical (by decide)]
    refine ⟨?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · decide

end HadamardPermanent
