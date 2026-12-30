import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Complete Resolution of Makar-Limanov's Problem 14 (`ARXM-30075`)

Source: Leonid Makar-Limanov, Problem 14 in *"Open problems of the conference Automorphisms
of Affine Spaces"* (Radboud University Nijmegen, July 2009), `arXiv:0909.1462v1`, catalog ID
`ARXM-30075`.

> **Problem 14 (Makar-Limanov).** Let `A, B` be rings. Suppose that `A ⊗ B = F_n`, a free
> associative algebra of rank `n`. Does it imply that `A, B` are both free associative
> algebras too?

## Main Machine-Checked Results

1. **`ARXM30075.freeAlgebra_tensor_indecomposable_domain`**:
   For *every* commutative integral domain `R`, *every* linearly ordered index type `α`, and
   *all* associative unital `R`-algebras `A, B` with `A ⊗[R] B ≃ₐ[R] FreeAlgebra R α`, either
   `(Nonempty (A ≃ₐ[R] R) ∧ Nonempty (B ≃ₐ[R] FreeAlgebra R α))` or
   `(Nonempty (A ≃ₐ[R] FreeAlgebra R α) ∧ Nonempty (B ≃ₐ[R] R))`.
2. **`ARXM30075.makarLimanov_problem14_field`**:
   Specialization to any field `k` (arbitrary characteristic) and any finite rank `n : ℕ`:
   if `A ⊗[k] B ≃ₐ[k] FreeAlgebra k (Fin n)`, then both `A` and `B` are free associative
   `k`-algebras (one of rank `0` and one of rank `n`).
3. **`ARXM30075.makarLimanov_problem14_rings`**:
   Specialization to arbitrary associative unital rings (`R = ℤ`) and any rank `n : ℕ`:
   if `A ⊗[ℤ] B ≃+* FreeAlgebra ℤ (Fin n)`, then both `A` and `B` are free associative
   rings (one of rank `0` and one of rank `n`).
-/

namespace ARXM30075

open scoped TensorProduct BigOperators

/-! ### Part 1: ShortLex (Deg-Lex) Linear Order on Words and Commuting-Word Uniqueness -/

/-- Strict length-first lexicographic (deg-lex / ShortLex) order on words `List α`. -/
def shortLexLt {α : Type*} [LinearOrder α] (u v : List α) : Prop :=
  u.length < v.length ∨ (u.length = v.length ∧ List.Lex (· < ·) u v)

lemma list_lex_irrefl {α : Type*} [LinearOrder α] : ∀ u : List α, ¬ List.Lex (· < ·) u u
  | [], h => by cases h
  | _ :: u, h => by
    cases h with
    | rel hab => exact lt_irrefl _ hab
    | cons htail => exact list_lex_irrefl u htail

lemma list_lex_trans {α : Type*} [LinearOrder α] :
    ∀ {u v w : List α}, List.Lex (· < ·) u v → List.Lex (· < ·) v w → List.Lex (· < ·) u w
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => List.Lex.nil
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | a :: u, b :: v, c :: w, h1, h2 => by
    cases h1 with
    | rel hab =>
      cases h2 with
      | rel hbc => exact List.Lex.rel (lt_trans hab hbc)
      | cons _ => exact List.Lex.rel hab
    | cons h1' =>
      cases h2 with
      | rel hbc => exact List.Lex.rel hbc
      | cons h2' => exact List.Lex.cons (list_lex_trans h1' h2')

lemma shortLexLt_irrefl {α : Type*} [LinearOrder α] (u : List α) : ¬ shortLexLt u u := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact list_lex_irrefl u h

lemma shortLexLt_trans {α : Type*} [LinearOrder α] {u v w : List α}
    (h1 : shortLexLt u v) (h2 : shortLexLt v w) : shortLexLt u w := by
  rcases h1 with hlen1 | ⟨heq1, hlex1⟩
  · rcases h2 with hlen2 | ⟨heq2, _⟩
    · exact Or.inl (lt_trans hlen1 hlen2)
    · exact Or.inl (heq2 ▸ hlen1)
  · rcases h2 with hlen2 | ⟨heq2, hlex2⟩
    · exact Or.inl (heq1 ▸ hlen2)
    · exact Or.inr ⟨heq1.trans heq2, list_lex_trans hlex1 hlex2⟩

lemma list_lex_trichotomy_of_length_eq {α : Type*} [LinearOrder α] :
    ∀ {u v : List α}, u.length = v.length →
      List.Lex (· < ·) u v ∨ u = v ∨ List.Lex (· < ·) v u
  | [], [], _ => Or.inr (Or.inl rfl)
  | a :: u, b :: v, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (List.Lex.rel hab)
    · rcases list_lex_trichotomy_of_length_eq hlen with h1 | rfl | h2
      · exact Or.inl (List.Lex.cons h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (List.Lex.cons h2))
    · exact Or.inr (Or.inr (List.Lex.rel hba))

lemma shortLexLt_trichotomy {α : Type*} [LinearOrder α] (u v : List α) :
    shortLexLt u v ∨ u = v ∨ shortLexLt v u := by
  rcases lt_trichotomy u.length v.length with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases list_lex_trichotomy_of_length_eq heq with h1 | rfl | h2
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

lemma list_lex_append_right {α : Type*} [LinearOrder α] :
    ∀ {u v : List α} (w : List α), u.length = v.length →
      List.Lex (· < ·) u v → List.Lex (· < ·) (u ++ w) (v ++ w)
  | [], [], _, _, h => by cases h
  | _ :: u, _ :: v, w, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    cases h with
    | rel hab => exact List.Lex.rel hab
    | cons htail => exact List.Lex.cons (list_lex_append_right w hlen htail)

lemma list_lex_append_left {α : Type*} [LinearOrder α] (w : List α) {u v : List α}
    (h : List.Lex (· < ·) u v) : List.Lex (· < ·) (w ++ u) (w ++ v) := by
  induction w with
  | nil => simpa using h
  | cons _ _ ih => exact List.Lex.cons ih

lemma shortLexLt_append_right {α : Type*} [LinearOrder α] {u v : List α} (w : List α)
    (h : shortLexLt u v) : shortLexLt (u ++ w) (v ++ w) := by
  rcases h with hlen | ⟨heq, hlex⟩
  · left; simp only [List.length_append]; omega
  · right
    refine ⟨by simp only [List.length_append, heq], list_lex_append_right w heq hlex⟩

lemma shortLexLt_append_left {α : Type*} [LinearOrder α] (w : List α) {u v : List α}
    (h : shortLexLt u v) : shortLexLt (w ++ u) (w ++ v) := by
  rcases h with hlen | ⟨heq, hlex⟩
  · left; simp only [List.length_append]; omega
  · right
    refine ⟨by simp only [List.length_append, heq], list_lex_append_left w hlex⟩

lemma shortLexLt_append_of_le_lt {α : Type*} [LinearOrder α] {u₁ u₂ v₁ v₂ : List α}
    (hu : shortLexLt u₁ u₂ ∨ u₁ = u₂) (hv : shortLexLt v₁ v₂) :
    shortLexLt (u₁ ++ v₁) (u₂ ++ v₂) := by
  rcases hu with hlt | rfl
  · exact shortLexLt_trans (shortLexLt_append_right v₁ hlt) (shortLexLt_append_left u₂ hv)
  · exact shortLexLt_append_left u₁ hv

lemma shortLexLt_append_of_lt_le {α : Type*} [LinearOrder α] {u₁ u₂ v₁ v₂ : List α}
    (hu : shortLexLt u₁ u₂) (hv : shortLexLt v₁ v₂ ∨ v₁ = v₂) :
    shortLexLt (u₁ ++ v₁) (u₂ ++ v₂) := by
  rcases hv with hlt | rfl
  · exact shortLexLt_trans (shortLexLt_append_right v₁ hu) (shortLexLt_append_left u₂ hlt)
  · exact shortLexLt_append_right v₁ hu

/-- Every nonempty finite set of words has a unique maximum under `shortLexLt`. -/
lemma exists_shortLexMax {α : Type*} [LinearOrder α] (s : Finset (List α)) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ w ∈ s, w = m ∨ shortLexLt w m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t _ ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih ht
      rcases shortLexLt_trichotomy a m with hlt | rfl | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwt
        · exact Or.inr hlt
        · exact hmax w hwt
      · refine ⟨a, Finset.mem_insert_self a t, ?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwt
        · exact Or.inl rfl
        · exact hmax w hwt
      · refine ⟨a, Finset.mem_insert_self a t, ?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwt
        · exact Or.inl rfl
        · rcases hmax w hwt with rfl | hwm
          · exact Or.inr hgt
          · exact Or.inr (shortLexLt_trans hwm hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      refine ⟨a, Finset.mem_singleton_self a, ?_⟩
      intro w hw
      exact Or.inl (Finset.mem_singleton.mp hw)

/-- **Commuting-Words Uniqueness:** For any nonempty word `w` and any length `L`,
at most one word `v` of length `L` commutes with `w` (`v ++ w = w ++ v`). -/
lemma comm_word_unique_of_length {α : Type*} {w : List α} (hw : 0 < w.length) :
    ∀ L : ℕ, ∀ v₁ v₂ : List α,
      v₁.length = L → v₂.length = L →
      v₁ ++ w = w ++ v₁ → v₂ ++ w = w ++ v₂ → v₁ = v₂ := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro v₁ v₂ hL1 hL2 hc1 hc2
    by_cases hle : L ≤ w.length
    · have ht1 : v₁ = w.take L := by
        have := congrArg (List.take L) hc1
        rw [List.take_left' hL1, List.take_append_of_le_length hle] at this
        exact this
      have ht2 : v₂ = w.take L := by
        have := congrArg (List.take L) hc2
        rw [List.take_left' hL2, List.take_append_of_le_length hle] at this
        exact this
      exact ht1.trans ht2.symm
    · have hlt : w.length < L := Nat.lt_of_not_ge hle
      have hp1 : v₁.take w.length = w := by
        have := congrArg (List.take w.length) hc1
        rw [List.take_append_of_le_length (by omega), List.take_left' rfl] at this
        exact this
      have hp2 : v₂.take w.length = w := by
        have := congrArg (List.take w.length) hc2
        rw [List.take_append_of_le_length (by omega), List.take_left' rfl] at this
        exact this
      set r₁ := v₁.drop w.length
      set r₂ := v₂.drop w.length
      have hv1 : v₁ = w ++ r₁ := by
        rw [← hp1, List.take_append_drop]
      have hv2 : v₂ = w ++ r₂ := by
        rw [← hp2, List.take_append_drop]
      have hr1_len : r₁.length = L - w.length := by simp [r₁, hL1]
      have hr2_len : r₂.length = L - w.length := by simp [r₂, hL2]
      have hrc1 : r₁ ++ w = w ++ r₁ := by
        have h : w ++ (r₁ ++ w) = w ++ (w ++ r₁) := by
          rw [← List.append_assoc, ← hv1, hc1, hv1]
        exact List.append_cancel_left h
      have hrc2 : r₂ ++ w = w ++ r₂ := by
        have h : w ++ (r₂ ++ w) = w ++ (w ++ r₂) := by
          rw [← List.append_assoc, ← hv2, hc2, hv2]
        exact List.append_cancel_left h
      have hreq : r₁ = r₂ := ih (L - w.length) (by omega) r₁ r₂ hr1_len hr2_len hrc1 hrc2
      rw [hv1, hv2, hreq]

/-! ### Part 2: Leading Words and Degree in `MonoidAlgebra k (FreeMonoid α)` -/

section MonoidAlgebraWords

variable {k : Type*} [Field k] {α : Type*} [LinearOrder α]

private lemma freeMonoid_toList_injective {α : Type*} :
    Function.Injective (FreeMonoid.toList (α := α)) := by
  intro a b h
  have := congrArg FreeMonoid.ofList h
  simpa using this

/-- View a `MonoidAlgebra k (FreeMonoid α)` element's support as a `Finset (List α)`. -/
noncomputable def wordSupp (f : MonoidAlgebra k (FreeMonoid α)) : Finset (List α) :=
  f.coeff.support.map ⟨FreeMonoid.toList, freeMonoid_toList_injective⟩

omit [LinearOrder α] in
lemma mem_wordSupp_iff {f : MonoidAlgebra k (FreeMonoid α)} {w : List α} :
    w ∈ wordSupp f ↔ f.coeff (FreeMonoid.ofList w) ≠ 0 := by
  simp only [wordSupp, Finset.mem_map, Function.Embedding.coeFn_mk, Finsupp.mem_support_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    simpa using hm
  · intro h
    exact ⟨FreeMonoid.ofList w, h, by simp⟩

omit [LinearOrder α] in
lemma wordSupp_nonempty {f : MonoidAlgebra k (FreeMonoid α)} (hf : f ≠ 0) :
    (wordSupp f).Nonempty := by
  have hfc : f.coeff ≠ 0 := by
    intro h0
    apply hf
    exact MonoidAlgebra.ext (by rw [h0]; rfl)
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr hfc
  exact ⟨FreeMonoid.toList m, Finset.mem_map.mpr ⟨m, hm, rfl⟩⟩

/-- Leading word of a nonzero element of `MonoidAlgebra k (FreeMonoid α)` under `shortLexLt`. -/
noncomputable def leadWord (f : MonoidAlgebra k (FreeMonoid α)) : List α := by
  classical
  exact if hf : f ≠ 0 then (exists_shortLexMax (wordSupp f) (wordSupp_nonempty hf)).choose else []

lemma leadWord_mem_supp {f : MonoidAlgebra k (FreeMonoid α)} (hf : f ≠ 0) :
    leadWord f ∈ wordSupp f := by
  classical
  unfold leadWord
  rw [dite_eq_left hf]
  exact (exists_shortLexMax (wordSupp f) (wordSupp_nonempty hf)).choose_spec.1

lemma leadWord_coeff_ne_zero {f : MonoidAlgebra k (FreeMonoid α)} (hf : f ≠ 0) :
    f.coeff (FreeMonoid.ofList (leadWord f)) ≠ 0 :=
  mem_wordSupp_iff.mp (leadWord_mem_supp hf)

lemma le_leadWord_of_mem_supp {f : MonoidAlgebra k (FreeMonoid α)} (hf : f ≠ 0)
    {w : List α} (hw : w ∈ wordSupp f) :
    w = leadWord f ∨ shortLexLt w (leadWord f) := by
  classical
  unfold leadWord
  rw [dite_eq_left hf]
  exact (exists_shortLexMax (wordSupp f) (wordSupp_nonempty hf)).choose_spec.2 w hw

lemma coeff_eq_zero_of_shortLexLt {f : MonoidAlgebra k (FreeMonoid α)} (hf : f ≠ 0)
    {w : List α} (hlt : shortLexLt (leadWord f) w) :
    f.coeff (FreeMonoid.ofList w) = 0 := by
  by_contra hne
  have hw : w ∈ wordSupp f := mem_wordSupp_iff.mpr hne
  rcases le_leadWord_of_mem_supp hf hw with rfl | hback
  · exact shortLexLt_irrefl _ hlt
  · exact shortLexLt_irrefl _ (shortLexLt_trans hlt hback)

/-- Total degree of `f` (length of its leading word, or `0` for `f = 0`). -/
noncomputable def wordDeg (f : MonoidAlgebra k (FreeMonoid α)) : ℕ :=
  (leadWord f).length

lemma length_le_wordDeg_of_mem_supp {f : MonoidAlgebra k (FreeMonoid α)} (hf : f ≠ 0)
    {w : List α} (hw : w ∈ wordSupp f) :
    w.length ≤ wordDeg f := by
  rcases le_leadWord_of_mem_supp hf hw with rfl | hlt
  · exact le_rfl
  · rcases hlt with h | ⟨heq, _⟩
    · exact le_of_lt h
    · exact le_of_eq heq

/-- Leading-word multiplicativity and non-vanishing of products in `MonoidAlgebra k (FreeMonoid α)`. -/
lemma mul_ne_zero_and_leadWord_mul {f g : MonoidAlgebra k (FreeMonoid α)}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    f * g ≠ 0 ∧ leadWord (f * g) = leadWord f ++ leadWord g := by
  classical
  set uf := FreeMonoid.ofList (leadWord f)
  set vg := FreeMonoid.ofList (leadWord g)
  have hprod_coeff : (f * g).coeff (uf * vg) = f.coeff uf * g.coeff vg := by
    rw [MonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single uf]
    · rw [Finsupp.sum_eq_single vg]
      · simp
      · intro b _ hne
        rw [ite_eq_right]
        intro heq
        have heq' : FreeMonoid.toList (uf * b) = FreeMonoid.toList (uf * vg) := congrArg _ heq
        simp only [FreeMonoid.toList_mul] at heq'
        exact hne (freeMonoid_toList_injective (List.append_cancel_left heq'))
      · intro _; simp
    · intro a ha hne
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b hb
      rw [ite_eq_right]
      intro heq
      have ha_supp : FreeMonoid.toList a ∈ wordSupp f :=
        Finset.mem_map.mpr ⟨a, Finsupp.mem_support_iff.mpr ha, rfl⟩
      have hb_supp : FreeMonoid.toList b ∈ wordSupp g := Finset.mem_map.mpr ⟨b, hb, rfl⟩
      have ha_lt : shortLexLt (FreeMonoid.toList a) (leadWord f) := by
        rcases le_leadWord_of_mem_supp hf ha_supp with h | h
        · exfalso; apply hne
          exact freeMonoid_toList_injective (by simpa [uf] using h)
        · exact h
      have hb_le : shortLexLt (FreeMonoid.toList b) (leadWord g) ∨
          FreeMonoid.toList b = leadWord g := by
        rcases le_leadWord_of_mem_supp hg hb_supp with h | h
        · exact Or.inr h
        · exact Or.inl h
      have hlt : shortLexLt (FreeMonoid.toList a ++ FreeMonoid.toList b)
          (leadWord f ++ leadWord g) := shortLexLt_append_of_lt_le ha_lt hb_le
      have heq' : FreeMonoid.toList a ++ FreeMonoid.toList b = leadWord f ++ leadWord g := by
        have := congrArg FreeMonoid.toList heq
        simpa [uf, vg] using this
      rw [heq'] at hlt
      exact shortLexLt_irrefl _ hlt
    · intro _; simp
  have hcoeff_ne : (f * g).coeff (uf * vg) ≠ 0 := by
    rw [hprod_coeff]
    exact mul_ne_zero (leadWord_coeff_ne_zero hf) (leadWord_coeff_ne_zero hg)
  have hfg_ne : f * g ≠ 0 := by
    intro h0
    rw [h0] at hcoeff_ne
    exact hcoeff_ne rfl
  refine ⟨hfg_ne, ?_⟩
  have hmem : leadWord f ++ leadWord g ∈ wordSupp (f * g) := by
    rw [mem_wordSupp_iff]
    have : FreeMonoid.ofList (leadWord f ++ leadWord g) = uf * vg := by
      simp [uf, vg]
    rw [this]
    exact hcoeff_ne
  rcases le_leadWord_of_mem_supp hfg_ne hmem with h | hlt
  · exact h.symm
  · exfalso
    have hmem_lead := leadWord_mem_supp hfg_ne
    have hne_lead : (f * g).coeff (FreeMonoid.ofList (leadWord (f * g))) ≠ 0 :=
      mem_wordSupp_iff.mp hmem_lead
    rw [MonoidAlgebra.coeff_mul] at hne_lead
    have hzero : (f.coeff.sum fun a x => g.coeff.sum fun b y =>
        if a * b = FreeMonoid.ofList (leadWord (f * g)) then x * y else 0) = 0 := by
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b hb
      rw [ite_eq_right]
      intro heq
      have ha_le : shortLexLt (FreeMonoid.toList a) (leadWord f) ∨
          FreeMonoid.toList a = leadWord f :=
        (le_leadWord_of_mem_supp hf (Finset.mem_map.mpr ⟨a, ha, rfl⟩)).symm
      have hb_le : shortLexLt (FreeMonoid.toList b) (leadWord g) ∨
          FreeMonoid.toList b = leadWord g :=
        (le_leadWord_of_mem_supp hg (Finset.mem_map.mpr ⟨b, hb, rfl⟩)).symm
      have hle_prod : shortLexLt (FreeMonoid.toList a ++ FreeMonoid.toList b)
          (leadWord f ++ leadWord g) ∨
          FreeMonoid.toList a ++ FreeMonoid.toList b = leadWord f ++ leadWord g := by
        rcases ha_le with ha1 | ha2
        · exact Or.inl (shortLexLt_append_of_lt_le ha1 hb_le)
        · rcases hb_le with hb1 | hb2
          · exact Or.inl (shortLexLt_append_of_le_lt (Or.inr ha2) hb1)
          · exact Or.inr (by rw [ha2, hb2])
      have heq' : FreeMonoid.toList a ++ FreeMonoid.toList b = leadWord (f * g) := by
        have := congrArg FreeMonoid.toList heq
        simpa using this
      rw [heq'] at hle_prod
      rcases hle_prod with h1 | h2
      · exact shortLexLt_irrefl _ (shortLexLt_trans hlt h1)
      · rw [h2] at hlt
        exact shortLexLt_irrefl _ hlt
    exact hne_lead hzero

lemma pow_ne_zero_and_leadWord_pow {f : MonoidAlgebra k (FreeMonoid α)} (hf : f ≠ 0) :
    ∀ n : ℕ, f ^ n ≠ 0 ∧ wordDeg (f ^ n) = n * wordDeg f
  | 0 => by
    classical
    refine ⟨one_ne_zero, ?_⟩
    have h1 : (1 : MonoidAlgebra k (FreeMonoid α)) ≠ 0 := one_ne_zero
    have hsupp : wordSupp (1 : MonoidAlgebra k (FreeMonoid α)) = {[]} := by
      ext w
      rw [mem_wordSupp_iff, Finset.mem_singleton]
      simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not]
      constructor
      · intro h
        have := congrArg FreeMonoid.toList h
        simpa using this.symm
      · rintro rfl; rfl
    have hm : leadWord (1 : MonoidAlgebra k (FreeMonoid α)) ∈ ({[]} : Finset (List α)) := by
      rw [← hsupp]; exact leadWord_mem_supp h1
    simp [wordDeg, Finset.mem_singleton.mp hm]
  | n + 1 => by
    obtain ⟨hn, hdn⟩ := pow_ne_zero_and_leadWord_pow hf n
    rw [pow_succ]
    obtain ⟨hmul, hlw⟩ := mul_ne_zero_and_leadWord_mul hn hf
    refine ⟨hmul, ?_⟩
    simp only [wordDeg, hlw, List.length_append]
    have hdn' : (leadWord (f ^ n)).length = n * (leadWord f).length := hdn
    rw [hdn']
    ring

lemma wordDeg_le_of_all_supp {f : MonoidAlgebra k (FreeMonoid α)} {N : ℕ}
    (h : ∀ w ∈ wordSupp f, w.length ≤ N) : wordDeg f ≤ N := by
  by_cases hf : f ≠ 0
  · exact h (leadWord f) (leadWord_mem_supp hf)
  · push Not at hf
    simp [wordDeg, leadWord, hf]

lemma wordDeg_add_le {f g : MonoidAlgebra k (FreeMonoid α)} {N : ℕ}
    (hf : wordDeg f ≤ N) (hg : wordDeg g ≤ N) : wordDeg (f + g) ≤ N := by
  apply wordDeg_le_of_all_supp
  intro w hw
  rw [mem_wordSupp_iff, MonoidAlgebra.coeff_add, Finsupp.add_apply] at hw
  by_cases h1 : f.coeff (FreeMonoid.ofList w) ≠ 0
  · exact le_trans (length_le_wordDeg_of_mem_supp (by intro h0; rw [h0] at h1; exact h1 rfl)
      (mem_wordSupp_iff.mpr h1)) hf
  · push Not at h1
    rw [h1, zero_add] at hw
    exact le_trans (length_le_wordDeg_of_mem_supp (by intro h0; rw [h0] at hw; exact hw rfl)
      (mem_wordSupp_iff.mpr hw)) hg

lemma wordDeg_smul_le (c : k) {f : MonoidAlgebra k (FreeMonoid α)} {N : ℕ}
    (hf : wordDeg f ≤ N) : wordDeg (c • f) ≤ N := by
  apply wordDeg_le_of_all_supp
  intro w hw
  rw [mem_wordSupp_iff, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hw
  have h1 : f.coeff (FreeMonoid.ofList w) ≠ 0 := right_ne_zero_of_mul hw
  exact le_trans (length_le_wordDeg_of_mem_supp (by intro h0; rw [h0] at h1; exact h1 rfl)
    (mem_wordSupp_iff.mpr h1)) hf

/-- Any element of positive degree has `k`-linearly independent powers `{u^i : i < m}`. -/
lemma linearIndependent_powers_of_pos_wordDeg {u : MonoidAlgebra k (FreeMonoid α)}
    (hu : u ≠ 0) (hpos : 0 < wordDeg u) (m : ℕ) :
    LinearIndependent k (fun i : Fin m => u ^ (i : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  have hsupp : (Finset.univ.filter (fun i : Fin m => c i ≠ 0)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    intro i
    by_contra hci
    have : i ∈ Finset.univ.filter (fun i : Fin m => c i ≠ 0) := by simp [hci]
    rw [hemp] at this
    exact Finset.notMem_empty i this
  set S := Finset.univ.filter (fun i : Fin m => c i ≠ 0)
  set j := S.max' hsupp
  have hjS : j ∈ S := Finset.max'_mem S hsupp
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hjS).2
  have hpowj := pow_ne_zero_and_leadWord_pow hu (j : ℕ)
  set w := leadWord (u ^ (j : ℕ))
  have hwlen : w.length = (j : ℕ) * wordDeg u := hpowj.2
  have hsum_w : (∑ i : Fin m, c i • u ^ (i : ℕ)).coeff (FreeMonoid.ofList w) = 0 := by
    rw [hc]; rfl
  have hsum_coeff : ∀ s : Finset (Fin m),
      (∑ i ∈ s, c i • u ^ (i : ℕ)).coeff (FreeMonoid.ofList w) =
        ∑ i ∈ s, (c i • u ^ (i : ℕ)).coeff (FreeMonoid.ofList w) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp [Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  rw [hsum_coeff] at hsum_w
  rw [Finset.sum_eq_single j] at hsum_w
  · rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hsum_w
    exact mul_ne_zero hcj (leadWord_coeff_ne_zero hpowj.1) hsum_w
  · intro i _ hij
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hci : c i = 0
    · simp [hci]
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
      have hile : i ≤ j := Finset.le_max' S i hiS
      have hilt : (i : ℕ) < (j : ℕ) := lt_of_le_of_ne hile (fun h => hij (Fin.ext h))
      have hpowi := pow_ne_zero_and_leadWord_pow hu (i : ℕ)
      have hlt_len : (leadWord (u ^ (i : ℕ))).length < w.length := by
        rw [hwlen]
        have : wordDeg (u ^ (i : ℕ)) = (i : ℕ) * wordDeg u := hpowi.2
        rw [← wordDeg, this]
        exact Nat.mul_lt_mul_of_pos_right hilt hpos
      have hzero : (u ^ (i : ℕ)).coeff (FreeMonoid.ofList w) = 0 :=
        coeff_eq_zero_of_shortLexLt hpowi.1 (Or.inl hlt_len)
      rw [hzero, mul_zero]
  · intro hj_abs; exact absurd (Finset.mem_univ j) hj_abs

/-- **Leading-Word Dimension Bound:**
If a finite-dimensional subspace `V` of `MonoidAlgebra k (FreeMonoid α)` has every nonzero
element's leading word in a `Finset T`, then `Module.finrank k V ≤ T.card`. -/
lemma finrank_le_card_of_leadWord_mem :
    ∀ (T : Finset (List α)) (V : Submodule k (MonoidAlgebra k (FreeMonoid α))),
      (∀ v ∈ V, v ≠ 0 → leadWord v ∈ T) →
      Module.Finite k V →
      Module.finrank k V ≤ T.card := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro V hV _
    have hbot : V = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hne
      exact Finset.notMem_empty _ (hV v hv hne)
    subst hbot
    simp
  | insert w₀ T' hw₀ ih =>
    intro V hV hfin
    let φ : V →ₗ[k] k :=
      { toFun := fun v => (v : MonoidAlgebra k (FreeMonoid α)).coeff (FreeMonoid.ofList w₀)
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp }
    let K : Submodule k (MonoidAlgebra k (FreeMonoid α)) :=
      (LinearMap.ker φ).map V.subtype
    have hK_mem : ∀ v ∈ K, v ≠ 0 → leadWord v ∈ T' := by
      rintro v ⟨⟨x, hxV⟩, hxker, rfl⟩ hvne
      have hmem : leadWord x ∈ insert w₀ T' := hV x hxV hvne
      rcases Finset.mem_insert.mp hmem with hEq | hT'
      · exfalso
        have hzero : x.coeff (FreeMonoid.ofList w₀) = 0 := hxker
        rw [← hEq] at hzero
        exact leadWord_coeff_ne_zero hvne hzero
      · exact hT'
    have hK_fin : Module.Finite k K := by
      have : K ≤ V := by
        rintro v ⟨⟨x, hxV⟩, _, rfl⟩
        exact hxV
      exact Module.Finite.of_injective (Submodule.inclusion this) (Submodule.inclusion_injective this)
    have hK_le : Module.finrank k K ≤ T'.card := ih K hK_mem hK_fin
    have hK_eq_ker : Module.finrank k K = Module.finrank k (LinearMap.ker φ) := by
      exact LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective V.subtype (Submodule.injective_subtype V) (LinearMap.ker φ)).symm
    have hrank_null := LinearMap.finrank_range_add_finrank_ker φ
    have hrange_le : Module.finrank k (LinearMap.range φ) ≤ 1 := by
      have h := Submodule.finrank_le (LinearMap.range φ)
      simpa using h
    rw [Finset.card_insert_of_notMem hw₀]
    omega

/-- **Core No-Two-Commuting-Independent-Elements Theorem in `MonoidAlgebra k (FreeMonoid α)`:**
No two commuting positive-degree elements `u, v` can have `k`-linearly independent monomials
`{u^i * v^j}` for `0 ≤ i, j ≤ wordDeg u + wordDeg v`. -/
theorem not_comm_linIndep_powers {u v : MonoidAlgebra k (FreeMonoid α)}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hpu : 0 < wordDeg u) (hpv : 0 < wordDeg v)
    (hcomm : u * v = v * u) :
    ¬ LinearIndependent k (fun p : Fin (wordDeg u + wordDeg v + 1) × Fin (wordDeg u + wordDeg v + 1) =>
        u ^ (p.1 : ℕ) * v ^ (p.2 : ℕ)) := by
  classical
  intro hlin
  set K := wordDeg u + wordDeg v
  set N := K * K
  let F : Fin (K + 1) × Fin (K + 1) → MonoidAlgebra k (FreeMonoid α) :=
    fun p => u ^ (p.1 : ℕ) * v ^ (p.2 : ℕ)
  set V : Submodule k (MonoidAlgebra k (FreeMonoid α)) := Submodule.span k (Set.range F)
  have hfinV : Module.Finite k V := Module.Finite.span_of_finite k (Set.finite_range F)
  have hdim_eq : Module.finrank k V = (K + 1) * (K + 1) := by
    have hfr := finrank_span_eq_card hlin
    simpa [V, F, Fintype.card_prod, Fintype.card_fin] using hfr
  have hcomm_V : ∀ h ∈ V, h * u = u * h := by
    intro h hh
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [add_mul, mul_add, hx, hy])
      (fun c x _ hx => by rw [smul_mul_assoc, mul_smul_comm, hx]) hh
    rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp [F]
    have hcomm_vpow : v ^ (j : ℕ) * u = u * v ^ (j : ℕ) := Commute.pow_left hcomm.symm (j : ℕ)
    calc u ^ (i : ℕ) * v ^ (j : ℕ) * u
        = u ^ (i : ℕ) * (v ^ (j : ℕ) * u) := mul_assoc _ _ _
      _ = u ^ (i : ℕ) * (u * v ^ (j : ℕ)) := by rw [hcomm_vpow]
      _ = (u ^ (i : ℕ) * u) * v ^ (j : ℕ) := (mul_assoc _ _ _).symm
      _ = (u * u ^ (i : ℕ)) * v ^ (j : ℕ) := by rw [Commute.pow_self u (i : ℕ)]
      _ = u * (u ^ (i : ℕ) * v ^ (j : ℕ)) := mul_assoc _ _ _
  have hdeg_V : ∀ h ∈ V, wordDeg h ≤ N := by
    intro h hh
    refine Submodule.span_induction ?_ (by simp [wordDeg, leadWord])
      (fun x y _ _ hx hy => wordDeg_add_le hx hy)
      (fun c x _ hx => wordDeg_smul_le c hx) hh
    rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp [F]
    obtain ⟨hpi, hdi⟩ := pow_ne_zero_and_leadWord_pow hu (i : ℕ)
    obtain ⟨hpj, hdj⟩ := pow_ne_zero_and_leadWord_pow hv (j : ℕ)
    obtain ⟨_, hlw⟩ := mul_ne_zero_and_leadWord_mul hpi hpj
    have hdeg_prod : wordDeg (u ^ (i : ℕ) * v ^ (j : ℕ)) =
        (i : ℕ) * wordDeg u + (j : ℕ) * wordDeg v := by
      simp only [wordDeg, hlw, List.length_append]
      exact congrArg₂ (· + ·) hdi hdj
    rw [hdeg_prod]
    have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.isLt
    have hjK : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.isLt
    have h1 : (i : ℕ) * wordDeg u ≤ K * wordDeg u := Nat.mul_le_mul_right _ hiK
    have h2 : (j : ℕ) * wordDeg v ≤ K * wordDeg v := Nat.mul_le_mul_right _ hjK
    calc (i : ℕ) * wordDeg u + (j : ℕ) * wordDeg v
        ≤ K * wordDeg u + K * wordDeg v := Nat.add_le_add h1 h2
      _ = K * (wordDeg u + wordDeg v) := (mul_add K _ _).symm
      _ = N := rfl
  have hcomm_lw : ∀ h ∈ V, h ≠ 0 →
      leadWord h ++ leadWord u = leadWord u ++ leadWord h ∧ (leadWord h).length ≤ N := by
    intro h hh hne
    refine ⟨?_, hdeg_V h hh⟩
    have h1 := (mul_ne_zero_and_leadWord_mul hne hu).2
    have h2 := (mul_ne_zero_and_leadWord_mul hu hne).2
    rw [← h1, ← h2, hcomm_V h hh]
  let T : Finset (List α) :=
    (Finset.univ : Finset (Fin (N + 1))).biUnion fun L =>
      if hex : ∃ w : List α, w.length = (L : ℕ) ∧ w ++ leadWord u = leadWord u ++ w
      then {hex.choose}
      else ∅
  have hT_card : T.card ≤ N + 1 := by
    calc T.card
        ≤ ∑ L : Fin (N + 1),
            (if hex : ∃ w : List α, w.length = (L : ℕ) ∧ w ++ leadWord u = leadWord u ++ w
             then ({hex.choose} : Finset (List α)) else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _L : Fin (N + 1), 1 := by
          apply Finset.sum_le_sum
          intro L _
          split_ifs <;> simp
      _ = N + 1 := by simp
  have hV_in_T : ∀ h ∈ V, h ≠ 0 → leadWord h ∈ T := by
    intro h hh hne
    obtain ⟨hc, hlen⟩ := hcomm_lw h hh hne
    have hlt : (leadWord h).length < N + 1 := Nat.lt_succ_of_le hlen
    let L : Fin (N + 1) := ⟨(leadWord h).length, hlt⟩
    have hex : ∃ w : List α, w.length = (L : ℕ) ∧ w ++ leadWord u = leadWord u ++ w :=
      ⟨leadWord h, rfl, hc⟩
    refine Finset.mem_biUnion.mpr ⟨L, Finset.mem_univ L, ?_⟩
    rw [dite_eq_left hex, Finset.mem_singleton]
    exact comm_word_unique_of_length hpu (L : ℕ) (leadWord h) hex.choose
      rfl hex.choose_spec.1 hc hex.choose_spec.2
  have hle : Module.finrank k V ≤ T.card := finrank_le_card_of_leadWord_mem T V hV_in_T hfinV
  rw [hdim_eq] at hle
  have hK2 : 2 ≤ K := by omega
  have hN : N = K * K := rfl
  nlinarith [hN, hT_card, hle, hK2]

end MonoidAlgebraWords

/-! ### Part 3: Augmentation, Embed-to-FractionRing, and Tensor Indecomposability -/

section DomainProof

/-- Augmentation map `ε : FreeAlgebra R α →ₐ[R] R` sending all generators to `0`. -/
noncomputable def aug (R : Type*) [CommRing R] (α : Type*) : FreeAlgebra R α →ₐ[R] R :=
  FreeAlgebra.lift R (fun _ : α => (0 : R))

lemma aug_algebraMap (R : Type*) [CommRing R] (α : Type*) (r : R) :
    aug R α (algebraMap R (FreeAlgebra R α) r) = r :=
  AlgHom.commutes (aug R α) r

/-- The canonical embedding `FreeAlgebra R α →ₐ[R] MonoidAlgebra K (FreeMonoid α)`
induced by `R →+* K`. -/
noncomputable def toMonoidAlg (R K : Type*) [CommRing R] [Field K] [Algebra R K] (α : Type*) :
    FreeAlgebra R α →ₐ[R] MonoidAlgebra K (FreeMonoid α) :=
  ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := α)).toAlgHom.restrictScalars R).comp
    (FreeAlgebra.lift R (fun a : α => FreeAlgebra.ι K a))

lemma toMonoidAlg_coeff (R K : Type*) [CommRing R] [Field K] [Algebra R K] (α : Type*)
    (f : FreeAlgebra R α) (m : FreeMonoid α) :
    (toMonoidAlg R K α f).coeff m =
      algebraMap R K ((FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff m) := by
  classical
  induction f using FreeAlgebra.induction generalizing m with
  | grade0 r =>
    rw [AlgHom.commutes, AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply R K (MonoidAlgebra K (FreeMonoid α))]
    have h1 : (algebraMap K (MonoidAlgebra K (FreeMonoid α)) (algebraMap R K r)).coeff m =
        if 1 = m then algebraMap R K r else 0 := by
      rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> simp
    have h2 : (algebraMap R (MonoidAlgebra R (FreeMonoid α)) r).coeff m =
        if 1 = m then r else 0 := by
      rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [h1, h2]
    split_ifs <;> simp
  | grade1 a =>
    change (FreeAlgebra.equivMonoidAlgebraFreeMonoid
        (FreeAlgebra.lift R (fun a : α => FreeAlgebra.ι K a) (FreeAlgebra.ι R a))).coeff m =
      algebraMap R K ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι R a)).coeff m)
    rw [FreeAlgebra.lift_ι_apply]
    change (FreeAlgebra.lift K (fun x => MonoidAlgebra.single (FreeMonoid.of x) (1 : K))
        (FreeAlgebra.ι K a)).coeff m =
      algebraMap R K ((FreeAlgebra.lift R (fun x => MonoidAlgebra.single (FreeMonoid.of x) (1 : R))
        (FreeAlgebra.ι R a)).coeff m)
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  | mul x y ihx ihy =>
    rw [map_mul, map_mul, MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
    have hsum1 : (toMonoidAlg R K α x).coeff.sum
        (fun m₁ r₁ => (toMonoidAlg R K α y).coeff.sum fun m₂ r₂ => if m₁ * m₂ = m then r₁ * r₂ else 0) =
        ∑ m₁ ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid x).coeff.support,
          ∑ m₂ ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid y).coeff.support,
            if m₁ * m₂ = m then (toMonoidAlg R K α x).coeff m₁ * (toMonoidAlg R K α y).coeff m₂ else 0 := by
      have hsubx : (toMonoidAlg R K α x).coeff.support ⊆
          (FreeAlgebra.equivMonoidAlgebraFreeMonoid x).coeff.support := by
        intro w hw
        rw [Finsupp.mem_support_iff] at hw ⊢
        rw [ihx w] at hw
        intro h0; rw [h0, map_zero] at hw; exact hw rfl
      have hsuby : (toMonoidAlg R K α y).coeff.support ⊆
          (FreeAlgebra.equivMonoidAlgebraFreeMonoid y).coeff.support := by
        intro w hw
        rw [Finsupp.mem_support_iff] at hw ⊢
        rw [ihy w] at hw
        intro h0; rw [h0, map_zero] at hw; exact hw rfl
      rw [Finsupp.sum, Finset.sum_subset hsubx]
      · refine Finset.sum_congr rfl (fun m₁ _ => ?_)
        rw [Finsupp.sum, Finset.sum_subset hsuby]
        intro m₂ _ hm₂
        rw [Finsupp.notMem_support_iff.mp hm₂]
        simp
      · intro m₁ _ hm₁
        rw [Finsupp.notMem_support_iff.mp hm₁]
        simp [Finsupp.sum]
    rw [hsum1, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl (fun m₁ _ => ?_)
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl (fun m₂ _ => ?_)
    rw [ihx m₁, ihy m₂]
    split_ifs <;> simp [map_mul]
  | add x y ihx ihy =>
    simp [map_add, ihx, ihy]

lemma toMonoidAlg_injective (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) (α : Type*) :
    Function.Injective (toMonoidAlg R K α) := by
  intro f g hfg
  have h1 : FreeAlgebra.equivMonoidAlgebraFreeMonoid f =
      FreeAlgebra.equivMonoidAlgebraFreeMonoid g := by
    apply MonoidAlgebra.ext
    ext m
    have hm := congrArg (fun p => p.coeff m) hfg
    rw [toMonoidAlg_coeff, toMonoidAlg_coeff] at hm
    exact hinj hm
  exact (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := α)).injective h1

lemma toMonoidAlg_coeff_one (R K : Type*) [CommRing R] [Field K] [Algebra R K] (α : Type*)
    (f : FreeAlgebra R α) :
    (toMonoidAlg R K α f).coeff 1 = algebraMap R K (aug R α f) := by
  classical
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, aug_algebraMap,
      IsScalarTower.algebraMap_apply R K (MonoidAlgebra K (FreeMonoid α)),
      Algebra.algebraMap_eq_smul_one, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp
  | grade1 a =>
    change (FreeAlgebra.equivMonoidAlgebraFreeMonoid
        (FreeAlgebra.lift R (fun a : α => FreeAlgebra.ι K a) (FreeAlgebra.ι R a))).coeff 1 =
      algebraMap R K (FreeAlgebra.lift R (fun _ : α => (0 : R)) (FreeAlgebra.ι R a))
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_zero]
    change (FreeAlgebra.lift K (fun x => MonoidAlgebra.single (FreeMonoid.of x) (1 : K))
        (FreeAlgebra.ι K a)).coeff 1 = 0
    rw [FreeAlgebra.lift_ι_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hne : FreeMonoid.of a ≠ (1 : FreeMonoid α) := by
      intro h
      have := congrArg (fun x => (FreeMonoid.toList x).length) h
      simp at this
    simp [hne]
  | mul x y ihx ihy =>
    rw [map_mul, map_mul, map_mul, ← ihx, ← ihy]
    rw [MonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single (1 : FreeMonoid α)]
    · rw [Finsupp.sum_eq_single (1 : FreeMonoid α)]
      · simp
      · intro b _ hne
        rw [ite_eq_right]
        intro h; exact hne (by simpa using h)
      · intro _; simp
    · intro a _ hne
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b _
      rw [ite_eq_right]
      intro h
      have hlen := congrArg (fun m => (FreeMonoid.toList m).length) h
      simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
        List.length_nil] at hlen
      have ha0 : FreeMonoid.toList a = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact hne (freeMonoid_toList_injective (by simpa using ha0))
    · intro _; simp
  | add x y ihx ihy =>
    simp [map_add, ihx, ihy]

lemma pos_wordDeg_of_aug_zero {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {α : Type*} [LinearOrder α] {f : FreeAlgebra R α}
    (hf_ne : toMonoidAlg R K α f ≠ 0) (haug : aug R α f = 0) :
    0 < wordDeg (toMonoidAlg R K α f) := by
  by_contra h0
  have hlen0 : (leadWord (toMonoidAlg R K α f)).length = 0 := by
    simp only [wordDeg] at h0; omega
  have hnil : leadWord (toMonoidAlg R K α f) = [] := List.eq_nil_of_length_eq_zero hlen0
  have hcoeff_ne := leadWord_coeff_ne_zero hf_ne
  rw [hnil] at hcoeff_ne
  have hcoeff_zero : (toMonoidAlg R K α f).coeff (FreeMonoid.ofList ([] : List α)) = 0 := by
    change (toMonoidAlg R K α f).coeff 1 = 0
    rw [toMonoidAlg_coeff_one, haug, map_zero]
  exact hcoeff_ne hcoeff_zero

/-- Over a field `K`, any finite `K`-linearly independent family `x : Fin m → V` admits a
coordinate-extracting `K`-linear map `φ : V →ₗ[K] (Fin m → K)` with `φ (x i) j = if i = j then 1 else 0`. -/
lemma exists_dual_coords {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} {x : Fin m → V} (hx : LinearIndependent K x) :
    ∃ φ : V →ₗ[K] (Fin m → K), ∀ i j : Fin m, φ (x i) j = if i = j then 1 else 0 := by
  classical
  let L : (Fin m → K) →ₗ[K] V := Fintype.linearCombination K x
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    ext j
    exact Fintype.linearIndependent_iff.mp hx c hc j
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective L hker
  refine ⟨φ, ?_⟩
  intro i j
  have hsingle : L (Pi.single i (1 : K)) = x i := by
    simp [L, Fintype.linearCombination_apply, Pi.single_apply]
  rw [← hsingle]
  have happ := congrArg (fun g => g (Pi.single i (1 : K)) j) hφ
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.single_apply] at happ
  rw [happ]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- **Main Theorem (Tensor Indecomposability of Free Associative Algebras over Integral Domains):**
For any commutative integral domain `R`, any linearly ordered type `α`, and any associative
unital `R`-algebras `A, B` with `A ⊗[R] B ≃ₐ[R] FreeAlgebra R α`, one of `A, B` is isomorphic
to `R` and the other is isomorphic to `FreeAlgebra R α`. -/
theorem freeAlgebra_tensor_indecomposable_domain
    (R : Type*) [CommRing R] [IsDomain R]
    (α : Type*) [LinearOrder α]
    (A B : Type*) [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (Φ : A ⊗[R] B ≃ₐ[R] FreeAlgebra R α) :
    (Nonempty (A ≃ₐ[R] R) ∧ Nonempty (B ≃ₐ[R] FreeAlgebra R α)) ∨
    (Nonempty (A ≃ₐ[R] FreeAlgebra R α) ∧ Nonempty (B ≃ₐ[R] R)) := by
  classical
  let ε : FreeAlgebra R α →ₐ[R] R := aug R α
  let ιA : A →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeLeft
  let ιB : B →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeRight
  let εA : A →ₐ[R] R := ε.comp (Φ.toAlgHom.comp ιA)
  let εB : B →ₐ[R] R := ε.comp (Φ.toAlgHom.comp ιB)
  by_cases hA : ∀ a : A, a = algebraMap R A (εA a)
  · left
    let eA : A ≃ₐ[R] R :=
      AlgEquiv.ofAlgHom εA (Algebra.ofId R A)
        (by ext)
        (by ext a; exact (hA a).symm)
    let eB : B ≃ₐ[R] FreeAlgebra R α :=
      ((Algebra.TensorProduct.lid R B).symm.trans
        (Algebra.TensorProduct.congr eA.symm (AlgEquiv.refl : B ≃ₐ[R] B))).trans Φ
    exact ⟨⟨eA⟩, ⟨eB⟩⟩
  · by_cases hB : ∀ b : B, b = algebraMap R B (εB b)
    · right
      let eB : B ≃ₐ[R] R :=
        AlgEquiv.ofAlgHom εB (Algebra.ofId R B)
          (by ext)
          (by ext b; exact (hB b).symm)
      let eA : A ≃ₐ[R] FreeAlgebra R α :=
        ((Algebra.TensorProduct.rid R R A).symm.trans
          (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[R] A) eB.symm)).trans Φ
      exact ⟨⟨eA⟩, ⟨eB⟩⟩
    · exfalso
      push Not at hA hB
      obtain ⟨a₀, ha₀⟩ := hA
      obtain ⟨b₀, hb₀⟩ := hB
      set a : A := a₀ - algebraMap R A (εA a₀)
      set b : B := b₀ - algebraMap R B (εB b₀)
      have ha_ne : a ≠ 0 := sub_ne_zero.mpr ha₀
      have hb_ne : b ≠ 0 := sub_ne_zero.mpr hb₀
      have ha_aug : εA a = 0 := by simp [a, map_sub, AlgHom.commutes]
      have hb_aug : εB b = 0 := by simp [b, map_sub, AlgHom.commutes]
      let K := FractionRing R
      have hinjRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
      let emb : FreeAlgebra R α →ₐ[R] MonoidAlgebra K (FreeMonoid α) := toMonoidAlg R K α
      have hemb_inj : Function.Injective emb := toMonoidAlg_injective R K hinjRK α
      let fA : A →ₐ[R] MonoidAlgebra K (FreeMonoid α) := emb.comp (Φ.toAlgHom.comp ιA)
      let fB : B →ₐ[R] MonoidAlgebra K (FreeMonoid α) := emb.comp (Φ.toAlgHom.comp ιB)
      set u : MonoidAlgebra K (FreeMonoid α) := fA a
      set v : MonoidAlgebra K (FreeMonoid α) := fB b
      have ha_tmul_ne : (a ⊗ₜ[R] (1 : B)) ≠ 0 := by
        let πA : A ⊗[R] B →ₗ[R] A :=
          TensorProduct.lift (LinearMap.mk₂ R (fun x y => εB y • x)
            (fun x₁ x₂ y => smul_add _ _ _)
            (fun r x y => by rw [← mul_smul, mul_comm, mul_smul])
            (fun x y₁ y₂ => by rw [map_add, add_smul])
            (fun r x y => by rw [map_smul, smul_eq_mul, mul_smul]))
        intro h0
        have := congrArg πA h0
        simp only [map_zero, πA, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          map_one, one_smul] at this
        exact ha_ne this
      have hb_tmul_ne : ((1 : A) ⊗ₜ[R] b) ≠ 0 := by
        let πB : A ⊗[R] B →ₗ[R] B :=
          TensorProduct.lift (LinearMap.mk₂ R (fun x y => εA x • y)
            (fun x₁ x₂ y => by rw [map_add, add_smul])
            (fun r x y => by rw [map_smul, smul_eq_mul, mul_smul])
            (fun x y₁ y₂ => smul_add _ _ _)
            (fun r x y => by rw [← mul_smul, mul_comm, mul_smul]))
        intro h0
        have := congrArg πB h0
        simp only [map_zero, πB, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          map_one, one_smul] at this
        exact hb_ne this
      have hu_ne : u ≠ 0 := by
        intro h0
        apply ha_tmul_ne
        exact Φ.injective (hemb_inj (by simpa [u, fA, ιA] using h0))
      have hv_ne : v ≠ 0 := by
        intro h0
        apply hb_tmul_ne
        exact Φ.injective (hemb_inj (by simpa [v, fB, ιB] using h0))
      have hpu : 0 < wordDeg u := pos_wordDeg_of_aug_zero hu_ne ha_aug
      have hpv : 0 < wordDeg v := pos_wordDeg_of_aug_zero hv_ne hb_aug
      have hcomm : u * v = v * u := by
        change emb (Φ (a ⊗ₜ[R] (1 : B))) * emb (Φ ((1 : A) ⊗ₜ[R] b)) =
          emb (Φ ((1 : A) ⊗ₜ[R] b)) * emb (Φ (a ⊗ₜ[R] (1 : B)))
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
        congr 2
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      set M := wordDeg u + wordDeg v + 1
      have hlin_u : LinearIndependent K (fun i : Fin M => u ^ (i : ℕ)) :=
        linearIndependent_powers_of_pos_wordDeg hu_ne hpu M
      have hlin_v : LinearIndependent K (fun j : Fin M => v ^ (j : ℕ)) :=
        linearIndependent_powers_of_pos_wordDeg hv_ne hpv M
      obtain ⟨φ, hφ⟩ := exists_dual_coords hlin_u
      obtain ⟨ψ, hψ⟩ := exists_dual_coords hlin_v
      have hlin_uv : LinearIndependent K (fun p : Fin M × Fin M => u ^ (p.1 : ℕ) * v ^ (p.2 : ℕ)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hclear : ∀ p : Fin M × Fin M, ∃ (r : R) (s : nonZeroDivisors R),
            c p = algebraMap R K r * (algebraMap R K (s : R))⁻¹ := by
          intro p
          obtain ⟨⟨r, s⟩, hps⟩ := IsLocalization.surj (nonZeroDivisors R) (c p)
          refine ⟨r, s, ?_⟩
          have hs0 : algebraMap R K (s : R) ≠ 0 := by
            intro h0
            apply nonZeroDivisors.ne_zero s.2
            apply hinjRK
            rw [map_zero]; exact h0
          calc c p = c p * algebraMap R K (s : R) * (algebraMap R K (s : R))⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hs0, mul_one]
            _ = algebraMap R K r * (algebraMap R K (s : R))⁻¹ := by rw [hps]
        choose num den hcd using hclear
        let D : nonZeroDivisors R := ∏ p : Fin M × Fin M, den p
        have hD_ne : algebraMap R K (D : R) ≠ 0 := by
          intro h0
          apply nonZeroDivisors.ne_zero D.2
          apply hinjRK
          rw [map_zero]; exact h0
        have hmul_int : ∀ p : Fin M × Fin M, ∃ r' : R,
            algebraMap R K (D : R) * c p = algebraMap R K r' := by
          intro p
          let Q : R := ∏ q ∈ Finset.univ.erase p, (den q : R)
          have hDQ : (D : R) = (den p : R) * Q := by
            have h1 : (D : R) = ∏ q : Fin M × Fin M, (den q : R) := by simp [D]
            rw [h1, ← Finset.mul_prod_erase Finset.univ (fun q => (den q : R)) (Finset.mem_univ p)]
          refine ⟨num p * Q, ?_⟩
          have hdp0 : algebraMap R K (den p : R) ≠ 0 := by
            intro h0
            apply nonZeroDivisors.ne_zero (den p).2
            apply hinjRK
            rw [map_zero]; exact h0
          rw [hcd p, hDQ, map_mul, map_mul]
          field_simp [hdp0]
        choose coeffR hcoeffR using hmul_int
        have hsum_AB : (∑ p : Fin M × Fin M, coeffR p • ((a ^ (p.1 : ℕ)) ⊗ₜ[R] (b ^ (p.2 : ℕ)))) = 0 := by
          apply Φ.injective
          apply hemb_inj
          rw [map_zero, map_zero, map_sum, map_sum]
          have hterm : ∀ p : Fin M × Fin M,
              emb (Φ (coeffR p • ((a ^ (p.1 : ℕ)) ⊗ₜ[R] (b ^ (p.2 : ℕ))))) =
                (algebraMap R K (D : R) * c p) • (u ^ (p.1 : ℕ) * v ^ (p.2 : ℕ)) := by
            intro p
            have hpow_tmul : (a ^ (p.1 : ℕ)) ⊗ₜ[R] (b ^ (p.2 : ℕ)) =
                ιA (a ^ (p.1 : ℕ)) * ιB (b ^ (p.2 : ℕ)) := by
              simp [ιA, ιB, Algebra.TensorProduct.tmul_mul_tmul]
            rw [map_smul, map_smul, hpow_tmul, map_mul, map_mul]
            simp only [map_pow]
            rw [← algebraMap_smul K (coeffR p), ← hcoeffR p]
            rfl
          calc ∑ p : Fin M × Fin M, emb (Φ (coeffR p • ((a ^ (p.1 : ℕ)) ⊗ₜ[R] (b ^ (p.2 : ℕ)))))
              = ∑ p : Fin M × Fin M,
                  (algebraMap R K (D : R) * c p) • (u ^ (p.1 : ℕ) * v ^ (p.2 : ℕ)) :=
                Finset.sum_congr rfl (fun p _ => hterm p)
            _ = algebraMap R K (D : R) • ∑ p : Fin M × Fin M, c p • (u ^ (p.1 : ℕ) * v ^ (p.2 : ℕ)) := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl (fun p _ => ?_)
                rw [mul_smul]
            _ = 0 := by rw [hc, smul_zero]
        let L : A ⊗[R] B →ₗ[R] (Fin M × Fin M → K) :=
          TensorProduct.lift (LinearMap.mk₂ R
            (fun x y q => φ (fA x) q.1 * ψ (fB y) q.2)
            (fun x₁ x₂ y => by ext q; simp [map_add, add_mul])
            (fun r x y => by
              ext q
              rw [Pi.smul_apply, map_smul, ← algebraMap_smul K r (fA x), map_smul, Pi.smul_apply,
                smul_eq_mul, Algebra.smul_def, mul_assoc])
            (fun x y₁ y₂ => by ext q; simp [map_add, mul_add])
            (fun r x y => by
              ext q
              rw [Pi.smul_apply, map_smul, ← algebraMap_smul K r (fB y), map_smul, Pi.smul_apply,
                smul_eq_mul, Algebra.smul_def]
              ring))
        intro q
        have hLq : L (∑ p : Fin M × Fin M, coeffR p • ((a ^ (p.1 : ℕ)) ⊗ₜ[R] (b ^ (p.2 : ℕ)))) q = 0 := by
          rw [hsum_AB, map_zero]; rfl
        rw [map_sum, Finset.sum_apply] at hLq
        rw [Finset.sum_eq_single q] at hLq
        · simp only [map_smul, Pi.smul_apply, L,
            TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_pow] at hLq
          have h1 : φ (u ^ (q.1 : ℕ)) q.1 = 1 := by simpa using hφ q.1 q.1
          have h2 : ψ (v ^ (q.2 : ℕ)) q.2 = 1 := by simpa using hψ q.2 q.2
          rw [h1, h2, mul_one, Algebra.smul_def, mul_one, ← hcoeffR q] at hLq
          exact (mul_eq_zero.mp hLq).resolve_left hD_ne
        · intro p _ hpq
          simp only [map_smul, Pi.smul_apply, L,
            TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_pow]
          rw [hφ p.1 q.1, hψ p.2 q.2]
          by_cases h1 : p.1 = q.1
          · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
            simp [h2]
          · simp [h1]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      exact not_comm_linIndep_powers hu_ne hv_ne hpu hpv hcomm hlin_uv

/-- The free associative `R`-algebra of rank `0` is canonically isomorphic to `R`. -/
noncomputable def freeAlgebraFinZeroEquiv (R : Type*) [CommRing R] :
    FreeAlgebra R (Fin 0) ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift R Fin.elim0)
    (Algebra.ofId R (FreeAlgebra R (Fin 0)))
    (by ext)
    (by apply FreeAlgebra.hom_ext; ext i; exact Fin.elim0 i)

/-- **Makar-Limanov's Problem 14 (Field Case, Arbitrary Characteristic & Finite Rank `n`):**
If `A ⊗[k] B ≃ₐ[k] FreeAlgebra k (Fin n)`, then both `A` and `B` are free associative
`k`-algebras (one of rank `0` and one of rank `n`). -/
theorem makarLimanov_problem14_field
    (k : Type*) [Field k] (n : ℕ)
    (A B : Type*) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (Φ : A ⊗[k] B ≃ₐ[k] FreeAlgebra k (Fin n)) :
    (Nonempty (A ≃ₐ[k] FreeAlgebra k (Fin 0)) ∧ Nonempty (B ≃ₐ[k] FreeAlgebra k (Fin n))) ∨
    (Nonempty (A ≃ₐ[k] FreeAlgebra k (Fin n)) ∧ Nonempty (B ≃ₐ[k] FreeAlgebra k (Fin 0))) := by
  rcases freeAlgebra_tensor_indecomposable_domain k (Fin n) A B Φ with
    ⟨⟨eA⟩, ⟨eB⟩⟩ | ⟨⟨eA⟩, ⟨eB⟩⟩
  · exact Or.inl ⟨⟨eA.trans (freeAlgebraFinZeroEquiv k).symm⟩, ⟨eB⟩⟩
  · exact Or.inr ⟨⟨eA⟩, ⟨eB.trans (freeAlgebraFinZeroEquiv k).symm⟩⟩

/-- **Makar-Limanov's Problem 14 (Arbitrary Unital Associative Rings, `R = ℤ`, Rank `n`):**
If `A` and `B` are unital associative rings with `A ⊗[ℤ] B ≃+* FreeAlgebra ℤ (Fin n)`,
then both `A` and `B` are free associative rings (one of rank `0` and one of rank `n`). -/
theorem makarLimanov_problem14_rings
    (n : ℕ) (A B : Type*) [Ring A] [Ring B]
    (Φ : A ⊗[ℤ] B ≃+* FreeAlgebra ℤ (Fin n)) :
    (Nonempty (A ≃+* FreeAlgebra ℤ (Fin 0)) ∧ Nonempty (B ≃+* FreeAlgebra ℤ (Fin n))) ∨
    (Nonempty (A ≃+* FreeAlgebra ℤ (Fin n)) ∧ Nonempty (B ≃+* FreeAlgebra ℤ (Fin 0))) := by
  let Φalg : A ⊗[ℤ] B ≃ₐ[ℤ] FreeAlgebra ℤ (Fin n) :=
    { Φ with commutes' := fun z => by simp [eq_intCast] }
  rcases freeAlgebra_tensor_indecomposable_domain ℤ (Fin n) A B Φalg with
    ⟨⟨eA⟩, ⟨eB⟩⟩ | ⟨⟨eA⟩, ⟨eB⟩⟩
  · exact Or.inl ⟨⟨(eA.trans (freeAlgebraFinZeroEquiv ℤ).symm).toRingEquiv⟩, ⟨eB.toRingEquiv⟩⟩
  · exact Or.inr ⟨⟨eA.toRingEquiv⟩, ⟨(eB.trans (freeAlgebraFinZeroEquiv ℤ).symm).toRingEquiv⟩⟩

end DomainProof

end ARXM30075
