import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-
Minimal distortion embeddings of diversities in `ℓ₁`  (FORM-20633)

Source: D. Bryant, P. Tupper, "Open Problem Statement: Minimal Distortion Embeddings of Diversities
in ℓ₁", arXiv:1712.01960.  The source asks for a bound `f(n)` such that every `n`-point diversity
maps into an `ℓ₁` diversity with distortion at most `f(n)`.  It records `Ω(log n) ≤ f(n) ≤ O(n)`,
says that `O(log n)` "has not been ruled out yet", and conjectures an `O(√n)` bound for embeddings
based solely on the induced metric.

Main results (no extra axioms):

* `upper_bound`            every diversity on `n ≥ 1` points embeds with distortion at most
                           `2600 √n (1 + log n)²`  (the source has `n`);
* `lower_bound`            for every `n ≥ 2` some diversity on `n` points needs distortion `≥ √n / 8`;
* `optimal_distortion`     the two together;
* `not_valid_polylog`      no bound `C (log n)^j` is valid, in particular not `O(log n)`;
* `metricOnly_lower`       one map per induced metric cannot beat distortion `n/2 - 1` (`n = 2m`);
* `induced_metric_conjecture_false`  hence the conjectured `O(√n)` induced-metric bound is false.

The definitions `Diversity`, `l1div`, `HasDistortion` are those of Section 1 of the source.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset

namespace DiversityL1

/-- A diversity (Bryant–Tupper), on finite subsets of `X`. -/
structure Diversity (X : Type*) [DecidableEq X] where
  δ : Finset X → ℝ
  nonneg : ∀ A, 0 ≤ δ A
  eq_zero_iff : ∀ A, δ A = 0 ↔ A.card ≤ 1
  triangle : ∀ A B C : Finset X, C.Nonempty → δ (A ∪ B) ≤ δ (A ∪ C) + δ (B ∪ C)

/-- The `ℓ₁` diversity on `ℝ^k`: `δ̂(B) = ∑ᵢ max_{a,b ∈ B} |aᵢ - bᵢ|`. -/
noncomputable def l1div {k : ℕ} (B : Finset (Fin k → ℝ)) : ℝ :=
  ∑ i, ⨆ p : {x // x ∈ B} × {x // x ∈ B}, |p.1.1 i - p.2.1 i|

open Classical in
/-- `φ : X → ℝ^k` has distortion `c` as a map from `(X, δ)` to the `ℓ₁` diversity on `ℝ^k`:
there are `c₁, c₂ > 0` with `c = c₁ c₂` and `δ(A)/c₁ ≤ δ̂(φ(A)) ≤ c₂ δ(A)` for all finite `A`. -/
def HasDistortion {X : Type*} [DecidableEq X] (D : Diversity X) {k : ℕ} (φ : X → Fin k → ℝ)
    (c : ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ c = c₁ * c₂ ∧
    ∀ A : Finset X, 1 / c₁ * D.δ A ≤ l1div (A.image φ) ∧ l1div (A.image φ) ≤ c₂ * D.δ A

namespace Diversity

variable {X : Type*} [DecidableEq X] (D : Diversity X)

theorem empty : D.δ ∅ = 0 := (D.eq_zero_iff _).2 (by simp)

theorem singleton (x : X) : D.δ {x} = 0 := (D.eq_zero_iff _).2 (by simp)

theorem le_insert (A : Finset X) (x : X) : D.δ A ≤ D.δ (insert x A) := by
  have h := D.triangle A ∅ {x} (singleton_nonempty x)
  have e1 : A ∪ ∅ = A := by simp
  have e2 : A ∪ {x} = insert x A := by ext; simp [or_comm]
  have e3 : (∅ : Finset X) ∪ {x} = {x} := by simp
  rw [e1, e2, e3, D.singleton] at h
  linarith

theorem mono {A B : Finset X} (h : A ⊆ B) : D.δ A ≤ D.δ B := by
  classical
  have key : ∀ C : Finset X, D.δ A ≤ D.δ (C ∪ A) := by
    intro C
    induction C using Finset.induction_on with
    | empty => simp
    | insert x C _ ih =>
      refine ih.trans ?_
      rw [insert_union]
      exact D.le_insert _ _
  have := key B
  rwa [union_eq_left.2 h] at this

theorem union_le {A B : Finset X} (h : (A ∩ B).Nonempty) : D.δ (A ∪ B) ≤ D.δ A + D.δ B := by
  obtain ⟨x, hx⟩ := h
  rw [mem_inter] at hx
  have := D.triangle A B {x} (singleton_nonempty x)
  rwa [union_eq_left.2 (singleton_subset_iff.2 hx.1),
    union_eq_left.2 (singleton_subset_iff.2 hx.2)] at this

theorem pos {A : Finset X} (h : 2 ≤ A.card) : 0 < D.δ A :=
  lt_of_le_of_ne (D.nonneg A) (fun e => by
    have := (D.eq_zero_iff A).1 e.symm
    omega)

/-- The induced metric. -/
def d (x y : X) : ℝ := D.δ {x, y}

theorem d_self (x : X) : D.d x x = 0 := by simp [d, D.singleton]

theorem d_comm (x y : X) : D.d x y = D.d y x := by simp [d, pair_comm]

theorem d_nonneg (x y : X) : 0 ≤ D.d x y := D.nonneg _

theorem d_pos {x y : X} (h : x ≠ y) : 0 < D.d x y := D.pos (by rw [card_pair h])

theorem d_tri (x y z : X) : D.d x z ≤ D.d x y + D.d y z := by
  have := D.triangle {x} {z} {y} (singleton_nonempty y)
  have e1 : ({x} : Finset X) ∪ {z} = {x, z} := rfl
  have e2 : ({x} : Finset X) ∪ {y} = {x, y} := rfl
  have e3 : ({z} : Finset X) ∪ {y} = {z, y} := rfl
  rw [e1, e2, e3] at this
  simpa [d, pair_comm z y] using this

theorem d_le {S : Finset X} {x y : X} (hx : x ∈ S) (hy : y ∈ S) : D.d x y ≤ D.δ S :=
  D.mono (by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption)

/-- Attaching a set `S` to `B` along a pair `b ∈ B`, `s ∈ S`. -/
theorem attach {B S : Finset X} {b s : X} (hb : b ∈ B) (hs : s ∈ S) :
    D.δ (B ∪ S) ≤ D.δ B + (D.δ S + D.d s b) := by
  have h1 : D.δ (B ∪ {b, s}) ≤ D.δ B + D.δ {b, s} :=
    D.union_le ⟨b, by simp [hb]⟩
  have h2 : D.δ ((B ∪ {b, s}) ∪ S) ≤ D.δ (B ∪ {b, s}) + D.δ S :=
    D.union_le ⟨s, by simp [hs]⟩
  have h3 : D.δ (B ∪ S) ≤ D.δ ((B ∪ {b, s}) ∪ S) :=
    D.mono (by intro z hz; simp only [mem_union] at hz ⊢; tauto)
  have : D.δ {b, s} = D.d s b := by simp [d, pair_comm]
  linarith

end Diversity

/-! ### Cut sums -/

section Cuts

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `U` cuts `S`. -/
def Cuts (U S : Finset X) : Prop := (∃ x ∈ S, x ∈ U) ∧ ∃ y ∈ S, y ∉ U

instance (U S : Finset X) : Decidable (Cuts U S) := by unfold Cuts; infer_instance

/-- Nonnegative combinations of cut diversities. -/
def IsCutSum (f : Finset X → ℝ) : Prop :=
  ∃ c : Finset X → ℝ, (∀ U, 0 ≤ c U) ∧ ∀ S, f S = ∑ U, if Cuts U S then c U else 0

theorem IsCutSum.zero : IsCutSum (fun _ : Finset X => (0 : ℝ)) :=
  ⟨fun _ => 0, fun _ => le_rfl, fun S => by simp⟩

theorem IsCutSum.add {f g : Finset X → ℝ} (hf : IsCutSum f) (hg : IsCutSum g) :
    IsCutSum (fun S => f S + g S) := by
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨e, he, hg⟩ := hg
  refine ⟨fun U => c U + e U, fun U => add_nonneg (hc U) (he U), fun S => ?_⟩
  beta_reduce
  rw [hf, hg, ← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  split_ifs <;> simp

theorem IsCutSum.smul {f : Finset X → ℝ} (hf : IsCutSum f) {a : ℝ} (ha : 0 ≤ a) :
    IsCutSum (fun S => a * f S) := by
  obtain ⟨c, hc, hf⟩ := hf
  refine ⟨fun U => a * c U, fun U => mul_nonneg ha (hc U), fun S => ?_⟩
  beta_reduce
  rw [hf, mul_sum]
  refine sum_congr rfl fun U _ => ?_
  split_ifs <;> simp

theorem IsCutSum.sum {ι : Type*} (s : Finset ι) (f : ι → Finset X → ℝ)
    (h : ∀ i ∈ s, IsCutSum (f i)) : IsCutSum (fun S => ∑ i ∈ s, f i S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCutSum.zero
  | insert i s hi ih =>
    have := (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simpa [sum_insert hi] using this

theorem IsCutSum.cut (U : Finset X) : IsCutSum (fun S => if Cuts U S then (1 : ℝ) else 0) := by
  refine ⟨fun V => if V = U then 1 else 0, fun V => by beta_reduce; split_ifs <;> norm_num, fun S => ?_⟩
  rw [sum_eq_single U]
  · simp
  · intro V _ hV; simp [hV]
  · intro h; exact absurd (mem_univ U) h

open Classical in
/-- A cut sum is the pull-back of the `ℓ₁` diversity of some `ℝ^k`. -/
theorem IsCutSum.exists_embedding {f : Finset X → ℝ} (hf : IsCutSum f) :
    ∃ (k : ℕ) (φ : X → Fin k → ℝ), ∀ S : Finset X, l1div (S.image φ) = f S := by
  obtain ⟨c, hc, hf⟩ := hf
  let e : Finset X ≃ Fin (Fintype.card (Finset X)) := Fintype.equivFin _
  refine ⟨Fintype.card (Finset X), fun x i => if x ∈ e.symm i then c (e.symm i) else 0, fun S => ?_⟩
  set φ : X → Fin (Fintype.card (Finset X)) → ℝ :=
    fun x i => if x ∈ e.symm i then c (e.symm i) else 0 with hφ
  rw [hf, l1div, ← e.symm.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  set U := e.symm i with hU
  have hbdd : BddAbove (Set.range fun p : {x // x ∈ S.image φ} × {x // x ∈ S.image φ} =>
      |p.1.1 i - p.2.1 i|) := Set.finite_range _ |>.bddAbove
  by_cases hcut : Cuts U S
  · rw [if_pos hcut]
    obtain ⟨⟨x, hx, hxU⟩, y, hy, hyU⟩ := hcut
    haveI : Nonempty ({x // x ∈ S.image φ} × {x // x ∈ S.image φ}) :=
      ⟨⟨⟨φ x, mem_image_of_mem φ hx⟩, ⟨φ x, mem_image_of_mem φ hx⟩⟩⟩
    apply le_antisymm
    · refine ciSup_le fun p => ?_
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
      obtain ⟨a, -, rfl⟩ := mem_image.1 ha
      obtain ⟨b, -, rfl⟩ := mem_image.1 hb
      have := hc U
      simp only [hφ, ← hU]
      split_ifs <;> simp [abs_of_nonneg this, this]
    · have := le_ciSup hbdd ⟨⟨φ x, mem_image_of_mem φ hx⟩, ⟨φ y, mem_image_of_mem φ hy⟩⟩
      simpa [hφ, ← hU, hxU, hyU, abs_of_nonneg (hc U)] using this
  · rw [if_neg hcut]
    rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
    · haveI : IsEmpty ({x // x ∈ (∅ : Finset X).image φ} × {x // x ∈ (∅ : Finset X).image φ}) :=
        ⟨by rintro ⟨⟨a, ha⟩, _⟩; simp at ha⟩
      exact Real.iSup_of_isEmpty _
    haveI : Nonempty ({x // x ∈ S.image φ} × {x // x ∈ S.image φ}) :=
      ⟨⟨⟨φ x0, mem_image_of_mem φ hx0⟩, ⟨φ x0, mem_image_of_mem φ hx0⟩⟩⟩
    have hzero : ∀ p : {x // x ∈ S.image φ} × {x // x ∈ S.image φ}, |p.1.1 i - p.2.1 i| = 0 := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      obtain ⟨a, haS, rfl⟩ := mem_image.1 ha
      obtain ⟨b, hbS, rfl⟩ := mem_image.1 hb
      simp only [hφ, ← hU]
      by_cases h1 : a ∈ U <;> by_cases h2 : b ∈ U
      · simp [h1, h2]
      · exact absurd ⟨⟨a, haS, h1⟩, b, hbS, h2⟩ hcut
      · exact absurd ⟨⟨b, hbS, h2⟩, a, haS, h1⟩ hcut
      · simp [h1, h2]
    simp only [hzero, ciSup_const]

end Cuts

/-! ### The weight lemma (a greedy packing) -/
section Weight
variable {X L : Type*} [DecidableEq X] [Fintype L] [DecidableEq L]

theorem weight_aux (P : X → L) (F : Finset X → ℝ) (M : Finset L → ℝ)
    (hM0 : ∀ T, 0 ≤ M T)
    (hM : ∀ (T : Finset L) (S : Finset X), S.Nonempty →
      M T * ((S.image P ∩ T).card : ℝ) ≤ F S * (T.card : ℝ)) :
    ∀ (k : ℕ) (V : Finset L), V.card ≤ k → ∃ w : L → ℝ, (∀ x, 0 ≤ w x) ∧
      (∀ S : Finset X, S.Nonempty → ∑ x ∈ S.image P ∩ V, w x ≤ 2 * (V.card : ℝ) * F S) ∧
      (∀ T : Finset L, T.card ≤ 2 * (T ∩ V).card →
        (((T ∩ V).card : ℝ) - (T.card : ℝ) / 2) * M T ≤ ∑ x ∈ T ∩ V, w x) := by
  intro k
  induction k with
  | zero =>
    intro V hV
    have : V = ∅ := card_eq_zero.1 (Nat.le_zero.1 hV)
    subst this
    refine ⟨fun _ => 0, fun _ => le_rfl, fun S _ => by simp, fun T hT => ?_⟩
    have : T = ∅ := by
      apply card_eq_zero.1
      simpa using hT
    subst this
    simp
  | succ k ih =>
    intro V hV
    by_cases hVe : V = ∅
    · exact ih V (by simp [hVe])
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 hVe
    set C : Finset (Finset L) :=
      univ.filter fun T => T.Nonempty ∧ T.card ≤ 2 * (T ∩ V).card with hC
    have hCne : C.Nonempty := ⟨{v}, by
      rw [hC, mem_filter]
      refine ⟨mem_univ _, singleton_nonempty v, ?_⟩
      rw [singleton_inter_of_mem hv]; simp⟩
    obtain ⟨A, hAC, hAmax⟩ := C.exists_max_image M hCne
    rw [hC, mem_filter] at hAC
    obtain ⟨-, hAne, hA2⟩ := hAC
    have hAV : 1 ≤ (A ∩ V).card := by
      have := hAne.card_pos
      omega
    have hsplit : (V \ A).card + (A ∩ V).card = V.card := by
      rw [inter_comm]
      exact card_sdiff_add_card_inter V A
    obtain ⟨w, hw0, hw1, hw2⟩ := ih (V \ A) (by omega)
    have hdec : ∀ Z : Finset L, Z ∩ V = (Z ∩ V ∩ A) ∪ (Z ∩ (V \ A)) := by
      intro Z; ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
    have hdisj : ∀ Z : Finset L, Disjoint (Z ∩ V ∩ A) (Z ∩ (V \ A)) := by
      intro Z; rw [disjoint_left]; intro x hx hx'
      simp only [mem_inter, mem_sdiff] at hx hx'; tauto
    have hsum : ∀ Z : Finset L, ∑ x ∈ Z ∩ V, (if x ∈ A then M A else w x)
        = M A * ((Z ∩ V ∩ A).card : ℝ) + ∑ x ∈ Z ∩ (V \ A), w x := by
      intro Z
      rw [hdec Z, sum_union (by simpa using hdisj Z)]
      congr 1
      · rw [show Z ∩ V ∩ A ∪ Z ∩ (V \ A) = Z ∩ V from (hdec Z).symm] 
        rw [sum_congr rfl (fun x hx => if_pos (mem_inter.1 hx).2), sum_const, nsmul_eq_mul,
          mul_comm]
      · refine sum_congr rfl fun x hx => if_neg ?_
        simp only [mem_inter, mem_sdiff] at hx
        exact hx.2.2
    refine ⟨fun x => if x ∈ A then M A else w x, fun x => ?_, fun S hS => ?_, fun T hT => ?_⟩
    · dsimp only; split_ifs
      · exact hM0 A
      · exact hw0 x
    · rw [hsum]
      have h1 := hw1 S hS
      have h2 := hM A S hS
      have h3 : ((S.image P ∩ V ∩ A).card : ℝ) ≤ ((S.image P ∩ A).card : ℝ) := by
        exact_mod_cast card_le_card (by
          intro x hx; simp only [mem_inter] at hx ⊢; tauto)
      have h4 : M A * ((S.image P ∩ V ∩ A).card : ℝ) ≤ F S * (A.card : ℝ) :=
        (mul_le_mul_of_nonneg_left h3 (hM0 A)).trans h2
      have hF : 0 ≤ F S := by
        have h5 : 0 ≤ F S * (A.card : ℝ) :=
          le_trans (mul_nonneg (hM0 A) (Nat.cast_nonneg _)) h2
        have h6 : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
        exact nonneg_of_mul_nonneg_left h5 h6
      have h7 : (A.card : ℝ) ≤ 2 * ((A ∩ V).card : ℝ) := by exact_mod_cast hA2
      have h8 : ((V \ A).card : ℝ) + ((A ∩ V).card : ℝ) = (V.card : ℝ) := by exact_mod_cast hsplit
      have h9 : F S * (A.card : ℝ) ≤ F S * (2 * ((A ∩ V).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h7 hF
      rw [← h8]
      nlinarith
    · rw [hsum]
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · simp
      have hTC : T ∈ C := by rw [hC, mem_filter]; exact ⟨mem_univ _, hTne, hT⟩
      have hMT : M T ≤ M A := hAmax T hTC
      have hcard : ((T ∩ V).card : ℝ) = ((T ∩ V ∩ A).card : ℝ) + ((T ∩ (V \ A)).card : ℝ) := by
        rw [← Nat.cast_add, ← card_union_of_disjoint (hdisj T), ← hdec T]
      have h1 : M T * ((T ∩ V ∩ A).card : ℝ) ≤ M A * ((T ∩ V ∩ A).card : ℝ) :=
        mul_le_mul_of_nonneg_right hMT (Nat.cast_nonneg _)
      by_cases h2 : T.card ≤ 2 * (T ∩ (V \ A)).card
      · have h3 := hw2 T h2
        rw [hcard]
        nlinarith
      · have h4 : ((T ∩ (V \ A)).card : ℝ) ≤ (T.card : ℝ) / 2 := by
          push Not at h2
          have : (2 * (T ∩ (V \ A)).card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h2.le
          linarith
        have h5 : 0 ≤ ∑ x ∈ T ∩ (V \ A), w x := sum_nonneg fun x _ => hw0 x
        have h6 : ((T ∩ (V \ A)).card : ℝ) * M T ≤ (T.card : ℝ) / 2 * M T :=
          mul_le_mul_of_nonneg_right h4 (hM0 T)
        rw [hcard]
        nlinarith

theorem weight (P : X → L) (F : Finset X → ℝ) (M : Finset L → ℝ)
    (hM0 : ∀ T, 0 ≤ M T)
    (hM : ∀ (T : Finset L) (S : Finset X), S.Nonempty →
      M T * ((S.image P ∩ T).card : ℝ) ≤ F S * (T.card : ℝ)) :
    ∃ w : L → ℝ, (∀ x, 0 ≤ w x) ∧
      (∀ S : Finset X, S.Nonempty → ∑ x ∈ S.image P, w x ≤ 2 * (Fintype.card L : ℝ) * F S) ∧
      (∀ T : Finset L, (T.card : ℝ) / 2 * M T ≤ ∑ x ∈ T, w x) := by
  obtain ⟨w, h0, h1, h2⟩ := weight_aux P F M hM0 hM _ univ le_rfl
  refine ⟨w, h0, fun S hS => ?_, fun T => ?_⟩
  · simpa using h1 S hS
  · have := h2 T (by simp; omega)
    rw [inter_univ] at this
    linarith

end Weight

/-! ### The density functional -/
section Density
variable {X L : Type*} [Fintype X] [DecidableEq X] [DecidableEq L]

/-- `Mdens P F T = min_S F(S)|T| / |P(S) ∩ T|` over sets `S` touching `T` (`0` if there is none). -/
noncomputable def Mdens (P : X → L) (F : Finset X → ℝ) (T : Finset L) : ℝ :=
  if h : (univ.filter fun S : Finset X => (S.image P ∩ T).Nonempty).Nonempty then
    (univ.filter fun S : Finset X => (S.image P ∩ T).Nonempty).inf' h
      fun S => F S * (T.card : ℝ) / ((S.image P ∩ T).card : ℝ)
  else 0

theorem Mdens_nonneg {P : X → L} {F : Finset X → ℝ} (hF : ∀ S, 0 ≤ F S) (T : Finset L) :
    0 ≤ Mdens P F T := by
  unfold Mdens
  split_ifs with h
  · refine le_inf' _ _ fun S _ => ?_
    have := hF S
    positivity
  · exact le_rfl

theorem Mdens_mul_le {P : X → L} {F : Finset X → ℝ} (hF : ∀ S, 0 ≤ F S) (T : Finset L)
    (S : Finset X) : Mdens P F T * ((S.image P ∩ T).card : ℝ) ≤ F S * (T.card : ℝ) := by
  rcases (S.image P ∩ T).eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simpa using mul_nonneg (hF S) (Nat.cast_nonneg _)
  have hS : S ∈ univ.filter fun S : Finset X => (S.image P ∩ T).Nonempty := by simpa using hne
  have hpos : (0 : ℝ) < ((S.image P ∩ T).card : ℝ) := by exact_mod_cast hne.card_pos
  rw [← le_div_iff₀ hpos]
  unfold Mdens
  rw [dif_pos ⟨S, hS⟩]
  exact inf'_le (f := fun S => F S * (T.card : ℝ) / ((S.image P ∩ T).card : ℝ)) hS

theorem Mdens_attained {P : X → L} {F : Finset X → ℝ} {T : Finset L}
    (h : ∃ S : Finset X, (S.image P ∩ T).Nonempty) :
    ∃ S : Finset X, (S.image P ∩ T).Nonempty ∧
      F S * (T.card : ℝ) = Mdens P F T * ((S.image P ∩ T).card : ℝ) := by
  obtain ⟨S0, hS0⟩ := h
  have hne : (univ.filter fun S : Finset X => (S.image P ∩ T).Nonempty).Nonempty :=
    ⟨S0, by simpa using hS0⟩
  obtain ⟨S, hS, he⟩ := exists_mem_eq_inf' hne
    fun S => F S * (T.card : ℝ) / ((S.image P ∩ T).card : ℝ)
  rw [mem_filter] at hS
  refine ⟨S, hS.2, ?_⟩
  have hpos : (0 : ℝ) < ((S.image P ∩ T).card : ℝ) := by exact_mod_cast hS.2.card_pos
  unfold Mdens
  rw [dif_pos hne, he, div_mul_cancel₀ _ hpos.ne']

end Density

/-- Partial harmonic sums. -/
noncomputable def H (m : ℕ) : ℝ := ∑ i ∈ range m, (1 : ℝ) / ((i : ℝ) + 1)

theorem H_mono {a b : ℕ} (h : a ≤ b) : H a ≤ H b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => by positivity

theorem H_nonneg (a : ℕ) : 0 ≤ H a := sum_nonneg fun i _ => by positivity

/-- `H m - H (m - c) ≥ c / m`. -/
theorem H_sub {a b : ℕ} (hb : 0 < b) (h : a ≤ b) : H a + ((b : ℝ) - a) / b ≤ H b := by
  unfold H
  rw [← sum_range_add_sum_Ico _ h]
  have : ∑ i ∈ Ico a b, (1 : ℝ) / b ≤ ∑ i ∈ Ico a b, (1 : ℝ) / ((i : ℝ) + 1) := by
    refine sum_le_sum fun i hi => ?_
    rw [mem_Ico] at hi
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hi.2
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h] at this
  have e : ((b : ℝ) - a) / b = ((b : ℝ) - a) * (1 / b) := by ring
  rw [e]
  linarith

theorem H_le_log {n : ℕ} : H n ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  have e : ((harmonic n : ℚ) : ℝ) = H n := by
    unfold harmonic H
    push_cast
    exact sum_congr rfl fun i _ => by rw [one_div]
  rwa [e] at this

/-! ### Random low-diameter partitions (Calinescu–Karloff–Rabani) -/
section CKR

variable {n : ℕ} (D : Diversity (Fin n))

/-- The first centre in the order `σ` within distance `R` of `x`. -/
theorem exists_label (σ : Equiv.Perm (Fin n)) {R : ℝ} (hR : 0 ≤ R) (x : Fin n) :
    ∃ c, D.d x c ≤ R ∧ ∀ c', D.d x c' ≤ R → σ c ≤ σ c' := by
  have hne : (univ.filter fun c => D.d x c ≤ R).Nonempty :=
    ⟨x, by simp [D.d_self, hR]⟩
  obtain ⟨c, hc, hmin⟩ := exists_min_image _ σ hne
  refine ⟨c, (mem_filter.1 hc).2, fun c' hc' => hmin c' (by simp [hc'])⟩

open Classical in
noncomputable def lab (σ : Equiv.Perm (Fin n)) (R : ℝ) (x : Fin n) : Fin n :=
  if hR : 0 ≤ R then (exists_label D σ hR x).choose else x

theorem lab_spec (σ : Equiv.Perm (Fin n)) {R : ℝ} (hR : 0 ≤ R) (x : Fin n) :
    D.d x (lab D σ R x) ≤ R ∧ ∀ c', D.d x c' ≤ R → σ (lab D σ R x) ≤ σ c' := by
  unfold lab
  rw [dif_pos hR]
  exact (exists_label D σ hR x).choose_spec

theorem lab_diam (σ : Equiv.Perm (Fin n)) {R : ℝ} (hR : 0 ≤ R) {x y : Fin n}
    (h : lab D σ R x = lab D σ R y) : D.d x y ≤ 2 * R := by
  have h1 := (lab_spec D σ hR x).1
  have h2 := (lab_spec D σ hR y).1
  rw [← h, D.d_comm] at h2
  linarith [D.d_tri x (lab D σ R x) y]

/-- `P` separates two points of `S`. -/
def Splits {X L : Type*} (P : X → L) (S : Finset X) : Prop := ∃ x ∈ S, ∃ y ∈ S, P x ≠ P y

/-- distance from a point to a set (`0` for the empty set). -/
noncomputable def dist (S : Finset (Fin n)) (c : Fin n) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun s => D.d c s) else 0

theorem dist_le {S : Finset (Fin n)} (c : Fin n) {s : Fin n} (hs : s ∈ S) :
    dist D S c ≤ D.d c s := by
  unfold dist
  rw [dif_pos ⟨s, hs⟩]
  exact inf'_le (f := fun s => D.d c s) hs

theorem dist_attained {S : Finset (Fin n)} (h : S.Nonempty) (c : Fin n) :
    ∃ s ∈ S, dist D S c = D.d c s := by
  unfold dist
  rw [dif_pos h]
  exact exists_mem_eq_inf' h _

/-- If the partition splits `S`, some centre `c` is first among the centres at distance at most
its own from `S`, and the radius falls in a window of length `δ(S)`. -/
theorem split_event (σ : Equiv.Perm (Fin n)) {R : ℝ} (hR : 0 ≤ R) {S : Finset (Fin n)}
    (h : Splits (lab D σ R) S) :
    ∃ c, (∀ c', dist D S c' ≤ dist D S c → σ c ≤ σ c') ∧ dist D S c ≤ R ∧
      R < dist D S c + D.δ S := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have hS : S.Nonempty := ⟨x, hx⟩
  obtain ⟨s0, hs0, hmin⟩ := exists_min_image S (fun s => σ (lab D σ R s)) hS
  set c := lab D σ R s0 with hc
  have hcs : dist D S c ≤ R := by
    refine (dist_le D c hs0).trans ?_
    rw [D.d_comm]
    exact (lab_spec D σ hR s0).1
  have hfirst : ∀ c', dist D S c' ≤ R → σ c ≤ σ c' := by
    intro c' hc'
    obtain ⟨s, hs, hd⟩ := dist_attained D hS c'
    have h1 : D.d s c' ≤ R := by rw [D.d_comm, ← hd]; exact hc'
    exact (hmin s hs).trans ((lab_spec D σ hR s).2 c' h1)
  refine ⟨c, fun c' hc' => hfirst c' (hc'.trans hcs), hcs, ?_⟩
  by_contra hcon
  push Not at hcon
  have hall : ∀ s ∈ S, lab D σ R s = c := by
    intro s hs
    obtain ⟨t, ht, hd⟩ := dist_attained D hS c
    have h1 : D.d s c ≤ R := by
      have h2 := D.d_tri s t c
      have h3 := D.d_le hs ht
      rw [D.d_comm t c, ← hd] at h2
      linarith
    have h2 := (lab_spec D σ hR s).2 c h1
    exact σ.injective (le_antisymm h2 (hmin s hs))
  exact hxy ((hall x hx).trans (hall y hy).symm)

/-- `c` is first among `Y ∋ c` for at most a `1/|Y|` fraction of the permutations. -/
theorem card_first (Y : Finset (Fin n)) {c : Fin n} (hc : c ∈ Y) :
    Y.card * (univ.filter fun σ : Equiv.Perm (Fin n) => ∀ y ∈ Y, σ c ≤ σ y).card ≤
      Fintype.card (Equiv.Perm (Fin n)) := by
  set E : Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun c => univ.filter fun σ : Equiv.Perm (Fin n) => ∀ y ∈ Y, σ c ≤ σ y with hE
  have hcard : ∀ c' ∈ Y, (E c').card = (E c).card := by
    intro c' hc'
    refine card_bij (fun σ _ => (Equiv.swap c c').trans σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [hE, mem_filter, mem_univ, true_and] at hσ ⊢
      intro y hy
      simp only [Equiv.trans_apply, Equiv.swap_apply_left]
      apply hσ
      by_cases h1 : y = c
      · subst h1; simpa using hc'
      by_cases h2 : y = c'
      · subst h2; simpa using hc
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hy
    · intro σ _ τ _ h
      have := congrArg (fun ρ => (Equiv.swap c c').trans ρ) h
      simpa [← Equiv.trans_assoc] using this
    · intro σ hσ
      refine ⟨(Equiv.swap c c').trans σ, ?_, by simp [← Equiv.trans_assoc]⟩
      simp only [hE, mem_filter, mem_univ, true_and] at hσ ⊢
      intro y hy
      simp only [Equiv.trans_apply, Equiv.swap_apply_right]
      apply hσ
      by_cases h1 : y = c
      · subst h1; simpa using hc'
      by_cases h2 : y = c'
      · subst h2; simpa using hc
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hy
  have hdisj : (Y : Set (Fin n)).PairwiseDisjoint E := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro σ h1 h2
    simp only [hE, mem_filter, mem_univ, true_and] at h1 h2
    exact hab (σ.injective (le_antisymm (h1 b hb) (h2 a ha)))
  have h := card_biUnion hdisj
  rw [sum_congr rfl hcard, sum_const, smul_eq_mul] at h
  rw [← h]
  exact card_le_univ _

/-- `∑_c 1/|{x : u x ≤ u c}| ≤ H_n`. -/
theorem sum_rank_aux {α : Type*} [DecidableEq α] (u : α → ℝ) :
    ∀ (k : ℕ) (Z : Finset α), Z.card = k →
      ∑ c ∈ Z, (1 : ℝ) / ((Z.filter fun x => u x ≤ u c).card : ℝ) ≤ H k := by
  intro k
  induction k with
  | zero => intro Z hZ; rw [card_eq_zero] at hZ; subst hZ; simp [H]
  | succ k ih =>
    intro Z hZ
    have hne : Z.Nonempty := card_pos.1 (by omega)
    obtain ⟨m, hm, hmax⟩ := exists_max_image Z u hne
    have hZ' : (Z.erase m).card = k := by rw [card_erase_of_mem hm, hZ]; rfl
    rw [← add_sum_erase Z _ hm]
    have h1 : (Z.filter fun x => u x ≤ u m) = Z := filter_true_of_mem hmax
    rw [h1, hZ]
    have h2 : ∑ c ∈ Z.erase m, (1 : ℝ) / ((Z.filter fun x => u x ≤ u c).card : ℝ) ≤
        ∑ c ∈ Z.erase m, (1 : ℝ) / (((Z.erase m).filter fun x => u x ≤ u c).card : ℝ) := by
      refine sum_le_sum fun c hc => ?_
      have hpos : 0 < (((Z.erase m).filter fun x => u x ≤ u c).card) :=
        card_pos.2 ⟨c, by rw [mem_filter]; exact ⟨hc, le_rfl⟩⟩
      apply one_div_le_one_div_of_le (by exact_mod_cast hpos)
      exact_mod_cast card_le_card (filter_subset_filter _ (erase_subset _ _))
    have h3 := ih _ hZ'
    have h4 : H (k + 1) = H k + 1 / ((k : ℝ) + 1) := by unfold H; rw [sum_range_succ]
    rw [h4]
    push_cast
    linarith

theorem sum_rank (u : Fin n → ℝ) :
    ∑ c, (1 : ℝ) / ((univ.filter fun x => u x ≤ u c).card : ℝ) ≤ H n := by
  have := sum_rank_aux u n univ (by simp)
  simpa using this

/-- Number of integers in a half-open real interval. -/
theorem card_window (Q : ℕ) (a l : ℝ) (hl : 0 ≤ l) :
    (((range Q).filter fun q : ℕ => a ≤ (q : ℝ) ∧ (q : ℝ) < a + l).card : ℝ) ≤ l + 1 := by
  have hsub : ((range Q).filter fun q : ℕ => a ≤ (q : ℝ) ∧ (q : ℝ) < a + l).image
      (fun q : ℕ => (q : ℤ)) ⊆ Ico ⌈a⌉ ⌈a + l⌉ := by
    intro z hz
    simp only [mem_image, mem_filter] at hz
    obtain ⟨q, ⟨-, h1, h2⟩, rfl⟩ := hz
    rw [mem_Ico]
    exact ⟨Int.ceil_le.2 (by exact_mod_cast h1), Int.lt_ceil.2 (by exact_mod_cast h2)⟩
  have h := card_le_card hsub
  rw [card_image_of_injective _ Nat.cast_injective, Int.card_Ico] at h
  have h1 : ((⌈a + l⌉ - ⌈a⌉).toNat : ℝ) ≤ l + 1 := by
    have hnn : 0 ≤ ⌈a + l⌉ - ⌈a⌉ := sub_nonneg.2 (Int.ceil_le_ceil (by linarith))
    have e : (((⌈a + l⌉ - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌈a + l⌉ - ⌈a⌉ : ℤ) : ℝ) := by
      have : (((⌈a + l⌉ - ⌈a⌉).toNat : ℕ) : ℤ) = ⌈a + l⌉ - ⌈a⌉ := Int.toNat_of_nonneg hnn
      exact_mod_cast this
    rw [e]
    push_cast
    have := Int.ceil_lt_add_one (a + l)
    have := Int.le_ceil a
    linarith
  exact le_trans (by exact_mod_cast h) h1

/-- Radius number `q` out of `Q` at scale `r`. -/
noncomputable def rad (Q : ℕ) (r : ℝ) (q : ℕ) : ℝ := r / 4 * (1 + q / Q)

theorem rad_bounds {Q q : ℕ} (hq : q < Q) {r : ℝ} (hr : 0 < r) :
    r / 4 ≤ rad Q r q ∧ rad Q r q < r / 2 := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hq
  have h1 : (q : ℝ) / Q < 1 := by rw [div_lt_one hQ]; exact_mod_cast hq
  have h0 : 0 ≤ (q : ℝ) / Q := by positivity
  unfold rad
  constructor <;> nlinarith

theorem card_rad {Q : ℕ} (hQ : 0 < Q) {r : ℝ} (hr : 0 < r) (u s : ℝ) (hs : r / Q ≤ s) :
    (((range Q).filter fun q : ℕ => u ≤ rad Q r q ∧ rad Q r q < u + s).card : ℝ) ≤
      5 * Q * s / r := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hsub : ((range Q).filter fun q : ℕ => u ≤ rad Q r q ∧ rad Q r q < u + s) ⊆
      ((range Q).filter fun q : ℕ => (4 * Q * u / r - Q) ≤ (q : ℝ) ∧
        (q : ℝ) < (4 * Q * u / r - Q) + 4 * Q * s / r) := by
    intro q hq
    rw [mem_filter] at hq ⊢
    obtain ⟨hq0, h1, h2⟩ := hq
    have e : rad Q r q = r / (4 * Q) * (Q + q) := by unfold rad; field_simp
    have hpos : 0 < r / (4 * Q) := by positivity
    refine ⟨hq0, ?_, ?_⟩
    · rw [e] at h1
      have : u / (r / (4 * Q)) ≤ Q + q := by rw [div_le_iff₀ hpos]; linarith
      have e2 : u / (r / (4 * Q)) = 4 * Q * u / r := by field_simp
      rw [e2] at this
      linarith
    · rw [e] at h2
      have : (Q : ℝ) + q < (u + s) / (r / (4 * Q)) := by rw [lt_div_iff₀ hpos]; linarith
      have e2 : (u + s) / (r / (4 * Q)) = 4 * Q * u / r + 4 * Q * s / r := by field_simp
      rw [e2] at this
      linarith
  have h1 := card_window Q (4 * Q * u / r - Q) (4 * Q * s / r) (by positivity)
  have h2 : (1 : ℝ) ≤ Q * s / r := by
    rw [le_div_iff₀ hr]
    rw [div_le_iff₀ hQ'] at hs
    linarith
  have h3 : 5 * Q * s / r = 4 * Q * s / r + Q * s / r := by ring
  rw [h3]
  refine le_trans ?_ (h1.trans (by linarith))
  exact_mod_cast card_le_card hsub

/-- For a fixed `c`, at most one scale `4^i r₀` lies in `(2u, 8u)`. -/
theorem card_scales {r : ℕ → ℝ} (hr : ∀ i, r (i + 1) = 4 * r i) (hpos : ∀ i, 0 < r i) (N : ℕ)
    (u : ℝ) : ((range N).filter fun i => 2 * u < r i ∧ r i < 8 * u).card ≤ 1 := by
  rw [card_le_one]
  have hmono : ∀ i j, i < j → 4 * r i ≤ r j := by
    intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction k with
    | zero => simp [hr]
    | succ k ih =>
      have e : i + (k + 1) + 1 = (i + k + 1) + 1 := by ring
      rw [e, hr]
      have := ih (by omega)
      have := hpos (i + k + 1)
      linarith
  intro i hi j hj
  rw [mem_filter] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · have := hmono i j h; linarith [hi.2.1, hj.2.2]
  · exact h
  · have := hmono j i h; linarith [hj.2.1, hi.2.2]

theorem sum_small {r : ℕ → ℝ} (hr : ∀ i, r (i + 1) = 4 * r i) (hpos : ∀ i, 0 < r i) (B : ℝ)
    (N : ℕ) : ∑ i ∈ range N, (if r i < B then r i else 0) ≤ min (r N) (4 * max B 0) / 3 := by
  induction N with
  | zero =>
    simp only [range_zero, sum_empty]
    have := hpos 0
    have : 0 ≤ min (r 0) (4 * max B 0) := le_min this.le (by positivity)
    positivity
  | succ N ih =>
    rw [sum_range_succ, hr]
    have hN := hpos N
    split_ifs with h
    · have hB : max B 0 = B := max_eq_left (by linarith)
      rw [hB] at ih ⊢
      have h1 : min (r N) (4 * B) = r N := min_eq_left (by linarith)
      have h2 : min (4 * r N) (4 * B) = 4 * r N := min_eq_left (by linarith)
      rw [h1] at ih
      rw [h2]
      linarith
    · have : min (r N) (4 * max B 0) ≤ min (4 * r N) (4 * max B 0) :=
        min_le_min_right _ (by linarith)
      linarith

open Classical in
/-- Total weight of the scales at which the random partition splits `S`. -/
theorem ckr_sum {r : ℕ → ℝ} (hr : ∀ i, r (i + 1) = 4 * r i) (hpos : ∀ i, 0 < r i) (N : ℕ)
    {Q : ℕ} (hQ : 0 < Q) (S : Finset (Fin n)) (hS : ∀ i < N, r i / Q ≤ D.δ S) (hS0 : 0 < D.δ S) :
    ∑ σ : Equiv.Perm (Fin n), ∑ q ∈ range Q, ∑ i ∈ range N,
      (if Splits (lab D σ (rad Q (r i) q)) S then r i else 0) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Q * ((11 + 5 * H n) * D.δ S) := by
  set p : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) with hp
  have hp0 : 0 ≤ p := Nat.cast_nonneg _
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  set s := D.δ S with hs
  -- reorganise the sum by scale
  have hswap : ∑ σ : Equiv.Perm (Fin n), ∑ q ∈ range Q, ∑ i ∈ range N,
      (if Splits (lab D σ (rad Q (r i) q)) S then r i else 0) =
      ∑ i ∈ range N, r i * ∑ σ : Equiv.Perm (Fin n), ∑ q ∈ range Q,
        (if Splits (lab D σ (rad Q (r i) q)) S then (1 : ℝ) else 0) := by
    rw [sum_congr rfl (fun σ _ => sum_comm), sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [hswap]
  -- number of splitting pairs at scale `i`
  set cnt : ℕ → ℝ := fun i => ∑ σ : Equiv.Perm (Fin n), ∑ q ∈ range Q,
        (if Splits (lab D σ (rad Q (r i) q)) S then (1 : ℝ) else 0) with hcnt
  have hcnt1 : ∀ i, cnt i ≤ p * Q := by
    intro i
    calc cnt i ≤ ∑ σ : Equiv.Perm (Fin n), ∑ q ∈ range Q, (1 : ℝ) :=
          sum_le_sum fun σ _ => sum_le_sum fun q _ => by split_ifs <;> norm_num
      _ = p * Q := by simp [hp]
  -- the weights
  set rk : Fin n → ℝ := fun c => 1 / ((univ.filter fun x => dist D S x ≤ dist D S c).card : ℝ)
    with hrk
  have hrk0 : ∀ c, 0 ≤ rk c := fun c => by rw [hrk]; positivity
  have hfirst : ∀ c, ((univ.filter fun σ : Equiv.Perm (Fin n) =>
      ∀ c', dist D S c' ≤ dist D S c → σ c ≤ σ c').card : ℝ) ≤ p * rk c := by
    intro c
    have h := card_first (univ.filter fun x => dist D S x ≤ dist D S c) (c := c) (by simp)
    have hYpos : (0 : ℝ) < ((univ.filter fun x => dist D S x ≤ dist D S c).card : ℝ) := by
      exact_mod_cast card_pos.2 ⟨c, by simp⟩
    rw [hrk]
    simp only [mem_filter, mem_univ, true_and] at h
    rw [mul_one_div, le_div_iff₀ hYpos, mul_comm, hp]
    exact_mod_cast h
  have hcnt2 : ∀ i < N, 8 * s ≤ r i → cnt i ≤
      ∑ c : Fin n, p * rk c * (if 2 * dist D S c < r i ∧ r i < 8 * dist D S c
        then 5 * Q * s / r i else 0) := by
    intro i hi h8
    have hri := hpos i
    -- pointwise domination by indicator sums
    have hpt : ∀ σ : Equiv.Perm (Fin n), ∀ q ∈ range Q,
        (if Splits (lab D σ (rad Q (r i) q)) S then (1 : ℝ) else 0) ≤
        ∑ c : Fin n, (if ∀ c', dist D S c' ≤ dist D S c → σ c ≤ σ c' then (1 : ℝ) else 0) *
          (if dist D S c ≤ rad Q (r i) q ∧ rad Q (r i) q < dist D S c + s then (1 : ℝ) else 0) := by
      intro σ q hq
      have hb := rad_bounds (mem_range.1 hq) hri
      split_ifs with hsp
      · obtain ⟨c, h1, h2, h3⟩ := split_event D σ (by linarith) hsp
        refine le_trans ?_ (single_le_sum (f := fun c : Fin n =>
          (if ∀ c', dist D S c' ≤ dist D S c → σ c ≤ σ c' then (1 : ℝ) else 0) *
          (if dist D S c ≤ rad Q (r i) q ∧ rad Q (r i) q < dist D S c + s then (1 : ℝ) else 0))
          (fun c _ => by positivity) (mem_univ c))
        rw [← hs] at h3
        beta_reduce
        rw [if_pos h1, if_pos ⟨h2, h3⟩]
        norm_num
      · exact sum_nonneg fun c _ => by positivity
    calc cnt i ≤ ∑ σ : Equiv.Perm (Fin n), ∑ q ∈ range Q, ∑ c : Fin n,
          (if ∀ c', dist D S c' ≤ dist D S c → σ c ≤ σ c' then (1 : ℝ) else 0) *
          (if dist D S c ≤ rad Q (r i) q ∧ rad Q (r i) q < dist D S c + s then (1 : ℝ) else 0) :=
          sum_le_sum fun σ _ => sum_le_sum fun q hq => hpt σ q hq
      _ = ∑ c : Fin n, (∑ σ : Equiv.Perm (Fin n),
            (if ∀ c', dist D S c' ≤ dist D S c → σ c ≤ σ c' then (1 : ℝ) else 0)) *
          ∑ q ∈ range Q,
          (if dist D S c ≤ rad Q (r i) q ∧ rad Q (r i) q < dist D S c + s then (1 : ℝ) else 0) := by
          rw [sum_congr rfl (fun σ _ => sum_comm), sum_comm]
          refine sum_congr rfl fun c _ => ?_
          rw [sum_mul_sum]
      _ ≤ _ := by
          refine sum_le_sum fun c _ => ?_
          have e1 : (∑ σ : Equiv.Perm (Fin n),
              (if ∀ c', dist D S c' ≤ dist D S c → σ c ≤ σ c' then (1 : ℝ) else 0)) ≤ p * rk c := by
            rw [sum_boole]
            convert hfirst c using 3
          have e2 : ∑ q ∈ range Q, (if dist D S c ≤ rad Q (r i) q ∧
              rad Q (r i) q < dist D S c + s then (1 : ℝ) else 0) ≤
              (if 2 * dist D S c < r i ∧ r i < 8 * dist D S c then 5 * Q * s / r i else 0) := by
            rw [sum_boole]
            split_ifs with hw
            · convert card_rad hQ hri (dist D S c) s (hS i hi) using 3
            · have : ((range Q).filter fun q : ℕ => dist D S c ≤ rad Q (r i) q ∧
                  rad Q (r i) q < dist D S c + s) = ∅ := by
                rw [filter_eq_empty_iff]
                rintro q hq ⟨h1, h2⟩
                have hb := rad_bounds (mem_range.1 hq) hri
                apply hw
                constructor
                · linarith [hb.2]
                · linarith [hb.1]
              rw [this]; simp
          refine mul_le_mul e1 e2 (sum_nonneg fun q _ => by positivity) ?_
          exact mul_nonneg hp0 (hrk0 c)
  -- sum over scales
  have hterm : ∀ i ∈ range N, r i * cnt i ≤
      p * Q * (if r i < 8 * s then r i else 0) +
      ∑ c : Fin n, 5 * p * Q * s * rk c *
        (if 2 * dist D S c < r i ∧ r i < 8 * dist D S c then (1 : ℝ) else 0) := by
    intro i hi
    have hri := hpos i
    have hnn : 0 ≤ ∑ c : Fin n, 5 * p * Q * s * rk c *
        (if 2 * dist D S c < r i ∧ r i < 8 * dist D S c then (1 : ℝ) else 0) :=
      sum_nonneg fun c _ => by have := hrk0 c; positivity
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left (hcnt1 i) hri.le
      nlinarith
    · have h1 := mul_le_mul_of_nonneg_left (hcnt2 i (mem_range.1 hi) (not_lt.1 h)) hri.le
      refine h1.trans ?_
      rw [mul_zero, zero_add, mul_sum]
      refine sum_le_sum fun c _ => le_of_eq ?_
      split_ifs
      · field_simp
      · simp
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  have hA := sum_small hr hpos (8 * s) N
  have hA' : ∑ i ∈ range N, (if r i < 8 * s then r i else 0) ≤ 11 * s := by
    refine hA.trans ?_
    have h1 : max (8 * s) 0 = 8 * s := max_eq_left (by linarith)
    have h2 : min (r N) (4 * max (8 * s) 0) ≤ 4 * (8 * s) := by rw [h1]; exact min_le_right _ _
    linarith
  have hB : ∑ c : Fin n, ∑ i ∈ range N, 5 * p * Q * s * rk c *
        (if 2 * dist D S c < r i ∧ r i < 8 * dist D S c then (1 : ℝ) else 0) ≤
        5 * p * Q * s * H n := by
    calc _ ≤ ∑ c : Fin n, 5 * p * Q * s * rk c := by
          refine sum_le_sum fun c _ => ?_
          rw [← mul_sum, sum_boole]
          have h1 := card_scales hr hpos N (dist D S c)
          have h2 : (((range N).filter fun i => 2 * dist D S c < r i ∧
              r i < 8 * dist D S c).card : ℝ) ≤ 1 := by exact_mod_cast h1
          have h3 : 0 ≤ 5 * p * Q * s * rk c := by have := hrk0 c; positivity
          exact mul_le_of_le_one_right h3 h2
      _ = 5 * p * Q * s * ∑ c, rk c := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_rank _) (by positivity)
  have hpQ : 0 ≤ p * Q := by positivity
  have hC := mul_le_mul_of_nonneg_left hA' hpQ
  linarith

end CKR

/-! ### Connecting covers across scales -/
section Chain
variable {X L : Type*} [DecidableEq X] [DecidableEq L] (D : Diversity X)

/-- One scale: grow `B` so that it touches every class of `T ⊆ P(A)`. -/
theorem chain_step (A : Finset X) (P : X → L) {ρ ρ' K : ℝ} (hK0 : 0 ≤ K)
    (hP : ∀ x y, P x = P y → D.d x y ≤ ρ)
    (hK : ∀ T : Finset L, T ⊆ A.image P → T.Nonempty → ∃ S : Finset X,
      (S.image P ∩ T).Nonempty ∧
      (D.δ S + (ρ + ρ')) * (T.card : ℝ) ≤ K * ((S.image P ∩ T).card : ℝ)) :
    ∀ (k : ℕ) (T : Finset L), T.card ≤ k → T ⊆ A.image P →
      ∀ B : Finset X, (∀ a ∈ A, ∃ b ∈ B, D.d a b ≤ ρ') →
      ∃ B' : Finset X, B ⊆ B' ∧ T ⊆ B'.image P ∧ D.δ B' ≤ D.δ B + K * H T.card := by
  intro k
  induction k with
  | zero =>
    intro T hT _ B _
    have : T = ∅ := card_eq_zero.1 (Nat.le_zero.1 hT)
    subst this
    exact ⟨B, Subset.rfl, by simp, by simp [H]⟩
  | succ k ih =>
    intro T hT hTA B hB
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨B, Subset.rfl, by simp, by simp [H]⟩
    obtain ⟨S, ⟨l, hl⟩, hS⟩ := hK T hTA hne
    rw [mem_inter] at hl
    obtain ⟨s, hs, hsl⟩ := mem_image.1 hl.1
    obtain ⟨a, ha, hal⟩ := mem_image.1 (hTA hl.2)
    obtain ⟨b, hb, hab⟩ := hB a ha
    have hsb : D.d s b ≤ ρ + ρ' := by
      have h1 := hP s a (hsl.trans hal.symm)
      linarith [D.d_tri s a b]
    have hatt := D.attach hb hs
    have hlt : (T \ S.image P).card < T.card := by
      apply card_lt_card
      refine ⟨sdiff_subset, fun hcon => ?_⟩
      have := hcon hl.2
      rw [mem_sdiff] at this
      exact this.2 hl.1
    obtain ⟨B', hBB', hTB', hδ⟩ := ih (T \ S.image P) (by omega)
      (sdiff_subset.trans hTA) (B ∪ S) (fun a ha => by
        obtain ⟨b, hb, h⟩ := hB a ha
        exact ⟨b, mem_union_left _ hb, h⟩)
    refine ⟨B', subset_union_left.trans hBB', ?_, ?_⟩
    · intro x hx
      by_cases hxS : x ∈ S.image P
      · exact image_subset_image (subset_union_right.trans hBB') hxS
      · exact hTB' (mem_sdiff.2 ⟨hx, hxS⟩)
    · have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
      have hcard : (T \ S.image P).card + (S.image P ∩ T).card = T.card := by
        rw [inter_comm]; exact card_sdiff_add_card_inter T _
      have hcard' : ((T \ S.image P).card : ℝ) + ((S.image P ∩ T).card : ℝ) = T.card := by
        exact_mod_cast hcard
      have hH := H_sub hne.card_pos hlt.le
      have hS' : D.δ S + (ρ + ρ') ≤ K * (((T.card : ℝ) - (T \ S.image P).card) / T.card) := by
        rw [← mul_div_assoc, le_div_iff₀ hTpos]
        have : (T.card : ℝ) - (T \ S.image P).card = ((S.image P ∩ T).card : ℝ) := by linarith
        rw [this]; exact hS
      have hH' := mul_le_mul_of_nonneg_left hH hK0
      rw [mul_add] at hH'
      linarith

/-- All scales: if level `m` does not split `A`, the costs of levels below `m` bound `δ(A)`. -/
theorem chain (A : Finset X) (P : ℕ → X → L) (r : ℕ → ℝ) (K : ℕ → ℝ) (hK0 : ∀ i, 0 ≤ K i)
    (h : ℕ) (hA : ∀ i, (A.image (P i)).card ≤ h) (m : ℕ)
    (hP : ∀ i < m, ∀ x y, P i x = P i y → D.d x y ≤ r i)
    (hK : ∀ i < m, ∀ T : Finset L, T ⊆ A.image (P i) → T.Nonempty → ∃ S : Finset X,
      (S.image (P i) ∩ T).Nonempty ∧
      (D.δ S + (r i + r (i + 1))) * (T.card : ℝ) ≤ K i * ((S.image (P i) ∩ T).card : ℝ))
    (B : Finset X) (hB : ∀ a ∈ A, ∃ b ∈ B, D.d a b ≤ r m) :
    ∃ B' : Finset X, (∀ a ∈ A, ∃ b ∈ B', D.d a b ≤ r 0) ∧
      D.δ B' ≤ D.δ B + H h * ∑ i ∈ range m, K i := by
  induction m generalizing B with
  | zero => exact ⟨B, hB, by simp⟩
  | succ m ih =>
    obtain ⟨B1, -, hT, hδ⟩ := chain_step D A (P m) (ρ := r m) (ρ' := r (m + 1)) (hK0 m)
      (hP m (by omega)) (hK m (by omega)) _ (A.image (P m)) le_rfl Subset.rfl B hB
    obtain ⟨B', hB', hδ'⟩ := ih (fun i hi => hP i (by omega)) (fun i hi => hK i (by omega)) B1
      (fun a ha => by
        obtain ⟨b, hb, hab⟩ := mem_image.1 (hT (mem_image_of_mem (P m) ha))
        exact ⟨b, hb, hP m (by omega) a b hab.symm⟩)
    refine ⟨B', hB', ?_⟩
    rw [sum_range_succ, mul_add]
    have h1 : K m * H (A.image (P m)).card ≤ H h * K m := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (H_mono (hA m)) (hK0 m)
    linarith

end Chain

/-! ### The cut sum of one partition -/
section Level
variable {n : ℕ}

/-- Random halves of a partition: a cut sum between `1/2` and `1` on every split set. -/
theorem halves (P : Fin n → Fin n) : ∃ f : Finset (Fin n) → ℝ, IsCutSum f ∧
    (∀ S, 0 ≤ f S) ∧ (∀ S, f S ≤ 1) ∧ (∀ S, Splits P S → 1 / 2 ≤ f S) ∧
    (∀ S, ¬ Splits P S → f S = 0) := by
  classical
  set U : Finset (Fin n) → Finset (Fin n) := fun Z => univ.filter fun x => P x ∈ Z with hU
  have hN : (0 : ℝ) < (Fintype.card (Finset (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card (Finset (Fin n)) : ℝ) with hNd
  set f : Finset (Fin n) → ℝ :=
    fun S => 1 / N * ∑ Z : Finset (Fin n), if Cuts (U Z) S then (1 : ℝ) else 0 with hf
  have hsum0 : ∀ S, 0 ≤ ∑ Z : Finset (Fin n), if Cuts (U Z) S then (1 : ℝ) else 0 :=
    fun S => sum_nonneg fun Z _ => by split_ifs <;> norm_num
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · exact (IsCutSum.sum univ _ fun Z _ => IsCutSum.cut (U Z)).smul (by positivity)
  · intro S; exact mul_nonneg (by positivity) (hsum0 S)
  · intro S
    have : ∑ Z : Finset (Fin n), (if Cuts (U Z) S then (1 : ℝ) else 0) ≤ N := by
      calc _ ≤ ∑ Z : Finset (Fin n), (1 : ℝ) := sum_le_sum fun Z _ => by split_ifs <;> norm_num
        _ = N := by simp [hNd]
    rw [hf]; beta_reduce
    rw [one_div, inv_mul_le_iff₀ hN]
    linarith
  · rintro S ⟨x, hx, y, hy, hxy⟩
    -- toggling the class of `x` turns a non-cutting set into a cutting one
    set tog : Finset (Fin n) → Finset (Fin n) := fun Z => symmDiff Z {P x} with htog
    have hinv : Function.Involutive tog := fun Z => by
      simp [htog, symmDiff_assoc]
    have hpair : ∀ Z, (1 : ℝ) ≤ (if Cuts (U Z) S then (1 : ℝ) else 0) +
        (if Cuts (U (tog Z)) S then (1 : ℝ) else 0) := by
      intro Z
      have hmem : ∀ z W, z ∈ U W ↔ P z ∈ W := fun z W => by simp [hU]
      have hx' : P x ∈ tog Z ↔ P x ∉ Z := by simp [htog, mem_symmDiff]
      have hy' : P y ∈ tog Z ↔ P y ∈ Z := by simp [htog, mem_symmDiff, hxy.symm]
      by_cases h1 : P x ∈ Z <;> by_cases h2 : P y ∈ Z
      · have : Cuts (U (tog Z)) S :=
          ⟨⟨y, hy, (hmem _ _).2 (hy'.2 h2)⟩, x, hx, fun h => (hx'.1 ((hmem _ _).1 h)) h1⟩
        rw [if_pos this]; split_ifs <;> norm_num
      · have : Cuts (U Z) S := ⟨⟨x, hx, (hmem _ _).2 h1⟩, y, hy, fun h => h2 ((hmem _ _).1 h)⟩
        rw [if_pos this]; split_ifs <;> norm_num
      · have : Cuts (U Z) S := ⟨⟨y, hy, (hmem _ _).2 h2⟩, x, hx, fun h => h1 ((hmem _ _).1 h)⟩
        rw [if_pos this]; split_ifs <;> norm_num
      · have : Cuts (U (tog Z)) S :=
          ⟨⟨x, hx, (hmem _ _).2 (hx'.2 h1)⟩, y, hy, fun h => h2 (hy'.1 ((hmem _ _).1 h))⟩
        rw [if_pos this]; split_ifs <;> norm_num
    have hsum : N ≤ 2 * ∑ Z : Finset (Fin n), (if Cuts (U Z) S then (1 : ℝ) else 0) := by
      have e : ∑ Z : Finset (Fin n), (if Cuts (U (tog Z)) S then (1 : ℝ) else 0) =
          ∑ Z : Finset (Fin n), (if Cuts (U Z) S then (1 : ℝ) else 0) :=
        Equiv.sum_comp (hinv.toPerm tog) fun Z => (if Cuts (U Z) S then (1 : ℝ) else 0)
      calc N = ∑ Z : Finset (Fin n), (1 : ℝ) := by simp [hNd]
        _ ≤ ∑ Z : Finset (Fin n), ((if Cuts (U Z) S then (1 : ℝ) else 0) +
            (if Cuts (U (tog Z)) S then (1 : ℝ) else 0)) := sum_le_sum fun Z _ => hpair Z
        _ = _ := by rw [sum_add_distrib, e]; ring
    rw [hf]; beta_reduce
    rw [one_div N, ← div_eq_inv_mul, le_div_iff₀ hN]
    linarith
  · intro S hS
    rw [hf]; beta_reduce
    rw [sum_eq_zero, mul_zero]
    intro Z _
    rw [if_neg]
    rintro ⟨⟨x, hx, hxU⟩, y, hy, hyU⟩
    refine hS ⟨x, hx, y, hy, fun h => hyU ?_⟩
    simp only [hU, mem_filter, mem_univ, true_and] at hxU ⊢
    rwa [← h]

/-- The cut sum attached to one partition `P` at scale `r`. -/
theorem level (D : Diversity (Fin n)) (P : Fin n → Fin n) {r : ℝ} (hr : 0 < r) :
    ∃ f : Finset (Fin n) → ℝ, IsCutSum f ∧ (∀ S, 0 ≤ f S) ∧
      (∀ S, ¬ Splits P S → f S = 0) ∧
      (∀ S, f S ≤ 2 * D.δ S + 11 * r) ∧
      (∀ S, f S ≤ 11 * n * r) ∧
      (∀ A, Splits P A → ∀ T ⊆ A.image P, T.Nonempty →
        Mdens P (fun S => D.δ S + 5 * r) T ≤ 10 * Real.sqrt n * f A) := by
  classical
  set F : Finset (Fin n) → ℝ := fun S => D.δ S + 5 * r with hF
  have hF0 : ∀ S, 0 ≤ F S := fun S => by have := D.nonneg S; rw [hF]; positivity
  obtain ⟨w, hw0, hw1, hw2⟩ := weight P F (Mdens P F) (Mdens_nonneg hF0)
    (fun T S _ => Mdens_mul_le hF0 T S)
  obtain ⟨g, hg, hg0, hg1, hg2, hg3⟩ := halves P
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    refine ⟨fun _ => 0, IsCutSum.zero, fun _ => le_rfl, fun _ _ => rfl,
      fun S => by have := D.nonneg S; positivity, fun S => by simp, ?_⟩
    rintro A ⟨x, -⟩
    exact x.elim0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Fintype.card_fin] at hw1
  set U : Fin n → Finset (Fin n) := fun l => univ.filter fun x => P x = l with hU
  set e : Finset (Fin n) → ℝ := fun S => ∑ l, w l * (if Cuts (U l) S then (1 : ℝ) else 0) with he
  -- value of `e` on split sets
  have he1 : ∀ S, Splits P S → e S = ∑ l ∈ S.image P, w l := by
    intro S hS
    obtain ⟨x, hx, y, hy, hxy⟩ := hS
    rw [he]; beta_reduce
    rw [← sum_subset (subset_univ (S.image P))]
    · refine sum_congr rfl fun l hl => ?_
      rw [if_pos, mul_one]
      obtain ⟨z, hz, hzl⟩ := mem_image.1 hl
      refine ⟨⟨z, hz, by simp [hU, hzl]⟩, ?_⟩
      by_cases h : P x = l
      · exact ⟨y, hy, by simp [hU]; rw [← h]; exact fun h' => hxy h'.symm⟩
      · exact ⟨x, hx, by simpa [hU] using h⟩
    · intro l _ hl
      rw [if_neg, mul_zero]
      rintro ⟨⟨z, hz, hzl⟩, -⟩
      simp only [hU, mem_filter, mem_univ, true_and] at hzl
      exact hl (mem_image.2 ⟨z, hz, hzl⟩)
  have he0 : ∀ S, ¬ Splits P S → e S = 0 := by
    intro S hS
    rw [he]; beta_reduce
    refine sum_eq_zero fun l _ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨⟨x, hx, hxl⟩, y, hy, hyl⟩
    simp only [hU, mem_filter, mem_univ, true_and] at hxl hyl
    exact hS ⟨x, hx, y, hy, fun h => hyl (h ▸ hxl)⟩
  have hepos : ∀ S, 0 ≤ e S := fun S => sum_nonneg fun l _ =>
    mul_nonneg (hw0 l) (by split_ifs <;> norm_num)
  set f : Finset (Fin n) → ℝ := fun S => 1 / n * e S + r * g S with hf
  have hf0 : ∀ S, ¬ Splits P S → f S = 0 := fun S hS => by
    rw [hf]; beta_reduce; rw [he0 S hS, hg3 S hS]; ring
  refine ⟨f, ?_, ?_, hf0, ?_, ?_, ?_⟩
  · refine IsCutSum.add (IsCutSum.smul ?_ (by positivity)) (hg.smul hr.le)
    exact IsCutSum.sum univ _ fun l _ => (IsCutSum.cut (U l)).smul (hw0 l)
  · intro S
    exact add_nonneg (mul_nonneg (by positivity) (hepos S)) (mul_nonneg hr.le (hg0 S))
  · intro S
    by_cases hS : Splits P S
    · have hne : S.Nonempty := ⟨hS.choose, hS.choose_spec.1⟩
      have h1 := hw1 S hne
      have h2 : 1 / (n : ℝ) * e S ≤ 2 * F S := by
        rw [he1 S hS, one_div, inv_mul_le_iff₀ hn']
        linarith
      have h3 : r * g S ≤ r := mul_le_of_le_one_right hr.le (hg1 S)
      have h4 : F S = D.δ S + 5 * r := rfl
      rw [hf]; beta_reduce
      linarith
    · rw [hf0 S hS]
      have := D.nonneg S
      positivity
  · intro S
    by_cases hS : Splits P S
    · have h1 : ∀ l ∈ S.image P, w l ≤ 10 * n * r := by
        intro l hl
        obtain ⟨z, -, rfl⟩ := mem_image.1 hl
        have h := hw1 {z} (singleton_nonempty z)
        rw [image_singleton, sum_singleton] at h
        have : F {z} = 5 * r := by rw [hF]; beta_reduce; rw [D.singleton]; ring
        rw [this] at h
        linarith
      have h2 : e S ≤ n * (10 * n * r) := by
        rw [he1 S hS]
        refine (sum_le_card_nsmul _ _ _ h1).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := card_le_univ (S.image P)
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have h3 : r * g S ≤ r := mul_le_of_le_one_right hr.le (hg1 S)
      have h4 : 1 / (n : ℝ) * e S ≤ 10 * n * r := by
        rw [one_div, inv_mul_le_iff₀ hn']; exact h2
      have h5 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h6 : r ≤ n * r := le_mul_of_one_le_left hr.le h5
      rw [hf]; beta_reduce
      linarith
    · rw [hf0 S hS]; positivity
  · intro A hA T hTA hT
    have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
    have hM0 := Mdens_nonneg (P := P) hF0 T
    have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    have hfA : f A = 1 / n * e A + r * g A := rfl
    by_cases hcase : Real.sqrt n ≤ T.card
    · -- many classes: the weights see `T`
      have h1 : (T.card : ℝ) / 2 * Mdens P F T ≤ e A := by
        refine (hw2 T).trans ?_
        rw [he1 A hA]
        exact sum_le_sum_of_subset_of_nonneg hTA fun l _ _ => hw0 l
      have h2 : Real.sqrt n / 2 * Mdens P F T ≤ e A :=
        (mul_le_mul_of_nonneg_right (by linarith) hM0).trans h1
      have h3 : 1 / n * e A ≤ f A := by
        rw [hfA]; have := mul_nonneg hr.le (hg0 A); linarith
      have h4 : Real.sqrt n * (1 / n * e A) = e A / Real.sqrt n := by
        rw [eq_div_iff hs0.ne']
        calc Real.sqrt n * (1 / n * e A) * Real.sqrt n
            = (Real.sqrt n * Real.sqrt n) * (1 / n) * e A := by ring
          _ = e A := by rw [hss]; field_simp
      have h5 : Mdens P F T / 2 ≤ e A / Real.sqrt n := by
        rw [le_div_iff₀ hs0]; linarith
      have h6 := mul_le_mul_of_nonneg_left h3 hs0.le
      rw [h4] at h6
      have h7 : 0 ≤ Real.sqrt n * f A := le_trans (div_nonneg (hepos A) hs0.le) h6
      linarith
    · -- few classes: the metric part sees `A`
      push Not at hcase
      obtain ⟨l, hl⟩ := hT
      obtain ⟨z, hz, rfl⟩ := mem_image.1 (hTA hl)
      have h1 := Mdens_mul_le (P := P) hF0 T {z}
      rw [image_singleton, singleton_inter_of_mem hl, card_singleton] at h1
      have h2 : F {z} = 5 * r := by rw [hF]; beta_reduce; rw [D.singleton]; ring
      rw [h2] at h1
      push_cast at h1
      have h3 : 5 * r * (T.card : ℝ) ≤ 5 * r * Real.sqrt n :=
        mul_le_mul_of_nonneg_left hcase.le (by positivity)
      have h4 : r * (1 / 2) ≤ r * g A := mul_le_mul_of_nonneg_left (hg2 A hA) hr.le
      have h5 : r / 2 ≤ f A := by
        rw [hfA]
        have : 0 ≤ 1 / (n : ℝ) * e A := mul_nonneg (by positivity) (hepos A)
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hs0.le
      linarith

end Level

/-! ### Assembly of the upper bound -/
section Upper

theorem log_step {x : ℝ} (hx : 0 < x) :
    Real.log (1 + x) + min x 1 / 2 ≤ Real.log (1 + 4 * x) := by
  have h1 : 0 < (1 + 4 * x) / (1 + x) := by positivity
  have h2 := Real.one_sub_inv_le_log_of_pos h1
  rw [Real.log_div (by positivity) (by positivity)] at h2
  have h3 : min x 1 / 2 ≤ 1 - ((1 + 4 * x) / (1 + x))⁻¹ := by
    rw [inv_div]
    have e : 1 - (1 + x) / (1 + 4 * x) = 3 * x / (1 + 4 * x) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    rcases le_total x 1 with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; linarith
  linarith

theorem sum_mid {a : ℕ → ℝ} (ha : ∀ i, a (i + 1) = 4 * a i) (hpos : ∀ i, 0 < a i) {c : ℝ}
    (hc : 0 < c) (N : ℕ) : ∑ i ∈ range N, (if a i < c then min (a i) 1 else 0) ≤
      2 * Real.log (1 + min (a N) (4 * c)) := by
  induction N with
  | zero =>
    rw [range_zero, sum_empty]
    have : 0 ≤ min (a 0) (4 * c) := le_min (hpos 0).le (by positivity)
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  | succ N ih =>
    rw [sum_range_succ, ha]
    have hN := hpos N
    split_ifs with h
    · have h1 : min (a N) (4 * c) = a N := min_eq_left (by linarith)
      have h2 : min (4 * a N) (4 * c) = 4 * a N := min_eq_left (by linarith)
      rw [h1] at ih
      rw [h2]
      linarith [log_step hN]
    · have h1 : min (a N) (4 * c) ≤ min (4 * a N) (4 * c) := min_le_min_right _ (by linarith)
      have h0 : 0 ≤ min (a N) (4 * c) := le_min hN.le (by positivity)
      have := Real.log_le_log (by linarith) (by linarith : 1 + min (a N) (4 * c) ≤
        1 + min (4 * a N) (4 * c))
      linarith

/-- Two-sided approximation of a diversity by a cut sum, before normalisation. -/
theorem approx {n : ℕ} (hn : 2 ≤ n) (D : Diversity (Fin n)) :
    ∃ (g : Finset (Fin n) → ℝ) (W : ℝ), 0 < W ∧ IsCutSum g ∧
      (∀ S, W * D.δ S ≤ 10 * Real.sqrt n * H n * g S) ∧
      (∀ S, g S ≤ W * ((26 * Real.log (1 + 4 * n) + 13 * (11 + 5 * H n)) * D.δ S)) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- smallest and largest distance
  set pairs : Finset (Fin n × Fin n) := univ.filter fun p => p.1 ≠ p.2 with hpairs
  have hpne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [hpairs]⟩
  obtain ⟨p0, hp0, hmin⟩ := exists_min_image pairs (fun p => D.d p.1 p.2) hpne
  obtain ⟨p1, -, hmax⟩ := exists_max_image pairs (fun p => D.d p.1 p.2) hpne
  set m := D.d p0.1 p0.2 with hm
  set Mx := D.d p1.1 p1.2 with hMx
  have hm0 : 0 < m := D.d_pos (by simpa [hpairs] using hp0)
  have hmd : ∀ x y, x ≠ y → m ≤ D.d x y := fun x y h => hmin (x, y) (by simp [hpairs, h])
  have hMd : ∀ x y, D.d x y ≤ Mx := by
    intro x y
    by_cases h : x = y
    · subst h; rw [D.d_self]; exact D.d_nonneg _ _
    · exact hmax (x, y) (by simp [hpairs, h])
  set r : ℕ → ℝ := fun i => 4 ^ i * (m / 2) with hr
  have hrs : ∀ i, r (i + 1) = 4 * r i := fun i => by rw [hr]; beta_reduce; ring
  have hpos : ∀ i, 0 < r i := fun i => by rw [hr]; positivity
  have hr0 : r 0 = m / 2 := by rw [hr]; simp
  obtain ⟨N, hN⟩ : ∃ N, Mx ≤ r N := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Mx / (m / 2)) (by norm_num : (1 : ℝ) < 4)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hN
    exact hN.le
  have hrmono : ∀ i j, i ≤ j → r i ≤ r j := by
    intro i j hij
    rw [hr]; beta_reduce
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) (by positivity)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, r N / m < Q := exists_nat_gt _
  have hQ0 : (0 : ℝ) < Q := lt_trans (div_pos (hpos N) hm0) hQ
  have hQ0' : 0 < Q := by exact_mod_cast hQ0
  have hQr : ∀ i < N, r i / Q ≤ m := by
    intro i hi
    rw [div_le_iff₀ hQ0]
    rw [div_lt_iff₀ hm0] at hQ
    linarith [hrmono i N hi.le]
  -- the level functions
  choose f hf1 hf2 hf3 hf4 hf5 hf6 using
    fun (σ : Equiv.Perm (Fin n)) (q : ℕ) (i : ℕ) => level D (lab D σ (rad Q (r i) q)) (hpos i)
  set g : Finset (Fin n) → ℝ := fun S =>
    ∑ σ : Equiv.Perm (Fin n), ∑ q ∈ range Q, ∑ i ∈ range N, f σ q i S with hg
  set p : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) with hp
  have hp0' : 0 < p := by rw [hp]; exact_mod_cast Fintype.card_pos
  have hconst : ∀ c : ℝ, ∑ _σ : Equiv.Perm (Fin n), ∑ _q ∈ range Q, c = p * Q * c := by
    intro c
    rw [sum_const, sum_const, card_univ, card_range, nsmul_eq_mul, nsmul_eq_mul, ← hp, mul_assoc]
  refine ⟨g, p * Q, by positivity, ?_, ?_, ?_⟩
  · exact IsCutSum.sum _ _ fun σ _ => IsCutSum.sum _ _ fun q _ => IsCutSum.sum _ _ fun i _ =>
      hf1 σ q i
  · -- lower estimate, pathwise
    intro A
    have hg0 : 0 ≤ g A := sum_nonneg fun σ _ => sum_nonneg fun q _ => sum_nonneg fun i _ =>
      hf2 σ q i A
    by_cases hA : A.card ≤ 1
    · rw [(D.eq_zero_iff A).2 hA, mul_zero]
      have := H_nonneg n
      positivity
    have hpath : ∀ σ : Equiv.Perm (Fin n), ∀ q ∈ range Q,
        D.δ A ≤ H n * ∑ i ∈ range N, 10 * Real.sqrt n * f σ q i A := by
      intro σ q hq
      set P : ℕ → Fin n → Fin n := fun i => lab D σ (rad Q (r i) q) with hP
      have hdiam : ∀ i x y, P i x = P i y → D.d x y ≤ r i := by
        intro i x y hxy
        have hb := rad_bounds (mem_range.1 hq) (hpos i)
        have := lab_diam D σ (by linarith [hpos i] : 0 ≤ rad Q (r i) q) hxy
        linarith
      have hex : ∃ i, i = N ∨ ¬ Splits (P i) A := ⟨N, Or.inl rfl⟩
      set k := Nat.find hex with hk
      have hkN : k ≤ N := Nat.find_le (Or.inl rfl)
      have hbelow : ∀ i < k, Splits (P i) A := by
        intro i hi
        have := Nat.find_min hex hi
        push Not at this
        exact this.2
      obtain ⟨a0, ha0⟩ : A.Nonempty := card_pos.1 (by omega)
      have hbase : ∀ a ∈ A, ∃ b ∈ ({a0} : Finset (Fin n)), D.d a b ≤ r k := by
        intro a ha
        refine ⟨a0, mem_singleton_self _, ?_⟩
        rcases Nat.find_spec hex with h | h
        · rw [hk, h]; exact (hMd a a0).trans hN
        · apply hdiam
          by_contra hne
          exact h ⟨a, ha, a0, ha0, hne⟩
      obtain ⟨B', hB', hδ⟩ := chain D A P r (fun i => 10 * Real.sqrt n * f σ q i A)
        (fun i => by have := hf2 σ q i A; positivity) n
        (fun i => by simpa using card_le_univ (A.image (P i))) k
        (fun i _ => hdiam i)
        (fun i hi T hT hTne => by
          obtain ⟨l, hl⟩ := hTne
          obtain ⟨z, hz, hzl⟩ := mem_image.1 (hT hl)
          obtain ⟨S, hS1, hS2⟩ := Mdens_attained (P := P i) (F := fun S => D.δ S + 5 * r i) (T := T)
            ⟨A, l, mem_inter.2 ⟨hT hl, hl⟩⟩
          refine ⟨S, hS1, ?_⟩
          have e : D.δ S + (r i + r (i + 1)) = D.δ S + 5 * r i := by rw [hrs]; ring
          rw [e, hS2]
          exact mul_le_mul_of_nonneg_right
            (hf6 σ q i A (hbelow i hi) T hT ⟨l, hl⟩) (Nat.cast_nonneg _))
        {a0} hbase
      have hAB : A ⊆ B' := by
        intro a ha
        obtain ⟨b, hb, hab⟩ := hB' a ha
        by_cases h : a = b
        · rwa [h]
        · have := hmd a b h
          rw [hr0] at hab
          linarith
      rw [D.singleton, zero_add] at hδ
      refine (D.mono hAB).trans (hδ.trans (mul_le_mul_of_nonneg_left ?_ (H_nonneg n)))
      refine sum_le_sum_of_subset_of_nonneg (range_mono hkN) fun i _ _ => ?_
      have := hf2 σ q i A
      positivity
    have h1 : ∑ _σ : Equiv.Perm (Fin n), ∑ _q ∈ range Q, D.δ A ≤
        ∑ σ : Equiv.Perm (Fin n), ∑ q ∈ range Q,
          H n * ∑ i ∈ range N, 10 * Real.sqrt n * f σ q i A :=
      sum_le_sum fun σ _ => sum_le_sum fun q hq => hpath σ q hq
    rw [hconst] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hg]; beta_reduce
    simp only [mul_sum]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun q _ => sum_congr rfl fun i _ => ?_
    ring
  · -- upper estimate, in expectation
    intro S
    by_cases hS : S.card ≤ 1
    · have hns : ∀ P : Fin n → Fin n, ¬ Splits P S := by
        rintro P ⟨x, hx, y, hy, hxy⟩
        exact hxy (by rw [card_le_one.1 hS x hx y hy])
      rw [(D.eq_zero_iff S).2 hS, mul_zero, mul_zero]
      refine le_of_eq ?_
      rw [hg]; beta_reduce
      exact sum_eq_zero fun σ _ => sum_eq_zero fun q _ => sum_eq_zero fun i _ =>
        hf3 σ q i S (hns _)
    have hδ0 : 0 < D.δ S := D.pos (by omega)
    have hmS : m ≤ D.δ S := by
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < S.card)
      exact (hmd x y hxy).trans (D.d_le hx hy)
    set a : ℕ → ℝ := fun i => n * r i / D.δ S with ha
    have hpt : ∀ σ q i, f σ q i S ≤ 13 * (D.δ S * (if a i < n then min (a i) 1 else 0)) +
        13 * (if Splits (lab D σ (rad Q (r i) q)) S then r i else 0) := by
      intro σ q i
      have hri := hpos i
      by_cases hsp : Splits (lab D σ (rad Q (r i) q)) S
      · rw [if_pos hsp]
        by_cases hai : a i < n
        · rw [if_pos hai]
          have hlt : r i < D.δ S := by
            rw [ha] at hai; beta_reduce at hai
            rw [div_lt_iff₀ hδ0] at hai
            exact lt_of_mul_lt_mul_left hai hn'.le
          have h4 := hf4 σ q i S
          have h5 := hf5 σ q i S
          rcases le_total (a i) 1 with h | h
          · rw [min_eq_left h]
            have e : D.δ S * a i = n * r i := by rw [ha]; beta_reduce; field_simp
            rw [e]
            have : 0 ≤ n * r i := by positivity
            linarith
          · rw [min_eq_right h]
            linarith
        · rw [if_neg hai]
          have hge : D.δ S ≤ r i := by
            rw [ha] at hai; beta_reduce at hai
            rw [not_lt, le_div_iff₀ hδ0] at hai
            exact le_of_mul_le_mul_left hai hn'
          have h4 := hf4 σ q i S
          linarith
      · rw [hf3 σ q i S hsp, if_neg hsp]
        have : 0 ≤ (if a i < n then min (a i) 1 else 0) := by
          split_ifs
          · refine le_min ?_ zero_le_one
            rw [ha]; positivity
          · exact le_rfl
        positivity
    have hmid : ∑ i ∈ range N, (if a i < n then min (a i) 1 else 0) ≤
        2 * Real.log (1 + 4 * n) := by
      have hapos : ∀ i, 0 < a i := fun i => by have := hpos i; rw [ha]; positivity
      have h := sum_mid (a := a) (fun i => by rw [ha]; beta_reduce; rw [hrs]; ring) hapos hn' N
      refine h.trans ?_
      have h0 : 0 ≤ min (a N) (4 * n) := le_min (hapos N).le (by positivity)
      have := Real.log_le_log (by linarith : 0 < 1 + min (a N) (4 * (n : ℝ)))
        (by linarith [min_le_right (a N) (4 * (n : ℝ))] : 1 + min (a N) (4 * (n : ℝ)) ≤ 1 + 4 * n)
      linarith
    have hckr := ckr_sum D hrs hpos N hQ0' S (fun i hi => (hQr i hi).trans hmS) hδ0
    calc g S ≤ ∑ σ : Equiv.Perm (Fin n), ∑ q ∈ range Q, ∑ i ∈ range N,
          (13 * (D.δ S * (if a i < n then min (a i) 1 else 0)) +
          13 * (if Splits (lab D σ (rad Q (r i) q)) S then r i else 0)) :=
          sum_le_sum fun σ _ => sum_le_sum fun q _ => sum_le_sum fun i _ => hpt σ q i
      _ = p * Q * (13 * (D.δ S * ∑ i ∈ range N, (if a i < n then min (a i) 1 else 0))) +
          13 * ∑ σ : Equiv.Perm (Fin n), ∑ q ∈ range Q, ∑ i ∈ range N,
            (if Splits (lab D σ (rad Q (r i) q)) S then r i else 0) := by
          rw [← hconst]
          simp only [mul_sum, sum_add_distrib]
      _ ≤ p * Q * (13 * (D.δ S * (2 * Real.log (1 + 4 * n)))) +
          13 * (p * Q * ((11 + 5 * H n) * D.δ S)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hckr (by norm_num))
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_left hmid hδ0.le
      _ = _ := by ring

/-- **Upper bound.** Every diversity on `n ≥ 1` points embeds in an `ℓ₁` diversity with distortion
at most `2600 √n (1 + log n)²`. -/
theorem upper_bound {n : ℕ} (hn : 1 ≤ n) (D : Diversity (Fin n)) :
    ∃ (k : ℕ) (φ : Fin n → Fin k → ℝ) (c : ℝ), HasDistortion D φ c ∧
      c ≤ 2600 * Real.sqrt n * (1 + Real.log n) ^ 2 := by
  classical
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · have hn1 : n = 1 := by omega
    subst hn1
    refine ⟨0, fun _ => 0, 1, ⟨1, 1, one_pos, one_pos, by norm_num, fun A => ?_⟩, by norm_num⟩
    have hA : D.δ A = 0 := (D.eq_zero_iff A).2 (by simpa using card_le_univ A)
    rw [hA]
    simp [l1div]
  · obtain ⟨g, W, hW, hg, hlo, hup⟩ := approx h2 D
    obtain ⟨k, φ, hφ⟩ := hg.exists_embedding
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
    have hlog : 0 ≤ Real.log n := Real.log_nonneg hn'
    have hHpos : 0 < H n := lt_of_lt_of_le (by simp [H]) (H_mono hn : H 1 ≤ H n)
    have hHle := H_le_log (n := n)
    have hlog4 : Real.log (1 + 4 * n) ≤ 2 + Real.log n := by
      have e : Real.log 5 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h1 := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h2]; nlinarith
      calc Real.log (1 + 4 * n) ≤ Real.log (5 * n) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 5 + Real.log n := Real.log_mul (by norm_num) (by positivity)
        _ ≤ _ := by linarith
    have hlog4' : 0 ≤ Real.log (1 + 4 * n) := Real.log_nonneg (by linarith)
    set C := 26 * Real.log (1 + 4 * n) + 13 * (11 + 5 * H n) with hC
    have hC0 : 0 < C := by positivity
    have hCle : C ≤ 260 * (1 + Real.log n) := by rw [hC]; linarith
    refine ⟨k, φ, 10 * Real.sqrt n * H n / W * (W * C),
      ⟨10 * Real.sqrt n * H n / W, W * C, by positivity, by positivity, rfl, fun A => ?_⟩, ?_⟩
    · rw [hφ]
      refine ⟨?_, by rw [mul_assoc]; exact hup A⟩
      rw [one_div, inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [hlo A]
    · have e : 10 * Real.sqrt n * H n / W * (W * C) = 10 * Real.sqrt n * (H n * C) := by
        field_simp
      rw [e]
      have h1 : H n * C ≤ (1 + Real.log n) * (260 * (1 + Real.log n)) :=
        mul_le_mul hHle hCle hC0.le (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 10 * Real.sqrt n)
      linarith

end Upper

/-! ### A general construction of diversities -/
section Mk
variable {X : Type*} [DecidableEq X]

/-- A diversity from a monotone set function that is subadditive on intersecting sets. -/
noncomputable def mkDiv (g : Finset X → ℝ) (hmono : ∀ S T, S ⊆ T → g S ≤ g T)
    (hsub : ∀ S T, (S ∩ T).Nonempty → g (S ∪ T) ≤ g S + g T) : Diversity X where
  δ S := if S.card ≤ 1 then 0 else max 1 (g S)
  nonneg S := by
    split_ifs
    · exact le_rfl
    · exact le_trans zero_le_one (le_max_left _ _)
  eq_zero_iff S := by
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]
      exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  triangle A B C hC := by
    have nn : ∀ S : Finset X, 0 ≤ (if S.card ≤ 1 then (0 : ℝ) else max 1 (g S)) := by
      intro S
      split_ifs
      · exact le_rfl
      · exact le_trans zero_le_one (le_max_left _ _)
    by_cases hAB : (A ∪ B).card ≤ 1
    · rw [if_pos hAB]
      exact add_nonneg (nn _) (nn _)
    rw [if_neg hAB]
    obtain ⟨c, hc⟩ := hC
    by_cases hS : (A ∪ C).card ≤ 1
    · have hsubT : A ∪ B ⊆ B ∪ C := by
        intro x hx
        rcases mem_union.1 hx with h | h
        · have : x = c := card_le_one.1 hS x (mem_union_left _ h) c (mem_union_right _ hc)
          exact mem_union_right _ (this ▸ hc)
        · exact mem_union_left _ h
      have hT : ¬ (B ∪ C).card ≤ 1 := fun h => hAB ((card_le_card hsubT).trans h)
      rw [if_pos hS, if_neg hT, zero_add]
      exact max_le_max le_rfl (hmono _ _ hsubT)
    by_cases hT : (B ∪ C).card ≤ 1
    · have hsubS : A ∪ B ⊆ A ∪ C := by
        intro x hx
        rcases mem_union.1 hx with h | h
        · exact mem_union_left _ h
        · have : x = c := card_le_one.1 hT x (mem_union_left _ h) c (mem_union_right _ hc)
          exact mem_union_right _ (this ▸ hc)
      rw [if_neg hS, if_pos hT, add_zero]
      exact max_le_max le_rfl (hmono _ _ hsubS)
    rw [if_neg hS, if_neg hT]
    have h1 : g (A ∪ B) ≤ g (A ∪ C) + g (B ∪ C) :=
      (hmono _ _ (by intro x hx; simp only [mem_union] at hx ⊢; tauto)).trans
        (hsub (A ∪ C) (B ∪ C) ⟨c, mem_inter.2 ⟨mem_union_right _ hc, mem_union_right _ hc⟩⟩)
    have a1 := le_max_left 1 (g (A ∪ C))
    have a2 := le_max_right 1 (g (A ∪ C))
    have b1 := le_max_left 1 (g (B ∪ C))
    have b2 := le_max_right 1 (g (B ∪ C))
    exact max_le (by linarith) (by linarith)

theorem mkDiv_apply {g : Finset X → ℝ} (h1 h2) {S : Finset X} (hS : 2 ≤ S.card) :
    (mkDiv g h1 h2).δ S = max 1 (g S) := by
  show (if S.card ≤ 1 then (0 : ℝ) else max 1 (g S)) = _
  rw [if_neg (by omega)]

end Mk

/-! ### The `ℓ₁` diversity is a cut sum -/
section Rng
variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def rng (u : X → ℝ) (S : Finset X) : ℝ :=
  ⨆ p : {x // x ∈ S} × {x // x ∈ S}, |u p.1 - u p.2|

theorem rng_eq {u : X → ℝ} {S : Finset X} {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (hmax : ∀ z ∈ S, u z ≤ u x) (hmin : ∀ z ∈ S, u y ≤ u z) : rng u S = u x - u y := by
  have hne : Nonempty ({x // x ∈ S} × {x // x ∈ S}) := ⟨⟨⟨x, hx⟩, ⟨x, hx⟩⟩⟩
  unfold rng
  apply le_antisymm
  · refine ciSup_le fun p => ?_
    rw [abs_le]
    have := hmax p.1 p.1.2
    have := hmax p.2 p.2.2
    have := hmin p.1 p.1.2
    have := hmin p.2 p.2.2
    constructor <;> linarith
  · have hb : BddAbove (Set.range fun p : {x // x ∈ S} × {x // x ∈ S} => |u p.1 - u p.2|) :=
      (Set.finite_range _).bddAbove
    have := le_ciSup hb ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact le_trans (le_abs_self _) this

theorem rng_empty (u : X → ℝ) : rng u ∅ = 0 := by
  have : IsEmpty ({x // x ∈ (∅ : Finset X)} × {x // x ∈ (∅ : Finset X)}) :=
    ⟨by rintro ⟨⟨a, ha⟩, _⟩; simp at ha⟩
  exact Real.iSup_of_isEmpty _

theorem rng_cutSum : ∀ (k : ℕ) (u : X → ℝ), (univ.image u).card ≤ k → IsCutSum (rng u) := by
  intro k
  induction k with
  | zero =>
    intro u hu
    have h0 : IsEmpty X := ⟨fun x => by
      have : (univ.image u).Nonempty := ⟨u x, mem_image_of_mem u (mem_univ x)⟩
      have := this.card_pos
      omega⟩
    have e : rng u = fun _ => 0 := by
      funext S
      rw [S.eq_empty_of_isEmpty, rng_empty]
    rw [e]; exact IsCutSum.zero
  | succ k ih =>
    intro u hu
    by_cases h1 : (univ.image u).card ≤ 1
    · have e : rng u = fun _ => 0 := by
        funext S
        rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · exact rng_empty u
        · have hc : ∀ z, u z = u x := fun z => card_le_one.1 h1 _ (mem_image_of_mem u (mem_univ z))
            _ (mem_image_of_mem u (mem_univ x))
          rw [rng_eq hx hx (fun z _ => (hc z).le) (fun z _ => (hc z).ge), sub_self]
      rw [e]; exact IsCutSum.zero
    have hne : (univ.image u).Nonempty := card_pos.1 (by omega)
    set v := (univ.image u).max' hne with hv
    have hvmem : v ∈ univ.image u := max'_mem _ _
    have hvmax : ∀ x, u x ≤ v := fun x => le_max' _ _ (mem_image_of_mem u (mem_univ x))
    have hne' : ((univ.image u).erase v).Nonempty := by
      rw [← card_pos, card_erase_of_mem hvmem]; omega
    set v' := ((univ.image u).erase v).max' hne' with hv'
    have hv'mem : v' ∈ (univ.image u).erase v := max'_mem _ _
    have hv'lt : v' < v := by
      rw [mem_erase] at hv'mem
      obtain ⟨z, -, hz⟩ := mem_image.1 hv'mem.2
      exact lt_of_le_of_ne (hz ▸ hvmax z) hv'mem.1
    have hdich : ∀ x, u x = v ∨ u x ≤ v' := by
      intro x
      by_cases h : u x = v
      · exact Or.inl h
      · exact Or.inr (le_max' _ _ (mem_erase.2 ⟨h, mem_image_of_mem u (mem_univ x)⟩))
    set u' : X → ℝ := fun x => min (u x) v' with hu'
    have himg : univ.image u' ⊆ (univ.image u).erase v := by
      intro z hz
      obtain ⟨x, -, rfl⟩ := mem_image.1 hz
      rcases hdich x with h | h
      · have : u' x = v' := by rw [hu']; beta_reduce; rw [h]; exact min_eq_right hv'lt.le
        rw [this]; exact hv'mem
      · have : u' x = u x := min_eq_left h
        rw [this]
        exact mem_erase.2 ⟨by intro h2; linarith, mem_image_of_mem u (mem_univ x)⟩
    have hcard : (univ.image u').card ≤ k := by
      have := card_le_card himg
      rw [card_erase_of_mem hvmem] at this
      omega
    set U : Finset X := univ.filter fun x => u x = v with hU
    have e : rng u = fun S => rng u' S + (v - v') * (if Cuts U S then (1 : ℝ) else 0) := by
      funext S
      rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [rng_empty, rng_empty, if_neg]
        · ring
        · rintro ⟨⟨x, hx, -⟩, -⟩; simp at hx
      obtain ⟨x, hx, hmax⟩ := exists_max_image S u hS
      obtain ⟨y, hy, hmin⟩ := exists_min_image S u hS
      rw [rng_eq hx hy hmax hmin, rng_eq (u := u') hx hy
        (fun z hz => min_le_min_right _ (hmax z hz)) (fun z hz => min_le_min_right _ (hmin z hz))]
      have hmemU : ∀ z, z ∈ U ↔ u z = v := fun z => by simp [hU]
      rcases hdich x with h | h
      · rcases hdich y with h2 | h2
        · rw [if_neg]
          · rw [hu']; beta_reduce; rw [h, h2]; ring
          · rintro ⟨-, z, hz, hzU⟩
            exact hzU ((hmemU z).2 (le_antisymm (hvmax z) (h2 ▸ hmin z hz)))
        · rw [if_pos ⟨⟨x, hx, (hmemU x).2 h⟩, y, hy, fun hyU => by
            have := (hmemU y).1 hyU; linarith⟩]
          have e1 : u' x = v' := by rw [hu']; beta_reduce; rw [h]; exact min_eq_right hv'lt.le
          have e2 : u' y = u y := min_eq_left h2
          rw [e1, e2, h]; ring
      · rw [if_neg]
        · have e1 : u' x = u x := min_eq_left h
          have e2 : u' y = u y := min_eq_left ((hmin x hx).trans h)
          rw [e1, e2]; ring
        · rintro ⟨⟨z, hz, hzU⟩, -⟩
          have := (hmemU z).1 hzU
          linarith [hmax z hz]
    rw [e]
    exact (ih u' hcard).add ((IsCutSum.cut U).smul (by linarith))

open Classical in
theorem l1div_cutSum {k : ℕ} (φ : X → Fin k → ℝ) :
    IsCutSum (fun S : Finset X => l1div (S.image φ)) := by
  have e : (fun S : Finset X => l1div (S.image φ)) =
      fun S => ∑ i : Fin k, rng (fun x => φ x i) S := by
    funext S
    unfold l1div rng
    refine sum_congr rfl fun i _ => ?_
    let q : {x // x ∈ S} × {x // x ∈ S} →
        {x // x ∈ S.image φ} × {x // x ∈ S.image φ} :=
      fun p => ⟨⟨φ p.1, mem_image_of_mem φ p.1.2⟩, ⟨φ p.2, mem_image_of_mem φ p.2.2⟩⟩
    have hq : Function.Surjective q := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
    rw [← hq.iSup_comp]
  rw [e]
  exact IsCutSum.sum univ _ fun i _ => rng_cutSum _ _ le_rfl

end Rng

/-! ### Lower bound: lines against parabolas -/
section Lower
variable {p : ℕ} [hp : Fact p.Prime]

/-- the curve `y = θ x² + a x + b` passes through `w`. -/
def On (θ : ZMod p) (w ab : ZMod p × ZMod p) : Prop :=
  w.2 = θ * w.1 ^ 2 + ab.1 * w.1 + ab.2

instance (θ : ZMod p) (w ab : ZMod p × ZMod p) : Decidable (On θ w ab) := by
  unfold On; infer_instance

theorem card_on (θ : ZMod p) (w : ZMod p × ZMod p) :
    (univ.filter fun ab => On θ w ab).card = p := by
  have : (univ.filter fun ab => On θ w ab) =
      univ.image (fun a : ZMod p => (a, w.2 - θ * w.1 ^ 2 - a * w.1)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    unfold On
    constructor
    · intro h
      refine ⟨a, rfl, ?_⟩
      rw [h]; ring
    · rintro ⟨a', rfl, rfl⟩
      ring
  rw [this, card_image_of_injective, card_univ, ZMod.card]
  intro a a' h
  exact (Prod.mk.injEq _ _ _ _ ▸ h).1

theorem card_on_two (θ : ZMod p) {w w' : ZMod p × ZMod p} (hw : w ≠ w') :
    (univ.filter fun ab => On θ w ab ∧ On θ w' ab).card ≤ 1 := by
  rw [card_le_one]
  rintro ⟨a, b⟩ h1 ⟨a', b'⟩ h2
  simp only [mem_filter, mem_univ, true_and] at h1 h2
  unfold On at h1 h2
  dsimp only at h1 h2
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  have hx : w.1 ≠ w'.1 := by
    intro h
    apply hw
    ext
    · exact h
    · rw [h1, h1', h]
  have hmul : (a - a') * (w.1 - w'.1) = 0 := by linear_combination (h2 - h1) - (h2' - h1')
  have ha : a = a' := by
    rcases mul_eq_zero.1 hmul with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) hx
  subst ha
  have hb : b = b' := by linear_combination h2 - h1
  rw [hb]

/-- Lines hit a planar set at most twice as often as parabolas do. -/
theorem hit (W : Finset (ZMod p × ZMod p)) :
    (univ.filter fun ab => ∃ w ∈ W, On 0 w ab).card ≤
      2 * (univ.filter fun ab => ∃ w ∈ W, On (1 : ZMod p) w ab).card := by
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp
  set u := W.card with hu
  have hu0 : 0 < u := hW.card_pos
  have hp0 : 0 < p := hp.out.pos
  set Ln := (univ.filter fun ab => ∃ w ∈ W, On (0 : ZMod p) w ab).card with hLn
  set T := univ.filter fun ab => ∃ w ∈ W, On (1 : ZMod p) w ab with hT
  have hL1 : Ln ≤ u * p := by
    have hsub : (univ.filter fun ab => ∃ w ∈ W, On (0 : ZMod p) w ab) ⊆
        W.biUnion fun w => univ.filter fun ab => On (0 : ZMod p) w ab := by
      intro ab hab
      simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hab ⊢
      exact hab
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [sum_congr rfl (fun w _ => card_on 0 w), sum_const, smul_eq_mul]
  have hL2 : Ln ≤ p * p := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod, ZMod.card]
  -- moments of the number of incidences
  set N : ZMod p × ZMod p → ℕ := fun ab => (W.filter fun w => On (1 : ZMod p) w ab).card with hN
  have hN1 : ∑ ab, N ab = u * p := by
    have : ∑ ab, N ab = ∑ w ∈ W, (univ.filter fun ab => On (1 : ZMod p) w ab).card := by
      simp only [hN, card_filter]
      rw [sum_comm]
    rw [this, sum_congr rfl (fun w _ => card_on 1 w), sum_const, smul_eq_mul]
  have hN2 : ∑ ab, N ab ^ 2 ≤ u * p + u * u := by
    have : ∑ ab, N ab ^ 2 = ∑ w ∈ W, ∑ w' ∈ W,
        (univ.filter fun ab => On (1 : ZMod p) w ab ∧ On (1 : ZMod p) w' ab).card := by
      have h1 : ∀ ab, N ab ^ 2 = ∑ w ∈ W, ∑ w' ∈ W,
          (if On (1 : ZMod p) w ab ∧ On (1 : ZMod p) w' ab then 1 else 0) := by
        intro ab
        simp only [hN, card_filter, sq]
        rw [sum_mul_sum]
        refine sum_congr rfl fun w _ => sum_congr rfl fun w' _ => ?_
        by_cases a : On (1 : ZMod p) w ab <;> by_cases b : On (1 : ZMod p) w' ab <;> simp [a, b]
      rw [sum_congr rfl (fun ab _ => h1 ab), sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun w' _ => ?_
      rw [card_filter]
    rw [this]
    have h2 : ∀ w ∈ W, ∑ w' ∈ W,
        (univ.filter fun ab => On (1 : ZMod p) w ab ∧ On (1 : ZMod p) w' ab).card ≤ p + u := by
      intro w hw
      rw [← add_sum_erase W _ hw]
      refine Nat.add_le_add ?_ ?_
      · simp only [and_self]
        exact (card_on 1 w).le
      · refine (sum_le_card_nsmul _ _ 1 fun w' hw' => card_on_two 1 (ne_of_mem_erase hw').symm).trans ?_
        rw [smul_eq_mul, mul_one]
        exact card_le_card (erase_subset _ _)
    refine (sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
    rw [smul_eq_mul]; ring
  have hcs : (u * p) ^ 2 ≤ T.card * (u * p + u * u) := by
    have h1 : ∑ ab ∈ T, N ab = u * p := by
      rw [← hN1]
      refine sum_subset (subset_univ _) fun ab _ hab => ?_
      simp only [hN, card_eq_zero, filter_eq_empty_iff]
      intro w hw hon
      exact hab (by simp only [hT, mem_filter, mem_univ, true_and]; exact ⟨w, hw, hon⟩)
    have h2 : (∑ ab ∈ T, N ab) ^ 2 ≤ T.card * ∑ ab ∈ T, N ab ^ 2 := sq_sum_le_card_mul_sum_sq
    rw [h1] at h2
    refine h2.trans (Nat.mul_le_mul_left _ (le_trans ?_ hN2))
    exact sum_le_sum_of_subset (subset_univ _)
  have hfin : p * p * u ≤ T.card * (p + u) := by
    have : u * (p * p * u) ≤ u * (T.card * (p + u)) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hu0
  have hfin2 : Ln * (p + u) ≤ 2 * T.card * (p + u) := by
    have a1 : Ln * p ≤ u * p * p := Nat.mul_le_mul_right _ hL1
    have a2 : Ln * u ≤ p * p * u := Nat.mul_le_mul_right _ hL2
    nlinarith
  exact Nat.le_of_mul_le_mul_right hfin2 (by omega)

variable {n : ℕ} (e : Option (ZMod p × ZMod p) ↪ Fin n)

/-- The embedded curve `y = θ x² + a x + b`. -/
def curve (θ : ZMod p) (ab : ZMod p × ZMod p) : Finset (Fin n) :=
  univ.image fun x : ZMod p => e (some (x, θ * x ^ 2 + ab.1 * x + ab.2))

theorem mem_curve {θ : ZMod p} {ab : ZMod p × ZMod p} {w : ZMod p × ZMod p} :
    e (some w) ∈ curve e θ ab ↔ On θ w ab := by
  unfold curve On
  simp only [mem_image, mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq, Option.some.injEq]
  constructor
  · rintro ⟨x, rfl⟩; rfl
  · intro h; exact ⟨w.1, by ext <;> simp [h]⟩

theorem exists_of_mem_curve {θ : ZMod p} {ab : ZMod p × ZMod p} {z : Fin n}
    (h : z ∈ curve e θ ab) : ∃ w, z = e (some w) ∧ On θ w ab := by
  unfold curve at h
  obtain ⟨x, -, rfl⟩ := mem_image.1 h
  exact ⟨_, rfl, rfl⟩

theorem root_notMem (θ : ZMod p) (ab : ZMod p × ZMod p) : e none ∉ curve e θ ab := by
  intro h
  obtain ⟨w, hw, -⟩ := exists_of_mem_curve e h
  simpa using e.injective hw

theorem card_curve (θ : ZMod p) (ab : ZMod p × ZMod p) : (curve e θ ab).card = p := by
  unfold curve
  rw [card_image_of_injective, card_univ, ZMod.card]
  intro x y h
  have := e.injective h
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact this.1

/-- Any cut sum gives parabolas (with the root) at least half the total weight of the lines. -/
theorem cutSum_le {f : Finset (Fin n) → ℝ} (hf : IsCutSum f) :
    ∑ ab, f (insert (e none) (curve e 0 ab)) ≤
      2 * ∑ ab, f (insert (e none) (curve e (1 : ZMod p) ab)) := by
  obtain ⟨c, hc, hf⟩ := hf
  simp only [hf]
  rw [sum_comm, sum_comm (s := (univ : Finset (ZMod p × ZMod p)))
    (f := fun ab U => if Cuts U (insert (e none) (curve e (1 : ZMod p) ab)) then c U else 0),
    mul_sum]
  refine sum_le_sum fun U _ => ?_
  set W : Finset (ZMod p × ZMod p) :=
    univ.filter fun w => ¬ (e (some w) ∈ U ↔ e none ∈ U) with hW
  have hcut : ∀ (θ : ZMod p) ab, Cuts U (insert (e none) (curve e θ ab)) ↔ ∃ w ∈ W, On θ w ab := by
    intro θ ab
    constructor
    · rintro ⟨⟨x, hx, hxU⟩, y, hy, hyU⟩
      by_cases hr : e none ∈ U
      · rcases mem_insert.1 hy with rfl | hy
        · exact absurd hr hyU
        · obtain ⟨w, rfl, hw⟩ := exists_of_mem_curve e hy
          exact ⟨w, by simp [hW, hr, hyU], hw⟩
      · rcases mem_insert.1 hx with rfl | hx
        · exact absurd hxU hr
        · obtain ⟨w, rfl, hw⟩ := exists_of_mem_curve e hx
          exact ⟨w, by simp [hW, hr, hxU], hw⟩
    · rintro ⟨w, hwW, hw⟩
      have hmem : e (some w) ∈ insert (e none) (curve e θ ab) :=
        mem_insert_of_mem ((mem_curve e).2 hw)
      have hroot : e none ∈ insert (e none) (curve e θ ab) := mem_insert_self _ _
      simp only [hW, mem_filter, mem_univ, true_and] at hwW
      by_cases hr : e none ∈ U
      · exact ⟨⟨_, hroot, hr⟩, _, hmem, fun h => hwW (by simp [hr, h])⟩
      · exact ⟨⟨_, hmem, by by_contra h; exact hwW (by simp [hr, h])⟩, _, hroot, hr⟩
  simp only [hcut]
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hc U)
  exact_mod_cast hit W

/-- The largest number of points of `S` on one line. -/
noncomputable def lineMax (S : Finset (Fin n)) : ℝ :=
  (univ : Finset (ZMod p × ZMod p)).sup' ⟨(0, 0), mem_univ _⟩
    fun ab => ((S ∩ curve e 0 ab).card : ℝ)

theorem lineMax_mono (S T : Finset (Fin n)) (h : S ⊆ T) : lineMax e S ≤ lineMax e T := by
  unfold lineMax
  refine sup'_le _ _ fun ab hab => ?_
  refine le_trans ?_ (le_sup' (f := fun ab => ((T ∩ curve e 0 ab).card : ℝ)) hab)
  exact_mod_cast card_le_card (inter_subset_inter_right h)

theorem lineMax_union (S T : Finset (Fin n)) : lineMax e (S ∪ T) ≤ lineMax e S + lineMax e T := by
  unfold lineMax
  refine sup'_le _ _ fun ab hab => ?_
  have h1 := le_sup' (f := fun ab => ((S ∩ curve e 0 ab).card : ℝ)) hab
  have h2 := le_sup' (f := fun ab => ((T ∩ curve e 0 ab).card : ℝ)) hab
  have h3 : (((S ∪ T) ∩ curve e 0 ab).card : ℝ) ≤
      ((S ∩ curve e 0 ab).card : ℝ) + ((T ∩ curve e 0 ab).card : ℝ) := by
    rw [union_inter_distrib_right]
    exact_mod_cast card_union_le _ _
  linarith

/-- The line diversity. -/
noncomputable def lineDiv : Diversity (Fin n) :=
  mkDiv (lineMax e) (lineMax_mono e) fun S T _ => lineMax_union e S T

theorem lineDiv_line (ab : ZMod p × ZMod p) :
    (p : ℝ) ≤ (lineDiv e).δ (insert (e none) (curve e 0 ab)) := by
  have hcard : (insert (e none) (curve e 0 ab)).card = p + 1 := by
    rw [card_insert_of_notMem (root_notMem e 0 ab), card_curve]
  have h2 := hp.out.two_le
  rw [lineDiv, mkDiv_apply _ _ (by omega)]
  refine le_trans ?_ (le_max_right _ _)
  unfold lineMax
  refine le_trans ?_ (le_sup' (f := fun ab' =>
    ((insert (e none) (curve e 0 ab) ∩ curve e 0 ab').card : ℝ)) (mem_univ ab))
  rw [inter_eq_right.2 (subset_insert _ _), card_curve]

theorem lineDiv_parabola (ab : ZMod p × ZMod p) :
    (lineDiv e).δ (insert (e none) (curve e (1 : ZMod p) ab)) ≤ 2 := by
  have hcard : (insert (e none) (curve e (1 : ZMod p) ab)).card = p + 1 := by
    rw [card_insert_of_notMem (root_notMem e 1 ab), card_curve]
  have h2 := hp.out.two_le
  rw [lineDiv, mkDiv_apply _ _ (by omega)]
  refine max_le (by norm_num) ?_
  unfold lineMax
  refine sup'_le _ _ fun cd _ => ?_
  have : (insert (e none) (curve e (1 : ZMod p) ab) ∩ curve e 0 cd).card ≤ 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 hcon
    have key : ∀ t ∈ insert (e none) (curve e (1 : ZMod p) ab) ∩ curve e 0 cd,
        ∃ w, t = e (some w) ∧ On (1 : ZMod p) w ab ∧ On 0 w cd := by
      intro t ht
      rw [mem_inter] at ht
      obtain ⟨w, rfl, hw⟩ := exists_of_mem_curve e ht.2
      refine ⟨w, rfl, ?_, hw⟩
      rcases mem_insert.1 ht.1 with h | h
      · exact absurd (e.injective h) (by simp)
      · exact (mem_curve e).1 h
    obtain ⟨w1, rfl, a1, b1⟩ := key x hx
    obtain ⟨w2, rfl, a2, b2⟩ := key y hy
    obtain ⟨w3, rfl, a3, b3⟩ := key z hz
    unfold On at a1 a2 a3 b1 b2 b3
    have ne : ∀ {w w' : ZMod p × ZMod p}, w.2 = 0 * w.1 ^ 2 + cd.1 * w.1 + cd.2 →
        w'.2 = 0 * w'.1 ^ 2 + cd.1 * w'.1 + cd.2 → e (some w) ≠ e (some w') → w.1 ≠ w'.1 := by
      intro w w' h h' hne heq
      apply hne
      have : w = w' := by ext; exacts [heq, by rw [h, h', heq]]
      rw [this]
    have n12 := ne b1 b2 hxy
    have n13 := ne b1 b3 hxz
    have n23 := ne b2 b3 hyz
    have e12 : (w1.1 - w2.1) * (w1.1 + w2.1 + ab.1 - cd.1) = 0 := by
      linear_combination (b1 - a1) - (b2 - a2)
    have e13 : (w1.1 - w3.1) * (w1.1 + w3.1 + ab.1 - cd.1) = 0 := by
      linear_combination (b1 - a1) - (b3 - a3)
    have f12 := (mul_eq_zero.1 e12).resolve_left (sub_ne_zero.2 n12)
    have f13 := (mul_eq_zero.1 e13).resolve_left (sub_ne_zero.2 n13)
    exact n23 (by linear_combination f12 - f13)
  exact_mod_cast this

/-- Every `ℓ₁` embedding of the line diversity has distortion at least `p/4`. -/
theorem lineDiv_distortion {k : ℕ} {φ : Fin n → Fin k → ℝ} {c : ℝ}
    (h : HasDistortion (lineDiv e) φ c) : (p : ℝ) / 4 ≤ c := by
  classical
  obtain ⟨c₁, c₂, h1, h2, rfl, h⟩ := h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  set f : Finset (Fin n) → ℝ := fun S => l1div (S.image φ) with hf
  have hcs := cutSum_le e (f := f) (by
    have := l1div_cutSum φ
    convert this)
  have hl : ∀ ab, (p : ℝ) / c₁ ≤ f (insert (e none) (curve e 0 ab)) := by
    intro ab
    have := (h (insert (e none) (curve e 0 ab))).1
    refine le_trans ?_ (le_trans this (le_of_eq ?_))
    · rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (lineDiv_line e ab) h1.le
    · rw [hf]
  have hu : ∀ ab, f (insert (e none) (curve e (1 : ZMod p) ab)) ≤ c₂ * 2 := by
    intro ab
    have := (h (insert (e none) (curve e (1 : ZMod p) ab))).2
    refine le_trans (le_of_eq ?_) (this.trans
      (mul_le_mul_of_nonneg_left (lineDiv_parabola e ab) h2.le))
    rw [hf]
  have hcardN : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have s1 : (p * p : ℝ) * (p / c₁) ≤ ∑ ab, f (insert (e none) (curve e 0 ab)) := by
    have := card_nsmul_le_sum (univ : Finset (ZMod p × ZMod p)) _ _ (fun ab _ => hl ab)
    rw [card_univ, hcardN, nsmul_eq_mul] at this
    push_cast at this
    exact this
  have s2 : ∑ ab, f (insert (e none) (curve e (1 : ZMod p) ab)) ≤ (p * p : ℝ) * (c₂ * 2) := by
    have := sum_le_card_nsmul (univ : Finset (ZMod p × ZMod p)) _ _ (fun ab _ => hu ab)
    rw [card_univ, hcardN, nsmul_eq_mul] at this
    push_cast at this
    exact this
  have s3 : (p * p : ℝ) * (p / c₁) ≤ (p * p : ℝ) * (4 * c₂) := by linarith
  have s4 : (p : ℝ) / c₁ ≤ 4 * c₂ := le_of_mul_le_mul_left s3 (by positivity)
  rw [div_le_iff₀ h1] at s4
  linarith

end Lower

/-- **Lower bound.** For every `n ≥ 2` some diversity on `n` points has no `ℓ₁` embedding of
distortion below `√n / 8`. -/
theorem lower_bound {n : ℕ} (hn : 2 ≤ n) : ∃ D : Diversity (Fin n),
    ∀ (k : ℕ) (φ : Fin n → Fin k → ℝ) (c : ℝ), HasDistortion D φ c → Real.sqrt n / 8 ≤ c := by
  classical
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · refine ⟨mkDiv (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ => by norm_num), ?_⟩
    rintro k φ c ⟨c₁, c₂, h1, h2, rfl, h⟩
    have hc : 2 ≤ (univ : Finset (Fin n)).card := by simpa using hn
    obtain ⟨a, b⟩ := h univ
    rw [mkDiv_apply _ _ hc, max_eq_left (by norm_num), mul_one] at a b
    have hab := a.trans b
    rw [div_le_iff₀ h1] at hab
    have hs : Real.sqrt n ≤ 8 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (n : ℝ) ≤ 5 := by exact_mod_cast h5.le
      linarith
    linarith
  · set m := Nat.sqrt (n - 1) with hm
    have hm2 : 2 ≤ m := by rw [hm, Nat.le_sqrt]; omega
    obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
    have : Fact p.Prime := ⟨hp⟩
    have hpm : p ≤ m := by omega
    have hsq : m * m ≤ n - 1 := Nat.sqrt_le (n - 1)
    have hpp : p * p ≤ m * m := Nat.mul_le_mul hpm hpm
    have hcard : Fintype.card (Option (ZMod p × ZMod p)) ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_fin]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨lineDiv e, fun k φ c h => ?_⟩
    have h1 := lineDiv_distortion e h
    have h2 : n - 1 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (n - 1)
    have h3 : n ≤ (2 * p) * (2 * p) := by
      have : m + 1 ≤ 2 * p := by omega
      have := Nat.mul_le_mul this this
      omega
    have h4 : Real.sqrt n ≤ 2 * p := by
      rw [Real.sqrt_le_left (by positivity), sq]
      exact_mod_cast h3
    linarith

/-! ### Embeddings that only see the induced metric -/

/-- `f` is an admissible distortion bound for embeddings determined by the induced metric alone:
one map per metric must work for every diversity inducing that metric. -/
def MetricOnlyBound (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin n → Fin n → ℝ, ∃ (k : ℕ) (φ : Fin n → Fin k → ℝ),
    ∀ D : Diversity (Fin n), (∀ x y, D.d x y = d x y) →
      ∃ c, HasDistortion D φ c ∧ c ≤ f n

/-- Collapse `Z` to the point `z`. -/
def collapse {n : ℕ} (Z : Finset (Fin n)) (z x : Fin n) : Fin n := if x ∈ Z then z else x

/-- The diversity in which `Z` is cheap and everything else is expensive. -/
noncomputable def cheap {n : ℕ} (Z : Finset (Fin n)) (z : Fin n) : Diversity (Fin n) :=
  mkDiv (fun S => ((S.image (collapse Z z)).card : ℝ) - 1)
    (fun S T h => by
      have := card_le_card (image_subset_image (f := collapse Z z) h)
      have : ((S.image (collapse Z z)).card : ℝ) ≤ ((T.image (collapse Z z)).card : ℝ) := by
        exact_mod_cast this
      linarith)
    (fun S T h => by
      obtain ⟨x, hx⟩ := h
      rw [mem_inter] at hx
      have h1 := card_union_add_card_inter (S.image (collapse Z z)) (T.image (collapse Z z))
      rw [← image_union] at h1
      have h2 : 1 ≤ (S.image (collapse Z z) ∩ T.image (collapse Z z)).card :=
        card_pos.2 ⟨collapse Z z x, mem_inter.2
          ⟨mem_image_of_mem _ hx.1, mem_image_of_mem _ hx.2⟩⟩
      have h3 : (((S ∪ T).image (collapse Z z)).card : ℝ) + 1 ≤
          ((S.image (collapse Z z)).card : ℝ) + ((T.image (collapse Z z)).card : ℝ) := by
        have : ((S ∪ T).image (collapse Z z)).card + 1 ≤
          (S.image (collapse Z z)).card + (T.image (collapse Z z)).card := by omega
        exact_mod_cast this
      linarith)

theorem cheap_d {n : ℕ} (Z : Finset (Fin n)) (z x y : Fin n) :
    (cheap Z z).d x y = if x = y then 0 else 1 := by
  split_ifs with h
  · subst h; exact Diversity.d_self _ _
  · show (cheap Z z).δ {x, y} = 1
    have hc : ({x, y} : Finset (Fin n)).card = 2 := card_pair h
    rw [cheap, mkDiv_apply _ _ hc.ge]
    refine max_eq_left ?_
    have : (({x, y} : Finset (Fin n)).image (collapse Z z)).card ≤ 2 := card_image_le.trans hc.le
    have : ((({x, y} : Finset (Fin n)).image (collapse Z z)).card : ℝ) ≤ 2 := by exact_mod_cast this
    linarith

theorem cheap_self {n : ℕ} {Z : Finset (Fin n)} {z : Fin n} (h2 : 2 ≤ Z.card) :
    (cheap Z z).δ Z = 1 := by
  rw [cheap, mkDiv_apply _ _ h2]
  refine max_eq_left ?_
  have : (Z.image (collapse Z z)).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    simp [collapse, hx, hy]
  have : ((Z.image (collapse Z z)).card : ℝ) ≤ 1 := by exact_mod_cast this
  linarith

theorem cheap_disjoint {n : ℕ} {Z S : Finset (Fin n)} {z : Fin n} (h : Disjoint Z S)
    (h2 : 2 ≤ S.card) : (S.card : ℝ) - 1 ≤ (cheap Z z).δ S := by
  rw [cheap, mkDiv_apply _ _ h2]
  refine le_trans (le_of_eq ?_) (le_max_right _ _)
  have : S.image (collapse Z z) = S := by
    ext x
    rw [mem_image]
    have hns : ∀ y ∈ S, y ∉ Z := fun y hy hyZ => disjoint_left.1 h hyZ hy
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [collapse, if_neg (hns y hy)]; exact hy
    · intro hx
      exact ⟨x, hx, by rw [collapse, if_neg (hns x hx)]⟩
  rw [this]

/-- **Any** embedding that sees only the induced metric has distortion at least `n/2 - 1`
(here `n = 2m`). -/
theorem metricOnly_lower {f : ℕ → ℝ} (hf : MetricOnlyBound f) {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) - 1 ≤ f (2 * m) := by
  classical
  obtain ⟨k, φ, hφ⟩ := hf (2 * m) (by omega) (fun x y => if x = y then 0 else 1)
  set A : Finset (Fin (2 * m)) := univ.filter fun i => i.1 < m with hA
  set B : Finset (Fin (2 * m)) := univ.filter fun i => ¬ i.1 < m with hB
  have hAc : A.card = m := by
    have : A = univ.image (fun i : Fin m => (⟨i.1, by omega⟩ : Fin (2 * m))) := by
      ext i
      simp only [hA, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h; exact ⟨⟨i.1, h⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.2
    rw [this, card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j hij
    simpa [Fin.ext_iff] using hij
  have hABc : A.card + B.card = 2 * m := by
    rw [hA, hB, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hBc : B.card = m := by omega
  have hdisj : Disjoint A B := disjoint_filter_filter_not _ _ _
  obtain ⟨c, ⟨c₁, c₂, h1, h2, hc, h⟩, hcf⟩ := hφ (cheap A ⟨0, by omega⟩) (cheap_d A _)
  obtain ⟨c', ⟨c₁', c₂', h1', h2', hc', h'⟩, hcf'⟩ := hφ (cheap B ⟨0, by omega⟩) (cheap_d B _)
  set a := l1div (A.image φ) with ha
  set b := l1div (B.image φ) with hb
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  -- `A` cheap, `B` expensive
  have e1 : a ≤ c₂ := by
    have := (h A).2
    rwa [cheap_self (by omega), mul_one] at this
  have e2 : (m : ℝ) - 1 ≤ c₁ * b := by
    have h3 := (h B).1
    have h4 := cheap_disjoint (z := ⟨0, by omega⟩) hdisj (by omega : 2 ≤ B.card)
    rw [hBc] at h4
    rw [one_div, inv_mul_eq_div, div_le_iff₀ h1] at h3
    linarith
  -- `B` cheap, `A` expensive
  have e3 : b ≤ c₂' := by
    have := (h' B).2
    rwa [cheap_self (by omega), mul_one] at this
  have e4 : (m : ℝ) - 1 ≤ c₁' * a := by
    have h3 := (h' A).1
    have h4 := cheap_disjoint (z := ⟨0, by omega⟩) hdisj.symm (by omega : 2 ≤ A.card)
    rw [hAc] at h4
    rw [one_div, inv_mul_eq_div, div_le_iff₀ h1'] at h3
    linarith
  have hb0 : 0 < b := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos h1.le hcon
    linarith
  have ha0 : 0 < a := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos h1'.le hcon
    linarith
  rcases le_total b a with hba | hab
  · have : (m : ℝ) - 1 ≤ c := by
      rw [hc]
      calc (m : ℝ) - 1 ≤ c₁ * b := e2
        _ ≤ c₁ * c₂ := mul_le_mul_of_nonneg_left (hba.trans e1) h1.le
    linarith
  · have : (m : ℝ) - 1 ≤ c' := by
      rw [hc']
      calc (m : ℝ) - 1 ≤ c₁' * a := e4
        _ ≤ c₁' * c₂' := mul_le_mul_of_nonneg_left (hab.trans e3) h1'.le
    linarith

/-- **The Bryant–Tupper induced-metric conjecture is false**: no `O(√n)` bound holds for
embeddings based solely on the induced metric. -/
theorem induced_metric_conjecture_false :
    ¬ ∃ C : ℝ, MetricOnlyBound fun n => C * Real.sqrt n := by
  rintro ⟨C, hC⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (max (C + 1) 2)
  have hK2 : (2 : ℝ) < K := lt_of_le_of_lt (le_max_right _ _) hK
  have hKC : C + 1 < K := lt_of_le_of_lt (le_max_left _ _) hK
  have hm : 2 ≤ 2 * K ^ 2 := by
    have : 2 < K := by exact_mod_cast hK2
    nlinarith
  have h := metricOnly_lower hC (m := 2 * K ^ 2) hm
  have e : ((2 * (2 * K ^ 2) : ℕ) : ℝ) = (2 * K) ^ 2 := by push_cast; ring
  rw [e, Real.sqrt_sq (by positivity)] at h
  push_cast at h
  nlinarith

/-- **Answer to the open problem**, up to a `log²` factor: the optimal distortion for diversities
on `n ≥ 2` points lies between `√n / 8` and `2600 √n (1 + log n)²`. -/
theorem optimal_distortion {n : ℕ} (hn : 2 ≤ n) :
    (∀ D : Diversity (Fin n), ∃ (k : ℕ) (φ : Fin n → Fin k → ℝ) (c : ℝ),
      HasDistortion D φ c ∧ c ≤ 2600 * Real.sqrt n * (1 + Real.log n) ^ 2) ∧
    (∃ D : Diversity (Fin n), ∀ (k : ℕ) (φ : Fin n → Fin k → ℝ) (c : ℝ),
      HasDistortion D φ c → Real.sqrt n / 8 ≤ c) :=
  ⟨fun D => upper_bound (by omega) D, lower_bound hn⟩

/-- `f` is a valid answer to the problem "find `f(n)` such that every `n`-point diversity has an
`ℓ₁` embedding of distortion at most `f(n)`". -/
def Valid (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ D : Diversity (Fin n), ∃ (k : ℕ) (φ : Fin n → Fin k → ℝ) (c : ℝ),
    HasDistortion D φ c ∧ c ≤ f n

theorem valid_sqrt_log : Valid fun n => 2600 * Real.sqrt n * (1 + Real.log n) ^ 2 :=
  fun _ hn D => upper_bound (by omega) D

theorem Valid.sqrt_le {f : ℕ → ℝ} (hf : Valid f) {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt n / 8 ≤ f n := by
  obtain ⟨D, hD⟩ := lower_bound hn
  obtain ⟨k, φ, c, h, hc⟩ := hf n hn D
  exact (hD k φ c h).trans hc

/-- The `O(log n)` distortion, "not ruled out yet" in the source, is impossible; so is any fixed
power of `log n`. -/
theorem not_valid_polylog (C : ℝ) (j : ℕ) : ¬ Valid fun n => C * Real.log n ^ j := by
  intro h
  have hlit := (isLittleO_log_rpow_rpow_atTop (j : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hb := hlit.bound (by positivity : (0 : ℝ) < 1 / (16 * (|C| + 1)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hb
  set n := max N 2 with hn
  have h1 := hN n (le_max_left _ _)
  have h2 := h.sqrt_le (le_max_right N 2)
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  simp only [Function.comp, Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (pow_nonneg hlog j), abs_of_nonneg (Real.sqrt_nonneg _)] at h1
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have h3 : C * Real.log n ^ j ≤ (|C| + 1) * Real.log n ^ j :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (pow_nonneg hlog j)
  have h4 : (|C| + 1) * Real.log n ^ j ≤ (|C| + 1) * (1 / (16 * (|C| + 1)) * Real.sqrt n) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : (|C| + 1) * (1 / (16 * (|C| + 1)) * Real.sqrt n) = Real.sqrt n / 16 := by
    have : (0 : ℝ) < |C| + 1 := by positivity
    field_simp
  rw [← hn] at h2
  linarith

end DiversityL1
