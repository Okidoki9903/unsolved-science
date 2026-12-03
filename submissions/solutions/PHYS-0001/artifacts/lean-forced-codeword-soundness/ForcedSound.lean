import Mathlib

/-!
# Soundness of forced-position candidates for template-lifted X checks

Setting: a template lift over a finite additive abelian group `G`. Base columns `U`, base
X rows `I` with supports `XS : I → Finset U` and voltages `e : I → U → G`. The lifted X check
`(i, g)` has support `{(u, g + e i u) | u ∈ XS i}` on the lifted qubits `U × G`.

A candidate is a set of base columns `S` with one position `p u : G` per column; its vector
`vec S p` is `1` at `(u, p u)` for `u ∈ S`.

Key identity (`HX_mulVec_vec_apply`): entry `(i, g)` of `HX *ᵥ vec S p` is the number (mod 2)
of `u ∈ XS i ∩ S` with `p u - e i u = g`.

* `HX_mulVec_vec_eq_zero_of_even` : if all these counts are even, `HX *ᵥ vec S p = 0`.
* `HX_mulVec_vec_eq_zero_of_pairs` : rows meeting `S` in 0 columns, in a pair `{u, v}` with
  `p u - e i u = p v - e i v`, or in two disjoint such pairs, give `HX *ᵥ vec S p = 0`.
* `HX_mulVec_vec_eq_zero` : the 0-or-2 overlap version.
-/

open Matrix

namespace ForcedSound

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {U : Type*} [Fintype U] [DecidableEq U]
variable {I : Type*}

/-- Lifted X parity-check matrix. -/
def HX (XS : I → Finset U) (e : I → U → G) : Matrix (I × G) (U × G) (ZMod 2) :=
  fun c q => if q.1 ∈ XS c.1 ∧ q.2 = c.2 + e c.1 q.1 then 1 else 0

/-- Candidate vector: `1` at `(u, p u)` for `u ∈ S`. -/
def vec (S : Finset U) (p : U → G) : U × G → ZMod 2 :=
  fun q => if q.1 ∈ S ∧ q.2 = p q.1 then 1 else 0

/-- Entry `(i, g)` of the syndrome counts `u ∈ XS i ∩ S` with `p u - e i u = g`. -/
theorem HX_mulVec_vec_apply (XS : I → Finset U) (e : I → U → G) (S : Finset U) (p : U → G)
    (i : I) (g : G) :
    (HX XS e *ᵥ vec S p) (i, g) =
      (((XS i ∩ S).filter (fun u => p u - e i u = g)).card : ZMod 2) := by
  have hinner : ∀ u : U, (∑ x : G, HX XS e (i, g) (u, x) * vec S p (u, x)) =
      if u ∈ XS i ∩ S ∧ p u - e i u = g then 1 else 0 := by
    intro u
    have hg : (p u - e i u = g) ↔ p u = g + e i u := sub_eq_iff_eq_add
    by_cases hu : u ∈ XS i ∩ S
    · rw [Finset.mem_inter] at hu
      rw [Finset.sum_eq_single (p u)]
      · by_cases h : p u = g + e i u
        · simp [HX, vec, hu.1, hu.2, h]
        · simp [HX, vec, h, hg]
      · intro x _ hx
        simp [vec, hx]
      · simp
    · simp only [show ¬(u ∈ XS i ∩ S ∧ p u - e i u = g) from fun h => hu h.1, ite_false]
      apply Finset.sum_eq_zero
      intro x _
      rw [Finset.mem_inter] at hu
      by_cases h1 : u ∈ XS i
      · have h2 : u ∉ S := fun h => hu ⟨h1, h⟩
        simp [vec, h2]
      · simp [HX, h1]
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [hinner]
  rw [Finset.sum_boole]
  congr 2
  ext u
  simp

/-- General soundness: if for every row `i` and shift `g` the number of `u ∈ XS i ∩ S` with
`p u - e i u = g` is even, then `vec S p` is in the kernel of `HX`. -/
theorem HX_mulVec_vec_eq_zero_of_even (XS : I → Finset U) (e : I → U → G) (S : Finset U)
    (p : U → G)
    (heven : ∀ i g, Even ((XS i ∩ S).filter (fun u => p u - e i u = g)).card) :
    HX XS e *ᵥ vec S p = 0 := by
  funext c
  obtain ⟨i, g⟩ := c
  rw [HX_mulVec_vec_apply, Pi.zero_apply, ZMod.natCast_eq_zero_iff_even]
  exact heven i g

omit [Fintype G] [Fintype U] in
/-- A pair with equal shifts contributes an even count for every `g`. -/
theorem even_card_filter_pair {G : Type*} [DecidableEq G] (f : U → G) {u v : U} (huv : u ≠ v) (hf : f u = f v) (g : G) :
    Even (({u, v} : Finset U).filter (fun w => f w = g)).card := by
  by_cases h : f u = g
  · have h' : f v = g := hf ▸ h
    rw [Finset.filter_true_of_mem (by simp [h, h']), Finset.card_pair huv]
    exact even_two
  · have h' : ¬ f v = g := hf ▸ h
    rw [Finset.filter_false_of_mem (by simp [h, h'])]
    simp

/-- Pairing version: every row meets `S` in nothing, in one balanced pair, or in two disjoint
balanced pairs (a pair `{u, v}` is balanced if `p u - e i u = p v - e i v`). -/
theorem HX_mulVec_vec_eq_zero_of_pairs (XS : I → Finset U) (e : I → U → G) (S : Finset U)
    (p : U → G)
    (hrow : ∀ i,
      XS i ∩ S = ∅ ∨
      (∃ u v, u ≠ v ∧ XS i ∩ S = {u, v} ∧ p u - e i u = p v - e i v) ∨
      (∃ u₁ v₁ u₂ v₂, u₁ ≠ v₁ ∧ u₂ ≠ v₂ ∧ Disjoint ({u₁, v₁} : Finset U) {u₂, v₂} ∧
        XS i ∩ S = {u₁, v₁} ∪ {u₂, v₂} ∧
        p u₁ - e i u₁ = p v₁ - e i v₁ ∧ p u₂ - e i u₂ = p v₂ - e i v₂)) :
    HX XS e *ᵥ vec S p = 0 := by
  apply HX_mulVec_vec_eq_zero_of_even
  intro i g
  rcases hrow i with h | ⟨u, v, huv, h, hp⟩ | ⟨u₁, v₁, u₂, v₂, h1, h2, hd, h, hp1, hp2⟩
  · rw [h]; simp
  · rw [h]
    exact even_card_filter_pair (fun w => p w - e i w) huv hp g
  · rw [h, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hd)]
    exact (even_card_filter_pair (fun w => p w - e i w) h1 hp1 g).add
      (even_card_filter_pair (fun w => p w - e i w) h2 hp2 g)

/-- Main soundness theorem (0-or-2 overlaps): if every row meets `S` in 0 or 2 columns, and
every 2-overlap `{u, v}` is balanced, then `HX *ᵥ vec S p = 0`. -/
theorem HX_mulVec_vec_eq_zero (XS : I → Finset U) (e : I → U → G) (S : Finset U) (p : U → G)
    (hcard : ∀ i, (XS i ∩ S).card = 0 ∨ (XS i ∩ S).card = 2)
    (hpair : ∀ i u v, u ≠ v → XS i ∩ S = {u, v} → p u - e i u = p v - e i v) :
    HX XS e *ᵥ vec S p = 0 := by
  apply HX_mulVec_vec_eq_zero_of_pairs
  intro i
  rcases hcard i with h | h
  · exact Or.inl (Finset.card_eq_zero.mp h)
  · obtain ⟨u, v, huv, huv'⟩ := Finset.card_eq_two.mp h
    exact Or.inr (Or.inl ⟨u, v, huv, huv', hpair i u v huv huv'⟩)

end ForcedSound
