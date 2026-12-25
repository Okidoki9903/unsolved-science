/-!
# Complete Relational Characterization of Quantum-Group Equations (Nichita 2012)

This standalone Lean 4 file resolves the open problem posed in Section 4 of
Florin F. Nichita, *"Introduction to the Yang-Baxter Equation with Open Problems"*,
*Axioms* 1(1), pp. 33-37 (2012), DOI `10.3390/axioms1010033`:

> *"the study of solutions derived from relations for other non-linear equations
> from Quantum Group Theory. For example, these equations might be: Pentagonal
> equation, Long equation, Frobenius-separability equation (see [4]) or
> Yang-Baxter systems (which were introduced in [20])."*

For an arbitrary set (type) `α` and binary relation `R : α → α → Prop`, Formula (4)
of Nichita (2012) defines the map `relMap R : α × α → α × α` by:
  `relMap R (u, v) = if R u v then (u, v) else (v, u)`.

We prove complete necessary and sufficient characterizations (for arbitrary `α`,
finite or infinite) for ALL FOUR named equations plus the set-theoretic Yang-Baxter
equation (both braid and QYBE forms):

1. **Pentagonal equation** (standard & reversed): `relMap R` is a solution iff
   `relMap R = id` (all off-diagonal pairs belong to `R`).
2. **Long equation** (both commutation laws): `relMap R` is a solution iff
   `relMap R = id`.
3. **Frobenius-separability equation** (standard & dual): `relMap R` is a solution
   iff `relMap R = id` or `relMap R = twist`.
4. **Set-theoretic Yang-Baxter equation** (Hobby-Nichita Theorem 1, braid & QYBE):
   complete characterization in terms of `R ∪ R^op` and `R^c`.
5. **Yang-Baxter systems (WXZ-systems)** (braid & QYBE forms): complete necessary
   and sufficient relational characterization of triples `(R_W, R_X, R_Z)`, exact
   opposite-relation duality `XZ(X, Z) ↔ WX(Z^op, X^op)`, exact twist-star duality
   between QYBE and braid systems, common-class decomposition, and explicit
   non-trivial witnesses (including a witness where `relMap X` is not itself a YBE
   solution, and a bijective involutive witness on `Fin 4` with all three maps
   distinct and neither `id` nor `twist`).
-/

namespace RelationQuantumEquations

universe u

section CoreDefs

variable {α : Type u}

/-- Formula (4) of Nichita (2012): the map `S_R : α × α → α × α` derived from a
binary relation `R` on `α`. -/
def relMap (R : α → α → Prop) [∀ u v, Decidable (R u v)] : α × α → α × α
  | (u, v) => if R u v then (u, v) else (v, u)

/-- The twist (flip) map `T(u, v) = (v, u)`. -/
def twist : α × α → α × α
  | (u, v) => (v, u)

/-- Opposite relation `R^op(u, v) ↔ R(v, u)`. -/
def relOp (R : α → α → Prop) : α → α → Prop :=
  fun u v => R v u

instance instDecidableRelOp (R : α → α → Prop) [∀ u v, Decidable (R u v)] :
    ∀ u v, Decidable (relOp R u v) :=
  fun u v => inferInstanceAs (Decidable (R v u))

/-- Reflexive twist-complement relation `R*(u, v) ↔ u = v ∨ ¬ R(v, u)`.
Satisfies `relMap (relStar R) = relMap R ∘ twist`. -/
def relStar (R : α → α → Prop) : α → α → Prop :=
  fun u v => u = v ∨ ¬ R v u

instance instDecidableRelStar (R : α → α → Prop) [DecidableEq α] [∀ u v, Decidable (R u v)] :
    ∀ u v, Decidable (relStar R u v) :=
  fun u v => inferInstanceAs (Decidable (u = v ∨ ¬ R v u))

/-- `S₁₂ = S × id` acting on `α × α × α`. -/
def apply12 (S : α × α → α × α) : α × α × α → α × α × α
  | (a, b, c) =>
    let p := S (a, b)
    (p.1, p.2, c)

/-- `S₂₃ = id × S` acting on `α × α × α`. -/
def apply23 (S : α × α → α × α) : α × α × α → α × α × α
  | (a, b, c) =>
    let p := S (b, c)
    (a, p.1, p.2)

/-- `S₁₃` acting on the 1st and 3rd components of `α × α × α`. -/
def apply13 (S : α × α → α × α) : α × α × α → α × α × α
  | (a, b, c) =>
    let p := S (a, c)
    (p.1, b, p.2)

/-- Reversal involution `ρ(a, b, c) = (c, b, a)` on `α × α × α`. -/
def rev3 : α × α × α → α × α × α
  | (a, b, c) => (c, b, a)

/-- Standard set-theoretic Pentagon equation: `S₂₃ ∘ S₁₃ ∘ S₁₂ = S₁₂ ∘ S₂₃`. -/
def SatisfiesPentagon (S : α × α → α × α) : Prop :=
  ∀ a b c : α, apply23 S (apply13 S (apply12 S (a, b, c))) = apply12 S (apply23 S (a, b, c))

/-- Reversed set-theoretic Pentagon equation: `S₁₂ ∘ S₁₃ ∘ S₂₃ = S₂₃ ∘ S₁₂`. -/
def SatisfiesPentagonRev (S : α × α → α × α) : Prop :=
  ∀ a b c : α, apply12 S (apply13 S (apply23 S (a, b, c))) = apply23 S (apply12 S (a, b, c))

/-- First Long commutation equation: `S₁₂ ∘ S₂₃ = S₂₃ ∘ S₁₂`. -/
def SatisfiesLong12_23 (S : α × α → α × α) : Prop :=
  ∀ a b c : α, apply12 S (apply23 S (a, b, c)) = apply23 S (apply12 S (a, b, c))

/-- Second Long commutation equation: `S₁₂ ∘ S₁₃ = S₁₃ ∘ S₁₂`. -/
def SatisfiesLong12_13 (S : α × α → α × α) : Prop :=
  ∀ a b c : α, apply12 S (apply13 S (a, b, c)) = apply13 S (apply12 S (a, b, c))

/-- Full set-theoretic Long equation. -/
def SatisfiesLong (S : α × α → α × α) : Prop :=
  SatisfiesLong12_23 S ∧ SatisfiesLong12_13 S

/-- Standard set-theoretic Frobenius-separability (FS) equation:
`S₁₂ ∘ S₂₃ = S₂₃ ∘ S₁₃ = S₁₃ ∘ S₁₂`. -/
def SatisfiesFS (S : α × α → α × α) : Prop :=
  ∀ a b c : α,
    apply12 S (apply23 S (a, b, c)) = apply23 S (apply13 S (a, b, c)) ∧
    apply23 S (apply13 S (a, b, c)) = apply13 S (apply12 S (a, b, c))

/-- Dual set-theoretic Frobenius-separability equation:
`S₂₃ ∘ S₁₂ = S₁₃ ∘ S₂₃ = S₁₂ ∘ S₁₃`. -/
def SatisfiesFSRev (S : α × α → α × α) : Prop :=
  ∀ a b c : α,
    apply23 S (apply12 S (a, b, c)) = apply13 S (apply23 S (a, b, c)) ∧
    apply13 S (apply23 S (a, b, c)) = apply12 S (apply13 S (a, b, c))

/-- Set-theoretic Yang-Baxter equation (braid form):
`S₁₂ ∘ S₂₃ ∘ S₁₂ = S₂₃ ∘ S₁₂ ∘ S₂₃`. -/
def SatisfiesBraidYBE (S : α × α → α × α) : Prop :=
  ∀ a b c : α,
    apply12 S (apply23 S (apply12 S (a, b, c))) =
    apply23 S (apply12 S (apply23 S (a, b, c)))

/-- Set-theoretic Quantum Yang-Baxter equation (QYBE form):
`S₁₂ ∘ S₁₃ ∘ S₂₃ = S₂₃ ∘ S₁₃ ∘ S₁₂`. -/
def SatisfiesQYBE (S : α × α → α × α) : Prop :=
  ∀ a b c : α,
    apply12 S (apply13 S (apply23 S (a, b, c))) =
    apply23 S (apply13 S (apply12 S (a, b, c)))

/-- Coupled braid WX equation of a Yang-Baxter system:
`W₁₂ ∘ X₂₃ ∘ X₁₂ = X₂₃ ∘ X₁₂ ∘ W₂₃`. -/
def SatisfiesBraidWX (W X : α × α → α × α) : Prop :=
  ∀ a b c : α,
    apply12 W (apply23 X (apply12 X (a, b, c))) =
    apply23 X (apply12 X (apply23 W (a, b, c)))

/-- Coupled braid XZ equation of a Yang-Baxter system:
`X₁₂ ∘ X₂₃ ∘ Z₁₂ = Z₂₃ ∘ X₁₂ ∘ X₂₃`. -/
def SatisfiesBraidXZ (X Z : α × α → α × α) : Prop :=
  ∀ a b c : α,
    apply12 X (apply23 X (apply12 Z (a, b, c))) =
    apply23 Z (apply12 X (apply23 X (a, b, c)))

/-- Full braid-form set-theoretic Yang-Baxter system (WXZ-system). -/
def SatisfiesBraidYBSystem (W X Z : α × α → α × α) : Prop :=
  SatisfiesBraidYBE W ∧ SatisfiesBraidYBE Z ∧
  SatisfiesBraidWX W X ∧ SatisfiesBraidXZ X Z

/-- Coupled QYBE WX equation: `W₁₂ ∘ X₁₃ ∘ X₂₃ = X₂₃ ∘ X₁₃ ∘ W₁₂`. -/
def SatisfiesQWX (W X : α × α → α × α) : Prop :=
  ∀ a b c : α,
    apply12 W (apply13 X (apply23 X (a, b, c))) =
    apply23 X (apply13 X (apply12 W (a, b, c)))

/-- Coupled QYBE XZ equation: `X₁₂ ∘ X₁₃ ∘ Z₂₃ = Z₂₃ ∘ X₁₃ ∘ X₁₂`. -/
def SatisfiesQXZ (X Z : α × α → α × α) : Prop :=
  ∀ a b c : α,
    apply12 X (apply13 X (apply23 Z (a, b, c))) =
    apply23 Z (apply13 X (apply12 X (a, b, c)))

/-- Full QYBE-form set-theoretic Yang-Baxter system (WXZ-system). -/
def SatisfiesQYBSystem (W X Z : α × α → α × α) : Prop :=
  SatisfiesQYBE W ∧ SatisfiesQYBE Z ∧
  SatisfiesQWX W X ∧ SatisfiesQXZ X Z

/-! ### Basic Properties of `relMap` -/

theorem relMap_diag (R : α → α → Prop) [∀ u v, Decidable (R u v)] (a : α) :
    relMap R (a, a) = (a, a) := by
  simp [relMap]

theorem relMap_eq_id_iff (R : α → α → Prop) [∀ u v, Decidable (R u v)] :
    (∀ p : α × α, relMap R p = p) ↔ (∀ u v : α, u ≠ v → R u v) := by
  constructor
  · intro h u v huv
    have h1 := h (u, v)
    simp only [relMap] at h1
    by_cases hr : R u v
    · exact hr
    · simp [hr] at h1
      exact absurd h1.1.symm huv
  · intro h p
    rcases p with ⟨u, v⟩
    simp only [relMap]
    by_cases huv : u = v
    · subst huv; simp
    · simp [h u v huv]

theorem relMap_eq_twist_iff (R : α → α → Prop) [∀ u v, Decidable (R u v)] :
    (∀ p : α × α, relMap R p = twist p) ↔ (∀ u v : α, u ≠ v → ¬ R u v) := by
  constructor
  · intro h u v huv
    have h1 := h (u, v)
    simp only [relMap, twist] at h1
    by_cases hr : R u v
    · simp [hr] at h1
      exact absurd h1.1 huv
    · exact hr
  · intro h p
    rcases p with ⟨u, v⟩
    simp only [relMap, twist]
    by_cases huv : u = v
    · subst huv; simp
    · simp [h u v huv]

theorem relMap_involutive_of_symm (R : α → α → Prop) [∀ u v, Decidable (R u v)]
    (hSym : ∀ u v, R u v → R v u) (p : α × α) :
    relMap R (relMap R p) = p := by
  rcases p with ⟨u, v⟩
  simp only [relMap]
  by_cases h : R u v
  · simp [h]
  · have hvu : ¬ R v u := fun h' => h (hSym v u h')
    simp [h, hvu]

theorem relMap_star_eq_comp_twist (R : α → α → Prop) [DecidableEq α]
    [∀ u v, Decidable (R u v)] (p : α × α) :
    relMap (relStar R) p = relMap R (twist p) := by
  rcases p with ⟨u, v⟩
  simp only [relMap, twist, relStar]
  by_cases huv : u = v
  · subst huv; by_cases h : R u u <;> simp [h]
  · by_cases hvu : R v u
    · simp [huv, hvu]
    · simp [huv, hvu]

theorem relMap_op_conj (R : α → α → Prop) [∀ u v, Decidable (R u v)] (p : α × α) :
    twist (relMap R (twist p)) = relMap (relOp R) p := by
  rcases p with ⟨u, v⟩
  simp only [relMap, twist, relOp]
  by_cases h : R v u <;> simp [h]

theorem rev3_involutive (t : α × α × α) : rev3 (rev3 t) = t := by
  rcases t with ⟨a, b, c⟩
  rfl

theorem rev3_apply12_relMap (R : α → α → Prop) [∀ u v, Decidable (R u v)] (t : α × α × α) :
    rev3 (apply12 (relMap R) (rev3 t)) = apply23 (relMap (relOp R)) t := by
  rcases t with ⟨a, b, c⟩
  simp only [rev3, apply12, apply23, relMap, relOp]
  by_cases h : R c b <;> simp [h]

theorem rev3_apply23_relMap (R : α → α → Prop) [∀ u v, Decidable (R u v)] (t : α × α × α) :
    rev3 (apply23 (relMap R) (rev3 t)) = apply12 (relMap (relOp R)) t := by
  rcases t with ⟨a, b, c⟩
  simp only [rev3, apply12, apply23, relMap, relOp]
  by_cases h : R b a <;> simp [h]

/-! ### Theorem 1: Complete Characterization of the Set-Theoretic Pentagon Equation -/

theorem pentagon_iff_all_offdiag (R : α → α → Prop) [∀ u v, Decidable (R u v)] :
    SatisfiesPentagon (relMap R) ↔ (∀ u v : α, u ≠ v → R u v) := by
  constructor
  · intro hP u v huv
    by_cases h : R u v
    · exact h
    · have h1 := hP u v v
      simp only [apply12, apply23, apply13, relMap, h, ite_false, ite_self] at h1
      have h2 : v = u := (Prod.mk.inj (Prod.mk.inj h1).2).1
      exact absurd h2.symm huv
  · intro h a b c
    have hid : ∀ p, relMap R p = p := (relMap_eq_id_iff R).2 h
    simp [apply12, apply23, apply13, hid]

theorem pentagon_iff_eq_id (R : α → α → Prop) [∀ u v, Decidable (R u v)] :
    SatisfiesPentagon (relMap R) ↔ (∀ p : α × α, relMap R p = p) := by
  rw [pentagon_iff_all_offdiag, relMap_eq_id_iff]

theorem pentagonRev_iff_all_offdiag (R : α → α → Prop) [∀ u v, Decidable (R u v)] :
    SatisfiesPentagonRev (relMap R) ↔ (∀ u v : α, u ≠ v → R u v) := by
  constructor
  · intro hP u v huv
    by_cases h : R u v
    · exact h
    · have h1 := hP u u v
      simp only [apply12, apply23, apply13, relMap, h, ite_false, ite_self] at h1
      have h2 : v = u := (Prod.mk.inj h1).1
      exact absurd h2.symm huv
  · intro h a b c
    have hid : ∀ p, relMap R p = p := (relMap_eq_id_iff R).2 h
    simp [apply12, apply23, apply13, hid]

theorem pentagonRev_iff_eq_id (R : α → α → Prop) [∀ u v, Decidable (R u v)] :
    SatisfiesPentagonRev (relMap R) ↔ (∀ p : α × α, relMap R p = p) := by
  rw [pentagonRev_iff_all_offdiag, relMap_eq_id_iff]

/-! ### Theorem 2: Complete Characterization of the Set-Theoretic Long Equation -/

theorem long12_23_iff_all_offdiag (R : α → α → Prop) [∀ u v, Decidable (R u v)] :
    SatisfiesLong12_23 (relMap R) ↔ (∀ u v : α, u ≠ v → R u v) := by
  constructor
  · intro hL u v huv
    by_cases h : R u v
    · exact h
    · have h1 := hL u v v
      simp only [apply12, apply23, relMap, h, ite_false, ite_self] at h1
      have h2 : u = v := (Prod.mk.inj (Prod.mk.inj h1).2).1
      exact absurd h2 huv
  · intro h a b c
    have hid : ∀ p, relMap R p = p := (relMap_eq_id_iff R).2 h
    simp [apply12, apply23, hid]

theorem long12_13_iff_all_offdiag (R : α → α → Prop) [∀ u v, Decidable (R u v)] :
    SatisfiesLong12_13 (relMap R) ↔ (∀ u v : α, u ≠ v → R u v) := by
  constructor
  · intro hL u v huv
    by_cases h : R u v
    · exact h
    · have h1 := hL u v v
      simp only [apply12, apply13, relMap, h, ite_false, ite_self] at h1
      have h2 : v = u := (Prod.mk.inj (Prod.mk.inj h1).2).1
      exact absurd h2.symm huv
  · intro h a b c
    have hid : ∀ p, relMap R p = p := (relMap_eq_id_iff R).2 h
    simp [apply12, apply13, hid]

theorem long_iff_eq_id (R : α → α → Prop) [∀ u v, Decidable (R u v)] :
    SatisfiesLong (relMap R) ↔ (∀ p : α × α, relMap R p = p) := by
  constructor
  · intro h
    exact (relMap_eq_id_iff R).2 ((long12_23_iff_all_offdiag R).1 h.1)
  · intro hid
    have hoff := (relMap_eq_id_iff R).1 hid
    exact ⟨(long12_23_iff_all_offdiag R).2 hoff, (long12_13_iff_all_offdiag R).2 hoff⟩

/-! ### Theorem 3: Complete Characterization of the Frobenius-Separability Equation -/

private theorem fs_not_rel_symm (R : α → α → Prop) [∀ u v, Decidable (R u v)]
    (hFS : SatisfiesFS (relMap R)) {u v : α} (huv : u ≠ v) (hnuv : ¬ R u v) : ¬ R v u := by
  intro hvu
  have h1 := (hFS u v v).1
  simp only [apply12, apply23, apply13, relMap, hnuv, hvu, ite_false, ite_true, ite_self] at h1
  have h2 : u = v := (Prod.mk.inj (Prod.mk.inj h1).2).1
  exact huv h2

private theorem fs_not_rel_spread (R : α → α → Prop) [∀ u v, Decidable (R u v)]
    (hFS : SatisfiesFS (relMap R)) {u v w : α} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hnuv : ¬ R u v) : ¬ R u w ∧ ¬ R v w := by
  constructor
  · intro huwR
    have h1 := (hFS u v w).1
    have h2 := (hFS u v w).2
    by_cases hvwR : R v w
    · simp only [apply12, apply23, apply13, relMap, hnuv, huwR, hvwR, ite_false, ite_true] at h1
      exact huv (Prod.mk.inj h1).1.symm
    · simp only [apply12, apply23, apply13, relMap, hnuv, huwR, hvwR, ite_false, ite_true] at h2
      exact huw (Prod.mk.inj h2).1
  · intro hvwR
    have h1 := (hFS u v w).1
    by_cases huwR : R u w
    · simp only [apply12, apply23, apply13, relMap, hnuv, huwR, hvwR, ite_false, ite_true] at h1
      exact huv (Prod.mk.inj h1).1.symm
    · simp only [apply12, apply23, apply13, relMap, hnuv, huwR, hvwR, ite_false, ite_true] at h1
      exact hvw (Prod.mk.inj h1).1

theorem fs_iff_id_or_twist (R : α → α → Prop) [DecidableEq α] [∀ u v, Decidable (R u v)] :
    SatisfiesFS (relMap R) ↔
      (∀ p : α × α, relMap R p = p) ∨ (∀ p : α × α, relMap R p = twist p) := by
  constructor
  · intro hFS
    by_cases hall : ∀ u v : α, u ≠ v → R u v
    · exact Or.inl ((relMap_eq_id_iff R).2 hall)
    · right
      rw [relMap_eq_twist_iff]
      intro x y hxy
      -- Extract a pair (u, v) with u ≠ v and ¬ R u v
      have hex : ∃ u v : α, u ≠ v ∧ ¬ R u v := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro u v huv
        apply Classical.byContradiction
        intro hn
        exact hno ⟨u, v, huv, hn⟩
      rcases hex with ⟨u, v, huv, hnuv⟩
      have hnvu : ¬ R v u := fs_not_rel_symm R hFS huv hnuv
      by_cases hxu : x = u
      · subst hxu
        by_cases hyv : y = v
        · subst hyv; exact hnuv
        · exact (fs_not_rel_spread R hFS huv (Ne.symm hyv) hxy hnuv).1
      · by_cases hxv : x = v
        · subst hxv
          by_cases hyu : y = u
          · subst hyu; exact hnvu
          · exact (fs_not_rel_spread R hFS huv.symm (Ne.symm hyu) hxy hnvu).1
        · -- x is distinct from both u and v
          have hnux : ¬ R u x := (fs_not_rel_spread R hFS huv (Ne.symm hxv) (Ne.symm hxu) hnuv).1
          have hnxu : ¬ R x u := fs_not_rel_symm R hFS (Ne.symm hxu) hnux
          by_cases hyu : y = u
          · subst hyu; exact hnxu
          · exact (fs_not_rel_spread R hFS hxu (Ne.symm hyu) hxy hnxu).1
  · intro h a b c
    rcases h with hid | htw
    · simp [apply12, apply23, apply13, hid]
    · simp [apply12, apply23, apply13, htw, twist]

private theorem fsRev_not_rel_symm (R : α → α → Prop) [∀ u v, Decidable (R u v)]
    (hFS : SatisfiesFSRev (relMap R)) {u v : α} (huv : u ≠ v) (hnuv : ¬ R u v) : ¬ R v u := by
  intro hvu
  have h1 := (hFS u v u).1
  simp only [apply12, apply23, apply13, relMap, hnuv, hvu, ite_false, ite_true, ite_self] at h1
  exact huv (Prod.mk.inj h1).1.symm

private theorem fsRev_not_rel_spread (R : α → α → Prop) [∀ u v, Decidable (R u v)]
    (hFS : SatisfiesFSRev (relMap R)) {u v w : α} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hnuv : ¬ R u v) : ¬ R u w ∧ ¬ R v w := by
  constructor
  · intro huwR
    have h2 := (hFS u v w).2
    by_cases hvwR : R v w
    · simp only [apply12, apply23, apply13, relMap, hnuv, huwR, hvwR, ite_false, ite_true] at h2
      exact huv (Prod.mk.inj h2).1
    · have h1 := (hFS u v w).1
      simp only [apply12, apply23, apply13, relMap, hnuv, huwR, hvwR, ite_false, ite_true] at h1
      exact huw (Prod.mk.inj (Prod.mk.inj h1).2).1
  · intro hvwR
    have h1 := (hFS u v w).1
    by_cases huwR : R u w
    · have h2 := (hFS u v w).2
      simp only [apply12, apply23, apply13, relMap, hnuv, huwR, hvwR, ite_false, ite_true] at h2
      exact huv (Prod.mk.inj h2).1
    · simp only [apply12, apply23, apply13, relMap, hnuv, huwR, hvwR, ite_false, ite_true] at h1
      exact hvw (Prod.mk.inj h1).1

theorem fsRev_iff_id_or_twist (R : α → α → Prop) [DecidableEq α] [∀ u v, Decidable (R u v)] :
    SatisfiesFSRev (relMap R) ↔
      (∀ p : α × α, relMap R p = p) ∨ (∀ p : α × α, relMap R p = twist p) := by
  constructor
  · intro hFS
    by_cases hall : ∀ u v : α, u ≠ v → R u v
    · exact Or.inl ((relMap_eq_id_iff R).2 hall)
    · right
      rw [relMap_eq_twist_iff]
      intro x y hxy
      have hex : ∃ u v : α, u ≠ v ∧ ¬ R u v := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro u v huv
        apply Classical.byContradiction
        intro hn
        exact hno ⟨u, v, huv, hn⟩
      rcases hex with ⟨u, v, huv, hnuv⟩
      have hnvu : ¬ R v u := fsRev_not_rel_symm R hFS huv hnuv
      by_cases hxu : x = u
      · subst hxu
        by_cases hyv : y = v
        · subst hyv; exact hnuv
        · exact (fsRev_not_rel_spread R hFS huv (Ne.symm hyv) hxy hnuv).1
      · by_cases hxv : x = v
        · subst hxv
          by_cases hyu : y = u
          · subst hyu; exact hnvu
          · exact (fsRev_not_rel_spread R hFS huv.symm (Ne.symm hyu) hxy hnvu).1
        · have hnux : ¬ R u x := (fsRev_not_rel_spread R hFS huv (Ne.symm hxv) (Ne.symm hxu) hnuv).1
          have hnxu : ¬ R x u := fsRev_not_rel_symm R hFS (Ne.symm hxu) hnux
          by_cases hyu : y = u
          · subst hyu; exact hnxu
          · exact (fsRev_not_rel_spread R hFS hxu (Ne.symm hyu) hxy hnxu).1
  · intro h a b c
    rcases h with hid | htw
    · simp [apply12, apply23, apply13, hid]
    · simp [apply12, apply23, apply13, htw, twist]

/-! ### Theorem 4: Hobby-Nichita Theorem 1 (Set-Theoretic YBE, Braid & QYBE Forms) -/

/-- The Hobby-Nichita relational characterization of `SatisfiesBraidYBE (relMap R)`
for a reflexive relation `R`:
1. `R ∪ R^op` is transitive (hence an equivalence relation, since `R` is reflexive
   and `R ∪ R^op` is symmetric);
2. `R^c` is transitive on each equivalence class of `R ∪ R^op` (hence a strict
   partial order on each class, since `R` is reflexive and inside a class
   `¬ R a b → R b a`). -/
def HobbyNichitaCond (R : α → α → Prop) : Prop :=
  (∀ a b c : α, (R a b ∨ R b a) → (R b c ∨ R c b) → (R a c ∨ R c a)) ∧
  (∀ a b c : α, (R a b ∨ R b a) → (R b c ∨ R c b) → ¬ R a b → ¬ R b c → ¬ R a c)

theorem braidYBE_iff_hobbyNichita (R : α → α → Prop) [DecidableEq α] [∀ u v, Decidable (R u v)]
    (hRefl : ∀ x, R x x) :
    SatisfiesBraidYBE (relMap R) ↔ HobbyNichitaCond R := by
  constructor
  · intro hYBE
    constructor
    · -- Part 1: R ∪ R^op is transitive
      intro a b c hab hbc
      by_cases hac : R a c ∨ R c a
      · exact hac
      · have hnac : ¬ R a c := fun h => hac (Or.inl h)
        have hnca : ¬ R c a := fun h => hac (Or.inr h)
        have hab_ne : a ≠ b := by intro h; subst h; exact hac hbc
        have hbc_ne : b ≠ c := by intro h; subst h; exact hac hab
        have hac_ne : a ≠ c := by intro h; subst h; exact hnac (hRefl a)
        have h1 := hYBE a b c
        have h2 := hYBE a c b
        have h3 := hYBE b a c
        have h4 := hYBE b c a
        have h5 := hYBE c a b
        have h6 := hYBE c b a
        by_cases h_ab : R a b <;> by_cases h_ba : R b a <;>
        by_cases h_bc : R b c <;> by_cases h_cb : R c b <;>
        simp only [apply12, apply23, relMap, h_ab, h_ba, h_bc, h_cb, hnac, hnca,
          ite_true, ite_false, Prod.mk.injEq] at h1 h2 h3 h4 h5 h6
        all_goals first
          | (rcases hab with h | h <;> contradiction)
          | (rcases hbc with h | h <;> contradiction)
          | (simp only [hab_ne, false_and, and_false] at h1 h2 h3 h4 h5 h6; done)
          | (simp only [hab_ne.symm, false_and, and_false] at h1 h2 h3 h4 h5 h6; done)
          | (simp only [hbc_ne, false_and, and_false] at h1 h2 h3 h4 h5 h6; done)
          | (simp only [hbc_ne.symm, false_and, and_false] at h1 h2 h3 h4 h5 h6; done)
          | (simp only [hac_ne, false_and, and_false] at h1 h2 h3 h4 h5 h6; done)
          | (simp only [hac_ne.symm, false_and, and_false] at h1 h2 h3 h4 h5 h6; done)
    · -- Part 2: R^c is transitive on each equivalence class of R ∪ R^op
      intro a b c hab hbc hnab hnbc hac
      have hba : R b a := hab.resolve_left hnab
      have hcb : R c b := hbc.resolve_left hnbc
      have hab_ne : a ≠ b := fun h => by subst h; exact hnab (hRefl a)
      have h1 := hYBE a b c
      simp only [apply12, apply23, relMap, hnab, hnbc, hba, hcb, hac, ite_true, ite_false] at h1
      exact hab_ne (Prod.mk.inj h1).1.symm
  · -- Sufficiency: HobbyNichitaCond R → SatisfiesBraidYBE (relMap R)
    intro ⟨hEquiv, hOrd⟩ a b c
    by_cases hab : R a b <;> by_cases hba : R b a <;>
    by_cases hbc : R b c <;> by_cases hcb : R c b <;>
    by_cases hac : R a c <;> by_cases hca : R c a <;>
    simp only [apply12, apply23, relMap, hab, hba, hbc, hcb, hac, ite_true, ite_false]
    all_goals try rfl
    all_goals exfalso
    all_goals first
      | (have h := hEquiv a b c (Or.inl hab) (Or.inl hbc); rcases h with h | h <;> contradiction)
      | (have h := hEquiv a b c (Or.inl hab) (Or.inr hcb); rcases h with h | h <;> contradiction)
      | (have h := hEquiv a b c (Or.inr hba) (Or.inl hbc); rcases h with h | h <;> contradiction)
      | (have h := hEquiv a b c (Or.inr hba) (Or.inr hcb); rcases h with h | h <;> contradiction)
      | (have h := hEquiv b a c (Or.inl hba) (Or.inl hac); rcases h with h | h <;> contradiction)
      | (have h := hEquiv b a c (Or.inl hba) (Or.inr hca); rcases h with h | h <;> contradiction)
      | (have h := hEquiv b a c (Or.inr hab) (Or.inl hac); rcases h with h | h <;> contradiction)
      | (have h := hEquiv b a c (Or.inr hab) (Or.inr hca); rcases h with h | h <;> contradiction)
      | (have h := hEquiv a c b (Or.inl hac) (Or.inl hcb); rcases h with h | h <;> contradiction)
      | (have h := hEquiv a c b (Or.inl hac) (Or.inr hbc); rcases h with h | h <;> contradiction)
      | (have h := hEquiv a c b (Or.inr hca) (Or.inl hcb); rcases h with h | h <;> contradiction)
      | (have h := hEquiv a c b (Or.inr hca) (Or.inr hbc); rcases h with h | h <;> contradiction)
      | exact hOrd a b c (Or.inr hba) (Or.inr hcb) hab hbc hac
      | exact hOrd c b a (Or.inr hbc) (Or.inr hab) hcb hba hca
      | exact hOrd b a c (Or.inr hab) (Or.inr hca) hba hac hbc
      | exact hOrd c a b (Or.inr hac) (Or.inr hba) hca hab hcb
      | exact hOrd a c b (Or.inr hca) (Or.inr hbc) hac hcb hab
      | exact hOrd b c a (Or.inr hcb) (Or.inr hac) hbc hca hba

/-! ### Twist-Star Duality: QYBE ↔ Braid YBE and QYBE Systems ↔ Braid Systems -/

/-- Helper: `T₁₂ ∘ T₂₃ ∘ T₁₂ (a, b, c) = (c, b, a) = rev3 (a, b, c)`. -/
private theorem twist_braid_eq_rev3 (t : α × α × α) :
    apply12 twist (apply23 twist (apply12 twist t)) = rev3 t := by
  rcases t with ⟨a, b, c⟩; rfl

theorem qybe_iff_braidYBE_star (R : α → α → Prop) [DecidableEq α] [∀ u v, Decidable (R u v)] :
    SatisfiesQYBE (relMap R) ↔ SatisfiesBraidYBE (relMap (relStar R)) := by
  constructor
  · intro hQ a b c
    have h1 := hQ c b a
    simp only [apply12, apply23, apply13, relMap_star_eq_comp_twist, twist] at h1 ⊢
    exact h1
  · intro hB a b c
    have h1 := hB c b a
    simp only [apply12, apply23, apply13, relMap_star_eq_comp_twist, twist] at h1 ⊢
    exact h1

theorem qybe_iff_hobbyNichita_star (R : α → α → Prop) [DecidableEq α] [∀ u v, Decidable (R u v)] :
    SatisfiesQYBE (relMap R) ↔ HobbyNichitaCond (relStar R) := by
  rw [qybe_iff_braidYBE_star]
  exact braidYBE_iff_hobbyNichita (relStar R) (fun x => Or.inl rfl)

/-! ### Theorem 5: Complete Relational Characterization of Yang-Baxter Systems -/

/-- The exact relational condition on a pair of reflexive binary relations `(W, X)`
characterizing the coupled braid equation `W₁₂ ∘ X₂₃ ∘ X₁₂ = X₂₃ ∘ X₁₂ ∘ W₂₃`. -/
def WXCond (W X : α → α → Prop) : Prop :=
  (∀ u v : α, X u v → W u v) ∧
  (∀ a b c : α, a ≠ b → b ≠ c → a ≠ c → X a b → W b c → ¬ X b c → W a c) ∧
  (∀ a b c : α, a ≠ b → b ≠ c → a ≠ c → X a b → ¬ W b c → W a c → X a c ∧ X c b) ∧
  (∀ a b c : α, a ≠ b → b ≠ c → a ≠ c → X a c → ¬ X a b → (W b c ↔ W b a)) ∧
  (∀ a b c : α, a ≠ b → b ≠ c → a ≠ c → X a c → ¬ X a b → ¬ W b c → ¬ X c b)

theorem braidWX_iff_wxCond (W X : α → α → Prop) [DecidableEq α]
    [∀ u v, Decidable (W u v)] [∀ u v, Decidable (X u v)]
    (hW : ∀ x, W x x) (hX : ∀ x, X x x) :
    SatisfiesBraidWX (relMap W) (relMap X) ↔ WXCond W X := by
  constructor
  · intro hWX
    -- Step 0: X ⊆ W (evaluate on (u, v, v))
    have hSub : ∀ u v : α, X u v → W u v := by
      intro u v huvX
      by_cases huv : u = v
      · subst huv; exact hW u
      · by_cases huvW : W u v
        · exact huvW
        · have h1 := hWX u v v
          simp only [apply12, apply23, relMap, huvX, huvW, hW v, hX v, ite_true, ite_false] at h1
          exact absurd (Prod.mk.inj h1).1.symm huv
    refine ⟨hSub, ?_, ?_, ?_, ?_⟩
    · -- WX1: X a b ∧ W b c ∧ ¬ X b c → W a c
      intro a b c hab hbc hac hXab hWbc hnXbc
      by_cases hWac : W a c
      · exact hWac
      · have h1 := hWX a b c
        simp only [apply12, apply23, relMap, hXab, hWbc, hnXbc, hWac, ite_true, ite_false] at h1
        exact absurd (Prod.mk.inj h1).1.symm hac
    · -- WX2: X a b ∧ ¬ W b c ∧ W a c → X a c ∧ X c b
      intro a b c hab hbc hac hXab hnWbc hWac
      have hnXbc : ¬ X b c := fun h => hnWbc (hSub b c h)
      have h1 := hWX a b c
      simp only [apply12, apply23, relMap, hXab, hnWbc, hnXbc, hWac, ite_true, ite_false] at h1
      by_cases hXac : X a c
      · simp only [hXac, ite_true] at h1
        by_cases hXcb : X c b
        · exact ⟨hXac, hXcb⟩
        · simp only [hXcb, ite_false] at h1
          exact absurd (Prod.mk.inj (Prod.mk.inj h1).2).1 hbc.symm
      · simp only [hXac, ite_false] at h1
        exact absurd (Prod.mk.inj h1).1 hac
    · -- WX3: X a c ∧ ¬ X a b → (W b c ↔ W b a)
      intro a b c hab hbc hac hXac hnXab
      constructor
      · intro hWbc
        by_cases hWba : W b a
        · exact hWba
        · have h1 := hWX a b c
          simp only [apply12, apply23, relMap, hXac, hnXab, hWbc, hWba, ite_true, ite_false] at h1
          exact absurd (Prod.mk.inj h1).1 hab
      · intro hWba
        by_cases hWbc : W b c
        · exact hWbc
        · have h1 := hWX a b c
          simp only [apply12, apply23, relMap, hXac, hnXab, hWbc, hWba, ite_true, ite_false] at h1
          by_cases hXcb : X c b
          · simp only [hXcb, ite_true] at h1
            exact absurd (Prod.mk.inj h1).1 hab.symm
          · simp only [hXcb, ite_false] at h1
            exact absurd (Prod.mk.inj h1).1 hab.symm
    · -- WX4: X a c ∧ ¬ X a b ∧ ¬ W b c → ¬ X c b
      intro a b c hab hbc hac hXac hnXab hnWbc hXcb
      have h1 := hWX a b c
      simp only [apply12, apply23, relMap, hXac, hnXab, hnWbc, hXcb, ite_true, ite_false] at h1
      by_cases hWba : W b a
      · simp only [hWba, ite_true] at h1
        exact absurd (Prod.mk.inj h1).1 hab.symm
      · simp only [hWba, ite_false] at h1
        exact absurd (Prod.mk.inj (Prod.mk.inj h1).2).1 hbc
  · -- Sufficiency: WXCond W X → SatisfiesBraidWX (relMap W) (relMap X)
    intro ⟨hSub, hWX1, hWX2, hWX3, hWX4⟩ a b c
    by_cases hab_eq : a = b
    · subst hab_eq
      by_cases hac_eq : a = c
      · subst hac_eq; simp [apply12, apply23, relMap, hW, hX]
      · by_cases hXac : X a c
        · have hWac : W a c := hSub a c hXac
          simp [apply12, apply23, relMap, hW, hX, hXac, hWac]
        · by_cases hWac : W a c
          · simp [apply12, apply23, relMap, hX, hXac, hWac]
          · simp [apply12, apply23, relMap, hX, hXac, hWac]
    · by_cases hbc_eq : b = c
      · subst hbc_eq
        by_cases hXab : X a b
        · have hWab : W a b := hSub a b hXab
          simp [apply12, apply23, relMap, hW, hX, hXab, hWab]
        · simp [apply12, apply23, relMap, hW, hXab]
      · by_cases hac_eq : a = c
        · subst hac_eq
          by_cases hXab : X a b
          · have hWab : W a b := hSub a b hXab
            by_cases hWba : W b a
            · by_cases hXba : X b a
              · simp [apply12, apply23, relMap, hXab, hWab, hWba, hXba]
              · simp [apply12, apply23, relMap, hW, hXab, hWba, hXba]
            · have hnXba : ¬ X b a := fun h => hWba (hSub b a h)
              simp [apply12, apply23, relMap, hW, hX, hXab, hWba, hnXba]
          · by_cases hWba : W b a
            · simp [apply12, apply23, relMap, hX, hXab, hWba]
            · simp [apply12, apply23, relMap, hX, hXab, hWba]
        · -- Pairwise distinct a, b, c
          by_cases hXab : X a b
          · by_cases hWbc : W b c
            · by_cases hXbc : X b c
              · simp [apply12, apply23, relMap, hXab, hWbc, hXbc, hSub a b hXab]
              · have hWac : W a c := hWX1 a b c hab_eq hbc_eq hac_eq hXab hWbc hXbc
                simp [apply12, apply23, relMap, hXab, hWbc, hXbc, hWac]
            · have hnXbc : ¬ X b c := fun h => hWbc (hSub b c h)
              by_cases hWac : W a c
              · have ⟨hXac, hXcb⟩ := hWX2 a b c hab_eq hbc_eq hac_eq hXab hWbc hWac
                simp [apply12, apply23, relMap, hXab, hWbc, hnXbc, hWac, hXac, hXcb]
              · have hnXac : ¬ X a c := fun h => hWac (hSub a c h)
                simp [apply12, apply23, relMap, hXab, hWbc, hnXbc, hWac, hnXac]
          · by_cases hWbc : W b c
            · by_cases hXac : X a c
              · have hWba : W b a := (hWX3 a b c hab_eq hbc_eq hac_eq hXac hXab).1 hWbc
                simp [apply12, apply23, relMap, hXab, hWbc, hXac, hWba]
              · simp [apply12, apply23, relMap, hXab, hWbc, hXac]
            · by_cases hXac : X a c
              · have hnWba : ¬ W b a := fun h => hWbc ((hWX3 a b c hab_eq hbc_eq hac_eq hXac hXab).2 h)
                have hnXcb : ¬ X c b := hWX4 a b c hab_eq hbc_eq hac_eq hXac hXab hWbc
                simp [apply12, apply23, relMap, hXab, hWbc, hXac, hnWba, hnXcb]
              · simp [apply12, apply23, relMap, hXab, hWbc, hXac]

/-- Exact opposite-relation duality between the XZ and WX coupled equations. -/
theorem braidXZ_iff_braidWX_op (X Z : α → α → Prop)
    [∀ u v, Decidable (X u v)] [∀ u v, Decidable (Z u v)] :
    SatisfiesBraidXZ (relMap X) (relMap Z) ↔
      SatisfiesBraidWX (relMap (relOp Z)) (relMap (relOp X)) := by
  constructor
  · intro hXZ a b c
    have h1 := congrArg rev3 (hXZ c b a)
    have hr : ∀ t : α × α × α, rev3 (rev3 t) = t := rev3_involutive
    have lhs_eq :
        rev3 (apply12 (relMap X) (apply23 (relMap X) (apply12 (relMap Z) (c, b, a)))) =
        apply23 (relMap (relOp X)) (apply12 (relMap (relOp X)) (apply23 (relMap (relOp Z)) (a, b, c))) := by
      have hcba : (c, b, a) = rev3 (a, b, c) := rfl
      rw [hcba, ← hr (apply12 (relMap Z) (rev3 (a, b, c))), rev3_apply12_relMap]
      rw [← hr (apply23 (relMap X) (rev3 _)), rev3_apply23_relMap]
      rw [rev3_apply12_relMap]
    have rhs_eq :
        rev3 (apply23 (relMap Z) (apply12 (relMap X) (apply23 (relMap X) (c, b, a)))) =
        apply12 (relMap (relOp Z)) (apply23 (relMap (relOp X)) (apply12 (relMap (relOp X)) (a, b, c))) := by
      have hcba : (c, b, a) = rev3 (a, b, c) := rfl
      rw [hcba, ← hr (apply23 (relMap X) (rev3 (a, b, c))), rev3_apply23_relMap]
      rw [← hr (apply12 (relMap X) (rev3 _)), rev3_apply12_relMap]
      rw [rev3_apply23_relMap]
    rw [lhs_eq, rhs_eq] at h1
    exact h1.symm
  · intro hWX a b c
    have h1 := congrArg rev3 (hWX c b a)
    have hr : ∀ t : α × α × α, rev3 (rev3 t) = t := rev3_involutive
    have op_op_X : ∀ p, relMap (relOp (relOp X)) p = relMap X p := fun _ => rfl
    have op_op_Z : ∀ p, relMap (relOp (relOp Z)) p = relMap Z p := fun _ => rfl
    have lhs_eq :
        rev3 (apply12 (relMap (relOp Z)) (apply23 (relMap (relOp X)) (apply12 (relMap (relOp X)) (c, b, a)))) =
        apply23 (relMap Z) (apply12 (relMap X) (apply23 (relMap X) (a, b, c))) := by
      have hcba : (c, b, a) = rev3 (a, b, c) := rfl
      rw [hcba, ← hr (apply12 (relMap (relOp X)) (rev3 (a, b, c))), rev3_apply12_relMap]
      rw [← hr (apply23 (relMap (relOp X)) (rev3 _)), rev3_apply23_relMap]
      rw [rev3_apply12_relMap]
      rfl
    have rhs_eq :
        rev3 (apply23 (relMap (relOp X)) (apply12 (relMap (relOp X)) (apply23 (relMap (relOp Z)) (c, b, a)))) =
        apply12 (relMap X) (apply23 (relMap X) (apply12 (relMap Z) (a, b, c))) := by
      have hcba : (c, b, a) = rev3 (a, b, c) := rfl
      rw [hcba, ← hr (apply23 (relMap (relOp Z)) (rev3 (a, b, c))), rev3_apply23_relMap]
      rw [← hr (apply12 (relMap (relOp X)) (rev3 _)), rev3_apply12_relMap]
      rw [rev3_apply23_relMap]
      rfl
    rw [lhs_eq, rhs_eq] at h1
    exact h1.symm

theorem braidXZ_iff_wxCond_op (X Z : α → α → Prop) [DecidableEq α]
    [∀ u v, Decidable (X u v)] [∀ u v, Decidable (Z u v)]
    (hX : ∀ x, X x x) (hZ : ∀ x, Z x x) :
    SatisfiesBraidXZ (relMap X) (relMap Z) ↔ WXCond (relOp Z) (relOp X) := by
  rw [braidXZ_iff_braidWX_op]
  exact braidWX_iff_wxCond (relOp Z) (relOp X) hZ hX

/-- Complete relational characterization of braid-form Yang-Baxter systems. -/
theorem braidYBSystem_iff (W X Z : α → α → Prop) [DecidableEq α]
    [∀ u v, Decidable (W u v)] [∀ u v, Decidable (X u v)] [∀ u v, Decidable (Z u v)]
    (hW : ∀ x, W x x) (hX : ∀ x, X x x) (hZ : ∀ x, Z x x) :
    SatisfiesBraidYBSystem (relMap W) (relMap X) (relMap Z) ↔
      HobbyNichitaCond W ∧ HobbyNichitaCond Z ∧ WXCond W X ∧ WXCond (relOp Z) (relOp X) := by
  unfold SatisfiesBraidYBSystem
  rw [braidYBE_iff_hobbyNichita W hW,
      braidYBE_iff_hobbyNichita Z hZ,
      braidWX_iff_wxCond W X hW hX,
      braidXZ_iff_wxCond_op X Z hX hZ]

/-- Exact twist-star duality for coupled QYBE WX and XZ equations. -/
theorem qWX_iff_braidWX_star (W X : α → α → Prop) [DecidableEq α]
    [∀ u v, Decidable (W u v)] [∀ u v, Decidable (X u v)] :
    SatisfiesQWX (relMap W) (relMap X) ↔
      SatisfiesBraidWX (relMap (relStar W)) (relMap (relStar X)) := by
  constructor
  · intro hQ a b c
    have h1 := hQ c b a
    simp only [apply12, apply23, apply13, relMap_star_eq_comp_twist, twist] at h1 ⊢
    exact h1
  · intro hB a b c
    have h1 := hB c b a
    simp only [apply12, apply23, apply13, relMap_star_eq_comp_twist, twist] at h1 ⊢
    exact h1

theorem qXZ_iff_braidXZ_star (X Z : α → α → Prop) [DecidableEq α]
    [∀ u v, Decidable (X u v)] [∀ u v, Decidable (Z u v)] :
    SatisfiesQXZ (relMap X) (relMap Z) ↔
      SatisfiesBraidXZ (relMap (relStar X)) (relMap (relStar Z)) := by
  constructor
  · intro hQ a b c
    have h1 := hQ c b a
    simp only [apply12, apply23, apply13, relMap_star_eq_comp_twist, twist] at h1 ⊢
    exact h1
  · intro hB a b c
    have h1 := hB c b a
    simp only [apply12, apply23, apply13, relMap_star_eq_comp_twist, twist] at h1 ⊢
    exact h1

/-- Exact equivalence between QYBE-form and braid-form relation-derived Yang-Baxter systems. -/
theorem qYBSystem_iff_braidYBSystem_star (W X Z : α → α → Prop) [DecidableEq α]
    [∀ u v, Decidable (W u v)] [∀ u v, Decidable (X u v)] [∀ u v, Decidable (Z u v)] :
    SatisfiesQYBSystem (relMap W) (relMap X) (relMap Z) ↔
      SatisfiesBraidYBSystem (relMap (relStar W)) (relMap (relStar X)) (relMap (relStar Z)) := by
  unfold SatisfiesQYBSystem SatisfiesBraidYBSystem
  rw [qybe_iff_braidYBE_star W, qybe_iff_braidYBE_star Z,
      qWX_iff_braidWX_star W X, qXZ_iff_braidXZ_star X Z]

/-- Complete relational characterization of QYBE-form Yang-Baxter systems. -/
theorem qYBSystem_iff (W X Z : α → α → Prop) [DecidableEq α]
    [∀ u v, Decidable (W u v)] [∀ u v, Decidable (X u v)] [∀ u v, Decidable (Z u v)] :
    SatisfiesQYBSystem (relMap W) (relMap X) (relMap Z) ↔
      HobbyNichitaCond (relStar W) ∧ HobbyNichitaCond (relStar Z) ∧
      WXCond (relStar W) (relStar X) ∧ WXCond (relOp (relStar Z)) (relOp (relStar X)) := by
  rw [qYBSystem_iff_braidYBSystem_star]
  exact braidYBSystem_iff (relStar W) (relStar X) (relStar Z)
    (fun x => Or.inl rfl) (fun x => Or.inl rfl) (fun x => Or.inl rfl)

/-- Common-class decomposition corollary: in any braid Yang-Baxter system
`(relMap W, relMap X, relMap Z)` with reflexive relations, `X ⊆ W ∩ Z`, so every
related pair in `X` lies in a common equivalence class of `(W ∪ W^op) ∩ (Z ∪ Z^op)`. -/
theorem ybSystem_subset_inter (W X Z : α → α → Prop) [DecidableEq α]
    [∀ u v, Decidable (W u v)] [∀ u v, Decidable (X u v)] [∀ u v, Decidable (Z u v)]
    (hW : ∀ x, W x x) (hX : ∀ x, X x x) (hZ : ∀ x, Z x x)
    (hSys : SatisfiesBraidYBSystem (relMap W) (relMap X) (relMap Z)) :
    ∀ u v : α, X u v → W u v ∧ Z u v := by
  have hCond := (braidYBSystem_iff W X Z hW hX hZ).1 hSys
  intro u v hXuv
  exact ⟨hCond.2.2.1.1 u v hXuv, hCond.2.2.2.1 v u hXuv⟩

end CoreDefs

/-! ### Explicit Non-Triviality Witnesses (Separating Yang-Baxter Systems from Pentagon/Long/FS) -/

section Witnesses

/-- Witness 1 on `Fin 3`:
- `W` has off-diagonal pairs `(0,2), (1,0), (1,2), (2,0), (2,1)` (so `W^c = {(0,1)}`),
- `X` has off-diagonal pairs `(1,0), (1,2)`,
- `Z` is the universal relation `Fin 3 × Fin 3`.
Then `(relMap W, relMap X, relMap Z)` is a braid Yang-Baxter system with pairwise
distinct maps, and `relMap X` does NOT itself satisfy the Yang-Baxter equation! -/
def witness3W (u v : Fin 3) : Prop :=
  u = v ∨ ¬ (u = 0 ∧ v = 1)

def witness3X (u v : Fin 3) : Prop :=
  u = v ∨ (u = 1 ∧ (v = 0 ∨ v = 2))

def witness3Z (_ _ : Fin 3) : Prop := True

instance : ∀ u v : Fin 3, Decidable (witness3W u v) :=
  fun u v => inferInstanceAs (Decidable (u = v ∨ ¬ (u = 0 ∧ v = 1)))

instance : ∀ u v : Fin 3, Decidable (witness3X u v) :=
  fun u v => inferInstanceAs (Decidable (u = v ∨ (u = 1 ∧ (v = 0 ∨ v = 2))))

instance : ∀ u v : Fin 3, Decidable (witness3Z u v) :=
  fun _ _ => isTrue trivial

theorem witness3_is_braidYBSystem :
    SatisfiesBraidYBSystem (relMap witness3W) (relMap witness3X) (relMap witness3Z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold SatisfiesBraidYBE; decide
  · unfold SatisfiesBraidYBE; decide
  · unfold SatisfiesBraidWX; decide
  · unfold SatisfiesBraidXZ; decide

theorem witness3_X_not_YBE : ¬ SatisfiesBraidYBE (relMap witness3X) := by
  intro h
  have h1 := h 1 0 2
  revert h1
  decide

theorem witness3_pairwise_distinct :
    relMap witness3W ≠ relMap witness3X ∧
    relMap witness3W ≠ relMap witness3Z ∧
    relMap witness3X ≠ relMap witness3Z := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h (0, 2)
    revert h1; decide
  · intro h
    have h1 := congrFun h (0, 1)
    revert h1; decide
  · intro h
    have h1 := congrFun h (0, 1)
    revert h1; decide

/-- Witness 2 on `Fin 4`: A **bijective, involutive** (all three relations symmetric)
braid Yang-Baxter system `(relMap W, relMap X, relMap Z)` where all three maps are
pairwise distinct and NONE is `id` or `twist`:
- `W`: equivalence relation with classes `{0, 1, 2}` and `{3}`,
- `X`: equivalence relation with classes `{0, 1}`, `{2}`, `{3}`,
- `Z`: equivalence relation with classes `{0, 1, 3}` and `{2}`. -/
def witness4W (u v : Fin 4) : Prop :=
  (u.val < 3 ∧ v.val < 3) ∨ (u = 3 ∧ v = 3)

def witness4X (u v : Fin 4) : Prop :=
  (u.val < 2 ∧ v.val < 2) ∨ u = v

def witness4Z (u v : Fin 4) : Prop :=
  (u ≠ 2 ∧ v ≠ 2) ∨ (u = 2 ∧ v = 2)

instance : ∀ u v : Fin 4, Decidable (witness4W u v) :=
  fun u v => inferInstanceAs (Decidable ((u.val < 3 ∧ v.val < 3) ∨ (u = 3 ∧ v = 3)))

instance : ∀ u v : Fin 4, Decidable (witness4X u v) :=
  fun u v => inferInstanceAs (Decidable ((u.val < 2 ∧ v.val < 2) ∨ u = v))

instance : ∀ u v : Fin 4, Decidable (witness4Z u v) :=
  fun u v => inferInstanceAs (Decidable ((u ≠ 2 ∧ v ≠ 2) ∨ (u = 2 ∧ v = 2)))

theorem witness4_is_braidYBSystem :
    SatisfiesBraidYBSystem (relMap witness4W) (relMap witness4X) (relMap witness4Z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold SatisfiesBraidYBE; decide
  · unfold SatisfiesBraidYBE; decide
  · unfold SatisfiesBraidWX; decide
  · unfold SatisfiesBraidXZ; decide

theorem witness4_all_involutive :
    (∀ p, relMap witness4W (relMap witness4W p) = p) ∧
    (∀ p, relMap witness4X (relMap witness4X p) = p) ∧
    (∀ p, relMap witness4Z (relMap witness4Z p) = p) := by
  refine ⟨relMap_involutive_of_symm witness4W ?_,
          relMap_involutive_of_symm witness4X ?_,
          relMap_involutive_of_symm witness4Z ?_⟩ <;> decide

theorem witness4_nontrivial_distinct :
    relMap witness4W ≠ relMap witness4X ∧
    relMap witness4W ≠ relMap witness4Z ∧
    relMap witness4X ≠ relMap witness4Z ∧
    (∃ p, relMap witness4W p ≠ p) ∧ (∃ p, relMap witness4W p ≠ twist p) ∧
    (∃ p, relMap witness4X p ≠ p) ∧ (∃ p, relMap witness4X p ≠ twist p) ∧
    (∃ p, relMap witness4Z p ≠ p) ∧ (∃ p, relMap witness4Z p ≠ twist p) := by
  refine ⟨?_, ?_, ?_,
          ⟨(0, 3), by decide⟩, ⟨(0, 1), by decide⟩,
          ⟨(0, 2), by decide⟩, ⟨(0, 1), by decide⟩,
          ⟨(0, 2), by decide⟩, ⟨(0, 1), by decide⟩⟩
  · intro h; have h1 := congrFun h (0, 2); revert h1; decide
  · intro h; have h1 := congrFun h (0, 2); revert h1; decide
  · intro h; have h1 := congrFun h (0, 3); revert h1; decide

end Witnesses

end RelationQuantumEquations

#print axioms RelationQuantumEquations.pentagon_iff_eq_id
#print axioms RelationQuantumEquations.pentagonRev_iff_eq_id
#print axioms RelationQuantumEquations.long_iff_eq_id
#print axioms RelationQuantumEquations.fs_iff_id_or_twist
#print axioms RelationQuantumEquations.fsRev_iff_id_or_twist
#print axioms RelationQuantumEquations.braidYBE_iff_hobbyNichita
#print axioms RelationQuantumEquations.qybe_iff_hobbyNichita_star
#print axioms RelationQuantumEquations.braidWX_iff_wxCond
#print axioms RelationQuantumEquations.braidXZ_iff_braidWX_op
#print axioms RelationQuantumEquations.braidYBSystem_iff
#print axioms RelationQuantumEquations.qYBSystem_iff
#print axioms RelationQuantumEquations.ybSystem_subset_inter
#print axioms RelationQuantumEquations.witness3_is_braidYBSystem
#print axioms RelationQuantumEquations.witness3_X_not_YBE
#print axioms RelationQuantumEquations.witness4_is_braidYBSystem
#print axioms RelationQuantumEquations.witness4_all_involutive
