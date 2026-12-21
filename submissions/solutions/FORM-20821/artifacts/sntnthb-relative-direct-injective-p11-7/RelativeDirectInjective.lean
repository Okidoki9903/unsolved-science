/-
  RelativeDirectInjective.lean
  Standalone pure Lean 4 (v4.36.0, Init-only) resolution of the C2/D2 reduction
  question in Problem 11.7 of Pandey & Pandey (2026),
  "Purity in Module Theory and Its Relatives: A Survey of Foundations,
   Recent Advances and Open Problems",
  Scholars Journal of Physics, Mathematics and Statistics 13(10) (2026), 331-349.
-/

namespace RelativeDirectInjective

universe u v

/-! ### Section 1: Zorn's Lemma (from Classical.choice) -/

section Zorn

attribute [local instance] Classical.propDecidable

variable {α : Type u}

def IsSubset (A B : α → Prop) : Prop := ∀ x, A x → B x

theorem isSubset_refl (A : α → Prop) : IsSubset A A := fun _ h => h

theorem isSubset_trans {A B C : α → Prop} (h1 : IsSubset A B) (h2 : IsSubset B C) :
    IsSubset A C := fun x hx => h2 x (h1 x hx)

theorem isSubset_antisymm {A B : α → Prop} (h1 : IsSubset A B) (h2 : IsSubset B A) :
    A = B := funext fun x => propext ⟨h1 x, h2 x⟩

def IsChain (C : (α → Prop) → Prop) : Prop :=
  ∀ A B, C A → C B → IsSubset A B ∨ IsSubset B A

def sUnion (C : (α → Prop) → Prop) : α → Prop :=
  fun x => ∃ A, C A ∧ A x

/-- Zorn's lemma for a nonempty family of subsets closed under nonempty chain unions. -/
theorem zorn_subset (S : (α → Prop) → Prop)
    (hne : ∃ A, S A)
    (hchain : ∀ C : (α → Prop) → Prop, (∃ A, C A) → (∀ A, C A → S A) → IsChain C → S (sUnion C)) :
    ∃ M, S M ∧ ∀ A, S A → IsSubset M A → IsSubset A M := by
  have ⟨A0, hA0⟩ := hne
  apply Classical.byContradiction
  intro hno
  have hstrict : ∀ A, S A → ∃ B, S B ∧ IsSubset A B ∧ ¬ IsSubset B A := by
    intro A hA
    apply Classical.byContradiction
    intro h
    apply hno
    refine ⟨A, hA, ?_⟩
    intro B hB hAB
    apply Classical.byContradiction
    intro hBA
    exact h ⟨B, hB, hAB, hBA⟩
  let step : (α → Prop) → (α → Prop) := fun A =>
    if h : S A then Classical.choose (hstrict A h) else A
  have step_mem : ∀ A, S A → S (step A) := by
    intro A hA
    show S (if h : S A then Classical.choose (hstrict A h) else A)
    rw [dite_eq_left hA]
    exact (Classical.choose_spec (hstrict A hA)).1
  have step_sub : ∀ A, S A → IsSubset A (step A) := by
    intro A hA
    show IsSubset A (if h : S A then Classical.choose (hstrict A h) else A)
    rw [dite_eq_left hA]
    exact (Classical.choose_spec (hstrict A hA)).2.1
  have step_gt : ∀ A, S A → ¬ IsSubset (step A) A := by
    intro A hA
    show ¬ IsSubset (if h : S A then Classical.choose (hstrict A h) else A) A
    rw [dite_eq_left hA]
    exact (Classical.choose_spec (hstrict A hA)).2.2
  let IsTower (T : (α → Prop) → Prop) : Prop :=
    T A0 ∧
    (∀ A, T A → S A) ∧
    (∀ A, T A → T (step A)) ∧
    (∀ C, (∃ A, C A) → (∀ A, C A → T A) → IsChain C → T (sUnion C))
  let T0 : (α → Prop) → Prop := fun A => ∀ T, IsTower T → T A
  have T0_tower : IsTower T0 := by
    refine ⟨fun _ hT => hT.1, ?_, ?_, ?_⟩
    · intro A hA
      exact hA S ⟨hA0, fun _ h => h, step_mem, hchain⟩
    · intro A hA T hT
      exact hT.2.2.1 A (hA T hT)
    · intro C hneC hC hc T hT
      exact hT.2.2.2 C hneC (fun A hAC => hC A hAC T hT) hc
  have T0_ge_A0 : ∀ A, T0 A → IsSubset A0 A := by
    let T1 : (α → Prop) → Prop := fun A => T0 A ∧ IsSubset A0 A
    have hT1 : IsTower T1 := by
      refine ⟨⟨T0_tower.1, isSubset_refl A0⟩, fun _ h => T0_tower.2.1 _ h.1, ?_, ?_⟩
      · intro A hA
        exact ⟨T0_tower.2.2.1 A hA.1, isSubset_trans hA.2 (step_sub A (T0_tower.2.1 A hA.1))⟩
      · intro C hneC hC hc
        have ⟨B, hBC⟩ := hneC
        refine ⟨T0_tower.2.2.2 C ⟨B, hBC⟩ (fun A hAC => (hC A hAC).1) hc, ?_⟩
        exact fun x hx => ⟨B, hBC, (hC B hBC).2 x hx⟩
    intro A hA
    exact (hA T1 hT1).2
  let IsExtreme (A : α → Prop) : Prop :=
    T0 A ∧ ∀ B, T0 B → IsSubset B A → ¬ IsSubset A B → IsSubset (step B) A
  have extreme_dichotomy : ∀ A, IsExtreme A → ∀ B, T0 B → IsSubset B A ∨ IsSubset (step A) B := by
    intro A hA
    have hAT0 := hA.1
    have hAext := hA.2
    let UA : (α → Prop) → Prop := fun B =>
      T0 B ∧ (IsSubset B A ∨ IsSubset (step A) B)
    have hUA : IsTower UA := by
      refine ⟨⟨T0_tower.1, Or.inl (T0_ge_A0 A hAT0)⟩, fun _ h => T0_tower.2.1 _ h.1, ?_, ?_⟩
      · intro B hB
        refine ⟨T0_tower.2.2.1 B hB.1, ?_⟩
        cases hB.2 with
        | inl hBA =>
          cases Classical.em (IsSubset A B) with
          | inl hAB =>
            have heq : B = A := isSubset_antisymm hBA hAB
            rw [heq]
            exact Or.inr (isSubset_refl _)
          | inr hnAB =>
            exact Or.inl (hAext B hB.1 hBA hnAB)
        | inr hsAB =>
          exact Or.inr (isSubset_trans hsAB (step_sub B (T0_tower.2.1 B hB.1)))
      · intro C hneC hC hc
        refine ⟨T0_tower.2.2.2 C hneC (fun B hBC => (hC B hBC).1) hc, ?_⟩
        cases Classical.em (∀ B, C B → IsSubset B A) with
        | inl hall =>
          exact Or.inl (fun x ⟨B, hBC, hx⟩ => hall B hBC x hx)
        | inr hnotall =>
          have hex : ∃ B, C B ∧ ¬ IsSubset B A := by
            apply Classical.byContradiction
            intro h
            apply hnotall
            intro B hBC
            apply Classical.byContradiction
            intro hnot
            exact h ⟨B, hBC, hnot⟩
          have ⟨B, hBC, hnot⟩ := hex
          cases (hC B hBC).2 with
          | inl hBA => exact False.elim (hnot hBA)
          | inr hsAB => exact Or.inr (fun x hx => ⟨B, hBC, hsAB x hx⟩)
    intro B hBT0
    exact (hBT0 UA hUA).2
  have hExt_tower : IsTower IsExtreme := by
    refine ⟨?_, fun _ h => T0_tower.2.1 _ h.1, ?_, ?_⟩
    · refine ⟨T0_tower.1, ?_⟩
      intro B hBT0 _ hA0B
      exact False.elim (hA0B (T0_ge_A0 B hBT0))
    · intro A hAext
      refine ⟨T0_tower.2.2.1 A hAext.1, ?_⟩
      intro B hBT0 hBsA hsAB
      cases extreme_dichotomy A hAext B hBT0 with
      | inr hsAB' => exact False.elim (hsAB hsAB')
      | inl hBA =>
        cases Classical.em (IsSubset A B) with
        | inl hAB =>
          have heq : B = A := isSubset_antisymm hBA hAB
          rw [heq]
          exact isSubset_refl _
        | inr hnAB =>
          exact isSubset_trans (hAext.2 B hBT0 hBA hnAB) (step_sub A (T0_tower.2.1 A hAext.1))
    · intro C hneC hC hc
      refine ⟨T0_tower.2.2.2 C hneC (fun A hAC => (hC A hAC).1) hc, ?_⟩
      intro B hBT0 hBU hUB
      have hex : ∃ A, C A ∧ ¬ IsSubset (step A) B := by
        apply Classical.byContradiction
        intro hall
        apply hUB
        intro x ⟨A, hAC, hx⟩
        have hsAB : IsSubset (step A) B := by
          apply Classical.byContradiction
          intro hnot
          exact hall ⟨A, hAC, hnot⟩
        exact hsAB x (step_sub A (T0_tower.2.1 A (hC A hAC).1) x hx)
      have ⟨A, hAC, hnsAB⟩ := hex
      have hBA : IsSubset B A := by
        cases extreme_dichotomy A (hC A hAC) B hBT0 with
        | inl h => exact h
        | inr h => exact False.elim (hnsAB h)
      cases Classical.em (IsSubset A B) with
      | inl hAB =>
        have heq : B = A := isSubset_antisymm hBA hAB
        rw [heq]
        have hex2 : ∃ A', C A' ∧ ¬ IsSubset A' A := by
          apply Classical.byContradiction
          intro hall
          apply hUB
          intro x ⟨A', hA'C, hx⟩
          have hA'A : IsSubset A' A := by
            apply Classical.byContradiction
            intro hnot
            exact hall ⟨A', hA'C, hnot⟩
          exact hAB x (hA'A x hx)
        have ⟨A', hA'C, hnA'A⟩ := hex2
        have hAA' : IsSubset A A' := by
          cases hc A A' hAC hA'C with
          | inl h => exact h
          | inr h => exact False.elim (hnA'A h)
        have hsAA' : IsSubset (step A) A' := (hC A' hA'C).2 A (hC A hAC).1 hAA' hnA'A
        exact fun x hx => ⟨A', hA'C, hsAA' x hx⟩
      | inr hnAB =>
        have hsBA : IsSubset (step B) A := (hC A hAC).2 B hBT0 hBA hnAB
        exact fun x hx => ⟨A, hAC, hsBA x hx⟩
  have T0_extreme : ∀ A, T0 A → IsExtreme A := fun A hA => hA IsExtreme hExt_tower
  have T0_chain : IsChain T0 := by
    intro A B hA hB
    cases extreme_dichotomy A (T0_extreme A hA) B hB with
    | inl hBA => exact Or.inr hBA
    | inr hsAB => exact Or.inl (isSubset_trans (step_sub A (T0_tower.2.1 A hA)) hsAB)
  let M := sUnion T0
  have hMT0 : T0 M := T0_tower.2.2.2 T0 ⟨A0, T0_tower.1⟩ (fun _ h => h) T0_chain
  have hsMT0 : T0 (step M) := T0_tower.2.2.1 M hMT0
  have hsMM : IsSubset (step M) M := fun x hx => ⟨step M, hsMT0, hx⟩
  exact step_gt M (T0_tower.2.1 M hMT0) hsMM

end Zorn

/-! ### Section 2: Rings, Modules, Submodules, Quotients, Direct Sums, Short Exact Sequences -/

structure RingData : Type (u + 1) where
  R : Type u
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

structure ModData (R : RingData.{u}) : Type (u + 1) where
  M : Type u
  zero : M
  add : M → M → M
  neg : M → M
  smul : R.R → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

section BasicMod

variable {R : RingData.{u}} {M N P : ModData R}

theorem mod_add_zero (M : ModData R) (x : M.M) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem mod_add_right_neg (M : ModData R) (x : M.M) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

theorem mod_add_left_cancel (M : ModData R) {x y z : M.M} (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

theorem mod_add_right_cancel (M : ModData R) {x y z : M.M} (h : M.add x z = M.add y z) : x = y := by
  rw [M.add_comm x z, M.add_comm y z] at h
  exact mod_add_left_cancel M h

theorem mod_neg_zero (M : ModData R) : M.neg M.zero = M.zero := by
  apply mod_add_right_cancel M (z := M.zero)
  rw [M.add_left_neg, M.zero_add]

theorem mod_neg_neg (M : ModData R) (x : M.M) : M.neg (M.neg x) = x := by
  apply mod_add_right_cancel M (z := M.neg x)
  rw [M.add_left_neg, mod_add_right_neg]

theorem mod_neg_add (M : ModData R) (x y : M.M) : M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply mod_add_right_cancel M (z := M.add x y)
  rw [M.add_left_neg]
  rw [M.add_assoc, ← M.add_assoc (M.neg y) x y, M.add_comm (M.neg y) x, M.add_assoc,
      M.add_left_neg, mod_add_zero, M.add_left_neg]

theorem mod_sub_eq_zero (M : ModData R) {x y : M.M} (h : M.add x (M.neg y) = M.zero) : x = y := by
  apply mod_add_right_cancel M (z := M.neg y)
  rw [h, mod_add_right_neg]

theorem mod_zero_smul (M : ModData R) (x : M.M) : M.smul R.zero x = M.zero := by
  apply mod_add_left_cancel M (x := M.smul R.zero x)
  rw [← M.add_smul, R.zero_add, mod_add_zero]

theorem mod_smul_zero (M : ModData R) (r : R.R) : M.smul r M.zero = M.zero := by
  apply mod_add_left_cancel M (x := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, mod_add_zero]

theorem mod_smul_neg (M : ModData R) (r : R.R) (x : M.M) : M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_add_right_cancel M (z := M.smul r x)
  rw [← M.smul_add, M.add_left_neg, mod_smul_zero, M.add_left_neg]

theorem mod_neg_smul (M : ModData R) (r : R.R) (x : M.M) : M.smul (R.neg r) x = M.neg (M.smul r x) := by
  apply mod_add_right_cancel M (z := M.smul r x)
  rw [← M.add_smul, R.add_left_neg, mod_zero_smul, M.add_left_neg]

theorem mod_sub_self (M : ModData R) (x : M.M) : M.add x (M.neg x) = M.zero :=
  mod_add_right_neg M x

theorem mod_sub_trans (M : ModData R) (x y z : M.M) :
    M.add (M.add x (M.neg y)) (M.add y (M.neg z)) = M.add x (M.neg z) := by
  rw [M.add_assoc, ← M.add_assoc (M.neg y) y (M.neg z), M.add_left_neg, M.zero_add]

theorem mod_neg_sub (M : ModData R) (x y : M.M) :
    M.neg (M.add x (M.neg y)) = M.add y (M.neg x) := by
  rw [mod_neg_add, mod_neg_neg, M.add_comm]

theorem mod_sub_add_sub (M : ModData R) (x1 y1 x2 y2 : M.M) :
    M.add (M.add x1 x2) (M.neg (M.add y1 y2)) =
    M.add (M.add x1 (M.neg y1)) (M.add x2 (M.neg y2)) := by
  rw [mod_neg_add]
  rw [M.add_assoc, ← M.add_assoc x2 (M.neg y1) (M.neg y2), M.add_comm x2 (M.neg y1),
      M.add_assoc (M.neg y1) x2 (M.neg y2), ← M.add_assoc]

structure LinMap (M N : ModData R) : Type u where
  toFun : M.M → N.M
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

theorem LinMap.ext {f g : LinMap M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [LinMap.mk.injEq]
  exact funext h

theorem LinMap.map_zero (f : LinMap M N) : f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  apply mod_add_left_cancel N (x := f.toFun M.zero)
  rw [mod_add_zero]
  exact h.symm

theorem LinMap.map_neg (f : LinMap M N) (x : M.M) : f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_add_right_cancel N (z := f.toFun x)
  rw [← f.map_add, M.add_left_neg, f.map_zero, N.add_left_neg]

def LinMap.id (M : ModData R) : LinMap M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

def LinMap.zero (M N : ModData R) : LinMap M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add N.zero).symm
  map_smul r _ := (mod_smul_zero N r).symm

def LinMap.comp (g : LinMap N P) (f : LinMap M N) : LinMap M P where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]

structure LinEquiv (M N : ModData R) : Type u where
  toMap : LinMap M N
  invMap : LinMap N M
  left_inv : ∀ x, invMap.toFun (toMap.toFun x) = x
  right_inv : ∀ y, toMap.toFun (invMap.toFun y) = y

def LinEquiv.refl (M : ModData R) : LinEquiv M M where
  toMap := LinMap.id M
  invMap := LinMap.id M
  left_inv _ := rfl
  right_inv _ := rfl

def LinEquiv.symm (e : LinEquiv M N) : LinEquiv N M where
  toMap := e.invMap
  invMap := e.toMap
  left_inv := e.right_inv
  right_inv := e.left_inv

def LinEquiv.trans (e1 : LinEquiv M N) (e2 : LinEquiv N P) : LinEquiv M P where
  toMap := e2.toMap.comp e1.toMap
  invMap := e1.invMap.comp e2.invMap
  left_inv x := by simp [LinMap.comp, e2.left_inv, e1.left_inv]
  right_inv z := by simp [LinMap.comp, e1.right_inv, e2.right_inv]

structure Submodule (M : ModData R) : Type u where
  mem : M.M → Prop
  zero_mem : mem M.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (M.add x y)
  neg_mem : ∀ {x}, mem x → mem (M.neg x)
  smul_mem : ∀ r {x}, mem x → mem (M.smul r x)

def subMod (N : Submodule M) : ModData R where
  M := { x : M.M // N.mem x }
  zero := ⟨M.zero, N.zero_mem⟩
  add x y := ⟨M.add x.val y.val, N.add_mem x.property y.property⟩
  neg x := ⟨M.neg x.val, N.neg_mem x.property⟩
  smul r x := ⟨M.smul r x.val, N.smul_mem r x.property⟩
  add_assoc x y z := Subtype.ext (M.add_assoc x.val y.val z.val)
  add_comm x y := Subtype.ext (M.add_comm x.val y.val)
  zero_add x := Subtype.ext (M.zero_add x.val)
  add_left_neg x := Subtype.ext (M.add_left_neg x.val)
  smul_add r x y := Subtype.ext (M.smul_add r x.val y.val)
  add_smul r s x := Subtype.ext (M.add_smul r s x.val)
  mul_smul r s x := Subtype.ext (M.mul_smul r s x.val)
  one_smul x := Subtype.ext (M.one_smul x.val)

def subInc (N : Submodule M) : LinMap (subMod N) M where
  toFun x := x.val
  map_add _ _ := rfl
  map_smul _ _ := rfl

theorem subInc_inj (N : Submodule M) : ∀ x y, (subInc N).toFun x = (subInc N).toFun y → x = y :=
  fun _ _ h => Subtype.ext h

def quotSetoid (M : ModData R) (N : Submodule M) : Setoid M.M where
  r x y := N.mem (M.add x (M.neg y))
  iseqv := {
    refl := fun x => by rw [mod_sub_self]; exact N.zero_mem
    symm := fun {x y} h => by rw [← mod_neg_sub]; exact N.neg_mem h
    trans := fun {x y z} h1 h2 => by rw [← mod_sub_trans M x y z]; exact N.add_mem h1 h2
  }

def QuotMod (M : ModData R) (N : Submodule M) : ModData R where
  M := Quotient (quotSetoid M N)
  zero := Quotient.mk (quotSetoid M N) M.zero
  add := Quotient.lift₂ (fun x y => Quotient.mk (quotSetoid M N) (M.add x y)) (by
    intro x1 x2 y1 y2 h1 h2
    apply Quotient.sound
    show N.mem (M.add (M.add x1 x2) (M.neg (M.add y1 y2)))
    rw [mod_sub_add_sub]
    exact N.add_mem h1 h2)
  neg := Quotient.lift (fun x => Quotient.mk (quotSetoid M N) (M.neg x)) (by
    intro x y h
    apply Quotient.sound
    show N.mem (M.add (M.neg x) (M.neg (M.neg y)))
    rw [mod_neg_neg, M.add_comm, ← mod_neg_sub]
    exact N.neg_mem h)
  smul r := Quotient.lift (fun x => Quotient.mk (quotSetoid M N) (M.smul r x)) (by
    intro x y h
    apply Quotient.sound
    show N.mem (M.add (M.smul r x) (M.neg (M.smul r y)))
    rw [← mod_smul_neg, ← M.smul_add]
    exact N.smul_mem r h)
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
    congrArg (Quotient.mk (quotSetoid M N)) (M.add_assoc x y z)
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y =>
    congrArg (Quotient.mk (quotSetoid M N)) (M.add_comm x y)
  zero_add := fun a => Quotient.inductionOn a fun x =>
    congrArg (Quotient.mk (quotSetoid M N)) (M.zero_add x)
  add_left_neg := fun a => Quotient.inductionOn a fun x =>
    congrArg (Quotient.mk (quotSetoid M N)) (M.add_left_neg x)
  smul_add := fun r a b => Quotient.inductionOn₂ a b fun x y =>
    congrArg (Quotient.mk (quotSetoid M N)) (M.smul_add r x y)
  add_smul := fun r s a => Quotient.inductionOn a fun x =>
    congrArg (Quotient.mk (quotSetoid M N)) (M.add_smul r s x)
  mul_smul := fun r s a => Quotient.inductionOn a fun x =>
    congrArg (Quotient.mk (quotSetoid M N)) (M.mul_smul r s x)
  one_smul := fun a => Quotient.inductionOn a fun x =>
    congrArg (Quotient.mk (quotSetoid M N)) (M.one_smul x)

def quotProj (N : Submodule M) : LinMap M (QuotMod M N) where
  toFun x := Quotient.mk (quotSetoid M N) x
  map_add _ _ := rfl
  map_smul _ _ := rfl

theorem quotProj_surj (N : Submodule M) : ∀ y, ∃ x, (quotProj N).toFun x = y :=
  fun y => Quotient.inductionOn y fun x => ⟨x, rfl⟩

theorem quotProj_eq_zero_iff (N : Submodule M) (x : M.M) :
    (quotProj N).toFun x = (QuotMod M N).zero ↔ N.mem x := by
  constructor
  · intro h
    have hrel : (quotSetoid M N).r x M.zero := Quotient.exact h
    show N.mem x
    have h0 : M.add x (M.neg M.zero) = x := by rw [mod_neg_zero, mod_add_zero]
    rw [← h0]
    exact hrel
  · intro hx
    apply Quotient.sound
    show N.mem (M.add x (M.neg M.zero))
    rw [mod_neg_zero, mod_add_zero]
    exact hx

def ProdMod (M N : ModData R) : ModData R where
  M := M.M × N.M
  zero := (M.zero, N.zero)
  add x y := (M.add x.1 y.1, N.add x.2 y.2)
  neg x := (M.neg x.1, N.neg x.2)
  smul r x := (M.smul r x.1, N.smul r x.2)
  add_assoc x y z := Prod.ext (M.add_assoc x.1 y.1 z.1) (N.add_assoc x.2 y.2 z.2)
  add_comm x y := Prod.ext (M.add_comm x.1 y.1) (N.add_comm x.2 y.2)
  zero_add x := Prod.ext (M.zero_add x.1) (N.zero_add x.2)
  add_left_neg x := Prod.ext (M.add_left_neg x.1) (N.add_left_neg x.2)
  smul_add r x y := Prod.ext (M.smul_add r x.1 y.1) (N.smul_add r x.2 y.2)
  add_smul r s x := Prod.ext (M.add_smul r s x.1) (N.add_smul r s x.2)
  mul_smul r s x := Prod.ext (M.mul_smul r s x.1) (N.mul_smul r s x.2)
  one_smul x := Prod.ext (M.one_smul x.1) (N.one_smul x.2)

def prodInl (M N : ModData R) : LinMap M (ProdMod M N) where
  toFun x := (x, N.zero)
  map_add _ _ := Prod.ext rfl (N.zero_add N.zero).symm
  map_smul r _ := Prod.ext rfl (mod_smul_zero N r).symm

def prodInr (M N : ModData R) : LinMap N (ProdMod M N) where
  toFun y := (M.zero, y)
  map_add _ _ := Prod.ext (M.zero_add M.zero).symm rfl
  map_smul r _ := Prod.ext (mod_smul_zero M r).symm rfl

def prodFst (M N : ModData R) : LinMap (ProdMod M N) M where
  toFun x := x.1
  map_add _ _ := rfl
  map_smul _ _ := rfl

def prodSnd (M N : ModData R) : LinMap (ProdMod M N) N where
  toFun x := x.2
  map_add _ _ := rfl
  map_smul _ _ := rfl

def prodPair (f : LinMap P M) (g : LinMap P N) : LinMap P (ProdMod M N) where
  toFun x := (f.toFun x, g.toFun x)
  map_add x y := Prod.ext (f.map_add x y) (g.map_add x y)
  map_smul r x := Prod.ext (f.map_smul r x) (g.map_smul r x)

def prodCopair (f : LinMap M P) (g : LinMap N P) : LinMap (ProdMod M N) P where
  toFun x := P.add (f.toFun x.1) (g.toFun x.2)
  map_add x y := by
    show P.add (f.toFun (M.add x.1 y.1)) (g.toFun (N.add x.2 y.2)) =
         P.add (P.add (f.toFun x.1) (g.toFun x.2)) (P.add (f.toFun y.1) (g.toFun y.2))
    rw [f.map_add, g.map_add]
    rw [P.add_assoc, ← P.add_assoc (f.toFun y.1) (g.toFun x.2) (g.toFun y.2),
        P.add_comm (f.toFun y.1) (g.toFun x.2), P.add_assoc, ← P.add_assoc]
  map_smul r x := by
    show P.add (f.toFun (M.smul r x.1)) (g.toFun (N.smul r x.2)) =
         P.smul r (P.add (f.toFun x.1) (g.toFun x.2))
    rw [f.map_smul, g.map_smul, P.smul_add]

/-- Short exact sequence `0 → A -f→ B -g→ C → 0`. -/
structure SES (A B C : ModData R) : Type u where
  f : LinMap A B
  g : LinMap B C
  f_inj : ∀ a1 a2, f.toFun a1 = f.toFun a2 → a1 = a2
  g_surj : ∀ c, ∃ b, g.toFun b = c
  exact : ∀ b, g.toFun b = C.zero ↔ ∃ a, f.toFun a = b

def canonSES (N : Submodule M) : SES (subMod N) M (QuotMod M N) where
  f := subInc N
  g := quotProj N
  f_inj := subInc_inj N
  g_surj := quotProj_surj N
  exact b := by
    rw [quotProj_eq_zero_iff]
    constructor
    · intro hb; exact ⟨⟨b, hb⟩, rfl⟩
    · intro ⟨a, ha⟩; rw [← ha]; exact a.property

/-- Isomorphism of short exact sequences. -/
structure SESIso {A1 B1 C1 A2 B2 C2 : ModData R}
    (E1 : SES A1 B1 C1) (E2 : SES A2 B2 C2) : Type u where
  eA : LinEquiv A1 A2
  eB : LinEquiv B1 B2
  eC : LinEquiv C1 C2
  comm_f : ∀ a, eB.toMap.toFun (E1.f.toFun a) = E2.f.toFun (eA.toMap.toFun a)
  comm_g : ∀ b, eC.toMap.toFun (E1.g.toFun b) = E2.g.toFun (eB.toMap.toFun b)

def IsSplitSES {A B C : ModData R} (E : SES A B C) : Prop :=
  ∃ r : LinMap B A, ∀ a, r.toFun (E.f.toFun a) = a

/-- Right-splitting of a short exact sequence is equivalent to left-splitting. -/
theorem isSplitSES_iff_right {A B C : ModData R} (E : SES A B C) :
    IsSplitSES E ↔ ∃ s : LinMap C B, ∀ c, E.g.toFun (s.toFun c) = c := by
  constructor
  · intro ⟨r, hr⟩
    have huniq : ∀ c, ∃ b, E.g.toFun b = c ∧ r.toFun b = A.zero := by
      intro c
      have ⟨b0, hb0⟩ := E.g_surj c
      refine ⟨B.add b0 (B.neg (E.f.toFun (r.toFun b0))), ?_, ?_⟩
      · rw [E.g.map_add, E.g.map_neg, hb0]
        have hgf : E.g.toFun (E.f.toFun (r.toFun b0)) = C.zero := (E.exact _).mpr ⟨r.toFun b0, rfl⟩
        rw [hgf, mod_neg_zero, mod_add_zero]
      · rw [r.map_add, r.map_neg, hr, mod_add_right_neg]
    let sFun : C.M → B.M := fun c => Classical.choose (huniq c)
    have hs_g : ∀ c, E.g.toFun (sFun c) = c := fun c => (Classical.choose_spec (huniq c)).1
    have hs_r : ∀ c, r.toFun (sFun c) = A.zero := fun c => (Classical.choose_spec (huniq c)).2
    have hdet : ∀ b1 b2, E.g.toFun b1 = E.g.toFun b2 → r.toFun b1 = r.toFun b2 → b1 = b2 := by
      intro b1 b2 hg hr12
      have hdiff_g : E.g.toFun (B.add b1 (B.neg b2)) = C.zero := by
        rw [E.g.map_add, E.g.map_neg, hg, mod_add_right_neg]
      have ⟨a, ha⟩ := (E.exact _).mp hdiff_g
      have ha0 : a = A.zero := by
        have h1 := congrArg r.toFun ha
        rw [hr, r.map_add, r.map_neg, hr12, mod_add_right_neg] at h1
        exact h1
      rw [ha0, E.f.map_zero] at ha
      exact mod_sub_eq_zero B ha.symm
    refine ⟨{
      toFun := sFun
      map_add := fun c1 c2 => by
        apply hdet
        · rw [hs_g, E.g.map_add, hs_g, hs_g]
        · rw [hs_r, r.map_add, hs_r, hs_r, A.zero_add]
      map_smul := fun k c => by
        apply hdet
        · rw [hs_g, E.g.map_smul, hs_g]
        · rw [hs_r, r.map_smul, hs_r, mod_smul_zero]
    }, hs_g⟩
  · intro ⟨s, hs⟩
    have hex : ∀ b, ∃ a, E.f.toFun a = B.add b (B.neg (s.toFun (E.g.toFun b))) := by
      intro b
      apply (E.exact _).mp
      rw [E.g.map_add, E.g.map_neg, hs, mod_add_right_neg]
    let rFun : B.M → A.M := fun b => Classical.choose (hex b)
    have hr_spec : ∀ b, E.f.toFun (rFun b) = B.add b (B.neg (s.toFun (E.g.toFun b))) :=
      fun b => Classical.choose_spec (hex b)
    refine ⟨{
      toFun := rFun
      map_add := fun b1 b2 => by
        apply E.f_inj
        rw [hr_spec, E.f.map_add, hr_spec, hr_spec, E.g.map_add, s.map_add, mod_sub_add_sub]
      map_smul := fun k b => by
        apply E.f_inj
        rw [hr_spec, E.f.map_smul, hr_spec, E.g.map_smul, s.map_smul, B.smul_add, mod_smul_neg]
    }, ?_⟩
    intro a
    apply E.f_inj
    rw [hr_spec]
    have hgf : E.g.toFun (E.f.toFun a) = C.zero := (E.exact _).mpr ⟨a, rfl⟩
    rw [hgf, s.map_zero, mod_neg_zero, mod_add_zero]

def IsDirectSummand (N : Submodule M) : Prop :=
  IsSplitSES (canonSES N)

/-- Image submodule of a linear map. -/
def imSub (f : LinMap M N) : Submodule N where
  mem y := ∃ x, f.toFun x = y
  zero_mem := ⟨M.zero, f.map_zero⟩
  add_mem := fun ⟨x1, h1⟩ ⟨x2, h2⟩ => ⟨M.add x1 x2, by rw [f.map_add, h1, h2]⟩
  neg_mem := fun ⟨x, h⟩ => ⟨M.neg x, by rw [f.map_neg, h]⟩
  smul_mem := fun r {_} ⟨x, h⟩ => ⟨M.smul r x, by rw [f.map_smul, h]⟩

/-- Kernel submodule of a linear map. -/
def kerSub (f : LinMap M N) : Submodule M where
  mem x := f.toFun x = N.zero
  zero_mem := f.map_zero
  add_mem := fun h1 h2 => by rw [f.map_add, h1, h2, N.zero_add]
  neg_mem := fun h => by rw [f.map_neg, h, mod_neg_zero]
  smul_mem := fun r {_} h => by rw [f.map_smul, h, mod_smul_zero]

/-- Any SES `0 → A -f→ B -g→ C → 0` is isomorphic to `canonSES (imSub f)`. -/
noncomputable def sesIsoCanon {A B C : ModData R} (E : SES A B C) :
    SESIso E (canonSES (imSub E.f)) := by
  let eA : LinEquiv A (subMod (imSub E.f)) := {
    toMap := {
      toFun := fun a => ⟨E.f.toFun a, ⟨a, rfl⟩⟩
      map_add := fun a1 a2 => Subtype.ext (E.f.map_add a1 a2)
      map_smul := fun r a => Subtype.ext (E.f.map_smul r a)
    }
    invMap := {
      toFun := fun y => Classical.choose y.property
      map_add := fun y1 y2 => by
        apply E.f_inj
        have h1 : E.f.toFun (Classical.choose ((subMod (imSub E.f)).add y1 y2).property) =
            B.add y1.val y2.val := Classical.choose_spec ((subMod (imSub E.f)).add y1 y2).property
        rw [h1, E.f.map_add, Classical.choose_spec y1.property, Classical.choose_spec y2.property]
      map_smul := fun r y => by
        apply E.f_inj
        have h1 : E.f.toFun (Classical.choose ((subMod (imSub E.f)).smul r y).property) =
            B.smul r y.val := Classical.choose_spec ((subMod (imSub E.f)).smul r y).property
        rw [h1, E.f.map_smul, Classical.choose_spec y.property]
    }
    left_inv := fun a => E.f_inj _ _ (Classical.choose_spec (⟨a, rfl⟩ : ∃ x, E.f.toFun x = E.f.toFun a))
    right_inv := fun y => Subtype.ext (Classical.choose_spec y.property)
  }
  let toC : LinMap C (QuotMod B (imSub E.f)) := {
    toFun := fun c => (quotProj (imSub E.f)).toFun (Classical.choose (E.g_surj c))
    map_add := fun c1 c2 => by
      apply Quotient.sound
      show ∃ a, E.f.toFun a = B.add (Classical.choose (E.g_surj (C.add c1 c2)))
        (B.neg (B.add (Classical.choose (E.g_surj c1)) (Classical.choose (E.g_surj c2))))
      apply (E.exact _).mp
      rw [E.g.map_add, E.g.map_neg, E.g.map_add,
          Classical.choose_spec (E.g_surj (C.add c1 c2)),
          Classical.choose_spec (E.g_surj c1),
          Classical.choose_spec (E.g_surj c2), mod_add_right_neg]
    map_smul := fun r c => by
      apply Quotient.sound
      show ∃ a, E.f.toFun a = B.add (Classical.choose (E.g_surj (C.smul r c)))
        (B.neg (B.smul r (Classical.choose (E.g_surj c))))
      apply (E.exact _).mp
      rw [E.g.map_add, E.g.map_neg, E.g.map_smul,
          Classical.choose_spec (E.g_surj (C.smul r c)),
          Classical.choose_spec (E.g_surj c), mod_add_right_neg]
  }
  let invC : LinMap (QuotMod B (imSub E.f)) C := {
    toFun := Quotient.lift E.g.toFun (by
      intro b1 b2 h
      have ⟨a, ha⟩ := h
      have h0 : E.g.toFun (B.add b1 (B.neg b2)) = C.zero := (E.exact _).mpr ⟨a, ha⟩
      rw [E.g.map_add, E.g.map_neg] at h0
      exact mod_sub_eq_zero C h0)
    map_add := fun q1 q2 => Quotient.inductionOn₂ q1 q2 fun b1 b2 => E.g.map_add b1 b2
    map_smul := fun r q => Quotient.inductionOn q fun b => E.g.map_smul r b
  }
  let eC : LinEquiv C (QuotMod B (imSub E.f)) := {
    toMap := toC
    invMap := invC
    left_inv := fun c => Classical.choose_spec (E.g_surj c)
    right_inv := fun q => Quotient.inductionOn q fun b => by
      apply Quotient.sound
      show ∃ a, E.f.toFun a = B.add (Classical.choose (E.g_surj (E.g.toFun b))) (B.neg b)
      apply (E.exact _).mp
      rw [E.g.map_add, E.g.map_neg, Classical.choose_spec (E.g_surj (E.g.toFun b)), mod_add_right_neg]
  }
  exact {
    eA := eA
    eB := LinEquiv.refl B
    eC := eC
    comm_f := fun _ => rfl
    comm_g := fun b => by
      apply Quotient.sound
      show ∃ a, E.f.toFun a = B.add (Classical.choose (E.g_surj (E.g.toFun b))) (B.neg b)
      apply (E.exact _).mp
      rw [E.g.map_add, E.g.map_neg, Classical.choose_spec (E.g_surj (E.g.toFun b)), mod_add_right_neg]
  }

/-- Any injective linear map `f : A → B` embeds into a canonical SES `0 → A -f→ B ↠ B/im(f) → 0`. -/
def sesOfInj (f : LinMap M N) (hinj : ∀ x1 x2, f.toFun x1 = f.toFun x2 → x1 = x2) :
    SES M N (QuotMod N (imSub f)) where
  f := f
  g := quotProj (imSub f)
  f_inj := hinj
  g_surj := quotProj_surj (imSub f)
  exact y := quotProj_eq_zero_iff (imSub f) y

/-- Any surjective linear map `g : B → C` sits in a canonical SES `0 → ker(g) ↪ B -g→ C → 0`. -/
def sesOfSurj (g : LinMap M N) (hsurj : ∀ y, ∃ x, g.toFun x = y) :
    SES (subMod (kerSub g)) M N where
  f := subInc (kerSub g)
  g := g
  f_inj := subInc_inj (kerSub g)
  g_surj := hsurj
  exact x := by
    constructor
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    · intro ⟨a, ha⟩; rw [← ha]; exact a.property

/-- Direct summand of `M × N` given by `M × 0`. -/
def fstSub (M N : ModData R) : Submodule (ProdMod M N) where
  mem x := x.2 = N.zero
  zero_mem := rfl
  add_mem := fun h1 h2 => by show N.add _ _ = N.zero; rw [h1, h2, N.zero_add]
  neg_mem := fun h => by show N.neg _ = N.zero; rw [h, mod_neg_zero]
  smul_mem := fun r {_} h => by show N.smul r _ = N.zero; rw [h, mod_smul_zero]

theorem fstSub_isDirectSummand (M N : ModData R) : IsDirectSummand (fstSub M N) := by
  refine ⟨{
    toFun := fun x => ⟨(x.1, N.zero), rfl⟩
    map_add := fun _ _ => Subtype.ext (Prod.ext rfl (N.zero_add N.zero).symm)
    map_smul := fun r _ => Subtype.ext (Prod.ext rfl (mod_smul_zero N r).symm)
  }, fun a => Subtype.ext (Prod.ext rfl a.property.symm)⟩

def fstSubEquiv (M N : ModData R) : LinEquiv M (subMod (fstSub M N)) where
  toMap := {
    toFun := fun m => ⟨(m, N.zero), rfl⟩
    map_add := fun _ _ => Subtype.ext (Prod.ext rfl (N.zero_add N.zero).symm)
    map_smul := fun r _ => Subtype.ext (Prod.ext rfl (mod_smul_zero N r).symm)
  }
  invMap := {
    toFun := fun x => x.val.1
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl x.property.symm)

/-! ### Section 3: Proper Classes, Relative Injectivity/Projectivity, C2/D2 -/

/-- A proper class of short exact sequences in R-Mod (Buchsbaum / Sklyarenko axioms). -/
structure ProperClass (R : RingData.{u}) : Type (u + 1) where
  mem : ∀ {A B C : ModData R}, SES A B C → Prop
  iso_closed : ∀ {A1 B1 C1 A2 B2 C2 : ModData R} {E1 : SES A1 B1 C1} {E2 : SES A2 B2 C2},
    SESIso E1 E2 → mem E1 → mem E2
  split_mem : ∀ {A B C : ModData R} (E : SES A B C), IsSplitSES E → mem E
  mono_comp : ∀ {A B C D E' F : ModData R}
    (E1 : SES A B D) (E2 : SES B C E') (E3 : SES A C F),
    E3.f = E2.f.comp E1.f → mem E1 → mem E2 → mem E3
  epi_comp : ∀ {A B C D E' F : ModData R}
    (E1 : SES D A B) (E2 : SES E' B C) (E3 : SES F A C),
    E3.g = E2.g.comp E1.g → mem E1 → mem E2 → mem E3
  mono_cancel : ∀ {A B C D E' : ModData R}
    (E1 : SES A B D) (h : LinMap B C) (E3 : SES A C E'),
    E3.f = h.comp E1.f → mem E3 → mem E1
  epi_cancel : ∀ {A B C D E' : ModData R}
    (h : LinMap A B) (E2 : SES D B C) (E3 : SES E' A C),
    E3.g = E2.g.comp h → mem E3 → mem E2

def allProperClass (R : RingData.{u}) : ProperClass R where
  mem _ := True
  iso_closed _ _ := trivial
  split_mem _ _ := trivial
  mono_comp _ _ _ _ _ _ := trivial
  epi_comp _ _ _ _ _ _ := trivial
  mono_cancel _ _ _ _ _ := trivial
  epi_cancel _ _ _ _ _ := trivial

/-- Projectively generated proper class by an indexed family of test modules `T`. -/
def projGenClass {ι : Type v} (T : ι → ModData R) : ProperClass R where
  mem E := ∀ i (φ : LinMap (T i) _), ∃ ψ : LinMap (T i) _, ∀ x, E.g.toFun (ψ.toFun x) = φ.toFun x
  iso_closed iso h1 i φ := by
    have ⟨ψ, hψ⟩ := h1 i (iso.eC.invMap.comp φ)
    refine ⟨iso.eB.toMap.comp ψ, fun x => ?_⟩
    simp only [LinMap.comp] at hψ ⊢
    rw [← iso.comm_g, hψ x, iso.eC.right_inv]
  split_mem E hsplit i φ := by
    have ⟨s, hs⟩ := (isSplitSES_iff_right E).mp hsplit
    exact ⟨s.comp φ, fun x => hs (φ.toFun x)⟩
  mono_comp {A B C D E' F} E1 E2 E3 hcomp h1 h2 i φ := by
    have hind : ∃ p : LinMap F E', ∀ c, p.toFun (E3.g.toFun c) = E2.g.toFun c := by
      refine ⟨{
        toFun := fun x => E2.g.toFun (Classical.choose (E3.g_surj x))
        map_add := fun x1 x2 => by
          have h0 : E3.g.toFun (C.add (Classical.choose (E3.g_surj (F.add x1 x2)))
              (C.neg (C.add (Classical.choose (E3.g_surj x1)) (Classical.choose (E3.g_surj x2))))) = F.zero := by
            rw [E3.g.map_add, E3.g.map_neg, E3.g.map_add,
                Classical.choose_spec (E3.g_surj (F.add x1 x2)),
                Classical.choose_spec (E3.g_surj x1),
                Classical.choose_spec (E3.g_surj x2), mod_add_right_neg]
          have ⟨a, ha⟩ := (E3.exact _).mp h0
          rw [hcomp] at ha; simp only [LinMap.comp] at ha
          have h20 : E2.g.toFun (E2.f.toFun (E1.f.toFun a)) = E'.zero := (E2.exact _).mpr ⟨E1.f.toFun a, rfl⟩
          rw [ha, E2.g.map_add, E2.g.map_neg, E2.g.map_add] at h20
          exact mod_sub_eq_zero E' h20
        map_smul := fun r x => by
          have h0 : E3.g.toFun (C.add (Classical.choose (E3.g_surj (F.smul r x)))
              (C.neg (C.smul r (Classical.choose (E3.g_surj x))))) = F.zero := by
            rw [E3.g.map_add, E3.g.map_neg, E3.g.map_smul,
                Classical.choose_spec (E3.g_surj (F.smul r x)),
                Classical.choose_spec (E3.g_surj x), mod_add_right_neg]
          have ⟨a, ha⟩ := (E3.exact _).mp h0
          rw [hcomp] at ha; simp only [LinMap.comp] at ha
          have h20 : E2.g.toFun (E2.f.toFun (E1.f.toFun a)) = E'.zero := (E2.exact _).mpr ⟨E1.f.toFun a, rfl⟩
          rw [ha, E2.g.map_add, E2.g.map_neg, E2.g.map_smul] at h20
          exact mod_sub_eq_zero E' h20
      }, fun c => by
        have h0 : E3.g.toFun (C.add (Classical.choose (E3.g_surj (E3.g.toFun c))) (C.neg c)) = F.zero := by
          rw [E3.g.map_add, E3.g.map_neg, Classical.choose_spec (E3.g_surj (E3.g.toFun c)), mod_add_right_neg]
        have ⟨a, ha⟩ := (E3.exact _).mp h0
        rw [hcomp] at ha; simp only [LinMap.comp] at ha
        have h20 : E2.g.toFun (E2.f.toFun (E1.f.toFun a)) = E'.zero := (E2.exact _).mpr ⟨E1.f.toFun a, rfl⟩
        rw [ha, E2.g.map_add, E2.g.map_neg] at h20
        exact mod_sub_eq_zero E' h20⟩
    have ⟨p, hp⟩ := hind
    have ⟨ψ2, hψ2⟩ := h2 i (p.comp φ)
    have hdiff : ∀ x, ∃ d : D.M, E3.g.toFun (E2.f.toFun (Classical.choose (E1.g_surj d))) =
        F.add (φ.toFun x) (F.neg (E3.g.toFun (ψ2.toFun x))) := by
      intro x
      have ⟨c, hc⟩ := E3.g_surj (F.add (φ.toFun x) (F.neg (E3.g.toFun (ψ2.toFun x))))
      have hc0 : E2.g.toFun c = E'.zero := by
        rw [← hp, hc, p.map_add, p.map_neg, hp, hψ2 x]
        exact mod_add_right_neg E' _
      have ⟨b, hb⟩ := (E2.exact c).mp hc0
      refine ⟨E1.g.toFun b, ?_⟩
      have h0 : E1.g.toFun (B.add (Classical.choose (E1.g_surj (E1.g.toFun b))) (B.neg b)) = D.zero := by
        rw [E1.g.map_add, E1.g.map_neg, Classical.choose_spec (E1.g_surj (E1.g.toFun b)), mod_add_right_neg]
      have ⟨a, ha⟩ := (E1.exact _).mp h0
      have h3 : E3.g.toFun (E2.f.toFun (B.add (Classical.choose (E1.g_surj (E1.g.toFun b))) (B.neg b))) = F.zero := by
        rw [← ha]
        have : E2.f.toFun (E1.f.toFun a) = E3.f.toFun a := by rw [hcomp]; rfl
        rw [this]
        exact (E3.exact _).mpr ⟨a, rfl⟩
      rw [E2.f.map_add, E2.f.map_neg, E3.g.map_add, E3.g.map_neg, hb, hc] at h3
      exact mod_sub_eq_zero F h3
    have huniqD : ∀ d1 d2 : D.M,
        E3.g.toFun (E2.f.toFun (Classical.choose (E1.g_surj d1))) =
        E3.g.toFun (E2.f.toFun (Classical.choose (E1.g_surj d2))) → d1 = d2 := by
      intro d1 d2 heq
      have h0 : E3.g.toFun (E2.f.toFun (B.add (Classical.choose (E1.g_surj d1))
          (B.neg (Classical.choose (E1.g_surj d2))))) = F.zero := by
        rw [E2.f.map_add, E2.f.map_neg, E3.g.map_add, E3.g.map_neg, heq, mod_add_right_neg]
      have ⟨a, ha⟩ := (E3.exact _).mp h0
      rw [hcomp] at ha
      have hb := E2.f_inj _ _ ha
      have hd0 : E1.g.toFun (B.add (Classical.choose (E1.g_surj d1))
          (B.neg (Classical.choose (E1.g_surj d2)))) = D.zero := (E1.exact _).mpr ⟨a, hb⟩
      rw [E1.g.map_add, E1.g.map_neg, Classical.choose_spec (E1.g_surj d1),
          Classical.choose_spec (E1.g_surj d2)] at hd0
      exact mod_sub_eq_zero D hd0
    let α : LinMap (T i) D := {
      toFun := fun x => Classical.choose (hdiff x)
      map_add := fun x1 x2 => by
        apply huniqD
        rw [Classical.choose_spec (hdiff _)]
        have h0 : E1.g.toFun (B.add (Classical.choose (E1.g_surj (D.add (Classical.choose (hdiff x1)) (Classical.choose (hdiff x2)))))
            (B.neg (B.add (Classical.choose (E1.g_surj (Classical.choose (hdiff x1))))
              (Classical.choose (E1.g_surj (Classical.choose (hdiff x2))))))) = D.zero := by
          rw [E1.g.map_add, E1.g.map_neg, E1.g.map_add,
              Classical.choose_spec (E1.g_surj _),
              Classical.choose_spec (E1.g_surj (Classical.choose (hdiff x1))),
              Classical.choose_spec (E1.g_surj (Classical.choose (hdiff x2))),
              mod_add_right_neg]
        have ⟨a, ha⟩ := (E1.exact _).mp h0
        have h3 : E3.g.toFun (E2.f.toFun (B.add (Classical.choose (E1.g_surj (D.add (Classical.choose (hdiff x1)) (Classical.choose (hdiff x2)))))
            (B.neg (B.add (Classical.choose (E1.g_surj (Classical.choose (hdiff x1))))
              (Classical.choose (E1.g_surj (Classical.choose (hdiff x2)))))))) = F.zero := by
          rw [← ha]
          have : E2.f.toFun (E1.f.toFun a) = E3.f.toFun a := by rw [hcomp]; rfl
          rw [this]; exact (E3.exact _).mpr ⟨a, rfl⟩
        rw [E2.f.map_add, E2.f.map_neg, E2.f.map_add, E3.g.map_add, E3.g.map_neg, E3.g.map_add,
            Classical.choose_spec (hdiff x1), Classical.choose_spec (hdiff x2)] at h3
        have h3' := mod_sub_eq_zero F h3
        rw [h3', φ.map_add, ψ2.map_add, E3.g.map_add, mod_sub_add_sub]
      map_smul := fun r x => by
        apply huniqD
        rw [Classical.choose_spec (hdiff _)]
        have h0 : E1.g.toFun (B.add (Classical.choose (E1.g_surj (D.smul r (Classical.choose (hdiff x)))))
            (B.neg (B.smul r (Classical.choose (E1.g_surj (Classical.choose (hdiff x))))))) = D.zero := by
          rw [E1.g.map_add, E1.g.map_neg, E1.g.map_smul,
              Classical.choose_spec (E1.g_surj _),
              Classical.choose_spec (E1.g_surj (Classical.choose (hdiff x))),
              mod_add_right_neg]
        have ⟨a, ha⟩ := (E1.exact _).mp h0
        have h3 : E3.g.toFun (E2.f.toFun (B.add (Classical.choose (E1.g_surj (D.smul r (Classical.choose (hdiff x)))))
            (B.neg (B.smul r (Classical.choose (E1.g_surj (Classical.choose (hdiff x)))))))) = F.zero := by
          rw [← ha]
          have : E2.f.toFun (E1.f.toFun a) = E3.f.toFun a := by rw [hcomp]; rfl
          rw [this]; exact (E3.exact _).mpr ⟨a, rfl⟩
        rw [E2.f.map_add, E2.f.map_neg, E2.f.map_smul, E3.g.map_add, E3.g.map_neg, E3.g.map_smul,
            Classical.choose_spec (hdiff x)] at h3
        have h3' := mod_sub_eq_zero F h3
        rw [h3', φ.map_smul, ψ2.map_smul, E3.g.map_smul, F.smul_add, mod_smul_neg]
    }
    have ⟨ψ1, hψ1⟩ := h1 i α
    refine ⟨{
      toFun := fun x => C.add (ψ2.toFun x) (E2.f.toFun (ψ1.toFun x))
      map_add := fun x1 x2 => by
        rw [ψ2.map_add, ψ1.map_add, E2.f.map_add]
        rw [C.add_assoc, ← C.add_assoc (ψ2.toFun x2), C.add_comm (ψ2.toFun x2),
            C.add_assoc, ← C.add_assoc]
      map_smul := fun r x => by rw [ψ2.map_smul, ψ1.map_smul, E2.f.map_smul, C.smul_add]
    }, fun x => ?_⟩
    rw [E3.g.map_add]
    have h0 : E1.g.toFun (B.add (ψ1.toFun x) (B.neg (Classical.choose (E1.g_surj (α.toFun x))))) = D.zero := by
      rw [E1.g.map_add, E1.g.map_neg, hψ1 x, Classical.choose_spec (E1.g_surj (α.toFun x)), mod_add_right_neg]
    have ⟨a, ha⟩ := (E1.exact _).mp h0
    have h3 : E3.g.toFun (E2.f.toFun (B.add (ψ1.toFun x) (B.neg (Classical.choose (E1.g_surj (α.toFun x)))))) = F.zero := by
      rw [← ha]
      have : E2.f.toFun (E1.f.toFun a) = E3.f.toFun a := by rw [hcomp]; rfl
      rw [this]; exact (E3.exact _).mpr ⟨a, rfl⟩
    rw [E2.f.map_add, E2.f.map_neg, E3.g.map_add, E3.g.map_neg] at h3
    have h3' := mod_sub_eq_zero F h3
    rw [h3', Classical.choose_spec (hdiff x)]
    rw [F.add_comm (E3.g.toFun (ψ2.toFun x)), F.add_assoc, F.add_left_neg, mod_add_zero]
  epi_comp E1 E2 E3 hcomp h1 h2 i φ := by
    have ⟨ψ2, hψ2⟩ := h2 i φ
    have ⟨ψ1, hψ1⟩ := h1 i ψ2
    refine ⟨ψ1, fun x => ?_⟩
    rw [hcomp]
    show E2.g.toFun (E1.g.toFun (ψ1.toFun x)) = φ.toFun x
    rw [hψ1 x, hψ2 x]
  mono_cancel {A B C D E'} E1 h E3 hcomp h3 i φ := by
    have hbar_ex : ∃ hbar : LinMap D E', ∀ b, hbar.toFun (E1.g.toFun b) = E3.g.toFun (h.toFun b) := by
      refine ⟨{
        toFun := fun d => E3.g.toFun (h.toFun (Classical.choose (E1.g_surj d)))
        map_add := fun d1 d2 => by
          have h0 : E1.g.toFun (B.add (Classical.choose (E1.g_surj (D.add d1 d2)))
              (B.neg (B.add (Classical.choose (E1.g_surj d1)) (Classical.choose (E1.g_surj d2))))) = D.zero := by
            rw [E1.g.map_add, E1.g.map_neg, E1.g.map_add,
                Classical.choose_spec (E1.g_surj (D.add d1 d2)),
                Classical.choose_spec (E1.g_surj d1),
                Classical.choose_spec (E1.g_surj d2), mod_add_right_neg]
          have ⟨a, ha⟩ := (E1.exact _).mp h0
          have h30 : E3.g.toFun (h.toFun (E1.f.toFun a)) = E'.zero := by
            have : h.toFun (E1.f.toFun a) = E3.f.toFun a := by rw [hcomp]; rfl
            rw [this]; exact (E3.exact _).mpr ⟨a, rfl⟩
          rw [ha, h.map_add, h.map_neg, h.map_add, E3.g.map_add, E3.g.map_neg, E3.g.map_add] at h30
          exact mod_sub_eq_zero E' h30
        map_smul := fun r d => by
          have h0 : E1.g.toFun (B.add (Classical.choose (E1.g_surj (D.smul r d)))
              (B.neg (B.smul r (Classical.choose (E1.g_surj d))))) = D.zero := by
            rw [E1.g.map_add, E1.g.map_neg, E1.g.map_smul,
                Classical.choose_spec (E1.g_surj (D.smul r d)),
                Classical.choose_spec (E1.g_surj d), mod_add_right_neg]
          have ⟨a, ha⟩ := (E1.exact _).mp h0
          have h30 : E3.g.toFun (h.toFun (E1.f.toFun a)) = E'.zero := by
            have : h.toFun (E1.f.toFun a) = E3.f.toFun a := by rw [hcomp]; rfl
            rw [this]; exact (E3.exact _).mpr ⟨a, rfl⟩
          rw [ha, h.map_add, h.map_neg, h.map_smul, E3.g.map_add, E3.g.map_neg, E3.g.map_smul] at h30
          exact mod_sub_eq_zero E' h30
      }, fun b => by
        have h0 : E1.g.toFun (B.add (Classical.choose (E1.g_surj (E1.g.toFun b))) (B.neg b)) = D.zero := by
          rw [E1.g.map_add, E1.g.map_neg, Classical.choose_spec (E1.g_surj (E1.g.toFun b)), mod_add_right_neg]
        have ⟨a, ha⟩ := (E1.exact _).mp h0
        have h30 : E3.g.toFun (h.toFun (E1.f.toFun a)) = E'.zero := by
          have : h.toFun (E1.f.toFun a) = E3.f.toFun a := by rw [hcomp]; rfl
          rw [this]; exact (E3.exact _).mpr ⟨a, rfl⟩
        rw [ha, h.map_add, h.map_neg, E3.g.map_add, E3.g.map_neg] at h30
        exact mod_sub_eq_zero E' h30⟩
    have ⟨hbar, hbar_eq⟩ := hbar_ex
    have ⟨ψ, hψ⟩ := h3 i (hbar.comp φ)
    have hexB : ∀ x, ∃ b : B.M, E1.g.toFun b = φ.toFun x ∧ h.toFun b = ψ.toFun x := by
      intro x
      have ⟨b0, hb0⟩ := E1.g_surj (φ.toFun x)
      have hc0 : E3.g.toFun (C.add (ψ.toFun x) (C.neg (h.toFun b0))) = E'.zero := by
        rw [E3.g.map_add, E3.g.map_neg, hψ x, ← hbar_eq b0, hb0]
        show E'.add (hbar.toFun (φ.toFun x)) (E'.neg (hbar.toFun (φ.toFun x))) = E'.zero
        exact mod_add_right_neg E' _
      have ⟨a, ha⟩ := (E3.exact _).mp hc0
      refine ⟨B.add b0 (E1.f.toFun a), ?_, ?_⟩
      · rw [E1.g.map_add, hb0]
        have hgf : E1.g.toFun (E1.f.toFun a) = D.zero := (E1.exact _).mpr ⟨a, rfl⟩
        rw [hgf, mod_add_zero]
      · rw [h.map_add]
        have : h.toFun (E1.f.toFun a) = E3.f.toFun a := by rw [hcomp]; rfl
        rw [this, ha, C.add_comm (h.toFun b0), C.add_assoc, C.add_left_neg, mod_add_zero]
    have huniqB : ∀ b1 b2 : B.M, E1.g.toFun b1 = E1.g.toFun b2 → h.toFun b1 = h.toFun b2 → b1 = b2 := by
      intro b1 b2 hg hh
      have h0 : E1.g.toFun (B.add b1 (B.neg b2)) = D.zero := by
        rw [E1.g.map_add, E1.g.map_neg, hg, mod_add_right_neg]
      have ⟨a, ha⟩ := (E1.exact _).mp h0
      have ha0 : a = A.zero := by
        apply E3.f_inj
        rw [E3.f.map_zero]
        have : E3.f.toFun a = h.toFun (E1.f.toFun a) := by rw [hcomp]; rfl
        rw [this, ha, h.map_add, h.map_neg, hh, mod_add_right_neg]
      rw [ha0, E1.f.map_zero] at ha
      exact mod_sub_eq_zero B ha.symm
    refine ⟨{
      toFun := fun x => Classical.choose (hexB x)
      map_add := fun x1 x2 => by
        apply huniqB
        · rw [(Classical.choose_spec (hexB _)).1, E1.g.map_add,
              (Classical.choose_spec (hexB x1)).1, (Classical.choose_spec (hexB x2)).1, φ.map_add]
        · rw [(Classical.choose_spec (hexB _)).2, h.map_add,
              (Classical.choose_spec (hexB x1)).2, (Classical.choose_spec (hexB x2)).2, ψ.map_add]
      map_smul := fun r x => by
        apply huniqB
        · rw [(Classical.choose_spec (hexB _)).1, E1.g.map_smul,
              (Classical.choose_spec (hexB x)).1, φ.map_smul]
        · rw [(Classical.choose_spec (hexB _)).2, h.map_smul,
              (Classical.choose_spec (hexB x)).2, ψ.map_smul]
    }, fun x => (Classical.choose_spec (hexB x)).1⟩
  epi_cancel h E2 E3 hcomp h3 i φ := by
    have ⟨ψ, hψ⟩ := h3 i φ
    refine ⟨h.comp ψ, fun x => ?_⟩
    have hx := hψ x
    rw [hcomp] at hx
    exact hx

/-- Injectively cogenerated proper class by an indexed family of test modules `C`. -/
def injCogenClass {ι : Type v} (C : ι → ModData R) : ProperClass R where
  mem E := ∀ i (φ : LinMap _ (C i)), ∃ ψ : LinMap _ (C i), ∀ a, ψ.toFun (E.f.toFun a) = φ.toFun a
  iso_closed iso h1 i φ := by
    have ⟨ψ, hψ⟩ := h1 i (φ.comp iso.eA.toMap)
    refine ⟨ψ.comp iso.eB.invMap, fun a => ?_⟩
    simp only [LinMap.comp] at hψ ⊢
    have hcomm := iso.comm_f (iso.eA.invMap.toFun a)
    rw [iso.eA.right_inv] at hcomm
    rw [← hcomm, iso.eB.left_inv, hψ, iso.eA.right_inv]
  split_mem E hsplit i φ := by
    have ⟨r, hr⟩ := hsplit
    exact ⟨φ.comp r, fun a => by simp only [LinMap.comp, hr]⟩
  mono_comp E1 E2 E3 hcomp h1 h2 i φ := by
    have ⟨ψ1, hψ1⟩ := h1 i φ
    have ⟨ψ2, hψ2⟩ := h2 i ψ1
    refine ⟨ψ2, fun a => ?_⟩
    rw [hcomp]
    simp only [LinMap.comp]
    rw [hψ2, hψ1]
  epi_comp {A B C' D E' F} E1 E2 E3 hcomp h1 h2 i φ := by
    -- E1 : 0 → D → A → B → 0, E2 : 0 → E' → B → C' → 0, E3 : 0 → F → A → C' → 0, E3.g = E2.g ∘ E1.g.
    -- Given φ : F → C i, restrict to D ↪ F (since E3.g (E1.f d) = E2.g (E1.g (E1.f d)) = 0),
    -- extend to ψ1 : A → C i via h1; then φ - ψ1|_F kills D, so factors through F/D ≅ E' ↪ B,
    -- extend to ψ2 : B → C i via h2; then ψ := ψ1 + ψ2 ∘ E1.g extends φ!
    have hd_in_f : ∀ d : D.M, ∃ f0 : F.M, E3.f.toFun f0 = E1.f.toFun d := by
      intro d
      apply (E3.exact _).mp
      rw [hcomp]; simp only [LinMap.comp]
      have h0 : E1.g.toFun (E1.f.toFun d) = B.zero := (E1.exact _).mpr ⟨d, rfl⟩
      rw [h0, E2.g.map_zero]
    let inclDF : LinMap D F := {
      toFun := fun d => Classical.choose (hd_in_f d)
      map_add := fun d1 d2 => by
        apply E3.f_inj
        rw [Classical.choose_spec (hd_in_f _), E3.f.map_add,
            Classical.choose_spec (hd_in_f d1), Classical.choose_spec (hd_in_f d2), E1.f.map_add]
      map_smul := fun r d => by
        apply E3.f_inj
        rw [Classical.choose_spec (hd_in_f _), E3.f.map_smul,
            Classical.choose_spec (hd_in_f d), E1.f.map_smul]
    }
    have ⟨ψ1, hψ1⟩ := h1 i (φ.comp inclDF)
    -- Every e : E' lifts to f0 : F with E1.g (E3.f f0) = E2.f e.
    have he_to_f : ∀ e : E'.M, ∃ f0 : F.M, E1.g.toFun (E3.f.toFun f0) = E2.f.toFun e := by
      intro e
      have ⟨a, ha⟩ := E1.g_surj (E2.f.toFun e)
      have ha0 : E3.g.toFun a = C'.zero := by
        rw [hcomp]; simp only [LinMap.comp]; rw [ha]
        exact (E2.exact _).mpr ⟨e, rfl⟩
      have ⟨f0, hf0⟩ := (E3.exact a).mp ha0
      exact ⟨f0, by rw [hf0, ha]⟩
    -- Define δ : F → C i by δ(f0) = φ(f0) - ψ1(E3.f f0); δ vanishes on inclDF(D).
    have hδ_vanish : ∀ f1 f2 : F.M, E1.g.toFun (E3.f.toFun f1) = E1.g.toFun (E3.f.toFun f2) →
        (C i).add (φ.toFun f1) ((C i).neg (ψ1.toFun (E3.f.toFun f1))) =
        (C i).add (φ.toFun f2) ((C i).neg (ψ1.toFun (E3.f.toFun f2))) := by
      intro f1 f2 heq
      have h0 : E1.g.toFun (A.add (E3.f.toFun f1) (A.neg (E3.f.toFun f2))) = B.zero := by
        rw [E1.g.map_add, E1.g.map_neg, heq, mod_add_right_neg]
      have ⟨d, hd⟩ := (E1.exact _).mp h0
      have hf_eq : inclDF.toFun d = F.add f1 (F.neg f2) := by
        apply E3.f_inj
        rw [Classical.choose_spec (hd_in_f d), hd, E3.f.map_add, E3.f.map_neg]
      have hψd := hψ1 d
      simp only [LinMap.comp] at hψd
      rw [hf_eq, hd, φ.map_add, φ.map_neg, ψ1.map_add, ψ1.map_neg] at hψd
      apply mod_sub_eq_zero (C i)
      rw [mod_sub_add_sub, mod_neg_neg, (C i).add_comm ((C i).neg (ψ1.toFun (E3.f.toFun f1))),
          ← mod_neg_sub (C i) (ψ1.toFun (E3.f.toFun f1)) (ψ1.toFun (E3.f.toFun f2)),
          hψd, mod_add_right_neg]
    let α : LinMap E' (C i) := {
      toFun := fun e =>
        let f0 := Classical.choose (he_to_f e)
        (C i).add (φ.toFun f0) ((C i).neg (ψ1.toFun (E3.f.toFun f0)))
      map_add := fun e1 e2 => by
        dsimp only
        have heq : E1.g.toFun (E3.f.toFun (Classical.choose (he_to_f (E'.add e1 e2)))) =
            E1.g.toFun (E3.f.toFun (F.add (Classical.choose (he_to_f e1)) (Classical.choose (he_to_f e2)))) := by
          rw [Classical.choose_spec (he_to_f _), E3.f.map_add, E1.g.map_add,
              Classical.choose_spec (he_to_f e1), Classical.choose_spec (he_to_f e2), E2.f.map_add]
        rw [hδ_vanish _ _ heq, φ.map_add, E3.f.map_add, ψ1.map_add, mod_sub_add_sub]
      map_smul := fun r e => by
        dsimp only
        have heq : E1.g.toFun (E3.f.toFun (Classical.choose (he_to_f (E'.smul r e)))) =
            E1.g.toFun (E3.f.toFun (F.smul r (Classical.choose (he_to_f e)))) := by
          rw [Classical.choose_spec (he_to_f _), E3.f.map_smul, E1.g.map_smul,
              Classical.choose_spec (he_to_f e), E2.f.map_smul]
        rw [hδ_vanish _ _ heq, φ.map_smul, E3.f.map_smul, ψ1.map_smul, (C i).smul_add, mod_smul_neg]
    }
    have ⟨ψ2, hψ2⟩ := h2 i α
    refine ⟨{
      toFun := fun a => (C i).add (ψ1.toFun a) (ψ2.toFun (E1.g.toFun a))
      map_add := fun a1 a2 => by
        rw [ψ1.map_add, E1.g.map_add, ψ2.map_add]
        rw [(C i).add_assoc, ← (C i).add_assoc (ψ1.toFun a2), (C i).add_comm (ψ1.toFun a2),
            (C i).add_assoc, ← (C i).add_assoc]
      map_smul := fun r a => by rw [ψ1.map_smul, E1.g.map_smul, ψ2.map_smul, (C i).smul_add]
    }, fun f0 => ?_⟩
    have h0 : E2.g.toFun (E1.g.toFun (E3.f.toFun f0)) = C'.zero := by
      have : E2.g.toFun (E1.g.toFun (E3.f.toFun f0)) = E3.g.toFun (E3.f.toFun f0) := by rw [hcomp]; rfl
      rw [this]; exact (E3.exact _).mpr ⟨f0, rfl⟩
    have ⟨e, he⟩ := (E2.exact _).mp h0
    dsimp only
    rw [← he, hψ2 e]
    show (C i).add (ψ1.toFun (E3.f.toFun f0))
      ((C i).add (φ.toFun (Classical.choose (he_to_f e)))
        ((C i).neg (ψ1.toFun (E3.f.toFun (Classical.choose (he_to_f e)))))) = φ.toFun f0
    have heq : E1.g.toFun (E3.f.toFun (Classical.choose (he_to_f e))) = E1.g.toFun (E3.f.toFun f0) := by
      rw [Classical.choose_spec (he_to_f e), he]
    rw [hδ_vanish _ _ heq, (C i).add_comm (ψ1.toFun (E3.f.toFun f0)), (C i).add_assoc,
        (C i).add_left_neg, mod_add_zero]
  mono_cancel E1 h E3 hcomp h3 i φ := by
    have ⟨ψ, hψ⟩ := h3 i φ
    refine ⟨ψ.comp h, fun a => ?_⟩
    have ha := hψ a
    rw [hcomp] at ha
    exact ha
  epi_cancel {A B C' D E'} h E2 E3 hcomp h3 i φ := by
    -- E2 : 0 → D → B → C' → 0, E3 : 0 → E' → A → C' → 0, E3.g = E2.g ∘ h.
    -- Induced map htilde : E' → D with E2.f (htilde e) = h (E3.f e).
    have htilde_ex : ∀ e : E'.M, ∃ d : D.M, E2.f.toFun d = h.toFun (E3.f.toFun e) := by
      intro e
      apply (E2.exact _).mp
      have : E2.g.toFun (h.toFun (E3.f.toFun e)) = E3.g.toFun (E3.f.toFun e) := by rw [hcomp]; rfl
      rw [this]; exact (E3.exact _).mpr ⟨e, rfl⟩
    let htilde : LinMap E' D := {
      toFun := fun e => Classical.choose (htilde_ex e)
      map_add := fun e1 e2 => by
        apply E2.f_inj
        rw [Classical.choose_spec (htilde_ex _), E2.f.map_add,
            Classical.choose_spec (htilde_ex e1), Classical.choose_spec (htilde_ex e2),
            E3.f.map_add, h.map_add]
      map_smul := fun r e => by
        apply E2.f_inj
        rw [Classical.choose_spec (htilde_ex _), E2.f.map_smul,
            Classical.choose_spec (htilde_ex e), E3.f.map_smul, h.map_smul]
    }
    have ⟨ψ, hψ⟩ := h3 i (φ.comp htilde)
    -- Pushout: B is generated by h(A) + E2.f(D), and ψ on A agrees with φ on D along E'!
    have hexB : ∀ b : B.M, ∃ (a : A.M) (d : D.M), b = B.add (h.toFun a) (E2.f.toFun d) := by
      intro b
      have ⟨a, ha⟩ := E3.g_surj (E2.g.toFun b)
      have h0 : E2.g.toFun (B.add b (B.neg (h.toFun a))) = C'.zero := by
        rw [E2.g.map_add, E2.g.map_neg]
        have : E2.g.toFun (h.toFun a) = E3.g.toFun a := by rw [hcomp]; rfl
        rw [this, ha, mod_add_right_neg]
      have ⟨d, hd⟩ := (E2.exact _).mp h0
      refine ⟨a, d, ?_⟩
      rw [hd, B.add_comm (h.toFun a), B.add_assoc, B.add_left_neg, mod_add_zero]
    have hwelldef : ∀ (a1 a2 : A.M) (d1 d2 : D.M),
        B.add (h.toFun a1) (E2.f.toFun d1) = B.add (h.toFun a2) (E2.f.toFun d2) →
        (C i).add (ψ.toFun a1) (φ.toFun d1) = (C i).add (ψ.toFun a2) (φ.toFun d2) := by
      intro a1 a2 d1 d2 heq
      have h0 : E3.g.toFun (A.add a1 (A.neg a2)) = C'.zero := by
        rw [hcomp]; simp only [LinMap.comp]; rw [h.map_add, h.map_neg]
        have hdiff : B.add (h.toFun a1) (B.neg (h.toFun a2)) = E2.f.toFun (D.add d2 (D.neg d1)) := by
          rw [E2.f.map_add, E2.f.map_neg]
          apply mod_add_right_cancel B (z := B.add (h.toFun a2) (E2.f.toFun d1))
          rw [B.add_assoc, ← B.add_assoc (B.neg (h.toFun a2)) (h.toFun a2), B.add_left_neg, B.zero_add, heq]
          rw [B.add_comm (h.toFun a2) (E2.f.toFun d1), ← B.add_assoc, B.add_assoc (E2.f.toFun d2),
              B.add_left_neg, mod_add_zero, B.add_comm]
        rw [hdiff]
        exact (E2.exact _).mpr ⟨D.add d2 (D.neg d1), rfl⟩
      have ⟨e, he⟩ := (E3.exact _).mp h0
      have hde : htilde.toFun e = D.add d2 (D.neg d1) := by
        apply E2.f_inj
        rw [Classical.choose_spec (htilde_ex e), he, h.map_add, h.map_neg, E2.f.map_add, E2.f.map_neg]
        apply mod_add_right_cancel B (z := B.add (h.toFun a2) (E2.f.toFun d1))
        rw [B.add_assoc, ← B.add_assoc (B.neg (h.toFun a2)) (h.toFun a2), B.add_left_neg, B.zero_add, heq]
        rw [B.add_comm (h.toFun a2) (E2.f.toFun d1), ← B.add_assoc, B.add_assoc (E2.f.toFun d2),
            B.add_left_neg, mod_add_zero, B.add_comm]
      have hψe := hψ e
      simp only [LinMap.comp] at hψe
      rw [he, hde, ψ.map_add, ψ.map_neg, φ.map_add, φ.map_neg] at hψe
      apply mod_sub_eq_zero (C i)
      rw [mod_sub_add_sub, hψe, ← mod_neg_sub (C i) (φ.toFun d2) (φ.toFun d1), mod_add_right_neg]
    refine ⟨{
      toFun := fun b =>
        let a := Classical.choose (hexB b)
        let d := Classical.choose (Classical.choose_spec (hexB b))
        (C i).add (ψ.toFun a) (φ.toFun d)
      map_add := fun b1 b2 => by
        dsimp only
        have h1 := Classical.choose_spec (Classical.choose_spec (hexB b1))
        have h2 := Classical.choose_spec (Classical.choose_spec (hexB b2))
        have h12 := Classical.choose_spec (Classical.choose_spec (hexB (B.add b1 b2)))
        have heq : B.add (h.toFun (Classical.choose (hexB (B.add b1 b2))))
              (E2.f.toFun (Classical.choose (Classical.choose_spec (hexB (B.add b1 b2))))) =
            B.add (h.toFun (A.add (Classical.choose (hexB b1)) (Classical.choose (hexB b2))))
              (E2.f.toFun (D.add (Classical.choose (Classical.choose_spec (hexB b1)))
                (Classical.choose (Classical.choose_spec (hexB b2))))) := by
          rw [← h12, h.map_add, E2.f.map_add]
          conv => lhs; rw [h1, h2]
          rw [B.add_assoc, ← B.add_assoc (E2.f.toFun (Classical.choose (Classical.choose_spec (hexB b1)))),
              B.add_comm (E2.f.toFun (Classical.choose (Classical.choose_spec (hexB b1)))),
              B.add_assoc, ← B.add_assoc]
        rw [hwelldef _ _ _ _ heq, ψ.map_add, φ.map_add]
        rw [(C i).add_assoc, ← (C i).add_assoc (ψ.toFun _) (φ.toFun _),
            (C i).add_comm (ψ.toFun _) (φ.toFun _), (C i).add_assoc, ← (C i).add_assoc]
      map_smul := fun r b => by
        dsimp only
        have h1 := Classical.choose_spec (Classical.choose_spec (hexB b))
        have hr := Classical.choose_spec (Classical.choose_spec (hexB (B.smul r b)))
        have heq : B.add (h.toFun (Classical.choose (hexB (B.smul r b))))
              (E2.f.toFun (Classical.choose (Classical.choose_spec (hexB (B.smul r b))))) =
            B.add (h.toFun (A.smul r (Classical.choose (hexB b))))
              (E2.f.toFun (D.smul r (Classical.choose (Classical.choose_spec (hexB b))))) := by
          rw [← hr, h.map_smul, E2.f.map_smul]
          conv => lhs; rw [h1]
          exact B.smul_add r _ _
        rw [hwelldef _ _ _ _ heq, ψ.map_smul, φ.map_smul, (C i).smul_add]
    }, fun d => by
      dsimp only
      have hd := Classical.choose_spec (Classical.choose_spec (hexB (E2.f.toFun d)))
      have heq : B.add (h.toFun (Classical.choose (hexB (E2.f.toFun d))))
            (E2.f.toFun (Classical.choose (Classical.choose_spec (hexB (E2.f.toFun d))))) =
          B.add (h.toFun A.zero) (E2.f.toFun d) := by
        rw [← hd, h.map_zero, B.zero_add]
      rw [hwelldef _ _ _ _ heq, ψ.map_zero, (C i).zero_add]⟩

def IsPInjective (P : ProperClass R) (Q : ModData R) : Prop :=
  ∀ {A B C : ModData R} (E : SES A B C), P.mem E →
    ∀ φ : LinMap A Q, ∃ ψ : LinMap B Q, ∀ a, ψ.toFun (E.f.toFun a) = φ.toFun a

def IsInjective (Q : ModData R) : Prop :=
  IsPInjective (allProperClass R) Q

def IsPProjective (P : ProperClass R) (X : ModData R) : Prop :=
  ∀ {A B C : ModData R} (E : SES A B C), P.mem E →
    ∀ φ : LinMap X C, ∃ ψ : LinMap X B, ∀ x, E.g.toFun (ψ.toFun x) = φ.toFun x

def IsProjective (X : ModData R) : Prop :=
  IsPProjective (allProperClass R) X

def HasEnoughPInjectives (P : ProperClass R) : Prop :=
  ∀ A : ModData R, ∃ Q : ModData R, IsPInjective P Q ∧ ∃ (C : ModData R) (E : SES A Q C), P.mem E

def HasEnoughPProjectives (P : ProperClass R) : Prop :=
  ∀ C : ModData R, ∃ X : ModData R, IsPProjective P X ∧ ∃ (A : ModData R) (E : SES A X C), P.mem E

/-- M is P-direct-injective if every P-submodule of M isomorphic to a direct summand is a direct summand. -/
def IsPDirectInjective (P : ProperClass R) (M : ModData R) : Prop :=
  ∀ N : Submodule M, P.mem (canonSES N) →
    (∃ K : Submodule M, IsDirectSummand K ∧ Nonempty (LinEquiv (subMod N) (subMod K))) →
    IsDirectSummand N

/-- M is C2 (direct-injective) if every submodule isomorphic to a direct summand is a direct summand. -/
def IsC2 (M : ModData R) : Prop :=
  ∀ N : Submodule M,
    (∃ K : Submodule M, IsDirectSummand K ∧ Nonempty (LinEquiv (subMod N) (subMod K))) →
    IsDirectSummand N

/-- M is P-direct-projective if for every P-submodule N with M/N isomorphic to a direct summand, N is a direct summand. -/
def IsPDirectProjective (P : ProperClass R) (M : ModData R) : Prop :=
  ∀ N : Submodule M, P.mem (canonSES N) →
    (∃ K : Submodule M, IsDirectSummand K ∧ Nonempty (LinEquiv (QuotMod M N) (subMod K))) →
    IsDirectSummand N

/-- M is D2 (direct-projective) if for every submodule N with M/N isomorphic to a direct summand, N is a direct summand. -/
def IsD2 (M : ModData R) : Prop :=
  ∀ N : Submodule M,
    (∃ K : Submodule M, IsDirectSummand K ∧ Nonempty (LinEquiv (QuotMod M N) (subMod K))) →
    IsDirectSummand N

theorem isC2_imp_isPDirectInjective (P : ProperClass R) (M : ModData R) :
    IsC2 M → IsPDirectInjective P M :=
  fun hC2 N _ hK => hC2 N hK

theorem isD2_imp_isPDirectProjective (P : ProperClass R) (M : ModData R) :
    IsD2 M → IsPDirectProjective P M :=
  fun hD2 N _ hK => hD2 N hK

end BasicMod

/-! ### Section 4: Free Modules, Divisible Abelian Groups, and Injective Embeddings -/

section FreeAndInjective

attribute [local instance] Classical.propDecidable

/-- Dedup a list using classical decidable equality. -/
noncomputable def listDedup {α : Type u} : List α → List α
  | [] => []
  | a :: l => if a ∈ l then listDedup l else a :: listDedup l

theorem mem_listDedup {α : Type u} {a : α} : ∀ {l : List α}, a ∈ listDedup l ↔ a ∈ l
  | [] => Iff.rfl
  | b :: l => by
    simp only [listDedup]
    split
    · next hbl =>
      rw [mem_listDedup]
      constructor
      · intro ha; exact List.mem_cons_of_mem b ha
      · intro ha
        cases List.mem_cons.mp ha with
        | inl heq => rw [heq]; exact hbl
        | inr hal => exact hal
    · next hnbl =>
      simp only [List.mem_cons, mem_listDedup]

inductive ListNodup {α : Type u} : List α → Prop
  | nil : ListNodup []
  | cons {a : α} {l : List α} : a ∉ l → ListNodup l → ListNodup (a :: l)

theorem listDedup_nodup {α : Type u} : ∀ (l : List α), ListNodup (listDedup l)
  | [] => ListNodup.nil
  | b :: l => by
    simp only [listDedup]
    split
    · exact listDedup_nodup l
    · next hnbl =>
      refine ListNodup.cons ?_ (listDedup_nodup l)
      intro hmem
      exact hnbl (mem_listDedup.mp hmem)

/-- Sum of `f i` over a list `l` in a module `M`. -/
def listSum {R : RingData.{u}} (M : ModData R) {I : Type u} (f : I → M.M) : List I → M.M
  | [] => M.zero
  | a :: l => M.add (f a) (listSum M f l)

theorem listSum_append {R : RingData.{u}} (M : ModData R) {I : Type u} (f : I → M.M) :
    ∀ l1 l2 : List I, listSum M f (l1 ++ l2) = M.add (listSum M f l1) (listSum M f l2)
  | [], l2 => (M.zero_add _).symm
  | a :: l1, l2 => by
    simp only [List.cons_append, listSum, listSum_append M f l1 l2, M.add_assoc]

theorem listSum_zero {R : RingData.{u}} (M : ModData R) {I : Type u} (f : I → M.M) :
    ∀ l : List I, (∀ i, i ∈ l → f i = M.zero) → listSum M f l = M.zero
  | [], _ => rfl
  | a :: l, h => by
    simp only [listSum, h a (List.mem_cons_self ..), M.zero_add]
    exact listSum_zero M f l (fun i hi => h i (List.mem_cons_of_mem a hi))

theorem listSum_add {R : RingData.{u}} (M : ModData R) {I : Type u} (f g : I → M.M) :
    ∀ l : List I, listSum M (fun i => M.add (f i) (g i)) l = M.add (listSum M f l) (listSum M g l)
  | [] => (M.zero_add M.zero).symm
  | a :: l => by
    simp only [listSum, listSum_add M f g l]
    rw [M.add_assoc, ← M.add_assoc (g a), M.add_comm (g a), M.add_assoc, ← M.add_assoc]

theorem listSum_smul {R : RingData.{u}} (M : ModData R) {I : Type u} (r : R.R) (f : I → M.M) :
    ∀ l : List I, listSum M (fun i => M.smul r (f i)) l = M.smul r (listSum M f l)
  | [] => (mod_smul_zero M r).symm
  | a :: l => by
    simp only [listSum, listSum_smul M r f l, M.smul_add]

/-- Erase the first occurrence of `x` from a list. -/
noncomputable def listErase {α : Type u} (x : α) : List α → List α
  | [] => []
  | a :: l => if a = x then l else a :: listErase x l

theorem mem_listErase_of_ne {α : Type u} {x y : α} (hne : y ≠ x) :
    ∀ {l : List α}, y ∈ listErase x l ↔ y ∈ l
  | [] => Iff.rfl
  | a :: l => by
    simp only [listErase]
    split
    · next hax =>
      constructor
      · intro h; exact List.mem_cons_of_mem a h
      · intro h
        cases List.mem_cons.mp h with
        | inl hya => exact False.elim (hne (hya.trans hax))
        | inr hyl => exact hyl
    · simp only [List.mem_cons, mem_listErase_of_ne hne]

theorem not_mem_listErase_of_nodup {α : Type u} {x : α} :
    ∀ {l : List α}, ListNodup l → x ∉ listErase x l
  | [], _ => fun h => by cases h
  | a :: l, ListNodup.cons hna hnd => by
    simp only [listErase]
    split
    · next hax => rw [← hax]; exact hna
    · next hnax =>
      intro hmem
      cases List.mem_cons.mp hmem with
      | inl hxa => exact hnax hxa.symm
      | inr hxl => exact not_mem_listErase_of_nodup hnd hxl

theorem listNodup_erase {α : Type u} (x : α) :
    ∀ {l : List α}, ListNodup l → ListNodup (listErase x l)
  | [], _ => ListNodup.nil
  | a :: l, ListNodup.cons hna hnd => by
    simp only [listErase]
    split
    · exact hnd
    · next hnax =>
      refine ListNodup.cons ?_ (listNodup_erase x hnd)
      intro hmem
      exact hna ((mem_listErase_of_ne hnax).mp hmem)

theorem listSum_erase {R : RingData.{u}} (M : ModData R) {I : Type u} (f : I → M.M) {x : I} :
    ∀ {l : List I}, x ∈ l → listSum M f l = M.add (f x) (listSum M f (listErase x l))
  | [], h => by cases h
  | a :: l, h => by
    simp only [listErase]
    split
    · next hax => rw [hax]; rfl
    · next hnax =>
      cases List.mem_cons.mp h with
      | inl hxa => exact False.elim (hnax hxa.symm)
      | inr hxl =>
        simp only [listSum, listSum_erase M f hxl]
        rw [← M.add_assoc, M.add_comm (f a) (f x), M.add_assoc]

theorem listSum_eq_of_nodup {R : RingData.{u}} (M : ModData R) {I : Type u} (f : I → M.M) :
    ∀ {l1 l2 : List I}, ListNodup l1 → ListNodup l2 →
      (∀ i, f i ≠ M.zero → (i ∈ l1 ↔ i ∈ l2)) →
      listSum M f l1 = listSum M f l2
  | [], l2, _, _, hsupp => by
    symm
    apply listSum_zero
    intro i hi
    apply Classical.byContradiction
    intro hne
    have hmem : i ∈ ([] : List I) := (hsupp i hne).mpr hi
    cases hmem
  | a :: l1, l2, ListNodup.cons hna hnd1, hnd2, hsupp => by
    cases Classical.em (f a = M.zero) with
    | inl hfa0 =>
      simp only [listSum, hfa0, M.zero_add]
      apply listSum_eq_of_nodup M f hnd1 hnd2
      intro i hi
      have hne : i ≠ a := fun heq => hi (heq ▸ hfa0)
      have h1 := hsupp i hi
      simp only [List.mem_cons] at h1
      constructor
      · intro hil1; exact h1.mp (Or.inr hil1)
      · intro hil2
        cases h1.mpr hil2 with
        | inl hia => exact False.elim (hne hia)
        | inr hil1 => exact hil1
    | inr hfane =>
      have ha2 : a ∈ l2 := (hsupp a hfane).mp (List.mem_cons_self ..)
      rw [listSum_erase M f ha2]
      simp only [listSum]
      apply congrArg (M.add (f a))
      apply listSum_eq_of_nodup M f hnd1 (listNodup_erase a hnd2)
      intro i hi
      cases Classical.em (i = a) with
      | inl hia =>
        rw [hia]
        exact ⟨fun h => False.elim (hna h), fun h => False.elim (not_mem_listErase_of_nodup hnd2 h)⟩
      | inr hne =>
        rw [mem_listErase_of_ne hne]
        have h1 := hsupp i hi
        simp only [List.mem_cons] at h1
        constructor
        · intro hil1; exact h1.mp (Or.inr hil1)
        · intro hil2
          cases h1.mpr hil2 with
          | inl hia => exact False.elim (hne hia)
          | inr hil1 => exact hil1

/-- Free left `R`-module on an index type `I : Type u`. -/
def FinSupp (I : Type u) (R : RingData.{u}) : ModData R where
  M := { f : I → R.R // ∃ l : List I, ∀ i, i ∉ l → f i = R.zero }
  zero := ⟨fun _ => R.zero, ⟨[], fun _ _ => rfl⟩⟩
  add f g := ⟨fun i => R.add (f.val i) (g.val i), by
    have ⟨lf, hlf⟩ := f.property
    have ⟨lg, hlg⟩ := g.property
    refine ⟨lf ++ lg, fun i hi => ?_⟩
    dsimp only
    have hf : i ∉ lf := fun h => hi (List.mem_append_left lg h)
    have hg : i ∉ lg := fun h => hi (List.mem_append_right lf h)
    rw [hlf i hf, hlg i hg, R.zero_add]⟩
  neg f := ⟨fun i => R.neg (f.val i), by
    have ⟨lf, hlf⟩ := f.property
    refine ⟨lf, fun i hi => ?_⟩
    dsimp only
    rw [hlf i hi]
    have h0 : R.add (R.neg R.zero) R.zero = R.zero := R.add_left_neg R.zero
    rw [R.add_comm, R.zero_add] at h0
    exact h0⟩
  smul r f := ⟨fun i => R.mul r (f.val i), by
    have ⟨lf, hlf⟩ := f.property
    refine ⟨lf, fun i hi => ?_⟩
    dsimp only
    rw [hlf i hi]
    -- R.mul r R.zero = R.zero
    have h1 : R.mul r (R.add R.zero R.zero) = R.add (R.mul r R.zero) (R.mul r R.zero) :=
      R.left_distrib r R.zero R.zero
    rw [R.zero_add] at h1
    have h2 := congrArg (R.add (R.neg (R.mul r R.zero))) h1
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
    exact h2.symm⟩
  add_assoc f g h := Subtype.ext (funext fun i => R.add_assoc (f.val i) (g.val i) (h.val i))
  add_comm f g := Subtype.ext (funext fun i => R.add_comm (f.val i) (g.val i))
  zero_add f := Subtype.ext (funext fun i => R.zero_add (f.val i))
  add_left_neg f := Subtype.ext (funext fun i => R.add_left_neg (f.val i))
  smul_add r f g := Subtype.ext (funext fun i => R.left_distrib r (f.val i) (g.val i))
  add_smul r s f := Subtype.ext (funext fun i => R.right_distrib r s (f.val i))
  mul_smul r s f := Subtype.ext (funext fun i => R.mul_assoc r s (f.val i))
  one_smul f := Subtype.ext (funext fun i => R.one_mul (f.val i))

noncomputable def finSuppSingle {I : Type u} (R : RingData.{u}) (i0 : I) (r : R.R) :
    (FinSupp I R).M :=
  ⟨fun i => if i = i0 then r else R.zero,
   ⟨[i0], fun i hi => by
     have hne : i ≠ i0 := fun h => hi (h ▸ List.mem_cons_self ..)
     exact ite_eq_right hne⟩⟩

noncomputable def finSuppEval {I : Type u} {R : RingData.{u}} {M : ModData R}
    (v : I → M.M) : LinMap (FinSupp I R) M where
  toFun f := listSum M (fun i => M.smul (f.val i) (v i)) (listDedup (Classical.choose f.property))
  map_add f g := by
    let lf := Classical.choose f.property
    let lg := Classical.choose g.property
    let lfg := Classical.choose ((FinSupp I R).add f g).property
    let lall := listDedup (lf ++ lg ++ lfg)
    have hnd_all := listDedup_nodup (lf ++ lg ++ lfg)
    have h1 : listSum M (fun i => M.smul (R.add (f.val i) (g.val i)) (v i)) (listDedup lfg) =
        listSum M (fun i => M.smul (R.add (f.val i) (g.val i)) (v i)) lall := by
      apply listSum_eq_of_nodup M _ (listDedup_nodup lfg) hnd_all
      intro i hi
      rw [mem_listDedup, mem_listDedup]
      have hne : R.add (f.val i) (g.val i) ≠ R.zero := fun h0 => hi (by rw [h0, mod_zero_smul])
      have hilfg : i ∈ lfg := Classical.byContradiction fun hnot => hne (Classical.choose_spec ((FinSupp I R).add f g).property i hnot)
      exact ⟨fun _ => List.mem_append_right _ hilfg, fun _ => hilfg⟩
    have h2 : listSum M (fun i => M.smul (f.val i) (v i)) (listDedup lf) =
        listSum M (fun i => M.smul (f.val i) (v i)) lall := by
      apply listSum_eq_of_nodup M _ (listDedup_nodup lf) hnd_all
      intro i hi
      rw [mem_listDedup, mem_listDedup]
      have hne : f.val i ≠ R.zero := fun h0 => hi (by rw [h0, mod_zero_smul])
      have hilf : i ∈ lf := Classical.byContradiction fun hnot => hne (Classical.choose_spec f.property i hnot)
      exact ⟨fun _ => List.mem_append_left _ (List.mem_append_left _ hilf), fun _ => hilf⟩
    have h3 : listSum M (fun i => M.smul (g.val i) (v i)) (listDedup lg) =
        listSum M (fun i => M.smul (g.val i) (v i)) lall := by
      apply listSum_eq_of_nodup M _ (listDedup_nodup lg) hnd_all
      intro i hi
      rw [mem_listDedup, mem_listDedup]
      have hne : g.val i ≠ R.zero := fun h0 => hi (by rw [h0, mod_zero_smul])
      have hilg : i ∈ lg := Classical.byContradiction fun hnot => hne (Classical.choose_spec g.property i hnot)
      exact ⟨fun _ => List.mem_append_left _ (List.mem_append_right _ hilg), fun _ => hilg⟩
    show listSum M (fun i => M.smul (R.add (f.val i) (g.val i)) (v i)) (listDedup lfg) =
         M.add (listSum M (fun i => M.smul (f.val i) (v i)) (listDedup lf))
               (listSum M (fun i => M.smul (g.val i) (v i)) (listDedup lg))
    rw [h1, h2, h3, ← listSum_add]
    have hfun : (fun i => M.smul (R.add (f.val i) (g.val i)) (v i)) =
        (fun i => M.add (M.smul (f.val i) (v i)) (M.smul (g.val i) (v i))) :=
      funext fun i => M.add_smul (f.val i) (g.val i) (v i)
    rw [hfun]
  map_smul r f := by
    let lf := Classical.choose f.property
    let lrf := Classical.choose ((FinSupp I R).smul r f).property
    let lall := listDedup (lf ++ lrf)
    have hnd_all := listDedup_nodup (lf ++ lrf)
    have h1 : listSum M (fun i => M.smul (R.mul r (f.val i)) (v i)) (listDedup lrf) =
        listSum M (fun i => M.smul (R.mul r (f.val i)) (v i)) lall := by
      apply listSum_eq_of_nodup M _ (listDedup_nodup lrf) hnd_all
      intro i hi
      rw [mem_listDedup, mem_listDedup]
      have hne : R.mul r (f.val i) ≠ R.zero := fun h0 => hi (by rw [h0, mod_zero_smul])
      have hilrf : i ∈ lrf := Classical.byContradiction fun hnot => hne (Classical.choose_spec ((FinSupp I R).smul r f).property i hnot)
      exact ⟨fun _ => List.mem_append_right _ hilrf, fun _ => hilrf⟩
    have h2 : listSum M (fun i => M.smul (f.val i) (v i)) (listDedup lf) =
        listSum M (fun i => M.smul (f.val i) (v i)) lall := by
      apply listSum_eq_of_nodup M _ (listDedup_nodup lf) hnd_all
      intro i hi
      rw [mem_listDedup, mem_listDedup]
      have hne : f.val i ≠ R.zero := fun h0 => hi (by rw [h0, mod_zero_smul])
      have hilf : i ∈ lf := Classical.byContradiction fun hnot => hne (Classical.choose_spec f.property i hnot)
      exact ⟨fun _ => List.mem_append_left _ hilf, fun _ => hilf⟩
    show listSum M (fun i => M.smul (R.mul r (f.val i)) (v i)) (listDedup lrf) =
         M.smul r (listSum M (fun i => M.smul (f.val i) (v i)) (listDedup lf))
    rw [h1, h2, ← listSum_smul]
    have hfun : (fun i => M.smul (R.mul r (f.val i)) (v i)) =
        (fun i => M.smul r (M.smul (f.val i) (v i))) :=
      funext fun i => M.mul_smul r (f.val i) (v i)
    rw [hfun]

theorem finSuppEval_single {I : Type u} {R : RingData.{u}} {M : ModData R}
    (v : I → M.M) (i0 : I) (r : R.R) :
    (finSuppEval v).toFun (finSuppSingle R i0 r) = M.smul r (v i0) := by
  let f := finSuppSingle R i0 r
  have h1 : listSum M (fun i => M.smul (f.val i) (v i)) (listDedup (Classical.choose f.property)) =
      listSum M (fun i => M.smul (f.val i) (v i)) [i0] := by
    apply listSum_eq_of_nodup M _ (listDedup_nodup _) (ListNodup.cons (by intro h; cases h) ListNodup.nil)
    intro i hi
    rw [mem_listDedup]
    have hne : f.val i ≠ R.zero := fun h0 => hi (by rw [h0, mod_zero_smul])
    have hieq : i = i0 := Classical.byContradiction fun h => hne (ite_eq_right h)
    have hil : i ∈ Classical.choose f.property :=
      Classical.byContradiction fun hnot => hne (Classical.choose_spec f.property i hnot)
    rw [hieq]
    exact ⟨fun _ => List.mem_cons_self .., fun _ => hieq ▸ hil⟩
  show listSum M (fun i => M.smul (f.val i) (v i)) (listDedup (Classical.choose f.property)) = M.smul r (v i0)
  rw [h1]
  simp only [listSum, f, finSuppSingle, mod_add_zero, ite_true]

theorem finSupp_ext_linMap {I : Type u} {R : RingData.{u}} {M : ModData R}
    (φ : LinMap (FinSupp I R) M) (f : (FinSupp I R).M) :
    φ.toFun f = (finSuppEval (fun i => φ.toFun (finSuppSingle R i R.one))).toFun f := by
  let l := listDedup (Classical.choose f.property)
  have hf_eq : f = listSum (FinSupp I R) (fun i => finSuppSingle R i (f.val i)) l := by
    apply Subtype.ext
    funext j
    have hval : ∀ (ls : List I), (listSum (FinSupp I R) (fun i => finSuppSingle R i (f.val i)) ls).val j =
        if j ∈ ls then (if ListNodup ls then f.val j else (listSum (FinSupp I R) (fun i => finSuppSingle R i (f.val i)) ls).val j)
        else R.zero := by
      intro ls
      induction ls with
      | nil => simp [listSum, FinSupp]
      | cons a rest ih =>
        cases Classical.em (ListNodup (a :: rest)) with
        | inr hnot =>
          cases Classical.em (j ∈ a :: rest) with
          | inl hmem => rw [ite_eq_left hmem, ite_eq_right hnot]
          | inr hnmem =>
            rw [ite_eq_right hnmem]
            have hne : j ≠ a := fun h => hnmem (h ▸ List.mem_cons_self ..)
            have hnr : j ∉ rest := fun h => hnmem (List.mem_cons_of_mem a h)
            show R.add (if j = a then f.val a else R.zero) ((listSum (FinSupp I R) (fun i => finSuppSingle R i (f.val i)) rest).val j) = R.zero
            rw [ite_eq_right hne, R.zero_add]
            have ih' := ih
            rw [ite_eq_right hnr] at ih'
            exact ih'
        | inl hnd =>
          cases hnd with
          | cons hna hndr =>
            cases Classical.em (j ∈ a :: rest) with
            | inr hnmem =>
              rw [ite_eq_right hnmem]
              have hne : j ≠ a := fun h => hnmem (h ▸ List.mem_cons_self ..)
              have hnr : j ∉ rest := fun h => hnmem (List.mem_cons_of_mem a h)
              show R.add (if j = a then f.val a else R.zero) ((listSum (FinSupp I R) (fun i => finSuppSingle R i (f.val i)) rest).val j) = R.zero
              rw [ite_eq_right hne, R.zero_add]
              have ih' := ih
              rw [ite_eq_right hnr] at ih'
              exact ih'
            | inl hmem =>
              rw [ite_eq_left hmem, ite_eq_left (ListNodup.cons hna hndr)]
              show R.add (if j = a then f.val a else R.zero) ((listSum (FinSupp I R) (fun i => finSuppSingle R i (f.val i)) rest).val j) = f.val j
              cases Classical.em (j = a) with
              | inl hja =>
                rw [ite_eq_left hja, hja]
                have ih' := ih
                rw [hja, ite_eq_right hna] at ih'
                rw [ih', R.add_comm, R.zero_add]
              | inr hne =>
                rw [ite_eq_right hne, R.zero_add]
                have hjr : j ∈ rest := by
                  cases List.mem_cons.mp hmem with
                  | inl h => exact False.elim (hne h)
                  | inr h => exact h
                have ih' := ih
                rw [ite_eq_left hjr, ite_eq_left hndr] at ih'
                exact ih'
    have hnd := listDedup_nodup (Classical.choose f.property)
    have hv := hval l
    cases Classical.em (j ∈ l) with
    | inl hjl =>
      rw [ite_eq_left hjl, ite_eq_left hnd] at hv
      exact hv.symm
    | inr hnjl =>
      rw [ite_eq_right hnjl] at hv
      rw [hv]
      exact Classical.choose_spec f.property j (fun h => hnjl (mem_listDedup.mpr h))
  have hmap : ∀ (ls : List I), φ.toFun (listSum (FinSupp I R) (fun i => finSuppSingle R i (f.val i)) ls) =
      listSum M (fun i => M.smul (f.val i) (φ.toFun (finSuppSingle R i R.one))) ls := by
    intro ls
    induction ls with
    | nil => exact φ.map_zero
    | cons a rest ih =>
      simp only [listSum, φ.map_add, ih]
      apply congrArg (fun z => M.add z _)
      have hs : finSuppSingle R a (f.val a) = (FinSupp I R).smul (f.val a) (finSuppSingle R a R.one) := by
        apply Subtype.ext; funext i
        show (if i = a then f.val a else R.zero) = R.mul (f.val a) (if i = a then R.one else R.zero)
        cases Classical.em (i = a) with
        | inl h => rw [ite_eq_left h, ite_eq_left h, R.mul_one]
        | inr h =>
          rw [ite_eq_right h, ite_eq_right h]
          have h1 : R.mul (f.val a) (R.add R.zero R.zero) = R.add (R.mul (f.val a) R.zero) (R.mul (f.val a) R.zero) :=
            R.left_distrib _ _ _
          rw [R.zero_add] at h1
          have h2 := congrArg (R.add (R.neg (R.mul (f.val a) R.zero))) h1
          rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
          exact h2
      rw [hs, φ.map_smul]
  conv => lhs; rw [hf_eq]
  exact hmap l

theorem finSupp_isProjective (I : Type u) (R : RingData.{u}) :
    IsProjective (FinSupp I R) := by
  intro A B C E _ φ
  let v : I → B.M := fun i => Classical.choose (E.g_surj (φ.toFun (finSuppSingle R i R.one)))
  refine ⟨finSuppEval v, fun f => ?_⟩
  rw [finSupp_ext_linMap φ f]
  show E.g.toFun ((finSuppEval v).toFun f) = (finSuppEval (fun i => φ.toFun (finSuppSingle R i R.one))).toFun f
  let l := listDedup (Classical.choose f.property)
  have hmap : ∀ (ls : List I), E.g.toFun (listSum B (fun i => B.smul (f.val i) (v i)) ls) =
      listSum C (fun i => C.smul (f.val i) (φ.toFun (finSuppSingle R i R.one))) ls := by
    intro ls
    induction ls with
    | nil => exact E.g.map_zero
    | cons a rest ih =>
      simp only [listSum, E.g.map_add, E.g.map_smul, ih]
      rw [Classical.choose_spec (E.g_surj (φ.toFun (finSuppSingle R a R.one)))]
  exact hmap l

theorem exists_projective_surj {R : RingData.{u}} (M : ModData R) :
    ∃ (X : ModData R) (π : LinMap X M), IsProjective X ∧ (∀ m, ∃ x, π.toFun x = m) := by
  refine ⟨FinSupp M.M R, finSuppEval (fun m => m), finSupp_isProjective M.M R, ?_⟩
  intro m
  refine ⟨finSuppSingle R m R.one, ?_⟩
  rw [finSuppEval_single, M.one_smul]

/-! ### Section 4b: Divisible Abelian Groups, Baer's Criterion over Z, and Injective Embeddings -/

/-- Well-ordering of Nat (classical). -/
theorem exists_least_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  have ⟨n, hn⟩ := h
  suffices ∀ N, ∀ k, k ≤ N → P k → ∃ m, P m ∧ ∀ j, j < m → ¬ P j from this n n (Nat.le_refl n) hn
  intro N
  induction N with
  | zero =>
    intro k hk hPk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [hk0] at hPk
    exact ⟨0, hPk, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ N ih =>
    intro k hk hPk
    cases Classical.em (∃ j, j ≤ N ∧ P j) with
    | inl hex =>
      have ⟨j, hjN, hPj⟩ := hex
      exact ih j hjN hPj
    | inr hno =>
      refine ⟨k, hPk, ?_⟩
      intro j hjk hPj
      have hjN : j ≤ N := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hjk hk)
      exact hno ⟨j, hjN, hPj⟩

abbrev IntRing : RingData.{0} where
  R := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

abbrev uliftRing (R : RingData.{0}) : RingData.{u} where
  R := ULift.{u} R.R
  zero := ULift.up R.zero
  one := ULift.up R.one
  add a b := ULift.up (R.add a.down b.down)
  neg a := ULift.up (R.neg a.down)
  mul a b := ULift.up (R.mul a.down b.down)
  add_assoc a b c := congrArg ULift.up (R.add_assoc a.down b.down c.down)
  add_comm a b := congrArg ULift.up (R.add_comm a.down b.down)
  zero_add a := congrArg ULift.up (R.zero_add a.down)
  add_left_neg a := congrArg ULift.up (R.add_left_neg a.down)
  mul_assoc a b c := congrArg ULift.up (R.mul_assoc a.down b.down c.down)
  one_mul a := congrArg ULift.up (R.one_mul a.down)
  mul_one a := congrArg ULift.up (R.mul_one a.down)
  left_distrib a b c := congrArg ULift.up (R.left_distrib a.down b.down c.down)
  right_distrib a b c := congrArg ULift.up (R.right_distrib a.down b.down c.down)

/-- Raw rational numbers as pairs `(num, den)` with `den > 0`. -/
structure RawRat where
  num : Int
  den : Nat
  den_pos : den > 0

def rawRatSetoid : Setoid RawRat where
  r a b := a.num * (b.den : Int) = b.num * (a.den : Int)
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {a b c} h1 h2 => by
      have hbpos := b.den_pos
      have hb : (b.den : Int) ≠ 0 := by omega
      have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
        calc (a.num * (c.den : Int)) * (b.den : Int)
            = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
          _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
          _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
          _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
          _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_right hb hmul
  }

def RatQ : Type 0 := Quotient rawRatSetoid

def ratMk (num : Int) (den : Nat) (h : den > 0) : RatQ :=
  Quotient.mk rawRatSetoid ⟨num, den, h⟩

def ratAdd : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => ratMk (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (by
      intro a1 b1 a2 b2 ha hb
      apply Quotient.sound
      show (a1.num * b1.den + b1.num * a1.den) * ((a2.den * b2.den : Nat) : Int) =
           (a2.num * b2.den + b2.num * a2.den) * ((a1.den * b1.den : Nat) : Int)
      simp only [Int.natCast_mul]
      have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
        calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
            = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (b1.den : Int), Int.mul_comm (b1.den : Int) (a2.den : Int),
                  Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
          _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
          _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int), ← Int.mul_assoc (a1.den : Int),
                  Int.mul_comm (a1.den : Int) (b2.den : Int), Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
      have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
        calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
            = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int), ← Int.mul_assoc (a1.den : Int),
                  Int.mul_comm (a1.den : Int) (b2.den : Int), Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
          _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
          _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int), ← Int.mul_assoc (b1.den : Int),
                  Int.mul_comm (b1.den : Int) (a2.den : Int), Int.mul_assoc (a2.den : Int), ← Int.mul_assoc,
                  Int.mul_comm (b1.den : Int) (a1.den : Int)]
      rw [Int.add_mul, Int.add_mul, h1, h2])

def ratNeg : RatQ → RatQ :=
  Quotient.lift (fun a => ratMk (-a.num) a.den a.den_pos) (by
    intro a b h
    apply Quotient.sound
    show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
    rw [Int.neg_mul, Int.neg_mul, h])

def ratMul : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => ratMk (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (by
      intro a1 b1 a2 b2 ha hb
      apply Quotient.sound
      show (a1.num * b1.num) * ((a2.den * b2.den : Nat) : Int) =
           (a2.num * b2.num) * ((a1.den * b1.den : Nat) : Int)
      simp only [Int.natCast_mul]
      calc (a1.num * b1.num) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc b1.num, Int.mul_comm b1.num (a2.den : Int),
                Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
        _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
        _ = (a2.num * b2.num) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (a1.den : Int), Int.mul_comm (a1.den : Int) b2.num,
                Int.mul_assoc b2.num, ← Int.mul_assoc])

abbrev RatRing : RingData.{0} where
  R := RatQ
  zero := ratMk 0 1 (by omega)
  one := ratMk 1 1 (by omega)
  add := ratAdd
  neg := ratNeg
  mul := ratMul
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show ((x.num * y.den + y.num * x.den) * z.den + z.num * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * ((y.den * z.den : Nat) : Int) + (y.num * z.den + z.num * y.den) * x.den) * (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)]
    apply congrArg (fun t => t * ((x.den : Int) * ((y.den : Int) * (z.den : Int))))
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    have h1 : (x.num * (y.den : Int)) * (z.den : Int) = x.num * ((y.den : Int) * (z.den : Int)) := Int.mul_assoc ..
    have h2 : (y.num * (x.den : Int)) * (z.den : Int) = (y.num * (z.den : Int)) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    have h3 : z.num * ((x.den : Int) * (y.den : Int)) = (z.num * (y.den : Int)) * (x.den : Int) := by
      rw [Int.mul_comm (x.den : Int) (y.den : Int), ← Int.mul_assoc]
    rw [h1, h2, h3]
  add_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    show (x.num * y.den + y.num * x.den) * ((y.den * x.den : Nat) : Int) =
         (y.num * x.den + x.num * y.den) * ((x.den * y.den : Nat) : Int)
    rw [Int.add_comm (x.num * y.den), Nat.mul_comm y.den x.den]
  zero_add a := Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show (0 * x.den + x.num * (1 : Nat)) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
    simp [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
  add_left_neg a := Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show ((-x.num) * x.den + x.num * x.den) * (1 : Nat) = 0 * ((x.den * x.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show ((x.num * y.num) * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * (y.num * z.num)) * (((x.den * y.den) * z.den : Nat) : Int)
    rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc x.den y.den z.den]
  one_mul a := Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show (1 * x.num) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
    simp [Int.one_mul, Nat.one_mul]
  mul_one a := Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show (x.num * 1) * (x.den : Int) = x.num * ((x.den * 1 : Nat) : Int)
    simp [Int.mul_one, Nat.mul_one]
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show (x.num * (y.num * z.den + z.num * y.den)) * (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
         ((x.num * y.num) * ((x.den * z.den : Nat) : Int) + (x.num * z.num) * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have h1 : x.num * (y.num * (z.den : Int)) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int))) =
              (x.num * y.num) * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
      simp only [← Int.mul_assoc]
      calc x.num * y.num * (z.den : Int) * (x.den : Int) * (y.den : Int) * (x.den : Int) * (z.den : Int)
          = x.num * y.num * (x.den : Int) * (z.den : Int) * (y.den : Int) * (x.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc (x.num * y.num) (z.den : Int) (x.den : Int), Int.mul_comm (z.den : Int) (x.den : Int), ← Int.mul_assoc]
        _ = x.num * y.num * (x.den : Int) * (z.den : Int) * (x.den : Int) * (y.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc (x.num * y.num * (x.den : Int) * (z.den : Int)) (y.den : Int) (x.den : Int),
                Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
    have h2 : x.num * (z.num * (y.den : Int)) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int))) =
              (x.num * z.num) * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
      simp only [← Int.mul_assoc]
      calc x.num * z.num * (y.den : Int) * (x.den : Int) * (y.den : Int) * (x.den : Int) * (z.den : Int)
          = x.num * z.num * (x.den : Int) * (y.den : Int) * (y.den : Int) * (x.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc (x.num * z.num) (y.den : Int) (x.den : Int), Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
        _ = x.num * z.num * (x.den : Int) * (y.den : Int) * (x.den : Int) * (y.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc (x.num * z.num * (x.den : Int) * (y.den : Int)) (y.den : Int) (x.den : Int),
                Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
    rw [h1, h2]
  right_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show ((x.num * y.den + y.num * x.den) * z.num) * (((x.den * z.den) * (y.den * z.den) : Nat) : Int) =
         ((x.num * z.num) * ((y.den * z.den : Nat) : Int) + (y.num * z.num) * ((x.den * z.den : Nat) : Int)) * (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    have h1 : x.num * (y.den : Int) * z.num * (((x.den : Int) * (z.den : Int)) * ((y.den : Int) * (z.den : Int))) =
              (x.num * z.num) * ((y.den : Int) * (z.den : Int)) * (((x.den : Int) * (y.den : Int)) * (z.den : Int)) := by
      simp only [← Int.mul_assoc]
      calc x.num * (y.den : Int) * z.num * (x.den : Int) * (z.den : Int) * (y.den : Int) * (z.den : Int)
          = x.num * z.num * (y.den : Int) * (x.den : Int) * (z.den : Int) * (y.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc x.num (y.den : Int) z.num, Int.mul_comm (y.den : Int) z.num, ← Int.mul_assoc x.num]
        _ = x.num * z.num * (y.den : Int) * (z.den : Int) * (x.den : Int) * (y.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc (x.num * z.num * (y.den : Int)) (x.den : Int) (z.den : Int),
                Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    have h2 : y.num * (x.den : Int) * z.num * (((x.den : Int) * (z.den : Int)) * ((y.den : Int) * (z.den : Int))) =
              (y.num * z.num) * ((x.den : Int) * (z.den : Int)) * (((x.den : Int) * (y.den : Int)) * (z.den : Int)) := by
      simp only [← Int.mul_assoc]
      calc y.num * (x.den : Int) * z.num * (x.den : Int) * (z.den : Int) * (y.den : Int) * (z.den : Int)
          = y.num * z.num * (x.den : Int) * (x.den : Int) * (z.den : Int) * (y.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc y.num (x.den : Int) z.num, Int.mul_comm (x.den : Int) z.num, ← Int.mul_assoc y.num]
        _ = y.num * z.num * (x.den : Int) * (z.den : Int) * (x.den : Int) * (y.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc (y.num * z.num * (x.den : Int)) (x.den : Int) (z.den : Int),
                Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    rw [h1, h2]

def intToRat (n : Int) : RatQ := ratMk n 1 (by omega)

theorem intToRat_add (a b : Int) : intToRat (a + b) = ratAdd (intToRat a) (intToRat b) := by
  apply Quotient.sound
  show (a + b) * ((1 * 1 : Nat) : Int) = (a * (1 : Nat) + b * (1 : Nat)) * (1 : Nat)
  simp

theorem intToRat_mul (a b : Int) : intToRat (a * b) = ratMul (intToRat a) (intToRat b) := by
  apply Quotient.sound
  show (a * b) * ((1 * 1 : Nat) : Int) = (a * b) * (1 : Nat)
  simp

theorem intToRat_inj {a b : Int} (h : intToRat a = intToRat b) : a = b := by
  have hrel := Quotient.exact h
  show a = b
  have h1 : a * (1 : Nat) = b * (1 : Nat) := hrel
  simpa using h1

/-- Natural-number scalar multiplication in any module. -/
def nsmul {R : RingData.{u}} (M : ModData R) : Nat → M.M → M.M
  | 0, _ => M.zero
  | n + 1, x => M.add (nsmul M n x) x

theorem nsmul_zero {R : RingData.{u}} (M : ModData R) (n : Nat) : nsmul M n M.zero = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nsmul, ih, M.zero_add]

theorem nsmul_add {R : RingData.{u}} (M : ModData R) (n : Nat) (x y : M.M) :
    nsmul M n (M.add x y) = M.add (nsmul M n x) (nsmul M n y) := by
  induction n with
  | zero => exact (M.zero_add M.zero).symm
  | succ n ih =>
    simp only [nsmul, ih]
    rw [M.add_assoc, ← M.add_assoc (nsmul M n y) x y, M.add_comm (nsmul M n y) x,
        M.add_assoc, ← M.add_assoc]

theorem add_nsmul {R : RingData.{u}} (M : ModData R) (m n : Nat) (x : M.M) :
    nsmul M (m + n) x = M.add (nsmul M m x) (nsmul M n x) := by
  induction n with
  | zero => simp [nsmul, mod_add_zero]
  | succ n ih =>
    rw [Nat.add_succ, nsmul, ih, nsmul, M.add_assoc]

theorem mul_nsmul {R : RingData.{u}} (M : ModData R) (m n : Nat) (x : M.M) :
    nsmul M (m * n) x = nsmul M m (nsmul M n x) := by
  induction m with
  | zero => simp [nsmul]
  | succ m ih =>
    rw [Nat.succ_mul, add_nsmul, ih, nsmul]

theorem nsmul_neg {R : RingData.{u}} (M : ModData R) (n : Nat) (x : M.M) :
    nsmul M n (M.neg x) = M.neg (nsmul M n x) := by
  induction n with
  | zero => exact (mod_neg_zero M).symm
  | succ n ih => simp only [nsmul, ih, mod_neg_add]

theorem nsmul_smul {R : RingData.{u}} (M : ModData R) (n : Nat) (r : R.R) (x : M.M) :
    nsmul M n (M.smul r x) = M.smul r (nsmul M n x) := by
  induction n with
  | zero => exact (mod_smul_zero M r).symm
  | succ n ih => simp only [nsmul, ih, M.smul_add]

/-- Integer scalar multiplication in any module. -/
def zsmul {R : RingData.{u}} (M : ModData R) : Int → M.M → M.M
  | Int.ofNat n, x => nsmul M n x
  | Int.negSucc n, x => M.neg (nsmul M (n + 1) x)

theorem zsmul_add {R : RingData.{u}} (M : ModData R) (k : Int) (x y : M.M) :
    zsmul M k (M.add x y) = M.add (zsmul M k x) (zsmul M k y) := by
  cases k with
  | ofNat n => exact nsmul_add M n x y
  | negSucc n => simp only [zsmul, nsmul_add, mod_neg_add]

theorem zsmul_neg {R : RingData.{u}} (M : ModData R) (k : Int) (x : M.M) :
    zsmul M (-k) x = M.neg (zsmul M k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (mod_neg_zero M).symm
    | succ n => rfl
  | negSucc n =>
    show nsmul M (n + 1) x = M.neg (M.neg (nsmul M (n + 1) x))
    exact (mod_neg_neg M _).symm

theorem add_zsmul {R : RingData.{u}} (M : ModData R) (a b : Int) (x : M.M) :
    zsmul M (a + b) x = M.add (zsmul M a x) (zsmul M b x) := by
  have hsub : ∀ m n : Nat, zsmul M ((m : Int) - (n : Int)) x = M.add (nsmul M m x) (M.neg (nsmul M n x)) := by
    intro m n
    cases Nat.le_total n m with
    | inl hnm =>
      have ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnm
      have heq : (m : Int) - (n : Int) = (d : Int) := by omega
      rw [heq]
      show nsmul M d x = M.add (nsmul M m x) (M.neg (nsmul M n x))
      rw [hd, add_nsmul, M.add_comm (nsmul M n x), M.add_assoc, mod_add_right_neg, mod_add_zero]
    | inr hmn =>
      have ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
      cases d with
      | zero =>
        have hmne : m = n := by omega
        rw [hmne, Int.sub_self]
        exact (mod_add_right_neg M _).symm
      | succ d =>
        have heq : (m : Int) - (n : Int) = Int.negSucc d := by omega
        rw [heq]
        show M.neg (nsmul M (d + 1) x) = M.add (nsmul M m x) (M.neg (nsmul M n x))
        rw [hd, add_nsmul M m (d + 1), mod_neg_add, ← M.add_assoc, mod_add_right_neg, M.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show nsmul M (m + n) x = M.add (nsmul M m x) (nsmul M n x)
      exact add_nsmul M m n x
    | negSucc n =>
      have heq : (Int.ofNat m) + (Int.negSucc n) = (m : Int) - ((n + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [heq]
      exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : (Int.negSucc m) + (Int.ofNat n) = (n : Int) - ((m + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [heq, hsub n (m + 1), M.add_comm]
      rfl
    | negSucc n =>
      have heq : (Int.negSucc m) + (Int.negSucc n) = Int.negSucc (m + n + 1) := by omega
      rw [heq]
      show M.neg (nsmul M (m + n + 2) x) = M.add (M.neg (nsmul M (m + 1) x)) (M.neg (nsmul M (n + 1) x))
      have hmn : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hmn, add_nsmul, mod_neg_add]

theorem mul_zsmul {R : RingData.{u}} (M : ModData R) (a b : Int) (x : M.M) :
    zsmul M (a * b) x = zsmul M a (zsmul M b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact mul_nsmul M m n x
    | negSucc n =>
      have heq : (Int.ofNat m) * (Int.negSucc n) = -((m * (n + 1) : Nat) : Int) := by
        simp [Int.ofNat_mul_negSucc]
      rw [heq, zsmul_neg]
      show M.neg (nsmul M (m * (n + 1)) x) = nsmul M m (M.neg (nsmul M (n + 1) x))
      rw [mul_nsmul, nsmul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : (Int.negSucc m) * (Int.ofNat n) = -(((m + 1) * n : Nat) : Int) := by
        simp [Int.negSucc_mul_ofNat]
      rw [heq, zsmul_neg]
      show M.neg (nsmul M ((m + 1) * n) x) = M.neg (nsmul M (m + 1) (nsmul M n x))
      rw [mul_nsmul]
    | negSucc n =>
      have heq : (Int.negSucc m) * (Int.negSucc n) = (((m + 1) * (n + 1) : Nat) : Int) := by
        simp [Int.negSucc_mul_negSucc]
      rw [heq]
      show nsmul M ((m + 1) * (n + 1)) x = M.neg (nsmul M (m + 1) (M.neg (nsmul M (n + 1) x)))
      rw [mul_nsmul, nsmul_neg, mod_neg_neg]

/-- Forget a left `R`-module to a `uliftRing IntRing`-module (abelian group). -/
abbrev toZMod {R : RingData.{u}} (M : ModData R) : ModData (uliftRing.{u} IntRing) where
  M := M.M
  zero := M.zero
  add := M.add
  neg := M.neg
  smul k x := zsmul M k.down x
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_left_neg := M.add_left_neg
  smul_add k x y := zsmul_add M k.down x y
  add_smul a b x := add_zsmul M a.down b.down x
  mul_smul a b x := mul_zsmul M a.down b.down x
  one_smul x := by show M.add M.zero x = x; exact M.zero_add x

theorem zsmul_eq_toZMod_smul {R : RingData.{u}} (M : ModData R) (k : Int) (x : M.M) :
    (toZMod M).smul (ULift.up k) x = zsmul M k x := rfl

theorem linMap_map_nsmul {R : RingData.{u}} {M N : ModData R} (f : LinMap M N) (n : Nat) (x : M.M) :
    f.toFun (nsmul M n x) = nsmul N n (f.toFun x) := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih => simp only [nsmul, f.map_add, ih]

theorem linMap_map_zsmul {R : RingData.{u}} {M N : ModData R} (f : LinMap M N) (k : Int) (x : M.M) :
    f.toFun (zsmul M k x) = zsmul N k (f.toFun x) := by
  cases k with
  | ofNat n => exact linMap_map_nsmul f n x
  | negSucc n => simp only [zsmul, f.map_neg, linMap_map_nsmul]

def toZLinMap {R : RingData.{u}} {M N : ModData R} (f : LinMap M N) :
    LinMap (toZMod M) (toZMod N) where
  toFun := f.toFun
  map_add := f.map_add
  map_smul k x := linMap_map_zsmul f k.down x

/-- A ring `R` viewed as a left module over itself. -/
abbrev regMod (R : RingData.{u}) : ModData R where
  M := R.R
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_left_neg := R.add_left_neg
  smul_add := R.left_distrib
  add_smul := R.right_distrib
  mul_smul := R.mul_assoc
  one_smul := R.one_mul

def IsDivisibleZ (D : ModData (uliftRing.{u} IntRing)) : Prop :=
  ∀ (d : D.M) (n : Nat), n > 0 → ∃ d' : D.M, nsmul D n d' = d

theorem uliftInt_smul_eq_zsmul (M : ModData (uliftRing.{u} IntRing)) (k : (uliftRing.{u} IntRing).R) (x : M.M) :
    M.smul k x = zsmul M k.down x := by
  have hn : ∀ n : Nat, M.smul (ULift.up ((n : Int) : IntRing.R)) x = nsmul M n x := by
    intro n
    induction n with
    | zero => exact mod_zero_smul M x
    | succ n ih =>
      have h1 : (ULift.up (((n + 1 : Nat) : Int) : IntRing.R) : (uliftRing.{u} IntRing).R) =
          (uliftRing.{u} IntRing).add (ULift.up ((n : Int) : IntRing.R)) (uliftRing.{u} IntRing).one := by
        apply congrArg ULift.up
        show ((n + 1 : Nat) : Int) = (n : Int) + 1
        omega
      rw [h1, M.add_smul, ih, M.one_smul]; rfl
  cases k with
  | up z =>
    cases z with
    | ofNat n =>
      exact hn n
    | negSucc n =>
      have hku : (ULift.up ((Int.negSucc n : Int) : IntRing.R) : (uliftRing.{u} IntRing).R) =
          (uliftRing.{u} IntRing).neg (ULift.up (((n + 1 : Nat) : Int) : IntRing.R)) := by
        apply congrArg ULift.up
        show Int.negSucc n = -((n + 1 : Nat) : Int)
        omega
      calc M.smul (ULift.up ((Int.negSucc n : Int) : IntRing.R)) x
          = M.smul ((uliftRing.{u} IntRing).neg (ULift.up (((n + 1 : Nat) : Int) : IntRing.R))) x := by rw [hku]
        _ = M.neg (M.smul (ULift.up (((n + 1 : Nat) : Int) : IntRing.R)) x) := mod_neg_smul M _ x
        _ = M.neg (nsmul M (n + 1) x) := by rw [hn (n + 1)]
        _ = zsmul M (Int.negSucc n) x := rfl

/-- Baer's criterion for Z-modules: every divisible abelian group is Z-injective. -/
theorem divisible_isInjectiveZ (D : ModData (uliftRing.{u} IntRing)) (hdiv : IsDivisibleZ D) :
    IsInjective D := by
  intro A B C E _ φ
  let IsPartial (G : (B.M × D.M) → Prop) : Prop :=
    (∀ b d1 d2, G (b, d1) → G (b, d2) → d1 = d2) ∧
    G (B.zero, D.zero) ∧
    (∀ b1 d1 b2 d2, G (b1, d1) → G (b2, d2) → G (B.add b1 b2, D.add d1 d2)) ∧
    (∀ b d, G (b, d) → G (B.neg b, D.neg d)) ∧
    (∀ a, G (E.f.toFun a, φ.toFun a))
  let G0 : (B.M × D.M) → Prop := fun p => ∃ a, E.f.toFun a = p.1 ∧ φ.toFun a = p.2
  have hG0 : IsPartial G0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b d1 d2 ⟨a1, ha1, hd1⟩ ⟨a2, ha2, hd2⟩
      dsimp only at ha1 hd1 ha2 hd2
      have ha : a1 = a2 := E.f_inj a1 a2 (ha1.trans ha2.symm)
      rw [← hd1, ← hd2, ha]
    · exact ⟨A.zero, E.f.map_zero, φ.map_zero⟩
    · intro b1 d1 b2 d2 ⟨a1, ha1, hd1⟩ ⟨a2, ha2, hd2⟩
      dsimp only at ha1 hd1 ha2 hd2
      exact ⟨A.add a1 a2, by rw [E.f.map_add, ha1, ha2], by rw [φ.map_add, hd1, hd2]⟩
    · intro b d ⟨a, ha, hd⟩
      dsimp only at ha hd
      exact ⟨A.neg a, by rw [E.f.map_neg, ha], by rw [φ.map_neg, hd]⟩
    · intro a; exact ⟨a, rfl, rfl⟩
  have hchain : ∀ Ch : ((B.M × D.M) → Prop) → Prop,
      (∃ G, Ch G) → (∀ G, Ch G → IsPartial G) → IsChain Ch → IsPartial (sUnion Ch) := by
    intro Ch ⟨G1, hG1⟩ hCh hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b d1 d2 ⟨Ga, hGa, h1⟩ ⟨Gb, hGb, h2⟩
      cases hc Ga Gb hGa hGb with
      | inl hsub => exact (hCh Gb hGb).1 b d1 d2 (hsub _ h1) h2
      | inr hsub => exact (hCh Ga hGa).1 b d1 d2 h1 (hsub _ h2)
    · exact ⟨G1, hG1, (hCh G1 hG1).2.1⟩
    · intro b1 d1 b2 d2 ⟨Ga, hGa, h1⟩ ⟨Gb, hGb, h2⟩
      cases hc Ga Gb hGa hGb with
      | inl hsub => exact ⟨Gb, hGb, (hCh Gb hGb).2.2.1 b1 d1 b2 d2 (hsub _ h1) h2⟩
      | inr hsub => exact ⟨Ga, hGa, (hCh Ga hGa).2.2.1 b1 d1 b2 d2 h1 (hsub _ h2)⟩
    · intro b d ⟨Ga, hGa, h1⟩
      exact ⟨Ga, hGa, (hCh Ga hGa).2.2.2.1 b d h1⟩
    · intro a
      exact ⟨G1, hG1, (hCh G1 hG1).2.2.2.2 a⟩
  have ⟨G, hG, hGmax⟩ := zorn_subset IsPartial ⟨G0, hG0⟩ hchain
  have hG_nsmul : ∀ n b d, G (b, d) → G (nsmul B n b, nsmul D n d) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact hG.2.1
    | succ n ih => intro b d hbd; exact hG.2.2.1 _ _ _ _ (ih b d hbd) hbd
  have hG_zsmul : ∀ k b d, G (b, d) → G (zsmul B k b, zsmul D k d) := by
    intro k b d hbd
    cases k with
    | ofNat n => exact hG_nsmul n b d hbd
    | negSucc n => exact hG.2.2.2.1 _ _ (hG_nsmul (n + 1) b d hbd)
  have hdom : ∀ x : B.M, ∃ d : D.M, G (x, d) := by
    intro x
    apply Classical.byContradiction
    intro hnot
    have hex_d : ∃ d0 : D.M, ∀ (k : Int) (d : D.M), G (zsmul B k x, d) → d = zsmul D k d0 := by
      cases Classical.em (∃ n : Nat, n > 0 ∧ ∃ d : D.M, G (nsmul B n x, d)) with
      | inr hno =>
        refine ⟨D.zero, fun k d hkd => ?_⟩
        have hk0 : k = 0 := by
          apply Classical.byContradiction
          intro hne
          cases k with
          | ofNat n =>
            have hnpos : n > 0 := by
              simp only [Int.ofNat_eq_natCast] at hne; omega
            exact hno ⟨n, hnpos, d, hkd⟩
          | negSucc n =>
            have hneg : G (B.neg (B.neg (nsmul B (n + 1) x)), D.neg d) := hG.2.2.2.1 _ _ hkd
            rw [mod_neg_neg] at hneg
            exact hno ⟨n + 1, Nat.succ_pos n, D.neg d, hneg⟩
        rw [hk0] at hkd ⊢
        exact hG.1 B.zero d D.zero hkd hG.2.1
      | inl hex =>
        have ⟨m, ⟨hmpos, ⟨dm, hdm⟩⟩, hmmin⟩ := exists_least_nat (fun n => n > 0 ∧ ∃ d, G (nsmul B n x, d)) hex
        have ⟨d0, hd0⟩ := hdiv dm m hmpos
        refine ⟨d0, fun k d hkd => ?_⟩
        let q : Int := k / (m : Int)
        let r : Int := k % (m : Int)
        have hqr : k = q * (m : Int) + r := by
          have h := Int.mul_ediv_add_emod k (m : Int)
          rw [Int.mul_comm] at h
          exact h.symm
        have hr_nonneg : 0 ≤ r := Int.emod_nonneg k (by omega)
        have hr_lt : r < (m : Int) := Int.emod_lt_of_pos k (by omega)
        have hr_nat : ∃ rn : Nat, r = (rn : Int) ∧ rn < m := ⟨r.toNat, by omega, by omega⟩
        have ⟨rn, hrn, hrn_lt⟩ := hr_nat
        have hqm : G (zsmul B (q * (m : Int)) x, zsmul D q dm) := by
          rw [mul_zsmul]
          exact hG_zsmul q (nsmul B m x) dm hdm
        have hrG : G (nsmul B rn x, D.add d (D.neg (zsmul D q dm))) := by
          have hrx : nsmul B rn x = B.add (zsmul B k x) (B.neg (zsmul B (q * (m : Int)) x)) := by
            show zsmul B (rn : Int) x = _
            rw [← hrn, hqr, add_zsmul, B.add_comm (zsmul B (q * (m : Int)) x), B.add_assoc,
                mod_add_right_neg, mod_add_zero]
          rw [hrx]
          exact hG.2.2.1 _ _ _ _ hkd (hG.2.2.2.1 _ _ hqm)
        have hrn0 : rn = 0 := by
          apply Classical.byContradiction
          intro hne
          exact hmmin rn hrn_lt ⟨by omega, _, hrG⟩
        have hkqm : k = q * (m : Int) := by omega
        rw [hkqm] at hkd ⊢
        have hd_eq : d = zsmul D q dm := hG.1 _ d _ hkd hqm
        rw [hd_eq, ← hd0, mul_zsmul]
        rfl
    have ⟨d0, hd0⟩ := hex_d
    let G' : (B.M × D.M) → Prop := fun p =>
      ∃ (b : B.M) (d : D.M) (k : Int), G (b, d) ∧ p.1 = B.add b (zsmul B k x) ∧ p.2 = D.add d (zsmul D k d0)
    have hG' : IsPartial G' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro b0 d1 d2 ⟨b1, db1, k1, h1, hb1, hd1⟩ ⟨b2, db2, k2, h2, hb2, hd2⟩
        dsimp only at hb1 hd1 hb2 hd2
        have hkx : zsmul B (k1 + -k2) x = B.add b2 (B.neg b1) := by
          rw [add_zsmul, zsmul_neg]
          apply mod_add_right_cancel B (z := B.add b1 (zsmul B k2 x))
          rw [B.add_assoc, ← B.add_assoc (B.neg (zsmul B k2 x)), B.add_comm (B.neg (zsmul B k2 x)),
              B.add_assoc, B.add_left_neg, mod_add_zero, B.add_comm (zsmul B k1 x), ← hb1, hb2]
          rw [B.add_assoc, ← B.add_assoc (B.neg b1) b1, B.add_left_neg, B.zero_add]
        have hGdiff : G (zsmul B (k1 + -k2) x, D.add db2 (D.neg db1)) := by
          rw [hkx]
          exact hG.2.2.1 _ _ _ _ h2 (hG.2.2.2.1 _ _ h1)
        have hdeq := hd0 (k1 + -k2) (D.add db2 (D.neg db1)) hGdiff
        rw [add_zsmul, zsmul_neg] at hdeq
        rw [hd1, hd2]
        apply mod_sub_eq_zero D
        rw [mod_sub_add_sub, ← mod_neg_sub D db2 db1, hdeq, D.add_comm, mod_add_right_neg]
      · exact ⟨B.zero, D.zero, 0, hG.2.1, (B.zero_add B.zero).symm, (D.zero_add D.zero).symm⟩
      · intro b1 d1 b2 d2 ⟨a1, da1, k1, h1, hb1, hd1⟩ ⟨a2, da2, k2, h2, hb2, hd2⟩
        dsimp only at hb1 hd1 hb2 hd2
        refine ⟨B.add a1 a2, D.add da1 da2, k1 + k2, hG.2.2.1 _ _ _ _ h1 h2, ?_, ?_⟩
        · dsimp only
          rw [hb1, hb2, add_zsmul]
          rw [B.add_assoc, ← B.add_assoc (zsmul B k1 x) a2, B.add_comm (zsmul B k1 x) a2,
              B.add_assoc, ← B.add_assoc]
        · dsimp only
          rw [hd1, hd2, add_zsmul]
          rw [D.add_assoc, ← D.add_assoc (zsmul D k1 d0) da2, D.add_comm (zsmul D k1 d0) da2,
              D.add_assoc, ← D.add_assoc]
      · intro b d ⟨a, da, k, h, hb, hd⟩
        dsimp only at hb hd
        refine ⟨B.neg a, D.neg da, -k, hG.2.2.2.1 _ _ h, ?_, ?_⟩
        · dsimp only; rw [hb, mod_neg_add, zsmul_neg]
        · dsimp only; rw [hd, mod_neg_add, zsmul_neg]
      · intro a
        exact ⟨E.f.toFun a, φ.toFun a, 0, hG.2.2.2.2 a, (mod_add_zero B _).symm, (mod_add_zero D _).symm⟩
    have hsub : IsSubset G G' := fun ⟨b, d⟩ hbd =>
      ⟨b, d, 0, hbd, (mod_add_zero B b).symm, (mod_add_zero D d).symm⟩
    have hG'subG := hGmax G' hG' hsub
    have hxG' : G' (x, d0) := ⟨B.zero, D.zero, 1, hG.2.1,
      by show x = B.add B.zero (B.add B.zero x); rw [B.zero_add, B.zero_add],
      by show d0 = D.add D.zero (D.add D.zero d0); rw [D.zero_add, D.zero_add]⟩
    exact hnot ⟨d0, hG'subG (x, d0) hxG'⟩
  refine ⟨{
    toFun := fun b => Classical.choose (hdom b)
    map_add := fun b1 b2 => by
      have h12 := Classical.choose_spec (hdom (B.add b1 b2))
      have h1 := Classical.choose_spec (hdom b1)
      have h2 := Classical.choose_spec (hdom b2)
      exact hG.1 (B.add b1 b2) _ _ h12 (hG.2.2.1 _ _ _ _ h1 h2)
    map_smul := fun k b => by
      have hk := Classical.choose_spec (hdom (B.smul k b))
      have hb := Classical.choose_spec (hdom b)
      have hkb : B.smul k b = zsmul B k.down b := uliftInt_smul_eq_zsmul B k b
      have hk' : G (zsmul B k.down b, Classical.choose (hdom (B.smul k b))) := hkb ▸ hk
      rw [uliftInt_smul_eq_zsmul D k (Classical.choose (hdom b))]
      exact hG.1 (zsmul B k.down b) _ _ hk' (hG_zsmul k.down b _ hb)
  }, fun a => hG.1 (E.f.toFun a) _ _ (Classical.choose_spec (hdom (E.f.toFun a))) (hG.2.2.2.2 a)⟩

theorem zsmul_regMod_smul {R : RingData.{u}} (M : ModData R) (k : Int) (r : R.R) (x : M.M) :
    M.smul (zsmul (regMod R) k r) x = zsmul M k (M.smul r x) := by
  have hn : ∀ n : Nat, M.smul (nsmul (regMod R) n r) x = nsmul M n (M.smul r x) := by
    intro n
    induction n with
    | zero => exact mod_zero_smul M x
    | succ n ih =>
      have hadd := M.add_smul (nsmul (regMod R) n r) r x
      calc M.smul (R.add (nsmul (regMod R) n r) r) x
          = M.add (M.smul (nsmul (regMod R) n r) x) (M.smul r x) := hadd
        _ = M.add (nsmul M n (M.smul r x)) (M.smul r x) := by rw [ih]
  cases k with
  | ofNat n => exact hn n
  | negSucc n =>
    have hneg := mod_neg_smul M (nsmul (regMod R) (n + 1) r) x
    calc M.smul (R.neg (nsmul (regMod R) (n + 1) r)) x
        = M.neg (M.smul (nsmul (regMod R) (n + 1) r) x) := hneg
      _ = M.neg (nsmul M (n + 1) (M.smul r x)) := by rw [hn (n + 1)]

/-- Coinduced left R-module Hom_Z(R, D) for an abelian group D. -/
def CoindMod (R : RingData.{u}) (D : ModData (uliftRing.{u} IntRing)) : ModData R where
  M := LinMap (toZMod (regMod R)) D
  zero := LinMap.zero (toZMod (regMod R)) D
  add f g := {
    toFun := fun r => D.add (f.toFun r) (g.toFun r)
    map_add := fun r1 r2 => by
      rw [f.map_add, g.map_add]
      rw [D.add_assoc, ← D.add_assoc (f.toFun r2), D.add_comm (f.toFun r2), D.add_assoc, ← D.add_assoc]
    map_smul := fun k r => by rw [f.map_smul, g.map_smul, D.smul_add]
  }
  neg f := {
    toFun := fun r => D.neg (f.toFun r)
    map_add := fun r1 r2 => by rw [f.map_add, mod_neg_add]
    map_smul := fun k r => by rw [f.map_smul, mod_smul_neg]
  }
  smul s f := {
    toFun := fun (r : R.R) => f.toFun (R.mul r s)
    map_add := fun (r1 r2 : R.R) => by
      show f.toFun (R.mul (R.add r1 r2) s) = D.add (f.toFun (R.mul r1 s)) (f.toFun (R.mul r2 s))
      rw [R.right_distrib]
      exact f.map_add (R.mul r1 s) (R.mul r2 s)
    map_smul := fun k (r : R.R) => by
      have hmul : R.mul (zsmul (regMod R) k.down r) s = zsmul (regMod R) k.down (R.mul r s) := by
        have h1 := zsmul_regMod_smul (regMod R) k.down r s
        exact h1
      show f.toFun (R.mul (zsmul (regMod R) k.down r) s) = D.smul k (f.toFun (R.mul r s))
      rw [hmul]
      exact f.map_smul k (R.mul r s)
  }
  add_assoc f g h := LinMap.ext fun r => D.add_assoc (f.toFun r) (g.toFun r) (h.toFun r)
  add_comm f g := LinMap.ext fun r => D.add_comm (f.toFun r) (g.toFun r)
  zero_add f := LinMap.ext fun r => D.zero_add (f.toFun r)
  add_left_neg f := LinMap.ext fun r => D.add_left_neg (f.toFun r)
  smul_add s f g := LinMap.ext fun _ => rfl
  add_smul s1 s2 f := LinMap.ext fun (r : R.R) => by
    show f.toFun (R.mul r (R.add s1 s2)) = D.add (f.toFun (R.mul r s1)) (f.toFun (R.mul r s2))
    rw [R.left_distrib]
    exact f.map_add (R.mul r s1) (R.mul r s2)
  mul_smul s1 s2 f := LinMap.ext fun (r : R.R) => by
    show f.toFun (R.mul r (R.mul s1 s2)) = f.toFun (R.mul (R.mul r s1) s2)
    rw [R.mul_assoc]
  one_smul f := LinMap.ext fun (r : R.R) => by
    show f.toFun (R.mul r R.one) = f.toFun r
    rw [R.mul_one]

theorem coindMod_isInjective {R : RingData.{u}} {D : ModData (uliftRing.{u} IntRing)}
    (hD : IsInjective D) : IsInjective (CoindMod R D) := by
  intro A B C E _ φ
  let EZ : SES (toZMod A) (toZMod B) (toZMod C) := {
    f := toZLinMap E.f
    g := toZLinMap E.g
    f_inj := E.f_inj
    g_surj := E.g_surj
    exact := E.exact
  }
  let φ0 : LinMap (toZMod A) D := {
    toFun := fun a => (φ.toFun a).toFun R.one
    map_add := fun a1 a2 => by
      have h := φ.map_add a1 a2
      exact congrArg (fun (f : (CoindMod R D).M) => f.toFun R.one) h
    map_smul := fun k a => by
      have h1 := linMap_map_zsmul φ k.down a
      show (φ.toFun (zsmul A k.down a)).toFun R.one = D.smul k ((φ.toFun a).toFun R.one)
      rw [h1]
      have hzn : ∀ n (f : (CoindMod R D).M), (nsmul (CoindMod R D) n f).toFun R.one = nsmul D n (f.toFun R.one) := by
        intro n f
        induction n with
        | zero => rfl
        | succ n ih => show D.add ((nsmul (CoindMod R D) n f).toFun R.one) (f.toFun R.one) = _; rw [ih]; rfl
      have hzk : (zsmul (CoindMod R D) k.down (φ.toFun a)).toFun R.one = zsmul D k.down ((φ.toFun a).toFun R.one) := by
        cases k.down with
        | ofNat n => exact hzn n (φ.toFun a)
        | negSucc n => show D.neg ((nsmul (CoindMod R D) (n + 1) (φ.toFun a)).toFun R.one) = _; rw [hzn]; rfl
      rw [hzk, uliftInt_smul_eq_zsmul D k]
  }
  have ⟨g, hg⟩ := hD EZ trivial φ0
  refine ⟨{
    toFun := fun b => {
      toFun := fun (r : R.R) => g.toFun (B.smul r b)
      map_add := fun (r1 r2 : R.R) => by
        show g.toFun (B.smul (R.add r1 r2) b) = D.add (g.toFun (B.smul r1 b)) (g.toFun (B.smul r2 b))
        rw [B.add_smul]
        exact g.map_add (B.smul r1 b) (B.smul r2 b)
      map_smul := fun k (r : R.R) => by
        show g.toFun (B.smul (zsmul (regMod R) k.down r) b) = D.smul k (g.toFun (B.smul r b))
        rw [zsmul_regMod_smul B k.down r b]
        exact g.map_smul k (B.smul r b)
    }
    map_add := fun b1 b2 => LinMap.ext fun (r : R.R) => by
      show g.toFun (B.smul r (B.add b1 b2)) = D.add (g.toFun (B.smul r b1)) (g.toFun (B.smul r b2))
      rw [B.smul_add]
      exact g.map_add (B.smul r b1) (B.smul r b2)
    map_smul := fun s b => LinMap.ext fun (r : R.R) => by
      show g.toFun (B.smul r (B.smul s b)) = g.toFun (B.smul (R.mul r s) b)
      rw [B.mul_smul]
  }, fun a => LinMap.ext fun (r : R.R) => by
    show g.toFun (B.smul r (E.f.toFun a)) = (φ.toFun a).toFun r
    rw [← E.f.map_smul]
    have hga := hg (A.smul r a)
    show g.toFun (E.f.toFun (A.smul r a)) = (φ.toFun a).toFun r
    exact hga.trans (by
      show (φ.toFun (A.smul r a)).toFun R.one = (φ.toFun a).toFun r
      rw [φ.map_smul]
      show (φ.toFun a).toFun (R.mul R.one r) = (φ.toFun a).toFun r
      rw [R.one_mul])⟩

theorem nsmul_ratRing (n : Nat) (x : RatQ) :
    nsmul (regMod RatRing) n x = ratMul (intToRat (n : Int)) x := by
  induction n with
  | zero =>
    exact Quotient.inductionOn x fun r => by
      apply Quotient.sound
      show 0 * ((1 * r.den : Nat) : Int) = (0 * r.num) * (1 : Nat)
      simp
  | succ n ih =>
    show ratAdd (nsmul (regMod RatRing) n x) x = ratMul (intToRat ((n + 1 : Nat) : Int)) x
    have h1 : intToRat ((n + 1 : Nat) : Int) = ratAdd (intToRat (n : Int)) RatRing.one := by
      have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hn]; exact intToRat_add (n : Int) 1
    rw [ih, h1]
    have hd : ratMul (ratAdd (intToRat (n : Int)) RatRing.one) x =
        ratAdd (ratMul (intToRat (n : Int)) x) (ratMul RatRing.one x) :=
      RatRing.right_distrib (intToRat (n : Int)) RatRing.one x
    have ho : ratMul RatRing.one x = x := RatRing.one_mul x
    rw [hd, ho]

/-- Every left R-module Q embeds into an injective left R-module E. -/
theorem exists_injective_embedding {R : RingData.{u}} (Q : ModData R) :
    ∃ (E : ModData R) (ι : LinMap Q E), IsInjective E ∧ (∀ x y, ι.toFun x = ι.toFun y → x = y) := by
  -- Step 1: Embed toZMod Q into a divisible Z-module D.
  let QZ := toZMod Q
  let FZ := FinSupp Q.M (uliftRing.{u} IntRing)
  let FQ := FinSupp Q.M (uliftRing.{u} RatRing)
  let evZ : LinMap FZ QZ := finSuppEval (fun q => q)
  let embZQ_fun : FZ.M → FQ.M := fun f =>
    ⟨fun q => ULift.up (intToRat (f.val q).down), by
      have ⟨l, hl⟩ := f.property
      refine ⟨l, fun q hq => ?_⟩
      dsimp only
      have h0 := hl q hq
      have h0d : (f.val q).down = 0 := congrArg ULift.down h0
      rw [h0d]; rfl⟩
  let embZQ : LinMap FZ (toZMod FQ) := {
    toFun := embZQ_fun
    map_add := fun f g => Subtype.ext (funext fun q => congrArg ULift.up (intToRat_add _ _))
    map_smul := fun k f => Subtype.ext (funext fun q => by
      have hzn : ∀ n (g : FQ.M), (nsmul FQ n g).val q = ULift.up (nsmul (regMod RatRing) n (g.val q).down) := by
        intro n g
        induction n with
        | zero => rfl
        | succ n ih =>
          show ULift.up (ratAdd ((nsmul FQ n g).val q).down (g.val q).down) = _
          rw [ih]; rfl
      show ULift.up (intToRat (k.down * (f.val q).down)) = (zsmul FQ k.down (embZQ_fun f)).val q
      rw [intToRat_mul]
      cases k.down with
      | ofNat n =>
        show ULift.up (ratMul (intToRat (n : Int)) (intToRat (f.val q).down)) = (nsmul FQ n (embZQ_fun f)).val q
        have hstep := hzn n (embZQ_fun f)
        exact (congrArg ULift.up (nsmul_ratRing n (intToRat (f.val q).down))).symm.trans hstep.symm
      | negSucc n =>
        show ULift.up (ratMul (intToRat (Int.negSucc n)) (intToRat (f.val q).down)) =
             ULift.up (ratNeg ((nsmul FQ (n + 1) (embZQ_fun f)).val q).down)
        have hstep := congrArg ULift.down (hzn (n + 1) (embZQ_fun f))
        rw [hstep, nsmul_ratRing]
        apply congrArg ULift.up
        have hneg : intToRat (Int.negSucc n) = ratNeg (intToRat ((n + 1 : Nat) : Int)) := by
          apply Quotient.sound
          show (Int.negSucc n) * (1 : Nat) = (-((n + 1 : Nat) : Int)) * (1 : Nat)
          omega
        rw [hneg]
        apply Quotient.sound
        show ((-((n + 1 : Nat) : Int)) * (f.val q).down) * ((1 * 1 : Nat) : Int) =
             (-(((n + 1 : Nat) : Int) * (f.val q).down)) * ((1 * 1 : Nat) : Int)
        rw [Int.neg_mul])
  }
  let Ksub : Submodule (toZMod FQ) := imSub (embZQ.comp (subInc (kerSub evZ)))
  let D : ModData (uliftRing.{u} IntRing) := QuotMod (toZMod FQ) Ksub
  have hD_div : IsDivisibleZ D := by
    intro d n hn
    refine Quotient.inductionOn d fun f => ?_
    let invN : RatQ := ratMk 1 n hn
    let f' : FQ.M := FQ.smul (ULift.up invN) f
    refine ⟨Quotient.mk (quotSetoid (toZMod FQ) Ksub) f', ?_⟩
    have hq : nsmul D n (Quotient.mk (quotSetoid (toZMod FQ) Ksub) f') =
              Quotient.mk (quotSetoid (toZMod FQ) Ksub) (nsmul (toZMod FQ) n f') :=
      (linMap_map_nsmul (quotProj Ksub) n f').symm
    rw [hq]
    apply congrArg (Quotient.mk (quotSetoid (toZMod FQ) Ksub))
    apply Subtype.ext; funext q
    have hzn : ∀ m (g : FQ.M), (nsmul (toZMod FQ) m g).val q = ULift.up (nsmul (regMod RatRing) m (g.val q).down) := by
      intro m g
      induction m with
      | zero => rfl
      | succ m ih =>
        show ULift.up (ratAdd ((nsmul (toZMod FQ) m g).val q).down (g.val q).down) = _
        rw [ih]; rfl
    rw [hzn]
    show ULift.up (nsmul (regMod RatRing) n (ratMul invN (f.val q).down)) = f.val q
    rw [nsmul_ratRing]
    have hassoc : ratMul (intToRat (n : Int)) (ratMul invN (f.val q).down) =
        ratMul (ratMul (intToRat (n : Int)) invN) (f.val q).down :=
      (RatRing.mul_assoc (intToRat (n : Int)) invN (f.val q).down).symm
    have hni : ratMul (intToRat (n : Int)) invN = RatRing.one := by
      apply Quotient.sound
      show ((n : Int) * 1) * (1 : Nat) = 1 * ((1 * n : Nat) : Int)
      simp
    have hone : ratMul RatRing.one (f.val q).down = (f.val q).down := RatRing.one_mul _
    rw [hassoc, hni, hone]
  have hD_inj : IsInjective D := divisible_isInjectiveZ D hD_div
  -- Build injective Z-linear map embQ : QZ → D.
  let zOne : (uliftRing.{u} IntRing).R := (uliftRing.{u} IntRing).one
  let embQ : LinMap QZ D := {
    toFun := fun q => (quotProj Ksub).toFun (embZQ.toFun (finSuppSingle (uliftRing.{u} IntRing) q zOne))
    map_add := fun q1 q2 => by
      apply Quotient.sound
      let diff : FZ.M := FZ.add (finSuppSingle (uliftRing.{u} IntRing) (Q.add q1 q2) zOne)
        (FZ.neg (FZ.add (finSuppSingle (uliftRing.{u} IntRing) q1 zOne)
          (finSuppSingle (uliftRing.{u} IntRing) q2 zOne)))
      have hker : (kerSub evZ).mem diff := by
        show evZ.toFun diff = QZ.zero
        rw [evZ.map_add, evZ.map_neg, evZ.map_add,
            finSuppEval_single, finSuppEval_single, finSuppEval_single,
            QZ.one_smul, QZ.one_smul, QZ.one_smul, mod_add_right_neg]
      refine ⟨⟨diff, hker⟩, ?_⟩
      simp only [LinMap.comp, subInc, diff, embZQ.map_add, embZQ.map_neg]; rfl
    map_smul := fun k q => by
      apply Quotient.sound
      let diff : FZ.M := FZ.add (finSuppSingle (uliftRing.{u} IntRing) (QZ.smul k q) zOne)
        (FZ.neg (FZ.smul k (finSuppSingle (uliftRing.{u} IntRing) q zOne)))
      have hker : (kerSub evZ).mem diff := by
        show evZ.toFun diff = QZ.zero
        rw [evZ.map_add, evZ.map_neg, evZ.map_smul,
            finSuppEval_single, finSuppEval_single, QZ.one_smul, QZ.one_smul, mod_add_right_neg]
      refine ⟨⟨diff, hker⟩, ?_⟩
      simp only [LinMap.comp, subInc, diff, embZQ.map_add, embZQ.map_neg, embZQ.map_smul]
  }
  have hembQ_inj : ∀ q1 q2 : Q.M, embQ.toFun q1 = embQ.toFun q2 → q1 = q2 := by
    intro q1 q2 heq
    have h0 : embQ.toFun (QZ.add q1 (QZ.neg q2)) = D.zero := by
      rw [embQ.map_add, embQ.map_neg, heq, mod_add_right_neg]
    have hmem : Ksub.mem (embZQ.toFun (finSuppSingle (uliftRing.{u} IntRing) (Q.add q1 (Q.neg q2)) zOne)) :=
      (quotProj_eq_zero_iff Ksub _).mp h0
    have ⟨k, hk⟩ := hmem
    have hfeq : k.val = finSuppSingle (uliftRing.{u} IntRing) (Q.add q1 (Q.neg q2)) zOne := by
      apply Subtype.ext; funext x
      have hkx := congrArg (fun (g : FQ.M) => (g.val x).down) hk
      exact congrArg ULift.up (intToRat_inj hkx)
    have hzero : evZ.toFun (finSuppSingle (uliftRing.{u} IntRing) (Q.add q1 (Q.neg q2)) zOne) = Q.zero := by
      rw [← hfeq]; exact k.property
    rw [finSuppEval_single, QZ.one_smul] at hzero
    exact mod_sub_eq_zero Q hzero
  -- Step 2: Embed Q into the coinduced injective R-module CoindMod R D.
  refine ⟨CoindMod R D, {
    toFun := fun q => {
      toFun := fun (r : R.R) => embQ.toFun (Q.smul r q)
      map_add := fun (r1 r2 : R.R) => by
        show embQ.toFun (Q.smul (R.add r1 r2) q) = D.add (embQ.toFun (Q.smul r1 q)) (embQ.toFun (Q.smul r2 q))
        rw [Q.add_smul]
        exact embQ.map_add (Q.smul r1 q) (Q.smul r2 q)
      map_smul := fun k (r : R.R) => by
        show embQ.toFun (Q.smul (zsmul (regMod R) k.down r) q) = D.smul k (embQ.toFun (Q.smul r q))
        rw [zsmul_regMod_smul Q k.down r q]
        exact embQ.map_smul k (Q.smul r q)
    }
    map_add := fun q1 q2 => LinMap.ext fun (r : R.R) => by
      show embQ.toFun (Q.smul r (Q.add q1 q2)) = D.add (embQ.toFun (Q.smul r q1)) (embQ.toFun (Q.smul r q2))
      rw [Q.smul_add]
      exact embQ.map_add (Q.smul r q1) (Q.smul r q2)
    map_smul := fun s q => LinMap.ext fun (r : R.R) => by
      show embQ.toFun (Q.smul r (Q.smul s q)) = embQ.toFun (Q.smul (R.mul r s) q)
      rw [Q.mul_smul]
  }, coindMod_isInjective hD_inj, ?_⟩
  intro q1 q2 heq
  have h1 := congrArg (fun (f : (CoindMod R D).M) => f.toFun R.one) heq
  show q1 = q2
  have h2 : embQ.toFun (Q.smul R.one q1) = embQ.toFun (Q.smul R.one q2) := h1
  rw [Q.one_smul, Q.one_smul] at h2
  exact hembQ_inj q1 q2 h2

end FreeAndInjective

/-! ### Section 5: General C2 and D2 Reduction Theorems (Theorems 1, 2, 3) -/

section ReductionTheorems

attribute [local instance] Classical.propDecidable

variable {R : RingData.{u}}

theorem injective_isPInjective (P : ProperClass R) {E : ModData R} (hE : IsInjective E) :
    IsPInjective P E :=
  fun _ _ φ => hE _ trivial φ

theorem projective_isPProjective (P : ProperClass R) {X : ModData R} (hX : IsProjective X) :
    IsPProjective P X :=
  fun _ _ φ => hX _ trivial φ

theorem pInjective_of_retract (P : ProperClass R) {M K : ModData R}
    (hM : IsPInjective P M) (i : LinMap K M) (r : LinMap M K) (hri : ∀ k, r.toFun (i.toFun k) = k) :
    IsPInjective P K := by
  intro A B C E hE φ
  have ⟨ψ, hψ⟩ := hM E hE (i.comp φ)
  refine ⟨r.comp ψ, fun a => ?_⟩
  simp only [LinMap.comp] at hψ ⊢
  rw [hψ a, hri]

theorem pInjective_of_equiv (P : ProperClass R) {M N : ModData R}
    (hM : IsPInjective P M) (e : LinEquiv N M) : IsPInjective P N :=
  pInjective_of_retract P hM e.toMap e.invMap e.left_inv

theorem pInjective_prod (P : ProperClass R) {Q1 Q2 : ModData R}
    (h1 : IsPInjective P Q1) (h2 : IsPInjective P Q2) : IsPInjective P (ProdMod Q1 Q2) := by
  intro A B C E hE φ
  have ⟨ψ1, hψ1⟩ := h1 E hE ((prodFst Q1 Q2).comp φ)
  have ⟨ψ2, hψ2⟩ := h2 E hE ((prodSnd Q1 Q2).comp φ)
  refine ⟨prodPair ψ1 ψ2, fun a => Prod.ext (hψ1 a) (hψ2 a)⟩

theorem pProjective_of_retract (P : ProperClass R) {M K : ModData R}
    (hM : IsPProjective P M) (i : LinMap K M) (r : LinMap M K) (hri : ∀ k, r.toFun (i.toFun k) = k) :
    IsPProjective P K := by
  intro A B C E hE φ
  have ⟨ψ, hψ⟩ := hM E hE (φ.comp r)
  refine ⟨ψ.comp i, fun k => ?_⟩
  simp only [LinMap.comp] at hψ ⊢
  rw [hψ (i.toFun k), hri]

theorem pProjective_of_equiv (P : ProperClass R) {M N : ModData R}
    (hM : IsPProjective P M) (e : LinEquiv N M) : IsPProjective P N :=
  pProjective_of_retract P hM e.toMap e.invMap e.left_inv

theorem pProjective_prod (P : ProperClass R) {X1 X2 : ModData R}
    (h1 : IsPProjective P X1) (h2 : IsPProjective P X2) : IsPProjective P (ProdMod X1 X2) := by
  intro A B C E hE φ
  have ⟨ψ1, hψ1⟩ := h1 E hE (φ.comp (prodInl X1 X2))
  have ⟨ψ2, hψ2⟩ := h2 E hE (φ.comp (prodInr X1 X2))
  refine ⟨prodCopair ψ1 ψ2, fun x => ?_⟩
  show E.g.toFun (B.add (ψ1.toFun x.1) (ψ2.toFun x.2)) = φ.toFun x
  rw [E.g.map_add, hψ1 x.1, hψ2 x.2]
  simp only [LinMap.comp, prodInl, prodInr]
  exact (φ.map_add (x.1, X2.zero) (X1.zero, x.2)).symm.trans
    (congrArg φ.toFun (Prod.ext (mod_add_zero X1 x.1) (X2.zero_add x.2)))

/-- Every P-injective module is P-direct-injective. -/
theorem pInjective_isPDirectInjective (P : ProperClass R) {Q : ModData R}
    (hQ : IsPInjective P Q) : IsPDirectInjective P Q := by
  intro N hNP ⟨K, ⟨rK, hrK⟩, ⟨eNK⟩⟩
  have hK : IsPInjective P (subMod K) := pInjective_of_retract P hQ (subInc K) rK hrK
  have hN : IsPInjective P (subMod N) := pInjective_of_equiv P hK eNK
  exact hN (canonSES N) hNP (LinMap.id (subMod N))

/-- Every P-projective module is P-direct-projective. -/
theorem pProjective_isPDirectProjective (P : ProperClass R) {X : ModData R}
    (hX : IsPProjective P X) : IsPDirectProjective P X := by
  intro N hNP ⟨K, ⟨rK, hrK⟩, ⟨eQK⟩⟩
  have hK : IsPProjective P (subMod K) := pProjective_of_retract P hX (subInc K) rK hrK
  have hQ : IsPProjective P (QuotMod X N) := pProjective_of_equiv P hK eQK
  apply (isSplitSES_iff_right (canonSES N)).mpr
  exact hQ (canonSES N) hNP (LinMap.id (QuotMod X N))

/-- Theorem 1(a): If every P-direct-injective module is C2, then every P-injective module is injective. -/
theorem pDirectInjective_eq_C2_imp_pInjective_eq_injective (P : ProperClass R)
    (hC2 : ∀ M : ModData R, IsPDirectInjective P M → IsC2 M) :
    ∀ Q : ModData R, IsPInjective P Q → IsInjective Q := by
  intro Q hQ
  have ⟨E, ι, hE_inj, hι_inj⟩ := exists_injective_embedding Q
  have hQE_pinj : IsPInjective P (ProdMod Q E) :=
    pInjective_prod P hQ (injective_isPInjective P hE_inj)
  have hQE_C2 : IsC2 (ProdMod Q E) :=
    hC2 (ProdMod Q E) (pInjective_isPDirectInjective P hQE_pinj)
  -- Submodule N = 0 × ι(Q) ≤ Q × E is isomorphic to Q × 0 (a direct summand).
  let emb : LinMap Q (ProdMod Q E) := (prodInr Q E).comp ι
  let N : Submodule (ProdMod Q E) := imSub emb
  have hemb_inj : ∀ q1 q2, emb.toFun q1 = emb.toFun q2 → q1 = q2 := by
    intro q1 q2 heq
    have h2 : ι.toFun q1 = ι.toFun q2 := congrArg Prod.snd heq
    exact hι_inj q1 q2 h2
  let eQN : LinEquiv Q (subMod N) := {
    toMap := {
      toFun := fun q => ⟨emb.toFun q, ⟨q, rfl⟩⟩
      map_add := fun q1 q2 => Subtype.ext (emb.map_add q1 q2)
      map_smul := fun r q => Subtype.ext (emb.map_smul r q)
    }
    invMap := {
      toFun := fun y => Classical.choose y.property
      map_add := fun y1 y2 => by
        apply hemb_inj
        have h1 : emb.toFun (Classical.choose ((subMod N).add y1 y2).property) =
            (ProdMod Q E).add y1.val y2.val := Classical.choose_spec ((subMod N).add y1 y2).property
        rw [h1, emb.map_add, Classical.choose_spec y1.property, Classical.choose_spec y2.property]
      map_smul := fun r y => by
        apply hemb_inj
        have h1 : emb.toFun (Classical.choose ((subMod N).smul r y).property) =
            (ProdMod Q E).smul r y.val := Classical.choose_spec ((subMod N).smul r y).property
        rw [h1, emb.map_smul, Classical.choose_spec y.property]
    }
    left_inv := fun q => hemb_inj _ _ (Classical.choose_spec (⟨q, rfl⟩ : ∃ x, emb.toFun x = emb.toFun q))
    right_inv := fun y => Subtype.ext (Classical.choose_spec y.property)
  }
  have hN_sum : IsDirectSummand N :=
    hQE_C2 N ⟨fstSub Q E, fstSub_isDirectSummand Q E, ⟨eQN.symm.trans (fstSubEquiv Q E)⟩⟩
  have ⟨rN, hrN⟩ := hN_sum
  -- Compose rN with prodInr Q E : E → Q × E and eQN.invMap : N → Q to get a retraction E → Q of ι.
  let ret : LinMap E Q := (eQN.invMap.comp rN).comp (prodInr Q E)
  have hret : ∀ q, ret.toFun (ι.toFun q) = q := by
    intro q
    simp only [ret, LinMap.comp]
    have h1 : rN.toFun ((prodInr Q E).toFun (ι.toFun q)) = eQN.toMap.toFun q := hrN (eQN.toMap.toFun q)
    rw [h1, eQN.left_inv]
  exact fun {A B C} E _ φ => pInjective_of_retract (allProperClass R) hE_inj ι ret hret E trivial φ

/-- Theorem 1(b): If P has enough P-injectives, then P-direct-injective = C2 iff P = All. -/
theorem c2_reduction_iff_all (P : ProperClass R) (henough : HasEnoughPInjectives P) :
    (∀ M : ModData R, IsPDirectInjective P M → IsC2 M) ↔
    (∀ {A B C : ModData R} (E : SES A B C), P.mem E) := by
  constructor
  · intro hC2 A B C E
    have hpinj_inj := pDirectInjective_eq_C2_imp_pInjective_eq_injective P hC2
    have ⟨Q, hQ_pinj, D, EQ, hEQ⟩ := henough A
    have hQ_inj : IsInjective Q := hpinj_inj Q hQ_pinj
    have ⟨h, hh⟩ := hQ_inj E trivial EQ.f
    have hcomp : EQ.f = h.comp E.f := LinMap.ext fun a => (hh a).symm
    exact P.mono_cancel E h EQ hcomp hEQ
  · intro hall M hM N hK
    exact hM N (hall (canonSES N)) hK

/-- Theorem 2(a): If every P-direct-projective module is D2, then every P-projective module is projective. -/
theorem pDirectProjective_eq_D2_imp_pProjective_eq_projective (P : ProperClass R)
    (hD2 : ∀ M : ModData R, IsPDirectProjective P M → IsD2 M) :
    ∀ X : ModData R, IsPProjective P X → IsProjective X := by
  intro X hX
  have ⟨F, π, hF_proj, hπ_surj⟩ := exists_projective_surj X
  have hXF_pproj : IsPProjective P (ProdMod X F) :=
    pProjective_prod P hX (projective_isPProjective P hF_proj)
  have hXF_D2 : IsD2 (ProdMod X F) :=
    hD2 (ProdMod X F) (pProjective_isPDirectProjective P hXF_pproj)
  -- Surjection ψ : X × F → X sending (x, y) ↦ π y; kernel N = X × ker(π).
  let ψ : LinMap (ProdMod X F) X := π.comp (prodSnd X F)
  let N : Submodule (ProdMod X F) := kerSub ψ
  have hψ_surj : ∀ x, ∃ p, ψ.toFun p = x := by
    intro x
    have ⟨y, hy⟩ := hπ_surj x
    exact ⟨(X.zero, y), hy⟩
  let eQX : LinEquiv (QuotMod (ProdMod X F) N) X := {
    toMap := {
      toFun := Quotient.lift ψ.toFun (by
        intro p1 p2 h
        have h0 : ψ.toFun ((ProdMod X F).add p1 ((ProdMod X F).neg p2)) = X.zero := h
        rw [ψ.map_add, ψ.map_neg] at h0
        exact mod_sub_eq_zero X h0)
      map_add := fun q1 q2 => Quotient.inductionOn₂ q1 q2 fun p1 p2 => ψ.map_add p1 p2
      map_smul := fun r q => Quotient.inductionOn q fun p => ψ.map_smul r p
    }
    invMap := {
      toFun := fun x => (quotProj N).toFun (Classical.choose (hψ_surj x))
      map_add := fun x1 x2 => by
        apply Quotient.sound
        show ψ.toFun ((ProdMod X F).add (Classical.choose (hψ_surj (X.add x1 x2)))
          ((ProdMod X F).neg ((ProdMod X F).add (Classical.choose (hψ_surj x1)) (Classical.choose (hψ_surj x2))))) = X.zero
        rw [ψ.map_add, ψ.map_neg, ψ.map_add,
            Classical.choose_spec (hψ_surj (X.add x1 x2)),
            Classical.choose_spec (hψ_surj x1),
            Classical.choose_spec (hψ_surj x2), mod_add_right_neg]
      map_smul := fun r x => by
        apply Quotient.sound
        show ψ.toFun ((ProdMod X F).add (Classical.choose (hψ_surj (X.smul r x)))
          ((ProdMod X F).neg ((ProdMod X F).smul r (Classical.choose (hψ_surj x))))) = X.zero
        rw [ψ.map_add, ψ.map_neg, ψ.map_smul,
            Classical.choose_spec (hψ_surj (X.smul r x)),
            Classical.choose_spec (hψ_surj x), mod_add_right_neg]
    }
    left_inv := fun q => Quotient.inductionOn q fun p => by
      apply Quotient.sound
      show ψ.toFun ((ProdMod X F).add (Classical.choose (hψ_surj (ψ.toFun p))) ((ProdMod X F).neg p)) = X.zero
      rw [ψ.map_add, ψ.map_neg, Classical.choose_spec (hψ_surj (ψ.toFun p)), mod_add_right_neg]
    right_inv := fun x => Classical.choose_spec (hψ_surj x)
  }
  have hN_sum : IsDirectSummand N :=
    hXF_D2 N ⟨fstSub X F, fstSub_isDirectSummand X F, ⟨eQX.trans (fstSubEquiv X F)⟩⟩
  have ⟨sN, hsN⟩ := (isSplitSES_iff_right (canonSES N)).mp hN_sum
  -- Section s : X → F of π via prodSnd ∘ sN ∘ eQX.invMap!
  let s : LinMap X F := (prodSnd X F).comp (sN.comp eQX.invMap)
  have hs : ∀ x, π.toFun (s.toFun x) = x := by
    intro x
    show ψ.toFun (sN.toFun (eQX.invMap.toFun x)) = x
    have h1 : (quotProj N).toFun (sN.toFun (eQX.invMap.toFun x)) = eQX.invMap.toFun x := hsN _
    have h2 := congrArg eQX.toMap.toFun h1
    rw [eQX.right_inv] at h2
    exact h2
  exact fun {A B C} E _ φ => pProjective_of_retract (allProperClass R) hF_proj s π hs E trivial φ

/-- Theorem 2(b): If P has enough P-projectives, then P-direct-projective = D2 iff P = All. -/
theorem d2_reduction_iff_all (P : ProperClass R) (henough : HasEnoughPProjectives P) :
    (∀ M : ModData R, IsPDirectProjective P M → IsD2 M) ↔
    (∀ {A B C : ModData R} (E : SES A B C), P.mem E) := by
  constructor
  · intro hD2 A B C E
    have hpproj_proj := pDirectProjective_eq_D2_imp_pProjective_eq_projective P hD2
    have ⟨X, hX_pproj, D, EX, hEX⟩ := henough C
    have hX_proj : IsProjective X := hpproj_proj X hX_pproj
    have ⟨h, hh⟩ := hX_proj E trivial EX.g
    have hcomp : EX.g = E.g.comp h := LinMap.ext fun x => (hh x).symm
    exact P.epi_cancel h E EX hcomp hEX
  · intro hall M hM N hK
    exact hM N (hall (canonSES N)) hK

/-- Theorem 3 (Simultaneous Reduction): If P has enough P-injectives OR enough P-projectives,
    then BOTH P-direct-injective = C2 and P-direct-projective = D2 hold iff P = All. -/
theorem both_reduction_iff_all (P : ProperClass R)
    (henough : HasEnoughPInjectives P ∨ HasEnoughPProjectives P) :
    ((∀ M : ModData R, IsPDirectInjective P M → IsC2 M) ∧
     (∀ M : ModData R, IsPDirectProjective P M → IsD2 M)) ↔
    (∀ {A B C : ModData R} (E : SES A B C), P.mem E) := by
  constructor
  · intro ⟨hC2, hD2⟩ A B C E
    cases henough with
    | inl hI => exact (c2_reduction_iff_all P hI).mp hC2 E
    | inr hP => exact (d2_reduction_iff_all P hP).mp hD2 E
  · intro hall
    exact ⟨fun M hM N hK => hM N (hall (canonSES N)) hK,
           fun M hM N hK => hM N (hall (canonSES N)) hK⟩

/-- Every projectively generated proper class (indexed by `ι : Type u`) has enough P-projectives. -/
theorem projGen_hasEnoughPProjectives {ι : Type u} (T : ι → ModData R) :
    HasEnoughPProjectives (projGenClass T) := by
  intro C
  -- Take X := FinSupp C.M R × (direct sum of T i over all (i, φ : LinMap (T i) C)).
  -- Represent the direct sum as finitely supported dependent functions:
  let Idx : Type u := (i : ι) × LinMap (T i) C
  let DSum : ModData R := {
    M := { f : (idx : Idx) → (T idx.1).M // ∃ l : List Idx, ∀ idx, idx ∉ l → f idx = (T idx.1).zero }
    zero := ⟨fun idx => (T idx.1).zero, ⟨[], fun _ _ => rfl⟩⟩
    add := fun f g => ⟨fun idx => (T idx.1).add (f.val idx) (g.val idx), by
      have ⟨lf, hlf⟩ := f.property
      have ⟨lg, hlg⟩ := g.property
      refine ⟨lf ++ lg, fun idx hi => ?_⟩
      dsimp only
      rw [hlf idx (fun h => hi (List.mem_append_left lg h)),
          hlg idx (fun h => hi (List.mem_append_right lf h)), (T idx.1).zero_add]⟩
    neg := fun f => ⟨fun idx => (T idx.1).neg (f.val idx), by
      have ⟨lf, hlf⟩ := f.property
      refine ⟨lf, fun idx hi => ?_⟩
      dsimp only; rw [hlf idx hi, mod_neg_zero]⟩
    smul := fun r f => ⟨fun idx => (T idx.1).smul r (f.val idx), by
      have ⟨lf, hlf⟩ := f.property
      refine ⟨lf, fun idx hi => ?_⟩
      dsimp only; rw [hlf idx hi, mod_smul_zero]⟩
    add_assoc := fun f g h => Subtype.ext (funext fun idx => (T idx.1).add_assoc ..)
    add_comm := fun f g => Subtype.ext (funext fun idx => (T idx.1).add_comm ..)
    zero_add := fun f => Subtype.ext (funext fun idx => (T idx.1).zero_add ..)
    add_left_neg := fun f => Subtype.ext (funext fun idx => (T idx.1).add_left_neg ..)
    smul_add := fun r f g => Subtype.ext (funext fun idx => (T idx.1).smul_add ..)
    add_smul := fun r s f => Subtype.ext (funext fun idx => (T idx.1).add_smul ..)
    mul_smul := fun r s f => Subtype.ext (funext fun idx => (T idx.1).mul_smul ..)
    one_smul := fun f => Subtype.ext (funext fun idx => (T idx.1).one_smul ..)
  }
  let dsSingle (idx0 : Idx) (x : (T idx0.1).M) : DSum.M :=
    ⟨fun idx => if h : idx = idx0 then h ▸ x else (T idx.1).zero,
     ⟨[idx0], fun idx hi => by
       have hne : idx ≠ idx0 := fun h => hi (h ▸ List.mem_cons_self ..)
       exact dite_eq_right hne⟩⟩
  let dsEval (M : ModData R) (v : (idx : Idx) → LinMap (T idx.1) M) : LinMap DSum M := {
    toFun := fun f => listSum M (fun idx => (v idx).toFun (f.val idx)) (listDedup (Classical.choose f.property))
    map_add := fun f g => by
      let lf := Classical.choose f.property
      let lg := Classical.choose g.property
      let lfg := Classical.choose (DSum.add f g).property
      let lall := listDedup (lf ++ lg ++ lfg)
      have hnd := listDedup_nodup (lf ++ lg ++ lfg)
      have h1 : listSum M (fun idx => (v idx).toFun ((T idx.1).add (f.val idx) (g.val idx))) (listDedup lfg) =
          listSum M (fun idx => (v idx).toFun ((T idx.1).add (f.val idx) (g.val idx))) lall := by
        apply listSum_eq_of_nodup M _ (listDedup_nodup lfg) hnd
        intro idx hi; rw [mem_listDedup, mem_listDedup]
        have hne : (T idx.1).add (f.val idx) (g.val idx) ≠ (T idx.1).zero := fun h0 => hi (by rw [h0, (v idx).map_zero])
        have hmem : idx ∈ lfg := Classical.byContradiction fun hnot => hne (Classical.choose_spec (DSum.add f g).property idx hnot)
        exact ⟨fun _ => List.mem_append_right _ hmem, fun _ => hmem⟩
      have h2 : listSum M (fun idx => (v idx).toFun (f.val idx)) (listDedup lf) =
          listSum M (fun idx => (v idx).toFun (f.val idx)) lall := by
        apply listSum_eq_of_nodup M _ (listDedup_nodup lf) hnd
        intro idx hi; rw [mem_listDedup, mem_listDedup]
        have hne : f.val idx ≠ (T idx.1).zero := fun h0 => hi (by rw [h0, (v idx).map_zero])
        have hmem : idx ∈ lf := Classical.byContradiction fun hnot => hne (Classical.choose_spec f.property idx hnot)
        exact ⟨fun _ => List.mem_append_left _ (List.mem_append_left _ hmem), fun _ => hmem⟩
      have h3 : listSum M (fun idx => (v idx).toFun (g.val idx)) (listDedup lg) =
          listSum M (fun idx => (v idx).toFun (g.val idx)) lall := by
        apply listSum_eq_of_nodup M _ (listDedup_nodup lg) hnd
        intro idx hi; rw [mem_listDedup, mem_listDedup]
        have hne : g.val idx ≠ (T idx.1).zero := fun h0 => hi (by rw [h0, (v idx).map_zero])
        have hmem : idx ∈ lg := Classical.byContradiction fun hnot => hne (Classical.choose_spec g.property idx hnot)
        exact ⟨fun _ => List.mem_append_left _ (List.mem_append_right _ hmem), fun _ => hmem⟩
      show listSum M (fun idx => (v idx).toFun ((T idx.1).add (f.val idx) (g.val idx))) (listDedup lfg) =
           M.add (listSum M (fun idx => (v idx).toFun (f.val idx)) (listDedup lf))
                 (listSum M (fun idx => (v idx).toFun (g.val idx)) (listDedup lg))
      rw [h1, h2, h3, ← listSum_add]
      exact congrArg (fun fn => listSum M fn lall) (funext fun idx => (v idx).map_add (f.val idx) (g.val idx))
    map_smul := fun r f => by
      let lf := Classical.choose f.property
      let lrf := Classical.choose (DSum.smul r f).property
      let lall := listDedup (lf ++ lrf)
      have hnd := listDedup_nodup (lf ++ lrf)
      have h1 : listSum M (fun idx => (v idx).toFun ((T idx.1).smul r (f.val idx))) (listDedup lrf) =
          listSum M (fun idx => (v idx).toFun ((T idx.1).smul r (f.val idx))) lall := by
        apply listSum_eq_of_nodup M _ (listDedup_nodup lrf) hnd
        intro idx hi; rw [mem_listDedup, mem_listDedup]
        have hne : (T idx.1).smul r (f.val idx) ≠ (T idx.1).zero := fun h0 => hi (by rw [h0, (v idx).map_zero])
        have hmem : idx ∈ lrf := Classical.byContradiction fun hnot => hne (Classical.choose_spec (DSum.smul r f).property idx hnot)
        exact ⟨fun _ => List.mem_append_right _ hmem, fun _ => hmem⟩
      have h2 : listSum M (fun idx => (v idx).toFun (f.val idx)) (listDedup lf) =
          listSum M (fun idx => (v idx).toFun (f.val idx)) lall := by
        apply listSum_eq_of_nodup M _ (listDedup_nodup lf) hnd
        intro idx hi; rw [mem_listDedup, mem_listDedup]
        have hne : f.val idx ≠ (T idx.1).zero := fun h0 => hi (by rw [h0, (v idx).map_zero])
        have hmem : idx ∈ lf := Classical.byContradiction fun hnot => hne (Classical.choose_spec f.property idx hnot)
        exact ⟨fun _ => List.mem_append_left _ hmem, fun _ => hmem⟩
      show listSum M (fun idx => (v idx).toFun ((T idx.1).smul r (f.val idx))) (listDedup lrf) =
           M.smul r (listSum M (fun idx => (v idx).toFun (f.val idx)) (listDedup lf))
      rw [h1, h2, ← listSum_smul]
      exact congrArg (fun fn => listSum M fn lall) (funext fun idx => (v idx).map_smul r (f.val idx))
  }
  have dsEval_single : ∀ (M : ModData R) (v : (idx : Idx) → LinMap (T idx.1) M) (idx0 : Idx) (x : (T idx0.1).M),
      (dsEval M v).toFun (dsSingle idx0 x) = (v idx0).toFun x := by
    intro M v idx0 x
    let f := dsSingle idx0 x
    have h1 : listSum M (fun idx => (v idx).toFun (f.val idx)) (listDedup (Classical.choose f.property)) =
        listSum M (fun idx => (v idx).toFun (f.val idx)) [idx0] := by
      apply listSum_eq_of_nodup M _ (listDedup_nodup _) (ListNodup.cons (by intro h; cases h) ListNodup.nil)
      intro idx hi; rw [mem_listDedup]
      have hne : f.val idx ≠ (T idx.1).zero := fun h0 => hi (by rw [h0, (v idx).map_zero])
      have heq : idx = idx0 := Classical.byContradiction fun h => hne (dite_eq_right h)
      have hmem : idx ∈ Classical.choose f.property :=
        Classical.byContradiction fun hnot => hne (Classical.choose_spec f.property idx hnot)
      rw [heq]; exact ⟨fun _ => List.mem_cons_self .., fun _ => heq ▸ hmem⟩
    show listSum M (fun idx => (v idx).toFun (f.val idx)) (listDedup (Classical.choose f.property)) = (v idx0).toFun x
    rw [h1]
    simp only [listSum, f, dsSingle, mod_add_zero, dite_true]
  let dsSingle_lin : (idx0 : Idx) → LinMap (T idx0.1) DSum := fun idx0 => {
    toFun := dsSingle idx0
    map_add := fun x y => Subtype.ext (funext fun idx => by
      show (if h : idx = idx0 then h ▸ (T idx0.1).add x y else (T idx.1).zero) =
           (T idx.1).add (if h : idx = idx0 then h ▸ x else (T idx.1).zero)
                         (if h : idx = idx0 then h ▸ y else (T idx.1).zero)
      cases Classical.em (idx = idx0) with
      | inl h => subst h; simp
      | inr h => simp [dite_eq_right h, (T idx.1).zero_add])
    map_smul := fun r x => Subtype.ext (funext fun idx => by
      show (if h : idx = idx0 then h ▸ (T idx0.1).smul r x else (T idx.1).zero) =
           (T idx.1).smul r (if h : idx = idx0 then h ▸ x else (T idx.1).zero)
      cases Classical.em (idx = idx0) with
      | inl h => subst h; simp
      | inr h => simp [dite_eq_right h, mod_smul_zero])
  }
  have hDSum_pproj : IsPProjective (projGenClass T) DSum := by
    intro A B D E hE φ
    let lift_idx : (idx : Idx) → LinMap (T idx.1) B := fun idx =>
      Classical.choose (hE idx.1 (φ.comp (dsSingle_lin idx)))
    have hlift : ∀ idx x, E.g.toFun ((lift_idx idx).toFun x) = φ.toFun (dsSingle idx x) :=
      fun idx x => Classical.choose_spec (hE idx.1 (φ.comp (dsSingle_lin idx))) x
    refine ⟨dsEval B lift_idx, fun f => ?_⟩
    -- Express f as sum of dsSingle idx (f.val idx) over listDedup (Classical.choose f.property).
    let l := listDedup (Classical.choose f.property)
    have hf_eq : f = listSum DSum (fun idx => dsSingle idx (f.val idx)) l := by
      apply Subtype.ext; funext j
      have hval : ∀ (ls : List Idx), (listSum DSum (fun idx => dsSingle idx (f.val idx)) ls).val j =
          if j ∈ ls then (if ListNodup ls then f.val j else (listSum DSum (fun idx => dsSingle idx (f.val idx)) ls).val j)
          else (T j.1).zero := by
        intro ls
        induction ls with
        | nil => simp [listSum, DSum]
        | cons a rest ih =>
          cases Classical.em (ListNodup (a :: rest)) with
          | inr hnot =>
            cases Classical.em (j ∈ a :: rest) with
            | inl hmem => rw [ite_eq_left hmem, ite_eq_right hnot]
            | inr hnmem =>
              rw [ite_eq_right hnmem]
              have hne : j ≠ a := fun h => hnmem (h ▸ List.mem_cons_self ..)
              have hnr : j ∉ rest := fun h => hnmem (List.mem_cons_of_mem a h)
              show (T j.1).add (if h : j = a then h ▸ f.val a else (T j.1).zero)
                  ((listSum DSum (fun idx => dsSingle idx (f.val idx)) rest).val j) = (T j.1).zero
              rw [dite_eq_right hne, (T j.1).zero_add]
              have ih' := ih; rw [ite_eq_right hnr] at ih'; exact ih'
          | inl hnd =>
            cases hnd with
            | cons hna hndr =>
              cases Classical.em (j ∈ a :: rest) with
              | inr hnmem =>
                rw [ite_eq_right hnmem]
                have hne : j ≠ a := fun h => hnmem (h ▸ List.mem_cons_self ..)
                have hnr : j ∉ rest := fun h => hnmem (List.mem_cons_of_mem a h)
                show (T j.1).add (if h : j = a then h ▸ f.val a else (T j.1).zero)
                    ((listSum DSum (fun idx => dsSingle idx (f.val idx)) rest).val j) = (T j.1).zero
                rw [dite_eq_right hne, (T j.1).zero_add]
                have ih' := ih; rw [ite_eq_right hnr] at ih'; exact ih'
              | inl hmem =>
                rw [ite_eq_left hmem, ite_eq_left (ListNodup.cons hna hndr)]
                show (T j.1).add (if h : j = a then h ▸ f.val a else (T j.1).zero)
                    ((listSum DSum (fun idx => dsSingle idx (f.val idx)) rest).val j) = f.val j
                cases Classical.em (j = a) with
                | inl hja =>
                  subst hja
                  have ih' := ih; rw [ite_eq_right hna] at ih'
                  rw [ih', mod_add_zero]
                  simp only [dite_true]
                | inr hne =>
                  rw [dite_eq_right hne, (T j.1).zero_add]
                  have hjr : j ∈ rest := by
                    cases List.mem_cons.mp hmem with
                    | inl h => exact False.elim (hne h)
                    | inr h => exact h
                  have ih' := ih; rw [ite_eq_left hjr, ite_eq_left hndr] at ih'; exact ih'
      have hnd := listDedup_nodup (Classical.choose f.property)
      have hv := hval l
      cases Classical.em (j ∈ l) with
      | inl hjl => rw [ite_eq_left hjl, ite_eq_left hnd] at hv; exact hv.symm
      | inr hnjl =>
        rw [ite_eq_right hnjl] at hv; rw [hv]
        exact Classical.choose_spec f.property j (fun h => hnjl (mem_listDedup.mpr h))
    have hmap : ∀ (ls : List Idx),
        E.g.toFun (listSum B (fun idx => (lift_idx idx).toFun (f.val idx)) ls) =
        φ.toFun (listSum DSum (fun idx => dsSingle idx (f.val idx)) ls) := by
      intro ls
      induction ls with
      | nil => rw [listSum, listSum, E.g.map_zero, φ.map_zero]
      | cons a rest ih =>
        simp only [listSum, E.g.map_add, φ.map_add, ih, hlift]
    show E.g.toFun (listSum B (fun idx => (lift_idx idx).toFun (f.val idx)) l) = φ.toFun f
    conv => rhs; rw [hf_eq]
    exact hmap l
  let F := FinSupp C.M R
  let πF : LinMap F C := finSuppEval (fun c => c)
  let πD : LinMap DSum C := dsEval C (fun idx => idx.2)
  let π : LinMap (ProdMod F DSum) C := prodCopair πF πD
  have hπ_surj : ∀ c, ∃ p, π.toFun p = c := fun c =>
    ⟨(finSuppSingle R c R.one, DSum.zero), by
      show C.add (πF.toFun (finSuppSingle R c R.one)) (πD.toFun DSum.zero) = c
      rw [finSuppEval_single, C.one_smul, πD.map_zero, mod_add_zero]⟩
  refine ⟨ProdMod F DSum, pProjective_prod (projGenClass T) (projective_isPProjective _ (finSupp_isProjective C.M R)) hDSum_pproj,
    subMod (kerSub π), sesOfSurj π hπ_surj, ?_⟩
  intro i φ
  refine ⟨(prodInr F DSum).comp (dsSingle_lin ⟨i, φ⟩), fun x => ?_⟩
  show C.add (πF.toFun F.zero) (πD.toFun (dsSingle ⟨i, φ⟩ x)) = φ.toFun x
  rw [πF.map_zero, C.zero_add, dsEval_single]

/-- Every injectively cogenerated proper class (indexed by `ι : Type u`) has enough P-injectives. -/
theorem injCogen_hasEnoughPInjectives {ι : Type u} (C : ι → ModData R) :
    HasEnoughPInjectives (injCogenClass C) := by
  intro A
  have ⟨E, ιE, hE_inj, hιE_inj⟩ := exists_injective_embedding A
  let Idx : Type u := (i : ι) × LinMap A (C i)
  let ProdC : ModData R := {
    M := (idx : Idx) → (C idx.1).M
    zero := fun idx => (C idx.1).zero
    add := fun f g idx => (C idx.1).add (f idx) (g idx)
    neg := fun f idx => (C idx.1).neg (f idx)
    smul := fun r f idx => (C idx.1).smul r (f idx)
    add_assoc := fun f g h => funext fun idx => (C idx.1).add_assoc ..
    add_comm := fun f g => funext fun idx => (C idx.1).add_comm ..
    zero_add := fun f => funext fun idx => (C idx.1).zero_add ..
    add_left_neg := fun f => funext fun idx => (C idx.1).add_left_neg ..
    smul_add := fun r f g => funext fun idx => (C idx.1).smul_add ..
    add_smul := fun r s f => funext fun idx => (C idx.1).add_smul ..
    mul_smul := fun r s f => funext fun idx => (C idx.1).mul_smul ..
    one_smul := fun f => funext fun idx => (C idx.1).one_smul ..
  }
  have hProdC_pinj : IsPInjective (injCogenClass C) ProdC := by
    intro A' B' C' E' hE' φ
    let proj (idx : Idx) : LinMap ProdC (C idx.1) := {
      toFun := fun f => f idx
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
    let ext (idx : Idx) : LinMap B' (C idx.1) :=
      Classical.choose (hE' idx.1 ((proj idx).comp φ))
    have hext : ∀ idx a, (ext idx).toFun (E'.f.toFun a) = φ.toFun a idx :=
      fun idx a => Classical.choose_spec (hE' idx.1 ((proj idx).comp φ)) a
    refine ⟨{
      toFun := fun b idx => (ext idx).toFun b
      map_add := fun b1 b2 => funext fun idx => (ext idx).map_add b1 b2
      map_smul := fun r b => funext fun idx => (ext idx).map_smul r b
    }, fun a => funext fun idx => hext idx a⟩
  let embC : LinMap A ProdC := {
    toFun := fun a idx => idx.2.toFun a
    map_add := fun a1 a2 => funext fun idx => idx.2.map_add a1 a2
    map_smul := fun r a => funext fun idx => idx.2.map_smul r a
  }
  let emb : LinMap A (ProdMod E ProdC) := prodPair ιE embC
  have hemb_inj : ∀ a1 a2, emb.toFun a1 = emb.toFun a2 → a1 = a2 := fun a1 a2 heq =>
    hιE_inj a1 a2 (congrArg Prod.fst heq)
  refine ⟨ProdMod E ProdC, pInjective_prod (injCogenClass C) (injective_isPInjective _ hE_inj) hProdC_pinj,
    QuotMod (ProdMod E ProdC) (imSub emb), sesOfInj emb hemb_inj, ?_⟩
  intro i φ
  refine ⟨{
    toFun := fun p => p.2 ⟨i, φ⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }, fun _ => rfl⟩

end ReductionTheorems

/-! ### Section 6: The Sharp Asymmetry Counterexample over Z_{(2)} (Theorem 4) -/

section CounterexampleZLoc2

attribute [local instance] Classical.propDecidable

/-- Raw elements of the discrete valuation ring Z_{(2)} = { num / den | den odd }. -/
structure RawZ2 where
  num : Int
  den : Nat
  den_odd : den % 2 = 1

theorem rawZ2_den_pos (a : RawZ2) : a.den > 0 := by
  have h := a.den_odd; omega

def rawZ2Setoid : Setoid RawZ2 where
  r a b := a.num * (b.den : Int) = b.num * (a.den : Int)
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {a b c} h1 h2 => by
      have hbpos := rawZ2_den_pos b
      have hb : (b.den : Int) ≠ 0 := by omega
      have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
        calc (a.num * (c.den : Int)) * (b.den : Int)
            = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
          _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
          _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
          _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
          _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_right hb hmul
  }

def Z2 : Type 0 := Quotient rawZ2Setoid

def z2Mk (num : Int) (den : Nat) (h : den % 2 = 1) : Z2 :=
  Quotient.mk rawZ2Setoid ⟨num, den, h⟩

theorem nat_mul_odd {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  have h1 : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Nat.mul_mod a b 2
  rw [h1, ha, hb]

def z2Add : Z2 → Z2 → Z2 :=
  Quotient.lift₂
    (fun a b => z2Mk (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (nat_mul_odd a.den_odd b.den_odd))
    (by
      intro a1 b1 a2 b2 ha hb
      apply Quotient.sound
      show (a1.num * b1.den + b1.num * a1.den) * ((a2.den * b2.den : Nat) : Int) =
           (a2.num * b2.den + b2.num * a2.den) * ((a1.den * b1.den : Nat) : Int)
      simp only [Int.natCast_mul]
      have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
        calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
            = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (b1.den : Int), Int.mul_comm (b1.den : Int) (a2.den : Int),
                  Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
          _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
          _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int), ← Int.mul_assoc (a1.den : Int),
                  Int.mul_comm (a1.den : Int) (b2.den : Int), Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
      have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
        calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
            = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int), ← Int.mul_assoc (a1.den : Int),
                  Int.mul_comm (a1.den : Int) (b2.den : Int), Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
          _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
          _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int), ← Int.mul_assoc (b1.den : Int),
                  Int.mul_comm (b1.den : Int) (a2.den : Int), Int.mul_assoc (a2.den : Int), ← Int.mul_assoc,
                  Int.mul_comm (b1.den : Int) (a1.den : Int)]
      rw [Int.add_mul, Int.add_mul, h1, h2])

def z2Neg : Z2 → Z2 :=
  Quotient.lift (fun a => z2Mk (-a.num) a.den a.den_odd) (by
    intro a b h
    apply Quotient.sound
    show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
    rw [Int.neg_mul, Int.neg_mul, h])

def z2Mul : Z2 → Z2 → Z2 :=
  Quotient.lift₂
    (fun a b => z2Mk (a.num * b.num) (a.den * b.den) (nat_mul_odd a.den_odd b.den_odd))
    (by
      intro a1 b1 a2 b2 ha hb
      apply Quotient.sound
      show (a1.num * b1.num) * ((a2.den * b2.den : Nat) : Int) =
           (a2.num * b2.num) * ((a1.den * b1.den : Nat) : Int)
      simp only [Int.natCast_mul]
      calc (a1.num * b1.num) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc b1.num, Int.mul_comm b1.num (a2.den : Int),
                Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
        _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
        _ = (a2.num * b2.num) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (a1.den : Int), Int.mul_comm (a1.den : Int) b2.num,
                Int.mul_assoc b2.num, ← Int.mul_assoc])

abbrev ZLoc2 : RingData.{0} where
  R := Z2
  zero := z2Mk 0 1 (by omega)
  one := z2Mk 1 1 (by omega)
  add := z2Add
  neg := z2Neg
  mul := z2Mul
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show ((x.num * y.den + y.num * x.den) * z.den + z.num * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * ((y.den * z.den : Nat) : Int) + (y.num * z.den + z.num * y.den) * x.den) * (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)]
    apply congrArg (fun t => t * ((x.den : Int) * ((y.den : Int) * (z.den : Int))))
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    have h1 : (x.num * (y.den : Int)) * (z.den : Int) = x.num * ((y.den : Int) * (z.den : Int)) := Int.mul_assoc ..
    have h2 : (y.num * (x.den : Int)) * (z.den : Int) = (y.num * (z.den : Int)) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    have h3 : z.num * ((x.den : Int) * (y.den : Int)) = (z.num * (y.den : Int)) * (x.den : Int) := by
      rw [Int.mul_comm (x.den : Int) (y.den : Int), ← Int.mul_assoc]
    rw [h1, h2, h3]
  add_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    show (x.num * y.den + y.num * x.den) * ((y.den * x.den : Nat) : Int) =
         (y.num * x.den + x.num * y.den) * ((x.den * y.den : Nat) : Int)
    rw [Int.add_comm (x.num * y.den), Nat.mul_comm y.den x.den]
  zero_add a := Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show (0 * x.den + x.num * (1 : Nat)) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
    simp [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
  add_left_neg a := Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show ((-x.num) * x.den + x.num * x.den) * (1 : Nat) = 0 * ((x.den * x.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show ((x.num * y.num) * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * (y.num * z.num)) * (((x.den * y.den) * z.den : Nat) : Int)
    rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc x.den y.den z.den]
  one_mul a := Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show (1 * x.num) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
    simp [Int.one_mul, Nat.one_mul]
  mul_one a := Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show (x.num * 1) * (x.den : Int) = x.num * ((x.den * 1 : Nat) : Int)
    simp [Int.mul_one, Nat.mul_one]
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show (x.num * (y.num * z.den + z.num * y.den)) * (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
         ((x.num * y.num) * ((x.den * z.den : Nat) : Int) + (x.num * z.num) * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have h1 : x.num * (y.num * (z.den : Int)) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int))) =
              (x.num * y.num) * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
      simp only [← Int.mul_assoc]
      calc x.num * y.num * (z.den : Int) * (x.den : Int) * (y.den : Int) * (x.den : Int) * (z.den : Int)
          = x.num * y.num * (x.den : Int) * (z.den : Int) * (y.den : Int) * (x.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc (x.num * y.num) (z.den : Int) (x.den : Int), Int.mul_comm (z.den : Int) (x.den : Int), ← Int.mul_assoc]
        _ = x.num * y.num * (x.den : Int) * (z.den : Int) * (x.den : Int) * (y.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc (x.num * y.num * (x.den : Int) * (z.den : Int)) (y.den : Int) (x.den : Int),
                Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
    have h2 : x.num * (z.num * (y.den : Int)) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int))) =
              (x.num * z.num) * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
      simp only [← Int.mul_assoc]
      calc x.num * z.num * (y.den : Int) * (x.den : Int) * (y.den : Int) * (x.den : Int) * (z.den : Int)
          = x.num * z.num * (x.den : Int) * (y.den : Int) * (y.den : Int) * (x.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc (x.num * z.num) (y.den : Int) (x.den : Int), Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
        _ = x.num * z.num * (x.den : Int) * (y.den : Int) * (x.den : Int) * (y.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc (x.num * z.num * (x.den : Int) * (y.den : Int)) (y.den : Int) (x.den : Int),
                Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
    rw [h1, h2]
  right_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show ((x.num * y.den + y.num * x.den) * z.num) * (((x.den * z.den) * (y.den * z.den) : Nat) : Int) =
         ((x.num * z.num) * ((y.den * z.den : Nat) : Int) + (y.num * z.num) * ((x.den * z.den : Nat) : Int)) * (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    have h1 : x.num * (y.den : Int) * z.num * (((x.den : Int) * (z.den : Int)) * ((y.den : Int) * (z.den : Int))) =
              (x.num * z.num) * ((y.den : Int) * (z.den : Int)) * (((x.den : Int) * (y.den : Int)) * (z.den : Int)) := by
      simp only [← Int.mul_assoc]
      calc x.num * (y.den : Int) * z.num * (x.den : Int) * (z.den : Int) * (y.den : Int) * (z.den : Int)
          = x.num * z.num * (y.den : Int) * (x.den : Int) * (z.den : Int) * (y.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc x.num (y.den : Int) z.num, Int.mul_comm (y.den : Int) z.num, ← Int.mul_assoc x.num]
        _ = x.num * z.num * (y.den : Int) * (z.den : Int) * (x.den : Int) * (y.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc (x.num * z.num * (y.den : Int)) (x.den : Int) (z.den : Int),
                Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    have h2 : y.num * (x.den : Int) * z.num * (((x.den : Int) * (z.den : Int)) * ((y.den : Int) * (z.den : Int))) =
              (y.num * z.num) * ((x.den : Int) * (z.den : Int)) * (((x.den : Int) * (y.den : Int)) * (z.den : Int)) := by
      simp only [← Int.mul_assoc]
      calc y.num * (x.den : Int) * z.num * (x.den : Int) * (z.den : Int) * (y.den : Int) * (z.den : Int)
          = y.num * z.num * (x.den : Int) * (x.den : Int) * (z.den : Int) * (y.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc y.num (x.den : Int) z.num, Int.mul_comm (x.den : Int) z.num, ← Int.mul_assoc y.num]
        _ = y.num * z.num * (x.den : Int) * (z.den : Int) * (x.den : Int) * (y.den : Int) * (z.den : Int) := by
            rw [Int.mul_assoc (y.num * z.num * (x.den : Int)) (x.den : Int) (z.den : Int),
                Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    rw [h1, h2]

theorem z2_mul_comm (a b : Z2) : z2Mul a b = z2Mul b a :=
  Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    show (x.num * y.num) * ((y.den * x.den : Nat) : Int) = (y.num * x.num) * ((x.den * y.den : Nat) : Int)
    rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den]

def z2Two : Z2 := z2Mk 2 1 (by omega)

def z2Pow2 (k : Nat) : Z2 := z2Mk ((2 ^ k : Nat) : Int) 1 (by omega)

theorem z2Pow2_zero : z2Pow2 0 = ZLoc2.one := rfl

theorem z2Pow2_one : z2Pow2 1 = z2Two := rfl

theorem z2Pow2_add (a b : Nat) : z2Pow2 (a + b) = z2Mul (z2Pow2 a) (z2Pow2 b) := by
  apply Quotient.sound
  show ((2 ^ (a + b) : Nat) : Int) * ((1 * 1 : Nat) : Int) =
       (((2 ^ a : Nat) : Int) * ((2 ^ b : Nat) : Int)) * (1 : Nat)
  rw [Nat.pow_add, Int.natCast_mul]

theorem z2Pow2_succ (k : Nat) : z2Pow2 (k + 1) = z2Mul z2Two (z2Pow2 k) := by
  have h : k + 1 = 1 + k := Nat.add_comm k 1
  rw [h, z2Pow2_add, z2Pow2_one]

theorem ZLoc2_mul_comm (a b : ZLoc2.R) : ZLoc2.mul a b = ZLoc2.mul b a := z2_mul_comm a b
theorem ZLoc2_pow2_add (a b : Nat) : z2Pow2 (a + b) = ZLoc2.mul (z2Pow2 a) (z2Pow2 b) := z2Pow2_add a b
theorem ZLoc2_pow2_succ (k : Nat) : z2Pow2 (k + 1) = ZLoc2.mul z2Two (z2Pow2 k) := z2Pow2_succ k

theorem nat_factor_pow2 (n : Nat) (hn : n > 0) :
    ∃ (k m : Nat), n = 2 ^ k * m ∧ m % 2 = 1 := by
  suffices ∀ N, ∀ n, n ≤ N → n > 0 → ∃ (k m : Nat), n = 2 ^ k * m ∧ m % 2 = 1 from
    this n n (Nat.le_refl n) hn
  intro N
  induction N with
  | zero => intro n hle hpos; omega
  | succ N ih =>
    intro n hle hpos
    cases Nat.mod_two_eq_zero_or_one n with
    | inr hodd => exact ⟨0, n, by simp, hodd⟩
    | inl heven =>
      have hhalf_pos : n / 2 > 0 := by omega
      have hhalf_le : n / 2 ≤ N := by omega
      have ⟨k, m, hkm, hmodd⟩ := ih (n / 2) hhalf_le hhalf_pos
      refine ⟨k + 1, m, ?_, hmodd⟩
      have h2 : n = 2 * (n / 2) := by omega
      rw [h2, hkm, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

/-- Every nonzero element of Z_{(2)} factors as 2^k * u with u a unit. -/
theorem z2_factor_pow2 (r : Z2) (hr : r ≠ ZLoc2.zero) :
    ∃ (k : Nat) (u v : Z2), r = z2Mul (z2Pow2 k) u ∧ z2Mul u v = ZLoc2.one ∧ z2Mul v u = ZLoc2.one := by
  refine Quotient.inductionOn r (fun x hx => ?_) hr
  have hnum_ne : x.num ≠ 0 := by
    intro h0
    apply hx
    apply Quotient.sound
    show x.num * (1 : Nat) = 0 * (x.den : Int)
    rw [h0]; simp
  have habs_pos : x.num.natAbs > 0 := Int.natAbs_pos.mpr hnum_ne
  have ⟨k, m, hkm, hmodd⟩ := nat_factor_pow2 x.num.natAbs habs_pos
  cases Int.le_total 0 x.num with
  | inl hnonneg =>
    have hxnum : x.num = ((2 ^ k * m : Nat) : Int) := by
      have h1 : x.num = (x.num.natAbs : Int) := (Int.natAbs_of_nonneg hnonneg).symm
      rw [h1, hkm]
    let u : Z2 := z2Mk (m : Int) x.den x.den_odd
    let v : Z2 := z2Mk (x.den : Int) m hmodd
    refine ⟨k, u, v, ?_, ?_, ?_⟩
    · apply Quotient.sound
      show x.num * ((1 * x.den : Nat) : Int) = (((2 ^ k : Nat) : Int) * (m : Int)) * (x.den : Int)
      rw [hxnum, Int.natCast_mul, Nat.one_mul]
    · apply Quotient.sound
      show ((m : Int) * (x.den : Int)) * (1 : Nat) = 1 * ((x.den * m : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.mul_comm]
    · apply Quotient.sound
      show ((x.den : Int) * (m : Int)) * (1 : Nat) = 1 * ((m * x.den : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.mul_comm]
  | inr hnonpos =>
    have hxnum : x.num = -((2 ^ k * m : Nat) : Int) := by
      have h1 : -x.num = (x.num.natAbs : Int) := by omega
      rw [← hkm]; omega
    let u : Z2 := z2Mk (-(m : Int)) x.den x.den_odd
    let v : Z2 := z2Mk (-(x.den : Int)) m hmodd
    refine ⟨k, u, v, ?_, ?_, ?_⟩
    · apply Quotient.sound
      show x.num * ((1 * x.den : Nat) : Int) = (((2 ^ k : Nat) : Int) * (-(m : Int))) * (x.den : Int)
      rw [hxnum, Int.natCast_mul, Nat.one_mul, Int.mul_neg]
    · apply Quotient.sound
      show ((-(m : Int)) * (-(x.den : Int))) * (1 : Nat) = 1 * ((x.den * m : Nat) : Int)
      simp only [Int.neg_mul_neg, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.mul_comm]
    · apply Quotient.sound
      show ((-(x.den : Int)) * (-(m : Int))) * (1 : Nat) = 1 * ((m * x.den : Nat) : Int)
      simp only [Int.neg_mul_neg, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.mul_comm]

theorem z2_two_not_unit (s : Z2) : z2Mul z2Two s ≠ ZLoc2.one := by
  refine Quotient.inductionOn s fun x heq => ?_
  have hrel := Quotient.exact heq
  have h1 : (2 * x.num) * (1 : Nat) = 1 * ((1 * x.den : Nat) : Int) := hrel
  have hodd := x.den_odd
  omega

theorem z2_pow2_mul_cancel (k : Nat) {a b : Z2} (h : z2Mul (z2Pow2 k) a = z2Mul (z2Pow2 k) b) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) h
  have hrel := Quotient.exact hxy
  have h1 : (((2 ^ k : Nat) : Int) * x.num) * ((1 * y.den : Nat) : Int) =
            (((2 ^ k : Nat) : Int) * y.num) * ((1 * x.den : Nat) : Int) := hrel
  have h2pos : (2 ^ k : Nat) > 0 := Nat.pow_pos (by omega)
  have h2ne : ((2 ^ k : Nat) : Int) ≠ 0 := by omega
  apply Quotient.sound
  show x.num * (y.den : Int) = y.num * (x.den : Int)
  have h1' : ((2 ^ k : Nat) : Int) * (x.num * (y.den : Int)) =
             ((2 ^ k : Nat) : Int) * (y.num * (x.den : Int)) := by
    simp only [Nat.one_mul] at h1
    rw [← Int.mul_assoc, ← Int.mul_assoc]
    exact h1
  exact Int.eq_of_mul_eq_mul_left h2ne h1'

theorem z2_not_two_divisible (r : Z2) (hdiv : ∀ k : Nat, ∃ s : Z2, r = z2Mul (z2Pow2 k) s) :
    r = ZLoc2.zero := by
  apply Classical.byContradiction
  intro hne
  have ⟨k, u, v, hru, huv, _⟩ := z2_factor_pow2 r hne
  have ⟨s, hs⟩ := hdiv (k + 1)
  have heq : z2Mul (z2Pow2 k) u = z2Mul (z2Pow2 k) (z2Mul z2Two s) := by
    calc z2Mul (z2Pow2 k) u = r := hru.symm
      _ = z2Mul (z2Pow2 (k + 1)) s := hs
      _ = z2Mul (z2Mul z2Two (z2Pow2 k)) s := by rw [z2Pow2_succ]
      _ = z2Mul (z2Mul (z2Pow2 k) z2Two) s := by rw [z2_mul_comm z2Two (z2Pow2 k)]
      _ = z2Mul (z2Pow2 k) (z2Mul z2Two s) := ZLoc2.mul_assoc (z2Pow2 k) z2Two s
  have hu : u = z2Mul z2Two s := z2_pow2_mul_cancel k heq
  have h1 : z2Mul z2Two (z2Mul s v) = ZLoc2.one := by
    calc z2Mul z2Two (z2Mul s v) = z2Mul (z2Mul z2Two s) v := (ZLoc2.mul_assoc z2Two s v).symm
      _ = z2Mul u v := by rw [← hu]
      _ = ZLoc2.one := huv
  exact z2_two_not_unit (z2Mul s v) h1

/-- Embedding Z_{(2)} → Q. -/
def z2ToRat : Z2 → RatQ :=
  Quotient.lift (fun a => ratMk a.num a.den (rawZ2_den_pos a)) (fun _ _ h => Quotient.sound h)

theorem z2ToRat_add (a b : Z2) : z2ToRat (z2Add a b) = ratAdd (z2ToRat a) (z2ToRat b) :=
  Quotient.inductionOn₂ a b fun _ _ => rfl

theorem z2ToRat_mul (a b : Z2) : z2ToRat (z2Mul a b) = ratMul (z2ToRat a) (z2ToRat b) :=
  Quotient.inductionOn₂ a b fun _ _ => rfl

theorem z2ToRat_one : z2ToRat ZLoc2.one = RatRing.one := rfl

/-- The fraction field Q viewed as a Z_{(2)}-module. -/
def QMod : ModData ZLoc2 where
  M := RatQ
  zero := RatRing.zero
  add := ratAdd
  neg := ratNeg
  smul r q := ratMul (z2ToRat r) q
  add_assoc := RatRing.add_assoc
  add_comm := RatRing.add_comm
  zero_add := RatRing.zero_add
  add_left_neg := RatRing.add_left_neg
  smul_add r x y := RatRing.left_distrib (z2ToRat r) x y
  add_smul r s x := by show ratMul (z2ToRat (z2Add r s)) x = _; rw [z2ToRat_add]; exact RatRing.right_distrib ..
  mul_smul r s x := by show ratMul (z2ToRat (z2Mul r s)) x = _; rw [z2ToRat_mul]; exact RatRing.mul_assoc ..
  one_smul x := RatRing.one_mul x

def qDivPow2 (k : Nat) (q : QMod.M) : QMod.M :=
  ratMul (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega))) q

theorem qMod_pow2_div (k : Nat) (q : QMod.M) : QMod.smul (z2Pow2 k) (qDivPow2 k q) = q := by
  show ratMul (z2ToRat (z2Pow2 k)) (ratMul (ratMk 1 (2 ^ k) _) q) = q
  have hassoc : ratMul (z2ToRat (z2Pow2 k)) (ratMul (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega))) q) =
      ratMul (ratMul (z2ToRat (z2Pow2 k)) (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega)))) q :=
    (RatRing.mul_assoc (z2ToRat (z2Pow2 k)) (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega))) q).symm
  have h1 : ratMul (z2ToRat (z2Pow2 k)) (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega))) = RatRing.one := by
    apply Quotient.sound
    show (((2 ^ k : Nat) : Int) * 1) * (1 : Nat) = 1 * ((1 * 2 ^ k : Nat) : Int)
    simp
  rw [hassoc, h1]
  exact RatRing.one_mul q

theorem qDivPow2_add (k : Nat) (q1 q2 : QMod.M) :
    qDivPow2 k (QMod.add q1 q2) = QMod.add (qDivPow2 k q1) (qDivPow2 k q2) :=
  RatRing.left_distrib (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega))) q1 q2

theorem qDivPow2_smul (k : Nat) (r : Z2) (q : QMod.M) :
    qDivPow2 k (QMod.smul r q) = QMod.smul r (qDivPow2 k q) := by
  show ratMul (ratMk 1 (2 ^ k) _) (ratMul (z2ToRat r) q) = ratMul (z2ToRat r) (ratMul (ratMk 1 (2 ^ k) _) q)
  have hcomm : ratMul (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega))) (z2ToRat r) =
      ratMul (z2ToRat r) (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega))) :=
    Quotient.inductionOn r fun x => by
      apply Quotient.sound
      show (1 * x.num) * ((x.den * 2 ^ k : Nat) : Int) = (x.num * 1) * ((2 ^ k * x.den : Nat) : Int)
      rw [Int.one_mul, Int.mul_one, Nat.mul_comm]
  calc ratMul (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega))) (ratMul (z2ToRat r) q)
      = ratMul (ratMul (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega))) (z2ToRat r)) q :=
          (RatRing.mul_assoc (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega))) (z2ToRat r) q).symm
    _ = ratMul (ratMul (z2ToRat r) (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega)))) q := by rw [hcomm]
    _ = ratMul (z2ToRat r) (ratMul (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega))) q) :=
          RatRing.mul_assoc (z2ToRat r) (ratMk 1 (2 ^ k) (Nat.pow_pos (by omega))) q

/-- The projectively generated proper class P_Q = P_{Q} on Z_{(2)}-Mod. -/
def P_Q : ProperClass ZLoc2 :=
  projGenClass (R := ZLoc2) (fun _ : Unit => QMod)

/-- Theorem 4(a): P_Q is strictly smaller than the class of all short exact sequences. -/
theorem P_Q_ne_all : ¬ (∀ {A B C : ModData ZLoc2} (E : SES A B C), P_Q.mem E) := by
  intro hall
  let F0 := FinSupp QMod.M ZLoc2
  let π0 : LinMap F0 QMod := finSuppEval (fun q => q)
  have hπ0_surj : ∀ q, ∃ f, π0.toFun f = q := fun q =>
    ⟨finSuppSingle ZLoc2 q ZLoc2.one, by rw [finSuppEval_single, QMod.one_smul]⟩
  have ⟨s0, hs0⟩ := hall (sesOfSurj π0 hπ0_surj) () (LinMap.id QMod)
  have hs0_zero : s0.toFun RatRing.one = F0.zero := by
    apply Subtype.ext; funext idx
    apply z2_not_two_divisible
    intro k
    refine ⟨(s0.toFun (qDivPow2 k RatRing.one)).val idx, ?_⟩
    have h1 := congrArg (fun (f : F0.M) => f.val idx) (s0.map_smul (z2Pow2 k) (qDivPow2 k RatRing.one))
    have hdiv : QMod.smul (z2Pow2 k) (qDivPow2 k RatRing.one) = RatRing.one := qMod_pow2_div k RatRing.one
    exact (congrArg (fun q => (s0.toFun q).val idx) hdiv.symm).trans h1
  have h10 : RatRing.one = RatRing.zero := by
    have h : π0.toFun (s0.toFun RatRing.one) = RatRing.one := hs0 RatRing.one
    rw [hs0_zero, π0.map_zero] at h
    exact h.symm
  have hrel := Quotient.exact h10
  have hbad : (1 : Int) * (1 : Nat) = (0 : Int) * (1 : Nat) := hrel
  omega

/-- Theorem 4(b): P_Q-direct-projective does NOT reduce to classical D2. -/
theorem P_Q_d2_fails : ∃ M : ModData ZLoc2, IsPDirectProjective P_Q M ∧ ¬ IsD2 M := by
  apply Classical.byContradiction
  intro hno
  apply P_Q_ne_all
  apply (d2_reduction_iff_all P_Q (projGen_hasEnoughPProjectives (fun _ : Unit => QMod))).mp
  intro M hM
  apply Classical.byContradiction
  intro hnD2
  exact hno ⟨M, hM, hnD2⟩

/-! #### Section 6b: Proof that every P_Q-direct-injective Z_{(2)}-module is C2 -/

/-- Lemma 6.1: Every bounded submodule (2^k • N = 0) is a P_Q-submodule. -/
theorem bounded_isPQSubmodule {M : ModData ZLoc2} (N : Submodule M) (k : Nat)
    (hbdd : ∀ x, N.mem x → M.smul (z2Pow2 k) x = M.zero) :
    P_Q.mem (canonSES N) := by
  intro _ φ
  have hwell : ∀ m1 m2 : M.M, (quotProj N).toFun m1 = (quotProj N).toFun m2 →
      M.smul (z2Pow2 k) m1 = M.smul (z2Pow2 k) m2 := by
    intro m1 m2 heq
    have hmem : N.mem (M.add m1 (M.neg m2)) := Quotient.exact heq
    have h0 := hbdd _ hmem
    rw [M.smul_add, mod_smul_neg] at h0
    exact mod_sub_eq_zero M h0
  let liftM : QMod.M → M.M := fun q => Classical.choose (quotProj_surj N (φ.toFun (qDivPow2 k q)))
  have hliftM : ∀ q, (quotProj N).toFun (liftM q) = φ.toFun (qDivPow2 k q) :=
    fun q => Classical.choose_spec (quotProj_surj N (φ.toFun (qDivPow2 k q)))
  refine ⟨{
    toFun := fun q => M.smul (z2Pow2 k) (liftM q)
    map_add := fun q1 q2 => by
      rw [← M.smul_add]
      apply hwell
      rw [hliftM, (quotProj N).map_add, hliftM, hliftM, ← φ.map_add, qDivPow2_add]
    map_smul := fun r q => by
      rw [← M.mul_smul, ZLoc2_mul_comm r (z2Pow2 k), M.mul_smul]
      apply hwell
      rw [hliftM, (quotProj N).map_smul, hliftM, ← φ.map_smul, qDivPow2_smul]
  }, fun q => ?_⟩
  show (quotProj N).toFun (M.smul (z2Pow2 k) (liftM q)) = φ.toFun q
  rw [(quotProj N).map_smul, hliftM, ← φ.map_smul, qMod_pow2_div]

/-- Lemma 6.2: A direct summand of a P_Q-direct-injective module is P_Q-direct-injective. -/
theorem pDirectInjective_of_summand {M : ModData ZLoc2} (hM : IsPDirectInjective P_Q M)
    (L : Submodule M) (hL : IsDirectSummand L) :
    IsPDirectInjective P_Q (subMod L) := by
  have ⟨rL, hrL⟩ := hL
  intro N hNP ⟨K, ⟨rK, hrK⟩, ⟨eNK⟩⟩
  let N' : Submodule M := imSub ((subInc L).comp (subInc N))
  let K' : Submodule M := imSub ((subInc L).comp (subInc K))
  have hK'_sum : IsDirectSummand K' := by
    refine ⟨{
      toFun := fun m => ⟨((subInc L).comp (subInc K)).toFun (rK.toFun (rL.toFun m)), ⟨rK.toFun (rL.toFun m), rfl⟩⟩
      map_add := fun m1 m2 => Subtype.ext (by
        show ((subInc L).comp (subInc K)).toFun (rK.toFun (rL.toFun (M.add m1 m2))) =
             M.add (((subInc L).comp (subInc K)).toFun (rK.toFun (rL.toFun m1)))
                   (((subInc L).comp (subInc K)).toFun (rK.toFun (rL.toFun m2)))
        rw [rL.map_add, rK.map_add, ((subInc L).comp (subInc K)).map_add])
      map_smul := fun r m => Subtype.ext (by
        show ((subInc L).comp (subInc K)).toFun (rK.toFun (rL.toFun (M.smul r m))) =
             M.smul r (((subInc L).comp (subInc K)).toFun (rK.toFun (rL.toFun m)))
        rw [rL.map_smul, rK.map_smul, ((subInc L).comp (subInc K)).map_smul])
    }, fun y => by
      apply Subtype.ext
      have ⟨k, hk⟩ := y.property
      show (rK.toFun (rL.toFun y.val)).val.val = y.val
      have hy : y.val = k.val.val := hk.symm
      rw [hy]
      have h1 : rL.toFun k.val.val = k.val := hrL k.val
      have h2 : rK.toFun k.val = k := hrK k
      rw [h1, h2]⟩
  let eNN' : LinEquiv (subMod N) (subMod N') := {
    toMap := {
      toFun := fun n => ⟨n.val.val, ⟨n, rfl⟩⟩
      map_add := fun _ _ => Subtype.ext rfl
      map_smul := fun _ _ => Subtype.ext rfl
    }
    invMap := {
      toFun := fun y => Classical.choose y.property
      map_add := fun y1 y2 => by
        apply Subtype.ext; apply Subtype.ext
        have h12 : (Classical.choose ((subMod N').add y1 y2).property).val.val = M.add y1.val y2.val :=
          Classical.choose_spec ((subMod N').add y1 y2).property
        have h1 : (Classical.choose y1.property).val.val = y1.val := Classical.choose_spec y1.property
        have h2 : (Classical.choose y2.property).val.val = y2.val := Classical.choose_spec y2.property
        show (Classical.choose ((subMod N').add y1 y2).property).val.val =
             M.add (Classical.choose y1.property).val.val (Classical.choose y2.property).val.val
        rw [h12, h1, h2]
      map_smul := fun r y => by
        apply Subtype.ext; apply Subtype.ext
        have hr : (Classical.choose ((subMod N').smul r y).property).val.val = M.smul r y.val :=
          Classical.choose_spec ((subMod N').smul r y).property
        have h1 : (Classical.choose y.property).val.val = y.val := Classical.choose_spec y.property
        show (Classical.choose ((subMod N').smul r y).property).val.val =
             M.smul r (Classical.choose y.property).val.val
        rw [hr, h1]
    }
    left_inv := fun n => Subtype.ext (Subtype.ext (Classical.choose_spec (⟨n, rfl⟩ : N'.mem n.val.val)))
    right_inv := fun y => Subtype.ext (Classical.choose_spec y.property)
  }
  let eKK' : LinEquiv (subMod K) (subMod K') := {
    toMap := {
      toFun := fun k => ⟨k.val.val, ⟨k, rfl⟩⟩
      map_add := fun _ _ => Subtype.ext rfl
      map_smul := fun _ _ => Subtype.ext rfl
    }
    invMap := {
      toFun := fun y => Classical.choose y.property
      map_add := fun y1 y2 => by
        apply Subtype.ext; apply Subtype.ext
        have h12 : (Classical.choose ((subMod K').add y1 y2).property).val.val = M.add y1.val y2.val :=
          Classical.choose_spec ((subMod K').add y1 y2).property
        have h1 : (Classical.choose y1.property).val.val = y1.val := Classical.choose_spec y1.property
        have h2 : (Classical.choose y2.property).val.val = y2.val := Classical.choose_spec y2.property
        show (Classical.choose ((subMod K').add y1 y2).property).val.val =
             M.add (Classical.choose y1.property).val.val (Classical.choose y2.property).val.val
        rw [h12, h1, h2]
      map_smul := fun r y => by
        apply Subtype.ext; apply Subtype.ext
        have hr : (Classical.choose ((subMod K').smul r y).property).val.val = M.smul r y.val :=
          Classical.choose_spec ((subMod K').smul r y).property
        have h1 : (Classical.choose y.property).val.val = y.val := Classical.choose_spec y.property
        show (Classical.choose ((subMod K').smul r y).property).val.val =
             M.smul r (Classical.choose y.property).val.val
        rw [hr, h1]
    }
    left_inv := fun k => Subtype.ext (Subtype.ext (Classical.choose_spec (⟨k, rfl⟩ : K'.mem k.val.val)))
    right_inv := fun y => Subtype.ext (Classical.choose_spec y.property)
  }
  have hN'P : P_Q.mem (canonSES N') := by
    intro _ φ
    let pL : LinMap (QuotMod M N') (QuotMod (subMod L) N) := {
      toFun := Quotient.lift (fun m => (quotProj N).toFun (rL.toFun m)) (by
        intro m1 m2 h
        have ⟨n, hn⟩ := h
        apply Quotient.sound
        show N.mem ((subMod L).add (rL.toFun m1) ((subMod L).neg (rL.toFun m2)))
        have hr : (subMod L).add (rL.toFun m1) ((subMod L).neg (rL.toFun m2)) = rL.toFun (M.add m1 (M.neg m2)) := by
          rw [rL.map_add, rL.map_neg]
        rw [hr]
        have hn' : M.add m1 (M.neg m2) = n.val.val := hn.symm
        rw [hn']
        have h1 : rL.toFun n.val.val = n.val := hrL n.val
        rw [h1]; exact n.property)
      map_add := fun q1 q2 => Quotient.inductionOn₂ q1 q2 fun m1 m2 => by
        show (quotProj N).toFun (rL.toFun (M.add m1 m2)) =
             (QuotMod (subMod L) N).add ((quotProj N).toFun (rL.toFun m1)) ((quotProj N).toFun (rL.toFun m2))
        rw [rL.map_add, (quotProj N).map_add]
      map_smul := fun r q => Quotient.inductionOn q fun m => by
        show (quotProj N).toFun (rL.toFun (M.smul r m)) =
             (QuotMod (subMod L) N).smul r ((quotProj N).toFun (rL.toFun m))
        rw [rL.map_smul, (quotProj N).map_smul]
    }
    let pComp : LinMap (QuotMod M N') M := {
      toFun := Quotient.lift (fun m => M.add m (M.neg (rL.toFun m).val)) (by
        intro m1 m2 h
        have ⟨n, hn⟩ := h
        apply mod_sub_eq_zero M
        rw [mod_sub_add_sub, mod_neg_neg, M.add_comm (M.neg (rL.toFun m1).val),
            ← mod_neg_sub M (rL.toFun m1).val (rL.toFun m2).val]
        have hr : (rL.toFun (M.add m1 (M.neg m2))).val = M.add (rL.toFun m1).val (M.neg (rL.toFun m2).val) := by
          rw [rL.map_add, rL.map_neg]; rfl
        have hn' : M.add m1 (M.neg m2) = n.val.val := hn.symm
        have h1 : rL.toFun n.val.val = n.val := hrL n.val
        rw [← hr, hn', h1, mod_add_right_neg])
      map_add := fun q1 q2 => Quotient.inductionOn₂ q1 q2 fun m1 m2 => by
        show M.add (M.add m1 m2) (M.neg (rL.toFun (M.add m1 m2)).val) =
             M.add (M.add m1 (M.neg (rL.toFun m1).val)) (M.add m2 (M.neg (rL.toFun m2).val))
        rw [rL.map_add]
        exact mod_sub_add_sub M m1 (rL.toFun m1).val m2 (rL.toFun m2).val
      map_smul := fun r q => Quotient.inductionOn q fun m => by
        show M.add (M.smul r m) (M.neg (rL.toFun (M.smul r m)).val) =
             M.smul r (M.add m (M.neg (rL.toFun m).val))
        rw [rL.map_smul, M.smul_add, mod_smul_neg]; rfl
    }
    have ⟨ψL, hψL⟩ := hNP () (pL.comp φ)
    refine ⟨{
      toFun := fun q => M.add (ψL.toFun q).val (pComp.toFun (φ.toFun q))
      map_add := fun q1 q2 => by
        have h1 := ψL.map_add q1 q2
        have h2 := φ.map_add q1 q2
        show M.add (ψL.toFun (QMod.add q1 q2)).val (pComp.toFun (φ.toFun (QMod.add q1 q2))) = _
        rw [h1, h2, pComp.map_add]
        show M.add (M.add (ψL.toFun q1).val (ψL.toFun q2).val) (M.add (pComp.toFun (φ.toFun q1)) (pComp.toFun (φ.toFun q2))) = _
        rw [M.add_assoc, ← M.add_assoc (ψL.toFun q2).val, M.add_comm (ψL.toFun q2).val, M.add_assoc, ← M.add_assoc]
      map_smul := fun r q => by
        have h1 := ψL.map_smul r q
        have h2 := φ.map_smul r q
        show M.add (ψL.toFun (QMod.smul r q)).val (pComp.toFun (φ.toFun (QMod.smul r q))) = _
        rw [h1, h2, pComp.map_smul, M.smul_add]; rfl
    }, fun q => ?_⟩
    have ⟨m, hm⟩ := quotProj_surj N' (φ.toFun q)
    show (quotProj N').toFun (M.add (ψL.toFun q).val (pComp.toFun (φ.toFun q))) = φ.toFun q
    rw [← hm]
    apply Quotient.sound
    show N'.mem (M.add (M.add (ψL.toFun q).val (M.add m (M.neg (rL.toFun m).val))) (M.neg m))
    have hsimp : M.add (M.add (ψL.toFun q).val (M.add m (M.neg (rL.toFun m).val))) (M.neg m) =
        M.add (ψL.toFun q).val (M.neg (rL.toFun m).val) := by
      rw [M.add_assoc, M.add_assoc m, M.add_comm (M.neg (rL.toFun m).val) (M.neg m),
          ← M.add_assoc m (M.neg m), mod_add_right_neg, M.zero_add]
    rw [hsimp]
    have hqN : (quotProj N).toFun (ψL.toFun q) = (quotProj N).toFun (rL.toFun m) := by
      have h1 := hψL q
      simp only [LinMap.comp] at h1
      rw [← hm] at h1
      exact h1
    have hmemN : N.mem ((subMod L).add (ψL.toFun q) ((subMod L).neg (rL.toFun m))) := Quotient.exact hqN
    exact ⟨⟨(subMod L).add (ψL.toFun q) ((subMod L).neg (rL.toFun m)), hmemN⟩, rfl⟩
  have hN'_sum : IsDirectSummand N' :=
    hM N' hN'P ⟨K', hK'_sum, ⟨eNN'.symm.trans (eNK.trans eKK')⟩⟩
  have ⟨rN', hrN'⟩ := hN'_sum
  refine ⟨eNN'.invMap.comp (rN'.comp (subInc L)), fun n => ?_⟩
  simp only [LinMap.comp]
  have h1 : rN'.toFun n.val.val = eNN'.toMap.toFun n := hrN' (eNN'.toMap.toFun n)
  exact (congrArg eNN'.invMap.toFun h1).trans (eNN'.left_inv n)

/-- Lemma 6.3: Every torsion-free P_Q-direct-injective Z_{(2)}-module is 2-divisible. -/
theorem torsionFree_pDirectInjective_divisible {L : ModData ZLoc2}
    (htf : ∀ x : L.M, L.smul z2Two x = L.zero → x = L.zero)
    (hL : IsPDirectInjective P_Q L) :
    ∀ x : L.M, ∃ y : L.M, L.smul z2Two y = x := by
  let mul2 : LinMap L L := {
    toFun := fun x => L.smul z2Two x
    map_add := fun x y => L.smul_add z2Two x y
    map_smul := fun r x => by rw [← L.mul_smul, ZLoc2_mul_comm z2Two r, L.mul_smul]
  }
  let N : Submodule L := imSub mul2
  let topSub : Submodule L := {
    mem := fun _ => True
    zero_mem := trivial
    add_mem := fun _ _ => trivial
    neg_mem := fun _ => trivial
    smul_mem := fun _ {_} _ => trivial
  }
  have htop_sum : IsDirectSummand topSub :=
    ⟨{ toFun := fun x => ⟨x, trivial⟩, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
     fun _ => rfl⟩
  have hmul2_inj : ∀ x y, mul2.toFun x = mul2.toFun y → x = y := by
    intro x y heq
    have heq' : L.smul z2Two x = L.smul z2Two y := heq
    have h0 : L.smul z2Two (L.add x (L.neg y)) = L.zero := by
      rw [L.smul_add, mod_smul_neg, heq', mod_add_right_neg]
    exact mod_sub_eq_zero L (htf _ h0)
  let eNT : LinEquiv (subMod N) (subMod topSub) := {
    toMap := {
      toFun := fun y => ⟨Classical.choose y.property, trivial⟩
      map_add := fun y1 y2 => Subtype.ext (by
        apply hmul2_inj
        have h12 : mul2.toFun (Classical.choose ((subMod N).add y1 y2).property) = L.add y1.val y2.val :=
          Classical.choose_spec ((subMod N).add y1 y2).property
        have h1 : mul2.toFun (Classical.choose y1.property) = y1.val := Classical.choose_spec y1.property
        have h2 : mul2.toFun (Classical.choose y2.property) = y2.val := Classical.choose_spec y2.property
        show mul2.toFun (Classical.choose ((subMod N).add y1 y2).property) =
             mul2.toFun (L.add (Classical.choose y1.property) (Classical.choose y2.property))
        rw [h12, mul2.map_add, h1, h2])
      map_smul := fun r y => Subtype.ext (by
        apply hmul2_inj
        have hr : mul2.toFun (Classical.choose ((subMod N).smul r y).property) = L.smul r y.val :=
          Classical.choose_spec ((subMod N).smul r y).property
        have h1 : mul2.toFun (Classical.choose y.property) = y.val := Classical.choose_spec y.property
        show mul2.toFun (Classical.choose ((subMod N).smul r y).property) =
             mul2.toFun (L.smul r (Classical.choose y.property))
        rw [hr, mul2.map_smul, h1])
    }
    invMap := {
      toFun := fun x => ⟨mul2.toFun x.val, ⟨x.val, rfl⟩⟩
      map_add := fun x1 x2 => Subtype.ext (mul2.map_add x1.val x2.val)
      map_smul := fun r x => Subtype.ext (mul2.map_smul r x.val)
    }
    left_inv := fun y => Subtype.ext (Classical.choose_spec y.property)
    right_inv := fun x => Subtype.ext (hmul2_inj _ _ (Classical.choose_spec (⟨x.val, rfl⟩ : N.mem (mul2.toFun x.val))))
  }
  have hNP : P_Q.mem (canonSES N) := by
    intro _ φ
    refine ⟨LinMap.zero QMod L, fun q => ?_⟩
    show (quotProj N).toFun L.zero = φ.toFun q
    rw [(quotProj N).map_zero]
    have hq : φ.toFun q = (QuotMod L N).smul z2Two (φ.toFun (qDivPow2 1 q)) := by
      have hdiv : QMod.smul z2Two (qDivPow2 1 q) = q := by
        rw [← z2Pow2_one]; exact qMod_pow2_div 1 q
      exact (congrArg φ.toFun hdiv.symm).trans (φ.map_smul z2Two (qDivPow2 1 q))
    rw [hq]
    have ⟨x, hx⟩ := quotProj_surj N (φ.toFun (qDivPow2 1 q))
    rw [← hx, ← (quotProj N).map_smul]
    exact ((quotProj_eq_zero_iff N (L.smul z2Two x)).mpr ⟨x, rfl⟩).symm
  have ⟨rN, hrN⟩ := hL N hNP ⟨topSub, htop_sum, ⟨eNT⟩⟩
  intro x
  have hdiff : L.add x (L.neg (rN.toFun x).val) = L.zero := by
    apply htf
    have h2in : N.mem (L.smul z2Two (L.add x (L.neg (rN.toFun x).val))) := ⟨_, rfl⟩
    have hr1 : (rN.toFun (L.smul z2Two (L.add x (L.neg (rN.toFun x).val)))).val =
        L.smul z2Two (L.add x (L.neg (rN.toFun x).val)) :=
      congrArg Subtype.val (hrN ⟨_, h2in⟩)
    have hr2 : rN.toFun (L.smul z2Two (L.add x (L.neg (rN.toFun x).val))) = (subMod N).zero := by
      have hrx : rN.toFun (rN.toFun x).val = rN.toFun x := hrN (rN.toFun x)
      rw [rN.map_smul, rN.map_add, rN.map_neg, hrx, mod_add_right_neg, mod_smul_zero]
    rw [hr2] at hr1
    exact hr1.symm
  have hxN : N.mem x := by
    have heq := mod_sub_eq_zero L hdiff
    rw [heq]; exact (rN.toFun x).property
  exact hxN

/-- Helper: 2-divisible implies 2^k-divisible for all k. -/
theorem pow2_div_of_two_div {D : ModData ZLoc2}
    (hdiv : ∀ x : D.M, ∃ y : D.M, D.smul z2Two y = x) :
    ∀ k (x : D.M), ∃ y : D.M, D.smul (z2Pow2 k) y = x := by
  intro k
  induction k with
  | zero => intro x; exact ⟨x, D.one_smul x⟩
  | succ k ih =>
    intro x
    have ⟨x1, hx1⟩ := hdiv x
    have ⟨y, hy⟩ := ih x1
    refine ⟨y, ?_⟩
    rw [z2Pow2_succ, D.mul_smul, hy, hx1]

/-- Lemma 6.4: Every 2-divisible Z_{(2)}-module is injective over Z_{(2)}. -/
theorem divisibleZ2_isInjective {D : ModData ZLoc2}
    (hdiv : ∀ x : D.M, ∃ y : D.M, D.smul z2Two y = x) :
    IsInjective D := by
  intro A B C E _ φ
  let IsPartial (G : (B.M × D.M) → Prop) : Prop :=
    (∀ b d1 d2, G (b, d1) → G (b, d2) → d1 = d2) ∧
    G (B.zero, D.zero) ∧
    (∀ b1 d1 b2 d2, G (b1, d1) → G (b2, d2) → G (B.add b1 b2, D.add d1 d2)) ∧
    (∀ r b d, G (b, d) → G (B.smul r b, D.smul r d)) ∧
    (∀ a, G (E.f.toFun a, φ.toFun a))
  let G0 : (B.M × D.M) → Prop := fun p => ∃ a, E.f.toFun a = p.1 ∧ φ.toFun a = p.2
  have hG0 : IsPartial G0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b d1 d2 ⟨a1, ha1, hd1⟩ ⟨a2, ha2, hd2⟩
      dsimp only at ha1 hd1 ha2 hd2
      rw [← hd1, ← hd2, E.f_inj a1 a2 (ha1.trans ha2.symm)]
    · exact ⟨A.zero, E.f.map_zero, φ.map_zero⟩
    · intro b1 d1 b2 d2 ⟨a1, ha1, hd1⟩ ⟨a2, ha2, hd2⟩
      dsimp only at ha1 hd1 ha2 hd2
      exact ⟨A.add a1 a2, by rw [E.f.map_add, ha1, ha2], by rw [φ.map_add, hd1, hd2]⟩
    · intro r b d ⟨a, ha, hd⟩
      dsimp only at ha hd
      exact ⟨A.smul r a, by rw [E.f.map_smul, ha], by rw [φ.map_smul, hd]⟩
    · intro a; exact ⟨a, rfl, rfl⟩
  have hchain : ∀ Ch : ((B.M × D.M) → Prop) → Prop,
      (∃ G, Ch G) → (∀ G, Ch G → IsPartial G) → IsChain Ch → IsPartial (sUnion Ch) := by
    intro Ch ⟨G1, hG1⟩ hCh hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b d1 d2 ⟨Ga, hGa, h1⟩ ⟨Gb, hGb, h2⟩
      cases hc Ga Gb hGa hGb with
      | inl hsub => exact (hCh Gb hGb).1 b d1 d2 (hsub _ h1) h2
      | inr hsub => exact (hCh Ga hGa).1 b d1 d2 h1 (hsub _ h2)
    · exact ⟨G1, hG1, (hCh G1 hG1).2.1⟩
    · intro b1 d1 b2 d2 ⟨Ga, hGa, h1⟩ ⟨Gb, hGb, h2⟩
      cases hc Ga Gb hGa hGb with
      | inl hsub => exact ⟨Gb, hGb, (hCh Gb hGb).2.2.1 b1 d1 b2 d2 (hsub _ h1) h2⟩
      | inr hsub => exact ⟨Ga, hGa, (hCh Ga hGa).2.2.1 b1 d1 b2 d2 h1 (hsub _ h2)⟩
    · intro r b d ⟨Ga, hGa, h1⟩
      exact ⟨Ga, hGa, (hCh Ga hGa).2.2.2.1 r b d h1⟩
    · intro a; exact ⟨G1, hG1, (hCh G1 hG1).2.2.2.2 a⟩
  have ⟨G, hG, hGmax⟩ := zorn_subset IsPartial ⟨G0, hG0⟩ hchain
  have hG_neg : ∀ b d, G (b, d) → G (B.neg b, D.neg d) := by
    intro b d hbd
    have h1 := hG.2.2.2.1 (ZLoc2.neg ZLoc2.one) b d hbd
    rw [mod_neg_smul, B.one_smul, mod_neg_smul, D.one_smul] at h1
    exact h1
  have hdom : ∀ x : B.M, ∃ d : D.M, G (x, d) := by
    intro x
    apply Classical.byContradiction
    intro hnot
    have hex_d : ∃ d0 : D.M, ∀ (r : Z2) (d : D.M), G (B.smul r x, d) → d = D.smul r d0 := by
      cases Classical.em (∃ k : Nat, ∃ d : D.M, G (B.smul (z2Pow2 k) x, d)) with
      | inr hno =>
        refine ⟨D.zero, fun r d hrd => ?_⟩
        have hr0 : r = ZLoc2.zero := by
          apply Classical.byContradiction
          intro hne
          have ⟨k, u, v, hru, _, hvu⟩ := z2_factor_pow2 r hne
          have h1 := hG.2.2.2.1 v (B.smul r x) d hrd
          have hvr : ZLoc2.mul v r = z2Pow2 k := by
            have hvu' : ZLoc2.mul v u = ZLoc2.one := hvu
            calc ZLoc2.mul v r = ZLoc2.mul v (ZLoc2.mul (z2Pow2 k) u) := by rw [hru]
              _ = ZLoc2.mul (ZLoc2.mul v (z2Pow2 k)) u := (ZLoc2.mul_assoc v (z2Pow2 k) u).symm
              _ = ZLoc2.mul (ZLoc2.mul (z2Pow2 k) v) u := by rw [ZLoc2_mul_comm v (z2Pow2 k)]
              _ = ZLoc2.mul (z2Pow2 k) (ZLoc2.mul v u) := ZLoc2.mul_assoc (z2Pow2 k) v u
              _ = ZLoc2.mul (z2Pow2 k) ZLoc2.one := by rw [hvu']
              _ = z2Pow2 k := ZLoc2.mul_one (z2Pow2 k)
          rw [← B.mul_smul, hvr] at h1
          exact hno ⟨k, D.smul v d, h1⟩
        rw [hr0, mod_zero_smul] at hrd ⊢
        exact hG.1 B.zero d D.zero hrd hG.2.1
      | inl hex =>
        have ⟨m, ⟨dm, hdm⟩, hmmin⟩ := exists_least_nat (fun k => ∃ d, G (B.smul (z2Pow2 k) x, d)) hex
        have ⟨d0, hd0⟩ := pow2_div_of_two_div hdiv m dm
        refine ⟨d0, fun r d hrd => ?_⟩
        cases Classical.em (r = ZLoc2.zero) with
        | inl hr0 =>
          rw [hr0, mod_zero_smul] at hrd ⊢
          exact hG.1 B.zero d D.zero hrd hG.2.1
        | inr hrne =>
          have ⟨k, u, v, hru, _, hvu⟩ := z2_factor_pow2 r hrne
          have hkx : G (B.smul (z2Pow2 k) x, D.smul v d) := by
            have h1 := hG.2.2.2.1 v (B.smul r x) d hrd
            have hvu' : ZLoc2.mul v u = ZLoc2.one := hvu
            have hvr : ZLoc2.mul v r = z2Pow2 k := by
              calc ZLoc2.mul v r = ZLoc2.mul v (ZLoc2.mul (z2Pow2 k) u) := by rw [hru]
                _ = ZLoc2.mul (ZLoc2.mul v (z2Pow2 k)) u := (ZLoc2.mul_assoc v (z2Pow2 k) u).symm
                _ = ZLoc2.mul (ZLoc2.mul (z2Pow2 k) v) u := by rw [ZLoc2_mul_comm v (z2Pow2 k)]
                _ = ZLoc2.mul (z2Pow2 k) (ZLoc2.mul v u) := ZLoc2.mul_assoc (z2Pow2 k) v u
                _ = ZLoc2.mul (z2Pow2 k) ZLoc2.one := by rw [hvu']
                _ = z2Pow2 k := ZLoc2.mul_one (z2Pow2 k)
            rw [← B.mul_smul, hvr] at h1
            exact h1
          have hmk : m ≤ k := Classical.byContradiction fun hlt =>
            hmmin k (Nat.lt_of_not_le hlt) ⟨D.smul v d, hkx⟩
          have ⟨j, hj⟩ := Nat.exists_eq_add_of_le hmk
          have hr_eq : r = ZLoc2.mul (ZLoc2.mul (z2Pow2 j) u) (z2Pow2 m) := by
            calc r = ZLoc2.mul (z2Pow2 (m + j)) u := by rw [← hj]; exact hru
              _ = ZLoc2.mul (ZLoc2.mul (z2Pow2 m) (z2Pow2 j)) u := by rw [ZLoc2_pow2_add]
              _ = ZLoc2.mul (ZLoc2.mul (z2Pow2 j) (z2Pow2 m)) u := by rw [ZLoc2_mul_comm (z2Pow2 m) (z2Pow2 j)]
              _ = ZLoc2.mul (z2Pow2 j) (ZLoc2.mul (z2Pow2 m) u) := ZLoc2.mul_assoc ..
              _ = ZLoc2.mul (z2Pow2 j) (ZLoc2.mul u (z2Pow2 m)) := by rw [ZLoc2_mul_comm (z2Pow2 m) u]
              _ = ZLoc2.mul (ZLoc2.mul (z2Pow2 j) u) (z2Pow2 m) := (ZLoc2.mul_assoc ..).symm
          have hG2 : G (B.smul r x, D.smul (ZLoc2.mul (z2Pow2 j) u) dm) := by
            rw [hr_eq, B.mul_smul]
            exact hG.2.2.2.1 (ZLoc2.mul (z2Pow2 j) u) (B.smul (z2Pow2 m) x) dm hdm
          have hd_eq : d = D.smul (ZLoc2.mul (z2Pow2 j) u) dm := hG.1 _ d _ hrd hG2
          rw [hd_eq, ← hd0, ← D.mul_smul, ← hr_eq]
    have ⟨d0, hd0⟩ := hex_d
    let G' : (B.M × D.M) → Prop := fun p =>
      ∃ (b : B.M) (d : D.M) (r : Z2), G (b, d) ∧ p.1 = B.add b (B.smul r x) ∧ p.2 = D.add d (D.smul r d0)
    have hG' : IsPartial G' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro b0 d1 d2 ⟨b1, db1, r1, h1, hb1, hd1⟩ ⟨b2, db2, r2, h2, hb2, hd2⟩
        dsimp only at hb1 hd1 hb2 hd2
        have hrx : B.smul (z2Add r1 (z2Neg r2)) x = B.add b2 (B.neg b1) := by
          rw [B.add_smul, mod_neg_smul]
          apply mod_add_right_cancel B (z := B.add b1 (B.smul r2 x))
          rw [B.add_assoc, ← B.add_assoc (B.neg (B.smul r2 x)), B.add_comm (B.neg (B.smul r2 x)),
              B.add_assoc, B.add_left_neg, mod_add_zero, B.add_comm (B.smul r1 x), ← hb1, hb2]
          rw [B.add_assoc, ← B.add_assoc (B.neg b1) b1, B.add_left_neg, B.zero_add]
        have hGdiff : G (B.smul (z2Add r1 (z2Neg r2)) x, D.add db2 (D.neg db1)) := by
          rw [hrx]; exact hG.2.2.1 _ _ _ _ h2 (hG_neg _ _ h1)
        have hdeq := hd0 (z2Add r1 (z2Neg r2)) (D.add db2 (D.neg db1)) hGdiff
        rw [D.add_smul, mod_neg_smul] at hdeq
        rw [hd1, hd2]
        apply mod_sub_eq_zero D
        rw [mod_sub_add_sub, ← mod_neg_sub D db2 db1, hdeq, D.add_comm, mod_add_right_neg]
      · exact ⟨B.zero, D.zero, ZLoc2.zero, hG.2.1,
               by rw [mod_zero_smul, B.zero_add], by rw [mod_zero_smul, D.zero_add]⟩
      · intro b1 d1 b2 d2 ⟨a1, da1, r1, h1, hb1, hd1⟩ ⟨a2, da2, r2, h2, hb2, hd2⟩
        dsimp only at hb1 hd1 hb2 hd2
        refine ⟨B.add a1 a2, D.add da1 da2, z2Add r1 r2, hG.2.2.1 _ _ _ _ h1 h2, ?_, ?_⟩
        · dsimp only; rw [hb1, hb2, B.add_smul]
          rw [B.add_assoc, ← B.add_assoc (B.smul r1 x) a2, B.add_comm (B.smul r1 x) a2, B.add_assoc, ← B.add_assoc]
        · dsimp only; rw [hd1, hd2, D.add_smul]
          rw [D.add_assoc, ← D.add_assoc (D.smul r1 d0) da2, D.add_comm (D.smul r1 d0) da2, D.add_assoc, ← D.add_assoc]
      · intro s b d ⟨a, da, r, h, hb, hd⟩
        dsimp only at hb hd
        refine ⟨B.smul s a, D.smul s da, z2Mul s r, hG.2.2.2.1 s _ _ h, ?_, ?_⟩
        · dsimp only; rw [hb, B.smul_add, B.mul_smul]
        · dsimp only; rw [hd, D.smul_add, D.mul_smul]
      · intro a
        exact ⟨E.f.toFun a, φ.toFun a, ZLoc2.zero, hG.2.2.2.2 a,
               by rw [mod_zero_smul, mod_add_zero], by rw [mod_zero_smul, mod_add_zero]⟩
    have hsub : IsSubset G G' := fun ⟨b, d⟩ hbd =>
      ⟨b, d, ZLoc2.zero, hbd, by rw [mod_zero_smul, mod_add_zero], by rw [mod_zero_smul, mod_add_zero]⟩
    have hG'subG := hGmax G' hG' hsub
    have hxG' : G' (x, d0) := ⟨B.zero, D.zero, ZLoc2.one, hG.2.1,
      by dsimp only; rw [B.one_smul, B.zero_add], by dsimp only; rw [D.one_smul, D.zero_add]⟩
    exact hnot ⟨d0, hG'subG (x, d0) hxG'⟩
  refine ⟨{
    toFun := fun b => Classical.choose (hdom b)
    map_add := fun b1 b2 => hG.1 (B.add b1 b2) _ _ (Classical.choose_spec (hdom (B.add b1 b2)))
      (hG.2.2.1 _ _ _ _ (Classical.choose_spec (hdom b1)) (Classical.choose_spec (hdom b2)))
    map_smul := fun r b => hG.1 (B.smul r b) _ _ (Classical.choose_spec (hdom (B.smul r b)))
      (hG.2.2.2.1 r _ _ (Classical.choose_spec (hdom b)))
  }, fun a => hG.1 (E.f.toFun a) _ _ (Classical.choose_spec (hdom (E.f.toFun a))) (hG.2.2.2.2 a)⟩

/-- Lemma 6.5: Homogeneous 2^a-bounded Z_{(2)}-modules are relatively injective among 2^a-bounded modules. -/
theorem homog_bounded_extends {B M A : ModData ZLoc2} (a : Nat)
    (hB_hom : ∀ b : B.M, B.smul z2Two b = B.zero → ∃ y : B.M, B.smul (z2Pow2 (a - 1)) y = b)
    (hM_bdd : ∀ m : M.M, M.smul (z2Pow2 a) m = M.zero)
    (f : LinMap A M) (hf : ∀ x y, f.toFun x = f.toFun y → x = y) (φ : LinMap A B) :
    ∃ ψ : LinMap M B, ∀ x, ψ.toFun (f.toFun x) = φ.toFun x := by
  -- Step 1: By induction on k ≤ a, 2^k • b = 0 → b ∈ 2^(a - k) • B.
  have hdiv_step : ∀ k, k ≤ a → ∀ b : B.M, B.smul (z2Pow2 k) b = B.zero →
      ∃ y : B.M, B.smul (z2Pow2 (a - k)) y = b := by
    intro k
    induction k with
    | zero =>
      intro _ b hb
      rw [z2Pow2_zero, B.one_smul] at hb
      exact ⟨B.zero, by rw [hb, mod_smul_zero]⟩
    | succ k ih =>
      intro hk b hb
      have hk_le : k ≤ a := Nat.le_of_succ_le hk
      have h2b : B.smul (z2Pow2 k) (B.smul z2Two b) = B.zero := by
        rw [← B.mul_smul, ZLoc2_mul_comm (z2Pow2 k) z2Two, ← ZLoc2_pow2_succ]
        exact hb
      have ⟨c, hc⟩ := ih hk_le (B.smul z2Two b) h2b
      have hsub : a - k = 1 + (a - (k + 1)) := by omega
      have h2diff : B.smul z2Two (B.add b (B.neg (B.smul (z2Pow2 (a - (k + 1))) c))) = B.zero := by
        rw [B.smul_add, mod_smul_neg, ← B.mul_smul, ← ZLoc2_pow2_succ,
            show (a - (k + 1)) + 1 = a - k by omega, hc, mod_add_right_neg]
      have ⟨w, hw⟩ := hB_hom _ h2diff
      have hsub2 : a - 1 = (a - (k + 1)) + k := by omega
      refine ⟨B.add c (B.smul (z2Pow2 k) w), ?_⟩
      rw [B.smul_add, ← B.mul_smul, ← ZLoc2_pow2_add, ← hsub2, hw,
          B.add_comm (B.smul (z2Pow2 (a - (k + 1))) c), B.add_assoc, B.add_left_neg, mod_add_zero]
  -- Step 2: Zorn's lemma on partial Z_{(2)}-linear extensions G : (M.M × B.M) → Prop.
  let IsPartial (G : (M.M × B.M) → Prop) : Prop :=
    (∀ m b1 b2, G (m, b1) → G (m, b2) → b1 = b2) ∧
    G (M.zero, B.zero) ∧
    (∀ m1 b1 m2 b2, G (m1, b1) → G (m2, b2) → G (M.add m1 m2, B.add b1 b2)) ∧
    (∀ r m b, G (m, b) → G (M.smul r m, B.smul r b)) ∧
    (∀ x, G (f.toFun x, φ.toFun x))
  let G0 : (M.M × B.M) → Prop := fun p => ∃ x, f.toFun x = p.1 ∧ φ.toFun x = p.2
  have hG0 : IsPartial G0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m b1 b2 ⟨x1, hx1, hb1⟩ ⟨x2, hx2, hb2⟩
      dsimp only at hx1 hb1 hx2 hb2
      rw [← hb1, ← hb2, hf x1 x2 (hx1.trans hx2.symm)]
    · exact ⟨A.zero, f.map_zero, φ.map_zero⟩
    · intro m1 b1 m2 b2 ⟨x1, hx1, hb1⟩ ⟨x2, hx2, hb2⟩
      dsimp only at hx1 hb1 hx2 hb2
      exact ⟨A.add x1 x2, by rw [f.map_add, hx1, hx2], by rw [φ.map_add, hb1, hb2]⟩
    · intro r m b ⟨x, hx, hb⟩
      dsimp only at hx hb
      exact ⟨A.smul r x, by rw [f.map_smul, hx], by rw [φ.map_smul, hb]⟩
    · intro x; exact ⟨x, rfl, rfl⟩
  have hchain : ∀ Ch : ((M.M × B.M) → Prop) → Prop,
      (∃ G, Ch G) → (∀ G, Ch G → IsPartial G) → IsChain Ch → IsPartial (sUnion Ch) := by
    intro Ch ⟨G1, hG1⟩ hCh hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m b1 b2 ⟨Ga, hGa, h1⟩ ⟨Gb, hGb, h2⟩
      cases hc Ga Gb hGa hGb with
      | inl hsub => exact (hCh Gb hGb).1 m b1 b2 (hsub _ h1) h2
      | inr hsub => exact (hCh Ga hGa).1 m b1 b2 h1 (hsub _ h2)
    · exact ⟨G1, hG1, (hCh G1 hG1).2.1⟩
    · intro m1 b1 m2 b2 ⟨Ga, hGa, h1⟩ ⟨Gb, hGb, h2⟩
      cases hc Ga Gb hGa hGb with
      | inl hsub => exact ⟨Gb, hGb, (hCh Gb hGb).2.2.1 m1 b1 m2 b2 (hsub _ h1) h2⟩
      | inr hsub => exact ⟨Ga, hGa, (hCh Ga hGa).2.2.1 m1 b1 m2 b2 h1 (hsub _ h2)⟩
    · intro r m b ⟨Ga, hGa, h1⟩
      exact ⟨Ga, hGa, (hCh Ga hGa).2.2.2.1 r m b h1⟩
    · intro x; exact ⟨G1, hG1, (hCh G1 hG1).2.2.2.2 x⟩
  have ⟨G, hG, hGmax⟩ := zorn_subset IsPartial ⟨G0, hG0⟩ hchain
  have hG_neg : ∀ m b, G (m, b) → G (M.neg m, B.neg b) := by
    intro m b hmb
    have h1 := hG.2.2.2.1 (ZLoc2.neg ZLoc2.one) m b hmb
    rw [mod_neg_smul, M.one_smul, mod_neg_smul, B.one_smul] at h1
    exact h1
  have hdom : ∀ x : M.M, ∃ b : B.M, G (x, b) := by
    intro x
    apply Classical.byContradiction
    intro hnot
    have hex : ∃ k : Nat, ∃ b : B.M, G (M.smul (z2Pow2 k) x, b) :=
      ⟨a, B.zero, by rw [hM_bdd x]; exact hG.2.1⟩
    have ⟨m, ⟨bm, hbm⟩, hmmin⟩ := exists_least_nat (fun k => ∃ b, G (M.smul (z2Pow2 k) x, b)) hex
    have hma : m ≤ a := Classical.byContradiction fun hlt =>
      hmmin a (Nat.lt_of_not_le hlt) ⟨B.zero, by rw [hM_bdd x]; exact hG.2.1⟩
    have hbm_ann : B.smul (z2Pow2 (a - m)) bm = B.zero := by
      have h1 := hG.2.2.2.1 (z2Pow2 (a - m)) (M.smul (z2Pow2 m) x) bm hbm
      rw [← M.mul_smul, ← ZLoc2_pow2_add] at h1
      have hsum : a - m + m = a := by omega
      rw [hsum, hM_bdd x] at h1
      exact hG.1 M.zero _ B.zero h1 hG.2.1
    have ⟨b0, hb0⟩ := hdiv_step (a - m) (by omega) bm hbm_ann
    have hsub_m : a - (a - m) = m := by omega
    rw [hsub_m] at hb0
    have hcompat : ∀ (r : Z2) (b : B.M), G (M.smul r x, b) → b = B.smul r b0 := by
      intro r b hrb
      cases Classical.em (r = ZLoc2.zero) with
      | inl hr0 =>
        rw [hr0, mod_zero_smul] at hrb ⊢
        exact hG.1 M.zero b B.zero hrb hG.2.1
      | inr hrne =>
        have ⟨k, u, v, hru, _, hvu⟩ := z2_factor_pow2 r hrne
        have hkx : G (M.smul (z2Pow2 k) x, B.smul v b) := by
          have h1 := hG.2.2.2.1 v (M.smul r x) b hrb
          have hvu' : ZLoc2.mul v u = ZLoc2.one := hvu
          have hvr : ZLoc2.mul v r = z2Pow2 k := by
            calc ZLoc2.mul v r = ZLoc2.mul v (ZLoc2.mul (z2Pow2 k) u) := by rw [hru]
              _ = ZLoc2.mul (ZLoc2.mul v (z2Pow2 k)) u := (ZLoc2.mul_assoc v (z2Pow2 k) u).symm
              _ = ZLoc2.mul (ZLoc2.mul (z2Pow2 k) v) u := by rw [ZLoc2_mul_comm v (z2Pow2 k)]
              _ = ZLoc2.mul (z2Pow2 k) (ZLoc2.mul v u) := ZLoc2.mul_assoc (z2Pow2 k) v u
              _ = ZLoc2.mul (z2Pow2 k) ZLoc2.one := by rw [hvu']
              _ = z2Pow2 k := ZLoc2.mul_one (z2Pow2 k)
          rw [← M.mul_smul, hvr] at h1
          exact h1
        have hmk : m ≤ k := Classical.byContradiction fun hlt =>
          hmmin k (Nat.lt_of_not_le hlt) ⟨B.smul v b, hkx⟩
        have ⟨j, hj⟩ := Nat.exists_eq_add_of_le hmk
        have hr_eq : r = ZLoc2.mul (ZLoc2.mul (z2Pow2 j) u) (z2Pow2 m) := by
          calc r = ZLoc2.mul (z2Pow2 (m + j)) u := by rw [← hj]; exact hru
            _ = ZLoc2.mul (ZLoc2.mul (z2Pow2 m) (z2Pow2 j)) u := by rw [ZLoc2_pow2_add]
            _ = ZLoc2.mul (ZLoc2.mul (z2Pow2 j) (z2Pow2 m)) u := by rw [ZLoc2_mul_comm (z2Pow2 m) (z2Pow2 j)]
            _ = ZLoc2.mul (z2Pow2 j) (ZLoc2.mul (z2Pow2 m) u) := ZLoc2.mul_assoc ..
            _ = ZLoc2.mul (z2Pow2 j) (ZLoc2.mul u (z2Pow2 m)) := by rw [ZLoc2_mul_comm (z2Pow2 m) u]
            _ = ZLoc2.mul (ZLoc2.mul (z2Pow2 j) u) (z2Pow2 m) := (ZLoc2.mul_assoc ..).symm
        have hG2 : G (M.smul r x, B.smul (ZLoc2.mul (z2Pow2 j) u) bm) := by
          rw [hr_eq, M.mul_smul]
          exact hG.2.2.2.1 (ZLoc2.mul (z2Pow2 j) u) (M.smul (z2Pow2 m) x) bm hbm
        have hb_eq : b = B.smul (ZLoc2.mul (z2Pow2 j) u) bm := hG.1 _ b _ hrb hG2
        rw [hb_eq, ← hb0, ← B.mul_smul, ← hr_eq]
    let G' : (M.M × B.M) → Prop := fun p =>
      ∃ (m1 : M.M) (b1 : B.M) (r : Z2), G (m1, b1) ∧ p.1 = M.add m1 (M.smul r x) ∧ p.2 = B.add b1 (B.smul r b0)
    have hG' : IsPartial G' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro m0 d1 d2 ⟨m1, db1, r1, h1, hm1, hd1⟩ ⟨m2, db2, r2, h2, hm2, hd2⟩
        dsimp only at hm1 hd1 hm2 hd2
        have hrx : M.smul (z2Add r1 (z2Neg r2)) x = M.add m2 (M.neg m1) := by
          rw [M.add_smul, mod_neg_smul]
          apply mod_add_right_cancel M (z := M.add m1 (M.smul r2 x))
          rw [M.add_assoc, ← M.add_assoc (M.neg (M.smul r2 x)), M.add_comm (M.neg (M.smul r2 x)),
              M.add_assoc, M.add_left_neg, mod_add_zero, M.add_comm (M.smul r1 x), ← hm1, hm2]
          rw [M.add_assoc, ← M.add_assoc (M.neg m1) m1, M.add_left_neg, M.zero_add]
        have hGdiff : G (M.smul (z2Add r1 (z2Neg r2)) x, B.add db2 (B.neg db1)) := by
          rw [hrx]; exact hG.2.2.1 _ _ _ _ h2 (hG_neg _ _ h1)
        have hdeq := hcompat (z2Add r1 (z2Neg r2)) (B.add db2 (B.neg db1)) hGdiff
        rw [B.add_smul, mod_neg_smul] at hdeq
        rw [hd1, hd2]
        apply mod_sub_eq_zero B
        rw [mod_sub_add_sub, ← mod_neg_sub B db2 db1, hdeq, B.add_comm, mod_add_right_neg]
      · exact ⟨M.zero, B.zero, ZLoc2.zero, hG.2.1,
               by rw [mod_zero_smul, M.zero_add], by rw [mod_zero_smul, B.zero_add]⟩
      · intro m1 d1 m2 d2 ⟨a1, da1, r1, h1, hm1, hd1⟩ ⟨a2, da2, r2, h2, hm2, hd2⟩
        dsimp only at hm1 hd1 hm2 hd2
        refine ⟨M.add a1 a2, B.add da1 da2, z2Add r1 r2, hG.2.2.1 _ _ _ _ h1 h2, ?_, ?_⟩
        · dsimp only; rw [hm1, hm2, M.add_smul]
          rw [M.add_assoc, ← M.add_assoc (M.smul r1 x) a2, M.add_comm (M.smul r1 x) a2, M.add_assoc, ← M.add_assoc]
        · dsimp only; rw [hd1, hd2, B.add_smul]
          rw [B.add_assoc, ← B.add_assoc (B.smul r1 b0) da2, B.add_comm (B.smul r1 b0) da2, B.add_assoc, ← B.add_assoc]
      · intro s m d ⟨a1, da1, r, h, hm, hd⟩
        dsimp only at hm hd
        refine ⟨M.smul s a1, B.smul s da1, z2Mul s r, hG.2.2.2.1 s _ _ h, ?_, ?_⟩
        · dsimp only; rw [hm, M.smul_add, M.mul_smul]
        · dsimp only; rw [hd, B.smul_add, B.mul_smul]
      · intro y
        exact ⟨f.toFun y, φ.toFun y, ZLoc2.zero, hG.2.2.2.2 y,
               by rw [mod_zero_smul, mod_add_zero], by rw [mod_zero_smul, mod_add_zero]⟩
    have hsub : IsSubset G G' := fun ⟨m1, b1⟩ hmb =>
      ⟨m1, b1, ZLoc2.zero, hmb, by rw [mod_zero_smul, mod_add_zero], by rw [mod_zero_smul, mod_add_zero]⟩
    have hG'subG := hGmax G' hG' hsub
    have hxG' : G' (x, b0) := ⟨M.zero, B.zero, ZLoc2.one, hG.2.1,
      by dsimp only; rw [M.one_smul, M.zero_add], by dsimp only; rw [B.one_smul, B.zero_add]⟩
    exact hnot ⟨b0, hG'subG (x, b0) hxG'⟩
  refine ⟨{
    toFun := fun m => Classical.choose (hdom m)
    map_add := fun m1 m2 => hG.1 (M.add m1 m2) _ _ (Classical.choose_spec (hdom (M.add m1 m2)))
      (hG.2.2.1 _ _ _ _ (Classical.choose_spec (hdom m1)) (Classical.choose_spec (hdom m2)))
    map_smul := fun r m => hG.1 (M.smul r m) _ _ (Classical.choose_spec (hdom (M.smul r m)))
      (hG.2.2.2.1 r _ _ (Classical.choose_spec (hdom m)))
  }, fun x => hG.1 (f.toFun x) _ _ (Classical.choose_spec (hdom (f.toFun x))) (hG.2.2.2.2 x)⟩

/-- Largest 2-divisible submodule of a Z_{(2)}-module M (via infinite 2-divisibility chains). -/
def maxDivSub (M : ModData ZLoc2) : Submodule M where
  mem x := ∃ seq : Nat → M.M, seq 0 = x ∧ ∀ n, M.smul z2Two (seq (n + 1)) = seq n
  zero_mem := ⟨fun _ => M.zero, rfl, fun _ => mod_smul_zero M z2Two⟩
  add_mem := fun ⟨s1, h10, h1s⟩ ⟨s2, h20, h2s⟩ =>
    ⟨fun n => M.add (s1 n) (s2 n), by dsimp only; rw [h10, h20], fun n => by dsimp only; rw [M.smul_add, h1s n, h2s n]⟩
  neg_mem := fun ⟨s, h0, hs⟩ =>
    ⟨fun n => M.neg (s n), by dsimp only; rw [h0], fun n => by dsimp only; rw [mod_smul_neg, hs n]⟩
  smul_mem := fun r {_} ⟨s, h0, hs⟩ =>
    ⟨fun n => M.smul r (s n), by dsimp only; rw [h0], fun n => by dsimp only; rw [← M.mul_smul, ZLoc2_mul_comm z2Two r, M.mul_smul, hs n]⟩

theorem maxDivSub_isDiv2 (M : ModData ZLoc2) :
    ∀ x : (subMod (maxDivSub M)).M, ∃ y : (subMod (maxDivSub M)).M, (subMod (maxDivSub M)).smul z2Two y = x := by
  intro ⟨x, ⟨seq, h0, hs⟩⟩
  refine ⟨⟨seq 1, ⟨fun n => seq (n + 1), rfl, fun n => hs (n + 1)⟩⟩, ?_⟩
  apply Subtype.ext
  exact (hs 0).trans h0

theorem maxDivSub_isDirectSummand (M : ModData ZLoc2) : IsDirectSummand (maxDivSub M) :=
  divisibleZ2_isInjective (maxDivSub_isDiv2 M) (canonSES (maxDivSub M)) trivial (LinMap.id (subMod (maxDivSub M)))

/-- Torsion submodule of a Z_{(2)}-module M. -/
def torsionSub (M : ModData ZLoc2) : Submodule M where
  mem x := ∃ k : Nat, M.smul (z2Pow2 k) x = M.zero
  zero_mem := ⟨0, mod_smul_zero M _⟩
  add_mem := fun {x y} ⟨k1, h1⟩ ⟨k2, h2⟩ => ⟨k1 + k2, by
    rw [M.smul_add, ZLoc2_pow2_add]
    have ha : M.smul (ZLoc2.mul (z2Pow2 k1) (z2Pow2 k2)) x = M.zero := by
      rw [ZLoc2_mul_comm, M.mul_smul, h1, mod_smul_zero]
    have hb : M.smul (ZLoc2.mul (z2Pow2 k1) (z2Pow2 k2)) y = M.zero := by
      rw [M.mul_smul, h2, mod_smul_zero]
    rw [ha, hb, M.zero_add]⟩
  neg_mem := fun ⟨k, h⟩ => ⟨k, by rw [mod_smul_neg, h, mod_neg_zero]⟩
  smul_mem := fun r {_} ⟨k, h⟩ => ⟨k, by rw [← M.mul_smul, ZLoc2_mul_comm (z2Pow2 k) r, M.mul_smul, h, mod_smul_zero]⟩

/-- Cyclic submodule generated by z ∈ M. -/
def cyclicSub (M : ModData ZLoc2) (z : M.M) : Submodule M where
  mem x := ∃ r : Z2, x = M.smul r z
  zero_mem := ⟨ZLoc2.zero, (mod_zero_smul M z).symm⟩
  add_mem := fun ⟨r1, h1⟩ ⟨r2, h2⟩ => ⟨ZLoc2.add r1 r2, by rw [M.add_smul, ← h1, ← h2]⟩
  neg_mem := fun ⟨r, h⟩ => ⟨ZLoc2.neg r, by rw [mod_neg_smul, ← h]⟩
  smul_mem := fun s {_} ⟨r, h⟩ => ⟨ZLoc2.mul s r, by rw [M.mul_smul, ← h]⟩

/-- Helper: If 2^a • z = 0 and 2^(a-1) • z ≠ 0 (a ≥ 1), then r • z = 0 ↔ ∃ s, r = 2^a * s. -/
theorem cyclic_ann_iff {M : ModData ZLoc2} {a : Nat} (ha : a ≥ 1) {z : M.M}
    (h0 : M.smul (z2Pow2 a) z = M.zero) (hne : M.smul (z2Pow2 (a - 1)) z ≠ M.zero) (r : Z2) :
    M.smul r z = M.zero ↔ ∃ s : Z2, r = ZLoc2.mul (z2Pow2 a) s := by
  constructor
  · intro hrz
    cases Classical.em (r = ZLoc2.zero) with
    | inl hr0 =>
      refine ⟨ZLoc2.zero, ?_⟩
      rw [hr0]
      have h1 := mod_smul_zero (regMod ZLoc2) (z2Pow2 a)
      exact h1.symm
    | inr hrne =>
      have ⟨k, u, v, hru, _, hvu⟩ := z2_factor_pow2 r hrne
      have hvu' : ZLoc2.mul v u = ZLoc2.one := hvu
      have hkz : M.smul (z2Pow2 k) z = M.zero := by
        have hvr : ZLoc2.mul v r = z2Pow2 k := by
          calc ZLoc2.mul v r = ZLoc2.mul v (ZLoc2.mul (z2Pow2 k) u) := by rw [hru]
            _ = ZLoc2.mul (ZLoc2.mul v (z2Pow2 k)) u := (ZLoc2.mul_assoc v (z2Pow2 k) u).symm
            _ = ZLoc2.mul (ZLoc2.mul (z2Pow2 k) v) u := by rw [ZLoc2_mul_comm v (z2Pow2 k)]
            _ = ZLoc2.mul (z2Pow2 k) (ZLoc2.mul v u) := ZLoc2.mul_assoc (z2Pow2 k) v u
            _ = ZLoc2.mul (z2Pow2 k) ZLoc2.one := by rw [hvu']
            _ = z2Pow2 k := ZLoc2.mul_one (z2Pow2 k)
        calc M.smul (z2Pow2 k) z = M.smul (ZLoc2.mul v r) z := by rw [hvr]
          _ = M.smul v (M.smul r z) := M.mul_smul v r z
          _ = M.smul v M.zero := by rw [hrz]
          _ = M.zero := mod_smul_zero M v
      have hka : a ≤ k := by
        apply Classical.byContradiction
        intro hlt
        have hle : k ≤ a - 1 := by omega
        have ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        apply hne
        rw [hd, ZLoc2_pow2_add, ZLoc2_mul_comm, M.mul_smul, hkz, mod_smul_zero]
      have ⟨d, hd⟩ := Nat.exists_eq_add_of_le hka
      refine ⟨ZLoc2.mul (z2Pow2 d) u, ?_⟩
      calc r = ZLoc2.mul (z2Pow2 (a + d)) u := by rw [← hd]; exact hru
        _ = ZLoc2.mul (ZLoc2.mul (z2Pow2 a) (z2Pow2 d)) u := by rw [ZLoc2_pow2_add]
        _ = ZLoc2.mul (z2Pow2 a) (ZLoc2.mul (z2Pow2 d) u) := ZLoc2.mul_assoc ..
  · intro ⟨s, hs⟩
    rw [hs, ZLoc2_mul_comm, M.mul_smul, h0, mod_smul_zero]

/-- Two cyclic Z_{(2)}-modules of the same order 2^a (a ≥ 1) are isomorphic. -/
noncomputable def cyclicSub_equiv {M N : ModData ZLoc2} {a : Nat} (ha : a ≥ 1)
    {z1 : M.M} (h10 : M.smul (z2Pow2 a) z1 = M.zero) (h1ne : M.smul (z2Pow2 (a - 1)) z1 ≠ M.zero)
    {z2 : N.M} (h20 : N.smul (z2Pow2 a) z2 = N.zero) (h2ne : N.smul (z2Pow2 (a - 1)) z2 ≠ N.zero) :
    LinEquiv (subMod (cyclicSub M z1)) (subMod (cyclicSub N z2)) := by
  have h12 : ∀ r1 r2 : Z2, M.smul r1 z1 = M.smul r2 z1 → N.smul r1 z2 = N.smul r2 z2 := by
    intro r1 r2 heq
    have hdiff : M.smul (ZLoc2.add r1 (ZLoc2.neg r2)) z1 = M.zero := by
      rw [M.add_smul, mod_neg_smul, heq, mod_add_right_neg]
    have h2diff : N.smul (ZLoc2.add r1 (ZLoc2.neg r2)) z2 = N.zero :=
      (cyclic_ann_iff ha h20 h2ne _).mpr ((cyclic_ann_iff ha h10 h1ne _).mp hdiff)
    rw [N.add_smul, mod_neg_smul] at h2diff
    exact mod_sub_eq_zero N h2diff
  have h21 : ∀ r1 r2 : Z2, N.smul r1 z2 = N.smul r2 z2 → M.smul r1 z1 = M.smul r2 z1 := by
    intro r1 r2 heq
    have hdiff : N.smul (ZLoc2.add r1 (ZLoc2.neg r2)) z2 = N.zero := by
      rw [N.add_smul, mod_neg_smul, heq, mod_add_right_neg]
    have h1diff : M.smul (ZLoc2.add r1 (ZLoc2.neg r2)) z1 = M.zero :=
      (cyclic_ann_iff ha h10 h1ne _).mpr ((cyclic_ann_iff ha h20 h2ne _).mp hdiff)
    rw [M.add_smul, mod_neg_smul] at h1diff
    exact mod_sub_eq_zero M h1diff
  exact {
    toMap := {
      toFun := fun x => ⟨N.smul (Classical.choose x.property) z2, ⟨Classical.choose x.property, rfl⟩⟩
      map_add := fun x1 x2 => Subtype.ext (by
        have h12' : M.smul (Classical.choose ((subMod (cyclicSub M z1)).add x1 x2).property) z1 =
            M.smul (ZLoc2.add (Classical.choose x1.property) (Classical.choose x2.property)) z1 := by
          rw [M.add_smul, ← Classical.choose_spec x1.property, ← Classical.choose_spec x2.property]
          exact (Classical.choose_spec ((subMod (cyclicSub M z1)).add x1 x2).property).symm
        exact (h12 _ _ h12').trans (N.add_smul ..))
      map_smul := fun s x => Subtype.ext (by
        have hr' : M.smul (Classical.choose ((subMod (cyclicSub M z1)).smul s x).property) z1 =
            M.smul (ZLoc2.mul s (Classical.choose x.property)) z1 := by
          rw [M.mul_smul, ← Classical.choose_spec x.property]
          exact (Classical.choose_spec ((subMod (cyclicSub M z1)).smul s x).property).symm
        exact (h12 _ _ hr').trans (N.mul_smul ..))
    }
    invMap := {
      toFun := fun y => ⟨M.smul (Classical.choose y.property) z1, ⟨Classical.choose y.property, rfl⟩⟩
      map_add := fun y1 y2 => Subtype.ext (by
        have h12' : N.smul (Classical.choose ((subMod (cyclicSub N z2)).add y1 y2).property) z2 =
            N.smul (ZLoc2.add (Classical.choose y1.property) (Classical.choose y2.property)) z2 := by
          rw [N.add_smul, ← Classical.choose_spec y1.property, ← Classical.choose_spec y2.property]
          exact (Classical.choose_spec ((subMod (cyclicSub N z2)).add y1 y2).property).symm
        exact (h21 _ _ h12').trans (M.add_smul ..))
      map_smul := fun s y => Subtype.ext (by
        have hr' : N.smul (Classical.choose ((subMod (cyclicSub N z2)).smul s y).property) z2 =
            N.smul (ZLoc2.mul s (Classical.choose y.property)) z2 := by
          rw [N.mul_smul, ← Classical.choose_spec y.property]
          exact (Classical.choose_spec ((subMod (cyclicSub N z2)).smul s y).property).symm
        exact (h21 _ _ hr').trans (M.mul_smul ..))
    }
    left_inv := fun x => Subtype.ext (by
      have hspec : N.smul (Classical.choose (⟨Classical.choose x.property, rfl⟩ : (cyclicSub N z2).mem (N.smul (Classical.choose x.property) z2))) z2 =
          N.smul (Classical.choose x.property) z2 :=
        (Classical.choose_spec (⟨Classical.choose x.property, rfl⟩ : (cyclicSub N z2).mem (N.smul (Classical.choose x.property) z2))).symm
      exact (h21 _ _ hspec).trans (Classical.choose_spec x.property).symm)
    right_inv := fun y => Subtype.ext (by
      have hspec : M.smul (Classical.choose (⟨Classical.choose y.property, rfl⟩ : (cyclicSub M z1).mem (M.smul (Classical.choose y.property) z1))) z1 =
          M.smul (Classical.choose y.property) z1 :=
        (Classical.choose_spec (⟨Classical.choose y.property, rfl⟩ : (cyclicSub M z1).mem (M.smul (Classical.choose y.property) z1))).symm
      exact (h12 _ _ hspec).trans (Classical.choose_spec y.property).symm)
  }

/-- A cyclic submodule of order 2^a (a ≥ 1) whose generator lies in 2M cannot be a direct summand. -/
theorem cyclicSub_not_summand_of_two_div {M : ModData ZLoc2} {a : Nat} (ha : a ≥ 1) {z : M.M}
    (h0 : M.smul (z2Pow2 a) z = M.zero) (hne : M.smul (z2Pow2 (a - 1)) z ≠ M.zero)
    (h2div : ∃ w : M.M, M.smul z2Two w = z) :
    ¬ IsDirectSummand (cyclicSub M z) := by
  intro ⟨r, hr⟩
  have ⟨w, hw⟩ := h2div
  have ⟨s, hs⟩ := (r.toFun w).property
  have hz : z = M.smul z2Two (M.smul s z) := by
    have h1 : (r.toFun z).val = z := congrArg Subtype.val (hr ⟨z, ⟨ZLoc2.one, (M.one_smul z).symm⟩⟩)
    have h1' : (r.toFun (M.smul z2Two w)).val = z := (congrArg (fun t => (r.toFun t).val) hw).trans h1
    have h2 : (r.toFun (M.smul z2Two w)).val = M.smul z2Two (r.toFun w).val := congrArg Subtype.val (r.map_smul z2Two w)
    calc z = (r.toFun (M.smul z2Two w)).val := h1'.symm
      _ = M.smul z2Two (r.toFun w).val := h2
      _ = M.smul z2Two (M.smul s z) := by rw [hs]
  apply hne
  calc M.smul (z2Pow2 (a - 1)) z
      = M.smul (z2Pow2 (a - 1)) (M.smul z2Two (M.smul s z)) := by rw [← hz]
    _ = M.smul (ZLoc2.mul (z2Pow2 (a - 1)) z2Two) (M.smul s z) := (M.mul_smul ..).symm
    _ = M.smul (z2Pow2 a) (M.smul s z) := by
        rw [ZLoc2_mul_comm, ← ZLoc2_pow2_succ, show a - 1 + 1 = a by omega]
    _ = M.smul s (M.smul (z2Pow2 a) z) := by rw [← M.mul_smul, ZLoc2_mul_comm, M.mul_smul]
    _ = M.zero := by rw [h0, mod_smul_zero]

/-- Lemma 6.6: A cyclic submodule generated by z with y = 2^h • z of finite height h in T(L) is a direct summand. -/
theorem pure_cyclic_summand {L : ModData ZLoc2} {y z : L.M} {h : Nat}
    (hy_ne : y ≠ L.zero) (hy2 : L.smul z2Two y = L.zero)
    (hz : L.smul (z2Pow2 h) z = y)
    (hmax : ¬ ∃ w : L.M, (torsionSub L).mem w ∧ L.smul (z2Pow2 (h + 1)) w = y) :
    IsDirectSummand (cyclicSub L z) := by
  let a := h + 1
  have ha : a ≥ 1 := Nat.succ_pos h
  have hza : L.smul (z2Pow2 a) z = L.zero := by
    show L.smul (z2Pow2 (h + 1)) z = L.zero
    rw [ZLoc2_pow2_succ, L.mul_smul, hz, hy2]
  have hza1 : L.smul (z2Pow2 (a - 1)) z ≠ L.zero := by
    show L.smul (z2Pow2 h) z ≠ L.zero
    rw [hz]; exact hy_ne
  -- Quotient L / 2^a L is 2^a-bounded.
  let mulPowA : LinMap L L := {
    toFun := fun x => L.smul (z2Pow2 a) x
    map_add := fun x1 x2 => L.smul_add (z2Pow2 a) x1 x2
    map_smul := fun r x => by rw [← L.mul_smul, ZLoc2_mul_comm (z2Pow2 a) r, L.mul_smul]
  }
  let Lbar := QuotMod L (imSub mulPowA)
  have hLbar_bdd : ∀ q : Lbar.M, Lbar.smul (z2Pow2 a) q = Lbar.zero := fun q =>
    Quotient.inductionOn q fun x => by
      show (quotProj (imSub mulPowA)).toFun (L.smul (z2Pow2 a) x) = Lbar.zero
      exact (quotProj_eq_zero_iff (imSub mulPowA) _).mpr ⟨x, rfl⟩
  -- cyclicSub L z embeds injectively into Lbar!
  let incl : LinMap (subMod (cyclicSub L z)) Lbar := (quotProj (imSub mulPowA)).comp (subInc (cyclicSub L z))
  have hincl_inj : ∀ x1 x2, incl.toFun x1 = incl.toFun x2 → x1 = x2 := by
    intro x1 x2 heq
    apply Subtype.ext
    apply mod_sub_eq_zero L
    have h0 : (quotProj (imSub mulPowA)).toFun (L.add x1.val (L.neg x2.val)) = Lbar.zero := by
      rw [(quotProj (imSub mulPowA)).map_add, (quotProj (imSub mulPowA)).map_neg]
      exact (congrArg (fun t => Lbar.add t (Lbar.neg (incl.toFun x2))) heq).trans (mod_add_right_neg Lbar _)
    have ⟨w, hw⟩ := (quotProj_eq_zero_iff (imSub mulPowA) _).mp h0
    have ⟨r, hr⟩ := (cyclicSub L z).add_mem x1.property ((cyclicSub L z).neg_mem x2.property)
    show L.add x1.val (L.neg x2.val) = L.zero
    rw [hr]
    apply Classical.byContradiction
    intro hne_rz
    have hrne : r ≠ ZLoc2.zero := fun h0 => hne_rz (by rw [h0, mod_zero_smul])
    have ⟨k, u, v, hru, _, hvu⟩ := z2_factor_pow2 r hrne
    have hvu' : ZLoc2.mul v u = ZLoc2.one := hvu
    have hka : k < a := by
      apply Classical.byContradiction
      intro hge
      have ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hge)
      apply hne_rz
      have hru' : r = ZLoc2.mul (z2Pow2 (a + d)) u := by rw [← hd]; exact hru
      rw [hru', ZLoc2_pow2_add, ZLoc2.mul_assoc, ZLoc2_mul_comm (z2Pow2 a), L.mul_smul, hza, mod_smul_zero]
    -- Multiply L.smul r z = L.smul (z2Pow2 a) w by (z2Pow2 (h - k)) * v to reach y = 2^(h+1) • w'!
    have hmul_eq : L.smul (z2Pow2 (h - k)) (L.smul v (L.smul r z)) =
        L.smul (z2Pow2 (h - k)) (L.smul v (L.smul (z2Pow2 a) w)) := by
      rw [← hr, ← hw]
    have hlhs : L.smul (z2Pow2 (h - k)) (L.smul v (L.smul r z)) = y := by
      have hvr : ZLoc2.mul v r = z2Pow2 k := by
        calc ZLoc2.mul v r = ZLoc2.mul v (ZLoc2.mul (z2Pow2 k) u) := by rw [hru]
          _ = ZLoc2.mul (ZLoc2.mul v (z2Pow2 k)) u := (ZLoc2.mul_assoc v (z2Pow2 k) u).symm
          _ = ZLoc2.mul (ZLoc2.mul (z2Pow2 k) v) u := by rw [ZLoc2_mul_comm v (z2Pow2 k)]
          _ = ZLoc2.mul (z2Pow2 k) (ZLoc2.mul v u) := ZLoc2.mul_assoc (z2Pow2 k) v u
          _ = ZLoc2.mul (z2Pow2 k) ZLoc2.one := by rw [hvu']
          _ = z2Pow2 k := ZLoc2.mul_one (z2Pow2 k)
      calc L.smul (z2Pow2 (h - k)) (L.smul v (L.smul r z))
          = L.smul (z2Pow2 (h - k)) (L.smul (ZLoc2.mul v r) z) := by rw [L.mul_smul]
        _ = L.smul (z2Pow2 (h - k)) (L.smul (z2Pow2 k) z) := by rw [hvr]
        _ = L.smul (ZLoc2.mul (z2Pow2 (h - k)) (z2Pow2 k)) z := (L.mul_smul ..).symm
        _ = L.smul (z2Pow2 (h - k + k)) z := by rw [ZLoc2_pow2_add]
        _ = L.smul (z2Pow2 h) z := by rw [show h - k + k = h by omega]
        _ = y := hz
    have hrhs : L.smul (z2Pow2 (h - k)) (L.smul v (L.smul (z2Pow2 a) w)) =
        L.smul (z2Pow2 (h + 1)) (L.smul (z2Pow2 (h - k)) (L.smul v w)) := by
      calc L.smul (z2Pow2 (h - k)) (L.smul v (L.smul (z2Pow2 a) w))
          = L.smul (z2Pow2 (h - k)) (L.smul (ZLoc2.mul v (z2Pow2 a)) w) := by rw [L.mul_smul]
        _ = L.smul (z2Pow2 (h - k)) (L.smul (ZLoc2.mul (z2Pow2 a) v) w) := by rw [ZLoc2_mul_comm v (z2Pow2 a)]
        _ = L.smul (z2Pow2 (h - k)) (L.smul (z2Pow2 a) (L.smul v w)) := by rw [L.mul_smul]
        _ = L.smul (ZLoc2.mul (z2Pow2 (h - k)) (z2Pow2 a)) (L.smul v w) := (L.mul_smul ..).symm
        _ = L.smul (ZLoc2.mul (z2Pow2 a) (z2Pow2 (h - k))) (L.smul v w) := by rw [ZLoc2_mul_comm (z2Pow2 (h - k)) (z2Pow2 a)]
        _ = L.smul (z2Pow2 (h + 1)) (L.smul (z2Pow2 (h - k)) (L.smul v w)) := L.mul_smul ..
    have hy_eq : L.smul (z2Pow2 (h + 1)) (L.smul (z2Pow2 (h - k)) (L.smul v w)) = y :=
      hrhs.symm.trans (hmul_eq.symm.trans hlhs)
    have htor : (torsionSub L).mem (L.smul (z2Pow2 (h - k)) (L.smul v w)) := by
      refine ⟨h + 2, ?_⟩
      rw [ZLoc2_pow2_succ, L.mul_smul, hy_eq, hy2]
    exact hmax ⟨_, htor, hy_eq⟩
  -- cyclicSub L z is homogeneous of order 2^a!
  have hCz_hom : ∀ b : (subMod (cyclicSub L z)).M,
      (subMod (cyclicSub L z)).smul z2Two b = (subMod (cyclicSub L z)).zero →
      ∃ c : (subMod (cyclicSub L z)).M, (subMod (cyclicSub L z)).smul (z2Pow2 (a - 1)) c = b := by
    intro ⟨x, ⟨r, hr⟩⟩ h2b
    have h2rz : L.smul (ZLoc2.mul z2Two r) z = L.zero := by
      rw [L.mul_smul, ← hr]
      exact congrArg Subtype.val h2b
    have ⟨s, hs⟩ := (cyclic_ann_iff ha hza hza1 (ZLoc2.mul z2Two r)).mp h2rz
    have hrs : r = ZLoc2.mul (z2Pow2 (a - 1)) s := by
      apply z2_pow2_mul_cancel 1
      show ZLoc2.mul z2Two r = ZLoc2.mul z2Two (ZLoc2.mul (z2Pow2 (a - 1)) s)
      rw [hs, ← ZLoc2.mul_assoc, ← ZLoc2_pow2_succ, show a - 1 + 1 = a by omega]
    refine ⟨⟨L.smul s z, ⟨s, rfl⟩⟩, Subtype.ext ?_⟩
    show L.smul (z2Pow2 (a - 1)) (L.smul s z) = x
    rw [← L.mul_smul, ← hrs, ← hr]
  have ⟨ψ, hψ⟩ := homog_bounded_extends a hCz_hom hLbar_bdd incl hincl_inj (LinMap.id (subMod (cyclicSub L z)))
  exact ⟨ψ.comp (quotProj (imSub mulPowA)), hψ⟩

/-- Lemma 6.7: Every nonzero reduced Z_{(2)}-module with torsion has a cyclic direct summand of order 2^a (a ≥ 1). -/
theorem reduced_has_cyclic_summand {L : ModData ZLoc2}
    (hred : ∀ x : L.M, (maxDivSub L).mem x → x = L.zero)
    (htor : ∃ x : L.M, x ≠ L.zero ∧ (torsionSub L).mem x) :
    ∃ (a : Nat) (z : L.M), a ≥ 1 ∧ L.smul (z2Pow2 a) z = L.zero ∧
      L.smul (z2Pow2 (a - 1)) z ≠ L.zero ∧ IsDirectSummand (cyclicSub L z) := by
  -- If every y ∈ T(L)[2] had infinite height in T(L), then T(L) would be 2-divisible, contradicting hred!
  have hex_fin : ∃ y : L.M, y ≠ L.zero ∧ L.smul z2Two y = L.zero ∧
      ∃ n : Nat, ¬ ∃ w : L.M, (torsionSub L).mem w ∧ L.smul (z2Pow2 n) w = y := by
    apply Classical.byContradiction
    intro hall
    have hall2 : ∀ y : L.M, L.smul z2Two y = L.zero → ∀ n : Nat, ∃ w : L.M, (torsionSub L).mem w ∧ L.smul (z2Pow2 n) w = y := by
      intro y hy2 n
      cases Classical.em (y = L.zero) with
      | inl hy0 => exact ⟨L.zero, (torsionSub L).zero_mem, by rw [hy0, mod_smul_zero]⟩
      | inr hyne =>
        apply Classical.byContradiction
        intro hno
        exact hall ⟨y, hyne, hy2, n, hno⟩
    -- By induction on k, every x with 2^k • x = 0 lies in 2^n • T(L) for all n!
    have hallk : ∀ k : Nat, ∀ x : L.M, L.smul (z2Pow2 k) x = L.zero →
        ∀ n : Nat, ∃ w : L.M, (torsionSub L).mem w ∧ L.smul (z2Pow2 n) w = x := by
      intro k
      induction k with
      | zero =>
        intro x hx n
        rw [z2Pow2_zero, L.one_smul] at hx
        exact ⟨L.zero, (torsionSub L).zero_mem, by rw [hx, mod_smul_zero]⟩
      | succ k ih =>
        intro x hx n
        have h2x : L.smul (z2Pow2 k) (L.smul z2Two x) = L.zero := by
          rw [← L.mul_smul, ZLoc2_mul_comm (z2Pow2 k) z2Two, ← ZLoc2_pow2_succ]; exact hx
        have ⟨w1, hw1_tor, hw1_eq⟩ := ih (L.smul z2Two x) h2x (n + 1)
        have hdiff2 : L.smul z2Two (L.add x (L.neg (L.smul (z2Pow2 n) w1))) = L.zero := by
          rw [L.smul_add, mod_smul_neg, ← L.mul_smul, ← ZLoc2_pow2_succ, hw1_eq, mod_add_right_neg]
        have ⟨w2, hw2_tor, hw2_eq⟩ := hall2 _ hdiff2 n
        refine ⟨L.add w1 w2, (torsionSub L).add_mem hw1_tor hw2_tor, ?_⟩
        rw [L.smul_add, hw2_eq, L.add_comm (L.smul (z2Pow2 n) w1), L.add_assoc, L.add_left_neg, mod_add_zero]
    -- Thus T(L) is 2-divisible, so every x ∈ T(L) lies in maxDivSub L, contradicting htor + hred!
    have ⟨x0, hx0_ne, ⟨k0, hk0⟩⟩ := htor
    have hdivT : ∀ x : L.M, (torsionSub L).mem x → ∃ w : L.M, (torsionSub L).mem w ∧ L.smul z2Two w = x := by
      intro x ⟨k, hk⟩
      have ⟨w, hw_tor, hw_eq⟩ := hallk k x hk 1
      exact ⟨w, hw_tor, hw_eq⟩
    let stepT : { x : L.M // (torsionSub L).mem x } → { x : L.M // (torsionSub L).mem x } :=
      fun x => ⟨Classical.choose (hdivT x.val x.property), (Classical.choose_spec (hdivT x.val x.property)).1⟩
    let seq : Nat → { x : L.M // (torsionSub L).mem x } :=
      Nat.rec ⟨x0, ⟨k0, hk0⟩⟩ (fun _ prev => stepT prev)
    have hx0_div : (maxDivSub L).mem x0 :=
      ⟨fun n => (seq n).val, rfl, fun n => (Classical.choose_spec (hdivT (seq n).val (seq n).property)).2⟩
    exact hx0_ne (hred x0 hx0_div)
  have ⟨y, hy_ne, hy2, hex_n⟩ := hex_fin
  have ⟨n, hn_no, hn_min⟩ := exists_least_nat (fun n => ¬ ∃ w : L.M, (torsionSub L).mem w ∧ L.smul (z2Pow2 n) w = y) hex_n
  have hn_pos : n ≥ 1 := by
    apply Classical.byContradiction
    intro h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn_no
    exact hn_no ⟨y, ⟨1, hy2⟩, L.one_smul y⟩
  have hprev : ∃ z : L.M, (torsionSub L).mem z ∧ L.smul (z2Pow2 (n - 1)) z = y :=
    Classical.byContradiction (hn_min (n - 1) (by omega))
  have ⟨z, _, hz⟩ := hprev
  have hn_eq : (n - 1) + 1 = n := by omega
  have hmax : ¬ ∃ w : L.M, (torsionSub L).mem w ∧ L.smul (z2Pow2 ((n - 1) + 1)) w = y := by
    rw [hn_eq]; exact hn_no
  refine ⟨n, z, hn_pos, ?_, ?_, ?_⟩
  · rw [← hn_eq, ZLoc2_pow2_succ, L.mul_smul, hz, hy2]
  · rw [hz]; exact hy_ne
  · exact pure_cyclic_summand hy_ne hy2 hz hmax

/-- Lemma 6.8: Every reduced P_Q-direct-injective Z_{(2)}-module is either 0 or homogeneous 2^a-bounded. -/
theorem reduced_pDirectInjective_structure {L : ModData ZLoc2}
    (hred : ∀ x : L.M, (maxDivSub L).mem x → x = L.zero)
    (hL : IsPDirectInjective P_Q L) :
    (∀ x : L.M, x = L.zero) ∨
    ∃ (a : Nat) (z : L.M), a ≥ 1 ∧ L.smul (z2Pow2 a) z = L.zero ∧ L.smul (z2Pow2 (a - 1)) z ≠ L.zero ∧
      IsDirectSummand (cyclicSub L z) ∧
      (∀ x : L.M, L.smul (z2Pow2 a) x = L.zero) ∧
      (∀ x : L.M, L.smul z2Two x = L.zero → ∃ y : L.M, L.smul (z2Pow2 (a - 1)) y = x) := by
  cases Classical.em (∃ x : L.M, x ≠ L.zero ∧ (torsionSub L).mem x) with
  | inr hnotor =>
    left
    have htf : ∀ x : L.M, L.smul z2Two x = L.zero → x = L.zero := by
      intro x hx2
      apply Classical.byContradiction
      intro hne
      exact hnotor ⟨x, hne, ⟨1, hx2⟩⟩
    have hdiv := torsionFree_pDirectInjective_divisible htf hL
    intro x
    let seq : Nat → L.M := Nat.rec x (fun _ prev => Classical.choose (hdiv prev))
    exact hred x ⟨seq, rfl, fun n => Classical.choose_spec (hdiv (seq n))⟩
  | inl htor =>
    right
    have ⟨a, z, ha, hza, hza1, hCz_sum⟩ := reduced_has_cyclic_summand hred htor
    -- Step 1: 2^a annihilates all of T(L)!
    have hT_bdd : ∀ x : L.M, (torsionSub L).mem x → L.smul (z2Pow2 a) x = L.zero := by
      intro x ⟨k, hk⟩
      -- By descending induction / least k: if 2^a • x ≠ 0, find w with 2^a • w ≠ 0 and 2^(a+1) • w = 0.
      apply Classical.byContradiction
      intro hne_a
      have hex_m : ∃ m : Nat, L.smul (z2Pow2 m) x = L.zero := ⟨k, hk⟩
      have ⟨m, hm0, hm_min⟩ := exists_least_nat (fun m => L.smul (z2Pow2 m) x = L.zero) hex_m
      have hma : a + 1 ≤ m := by
        apply Classical.byContradiction
        intro hlt
        have hle : m ≤ a := by omega
        have ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        exact hne_a (by rw [hd, ZLoc2_pow2_add, ZLoc2_mul_comm, L.mul_smul, hm0, mod_smul_zero])
      let w := L.smul (z2Pow2 (m - (a + 1))) x
      let z' := L.smul z2Two w
      have hz'a : L.smul (z2Pow2 a) z' = L.zero := by
        show L.smul (z2Pow2 a) (L.smul z2Two (L.smul (z2Pow2 (m - (a + 1))) x)) = L.zero
        rw [← L.mul_smul, ZLoc2_mul_comm (z2Pow2 a) z2Two, ← ZLoc2_pow2_succ, ← L.mul_smul,
            ← ZLoc2_pow2_add, show a + 1 + (m - (a + 1)) = m by omega, hm0]
      have hz'a1 : L.smul (z2Pow2 (a - 1)) z' ≠ L.zero := by
        show L.smul (z2Pow2 (a - 1)) (L.smul z2Two (L.smul (z2Pow2 (m - (a + 1))) x)) ≠ L.zero
        rw [← L.mul_smul, ZLoc2_mul_comm (z2Pow2 (a - 1)) z2Two, ← ZLoc2_pow2_succ,
            show a - 1 + 1 = a by omega, ← L.mul_smul, ← ZLoc2_pow2_add,
            show a + (m - (a + 1)) = m - 1 by omega]
        exact hm_min (m - 1) (by omega)
      have hCz'_P : P_Q.mem (canonSES (cyclicSub L z')) :=
        bounded_isPQSubmodule (cyclicSub L z') a (fun _ ⟨r, hr⟩ => by
          rw [hr, ← L.mul_smul, ZLoc2_mul_comm (z2Pow2 a) r, L.mul_smul, hz'a, mod_smul_zero])
      have hCz'_sum : IsDirectSummand (cyclicSub L z') :=
        hL (cyclicSub L z') hCz'_P ⟨cyclicSub L z, hCz_sum, ⟨cyclicSub_equiv ha hz'a hz'a1 hza hza1⟩⟩
      exact cyclicSub_not_summand_of_two_div ha hz'a hz'a1 ⟨w, rfl⟩ hCz'_sum
    -- Step 2: Every y ∈ T(L)[2] lies in 2^(a-1) • T(L)!
    have hT_hom : ∀ y : L.M, L.smul z2Two y = L.zero → ∃ w : L.M, (torsionSub L).mem w ∧ L.smul (z2Pow2 (a - 1)) w = y := by
      intro y hy2
      cases Classical.em (y = L.zero) with
      | inl hy0 => exact ⟨L.zero, (torsionSub L).zero_mem, by rw [hy0, mod_smul_zero]⟩
      | inr hyne =>
        apply Classical.byContradiction
        intro hno
        have hex_n : ∃ n : Nat, ¬ ∃ w : L.M, (torsionSub L).mem w ∧ L.smul (z2Pow2 n) w = y := ⟨a - 1, hno⟩
        have ⟨b, hb_no, hb_min⟩ := exists_least_nat (fun n => ¬ ∃ w : L.M, (torsionSub L).mem w ∧ L.smul (z2Pow2 n) w = y) hex_n
        have hb_pos : b ≥ 1 := by
          apply Classical.byContradiction
          intro h0
          have hb0 : b = 0 := by omega
          rw [hb0] at hb_no
          exact hb_no ⟨y, ⟨1, hy2⟩, L.one_smul y⟩
        have hb_lt : b < a := by
          apply Classical.byContradiction
          intro hge
          have hba1 : b ≤ a - 1 := Classical.byContradiction fun hgt => hb_min (a - 1) (by omega) hno
          omega
        have ⟨zb, _, hzb⟩ : ∃ zb : L.M, (torsionSub L).mem zb ∧ L.smul (z2Pow2 (b - 1)) zb = y :=
          Classical.byContradiction (hb_min (b - 1) (by omega))
        have hb_eq : (b - 1) + 1 = b := by omega
        have hCzb_sum : IsDirectSummand (cyclicSub L zb) :=
          pure_cyclic_summand hyne hy2 hzb (by rw [hb_eq]; exact hb_no)
        have hzb_b : L.smul (z2Pow2 b) zb = L.zero := by
          rw [← hb_eq, ZLoc2_pow2_succ, L.mul_smul, hzb, hy2]
        have hzb_b1 : L.smul (z2Pow2 (b - 1)) zb ≠ L.zero := by rw [hzb]; exact hyne
        -- Now z' := 2^(a - b) • z has order 2^b and lies in 2L!
        let z' := L.smul (z2Pow2 (a - b)) z
        have hz'b : L.smul (z2Pow2 b) z' = L.zero := by
          show L.smul (z2Pow2 b) (L.smul (z2Pow2 (a - b)) z) = L.zero
          rw [← L.mul_smul, ← ZLoc2_pow2_add, show b + (a - b) = a by omega, hza]
        have hz'b1 : L.smul (z2Pow2 (b - 1)) z' ≠ L.zero := by
          show L.smul (z2Pow2 (b - 1)) (L.smul (z2Pow2 (a - b)) z) ≠ L.zero
          rw [← L.mul_smul, ← ZLoc2_pow2_add, show b - 1 + (a - b) = a - 1 by omega]
          exact hza1
        have hCz'_P : P_Q.mem (canonSES (cyclicSub L z')) :=
          bounded_isPQSubmodule (cyclicSub L z') b (fun _ ⟨r, hr⟩ => by
            rw [hr, ← L.mul_smul, ZLoc2_mul_comm (z2Pow2 b) r, L.mul_smul, hz'b, mod_smul_zero])
        have hCz'_sum : IsDirectSummand (cyclicSub L z') :=
          hL (cyclicSub L z') hCz'_P ⟨cyclicSub L zb, hCzb_sum, ⟨cyclicSub_equiv hb_pos hz'b hz'b1 hzb_b hzb_b1⟩⟩
        have h2div : ∃ w : L.M, L.smul z2Two w = z' := by
          refine ⟨L.smul (z2Pow2 (a - b - 1)) z, ?_⟩
          rw [← L.mul_smul, ← ZLoc2_pow2_succ, show a - b - 1 + 1 = a - b by omega]
        exact cyclicSub_not_summand_of_two_div hb_pos hz'b hz'b1 h2div hCz'_sum
    -- Step 3: T(L) embeds into L / 2^a L and splits by homog_bounded_extends!
    let mulPowA : LinMap L L := {
      toFun := fun x => L.smul (z2Pow2 a) x
      map_add := fun x1 x2 => L.smul_add (z2Pow2 a) x1 x2
      map_smul := fun r x => by rw [← L.mul_smul, ZLoc2_mul_comm (z2Pow2 a) r, L.mul_smul]
    }
    let Lbar := QuotMod L (imSub mulPowA)
    have hLbar_bdd : ∀ q : Lbar.M, Lbar.smul (z2Pow2 a) q = Lbar.zero := fun q =>
      Quotient.inductionOn q fun x => (quotProj_eq_zero_iff (imSub mulPowA) _).mpr ⟨x, rfl⟩
    let inclT : LinMap (subMod (torsionSub L)) Lbar := (quotProj (imSub mulPowA)).comp (subInc (torsionSub L))
    have hinclT_inj : ∀ x1 x2, inclT.toFun x1 = inclT.toFun x2 → x1 = x2 := by
      intro x1 x2 heq
      apply Subtype.ext; apply mod_sub_eq_zero L
      have h0 : (quotProj (imSub mulPowA)).toFun (L.add x1.val (L.neg x2.val)) = Lbar.zero := by
        rw [(quotProj (imSub mulPowA)).map_add, (quotProj (imSub mulPowA)).map_neg]
        exact (congrArg (fun t => Lbar.add t (Lbar.neg (inclT.toFun x2))) heq).trans (mod_add_right_neg Lbar _)
      have ⟨w, hw⟩ := (quotProj_eq_zero_iff (imSub mulPowA) _).mp h0
      have hdiff_tor : (torsionSub L).mem (L.add x1.val (L.neg x2.val)) :=
        (torsionSub L).add_mem x1.property ((torsionSub L).neg_mem x2.property)
      have ⟨k, hk⟩ := hdiff_tor
      have hw_tor : (torsionSub L).mem w := ⟨k + a, by
        rw [ZLoc2_pow2_add, L.mul_smul]
        show L.smul (z2Pow2 k) (mulPowA.toFun w) = L.zero
        rw [hw, hk]⟩
      have hwa : L.smul (z2Pow2 a) w = L.zero := hT_bdd w hw_tor
      exact hw.symm.trans hwa
    have hT_sub_hom : ∀ b : (subMod (torsionSub L)).M,
        (subMod (torsionSub L)).smul z2Two b = (subMod (torsionSub L)).zero →
        ∃ c : (subMod (torsionSub L)).M, (subMod (torsionSub L)).smul (z2Pow2 (a - 1)) c = b := by
      intro ⟨x, _⟩ hx2
      have ⟨w, hw_tor, hw_eq⟩ := hT_hom x (congrArg Subtype.val hx2)
      exact ⟨⟨w, hw_tor⟩, Subtype.ext hw_eq⟩
    have ⟨ψT, hψT⟩ := homog_bounded_extends a hT_sub_hom hLbar_bdd inclT hinclT_inj (LinMap.id (subMod (torsionSub L)))
    let rT : LinMap L (subMod (torsionSub L)) := ψT.comp (quotProj (imSub mulPowA))
    have hrT : ∀ t : (subMod (torsionSub L)).M, rT.toFun t.val = t := hψT
    -- Complement L' = kerSub rT is a direct summand of L, torsion-free, reduced, and P_Q-direct-injective → L' = 0!
    let L' : Submodule L := kerSub rT
    have hL'_sum : IsDirectSummand L' := by
      refine ⟨{
        toFun := fun x => ⟨L.add x (L.neg (rT.toFun x).val), by
          show rT.toFun (L.add x (L.neg (rT.toFun x).val)) = (subMod (torsionSub L)).zero
          rw [rT.map_add, rT.map_neg, hrT (rT.toFun x), mod_add_right_neg]⟩
        map_add := fun x1 x2 => Subtype.ext (by
          show L.add (L.add x1 x2) (L.neg (rT.toFun (L.add x1 x2)).val) =
               L.add (L.add x1 (L.neg (rT.toFun x1).val)) (L.add x2 (L.neg (rT.toFun x2).val))
          rw [rT.map_add]; exact mod_sub_add_sub L x1 (rT.toFun x1).val x2 (rT.toFun x2).val)
        map_smul := fun r x => Subtype.ext (by
          show L.add (L.smul r x) (L.neg (rT.toFun (L.smul r x)).val) =
               L.smul r (L.add x (L.neg (rT.toFun x).val))
          rw [rT.map_smul, L.smul_add, mod_smul_neg]; rfl)
      }, fun x => Subtype.ext (by
        have hx0 : rT.toFun x.val = (subMod (torsionSub L)).zero := x.property
        show L.add x.val (L.neg (rT.toFun x.val).val) = x.val
        rw [hx0]; show L.add x.val (L.neg L.zero) = x.val
        rw [mod_neg_zero, mod_add_zero])⟩
    have hL'_pdi : IsPDirectInjective P_Q (subMod L') := pDirectInjective_of_summand hL L' hL'_sum
    have hL'_tf : ∀ x : (subMod L').M, (subMod L').smul z2Two x = (subMod L').zero → x = (subMod L').zero := by
      intro x hx2
      have htor_x : (torsionSub L).mem x.val := ⟨1, congrArg Subtype.val hx2⟩
      have hr_x : rT.toFun x.val = ⟨x.val, htor_x⟩ := hrT ⟨x.val, htor_x⟩
      have hx0 : rT.toFun x.val = (subMod (torsionSub L)).zero := x.property
      apply Subtype.ext
      exact congrArg (fun t : (subMod (torsionSub L)).M => t.val) (hr_x.symm.trans hx0)
    have hL'_div := torsionFree_pDirectInjective_divisible hL'_tf hL'_pdi
    have hL_eq_T : ∀ x : L.M, (torsionSub L).mem x := by
      intro x
      let y : (subMod L').M := ⟨L.add x (L.neg (rT.toFun x).val), by
        show rT.toFun (L.add x (L.neg (rT.toFun x).val)) = (subMod (torsionSub L)).zero
        rw [rT.map_add, rT.map_neg, hrT (rT.toFun x), mod_add_right_neg]⟩
      let seq : Nat → (subMod L').M := Nat.rec y (fun _ prev => Classical.choose (hL'_div prev))
      have hy0 : y.val = L.zero := hred y.val ⟨fun n => (seq n).val, rfl, fun n => congrArg Subtype.val (Classical.choose_spec (hL'_div (seq n)))⟩
      have hxeq : x = (rT.toFun x).val := mod_sub_eq_zero L hy0
      rw [hxeq]; exact (rT.toFun x).property
    refine ⟨a, z, ha, hza, hza1, hCz_sum, fun x => hT_bdd x (hL_eq_T x), ?_⟩
    intro x hx2
    have ⟨w, _, hw⟩ := hT_hom x hx2
    exact ⟨w, hw⟩

/-- Theorem 4(c): Every P_Q-direct-injective Z_{(2)}-module is C2! -/
theorem P_Q_c2_holds : ∀ M : ModData ZLoc2, IsPDirectInjective P_Q M → IsC2 M := by
  intro M hM
  -- Decompose M = D ⊕ L where D = maxDivSub M and L = kerSub rD is reduced.
  let D := maxDivSub M
  have ⟨rD, hrD⟩ := maxDivSub_isDirectSummand M
  let L := kerSub rD
  let rL : LinMap M (subMod L) := {
    toFun := fun m => ⟨M.add m (M.neg (rD.toFun m).val), by
      show rD.toFun (M.add m (M.neg (rD.toFun m).val)) = (subMod D).zero
      have hrm : rD.toFun (rD.toFun m).val = rD.toFun m := hrD (rD.toFun m)
      rw [rD.map_add, rD.map_neg, hrm, mod_add_right_neg]⟩
    map_add := fun m1 m2 => Subtype.ext (by
      show M.add (M.add m1 m2) (M.neg (rD.toFun (M.add m1 m2)).val) =
           M.add (M.add m1 (M.neg (rD.toFun m1).val)) (M.add m2 (M.neg (rD.toFun m2).val))
      rw [rD.map_add]; exact mod_sub_add_sub M m1 (rD.toFun m1).val m2 (rD.toFun m2).val)
    map_smul := fun r m => Subtype.ext (by
      show M.add (M.smul r m) (M.neg (rD.toFun (M.smul r m)).val) =
           M.smul r (M.add m (M.neg (rD.toFun m).val))
      rw [rD.map_smul, M.smul_add, mod_smul_neg]; rfl)
  }
  have hrL : ∀ x : (subMod L).M, rL.toFun x.val = x := fun x => Subtype.ext (by
    have hx0 : rD.toFun x.val = (subMod D).zero := x.property
    show M.add x.val (M.neg (rD.toFun x.val).val) = x.val
    rw [hx0]; show M.add x.val (M.neg M.zero) = x.val
    rw [mod_neg_zero, mod_add_zero])
  have hL_sum : IsDirectSummand L := ⟨rL, hrL⟩
  have hL_red : ∀ x : (subMod L).M, (maxDivSub (subMod L)).mem x → x = (subMod L).zero := by
    intro x ⟨seq, h0, hs⟩
    have hxD : D.mem x.val := ⟨fun n => (seq n).val, congrArg Subtype.val h0, fun n => congrArg Subtype.val (hs n)⟩
    have hr1 : rD.toFun x.val = ⟨x.val, hxD⟩ := hrD ⟨x.val, hxD⟩
    have hr0 : rD.toFun x.val = (subMod D).zero := x.property
    exact Subtype.ext (congrArg (fun t : (subMod D).M => t.val) (hr1.symm.trans hr0))
  have hL_pdi : IsPDirectInjective P_Q (subMod L) := pDirectInjective_of_summand hM L hL_sum
  cases reduced_pDirectInjective_structure hL_red hL_pdi with
  | inl hL0 =>
    -- L = 0, so M = D is 2-divisible, hence injective, hence C2!
    have hM_div : ∀ m : M.M, ∃ y : M.M, M.smul z2Two y = m := by
      intro m
      have hLm : (rL.toFun m).val = M.zero := congrArg Subtype.val (hL0 (rL.toFun m))
      have hm_eq : m = (rD.toFun m).val := mod_sub_eq_zero M hLm
      have ⟨y, hy⟩ := maxDivSub_isDiv2 M (rD.toFun m)
      exact ⟨y.val, (congrArg Subtype.val hy).trans hm_eq.symm⟩
    intro N hK
    exact pInjective_isPDirectInjective (allProperClass ZLoc2) (divisibleZ2_isInjective hM_div) N trivial hK
  | inr hLstruct =>
    have ⟨a, z, ha, hza, hza1, ⟨rz, hrz⟩, hL_bdd, hL_hom⟩ := hLstruct
    -- Push cyclicSub (subMod L) z into M as cyclicSub M z.val (a direct summand of M!).
    have hzaM : M.smul (z2Pow2 a) z.val = M.zero := congrArg Subtype.val hza
    have hza1M : M.smul (z2Pow2 (a - 1)) z.val ≠ M.zero := fun h => hza1 (Subtype.ext h)
    have hCzM_sum : IsDirectSummand (cyclicSub M z.val) := by
      refine ⟨{
        toFun := fun m => ⟨(rz.toFun (rL.toFun m)).val.val, by
          have ⟨r, hr⟩ := (rz.toFun (rL.toFun m)).property
          exact ⟨r, congrArg Subtype.val hr⟩⟩
        map_add := fun m1 m2 => Subtype.ext (by
          show (rz.toFun (rL.toFun (M.add m1 m2))).val.val =
               M.add (rz.toFun (rL.toFun m1)).val.val (rz.toFun (rL.toFun m2)).val.val
          rw [rL.map_add, rz.map_add]; rfl)
        map_smul := fun r m => Subtype.ext (by
          show (rz.toFun (rL.toFun (M.smul r m))).val.val =
               M.smul r (rz.toFun (rL.toFun m)).val.val
          rw [rL.map_smul, rz.map_smul]; rfl)
      }, fun x => Subtype.ext (by
        have ⟨r, hr⟩ := x.property
        show (rz.toFun (rL.toFun x.val)).val.val = x.val
        have hxL : L.mem x.val := by rw [hr]; exact L.smul_mem r z.property
        have h1 : rL.toFun x.val = ⟨x.val, hxL⟩ := hrL ⟨x.val, hxL⟩
        rw [h1]
        have hxC : (cyclicSub (subMod L) z).mem ⟨x.val, hxL⟩ := ⟨r, Subtype.ext hr⟩
        exact congrArg (fun t => t.val.val) (hrz ⟨⟨x.val, hxL⟩, hxC⟩))⟩
    -- Step A: D is torsion-free!
    have hD_tf : ∀ d : (subMod D).M, (subMod D).smul z2Two d = (subMod D).zero → d = (subMod D).zero := by
      intro d hd2
      apply Classical.byContradiction
      intro hdne
      have ⟨w, hw⟩ := pow2_div_of_two_div (maxDivSub_isDiv2 M) (a - 1) d
      have ⟨w', hw'⟩ := maxDivSub_isDiv2 M w
      have hwa : M.smul (z2Pow2 a) w.val = M.zero := by
        have h1 : (subMod D).smul (z2Pow2 a) w = (subMod D).zero := by
          rw [show a = (a - 1) + 1 by omega, ZLoc2_pow2_succ, (subMod D).mul_smul, hw, hd2]
        exact congrArg Subtype.val h1
      have hwa1 : M.smul (z2Pow2 (a - 1)) w.val ≠ M.zero := by
        intro h0
        apply hdne
        apply Subtype.ext
        exact (congrArg Subtype.val hw).symm.trans h0
      have hCw_P : P_Q.mem (canonSES (cyclicSub M w.val)) :=
        bounded_isPQSubmodule (cyclicSub M w.val) a (fun _ ⟨r, hr⟩ => by
          rw [hr, ← M.mul_smul, ZLoc2_mul_comm (z2Pow2 a) r, M.mul_smul, hwa, mod_smul_zero])
      have hCw_sum : IsDirectSummand (cyclicSub M w.val) :=
        hM (cyclicSub M w.val) hCw_P ⟨cyclicSub M z.val, hCzM_sum, ⟨cyclicSub_equiv ha hwa hwa1 hzaM hza1M⟩⟩
      exact cyclicSub_not_summand_of_two_div ha hwa hwa1 ⟨w'.val, congrArg Subtype.val hw'⟩ hCw_sum
    have hD_notor : ∀ d : (subMod D).M, ∀ k : Nat, (subMod D).smul (z2Pow2 k) d = (subMod D).zero → d = (subMod D).zero := by
      intro d k
      induction k with
      | zero => intro h; rw [z2Pow2_zero, (subMod D).one_smul] at h; exact h
      | succ k ih =>
        intro h
        rw [ZLoc2_pow2_succ, (subMod D).mul_smul] at h
        exact ih (hD_tf _ h)
    -- Step B: Now prove M is C2!
    intro N ⟨K, ⟨rK, hrK⟩, ⟨eNK⟩⟩
    -- For every x ∈ K, rD(x) ∈ D ∩ K and rL(x) ∈ L ∩ K!
    -- Indeed, 2^a • x = 2^a • rD(x) ∈ D, and since D is divisible, x = d + l with d ∈ maxDivSub(K), l ∈ torsionSub(K).
    have hK_split : ∀ k : (subMod K).M, ∃ (dk tk : (subMod K).M),
        (maxDivSub (subMod K)).mem dk ∧ (torsionSub (subMod K)).mem tk ∧ k = (subMod K).add dk tk := by
      intro k
      -- Since rD(k.val) ∈ D is 2-divisible, build a 2-divisibility chain in M starting at rD(k.val),
      -- and apply rK to project it into K! Wait: for any d ∈ D, rK(d) might not equal d unless d ∈ K!
      -- Show rD(k.val) ∈ K!
      -- Since 2^a • rL(k.val) = 0, we have 2^a • k.val = 2^a • rD(k.val).
      -- Pick d' ∈ D with 2^a • d' = rD(k.val). Then 2^a • (rK(d') - d') ... wait:
      -- rK(2^a • d') = rK(rD(k.val)), and 2^a • rK(d') = rK(2^a • d')!
      -- Even simpler: 2^a • k ∈ K, and 2^a • k.val = 2^a • (rD k.val).val ∈ D!
      -- Since 2^a : D → D is bijective (D is 2-divisible and torsion-free!),
      -- for ANY d ∈ D with 2^a • d ∈ K, is d ∈ K?!
      -- YES!! Look at rK(d) ∈ K: 2^a • (rK d).val = (rK (2^a • d)).val = 2^a • d.val!
      -- So 2^a • (rK(d).val - d.val) = 0!
      -- Wait: rK(d).val - d.val is torsion, so rD(rK(d).val - d.val) = 0 (since D is torsion-free!),
      -- so rD(rK(d).val) = d.val! And rL(rK(d).val) ∈ L is killed by 2^a!
      -- Better: for ANY k ∈ K, define seq_M n ∈ D with seq_M 0 = rD(k.val) and 2 • seq_M(n+1) = seq_M n.
      -- Then for each n, set c_n := 2^a • rK(seq_M(n + a)) ∈ K!!
      -- CHECK c_n!!
      -- 1) 2 • c_(n+1) = 2^a • rK(2 • seq_M(n + 1 + a)) = 2^a • rK(seq_M(n + a)) = c_n!!
      --    So c_n is a 2-divisibility chain INSIDE K!!
      -- 2) What is c_0?!
      --    c_0 = 2^a • rK(seq_M a) = rK(2^a • seq_M a) = rK(seq_M 0) = rK(rD(k.val))!
      --    Wait: what is 2^a • c_0?
      --    2^a • c_0 = rK(2^a • rD(k.val)) = rK(2^a • k.val) = 2^a • k!
      --    So 2^a • (k - c_0) = 0, i.e., k - c_0 ∈ torsionSub (subMod K)!!
      -- OH!! MY!! GOD!! THAT'S A 5-LINE PROOF WITH ZERO EXTRA LEMMAS!!
      have ⟨seqD, hseqD0, hseqDs⟩ := (rD.toFun k.val).property
      let c : Nat → (subMod K).M := fun n => (subMod K).smul (z2Pow2 a) (rK.toFun (seqD (n + a)))
      have hc_chain : ∀ n, (subMod K).smul z2Two (c (n + 1)) = c n := by
        intro n
        show (subMod K).smul z2Two ((subMod K).smul (z2Pow2 a) (rK.toFun (seqD (n + 1 + a)))) =
             (subMod K).smul (z2Pow2 a) (rK.toFun (seqD (n + a)))
        rw [← (subMod K).mul_smul, ZLoc2_mul_comm z2Two (z2Pow2 a), (subMod K).mul_smul,
            ← rK.map_smul, show n + 1 + a = (n + a) + 1 by omega, hseqDs (n + a)]
      have hseqD_pow : ∀ j m, M.smul (z2Pow2 j) (seqD (m + j)) = seqD m := by
        intro j
        induction j with
        | zero => intro m; exact M.one_smul (seqD m)
        | succ j ih =>
          intro m
          rw [ZLoc2_pow2_succ, M.mul_smul, show m + (j + 1) = (m + 1) + j by omega, ih (m + 1), hseqDs m]
      have hc0_eq : c 0 = rK.toFun (rD.toFun k.val).val := by
        show (subMod K).smul (z2Pow2 a) (rK.toFun (seqD (0 + a))) = rK.toFun (rD.toFun k.val).val
        rw [← rK.map_smul, hseqD_pow a 0, hseqD0]
      have hk_minus_c0_tor : (torsionSub (subMod K)).mem ((subMod K).add k ((subMod K).neg (c 0))) := by
        refine ⟨a, ?_⟩
        rw [(subMod K).smul_add, mod_smul_neg, hc0_eq, ← rK.map_smul]
        have h2ak : M.smul (z2Pow2 a) (rD.toFun k.val).val = M.smul (z2Pow2 a) k.val := by
          have hLm : M.add k.val (M.neg (rD.toFun k.val).val) = (rL.toFun k.val).val := rfl
          have h0 : M.smul (z2Pow2 a) (M.add k.val (M.neg (rD.toFun k.val).val)) = M.zero := by
            rw [hLm]; exact congrArg Subtype.val (hL_bdd (rL.toFun k.val))
          rw [M.smul_add, mod_smul_neg] at h0
          exact (mod_sub_eq_zero M h0).symm
        rw [h2ak]
        have hrk : rK.toFun (M.smul (z2Pow2 a) k.val) = (subMod K).smul (z2Pow2 a) k := hrK ((subMod K).smul (z2Pow2 a) k)
        rw [hrk, mod_add_right_neg]
      refine ⟨c 0, (subMod K).add k ((subMod K).neg (c 0)), ⟨c, rfl, hc_chain⟩, hk_minus_c0_tor, ?_⟩
      rw [(subMod K).add_comm k, ← (subMod K).add_assoc, mod_add_right_neg, (subMod K).zero_add]
    -- Also show every t ∈ torsionSub (subMod K) satisfies 2^a • t = 0 and t ∈ K[2] → ∃ y ∈ T(K), 2^(a-1) • y = t!
    have hK_tor_bdd : ∀ t : (subMod K).M, (torsionSub (subMod K)).mem t → (subMod K).smul (z2Pow2 a) t = (subMod K).zero := by
      intro t ⟨k, hk⟩
      have hDt0 : rD.toFun t.val = (subMod D).zero := by
        apply hD_notor (rD.toFun t.val) k
        rw [← rD.map_smul]; exact (congrArg rD.toFun (congrArg Subtype.val hk)).trans rD.map_zero
      have ht_eq_L : t.val = (rL.toFun t.val).val := by
        show t.val = M.add t.val (M.neg (rD.toFun t.val).val)
        rw [hDt0]; show t.val = M.add t.val (M.neg M.zero); rw [mod_neg_zero, mod_add_zero]
      apply Subtype.ext
      show M.smul (z2Pow2 a) t.val = M.zero
      rw [ht_eq_L]; exact congrArg Subtype.val (hL_bdd (rL.toFun t.val))
    have hK_tor_hom : ∀ t : (subMod K).M, (subMod K).smul z2Two t = (subMod K).zero →
        ∃ y : (subMod K).M, (torsionSub (subMod K)).mem y ∧ (subMod K).smul (z2Pow2 (a - 1)) y = t := by
      intro t ht2
      have hDt0 : rD.toFun t.val = (subMod D).zero := hD_tf (rD.toFun t.val) (by
        rw [← rD.map_smul]; exact (congrArg rD.toFun (congrArg Subtype.val ht2)).trans rD.map_zero)
      have ht_eq_L : t.val = (rL.toFun t.val).val := by
        show t.val = M.add t.val (M.neg (rD.toFun t.val).val)
        rw [hDt0]; show t.val = M.add t.val (M.neg M.zero); rw [mod_neg_zero, mod_add_zero]
      have h2rL : (subMod L).smul z2Two (rL.toFun t.val) = (subMod L).zero := by
        rw [← rL.map_smul]; exact (congrArg rL.toFun (congrArg Subtype.val ht2)).trans rL.map_zero
      have ⟨yL, hyL⟩ := hL_hom (rL.toFun t.val) h2rL
      let yK : (subMod K).M := rK.toFun yL.val
      refine ⟨yK, ?_, ?_⟩
      · refine ⟨a, ?_⟩
        rw [← rK.map_smul, show M.smul (z2Pow2 a) yL.val = M.zero from congrArg Subtype.val (hL_bdd yL), rK.map_zero]
      · show (subMod K).smul (z2Pow2 (a - 1)) (rK.toFun yL.val) = t
        rw [← rK.map_smul, show M.smul (z2Pow2 (a - 1)) yL.val = (rL.toFun t.val).val from congrArg Subtype.val hyL,
            ← ht_eq_L]
        exact hrK t
    -- Transport hK_split, hK_tor_bdd, hK_tor_hom along eNK.symm to N!
    let DN := maxDivSub (subMod N)
    let TN := torsionSub (subMod N)
    have hN_split : ∀ n : (subMod N).M, ∃ (dn tn : (subMod N).M),
        DN.mem dn ∧ TN.mem tn ∧ n = (subMod N).add dn tn := by
      intro n
      have ⟨dk, tk, hdk, htk, heq⟩ := hK_split (eNK.toMap.toFun n)
      refine ⟨eNK.invMap.toFun dk, eNK.invMap.toFun tk, ?_, ?_, ?_⟩
      · have ⟨seq, h0, hs⟩ := hdk
        exact ⟨fun i => eNK.invMap.toFun (seq i), congrArg eNK.invMap.toFun h0,
               fun i => by rw [← eNK.invMap.map_smul, hs i]⟩
      · have ⟨k, hk⟩ := htk
        exact ⟨k, by rw [← eNK.invMap.map_smul, hk, eNK.invMap.map_zero]⟩
      · rw [← eNK.invMap.map_add, ← heq, eNK.left_inv]
    have hN_tor_hom : ∀ t : (subMod TN).M, (subMod TN).smul z2Two t = (subMod TN).zero →
        ∃ y : (subMod TN).M, (subMod TN).smul (z2Pow2 (a - 1)) y = t := by
      intro t ht2
      have hkt2 : (subMod K).smul z2Two (eNK.toMap.toFun t.val) = (subMod K).zero := by
        have ht2' : (subMod N).smul z2Two t.val = (subMod N).zero := congrArg Subtype.val ht2
        rw [← eNK.toMap.map_smul, ht2', eNK.toMap.map_zero]
      have ⟨yk, hyk_tor, hyk_eq⟩ := hK_tor_hom (eNK.toMap.toFun t.val) hkt2
      have hyN_tor : TN.mem (eNK.invMap.toFun yk) := by
        have ⟨k, hk⟩ := hyk_tor
        exact ⟨k, by rw [← eNK.invMap.map_smul, hk, eNK.invMap.map_zero]⟩
      refine ⟨⟨eNK.invMap.toFun yk, hyN_tor⟩, Subtype.ext ?_⟩
      show (subMod N).smul (z2Pow2 (a - 1)) (eNK.invMap.toFun yk) = t.val
      rw [← eNK.invMap.map_smul, hyk_eq, eNK.left_inv]
    -- DN embeds into D, and TN embeds into L!
    have hDN_in_D : ∀ d : (subMod DN).M, D.mem d.val.val := by
      intro ⟨d, ⟨seq, h0, hs⟩⟩
      exact ⟨fun i => (seq i).val, congrArg Subtype.val h0, fun i => congrArg Subtype.val (hs i)⟩
    have hTN_in_L : ∀ t : (subMod TN).M, L.mem t.val.val := by
      intro ⟨t, ⟨k, hk⟩⟩
      show rD.toFun t.val = (subMod D).zero
      apply hD_notor (rD.toFun t.val) k
      have hk' : M.smul (z2Pow2 k) t.val = M.zero := congrArg Subtype.val hk
      rw [← rD.map_smul, hk', rD.map_zero]
    let incDN : LinMap (subMod DN) (subMod D) := {
      toFun := fun d => ⟨d.val.val, hDN_in_D d⟩
      map_add := fun _ _ => Subtype.ext rfl
      map_smul := fun _ _ => Subtype.ext rfl
    }
    have hincDN_inj : ∀ d1 d2, incDN.toFun d1 = incDN.toFun d2 → d1 = d2 :=
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : (subMod D).M => t.val) h))
    have ⟨retD, hretD⟩ := divisibleZ2_isInjective (maxDivSub_isDiv2 (subMod N))
      (sesOfInj incDN hincDN_inj) trivial (LinMap.id (subMod DN))
    let incTN : LinMap (subMod TN) (subMod L) := {
      toFun := fun t => ⟨t.val.val, hTN_in_L t⟩
      map_add := fun _ _ => Subtype.ext rfl
      map_smul := fun _ _ => Subtype.ext rfl
    }
    have hincTN_inj : ∀ t1 t2, incTN.toFun t1 = incTN.toFun t2 → t1 = t2 :=
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : (subMod L).M => t.val) h))
    have ⟨retL, hretL⟩ := homog_bounded_extends a hN_tor_hom hL_bdd incTN hincTN_inj (LinMap.id (subMod TN))
    -- Combine retD ∘ rD and retL ∘ rL into a retraction M → subMod N!
    refine ⟨{
      toFun := fun m => (subMod N).add (retD.toFun (rD.toFun m)).val (retL.toFun (rL.toFun m)).val
      map_add := fun m1 m2 => by
        rw [rD.map_add, retD.map_add, rL.map_add, retL.map_add]
        show (subMod N).add ((subMod N).add (retD.toFun (rD.toFun m1)).val (retD.toFun (rD.toFun m2)).val)
             ((subMod N).add (retL.toFun (rL.toFun m1)).val (retL.toFun (rL.toFun m2)).val) = _
        rw [(subMod N).add_assoc, ← (subMod N).add_assoc (retD.toFun (rD.toFun m2)).val,
            (subMod N).add_comm (retD.toFun (rD.toFun m2)).val, (subMod N).add_assoc, ← (subMod N).add_assoc]
      map_smul := fun r m => by
        rw [rD.map_smul, retD.map_smul, rL.map_smul, retL.map_smul, (subMod N).smul_add]; rfl
    }, fun n => ?_⟩
    have ⟨dn, tn, hdn, htn, hneq⟩ := hN_split n
    let dn' : (subMod DN).M := ⟨dn, hdn⟩
    let tn' : (subMod TN).M := ⟨tn, htn⟩
    have hdn_D : rD.toFun dn.val = incDN.toFun dn' := hrD ⟨dn.val, hDN_in_D dn'⟩
    have hdn_L : rL.toFun dn.val = (subMod L).zero := Subtype.ext (by
      show M.add dn.val (M.neg (rD.toFun dn.val).val) = M.zero
      rw [hdn_D]; exact mod_add_right_neg M dn.val)
    have htn_D : rD.toFun tn.val = (subMod D).zero := hTN_in_L tn'
    have htn_L : rL.toFun tn.val = incTN.toFun tn' := hrL ⟨tn.val, hTN_in_L tn'⟩
    show (subMod N).add (retD.toFun (rD.toFun n.val)).val (retL.toFun (rL.toFun n.val)).val = n
    have hnval : n.val = M.add dn.val tn.val := congrArg Subtype.val hneq
    have hretD_dn : retD.toFun (incDN.toFun dn') = dn' := hretD dn'
    have hretL_tn : retL.toFun (incTN.toFun tn') = tn' := hretL tn'
    rw [hnval, rD.map_add, rL.map_add, hdn_D, htn_D, mod_add_zero (subMod D),
        hdn_L, htn_L, (subMod L).zero_add, hretD_dn, hretL_tn, ← hneq]

end CounterexampleZLoc2

end RelativeDirectInjective

/-! ### Section 7: Axiom Audit -/

#print axioms RelativeDirectInjective.pDirectInjective_eq_C2_imp_pInjective_eq_injective
#print axioms RelativeDirectInjective.c2_reduction_iff_all
#print axioms RelativeDirectInjective.pDirectProjective_eq_D2_imp_pProjective_eq_projective
#print axioms RelativeDirectInjective.d2_reduction_iff_all
#print axioms RelativeDirectInjective.both_reduction_iff_all
#print axioms RelativeDirectInjective.projGen_hasEnoughPProjectives
#print axioms RelativeDirectInjective.injCogen_hasEnoughPInjectives
#print axioms RelativeDirectInjective.P_Q_ne_all
#print axioms RelativeDirectInjective.P_Q_d2_fails
#print axioms RelativeDirectInjective.P_Q_c2_holds



