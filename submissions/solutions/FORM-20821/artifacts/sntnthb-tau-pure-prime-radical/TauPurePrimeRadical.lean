/-
  TauPurePrimeRadical.lean

  Complete formal resolution of Open Problem 11.10 from:
  R. J. Pandey and A. K. Pandey, "Purity in Module Theory and Its Relatives:
  A Survey of Foundations, Recent Advances and Open Problems",
  Scholars Journal of Physics, Mathematics and Statistics 13(10) (2026), 331-349.
  DOI: https://doi.org/10.36347/sjpms.2026.v13i10.002

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports,
  standard axioms only: propext, Classical.choice, Quot.sound).
-/

set_option autoImplicit false

namespace TauPurePrimeRadical

/-! ## Section 1: Commutative Rings and Ideals -/

class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  add_comm : ∀ a b : R, add a b = add b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRing

variable {R : Type} [CommRing R]

def sub (a b : R) : R := add a (neg b)

def npow : R → Nat → R
  | _, 0 => one
  | a, n + 1 => mul a (npow a n)

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  have h : add (mul a b) (mul (neg a) b) = add (mul a b) (neg (mul a b)) := by
    rw [← right_distrib, add_right_neg, zero_mul, add_right_neg]
  exact add_left_cancel h

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : R) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = add (neg a) a := by
    rw [add_right_neg, add_left_neg]
  exact add_left_cancel h

theorem npow_add (a : R) (m n : Nat) : npow a (m + n) = mul (npow a m) (npow a n) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, npow, one_mul]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [npow]
    rw [ih, mul_assoc]

end CommRing

structure Ideal (R : Type) [CommRing R] where
  carrier : R → Prop
  zero_mem : carrier CommRing.zero
  add_mem : ∀ {a b}, carrier a → carrier b → carrier (CommRing.add a b)
  mul_mem : ∀ (r : R) {a}, carrier a → carrier (CommRing.mul r a)

namespace Ideal

variable {R : Type} [CommRing R]

theorem ext {I J : Ideal R} (h : ∀ x, I.carrier x ↔ J.carrier x) : I = J := by
  cases I; cases J; simp only [Ideal.mk.injEq]
  funext x
  exact propext (h x)

def le (I J : Ideal R) : Prop := ∀ x, I.carrier x → J.carrier x

def lt (I J : Ideal R) : Prop := le I J ∧ I ≠ J

theorem le_refl (I : Ideal R) : le I I := fun _ hx => hx

theorem le_trans {I J K : Ideal R} (h1 : le I J) (h2 : le J K) : le I K :=
  fun x hx => h2 x (h1 x hx)

theorem le_antisymm {I J : Ideal R} (h1 : le I J) (h2 : le J I) : I = J :=
  ext fun x => ⟨h1 x, h2 x⟩

theorem neg_mem (I : Ideal R) {a : R} (ha : I.carrier a) : I.carrier (CommRing.neg a) := by
  have h := I.mul_mem (CommRing.neg CommRing.one) ha
  rw [CommRing.neg_mul, CommRing.one_mul] at h
  exact h

def top (R : Type) [CommRing R] : Ideal R where
  carrier := fun _ => True
  zero_mem := trivial
  add_mem := fun _ _ => trivial
  mul_mem := fun _ _ _ => trivial

def bot (R : Type) [CommRing R] : Ideal R where
  carrier := fun x => x = CommRing.zero
  zero_mem := rfl
  add_mem := by intro a b ha hb; rw [ha, hb, CommRing.zero_add]
  mul_mem := by intro r a ha; rw [ha, CommRing.mul_zero]

def colon (I : Ideal R) (a : R) : Ideal R where
  carrier := fun r => I.carrier (CommRing.mul r a)
  zero_mem := by rw [CommRing.zero_mul]; exact I.zero_mem
  add_mem := by
    intro x y hx hy
    rw [CommRing.right_distrib]
    exact I.add_mem hx hy
  mul_mem := by
    intro r x hx
    rw [CommRing.mul_assoc]
    exact I.mul_mem r hx

def addIdeal (I J : Ideal R) : Ideal R where
  carrier := fun x => ∃ a b, I.carrier a ∧ J.carrier b ∧ x = CommRing.add a b
  zero_mem := ⟨CommRing.zero, CommRing.zero, I.zero_mem, J.zero_mem, (CommRing.zero_add _).symm⟩
  add_mem := by
    rintro x y ⟨a1, b1, ha1, hb1, rfl⟩ ⟨a2, b2, ha2, hb2, rfl⟩
    refine ⟨CommRing.add a1 a2, CommRing.add b1 b2, I.add_mem ha1 ha2, J.add_mem hb1 hb2, ?_⟩
    rw [CommRing.add_assoc, ← CommRing.add_assoc b1 a2 b2, CommRing.add_comm b1 a2,
        CommRing.add_assoc a2 b1 b2, ← CommRing.add_assoc]
  mul_mem := by
    rintro r x ⟨a, b, ha, hb, rfl⟩
    exact ⟨CommRing.mul r a, CommRing.mul r b, I.mul_mem r ha, J.mul_mem r hb,
           CommRing.left_distrib r a b⟩

def principal (a : R) : Ideal R where
  carrier := fun x => ∃ r, x = CommRing.mul r a
  zero_mem := ⟨CommRing.zero, (CommRing.zero_mul a).symm⟩
  add_mem := by
    rintro x y ⟨r1, rfl⟩ ⟨r2, rfl⟩
    exact ⟨CommRing.add r1 r2, (CommRing.right_distrib r1 r2 a).symm⟩
  mul_mem := by
    rintro r x ⟨s, rfl⟩
    exact ⟨CommRing.mul r s, (CommRing.mul_assoc r s a).symm⟩

def ofList : List R → Ideal R
  | [] => bot R
  | a :: xs => addIdeal (principal a) (ofList xs)

theorem mem_ofList_of_mem {xs : List R} {a : R} (h : a ∈ xs) : (ofList xs).carrier a := by
  induction xs with
  | nil => cases h
  | cons b bs ih =>
    cases h with
    | head =>
      exact ⟨a, CommRing.zero, ⟨CommRing.one, (CommRing.one_mul a).symm⟩,
             (ofList bs).zero_mem, (CommRing.add_zero a).symm⟩
    | tail _ htl =>
      exact ⟨CommRing.zero, a, (principal b).zero_mem, ih htl, (CommRing.zero_add a).symm⟩

theorem ofList_le {xs : List R} {I : Ideal R} (h : ∀ a ∈ xs, I.carrier a) :
    le (ofList xs) I := by
  induction xs with
  | nil =>
    intro x hx; rw [hx]; exact I.zero_mem
  | cons b bs ih =>
    rintro x ⟨u, v, ⟨r, rfl⟩, hv, rfl⟩
    exact I.add_mem (I.mul_mem r (h b (List.Mem.head bs)))
      (ih (fun a ha => h a (List.Mem.tail b ha)) v hv)

def IsFinitelyGenerated (I : Ideal R) : Prop :=
  ∃ xs : List R, I = ofList xs

def IsPrime (P : Ideal R) : Prop :=
  ¬ P.carrier CommRing.one ∧
  ∀ a b : R, P.carrier (CommRing.mul a b) → P.carrier a ∨ P.carrier b

/-- Predicate characterizing k-fold products of elements of a subset S. -/
inductive InProdPow (S : R → Prop) : Nat → R → Prop where
  | zero : InProdPow S 0 CommRing.one
  | succ {k a x} : S a → InProdPow S k x → InProdPow S (k + 1) (CommRing.mul a x)

theorem inProdPow_add {S : R → Prop} {m n : Nat} {x y : R}
    (hx : InProdPow S m x) (hy : InProdPow S n y) :
    InProdPow S (m + n) (CommRing.mul x y) := by
  induction hx with
  | zero =>
    simp only [Nat.zero_add, CommRing.one_mul]
    exact hy
  | succ ha _ ih =>
    rw [Nat.succ_add, CommRing.mul_assoc]
    exact InProdPow.succ ha ih

end Ideal

/-! ## Section 2: Self-Contained Zorn's Lemma (Init-only, Classical.choice) -/

section Zorn

variable {α : Type} (le : α → α → Prop)

private def lt (x y : α) : Prop := le x y ∧ x ≠ y

private def IsChain (C : α → Prop) : Prop :=
  ∀ x y, C x → C y → le x y ∨ le y x

private def IsWellOrdered (C : α → Prop) : Prop :=
  IsChain le C ∧
  ∀ T : α → Prop, (∀ x, T x → C x) → (∃ x, T x) →
    ∃ m, T m ∧ ∀ y, T y → le m y

theorem zorn_lemma
    (le_refl : ∀ x, le x x)
    (le_trans : ∀ x y z, le x y → le y z → le x z)
    (le_antisymm : ∀ x y, le x y → le y x → x = y)
    (S : α → Prop)
    (hchain : ∀ C : α → Prop, (∀ x, C x → S x) → IsChain le C →
      ∃ u, S u ∧ ∀ x, C x → le x u) :
    ∃ m, S m ∧ ∀ x, S x → le m x → x = m := by
  open Classical in
  apply Classical.byContradiction
  intro hnomax
  have hstrict : ∀ C : α → Prop, (∀ x, C x → S x) → IsChain le C →
      ∃ u, S u ∧ ∀ x, C x → lt le x u := by
    intro C hCS hC
    obtain ⟨u, huS, hub⟩ := hchain C hCS hC
    have hnotm : ¬ ∀ x, S x → le u x → x = u := fun h => hnomax ⟨u, huS, h⟩
    have hex : ∃ v, S v ∧ le u v ∧ v ≠ u := by
      apply Classical.byContradiction
      intro hall
      apply hnotm
      intro x hxS hux
      apply Classical.byContradiction
      intro hne
      exact hall ⟨x, hxS, hux, hne⟩
    obtain ⟨v, hvS, huv, hvne⟩ := hex
    refine ⟨v, hvS, fun x hxC => ⟨le_trans x u v (hub x hxC) huv, ?_⟩⟩
    intro hxv
    rw [hxv] at hxC
    exact hvne (le_antisymm v u (hub v hxC) huv)
  let g : (α → Prop) → α := fun C =>
    if h : (∀ x, C x → S x) ∧ IsChain le C then
      Classical.choose (hstrict C h.1 h.2)
    else
      Classical.choose (hchain (fun _ => False) (fun _ h => False.elim h) (fun _ _ h => False.elim h))
  have hg_spec : ∀ C, (∀ x, C x → S x) → IsChain le C →
      S (g C) ∧ ∀ x, C x → lt le x (g C) := by
    intro C hCS hC
    have hd : g C = Classical.choose (hstrict C hCS hC) := by
      dsimp only [g]
      split
      · rfl
      · rename_i hneg; exact False.elim (hneg ⟨hCS, hC⟩)
    rw [hd]
    exact Classical.choose_spec (hstrict C hCS hC)
  let initSeg (C : α → Prop) (x : α) : α → Prop := fun y => C y ∧ lt le y x
  let Good (C : α → Prop) : Prop :=
    (∀ x, C x → S x) ∧ IsWellOrdered le C ∧ ∀ x, C x → x = g (initSeg C x)
  have hlt_irrefl : ∀ x, ¬ lt le x x := fun x h => h.2 rfl
  have hlt_trans : ∀ x y z, lt le x y → lt le y z → lt le x z := by
    intro x y z h1 h2
    refine ⟨le_trans x y z h1.1 h2.1, fun h => ?_⟩
    rw [h] at h1
    exact h2.2 (le_antisymm y z h2.1 h1.1)
  -- Key comparability lemma: for two good chains, one is an initial segment of the other
  have hcomp : ∀ C1 C2, Good C1 → Good C2 →
      (∀ x, C1 x → C2 x ∧ initSeg C1 x = initSeg C2 x) ∨
      (∀ x, C2 x → C1 x ∧ initSeg C2 x = initSeg C1 x) := by
    intro C1 C2 h1 h2
    let I : α → Prop := fun x => C1 x ∧ C2 x ∧ initSeg C1 x = initSeg C2 x
    have hI_down1 : ∀ x y, I x → C1 y → lt le y x → I y := by
      intro x y ⟨hx1, hx2, hseg⟩ hy1 hyx
      have hy2 : C2 y := by
        have : initSeg C1 x y := ⟨hy1, hyx⟩
        rw [hseg] at this
        exact this.1
      refine ⟨hy1, hy2, ?_⟩
      funext z
      apply propext
      constructor
      · rintro ⟨hz1, hzy⟩
        have hzx := hlt_trans z y x hzy hyx
        have : initSeg C1 x z := ⟨hz1, hzx⟩
        rw [hseg] at this
        exact ⟨this.1, hzy⟩
      · rintro ⟨hz2, hzy⟩
        have hzx := hlt_trans z y x hzy hyx
        have : initSeg C2 x z := ⟨hz2, hzx⟩
        rw [← hseg] at this
        exact ⟨this.1, hzy⟩
    have hI_down2 : ∀ x y, I x → C2 y → lt le y x → I y := by
      intro x y ⟨hx1, hx2, hseg⟩ hy2 hyx
      have hy1 : C1 y := by
        have : initSeg C2 x y := ⟨hy2, hyx⟩
        rw [← hseg] at this
        exact this.1
      exact hI_down1 x y ⟨hx1, hx2, hseg⟩ hy1 hyx
    by_cases h1sub : ∀ x, C1 x → I x
    · exact Or.inl (fun x hx => ⟨(h1sub x hx).2.1, (h1sub x hx).2.2⟩)
    · by_cases h2sub : ∀ x, C2 x → I x
      · exact Or.inr (fun x hx => ⟨(h2sub x hx).1, (h2sub x hx).2.2.symm⟩)
      · have hex1 : ∃ x, C1 x ∧ ¬ I x := by
          apply Classical.byContradiction
          intro h
          exact h1sub (fun x hx => Classical.byContradiction fun hni => h ⟨x, hx, hni⟩)
        have hex2 : ∃ x, C2 x ∧ ¬ I x := by
          apply Classical.byContradiction
          intro h
          exact h2sub (fun x hx => Classical.byContradiction fun hni => h ⟨x, hx, hni⟩)
        obtain ⟨x1, ⟨hx1C, hx1nI⟩, hx1min⟩ := h1.2.1.2 (fun x => C1 x ∧ ¬ I x) (fun _ h => h.1) hex1
        obtain ⟨x2, ⟨hx2C, hx2nI⟩, hx2min⟩ := h2.2.1.2 (fun x => C2 x ∧ ¬ I x) (fun _ h => h.1) hex2
        have hseg1 : initSeg C1 x1 = I := by
          funext y; apply propext; constructor
          · rintro ⟨hy1, hyx1⟩
            apply Classical.byContradiction
            intro hyni
            have hle := hx1min y ⟨hy1, hyni⟩
            exact hyx1.2 (le_antisymm y x1 hyx1.1 hle)
          · intro hyI
            refine ⟨hyI.1, ?_⟩
            rcases h1.2.1.1 y x1 hyI.1 hx1C with hyx | hx1y
            · refine ⟨hyx, fun heq => hx1nI (heq ▸ hyI)⟩
            · exfalso
              by_cases heq : x1 = y
              · exact hx1nI (heq ▸ hyI)
              · exact hx1nI (hI_down1 y x1 hyI hx1C ⟨hx1y, heq⟩)
        have hseg2 : initSeg C2 x2 = I := by
          funext y; apply propext; constructor
          · rintro ⟨hy2, hyx2⟩
            apply Classical.byContradiction
            intro hyni
            have hle := hx2min y ⟨hy2, hyni⟩
            exact hyx2.2 (le_antisymm y x2 hyx2.1 hle)
          · intro hyI
            refine ⟨hyI.2.1, ?_⟩
            rcases h2.2.1.1 y x2 hyI.2.1 hx2C with hyx | hx2y
            · refine ⟨hyx, fun heq => hx2nI (heq ▸ hyI)⟩
            · exfalso
              by_cases heq : x2 = y
              · exact hx2nI (heq ▸ hyI)
              · exact hx2nI (hI_down2 y x2 hyI hx2C ⟨hx2y, heq⟩)
        have hx1eq : x1 = g I := by rw [← hseg1]; exact h1.2.2 x1 hx1C
        have hx2eq : x2 = g I := by rw [← hseg2]; exact h2.2.2 x2 hx2C
        have heq12 : x1 = x2 := hx1eq.trans hx2eq.symm
        exfalso
        apply hx1nI
        refine ⟨hx1C, heq12 ▸ hx2C, ?_⟩
        rw [hseg1, heq12, hseg2]
  -- Define W as the union of all good chains
  let W : α → Prop := fun x => ∃ C, Good C ∧ C x
  have hWS : ∀ x, W x → S x := by rintro x ⟨C, hC, hx⟩; exact hC.1 x hx
  have hW_seg : ∀ C x, Good C → C x → initSeg W x = initSeg C x := by
    intro C x hC hxC
    funext y; apply propext; constructor
    · rintro ⟨⟨C', hC', hyC'⟩, hyx⟩
      rcases hcomp C C' hC hC' with hsub | hsub
      · have hxC' := (hsub x hxC).1
        have hseg := (hsub x hxC).2
        have : initSeg C' x y := ⟨hyC', hyx⟩
        rw [← hseg] at this
        exact this
      · exact ⟨(hsub y hyC').1, hyx⟩
    · rintro ⟨hyC, hyx⟩
      exact ⟨⟨C, hC, hyC⟩, hyx⟩
  have hW_chain : IsChain le W := by
    rintro x y ⟨C1, h1, hx⟩ ⟨C2, h2, hy⟩
    rcases hcomp C1 C2 h1 h2 with hsub | hsub
    · exact h2.2.1.1 x y (hsub x hx).1 hy
    · exact h1.2.1.1 x y hx (hsub y hy).1
  have hW_wo : IsWellOrdered le W := by
    refine ⟨hW_chain, fun T hTW ⟨x0, hx0T⟩ => ?_⟩
    obtain ⟨C, hC, hx0C⟩ := hTW x0 hx0T
    obtain ⟨m, ⟨hmT, hmC⟩, hmin⟩ :=
      hC.2.1.2 (fun y => T y ∧ C y) (fun _ h => h.2) ⟨x0, hx0T, hx0C⟩
    refine ⟨m, hmT, fun y hyT => ?_⟩
    rcases hW_chain m y (hTW m hmT) (hTW y hyT) with hmy | hym
    · exact hmy
    · by_cases heq : y = m
      · rw [heq]; exact le_refl m
      · have hyC : C y := by
          have : initSeg W m y := ⟨hTW y hyT, ⟨hym, heq⟩⟩
          rw [hW_seg C m hC hmC] at this
          exact this.1
        exact hmin y ⟨hyT, hyC⟩
  have hW_good : Good W := by
    refine ⟨hWS, hW_wo, fun x ⟨C, hC, hxC⟩ => ?_⟩
    rw [hW_seg C x hC hxC]
    exact hC.2.2 x hxC
  -- Adjoin w = g W to W to obtain a strictly larger good chain
  let w : α := g W
  have hw_spec := hg_spec W hWS hW_chain
  let W' : α → Prop := fun x => W x ∨ x = w
  have hW'_good : Good W' := by
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · rintro x (hxW | rfl); exact hWS x hxW; exact hw_spec.1
    · rintro x y (hx | rfl) (hy | rfl)
      · exact hW_chain x y hx hy
      · exact Or.inl (hw_spec.2 x hx).1
      · exact Or.inr (hw_spec.2 y hy).1
      · exact Or.inl (le_refl w)
    · intro T hTW' ⟨x0, hx0T⟩
      by_cases hexW : ∃ x, T x ∧ W x
      · obtain ⟨m, ⟨hmT, hmW⟩, hmin⟩ :=
          hW_wo.2 (fun x => T x ∧ W x) (fun _ h => h.2) hexW
        refine ⟨m, hmT, fun y hyT => ?_⟩
        rcases hTW' y hyT with hyW | rfl
        · exact hmin y ⟨hyT, hyW⟩
        · exact (hw_spec.2 m hmW).1
      · refine ⟨w, ?_, ?_⟩
        · rcases hTW' x0 hx0T with hx0W | rfl
          · exact False.elim (hexW ⟨x0, hx0T, hx0W⟩)
          · exact hx0T
        · intro y hyT
          rcases hTW' y hyT with hyW | rfl
          · exact False.elim (hexW ⟨y, hyT, hyW⟩)
          · exact le_refl w
    · rintro x (hxW | rfl)
      · have hseg : initSeg W' x = initSeg W x := by
          funext y; apply propext; constructor
          · rintro ⟨hyW | rfl, hyx⟩
            · exact ⟨hyW, hyx⟩
            · exfalso
              have hxw := hw_spec.2 x hxW
              exact hlt_irrefl x (hlt_trans x w x hxw hyx)
          · rintro ⟨hyW, hyx⟩
            exact ⟨Or.inl hyW, hyx⟩
        rw [hseg]
        exact hW_good.2.2 x hxW
      · have hseg : initSeg W' w = W := by
          funext y; apply propext; constructor
          · rintro ⟨hyW | rfl, hyw⟩
            · exact hyW
            · exact False.elim (hlt_irrefl w hyw)
          · intro hyW
            exact ⟨Or.inl hyW, hw_spec.2 y hyW⟩
        rw [hseg]
  have hwW : W w := ⟨W', hW'_good, Or.inr rfl⟩
  exact hlt_irrefl w (hw_spec.2 w hwW)

end Zorn

/-! ## Section 3: Hereditary Torsion Theories via Gabriel Filters -/

structure GabrielFilter (R : Type) [CommRing R] where
  mem : Ideal R → Prop
  top_mem : mem (Ideal.top R)
  upward : ∀ {I J : Ideal R}, mem I → Ideal.le I J → mem J
  trans : ∀ {I J : Ideal R}, mem J → (∀ a, J.carrier a → mem (Ideal.colon I a)) → mem I

namespace GabrielFilter

variable {R : Type} [CommRing R]

theorem inter_mem (F : GabrielFilter R) {I J : Ideal R} (hI : F.mem I) (hJ : F.mem J) :
    F.mem (Ideal.mk (fun x => I.carrier x ∧ J.carrier x)
      ⟨I.zero_mem, J.zero_mem⟩
      (fun h1 h2 => ⟨I.add_mem h1.1 h2.1, J.add_mem h1.2 h2.2⟩)
      (fun r _ h => ⟨I.mul_mem r h.1, J.mul_mem r h.2⟩)) := by
  apply F.trans hI
  intro a ha
  apply F.upward hJ
  intro r hr
  exact ⟨I.mul_mem r ha, by rw [CommRing.mul_comm]; exact J.mul_mem a hr⟩

def prodIdeal (I J : Ideal R) : Ideal R where
  carrier := fun x =>
    ∃ ps : List (R × R),
      (∀ p ∈ ps, I.carrier p.1 ∧ J.carrier p.2) ∧
      x = ps.foldr (fun p acc => CommRing.add (CommRing.mul p.1 p.2) acc) CommRing.zero
  zero_mem := ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩
  add_mem := by
    rintro x y ⟨ps, hps, rfl⟩ ⟨qs, hqs, rfl⟩
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hps p hp
      · exact hqs p hp
    · induction ps with
      | nil => simp [CommRing.zero_add]
      | cons p ps' ih =>
        simp only [List.cons_append, List.foldr_cons]
        rw [CommRing.add_assoc, ih (fun q hq => hps q (List.Mem.tail p hq))]
  mul_mem := by
    rintro r x ⟨ps, hps, rfl⟩
    refine ⟨ps.map (fun p => (CommRing.mul r p.1, p.2)), ?_, ?_⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ⟨I.mul_mem r (hps p hp).1, (hps p hp).2⟩
    · induction ps with
      | nil => simp [CommRing.mul_zero]
      | cons p ps' ih =>
        simp only [List.map_cons, List.foldr_cons]
        rw [CommRing.left_distrib, ← CommRing.mul_assoc,
            ih (fun q hq => hps q (List.Mem.tail p hq))]

theorem prod_mem_prodIdeal {I J : Ideal R} {a b : R} (ha : I.carrier a) (hb : J.carrier b) :
    (prodIdeal I J).carrier (CommRing.mul a b) := by
  refine ⟨[(a, b)], ?_, ?_⟩
  · intro p hp
    cases hp with
    | head => exact ⟨ha, hb⟩
    | tail _ h => cases h
  · simp [CommRing.add_zero]

theorem prod_mem (F : GabrielFilter R) {I J : Ideal R} (hI : F.mem I) (hJ : F.mem J) :
    F.mem (prodIdeal I J) := by
  apply F.trans hJ
  intro b hb
  apply F.upward hI
  intro a ha
  exact prod_mem_prodIdeal ha hb

/-- The torsion ideal tau(R) = { r in R | (0 : r) in F }. -/
def tauIdeal (F : GabrielFilter R) : Ideal R where
  carrier := fun r => F.mem (Ideal.colon (Ideal.bot R) r)
  zero_mem := by
    apply F.upward F.top_mem
    intro x _
    exact CommRing.mul_zero x
  add_mem := by
    intro a b ha hb
    apply F.upward (F.inter_mem ha hb)
    intro x ⟨hxa, hxb⟩
    change CommRing.mul x (CommRing.add a b) = CommRing.zero
    rw [CommRing.left_distrib, hxa, hxb, CommRing.zero_add]
  mul_mem := by
    intro r a ha
    apply F.upward ha
    intro x hxa
    change CommRing.mul x (CommRing.mul r a) = CommRing.zero
    rw [← CommRing.mul_assoc, CommRing.mul_comm x r, CommRing.mul_assoc]
    have hxa' : CommRing.mul x a = CommRing.zero := hxa
    rw [hxa', CommRing.mul_zero]

/-- The tau-closure of an ideal I: cl_tau(I) = { r in R | (I : r) in F }. -/
def tauClosure (F : GabrielFilter R) (I : Ideal R) : Ideal R where
  carrier := fun r => F.mem (Ideal.colon I r)
  zero_mem := by
    apply F.upward F.top_mem
    intro x _
    change I.carrier (CommRing.mul x CommRing.zero)
    rw [CommRing.mul_zero]
    exact I.zero_mem
  add_mem := by
    intro a b ha hb
    apply F.upward (F.inter_mem ha hb)
    intro x ⟨hxa, hxb⟩
    change I.carrier (CommRing.mul x (CommRing.add a b))
    rw [CommRing.left_distrib]
    exact I.add_mem hxa hxb
  mul_mem := by
    intro r a ha
    apply F.upward ha
    intro x hxa
    change I.carrier (CommRing.mul x (CommRing.mul r a))
    rw [← CommRing.mul_assoc, CommRing.mul_comm x r, CommRing.mul_assoc]
    exact I.mul_mem r hxa

def IsTauPure (F : GabrielFilter R) (I : Ideal R) : Prop :=
  ∀ r, (F.tauClosure I).carrier r → I.carrier r

theorem le_tauClosure (F : GabrielFilter R) (I : Ideal R) : Ideal.le I (F.tauClosure I) := by
  intro r hr
  apply F.upward F.top_mem
  intro x _
  exact I.mul_mem x hr

theorem tauClosure_isTauPure (F : GabrielFilter R) (I : Ideal R) :
    F.IsTauPure (F.tauClosure I) := by
  intro r hr
  apply F.trans hr
  intro a ha
  apply F.upward ha
  intro x hx
  change I.carrier (CommRing.mul (CommRing.mul x a) r)
  rw [CommRing.mul_assoc]
  exact hx

theorem tauIdeal_isTauPure (F : GabrielFilter R) : F.IsTauPure (F.tauIdeal) :=
  F.tauClosure_isTauPure (Ideal.bot R)

theorem tauIdeal_le_of_isTauPure (F : GabrielFilter R) {I : Ideal R} (hI : F.IsTauPure I) :
    Ideal.le F.tauIdeal I := by
  intro r hr
  apply hI r
  apply F.upward hr
  intro x hx
  have hx' : CommRing.mul x r = CommRing.zero := hx
  change I.carrier (CommRing.mul x r)
  rw [hx']
  exact I.zero_mem

/-- A hereditary torsion theory tau is of finite type if its Gabriel filter F
    has a basis of finitely generated ideals. -/
def IsFiniteType (F : GabrielFilter R) : Prop :=
  ∀ I : Ideal R, F.mem I → ∃ K : Ideal R, K.IsFinitelyGenerated ∧ F.mem K ∧ Ideal.le K I

/-- The tau-pure prime radical N_tau(R): intersection of all tau-pure prime ideals. -/
def tauPurePrimeRadical (F : GabrielFilter R) : Ideal R where
  carrier := fun a => ∀ P : Ideal R, P.IsPrime → F.IsTauPure P → P.carrier a
  zero_mem := fun P _ _ => P.zero_mem
  add_mem := fun ha hb P hP hPure => P.add_mem (ha P hP hPure) (hb P hP hPure)
  mul_mem := fun r _ ha P hP hPure => P.mul_mem r (ha P hP hPure)

/-- An ideal I is tau-nilpotent if there exists k >= 1 such that every k-fold
    product of elements of I lies in tau(R). -/
def IsTauNilpotent (F : GabrielFilter R) (I : Ideal R) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ ∀ x, Ideal.InProdPow I.carrier k x → F.tauIdeal.carrier x

/-- The tau-pure annihilator of a subset S: ann_tau(S) = { r in R | r S subseteq tau(R) }. -/
def tauAnn (F : GabrielFilter R) (S : R → Prop) : Ideal R where
  carrier := fun r => ∀ s, S s → F.tauIdeal.carrier (CommRing.mul r s)
  zero_mem := fun s _ => by rw [CommRing.zero_mul]; exact F.tauIdeal.zero_mem
  add_mem := fun ha hb s hs => by
    rw [CommRing.right_distrib]
    exact F.tauIdeal.add_mem (ha s hs) (hb s hs)
  mul_mem := fun r _ ha s hs => by
    rw [CommRing.mul_assoc]
    exact F.tauIdeal.mul_mem r (ha s hs)

theorem tauAnn_isTauPure (F : GabrielFilter R) (S : R → Prop) :
    F.IsTauPure (F.tauAnn S) := by
  intro r hr s hs
  apply F.tauIdeal_isTauPure
  apply F.upward hr
  intro x hx
  change F.tauIdeal.carrier (CommRing.mul x (CommRing.mul r s))
  rw [← CommRing.mul_assoc]
  exact hx s hs

/-- Ascending chain condition on tau-pure annihilator ideals. -/
def AccTauAnn (F : GabrielFilter R) : Prop :=
  ∀ S : Nat → (R → Prop),
    (∀ n, Ideal.le (F.tauAnn (S n)) (F.tauAnn (S (n + 1)))) →
    ∃ N, ∀ n ≥ N, F.tauAnn (S n) = F.tauAnn (S N)

/-! ## Section 4: Theorem 1A and Theorem 1B (Finite-Type Radical & Relative Levitzki) -/

/-- Theorem 1A: For any commutative ring R and hereditary torsion theory tau of finite type,
    the tau-pure prime radical equals the nilradical modulo tau(R):
      a in N_tau(R) <-> exists n >= 1, a^n in tau(R). -/
theorem tauPurePrimeRadical_eq_radical_of_finiteType
    (F : GabrielFilter R) (hFT : F.IsFiniteType) (a : R) :
    F.tauPurePrimeRadical.carrier a ↔
      ∃ n : Nat, 1 ≤ n ∧ F.tauIdeal.carrier (CommRing.npow a n) := by
  constructor
  · -- Forward direction: if no a^n lies in tau(R), Zorn produces a tau-pure prime P not containing a
    intro ha
    open Classical in
    apply Classical.byContradiction
    intro hnotnil
    have hnot : ∀ n : Nat, ¬ F.tauIdeal.carrier (CommRing.npow a n) := by
      intro n hmem
      cases n with
      | zero =>
        apply hnotnil
        refine ⟨1, Nat.le_refl 1, ?_⟩
        change F.tauIdeal.carrier (CommRing.mul a CommRing.one)
        rw [CommRing.mul_one]
        have h1 : F.tauIdeal.carrier CommRing.one := hmem
        have := F.tauIdeal.mul_mem a h1
        rwa [CommRing.mul_one] at this
      | succ k =>
        exact hnotnil ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), hmem⟩
    let S : Ideal R → Prop := fun I =>
      F.IsTauPure I ∧ ∀ n : Nat, ¬ I.carrier (CommRing.npow a n)
    have hchain : ∀ C : Ideal R → Prop, (∀ I, C I → S I) → IsChain Ideal.le C →
        ∃ U, S U ∧ ∀ I, C I → Ideal.le I U := by
      intro C hCS hC
      by_cases hne : ∃ I, C I
      · -- Union of nonempty chain of tau-pure ideals is tau-pure (by finite type)
        let U : Ideal R := {
          carrier := fun x => ∃ I, C I ∧ I.carrier x
          zero_mem := by
            obtain ⟨I0, hI0⟩ := hne
            exact ⟨I0, hI0, I0.zero_mem⟩
          add_mem := by
            rintro x y ⟨I1, hI1, hx⟩ ⟨I2, hI2, hy⟩
            rcases hC I1 I2 hI1 hI2 with h12 | h21
            · exact ⟨I2, hI2, I2.add_mem (h12 x hx) hy⟩
            · exact ⟨I1, hI1, I1.add_mem hx (h21 y hy)⟩
          mul_mem := by
            rintro r x ⟨I1, hI1, hx⟩
            exact ⟨I1, hI1, I1.mul_mem r hx⟩
        }
        have hU_pure : F.IsTauPure U := by
          intro r hr
          obtain ⟨K, ⟨xs, rfl⟩, hKF, hKU⟩ := hFT (Ideal.colon U r) hr
          -- Since xs is finite and C is a chain, all elements of xs lie in (I : r) for a single I in C
          have hfin : ∀ ys : List R, (∀ y ∈ ys, U.carrier (CommRing.mul y r)) →
              ∃ I, C I ∧ ∀ y ∈ ys, I.carrier (CommRing.mul y r) := by
            intro ys
            induction ys with
            | nil =>
              intro _
              obtain ⟨I0, hI0⟩ := hne
              exact ⟨I0, hI0, fun _ h => False.elim (List.not_mem_nil h)⟩
            | cons z zs ih =>
              intro hzs
              obtain ⟨I1, hI1, hz1⟩ := hzs z (List.Mem.head zs)
              obtain ⟨I2, hI2, hzs2⟩ := ih (fun y hy => hzs y (List.Mem.tail z hy))
              rcases hC I1 I2 hI1 hI2 with h12 | h21
              · refine ⟨I2, hI2, fun y hy => ?_⟩
                cases hy with
                | head => exact h12 _ hz1
                | tail _ htl => exact hzs2 y htl
              · refine ⟨I1, hI1, fun y hy => ?_⟩
                cases hy with
                | head => exact hz1
                | tail _ htl => exact h21 _ (hzs2 y htl)
          have hxsU : ∀ y ∈ xs, U.carrier (CommRing.mul y r) :=
            fun y hy => hKU y (Ideal.mem_ofList_of_mem hy)
          obtain ⟨I, hIC, hIxs⟩ := hfin xs hxsU
          refine ⟨I, hIC, (hCS I hIC).1 r ?_⟩
          apply F.upward hKF
          exact Ideal.ofList_le hIxs
        have hU_disj : ∀ n, ¬ U.carrier (CommRing.npow a n) := by
          rintro n ⟨I, hIC, hmem⟩
          exact (hCS I hIC).2 n hmem
        exact ⟨U, ⟨hU_pure, hU_disj⟩, fun I hIC x hx => ⟨I, hIC, hx⟩⟩
      · refine ⟨F.tauIdeal, ⟨F.tauIdeal_isTauPure, hnot⟩, fun I hIC => ?_⟩
        exact False.elim (hne ⟨I, hIC⟩)
    obtain ⟨P, ⟨hP_pure, hP_disj⟩, hP_max⟩ :=
      zorn_lemma Ideal.le Ideal.le_refl (fun _ _ _ => Ideal.le_trans) (fun _ _ => Ideal.le_antisymm) S hchain
    have hP_prime : P.IsPrime := by
      refine ⟨hP_disj 0, fun x y hxy => ?_⟩
      apply Classical.byContradiction
      intro hneither
      have hx : ¬ P.carrier x := fun h => hneither (Or.inl h)
      have hy : ¬ P.carrier y := fun h => hneither (Or.inr h)
      let Ix := F.tauClosure (Ideal.addIdeal P (Ideal.principal x))
      let Iy := F.tauClosure (Ideal.addIdeal P (Ideal.principal y))
      have hPIx : Ideal.le P Ix :=
        Ideal.le_trans (J := Ideal.addIdeal P (Ideal.principal x))
          (fun z hz => ⟨z, CommRing.zero, hz, (Ideal.principal x).zero_mem,
            (CommRing.add_zero z).symm⟩) (F.le_tauClosure _)
      have hPIy : Ideal.le P Iy :=
        Ideal.le_trans (J := Ideal.addIdeal P (Ideal.principal y))
          (fun z hz => ⟨z, CommRing.zero, hz, (Ideal.principal y).zero_mem,
            (CommRing.add_zero z).symm⟩) (F.le_tauClosure _)
      have hxIx : Ix.carrier x :=
        F.le_tauClosure _ x ⟨CommRing.zero, x, P.zero_mem,
          ⟨CommRing.one, (CommRing.one_mul x).symm⟩, (CommRing.zero_add x).symm⟩
      have hyIy : Iy.carrier y :=
        F.le_tauClosure _ y ⟨CommRing.zero, y, P.zero_mem,
          ⟨CommRing.one, (CommRing.one_mul y).symm⟩, (CommRing.zero_add y).symm⟩
      have hIx_ne : Ix ≠ P := fun heq => hx (heq ▸ hxIx)
      have hIy_ne : Iy ≠ P := fun heq => hy (heq ▸ hyIy)
      have hIx_nS : ¬ S Ix := fun h => hIx_ne (hP_max Ix h hPIx)
      have hIy_nS : ¬ S Iy := fun h => hIy_ne (hP_max Iy h hPIy)
      have hm : ∃ m, Ix.carrier (CommRing.npow a m) := by
        apply Classical.byContradiction
        intro h
        exact hIx_nS ⟨F.tauClosure_isTauPure _, fun m hm' => h ⟨m, hm'⟩⟩
      have hn : ∃ n, Iy.carrier (CommRing.npow a n) := by
        apply Classical.byContradiction
        intro h
        exact hIy_nS ⟨F.tauClosure_isTauPure _, fun n hn' => h ⟨n, hn'⟩⟩
      obtain ⟨m, hm⟩ := hm
      obtain ⟨n, hn⟩ := hn
      -- (P + Rx : a^m) in F and (P + Ry : a^n) in F, so their product is in F
      let K1 := Ideal.colon (Ideal.addIdeal P (Ideal.principal x)) (CommRing.npow a m)
      let K2 := Ideal.colon (Ideal.addIdeal P (Ideal.principal y)) (CommRing.npow a n)
      have hK12 : F.mem (prodIdeal K1 K2) := F.prod_mem hm hn
      have hsub : Ideal.le (prodIdeal K1 K2) (Ideal.colon P (CommRing.npow a (m + n))) := by
        rintro z ⟨ps, hps, rfl⟩
        induction ps with
        | nil =>
          change P.carrier (CommRing.mul CommRing.zero (CommRing.npow a (m + n)))
          rw [CommRing.zero_mul]
          exact P.zero_mem
        | cons p ps' ih =>
          change P.carrier (CommRing.mul
            (CommRing.add (CommRing.mul p.1 p.2)
              (ps'.foldr (fun q acc => CommRing.add (CommRing.mul q.1 q.2) acc) CommRing.zero))
            (CommRing.npow a (m + n)))
          rw [CommRing.right_distrib]
          apply P.add_mem _ (ih (fun q hq => hps q (List.Mem.tail p hq)))
          obtain ⟨hp1, hp2⟩ := hps p (List.Mem.head ps')
          obtain ⟨u1, v1, hu1, ⟨r1, rfl⟩, heq1⟩ := hp1
          obtain ⟨u2, v2, hu2, ⟨r2, rfl⟩, heq2⟩ := hp2
          rw [CommRing.npow_add]
          have hrearr : CommRing.mul (CommRing.mul p.1 p.2) (CommRing.mul (CommRing.npow a m) (CommRing.npow a n)) =
              CommRing.mul (CommRing.mul p.1 (CommRing.npow a m)) (CommRing.mul p.2 (CommRing.npow a n)) := by
            rw [CommRing.mul_assoc, ← CommRing.mul_assoc p.2, CommRing.mul_comm p.2 (CommRing.npow a m),
                CommRing.mul_assoc (CommRing.npow a m), ← CommRing.mul_assoc]
          rw [hrearr, heq1, heq2, CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib]
          apply P.add_mem
          · apply P.add_mem
            · rw [CommRing.mul_comm]; exact P.mul_mem u2 hu1
            · exact P.mul_mem (CommRing.mul r1 x) hu2
          · apply P.add_mem
            · rw [CommRing.mul_comm]; exact P.mul_mem (CommRing.mul r2 y) hu1
            · have h4 : CommRing.mul (CommRing.mul r1 x) (CommRing.mul r2 y) =
                  CommRing.mul (CommRing.mul r1 r2) (CommRing.mul x y) := by
                rw [CommRing.mul_assoc, ← CommRing.mul_assoc x, CommRing.mul_comm x r2,
                    CommRing.mul_assoc r2, ← CommRing.mul_assoc]
              rw [h4]
              exact P.mul_mem (CommRing.mul r1 r2) hxy
      have hamn : P.carrier (CommRing.npow a (m + n)) := hP_pure _ (F.upward hK12 hsub)
      exact hP_disj (m + n) hamn
    have haP : P.carrier a := ha P hP_prime hP_pure
    have ha1 : P.carrier (CommRing.npow a 1) := by
      change P.carrier (CommRing.mul a CommRing.one)
      rw [CommRing.mul_one]
      exact haP
    exact hP_disj 1 ha1
  · -- Backward direction: if a^n in tau(R), then a^n in P for every tau-pure prime P, so a in P
    rintro ⟨n, h1n, han⟩ P hP hPure
    have hanP : P.carrier (CommRing.npow a n) := F.tauIdeal_le_of_isTauPure hPure _ han
    clear h1n han
    induction n with
    | zero => exact False.elim (hP.1 hanP)
    | succ k ih =>
      rcases hP.2 a (CommRing.npow a k) hanP with ha | hak
      · exact ha
      · exact ih hak

/-- Helper: ACC on tau-pure annihilators implies every nonempty family of
    tau-pure annihilators has a maximal element. -/
private theorem exists_max_tauAnn (F : GabrielFilter R) (hAcc : F.AccTauAnn)
    (P : (R → Prop) → Prop) (hne : ∃ S, P S) :
    ∃ S, P S ∧ ∀ T, P T → Ideal.le (F.tauAnn S) (F.tauAnn T) → F.tauAnn T = F.tauAnn S := by
  open Classical in
  apply Classical.byContradiction
  intro hnomax
  have hstep : ∀ S, P S → ∃ T, P T ∧ Ideal.le (F.tauAnn S) (F.tauAnn T) ∧ F.tauAnn T ≠ F.tauAnn S := by
    intro S hS
    apply Classical.byContradiction
    intro h
    apply hnomax
    refine ⟨S, hS, fun T hT hle => ?_⟩
    apply Classical.byContradiction
    intro hne'
    exact h ⟨T, hT, hle, hne'⟩
  obtain ⟨S0, hS0⟩ := hne
  let seq : Nat → { S : R → Prop // P S } :=
    Nat.rec ⟨S0, hS0⟩ (fun _ prev =>
      ⟨Classical.choose (hstep prev.1 prev.2), (Classical.choose_spec (hstep prev.1 prev.2)).1⟩)
  have hle : ∀ n, Ideal.le (F.tauAnn (seq n).1) (F.tauAnn (seq (n + 1)).1) := fun n =>
    (Classical.choose_spec (hstep (seq n).1 (seq n).2)).2.1
  have hneq : ∀ n, F.tauAnn (seq (n + 1)).1 ≠ F.tauAnn (seq n).1 := fun n =>
    (Classical.choose_spec (hstep (seq n).1 (seq n).2)).2.2
  obtain ⟨N, hN⟩ := hAcc (fun n => (seq n).1) hle
  exact hneq N (hN (N + 1) (Nat.le_succ N))

/-- Theorem 1B (Relative Levitzki-Herstein-Small Theorem):
    For any commutative ring R and hereditary torsion theory tau of finite type,
    if R satisfies ACC on tau-pure annihilator ideals, then the tau-pure prime
    radical N_tau(R) is tau-nilpotent. -/
theorem tauNilpotent_of_accTauAnn
    (F : GabrielFilter R) (hFT : F.IsFiniteType) (hAcc : F.AccTauAnn) :
    F.IsTauNilpotent F.tauPurePrimeRadical := by
  open Classical in
  let N := F.tauPurePrimeRadical
  -- Chain ann_tau(N^1) <= ann_tau(N^2) <= ...
  let powSet : Nat → R → Prop := fun n x => Ideal.InProdPow N.carrier (n + 1) x
  have hchain : ∀ n, Ideal.le (F.tauAnn (powSet n)) (F.tauAnn (powSet (n + 1))) := by
    intro n r hr x hx
    cases hx with
    | succ ha hx' =>
      rw [← CommRing.mul_assoc, CommRing.mul_comm r, CommRing.mul_assoc]
      exact F.tauIdeal.mul_mem _ (hr _ hx')
  obtain ⟨k, hk⟩ := hAcc powSet hchain
  -- We prove N^{k+2} subseteq tau(R)
  refine ⟨k + 2, by omega, fun x hx => ?_⟩
  apply Classical.byContradiction
  intro hnot
  -- Show there exists a in N with a * N^{k+1} not subseteq tau(R)
  have hex : ∃ a, N.carrier a ∧ ∃ w, powSet k w ∧ ¬ F.tauIdeal.carrier (CommRing.mul a w) := by
    cases hx with
    | succ ha hx' =>
      exact ⟨_, ha, _, hx', hnot⟩
  -- Family of subsets { a * N^{k+1} | a in N, a * N^{k+1} not subseteq tau(R) }
  let prodWith (a : R) : R → Prop := fun z => ∃ w, powSet k w ∧ z = CommRing.mul a w
  let Fam : (R → Prop) → Prop := fun S =>
    ∃ a, N.carrier a ∧ (∃ w, powSet k w ∧ ¬ F.tauIdeal.carrier (CommRing.mul a w)) ∧ S = prodWith a
  have hFam_ne : ∃ S, Fam S := by
    obtain ⟨a, ha, hw⟩ := hex
    exact ⟨prodWith a, a, ha, hw, rfl⟩
  obtain ⟨Smax, ⟨a, haN, ⟨w0, hw0, haw0⟩, rfl⟩, hmax⟩ := exists_max_tauAnn F hAcc Fam hFam_ne
  -- Since a * w0 not in tau(R), a not in ann_tau(N^{k+1}) = ann_tau(N^{k+2})
  have ha_not_ann : ¬ (F.tauAnn (powSet (k + 1))).carrier a := by
    rw [hk (k + 1) (Nat.le_succ k)]
    intro hann
    exact haw0 (hann w0 hw0)
  have hex_y : ∃ y, N.carrier y ∧ ∃ w, powSet k w ∧
      ¬ F.tauIdeal.carrier (CommRing.mul (CommRing.mul a y) w) := by
    apply Classical.byContradiction
    intro hall
    apply ha_not_ann
    intro z hz
    cases hz with
    | succ hy hw =>
      apply Classical.byContradiction
      intro hnt
      apply hall
      refine ⟨_, hy, _, hw, ?_⟩
      rwa [CommRing.mul_assoc]
  obtain ⟨y, hyN, w1, hw1, hayw1⟩ := hex_y
  -- By Theorem 1A, y is nilpotent modulo tau(R): exists m >= 1, y^m in tau(R)
  obtain ⟨m, hm1, hym⟩ := (tauPurePrimeRadical_eq_radical_of_finiteType F hFT y).mp hyN
  -- Find the largest t >= 1 such that a * y^t * N^{k+1} is not subseteq tau(R)
  have hbad : ∀ n, n ≥ m → ∀ w, powSet k w →
      F.tauIdeal.carrier (CommRing.mul (CommRing.mul a (CommRing.npow y n)) w) := by
    intro n hnm w _
    have hyn : F.tauIdeal.carrier (CommRing.npow y n) := by
      have hdiff : n = m + (n - m) := (Nat.add_sub_of_le hnm).symm
      rw [hdiff, CommRing.npow_add, CommRing.mul_comm]
      exact F.tauIdeal.mul_mem _ hym
    rw [CommRing.mul_comm a, CommRing.mul_assoc, CommRing.mul_comm (CommRing.npow y n)]
    exact F.tauIdeal.mul_mem _ hyn
  have hex_t : ∃ t, 1 ≤ t ∧
      (∃ w, powSet k w ∧ ¬ F.tauIdeal.carrier (CommRing.mul (CommRing.mul a (CommRing.npow y t)) w)) ∧
      (∀ w, powSet k w → F.tauIdeal.carrier (CommRing.mul (CommRing.mul a (CommRing.npow y (t + 1))) w)) := by
    -- Induction downward from m
    have haux : ∀ d, (∃ w, powSet k w ∧
          ¬ F.tauIdeal.carrier (CommRing.mul (CommRing.mul a (CommRing.npow y (m - d))) w)) →
        m - d ≥ 1 →
        ∃ t, 1 ≤ t ∧
          (∃ w, powSet k w ∧ ¬ F.tauIdeal.carrier (CommRing.mul (CommRing.mul a (CommRing.npow y t)) w)) ∧
          (∀ w, powSet k w → F.tauIdeal.carrier (CommRing.mul (CommRing.mul a (CommRing.npow y (t + 1))) w)) := by
      intro d
      induction d with
      | zero =>
        rintro ⟨w, hw, hnt⟩ _
        exact False.elim (hnt (hbad m (Nat.le_refl m) w hw))
      | succ d' ih =>
        intro hne' hge1
        by_cases hnext : ∀ w, powSet k w →
            F.tauIdeal.carrier (CommRing.mul (CommRing.mul a (CommRing.npow y (m - d'))) w)
        · refine ⟨m - (d' + 1), hge1, hne', ?_⟩
          have heq : m - (d' + 1) + 1 = m - d' := by omega
          rw [heq]
          exact hnext
        · have hex_next : ∃ w, powSet k w ∧
              ¬ F.tauIdeal.carrier (CommRing.mul (CommRing.mul a (CommRing.npow y (m - d'))) w) := by
            apply Classical.byContradiction
            intro h
            exact hnext (fun w hw => Classical.byContradiction fun hnt => h ⟨w, hw, hnt⟩)
          exact ih hex_next (by omega)
    have h1 : ∃ w, powSet k w ∧
        ¬ F.tauIdeal.carrier (CommRing.mul (CommRing.mul a (CommRing.npow y 1)) w) := by
      refine ⟨w1, hw1, ?_⟩
      change ¬ F.tauIdeal.carrier (CommRing.mul (CommRing.mul a (CommRing.mul y CommRing.one)) w1)
      rw [CommRing.mul_one]
      exact hayw1
    have hsub : m - (m - 1) = 1 := by omega
    apply haux (m - 1)
    · rw [hsub]; exact h1
    · omega
  obtain ⟨t, _, hyt_ne, hyt1_zero⟩ := hex_t
  let a' := CommRing.mul a (CommRing.npow y t)
  have ha'N : N.carrier a' := by
    change N.carrier (CommRing.mul a (CommRing.npow y t))
    rw [CommRing.mul_comm]
    exact N.mul_mem _ haN
  have hFam_a' : Fam (prodWith a') := ⟨a', ha'N, hyt_ne, rfl⟩
  have hle_ann : Ideal.le (F.tauAnn (prodWith a)) (F.tauAnn (prodWith a')) := by
    rintro r hr _ ⟨w, hw, rfl⟩
    change F.tauIdeal.carrier (CommRing.mul r (CommRing.mul (CommRing.mul a (CommRing.npow y t)) w))
    have hrearr : CommRing.mul r (CommRing.mul (CommRing.mul a (CommRing.npow y t)) w) =
        CommRing.mul (CommRing.npow y t) (CommRing.mul r (CommRing.mul a w)) := by
      rw [← CommRing.mul_assoc r, CommRing.mul_comm r, CommRing.mul_assoc a,
          CommRing.mul_comm (CommRing.npow y t) r, ← CommRing.mul_assoc a,
          CommRing.mul_comm a r, CommRing.mul_assoc (CommRing.mul r a),
          CommRing.mul_comm (CommRing.npow y t) w, ← CommRing.mul_assoc (CommRing.mul r a),
          CommRing.mul_comm _ (CommRing.npow y t), CommRing.mul_assoc r]
    rw [hrearr]
    exact F.tauIdeal.mul_mem _ (hr _ ⟨w, hw, rfl⟩)
  have heq_ann : F.tauAnn (prodWith a') = F.tauAnn (prodWith a) :=
    hmax (prodWith a') hFam_a' hle_ann
  -- Now y lies in ann_tau(prodWith a') = ann_tau(prodWith a)
  have hy_in_ann' : (F.tauAnn (prodWith a')).carrier y := by
    rintro _ ⟨w, hw, rfl⟩
    have hrearr : CommRing.mul y (CommRing.mul (CommRing.mul a (CommRing.npow y t)) w) =
        CommRing.mul (CommRing.mul a (CommRing.npow y (t + 1))) w := by
      change CommRing.mul y (CommRing.mul (CommRing.mul a (CommRing.npow y t)) w) =
        CommRing.mul (CommRing.mul a (CommRing.mul y (CommRing.npow y t))) w
      rw [← CommRing.mul_assoc y, ← CommRing.mul_assoc y, CommRing.mul_comm y a,
          CommRing.mul_assoc a]
    rw [hrearr]
    exact hyt1_zero w hw
  rw [heq_ann] at hy_in_ann'
  have hcontra : F.tauIdeal.carrier (CommRing.mul y (CommRing.mul a w1)) :=
    hy_in_ann' _ ⟨w1, hw1, rfl⟩
  rw [← CommRing.mul_assoc, CommRing.mul_comm y a] at hcontra
  exact hayw1 hcontra

end GabrielFilter

/-! ## Section 5: Generic F2-Monoid Ring with Absorbing Zero -/

class PartialCommMonoid (M : Type) where
  one : M
  pmul : M → M → Option M
  pmul_comm : ∀ a b, pmul a b = pmul b a
  pmul_one : ∀ a, pmul a one = some a
  pmul_assoc : ∀ a b c,
    (pmul a b).bind (fun ab => pmul ab c) = (pmul b c).bind (fun bc => pmul a bc)

namespace F2MonoidRing

open Classical

section Base

variable {M : Type}

noncomputable def xorList (f : M → Bool) : List M → Bool
  | [] => false
  | x :: xs => xor (f x) (xorList f xs)

theorem xorList_append (f : M → Bool) (xs ys : List M) :
    xorList f (xs ++ ys) = xor (xorList f xs) (xorList f ys) := by
  induction xs with
  | nil => simp [xorList]
  | cons x xs' ih =>
    simp only [List.cons_append, xorList, ih]
    cases f x <;> cases xorList f xs' <;> cases xorList f ys <;> rfl

theorem xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem xor_eq_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> simp

noncomputable def parity (m : M) (xs : List M) : Bool :=
  xorList (fun x => decide (x = m)) xs

def listEquiv (xs ys : List M) : Prop :=
  ∀ m : M, parity m xs = parity m ys

theorem parity_append (m : M) (xs ys : List M) :
    parity m (xs ++ ys) = xor (parity m xs) (parity m ys) :=
  xorList_append _ xs ys

private theorem mem_of_parity_true {m : M} {xs : List M} (h : parity m xs = true) : m ∈ xs := by
  induction xs with
  | nil => simp [parity, xorList] at h
  | cons x xs' ih =>
    simp only [parity, xorList] at h
    by_cases hxm : x = m
    · rw [hxm]; exact List.Mem.head xs'
    · have hd : decide (x = m) = false := decide_eq_false hxm
      rw [hd] at h
      simp only [Bool.false_xor] at h
      exact List.Mem.tail x (ih h)

private theorem split_of_mem {a : M} {xs : List M} (h : a ∈ xs) :
    ∃ l1 l2 : List M, xs = l1 ++ a :: l2 := by
  induction xs with
  | nil => cases h
  | cons x xs' ih =>
    cases h with
    | head => exact ⟨[], xs', rfl⟩
    | tail _ htl =>
      obtain ⟨l1, l2, rfl⟩ := ih htl
      exact ⟨x :: l1, l2, rfl⟩

theorem xorList_eq_false_of_parity_false (f : M → Bool) :
    ∀ n : Nat, ∀ xs : List M, xs.length ≤ n → (∀ m, parity m xs = false) → xorList f xs = false := by
  intro n
  induction n with
  | zero =>
    intro xs hlen _
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro xs hlen hpar
    cases xs with
    | nil => rfl
    | cons a xs' =>
      have ha0 : parity a (a :: xs') = false := hpar a
      have ha_mem : parity a xs' = true := by
        change xor (decide (a = a)) (parity a xs') = false at ha0
        rw [decide_eq_true rfl] at ha0
        cases h : parity a xs' with
        | true => rfl
        | false => rw [h] at ha0; cases ha0
      obtain ⟨l1, l2, rfl⟩ := split_of_mem (mem_of_parity_true ha_mem)
      have hlen' : (l1 ++ l2).length ≤ k := by
        simp only [List.length_cons, List.length_append] at hlen ⊢
        omega
      have hpar' : ∀ m, parity m (l1 ++ l2) = false := by
        intro m
        have hm := hpar m
        change xor (decide (a = m)) (parity m (l1 ++ a :: l2)) = false at hm
        rw [parity_append] at hm
        change xor (decide (a = m)) (xor (parity m l1) (xor (decide (a = m)) (parity m l2))) = false at hm
        rw [parity_append]
        revert hm
        cases decide (a = m) <;> cases parity m l1 <;> cases parity m l2 <;> decide
      have hrec := ih (l1 ++ l2) hlen' hpar'
      change xor (f a) (xorList f (l1 ++ a :: l2)) = false
      rw [xorList_append] at hrec ⊢
      change xor (f a) (xor (xorList f l1) (xor (f a) (xorList f l2))) = false
      revert hrec
      cases f a <;> cases xorList f l1 <;> cases xorList f l2 <;> decide

theorem xorList_congr (f : M → Bool) {xs ys : List M} (h : listEquiv xs ys) :
    xorList f xs = xorList f ys := by
  have hxy : ∀ m, parity m (xs ++ ys) = false := by
    intro m
    rw [parity_append, h m, xor_self]
  have hf := xorList_eq_false_of_parity_false f (xs ++ ys).length (xs ++ ys) (Nat.le_refl _) hxy
  rw [xorList_append, xor_eq_false_iff] at hf
  exact hf

theorem xorList_false {A : Type} (xs : List A) : xorList (fun _ => false) xs = false := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [xorList, Bool.false_xor, ih]

private theorem xorList_xor {A : Type} (f g : A → Bool) (xs : List A) :
    xorList (fun a => xor (f a) (g a)) xs = xor (xorList f xs) (xorList g xs) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [xorList, ih]
    cases f a <;> cases g a <;> cases xorList f as <;> cases xorList g as <;> rfl

theorem xorList_swap {A B : Type} (g : A → B → Bool) (xs : List A) (ys : List B) :
    xorList (fun a => xorList (fun b => g a b) ys) xs =
    xorList (fun b => xorList (fun a => g a b) xs) ys := by
  induction xs with
  | nil =>
    simp only [xorList]
    exact (xorList_false ys).symm
  | cons a as iha =>
    simp only [xorList, iha, xorList_xor]

theorem xorList_filterMap {A B : Type} (f : A → Option B) (g : B → Bool) (xs : List A) :
    xorList g (xs.filterMap f) =
    xorList (fun a => match f a with | none => false | some b => g b) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, xorList]
    cases f a with
    | none => simp [ih]
    | some b => simp [xorList, ih]

theorem xorList_flatMap {A B : Type} (f : A → List B) (g : B → Bool) (xs : List A) :
    xorList g (xs.flatMap f) = xorList (fun a => xorList g (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, xorList_append, xorList, ih]

end Base

def Carrier (M : Type) : Type := Quot (listEquiv (M := M))

section RingInst

variable {M : Type} [PartialCommMonoid M]

noncomputable def coeff (x : Carrier M) (m : M) : Bool :=
  Quot.lift (fun xs => parity m xs) (fun _ _ h => h m) x

omit [PartialCommMonoid M] in
theorem ext {x y : Carrier M} (h : ∀ m, coeff x m = coeff y m) : x = y := by
  induction x using Quot.ind with
  | _ xs =>
    induction y using Quot.ind with
    | _ ys =>
      exact Quot.sound h

def zero : Carrier M := Quot.mk _ []

def one : Carrier M := Quot.mk _ [PartialCommMonoid.one]

def monomial (m : M) : Carrier M := Quot.mk _ [m]

omit [PartialCommMonoid M] in
theorem coeff_zero (m : M) : coeff (zero (M := M)) m = false := rfl

omit [PartialCommMonoid M] in
theorem coeff_monomial (a m : M) : coeff (monomial a) m = decide (a = m) := by
  simp [coeff, monomial, parity, xorList]

omit [PartialCommMonoid M] in
theorem coeff_monomial_self (a : M) : coeff (monomial a) a = true := by
  rw [coeff_monomial, decide_eq_true rfl]

def quotLift2 {α β γ : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (h2 : ∀ a b1 b2, rb b1 b2 → f a b1 = f a b2)
    (h1 : ∀ a1 a2 b, ra a1 a2 → f a1 b = f a2 b) :
    Quot ra → Quot rb → γ :=
  Quot.lift (fun a => Quot.lift (f a) (h2 a))
    (fun a1 a2 ha => funext fun qb =>
      @Quot.ind β rb (fun q => Quot.lift (f a1) (h2 a1) q = Quot.lift (f a2) (h2 a2) q)
        (fun b => h1 a1 a2 b ha) qb)

def add : Carrier M → Carrier M → Carrier M :=
  quotLift2 (fun xs ys => Quot.mk _ (xs ++ ys))
    (fun xs ys1 ys2 h => Quot.sound fun m => by rw [parity_append, parity_append, h m])
    (fun xs1 xs2 ys h => Quot.sound fun m => by rw [parity_append, parity_append, h m])

omit [PartialCommMonoid M] in
theorem coeff_add (x y : Carrier M) (m : M) :
    coeff (add x y) m = xor (coeff x m) (coeff y m) := by
  induction x using Quot.ind with
  | _ xs =>
    induction y using Quot.ind with
    | _ ys =>
      exact parity_append m xs ys

def listMul (xs ys : List M) : List M :=
  xs.flatMap (fun a => ys.filterMap (fun b => PartialCommMonoid.pmul a b))

theorem parity_listMul (m : M) (xs ys : List M) :
    parity m (listMul xs ys) =
    xorList (fun a => xorList (fun b => decide (PartialCommMonoid.pmul a b = some m)) ys) xs := by
  unfold parity listMul
  rw [xorList_flatMap]
  congr 1
  funext a
  rw [xorList_filterMap]
  congr 1
  funext b
  cases PartialCommMonoid.pmul a b with
  | none => simp
  | some c => simp

def mul : Carrier M → Carrier M → Carrier M :=
  quotLift2 (fun xs ys => Quot.mk _ (listMul xs ys))
    (fun xs ys1 ys2 h => Quot.sound fun m => by
      rw [parity_listMul, parity_listMul]
      congr 1
      funext a
      exact xorList_congr _ h)
    (fun xs1 xs2 ys h => Quot.sound fun m => by
      rw [parity_listMul, parity_listMul]
      exact xorList_congr _ h)

theorem mul_monomial (a b : M) :
    mul (monomial a) (monomial b) =
    match PartialCommMonoid.pmul a b with
    | none => zero
    | some c => monomial c := by
  apply ext
  intro m
  change parity m (listMul [a] [b]) = _
  rw [parity_listMul]
  simp only [xorList, Bool.xor_false]
  cases h : PartialCommMonoid.pmul a b with
  | none => simp [coeff_zero]
  | some c => simp [coeff_monomial]

instance instCommRing : CommRing (Carrier M) where
  zero := zero
  one := one
  add := add
  neg := id
  mul := mul
  add_assoc := fun a b c => ext fun m => by simp [coeff_add]
  zero_add := fun a => ext fun m => by simp [coeff_add, coeff_zero]
  add_zero := fun a => ext fun m => by simp [coeff_add, coeff_zero]
  add_left_neg := fun a => ext fun m => by simp [coeff_add, coeff_zero]
  add_comm := fun a b => ext fun m => by simp [coeff_add, xor_comm]
  mul_assoc := fun a b c => by
    induction a using Quot.ind with
    | _ xs =>
      induction b using Quot.ind with
      | _ ys =>
        induction c using Quot.ind with
        | _ zs =>
          apply Quot.sound
          intro m
          rw [parity_listMul, parity_listMul]
          unfold listMul
          rw [xorList_flatMap]
          have hL : ∀ x : M,
              xorList (fun ab => xorList (fun z => decide (PartialCommMonoid.pmul ab z = some m)) zs)
                (ys.filterMap (fun y => PartialCommMonoid.pmul x y)) =
              xorList (fun y => xorList (fun z =>
                decide ((PartialCommMonoid.pmul x y).bind (fun xy => PartialCommMonoid.pmul xy z) = some m)) zs) ys := by
            intro x
            rw [xorList_filterMap]
            congr 1; funext y
            cases PartialCommMonoid.pmul x y with
            | none =>
              simp only [Option.bind_none]
              have hff : (fun _ : M => decide (none = some m)) = (fun _ : M => false) := by
                funext _; exact decide_eq_false (by intro h; cases h)
              rw [hff]
              exact (xorList_false zs).symm
            | some xy => simp
          have hR : ∀ x : M,
              xorList (fun yz => decide (PartialCommMonoid.pmul x yz = some m))
                (ys.flatMap (fun y => zs.filterMap (fun z => PartialCommMonoid.pmul y z))) =
              xorList (fun y => xorList (fun z =>
                decide ((PartialCommMonoid.pmul y z).bind (fun yz => PartialCommMonoid.pmul x yz) = some m)) zs) ys := by
            intro x
            rw [xorList_flatMap]
            congr 1; funext y
            rw [xorList_filterMap]
            congr 1; funext z
            cases PartialCommMonoid.pmul y z with
            | none => simp
            | some yz => simp
          have hEq : (fun x => xorList (fun ab => xorList (fun z => decide (PartialCommMonoid.pmul ab z = some m)) zs)
              (ys.filterMap (fun y => PartialCommMonoid.pmul x y))) =
            (fun x => xorList (fun yz => decide (PartialCommMonoid.pmul x yz = some m))
              (ys.flatMap (fun y => zs.filterMap (fun z => PartialCommMonoid.pmul y z)))) := by
            funext x
            rw [hL x, hR x]
            congr 1; funext y; congr 1; funext z
            rw [PartialCommMonoid.pmul_assoc]
          rw [hEq]
  one_mul := fun a => by
    induction a using Quot.ind with
    | _ xs =>
      apply Quot.sound; intro m
      rw [parity_listMul]
      simp only [xorList, Bool.xor_false]
      unfold parity
      congr 1; funext b
      rw [PartialCommMonoid.pmul_comm, PartialCommMonoid.pmul_one]
      simp
  mul_one := fun a => by
    induction a using Quot.ind with
    | _ xs =>
      apply Quot.sound; intro m
      rw [parity_listMul]
      unfold parity
      congr 1; funext b
      simp only [xorList, Bool.xor_false, PartialCommMonoid.pmul_one]
      simp
  mul_comm := fun a b => by
    induction a using Quot.ind with
    | _ xs =>
      induction b using Quot.ind with
      | _ ys =>
        apply Quot.sound; intro m
        rw [parity_listMul, parity_listMul, xorList_swap]
        congr 1; funext y; congr 1; funext x
        rw [PartialCommMonoid.pmul_comm]
  left_distrib := fun a b c => by
    induction a using Quot.ind with
    | _ xs =>
      induction b using Quot.ind with
      | _ ys =>
        induction c using Quot.ind with
        | _ zs =>
          apply Quot.sound; intro m
          rw [parity_append, parity_listMul, parity_listMul, parity_listMul]
          have h : ∀ x : M,
              xorList (fun y => decide (PartialCommMonoid.pmul x y = some m)) (ys ++ zs) =
              xor (xorList (fun y => decide (PartialCommMonoid.pmul x y = some m)) ys)
                  (xorList (fun z => decide (PartialCommMonoid.pmul x z = some m)) zs) :=
            fun x => xorList_append _ ys zs
          induction xs with
          | nil => simp [xorList]
          | cons x xs' ih =>
            simp only [xorList, h x, ih]
            cases xorList (fun y => decide (PartialCommMonoid.pmul x y = some m)) ys <;>
            cases xorList (fun z => decide (PartialCommMonoid.pmul x z = some m)) zs <;>
            cases xorList (fun a => xorList (fun y => decide (PartialCommMonoid.pmul a y = some m)) ys) xs' <;>
            cases xorList (fun a => xorList (fun z => decide (PartialCommMonoid.pmul a z = some m)) zs) xs' <;> rfl

end RingInst

end F2MonoidRing

/-! ## Section 6: Theorem 2 — Krull Dimension Cannot Be Dropped (Dyadic Chain Ring) -/

namespace DyadicChain

structure DyadicRaw where
  num : Nat
  exp : Nat
  lt : num < 2 ^ exp

def dyadicEq (p q : DyadicRaw) : Prop :=
  p.num * 2 ^ q.exp = q.num * 2 ^ p.exp

def Dyadic : Type := Quot dyadicEq

def mkDyadic (num exp : Nat) (h : num < 2 ^ exp) : Dyadic :=
  Quot.mk dyadicEq ⟨num, exp, h⟩

def dyadicZero : Dyadic := mkDyadic 0 0 (by decide)

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k' ih => rw [Nat.pow_succ]; omega

theorem mul_pow2_cancel {a b k : Nat} (h : a * 2 ^ k = b * 2 ^ k) : a = b :=
  Nat.eq_of_mul_eq_mul_right (pow2_pos k) h

def dyadicAddRaw (p q : DyadicRaw) : Option Dyadic :=
  if h : p.num * 2 ^ q.exp + q.num * 2 ^ p.exp < 2 ^ (p.exp + q.exp) then
    some (mkDyadic (p.num * 2 ^ q.exp + q.num * 2 ^ p.exp) (p.exp + q.exp) h)
  else
    none

private theorem dyadicAddRaw_congr_right (p q1 q2 : DyadicRaw) (hq : dyadicEq q1 q2) :
    dyadicAddRaw p q1 = dyadicAddRaw p q2 := by
  have hmul : (p.num * 2 ^ q1.exp + q1.num * 2 ^ p.exp) * 2 ^ (p.exp + q2.exp) =
      (p.num * 2 ^ q2.exp + q2.num * 2 ^ p.exp) * 2 ^ (p.exp + q1.exp) := by
    have hq' : q1.num * 2 ^ q2.exp = q2.num * 2 ^ q1.exp := hq
    rw [Nat.pow_add, Nat.pow_add, Nat.right_distrib, Nat.right_distrib]
    have t1 : p.num * 2 ^ q1.exp * (2 ^ p.exp * 2 ^ q2.exp) =
        p.num * 2 ^ q2.exp * (2 ^ p.exp * 2 ^ q1.exp) := by
      ac_rfl
    have t2 : q1.num * 2 ^ p.exp * (2 ^ p.exp * 2 ^ q2.exp) =
        q2.num * 2 ^ p.exp * (2 ^ p.exp * 2 ^ q1.exp) := by
      have step1 : q1.num * 2 ^ p.exp * (2 ^ p.exp * 2 ^ q2.exp) =
          (q1.num * 2 ^ q2.exp) * (2 ^ p.exp * 2 ^ p.exp) := by ac_rfl
      have step2 : q2.num * 2 ^ p.exp * (2 ^ p.exp * 2 ^ q1.exp) =
          (q2.num * 2 ^ q1.exp) * (2 ^ p.exp * 2 ^ p.exp) := by ac_rfl
      rw [step1, step2, hq']
    rw [t1, t2]
  have hiff : (p.num * 2 ^ q1.exp + q1.num * 2 ^ p.exp < 2 ^ (p.exp + q1.exp)) ↔
      (p.num * 2 ^ q2.exp + q2.num * 2 ^ p.exp < 2 ^ (p.exp + q2.exp)) := by
    constructor
    · intro h1
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (pow2_pos (p.exp + q2.exp))
      rw [hmul, Nat.mul_comm (2 ^ (p.exp + q1.exp))] at h2
      exact Nat.lt_of_mul_lt_mul_right h2
    · intro h2
      have h1 := Nat.mul_lt_mul_of_pos_right h2 (pow2_pos (p.exp + q1.exp))
      rw [← hmul, Nat.mul_comm (2 ^ (p.exp + q2.exp))] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
  unfold dyadicAddRaw
  split
  · rename_i h1
    split
    · rename_i h2
      exact congrArg some (Quot.sound hmul)
    · rename_i h2
      exact False.elim (h2 (hiff.mp h1))
  · rename_i h1
    split
    · rename_i h2
      exact False.elim (h1 (hiff.mpr h2))
    · rfl

private theorem dyadicAddRaw_comm (p q : DyadicRaw) :
    dyadicAddRaw p q = dyadicAddRaw q p := by
  have hsum : p.num * 2 ^ q.exp + q.num * 2 ^ p.exp = q.num * 2 ^ p.exp + p.num * 2 ^ q.exp :=
    Nat.add_comm _ _
  have hexp : p.exp + q.exp = q.exp + p.exp := Nat.add_comm _ _
  unfold dyadicAddRaw
  split
  · rename_i h1
    split
    · rename_i h2
      apply congrArg some
      apply Quot.sound
      change (p.num * 2 ^ q.exp + q.num * 2 ^ p.exp) * 2 ^ (q.exp + p.exp) =
        (q.num * 2 ^ p.exp + p.num * 2 ^ q.exp) * 2 ^ (p.exp + q.exp)
      rw [hsum, hexp]
    · rename_i h2
      exfalso; apply h2; rw [← hsum, ← hexp]; exact h1
  · rename_i h1
    split
    · rename_i h2
      exfalso; apply h1; rw [hsum, hexp]; exact h2
    · rfl

def dyadicAdd : Dyadic → Dyadic → Option Dyadic :=
  F2MonoidRing.quotLift2 dyadicAddRaw
    dyadicAddRaw_congr_right
    (fun p1 p2 q hp => by
      rw [dyadicAddRaw_comm p1 q, dyadicAddRaw_comm p2 q]
      exact dyadicAddRaw_congr_right q p1 p2 hp)

instance instPartialCommMonoidDyadic : PartialCommMonoid Dyadic where
  one := dyadicZero
  pmul := dyadicAdd
  pmul_comm := fun a b => by
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q => exact dyadicAddRaw_comm p q
  pmul_one := fun a => by
    induction a using Quot.ind with
    | _ p =>
      change dyadicAddRaw p ⟨0, 0, by decide⟩ = some (Quot.mk dyadicEq p)
      unfold dyadicAddRaw
      split
      · apply congrArg some
        apply Quot.sound
        change (p.num * 2 ^ 0 + 0 * 2 ^ p.exp) * 2 ^ p.exp = p.num * 2 ^ (p.exp + 0)
        simp
      · rename_i hneg
        exfalso; apply hneg; simpa using p.lt
  pmul_assoc := fun a b c => by
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q =>
        induction c using Quot.ind with
        | _ r =>
          change (dyadicAddRaw p q).bind (fun pq => dyadicAdd pq (Quot.mk dyadicEq r)) =
            (dyadicAddRaw q r).bind (fun qr => dyadicAdd (Quot.mk dyadicEq p) qr)
          let S3 := p.num * 2 ^ q.exp * 2 ^ r.exp + q.num * 2 ^ p.exp * 2 ^ r.exp + r.num * 2 ^ p.exp * 2 ^ q.exp
          let E3 := 2 ^ (p.exp + q.exp + r.exp)
          have hS3L : (p.num * 2 ^ q.exp + q.num * 2 ^ p.exp) * 2 ^ r.exp + r.num * 2 ^ (p.exp + q.exp) = S3 := by
            simp only [S3, Nat.right_distrib, Nat.pow_add, Nat.mul_assoc]
          have hS3R : p.num * 2 ^ (q.exp + r.exp) + (q.num * 2 ^ r.exp + r.num * 2 ^ q.exp) * 2 ^ p.exp = S3 := by
            simp only [S3, Nat.right_distrib, Nat.pow_add]
            have t1 : p.num * (2 ^ q.exp * 2 ^ r.exp) = p.num * 2 ^ q.exp * 2 ^ r.exp :=
              (Nat.mul_assoc _ _ _).symm
            have t2 : q.num * 2 ^ r.exp * 2 ^ p.exp = q.num * 2 ^ p.exp * 2 ^ r.exp := by
              rw [Nat.mul_assoc, Nat.mul_comm (2 ^ r.exp), ← Nat.mul_assoc]
            have t3 : r.num * 2 ^ q.exp * 2 ^ p.exp = r.num * 2 ^ p.exp * 2 ^ q.exp := by
              rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q.exp), ← Nat.mul_assoc]
            rw [t1, t2, t3, Nat.add_assoc]
          have hE3R : 2 ^ (p.exp + (q.exp + r.exp)) = E3 := by
            simp only [E3, Nat.add_assoc]
          by_cases htot : S3 < E3
          · have hpq : p.num * 2 ^ q.exp + q.num * 2 ^ p.exp < 2 ^ (p.exp + q.exp) := by
              have h1 : (p.num * 2 ^ q.exp + q.num * 2 ^ p.exp) * 2 ^ r.exp < 2 ^ (p.exp + q.exp) * 2 ^ r.exp := by
                rw [← Nat.pow_add]
                exact Nat.lt_of_le_of_lt (by rw [← hS3L]; exact Nat.le_add_right _ _) htot
              exact Nat.lt_of_mul_lt_mul_right h1
            have hqr : q.num * 2 ^ r.exp + r.num * 2 ^ q.exp < 2 ^ (q.exp + r.exp) := by
              have h1 : (q.num * 2 ^ r.exp + r.num * 2 ^ q.exp) * 2 ^ p.exp < 2 ^ (q.exp + r.exp) * 2 ^ p.exp := by
                rw [Nat.mul_comm (2 ^ (q.exp + r.exp)), ← Nat.pow_add, hE3R]
                exact Nat.lt_of_le_of_lt (by rw [← hS3R]; exact Nat.le_add_left _ _) htot
              exact Nat.lt_of_mul_lt_mul_right h1
            have hL1 : dyadicAddRaw p q = some (mkDyadic (p.num * 2 ^ q.exp + q.num * 2 ^ p.exp) (p.exp + q.exp) hpq) := by
              unfold dyadicAddRaw; split; · rfl
              · exfalso; contradiction
            have hR1 : dyadicAddRaw q r = some (mkDyadic (q.num * 2 ^ r.exp + r.num * 2 ^ q.exp) (q.exp + r.exp) hqr) := by
              unfold dyadicAddRaw; split; · rfl
              · exfalso; contradiction
            rw [hL1, hR1]
            simp only [Option.bind_some]
            change dyadicAddRaw ⟨p.num * 2 ^ q.exp + q.num * 2 ^ p.exp, p.exp + q.exp, hpq⟩ r =
              dyadicAddRaw p ⟨q.num * 2 ^ r.exp + r.num * 2 ^ q.exp, q.exp + r.exp, hqr⟩
            unfold dyadicAddRaw
            split
            · split
              · apply congrArg some
                apply Quot.sound
                change ((p.num * 2 ^ q.exp + q.num * 2 ^ p.exp) * 2 ^ r.exp + r.num * 2 ^ (p.exp + q.exp)) * 2 ^ (p.exp + (q.exp + r.exp)) =
                  (p.num * 2 ^ (q.exp + r.exp) + (q.num * 2 ^ r.exp + r.num * 2 ^ q.exp) * 2 ^ p.exp) * 2 ^ (p.exp + q.exp + r.exp)
                rw [hS3L, hS3R, hE3R]
              · rename_i hneg; exfalso; apply hneg; rw [hS3R, hE3R]; exact htot
            · rename_i hneg; exfalso; apply hneg; rw [hS3L]; exact htot
          · have hleft : (dyadicAddRaw p q).bind (fun pq => dyadicAdd pq (Quot.mk dyadicEq r)) = none := by
              unfold dyadicAddRaw
              split
              · rename_i hpq
                simp only [Option.bind_some]
                change dyadicAddRaw ⟨p.num * 2 ^ q.exp + q.num * 2 ^ p.exp, p.exp + q.exp, hpq⟩ r = none
                unfold dyadicAddRaw
                split
                · rename_i hpos; exfalso; apply htot; rw [← hS3L]; exact hpos
                · rfl
              · rfl
            have hright : (dyadicAddRaw q r).bind (fun qr => dyadicAdd (Quot.mk dyadicEq p) qr) = none := by
              unfold dyadicAddRaw
              split
              · rename_i hqr
                simp only [Option.bind_some]
                change dyadicAddRaw p ⟨q.num * 2 ^ r.exp + r.num * 2 ^ q.exp, q.exp + r.exp, hqr⟩ = none
                unfold dyadicAddRaw
                split
                · rename_i hpos; exfalso; apply htot; rw [← hS3R, ← hE3R]; exact hpos
                · rfl
              · rfl
            rw [hleft, hright]

abbrev R0 : Type := F2MonoidRing.Carrier Dyadic

/-- The unique maximal/prime ideal m0 of R0: elements with zero constant term. -/
def m0 : Ideal R0 where
  carrier := fun f => F2MonoidRing.coeff f dyadicZero = false
  zero_mem := rfl
  add_mem := by
    intro a b ha hb
    change F2MonoidRing.coeff (F2MonoidRing.add a b) dyadicZero = false
    rw [F2MonoidRing.coeff_add, ha, hb]
    rfl
  mul_mem := by
    intro r a ha
    induction r using Quot.ind with
    | _ xs =>
      induction a using Quot.ind with
      | _ ys =>
        change F2MonoidRing.parity dyadicZero (F2MonoidRing.listMul xs ys) = false
        rw [F2MonoidRing.parity_listMul]
        have hzero : ∀ u v : Dyadic,
            PartialCommMonoid.pmul u v = some dyadicZero → u = dyadicZero ∧ v = dyadicZero := by
          intro u v huv
          induction u using Quot.ind with
          | _ p =>
            induction v using Quot.ind with
            | _ q =>
              change dyadicAddRaw p q = some dyadicZero at huv
              unfold dyadicAddRaw at huv
              split at huv
              · rename_i hlt
                injection huv with heq
                -- From eq in Quot dyadicEq, p.num * 2^q.exp + q.num * 2^p.exp = 0
                have hrel : ∀ x y : DyadicRaw, Quot.mk dyadicEq x = Quot.mk dyadicEq y → dyadicEq x y := by
                  intro x y hxy
                  let f : Dyadic → Prop := Quot.lift (fun z => dyadicEq x z) (fun z1 z2 hz => propext ⟨
                    fun hxz => mul_pow2_cancel (k := z1.exp) (by
                      have h1 : x.num * 2 ^ z1.exp * 2 ^ z2.exp = z1.num * 2 ^ x.exp * 2 ^ z2.exp :=
                        congrArg (· * 2 ^ z2.exp) hxz
                      have h2 : z1.num * 2 ^ z2.exp * 2 ^ x.exp = z2.num * 2 ^ z1.exp * 2 ^ x.exp :=
                        congrArg (· * 2 ^ x.exp) hz
                      calc x.num * 2 ^ z2.exp * 2 ^ z1.exp
                          = x.num * 2 ^ z1.exp * 2 ^ z2.exp := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ z2.exp), ← Nat.mul_assoc]
                        _ = z1.num * 2 ^ x.exp * 2 ^ z2.exp := h1
                        _ = z1.num * 2 ^ z2.exp * 2 ^ x.exp := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ x.exp), ← Nat.mul_assoc]
                        _ = z2.num * 2 ^ z1.exp * 2 ^ x.exp := h2
                        _ = z2.num * 2 ^ x.exp * 2 ^ z1.exp := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ z1.exp), ← Nat.mul_assoc]),
                    fun hxz => mul_pow2_cancel (k := z2.exp) (by
                      have h1 : x.num * 2 ^ z2.exp * 2 ^ z1.exp = z2.num * 2 ^ x.exp * 2 ^ z1.exp :=
                        congrArg (· * 2 ^ z1.exp) hxz
                      have h2 : z1.num * 2 ^ z2.exp * 2 ^ x.exp = z2.num * 2 ^ z1.exp * 2 ^ x.exp :=
                        congrArg (· * 2 ^ x.exp) hz
                      calc x.num * 2 ^ z1.exp * 2 ^ z2.exp
                          = x.num * 2 ^ z2.exp * 2 ^ z1.exp := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ z1.exp), ← Nat.mul_assoc]
                        _ = z2.num * 2 ^ x.exp * 2 ^ z1.exp := h1
                        _ = z2.num * 2 ^ z1.exp * 2 ^ x.exp := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ x.exp), ← Nat.mul_assoc]
                        _ = z1.num * 2 ^ z2.exp * 2 ^ x.exp := h2.symm
                        _ = z1.num * 2 ^ x.exp * 2 ^ z2.exp := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ z2.exp), ← Nat.mul_assoc])⟩)
                  have hxx : f (Quot.mk dyadicEq x) := rfl
                  rw [hxy] at hxx
                  exact hxx
                have heq0 := hrel _ _ heq
                change (p.num * 2 ^ q.exp + q.num * 2 ^ p.exp) * 2 ^ 0 = 0 * 2 ^ (p.exp + q.exp) at heq0
                simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_mul] at heq0
                have hp0 : p.num = 0 := by
                  have := Nat.eq_zero_of_add_eq_zero_right heq0
                  rcases Nat.mul_eq_zero.mp this with h0 | h0
                  · exact h0
                  · exfalso; have := pow2_pos q.exp; omega
                have hq0 : q.num = 0 := by
                  have := Nat.eq_zero_of_add_eq_zero_left heq0
                  rcases Nat.mul_eq_zero.mp this with h0 | h0
                  · exact h0
                  · exfalso; have := pow2_pos p.exp; omega
                constructor
                · apply Quot.sound; change p.num * 2 ^ 0 = 0 * 2 ^ p.exp; simp [hp0]
                · apply Quot.sound; change q.num * 2 ^ 0 = 0 * 2 ^ q.exp; simp [hq0]
              · cases huv
        open Classical in
        have hinner : ∀ u : Dyadic,
            F2MonoidRing.xorList (fun v => decide (PartialCommMonoid.pmul u v = some dyadicZero)) ys = false := by
          intro u
          by_cases hu : u = dyadicZero
          · subst hu
            have hconv : (fun v => decide (PartialCommMonoid.pmul dyadicZero v = some dyadicZero)) =
                (fun v => decide (v = dyadicZero)) := by
              funext v
              rw [PartialCommMonoid.pmul_comm]
              have hone : PartialCommMonoid.pmul v dyadicZero = some v := PartialCommMonoid.pmul_one v
              rw [hone]
              by_cases hv : v = dyadicZero
              · subst hv; rw [decide_eq_true rfl, decide_eq_true rfl]
              · rw [decide_eq_false (fun h => hv (Option.some.inj h)), decide_eq_false hv]
            rw [hconv]
            exact ha
          · have hconv : (fun v => decide (PartialCommMonoid.pmul u v = some dyadicZero)) = fun _ => false := by
              funext v
              exact decide_eq_false (fun h => hu (hzero u v h).1)
            rw [hconv]
            exact F2MonoidRing.xorList_false ys
        induction xs with
        | nil => rfl
        | cons u xs' ih =>
          simp only [F2MonoidRing.xorList, hinner u, Bool.false_xor, ih]

/-- Product ring R0 x F2 with nontrivial finite-type torsion theory tau_prod:
    Gabriel filter generated by the single principal ideal R0 x {0}. -/
abbrev RProd : Type := R0 × Bool

instance instCommRingRProd : CommRing RProd where
  zero := (CommRing.zero, false)
  one := (CommRing.one, true)
  add := fun a b => (CommRing.add a.1 b.1, xor a.2 b.2)
  neg := id
  mul := fun a b => (CommRing.mul a.1 b.1, a.2 && b.2)
  add_assoc := fun a b c => Prod.ext (CommRing.add_assoc _ _ _) (F2MonoidRing.xor_assoc _ _ _)
  zero_add := fun a => Prod.ext (CommRing.zero_add _) (by cases a.2 <;> rfl)
  add_zero := fun a => Prod.ext (CommRing.add_zero _) (by cases a.2 <;> rfl)
  add_left_neg := fun a => Prod.ext (CommRing.add_left_neg _) (F2MonoidRing.xor_self _)
  add_comm := fun a b => Prod.ext (CommRing.add_comm _ _) (F2MonoidRing.xor_comm _ _)
  mul_assoc := fun a b c => Prod.ext (CommRing.mul_assoc _ _ _) (Bool.and_assoc _ _ _)
  one_mul := fun a => Prod.ext (CommRing.one_mul _) (Bool.true_and _)
  mul_one := fun a => Prod.ext (CommRing.mul_one _) (Bool.and_true _)
  mul_comm := fun a b => Prod.ext (CommRing.mul_comm _ _) (Bool.and_comm _ _)
  left_distrib := fun a b c => Prod.ext (CommRing.left_distrib _ _ _)
    (by cases a.2 <;> cases b.2 <;> cases c.2 <;> rfl)

/-- The Gabriel filter on R0 x F2 generated by (1, 0): I in F <-> (1, 0) in I. -/
def prodFilter : GabrielFilter RProd where
  mem := fun I => I.carrier (CommRing.one, false)
  top_mem := trivial
  upward := fun hI hle => hle _ hI
  trans := fun {I J} hJ hcol => by
    have h1 := hcol (CommRing.one, false) hJ
    change I.carrier (CommRing.mul (CommRing.one, false) (CommRing.one, false)) at h1
    have heq : CommRing.mul ((CommRing.one : R0), false) (CommRing.one, false) = (CommRing.one, false) :=
      Prod.ext (CommRing.one_mul _) rfl
    rw [heq] at h1
    exact h1

theorem prodFilter_isFiniteType : prodFilter.IsFiniteType := by
  intro I hI
  refine ⟨Ideal.ofList [(CommRing.one, false)], ⟨[(CommRing.one, false)], rfl⟩, ?_, ?_⟩
  · exact Ideal.mem_ofList_of_mem (List.Mem.head [])
  · apply Ideal.ofList_le
    intro a ha
    cases ha with
    | head => exact hI
    | tail _ h => cases h

theorem prodFilter_tauIdeal_iff (x : RProd) :
    prodFilter.tauIdeal.carrier x ↔ x.1 = CommRing.zero := by
  constructor
  · intro hx
    change CommRing.mul ((CommRing.one : R0), false) x = (CommRing.zero, false) at hx
    have h1 : CommRing.mul (CommRing.one : R0) x.1 = CommRing.zero := congrArg Prod.fst hx
    rwa [CommRing.one_mul] at h1
  · intro hx
    change (CommRing.mul (CommRing.one : R0) x.1, false && x.2) = (CommRing.zero, false)
    exact Prod.ext (by rw [CommRing.one_mul, hx]) rfl

theorem prodFilter_tauIdeal_nontrivial :
    prodFilter.tauIdeal.carrier (CommRing.zero, true) ∧
    ((CommRing.zero, true) : RProd) ≠ CommRing.zero := by
  refine ⟨(prodFilter_tauIdeal_iff _).mpr rfl, fun h => ?_⟩
  have h2 := congrArg Prod.snd h
  cases h2

/-- Dyadic powers: e_k = x^{1 / 2^k} in R0. -/
theorem lt_pow2 (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k' ih =>
    rw [Nat.pow_succ]
    have h1 := pow2_pos k'
    omega

theorem dyadicPow_npow (k : Nat) :
    ∀ n : Nat, (hn : n < 2 ^ (k + 1)) →
      CommRing.npow (F2MonoidRing.monomial (mkDyadic 1 (k + 1) (by
        have := lt_pow2 (k + 1); omega))) n =
      F2MonoidRing.monomial (mkDyadic n (k + 1) hn) := by
  intro n
  induction n with
  | zero =>
    intro hn
    apply F2MonoidRing.ext; intro m
    change F2MonoidRing.coeff F2MonoidRing.one m = _
    simp only [F2MonoidRing.one, F2MonoidRing.monomial, F2MonoidRing.coeff, F2MonoidRing.parity,
      F2MonoidRing.xorList, Bool.xor_false]
    have heq : (PartialCommMonoid.one : Dyadic) = mkDyadic 0 (k + 1) hn := by
      apply Quot.sound; change 0 * 2 ^ (k + 1) = 0 * 2 ^ 0; simp
    rw [heq]
  | succ n' ih =>
    intro hn
    simp only [CommRing.npow]
    rw [ih (Nat.lt_of_succ_lt hn)]
    change F2MonoidRing.mul (F2MonoidRing.monomial _) (F2MonoidRing.monomial _) = _
    rw [F2MonoidRing.mul_monomial]
    have hadd : PartialCommMonoid.pmul
        (mkDyadic 1 (k + 1) (by have := lt_pow2 (k + 1); omega))
        (mkDyadic n' (k + 1) (Nat.lt_of_succ_lt hn)) =
        some (mkDyadic (n' + 1) (k + 1) hn) := by
      change dyadicAddRaw ⟨1, k + 1, _⟩ ⟨n', k + 1, _⟩ = some _
      unfold dyadicAddRaw
      have hsum : 1 * 2 ^ (k + 1) + n' * 2 ^ (k + 1) < 2 ^ (k + 1 + (k + 1)) := by
        rw [Nat.pow_add 2 (k + 1) (k + 1), ← Nat.right_distrib]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (pow2_pos (k + 1))
      split
      · apply congrArg some
        apply Quot.sound
        change (1 * 2 ^ (k + 1) + n' * 2 ^ (k + 1)) * 2 ^ (k + 1) = (n' + 1) * 2 ^ (k + 1 + (k + 1))
        rw [Nat.pow_add 2 (k + 1) (k + 1), ← Nat.right_distrib, Nat.add_comm 1 n', Nat.mul_assoc]
      · exfalso; contradiction
    rw [hadd]

/-- Theorem 2: Over R = R0 x F2 with the nontrivial finite-type Gabriel filter prodFilter,
    the tau-pure prime radical N_tau(R) is NOT tau-nilpotent (and R fails ACC on tau-pure
    annihilators). Thus Krull dimension cannot be dropped even for finite-type FIS-invariant
    torsion theories on commutative rings. -/
theorem counterexample_not_tauNilpotent :
    ¬ prodFilter.IsTauNilpotent prodFilter.tauPurePrimeRadical := by
  rintro ⟨k, hk1, hnil⟩
  let d : Dyadic := mkDyadic 1 (k + 1) (by have := lt_pow2 (k + 1); omega)
  let elem : RProd := (F2MonoidRing.monomial d, false)
  have hfst : ∀ n : Nat, (CommRing.npow elem n).1 = CommRing.npow (F2MonoidRing.monomial d) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n' ih =>
      change CommRing.mul (F2MonoidRing.monomial d) (CommRing.npow elem n').1 = _
      rw [ih]; rfl
  -- Show elem lies in N_tau(R) via Theorem 1A: elem^(2^(k+1)) in tau(R)
  have helem_nil : prodFilter.tauPurePrimeRadical.carrier elem := by
    rw [GabrielFilter.tauPurePrimeRadical_eq_radical_of_finiteType prodFilter prodFilter_isFiniteType]
    refine ⟨2 ^ (k + 1), pow2_pos (k + 1), ?_⟩
    rw [prodFilter_tauIdeal_iff, hfst]
    have hpos : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by have := pow2_pos (k + 1); omega
    rw [hpos]
    change F2MonoidRing.mul (F2MonoidRing.monomial d) (CommRing.npow (F2MonoidRing.monomial d) (2 ^ (k + 1) - 1)) = F2MonoidRing.zero
    rw [dyadicPow_npow k (2 ^ (k + 1) - 1) (by have := pow2_pos (k + 1); omega), F2MonoidRing.mul_monomial]
    have hnone : PartialCommMonoid.pmul d
        (mkDyadic (2 ^ (k + 1) - 1) (k + 1) (by have := pow2_pos (k + 1); omega)) = none := by
      change dyadicAddRaw ⟨1, k + 1, _⟩ ⟨2 ^ (k + 1) - 1, k + 1, _⟩ = none
      unfold dyadicAddRaw
      split
      · rename_i hlt
        dsimp only at hlt
        exfalso
        rw [Nat.pow_add 2 (k + 1) (k + 1), ← Nat.right_distrib] at hlt
        have hsum : 1 + (2 ^ (k + 1) - 1) = 2 ^ (k + 1) := by have := pow2_pos (k + 1); omega
        rw [hsum] at hlt
        exact Nat.lt_irrefl _ hlt
      · rfl
    rw [hnone]
  -- Show elem^k is a k-fold product of elements of N_tau(R)
  have hpow_in : ∀ n, Ideal.InProdPow prodFilter.tauPurePrimeRadical.carrier n (CommRing.npow elem n) := by
    intro n
    induction n with
    | zero => exact Ideal.InProdPow.zero
    | succ n' ih => exact Ideal.InProdPow.succ helem_nil ih
  have htau : prodFilter.tauIdeal.carrier (CommRing.npow elem k) := hnil _ (hpow_in k)
  rw [prodFilter_tauIdeal_iff, hfst] at htau
  have hkl : k < 2 ^ (k + 1) := by have := lt_pow2 (k + 1); omega
  rw [dyadicPow_npow k k hkl] at htau
  have hcoeff := congrArg (fun x => F2MonoidRing.coeff x (mkDyadic k (k + 1) hkl)) htau
  change F2MonoidRing.coeff (F2MonoidRing.monomial (mkDyadic k (k + 1) hkl)) (mkDyadic k (k + 1) hkl) =
    F2MonoidRing.coeff F2MonoidRing.zero (mkDyadic k (k + 1) hkl) at hcoeff
  rw [F2MonoidRing.coeff_monomial_self, F2MonoidRing.coeff_zero] at hcoeff
  cases hcoeff

/-- Explicit infinite strictly ascending chain of tau-pure annihilators in R0 x F2. -/
theorem counterexample_not_accTauAnn : ¬ prodFilter.AccTauAnn := by
  intro hAcc
  let a : Nat → RProd := fun n =>
    (F2MonoidRing.monomial (mkDyadic (2 ^ (n + 1) - 1) (n + 1) (by have := pow2_pos (n + 1); omega)), false)
  let S : Nat → RProd → Prop := fun n x => x = a n
  have hchain : ∀ n, Ideal.le (prodFilter.tauAnn (S n)) (prodFilter.tauAnn (S (n + 1))) := by
    intro n r hr x hx
    rw [hx]
    have h1 := hr (a n) rfl
    rw [prodFilter_tauIdeal_iff] at h1 ⊢
    have hfact : (a (n + 1)).1 = CommRing.mul (a n).1
        (F2MonoidRing.monomial (mkDyadic 1 (n + 2) (by have := lt_pow2 (n + 2); omega))) := by
      change F2MonoidRing.monomial _ = F2MonoidRing.mul (F2MonoidRing.monomial _) (F2MonoidRing.monomial _)
      rw [F2MonoidRing.mul_monomial]
      have hadd : PartialCommMonoid.pmul
          (mkDyadic (2 ^ (n + 1) - 1) (n + 1) (by have := pow2_pos (n + 1); omega))
          (mkDyadic 1 (n + 2) (by have := lt_pow2 (n + 2); omega)) =
          some (mkDyadic (2 ^ (n + 2) - 1) (n + 2) (by have := pow2_pos (n + 2); omega)) := by
        change dyadicAddRaw ⟨2 ^ (n + 1) - 1, n + 1, _⟩ ⟨1, n + 2, _⟩ = some _
        unfold dyadicAddRaw
        have hlt : (2 ^ (n + 1) - 1) * 2 ^ (n + 2) + 1 * 2 ^ (n + 1) < 2 ^ (n + 1 + (n + 2)) := by
          have hp1 := pow2_pos (n + 1)
          have hp2 : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := Nat.pow_succ 2 (n + 1)
          rw [Nat.pow_add 2 (n + 1) (n + 2), hp2]
          have hcalc : (2 ^ (n + 1) - 1) * (2 ^ (n + 1) * 2) + 1 * 2 ^ (n + 1) =
              (2 ^ (n + 1) * 2 - 1) * 2 ^ (n + 1) := by
            have h0 : (2 ^ (n + 1) - 1) * (2 ^ (n + 1) * 2) = (2 ^ (n + 1) * 2 - 2) * 2 ^ (n + 1) := by
              rw [Nat.mul_comm (2 ^ (n + 1)) 2, ← Nat.mul_assoc, Nat.mul_sub_right_distrib,
                  Nat.one_mul, Nat.mul_comm 2 (2 ^ (n + 1))]
            rw [h0, Nat.one_mul]
            have hsub : 2 ^ (n + 1) * 2 - 2 + 1 = 2 ^ (n + 1) * 2 - 1 := by omega
            rw [← Nat.add_one_mul, hsub]
          rw [hcalc, Nat.mul_comm (2 ^ (n + 1)) (2 ^ (n + 1) * 2)]
          exact Nat.mul_lt_mul_of_pos_right (by omega) hp1
        split
        · apply congrArg some
          apply Quot.sound
          change ((2 ^ (n + 1) - 1) * 2 ^ (n + 2) + 1 * 2 ^ (n + 1)) * 2 ^ (n + 2) =
            (2 ^ (n + 2) - 1) * 2 ^ (n + 1 + (n + 2))
          have hp1 := pow2_pos (n + 1)
          have hp2 : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := Nat.pow_succ 2 (n + 1)
          rw [Nat.pow_add 2 (n + 1) (n + 2), hp2]
          have hcalc : (2 ^ (n + 1) - 1) * (2 ^ (n + 1) * 2) + 1 * 2 ^ (n + 1) =
              (2 ^ (n + 1) * 2 - 1) * 2 ^ (n + 1) := by
            have h0 : (2 ^ (n + 1) - 1) * (2 ^ (n + 1) * 2) = (2 ^ (n + 1) * 2 - 2) * 2 ^ (n + 1) := by
              rw [Nat.mul_comm (2 ^ (n + 1)) 2, ← Nat.mul_assoc, Nat.mul_sub_right_distrib,
                  Nat.one_mul, Nat.mul_comm 2 (2 ^ (n + 1))]
            rw [h0, Nat.one_mul]
            have hsub : 2 ^ (n + 1) * 2 - 2 + 1 = 2 ^ (n + 1) * 2 - 1 := by omega
            rw [← Nat.add_one_mul, hsub]
          rw [hcalc, Nat.mul_assoc]
        · exfalso; contradiction
      rw [hadd]
    change CommRing.mul r.1 (a (n + 1)).1 = CommRing.zero
    rw [hfact, ← CommRing.mul_assoc]
    have h1' : CommRing.mul r.1 (a n).1 = CommRing.zero := h1
    rw [h1', CommRing.zero_mul]
  obtain ⟨N, hN⟩ := hAcc S hchain
  have heq := hN (N + 1) (Nat.le_succ N)
  let b : RProd := (F2MonoidRing.monomial (mkDyadic 1 (N + 2) (by have := lt_pow2 (N + 2); omega)), false)
  have hb_in : (prodFilter.tauAnn (S (N + 1))).carrier b := by
    intro x hx
    rw [hx, prodFilter_tauIdeal_iff]
    change F2MonoidRing.mul (F2MonoidRing.monomial _) (F2MonoidRing.monomial _) = F2MonoidRing.zero
    rw [F2MonoidRing.mul_monomial]
    have hnone : PartialCommMonoid.pmul
        (mkDyadic 1 (N + 2) (by have := lt_pow2 (N + 2); omega))
        (mkDyadic (2 ^ (N + 2) - 1) (N + 2) (by have := pow2_pos (N + 2); omega)) = none := by
      change dyadicAddRaw ⟨1, N + 2, _⟩ ⟨2 ^ (N + 2) - 1, N + 2, _⟩ = none
      unfold dyadicAddRaw
      split
      · rename_i hlt
        dsimp only at hlt
        exfalso
        rw [Nat.pow_add 2 (N + 2) (N + 2), ← Nat.right_distrib] at hlt
        have hsum : 1 + (2 ^ (N + 2) - 1) = 2 ^ (N + 2) := by have := pow2_pos (N + 2); omega
        rw [hsum] at hlt
        exact Nat.lt_irrefl _ hlt
      · rfl
    rw [hnone]
  rw [heq] at hb_in
  have hb_out := hb_in (a N) rfl
  rw [prodFilter_tauIdeal_iff] at hb_out
  change F2MonoidRing.mul (F2MonoidRing.monomial _) (F2MonoidRing.monomial _) = F2MonoidRing.zero at hb_out
  rw [F2MonoidRing.mul_monomial] at hb_out
  have hlt : 1 * 2 ^ (N + 1) + (2 ^ (N + 1) - 1) * 2 ^ (N + 2) < 2 ^ (N + 2 + (N + 1)) := by
    have hp1 := pow2_pos (N + 1)
    have hp2 : 2 ^ (N + 2) = 2 ^ (N + 1) * 2 := Nat.pow_succ 2 (N + 1)
    rw [Nat.pow_add 2 (N + 2) (N + 1), hp2]
    have h1 : (2 ^ (N + 1) - 1) * (2 ^ (N + 1) * 2) = (2 ^ (N + 1) * 2 - 2) * 2 ^ (N + 1) := by
      rw [Nat.mul_comm (2 ^ (N + 1)) 2, ← Nat.mul_assoc, Nat.mul_sub_right_distrib,
          Nat.one_mul, Nat.mul_comm 2 (2 ^ (N + 1))]
    rw [h1, Nat.one_mul, Nat.add_comm]
    have hsub : 2 ^ (N + 1) * 2 - 2 + 1 = 2 ^ (N + 1) * 2 - 1 := by omega
    rw [← Nat.add_one_mul, hsub]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp1
  have hsome : PartialCommMonoid.pmul
      (mkDyadic 1 (N + 2) (by have := lt_pow2 (N + 2); omega))
      (mkDyadic (2 ^ (N + 1) - 1) (N + 1) (by have := pow2_pos (N + 1); omega)) =
      some (mkDyadic (1 * 2 ^ (N + 1) + (2 ^ (N + 1) - 1) * 2 ^ (N + 2)) (N + 2 + (N + 1)) hlt) := by
    change dyadicAddRaw ⟨1, N + 2, _⟩ ⟨2 ^ (N + 1) - 1, N + 1, _⟩ = some _
    unfold dyadicAddRaw
    split; · rfl
    · exfalso; contradiction
  rw [hsome] at hb_out
  have hcoeff := congrArg (fun x => F2MonoidRing.coeff x (mkDyadic (1 * 2 ^ (N + 1) + (2 ^ (N + 1) - 1) * 2 ^ (N + 2)) (N + 2 + (N + 1)) hlt)) hb_out
  rw [F2MonoidRing.coeff_monomial_self, F2MonoidRing.coeff_zero] at hcoeff
  cases hcoeff

end DyadicChain

/-! ## Section 7: Theorem 3 — Finite-Type Hypothesis Cannot Be Dropped (Dickson Torsion on Atomless Boolean Quotient) -/

namespace DicksonBoolean

def EventuallyEq (f g : Nat → Bool) : Prop :=
  ∃ N : Nat, ∀ n ≥ N, f n = g n

def RBool : Type := Quot EventuallyEq

def mkBool (f : Nat → Bool) : RBool := Quot.mk EventuallyEq f

instance instCommRingRBool : CommRing RBool where
  zero := mkBool (fun _ => false)
  one := mkBool (fun _ => true)
  add := F2MonoidRing.quotLift2 (fun f g => mkBool (fun n => xor (f n) (g n)))
    (fun f g1 g2 ⟨N, hN⟩ => Quot.sound ⟨N, fun n hn => by dsimp only; rw [hN n hn]⟩)
    (fun f1 f2 g ⟨N, hN⟩ => Quot.sound ⟨N, fun n hn => by dsimp only; rw [hN n hn]⟩)
  neg := id
  mul := F2MonoidRing.quotLift2 (fun f g => mkBool (fun n => f n && g n))
    (fun f g1 g2 ⟨N, hN⟩ => Quot.sound ⟨N, fun n hn => by dsimp only; rw [hN n hn]⟩)
    (fun f1 f2 g ⟨N, hN⟩ => Quot.sound ⟨N, fun n hn => by dsimp only; rw [hN n hn]⟩)
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ f =>
    induction b using Quot.ind with | _ g =>
    induction c using Quot.ind with | _ h =>
      apply Quot.sound; exact ⟨0, fun n _ => F2MonoidRing.xor_assoc (f n) (g n) (h n)⟩
  zero_add := fun a => by
    induction a using Quot.ind with | _ f =>
      apply Quot.sound; exact ⟨0, fun n _ => by dsimp only; cases f n <;> rfl⟩
  add_zero := fun a => by
    induction a using Quot.ind with | _ f =>
      apply Quot.sound; exact ⟨0, fun n _ => by dsimp only; cases f n <;> rfl⟩
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ f =>
      apply Quot.sound; exact ⟨0, fun n _ => F2MonoidRing.xor_self (f n)⟩
  add_comm := fun a b => by
    induction a using Quot.ind with | _ f =>
    induction b using Quot.ind with | _ g =>
      apply Quot.sound; exact ⟨0, fun n _ => F2MonoidRing.xor_comm (f n) (g n)⟩
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ f =>
    induction b using Quot.ind with | _ g =>
    induction c using Quot.ind with | _ h =>
      apply Quot.sound; exact ⟨0, fun n _ => Bool.and_assoc (f n) (g n) (h n)⟩
  one_mul := fun a => by
    induction a using Quot.ind with | _ f =>
      apply Quot.sound; exact ⟨0, fun n _ => Bool.true_and (f n)⟩
  mul_one := fun a => by
    induction a using Quot.ind with | _ f =>
      apply Quot.sound; exact ⟨0, fun n _ => Bool.and_true (f n)⟩
  mul_comm := fun a b => by
    induction a using Quot.ind with | _ f =>
    induction b using Quot.ind with | _ g =>
      apply Quot.sound; exact ⟨0, fun n _ => Bool.and_comm (f n) (g n)⟩
  left_distrib := fun a b c => by
    induction a using Quot.ind with | _ f =>
    induction b using Quot.ind with | _ g =>
    induction c using Quot.ind with | _ h =>
      apply Quot.sound
      exact ⟨0, fun n _ => by dsimp only; cases f n <;> cases g n <;> cases h n <;> rfl⟩

theorem rbool_idemp (x : RBool) : CommRing.mul x x = x := by
  induction x using Quot.ind with | _ f =>
    apply Quot.sound; exact ⟨0, fun n _ => by dsimp only; cases f n <;> rfl⟩

theorem rbool_add_self (x : RBool) : CommRing.add x x = CommRing.zero := by
  induction x using Quot.ind with | _ f =>
    apply Quot.sound; exact ⟨0, fun n _ => F2MonoidRing.xor_self (f n)⟩

theorem rbool_eq_iff (f g : Nat → Bool) : mkBool f = mkBool g ↔ EventuallyEq f g := by
  constructor
  · intro heq
    let P : RBool → Prop := Quot.lift (fun h => EventuallyEq f h) (fun h1 h2 ⟨N, hN⟩ => propext ⟨
      fun ⟨M, hM⟩ => ⟨max M N, fun n hn => by
        rw [hM n (Nat.le_trans (Nat.le_max_left M N) hn),
            hN n (Nat.le_trans (Nat.le_max_right M N) hn)]⟩,
      fun ⟨M, hM⟩ => ⟨max M N, fun n hn => by
        rw [hM n (Nat.le_trans (Nat.le_max_left M N) hn),
            ← hN n (Nat.le_trans (Nat.le_max_right M N) hn)]⟩⟩)
    have hff : P (mkBool f) := ⟨0, fun _ _ => rfl⟩
    rw [heq] at hff
    exact hff
  · exact Quot.sound

/-- A minimal strictly larger ideal above J (i.e., K/J is simple). -/
def IsMinimalAbove {R : Type} [CommRing R] (J K : Ideal R) : Prop :=
  Ideal.lt J K ∧ ∀ M : Ideal R, Ideal.le J M → Ideal.le M K → M = J ∨ M = K

/-- The Dickson Gabriel filter on any commutative ring R:
    I in F_D iff R/I is semiartinian (every proper ideal J >= I has a minimal
    strictly larger ideal K > J). -/
def dicksonFilter (R : Type) [CommRing R] : GabrielFilter R where
  mem := fun I => ∀ J : Ideal R, Ideal.le I J → ¬ J.carrier CommRing.one →
    ∃ K : Ideal R, IsMinimalAbove J K
  top_mem := fun J hle hnot => False.elim (hnot (hle CommRing.one trivial))
  upward := fun hI hle J hJ hnot => hI J (Ideal.le_trans hle hJ) hnot
  trans := fun {I J} hJ hcol L hIL hnot1 => by
    open Classical in
    by_cases hJL : Ideal.le J L
    · exact hJ L hJL hnot1
    · have hex : ∃ a, J.carrier a ∧ ¬ L.carrier a := by
        apply Classical.byContradiction
        intro hall
        apply hJL
        intro a ha
        apply Classical.byContradiction
        intro hna
        exact hall ⟨a, ha, hna⟩
      obtain ⟨a, haJ, haL⟩ := hex
      have hcol_le : Ideal.le (Ideal.colon I a) (Ideal.colon L a) :=
        fun r hr => hIL _ hr
      have hnot1' : ¬ (Ideal.colon L a).carrier CommRing.one := by
        intro h1
        change L.carrier (CommRing.mul CommRing.one a) at h1
        rw [CommRing.one_mul] at h1
        exact haL h1
      obtain ⟨K, ⟨⟨hLK, hLneK⟩, hKmin⟩⟩ := hcol a haJ (Ideal.colon L a) hcol_le hnot1'
      have hex_b : ∃ b, K.carrier b ∧ ¬ (Ideal.colon L a).carrier b := by
        apply Classical.byContradiction
        intro hall
        apply hLneK
        apply Ideal.le_antisymm hLK
        intro b hb
        apply Classical.byContradiction
        intro hnb
        exact hall ⟨b, hb, hnb⟩
      obtain ⟨b, hbK, hbnot⟩ := hex_b
      let K' := Ideal.addIdeal L (Ideal.principal (CommRing.mul b a))
      refine ⟨K', ⟨⟨fun x hx => ⟨x, CommRing.zero, hx, (Ideal.principal _).zero_mem,
        (CommRing.add_zero x).symm⟩, ?_⟩, ?_⟩⟩
      · intro heq
        apply hbnot
        have hba : K'.carrier (CommRing.mul b a) :=
          ⟨CommRing.zero, CommRing.mul b a, L.zero_mem,
            ⟨CommRing.one, (CommRing.one_mul _).symm⟩, (CommRing.zero_add _).symm⟩
        rw [← heq] at hba
        exact hba
      · intro M hLM hMK'
        by_cases hMeq : M = L
        · exact Or.inl hMeq
        · right
          have hex_m : ∃ m, M.carrier m ∧ ¬ L.carrier m := by
            apply Classical.byContradiction
            intro hall
            apply hMeq
            apply Ideal.le_antisymm _ hLM
            intro m hm
            apply Classical.byContradiction
            intro hnm
            exact hall ⟨m, hm, hnm⟩
          obtain ⟨m, hmM, hmL⟩ := hex_m
          obtain ⟨l, _, hlL, ⟨r, rfl⟩, rfl⟩ := hMK' m hmM
          -- r * b lies in K \ (L : a)
          have hrb_K : K.carrier (CommRing.mul r b) := K.mul_mem r hbK
          have hrb_not : ¬ (Ideal.colon L a).carrier (CommRing.mul r b) := by
            intro hrb
            change L.carrier (CommRing.mul (CommRing.mul r b) a) at hrb
            rw [CommRing.mul_assoc] at hrb
            exact hmL (L.add_mem hlL hrb)
          let N := Ideal.addIdeal (Ideal.colon L a) (Ideal.principal (CommRing.mul r b))
          have hLN : Ideal.le (Ideal.colon L a) N :=
            fun x hx => ⟨x, CommRing.zero, hx, (Ideal.principal _).zero_mem, (CommRing.add_zero x).symm⟩
          have hNK : Ideal.le N K := by
            rintro x ⟨u, v, hu, ⟨s, rfl⟩, rfl⟩
            exact K.add_mem (hLK u hu) (K.mul_mem s hrb_K)
          have hNeq : N = K := by
            rcases hKmin N hLN hNK with h1 | h2
            · exfalso; apply hrb_not
              have hmem : N.carrier (CommRing.mul r b) :=
                ⟨CommRing.zero, CommRing.mul r b, (Ideal.colon L a).zero_mem,
                  ⟨CommRing.one, (CommRing.one_mul _).symm⟩, (CommRing.zero_add _).symm⟩
              rw [h1] at hmem; exact hmem
            · exact h2
          have hbN : N.carrier b := hNeq.symm ▸ hbK
          obtain ⟨u, _, huL, ⟨s, rfl⟩, hbeq⟩ := hbN
          -- b = u + s * (r * b), so b * a = u * a + s * (r * (b * a)) in M!
          have hrba_M : M.carrier (CommRing.mul r (CommRing.mul b a)) := by
            have h1 := M.add_mem hmM (M.neg_mem (hLM l hlL))
            have h2 : CommRing.add (CommRing.add l (CommRing.mul r (CommRing.mul b a))) (CommRing.neg l) =
                CommRing.mul r (CommRing.mul b a) := by
              rw [CommRing.add_comm l, CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero]
            rwa [h2] at h1
          have hba_M : M.carrier (CommRing.mul b a) := by
            rw [hbeq, CommRing.right_distrib, CommRing.mul_assoc, CommRing.mul_assoc]
            exact M.add_mem (hLM _ huL) (M.mul_mem s hrba_M)
          apply Ideal.le_antisymm hMK'
          rintro x ⟨l', _, hl'L, ⟨t, rfl⟩, rfl⟩
          exact M.add_mem (hLM l' hl'L) (M.mul_mem t hba_M)

/-- Count how many indices k < n satisfy f k = true. -/
def countTrue (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countTrue f n + if f n then 1 else 0

/-- Split an infinite Boolean sequence into two infinite disjoint subsequences
    by parity of countTrue. -/
def splitEven (f : Nat → Bool) (n : Nat) : Bool :=
  f n && (countTrue f n % 2 == 0)

private theorem exists_gt_true_of_not_ev_false {f : Nat → Bool}
    (hinf : ¬ EventuallyEq f (fun _ => false)) (N : Nat) :
    ∃ n ≥ N, f n = true := by
  open Classical in
  apply Classical.byContradiction
  intro hall
  apply hinf
  refine ⟨N, fun n hn => ?_⟩
  cases h : f n with
  | false => rfl
  | true => exact False.elim (hall ⟨n, hn, h⟩)

private theorem splitEven_both_infinite {f : Nat → Bool}
    (hinf : ¬ EventuallyEq f (fun _ => false)) :
    (¬ EventuallyEq (splitEven f) (fun _ => false)) ∧
    (¬ EventuallyEq (fun n => f n && !splitEven f n) (fun _ => false)) := by
  have hstep : ∀ N, ∃ n1 n2, N ≤ n1 ∧ n1 < n2 ∧ f n1 = true ∧ f n2 = true ∧
      countTrue f n2 = countTrue f n1 + 1 := by
    intro N
    obtain ⟨n1, hn1N, hf1⟩ := exists_gt_true_of_not_ev_false hinf N
    -- Take the least n2 > n1 with f n2 = true
    obtain ⟨m, hm, hfm⟩ := exists_gt_true_of_not_ev_false hinf (n1 + 1)
    -- Find least k such that f (n1 + 1 + k) = true
    have hleast : ∀ d, f (n1 + 1 + d) = true →
        ∃ k ≤ d, f (n1 + 1 + k) = true ∧ ∀ j < k, f (n1 + 1 + j) = false := by
      intro d
      induction d with
      | zero => intro h0; exact ⟨0, Nat.le_refl 0, h0, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
      | succ d' ih =>
        intro hd
        open Classical in
        by_cases hex : ∃ j ≤ d', f (n1 + 1 + j) = true
        · obtain ⟨j, hjd, hfj⟩ := hex
          -- Strong induction via finding least
          have haux : ∀ b, (∃ j ≤ b, f (n1 + 1 + j) = true) →
              ∃ k ≤ b, f (n1 + 1 + k) = true ∧ ∀ i < k, f (n1 + 1 + i) = false := by
            intro b
            induction b with
            | zero =>
              rintro ⟨j, hj0, hfj'⟩
              have hj : j = 0 := Nat.eq_zero_of_le_zero hj0
              subst hj
              exact ⟨0, Nat.le_refl 0, hfj', fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
            | succ b' ihb =>
              rintro ⟨j, hjb, hfj'⟩
              by_cases hex' : ∃ j' ≤ b', f (n1 + 1 + j') = true
              · obtain ⟨k, hkb, hfk, hmin⟩ := ihb hex'
                exact ⟨k, Nat.le_trans hkb (Nat.le_succ b'), hfk, hmin⟩
              · have hj_eq : j = b' + 1 := by
                  apply Classical.byContradiction
                  intro hne
                  exact hex' ⟨j, by omega, hfj'⟩
                subst hj_eq
                refine ⟨b' + 1, Nat.le_refl _, hfj', fun i hi => ?_⟩
                cases hfi : f (n1 + 1 + i) with
                | false => rfl
                | true => exact False.elim (hex' ⟨i, by omega, hfi⟩)
          obtain ⟨k, hkd, hfk, hmin⟩ := haux d' ⟨j, hjd, hfj⟩
          exact ⟨k, Nat.le_trans hkd (Nat.le_succ d'), hfk, hmin⟩
        · refine ⟨d' + 1, Nat.le_refl _, hd, fun j hj => ?_⟩
          cases hfj : f (n1 + 1 + j) with
          | false => rfl
          | true => exact False.elim (hex ⟨j, by omega, hfj⟩)
    obtain ⟨k, _, hfk, hmin⟩ := hleast (m - (n1 + 1)) (by
      have heq : n1 + 1 + (m - (n1 + 1)) = m := by omega
      rw [heq]; exact hfm)
    refine ⟨n1, n1 + 1 + k, hn1N, by omega, hf1, hfk, ?_⟩
    -- Prove countTrue f (n1 + 1 + k) = countTrue f n1 + 1
    have hct : ∀ j ≤ k, countTrue f (n1 + 1 + j) = countTrue f n1 + 1 := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [countTrue, hf1, ↓reduceIte]
      | succ j' ihj =>
        intro hjk
        have hlt : j' < k := by omega
        have hfj' : f (n1 + 1 + j') = false := hmin j' hlt
        change countTrue f ((n1 + 1 + j') + 1) = countTrue f n1 + 1
        simp only [countTrue, hfj', Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ihj (by omega)
    exact hct k (Nat.le_refl k)
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨n1, n2, hn1, hn12, hf1, hf2, hct⟩ := hstep N
    have h1 := hN n1 hn1
    have h2 := hN n2 (Nat.le_trans hn1 (Nat.le_of_lt hn12))
    simp only [splitEven, hf1, hf2, Bool.true_and, beq_eq_false_iff_ne] at h1 h2
    omega
  · rintro ⟨N, hN⟩
    obtain ⟨n1, n2, hn1, hn12, hf1, hf2, hct⟩ := hstep N
    have h1 := hN n1 hn1
    have h2 := hN n2 (Nat.le_trans hn1 (Nat.le_of_lt hn12))
    dsimp only [splitEven] at h1 h2
    rw [hf1, Bool.true_and] at h1
    rw [hf2, Bool.true_and] at h2
    have h1' : (countTrue f n1 % 2 == 0) = true := by cases h : (countTrue f n1 % 2 == 0) <;> simp_all
    have h2' : (countTrue f n2 % 2 == 0) = true := by cases h : (countTrue f n2 % 2 == 0) <;> simp_all
    rw [beq_iff_eq] at h1' h2'
    omega

/-- Theorem 3A: Over RBool = (Nat -> F2) / FinSupp, the Dickson torsion ideal is zero. -/
theorem dickson_tauIdeal_eq_bot :
    (dicksonFilter RBool).tauIdeal = Ideal.bot RBool := by
  apply Ideal.ext
  intro x
  constructor
  · intro hx
    open Classical in
    apply Classical.byContradiction
    intro hxne
    induction x using Quot.ind with | _ f =>
      have hinf : ¬ EventuallyEq f (fun _ => false) := fun h => hxne ((rbool_eq_iff f _).mpr h)
      have hnot1 : ¬ (Ideal.colon (Ideal.bot RBool) (mkBool f)).carrier CommRing.one := by
        intro h1
        change CommRing.mul CommRing.one (mkBool f) = CommRing.zero at h1
        rw [CommRing.one_mul] at h1
        exact hxne h1
      obtain ⟨K, ⟨⟨hLK, hLneK⟩, hKmin⟩⟩ :=
        hx (Ideal.colon (Ideal.bot RBool) (mkBool f)) (Ideal.le_refl _) hnot1
      have hex_g : ∃ g, K.carrier g ∧ ¬ (Ideal.colon (Ideal.bot RBool) (mkBool f)).carrier g := by
        apply Classical.byContradiction
        intro hall
        apply hLneK
        apply Ideal.le_antisymm hLK
        intro g hg
        apply Classical.byContradiction
        intro hng
        exact hall ⟨g, hg, hng⟩
      obtain ⟨g, hgK, hgnot⟩ := hex_g
      induction g using Quot.ind with | _ gf =>
        let fg : Nat → Bool := fun n => f n && gf n
        have hfg_inf : ¬ EventuallyEq fg (fun _ => false) := by
          intro h
          apply hgnot
          change CommRing.mul (mkBool gf) (mkBool f) = CommRing.zero
          rw [CommRing.mul_comm]
          exact (rbool_eq_iff fg _).mpr h
        obtain ⟨heven_inf, hodd_inf⟩ := splitEven_both_infinite hfg_inf
        let h : RBool := mkBool (splitEven fg)
        have hh_eq : h = CommRing.mul (mkBool gf) h := by
          apply Quot.sound
          exact ⟨0, fun n _ => by
            change splitEven fg n = (gf n && splitEven fg n)
            simp only [splitEven, fg]
            cases f n <;> cases gf n <;> cases (countTrue fg n % 2 == 0) <;> rfl⟩
        have hhK : K.carrier h := by rw [hh_eq]; rw [CommRing.mul_comm]; exact K.mul_mem h hgK
        have hhnot : ¬ (Ideal.colon (Ideal.bot RBool) (mkBool f)).carrier h := by
          intro hh0
          change CommRing.mul h (mkBool f) = CommRing.zero at hh0
          have hhf : CommRing.mul h (mkBool f) = h := by
            apply Quot.sound
            exact ⟨0, fun n _ => by
              change (splitEven fg n && f n) = splitEven fg n
              simp only [splitEven, fg]
              cases f n <;> cases gf n <;> cases (countTrue fg n % 2 == 0) <;> rfl⟩
          rw [hhf] at hh0
          exact heven_inf ((rbool_eq_iff _ _).mp hh0)
        let M := Ideal.addIdeal (Ideal.colon (Ideal.bot RBool) (mkBool f)) (Ideal.principal h)
        have hLM : Ideal.le (Ideal.colon (Ideal.bot RBool) (mkBool f)) M :=
          fun z hz => ⟨z, CommRing.zero, hz, (Ideal.principal h).zero_mem, (CommRing.add_zero z).symm⟩
        have hMK : Ideal.le M K := by
          rintro z ⟨u, v, hu, ⟨r, rfl⟩, rfl⟩
          exact K.add_mem (hLK u hu) (K.mul_mem r hhK)
        rcases hKmin M hLM hMK with hML | hMKeq
        · apply hhnot
          have hhM : M.carrier h :=
            ⟨CommRing.zero, h, (Ideal.colon _ _).zero_mem,
              ⟨CommRing.one, (CommRing.one_mul h).symm⟩, (CommRing.zero_add h).symm⟩
          rw [hML] at hhM; exact hhM
        · -- mkBool gf lies in M = K, so gf = u + r * h with u * f = 0, contradicting hodd_inf!
          have hgM : M.carrier (mkBool gf) := hMKeq.symm ▸ hgK
          obtain ⟨u, _, hu0, ⟨r, rfl⟩, hgeq⟩ := hgM
          induction u using Quot.ind with | _ uf =>
          induction r using Quot.ind with | _ rf =>
            have huf : EventuallyEq (fun n => uf n && f n) (fun _ => false) :=
              (rbool_eq_iff _ _).mp hu0
            have hgf_ev : EventuallyEq gf (fun n => xor (uf n) (rf n && splitEven fg n)) :=
              (rbool_eq_iff _ _).mp hgeq
            obtain ⟨N1, hN1⟩ := huf
            obtain ⟨N2, hN2⟩ := hgf_ev
            apply hodd_inf
            refine ⟨max N1 N2, fun n hn => ?_⟩
            have hu1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
            have hg2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
            dsimp only at hu1 hg2
            change (fg n && !splitEven fg n) = false
            simp only [fg]
            rw [hg2]
            cases hf_n : f n <;> cases huf_n : uf n <;> cases hrf_n : rf n <;>
              cases hs_n : splitEven fg n <;>
              (try (rw [hf_n, huf_n] at hu1; cases hu1)) <;> rfl
  · intro hx; rw [hx]; exact (dicksonFilter RBool).tauIdeal.zero_mem

/-- Theorem 3B: Every prime ideal P of RBool is maximal, hence lies in dicksonFilter RBool,
    hence is NOT tau_D-pure. Consequently N_{tau_D}(RBool) = RBool is NOT tau_D-nilpotent. -/
theorem dickson_boolean_not_tauNilpotent :
    (dicksonFilter RBool).tauPurePrimeRadical = Ideal.top RBool ∧
    ¬ (dicksonFilter RBool).IsTauNilpotent (dicksonFilter RBool).tauPurePrimeRadical := by
  have hno_pure_prime : ∀ P : Ideal RBool, P.IsPrime → ¬ (dicksonFilter RBool).IsTauPure P := by
    intro P hP hPure
    have hP_in_F : (dicksonFilter RBool).mem P := by
      intro J hPJ hnot1
      -- Show P = J (since P is maximal in any Boolean ring)
      have hPJeq : J = P := by
        apply Ideal.le_antisymm _ hPJ
        intro x hxJ
        -- x * (1 + x) = x + x^2 = x + x = 0 in P
        have hprod : CommRing.mul x (CommRing.add CommRing.one x) = CommRing.zero := by
          rw [CommRing.left_distrib, CommRing.mul_one, rbool_idemp, rbool_add_self]
        have hmem : P.carrier (CommRing.mul x (CommRing.add CommRing.one x)) := by
          rw [hprod]; exact P.zero_mem
        rcases hP.2 x (CommRing.add CommRing.one x) hmem with hxP | h1xP
        · exact hxP
        · exfalso; apply hnot1
          have h1xJ : J.carrier (CommRing.add CommRing.one x) := hPJ _ h1xP
          have hsum := J.add_mem h1xJ hxJ
          rw [CommRing.add_assoc, rbool_add_self, CommRing.add_zero] at hsum
          exact hsum
      rw [hPJeq]
      refine ⟨Ideal.top RBool, ⟨⟨fun _ _ => trivial, fun h => hnot1 (hPJeq ▸ (h ▸ trivial))⟩, fun M hPM _ => ?_⟩⟩
      open Classical in
      by_cases h1M : M.carrier CommRing.one
      · right
        apply Ideal.ext; intro x; constructor
        · intro _; trivial
        · intro _; have := M.mul_mem x h1M; rwa [CommRing.mul_one] at this
      · left
        apply Ideal.le_antisymm _ hPM
        intro x hxM
        have hprod : CommRing.mul x (CommRing.add CommRing.one x) = CommRing.zero := by
          rw [CommRing.left_distrib, CommRing.mul_one, rbool_idemp, rbool_add_self]
        have hmem : P.carrier (CommRing.mul x (CommRing.add CommRing.one x)) := by
          rw [hprod]; exact P.zero_mem
        rcases hP.2 x (CommRing.add CommRing.one x) hmem with hxP | h1xP
        · exact hxP
        · exfalso; apply h1M
          have hsum := M.add_mem (hPM _ h1xP) hxM
          rw [CommRing.add_assoc, rbool_add_self, CommRing.add_zero] at hsum
          exact hsum
    -- Since P in F_D, 1 lies in tauClosure P, contradicting 1 not in P!
    have h1cl : ((dicksonFilter RBool).tauClosure P).carrier CommRing.one := by
      apply (dicksonFilter RBool).upward hP_in_F
      intro r hr
      change P.carrier (CommRing.mul r CommRing.one)
      rw [CommRing.mul_one]
      exact hr
    exact hP.1 (hPure CommRing.one h1cl)
  have htop : (dicksonFilter RBool).tauPurePrimeRadical = Ideal.top RBool := by
    apply Ideal.ext; intro x; constructor
    · intro _; trivial
    · intro _ P hP hPure; exact False.elim (hno_pure_prime P hP hPure)
  refine ⟨htop, ?_⟩
  rintro ⟨k, _, hnil⟩
  have h1pow : ∀ n, Ideal.InProdPow (dicksonFilter RBool).tauPurePrimeRadical.carrier n CommRing.one := by
    intro n
    induction n with
    | zero => exact Ideal.InProdPow.zero
    | succ n' ih =>
      have h1in : (dicksonFilter RBool).tauPurePrimeRadical.carrier CommRing.one := by
        rw [htop]; trivial
      have := Ideal.InProdPow.succ h1in ih
      rwa [CommRing.one_mul] at this
  have h1tau := hnil CommRing.one (h1pow k)
  rw [dickson_tauIdeal_eq_bot] at h1tau
  have hev := (rbool_eq_iff _ _).mp h1tau
  obtain ⟨N, hN⟩ := hev
  have hcontra := hN N (Nat.le_refl N)
  cases hcontra

end DicksonBoolean

/-! ## Section 8: Theorem 4 — Strict Separation of ACC on Tau-Pure Annihilators from Tau-Krull Dimension -/

namespace SeparationDualRing

/-- Monomials in infinitely many variables x_0, x_1, ... -/
structure InfMonomial where
  deg : Nat → Nat
  fin : ∃ N : Nat, ∀ i ≥ N, deg i = 0

theorem InfMonomial.ext {a b : InfMonomial} (h : ∀ i, a.deg i = b.deg i) : a = b := by
  cases a; cases b; simp only [InfMonomial.mk.injEq]
  funext i; exact h i

instance instPartialCommMonoidInfMonomial : PartialCommMonoid InfMonomial where
  one := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩
  pmul := fun a b =>
    some ⟨fun i => a.deg i + b.deg i, by
      obtain ⟨Na, hNa⟩ := a.fin
      obtain ⟨Nb, hNb⟩ := b.fin
      exact ⟨max Na Nb, fun i hi => by
        rw [hNa i (Nat.le_trans (Nat.le_max_left Na Nb) hi),
            hNb i (Nat.le_trans (Nat.le_max_right Na Nb) hi)]⟩⟩
  pmul_comm := fun a b => congrArg some (InfMonomial.ext fun i => Nat.add_comm _ _)
  pmul_one := fun a => congrArg some (InfMonomial.ext fun i => Nat.add_zero _)
  pmul_assoc := fun a b c => congrArg some (InfMonomial.ext fun i => Nat.add_assoc _ _ _)

/-- The polynomial ring D = F2[x_0, x_1, ...]. -/
abbrev PolyInf : Type := F2MonoidRing.Carrier InfMonomial

/-- Lexicographic comparison on InfMonomial (using their finite support). -/
def monomLt (a b : InfMonomial) : Prop :=
  ∃ k : Nat, a.deg k < b.deg k ∧ ∀ i > k, a.deg i = b.deg i

theorem monomLt_irrefl (a : InfMonomial) : ¬ monomLt a a := by
  rintro ⟨k, hk, _⟩; exact Nat.lt_irrefl _ hk

theorem monomLt_trans {a b c : InfMonomial} (h1 : monomLt a b) (h2 : monomLt b c) :
    monomLt a c := by
  obtain ⟨k1, hk1, h1eq⟩ := h1
  obtain ⟨k2, hk2, h2eq⟩ := h2
  by_cases hlt : k1 < k2
  · refine ⟨k2, ?_, fun i hi => (h1eq i (Nat.lt_trans hlt hi)).trans (h2eq i hi)⟩
    rw [h1eq k2 hlt]; exact hk2
  · by_cases heq : k1 = k2
    · subst heq
      exact ⟨k1, Nat.lt_trans hk1 hk2, fun i hi => (h1eq i hi).trans (h2eq i hi)⟩
    · have hgt : k2 < k1 := by omega
      refine ⟨k1, ?_, fun i hi => (h1eq i hi).trans (h2eq i (Nat.lt_trans hgt hi))⟩
      rw [← h2eq k1 hgt]; exact hk1

theorem monomLt_trichotomy (a b : InfMonomial) : monomLt a b ∨ a = b ∨ monomLt b a := by
  open Classical in
  by_cases heq : a = b
  · exact Or.inr (Or.inl heq)
  · obtain ⟨Na, hNa⟩ := a.fin
    obtain ⟨Nb, hNb⟩ := b.fin
    let N := max Na Nb
    have hall : ∀ i ≥ N, a.deg i = b.deg i := fun i hi => by
      rw [hNa i (Nat.le_trans (Nat.le_max_left Na Nb) hi),
          hNb i (Nat.le_trans (Nat.le_max_right Na Nb) hi)]
    -- Find largest k < N where a.deg k != b.deg k
    have hex : ∃ k < N, a.deg k ≠ b.deg k ∧ ∀ i > k, a.deg i = b.deg i := by
      have haux : ∀ m, (∀ i ≥ m, a.deg i = b.deg i) → a ≠ b →
          ∃ k < m, a.deg k ≠ b.deg k ∧ ∀ i > k, a.deg i = b.deg i := by
        intro m
        induction m with
        | zero =>
          intro h0 hne
          exact False.elim (hne (InfMonomial.ext fun i => h0 i (Nat.zero_le i)))
        | succ m' ih =>
          intro hm hne
          by_cases hlast : a.deg m' = b.deg m'
          · obtain ⟨k, hk, hkn, hkeq⟩ := ih (fun i hi => by
              by_cases him : i = m'
              · rw [him]; exact hlast
              · exact hm i (by omega)) hne
            exact ⟨k, by omega, hkn, hkeq⟩
          · exact ⟨m', Nat.lt_succ_self m', hlast, fun i hi => hm i (by omega)⟩
      exact haux N hall heq
    obtain ⟨k, _, hne, hgt⟩ := hex
    by_cases hlt : a.deg k < b.deg k
    · exact Or.inl ⟨k, hlt, hgt⟩
    · exact Or.inr (Or.inr ⟨k, by omega, fun i hi => (hgt i hi).symm⟩)

def monomAdd (a b : InfMonomial) : InfMonomial :=
  ⟨fun i => a.deg i + b.deg i, by
    obtain ⟨Na, hNa⟩ := a.fin; obtain ⟨Nb, hNb⟩ := b.fin
    exact ⟨max Na Nb, fun i hi => by
      rw [hNa i (Nat.le_trans (Nat.le_max_left Na Nb) hi),
          hNb i (Nat.le_trans (Nat.le_max_right Na Nb) hi)]⟩⟩

theorem monomLt_add_left {a b c : InfMonomial} (h : monomLt a b) :
    monomLt (monomAdd c a) (monomAdd c b) := by
  obtain ⟨k, hk, heq⟩ := h
  exact ⟨k, Nat.add_lt_add_left hk _, fun i hi => congrArg (c.deg i + ·) (heq i hi)⟩

theorem monomLt_add_right {a b c : InfMonomial} (h : monomLt a b) :
    monomLt (monomAdd a c) (monomAdd b c) := by
  obtain ⟨k, hk, heq⟩ := h
  exact ⟨k, Nat.add_lt_add_right hk _, fun i hi => congrArg (· + c.deg i) (heq i hi)⟩

/-- Helper: every nonzero element of PolyInf has a unique lex-maximum monomial in its support. -/
private theorem exists_max_supp {f : PolyInf} (hf : f ≠ CommRing.zero) :
    ∃ m : InfMonomial, F2MonoidRing.coeff f m = true ∧
      ∀ m', F2MonoidRing.coeff f m' = true → m' = m ∨ monomLt m' m := by
  open Classical in
  induction f using Quot.ind with | _ xs =>
    have hex : ∃ m, F2MonoidRing.parity m xs = true := by
      apply Classical.byContradiction
      intro hall
      apply hf
      apply F2MonoidRing.ext
      intro m
      change F2MonoidRing.parity m xs = F2MonoidRing.coeff F2MonoidRing.zero m
      rw [F2MonoidRing.coeff_zero]
      cases h : F2MonoidRing.parity m xs with
      | false => rfl
      | true => exact False.elim (hall ⟨m, h⟩)
    -- Any nonempty subset of elements of xs has a lex-maximum
    have hfinmax : ∀ ys : List InfMonomial, (∃ m ∈ ys, F2MonoidRing.parity m xs = true) →
        ∃ m ∈ ys, F2MonoidRing.parity m xs = true ∧
          ∀ m' ∈ ys, F2MonoidRing.parity m' xs = true → m' = m ∨ monomLt m' m := by
      intro ys
      induction ys with
      | nil => rintro ⟨_, h, _⟩; cases h
      | cons y ys' ih =>
        rintro ⟨m0, hm0, hpm0⟩
        by_cases hy : F2MonoidRing.parity y xs = true
        · by_cases hex' : ∃ m ∈ ys', F2MonoidRing.parity m xs = true
          · obtain ⟨m1, hm1, hpm1, hmax1⟩ := ih hex'
            rcases monomLt_trichotomy y m1 with hlt | heq | hgt
            · refine ⟨m1, List.Mem.tail y hm1, hpm1, fun m' hm' hpm' => ?_⟩
              cases hm' with
              | head => exact Or.inr hlt
              | tail _ htl => exact hmax1 m' htl hpm'
            · refine ⟨m1, List.Mem.tail y hm1, hpm1, fun m' hm' hpm' => ?_⟩
              cases hm' with
              | head => exact Or.inl heq
              | tail _ htl => exact hmax1 m' htl hpm'
            · refine ⟨y, List.Mem.head ys', hy, fun m' hm' hpm' => ?_⟩
              cases hm' with
              | head => exact Or.inl rfl
              | tail _ htl =>
                rcases hmax1 m' htl hpm' with rfl | hlt'
                · exact Or.inr hgt
                · exact Or.inr (monomLt_trans hlt' hgt)
          · refine ⟨y, List.Mem.head ys', hy, fun m' hm' hpm' => ?_⟩
            cases hm' with
            | head => exact Or.inl rfl
            | tail _ htl => exact False.elim (hex' ⟨m', htl, hpm'⟩)
        · cases hm0 with
          | head => exact False.elim (hy hpm0)
          | tail _ htl =>
            obtain ⟨m1, hm1, hpm1, hmax1⟩ := ih ⟨m0, htl, hpm0⟩
            refine ⟨m1, List.Mem.tail y hm1, hpm1, fun m' hm' hpm' => ?_⟩
            cases hm' with
            | head => exact False.elim (hy hpm')
            | tail _ htl' => exact hmax1 m' htl' hpm'
    have hmem_of_par : ∀ (zs : List InfMonomial) (m : InfMonomial), F2MonoidRing.parity m zs = true → m ∈ zs := by
      intro zs m
      induction zs with
      | nil => intro h; cases h
      | cons z zs' ihz =>
        intro h
        change xor (decide (z = m)) (F2MonoidRing.parity m zs') = true at h
        by_cases hzm : z = m
        · rw [hzm]; exact List.Mem.head zs'
        · rw [decide_eq_false hzm, Bool.false_xor] at h
          exact List.Mem.tail z (ihz h)
    obtain ⟨m0, hm0⟩ := hex
    obtain ⟨m, _, hpm, hmax⟩ := hfinmax xs ⟨m0, hmem_of_par xs m0 hm0, hm0⟩
    exact ⟨m, hpm, fun m' hpm' => hmax m' (hmem_of_par xs m' hpm') hpm'⟩

/-- PolyInf = F2[x_0, x_1, ...] is an integral domain! -/
theorem polyInf_integral_domain (f g : PolyInf) (hfg : CommRing.mul f g = CommRing.zero) :
    f = CommRing.zero ∨ g = CommRing.zero := by
  open Classical in
  apply Classical.byContradiction
  intro hneither
  have hf : f ≠ CommRing.zero := fun h => hneither (Or.inl h)
  have hg : g ≠ CommRing.zero := fun h => hneither (Or.inr h)
  obtain ⟨ma, hma, hmaxa⟩ := exists_max_supp hf
  obtain ⟨mb, hmb, hmaxb⟩ := exists_max_supp hg
  -- Compute coeff (f * g) (monomAdd ma mb) = true
  have hcoeff : F2MonoidRing.coeff (CommRing.mul f g) (monomAdd ma mb) = true := by
    revert hma hmaxa hmb hmaxb
    induction f using Quot.ind with | _ xs =>
    induction g using Quot.ind with | _ ys =>
      intro hma hmaxa hmb hmaxb
      change F2MonoidRing.parity (monomAdd ma mb) (F2MonoidRing.listMul xs ys) = true
      rw [F2MonoidRing.parity_listMul]
      have hinner : ∀ a : InfMonomial,
          F2MonoidRing.xorList (fun b => decide (PartialCommMonoid.pmul a b = some (monomAdd ma mb))) ys =
          if a = ma then F2MonoidRing.parity mb ys else
            if F2MonoidRing.parity a xs = true then false
            else F2MonoidRing.xorList (fun b => decide (PartialCommMonoid.pmul a b = some (monomAdd ma mb))) ys := by
        intro a
        by_cases ham : a = ma
        · subst a
          simp only [↓reduceIte]
          unfold F2MonoidRing.parity
          congr 1; funext b
          have hiff : (PartialCommMonoid.pmul ma b = some (monomAdd ma mb)) ↔ (b = mb) := by
            constructor
            · intro h
              have hinj := Option.some.inj h
              apply InfMonomial.ext; intro i
              have hi : ma.deg i + b.deg i = ma.deg i + mb.deg i := congrArg (fun m => m.deg i) hinj
              omega
            · intro h; subst b; rfl
          by_cases hbm : b = mb
          · rw [decide_eq_true (hiff.mpr hbm), decide_eq_true hbm]
          · rw [decide_eq_false (fun h => hbm (hiff.mp h)), decide_eq_false hbm]
        · simp only [ham, ↓reduceIte]
          by_cases hpa : F2MonoidRing.parity a xs = true
          · simp only [hpa, ↓reduceIte]
            have halta : monomLt a ma := by
              rcases hmaxa a hpa with rfl | hlt
              · exact False.elim (ham rfl)
              · exact hlt
            have hnb : ∀ b : InfMonomial, PartialCommMonoid.pmul a b = some (monomAdd ma mb) →
                F2MonoidRing.parity b ys = false := by
              intro b hab
              cases hpb : F2MonoidRing.parity b ys with
              | false => rfl
              | true =>
                exfalso
                have hble : b = mb ∨ monomLt b mb := hmaxb b hpb
                have heq_ab : monomAdd a b = monomAdd ma mb := Option.some.inj hab
                rcases hble with hbm | hblt
                · subst b
                  have hlt := monomLt_add_right (c := mb) halta
                  rw [heq_ab] at hlt
                  exact monomLt_irrefl _ hlt
                · have hlt := monomLt_trans (monomLt_add_right (c := b) halta) (monomLt_add_left (c := ma) hblt)
                  rw [heq_ab] at hlt
                  exact monomLt_irrefl _ hlt
            have hvan : ∀ b, PartialCommMonoid.pmul a b = some (monomAdd ma mb) →
                ∀ b', PartialCommMonoid.pmul a b' = some (monomAdd ma mb) → b = b' := by
              intro b hb b' hb'
              have h1 := Option.some.inj hb
              have h2 := Option.some.inj hb'
              apply InfMonomial.ext; intro i
              have hi1 : a.deg i + b.deg i = ma.deg i + mb.deg i := congrArg (fun m => m.deg i) h1
              have hi2 : a.deg i + b'.deg i = ma.deg i + mb.deg i := congrArg (fun m => m.deg i) h2
              omega
            by_cases hex_b : ∃ b, PartialCommMonoid.pmul a b = some (monomAdd ma mb)
            · obtain ⟨b0, hb0⟩ := hex_b
              have hconv : (fun b => decide (PartialCommMonoid.pmul a b = some (monomAdd ma mb))) =
                  (fun b => decide (b = b0)) := by
                funext b
                by_cases hbb0 : b = b0
                · subst hbb0; rw [decide_eq_true hb0, decide_eq_true rfl]
                · rw [decide_eq_false (fun h => hbb0 (hvan b h b0 hb0)), decide_eq_false hbb0]
              rw [hconv]
              exact hnb b0 hb0
            · have hconv : (fun b => decide (PartialCommMonoid.pmul a b = some (monomAdd ma mb))) = fun _ => false := by
                funext b; exact decide_eq_false (fun h => hex_b ⟨b, h⟩)
              rw [hconv]; exact F2MonoidRing.xorList_false ys
          · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
      have houter : ∀ (g1 g2 : InfMonomial → Bool),
          (∀ a, F2MonoidRing.parity a xs = true → g1 a = g2 a) →
          F2MonoidRing.xorList g1 xs = F2MonoidRing.xorList g2 xs := by
        intro g1 g2 hagree
        have hdiff : ∀ a, F2MonoidRing.parity a xs = true → xor (g1 a) (g2 a) = false := by
          intro a hpa; rw [hagree a hpa, F2MonoidRing.xor_self]
        have hd0 : F2MonoidRing.xorList (fun a => xor (g1 a) (g2 a)) xs = false := by
          let d : InfMonomial → Bool := fun a => xor (g1 a) (g2 a)
          have hfilt : ∀ zs : List InfMonomial,
              F2MonoidRing.xorList d zs = F2MonoidRing.xorList (fun _ => true) (zs.filter d) := by
            intro zs
            induction zs with
            | nil => rfl
            | cons z zs' ih =>
              simp only [F2MonoidRing.xorList, List.filter_cons]
              cases hdz : d z <;> simp [F2MonoidRing.xorList, ih]
          rw [hfilt xs]
          have hpar_filt : ∀ m, F2MonoidRing.parity m (xs.filter d) = false := by
            intro m
            have hpf : ∀ zs : List InfMonomial,
                F2MonoidRing.parity m (zs.filter d) = (d m && F2MonoidRing.parity m zs) := by
              intro zs
              induction zs with
              | nil => simp [F2MonoidRing.parity, F2MonoidRing.xorList]
              | cons z zs' ih =>
                simp only [List.filter_cons]
                change _ = (d m && xor (decide (z = m)) (F2MonoidRing.parity m zs'))
                cases hdz : d z
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [ih]
                  by_cases hzm : z = m
                  · subst hzm; rw [hdz]; cases F2MonoidRing.parity z zs' <;> rfl
                  · rw [decide_eq_false hzm, Bool.false_xor]
                · change xor (decide (z = m)) (F2MonoidRing.parity m (zs'.filter d)) = _
                  rw [ih]
                  by_cases hzm : z = m
                  · subst hzm
                    rw [hdz, decide_eq_true rfl]
                    cases F2MonoidRing.parity z zs' <;> rfl
                  · rw [decide_eq_false hzm, Bool.false_xor, Bool.false_xor]
            rw [hpf xs]
            cases hpm : F2MonoidRing.parity m xs with
            | false => simp
            | true =>
              change (xor (g1 m) (g2 m) && true) = false
              rw [hdiff m hpm]; rfl
          exact F2MonoidRing.xorList_eq_false_of_parity_false (fun _ => true)
            (xs.filter d).length (xs.filter d) (Nat.le_refl _) hpar_filt
        rw [F2MonoidRing.xorList_xor, F2MonoidRing.xor_eq_false_iff] at hd0
        exact hd0
      have hmb' : F2MonoidRing.parity mb ys = true := hmb
      have hstep := houter
        (fun a => F2MonoidRing.xorList (fun b => decide (PartialCommMonoid.pmul a b = some (monomAdd ma mb))) ys)
        (fun a => decide (a = ma))
        (fun a hpa => by
          rw [hinner a]
          by_cases ham : a = ma
          · simp only [ham, ↓reduceIte, hmb', decide_true]
          · simp only [ham, ↓reduceIte, hpa, decide_false])
      rw [hstep]
      exact hma
  rw [hfg] at hcoeff
  change F2MonoidRing.coeff F2MonoidRing.zero (monomAdd ma mb) = true at hcoeff
  rw [F2MonoidRing.coeff_zero] at hcoeff
  cases hcoeff

/-- Dual numbers R_sep = PolyInf[t]/(t^2) implemented as PolyInf x PolyInf. -/
abbrev RSep : Type := PolyInf × PolyInf

instance instCommRingRSep : CommRing RSep where
  zero := (CommRing.zero, CommRing.zero)
  one := (CommRing.one, CommRing.zero)
  add := fun a b => (CommRing.add a.1 b.1, CommRing.add a.2 b.2)
  neg := fun a => (CommRing.neg a.1, CommRing.neg a.2)
  mul := fun a b => (CommRing.mul a.1 b.1, CommRing.add (CommRing.mul a.1 b.2) (CommRing.mul a.2 b.1))
  add_assoc := fun a b c => Prod.ext (CommRing.add_assoc _ _ _) (CommRing.add_assoc _ _ _)
  zero_add := fun a => Prod.ext (CommRing.zero_add _) (CommRing.zero_add _)
  add_zero := fun a => Prod.ext (CommRing.add_zero _) (CommRing.add_zero _)
  add_left_neg := fun a => Prod.ext (CommRing.add_left_neg _) (CommRing.add_left_neg _)
  add_comm := fun a b => Prod.ext (CommRing.add_comm _ _) (CommRing.add_comm _ _)
  mul_assoc := fun a b c => Prod.ext (CommRing.mul_assoc _ _ _) (by
    simp only [CommRing.left_distrib, CommRing.right_distrib, CommRing.mul_assoc, CommRing.add_assoc])
  one_mul := fun a => Prod.ext (CommRing.one_mul _) (by
    dsimp only; rw [CommRing.one_mul, CommRing.zero_mul, CommRing.add_zero])
  mul_one := fun a => Prod.ext (CommRing.mul_one _) (by
    dsimp only; rw [CommRing.mul_zero, CommRing.mul_one, CommRing.zero_add])
  mul_comm := fun a b => Prod.ext (CommRing.mul_comm _ _) (by
    rw [CommRing.mul_comm a.1 b.2, CommRing.mul_comm a.2 b.1, CommRing.add_comm])
  left_distrib := fun a b c => Prod.ext (CommRing.left_distrib _ _ _) (by
    simp only [CommRing.left_distrib]
    rw [CommRing.add_assoc, ← CommRing.add_assoc (CommRing.mul a.1 c.2),
        CommRing.add_comm (CommRing.mul a.1 c.2) (CommRing.mul a.2 b.1),
        CommRing.add_assoc (CommRing.mul a.2 b.1), ← CommRing.add_assoc])

/-- The trivial Gabriel filter (only top in F): tau(R) = 0, every ideal is tau-pure, finite type. -/
def trivialFilter (R : Type) [CommRing R] : GabrielFilter R where
  mem := fun I => I.carrier CommRing.one
  top_mem := trivial
  upward := fun h1 hle => hle CommRing.one h1
  trans := fun {I J} hJ hcol => by
    have h := hcol CommRing.one hJ
    change I.carrier (CommRing.mul CommRing.one CommRing.one) at h
    rwa [CommRing.one_mul] at h

theorem trivialFilter_isFiniteType (R : Type) [CommRing R] :
    (trivialFilter R).IsFiniteType := by
  intro I hI
  refine ⟨Ideal.ofList [CommRing.one], ⟨[CommRing.one], rfl⟩,
    Ideal.mem_ofList_of_mem (List.Mem.head []), Ideal.ofList_le fun a ha => ?_⟩
  cases ha with
  | head => exact hI
  | tail _ h => cases h

theorem trivialFilter_tauIdeal_iff {R : Type} [CommRing R] (x : R) :
    (trivialFilter R).tauIdeal.carrier x ↔ x = CommRing.zero := by
  constructor
  · intro hx
    change CommRing.mul CommRing.one x = CommRing.zero at hx
    rwa [CommRing.one_mul] at hx
  · intro hx
    change CommRing.mul CommRing.one x = CommRing.zero
    rw [CommRing.one_mul, hx]

theorem trivialFilter_all_tauPure {R : Type} [CommRing R] (I : Ideal R) :
    (trivialFilter R).IsTauPure I := by
  intro r hr
  change I.carrier (CommRing.mul CommRing.one r) at hr
  rwa [CommRing.one_mul] at hr

/-- The ideal (t) = { (0, b) } of RSep. -/
def tIdeal : Ideal RSep where
  carrier := fun x => x.1 = CommRing.zero
  zero_mem := rfl
  add_mem := fun ha hb => by change CommRing.add _ _ = CommRing.zero; rw [ha, hb, CommRing.zero_add]
  mul_mem := fun r _ ha => by change CommRing.mul _ _ = CommRing.zero; rw [ha, CommRing.mul_zero]

/-- Theorem 4A: Every annihilator ideal of RSep is one of {0, (t), RSep}, so RSep
    satisfies ACC on tau-pure annihilators (and hence N_tau(RSep) is tau-nilpotent). -/
theorem rsep_ann_trichotomy (S : RSep → Prop) :
    (trivialFilter RSep).tauAnn S = Ideal.bot RSep ∨
    (trivialFilter RSep).tauAnn S = tIdeal ∨
    (trivialFilter RSep).tauAnn S = Ideal.top RSep := by
  open Classical in
  by_cases h1 : ∃ s, S s ∧ s.1 ≠ CommRing.zero
  · left
    obtain ⟨s, hs, hs1⟩ := h1
    apply Ideal.ext; intro r; constructor
    · intro hr
      have h0 := (trivialFilter_tauIdeal_iff _).mp (hr s hs)
      have hf1 : CommRing.mul r.1 s.1 = CommRing.zero := congrArg Prod.fst h0
      have hr1 : r.1 = CommRing.zero := by
        rcases polyInf_integral_domain r.1 s.1 hf1 with h | h
        · exact h
        · exact False.elim (hs1 h)
      have hf2 : CommRing.add (CommRing.mul r.1 s.2) (CommRing.mul r.2 s.1) = CommRing.zero :=
        congrArg Prod.snd h0
      rw [hr1, CommRing.zero_mul, CommRing.zero_add] at hf2
      have hr2 : r.2 = CommRing.zero := by
        rcases polyInf_integral_domain r.2 s.1 hf2 with h | h
        · exact h
        · exact False.elim (hs1 h)
      exact Prod.ext hr1 hr2
    · intro hr; rw [hr]; exact ((trivialFilter RSep).tauAnn S).zero_mem
  · by_cases h2 : ∃ s, S s ∧ s.2 ≠ CommRing.zero
    · right; left
      obtain ⟨s, hs, hs2⟩ := h2
      apply Ideal.ext; intro r; constructor
      · intro hr
        have h0 := (trivialFilter_tauIdeal_iff _).mp (hr s hs)
        have hs1 : s.1 = CommRing.zero := by
          apply Classical.byContradiction; intro hne; exact h1 ⟨s, hs, hne⟩
        have hf2 : CommRing.add (CommRing.mul r.1 s.2) (CommRing.mul r.2 s.1) = CommRing.zero :=
          congrArg Prod.snd h0
        rw [hs1, CommRing.mul_zero, CommRing.add_zero] at hf2
        rcases polyInf_integral_domain r.1 s.2 hf2 with hr1 | hcontra
        · exact hr1
        · exact False.elim (hs2 hcontra)
      · intro hr1 s' hs'
        rw [trivialFilter_tauIdeal_iff]
        have hs'1 : s'.1 = CommRing.zero := by
          apply Classical.byContradiction; intro hne; exact h1 ⟨s', hs', hne⟩
        exact Prod.ext (by change CommRing.mul r.1 s'.1 = CommRing.zero; rw [hr1, CommRing.zero_mul])
          (by change CommRing.add (CommRing.mul r.1 s'.2) (CommRing.mul r.2 s'.1) = CommRing.zero
              rw [hr1, hs'1, CommRing.zero_mul, CommRing.mul_zero, CommRing.zero_add])
    · right; right
      apply Ideal.ext; intro r; constructor
      · intro _; trivial
      · intro _ s' hs'
        rw [trivialFilter_tauIdeal_iff]
        have hs'1 : s'.1 = CommRing.zero := by
          apply Classical.byContradiction; intro hne; exact h1 ⟨s', hs', hne⟩
        have hs'2 : s'.2 = CommRing.zero := by
          apply Classical.byContradiction; intro hne; exact h2 ⟨s', hs', hne⟩
        have hs'0 : s' = CommRing.zero := Prod.ext hs'1 hs'2
        rw [hs'0, CommRing.mul_zero]

theorem rsep_accTauAnn : (trivialFilter RSep).AccTauAnn := by
  open Classical in
  intro S hchain
  have hmono : ∀ m n, m ≤ n → Ideal.le ((trivialFilter RSep).tauAnn (S m)) ((trivialFilter RSep).tauAnn (S n)) := by
    intro m n hmn
    induction hmn with
    | refl => exact Ideal.le_refl _
    | step _ ih => exact Ideal.le_trans ih (hchain _)
  by_cases htop : ∃ N, (trivialFilter RSep).tauAnn (S N) = Ideal.top RSep
  · obtain ⟨N, hN⟩ := htop
    refine ⟨N, fun n hn => ?_⟩
    rw [hN]
    apply Ideal.le_antisymm (fun _ _ => trivial)
    rw [← hN]; exact hmono N n hn
  · by_cases ht : ∃ N, (trivialFilter RSep).tauAnn (S N) = tIdeal
    · obtain ⟨N, hN⟩ := ht
      refine ⟨N, fun n hn => ?_⟩
      rcases rsep_ann_trichotomy (S n) with hbot | hti | htop'
      · exfalso
        have hle := hmono N n hn
        rw [hN, hbot] at hle
        have h01 : ((CommRing.zero : PolyInf), (CommRing.one : PolyInf)) = CommRing.zero :=
          hle _ rfl
        have h10 : (CommRing.one : PolyInf) = CommRing.zero := congrArg Prod.snd h01
        have hcoeff := congrArg (fun x => F2MonoidRing.coeff x PartialCommMonoid.one) h10
        change F2MonoidRing.coeff (F2MonoidRing.monomial PartialCommMonoid.one) PartialCommMonoid.one =
          F2MonoidRing.coeff F2MonoidRing.zero PartialCommMonoid.one at hcoeff
        rw [F2MonoidRing.coeff_monomial_self, F2MonoidRing.coeff_zero] at hcoeff
        cases hcoeff
      · rw [hti, hN]
      · exact False.elim (htop ⟨n, htop'⟩)
    · refine ⟨0, fun n _ => ?_⟩
      rcases rsep_ann_trichotomy (S n) with hbot | hti | htop'
      · rcases rsep_ann_trichotomy (S 0) with hbot0 | hti0 | htop0
        · rw [hbot, hbot0]
        · exact False.elim (ht ⟨0, hti0⟩)
        · exact False.elim (htop ⟨0, htop0⟩)
      · exact False.elim (ht ⟨n, hti⟩)
      · exact False.elim (htop ⟨n, htop'⟩)

/-- Infinite strictly ascending chain of tau-pure prime ideals in RSep:
    P_n = { (f, g) | every monomial in supp(f) involves some variable x_i with i < n }. -/
def primeChain (n : Nat) : Ideal RSep where
  carrier := fun x => ∀ m : InfMonomial, F2MonoidRing.coeff x.1 m = true → ∃ i < n, 0 < m.deg i
  zero_mem := fun _ h => by
    change F2MonoidRing.coeff F2MonoidRing.zero _ = true at h
    rw [F2MonoidRing.coeff_zero] at h; cases h
  add_mem := fun {a b} ha hb m hm => by
    change F2MonoidRing.coeff (F2MonoidRing.add a.1 b.1) m = true at hm
    rw [F2MonoidRing.coeff_add] at hm
    cases h1 : F2MonoidRing.coeff a.1 m with
    | true => exact ha m h1
    | false =>
      rw [h1, Bool.false_xor] at hm
      exact hb m hm
  mul_mem := fun r a ha m hm => by
    have hmul : F2MonoidRing.coeff (F2MonoidRing.mul r.1 a.1) m = true := hm
    revert hmul ha
    cases r with | mk r1 r2 =>
    cases a with | mk a1 a2 =>
    induction r1 using Quot.ind with | _ xs =>
    induction a1 using Quot.ind with | _ ys =>
      intro ha hm
      change F2MonoidRing.parity m (F2MonoidRing.listMul xs ys) = true at hm
      rw [F2MonoidRing.parity_listMul] at hm
      open Classical in
      apply Classical.byContradiction
      intro hno
      have hzero_m : ∀ i < n, m.deg i = 0 := fun i hi => by
        apply Classical.byContradiction; intro hpos; exact hno ⟨i, hi, by omega⟩
      have hinner : ∀ u : InfMonomial,
          F2MonoidRing.xorList (fun v => decide (PartialCommMonoid.pmul u v = some m)) ys = false := by
        intro u
        have huniq : ∀ v1 v2, PartialCommMonoid.pmul u v1 = some m →
            PartialCommMonoid.pmul u v2 = some m → v1 = v2 := by
          intro v1 v2 h1 h2
          have e1 := Option.some.inj h1; have e2 := Option.some.inj h2
          apply InfMonomial.ext; intro i
          have d1 : u.deg i + v1.deg i = m.deg i := congrArg (fun z => z.deg i) e1
          have d2 : u.deg i + v2.deg i = m.deg i := congrArg (fun z => z.deg i) e2
          omega
        by_cases hex : ∃ v, PartialCommMonoid.pmul u v = some m
        · obtain ⟨v0, hv0⟩ := hex
          have hconv : (fun v => decide (PartialCommMonoid.pmul u v = some m)) = (fun v => decide (v = v0)) := by
            funext v
            by_cases hvv0 : v = v0
            · subst hvv0; rw [decide_eq_true hv0, decide_eq_true rfl]
            · rw [decide_eq_false (fun h => hvv0 (huniq v v0 h hv0)), decide_eq_false hvv0]
          rw [hconv]
          cases hpv : F2MonoidRing.parity v0 ys with
          | false => exact hpv
          | true =>
            exfalso
            obtain ⟨i, hin, hpos⟩ := ha v0 hpv
            have di : u.deg i + v0.deg i = m.deg i := congrArg (fun z => z.deg i) (Option.some.inj hv0)
            have hmi := hzero_m i hin
            omega
        · have hconv : (fun v => decide (PartialCommMonoid.pmul u v = some m)) = fun _ => false := by
            funext v; exact decide_eq_false (fun h => hex ⟨v, h⟩)
          rw [hconv]; exact F2MonoidRing.xorList_false ys
      have hconv_all : (fun u => F2MonoidRing.xorList (fun v => decide (PartialCommMonoid.pmul u v = some m)) ys) =
          fun _ => false := funext hinner
      rw [hconv_all, F2MonoidRing.xorList_false] at hm
      cases hm

/-- Computable test: all variables x_i with i < n have degree 0 in m. -/
def isZeroBelow : Nat → InfMonomial → Bool
  | 0, _ => true
  | n + 1, m => isZeroBelow n m && (m.deg n == 0)

theorem isZeroBelow_eq_true_iff (n : Nat) (m : InfMonomial) :
    isZeroBelow n m = true ↔ ∀ i < n, m.deg i = 0 := by
  induction n with
  | zero =>
    simp only [isZeroBelow, true_iff]
    intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    simp only [isZeroBelow, Bool.and_eq_true, ih, beq_iff_eq]
    constructor
    · rintro ⟨hk, hlast⟩ i hi
      by_cases hik : i = k
      · rw [hik]; exact hlast
      · exact hk i (by omega)
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

/-- Projection erasing all variables x_i with i < n. -/
def killBelow (n : Nat) (x : PolyInf) : PolyInf :=
  Quot.lift (fun xs => Quot.mk F2MonoidRing.listEquiv (xs.filter (isZeroBelow n)))
    (fun xs ys h => Quot.sound fun m => by
      open Classical in
      have hpf : ∀ zs : List InfMonomial,
          F2MonoidRing.parity m (zs.filter (isZeroBelow n)) =
          (isZeroBelow n m && F2MonoidRing.parity m zs) := by
        intro zs
        induction zs with
        | nil => simp [F2MonoidRing.parity, F2MonoidRing.xorList]
        | cons z zs' ih =>
          simp only [List.filter_cons]
          change _ = (isZeroBelow n m && xor (decide (z = m)) (F2MonoidRing.parity m zs'))
          cases hdz : isZeroBelow n z
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ih]
            by_cases hzm : z = m
            · subst hzm; rw [hdz]; cases F2MonoidRing.parity z zs' <;> rfl
            · rw [decide_eq_false hzm, Bool.false_xor]
          · change xor (decide (z = m)) (F2MonoidRing.parity m (zs'.filter (isZeroBelow n))) = _
            rw [ih]
            by_cases hzm : z = m
            · subst hzm; rw [hdz, decide_eq_true rfl]; simp
            · rw [decide_eq_false hzm, Bool.false_xor, Bool.false_xor]
      rw [hpf xs, hpf ys, h m]) x

private theorem coeff_killBelow (n : Nat) (x : PolyInf) (m : InfMonomial) :
    F2MonoidRing.coeff (killBelow n x) m = (isZeroBelow n m && F2MonoidRing.coeff x m) := by
  open Classical in
  induction x using Quot.ind with | _ xs =>
    change F2MonoidRing.parity m (xs.filter (isZeroBelow n)) = (isZeroBelow n m && F2MonoidRing.parity m xs)
    induction xs with
    | nil => simp [F2MonoidRing.parity, F2MonoidRing.xorList]
    | cons z zs' ih =>
      simp only [List.filter_cons]
      change _ = (isZeroBelow n m && xor (decide (z = m)) (F2MonoidRing.parity m zs'))
      cases hdz : isZeroBelow n z
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        by_cases hzm : z = m
        · subst hzm; rw [hdz]; cases F2MonoidRing.parity z zs' <;> rfl
        · rw [decide_eq_false hzm, Bool.false_xor]
      · change xor (decide (z = m)) (F2MonoidRing.parity m (zs'.filter (isZeroBelow n))) = _
        rw [ih]
        by_cases hzm : z = m
        · subst hzm; rw [hdz, decide_eq_true rfl]; cases F2MonoidRing.parity z zs' <;> rfl
        · rw [decide_eq_false hzm, Bool.false_xor, Bool.false_xor]

private theorem killBelow_eq_zero_iff (n : Nat) (x : RSep) :
    (primeChain n).carrier x ↔ killBelow n x.1 = CommRing.zero := by
  open Classical in
  constructor
  · intro hx
    apply F2MonoidRing.ext; intro m
    change F2MonoidRing.coeff (killBelow n x.1) m = F2MonoidRing.coeff F2MonoidRing.zero m
    rw [coeff_killBelow, F2MonoidRing.coeff_zero]
    cases hc : F2MonoidRing.coeff x.1 m with
    | false => simp
    | true =>
      obtain ⟨i, hin, hpos⟩ := hx m hc
      cases hzb : isZeroBelow n m with
      | false => rfl
      | true =>
        have hall := (isZeroBelow_eq_true_iff n m).mp hzb
        have := hall i hin
        omega
  · intro h0 m hm
    have hc := congrArg (fun z => F2MonoidRing.coeff z m) h0
    change F2MonoidRing.coeff (killBelow n x.1) m = F2MonoidRing.coeff F2MonoidRing.zero m at hc
    rw [coeff_killBelow, F2MonoidRing.coeff_zero, hm, Bool.and_true] at hc
    apply Classical.byContradiction; intro hno
    have hall : ∀ i < n, m.deg i = 0 := fun i hi =>
      Classical.byContradiction fun hne => hno ⟨i, hi, by omega⟩
    have htrue := (isZeroBelow_eq_true_iff n m).mpr hall
    rw [htrue] at hc
    cases hc

private theorem killBelow_mul (n : Nat) (a b : PolyInf) :
    killBelow n (CommRing.mul a b) = CommRing.mul (killBelow n a) (killBelow n b) := by
  open Classical in
  apply F2MonoidRing.ext; intro m
  induction a using Quot.ind with | _ xs =>
  induction b using Quot.ind with | _ ys =>
    rw [coeff_killBelow]
    change (isZeroBelow n m && F2MonoidRing.parity m (F2MonoidRing.listMul xs ys)) =
      F2MonoidRing.parity m (F2MonoidRing.listMul (xs.filter (isZeroBelow n)) (ys.filter (isZeroBelow n)))
    rw [F2MonoidRing.parity_listMul, F2MonoidRing.parity_listMul]
    let p : InfMonomial → Bool := isZeroBelow n
    have hfilt_xor : ∀ (g : InfMonomial → Bool) (zs : List InfMonomial),
        F2MonoidRing.xorList g (zs.filter p) = F2MonoidRing.xorList (fun z => p z && g z) zs := by
      intro g zs
      induction zs with
      | nil => rfl
      | cons z zs' ih =>
        simp only [List.filter_cons, F2MonoidRing.xorList]
        cases hpz : p z <;> simp [F2MonoidRing.xorList, ih]
    rw [hfilt_xor]
    have hpush : ∀ (c : Bool) (g : InfMonomial → Bool) (zs : List InfMonomial),
        (c && F2MonoidRing.xorList g zs) = F2MonoidRing.xorList (fun z => c && g z) zs := by
      intro c g zs
      induction zs with
      | nil => cases c <;> rfl
      | cons z zs' ih =>
        simp only [F2MonoidRing.xorList, ← ih]
        cases c <;> cases g z <;> cases F2MonoidRing.xorList g zs' <;> rfl
    rw [hpush]
    congr 1; funext u
    rw [hfilt_xor, hpush, hpush]
    congr 1; funext v
    by_cases huv : PartialCommMonoid.pmul u v = some m
    · rw [decide_eq_true huv, Bool.and_true, Bool.and_true]
      have hdeg : ∀ i, u.deg i + v.deg i = m.deg i := fun i => congrArg (fun z => z.deg i) (Option.some.inj huv)
      have hiff : (∀ i < n, m.deg i = 0) ↔ ((∀ i < n, u.deg i = 0) ∧ (∀ i < n, v.deg i = 0)) := by
        constructor
        · intro hm; exact ⟨fun i hi => by have := hm i hi; have := hdeg i; omega,
                           fun i hi => by have := hm i hi; have := hdeg i; omega⟩
        · rintro ⟨hu, hv⟩ i hi; have := hu i hi; have := hv i hi; have := hdeg i; omega
      dsimp only [p]
      cases hm0 : isZeroBelow n m with
      | true =>
        obtain ⟨hu0, hv0⟩ := hiff.mp ((isZeroBelow_eq_true_iff n m).mp hm0)
        rw [(isZeroBelow_eq_true_iff n u).mpr hu0, (isZeroBelow_eq_true_iff n v).mpr hv0]; rfl
      | false =>
        cases hu0 : isZeroBelow n u with
        | false => rfl
        | true =>
          cases hv0 : isZeroBelow n v with
          | false => rfl
          | true =>
            exfalso
            have hmtrue := (isZeroBelow_eq_true_iff n m).mpr
              (hiff.mpr ⟨(isZeroBelow_eq_true_iff n u).mp hu0, (isZeroBelow_eq_true_iff n v).mp hv0⟩)
            rw [hm0] at hmtrue; cases hmtrue
    · rw [decide_eq_false huv]; simp

/-- Theorem 4B: primeChain is an infinite strictly ascending chain of tau-pure prime ideals
    in RSep, so RSep fails ACC on tau-pure prime ideals (hence is not tau-Noetherian and
    does not have tau-Krull dimension). -/
theorem rsep_primeChain_strict :
    (∀ n, (primeChain n).IsPrime ∧ (trivialFilter RSep).IsTauPure (primeChain n)) ∧
    (∀ n, Ideal.lt (primeChain n) (primeChain (n + 1))) := by
  constructor
  · intro n
    refine ⟨⟨?_, ?_⟩, trivialFilter_all_tauPure _⟩
    · intro h1
      have h0 := (killBelow_eq_zero_iff n CommRing.one).mp h1
      have hc := congrArg (fun z => F2MonoidRing.coeff z PartialCommMonoid.one) h0
      change F2MonoidRing.coeff (killBelow n CommRing.one) PartialCommMonoid.one =
        F2MonoidRing.coeff F2MonoidRing.zero PartialCommMonoid.one at hc
      rw [coeff_killBelow, F2MonoidRing.coeff_zero] at hc
      have htrue : isZeroBelow n PartialCommMonoid.one = true :=
        (isZeroBelow_eq_true_iff n PartialCommMonoid.one).mpr (fun _ _ => rfl)
      rw [htrue, Bool.true_and] at hc
      have hone : F2MonoidRing.coeff (CommRing.one : PolyInf) PartialCommMonoid.one = true :=
        F2MonoidRing.coeff_monomial_self PartialCommMonoid.one
      rw [hone] at hc
      cases hc
    · intro a b hab
      rw [killBelow_eq_zero_iff] at hab
      change killBelow n (CommRing.mul a.1 b.1) = CommRing.zero at hab
      rw [killBelow_mul] at hab
      rcases polyInf_integral_domain _ _ hab with ha | hb
      · exact Or.inl ((killBelow_eq_zero_iff n a).mpr ha)
      · exact Or.inr ((killBelow_eq_zero_iff n b).mpr hb)
  · intro n
    refine ⟨fun x hx m hm => by obtain ⟨i, hi, hp⟩ := hx m hm; exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩, ?_⟩
    intro heq
    let xn_mon : InfMonomial := ⟨fun i => if i = n then 1 else 0,
      ⟨n + 1, fun i hi => by
        split
        · omega
        · rfl⟩⟩
    let xn : RSep := (F2MonoidRing.monomial xn_mon, CommRing.zero)
    have hin : (primeChain (n + 1)).carrier xn := by
      open Classical in
      intro m hm
      rw [F2MonoidRing.coeff_monomial] at hm
      have hmeq : xn_mon = m := of_decide_eq_true hm
      subst hmeq
      refine ⟨n, Nat.lt_succ_self n, ?_⟩
      change 0 < if n = n then 1 else 0
      simp
    rw [← heq] at hin
    obtain ⟨i, hin', hpos⟩ := hin xn_mon (F2MonoidRing.coeff_monomial_self xn_mon)
    change 0 < if i = n then 1 else 0 at hpos
    split at hpos
    · omega
    · omega

end SeparationDualRing

/-! ## Section 9: Master Resolution Theorem for Problem 11.10 -/

/-- Complete formal resolution of Open Problem 11.10 (Pandey & Pandey, 2026, p. 345):
    1. (Positive criterion) For every commutative ring R and hereditary torsion theory tau
       of finite type, N_tau(R) = sqrt(tau(R)), and ACC on tau-pure annihilator ideals
       implies N_tau(R) is tau-nilpotent.
    2. (Krull dimension cannot be dropped) There exists a commutative ring R with a
       nontrivial finite-type hereditary torsion theory tau (hence FIS-invariant) whose
       tau-pure prime radical N_tau(R) is NOT tau-nilpotent (and R fails ACC on tau-pure
       annihilators).
    3. (Finite type cannot be dropped) Over the atomless Boolean quotient ring RBool with
       the Dickson torsion theory tau_D, tau_D(RBool) = 0 yet N_{tau_D}(RBool) = RBool
       is NOT tau_D-nilpotent.
    4. (Strict separation from tau-Krull dimension) There exists a commutative ring RSep
       with a finite-type hereditary torsion theory tau satisfying ACC on tau-pure
       annihilators (so N_tau(RSep) is tau-nilpotent by (1)) that has an infinite strictly
       ascending chain of tau-pure prime ideals (hence fails tau-Noetherianity and
       tau-Krull dimension). -/
theorem problem_11_10_complete_resolution :
    (∀ (R : Type) [CommRing R] (F : GabrielFilter R),
      F.IsFiniteType → F.AccTauAnn → F.IsTauNilpotent F.tauPurePrimeRadical) ∧
    (DyadicChain.prodFilter.IsFiniteType ∧
      (∃ r : DyadicChain.RProd, DyadicChain.prodFilter.tauIdeal.carrier r ∧ r ≠ CommRing.zero) ∧
      ¬ DyadicChain.prodFilter.IsTauNilpotent DyadicChain.prodFilter.tauPurePrimeRadical ∧
      ¬ DyadicChain.prodFilter.AccTauAnn) ∧
    ((DicksonBoolean.dicksonFilter DicksonBoolean.RBool).tauIdeal = Ideal.bot DicksonBoolean.RBool ∧
      (DicksonBoolean.dicksonFilter DicksonBoolean.RBool).tauPurePrimeRadical = Ideal.top DicksonBoolean.RBool ∧
      ¬ (DicksonBoolean.dicksonFilter DicksonBoolean.RBool).IsTauNilpotent
        (DicksonBoolean.dicksonFilter DicksonBoolean.RBool).tauPurePrimeRadical) ∧
    ((SeparationDualRing.trivialFilter SeparationDualRing.RSep).IsFiniteType ∧
      (SeparationDualRing.trivialFilter SeparationDualRing.RSep).AccTauAnn ∧
      (SeparationDualRing.trivialFilter SeparationDualRing.RSep).IsTauNilpotent
        (SeparationDualRing.trivialFilter SeparationDualRing.RSep).tauPurePrimeRadical ∧
      (∀ n, (SeparationDualRing.primeChain n).IsPrime ∧
        (SeparationDualRing.trivialFilter SeparationDualRing.RSep).IsTauPure (SeparationDualRing.primeChain n)) ∧
      (∀ n, Ideal.lt (SeparationDualRing.primeChain n) (SeparationDualRing.primeChain (n + 1)))) := by
  refine ⟨fun R _ F hFT hAcc => GabrielFilter.tauNilpotent_of_accTauAnn F hFT hAcc, ?_, ?_, ?_⟩
  · exact ⟨DyadicChain.prodFilter_isFiniteType,
      ⟨(CommRing.zero, true), DyadicChain.prodFilter_tauIdeal_nontrivial⟩,
      DyadicChain.counterexample_not_tauNilpotent,
      DyadicChain.counterexample_not_accTauAnn⟩
  · exact ⟨DicksonBoolean.dickson_tauIdeal_eq_bot,
      DicksonBoolean.dickson_boolean_not_tauNilpotent.1,
      DicksonBoolean.dickson_boolean_not_tauNilpotent.2⟩
  · exact ⟨SeparationDualRing.trivialFilter_isFiniteType SeparationDualRing.RSep,
      SeparationDualRing.rsep_accTauAnn,
      GabrielFilter.tauNilpotent_of_accTauAnn _
        (SeparationDualRing.trivialFilter_isFiniteType SeparationDualRing.RSep)
        SeparationDualRing.rsep_accTauAnn,
      SeparationDualRing.rsep_primeChain_strict.1,
      SeparationDualRing.rsep_primeChain_strict.2⟩

end TauPurePrimeRadical

#print axioms TauPurePrimeRadical.GabrielFilter.tauPurePrimeRadical_eq_radical_of_finiteType
#print axioms TauPurePrimeRadical.GabrielFilter.tauNilpotent_of_accTauAnn
#print axioms TauPurePrimeRadical.DyadicChain.counterexample_not_tauNilpotent
#print axioms TauPurePrimeRadical.DicksonBoolean.dickson_boolean_not_tauNilpotent
#print axioms TauPurePrimeRadical.SeparationDualRing.rsep_accTauAnn
#print axioms TauPurePrimeRadical.SeparationDualRing.rsep_primeChain_strict
#print axioms TauPurePrimeRadical.problem_11_10_complete_resolution

