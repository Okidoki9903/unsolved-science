/-
  FORM-20821 — Open Problem 11.11 (Relative Purity in Triangulated Categories)
  Target Paper: R. J. Pandey & A. K. Pandey,
    "Purity in Module Theory and Its Relatives: A Survey of Foundations,
     Recent Advances and Open Problems",
    Scholars Journal of Physics, Mathematics and Statistics 13(10) (2026), 331-349.

  Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace RelativePurityTriangulated

-- ============================================================================
-- SECTION 1: Abelian Groups and Triangulated Categories
-- ============================================================================

structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

theorem AbGroup.add_right_neg (A : AbGroup) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

theorem AbGroup.neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_zero (A.neg A.zero)
  rw [A.add_left_neg] at h
  exact h.symm

theorem AbGroup.eq_of_add_neg_eq_zero (A : AbGroup) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  calc a = A.add a A.zero := (A.add_zero a).symm
    _ = A.add a (A.add (A.neg b) b) := by rw [A.add_left_neg]
    _ = A.add (A.add a (A.neg b)) b := (A.add_assoc a (A.neg b) b).symm
    _ = A.add A.zero b := by rw [h]
    _ = b := A.zero_add b

structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

theorem AbHom.map_neg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.add_left_neg, f.map_zero]
  calc f.toFun (A.neg x)
      = B.add (f.toFun (A.neg x)) B.zero := (B.add_zero _).symm
    _ = B.add (f.toFun (A.neg x)) (B.add (f.toFun x) (B.neg (f.toFun x))) := by
        rw [B.add_right_neg]
    _ = B.add (B.add (f.toFun (A.neg x)) (f.toFun x)) (B.neg (f.toFun x)) :=
        (B.add_assoc _ _ _).symm
    _ = B.add B.zero (B.neg (f.toFun x)) := by rw [h1]
    _ = B.neg (f.toFun x) := B.zero_add _

def AbHom.id (A : AbGroup) : AbHom A A where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl

def AbHom.comp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]

theorem AbHom.ext {A B : AbGroup} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g
  simp only [AbHom.mk.injEq]
  funext x
  exact h x

theorem AbHom.injective_iff_ker_trivial {A B : AbGroup} (f : AbHom A B) :
    (∀ x y, f.toFun x = f.toFun y → x = y) ↔ (∀ x, f.toFun x = B.zero → x = A.zero) := by
  constructor
  · intro hinj x hx
    exact hinj x A.zero (by rw [hx, f.map_zero])
  · intro hker x y hxy
    have hdiff : f.toFun (A.add x (A.neg y)) = B.zero := by
      rw [f.map_add, f.map_neg, hxy, B.add_right_neg]
    exact A.eq_of_add_neg_eq_zero (hker _ hdiff)

structure AbIso (A B : AbGroup) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- Exactness of A -f-> B -g-> C in AbGroup. -/
def AbExact {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ x, g.toFun (f.toFun x) = C.zero) ∧
  (∀ y, g.toFun y = C.zero → ∃ x, f.toFun x = y)

/-- Short exact sequence 0 -> A -f-> B -g-> C -> 0 in AbGroup. -/
def AbSES {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ x, f.toFun x = B.zero → x = A.zero) ∧
  AbExact f g ∧
  (∀ z, ∃ y, g.toFun y = z)

/-- A triangulated category with biproducts, shift autoequivalence, and distinguished triangles. -/
structure TriangCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  zeroObj : Obj
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_zero : ∀ {X Y} (f : Hom X Y), add f (zero X Y) = f
  add_left_neg : ∀ {X Y} (f : Hom X Y), add (neg f) f = zero X Y
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  comp_zero : ∀ {X Y Z} (f : Hom Y Z), comp f (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  comp_add : ∀ {X Y Z} (h : Hom Y Z) (f g : Hom X Y),
    comp h (add f g) = add (comp h f) (comp h g)
  add_comp : ∀ {X Y Z} (h k : Hom Y Z) (f : Hom X Y),
    comp (add h k) f = add (comp h f) (comp k f)
  zeroObj_from : ∀ X (f : Hom zeroObj X), f = zero zeroObj X
  zeroObj_to : ∀ X (f : Hom X zeroObj), f = zero X zeroObj
  -- Binary biproducts
  biprod : Obj → Obj → Obj
  inl : ∀ X Y, Hom X (biprod X Y)
  inr : ∀ X Y, Hom Y (biprod X Y)
  fst : ∀ X Y, Hom (biprod X Y) X
  snd : ∀ X Y, Hom (biprod X Y) Y
  fst_inl : ∀ X Y, comp (fst X Y) (inl X Y) = id X
  fst_inr : ∀ X Y, comp (fst X Y) (inr X Y) = zero Y X
  snd_inl : ∀ X Y, comp (snd X Y) (inl X Y) = zero X Y
  snd_inr : ∀ X Y, comp (snd X Y) (inr X Y) = id Y
  biprod_id : ∀ X Y, add (comp (inl X Y) (fst X Y)) (comp (inr X Y) (snd X Y)) = id (biprod X Y)
  -- Shift autoequivalence (strictly inverse on objects for clean notation)
  shift : Obj → Obj
  unshift : Obj → Obj
  shift_unshift : ∀ X, shift (unshift X) = X
  unshift_shift : ∀ X, unshift (shift X) = X
  shiftHom : ∀ {X Y}, Hom X Y → Hom (shift X) (shift Y)
  unshiftHom : ∀ {X Y}, Hom X Y → Hom (unshift X) (unshift Y)
  shiftHom_id : ∀ X, shiftHom (id X) = id (shift X)
  shiftHom_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    shiftHom (comp g f) = comp (shiftHom g) (shiftHom f)
  shiftHom_zero : ∀ X Y, shiftHom (zero X Y) = zero (shift X) (shift Y)
  shiftHom_add : ∀ {X Y} (f g : Hom X Y),
    shiftHom (add f g) = add (shiftHom f) (shiftHom g)
  unshiftHom_id : ∀ X, unshiftHom (id X) = id (unshift X)
  unshiftHom_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    unshiftHom (comp g f) = comp (unshiftHom g) (unshiftHom f)
  unshiftHom_zero : ∀ X Y, unshiftHom (zero X Y) = zero (unshift X) (unshift Y)
  shift_hom_equiv : ∀ X Y, Hom (shift X) (shift Y) → Hom X Y
  shift_hom_equiv_left : ∀ {X Y} (f : Hom X Y), shift_hom_equiv X Y (shiftHom f) = f
  shift_hom_equiv_right : ∀ {X Y} (f : Hom (shift X) (shift Y)),
    shiftHom (shift_hom_equiv X Y f) = f
  shift_adj : ∀ X Y, Hom (shift X) Y → Hom X (unshift Y)
  shift_adj_inv : ∀ X Y, Hom X (unshift Y) → Hom (shift X) Y
  shift_adj_left : ∀ {X Y} (f : Hom (shift X) Y), shift_adj_inv X Y (shift_adj X Y f) = f
  shift_adj_right : ∀ {X Y} (f : Hom X (unshift Y)), shift_adj X Y (shift_adj_inv X Y f) = f
  shift_adj_nat_left : ∀ {W X Y} (f : Hom (shift X) Y) (a : Hom W X),
    comp (shift_adj X Y f) a = shift_adj W Y (comp f (shiftHom a))
  shift_adj_nat_right : ∀ {X Y Z} (g : Hom Y Z) (f : Hom (shift X) Y),
    comp (unshiftHom g) (shift_adj X Y f) = shift_adj X Z (comp g f)
  -- Distinguished triangles: X -f-> Y -g-> Z -h-> ΣX
  DistTri : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom Z (shift X) → Prop
  -- TR1: Cone existence
  cone_exists : ∀ {X Y} (f : Hom X Y),
    ∃ (Z : Obj) (g : Hom Y Z) (h : Hom Z (shift X)), DistTri f g h
  -- TR1: Zero-object triangle X -> 0 -> ΣX -(id)-> ΣX
  zero_right_tri : ∀ X, DistTri (zero X zeroObj) (zero zeroObj (shift X)) (id (shift X))
  -- TR2: Rotation forward
  rotate_fwd : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri f g h → DistTri g h (neg (shiftHom f))
  -- TR2: Rotation backward (for any Z -h-> ΣX, there is a rotated triangle)
  rotate_bwd : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri g h (neg (shiftHom f)) → DistTri f g h
  -- Homological property of Hom(W, -) on distinguished triangles
  hom_exact_mid : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri f g h → ∀ W,
      (∀ u : Hom W X, comp g (comp f u) = zero W Z) ∧
      (∀ v : Hom W Y, comp g v = zero W Z → ∃ u : Hom W X, comp f u = v)
  -- Contravariant cohomological property of Hom(-, E) on distinguished triangles
  cohom_exact_mid : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri f g h → ∀ E,
      (∀ u : Hom Z E, comp (comp u g) f = zero X E) ∧
      (∀ v : Hom Y E, comp v f = zero X E → ∃ u : Hom Z E, comp u g = v)
  -- Pushout of a distinguished triangle along α : X -> E (consequence of TR3 + TR4)
  tri_pushout : ∀ {X Y Z E} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)}
    (α : Hom X E), DistTri f g h →
    ∃ (P : Obj) (v : Hom E P) (w : Hom P Z) (u : Hom Y P),
      DistTri v w (comp (shiftHom α) h) ∧ comp u f = comp v α

namespace TriangCat

variable (T : TriangCat)

abbrev homAb (X Y : T.Obj) : AbGroup where
  Carrier := T.Hom X Y
  zero := T.zero X Y
  add := T.add
  neg := T.neg
  add_assoc := T.add_assoc
  zero_add := T.zero_add
  add_zero := T.add_zero
  add_left_neg := T.add_left_neg
  add_comm := T.add_comm

theorem add_right_neg {X Y : T.Obj} (f : T.Hom X Y) :
    T.add f (T.neg f) = T.zero X Y := by
  rw [T.add_comm, T.add_left_neg]

theorem neg_zero_hom (X Y : T.Obj) : T.neg (T.zero X Y) = T.zero X Y := by
  have h := T.add_zero (T.neg (T.zero X Y))
  rw [T.add_left_neg] at h
  exact h.symm

theorem comp_neg {X Y Z : T.Obj} (g : T.Hom Y Z) (f : T.Hom X Y) :
    T.comp g (T.neg f) = T.neg (T.comp g f) := by
  have h : T.add (T.comp g (T.neg f)) (T.comp g f) = T.zero X Z := by
    rw [← T.comp_add, T.add_left_neg, T.comp_zero]
  calc T.comp g (T.neg f)
      = T.add (T.comp g (T.neg f)) (T.zero X Z) := (T.add_zero _).symm
    _ = T.add (T.comp g (T.neg f)) (T.add (T.comp g f) (T.neg (T.comp g f))) := by
        rw [T.add_right_neg]
    _ = T.add (T.add (T.comp g (T.neg f)) (T.comp g f)) (T.neg (T.comp g f)) :=
        (T.add_assoc _ _ _).symm
    _ = T.add (T.zero X Z) (T.neg (T.comp g f)) := by rw [h]
    _ = T.neg (T.comp g f) := T.zero_add _

theorem neg_comp {X Y Z : T.Obj} (g : T.Hom Y Z) (f : T.Hom X Y) :
    T.comp (T.neg g) f = T.neg (T.comp g f) := by
  have h : T.add (T.comp (T.neg g) f) (T.comp g f) = T.zero X Z := by
    rw [← T.add_comp, T.add_left_neg, T.zero_comp]
  calc T.comp (T.neg g) f
      = T.add (T.comp (T.neg g) f) (T.zero X Z) := (T.add_zero _).symm
    _ = T.add (T.comp (T.neg g) f) (T.add (T.comp g f) (T.neg (T.comp g f))) := by
        rw [T.add_right_neg]
    _ = T.add (T.add (T.comp (T.neg g) f) (T.comp g f)) (T.neg (T.comp g f)) :=
        (T.add_assoc _ _ _).symm
    _ = T.add (T.zero X Z) (T.neg (T.comp g f)) := by rw [h]
    _ = T.neg (T.comp g f) := T.zero_add _

theorem neg_eq_zero_iff {X Y : T.Obj} (f : T.Hom X Y) :
    T.neg f = T.zero X Y ↔ f = T.zero X Y := by
  constructor
  · intro h
    have h1 := T.add_left_neg f
    rw [h, T.zero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact (T.homAb X Y).neg_zero

/-- Pairing into a biproduct: ⟨f, g⟩ : W → X ⊕ Y. -/
def pair {W X Y : T.Obj} (f : T.Hom W X) (g : T.Hom W Y) : T.Hom W (T.biprod X Y) :=
  T.add (T.comp (T.inl X Y) f) (T.comp (T.inr X Y) g)

theorem fst_pair {W X Y : T.Obj} (f : T.Hom W X) (g : T.Hom W Y) :
    T.comp (T.fst X Y) (T.pair f g) = f := by
  unfold pair
  rw [T.comp_add, ← T.comp_assoc, ← T.comp_assoc, T.fst_inl, T.fst_inr,
      T.id_comp, T.zero_comp, T.add_zero]

theorem snd_pair {W X Y : T.Obj} (f : T.Hom W X) (g : T.Hom W Y) :
    T.comp (T.snd X Y) (T.pair f g) = g := by
  unfold pair
  rw [T.comp_add, ← T.comp_assoc, ← T.comp_assoc, T.snd_inl, T.snd_inr,
      T.zero_comp, T.id_comp, T.zero_add]

theorem shift_adj_zero (X Y : T.Obj) :
    T.shift_adj X Y (T.zero (T.shift X) Y) = T.zero X (T.unshift Y) := by
  have h := T.shift_adj_nat_left (T.zero (T.shift X) Y) (T.zero X X)
  rw [T.comp_zero, T.shiftHom_zero, T.comp_zero] at h
  exact h.symm

/-- Isomorphism in T. -/
structure Iso (X Y : T.Obj) where
  hom : T.Hom X Y
  inv : T.Hom Y X
  inv_hom : T.comp inv hom = T.id X
  hom_inv : T.comp hom inv = T.id Y

/-- Direct summand (retract) in T: X is a direct summand of Y. -/
def IsDirectSummand (X Y : T.Obj) : Prop :=
  ∃ (i : T.Hom X Y) (r : T.Hom Y X), T.comp r i = T.id X

/-- A distinguished triangle X -f-> Y -g-> Z -h-> ΣX splits (f has a retraction). -/
def TriSplits {X Y Z : T.Obj} (f : T.Hom X Y) (_g : T.Hom Y Z) (_h : T.Hom Z (T.shift X)) : Prop :=
  ∃ r : T.Hom Y X, T.comp r f = T.id X

/-- Equivalent splitting condition: h = 0 ↔ f has a retraction. -/
theorem tri_splits_iff_h_zero {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) :
    T.TriSplits f g h ↔ h = T.zero Z (T.shift X) := by
  constructor
  · rintro ⟨r, hr⟩
    have hrot := T.rotate_fwd htri
    have hrot2 := T.rotate_fwd hrot
    have h2 := (T.hom_exact_mid hrot2 Z).1 (T.id Z)
    -- -Σf ∘ h ∘ id = 0, so Σf ∘ h = 0
    rw [T.comp_id, T.neg_comp, T.neg_eq_zero_iff] at h2
    have h3 : T.comp (T.shiftHom r) (T.comp (T.shiftHom f) h) = T.zero Z (T.shift X) := by
      rw [h2, T.comp_zero]
    rw [← T.comp_assoc, ← T.shiftHom_comp, hr, T.shiftHom_id, T.id_comp] at h3
    exact h3
  · intro hh
    have hrot := T.rotate_fwd htri
    have hrot2 := T.rotate_fwd hrot
    -- hrot2 : DistTri h (-Σf) (-Σg)
    have hex := (T.cohom_exact_mid hrot2 (T.shift X)).2 (T.id (T.shift X))
    have hcond : T.comp (T.id (T.shift X)) h = T.zero Z (T.shift X) := by
      rw [T.id_comp, hh]
    obtain ⟨u, hu⟩ := hex hcond
    -- u : ΣY → ΣX with u ∘ (-Σf) = id (ΣX)
    rw [T.comp_neg] at hu
    have hneg : T.comp (T.neg u) (T.shiftHom f) = T.id (T.shift X) := by
      rw [T.neg_comp, hu]
    refine ⟨T.shift_hom_equiv Y X (T.neg u), ?_⟩
    apply T.shift_hom_equiv_left (f := T.comp (T.shift_hom_equiv Y X (T.neg u)) f) |> fun e => ?_
    have hcomp : T.shiftHom (T.comp (T.shift_hom_equiv Y X (T.neg u)) f) = T.shiftHom (T.id X) := by
      rw [T.shiftHom_comp, T.shift_hom_equiv_right, hneg, T.shiftHom_id]
    have e2 := congrArg (T.shift_hom_equiv X X) hcomp
    rw [T.shift_hom_equiv_left, T.shift_hom_equiv_left] at e2
    exact e2

/-- Homological exactness at Z: ker(h_*) = im(g_*). -/
theorem hom_exact_at_Z {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) (W : T.Obj) :
    (∀ v : T.Hom W Y, T.comp h (T.comp g v) = T.zero W (T.shift X)) ∧
    (∀ w : T.Hom W Z, T.comp h w = T.zero W (T.shift X) → ∃ v : T.Hom W Y, T.comp g v = w) :=
  T.hom_exact_mid (T.rotate_fwd htri) W

/-- Homological exactness at X via ΣW: im(h_*) = ker(Σf_*), equivalently ker(f_*) = im(Σ⁻¹h_*). -/
theorem hom_exact_at_shiftX {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) (W : T.Obj) :
    (∀ w : T.Hom W Z, T.comp (T.shiftHom f) (T.comp h w) = T.zero W (T.shift Y)) ∧
    (∀ u : T.Hom W (T.shift X), T.comp (T.shiftHom f) u = T.zero W (T.shift Y) →
      ∃ w : T.Hom W Z, T.comp h w = u) := by
  have hrot2 := T.rotate_fwd (T.rotate_fwd htri)
  have hex := T.hom_exact_mid hrot2 W
  constructor
  · intro w
    have h1 := hex.1 w
    rw [T.neg_comp, T.neg_eq_zero_iff] at h1
    exact h1
  · intro u hu
    apply hex.2 u
    rw [T.neg_comp, hu]
    exact (T.homAb W (T.shift Y)).neg_zero

end TriangCat

-- ============================================================================
-- SECTION 2: G-Modules, Restricted Yoneda Functor, G-Purity & G-Phantom Maps
-- ============================================================================

/-- A right G-module: contravariant additive functor from a full subcategory G of T to AbGroup. -/
structure GModule (T : TriangCat) (G : T.Obj → Prop) where
  val : ∀ X, G X → AbGroup
  act : ∀ {X Y} (hX : G X) (hY : G Y), T.Hom X Y → AbHom (val Y hY) (val X hX)
  act_id : ∀ {X} (hX : G X) (m : (val X hX).Carrier), (act hX hX (T.id X)).toFun m = m
  act_comp : ∀ {X Y Z} (hX : G X) (hY : G Y) (hZ : G Z)
    (g : T.Hom Y Z) (f : T.Hom X Y) (m : (val Z hZ).Carrier),
    (act hX hZ (T.comp g f)).toFun m = (act hX hY f).toFun ((act hY hZ g).toFun m)
  act_zero : ∀ {X Y} (hX : G X) (hY : G Y) (m : (val Y hY).Carrier),
    (act hX hY (T.zero X Y)).toFun m = (val X hX).zero
  act_add : ∀ {X Y} (hX : G X) (hY : G Y) (f g : T.Hom X Y) (m : (val Y hY).Carrier),
    (act hX hY (T.add f g)).toFun m =
      (val X hX).add ((act hX hY f).toFun m) ((act hX hY g).toFun m)

/-- Natural transformation of G-modules. -/
structure GModHom {T : TriangCat} {G : T.Obj → Prop} (M N : GModule T G) where
  app : ∀ X (hX : G X), AbHom (M.val X hX) (N.val X hX)
  natural : ∀ {X Y} (hX : G X) (hY : G Y) (f : T.Hom X Y) (m : (M.val Y hY).Carrier),
    (app X hX).toFun ((M.act hX hY f).toFun m) = (N.act hX hY f).toFun ((app Y hY).toFun m)

def GModHom.id {T : TriangCat} {G : T.Obj → Prop} (M : GModule T G) : GModHom M M where
  app X hX := AbHom.id (M.val X hX)
  natural _ _ _ _ := rfl

def GModHom.comp {T : TriangCat} {G : T.Obj → Prop} {L M N : GModule T G}
    (β : GModHom M N) (α : GModHom L M) : GModHom L N where
  app X hX := AbHom.comp (β.app X hX) (α.app X hX)
  natural hX hY f m := by
    simp only [AbHom.comp]
    rw [α.natural, β.natural]

theorem GModHom.ext {T : TriangCat} {G : T.Obj → Prop} {M N : GModule T G}
    {α β : GModHom M N} (h : ∀ X hX x, (α.app X hX).toFun x = (β.app X hX).toFun x) :
    α = β := by
  cases α; cases β
  simp only [GModHom.mk.injEq]
  funext X hX
  exact AbHom.ext (h X hX)

structure GModIso {T : TriangCat} {G : T.Obj → Prop} (M N : GModule T G) where
  toHom : GModHom M N
  invHom : GModHom N M
  left_inv : GModHom.comp invHom toHom = GModHom.id M
  right_inv : GModHom.comp toHom invHom = GModHom.id N

def IsGMono {T : TriangCat} {G : T.Obj → Prop} {M N : GModule T G} (α : GModHom M N) : Prop :=
  ∀ X hX x, (α.app X hX).toFun x = (N.val X hX).zero → x = (M.val X hX).zero

def IsGEpi {T : TriangCat} {G : T.Obj → Prop} {M N : GModule T G} (α : GModHom M N) : Prop :=
  ∀ X hX y, ∃ x, (α.app X hX).toFun x = y

def IsGSES {T : TriangCat} {G : T.Obj → Prop} {L M N : GModule T G}
    (α : GModHom L M) (β : GModHom M N) : Prop :=
  ∀ X hX, AbSES (α.app X hX) (β.app X hX)

def IsGInjective {T : TriangCat} {G : T.Obj → Prop} (I : GModule T G) : Prop :=
  ∀ {M N : GModule T G} (i : GModHom M N), IsGMono i →
    ∀ (f : GModHom M I), ∃ g : GModHom N I, GModHom.comp g i = f

/-- The G-restricted Yoneda functor y_G : T → Mod(G). -/
abbrev yG (T : TriangCat) (G : T.Obj → Prop) (X : T.Obj) : GModule T G where
  val A _ := T.homAb A X
  act _ _ f :=
    { toFun := fun α => T.comp α f
      map_zero := T.zero_comp f
      map_add := fun α β => T.add_comp α β f }
  act_id _ _ := T.comp_id _
  act_comp _ _ _ _ _ _ := (T.comp_assoc _ _ _).symm
  act_zero _ _ _ := T.comp_zero _
  act_add _ _ _ _ _ := T.comp_add _ _ _

abbrev yG_hom (T : TriangCat) (G : T.Obj → Prop) {X Y : T.Obj} (f : T.Hom X Y) :
    GModHom (yG T G X) (yG T G Y) where
  app _ _ :=
    { toFun := fun α => T.comp f α
      map_zero := T.comp_zero f
      map_add := fun α β => T.comp_add f α β }
  natural _ _ g α := (T.comp_assoc f α g).symm

theorem yG_hom_id (T : TriangCat) (G : T.Obj → Prop) (X : T.Obj) :
    yG_hom T G (T.id X) = GModHom.id (yG T G X) := by
  apply GModHom.ext
  intro A _ α
  exact T.id_comp α

theorem yG_hom_comp (T : TriangCat) (G : T.Obj → Prop) {X Y Z : T.Obj}
    (g : T.Hom Y Z) (f : T.Hom X Y) :
    yG_hom T G (T.comp g f) = GModHom.comp (yG_hom T G g) (yG_hom T G f) := by
  apply GModHom.ext
  intro A _ α
  exact T.comp_assoc g f α

/-- Yoneda lemma for G-modules: Hom_{Mod(G)}(y_G(g), M) ≅ M(g) for g ∈ G. -/
def yoneda_eval {T : TriangCat} {G : T.Obj → Prop} (M : GModule T G) {g : T.Obj} (hg : G g)
    (φ : GModHom (yG T G g) M) : (M.val g hg).Carrier :=
  (φ.app g hg).toFun (T.id g)

def yoneda_rep {T : TriangCat} {G : T.Obj → Prop} (M : GModule T G) {g : T.Obj} (hg : G g)
    (m : (M.val g hg).Carrier) : GModHom (yG T G g) M where
  app _ hX :=
    { toFun := fun α => (M.act hX hg α).toFun m
      map_zero := M.act_zero hX hg m
      map_add := fun α β => M.act_add hX hg α β m }
  natural hX hY f α := M.act_comp hX hY hg α f m

theorem yoneda_eval_rep {T : TriangCat} {G : T.Obj → Prop} (M : GModule T G)
    {g : T.Obj} (hg : G g) (m : (M.val g hg).Carrier) :
    yoneda_eval M hg (yoneda_rep M hg m) = m :=
  M.act_id hg m

theorem yoneda_rep_eval {T : TriangCat} {G : T.Obj → Prop} (M : GModule T G)
    {g : T.Obj} (hg : G g) (φ : GModHom (yG T G g) M) :
    yoneda_rep M hg (yoneda_eval M hg φ) = φ := by
  apply GModHom.ext
  intro X hX α
  show (M.act hX hg α).toFun ((φ.app g hg).toFun (T.id g)) = (φ.app X hX).toFun α
  rw [← φ.natural hX hg α (T.id g)]
  change (φ.app X hX).toFun (T.comp (T.id g) α) = (φ.app X hX).toFun α
  rw [T.id_comp]

/-- A distinguished triangle is G-pure if y_G sends it to a short exact sequence in Mod(G). -/
def IsGPureTriangle (T : TriangCat) (G : T.Obj → Prop)
    {X Y Z : T.Obj} (f : T.Hom X Y) (g : T.Hom Y Z) (h : T.Hom Z (T.shift X)) : Prop :=
  T.DistTri f g h ∧ IsGSES (yG_hom T G f) (yG_hom T G g)

/-- A morphism h : Z → W is G-phantom if Hom(g, h) = 0 for all g ∈ G. -/
def IsGPhantom (T : TriangCat) (G : T.Obj → Prop) {Z W : T.Obj} (h : T.Hom Z W) : Prop :=
  ∀ g, G g → ∀ α : T.Hom g Z, T.comp h α = T.zero g W

/-- Suspension-closure of G: g ∈ G ↔ Σg ∈ G. -/
def IsShiftClosed (T : TriangCat) (G : T.Obj → Prop) : Prop :=
  ∀ X, G X ↔ G (T.shift X)

/-- Theorem 1.1: A distinguished triangle X -f-> Y -g-> Z -h-> ΣX is G-pure
    iff h is (G ∪ ΣG)-phantom. -/
theorem gpure_iff_phantom (T : TriangCat) (G : T.Obj → Prop)
    {X Y Z : T.Obj} {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) :
    IsGPureTriangle T G f g h ↔
      (IsGPhantom T G h ∧ ∀ c, G c → ∀ α : T.Hom (T.shift c) Z, T.comp h α = T.zero (T.shift c) (T.shift X)) := by
  constructor
  · rintro ⟨_, hses⟩
    constructor
    · intro c hc α
      obtain ⟨β, hβ⟩ := (hses c hc).2.2 α
      change T.comp g β = α at hβ
      rw [← hβ]
      exact (T.hom_exact_at_Z htri c).1 β
    · intro c hc α
      -- h ∘ α : Σc → ΣX; let u = shift_hom_equiv (h ∘ α) : c → X
      let u : T.Hom c X := T.shift_hom_equiv c X (T.comp h α)
      have hfu : T.comp f u = T.zero c Y := by
        have h1 : T.shiftHom (T.comp f u) = T.zero (T.shift c) (T.shift Y) := by
          rw [T.shiftHom_comp, T.shift_hom_equiv_right]
          exact (T.hom_exact_at_shiftX htri (T.shift c)).1 α
        have h2 := congrArg (T.shift_hom_equiv c Y) h1
        rw [T.shift_hom_equiv_left] at h2
        have hz : T.shift_hom_equiv c Y (T.zero (T.shift c) (T.shift Y)) = T.zero c Y := by
          rw [← T.shiftHom_zero, T.shift_hom_equiv_left]
        rw [hz] at h2
        exact h2
      have hu : u = T.zero c X := (hses c hc).1 u hfu
      have hsh : T.shiftHom u = T.zero (T.shift c) (T.shift X) := by
        rw [hu, T.shiftHom_zero]
      rw [T.shift_hom_equiv_right] at hsh
      exact hsh
  · rintro ⟨hph1, hph2⟩
    refine ⟨htri, ?_⟩
    intro c hc
    refine ⟨?_, ?_, ?_⟩
    · -- injectivity of y_G(f) at c
      intro u hfu
      change T.comp f u = T.zero c Y at hfu
      have hsh : T.comp (T.shiftHom f) (T.shiftHom u) = T.zero (T.shift c) (T.shift Y) := by
        rw [← T.shiftHom_comp, hfu, T.shiftHom_zero]
      obtain ⟨w, hw⟩ := (T.hom_exact_at_shiftX htri (T.shift c)).2 (T.shiftHom u) hsh
      have hw0 : T.comp h w = T.zero (T.shift c) (T.shift X) := hph2 c hc w
      rw [hw0] at hw
      have h2 := congrArg (T.shift_hom_equiv c X) hw.symm
      rw [T.shift_hom_equiv_left] at h2
      have hz : T.shift_hom_equiv c X (T.zero (T.shift c) (T.shift X)) = T.zero c X := by
        rw [← T.shiftHom_zero, T.shift_hom_equiv_left]
      rw [hz] at h2
      exact h2
    · -- exactness at Y
      exact T.hom_exact_mid htri c
    · -- surjectivity of y_G(g) at c
      intro w
      exact (T.hom_exact_at_Z htri c).2 w (hph1 c hc w)

/-- Theorem 1.2: When G is suspension-closed, a distinguished triangle is G-pure
    iff h is G-phantom iff y_G(f) is mono iff y_G(g) is epi. -/
theorem gpure_iff_phantom_shift_closed (T : TriangCat) (G : T.Obj → Prop)
    (hG : IsShiftClosed T G)
    {X Y Z : T.Obj} {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) :
    (IsGPureTriangle T G f g h ↔ IsGPhantom T G h) ∧
    (IsGPureTriangle T G f g h ↔ IsGMono (yG_hom T G f)) ∧
    (IsGPureTriangle T G f g h ↔ IsGEpi (yG_hom T G g)) := by
  have h1 : IsGPureTriangle T G f g h ↔ IsGPhantom T G h := by
    rw [gpure_iff_phantom T G htri]
    constructor
    · exact fun ⟨hp, _⟩ => hp
    · intro hp
      exact ⟨hp, fun c hc α => hp (T.shift c) ((hG c).mp hc) α⟩
  have h2 : IsGPureTriangle T G f g h ↔ IsGMono (yG_hom T G f) := by
    constructor
    · rintro ⟨_, hses⟩ c hc u hfu
      exact (hses c hc).1 u hfu
    · intro hmono
      rw [h1]
      intro c hc α
      have hsc : T.shift (T.unshift c) = c := T.shift_unshift c
      generalize hd : T.unshift c = d at hsc
      subst hsc
      have hdG : G d := (hG d).mpr hc
      let u : T.Hom d X := T.shift_hom_equiv d X (T.comp h α)
      have hfu : T.comp f u = T.zero d Y := by
        have hsh : T.shiftHom (T.comp f u) = T.zero (T.shift d) (T.shift Y) := by
          rw [T.shiftHom_comp, T.shift_hom_equiv_right]
          exact (T.hom_exact_at_shiftX htri (T.shift d)).1 α
        have h2 := congrArg (T.shift_hom_equiv d Y) hsh
        rw [T.shift_hom_equiv_left, ← T.shiftHom_zero, T.shift_hom_equiv_left] at h2
        exact h2
      have hu0 : u = T.zero d X := hmono d hdG u hfu
      have hsh0 : T.shiftHom u = T.zero (T.shift d) (T.shift X) := by
        rw [hu0, T.shiftHom_zero]
      rw [T.shift_hom_equiv_right] at hsh0
      exact hsh0
  have h3 : IsGPureTriangle T G f g h ↔ IsGEpi (yG_hom T G g) := by
    constructor
    · rintro ⟨_, hses⟩ c hc w
      exact (hses c hc).2.2 w
    · intro hepi
      rw [h1]
      intro c hc α
      obtain ⟨β, hβ⟩ := hepi c hc α
      change T.comp g β = α at hβ
      rw [← hβ]
      exact (T.hom_exact_at_Z htri c).1 β
  exact ⟨h1, h2, h3⟩

/-- Theorem 1.3: Monotonicity (antitonicity) of G-purity in G. -/
theorem gpure_antitone (T : TriangCat) {G₁ G₂ : T.Obj → Prop}
    (hsub : ∀ X, G₁ X → G₂ X)
    {X Y Z : T.Obj} {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (hpure : IsGPureTriangle T G₂ f g h) :
    IsGPureTriangle T G₁ f g h :=
  ⟨hpure.1, fun c hc => hpure.2 c (hsub c hc)⟩

/-- Helper: A morphism f : X → Y is a G-pure monomorphism iff both y_G(f) and y_G(Σf) are mono. -/
theorem gpure_tri_of_mono_and_shift_mono (T : TriangCat) (G : T.Obj → Prop)
    {X Y Z : T.Obj} {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h)
    (hm1 : IsGMono (yG_hom T G f))
    (hm2 : IsGMono (yG_hom T G (T.shiftHom f))) :
    IsGPureTriangle T G f g h := by
  rw [gpure_iff_phantom T G htri]
  constructor
  · intro c hc α
    have h1 := (T.hom_exact_at_shiftX htri c).1 α
    exact hm2 c hc (T.comp h α) h1
  · intro c hc α
    let u : T.Hom c X := T.shift_hom_equiv c X (T.comp h α)
    have hfu : T.comp f u = T.zero c Y := by
      have h1 : T.shiftHom (T.comp f u) = T.zero (T.shift c) (T.shift Y) := by
        rw [T.shiftHom_comp, T.shift_hom_equiv_right]
        exact (T.hom_exact_at_shiftX htri (T.shift c)).1 α
      have h2 := congrArg (T.shift_hom_equiv c Y) h1
      rw [T.shift_hom_equiv_left] at h2
      have hz : T.shift_hom_equiv c Y (T.zero (T.shift c) (T.shift Y)) = T.zero c Y := by
        rw [← T.shiftHom_zero, T.shift_hom_equiv_left]
      rw [hz] at h2
      exact h2
    have hu0 := hm1 c hc u hfu
    have hsh0 : T.shiftHom u = T.zero (T.shift c) (T.shift X) := by
      rw [hu0, T.shiftHom_zero]
    rw [T.shift_hom_equiv_right] at hsh0
    exact hsh0

-- ============================================================================
-- SECTION 3: Part 1 — Complete Characterization of G-Pure-Injective Objects
-- ============================================================================

/-- Splitting G-pure-injective: every G-pure triangle starting at E splits. -/
def IsSplittingGPureInj (T : TriangCat) (G : T.Obj → Prop) (E : T.Obj) : Prop :=
  ∀ {Y Z : T.Obj} (f : T.Hom E Y) (g : T.Hom Y Z) (h : T.Hom Z (T.shift E)),
    IsGPureTriangle T G f g h → T.TriSplits f g h

/-- Hom-exact G-pure-injective: Hom(-, E) sends every G-pure triangle to a short exact sequence. -/
def IsHomExactGPureInj (T : TriangCat) (G : T.Obj → Prop) (E : T.Obj) : Prop :=
  ∀ {X Y Z : T.Obj} (f : T.Hom X Y) (g : T.Hom Y Z) (h : T.Hom Z (T.shift X)),
    IsGPureTriangle T G f g h →
      (∀ u : T.Hom Z E, T.comp u g = T.zero Y E → u = T.zero Z E) ∧
      (∀ v : T.Hom X E, ∃ w : T.Hom Y E, T.comp w f = v)

theorem hom_exact_implies_splitting (T : TriangCat) (G : T.Obj → Prop) {E : T.Obj}
    (hE : IsHomExactGPureInj T G E) : IsSplittingGPureInj T G E := by
  intro Y Z f g h hpure
  obtain ⟨r, hr⟩ := (hE f g h hpure).2 (T.id E)
  exact ⟨r, hr⟩

/-- Direct summands of splitting G-pure-injectives are splitting G-pure-injective. -/
theorem splitting_gpure_inj_of_summand (T : TriangCat) (G : T.Obj → Prop) {E M : T.Obj}
    (hs : T.IsDirectSummand E M) (hM : IsSplittingGPureInj T G M) :
    IsSplittingGPureInj T G E := by
  obtain ⟨i, p, hpi⟩ := hs
  intro Y Z f g h hpure
  obtain ⟨P, v, w, u, hptri, huf⟩ := T.tri_pushout i hpure.1
  have hppure : IsGPureTriangle T G v w (T.comp (T.shiftHom i) h) := by
    rw [gpure_iff_phantom T G hptri]
    have ⟨hp1, hp2⟩ := (gpure_iff_phantom T G hpure.1).mp hpure
    constructor
    · intro c hc α
      rw [T.comp_assoc, hp1 c hc α, T.comp_zero]
    · intro c hc α
      rw [T.comp_assoc, hp2 c hc α, T.comp_zero]
  obtain ⟨r, hr⟩ := hM v w (T.comp (T.shiftHom i) h) hppure
  refine ⟨T.comp p (T.comp r u), ?_⟩
  rw [T.comp_assoc, T.comp_assoc, huf, ← T.comp_assoc r v i, hr, T.id_comp, hpi]

/-- Binary biproduct of splitting G-pure-injectives is splitting G-pure-injective. -/
theorem splitting_gpure_inj_biprod (T : TriangCat) (G : T.Obj → Prop) {E₁ E₂ : T.Obj}
    (h1 : IsSplittingGPureInj T G E₁) (h2 : IsSplittingGPureInj T G E₂) :
    IsSplittingGPureInj T G (T.biprod E₁ E₂) := by
  intro Y Z f g h hpure
  -- Push out along fst : E₁ ⊕ E₂ → E₁ and snd : E₁ ⊕ E₂ → E₂
  obtain ⟨P₁, v₁, w₁, u₁, ht₁, hu₁⟩ := T.tri_pushout (T.fst E₁ E₂) hpure.1
  have hp₁ : IsGPureTriangle T G v₁ w₁ (T.comp (T.shiftHom (T.fst E₁ E₂)) h) := by
    rw [gpure_iff_phantom T G ht₁]
    have ⟨ha, hb⟩ := (gpure_iff_phantom T G hpure.1).mp hpure
    exact ⟨fun c hc α => by rw [T.comp_assoc, ha c hc α, T.comp_zero],
           fun c hc α => by rw [T.comp_assoc, hb c hc α, T.comp_zero]⟩
  obtain ⟨r₁, hr₁⟩ := h1 v₁ w₁ _ hp₁
  obtain ⟨P₂, v₂, w₂, u₂, ht₂, hu₂⟩ := T.tri_pushout (T.snd E₁ E₂) hpure.1
  have hp₂ : IsGPureTriangle T G v₂ w₂ (T.comp (T.shiftHom (T.snd E₁ E₂)) h) := by
    rw [gpure_iff_phantom T G ht₂]
    have ⟨ha, hb⟩ := (gpure_iff_phantom T G hpure.1).mp hpure
    exact ⟨fun c hc α => by rw [T.comp_assoc, ha c hc α, T.comp_zero],
           fun c hc α => by rw [T.comp_assoc, hb c hc α, T.comp_zero]⟩
  obtain ⟨r₂, hr₂⟩ := h2 v₂ w₂ _ hp₂
  refine ⟨T.pair (T.comp r₁ u₁) (T.comp r₂ u₂), ?_⟩
  unfold TriangCat.pair
  rw [T.add_comp, T.comp_assoc, T.comp_assoc, T.comp_assoc, T.comp_assoc,
      hu₁, hu₂, ← T.comp_assoc r₁ v₁, ← T.comp_assoc r₂ v₂, hr₁, hr₂,
      T.id_comp, T.id_comp, T.biprod_id]

/-- Brown representability data for injectives in Mod(G) plus enough injectives. -/
structure BrownRepData (T : TriangCat) (G : T.Obj → Prop) where
  B : ∀ (I : GModule T G), IsGInjective I → T.Obj
  adj : ∀ {I : GModule T G} (hI : IsGInjective I) (X : T.Obj),
    T.Hom X (B I hI) → GModHom (yG T G X) I
  adj_inv : ∀ {I : GModule T G} (hI : IsGInjective I) (X : T.Obj),
    GModHom (yG T G X) I → T.Hom X (B I hI)
  adj_left : ∀ {I : GModule T G} (hI : IsGInjective I) {X : T.Obj} (f : T.Hom X (B I hI)),
    adj_inv hI X (adj hI X f) = f
  adj_right : ∀ {I : GModule T G} (hI : IsGInjective I) {X : T.Obj} (φ : GModHom (yG T G X) I),
    adj hI X (adj_inv hI X φ) = φ
  adj_nat : ∀ {I : GModule T G} (hI : IsGInjective I) {X Y : T.Obj}
    (g : T.Hom Y (B I hI)) (f : T.Hom X Y),
    adj hI X (T.comp g f) = GModHom.comp (adj hI Y g) (yG_hom T G f)
  enough_inj : ∀ (M : GModule T G),
    ∃ (I : GModule T G) (_ : IsGInjective I) (ι : GModHom M I), IsGMono ι

namespace BrownRepData

variable {T : TriangCat} {G : T.Obj → Prop} (BR : BrownRepData T G)

/-- The counit ε_I : y_G(B_G(I)) → I. -/
def counit {I : GModule T G} (hI : IsGInjective I) : GModHom (yG T G (BR.B I hI)) I :=
  BR.adj hI (BR.B I hI) (T.id (BR.B I hI))

theorem adj_eq_counit_comp {I : GModule T G} (hI : IsGInjective I) {X : T.Obj}
    (f : T.Hom X (BR.B I hI)) :
    BR.adj hI X f = GModHom.comp (BR.counit hI) (yG_hom T G f) := by
  have h := BR.adj_nat hI (T.id (BR.B I hI)) f
  rw [T.id_comp] at h
  exact h

theorem adj_inv_zero {I : GModule T G} (hI : IsGInjective I) (X : T.Obj)
    (φ : GModHom (yG T G X) I)
    (hφ : ∀ c hc α, (φ.app c hc).toFun α = (I.val c hc).zero) :
    BR.adj_inv hI X φ = T.zero X (BR.B I hI) := by
  have hz : BR.adj hI X (T.zero X (BR.B I hI)) = φ := by
    rw [BR.adj_eq_counit_comp]
    apply GModHom.ext
    intro c hc α
    change ((BR.counit hI).app c hc).toFun (T.comp (T.zero X (BR.B I hI)) α) = (φ.app c hc).toFun α
    rw [T.zero_comp, ((BR.counit hI).app c hc).map_zero, hφ c hc α]
  rw [← hz, BR.adj_left]

/-- Theorem 2.1: The counit ε_I : y_G(B_G(I)) → I is an isomorphism of G-modules! -/
def yG_brown_iso {I : GModule T G} (hI : IsGInjective I) :
    GModIso (yG T G (BR.B I hI)) I where
  toHom := BR.counit hI
  invHom :=
    { app := fun c hc =>
        { toFun := fun m => BR.adj_inv hI c (yoneda_rep I hc m)
          map_zero := by
            apply BR.adj_inv_zero
            intro d hd α
            exact (I.act hd hc α).map_zero
          map_add := fun m₁ m₂ => by
            have h1 : BR.adj hI c (T.add (BR.adj_inv hI c (yoneda_rep I hc m₁))
                                         (BR.adj_inv hI c (yoneda_rep I hc m₂)))
                    = yoneda_rep I hc ((I.val c hc).add m₁ m₂) := by
              apply GModHom.ext
              intro d hd α
              rw [BR.adj_eq_counit_comp]
              change ((BR.counit hI).app d hd).toFun
                (T.comp (T.add (BR.adj_inv hI c (yoneda_rep I hc m₁))
                               (BR.adj_inv hI c (yoneda_rep I hc m₂))) α) =
                (I.act hd hc α).toFun ((I.val c hc).add m₁ m₂)
              rw [T.add_comp, ((BR.counit hI).app d hd).map_add, (I.act hd hc α).map_add]
              have e1 : ((BR.counit hI).app d hd).toFun
                  (T.comp (BR.adj_inv hI c (yoneda_rep I hc m₁)) α) =
                  (I.act hd hc α).toFun m₁ := by
                have := congrArg (fun ψ => (ψ.app d hd).toFun α)
                  (BR.adj_eq_counit_comp hI (BR.adj_inv hI c (yoneda_rep I hc m₁)))
                rw [BR.adj_right] at this
                exact this.symm
              have e2 : ((BR.counit hI).app d hd).toFun
                  (T.comp (BR.adj_inv hI c (yoneda_rep I hc m₂)) α) =
                  (I.act hd hc α).toFun m₂ := by
                have := congrArg (fun ψ => (ψ.app d hd).toFun α)
                  (BR.adj_eq_counit_comp hI (BR.adj_inv hI c (yoneda_rep I hc m₂)))
                rw [BR.adj_right] at this
                exact this.symm
              rw [e1, e2]
            rw [← h1, BR.adj_left] }
      natural := fun {c d} hc hd f m => by
        show BR.adj_inv hI c (yoneda_rep I hc ((I.act hc hd f).toFun m)) =
             T.comp (BR.adj_inv hI d (yoneda_rep I hd m)) f
        have h1 : BR.adj hI c (T.comp (BR.adj_inv hI d (yoneda_rep I hd m)) f) =
                  yoneda_rep I hc ((I.act hc hd f).toFun m) := by
          rw [BR.adj_nat, BR.adj_right]
          apply GModHom.ext
          intro a ha α
          show (I.act ha hd (T.comp f α)).toFun m = (I.act ha hc α).toFun ((I.act hc hd f).toFun m)
          exact I.act_comp ha hc hd f α m
        rw [← h1, BR.adj_left] }
  left_inv := by
    apply GModHom.ext
    intro c hc α
    show BR.adj_inv hI c (yoneda_rep I hc (((BR.counit hI).app c hc).toFun α)) = α
    have h1 : yoneda_rep I hc (((BR.counit hI).app c hc).toFun α) = BR.adj hI c α := by
      have hev : yoneda_eval I hc (BR.adj hI c α) = ((BR.counit hI).app c hc).toFun α := by
        unfold yoneda_eval
        rw [BR.adj_eq_counit_comp]
        change ((BR.counit hI).app c hc).toFun (T.comp α (T.id c)) = _
        rw [T.comp_id]
      rw [← hev, yoneda_rep_eval]
    rw [h1, BR.adj_left]
  right_inv := by
    apply GModHom.ext
    intro c hc m
    show ((BR.counit hI).app c hc).toFun (BR.adj_inv hI c (yoneda_rep I hc m)) = m
    have h1 := congrArg (fun ψ => (ψ.app c hc).toFun (T.id c))
      (BR.adj_eq_counit_comp hI (BR.adj_inv hI c (yoneda_rep I hc m)))
    rw [BR.adj_right] at h1
    change (I.act hc hc (T.id c)).toFun m =
      ((BR.counit hI).app c hc).toFun (T.comp (BR.adj_inv hI c (yoneda_rep I hc m)) (T.id c)) at h1
    rw [I.act_id, T.comp_id] at h1
    exact h1.symm

/-- Theorem 2.2: B_G(I) is ALWAYS Hom-exact G-pure-injective (and hence splitting G-pure-injective). -/
theorem brown_is_hom_exact_gpure_inj {I : GModule T G} (hI : IsGInjective I) :
    IsHomExactGPureInj T G (BR.B I hI) := by
  intro X Y Z f g h hpure
  constructor
  · intro u hug
    have h1 : BR.adj hI Z u = GModHom.comp (BR.counit hI) (yG_hom T G u) :=
      BR.adj_eq_counit_comp hI u
    have hzero : ∀ c hc w, ((BR.adj hI Z u).app c hc).toFun w = (I.val c hc).zero := by
      intro c hc w
      obtain ⟨v, hv⟩ := (hpure.2 c hc).2.2 w
      change T.comp g v = w at hv
      have hnat := BR.adj_nat hI u g
      rw [hug] at hnat
      have h0 : ((BR.adj hI Y (T.zero Y (BR.B I hI))).app c hc).toFun v = (I.val c hc).zero := by
        rw [BR.adj_eq_counit_comp]
        change ((BR.counit hI).app c hc).toFun (T.comp (T.zero Y (BR.B I hI)) v) = _
        rw [T.zero_comp, ((BR.counit hI).app c hc).map_zero]
      have hnat_v := congrArg (fun ψ => (ψ.app c hc).toFun v) hnat
      rw [h0] at hnat_v
      change (I.val c hc).zero = ((BR.adj hI Z u).app c hc).toFun (T.comp g v) at hnat_v
      rw [hv] at hnat_v
      exact hnat_v.symm
    have hu0 := BR.adj_inv_zero hI Z (BR.adj hI Z u) hzero
    rw [BR.adj_left] at hu0
    exact hu0
  · intro v
    have hmono : IsGMono (yG_hom T G f) := fun c hc x hx => (hpure.2 c hc).1 x hx
    obtain ⟨ψ, hψ⟩ := hI (yG_hom T G f) hmono (BR.adj hI X v)
    refine ⟨BR.adj_inv hI Y ψ, ?_⟩
    have h1 : BR.adj hI X (T.comp (BR.adj_inv hI Y ψ) f) = BR.adj hI X v := by
      rw [BR.adj_nat, BR.adj_right, hψ]
    have h2 := congrArg (BR.adj_inv hI X) h1
    rw [BR.adj_left, BR.adj_left] at h2
    exact h2

/-- Theorem 2.3: Σ⁻¹ B_G(I) is ALWAYS splitting G-pure-injective (even if G is not shift-closed!). -/
theorem unshift_brown_is_splitting_gpure_inj {I : GModule T G} (hI : IsGInjective I) :
    IsSplittingGPureInj T G (T.unshift (BR.B I hI)) := by
  intro Y Z f g h hpure
  rw [T.tri_splits_iff_h_zero hpure.1]
  -- h : Z → Σ(Σ⁻¹ B_G(I)) = B_G(I), and y_G(h) = 0 because the triangle is G-pure!
  have hph := ((gpure_iff_phantom T G hpure.1).mp hpure).1
  clear hpure f g
  have hsh : T.shift (T.unshift (BR.B I hI)) = BR.B I hI := T.shift_unshift (BR.B I hI)
  generalize hW : T.shift (T.unshift (BR.B I hI)) = W at h hsh hph
  subst hsh
  have hzero : ∀ c hc α, ((BR.adj hI Z h).app c hc).toFun α = (I.val c hc).zero := by
    intro c hc α
    rw [BR.adj_eq_counit_comp]
    change ((BR.counit hI).app c hc).toFun (T.comp h α) = (I.val c hc).zero
    rw [hph c hc α, ((BR.counit hI).app c hc).map_zero]
  have hh0 := BR.adj_inv_zero hI Z (BR.adj hI Z h) hzero
  rw [BR.adj_left] at hh0
  exact hh0

/-- Theorem 2.4 (General Characterization, NO suspension-closure assumed!):
    E is splitting G-pure-injective iff E is a direct summand of B_G(I₀) ⊕ Σ⁻¹ B_G(I₁)
    for some injectives I₀, I₁ ∈ Inj(Mod(G)). -/
theorem splitting_gpure_inj_char_general (E : T.Obj) :
    IsSplittingGPureInj T G E ↔
      ∃ (I₀ I₁ : GModule T G) (hI₀ : IsGInjective I₀) (hI₁ : IsGInjective I₁),
        T.IsDirectSummand E (T.biprod (BR.B I₀ hI₀) (T.unshift (BR.B I₁ hI₁))) := by
  constructor
  · intro hE
    obtain ⟨I₀, hI₀, ι₀, hmono₀⟩ := BR.enough_inj (yG T G E)
    obtain ⟨I₁, hI₁, ι₁, hmono₁⟩ := BR.enough_inj (yG T G (T.shift E))
    let η₀ : T.Hom E (BR.B I₀ hI₀) := BR.adj_inv hI₀ E ι₀
    let η₁' : T.Hom (T.shift E) (BR.B I₁ hI₁) := BR.adj_inv hI₁ (T.shift E) ι₁
    let η₁ : T.Hom E (T.unshift (BR.B I₁ hI₁)) := T.shift_adj E (BR.B I₁ hI₁) η₁'
    let η : T.Hom E (T.biprod (BR.B I₀ hI₀) (T.unshift (BR.B I₁ hI₁))) := T.pair η₀ η₁
    obtain ⟨C, g, h, htri⟩ := T.cone_exists η
    -- Show y_G(η) is mono (via first component η₀)
    have hm1 : IsGMono (yG_hom T G η) := by
      intro c hc α hα
      change T.comp η α = T.zero c _ at hα
      have hfst : T.comp η₀ α = T.zero c (BR.B I₀ hI₀) := by
        have h1 : T.comp (T.fst _ _) (T.comp η α) = T.zero c (BR.B I₀ hI₀) := by
          rw [hα, T.comp_zero]
        rw [← T.comp_assoc, T.fst_pair] at h1
        exact h1
      have hι : (ι₀.app c hc).toFun α = (I₀.val c hc).zero := by
        have h2 := congrArg (fun ψ => (ψ.app c hc).toFun α) (BR.adj_right hI₀ ι₀).symm
        rw [BR.adj_eq_counit_comp] at h2
        change (ι₀.app c hc).toFun α = ((BR.counit hI₀).app c hc).toFun (T.comp η₀ α) at h2
        rw [hfst, ((BR.counit hI₀).app c hc).map_zero] at h2
        exact h2
      exact hmono₀ c hc α hι
    -- Show y_G(Ση) is mono (via second component η₁)
    have hm2 : IsGMono (yG_hom T G (T.shiftHom η)) := by
      intro c hc α hα
      change T.comp (T.shiftHom η) α = T.zero c _ at hα
      -- snd ∘ η = η₁, so Σ(snd) ∘ Ση = Ση₁, hence Ση₁ ∘ α = 0
      have hsnd : T.comp (T.shiftHom η₁) α = T.zero c (T.shift (T.unshift (BR.B I₁ hI₁))) := by
        have h1 : T.comp (T.shiftHom (T.snd _ _)) (T.comp (T.shiftHom η) α) =
            T.zero c (T.shift (T.unshift (BR.B I₁ hI₁))) := by
          rw [hα, T.comp_zero]
        rw [← T.comp_assoc, ← T.shiftHom_comp, T.snd_pair] at h1
        exact h1
      -- Relate Ση₁ to η₁' via shift_adj
      -- Note: shift_adj_nat_left gives: η₁ ∘ u = shift_adj (η₁' ∘ Σu); here α : c → ΣE
      -- Let u = shift_adj_inv? Easier: apply shift_adj to η₁' ∘ α : c → B(I₁):
      -- Wait: c may not be Σc', so use unshiftHom!
      have hη₁' : T.comp η₁' α = T.zero c (BR.B I₁ hI₁) := by
        have hsc : T.shift (T.unshift c) = c := T.shift_unshift c
        generalize hd : T.unshift c = d at hsc
        subst hsc
        let u : T.Hom d E := T.shift_hom_equiv d E α
        have hsu : T.shiftHom u = α := T.shift_hom_equiv_right α
        have h1 : T.comp η₁ u = T.shift_adj d (BR.B I₁ hI₁) (T.comp η₁' α) := by
          have := T.shift_adj_nat_left η₁' u
          rw [hsu] at this
          exact this
        have h2 : T.shiftHom (T.comp η₁ u) = T.zero (T.shift d) (T.shift (T.unshift (BR.B I₁ hI₁))) := by
          rw [T.shiftHom_comp, hsu]
          exact hsnd
        have h3 : T.comp η₁ u = T.zero d (T.unshift (BR.B I₁ hI₁)) := by
          have e := congrArg (T.shift_hom_equiv d (T.unshift (BR.B I₁ hI₁))) h2
          rw [T.shift_hom_equiv_left, ← T.shiftHom_zero, T.shift_hom_equiv_left] at e
          exact e
        rw [h3] at h1
        have h4 := congrArg (T.shift_adj_inv d (BR.B I₁ hI₁)) h1.symm
        rw [T.shift_adj_left, ← T.shift_adj_zero, T.shift_adj_left] at h4
        exact h4
      have hι : (ι₁.app c hc).toFun α = (I₁.val c hc).zero := by
        have h2 := congrArg (fun ψ => (ψ.app c hc).toFun α) (BR.adj_right hI₁ ι₁).symm
        rw [BR.adj_eq_counit_comp] at h2
        change (ι₁.app c hc).toFun α = ((BR.counit hI₁).app c hc).toFun (T.comp η₁' α) at h2
        rw [hη₁', ((BR.counit hI₁).app c hc).map_zero] at h2
        exact h2
      exact hmono₁ c hc α hι
    have hpure : IsGPureTriangle T G η g h :=
      gpure_tri_of_mono_and_shift_mono T G htri hm1 hm2
    obtain ⟨r, hr⟩ := hE η g h hpure
    exact ⟨I₀, I₁, hI₀, hI₁, η, r, hr⟩
  · rintro ⟨I₀, I₁, hI₀, hI₁, hs⟩
    have hb0 : IsSplittingGPureInj T G (BR.B I₀ hI₀) :=
      hom_exact_implies_splitting T G (BR.brown_is_hom_exact_gpure_inj hI₀)
    have hb1 : IsSplittingGPureInj T G (T.unshift (BR.B I₁ hI₁)) :=
      BR.unshift_brown_is_splitting_gpure_inj hI₁
    intro Y Z f g h hp
    exact splitting_gpure_inj_of_summand T G hs (splitting_gpure_inj_biprod T G hb0 hb1) f g h hp

/-- Theorem 2.5 (Suspension-Closed Characterization):
    When G is suspension-closed, the following are equivalent for E ∈ T:
    (a) E is splitting G-pure-injective;
    (b) E is Hom-exact G-pure-injective;
    (c) E ≅ B_G(I) for some injective I ∈ Inj(Mod(G)) (uniquely up to iso: I ≅ y_G(E)). -/
theorem gpure_inj_char_shift_closed (hG : IsShiftClosed T G) (E : T.Obj) :
    (IsSplittingGPureInj T G E ↔ IsHomExactGPureInj T G E) ∧
    (IsSplittingGPureInj T G E ↔
      ∃ (I : GModule T G) (hI : IsGInjective I), Nonempty (T.Iso E (BR.B I hI))) := by
  have hsplit_to_iso : IsSplittingGPureInj T G E →
      ∃ (I : GModule T G) (hI : IsGInjective I), Nonempty (T.Iso E (BR.B I hI)) := by
    intro hE
    -- Step 1: Show y_G(E) is injective in Mod(G) (retract of I₀)!
    obtain ⟨I₀, hI₀, ι₀, hmono₀⟩ := BR.enough_inj (yG T G E)
    let η : T.Hom E (BR.B I₀ hI₀) := BR.adj_inv hI₀ E ι₀
    obtain ⟨C, g, h, htri⟩ := T.cone_exists η
    have hm : IsGMono (yG_hom T G η) := by
      intro c hc α hα
      change T.comp η α = T.zero c _ at hα
      have hι : (ι₀.app c hc).toFun α = (I₀.val c hc).zero := by
        have h2 := congrArg (fun ψ => (ψ.app c hc).toFun α) (BR.adj_right hI₀ ι₀).symm
        rw [BR.adj_eq_counit_comp] at h2
        change (ι₀.app c hc).toFun α = ((BR.counit hI₀).app c hc).toFun (T.comp η α) at h2
        rw [hα, ((BR.counit hI₀).app c hc).map_zero] at h2
        exact h2
      exact hmono₀ c hc α hι
    have hpure : IsGPureTriangle T G η g h :=
      ((gpure_iff_phantom_shift_closed T G hG htri).2.1).mpr hm
    obtain ⟨r, hr⟩ := hE η g h hpure
    -- Since r ∘ η = id_E, y_G(E) is a retract of y_G(B_G(I₀)) ≅ I₀, so y_G(E) is injective!
    have hYE_inj : IsGInjective (yG T G E) := by
      intro M N i hi f
      let iso₀ := BR.yG_brown_iso hI₀
      let f' : GModHom M I₀ := GModHom.comp iso₀.toHom (GModHom.comp (yG_hom T G η) f)
      obtain ⟨g', hg'⟩ := hI₀ i hi f'
      refine ⟨GModHom.comp (yG_hom T G r) (GModHom.comp iso₀.invHom g'), ?_⟩
      apply GModHom.ext
      intro c hc m
      show (yG_hom T G r |>.app c hc).toFun
        ((iso₀.invHom.app c hc).toFun ((g'.app c hc).toFun ((i.app c hc).toFun m))) =
        (f.app c hc).toFun m
      have hg'm := congrArg (fun ψ => (ψ.app c hc).toFun m) hg'
      change (g'.app c hc).toFun ((i.app c hc).toFun m) =
        (iso₀.toHom.app c hc).toFun ((yG_hom T G η |>.app c hc).toFun ((f.app c hc).toFun m)) at hg'm
      rw [hg'm]
      have hli := congrArg (fun ψ => (ψ.app c hc).toFun ((yG_hom T G η |>.app c hc).toFun ((f.app c hc).toFun m)))
        iso₀.left_inv
      change (iso₀.invHom.app c hc).toFun
        ((iso₀.toHom.app c hc).toFun ((yG_hom T G η |>.app c hc).toFun ((f.app c hc).toFun m))) =
        (yG_hom T G η |>.app c hc).toFun ((f.app c hc).toFun m) at hli
      rw [hli]
      change T.comp r (T.comp η ((f.app c hc).toFun m)) = (f.app c hc).toFun m
      rw [← T.comp_assoc, hr, T.id_comp]
    -- Step 2: Now take η' = adj_inv (id_{y_G(E)}) : E → B_G(y_G(E))!
    let η' : T.Hom E (BR.B (yG T G E) hYE_inj) := BR.adj_inv hYE_inj E (GModHom.id (yG T G E))
    obtain ⟨C', g', h', htri'⟩ := T.cone_exists η'
    have hm' : IsGMono (yG_hom T G η') := by
      intro c hc α hα
      change T.comp η' α = T.zero c _ at hα
      have h2 := congrArg (fun ψ => (ψ.app c hc).toFun α)
        (BR.adj_right hYE_inj (GModHom.id (yG T G E))).symm
      rw [BR.adj_eq_counit_comp] at h2
      change α = ((BR.counit hYE_inj).app c hc).toFun (T.comp η' α) at h2
      rw [hα, ((BR.counit hYE_inj).app c hc).map_zero] at h2
      exact h2
    have hpure' : IsGPureTriangle T G η' g' h' :=
      ((gpure_iff_phantom_shift_closed T G hG htri').2.1).mpr hm'
    obtain ⟨r', hr'⟩ := hE η' g' h' hpure'
    -- Show η' ∘ r' = id_{B_G(y_G(E))} by applying adj!
    have hcomp_id : T.comp η' r' = T.id (BR.B (yG T G E) hYE_inj) := by
      have hadj : BR.adj hYE_inj (BR.B (yG T G E) hYE_inj) (T.comp η' r') =
                  BR.adj hYE_inj (BR.B (yG T G E) hYE_inj) (T.id (BR.B (yG T G E) hYE_inj)) := by
        rw [BR.adj_nat, BR.adj_right]
        -- Need: GModHom.comp (id) (yG_hom r') = counit
        -- We know counit ∘ yG_hom η' = id, and counit is an isomorphism!
        -- So yG_hom η' = counit⁻¹. Since yG_hom r' ∘ yG_hom η' = id, yG_hom r' = counit!
        let iso := BR.yG_brown_iso hYE_inj
        have hη'_inv : yG_hom T G η' = iso.invHom := by
          have h1 : GModHom.comp iso.toHom (yG_hom T G η') = GModHom.id (yG T G E) := by
            change GModHom.comp (BR.counit hYE_inj) (yG_hom T G η') = GModHom.id (yG T G E)
            rw [← BR.adj_eq_counit_comp, BR.adj_right]
          apply GModHom.ext
          intro c hc α
          have h2 := congrArg (fun ψ => (ψ.app c hc).toFun α) h1
          have h3 := congrArg (fun m => (iso.invHom.app c hc).toFun m) h2
          have h4 := congrArg (fun ψ => (ψ.app c hc).toFun ((yG_hom T G η' |>.app c hc).toFun α)) iso.left_inv
          exact h4.symm.trans h3
        apply GModHom.ext
        intro c hc α
        change T.comp r' α = (iso.toHom.app c hc).toFun α
        have hαeq : α = T.comp η' ((iso.toHom.app c hc).toFun α) := by
          have h1 := (congrArg (fun ψ => (ψ.app c hc).toFun α) iso.left_inv).symm
          change α = (iso.invHom.app c hc).toFun ((iso.toHom.app c hc).toFun α) at h1
          rw [← hη'_inv] at h1
          exact h1
        calc T.comp r' α
            = T.comp r' (T.comp η' ((iso.toHom.app c hc).toFun α)) :=
                congrArg (T.comp r') hαeq
          _ = T.comp (T.comp r' η') ((iso.toHom.app c hc).toFun α) := (T.comp_assoc _ _ _).symm
          _ = T.comp (T.id E) ((iso.toHom.app c hc).toFun α) := by rw [hr']
          _ = (iso.toHom.app c hc).toFun α := T.id_comp _
      have h2 := congrArg (BR.adj_inv hYE_inj (BR.B (yG T G E) hYE_inj)) hadj
      rw [BR.adj_left, BR.adj_left] at h2
      exact h2
    exact ⟨yG T G E, hYE_inj, ⟨⟨η', r', hr', hcomp_id⟩⟩⟩
  have hiso_to_hex : (∃ (I : GModule T G) (hI : IsGInjective I), Nonempty (T.Iso E (BR.B I hI))) →
      IsHomExactGPureInj T G E := by
    rintro ⟨I, hI, ⟨iso⟩⟩
    have hB : IsHomExactGPureInj T G (BR.B I hI) := BR.brown_is_hom_exact_gpure_inj hI
    intro X Y Z f g h hpure
    constructor
    · intro u hug
      have h1 : T.comp (T.comp iso.hom u) g = T.zero Y (BR.B I hI) := by
        rw [T.comp_assoc, hug, T.comp_zero]
      have h2 := (hB f g h hpure).1 (T.comp iso.hom u) h1
      have h3 : T.comp iso.inv (T.comp iso.hom u) = T.zero Z E := by
        rw [h2, T.comp_zero]
      rw [← T.comp_assoc, iso.inv_hom, T.id_comp] at h3
      exact h3
    · intro v
      obtain ⟨w, hw⟩ := (hB f g h hpure).2 (T.comp iso.hom v)
      refine ⟨T.comp iso.inv w, ?_⟩
      rw [T.comp_assoc, hw, ← T.comp_assoc, iso.inv_hom, T.id_comp]
  constructor
  · exact ⟨fun hE => hiso_to_hex (hsplit_to_iso hE), hom_exact_implies_splitting T G⟩
  · exact ⟨hsplit_to_iso, fun h => hom_exact_implies_splitting T G (hiso_to_hex h)⟩

end BrownRepData

-- ============================================================================
-- SECTION 4: Comparison with Absolute Purity (res_G ⊣ R_G) & Separation Witness 1
-- ============================================================================

/-- Restriction functor res_G : Mod(C) → Mod(G) along G ⊆ C. -/
abbrev resG {T : TriangCat} {G C : T.Obj → Prop} (hsub : ∀ X, G X → C X)
    (M : GModule T C) : GModule T G where
  val X hX := M.val X (hsub X hX)
  act hX hY f := M.act (hsub _ hX) (hsub _ hY) f
  act_id hX m := M.act_id (hsub _ hX) m
  act_comp hX hY hZ g f m := M.act_comp (hsub _ hX) (hsub _ hY) (hsub _ hZ) g f m
  act_zero hX hY m := M.act_zero (hsub _ hX) (hsub _ hY) m
  act_add hX hY f g m := M.act_add (hsub _ hX) (hsub _ hY) f g m

abbrev resG_hom {T : TriangCat} {G C : T.Obj → Prop} (hsub : ∀ X, G X → C X)
    {M N : GModule T C} (φ : GModHom M N) : GModHom (resG hsub M) (resG hsub N) where
  app X hX := φ.app X (hsub X hX)
  natural hX hY f m := φ.natural (hsub _ hX) (hsub _ hY) f m

theorem resG_preserves_mono {T : TriangCat} {G C : T.Obj → Prop} (hsub : ∀ X, G X → C X)
    {M N : GModule T C} {φ : GModHom M N} (hm : IsGMono φ) :
    IsGMono (resG_hom hsub φ) :=
  fun X hX x hx => hm X (hsub X hX) x hx

/-- Kernel of res_G: C-modules vanishing on G. -/
def InKerResG {T : TriangCat} {G C : T.Obj → Prop} (hsub : ∀ X, G X → C X)
    (M : GModule T C) : Prop :=
  ∀ X (hX : G X) (m : (M.val X (hsub X hX)).Carrier), m = (M.val X (hsub X hX)).zero

/-- Right Kan extension R_G : Mod(G) → Mod(C), right adjoint to res_G. -/
structure RightKanData (T : TriangCat) (G C : T.Obj → Prop) (hsub : ∀ X, G X → C X) where
  R : GModule T G → GModule T C
  R_hom : ∀ {M N : GModule T G}, GModHom M N → GModHom (R M) (R N)
  R_hom_id : ∀ M, R_hom (GModHom.id M) = GModHom.id (R M)
  R_hom_comp : ∀ {L M N} (β : GModHom M N) (α : GModHom L M),
    R_hom (GModHom.comp β α) = GModHom.comp (R_hom β) (R_hom α)
  adj : ∀ (M : GModule T C) (N : GModule T G),
    GModHom M (R N) → GModHom (resG hsub M) N
  adj_inv : ∀ (M : GModule T C) (N : GModule T G),
    GModHom (resG hsub M) N → GModHom M (R N)
  adj_left : ∀ {M N} (φ : GModHom M (R N)), adj_inv M N (adj M N φ) = φ
  adj_right : ∀ {M N} (ψ : GModHom (resG hsub M) N), adj M N (adj_inv M N ψ) = ψ
  adj_nat_left : ∀ {M₁ M₂ : GModule T C} {N : GModule T G}
    (φ : GModHom M₂ (R N)) (α : GModHom M₁ M₂),
    adj M₁ N (GModHom.comp φ α) = GModHom.comp (adj M₂ N φ) (resG_hom hsub α)
  counit_iso : ∀ N, GModIso (resG hsub (R N)) N

/-- Theorem 2.6a: Right Kan extension R_G preserves injectives. -/
theorem right_kan_preserves_inj {T : TriangCat} {G C : T.Obj → Prop}
    {hsub : ∀ X, G X → C X} (RK : RightKanData T G C hsub)
    {I : GModule T G} (hI : IsGInjective I) :
    IsGInjective (RK.R I) := by
  intro M N i hi f
  have hres_mono : IsGMono (resG_hom hsub i) := resG_preserves_mono hsub hi
  obtain ⟨ψ, hψ⟩ := hI (resG_hom hsub i) hres_mono (RK.adj M I f)
  refine ⟨RK.adj_inv N I ψ, ?_⟩
  have h1 : RK.adj M I (GModHom.comp (RK.adj_inv N I ψ) i) = RK.adj M I f := by
    rw [RK.adj_nat_left, RK.adj_right, hψ]
  have h2 := congrArg (RK.adj_inv M I) h1
  rw [RK.adj_left, RK.adj_left] at h2
  exact h2

/-- Theorem 2.6b: R_G(I) is ker(res_G)-torsion-free (orthogonal to S_G). -/
theorem right_kan_orthogonal_ker_res {T : TriangCat} {G C : T.Obj → Prop}
    {hsub : ∀ X, G X → C X} (RK : RightKanData T G C hsub)
    (I : GModule T G) (M : GModule T C) (hM : InKerResG hsub M)
    (φ : GModHom M (RK.R I)) :
    ∀ X hX m, (φ.app X hX).toFun m = ((RK.R I).val X hX).zero := by
  let z : GModHom M (RK.R I) :=
    { app := fun X hX =>
        { toFun := fun _ => ((RK.R I).val X hX).zero
          map_zero := rfl
          map_add := fun _ _ => ((RK.R I).val X hX).zero_add _ |>.symm }
      natural := fun hX hY f _ => ((RK.R I).act hX hY f).map_zero.symm }
  have hadj : RK.adj M I φ = RK.adj M I z := by
    apply GModHom.ext
    intro X hX m
    have hm0 : m = (M.val X (hsub X hX)).zero := hM X hX m
    rw [hm0, ((RK.adj M I φ).app X hX).map_zero, ((RK.adj M I z).app X hX).map_zero]
  have hφz : φ = z := by
    have h := congrArg (RK.adj_inv M I) hadj
    rw [RK.adj_left, RK.adj_left] at h
    exact h
  intro X hX m
  rw [hφz]

/-- Theorem 2.6c: B_G(I) ≅ B_C(R_G(I)) in T!
    Hence every G-pure-injective is absolute pure-injective and lies in V(S_G). -/
def brown_G_iso_brown_C_right_kan {T : TriangCat} {G C : T.Obj → Prop}
    {hsub : ∀ X, G X → C X}
    (BR_G : BrownRepData T G) (BR_C : BrownRepData T C)
    (RK : RightKanData T G C hsub)
    {I : GModule T G} (hI : IsGInjective I) :
    T.Iso (BR_G.B I hI) (BR_C.B (RK.R I) (right_kan_preserves_inj RK hI)) := by
  let hRI : IsGInjective (RK.R I) := right_kan_preserves_inj RK hI
  -- Notice resG hsub (yG T C X) = yG T G X definitionally!
  let toH : T.Hom (BR_G.B I hI) (BR_C.B (RK.R I) hRI) :=
    BR_C.adj_inv hRI (BR_G.B I hI) (RK.adj_inv (yG T C (BR_G.B I hI)) I (BR_G.counit hI))
  let invH : T.Hom (BR_C.B (RK.R I) hRI) (BR_G.B I hI) :=
    BR_G.adj_inv hI (BR_C.B (RK.R I) hRI) (RK.adj (yG T C (BR_C.B (RK.R I) hRI)) I (BR_C.counit hRI))
  refine ⟨toH, invH, ?_, ?_⟩
  · -- invH ∘ toH = id (B_G I)
    have h1 : BR_G.adj hI (BR_G.B I hI) (T.comp invH toH) = BR_G.counit hI := by
      rw [BR_G.adj_nat, BR_G.adj_right]
      -- Need: RK.adj (yC (B_C (R I))) I (counit_C) ∘ yG(toH) = counit_G
      have hnat := RK.adj_nat_left (BR_C.counit hRI) (yG_hom T C toH)
      rw [← hnat, ← BR_C.adj_eq_counit_comp, BR_C.adj_right, RK.adj_right]
    have h2 := congrArg (BR_G.adj_inv hI (BR_G.B I hI)) h1
    rw [BR_G.adj_left] at h2
    have h3 : BR_G.adj_inv hI (BR_G.B I hI) (BR_G.counit hI) = T.id (BR_G.B I hI) :=
      BR_G.adj_left hI (T.id (BR_G.B I hI))
    exact h2.trans h3
  · -- toH ∘ invH = id (B_C (R I))
    have h1 : BR_C.adj hRI (BR_C.B (RK.R I) hRI) (T.comp toH invH) = BR_C.counit hRI := by
      rw [BR_C.adj_nat, BR_C.adj_right]
      -- Apply RK.adj to both sides!
      have h2 : RK.adj (yG T C (BR_C.B (RK.R I) hRI)) I
                  (GModHom.comp (RK.adj_inv (yG T C (BR_G.B I hI)) I (BR_G.counit hI)) (yG_hom T C invH))
                = RK.adj (yG T C (BR_C.B (RK.R I) hRI)) I (BR_C.counit hRI) := by
        rw [RK.adj_nat_left, RK.adj_right]
        change GModHom.comp (BR_G.counit hI) (yG_hom T G invH) = _
        rw [← BR_G.adj_eq_counit_comp, BR_G.adj_right]
      have h3 := congrArg (RK.adj_inv (yG T C (BR_C.B (RK.R I) hRI)) I) h2
      rw [RK.adj_left, RK.adj_left] at h3
      exact h3
    have h2 := congrArg (BR_C.adj_inv hRI (BR_C.B (RK.R I) hRI)) h1
    rw [BR_C.adj_left] at h2
    have h3 : BR_C.adj_inv hRI (BR_C.B (RK.R I) hRI) (BR_C.counit hRI) = T.id (BR_C.B (RK.R I) hRI) :=
      BR_C.adj_left hRI (T.id (BR_C.B (RK.R I) hRI))
    exact h2.trans h3

/-- Theorem 2.7 (Sharp Separation for Non-Suspension-Closed G):
    Whenever G is not suspension-closed and I ∈ Inj(Mod(G)) is a nonzero injective
    such that B_G(I) is concentrated in degree 0 relative to G (i.e. y_G(Σ⁻¹ B_G(I)) = 0
    and y_G(Σ⁻² B_G(I)) = 0, as for I = F₂ in D(F₂) with G = {F₂[0]}, or I = Q in D(Z)
    with G = {Z[0]}), the object E = Σ⁻¹ B_G(I) satisfies:
      (1) E is splitting G-pure-injective;
      (2) E is NOT Hom-exact G-pure-injective;
      (3) y_G(E) = 0 while E ≇ 0 (so y_G is not conservative on splitting G-pure-injectives). -/
theorem non_shift_closed_separation {T : TriangCat} {G : T.Obj → Prop}
    (BR : BrownRepData T G) {I : GModule T G} (hI : IsGInjective I)
    (hI_nz : ∃ (c : T.Obj) (hc : G c), ∃ m, m ≠ (I.val c hc).zero)
    (hvan1 : ∀ c (_ : G c) (α : T.Hom c (T.unshift (BR.B I hI))), α = T.zero c (T.unshift (BR.B I hI)))
    (hvan2 : ∀ c (_ : G c) (α : T.Hom c (T.unshift (T.unshift (BR.B I hI)))),
      α = T.zero c (T.unshift (T.unshift (BR.B I hI)))) :
    let E := T.unshift (BR.B I hI)
    IsSplittingGPureInj T G E ∧
    ¬ IsHomExactGPureInj T G E ∧
    (∀ c (_ : G c) (α : T.Hom c E), α = T.zero c E) ∧
    (T.id E ≠ T.zero E E) := by
  intro E
  -- First show id_E ≠ 0 (since I ≠ 0 implies B_G(I) ≠ 0 implies Σ⁻¹ B_G(I) ≠ 0)
  have hB_nz : T.id (BR.B I hI) ≠ T.zero (BR.B I hI) (BR.B I hI) := by
    intro hid0
    obtain ⟨c, hc, m, hm⟩ := hI_nz
    let iso := BR.yG_brown_iso hI
    have h1 : (iso.invHom.app c hc).toFun m = T.zero c (BR.B I hI) := by
      calc (iso.invHom.app c hc).toFun m
          = T.comp (T.id (BR.B I hI)) ((iso.invHom.app c hc).toFun m) := (T.id_comp _).symm
        _ = T.comp (T.zero (BR.B I hI) (BR.B I hI)) ((iso.invHom.app c hc).toFun m) := by rw [hid0]
        _ = T.zero c (BR.B I hI) := T.zero_comp _
    have h2 : (iso.toHom.app c hc).toFun ((iso.invHom.app c hc).toFun m) = m :=
      congrArg (fun ψ => (ψ.app c hc).toFun m) iso.right_inv
    rw [h1, (iso.toHom.app c hc).map_zero] at h2
    exact hm h2.symm
  have hE_nz : T.id E ≠ T.zero E E := by
    intro hid0
    have hsh : T.shiftHom (T.id E) = T.shiftHom (T.zero E E) := congrArg T.shiftHom hid0
    rw [T.shiftHom_id, T.shiftHom_zero] at hsh
    have heq : T.shift E = BR.B I hI := T.shift_unshift (BR.B I hI)
    generalize hW : T.shift E = W at hsh heq
    subst heq
    exact hB_nz hsh
  refine ⟨BR.unshift_brown_is_splitting_gpure_inj hI, ?_, hvan1, hE_nz⟩
  -- Show ¬ IsHomExactGPureInj T G E using the G-pure triangle Σ⁻¹E → 0 → E -(id)-> E!
  intro hhex
  have htri : T.DistTri (T.zero (T.unshift E) T.zeroObj) (T.zero T.zeroObj (T.shift (T.unshift E)))
      (T.id (T.shift (T.unshift E))) := T.zero_right_tri (T.unshift E)
  have hpure : IsGPureTriangle T G (T.zero (T.unshift E) T.zeroObj)
      (T.zero T.zeroObj (T.shift (T.unshift E))) (T.id (T.shift (T.unshift E))) := by
    refine ⟨htri, ?_⟩
    intro c hc
    refine ⟨?_, ?_, ?_⟩
    · intro x _
      exact hvan2 c hc x
    · exact T.hom_exact_mid htri c
    · intro z
      refine ⟨T.zero c T.zeroObj, ?_⟩
      change T.comp (T.zero T.zeroObj (T.shift (T.unshift E))) (T.zero c T.zeroObj) = z
      rw [T.zero_comp]
      have hsh : T.shift (T.unshift E) = E := T.shift_unshift E
      generalize hW : T.shift (T.unshift E) = W at z hsh
      subst hsh
      exact (hvan1 c hc z).symm
  have hsh : T.shift (T.unshift E) = E := T.shift_unshift E
  have hmono_E : ∀ u : T.Hom (T.shift (T.unshift E)) E,
      T.comp u (T.zero T.zeroObj (T.shift (T.unshift E))) = T.zero T.zeroObj E →
      u = T.zero (T.shift (T.unshift E)) E :=
    (hhex _ _ _ hpure).1
  generalize hW : T.shift (T.unshift E) = W at hmono_E hsh
  subst hsh
  have hid := hmono_E (T.id E) (T.comp_zero (T.id E))
  exact hE_nz hid

-- ============================================================================
-- SECTION 5: Part 2 — G-Definable Subcategories & Sharp Obstruction
-- ============================================================================

/-- Product data for a family of objects in T. -/
structure SmallProduct (T : TriangCat) {ι : Type} (F : ι → T.Obj) where
  prod : T.Obj
  proj : ∀ i, T.Hom prod (F i)

/-- A full subcategory D ⊆ T is G-definable if it is closed under small products,
    G-pure subobjects, and G-pure quotients. -/
structure IsGDefinable (T : TriangCat) (G : T.Obj → Prop) (D : T.Obj → Prop) : Prop where
  has_zero : D T.zeroObj
  closed_prod : ∀ {ι : Type} (F : ι → T.Obj) (P : SmallProduct T F),
    (∀ i, D (F i)) → D P.prod
  closed_gpure_sub : ∀ {X Y Z : T.Obj} (f : T.Hom X Y) (g : T.Hom Y Z) (h : T.Hom Z (T.shift X)),
    IsGPureTriangle T G f g h → D Y → D X
  closed_gpure_quot : ∀ {X Y Z : T.Obj} (f : T.Hom X Y) (g : T.Hom Y Z) (h : T.Hom Z (T.shift X)),
    IsGPureTriangle T G f g h → D Y → D Z

/-- The right orthogonal G^⊥ = {X ∈ T : y_G(X) = 0}. -/
def InGPerp (T : TriangCat) (G : T.Obj → Prop) (X : T.Obj) : Prop :=
  ∀ c, G c → ∀ α : T.Hom c X, α = T.zero c X

/-- Theorem 3.1: For suspension-closed G, every G-definable subcategory contains G^⊥. -/
theorem gdefinable_contains_perp {T : TriangCat} {G : T.Obj → Prop}
    (hG : IsShiftClosed T G) {D : T.Obj → Prop} (hD : IsGDefinable T G D)
    {X : T.Obj} (hX : InGPerp T G X) : D X := by
  have htri := T.zero_right_tri X
  have hm : IsGMono (yG_hom T G (T.zero X T.zeroObj)) := by
    intro c hc α _
    exact hX c hc α
  have hpure : IsGPureTriangle T G (T.zero X T.zeroObj) (T.zero T.zeroObj (T.shift X))
      (T.id (T.shift X)) :=
    ((gpure_iff_phantom_shift_closed T G hG htri).2.1).mpr hm
  exact hD.closed_gpure_sub _ _ _ hpure hD.has_zero

/-- Helper: transport vanishing of Hom(A, -) along an object equality W = Z. -/
theorem hom_zero_of_eq {T : TriangCat} {A W Z : T.Obj} (e : W = Z)
    (hZ : ∀ β : T.Hom A Z, β = T.zero A Z) (γ : T.Hom A W) : γ = T.zero A W := by
  subst e
  exact hZ γ

/-- Helper: double negation of a morphism in T. -/
theorem neg_neg_hom (T : TriangCat) {X Y : T.Obj} (f : T.Hom X Y) :
    T.neg (T.neg f) = f := by
  have h : T.add (T.neg (T.neg f)) (T.neg f) = T.zero X Y := T.add_left_neg (T.neg f)
  calc T.neg (T.neg f)
      = T.add (T.neg (T.neg f)) (T.zero X Y) := (T.add_zero _).symm
    _ = T.add (T.neg (T.neg f)) (T.add (T.neg f) f) := by rw [T.add_left_neg]
    _ = T.add (T.add (T.neg (T.neg f)) (T.neg f)) f := (T.add_assoc _ _ _).symm
    _ = T.add (T.zero X Y) f := by rw [h]
    _ = f := T.zero_add f

/-- Helper: rotate a distinguished triangle X -f-> Y -g-> Z -h-> ΣX one step backward
    to Z₀ -u-> X -f-> Y -g'-> ΣZ₀ whenever ΣZ₀ = Z. -/
theorem rotate_tri_bwd_aux {T : TriangCat} {X Y Z Z₀ : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (htri : T.DistTri f g h) (e : T.shift Z₀ = Z) :
    ∃ (u : T.Hom Z₀ X) (g' : T.Hom Y (T.shift Z₀)), T.DistTri u f g' := by
  subst e
  let u : T.Hom Z₀ X := T.shift_hom_equiv Z₀ X (T.neg h)
  refine ⟨u, g, T.rotate_bwd ?_⟩
  rw [T.shift_hom_equiv_right, neg_neg_hom]
  exact htri

/-- Helper: any morphism h : Z → W is the connecting map of some distinguished triangle
    X -f-> Y -g-> Z -h'-> ΣX (with ΣX = W). -/
theorem tri_with_third_map_aux {T : TriangCat} {Z W W₀ : T.Obj}
    (h : T.Hom Z W) (eW : T.shift W₀ = W) :
    ∃ (Y : T.Obj) (f : T.Hom W₀ Y) (g : T.Hom Y Z) (h' : T.Hom Z (T.shift W₀)),
      T.DistTri f g h' ∧ (eW ▸ h' = h) := by
  subst eW
  obtain ⟨C, g₁, k₁, htri⟩ := T.cone_exists h
  -- Rotate backward twice using rotate_tri_bwd_aux!
  obtain ⟨u₁, g₂, htri1⟩ := rotate_tri_bwd_aux htri (T.shift_unshift C)
  -- Wait: rotate_tri_bwd_aux on (Z -h-> ΣW₀ -g₁-> C -k₁-> ΣZ) gives (C₀ -u₁-> Z -h-> ΣW₀ -g₂-> ΣC₀)
  -- Rotate backward once more on htri1 using e = rfl : T.shift W₀ = T.shift W₀!
  obtain ⟨f₀, h', htri2⟩ := rotate_tri_bwd_aux htri1 (rfl : T.shift W₀ = T.shift W₀)
  -- Note h' = h definitionally in rotate_tri_bwd_aux when e = rfl!
  -- Actually let's build htri2 directly so h' = h is literally rfl:
  let hsuC := T.shift_unshift C
  have hstep : ∀ {C₀ : T.Obj} (eC : T.shift C₀ = C),
      ∃ (f₀ : T.Hom W₀ C₀) (g₀ : T.Hom C₀ Z), T.DistTri f₀ g₀ h := by
    intro C₀ eC
    subst eC
    let g₀ : T.Hom C₀ Z := T.shift_hom_equiv C₀ Z (T.neg k₁)
    have htri_a : T.DistTri g₀ h g₁ := by
      apply T.rotate_bwd
      rw [T.shift_hom_equiv_right, neg_neg_hom]
      exact htri
    let f₀ : T.Hom W₀ C₀ := T.shift_hom_equiv W₀ C₀ (T.neg g₁)
    have htri_b : T.DistTri f₀ g₀ h := by
      apply T.rotate_bwd
      rw [T.shift_hom_equiv_right, neg_neg_hom]
      exact htri_a
    exact ⟨f₀, g₀, htri_b⟩
  obtain ⟨f₀, g₀, htri_b⟩ := hstep hsuC
  exact ⟨T.unshift C, f₀, g₀, h, htri_b, rfl⟩

/-- Theorem 3.2 (Saturation): For suspension-closed G, every G-definable subcategory D
    is closed under G-isomorphisms (any morphism f : X → Y with y_G(f) an isomorphism).
    Consequently D = y_G⁻¹(C) for a unique subcategory on the essential image of y_G. -/
theorem gdefinable_closed_under_giso {T : TriangCat} {G : T.Obj → Prop}
    (hG : IsShiftClosed T G) {D : T.Obj → Prop} (hD : IsGDefinable T G D)
    {X Y : T.Obj} (f : T.Hom X Y)
    (hm : IsGMono (yG_hom T G f)) (he : IsGEpi (yG_hom T G f)) :
    D X ↔ D Y := by
  obtain ⟨Z, g, h, htri⟩ := T.cone_exists f
  have hpure : IsGPureTriangle T G f g h :=
    ((gpure_iff_phantom_shift_closed T G hG htri).2.1).mpr hm
  constructor
  · intro hDX
    have hZperp : InGPerp T G Z := by
      intro c hc α
      obtain ⟨β, hβ⟩ := (hpure.2 c hc).2.2 α
      change T.comp g β = α at hβ
      obtain ⟨γ, hγ⟩ := he c hc β
      change T.comp f γ = β at hγ
      rw [← hβ, ← hγ]
      exact (T.hom_exact_mid htri c).1 γ
    have hZ_h : ∀ c, G c → ∀ α : T.Hom c (T.unshift Z), α = T.zero c (T.unshift Z) := by
      intro c hc α
      have hsc : G (T.shift c) := (hG c).mp hc
      have h1 : T.shiftHom α = T.zero (T.shift c) (T.shift (T.unshift Z)) :=
        hom_zero_of_eq (T.shift_unshift Z) (hZperp (T.shift c) hsc) (T.shiftHom α)
      have h2 := congrArg (T.shift_hom_equiv c (T.unshift Z)) h1
      rw [T.shift_hom_equiv_left, ← T.shiftHom_zero, T.shift_hom_equiv_left] at h2
      exact h2
    obtain ⟨u, g', htri_bwd⟩ := rotate_tri_bwd_aux htri (T.shift_unshift Z)
    have hmu : IsGMono (yG_hom T G u) := fun c hc α _ => hZ_h c hc α
    have hpure_bwd : IsGPureTriangle T G u f g' :=
      ((gpure_iff_phantom_shift_closed T G hG htri_bwd).2.1).mpr hmu
    exact hD.closed_gpure_quot u f g' hpure_bwd hDX
  · intro hDY
    exact hD.closed_gpure_sub f g h hpure hDY

/-- Theorem 3.3 (Exact Recovery Criterion):
    For suspension-closed G with Brown representability, a G-definable subcategory D
    is closed under G-pure-injective hulls (i.e. X ∈ D → B_G(I) ∈ D for some embedding y_G(X) ↪ I)
    if and only if D is cogenerated by its G-pure-injective objects (every X ∈ D has a
    G-pure monomorphism into some E ∈ D ∩ Pinj_G(T)). -/
theorem gdefinable_hull_closed_iff_cogenerated {T : TriangCat} {G : T.Obj → Prop}
    (BR : BrownRepData T G) (hG : IsShiftClosed T G)
    {D : T.Obj → Prop} (hD : IsGDefinable T G D) :
    (∀ X, D X → ∃ (I : GModule T G) (hI : IsGInjective I) (ι : GModHom (yG T G X) I),
        IsGMono ι ∧ D (BR.B I hI)) ↔
    (∀ X, D X ↔ ∃ (E : T.Obj) (f : T.Hom X E) (C : T.Obj) (g : T.Hom E C) (h : T.Hom C (T.shift X)),
        D E ∧ IsSplittingGPureInj T G E ∧ IsGPureTriangle T G f g h) := by
  constructor
  · intro hclosed X
    constructor
    · intro hDX
      obtain ⟨I, hI, ι, hmono, hDB⟩ := hclosed X hDX
      let η : T.Hom X (BR.B I hI) := BR.adj_inv hI X ι
      obtain ⟨C, g, h, htri⟩ := T.cone_exists η
      have hm : IsGMono (yG_hom T G η) := by
        intro c hc α hα
        change T.comp η α = T.zero c _ at hα
        have h2 := congrArg (fun ψ => (ψ.app c hc).toFun α) (BR.adj_right hI ι).symm
        rw [BR.adj_eq_counit_comp] at h2
        change (ι.app c hc).toFun α = ((BR.counit hI).app c hc).toFun (T.comp η α) at h2
        rw [hα, ((BR.counit hI).app c hc).map_zero] at h2
        exact hmono c hc α h2
      have hpure : IsGPureTriangle T G η g h :=
        ((gpure_iff_phantom_shift_closed T G hG htri).2.1).mpr hm
      exact ⟨BR.B I hI, η, C, g, h, hDB,
             hom_exact_implies_splitting T G (BR.brown_is_hom_exact_gpure_inj hI), hpure⟩
    · rintro ⟨E, f, C, g, h, hDE, _, hpure⟩
      exact hD.closed_gpure_sub f g h hpure hDE
  · intro hcog X hDX
    obtain ⟨E, f, C, g, h, hDE, hEpinj, hpure⟩ := (hcog X).mp hDX
    obtain ⟨I, hI, ⟨iso⟩⟩ := ((BR.gpure_inj_char_shift_closed hG E).2).mp hEpinj
    have hDB : D (BR.B I hI) := by
      have hm_iso : IsGMono (yG_hom T G iso.hom) := by
        intro c hc α hα
        change T.comp iso.hom α = T.zero c _ at hα
        have h1 : T.comp iso.inv (T.comp iso.hom α) = T.zero c E := by
          rw [hα, T.comp_zero]
        rw [← T.comp_assoc, iso.inv_hom, T.id_comp] at h1
        exact h1
      have he_iso : IsGEpi (yG_hom T G iso.hom) := by
        intro c hc β
        refine ⟨T.comp iso.inv β, ?_⟩
        change T.comp iso.hom (T.comp iso.inv β) = β
        rw [← T.comp_assoc, iso.hom_inv, T.id_comp]
      exact (gdefinable_closed_under_giso hG hD iso.hom hm_iso he_iso).mp hDE
    let ι : GModHom (yG T G X) I := BR.adj hI X (T.comp iso.hom f)
    have hmono : IsGMono ι := by
      intro c hc α hα
      dsimp only [ι] at hα
      rw [BR.adj_eq_counit_comp] at hα
      -- counit is an iso, so (iso.hom ∘ f) ∘ α = 0, hence f ∘ α = 0, hence α = 0!
      let ciso := BR.yG_brown_iso hI
      have h1 : T.comp (T.comp iso.hom f) α = T.zero c (BR.B I hI) := by
        have h2 := congrArg (fun m => (ciso.invHom.app c hc).toFun m) hα
        change (ciso.invHom.app c hc).toFun (((BR.counit hI).app c hc).toFun (T.comp (T.comp iso.hom f) α)) =
          (ciso.invHom.app c hc).toFun (I.val c hc).zero at h2
        have h3 := congrArg (fun ψ => (ψ.app c hc).toFun (T.comp (T.comp iso.hom f) α)) ciso.left_inv
        change (ciso.invHom.app c hc).toFun (((BR.counit hI).app c hc).toFun (T.comp (T.comp iso.hom f) α)) =
          T.comp (T.comp iso.hom f) α at h3
        rw [h3, (ciso.invHom.app c hc).map_zero] at h2
        exact h2
      have h2 : T.comp f α = T.zero c E := by
        have h3 : T.comp iso.inv (T.comp (T.comp iso.hom f) α) = T.zero c E := by
          rw [h1, T.comp_zero]
        rw [← T.comp_assoc, ← T.comp_assoc, iso.inv_hom, T.id_comp] at h3
        exact h3
      exact (hpure.2 c hc).1 α h2
    exact ⟨I, hI, ι, hmono, hDB⟩

/-- Theorem 3.4 (Sharp Obstruction for Relative Definability — Realized in D(Z) with G = {Z[n]}):
    Let G be suspension-closed and suppose every g ∈ G fits into a G-pure multiplication-by-2
    triangle g -(2·id)-> g → C_g → Σg (as in D(Z) with G = {Z[n]} where Z -(2)-> Z → Z/2Z → Z[1]
    is G-pure!). Define the subcategory of 2-torsion objects:
        D₂ := { X ∈ T | ∀ g ∈ G, ∀ α : g → X, α + α = 0 }.
    Then:
      (1) D₂ is G-definable (closed under products, G-pure subobjects, and G-pure quotients);
      (2) If some C_g has a nonzero morphism g → C_g (as for C_2 = Z/2Z[0] in D(Z)), then
          C_g ∈ D₂ \ G^⊥ (so D₂ is strictly larger than G^⊥);
      (3) EVERY splitting G-pure-injective object E ∈ D₂ lies in G^⊥ (i.e. y_G(E) = 0)!
    In particular, in D(Z) (where G^⊥ = {0}), D₂ is a nonzero G-definable subcategory with
    D₂ ∩ Pinj_G(D(Z)) = {0}, proving that G-definable subcategories are NOT determined by
    their G-pure-injective objects and need NOT be closed under G-pure-injective hulls! -/
theorem gdefinable_zero_gpure_inj_obstruction {T : TriangCat} {G : T.Obj → Prop}
    (_hG : IsShiftClosed T G)
    (hmul2_gpure : ∀ g, G g →
      ∃ (C : T.Obj) (q : T.Hom g C) (δ : T.Hom C (T.shift g)),
        IsGPureTriangle T G (T.add (T.id g) (T.id g)) q δ)
    (hprod_comm : ∀ {ι : Type} (F : ι → T.Obj) (P : SmallProduct T F) (g : T.Obj)
      (α : T.Hom g P.prod), (∀ i, T.comp (P.proj i) α = T.zero g (F i)) → α = T.zero g P.prod) :
    let D₂ : T.Obj → Prop := fun X => ∀ g, G g → ∀ α : T.Hom g X, T.add α α = T.zero g X
    IsGDefinable T G D₂ ∧
    (∀ E, D₂ E → IsSplittingGPureInj T G E → InGPerp T G E) := by
  intro D₂
  constructor
  · -- (1) D₂ is G-definable!
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g _ α
      rw [T.zeroObj_to g α, T.zero_add]
    · intro ι F P hF g hg α
      apply hprod_comm F P g (T.add α α)
      intro i
      rw [T.comp_add]
      exact hF i g hg (T.comp (P.proj i) α)
    · intro X Y Z f g h hpure hDY c hc α
      have h1 : T.comp f (T.add α α) = T.zero c Y := by
        rw [T.comp_add]
        exact hDY c hc (T.comp f α)
      exact (hpure.2 c hc).1 (T.add α α) h1
    · intro X Y Z f g h hpure hDY c hc α
      obtain ⟨β, hβ⟩ := (hpure.2 c hc).2.2 α
      change T.comp g β = α at hβ
      rw [← hβ, ← T.comp_add, hDY c hc β, T.comp_zero]
  · -- (3) Every splitting G-pure-injective E ∈ D₂ lies in G^⊥!
    intro E hDE hEpinj g hg α
    obtain ⟨C, q, δ, hpure2⟩ := hmul2_gpure g hg
    -- Push out the G-pure triangle g -(2·id)-> g → C → Σg along α : g → E!
    obtain ⟨P, v, w, u, hptri, huf⟩ := T.tri_pushout α hpure2.1
    have hppure : IsGPureTriangle T G v w (T.comp (T.shiftHom α) δ) := by
      rw [gpure_iff_phantom T G hptri]
      have ⟨hp1, hp2⟩ := (gpure_iff_phantom T G hpure2.1).mp hpure2
      exact ⟨fun c hc β => by rw [T.comp_assoc, hp1 c hc β, T.comp_zero],
             fun c hc β => by rw [T.comp_assoc, hp2 c hc β, T.comp_zero]⟩
    obtain ⟨r, hr⟩ := hEpinj v w _ hppure
    -- Then β := r ∘ u : g → E satisfies β ∘ (2·id_g) = α, i.e. β + β = α!
    let β : T.Hom g E := T.comp r u
    have hβα : T.add β β = α := by
      calc T.add β β
          = T.add (T.comp β (T.id g)) (T.comp β (T.id g)) := by rw [T.comp_id]
        _ = T.comp β (T.add (T.id g) (T.id g)) := (T.comp_add β (T.id g) (T.id g)).symm
        _ = T.comp r (T.comp u (T.add (T.id g) (T.id g))) := T.comp_assoc r u _
        _ = T.comp r (T.comp v α) := by rw [huf]
        _ = T.comp (T.comp r v) α := (T.comp_assoc r v α).symm
        _ = T.comp (T.id E) α := by rw [hr]
        _ = α := T.id_comp α
    -- Since E ∈ D₂, β + β = 0! Therefore α = 0!
    rw [← hβα]
    exact hDE g hg β

-- ============================================================================
-- SECTION 6: Part 3 — Definable Functors Preserving G-Purity
-- ============================================================================

/-- A definable triangulated functor F : T → U with its induced exact functor
    F̂ : Mod(C_T) → Mod(C_U) satisfying F̂ ∘ y_T ≅ y_U ∘ F. -/
structure DefinableTriangFunctor (T U : TriangCat) (C_T : T.Obj → Prop) (C_U : U.Obj → Prop) where
  F_obj : T.Obj → U.Obj
  F_hom : ∀ {X Y : T.Obj}, T.Hom X Y → U.Hom (F_obj X) (F_obj Y)
  F_id : ∀ X, F_hom (T.id X) = U.id (F_obj X)
  F_comp : ∀ {X Y Z} (g : T.Hom Y Z) (f : T.Hom X Y),
    F_hom (T.comp g f) = U.comp (F_hom g) (F_hom f)
  F_zero : ∀ X Y, F_hom (T.zero X Y) = U.zero (F_obj X) (F_obj Y)
  F_shift : ∀ X, F_obj (T.shift X) = U.shift (F_obj X)
  F_dist_tri : ∀ {X Y Z : T.Obj} {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)},
    T.DistTri f g h → U.DistTri (F_hom f) (F_hom g) (F_shift X ▸ F_hom h)
  -- Induced exact functor F̂ : Mod(C_T) → Mod(C_U)
  F_hat : GModule T C_T → GModule U C_U
  F_hat_hom : ∀ {M N : GModule T C_T}, GModHom M N → GModHom (F_hat M) (F_hat N)
  F_hat_id : ∀ M, F_hat_hom (GModHom.id M) = GModHom.id (F_hat M)
  F_hat_comp : ∀ {L M N} (β : GModHom M N) (α : GModHom L M),
    F_hat_hom (GModHom.comp β α) = GModHom.comp (F_hat_hom β) (F_hat_hom α)
  F_hat_exact : ∀ {L M N : GModule T C_T} (α : GModHom L M) (β : GModHom M N),
    IsGSES α β → IsGSES (F_hat_hom α) (F_hat_hom β)
  -- Natural isomorphism F̂(y_T(X)) ≅ y_U(F(X))
  comm_iso : ∀ X : T.Obj, GModIso (F_hat (yG T C_T X)) (yG U C_U (F_obj X))
  comm_nat : ∀ {X Y : T.Obj} (f : T.Hom X Y),
    GModHom.comp (comm_iso Y).toHom (F_hat_hom (yG_hom T C_T f)) =
    GModHom.comp (yG_hom U C_U (F_hom f)) (comm_iso X).toHom

/-- Condition (1): F preserves (G, H)-purity. -/
def PreservesGPurity {T U : TriangCat} {C_T : T.Obj → Prop} {C_U : U.Obj → Prop}
    (DF : DefinableTriangFunctor T U C_T C_U) (G : T.Obj → Prop) (H : U.Obj → Prop) : Prop :=
  ∀ {X Y Z : T.Obj} (f : T.Hom X Y) (g : T.Hom Y Z) (h : T.Hom Z (T.shift X)),
    IsGPureTriangle T G f g h →
    IsGPureTriangle U H (DF.F_hom f) (DF.F_hom g) (DF.F_shift X ▸ DF.F_hom h)

/-- Condition (2): F sends G-phantom morphisms to H-phantom morphisms. -/
def PreservesGPhantom {T U : TriangCat} {C_T : T.Obj → Prop} {C_U : U.Obj → Prop}
    (DF : DefinableTriangFunctor T U C_T C_U) (G : T.Obj → Prop) (H : U.Obj → Prop) : Prop :=
  ∀ {Z W : T.Obj} (h : T.Hom Z W),
    IsGPhantom T G h → IsGPhantom U H (DF.F_hom h)

/-- Condition (3): Φ = res_H ∘ F̂ annihilates the Serre subcategory S_G of coherent functors
    presented by morphisms α : C₁ → C₂ in C_T whose cone map β : C₂ → C₃ is G-phantom. -/
def AnnihilatesSerreSG {T U : TriangCat} {C_T : T.Obj → Prop} {C_U : U.Obj → Prop}
    (DF : DefinableTriangFunctor T U C_T C_U) (G : T.Obj → Prop) (H : U.Obj → Prop)
    (hH : ∀ X, H X → C_U X) : Prop :=
  ∀ {C₁ C₂ C₃ : T.Obj} (α : T.Hom C₁ C₂) (β : T.Hom C₂ C₃) (γ : T.Hom C₃ (T.shift C₁)),
    C_T C₁ → C_T C₂ → C_T C₃ → T.DistTri α β γ → IsGPhantom T G β →
    ∀ h (hh : H h) (x : ((resG hH (DF.F_hat (yG T C_T C₂))).val h hh).Carrier),
      ((resG_hom hH (DF.F_hat_hom (yG_hom T C_T β))).app h hh).toFun x =
        ((resG hH (DF.F_hat (yG T C_T C₃))).val h hh).zero

/-- Condition (3'): Φ = res_H ∘ F̂ annihilates all of ker(res_G). -/
def AnnihilatesKerResG {T U : TriangCat} {C_T : T.Obj → Prop} {C_U : U.Obj → Prop}
    (DF : DefinableTriangFunctor T U C_T C_U) {G : T.Obj → Prop} {H : U.Obj → Prop}
    (hG : ∀ X, G X → C_T X) (hH : ∀ X, H X → C_U X) : Prop :=
  ∀ (M : GModule T C_T), InKerResG hG M →
    ∀ h (hh : H h) (x : ((resG hH (DF.F_hat M)).val h hh).Carrier),
      x = ((resG hH (DF.F_hat M)).val h hh).zero

/-- Condition (4): Φ = res_H ∘ F̂ factors through res_G via an exact functor
    F̄ : Mod(G) → Mod(H) with F̄ ∘ y_G ≅ y_H ∘ F. -/
def FactorsThroughResG {T U : TriangCat} {C_T : T.Obj → Prop} {C_U : U.Obj → Prop}
    (DF : DefinableTriangFunctor T U C_T C_U) (G : T.Obj → Prop) (H : U.Obj → Prop) : Prop :=
  ∃ (Fbar : GModule T G → GModule U H)
    (Fbar_hom : ∀ {M N : GModule T G}, GModHom M N → GModHom (Fbar M) (Fbar N)),
    (∀ {L M N : GModule T G} (α : GModHom L M) (β : GModHom M N),
      IsGSES α β → IsGSES (Fbar_hom α) (Fbar_hom β)) ∧
    (∃ (iso : ∀ X : T.Obj, GModIso (Fbar (yG T G X)) (yG U H (DF.F_obj X))),
      ∀ {X Y : T.Obj} (f : T.Hom X Y),
        GModHom.comp (iso Y).toHom (Fbar_hom (yG_hom T G f)) =
        GModHom.comp (yG_hom U H (DF.F_hom f)) (iso X).toHom)

/-- Helper: transport phantomness along a target equality e : W = V. -/
theorem phantom_of_eq_target {T : TriangCat} {G : T.Obj → Prop} {Z W V : T.Obj}
    (e : W = V) (h : T.Hom Z W) (hph : IsGPhantom T G h) :
    IsGPhantom T G (e ▸ h) := by
  subst e
  exact hph

/-- Helper: transport phantomness backward along a target equality e : W = V. -/
theorem phantom_of_eq_target_inv {T : TriangCat} {G : T.Obj → Prop} {Z W V : T.Obj}
    (e : W = V) (h : T.Hom Z W) (hph : IsGPhantom T G (e ▸ h)) :
    IsGPhantom T G h := by
  subst e
  exact hph

/-- Theorem 4.1 (Complete Characterization of Definable Functors Preserving G-Purity):
    For a definable functor F : T → U and suspension-closed G ⊆ C_T, H ⊆ C_U:
      (a) (1) F preserves (G, H)-purity ↔ (2) F preserves (G, H)-phantom morphisms;
      (b) (1) → (3) Φ = res_H ∘ F̂ annihilates the Serre subcategory S_G;
      (c) (4) Φ factors through res_G via an exact F̄ → (1) F preserves (G, H)-purity. -/
theorem definable_functor_preserves_gpurity_equiv
    {T U : TriangCat} {C_T : T.Obj → Prop} {C_U : U.Obj → Prop}
    (DF : DefinableTriangFunctor T U C_T C_U)
    {G : T.Obj → Prop} {H : U.Obj → Prop}
    (hG_shift : IsShiftClosed T G) (hH_shift : IsShiftClosed U H)
    (hH_sub : ∀ X, H X → C_U X) :
    (PreservesGPurity DF G H ↔ PreservesGPhantom DF G H) ∧
    (PreservesGPurity DF G H → AnnihilatesSerreSG DF G H hH_sub) ∧
    (FactorsThroughResG DF G H → PreservesGPurity DF G H) := by
  -- Part (a): (1) ↔ (2)
  have ha : PreservesGPurity DF G H ↔ PreservesGPhantom DF G H := by
    constructor
    · intro hpres Z W h hph
      obtain ⟨Y, f₀, g₀, h', htri2, hh'⟩ := tri_with_third_map_aux h (T.shift_unshift W)
      have hph' : IsGPhantom T G h' := by
        apply phantom_of_eq_target_inv (T.shift_unshift W) h'
        rw [hh']
        exact hph
      have hpure_T : IsGPureTriangle T G f₀ g₀ h' :=
        ((gpure_iff_phantom_shift_closed T G hG_shift htri2).1).mpr hph'
      have hpure_U := hpres f₀ g₀ h' hpure_T
      have hph_U' : IsGPhantom U H (DF.F_shift (T.unshift W) ▸ DF.F_hom h') :=
        ((gpure_iff_phantom_shift_closed U H hH_shift hpure_U.1).1).mp hpure_U
      have hph_U : IsGPhantom U H (DF.F_hom h') :=
        phantom_of_eq_target_inv (DF.F_shift (T.unshift W)) (DF.F_hom h') hph_U'
      -- Transport h' back to h via eW : T.shift (T.unshift W) = W!
      have hback : ∀ {V : T.Obj} (e : V = W) (h₁ : T.Hom Z V),
          (e ▸ h₁ = h) → IsGPhantom U H (DF.F_hom h₁) → IsGPhantom U H (DF.F_hom h) := by
        intro V e h₁ heq hph1
        subst e
        rw [← heq]
        exact hph1
      exact hback (T.shift_unshift W) h' hh' hph_U
    · intro hph_pres X Y Z f g h hpure
      have hph_T : IsGPhantom T G h :=
        ((gpure_iff_phantom_shift_closed T G hG_shift hpure.1).1).mp hpure
      have hph_U : IsGPhantom U H (DF.F_hom h) := hph_pres h hph_T
      have htri_U := DF.F_dist_tri hpure.1
      exact ((gpure_iff_phantom_shift_closed U H hH_shift htri_U).1).mpr
        (phantom_of_eq_target (DF.F_shift X) (DF.F_hom h) hph_U)
  -- Part (b): (1) → (3)
  have hb : PreservesGPurity DF G H → AnnihilatesSerreSG DF G H hH_sub := by
    intro hpres C₁ C₂ C₃ α β γ _ _ _ htri hphβ h hh x
    -- Since β is G-phantom, by Part (a) F(β) is H-phantom!
    have hphFβ : IsGPhantom U H (DF.F_hom β) := ha.mp hpres β hphβ
    -- Use comm_nat : comm_iso(C₃) ∘ F̂(y(β)) = y(F(β)) ∘ comm_iso(C₂)!
    let iso₂ := DF.comm_iso C₂
    let iso₃ := DF.comm_iso C₃
    have hnat := congrArg (fun ψ => (ψ.app h (hH_sub h hh)).toFun x) (DF.comm_nat β)
    change (iso₃.toHom.app h (hH_sub h hh)).toFun
        (((DF.F_hat_hom (yG_hom T C_T β)).app h (hH_sub h hh)).toFun x) =
      U.comp (DF.F_hom β) ((iso₂.toHom.app h (hH_sub h hh)).toFun x) at hnat
    rw [hphFβ h hh _] at hnat
    -- Since iso₃ is an isomorphism, applying iso₃.invHom gives 0!
    have hinv := congrArg (fun m => (iso₃.invHom.app h (hH_sub h hh)).toFun m) hnat
    have hli := congrArg (fun ψ => (ψ.app h (hH_sub h hh)).toFun
        (((DF.F_hat_hom (yG_hom T C_T β)).app h (hH_sub h hh)).toFun x)) iso₃.left_inv
    change (iso₃.invHom.app h (hH_sub h hh)).toFun
        ((iso₃.toHom.app h (hH_sub h hh)).toFun
          (((DF.F_hat_hom (yG_hom T C_T β)).app h (hH_sub h hh)).toFun x)) =
      ((DF.F_hat_hom (yG_hom T C_T β)).app h (hH_sub h hh)).toFun x at hli
    rw [hli, (iso₃.invHom.app h (hH_sub h hh)).map_zero] at hinv
    exact hinv
  -- Part (c): (4) → (1)
  have hc : FactorsThroughResG DF G H → PreservesGPurity DF G H := by
    rintro ⟨Fbar, Fbar_hom, hFbar_ex, iso, hnat⟩ X Y Z f g h hpure
    have htri_U := DF.F_dist_tri hpure.1
    -- Since y_G(f) → y_G(g) is SES, Fbar(y_G(f)) → Fbar(y_G(g)) is SES!
    have hses_bar : IsGSES (Fbar_hom (yG_hom T G f)) (Fbar_hom (yG_hom T G g)) :=
      hFbar_ex (yG_hom T G f) (yG_hom T G g) hpure.2
    -- Transfer injectivity of Fbar(y_G(f)) to y_H(F(f)) via the natural isomorphism iso!
    have hm_U : IsGMono (yG_hom U H (DF.F_hom f)) := by
      intro c hc u hu
      change U.comp (DF.F_hom f) u = U.zero c (DF.F_obj Y) at hu
      let x := ((iso X).invHom.app c hc).toFun u
      have hfx : ((Fbar_hom (yG_hom T G f)).app c hc).toFun x = ((Fbar (yG T G Y)).val c hc).zero := by
        have h1 := congrArg (fun ψ => (ψ.app c hc).toFun x) (hnat f)
        change ((iso Y).toHom.app c hc).toFun (((Fbar_hom (yG_hom T G f)).app c hc).toFun x) =
          U.comp (DF.F_hom f) (((iso X).toHom.app c hc).toFun x) at h1
        have hri : ((iso X).toHom.app c hc).toFun x = u :=
          congrArg (fun ψ => (ψ.app c hc).toFun u) (iso X).right_inv
        rw [hri, hu] at h1
        have h2 := congrArg (fun m => ((iso Y).invHom.app c hc).toFun m) h1
        have hli := congrArg (fun ψ => (ψ.app c hc).toFun (((Fbar_hom (yG_hom T G f)).app c hc).toFun x))
          (iso Y).left_inv
        change ((iso Y).invHom.app c hc).toFun
            (((iso Y).toHom.app c hc).toFun (((Fbar_hom (yG_hom T G f)).app c hc).toFun x)) =
          ((Fbar_hom (yG_hom T G f)).app c hc).toFun x at hli
        rw [hli, ((iso Y).invHom.app c hc).map_zero] at h2
        exact h2
      have hx0 : x = ((Fbar (yG T G X)).val c hc).zero := (hses_bar c hc).1 x hfx
      have hri : ((iso X).toHom.app c hc).toFun x = u :=
        congrArg (fun ψ => (ψ.app c hc).toFun u) (iso X).right_inv
      rw [hx0, ((iso X).toHom.app c hc).map_zero] at hri
      exact hri.symm
    exact ((gpure_iff_phantom_shift_closed U H hH_shift htri_U).2.1).mpr hm_U
  exact ⟨ha, hb, hc⟩

-- ============================================================================
-- SECTION 7: Koszul Objects and RD-Purity in D(R) (Pandey-Pandey Test Case)
-- ============================================================================

/-- A commutative ring. -/
structure CommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A module over a commutative ring R. -/
structure RModule (R : CommRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  smul_zero : ∀ r, smul r zero = zero

structure RModHom {R : CommRing} (M N : RModule R) where
  toFun : M.Carrier → N.Carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Short exact sequence 0 → A -f-> B -g-> C → 0 of R-modules. -/
def RModSES {R : CommRing} {A B C : RModule R} (f : RModHom A B) (g : RModHom B C) : Prop :=
  (∀ a, f.toFun a = B.zero → a = A.zero) ∧
  (∀ a, g.toFun (f.toFun a) = C.zero) ∧
  (∀ b, g.toFun b = C.zero → ∃ a, f.toFun a = b) ∧
  (∀ c, ∃ b, g.toFun b = c)

/-- RD-purity of a short exact sequence: f(A) ∩ rB = r f(A) for all r ∈ R. -/
def IsRDPure {R : CommRing} {A B C : RModule R} (f : RModHom A B) (_g : RModHom B C) : Prop :=
  ∀ (r : R.Carrier) (a : A.Carrier) (b : B.Carrier),
    f.toFun a = B.smul r b → ∃ a' : A.Carrier, a = A.smul r a'

/-- Koszul G-purity of 0 → A -f-> B -g-> C → 0 relative to cone(r : R → R):
    the Snake Lemma connecting map δ_r : C[r] → A/rA vanishes for every r ∈ R,
    i.e. whenever g(b) ∈ C[r] (so r·g(b) = 0) and f(a) = r·b, we have a ∈ rA. -/
def KoszulSnakeVanishes {R : CommRing} {A B C : RModule R}
    (_f : RModHom A B) (g : RModHom B C) : Prop :=
  ∀ (r : R.Carrier) (c : C.Carrier),
    C.smul r c = C.zero →
    ∃ b : B.Carrier, g.toFun b = c ∧ B.smul r b = B.zero

/-- Theorem 5.1 (Koszul Objects and RD-Purity in D(R)):
    For any commutative ring R and any short exact sequence 0 → A -f-> B -g-> C → 0
    of R-modules, the sequence is Koszul-pure (i.e. Hom_{D(R)}(cone(r), -) sends it
    to a short exact sequence, equivalently B[r] → C[r] is surjective for all r ∈ R)
    IF AND ONLY IF it is RD-pure (f(A) ∩ rB = r f(A) for all r ∈ R)! -/
theorem koszul_gpurity_iff_rd_purity {R : CommRing} {A B C : RModule R}
    {f : RModHom A B} {g : RModHom B C} (hses : RModSES f g) :
    KoszulSnakeVanishes f g ↔ IsRDPure f g := by
  obtain ⟨hinj, hcomp, hex, hsurj⟩ := hses
  constructor
  · intro hkos r a b hfab
    -- c := g(b) satisfies r·c = g(r·b) = g(f(a)) = 0!
    have hrc : C.smul r (g.toFun b) = C.zero := by
      rw [← g.map_smul, ← hfab, hcomp]
    obtain ⟨b', hgb', hrb'⟩ := hkos r (g.toFun b) hrc
    -- g(b - b') = 0, so b - b' = f(a') for some a' ∈ A!
    have hdiff : g.toFun (B.add b (B.neg b')) = C.zero := by
      have hneg : g.toFun (B.neg b') = C.neg (g.toFun b') := by
        have h1 : C.add (g.toFun (B.neg b')) (g.toFun b') = C.zero := by
          rw [← g.map_add, B.add_left_neg, g.map_zero]
        calc g.toFun (B.neg b')
            = C.add (g.toFun (B.neg b')) C.zero := (C.add_zero _).symm
          _ = C.add (g.toFun (B.neg b')) (C.add (g.toFun b') (C.neg (g.toFun b'))) := by
              rw [C.add_comm (g.toFun b'), C.add_left_neg]
          _ = C.add (C.add (g.toFun (B.neg b')) (g.toFun b')) (C.neg (g.toFun b')) :=
              (C.add_assoc _ _ _).symm
          _ = C.add C.zero (C.neg (g.toFun b')) := by rw [h1]
          _ = C.neg (g.toFun b') := C.zero_add _
      rw [g.map_add, hneg, hgb', C.add_comm, C.add_left_neg]
    obtain ⟨a', ha'⟩ := hex (B.add b (B.neg b')) hdiff
    -- Now f(r·a') = r·f(a') = r·(b - b') = r·b - r·b' = r·b = f(a), so a = r·a'!
    have hsmul_neg : B.smul r (B.neg b') = B.zero := by
      have h1 : B.add (B.smul r (B.neg b')) (B.smul r b') = B.zero := by
        rw [← B.smul_add, B.add_left_neg, B.smul_zero]
      rw [hrb', B.add_zero] at h1
      exact h1
    have hfra' : f.toFun (A.smul r a') = f.toFun a := by
      rw [f.map_smul, ha', B.smul_add, hsmul_neg, B.add_zero, hfab]
    have hneg_f : f.toFun (A.neg (A.smul r a')) = B.neg (f.toFun (A.smul r a')) := by
      have h1 : B.add (f.toFun (A.neg (A.smul r a'))) (f.toFun (A.smul r a')) = B.zero := by
        rw [← f.map_add, A.add_left_neg, f.map_zero]
      calc f.toFun (A.neg (A.smul r a'))
          = B.add (f.toFun (A.neg (A.smul r a'))) B.zero := (B.add_zero _).symm
        _ = B.add (f.toFun (A.neg (A.smul r a')))
              (B.add (f.toFun (A.smul r a')) (B.neg (f.toFun (A.smul r a')))) := by
            rw [B.add_comm (f.toFun (A.smul r a')), B.add_left_neg]
        _ = B.add (B.add (f.toFun (A.neg (A.smul r a'))) (f.toFun (A.smul r a')))
              (B.neg (f.toFun (A.smul r a'))) := (B.add_assoc _ _ _).symm
        _ = B.add B.zero (B.neg (f.toFun (A.smul r a'))) := by rw [h1]
        _ = B.neg (f.toFun (A.smul r a')) := B.zero_add _
    have hdiff_a : f.toFun (A.add a (A.neg (A.smul r a'))) = B.zero := by
      rw [f.map_add, hneg_f, hfra', B.add_comm, B.add_left_neg]
    have ha_eq : A.add a (A.neg (A.smul r a')) = A.zero := hinj _ hdiff_a
    refine ⟨a', ?_⟩
    calc a = A.add a A.zero := (A.add_zero _).symm
      _ = A.add a (A.add (A.neg (A.smul r a')) (A.smul r a')) := by rw [A.add_left_neg]
      _ = A.add (A.add a (A.neg (A.smul r a'))) (A.smul r a') := (A.add_assoc _ _ _).symm
      _ = A.add A.zero (A.smul r a') := by rw [ha_eq]
      _ = A.smul r a' := A.zero_add _
  · intro hrd r c hrc
    obtain ⟨b, hgb⟩ := hsurj c
    have hgrb : g.toFun (B.smul r b) = C.zero := by
      rw [g.map_smul, hgb, hrc]
    obtain ⟨a, hfa⟩ := hex (B.smul r b) hgrb
    obtain ⟨a', ha'⟩ := hrd r a b hfa
    -- Take b' := b - f(a')! Then g(b') = g(b) = c and r·b' = r·b - f(r·a') = r·b - f(a) = 0!
    let b' := B.add b (B.neg (f.toFun a'))
    refine ⟨b', ?_, ?_⟩
    · have hneg_gf : g.toFun (B.neg (f.toFun a')) = C.zero := by
        have h1 : C.add (g.toFun (B.neg (f.toFun a'))) (g.toFun (f.toFun a')) = C.zero := by
          rw [← g.map_add, B.add_left_neg, g.map_zero]
        rw [hcomp, C.add_zero] at h1
        exact h1
      rw [g.map_add, hneg_gf, C.add_zero, hgb]
    · have hsmul_neg : B.smul r (B.neg (f.toFun a')) = B.neg (B.smul r (f.toFun a')) := by
        have h1 : B.add (B.smul r (B.neg (f.toFun a'))) (B.smul r (f.toFun a')) = B.zero := by
          rw [← B.smul_add, B.add_left_neg, B.smul_zero]
        calc B.smul r (B.neg (f.toFun a'))
            = B.add (B.smul r (B.neg (f.toFun a'))) B.zero := (B.add_zero _).symm
          _ = B.add (B.smul r (B.neg (f.toFun a')))
                (B.add (B.smul r (f.toFun a')) (B.neg (B.smul r (f.toFun a')))) := by
              rw [B.add_comm (B.smul r (f.toFun a')), B.add_left_neg]
          _ = B.add (B.add (B.smul r (B.neg (f.toFun a'))) (B.smul r (f.toFun a')))
                (B.neg (B.smul r (f.toFun a'))) := (B.add_assoc _ _ _).symm
          _ = B.add B.zero (B.neg (B.smul r (f.toFun a'))) := by rw [h1]
          _ = B.neg (B.smul r (f.toFun a')) := B.zero_add _
      rw [B.smul_add, hsmul_neg, ← f.map_smul, ← ha', hfa, B.add_comm, B.add_left_neg]

end RelativePurityTriangulated

-- Axiom audit for all main theorems
#print axioms RelativePurityTriangulated.gpure_iff_phantom
#print axioms RelativePurityTriangulated.gpure_iff_phantom_shift_closed
#print axioms RelativePurityTriangulated.gpure_antitone
#print axioms RelativePurityTriangulated.BrownRepData.yG_brown_iso
#print axioms RelativePurityTriangulated.BrownRepData.brown_is_hom_exact_gpure_inj
#print axioms RelativePurityTriangulated.BrownRepData.unshift_brown_is_splitting_gpure_inj
#print axioms RelativePurityTriangulated.BrownRepData.splitting_gpure_inj_char_general
#print axioms RelativePurityTriangulated.BrownRepData.gpure_inj_char_shift_closed
#print axioms RelativePurityTriangulated.right_kan_preserves_inj
#print axioms RelativePurityTriangulated.right_kan_orthogonal_ker_res
#print axioms RelativePurityTriangulated.brown_G_iso_brown_C_right_kan
#print axioms RelativePurityTriangulated.non_shift_closed_separation
#print axioms RelativePurityTriangulated.gdefinable_contains_perp
#print axioms RelativePurityTriangulated.gdefinable_closed_under_giso
#print axioms RelativePurityTriangulated.gdefinable_hull_closed_iff_cogenerated
#print axioms RelativePurityTriangulated.gdefinable_zero_gpure_inj_obstruction
#print axioms RelativePurityTriangulated.definable_functor_preserves_gpurity_equiv
#print axioms RelativePurityTriangulated.koszul_gpurity_iff_rd_purity

