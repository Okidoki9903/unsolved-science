/-!
# Resolution of Problem 5.1 (Michael Kinyon, NCS 2018)

Reference:
  Jonathan Leech & João Pita Costa (eds.),
  "Open problems from NCS 2018",
  The Art of Discrete and Applied Mathematics (ADAM) 2 (2019), #P2.09, Section 5.1, p. 5.
  DOI: 10.26493/2590-9770.1332.594

Problem 5.1 (Michael Kinyon) asks to generalize the order-theoretic characterization
of left normal bands in terms of `(X, ⪯, ≤)` (natural preorder and natural partial order)
to **left regular bands**, specifically asking: "What property should replace (*)?"

## Main Results Formalized Here (Pure Standalone Lean 4, `Init`-only)

1. **Kinyon's Left Normal Band Equivalence (Both Directions):**
   - `lnb_to_orderLNB`, `orderLNB_to_lnb`, `roundtrip_alg_order_alg`, `roundtrip_order_alg_order`:
     Exact bijective correspondence between algebraic left normal bands and order-theoretic
     left normal bands `(X, ⪯, ≤)` satisfying property `(*)` and existence of infima.

2. **Sharp Boundary of Kinyon's Infimum Uniqueness (`lrb_unique_infima_iff_leftNormal`):**
   - For every algebraic left regular band `(X, *)` with its natural preorder `⪯` and
     natural partial order `≤`, `a * b` is always an infimum of `(a, b)`.
   - Uniqueness of infima for all ordered pairs `(a, b)` holds **if and only if**
     property `(*)` holds **if and only if** `(X, *)` is a **left normal band**.
   - Explicit 3-element witness (`lrb3_non_unique_infimum`, minimal possible size since
     every 2-element LRB is left normal, proved in `lrb_fin2_leftNormal`).

3. **Strong Impossibility Beyond Infima (No `(⪯, ≤)`-Characterization Exists):**
   - **Size 4 (`lrb4_distinct_same_orders`, `no_order_reconstruction_lrb`):**
     Two distinct left regular band operations `op4A ≠ op4B` on `Fin 4` share the exact same
     natural preorder `⪯` and natural partial order `≤`. Hence NO rule whatsoever can
     reconstruct a left regular band operation from `(X, ⪯, ≤)`.
   - **Size 5 (`lrb5_noniso_same_orders`, `no_order_isomorphism_class_characterization`):**
     Two **non-isomorphic** left regular bands `(Fin 5, op5A) ≇ (Fin 5, op5B)` share the
     exact same natural preorder `⪯` and natural partial order `≤`. Hence `(X, ⪯, ≤)` does
     not even determine a left regular band up to isomorphism.

Therefore, **no** property on `(X, ⪯, ≤)` can replace `(*)` to yield an order-theoretic
characterization of left regular bands in terms of their natural preorder and natural
partial order alone.
-/

namespace NCS2018_Problem5_1

/-! ## Part I: Algebraic and Order-Theoretic Definitions -/

/-- An algebraic left regular band `(α, op)`: associative, idempotent, and `x * y * x = x * y`. -/
structure LeftRegularBand (α : Type) where
  op : α → α → α
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  idem : ∀ x, op x x = x
  leftReg : ∀ x y, op (op x y) x = op x y

/-- An algebraic left normal band `(α, op)`: associative, idempotent, and `x * y * z = x * z * y`. -/
structure LeftNormalBand (α : Type) where
  op : α → α → α
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  idem : ∀ x, op x x = x
  leftNorm : ∀ x y z, op (op x y) z = op (op x z) y

/-- Every left normal band is a left regular band. -/
def LeftNormalBand.toLRB {α : Type} (B : LeftNormalBand α) : LeftRegularBand α where
  op := B.op
  assoc := B.assoc
  idem := B.idem
  leftReg := fun x y => by
    calc B.op (B.op x y) x = B.op (B.op x x) y := B.leftNorm x y x
    _ = B.op x y := by rw [B.idem]

/-- Natural preorder of a band: `x ⪯ y ↔ x * y * x = x`. -/
def natPre {α : Type} (op : α → α → α) (x y : α) : Prop :=
  op (op x y) x = x

/-- Natural partial order of a band: `x ≤ y ↔ x * y = x ∧ y * x = x`. -/
def natLe {α : Type} (op : α → α → α) (x y : α) : Prop :=
  op x y = x ∧ op y x = x

/-- In a left regular band, `x ⪯ y ↔ x * y = x`. -/
theorem natPre_iff_lrb {α : Type} (B : LeftRegularBand α) (x y : α) :
    natPre B.op x y ↔ B.op x y = x := by
  unfold natPre
  rw [B.leftReg x y]

/-- In a left regular band, `x ≤ y ↔ y * x = x`. -/
theorem natLe_iff_lrb {α : Type} (B : LeftRegularBand α) (x y : α) :
    natLe B.op x y ↔ B.op y x = x := by
  unfold natLe
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨?_, h⟩
    calc B.op x y = B.op (B.op y x) y := by rw [h]
    _ = B.op y x := B.leftReg y x
    _ = x := h

/-- The equivalence relation `L` associated to a preorder `pre`. -/
def LRel {α : Type} (pre : α → α → Prop) (x y : α) : Prop :=
  pre x y ∧ pre y x

/-- Kinyon's property `(*)`: `x L y ∧ x ≤ z ∧ y ≤ z → x = y`. -/
def PropStar {α : Type} (pre le : α → α → Prop) : Prop :=
  ∀ x y z, LRel pre x y → le x z → le y z → x = y

/-- Kinyon's lower bound of an ordered pair `(a, b)`: `c ≤ a ∧ c ⪯ b`. -/
def IsLowerBound {α : Type} (pre le : α → α → Prop) (a b c : α) : Prop :=
  le c a ∧ pre c b

/-- Kinyon's infimum of an ordered pair `(a, b)`:
    (i) `c` is a lower bound of `(a, b)`, and
    (ii) `∀ x, x ⪯ a → x ⪯ b → x ⪯ c`. -/
def IsInfimum {α : Type} (pre le : α → α → Prop) (a b c : α) : Prop :=
  IsLowerBound pre le a b c ∧ ∀ x, pre x a → pre x b → pre x c

/-- Kinyon's order-theoretic left normal band `(α, pre, le)`. -/
structure OrderLNB (α : Type) where
  pre : α → α → Prop
  le : α → α → Prop
  pre_refl : ∀ x, pre x x
  pre_trans : ∀ x y z, pre x y → pre y z → pre x z
  le_refl : ∀ x, le x x
  le_antisymm : ∀ x y, le x y → le y x → x = y
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_refines_pre : ∀ x y, le x y → pre x y
  propStar : PropStar pre le
  has_inf : ∀ a b, ∃ c, IsInfimum pre le a b c

/-! ## Part II: Basic Properties of LRBs and Kinyon's LNB Equivalence -/

theorem lrb_natPre_refl {α : Type} (B : LeftRegularBand α) (x : α) :
    natPre B.op x x := by
  rw [natPre_iff_lrb]; exact B.idem x

theorem lrb_natPre_trans {α : Type} (B : LeftRegularBand α) {x y z : α}
    (hxy : natPre B.op x y) (hyz : natPre B.op y z) : natPre B.op x z := by
  rw [natPre_iff_lrb] at hxy hyz ⊢
  calc B.op x z = B.op (B.op x y) z := by rw [hxy]
  _ = B.op x (B.op y z) := B.assoc x y z
  _ = B.op x y := by rw [hyz]
  _ = x := hxy

theorem lrb_natLe_refl {α : Type} (B : LeftRegularBand α) (x : α) :
    natLe B.op x x := by
  rw [natLe_iff_lrb]; exact B.idem x

theorem lrb_natLe_antisymm {α : Type} (B : LeftRegularBand α) {x y : α}
    (hxy : natLe B.op x y) (hyx : natLe B.op y x) : x = y := by
  calc x = B.op x y := hxy.1.symm
  _ = y := hyx.2

theorem lrb_natLe_trans {α : Type} (B : LeftRegularBand α) {x y z : α}
    (hxy : natLe B.op x y) (hyz : natLe B.op y z) : natLe B.op x z := by
  rw [natLe_iff_lrb] at hxy hyz ⊢
  calc B.op z x = B.op z (B.op y x) := by rw [hxy]
  _ = B.op (B.op z y) x := (B.assoc z y x).symm
  _ = B.op y x := by rw [hyz]
  _ = x := hxy

theorem lrb_natLe_refines_natPre {α : Type} (B : LeftRegularBand α) {x y : α}
    (h : natLe B.op x y) : natPre B.op x y := by
  rw [natPre_iff_lrb]; exact h.1

/-- In EVERY left regular band, `a * b` is an infimum of `(a, b)` in Kinyon's sense. -/
theorem lrb_op_isInfimum {α : Type} (B : LeftRegularBand α) (a b : α) :
    IsInfimum (natPre B.op) (natLe B.op) a b (B.op a b) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [natLe_iff_lrb]
    calc B.op a (B.op a b) = B.op (B.op a a) b := (B.assoc a a b).symm
    _ = B.op a b := by rw [B.idem]
  · rw [natPre_iff_lrb]
    calc B.op (B.op a b) b = B.op a (B.op b b) := B.assoc a b b
    _ = B.op a b := by rw [B.idem]
  · intro x hxa hxb
    rw [natPre_iff_lrb] at hxa hxb ⊢
    calc B.op x (B.op a b) = B.op (B.op x a) b := (B.assoc x a b).symm
    _ = B.op x b := by rw [hxa]
    _ = x := hxb

/-- Forward direction of Kinyon's theorem: every algebraic LNB induces an `OrderLNB`. -/
def lnb_to_orderLNB {α : Type} (B : LeftNormalBand α) : OrderLNB α where
  pre := natPre B.op
  le := natLe B.op
  pre_refl := lrb_natPre_refl B.toLRB
  pre_trans := fun _ _ _ => lrb_natPre_trans B.toLRB
  le_refl := lrb_natLe_refl B.toLRB
  le_antisymm := fun _ _ => lrb_natLe_antisymm B.toLRB
  le_trans := fun _ _ _ => lrb_natLe_trans B.toLRB
  le_refines_pre := fun _ _ => lrb_natLe_refines_natPre B.toLRB
  propStar := by
    intro x y z hL hxz hyz
    have hxy : B.op x y = x := (natPre_iff_lrb B.toLRB x y).mp hL.1
    have hyx : B.op y x = y := (natPre_iff_lrb B.toLRB y x).mp hL.2
    have hzx : B.op z x = x := (natLe_iff_lrb B.toLRB x z).mp hxz
    have hzy : B.op z y = y := (natLe_iff_lrb B.toLRB y z).mp hyz
    calc x = B.op z x := hzx.symm
    _ = B.op z (B.op x y) := by rw [hxy]
    _ = B.op (B.op z x) y := (B.assoc z x y).symm
    _ = B.op (B.op z y) x := B.leftNorm z x y
    _ = B.op y x := by rw [hzy]
    _ = y := hyx
  has_inf := fun a b => ⟨B.op a b, lrb_op_isInfimum B.toLRB a b⟩

/-- In any `OrderLNB`, infima are unique. -/
theorem orderLNB_inf_unique {α : Type} (O : OrderLNB α) {a b c₁ c₂ : α}
    (h₁ : IsInfimum O.pre O.le a b c₁) (h₂ : IsInfimum O.pre O.le a b c₂) :
    c₁ = c₂ := by
  have hL : LRel O.pre c₁ c₂ :=
    ⟨h₂.2 c₁ (O.le_refines_pre _ _ h₁.1.1) h₁.1.2,
     h₁.2 c₂ (O.le_refines_pre _ _ h₂.1.1) h₂.1.2⟩
  exact O.propStar c₁ c₂ a hL h₁.1.1 h₂.1.1

/-- Backward direction of Kinyon's theorem: every `OrderLNB` induces an algebraic LNB. -/
noncomputable def orderLNB_to_lnb {α : Type} (O : OrderLNB α) : LeftNormalBand α :=
  let op : α → α → α := fun a b => Classical.choose (O.has_inf a b)
  have hop : ∀ a b, IsInfimum O.pre O.le a b (op a b) :=
    fun a b => Classical.choose_spec (O.has_inf a b)
  { op := op
    idem := fun a => by
      have ha : IsInfimum O.pre O.le a a a :=
        ⟨⟨O.le_refl a, O.pre_refl a⟩, fun _ hxa _ => hxa⟩
      exact orderLNB_inf_unique O (hop a a) ha
    assoc := fun a b c => by
      let u := op (op a b) c
      let v := op a (op b c)
      have hu_ab : O.le u (op a b) := (hop (op a b) c).1.1
      have hab_a : O.le (op a b) a := (hop a b).1.1
      have hu_a : O.le u a := O.le_trans u (op a b) a hu_ab hab_a
      have hv_a : O.le v a := (hop a (op b c)).1.1
      have hu_pre_ab : O.pre u (op a b) := O.le_refines_pre _ _ hu_ab
      have hu_pre_a : O.pre u a := O.le_refines_pre _ _ hu_a
      have hu_pre_b : O.pre u b := O.pre_trans _ _ _ hu_pre_ab (hop a b).1.2
      have hu_pre_c : O.pre u c := (hop (op a b) c).1.2
      have hu_pre_bc : O.pre u (op b c) := (hop b c).2 u hu_pre_b hu_pre_c
      have huv : O.pre u v := (hop a (op b c)).2 u hu_pre_a hu_pre_bc
      have hv_pre_a : O.pre v a := O.le_refines_pre _ _ hv_a
      have hv_pre_bc : O.pre v (op b c) := (hop a (op b c)).1.2
      have hv_pre_b : O.pre v b :=
        O.pre_trans _ _ _ hv_pre_bc (O.le_refines_pre _ _ (hop b c).1.1)
      have hv_pre_c : O.pre v c := O.pre_trans _ _ _ hv_pre_bc (hop b c).1.2
      have hv_pre_ab : O.pre v (op a b) := (hop a b).2 v hv_pre_a hv_pre_b
      have hvu : O.pre v u := (hop (op a b) c).2 v hv_pre_ab hv_pre_c
      exact O.propStar u v a ⟨huv, hvu⟩ hu_a hv_a
    leftNorm := fun a b c => by
      let u := op (op a b) c
      let w := op (op a c) b
      have hu_ab : O.le u (op a b) := (hop (op a b) c).1.1
      have hu_a : O.le u a := O.le_trans u (op a b) a hu_ab (hop a b).1.1
      have hw_ac : O.le w (op a c) := (hop (op a c) b).1.1
      have hw_a : O.le w a := O.le_trans w (op a c) a hw_ac (hop a c).1.1
      have hu_pre_a : O.pre u a := O.le_refines_pre _ _ hu_a
      have hu_pre_b : O.pre u b := O.pre_trans _ _ _ (O.le_refines_pre _ _ hu_ab) (hop a b).1.2
      have hu_pre_c : O.pre u c := (hop (op a b) c).1.2
      have huw : O.pre u w := (hop (op a c) b).2 u ((hop a c).2 u hu_pre_a hu_pre_c) hu_pre_b
      have hw_pre_a : O.pre w a := O.le_refines_pre _ _ hw_a
      have hw_pre_c : O.pre w c := O.pre_trans _ _ _ (O.le_refines_pre _ _ hw_ac) (hop a c).1.2
      have hw_pre_b : O.pre w b := (hop (op a c) b).1.2
      have hwu : O.pre w u := (hop (op a b) c).2 w ((hop a b).2 w hw_pre_a hw_pre_b) hw_pre_c
      exact O.propStar u w a ⟨huw, hwu⟩ hu_a hw_a }

/-- Round-trip 1: `OrderLNB → LeftNormalBand → OrderLNB` recovers the exact same `(pre, le)`. -/
theorem roundtrip_order_alg_order {α : Type} (O : OrderLNB α) :
    (∀ x y, natPre (orderLNB_to_lnb O).op x y ↔ O.pre x y) ∧
    (∀ x y, natLe (orderLNB_to_lnb O).op x y ↔ O.le x y) := by
  let B := orderLNB_to_lnb O
  have hop : ∀ a b, IsInfimum O.pre O.le a b (B.op a b) :=
    fun a b => Classical.choose_spec (O.has_inf a b)
  constructor
  · intro x y
    change natPre B.toLRB.op x y ↔ O.pre x y
    rw [natPre_iff_lrb B.toLRB]
    constructor
    · intro h
      rw [← h]
      exact (hop x y).1.2
    · intro h
      have hx : IsInfimum O.pre O.le x y x :=
        ⟨⟨O.le_refl x, h⟩, fun _ hzx _ => hzx⟩
      exact orderLNB_inf_unique O (hop x y) hx
  · intro x y
    change natLe B.toLRB.op x y ↔ O.le x y
    rw [natLe_iff_lrb B.toLRB]
    constructor
    · intro h
      rw [← h]
      exact (hop y x).1.1
    · intro h
      have hx : IsInfimum O.pre O.le y x x :=
        ⟨⟨h, O.pre_refl x⟩, fun _ _ hzx => hzx⟩
      exact orderLNB_inf_unique O (hop y x) hx

/-- Round-trip 2: `LeftNormalBand → OrderLNB → LeftNormalBand` recovers the exact same operation. -/
theorem roundtrip_alg_order_alg {α : Type} (B : LeftNormalBand α) :
    ∀ a b, (orderLNB_to_lnb (lnb_to_orderLNB B)).op a b = B.op a b := by
  intro a b
  let O := lnb_to_orderLNB B
  have h1 : IsInfimum O.pre O.le a b ((orderLNB_to_lnb O).op a b) :=
    Classical.choose_spec (O.has_inf a b)
  have h2 : IsInfimum O.pre O.le a b (B.op a b) :=
    lrb_op_isInfimum B.toLRB a b
  exact orderLNB_inf_unique O h1 h2

/-! ## Part III: Sharp Boundary of Kinyon's Infimum Uniqueness -/

/-- In any left regular band, uniqueness of Kinyon infima is equivalent to property `(*)`. -/
theorem lrb_unique_infima_iff_propStar {α : Type} (B : LeftRegularBand α) :
    (∀ a b c₁ c₂, IsInfimum (natPre B.op) (natLe B.op) a b c₁ →
                  IsInfimum (natPre B.op) (natLe B.op) a b c₂ → c₁ = c₂)
    ↔ PropStar (natPre B.op) (natLe B.op) := by
  constructor
  · intro huniq x y z hL hxz hyz
    have hx : IsInfimum (natPre B.op) (natLe B.op) z x x :=
      ⟨⟨hxz, lrb_natPre_refl B x⟩, fun _ _ hwx => hwx⟩
    have hy : IsInfimum (natPre B.op) (natLe B.op) z x y :=
      ⟨⟨hyz, hL.2⟩, fun _ _ hwx => lrb_natPre_trans B hwx hL.1⟩
    exact huniq z x x y hx hy
  · intro hstar a b c₁ c₂ h₁ h₂
    have hL : LRel (natPre B.op) c₁ c₂ :=
      ⟨h₂.2 c₁ (lrb_natLe_refines_natPre B h₁.1.1) h₁.1.2,
       h₁.2 c₂ (lrb_natLe_refines_natPre B h₂.1.1) h₂.1.2⟩
    exact hstar c₁ c₂ a hL h₁.1.1 h₂.1.1

/-- In any left regular band, property `(*)` holds iff the band is left normal. -/
theorem lrb_propStar_iff_leftNormal {α : Type} (B : LeftRegularBand α) :
    PropStar (natPre B.op) (natLe B.op) ↔
    ∀ a b c, B.op (B.op a b) c = B.op (B.op a c) b := by
  constructor
  · intro hstar a b c
    let x := B.op (B.op a b) c
    let y := B.op (B.op a c) b
    have hxa : natLe B.op x a := by
      rw [natLe_iff_lrb]
      calc B.op a (B.op (B.op a b) c)
          = B.op (B.op a (B.op a b)) c := (B.assoc a (B.op a b) c).symm
      _ = B.op (B.op (B.op a a) b) c := by rw [← B.assoc a a b]
      _ = B.op (B.op a b) c := by rw [B.idem]
    have hya : natLe B.op y a := by
      rw [natLe_iff_lrb]
      calc B.op a (B.op (B.op a c) b)
          = B.op (B.op a (B.op a c)) b := (B.assoc a (B.op a c) b).symm
      _ = B.op (B.op (B.op a a) c) b := by rw [← B.assoc a a c]
      _ = B.op (B.op a c) b := by rw [B.idem]
    have hxy : natPre B.op x y := by
      rw [natPre_iff_lrb]
      calc B.op (B.op (B.op a b) c) (B.op (B.op a c) b)
          = B.op (B.op (B.op (B.op a b) c) (B.op a c)) b := (B.assoc _ _ _).symm
      _ = B.op (B.op (B.op (B.op (B.op a b) c) a) c) b := by rw [← B.assoc _ a c]
      _ = B.op (B.op (B.op (B.op a (B.op b c)) a) c) b := by rw [B.assoc a b c]
      _ = B.op (B.op (B.op a (B.op b c)) c) b := by rw [B.leftReg a (B.op b c)]
      _ = B.op (B.op (B.op (B.op a b) c) c) b := by rw [← B.assoc a b c]
      _ = B.op (B.op (B.op a b) (B.op c c)) b := by rw [B.assoc (B.op a b) c c]
      _ = B.op (B.op (B.op a b) c) b := by rw [B.idem c]
      _ = B.op a (B.op (B.op b c) b) := by rw [B.assoc a b c, B.assoc a (B.op b c) b]
      _ = B.op a (B.op b c) := by rw [B.leftReg b c]
      _ = B.op (B.op a b) c := (B.assoc a b c).symm
    have hyx : natPre B.op y x := by
      rw [natPre_iff_lrb]
      calc B.op (B.op (B.op a c) b) (B.op (B.op a b) c)
          = B.op (B.op (B.op (B.op a c) b) (B.op a b)) c := (B.assoc _ _ _).symm
      _ = B.op (B.op (B.op (B.op (B.op a c) b) a) b) c := by rw [← B.assoc _ a b]
      _ = B.op (B.op (B.op (B.op a (B.op c b)) a) b) c := by rw [B.assoc a c b]
      _ = B.op (B.op (B.op a (B.op c b)) b) c := by rw [B.leftReg a (B.op c b)]
      _ = B.op (B.op (B.op (B.op a c) b) b) c := by rw [← B.assoc a c b]
      _ = B.op (B.op (B.op a c) (B.op b b)) c := by rw [B.assoc (B.op a c) b b]
      _ = B.op (B.op (B.op a c) b) c := by rw [B.idem b]
      _ = B.op a (B.op (B.op c b) c) := by rw [B.assoc a c b, B.assoc a (B.op c b) c]
      _ = B.op a (B.op c b) := by rw [B.leftReg c b]
      _ = B.op (B.op a c) b := (B.assoc a c b).symm
    exact hstar x y a ⟨hxy, hyx⟩ hxa hya
  · intro hln
    let N : LeftNormalBand α :=
      { op := B.op, assoc := B.assoc, idem := B.idem, leftNorm := hln }
    exact (lnb_to_orderLNB N).propStar

/-- **Main Theorem 1 (Sharp Boundary of Infimum Uniqueness):**
    In any left regular band `(α, *)`, every ordered pair `(a, b)` has a unique infimum
    in Kinyon's sense **if and only if** `(α, *)` is a **left normal band**. -/
theorem lrb_unique_infima_iff_leftNormal {α : Type} (B : LeftRegularBand α) :
    (∀ a b c₁ c₂, IsInfimum (natPre B.op) (natLe B.op) a b c₁ →
                  IsInfimum (natPre B.op) (natLe B.op) a b c₂ → c₁ = c₂)
    ↔ ∀ a b c, B.op (B.op a b) c = B.op (B.op a c) b :=
  (lrb_unique_infima_iff_propStar B).trans (lrb_propStar_iff_leftNormal B)

/-- Every 2-element left regular band is left normal (so size 3 is minimal for non-LNB). -/
theorem lrb_fin2_leftNormal (B : LeftRegularBand (Fin 2)) :
    ∀ a b c : Fin 2, B.op (B.op a b) c = B.op (B.op a c) b := by
  intro a b c
  have hcase : a = b ∨ a = c ∨ b = c := by
    match a, b, c with
    | ⟨0, _⟩, ⟨0, _⟩, _ => exact Or.inl rfl
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inr rfl)
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact Or.inr (Or.inr rfl)
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨1, _⟩, ⟨1, _⟩, _ => exact Or.inl rfl
  rcases hcase with rfl | rfl | rfl
  · rw [B.idem, B.leftReg]
  · rw [B.leftReg, B.idem]
  · rfl

/-- Explicit 3-element non-left-normal LRB: `0` is an identity adjoined to a 2-element left zero band `{1, 2}`. -/
def op3 (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => y
  | _ => x

def lrb3 : LeftRegularBand (Fin 3) where
  op := op3
  assoc := by decide
  idem := by decide
  leftReg := by decide

/-- On `Fin 3`, the pair `(0, 1)` has two distinct Kinyon infima `1` and `2`. -/
theorem lrb3_non_unique_infimum :
    IsInfimum (natPre lrb3.op) (natLe lrb3.op) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ∧
    IsInfimum (natPre lrb3.op) (natLe lrb3.op) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ∧
    (⟨1, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := by
  refine ⟨?_, ?_, by decide⟩
  · exact lrb_op_isInfimum lrb3 ⟨0, by omega⟩ ⟨1, by omega⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [natLe_iff_lrb]; rfl
    · rw [natPre_iff_lrb]; rfl
    · intro x _ hxb
      rw [natPre_iff_lrb] at hxb ⊢
      match x with
      | ⟨0, _⟩ => exact absurd (congrArg Fin.val hxb) (by intro h; cases h)
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl

/-! ## Part IV: Strong Impossibility Beyond Infima — Size 4 (Distinct Operations, Same Orders) -/

/-- First 4-element LRB: `0 * 3 = 1`, `0 * 1 = 1`, `0 * 2 = 2`, `{1, 2, 3}` left zeros. -/
def op4A (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by omega⟩
  | 0, 1 => ⟨1, by omega⟩
  | 0, 2 => ⟨2, by omega⟩
  | 0, 3 => ⟨1, by omega⟩
  | _, _ => x

/-- Second 4-element LRB: `0 * 3 = 2`, `0 * 1 = 1`, `0 * 2 = 2`, `{1, 2, 3}` left zeros. -/
def op4B (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by omega⟩
  | 0, 1 => ⟨1, by omega⟩
  | 0, 2 => ⟨2, by omega⟩
  | 0, 3 => ⟨2, by omega⟩
  | _, _ => x

def lrb4A : LeftRegularBand (Fin 4) where
  op := op4A
  assoc := by decide
  idem := by decide
  leftReg := by decide

def lrb4B : LeftRegularBand (Fin 4) where
  op := op4B
  assoc := by decide
  idem := by decide
  leftReg := by decide

/-- **Main Theorem 2 (Size 4 Counterexample — Distinct LRB Operations with Identical `(⪯, ≤)`):**
    `lrb4A` and `lrb4B` are two distinct left regular bands on `Fin 4` whose natural preorders
    and natural partial orders are identical. -/
theorem lrb4_distinct_same_orders :
    lrb4A.op ≠ lrb4B.op ∧
    (∀ x y, natPre lrb4A.op x y ↔ natPre lrb4B.op x y) ∧
    (∀ x y, natLe lrb4A.op x y ↔ natLe lrb4B.op x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h03 : lrb4A.op ⟨0, by omega⟩ ⟨3, by omega⟩ = lrb4B.op ⟨0, by omega⟩ ⟨3, by omega⟩ :=
      congrFun (congrFun h ⟨0, by omega⟩) ⟨3, by omega⟩
    exact absurd (congrArg Fin.val h03) (by decide)
  · intro x y
    rw [natPre_iff_lrb lrb4A, natPre_iff_lrb lrb4B]
    revert x y; decide
  · intro x y
    rw [natLe_iff_lrb lrb4A, natLe_iff_lrb lrb4B]
    revert x y; decide

/-- **Corollary (No Order-Theoretic Reconstruction of LRB Multiplication):**
    No map `Φ` taking `(pre, le)` to a binary operation on `Fin 4` can recover the
    multiplication of every `LeftRegularBand (Fin 4)` from its `(natPre, natLe)`. -/
theorem no_order_reconstruction_lrb :
    ¬ ∃ Φ : (Fin 4 → Fin 4 → Prop) → (Fin 4 → Fin 4 → Prop) → (Fin 4 → Fin 4 → Fin 4),
        ∀ B : LeftRegularBand (Fin 4), Φ (natPre B.op) (natLe B.op) = B.op := by
  rintro ⟨Φ, hΦ⟩
  have ⟨hneq, hpre, hle⟩ := lrb4_distinct_same_orders
  have hpre_eq : natPre lrb4A.op = natPre lrb4B.op :=
    funext fun x => funext fun y => propext (hpre x y)
  have hle_eq : natLe lrb4A.op = natLe lrb4B.op :=
    funext fun x => funext fun y => propext (hle x y)
  have heq : lrb4A.op = lrb4B.op := by
    rw [← hΦ lrb4A, ← hΦ lrb4B, hpre_eq, hle_eq]
  exact hneq heq

/-! ## Part V: Strong Impossibility — Size 5 (Non-Isomorphic LRBs, Identical Orders) -/

/-- First 5-element LRB: `0 * 3 = 1` and `0 * 4 = 1` (fiber of `0 * _` over `1` has size 3). -/
def op5A (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by omega⟩
  | 0, 1 => ⟨1, by omega⟩
  | 0, 2 => ⟨2, by omega⟩
  | 0, 3 => ⟨1, by omega⟩
  | 0, 4 => ⟨1, by omega⟩
  | _, _ => x

/-- Second 5-element LRB: `0 * 3 = 1` and `0 * 4 = 2` (every fiber of `0 * _` has size ≤ 2). -/
def op5B (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by omega⟩
  | 0, 1 => ⟨1, by omega⟩
  | 0, 2 => ⟨2, by omega⟩
  | 0, 3 => ⟨1, by omega⟩
  | 0, 4 => ⟨2, by omega⟩
  | _, _ => x

def lrb5A : LeftRegularBand (Fin 5) where
  op := op5A
  assoc := by decide
  idem := by decide
  leftReg := by decide

def lrb5B : LeftRegularBand (Fin 5) where
  op := op5B
  assoc := by decide
  idem := by decide
  leftReg := by decide

/-- Semigroup isomorphism between two left regular bands. -/
def IsBandIso {α β : Type} (A : LeftRegularBand α) (B : LeftRegularBand β) : Prop :=
  ∃ f : α → β, (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y) ∧
    ∀ x y, f (A.op x y) = B.op (f x) (f y)

/-- In `lrb5B`, `0` is the unique non-left-zero element. -/
private theorem op5B_non_left_zero_eq_zero (z : Fin 5)
    (h : ∃ w : Fin 5, op5B z w ≠ z) : z = ⟨0, by omega⟩ := by
  rcases h with ⟨w, hw⟩
  revert z w hw
  decide

/-- In `lrb5B`, no three pairwise distinct elements can all have the same image under `op5B 0`. -/
private theorem op5B_fiber_le_two (a b c : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : op5B ⟨0, by omega⟩ a = op5B ⟨0, by omega⟩ b)
    (h2 : op5B ⟨0, by omega⟩ a = op5B ⟨0, by omega⟩ c) : False := by
  revert a b c hab hac hbc h1 h2
  decide

/-- **Main Theorem 3 (Size 5 Counterexample — Non-Isomorphic LRBs with Identical `(⪯, ≤)`):**
    `lrb5A` and `lrb5B` are **non-isomorphic** left regular bands on `Fin 5` that induce the
    **exact same** natural preorder `⪯` and natural partial order `≤`. -/
theorem lrb5_noniso_same_orders :
    ¬ IsBandIso lrb5A lrb5B ∧
    (∀ x y, natPre lrb5A.op x y ↔ natPre lrb5B.op x y) ∧
    (∀ x y, natLe lrb5A.op x y ↔ natLe lrb5B.op x y) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hinj, _, hhom⟩
    -- Step 1: `f 0 = 0` because `0` is the unique non-left-zero in both `lrb5A` and `lrb5B`.
    have hf0 : f ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      apply op5B_non_left_zero_eq_zero (f ⟨0, by omega⟩)
      refine ⟨f ⟨1, by omega⟩, ?_⟩
      change lrb5B.op (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) ≠ f ⟨0, by omega⟩
      rw [← hhom ⟨0, by omega⟩ ⟨1, by omega⟩]
      intro heq
      have h01 : lrb5A.op ⟨0, by omega⟩ ⟨1, by omega⟩ = ⟨0, by omega⟩ := hinj _ _ heq
      exact absurd (congrArg Fin.val h01) (by intro h; cases h)
    -- Step 2: `f 1, f 3, f 4` are three pairwise distinct elements in the same fiber of `op5B 0`.
    have h13 : f ⟨1, by omega⟩ ≠ f ⟨3, by omega⟩ :=
      fun h => absurd (congrArg Fin.val (hinj _ _ h)) (by intro h; cases h)
    have h14 : f ⟨1, by omega⟩ ≠ f ⟨4, by omega⟩ :=
      fun h => absurd (congrArg Fin.val (hinj _ _ h)) (by intro h; cases h)
    have h34 : f ⟨3, by omega⟩ ≠ f ⟨4, by omega⟩ :=
      fun h => absurd (congrArg Fin.val (hinj _ _ h)) (by intro h; cases h)
    have heq13 : op5B ⟨0, by omega⟩ (f ⟨1, by omega⟩) = op5B ⟨0, by omega⟩ (f ⟨3, by omega⟩) := by
      change lrb5B.op ⟨0, by omega⟩ (f ⟨1, by omega⟩) = lrb5B.op ⟨0, by omega⟩ (f ⟨3, by omega⟩)
      rw [← hf0, ← hhom ⟨0, by omega⟩ ⟨1, by omega⟩, ← hhom ⟨0, by omega⟩ ⟨3, by omega⟩]
      rfl
    have heq14 : op5B ⟨0, by omega⟩ (f ⟨1, by omega⟩) = op5B ⟨0, by omega⟩ (f ⟨4, by omega⟩) := by
      change lrb5B.op ⟨0, by omega⟩ (f ⟨1, by omega⟩) = lrb5B.op ⟨0, by omega⟩ (f ⟨4, by omega⟩)
      rw [← hf0, ← hhom ⟨0, by omega⟩ ⟨1, by omega⟩, ← hhom ⟨0, by omega⟩ ⟨4, by omega⟩]
      rfl
    exact op5B_fiber_le_two (f ⟨1, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩)
      h13 h14 h34 heq13 heq14
  · intro x y
    rw [natPre_iff_lrb lrb5A, natPre_iff_lrb lrb5B]
    revert x y; decide
  · intro x y
    rw [natLe_iff_lrb lrb5A, natLe_iff_lrb lrb5B]
    revert x y; decide

/-- **Corollary (Order-Theoretic Impossibility Even Up to Isomorphism):**
    There exist two non-isomorphic finite left regular bands on the same underlying set
    whose natural preorders and natural partial orders are identical. -/
theorem no_order_isomorphism_class_characterization :
    ∃ (n : Nat) (A B : LeftRegularBand (Fin n)),
      (∀ x y, natPre A.op x y ↔ natPre B.op x y) ∧
      (∀ x y, natLe A.op x y ↔ natLe B.op x y) ∧
      ¬ IsBandIso A B :=
  ⟨5, lrb5A, lrb5B, lrb5_noniso_same_orders.2.1, lrb5_noniso_same_orders.2.2,
   lrb5_noniso_same_orders.1⟩

end NCS2018_Problem5_1

#print axioms NCS2018_Problem5_1.lnb_to_orderLNB
#print axioms NCS2018_Problem5_1.orderLNB_to_lnb
#print axioms NCS2018_Problem5_1.roundtrip_order_alg_order
#print axioms NCS2018_Problem5_1.roundtrip_alg_order_alg
#print axioms NCS2018_Problem5_1.lrb_unique_infima_iff_leftNormal
#print axioms NCS2018_Problem5_1.lrb_fin2_leftNormal
#print axioms NCS2018_Problem5_1.lrb3_non_unique_infimum
#print axioms NCS2018_Problem5_1.lrb4_distinct_same_orders
#print axioms NCS2018_Problem5_1.no_order_reconstruction_lrb
#print axioms NCS2018_Problem5_1.lrb5_noniso_same_orders
#print axioms NCS2018_Problem5_1.no_order_isomorphism_class_characterization
