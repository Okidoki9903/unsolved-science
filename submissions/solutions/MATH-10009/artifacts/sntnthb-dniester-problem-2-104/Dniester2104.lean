/-!
# Negative Resolution of Dniester Notebook Problem 2.104 (A. A. Tuganbaev)

Problem 2.104 (Dniester Notebook, 4th ed., 1993):
  "Can every right Noetherian ring with a distributive lattice of right ideals
   be decomposed as a direct sum of a right Artinian ring and a semiprime ring?"

Answer: NO.

Construction:
  Let P = F_2[t_0, t_1, t_2, ...] be the multivariate polynomial ring in countably many
  indeterminates over F_2, and let K = Frac(P) be its field of fractions.
  Let V = { a / b in K : a = 0 or val_0(a) >= val_0(b) } be the t_0-adic discrete
  valuation ring inside K, with:
    * rho : V -> K the natural inclusion (an injective ring homomorphism),
    * pi  : V -> K the residue homomorphism setting t_0 = 0 and shifting t_{i+1} |-> t_i
            (a surjective ring homomorphism).
  Define R = V x K as the twisted trivial extension with multiplication
      (f, a) * (g, b) = (f * g, rho(f) * b + a * pi(g)).
  Every right ideal of R is one of:
      0  <  N = {0} x K  <  ...  <  t_0^2 V x K  <  t_0 V x K  <  V x K = R.
  Hence:
    1. R is a right chain ring, so its lattice of right ideals is distributive.
    2. R is right Noetherian (the right ideals have order type 1 + 1 + omega*).
    3. R is not right Artinian (t_0^n V x K is a strictly descending infinite chain).
    4. R is not semiprime (N is a nonzero two-sided ideal with N^2 = 0).
    5. R is directly indecomposable, so it cannot decompose as a direct sum of
       a right Artinian ring and a semiprime ring (either internally or externally).
-/

namespace Dniester2104

-- ============================================================================
-- Section 1: Abstract Ring Theory and Problem 2.104 Definitions
-- ============================================================================

structure ARing (α : Type u) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

theorem ARing.add_right_neg {α : Type u} (R : ARing α) (a : α) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm]; exact R.add_left_neg a

theorem ARing.zero_mul {α : Type u} (R : ARing α) (a : α) :
    R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.mul R.zero a := by
    rw [← R.right_distrib, R.zero_add]
  have h2 := congrArg (R.add (R.neg (R.mul R.zero a))) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2

theorem ARing.mul_zero {α : Type u} (R : ARing α) (a : α) :
    R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2

structure RightIdeal {α : Type u} (R : ARing α) where
  mem : α → Prop
  zero_mem : mem R.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (R.add a b)
  neg_mem : ∀ {a}, mem a → mem (R.neg a)
  mul_right_mem : ∀ {a}, mem a → ∀ r, mem (R.mul a r)

theorem RightIdeal.ext {α : Type u} {R : ARing α} {I J : RightIdeal R}
    (h : ∀ x, I.mem x ↔ J.mem x) : I = J := by
  cases I; cases J
  simp only [RightIdeal.mk.injEq]
  funext x
  exact propext (h x)

def RightIdeal.sub {α : Type u} {R : ARing α} (I J : RightIdeal R) : Prop :=
  ∀ x, I.mem x → J.mem x

def RightIdeal.inter {α : Type u} {R : ARing α} (I J : RightIdeal R) : RightIdeal R where
  mem x := I.mem x ∧ J.mem x
  zero_mem := ⟨I.zero_mem, J.zero_mem⟩
  add_mem ha hb := ⟨I.add_mem ha.1 hb.1, J.add_mem ha.2 hb.2⟩
  neg_mem ha := ⟨I.neg_mem ha.1, J.neg_mem ha.2⟩
  mul_right_mem ha r := ⟨I.mul_right_mem ha.1 r, J.mul_right_mem ha.2 r⟩

def RightIdeal.sup {α : Type u} {R : ARing α} (I J : RightIdeal R) : RightIdeal R where
  mem x := ∃ a b, I.mem a ∧ J.mem b ∧ x = R.add a b
  zero_mem := ⟨R.zero, R.zero, I.zero_mem, J.zero_mem, (R.zero_add R.zero).symm⟩
  add_mem := by
    rintro x y ⟨a1, b1, ha1, hb1, rfl⟩ ⟨a2, b2, ha2, hb2, rfl⟩
    refine ⟨R.add a1 a2, R.add b1 b2, I.add_mem ha1 ha2, J.add_mem hb1 hb2, ?_⟩
    rw [R.add_assoc, ← R.add_assoc b1 a2 b2, R.add_comm b1 a2, R.add_assoc a2 b1 b2, ← R.add_assoc]
  neg_mem := by
    rintro x ⟨a, b, ha, hb, rfl⟩
    refine ⟨R.neg a, R.neg b, I.neg_mem ha, J.neg_mem hb, ?_⟩
    have hsum : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) = R.zero := by
      rw [R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b), R.add_comm b (R.neg a),
          R.add_assoc (R.neg a) b (R.neg b), R.add_right_neg, R.add_zero, R.add_right_neg]
    have h2 := congrArg (R.add (R.neg (R.add a b))) hsum
    rw [← R.add_assoc, R.add_left_neg, R.zero_add, R.add_zero] at h2
    exact h2.symm
  mul_right_mem := by
    rintro x ⟨a, b, ha, hb, rfl⟩ r
    exact ⟨R.mul a r, R.mul b r, I.mul_right_mem ha r, J.mul_right_mem hb r, R.right_distrib a b r⟩

structure TwoSidedIdeal {α : Type u} (R : ARing α) extends RightIdeal R where
  mul_left_mem : ∀ r {a}, mem a → mem (R.mul r a)

def IsRightChain {α : Type u} (R : ARing α) : Prop :=
  ∀ I J : RightIdeal R, I.sub J ∨ J.sub I

def IsRightDistributive {α : Type u} (R : ARing α) : Prop :=
  (∀ A B C : RightIdeal R, A.inter (B.sup C) = (A.inter B).sup (A.inter C)) ∧
  (∀ A B C : RightIdeal R, A.sup (B.inter C) = (A.sup B).inter (A.sup C))

theorem RightIdeal.sup_eq_right {α : Type u} {R : ARing α} {I J : RightIdeal R}
    (h : I.sub J) : I.sup J = J := by
  apply RightIdeal.ext; intro x; constructor
  · rintro ⟨a, b, ha, hb, rfl⟩; exact J.add_mem (h a ha) hb
  · intro hx; exact ⟨R.zero, x, I.zero_mem, hx, (R.zero_add x).symm⟩

theorem RightIdeal.sup_eq_left {α : Type u} {R : ARing α} {I J : RightIdeal R}
    (h : J.sub I) : I.sup J = I := by
  apply RightIdeal.ext; intro x; constructor
  · rintro ⟨a, b, ha, hb, rfl⟩; exact I.add_mem ha (h b hb)
  · intro hx; exact ⟨x, R.zero, hx, J.zero_mem, (R.add_zero x).symm⟩

theorem RightIdeal.inter_eq_left {α : Type u} {R : ARing α} {I J : RightIdeal R}
    (h : I.sub J) : I.inter J = I := by
  apply RightIdeal.ext; intro x; constructor
  · exact fun hx => hx.1
  · exact fun hx => ⟨hx, h x hx⟩

theorem RightIdeal.inter_eq_right {α : Type u} {R : ARing α} {I J : RightIdeal R}
    (h : J.sub I) : I.inter J = J := by
  apply RightIdeal.ext; intro x; constructor
  · exact fun hx => hx.2
  · exact fun hx => ⟨h x hx, hx⟩

theorem IsRightChain.isRightDistributive {α : Type u} {R : ARing α}
    (hchain : IsRightChain R) : IsRightDistributive R := by
  constructor
  · intro A B C
    rcases hchain B C with hBC | hCB
    · rw [RightIdeal.sup_eq_right hBC]
      have hAB_AC : (A.inter B).sub (A.inter C) := fun x hx => ⟨hx.1, hBC x hx.2⟩
      rw [RightIdeal.sup_eq_right hAB_AC]
    · rw [RightIdeal.sup_eq_left hCB]
      have hAC_AB : (A.inter C).sub (A.inter B) := fun x hx => ⟨hx.1, hCB x hx.2⟩
      rw [RightIdeal.sup_eq_left hAC_AB]
  · intro A B C
    rcases hchain B C with hBC | hCB
    · rw [RightIdeal.inter_eq_left hBC]
      have hAB_AC : (A.sup B).sub (A.sup C) := by
        rintro x ⟨a, b, ha, hb, rfl⟩; exact ⟨a, b, ha, hBC b hb, rfl⟩
      rw [RightIdeal.inter_eq_left hAB_AC]
    · rw [RightIdeal.inter_eq_right hCB]
      have hAC_AB : (A.sup C).sub (A.sup B) := by
        rintro x ⟨a, c, ha, hc, rfl⟩; exact ⟨a, c, ha, hCB c hc, rfl⟩
      rw [RightIdeal.inter_eq_right hAC_AB]

def IsRightNoetherian {α : Type u} (R : ARing α) : Prop :=
  ∀ f : Nat → RightIdeal R, (∀ n, (f n).sub (f (n + 1))) →
    ∃ N, ∀ n, N ≤ n → f n = f N

def IsRightArtinian {α : Type u} (R : ARing α) : Prop :=
  ∀ f : Nat → RightIdeal R, (∀ n, (f (n + 1)).sub (f n)) →
    ∃ N, ∀ n, N ≤ n → f n = f N

def IsSemiprime {α : Type u} (R : ARing α) : Prop :=
  ∀ I : TwoSidedIdeal R, (∀ x y, I.mem x → I.mem y → R.mul x y = R.zero) →
    ∀ x, I.mem x → x = R.zero

def IsSemiprimeElem {α : Type u} (R : ARing α) : Prop :=
  ∀ a : α, (∀ r : α, R.mul (R.mul a r) a = R.zero) → a = R.zero

def ARing.prod {α : Type u} {β : Type v} (R1 : ARing α) (R2 : ARing β) : ARing (α × β) where
  zero := (R1.zero, R2.zero)
  one := (R1.one, R2.one)
  add x y := (R1.add x.1 y.1, R2.add x.2 y.2)
  neg x := (R1.neg x.1, R2.neg x.2)
  mul x y := (R1.mul x.1 y.1, R2.mul x.2 y.2)
  add_assoc _ _ _ := Prod.ext (R1.add_assoc _ _ _) (R2.add_assoc _ _ _)
  zero_add _ := Prod.ext (R1.zero_add _) (R2.zero_add _)
  add_zero _ := Prod.ext (R1.add_zero _) (R2.add_zero _)
  add_left_neg _ := Prod.ext (R1.add_left_neg _) (R2.add_left_neg _)
  add_comm _ _ := Prod.ext (R1.add_comm _ _) (R2.add_comm _ _)
  mul_assoc _ _ _ := Prod.ext (R1.mul_assoc _ _ _) (R2.mul_assoc _ _ _)
  one_mul _ := Prod.ext (R1.one_mul _) (R2.one_mul _)
  mul_one _ := Prod.ext (R1.mul_one _) (R2.mul_one _)
  left_distrib _ _ _ := Prod.ext (R1.left_distrib _ _ _) (R2.left_distrib _ _ _)
  right_distrib _ _ _ := Prod.ext (R1.right_distrib _ _ _) (R2.right_distrib _ _ _)

structure RingIso {α : Type u} {β : Type v} (R1 : ARing α) (R2 : ARing β) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_zero : toFun R1.zero = R2.zero
  map_one : toFun R1.one = R2.one
  map_add : ∀ a b, toFun (R1.add a b) = R2.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R1.mul a b) = R2.mul (toFun a) (toFun b)

theorem RingIso.map_neg {α : Type u} {β : Type v} {R1 : ARing α} {R2 : ARing β}
    (φ : RingIso R1 R2) (a : α) : φ.toFun (R1.neg a) = R2.neg (φ.toFun a) := by
  have h : R2.add (φ.toFun (R1.neg a)) (φ.toFun a) = R2.zero := by
    rw [← φ.map_add, R1.add_left_neg, φ.map_zero]
  have h2 := congrArg (fun z => R2.add z (R2.neg (φ.toFun a))) h
  rw [R2.add_assoc, R2.add_right_neg, R2.add_zero, R2.zero_add] at h2
  exact h2

def RingIso.symm {α : Type u} {β : Type v} {R1 : ARing α} {R2 : ARing β}
    (φ : RingIso R1 R2) : RingIso R2 R1 where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_zero := by rw [← φ.map_zero, φ.left_inv]
  map_one := by rw [← φ.map_one, φ.left_inv]
  map_add a b := by
    have h : φ.toFun (φ.invFun (R2.add a b)) = φ.toFun (R1.add (φ.invFun a) (φ.invFun b)) := by
      rw [φ.right_inv, φ.map_add, φ.right_inv, φ.right_inv]
    have h2 := congrArg φ.invFun h
    rw [φ.left_inv, φ.left_inv] at h2
    exact h2
  map_mul a b := by
    have h : φ.toFun (φ.invFun (R2.mul a b)) = φ.toFun (R1.mul (φ.invFun a) (φ.invFun b)) := by
      rw [φ.right_inv, φ.map_mul, φ.right_inv, φ.right_inv]
    have h2 := congrArg φ.invFun h
    rw [φ.left_inv, φ.left_inv] at h2
    exact h2

/-- External direct-sum decomposition of a ring R into a right Artinian ring and a semiprime ring. -/
def DecomposableAsArtinianAndSemiprime {α : Type u} (R : ARing α) : Prop :=
  ∃ (β γ : Type u) (R1 : ARing β) (R2 : ARing γ),
    Nonempty (RingIso R (ARing.prod R1 R2)) ∧ IsRightArtinian R1 ∧ IsSemiprime R2

/-- Internal direct-sum decomposition of R into two-sided ideals A (right Artinian) and B (semiprime). -/
def InternalDirectSumDecomp {α : Type u} (R : ARing α) : Prop :=
  ∃ A B : TwoSidedIdeal R,
    (∀ x, A.mem x → B.mem x → x = R.zero) ∧
    (∀ x, ∃ a b, A.mem a ∧ B.mem b ∧ x = R.add a b) ∧
    (∀ f : Nat → RightIdeal R, (∀ n, (f n).sub A.toRightIdeal) →
      (∀ n, (f (n + 1)).sub (f n)) → ∃ N, ∀ n, N ≤ n → f n = f N) ∧
    (∀ I : TwoSidedIdeal R, I.toRightIdeal.sub B.toRightIdeal →
      (∀ x y, I.mem x → I.mem y → R.mul x y = R.zero) → ∀ x, I.mem x → x = R.zero)

/-- A right chain ring that is neither right Artinian nor semiprime cannot decompose
    externally as a direct product of a right Artinian ring and a semiprime ring. -/
theorem not_decomposable_of_chain {α : Type u} {R : ARing α}
    (hchain : IsRightChain R) (hnotArt : ¬ IsRightArtinian R) (hnotSemi : ¬ IsSemiprime R) :
    ¬ DecomposableAsArtinianAndSemiprime R := by
  rintro ⟨β, γ, R1, R2, ⟨φ⟩, hArt1, hSemi2⟩
  let A : RightIdeal R := {
    mem := fun x => (φ.toFun x).2 = R2.zero
    zero_mem := by rw [φ.map_zero]; rfl
    add_mem := fun ha hb => by rw [φ.map_add]; dsimp [ARing.prod]; rw [ha, hb, R2.zero_add]
    neg_mem := fun ha => by
      rw [φ.map_neg]; dsimp [ARing.prod]; rw [ha]
      have h := R2.add_left_neg R2.zero; rw [R2.add_zero] at h; exact h
    mul_right_mem := fun ha r => by
      rw [φ.map_mul]; dsimp [ARing.prod]; rw [ha, R2.zero_mul]
  }
  let B : RightIdeal R := {
    mem := fun x => (φ.toFun x).1 = R1.zero
    zero_mem := by rw [φ.map_zero]; rfl
    add_mem := fun ha hb => by rw [φ.map_add]; dsimp [ARing.prod]; rw [ha, hb, R1.zero_add]
    neg_mem := fun ha => by
      rw [φ.map_neg]; dsimp [ARing.prod]; rw [ha]
      have h := R1.add_left_neg R1.zero; rw [R1.add_zero] at h; exact h
    mul_right_mem := fun ha r => by
      rw [φ.map_mul]; dsimp [ARing.prod]; rw [ha, R1.zero_mul]
  }
  rcases hchain A B with hAB | hBA
  · -- A ⊆ B implies every element with second coord 0 is 0, so x ↦ (φ x).2 is an iso R ≃ R2
    have hA0 : ∀ x, (φ.toFun x).2 = R2.zero → x = R.zero := by
      intro x hx
      have h1 : (φ.toFun x).1 = R1.zero := hAB x hx
      have hpair : φ.toFun x = (ARing.prod R1 R2).zero := Prod.ext h1 hx
      rw [← φ.map_zero] at hpair
      have h3 := congrArg φ.invFun hpair
      rw [φ.left_inv, φ.left_inv] at h3
      exact h3
    apply hnotSemi
    intro I hI2 x hx
    let I2 : TwoSidedIdeal R2 := {
      mem := fun y => I.mem (φ.invFun (R1.zero, y))
      zero_mem := by
        have hz : φ.invFun (R1.zero, R2.zero) = R.zero := φ.symm.map_zero
        rw [hz]; exact I.zero_mem
      add_mem := fun {y1 y2} hy1 hy2 => by
        have hsum : φ.invFun (R1.zero, R2.add y1 y2) =
            R.add (φ.invFun (R1.zero, y1)) (φ.invFun (R1.zero, y2)) := by
          have := φ.symm.map_add (R1.zero, y1) (R1.zero, y2)
          dsimp [ARing.prod, RingIso.symm] at this
          rw [R1.zero_add] at this
          exact this
        rw [hsum]; exact I.add_mem hy1 hy2
      neg_mem := fun {y} hy => by
        have hneg : φ.invFun (R1.zero, R2.neg y) = R.neg (φ.invFun (R1.zero, y)) := by
          have := φ.symm.map_neg (R1.zero, y)
          dsimp [ARing.prod, RingIso.symm] at this
          have hz1 : R1.neg R1.zero = R1.zero := by
            have h := R1.add_left_neg R1.zero; rw [R1.add_zero] at h; exact h
          rw [hz1] at this
          exact this
        rw [hneg]; exact I.neg_mem hy
      mul_right_mem := fun {y} hy r2 => by
        have hmul : φ.invFun (R1.zero, R2.mul y r2) =
            R.mul (φ.invFun (R1.zero, y)) (φ.invFun (R1.zero, r2)) := by
          have := φ.symm.map_mul (R1.zero, y) (R1.zero, r2)
          dsimp [ARing.prod, RingIso.symm] at this
          rw [R1.zero_mul] at this
          exact this
        rw [hmul]; exact I.mul_right_mem hy _
      mul_left_mem := fun r2 {y} hy => by
        have hmul : φ.invFun (R1.zero, R2.mul r2 y) =
            R.mul (φ.invFun (R1.zero, r2)) (φ.invFun (R1.zero, y)) := by
          have := φ.symm.map_mul (R1.zero, r2) (R1.zero, y)
          dsimp [ARing.prod, RingIso.symm] at this
          rw [R1.zero_mul] at this
          exact this
        rw [hmul]; exact I.mul_left_mem _ hy
    }
    have hI2_sq : ∀ y1 y2, I2.mem y1 → I2.mem y2 → R2.mul y1 y2 = R2.zero := by
      intro y1 y2 hy1 hy2
      have hm := hI2 _ _ hy1 hy2
      have hm2 := congrArg (fun z => (φ.toFun z).2) hm
      rw [φ.map_mul, φ.map_zero, φ.right_inv, φ.right_inv] at hm2
      exact hm2
    have hzero2 : (φ.toFun x).2 = R2.zero := by
      apply hSemi2 I2 hI2_sq (φ.toFun x).2
      -- show φ.invFun (R1.zero, (φ.toFun x).2) = x
      have hdiff : (φ.toFun (R.add x (R.neg (φ.invFun (R1.zero, (φ.toFun x).2))))).2 = R2.zero := by
        rw [φ.map_add, φ.map_neg]
        dsimp [ARing.prod]
        rw [φ.right_inv]
        exact R2.add_right_neg _
      have heq0 := hA0 _ hdiff
      have hxeq : x = φ.invFun (R1.zero, (φ.toFun x).2) := by
        have h := congrArg (fun z => R.add z (φ.invFun (R1.zero, (φ.toFun x).2))) heq0
        rw [R.add_assoc, R.add_left_neg, R.add_zero, R.zero_add] at h
        exact h
      dsimp [I2]
      rw [← hxeq]; exact hx
    exact hA0 x hzero2
  · -- B ⊆ A implies every element with first coord 0 is 0, so R ≃ R1 is right Artinian
    have hB0 : ∀ x, (φ.toFun x).1 = R1.zero → x = R.zero := by
      intro x hx
      have h2 : (φ.toFun x).2 = R2.zero := hBA x hx
      have hpair : φ.toFun x = (ARing.prod R1 R2).zero := Prod.ext hx h2
      rw [← φ.map_zero] at hpair
      have h3 := congrArg φ.invFun hpair
      rw [φ.left_inv, φ.left_inv] at h3
      exact h3
    apply hnotArt
    intro f hf
    let g : Nat → RightIdeal R1 := fun n => {
      mem := fun y => (f n).mem (φ.invFun (y, R2.zero))
      zero_mem := by
        have hz : φ.invFun (R1.zero, R2.zero) = R.zero := φ.symm.map_zero
        rw [hz]; exact (f n).zero_mem
      add_mem := fun {y1 y2} hy1 hy2 => by
        have hsum : φ.invFun (R1.add y1 y2, R2.zero) =
            R.add (φ.invFun (y1, R2.zero)) (φ.invFun (y2, R2.zero)) := by
          have := φ.symm.map_add (y1, R2.zero) (y2, R2.zero)
          dsimp [ARing.prod, RingIso.symm] at this
          rw [R2.zero_add] at this
          exact this
        rw [hsum]; exact (f n).add_mem hy1 hy2
      neg_mem := fun {y} hy => by
        have hneg : φ.invFun (R1.neg y, R2.zero) = R.neg (φ.invFun (y, R2.zero)) := by
          have := φ.symm.map_neg (y, R2.zero)
          dsimp [ARing.prod, RingIso.symm] at this
          have hz2 : R2.neg R2.zero = R2.zero := by
            have h := R2.add_left_neg R2.zero; rw [R2.add_zero] at h; exact h
          rw [hz2] at this
          exact this
        rw [hneg]; exact (f n).neg_mem hy
      mul_right_mem := fun {y} hy r1 => by
        have hmul : φ.invFun (R1.mul y r1, R2.zero) =
            R.mul (φ.invFun (y, R2.zero)) (φ.invFun (r1, R2.zero)) := by
          have := φ.symm.map_mul (y, R2.zero) (r1, R2.zero)
          dsimp [ARing.prod, RingIso.symm] at this
          rw [R2.zero_mul] at this
          exact this
        rw [hmul]; exact (f n).mul_right_mem hy _
    }
    have hg : ∀ n, (g (n + 1)).sub (g n) := fun n y hy => hf n _ hy
    rcases hArt1 g hg with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hgn : g n = g N := hN n hn
    apply RightIdeal.ext; intro x
    have hxeq : x = φ.invFun ((φ.toFun x).1, R2.zero) := by
      have hdiff : (φ.toFun (R.add x (R.neg (φ.invFun ((φ.toFun x).1, R2.zero))))).1 = R1.zero := by
        rw [φ.map_add, φ.map_neg]
        dsimp [ARing.prod]
        rw [φ.right_inv]
        exact R1.add_right_neg _
      have heq0 := hB0 _ hdiff
      have h := congrArg (fun z => R.add z (φ.invFun ((φ.toFun x).1, R2.zero))) heq0
      rw [R.add_assoc, R.add_left_neg, R.add_zero, R.zero_add] at h
      exact h
    rw [hxeq]
    have hm : (g n).mem (φ.toFun x).1 ↔ (g N).mem (φ.toFun x).1 := by rw [hgn]
    exact hm

theorem not_internal_decomposable_of_chain {α : Type u} {R : ARing α}
    (hchain : IsRightChain R) (hnotArt : ¬ IsRightArtinian R) (hnotSemi : ¬ IsSemiprime R) :
    ¬ InternalDirectSumDecomp R := by
  rintro ⟨A, B, hAB0, hABsum, hArtA, hSemiB⟩
  rcases hchain A.toRightIdeal B.toRightIdeal with hAB | hBA
  · have hA0 : ∀ x, A.mem x → x = R.zero := fun x hx => hAB0 x hx (hAB x hx)
    have hBall : ∀ x, B.mem x := by
      intro x; rcases hABsum x with ⟨a, b, ha, hb, rfl⟩
      rw [hA0 a ha, R.zero_add]; exact hb
    apply hnotSemi
    intro I hI2 x hx
    exact hSemiB I (fun y _ => hBall y) hI2 x hx
  · have hB0 : ∀ x, B.mem x → x = R.zero := fun x hx => hAB0 x (hBA x hx) hx
    have hAall : ∀ x, A.mem x := by
      intro x; rcases hABsum x with ⟨a, b, ha, hb, rfl⟩
      rw [hB0 b hb, R.add_zero]; exact ha
    apply hnotArt
    intro f hf
    exact hArtA f (fun n x _ => hAall x) hf

-- ============================================================================
-- Section 2: Canonical Monomials Mon = N^(N)
-- ============================================================================

def IsCanonical : List Nat → Prop
  | [] => True
  | [0] => False
  | [_ + 1] => True
  | _ :: b :: t => IsCanonical (b :: t)

theorem isCanonical_cons_of_ne_nil {a : Nat} {l : List Nat} (hne : l ≠ [])
    (hc : IsCanonical l) : IsCanonical (a :: l) := by
  cases l with
  | nil => contradiction
  | cons b t => simpa [IsCanonical] using hc

theorem isCanonical_tail {a : Nat} {l : List Nat} (hc : IsCanonical (a :: l)) :
    IsCanonical l := by
  cases l with
  | nil => trivial
  | cons b t => simpa [IsCanonical] using hc

theorem isCanonical_getD_last {l : List Nat} (hc : IsCanonical l) (hne : l ≠ []) :
    l.getD (l.length - 1) 0 ≠ 0 := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      cases a with
      | zero => exact False.elim hc
      | succ k => simp [List.getD]
    | cons b u =>
      have hne' : b :: u ≠ [] := List.cons_ne_nil b u
      have hsub := ih (isCanonical_tail hc) hne'
      simp only [List.length_cons, Nat.add_sub_cancel] at hsub ⊢
      simp only [List.getD, List.getElem?_cons_succ]
      exact hsub

theorem isCanonical_eq_of_getD {l1 l2 : List Nat} (h1 : IsCanonical l1) (h2 : IsCanonical l2)
    (hget : ∀ i, l1.getD i 0 = l2.getD i 0) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b t =>
      exfalso
      have hlast := isCanonical_getD_last h2 (List.cons_ne_nil b t)
      have h0 := hget ((b :: t).length - 1)
      have hnil : ([] : List Nat).getD ((b :: t).length - 1) 0 = 0 := rfl
      rw [hnil] at h0
      exact hlast h0.symm
  | cons a s ih =>
    cases l2 with
    | nil =>
      exfalso
      have hlast := isCanonical_getD_last h1 (List.cons_ne_nil a s)
      have h0 := hget ((a :: s).length - 1)
      have hnil : ([] : List Nat).getD ((a :: s).length - 1) 0 = 0 := rfl
      rw [hnil] at h0
      exact hlast h0
    | cons b t =>
      have hab : a = b := by
        have h0 := hget 0
        simpa [List.getD] using h0
      subst hab
      congr 1
      apply ih (isCanonical_tail h1) (isCanonical_tail h2)
      intro i
      have hi := hget (i + 1)
      simpa [List.getD] using hi

def zipAdd : List Nat → List Nat → List Nat
  | [], l => l
  | l, [] => l
  | a :: s, b :: t => (a + b) :: zipAdd s t

theorem zipAdd_getD (l1 l2 : List Nat) (i : Nat) :
    (zipAdd l1 l2).getD i 0 = l1.getD i 0 + l2.getD i 0 := by
  induction l1 generalizing l2 i with
  | nil => simp [zipAdd, List.getD]
  | cons a s ih =>
    cases l2 with
    | nil => simp [zipAdd, List.getD]
    | cons b t =>
      cases i with
      | zero => simp [zipAdd, List.getD]
      | succ k =>
        simp only [zipAdd, List.getD, List.getElem?_cons_succ]
        exact ih t k

theorem zipAdd_canonical {l1 l2 : List Nat} (h1 : IsCanonical l1) (h2 : IsCanonical l2) :
    IsCanonical (zipAdd l1 l2) := by
  induction l1 generalizing l2 with
  | nil => exact h2
  | cons a s ih =>
    cases l2 with
    | nil => exact h1
    | cons b t =>
      dsimp [zipAdd]
      cases s with
      | nil =>
        cases t with
        | nil =>
          cases a with
          | zero => exact False.elim h1
          | succ k =>
            have : (k + 1) + b = (k + b) + 1 := by omega
            rw [this]; trivial
        | cons c u =>
          dsimp [zipAdd]
          exact isCanonical_cons_of_ne_nil (List.cons_ne_nil c u) (isCanonical_tail h2)
      | cons c u =>
        cases t with
        | nil =>
          dsimp [zipAdd]
          exact isCanonical_cons_of_ne_nil (List.cons_ne_nil c u) (isCanonical_tail h1)
        | cons d v =>
          have htail := ih (isCanonical_tail h1) (isCanonical_tail h2)
          have hne : zipAdd (c :: u) (d :: v) ≠ [] := by simp [zipAdd]
          exact isCanonical_cons_of_ne_nil hne htail

structure Mon where
  exps : List Nat
  wf : IsCanonical exps

theorem Mon.ext {m1 m2 : Mon} (h : ∀ i, m1.exps.getD i 0 = m2.exps.getD i 0) : m1 = m2 := by
  cases m1; cases m2
  simp only [Mon.mk.injEq]
  exact isCanonical_eq_of_getD ‹_› ‹_› h

def Mon.one : Mon := ⟨[], trivial⟩

def Mon.mul (m1 m2 : Mon) : Mon :=
  ⟨zipAdd m1.exps m2.exps, zipAdd_canonical m1.wf m2.wf⟩

theorem Mon.mul_getD (m1 m2 : Mon) (i : Nat) :
    (Mon.mul m1 m2).exps.getD i 0 = m1.exps.getD i 0 + m2.exps.getD i 0 :=
  zipAdd_getD m1.exps m2.exps i

theorem Mon.one_mul (m : Mon) : Mon.mul Mon.one m = m := by
  apply Mon.ext; intro i; rw [Mon.mul_getD]; simp [Mon.one, List.getD]

theorem Mon.mul_one (m : Mon) : Mon.mul m Mon.one = m := by
  apply Mon.ext; intro i; rw [Mon.mul_getD]; simp [Mon.one, List.getD]

theorem Mon.mul_comm (m1 m2 : Mon) : Mon.mul m1 m2 = Mon.mul m2 m1 := by
  apply Mon.ext; intro i; rw [Mon.mul_getD, Mon.mul_getD]; exact Nat.add_comm _ _

theorem Mon.mul_assoc (m1 m2 m3 : Mon) :
    Mon.mul (Mon.mul m1 m2) m3 = Mon.mul m1 (Mon.mul m2 m3) := by
  apply Mon.ext; intro i; simp only [Mon.mul_getD]; exact Nat.add_assoc _ _ _

theorem Mon.mul_right_cancel {m1 m2 m3 : Mon} (h : Mon.mul m1 m3 = Mon.mul m2 m3) :
    m1 = m2 := by
  apply Mon.ext; intro i
  have hi := congrArg (fun m : Mon => m.exps.getD i 0) h
  simp only [Mon.mul_getD] at hi
  omega

/-- Strict reverse-lexicographic comparison: compare at highest index where exponents differ. -/
def cmpAt : Nat → List Nat → List Nat → Ordering
  | 0, _, _ => .eq
  | k + 1, l1, l2 =>
    match compare (l1.getD k 0) (l2.getD k 0) with
    | .eq => cmpAt k l1 l2
    | o => o

def Mon.cmp (m1 m2 : Mon) : Ordering :=
  cmpAt (max m1.exps.length m2.exps.length) m1.exps m2.exps

def Mon.lt (m1 m2 : Mon) : Prop := Mon.cmp m1 m2 = .lt

theorem getD_eq_zero_of_ge {l : List Nat} {i : Nat} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none h]

theorem cmpAt_eq_of_ge {l1 l2 : List Nat} {k1 k2 : Nat}
    (h1 : max l1.length l2.length ≤ k1) (h2 : max l1.length l2.length ≤ k2) :
    cmpAt k1 l1 l2 = cmpAt k2 l1 l2 := by
  suffices ∀ k, max l1.length l2.length ≤ k → cmpAt k l1 l2 = cmpAt (max l1.length l2.length) l1 l2 by
    rw [this k1 h1, this k2 h2]
  intro k hk
  induction k with
  | zero =>
    have : max l1.length l2.length = 0 := by omega
    rw [this]
  | succ m ih =>
    by_cases hle : max l1.length l2.length ≤ m
    · dsimp [cmpAt]
      have hm1 : l1.length ≤ m := by omega
      have hm2 : l2.length ≤ m := by omega
      rw [getD_eq_zero_of_ge hm1, getD_eq_zero_of_ge hm2]
      simp only [compare, compareOfLessAndEq, Nat.lt_irrefl, ↓reduceIte]
      exact ih hle
    · have heq : m + 1 = max l1.length l2.length := by omega
      rw [heq]

theorem cmpAt_eq_iff (k : Nat) (l1 l2 : List Nat) :
    cmpAt k l1 l2 = .eq ↔ ∀ i, i < k → l1.getD i 0 = l2.getD i 0 := by
  induction k with
  | zero => simp [cmpAt]
  | succ m ih =>
    dsimp [cmpAt]
    constructor
    · intro h i hi
      cases hc : compare (l1.getD m 0) (l2.getD m 0) with
      | lt => rw [hc] at h; cases h
      | gt => rw [hc] at h; cases h
      | eq =>
        rw [hc] at h
        have hm : l1.getD m 0 = l2.getD m 0 := by
          simp only [compare, compareOfLessAndEq] at hc
          split at hc
          · cases hc
          · split at hc
            · assumption
            · cases hc
        by_cases him : i = m
        · subst him; exact hm
        · exact (ih.mp h) i (by omega)
    · intro h
      have hm : l1.getD m 0 = l2.getD m 0 := h m (Nat.lt_succ_self m)
      rw [hm]
      simp only [compare, compareOfLessAndEq, Nat.lt_irrefl, ↓reduceIte]
      exact ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem cmpAt_lt_iff (k : Nat) (l1 l2 : List Nat) :
    cmpAt k l1 l2 = .lt ↔
      ∃ i, i < k ∧ l1.getD i 0 < l2.getD i 0 ∧ ∀ j, i < j → j < k → l1.getD j 0 = l2.getD j 0 := by
  induction k with
  | zero => simp [cmpAt]
  | succ m ih =>
    dsimp [cmpAt]
    cases hc : compare (l1.getD m 0) (l2.getD m 0) with
    | lt =>
      have hlt : l1.getD m 0 < l2.getD m 0 := by
        simp only [compare, compareOfLessAndEq] at hc
        split at hc
        · assumption
        · split at hc <;> cases hc
      constructor
      · intro _; exact ⟨m, Nat.lt_succ_self m, hlt, fun j hj1 hj2 => by omega⟩
      · intro _; rfl
    | gt =>
      have hgt : l2.getD m 0 < l1.getD m 0 := by
        simp only [compare, compareOfLessAndEq] at hc
        split at hc
        · cases hc
        · split at hc
          · cases hc
          · omega
      constructor
      · intro h; cases h
      · rintro ⟨i, hi, hilt, hhi⟩
        by_cases him : i = m
        · subst him; omega
        · have := hhi m (by omega) (Nat.lt_succ_self m); omega
    | eq =>
      have heq : l1.getD m 0 = l2.getD m 0 := by
        simp only [compare, compareOfLessAndEq] at hc
        split at hc
        · cases hc
        · split at hc
          · assumption
          · cases hc
      rw [ih]
      constructor
      · rintro ⟨i, hi, hilt, hhi⟩
        refine ⟨i, Nat.lt_succ_of_lt hi, hilt, fun j hj1 hj2 => ?_⟩
        by_cases hjm : j = m
        · subst hjm; exact heq
        · exact hhi j hj1 (by omega)
      · rintro ⟨i, hi, hilt, hhi⟩
        have him : i ≠ m := fun h => by subst h; omega
        exact ⟨i, by omega, hilt, fun j hj1 hj2 => hhi j hj1 (Nat.lt_succ_of_lt hj2)⟩

theorem nat_compare_lt {a b : Nat} (h : a < b) : compare a b = .lt := by
  simp only [compare, compareOfLessAndEq, h, ↓reduceIte]

theorem nat_compare_gt {a b : Nat} (h : b < a) : compare a b = .gt := by
  have h1 : ¬ (a < b) := by omega
  have h2 : ¬ (a = b) := by omega
  simp only [compare, compareOfLessAndEq, h1, h2, ↓reduceIte]

theorem cmpAt_gt_iff (k : Nat) (l1 l2 : List Nat) :
    cmpAt k l1 l2 = .gt ↔ cmpAt k l2 l1 = .lt := by
  induction k with
  | zero => simp [cmpAt]
  | succ m ih =>
    dsimp [cmpAt]
    have h1 : l1.getD m 0 < l2.getD m 0 ∨ l1.getD m 0 = l2.getD m 0 ∨ l2.getD m 0 < l1.getD m 0 := by omega
    rcases h1 with h | h | h
    · rw [nat_compare_lt h, nat_compare_gt h]; simp
    · rw [h]; simp [compare, compareOfLessAndEq, ih]
    · rw [nat_compare_gt h, nat_compare_lt h]; simp

theorem Mon.lt_iff (m1 m2 : Mon) :
    Mon.lt m1 m2 ↔
      ∃ i, m1.exps.getD i 0 < m2.exps.getD i 0 ∧ ∀ j, i < j → m1.exps.getD j 0 = m2.exps.getD j 0 := by
  unfold Mon.lt Mon.cmp
  rw [cmpAt_lt_iff]
  constructor
  · rintro ⟨i, _, hlt, hhi⟩
    refine ⟨i, hlt, fun j hj => ?_⟩
    by_cases hjm : j < max m1.exps.length m2.exps.length
    · exact hhi j hj hjm
    · rw [getD_eq_zero_of_ge (by omega), getD_eq_zero_of_ge (by omega)]
  · rintro ⟨i, hlt, hhi⟩
    have hi : i < max m1.exps.length m2.exps.length := by
      apply Classical.byContradiction
      intro hge
      rw [getD_eq_zero_of_ge (by omega), getD_eq_zero_of_ge (by omega)] at hlt
      omega
    exact ⟨i, hi, hlt, fun j hj _ => hhi j hj⟩

theorem Mon.cmp_eq_iff (m1 m2 : Mon) : Mon.cmp m1 m2 = .eq ↔ m1 = m2 := by
  unfold Mon.cmp
  rw [cmpAt_eq_iff]
  constructor
  · intro h
    apply Mon.ext; intro i
    by_cases hi : i < max m1.exps.length m2.exps.length
    · exact h i hi
    · rw [getD_eq_zero_of_ge (by omega), getD_eq_zero_of_ge (by omega)]
  · rintro rfl i _; rfl

theorem Mon.cmp_gt_iff (m1 m2 : Mon) : Mon.cmp m1 m2 = .gt ↔ Mon.lt m2 m1 := by
  unfold Mon.lt Mon.cmp
  rw [cmpAt_gt_iff, Nat.max_comm]

theorem Mon.lt_irrefl (m : Mon) : ¬ Mon.lt m m := by
  rw [Mon.lt_iff]; rintro ⟨i, hlt, _⟩; omega

theorem Mon.lt_trans {m1 m2 m3 : Mon} (h12 : Mon.lt m1 m2) (h23 : Mon.lt m2 m3) : Mon.lt m1 m3 := by
  rw [Mon.lt_iff] at h12 h23 ⊢
  rcases h12 with ⟨i1, hlt1, hhi1⟩
  rcases h23 with ⟨i2, hlt2, hhi2⟩
  by_cases h : i1 < i2
  · refine ⟨i2, ?_, fun j hj => ?_⟩
    · rw [hhi1 i2 h]; exact hlt2
    · rw [hhi1 j (by omega), hhi2 j hj]
  · by_cases h2 : i2 < i1
    · refine ⟨i1, ?_, fun j hj => ?_⟩
      · rw [← hhi2 i1 h2]; exact hlt1
      · rw [hhi1 j hj, hhi2 j (by omega)]
    · have heq : i1 = i2 := by omega
      subst heq
      exact ⟨i1, Nat.lt_trans hlt1 hlt2, fun j hj => by rw [hhi1 j hj, hhi2 j hj]⟩

theorem Mon.lt_asymm {m1 m2 : Mon} (h : Mon.lt m1 m2) : ¬ Mon.lt m2 m1 :=
  fun h2 => Mon.lt_irrefl m1 (Mon.lt_trans h h2)

theorem Mon.mul_lt_mul_right {m1 m2 : Mon} (h : Mon.lt m1 m2) (m : Mon) :
    Mon.lt (Mon.mul m1 m) (Mon.mul m2 m) := by
  rw [Mon.lt_iff] at h ⊢
  rcases h with ⟨i, hlt, hhi⟩
  refine ⟨i, ?_, fun j hj => ?_⟩
  · simp only [Mon.mul_getD]; omega
  · simp only [Mon.mul_getD, hhi j hj]

theorem Mon.mul_lt_mul_left (m : Mon) {m1 m2 : Mon} (h : Mon.lt m1 m2) :
    Mon.lt (Mon.mul m m1) (Mon.mul m m2) := by
  rw [Mon.mul_comm m m1, Mon.mul_comm m m2]
  exact Mon.mul_lt_mul_right h m

-- ============================================================================
-- Section 3: Polynomials Poly = F_2[t_0, t_1, t_2, ...]
-- ============================================================================

def StrictDesc : List Mon → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => Mon.lt b a ∧ StrictDesc (b :: t)

theorem strictDesc_tail {a : Mon} {l : List Mon} (h : StrictDesc (a :: l)) : StrictDesc l := by
  cases l with
  | nil => trivial
  | cons b t => exact h.2

theorem strictDesc_head_gt {a : Mon} {l : List Mon} (h : StrictDesc (a :: l)) :
    ∀ x ∈ l, Mon.lt x a := by
  induction l generalizing a with
  | nil => intro x hx; cases hx
  | cons b t ih =>
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hxt => exact Mon.lt_trans (ih h.2 x hxt) h.1

theorem strictDesc_cons_of_gt {a : Mon} {l : List Mon}
    (hgt : ∀ x ∈ l, Mon.lt x a) (hl : StrictDesc l) : StrictDesc (a :: l) := by
  cases l with
  | nil => trivial
  | cons b t => exact ⟨hgt b (List.Mem.head t), hl⟩

theorem strictDesc_eq_of_mem {l1 l2 : List Mon} (h1 : StrictDesc l1) (h2 : StrictDesc l2)
    (hmem : ∀ m, m ∈ l1 ↔ m ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b t =>
      exfalso
      have := (hmem b).mpr (List.Mem.head t)
      cases this
  | cons a s ih =>
    cases l2 with
    | nil =>
      exfalso
      have := (hmem a).mp (List.Mem.head s)
      cases this
    | cons b t =>
      have hab : a = b := by
        have ha2 := (hmem a).mp (List.Mem.head s)
        have hb1 := (hmem b).mpr (List.Mem.head t)
        cases ha2 with
        | head => rfl
        | tail _ hat =>
          cases hb1 with
          | head => rfl
          | tail _ hbs =>
            exact False.elim (Mon.lt_asymm (strictDesc_head_gt h2 a hat) (strictDesc_head_gt h1 b hbs))
      subst hab
      congr 1
      apply ih (strictDesc_tail h1) (strictDesc_tail h2)
      intro m
      constructor
      · intro hm
        have hlt : Mon.lt m a := strictDesc_head_gt h1 m hm
        have hm2 := (hmem m).mp (List.Mem.tail a hm)
        cases hm2 with
        | head => exact False.elim (Mon.lt_irrefl a hlt)
        | tail _ hmt => exact hmt
      · intro hm
        have hlt : Mon.lt m a := strictDesc_head_gt h2 m hm
        have hm1 := (hmem m).mpr (List.Mem.tail a hm)
        cases hm1 with
        | head => exact False.elim (Mon.lt_irrefl a hlt)
        | tail _ hms => exact hms

def mergeXor : List Mon → List Mon → List Mon
  | [], l => l
  | l, [] => l
  | a :: s, b :: t =>
    match Mon.cmp a b with
    | .gt => a :: mergeXor s (b :: t)
    | .lt => b :: mergeXor (a :: s) t
    | .eq => mergeXor s t

theorem mergeXor_mem_subset {l1 l2 : List Mon} {m : Mon}
    (hm : m ∈ mergeXor l1 l2) : m ∈ l1 ∨ m ∈ l2 := by
  induction l1 generalizing l2 with
  | nil => exact Or.inr (by simpa [mergeXor] using hm)
  | cons a s ih =>
    induction l2 with
    | nil => exact Or.inl (by simpa [mergeXor] using hm)
    | cons b t ih2 =>
      unfold mergeXor at hm
      cases hc : Mon.cmp a b with
      | gt =>
        rw [hc] at hm
        cases hm with
        | head => exact Or.inl (List.Mem.head s)
        | tail _ hrest =>
          rcases ih hrest with h1 | h2
          · exact Or.inl (List.Mem.tail a h1)
          · exact Or.inr h2
      | lt =>
        rw [hc] at hm
        cases hm with
        | head => exact Or.inr (List.Mem.head t)
        | tail _ hrest =>
          rcases ih2 hrest with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.Mem.tail b h2)
      | eq =>
        rw [hc] at hm
        rcases ih hm with h1 | h2
        · exact Or.inl (List.Mem.tail a h1)
        · exact Or.inr (List.Mem.tail b h2)

theorem mergeXor_strictDesc {l1 l2 : List Mon} (h1 : StrictDesc l1) (h2 : StrictDesc l2) :
    StrictDesc (mergeXor l1 l2) := by
  induction l1 generalizing l2 with
  | nil => simpa [mergeXor] using h2
  | cons a s ih =>
    induction l2 with
    | nil => simpa [mergeXor] using h1
    | cons b t ih2 =>
      unfold mergeXor
      cases hc : Mon.cmp a b with
      | gt =>
        have hba : Mon.lt b a := (Mon.cmp_gt_iff a b).mp hc
        apply strictDesc_cons_of_gt
        · intro x hx
          rcases mergeXor_mem_subset hx with hxs | hxbt
          · exact strictDesc_head_gt h1 x hxs
          · cases hxbt with
            | head => exact hba
            | tail _ hxt => exact Mon.lt_trans (strictDesc_head_gt h2 x hxt) hba
        · exact ih (strictDesc_tail h1) h2
      | lt =>
        have hab : Mon.lt a b := hc
        apply strictDesc_cons_of_gt
        · intro x hx
          rcases mergeXor_mem_subset hx with hxas | hxt
          · cases hxas with
            | head => exact hab
            | tail _ hxs => exact Mon.lt_trans (strictDesc_head_gt h1 x hxs) hab
          · exact strictDesc_head_gt h2 x hxt
        · exact ih2 (strictDesc_tail h2)
      | eq =>
        exact ih (strictDesc_tail h1) (strictDesc_tail h2)

theorem mergeXor_mem {l1 l2 : List Mon} (h1 : StrictDesc l1) (h2 : StrictDesc l2) (m : Mon) :
    m ∈ mergeXor l1 l2 ↔ ((m ∈ l1 ∧ m ∉ l2) ∨ (m ∉ l1 ∧ m ∈ l2)) := by
  induction l1 generalizing l2 with
  | nil => simp [mergeXor]
  | cons a s ih =>
    induction l2 with
    | nil => simp [mergeXor]
    | cons b t ih2 =>
      unfold mergeXor
      cases hc : Mon.cmp a b with
      | gt =>
        have hba : Mon.lt b a := (Mon.cmp_gt_iff a b).mp hc
        have ha_notin : a ∉ b :: t := by
          intro hmem
          cases hmem with
          | head => exact Mon.lt_irrefl a hba
          | tail _ hat => exact Mon.lt_asymm (strictDesc_head_gt h2 a hat) hba
        have ha_not_s : a ∉ s := fun has => Mon.lt_irrefl a (strictDesc_head_gt h1 a has)
        rw [List.mem_cons, ih (strictDesc_tail h1) h2]
        constructor
        · rintro (rfl | ⟨hms, hmbt⟩ | ⟨hms, hmbt⟩)
          · exact Or.inl ⟨List.Mem.head s, ha_notin⟩
          · exact Or.inl ⟨List.Mem.tail a hms, hmbt⟩
          · refine Or.inr ⟨?_, hmbt⟩
            intro hmas
            cases hmas with
            | head => exact ha_notin hmbt
            | tail _ hms' => exact hms hms'
        · rintro (⟨hmas, hmbt⟩ | ⟨hmas, hmbt⟩)
          · cases hmas with
            | head => exact Or.inl rfl
            | tail _ hms => exact Or.inr (Or.inl ⟨hms, hmbt⟩)
          · exact Or.inr (Or.inr ⟨fun hms => hmas (List.Mem.tail a hms), hmbt⟩)
      | lt =>
        have hab : Mon.lt a b := hc
        have hb_notin : b ∉ a :: s := by
          intro hmem
          cases hmem with
          | head => exact Mon.lt_irrefl a hab
          | tail _ hbs => exact Mon.lt_asymm (strictDesc_head_gt h1 b hbs) hab
        rw [List.mem_cons, ih2 (strictDesc_tail h2)]
        constructor
        · rintro (rfl | ⟨hmas, hmt⟩ | ⟨hmas, hmt⟩)
          · exact Or.inr ⟨hb_notin, List.Mem.head t⟩
          · refine Or.inl ⟨hmas, ?_⟩
            intro hmbt
            cases hmbt with
            | head => exact hb_notin hmas
            | tail _ hmt' => exact hmt hmt'
          · exact Or.inr ⟨hmas, List.Mem.tail b hmt⟩
        · rintro (⟨hmas, hmbt⟩ | ⟨hmas, hmbt⟩)
          · exact Or.inr (Or.inl ⟨hmas, fun hmt => hmbt (List.Mem.tail b hmt)⟩)
          · cases hmbt with
            | head => exact Or.inl rfl
            | tail _ hmt => exact Or.inr (Or.inr ⟨hmas, hmt⟩)
      | eq =>
        have hab : a = b := (Mon.cmp_eq_iff a b).mp hc
        subst hab
        have ha_not_s : a ∉ s := fun has => Mon.lt_irrefl a (strictDesc_head_gt h1 a has)
        have ha_not_t : a ∉ t := fun hat => Mon.lt_irrefl a (strictDesc_head_gt h2 a hat)
        rw [ih (strictDesc_tail h1) (strictDesc_tail h2)]
        constructor
        · rintro (⟨hms, hmt⟩ | ⟨hms, hmt⟩)
          · refine Or.inl ⟨List.Mem.tail a hms, ?_⟩
            intro hmat
            cases hmat with
            | head => exact ha_not_s hms
            | tail _ hmt' => exact hmt hmt'
          · refine Or.inr ⟨?_, List.Mem.tail a hmt⟩
            intro hmas
            cases hmas with
            | head => exact ha_not_t hmt
            | tail _ hms' => exact hms hms'
        · rintro (⟨hmas, hmat⟩ | ⟨hmas, hmat⟩)
          · cases hmas with
            | head => exact False.elim (hmat (List.Mem.head t))
            | tail _ hms => exact Or.inl ⟨hms, fun hmt => hmat (List.Mem.tail a hmt)⟩
          · cases hmat with
            | head => exact False.elim (hmas (List.Mem.head s))
            | tail _ hmt => exact Or.inr ⟨fun hms => hmas (List.Mem.tail a hms), hmt⟩

structure Poly where
  terms : List Mon
  sorted : StrictDesc terms

theorem Poly.ext {p q : Poly} (h : ∀ m, m ∈ p.terms ↔ m ∈ q.terms) : p = q := by
  cases p; cases q
  simp only [Poly.mk.injEq]
  exact strictDesc_eq_of_mem ‹_› ‹_› h

def Poly.zero : Poly := ⟨[], trivial⟩
def Poly.one : Poly := ⟨[Mon.one], trivial⟩
def Poly.single (m : Mon) : Poly := ⟨[m], trivial⟩

def Poly.add (p q : Poly) : Poly :=
  ⟨mergeXor p.terms q.terms, mergeXor_strictDesc p.sorted q.sorted⟩

theorem Poly.add_mem (p q : Poly) (m : Mon) :
    m ∈ (Poly.add p q).terms ↔ ((m ∈ p.terms ∧ m ∉ q.terms) ∨ (m ∉ p.terms ∧ m ∈ q.terms)) :=
  mergeXor_mem p.sorted q.sorted m

theorem Poly.zero_add (p : Poly) : Poly.add Poly.zero p = p := by
  apply Poly.ext; intro m; rw [Poly.add_mem]; simp [Poly.zero]

theorem Poly.add_zero (p : Poly) : Poly.add p Poly.zero = p := by
  apply Poly.ext; intro m; rw [Poly.add_mem]; simp [Poly.zero]

theorem Poly.add_comm (p q : Poly) : Poly.add p q = Poly.add q p := by
  apply Poly.ext; intro m; rw [Poly.add_mem, Poly.add_mem]
  by_cases hp : m ∈ p.terms <;> by_cases hq : m ∈ q.terms <;> simp [hp, hq]

theorem Poly.add_self (p : Poly) : Poly.add p p = Poly.zero := by
  apply Poly.ext; intro m; rw [Poly.add_mem]; simp [Poly.zero]

theorem Poly.add_assoc (p q r : Poly) :
    Poly.add (Poly.add p q) r = Poly.add p (Poly.add q r) := by
  apply Poly.ext; intro m
  simp only [Poly.add_mem]
  by_cases hp : m ∈ p.terms <;> by_cases hq : m ∈ q.terms <;> by_cases hr : m ∈ r.terms <;> simp [hp, hq, hr]

theorem map_monMul_strictDesc (m : Mon) {l : List Mon} (h : StrictDesc l) :
    StrictDesc (l.map (Mon.mul m)) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b u => exact ⟨Mon.mul_lt_mul_left m h.1, ih h.2⟩

def Poly.mulMon (m : Mon) (p : Poly) : Poly :=
  ⟨p.terms.map (Mon.mul m), map_monMul_strictDesc m p.sorted⟩

theorem Poly.mulMon_mem (m : Mon) (p : Poly) (x : Mon) :
    x ∈ (Poly.mulMon m p).terms ↔ ∃ y ∈ p.terms, Mon.mul m y = x := by
  exact List.mem_map

theorem Poly.mulMon_zero (m : Mon) : Poly.mulMon m Poly.zero = Poly.zero := rfl

theorem Poly.mulMon_one (p : Poly) : Poly.mulMon Mon.one p = p := by
  apply Poly.ext; intro x; rw [Poly.mulMon_mem]
  constructor
  · rintro ⟨y, hy, rfl⟩; rw [Mon.one_mul]; exact hy
  · intro hx; exact ⟨x, hx, Mon.one_mul x⟩

theorem Poly.mulMon_mul (m1 m2 : Mon) (p : Poly) :
    Poly.mulMon m1 (Poly.mulMon m2 p) = Poly.mulMon (Mon.mul m1 m2) p := by
  apply Poly.ext; intro x
  simp only [Poly.mulMon_mem]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, Mon.mul_assoc m1 m2 z⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨Mon.mul m2 z, ⟨z, hz, rfl⟩, (Mon.mul_assoc m1 m2 z).symm⟩

theorem Poly.mulMon_add (m : Mon) (p q : Poly) :
    Poly.mulMon m (Poly.add p q) = Poly.add (Poly.mulMon m p) (Poly.mulMon m q) := by
  apply Poly.ext; intro x
  rw [Poly.mulMon_mem, Poly.add_mem, Poly.mulMon_mem, Poly.mulMon_mem]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Poly.add_mem] at hy
    rcases hy with ⟨hyp, hyq⟩ | ⟨hyp, hyq⟩
    · refine Or.inl ⟨⟨y, hyp, rfl⟩, ?_⟩
      rintro ⟨z, hzq, heq⟩
      have hyz : z = y := by
        rw [Mon.mul_comm m z, Mon.mul_comm m y] at heq
        exact Mon.mul_right_cancel heq
      subst hyz; exact hyq hzq
    · refine Or.inr ⟨?_, ⟨y, hyq, rfl⟩⟩
      rintro ⟨z, hzp, heq⟩
      have hyz : z = y := by
        rw [Mon.mul_comm m z, Mon.mul_comm m y] at heq
        exact Mon.mul_right_cancel heq
      subst hyz; exact hyp hzp
  · rintro (⟨⟨y, hyp, rfl⟩, hnot⟩ | ⟨hnot, ⟨y, hyq, rfl⟩⟩)
    · refine ⟨y, ?_, rfl⟩
      rw [Poly.add_mem]
      exact Or.inl ⟨hyp, fun hyq => hnot ⟨y, hyq, rfl⟩⟩
    · refine ⟨y, ?_, rfl⟩
      rw [Poly.add_mem]
      exact Or.inr ⟨fun hyp => hnot ⟨y, hyp, rfl⟩, hyq⟩

def Poly.mulList (l : List Mon) (q : Poly) : Poly :=
  l.foldr (fun m acc => Poly.add (Poly.mulMon m q) acc) Poly.zero

def Poly.mul (p q : Poly) : Poly := Poly.mulList p.terms q

theorem Poly.mulList_nil (q : Poly) : Poly.mulList [] q = Poly.zero := rfl

theorem Poly.mulList_cons (m : Mon) (l : List Mon) (q : Poly) :
    Poly.mulList (m :: l) q = Poly.add (Poly.mulMon m q) (Poly.mulList l q) := rfl

theorem Poly.mulList_zero (l : List Mon) : Poly.mulList l Poly.zero = Poly.zero := by
  induction l with
  | nil => rfl
  | cons m t ih => rw [Poly.mulList_cons, Poly.mulMon_zero, ih, Poly.zero_add]

theorem Poly.mulList_add_right (l : List Mon) (q1 q2 : Poly) :
    Poly.mulList l (Poly.add q1 q2) = Poly.add (Poly.mulList l q1) (Poly.mulList l q2) := by
  induction l with
  | nil => simp [Poly.mulList_nil, Poly.zero_add]
  | cons m t ih =>
    rw [Poly.mulList_cons, Poly.mulList_cons, Poly.mulList_cons, Poly.mulMon_add, ih]
    rw [Poly.add_assoc, ← Poly.add_assoc (Poly.mulMon m q2), Poly.add_comm (Poly.mulMon m q2),
        Poly.add_assoc, ← Poly.add_assoc]

theorem Poly.mulList_mergeXor {l1 l2 : List Mon} (h1 : StrictDesc l1) (h2 : StrictDesc l2) (q : Poly) :
    Poly.mulList (mergeXor l1 l2) q = Poly.add (Poly.mulList l1 q) (Poly.mulList l2 q) := by
  induction l1 generalizing l2 with
  | nil => simp [mergeXor, Poly.mulList_nil, Poly.zero_add]
  | cons a s ih =>
    induction l2 with
    | nil => simp [mergeXor, Poly.mulList_nil, Poly.add_zero]
    | cons b t ih2 =>
      unfold mergeXor
      cases hc : Mon.cmp a b with
      | gt =>
        rw [Poly.mulList_cons, ih (strictDesc_tail h1) h2, Poly.mulList_cons]
        exact (Poly.add_assoc _ _ _).symm
      | lt =>
        rw [Poly.mulList_cons, ih2 (strictDesc_tail h2), Poly.mulList_cons (m := b)]
        rw [← Poly.add_assoc, Poly.add_comm (Poly.mulMon b q), Poly.add_assoc]
      | eq =>
        have hab : a = b := (Mon.cmp_eq_iff a b).mp hc
        subst hab
        rw [ih (strictDesc_tail h1) (strictDesc_tail h2), Poly.mulList_cons, Poly.mulList_cons]
        rw [Poly.add_assoc, ← Poly.add_assoc (Poly.mulList s q),
            Poly.add_comm (Poly.mulList s q) (Poly.mulMon a q),
            ← Poly.add_assoc (Poly.mulMon a q), ← Poly.add_assoc (Poly.mulMon a q),
            Poly.add_self, Poly.zero_add]

theorem Poly.left_distrib (p q1 q2 : Poly) :
    Poly.mul p (Poly.add q1 q2) = Poly.add (Poly.mul p q1) (Poly.mul p q2) :=
  Poly.mulList_add_right p.terms q1 q2

theorem Poly.right_distrib (p1 p2 q : Poly) :
    Poly.mul (Poly.add p1 p2) q = Poly.add (Poly.mul p1 q) (Poly.mul p2 q) :=
  Poly.mulList_mergeXor p1.sorted p2.sorted q

theorem Poly.zero_mul (q : Poly) : Poly.mul Poly.zero q = Poly.zero := rfl
theorem Poly.mul_zero (p : Poly) : Poly.mul p Poly.zero = Poly.zero := Poly.mulList_zero p.terms

theorem Poly.one_mul (q : Poly) : Poly.mul Poly.one q = q := by
  change Poly.add (Poly.mulMon Mon.one q) Poly.zero = q
  rw [Poly.add_zero, Poly.mulMon_one]

theorem Poly.mulList_one (l : List Mon) (h : StrictDesc l) :
    Poly.mulList l Poly.one = ⟨l, h⟩ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [Poly.mulList_cons, ih (strictDesc_tail h)]
    apply Poly.ext; intro m
    rw [Poly.add_mem, Poly.mulMon_mem]
    have ha_not_t : a ∉ t := fun hat => Mon.lt_irrefl a (strictDesc_head_gt h a hat)
    constructor
    · rintro (⟨⟨y, hy, rfl⟩, _⟩ | ⟨_, hmt⟩)
      · cases hy with
        | head => rw [Mon.mul_one]; exact List.Mem.head t
        | tail _ hnil => cases hnil
      · exact List.Mem.tail a hmt
    · intro hm
      cases hm with
      | head => exact Or.inl ⟨⟨Mon.one, List.Mem.head [], Mon.mul_one a⟩, ha_not_t⟩
      | tail _ hmt =>
        refine Or.inr ⟨?_, hmt⟩
        rintro ⟨y, hy, heq⟩
        cases hy with
        | head => rw [Mon.mul_one] at heq; subst heq; exact ha_not_t hmt
        | tail _ hnil => cases hnil

theorem Poly.mul_one (p : Poly) : Poly.mul p Poly.one = p := Poly.mulList_one p.terms p.sorted

theorem Poly.mulMon_eq_single_mul (m : Mon) (q : Poly) :
    Poly.mulMon m q = Poly.mul (Poly.single m) q := by
  change Poly.mulMon m q = Poly.add (Poly.mulMon m q) Poly.zero
  rw [Poly.add_zero]

theorem Poly.mul_single_comm (m : Mon) (p : Poly) :
    Poly.mul p (Poly.single m) = Poly.mulMon m p := by
  unfold Poly.mul
  induction p with
  | mk l h =>
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [Poly.mulList_cons, ih (strictDesc_tail h)]
      apply Poly.ext; intro x
      rw [Poly.add_mem, Poly.mulMon_mem, Poly.mulMon_mem, Poly.mulMon_mem]
      have ha_not_t : a ∉ t := fun hat => Mon.lt_irrefl a (strictDesc_head_gt h a hat)
      constructor
      · rintro (⟨⟨y, hy, rfl⟩, _⟩ | ⟨_, ⟨y, hyt, rfl⟩⟩)
        · cases hy with
          | head => exact ⟨a, List.Mem.head t, Mon.mul_comm m a⟩
          | tail _ hnil => cases hnil
        · exact ⟨y, List.Mem.tail a hyt, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        cases hy with
        | head =>
          refine Or.inl ⟨⟨m, List.Mem.head [], Mon.mul_comm a m⟩, ?_⟩
          rintro ⟨z, hzt, heq⟩
          rw [Mon.mul_comm m z, Mon.mul_comm m a] at heq
          have := Mon.mul_right_cancel heq; subst this; exact ha_not_t hzt
        | tail _ hyt =>
          refine Or.inr ⟨?_, ⟨y, hyt, rfl⟩⟩
          rintro ⟨z, hz, heq⟩
          cases hz with
          | head =>
            rw [Mon.mul_comm a m, Mon.mul_comm m y] at heq
            rw [Mon.mul_comm m a] at heq
            have := Mon.mul_right_cancel heq; subst this; exact ha_not_t hyt
          | tail _ hnil => cases hnil

theorem Poly.mul_comm (p q : Poly) : Poly.mul p q = Poly.mul q p := by
  unfold Poly.mul
  induction p with
  | mk l h =>
    induction l with
    | nil => exact (Poly.mulList_zero q.terms).symm
    | cons a t ih =>
      rw [Poly.mulList_cons, ih (strictDesc_tail h)]
      have hsplit : (⟨a :: t, h⟩ : Poly) = Poly.add (Poly.single a) ⟨t, strictDesc_tail h⟩ := by
        apply Poly.ext; intro m
        rw [Poly.add_mem]
        have ha_not_t : a ∉ t := fun hat => Mon.lt_irrefl a (strictDesc_head_gt h a hat)
        constructor
        · intro hm
          cases hm with
          | head => exact Or.inl ⟨List.Mem.head [], ha_not_t⟩
          | tail _ hmt =>
            refine Or.inr ⟨?_, hmt⟩
            intro hma; cases hma with
            | head => exact ha_not_t hmt
            | tail _ hnil => cases hnil
        · rintro (⟨hma, _⟩ | ⟨_, hmt⟩)
          · cases hma with
            | head => exact List.Mem.head t
            | tail _ hnil => cases hnil
          · exact List.Mem.tail a hmt
      rw [hsplit, Poly.mulList_add_right, ← Poly.mul_single_comm a q]
      rfl

theorem Poly.mulMon_mulList (m : Mon) (l : List Mon) (q : Poly) :
    Poly.mulMon m (Poly.mulList l q) = Poly.mulList l (Poly.mulMon m q) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [Poly.mulList_cons, Poly.mulList_cons, Poly.mulMon_add, ih,
        Poly.mulMon_mul, Poly.mulMon_mul, Mon.mul_comm m a]

theorem Poly.mul_assoc (p q r : Poly) :
    Poly.mul (Poly.mul p q) r = Poly.mul p (Poly.mul q r) := by
  induction p with
  | mk l h =>
    induction l with
    | nil => rfl
    | cons a t ih =>
      have hsplit : Poly.mul ⟨a :: t, h⟩ q = Poly.add (Poly.mulMon a q) (Poly.mul ⟨t, strictDesc_tail h⟩ q) := rfl
      rw [hsplit, Poly.right_distrib, ih (strictDesc_tail h)]
      have hsplit2 : Poly.mul ⟨a :: t, h⟩ (Poly.mul q r) =
          Poly.add (Poly.mulMon a (Poly.mul q r)) (Poly.mul ⟨t, strictDesc_tail h⟩ (Poly.mul q r)) := rfl
      rw [hsplit2]
      congr 1
      rw [Poly.mul_comm (Poly.mulMon a q) r, Poly.mul_comm q r]
      exact (Poly.mulMon_mulList a r.terms q).symm

/-- Membership in a product polynomial implies existence of a factor pair. -/
theorem Poly.mulList_mem_exists {l : List Mon} {q : Poly} {x : Mon}
    (hx : x ∈ (Poly.mulList l q).terms) :
    ∃ a ∈ l, ∃ b ∈ q.terms, Mon.mul a b = x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [Poly.mulList_cons, Poly.add_mem] at hx
    rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [Poly.mulMon_mem] at h1
      rcases h1 with ⟨b, hb, rfl⟩
      exact ⟨a, List.Mem.head t, b, hb, rfl⟩
    · rcases ih h2 with ⟨a', ha', b, hb, rfl⟩
      exact ⟨a', List.Mem.tail a ha', b, hb, rfl⟩

/-- Integral domain property: product of two nonzero polynomials is nonzero. -/
theorem Poly.mul_ne_zero {p q : Poly} (hp : p ≠ Poly.zero) (hq : q ≠ Poly.zero) :
    Poly.mul p q ≠ Poly.zero := by
  cases p with
  | mk lp sp =>
    cases q with
    | mk lq sq =>
      cases lp with
      | nil => exact False.elim (hp rfl)
      | cons a s =>
        cases lq with
        | nil => exact False.elim (hq rfl)
        | cons b t =>
          intro hzero
          have hmem : Mon.mul a b ∈ (Poly.mul ⟨a :: s, sp⟩ ⟨b :: t, sq⟩).terms := by
            unfold Poly.mul
            rw [Poly.mulList_cons, Poly.add_mem]
            refine Or.inl ⟨?_, ?_⟩
            · rw [Poly.mulMon_mem]; exact ⟨b, List.Mem.head t, rfl⟩
            · intro h2
              rcases Poly.mulList_mem_exists h2 with ⟨a', ha', b', hb', heq⟩
              have ha'lt : Mon.lt a' a := strictDesc_head_gt sp a' ha'
              cases hb' with
              | head =>
                have hlt := Mon.mul_lt_mul_right ha'lt b
                rw [heq] at hlt
                exact Mon.lt_irrefl _ hlt
              | tail _ hb't =>
                have hb'lt : Mon.lt b' b := strictDesc_head_gt sq b' hb't
                have hlt := Mon.lt_trans (Mon.mul_lt_mul_right ha'lt b') (Mon.mul_lt_mul_left a hb'lt)
                rw [heq] at hlt
                exact Mon.lt_irrefl _ hlt
          rw [hzero] at hmem
          cases hmem

theorem Poly.mul_right_cancel {p q r : Poly} (hr : r ≠ Poly.zero)
    (h : Poly.mul p r = Poly.mul q r) : p = q := by
  have hdiff : Poly.mul (Poly.add p q) r = Poly.zero := by
    rw [Poly.right_distrib, h, Poly.add_self]
  have hpq : Poly.add p q = Poly.zero := by
    apply Classical.byContradiction
    intro hne
    exact Poly.mul_ne_zero hne hr hdiff
  have h2 := congrArg (fun z => Poly.add z q) hpq
  rw [Poly.add_assoc, Poly.add_self, Poly.add_zero, Poly.zero_add] at h2
  exact h2

theorem Poly.one_ne_zero : Poly.one ≠ Poly.zero := by
  intro h; cases h

-- ============================================================================
-- Section 4: Valuation val0, Residue Map eval0Shift, Shift shiftUp, and divT0
-- ============================================================================

def Mon.headExp (m : Mon) : Nat := m.exps.getD 0 0

def Mon.t0 : Mon := ⟨[1], trivial⟩

def Mon.powT0 : Nat → Mon
  | 0 => Mon.one
  | k + 1 => ⟨[k + 1], trivial⟩

theorem Mon.powT0_getD (k i : Nat) :
    (Mon.powT0 k).exps.getD i 0 = if i = 0 then k else 0 := by
  cases k with
  | zero => cases i <;> simp [Mon.powT0, Mon.one, List.getD]
  | succ n => cases i <;> simp [Mon.powT0, List.getD]

theorem Mon.powT0_add (k1 k2 : Nat) :
    Mon.mul (Mon.powT0 k1) (Mon.powT0 k2) = Mon.powT0 (k1 + k2) := by
  apply Mon.ext; intro i
  rw [Mon.mul_getD, Mon.powT0_getD, Mon.powT0_getD, Mon.powT0_getD]
  cases i <;> simp

def Mon.shiftUp (m : Mon) : Mon :=
  match m.exps, m.wf with
  | [], _ => ⟨[], trivial⟩
  | a :: s, hw => ⟨0 :: a :: s, isCanonical_cons_of_ne_nil (List.cons_ne_nil a s) hw⟩

theorem Mon.shiftUp_getD (m : Mon) (i : Nat) :
    (Mon.shiftUp m).exps.getD i 0 = match i with | 0 => 0 | j + 1 => m.exps.getD j 0 := by
  cases m with
  | mk l hw =>
    cases l with
    | nil => cases i <;> simp [Mon.shiftUp, List.getD]
    | cons a s => cases i <;> simp [Mon.shiftUp, List.getD]

theorem Mon.shiftUp_mul (m1 m2 : Mon) :
    Mon.shiftUp (Mon.mul m1 m2) = Mon.mul (Mon.shiftUp m1) (Mon.shiftUp m2) := by
  apply Mon.ext; intro i
  rw [Mon.shiftUp_getD, Mon.mul_getD, Mon.shiftUp_getD, Mon.shiftUp_getD]
  cases i with
  | zero => simp
  | succ j => exact Mon.mul_getD m1 m2 j

theorem Mon.shiftUp_lt {m1 m2 : Mon} (h : Mon.lt m1 m2) :
    Mon.lt (Mon.shiftUp m1) (Mon.shiftUp m2) := by
  rw [Mon.lt_iff] at h ⊢
  rcases h with ⟨i, hlt, hhi⟩
  refine ⟨i + 1, ?_, fun j hj => ?_⟩
  · rw [Mon.shiftUp_getD, Mon.shiftUp_getD]; exact hlt
  · cases j with
    | zero => omega
    | succ k => rw [Mon.shiftUp_getD, Mon.shiftUp_getD]; exact hhi k (by omega)

def Mon.drop0 (m : Mon) : Mon :=
  match m.exps, m.wf with
  | [], _ => ⟨[], trivial⟩
  | _ :: s, hw => ⟨s, isCanonical_tail hw⟩

theorem Mon.drop0_getD (m : Mon) (i : Nat) :
    (Mon.drop0 m).exps.getD i 0 = m.exps.getD (i + 1) 0 := by
  cases m with
  | mk l hw =>
    cases l with
    | nil => simp [Mon.drop0, List.getD]
    | cons a s => simp [Mon.drop0, List.getD]

theorem Mon.drop0_shiftUp (m : Mon) : Mon.drop0 (Mon.shiftUp m) = m := by
  apply Mon.ext; intro i
  rw [Mon.drop0_getD, Mon.shiftUp_getD]

theorem Mon.shiftUp_drop0 {m : Mon} (h0 : m.headExp = 0) :
    Mon.shiftUp (Mon.drop0 m) = m := by
  apply Mon.ext; intro i
  rw [Mon.shiftUp_getD]
  cases i with
  | zero => exact h0.symm
  | succ j => exact Mon.drop0_getD m j

theorem Mon.drop0_mul (m1 m2 : Mon) :
    Mon.drop0 (Mon.mul m1 m2) = Mon.mul (Mon.drop0 m1) (Mon.drop0 m2) := by
  apply Mon.ext; intro i
  rw [Mon.drop0_getD, Mon.mul_getD, Mon.mul_getD, Mon.drop0_getD, Mon.drop0_getD]

theorem Mon.drop0_lt {m1 m2 : Mon} (h1 : m1.headExp = 0) (h2 : m2.headExp = 0)
    (hlt : Mon.lt m1 m2) : Mon.lt (Mon.drop0 m1) (Mon.drop0 m2) := by
  rw [Mon.lt_iff] at hlt ⊢
  rcases hlt with ⟨i, hi, hhi⟩
  cases i with
  | zero =>
    change m1.headExp < m2.headExp at hi
    rw [h1, h2] at hi; omega
  | succ k =>
    refine ⟨k, ?_, fun j hj => ?_⟩
    · simp only [Mon.drop0_getD]; exact hi
    · simp only [Mon.drop0_getD]; exact hhi (j + 1) (by omega)

def Mon.divT0 (k : Nat) (m : Mon) : Mon :=
  match m.exps, m.wf with
  | [], _ => ⟨[], trivial⟩
  | [a], _ =>
    match a - k with
    | 0 => ⟨[], trivial⟩
    | n + 1 => ⟨[n + 1], trivial⟩
  | a :: b :: s, hw => ⟨(a - k) :: b :: s, isCanonical_cons_of_ne_nil (List.cons_ne_nil b s) (isCanonical_tail hw)⟩

theorem Mon.divT0_getD (k : Nat) (m : Mon) (i : Nat) :
    (Mon.divT0 k m).exps.getD i 0 = if i = 0 then m.exps.getD 0 0 - k else m.exps.getD i 0 := by
  cases m with
  | mk l hw =>
    cases l with
    | nil => cases i <;> simp [Mon.divT0, List.getD]
    | cons a s =>
      cases s with
      | nil =>
        dsimp [Mon.divT0]
        cases hsub : a - k with
        | zero => cases i <;> simp [List.getD, hsub]
        | succ n => cases i <;> simp [List.getD, hsub]
      | cons b u =>
        cases i <;> simp [Mon.divT0, List.getD]

theorem Mon.mul_powT0_divT0 {k : Nat} {m : Mon} (hk : k ≤ m.headExp) :
    Mon.mul (Mon.powT0 k) (Mon.divT0 k m) = m := by
  apply Mon.ext; intro i
  rw [Mon.mul_getD, Mon.powT0_getD, Mon.divT0_getD]
  cases i with
  | zero =>
    simp only [↓reduceIte]
    change k + (m.headExp - k) = m.headExp
    omega
  | succ j => simp

theorem Mon.divT0_lt {k : Nat} {m1 m2 : Mon} (h1 : k ≤ m1.headExp) (h2 : k ≤ m2.headExp)
    (hlt : Mon.lt m1 m2) : Mon.lt (Mon.divT0 k m1) (Mon.divT0 k m2) := by
  rw [Mon.lt_iff] at hlt ⊢
  rcases hlt with ⟨i, hi, hhi⟩
  refine ⟨i, ?_, fun j hj => ?_⟩
  · rw [Mon.divT0_getD, Mon.divT0_getD]
    cases i with
    | zero =>
      simp only [↓reduceIte]
      have h1' : k ≤ m1.exps.getD 0 0 := h1
      have h2' : k ≤ m2.exps.getD 0 0 := h2
      omega
    | succ r => simpa using hi
  · rw [Mon.divT0_getD, Mon.divT0_getD]
    cases j with
    | zero => omega
    | succ r => simpa using hhi (r + 1) hj

-- Shift up on Poly
theorem map_shiftUp_strictDesc {l : List Mon} (h : StrictDesc l) :
    StrictDesc (l.map Mon.shiftUp) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b u => exact ⟨Mon.shiftUp_lt h.1, ih h.2⟩

def Poly.shiftUp (p : Poly) : Poly :=
  ⟨p.terms.map Mon.shiftUp, map_shiftUp_strictDesc p.sorted⟩

theorem Poly.shiftUp_mem (p : Poly) (m : Mon) :
    m ∈ (Poly.shiftUp p).terms ↔ ∃ x ∈ p.terms, Mon.shiftUp x = m := List.mem_map

theorem Poly.shiftUp_headExp {p : Poly} {m : Mon} (hm : m ∈ (Poly.shiftUp p).terms) :
    m.headExp = 0 := by
  rw [Poly.shiftUp_mem] at hm
  rcases hm with ⟨x, _, rfl⟩
  exact Mon.shiftUp_getD x 0

-- eval0Shift on Poly: filter headExp == 0 and map drop0
def filterDrop0 : List Mon → List Mon
  | [] => []
  | a :: t => if a.headExp == 0 then Mon.drop0 a :: filterDrop0 t else filterDrop0 t

theorem filterDrop0_mem (l : List Mon) (y : Mon) :
    y ∈ filterDrop0 l ↔ Mon.shiftUp y ∈ l := by
  induction l with
  | nil => simp [filterDrop0]
  | cons a t ih =>
    dsimp [filterDrop0]
    by_cases h0 : a.headExp = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | h)
        · exact Or.inl (Mon.shiftUp_drop0 h0)
        · exact Or.inr h
      · rintro (heq | h)
        · left
          have := congrArg Mon.drop0 heq
          rw [Mon.drop0_shiftUp] at this
          exact this
        · exact Or.inr h
    · have hb : (a.headExp == 0) = false := by simp [h0]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (heq | h)
        · exfalso
          have hhead : (Mon.shiftUp y).headExp = 0 := Mon.shiftUp_getD y 0
          rw [heq] at hhead
          exact h0 hhead
        · exact h

theorem filterDrop0_strictDesc {l : List Mon} (h : StrictDesc l) :
    StrictDesc (filterDrop0 l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    dsimp [filterDrop0]
    by_cases h0 : a.headExp = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      apply strictDesc_cons_of_gt
      · intro y hy
        rw [filterDrop0_mem] at hy
        have hlt : Mon.lt (Mon.shiftUp y) a := strictDesc_head_gt h (Mon.shiftUp y) hy
        have hdrop := Mon.drop0_lt (Mon.shiftUp_getD y 0) h0 hlt
        rwa [Mon.drop0_shiftUp] at hdrop
      · exact ih (strictDesc_tail h)
    · have hb : (a.headExp == 0) = false := by simp [h0]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih (strictDesc_tail h)

def Poly.eval0Shift (p : Poly) : Poly :=
  ⟨filterDrop0 p.terms, filterDrop0_strictDesc p.sorted⟩

theorem Poly.eval0Shift_mem (p : Poly) (y : Mon) :
    y ∈ (Poly.eval0Shift p).terms ↔ Mon.shiftUp y ∈ p.terms :=
  filterDrop0_mem p.terms y

theorem Poly.eval0Shift_zero : Poly.eval0Shift Poly.zero = Poly.zero := rfl

theorem Poly.eval0Shift_one : Poly.eval0Shift Poly.one = Poly.one := by
  apply Poly.ext; intro y
  rw [Poly.eval0Shift_mem]
  change Mon.shiftUp y ∈ [Mon.one] ↔ y ∈ [Mon.one]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hy
    have := congrArg Mon.drop0 hy
    rw [Mon.drop0_shiftUp] at this
    exact this
  · rintro rfl; rfl

theorem Poly.eval0Shift_add (p q : Poly) :
    Poly.eval0Shift (Poly.add p q) = Poly.add (Poly.eval0Shift p) (Poly.eval0Shift q) := by
  apply Poly.ext; intro y
  rw [Poly.eval0Shift_mem, Poly.add_mem, Poly.add_mem, Poly.eval0Shift_mem, Poly.eval0Shift_mem]

theorem Poly.eval0Shift_mulMon (m : Mon) (q : Poly) :
    Poly.eval0Shift (Poly.mulMon m q) =
      if m.headExp = 0 then Poly.mulMon (Mon.drop0 m) (Poly.eval0Shift q) else Poly.zero := by
  by_cases h0 : m.headExp = 0
  · simp only [h0, ↓reduceIte]
    apply Poly.ext; intro y
    rw [Poly.eval0Shift_mem, Poly.mulMon_mem, Poly.mulMon_mem]
    constructor
    · rintro ⟨z, hzq, heq⟩
      have hz0 : z.headExp = 0 := by
        have hsum : (Mon.mul m z).headExp = 0 := by rw [heq]; exact Mon.shiftUp_getD y 0
        have hadd : (Mon.mul m z).headExp = m.headExp + z.headExp := Mon.mul_getD m z 0
        omega
      refine ⟨Mon.drop0 z, ?_, ?_⟩
      · rw [Poly.eval0Shift_mem, Mon.shiftUp_drop0 hz0]; exact hzq
      · have hdrop := congrArg Mon.drop0 heq
        rw [Mon.drop0_mul, Mon.drop0_shiftUp] at hdrop
        exact hdrop
    · rintro ⟨z, hzq, rfl⟩
      rw [Poly.eval0Shift_mem] at hzq
      refine ⟨Mon.shiftUp z, hzq, ?_⟩
      rw [Mon.shiftUp_mul, Mon.shiftUp_drop0 h0]
  · simp only [h0, ↓reduceIte]
    apply Poly.ext; intro y
    rw [Poly.eval0Shift_mem, Poly.mulMon_mem]
    constructor
    · rintro ⟨z, _, heq⟩
      have hsum : (Mon.mul m z).headExp = 0 := by rw [heq]; exact Mon.shiftUp_getD y 0
      have hadd : (Mon.mul m z).headExp = m.headExp + z.headExp := Mon.mul_getD m z 0
      omega
    · intro h; cases h

theorem Poly.eval0Shift_mul (p q : Poly) :
    Poly.eval0Shift (Poly.mul p q) = Poly.mul (Poly.eval0Shift p) (Poly.eval0Shift q) := by
  unfold Poly.mul
  induction p with
  | mk l h =>
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [Poly.mulList_cons, Poly.eval0Shift_add, ih (strictDesc_tail h), Poly.eval0Shift_mulMon]
      dsimp [Poly.eval0Shift, filterDrop0]
      by_cases h0 : a.headExp = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Poly.mulList_cons]
      · have hb : (a.headExp == 0) = false := by simp [h0]
        simp only [h0, hb, Bool.false_eq_true, ↓reduceIte, Poly.zero_add]

theorem Poly.eval0Shift_shiftUp (p : Poly) : Poly.eval0Shift (Poly.shiftUp p) = p := by
  apply Poly.ext; intro y
  rw [Poly.eval0Shift_mem, Poly.shiftUp_mem]
  constructor
  · rintro ⟨x, hx, heq⟩
    have := congrArg Mon.drop0 heq
    rw [Mon.drop0_shiftUp, Mon.drop0_shiftUp] at this
    subst this; exact hx
  · intro hy; exact ⟨y, hy, rfl⟩

theorem Poly.shiftUp_ne_zero {p : Poly} (hp : p ≠ Poly.zero) : Poly.shiftUp p ≠ Poly.zero := by
  intro h
  have := congrArg Poly.eval0Shift h
  rw [Poly.eval0Shift_shiftUp, Poly.eval0Shift_zero] at this
  exact hp this

-- Valuation val0 on Poly
def listMinHead : List Mon → Nat
  | [] => 0
  | [m] => m.headExp
  | m :: a :: t => min m.headExp (listMinHead (a :: t))

theorem listMinHead_le {l : List Mon} {m : Mon} (hm : m ∈ l) : listMinHead l ≤ m.headExp := by
  induction l with
  | nil => cases hm
  | cons a t ih =>
    cases t with
    | nil =>
      cases hm with
      | head => exact Nat.le_refl _
      | tail _ h => cases h
    | cons b u =>
      dsimp [listMinHead]
      cases hm with
      | head => exact Nat.min_le_left _ _
      | tail _ hmt => exact Nat.le_trans (Nat.min_le_right _ _) (ih hmt)

theorem listMinHead_attained {l : List Mon} (hne : l ≠ []) :
    ∃ m ∈ l, m.headExp = listMinHead l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, List.Mem.head [], rfl⟩
    | cons b u =>
      rcases ih (List.cons_ne_nil b u) with ⟨m, hm, heq⟩
      dsimp [listMinHead]
      by_cases hle : a.headExp ≤ listMinHead (b :: u)
      · exact ⟨a, List.Mem.head _, (Nat.min_eq_left hle).symm⟩
      · have hge : listMinHead (b :: u) ≤ a.headExp := by omega
        exact ⟨m, List.Mem.tail a hm, by rw [heq, Nat.min_eq_right hge]⟩

theorem listMinHead_ge {l : List Mon} (hne : l ≠ []) {k : Nat}
    (hk : ∀ m ∈ l, k ≤ m.headExp) : k ≤ listMinHead l := by
  rcases listMinHead_attained hne with ⟨m, hm, heq⟩
  rw [← heq]; exact hk m hm

def Poly.val0 (p : Poly) : Nat := listMinHead p.terms

theorem Poly.val0_le {p : Poly} {m : Mon} (hm : m ∈ p.terms) : p.val0 ≤ m.headExp :=
  listMinHead_le hm

theorem Poly.val0_attained {p : Poly} (hp : p ≠ Poly.zero) :
    ∃ m ∈ p.terms, m.headExp = p.val0 := by
  apply listMinHead_attained
  intro h; apply hp; cases p; cases h; rfl

theorem Poly.val0_ge {p : Poly} (hp : p ≠ Poly.zero) {k : Nat}
    (hk : ∀ m ∈ p.terms, k ≤ m.headExp) : k ≤ p.val0 := by
  apply listMinHead_ge _ hk
  intro h; apply hp; cases p; cases h; rfl

theorem Poly.eval0Shift_ne_zero_iff {p : Poly} (hp : p ≠ Poly.zero) :
    Poly.eval0Shift p ≠ Poly.zero ↔ p.val0 = 0 := by
  constructor
  · intro hne
    have hterms : (Poly.eval0Shift p).terms ≠ [] := by
      intro h; apply hne; cases h_ev : Poly.eval0Shift p; rw [h_ev] at h; cases h; rfl
    cases hlist : (Poly.eval0Shift p).terms with
    | nil => exact False.elim (hterms hlist)
    | cons y rest =>
      have hy : y ∈ (Poly.eval0Shift p).terms := by rw [hlist]; exact List.Mem.head rest
      rw [Poly.eval0Shift_mem] at hy
      have hle := Poly.val0_le hy
      have h0 : (Mon.shiftUp y).headExp = 0 := Mon.shiftUp_getD y 0
      omega
  · intro hv0 hzero
    rcases Poly.val0_attained hp with ⟨m, hm, hmeq⟩
    have hm0 : m.headExp = 0 := by omega
    have hy : Mon.drop0 m ∈ (Poly.eval0Shift p).terms := by
      rw [Poly.eval0Shift_mem, Mon.shiftUp_drop0 hm0]; exact hm
    rw [hzero] at hy
    cases hy

theorem map_divT0_strictDesc {k : Nat} {l : List Mon} (h : StrictDesc l)
    (hk : ∀ m ∈ l, k ≤ m.headExp) : StrictDesc (l.map (Mon.divT0 k)) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b u =>
      exact ⟨Mon.divT0_lt (hk b (List.Mem.tail a (List.Mem.head u))) (hk a (List.Mem.head _)) h.1,
             ih h.2 (fun m hm => hk m (List.Mem.tail a hm))⟩

def Poly.divT0 (k : Nat) (p : Poly) (hk : ∀ m ∈ p.terms, k ≤ m.headExp) : Poly :=
  ⟨p.terms.map (Mon.divT0 k), map_divT0_strictDesc p.sorted hk⟩

def Poly.powT0 (k : Nat) : Poly := Poly.single (Mon.powT0 k)

theorem Poly.powT0_add (k1 k2 : Nat) :
    Poly.mul (Poly.powT0 k1) (Poly.powT0 k2) = Poly.powT0 (k1 + k2) := by
  unfold Poly.powT0
  rw [← Poly.mulMon_eq_single_mul]
  apply Poly.ext; intro x
  rw [Poly.mulMon_mem]
  constructor
  · rintro ⟨y, hy, rfl⟩
    cases hy with
    | head => rw [Mon.powT0_add]; exact List.Mem.head []
    | tail _ h => cases h
  · intro hx
    cases hx with
    | head => exact ⟨Mon.powT0 k2, List.Mem.head [], Mon.powT0_add k1 k2⟩
    | tail _ h => cases h

theorem Poly.powT0_ne_zero (k : Nat) : Poly.powT0 k ≠ Poly.zero := by
  intro h; cases h

theorem Poly.mul_powT0_divT0 (k : Nat) (p : Poly) (hk : ∀ m ∈ p.terms, k ≤ m.headExp) :
    Poly.mul (Poly.powT0 k) (Poly.divT0 k p hk) = p := by
  unfold Poly.powT0
  rw [← Poly.mulMon_eq_single_mul]
  apply Poly.ext; intro x
  rw [Poly.mulMon_mem]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ p.terms.map (Mon.divT0 k) := hy
    rw [List.mem_map] at hy'
    rcases hy' with ⟨z, hz, rfl⟩
    rw [Mon.mul_powT0_divT0 (hk z hz)]
    exact hz
  · intro hx
    refine ⟨Mon.divT0 k x, ?_, Mon.mul_powT0_divT0 (hk x hx)⟩
    exact List.mem_map.mpr ⟨x, hx, rfl⟩

theorem Poly.divT0_ne_zero {k : Nat} {p : Poly} (hp : p ≠ Poly.zero)
    (hk : ∀ m ∈ p.terms, k ≤ m.headExp) : Poly.divT0 k p hk ≠ Poly.zero := by
  intro h
  have := Poly.mul_powT0_divT0 k p hk
  rw [h, Poly.mul_zero] at this
  exact hp this.symm

theorem Poly.val0_divT0 {k : Nat} {p : Poly} (hp : p ≠ Poly.zero)
    (hk : ∀ m ∈ p.terms, k ≤ m.headExp) : (Poly.divT0 k p hk).val0 = p.val0 - k := by
  have hne := Poly.divT0_ne_zero hp hk
  have hle1 : p.val0 - k ≤ (Poly.divT0 k p hk).val0 := by
    apply Poly.val0_ge hne
    intro m hm
    have hm' : m ∈ p.terms.map (Mon.divT0 k) := hm
    rw [List.mem_map] at hm'
    rcases hm' with ⟨z, hz, rfl⟩
    have hget : (Mon.divT0 k z).headExp = z.headExp - k := Mon.divT0_getD k z 0
    have hval := Poly.val0_le hz
    omega
  have hle2 : (Poly.divT0 k p hk).val0 ≤ p.val0 - k := by
    rcases Poly.val0_attained hp with ⟨z, hz, hzeq⟩
    have hmem : Mon.divT0 k z ∈ (Poly.divT0 k p hk).terms := List.mem_map.mpr ⟨z, hz, rfl⟩
    have hv := Poly.val0_le hmem
    have hget : (Mon.divT0 k z).headExp = z.headExp - k := Mon.divT0_getD k z 0
    omega
  omega

theorem Poly.val0_mul_powT0 (k : Nat) {p : Poly} (hp : p ≠ Poly.zero) :
    (Poly.mul (Poly.powT0 k) p).val0 = k + p.val0 := by
  have hmul_ne : Poly.mul (Poly.powT0 k) p ≠ Poly.zero :=
    Poly.mul_ne_zero (Poly.powT0_ne_zero k) hp
  have hle1 : k + p.val0 ≤ (Poly.mul (Poly.powT0 k) p).val0 := by
    apply Poly.val0_ge hmul_ne
    intro m hm
    unfold Poly.powT0 at hm
    rw [← Poly.mulMon_eq_single_mul, Poly.mulMon_mem] at hm
    rcases hm with ⟨z, hz, rfl⟩
    have hget : (Mon.mul (Mon.powT0 k) z).headExp = k + z.headExp := by
      change (Mon.mul (Mon.powT0 k) z).exps.getD 0 0 = k + z.exps.getD 0 0
      rw [Mon.mul_getD, Mon.powT0_getD]; simp
    have hv := Poly.val0_le hz
    omega
  have hle2 : (Poly.mul (Poly.powT0 k) p).val0 ≤ k + p.val0 := by
    rcases Poly.val0_attained hp with ⟨z, hz, hzeq⟩
    have hmem : Mon.mul (Mon.powT0 k) z ∈ (Poly.mul (Poly.powT0 k) p).terms := by
      unfold Poly.powT0
      rw [← Poly.mulMon_eq_single_mul, Poly.mulMon_mem]
      exact ⟨z, hz, rfl⟩
    have hv := Poly.val0_le hmem
    have hget : (Mon.mul (Mon.powT0 k) z).headExp = k + z.headExp := by
      change (Mon.mul (Mon.powT0 k) z).exps.getD 0 0 = k + z.exps.getD 0 0
      rw [Mon.mul_getD, Mon.powT0_getD]; simp
    omega
  omega

theorem Poly.val0_mul {p q : Poly} (hp : p ≠ Poly.zero) (hq : q ≠ Poly.zero) :
    (Poly.mul p q).val0 = p.val0 + q.val0 := by
  let p' := Poly.divT0 p.val0 p (fun _ hm => Poly.val0_le hm)
  let q' := Poly.divT0 q.val0 q (fun _ hm => Poly.val0_le hm)
  have hp'_ne : p' ≠ Poly.zero := Poly.divT0_ne_zero hp _
  have hq'_ne : q' ≠ Poly.zero := Poly.divT0_ne_zero hq _
  have hp'_v0 : p'.val0 = 0 := by rw [Poly.val0_divT0 hp]; omega
  have hq'_v0 : q'.val0 = 0 := by rw [Poly.val0_divT0 hq]; omega
  have hev_p' : Poly.eval0Shift p' ≠ Poly.zero := (Poly.eval0Shift_ne_zero_iff hp'_ne).mpr hp'_v0
  have hev_q' : Poly.eval0Shift q' ≠ Poly.zero := (Poly.eval0Shift_ne_zero_iff hq'_ne).mpr hq'_v0
  have hpq'_ne : Poly.mul p' q' ≠ Poly.zero := Poly.mul_ne_zero hp'_ne hq'_ne
  have hev_pq' : Poly.eval0Shift (Poly.mul p' q') ≠ Poly.zero := by
    rw [Poly.eval0Shift_mul]; exact Poly.mul_ne_zero hev_p' hev_q'
  have hpq'_v0 : (Poly.mul p' q').val0 = 0 := (Poly.eval0Shift_ne_zero_iff hpq'_ne).mp hev_pq'
  have hfac : Poly.mul p q = Poly.mul (Poly.powT0 (p.val0 + q.val0)) (Poly.mul p' q') := by
    have hp_eq : p = Poly.mul (Poly.powT0 p.val0) p' := (Poly.mul_powT0_divT0 _ _ _).symm
    have hq_eq : q = Poly.mul (Poly.powT0 q.val0) q' := (Poly.mul_powT0_divT0 _ _ _).symm
    calc Poly.mul p q
        = Poly.mul (Poly.mul (Poly.powT0 p.val0) p') (Poly.mul (Poly.powT0 q.val0) q') := by rw [← hp_eq, ← hq_eq]
      _ = Poly.mul (Poly.powT0 p.val0) (Poly.mul p' (Poly.mul (Poly.powT0 q.val0) q')) := Poly.mul_assoc _ _ _
      _ = Poly.mul (Poly.powT0 p.val0) (Poly.mul (Poly.mul p' (Poly.powT0 q.val0)) q') := by rw [Poly.mul_assoc]
      _ = Poly.mul (Poly.powT0 p.val0) (Poly.mul (Poly.mul (Poly.powT0 q.val0) p') q') := by rw [Poly.mul_comm p' (Poly.powT0 q.val0)]
      _ = Poly.mul (Poly.powT0 p.val0) (Poly.mul (Poly.powT0 q.val0) (Poly.mul p' q')) := by rw [Poly.mul_assoc]
      _ = Poly.mul (Poly.mul (Poly.powT0 p.val0) (Poly.powT0 q.val0)) (Poly.mul p' q') := (Poly.mul_assoc _ _ _).symm
      _ = Poly.mul (Poly.powT0 (p.val0 + q.val0)) (Poly.mul p' q') := by rw [Poly.powT0_add]
  rw [hfac, Poly.val0_mul_powT0 _ hpq'_ne, hpq'_v0, Nat.add_zero]

theorem Poly.val0_add_ge {p q : Poly} (hpq : Poly.add p q ≠ Poly.zero) :
    min p.val0 q.val0 ≤ (Poly.add p q).val0 := by
  by_cases hp : p = Poly.zero
  · subst hp; rw [Poly.zero_add]; simp [Poly.val0, Poly.zero, listMinHead]
  · by_cases hq : q = Poly.zero
    · subst hq; rw [Poly.add_zero]; simp [Poly.val0, Poly.zero, listMinHead]
    · apply Poly.val0_ge hpq
      intro m hm
      rw [Poly.add_mem] at hm
      rcases hm with ⟨hmp, _⟩ | ⟨_, hmq⟩
      · exact Nat.le_trans (Nat.min_le_left _ _) (Poly.val0_le hmp)
      · exact Nat.le_trans (Nat.min_le_right _ _) (Poly.val0_le hmq)

theorem Poly.val0_shiftUp {p : Poly} (hp : p ≠ Poly.zero) : (Poly.shiftUp p).val0 = 0 := by
  rw [← Poly.eval0Shift_ne_zero_iff (Poly.shiftUp_ne_zero hp), Poly.eval0Shift_shiftUp]
  exact hp

theorem Poly.divT0_add (k : Nat) (p q : Poly)
    (hp : ∀ m ∈ p.terms, k ≤ m.headExp) (hq : ∀ m ∈ q.terms, k ≤ m.headExp)
    (hpq : ∀ m ∈ (Poly.add p q).terms, k ≤ m.headExp) :
    Poly.divT0 k (Poly.add p q) hpq = Poly.add (Poly.divT0 k p hp) (Poly.divT0 k q hq) := by
  apply Poly.mul_right_cancel (Poly.powT0_ne_zero k)
  rw [Poly.mul_comm _ (Poly.powT0 k), Poly.mul_powT0_divT0,
      Poly.right_distrib, Poly.mul_comm _ (Poly.powT0 k), Poly.mul_comm _ (Poly.powT0 k),
      Poly.mul_powT0_divT0, Poly.mul_powT0_divT0]

theorem Poly.divT0_mul (k1 k2 : Nat) (p q : Poly)
    (hp : ∀ m ∈ p.terms, k1 ≤ m.headExp) (hq : ∀ m ∈ q.terms, k2 ≤ m.headExp)
    (hpq : ∀ m ∈ (Poly.mul p q).terms, k1 + k2 ≤ m.headExp) :
    Poly.divT0 (k1 + k2) (Poly.mul p q) hpq = Poly.mul (Poly.divT0 k1 p hp) (Poly.divT0 k2 q hq) := by
  apply Poly.mul_right_cancel (Poly.powT0_ne_zero (k1 + k2))
  rw [Poly.mul_comm _ (Poly.powT0 (k1 + k2)), Poly.mul_powT0_divT0, ← Poly.powT0_add]
  have h1 := Poly.mul_powT0_divT0 k1 p hp
  have h2 := Poly.mul_powT0_divT0 k2 q hq
  calc Poly.mul p q
      = Poly.mul (Poly.mul (Poly.powT0 k1) (Poly.divT0 k1 p hp))
                 (Poly.mul (Poly.powT0 k2) (Poly.divT0 k2 q hq)) := by rw [h1, h2]
    _ = Poly.mul (Poly.powT0 k1) (Poly.mul (Poly.divT0 k1 p hp)
                 (Poly.mul (Poly.powT0 k2) (Poly.divT0 k2 q hq))) := Poly.mul_assoc _ _ _
    _ = Poly.mul (Poly.powT0 k1) (Poly.mul (Poly.mul (Poly.divT0 k1 p hp) (Poly.powT0 k2))
                 (Poly.divT0 k2 q hq)) := by rw [Poly.mul_assoc]
    _ = Poly.mul (Poly.powT0 k1) (Poly.mul (Poly.mul (Poly.powT0 k2) (Poly.divT0 k1 p hp))
                 (Poly.divT0 k2 q hq)) := by rw [Poly.mul_comm (Poly.divT0 k1 p hp) (Poly.powT0 k2)]
    _ = Poly.mul (Poly.powT0 k1) (Poly.mul (Poly.powT0 k2)
                 (Poly.mul (Poly.divT0 k1 p hp) (Poly.divT0 k2 q hq))) := by rw [Poly.mul_assoc]
    _ = Poly.mul (Poly.mul (Poly.powT0 k1) (Poly.powT0 k2))
                 (Poly.mul (Poly.divT0 k1 p hp) (Poly.divT0 k2 q hq)) := (Poly.mul_assoc _ _ _).symm
    _ = Poly.mul (Poly.mul (Poly.divT0 k1 p hp) (Poly.divT0 k2 q hq))
                 (Poly.mul (Poly.powT0 k1) (Poly.powT0 k2)) := Poly.mul_comm _ _

-- ============================================================================
-- Section 5: Field of Fractions K = Frac(Poly) and DVR V ⊆ K
-- ============================================================================

structure RawFrac where
  num : Poly
  den : Poly
  den_ne : den ≠ Poly.zero

def RawFrac.equiv (x y : RawFrac) : Prop :=
  Poly.mul x.num y.den = Poly.mul y.num x.den

theorem RawFrac.equiv_refl (x : RawFrac) : RawFrac.equiv x x := rfl

theorem RawFrac.equiv_symm {x y : RawFrac} (h : RawFrac.equiv x y) : RawFrac.equiv y x := h.symm

theorem RawFrac.equiv_trans {x y z : RawFrac}
    (h1 : RawFrac.equiv x y) (h2 : RawFrac.equiv y z) : RawFrac.equiv x z := by
  unfold RawFrac.equiv at *
  apply Poly.mul_right_cancel y.den_ne
  calc Poly.mul (Poly.mul x.num z.den) y.den
      = Poly.mul (Poly.mul x.num y.den) z.den := by
        rw [Poly.mul_assoc, Poly.mul_comm z.den y.den, ← Poly.mul_assoc]
    _ = Poly.mul (Poly.mul y.num x.den) z.den := by rw [h1]
    _ = Poly.mul (Poly.mul y.num z.den) x.den := by
        rw [Poly.mul_assoc, Poly.mul_comm x.den z.den, ← Poly.mul_assoc]
    _ = Poly.mul (Poly.mul z.num y.den) x.den := by rw [h2]
    _ = Poly.mul (Poly.mul z.num x.den) y.den := by
        rw [Poly.mul_assoc, Poly.mul_comm y.den x.den, ← Poly.mul_assoc]

instance rawFracSetoid : Setoid RawFrac where
  r := RawFrac.equiv
  iseqv := ⟨RawFrac.equiv_refl, RawFrac.equiv_symm, RawFrac.equiv_trans⟩

abbrev K : Type := Quotient rawFracSetoid

def K.mk (a b : Poly) (hb : b ≠ Poly.zero) : K := Quotient.mk rawFracSetoid ⟨a, b, hb⟩

def K.zero : K := K.mk Poly.zero Poly.one Poly.one_ne_zero
def K.one : K := K.mk Poly.one Poly.one Poly.one_ne_zero

theorem K.eq_iff {x y : RawFrac} :
    Quotient.mk rawFracSetoid x = Quotient.mk rawFracSetoid y ↔ RawFrac.equiv x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem K.one_ne_zero : K.one ≠ K.zero := by
  intro h
  have heq : RawFrac.equiv ⟨Poly.one, Poly.one, Poly.one_ne_zero⟩ ⟨Poly.zero, Poly.one, Poly.one_ne_zero⟩ :=
    K.eq_iff.mp h
  unfold RawFrac.equiv at heq
  rw [Poly.mul_one, Poly.zero_mul] at heq
  exact Poly.one_ne_zero heq

def K.add : K → K → K :=
  Quotient.lift₂
    (fun x y => K.mk (Poly.add (Poly.mul x.num y.den) (Poly.mul y.num x.den))
                     (Poly.mul x.den y.den) (Poly.mul_ne_zero x.den_ne y.den_ne))
    (by
      intro x1 y1 x2 y2 hx hy
      apply Quotient.sound
      change Poly.mul (Poly.add (Poly.mul x1.num y1.den) (Poly.mul y1.num x1.den)) (Poly.mul x2.den y2.den) =
             Poly.mul (Poly.add (Poly.mul x2.num y2.den) (Poly.mul y2.num x2.den)) (Poly.mul x1.den y1.den)
      rw [Poly.right_distrib, Poly.right_distrib]
      have h1 : Poly.mul (Poly.mul x1.num y1.den) (Poly.mul x2.den y2.den) =
                Poly.mul (Poly.mul x2.num y2.den) (Poly.mul x1.den y1.den) := by
        calc Poly.mul (Poly.mul x1.num y1.den) (Poly.mul x2.den y2.den)
            = Poly.mul (Poly.mul x1.num x2.den) (Poly.mul y1.den y2.den) := by
              rw [Poly.mul_assoc, ← Poly.mul_assoc y1.den, Poly.mul_comm y1.den x2.den,
                  Poly.mul_assoc x2.den, ← Poly.mul_assoc]
          _ = Poly.mul (Poly.mul x2.num x1.den) (Poly.mul y1.den y2.den) := by rw [hx]
          _ = Poly.mul (Poly.mul x2.num y2.den) (Poly.mul x1.den y1.den) := by
              rw [Poly.mul_assoc, ← Poly.mul_assoc x1.den, Poly.mul_comm (Poly.mul x1.den y1.den) y2.den,
                  ← Poly.mul_assoc]
      have h2 : Poly.mul (Poly.mul y1.num x1.den) (Poly.mul x2.den y2.den) =
                Poly.mul (Poly.mul y2.num x2.den) (Poly.mul x1.den y1.den) := by
        calc Poly.mul (Poly.mul y1.num x1.den) (Poly.mul x2.den y2.den)
            = Poly.mul (Poly.mul y1.num y2.den) (Poly.mul x1.den x2.den) := by
              rw [Poly.mul_assoc, ← Poly.mul_assoc x1.den, Poly.mul_comm (Poly.mul x1.den x2.den) y2.den,
                  ← Poly.mul_assoc]
          _ = Poly.mul (Poly.mul y2.num y1.den) (Poly.mul x1.den x2.den) := by rw [hy]
          _ = Poly.mul (Poly.mul y2.num x2.den) (Poly.mul x1.den y1.den) := by
              rw [Poly.mul_assoc, ← Poly.mul_assoc y1.den, Poly.mul_comm (Poly.mul y1.den x1.den) x2.den,
                  ← Poly.mul_assoc, Poly.mul_comm y1.den x1.den]
      rw [h1, h2])

def K.mul : K → K → K :=
  Quotient.lift₂
    (fun x y => K.mk (Poly.mul x.num y.num) (Poly.mul x.den y.den)
                     (Poly.mul_ne_zero x.den_ne y.den_ne))
    (by
      intro x1 y1 x2 y2 hx hy
      apply Quotient.sound
      change Poly.mul (Poly.mul x1.num y1.num) (Poly.mul x2.den y2.den) =
             Poly.mul (Poly.mul x2.num y2.num) (Poly.mul x1.den y1.den)
      calc Poly.mul (Poly.mul x1.num y1.num) (Poly.mul x2.den y2.den)
          = Poly.mul (Poly.mul x1.num x2.den) (Poly.mul y1.num y2.den) := by
            rw [Poly.mul_assoc, ← Poly.mul_assoc y1.num, Poly.mul_comm y1.num x2.den,
                Poly.mul_assoc x2.den, ← Poly.mul_assoc]
        _ = Poly.mul (Poly.mul x2.num x1.den) (Poly.mul y2.num y1.den) := by rw [hx, hy]
        _ = Poly.mul (Poly.mul x2.num y2.num) (Poly.mul x1.den y1.den) := by
            rw [Poly.mul_assoc, ← Poly.mul_assoc x1.den, Poly.mul_comm x1.den y2.num,
                Poly.mul_assoc y2.num, ← Poly.mul_assoc])

theorem K.add_comm (a b : K) : K.add a b = K.add b a := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.add (Poly.mul x.num y.den) (Poly.mul y.num x.den)) (Poly.mul y.den x.den) =
         Poly.mul (Poly.add (Poly.mul y.num x.den) (Poly.mul x.num y.den)) (Poly.mul x.den y.den)
  rw [Poly.add_comm (Poly.mul x.num y.den), Poly.mul_comm y.den x.den]

theorem K.add_assoc (a b c : K) : K.add (K.add a b) c = K.add a (K.add b c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.add (Poly.mul (Poly.add (Poly.mul x.num y.den) (Poly.mul y.num x.den)) z.den)
                            (Poly.mul z.num (Poly.mul x.den y.den)))
                  (Poly.mul x.den (Poly.mul y.den z.den)) =
         Poly.mul (Poly.add (Poly.mul x.num (Poly.mul y.den z.den))
                            (Poly.mul (Poly.add (Poly.mul y.num z.den) (Poly.mul z.num y.den)) x.den))
                  (Poly.mul (Poly.mul x.den y.den) z.den)
  rw [Poly.mul_assoc x.den y.den z.den]
  congr 1
  rw [Poly.right_distrib, Poly.right_distrib, Poly.mul_assoc, Poly.mul_assoc,
      Poly.mul_assoc, Poly.mul_assoc, Poly.add_assoc]
  congr 1
  congr 1
  · rw [Poly.mul_comm z.den x.den]
  · rw [Poly.mul_comm x.den y.den]

theorem K.zero_add (a : K) : K.add K.zero a = a := by
  refine Quotient.inductionOn a (fun x => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.add (Poly.mul Poly.zero x.den) (Poly.mul x.num Poly.one)) x.den =
         Poly.mul x.num (Poly.mul Poly.one x.den)
  rw [Poly.zero_mul, Poly.zero_add, Poly.mul_one, Poly.one_mul]

theorem K.add_zero (a : K) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem K.add_self (a : K) : K.add a a = K.zero := by
  refine Quotient.inductionOn a (fun x => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.add (Poly.mul x.num x.den) (Poly.mul x.num x.den)) Poly.one =
         Poly.mul Poly.zero (Poly.mul x.den x.den)
  rw [Poly.add_self, Poly.zero_mul, Poly.zero_mul]

theorem K.mul_comm (a b : K) : K.mul a b = K.mul b a := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.mul x.num y.num) (Poly.mul y.den x.den) =
         Poly.mul (Poly.mul y.num x.num) (Poly.mul x.den y.den)
  rw [Poly.mul_comm x.num y.num, Poly.mul_comm y.den x.den]

theorem K.mul_assoc (a b c : K) : K.mul (K.mul a b) c = K.mul a (K.mul b c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.mul (Poly.mul x.num y.num) z.num) (Poly.mul x.den (Poly.mul y.den z.den)) =
         Poly.mul (Poly.mul x.num (Poly.mul y.num z.num)) (Poly.mul (Poly.mul x.den y.den) z.den)
  rw [Poly.mul_assoc x.num y.num z.num, Poly.mul_assoc x.den y.den z.den]

theorem K.one_mul (a : K) : K.mul K.one a = a := by
  refine Quotient.inductionOn a (fun x => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.mul Poly.one x.num) x.den = Poly.mul x.num (Poly.mul Poly.one x.den)
  rw [Poly.one_mul, Poly.one_mul]

theorem K.mul_one (a : K) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem K.left_distrib (a b c : K) : K.mul a (K.add b c) = K.add (K.mul a b) (K.mul a c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.mul x.num (Poly.add (Poly.mul y.num z.den) (Poly.mul z.num y.den)))
                  (Poly.mul (Poly.mul x.den y.den) (Poly.mul x.den z.den)) =
         Poly.mul (Poly.add (Poly.mul (Poly.mul x.num y.num) (Poly.mul x.den z.den))
                            (Poly.mul (Poly.mul x.num z.num) (Poly.mul x.den y.den)))
                  (Poly.mul x.den (Poly.mul y.den z.den))
  rw [Poly.left_distrib, Poly.right_distrib, Poly.right_distrib]
  congr 1
  · calc Poly.mul (Poly.mul x.num (Poly.mul y.num z.den)) (Poly.mul (Poly.mul x.den y.den) (Poly.mul x.den z.den))
        = Poly.mul (Poly.mul (Poly.mul x.num y.num) z.den) (Poly.mul (Poly.mul x.den z.den) (Poly.mul x.den y.den)) := by
          rw [Poly.mul_assoc x.num y.num z.den, Poly.mul_comm (Poly.mul x.den y.den)]
      _ = Poly.mul (Poly.mul (Poly.mul x.num y.num) (Poly.mul x.den z.den)) (Poly.mul z.den (Poly.mul x.den y.den)) := by
          rw [Poly.mul_assoc, ← Poly.mul_assoc z.den, Poly.mul_comm z.den (Poly.mul x.den z.den),
              Poly.mul_assoc (Poly.mul x.den z.den), ← Poly.mul_assoc]
      _ = Poly.mul (Poly.mul (Poly.mul x.num y.num) (Poly.mul x.den z.den)) (Poly.mul x.den (Poly.mul y.den z.den)) := by
          congr 1; rw [Poly.mul_comm z.den, Poly.mul_assoc]
  · calc Poly.mul (Poly.mul x.num (Poly.mul z.num y.den)) (Poly.mul (Poly.mul x.den y.den) (Poly.mul x.den z.den))
        = Poly.mul (Poly.mul (Poly.mul x.num z.num) y.den) (Poly.mul (Poly.mul x.den y.den) (Poly.mul x.den z.den)) := by
          rw [Poly.mul_assoc x.num z.num y.den]
      _ = Poly.mul (Poly.mul (Poly.mul x.num z.num) (Poly.mul x.den y.den)) (Poly.mul y.den (Poly.mul x.den z.den)) := by
          rw [Poly.mul_assoc, ← Poly.mul_assoc y.den, Poly.mul_comm y.den (Poly.mul x.den y.den),
              Poly.mul_assoc (Poly.mul x.den y.den), ← Poly.mul_assoc]
      _ = Poly.mul (Poly.mul (Poly.mul x.num z.num) (Poly.mul x.den y.den)) (Poly.mul x.den (Poly.mul y.den z.den)) := by
          congr 1; rw [← Poly.mul_assoc y.den, Poly.mul_comm y.den x.den, Poly.mul_assoc]

theorem K.right_distrib (a b c : K) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem K.zero_mul (a : K) : K.mul K.zero a = K.zero := by
  refine Quotient.inductionOn a (fun x => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.mul Poly.zero x.num) Poly.one = Poly.mul Poly.zero (Poly.mul Poly.one x.den)
  rw [Poly.zero_mul, Poly.zero_mul, Poly.zero_mul]

theorem K.mul_zero (a : K) : K.mul a K.zero = K.zero := by
  rw [K.mul_comm, K.zero_mul]

theorem K.eq_zero_iff (x : RawFrac) :
    Quotient.mk rawFracSetoid x = K.zero ↔ x.num = Poly.zero := by
  unfold K.zero K.mk
  rw [K.eq_iff]
  change Poly.mul x.num Poly.one = Poly.mul Poly.zero x.den ↔ x.num = Poly.zero
  rw [Poly.mul_one, Poly.zero_mul]

theorem K.exists_inv {a : K} (ha : a ≠ K.zero) : ∃ b : K, K.mul a b = K.one := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hnum : x.num ≠ Poly.zero := fun h => hx ((K.eq_zero_iff x).mpr h)
  refine ⟨K.mk x.den x.num hnum, ?_⟩
  apply Quotient.sound
  change Poly.mul (Poly.mul x.num x.den) Poly.one = Poly.mul Poly.one (Poly.mul x.den x.num)
  rw [Poly.mul_one, Poly.one_mul, Poly.mul_comm]

-- The t_0-adic discrete valuation ring V ⊆ K
def RawFrac.inV (x : RawFrac) : Prop :=
  x.num = Poly.zero ∨ x.den.val0 ≤ x.num.val0

theorem RawFrac.inV_congr {x y : RawFrac} (h : RawFrac.equiv x y) :
    x.inV ↔ y.inV := by
  unfold RawFrac.inV RawFrac.equiv at *
  constructor
  · rintro (hx0 | hle)
    · left
      rw [hx0, Poly.zero_mul] at h
      apply Classical.byContradiction
      intro hy0
      exact Poly.mul_ne_zero hy0 x.den_ne h.symm
    · by_cases hy0 : y.num = Poly.zero
      · exact Or.inl hy0
      · right
        have hx0 : x.num ≠ Poly.zero := by
          intro hx; rw [hx, Poly.zero_mul] at h
          exact Poly.mul_ne_zero hy0 x.den_ne h.symm
        have hv1 := Poly.val0_mul hx0 y.den_ne
        have hv2 := Poly.val0_mul hy0 x.den_ne
        rw [h] at hv1
        omega
  · rintro (hy0 | hle)
    · left
      rw [hy0, Poly.zero_mul] at h
      apply Classical.byContradiction
      intro hx0
      exact Poly.mul_ne_zero hx0 y.den_ne h
    · by_cases hx0 : x.num = Poly.zero
      · exact Or.inl hx0
      · right
        have hy0 : y.num ≠ Poly.zero := by
          intro hy; rw [hy, Poly.zero_mul] at h
          exact Poly.mul_ne_zero hx0 y.den_ne h
        have hv1 := Poly.val0_mul hx0 y.den_ne
        have hv2 := Poly.val0_mul hy0 x.den_ne
        rw [h] at hv1
        omega

abbrev InV : K → Prop :=
  Quotient.lift RawFrac.inV (fun _ _ h => propext (RawFrac.inV_congr h))

abbrev V : Type := { x : K // InV x }

theorem V.ext {x y : V} (h : x.val = y.val) : x = y := Subtype.ext h

def V.zero : V := ⟨K.zero, Or.inl rfl⟩
def V.one : V := ⟨K.one, Or.inr (Nat.le_refl _)⟩

theorem InV.add {a b : K} (ha : InV a) (hb : InV b) : InV (K.add a b) := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  change RawFrac.inV ⟨Poly.add (Poly.mul x.num y.den) (Poly.mul y.num x.den),
                      Poly.mul x.den y.den, Poly.mul_ne_zero x.den_ne y.den_ne⟩
  unfold RawFrac.inV at hx hy ⊢
  dsimp only
  by_cases hsum : Poly.add (Poly.mul x.num y.den) (Poly.mul y.num x.den) = Poly.zero
  · exact Or.inl hsum
  · right
    have hden_v := Poly.val0_mul x.den_ne y.den_ne
    rw [hden_v]
    rcases hx with hx0 | hxv
    · rw [hx0, Poly.zero_mul, Poly.zero_add] at hsum ⊢
      rcases hy with hy0 | hyv
      · rw [hy0, Poly.zero_mul] at hsum; exact False.elim (hsum rfl)
      · have hyne : y.num ≠ Poly.zero := by
          intro hy; rw [hy, Poly.zero_mul] at hsum; exact hsum rfl
        rw [Poly.val0_mul hyne x.den_ne]; omega
    · rcases hy with hy0 | hyv
      · rw [hy0, Poly.zero_mul, Poly.add_zero] at hsum ⊢
        have hxne : x.num ≠ Poly.zero := by
          intro hx; rw [hx, Poly.zero_mul] at hsum; exact hsum rfl
        rw [Poly.val0_mul hxne y.den_ne]; omega
      · by_cases hx0 : x.num = Poly.zero
        · rw [hx0, Poly.zero_mul, Poly.zero_add] at hsum ⊢
          have hyne : y.num ≠ Poly.zero := by
            intro hy; rw [hy, Poly.zero_mul] at hsum; exact hsum rfl
          rw [Poly.val0_mul hyne x.den_ne]; omega
        · by_cases hy0 : y.num = Poly.zero
          · rw [hy0, Poly.zero_mul, Poly.add_zero] at hsum ⊢
            rw [Poly.val0_mul hx0 y.den_ne]; omega
          · have hmin := Poly.val0_add_ge hsum
            have hv1 := Poly.val0_mul hx0 y.den_ne
            have hv2 := Poly.val0_mul hy0 x.den_ne
            omega

theorem InV.mul {a b : K} (ha : InV a) (hb : InV b) : InV (K.mul a b) := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  change RawFrac.inV ⟨Poly.mul x.num y.num, Poly.mul x.den y.den,
                      Poly.mul_ne_zero x.den_ne y.den_ne⟩
  unfold RawFrac.inV at hx hy ⊢
  rcases hx with hx0 | hxv
  · left; rw [hx0, Poly.zero_mul]
  · rcases hy with hy0 | hyv
    · left; rw [hy0, Poly.mul_zero]
    · by_cases hx0 : x.num = Poly.zero
      · left; rw [hx0, Poly.zero_mul]
      · by_cases hy0 : y.num = Poly.zero
        · left; rw [hy0, Poly.mul_zero]
        · right
          rw [Poly.val0_mul hx0 hy0, Poly.val0_mul x.den_ne y.den_ne]
          omega

def V.add (x y : V) : V := ⟨K.add x.val y.val, InV.add x.property y.property⟩
def V.mul (x y : V) : V := ⟨K.mul x.val y.val, InV.mul x.property y.property⟩

-- Inclusion rho : V ↪ K (literally Subtype.val!)
def rho (x : V) : K := x.val

theorem rho_zero : rho V.zero = K.zero := rfl
theorem rho_one : rho V.one = K.one := rfl
theorem rho_add (x y : V) : rho (V.add x y) = K.add (rho x) (rho y) := rfl
theorem rho_mul (x y : V) : rho (V.mul x y) = K.mul (rho x) (rho y) := rfl
theorem rho_injective {x y : V} (h : rho x = rho y) : x = y := Subtype.ext h

-- Residue homomorphism pi : V ↠ K
noncomputable def rawPi (x : RawFrac) (hx : x.inV) : K :=
  open Classical in
  if h0 : x.num = Poly.zero then K.zero
  else
    let k := x.den.val0
    have hden_k : ∀ m ∈ x.den.terms, k ≤ m.headExp := fun _ hm => Poly.val0_le hm
    have hnum_k : ∀ m ∈ x.num.terms, k ≤ m.headExp := by
      intro m hm
      rcases hx with hx0 | hle
      · exact False.elim (h0 hx0)
      · exact Nat.le_trans hle (Poly.val0_le hm)
    have hden'_ne : Poly.divT0 k x.den hden_k ≠ Poly.zero := Poly.divT0_ne_zero x.den_ne hden_k
    have hden'_v0 : (Poly.divT0 k x.den hden_k).val0 = 0 := by
      rw [Poly.val0_divT0 x.den_ne hden_k]; omega
    have hev_ne : Poly.eval0Shift (Poly.divT0 k x.den hden_k) ≠ Poly.zero :=
      (Poly.eval0Shift_ne_zero_iff hden'_ne).mpr hden'_v0
    K.mk (Poly.eval0Shift (Poly.divT0 k x.num hnum_k))
         (Poly.eval0Shift (Poly.divT0 k x.den hden_k)) hev_ne

theorem rawPi_congr {x y : RawFrac} (h : RawFrac.equiv x y) (hx : x.inV) (hy : y.inV) :
    rawPi x hx = rawPi y hy := by
  unfold rawPi
  by_cases hx0 : x.num = Poly.zero
  · have hy0 : y.num = Poly.zero := by
      unfold RawFrac.equiv at h
      rw [hx0, Poly.zero_mul] at h
      apply Classical.byContradiction
      intro hne; exact Poly.mul_ne_zero hne x.den_ne h.symm
    simp only [hx0, hy0, ↓reduceDIte]
  · have hy0 : y.num ≠ Poly.zero := by
      intro hyz; unfold RawFrac.equiv at h
      rw [hyz, Poly.zero_mul] at h
      exact Poly.mul_ne_zero hx0 y.den_ne h
    simp only [hx0, hy0, ↓reduceDIte]
    apply Quotient.sound
    change Poly.mul (Poly.eval0Shift _) (Poly.eval0Shift _) =
           Poly.mul (Poly.eval0Shift _) (Poly.eval0Shift _)
    rw [← Poly.eval0Shift_mul, ← Poly.eval0Shift_mul]
    congr 1
    have hxy_ge : ∀ m ∈ (Poly.mul x.num y.den).terms, x.den.val0 + y.den.val0 ≤ m.headExp := by
      intro m hm
      rcases Poly.mulList_mem_exists hm with ⟨a, ha, b, hb, rfl⟩
      have hget : (Mon.mul a b).headExp = a.headExp + b.headExp := Mon.mul_getD a b 0
      have hv1 : x.den.val0 ≤ a.headExp := by
        rcases hx with h0' | hle; · exact False.elim (hx0 h0')
        · exact Nat.le_trans hle (Poly.val0_le ha)
      have hv2 : y.den.val0 ≤ b.headExp := Poly.val0_le hb
      omega
    have hyx_ge : ∀ m ∈ (Poly.mul y.num x.den).terms, y.den.val0 + x.den.val0 ≤ m.headExp := by
      intro m hm
      rcases Poly.mulList_mem_exists hm with ⟨a, ha, b, hb, rfl⟩
      have hget : (Mon.mul a b).headExp = a.headExp + b.headExp := Mon.mul_getD a b 0
      have hv1 : y.den.val0 ≤ a.headExp := by
        rcases hy with h0' | hle; · exact False.elim (hy0 h0')
        · exact Nat.le_trans hle (Poly.val0_le ha)
      have hv2 : x.den.val0 ≤ b.headExp := Poly.val0_le hb
      omega
    rw [← Poly.divT0_mul (hpq := hxy_ge), ← Poly.divT0_mul (hpq := hyx_ge)]
    apply Poly.mul_right_cancel (Poly.powT0_ne_zero (x.den.val0 + y.den.val0))
    rw [Poly.mul_comm _ (Poly.powT0 _), Poly.mul_powT0_divT0,
        Poly.mul_comm _ (Poly.powT0 _)]
    have hpow : Poly.powT0 (x.den.val0 + y.den.val0) = Poly.powT0 (y.den.val0 + x.den.val0) := by
      rw [Nat.add_comm]
    rw [hpow, Poly.mul_powT0_divT0]
    exact h

noncomputable def pi (x : V) : K :=
  open Classical in
  Quotient.liftOn x.val
    (fun r => if h : r.inV then rawPi r h else K.zero)
    (fun r1 r2 heq => by
      by_cases h1 : r1.inV
      · have h2 : r2.inV := (RawFrac.inV_congr heq).mp h1
        simp only [h1, h2, ↓reduceDIte]
        exact rawPi_congr heq h1 h2
      · have h2 : ¬ r2.inV := fun h => h1 ((RawFrac.inV_congr heq).mpr h)
        simp only [h1, h2, ↓reduceDIte])

theorem pi_mk (r : RawFrac) (hr : r.inV) :
    pi ⟨Quotient.mk rawFracSetoid r, hr⟩ = rawPi r hr := by
  unfold pi
  change (open Classical in if h : r.inV then rawPi r h else K.zero) = rawPi r hr
  simp only [hr, ↓reduceDIte]

theorem pi_mk_inV (r : RawFrac) (hr : InV (Quotient.mk rawFracSetoid r)) :
    pi ⟨Quotient.mk rawFracSetoid r, hr⟩ = rawPi r hr :=
  pi_mk r hr

theorem pi_zero : pi V.zero = K.zero :=
  (pi_mk ⟨Poly.zero, Poly.one, Poly.one_ne_zero⟩ (Or.inl rfl)).trans (by simp [rawPi])

theorem pi_one : pi V.one = K.one := by
  refine (pi_mk ⟨Poly.one, Poly.one, Poly.one_ne_zero⟩ (Or.inr (Nat.le_refl _))).trans ?_
  unfold rawPi
  simp only [Poly.one_ne_zero, ↓reduceDIte]
  apply Quotient.sound
  change Poly.mul (Poly.eval0Shift _) Poly.one = Poly.mul Poly.one (Poly.eval0Shift _)
  rw [Poly.mul_one, Poly.one_mul]

theorem pi_add (x y : V) : pi (V.add x y) = K.add (pi x) (pi y) := by
  rcases x with ⟨ax, hx⟩
  rcases y with ⟨ay, hy⟩
  refine Quotient.inductionOn₂ ax ay (fun r1 r2 hr1 hr2 => ?_) hx hy
  have hsum_inV : (⟨Poly.add (Poly.mul r1.num r2.den) (Poly.mul r2.num r1.den),
                    Poly.mul r1.den r2.den, Poly.mul_ne_zero r1.den_ne r2.den_ne⟩ : RawFrac).inV :=
    InV.add hr1 hr2
  change pi ⟨Quotient.mk rawFracSetoid ⟨Poly.add (Poly.mul r1.num r2.den) (Poly.mul r2.num r1.den),
             Poly.mul r1.den r2.den, Poly.mul_ne_zero r1.den_ne r2.den_ne⟩, hsum_inV⟩ =
         K.add (pi ⟨Quotient.mk rawFracSetoid r1, hr1⟩) (pi ⟨Quotient.mk rawFracSetoid r2, hr2⟩)
  rw [pi_mk, pi_mk_inV, pi_mk_inV]
  by_cases h1 : r1.num = Poly.zero
  · have hpi1 : rawPi r1 hr1 = K.zero := by unfold rawPi; simp only [h1, ↓reduceDIte]
    rw [hpi1, K.zero_add]
    apply rawPi_congr
    unfold RawFrac.equiv; dsimp only
    rw [h1, Poly.zero_mul, Poly.zero_add, Poly.mul_assoc, Poly.mul_comm r1.den r2.den]
  · by_cases h2 : r2.num = Poly.zero
    · have hpi2 : rawPi r2 hr2 = K.zero := by unfold rawPi; simp only [h2, ↓reduceDIte]
      rw [hpi2, K.add_zero]
      apply rawPi_congr
      unfold RawFrac.equiv; dsimp only
      rw [h2, Poly.zero_mul, Poly.add_zero, Poly.mul_assoc, Poly.mul_comm r2.den r1.den]
    · by_cases hsum : Poly.add (Poly.mul r1.num r2.den) (Poly.mul r2.num r1.den) = Poly.zero
      · have hpi_sum : rawPi ⟨Poly.add (Poly.mul r1.num r2.den) (Poly.mul r2.num r1.den),
                              Poly.mul r1.den r2.den, Poly.mul_ne_zero r1.den_ne r2.den_ne⟩ hsum_inV = K.zero := by
          unfold rawPi; dsimp only; simp only [hsum, ↓reduceDIte]
        rw [hpi_sum]
        have heq : RawFrac.equiv r1 r2 := by
          unfold RawFrac.equiv
          have hadd := congrArg (fun z => Poly.add z (Poly.mul r2.num r1.den)) hsum
          rw [Poly.add_assoc, Poly.add_self, Poly.add_zero, Poly.zero_add] at hadd
          exact hadd
        rw [rawPi_congr heq hr1 hr2, K.add_self]
      · unfold rawPi
        dsimp only
        simp only [h1, h2, hsum, ↓reduceDIte]
        apply Quotient.sound
        change Poly.mul (Poly.eval0Shift _) (Poly.mul (Poly.eval0Shift _) (Poly.eval0Shift _)) =
               Poly.mul (Poly.add (Poly.mul (Poly.eval0Shift _) (Poly.eval0Shift _))
                                  (Poly.mul (Poly.eval0Shift _) (Poly.eval0Shift _)))
                        (Poly.eval0Shift _)
        rw [← Poly.eval0Shift_mul, ← Poly.eval0Shift_mul, ← Poly.eval0Shift_mul,
            ← Poly.eval0Shift_mul, ← Poly.eval0Shift_add, ← Poly.eval0Shift_mul]
        congr 1
        have hden_v : (Poly.mul r1.den r2.den).val0 = r1.den.val0 + r2.den.val0 :=
          Poly.val0_mul r1.den_ne r2.den_ne
        have hr1' : r1.inV := hr1
        have hr2' : r2.inV := hr2
        apply Poly.mul_right_cancel (Poly.powT0_ne_zero ((r1.den.val0 + r2.den.val0) + (r1.den.val0 + r2.den.val0)))
        have h1n := Poly.mul_powT0_divT0 r1.den.val0 r1.num
          (fun _ hm => hr1'.elim (fun hz => False.elim (h1 hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm)))
        have h2n := Poly.mul_powT0_divT0 r2.den.val0 r2.num
          (fun _ hm => hr2'.elim (fun hz => False.elim (h2 hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm)))
        have h1d := Poly.mul_powT0_divT0 r1.den.val0 r1.den (fun _ hm => Poly.val0_le hm)
        have h2d := Poly.mul_powT0_divT0 r2.den.val0 r2.den (fun _ hm => Poly.val0_le hm)
        have hpow_den : Poly.powT0 (r1.den.val0 + r2.den.val0) = Poly.powT0 (Poly.mul r1.den r2.den).val0 := by
          rw [hden_v]
        have h12sum : Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0))
            (Poly.divT0 (Poly.mul r1.den r2.den).val0
              (Poly.add (Poly.mul r1.num r2.den) (Poly.mul r2.num r1.den))
              (fun _ hm => hsum_inV.elim (fun hz => False.elim (hsum hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm)))) =
            Poly.add (Poly.mul r1.num r2.den) (Poly.mul r2.num r1.den) := by
          rw [hpow_den]; exact Poly.mul_powT0_divT0 _ _ _
        have h12d : Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0))
            (Poly.divT0 (Poly.mul r1.den r2.den).val0 (Poly.mul r1.den r2.den) (fun _ hm => Poly.val0_le hm)) =
            Poly.mul r1.den r2.den := by
          rw [hpow_den]; exact Poly.mul_powT0_divT0 _ _ _
        have h23 : Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0))
            (Poly.mul (Poly.divT0 r1.den.val0 r1.den (fun _ hm => Poly.val0_le hm))
                      (Poly.divT0 r2.den.val0 r2.den (fun _ hm => Poly.val0_le hm))) =
            Poly.mul r1.den r2.den := by
          rw [← Poly.powT0_add, Poly.mul_assoc, ← Poly.mul_assoc (Poly.powT0 r2.den.val0),
              Poly.mul_comm (Poly.powT0 r2.den.val0), Poly.mul_assoc, ← Poly.mul_assoc, h1d, h2d]
        have hterm1 : Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0))
            (Poly.mul (Poly.divT0 r1.den.val0 r1.num
                        (fun _ hm => hr1'.elim (fun hz => False.elim (h1 hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm))))
                      (Poly.divT0 r2.den.val0 r2.den (fun _ hm => Poly.val0_le hm))) =
            Poly.mul r1.num r2.den := by
          rw [← Poly.powT0_add, Poly.mul_assoc, ← Poly.mul_assoc (Poly.powT0 r2.den.val0),
              Poly.mul_comm (Poly.powT0 r2.den.val0), Poly.mul_assoc, ← Poly.mul_assoc, h1n, h2d]
        have hterm2 : Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0))
            (Poly.mul (Poly.divT0 r2.den.val0 r2.num
                        (fun _ hm => hr2'.elim (fun hz => False.elim (h2 hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm))))
                      (Poly.divT0 r1.den.val0 r1.den (fun _ hm => Poly.val0_le hm))) =
            Poly.mul r2.num r1.den := by
          rw [Nat.add_comm r1.den.val0 r2.den.val0, ← Poly.powT0_add, Poly.mul_assoc,
              ← Poly.mul_assoc (Poly.powT0 r1.den.val0),
              Poly.mul_comm (Poly.powT0 r1.den.val0), Poly.mul_assoc, ← Poly.mul_assoc, h2n, h1d]
        rw [← Poly.powT0_add]
        have hmul4 : ∀ a b c d : Poly,
            Poly.mul (Poly.mul a b) (Poly.mul c d) = Poly.mul (Poly.mul a c) (Poly.mul b d) := by
          intro a b c d
          rw [Poly.mul_assoc, ← Poly.mul_assoc b, Poly.mul_comm b c, Poly.mul_assoc c, ← Poly.mul_assoc]
        have hL : Poly.mul (Poly.mul (Poly.divT0 (Poly.mul r1.den r2.den).val0
                    (Poly.add (Poly.mul r1.num r2.den) (Poly.mul r2.num r1.den))
                    (fun _ hm => hsum_inV.elim (fun hz => False.elim (hsum hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm))))
                    (Poly.mul (Poly.divT0 r1.den.val0 r1.den (fun _ hm => Poly.val0_le hm))
                              (Poly.divT0 r2.den.val0 r2.den (fun _ hm => Poly.val0_le hm))))
                    (Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0)) (Poly.powT0 (r1.den.val0 + r2.den.val0))) =
                  Poly.mul (Poly.add (Poly.mul r1.num r2.den) (Poly.mul r2.num r1.den))
                           (Poly.mul r1.den r2.den) := by
          rw [Poly.mul_comm _ (Poly.mul (Poly.powT0 _) (Poly.powT0 _)), hmul4, h12sum, h23]
        have hR : Poly.mul (Poly.mul (Poly.add
                    (Poly.mul (Poly.divT0 r1.den.val0 r1.num
                                (fun _ hm => hr1'.elim (fun hz => False.elim (h1 hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm))))
                              (Poly.divT0 r2.den.val0 r2.den (fun _ hm => Poly.val0_le hm)))
                    (Poly.mul (Poly.divT0 r2.den.val0 r2.num
                                (fun _ hm => hr2'.elim (fun hz => False.elim (h2 hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm))))
                              (Poly.divT0 r1.den.val0 r1.den (fun _ hm => Poly.val0_le hm))))
                    (Poly.divT0 (Poly.mul r1.den r2.den).val0 (Poly.mul r1.den r2.den) (fun _ hm => Poly.val0_le hm)))
                    (Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0)) (Poly.powT0 (r1.den.val0 + r2.den.val0))) =
                  Poly.mul (Poly.add (Poly.mul r1.num r2.den) (Poly.mul r2.num r1.den))
                           (Poly.mul r1.den r2.den) := by
          rw [Poly.mul_comm _ (Poly.mul (Poly.powT0 _) (Poly.powT0 _)), hmul4,
              Poly.left_distrib, hterm1, hterm2, h12d]
        rw [hL, hR]

theorem pi_mul (x y : V) : pi (V.mul x y) = K.mul (pi x) (pi y) := by
  rcases x with ⟨ax, hx⟩
  rcases y with ⟨ay, hy⟩
  refine Quotient.inductionOn₂ ax ay (fun r1 r2 hr1 hr2 => ?_) hx hy
  have hmul_inV : (⟨Poly.mul r1.num r2.num, Poly.mul r1.den r2.den,
                    Poly.mul_ne_zero r1.den_ne r2.den_ne⟩ : RawFrac).inV :=
    InV.mul hr1 hr2
  change pi ⟨Quotient.mk rawFracSetoid ⟨Poly.mul r1.num r2.num, Poly.mul r1.den r2.den,
             Poly.mul_ne_zero r1.den_ne r2.den_ne⟩, hmul_inV⟩ =
         K.mul (pi ⟨Quotient.mk rawFracSetoid r1, hr1⟩) (pi ⟨Quotient.mk rawFracSetoid r2, hr2⟩)
  rw [pi_mk, pi_mk_inV, pi_mk_inV]
  by_cases h1 : r1.num = Poly.zero
  · unfold rawPi; dsimp only; simp only [h1, Poly.zero_mul, ↓reduceDIte, K.zero_mul]
  · by_cases h2 : r2.num = Poly.zero
    · unfold rawPi; dsimp only; simp only [h2, Poly.mul_zero, ↓reduceDIte, K.mul_zero]
    · have hmul_ne : Poly.mul r1.num r2.num ≠ Poly.zero := Poly.mul_ne_zero h1 h2
      unfold rawPi; dsimp only; simp only [h1, h2, hmul_ne, ↓reduceDIte]
      apply Quotient.sound
      change Poly.mul (Poly.eval0Shift _) (Poly.mul (Poly.eval0Shift _) (Poly.eval0Shift _)) =
             Poly.mul (Poly.mul (Poly.eval0Shift _) (Poly.eval0Shift _)) (Poly.eval0Shift _)
      rw [← Poly.eval0Shift_mul, ← Poly.eval0Shift_mul, ← Poly.eval0Shift_mul, ← Poly.eval0Shift_mul]
      congr 1
      have hden_v : (Poly.mul r1.den r2.den).val0 = r1.den.val0 + r2.den.val0 :=
        Poly.val0_mul r1.den_ne r2.den_ne
      have hr1' : r1.inV := hr1
      have hr2' : r2.inV := hr2
      have hpow_den : Poly.powT0 (r1.den.val0 + r2.den.val0) = Poly.powT0 (Poly.mul r1.den r2.den).val0 := by
        rw [hden_v]
      apply Poly.mul_right_cancel (Poly.powT0_ne_zero ((r1.den.val0 + r2.den.val0) + (r1.den.val0 + r2.den.val0)))
      have h1n := Poly.mul_powT0_divT0 r1.den.val0 r1.num
        (fun _ hm => hr1'.elim (fun hz => False.elim (h1 hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm)))
      have h2n := Poly.mul_powT0_divT0 r2.den.val0 r2.num
        (fun _ hm => hr2'.elim (fun hz => False.elim (h2 hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm)))
      have h1d := Poly.mul_powT0_divT0 r1.den.val0 r1.den (fun _ hm => Poly.val0_le hm)
      have h2d := Poly.mul_powT0_divT0 r2.den.val0 r2.den (fun _ hm => Poly.val0_le hm)
      have h12n : Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0))
          (Poly.divT0 (Poly.mul r1.den r2.den).val0 (Poly.mul r1.num r2.num)
            (fun _ hm => hmul_inV.elim (fun hz => False.elim (hmul_ne hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm)))) =
          Poly.mul r1.num r2.num := by
        rw [hpow_den]; exact Poly.mul_powT0_divT0 _ _ _
      have h12d : Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0))
          (Poly.divT0 (Poly.mul r1.den r2.den).val0 (Poly.mul r1.den r2.den) (fun _ hm => Poly.val0_le hm)) =
          Poly.mul r1.den r2.den := by
        rw [hpow_den]; exact Poly.mul_powT0_divT0 _ _ _
      have h12d_prod : Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0))
          (Poly.mul (Poly.divT0 r1.den.val0 r1.den (fun _ hm => Poly.val0_le hm))
                    (Poly.divT0 r2.den.val0 r2.den (fun _ hm => Poly.val0_le hm))) =
          Poly.mul r1.den r2.den := by
        rw [← Poly.powT0_add, Poly.mul_assoc, ← Poly.mul_assoc (Poly.powT0 r2.den.val0),
            Poly.mul_comm (Poly.powT0 r2.den.val0), Poly.mul_assoc, ← Poly.mul_assoc, h1d, h2d]
      have h12n_prod : Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0))
          (Poly.mul (Poly.divT0 r1.den.val0 r1.num
                      (fun _ hm => hr1'.elim (fun hz => False.elim (h1 hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm))))
                    (Poly.divT0 r2.den.val0 r2.num
                      (fun _ hm => hr2'.elim (fun hz => False.elim (h2 hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm))))) =
          Poly.mul r1.num r2.num := by
        rw [← Poly.powT0_add, Poly.mul_assoc, ← Poly.mul_assoc (Poly.powT0 r2.den.val0),
            Poly.mul_comm (Poly.powT0 r2.den.val0), Poly.mul_assoc, ← Poly.mul_assoc, h1n, h2n]
      rw [← Poly.powT0_add]
      have hmul4 : ∀ a b c d : Poly,
          Poly.mul (Poly.mul a b) (Poly.mul c d) = Poly.mul (Poly.mul a c) (Poly.mul b d) := by
        intro a b c d
        rw [Poly.mul_assoc, ← Poly.mul_assoc b, Poly.mul_comm b c, Poly.mul_assoc c, ← Poly.mul_assoc]
      have hL : Poly.mul (Poly.mul (Poly.divT0 (Poly.mul r1.den r2.den).val0 (Poly.mul r1.num r2.num)
                    (fun _ hm => hmul_inV.elim (fun hz => False.elim (hmul_ne hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm))))
                  (Poly.mul (Poly.divT0 r1.den.val0 r1.den (fun _ hm => Poly.val0_le hm))
                            (Poly.divT0 r2.den.val0 r2.den (fun _ hm => Poly.val0_le hm))))
                  (Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0)) (Poly.powT0 (r1.den.val0 + r2.den.val0))) =
                Poly.mul (Poly.mul r1.num r2.num) (Poly.mul r1.den r2.den) := by
        rw [Poly.mul_comm _ (Poly.mul (Poly.powT0 _) (Poly.powT0 _)), hmul4, h12n, h12d_prod]
      have hR : Poly.mul (Poly.mul (Poly.mul
                    (Poly.divT0 r1.den.val0 r1.num
                      (fun _ hm => hr1'.elim (fun hz => False.elim (h1 hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm))))
                    (Poly.divT0 r2.den.val0 r2.num
                      (fun _ hm => hr2'.elim (fun hz => False.elim (h2 hz)) (fun hle => Nat.le_trans hle (Poly.val0_le hm)))))
                  (Poly.divT0 (Poly.mul r1.den r2.den).val0 (Poly.mul r1.den r2.den) (fun _ hm => Poly.val0_le hm)))
                  (Poly.mul (Poly.powT0 (r1.den.val0 + r2.den.val0)) (Poly.powT0 (r1.den.val0 + r2.den.val0))) =
                Poly.mul (Poly.mul r1.num r2.num) (Poly.mul r1.den r2.den) := by
        rw [Poly.mul_comm _ (Poly.mul (Poly.powT0 _) (Poly.powT0 _)), hmul4, h12n_prod, h12d]
      rw [hL, hR]

theorem pi_surjective (y : K) : ∃ x : V, pi x = y := by
  refine Quotient.inductionOn y (fun r => ?_)
  have hden_ne : Poly.shiftUp r.den ≠ Poly.zero := Poly.shiftUp_ne_zero r.den_ne
  have hden_v0 : (Poly.shiftUp r.den).val0 = 0 := Poly.val0_shiftUp r.den_ne
  let r' : RawFrac := ⟨Poly.shiftUp r.num, Poly.shiftUp r.den, hden_ne⟩
  have hr'_inV : r'.inV := Or.inr (by rw [hden_v0]; exact Nat.zero_le _)
  refine ⟨⟨Quotient.mk rawFracSetoid r', hr'_inV⟩, ?_⟩
  rw [pi_mk]
  by_cases hnum : r.num = Poly.zero
  · have hnum' : r'.num = Poly.zero := by dsimp [r']; rw [hnum]; rfl
    unfold rawPi; simp only [hnum', ↓reduceDIte]
    exact ((K.eq_zero_iff r).mpr hnum).symm
  · have hnum' : r'.num ≠ Poly.zero := Poly.shiftUp_ne_zero hnum
    unfold rawPi; simp only [hnum', ↓reduceDIte]
    apply Quotient.sound
    change Poly.mul (Poly.eval0Shift (Poly.divT0 r'.den.val0 r'.num _)) r.den =
           Poly.mul r.num (Poly.eval0Shift (Poly.divT0 r'.den.val0 r'.den _))
    have hpow0 : Poly.powT0 r'.den.val0 = Poly.one := by
      rw [show r'.den.val0 = 0 from hden_v0]; rfl
    have hdiv_num : Poly.divT0 r'.den.val0 r'.num
        (fun _ hm => by rw [show r'.den.val0 = 0 from hden_v0]; exact Nat.zero_le _) = r'.num := by
      have h := Poly.mul_powT0_divT0 r'.den.val0 r'.num
        (fun _ hm => by rw [show r'.den.val0 = 0 from hden_v0]; exact Nat.zero_le _)
      rw [hpow0, Poly.one_mul] at h
      exact h
    have hdiv_den : Poly.divT0 r'.den.val0 r'.den (fun _ hm => Poly.val0_le hm) = r'.den := by
      have h := Poly.mul_powT0_divT0 r'.den.val0 r'.den (fun _ hm => Poly.val0_le hm)
      rw [hpow0, Poly.one_mul] at h
      exact h
    rw [hdiv_num, hdiv_den]
    dsimp [r']
    rw [Poly.eval0Shift_shiftUp, Poly.eval0Shift_shiftUp]

-- DVR structure on V: powers of t_0 and valuation factorization
def V.powT0 (n : Nat) : V :=
  ⟨K.mk (Poly.powT0 n) Poly.one Poly.one_ne_zero, Or.inr (Nat.zero_le _)⟩

theorem V.powT0_add (m n : Nat) : V.mul (V.powT0 m) (V.powT0 n) = V.powT0 (m + n) := by
  apply V.ext
  apply Quotient.sound
  change Poly.mul (Poly.mul (Poly.powT0 m) (Poly.powT0 n)) Poly.one =
         Poly.mul (Poly.powT0 (m + n)) (Poly.mul Poly.one Poly.one)
  rw [Poly.powT0_add, Poly.mul_one, Poly.mul_one, Poly.mul_one]

theorem V.powT0_ne_zero (n : Nat) : V.powT0 n ≠ V.zero := by
  intro h
  have hk := congrArg Subtype.val h
  have hz := (K.eq_zero_iff ⟨Poly.powT0 n, Poly.one, Poly.one_ne_zero⟩).mp hk
  exact Poly.powT0_ne_zero n hz

/-- Every nonzero element of V factors as t_0^n * u for a unique n : Nat and a unit u in V. -/
theorem V.factor_nonzero {f : V} (hf : f ≠ V.zero) :
    ∃ (n : Nat) (u uinv : V), V.mul u uinv = V.one ∧ f = V.mul (V.powT0 n) u := by
  rcases f with ⟨a, ha⟩
  refine Quotient.inductionOn a (fun r hr hne => ?_) ha hf
  have hr_num : r.num ≠ Poly.zero := by
    intro h0; apply hne; apply V.ext; exact (K.eq_zero_iff r).mpr h0
  have hle : r.den.val0 ≤ r.num.val0 := by
    rcases hr with h0 | hle
    · exact False.elim (hr_num h0)
    · exact hle
  let n := r.num.val0 - r.den.val0
  have hnum_ge : ∀ m ∈ r.num.terms, n ≤ m.headExp :=
    fun _ hm => Nat.le_trans (by omega) (Poly.val0_le hm)
  let num' := Poly.divT0 n r.num hnum_ge
  have hnum'_ne : num' ≠ Poly.zero := Poly.divT0_ne_zero hr_num hnum_ge
  have hnum'_v : num'.val0 = r.den.val0 := by
    rw [Poly.val0_divT0 hr_num hnum_ge]; omega
  let u : V := ⟨K.mk num' r.den r.den_ne, Or.inr (show r.den.val0 ≤ num'.val0 by omega)⟩
  let uinv : V := ⟨K.mk r.den num' hnum'_ne, Or.inr (show num'.val0 ≤ r.den.val0 by omega)⟩
  refine ⟨n, u, uinv, ?_, ?_⟩
  · apply V.ext
    apply Quotient.sound
    change Poly.mul (Poly.mul num' r.den) Poly.one = Poly.mul Poly.one (Poly.mul r.den num')
    rw [Poly.mul_one, Poly.one_mul, Poly.mul_comm]
  · apply V.ext
    apply Quotient.sound
    change Poly.mul r.num (Poly.mul Poly.one r.den) =
           Poly.mul (Poly.mul (Poly.powT0 n) num') r.den
    rw [Poly.one_mul, Poly.mul_powT0_divT0]

/-- Non-containment of powers: t_0^n is not divisible by t_0^(n+1) in V. -/
theorem V.powT0_not_div_succ (n : Nat) :
    ¬ ∃ g : V, V.powT0 n = V.mul (V.powT0 (n + 1)) g := by
  rintro ⟨⟨a, ha⟩, heq⟩
  refine Quotient.inductionOn a (fun r hr h => ?_) ha heq
  have hk := congrArg Subtype.val h
  have hrel : Poly.mul (Poly.powT0 n) (Poly.mul Poly.one r.den) =
      Poly.mul (Poly.mul (Poly.powT0 (n + 1)) r.num) Poly.one := K.eq_iff.mp hk
  rw [Poly.one_mul, Poly.mul_one] at hrel
  have hr_num : r.num ≠ Poly.zero := by
    intro h0; rw [h0, Poly.mul_zero] at hrel
    exact Poly.mul_ne_zero (Poly.powT0_ne_zero n) r.den_ne hrel
  have hvL : (Poly.mul (Poly.powT0 n) r.den).val0 = n + r.den.val0 :=
    Poly.val0_mul_powT0 n r.den_ne
  have hvR : (Poly.mul (Poly.powT0 (n + 1)) r.num).val0 = (n + 1) + r.num.val0 :=
    Poly.val0_mul_powT0 (n + 1) hr_num
  rw [hrel] at hvL
  rcases hr with h0 | hle
  · exact hr_num h0
  · omega

-- ============================================================================
-- Section 6: Counterexample Ring R = V ⋉ K and Negative Resolution of 2.104
-- ============================================================================

structure R where
  v : V
  k : K

theorem R.ext {x y : R} (hv : x.v = y.v) (hk : x.k = y.k) : x = y := by
  cases x; cases y; cases hv; cases hk; rfl

noncomputable def R.ring : ARing R where
  zero := ⟨V.zero, K.zero⟩
  one := ⟨V.one, K.zero⟩
  add x y := ⟨V.add x.v y.v, K.add x.k y.k⟩
  neg x := x
  mul x y := ⟨V.mul x.v y.v, K.add (K.mul (rho x.v) y.k) (K.mul x.k (pi y.v))⟩
  add_assoc a b c := R.ext (V.ext (K.add_assoc _ _ _)) (K.add_assoc _ _ _)
  zero_add a := R.ext (V.ext (K.zero_add _)) (K.zero_add _)
  add_zero a := R.ext (V.ext (K.add_zero _)) (K.add_zero _)
  add_left_neg a := R.ext (V.ext (K.add_self _)) (K.add_self _)
  add_comm a b := R.ext (V.ext (K.add_comm _ _)) (K.add_comm _ _)
  mul_assoc a b c := by
    apply R.ext
    · exact V.ext (K.mul_assoc _ _ _)
    · dsimp
      rw [rho_mul, pi_mul, K.left_distrib, K.right_distrib,
          K.mul_assoc, K.mul_assoc, K.mul_assoc, K.add_assoc]
  one_mul a := by
    apply R.ext
    · exact V.ext (K.one_mul _)
    · dsimp; rw [rho_one, K.one_mul, K.zero_mul, K.add_zero]
  mul_one a := by
    apply R.ext
    · exact V.ext (K.mul_one _)
    · dsimp; rw [pi_one, K.mul_zero, K.mul_one, K.zero_add]
  left_distrib a b c := by
    apply R.ext
    · exact V.ext (K.left_distrib _ _ _)
    · dsimp
      rw [pi_add, K.left_distrib, K.left_distrib]
      rw [K.add_assoc, ← K.add_assoc (K.mul (rho a.v) c.k),
          K.add_comm (K.mul (rho a.v) c.k) (K.mul a.k (pi b.v)),
          K.add_assoc, ← K.add_assoc]
  right_distrib a b c := by
    apply R.ext
    · exact V.ext (K.right_distrib _ _ _)
    · dsimp
      rw [rho_add, K.right_distrib, K.right_distrib]
      rw [K.add_assoc, ← K.add_assoc (K.mul (rho b.v) c.k),
          K.add_comm (K.mul (rho b.v) c.k) (K.mul a.k (pi c.v)),
          K.add_assoc, ← K.add_assoc]

-- Explicit right ideals of R
noncomputable def rZeroIdeal : RightIdeal R.ring where
  mem x := x = R.ring.zero
  zero_mem := rfl
  add_mem := by rintro _ _ rfl rfl; exact R.ring.zero_add _
  neg_mem := by rintro _ rfl; rfl
  mul_right_mem := by rintro _ rfl r; exact R.ring.zero_mul r

noncomputable def rNilIdeal : TwoSidedIdeal R.ring where
  mem x := x.v = V.zero
  zero_mem := rfl
  add_mem ha hb := by
    change V.add _ _ = V.zero
    rw [ha, hb]; exact V.ext (K.zero_add K.zero)
  neg_mem ha := ha
  mul_right_mem ha r := by
    change V.mul _ r.v = V.zero
    rw [ha]; exact V.ext (K.zero_mul r.v.val)
  mul_left_mem r {_} ha := by
    change V.mul r.v _ = V.zero
    rw [ha]; exact V.ext (K.mul_zero r.v.val)

noncomputable def rPowIdeal (n : Nat) : RightIdeal R.ring where
  mem x := ∃ g : V, x.v = V.mul (V.powT0 n) g
  zero_mem := ⟨V.zero, (V.ext (K.mul_zero (V.powT0 n).val)).symm⟩
  add_mem := by
    rintro x y ⟨gx, hgx⟩ ⟨gy, hgy⟩
    refine ⟨V.add gx gy, ?_⟩
    change V.add x.v y.v = V.mul (V.powT0 n) (V.add gx gy)
    rw [hgx, hgy]; exact (V.ext (K.left_distrib (V.powT0 n).val gx.val gy.val)).symm
  neg_mem ha := ha
  mul_right_mem := by
    rintro x ⟨gx, hgx⟩ r
    refine ⟨V.mul gx r.v, ?_⟩
    change V.mul x.v r.v = V.mul (V.powT0 n) (V.mul gx r.v)
    rw [hgx]; exact V.ext (K.mul_assoc (V.powT0 n).val gx.val r.v.val)

/-- Complete classification of ALL right ideals of R:
    every right ideal is 0, N = {0} × K, or t_0^n V × K for some n : Nat. -/
theorem classify_right_ideal (I : RightIdeal R.ring) :
    I = rZeroIdeal ∨ I = rNilIdeal.toRightIdeal ∨ ∃ n : Nat, I = rPowIdeal n := by
  by_cases hsubN : ∀ x, I.mem x → x.v = V.zero
  · by_cases hzero : ∀ x, I.mem x → x = R.ring.zero
    · left
      apply RightIdeal.ext; intro x; constructor
      · exact hzero x
      · rintro rfl; exact I.zero_mem
    · right; left
      apply RightIdeal.ext; intro x; constructor
      · exact hsubN x
      · intro hxv
        have hex : ∃ y, I.mem y ∧ y ≠ R.ring.zero := by
          apply Classical.byContradiction
          intro hnot; apply hzero; intro y hy
          apply Classical.byContradiction; intro hne; exact hnot ⟨y, hy, hne⟩
        rcases hex with ⟨y, hyI, hyne⟩
        have hyv : y.v = V.zero := hsubN y hyI
        have hyk : y.k ≠ K.zero := fun hk0 => hyne (R.ext hyv hk0)
        rcases K.exists_inv hyk with ⟨yinv, hyinv⟩
        rcases pi_surjective (K.mul yinv x.k) with ⟨g, hg⟩
        have hprod := I.mul_right_mem hyI ⟨g, K.zero⟩
        have heq : R.ring.mul y ⟨g, K.zero⟩ = x := by
          apply R.ext
          · change V.mul y.v g = x.v
            rw [hyv, hxv]; exact V.ext (K.zero_mul _)
          · change K.add (K.mul (rho y.v) K.zero) (K.mul y.k (pi g)) = x.k
            rw [K.mul_zero, K.zero_add, hg, ← K.mul_assoc, hyinv, K.one_mul]
        rw [← heq]; exact hprod
  · right; right
    have hex : ∃ y, I.mem y ∧ y.v ≠ V.zero := by
      apply Classical.byContradiction
      intro hnot; apply hsubN; intro y hy
      apply Classical.byContradiction; intro hne; exact hnot ⟨y, hy, hne⟩
    rcases hex with ⟨y0, hy0I, hy0v⟩
    -- First show N ⊆ I using injectivity of rho
    have hN_sub : ∀ c : K, I.mem ⟨V.zero, c⟩ := by
      intro c
      have hrho_ne : rho y0.v ≠ K.zero := fun h => hy0v (rho_injective h)
      rcases K.exists_inv hrho_ne with ⟨rinv, hrinv⟩
      have hprod := I.mul_right_mem hy0I ⟨V.zero, K.mul rinv c⟩
      have heq : R.ring.mul y0 ⟨V.zero, K.mul rinv c⟩ = ⟨V.zero, c⟩ := by
        apply R.ext
        · exact V.ext (K.mul_zero _)
        · change K.add (K.mul (rho y0.v) (K.mul rinv c)) (K.mul y0.k (pi V.zero)) = c
          rw [pi_zero, K.mul_zero, K.add_zero, ← K.mul_assoc, hrinv, K.one_mul]
      rw [← heq]; exact hprod
    -- Next, show ∃ n, (V.powT0 n, 0) ∈ I and pick minimal such n
    let P : Nat → Prop := fun n => I.mem ⟨V.powT0 n, K.zero⟩
    have hP_ex : ∃ n, P n := by
      rcases V.factor_nonzero hy0v with ⟨n, u, uinv, huinv, hy0eq⟩
      refine ⟨n, ?_⟩
      have h1 := I.mul_right_mem hy0I ⟨uinv, K.zero⟩
      have h2 := hN_sub (R.ring.mul y0 ⟨uinv, K.zero⟩).k
      have h3 := I.add_mem h1 h2
      have heq : R.ring.add (R.ring.mul y0 ⟨uinv, K.zero⟩) ⟨V.zero, (R.ring.mul y0 ⟨uinv, K.zero⟩).k⟩ =
                 ⟨V.powT0 n, K.zero⟩ := by
        apply R.ext
        · change V.add (V.mul y0.v uinv) V.zero = V.powT0 n
          rw [hy0eq]
          apply V.ext
          change K.add (K.mul (K.mul (V.powT0 n).val u.val) uinv.val) K.zero = (V.powT0 n).val
          rw [K.add_zero, K.mul_assoc]
          have hu : K.mul u.val uinv.val = K.one := congrArg Subtype.val huinv
          rw [hu, K.mul_one]
        · exact K.add_self _
      dsimp [P]; rw [← heq]; exact h3
    -- Well-ordering of Nat: find minimal n with P n
    have hmin : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
      suffices ∀ k, P k → ∃ n, P n ∧ ∀ m, P m → n ≤ m by
        rcases hP_ex with ⟨k, hk⟩; exact this k hk
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        by_cases hlt : ∃ m, m < k ∧ P m
        · rcases hlt with ⟨m, hmk, hm⟩
          exact ih m hmk hm
        · refine ⟨k, hk, fun m hm => ?_⟩
          apply Classical.byContradiction
          intro hnot
          exact hlt ⟨m, by omega, hm⟩
    rcases hmin with ⟨n, hnP, hnMin⟩
    refine ⟨n, ?_⟩
    apply RightIdeal.ext; intro x; constructor
    · intro hxI
      change ∃ g : V, x.v = V.mul (V.powT0 n) g
      by_cases hxv : x.v = V.zero
      · exact ⟨V.zero, by rw [hxv]; exact (V.ext (K.mul_zero (V.powT0 n).val)).symm⟩
      · rcases V.factor_nonzero hxv with ⟨m, u, uinv, huinv, hxeq⟩
        have hmP : P m := by
          have h1 := I.mul_right_mem hxI ⟨uinv, K.zero⟩
          have h2 := hN_sub (R.ring.mul x ⟨uinv, K.zero⟩).k
          have h3 := I.add_mem h1 h2
          have heq : R.ring.add (R.ring.mul x ⟨uinv, K.zero⟩) ⟨V.zero, (R.ring.mul x ⟨uinv, K.zero⟩).k⟩ =
                     ⟨V.powT0 m, K.zero⟩ := by
            apply R.ext
            · change V.add (V.mul x.v uinv) V.zero = V.powT0 m
              rw [hxeq]
              apply V.ext
              change K.add (K.mul (K.mul (V.powT0 m).val u.val) uinv.val) K.zero = (V.powT0 m).val
              rw [K.add_zero, K.mul_assoc]
              have hu : K.mul u.val uinv.val = K.one := congrArg Subtype.val huinv
              rw [hu, K.mul_one]
            · exact K.add_self _
          dsimp [P]; rw [← heq]; exact h3
        have hnm : n ≤ m := hnMin m hmP
        refine ⟨V.mul (V.powT0 (m - n)) u, ?_⟩
        rw [hxeq]
        have hadd : V.mul (V.powT0 n) (V.powT0 (m - n)) = V.powT0 m := by
          rw [V.powT0_add, show n + (m - n) = m by omega]
        rw [← hadd]
        exact V.ext (K.mul_assoc (V.powT0 n).val (V.powT0 (m - n)).val u.val)
    · intro hxPow
      rcases (show ∃ g : V, x.v = V.mul (V.powT0 n) g from hxPow) with ⟨g, hgx⟩
      have h1 := I.mul_right_mem hnP ⟨g, K.zero⟩
      have h2 := hN_sub (K.add (R.ring.mul ⟨V.powT0 n, K.zero⟩ ⟨g, K.zero⟩).k x.k)
      have h3 := I.add_mem h1 h2
      have heq : R.ring.add (R.ring.mul ⟨V.powT0 n, K.zero⟩ ⟨g, K.zero⟩)
                   ⟨V.zero, K.add (R.ring.mul ⟨V.powT0 n, K.zero⟩ ⟨g, K.zero⟩).k x.k⟩ = x := by
        apply R.ext
        · change V.add (V.mul (V.powT0 n) g) V.zero = x.v
          rw [← hgx]; exact V.ext (K.add_zero _)
        · change K.add _ (K.add _ x.k) = x.k
          rw [← K.add_assoc, K.add_self, K.zero_add]
      rw [← heq]; exact h3

theorem rZeroIdeal_sub (I : RightIdeal R.ring) : rZeroIdeal.sub I := by
  rintro _ rfl; exact I.zero_mem

theorem rNilIdeal_sub_rPowIdeal (n : Nat) : rNilIdeal.toRightIdeal.sub (rPowIdeal n) := by
  intro x hx
  change ∃ g : V, x.v = V.mul (V.powT0 n) g
  exact ⟨V.zero, by rw [hx]; exact (V.ext (K.mul_zero (V.powT0 n).val)).symm⟩

theorem rPowIdeal_sub_of_le {m n : Nat} (h : n ≤ m) : (rPowIdeal m).sub (rPowIdeal n) := by
  intro x hx
  rcases (show ∃ g : V, x.v = V.mul (V.powT0 m) g from hx) with ⟨g, hgx⟩
  change ∃ g' : V, x.v = V.mul (V.powT0 n) g'
  refine ⟨V.mul (V.powT0 (m - n)) g, ?_⟩
  have hadd : V.mul (V.powT0 n) (V.powT0 (m - n)) = V.powT0 m := by
    rw [V.powT0_add, show n + (m - n) = m by omega]
  rw [hgx, ← hadd]
  exact V.ext (K.mul_assoc (V.powT0 n).val (V.powT0 (m - n)).val g.val)

/-- R is a right chain ring (right uniserial). -/
theorem R_isRightChain : IsRightChain R.ring := by
  intro I J
  rcases classify_right_ideal I with rfl | rfl | ⟨m, rfl⟩
  · exact Or.inl (rZeroIdeal_sub J)
  · rcases classify_right_ideal J with rfl | rfl | ⟨n, rfl⟩
    · exact Or.inr (rZeroIdeal_sub _)
    · exact Or.inl (fun _ h => h)
    · exact Or.inl (rNilIdeal_sub_rPowIdeal n)
  · rcases classify_right_ideal J with rfl | rfl | ⟨n, rfl⟩
    · exact Or.inr (rZeroIdeal_sub _)
    · exact Or.inr (rNilIdeal_sub_rPowIdeal m)
    · by_cases h : n ≤ m
      · exact Or.inl (rPowIdeal_sub_of_le h)
      · exact Or.inr (rPowIdeal_sub_of_le (by omega))

/-- R has a distributive lattice of right ideals. -/
theorem R_isRightDistributive : IsRightDistributive R.ring :=
  R_isRightChain.isRightDistributive

/-- Helper: rPowIdeal m ⊆ rPowIdeal n implies n ≤ m. -/
theorem le_of_rPowIdeal_sub {m n : Nat} (h : (rPowIdeal m).sub (rPowIdeal n)) : n ≤ m := by
  apply Classical.byContradiction
  intro hnot
  have hlt : m + 1 ≤ n := by omega
  have hmem : (rPowIdeal m).mem ⟨V.powT0 m, K.zero⟩ :=
    show ∃ g : V, V.powT0 m = V.mul (V.powT0 m) g from ⟨V.one, (V.ext (K.mul_one (V.powT0 m).val)).symm⟩
  have hmem_n := h _ hmem
  have hmem_succ : ∃ g : V, V.powT0 m = V.mul (V.powT0 (m + 1)) g :=
    rPowIdeal_sub_of_le hlt _ hmem_n
  exact V.powT0_not_div_succ m hmem_succ

/-- R is right Noetherian. -/
theorem R_isRightNoetherian : IsRightNoetherian R.ring := by
  intro f hf
  have hmono : ∀ a b, a ≤ b → (f a).sub (f b) := by
    intro a b hab
    induction hab with
    | refl => exact fun _ h => h
    | step _ ih => exact fun x hx => hf _ x (ih x hx)
  by_cases hexPow : ∃ k n, f k = rPowIdeal n
  · rcases hexPow with ⟨k0, n0, hk0⟩
    -- Among all n such that ∃ k, f k = rPowIdeal n, pick the minimum
    have hmin : ∃ n, (∃ k, f k = rPowIdeal n) ∧ ∀ m, (∃ k, f k = rPowIdeal m) → n ≤ m := by
      suffices ∀ t, (∃ k, f k = rPowIdeal t) →
          ∃ n, (∃ k, f k = rPowIdeal n) ∧ ∀ m, (∃ k, f k = rPowIdeal m) → n ≤ m by
        exact this n0 ⟨k0, hk0⟩
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro ht
        by_cases hlt : ∃ m, m < t ∧ ∃ k, f k = rPowIdeal m
        · rcases hlt with ⟨m, hmt, hm⟩
          exact ih m hmt hm
        · refine ⟨t, ht, fun m hm => ?_⟩
          apply Classical.byContradiction
          intro hnot; exact hlt ⟨m, by omega, hm⟩
    rcases hmin with ⟨nMin, ⟨N, hN⟩, hMin⟩
    refine ⟨N, fun k hk => ?_⟩
    have hsub : (rPowIdeal nMin).sub (f k) := by rw [← hN]; exact hmono N k hk
    have hmem_nMin : (rPowIdeal nMin).mem ⟨V.powT0 nMin, K.zero⟩ :=
      show ∃ g : V, V.powT0 nMin = V.mul (V.powT0 nMin) g from ⟨V.one, (V.ext (K.mul_one (V.powT0 nMin).val)).symm⟩
    rcases classify_right_ideal (f k) with h0 | hNil | ⟨m, hm⟩
    · exfalso
      have hm0 := hsub ⟨V.powT0 nMin, K.zero⟩ hmem_nMin
      rw [h0] at hm0
      exact V.powT0_ne_zero nMin (congrArg R.v hm0)
    · exfalso
      have hm0 := hsub ⟨V.powT0 nMin, K.zero⟩ hmem_nMin
      rw [hNil] at hm0
      exact V.powT0_ne_zero nMin hm0
    · rw [hm] at hsub
      have hle1 : m ≤ nMin := le_of_rPowIdeal_sub hsub
      have hle2 : nMin ≤ m := hMin m ⟨k, hm⟩
      have heq : m = nMin := by omega
      rw [hm, heq, hN]
  · -- Every f k is either rZeroIdeal or rNilIdeal
    by_cases hexNil : ∃ N, f N = rNilIdeal.toRightIdeal
    · rcases hexNil with ⟨N, hN⟩
      refine ⟨N, fun k hk => ?_⟩
      have hsub : rNilIdeal.toRightIdeal.sub (f k) := by rw [← hN]; exact hmono N k hk
      rcases classify_right_ideal (f k) with h0 | hNil | ⟨m, hm⟩
      · exfalso
        have hm0 := hsub ⟨V.zero, K.one⟩ rfl
        rw [h0] at hm0
        exact K.one_ne_zero (congrArg R.k hm0)
      · rw [hNil, hN]
      · exact False.elim (hexPow ⟨k, m, hm⟩)
    · refine ⟨0, fun k _ => ?_⟩
      have hfk : f k = rZeroIdeal := by
        rcases classify_right_ideal (f k) with h0 | hNil | ⟨m, hm⟩
        · exact h0
        · exact False.elim (hexNil ⟨k, hNil⟩)
        · exact False.elim (hexPow ⟨k, m, hm⟩)
      have hf0 : f 0 = rZeroIdeal := by
        rcases classify_right_ideal (f 0) with h0 | hNil | ⟨m, hm⟩
        · exact h0
        · exact False.elim (hexNil ⟨0, hNil⟩)
        · exact False.elim (hexPow ⟨0, m, hm⟩)
      rw [hfk, hf0]

/-- R is NOT right Artinian: rPowIdeal 0 ⊃ rPowIdeal 1 ⊃ rPowIdeal 2 ⊃ ... -/
theorem R_not_isRightArtinian : ¬ IsRightArtinian R.ring := by
  intro hArt
  have hdesc : ∀ n, (rPowIdeal (n + 1)).sub (rPowIdeal n) :=
    fun n => rPowIdeal_sub_of_le (Nat.le_succ n)
  rcases hArt rPowIdeal hdesc with ⟨N, hN⟩
  have heq : rPowIdeal (N + 1) = rPowIdeal N := hN (N + 1) (Nat.le_succ N)
  have hsub : (rPowIdeal N).sub (rPowIdeal (N + 1)) := by rw [heq]; exact fun _ h => h
  have hle := le_of_rPowIdeal_sub hsub
  omega

/-- R is NOT semiprime: rNilIdeal is a nonzero two-sided ideal with square 0. -/
theorem R_not_isSemiprime : ¬ IsSemiprime R.ring := by
  intro hSemi
  have hsq : ∀ x y, rNilIdeal.mem x → rNilIdeal.mem y → R.ring.mul x y = R.ring.zero := by
    intro x y hx hy
    apply R.ext
    · change V.mul x.v y.v = V.zero
      rw [hx]; exact V.ext (K.zero_mul _)
    · change K.add (K.mul (rho x.v) y.k) (K.mul x.k (pi y.v)) = K.zero
      rw [hx, hy, rho_zero, pi_zero, K.zero_mul, K.mul_zero, K.zero_add]
  have h0 := hSemi rNilIdeal hsq ⟨V.zero, K.one⟩ rfl
  exact K.one_ne_zero (congrArg R.k h0)

/-- R also fails the elementwise semiprime condition: a = (0, 1) satisfies a * r * a = 0 for all r. -/
theorem R_not_isSemiprimeElem : ¬ IsSemiprimeElem R.ring := by
  intro hSemi
  have h0 : (⟨V.zero, K.one⟩ : R) = R.ring.zero := by
    apply hSemi ⟨V.zero, K.one⟩
    intro r
    apply R.ext
    · change V.mul (V.mul V.zero r.v) V.zero = V.zero
      exact V.ext (K.mul_zero _)
    · change K.add (K.mul (rho (V.mul V.zero r.v)) K.one)
                   (K.mul (K.add (K.mul (rho V.zero) r.k) (K.mul K.one (pi r.v))) (pi V.zero)) = K.zero
      have hz : rho (V.mul V.zero r.v) = K.zero := K.zero_mul _
      rw [hz, pi_zero, K.zero_mul, K.mul_zero, K.zero_add]
  exact K.one_ne_zero (congrArg R.k h0)

/-- R cannot be decomposed externally as a direct product of a right Artinian ring and a semiprime ring. -/
theorem R_not_decomposable : ¬ DecomposableAsArtinianAndSemiprime R.ring :=
  not_decomposable_of_chain R_isRightChain R_not_isRightArtinian R_not_isSemiprime

/-- R cannot be decomposed internally as a direct sum of a right Artinian ideal and a semiprime ideal. -/
theorem R_not_internal_decomposable : ¬ InternalDirectSumDecomp R.ring :=
  not_internal_decomposable_of_chain R_isRightChain R_not_isRightArtinian R_not_isSemiprime

/-- Complete negative resolution of Dniester Notebook Problem 2.104 (A. A. Tuganbaev):
    There exists a unital associative ring R that is right Noetherian and has a distributive
    lattice of right ideals (in fact is a right chain ring), yet cannot be decomposed
    (externally or internally) as a direct sum of a right Artinian ring and a semiprime ring. -/
theorem dniester_2_104_disproved :
    ∃ (α : Type) (R0 : ARing α),
      IsRightNoetherian R0 ∧
      IsRightDistributive R0 ∧
      ¬ DecomposableAsArtinianAndSemiprime R0 ∧
      ¬ InternalDirectSumDecomp R0 :=
  ⟨R, R.ring, R_isRightNoetherian, R_isRightDistributive,
   R_not_decomposable, R_not_internal_decomposable⟩

end Dniester2104

#print axioms Dniester2104.dniester_2_104_disproved

