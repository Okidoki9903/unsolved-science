/-
  NCRNEllipticCurves.lean
  Complete standalone pure Lean 4 (v4.36.0, Init-only) resolution of
  Open Problem 40 from Basheer, Ahmad, and Ali (2022),
  "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
  Journal of Neutrosophic and Fuzzy Systems 3(2), 37-42, DOI 10.54216/jnfs.030204:
    "Define n-cyclic refined neutrosophic elliptic curves. What are their properties?"
-/

set_option autoImplicit false

namespace NCRNElliptic

/-! ## Section 1: Commutative Rings, Fields, Units, Homomorphisms, and Finite Sums -/

class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRing

variable {R : Type} [CommRing R]

def sub (a b : R) : R := add a (neg b)

def natCast : Nat → R
  | 0 => zero
  | n + 1 => add (natCast n) one

def pow (a : R) : Nat → R
  | 0 => one
  | n + 1 => mul (pow a n) a

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : neg (zero : R) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : R) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a), add_assoc (neg a) b (neg b),
      add_right_neg, add_zero, add_right_neg]

theorem mul_zero (a : R) : mul a zero = zero := by
  apply add_left_cancel (a := mul a zero)
  rw [← left_distrib, add_zero, add_zero]

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : R) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : R) : sub a a = zero := add_right_neg a

theorem sub_zero (a : R) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : R) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem sub_eq_zero_iff {a b : R} : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => add x b) h
    dsimp [sub] at h1
    rw [add_assoc, add_left_neg, add_zero, zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self a

theorem add_sub_cancel (a b : R) : sub (add a b) b = a := by
  unfold sub; rw [add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : add (sub a b) b = a := by
  unfold sub; rw [add_assoc, add_left_neg, add_zero]

theorem mul_sub (a b c : R) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub; rw [left_distrib, mul_neg]

theorem sub_mul (a b c : R) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub; rw [right_distrib, neg_mul]

theorem neg_sub (a b : R) : neg (sub a b) = sub b a := by
  unfold sub; rw [neg_add, neg_neg, add_comm]

theorem pow_zero (a : R) : pow a 0 = one := rfl

theorem pow_succ (a : R) (k : Nat) : pow a (k + 1) = mul (pow a k) a := rfl

theorem pow_one (a : R) : pow a 1 = a := by
  simp [pow, one_mul]

theorem pow_add (a : R) (m k : Nat) : pow a (m + k) = mul (pow a m) (pow a k) := by
  induction k with
  | zero => simp [pow, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, pow_succ, ih, pow_succ, mul_assoc]

theorem pow_mul (a : R) (m k : Nat) : pow a (m * k) = pow (pow a m) k := by
  induction k with
  | zero => simp [pow]
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ih, pow_succ]

theorem mul_pow (a b : R) (k : Nat) : pow (mul a b) k = mul (pow a k) (pow b k) := by
  induction k with
  | zero => simp [pow, one_mul]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    rw [mul_assoc, ← mul_assoc (pow b k) a b, mul_comm (pow b k) a, mul_assoc a (pow b k) b, ← mul_assoc]

theorem one_pow (k : Nat) : pow (one : R) k = one := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, one_mul]

theorem zero_pow {k : Nat} (hk : 0 < k) : pow (zero : R) k = zero := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k => rw [pow_succ, mul_zero]

theorem natCast_add (m k : Nat) : natCast (R := R) (m + k) = add (natCast m) (natCast k) := by
  induction k with
  | zero => simp [natCast, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, natCast, ih, natCast, add_assoc]

theorem natCast_mul (m k : Nat) : natCast (R := R) (m * k) = mul (natCast m) (natCast k) := by
  induction k with
  | zero => simp [natCast, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast, left_distrib, mul_one]

/-- A unit in a commutative ring. -/
def IsUnit (a : R) : Prop := ∃ b : R, mul a b = one

structure RingUnit (R : Type) [CommRing R] where
  val : R
  inv : R
  mul_inv : mul val inv = one

theorem RingUnit.inv_mul (u : RingUnit R) : mul u.inv u.val = one := by
  rw [mul_comm]; exact u.mul_inv

theorem isUnit_one : IsUnit (one : R) := ⟨one, one_mul one⟩

theorem isUnit_mul {a b : R} (ha : IsUnit a) (hb : IsUnit b) : IsUnit (mul a b) := by
  rcases ha with ⟨a', ha'⟩
  rcases hb with ⟨b', hb'⟩
  refine ⟨mul a' b', ?_⟩
  rw [mul_assoc, ← mul_assoc b a' b', mul_comm b a', mul_assoc a' b b', hb', mul_one, ha']

theorem isUnit_of_mul_left {a b : R} (h : IsUnit (mul a b)) : IsUnit a := by
  rcases h with ⟨c, hc⟩
  exact ⟨mul b c, by rw [← mul_assoc]; exact hc⟩

theorem isUnit_neg {a : R} (ha : IsUnit a) : IsUnit (neg a) := by
  rcases ha with ⟨b, hb⟩
  exact ⟨neg b, by rw [neg_mul_neg]; exact hb⟩

theorem isUnit_pow {a : R} (ha : IsUnit a) (k : Nat) : IsUnit (pow a k) := by
  induction k with
  | zero => exact isUnit_one
  | succ k ih => exact isUnit_mul ih ha

theorem RingUnit.eq_of_val_eq {u v : RingUnit R} (h : u.val = v.val) : u = v := by
  cases u with | mk uval uinv umul =>
  cases v with | mk vval vinv vmul =>
  dsimp at h
  subst h
  have hinv : uinv = vinv := by
    calc uinv = mul uinv one := (mul_one uinv).symm
      _ = mul uinv (mul uval vinv) := by rw [vmul]
      _ = mul (mul uval uinv) vinv := by rw [← mul_assoc, mul_comm uinv uval]
      _ = mul one vinv := by rw [umul]
      _ = vinv := one_mul vinv
  subst hinv
  rfl

def RingUnit.oneUnit : RingUnit R := ⟨one, one, one_mul one⟩

def RingUnit.mulUnit (u v : RingUnit R) : RingUnit R :=
  ⟨mul u.val v.val, mul u.inv v.inv, by
    rw [mul_assoc, ← mul_assoc v.val u.inv v.inv, mul_comm v.val u.inv,
        mul_assoc u.inv v.val v.inv, v.mul_inv, mul_one, u.mul_inv]⟩

def RingUnit.invUnit (u : RingUnit R) : RingUnit R :=
  ⟨u.inv, u.val, u.inv_mul⟩

end CommRing

/-- Field typeclass (commutative ring with 0 ≠ 1 and multiplicative inverses for nonzero elements). -/
class Field (F : Type) extends CommRing F where
  zero_ne_one : zero ≠ one
  inv : F → F
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

namespace Field

variable {F : Type} [Field F]

theorem inv_mul_cancel (a : F) (ha : a ≠ CommRing.zero) :
    CommRing.mul (inv a) a = CommRing.one := by
  rw [CommRing.mul_comm]; exact mul_inv_cancel a ha

theorem isUnit_iff_ne_zero (a : F) : CommRing.IsUnit a ↔ a ≠ CommRing.zero := by
  constructor
  · intro ⟨b, hb⟩ h0
    rw [h0, CommRing.zero_mul] at hb
    exact zero_ne_one hb
  · intro ha
    exact ⟨inv a, mul_inv_cancel a ha⟩

theorem mul_eq_zero_iff {a b : F} :
    CommRing.mul a b = CommRing.zero ↔ a = CommRing.zero ∨ b = CommRing.zero := by
  constructor
  · intro h
    by_cases ha : a = CommRing.zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (CommRing.mul (inv a)) h
      rw [← CommRing.mul_assoc, inv_mul_cancel a ha, CommRing.one_mul, CommRing.mul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, CommRing.zero_mul]
    | inr hb => rw [hb, CommRing.mul_zero]

theorem mul_left_cancel {a b c : F} (ha : a ≠ CommRing.zero)
    (h : CommRing.mul a b = CommRing.mul a c) : b = c := by
  have h1 := congrArg (CommRing.mul (inv a)) h
  rw [← CommRing.mul_assoc, ← CommRing.mul_assoc, inv_mul_cancel a ha,
      CommRing.one_mul, CommRing.one_mul] at h1
  exact h1

end Field

/-- Ring homomorphisms and isomorphisms. -/
structure RingHom (R S : Type) [CommRing R] [CommRing S] where
  toFun : R → S
  map_zero : toFun CommRing.zero = CommRing.zero
  map_one : toFun CommRing.one = CommRing.one
  map_add : ∀ a b, toFun (CommRing.add a b) = CommRing.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (CommRing.mul a b) = CommRing.mul (toFun a) (toFun b)

namespace RingHom

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

theorem map_neg (f : RingHom R S) (a : R) :
    f.toFun (CommRing.neg a) = CommRing.neg (f.toFun a) := by
  symm
  apply CommRing.neg_eq_of_add_eq_zero
  rw [← f.map_add, CommRing.add_right_neg, f.map_zero]

theorem map_sub (f : RingHom R S) (a b : R) :
    f.toFun (CommRing.sub a b) = CommRing.sub (f.toFun a) (f.toFun b) := by
  unfold CommRing.sub
  rw [f.map_add, f.map_neg]

theorem map_pow (f : RingHom R S) (a : R) (k : Nat) :
    f.toFun (CommRing.pow a k) = CommRing.pow (f.toFun a) k := by
  induction k with
  | zero => exact f.map_one
  | succ k ih => rw [CommRing.pow_succ, f.map_mul, ih, CommRing.pow_succ]

theorem map_natCast (f : RingHom R S) (k : Nat) :
    f.toFun (CommRing.natCast k) = CommRing.natCast k := by
  induction k with
  | zero => exact f.map_zero
  | succ k ih => rw [CommRing.natCast, f.map_add, ih, f.map_one, CommRing.natCast]

theorem map_isUnit (f : RingHom R S) {a : R} (ha : CommRing.IsUnit a) :
    CommRing.IsUnit (f.toFun a) := by
  rcases ha with ⟨b, hb⟩
  exact ⟨f.toFun b, by rw [← f.map_mul, hb, f.map_one]⟩

def mapUnit (f : RingHom R S) (u : CommRing.RingUnit R) : CommRing.RingUnit S :=
  ⟨f.toFun u.val, f.toFun u.inv, by rw [← f.map_mul, u.mul_inv, f.map_one]⟩

def comp (g : RingHom S T) (f : RingHom R S) : RingHom R T where
  toFun a := g.toFun (f.toFun a)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add a b := by rw [f.map_add, g.map_add]
  map_mul a b := by rw [f.map_mul, g.map_mul]

end RingHom

structure RingIso (R S : Type) [CommRing R] [CommRing S] where
  toHom : RingHom R S
  invHom : RingHom S R
  left_inv : ∀ a : R, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b : S, toHom.toFun (invHom.toFun b) = b

namespace RingIso

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

def symm (e : RingIso R S) : RingIso S R where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans (e1 : RingIso R S) (e2 : RingIso S T) : RingIso R T where
  toHom := RingHom.comp e2.toHom e1.toHom
  invHom := RingHom.comp e1.invHom e2.invHom
  left_inv a := by dsimp [RingHom.comp]; rw [e2.left_inv, e1.left_inv]
  right_inv c := by dsimp [RingHom.comp]; rw [e1.right_inv, e2.right_inv]

theorem isUnit_iff (e : RingIso R S) (a : R) :
    CommRing.IsUnit (e.toHom.toFun a) ↔ CommRing.IsUnit a := by
  constructor
  · intro h
    have h1 := e.invHom.map_isUnit h
    rw [e.left_inv] at h1
    exact h1
  · exact e.toHom.map_isUnit

end RingIso

/-- Product commutative ring R × S. -/
instance instCommRingProd (R S : Type) [CommRing R] [CommRing S] : CommRing (R × S) where
  zero := (CommRing.zero, CommRing.zero)
  one := (CommRing.one, CommRing.one)
  add x y := (CommRing.add x.1 y.1, CommRing.add x.2 y.2)
  neg x := (CommRing.neg x.1, CommRing.neg x.2)
  mul x y := (CommRing.mul x.1 y.1, CommRing.mul x.2 y.2)
  add_assoc a b c := by
    apply Prod.ext <;> exact CommRing.add_assoc _ _ _
  add_comm a b := by
    apply Prod.ext <;> exact CommRing.add_comm _ _
  zero_add a := by
    apply Prod.ext <;> exact CommRing.zero_add _
  add_left_neg a := by
    apply Prod.ext <;> exact CommRing.add_left_neg _
  mul_assoc a b c := by
    apply Prod.ext <;> exact CommRing.mul_assoc _ _ _
  mul_comm a b := by
    apply Prod.ext <;> exact CommRing.mul_comm _ _
  one_mul a := by
    apply Prod.ext <;> exact CommRing.one_mul _
  left_distrib a b c := by
    apply Prod.ext <;> exact CommRing.left_distrib _ _ _

theorem isUnit_prod_iff {R S : Type} [CommRing R] [CommRing S] (x : R × S) :
    CommRing.IsUnit x ↔ CommRing.IsUnit x.1 ∧ CommRing.IsUnit x.2 := by
  constructor
  · intro ⟨y, hy⟩
    exact ⟨⟨y.1, congrArg Prod.fst hy⟩, ⟨y.2, congrArg Prod.snd hy⟩⟩
  · intro ⟨⟨y1, h1⟩, ⟨y2, h2⟩⟩
    exact ⟨(y1, y2), Prod.ext h1 h2⟩

/-- Pointwise function ring (Fin n → R). -/
instance instCommRingPi (n : Nat) (R : Type) [CommRing R] : CommRing (Fin n → R) where
  zero := fun _ => CommRing.zero
  one := fun _ => CommRing.one
  add f g := fun i => CommRing.add (f i) (g i)
  neg f := fun i => CommRing.neg (f i)
  mul f g := fun i => CommRing.mul (f i) (g i)
  add_assoc a b c := funext fun i => CommRing.add_assoc (a i) (b i) (c i)
  add_comm a b := funext fun i => CommRing.add_comm (a i) (b i)
  zero_add a := funext fun i => CommRing.zero_add (a i)
  add_left_neg a := funext fun i => CommRing.add_left_neg (a i)
  mul_assoc a b c := funext fun i => CommRing.mul_assoc (a i) (b i) (c i)
  mul_comm a b := funext fun i => CommRing.mul_comm (a i) (b i)
  one_mul a := funext fun i => CommRing.one_mul (a i)
  left_distrib a b c := funext fun i => CommRing.left_distrib (a i) (b i) (c i)

theorem isUnit_pi_iff {n : Nat} {R : Type} [CommRing R] (f : Fin n → R) :
    CommRing.IsUnit f ↔ ∀ i : Fin n, CommRing.IsUnit (f i) := by
  constructor
  · intro ⟨g, hg⟩ i
    exact ⟨g i, congrFun hg i⟩
  · intro h
    refine ⟨fun i => Classical.choose (h i), funext fun i => Classical.choose_spec (h i)⟩

/-! ### Finite Sums over `Fin n` -/

section FinSum

variable {R : Type} [CommRing R]

def finSumAux {n : Nat} (f : Fin n → R) : (m : Nat) → m ≤ n → R
  | 0, _ => CommRing.zero
  | m + 1, hm =>
    CommRing.add (finSumAux f m (Nat.le_of_succ_le hm))
      (f ⟨m, hm⟩)

def finSum {n : Nat} (f : Fin n → R) : R :=
  finSumAux f n (Nat.le_refl n)

theorem finSumAux_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    ∀ (m : Nat) (hm : m ≤ n), finSumAux f m hm = finSumAux g m hm
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [finSumAux]
    rw [finSumAux_congr h m (Nat.le_of_succ_le hm), h]

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := finSumAux_congr h n (Nat.le_refl n)

theorem finSumAux_zero {n : Nat} :
    ∀ (m : Nat) (hm : m ≤ n), finSumAux (fun _ : Fin n => (CommRing.zero : R)) m hm = CommRing.zero
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [finSumAux]
    rw [finSumAux_zero m (Nat.le_of_succ_le hm), CommRing.add_zero]

theorem finSum_zero {n : Nat} :
    finSum (fun _ : Fin n => (CommRing.zero : R)) = CommRing.zero :=
  finSumAux_zero n (Nat.le_refl n)

theorem finSumAux_add {n : Nat} (f g : Fin n → R) :
    ∀ (m : Nat) (hm : m ≤ n),
      finSumAux (fun i => CommRing.add (f i) (g i)) m hm =
      CommRing.add (finSumAux f m hm) (finSumAux g m hm)
  | 0, _ => (CommRing.zero_add CommRing.zero).symm
  | m + 1, hm => by
    simp only [finSumAux]
    rw [finSumAux_add f g m (Nat.le_of_succ_le hm)]
    rw [CommRing.add_assoc, ← CommRing.add_assoc (finSumAux g m _) (f ⟨m, hm⟩) (g ⟨m, hm⟩),
        CommRing.add_comm (finSumAux g m _) (f ⟨m, hm⟩),
        CommRing.add_assoc (f ⟨m, hm⟩) (finSumAux g m _) (g ⟨m, hm⟩), ← CommRing.add_assoc]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => CommRing.add (f i) (g i)) = CommRing.add (finSum f) (finSum g) :=
  finSumAux_add f g n (Nat.le_refl n)

theorem finSumAux_neg {n : Nat} (f : Fin n → R) :
    ∀ (m : Nat) (hm : m ≤ n),
      finSumAux (fun i => CommRing.neg (f i)) m hm = CommRing.neg (finSumAux f m hm)
  | 0, _ => CommRing.neg_zero.symm
  | m + 1, hm => by
    simp only [finSumAux]
    rw [finSumAux_neg f m (Nat.le_of_succ_le hm), CommRing.neg_add]

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum (fun i => CommRing.neg (f i)) = CommRing.neg (finSum f) :=
  finSumAux_neg f n (Nat.le_refl n)

theorem finSumAux_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    ∀ (m : Nat) (hm : m ≤ n),
      finSumAux (fun i => CommRing.mul c (f i)) m hm = CommRing.mul c (finSumAux f m hm)
  | 0, _ => (CommRing.mul_zero c).symm
  | m + 1, hm => by
    simp only [finSumAux]
    rw [finSumAux_mul_left c f m (Nat.le_of_succ_le hm), ← CommRing.left_distrib]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => CommRing.mul c (f i)) = CommRing.mul c (finSum f) :=
  finSumAux_mul_left c f n (Nat.le_refl n)

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSum (fun i => CommRing.mul (f i) c) = CommRing.mul (finSum f) c := by
  rw [finSum_congr (fun i => CommRing.mul_comm (f i) c), finSum_mul_left, CommRing.mul_comm]

theorem finSum_swap {n k : Nat} (f : Fin n → Fin k → R) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  suffices h : ∀ (m : Nat) (hm : m ≤ n),
      finSumAux (fun i => finSum (fun j => f i j)) m hm =
      finSum (fun j => finSumAux (fun i => f i j) m hm) by
    exact h n (Nat.le_refl n)
  intro m hm
  induction m with
  | zero =>
    simp only [finSumAux]
    exact finSum_zero.symm
  | succ m ih =>
    simp only [finSumAux]
    rw [ih (Nat.le_of_succ_le hm), ← finSum_add]

theorem finSumAux_single_lt {n : Nat} (k : Fin n) (v : R) :
    ∀ (m : Nat) (hm : m ≤ n), k.val < m →
      finSumAux (fun i : Fin n => if i = k then v else CommRing.zero) m hm = v
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, hm, hk => by
    simp only [finSumAux]
    by_cases hkm : k.val = m
    · have hEq : (⟨m, hm⟩ : Fin n) = k := Fin.ext hkm.symm
      have hPrev : finSumAux (fun i : Fin n => if i = k then v else CommRing.zero) m (Nat.le_of_succ_le hm) = CommRing.zero := by
        have hAux : ∀ (r : Nat) (hr : r ≤ n), r ≤ k.val →
            finSumAux (fun i : Fin n => if i = k then v else CommRing.zero) r hr = CommRing.zero := by
          intro r hr hle
          induction r with
          | zero => rfl
          | succ r ih =>
            simp only [finSumAux]
            rw [ih (Nat.le_of_succ_le hr) (Nat.le_of_succ_le hle)]
            have hne : (⟨r, hr⟩ : Fin n) ≠ k := fun h => by
              have := congrArg Fin.val h
              dsimp at this
              omega
            simp [hne, CommRing.zero_add]
        exact hAux m (Nat.le_of_succ_le hm) (Nat.le_of_eq hkm.symm)
      rw [hPrev, hEq]
      simp [CommRing.zero_add]
    · have hlt : k.val < m := by omega
      have hne : (⟨m, hm⟩ : Fin n) ≠ k := fun h => hkm (congrArg Fin.val h).symm
      rw [finSumAux_single_lt k v m (Nat.le_of_succ_le hm) hlt]
      simp [hne, CommRing.add_zero]

theorem finSum_single {n : Nat} (k : Fin n) (v : R) :
    finSum (fun i : Fin n => if i = k then v else CommRing.zero) = v :=
  finSumAux_single_lt k v n (Nat.le_refl n) k.isLt

theorem finSum_single' {n : Nat} (k : Fin n) (v : R) :
    finSum (fun i : Fin n => if k = i then v else CommRing.zero) = v := by
  have h : (fun i : Fin n => if k = i then v else CommRing.zero) =
           (fun i : Fin n => if i = k then v else CommRing.zero) := by
    funext i
    by_cases hik : i = k
    · subst hik; simp
    · have hki : k ≠ i := fun h => hik h.symm
      simp [hik, hki]
  rw [h]
  exact finSum_single k v

theorem finSumAux_map {R S : Type} [CommRing R] [CommRing S] (φ : RingHom R S) {n : Nat} (f : Fin n → R) :
    ∀ (m : Nat) (hm : m ≤ n),
      φ.toFun (finSumAux f m hm) = finSumAux (fun i => φ.toFun (f i)) m hm
  | 0, _ => φ.map_zero
  | m + 1, hm => by
    simp only [finSumAux]
    rw [φ.map_add, finSumAux_map φ f m (Nat.le_of_succ_le hm)]

theorem finSum_map {R S : Type} [CommRing R] [CommRing S] (φ : RingHom R S) {n : Nat} (f : Fin n → R) :
    φ.toFun (finSum f) = finSum (fun i => φ.toFun (f i)) :=
  finSumAux_map φ f n (Nat.le_refl n)

/-- Reindexing a finite sum along any bijection `σ : Fin n → Fin n` with inverse `τ`. -/
theorem finSum_bijective {n : Nat} (f : Fin n → R)
    (σ τ : Fin n → Fin n) (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) :
    finSum (fun i => f (σ i)) = finSum f := by
  calc finSum (fun i => f (σ i))
      = finSum (fun i => finSum (fun j => if j = σ i then f j else CommRing.zero)) := by
          apply finSum_congr; intro i
          calc f (σ i)
              = finSum (fun j => if j = σ i then f (σ i) else CommRing.zero) :=
                  (finSum_single (σ i) (f (σ i))).symm
            _ = finSum (fun j => if j = σ i then f j else CommRing.zero) := by
                  apply finSum_congr; intro j
                  by_cases h : j = σ i
                  · subst h; simp
                  · simp [h]
    _ = finSum (fun j => finSum (fun i => if j = σ i then f j else CommRing.zero)) :=
          finSum_swap _
    _ = finSum (fun j => finSum (fun i => if i = τ j then f j else CommRing.zero)) := by
          apply finSum_congr; intro j; apply finSum_congr; intro i
          have hiff : j = σ i ↔ i = τ j := by
            constructor
            · intro h; rw [h, hτσ]
            · intro h; rw [h, hστ]
          split
          · rename_i h1
            split
            · rfl
            · rename_i h2; exact absurd (hiff.mp h1) h2
          · rename_i h1
            split
            · rename_i h2; exact absurd (hiff.mpr h2) h1
            · rfl
    _ = finSum f := by
          apply finSum_congr; intro j; exact finSum_single (τ j) (f j)

theorem finSum_const_one {n : Nat} :
    finSum (fun _ : Fin n => (CommRing.one : R)) = CommRing.natCast n := by
  suffices h : ∀ (m : Nat) (hm : m ≤ n),
      finSumAux (fun _ : Fin n => (CommRing.one : R)) m hm = CommRing.natCast m from
    h n (Nat.le_refl n)
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSumAux, CommRing.natCast]
    rw [ih (Nat.le_of_succ_le hm)]

end FinSum

/-! ## Section 2: Cyclic Group Ring `R[C_n]` and n-Cyclic Refined Neutrosophic Ring `R_n(I)` -/

section CyclicIndex

def finAdd {n : Nat} (hn : 0 < n) (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩

def finSub {n : Nat} (hn : 0 < n) (a b : Fin n) : Fin n :=
  ⟨(a.val + (n - b.val)) % n, Nat.mod_lt _ hn⟩

theorem finAdd_finSub {n : Nat} (hn : 0 < n) (a b : Fin n) :
    finAdd hn (finSub hn a b) b = a := by
  apply Fin.ext
  dsimp [finAdd, finSub]
  have hb : b.val < n := b.isLt
  have ha : a.val < n := a.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : a.val + (n - b.val) + b.val = a.val + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem finSub_finAdd {n : Nat} (hn : 0 < n) (a b : Fin n) :
    finSub hn (finAdd hn a b) b = a := by
  apply Fin.ext
  dsimp [finAdd, finSub]
  have hb : b.val < n := b.isLt
  have ha : a.val < n := a.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : a.val + b.val + (n - b.val) = a.val + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem finSub_finSub {n : Nat} (hn : 0 < n) (k i : Fin n) :
    finSub hn k (finSub hn k i) = i := by
  apply Fin.ext
  dsimp [finSub]
  have hi : i.val < n := i.isLt
  have hk : k.val < n := k.isLt
  have hlt : (k.val + (n - i.val)) % n < n := Nat.mod_lt _ hn
  have hsum : k.val + (n - (k.val + (n - i.val)) % n) + (k.val + (n - i.val)) % n = k.val + n := by omega
  -- Use modular arithmetic directly:
  by_cases hle : i.val ≤ k.val
  · have hmod : (k.val + (n - i.val)) % n = k.val - i.val := by
      have hEq : k.val + (n - i.val) = (k.val - i.val) + n := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hEq2 : k.val + (n - (k.val - i.val)) = i.val + n := by omega
    rw [hEq2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hmod : (k.val + (n - i.val)) % n = k.val + (n - i.val) := by
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hEq2 : k.val + (n - (k.val + (n - i.val))) = i.val := by omega
    rw [hEq2, Nat.mod_eq_of_lt hi]

theorem finSub_add_assoc {n : Nat} (hn : 0 < n) (k a b : Fin n) :
    finSub hn (finSub hn k a) b = finSub hn k (finAdd hn a b) := by
  apply Fin.ext
  dsimp [finSub, finAdd]
  have ha : a.val < n := a.isLt
  have hb : b.val < n := b.isLt
  have hk : k.val < n := k.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  by_cases hab : a.val + b.val < n
  · rw [Nat.mod_eq_of_lt hab]
    have hEq : k.val + (n - a.val) + (n - b.val) = (k.val + (n - (a.val + b.val))) + n := by omega
    rw [hEq, Nat.add_mod_right]
  · have hmod : (a.val + b.val) % n = a.val + b.val - n := by
      calc (a.val + b.val) % n
          = ((a.val + b.val - n) + n) % n := by congr 1; omega
        _ = (a.val + b.val - n) % n := Nat.add_mod_right _ n
        _ = a.val + b.val - n := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hEq : k.val + (n - a.val) + (n - b.val) = k.val + (n - (a.val + b.val - n)) := by omega
    rw [hEq]

theorem finSub_comm_right {n : Nat} (hn : 0 < n) (k a b : Fin n) :
    finSub hn (finSub hn k a) b = finSub hn (finSub hn k b) a := by
  rw [finSub_add_assoc, finSub_add_assoc]
  congr 1
  apply Fin.ext
  dsimp [finAdd]
  rw [Nat.add_comm]

theorem finSub_zero {n : Nat} (hn : 0 < n) (a : Fin n) :
    finSub hn a ⟨0, hn⟩ = a := by
  apply Fin.ext
  dsimp [finSub]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

end CyclicIndex

/-- Cyclic group ring `R[C_n]` represented by coefficient vectors `Fin n → R`. -/
structure CyclicGroupRing (R : Type) (n : Nat) where
  coeff : Fin n → R

namespace CyclicGroupRing

variable {R : Type} [CommRing R] {n : Nat}

def zero : CyclicGroupRing R n := ⟨fun _ => CommRing.zero⟩

def one (hn : 0 < n) : CyclicGroupRing R n :=
  ⟨fun i => if i = ⟨0, hn⟩ then CommRing.one else CommRing.zero⟩

def add (u v : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun i => CommRing.add (u.coeff i) (v.coeff i)⟩

def neg (u : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun i => CommRing.neg (u.coeff i)⟩

def mul (hn : 0 < n) (u v : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun k => finSum (fun i : Fin n => CommRing.mul (u.coeff i) (v.coeff (finSub hn k i)))⟩

omit [CommRing R] in
theorem ext {u v : CyclicGroupRing R n} (h : ∀ i, u.coeff i = v.coeff i) : u = v := by
  cases u; cases v; congr 1; exact funext h

@[instance_reducible]
def instCommRing (hn : 0 < n) : CommRing (CyclicGroupRing R n) where
  zero := zero
  one := one hn
  add := add
  neg := neg
  mul := mul hn
  add_assoc a b c := ext fun i => CommRing.add_assoc _ _ _
  add_comm a b := ext fun i => CommRing.add_comm _ _
  zero_add a := ext fun i => CommRing.zero_add _
  add_left_neg a := ext fun i => CommRing.add_left_neg _
  one_mul a := ext fun k => by
    dsimp [mul, one]
    calc finSum (fun i => CommRing.mul (if i = ⟨0, hn⟩ then CommRing.one else CommRing.zero)
            (a.coeff (finSub hn k i)))
        = finSum (fun i => if i = ⟨0, hn⟩ then a.coeff (finSub hn k ⟨0, hn⟩) else CommRing.zero) := by
            apply finSum_congr; intro i
            by_cases h : i = ⟨0, hn⟩
            · subst h; simp [CommRing.one_mul]
            · simp [h, CommRing.zero_mul]
      _ = a.coeff (finSub hn k ⟨0, hn⟩) := finSum_single ⟨0, hn⟩ _
      _ = a.coeff k := by rw [finSub_zero hn k]
  mul_comm a b := ext fun k => by
    dsimp [mul]
    calc finSum (fun i => CommRing.mul (a.coeff i) (b.coeff (finSub hn k i)))
        = finSum (fun i => CommRing.mul (b.coeff (finSub hn k i)) (a.coeff i)) :=
            finSum_congr (fun i => CommRing.mul_comm _ _)
      _ = finSum (fun j => CommRing.mul (b.coeff (finSub hn k (finSub hn k j)))
            (a.coeff (finSub hn k j))) :=
            (finSum_bijective (fun i => CommRing.mul (b.coeff (finSub hn k i)) (a.coeff i))
              (finSub hn k) (finSub hn k) (finSub_finSub hn k) (finSub_finSub hn k)).symm
      _ = finSum (fun j => CommRing.mul (b.coeff j) (a.coeff (finSub hn k j))) :=
            finSum_congr (fun j => by rw [finSub_finSub hn k j])
  mul_assoc a b c := ext fun k => by
    dsimp [mul]
    calc finSum (fun m => CommRing.mul
            (finSum (fun i => CommRing.mul (a.coeff i) (b.coeff (finSub hn m i))))
            (c.coeff (finSub hn k m)))
        = finSum (fun m => finSum (fun i =>
            CommRing.mul (CommRing.mul (a.coeff i) (b.coeff (finSub hn m i)))
              (c.coeff (finSub hn k m)))) :=
            finSum_congr (fun m => (finSum_mul_right _ _).symm)
      _ = finSum (fun i => finSum (fun m =>
            CommRing.mul (a.coeff i)
              (CommRing.mul (b.coeff (finSub hn m i)) (c.coeff (finSub hn k m))))) := by
            rw [finSum_swap]
            apply finSum_congr; intro i; apply finSum_congr; intro m
            exact CommRing.mul_assoc _ _ _
      _ = finSum (fun i => CommRing.mul (a.coeff i)
            (finSum (fun m =>
              CommRing.mul (b.coeff (finSub hn m i)) (c.coeff (finSub hn k m))))) :=
            finSum_congr (fun i => finSum_mul_left _ _)
      _ = finSum (fun i => CommRing.mul (a.coeff i)
            (finSum (fun j =>
              CommRing.mul (b.coeff j) (c.coeff (finSub hn (finSub hn k i) j))))) := by
            apply finSum_congr; intro i; congr 1
            calc finSum (fun m =>
                    CommRing.mul (b.coeff (finSub hn m i)) (c.coeff (finSub hn k m)))
                = finSum (fun j =>
                    CommRing.mul (b.coeff (finSub hn (finAdd hn j i) i))
                      (c.coeff (finSub hn k (finAdd hn j i)))) :=
                    (finSum_bijective
                      (fun m => CommRing.mul (b.coeff (finSub hn m i)) (c.coeff (finSub hn k m)))
                      (fun j => finAdd hn j i) (fun m => finSub hn m i)
                      (fun m => finAdd_finSub hn m i) (fun j => finSub_finAdd hn j i)).symm
              _ = finSum (fun j =>
                    CommRing.mul (b.coeff j) (c.coeff (finSub hn (finSub hn k i) j))) := by
                    apply finSum_congr; intro j
                    rw [finSub_finAdd hn j i, ← finSub_add_assoc hn k j i, finSub_comm_right hn k j i]
  left_distrib a b c := ext fun k => by
    dsimp [mul, add]
    rw [← finSum_add]
    apply finSum_congr; intro i
    exact CommRing.left_distrib _ _ _

end CyclicGroupRing

/-- The n-cyclic refined neutrosophic ring `R_n(I)`.
    An element `(a0, c)` represents `a0 + c_0 I_n + c_1 I_1 + ... + c_{n-1} I_{n-1}`,
    where `I_n` is indexed at `0 : Fin n` (the cyclic identity of `{I_1, ..., I_n}`). -/
structure NCRNRing (R : Type) (n : Nat) where
  a0 : R
  c : Fin n → R

namespace NCRNRing

variable {R : Type} [CommRing R] {n : Nat}

def zero : NCRNRing R n := ⟨CommRing.zero, fun _ => CommRing.zero⟩
def one : NCRNRing R n := ⟨CommRing.one, fun _ => CommRing.zero⟩

def add (x y : NCRNRing R n) : NCRNRing R n :=
  ⟨CommRing.add x.a0 y.a0, fun i => CommRing.add (x.c i) (y.c i)⟩

def neg (x : NCRNRing R n) : NCRNRing R n :=
  ⟨CommRing.neg x.a0, fun i => CommRing.neg (x.c i)⟩

def mul (hn : 0 < n) (x y : NCRNRing R n) : NCRNRing R n :=
  ⟨CommRing.mul x.a0 y.a0,
   fun k => CommRing.add
     (CommRing.add (CommRing.mul x.a0 (y.c k)) (CommRing.mul y.a0 (x.c k)))
     (finSum (fun i : Fin n => CommRing.mul (x.c i) (y.c (finSub hn k i))))⟩

omit [CommRing R] in
theorem ext {x y : NCRNRing R n} (h0 : x.a0 = y.a0) (hc : ∀ i, x.c i = y.c i) : x = y := by
  cases x; cases y; dsimp at h0 hc; subst h0; congr 1; exact funext hc

/-- The universal splitting map `Φ : R_n(I) → R × R[C_n]`. -/
def phi (hn : 0 < n) (x : NCRNRing R n) : R × CyclicGroupRing R n :=
  (x.a0, ⟨fun i => if i = ⟨0, hn⟩ then CommRing.add x.a0 (x.c i) else x.c i⟩)

/-- The explicit inverse `Φ⁻¹ : R × R[C_n] → R_n(I)`. -/
def phiInv (hn : 0 < n) (p : R × CyclicGroupRing R n) : NCRNRing R n :=
  ⟨p.1, fun i => if i = ⟨0, hn⟩ then CommRing.sub (p.2.coeff i) p.1 else p.2.coeff i⟩

theorem phiInv_phi (hn : 0 < n) (x : NCRNRing R n) : phiInv hn (phi hn x) = x := by
  apply ext
  · rfl
  · intro i
    dsimp [phiInv, phi]
    by_cases h : i = ⟨0, hn⟩
    · simp only [h, ite_true]
      rw [CommRing.add_comm, CommRing.add_sub_cancel]
    · simp [h]

theorem phi_phiInv (hn : 0 < n) (p : R × CyclicGroupRing R n) : phi hn (phiInv hn p) = p := by
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext; intro i
    dsimp [phi, phiInv]
    by_cases h : i = ⟨0, hn⟩
    · simp only [h, ite_true]
      rw [CommRing.add_comm, CommRing.sub_add_cancel]
    · simp [h]

theorem phi_add (hn : 0 < n) (x y : NCRNRing R n) :
    letI := CyclicGroupRing.instCommRing (R := R) hn
    phi hn (add x y) = CommRing.add (phi hn x) (phi hn y) := by
  letI := CyclicGroupRing.instCommRing (R := R) hn
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext; intro i
    dsimp [phi, add, CommRing.add, CyclicGroupRing.add]
    by_cases h : i = ⟨0, hn⟩
    · simp only [h, ite_true]
      rw [CommRing.add_assoc, ← CommRing.add_assoc y.a0 (x.c _) (y.c _),
          CommRing.add_comm y.a0 (x.c _), CommRing.add_assoc (x.c _) y.a0 (y.c _),
          ← CommRing.add_assoc]
    · simp [h]

theorem phi_mul (hn : 0 < n) (x y : NCRNRing R n) :
    letI := CyclicGroupRing.instCommRing (R := R) hn
    phi hn (mul hn x y) = CommRing.mul (phi hn x) (phi hn y) := by
  letI := CyclicGroupRing.instCommRing (R := R) hn
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext; intro k
    dsimp [phi, mul, CommRing.mul, CyclicGroupRing.mul]
    -- Write (phi x).2 as a0 * e0 + c, and expand!
    let ex : Fin n → R := fun i => if i = ⟨0, hn⟩ then x.a0 else CommRing.zero
    let ey : Fin n → R := fun i => if i = ⟨0, hn⟩ then y.a0 else CommRing.zero
    have hRHS :
        finSum (fun i => CommRing.mul
          (if i = ⟨0, hn⟩ then CommRing.add x.a0 (x.c i) else x.c i)
          (if finSub hn k i = ⟨0, hn⟩ then CommRing.add y.a0 (y.c (finSub hn k i))
           else y.c (finSub hn k i))) =
        finSum (fun i => CommRing.mul
          (CommRing.add (ex i) (x.c i))
          (CommRing.add (ey (finSub hn k i)) (y.c (finSub hn k i)))) := by
      apply finSum_congr; intro i
      have h1 : (if i = ⟨0, hn⟩ then CommRing.add x.a0 (x.c i) else x.c i) =
                CommRing.add (ex i) (x.c i) := by
        dsimp [ex]; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi, CommRing.zero_add]
      have h2 : (if finSub hn k i = ⟨0, hn⟩ then CommRing.add y.a0 (y.c (finSub hn k i))
                 else y.c (finSub hn k i)) =
                CommRing.add (ey (finSub hn k i)) (y.c (finSub hn k i)) := by
        dsimp [ey]; by_cases hi : finSub hn k i = ⟨0, hn⟩ <;> simp [hi, CommRing.zero_add]
      rw [h1, h2]
    rw [hRHS]
    have hExp :
        finSum (fun i => CommRing.mul
          (CommRing.add (ex i) (x.c i))
          (CommRing.add (ey (finSub hn k i)) (y.c (finSub hn k i)))) =
        CommRing.add
          (CommRing.add
            (finSum (fun i => CommRing.mul (ex i) (ey (finSub hn k i))))
            (finSum (fun i => CommRing.mul (ex i) (y.c (finSub hn k i)))))
          (CommRing.add
            (finSum (fun i => CommRing.mul (x.c i) (ey (finSub hn k i))))
            (finSum (fun i => CommRing.mul (x.c i) (y.c (finSub hn k i))))) := by
      rw [← finSum_add, ← finSum_add, ← finSum_add]
      apply finSum_congr; intro i
      rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib]
    rw [hExp]
    have hT1 : finSum (fun i => CommRing.mul (ex i) (ey (finSub hn k i))) =
               if k = ⟨0, hn⟩ then CommRing.mul x.a0 y.a0 else CommRing.zero := by
      calc finSum (fun i => CommRing.mul (ex i) (ey (finSub hn k i)))
          = finSum (fun i => if i = ⟨0, hn⟩ then CommRing.mul x.a0 (ey (finSub hn k ⟨0, hn⟩)) else CommRing.zero) := by
              apply finSum_congr; intro i; dsimp [ex]
              by_cases hi : i = ⟨0, hn⟩
              · subst hi; simp
              · simp [hi, CommRing.zero_mul]
        _ = CommRing.mul x.a0 (ey (finSub hn k ⟨0, hn⟩)) := finSum_single ⟨0, hn⟩ _
        _ = if k = ⟨0, hn⟩ then CommRing.mul x.a0 y.a0 else CommRing.zero := by
              rw [finSub_zero hn k]; dsimp [ey]
              by_cases hk : k = ⟨0, hn⟩ <;> simp [hk, CommRing.mul_zero]
    have hT2 : finSum (fun i => CommRing.mul (ex i) (y.c (finSub hn k i))) =
               CommRing.mul x.a0 (y.c k) := by
      calc finSum (fun i => CommRing.mul (ex i) (y.c (finSub hn k i)))
          = finSum (fun i => if i = ⟨0, hn⟩ then CommRing.mul x.a0 (y.c (finSub hn k ⟨0, hn⟩)) else CommRing.zero) := by
              apply finSum_congr; intro i; dsimp [ex]
              by_cases hi : i = ⟨0, hn⟩
              · subst hi; simp
              · simp [hi, CommRing.zero_mul]
        _ = CommRing.mul x.a0 (y.c (finSub hn k ⟨0, hn⟩)) := finSum_single ⟨0, hn⟩ _
        _ = CommRing.mul x.a0 (y.c k) := by rw [finSub_zero hn k]
    have hT3 : finSum (fun i => CommRing.mul (x.c i) (ey (finSub hn k i))) =
               CommRing.mul y.a0 (x.c k) := by
      calc finSum (fun i => CommRing.mul (x.c i) (ey (finSub hn k i)))
          = finSum (fun i => if i = k then CommRing.mul (x.c k) y.a0 else CommRing.zero) := by
              apply finSum_congr; intro i; dsimp [ey]
              have hiff : finSub hn k i = ⟨0, hn⟩ ↔ i = k := by
                constructor
                · intro h
                  have h1 := congrArg (finSub hn k) h
                  rw [finSub_finSub hn k i, finSub_zero hn k] at h1
                  exact h1
                · intro h; subst h
                  apply Fin.ext; dsimp [finSub]
                  have hi : i.val < n := i.isLt
                  have hEq : i.val + (n - i.val) = n := by omega
                  rw [hEq, Nat.mod_self]
              by_cases hi : i = k
              · subst hi; simp [hiff.mpr rfl]
              · have hne : finSub hn k i ≠ ⟨0, hn⟩ := fun hc => hi (hiff.mp hc)
                simp [hi, hne, CommRing.mul_zero]
        _ = CommRing.mul (x.c k) y.a0 := finSum_single k _
        _ = CommRing.mul y.a0 (x.c k) := CommRing.mul_comm _ _
    rw [hT1, hT2, hT3]
    by_cases hk : k = ⟨0, hn⟩
    · simp only [hk, ite_true]
      rw [CommRing.add_assoc, CommRing.add_assoc]
    · simp only [hk, ite_false, CommRing.zero_add]
      rw [CommRing.add_assoc]

/-- `NCRNRing R n` is a commutative ring with unity (transported via `phi`). -/
@[instance_reducible]
def instCommRing (hn : 0 < n) : CommRing (NCRNRing R n) := by
  letI := CyclicGroupRing.instCommRing (R := R) hn
  have hPhiZero : phi hn (zero (R := R) (n := n)) = CommRing.zero := by
    apply Prod.ext; rfl
    apply CyclicGroupRing.ext; intro i
    change (if i = ⟨0, hn⟩ then CommRing.add CommRing.zero CommRing.zero else CommRing.zero) = CommRing.zero
    by_cases h : i = ⟨0, hn⟩ <;> simp [h, CommRing.zero_add]
  have hPhiOne : phi hn (one (R := R) (n := n)) = CommRing.one := by
    apply Prod.ext; rfl
    apply CyclicGroupRing.ext; intro i
    change (if i = ⟨0, hn⟩ then CommRing.add CommRing.one CommRing.zero else CommRing.zero) =
           (if i = ⟨0, hn⟩ then CommRing.one else CommRing.zero)
    by_cases h : i = ⟨0, hn⟩ <;> simp [h, CommRing.add_zero]
  have hPhiNeg : ∀ x : NCRNRing R n, phi hn (neg x) = CommRing.neg (phi hn x) := fun x => by
    apply Prod.ext; rfl
    apply CyclicGroupRing.ext; intro i
    change (if i = ⟨0, hn⟩ then CommRing.add (CommRing.neg x.a0) (CommRing.neg (x.c i)) else CommRing.neg (x.c i)) =
           CommRing.neg (if i = ⟨0, hn⟩ then CommRing.add x.a0 (x.c i) else x.c i)
    by_cases h : i = ⟨0, hn⟩ <;> simp [h, CommRing.neg_add]
  have hInj : ∀ {x y : NCRNRing R n}, phi hn x = phi hn y → x = y := fun h => by
    have := congrArg (phiInv hn) h
    rw [phiInv_phi, phiInv_phi] at this
    exact this
  exact {
    zero := zero
    one := one
    add := add
    neg := neg
    mul := mul hn
    add_assoc := fun a b c => hInj (by rw [phi_add, phi_add, phi_add, phi_add, CommRing.add_assoc])
    add_comm := fun a b => hInj (by rw [phi_add, phi_add, CommRing.add_comm])
    zero_add := fun a => hInj (by rw [phi_add, hPhiZero, CommRing.zero_add])
    add_left_neg := fun a => hInj (by rw [phi_add, hPhiNeg, hPhiZero, CommRing.add_left_neg])
    mul_assoc := fun a b c => hInj (by rw [phi_mul, phi_mul, phi_mul, phi_mul, CommRing.mul_assoc])
    mul_comm := fun a b => hInj (by rw [phi_mul, phi_mul, CommRing.mul_comm])
    one_mul := fun a => hInj (by rw [phi_mul, hPhiOne, CommRing.one_mul])
    left_distrib := fun a b c => hInj (by rw [phi_mul, phi_add, phi_add, phi_mul, phi_mul, CommRing.left_distrib])
  }

/-- Theorem 2.1: Universal Ring Splitting Isomorphism `R_n(I) ≃ R × R[C_n]`. -/
def ncrnSplitIso (hn : 0 < n) :
    letI := instCommRing (R := R) hn
    letI := CyclicGroupRing.instCommRing (R := R) hn
    RingIso (NCRNRing R n) (R × CyclicGroupRing R n) := by
  letI := instCommRing (R := R) hn
  letI := CyclicGroupRing.instCommRing (R := R) hn
  have hPhiZero : phi hn (zero (R := R) (n := n)) = CommRing.zero := by
    apply Prod.ext; rfl
    apply CyclicGroupRing.ext; intro i
    change (if i = ⟨0, hn⟩ then CommRing.add CommRing.zero CommRing.zero else CommRing.zero) = CommRing.zero
    by_cases h : i = ⟨0, hn⟩ <;> simp [h, CommRing.zero_add]
  have hPhiOne : phi hn (one (R := R) (n := n)) = CommRing.one := by
    apply Prod.ext; rfl
    apply CyclicGroupRing.ext; intro i
    change (if i = ⟨0, hn⟩ then CommRing.add CommRing.one CommRing.zero else CommRing.zero) =
           (if i = ⟨0, hn⟩ then CommRing.one else CommRing.zero)
    by_cases h : i = ⟨0, hn⟩ <;> simp [h, CommRing.add_zero]
  let f : RingHom (NCRNRing R n) (R × CyclicGroupRing R n) := {
    toFun := phi hn
    map_zero := hPhiZero
    map_one := hPhiOne
    map_add := phi_add hn
    map_mul := phi_mul hn
  }
  have hInvInj : ∀ {x y : NCRNRing R n}, phi hn x = phi hn y → x = y := fun h => by
    have := congrArg (phiInv hn) h
    rw [phiInv_phi, phiInv_phi] at this
    exact this
  let g : RingHom (R × CyclicGroupRing R n) (NCRNRing R n) := {
    toFun := phiInv hn
    map_zero := hInvInj (by rw [phi_phiInv]; exact hPhiZero.symm)
    map_one := hInvInj (by rw [phi_phiInv]; exact hPhiOne.symm)
    map_add := fun a b => hInvInj (by
      have h1 : phi hn (add (phiInv hn a) (phiInv hn b)) = CommRing.add a b := by
        rw [phi_add, phi_phiInv, phi_phiInv]
      rw [phi_phiInv]; exact h1.symm)
    map_mul := fun a b => hInvInj (by
      have h1 : phi hn (mul hn (phiInv hn a) (phiInv hn b)) = CommRing.mul a b := by
        rw [phi_mul, phi_phiInv, phi_phiInv]
      rw [phi_phiInv]; exact h1.symm)
  }
  exact ⟨f, g, phiInv_phi hn, phi_phiInv hn⟩

/-- The distinguished cyclic identity indeterminacy `I_n ∈ R_n(I)`. -/
def elemIn (hn : 0 < n) : NCRNRing R n :=
  ⟨CommRing.zero, fun i => if i = ⟨0, hn⟩ then CommRing.one else CommRing.zero⟩

/-- Theorem 2.2: `I_n` is a nontrivial central idempotent and `R_n(I)` is never a domain. -/
theorem elemIn_idempotent (hn : 0 < n) :
    letI := instCommRing (R := R) hn
    CommRing.mul (elemIn hn) (elemIn hn) = elemIn (R := R) hn := by
  letI := instCommRing (R := R) hn
  letI := CyclicGroupRing.instCommRing (R := R) hn
  have hPhi : phi hn (elemIn (R := R) hn) = (CommRing.zero, CyclicGroupRing.one hn) := by
    apply Prod.ext; rfl
    apply CyclicGroupRing.ext; intro i
    dsimp [phi, elemIn, CyclicGroupRing.one]
    by_cases h : i = ⟨0, hn⟩ <;> simp [h, CommRing.zero_add]
  have h1 : phi hn (CommRing.mul (elemIn (R := R) hn) (elemIn hn)) = phi hn (elemIn hn) := by
    change phi hn (mul hn (elemIn hn) (elemIn hn)) = _
    rw [phi_mul, hPhi]
    apply Prod.ext
    · exact CommRing.zero_mul CommRing.zero
    · exact CommRing.one_mul (CyclicGroupRing.one hn)
  have h2 := congrArg (phiInv hn) h1
  rw [phiInv_phi, phiInv_phi] at h2
  exact h2

theorem ncrn_has_zero_divisors (hn : 0 < n) (hnt : (CommRing.zero : R) ≠ CommRing.one) :
    letI := instCommRing (R := R) hn
    ∃ x y : NCRNRing R n,
      x ≠ CommRing.zero ∧ y ≠ CommRing.zero ∧ CommRing.mul x y = CommRing.zero := by
  letI := instCommRing (R := R) hn
  refine ⟨CommRing.sub CommRing.one (elemIn hn), elemIn hn, ?_, ?_, ?_⟩
  · intro h
    have h0 : CommRing.add CommRing.one (CommRing.neg (CommRing.zero : R)) = CommRing.zero :=
      congrArg NCRNRing.a0 h
    rw [CommRing.neg_zero, CommRing.add_zero] at h0
    exact hnt h0.symm
  · intro h
    have hc : (if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then (CommRing.one : R) else CommRing.zero) = CommRing.zero :=
      congrFun (congrArg NCRNRing.c h) ⟨0, hn⟩
    simp only [ite_true] at hc
    exact hnt hc.symm
  · rw [CommRing.sub_mul, CommRing.one_mul, elemIn_idempotent hn, CommRing.sub_self]

end NCRNRing

/-! ### Spectral DFT Isomorphism for `R[C_n]` and `R_n(I)` -/

section SpectralDFT

variable {R : Type} [CommRing R] {n : Nat}

/-- Primitive n-th root of unity in a commutative ring `R` (with `n` invertible). -/
structure PrimRootOfUnity (R : Type) [CommRing R] (n : Nat) where
  hn : 0 < n
  zeta : R
  nInv : R
  n_mul_nInv : CommRing.mul (CommRing.natCast n) nInv = CommRing.one
  zeta_pow_n : CommRing.pow zeta n = CommRing.one
  sum_pow_zero : ∀ j : Fin n, j.val ≠ 0 →
    finSum (fun k : Fin n => CommRing.pow zeta (j.val * k.val)) = CommRing.zero

theorem PrimRootOfUnity.pow_mod (pr : PrimRootOfUnity R n) (m : Nat) :
    CommRing.pow pr.zeta (m % n) = CommRing.pow pr.zeta m := by
  have hdiv : n * (m / n) + m % n = m := Nat.div_add_mod m n
  calc CommRing.pow pr.zeta (m % n)
      = CommRing.mul CommRing.one (CommRing.pow pr.zeta (m % n)) := (CommRing.one_mul _).symm
    _ = CommRing.mul (CommRing.pow (CommRing.pow pr.zeta n) (m / n))
          (CommRing.pow pr.zeta (m % n)) := by rw [pr.zeta_pow_n, CommRing.one_pow]
    _ = CommRing.mul (CommRing.pow pr.zeta (n * (m / n)))
          (CommRing.pow pr.zeta (m % n)) := by rw [CommRing.pow_mul]
    _ = CommRing.pow pr.zeta (n * (m / n) + m % n) := (CommRing.pow_add _ _ _).symm
    _ = CommRing.pow pr.zeta m := by rw [hdiv]

theorem PrimRootOfUnity.orthogonality (pr : PrimRootOfUnity R n) (a b : Fin n) :
    finSum (fun j : Fin n =>
      CommRing.mul (CommRing.pow pr.zeta (j.val * a.val))
        (CommRing.pow pr.zeta (j.val * (n - b.val)))) =
    if a = b then CommRing.natCast n else CommRing.zero := by
  have hSimp :
      finSum (fun j : Fin n =>
        CommRing.mul (CommRing.pow pr.zeta (j.val * a.val))
          (CommRing.pow pr.zeta (j.val * (n - b.val)))) =
      finSum (fun j : Fin n =>
        CommRing.pow pr.zeta ((finSub pr.hn a b).val * j.val)) := by
    apply finSum_congr; intro j
    rw [← CommRing.pow_add, ← Nat.mul_add]
    have hmod : (j.val * (a.val + (n - b.val))) % n =
                (((a.val + (n - b.val)) % n) * j.val) % n := by
      calc (j.val * (a.val + (n - b.val))) % n
          = ((a.val + (n - b.val)) * j.val) % n := by rw [Nat.mul_comm]
        _ = (((a.val + (n - b.val)) % n) * (j.val % n)) % n := Nat.mul_mod _ _ _
        _ = (((a.val + (n - b.val)) % n % n) * (j.val % n)) % n := by rw [Nat.mod_mod]
        _ = (((a.val + (n - b.val)) % n) * j.val) % n := (Nat.mul_mod _ _ _).symm
    rw [← pr.pow_mod (j.val * (a.val + (n - b.val))), hmod, pr.pow_mod]
    rfl
  rw [hSimp]
  by_cases hab : a = b
  · subst hab
    have h0 : (finSub pr.hn a a).val = 0 := by
      dsimp [finSub]
      have ha : a.val < n := a.isLt
      have hEq : a.val + (n - a.val) = n := by omega
      rw [hEq, Nat.mod_self]
    simp only [ite_true]
    rw [finSum_congr (fun j => by rw [h0, Nat.zero_mul, CommRing.pow_zero])]
    exact finSum_const_one
  · simp only [hab, ite_false]
    apply pr.sum_pow_zero (finSub pr.hn a b)
    intro h0
    apply hab
    have hEq : finSub pr.hn a b = ⟨0, pr.hn⟩ := Fin.ext h0
    have h1 := congrArg (finAdd pr.hn · b) hEq
    rw [finAdd_finSub] at h1
    rw [h1]
    apply Fin.ext; dsimp [finAdd]
    rw [Nat.zero_add, Nat.mod_eq_of_lt b.isLt]

/-- Discrete Fourier Transform `DFT : R[C_n] → (Fin n → R)`. -/
def dftFun (pr : PrimRootOfUnity R n) (u : CyclicGroupRing R n) : Fin n → R :=
  fun j => finSum (fun k : Fin n => CommRing.mul (u.coeff k) (CommRing.pow pr.zeta (j.val * k.val)))

/-- Inverse Discrete Fourier Transform `IDFT : (Fin n → R) → R[C_n]`. -/
def idftFun (pr : PrimRootOfUnity R n) (v : Fin n → R) : CyclicGroupRing R n :=
  ⟨fun k => CommRing.mul pr.nInv
    (finSum (fun j : Fin n => CommRing.mul (v j) (CommRing.pow pr.zeta (j.val * (n - k.val)))))⟩

theorem idft_dft (pr : PrimRootOfUnity R n) (u : CyclicGroupRing R n) :
    idftFun pr (dftFun pr u) = u := by
  apply CyclicGroupRing.ext; intro k
  dsimp [idftFun, dftFun]
  have hInner :
      finSum (fun j : Fin n => CommRing.mul
        (finSum (fun m : Fin n => CommRing.mul (u.coeff m) (CommRing.pow pr.zeta (j.val * m.val))))
        (CommRing.pow pr.zeta (j.val * (n - k.val)))) =
      CommRing.mul (CommRing.natCast n) (u.coeff k) := by
    calc finSum (fun j : Fin n => CommRing.mul
            (finSum (fun m : Fin n => CommRing.mul (u.coeff m) (CommRing.pow pr.zeta (j.val * m.val))))
            (CommRing.pow pr.zeta (j.val * (n - k.val))))
        = finSum (fun j : Fin n => finSum (fun m : Fin n =>
            CommRing.mul (u.coeff m)
              (CommRing.mul (CommRing.pow pr.zeta (j.val * m.val))
                (CommRing.pow pr.zeta (j.val * (n - k.val)))))) := by
            apply finSum_congr; intro j
            rw [← finSum_mul_right]
            apply finSum_congr; intro m; exact CommRing.mul_assoc _ _ _
      _ = finSum (fun m => finSum (fun j =>
            CommRing.mul (u.coeff m)
              (CommRing.mul (CommRing.pow pr.zeta (j.val * m.val))
                (CommRing.pow pr.zeta (j.val * (n - k.val)))))) := finSum_swap _
      _ = finSum (fun m => CommRing.mul (u.coeff m)
            (if m = k then CommRing.natCast n else CommRing.zero)) := by
            apply finSum_congr; intro m
            rw [finSum_mul_left, pr.orthogonality m k]
      _ = finSum (fun m => if m = k then CommRing.mul (u.coeff k) (CommRing.natCast n) else CommRing.zero) := by
            apply finSum_congr; intro m
            by_cases hm : m = k
            · subst hm; simp
            · simp [hm, CommRing.mul_zero]
      _ = CommRing.mul (u.coeff k) (CommRing.natCast n) := finSum_single k _
      _ = CommRing.mul (CommRing.natCast n) (u.coeff k) := CommRing.mul_comm _ _
  rw [hInner, ← CommRing.mul_assoc, CommRing.mul_comm pr.nInv, pr.n_mul_nInv, CommRing.one_mul]

theorem dft_idft (pr : PrimRootOfUnity R n) (v : Fin n → R) :
    dftFun pr (idftFun pr v) = v := by
  funext j
  dsimp [dftFun, idftFun]
  have hStep :
      finSum (fun k : Fin n => CommRing.mul
        (CommRing.mul pr.nInv
          (finSum (fun m : Fin n => CommRing.mul (v m) (CommRing.pow pr.zeta (m.val * (n - k.val))))))
        (CommRing.pow pr.zeta (j.val * k.val))) =
      CommRing.mul pr.nInv
        (finSum (fun m : Fin n => CommRing.mul (v m)
          (finSum (fun k : Fin n => CommRing.mul (CommRing.pow pr.zeta (k.val * j.val))
            (CommRing.pow pr.zeta (k.val * (n - m.val))))))) := by
    calc finSum (fun k : Fin n => CommRing.mul
            (CommRing.mul pr.nInv
              (finSum (fun m : Fin n => CommRing.mul (v m) (CommRing.pow pr.zeta (m.val * (n - k.val))))))
            (CommRing.pow pr.zeta (j.val * k.val)))
        = finSum (fun k : Fin n => CommRing.mul pr.nInv
            (finSum (fun m : Fin n => CommRing.mul (v m)
              (CommRing.mul (CommRing.pow pr.zeta (j.val * k.val))
                (CommRing.pow pr.zeta (m.val * (n - k.val))))))) := by
            apply finSum_congr; intro k
            rw [CommRing.mul_assoc, ← finSum_mul_right]
            congr 1; apply finSum_congr; intro m
            rw [CommRing.mul_assoc, CommRing.mul_comm (CommRing.pow pr.zeta (m.val * (n - k.val)))]
      _ = CommRing.mul pr.nInv
            (finSum (fun k : Fin n => finSum (fun m : Fin n => CommRing.mul (v m)
              (CommRing.mul (CommRing.pow pr.zeta (j.val * k.val))
                (CommRing.pow pr.zeta (m.val * (n - k.val))))))) := finSum_mul_left _ _
      _ = CommRing.mul pr.nInv
            (finSum (fun m : Fin n => CommRing.mul (v m)
              (finSum (fun k : Fin n => CommRing.mul (CommRing.pow pr.zeta (k.val * j.val))
                (CommRing.pow pr.zeta (k.val * (n - m.val))))))) := by
            congr 1
            rw [finSum_swap]
            apply finSum_congr; intro m
            rw [finSum_mul_left]
            congr 1; apply finSum_congr; intro k
            congr 1
            · rw [Nat.mul_comm]
            · -- Show m*(n-k) ≡ k*(n-m) (mod n)
              have hmod : (m.val * (n - k.val)) % n = (k.val * (n - m.val)) % n := by
                have hm : m.val < n := m.isLt
                have hk : k.val < n := k.isLt
                have h1 : m.val * (n - k.val) + m.val * k.val = m.val * n := by
                  rw [← Nat.mul_add]; congr 1; omega
                have h2 : k.val * (n - m.val) + m.val * k.val = k.val * n := by
                  rw [Nat.mul_comm m.val k.val, ← Nat.mul_add]; congr 1; omega
                have h3 : (m.val * (n - k.val) + m.val * k.val) % n = 0 := by
                  rw [h1, Nat.mul_mod_left]
                have h4 : (k.val * (n - m.val) + m.val * k.val) % n = 0 := by
                  rw [h2, Nat.mul_mod_left]
                have h5 : ((m.val * (n - k.val)) % n + (m.val * k.val) % n) % n = 0 := by
                  rw [← Nat.add_mod]; exact h3
                have h6 : ((k.val * (n - m.val)) % n + (m.val * k.val) % n) % n = 0 := by
                  rw [← Nat.add_mod]; exact h4
                have ha := Nat.mod_lt (m.val * (n - k.val)) pr.hn
                have hb := Nat.mod_lt (k.val * (n - m.val)) pr.hn
                have hc := Nat.mod_lt (m.val * k.val) pr.hn
                have hA : (m.val * (n - k.val)) % n + (m.val * k.val) % n = 0 ∨
                          (m.val * (n - k.val)) % n + (m.val * k.val) % n = n := by
                  by_cases hlt : (m.val * (n - k.val)) % n + (m.val * k.val) % n < n
                  · left; rw [Nat.mod_eq_of_lt hlt] at h5; exact h5
                  · right
                    have hsub : ((m.val * (n - k.val)) % n + (m.val * k.val) % n - n) % n = 0 := by
                      have hEq : (m.val * (n - k.val)) % n + (m.val * k.val) % n =
                                 ((m.val * (n - k.val)) % n + (m.val * k.val) % n - n) + n := by omega
                      rw [hEq, Nat.add_mod_right] at h5; exact h5
                    rw [Nat.mod_eq_of_lt (by omega)] at hsub
                    omega
                have hB : (k.val * (n - m.val)) % n + (m.val * k.val) % n = 0 ∨
                          (k.val * (n - m.val)) % n + (m.val * k.val) % n = n := by
                  by_cases hlt : (k.val * (n - m.val)) % n + (m.val * k.val) % n < n
                  · left; rw [Nat.mod_eq_of_lt hlt] at h6; exact h6
                  · right
                    have hsub : ((k.val * (n - m.val)) % n + (m.val * k.val) % n - n) % n = 0 := by
                      have hEq : (k.val * (n - m.val)) % n + (m.val * k.val) % n =
                                 ((k.val * (n - m.val)) % n + (m.val * k.val) % n - n) + n := by omega
                      rw [hEq, Nat.add_mod_right] at h6; exact h6
                    rw [Nat.mod_eq_of_lt (by omega)] at hsub
                    omega
                omega
              rw [← pr.pow_mod (m.val * (n - k.val)), hmod, pr.pow_mod]
  rw [hStep]
  have hSum :
      finSum (fun m : Fin n => CommRing.mul (v m)
        (finSum (fun k : Fin n => CommRing.mul (CommRing.pow pr.zeta (k.val * j.val))
          (CommRing.pow pr.zeta (k.val * (n - m.val)))))) =
      CommRing.mul (CommRing.natCast n) (v j) := by
    calc finSum (fun m : Fin n => CommRing.mul (v m)
            (finSum (fun k : Fin n => CommRing.mul (CommRing.pow pr.zeta (k.val * j.val))
              (CommRing.pow pr.zeta (k.val * (n - m.val))))))
        = finSum (fun m : Fin n => CommRing.mul (v m) (if j = m then CommRing.natCast n else CommRing.zero)) := by
            apply finSum_congr; intro m; rw [pr.orthogonality j m]
      _ = finSum (fun m => if j = m then CommRing.mul (v j) (CommRing.natCast n) else CommRing.zero) := by
            apply finSum_congr; intro m
            by_cases hm : j = m
            · subst hm; simp
            · simp [hm, CommRing.mul_zero]
      _ = CommRing.mul (v j) (CommRing.natCast n) := finSum_single' j _
      _ = CommRing.mul (CommRing.natCast n) (v j) := CommRing.mul_comm _ _
  rw [hSum, ← CommRing.mul_assoc, CommRing.mul_comm pr.nInv, pr.n_mul_nInv, CommRing.one_mul]

theorem dft_mul (pr : PrimRootOfUnity R n) (u v : CyclicGroupRing R n) :
    letI := CyclicGroupRing.instCommRing (R := R) pr.hn
    dftFun pr (CommRing.mul u v) = CommRing.mul (dftFun pr u) (dftFun pr v) := by
  letI := CyclicGroupRing.instCommRing (R := R) pr.hn
  funext j
  dsimp [dftFun, CommRing.mul, CyclicGroupRing.mul]
  calc finSum (fun k => CommRing.mul
          (finSum (fun i => CommRing.mul (u.coeff i) (v.coeff (finSub pr.hn k i))))
          (CommRing.pow pr.zeta (j.val * k.val)))
      = finSum (fun k => finSum (fun i =>
          CommRing.mul (CommRing.mul (u.coeff i) (v.coeff (finSub pr.hn k i)))
            (CommRing.pow pr.zeta (j.val * k.val)))) :=
          finSum_congr (fun k => (finSum_mul_right _ _).symm)
    _ = finSum (fun i => finSum (fun k =>
          CommRing.mul (CommRing.mul (u.coeff i) (v.coeff (finSub pr.hn k i)))
            (CommRing.pow pr.zeta (j.val * k.val)))) := finSum_swap _
    _ = finSum (fun i => finSum (fun m =>
          CommRing.mul (CommRing.mul (u.coeff i) (v.coeff m))
            (CommRing.pow pr.zeta (j.val * (finAdd pr.hn m i).val)))) := by
          apply finSum_congr; intro i
          calc finSum (fun k => CommRing.mul (CommRing.mul (u.coeff i) (v.coeff (finSub pr.hn k i)))
                  (CommRing.pow pr.zeta (j.val * k.val)))
              = finSum (fun m => CommRing.mul
                  (CommRing.mul (u.coeff i) (v.coeff (finSub pr.hn (finAdd pr.hn m i) i)))
                  (CommRing.pow pr.zeta (j.val * (finAdd pr.hn m i).val))) :=
                  (finSum_bijective
                    (fun k => CommRing.mul (CommRing.mul (u.coeff i) (v.coeff (finSub pr.hn k i)))
                      (CommRing.pow pr.zeta (j.val * k.val)))
                    (fun m => finAdd pr.hn m i) (fun k => finSub pr.hn k i)
                    (fun k => finAdd_finSub pr.hn k i) (fun m => finSub_finAdd pr.hn m i)).symm
            _ = finSum (fun m => CommRing.mul (CommRing.mul (u.coeff i) (v.coeff m))
                  (CommRing.pow pr.zeta (j.val * (finAdd pr.hn m i).val))) :=
                  finSum_congr (fun m => by rw [finSub_finAdd pr.hn m i])
    _ = finSum (fun i => CommRing.mul (CommRing.mul (u.coeff i) (CommRing.pow pr.zeta (j.val * i.val)))
          (finSum (fun m => CommRing.mul (v.coeff m) (CommRing.pow pr.zeta (j.val * m.val))))) := by
          apply finSum_congr; intro i
          rw [← finSum_mul_left]
          apply finSum_congr; intro m
          have hpow : CommRing.pow pr.zeta (j.val * (finAdd pr.hn m i).val) =
                      CommRing.mul (CommRing.pow pr.zeta (j.val * i.val))
                        (CommRing.pow pr.zeta (j.val * m.val)) := by
            dsimp [finAdd]
            have hmod : (j.val * ((m.val + i.val) % n)) % n = (j.val * i.val + j.val * m.val) % n := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_comm m.val i.val, Nat.mul_add]
            rw [← pr.pow_mod (j.val * ((m.val + i.val) % n)), hmod, pr.pow_mod, CommRing.pow_add]
          rw [hpow]
          rw [CommRing.mul_assoc, CommRing.mul_assoc,
              ← CommRing.mul_assoc (v.coeff m) (CommRing.pow pr.zeta (j.val * i.val)),
              CommRing.mul_comm (v.coeff m) (CommRing.pow pr.zeta (j.val * i.val)),
              CommRing.mul_assoc (CommRing.pow pr.zeta (j.val * i.val))]
    _ = CommRing.mul
          (finSum (fun i => CommRing.mul (u.coeff i) (CommRing.pow pr.zeta (j.val * i.val))))
          (finSum (fun m => CommRing.mul (v.coeff m) (CommRing.pow pr.zeta (j.val * m.val)))) :=
          finSum_mul_right _ _

/-- Theorem 2.3a: Spectral DFT Ring Isomorphism `R[C_n] ≃ (Fin n → R)`. -/
def dftIso (pr : PrimRootOfUnity R n) :
    letI := CyclicGroupRing.instCommRing (R := R) pr.hn
    RingIso (CyclicGroupRing R n) (Fin n → R) := by
  letI := CyclicGroupRing.instCommRing (R := R) pr.hn
  let f : RingHom (CyclicGroupRing R n) (Fin n → R) := {
    toFun := dftFun pr
    map_zero := funext fun j => by
      change finSum (fun k : Fin n => CommRing.mul CommRing.zero (CommRing.pow pr.zeta (j.val * k.val))) = CommRing.zero
      rw [finSum_congr (fun k => CommRing.zero_mul _), finSum_zero]
    map_one := funext fun j => by
      change finSum (fun k : Fin n => CommRing.mul
        (if k = ⟨0, pr.hn⟩ then CommRing.one else CommRing.zero)
        (CommRing.pow pr.zeta (j.val * k.val))) = CommRing.one
      calc finSum (fun k : Fin n => CommRing.mul (if k = ⟨0, pr.hn⟩ then CommRing.one else CommRing.zero)
              (CommRing.pow pr.zeta (j.val * k.val)))
          = finSum (fun k : Fin n => if k = ⟨0, pr.hn⟩ then CommRing.one else CommRing.zero) := by
              apply finSum_congr; intro k
              by_cases hk : k = ⟨0, pr.hn⟩
              · subst hk; simp [CommRing.one_mul, CommRing.pow_zero]
              · simp [hk, CommRing.zero_mul]
        _ = CommRing.one := finSum_single ⟨0, pr.hn⟩ CommRing.one
    map_add := fun u v => funext fun j => by
      change finSum (fun k : Fin n => CommRing.mul (CommRing.add (u.coeff k) (v.coeff k))
        (CommRing.pow pr.zeta (j.val * k.val))) =
        CommRing.add (dftFun pr u j) (dftFun pr v j)
      dsimp [dftFun]
      rw [← finSum_add]
      apply finSum_congr; intro k; exact CommRing.right_distrib _ _ _
    map_mul := dft_mul pr
  }
  have hInj : ∀ {u v : CyclicGroupRing R n}, dftFun pr u = dftFun pr v → u = v := fun h => by
    have := congrArg (idftFun pr) h
    rw [idft_dft, idft_dft] at this
    exact this
  let g : RingHom (Fin n → R) (CyclicGroupRing R n) := {
    toFun := idftFun pr
    map_zero := hInj (by rw [dft_idft]; exact f.map_zero.symm)
    map_one := hInj (by rw [dft_idft]; exact f.map_one.symm)
    map_add := fun a b => hInj (by
      have h1 : f.toFun (CommRing.add (idftFun pr a) (idftFun pr b)) = CommRing.add a b := by
        rw [f.map_add]; change CommRing.add (dftFun pr (idftFun pr a)) (dftFun pr (idftFun pr b)) = _
        rw [dft_idft, dft_idft]
      rw [dft_idft]; exact h1.symm)
    map_mul := fun a b => hInj (by
      have h1 : f.toFun (CommRing.mul (idftFun pr a) (idftFun pr b)) = CommRing.mul a b := by
        rw [f.map_mul]; change CommRing.mul (dftFun pr (idftFun pr a)) (dftFun pr (idftFun pr b)) = _
        rw [dft_idft, dft_idft]
      rw [dft_idft]; exact h1.symm)
  }
  exact ⟨f, g, idft_dft pr, dft_idft pr⟩

/-- Product of `id` and a `RingIso` on the second factor. -/
def prodRingIsoRight {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (e : RingIso B C) : RingIso (A × B) (A × C) where
  toHom := {
    toFun := fun p => (p.1, e.toHom.toFun p.2)
    map_zero := Prod.ext rfl e.toHom.map_zero
    map_one := Prod.ext rfl e.toHom.map_one
    map_add := fun x y => Prod.ext rfl (e.toHom.map_add x.2 y.2)
    map_mul := fun x y => Prod.ext rfl (e.toHom.map_mul x.2 y.2)
  }
  invHom := {
    toFun := fun p => (p.1, e.invHom.toFun p.2)
    map_zero := Prod.ext rfl e.invHom.map_zero
    map_one := Prod.ext rfl e.invHom.map_one
    map_add := fun x y => Prod.ext rfl (e.invHom.map_add x.2 y.2)
    map_mul := fun x y => Prod.ext rfl (e.invHom.map_mul x.2 y.2)
  }
  left_inv := fun p => Prod.ext rfl (e.left_inv p.2)
  right_inv := fun p => Prod.ext rfl (e.right_inv p.2)

/-- Theorem 2.3b: Full Spectral Ring Isomorphism `R_n(I) ≃ R × (Fin n → R)`. -/
def ncrnSpectralIso (pr : PrimRootOfUnity R n) :
    letI := NCRNRing.instCommRing (R := R) pr.hn
    RingIso (NCRNRing R n) (R × (Fin n → R)) := by
  letI := NCRNRing.instCommRing (R := R) pr.hn
  letI := CyclicGroupRing.instCommRing (R := R) pr.hn
  exact RingIso.trans (NCRNRing.ncrnSplitIso pr.hn) (prodRingIsoRight (dftIso pr))

end SpectralDFT

/-! ## Section 3: Projective Weierstrass Elliptic Curves Over Commutative Rings and `R_n(I)` -/

/-- Explicit bijection between types. -/
structure Equiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a : α, invFun (toFun a) = a
  right_inv : ∀ b : β, toFun (invFun b) = b

namespace Equiv

def symm {α β : Type} (e : Equiv α β) : Equiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans {α β γ : Type} (e1 : Equiv α β) (e2 : Equiv β γ) : Equiv α γ where
  toFun a := e2.toFun (e1.toFun a)
  invFun c := e1.invFun (e2.invFun c)
  left_inv a := by rw [e2.left_inv, e1.left_inv]
  right_inv c := by rw [e1.right_inv, e2.right_inv]

def prodCongr {α1 β1 α2 β2 : Type} (e1 : Equiv α1 β1) (e2 : Equiv α2 β2) :
    Equiv (α1 × α2) (β1 × β2) where
  toFun p := (e1.toFun p.1, e2.toFun p.2)
  invFun q := (e1.invFun q.1, e2.invFun q.2)
  left_inv p := Prod.ext (e1.left_inv p.1) (e2.left_inv p.2)
  right_inv q := Prod.ext (e1.right_inv q.1) (e2.right_inv q.2)

def refl (α : Type) : Equiv α α where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl

end Equiv

section EllipticCurveDef

variable {S : Type} [CommRing S]

/-- Core discriminant `4 A^3 + 27 B^2` of a short Weierstrass equation `Y^2 Z = X^3 + A X Z^2 + B Z^3`. -/
def weierstrassDiscCore (A B : S) : S :=
  CommRing.add
    (CommRing.mul (CommRing.natCast 4) (CommRing.pow A 3))
    (CommRing.mul (CommRing.natCast 27) (CommRing.pow B 2))

/-- Full discriminant `Δ(A, B) = -16 (4 A^3 + 27 B^2)`. -/
def weierstrassDisc (A B : S) : S :=
  CommRing.neg (CommRing.mul (CommRing.natCast 16) (weierstrassDiscCore A B))

/-- Nonsingularity condition over any commutative ring `S`: `Δ(A, B) ∈ Sˣ`. -/
def IsNonsingular (A B : S) : Prop :=
  CommRing.IsUnit (weierstrassDisc A B)

theorem RingHom.map_weierstrassDiscCore {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (f : RingHom S1 S2) (A B : S1) :
    f.toFun (weierstrassDiscCore A B) = weierstrassDiscCore (f.toFun A) (f.toFun B) := by
  unfold weierstrassDiscCore
  rw [f.map_add, f.map_mul, f.map_mul, f.map_natCast, f.map_natCast, f.map_pow, f.map_pow]

theorem RingHom.map_weierstrassDisc {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (f : RingHom S1 S2) (A B : S1) :
    f.toFun (weierstrassDisc A B) = weierstrassDisc (f.toFun A) (f.toFun B) := by
  unfold weierstrassDisc
  rw [f.map_neg, f.map_mul, f.map_natCast, RingHom.map_weierstrassDiscCore]

theorem RingIso.isNonsingular_iff {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (e : RingIso S1 S2) (A B : S1) :
    IsNonsingular (e.toHom.toFun A) (e.toHom.toFun B) ↔ IsNonsingular A B := by
  unfold IsNonsingular
  rw [← RingHom.map_weierstrassDisc e.toHom A B]
  exact e.isUnit_iff (weierstrassDisc A B)

theorem isNonsingular_prod_iff {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (A : S1 × S2) (B : S1 × S2) :
    IsNonsingular A B ↔ IsNonsingular A.1 B.1 ∧ IsNonsingular A.2 B.2 := by
  unfold IsNonsingular
  have hDisc : weierstrassDisc A B = (weierstrassDisc A.1 B.1, weierstrassDisc A.2 B.2) := by
    apply Prod.ext <;> rfl
  rw [hDisc]
  exact isUnit_prod_iff _

theorem isNonsingular_pi_iff {n : Nat} {R : Type} [CommRing R]
    (A B : Fin n → R) :
    IsNonsingular A B ↔ ∀ j : Fin n, IsNonsingular (A j) (B j) := by
  unfold IsNonsingular
  have hDisc : weierstrassDisc A B = fun j => weierstrassDisc (A j) (B j) := by
    funext j; rfl
  rw [hDisc]
  exact isUnit_pi_iff _

/-- Theorem 3.1: Exact Nonsingularity Criterion in `R_n(I)`. -/
theorem ncrn_nonsingular_iff {R : Type} [CommRing R] {n : Nat} (hn : 0 < n)
    (A B : NCRNRing R n) :
    letI := NCRNRing.instCommRing (R := R) hn
    letI := CyclicGroupRing.instCommRing (R := R) hn
    IsNonsingular A B ↔
      IsNonsingular (NCRNRing.phi hn A).1 (NCRNRing.phi hn B).1 ∧
      IsNonsingular (NCRNRing.phi hn A).2 (NCRNRing.phi hn B).2 := by
  letI := NCRNRing.instCommRing (R := R) hn
  letI := CyclicGroupRing.instCommRing (R := R) hn
  have h1 := (RingIso.isNonsingular_iff (NCRNRing.ncrnSplitIso (R := R) hn) A B).symm
  rw [h1]
  exact isNonsingular_prod_iff (NCRNRing.phi hn A) (NCRNRing.phi hn B)

/-- Theorem 3.2: Spectral Nonsingularity Criterion in `R_n(I)` under DFT hypotheses. -/
theorem ncrn_spectral_nonsingular_iff {R : Type} [CommRing R] {n : Nat}
    (pr : PrimRootOfUnity R n) (A B : NCRNRing R n) :
    letI := NCRNRing.instCommRing (R := R) pr.hn
    IsNonsingular A B ↔
      IsNonsingular A.a0 B.a0 ∧
      ∀ j : Fin n, IsNonsingular (dftFun pr (NCRNRing.phi pr.hn A).2 j)
                                 (dftFun pr (NCRNRing.phi pr.hn B).2 j) := by
  letI := NCRNRing.instCommRing (R := R) pr.hn
  letI := CyclicGroupRing.instCommRing (R := R) pr.hn
  rw [ncrn_nonsingular_iff pr.hn A B]
  have h2 := (RingIso.isNonsingular_iff (dftIso pr) (NCRNRing.phi pr.hn A).2 (NCRNRing.phi pr.hn B).2).symm
  rw [h2, isNonsingular_pi_iff]
  rfl

/-- The j-invariant `j(A, B) = 1728 · 4 A^3 · (4 A^3 + 27 B^2)⁻¹` given a unit witness for `4 A^3 + 27 B^2`. -/
def jInvariant (A _B : S) (dInv : S) : S :=
  CommRing.mul (CommRing.natCast 1728)
    (CommRing.mul (CommRing.mul (CommRing.natCast 4) (CommRing.pow A 3)) dInv)

/-- Theorem 3.3a: Invariance of the j-invariant under unit scaling `(A, B) ↦ (u^4 A, u^6 B)`. -/
theorem jInvariant_unit_scaling (A B dInv : S)
    (hd : CommRing.mul (weierstrassDiscCore A B) dInv = CommRing.one)
    (u : CommRing.RingUnit S) :
    let A' := CommRing.mul (CommRing.pow u.val 4) A
    let B' := CommRing.mul (CommRing.pow u.val 6) B
    let dInv' := CommRing.mul (CommRing.pow u.inv 12) dInv
    CommRing.mul (weierstrassDiscCore A' B') dInv' = CommRing.one ∧
    jInvariant A' B' dInv' = jInvariant A B dInv := by
  dsimp only
  have hu12 : CommRing.mul (CommRing.pow u.val 12) (CommRing.pow u.inv 12) = CommRing.one := by
    rw [← CommRing.mul_pow, u.mul_inv, CommRing.one_pow]
  have hA3 : CommRing.pow (CommRing.mul (CommRing.pow u.val 4) A) 3 =
             CommRing.mul (CommRing.pow u.val 12) (CommRing.pow A 3) := by
    rw [CommRing.mul_pow, ← CommRing.pow_mul]
  have hB2 : CommRing.pow (CommRing.mul (CommRing.pow u.val 6) B) 2 =
             CommRing.mul (CommRing.pow u.val 12) (CommRing.pow B 2) := by
    rw [CommRing.mul_pow, ← CommRing.pow_mul]
  have hCore : weierstrassDiscCore (CommRing.mul (CommRing.pow u.val 4) A)
                 (CommRing.mul (CommRing.pow u.val 6) B) =
               CommRing.mul (CommRing.pow u.val 12) (weierstrassDiscCore A B) := by
    unfold weierstrassDiscCore
    rw [hA3, hB2]
    rw [← CommRing.mul_assoc (CommRing.natCast 4), CommRing.mul_comm (CommRing.natCast 4) (CommRing.pow u.val 12),
        CommRing.mul_assoc (CommRing.pow u.val 12),
        ← CommRing.mul_assoc (CommRing.natCast 27), CommRing.mul_comm (CommRing.natCast 27) (CommRing.pow u.val 12),
        CommRing.mul_assoc (CommRing.pow u.val 12), ← CommRing.left_distrib]
  constructor
  · rw [hCore]
    calc CommRing.mul (CommRing.mul (CommRing.pow u.val 12) (weierstrassDiscCore A B))
            (CommRing.mul (CommRing.pow u.inv 12) dInv)
        = CommRing.mul (CommRing.mul (CommRing.pow u.val 12) (CommRing.pow u.inv 12))
            (CommRing.mul (weierstrassDiscCore A B) dInv) := by
            rw [CommRing.mul_assoc, ← CommRing.mul_assoc (weierstrassDiscCore A B) (CommRing.pow u.inv 12),
                CommRing.mul_comm (weierstrassDiscCore A B) (CommRing.pow u.inv 12),
                CommRing.mul_assoc (CommRing.pow u.inv 12), ← CommRing.mul_assoc]
      _ = CommRing.one := by rw [hu12, hd, CommRing.one_mul]
  · unfold jInvariant
    rw [hA3]
    congr 1
    calc CommRing.mul (CommRing.mul (CommRing.natCast 4)
            (CommRing.mul (CommRing.pow u.val 12) (CommRing.pow A 3)))
            (CommRing.mul (CommRing.pow u.inv 12) dInv)
        = CommRing.mul (CommRing.mul (CommRing.pow u.val 12) (CommRing.pow u.inv 12))
            (CommRing.mul (CommRing.mul (CommRing.natCast 4) (CommRing.pow A 3)) dInv) := by
            rw [← CommRing.mul_assoc (CommRing.natCast 4),
                CommRing.mul_comm (CommRing.natCast 4) (CommRing.pow u.val 12),
                CommRing.mul_assoc (CommRing.pow u.val 12),
                CommRing.mul_assoc (CommRing.pow u.val 12),
                ← CommRing.mul_assoc (CommRing.mul (CommRing.natCast 4) (CommRing.pow A 3)) (CommRing.pow u.inv 12),
                CommRing.mul_comm (CommRing.mul (CommRing.natCast 4) (CommRing.pow A 3)) (CommRing.pow u.inv 12),
                CommRing.mul_assoc (CommRing.pow u.inv 12), ← CommRing.mul_assoc]
      _ = CommRing.mul (CommRing.mul (CommRing.natCast 4) (CommRing.pow A 3)) dInv := by
            rw [hu12, CommRing.one_mul]

/-- Theorem 3.3b: Any ring homomorphism preserves the j-invariant (in particular, `Φ` and `Ψ` split `j(A, B)`). -/
theorem RingHom.map_jInvariant {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (f : RingHom S1 S2) (A B dInv : S1) :
    f.toFun (jInvariant A B dInv) = jInvariant (f.toFun A) (f.toFun B) (f.toFun dInv) := by
  unfold jInvariant
  rw [f.map_mul, f.map_natCast, f.map_mul, f.map_mul, f.map_natCast, f.map_pow]

/-- Unimodularity of a projective triple `(X, Y, Z) ∈ S^3`: `(X, Y, Z) = S`. -/
def Unimodular (X Y Z : S) : Prop :=
  ∃ U V W : S, CommRing.add (CommRing.add (CommRing.mul U X) (CommRing.mul V Y)) (CommRing.mul W Z) = CommRing.one

/-- Homogeneous short Weierstrass equation `Y^2 Z = X^3 + A X Z^2 + B Z^3`. -/
def WeierstrassHom (A B X Y Z : S) : Prop :=
  CommRing.mul (CommRing.mul Y Y) Z =
  CommRing.add
    (CommRing.add
      (CommRing.mul (CommRing.mul X X) X)
      (CommRing.mul (CommRing.mul A X) (CommRing.mul Z Z)))
    (CommRing.mul B (CommRing.mul (CommRing.mul Z Z) Z))

/-- A unimodular projective triple lying on `E_{A,B}(S)`. -/
structure ProjTriple (S : Type) [CommRing S] (A B : S) where
  X : S
  Y : S
  Z : S
  unimod : Unimodular X Y Z
  onCurve : WeierstrassHom A B X Y Z

/-- Projective scaling equivalence on `ProjTriple S A B`. -/
def ProjRel {A B : S} (P Q : ProjTriple S A B) : Prop :=
  ∃ u : CommRing.RingUnit S,
    Q.X = CommRing.mul u.val P.X ∧
    Q.Y = CommRing.mul u.val P.Y ∧
    Q.Z = CommRing.mul u.val P.Z

theorem projRel_refl {A B : S} (P : ProjTriple S A B) : ProjRel P P :=
  ⟨CommRing.RingUnit.oneUnit, (CommRing.one_mul _).symm, (CommRing.one_mul _).symm, (CommRing.one_mul _).symm⟩

theorem projRel_symm {A B : S} {P Q : ProjTriple S A B} (h : ProjRel P Q) : ProjRel Q P := by
  rcases h with ⟨u, hx, hy, hz⟩
  refine ⟨u.invUnit, ?_, ?_, ?_⟩
  · rw [hx, ← CommRing.mul_assoc]; dsimp [CommRing.RingUnit.invUnit]; rw [u.inv_mul, CommRing.one_mul]
  · rw [hy, ← CommRing.mul_assoc]; dsimp [CommRing.RingUnit.invUnit]; rw [u.inv_mul, CommRing.one_mul]
  · rw [hz, ← CommRing.mul_assoc]; dsimp [CommRing.RingUnit.invUnit]; rw [u.inv_mul, CommRing.one_mul]

theorem projRel_trans {A B : S} {P Q T : ProjTriple S A B}
    (h1 : ProjRel P Q) (h2 : ProjRel Q T) : ProjRel P T := by
  rcases h1 with ⟨u, hx1, hy1, hz1⟩
  rcases h2 with ⟨v, hx2, hy2, hz2⟩
  refine ⟨CommRing.RingUnit.mulUnit v u, ?_, ?_, ?_⟩
  · rw [hx2, hx1, ← CommRing.mul_assoc]; rfl
  · rw [hy2, hy1, ← CommRing.mul_assoc]; rfl
  · rw [hz2, hz1, ← CommRing.mul_assoc]; rfl

def projCurveSetoid (S : Type) [CommRing S] (A B : S) : Setoid (ProjTriple S A B) where
  r := ProjRel
  iseqv := ⟨projRel_refl, projRel_symm, projRel_trans⟩

/-- The projective Weierstrass elliptic curve `E_{A,B}(S) ⊆ ℙ²(S)`. -/
def ProjCurve (S : Type) [CommRing S] (A B : S) : Type :=
  Quotient (projCurveSetoid S A B)

namespace ProjCurve

/-- The distinguished point at infinity `O = [0 : 1 : 0] ∈ E_{A,B}(S)`. -/
def OTriple (A B : S) : ProjTriple S A B where
  X := CommRing.zero
  Y := CommRing.one
  Z := CommRing.zero
  unimod := ⟨CommRing.zero, CommRing.one, CommRing.zero, by
    rw [CommRing.zero_mul, CommRing.one_mul, CommRing.zero_add, CommRing.add_zero]⟩
  onCurve := by
    unfold WeierstrassHom
    rw [CommRing.mul_zero, CommRing.zero_mul, CommRing.mul_zero,
        CommRing.mul_zero, CommRing.mul_zero, CommRing.zero_add, CommRing.zero_add]

def O (A B : S) : ProjCurve S A B :=
  Quotient.mk (projCurveSetoid S A B) (OTriple A B)

/-- Point negation `-[X : Y : Z] = [X : -Y : Z]` on `E_{A,B}(S)`. -/
def negTriple {A B : S} (P : ProjTriple S A B) : ProjTriple S A B where
  X := P.X
  Y := CommRing.neg P.Y
  Z := P.Z
  unimod := by
    rcases P.unimod with ⟨U, V, W, h⟩
    exact ⟨U, CommRing.neg V, W, by rw [CommRing.neg_mul_neg]; exact h⟩
  onCurve := by
    unfold WeierstrassHom
    rw [CommRing.neg_mul_neg]
    exact P.onCurve

def neg {A B : S} (P : ProjCurve S A B) : ProjCurve S A B :=
  Quotient.liftOn P (fun t => Quotient.mk (projCurveSetoid S A B) (negTriple t)) (by
    intro t1 t2 ⟨u, hx, hy, hz⟩
    apply Quotient.sound
    refine ⟨u, hx, ?_, hz⟩
    dsimp [negTriple]
    rw [hy, CommRing.mul_neg])

theorem neg_neg {A B : S} (P : ProjCurve S A B) : neg (neg P) = P := by
  induction P using Quotient.ind with
  | _ t =>
    apply Quotient.sound
    refine ⟨CommRing.RingUnit.oneUnit, (CommRing.one_mul _).symm, ?_, (CommRing.one_mul _).symm⟩
    dsimp [negTriple, CommRing.RingUnit.oneUnit]
    rw [CommRing.one_mul, CommRing.neg_neg]

theorem neg_O (A B : S) : neg (O A B) = O A B := by
  apply Quotient.sound
  refine ⟨⟨CommRing.neg CommRing.one, CommRing.neg CommRing.one, by rw [CommRing.neg_mul_neg, CommRing.one_mul]⟩,
    ?_, ?_, ?_⟩
  · dsimp [OTriple, negTriple]; rw [CommRing.mul_zero]
  · dsimp [OTriple, negTriple]; rw [CommRing.neg_mul_neg, CommRing.one_mul]
  · dsimp [OTriple, negTriple]; rw [CommRing.mul_zero]

/-- A projective point is affine if its Z-coordinate is a unit (independent of representative). -/
def IsAffine {A B : S} (P : ProjCurve S A B) : Prop :=
  Quotient.liftOn P (fun t => CommRing.IsUnit t.Z) (by
    intro t1 t2 ⟨u, _, _, hz⟩
    apply propext
    rw [hz]
    constructor
    · intro h; exact CommRing.isUnit_mul ⟨u.inv, u.mul_inv⟩ h
    · intro h
      have h1 := CommRing.isUnit_mul ⟨u.val, u.inv_mul⟩ h
      rw [← CommRing.mul_assoc, u.inv_mul, CommRing.one_mul] at h1
      exact h1)

end ProjCurve

/-- Helper: ring homomorphisms preserve `Unimodular` and `WeierstrassHom`. -/
theorem RingHom.map_unimodular {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (f : RingHom S1 S2) {X Y Z : S1} (h : Unimodular X Y Z) :
    Unimodular (f.toFun X) (f.toFun Y) (f.toFun Z) := by
  rcases h with ⟨U, V, W, hEq⟩
  refine ⟨f.toFun U, f.toFun V, f.toFun W, ?_⟩
  rw [← f.map_mul, ← f.map_mul, ← f.map_mul, ← f.map_add, ← f.map_add, hEq, f.map_one]

theorem RingHom.map_weierstrassHom {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (f : RingHom S1 S2) {A B X Y Z : S1} (h : WeierstrassHom A B X Y Z) :
    WeierstrassHom (f.toFun A) (f.toFun B) (f.toFun X) (f.toFun Y) (f.toFun Z) := by
  unfold WeierstrassHom at h ⊢
  have h1 := congrArg f.toFun h
  simp only [f.map_mul, f.map_add] at h1
  exact h1

def mapProjTriple {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (f : RingHom S1 S2) {A B : S1} (t : ProjTriple S1 A B) :
    ProjTriple S2 (f.toFun A) (f.toFun B) where
  X := f.toFun t.X
  Y := f.toFun t.Y
  Z := f.toFun t.Z
  unimod := f.map_unimodular t.unimod
  onCurve := f.map_weierstrassHom t.onCurve

def mapProjCurve {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (f : RingHom S1 S2) {A B : S1} (P : ProjCurve S1 A B) :
    ProjCurve S2 (f.toFun A) (f.toFun B) :=
  Quotient.liftOn P (fun t => Quotient.mk (projCurveSetoid S2 _ _) (mapProjTriple f t)) (by
    intro t1 t2 ⟨u, hx, hy, hz⟩
    apply Quotient.sound
    refine ⟨f.mapUnit u, ?_, ?_, ?_⟩
    · dsimp [mapProjTriple, RingHom.mapUnit]; rw [hx, f.map_mul]
    · dsimp [mapProjTriple, RingHom.mapUnit]; rw [hy, f.map_mul]
    · dsimp [mapProjTriple, RingHom.mapUnit]; rw [hz, f.map_mul])

theorem mapProjCurve_O {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (f : RingHom S1 S2) (A B : S1) :
    mapProjCurve f (ProjCurve.O A B) = ProjCurve.O (f.toFun A) (f.toFun B) := by
  apply Quotient.sound
  refine ⟨CommRing.RingUnit.oneUnit, ?_, ?_, ?_⟩
  · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]
    rw [CommRing.one_mul, f.map_zero]
  · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]
    rw [CommRing.one_mul, f.map_one]
  · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]
    rw [CommRing.one_mul, f.map_zero]

theorem mapProjCurve_neg {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (f : RingHom S1 S2) {A B : S1} (P : ProjCurve S1 A B) :
    mapProjCurve f (ProjCurve.neg P) = ProjCurve.neg (mapProjCurve f P) := by
  induction P using Quotient.ind with
  | _ t =>
    apply Quotient.sound
    refine ⟨CommRing.RingUnit.oneUnit, ?_, ?_, ?_⟩
    · dsimp [mapProjTriple, ProjCurve.negTriple, CommRing.RingUnit.oneUnit]; rw [CommRing.one_mul]
    · dsimp [mapProjTriple, ProjCurve.negTriple, CommRing.RingUnit.oneUnit]
      rw [CommRing.one_mul, f.map_neg]
    · dsimp [mapProjTriple, ProjCurve.negTriple, CommRing.RingUnit.oneUnit]; rw [CommRing.one_mul]

/-- Theorem 3.5a: Functorial bijection `E_{A,B}(S1) ≃ E_{e(A),e(B)}(S2)` for any ring isomorphism `e`. -/
def projCurveEquivOfRingIso {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (e : RingIso S1 S2) (A B : S1) :
    Equiv (ProjCurve S1 A B) (ProjCurve S2 (e.toHom.toFun A) (e.toHom.toFun B)) where
  toFun := mapProjCurve e.toHom
  invFun P :=
    Quotient.liftOn P (fun t =>
      Quotient.mk (projCurveSetoid S1 A B)
        ⟨e.invHom.toFun t.X, e.invHom.toFun t.Y, e.invHom.toFun t.Z,
         e.invHom.map_unimodular t.unimod,
         by
           have h := e.invHom.map_weierstrassHom t.onCurve
           rw [e.left_inv A, e.left_inv B] at h
           exact h⟩) (by
      intro t1 t2 ⟨u, hx, hy, hz⟩
      apply Quotient.sound
      refine ⟨e.invHom.mapUnit u, ?_, ?_, ?_⟩
      · dsimp [RingHom.mapUnit]; rw [hx, e.invHom.map_mul]
      · dsimp [RingHom.mapUnit]; rw [hy, e.invHom.map_mul]
      · dsimp [RingHom.mapUnit]; rw [hz, e.invHom.map_mul])
  left_inv P := by
    induction P using Quotient.ind with
    | _ t =>
      apply Quotient.sound
      refine ⟨CommRing.RingUnit.oneUnit, ?_, ?_, ?_⟩
      · dsimp [mapProjTriple, CommRing.RingUnit.oneUnit]; rw [CommRing.one_mul, e.left_inv]
      · dsimp [mapProjTriple, CommRing.RingUnit.oneUnit]; rw [CommRing.one_mul, e.left_inv]
      · dsimp [mapProjTriple, CommRing.RingUnit.oneUnit]; rw [CommRing.one_mul, e.left_inv]
  right_inv Q := by
    induction Q using Quotient.ind with
    | _ t =>
      apply Quotient.sound
      refine ⟨CommRing.RingUnit.oneUnit, ?_, ?_, ?_⟩
      · dsimp [mapProjTriple, CommRing.RingUnit.oneUnit]; rw [CommRing.one_mul, e.right_inv]
      · dsimp [mapProjTriple, CommRing.RingUnit.oneUnit]; rw [CommRing.one_mul, e.right_inv]
      · dsimp [mapProjTriple, CommRing.RingUnit.oneUnit]; rw [CommRing.one_mul, e.right_inv]

/-- Theorem 3.5b: Exact Product Splitting `E_{(A1,A2),(B1,B2)}(S1 × S2) ≃ E_{A1,B1}(S1) × E_{A2,B2}(S2)`. -/
def projCurveProdEquiv {S1 S2 : Type} [CommRing S1] [CommRing S2]
    (A : S1 × S2) (B : S1 × S2) :
    Equiv (ProjCurve (S1 × S2) A B) (ProjCurve S1 A.1 B.1 × ProjCurve S2 A.2 B.2) where
  toFun P :=
    (Quotient.liftOn P (fun t =>
      Quotient.mk (projCurveSetoid S1 A.1 B.1)
        ⟨t.X.1, t.Y.1, t.Z.1,
         let ⟨U, V, W, h⟩ := t.unimod
         ⟨U.1, V.1, W.1, congrArg Prod.fst h⟩,
         congrArg Prod.fst t.onCurve⟩) (by
      intro t1 t2 ⟨u, hx, hy, hz⟩
      apply Quotient.sound
      exact ⟨⟨u.val.1, u.inv.1, congrArg Prod.fst u.mul_inv⟩,
             congrArg Prod.fst hx, congrArg Prod.fst hy, congrArg Prod.fst hz⟩),
     Quotient.liftOn P (fun t =>
      Quotient.mk (projCurveSetoid S2 A.2 B.2)
        ⟨t.X.2, t.Y.2, t.Z.2,
         let ⟨U, V, W, h⟩ := t.unimod
         ⟨U.2, V.2, W.2, congrArg Prod.snd h⟩,
         congrArg Prod.snd t.onCurve⟩) (by
      intro t1 t2 ⟨u, hx, hy, hz⟩
      apply Quotient.sound
      exact ⟨⟨u.val.2, u.inv.2, congrArg Prod.snd u.mul_inv⟩,
             congrArg Prod.snd hx, congrArg Prod.snd hy, congrArg Prod.snd hz⟩))
  invFun pq :=
    Quotient.liftOn₂ pq.1 pq.2 (fun t1 t2 =>
      Quotient.mk (projCurveSetoid (S1 × S2) A B)
        ⟨(t1.X, t2.X), (t1.Y, t2.Y), (t1.Z, t2.Z),
         let ⟨U1, V1, W1, h1⟩ := t1.unimod
         let ⟨U2, V2, W2, h2⟩ := t2.unimod
         ⟨(U1, U2), (V1, V2), (W1, W2), Prod.ext h1 h2⟩,
         Prod.ext t1.onCurve t2.onCurve⟩) (by
      intro a1 b1 a2 b2 ⟨u1, hx1, hy1, hz1⟩ ⟨u2, hx2, hy2, hz2⟩
      apply Quotient.sound
      exact ⟨⟨(u1.val, u2.val), (u1.inv, u2.inv), Prod.ext u1.mul_inv u2.mul_inv⟩,
             Prod.ext hx1 hx2, Prod.ext hy1 hy2, Prod.ext hz1 hz2⟩)
  left_inv P := by
    induction P using Quotient.ind with
    | _ t =>
      apply Quotient.sound
      exact ⟨CommRing.RingUnit.oneUnit,
             (CommRing.one_mul _).symm, (CommRing.one_mul _).symm, (CommRing.one_mul _).symm⟩
  right_inv pq := by
    rcases pq with ⟨P1, P2⟩
    induction P1 using Quotient.ind with
    | _ t1 =>
      induction P2 using Quotient.ind with
      | _ t2 =>
        apply Prod.ext <;>
        · apply Quotient.sound
          exact ⟨CommRing.RingUnit.oneUnit,
                 (CommRing.one_mul _).symm, (CommRing.one_mul _).symm, (CommRing.one_mul _).symm⟩

/-- Theorem 3.5c: Exact Pi Splitting `E_{A,B}(Fin n → R) ≃ ∀ j : Fin n, E_{A j, B j}(R)`. -/
noncomputable def projCurvePiEquiv {n : Nat} {R : Type} [CommRing R] (A B : Fin n → R) :
    Equiv (ProjCurve (Fin n → R) A B) (∀ j : Fin n, ProjCurve R (A j) (B j)) where
  toFun P j :=
    Quotient.liftOn P (fun t =>
      Quotient.mk (projCurveSetoid R (A j) (B j))
        ⟨t.X j, t.Y j, t.Z j,
         let ⟨U, V, W, h⟩ := t.unimod
         ⟨U j, V j, W j, congrFun h j⟩,
         congrFun t.onCurve j⟩) (by
      intro t1 t2 ⟨u, hx, hy, hz⟩
      apply Quotient.sound
      exact ⟨⟨u.val j, u.inv j, congrFun u.mul_inv j⟩,
             congrFun hx j, congrFun hy j, congrFun hz j⟩)
  invFun f :=
    let rep : ∀ j : Fin n, ProjTriple R (A j) (B j) := fun j =>
      Classical.choose (Quotient.exists_rep (f j))
    Quotient.mk (projCurveSetoid (Fin n → R) A B)
      ⟨fun j => (rep j).X, fun j => (rep j).Y, fun j => (rep j).Z,
       ⟨fun j => Classical.choose (rep j).unimod,
        fun j => Classical.choose (Classical.choose_spec (rep j).unimod),
        fun j => Classical.choose (Classical.choose_spec (Classical.choose_spec (rep j).unimod)),
        funext fun j => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (rep j).unimod))⟩,
       funext fun j => (rep j).onCurve⟩
  left_inv P := by
    induction P using Quotient.ind with
    | _ t =>
      have hRel : ∀ j : Fin n,
          ProjRel
            ⟨t.X j, t.Y j, t.Z j,
             let ⟨U, V, W, h⟩ := t.unimod
             ⟨U j, V j, W j, congrFun h j⟩,
             congrFun t.onCurve j⟩
            (Classical.choose (Quotient.exists_rep
              (Quotient.mk (projCurveSetoid R (A j) (B j))
                ⟨t.X j, t.Y j, t.Z j,
                 let ⟨U, V, W, h⟩ := t.unimod
                 ⟨U j, V j, W j, congrFun h j⟩,
                 congrFun t.onCurve j⟩))) := fun j =>
        Quotient.exact (s := projCurveSetoid R (A j) (B j))
          (Classical.choose_spec (Quotient.exists_rep _)).symm
      have hCancel : ∀ (u : CommRing.RingUnit R) (a b : R), b = CommRing.mul u.val a → a = CommRing.mul u.inv b := by
        intro u a b h
        rw [h, ← CommRing.mul_assoc, u.inv_mul, CommRing.one_mul]
      apply Quotient.sound
      refine ⟨⟨fun j => (Classical.choose (hRel j)).inv,
               fun j => (Classical.choose (hRel j)).val,
               funext fun j => (Classical.choose (hRel j)).inv_mul⟩,
              funext fun j => hCancel _ _ _ (Classical.choose_spec (hRel j)).1,
              funext fun j => hCancel _ _ _ (Classical.choose_spec (hRel j)).2.1,
              funext fun j => hCancel _ _ _ (Classical.choose_spec (hRel j)).2.2⟩
  right_inv f := funext fun j => by
    dsimp
    exact Classical.choose_spec (Quotient.exists_rep (f j))

/-- Theorem 3.6a: Universal Splitting of `n`-Cyclic Refined Neutrosophic Elliptic Curves:
    `E_{A,B}(R_n(I)) ≃ E_{a0, b0}(R) × E_{a_cn, b_cn}(R[C_n])`. -/
def ncrnCurveSplitEquiv {R : Type} [CommRing R] {n : Nat} (hn : 0 < n)
    (A B : NCRNRing R n) :
    letI := NCRNRing.instCommRing (R := R) hn
    letI := CyclicGroupRing.instCommRing (R := R) hn
    Equiv (ProjCurve (NCRNRing R n) A B)
          (ProjCurve R (NCRNRing.phi hn A).1 (NCRNRing.phi hn B).1 ×
           ProjCurve (CyclicGroupRing R n) (NCRNRing.phi hn A).2 (NCRNRing.phi hn B).2) := by
  letI := NCRNRing.instCommRing (R := R) hn
  letI := CyclicGroupRing.instCommRing (R := R) hn
  exact Equiv.trans
    (projCurveEquivOfRingIso (NCRNRing.ncrnSplitIso hn) A B)
    (projCurveProdEquiv (NCRNRing.phi hn A) (NCRNRing.phi hn B))

/-- Theorem 3.6b: Full Spectral Splitting of `n`-Cyclic Refined Neutrosophic Elliptic Curves:
    `E_{A,B}(R_n(I)) ≃ E_{a0, b0}(R) × (∀ j : Fin n, E_{â_j, b̂_j}(R))`. -/
noncomputable def ncrnCurveSpectralEquiv {R : Type} [CommRing R] {n : Nat}
    (pr : PrimRootOfUnity R n) (A B : NCRNRing R n) :
    letI := NCRNRing.instCommRing (R := R) pr.hn
    Equiv (ProjCurve (NCRNRing R n) A B)
          (ProjCurve R A.a0 B.a0 ×
           (∀ j : Fin n, ProjCurve R
             (dftFun pr (NCRNRing.phi pr.hn A).2 j)
             (dftFun pr (NCRNRing.phi pr.hn B).2 j))) := by
  letI := NCRNRing.instCommRing (R := R) pr.hn
  letI := CyclicGroupRing.instCommRing (R := R) pr.hn
  exact Equiv.trans
    (ncrnCurveSplitEquiv pr.hn A B)
    (Equiv.prodCongr (Equiv.refl _)
      (Equiv.trans
        (projCurveEquivOfRingIso (dftIso pr) (NCRNRing.phi pr.hn A).2 (NCRNRing.phi pr.hn B).2)
        (projCurvePiEquiv _ _)))

/-- Theorem 3.4: Strict Incompleteness of Naive Affine-Plus-{O} Model in `R_n(I)`.
    For any nontrivial commutative ring `R`, any `n ≥ 1`, and any curve `E_{A,B}(R_n(I))`
    whose `R[C_n]`-component has an affine point `(x1, y1)`, there exists a projective point
    `P_mix ∈ E_{A,B}(R_n(I))` that is NEITHER `O = [0 : 1 : 0]` NOR affine (`Z ∉ R_n(I)ˣ`). -/
theorem partially_at_infinity_obstruction {R : Type} [CommRing R] {n : Nat}
    (hn : 0 < n) (hnt : (CommRing.zero : R) ≠ CommRing.one)
    (A B : NCRNRing R n)
    (x1 y1 : CyclicGroupRing R n)
    (hon : letI := CyclicGroupRing.instCommRing (R := R) hn
           CommRing.mul y1 y1 =
           CommRing.add
             (CommRing.add (CommRing.mul (CommRing.mul x1 x1) x1)
               (CommRing.mul (NCRNRing.phi hn A).2 x1))
             (NCRNRing.phi hn B).2) :
    letI := NCRNRing.instCommRing (R := R) hn
    ∃ P : ProjCurve (NCRNRing R n) A B,
      P ≠ ProjCurve.O A B ∧ ¬ ProjCurve.IsAffine P := by
  letI := NCRNRing.instCommRing (R := R) hn
  letI := CyclicGroupRing.instCommRing (R := R) hn
  let iso := NCRNRing.ncrnSplitIso (R := R) hn
  -- Construct P_mix in R × R[C_n] as (O, [x1 : y1 : 1]), then transport back via `iso.invHom`.
  let t1 : ProjTriple (CyclicGroupRing R n) (NCRNRing.phi hn A).2 (NCRNRing.phi hn B).2 := {
    X := x1
    Y := y1
    Z := CommRing.one
    unimod := ⟨CommRing.zero, CommRing.zero, CommRing.one, by
      rw [CommRing.zero_mul, CommRing.zero_mul, CommRing.one_mul, CommRing.zero_add, CommRing.zero_add]⟩
    onCurve := by
      unfold WeierstrassHom
      rw [CommRing.mul_one, CommRing.mul_one, CommRing.mul_one, CommRing.mul_one, CommRing.mul_one]
      exact hon
  }
  let Pprod : ProjCurve (R × CyclicGroupRing R n) (NCRNRing.phi hn A) (NCRNRing.phi hn B) :=
    (projCurveProdEquiv (NCRNRing.phi hn A) (NCRNRing.phi hn B)).invFun
      (ProjCurve.O _ _, Quotient.mk (projCurveSetoid _ _ _) t1)
  let P : ProjCurve (NCRNRing R n) A B :=
    (projCurveEquivOfRingIso iso A B).invFun Pprod
  refine ⟨P, ?_, ?_⟩
  · -- Prove P ≠ O by projecting to R[C_n] component: Z = 1 ≠ 0!
    intro hEq
    have hMap : (ncrnCurveSplitEquiv hn A B).toFun P = (ncrnCurveSplitEquiv hn A B).toFun (ProjCurve.O A B) :=
      congrArg (ncrnCurveSplitEquiv hn A B).toFun hEq
    have hL : ((ncrnCurveSplitEquiv hn A B).toFun P).2 = Quotient.mk (projCurveSetoid _ _ _) t1 := by
      dsimp [ncrnCurveSplitEquiv, Equiv.trans, P]
      rw [(projCurveEquivOfRingIso iso A B).right_inv Pprod]
      dsimp [Pprod]
      rw [(projCurveProdEquiv _ _).right_inv]
    have hR : ((ncrnCurveSplitEquiv hn A B).toFun (ProjCurve.O A B)).2 = ProjCurve.O _ _ := by
      apply Quotient.sound
      refine ⟨CommRing.RingUnit.oneUnit, ?_, ?_, ?_⟩
      · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]
        rw [CommRing.one_mul]; exact (congrArg Prod.snd iso.toHom.map_zero).symm
      · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]
        rw [CommRing.one_mul]; exact (congrArg Prod.snd iso.toHom.map_one).symm
      · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]
        rw [CommRing.one_mul]; exact (congrArg Prod.snd iso.toHom.map_zero).symm
    have hSnd : Quotient.mk (projCurveSetoid _ _ _) t1 = ProjCurve.O _ _ := by
      rw [← hL, ← hR]; exact congrArg Prod.snd hMap
    rcases Quotient.exact hSnd with ⟨u, _, _, hz⟩
    dsimp [ProjCurve.OTriple, t1] at hz
    rw [CommRing.mul_one] at hz
    have h0 : u.val.coeff ⟨0, hn⟩ = CommRing.zero := congrFun (congrArg CyclicGroupRing.coeff hz.symm) ⟨0, hn⟩
    -- Even simpler: since u.val = 0, 1 = u.val * u.inv = 0 * u.inv = 0 in R[C_n]
    have hOneZero : (CommRing.one : CyclicGroupRing R n) = CommRing.zero := by
      calc (CommRing.one : CyclicGroupRing R n)
          = CommRing.mul u.val u.inv := u.mul_inv.symm
        _ = CommRing.mul CommRing.zero u.inv := by rw [hz.symm]
        _ = CommRing.zero := CommRing.zero_mul _
    have hc0 : (CommRing.one : CyclicGroupRing R n).coeff ⟨0, hn⟩ = CommRing.zero :=
      congrFun (congrArg CyclicGroupRing.coeff hOneZero) ⟨0, hn⟩
    change (if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then (CommRing.one : R) else CommRing.zero) = CommRing.zero at hc0
    simp only [ite_true] at hc0
    exact hnt hc0.symm
  · -- Prove ¬ IsAffine P: its Z-coordinate is Φ⁻¹(0, 1), whose R-component is 0, hence not a unit!
    intro hAff
    dsimp [P, Pprod, projCurveEquivOfRingIso, projCurveProdEquiv, ProjCurve.IsAffine] at hAff
    have hUnit : CommRing.IsUnit (iso.toHom.toFun (iso.invHom.toFun (CommRing.zero, CommRing.one))) :=
      iso.toHom.map_isUnit hAff
    rw [iso.right_inv] at hUnit
    have hZeroUnit : CommRing.IsUnit (CommRing.zero : R) := (isUnit_prod_iff _).mp hUnit |>.1
    rcases hZeroUnit with ⟨w, hw⟩
    rw [CommRing.zero_mul] at hw
    exact hnt hw

end EllipticCurveDef

/-! ## Section 4: Field Equivalence, Chord-and-Tangent Addition, and Exponential `4^(n+1)` Two-Torsion -/

section FieldEllipticCurve

attribute [local instance] Classical.propDecidable

variable {F : Type} [Field F]

/-- Classical affine + infinity representation of a Weierstrass elliptic curve over a field `F`. -/
inductive AffineEC (F : Type) [Field F] (a b : F) where
  | zero : AffineEC F a b
  | affine (x y : F)
      (onCurve : CommRing.mul y y =
        CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x x) x) (CommRing.mul a x)) b) :
      AffineEC F a b

namespace AffineEC

def neg {a b : F} : AffineEC F a b → AffineEC F a b
  | zero => zero
  | affine x y h => affine x (CommRing.neg y) (by rw [CommRing.neg_mul_neg]; exact h)

theorem neg_neg {a b : F} (P : AffineEC F a b) : neg (neg P) = P := by
  cases P with
  | zero => rfl
  | affine x y h =>
    dsimp [neg]
    congr 1
    exact CommRing.neg_neg y

theorem neg_eq_self_iff {a b : F} (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F))
    (P : AffineEC F a b) :
    neg P = P ↔ P = zero ∨ ∃ x h, P = affine x CommRing.zero h := by
  cases P with
  | zero =>
    constructor
    · intro _; exact Or.inl rfl
    · intro _; rfl
  | affine x y h =>
    constructor
    · intro hEq
      have hy : CommRing.neg y = y := by injection hEq
      have h2y : CommRing.mul (CommRing.natCast 2) y = CommRing.zero := by
        have hsum : CommRing.add y y = CommRing.zero := by
          calc CommRing.add y y
              = CommRing.add (CommRing.neg y) y := by rw [hy]
            _ = CommRing.zero := CommRing.add_left_neg y
        calc CommRing.mul (CommRing.natCast 2) y
            = CommRing.mul (CommRing.add CommRing.one CommRing.one) y := by
                simp only [CommRing.natCast, CommRing.zero_add]
          _ = CommRing.add (CommRing.mul CommRing.one y) (CommRing.mul CommRing.one y) :=
                CommRing.right_distrib _ _ _
          _ = CommRing.add y y := by rw [CommRing.one_mul]
          _ = CommRing.zero := hsum
      have hy0 : y = CommRing.zero := by
        rcases Field.mul_eq_zero_iff.mp h2y with h2z | hyz
        · exact absurd h2z h2
        · exact hyz
      subst hy0
      exact Or.inr ⟨x, h, rfl⟩
    · intro hOr
      cases hOr with
      | inl hz => exact absurd hz (by intro hc; cases hc)
      | inr hex =>
        rcases hex with ⟨x', h', hEq⟩
        injection hEq with hx hy
        subst hx; subst hy
        dsimp [neg]
        congr 1
        exact CommRing.neg_zero

/-- Helper 1: Cubic difference factorization `u^3 - v^3 = (u - v)(u^2 + u v + v^2)`. -/
theorem cube_sub_factor {R : Type} [CommRing R] (u v : R) :
    CommRing.sub (CommRing.mul (CommRing.mul u u) u) (CommRing.mul (CommRing.mul v v) v) =
    CommRing.mul (CommRing.sub u v)
      (CommRing.add (CommRing.mul u u) (CommRing.add (CommRing.mul u v) (CommRing.mul v v))) := by
  rw [CommRing.sub_mul, CommRing.left_distrib, CommRing.left_distrib,
      CommRing.left_distrib, CommRing.left_distrib]
  unfold CommRing.sub
  rw [CommRing.neg_add, CommRing.neg_add]
  have c1 : CommRing.mul u (CommRing.mul u v) = CommRing.mul v (CommRing.mul u u) := by
    rw [CommRing.mul_comm u v, ← CommRing.mul_assoc, CommRing.mul_comm u v, CommRing.mul_assoc]
  have c2 : CommRing.mul u (CommRing.mul v v) = CommRing.mul v (CommRing.mul u v) := by
    rw [← CommRing.mul_assoc, CommRing.mul_comm u v, CommRing.mul_assoc, CommRing.mul_comm u v]
  rw [c1, c2, ← CommRing.mul_assoc u u u, ← CommRing.mul_assoc v v v]
  let A1 := CommRing.mul (CommRing.mul u u) u
  let B1 := CommRing.mul v (CommRing.mul u u)
  let C1 := CommRing.mul v (CommRing.mul u v)
  let D1 := CommRing.mul (CommRing.mul v v) v
  calc CommRing.add A1 (CommRing.neg D1)
      = CommRing.add A1 (CommRing.add CommRing.zero (CommRing.add CommRing.zero (CommRing.neg D1))) := by
          rw [CommRing.zero_add, CommRing.zero_add]
    _ = CommRing.add A1 (CommRing.add (CommRing.add B1 (CommRing.neg B1))
          (CommRing.add (CommRing.add C1 (CommRing.neg C1)) (CommRing.neg D1))) := by
          rw [CommRing.add_right_neg, CommRing.add_right_neg]
    _ = CommRing.add (CommRing.add A1 (CommRing.add B1 C1))
          (CommRing.add (CommRing.neg B1) (CommRing.add (CommRing.neg C1) (CommRing.neg D1))) := by
          rw [CommRing.add_assoc A1, CommRing.add_assoc B1, CommRing.add_assoc B1,
              CommRing.add_assoc C1 (CommRing.neg C1),
              ← CommRing.add_assoc (CommRing.neg B1) C1,
              CommRing.add_comm (CommRing.neg B1) C1,
              CommRing.add_assoc C1 (CommRing.neg B1),
              ← CommRing.add_assoc B1 C1, ← CommRing.add_assoc A1]

/-- Helper 2: Weierstrass RHS difference `(u^3 + a u + b) - (v^3 + a v + b) = (u - v)(u^2 + u v + v^2 + a)`. -/
theorem weierstrass_diff_factor {R : Type} [CommRing R] (a b u v : R) :
    CommRing.sub
      (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul u u) u) (CommRing.mul a u)) b)
      (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul v v) v) (CommRing.mul a v)) b) =
    CommRing.mul (CommRing.sub u v)
      (CommRing.add (CommRing.add (CommRing.mul u u) (CommRing.add (CommRing.mul u v) (CommRing.mul v v))) a) := by
  have hLin : CommRing.sub (CommRing.mul a u) (CommRing.mul a v) = CommRing.mul (CommRing.sub u v) a := by
    rw [CommRing.mul_comm (CommRing.sub u v) a, CommRing.mul_sub]
  rw [CommRing.left_distrib, ← cube_sub_factor u v, ← hLin]
  unfold CommRing.sub
  rw [CommRing.neg_add, CommRing.neg_add]
  let p1 := CommRing.mul (CommRing.mul u u) u
  let p2 := CommRing.mul a u
  let q1 := CommRing.mul (CommRing.mul v v) v
  let q2 := CommRing.mul a v
  calc CommRing.add (CommRing.add (CommRing.add p1 p2) b)
          (CommRing.add (CommRing.add (CommRing.neg q1) (CommRing.neg q2)) (CommRing.neg b))
      = CommRing.add (CommRing.add (CommRing.add p1 p2) (CommRing.add (CommRing.neg q1) (CommRing.neg q2)))
          (CommRing.add b (CommRing.neg b)) := by
          rw [CommRing.add_assoc (CommRing.add p1 p2) b,
              ← CommRing.add_assoc b (CommRing.add (CommRing.neg q1) (CommRing.neg q2)),
              CommRing.add_comm b (CommRing.add (CommRing.neg q1) (CommRing.neg q2)),
              CommRing.add_assoc (CommRing.add (CommRing.neg q1) (CommRing.neg q2)) b,
              ← CommRing.add_assoc]
    _ = CommRing.add (CommRing.add p1 (CommRing.neg q1)) (CommRing.add p2 (CommRing.neg q2)) := by
          rw [CommRing.add_right_neg, CommRing.add_zero]
          rw [CommRing.add_assoc p1 p2, ← CommRing.add_assoc p2 (CommRing.neg q1),
              CommRing.add_comm p2 (CommRing.neg q1), CommRing.add_assoc (CommRing.neg q1) p2,
              ← CommRing.add_assoc p1]

/-- Helper 3: Square difference along a line `(s(x1 - x3) - y1)^2 - y1^2 = (x3 - x1)(s^2(x3 - x1) + 2 s y1)`. -/
theorem line_sq_diff {R : Type} [CommRing R] (s x1 x3 y1 : R) :
    let y3 := CommRing.sub (CommRing.mul s (CommRing.sub x1 x3)) y1
    CommRing.sub (CommRing.mul y3 y3) (CommRing.mul y1 y1) =
    CommRing.mul (CommRing.sub x3 x1)
      (CommRing.add (CommRing.mul (CommRing.mul s s) (CommRing.sub x3 x1))
        (CommRing.mul (CommRing.add s s) y1)) := by
  intro y3
  have hy3sq : CommRing.mul y3 y3 =
      CommRing.add
        (CommRing.add (CommRing.mul (CommRing.mul s s) (CommRing.mul (CommRing.sub x3 x1) (CommRing.sub x3 x1)))
          (CommRing.mul (CommRing.add (CommRing.mul s (CommRing.sub x3 x1)) (CommRing.mul s (CommRing.sub x3 x1))) y1))
        (CommRing.mul y1 y1) := by
    have hneg : y3 = CommRing.neg (CommRing.add (CommRing.mul s (CommRing.sub x3 x1)) y1) := by
      dsimp [y3]
      rw [CommRing.neg_add, ← CommRing.mul_neg, CommRing.neg_sub]; rfl
    rw [hneg, CommRing.neg_mul_neg]
    rw [CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib, CommRing.add_assoc]
    have hmid : CommRing.add (CommRing.mul y1 (CommRing.mul s (CommRing.sub x3 x1)))
                  (CommRing.add (CommRing.mul (CommRing.mul s (CommRing.sub x3 x1)) y1) (CommRing.mul y1 y1)) =
                CommRing.add (CommRing.mul (CommRing.add (CommRing.mul s (CommRing.sub x3 x1))
                  (CommRing.mul s (CommRing.sub x3 x1))) y1) (CommRing.mul y1 y1) := by
      rw [← CommRing.add_assoc, CommRing.mul_comm y1 (CommRing.mul s (CommRing.sub x3 x1)), ← CommRing.right_distrib]
    rw [hmid, ← CommRing.add_assoc]
    congr 2
    rw [CommRing.mul_assoc, ← CommRing.mul_assoc (CommRing.sub x3 x1) s,
        CommRing.mul_comm (CommRing.sub x3 x1) s, CommRing.mul_assoc s, ← CommRing.mul_assoc]
  rw [hy3sq, CommRing.add_sub_cancel, CommRing.left_distrib]
  congr 1
  · rw [← CommRing.mul_assoc, CommRing.mul_comm (CommRing.mul s s) (CommRing.sub x3 x1),
        CommRing.mul_assoc, CommRing.mul_comm (CommRing.sub x3 x1) (CommRing.mul s s)]
  · rw [CommRing.right_distrib, CommRing.right_distrib, CommRing.left_distrib]
    congr 1 <;> (rw [CommRing.mul_comm (CommRing.sub x3 x1), CommRing.mul_assoc,
                     CommRing.mul_comm (CommRing.sub x3 x1) y1, ← CommRing.mul_assoc])

/-- Helper 4: `u^2 - v^2 = (u + v)(u - v)`. -/
theorem sq_sub_factor {R : Type} [CommRing R] (u v : R) :
    CommRing.sub (CommRing.mul u u) (CommRing.mul v v) =
    CommRing.mul (CommRing.add u v) (CommRing.sub u v) := by
  rw [CommRing.right_distrib, CommRing.mul_sub, CommRing.mul_sub]
  unfold CommRing.sub
  rw [CommRing.mul_comm v u, CommRing.add_assoc,
      ← CommRing.add_assoc (CommRing.neg (CommRing.mul u v)) (CommRing.mul u v),
      CommRing.add_left_neg, CommRing.zero_add]

/-- Direct proof that for two distinct points `(x1, y1), (x2, y2)` on `y^2 = x^3 + ax + b` with `x1 ≠ x2`,
    the chord intersection `(x3, y3)` lies on `y^2 = x^3 + ax + b`. -/
theorem chord_onCurve {a b x1 y1 x2 y2 : F}
    (h1 : CommRing.mul y1 y1 = CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x1 x1) x1) (CommRing.mul a x1)) b)
    (h2 : CommRing.mul y2 y2 = CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x2 x2) x2) (CommRing.mul a x2)) b)
    (hne : x1 ≠ x2) :
    let s := CommRing.mul (CommRing.sub y2 y1) (Field.inv (CommRing.sub x2 x1))
    let x3 := CommRing.sub (CommRing.sub (CommRing.mul s s) x1) x2
    let y3 := CommRing.sub (CommRing.mul s (CommRing.sub x1 x3)) y1
    CommRing.mul y3 y3 = CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x3 x3) x3) (CommRing.mul a x3)) b := by
  intro s x3 y3
  have hdx : CommRing.sub x2 x1 ≠ CommRing.zero := fun h => hne (CommRing.sub_eq_zero_iff.mp h).symm
  have hs : CommRing.mul s (CommRing.sub x2 x1) = CommRing.sub y2 y1 := by
    dsimp [s]
    rw [CommRing.mul_assoc, Field.inv_mul_cancel _ hdx, CommRing.mul_one]
  have hDiff21 : CommRing.sub (CommRing.mul y2 y2) (CommRing.mul y1 y1) =
      CommRing.mul (CommRing.sub x2 x1)
        (CommRing.add (CommRing.add (CommRing.mul x2 x2) (CommRing.add (CommRing.mul x2 x1) (CommRing.mul x1 x1))) a) := by
    rw [h2, h1]; exact weierstrass_diff_factor a b x2 x1
  have hY2 : y2 = CommRing.add (CommRing.mul s (CommRing.sub x2 x1)) y1 := by
    rw [hs, CommRing.sub_add_cancel]
  have hYDiff : CommRing.sub (CommRing.mul y2 y2) (CommRing.mul y1 y1) =
      CommRing.mul (CommRing.sub x2 x1)
        (CommRing.add (CommRing.mul (CommRing.mul s s) (CommRing.sub x2 x1))
          (CommRing.mul (CommRing.add s s) y1)) := by
    rw [sq_sub_factor y2 y1, CommRing.mul_comm (CommRing.add y2 y1), ← hs, hY2]
    rw [CommRing.mul_comm s (CommRing.sub x2 x1), CommRing.mul_assoc (CommRing.sub x2 x1)]
    congr 1
    rw [CommRing.add_assoc, CommRing.left_distrib, CommRing.left_distrib]
    congr 1
    · rw [CommRing.mul_comm (CommRing.sub x2 x1) s, ← CommRing.mul_assoc]
    · rw [← CommRing.right_distrib]
  have hSlopeId :
      CommRing.add (CommRing.mul (CommRing.mul s s) (CommRing.sub x2 x1))
        (CommRing.mul (CommRing.add s s) y1) =
      CommRing.add (CommRing.add (CommRing.mul x2 x2) (CommRing.add (CommRing.mul x2 x1) (CommRing.mul x1 x1))) a :=
    Field.mul_left_cancel hdx (hYDiff.symm.trans hDiff21)
  have hs2 : CommRing.mul s s = CommRing.add (CommRing.add x3 x1) x2 := by
    dsimp [x3]
    rw [CommRing.add_assoc, CommRing.add_comm x1 x2, ← CommRing.add_assoc,
        CommRing.sub_add_cancel, CommRing.sub_add_cancel]
  have hDiff31 : CommRing.sub
      (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x3 x3) x3) (CommRing.mul a x3)) b)
      (CommRing.mul y1 y1) =
      CommRing.mul (CommRing.sub x3 x1)
        (CommRing.add (CommRing.add (CommRing.mul x3 x3) (CommRing.add (CommRing.mul x3 x1) (CommRing.mul x1 x1))) a) := by
    rw [h1]; exact weierstrass_diff_factor a b x3 x1
  have hY3Diff : CommRing.sub (CommRing.mul y3 y3) (CommRing.mul y1 y1) =
      CommRing.mul (CommRing.sub x3 x1)
        (CommRing.add (CommRing.mul (CommRing.mul s s) (CommRing.sub x3 x1))
          (CommRing.mul (CommRing.add s s) y1)) := line_sq_diff s x1 x3 y1
  have hKey :
      CommRing.add (CommRing.mul (CommRing.mul s s) (CommRing.sub x3 x1))
        (CommRing.mul (CommRing.add s s) y1) =
      CommRing.add (CommRing.add (CommRing.mul x3 x3) (CommRing.add (CommRing.mul x3 x1) (CommRing.mul x1 x1))) a := by
    apply CommRing.sub_eq_zero_iff.mp
    have hDiffEq :
        CommRing.sub
          (CommRing.add (CommRing.mul (CommRing.mul s s) (CommRing.sub x3 x1))
            (CommRing.mul (CommRing.add s s) y1))
          (CommRing.add (CommRing.mul (CommRing.mul s s) (CommRing.sub x2 x1))
            (CommRing.mul (CommRing.add s s) y1)) =
        CommRing.mul (CommRing.mul s s) (CommRing.sub x3 x2) := by
      unfold CommRing.sub
      rw [CommRing.neg_add]
      rw [CommRing.add_assoc, ← CommRing.add_assoc (CommRing.mul (CommRing.add s s) y1),
          CommRing.add_comm (CommRing.mul (CommRing.add s s) y1) (CommRing.neg (CommRing.mul (CommRing.mul s s) _)),
          CommRing.add_assoc (CommRing.neg (CommRing.mul (CommRing.mul s s) _)),
          CommRing.add_right_neg, CommRing.add_zero, ← CommRing.mul_neg, ← CommRing.left_distrib]
      congr 1
      rw [CommRing.neg_add, CommRing.neg_neg, CommRing.add_assoc,
          ← CommRing.add_assoc (CommRing.neg x1) (CommRing.neg x2) x1,
          CommRing.add_comm (CommRing.neg x1) (CommRing.neg x2),
          CommRing.add_assoc (CommRing.neg x2) (CommRing.neg x1) x1,
          CommRing.add_left_neg, CommRing.add_zero]
    have hPolyDiff :
        CommRing.sub
          (CommRing.add (CommRing.add (CommRing.mul x3 x3) (CommRing.add (CommRing.mul x3 x1) (CommRing.mul x1 x1))) a)
          (CommRing.add (CommRing.add (CommRing.mul x2 x2) (CommRing.add (CommRing.mul x2 x1) (CommRing.mul x1 x1))) a) =
        CommRing.mul (CommRing.add (CommRing.add x3 x1) x2) (CommRing.sub x3 x2) := by
      have hLHS :
          CommRing.sub
            (CommRing.add (CommRing.add (CommRing.mul x3 x3) (CommRing.add (CommRing.mul x3 x1) (CommRing.mul x1 x1))) a)
            (CommRing.add (CommRing.add (CommRing.mul x2 x2) (CommRing.add (CommRing.mul x2 x1) (CommRing.mul x1 x1))) a) =
          CommRing.add (CommRing.sub (CommRing.mul x3 x3) (CommRing.mul x2 x2))
            (CommRing.sub (CommRing.mul x3 x1) (CommRing.mul x2 x1)) := by
        unfold CommRing.sub
        rw [CommRing.neg_add, CommRing.neg_add, CommRing.neg_add]
        let u3 := CommRing.mul x3 x3
        let v3 := CommRing.mul x3 x1
        let u2 := CommRing.mul x2 x2
        let v2 := CommRing.mul x2 x1
        let w := CommRing.mul x1 x1
        calc CommRing.add (CommRing.add (CommRing.add u3 (CommRing.add v3 w)) a)
                (CommRing.add (CommRing.add (CommRing.neg u2) (CommRing.add (CommRing.neg v2) (CommRing.neg w))) (CommRing.neg a))
            = CommRing.add (CommRing.add (CommRing.add u3 (CommRing.add v3 w))
                (CommRing.add (CommRing.neg u2) (CommRing.add (CommRing.neg v2) (CommRing.neg w))))
                (CommRing.add a (CommRing.neg a)) := by
                rw [CommRing.add_assoc (CommRing.add u3 _),
                    ← CommRing.add_assoc a (CommRing.add (CommRing.neg u2) _),
                    CommRing.add_comm a (CommRing.add (CommRing.neg u2) _),
                    CommRing.add_assoc (CommRing.add (CommRing.neg u2) _) a, ← CommRing.add_assoc]
          _ = CommRing.add (CommRing.add u3 (CommRing.neg u2))
                (CommRing.add (CommRing.add v3 (CommRing.neg v2)) (CommRing.add w (CommRing.neg w))) := by
                rw [CommRing.add_right_neg, CommRing.add_zero]
                rw [CommRing.add_assoc u3, ← CommRing.add_assoc (CommRing.add v3 w) (CommRing.neg u2),
                    CommRing.add_comm (CommRing.add v3 w) (CommRing.neg u2),
                    CommRing.add_assoc (CommRing.neg u2) (CommRing.add v3 w), ← CommRing.add_assoc u3]
                congr 1
                rw [CommRing.add_assoc v3 w, ← CommRing.add_assoc w (CommRing.neg v2),
                    CommRing.add_comm w (CommRing.neg v2),
                    CommRing.add_assoc (CommRing.neg v2) w, ← CommRing.add_assoc v3]
          _ = CommRing.add (CommRing.add u3 (CommRing.neg u2)) (CommRing.add v3 (CommRing.neg v2)) := by
                rw [CommRing.add_right_neg, CommRing.add_zero]
      rw [hLHS, sq_sub_factor x3 x2, ← CommRing.sub_mul, CommRing.mul_comm (CommRing.sub x3 x2) x1,
          ← CommRing.right_distrib]
      congr 1
      rw [CommRing.add_assoc, CommRing.add_comm x2 x1, ← CommRing.add_assoc]
    have hEq := hDiffEq.trans ((congrArg (fun t => CommRing.mul t (CommRing.sub x3 x2)) hs2).trans hPolyDiff.symm)
    rw [hSlopeId] at hEq
    have hAdd := congrArg (fun t => CommRing.add t
      (CommRing.add (CommRing.add (CommRing.mul x2 x2) (CommRing.add (CommRing.mul x2 x1) (CommRing.mul x1 x1))) a)) hEq
    rw [CommRing.sub_add_cancel, CommRing.sub_add_cancel] at hAdd
    exact CommRing.sub_eq_zero_iff.mpr hAdd
  have hFinal : CommRing.sub (CommRing.mul y3 y3) (CommRing.mul y1 y1) =
      CommRing.sub
        (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x3 x3) x3) (CommRing.mul a x3)) b)
        (CommRing.mul y1 y1) := by
    rw [hY3Diff, hDiff31, hKey]
  have hFinal2 := congrArg (fun t => CommRing.add t (CommRing.mul y1 y1)) hFinal
  rw [CommRing.sub_add_cancel, CommRing.sub_add_cancel] at hFinal2
  exact hFinal2

/-- Helper 5: `(u + v + v)(u - v) = (u^2 + u v) - (v^2 + v^2)`. -/
theorem tangent_factor_id {R : Type} [CommRing R] (u v : R) :
    CommRing.mul (CommRing.add (CommRing.add u v) v) (CommRing.sub u v) =
    CommRing.sub (CommRing.add (CommRing.mul u u) (CommRing.mul u v))
      (CommRing.add (CommRing.mul v v) (CommRing.mul v v)) := by
  rw [CommRing.right_distrib, CommRing.right_distrib, CommRing.mul_sub, CommRing.mul_sub]
  unfold CommRing.sub
  rw [CommRing.neg_add, CommRing.mul_comm v u]
  let A1 := CommRing.mul u u
  let B1 := CommRing.mul u v
  let C1 := CommRing.mul v v
  calc CommRing.add (CommRing.add (CommRing.add A1 (CommRing.neg B1)) (CommRing.add B1 (CommRing.neg C1)))
          (CommRing.add B1 (CommRing.neg C1))
      = CommRing.add (CommRing.add A1 (CommRing.neg C1)) (CommRing.add B1 (CommRing.neg C1)) := by
          congr 1
          rw [CommRing.add_assoc A1, ← CommRing.add_assoc (CommRing.neg B1) B1,
              CommRing.add_left_neg, CommRing.zero_add]
    _ = CommRing.add (CommRing.add A1 B1) (CommRing.add (CommRing.neg C1) (CommRing.neg C1)) := by
          rw [CommRing.add_assoc A1, ← CommRing.add_assoc (CommRing.neg C1) B1,
              CommRing.add_comm (CommRing.neg C1) B1, CommRing.add_assoc B1 (CommRing.neg C1),
              ← CommRing.add_assoc A1]

/-- Direct proof that for `(x1, y1)` on `y^2 = x^3 + ax + b` with `2*y1 ≠ 0`,
    the tangent doubling point `(x3, y3)` lies on `y^2 = x^3 + ax + b`. -/
theorem tangent_onCurve {a b x1 y1 : F}
    (h1 : CommRing.mul y1 y1 = CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x1 x1) x1) (CommRing.mul a x1)) b)
    (h2y : CommRing.mul (CommRing.natCast 2) y1 ≠ CommRing.zero) :
    let s := CommRing.mul (CommRing.add (CommRing.mul (CommRing.natCast 3) (CommRing.mul x1 x1)) a)
               (Field.inv (CommRing.mul (CommRing.natCast 2) y1))
    let x3 := CommRing.sub (CommRing.sub (CommRing.mul s s) x1) x1
    let y3 := CommRing.sub (CommRing.mul s (CommRing.sub x1 x3)) y1
    CommRing.mul y3 y3 = CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x3 x3) x3) (CommRing.mul a x3)) b := by
  intro s x3 y3
  have hs : CommRing.mul (CommRing.add s s) y1 =
      CommRing.add (CommRing.mul (CommRing.natCast 3) (CommRing.mul x1 x1)) a := by
    have h2s : CommRing.mul (CommRing.add s s) y1 = CommRing.mul s (CommRing.mul (CommRing.natCast 2) y1) := by
      have h2 : (CommRing.natCast 2 : F) = CommRing.add CommRing.one CommRing.one := by
        simp only [CommRing.natCast, CommRing.zero_add]
      rw [h2, CommRing.right_distrib (CommRing.one) (CommRing.one) y1, CommRing.one_mul,
          CommRing.left_distrib, CommRing.right_distrib]
    rw [h2s]
    dsimp [s]
    rw [CommRing.mul_assoc, Field.inv_mul_cancel _ h2y, CommRing.mul_one]
  have hs2 : CommRing.mul s s = CommRing.add (CommRing.add x3 x1) x1 := by
    dsimp [x3]
    rw [CommRing.sub_add_cancel, CommRing.sub_add_cancel]
  have hY3Diff : CommRing.sub (CommRing.mul y3 y3) (CommRing.mul y1 y1) =
      CommRing.mul (CommRing.sub x3 x1)
        (CommRing.add (CommRing.mul (CommRing.mul s s) (CommRing.sub x3 x1))
          (CommRing.mul (CommRing.add s s) y1)) := line_sq_diff s x1 x3 y1
  have hKey :
      CommRing.add (CommRing.mul (CommRing.mul s s) (CommRing.sub x3 x1))
        (CommRing.mul (CommRing.add s s) y1) =
      CommRing.add (CommRing.add (CommRing.mul x3 x3) (CommRing.add (CommRing.mul x3 x1) (CommRing.mul x1 x1))) a := by
    rw [hs2, hs]
    have h3 : CommRing.mul (CommRing.natCast 3) (CommRing.mul x1 x1) =
        CommRing.add (CommRing.add (CommRing.mul x1 x1) (CommRing.mul x1 x1)) (CommRing.mul x1 x1) := by
      simp only [CommRing.natCast, CommRing.zero_add, CommRing.right_distrib, CommRing.one_mul]
    rw [h3, tangent_factor_id x3 x1]
    rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.sub_add_cancel,
        CommRing.add_assoc (CommRing.mul x3 x3)]
  have hDiff31 : CommRing.sub
      (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x3 x3) x3) (CommRing.mul a x3)) b)
      (CommRing.mul y1 y1) =
      CommRing.mul (CommRing.sub x3 x1)
        (CommRing.add (CommRing.add (CommRing.mul x3 x3) (CommRing.add (CommRing.mul x3 x1) (CommRing.mul x1 x1))) a) := by
    rw [h1]; exact weierstrass_diff_factor a b x3 x1
  have hFinal : CommRing.sub (CommRing.mul y3 y3) (CommRing.mul y1 y1) =
      CommRing.sub
        (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x3 x3) x3) (CommRing.mul a x3)) b)
        (CommRing.mul y1 y1) := by
    rw [hY3Diff, hDiff31, hKey]
  have hFinal2 := congrArg (fun t => CommRing.add t (CommRing.mul y1 y1)) hFinal
  rw [CommRing.sub_add_cancel, CommRing.sub_add_cancel] at hFinal2
  exact hFinal2

/-- Complete chord-and-tangent addition law on `AffineEC F a b`. -/
noncomputable def ecAdd {a b : F} (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F)) :
    AffineEC F a b → AffineEC F a b → AffineEC F a b
  | zero, Q => Q
  | P, zero => P
  | affine x1 y1 h1, affine x2 y2 h2c =>
    if hx : x1 = x2 then
      if hy : y1 = CommRing.neg y2 then
        zero
      else
        have h2y : CommRing.mul (CommRing.natCast 2) y1 ≠ CommRing.zero := by
          intro hz
          have hy1 : y1 = CommRing.zero := by
            rcases Field.mul_eq_zero_iff.mp hz with h2z | hyz
            · exact absurd h2z h2
            · exact hyz
          have hy2sq : CommRing.mul y2 y2 = CommRing.zero := by
            rw [h2c, ← hx, ← h1, hy1, CommRing.zero_mul]
          have hy2 : y2 = CommRing.zero := by
            rcases Field.mul_eq_zero_iff.mp hy2sq with h | h <;> exact h
          apply hy
          rw [hy1, hy2, CommRing.neg_zero]
        let s := CommRing.mul (CommRing.add (CommRing.mul (CommRing.natCast 3) (CommRing.mul x1 x1)) a)
                   (Field.inv (CommRing.mul (CommRing.natCast 2) y1))
        let x3 := CommRing.sub (CommRing.sub (CommRing.mul s s) x1) x1
        let y3 := CommRing.sub (CommRing.mul s (CommRing.sub x1 x3)) y1
        affine x3 y3 (tangent_onCurve h1 h2y)
    else
      let s := CommRing.mul (CommRing.sub y2 y1) (Field.inv (CommRing.sub x2 x1))
      let x3 := CommRing.sub (CommRing.sub (CommRing.mul s s) x1) x2
      let y3 := CommRing.sub (CommRing.mul s (CommRing.sub x1 x3)) y1
      affine x3 y3 (chord_onCurve h1 h2c hx)

theorem ecAdd_zero_left {a b : F} (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F))
    (P : AffineEC F a b) : ecAdd h2 zero P = P := rfl

theorem ecAdd_zero_right {a b : F} (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F))
    (P : AffineEC F a b) : ecAdd h2 P zero = P := by
  cases P <;> rfl

theorem ecAdd_neg_self {a b : F} (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F))
    (P : AffineEC F a b) : ecAdd h2 (neg P) P = zero := by
  cases P with
  | zero => rfl
  | affine x y h =>
    dsimp [neg, ecAdd]
    simp only [dite_true]

theorem affine_eq {a b x1 y1 x2 y2 : F} {h1 h2}
    (hx : x1 = x2) (hy : y1 = y2) :
    AffineEC.affine (a := a) (b := b) x1 y1 h1 = AffineEC.affine x2 y2 h2 := by
  subst hx; subst hy; rfl

theorem ecAdd_self_neg {a b : F} (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F))
    (P : AffineEC F a b) : ecAdd h2 P (neg P) = zero := by
  cases P with
  | zero => rfl
  | affine x y h =>
    dsimp [neg, ecAdd]
    split
    · split
      · rfl
      · rename_i hne; exact absurd (CommRing.neg_neg y).symm hne
    · rename_i hne; exact absurd rfl hne

theorem ecAdd_comm {a b : F} (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F))
    (P Q : AffineEC F a b) : ecAdd h2 P Q = ecAdd h2 Q P := by
  cases P with
  | zero => rw [ecAdd_zero_left, ecAdd_zero_right]
  | affine x1 y1 h1 =>
    cases Q with
    | zero => rw [ecAdd_zero_left, ecAdd_zero_right]
    | affine x2 y2 h2c =>
      dsimp [ecAdd]
      by_cases hx : x1 = x2
      · subst hx
        simp only [dite_true]
        by_cases hy : y1 = CommRing.neg y2
        · have hy' : y2 = CommRing.neg y1 := by rw [hy, CommRing.neg_neg]
          rw [dite_eq_left_of_eq_true (eq_true hy), dite_eq_left_of_eq_true (eq_true hy')]
        · have hy' : y2 ≠ CommRing.neg y1 := fun hc => hy (by rw [hc, CommRing.neg_neg])
          rw [dite_eq_right_of_eq_false (eq_false hy), dite_eq_right_of_eq_false (eq_false hy')]
          have hsq : CommRing.mul (CommRing.sub y1 y2) (CommRing.add y1 y2) = CommRing.zero := by
            rw [CommRing.mul_comm, ← sq_sub_factor y1 y2, h1, ← h2c, CommRing.sub_self]
          have hyEq : y1 = y2 := by
            rcases Field.mul_eq_zero_iff.mp hsq with hm | hp
            · exact CommRing.sub_eq_zero_iff.mp hm
            · exact absurd (by rw [← CommRing.neg_eq_of_add_eq_zero hp, CommRing.neg_neg]) hy
          subst hyEq
          rfl
      · have hx' : x2 ≠ x1 := fun hc => hx hc.symm
        simp only [hx, hx', dite_false]
        have hdx1 : CommRing.sub x2 x1 ≠ CommRing.zero := fun h => hx (CommRing.sub_eq_zero_iff.mp h).symm
        have hdx2 : CommRing.sub x1 x2 ≠ CommRing.zero := fun h => hx' (CommRing.sub_eq_zero_iff.mp h).symm
        have hsEq : CommRing.mul (CommRing.sub y2 y1) (Field.inv (CommRing.sub x2 x1)) =
                    CommRing.mul (CommRing.sub y1 y2) (Field.inv (CommRing.sub x1 x2)) := by
          apply Field.mul_left_cancel hdx1
          apply Field.mul_left_cancel hdx2
          have hL : CommRing.mul (CommRing.sub x1 x2)
              (CommRing.mul (CommRing.sub x2 x1)
                (CommRing.mul (CommRing.sub y2 y1) (Field.inv (CommRing.sub x2 x1)))) =
              CommRing.mul (CommRing.sub x1 x2) (CommRing.sub y2 y1) := by
            congr 1
            rw [CommRing.mul_comm (CommRing.sub x2 x1), CommRing.mul_assoc,
                Field.inv_mul_cancel _ hdx1, CommRing.mul_one]
          have hR : CommRing.mul (CommRing.sub x1 x2)
              (CommRing.mul (CommRing.sub x2 x1)
                (CommRing.mul (CommRing.sub y1 y2) (Field.inv (CommRing.sub x1 x2)))) =
              CommRing.mul (CommRing.sub x2 x1) (CommRing.sub y1 y2) := by
            rw [← CommRing.mul_assoc, CommRing.mul_comm (CommRing.sub x1 x2) (CommRing.sub x2 x1),
                CommRing.mul_assoc]
            congr 1
            rw [CommRing.mul_comm (CommRing.sub x1 x2), CommRing.mul_assoc,
                Field.inv_mul_cancel _ hdx2, CommRing.mul_one]
          rw [hL, hR, ← CommRing.neg_sub x2 x1, ← CommRing.neg_sub y1 y2, CommRing.neg_mul_neg]
        have hx3Eq :
            CommRing.sub (CommRing.sub (CommRing.mul (CommRing.mul (CommRing.sub y2 y1) (Field.inv (CommRing.sub x2 x1)))
              (CommRing.mul (CommRing.sub y2 y1) (Field.inv (CommRing.sub x2 x1)))) x1) x2 =
            CommRing.sub (CommRing.sub (CommRing.mul (CommRing.mul (CommRing.sub y1 y2) (Field.inv (CommRing.sub x1 x2)))
              (CommRing.mul (CommRing.sub y1 y2) (Field.inv (CommRing.sub x1 x2)))) x2) x1 := by
          rw [← hsEq]
          unfold CommRing.sub
          rw [CommRing.add_assoc, CommRing.add_comm (CommRing.neg x1) (CommRing.neg x2), ← CommRing.add_assoc]
        have hy3Eq :
            let s := CommRing.mul (CommRing.sub y2 y1) (Field.inv (CommRing.sub x2 x1))
            let x3 := CommRing.sub (CommRing.sub (CommRing.mul s s) x1) x2
            CommRing.sub (CommRing.mul s (CommRing.sub x1 x3)) y1 =
            CommRing.sub (CommRing.mul s (CommRing.sub x2 x3)) y2 := by
          intro s x3
          have hs : CommRing.mul s (CommRing.sub x2 x1) = CommRing.sub y2 y1 := by
            dsimp [s]; rw [CommRing.mul_assoc, Field.inv_mul_cancel _ hdx1, CommRing.mul_one]
          apply CommRing.sub_eq_zero_iff.mp
          have hDiff : CommRing.sub (CommRing.sub (CommRing.mul s (CommRing.sub x1 x3)) y1)
                         (CommRing.sub (CommRing.mul s (CommRing.sub x2 x3)) y2) =
                       CommRing.sub (CommRing.mul s (CommRing.sub x1 x2)) (CommRing.sub y1 y2) := by
            unfold CommRing.sub
            rw [CommRing.neg_add, CommRing.neg_neg, CommRing.left_distrib, CommRing.left_distrib,
                CommRing.left_distrib, CommRing.neg_add, CommRing.neg_add]
            let a1 := CommRing.mul s x1
            let a2 := CommRing.mul s x2
            let a3 := CommRing.mul s (CommRing.neg x3)
            calc CommRing.add (CommRing.add (CommRing.add a1 a3) (CommRing.neg y1))
                    (CommRing.add (CommRing.add (CommRing.neg a2) (CommRing.neg a3)) y2)
                = CommRing.add (CommRing.add (CommRing.add a1 (CommRing.neg a2)) (CommRing.add a3 (CommRing.neg a3)))
                    (CommRing.add (CommRing.neg y1) y2) := by
                    rw [CommRing.add_assoc (CommRing.add a1 a3),
                        ← CommRing.add_assoc (CommRing.neg y1) (CommRing.add (CommRing.neg a2) (CommRing.neg a3)),
                        CommRing.add_comm (CommRing.neg y1) (CommRing.add (CommRing.neg a2) (CommRing.neg a3)),
                        CommRing.add_assoc (CommRing.add (CommRing.neg a2) (CommRing.neg a3)) (CommRing.neg y1),
                        ← CommRing.add_assoc (CommRing.add a1 a3)]
                    congr 1
                    rw [CommRing.add_assoc a1 a3, ← CommRing.add_assoc a3 (CommRing.neg a2),
                        CommRing.add_comm a3 (CommRing.neg a2), CommRing.add_assoc (CommRing.neg a2) a3,
                        ← CommRing.add_assoc a1]
              _ = CommRing.add (CommRing.add a1 (CommRing.neg a2)) (CommRing.add (CommRing.neg y1) y2) := by
                    rw [CommRing.add_right_neg, CommRing.add_zero]
              _ = CommRing.add (CommRing.add a1 (CommRing.mul s (CommRing.neg x2)))
                    (CommRing.add (CommRing.neg y1) (CommRing.neg (CommRing.neg y2))) := by
                    rw [CommRing.mul_neg, CommRing.neg_neg]
          rw [hDiff, ← CommRing.neg_sub x2 x1, CommRing.mul_neg, hs, CommRing.neg_sub, CommRing.sub_self]
        have hy3Full :
            CommRing.sub (CommRing.mul (CommRing.mul (CommRing.sub y2 y1) (Field.inv (CommRing.sub x2 x1)))
              (CommRing.sub x1 (CommRing.sub (CommRing.sub (CommRing.mul
                (CommRing.mul (CommRing.sub y2 y1) (Field.inv (CommRing.sub x2 x1)))
                (CommRing.mul (CommRing.sub y2 y1) (Field.inv (CommRing.sub x2 x1)))) x1) x2))) y1 =
            CommRing.sub (CommRing.mul (CommRing.mul (CommRing.sub y1 y2) (Field.inv (CommRing.sub x1 x2)))
              (CommRing.sub x2 (CommRing.sub (CommRing.sub (CommRing.mul
                (CommRing.mul (CommRing.sub y1 y2) (Field.inv (CommRing.sub x1 x2)))
                (CommRing.mul (CommRing.sub y1 y2) (Field.inv (CommRing.sub x1 x2)))) x2) x1))) y2 := by
          rw [hy3Eq]
          rw [hx3Eq, hsEq]
        exact affine_eq hx3Eq hy3Full

theorem ecAdd_self_eq_zero_iff {a b : F} (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F))
    (P : AffineEC F a b) :
    ecAdd h2 P P = zero ↔ neg P = P := by
  cases P with
  | zero =>
    constructor <;> intro _ <;> rfl
  | affine x y h =>
    dsimp [ecAdd, neg]
    split
    · split
      · rename_i _ hy
        constructor
        · intro _; exact affine_eq rfl hy.symm
        · intro _; rfl
      · rename_i _ hy
        constructor
        · intro hc; cases hc
        · intro hEq; injection hEq with _ hyn; exact absurd hyn.symm hy
    · rename_i hne; exact absurd rfl hne

end AffineEC

/-- Helper map from `ProjTriple F a b` to `AffineEC F a b`. -/
noncomputable def projTripleToAffine (a b : F) (t : ProjTriple F a b) : AffineEC F a b :=
  if hz : t.Z = CommRing.zero then
    AffineEC.zero
  else
    let iz := Field.inv t.Z
    AffineEC.affine (CommRing.mul t.X iz) (CommRing.mul t.Y iz) (by
      have hiz : CommRing.mul t.Z iz = CommRing.one := Field.mul_inv_cancel t.Z hz
      have hon := congrArg (CommRing.mul (CommRing.pow iz 3)) t.onCurve
      have hL : CommRing.mul (CommRing.pow iz 3) (CommRing.mul (CommRing.mul t.Y t.Y) t.Z) =
          CommRing.mul (CommRing.mul t.Y iz) (CommRing.mul t.Y iz) := by
        simp only [CommRing.pow, CommRing.one_mul]
        calc CommRing.mul (CommRing.mul (CommRing.mul iz iz) iz) (CommRing.mul (CommRing.mul t.Y t.Y) t.Z)
            = CommRing.mul (CommRing.mul (CommRing.mul iz iz) (CommRing.mul t.Y t.Y)) (CommRing.mul t.Z iz) := by
                rw [CommRing.mul_assoc, ← CommRing.mul_assoc iz (CommRing.mul t.Y t.Y) t.Z,
                    CommRing.mul_comm iz (CommRing.mul t.Y t.Y), CommRing.mul_assoc (CommRing.mul t.Y t.Y) iz t.Z,
                    CommRing.mul_comm iz t.Z, ← CommRing.mul_assoc]
          _ = CommRing.mul (CommRing.mul t.Y iz) (CommRing.mul t.Y iz) := by
                rw [hiz, CommRing.mul_one]
                rw [CommRing.mul_assoc, ← CommRing.mul_assoc iz t.Y t.Y,
                    CommRing.mul_comm iz t.Y, CommRing.mul_assoc t.Y iz t.Y,
                    ← CommRing.mul_assoc, CommRing.mul_comm iz t.Y, CommRing.mul_comm t.Y iz]
      have hR : CommRing.mul (CommRing.pow iz 3)
          (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul t.X t.X) t.X)
            (CommRing.mul (CommRing.mul a t.X) (CommRing.mul t.Z t.Z)))
            (CommRing.mul b (CommRing.mul (CommRing.mul t.Z t.Z) t.Z))) =
          CommRing.add (CommRing.add
            (CommRing.mul (CommRing.mul (CommRing.mul t.X iz) (CommRing.mul t.X iz)) (CommRing.mul t.X iz))
            (CommRing.mul a (CommRing.mul t.X iz))) b := by
        rw [CommRing.left_distrib, CommRing.left_distrib]
        congr 1
        · congr 1
          · simp only [CommRing.pow, CommRing.one_mul]
            rw [CommRing.mul_assoc, ← CommRing.mul_assoc iz (CommRing.mul t.X t.X) t.X,
                CommRing.mul_comm iz (CommRing.mul t.X t.X), CommRing.mul_assoc (CommRing.mul t.X t.X) iz t.X,
                CommRing.mul_comm iz t.X, ← CommRing.mul_assoc]
            congr 1
            rw [CommRing.mul_assoc, ← CommRing.mul_assoc iz t.X t.X,
                CommRing.mul_comm iz t.X, CommRing.mul_assoc t.X iz t.X,
                ← CommRing.mul_assoc, CommRing.mul_comm iz t.X, CommRing.mul_comm t.X iz]
          · simp only [CommRing.pow, CommRing.one_mul]
            have hz2 : CommRing.mul (CommRing.mul iz iz) (CommRing.mul t.Z t.Z) = CommRing.one := by
              rw [CommRing.mul_assoc, ← CommRing.mul_assoc iz t.Z t.Z,
                  CommRing.mul_comm iz t.Z, hiz, CommRing.one_mul, CommRing.mul_comm iz t.Z, hiz]
            calc CommRing.mul (CommRing.mul (CommRing.mul iz iz) iz)
                    (CommRing.mul (CommRing.mul a t.X) (CommRing.mul t.Z t.Z))
                = CommRing.mul (CommRing.mul (CommRing.mul iz iz) (CommRing.mul t.Z t.Z))
                    (CommRing.mul iz (CommRing.mul a t.X)) := by
                    rw [CommRing.mul_assoc, ← CommRing.mul_assoc iz (CommRing.mul a t.X),
                        CommRing.mul_comm (CommRing.mul iz (CommRing.mul a t.X)) (CommRing.mul t.Z t.Z),
                        ← CommRing.mul_assoc]
              _ = CommRing.mul a (CommRing.mul t.X iz) := by
                    rw [hz2, CommRing.one_mul, CommRing.mul_comm iz, CommRing.mul_assoc]
        · simp only [CommRing.pow, CommRing.one_mul]
          have hz3 : CommRing.mul (CommRing.mul (CommRing.mul iz iz) iz)
              (CommRing.mul (CommRing.mul t.Z t.Z) t.Z) = CommRing.one := by
            rw [CommRing.mul_assoc, ← CommRing.mul_assoc iz (CommRing.mul t.Z t.Z) t.Z,
                CommRing.mul_comm iz (CommRing.mul t.Z t.Z),
                CommRing.mul_assoc (CommRing.mul t.Z t.Z) iz t.Z,
                CommRing.mul_comm iz t.Z, hiz, CommRing.mul_one]
            rw [CommRing.mul_assoc, ← CommRing.mul_assoc iz t.Z t.Z,
                CommRing.mul_comm iz t.Z, hiz, CommRing.one_mul, CommRing.mul_comm iz t.Z, hiz]
          rw [CommRing.mul_comm b, ← CommRing.mul_assoc, hz3, CommRing.one_mul]
      rw [← hL, ← hR]; exact hon)

/-- Theorem 4.1: Exact bijection `ProjCurve F a b ≃ AffineEC F a b` over any field `F`. -/
noncomputable def projCurveFieldEquiv (a b : F) :
    Equiv (ProjCurve F a b) (AffineEC F a b) where
  toFun P :=
    Quotient.liftOn P (projTripleToAffine a b) (by
      intro t1 t2 ⟨u, hx, hy, hz⟩
      dsimp [projTripleToAffine]
      have hu : u.val ≠ CommRing.zero := (Field.isUnit_iff_ne_zero u.val).mp ⟨u.inv, u.mul_inv⟩
      by_cases hz1 : t1.Z = CommRing.zero
      · have hz2 : t2.Z = CommRing.zero := by rw [hz, hz1, CommRing.mul_zero]
        simp only [hz1, hz2, dite_true]
      · have hz2 : t2.Z ≠ CommRing.zero := by
          intro h0; rw [hz] at h0
          rcases Field.mul_eq_zero_iff.mp h0 with h | h
          · exact hu h
          · exact hz1 h
        simp only [hz1, hz2, dite_false]
        have hInv : Field.inv t2.Z = CommRing.mul u.inv (Field.inv t1.Z) := by
          apply Field.mul_left_cancel hz2
          rw [Field.mul_inv_cancel t2.Z hz2, hz]
          rw [CommRing.mul_assoc, ← CommRing.mul_assoc t1.Z u.inv,
              CommRing.mul_comm t1.Z u.inv, CommRing.mul_assoc u.inv t1.Z,
              Field.mul_inv_cancel t1.Z hz1, CommRing.mul_one, u.mul_inv]
        apply AffineEC.affine_eq
        · rw [hx, hInv, CommRing.mul_assoc, ← CommRing.mul_assoc t1.X u.inv,
              CommRing.mul_comm t1.X u.inv, CommRing.mul_assoc u.inv, ← CommRing.mul_assoc,
              u.mul_inv, CommRing.one_mul]
        · rw [hy, hInv, CommRing.mul_assoc, ← CommRing.mul_assoc t1.Y u.inv,
              CommRing.mul_comm t1.Y u.inv, CommRing.mul_assoc u.inv, ← CommRing.mul_assoc,
              u.mul_inv, CommRing.one_mul])
  invFun P :=
    match P with
    | AffineEC.zero => ProjCurve.O a b
    | AffineEC.affine x y h =>
      Quotient.mk (projCurveSetoid F a b)
        ⟨x, y, CommRing.one,
         ⟨CommRing.zero, CommRing.zero, CommRing.one, by
           rw [CommRing.zero_mul, CommRing.zero_mul, CommRing.one_mul, CommRing.zero_add, CommRing.zero_add]⟩,
         by unfold WeierstrassHom; rw [CommRing.mul_one, CommRing.mul_one, CommRing.mul_one, CommRing.mul_one, CommRing.mul_one]; exact h⟩
  left_inv P := by
    induction P using Quotient.ind with
    | _ t =>
      change (match projTripleToAffine a b t with
              | AffineEC.zero => ProjCurve.O a b
              | AffineEC.affine x y h => Quotient.mk (projCurveSetoid F a b) ⟨x, y, CommRing.one, _, _⟩) =
             Quotient.mk (projCurveSetoid F a b) t
      unfold projTripleToAffine
      by_cases hz : t.Z = CommRing.zero
      · simp only [hz, dite_true]
        have hx3 : CommRing.mul (CommRing.mul t.X t.X) t.X = CommRing.zero := by
          have hon := t.onCurve
          unfold WeierstrassHom at hon
          rw [hz, CommRing.mul_zero, CommRing.mul_zero, CommRing.mul_zero,
              CommRing.mul_zero, CommRing.mul_zero, CommRing.add_zero, CommRing.add_zero] at hon
          exact hon.symm
        have hx : t.X = CommRing.zero := by
          rcases Field.mul_eq_zero_iff.mp hx3 with hx2 | hx1
          · rcases Field.mul_eq_zero_iff.mp hx2 with h | h <;> exact h
          · exact hx1
        have hy : t.Y ≠ CommRing.zero := by
          intro hy0
          rcases t.unimod with ⟨U, V, W, hU⟩
          rw [hx, hy0, hz, CommRing.mul_zero, CommRing.mul_zero, CommRing.mul_zero,
              CommRing.zero_add, CommRing.zero_add] at hU
          exact Field.zero_ne_one hU
        apply Quotient.sound
        refine ⟨⟨t.Y, Field.inv t.Y, Field.mul_inv_cancel t.Y hy⟩, ?_, ?_, ?_⟩
        · dsimp [ProjCurve.OTriple]; rw [CommRing.mul_zero]; exact hx
        · dsimp [ProjCurve.OTriple]; rw [CommRing.mul_one]
        · dsimp [ProjCurve.OTriple]; rw [CommRing.mul_zero]; exact hz
      · simp only [hz, dite_false]
        apply Quotient.sound
        refine ⟨⟨t.Z, Field.inv t.Z, Field.mul_inv_cancel t.Z hz⟩, ?_, ?_, ?_⟩
        · dsimp; rw [CommRing.mul_comm t.Z, CommRing.mul_assoc,
                     Field.inv_mul_cancel t.Z hz, CommRing.mul_one]
        · dsimp; rw [CommRing.mul_comm t.Z, CommRing.mul_assoc,
                     Field.inv_mul_cancel t.Z hz, CommRing.mul_one]
        · dsimp; rw [CommRing.mul_one]
  right_inv P := by
    cases P with
    | zero =>
      change projTripleToAffine a b (ProjCurve.OTriple a b) = AffineEC.zero
      unfold projTripleToAffine ProjCurve.OTriple
      simp only [dite_true]
    | affine x y h =>
      change projTripleToAffine a b ⟨x, y, CommRing.one, _, _⟩ = AffineEC.affine x y h
      unfold projTripleToAffine
      have h10 : (CommRing.one : F) ≠ CommRing.zero := fun hc => Field.zero_ne_one hc.symm
      simp only [h10, dite_false]
      have hinv1 : Field.inv (CommRing.one : F) = CommRing.one := by
        have h1 := Field.mul_inv_cancel (CommRing.one : F) h10
        rw [CommRing.one_mul] at h1; exact h1
      exact AffineEC.affine_eq (by rw [hinv1, CommRing.mul_one]) (by rw [hinv1, CommRing.mul_one])

/-- Transported chord-and-tangent addition law on `E_{A,B}(F_n(I))` in the split semisimple case. -/
noncomputable def ncrnEcAdd {n : Nat} (pr : PrimRootOfUnity F n)
    (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F)) (A B : NCRNRing F n) :
    letI := NCRNRing.instCommRing (R := F) pr.hn
    ProjCurve (NCRNRing F n) A B → ProjCurve (NCRNRing F n) A B → ProjCurve (NCRNRing F n) A B :=
  letI := NCRNRing.instCommRing (R := F) pr.hn
  let eSplit := ncrnCurveSpectralEquiv pr A B
  let e0 := projCurveFieldEquiv A.a0 B.a0
  let ej := fun j : Fin n => projCurveFieldEquiv
    (dftFun pr (NCRNRing.phi pr.hn A).2 j) (dftFun pr (NCRNRing.phi pr.hn B).2 j)
  fun P Q =>
    let pS := eSplit.toFun P
    let qS := eSplit.toFun Q
    eSplit.invFun
      (e0.invFun (AffineEC.ecAdd h2 (e0.toFun pS.1) (e0.toFun qS.1)),
       fun j => (ej j).invFun (AffineEC.ecAdd h2 ((ej j).toFun (pS.2 j)) ((ej j).toFun (qS.2 j))))

theorem ncrnEcAdd_comm {n : Nat} (pr : PrimRootOfUnity F n)
    (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F)) (A B : NCRNRing F n) :
    letI := NCRNRing.instCommRing (R := F) pr.hn
    ∀ P Q : ProjCurve (NCRNRing F n) A B,
      ncrnEcAdd pr h2 A B P Q = ncrnEcAdd pr h2 A B Q P := by
  letI := NCRNRing.instCommRing (R := F) pr.hn
  intro P Q
  dsimp [ncrnEcAdd]
  apply congrArg (ncrnCurveSpectralEquiv pr A B).invFun
  apply Prod.ext
  · exact congrArg (projCurveFieldEquiv A.a0 B.a0).invFun (AffineEC.ecAdd_comm h2 _ _)
  · funext j
    exact congrArg (projCurveFieldEquiv _ _).invFun (AffineEC.ecAdd_comm h2 _ _)

theorem ncrnEcAdd_O_left {n : Nat} (pr : PrimRootOfUnity F n)
    (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F)) (A B : NCRNRing F n) :
    letI := NCRNRing.instCommRing (R := F) pr.hn
    ∀ P : ProjCurve (NCRNRing F n) A B,
      ncrnEcAdd pr h2 A B (ProjCurve.O A B) P = P := by
  letI := NCRNRing.instCommRing (R := F) pr.hn
  intro P
  dsimp [ncrnEcAdd]
  have hO1 : ((ncrnCurveSpectralEquiv pr A B).toFun (ProjCurve.O A B)).1 = ProjCurve.O A.a0 B.a0 := by
    apply Quotient.sound
    refine ⟨CommRing.RingUnit.oneUnit, ?_, ?_, ?_⟩
    · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]
      rw [CommRing.one_mul]; rfl
    · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]
      rw [CommRing.one_mul]; rfl
    · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]
      rw [CommRing.one_mul]; rfl
  have hO2 : ∀ j : Fin n, ((ncrnCurveSpectralEquiv pr A B).toFun (ProjCurve.O A B)).2 j = ProjCurve.O _ _ := by
    intro j
    apply Quotient.sound
    letI := CyclicGroupRing.instCommRing (R := F) pr.hn
    have hZ0 : dftFun pr (NCRNRing.phi pr.hn (CommRing.zero : NCRNRing F n)).2 j = CommRing.zero := by
      have h0' : (NCRNRing.phi pr.hn (CommRing.zero : NCRNRing F n)).2 = CommRing.zero :=
        congrArg Prod.snd (NCRNRing.ncrnSplitIso (R := F) pr.hn).toHom.map_zero
      rw [h0']
      exact congrFun (dftIso pr).toHom.map_zero j
    have hO0 : dftFun pr (NCRNRing.phi pr.hn (CommRing.one : NCRNRing F n)).2 j = CommRing.one := by
      have h1' : (NCRNRing.phi pr.hn (CommRing.one : NCRNRing F n)).2 = CommRing.one :=
        congrArg Prod.snd (NCRNRing.ncrnSplitIso (R := F) pr.hn).toHom.map_one
      rw [h1']
      exact congrFun (dftIso pr).toHom.map_one j
    refine ⟨CommRing.RingUnit.oneUnit, ?_, ?_, ?_⟩
    · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]
      rw [CommRing.one_mul]; exact hZ0.symm
    · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]
      rw [CommRing.one_mul]; exact hO0.symm
    · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]
      rw [CommRing.one_mul]; exact hZ0.symm
  have hPair :
      ((projCurveFieldEquiv A.a0 B.a0).invFun
          (AffineEC.ecAdd h2 ((projCurveFieldEquiv A.a0 B.a0).toFun ((ncrnCurveSpectralEquiv pr A B).toFun (ProjCurve.O A B)).1)
            ((projCurveFieldEquiv A.a0 B.a0).toFun ((ncrnCurveSpectralEquiv pr A B).toFun P).1)),
       fun j => (projCurveFieldEquiv _ _).invFun
          (AffineEC.ecAdd h2 ((projCurveFieldEquiv _ _).toFun (((ncrnCurveSpectralEquiv pr A B).toFun (ProjCurve.O A B)).2 j))
            ((projCurveFieldEquiv _ _).toFun (((ncrnCurveSpectralEquiv pr A B).toFun P).2 j)))) =
      (ncrnCurveSpectralEquiv pr A B).toFun P := by
    apply Prod.ext
    · dsimp only
      rw [hO1]
      have hZ : (projCurveFieldEquiv A.a0 B.a0).toFun (ProjCurve.O A.a0 B.a0) = AffineEC.zero := by
        change projTripleToAffine A.a0 B.a0 (ProjCurve.OTriple A.a0 B.a0) = AffineEC.zero
        unfold projTripleToAffine ProjCurve.OTriple
        simp only [dite_true]
      rw [hZ, AffineEC.ecAdd_zero_left, (projCurveFieldEquiv A.a0 B.a0).left_inv]
    · funext j
      dsimp only
      rw [hO2 j]
      have hZ : (projCurveFieldEquiv (dftFun pr (NCRNRing.phi pr.hn A).2 j)
                  (dftFun pr (NCRNRing.phi pr.hn B).2 j)).toFun (ProjCurve.O _ _) = AffineEC.zero := by
        change projTripleToAffine _ _ (ProjCurve.OTriple _ _) = AffineEC.zero
        unfold projTripleToAffine ProjCurve.OTriple
        simp only [dite_true]
      rw [hZ, AffineEC.ecAdd_zero_left, (projCurveFieldEquiv _ _).left_inv]
  rw [hPair, (ncrnCurveSpectralEquiv pr A B).left_inv]

/-- Helpers for Theorem 4.2 (`twoTorsionFin4Equiv`). -/
noncomputable def twoTorsionToFin4 (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F))
    (P : {P : AffineEC F (CommRing.neg CommRing.one) CommRing.zero //
          AffineEC.ecAdd h2 P P = AffineEC.zero}) : Fin 4 :=
  match P.val with
  | AffineEC.zero => (0 : Fin 4)
  | AffineEC.affine x _ _ =>
    if x = CommRing.zero then (1 : Fin 4)
    else if x = CommRing.one then (2 : Fin 4)
    else (3 : Fin 4)

noncomputable def fin4ToTwoTorsion (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F))
    (k : Fin 4) : {P : AffineEC F (CommRing.neg CommRing.one) CommRing.zero //
                   AffineEC.ecAdd h2 P P = AffineEC.zero} :=
  match k.val with
  | 0 => ⟨AffineEC.zero, rfl⟩
  | 1 => ⟨AffineEC.affine CommRing.zero CommRing.zero (by
            rw [CommRing.zero_mul, CommRing.mul_zero, CommRing.zero_add, CommRing.add_zero, CommRing.mul_zero]),
          (AffineEC.ecAdd_self_eq_zero_iff h2 _).mpr (by dsimp [AffineEC.neg]; congr 1; exact CommRing.neg_zero)⟩
  | 2 => ⟨AffineEC.affine CommRing.one CommRing.zero (by
            rw [CommRing.zero_mul, CommRing.one_mul, CommRing.one_mul, CommRing.mul_one,
                CommRing.add_right_neg, CommRing.add_zero]),
          (AffineEC.ecAdd_self_eq_zero_iff h2 _).mpr (by dsimp [AffineEC.neg]; congr 1; exact CommRing.neg_zero)⟩
  | _ => ⟨AffineEC.affine (CommRing.neg CommRing.one) CommRing.zero (by
            rw [CommRing.zero_mul, CommRing.neg_mul_neg, CommRing.one_mul, CommRing.one_mul,
                CommRing.add_left_neg, CommRing.add_zero]),
          (AffineEC.ecAdd_self_eq_zero_iff h2 _).mpr (by dsimp [AffineEC.neg]; congr 1; exact CommRing.neg_zero)⟩

/-- Theorem 4.2: Exponential `4^(n+1)` Two-Torsion Explosion on `E_{-1, 0}(F_n(I))`. -/
noncomputable def twoTorsionFin4Equiv (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F)) :
    Equiv {P : AffineEC F (CommRing.neg CommRing.one) CommRing.zero //
            AffineEC.ecAdd h2 P P = AffineEC.zero} (Fin 4) where
  toFun := twoTorsionToFin4 h2
  invFun := fin4ToTwoTorsion h2
  left_inv := fun ⟨P, hP⟩ => by
    have hNeg := (AffineEC.ecAdd_self_eq_zero_iff h2 P).mp hP
    rcases (AffineEC.neg_eq_self_iff h2 P).mp hNeg with hZ | ⟨x, hOn, hEq⟩
    · subst hZ; rfl
    · subst hEq
      have hCub : CommRing.mul x (CommRing.mul (CommRing.sub x CommRing.one) (CommRing.add x CommRing.one)) = CommRing.zero := by
        have hFac : CommRing.mul (CommRing.sub x CommRing.one) (CommRing.add x CommRing.one) =
            CommRing.sub (CommRing.mul x x) CommRing.one := by
          rw [CommRing.mul_comm, ← AffineEC.sq_sub_factor x CommRing.one, CommRing.one_mul]
        rw [hFac, CommRing.mul_sub, CommRing.mul_one]
        rw [CommRing.zero_mul, CommRing.add_zero, CommRing.neg_mul, CommRing.one_mul] at hOn
        rw [CommRing.mul_comm x (CommRing.mul x x)]
        exact hOn.symm
      rcases Field.mul_eq_zero_iff.mp hCub with hx0 | hx12
      · subst hx0
        have hIdx : twoTorsionToFin4 h2 ⟨AffineEC.affine CommRing.zero CommRing.zero hOn, hP⟩ = (1 : Fin 4) := by
          unfold twoTorsionToFin4; simp only [ite_true]
        rw [hIdx]; rfl
      · have hx0ne : x ≠ CommRing.zero := fun hc => by
          rw [hc, CommRing.zero_sub, CommRing.zero_add, CommRing.neg_mul, CommRing.one_mul] at hx12
          have h10 : (CommRing.one : F) = CommRing.zero := by
            have := congrArg CommRing.neg hx12
            rw [CommRing.neg_neg, CommRing.neg_zero] at this
            exact this
          exact Field.zero_ne_one h10.symm
        rcases Field.mul_eq_zero_iff.mp hx12 with hx1 | hxM1
        · have hx1' : x = CommRing.one := CommRing.sub_eq_zero_iff.mp hx1
          subst hx1'
          have hIdx : twoTorsionToFin4 h2 ⟨AffineEC.affine CommRing.one CommRing.zero hOn, hP⟩ = (2 : Fin 4) := by
            unfold twoTorsionToFin4; simp only [hx0ne, ite_false, ite_true]
          rw [hIdx]; rfl
        · have hxM1' : x = CommRing.neg CommRing.one := by
            have h1 := CommRing.neg_eq_of_add_eq_zero hxM1
            have h2 := congrArg CommRing.neg h1
            rw [CommRing.neg_neg] at h2
            exact h2
          have hx1ne : x ≠ CommRing.one := by
            intro hc; rw [hc] at hxM1
            have h2z : CommRing.natCast 2 = (CommRing.zero : F) := by
              simp only [CommRing.natCast, CommRing.zero_add]; exact hxM1
            exact h2 h2z
          subst hxM1'
          have hIdx : twoTorsionToFin4 h2 ⟨AffineEC.affine (CommRing.neg CommRing.one) CommRing.zero hOn, hP⟩ = (3 : Fin 4) := by
            unfold twoTorsionToFin4; simp only [hx0ne, hx1ne, ite_false]
          rw [hIdx]; rfl
  right_inv := fun ⟨k, hk⟩ => by
    have h10 : (CommRing.one : F) ≠ CommRing.zero := fun hc => Field.zero_ne_one hc.symm
    have hm10 : CommRing.neg (CommRing.one : F) ≠ CommRing.zero := fun hc => by
      have := congrArg CommRing.neg hc
      rw [CommRing.neg_neg, CommRing.neg_zero] at this
      exact h10 this
    have hm11 : CommRing.neg (CommRing.one : F) ≠ CommRing.one := fun hc => by
      have h2z : CommRing.natCast 2 = (CommRing.zero : F) := by
        simp only [CommRing.natCast, CommRing.zero_add]
        calc CommRing.add (CommRing.one : F) CommRing.one
            = CommRing.add (CommRing.neg CommRing.one) CommRing.one := by rw [hc]
          _ = CommRing.zero := CommRing.add_left_neg CommRing.one
      exact h2 h2z
    match k with
    | 0 => rfl
    | 1 => apply Fin.ext; unfold twoTorsionToFin4 fin4ToTwoTorsion; simp only [ite_true]; rfl
    | 2 => apply Fin.ext; unfold twoTorsionToFin4 fin4ToTwoTorsion; simp only [h10, ite_false, ite_true]; rfl
    | 3 => apply Fin.ext; unfold twoTorsionToFin4 fin4ToTwoTorsion; simp only [hm10, hm11, ite_false]; rfl
    | k + 4 => omega

theorem ncrn_curve_neg1_zero_nonsingular {n : Nat} (hn : 0 < n)
    (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F)) :
    letI := NCRNRing.instCommRing (R := F) hn
    IsNonsingular (CommRing.neg (CommRing.one : NCRNRing F n)) CommRing.zero := by
  letI := NCRNRing.instCommRing (R := F) hn
  unfold IsNonsingular weierstrassDisc weierstrassDiscCore
  have h64 : CommRing.neg (CommRing.mul (CommRing.natCast 16)
      (CommRing.add (CommRing.mul (CommRing.natCast 4) (CommRing.pow (CommRing.neg CommRing.one) 3))
        (CommRing.mul (CommRing.natCast 27) (CommRing.pow CommRing.zero 2)))) =
      CommRing.pow (CommRing.natCast 2 : NCRNRing F n) 6 := by
    have h02 : CommRing.pow (CommRing.zero : NCRNRing F n) 2 = CommRing.zero := by
      simp only [CommRing.pow, CommRing.mul_zero]
    have hm13 : CommRing.pow (CommRing.neg (CommRing.one : NCRNRing F n)) 3 = CommRing.neg CommRing.one := by
      simp only [CommRing.pow, CommRing.one_mul, CommRing.neg_mul_neg]
    rw [h02, CommRing.mul_zero, CommRing.add_zero, hm13, CommRing.mul_neg, CommRing.mul_one,
        CommRing.mul_neg, CommRing.neg_neg, ← CommRing.natCast_mul]
    have h2p6 : CommRing.pow (CommRing.natCast 2 : NCRNRing F n) 6 = CommRing.natCast 64 := by
      simp only [CommRing.pow, CommRing.one_mul, ← CommRing.natCast_mul]
    rw [h2p6]
  rw [h64]
  apply CommRing.isUnit_pow
  refine ⟨⟨Field.inv (CommRing.natCast 2), fun _ => CommRing.zero⟩, ?_⟩
  apply NCRNRing.ext
  · have h2a : (CommRing.natCast 2 : NCRNRing F n).a0 = CommRing.natCast 2 := by
      simp only [CommRing.natCast, CommRing.zero_add]; rfl
    change CommRing.mul (CommRing.natCast 2 : NCRNRing F n).a0 (Field.inv (CommRing.natCast 2)) = CommRing.one
    rw [h2a]
    exact Field.mul_inv_cancel _ h2
  · intro k
    have h2c : ∀ i, (CommRing.natCast 2 : NCRNRing F n).c i = CommRing.zero := fun i => by
      simp only [CommRing.natCast, CommRing.zero_add]
      change CommRing.add CommRing.zero CommRing.zero = CommRing.zero
      exact CommRing.zero_add CommRing.zero
    change CommRing.add (CommRing.add (CommRing.mul _ CommRing.zero)
            (CommRing.mul _ ((CommRing.natCast 2 : NCRNRing F n).c k)))
            (finSum (fun i : Fin n => CommRing.mul ((CommRing.natCast 2 : NCRNRing F n).c i) CommRing.zero)) = CommRing.zero
    rw [h2c k, CommRing.mul_zero, CommRing.mul_zero, CommRing.zero_add,
        finSum_congr (fun i => CommRing.mul_zero _), finSum_zero, CommRing.zero_add]

/-- Theorem 4.3: Full Exponential `4^(n+1)` Two-Torsion Bijection for `E_{-1, 0}(F_n(I))`. -/
noncomputable def ncrnTwoTorsionExplosion {n : Nat} (pr : PrimRootOfUnity F n)
    (h2 : CommRing.natCast 2 ≠ (CommRing.zero : F)) :
    letI := NCRNRing.instCommRing (R := F) pr.hn
    let A : NCRNRing F n := CommRing.neg CommRing.one
    let B : NCRNRing F n := CommRing.zero
    Equiv {P : ProjCurve (NCRNRing F n) A B // ncrnEcAdd pr h2 A B P P = ProjCurve.O A B}
          (Fin 4 × (Fin n → Fin 4)) := by
  letI := NCRNRing.instCommRing (R := F) pr.hn
  letI := CyclicGroupRing.instCommRing (R := F) pr.hn
  let A : NCRNRing F n := CommRing.neg CommRing.one
  let B : NCRNRing F n := CommRing.zero
  have hA0 : A.a0 = CommRing.neg CommRing.one := rfl
  have hB0 : B.a0 = CommRing.zero := rfl
  have hAj : ∀ j : Fin n, dftFun pr (NCRNRing.phi pr.hn A).2 j = CommRing.neg CommRing.one := fun j => by
    have h1 : (NCRNRing.phi pr.hn A).2 = CommRing.neg CommRing.one := by
      have hNeg := (NCRNRing.ncrnSplitIso (R := F) pr.hn).toHom.map_neg CommRing.one
      have hOne := (NCRNRing.ncrnSplitIso (R := F) pr.hn).toHom.map_one
      exact (congrArg Prod.snd hNeg).trans (congrArg CommRing.neg (congrArg Prod.snd hOne))
    rw [h1]
    have hD := (dftIso pr).toHom.map_neg CommRing.one
    have hD1 := (dftIso pr).toHom.map_one
    exact (congrFun hD j).trans (congrArg CommRing.neg (congrFun hD1 j))
  have hBj : ∀ j : Fin n, dftFun pr (NCRNRing.phi pr.hn B).2 j = CommRing.zero := fun j => by
    have h0 : (NCRNRing.phi pr.hn B).2 = CommRing.zero :=
      congrArg Prod.snd (NCRNRing.ncrnSplitIso (R := F) pr.hn).toHom.map_zero
    rw [h0]
    exact congrFun (dftIso pr).toHom.map_zero j
  -- Helper: cast AffineEC along coefficient equalities
  let castAff : ∀ {a1 b1 a2 b2 : F}, a1 = a2 → b1 = b2 → AffineEC F a1 b1 → AffineEC F a2 b2 :=
    fun ha hb P => ha ▸ hb ▸ P
  have hCastAdd : ∀ {a1 b1 a2 b2 : F} (ha : a1 = a2) (hb : b1 = b2) (P Q : AffineEC F a1 b1),
      castAff ha hb (AffineEC.ecAdd h2 P Q) = AffineEC.ecAdd h2 (castAff ha hb P) (castAff ha hb Q) := by
    intro a1 b1 a2 b2 ha hb P Q; subst ha; subst hb; rfl
  have hCastZero : ∀ {a1 b1 a2 b2 : F} (ha : a1 = a2) (hb : b1 = b2),
      castAff ha hb AffineEC.zero = AffineEC.zero := by
    intro a1 b1 a2 b2 ha hb; subst ha; subst hb; rfl
  let eSplit := ncrnCurveSpectralEquiv pr A B
  let e0 := projCurveFieldEquiv A.a0 B.a0
  let ej := fun j : Fin n => projCurveFieldEquiv
    (dftFun pr (NCRNRing.phi pr.hn A).2 j) (dftFun pr (NCRNRing.phi pr.hn B).2 j)
  let e4 := twoTorsionFin4Equiv h2
  -- Show P + P = O iff each spectral component satisfies c + c = zero!
  have hO1 : (eSplit.toFun (ProjCurve.O A B)).1 = ProjCurve.O A.a0 B.a0 := by
    apply Quotient.sound
    refine ⟨CommRing.RingUnit.oneUnit, ?_, ?_, ?_⟩ <;>
    · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]; rw [CommRing.one_mul]; rfl
  have hO2 : ∀ j : Fin n, (eSplit.toFun (ProjCurve.O A B)).2 j = ProjCurve.O _ _ := fun j => by
    apply Quotient.sound
    have hZ0 : dftFun pr (NCRNRing.phi pr.hn (CommRing.zero : NCRNRing F n)).2 j = CommRing.zero := by
      have h0' : (NCRNRing.phi pr.hn (CommRing.zero : NCRNRing F n)).2 = CommRing.zero :=
        congrArg Prod.snd (NCRNRing.ncrnSplitIso (R := F) pr.hn).toHom.map_zero
      rw [h0']; exact congrFun (dftIso pr).toHom.map_zero j
    have hO0 : dftFun pr (NCRNRing.phi pr.hn (CommRing.one : NCRNRing F n)).2 j = CommRing.one := by
      have h1' : (NCRNRing.phi pr.hn (CommRing.one : NCRNRing F n)).2 = CommRing.one :=
        congrArg Prod.snd (NCRNRing.ncrnSplitIso (R := F) pr.hn).toHom.map_one
      rw [h1']; exact congrFun (dftIso pr).toHom.map_one j
    refine ⟨CommRing.RingUnit.oneUnit, ?_, ?_, ?_⟩
    · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]; rw [CommRing.one_mul]; exact hZ0.symm
    · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]; rw [CommRing.one_mul]; exact hO0.symm
    · dsimp [mapProjTriple, ProjCurve.OTriple, CommRing.RingUnit.oneUnit]; rw [CommRing.one_mul]; exact hZ0.symm
  have hToO0 : e0.toFun (ProjCurve.O A.a0 B.a0) = AffineEC.zero := by
    change projTripleToAffine A.a0 B.a0 (ProjCurve.OTriple A.a0 B.a0) = AffineEC.zero
    unfold projTripleToAffine ProjCurve.OTriple; simp only [dite_true]
  have hToOj : ∀ j : Fin n, (ej j).toFun (ProjCurve.O _ _) = AffineEC.zero := fun j => by
    change projTripleToAffine _ _ (ProjCurve.OTriple _ _) = AffineEC.zero
    unfold projTripleToAffine ProjCurve.OTriple; simp only [dite_true]
  have h2TorIff : ∀ P : ProjCurve (NCRNRing F n) A B,
      ncrnEcAdd pr h2 A B P P = ProjCurve.O A B ↔
      (AffineEC.ecAdd h2 (e0.toFun (eSplit.toFun P).1) (e0.toFun (eSplit.toFun P).1) = AffineEC.zero ∧
       ∀ j : Fin n, AffineEC.ecAdd h2 ((ej j).toFun ((eSplit.toFun P).2 j))
                      ((ej j).toFun ((eSplit.toFun P).2 j)) = AffineEC.zero) := by
    intro P
    constructor
    · intro hP
      have hS := congrArg eSplit.toFun hP
      dsimp [ncrnEcAdd] at hS
      rw [eSplit.right_inv] at hS
      constructor
      · have h1 := congrArg Prod.fst hS
        dsimp only at h1
        rw [hO1] at h1
        have h1' := congrArg e0.toFun h1
        rw [e0.right_inv, hToO0] at h1'
        exact h1'
      · intro j
        have h2j := congrFun (congrArg Prod.snd hS) j
        dsimp only at h2j
        rw [hO2 j] at h2j
        have h2j' := congrArg (ej j).toFun h2j
        rw [(ej j).right_inv, hToOj j] at h2j'
        exact h2j'
    · intro ⟨h1, h2j⟩
      dsimp [ncrnEcAdd]
      have hPair :
          (e0.invFun (AffineEC.ecAdd h2 (e0.toFun (eSplit.toFun P).1) (e0.toFun (eSplit.toFun P).1)),
           fun j => (ej j).invFun (AffineEC.ecAdd h2 ((ej j).toFun ((eSplit.toFun P).2 j))
             ((ej j).toFun ((eSplit.toFun P).2 j)))) = eSplit.toFun (ProjCurve.O A B) := by
        apply Prod.ext
        · dsimp only; rw [h1, hO1]; rfl
        · funext j; dsimp only; rw [h2j j, hO2 j]; rfl
      rw [hPair, eSplit.left_inv]
  exact {
    toFun := fun ⟨P, hP⟩ =>
      let hC := (h2TorIff P).mp hP
      (e4.toFun ⟨castAff hA0 hB0 (e0.toFun (eSplit.toFun P).1), by
          rw [← hCastAdd hA0 hB0, hC.1, hCastZero hA0 hB0]⟩,
       fun j => e4.toFun ⟨castAff (hAj j) (hBj j) ((ej j).toFun ((eSplit.toFun P).2 j)), by
          rw [← hCastAdd (hAj j) (hBj j), hC.2 j, hCastZero (hAj j) (hBj j)]⟩)
    invFun := fun ⟨k0, kj⟩ =>
      let p0 := castAff hA0.symm hB0.symm (e4.invFun k0).val
      let pj := fun j : Fin n => castAff (hAj j).symm (hBj j).symm (e4.invFun (kj j)).val
      ⟨eSplit.invFun (e0.invFun p0, fun j => (ej j).invFun (pj j)),
       (h2TorIff _).mpr ⟨by
         rw [eSplit.right_inv]; dsimp only; rw [e0.right_inv]
         dsimp [p0]; rw [← hCastAdd hA0.symm hB0.symm, (e4.invFun k0).property]; exact hCastZero hA0.symm hB0.symm,
         fun j => by
         rw [eSplit.right_inv]; dsimp only; rw [(ej j).right_inv]
         dsimp [pj]; rw [← hCastAdd (hAj j).symm (hBj j).symm, (e4.invFun (kj j)).property]; exact hCastZero (hAj j).symm (hBj j).symm⟩⟩
    left_inv := fun ⟨P, hP⟩ => by
      apply Subtype.ext
      dsimp only
      have hC := (h2TorIff P).mp hP
      have hP1 : AffineEC.ecAdd h2 (castAff hA0 hB0 (e0.toFun (eSplit.toFun P).1))
            (castAff hA0 hB0 (e0.toFun (eSplit.toFun P).1)) = AffineEC.zero := by
        rw [← hCastAdd hA0 hB0, hC.1, hCastZero hA0 hB0]
      have hP2 : ∀ j : Fin n, AffineEC.ecAdd h2 (castAff (hAj j) (hBj j) ((ej j).toFun ((eSplit.toFun P).2 j)))
            (castAff (hAj j) (hBj j) ((ej j).toFun ((eSplit.toFun P).2 j))) = AffineEC.zero := fun j => by
        rw [← hCastAdd (hAj j) (hBj j), hC.2 j, hCastZero (hAj j) (hBj j)]
      have hPair :
          (e0.invFun (castAff hA0.symm hB0.symm (e4.invFun (e4.toFun
            ⟨castAff hA0 hB0 (e0.toFun (eSplit.toFun P).1), hP1⟩)).val),
           fun j => (ej j).invFun (castAff (hAj j).symm (hBj j).symm (e4.invFun (e4.toFun
            ⟨castAff (hAj j) (hBj j) ((ej j).toFun ((eSplit.toFun P).2 j)), hP2 j⟩)).val)) =
          eSplit.toFun P := by
        apply Prod.ext
        · dsimp only
          rw [e4.left_inv]
          have hCastInv : ∀ {a1 b1 a2 b2 : F} (ha : a1 = a2) (hb : b1 = b2) (Q : AffineEC F a1 b1),
              castAff ha.symm hb.symm (castAff ha hb Q) = Q := by
            intro a1 b1 a2 b2 ha hb Q; subst ha; subst hb; rfl
          rw [hCastInv hA0 hB0, e0.left_inv]
        · funext j; dsimp only
          rw [e4.left_inv]
          have hCastInv : ∀ {a1 b1 a2 b2 : F} (ha : a1 = a2) (hb : b1 = b2) (Q : AffineEC F a1 b1),
              castAff ha.symm hb.symm (castAff ha hb Q) = Q := by
            intro a1 b1 a2 b2 ha hb Q; subst ha; subst hb; rfl
          rw [hCastInv (hAj j) (hBj j), (ej j).left_inv]
      rw [hPair, eSplit.left_inv]
    right_inv := fun ⟨k0, kj⟩ => by
      apply Prod.ext
      · dsimp only
        have hSub : ∀ hProp, (⟨castAff hA0 hB0 (e0.toFun (eSplit.toFun (eSplit.invFun
            (e0.invFun (castAff hA0.symm hB0.symm (e4.invFun k0).val),
             fun j => (ej j).invFun (castAff (hAj j).symm (hBj j).symm (e4.invFun (kj j)).val)))).1), hProp⟩ :
            {P : AffineEC F (CommRing.neg CommRing.one) CommRing.zero // AffineEC.ecAdd h2 P P = AffineEC.zero}) =
            e4.invFun k0 := fun _ => by
          apply Subtype.ext
          dsimp only
          rw [eSplit.right_inv]; dsimp only; rw [e0.right_inv]
        rw [hSub, e4.right_inv]
      · funext j
        dsimp only
        have hSub : ∀ hProp, (⟨castAff (hAj j) (hBj j) ((ej j).toFun ((eSplit.toFun (eSplit.invFun
            (e0.invFun (castAff hA0.symm hB0.symm (e4.invFun k0).val),
             fun j => (ej j).invFun (castAff (hAj j).symm (hBj j).symm (e4.invFun (kj j)).val)))).2 j)), hProp⟩ :
            {P : AffineEC F (CommRing.neg CommRing.one) CommRing.zero // AffineEC.ecAdd h2 P P = AffineEC.zero}) =
            e4.invFun (kj j) := fun _ => by
          apply Subtype.ext
          dsimp only
          rw [eSplit.right_inv]; dsimp only; rw [(ej j).right_inv]
          have hCastInv : ∀ {a1 b1 a2 b2 : F} (ha : a1 = a2) (hb : b1 = b2) (Q : AffineEC F a2 b2),
              castAff ha hb (castAff ha.symm hb.symm Q) = Q := by
            intro a1 b1 a2 b2 ha hb Q; subst ha; subst hb; rfl
          exact hCastInv (hAj j) (hBj j) _
        rw [hSub, e4.right_inv]
  }

end FieldEllipticCurve

/-! ## Section 5: Modular Characteristic (`p ∣ n`) — Nilpotence, Formal Group Kernel, and Hensel-Newton Lifting -/

section ModularFormalGroup

variable {R : Type} [CommRing R]

/-- The augmentation map `ε : R[C_n] → R`, `ε(u) = ∑_{k=0}^{n-1} u_k`. -/
def augFun {n : Nat} (u : CyclicGroupRing R n) : R :=
  finSum u.coeff

/-- The cyclic generator `g ∈ R[C_n]` (`g = e_{1 mod n}`). -/
def genG {n : Nat} (hn : 0 < n) : CyclicGroupRing R n :=
  ⟨fun i => if i = ⟨1 % n, Nat.mod_lt 1 hn⟩ then CommRing.one else CommRing.zero⟩

/-- Multiplication by `g` shifts coefficients cyclically: `(g * v)_k = v_{(k - 1) mod n}`. -/
theorem genG_mul_coeff {n : Nat} (hn : 0 < n) (v : CyclicGroupRing R n) (k : Fin n) :
    letI := CyclicGroupRing.instCommRing (R := R) hn
    (CommRing.mul (genG hn) v).coeff k = v.coeff (finSub hn k ⟨1 % n, Nat.mod_lt 1 hn⟩) := by
  letI := CyclicGroupRing.instCommRing (R := R) hn
  change finSum (fun i : Fin n => CommRing.mul
    (if i = ⟨1 % n, Nat.mod_lt 1 hn⟩ then CommRing.one else CommRing.zero)
    (v.coeff (finSub hn k i))) = v.coeff (finSub hn k ⟨1 % n, Nat.mod_lt 1 hn⟩)
  calc finSum (fun i : Fin n => CommRing.mul
          (if i = ⟨1 % n, Nat.mod_lt 1 hn⟩ then CommRing.one else CommRing.zero)
          (v.coeff (finSub hn k i)))
      = finSum (fun i : Fin n => if i = ⟨1 % n, Nat.mod_lt 1 hn⟩
          then v.coeff (finSub hn k ⟨1 % n, Nat.mod_lt 1 hn⟩) else CommRing.zero) := by
          apply finSum_congr; intro i
          by_cases hi : i = ⟨1 % n, Nat.mod_lt 1 hn⟩
          · subst hi; simp [CommRing.one_mul]
          · simp [hi, CommRing.zero_mul]
    _ = v.coeff (finSub hn k ⟨1 % n, Nat.mod_lt 1 hn⟩) := finSum_single _ _

/-- `g^m = e_{m mod n}` in `R[C_n]`. -/
theorem genG_pow_coeff {n : Nat} (hn : 0 < n) (m : Nat) :
    letI := CyclicGroupRing.instCommRing (R := R) hn
    ∀ k : Fin n, (CommRing.pow (genG (R := R) hn) m).coeff k =
      if k = ⟨m % n, Nat.mod_lt m hn⟩ then CommRing.one else CommRing.zero := by
  letI := CyclicGroupRing.instCommRing (R := R) hn
  induction m with
  | zero =>
    intro k
    change (if k = ⟨0, hn⟩ then CommRing.one else CommRing.zero) =
           (if k = ⟨0 % n, Nat.mod_lt 0 hn⟩ then CommRing.one else CommRing.zero)
    have h0 : (⟨0, hn⟩ : Fin n) = ⟨0 % n, Nat.mod_lt 0 hn⟩ := Fin.ext (Nat.zero_mod n).symm
    rw [h0]
  | succ m ih =>
    intro k
    rw [CommRing.pow_succ, CommRing.mul_comm, genG_mul_coeff hn, ih]
    have hiff : finSub hn k ⟨1 % n, Nat.mod_lt 1 hn⟩ = ⟨m % n, Nat.mod_lt m hn⟩ ↔
                k = ⟨(m + 1) % n, Nat.mod_lt (m + 1) hn⟩ := by
      constructor
      · intro h
        have h1 := congrArg (finAdd hn · ⟨1 % n, Nat.mod_lt 1 hn⟩) h
        rw [finAdd_finSub] at h1
        rw [h1]
        apply Fin.ext; dsimp [finAdd]
        rw [← Nat.add_mod]
      · intro h; subst h
        apply Fin.ext; dsimp [finSub]
        have h1 : ((m + 1) % n + (n - 1 % n)) % n = (m + 1 + (n - 1 % n)) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        by_cases hn1 : n = 1
        · subst hn1; simp
        · have h1lt : 1 < n := by omega
          rw [Nat.mod_eq_of_lt h1lt]
          have hEq : m + 1 + (n - 1) = m + n := by omega
          rw [hEq, Nat.add_mod_right]
    split
    · rename_i h1; rw [ite_eq_left_iff.mpr (fun h2 => absurd (hiff.mp h1) h2)]
    · rename_i h1; rw [ite_eq_right_iff.mpr (fun h2 => absurd (hiff.mpr h2) h1)]

/-- `g^n = 1` in `R[C_n]`. -/
theorem genG_pow_n {n : Nat} (hn : 0 < n) :
    letI := CyclicGroupRing.instCommRing (R := R) hn
    CommRing.pow (genG (R := R) hn) n = CommRing.one := by
  letI := CyclicGroupRing.instCommRing (R := R) hn
  apply CyclicGroupRing.ext; intro k
  rw [genG_pow_coeff hn n k]
  have h0 : (⟨n % n, Nat.mod_lt n hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (Nat.mod_self n)
  rw [h0]; rfl

/-- Theorem 5.1: The augmentation ideal `ker(ε) ⊆ R[C_n]` is the principal ideal `(g - 1) R[C_n]`. -/
theorem augmentation_ker_eq_principal {n : Nat} (hn : 0 < n) (u : CyclicGroupRing R n) :
    letI := CyclicGroupRing.instCommRing (R := R) hn
    augFun u = CommRing.zero ↔
      ∃ v : CyclicGroupRing R n, u = CommRing.mul (CommRing.sub (genG hn) CommRing.one) v := by
  letI := CyclicGroupRing.instCommRing (R := R) hn
  constructor
  · intro hAug
    -- Define explicit partial sums `v_k = - ∑_{j=0}^{k} u_j`.
    let v : CyclicGroupRing R n := ⟨fun k => CommRing.neg (finSumAux u.coeff (k.val + 1) k.isLt)⟩
    refine ⟨v, ?_⟩
    apply CyclicGroupRing.ext; intro k
    rw [CommRing.sub_mul, CommRing.one_mul]
    change u.coeff k = CommRing.sub ((CommRing.mul (genG hn) v).coeff k) (v.coeff k)
    rw [genG_mul_coeff hn v k]
    by_cases hn1 : n = 1
    · subst hn1
      have hk0 : k = ⟨0, hn⟩ := Fin.ext (by omega)
      subst hk0
      have hSub0 : finSub hn ⟨0, hn⟩ ⟨1 % 1, Nat.mod_lt 1 hn⟩ = ⟨0, hn⟩ := Fin.ext (by omega)
      rw [hSub0, CommRing.sub_self]
      unfold augFun finSum finSumAux at hAug
      dsimp [finSumAux] at hAug
      rw [CommRing.zero_add] at hAug
      exact hAug
    · have h1lt : 1 < n := by omega
      have hMod1 : (⟨1 % n, Nat.mod_lt 1 hn⟩ : Fin n) = ⟨1, h1lt⟩ := Fin.ext (Nat.mod_eq_of_lt h1lt)
      rw [hMod1]
      by_cases hk0 : k.val = 0
      · have hkEq : k = ⟨0, hn⟩ := Fin.ext hk0
        subst hkEq
        have hPrev : finSub hn ⟨0, hn⟩ ⟨1, h1lt⟩ = ⟨n - 1, by omega⟩ := by
          apply Fin.ext; dsimp [finSub]
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hPrev]
        dsimp [v]
        have hFull : finSumAux u.coeff (n - 1 + 1) (by omega) = CommRing.zero := by
          have hEqN : n - 1 + 1 = n := by omega
          have hCongr : ∀ (m1 m2 : Nat) (h1 : m1 ≤ n) (h2 : m2 ≤ n), m1 = m2 →
              finSumAux u.coeff m1 h1 = finSumAux u.coeff m2 h2 := by
            intro m1 m2 h1 h2 hm; subst hm; rfl
          rw [hCongr _ n _ (Nat.le_refl n) hEqN]
          exact hAug
        rw [hFull, CommRing.neg_zero, CommRing.zero_sub, CommRing.neg_neg]
        simp only [finSumAux, CommRing.zero_add]
      · have hkPos : 0 < k.val := by omega
        have hPrev : finSub hn k ⟨1, h1lt⟩ = ⟨k.val - 1, by omega⟩ := by
          apply Fin.ext; dsimp [finSub]
          have hEq : k.val + (n - 1) = (k.val - 1) + n := by omega
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hPrev]
        dsimp [v]
        have hStep : finSumAux u.coeff (k.val + 1) k.isLt =
            CommRing.add (finSumAux u.coeff (k.val - 1 + 1) (by omega)) (u.coeff k) := by
          have hEqK : k.val = (k.val - 1) + 1 := by omega
          have hAux : finSumAux u.coeff (k.val + 1) k.isLt =
              CommRing.add (finSumAux u.coeff k.val (Nat.le_of_lt k.isLt)) (u.coeff k) := rfl
          rw [hAux]
          congr 1
          have hCongr : ∀ (m1 m2 : Nat) (h1 : m1 ≤ n) (h2 : m2 ≤ n), m1 = m2 →
              finSumAux u.coeff m1 h1 = finSumAux u.coeff m2 h2 := by
            intro m1 m2 h1 h2 hm; subst hm; rfl
          exact hCongr k.val (k.val - 1 + 1) _ _ hEqK
        rw [hStep, CommRing.neg_add]
        unfold CommRing.sub
        rw [CommRing.neg_add, CommRing.neg_neg, CommRing.neg_neg,
            ← CommRing.add_assoc, CommRing.add_left_neg, CommRing.zero_add]
  · intro ⟨v, hv⟩
    subst hv
    rw [CommRing.sub_mul, CommRing.one_mul]
    unfold augFun
    change finSum (fun k : Fin n => CommRing.add ((CommRing.mul (genG hn) v).coeff k) (CommRing.neg (v.coeff k))) = CommRing.zero
    rw [finSum_add, finSum_neg]
    have hShift : finSum (fun k : Fin n => (CommRing.mul (genG hn) v).coeff k) = finSum v.coeff := by
      rw [finSum_congr (fun k => genG_mul_coeff hn v k)]
      exact finSum_bijective v.coeff
        (fun k => finSub hn k ⟨1 % n, Nat.mod_lt 1 hn⟩)
        (fun k => finAdd hn k ⟨1 % n, Nat.mod_lt 1 hn⟩)
        (fun k => finSub_finAdd hn k _) (fun k => finAdd_finSub hn k _)
    rw [hShift, CommRing.add_right_neg]

/-- Theorem 5.2: Modular Nilpotence of `(g - 1)` in `R[C_{p^e}]` when Frobenius holds in characteristic `p`. -/
theorem modular_genG_sub_one_pow {n p e : Nat} (hn : 0 < n) (hne : n = p ^ e)
    (hFrob : letI := CyclicGroupRing.instCommRing (R := R) hn
             ∀ x y : CyclicGroupRing R n,
               CommRing.pow (CommRing.sub x y) p = CommRing.sub (CommRing.pow x p) (CommRing.pow y p)) :
    letI := CyclicGroupRing.instCommRing (R := R) hn
    CommRing.pow (CommRing.sub (genG (R := R) hn) CommRing.one) n = CommRing.zero := by
  letI := CyclicGroupRing.instCommRing (R := R) hn
  have hIter : ∀ k : Nat, ∀ x y : CyclicGroupRing R n,
      CommRing.pow (CommRing.sub x y) (p ^ k) =
      CommRing.sub (CommRing.pow x (p ^ k)) (CommRing.pow y (p ^ k)) := by
    intro k
    induction k with
    | zero => intro x y; simp only [Nat.pow_zero, CommRing.pow_one]
    | succ k ih =>
      intro x y
      rw [Nat.pow_succ, CommRing.pow_mul, ih, hFrob, ← CommRing.pow_mul, ← CommRing.pow_mul]
  have hEqPow : CommRing.pow (CommRing.sub (genG (R := R) hn) CommRing.one) n =
      CommRing.pow (CommRing.sub (genG (R := R) hn) CommRing.one) (p ^ e) :=
    congrArg (CommRing.pow (CommRing.sub (genG (R := R) hn) CommRing.one)) hne
  have hEqG : CommRing.pow (genG (R := R) hn) (p ^ e) = CommRing.pow (genG (R := R) hn) n :=
    congrArg (CommRing.pow (genG (R := R) hn)) hne.symm
  rw [hEqPow, hIter e, hEqG, genG_pow_n hn, CommRing.one_pow, CommRing.sub_self]

/-! ### Formal Group Kernel Bijection & Hensel-Newton Lifting over Any Nilpotent Principal Ideal -/

section NilpotentLifting

variable {S : Type} [CommRing S]

/-- Principal ideal `π₀ S = {w : S // ∃ v, w = π₀ * v}`. -/
def NilIdeal (S : Type) [CommRing S] (pi0 : S) : Type :=
  {w : S // ∃ v : S, w = CommRing.mul pi0 v}

/-- `w` lies in `π₀^k S`. -/
def InPowIdeal (pi0 : S) (k : Nat) (x : S) : Prop :=
  ∃ v : S, x = CommRing.mul (CommRing.pow pi0 k) v

theorem inPowIdeal_zero (pi0 x : S) : InPowIdeal pi0 0 x :=
  ⟨x, by rw [CommRing.pow_zero, CommRing.one_mul]⟩

theorem inPowIdeal_mul_pi0 {pi0 x y : S} {k : Nat}
    (hx : InPowIdeal pi0 k x) (hy : ∃ u, y = CommRing.mul pi0 u) :
    InPowIdeal pi0 (k + 1) (CommRing.mul x y) := by
  rcases hx with ⟨v, hv⟩
  rcases hy with ⟨u, hu⟩
  refine ⟨CommRing.mul v u, ?_⟩
  rw [hv, hu, CommRing.pow_succ]
  rw [CommRing.mul_assoc, ← CommRing.mul_assoc v pi0 u, CommRing.mul_comm v pi0,
      CommRing.mul_assoc pi0 v u, ← CommRing.mul_assoc]

theorem inPowIdeal_eq_zero {pi0 x : S} {r : Nat}
    (hNil : CommRing.pow pi0 r = CommRing.zero) (hx : InPowIdeal pi0 r x) :
    x = CommRing.zero := by
  rcases hx with ⟨v, hv⟩
  rw [hv, hNil, CommRing.zero_mul]

/-- Geometric series inverse: if `π₀^r = 0`, then `1 - π₀ * t` is a unit in `S` for every `t : S`. -/
def geomSeries (x : S) : Nat → S
  | 0 => CommRing.zero
  | k + 1 => CommRing.add (geomSeries x k) (CommRing.pow x k)

theorem one_sub_mul_geomSeries (x : S) (r : Nat) :
    CommRing.mul (CommRing.sub CommRing.one x) (geomSeries x r) =
    CommRing.sub CommRing.one (CommRing.pow x r) := by
  induction r with
  | zero => simp only [geomSeries, CommRing.pow_zero, CommRing.mul_zero, CommRing.sub_self]
  | succ r ih =>
    simp only [geomSeries, CommRing.left_distrib, ih, CommRing.sub_mul, CommRing.one_mul, CommRing.pow_succ]
    unfold CommRing.sub
    rw [CommRing.mul_comm x (CommRing.pow x r),
        CommRing.add_assoc, ← CommRing.add_assoc (CommRing.neg (CommRing.pow x r)) (CommRing.pow x r),
        CommRing.add_left_neg, CommRing.zero_add]

theorem isUnit_one_sub_nil {pi0 t : S} {r : Nat} (hNil : CommRing.pow pi0 r = CommRing.zero) :
    CommRing.IsUnit (CommRing.sub CommRing.one (CommRing.mul pi0 t)) := by
  refine ⟨geomSeries (CommRing.mul pi0 t) r, ?_⟩
  rw [one_sub_mul_geomSeries, CommRing.mul_pow, hNil, CommRing.zero_mul, CommRing.sub_zero]

/-- Formal group fixed-point step `T(z) = w^3 + A w z^2 + B z^3`. -/
def fgStep (A B w z : S) : S :=
  CommRing.add
    (CommRing.add (CommRing.mul (CommRing.mul w w) w)
      (CommRing.mul (CommRing.mul A w) (CommRing.mul z z)))
    (CommRing.mul B (CommRing.mul (CommRing.mul z z) z))

/-- `k`-fold iteration `T^k(0)`. -/
def fgIter (A B w : S) : Nat → S
  | 0 => CommRing.zero
  | k + 1 => fgStep A B w (fgIter A B w k)

theorem fgStep_in_nil {A B pi0 w z : S}
    (hw : ∃ u, w = CommRing.mul pi0 u) (hz : ∃ v, z = CommRing.mul pi0 v) :
    ∃ t, fgStep A B w z = CommRing.mul pi0 t := by
  rcases hw with ⟨u, hu⟩
  rcases hz with ⟨v, hv⟩
  rw [hu, hv]
  unfold fgStep
  refine ⟨CommRing.add
    (CommRing.add (CommRing.mul u (CommRing.mul (CommRing.mul pi0 u) (CommRing.mul pi0 u)))
      (CommRing.mul (CommRing.mul A u) (CommRing.mul (CommRing.mul pi0 v) (CommRing.mul pi0 v))))
    (CommRing.mul B (CommRing.mul v (CommRing.mul (CommRing.mul pi0 v) (CommRing.mul pi0 v)))), ?_⟩
  rw [CommRing.left_distrib, CommRing.left_distrib]
  congr 1
  · congr 1
    · rw [CommRing.mul_assoc (CommRing.mul pi0 u), CommRing.mul_assoc pi0 u,
          CommRing.mul_comm (CommRing.mul pi0 u) (CommRing.mul pi0 u)]
    · rw [← CommRing.mul_assoc A pi0 u, CommRing.mul_comm A pi0,
          CommRing.mul_assoc pi0 A u, CommRing.mul_assoc pi0 (CommRing.mul A u)]
  · rw [CommRing.mul_assoc (CommRing.mul pi0 v) (CommRing.mul pi0 v),
        CommRing.mul_comm B, CommRing.mul_assoc pi0 v,
        CommRing.mul_comm (CommRing.mul pi0 (CommRing.mul v (CommRing.mul (CommRing.mul pi0 v) (CommRing.mul pi0 v)))) B,
        ← CommRing.mul_assoc B pi0, CommRing.mul_comm B pi0, CommRing.mul_assoc pi0 B]

theorem fgIter_in_nil (A B pi0 w : S) (hw : ∃ u, w = CommRing.mul pi0 u) :
    ∀ k : Nat, ∃ v, fgIter A B w k = CommRing.mul pi0 v
  | 0 => ⟨CommRing.zero, (CommRing.mul_zero pi0).symm⟩
  | k + 1 => fgStep_in_nil hw (fgIter_in_nil A B pi0 w hw k)

theorem fgStep_sub_factor (A B w z1 z2 : S) :
    CommRing.sub (fgStep A B w z1) (fgStep A B w z2) =
    CommRing.mul (CommRing.sub z1 z2)
      (CommRing.add
        (CommRing.mul (CommRing.mul A w) (CommRing.add z1 z2))
        (CommRing.mul B (CommRing.add (CommRing.mul z1 z1)
          (CommRing.add (CommRing.mul z1 z2) (CommRing.mul z2 z2))))) := by
  unfold fgStep
  have h1 : CommRing.sub
      (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul w w) w)
        (CommRing.mul (CommRing.mul A w) (CommRing.mul z1 z1)))
        (CommRing.mul B (CommRing.mul (CommRing.mul z1 z1) z1)))
      (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul w w) w)
        (CommRing.mul (CommRing.mul A w) (CommRing.mul z2 z2)))
        (CommRing.mul B (CommRing.mul (CommRing.mul z2 z2) z2))) =
      CommRing.add
        (CommRing.mul (CommRing.mul A w) (CommRing.sub (CommRing.mul z1 z1) (CommRing.mul z2 z2)))
        (CommRing.mul B (CommRing.sub (CommRing.mul (CommRing.mul z1 z1) z1) (CommRing.mul (CommRing.mul z2 z2) z2))) := by
    rw [CommRing.mul_sub, CommRing.mul_sub]
    unfold CommRing.sub
    rw [CommRing.neg_add, CommRing.neg_add]
    let c := CommRing.mul (CommRing.mul w w) w
    let p1 := CommRing.mul (CommRing.mul A w) (CommRing.mul z1 z1)
    let p2 := CommRing.mul B (CommRing.mul (CommRing.mul z1 z1) z1)
    let q1 := CommRing.mul (CommRing.mul A w) (CommRing.mul z2 z2)
    let q2 := CommRing.mul B (CommRing.mul (CommRing.mul z2 z2) z2)
    calc CommRing.add (CommRing.add (CommRing.add c p1) p2)
            (CommRing.add (CommRing.add (CommRing.neg c) (CommRing.neg q1)) (CommRing.neg q2))
        = CommRing.add (CommRing.add (CommRing.add c (CommRing.neg c)) (CommRing.add p1 (CommRing.neg q1)))
            (CommRing.add p2 (CommRing.neg q2)) := by
            rw [CommRing.add_assoc (CommRing.add c p1),
                ← CommRing.add_assoc p2 (CommRing.add (CommRing.neg c) (CommRing.neg q1)),
                CommRing.add_comm p2 (CommRing.add (CommRing.neg c) (CommRing.neg q1)),
                CommRing.add_assoc (CommRing.add (CommRing.neg c) (CommRing.neg q1)) p2,
                ← CommRing.add_assoc (CommRing.add c p1)]
            congr 1
            rw [CommRing.add_assoc c p1, ← CommRing.add_assoc p1 (CommRing.neg c),
                CommRing.add_comm p1 (CommRing.neg c), CommRing.add_assoc (CommRing.neg c) p1,
                ← CommRing.add_assoc c]
      _ = CommRing.add (CommRing.add p1 (CommRing.neg q1)) (CommRing.add p2 (CommRing.neg q2)) := by
            rw [CommRing.add_right_neg, CommRing.zero_add]
  rw [h1, AffineEC.sq_sub_factor z1 z2, AffineEC.cube_sub_factor z1 z2]
  rw [CommRing.mul_comm (CommRing.add z1 z2) (CommRing.sub z1 z2),
      ← CommRing.mul_assoc (CommRing.mul A w), CommRing.mul_comm (CommRing.mul A w) (CommRing.sub z1 z2),
      CommRing.mul_assoc (CommRing.sub z1 z2),
      ← CommRing.mul_assoc B (CommRing.sub z1 z2), CommRing.mul_comm B (CommRing.sub z1 z2),
      CommRing.mul_assoc (CommRing.sub z1 z2), ← CommRing.left_distrib]

theorem fgStep_contraction {A B pi0 w z1 z2 : S} {k : Nat}
    (hw : ∃ u, w = CommRing.mul pi0 u)
    (hz1 : ∃ v1, z1 = CommRing.mul pi0 v1)
    (hz2 : ∃ v2, z2 = CommRing.mul pi0 v2)
    (hDiff : InPowIdeal pi0 k (CommRing.sub z1 z2)) :
    InPowIdeal pi0 (k + 1) (CommRing.sub (fgStep A B w z1) (fgStep A B w z2)) := by
  rw [fgStep_sub_factor]
  apply inPowIdeal_mul_pi0 hDiff
  rcases hw with ⟨u, hu⟩
  rcases hz1 with ⟨v1, hv1⟩
  rcases hz2 with ⟨v2, hv2⟩
  refine ⟨CommRing.add
    (CommRing.mul (CommRing.mul A u) (CommRing.add z1 z2))
    (CommRing.mul B (CommRing.add (CommRing.mul v1 z1)
      (CommRing.add (CommRing.mul v1 z2) (CommRing.mul v2 z2)))), ?_⟩
  rw [CommRing.left_distrib pi0]
  congr 1
  · rw [hu, ← CommRing.mul_assoc A pi0 u, CommRing.mul_comm A pi0,
        CommRing.mul_assoc pi0 A u, CommRing.mul_assoc pi0 (CommRing.mul A u)]
  · rw [← CommRing.mul_assoc pi0 B, CommRing.mul_comm pi0 B, CommRing.mul_assoc B]
    congr 1
    rw [CommRing.left_distrib, CommRing.left_distrib, ← CommRing.mul_assoc, ← CommRing.mul_assoc,
        ← CommRing.mul_assoc, ← hv1, ← hv2]

/-- Theorem 5.3a: `fgIter A B w r` is a fixed point of `z = w^3 + A w z^2 + B z^3`. -/
theorem fgIter_fixed_point (A B pi0 w : S) {r : Nat}
    (hNil : CommRing.pow pi0 r = CommRing.zero)
    (hw : ∃ u, w = CommRing.mul pi0 u) :
    fgStep A B w (fgIter A B w r) = fgIter A B w r := by
  have hInd : ∀ k : Nat, InPowIdeal pi0 k (CommRing.sub (fgIter A B w (k + 1)) (fgIter A B w k)) := by
    intro k
    induction k with
    | zero => exact inPowIdeal_zero pi0 _
    | succ k ih =>
      exact fgStep_contraction hw (fgIter_in_nil A B pi0 w hw (k + 1)) (fgIter_in_nil A B pi0 w hw k) ih
  exact CommRing.sub_eq_zero_iff.mp (inPowIdeal_eq_zero hNil (hInd r))

/-- Theorem 5.3b: `fgIter A B w r` is the UNIQUE fixed point in `π₀ S`. -/
theorem fgIter_unique (A B pi0 w z : S) {r : Nat}
    (hNil : CommRing.pow pi0 r = CommRing.zero)
    (hw : ∃ u, w = CommRing.mul pi0 u)
    (hz : ∃ v, z = CommRing.mul pi0 v)
    (hFix : fgStep A B w z = z) :
    z = fgIter A B w r := by
  have hInd : ∀ k : Nat, InPowIdeal pi0 k (CommRing.sub z (fgIter A B w k)) := by
    intro k
    induction k with
    | zero => exact inPowIdeal_zero pi0 _
    | succ k ih =>
      rw [← hFix]
      exact fgStep_contraction hw hz (fgIter_in_nil A B pi0 w hw k) ih
  exact CommRing.sub_eq_zero_iff.mp (inPowIdeal_eq_zero hNil (hInd r))

/-- The formal group kernel `E_1(S)` of projective points `[w : 1 : z] ∈ E_{A,B}(S)` with `w, z ∈ π₀ S`. -/
def FormalGroupKernel (S : Type) [CommRing S] (A B pi0 : S) : Type :=
  {P : ProjCurve S A B //
    ∃ (w z : S) (_hw : ∃ u, w = CommRing.mul pi0 u) (_hz : ∃ v, z = CommRing.mul pi0 v)
      (hOn : WeierstrassHom A B w CommRing.one z),
      P = Quotient.mk (projCurveSetoid S A B)
        ⟨w, CommRing.one, z,
         ⟨CommRing.zero, CommRing.one, CommRing.zero, by
           rw [CommRing.zero_mul, CommRing.one_mul, CommRing.zero_mul, CommRing.zero_add, CommRing.add_zero]⟩,
         hOn⟩}

/-- Helper: Any projective point `[X : Y : Z] ∈ E_{A,B}(S)` with `X, Z ∈ π₀ S` automatically has `Y ∈ Sˣ`
    (so it lies in `FormalGroupKernel S A B pi0`)! -/
theorem mem_formalGroupKernel_of_nil_XZ {A B pi0 : S} {r : Nat}
    (hNil : CommRing.pow pi0 r = CommRing.zero)
    (t : ProjTriple S A B)
    (hX : ∃ u, t.X = CommRing.mul pi0 u)
    (hZ : ∃ v, t.Z = CommRing.mul pi0 v) :
    ∃ (w z : S) (_hw : ∃ u, w = CommRing.mul pi0 u) (_hz : ∃ v, z = CommRing.mul pi0 v)
      (hOn : WeierstrassHom A B w CommRing.one z),
      Quotient.mk (projCurveSetoid S A B) t =
      Quotient.mk (projCurveSetoid S A B)
        ⟨w, CommRing.one, z,
         ⟨CommRing.zero, CommRing.one, CommRing.zero, by
           rw [CommRing.zero_mul, CommRing.one_mul, CommRing.zero_mul, CommRing.zero_add, CommRing.add_zero]⟩,
         hOn⟩ := by
  rcases t.unimod with ⟨U, V, W, hU⟩
  rcases hX with ⟨uX, huX⟩
  rcases hZ with ⟨uZ, huZ⟩
  -- V * Y = 1 - (U * X + W * Z) = 1 - π₀ * (U * uX + W * uZ), which is a unit!
  have hVY : CommRing.mul V t.Y =
      CommRing.sub CommRing.one (CommRing.mul pi0 (CommRing.add (CommRing.mul U uX) (CommRing.mul W uZ))) := by
    apply CommRing.add_right_cancel (c := CommRing.mul pi0 (CommRing.add (CommRing.mul U uX) (CommRing.mul W uZ)))
    rw [CommRing.sub_add_cancel, CommRing.left_distrib, ← CommRing.mul_assoc, ← CommRing.mul_assoc,
        CommRing.mul_comm pi0 U, CommRing.mul_assoc U pi0 uX, ← huX,
        CommRing.mul_comm pi0 W, CommRing.mul_assoc W pi0 uZ, ← huZ]
    rw [← CommRing.add_assoc, CommRing.add_comm (CommRing.mul V t.Y) (CommRing.mul U t.X)]
    exact hU
  have hUnitVY : CommRing.IsUnit (CommRing.mul V t.Y) := by
    rw [hVY]; exact isUnit_one_sub_nil hNil
  have hUnitY : CommRing.IsUnit t.Y := by
    rw [CommRing.mul_comm] at hUnitVY
    exact CommRing.isUnit_of_mul_left hUnitVY
  rcases hUnitY with ⟨yInv, hyInv⟩
  let uY : CommRing.RingUnit S := ⟨t.Y, yInv, hyInv⟩
  let w := CommRing.mul yInv t.X
  let z := CommRing.mul yInv t.Z
  have hw : ∃ u, w = CommRing.mul pi0 u := ⟨CommRing.mul yInv uX, by
    dsimp [w]; rw [huX, ← CommRing.mul_assoc, CommRing.mul_comm yInv pi0, CommRing.mul_assoc]⟩
  have hz : ∃ v, z = CommRing.mul pi0 v := ⟨CommRing.mul yInv uZ, by
    dsimp [z]; rw [huZ, ← CommRing.mul_assoc, CommRing.mul_comm yInv pi0, CommRing.mul_assoc]⟩
  have hOn : WeierstrassHom A B w CommRing.one z := by
    unfold WeierstrassHom
    have hon := congrArg (CommRing.mul (CommRing.pow yInv 3)) t.onCurve
    have hL : CommRing.mul (CommRing.pow yInv 3) (CommRing.mul (CommRing.mul t.Y t.Y) t.Z) =
        CommRing.mul (CommRing.mul CommRing.one CommRing.one) z := by
      simp only [CommRing.pow, CommRing.one_mul, z]
      have hyInv' : CommRing.mul yInv t.Y = CommRing.one := by rw [CommRing.mul_comm]; exact hyInv
      calc CommRing.mul (CommRing.mul (CommRing.mul yInv yInv) yInv) (CommRing.mul (CommRing.mul t.Y t.Y) t.Z)
          = CommRing.mul (CommRing.mul (CommRing.mul yInv t.Y) (CommRing.mul yInv t.Y)) (CommRing.mul yInv t.Z) := by
              rw [CommRing.mul_assoc (CommRing.mul yInv yInv),
                  ← CommRing.mul_assoc yInv (CommRing.mul t.Y t.Y) t.Z,
                  CommRing.mul_comm yInv (CommRing.mul t.Y t.Y),
                  CommRing.mul_assoc (CommRing.mul t.Y t.Y) yInv t.Z,
                  ← CommRing.mul_assoc]
              congr 1
              rw [CommRing.mul_assoc, ← CommRing.mul_assoc yInv t.Y t.Y,
                  CommRing.mul_comm yInv t.Y, CommRing.mul_assoc t.Y yInv t.Y,
                  ← CommRing.mul_assoc, CommRing.mul_comm yInv t.Y, CommRing.mul_comm t.Y yInv]
        _ = CommRing.mul yInv t.Z := by rw [hyInv', CommRing.one_mul, CommRing.one_mul]
    have hR : CommRing.mul (CommRing.pow yInv 3)
        (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul t.X t.X) t.X)
          (CommRing.mul (CommRing.mul A t.X) (CommRing.mul t.Z t.Z)))
          (CommRing.mul B (CommRing.mul (CommRing.mul t.Z t.Z) t.Z))) =
        CommRing.add (CommRing.add (CommRing.mul (CommRing.mul w w) w)
          (CommRing.mul (CommRing.mul A w) (CommRing.mul z z)))
          (CommRing.mul B (CommRing.mul (CommRing.mul z z) z)) := by
      rw [CommRing.left_distrib, CommRing.left_distrib]
      simp only [CommRing.pow, CommRing.one_mul, w, z]
      congr 1
      · congr 1
        · rw [CommRing.mul_assoc (CommRing.mul yInv yInv),
              ← CommRing.mul_assoc yInv (CommRing.mul t.X t.X) t.X,
              CommRing.mul_comm yInv (CommRing.mul t.X t.X),
              CommRing.mul_assoc (CommRing.mul t.X t.X) yInv t.X, ← CommRing.mul_assoc]
          congr 1
          rw [CommRing.mul_assoc, ← CommRing.mul_assoc yInv t.X t.X,
              CommRing.mul_comm yInv t.X, CommRing.mul_assoc t.X yInv t.X,
              ← CommRing.mul_assoc, CommRing.mul_comm yInv t.X, CommRing.mul_comm t.X yInv]
        · rw [CommRing.mul_assoc (CommRing.mul yInv yInv),
              ← CommRing.mul_assoc yInv (CommRing.mul A t.X),
              CommRing.mul_comm (CommRing.mul yInv (CommRing.mul A t.X)) (CommRing.mul t.Z t.Z),
              ← CommRing.mul_assoc]
          have hZZ : CommRing.mul (CommRing.mul yInv yInv) (CommRing.mul t.Z t.Z) =
              CommRing.mul (CommRing.mul yInv t.Z) (CommRing.mul yInv t.Z) := by
            rw [CommRing.mul_assoc, ← CommRing.mul_assoc yInv t.Z t.Z,
                CommRing.mul_comm yInv t.Z, CommRing.mul_assoc t.Z yInv t.Z,
                ← CommRing.mul_assoc, CommRing.mul_comm yInv t.Z, CommRing.mul_comm t.Z yInv]
          rw [hZZ, CommRing.mul_comm (CommRing.mul (CommRing.mul yInv t.Z) (CommRing.mul yInv t.Z))]
          congr 1
          rw [← CommRing.mul_assoc, CommRing.mul_comm yInv A, CommRing.mul_assoc]
      · rw [CommRing.mul_comm B, ← CommRing.mul_assoc, CommRing.mul_comm _ B]
        congr 1
        rw [CommRing.mul_assoc (CommRing.mul yInv yInv),
            ← CommRing.mul_assoc yInv (CommRing.mul t.Z t.Z) t.Z,
            CommRing.mul_comm yInv (CommRing.mul t.Z t.Z),
            CommRing.mul_assoc (CommRing.mul t.Z t.Z) yInv t.Z, ← CommRing.mul_assoc]
        congr 1
        rw [CommRing.mul_assoc, ← CommRing.mul_assoc yInv t.Z t.Z,
            CommRing.mul_comm yInv t.Z, CommRing.mul_assoc t.Z yInv t.Z,
            ← CommRing.mul_assoc, CommRing.mul_comm yInv t.Z, CommRing.mul_comm t.Z yInv]
    rw [← hL, ← hR]; exact hon
  refine ⟨w, z, hw, hz, hOn, ?_⟩
  apply Quotient.sound
  refine ⟨uY.invUnit, rfl, ?_, rfl⟩
  dsimp [CommRing.RingUnit.invUnit, uY]
  rw [CommRing.mul_comm]; exact hyInv.symm

/-- Theorem 5.4: Exact Constructive Bijection `π₀ S ≃ FormalGroupKernel S A B π₀`. -/
noncomputable def formalGroupKernelEquiv (A B pi0 : S) {r : Nat}
    (hNil : CommRing.pow pi0 r = CommRing.zero) :
    Equiv (NilIdeal S pi0) (FormalGroupKernel S A B pi0) where
  toFun := fun ⟨w, hw⟩ =>
    let z := fgIter A B w r
    have hz := fgIter_in_nil A B pi0 w hw r
    have hOn : WeierstrassHom A B w CommRing.one z := by
      unfold WeierstrassHom
      rw [CommRing.one_mul, CommRing.one_mul]
      exact (fgIter_fixed_point A B pi0 w hNil hw).symm
    ⟨Quotient.mk (projCurveSetoid S A B)
      ⟨w, CommRing.one, z,
       ⟨CommRing.zero, CommRing.one, CommRing.zero, by
         rw [CommRing.zero_mul, CommRing.one_mul, CommRing.zero_mul, CommRing.zero_add, CommRing.add_zero]⟩,
       hOn⟩,
     ⟨w, z, hw, hz, hOn, rfl⟩⟩
  invFun := fun ⟨_, hP⟩ =>
    ⟨Classical.choose hP, Classical.choose (Classical.choose_spec (Classical.choose_spec hP))⟩
  left_inv := fun ⟨w, hw⟩ => by
    apply Subtype.ext
    dsimp only
    have hOnW : WeierstrassHom A B w CommRing.one (fgIter A B w r) := by
      unfold WeierstrassHom; rw [CommRing.one_mul, CommRing.one_mul]
      exact (fgIter_fixed_point A B pi0 w hNil hw).symm
    let hWitness : ∃ (w' z' : S) (_hw' : ∃ u, w' = CommRing.mul pi0 u) (_hz' : ∃ v, z' = CommRing.mul pi0 v)
        (hOn' : WeierstrassHom A B w' CommRing.one z'),
        Quotient.mk (projCurveSetoid S A B)
          ⟨w, CommRing.one, fgIter A B w r,
           ⟨CommRing.zero, CommRing.one, CommRing.zero, by
             rw [CommRing.zero_mul, CommRing.one_mul, CommRing.zero_mul, CommRing.zero_add, CommRing.add_zero]⟩,
           hOnW⟩ =
        Quotient.mk (projCurveSetoid S A B)
          ⟨w', CommRing.one, z',
           ⟨CommRing.zero, CommRing.one, CommRing.zero, by
             rw [CommRing.zero_mul, CommRing.one_mul, CommRing.zero_mul, CommRing.zero_add, CommRing.add_zero]⟩,
           hOn'⟩ :=
      ⟨w, fgIter A B w r, hw, fgIter_in_nil A B pi0 w hw r, hOnW, rfl⟩
    have hEq := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hWitness))))
    rcases Quotient.exact hEq with ⟨u, hx, hy, _⟩
    dsimp at hx hy
    rw [CommRing.mul_one] at hy
    exact hx.trans (by rw [← hy, CommRing.one_mul])
  right_inv := fun ⟨P, hP⟩ => by
    apply Subtype.ext
    dsimp only
    let w' := Classical.choose hP
    let h1 := Classical.choose_spec hP
    let z' := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let hw' := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let hz' := Classical.choose h3
    let h4 := Classical.choose_spec h3
    let hOn' := Classical.choose h4
    have hPEq : P = Quotient.mk (projCurveSetoid S A B)
        ⟨w', CommRing.one, z',
         ⟨CommRing.zero, CommRing.one, CommRing.zero, by
           rw [CommRing.zero_mul, CommRing.one_mul, CommRing.zero_mul, CommRing.zero_add, CommRing.add_zero]⟩,
         hOn'⟩ := Classical.choose_spec h4
    have hFix : fgStep A B w' z' = z' := by
      have hOnEq : CommRing.mul (CommRing.mul CommRing.one CommRing.one) z' = fgStep A B w' z' := hOn'
      rw [CommRing.one_mul, CommRing.one_mul] at hOnEq
      exact hOnEq.symm
    have hzEq : z' = fgIter A B w' r := fgIter_unique A B pi0 w' z' hNil hw' hz' hFix
    refine Eq.trans ?_ hPEq.symm
    apply Quotient.sound
    refine ⟨CommRing.RingUnit.oneUnit, (CommRing.one_mul _).symm, (CommRing.one_mul _).symm, ?_⟩
    dsimp [CommRing.RingUnit.oneUnit]
    rw [CommRing.one_mul]; exact hzEq

/-- Theorem 5.5: Hensel-Newton Lifting for Non-2-Torsion Points (`y^2 = c`, `2 y_0 ∈ Sˣ`). -/
def newtonSqStep (d c y : S) : S :=
  CommRing.sub y (CommRing.mul d (CommRing.sub (CommRing.mul y y) c))

def newtonSqIter (d c y0 : S) : Nat → S
  | 0 => y0
  | k + 1 => newtonSqStep d c (newtonSqIter d c y0 k)

theorem newtonSqStep_sub (d c y1 y2 : S) :
    CommRing.sub (newtonSqStep d c y1) (newtonSqStep d c y2) =
    CommRing.mul (CommRing.sub y1 y2)
      (CommRing.sub CommRing.one (CommRing.mul d (CommRing.add y1 y2))) := by
  symm
  rw [CommRing.mul_sub, CommRing.mul_one, ← CommRing.mul_assoc,
      CommRing.mul_comm (CommRing.sub y1 y2) d, CommRing.mul_assoc d,
      CommRing.mul_comm (CommRing.sub y1 y2) (CommRing.add y1 y2), ← AffineEC.sq_sub_factor y1 y2]
  have hSubDiff : CommRing.sub (CommRing.sub (CommRing.mul y1 y1) c) (CommRing.sub (CommRing.mul y2 y2) c) =
      CommRing.sub (CommRing.mul y1 y1) (CommRing.mul y2 y2) := by
    unfold CommRing.sub
    rw [CommRing.neg_add, CommRing.neg_neg, CommRing.add_assoc,
        ← CommRing.add_assoc (CommRing.neg c) (CommRing.neg (CommRing.mul y2 y2)),
        CommRing.add_comm (CommRing.neg c) (CommRing.neg (CommRing.mul y2 y2)),
        CommRing.add_assoc (CommRing.neg (CommRing.mul y2 y2)) (CommRing.neg c) c,
        CommRing.add_left_neg, CommRing.add_zero]
  rw [← hSubDiff, CommRing.mul_sub]
  unfold newtonSqStep CommRing.sub
  rw [CommRing.neg_add, CommRing.neg_add, CommRing.neg_neg]
  rw [CommRing.add_assoc y1 (CommRing.neg y2),
      ← CommRing.add_assoc (CommRing.neg y2) (CommRing.neg (CommRing.mul d _)),
      CommRing.add_comm (CommRing.neg y2) (CommRing.neg (CommRing.mul d _)),
      CommRing.add_assoc (CommRing.neg (CommRing.mul d _)) (CommRing.neg y2),
      ← CommRing.add_assoc y1]

theorem hensel_newton_non2torsion {pi0 d c y0 : S} {r : Nat}
    (hNil : CommRing.pow pi0 r = CommRing.zero)
    (hd : CommRing.mul d (CommRing.add y0 y0) = CommRing.one)
    (hMod : ∃ t, CommRing.sub (CommRing.mul y0 y0) c = CommRing.mul pi0 t) :
    let yStar := newtonSqIter d c y0 r
    (∃ t, CommRing.sub yStar y0 = CommRing.mul pi0 t) ∧
    CommRing.mul yStar yStar = c ∧
    ∀ y : S, (∃ t, CommRing.sub y y0 = CommRing.mul pi0 t) → CommRing.mul y y = c → y = yStar := by
  have hStepNil : ∀ y, (∃ t, CommRing.sub y y0 = CommRing.mul pi0 t) →
      ∃ t, CommRing.sub (newtonSqStep d c y) y0 = CommRing.mul pi0 t := by
    intro y ⟨ty, hty⟩
    have hyEq : y = CommRing.add y0 (CommRing.mul pi0 ty) := by
      rw [← hty, CommRing.add_comm, CommRing.sub_add_cancel]
    rcases hMod with ⟨tc, htc⟩
    have hSqMod : ∃ s, CommRing.sub (CommRing.mul y y) c = CommRing.mul pi0 s := by
      have hDiff : CommRing.sub (CommRing.mul y y) c =
          CommRing.add (CommRing.sub (CommRing.mul y y) (CommRing.mul y0 y0))
            (CommRing.sub (CommRing.mul y0 y0) c) := by
        unfold CommRing.sub
        rw [CommRing.add_assoc, ← CommRing.add_assoc (CommRing.neg (CommRing.mul y0 y0)) (CommRing.mul y0 y0),
            CommRing.add_left_neg, CommRing.zero_add]
      rw [hDiff, AffineEC.sq_sub_factor y y0, hty, htc]
      refine ⟨CommRing.add (CommRing.mul (CommRing.add y y0) ty) tc, ?_⟩
      rw [CommRing.left_distrib, ← CommRing.mul_assoc (CommRing.add y y0) pi0 ty,
          CommRing.mul_comm (CommRing.add y y0) pi0, CommRing.mul_assoc]
    rcases hSqMod with ⟨s, hs⟩
    refine ⟨CommRing.sub ty (CommRing.mul d s), ?_⟩
    unfold newtonSqStep
    rw [hs, CommRing.mul_sub, ← CommRing.mul_assoc d pi0 s, CommRing.mul_comm d pi0, CommRing.mul_assoc pi0 d s]
    rw [← hty]
    unfold CommRing.sub
    rw [CommRing.add_assoc y, CommRing.add_comm (CommRing.neg (CommRing.mul pi0 (CommRing.mul d s))) (CommRing.neg y0),
        ← CommRing.add_assoc y]
  have hIterNil : ∀ k, ∃ t, CommRing.sub (newtonSqIter d c y0 k) y0 = CommRing.mul pi0 t := by
    intro k
    induction k with
    | zero => exact ⟨CommRing.zero, by rw [newtonSqIter, CommRing.sub_self, CommRing.mul_zero]⟩
    | succ k ih => exact hStepNil _ ih
  have hContr : ∀ {y1 y2 : S} {k : Nat},
      (∃ t1, CommRing.sub y1 y0 = CommRing.mul pi0 t1) →
      (∃ t2, CommRing.sub y2 y0 = CommRing.mul pi0 t2) →
      InPowIdeal pi0 k (CommRing.sub y1 y2) →
      InPowIdeal pi0 (k + 1) (CommRing.sub (newtonSqStep d c y1) (newtonSqStep d c y2)) := by
    intro y1 y2 k ⟨t1, ht1⟩ ⟨t2, ht2⟩ hDiff
    rw [newtonSqStep_sub]
    apply inPowIdeal_mul_pi0 hDiff
    have hy1 : y1 = CommRing.add y0 (CommRing.mul pi0 t1) := by rw [← ht1, CommRing.add_comm, CommRing.sub_add_cancel]
    have hy2 : y2 = CommRing.add y0 (CommRing.mul pi0 t2) := by rw [← ht2, CommRing.add_comm, CommRing.sub_add_cancel]
    refine ⟨CommRing.neg (CommRing.mul d (CommRing.add t1 t2)), ?_⟩
    rw [hy1, hy2]
    have hSum : CommRing.add (CommRing.add y0 (CommRing.mul pi0 t1)) (CommRing.add y0 (CommRing.mul pi0 t2)) =
        CommRing.add (CommRing.add y0 y0) (CommRing.mul pi0 (CommRing.add t1 t2)) := by
      rw [CommRing.left_distrib, CommRing.add_assoc y0,
          ← CommRing.add_assoc (CommRing.mul pi0 t1) y0,
          CommRing.add_comm (CommRing.mul pi0 t1) y0,
          CommRing.add_assoc y0 (CommRing.mul pi0 t1), ← CommRing.add_assoc y0]
    rw [hSum, CommRing.left_distrib, hd]
    unfold CommRing.sub
    rw [CommRing.neg_add, ← CommRing.add_assoc, CommRing.add_right_neg, CommRing.zero_add,
        CommRing.mul_neg, ← CommRing.mul_assoc d pi0, CommRing.mul_comm d pi0, CommRing.mul_assoc]
  have hFix : newtonSqStep d c (newtonSqIter d c y0 r) = newtonSqIter d c y0 r := by
    have hInd : ∀ k, InPowIdeal pi0 k (CommRing.sub (newtonSqIter d c y0 (k + 1)) (newtonSqIter d c y0 k)) := by
      intro k
      induction k with
      | zero => exact inPowIdeal_zero pi0 _
      | succ k ih => exact hContr (hIterNil (k + 1)) (hIterNil k) ih
    exact CommRing.sub_eq_zero_iff.mp (inPowIdeal_eq_zero hNil (hInd r))
  have hSq : CommRing.mul (newtonSqIter d c y0 r) (newtonSqIter d c y0 r) = c := by
    have h0 : CommRing.mul d (CommRing.sub (CommRing.mul (newtonSqIter d c y0 r) (newtonSqIter d c y0 r)) c) = CommRing.zero := by
      have h1 := congrArg (fun x => CommRing.sub (newtonSqIter d c y0 r) x) hFix
      unfold newtonSqStep at h1
      rw [CommRing.sub_self] at h1
      unfold CommRing.sub at h1
      rw [CommRing.neg_add, CommRing.neg_neg, ← CommRing.add_assoc, CommRing.add_right_neg, CommRing.zero_add] at h1
      exact h1
    have h2 := congrArg (CommRing.mul (CommRing.add y0 y0)) h0
    rw [← CommRing.mul_assoc, CommRing.mul_comm (CommRing.add y0 y0) d, hd, CommRing.one_mul, CommRing.mul_zero] at h2
    exact CommRing.sub_eq_zero_iff.mp h2
  refine ⟨hIterNil r, hSq, ?_⟩
  intro y hy hysq
  have hyFix : newtonSqStep d c y = y := by
    unfold newtonSqStep; rw [hysq, CommRing.sub_self, CommRing.mul_zero, CommRing.sub_zero]
  have hInd : ∀ k, InPowIdeal pi0 k (CommRing.sub y (newtonSqIter d c y0 k)) := by
    intro k
    induction k with
    | zero => exact inPowIdeal_zero pi0 _
    | succ k ih => rw [← hyFix]; exact hContr hy (hIterNil k) ih
  exact CommRing.sub_eq_zero_iff.mp (inPowIdeal_eq_zero hNil (hInd r))

/-- Theorem 5.6: Universal Weierstrass Bezout Identity:
    `(3 x^2 + A)(6 A x^2 - 9 B x + 4 A^2) + (x^3 + A x + B)(-18 A x + 27 B) = 4 A^3 + 27 B^2`.
    Proves that at every 2-torsion point (`x^3 + A x + B = 0`) on a nonsingular curve (`4 A^3 + 27 B^2 ∈ Sˣ`),
    the derivative `3 x^2 + A` is automatically a unit in `S`! -/
theorem weierstrass_bezout_identity (A B x : S) :
    CommRing.add
      (CommRing.mul
        (CommRing.add (CommRing.mul (CommRing.natCast 3) (CommRing.mul x x)) A)
        (CommRing.add
          (CommRing.sub (CommRing.mul (CommRing.mul (CommRing.natCast 6) A) (CommRing.mul x x))
            (CommRing.mul (CommRing.mul (CommRing.natCast 9) B) x))
          (CommRing.mul (CommRing.natCast 4) (CommRing.mul A A))))
      (CommRing.mul
        (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x x) x) (CommRing.mul A x)) B)
        (CommRing.sub (CommRing.mul (CommRing.natCast 27) B)
          (CommRing.mul (CommRing.mul (CommRing.natCast 18) A) x))) =
    weierstrassDiscCore A B := by
  -- Expand both products into monomials in `x` (`x^4, x^3, x^2, x^1, x^0`) and cancel each degree!
  let x2 := CommRing.mul x x
  let x3 := CommRing.mul x2 x
  let x4 := CommRing.mul x2 x2
  let t4 := CommRing.mul (CommRing.mul (CommRing.natCast 18) A) x4
  let t3 := CommRing.mul (CommRing.mul (CommRing.natCast 27) B) x3
  let t2a := CommRing.mul (CommRing.mul (CommRing.natCast 12) (CommRing.mul A A)) x2
  let t2b := CommRing.mul (CommRing.mul (CommRing.natCast 6) (CommRing.mul A A)) x2
  let t2c := CommRing.mul (CommRing.mul (CommRing.natCast 18) (CommRing.mul A A)) x2
  let t1a := CommRing.mul (CommRing.mul (CommRing.natCast 9) (CommRing.mul A B)) x
  let t1b := CommRing.mul (CommRing.mul (CommRing.natCast 27) (CommRing.mul A B)) x
  let t1c := CommRing.mul (CommRing.mul (CommRing.natCast 18) (CommRing.mul A B)) x
  let cA := CommRing.mul (CommRing.natCast 4) (CommRing.pow A 3)
  let cB := CommRing.mul (CommRing.natCast 27) (CommRing.pow B 2)
  have h12_6 : CommRing.add t2a t2b = t2c := by
    dsimp [t2a, t2b, t2c]
    rw [← CommRing.right_distrib, ← CommRing.right_distrib, ← CommRing.natCast_add]
  have h18_9 : CommRing.add t1a t1c = t1b := by
    dsimp [t1a, t1c, t1b]
    rw [← CommRing.right_distrib, ← CommRing.right_distrib, ← CommRing.natCast_add]
  -- Term 1: `(3 x^2 + A)(6 A x^2 - 9 B x + 4 A^2) = 18 A x^4 - 27 B x^3 + 12 A^2 x^2 + 6 A^2 x^2 - 9 A B x + 4 A^3`
  have hP1 :
      CommRing.mul
        (CommRing.add (CommRing.mul (CommRing.natCast 3) x2) A)
        (CommRing.add
          (CommRing.sub (CommRing.mul (CommRing.mul (CommRing.natCast 6) A) x2)
            (CommRing.mul (CommRing.mul (CommRing.natCast 9) B) x))
          (CommRing.mul (CommRing.natCast 4) (CommRing.mul A A))) =
      CommRing.add
        (CommRing.add (CommRing.sub t4 t3) (CommRing.add t2a t2b))
        (CommRing.sub cA t1a) := by
    rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib,
        CommRing.mul_sub, CommRing.mul_sub]
    have e1 : CommRing.mul (CommRing.mul (CommRing.natCast 3) x2)
                (CommRing.mul (CommRing.mul (CommRing.natCast 6) A) x2) = t4 := by
      dsimp [t4, x4]
      rw [CommRing.mul_assoc (CommRing.natCast 3), ← CommRing.mul_assoc x2 (CommRing.mul (CommRing.natCast 6) A),
          CommRing.mul_comm x2 (CommRing.mul (CommRing.natCast 6) A),
          CommRing.mul_assoc (CommRing.mul (CommRing.natCast 6) A), ← CommRing.mul_assoc (CommRing.natCast 3),
          ← CommRing.mul_assoc (CommRing.natCast 3), ← CommRing.natCast_mul]
    have e2 : CommRing.mul (CommRing.mul (CommRing.natCast 3) x2)
                (CommRing.mul (CommRing.mul (CommRing.natCast 9) B) x) = t3 := by
      dsimp [t3, x3]
      rw [CommRing.mul_assoc (CommRing.natCast 3), ← CommRing.mul_assoc x2 (CommRing.mul (CommRing.natCast 9) B),
          CommRing.mul_comm x2 (CommRing.mul (CommRing.natCast 9) B),
          CommRing.mul_assoc (CommRing.mul (CommRing.natCast 9) B), ← CommRing.mul_assoc (CommRing.natCast 3),
          ← CommRing.mul_assoc (CommRing.natCast 3), ← CommRing.natCast_mul]
    have e3 : CommRing.mul (CommRing.mul (CommRing.natCast 3) x2)
                (CommRing.mul (CommRing.natCast 4) (CommRing.mul A A)) = t2a := by
      dsimp [t2a]
      rw [CommRing.mul_comm (CommRing.natCast 3) x2, CommRing.mul_assoc x2,
          ← CommRing.mul_assoc (CommRing.natCast 3), ← CommRing.natCast_mul, CommRing.mul_comm x2]
    have e4 : CommRing.mul A (CommRing.mul (CommRing.mul (CommRing.natCast 6) A) x2) = t2b := by
      dsimp [t2b]
      rw [← CommRing.mul_assoc A (CommRing.mul (CommRing.natCast 6) A) x2,
          ← CommRing.mul_assoc A (CommRing.natCast 6) A,
          CommRing.mul_comm A (CommRing.natCast 6), CommRing.mul_assoc (CommRing.natCast 6) A A]
    have e5 : CommRing.mul A (CommRing.mul (CommRing.mul (CommRing.natCast 9) B) x) = t1a := by
      dsimp [t1a]
      rw [← CommRing.mul_assoc A (CommRing.mul (CommRing.natCast 9) B) x,
          ← CommRing.mul_assoc A (CommRing.natCast 9) B,
          CommRing.mul_comm A (CommRing.natCast 9), CommRing.mul_assoc (CommRing.natCast 9) A B]
    have e6 : CommRing.mul A (CommRing.mul (CommRing.natCast 4) (CommRing.mul A A)) = cA := by
      dsimp [cA]
      simp only [CommRing.pow, CommRing.one_mul]
      rw [← CommRing.mul_assoc, CommRing.mul_comm A (CommRing.natCast 4), CommRing.mul_assoc, ← CommRing.mul_assoc A A A]
    rw [e1, e2, e3, e4, e5, e6]
    unfold CommRing.sub
    rw [CommRing.add_assoc (CommRing.add t4 (CommRing.neg t3)),
        CommRing.add_assoc t2b (CommRing.neg t1a) cA, CommRing.add_comm (CommRing.neg t1a) cA,
        ← CommRing.add_assoc t2a t2b, ← CommRing.add_assoc (CommRing.add t4 (CommRing.neg t3))]
  -- Term 2: `(x^3 + A x + B)(27 B - 18 A x) = 27 B x^3 - 18 A x^4 + 27 A B x - 18 A^2 x^2 + 27 B^2 - 18 A B x`
  have hP2 :
      CommRing.mul
        (CommRing.add (CommRing.add x3 (CommRing.mul A x)) B)
        (CommRing.sub (CommRing.mul (CommRing.natCast 27) B)
          (CommRing.mul (CommRing.mul (CommRing.natCast 18) A) x)) =
      CommRing.add
        (CommRing.add (CommRing.sub t3 t4) (CommRing.neg t2c))
        (CommRing.add cB (CommRing.sub t1b t1c)) := by
    rw [CommRing.right_distrib, CommRing.right_distrib,
        CommRing.mul_sub, CommRing.mul_sub, CommRing.mul_sub]
    have f1 : CommRing.mul x3 (CommRing.mul (CommRing.natCast 27) B) = t3 := CommRing.mul_comm _ _
    have f2 : CommRing.mul x3 (CommRing.mul (CommRing.mul (CommRing.natCast 18) A) x) = t4 := by
      dsimp [t4, x4, x3, x2]
      rw [CommRing.mul_comm (CommRing.mul (CommRing.mul x x) x), CommRing.mul_assoc,
          CommRing.mul_comm x (CommRing.mul (CommRing.mul x x) x), CommRing.mul_assoc (CommRing.mul x x)]
    have f3 : CommRing.mul (CommRing.mul A x) (CommRing.mul (CommRing.natCast 27) B) = t1b := by
      dsimp [t1b]
      rw [CommRing.mul_comm A x, CommRing.mul_assoc x, CommRing.mul_comm x,
          ← CommRing.mul_assoc A (CommRing.natCast 27) B, CommRing.mul_comm A (CommRing.natCast 27),
          CommRing.mul_assoc (CommRing.natCast 27) A B]
    have f4 : CommRing.mul (CommRing.mul A x) (CommRing.mul (CommRing.mul (CommRing.natCast 18) A) x) = t2c := by
      dsimp [t2c, x2]
      rw [CommRing.mul_comm A x, CommRing.mul_assoc x, ← CommRing.mul_assoc A,
          ← CommRing.mul_assoc A, CommRing.mul_comm A (CommRing.natCast 18),
          CommRing.mul_assoc (CommRing.natCast 18) A A, CommRing.mul_comm x, CommRing.mul_assoc]
    have f5 : CommRing.mul B (CommRing.mul (CommRing.natCast 27) B) = cB := by
      dsimp [cB]
      simp only [CommRing.pow, CommRing.one_mul]
      rw [← CommRing.mul_assoc, CommRing.mul_comm B (CommRing.natCast 27), CommRing.mul_assoc]
    have f6 : CommRing.mul B (CommRing.mul (CommRing.mul (CommRing.natCast 18) A) x) = t1c := by
      dsimp [t1c]
      rw [← CommRing.mul_assoc, ← CommRing.mul_assoc, CommRing.mul_comm B (CommRing.natCast 18),
          CommRing.mul_assoc (CommRing.natCast 18), CommRing.mul_comm B A]
    rw [f1, f2, f3, f4, f5, f6]
    unfold CommRing.sub
    rw [CommRing.add_assoc (CommRing.add t3 (CommRing.neg t4)),
        CommRing.add_comm t1b (CommRing.neg t2c),
        CommRing.add_assoc (CommRing.neg t2c) t1b (CommRing.add cB (CommRing.neg t1c)),
        ← CommRing.add_assoc (CommRing.add t3 (CommRing.neg t4)) (CommRing.neg t2c)]
    congr 1
    rw [← CommRing.add_assoc t1b cB (CommRing.neg t1c), CommRing.add_comm t1b cB, CommRing.add_assoc cB t1b]
  -- Add Term 1 + Term 2: everything cancels except `cA + cB = weierstrassDiscCore A B`!
  change CommRing.add _ _ = CommRing.add cA cB
  rw [hP1, hP2, h12_6]
  have hSubT1 : CommRing.sub t1b t1c = t1a := by
    rw [← h18_9, CommRing.add_sub_cancel]
  rw [hSubT1]
  have hNeg43 : CommRing.add (CommRing.sub t4 t3) (CommRing.sub t3 t4) = CommRing.zero := by
    rw [← CommRing.neg_sub t4 t3, CommRing.add_right_neg]
  have hCancel1 : CommRing.add (CommRing.add (CommRing.sub t4 t3) t2c)
                    (CommRing.add (CommRing.sub t3 t4) (CommRing.neg t2c)) = CommRing.zero := by
    rw [CommRing.add_assoc (CommRing.sub t4 t3) t2c,
        ← CommRing.add_assoc t2c (CommRing.sub t3 t4),
        CommRing.add_comm t2c (CommRing.sub t3 t4),
        CommRing.add_assoc (CommRing.sub t3 t4) t2c (CommRing.neg t2c),
        CommRing.add_right_neg, CommRing.add_zero, hNeg43]
  have hCancel2 : CommRing.add (CommRing.sub cA t1a) (CommRing.add cB t1a) = CommRing.add cA cB := by
    unfold CommRing.sub
    rw [CommRing.add_assoc cA (CommRing.neg t1a),
        CommRing.add_comm cB t1a, ← CommRing.add_assoc (CommRing.neg t1a) t1a cB,
        CommRing.add_left_neg, CommRing.zero_add]
  calc CommRing.add
          (CommRing.add (CommRing.add (CommRing.sub t4 t3) t2c) (CommRing.sub cA t1a))
          (CommRing.add (CommRing.add (CommRing.sub t3 t4) (CommRing.neg t2c)) (CommRing.add cB t1a))
      = CommRing.add
          (CommRing.add (CommRing.add (CommRing.sub t4 t3) t2c) (CommRing.add (CommRing.sub t3 t4) (CommRing.neg t2c)))
          (CommRing.add (CommRing.sub cA t1a) (CommRing.add cB t1a)) := by
          rw [CommRing.add_assoc (CommRing.add (CommRing.sub t4 t3) t2c),
              ← CommRing.add_assoc (CommRing.sub cA t1a) (CommRing.add (CommRing.sub t3 t4) (CommRing.neg t2c)),
              CommRing.add_comm (CommRing.sub cA t1a) (CommRing.add (CommRing.sub t3 t4) (CommRing.neg t2c)),
              CommRing.add_assoc (CommRing.add (CommRing.sub t3 t4) (CommRing.neg t2c)) (CommRing.sub cA t1a),
              ← CommRing.add_assoc (CommRing.add (CommRing.sub t4 t3) t2c)]
    _ = CommRing.add cA cB := by rw [hCancel1, hCancel2, CommRing.zero_add]

/-- Corollary 5.6: At any root `x0` of `x^3 + A x + B = 0` on a nonsingular curve (`Δ(A, B) ∈ Sˣ`),
    the derivative `3 x0^2 + A` is a unit in `S`. -/
theorem deriv_isUnit_at_two_torsion {A B x0 : S}
    (hNonSing : IsNonsingular A B)
    (hRoot : CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x0 x0) x0) (CommRing.mul A x0)) B = CommRing.zero) :
    CommRing.IsUnit (CommRing.add (CommRing.mul (CommRing.natCast 3) (CommRing.mul x0 x0)) A) := by
  have hCoreUnit : CommRing.IsUnit (weierstrassDiscCore A B) := by
    unfold IsNonsingular weierstrassDisc at hNonSing
    have h1 := CommRing.isUnit_neg hNonSing
    rw [CommRing.neg_neg, CommRing.mul_comm] at h1
    exact CommRing.isUnit_of_mul_left h1
  have hBez := weierstrass_bezout_identity A B x0
  rw [hRoot, CommRing.zero_mul, CommRing.add_zero] at hBez
  rw [← hBez] at hCoreUnit
  exact CommRing.isUnit_of_mul_left hCoreUnit

/-- Theorem 5.7: Hensel-Newton Lifting for 2-Torsion Points (`x^3 + A x + B = y^2`, `3 x_0^2 + A ∈ Sˣ`). -/
def newtonCubStep (A B d y x : S) : S :=
  CommRing.sub x (CommRing.mul d
    (CommRing.sub
      (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x x) x) (CommRing.mul A x)) B)
      (CommRing.mul y y)))

def newtonCubIter (A B d y x0 : S) : Nat → S
  | 0 => x0
  | k + 1 => newtonCubStep A B d y (newtonCubIter A B d y x0 k)

theorem newtonCubStep_sub (A B d y x1 x2 : S) :
    CommRing.sub (newtonCubStep A B d y x1) (newtonCubStep A B d y x2) =
    CommRing.mul (CommRing.sub x1 x2)
      (CommRing.sub CommRing.one
        (CommRing.mul d
          (CommRing.add (CommRing.add (CommRing.mul x1 x1)
            (CommRing.add (CommRing.mul x1 x2) (CommRing.mul x2 x2))) A))) := by
  symm
  rw [CommRing.mul_sub, CommRing.mul_one, ← CommRing.mul_assoc,
      CommRing.mul_comm (CommRing.sub x1 x2) d, CommRing.mul_assoc d,
      ← AffineEC.weierstrass_diff_factor A B x1 x2]
  have hSubDiff :
      CommRing.sub
        (CommRing.sub (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x1 x1) x1) (CommRing.mul A x1)) B) (CommRing.mul y y))
        (CommRing.sub (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x2 x2) x2) (CommRing.mul A x2)) B) (CommRing.mul y y)) =
      CommRing.sub
        (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x1 x1) x1) (CommRing.mul A x1)) B)
        (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x2 x2) x2) (CommRing.mul A x2)) B) := by
    unfold CommRing.sub
    rw [CommRing.neg_add, CommRing.neg_neg, CommRing.add_assoc,
        ← CommRing.add_assoc (CommRing.neg (CommRing.mul y y)) (CommRing.neg _),
        CommRing.add_comm (CommRing.neg (CommRing.mul y y)) (CommRing.neg _),
        CommRing.add_assoc (CommRing.neg _) (CommRing.neg (CommRing.mul y y)) (CommRing.mul y y),
        CommRing.add_left_neg, CommRing.add_zero]
  rw [← hSubDiff, CommRing.mul_sub]
  unfold newtonCubStep CommRing.sub
  rw [CommRing.neg_add, CommRing.neg_add, CommRing.neg_neg]
  rw [CommRing.add_assoc x1 (CommRing.neg x2),
      ← CommRing.add_assoc (CommRing.neg x2) (CommRing.neg (CommRing.mul d _)),
      CommRing.add_comm (CommRing.neg x2) (CommRing.neg (CommRing.mul d _)),
      CommRing.add_assoc (CommRing.neg (CommRing.mul d _)) (CommRing.neg x2),
      ← CommRing.add_assoc x1]

theorem hensel_newton_2torsion {A B pi0 d y x0 : S} {r : Nat}
    (hNil : CommRing.pow pi0 r = CommRing.zero)
    (hd : CommRing.mul d (CommRing.add (CommRing.mul (CommRing.natCast 3) (CommRing.mul x0 x0)) A) = CommRing.one)
    (hMod : ∃ t, CommRing.sub
      (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x0 x0) x0) (CommRing.mul A x0)) B)
      (CommRing.mul y y) = CommRing.mul pi0 t) :
    let xStar := newtonCubIter A B d y x0 r
    (∃ t, CommRing.sub xStar x0 = CommRing.mul pi0 t) ∧
    CommRing.add (CommRing.add (CommRing.mul (CommRing.mul xStar xStar) xStar) (CommRing.mul A xStar)) B =
      CommRing.mul y y ∧
    ∀ x : S, (∃ t, CommRing.sub x x0 = CommRing.mul pi0 t) →
      CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x x) x) (CommRing.mul A x)) B = CommRing.mul y y →
      x = xStar := by
  have hStepNil : ∀ x, (∃ t, CommRing.sub x x0 = CommRing.mul pi0 t) →
      ∃ t, CommRing.sub (newtonCubStep A B d y x) x0 = CommRing.mul pi0 t := by
    intro x ⟨tx, htx⟩
    rcases hMod with ⟨tc, htc⟩
    have hFMod : ∃ s, CommRing.sub
        (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x x) x) (CommRing.mul A x)) B)
        (CommRing.mul y y) = CommRing.mul pi0 s := by
      have hDiff :
          CommRing.sub
            (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x x) x) (CommRing.mul A x)) B)
            (CommRing.mul y y) =
          CommRing.add
            (CommRing.sub
              (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x x) x) (CommRing.mul A x)) B)
              (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x0 x0) x0) (CommRing.mul A x0)) B))
            (CommRing.sub
              (CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x0 x0) x0) (CommRing.mul A x0)) B)
              (CommRing.mul y y)) := by
        let fx := CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x x) x) (CommRing.mul A x)) B
        let fx0 := CommRing.add (CommRing.add (CommRing.mul (CommRing.mul x0 x0) x0) (CommRing.mul A x0)) B
        change CommRing.sub fx (CommRing.mul y y) = CommRing.add (CommRing.sub fx fx0) (CommRing.sub fx0 (CommRing.mul y y))
        unfold CommRing.sub
        rw [CommRing.add_assoc fx, ← CommRing.add_assoc (CommRing.neg fx0) fx0, CommRing.add_left_neg, CommRing.zero_add]
      rw [hDiff, AffineEC.weierstrass_diff_factor A B x x0, htx, htc]
      refine ⟨CommRing.add (CommRing.mul tx
        (CommRing.add (CommRing.add (CommRing.mul x x) (CommRing.add (CommRing.mul x x0) (CommRing.mul x0 x0))) A)) tc, ?_⟩
      rw [CommRing.left_distrib pi0, CommRing.mul_assoc pi0 tx]
    rcases hFMod with ⟨s, hs⟩
    refine ⟨CommRing.sub tx (CommRing.mul d s), ?_⟩
    unfold newtonCubStep
    rw [hs, CommRing.mul_sub, ← CommRing.mul_assoc d pi0 s, CommRing.mul_comm d pi0, CommRing.mul_assoc pi0 d s]
    rw [← htx]
    unfold CommRing.sub
    rw [CommRing.add_assoc x, CommRing.add_comm (CommRing.neg (CommRing.mul pi0 (CommRing.mul d s))) (CommRing.neg x0),
        ← CommRing.add_assoc x]
  have hIterNil : ∀ k, ∃ t, CommRing.sub (newtonCubIter A B d y x0 k) x0 = CommRing.mul pi0 t := by
    intro k
    induction k with
    | zero => exact ⟨CommRing.zero, by rw [newtonCubIter, CommRing.sub_self, CommRing.mul_zero]⟩
    | succ k ih => exact hStepNil _ ih
  have hContr : ∀ {x1 x2 : S} {k : Nat},
      (∃ t1, CommRing.sub x1 x0 = CommRing.mul pi0 t1) →
      (∃ t2, CommRing.sub x2 x0 = CommRing.mul pi0 t2) →
      InPowIdeal pi0 k (CommRing.sub x1 x2) →
      InPowIdeal pi0 (k + 1) (CommRing.sub (newtonCubStep A B d y x1) (newtonCubStep A B d y x2)) := by
    intro x1 x2 k ⟨t1, ht1⟩ ⟨t2, ht2⟩ hDiff
    rw [newtonCubStep_sub]
    apply inPowIdeal_mul_pi0 hDiff
    have hDiffMod : ∃ s,
        CommRing.sub
          (CommRing.add (CommRing.add (CommRing.mul x1 x1)
            (CommRing.add (CommRing.mul x1 x2) (CommRing.mul x2 x2))) A)
          (CommRing.add (CommRing.mul (CommRing.natCast 3) (CommRing.mul x0 x0)) A) =
        CommRing.mul pi0 s := by
      have h3 : CommRing.mul (CommRing.natCast 3) (CommRing.mul x0 x0) =
          CommRing.add (CommRing.mul x0 x0) (CommRing.add (CommRing.mul x0 x0) (CommRing.mul x0 x0)) := by
        simp only [CommRing.natCast, CommRing.zero_add, CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
      rw [h3]
      have hS1 : CommRing.sub (CommRing.mul x1 x1) (CommRing.mul x0 x0) =
          CommRing.mul pi0 (CommRing.mul (CommRing.add x1 x0) t1) := by
        rw [AffineEC.sq_sub_factor x1 x0, ht1, ← CommRing.mul_assoc,
            CommRing.mul_comm (CommRing.add x1 x0) pi0, CommRing.mul_assoc]
      have hS2 : CommRing.sub (CommRing.mul x2 x2) (CommRing.mul x0 x0) =
          CommRing.mul pi0 (CommRing.mul (CommRing.add x2 x0) t2) := by
        rw [AffineEC.sq_sub_factor x2 x0, ht2, ← CommRing.mul_assoc,
            CommRing.mul_comm (CommRing.add x2 x0) pi0, CommRing.mul_assoc]
      have hS12 : CommRing.sub (CommRing.mul x1 x2) (CommRing.mul x0 x0) =
          CommRing.mul pi0 (CommRing.add (CommRing.mul x1 t2) (CommRing.mul x0 t1)) := by
        have hx1 : x1 = CommRing.add x0 (CommRing.mul pi0 t1) := by rw [← ht1, CommRing.add_comm, CommRing.sub_add_cancel]
        have hx2 : x2 = CommRing.add x0 (CommRing.mul pi0 t2) := by rw [← ht2, CommRing.add_comm, CommRing.sub_add_cancel]
        calc CommRing.sub (CommRing.mul x1 x2) (CommRing.mul x0 x0)
            = CommRing.sub (CommRing.add (CommRing.mul x1 x0) (CommRing.mul x1 (CommRing.mul pi0 t2)))
                (CommRing.mul x0 x0) := by rw [hx2, CommRing.left_distrib]
          _ = CommRing.add (CommRing.sub (CommRing.mul x1 x0) (CommRing.mul x0 x0))
                (CommRing.mul x1 (CommRing.mul pi0 t2)) := by
                unfold CommRing.sub
                rw [CommRing.add_assoc, CommRing.add_comm (CommRing.mul x1 (CommRing.mul pi0 t2)), ← CommRing.add_assoc]
          _ = CommRing.mul pi0 (CommRing.add (CommRing.mul x1 t2) (CommRing.mul x0 t1)) := by
                rw [← CommRing.sub_mul, ht1, CommRing.left_distrib, CommRing.add_comm]
                congr 1
                · rw [← CommRing.mul_assoc, CommRing.mul_comm x1 pi0, CommRing.mul_assoc]
                · rw [CommRing.mul_assoc, CommRing.mul_comm t1 x0]
      refine ⟨CommRing.add (CommRing.mul (CommRing.add x1 x0) t1)
                (CommRing.add (CommRing.add (CommRing.mul x1 t2) (CommRing.mul x0 t1))
                  (CommRing.mul (CommRing.add x2 x0) t2)), ?_⟩
      rw [CommRing.left_distrib, CommRing.left_distrib, ← hS1, ← hS12, ← hS2]
      unfold CommRing.sub
      rw [CommRing.neg_add, CommRing.neg_add, CommRing.neg_add]
      let u1 := CommRing.mul x1 x1
      let u2 := CommRing.mul x1 x2
      let u3 := CommRing.mul x2 x2
      let w := CommRing.mul x0 x0
      calc CommRing.add (CommRing.add (CommRing.add u1 (CommRing.add u2 u3)) A)
              (CommRing.add (CommRing.add (CommRing.neg w) (CommRing.add (CommRing.neg w) (CommRing.neg w))) (CommRing.neg A))
          = CommRing.add (CommRing.add (CommRing.add u1 (CommRing.add u2 u3))
              (CommRing.add (CommRing.neg w) (CommRing.add (CommRing.neg w) (CommRing.neg w))))
              (CommRing.add A (CommRing.neg A)) := by
              rw [CommRing.add_assoc (CommRing.add u1 _),
                  ← CommRing.add_assoc A (CommRing.add (CommRing.neg w) _),
                  CommRing.add_comm A (CommRing.add (CommRing.neg w) _),
                  CommRing.add_assoc (CommRing.add (CommRing.neg w) _) A, ← CommRing.add_assoc]
        _ = CommRing.add (CommRing.add u1 (CommRing.neg w))
              (CommRing.add (CommRing.add u2 (CommRing.neg w)) (CommRing.add u3 (CommRing.neg w))) := by
              rw [CommRing.add_right_neg, CommRing.add_zero]
              rw [CommRing.add_assoc u1, ← CommRing.add_assoc (CommRing.add u2 u3) (CommRing.neg w),
                  CommRing.add_comm (CommRing.add u2 u3) (CommRing.neg w),
                  CommRing.add_assoc (CommRing.neg w) (CommRing.add u2 u3), ← CommRing.add_assoc u1]
              congr 1
              rw [CommRing.add_assoc u2 u3, ← CommRing.add_assoc u3 (CommRing.neg w),
                  CommRing.add_comm u3 (CommRing.neg w),
                  CommRing.add_assoc (CommRing.neg w) u3, ← CommRing.add_assoc u2,
                  CommRing.add_comm (CommRing.neg w) u3]
    rcases hDiffMod with ⟨s, hs⟩
    refine ⟨CommRing.neg (CommRing.mul d s), ?_⟩
    have hEqSum :
        CommRing.add (CommRing.add (CommRing.mul x1 x1)
          (CommRing.add (CommRing.mul x1 x2) (CommRing.mul x2 x2))) A =
        CommRing.add (CommRing.add (CommRing.mul (CommRing.natCast 3) (CommRing.mul x0 x0)) A) (CommRing.mul pi0 s) := by
      rw [← hs, CommRing.add_comm (CommRing.add (CommRing.mul (CommRing.natCast 3) (CommRing.mul x0 x0)) A),
          CommRing.sub_add_cancel]
    rw [hEqSum, CommRing.left_distrib, hd]
    unfold CommRing.sub
    rw [CommRing.neg_add, ← CommRing.add_assoc, CommRing.add_right_neg, CommRing.zero_add,
        CommRing.mul_neg, ← CommRing.mul_assoc d pi0 s, CommRing.mul_comm d pi0, CommRing.mul_assoc]
  have hFix : newtonCubStep A B d y (newtonCubIter A B d y x0 r) = newtonCubIter A B d y x0 r := by
    have hInd : ∀ k, InPowIdeal pi0 k (CommRing.sub (newtonCubIter A B d y x0 (k + 1)) (newtonCubIter A B d y x0 k)) := by
      intro k
      induction k with
      | zero => exact inPowIdeal_zero pi0 _
      | succ k ih => exact hContr (hIterNil (k + 1)) (hIterNil k) ih
    exact CommRing.sub_eq_zero_iff.mp (inPowIdeal_eq_zero hNil (hInd r))
  have hOn : CommRing.add (CommRing.add
      (CommRing.mul (CommRing.mul (newtonCubIter A B d y x0 r) (newtonCubIter A B d y x0 r))
        (newtonCubIter A B d y x0 r))
      (CommRing.mul A (newtonCubIter A B d y x0 r))) B = CommRing.mul y y := by
    have h0 : CommRing.mul d (CommRing.sub
        (CommRing.add (CommRing.add
          (CommRing.mul (CommRing.mul (newtonCubIter A B d y x0 r) (newtonCubIter A B d y x0 r))
            (newtonCubIter A B d y x0 r))
          (CommRing.mul A (newtonCubIter A B d y x0 r))) B)
        (CommRing.mul y y)) = CommRing.zero := by
      have h1 := congrArg (fun x => CommRing.sub (newtonCubIter A B d y x0 r) x) hFix
      unfold newtonCubStep at h1
      rw [CommRing.sub_self] at h1
      unfold CommRing.sub at h1
      rw [CommRing.neg_add, CommRing.neg_neg, ← CommRing.add_assoc, CommRing.add_right_neg, CommRing.zero_add] at h1
      exact h1
    have h2 := congrArg (CommRing.mul (CommRing.add (CommRing.mul (CommRing.natCast 3) (CommRing.mul x0 x0)) A)) h0
    rw [← CommRing.mul_assoc, CommRing.mul_comm _ d, hd, CommRing.one_mul, CommRing.mul_zero] at h2
    exact CommRing.sub_eq_zero_iff.mp h2
  refine ⟨hIterNil r, hOn, ?_⟩
  intro x hx hxon
  have hxFix : newtonCubStep A B d y x = x := by
    unfold newtonCubStep; rw [hxon, CommRing.sub_self, CommRing.mul_zero, CommRing.sub_zero]
  have hInd : ∀ k, InPowIdeal pi0 k (CommRing.sub x (newtonCubIter A B d y x0 k)) := by
    intro k
    induction k with
    | zero => exact inPowIdeal_zero pi0 _
    | succ k ih => rw [← hxFix]; exact hContr hx (hIterNil k) ih
  exact CommRing.sub_eq_zero_iff.mp (inPowIdeal_eq_zero hNil (hInd r))

end NilpotentLifting

/-- Corollary 5.8: Modular Formal-Group Kernel Bijection in `R[C_{p^e}]`:
    When `n = p^e` and Frobenius holds in characteristic `p`, the formal-group kernel `E_1(R[C_n])`
    is in exact bijection with the augmentation ideal `ker(ε) = (g - 1) R[C_n]`. -/
noncomputable def modularNCRNFormalGroupEquiv {n p e : Nat} (hn : 0 < n) (hne : n = p ^ e)
    (hFrob : letI := CyclicGroupRing.instCommRing (R := R) hn
             ∀ x y : CyclicGroupRing R n,
               CommRing.pow (CommRing.sub x y) p = CommRing.sub (CommRing.pow x p) (CommRing.pow y p))
    (A B : CyclicGroupRing R n) :
    letI := CyclicGroupRing.instCommRing (R := R) hn
    Equiv (NilIdeal (CyclicGroupRing R n) (CommRing.sub (genG hn) CommRing.one))
          (FormalGroupKernel (CyclicGroupRing R n) A B (CommRing.sub (genG hn) CommRing.one)) := by
  letI := CyclicGroupRing.instCommRing (R := R) hn
  exact formalGroupKernelEquiv A B (CommRing.sub (genG hn) CommRing.one)
    (modular_genG_sub_one_pow hn hne hFrob)

end ModularFormalGroup

end NCRNElliptic

/-! ## Axiom Verification -/
#print axioms NCRNElliptic.NCRNRing.ncrnSplitIso
#print axioms NCRNElliptic.NCRNRing.ncrn_has_zero_divisors
#print axioms NCRNElliptic.dftIso
#print axioms NCRNElliptic.ncrnSpectralIso
#print axioms NCRNElliptic.ncrn_nonsingular_iff
#print axioms NCRNElliptic.ncrn_spectral_nonsingular_iff
#print axioms NCRNElliptic.jInvariant_unit_scaling
#print axioms NCRNElliptic.partially_at_infinity_obstruction
#print axioms NCRNElliptic.ncrnCurveSplitEquiv
#print axioms NCRNElliptic.ncrnCurveSpectralEquiv
#print axioms NCRNElliptic.projCurveFieldEquiv
#print axioms NCRNElliptic.AffineEC.ecAdd_comm
#print axioms NCRNElliptic.ncrnEcAdd_comm
#print axioms NCRNElliptic.ncrnEcAdd_O_left
#print axioms NCRNElliptic.ncrnTwoTorsionExplosion
#print axioms NCRNElliptic.augmentation_ker_eq_principal
#print axioms NCRNElliptic.modular_genG_sub_one_pow
#print axioms NCRNElliptic.formalGroupKernelEquiv
#print axioms NCRNElliptic.hensel_newton_non2torsion
#print axioms NCRNElliptic.weierstrass_bezout_identity
#print axioms NCRNElliptic.hensel_newton_2torsion
#print axioms NCRNElliptic.modularNCRNFormalGroupEquiv



