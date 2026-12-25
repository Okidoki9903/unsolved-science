/-
  FORM-20821: Resolution of Problem 11.2 (Commutative Finite-Type Case)
  from Pandey & Pandey (2026), "Purity in Module Theory and Its Relatives:
  A Survey of Foundations, Recent Advances and Open Problems",
  Scholars Journal of Physics, Mathematics and Statistics, 13(10), 331-349.

  Main Theorem (`tau_prufer_iff`):
  Let R be a commutative ring with 1 and tau be a hereditary torsion theory
  of finite type (given by its Gabriel filter F) with tau(R) = 0.
  Then R is tau-Prufer (every tau-torsion-free R-module is flat) if and only if:
    (1) the ring of quotients R_tau is von Neumann regular, and
    (2) every finitely generated ideal I of R with R_tau * I = R_tau is projective.

  100% standalone pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

set_option autoImplicit false

namespace TauPrufer

universe u v w

/-! ## 1. Commutative Rings and Modules -/

class CommRing (R : Type u) extends Add R, Neg R, Mul R where
  zero : R
  one : R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add' : ∀ a : R, zero + a = a
  add_comm : ∀ a b : R, a + b = b + a
  add_left_neg' : ∀ a : R, (-a) + a = zero
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul' : ∀ a : R, one * a = a
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

instance {R : Type u} [CommRing R] : OfNat R 0 := ⟨CommRing.zero⟩
instance {R : Type u} [CommRing R] : OfNat R 1 := ⟨CommRing.one⟩
instance {R : Type u} [CommRing R] : Sub R := ⟨fun a b => a + (-b)⟩

namespace CommRing

variable {R : Type u} [CommRing R]

theorem zero_add (a : R) : 0 + a = a := zero_add' a
theorem add_left_neg (a : R) : (-a) + a = 0 := add_left_neg' a
theorem one_mul (a : R) : 1 * a = a := one_mul' a

theorem add_zero (a : R) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : a + (-a) = 0 := by
  rw [add_comm, add_left_neg]

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

theorem sub_self (a : R) : a - a = 0 := add_right_neg a

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  have h1 : (a + (-b)) + b = 0 + b := congrArg (· + b) h
  rw [add_assoc, add_left_neg, add_zero, zero_add] at h1
  exact h1

theorem sub_eq_zero_of_eq {a b : R} (h : a = b) : a - b = 0 := by
  rw [h, sub_self]

theorem neg_zero : -(0 : R) = 0 := by
  have h := add_zero (-(0 : R))
  rw [add_left_neg] at h
  exact h.symm

theorem neg_neg (a : R) : -(-a) = a := by
  apply add_left_cancel (a := -a)
  rw [add_right_neg, add_left_neg]

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  apply add_left_cancel (a := a + b)
  rw [add_right_neg]
  have h : (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by
    rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a),
        add_assoc (-a) b (-b), ← add_assoc a (-a)]
  rw [h, add_right_neg, add_right_neg, zero_add]

theorem mul_one (a : R) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [← left_distrib, add_right_neg, mul_zero, add_right_neg]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, sub_eq_add_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]

end CommRing

class RMod (R : Type u) [CommRing R] (M : Type v) extends Add M, Neg M, OfNat M 0 where
  smul : R → M → M
  add_assoc : ∀ x y z : M, (x + y) + z = x + (y + z)
  zero_add : ∀ x : M, 0 + x = x
  add_comm : ∀ x y : M, x + y = y + x
  add_left_neg : ∀ x : M, (-x) + x = 0
  one_smul : ∀ x : M, smul 1 x = x
  mul_smul : ∀ (r s : R) (x : M), smul (r * s) x = smul r (smul s x)
  smul_add : ∀ (r : R) (x y : M), smul r (x + y) = smul r x + smul r y
  add_smul : ∀ (r s : R) (x : M), smul (r + s) x = smul r x + smul s x

instance (R : Type u) [CommRing R] : RMod R R where
  smul := (· * ·)
  add_assoc := CommRing.add_assoc
  zero_add := CommRing.zero_add
  add_comm := CommRing.add_comm
  add_left_neg := CommRing.add_left_neg
  one_smul := CommRing.one_mul
  mul_smul := CommRing.mul_assoc
  smul_add := CommRing.left_distrib
  add_smul := CommRing.right_distrib

namespace RMod

variable {R : Type u} [CommRing R] {M : Type v} [RMod R M]

theorem add_zero (x : M) : x + 0 = x := by
  rw [RMod.add_comm (R := R), RMod.zero_add (R := R)]

theorem add_right_neg (x : M) : x + (-x) = 0 := by
  rw [RMod.add_comm (R := R), RMod.add_left_neg (R := R)]

theorem add_left_cancel {x y z : M} (h : x + y = x + z) : y = z := by
  have h1 : (-x) + (x + y) = (-x) + (x + z) := congrArg ((-x) + ·) h
  rw [← RMod.add_assoc (R := R), ← RMod.add_assoc (R := R),
      RMod.add_left_neg (R := R), RMod.zero_add (R := R), RMod.zero_add (R := R)] at h1
  exact h1

theorem smul_zero (r : R) : RMod.smul r (0 : M) = 0 := by
  have h : RMod.smul r (0 : M) + RMod.smul r (0 : M) = RMod.smul r (0 : M) + 0 := by
    rw [← RMod.smul_add, RMod.zero_add (R := R), RMod.add_zero (R := R)]
  exact add_left_cancel (R := R) h

theorem zero_smul (x : M) : RMod.smul (0 : R) x = 0 := by
  have h : RMod.smul (0 : R) x + RMod.smul (0 : R) x = RMod.smul (0 : R) x + 0 := by
    rw [← RMod.add_smul, CommRing.zero_add, RMod.add_zero (R := R)]
  exact add_left_cancel (R := R) h

theorem neg_smul (r : R) (x : M) : RMod.smul (-r) x = -(RMod.smul r x) := by
  apply add_left_cancel (R := R) (x := RMod.smul r x)
  rw [← RMod.add_smul, CommRing.add_right_neg, zero_smul, add_right_neg (R := R)]

theorem smul_neg (r : R) (x : M) : RMod.smul r (-x) = -(RMod.smul r x) := by
  apply add_left_cancel (R := R) (x := RMod.smul r x)
  rw [← RMod.smul_add, add_right_neg (R := R), smul_zero, add_right_neg (R := R)]

theorem neg_zero : -(0 : M) = 0 := by
  have h := add_zero (R := R) (M := M) (-(0 : M))
  rw [RMod.add_left_neg (R := R)] at h
  exact h.symm

theorem neg_add (x y : M) : -(x + y) = (-x) + (-y) := by
  apply add_left_cancel (R := R) (x := x + y)
  rw [add_right_neg (R := R)]
  have h : (x + y) + ((-x) + (-y)) = (x + (-x)) + (y + (-y)) := by
    rw [RMod.add_assoc (R := R), ← RMod.add_assoc (R := R) y (-x) (-y),
        RMod.add_comm (R := R) y (-x), RMod.add_assoc (R := R) (-x) y (-y),
        ← RMod.add_assoc (R := R) x (-x)]
  rw [h, add_right_neg (R := R), add_right_neg (R := R), RMod.zero_add (R := R)]

theorem eq_of_add_neg_eq_zero {x y : M} (h : x + (-y) = 0) : x = y := by
  have h1 : (x + (-y)) + y = 0 + y := congrArg (· + y) h
  rw [RMod.add_assoc (R := R), RMod.add_left_neg (R := R),
      add_zero (R := R), RMod.zero_add (R := R)] at h1
  exact h1

end RMod

/-! ## 2. Linear Maps and Finite Sums -/

structure LinearMap (R : Type u) [CommRing R] (M : Type v) (N : Type w) [RMod R M] [RMod R N] where
  toFun : M → N
  map_add : ∀ x y : M, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ (r : R) (x : M), toFun (RMod.smul r x) = RMod.smul r (toFun x)

namespace LinearMap

variable {R : Type u} [CommRing R] {M : Type v} {N : Type w} [RMod R M] [RMod R N]

theorem map_zero (f : LinearMap R M N) : f.toFun 0 = 0 := by
  have h := f.map_smul 0 0
  rw [RMod.zero_smul, RMod.zero_smul] at h
  exact h

theorem map_neg (f : LinearMap R M N) (x : M) : f.toFun (-x) = -(f.toFun x) := by
  have h := f.map_smul (-1) x
  rw [RMod.neg_smul, RMod.one_smul, RMod.neg_smul, RMod.one_smul] at h
  exact h

end LinearMap

def finSum {R : Type u} [CommRing R] {M : Type v} [RMod R M] :
    {n : Nat} → (Fin n → M) → M
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSum (R := R) (fun i => f i.succ)

section FinSum

variable {R : Type u} [CommRing R] {M : Type v} [RMod R M]

theorem finSum_congr {n : Nat} {f g : Fin n → M} (h : ∀ i, f i = g i) :
    finSum (R := R) f = finSum (R := R) g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ k⟩, ih (fun i => h i.succ)]

theorem finSum_zero (n : Nat) :
    finSum (R := R) (fun _ : Fin n => (0 : M)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih, RMod.zero_add (R := R)]

theorem finSum_add {n : Nat} (f g : Fin n → M) :
    finSum (R := R) (fun i => f i + g i) =
    finSum (R := R) f + finSum (R := R) g := by
  induction n with
  | zero =>
    simp only [finSum]
    rw [RMod.zero_add (R := R)]
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    rw [RMod.add_assoc (R := R), ← RMod.add_assoc (R := R) (g ⟨0, Nat.zero_lt_succ k⟩),
        RMod.add_comm (R := R) (g ⟨0, Nat.zero_lt_succ k⟩),
        RMod.add_assoc (R := R), ← RMod.add_assoc (R := R)]

theorem finSum_smul {n : Nat} (r : R) (f : Fin n → M) :
    RMod.smul r (finSum (R := R) f) = finSum (R := R) (fun i => RMod.smul r (f i)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact RMod.smul_zero r
  | succ k ih =>
    simp only [finSum]
    rw [RMod.smul_add, ih]

theorem finSum_neg {n : Nat} (f : Fin n → M) :
    -(finSum (R := R) f) = finSum (R := R) (fun i => -(f i)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact RMod.neg_zero (R := R)
  | succ k ih =>
    simp only [finSum]
    rw [RMod.neg_add (R := R), ih]

theorem finSum_map {N : Type w} [RMod R N] {n : Nat} (φ : LinearMap R M N) (f : Fin n → M) :
    φ.toFun (finSum (R := R) f) = finSum (R := R) (fun i => φ.toFun (f i)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact φ.map_zero
  | succ k ih =>
    simp only [finSum]
    rw [φ.map_add, ih]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → M) :
    finSum (R := R) (fun i => finSum (R := R) (fun j => f i j)) =
    finSum (R := R) (fun j => finSum (R := R) (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero (R := R) (M := M) n).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih, ← finSum_add (R := R)]

theorem finSum_single {n : Nat} (i₀ : Fin n) (x : M) :
    finSum (R := R) (fun i : Fin n => if i = i₀ then x else 0) = x := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    cases i₀ using Fin.cases with
    | zero =>
      simp only [finSum]
      have hhead : (if (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 then x else 0) = x := by
        simp
      have h0 : finSum (R := R) (fun i : Fin k =>
          if i.succ = (0 : Fin (k + 1)) then x else 0) = 0 := by
        rw [finSum_congr (R := R) (g := fun _ : Fin k => (0 : M)) (fun i => by simp [Fin.succ_ne_zero])]
        exact finSum_zero (R := R) k
      rw [hhead, h0, RMod.add_zero (R := R)]
    | succ j =>
      simp only [finSum]
      have hne : (0 : Fin (k + 1)) ≠ j.succ := fun h =>
        Fin.succ_ne_zero j h.symm
      have hhead : (if (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = j.succ then x else 0) = 0 := by
        change (if (0 : Fin (k + 1)) = j.succ then x else 0) = 0
        simp [hne]
      rw [hhead, RMod.zero_add (R := R)]
      have h1 : (fun i : Fin k => if i.succ = j.succ then x else (0 : M)) =
                (fun i : Fin k => if i = j then x else 0) := by
        funext i
        by_cases h : i = j
        · subst h; simp
        · have h' : i.succ ≠ j.succ := fun hs => h (Fin.succ_inj.mp hs)
          simp [h, h']
      rw [h1]
      exact ih j

theorem finSum_mul_left {n : Nat} (r : R) (f : Fin n → R) :
    r * finSum (R := R) f = finSum (R := R) (fun i => r * f i) :=
  finSum_smul (R := R) (M := R) r f

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (r : R) :
    finSum (R := R) f * r = finSum (R := R) (fun i => f i * r) := by
  rw [CommRing.mul_comm, finSum_mul_left]
  exact finSum_congr (R := R) (fun i => CommRing.mul_comm r (f i))

theorem finSum_smul_right {n : Nat} (f : Fin n → R) (x : M) :
    RMod.smul (finSum (R := R) f) x = finSum (R := R) (fun i => RMod.smul (f i) x) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact RMod.zero_smul x
  | succ k ih =>
    simp only [finSum]
    rw [RMod.add_smul, ih]

end FinSum

/-! ## 3. Ideals and Finitely Generated Ideals -/

structure Ideal (R : Type u) [CommRing R] where
  mem : R → Prop
  zero_mem : mem 0
  add_mem : ∀ {a b}, mem a → mem b → mem (a + b)
  smul_mem : ∀ (r : R) {a}, mem a → mem (r * a)

namespace Ideal

variable {R : Type u} [CommRing R]

theorem ext {I J : Ideal R} (h : ∀ a, I.mem a ↔ J.mem a) : I = J := by
  cases I; cases J
  congr
  funext a
  exact propext (h a)

theorem neg_mem (I : Ideal R) {a : R} (ha : I.mem a) : I.mem (-a) := by
  have h := I.smul_mem (-1) ha
  rw [CommRing.neg_mul, CommRing.one_mul] at h
  exact h

theorem sub_mem (I : Ideal R) {a b : R} (ha : I.mem a) (hb : I.mem b) : I.mem (a - b) :=
  I.add_mem ha (I.neg_mem hb)

theorem finSum_mem (I : Ideal R) {n : Nat} {f : Fin n → R} (hf : ∀ i, I.mem (f i)) :
    I.mem (finSum (R := R) f) := by
  induction n with
  | zero => exact I.zero_mem
  | succ k ih =>
    exact I.add_mem (hf ⟨0, Nat.zero_lt_succ k⟩) (ih (fun i => hf i.succ))

def le (I J : Ideal R) : Prop := ∀ a, I.mem a → J.mem a

def top : Ideal R where
  mem _ := True
  zero_mem := trivial
  add_mem _ _ := trivial
  smul_mem _ {_} _ := trivial

def inter (I J : Ideal R) : Ideal R where
  mem a := I.mem a ∧ J.mem a
  zero_mem := ⟨I.zero_mem, J.zero_mem⟩
  add_mem ha hb := ⟨I.add_mem ha.1 hb.1, J.add_mem ha.2 hb.2⟩
  smul_mem r {_} ha := ⟨I.smul_mem r ha.1, J.smul_mem r ha.2⟩

def add (I J : Ideal R) : Ideal R where
  mem x := ∃ a b, I.mem a ∧ J.mem b ∧ x = a + b
  zero_mem := ⟨0, 0, I.zero_mem, J.zero_mem, (CommRing.zero_add 0).symm⟩
  add_mem := by
    rintro _ _ ⟨a1, b1, ha1, hb1, rfl⟩ ⟨a2, b2, ha2, hb2, rfl⟩
    refine ⟨a1 + a2, b1 + b2, I.add_mem ha1 ha2, J.add_mem hb1 hb2, ?_⟩
    rw [CommRing.add_assoc, ← CommRing.add_assoc b1 a2 b2, CommRing.add_comm b1 a2,
        CommRing.add_assoc a2 b1 b2, ← CommRing.add_assoc a1 a2]
  smul_mem := by
    rintro r _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨r * a, r * b, I.smul_mem r ha, J.smul_mem r hb, CommRing.left_distrib r a b⟩

def colon (J : Ideal R) (a : R) : Ideal R where
  mem r := J.mem (r * a)
  zero_mem := by rw [CommRing.zero_mul]; exact J.zero_mem
  add_mem hr hs := by rw [CommRing.right_distrib]; exact J.add_mem hr hs
  smul_mem s {_} hr := by rw [CommRing.mul_assoc]; exact J.smul_mem s hr

def span {n : Nat} (a : Fin n → R) : Ideal R where
  mem x := ∃ c : Fin n → R, x = finSum (R := R) (fun i => c i * a i)
  zero_mem := ⟨fun _ => 0, by
    rw [finSum_congr (R := R) (fun i => CommRing.zero_mul (a i)), finSum_zero (R := R)]⟩
  add_mem := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    refine ⟨fun i => c i + d i, ?_⟩
    rw [finSum_congr (R := R) (fun i => CommRing.right_distrib (c i) (d i) (a i)),
        finSum_add (R := R)]
  smul_mem := by
    rintro r _ ⟨c, rfl⟩
    refine ⟨fun i => r * c i, ?_⟩
    rw [finSum_mul_left (R := R)]
    exact finSum_congr (R := R) (fun i => (CommRing.mul_assoc r (c i) (a i)).symm)

theorem mem_span_gen {n : Nat} (a : Fin n → R) (i₀ : Fin n) : (span a).mem (a i₀) := by
  refine ⟨fun i => if i = i₀ then 1 else 0, ?_⟩
  rw [finSum_congr (R := R) (f := fun i => (if i = i₀ then (1 : R) else 0) * a i)
      (g := fun i => if i = i₀ then a i₀ else 0) (fun i => by
    by_cases h : i = i₀
    · subst h; simp [CommRing.one_mul]
    · simp [h, CommRing.zero_mul])]
  exact (finSum_single (R := R) (M := R) i₀ (a i₀)).symm

def IsFG (I : Ideal R) : Prop :=
  ∃ (n : Nat) (a : Fin n → R), I = span a

abbrev asMod (I : Ideal R) : Type u := { x : R // I.mem x }

instance (I : Ideal R) : OfNat (asMod I) 0 := ⟨⟨0, I.zero_mem⟩⟩
instance (I : Ideal R) : Add (asMod I) := ⟨fun x y => ⟨x.1 + y.1, I.add_mem x.2 y.2⟩⟩
instance (I : Ideal R) : Neg (asMod I) := ⟨fun x => ⟨-x.1, I.neg_mem x.2⟩⟩

instance (I : Ideal R) : RMod R (asMod I) where
  smul r x := ⟨r * x.1, I.smul_mem r x.2⟩
  add_assoc x y z := Subtype.ext (CommRing.add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (CommRing.zero_add x.1)
  add_comm x y := Subtype.ext (CommRing.add_comm x.1 y.1)
  add_left_neg x := Subtype.ext (CommRing.add_left_neg x.1)
  one_smul x := Subtype.ext (CommRing.one_mul x.1)
  mul_smul r s x := Subtype.ext (CommRing.mul_assoc r s x.1)
  smul_add r x y := Subtype.ext (CommRing.left_distrib r x.1 y.1)
  add_smul r s x := Subtype.ext (CommRing.right_distrib r s x.1)

def IsMaximal (m : Ideal R) : Prop :=
  ¬ m.mem 1 ∧ ∀ J : Ideal R, le m J → J = m ∨ J.mem 1

theorem IsMaximal.prime {m : Ideal R} (hm : m.IsMaximal) {a b : R}
    (hab : m.mem (a * b)) : m.mem a ∨ m.mem b := by
  by_cases ha : m.mem a
  · exact Or.inl ha
  · right
    let J : Ideal R := Ideal.add m (span (fun _ : Fin 1 => a))
    have hle : le m J := fun x hx => ⟨x, 0, hx, (span _).zero_mem, (CommRing.add_zero x).symm⟩
    have hJne : J ≠ m := by
      intro heq
      have haJ : J.mem a := ⟨0, a, m.zero_mem, mem_span_gen (fun _ : Fin 1 => a) ⟨0, Nat.zero_lt_one⟩,
        (CommRing.zero_add a).symm⟩
      rw [heq] at haJ
      exact ha haJ
    have h1 : J.mem 1 := (hm.2 J hle).resolve_left hJne
    rcases h1 with ⟨x, y, hx, ⟨c, rfl⟩, h1eq⟩
    simp only [finSum] at h1eq
    rw [CommRing.add_zero] at h1eq
    have hb : b = x * b + c ⟨0, Nat.zero_lt_one⟩ * (a * b) := by
      calc b = 1 * b := (CommRing.one_mul b).symm
        _ = (x + c ⟨0, Nat.zero_lt_one⟩ * a) * b := congrArg (· * b) h1eq
        _ = x * b + (c ⟨0, Nat.zero_lt_one⟩ * a) * b := CommRing.right_distrib _ _ _
        _ = x * b + c ⟨0, Nat.zero_lt_one⟩ * (a * b) := by rw [CommRing.mul_assoc]
    rw [hb]
    apply m.add_mem
    · rw [CommRing.mul_comm]; exact m.smul_mem b hx
    · exact m.smul_mem _ hab

theorem le_refl (I : Ideal R) : le I I := fun _ h => h
theorem le_trans {I J K : Ideal R} (h1 : le I J) (h2 : le J K) : le I K := fun a ha => h2 a (h1 a ha)
theorem le_antisymm {I J : Ideal R} (h1 : le I J) (h2 : le J I) : I = J :=
  ext (fun a => ⟨h1 a, h2 a⟩)

/-! ### Krull's Theorem (via Bourbaki-Witt on proper ideals) -/

private structure ProperGe (I₀ : Ideal R) where
  val : Ideal R
  proper : ¬ val.mem 1
  ge : le I₀ val

private def ProperGe.le {I₀ : Ideal R} (x y : ProperGe I₀) : Prop := Ideal.le x.val y.val
private def ProperGe.lt {I₀ : Ideal R} (x y : ProperGe I₀) : Prop := ProperGe.le x y ∧ x ≠ y

private theorem ProperGe.ext {I₀ : Ideal R} {x y : ProperGe I₀} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private theorem ProperGe.le_antisymm {I₀ : Ideal R} {x y : ProperGe I₀}
    (h1 : ProperGe.le x y) (h2 : ProperGe.le y x) : x = y :=
  ProperGe.ext (Ideal.le_antisymm h1 h2)

private def ProperGe.IsChain {I₀ : Ideal R} (C : ProperGe I₀ → Prop) : Prop :=
  ∀ x y, C x → C y → ProperGe.le x y ∨ ProperGe.le y x

private noncomputable def ProperGe.sup {I₀ : Ideal R} (hI₀ : ¬ I₀.mem 1)
    (C : ProperGe I₀ → Prop) (hC : ProperGe.IsChain C) : ProperGe I₀ :=
  { val := {
      mem := fun a => I₀.mem a ∨ ∃ x, C x ∧ x.val.mem a
      zero_mem := Or.inl I₀.zero_mem
      add_mem := by
        intro a b ha hb
        rcases ha with ha | ⟨x, hxC, hxa⟩
        · rcases hb with hb | ⟨y, hyC, hyb⟩
          · exact Or.inl (I₀.add_mem ha hb)
          · exact Or.inr ⟨y, hyC, y.val.add_mem (y.ge a ha) hyb⟩
        · rcases hb with hb | ⟨y, hyC, hyb⟩
          · exact Or.inr ⟨x, hxC, x.val.add_mem hxa (x.ge b hb)⟩
          · rcases hC x y hxC hyC with hxy | hyx
            · exact Or.inr ⟨y, hyC, y.val.add_mem (hxy a hxa) hyb⟩
            · exact Or.inr ⟨x, hxC, x.val.add_mem hxa (hyx b hyb)⟩
      smul_mem := by
        intro r a ha
        rcases ha with ha | ⟨x, hxC, hxa⟩
        · exact Or.inl (I₀.smul_mem r ha)
        · exact Or.inr ⟨x, hxC, x.val.smul_mem r hxa⟩
    }
    proper := by
      intro h1
      rcases h1 with h1 | ⟨x, _, hx1⟩
      · exact hI₀ h1
      · exact x.proper hx1
    ge := fun a ha => Or.inl ha }

private theorem ProperGe.le_sup {I₀ : Ideal R} (hI₀ : ¬ I₀.mem 1)
    {C : ProperGe I₀ → Prop} (hC : ProperGe.IsChain C) {x : ProperGe I₀} (hx : C x) :
    ProperGe.le x (ProperGe.sup hI₀ C hC) :=
  fun _ ha => Or.inr ⟨x, hx, ha⟩

private theorem ProperGe.sup_le {I₀ : Ideal R} (hI₀ : ¬ I₀.mem 1)
    {C : ProperGe I₀ → Prop} (hC : ProperGe.IsChain C) {u : ProperGe I₀}
    (hu : ∀ x, C x → ProperGe.le x u) :
    ProperGe.le (ProperGe.sup hI₀ C hC) u := by
  intro a ha
  rcases ha with ha | ⟨x, hx, hxa⟩
  · exact u.ge a ha
  · exact hu x hx a hxa

theorem exists_maximal_ideal_ge (I₀ : Ideal R) (hI₀ : ¬ I₀.mem 1) :
    ∃ m : Ideal R, m.IsMaximal ∧ le I₀ m := by
  apply Classical.byContradiction
  intro hno
  have hstep : ∀ x : ProperGe I₀, ∃ y : ProperGe I₀, ProperGe.lt x y := by
    intro x
    have hnotmax : ¬ x.val.IsMaximal := fun hm => hno ⟨x.val, hm, x.ge⟩
    unfold IsMaximal at hnotmax
    have h1 : ¬ ∀ J : Ideal R, le x.val J → J = x.val ∨ J.mem 1 :=
      fun hall => hnotmax ⟨x.proper, hall⟩
    have h2 : ∃ J : Ideal R, le x.val J ∧ J ≠ x.val ∧ ¬ J.mem 1 := by
      apply Classical.byContradiction
      intro hnone
      apply h1
      intro J hle
      by_cases hJ : J = x.val
      · exact Or.inl hJ
      · by_cases hJ1 : J.mem 1
        · exact Or.inr hJ1
        · exact False.elim (hnone ⟨J, hle, hJ, hJ1⟩)
    rcases h2 with ⟨J, hle, hne, hJ1⟩
    refine ⟨⟨J, hJ1, le_trans x.ge hle⟩, hle, fun heq => hne (congrArg ProperGe.val heq).symm⟩
  let f : ProperGe I₀ → ProperGe I₀ := fun x => Classical.choose (hstep x)
  have hf : ∀ x, ProperGe.lt x (f x) := fun x => Classical.choose_spec (hstep x)
  let bot : ProperGe I₀ := ⟨I₀, hI₀, le_refl I₀⟩
  let Closed (T : ProperGe I₀ → Prop) : Prop :=
    T bot ∧ (∀ x, T x → T (f x)) ∧
    (∀ C (hC : ProperGe.IsChain C), (∀ x, C x → T x) → T (ProperGe.sup hI₀ C hC))
  let M : ProperGe I₀ → Prop := fun x => ∀ T, Closed T → T x
  have hM_closed : Closed M := by
    refine ⟨fun _ hT => hT.1, fun x hx T hT => hT.2.1 x (hx T hT), ?_⟩
    intro C hC hCM T hT
    exact hT.2.2 C hC (fun x hx => hCM x hx T hT)
  let Extreme (c : ProperGe I₀) : Prop :=
    M c ∧ ∀ x, M x → ProperGe.lt x c → ProperGe.le (f x) c
  have hS : ∀ c, Extreme c → ∀ x, M x → ProperGe.le x c ∨ ProperGe.le (f c) x := by
    intro c hc
    let S : ProperGe I₀ → Prop := fun x => M x ∧ (ProperGe.le x c ∨ ProperGe.le (f c) x)
    have hS_closed : Closed S := by
      refine ⟨⟨hM_closed.1, Or.inl c.ge⟩, ?_, ?_⟩
      · intro x ⟨hxM, hxS⟩
        refine ⟨hM_closed.2.1 x hxM, ?_⟩
        rcases hxS with hxc | hfcx
        · by_cases hxeq : x = c
          · subst hxeq; exact Or.inr (le_refl _)
          · exact Or.inl (hc.2 x hxM ⟨hxc, hxeq⟩)
        · exact Or.inr (le_trans hfcx (hf x).1)
      · intro C hC hCS
        refine ⟨hM_closed.2.2 C hC (fun x hx => (hCS x hx).1), ?_⟩
        by_cases hall : ∀ x, C x → ProperGe.le x c
        · exact Or.inl (ProperGe.sup_le hI₀ hC hall)
        · have hex : ∃ x, C x ∧ ¬ ProperGe.le x c := by
            apply Classical.byContradiction
            intro hn
            apply hall
            intro x hx
            apply Classical.byContradiction
            intro hnx
            exact hn ⟨x, hx, hnx⟩
          rcases hex with ⟨x, hxC, hnx⟩
          have hfcx : ProperGe.le (f c) x := ((hCS x hxC).2).resolve_left hnx
          exact Or.inr (le_trans hfcx (ProperGe.le_sup hI₀ hC hxC))
    intro x hxM
    exact (hxM S hS_closed).2
  have hE_closed : Closed Extreme := by
    refine ⟨⟨hM_closed.1, fun x _ hlt => False.elim (hlt.2 (ProperGe.le_antisymm hlt.1 x.ge))⟩,
            ?_, ?_⟩
    · intro c hc
      refine ⟨hM_closed.2.1 c hc.1, ?_⟩
      intro x hxM hlt
      rcases hS c hc x hxM with hxc | hfcx
      · by_cases hxeq : x = c
        · subst hxeq; exact le_refl _
        · exact le_trans (hc.2 x hxM ⟨hxc, hxeq⟩) (hf c).1
      · exact False.elim (hlt.2 (ProperGe.le_antisymm hlt.1 hfcx))
    · intro C hC hCE
      refine ⟨hM_closed.2.2 C hC (fun x hx => (hCE x hx).1), ?_⟩
      intro x hxM hlt
      have hex : ∃ c, C c ∧ ¬ ProperGe.le c x := by
        apply Classical.byContradiction
        intro hn
        have hsuple : ProperGe.le (ProperGe.sup hI₀ C hC) x :=
          ProperGe.sup_le hI₀ hC (fun c hc => by
            apply Classical.byContradiction
            intro hnc
            exact hn ⟨c, hc, hnc⟩)
        exact hlt.2 (ProperGe.le_antisymm hlt.1 hsuple)
      rcases hex with ⟨c, hcC, hncx⟩
      have hcE : Extreme c := hCE c hcC
      rcases hS c hcE x hxM with hxc | hfcx
      · have hne : x ≠ c := fun h => hncx (h ▸ le_refl _)
        exact le_trans (hcE.2 x hxM ⟨hxc, hne⟩) (ProperGe.le_sup hI₀ hC hcC)
      · exact False.elim (hncx (le_trans (hf c).1 hfcx))
  have hM_chain : ProperGe.IsChain M := by
    intro x y hx hy
    have hxE : Extreme x := hx Extreme hE_closed
    rcases hS x hxE y hy with hyx | hfxy
    · exact Or.inr hyx
    · exact Or.inl (le_trans (hf x).1 hfxy)
  let topM : ProperGe I₀ := ProperGe.sup hI₀ M hM_chain
  have htopM : M topM := hM_closed.2.2 M hM_chain (fun _ h => h)
  have hftopM : M (f topM) := hM_closed.2.1 topM htopM
  have hle : ProperGe.le (f topM) topM := ProperGe.le_sup hI₀ hM_chain hftopM
  exact (hf topM).2 (ProperGe.le_antisymm (hf topM).1 hle)

end Ideal

/-! ## 4. Flatness, Projectivity, Von Neumann Regularity, and Gabriel Filters -/

/-- Equational criterion for flatness (equivalent to tensor-product flatness). -/
def IsFlat (R : Type u) [CommRing R] (M : Type v) [RMod R M] : Prop :=
  ∀ (n : Nat) (r : Fin n → R) (m : Fin n → M),
    finSum (R := R) (fun i => RMod.smul (r i) (m i)) = 0 →
    ∃ (k : Nat) (u : Fin k → M) (c : Fin n → Fin k → R),
      (∀ i, m i = finSum (R := R) (fun j => RMod.smul (c i j) (u j))) ∧
      (∀ j, finSum (R := R) (fun i => r i * c i j) = 0)

/-- Standard lifting-property definition of a projective R-module. -/
def IsProjective (R : Type u) [CommRing R] (P : Type u) [RMod R P] : Prop :=
  ∀ (M N : Type u) [RMod R M] [RMod R N]
    (g : LinearMap R M N), (∀ y : N, ∃ x : M, g.toFun x = y) →
    ∀ h : LinearMap R P N, ∃ h' : LinearMap R P M, ∀ p : P, g.toFun (h'.toFun p) = h.toFun p

/-- Finite dual basis for an R-module P. -/
def HasDualBasis (R : Type u) [CommRing R] (P : Type u) [RMod R P] : Prop :=
  ∃ (k : Nat) (x : Fin k → P) (φ : Fin k → LinearMap R P R),
    ∀ z : P, z = finSum (R := R) (fun j => RMod.smul ((φ j).toFun z) (x j))

theorem HasDualBasis.isProjective {R : Type u} [CommRing R] {P : Type u} [RMod R P]
    (hdb : HasDualBasis R P) : IsProjective R P := by
  rcases hdb with ⟨k, x, φ, hrepr⟩
  intro M N _ _ g hsurj h
  let y : Fin k → M := fun j => Classical.choose (hsurj (h.toFun (x j)))
  have hy : ∀ j, g.toFun (y j) = h.toFun (x j) := fun j =>
    Classical.choose_spec (hsurj (h.toFun (x j)))
  refine ⟨{
    toFun := fun p => finSum (R := R) (fun j => RMod.smul ((φ j).toFun p) (y j))
    map_add := fun p q => by
      rw [finSum_congr (R := R) (fun j => by rw [(φ j).map_add, RMod.add_smul]),
          finSum_add (R := R)]
    map_smul := fun r p => by
      rw [finSum_smul (R := R)]
      exact finSum_congr (R := R) (fun j => by
        rw [(φ j).map_smul]
        change RMod.smul (r * (φ j).toFun p) (y j) = RMod.smul r (RMod.smul ((φ j).toFun p) (y j))
        exact RMod.mul_smul r ((φ j).toFun p) (y j))
  }, fun p => ?_⟩
  rw [finSum_map (R := R) g]
  rw [finSum_congr (R := R) (fun j => by rw [g.map_smul, hy j, ← h.map_smul])]
  rw [← finSum_map (R := R) h, ← hrepr p]

def IsVonNeumannRegular (Q : Type u) [CommRing Q] : Prop :=
  ∀ a : Q, ∃ x : Q, a * x * a = a

/-- Gabriel filter (Gabriel topology) defining a hereditary torsion theory on R-Mod. -/
structure GabrielFilter (R : Type u) [CommRing R] where
  mem : Ideal R → Prop
  top_mem : mem Ideal.top
  upward : ∀ {I J : Ideal R}, mem I → Ideal.le I J → mem J
  inter_mem : ∀ {I J : Ideal R}, mem I → mem J → mem (Ideal.inter I J)
  trans : ∀ {I J : Ideal R}, mem I → (∀ a, I.mem a → mem (Ideal.colon J a)) → mem J

def GabrielFilter.IsFiniteType {R : Type u} [CommRing R] (F : GabrielFilter R) : Prop :=
  ∀ I : Ideal R, F.mem I → ∃ I₀ : Ideal R, I₀.IsFG ∧ Ideal.le I₀ I ∧ F.mem I₀

def IsTorsionFree {R : Type u} [CommRing R] (F : GabrielFilter R) (M : Type v) [RMod R M] : Prop :=
  ∀ (m : M) (I : Ideal R), F.mem I → (∀ a, I.mem a → RMod.smul a m = 0) → m = 0

/-- R is tau-Prufer if every tau-torsion-free R-module is flat. -/
def IsTauPrufer {R : Type u} [CommRing R] (F : GabrielFilter R) : Prop :=
  ∀ (M : Type u) [RMod R M], IsTorsionFree F M → IsFlat R M

/-! ## 5. Nakayama Elimination and Projectivity of Flat FG Ideals with Zero Annihilator -/

section FlatIdealProj

variable {R : Type u} [CommRing R]

private def prodFin {n : Nat} (f : Fin n → R) : R :=
  match n with
  | 0 => 1
  | _ + 1 => f ⟨0, Nat.zero_lt_succ _⟩ * prodFin (fun i => f i.succ)

private theorem prodFin_not_mem_maximal {m : Ideal R} (hm : m.IsMaximal)
    {n : Nat} (f : Fin n → R) (hf : ∀ i, ¬ m.mem (f i)) :
    ¬ m.mem (prodFin f) := by
  induction n with
  | zero => exact hm.1
  | succ k ih =>
    intro hmem
    rcases hm.prime hmem with h0 | hrest
    · exact hf ⟨0, Nat.zero_lt_succ k⟩ h0
    · exact ih (fun i => f i.succ) (fun i => hf i.succ) hrest

private theorem exists_factor_prodFin {n : Nat} (f : Fin n → R) (i₀ : Fin n) :
    ∃ p : R, prodFin f = p * f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    cases i₀ using Fin.cases with
    | zero =>
      refine ⟨prodFin (fun i => f i.succ), ?_⟩
      simp only [prodFin]
      exact CommRing.mul_comm _ _
    | succ j =>
      rcases ih (fun i => f i.succ) j with ⟨p, hp⟩
      refine ⟨f ⟨0, Nat.zero_lt_succ k⟩ * p, ?_⟩
      simp only [prodFin]
      rw [hp, CommRing.mul_assoc]

private theorem one_sub_mul_one_sub (y1 y2 : R) :
    (1 - y1) * (1 - y2) = 1 - (y1 + y2 - y1 * y2) := by
  rw [CommRing.sub_mul, CommRing.one_mul, CommRing.mul_sub, CommRing.mul_one]
  repeat rw [CommRing.sub_eq_add_neg]
  rw [CommRing.neg_add, CommRing.neg_add, CommRing.neg_neg, CommRing.neg_add]
  rw [CommRing.add_assoc, CommRing.add_assoc]
  congr 1
  rw [← CommRing.add_assoc (-y2), CommRing.add_comm (-y2) (-y1), CommRing.add_assoc (-y1)]

/-- Nakayama elimination (determinant-free induction on number of generators). -/
private theorem nakayama_elim_aux (m : Ideal R) :
    ∀ (n : Nat) (a : Fin n → R) (y₀ : R), m.mem y₀ →
      (∀ i : Fin n, ∃ c : Fin n → R, (∀ j, m.mem (c j)) ∧
        (1 - y₀) * a i = finSum (R := R) (fun j => c j * a j)) →
      ∃ y : R, m.mem y ∧ ∀ i : Fin n, (1 - y) * a i = 0
  | 0, _, _, _, _ => ⟨0, m.zero_mem, fun i => Fin.elim0 i⟩
  | k + 1, a, y₀, hy₀, h => by
    let z0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    rcases h z0 with ⟨c0, hc0m, ha0⟩
    simp only [finSum] at ha0
    let y₁ : R := y₀ + c0 z0
    have hy₁ : m.mem y₁ := m.add_mem hy₀ (hc0m z0)
    have h0eq : (1 - y₁) * a z0 = finSum (R := R) (fun j : Fin k => c0 j.succ * a j.succ) := by
      have h1 : (1 - y₁) * a z0 + c0 z0 * a z0 = (1 - y₀) * a z0 := by
        rw [← CommRing.right_distrib]
        congr 1
        simp only [y₁, CommRing.sub_eq_add_neg, CommRing.neg_add]
        rw [CommRing.add_assoc, CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero]
      apply CommRing.add_left_cancel (a := c0 z0 * a z0)
      rw [CommRing.add_comm (c0 z0 * a z0) ((1 - y₁) * a z0), h1]
      exact ha0
    let y₂ : R := y₁ + y₀ - y₁ * y₀
    have hy₂ : m.mem y₂ := m.sub_mem (m.add_mem hy₁ hy₀) (m.smul_mem y₁ hy₀)
    have h' : ∀ i : Fin k, ∃ d : Fin k → R, (∀ j, m.mem (d j)) ∧
        (1 - y₂) * a i.succ = finSum (R := R) (fun j => d j * a j.succ) := by
      intro i
      rcases h i.succ with ⟨ci, hcim, hai⟩
      simp only [finSum] at hai
      refine ⟨fun j => ci z0 * c0 j.succ + (1 - y₁) * ci j.succ, fun j =>
        m.add_mem (m.smul_mem (ci z0) (hc0m j.succ)) (m.smul_mem (1 - y₁) (hcim j.succ)), ?_⟩
      calc (1 - y₂) * a i.succ
          = ((1 - y₁) * (1 - y₀)) * a i.succ := by rw [one_sub_mul_one_sub]
        _ = (1 - y₁) * ((1 - y₀) * a i.succ) := CommRing.mul_assoc _ _ _
        _ = (1 - y₁) * (ci z0 * a z0 + finSum (R := R) (fun j : Fin k => ci j.succ * a j.succ)) :=
            congrArg ((1 - y₁) * ·) hai
        _ = (1 - y₁) * (ci z0 * a z0) +
            (1 - y₁) * finSum (R := R) (fun j : Fin k => ci j.succ * a j.succ) :=
            CommRing.left_distrib _ _ _
        _ = ci z0 * ((1 - y₁) * a z0) +
            finSum (R := R) (fun j : Fin k => ((1 - y₁) * ci j.succ) * a j.succ) := by
            congr 1
            · rw [← CommRing.mul_assoc, CommRing.mul_comm (1 - y₁) (ci z0), CommRing.mul_assoc]
            · rw [finSum_mul_left (R := R)]
              exact finSum_congr (R := R) (fun j => (CommRing.mul_assoc _ _ _).symm)
        _ = finSum (R := R) (fun j : Fin k => (ci z0 * c0 j.succ) * a j.succ) +
            finSum (R := R) (fun j : Fin k => ((1 - y₁) * ci j.succ) * a j.succ) := by
            rw [h0eq, finSum_mul_left (R := R)]
            congr 1
            exact finSum_congr (R := R) (fun j => (CommRing.mul_assoc _ _ _).symm)
        _ = finSum (R := R) (fun j : Fin k =>
              (ci z0 * c0 j.succ + (1 - y₁) * ci j.succ) * a j.succ) := by
            rw [← finSum_add (R := R)]
            exact finSum_congr (R := R) (fun j => (CommRing.right_distrib _ _ _).symm)
    rcases nakayama_elim_aux m k (fun i => a i.succ) y₂ hy₂ h' with ⟨y', hy'm, hy'eq⟩
    let y : R := y' + y₁ - y' * y₁
    refine ⟨y, m.sub_mem (m.add_mem hy'm hy₁) (m.smul_mem y' hy₁), ?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      calc (1 - y) * a z0
          = ((1 - y') * (1 - y₁)) * a z0 := by rw [one_sub_mul_one_sub]
        _ = (1 - y') * ((1 - y₁) * a z0) := CommRing.mul_assoc _ _ _
        _ = (1 - y') * finSum (R := R) (fun j : Fin k => c0 j.succ * a j.succ) :=
            congrArg ((1 - y') * ·) h0eq
        _ = finSum (R := R) (fun j : Fin k => c0 j.succ * ((1 - y') * a j.succ)) := by
            rw [finSum_mul_left (R := R)]
            exact finSum_congr (R := R) (fun j => by
              rw [← CommRing.mul_assoc, CommRing.mul_comm (1 - y') (c0 j.succ), CommRing.mul_assoc])
        _ = finSum (R := R) (fun _ : Fin k => (0 : R)) :=
            finSum_congr (R := R) (fun j => by rw [hy'eq j, CommRing.mul_zero])
        _ = 0 := finSum_zero (R := R) k
    | succ j =>
      calc (1 - y) * a j.succ
          = ((1 - y') * (1 - y₁)) * a j.succ := by rw [one_sub_mul_one_sub]
        _ = (1 - y₁) * ((1 - y') * a j.succ) := by
            rw [CommRing.mul_comm (1 - y') (1 - y₁), CommRing.mul_assoc]
        _ = (1 - y₁) * 0 := congrArg ((1 - y₁) * ·) (hy'eq j)
        _ = 0 := CommRing.mul_zero _

/-- Every finitely generated flat ideal of a commutative ring with zero annihilator
    has a finite dual basis and is therefore projective. -/
theorem fg_flat_ideal_zero_ann_hasDualBasis
    (I : Ideal R)
    (hFG : I.IsFG)
    (hFlat : IsFlat R I.asMod)
    (hAnn : ∀ r : R, (∀ x : R, I.mem x → r * x = 0) → r = 0) :
    HasDualBasis R I.asMod := by
  rcases hFG with ⟨n, a, rfl⟩
  let I : Ideal R := Ideal.span a
  -- Step 1: For every maximal ideal m, ∃ s ∉ m, k : Fin n, b : Fin n → R with s * a i = b i * a k
  have hloc : ∀ m : Ideal R, m.IsMaximal →
      ∃ (s : R) (k : Fin n) (b : Fin n → R),
        ¬ m.mem s ∧ ∀ i : Fin n, s * a i = b i * a k := by
    intro m hm
    -- First, ∃ k : Fin n such that a k ∉ m · I
    have hexk : ∃ k : Fin n, ¬ ∃ c : Fin n → R, (∀ j, m.mem (c j)) ∧
        a k = finSum (R := R) (fun j => c j * a j) := by
      apply Classical.byContradiction
      intro hall
      have hall' : ∀ i : Fin n, ∃ c : Fin n → R, (∀ j, m.mem (c j)) ∧
          (1 - 0) * a i = finSum (R := R) (fun j => c j * a j) := by
        intro i
        have hi : ∃ c : Fin n → R, (∀ j, m.mem (c j)) ∧
            a i = finSum (R := R) (fun j => c j * a j) := by
          apply Classical.byContradiction
          intro hni
          exact hall ⟨i, hni⟩
        rcases hi with ⟨c, hcm, hceq⟩
        refine ⟨c, hcm, ?_⟩
        rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero, CommRing.one_mul]
        exact hceq
      rcases nakayama_elim_aux m n a 0 m.zero_mem hall' with ⟨y, hym, hyeq⟩
      have h1y : 1 - y = 0 := by
        apply hAnn
        intro x hx
        rcases hx with ⟨c, rfl⟩
        rw [finSum_mul_left (R := R)]
        rw [finSum_congr (R := R) (g := fun _ => (0 : R)) (fun i => by
          rw [← CommRing.mul_assoc, CommRing.mul_comm (1 - y) (c i),
              CommRing.mul_assoc, hyeq i, CommRing.mul_zero])]
        exact finSum_zero (R := R) n
      have h1eq : (1 : R) = y := CommRing.eq_of_sub_eq_zero h1y
      exact hm.1 (h1eq ▸ hym)
    rcases hexk with ⟨k, hk⟩
    -- For each i : Fin n, apply equational flatness of I to a i * a k + (-a k) * a i = 0
    have hpair : ∀ i : Fin n, ∃ (si ri : R), ¬ m.mem si ∧ si * a i = ri * a k := by
      intro i
      let r2 : Fin 2 → R := fun t => if t = 0 then a i else -a k
      let m2 : Fin 2 → I.asMod := fun t =>
        if t = 0 then ⟨a k, Ideal.mem_span_gen a k⟩ else ⟨a i, Ideal.mem_span_gen a i⟩
      have hrel : finSum (R := R) (fun t : Fin 2 => RMod.smul (r2 t) (m2 t)) = 0 := by
        apply Subtype.ext
        simp only [finSum, r2, m2]
        change a i * a k + ((-a k) * a i + 0) = 0
        rw [CommRing.add_zero, CommRing.neg_mul, CommRing.mul_comm (a k) (a i),
            CommRing.add_right_neg]
      rcases hFlat 2 r2 m2 hrel with ⟨p, u, c, hmu, hrc⟩
      have hak : a k = finSum (R := R) (fun j : Fin p => c 0 j * (u j).1) := by
        have h0 := congrArg Subtype.val (hmu 0)
        simp only [m2, ↓reduceIte] at h0
        -- Convert finSum on I.asMod to finSum on R
        have hval : ∀ (q : Nat) (f : Fin q → I.asMod),
            (finSum (R := R) f).1 = finSum (R := R) (fun j => (f j).1) := by
          intro q f
          induction q with
          | zero => rfl
          | succ l ihl =>
            simp only [finSum]
            exact congrArg ((f ⟨0, Nat.zero_lt_succ l⟩).1 + ·) (ihl (fun j => f j.succ))
        rw [hval] at h0
        exact h0
      have hexj : ∃ j : Fin p, ¬ m.mem (c 0 j) := by
        apply Classical.byContradiction
        intro hallm
        have hcm : ∀ j : Fin p, m.mem (c 0 j) := fun j => by
          apply Classical.byContradiction
          intro hnj; exact hallm ⟨j, hnj⟩
        -- Express each (u j).1 as ∑_l d j l * a l
        let d : Fin p → Fin n → R := fun j => Classical.choose (u j).2
        have hd : ∀ j, (u j).1 = finSum (R := R) (fun l => d j l * a l) :=
          fun j => Classical.choose_spec (u j).2
        apply hk
        refine ⟨fun l => finSum (R := R) (fun j => c 0 j * d j l), fun l =>
          m.finSum_mem (fun j => by rw [CommRing.mul_comm]; exact m.smul_mem (d j l) (hcm j)), ?_⟩
        rw [hak]
        calc finSum (R := R) (fun j => c 0 j * (u j).1)
            = finSum (R := R) (fun j => finSum (R := R) (fun l => (c 0 j * d j l) * a l)) := by
              apply finSum_congr (R := R)
              intro j
              rw [hd j, finSum_mul_left (R := R)]
              exact finSum_congr (R := R) (fun l => (CommRing.mul_assoc _ _ _).symm)
          _ = finSum (R := R) (fun l => finSum (R := R) (fun j => (c 0 j * d j l) * a l)) :=
              finSum_comm (R := R) _
          _ = finSum (R := R) (fun l => finSum (R := R) (fun j => c 0 j * d j l) * a l) :=
              finSum_congr (R := R) (fun l => (finSum_mul_right (R := R) _ _).symm)
      rcases hexj with ⟨j₀, hj₀⟩
      have heq0 := hrc j₀
      simp only [finSum, r2] at heq0
      change a i * c 0 j₀ + ((-a k) * c 1 j₀ + 0) = 0 at heq0
      rw [CommRing.add_zero, CommRing.neg_mul] at heq0
      have hcomm : c 0 j₀ * a i = c 1 j₀ * a k := by
        have hsub : a i * c 0 j₀ - a k * c 1 j₀ = 0 := heq0
        have heq := CommRing.eq_of_sub_eq_zero hsub
        rw [CommRing.mul_comm (c 0 j₀), CommRing.mul_comm (c 1 j₀)]
        exact heq
      exact ⟨c 0 j₀, c 1 j₀, hj₀, hcomm⟩
    let sArr : Fin n → R := fun i => Classical.choose (hpair i)
    let rArr : Fin n → R := fun i => Classical.choose (Classical.choose_spec (hpair i))
    have hsNotMem : ∀ i, ¬ m.mem (sArr i) :=
      fun i => (Classical.choose_spec (Classical.choose_spec (hpair i))).1
    have hsrEq : ∀ i, sArr i * a i = rArr i * a k :=
      fun i => (Classical.choose_spec (Classical.choose_spec (hpair i))).2
    let s : R := prodFin sArr
    let pArr : Fin n → R := fun i => Classical.choose (exists_factor_prodFin sArr i)
    have hpEq : ∀ i, s = pArr i * sArr i := fun i => Classical.choose_spec (exists_factor_prodFin sArr i)
    refine ⟨s, k, fun i => pArr i * rArr i, prodFin_not_mem_maximal hm sArr hsNotMem, ?_⟩
    intro i
    calc s * a i = (pArr i * sArr i) * a i := congrArg (· * a i) (hpEq i)
      _ = pArr i * (sArr i * a i) := CommRing.mul_assoc _ _ _
      _ = pArr i * (rArr i * a k) := congrArg (pArr i * ·) (hsrEq i)
      _ = (pArr i * rArr i) * a k := (CommRing.mul_assoc _ _ _).symm
  -- Step 2: For each maximal ideal m, construct s_m ∉ m, k_m, ψ_m : I →ₗ R with ψ_m(z) * a k_m = s_m^2 * z
  have hmap : ∀ m : Ideal R, m.IsMaximal →
      ∃ (s : R) (k : Fin n) (ψ : LinearMap R I.asMod R),
        ¬ m.mem s ∧ ∀ z : I.asMod, ψ.toFun z * a k = (s * s) * z.1 := by
    intro m hm
    rcases hloc m hm with ⟨s, k, b, hsm, hsb⟩
    have hkill : ∀ x : R, x * a k = 0 → s * x = 0 := by
      intro x hx
      apply hAnn
      intro z hz
      rcases hz with ⟨c, rfl⟩
      rw [finSum_mul_left (R := R)]
      rw [finSum_congr (R := R) (g := fun _ => (0 : R)) (fun i => by
        calc (s * x) * (c i * a i)
            = c i * (x * (s * a i)) := by
              rw [CommRing.mul_comm (s * x), CommRing.mul_assoc,
                  ← CommRing.mul_assoc (a i), CommRing.mul_comm (a i) s,
                  CommRing.mul_comm (s * a i) x]
          _ = c i * (x * (b i * a k)) := by rw [hsb i]
          _ = c i * (b i * (x * a k)) := by
              rw [← CommRing.mul_assoc x (b i), CommRing.mul_comm x (b i), CommRing.mul_assoc]
          _ = 0 := by rw [hx, CommRing.mul_zero, CommRing.mul_zero])]
      exact finSum_zero (R := R) n
    have hwd : ∀ c d : Fin n → R,
        finSum (R := R) (fun i => c i * a i) = finSum (R := R) (fun i => d i * a i) →
        s * finSum (R := R) (fun i => c i * b i) = s * finSum (R := R) (fun i => d i * b i) := by
      intro c d hcd
      apply CommRing.eq_of_sub_eq_zero
      rw [← CommRing.mul_sub]
      apply hkill
      rw [CommRing.sub_mul, finSum_mul_right (R := R), finSum_mul_right (R := R)]
      have hterm : ∀ f : Fin n → R,
          finSum (R := R) (fun i => f i * b i * a k) = s * finSum (R := R) (fun i => f i * a i) := by
        intro f
        rw [finSum_mul_left (R := R)]
        exact finSum_congr (R := R) (fun i => by
          rw [CommRing.mul_assoc, ← hsb i, ← CommRing.mul_assoc,
              CommRing.mul_comm (f i) s, CommRing.mul_assoc])
      rw [hterm c, hterm d, hcd, CommRing.sub_self]
    let ψFun : I.asMod → R := fun z => s * finSum (R := R) (fun i => Classical.choose z.2 i * b i)
    have hψ_eval : ∀ (z : I.asMod) (c : Fin n → R),
        z.1 = finSum (R := R) (fun i => c i * a i) →
        ψFun z = s * finSum (R := R) (fun i => c i * b i) := by
      intro z c hc
      exact hwd (Classical.choose z.2) c ((Classical.choose_spec z.2).symm.trans hc)
    refine ⟨s, k, {
      toFun := ψFun
      map_add := fun x y => by
        let cx := Classical.choose x.2
        let cy := Classical.choose y.2
        have hcx : x.1 = finSum (R := R) (fun i => cx i * a i) := Classical.choose_spec x.2
        have hcy : y.1 = finSum (R := R) (fun i => cy i * a i) := Classical.choose_spec y.2
        have hxy : (x + y).1 = finSum (R := R) (fun i => (cx i + cy i) * a i) := by
          change x.1 + y.1 = _
          rw [hcx, hcy, ← finSum_add (R := R)]
          exact finSum_congr (R := R) (fun i => (CommRing.right_distrib _ _ _).symm)
        rw [hψ_eval (x + y) (fun i => cx i + cy i) hxy]
        rw [finSum_congr (R := R) (fun i => CommRing.right_distrib (cx i) (cy i) (b i)),
            finSum_add (R := R), CommRing.left_distrib]
      map_smul := fun r x => by
        let cx := Classical.choose x.2
        have hcx : x.1 = finSum (R := R) (fun i => cx i * a i) := Classical.choose_spec x.2
        have hrx : (RMod.smul r x).1 = finSum (R := R) (fun i => (r * cx i) * a i) := by
          change r * x.1 = _
          rw [hcx, finSum_mul_left (R := R)]
          exact finSum_congr (R := R) (fun i => (CommRing.mul_assoc _ _ _).symm)
        rw [hψ_eval (RMod.smul r x) (fun i => r * cx i) hrx]
        change s * finSum (R := R) (fun i => (r * cx i) * b i) =
               r * (s * finSum (R := R) (fun i => cx i * b i))
        rw [finSum_congr (R := R) (fun i => CommRing.mul_assoc r (cx i) (b i)),
            ← finSum_mul_left (R := R), ← CommRing.mul_assoc, CommRing.mul_comm s r,
            CommRing.mul_assoc]
    }, hsm, fun z => ?_⟩
    let c := Classical.choose z.2
    have hc : z.1 = finSum (R := R) (fun i => c i * a i) := Classical.choose_spec z.2
    calc ψFun z * a k
        = (s * finSum (R := R) (fun i => c i * b i)) * a k := rfl
      _ = s * (finSum (R := R) (fun i => c i * b i) * a k) := CommRing.mul_assoc _ _ _
      _ = s * finSum (R := R) (fun i => c i * (b i * a k)) := by
          rw [finSum_mul_right (R := R)]
          congr 1
          exact finSum_congr (R := R) (fun i => CommRing.mul_assoc _ _ _)
      _ = s * finSum (R := R) (fun i => s * (c i * a i)) := by
          congr 1
          exact finSum_congr (R := R) (fun i => by
            rw [← hsb i, ← CommRing.mul_assoc, CommRing.mul_comm (c i) s, CommRing.mul_assoc])
      _ = (s * s) * z.1 := by
          rw [← finSum_mul_left (R := R), ← CommRing.mul_assoc, ← hc]
  -- Step 3: Ideal J of all R-linear combinations of elements t satisfying Good t
  let Good (t : R) : Prop :=
    ∃ (k : Fin n) (ψ : LinearMap R I.asMod R), ∀ z : I.asMod, ψ.toFun z * a k = t * z.1
  -- Define J as the smallest ideal containing all t with Good t? Even better:
  -- directly use an inductive predicate or finSum_append!
  have hGood_add : ∀ {t1 t2 : R},
      (∃ (p : Nat) (x : Fin p → I.asMod) (φ : Fin p → LinearMap R I.asMod R),
        ∀ z : I.asMod, t1 * z.1 = finSum (R := R) (fun j => (φ j).toFun z * (x j).1)) →
      (∃ (q : Nat) (y : Fin q → I.asMod) (ψ : Fin q → LinearMap R I.asMod R),
        ∀ z : I.asMod, t2 * z.1 = finSum (R := R) (fun j => (ψ j).toFun z * (y j).1)) →
      (∃ (r : Nat) (w : Fin r → I.asMod) (θ : Fin r → LinearMap R I.asMod R),
        ∀ z : I.asMod, (t1 + t2) * z.1 = finSum (R := R) (fun j => (θ j).toFun z * (w j).1)) := by
    intro t1 t2 ⟨p, x, φ, hp⟩ ⟨q, y, ψ, hq⟩
    -- Induction on p to prepend x, φ to y, ψ!
    induction p generalizing t1 with
    | zero =>
      refine ⟨q, y, ψ, fun z => ?_⟩
      have ht1 : t1 * z.1 = 0 := hp z
      rw [CommRing.right_distrib, ht1, CommRing.zero_add]
      exact hq z
    | succ l ih =>
      let t1' : R := t1
      -- Actually, even simpler: prove a general finSum_append on Nat!
      refine ⟨(l + 1) + q, ?_, ?_, ?_⟩
      · exact fun j => if h : j.val < l + 1 then x ⟨j.val, h⟩ else y ⟨j.val - (l + 1), by omega⟩
      · exact fun j => if h : j.val < l + 1 then φ ⟨j.val, h⟩ else ψ ⟨j.val - (l + 1), by omega⟩
      · intro z
        rw [CommRing.right_distrib, hp z, hq z]
        -- Helper: split finSum over (m + q)
        have hsplit : ∀ (m : Nat) (f : Fin m → R) (g : Fin q → R),
            finSum (R := R) f + finSum (R := R) g =
            finSum (R := R) (fun j : Fin (m + q) =>
              if h : j.val < m then f ⟨j.val, h⟩ else g ⟨j.val - m, by omega⟩) := by
          intro m
          induction m with
          | zero =>
            intro f g
            simp only [finSum, CommRing.zero_add]
            have hcast : ∀ (a b : Nat) (hab : a = b) (fa : Fin a → R) (fb : Fin b → R),
                (∀ i : Fin a, fa i = fb ⟨i.val, hab ▸ i.isLt⟩) →
                finSum (R := R) fa = finSum (R := R) fb := by
              intro a b hab
              cases hab
              intro fa fb hh
              exact finSum_congr (R := R) hh
            exact (hcast (0 + q) q (Nat.zero_add q) _ g (fun i => by
              have hnot : ¬ i.val < 0 := Nat.not_lt_zero _
              simp [hnot])).symm
          | succ m' ihm =>
            intro f g
            -- (m' + 1) + q = (m' + q) + 1
            have hcast : ∀ (a b : Nat) (hab : a = b) (fa : Fin a → R) (fb : Fin b → R),
                (∀ i : Fin a, fa i = fb ⟨i.val, hab ▸ i.isLt⟩) →
                finSum (R := R) fa = finSum (R := R) fb := by
              intro a b hab
              cases hab
              intro fa fb hh
              exact finSum_congr (R := R) hh
            have hstep :
                finSum (R := R) (fun j : Fin ((m' + 1) + q) =>
                  if h : j.val < m' + 1 then f ⟨j.val, h⟩ else g ⟨j.val - (m' + 1), by omega⟩) =
                finSum (R := R) (fun j : Fin ((m' + q) + 1) =>
                  if h : j.val < m' + 1 then f ⟨j.val, h⟩ else g ⟨j.val - (m' + 1), by omega⟩) :=
              hcast ((m' + 1) + q) ((m' + q) + 1) (by omega) _ _ (fun i => rfl)
            rw [hstep]
            simp only [finSum]
            rw [CommRing.add_assoc]
            have h0 : (if h : (0 : Nat) < m' + 1 then f ⟨0, h⟩ else g ⟨0 - (m' + 1), by omega⟩) =
                      f ⟨0, Nat.zero_lt_succ m'⟩ := by simp
            rw [h0]
            congr 1
            rw [ihm (fun i => f i.succ) g]
            apply finSum_congr (R := R)
            intro j
            by_cases hj : j.val < m'
            · simp [hj]
            · have hj1 : ¬ j.succ.val < m' + 1 := fun h => hj (Nat.lt_of_succ_lt_succ h)
              have hsub : j.succ.val - (m' + 1) = j.val - m' := Nat.succ_sub_succ j.val m'
              simp only [hj, hj1, ↓reduceDIte]
              exact congrArg g (Fin.ext hsub.symm)
        rw [hsplit (l + 1) (fun j => (φ j).toFun z * (x j).1) (fun j => (ψ j).toFun z * (y j).1)]
        apply finSum_congr (R := R)
        intro j
        by_cases h : j.val < l + 1
        · simp [h]
        · simp [h]
  let J : Ideal R := {
    mem := fun t => ∃ (p : Nat) (x : Fin p → I.asMod) (φ : Fin p → LinearMap R I.asMod R),
      ∀ z : I.asMod, t * z.1 = finSum (R := R) (fun j => (φ j).toFun z * (x j).1)
    zero_mem := ⟨0, Fin.elim0, Fin.elim0, fun z => by
      simp only [finSum]
      exact CommRing.zero_mul z.1⟩
    add_mem := fun h1 h2 => hGood_add h1 h2
    smul_mem := by
      rintro r t ⟨p, x, φ, ht⟩
      refine ⟨p, x, fun j => {
        toFun := fun z => r * (φ j).toFun z
        map_add := fun z1 z2 => by rw [(φ j).map_add, CommRing.left_distrib]
        map_smul := fun s z => by
          rw [(φ j).map_smul]
          change r * (s * (φ j).toFun z) = s * (r * (φ j).toFun z)
          rw [← CommRing.mul_assoc, CommRing.mul_comm r s, CommRing.mul_assoc]
      }, fun z => ?_⟩
      rw [CommRing.mul_assoc, ht z, finSum_mul_left (R := R)]
      exact finSum_congr (R := R) (fun j => (CommRing.mul_assoc _ _ _).symm)
  }
  have hJ1 : J.mem 1 := by
    apply Classical.byContradiction
    intro hnot1
    rcases Ideal.exists_maximal_ideal_ge J hnot1 with ⟨m, hm, hJm⟩
    rcases hmap m hm with ⟨s, k, ψ, hsm, hψ⟩
    have hs2J : J.mem (s * s) := by
      refine ⟨1, fun _ => ⟨a k, Ideal.mem_span_gen a k⟩, fun _ => ψ, fun z => ?_⟩
      simp only [finSum]
      rw [CommRing.add_zero]
      exact (hψ z).symm
    have hs2m : m.mem (s * s) := hJm (s * s) hs2J
    rcases hm.prime hs2m with hs | hs <;> exact hsm hs
  rcases hJ1 with ⟨p, x, φ, h1⟩
  refine ⟨p, x, φ, fun z => ?_⟩
  apply Subtype.ext
  have hval : ∀ (q : Nat) (f : Fin q → I.asMod),
      (finSum (R := R) f).1 = finSum (R := R) (fun j => (f j).1) := by
    intro q f
    induction q with
    | zero => rfl
    | succ l ihl =>
      simp only [finSum]
      exact congrArg ((f ⟨0, Nat.zero_lt_succ l⟩).1 + ·) (ihl (fun j => f j.succ))
  rw [hval]
  have hz := h1 z
  rw [CommRing.one_mul] at hz
  exact hz

end FlatIdealProj

/-! ## 6. Construction of the Ring of Quotients R_tau = colim_{I ∈ F} Hom_R(I, R) -/

section RingOfQuotientsSec

variable {R : Type u} [CommRing R]

structure PreQuot (F : GabrielFilter R) where
  I : Ideal R
  hI : F.mem I
  f : LinearMap R I.asMod R

namespace PreQuot

variable {F : GabrielFilter R}

def Rel (p q : PreQuot F) : Prop :=
  ∀ (x : R) (hx1 : p.I.mem x) (hx2 : q.I.mem x), p.f.toFun ⟨x, hx1⟩ = q.f.toFun ⟨x, hx2⟩

theorem rel_refl (p : PreQuot F) : Rel p p := fun _ _ _ => rfl

theorem rel_symm {p q : PreQuot F} (h : Rel p q) : Rel q p :=
  fun x hx2 hx1 => (h x hx1 hx2).symm

theorem rel_of_subideal (hR : IsTorsionFree F R) {p q : PreQuot F}
    (K : Ideal R) (hK : F.mem K) (hKp : Ideal.le K p.I) (hKq : Ideal.le K q.I)
    (heq : ∀ (x : R) (hx : K.mem x), p.f.toFun ⟨x, hKp x hx⟩ = q.f.toFun ⟨x, hKq x hx⟩) :
    Rel p q := by
  intro x hx1 hx2
  apply CommRing.eq_of_sub_eq_zero
  apply hR (p.f.toFun ⟨x, hx1⟩ - q.f.toFun ⟨x, hx2⟩) K hK
  intro k hk
  change k * (p.f.toFun ⟨x, hx1⟩ - q.f.toFun ⟨x, hx2⟩) = 0
  rw [CommRing.mul_sub]
  have hp : k * p.f.toFun ⟨x, hx1⟩ = x * p.f.toFun ⟨k, hKp k hk⟩ := by
    have h1 := (p.f.map_smul k ⟨x, hx1⟩).symm
    have h2 := (p.f.map_smul x ⟨k, hKp k hk⟩).symm
    have h3 : (RMod.smul k (⟨x, hx1⟩ : p.I.asMod)) = RMod.smul x (⟨k, hKp k hk⟩ : p.I.asMod) :=
      Subtype.ext (CommRing.mul_comm k x)
    exact h1.trans ((congrArg p.f.toFun h3).trans h2.symm)
  have hq : k * q.f.toFun ⟨x, hx2⟩ = x * q.f.toFun ⟨k, hKq k hk⟩ := by
    have h1 := (q.f.map_smul k ⟨x, hx2⟩).symm
    have h2 := (q.f.map_smul x ⟨k, hKq k hk⟩).symm
    have h3 : (RMod.smul k (⟨x, hx2⟩ : q.I.asMod)) = RMod.smul x (⟨k, hKq k hk⟩ : q.I.asMod) :=
      Subtype.ext (CommRing.mul_comm k x)
    exact h1.trans ((congrArg q.f.toFun h3).trans h2.symm)
  rw [hp, hq, heq k hk, CommRing.sub_self]

theorem rel_trans (hR : IsTorsionFree F R) {p q r : PreQuot F}
    (hpq : Rel p q) (hqr : Rel q r) : Rel p r := by
  let K := Ideal.inter (Ideal.inter p.I q.I) r.I
  have hK : F.mem K := F.inter_mem (F.inter_mem p.hI q.hI) r.hI
  exact rel_of_subideal hR K hK (fun _ h => h.1.1) (fun _ h => h.2)
    (fun x hx => (hpq x hx.1.1 hx.1.2).trans (hqr x hx.1.2 hx.2))

def zero : PreQuot F where
  I := Ideal.top
  hI := F.top_mem
  f := {
    toFun := fun _ => 0
    map_add := fun _ _ => (CommRing.zero_add 0).symm
    map_smul := fun r _ => (CommRing.mul_zero r).symm
  }

def one : PreQuot F where
  I := Ideal.top
  hI := F.top_mem
  f := {
    toFun := fun x => x.1
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }

def ofRing (r : R) : PreQuot F where
  I := Ideal.top
  hI := F.top_mem
  f := {
    toFun := fun x => r * x.1
    map_add := fun x y => CommRing.left_distrib r x.1 y.1
    map_smul := fun s x => by
      change r * (s * x.1) = s * (r * x.1)
      rw [← CommRing.mul_assoc, CommRing.mul_comm r s, CommRing.mul_assoc]
  }

def add (p q : PreQuot F) : PreQuot F where
  I := Ideal.inter p.I q.I
  hI := F.inter_mem p.hI q.hI
  f := {
    toFun := fun x => p.f.toFun ⟨x.1, x.2.1⟩ + q.f.toFun ⟨x.1, x.2.2⟩
    map_add := fun x y => by
      have hp := p.f.map_add ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
      have hq := q.f.map_add ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩
      change p.f.toFun (⟨x.1, x.2.1⟩ + ⟨y.1, y.2.1⟩) +
             q.f.toFun (⟨x.1, x.2.2⟩ + ⟨y.1, y.2.2⟩) = _
      rw [hp, hq]
      rw [CommRing.add_assoc, ← CommRing.add_assoc (p.f.toFun ⟨y.1, y.2.1⟩),
          CommRing.add_comm (p.f.toFun ⟨y.1, y.2.1⟩) (q.f.toFun ⟨x.1, x.2.2⟩),
          CommRing.add_assoc (q.f.toFun ⟨x.1, x.2.2⟩), ← CommRing.add_assoc]
    map_smul := fun r x => by
      have hp := p.f.map_smul r ⟨x.1, x.2.1⟩
      have hq := q.f.map_smul r ⟨x.1, x.2.2⟩
      change p.f.toFun (RMod.smul r ⟨x.1, x.2.1⟩) + q.f.toFun (RMod.smul r ⟨x.1, x.2.2⟩) =
             r * (p.f.toFun ⟨x.1, x.2.1⟩ + q.f.toFun ⟨x.1, x.2.2⟩)
      rw [hp, hq, CommRing.left_distrib]
      rfl
  }

def neg (p : PreQuot F) : PreQuot F where
  I := p.I
  hI := p.hI
  f := {
    toFun := fun x => -(p.f.toFun x)
    map_add := fun x y => by rw [p.f.map_add, CommRing.neg_add]
    map_smul := fun r x => by
      rw [p.f.map_smul]
      change -(r * p.f.toFun x) = r * -(p.f.toFun x)
      exact (CommRing.mul_neg r (p.f.toFun x)).symm
  }

def mulIdeal (p q : PreQuot F) : Ideal R where
  mem x := ∃ hx : q.I.mem x, p.I.mem (q.f.toFun ⟨x, hx⟩)
  zero_mem := ⟨q.I.zero_mem, by
    change p.I.mem (q.f.toFun (0 : q.I.asMod))
    rw [q.f.map_zero]
    exact p.I.zero_mem⟩
  add_mem := by
    rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
    refine ⟨q.I.add_mem ha hb, ?_⟩
    change p.I.mem (q.f.toFun (⟨a, ha⟩ + ⟨b, hb⟩))
    rw [q.f.map_add]
    exact p.I.add_mem hfa hfb
  smul_mem := by
    rintro r a ⟨ha, hfa⟩
    refine ⟨q.I.smul_mem r ha, ?_⟩
    change p.I.mem (q.f.toFun (RMod.smul r ⟨a, ha⟩))
    rw [q.f.map_smul]
    exact p.I.smul_mem r hfa

theorem mulIdeal_mem (p q : PreQuot F) : F.mem (mulIdeal p q) := by
  apply F.trans q.hI
  intro a ha
  apply F.upward p.hI
  intro r hr
  refine ⟨q.I.smul_mem r ha, ?_⟩
  change p.I.mem (q.f.toFun (RMod.smul r ⟨a, ha⟩))
  rw [q.f.map_smul]
  change p.I.mem (r * q.f.toFun ⟨a, ha⟩)
  rw [CommRing.mul_comm]
  exact p.I.smul_mem (q.f.toFun ⟨a, ha⟩) hr

def mul (p q : PreQuot F) : PreQuot F where
  I := mulIdeal p q
  hI := mulIdeal_mem p q
  f := {
    toFun := fun x => p.f.toFun ⟨q.f.toFun ⟨x.1, x.2.1⟩, x.2.2⟩
    map_add := fun x y => by
      have h1 : (⟨q.f.toFun ⟨(x + y).1, (x + y).2.1⟩, (x + y).2.2⟩ : p.I.asMod) =
                (⟨q.f.toFun ⟨x.1, x.2.1⟩, x.2.2⟩ : p.I.asMod) + ⟨q.f.toFun ⟨y.1, y.2.1⟩, y.2.2⟩ := by
        apply Subtype.ext
        exact q.f.map_add ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
      rw [h1, p.f.map_add]
    map_smul := fun r x => by
      have h1 : (⟨q.f.toFun ⟨(RMod.smul r x).1, (RMod.smul r x).2.1⟩, (RMod.smul r x).2.2⟩ : p.I.asMod) =
                RMod.smul r (⟨q.f.toFun ⟨x.1, x.2.1⟩, x.2.2⟩ : p.I.asMod) := by
        apply Subtype.ext
        exact q.f.map_smul r ⟨x.1, x.2.1⟩
      rw [h1, p.f.map_smul]
  }

/-- Product ideal I * J is in F whenever I, J ∈ F. -/
private def prodIdeal (I J : Ideal R) : Ideal R where
  mem x := ∃ (n : Nat) (a b : Fin n → R),
    (∀ i, I.mem (a i)) ∧ (∀ i, J.mem (b i)) ∧ x = finSum (R := R) (fun i => a i * b i)
  zero_mem := ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, rfl⟩
  add_mem := by
    rintro _ _ ⟨n1, a1, b1, ha1, hb1, rfl⟩ ⟨n2, a2, b2, ha2, hb2, rfl⟩
    -- Use simple induction or Fin (n1 + n2)
    have hsplit : ∀ (m : Nat) (f : Fin m → R) (g : Fin n2 → R),
        finSum (R := R) f + finSum (R := R) g =
        finSum (R := R) (fun j : Fin (m + n2) =>
          if h : j.val < m then f ⟨j.val, h⟩ else g ⟨j.val - m, by omega⟩) := by
      intro m
      induction m with
      | zero =>
        intro f g
        simp only [finSum, CommRing.zero_add]
        have hcast : ∀ (u1 u2 : Nat) (hu : u1 = u2) (fa : Fin u1 → R) (fb : Fin u2 → R),
            (∀ i : Fin u1, fa i = fb ⟨i.val, hu ▸ i.isLt⟩) →
            finSum (R := R) fa = finSum (R := R) fb := by
          intro u1 u2 hu; cases hu; intro fa fb hh; exact finSum_congr (R := R) hh
        exact (hcast (0 + n2) n2 (Nat.zero_add n2) _ g (fun i => by
          have hnot : ¬ i.val < 0 := Nat.not_lt_zero _
          simp [hnot])).symm
      | succ m' ihm =>
        intro f g
        have hcast : ∀ (u1 u2 : Nat) (hu : u1 = u2) (fa : Fin u1 → R) (fb : Fin u2 → R),
            (∀ i : Fin u1, fa i = fb ⟨i.val, hu ▸ i.isLt⟩) →
            finSum (R := R) fa = finSum (R := R) fb := by
          intro u1 u2 hu; cases hu; intro fa fb hh; exact finSum_congr (R := R) hh
        have hstep :
            finSum (R := R) (fun j : Fin ((m' + 1) + n2) =>
              if h : j.val < m' + 1 then f ⟨j.val, h⟩ else g ⟨j.val - (m' + 1), by omega⟩) =
            finSum (R := R) (fun j : Fin ((m' + n2) + 1) =>
              if h : j.val < m' + 1 then f ⟨j.val, h⟩ else g ⟨j.val - (m' + 1), by omega⟩) :=
          hcast ((m' + 1) + n2) ((m' + n2) + 1) (by omega) _ _ (fun _ => rfl)
        rw [hstep]
        simp only [finSum]
        rw [CommRing.add_assoc]
        have h0 : (if h : (0 : Nat) < m' + 1 then f ⟨0, h⟩ else g ⟨0 - (m' + 1), by omega⟩) =
                  f ⟨0, Nat.zero_lt_succ m'⟩ := by simp
        rw [h0]
        congr 1
        rw [ihm (fun i => f i.succ) g]
        apply finSum_congr (R := R)
        intro j
        by_cases hj : j.val < m'
        · simp [hj]
        · have hj1 : ¬ j.succ.val < m' + 1 := fun h => hj (Nat.lt_of_succ_lt_succ h)
          have hsub : j.succ.val - (m' + 1) = j.val - m' := Nat.succ_sub_succ j.val m'
          simp only [hj, hj1, ↓reduceDIte]
          exact congrArg g (Fin.ext hsub.symm)
    refine ⟨n1 + n2,
      fun j => if h : j.val < n1 then a1 ⟨j.val, h⟩ else a2 ⟨j.val - n1, by omega⟩,
      fun j => if h : j.val < n1 then b1 ⟨j.val, h⟩ else b2 ⟨j.val - n1, by omega⟩,
      fun j => by by_cases h : j.val < n1 <;> simp [h, ha1, ha2],
      fun j => by by_cases h : j.val < n1 <;> simp [h, hb1, hb2], ?_⟩
    rw [hsplit n1 (fun i => a1 i * b1 i) (fun i => a2 i * b2 i)]
    apply finSum_congr (R := R)
    intro j
    by_cases h : j.val < n1 <;> simp [h]
  smul_mem := by
    rintro r _ ⟨n, a, b, ha, hb, rfl⟩
    refine ⟨n, fun i => r * a i, b, fun i => I.smul_mem r (ha i), hb, ?_⟩
    rw [finSum_mul_left (R := R)]
    exact finSum_congr (R := R) (fun i => (CommRing.mul_assoc _ _ _).symm)

private theorem prodIdeal_mem {I J : Ideal R} (hI : F.mem I) (hJ : F.mem J) :
    F.mem (prodIdeal I J) := by
  apply F.trans hJ
  intro b hb
  apply F.upward hI
  intro a ha
  refine ⟨1, fun _ => a, fun _ => b, fun _ => ha, fun _ => hb, ?_⟩
  simp only [finSum]
  rw [CommRing.add_zero]

theorem mul_comm_rel (hR : IsTorsionFree F R) (p q : PreQuot F) :
    Rel (mul p q) (mul q p) := by
  let K := prodIdeal p.I q.I
  have hK : F.mem K := prodIdeal_mem p.hI q.hI
  have hK1 : Ideal.le K (mulIdeal p q) := by
    rintro _ ⟨n, a, b, ha, hb, rfl⟩
    apply (mulIdeal p q).finSum_mem
    intro i
    refine ⟨q.I.smul_mem (a i) (hb i), ?_⟩
    change p.I.mem (q.f.toFun (RMod.smul (a i) ⟨b i, hb i⟩))
    rw [q.f.map_smul]
    change p.I.mem (a i * q.f.toFun ⟨b i, hb i⟩)
    rw [CommRing.mul_comm]
    exact p.I.smul_mem _ (ha i)
  have hK2 : Ideal.le K (mulIdeal q p) := by
    rintro _ ⟨n, a, b, ha, hb, rfl⟩
    apply (mulIdeal q p).finSum_mem
    intro i
    have hba : p.I.mem (a i * b i) := by rw [CommRing.mul_comm]; exact p.I.smul_mem (b i) (ha i)
    refine ⟨hba, ?_⟩
    have h1 : (⟨a i * b i, hba⟩ : p.I.asMod) = RMod.smul (b i) ⟨a i, ha i⟩ :=
      Subtype.ext (CommRing.mul_comm (a i) (b i))
    rw [h1, p.f.map_smul]
    change q.I.mem (b i * p.f.toFun ⟨a i, ha i⟩)
    rw [CommRing.mul_comm]
    exact q.I.smul_mem _ (hb i)
  apply rel_of_subideal hR K hK hK1 hK2
  rintro _ ⟨n, a, b, ha, hb, rfl⟩
  have hsum1 : (mul p q).f.toFun ⟨finSum (R := R) (fun i => a i * b i), hK1 _ ⟨n, a, b, ha, hb, rfl⟩⟩ =
               finSum (R := R) (fun i => p.f.toFun ⟨a i, ha i⟩ * q.f.toFun ⟨b i, hb i⟩) := by
    have hval : (⟨finSum (R := R) (fun i => a i * b i), hK1 _ ⟨n, a, b, ha, hb, rfl⟩⟩ : (mul p q).I.asMod) =
                finSum (R := R) (fun i => ⟨a i * b i, hK1 _ ⟨1, fun _ => a i, fun _ => b i,
                  fun _ => ha i, fun _ => hb i, by simp only [finSum]; rw [CommRing.add_zero]⟩⟩) := by
      apply Subtype.ext
      have hfold : ∀ (m : Nat) (g : Fin m → (mul p q).I.asMod),
          (finSum (R := R) g).1 = finSum (R := R) (fun i => (g i).1) := by
        intro m g; induction m with
        | zero => rfl
        | succ l ihl => simp only [finSum]; exact congrArg ((g ⟨0, Nat.zero_lt_succ l⟩).1 + ·) (ihl _)
      rw [hfold]
    rw [hval, finSum_map (R := R) (mul p q).f]
    apply finSum_congr (R := R)
    intro i
    change p.f.toFun ⟨q.f.toFun ⟨a i * b i, _⟩, _⟩ = _
    have hq1 : q.f.toFun ⟨a i * b i, q.I.smul_mem (a i) (hb i)⟩ =
               a i * q.f.toFun ⟨b i, hb i⟩ := q.f.map_smul (a i) ⟨b i, hb i⟩
    have hmem_p : p.I.mem (q.f.toFun ⟨a i * b i, q.I.smul_mem (a i) (hb i)⟩) := by
      rw [hq1, CommRing.mul_comm]
      exact p.I.smul_mem _ (ha i)
    have hp1 : (⟨q.f.toFun ⟨a i * b i, q.I.smul_mem (a i) (hb i)⟩, hmem_p⟩ : p.I.asMod) =
               RMod.smul (q.f.toFun ⟨b i, hb i⟩) ⟨a i, ha i⟩ := by
      apply Subtype.ext
      dsimp
      rw [hq1, CommRing.mul_comm]
      rfl
    change p.f.toFun ⟨q.f.toFun ⟨a i * b i, q.I.smul_mem (a i) (hb i)⟩, hmem_p⟩ = _
    rw [hp1, p.f.map_smul]
    change q.f.toFun ⟨b i, hb i⟩ * p.f.toFun ⟨a i, ha i⟩ = _
    exact CommRing.mul_comm _ _
  have hsum2 : (mul q p).f.toFun ⟨finSum (R := R) (fun i => a i * b i), hK2 _ ⟨n, a, b, ha, hb, rfl⟩⟩ =
               finSum (R := R) (fun i => p.f.toFun ⟨a i, ha i⟩ * q.f.toFun ⟨b i, hb i⟩) := by
    have hval : (⟨finSum (R := R) (fun i => a i * b i), hK2 _ ⟨n, a, b, ha, hb, rfl⟩⟩ : (mul q p).I.asMod) =
                finSum (R := R) (fun i => ⟨a i * b i, hK2 _ ⟨1, fun _ => a i, fun _ => b i,
                  fun _ => ha i, fun _ => hb i, by simp only [finSum]; rw [CommRing.add_zero]⟩⟩) := by
      apply Subtype.ext
      have hfold : ∀ (m : Nat) (g : Fin m → (mul q p).I.asMod),
          (finSum (R := R) g).1 = finSum (R := R) (fun i => (g i).1) := by
        intro m g; induction m with
        | zero => rfl
        | succ l ihl => simp only [finSum]; exact congrArg ((g ⟨0, Nat.zero_lt_succ l⟩).1 + ·) (ihl _)
      rw [hfold]
    rw [hval, finSum_map (R := R) (mul q p).f]
    apply finSum_congr (R := R)
    intro i
    change q.f.toFun ⟨p.f.toFun ⟨a i * b i, _⟩, _⟩ = _
    have hba : p.I.mem (a i * b i) := by rw [CommRing.mul_comm]; exact p.I.smul_mem (b i) (ha i)
    have hp1 : p.f.toFun ⟨a i * b i, hba⟩ = b i * p.f.toFun ⟨a i, ha i⟩ := by
      have h1 : (⟨a i * b i, hba⟩ : p.I.asMod) = RMod.smul (b i) ⟨a i, ha i⟩ :=
        Subtype.ext (CommRing.mul_comm (a i) (b i))
      rw [h1, p.f.map_smul]
      rfl
    have hmem_q : q.I.mem (p.f.toFun ⟨a i * b i, hba⟩) := by
      rw [hp1, CommRing.mul_comm]
      exact q.I.smul_mem _ (hb i)
    have hq1 : (⟨p.f.toFun ⟨a i * b i, hba⟩, hmem_q⟩ : q.I.asMod) =
               RMod.smul (p.f.toFun ⟨a i, ha i⟩) ⟨b i, hb i⟩ := by
      apply Subtype.ext
      dsimp
      rw [hp1, CommRing.mul_comm]
      rfl
    change q.f.toFun ⟨p.f.toFun ⟨a i * b i, hba⟩, hmem_q⟩ = _
    rw [hq1, q.f.map_smul]
    rfl
  exact hsum1.trans hsum2.symm

end PreQuot

/-- The ring of quotients R_tau = colim_{I ∈ F} Hom_R(I, R). -/
def RingOfQuotients (F : GabrielFilter R) : Type u :=
  Quot (PreQuot.Rel (F := F))

namespace RingOfQuotients

variable {F : GabrielFilter R}

private theorem sound {p q : PreQuot F} (h : PreQuot.Rel p q) :
    (Quot.mk _ p : RingOfQuotients F) = Quot.mk _ q :=
  Quot.sound h

private theorem exact (hR : IsTorsionFree F R) {p q : PreQuot F}
    (h : (Quot.mk _ p : RingOfQuotients F) = Quot.mk _ q) :
    PreQuot.Rel p q := by
  let S : Setoid (PreQuot F) :=
    ⟨PreQuot.Rel, ⟨PreQuot.rel_refl, PreQuot.rel_symm, PreQuot.rel_trans hR⟩⟩
  exact Quotient.exact (s := S) h

private def addQ :
    RingOfQuotients F → RingOfQuotients F → RingOfQuotients F :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk _ (PreQuot.add p q))
      (fun q1 q2 hq => sound (by
        intro x hx1 hx2
        change p.f.toFun ⟨x, hx1.1⟩ + q1.f.toFun ⟨x, hx1.2⟩ =
               p.f.toFun ⟨x, hx2.1⟩ + q2.f.toFun ⟨x, hx2.2⟩
        rw [hq x hx1.2 hx2.2])))
    (fun p1 p2 hp => funext (fun y => Quot.inductionOn y (fun q => sound (by
      intro x hx1 hx2
      change p1.f.toFun ⟨x, hx1.1⟩ + q.f.toFun ⟨x, hx1.2⟩ =
             p2.f.toFun ⟨x, hx2.1⟩ + q.f.toFun ⟨x, hx2.2⟩
      rw [hp x hx1.1 hx2.1]))))

private def negQ : RingOfQuotients F → RingOfQuotients F :=
  Quot.lift (fun p => Quot.mk _ (PreQuot.neg p))
    (fun _ _ hp => sound (fun x hx1 hx2 => congrArg (- ·) (hp x hx1 hx2)))

private def mulQ (hR : IsTorsionFree F R) :
    RingOfQuotients F → RingOfQuotients F → RingOfQuotients F :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk _ (PreQuot.mul p q))
      (fun q1 q2 hq => sound (by
        let K := Ideal.inter (PreQuot.mulIdeal p q1) (PreQuot.mulIdeal p q2)
        have hK : F.mem K := F.inter_mem (PreQuot.mulIdeal_mem p q1) (PreQuot.mulIdeal_mem p q2)
        apply PreQuot.rel_of_subideal hR K hK (fun _ h => h.1) (fun _ h => h.2)
        intro x hx
        have heq : (⟨q1.f.toFun ⟨x, hx.1.1⟩, hx.1.2⟩ : p.I.asMod) =
                   ⟨q2.f.toFun ⟨x, hx.2.1⟩, hx.2.2⟩ := Subtype.ext (hq x hx.1.1 hx.2.1)
        exact congrArg p.f.toFun heq)))
    (fun p1 p2 hp => funext (fun y => Quot.inductionOn y (fun q => sound (by
      let K := Ideal.inter (PreQuot.mulIdeal p1 q) (PreQuot.mulIdeal p2 q)
      have hK : F.mem K := F.inter_mem (PreQuot.mulIdeal_mem p1 q) (PreQuot.mulIdeal_mem p2 q)
      apply PreQuot.rel_of_subideal hR K hK (fun _ h => h.1) (fun _ h => h.2)
      intro x hx
      exact hp (q.f.toFun ⟨x, hx.1.1⟩) hx.1.2 hx.2.2))))

@[instance_reducible]
def commRing (hR : IsTorsionFree F R) : CommRing (RingOfQuotients F) where
  zero := Quot.mk _ PreQuot.zero
  one := Quot.mk _ PreQuot.one
  add := addQ
  neg := negQ
  mul := mulQ hR
  add_assoc a b c := by
    refine Quot.inductionOn a (fun p => Quot.inductionOn b (fun q => Quot.inductionOn c (fun r => ?_)))
    change Quot.mk _ (PreQuot.add (PreQuot.add p q) r) = Quot.mk _ (PreQuot.add p (PreQuot.add q r))
    apply sound
    intro x hx1 hx2
    exact CommRing.add_assoc _ _ _
  zero_add' a := by
    refine Quot.inductionOn a (fun p => ?_)
    change Quot.mk _ (PreQuot.add PreQuot.zero p) = Quot.mk _ p
    apply sound
    intro x hx1 hx2
    exact CommRing.zero_add _
  add_comm a b := by
    refine Quot.inductionOn a (fun p => Quot.inductionOn b (fun q => ?_))
    change Quot.mk _ (PreQuot.add p q) = Quot.mk _ (PreQuot.add q p)
    apply sound
    intro x hx1 hx2
    exact CommRing.add_comm _ _
  add_left_neg' a := by
    refine Quot.inductionOn a (fun p => ?_)
    change Quot.mk _ (PreQuot.add (PreQuot.neg p) p) = Quot.mk _ PreQuot.zero
    apply sound
    intro x hx1 hx2
    exact CommRing.add_left_neg _
  mul_assoc a b c := by
    refine Quot.inductionOn a (fun p => Quot.inductionOn b (fun q => Quot.inductionOn c (fun r => ?_)))
    change Quot.mk _ (PreQuot.mul (PreQuot.mul p q) r) = Quot.mk _ (PreQuot.mul p (PreQuot.mul q r))
    apply sound
    intro x hx1 hx2
    rfl
  one_mul' a := by
    refine Quot.inductionOn a (fun p => ?_)
    change Quot.mk _ (PreQuot.mul PreQuot.one p) = Quot.mk _ p
    apply sound
    intro x hx1 hx2
    rfl
  mul_comm a b := by
    refine Quot.inductionOn a (fun p => Quot.inductionOn b (fun q => ?_))
    change Quot.mk _ (PreQuot.mul p q) = Quot.mk _ (PreQuot.mul q p)
    exact sound (PreQuot.mul_comm_rel hR p q)
  left_distrib a b c := by
    refine Quot.inductionOn a (fun p => Quot.inductionOn b (fun q => Quot.inductionOn c (fun r => ?_)))
    change Quot.mk _ (PreQuot.mul p (PreQuot.add q r)) =
           Quot.mk _ (PreQuot.add (PreQuot.mul p q) (PreQuot.mul p r))
    apply sound
    let K := Ideal.inter (PreQuot.mulIdeal p (PreQuot.add q r))
              (Ideal.inter (PreQuot.mulIdeal p q) (PreQuot.mulIdeal p r))
    have hK : F.mem K := F.inter_mem (PreQuot.mulIdeal_mem p (PreQuot.add q r))
              (F.inter_mem (PreQuot.mulIdeal_mem p q) (PreQuot.mulIdeal_mem p r))
    apply PreQuot.rel_of_subideal hR K hK (fun _ h => h.1) (fun _ h => h.2)
    intro x hx
    exact p.f.map_add ⟨q.f.toFun ⟨x, hx.2.1.1⟩, hx.2.1.2⟩ ⟨r.f.toFun ⟨x, hx.2.2.1⟩, hx.2.2.2⟩

/-- Canonical ring homomorphism ι : R → R_tau. -/
def ι (r : R) : RingOfQuotients F := Quot.mk _ (PreQuot.ofRing r)

theorem ι_zero (hR : IsTorsionFree F R) :
    letI := commRing hR; (ι (F := F) 0 : RingOfQuotients F) = 0 := by
  letI := commRing hR
  change Quot.mk _ (PreQuot.ofRing 0) = Quot.mk _ PreQuot.zero
  apply sound
  intro x _ _
  exact CommRing.zero_mul x

theorem ι_one (hR : IsTorsionFree F R) :
    letI := commRing hR; (ι (F := F) 1 : RingOfQuotients F) = 1 := by
  letI := commRing hR
  change Quot.mk _ (PreQuot.ofRing 1) = Quot.mk _ PreQuot.one
  apply sound
  intro x _ _
  exact CommRing.one_mul x

theorem ι_add (hR : IsTorsionFree F R) (a b : R) :
    letI := commRing hR; ι (F := F) (a + b) = ι a + ι b := by
  letI := commRing hR
  change Quot.mk _ (PreQuot.ofRing (a + b)) = Quot.mk _ (PreQuot.add (PreQuot.ofRing a) (PreQuot.ofRing b))
  apply sound
  intro x _ _
  exact CommRing.right_distrib a b x

theorem ι_mul (hR : IsTorsionFree F R) (a b : R) :
    letI := commRing hR; ι (F := F) (a * b) = ι a * ι b := by
  letI := commRing hR
  change Quot.mk _ (PreQuot.ofRing (a * b)) = Quot.mk _ (PreQuot.mul (PreQuot.ofRing a) (PreQuot.ofRing b))
  apply sound
  intro x _ _
  exact CommRing.mul_assoc a b x

theorem ι_injective (hR : IsTorsionFree F R) {a b : R} (h : ι (F := F) a = ι b) : a = b := by
  have hrel := exact hR h
  have h1 := hrel 1 trivial trivial
  change a * 1 = b * 1 at h1
  rw [CommRing.mul_one, CommRing.mul_one] at h1
  exact h1

/-- R_tau as an R-module via ι. -/
@[instance_reducible]
def asRMod (hR : IsTorsionFree F R) : RMod R (RingOfQuotients F) :=
  letI := commRing hR
  { smul := fun r q => ι r * q
    add_assoc := CommRing.add_assoc
    zero_add := CommRing.zero_add
    add_comm := CommRing.add_comm
    add_left_neg := CommRing.add_left_neg
    one_smul := fun q => by rw [ι_one hR, CommRing.one_mul]
    mul_smul := fun r s q => by rw [ι_mul hR, CommRing.mul_assoc]
    smul_add := fun r q1 q2 => CommRing.left_distrib _ _ _
    add_smul := fun r s q => by rw [ι_add hR, CommRing.right_distrib] }

/-- R_tau is tau-torsion-free as an R-module. -/
theorem isTorsionFree (hR : IsTorsionFree F R) :
    @IsTorsionFree R _ F (RingOfQuotients F) (asRMod hR) := by
  letI := commRing hR
  letI := asRMod hR
  intro q I hI hkill
  refine Quot.inductionOn q (fun p => ?_) hkill
  intro hkill
  change Quot.mk _ p = Quot.mk _ PreQuot.zero
  apply sound
  let K := Ideal.inter I p.I
  have hK : F.mem K := F.inter_mem hI p.hI
  apply PreQuot.rel_of_subideal hR K hK (fun _ h => h.2) (fun _ _ => trivial)
  intro x hx
  let qp : RingOfQuotients F := Quot.mk PreQuot.Rel p
  have h0 : (ι (F := F) x : RingOfQuotients F) * qp = 0 := hkill x hx.1
  have h0' : qp * (ι (F := F) x : RingOfQuotients F) = 0 := by
    rw [CommRing.mul_comm]; exact h0
  change Quot.mk _ (PreQuot.mul p (PreQuot.ofRing x)) = Quot.mk _ PreQuot.zero at h0'
  have hrel' := exact hR h0'
  have hx1 : (PreQuot.mulIdeal p (PreQuot.ofRing x)).mem 1 :=
    ⟨trivial, by change p.I.mem (x * 1); rw [CommRing.mul_one]; exact hx.2⟩
  have hev := hrel' 1 hx1 trivial
  change p.f.toFun ⟨x * 1, _⟩ = 0 at hev
  have heq : (⟨x * 1, by rw [CommRing.mul_one]; exact hx.2⟩ : p.I.asMod) = ⟨x, hx.2⟩ :=
    Subtype.ext (CommRing.mul_one x)
  rw [← heq]
  exact hev

/-- For every q ∈ R_tau, there is I ∈ F such that q * ι(a) ∈ ι(R) for all a ∈ I. -/
theorem exists_ideal_mul_mem (hR : IsTorsionFree F R) (q : RingOfQuotients F) :
    letI := commRing hR
    ∃ I : Ideal R, F.mem I ∧ ∀ a : R, I.mem a → ∃ r : R, q * ι a = ι r := by
  letI := commRing hR
  refine Quot.inductionOn q (fun p => ?_)
  refine ⟨p.I, p.hI, fun a ha => ⟨p.f.toFun ⟨a, ha⟩, ?_⟩⟩
  change Quot.mk _ (PreQuot.mul p (PreQuot.ofRing a)) = Quot.mk _ (PreQuot.ofRing (p.f.toFun ⟨a, ha⟩))
  apply sound
  intro x hx _
  change p.f.toFun ⟨a * x, _⟩ = p.f.toFun ⟨a, ha⟩ * x
  have h1 : (⟨a * x, hx.2⟩ : p.I.asMod) = RMod.smul x ⟨a, ha⟩ :=
    Subtype.ext (CommRing.mul_comm a x)
  rw [h1, p.f.map_smul]
  exact CommRing.mul_comm x (p.f.toFun ⟨a, ha⟩)

/-- Every R-linear map φ : I → R (with I ∈ F) is represented by an element of R_tau. -/
theorem ofIdealHom (hR : IsTorsionFree F R) {I : Ideal R} (hI : F.mem I)
    (φ : LinearMap R I.asMod R) :
    letI := commRing hR
    ∃ q : RingOfQuotients F, ∀ (a : R) (ha : I.mem a), q * ι a = ι (φ.toFun ⟨a, ha⟩) := by
  letI := commRing hR
  refine ⟨Quot.mk _ ⟨I, hI, φ⟩, fun a ha => ?_⟩
  change Quot.mk _ (PreQuot.mul ⟨I, hI, φ⟩ (PreQuot.ofRing a)) = Quot.mk _ (PreQuot.ofRing (φ.toFun ⟨a, ha⟩))
  apply sound
  intro x hx _
  change φ.toFun ⟨a * x, _⟩ = φ.toFun ⟨a, ha⟩ * x
  have h1 : (⟨a * x, hx.2⟩ : I.asMod) = RMod.smul x ⟨a, ha⟩ :=
    Subtype.ext (CommRing.mul_comm a x)
  rw [h1, φ.map_smul]
  exact CommRing.mul_comm x (φ.toFun ⟨a, ha⟩)

end RingOfQuotients

end RingOfQuotientsSec

/-! ## 7. Main Theorem: Characterization of Commutative tau-Prufer Rings (Problem 11.2) -/

section MainTheorem

variable {R : Type u} [CommRing R]

/-- The extended ideal condition R_tau * I = R_tau (i.e., 1 ∈ R_tau * I). -/
def ExtIdealEqTop (F : GabrielFilter R) (hR : IsTorsionFree F R) (I : Ideal R) : Prop :=
  letI := RingOfQuotients.commRing hR
  ∃ (t : Nat) (q : Fin t → RingOfQuotients F) (a : Fin t → R),
    (∀ j, I.mem (a j)) ∧
    finSum (R := RingOfQuotients F) (fun j => q j * RingOfQuotients.ι (a j)) = 1

/-! ### Helper: Quotient module Q / a Q -/

private def QuotModRel {Q : Type u} [CommRing Q] (a : Q) (x y : Q) : Prop :=
  ∃ v : Q, x - y = a * v

private theorem quotModRel_refl {Q : Type u} [CommRing Q] (a : Q) (x : Q) :
    QuotModRel a x x :=
  ⟨0, by rw [CommRing.sub_self, CommRing.mul_zero]⟩

private theorem quotModRel_symm {Q : Type u} [CommRing Q] {a x y : Q}
    (h : QuotModRel a x y) : QuotModRel a y x := by
  rcases h with ⟨v, hv⟩
  refine ⟨-v, ?_⟩
  rw [CommRing.mul_neg, ← hv, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
      CommRing.neg_add, CommRing.neg_neg, CommRing.add_comm]

private theorem quotModRel_trans {Q : Type u} [CommRing Q] {a x y z : Q}
    (h1 : QuotModRel a x y) (h2 : QuotModRel a y z) : QuotModRel a x z := by
  rcases h1 with ⟨v1, hv1⟩
  rcases h2 with ⟨v2, hv2⟩
  refine ⟨v1 + v2, ?_⟩
  rw [CommRing.left_distrib, ← hv1, ← hv2]
  repeat rw [CommRing.sub_eq_add_neg]
  rw [CommRing.add_assoc, ← CommRing.add_assoc (-y) y (-z),
      CommRing.add_left_neg, CommRing.zero_add]

private def QuotMod {Q : Type u} [CommRing Q] (a : Q) : Type u :=
  Quot (QuotModRel a)

private def QuotMod.mk {Q : Type u} [CommRing Q] (a : Q) (x : Q) : QuotMod a :=
  Quot.mk (QuotModRel a) x

private theorem QuotMod.exact {Q : Type u} [CommRing Q] {a x y : Q}
    (h : QuotMod.mk a x = QuotMod.mk a y) : QuotModRel a x y := by
  let S : Setoid Q := ⟨QuotModRel a, ⟨quotModRel_refl a, quotModRel_symm, quotModRel_trans⟩⟩
  exact Quotient.exact (s := S) h

private def QuotMod.add {Q : Type u} [CommRing Q] (a : Q) : QuotMod a → QuotMod a → QuotMod a :=
  Quot.lift
    (fun x => Quot.lift (fun y => QuotMod.mk a (x + y))
      (fun y1 y2 ⟨v, hv⟩ => Quot.sound ⟨v, by
        repeat rw [CommRing.sub_eq_add_neg]
        rw [CommRing.neg_add, CommRing.add_assoc, ← CommRing.add_assoc y1 (-x),
            CommRing.add_comm y1 (-x), CommRing.add_assoc (-x) y1 (-y2),
            ← CommRing.add_assoc x (-x), CommRing.add_right_neg, CommRing.zero_add]
        exact hv⟩))
    (fun x1 x2 ⟨v, hv⟩ => funext (fun yq => Quot.inductionOn yq (fun y => Quot.sound ⟨v, by
      repeat rw [CommRing.sub_eq_add_neg]
      rw [CommRing.neg_add, CommRing.add_assoc, ← CommRing.add_assoc y (-x2),
          CommRing.add_comm y (-x2), CommRing.add_assoc (-x2) y (-y),
          CommRing.add_right_neg, CommRing.add_zero, ← CommRing.sub_eq_add_neg]
      exact hv⟩)))

private def QuotMod.neg {Q : Type u} [CommRing Q] (a : Q) : QuotMod a → QuotMod a :=
  Quot.lift (fun x => QuotMod.mk a (-x))
    (fun x1 x2 ⟨v, hv⟩ => Quot.sound ⟨-v, by
      rw [CommRing.mul_neg, ← hv, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
          CommRing.neg_add]⟩)

private def QuotMod.smulQ {Q : Type u} [CommRing Q] (a : Q) (q : Q) : QuotMod a → QuotMod a :=
  Quot.lift (fun x => QuotMod.mk a (q * x))
    (fun x1 x2 ⟨v, hv⟩ => Quot.sound ⟨q * v, by
      rw [← CommRing.mul_sub, hv, ← CommRing.mul_assoc, CommRing.mul_comm q a, CommRing.mul_assoc]⟩)

@[instance_reducible]
private def QuotMod.asRMod {F : GabrielFilter R} (hR : IsTorsionFree F R)
    (a : RingOfQuotients F) :
    letI := RingOfQuotients.commRing hR
    RMod R (QuotMod a) :=
  letI := RingOfQuotients.commRing hR
  { ofNat := QuotMod.mk a 0
    add := QuotMod.add a
    neg := QuotMod.neg a
    smul := fun r => QuotMod.smulQ a (RingOfQuotients.ι r)
    add_assoc := fun x y z => Quot.inductionOn x (fun x => Quot.inductionOn y (fun y =>
      Quot.inductionOn z (fun z => congrArg (QuotMod.mk a) (CommRing.add_assoc x y z))))
    zero_add := fun x => Quot.inductionOn x (fun x => congrArg (QuotMod.mk a) (CommRing.zero_add x))
    add_comm := fun x y => Quot.inductionOn x (fun x => Quot.inductionOn y (fun y =>
      congrArg (QuotMod.mk a) (CommRing.add_comm x y)))
    add_left_neg := fun x => Quot.inductionOn x (fun x => congrArg (QuotMod.mk a) (CommRing.add_left_neg x))
    one_smul := fun x => Quot.inductionOn x (fun x => by
      change QuotMod.mk a (RingOfQuotients.ι 1 * x) = QuotMod.mk a x
      rw [RingOfQuotients.ι_one hR, CommRing.one_mul])
    mul_smul := fun r s x => Quot.inductionOn x (fun x => by
      change QuotMod.mk a (RingOfQuotients.ι (r * s) * x) =
             QuotMod.mk a (RingOfQuotients.ι r * (RingOfQuotients.ι s * x))
      rw [RingOfQuotients.ι_mul hR, CommRing.mul_assoc])
    smul_add := fun r x y => Quot.inductionOn x (fun x => Quot.inductionOn y (fun y =>
      congrArg (QuotMod.mk a) (CommRing.left_distrib _ x y)))
    add_smul := fun r s x => Quot.inductionOn x (fun x => by
      change QuotMod.mk a (RingOfQuotients.ι (r + s) * x) =
             QuotMod.mk a (RingOfQuotients.ι r * x + RingOfQuotients.ι s * x)
      rw [RingOfQuotients.ι_add hR, CommRing.right_distrib]) }

private theorem finSum_quotMod_mk {F : GabrielFilter R} (hR : IsTorsionFree F R)
    (a : RingOfQuotients F) {n : Nat} (f : Fin n → RingOfQuotients F) :
    letI := RingOfQuotients.commRing hR
    letI := QuotMod.asRMod hR a
    finSum (R := R) (fun i => QuotMod.mk a (f i)) = QuotMod.mk a (finSum (R := RingOfQuotients F) f) := by
  letI := RingOfQuotients.commRing hR
  letI := QuotMod.asRMod hR a
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.succ)]
    rfl

private theorem finSum_ι {F : GabrielFilter R} (hR : IsTorsionFree F R)
    {n : Nat} (f : Fin n → R) :
    letI := RingOfQuotients.commRing hR
    RingOfQuotients.ι (F := F) (finSum (R := R) f) =
    finSum (R := RingOfQuotients F) (fun i => RingOfQuotients.ι (F := F) (f i)) := by
  letI := RingOfQuotients.commRing hR
  induction n with
  | zero => exact RingOfQuotients.ι_zero hR
  | succ k ih =>
    simp only [finSum]
    rw [RingOfQuotients.ι_add hR, ih (fun i => f i.succ)]

/-! ### Forward Direction (=>) of Problem 11.2 -/

theorem tau_prufer_imp
    (F : GabrielFilter R)
    (hFT : F.IsFiniteType)
    (hR : IsTorsionFree F R)
    (hTP : IsTauPrufer F) :
    letI := RingOfQuotients.commRing hR
    IsVonNeumannRegular (RingOfQuotients F) ∧
    ∀ I : Ideal R, I.IsFG → ExtIdealEqTop F hR I → IsProjective R I.asMod := by
  letI := RingOfQuotients.commRing hR
  -- Every ideal of R is tau-torsion-free, hence flat
  have hIdealFlat : ∀ I : Ideal R, IsFlat R I.asMod := by
    intro I
    apply hTP I.asMod
    intro x K hK hkill
    apply Subtype.ext
    exact hR x.1 K hK (fun a ha => congrArg Subtype.val (hkill a ha))
  -- Step 1: Every I ∈ F satisfies ExtIdealEqTop F hR I
  have hF_ext : ∀ I : Ideal R, F.mem I → ExtIdealEqTop F hR I := by
    intro I hI
    rcases hFT I hI with ⟨I₀, hFG₀, hle₀, hI₀⟩
    have hAnn₀ : ∀ r : R, (∀ x : R, I₀.mem x → r * x = 0) → r = 0 := by
      intro r hr
      exact hR r I₀ hI₀ (fun a ha => by
        change a * r = 0
        rw [CommRing.mul_comm]
        exact hr a ha)
    rcases fg_flat_ideal_zero_ann_hasDualBasis I₀ hFG₀ (hIdealFlat I₀) hAnn₀ with ⟨k, x, φ, hrepr⟩
    let q : Fin k → RingOfQuotients F := fun j =>
      Classical.choose (RingOfQuotients.ofIdealHom hR hI₀ (φ j))
    have hq : ∀ j (a : R) (ha : I₀.mem a),
        q j * RingOfQuotients.ι a = RingOfQuotients.ι ((φ j).toFun ⟨a, ha⟩) :=
      fun j => Classical.choose_spec (RingOfQuotients.ofIdealHom hR hI₀ (φ j))
    refine ⟨k, q, fun j => (x j).1, fun j => hle₀ (x j).1 (x j).2, ?_⟩
    -- Prove ∑_j q_j * ι(x_j) = 1 using torsion-freeness of R_tau
    let s : RingOfQuotients F := finSum (R := RingOfQuotients F) (fun j => q j * RingOfQuotients.ι (x j).1)
    apply CommRing.eq_of_sub_eq_zero
    letI := RingOfQuotients.asRMod hR
    apply RingOfQuotients.isTorsionFree hR (s - 1) I₀ hI₀
    intro z hz
    change RingOfQuotients.ι z * (s - 1) = 0
    rw [CommRing.mul_sub, CommRing.mul_one]
    apply CommRing.sub_eq_zero_of_eq
    have hzrepr : z = finSum (R := R) (fun j => (φ j).toFun ⟨z, hz⟩ * (x j).1) := by
      have h1 := congrArg Subtype.val (hrepr ⟨z, hz⟩)
      have hval : ∀ (m : Nat) (g : Fin m → I₀.asMod),
          (finSum (R := R) g).1 = finSum (R := R) (fun j => (g j).1) := by
        intro m g; induction m with
        | zero => rfl
        | succ l ihl => simp only [finSum]; exact congrArg ((g ⟨0, Nat.zero_lt_succ l⟩).1 + ·) (ihl _)
      rw [hval] at h1
      exact h1
    calc RingOfQuotients.ι z * s
        = finSum (R := RingOfQuotients F) (fun j => (q j * RingOfQuotients.ι z) * RingOfQuotients.ι (x j).1) := by
          rw [finSum_mul_left (R := RingOfQuotients F)]
          exact finSum_congr (R := RingOfQuotients F) (fun j => by
            rw [← CommRing.mul_assoc, CommRing.mul_comm (RingOfQuotients.ι z) (q j)])
      _ = finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι ((φ j).toFun ⟨z, hz⟩ * (x j).1)) :=
          finSum_congr (R := RingOfQuotients F) (fun j => by
            rw [hq j z hz, ← RingOfQuotients.ι_mul hR])
      _ = RingOfQuotients.ι z := by
          rw [← finSum_ι hR, ← hzrepr]
  -- Step 2: R_tau is von Neumann regular
  have hVNR : IsVonNeumannRegular (RingOfQuotients F) := by
    intro a
    -- First show QuotMod a is tau-torsion-free as an R-module
    letI := QuotMod.asRMod hR a
    have hTF_quot : IsTorsionFree F (QuotMod a) := by
      intro x I hI hkill
      refine Quot.inductionOn x (fun y => ?_) hkill
      intro hkill
      rcases hF_ext I hI with ⟨t, q, b, hbI, hsum1⟩
      -- For each j, ι(b j) * y ∈ a * R_tau, so ∃ v_j, ι(b j) * y = a * v_j
      have hbj : ∀ j : Fin t, ∃ v : RingOfQuotients F, RingOfQuotients.ι (b j) * y = a * v := by
        intro j
        have h0 : QuotMod.mk a (RingOfQuotients.ι (b j) * y) = QuotMod.mk a 0 := hkill (b j) (hbI j)
        rcases QuotMod.exact h0 with ⟨v, hv⟩
        refine ⟨v, ?_⟩
        rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero] at hv
        exact hv
      let v : Fin t → RingOfQuotients F := fun j => Classical.choose (hbj j)
      have hv : ∀ j, RingOfQuotients.ι (b j) * y = a * v j := fun j => Classical.choose_spec (hbj j)
      change QuotMod.mk a y = QuotMod.mk a 0
      apply Quot.sound
      refine ⟨finSum (R := RingOfQuotients F) (fun j => q j * v j), ?_⟩
      rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
      calc y = 1 * y := (CommRing.one_mul y).symm
        _ = finSum (R := RingOfQuotients F) (fun j => q j * RingOfQuotients.ι (b j)) * y :=
            congrArg (· * y) hsum1.symm
        _ = finSum (R := RingOfQuotients F) (fun j => q j * (RingOfQuotients.ι (b j) * y)) := by
            rw [finSum_mul_right (R := RingOfQuotients F)]
            exact finSum_congr (R := RingOfQuotients F) (fun j => CommRing.mul_assoc _ _ _)
        _ = finSum (R := RingOfQuotients F) (fun j => a * (q j * v j)) :=
            finSum_congr (R := RingOfQuotients F) (fun j => by
              rw [hv j, ← CommRing.mul_assoc, CommRing.mul_comm (q j) a, CommRing.mul_assoc])
        _ = a * finSum (R := RingOfQuotients F) (fun j => q j * v j) :=
            (finSum_mul_left (R := RingOfQuotients F) _ _).symm
    have hFlat_quot : IsFlat R (QuotMod a) := hTP (QuotMod a) hTF_quot
    -- Pick I ∈ F with a * ι(I) ⊆ ι(R)
    rcases RingOfQuotients.exists_ideal_mul_mem hR a with ⟨I, hI, haI⟩
    rcases hF_ext I hI with ⟨t, q, b, hbI, hsum1⟩
    let r : Fin t → R := fun j => Classical.choose (haI (b j) (hbI j))
    have hr : ∀ j, a * RingOfQuotients.ι (b j) = RingOfQuotients.ι (r j) :=
      fun j => Classical.choose_spec (haI (b j) (hbI j))
    -- In QuotMod a, ∑_j r j • [q j] = [a] = 0
    have hrel : finSum (R := R) (fun j : Fin t => RMod.smul (r j) (QuotMod.mk a (q j))) = 0 := by
      have h1 : finSum (R := R) (fun j : Fin t => RMod.smul (r j) (QuotMod.mk a (q j))) =
                QuotMod.mk a (finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (r j) * q j)) :=
        finSum_quotMod_mk hR a (fun j => RingOfQuotients.ι (r j) * q j)
      rw [h1]
      have hsum_a : finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (r j) * q j) = a := by
        calc finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (r j) * q j)
            = finSum (R := RingOfQuotients F) (fun j => a * (q j * RingOfQuotients.ι (b j))) :=
              finSum_congr (R := RingOfQuotients F) (fun j => by
                rw [← hr j, CommRing.mul_assoc, CommRing.mul_comm (RingOfQuotients.ι (b j)) (q j)])
          _ = a * finSum (R := RingOfQuotients F) (fun j => q j * RingOfQuotients.ι (b j)) :=
              (finSum_mul_left (R := RingOfQuotients F) _ _).symm
          _ = a * 1 := congrArg (a * ·) hsum1
          _ = a := CommRing.mul_one a
      rw [hsum_a]
      apply Quot.sound
      refine ⟨1, ?_⟩
      rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero, CommRing.mul_one]
    -- Apply equational flatness of QuotMod a over R
    rcases hFlat_quot t r (fun j => QuotMod.mk a (q j)) hrel with ⟨m, uq, c, hq_eq, hrc⟩
    -- Lift each uq k to u k ∈ R_tau
    have hlift_u : ∀ k : Fin m, ∃ u : RingOfQuotients F, uq k = QuotMod.mk a u :=
      fun k => Quot.inductionOn (uq k) (fun u => ⟨u, rfl⟩)
    let u : Fin m → RingOfQuotients F := fun k => Classical.choose (hlift_u k)
    have hu : ∀ k, uq k = QuotMod.mk a (u k) := fun k => Classical.choose_spec (hlift_u k)
    -- For each j, q j - ∑_k ι(c j k) * u k = a * v j
    have hv_ex : ∀ j : Fin t, ∃ v : RingOfQuotients F,
        q j = finSum (R := RingOfQuotients F) (fun k => RingOfQuotients.ι (c j k) * u k) + a * v := by
      intro j
      have hj := hq_eq j
      rw [finSum_congr (R := R) (fun k => by rw [hu k])] at hj
      change QuotMod.mk a (q j) =
             finSum (R := R) (fun k => QuotMod.mk a (RingOfQuotients.ι (c j k) * u k)) at hj
      rw [finSum_quotMod_mk hR a (fun k => RingOfQuotients.ι (c j k) * u k)] at hj
      rcases QuotMod.exact hj with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      apply CommRing.eq_of_sub_eq_zero
      rw [CommRing.sub_eq_add_neg, CommRing.neg_add, ← CommRing.add_assoc,
          ← CommRing.sub_eq_add_neg (q j), hv, CommRing.add_right_neg]
    let v : Fin t → RingOfQuotients F := fun j => Classical.choose (hv_ex j)
    have hv : ∀ j, q j = finSum (R := RingOfQuotients F) (fun k => RingOfQuotients.ι (c j k) * u k) + a * v j :=
      fun j => Classical.choose_spec (hv_ex j)
    -- Compute a = ∑_j ι(r j) * q j = a^2 * (∑_j ι(b j) * v j)
    refine ⟨finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (b j) * v j), ?_⟩
    have ha_eq : a = finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (r j) * q j) := by
      calc a = a * 1 := (CommRing.mul_one a).symm
        _ = a * finSum (R := RingOfQuotients F) (fun j => q j * RingOfQuotients.ι (b j)) :=
            congrArg (a * ·) hsum1.symm
        _ = finSum (R := RingOfQuotients F) (fun j => (a * RingOfQuotients.ι (b j)) * q j) := by
            rw [finSum_mul_left (R := RingOfQuotients F)]
            exact finSum_congr (R := RingOfQuotients F) (fun j => by
              rw [CommRing.mul_comm (q j) (RingOfQuotients.ι (b j)), ← CommRing.mul_assoc])
        _ = finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (r j) * q j) :=
            finSum_congr (R := RingOfQuotients F) (fun j => by rw [hr j])
    have hzero_term :
        finSum (R := RingOfQuotients F) (fun j =>
          RingOfQuotients.ι (r j) * finSum (R := RingOfQuotients F) (fun k => RingOfQuotients.ι (c j k) * u k)) = 0 := by
      calc finSum (R := RingOfQuotients F) (fun j =>
              RingOfQuotients.ι (r j) * finSum (R := RingOfQuotients F) (fun k => RingOfQuotients.ι (c j k) * u k))
          = finSum (R := RingOfQuotients F) (fun j =>
              finSum (R := RingOfQuotients F) (fun k => RingOfQuotients.ι (r j * c j k) * u k)) := by
            apply finSum_congr (R := RingOfQuotients F)
            intro j
            rw [finSum_mul_left (R := RingOfQuotients F)]
            exact finSum_congr (R := RingOfQuotients F) (fun k => by
              rw [← CommRing.mul_assoc, ← RingOfQuotients.ι_mul hR])
        _ = finSum (R := RingOfQuotients F) (fun k =>
              finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (r j * c j k) * u k)) :=
            finSum_comm (R := RingOfQuotients F) _
        _ = finSum (R := RingOfQuotients F) (fun k =>
              RingOfQuotients.ι (finSum (R := R) (fun j => r j * c j k)) * u k) :=
            finSum_congr (R := RingOfQuotients F) (fun k => by
              rw [finSum_ι hR, finSum_mul_right (R := RingOfQuotients F)])
        _ = finSum (R := RingOfQuotients F) (fun _ : Fin m => (0 : RingOfQuotients F)) :=
            finSum_congr (R := RingOfQuotients F) (fun k => by
              rw [hrc k, RingOfQuotients.ι_zero hR, CommRing.zero_mul])
        _ = 0 := finSum_zero (R := RingOfQuotients F) m
    have ha_final : a = a * finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (b j) * v j) * a := by
      calc a = finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (r j) * q j) := ha_eq
        _ = finSum (R := RingOfQuotients F) (fun j =>
              RingOfQuotients.ι (r j) * finSum (R := RingOfQuotients F) (fun k => RingOfQuotients.ι (c j k) * u k) +
              RingOfQuotients.ι (r j) * (a * v j)) :=
            finSum_congr (R := RingOfQuotients F) (fun j => by rw [hv j, CommRing.left_distrib])
        _ = finSum (R := RingOfQuotients F) (fun j =>
              RingOfQuotients.ι (r j) * finSum (R := RingOfQuotients F) (fun k => RingOfQuotients.ι (c j k) * u k)) +
            finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (r j) * (a * v j)) :=
            finSum_add (R := RingOfQuotients F) _ _
        _ = finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (r j) * (a * v j)) := by
            rw [hzero_term, CommRing.zero_add]
        _ = finSum (R := RingOfQuotients F) (fun j => (a * a) * (RingOfQuotients.ι (b j) * v j)) :=
            finSum_congr (R := RingOfQuotients F) (fun j => by
              rw [← hr j, CommRing.mul_assoc, ← CommRing.mul_assoc (RingOfQuotients.ι (b j)) a (v j),
                  CommRing.mul_comm (RingOfQuotients.ι (b j)) a, CommRing.mul_assoc a (RingOfQuotients.ι (b j)),
                  ← CommRing.mul_assoc a a])
        _ = (a * a) * finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (b j) * v j) :=
            (finSum_mul_left (R := RingOfQuotients F) _ _).symm
        _ = a * finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (b j) * v j) * a := by
            let S := finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (b j) * v j)
            calc (a * a) * S = a * (a * S) := CommRing.mul_assoc a a S
              _ = a * (S * a) := congrArg (a * ·) (CommRing.mul_comm a S)
              _ = (a * S) * a := (CommRing.mul_assoc a S a).symm
    exact ha_final.symm
  -- Step 3: Every finitely generated ideal I with R_tau * I = R_tau is projective
  refine ⟨hVNR, fun I hFG hExt => ?_⟩
  have hAnnI : ∀ r : R, (∀ x : R, I.mem x → r * x = 0) → r = 0 := by
    intro r hr
    rcases hExt with ⟨t, q, a, haI, hsum1⟩
    apply RingOfQuotients.ι_injective hR
    rw [RingOfQuotients.ι_zero hR]
    calc RingOfQuotients.ι (F := F) r
        = RingOfQuotients.ι r * 1 := (CommRing.mul_one _).symm
      _ = RingOfQuotients.ι r * finSum (R := RingOfQuotients F) (fun j => q j * RingOfQuotients.ι (a j)) :=
          congrArg (RingOfQuotients.ι r * ·) hsum1.symm
      _ = finSum (R := RingOfQuotients F) (fun j => q j * RingOfQuotients.ι (r * a j)) := by
          rw [finSum_mul_left (R := RingOfQuotients F)]
          exact finSum_congr (R := RingOfQuotients F) (fun j => by
            rw [← CommRing.mul_assoc, CommRing.mul_comm (RingOfQuotients.ι r) (q j),
                CommRing.mul_assoc, ← RingOfQuotients.ι_mul hR])
      _ = finSum (R := RingOfQuotients F) (fun _ : Fin t => (0 : RingOfQuotients F)) :=
          finSum_congr (R := RingOfQuotients F) (fun j => by
            rw [hr (a j) (haI j), RingOfQuotients.ι_zero hR, CommRing.mul_zero])
      _ = 0 := finSum_zero (R := RingOfQuotients F) t
  exact (fg_flat_ideal_zero_ann_hasDualBasis I hFG (hIdealFlat I) hAnnI).isProjective

/-! ### Backward Direction (<=) of Problem 11.2 -/

/-- In a commutative von Neumann regular ring, every finitely generated ideal
    is generated by an idempotent. -/
private theorem vnr_fg_idempotent {Q : Type u} [CommRing Q] (hVNR : IsVonNeumannRegular Q) :
    ∀ (n : Nat) (a : Fin n → Q),
      ∃ e : Q, e * e = e ∧ (∀ i : Fin n, e * a i = a i) ∧
        ∃ c : Fin n → Q, finSum (R := Q) (fun i => c i * a i) = e
  | 0, _ => ⟨0, CommRing.mul_zero 0, fun i => Fin.elim0 i, Fin.elim0, rfl⟩
  | k + 1, a => by
    let z0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    rcases hVNR (a z0) with ⟨x0, hx0⟩
    let e0 : Q := x0 * a z0
    have he0_idem : e0 * e0 = e0 := by
      calc (x0 * a z0) * (x0 * a z0)
          = x0 * (a z0 * x0 * a z0) := by rw [CommRing.mul_assoc, CommRing.mul_assoc]
        _ = x0 * a z0 := congrArg (x0 * ·) hx0
    have he0_a0 : e0 * a z0 = a z0 := by
      calc (x0 * a z0) * a z0 = a z0 * x0 * a z0 := by rw [CommRing.mul_comm x0 (a z0)]
        _ = a z0 := hx0
    rcases vnr_fg_idempotent hVNR k (fun i => a i.succ) with ⟨e1, he1_idem, he1_a, c1, hc1⟩
    let e : Q := e0 + e1 - e0 * e1
    have he_e0 : e * e0 = e0 := by
      calc (e0 + e1 - e0 * e1) * e0
          = e0 * e0 + e1 * e0 - (e0 * e1) * e0 := by
            rw [CommRing.sub_mul, CommRing.right_distrib]
        _ = e0 + e0 * e1 - e0 * e1 := by
            rw [he0_idem, CommRing.mul_comm e1 e0, CommRing.mul_comm (e0 * e1) e0,
                ← CommRing.mul_assoc e0 e0 e1, he0_idem]
        _ = e0 := by
            rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero]
    have he_e1 : e * e1 = e1 := by
      calc (e0 + e1 - e0 * e1) * e1
          = e0 * e1 + e1 * e1 - (e0 * e1) * e1 := by
            rw [CommRing.sub_mul, CommRing.right_distrib]
        _ = e0 * e1 + e1 - e0 * e1 := by
            rw [he1_idem, CommRing.mul_assoc e0 e1 e1, he1_idem]
        _ = e1 := by
            rw [CommRing.sub_eq_add_neg, CommRing.add_comm (e0 * e1) e1,
                CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero]
    have he_idem : e * e = e := by
      calc e * (e0 + e1 - e0 * e1)
          = e * e0 + e * e1 - (e * e0) * e1 := by
            rw [CommRing.mul_sub, CommRing.left_distrib, ← CommRing.mul_assoc e e0 e1]
        _ = e0 + e1 - e0 * e1 := by rw [he_e0, he_e1]
    refine ⟨e, he_idem, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        calc e * a z0 = e * (e0 * a z0) := congrArg (e * ·) he0_a0.symm
          _ = (e * e0) * a z0 := (CommRing.mul_assoc _ _ _).symm
          _ = e0 * a z0 := congrArg (· * a z0) he_e0
          _ = a z0 := he0_a0
      | succ j =>
        calc e * a j.succ = e * (e1 * a j.succ) := congrArg (e * ·) (he1_a j).symm
          _ = (e * e1) * a j.succ := (CommRing.mul_assoc _ _ _).symm
          _ = e1 * a j.succ := congrArg (· * a j.succ) he_e1
          _ = a j.succ := he1_a j
    · refine ⟨Fin.cases x0 (fun j => (1 - e0) * c1 j), ?_⟩
      simp only [finSum]
      have htail : finSum (R := Q) (fun i : Fin k => ((1 - e0) * c1 i) * a i.succ) = (1 - e0) * e1 := by
        rw [← hc1, finSum_mul_left (R := Q)]
        exact finSum_congr (R := Q) (fun i => CommRing.mul_assoc _ _ _)
      change x0 * a z0 + finSum (R := Q) (fun i : Fin k => ((1 - e0) * c1 i) * a i.succ) = e
      rw [htail, CommRing.sub_mul, CommRing.one_mul]
      change e0 + (e1 - e0 * e1) = e0 + e1 - e0 * e1
      rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.add_assoc]

/-- Finite product module Fin n → R as an R-module. -/
@[instance_reducible]
private def finFunMod (n : Nat) : RMod R (Fin n → R) where
  ofNat := fun _ => 0
  add f g := fun i => f i + g i
  neg f := fun i => -(f i)
  smul r f := fun i => r * f i
  add_assoc _ _ _ := funext (fun _ => CommRing.add_assoc _ _ _)
  zero_add _ := funext (fun _ => CommRing.zero_add _)
  add_comm _ _ := funext (fun _ => CommRing.add_comm _ _)
  add_left_neg _ := funext (fun _ => CommRing.add_left_neg _)
  one_smul _ := funext (fun _ => CommRing.one_mul _)
  mul_smul _ _ _ := funext (fun _ => CommRing.mul_assoc _ _ _)
  smul_add _ _ _ := funext (fun _ => CommRing.left_distrib _ _ _)
  add_smul _ _ _ := funext (fun _ => CommRing.right_distrib _ _ _)

/-- A direct summand of a projective module is projective. -/
private theorem isProjective_of_retract {P Q : Type u} [RMod R P] [RMod R Q]
    (hQ : IsProjective R Q)
    (ι : LinearMap R P Q) (π : LinearMap R Q P)
    (hsec : ∀ p : P, π.toFun (ι.toFun p) = p) :
    IsProjective R P := by
  intro M N _ _ g hsurj h
  let hQmap : LinearMap R Q N := {
    toFun := fun q => h.toFun (π.toFun q)
    map_add := fun q1 q2 => by rw [π.map_add, h.map_add]
    map_smul := fun r q => by rw [π.map_smul, h.map_smul]
  }
  rcases hQ M N g hsurj hQmap with ⟨h', hh'⟩
  refine ⟨{
    toFun := fun p => h'.toFun (ι.toFun p)
    map_add := fun p1 p2 => by rw [ι.map_add, h'.map_add]
    map_smul := fun r p => by rw [ι.map_smul, h'.map_smul]
  }, fun p => by rw [hh' (ι.toFun p)]; exact congrArg h.toFun (hsec p)⟩

/-- Any ideal I with R_tau * I = R_tau belongs to the Gabriel filter F. -/
private theorem mem_of_extIdealEqTop (F : GabrielFilter R) (hR : IsTorsionFree F R)
    {I : Ideal R} (hExt : ExtIdealEqTop F hR I) : F.mem I := by
  letI := RingOfQuotients.commRing hR
  rcases hExt with ⟨t, q, a, haI, hsum1⟩
  have hLj : ∀ j : Fin t, ∃ L : Ideal R, F.mem L ∧
      ∀ x : R, L.mem x → ∃ r : R, q j * RingOfQuotients.ι x = RingOfQuotients.ι r :=
    fun j => RingOfQuotients.exists_ideal_mul_mem hR (q j)
  -- Intersect the finitely many ideals L_j ∈ F
  have hinter : ∀ (m : Nat) (L : Fin m → Ideal R), (∀ j, F.mem (L j)) →
      ∃ K : Ideal R, F.mem K ∧ ∀ j, Ideal.le K (L j) := by
    intro m
    induction m with
    | zero => intro _ _; exact ⟨Ideal.top, F.top_mem, fun j => Fin.elim0 j⟩
    | succ k ih =>
      intro L hL
      rcases ih (fun j => L j.succ) (fun j => hL j.succ) with ⟨K', hK', hle'⟩
      refine ⟨Ideal.inter (L ⟨0, Nat.zero_lt_succ k⟩) K',
              F.inter_mem (hL ⟨0, Nat.zero_lt_succ k⟩) hK', fun j => ?_⟩
      cases j using Fin.cases with
      | zero => exact fun _ h => h.1
      | succ i => exact fun x h => hle' i x h.2
  let Larr : Fin t → Ideal R := fun j => Classical.choose (hLj j)
  have hLmem : ∀ j, F.mem (Larr j) := fun j => (Classical.choose_spec (hLj j)).1
  have hLmul : ∀ j (x : R), (Larr j).mem x → ∃ r : R, q j * RingOfQuotients.ι x = RingOfQuotients.ι r :=
    fun j => (Classical.choose_spec (hLj j)).2
  rcases hinter t Larr hLmem with ⟨K, hK, hKle⟩
  apply F.upward hK
  intro x hx
  let rArr : Fin t → R := fun j => Classical.choose (hLmul j x (hKle j x hx))
  have hrArr : ∀ j, q j * RingOfQuotients.ι x = RingOfQuotients.ι (rArr j) :=
    fun j => Classical.choose_spec (hLmul j x (hKle j x hx))
  have hx_eq : x = finSum (R := R) (fun j => rArr j * a j) := by
    apply RingOfQuotients.ι_injective hR
    rw [finSum_ι hR]
    calc RingOfQuotients.ι (F := F) x
        = 1 * RingOfQuotients.ι x := (CommRing.one_mul _).symm
      _ = finSum (R := RingOfQuotients F) (fun j => q j * RingOfQuotients.ι (a j)) * RingOfQuotients.ι x :=
          congrArg (· * RingOfQuotients.ι x) hsum1.symm
      _ = finSum (R := RingOfQuotients F) (fun j => (q j * RingOfQuotients.ι x) * RingOfQuotients.ι (a j)) := by
          rw [finSum_mul_right (R := RingOfQuotients F)]
          exact finSum_congr (R := RingOfQuotients F) (fun j => by
            rw [CommRing.mul_assoc, CommRing.mul_comm (RingOfQuotients.ι (a j)) (RingOfQuotients.ι x),
                ← CommRing.mul_assoc])
      _ = finSum (R := RingOfQuotients F) (fun j => RingOfQuotients.ι (rArr j * a j)) :=
          finSum_congr (R := RingOfQuotients F) (fun j => by
            rw [hrArr j, ← RingOfQuotients.ι_mul hR])
  rw [hx_eq]
  exact I.finSum_mem (fun j => I.smul_mem (rArr j) (haI j))

/-- The sum of two finitely generated ideals is finitely generated. -/
private theorem isFG_add {n1 n2 : Nat} (a : Fin n1 → R) (b : Fin n2 → R) :
    (Ideal.add (Ideal.span a) (Ideal.span b)).IsFG := by
  -- Helper: split finSum over (n1 + n2)
  have hsplit : ∀ (m : Nat) (f : Fin m → R) (g : Fin n2 → R),
      finSum (R := R) f + finSum (R := R) g =
      finSum (R := R) (fun j : Fin (m + n2) =>
        if h : j.val < m then f ⟨j.val, h⟩ else g ⟨j.val - m, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro f g
      simp only [finSum, CommRing.zero_add]
      have hcast : ∀ (u1 u2 : Nat) (hu : u1 = u2) (fa : Fin u1 → R) (fb : Fin u2 → R),
          (∀ i : Fin u1, fa i = fb ⟨i.val, hu ▸ i.isLt⟩) →
          finSum (R := R) fa = finSum (R := R) fb := by
        intro u1 u2 hu; cases hu; intro fa fb hh; exact finSum_congr (R := R) hh
      exact (hcast (0 + n2) n2 (Nat.zero_add n2) _ g (fun i => by
        have hnot : ¬ i.val < 0 := Nat.not_lt_zero _
        simp [hnot])).symm
    | succ m' ihm =>
      intro f g
      have hcast : ∀ (u1 u2 : Nat) (hu : u1 = u2) (fa : Fin u1 → R) (fb : Fin u2 → R),
          (∀ i : Fin u1, fa i = fb ⟨i.val, hu ▸ i.isLt⟩) →
          finSum (R := R) fa = finSum (R := R) fb := by
        intro u1 u2 hu; cases hu; intro fa fb hh; exact finSum_congr (R := R) hh
      have hstep :
          finSum (R := R) (fun j : Fin ((m' + 1) + n2) =>
            if h : j.val < m' + 1 then f ⟨j.val, h⟩ else g ⟨j.val - (m' + 1), by omega⟩) =
          finSum (R := R) (fun j : Fin ((m' + n2) + 1) =>
            if h : j.val < m' + 1 then f ⟨j.val, h⟩ else g ⟨j.val - (m' + 1), by omega⟩) :=
        hcast ((m' + 1) + n2) ((m' + n2) + 1) (by omega) _ _ (fun _ => rfl)
      rw [hstep]
      simp only [finSum]
      rw [CommRing.add_assoc]
      have h0 : (if h : (0 : Nat) < m' + 1 then f ⟨0, h⟩ else g ⟨0 - (m' + 1), by omega⟩) =
                f ⟨0, Nat.zero_lt_succ m'⟩ := by simp
      rw [h0]
      congr 1
      rw [ihm (fun i => f i.succ) g]
      apply finSum_congr (R := R)
      intro j
      by_cases hj : j.val < m'
      · simp [hj]
      · have hj1 : ¬ j.succ.val < m' + 1 := fun h => hj (Nat.lt_of_succ_lt_succ h)
        have hsub : j.succ.val - (m' + 1) = j.val - m' := Nat.succ_sub_succ j.val m'
        simp only [hj, hj1, ↓reduceDIte]
        exact congrArg g (Fin.ext hsub.symm)
  let ab : Fin (n1 + n2) → R := fun j =>
    if h : j.val < n1 then a ⟨j.val, h⟩ else b ⟨j.val - n1, by omega⟩
  refine ⟨n1 + n2, ab, Ideal.ext (fun x => ⟨?_, ?_⟩)⟩
  · rintro ⟨x1, x2, ⟨c1, rfl⟩, ⟨c2, rfl⟩, rfl⟩
    refine ⟨fun j => if h : j.val < n1 then c1 ⟨j.val, h⟩ else c2 ⟨j.val - n1, by omega⟩, ?_⟩
    rw [hsplit n1 (fun i => c1 i * a i) (fun i => c2 i * b i)]
    exact finSum_congr (R := R) (fun j => by by_cases h : j.val < n1 <;> simp [ab, h])
  · rintro ⟨c, rfl⟩
    refine ⟨finSum (R := R) (fun i : Fin n1 => c ⟨i.val, by omega⟩ * a i),
            finSum (R := R) (fun i : Fin n2 => c ⟨n1 + i.val, by omega⟩ * b i),
            ⟨fun i => c ⟨i.val, by omega⟩, rfl⟩,
            ⟨fun i => c ⟨n1 + i.val, by omega⟩, rfl⟩, ?_⟩
    rw [hsplit n1 (fun i => c ⟨i.val, by omega⟩ * a i) (fun i => c ⟨n1 + i.val, by omega⟩ * b i)]
    apply finSum_congr (R := R)
    intro j
    by_cases h : j.val < n1
    · simp [ab, h]
    · have hsub : n1 + (j.val - n1) = j.val := by omega
      simp only [ab, h, ↓reduceDIte]
      exact congrArg (fun idx => c idx * b ⟨j.val - n1, by omega⟩) (Fin.ext hsub.symm)

theorem tau_prufer_of
    (F : GabrielFilter R)
    (hFT : F.IsFiniteType)
    (hR : IsTorsionFree F R)
    (hVNR : letI := RingOfQuotients.commRing hR; IsVonNeumannRegular (RingOfQuotients F))
    (hProj : ∀ I : Ideal R, I.IsFG → ExtIdealEqTop F hR I → IsProjective R I.asMod) :
    IsTauPrufer F := by
  letI := RingOfQuotients.commRing hR
  -- Step 1: Every K ∈ F satisfies R_tau * K = R_tau
  have hF_ext : ∀ K : Ideal R, F.mem K → ExtIdealEqTop F hR K := by
    intro K hK
    rcases hFT K hK with ⟨K₀, ⟨m, k, rfl⟩, hle₀, hK₀⟩
    rcases vnr_fg_idempotent hVNR m (fun i => RingOfQuotients.ι (k i)) with ⟨f, hf_idem, hf_k, c, hc⟩
    have hf1 : f = 1 := by
      apply (CommRing.eq_of_sub_eq_zero (a := 1) (b := f) ?_).symm
      letI := RingOfQuotients.asRMod hR
      apply RingOfQuotients.isTorsionFree hR (1 - f) (Ideal.span k) hK₀
      intro z hz
      rcases hz with ⟨d, rfl⟩
      change RingOfQuotients.ι (finSum (R := R) (fun i => d i * k i)) * (1 - f) = 0
      rw [finSum_ι hR, finSum_mul_right (R := RingOfQuotients F)]
      rw [finSum_congr (R := RingOfQuotients F) (g := fun _ => (0 : RingOfQuotients F)) (fun i => by
        rw [RingOfQuotients.ι_mul hR, CommRing.mul_assoc, CommRing.mul_sub, CommRing.mul_one,
            CommRing.mul_comm (RingOfQuotients.ι (k i)) f, hf_k i, CommRing.sub_self, CommRing.mul_zero])]
      exact finSum_zero (R := RingOfQuotients F) m
    rw [hf1] at hc
    exact ⟨m, c, k, fun i => hle₀ (k i) (Ideal.mem_span_gen k i), hc⟩
  -- Step 2: Every tau-torsion-free R-module M is flat
  intro M _ hTFM
  intro n r m hrel
  let J : Ideal R := Ideal.span r
  -- Pick idempotent e ∈ R_tau generating R_tau * J
  rcases vnr_fg_idempotent hVNR n (fun i => RingOfQuotients.ι (r i)) with ⟨e, he_idem, he_r, c_e, hc_e⟩
  -- Pick finitely generated K ∈ F with (1 - e) * ι(K) ⊆ ι(R)
  rcases RingOfQuotients.exists_ideal_mul_mem hR (1 - e) with ⟨K', hK', h1eK'⟩
  rcases hFT K' hK' with ⟨K, ⟨p, k, rfl⟩, hKle, hK⟩
  let b : Fin p → R := fun j => Classical.choose (h1eK' (k j) (hKle (k j) (Ideal.mem_span_gen k j)))
  have hb : ∀ j, (1 - e) * RingOfQuotients.ι (k j) = RingOfQuotients.ι (b j) :=
    fun j => Classical.choose_spec (h1eK' (k j) (hKle (k j) (Ideal.mem_span_gen k j)))
  let L : Ideal R := Ideal.span b
  let I : Ideal R := Ideal.add J L
  -- Note J * L = 0 (since J ⊆ e R_tau and L ⊆ (1 - e) R_tau)
  have hJL_zero : ∀ x y : R, J.mem x → L.mem y → x * y = 0 := by
    intro x y hx hy
    rcases hx with ⟨cx, rfl⟩
    rcases hy with ⟨cy, rfl⟩
    have hx_e : e * RingOfQuotients.ι (F := F) (finSum (R := R) (fun i => cx i * r i)) =
                RingOfQuotients.ι (F := F) (finSum (R := R) (fun i => cx i * r i)) := by
      rw [finSum_ι hR, finSum_mul_left (R := RingOfQuotients F)]
      exact finSum_congr (R := RingOfQuotients F) (fun i => by
        rw [RingOfQuotients.ι_mul hR, ← CommRing.mul_assoc, CommRing.mul_comm e (RingOfQuotients.ι (cx i)),
            CommRing.mul_assoc, he_r i])
    have hy_1e : (1 - e) * RingOfQuotients.ι (F := F) (finSum (R := R) (fun j => cy j * b j)) =
                 RingOfQuotients.ι (F := F) (finSum (R := R) (fun j => cy j * b j)) := by
      have h1e_idem : (1 - e) * (1 - e) = 1 - e := by
        rw [CommRing.sub_mul, CommRing.one_mul, CommRing.mul_sub, CommRing.mul_one, he_idem,
            CommRing.sub_self, CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
      rw [finSum_ι hR, finSum_mul_left (R := RingOfQuotients F)]
      exact finSum_congr (R := RingOfQuotients F) (fun j => by
        rw [RingOfQuotients.ι_mul hR, ← CommRing.mul_assoc, CommRing.mul_comm (1 - e) (RingOfQuotients.ι (cy j)),
            CommRing.mul_assoc, ← hb j, ← CommRing.mul_assoc (1 - e) (1 - e), h1e_idem])
    apply RingOfQuotients.ι_injective hR
    rw [RingOfQuotients.ι_zero hR, RingOfQuotients.ι_mul hR, ← hx_e, ← hy_1e]
    calc (e * RingOfQuotients.ι (finSum (R := R) (fun i => cx i * r i))) *
         ((1 - e) * RingOfQuotients.ι (finSum (R := R) (fun j => cy j * b j)))
        = (e * (1 - e)) * (RingOfQuotients.ι (finSum (R := R) (fun i => cx i * r i)) *
            RingOfQuotients.ι (finSum (R := R) (fun j => cy j * b j))) := by
          rw [CommRing.mul_assoc, ← CommRing.mul_assoc (RingOfQuotients.ι _) (1 - e),
              CommRing.mul_comm (RingOfQuotients.ι _) (1 - e), CommRing.mul_assoc (1 - e),
              ← CommRing.mul_assoc e (1 - e)]
      _ = 0 := by
          rw [CommRing.mul_sub, CommRing.mul_one, he_idem, CommRing.sub_self, CommRing.zero_mul]
  -- Show ExtIdealEqTop F hR I (so I ∈ F and I is projective!)
  have hExtI : ExtIdealEqTop F hR I := by
    rcases hF_ext (Ideal.span k) hK with ⟨t, qk, ak, hak, hqk1⟩
    -- 1 = e + (1 - e) * 1 = ∑ c_e i * ι(r i) + ∑ qk j * ((1 - e) * ι(ak j))
    -- Express each ak j ∈ span k as ∑_l d j l * k l, so (1 - e) * ι(ak j) = ι(∑_l d j l * b l) ∈ ι(L)
    have h1e_ak : ∀ j : Fin t, ∃ bj : R, L.mem bj ∧ (1 - e) * RingOfQuotients.ι (ak j) = RingOfQuotients.ι bj := by
      intro j
      rcases hak j with ⟨dj, hdj⟩
      refine ⟨finSum (R := R) (fun l => dj l * b l), ⟨dj, rfl⟩, ?_⟩
      rw [hdj, finSum_ι hR, finSum_ι hR, finSum_mul_left (R := RingOfQuotients F)]
      exact finSum_congr (R := RingOfQuotients F) (fun l => by
        rw [RingOfQuotients.ι_mul hR, RingOfQuotients.ι_mul hR, ← CommRing.mul_assoc,
            CommRing.mul_comm (1 - e) (RingOfQuotients.ι (dj l)), CommRing.mul_assoc, hb l])
    let bj : Fin t → R := fun j => Classical.choose (h1e_ak j)
    have hbjL : ∀ j, L.mem (bj j) := fun j => (Classical.choose_spec (h1e_ak j)).1
    have hbj_eq : ∀ j, (1 - e) * RingOfQuotients.ι (ak j) = RingOfQuotients.ι (bj j) :=
      fun j => (Classical.choose_spec (h1e_ak j)).2
    have h1e_sum : finSum (R := RingOfQuotients F) (fun j => qk j * RingOfQuotients.ι (bj j)) = 1 - e := by
      calc finSum (R := RingOfQuotients F) (fun j => qk j * RingOfQuotients.ι (bj j))
          = finSum (R := RingOfQuotients F) (fun j => (1 - e) * (qk j * RingOfQuotients.ι (ak j))) :=
            finSum_congr (R := RingOfQuotients F) (fun j => by
              rw [← hbj_eq j, ← CommRing.mul_assoc, CommRing.mul_comm (qk j) (1 - e), CommRing.mul_assoc])
        _ = (1 - e) * finSum (R := RingOfQuotients F) (fun j => qk j * RingOfQuotients.ι (ak j)) :=
            (finSum_mul_left (R := RingOfQuotients F) _ _).symm
        _ = (1 - e) * 1 := congrArg ((1 - e) * ·) hqk1
        _ = 1 - e := CommRing.mul_one (1 - e)
    -- Combine the n terms for e and t terms for (1 - e)
    have hsplitQ : ∀ (m1 : Nat) (f : Fin m1 → RingOfQuotients F) (g : Fin t → RingOfQuotients F),
        finSum (R := RingOfQuotients F) f + finSum (R := RingOfQuotients F) g =
        finSum (R := RingOfQuotients F) (fun j : Fin (m1 + t) =>
          if h : j.val < m1 then f ⟨j.val, h⟩ else g ⟨j.val - m1, by omega⟩) := by
      intro m1
      induction m1 with
      | zero =>
        intro f g
        simp only [finSum, CommRing.zero_add]
        have hcast : ∀ (u1 u2 : Nat) (hu : u1 = u2)
            (fa : Fin u1 → RingOfQuotients F) (fb : Fin u2 → RingOfQuotients F),
            (∀ i : Fin u1, fa i = fb ⟨i.val, hu ▸ i.isLt⟩) →
            finSum (R := RingOfQuotients F) fa = finSum (R := RingOfQuotients F) fb := by
          intro u1 u2 hu; cases hu; intro fa fb hh; exact finSum_congr (R := RingOfQuotients F) hh
        exact (hcast (0 + t) t (Nat.zero_add t) _ g (fun i => by
          have hnot : ¬ i.val < 0 := Nat.not_lt_zero _
          simp [hnot])).symm
      | succ m' ihm =>
        intro f g
        have hcast : ∀ (u1 u2 : Nat) (hu : u1 = u2)
            (fa : Fin u1 → RingOfQuotients F) (fb : Fin u2 → RingOfQuotients F),
            (∀ i : Fin u1, fa i = fb ⟨i.val, hu ▸ i.isLt⟩) →
            finSum (R := RingOfQuotients F) fa = finSum (R := RingOfQuotients F) fb := by
          intro u1 u2 hu; cases hu; intro fa fb hh; exact finSum_congr (R := RingOfQuotients F) hh
        have hstep :
            finSum (R := RingOfQuotients F) (fun j : Fin ((m' + 1) + t) =>
              if h : j.val < m' + 1 then f ⟨j.val, h⟩ else g ⟨j.val - (m' + 1), by omega⟩) =
            finSum (R := RingOfQuotients F) (fun j : Fin ((m' + t) + 1) =>
              if h : j.val < m' + 1 then f ⟨j.val, h⟩ else g ⟨j.val - (m' + 1), by omega⟩) :=
          hcast ((m' + 1) + t) ((m' + t) + 1) (by omega) _ _ (fun _ => rfl)
        rw [hstep]
        simp only [finSum]
        rw [CommRing.add_assoc]
        have h0 : (if h : (0 : Nat) < m' + 1 then f ⟨0, h⟩ else g ⟨0 - (m' + 1), by omega⟩) =
                  f ⟨0, Nat.zero_lt_succ m'⟩ := by simp
        rw [h0]
        congr 1
        rw [ihm (fun i => f i.succ) g]
        apply finSum_congr (R := RingOfQuotients F)
        intro j
        by_cases hj : j.val < m'
        · simp [hj]
        · have hj1 : ¬ j.succ.val < m' + 1 := fun h => hj (Nat.lt_of_succ_lt_succ h)
          have hsub : j.succ.val - (m' + 1) = j.val - m' := Nat.succ_sub_succ j.val m'
          simp only [hj, hj1, ↓reduceDIte]
          exact congrArg g (Fin.ext hsub.symm)
    refine ⟨n + t,
      fun j => if h : j.val < n then c_e ⟨j.val, h⟩ else qk ⟨j.val - n, by omega⟩,
      fun j => if h : j.val < n then r ⟨j.val, h⟩ else bj ⟨j.val - n, by omega⟩,
      fun j => by
        by_cases h : j.val < n
        · simp only [h, ↓reduceDIte]
          exact ⟨r ⟨j.val, h⟩, 0, Ideal.mem_span_gen r _, L.zero_mem, (CommRing.add_zero _).symm⟩
        · simp only [h, ↓reduceDIte]
          exact ⟨0, bj ⟨j.val - n, by omega⟩, J.zero_mem, hbjL _, (CommRing.zero_add _).symm⟩, ?_⟩
    have hsum_eq :
        finSum (R := RingOfQuotients F) (fun j : Fin (n + t) =>
          (if h : j.val < n then c_e ⟨j.val, h⟩ else qk ⟨j.val - n, by omega⟩) *
          RingOfQuotients.ι (if h : j.val < n then r ⟨j.val, h⟩ else bj ⟨j.val - n, by omega⟩)) =
        e + (1 - e) := by
      rw [← h1e_sum, ← hc_e, hsplitQ n]
      exact finSum_congr (R := RingOfQuotients F) (fun j => by by_cases h : j.val < n <;> simp [h])
    rw [hsum_eq, CommRing.sub_eq_add_neg, CommRing.add_comm 1 (-e),
        ← CommRing.add_assoc, CommRing.add_right_neg, CommRing.zero_add]
  have hI_mem : F.mem I := mem_of_extIdealEqTop F hR hExtI
  have hI_proj : IsProjective R I.asMod := hProj I (isFG_add r b) hExtI
  -- J.asMod is a direct summand of I.asMod (since J ∩ L = 0!)
  have hJL_disj : ∀ x : R, J.mem x → L.mem x → x = 0 := by
    intro x hxJ hxL
    have hx2 : x * x = 0 := hJL_zero x x hxJ hxL
    -- Also e * ι(x) = ι(x) and (1 - e) * ι(x) = ι(x), so ι(x) = e * (1 - e) * ι(x) = 0!
    -- Even simpler: I * x = 0! Since I ∈ F and R is tau-torsion-free, x = 0!
    apply hR x I hI_mem
    rintro _ ⟨u, v, huJ, hvL, rfl⟩
    change (u + v) * x = 0
    rw [CommRing.right_distrib, hJL_zero u x huJ hxL,
        CommRing.mul_comm v x, hJL_zero x v hxJ hvL, CommRing.zero_add]
  have hJ_proj : IsProjective R J.asMod := by
    let ιJ : LinearMap R J.asMod I.asMod := {
      toFun := fun x => ⟨x.1, ⟨x.1, 0, x.2, L.zero_mem, (CommRing.add_zero x.1).symm⟩⟩
      map_add := fun _ _ => Subtype.ext rfl
      map_smul := fun _ _ => Subtype.ext rfl
    }
    -- Projection πJ : I → J sending (u + v) ↦ u (well-defined since J ∩ L = 0)
    have huniq : ∀ z : I.asMod, ∀ u1 v1 u2 v2,
        J.mem u1 → L.mem v1 → z.1 = u1 + v1 →
        J.mem u2 → L.mem v2 → z.1 = u2 + v2 → u1 = u2 := by
      intro z u1 v1 u2 v2 hu1 hv1 h1 hu2 hv2 h2
      apply CommRing.eq_of_sub_eq_zero
      apply hJL_disj (u1 - u2) (J.sub_mem hu1 hu2)
      have heq : u1 - u2 = v2 - v1 := by
        apply CommRing.eq_of_sub_eq_zero
        have h12 : (u1 + v1) - (u2 + v2) = 0 := by rw [← h1, ← h2, CommRing.sub_self]
        rw [← h12]
        repeat rw [CommRing.sub_eq_add_neg]
        rw [CommRing.neg_add, CommRing.neg_add, CommRing.neg_neg]
        rw [CommRing.add_assoc, ← CommRing.add_assoc (-u2) (-v2) v1,
            CommRing.add_comm (-u2) (-v2), CommRing.add_assoc (-v2) (-u2) v1,
            CommRing.add_comm (-u2) v1, ← CommRing.add_assoc (-v2) v1 (-u2),
            ← CommRing.add_assoc u1 (-v2 + v1) (-u2)]
        rw [CommRing.add_comm (-v2) v1, ← CommRing.add_assoc u1 v1 (-v2),
            CommRing.add_assoc (u1 + v1) (-v2) (-u2), CommRing.add_comm (-v2) (-u2)]
      rw [heq]
      exact L.sub_mem hv2 hv1
    let πJ_fun : I.asMod → J.asMod := fun z =>
      ⟨Classical.choose z.2, (Classical.choose_spec (Classical.choose_spec z.2)).1⟩
    have hπJ_eval : ∀ (z : I.asMod) (u v : R) (hu : J.mem u) (hv : L.mem v),
        z.1 = u + v → (πJ_fun z).1 = u := by
      intro z u v hu hv hzv
      let u0 := Classical.choose z.2
      let v0 := Classical.choose (Classical.choose_spec z.2)
      have hspec := Classical.choose_spec (Classical.choose_spec z.2)
      exact huniq z u0 v0 u v hspec.1 hspec.2.1 hspec.2.2 hu hv hzv
    let πJ : LinearMap R I.asMod J.asMod := {
      toFun := πJ_fun
      map_add := fun x y => by
        apply Subtype.ext
        let ux := Classical.choose x.2
        let vx := Classical.choose (Classical.choose_spec x.2)
        have hx := Classical.choose_spec (Classical.choose_spec x.2)
        let uy := Classical.choose y.2
        let vy := Classical.choose (Classical.choose_spec y.2)
        have hy := Classical.choose_spec (Classical.choose_spec y.2)
        have hxy : (x + y).1 = (ux + uy) + (vx + vy) := by
          change x.1 + y.1 = _
          rw [hx.2.2, hy.2.2, CommRing.add_assoc, ← CommRing.add_assoc vx uy vy,
              CommRing.add_comm vx uy, CommRing.add_assoc uy vx vy, ← CommRing.add_assoc ux uy]
        exact hπJ_eval (x + y) (ux + uy) (vx + vy) (J.add_mem hx.1 hy.1) (L.add_mem hx.2.1 hy.2.1) hxy
      map_smul := fun s x => by
        apply Subtype.ext
        let ux := Classical.choose x.2
        let vx := Classical.choose (Classical.choose_spec x.2)
        have hx := Classical.choose_spec (Classical.choose_spec x.2)
        have hsx : (RMod.smul s x).1 = (s * ux) + (s * vx) := by
          change s * x.1 = _
          rw [hx.2.2, CommRing.left_distrib]
        exact hπJ_eval (RMod.smul s x) (s * ux) (s * vx) (J.smul_mem s hx.1) (L.smul_mem s hx.2.1) hsx
    }
    exact isProjective_of_retract hI_proj ιJ πJ (fun p => Subtype.ext (by
      exact hπJ_eval (ιJ.toFun p) p.1 0 p.2 L.zero_mem (CommRing.add_zero p.1).symm))
  -- Split the surjection π : (Fin n → R) ↠ J.asMod
  letI := finFunMod (R := R) n
  let π : LinearMap R (Fin n → R) J.asMod := {
    toFun := fun f => ⟨finSum (R := R) (fun i => f i * r i), ⟨f, rfl⟩⟩
    map_add := fun f g => Subtype.ext (by
      change finSum (R := R) (fun i => (f i + g i) * r i) =
             finSum (R := R) (fun i => f i * r i) + finSum (R := R) (fun i => g i * r i)
      rw [finSum_congr (R := R) (fun i => CommRing.right_distrib (f i) (g i) (r i)), finSum_add (R := R)])
    map_smul := fun s f => Subtype.ext (by
      change finSum (R := R) (fun i => (s * f i) * r i) = s * finSum (R := R) (fun i => f i * r i)
      rw [finSum_mul_left (R := R)]
      exact finSum_congr (R := R) (fun i => CommRing.mul_assoc s (f i) (r i)))
  }
  have hπ_surj : ∀ y : J.asMod, ∃ f : Fin n → R, π.toFun f = y :=
    fun ⟨_, c, hc⟩ => ⟨c, Subtype.ext hc.symm⟩
  let idJ : LinearMap R J.asMod J.asMod := {
    toFun := fun x => x
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  rcases hJ_proj (Fin n → R) J.asMod π hπ_surj idJ with ⟨σ, hσ⟩
  let d : Fin n → Fin n → R := fun i j => (σ.toFun ⟨r i, Ideal.mem_span_gen r i⟩) j
  have hd_sum : ∀ i : Fin n, finSum (R := R) (fun j => d i j * r j) = r i :=
    fun i => congrArg Subtype.val (hσ ⟨r i, Ideal.mem_span_gen r i⟩)
  have hd_comm : ∀ i k j : Fin n, r k * d i j = r i * d k j := by
    intro i k j
    have h1 : (RMod.smul (r k) (⟨r i, Ideal.mem_span_gen r i⟩ : J.asMod)) =
              RMod.smul (r i) (⟨r k, Ideal.mem_span_gen r k⟩ : J.asMod) :=
      Subtype.ext (CommRing.mul_comm (r k) (r i))
    have h2 := congrFun (congrArg σ.toFun h1) j
    have hs1 := congrFun (σ.map_smul (r k) ⟨r i, Ideal.mem_span_gen r i⟩) j
    have hs2 := congrFun (σ.map_smul (r i) ⟨r k, Ideal.mem_span_gen r k⟩) j
    exact hs1.symm.trans (h2.trans hs2)
  have hd_killL : ∀ (y : R), L.mem y → ∀ i j : Fin n, y * d i j = 0 := by
    intro y hy i j
    have h0 : RMod.smul y (⟨r i, Ideal.mem_span_gen r i⟩ : J.asMod) = 0 :=
      Subtype.ext (by
        change y * r i = 0
        rw [CommRing.mul_comm]
        exact hJL_zero (r i) y (Ideal.mem_span_gen r i) hy)
    have h1 := congrFun (σ.map_smul y ⟨r i, Ideal.mem_span_gen r i⟩) j
    have h2 := congrFun (congrArg σ.toFun h0) j
    rw [σ.map_zero] at h2
    exact h1.symm.trans h2
  -- Show w i := ∑_j d j i • m j = 0 by tau-torsion-freeness of M!
  have hw_zero : ∀ i : Fin n, finSum (R := R) (fun j => RMod.smul (d j i) (m j)) = 0 := by
    intro i
    apply hTFM _ I hI_mem
    rintro _ ⟨u, v, ⟨cu, rfl⟩, hvL, rfl⟩
    rw [RMod.add_smul]
    have hJkill : RMod.smul (finSum (R := R) (fun k => cu k * r k))
        (finSum (R := R) (fun j => RMod.smul (d j i) (m j))) = 0 := by
      rw [finSum_smul_right (R := R)]
      rw [finSum_congr (R := R) (g := fun _ => (0 : M)) (fun k => by
        rw [RMod.mul_smul, finSum_smul (R := R)]
        have hinner : finSum (R := R) (fun j => RMod.smul (r k) (RMod.smul (d j i) (m j))) = 0 := by
          calc finSum (R := R) (fun j => RMod.smul (r k) (RMod.smul (d j i) (m j)))
              = finSum (R := R) (fun j => RMod.smul (d k i) (RMod.smul (r j) (m j))) :=
                finSum_congr (R := R) (fun j => by
                  rw [← RMod.mul_smul, ← RMod.mul_smul, hd_comm j k i, CommRing.mul_comm (r j) (d k i)])
            _ = RMod.smul (d k i) (finSum (R := R) (fun j => RMod.smul (r j) (m j))) :=
                (finSum_smul (R := R) _ _).symm
            _ = RMod.smul (d k i) 0 := congrArg (RMod.smul (d k i)) hrel
            _ = 0 := RMod.smul_zero (d k i)
        rw [hinner, RMod.smul_zero])]
      exact finSum_zero (R := R) n
    have hLkill : RMod.smul v (finSum (R := R) (fun j => RMod.smul (d j i) (m j))) = 0 := by
      rw [finSum_smul (R := R)]
      rw [finSum_congr (R := R) (g := fun _ => (0 : M)) (fun j => by
        rw [← RMod.mul_smul, hd_killL v hvL j i, RMod.zero_smul])]
      exact finSum_zero (R := R) n
    rw [hJkill, hLkill, RMod.zero_add (R := R)]
  -- Conclude equational flatness of M!
  let c : Fin n → Fin n → R := fun i j => (if i = j then 1 else 0) - d j i
  refine ⟨n, m, c, ?_, ?_⟩
  · intro i
    have h1 : finSum (R := R) (fun j => RMod.smul (c i j) (m j)) =
              finSum (R := R) (fun j => RMod.smul (if i = j then (1 : R) else 0) (m j)) +
              -(finSum (R := R) (fun j => RMod.smul (d j i) (m j))) := by
      rw [finSum_neg (R := R), ← finSum_add (R := R)]
      exact finSum_congr (R := R) (fun j => by
        simp only [c, CommRing.sub_eq_add_neg, RMod.add_smul, RMod.neg_smul])
    rw [h1, hw_zero i, RMod.neg_zero (R := R), RMod.add_zero (R := R)]
    have h2 : finSum (R := R) (fun j : Fin n => RMod.smul (if i = j then (1 : R) else 0) (m j)) =
              finSum (R := R) (fun j : Fin n => if j = i then m i else 0) := by
      apply finSum_congr (R := R)
      intro j
      by_cases h : j = i
      · subst h; simp [RMod.one_smul]
      · have h' : i ≠ j := fun heq => h heq.symm
        simp [h, h', RMod.zero_smul]
    rw [h2, finSum_single (R := R) i (m i)]
  · intro j
    have h1 : finSum (R := R) (fun i => r i * c i j) =
              finSum (R := R) (fun i => r i * (if i = j then 1 else 0)) +
              -(finSum (R := R) (fun i => r i * d j i)) := by
      rw [finSum_neg (R := R), ← finSum_add (R := R)]
      exact finSum_congr (R := R) (fun i => by
        simp only [c, CommRing.sub_eq_add_neg, CommRing.left_distrib, CommRing.mul_neg])
    rw [h1]
    have h2 : finSum (R := R) (fun i : Fin n => r i * (if i = j then (1 : R) else 0)) = r j := by
      rw [finSum_congr (R := R) (g := fun i : Fin n => if i = j then r j else 0) (fun i => by
        by_cases h : i = j
        · subst h; simp [CommRing.mul_one]
        · simp [h, CommRing.mul_zero])]
      exact finSum_single (R := R) j (r j)
    have h3 : finSum (R := R) (fun i => r i * d j i) = r j := by
      rw [finSum_congr (R := R) (fun i => CommRing.mul_comm (r i) (d j i))]
      exact hd_sum j
    rw [h2, h3, CommRing.add_right_neg]

/-- **Main Theorem (Resolution of Problem 11.2, Commutative Finite-Type Case)**:
    Let R be a commutative ring with 1 and tau be a hereditary torsion theory
    of finite type (given by its Gabriel filter F) with tau(R) = 0.
    Then R is tau-Prufer (every tau-torsion-free R-module is flat) if and only if
    the ring of quotients R_tau is von Neumann regular and every finitely generated
    ideal I of R with R_tau * I = R_tau is projective. -/
theorem tau_prufer_iff
    {R : Type u} [CommRing R]
    (F : GabrielFilter R)
    (hFT : F.IsFiniteType)
    (hR : IsTorsionFree F R) :
    letI := RingOfQuotients.commRing hR
    IsTauPrufer F ↔
      (IsVonNeumannRegular (RingOfQuotients F) ∧
       ∀ I : Ideal R, I.IsFG → ExtIdealEqTop F hR I → IsProjective R I.asMod) :=
  ⟨tau_prufer_imp F hFT hR, fun ⟨hVNR, hProj⟩ => tau_prufer_of F hFT hR hVNR hProj⟩

end MainTheorem

end TauPrufer

#print axioms TauPrufer.tau_prufer_iff


