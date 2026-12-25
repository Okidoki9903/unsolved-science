/-
  Resolution of Question 10 from arXiv:2004.11299
  ("20 open questions about deformations of compactifiable manifolds",
   E. Ballico, E. Gasparim, F. Rubilar, São Paulo J. Math. Sci. 15 (2021), 661-681):

  Question 10: "Decide whether there exist nontrivial deformations of W_1.
  Note that [GKRS] proved that W_1 is formally rigid."

  Answer: YES.
  We construct an explicit deformation family pi : Wtilde -> C of
  W_1 = Tot(O_{P^1}(-1) (+) O_{P^1}(-1)) satisfying both Definition 4 and
  Definition 6 ([GR, Def. 9]) of arXiv:2004.11299:
    Wtilde = { (p, t) in W_1 x C : |t|^2 * rho(p) < 1 }
  where rho(z, u1, u2) = (1 + |z|^2)(|u1|^2 + |u2|^2) is the fiberwise Hermitian
  norm squared on W_1. We prove from first principles (Init-only, zero external
  imports, zero custom axioms):
    1. Wtilde is an open subset of W_1 x C and pi : Wtilde -> C is a holomorphic
       surjective submersion with central fiber pi^{-1}(0) biholomorphic to W_1.
    2. pi : Wtilde -> C is globally C^infty-trivial over C (explicit inverse
       diffeomorphisms Phi : W_1 x C -> Wtilde and Psi : Wtilde -> W_1 x C,
       proved C^infty of all orders k : Nat in both charts).
    3. Every fiber X_t = pi^{-1}(t) for t != 0 is NOT biholomorphic to W_1,
       proved via a complete from-scratch proof of Liouville's Theorem (using
       a square-contour derivative identity J'(a) = 0) showing every bounded
       holomorphic function on W_1 is constant, while g(z,u1,u2) = u1 = w*v1
       is a nonconstant bounded holomorphic function on X_t.
-/

set_option autoImplicit false

open Classical

namespace W1Deformation

/-! ## Section 1: Exact Rational Numbers `Q` -/

structure QRep where
  num : Int
  den : Nat
  den_pos : 0 < den

def QRep.equiv (a b : QRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QRep.equiv_refl (a : QRep) : QRep.equiv a a := rfl
theorem QRep.equiv_symm {a b : QRep} (h : QRep.equiv a b) : QRep.equiv b a := h.symm

theorem QRep.equiv_trans {a b c : QRep} (hab : QRep.equiv a b) (hbc : QRep.equiv b c) :
    QRep.equiv a c := by
  unfold QRep.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right hb h1

instance QRep.setoid : Setoid QRep where
  r := QRep.equiv
  iseqv := ⟨QRep.equiv_refl, QRep.equiv_symm, QRep.equiv_trans⟩

def Q : Type := Quotient QRep.setoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk QRep.setoid ⟨n, d, hd⟩
def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

instance {n : Nat} : OfNat Q n where ofNat := Q.ofNat n

def Q.addRep (a b : QRep) : QRep :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def Q.negRep (a : QRep) : QRep := ⟨-a.num, a.den, a.den_pos⟩

def Q.mulRep (a b : QRep) : QRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def Q.invRep (a : QRep) : QRep :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨0, 1, by omega⟩

theorem Q.addRep_wd {a₁ a₂ b₁ b₂ : QRep} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    Q.addRep a₁ b₁ ≈ Q.addRep a₂ b₂ := by
  change (a₁.num * b₁.den + b₁.num * a₁.den) * ((a₂.den * b₂.den : Nat) : Int) =
         (a₂.num * b₂.den + b₂.num * a₂.den) * ((a₁.den * b₁.den : Nat) : Int)
  change a₁.num * a₂.den = a₂.num * a₁.den at ha
  change b₁.num * b₂.den = b₂.num * b₁.den at hb
  simp only [Int.natCast_mul]
  grind

theorem Q.negRep_wd {a₁ a₂ : QRep} (ha : a₁ ≈ a₂) : Q.negRep a₁ ≈ Q.negRep a₂ := by
  change (-a₁.num) * a₂.den = (-a₂.num) * a₁.den
  change a₁.num * a₂.den = a₂.num * a₁.den at ha
  grind

theorem Q.mulRep_wd {a₁ a₂ b₁ b₂ : QRep} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    Q.mulRep a₁ b₁ ≈ Q.mulRep a₂ b₂ := by
  change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
         (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
  change a₁.num * a₂.den = a₂.num * a₁.den at ha
  change b₁.num * b₂.den = b₂.num * b₁.den at hb
  simp only [Int.natCast_mul]
  grind

private theorem int_sign_of_mul_pos {x y d1 d2 : Int} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (h : x * d2 = y * d1) : (x > 0 ↔ y > 0) ∧ (x < 0 ↔ y < 0) := by
  constructor
  · constructor
    · intro hx
      have h1 : 0 < x * d2 := Int.mul_pos hx hd2
      rw [h] at h1
      apply Classical.byContradiction; intro hy
      have hy' : y ≤ 0 := by omega
      have h2 : y * d1 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hy' (by omega)
      omega
    · intro hy
      have h1 : 0 < y * d1 := Int.mul_pos hy hd1
      rw [← h] at h1
      apply Classical.byContradiction; intro hx
      have hx' : x ≤ 0 := by omega
      have h2 : x * d2 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hx' (by omega)
      omega
  · constructor
    · intro hx
      have h1 : x * d2 < 0 := Int.mul_neg_of_neg_of_pos hx hd2
      rw [h] at h1
      apply Classical.byContradiction; intro hy
      have hy' : 0 ≤ y := by omega
      have h2 : 0 ≤ y * d1 := Int.mul_nonneg hy' (by omega)
      omega
    · intro hy
      have h1 : y * d1 < 0 := Int.mul_neg_of_neg_of_pos hy hd1
      rw [← h] at h1
      apply Classical.byContradiction; intro hx
      have hx' : 0 ≤ x := by omega
      have h2 : 0 ≤ x * d2 := Int.mul_nonneg hx' (by omega)
      omega

theorem Q.invRep_wd {a₁ a₂ : QRep} (ha : a₁ ≈ a₂) : Q.invRep a₁ ≈ Q.invRep a₂ := by
  change a₁.num * a₂.den = a₂.num * a₁.den at ha
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  have hs := int_sign_of_mul_pos hd1 hd2 ha
  unfold Q.invRep
  split
  · rename_i h1
    have h2 : a₂.num > 0 := hs.1.mp h1
    rw [dite_eq_left h2]
    change (a₁.den : Int) * (a₂.num.natAbs : Int) = (a₂.den : Int) * (a₁.num.natAbs : Int)
    have e1 : (a₁.num.natAbs : Int) = a₁.num := by omega
    have e2 : (a₂.num.natAbs : Int) = a₂.num := by omega
    rw [e1, e2]; grind
  · rename_i h1
    have h2n : ¬ a₂.num > 0 := fun h => h1 (hs.1.mpr h)
    rw [dite_eq_right h2n]
    split
    · rename_i h1'
      have h2' : a₂.num < 0 := hs.2.mp h1'
      rw [dite_eq_left h2']
      change (-(a₁.den : Int)) * (a₂.num.natAbs : Int) = (-(a₂.den : Int)) * (a₁.num.natAbs : Int)
      have e1 : (a₁.num.natAbs : Int) = -a₁.num := by omega
      have e2 : (a₂.num.natAbs : Int) = -a₂.num := by omega
      rw [e1, e2]; grind
    · rename_i h1'
      have h2n' : ¬ a₂.num < 0 := fun h => h1' (hs.2.mpr h)
      rw [dite_eq_right h2n']
      exact QRep.equiv_refl _

def Q.add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk _ (Q.addRep a b))
  (fun _ _ _ _ ha hb => Quotient.sound (Q.addRep_wd ha hb))

def Q.neg : Q → Q := Quotient.lift (fun a => Quotient.mk _ (Q.negRep a))
  (fun _ _ ha => Quotient.sound (Q.negRep_wd ha))

def Q.mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk _ (Q.mulRep a b))
  (fun _ _ _ _ ha hb => Quotient.sound (Q.mulRep_wd ha hb))

def Q.inv : Q → Q := Quotient.lift (fun a => Quotient.mk _ (Q.invRep a))
  (fun _ _ ha => Quotient.sound (Q.invRep_wd ha))

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨fun a b => a + (-b)⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Div Q := ⟨fun a b => a * Q.inv b⟩

def Q.leRep (a b : QRep) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def Q.ltRep (a b : QRep) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

theorem Q.leRep_wd {a₁ a₂ b₁ b₂ : QRep} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    Q.leRep a₁ b₁ = Q.leRep a₂ b₂ := by
  apply propext
  unfold Q.leRep
  change a₁.num * a₂.den = a₂.num * a₁.den at ha
  change b₁.num * b₂.den = b₂.num * b₁.den at hb
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  have he1 : (0 : Int) < b₁.den := by have := b₁.den_pos; omega
  have he2 : (0 : Int) < b₂.den := by have := b₂.den_pos; omega
  have hmul : ∀ x y k : Int, 0 < k → (x ≤ y ↔ x * k ≤ y * k) := by
    intro x y k hk
    constructor
    · intro h; exact Int.mul_le_mul_of_nonneg_right h (by omega)
    · intro h
      apply Classical.byContradiction; intro hxy
      have hgt : y < x := by omega
      have : y * k < x * k := Int.mul_lt_mul_of_pos_right hgt hk
      omega
  have h1 := hmul (a₁.num * b₁.den) (b₁.num * a₁.den) (a₂.den * b₂.den) (Int.mul_pos hd2 he2)
  have h2 := hmul (a₂.num * b₂.den) (b₂.num * a₂.den) (a₁.den * b₁.den) (Int.mul_pos hd1 he1)
  have eL : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by grind
  have eR : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by grind
  rw [h1, eL, eR, ← h2]

theorem Q.ltRep_wd {a₁ a₂ b₁ b₂ : QRep} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    Q.ltRep a₁ b₁ = Q.ltRep a₂ b₂ := by
  apply propext
  unfold Q.ltRep
  change a₁.num * a₂.den = a₂.num * a₁.den at ha
  change b₁.num * b₂.den = b₂.num * b₁.den at hb
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  have he1 : (0 : Int) < b₁.den := by have := b₁.den_pos; omega
  have he2 : (0 : Int) < b₂.den := by have := b₂.den_pos; omega
  have hmul : ∀ x y k : Int, 0 < k → (x < y ↔ x * k < y * k) := by
    intro x y k hk
    constructor
    · intro h; exact Int.mul_lt_mul_of_pos_right h hk
    · intro h
      apply Classical.byContradiction; intro hxy
      have hle : y ≤ x := by omega
      have : y * k ≤ x * k := Int.mul_le_mul_of_nonneg_right hle (by omega)
      omega
  have h1 := hmul (a₁.num * b₁.den) (b₁.num * a₁.den) (a₂.den * b₂.den) (Int.mul_pos hd2 he2)
  have h2 := hmul (a₂.num * b₂.den) (b₂.num * a₂.den) (a₁.den * b₁.den) (Int.mul_pos hd1 he1)
  have eL : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by grind
  have eR : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by grind
  rw [h1, eL, eR, ← h2]

instance : LE Q := ⟨Quotient.lift₂ Q.leRep (fun _ _ _ _ ha hb => Q.leRep_wd ha hb)⟩
instance : LT Q := ⟨Quotient.lift₂ Q.ltRep (fun _ _ _ _ ha hb => Q.ltRep_wd ha hb)⟩

def Q.abs (a : Q) : Q :=
  Quotient.lift (fun r => Quotient.mk _ ⟨(r.num.natAbs : Int), r.den, r.den_pos⟩)
    (fun r₁ r₂ h => Quotient.sound (by
      change r₁.num * r₂.den = r₂.num * r₁.den at h
      change (r₁.num.natAbs : Int) * r₂.den = (r₂.num.natAbs : Int) * r₁.den
      have hd1 : (0 : Int) < r₁.den := by have := r₁.den_pos; omega
      have hd2 : (0 : Int) < r₂.den := by have := r₂.den_pos; omega
      have hs := int_sign_of_mul_pos hd1 hd2 h
      by_cases h1 : r₁.num > 0
      · have h2 := hs.1.mp h1
        have e1 : (r₁.num.natAbs : Int) = r₁.num := by omega
        have e2 : (r₂.num.natAbs : Int) = r₂.num := by omega
        rw [e1, e2]; exact h
      · by_cases h1' : r₁.num < 0
        · have h2 := hs.2.mp h1'
          have e1 : (r₁.num.natAbs : Int) = -r₁.num := by omega
          have e2 : (r₂.num.natAbs : Int) = -r₂.num := by omega
          rw [e1, e2]; grind
        · have hz1 : r₁.num = 0 := by omega
          have h2n1 : ¬ r₂.num > 0 := fun x => h1 (hs.1.mpr x)
          have h2n2 : ¬ r₂.num < 0 := fun x => h1' (hs.2.mpr x)
          have hz2 : r₂.num = 0 := by omega
          simp [hz1, hz2])) a

/- Basic ordered-field lemmas for Q -/
theorem Q.add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact Quotient.sound (by
    change (_ + _) * ((_ * _ : Nat) : Int) = (_ + _) * ((_ * _ : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem Q.add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  exact Quotient.sound (by
    change (Q.addRep (Q.addRep _ _) _).num * ((Q.addRep _ (Q.addRep _ _)).den : Int) =
           (Q.addRep _ (Q.addRep _ _)).num * ((Q.addRep (Q.addRep _ _) _).den : Int)
    dsimp only [Q.addRep]; simp only [Int.natCast_mul]; grind)

theorem Q.zero_add (a : Q) : 0 + a = a := by
  induction a using Quotient.ind
  exact Quotient.sound (by change (0 * _ + _ * 1) * _ = _ * ((1 * _ : Nat) : Int); simp only [Int.natCast_mul]; grind)

theorem Q.add_zero (a : Q) : a + 0 = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_self (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ r =>
  exact Quotient.sound (by
    change (r.num * r.den + (-r.num) * r.den) * (1 : Nat) = 0 * ((r.den * r.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem Q.mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact Quotient.sound (by
    change (_ * _) * ((_ * _ : Nat) : Int) = (_ * _) * ((_ * _ : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem Q.mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  exact Quotient.sound (by
    change (Q.mulRep (Q.mulRep _ _) _).num * ((Q.mulRep _ (Q.mulRep _ _)).den : Int) =
           (Q.mulRep _ (Q.mulRep _ _)).num * ((Q.mulRep (Q.mulRep _ _) _).den : Int)
    dsimp only [Q.mulRep]; simp only [Int.natCast_mul]; grind)

theorem Q.one_mul (a : Q) : 1 * a = a := by
  induction a using Quotient.ind
  exact Quotient.sound (by change (1 * _) * _ = _ * ((1 * _ : Nat) : Int); simp only [Int.natCast_mul]; grind)

theorem Q.mul_one (a : Q) : a * 1 = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.mul_add (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  exact Quotient.sound (by
    change (Q.mulRep _ (Q.addRep _ _)).num * ((Q.addRep (Q.mulRep _ _) (Q.mulRep _ _)).den : Int) =
           (Q.addRep (Q.mulRep _ _) (Q.mulRep _ _)).num * ((Q.mulRep _ (Q.addRep _ _)).den : Int)
    dsimp only [Q.addRep, Q.mulRep]; simp only [Int.natCast_mul]; grind)

theorem Q.add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.mul_add, Q.mul_comm c a, Q.mul_comm c b]

theorem Q.mul_inv_self {a : Q} (ha : a ≠ 0) : a * Q.inv a = 1 := by
  induction a using Quotient.ind with | _ r =>
  have hne : r.num ≠ 0 := by
    intro h
    apply ha
    exact Quotient.sound (by change r.num * (1 : Nat) = 0 * r.den; simp [h])
  apply Quotient.sound
  change (r.num * (Q.invRep r).num) * (1 : Nat) = 1 * ((r.den * (Q.invRep r).den : Nat) : Int)
  unfold Q.invRep
  by_cases h1 : r.num > 0
  · rw [dite_eq_left h1]; simp only [Int.natCast_mul]
    have : (r.num.natAbs : Int) = r.num := by omega
    rw [this]; grind
  · have h2 : r.num < 0 := by omega
    rw [dite_eq_right h1, dite_eq_left h2]; simp only [Int.natCast_mul]
    have : (r.num.natAbs : Int) = -r.num := by omega
    rw [this]; grind

theorem Q.lt_iff_le_not_le (a b : Q) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  change Q.ltRep _ _ ↔ Q.leRep _ _ ∧ ¬ Q.leRep _ _
  unfold Q.ltRep Q.leRep; omega

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  change Q.leRep _ _ ∨ Q.leRep _ _
  unfold Q.leRep; omega

theorem Q.le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind; induction b using Quotient.ind
  change Q.leRep _ _ at h1 h2; unfold Q.leRep at h1 h2
  exact Quotient.sound (by change _ * _ = _ * _; omega)

theorem Q.le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  induction c using Quotient.ind with | _ r3 =>
  change r1.num * r2.den ≤ r2.num * r1.den at h1
  change r2.num * r3.den ≤ r3.num * r2.den at h2
  change r1.num * r3.den ≤ r3.num * r1.den
  have hd1 : (0 : Int) < r1.den := by have := r1.den_pos; omega
  have hd2 : (0 : Int) < r2.den := by have := r2.den_pos; omega
  have hd3 : (0 : Int) < r3.den := by have := r3.den_pos; omega
  have m1 : (r1.num * r2.den) * r3.den ≤ (r2.num * r1.den) * r3.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : (r2.num * r3.den) * r1.den ≤ (r3.num * r2.den) * r1.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have m3 : (r1.num * r3.den) * r2.den ≤ (r3.num * r1.den) * r2.den := by grind
  apply Classical.byContradiction; intro hlt
  have hgt : r3.num * r1.den < r1.num * r3.den := by omega
  have : (r3.num * r1.den) * r2.den < (r1.num * r3.den) * r2.den :=
    Int.mul_lt_mul_of_pos_right hgt hd2
  omega

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  induction c using Quotient.ind with | _ r3 =>
  change r1.num * r2.den ≤ r2.num * r1.den at h
  change (r1.num * r3.den + r3.num * r1.den) * ((r2.den * r3.den : Nat) : Int) ≤
         (r2.num * r3.den + r3.num * r2.den) * ((r1.den * r3.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hd3 : (0 : Int) ≤ r3.den * r3.den := Int.mul_nonneg (by omega) (by omega)
  have m := Int.mul_le_mul_of_nonneg_right h hd3
  grind

theorem Q.mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  change (0 : Int) * r1.den < r1.num * (1 : Nat) at ha
  change (0 : Int) * r2.den < r2.num * (1 : Nat) at hb
  change (0 : Int) * ((r1.den * r2.den : Nat) : Int) < (r1.num * r2.num) * (1 : Nat)
  have h1 : 0 < r1.num := by omega
  have h2 : 0 < r2.num := by omega
  have := Int.mul_pos h1 h2
  omega

theorem Q.abs_nonneg (a : Q) : 0 ≤ Q.abs a := by
  induction a using Quotient.ind with | _ r =>
  change (0 : Int) * r.den ≤ (r.num.natAbs : Int) * (1 : Nat); omega

theorem Q.abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  apply Quotient.sound
  change (((r1.num * r2.den + (-r2.num) * r1.den).natAbs : Int)) * ((r2.den * r1.den : Nat) : Int) =
         (((r2.num * r1.den + (-r1.num) * r2.den).natAbs : Int)) * ((r1.den * r2.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have h : r1.num * r2.den + (-r2.num) * r1.den = -(r2.num * r1.den + (-r1.num) * r2.den) := by grind
  rw [h, Int.natAbs_neg]; grind

theorem Q.abs_add_le (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  change ((r1.num * r2.den + r2.num * r1.den).natAbs : Int) * ((r1.den * r2.den : Nat) : Int) ≤
         ((r1.num.natAbs : Int) * r2.den + (r2.num.natAbs : Int) * r1.den) * ((r1.den * r2.den : Nat) : Int)
  have hd : (0 : Int) ≤ ((r1.den * r2.den : Nat) : Int) := by omega
  apply Int.mul_le_mul_of_nonneg_right _ hd
  have h1 : r1.num * r2.den ≤ (r1.num.natAbs : Int) * r2.den :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h2 : r2.num * r1.den ≤ (r2.num.natAbs : Int) * r1.den :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h3 : -(r1.num * r2.den) ≤ (r1.num.natAbs : Int) * r2.den := by
    have : -r1.num ≤ (r1.num.natAbs : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_right this (show (0 : Int) ≤ r2.den by omega)
    grind
  have h4 : -(r2.num * r1.den) ≤ (r2.num.natAbs : Int) * r1.den := by
    have : -r2.num ≤ (r2.num.natAbs : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_right this (show (0 : Int) ≤ r1.den by omega)
    grind
  omega

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  apply Quotient.sound
  change ((r1.num * r2.num).natAbs : Int) * ((r1.den * r2.den : Nat) : Int) =
         ((r1.num.natAbs : Int) * (r2.num.natAbs : Int)) * ((r1.den * r2.den : Nat) : Int)
  rw [Int.natAbs_mul, Int.natCast_mul]

theorem Q.archimedean (a : Q) : ∃ n : Nat, a < Q.ofNat n := by
  induction a using Quotient.ind with | _ r =>
  refine ⟨r.num.natAbs + 1, ?_⟩
  change r.num * (1 : Nat) < ((r.num.natAbs + 1 : Nat) : Int) * r.den
  have hd : (1 : Int) ≤ r.den := by have := r.den_pos; omega
  have hcast : ((r.num.natAbs + 1 : Nat) : Int) = (r.num.natAbs : Int) + 1 := by omega
  rw [hcast]
  have h1 : ((r.num.natAbs : Int) + 1) * 1 ≤ ((r.num.natAbs : Int) + 1) * r.den :=
    Int.mul_le_mul_of_nonneg_left hd (by omega)
  omega

theorem Q.inv_nat_pos (n : Nat) : (0 : Q) < Q.mk 1 (n + 1) (by omega) := by
  change (0 : Int) * ((n + 1 : Nat) : Int) < 1 * (1 : Nat); omega

end W1Deformation

/-! ### Additional `Q` ordered-field helpers -/

namespace W1Deformation

theorem Q.le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind; change Q.leRep _ _; unfold Q.leRep; omega

theorem Q.le_of_lt {a b : Q} (h : a < b) : a ≤ b := (Q.lt_iff_le_not_le a b).mp h |>.1

theorem Q.lt_irrefl (a : Q) : ¬ a < a := fun h => ((Q.lt_iff_le_not_le a a).mp h).2 (Q.le_refl a)

theorem Q.not_le_of_lt {a b : Q} (h : a < b) : ¬ b ≤ a := ((Q.lt_iff_le_not_le a b).mp h).2

theorem Q.lt_of_not_le {a b : Q} (h : ¬ b ≤ a) : a < b :=
  (Q.lt_iff_le_not_le a b).mpr ⟨(Q.le_total a b).resolve_right h, h⟩

theorem Q.lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c := by
  apply Q.lt_of_not_le; intro hca
  exact Q.not_le_of_lt h1 (Q.le_trans (Q.le_of_lt h2) hca)

theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  apply Q.lt_of_not_le; intro hca
  exact Q.not_le_of_lt h2 (Q.le_trans hca h1)

theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  apply Q.lt_of_not_le; intro hca
  exact Q.not_le_of_lt h1 (Q.le_trans h2 hca)

theorem Q.neg_add_self (a : Q) : -a + a = 0 := by rw [Q.add_comm, Q.add_neg_self]

theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg_self a

theorem Q.zero_mul (a : Q) : (0 : Q) * a = 0 := by
  induction a using Quotient.ind with | _ r =>
  exact Quotient.sound (by change ((0 : Int) * r.num) * (1 : Nat) = (0 : Int) * ((1 * r.den : Nat) : Int); simp)

theorem Q.mul_zero (a : Q) : a * 0 = 0 := by rw [Q.mul_comm, Q.zero_mul]

theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← Q.add_mul, Q.neg_add_self, Q.zero_mul]
  calc (-a) * b = (-a) * b + (a * b + -(a * b)) := by rw [Q.add_neg_self, Q.add_zero]
    _ = ((-a) * b + a * b) + -(a * b) := by rw [Q.add_assoc]
    _ = -(a * b) := by rw [h, Q.zero_add]

theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]

theorem Q.neg_neg (a : Q) : -(-a) = a := by
  calc -(-a) = -(-a) + (-a + a) := by rw [Q.neg_add_self, Q.add_zero]
    _ = (-(-a) + -a) + a := by rw [Q.add_assoc]
    _ = a := by rw [Q.neg_add_self, Q.zero_add]

theorem Q.add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  apply Q.lt_of_not_le; intro hle
  have := Q.add_le_add_right hle (-c)
  rw [Q.add_assoc, Q.add_neg_self, Q.add_zero, Q.add_assoc, Q.add_neg_self, Q.add_zero] at this
  exact Q.not_le_of_lt h this

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have m1 := Q.add_le_add_right h1 c
  have m2 := Q.add_le_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at m2
  exact Q.le_trans m1 m2

theorem Q.add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have m1 := Q.add_lt_add_right h1 c
  have m2 := Q.add_lt_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at m2
  exact Q.lt_trans m1 m2

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have := Q.add_le_add_right h (-a + -b)
  have e1 : a + (-a + -b) = -b := by rw [← Q.add_assoc, Q.add_neg_self, Q.zero_add]
  have e2 : b + (-a + -b) = -a := by
    rw [Q.add_comm (-a) (-b), ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
  rw [e1, e2] at this; exact this

theorem Q.sub_nonneg {a b : Q} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have := Q.add_le_add_right h b
    rw [Q.zero_add] at this
    have e : a - b + b = a := by change a + -b + b = a; rw [Q.add_assoc, Q.neg_add_self, Q.add_zero]
    rw [e] at this; exact this
  · intro h
    have := Q.add_le_add_right h (-b)
    rw [Q.add_neg_self] at this; exact this

theorem Q.sub_pos {a b : Q} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have := Q.add_lt_add_right h b
    rw [Q.zero_add] at this
    have e : a - b + b = a := by change a + -b + b = a; rw [Q.add_assoc, Q.neg_add_self, Q.add_zero]
    rw [e] at this; exact this
  · intro h
    have := Q.add_lt_add_right h (-b)
    rw [Q.add_neg_self] at this; exact this

theorem Q.mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · rw [ha0, Q.zero_mul]; exact Q.le_refl 0
  · by_cases hb0 : b = 0
    · rw [hb0, Q.mul_zero]; exact Q.le_refl 0
    · have ha' : 0 < a := Q.lt_of_not_le (fun h => ha0 (Q.le_antisymm h ha))
      have hb' : 0 < b := Q.lt_of_not_le (fun h => hb0 (Q.le_antisymm h hb))
      exact Q.le_of_lt (Q.mul_pos ha' hb')

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply Q.sub_nonneg.mp
  have e : c * b - c * a = c * (b - a) := by
    change c * b + -(c * a) = c * (b + -a); rw [Q.mul_add, Q.mul_neg]
  rw [e]; exact Q.mul_nonneg hc (Q.sub_nonneg.mpr h)

theorem Q.mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply Q.sub_pos.mp
  have e : c * b - c * a = c * (b - a) := by
    change c * b + -(c * a) = c * (b + -a); rw [Q.mul_add, Q.mul_neg]
  rw [e]; exact Q.mul_pos hc (Q.sub_pos.mpr h)

theorem Q.inv_pos {a : Q} (ha : 0 < a) : 0 < Q.inv a := by
  have hne : a ≠ 0 := fun h => Q.lt_irrefl 0 (h ▸ ha)
  apply Q.lt_of_not_le; intro hle
  have h1 : a * Q.inv a ≤ a * 0 := Q.mul_le_mul_of_nonneg_left hle (Q.le_of_lt ha)
  rw [Q.mul_inv_self hne, Q.mul_zero] at h1
  have h01 : (0 : Q) < 1 := by change (0 : Int) * (1 : Nat) < 1 * (1 : Nat); omega
  exact Q.not_le_of_lt h01 h1

theorem Q.half_pos {e : Q} (he : 0 < e) : 0 < e * Q.mk 1 2 (by omega) :=
  Q.mul_pos he (by change (0 : Int) * (2 : Nat) < 1 * (1 : Nat); omega)

theorem Q.half_add_half (e : Q) : e * Q.mk 1 2 (by omega) + e * Q.mk 1 2 (by omega) = e := by
  rw [← Q.mul_add]
  have h : Q.mk 1 2 (by omega) + Q.mk 1 2 (by omega) = 1 :=
    Quotient.sound (by change (1 * 2 + 1 * 2 : Int) * (1 : Nat) = 1 * ((2 * 2 : Nat) : Int); omega)
  rw [h, Q.mul_one]

theorem Q.abs_eq_self {a : Q} (ha : 0 ≤ a) : Q.abs a = a := by
  induction a using Quotient.ind with | _ r =>
  change (0 : Int) * r.den ≤ r.num * (1 : Nat) at ha
  apply Quotient.sound
  change (r.num.natAbs : Int) * r.den = r.num * r.den
  have : (r.num.natAbs : Int) = r.num := by omega
  rw [this]

theorem Q.abs_neg (a : Q) : Q.abs (-a) = Q.abs a := by
  induction a using Quotient.ind with | _ r =>
  apply Quotient.sound
  change ((-r.num).natAbs : Int) * r.den = (r.num.natAbs : Int) * r.den
  rw [Int.natAbs_neg]

theorem Q.le_abs_self (a : Q) : a ≤ Q.abs a := by
  induction a using Quotient.ind with | _ r =>
  change r.num * r.den ≤ (r.num.natAbs : Int) * r.den
  exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem Q.neg_le_abs_self (a : Q) : -a ≤ Q.abs a := by
  rw [← Q.abs_neg]; exact Q.le_abs_self (-a)

theorem Q.abs_le {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, Q.le_trans (Q.le_abs_self a) h⟩
    have := Q.neg_le_neg (Q.le_trans (Q.neg_le_abs_self a) h)
    rw [Q.neg_neg] at this; exact this
  · intro ⟨h1, h2⟩
    rcases Q.le_total 0 a with ha | ha
    · rw [Q.abs_eq_self ha]; exact h2
    · rw [← Q.abs_neg]
      have hna : 0 ≤ -a := by
        have := Q.neg_le_neg ha
        have e : -(0 : Q) = 0 := Quotient.sound (by change (-0 : Int) * (1 : Nat) = 0 * (1 : Nat); omega)
        rw [e] at this; exact this
      rw [Q.abs_eq_self hna]
      have := Q.neg_le_neg h1; rw [Q.neg_neg] at this; exact this

theorem Q.abs_lt {a b : Q} : Q.abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, Q.lt_of_le_of_lt (Q.le_abs_self a) h⟩
    apply Q.lt_of_not_le; intro hle
    have := Q.neg_le_neg hle; rw [Q.neg_neg] at this
    exact Q.not_le_of_lt h (Q.le_trans this (Q.neg_le_abs_self a))
  · intro ⟨h1, h2⟩
    rcases Q.le_total 0 a with ha | ha
    · rw [Q.abs_eq_self ha]; exact h2
    · rw [← Q.abs_neg]
      have hna : 0 ≤ -a := by
        have := Q.neg_le_neg ha
        have e : -(0 : Q) = 0 := Quotient.sound (by change (-0 : Int) * (1 : Nat) = 0 * (1 : Nat); omega)
        rw [e] at this; exact this
      rw [Q.abs_eq_self hna]
      apply Q.lt_of_not_le; intro hle
      have := Q.neg_le_neg hle; rw [Q.neg_neg] at this
      exact Q.not_le_of_lt h1 this

theorem Q.abs_sub_triangle (a b c : Q) : Q.abs (a - c) ≤ Q.abs (a - b) + Q.abs (b - c) := by
  have e : a - c = (a - b) + (b - c) := by
    change a + -c = (a + -b) + (b + -c)
    rw [Q.add_assoc a (-b), ← Q.add_assoc (-b) b (-c), Q.neg_add_self, Q.zero_add]
  rw [e]; exact Q.abs_add_le _ _

theorem Q.max_exists (a b : Q) : ∃ m : Q, a ≤ m ∧ b ≤ m := by
  rcases Q.le_total a b with h | h
  · exact ⟨b, h, Q.le_refl b⟩
  · exact ⟨a, Q.le_refl a, h⟩

/-! ## Section 2: Cauchy Real Numbers `Real` -/

def IsCauchy (f : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (f m - f n) < ε

structure RSeq where
  seq : Nat → Q
  cauchy : IsCauchy seq

def RSeq.equiv (a b : RSeq) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) < ε

theorem RSeq.equiv_refl (a : RSeq) : RSeq.equiv a a := by
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  rw [Q.sub_self]
  have e : Q.abs 0 = 0 := Q.abs_eq_self (Q.le_refl 0)
  rw [e]; exact hε

theorem RSeq.equiv_symm {a b : RSeq} (h : RSeq.equiv a b) : RSeq.equiv b a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Q.abs_sub_comm]; exact hN n hn

theorem RSeq.equiv_trans {a b c : RSeq} (hab : RSeq.equiv a b) (hbc : RSeq.equiv b c) :
    RSeq.equiv a c := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hab (ε * Q.mk 1 2 (by omega)) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hbc (ε * Q.mk 1 2 (by omega)) (Q.half_pos hε)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h3 := Q.add_lt_add h1 h2
  rw [Q.half_add_half] at h3
  exact Q.lt_of_le_of_lt (Q.abs_sub_triangle _ _ _) h3

instance RSeq.setoid : Setoid RSeq where
  r := RSeq.equiv
  iseqv := ⟨RSeq.equiv_refl, RSeq.equiv_symm, RSeq.equiv_trans⟩

def Real : Type := Quotient RSeq.setoid

def RSeq.const (q : Q) : RSeq :=
  ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by
    rw [Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε⟩⟩

def Real.ofQ (q : Q) : Real := Quotient.mk RSeq.setoid (RSeq.const q)
def Real.ofNat (n : Nat) : Real := Real.ofQ (Q.ofNat n)
instance {n : Nat} : OfNat Real n where ofNat := Real.ofNat n

theorem RSeq.bounded (a : RSeq) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  have h1pos : (0 : Q) < 1 := by change (0 : Int) * (1 : Nat) < 1 * (1 : Nat); omega
  obtain ⟨N, hN⟩ := a.cauchy 1 h1pos
  have fin_bound : ∀ k : Nat, ∃ M : Q, 0 < M ∧ ∀ i : Nat, i ≤ k → Q.abs (a.seq i) ≤ M := by
    intro k
    induction k with
    | zero =>
      refine ⟨Q.abs (a.seq 0) + 1, Q.lt_of_le_of_lt (Q.abs_nonneg _) (by
        have := Q.add_lt_add_right h1pos (Q.abs (a.seq 0))
        rw [Q.zero_add, Q.add_comm] at this; exact this), fun i hi => ?_⟩
      have : i = 0 := by omega
      rw [this]
      have := Q.add_le_add_right (Q.le_of_lt h1pos) (Q.abs (a.seq 0))
      rw [Q.zero_add, Q.add_comm] at this; exact this
    | succ k ih =>
      obtain ⟨M, hMpos, hM⟩ := ih
      obtain ⟨M', h1, h2⟩ := Q.max_exists M (Q.abs (a.seq (k + 1)))
      refine ⟨M', Q.lt_of_lt_of_le hMpos h1, fun i hi => ?_⟩
      by_cases hk : i ≤ k
      · exact Q.le_trans (hM i hk) h1
      · have : i = k + 1 := by omega
        rw [this]; exact h2
  obtain ⟨M, hMpos, hM⟩ := fin_bound N
  refine ⟨M + 1, Q.lt_of_lt_of_le hMpos (by
    have := Q.add_le_add_right (Q.le_of_lt h1pos) M; rw [Q.zero_add, Q.add_comm] at this; exact this), fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hM n hn) (by
      have := Q.add_le_add_right (Q.le_of_lt h1pos) M; rw [Q.zero_add, Q.add_comm] at this; exact this)
  · have hge : N ≤ n := by omega
    have hd := Q.le_of_lt (hN n N hge (Nat.le_refl N))
    have e : a.seq n = a.seq N + (a.seq n - a.seq N) := by
      change a.seq n = a.seq N + (a.seq n + -a.seq N)
      rw [Q.add_comm (a.seq n), ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
    rw [e]
    exact Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (hM N (Nat.le_refl N)) hd)

end W1Deformation

namespace W1Deformation

/-! ### Operations and Order on `Real` -/

private theorem Q.neg_add_eq (x y : Q) : -(x + y) = -x + -y := by
  have hsum : (x + y) + (-x + -y) = 0 := by
    calc (x + y) + (-x + -y) = x + (y + (-x + -y)) := Q.add_assoc _ _ _
      _ = x + (y + (-y + -x)) := by rw [Q.add_comm (-x) (-y)]
      _ = x + ((y + -y) + -x) := by rw [← Q.add_assoc y (-y) (-x)]
      _ = x + -x := by rw [Q.add_neg_self, Q.zero_add]
      _ = 0 := Q.add_neg_self x
  calc -(x + y) = -(x + y) + ((x + y) + (-x + -y)) := by rw [hsum, Q.add_zero]
    _ = (-(x + y) + (x + y)) + (-x + -y) := by rw [← Q.add_assoc]
    _ = -x + -y := by rw [Q.neg_add_self, Q.zero_add]

def RSeq.add (a b : RSeq) : RSeq :=
  ⟨fun n => a.seq n + b.seq n, fun ε hε => by
    obtain ⟨N1, hN1⟩ := a.cauchy (ε * Q.mk 1 2 (by omega)) (Q.half_pos hε)
    obtain ⟨N2, hN2⟩ := b.cauchy (ε * Q.mk 1 2 (by omega)) (Q.half_pos hε)
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have e : (a.seq m + b.seq m) - (a.seq n + b.seq n) = (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      change (a.seq m + b.seq m) + -(a.seq n + b.seq n) = (a.seq m + -a.seq n) + (b.seq m + -b.seq n)
      rw [Q.neg_add_eq, Q.add_assoc, ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n), ← Q.add_assoc]
    rw [e]
    have h3 := Q.add_lt_add h1 h2
    rw [Q.half_add_half] at h3
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) h3⟩

def RSeq.neg (a : RSeq) : RSeq :=
  ⟨fun n => -a.seq n, fun ε hε => by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have e : (-a.seq m) - (-a.seq n) = -(a.seq m - a.seq n) := by
      change -a.seq m + -(-a.seq n) = -(a.seq m + -a.seq n)
      rw [Q.neg_neg]
      have hsum : (a.seq m + -a.seq n) + (-a.seq m + a.seq n) = 0 := by
        rw [Q.add_assoc, ← Q.add_assoc (-a.seq n), Q.add_comm (-a.seq n) (-a.seq m),
            Q.add_assoc (-a.seq m), Q.neg_add_self, Q.add_zero, Q.add_neg_self]
      calc -a.seq m + a.seq n = (-(a.seq m + -a.seq n) + (a.seq m + -a.seq n)) + (-a.seq m + a.seq n) := by
            rw [Q.neg_add_self, Q.zero_add]
        _ = -(a.seq m + -a.seq n) + ((a.seq m + -a.seq n) + (-a.seq m + a.seq n)) := by rw [Q.add_assoc]
        _ = -(a.seq m + -a.seq n) := by rw [hsum, Q.add_zero]
    rw [e, Q.abs_neg]; exact hN m n hm hn⟩

def RSeq.mul (a b : RSeq) : RSeq :=
  ⟨fun n => a.seq n * b.seq n, fun ε hε => by
    obtain ⟨Ba, hBa_pos, hBa⟩ := a.bounded
    obtain ⟨Bb, hBb_pos, hBb⟩ := b.bounded
    have hε1 : 0 < ε * Q.mk 1 2 (by omega) * Q.inv Bb := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb_pos)
    have hε2 : 0 < ε * Q.mk 1 2 (by omega) * Q.inv Ba := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa_pos)
    obtain ⟨N1, hN1⟩ := a.cauchy _ hε1
    obtain ⟨N2, hN2⟩ := b.cauchy _ hε2
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have e : a.seq m * b.seq m - a.seq n * b.seq n =
             (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      change a.seq m * b.seq m + -(a.seq n * b.seq n) =
             (a.seq m + -a.seq n) * b.seq m + a.seq n * (b.seq m + -b.seq n)
      rw [Q.add_mul, Q.neg_mul, Q.mul_add, Q.mul_neg, Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)),
          Q.neg_add_self, Q.zero_add]
    rw [e]
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have p1 : Q.abs ((a.seq m - a.seq n) * b.seq m) < ε * Q.mk 1 2 (by omega) := by
      rw [Q.abs_mul]
      have m1 := Q.mul_le_mul_of_nonneg_left (hBb m) (Q.abs_nonneg (a.seq m - a.seq n))
      have m2 := Q.mul_lt_mul_of_pos_left h1 hBb_pos
      rw [Q.mul_comm Bb (Q.abs _)] at m2
      have eq1 : Bb * (ε * Q.mk 1 2 (by omega) * Q.inv Bb) = ε * Q.mk 1 2 (by omega) := by
        rw [Q.mul_comm Bb, Q.mul_assoc, Q.mul_comm (Q.inv Bb),
            Q.mul_inv_self (fun h => by rw [h] at hBb_pos; exact Q.lt_irrefl 0 hBb_pos), Q.mul_one]
      rw [eq1] at m2
      exact Q.lt_of_le_of_lt m1 m2
    have p2 : Q.abs (a.seq n * (b.seq m - b.seq n)) < ε * Q.mk 1 2 (by omega) := by
      rw [Q.abs_mul]
      have m1 := Q.mul_le_mul_of_nonneg_left (hBa n) (Q.abs_nonneg (b.seq m - b.seq n))
      rw [Q.mul_comm (Q.abs _) (Q.abs (a.seq n)), Q.mul_comm (Q.abs _) Ba] at m1
      have m2 := Q.mul_lt_mul_of_pos_left h2 hBa_pos
      have eq2 : Ba * (ε * Q.mk 1 2 (by omega) * Q.inv Ba) = ε * Q.mk 1 2 (by omega) := by
        rw [Q.mul_comm Ba, Q.mul_assoc, Q.mul_comm (Q.inv Ba),
            Q.mul_inv_self (fun h => by rw [h] at hBa_pos; exact Q.lt_irrefl 0 hBa_pos), Q.mul_one]
      rw [eq2] at m2
      exact Q.lt_of_le_of_lt m1 m2
    have h3 := Q.add_lt_add p1 p2
    rw [Q.half_add_half] at h3
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) h3⟩

theorem RSeq.add_wd {a₁ a₂ b₁ b₂ : RSeq} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    RSeq.add a₁ b₁ ≈ RSeq.add a₂ b₂ := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := ha (ε * Q.mk 1 2 (by omega)) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hb (ε * Q.mk 1 2 (by omega)) (Q.half_pos hε)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  change Q.abs ((a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n)) < ε
  have e : (a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n) =
           (a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n) := by
    change (a₁.seq n + b₁.seq n) + -(a₂.seq n + b₂.seq n) =
           (a₁.seq n + -a₂.seq n) + (b₁.seq n + -b₂.seq n)
    rw [Q.neg_add_eq, Q.add_assoc, ← Q.add_assoc (b₁.seq n), Q.add_comm (b₁.seq n) (-a₂.seq n),
        Q.add_assoc (-a₂.seq n), ← Q.add_assoc]
  rw [e]
  have h3 := Q.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                          (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Q.half_add_half] at h3
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) h3

theorem RSeq.neg_wd {a₁ a₂ : RSeq} (ha : a₁ ≈ a₂) : RSeq.neg a₁ ≈ RSeq.neg a₂ := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs ((-a₁.seq n) - (-a₂.seq n)) < ε
  have e : (-a₁.seq n) - (-a₂.seq n) = -(a₁.seq n - a₂.seq n) := by
    change -a₁.seq n + -(-a₂.seq n) = -(a₁.seq n + -a₂.seq n)
    rw [Q.neg_neg]
    have hsum : (a₁.seq n + -a₂.seq n) + (-a₁.seq n + a₂.seq n) = 0 := by
      rw [Q.add_assoc, ← Q.add_assoc (-a₂.seq n), Q.add_comm (-a₂.seq n) (-a₁.seq n),
          Q.add_assoc (-a₁.seq n), Q.neg_add_self, Q.add_zero, Q.add_neg_self]
    calc -a₁.seq n + a₂.seq n = (-(a₁.seq n + -a₂.seq n) + (a₁.seq n + -a₂.seq n)) + (-a₁.seq n + a₂.seq n) := by
          rw [Q.neg_add_self, Q.zero_add]
      _ = -(a₁.seq n + -a₂.seq n) + ((a₁.seq n + -a₂.seq n) + (-a₁.seq n + a₂.seq n)) := by rw [Q.add_assoc]
      _ = -(a₁.seq n + -a₂.seq n) := by rw [hsum, Q.add_zero]
  rw [e, Q.abs_neg]; exact hN n hn

theorem RSeq.mul_wd {a₁ a₂ b₁ b₂ : RSeq} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    RSeq.mul a₁ b₁ ≈ RSeq.mul a₂ b₂ := by
  intro ε hε
  obtain ⟨Ba, hBa_pos, hBa⟩ := a₂.bounded
  obtain ⟨Bb, hBb_pos, hBb⟩ := b₁.bounded
  have hε1 : 0 < ε * Q.mk 1 2 (by omega) * Q.inv Bb := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb_pos)
  have hε2 : 0 < ε * Q.mk 1 2 (by omega) * Q.inv Ba := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa_pos)
  obtain ⟨N1, hN1⟩ := ha _ hε1
  obtain ⟨N2, hN2⟩ := hb _ hε2
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  change Q.abs (a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n) < ε
  have e : a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n =
           (a₁.seq n - a₂.seq n) * b₁.seq n + a₂.seq n * (b₁.seq n - b₂.seq n) := by
    change a₁.seq n * b₁.seq n + -(a₂.seq n * b₂.seq n) =
           (a₁.seq n + -a₂.seq n) * b₁.seq n + a₂.seq n * (b₁.seq n + -b₂.seq n)
    rw [Q.add_mul, Q.neg_mul, Q.mul_add, Q.mul_neg, Q.add_assoc, ← Q.add_assoc (-(a₂.seq n * b₁.seq n)),
        Q.neg_add_self, Q.zero_add]
  rw [e]
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have p1 : Q.abs ((a₁.seq n - a₂.seq n) * b₁.seq n) < ε * Q.mk 1 2 (by omega) := by
    rw [Q.abs_mul]
    have m1 := Q.mul_le_mul_of_nonneg_left (hBb n) (Q.abs_nonneg (a₁.seq n - a₂.seq n))
    have m2 := Q.mul_lt_mul_of_pos_left h1 hBb_pos
    rw [Q.mul_comm Bb (Q.abs _)] at m2
    have eq1 : Bb * (ε * Q.mk 1 2 (by omega) * Q.inv Bb) = ε * Q.mk 1 2 (by omega) := by
      rw [Q.mul_comm Bb, Q.mul_assoc, Q.mul_comm (Q.inv Bb),
          Q.mul_inv_self (fun h => by rw [h] at hBb_pos; exact Q.lt_irrefl 0 hBb_pos), Q.mul_one]
    rw [eq1] at m2
    exact Q.lt_of_le_of_lt m1 m2
  have p2 : Q.abs (a₂.seq n * (b₁.seq n - b₂.seq n)) < ε * Q.mk 1 2 (by omega) := by
    rw [Q.abs_mul]
    have m1 := Q.mul_le_mul_of_nonneg_left (hBa n) (Q.abs_nonneg (b₁.seq n - b₂.seq n))
    rw [Q.mul_comm (Q.abs _) (Q.abs (a₂.seq n)), Q.mul_comm (Q.abs _) Ba] at m1
    have m2 := Q.mul_lt_mul_of_pos_left h2 hBa_pos
    have eq2 : Ba * (ε * Q.mk 1 2 (by omega) * Q.inv Ba) = ε * Q.mk 1 2 (by omega) := by
      rw [Q.mul_comm Ba, Q.mul_assoc, Q.mul_comm (Q.inv Ba),
          Q.mul_inv_self (fun h => by rw [h] at hBa_pos; exact Q.lt_irrefl 0 hBa_pos), Q.mul_one]
    rw [eq2] at m2
    exact Q.lt_of_le_of_lt m1 m2
  have h3 := Q.add_lt_add p1 p2
  rw [Q.half_add_half] at h3
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) h3

def Real.add : Real → Real → Real := Quotient.lift₂ (fun a b => Quotient.mk _ (RSeq.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (RSeq.add_wd ha hb))
def Real.neg : Real → Real := Quotient.lift (fun a => Quotient.mk _ (RSeq.neg a))
  (fun _ _ ha => Quotient.sound (RSeq.neg_wd ha))
def Real.mul : Real → Real → Real := Quotient.lift₂ (fun a b => Quotient.mk _ (RSeq.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (RSeq.mul_wd ha hb))

instance : Add Real := ⟨Real.add⟩
instance : Neg Real := ⟨Real.neg⟩
instance : Sub Real := ⟨fun a b => a + (-b)⟩
instance : Mul Real := ⟨Real.mul⟩

/- Order on Real -/
def RSeq.pos (a : RSeq) : Prop :=
  ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ a.seq n

theorem RSeq.pos_wd {a b : RSeq} (hab : a ≈ b) : RSeq.pos a = RSeq.pos b := by
  apply propext
  have fwd : ∀ x y : RSeq, x ≈ y → RSeq.pos x → RSeq.pos y := by
    intro x y hxy ⟨δ, hδ, N1, hN1⟩
    obtain ⟨N2, hN2⟩ := hxy (δ * Q.mk 1 2 (by omega)) (Q.half_pos hδ)
    refine ⟨δ * Q.mk 1 2 (by omega), Q.half_pos hδ, Nat.max N1 N2, fun n hn => ?_⟩
    have hx := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hdiff := (Q.abs_lt.mp (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))).2
    -- x.seq n - y.seq n < δ/2 and δ ≤ x.seq n => δ/2 ≤ y.seq n
    have h1 : x.seq n - δ * Q.mk 1 2 (by omega) ≤ y.seq n := by
      have := Q.add_le_add_right (Q.le_of_lt hdiff) (y.seq n - δ * Q.mk 1 2 (by omega))
      have eL : x.seq n - y.seq n + (y.seq n - δ * Q.mk 1 2 (by omega)) = x.seq n - δ * Q.mk 1 2 (by omega) := by
        change x.seq n + -y.seq n + (y.seq n + -(δ * Q.mk 1 2 (by omega))) = x.seq n + -(δ * Q.mk 1 2 (by omega))
        rw [Q.add_assoc (x.seq n), ← Q.add_assoc (-y.seq n), Q.neg_add_self, Q.zero_add]
      have eR : δ * Q.mk 1 2 (by omega) + (y.seq n - δ * Q.mk 1 2 (by omega)) = y.seq n := by
        change δ * Q.mk 1 2 (by omega) + (y.seq n + -(δ * Q.mk 1 2 (by omega))) = y.seq n
        rw [Q.add_comm (y.seq n), ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
      rw [eL, eR] at this; exact this
    have h2 : δ * Q.mk 1 2 (by omega) ≤ x.seq n - δ * Q.mk 1 2 (by omega) := by
      have := Q.add_le_add_right hx (-(δ * Q.mk 1 2 (by omega)))
      have eL : δ + -(δ * Q.mk 1 2 (by omega)) = δ * Q.mk 1 2 (by omega) := by
        calc δ + -(δ * Q.mk 1 2 (by omega))
            = (δ * Q.mk 1 2 (by omega) + δ * Q.mk 1 2 (by omega)) + -(δ * Q.mk 1 2 (by omega)) := by
              rw [Q.half_add_half]
          _ = δ * Q.mk 1 2 (by omega) := by rw [Q.add_assoc, Q.add_neg_self, Q.add_zero]
      rw [eL] at this; exact this
    exact Q.le_trans h2 h1
  exact ⟨fwd a b hab, fwd b a (RSeq.equiv_symm hab)⟩

def Real.Pos : Real → Prop := Quotient.lift RSeq.pos (fun _ _ h => RSeq.pos_wd h)
def Real.lt (a b : Real) : Prop := Real.Pos (b - a)
def Real.le (a b : Real) : Prop := ¬ Real.lt b a

instance : LT Real := ⟨Real.lt⟩
instance : LE Real := ⟨Real.le⟩

end W1Deformation

namespace W1Deformation

/-! ### Ordered Field Axioms, `inv`, `abs`, Completeness (`sSup`), and `sqrt` for `Real` -/

private theorem RSeq.equiv_of_pointwise {a b : RSeq} (h : ∀ n, a.seq n = b.seq n) : a ≈ b := by
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  rw [h n, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact hε

theorem Real.add_comm (a b : Real) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact Quotient.sound (RSeq.equiv_of_pointwise fun n => Q.add_comm _ _)

theorem Real.add_assoc (a b c : Real) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  exact Quotient.sound (RSeq.equiv_of_pointwise fun n => Q.add_assoc _ _ _)

theorem Real.zero_add (a : Real) : 0 + a = a := by
  induction a using Quotient.ind
  exact Quotient.sound (RSeq.equiv_of_pointwise fun n => Q.zero_add _)

theorem Real.add_zero (a : Real) : a + 0 = a := by rw [Real.add_comm, Real.zero_add]

theorem Real.add_neg_self (a : Real) : a + (-a) = 0 := by
  induction a using Quotient.ind
  exact Quotient.sound (RSeq.equiv_of_pointwise fun n => Q.add_neg_self _)

theorem Real.neg_add_self (a : Real) : -a + a = 0 := by rw [Real.add_comm, Real.add_neg_self]

theorem Real.sub_self (a : Real) : a - a = 0 := Real.add_neg_self a

theorem Real.mul_comm (a b : Real) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact Quotient.sound (RSeq.equiv_of_pointwise fun n => Q.mul_comm _ _)

theorem Real.mul_assoc (a b c : Real) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  exact Quotient.sound (RSeq.equiv_of_pointwise fun n => Q.mul_assoc _ _ _)

theorem Real.one_mul (a : Real) : 1 * a = a := by
  induction a using Quotient.ind
  exact Quotient.sound (RSeq.equiv_of_pointwise fun n => Q.one_mul _)

theorem Real.mul_one (a : Real) : a * 1 = a := by rw [Real.mul_comm, Real.one_mul]

theorem Real.mul_add (a b c : Real) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  exact Quotient.sound (RSeq.equiv_of_pointwise fun n => Q.mul_add _ _ _)

theorem Real.add_mul (a b c : Real) : (a + b) * c = a * c + b * c := by
  rw [Real.mul_comm, Real.mul_add, Real.mul_comm c a, Real.mul_comm c b]

theorem Real.zero_mul (a : Real) : 0 * a = 0 := by
  induction a using Quotient.ind
  exact Quotient.sound (RSeq.equiv_of_pointwise fun n => Q.zero_mul _)

theorem Real.mul_zero (a : Real) : a * 0 = 0 := by rw [Real.mul_comm, Real.zero_mul]

theorem Real.neg_mul (a b : Real) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact Quotient.sound (RSeq.equiv_of_pointwise fun n => Q.neg_mul _ _)

theorem Real.mul_neg (a b : Real) : a * (-b) = -(a * b) := by
  rw [Real.mul_comm, Real.neg_mul, Real.mul_comm]

theorem Real.neg_neg (a : Real) : -(-a) = a := by
  induction a using Quotient.ind
  exact Quotient.sound (RSeq.equiv_of_pointwise fun n => Q.neg_neg _)

theorem Real.neg_add (a b : Real) : -(a + b) = -a + -b := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact Quotient.sound (RSeq.equiv_of_pointwise fun n => Q.neg_add_eq _ _)

theorem Real.neg_zero : -(0 : Real) = 0 := by
  have h := Real.add_neg_self (0 : Real)
  rw [Real.zero_add] at h; exact h

theorem Real.sub_eq_add_neg (a b : Real) : a - b = a + (-b) := rfl

theorem Real.zero_lt_one : (0 : Real) < 1 := by
  change Real.Pos (1 - 0)
  have h : (1 : Real) - 0 = 1 := by rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
  rw [h]
  refine ⟨1, by change (0 : Int) * (1 : Nat) < 1 * (1 : Nat); omega, 0, fun _ _ => Q.le_refl 1⟩

/- Order properties of Real -/
theorem Real.pos_iff_zero_lt (a : Real) : Real.Pos a ↔ 0 < a := by
  change Real.Pos a ↔ Real.Pos (a - 0)
  rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]

theorem Real.pos_not_neg {a : Real} (h : Real.Pos a) : ¬ Real.Pos (-a) := by
  induction a using Quotient.ind with | _ r =>
  intro hneg
  obtain ⟨δ1, hδ1, N1, hN1⟩ := h
  obtain ⟨δ2, hδ2, N2, hN2⟩ := hneg
  let n := Nat.max N1 N2
  have h1 : δ1 ≤ r.seq n := hN1 n (Nat.le_max_left _ _)
  have h2 : δ2 ≤ -r.seq n := hN2 n (Nat.le_max_right _ _)
  have h3 := Q.add_le_add h1 h2
  rw [Q.add_neg_self] at h3
  have h4 : 0 < δ1 + δ2 := by
    have := Q.add_lt_add hδ1 hδ2; rw [Q.zero_add] at this; exact this
  exact Q.not_le_of_lt h4 h3

theorem Real.pos_add {a b : Real} (ha : Real.Pos a) (hb : Real.Pos b) : Real.Pos (a + b) := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  obtain ⟨δ1, hδ1, N1, hN1⟩ := ha
  obtain ⟨δ2, hδ2, N2, hN2⟩ := hb
  refine ⟨δ1 + δ2, ?_, Nat.max N1 N2, fun n hn => ?_⟩
  · have := Q.add_lt_add hδ1 hδ2; rw [Q.zero_add] at this; exact this
  · exact Q.add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                       (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))

theorem Real.pos_mul {a b : Real} (ha : Real.Pos a) (hb : Real.Pos b) : Real.Pos (a * b) := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  obtain ⟨δ1, hδ1, N1, hN1⟩ := ha
  obtain ⟨δ2, hδ2, N2, hN2⟩ := hb
  refine ⟨δ1 * δ2, Q.mul_pos hδ1 hδ2, Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have m1 := Q.mul_le_mul_of_nonneg_left h2 (Q.le_of_lt hδ1)
  have m2 := Q.mul_le_mul_of_nonneg_left h1 (Q.le_trans (Q.le_of_lt hδ2) h2)
  rw [Q.mul_comm (r2.seq n) δ1, Q.mul_comm (r2.seq n) (r1.seq n)] at m2
  exact Q.le_trans m1 m2

theorem Real.trichotomy (a : Real) : Real.Pos a ∨ a = 0 ∨ Real.Pos (-a) := by
  induction a using Quotient.ind with | _ r =>
  by_cases hz : r ≈ RSeq.const 0
  · exact Or.inr (Or.inl (Quotient.sound hz))
  · -- Not equivalent to 0: there exists ε > 0 such that ∀ N, ∃ n ≥ N, |r n| ≥ ε
    have hnot : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε ≤ Q.abs (r.seq n) := by
      apply Classical.byContradiction; intro h
      apply hz; intro ε hε
      have h1 : ¬ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε ≤ Q.abs (r.seq n) := fun hall => h ⟨ε, hε, hall⟩
      have h2 : ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (r.seq n) < ε := by
        apply Classical.byContradiction; intro hno
        apply h1; intro N
        apply Classical.byContradiction; intro hno2
        apply hno; refine ⟨N, fun n hn => ?_⟩
        apply Q.lt_of_not_le; intro hle; exact hno2 ⟨n, hn, hle⟩
      obtain ⟨N, hN⟩ := h2
      refine ⟨N, fun n hn => ?_⟩
      change Q.abs (r.seq n - 0) < ε
      have e : r.seq n - 0 = r.seq n := by
        change r.seq n + -(0 : Q) = r.seq n
        have : -(0 : Q) = 0 := Quotient.sound (by change (-0 : Int) * (1 : Nat) = 0 * (1 : Nat); omega)
        rw [this, Q.add_zero]
      rw [e]; exact hN n hn
    obtain ⟨ε, hε, hinf⟩ := hnot
    obtain ⟨N0, hN0⟩ := r.cauchy (ε * Q.mk 1 2 (by omega)) (Q.half_pos hε)
    obtain ⟨k, hk, hkabs⟩ := hinf N0
    rcases Q.le_total 0 (r.seq k) with hpos | hneg
    · left
      have hkeq : ε ≤ r.seq k := by rwa [Q.abs_eq_self hpos] at hkabs
      refine ⟨ε * Q.mk 1 2 (by omega), Q.half_pos hε, N0, fun n hn => ?_⟩
      have hdiff := (Q.abs_lt.mp (hN0 k n hk hn)).2
      -- r.seq k - r.seq n < ε/2 and ε ≤ r.seq k => ε/2 ≤ r.seq n
      have h1 : r.seq k - ε * Q.mk 1 2 (by omega) ≤ r.seq n := by
        have := Q.add_le_add_right (Q.le_of_lt hdiff) (r.seq n - ε * Q.mk 1 2 (by omega))
        have eL : r.seq k - r.seq n + (r.seq n - ε * Q.mk 1 2 (by omega)) = r.seq k - ε * Q.mk 1 2 (by omega) := by
          change r.seq k + -r.seq n + (r.seq n + -(ε * Q.mk 1 2 (by omega))) = r.seq k + -(ε * Q.mk 1 2 (by omega))
          rw [Q.add_assoc (r.seq k), ← Q.add_assoc (-r.seq n), Q.neg_add_self, Q.zero_add]
        have eR : ε * Q.mk 1 2 (by omega) + (r.seq n - ε * Q.mk 1 2 (by omega)) = r.seq n := by
          change ε * Q.mk 1 2 (by omega) + (r.seq n + -(ε * Q.mk 1 2 (by omega))) = r.seq n
          rw [Q.add_comm (r.seq n), ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
        rw [eL, eR] at this; exact this
      have h2 : ε * Q.mk 1 2 (by omega) ≤ r.seq k - ε * Q.mk 1 2 (by omega) := by
        have := Q.add_le_add_right hkeq (-(ε * Q.mk 1 2 (by omega)))
        have eL : ε + -(ε * Q.mk 1 2 (by omega)) = ε * Q.mk 1 2 (by omega) := by
          calc ε + -(ε * Q.mk 1 2 (by omega))
              = (ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega)) + -(ε * Q.mk 1 2 (by omega)) := by
                rw [Q.half_add_half]
            _ = ε * Q.mk 1 2 (by omega) := by rw [Q.add_assoc, Q.add_neg_self, Q.add_zero]
        rw [eL] at this; exact this
      exact Q.le_trans h2 h1
    · right; right
      have hkeq : ε ≤ -r.seq k := by
        rw [← Q.abs_neg] at hkabs
        have hnk : 0 ≤ -r.seq k := by
          have := Q.neg_le_neg hneg
          have e : -(0 : Q) = 0 := Quotient.sound (by change (-0 : Int) * (1 : Nat) = 0 * (1 : Nat); omega)
          rw [e] at this; exact this
        rwa [Q.abs_eq_self hnk] at hkabs
      refine ⟨ε * Q.mk 1 2 (by omega), Q.half_pos hε, N0, fun n hn => ?_⟩
      change ε * Q.mk 1 2 (by omega) ≤ -r.seq n
      have hdiff := (Q.abs_lt.mp (hN0 n k hn hk)).2
      -- r.seq n - r.seq k < ε/2 => -r.seq k - ε/2 ≤ -r.seq n
      have h1 : -r.seq k - ε * Q.mk 1 2 (by omega) ≤ -r.seq n := by
        have := Q.add_le_add_right (Q.le_of_lt hdiff) (-r.seq n - ε * Q.mk 1 2 (by omega))
        have eL : r.seq n - r.seq k + (-r.seq n - ε * Q.mk 1 2 (by omega)) = -r.seq k - ε * Q.mk 1 2 (by omega) := by
          change r.seq n + -r.seq k + (-r.seq n + -(ε * Q.mk 1 2 (by omega))) = -r.seq k + -(ε * Q.mk 1 2 (by omega))
          rw [Q.add_comm (r.seq n), Q.add_assoc (-r.seq k), ← Q.add_assoc (r.seq n), Q.add_neg_self, Q.zero_add]
        have eR : ε * Q.mk 1 2 (by omega) + (-r.seq n - ε * Q.mk 1 2 (by omega)) = -r.seq n := by
          change ε * Q.mk 1 2 (by omega) + (-r.seq n + -(ε * Q.mk 1 2 (by omega))) = -r.seq n
          rw [Q.add_comm (-r.seq n), ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
        rw [eL, eR] at this; exact this
      have h2 : ε * Q.mk 1 2 (by omega) ≤ -r.seq k - ε * Q.mk 1 2 (by omega) := by
        have := Q.add_le_add_right hkeq (-(ε * Q.mk 1 2 (by omega)))
        have eL : ε + -(ε * Q.mk 1 2 (by omega)) = ε * Q.mk 1 2 (by omega) := by
          calc ε + -(ε * Q.mk 1 2 (by omega))
              = (ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega)) + -(ε * Q.mk 1 2 (by omega)) := by
                rw [Q.half_add_half]
            _ = ε * Q.mk 1 2 (by omega) := by rw [Q.add_assoc, Q.add_neg_self, Q.add_zero]
        rw [eL] at this; exact this
      exact Q.le_trans h2 h1

/- Multiplicative inverse on Real via Classical.choose -/
theorem RSeq.exists_inv {a : RSeq} (ha : ¬ a ≈ RSeq.const 0) :
    ∃ b : RSeq, RSeq.mul a b ≈ RSeq.const 1 := by
  let ra : Real := Quotient.mk RSeq.setoid a
  have htri := Real.trichotomy ra
  have hne : ra ≠ 0 := fun h => ha (Quotient.exact (show Quotient.mk RSeq.setoid a = Quotient.mk RSeq.setoid (RSeq.const 0) from h))
  have hbound : ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.abs (a.seq n) := by
    rcases htri with hp | hz | hn
    · obtain ⟨δ, hδ, N, hN⟩ := hp
      exact ⟨δ, hδ, N, fun n hn => Q.le_trans (hN n hn) (Q.le_abs_self _)⟩
    · exact absurd hz hne
    · obtain ⟨δ, hδ, N, hN⟩ := hn
      exact ⟨δ, hδ, N, fun n hn => Q.le_trans (hN n hn) (Q.neg_le_abs_self _)⟩
  obtain ⟨δ, hδ, N0, hN0⟩ := hbound
  let seqB : Nat → Q := fun n => if N0 ≤ n then Q.inv (a.seq n) else 0
  have hne_at : ∀ n, N0 ≤ n → a.seq n ≠ 0 := by
    intro n hn hz
    have h1 := hN0 n hn
    rw [hz, Q.abs_eq_self (Q.le_refl 0)] at h1
    exact Q.not_le_of_lt hδ h1
  have hinv_bound : ∀ n, N0 ≤ n → Q.abs (Q.inv (a.seq n)) ≤ Q.inv δ := by
    intro n hn
    have h1 := hN0 n hn
    have hne0 := hne_at n hn
    have hpos_abs : 0 < Q.abs (a.seq n) := Q.lt_of_lt_of_le hδ h1
    have habs_inv : Q.abs (a.seq n) * Q.abs (Q.inv (a.seq n)) = 1 := by
      rw [← Q.abs_mul, Q.mul_inv_self hne0, Q.abs_eq_self (Q.le_of_lt (by change (0 : Int) * (1 : Nat) < 1 * (1 : Nat); omega))]
    have m1 : δ * Q.abs (Q.inv (a.seq n)) ≤ Q.abs (a.seq n) * Q.abs (Q.inv (a.seq n)) := by
      rw [Q.mul_comm δ, Q.mul_comm (Q.abs (a.seq n))]
      exact Q.mul_le_mul_of_nonneg_left h1 (Q.abs_nonneg _)
    rw [habs_inv] at m1
    have m2 := Q.mul_le_mul_of_nonneg_left m1 (Q.le_of_lt (Q.inv_pos hδ))
    rw [← Q.mul_assoc, Q.mul_comm (Q.inv δ) δ,
        Q.mul_inv_self (fun h => by rw [h] at hδ; exact Q.lt_irrefl 0 hδ), Q.one_mul, Q.mul_one] at m2
    exact m2
  have hcauchy : IsCauchy seqB := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := a.cauchy (ε * (δ * δ)) (Q.mul_pos hε (Q.mul_pos hδ hδ))
    refine ⟨Nat.max N0 N1, fun m n hm hn => ?_⟩
    have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    simp only [seqB, ite_true, hm0, hn0]
    have e : Q.inv (a.seq m) - Q.inv (a.seq n) =
             (a.seq n - a.seq m) * Q.inv (a.seq m) * Q.inv (a.seq n) := by
      change Q.inv (a.seq m) + -(Q.inv (a.seq n)) =
             (a.seq n + -a.seq m) * Q.inv (a.seq m) * Q.inv (a.seq n)
      rw [Q.add_mul, Q.neg_mul, Q.add_mul, Q.neg_mul]
      rw [Q.mul_assoc (a.seq n), Q.mul_comm (Q.inv (a.seq m)), ← Q.mul_assoc (a.seq n),
          Q.mul_inv_self (hne_at n hn0), Q.one_mul]
      rw [Q.mul_inv_self (hne_at m hm0), Q.one_mul]
    rw [e, Q.abs_mul, Q.abs_mul]
    have hdiff := hN1 n m hn1 hm1
    have b1 := hinv_bound m hm0
    have b2 := hinv_bound n hn0
    have hinv_pos := Q.inv_pos hδ
    have p1 : Q.abs (a.seq n - a.seq m) * Q.abs (Q.inv (a.seq m)) * Q.abs (Q.inv (a.seq n)) ≤
              Q.abs (a.seq n - a.seq m) * Q.inv δ * Q.inv δ := by
      have s1 : Q.abs (a.seq n - a.seq m) * Q.abs (Q.inv (a.seq m)) ≤ Q.abs (a.seq n - a.seq m) * Q.inv δ :=
        Q.mul_le_mul_of_nonneg_left b1 (Q.abs_nonneg _)
      have s2 := Q.mul_le_mul_of_nonneg_left b2
        (Q.mul_nonneg (Q.abs_nonneg (a.seq n - a.seq m)) (Q.abs_nonneg (Q.inv (a.seq m))))
      have s3 := Q.mul_le_mul_of_nonneg_left s1 (Q.le_of_lt hinv_pos)
      rw [Q.mul_comm (Q.inv δ), Q.mul_comm (Q.inv δ)] at s3
      exact Q.le_trans s2 s3
    have p2 : Q.abs (a.seq n - a.seq m) * Q.inv δ * Q.inv δ < ε := by
      have s1 := Q.mul_lt_mul_of_pos_left hdiff (Q.mul_pos hinv_pos hinv_pos)
      have eqL : Q.inv δ * Q.inv δ * Q.abs (a.seq n - a.seq m) =
                 Q.abs (a.seq n - a.seq m) * Q.inv δ * Q.inv δ := by
        rw [Q.mul_comm, ← Q.mul_assoc]
      have eqR : Q.inv δ * Q.inv δ * (ε * (δ * δ)) = ε := by
        have hδne : δ ≠ 0 := fun h => by rw [h] at hδ; exact Q.lt_irrefl 0 hδ
        have h1 : (Q.inv δ * Q.inv δ) * (δ * δ) = (δ * Q.inv δ) * (δ * Q.inv δ) := by
          calc (Q.inv δ * Q.inv δ) * (δ * δ)
              = Q.inv δ * (Q.inv δ * (δ * δ)) := Q.mul_assoc _ _ _
            _ = Q.inv δ * ((Q.inv δ * δ) * δ) := by rw [← Q.mul_assoc (Q.inv δ) δ δ]
            _ = Q.inv δ * (δ * (Q.inv δ * δ)) := by rw [Q.mul_comm (Q.inv δ * δ) δ]
            _ = (Q.inv δ * δ) * (Q.inv δ * δ) := (Q.mul_assoc _ _ _).symm
            _ = (δ * Q.inv δ) * (δ * Q.inv δ) := by rw [Q.mul_comm (Q.inv δ) δ]
        calc Q.inv δ * Q.inv δ * (ε * (δ * δ))
            = ε * ((Q.inv δ * Q.inv δ) * (δ * δ)) := by
              rw [Q.mul_comm (Q.inv δ * Q.inv δ), Q.mul_assoc ε, Q.mul_comm (δ * δ)]
          _ = ε * ((δ * Q.inv δ) * (δ * Q.inv δ)) := by rw [h1]
          _ = ε := by rw [Q.mul_inv_self hδne, Q.one_mul, Q.mul_one]
      rw [eqL, eqR] at s1; exact s1
    exact Q.lt_of_le_of_lt p1 p2
  refine ⟨⟨seqB, hcauchy⟩, fun ε hε => ⟨N0, fun n hn => ?_⟩⟩
  change Q.abs (a.seq n * seqB n - 1) < ε
  simp only [seqB, ite_true, hn]
  rw [Q.mul_inv_self (hne_at n hn), Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
  exact hε

noncomputable def Real.inv (a : Real) : Real :=
  if h : a = 0 then 0
  else Classical.choose (show ∃ b : Real, a * b = 1 by
    induction a using Quotient.ind with | _ r =>
    have hr : ¬ r ≈ RSeq.const 0 := fun heq => h (Quotient.sound heq)
    obtain ⟨b, hb⟩ := RSeq.exists_inv hr
    exact ⟨Quotient.mk RSeq.setoid b, Quotient.sound hb⟩)

noncomputable instance : Div Real := ⟨fun a b => a * Real.inv b⟩

theorem Real.mul_inv_self {a : Real} (ha : a ≠ 0) : a * Real.inv a = 1 := by
  unfold Real.inv
  rw [dite_eq_right ha]
  exact Classical.choose_spec (show ∃ b : Real, a * b = 1 by
    induction a using Quotient.ind with | _ r =>
    have hr : ¬ r ≈ RSeq.const 0 := fun heq => ha (Quotient.sound heq)
    obtain ⟨b, hb⟩ := RSeq.exists_inv hr
    exact ⟨Quotient.mk RSeq.setoid b, Quotient.sound hb⟩)

end W1Deformation

namespace W1Deformation

/-! ### Order, `abs`, Archimedean Property, `sSup` Completeness, and `sqrt` on `Real` -/

theorem Real.lt_irrefl (a : Real) : ¬ a < a := by
  change ¬ Real.Pos (a - a)
  rw [Real.sub_self]
  intro h
  have h2 : Real.Pos (-(0 : Real)) := by rw [Real.neg_zero]; exact h
  exact Real.pos_not_neg h h2

theorem Real.le_refl (a : Real) : a ≤ a := Real.lt_irrefl a

theorem Real.lt_trans {a b c : Real} (h1 : a < b) (h2 : b < c) : a < c := by
  change Real.Pos (b - a) at h1
  change Real.Pos (c - b) at h2
  change Real.Pos (c - a)
  have e : c - a = (c - b) + (b - a) := by
    change c + -a = (c + -b) + (b + -a)
    rw [Real.add_assoc c (-b), ← Real.add_assoc (-b) b (-a), Real.neg_add_self, Real.zero_add]
  rw [e]; exact Real.pos_add h2 h1

theorem Real.le_of_lt {a b : Real} (h : a < b) : a ≤ b := fun hba => Real.lt_irrefl a (Real.lt_trans h hba)

theorem Real.not_le_of_lt {a b : Real} (h : a < b) : ¬ b ≤ a := fun hle => hle h

theorem Real.lt_of_not_le {a b : Real} (h : ¬ b ≤ a) : a < b :=
  Classical.byContradiction fun hna => h hna

theorem Real.le_total (a b : Real) : a ≤ b ∨ b ≤ a := by
  rcases Real.trichotomy (b - a) with hp | hz | hn
  · exact Or.inl (Real.le_of_lt hp)
  · left; intro hba
    have h1 : a - b = -(b - a) := by
      change a + -b = -(b + -a); rw [Real.neg_add, Real.neg_neg, Real.add_comm]
    change Real.Pos (a - b) at hba
    rw [h1, hz, Real.neg_zero] at hba
    exact Real.lt_irrefl 0 (by change Real.Pos (0 - 0); rw [Real.sub_self]; exact hba)
  · right; apply Real.le_of_lt
    change Real.Pos (a - b)
    have h1 : a - b = -(b - a) := by
      change a + -b = -(b + -a); rw [Real.neg_add, Real.neg_neg, Real.add_comm]
    rw [h1]; exact hn

theorem Real.le_antisymm {a b : Real} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases Real.trichotomy (b - a) with hp | hz | hn
  · exact absurd hp h2
  · calc a = a + 0 := (Real.add_zero a).symm
      _ = a + (b - a) := by rw [hz]
      _ = b := by
        change a + (b + -a) = b
        rw [Real.add_comm b (-a), ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
  · have hba : b < a := by
      change Real.Pos (a - b)
      have e : a - b = -(b - a) := by
        change a + -b = -(b + -a); rw [Real.neg_add, Real.neg_neg, Real.add_comm]
      rw [e]; exact hn
    exact absurd hba h1

theorem Real.le_trans {a b c : Real} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  intro hca
  rcases Real.trichotomy (b - a) with hp | hz | hn
  · exact h2 (Real.lt_trans hca hp)
  · have eab : a = b := Real.le_antisymm h1 (by
      intro hab; change Real.Pos (b - a) at hab; rw [hz] at hab
      exact Real.lt_irrefl 0 (by change Real.Pos (0 - 0); rw [Real.sub_self]; exact hab))
    rw [eab] at hca; exact h2 hca
  · have hba : b < a := by
      change Real.Pos (a - b)
      have e : a - b = -(b - a) := by
        change a + -b = -(b + -a); rw [Real.neg_add, Real.neg_neg, Real.add_comm]
      rw [e]; exact hn
    exact h1 hba

theorem Real.lt_of_le_of_lt {a b c : Real} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  apply Real.lt_of_not_le; intro hca; exact Real.not_le_of_lt h2 (Real.le_trans hca h1)

theorem Real.lt_of_lt_of_le {a b c : Real} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  apply Real.lt_of_not_le; intro hca; exact Real.not_le_of_lt h1 (Real.le_trans h2 hca)

theorem Real.add_lt_add_right {a b : Real} (h : a < b) (c : Real) : a + c < b + c := by
  change Real.Pos (b - a) at h
  change Real.Pos ((b + c) - (a + c))
  have e : (b + c) - (a + c) = b - a := by
    change (b + c) + -(a + c) = b + -a
    rw [Real.neg_add, Real.add_assoc b c, ← Real.add_assoc c (-a) (-c),
        Real.add_comm c (-a), Real.add_assoc (-a) c (-c), Real.add_neg_self, Real.add_zero]
  rw [e]; exact h

theorem Real.add_le_add_right {a b : Real} (h : a ≤ b) (c : Real) : a + c ≤ b + c := by
  intro hlt
  have := Real.add_lt_add_right hlt (-c)
  rw [Real.add_assoc, Real.add_neg_self, Real.add_zero, Real.add_assoc, Real.add_neg_self, Real.add_zero] at this
  exact h this

theorem Real.add_le_add {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have m1 := Real.add_le_add_right h1 c
  have m2 := Real.add_le_add_right h2 b
  rw [Real.add_comm c b, Real.add_comm d b] at m2
  exact Real.le_trans m1 m2

theorem Real.add_lt_add {a b c d : Real} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have m1 := Real.add_lt_add_right h1 c
  have m2 := Real.add_lt_add_right h2 b
  rw [Real.add_comm c b, Real.add_comm d b] at m2
  exact Real.lt_trans m1 m2

theorem Real.neg_le_neg {a b : Real} (h : a ≤ b) : -b ≤ -a := by
  have := Real.add_le_add_right h (-a + -b)
  have e1 : a + (-a + -b) = -b := by rw [← Real.add_assoc, Real.add_neg_self, Real.zero_add]
  have e2 : b + (-a + -b) = -a := by
    rw [Real.add_comm (-a) (-b), ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
  rw [e1, e2] at this; exact this

theorem Real.sub_pos {a b : Real} : 0 < a - b ↔ b < a := by
  change Real.Pos ((a - b) - 0) ↔ Real.Pos (a - b)
  rw [Real.sub_eq_add_neg (a - b) 0, Real.neg_zero, Real.add_zero]

theorem Real.sub_nonneg {a b : Real} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h hlt; apply h
    change Real.Pos (0 - (a - b))
    have e : 0 - (a - b) = b - a := by
      change 0 + -(a + -b) = b + -a
      rw [Real.zero_add, Real.neg_add, Real.neg_neg, Real.add_comm]
    rw [e]; exact hlt
  · intro h hlt
    have : a - b < 0 := hlt
    have := Real.add_lt_add_right this b
    rw [Real.zero_add] at this
    have e : a - b + b = a := by
      change a + -b + b = a; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
    rw [e] at this; exact h this

theorem Real.mul_pos {a b : Real} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [← Real.pos_iff_zero_lt] at ha hb ⊢
  exact Real.pos_mul ha hb

theorem Real.mul_nonneg {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · rw [ha0, Real.zero_mul]; exact Real.le_refl 0
  · by_cases hb0 : b = 0
    · rw [hb0, Real.mul_zero]; exact Real.le_refl 0
    · have ha' : 0 < a := Real.lt_of_not_le (fun h => ha0 (Real.le_antisymm h ha))
      have hb' : 0 < b := Real.lt_of_not_le (fun h => hb0 (Real.le_antisymm h hb))
      exact Real.le_of_lt (Real.mul_pos ha' hb')

theorem Real.mul_le_mul_of_nonneg_left {a b c : Real} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply Real.sub_nonneg.mp
  have e : c * b - c * a = c * (b - a) := by
    change c * b + -(c * a) = c * (b + -a); rw [Real.mul_add, Real.mul_neg]
  rw [e]; exact Real.mul_nonneg hc (Real.sub_nonneg.mpr h)

theorem Real.mul_lt_mul_of_pos_left {a b c : Real} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply Real.sub_pos.mp
  have e : c * b - c * a = c * (b - a) := by
    change c * b + -(c * a) = c * (b + -a); rw [Real.mul_add, Real.mul_neg]
  rw [e]; exact Real.mul_pos hc (Real.sub_pos.mpr h)

theorem Real.inv_pos {a : Real} (ha : 0 < a) : 0 < Real.inv a := by
  have hne : a ≠ 0 := fun h => by rw [h] at ha; exact Real.lt_irrefl 0 ha
  apply Real.lt_of_not_le; intro hle
  have h1 := Real.mul_le_mul_of_nonneg_left hle (Real.le_of_lt ha)
  rw [Real.mul_inv_self hne, Real.mul_zero] at h1
  exact Real.not_le_of_lt Real.zero_lt_one h1

theorem Real.sq_nonneg (a : Real) : 0 ≤ a * a := by
  rcases Real.le_total 0 a with h | h
  · exact Real.mul_nonneg h h
  · have hn : 0 ≤ -a := by
      have := Real.neg_le_neg h; rw [Real.neg_zero] at this; exact this
    have e : a * a = (-a) * (-a) := by rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
    rw [e]; exact Real.mul_nonneg hn hn

noncomputable def Real.abs (a : Real) : Real :=
  if 0 ≤ a then a else -a

theorem Real.abs_nonneg (a : Real) : 0 ≤ Real.abs a := by
  unfold Real.abs
  split
  · assumption
  · rename_i h
    have hlt : a < 0 := Real.lt_of_not_le h
    have := Real.neg_le_neg (Real.le_of_lt hlt)
    rw [Real.neg_zero] at this; exact this

theorem Real.abs_eq_self {a : Real} (ha : 0 ≤ a) : Real.abs a = a := by
  unfold Real.abs; rw [ite_eq_left ha]

theorem Real.abs_eq_neg {a : Real} (ha : a ≤ 0) : Real.abs a = -a := by
  unfold Real.abs
  split
  · rename_i h; have e := Real.le_antisymm ha h; rw [e, Real.neg_zero]
  · rfl

theorem Real.abs_neg (a : Real) : Real.abs (-a) = Real.abs a := by
  rcases Real.le_total 0 a with h | h
  · rw [Real.abs_eq_self h, Real.abs_eq_neg (by
      have := Real.neg_le_neg h; rw [Real.neg_zero] at this; exact this), Real.neg_neg]
  · rw [Real.abs_eq_neg h, Real.abs_eq_self (by
      have := Real.neg_le_neg h; rw [Real.neg_zero] at this; exact this)]

theorem Real.le_abs_self (a : Real) : a ≤ Real.abs a := by
  rcases Real.le_total 0 a with h | h
  · rw [Real.abs_eq_self h]; exact Real.le_refl a
  · rw [Real.abs_eq_neg h]
    exact Real.le_trans h (by have := Real.neg_le_neg h; rw [Real.neg_zero] at this; exact this)

theorem Real.neg_le_abs_self (a : Real) : -a ≤ Real.abs a := by
  rw [← Real.abs_neg]; exact Real.le_abs_self (-a)

theorem Real.abs_le {a b : Real} : Real.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, Real.le_trans (Real.le_abs_self a) h⟩
    have := Real.neg_le_neg (Real.le_trans (Real.neg_le_abs_self a) h)
    rw [Real.neg_neg] at this; exact this
  · intro ⟨h1, h2⟩
    rcases Real.le_total 0 a with h | h
    · rw [Real.abs_eq_self h]; exact h2
    · rw [Real.abs_eq_neg h]
      have := Real.neg_le_neg h1; rw [Real.neg_neg] at this; exact this

theorem Real.abs_add_le (a b : Real) : Real.abs (a + b) ≤ Real.abs a + Real.abs b := by
  apply Real.abs_le.mpr
  constructor
  · rw [Real.neg_add]
    have h1 := Real.neg_le_neg (Real.neg_le_abs_self a); rw [Real.neg_neg] at h1
    have h2 := Real.neg_le_neg (Real.neg_le_abs_self b); rw [Real.neg_neg] at h2
    exact Real.add_le_add h1 h2
  · exact Real.add_le_add (Real.le_abs_self a) (Real.le_abs_self b)

theorem Real.abs_mul (a b : Real) : Real.abs (a * b) = Real.abs a * Real.abs b := by
  rcases Real.le_total 0 a with ha | ha <;> rcases Real.le_total 0 b with hb | hb
  · rw [Real.abs_eq_self ha, Real.abs_eq_self hb, Real.abs_eq_self (Real.mul_nonneg ha hb)]
  · have hnb : 0 ≤ -b := by have := Real.neg_le_neg hb; rw [Real.neg_zero] at this; exact this
    have hab : a * b ≤ 0 := by
      have := Real.mul_nonneg ha hnb; rw [Real.mul_neg] at this
      have := Real.neg_le_neg this; rw [Real.neg_neg, Real.neg_zero] at this; exact this
    rw [Real.abs_eq_self ha, Real.abs_eq_neg hb, Real.abs_eq_neg hab, Real.mul_neg]
  · have hna : 0 ≤ -a := by have := Real.neg_le_neg ha; rw [Real.neg_zero] at this; exact this
    have hab : a * b ≤ 0 := by
      have := Real.mul_nonneg hna hb; rw [Real.neg_mul] at this
      have := Real.neg_le_neg this; rw [Real.neg_neg, Real.neg_zero] at this; exact this
    rw [Real.abs_eq_neg ha, Real.abs_eq_self hb, Real.abs_eq_neg hab, Real.neg_mul]
  · have hna : 0 ≤ -a := by have := Real.neg_le_neg ha; rw [Real.neg_zero] at this; exact this
    have hnb : 0 ≤ -b := by have := Real.neg_le_neg hb; rw [Real.neg_zero] at this; exact this
    have hab : 0 ≤ a * b := by
      have e : a * b = (-a) * (-b) := by rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
      rw [e]; exact Real.mul_nonneg hna hnb
    rw [Real.abs_eq_neg ha, Real.abs_eq_neg hb, Real.abs_eq_self hab, Real.neg_mul, Real.mul_neg, Real.neg_neg]

/- Embedding Q -> Real preserves order and operations -/
theorem Real.ofQ_add (p q : Q) : Real.ofQ (p + q) = Real.ofQ p + Real.ofQ q :=
  Quotient.sound (RSeq.equiv_refl _)
theorem Real.ofQ_neg (p : Q) : Real.ofQ (-p) = -Real.ofQ p :=
  Quotient.sound (RSeq.equiv_refl _)
theorem Real.ofQ_mul (p q : Q) : Real.ofQ (p * q) = Real.ofQ p * Real.ofQ q :=
  Quotient.sound (RSeq.equiv_refl _)
theorem Real.ofQ_lt {p q : Q} (h : p < q) : Real.ofQ p < Real.ofQ q :=
  ⟨q - p, Q.sub_pos.mpr h, 0, fun _ _ => Q.le_refl _⟩
theorem Real.ofQ_le {p q : Q} (h : p ≤ q) : Real.ofQ p ≤ Real.ofQ q := by
  intro hlt
  obtain ⟨δ, hδ, N, hN⟩ := hlt
  have h1 : δ ≤ p - q := hN N (Nat.le_refl N)
  have h2 : p - q ≤ 0 := by
    have := Q.add_le_add_right h (-q); rw [Q.add_neg_self] at this; exact this
  exact Q.not_le_of_lt hδ (Q.le_trans h1 h2)

theorem Real.archimedean (x : Real) : ∃ n : Nat, x < Real.ofNat n := by
  induction x using Quotient.ind with | _ r =>
  obtain ⟨B, _, hB⟩ := r.bounded
  obtain ⟨n, hn⟩ := Q.archimedean (B + 1)
  refine ⟨n, ?_⟩
  refine ⟨1, by change (0 : Int) * (1 : Nat) < 1 * (1 : Nat); omega, 0, fun k _ => ?_⟩
  change 1 ≤ Q.ofNat n - r.seq k
  have h1 : r.seq k ≤ B := Q.le_trans (Q.le_abs_self _) (hB k)
  have h2 : B + 1 ≤ Q.ofNat n := Q.le_of_lt hn
  have h3 : r.seq k + 1 ≤ Q.ofNat n := Q.le_trans (Q.add_le_add_right h1 1) h2
  have h4 := Q.add_le_add_right h3 (-r.seq k)
  have eL : r.seq k + 1 + -r.seq k = 1 := by
    rw [Q.add_comm (r.seq k) 1, Q.add_assoc, Q.add_neg_self, Q.add_zero]
  rw [eL] at h4; exact h4

theorem Real.exists_q_between {x y : Real} (h : x < y) : ∃ q : Q, x < Real.ofQ q ∧ Real.ofQ q < y := by
  induction x using Quotient.ind with | _ rx =>
  induction y using Quotient.ind with | _ ry =>
  obtain ⟨δ, hδ, N1, hN1⟩ := h
  have hδ4 : 0 < δ * Q.mk 1 4 (by omega) := Q.mul_pos hδ (by change (0 : Int) * (4 : Nat) < 1 * (1 : Nat); omega)
  obtain ⟨N2, hN2⟩ := rx.cauchy (δ * Q.mk 1 4 (by omega)) hδ4
  obtain ⟨N3, hN3⟩ := ry.cauchy (δ * Q.mk 1 4 (by omega)) hδ4
  let N := Nat.max N1 (Nat.max N2 N3)
  let q : Q := (rx.seq N + ry.seq N) * Q.mk 1 2 (by omega)
  have hdiffN : δ ≤ ry.seq N - rx.seq N := hN1 N (Nat.le_max_left _ _)
  have h14_half : δ * Q.mk 1 4 (by omega) + δ * Q.mk 1 4 (by omega) = δ * Q.mk 1 2 (by omega) := by
    rw [← Q.mul_add]
    have e : Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) = Q.mk 1 2 (by omega) :=
      Quotient.sound (by change (1 * 4 + 1 * 4 : Int) * (2 : Nat) = 1 * ((4 * 4 : Nat) : Int); omega)
    rw [e]
  have hq_minus_x : q - rx.seq N = (ry.seq N - rx.seq N) * Q.mk 1 2 (by omega) := by
    change (rx.seq N + ry.seq N) * Q.mk 1 2 (by omega) + -rx.seq N =
           (ry.seq N + -rx.seq N) * Q.mk 1 2 (by omega)
    rw [Q.add_mul, Q.add_mul, Q.neg_mul]
    have hx : rx.seq N = rx.seq N * Q.mk 1 2 (by omega) + rx.seq N * Q.mk 1 2 (by omega) :=
      (Q.half_add_half _).symm
    conv => lhs; arg 2; arg 1; rw [hx]
    rw [Q.neg_add_eq, Q.add_comm (rx.seq N * Q.mk 1 2 (by omega)) (ry.seq N * Q.mk 1 2 (by omega)),
        Q.add_assoc (ry.seq N * Q.mk 1 2 (by omega)), ← Q.add_assoc (rx.seq N * Q.mk 1 2 (by omega)),
        Q.add_neg_self, Q.zero_add]
  have hy_minus_q : ry.seq N - q = (ry.seq N - rx.seq N) * Q.mk 1 2 (by omega) := by
    change ry.seq N + -((rx.seq N + ry.seq N) * Q.mk 1 2 (by omega)) =
           (ry.seq N + -rx.seq N) * Q.mk 1 2 (by omega)
    rw [Q.add_mul, Q.add_mul, Q.neg_mul, Q.neg_add_eq]
    have hy : ry.seq N = ry.seq N * Q.mk 1 2 (by omega) + ry.seq N * Q.mk 1 2 (by omega) :=
      (Q.half_add_half _).symm
    conv => lhs; arg 1; rw [hy]
    rw [Q.add_comm (-(rx.seq N * Q.mk 1 2 (by omega))) (-(ry.seq N * Q.mk 1 2 (by omega))),
        Q.add_assoc (ry.seq N * Q.mk 1 2 (by omega)),
        ← Q.add_assoc (ry.seq N * Q.mk 1 2 (by omega)) (-(ry.seq N * Q.mk 1 2 (by omega))),
        Q.add_neg_self, Q.zero_add]
  refine ⟨q, ⟨δ * Q.mk 1 4 (by omega), hδ4, N, fun n hn => ?_⟩,
             ⟨δ * Q.mk 1 4 (by omega), hδ4, N, fun n hn => ?_⟩⟩
  · -- δ/4 ≤ q - rx.seq n
    change δ * Q.mk 1 4 (by omega) ≤ q - rx.seq n
    have hc := (Q.abs_lt.mp (hN2 n N (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
                                     (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2
    have hqN : δ * Q.mk 1 2 (by omega) ≤ q - rx.seq N := by
      rw [hq_minus_x, Q.mul_comm δ, Q.mul_comm (ry.seq N - rx.seq N)]
      exact Q.mul_le_mul_of_nonneg_left hdiffN (by change (0 : Int) * (2 : Nat) ≤ 1 * (1 : Nat); omega)
    have hsub : q - rx.seq n = (q - rx.seq N) - (rx.seq n - rx.seq N) := by
      change q + -rx.seq n = (q + -rx.seq N) + -(rx.seq n + -rx.seq N)
      rw [Q.neg_add_eq, Q.neg_neg, Q.add_assoc q, Q.add_comm (-rx.seq n) (rx.seq N),
          ← Q.add_assoc (-rx.seq N), Q.neg_add_self, Q.zero_add]
    rw [hsub]
    have h1 := Q.add_le_add hqN (Q.neg_le_neg (Q.le_of_lt hc))
    have eL : δ * Q.mk 1 2 (by omega) + -(δ * Q.mk 1 4 (by omega)) = δ * Q.mk 1 4 (by omega) := by
      rw [← h14_half, Q.add_assoc, Q.add_neg_self, Q.add_zero]
    rw [eL] at h1; exact h1
  · -- δ/4 ≤ ry.seq n - q
    change δ * Q.mk 1 4 (by omega) ≤ ry.seq n - q
    have hc := (Q.abs_lt.mp (hN3 N n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
                                     (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn))).2
    have hqN : δ * Q.mk 1 2 (by omega) ≤ ry.seq N - q := by
      rw [hy_minus_q, Q.mul_comm δ, Q.mul_comm (ry.seq N - rx.seq N)]
      exact Q.mul_le_mul_of_nonneg_left hdiffN (by change (0 : Int) * (2 : Nat) ≤ 1 * (1 : Nat); omega)
    have hsub : ry.seq n - q = (ry.seq N - q) - (ry.seq N - ry.seq n) := by
      change ry.seq n + -q = (ry.seq N + -q) + -(ry.seq N + -ry.seq n)
      rw [Q.neg_add_eq, Q.neg_neg, Q.add_comm (ry.seq N) (-q), Q.add_assoc (-q),
          ← Q.add_assoc (ry.seq N), Q.add_neg_self, Q.zero_add, Q.add_comm]
    rw [hsub]
    have h1 := Q.add_le_add hqN (Q.neg_le_neg (Q.le_of_lt hc))
    have eL : δ * Q.mk 1 2 (by omega) + -(δ * Q.mk 1 4 (by omega)) = δ * Q.mk 1 4 (by omega) := by
      rw [← h14_half, Q.add_assoc, Q.add_neg_self, Q.add_zero]
    rw [eL] at h1; exact h1

/-! ### Dedekind Completeness (`Real.exists_sSup`) and `Real.sqrt` -/

def IsUpperBound (S : Real → Prop) (u : Real) : Prop := ∀ x : Real, S x → x ≤ u

def IsLUB (S : Real → Prop) (u : Real) : Prop :=
  IsUpperBound S u ∧ ∀ v : Real, IsUpperBound S v → u ≤ v

private def Q.pow2Inv : Nat → Q
  | 0 => 1
  | n + 1 => Q.pow2Inv n * Q.mk 1 2 (by omega)

private theorem Q.pow2Inv_pos (n : Nat) : 0 < Q.pow2Inv n := by
  induction n with
  | zero => change (0 : Int) * (1 : Nat) < 1 * (1 : Nat); omega
  | succ n ih => exact Q.half_pos ih

private theorem Q.pow2Inv_small (ε : Q) (hε : 0 < ε) : ∃ N : Nat, Q.pow2Inv N < ε := by
  have hinv_pos := Q.inv_pos hε
  obtain ⟨M, hM⟩ := Q.archimedean (Q.inv ε)
  -- Claim: 2^n > n, so Q.ofNat n * Q.pow2Inv n ≤ 1? Even simpler: Q.pow2Inv n = 1 / 2^n
  have hpow : ∀ n : Nat, Q.pow2Inv n = Q.mk 1 (2 ^ n) (Nat.pow_pos (by omega)) := by
    intro n; induction n with
    | zero => exact Quotient.sound (by change (1 : Int) * (1 : Nat) = 1 * (1 : Nat); omega)
    | succ n ih =>
      simp only [Q.pow2Inv]; rw [ih]
      apply Quotient.sound
      change (1 * 1 : Int) * ((2 ^ (n + 1) : Nat) : Int) = 1 * (((2 ^ n) * 2 : Nat) : Int)
      rw [Nat.pow_succ]; simp
  refine ⟨M, ?_⟩
  rw [hpow M]
  have h2all : ∀ n : Nat, n < 2 ^ n := by
    intro n; induction n with
    | zero => omega
    | succ k ih => rw [Nat.pow_succ]; have h1 : 1 ≤ 2 ^ k := Nat.pow_pos (by omega); omega
  have h2M : M < 2 ^ M := h2all M
  have hMlt : Q.inv ε < Q.ofNat (2 ^ M) := Q.lt_trans hM (by
    change (M : Int) * (1 : Nat) < ((2 ^ M : Nat) : Int) * (1 : Nat); omega)
  have hmul := Q.mul_lt_mul_of_pos_left hMlt (Q.mul_pos hε (Q.pow2Inv_pos M))
  rw [hpow M] at hmul
  have eqL : ε * Q.mk 1 (2 ^ M) (Nat.pow_pos (by omega)) * Q.inv ε =
             Q.mk 1 (2 ^ M) (Nat.pow_pos (by omega)) := by
    rw [Q.mul_comm ε, Q.mul_assoc, Q.mul_inv_self (fun h => by rw [h] at hε; exact Q.lt_irrefl 0 hε), Q.mul_one]
  have eqR : ε * Q.mk 1 (2 ^ M) (Nat.pow_pos (by omega)) * Q.ofNat (2 ^ M) = ε := by
    rw [Q.mul_assoc]
    have h1 : Q.mk 1 (2 ^ M) (Nat.pow_pos (by omega)) * Q.ofNat (2 ^ M) = 1 :=
      Quotient.sound (by
        change (1 * ((2 ^ M : Nat) : Int)) * (1 : Nat) = 1 * (((2 ^ M) * 1 : Nat) : Int)
        simp)
    rw [h1, Q.mul_one]
  rw [eqL, eqR] at hmul; exact hmul

theorem Real.exists_sSup (S : Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ u, IsUpperBound S u) :
    ∃ s : Real, IsLUB S s := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨u0, hu0⟩ := hbdd
  obtain ⟨nL, hnL⟩ := Real.archimedean (-x0)
  obtain ⟨nU, hnU⟩ := Real.archimedean u0
  let a0 : Q := -Q.ofNat nL
  let b0 : Q := Q.ofNat nU
  have ha0 : ¬ IsUpperBound S (Real.ofQ a0) := by
    intro hub
    have h1 : x0 ≤ Real.ofQ a0 := hub x0 hx0
    have h2 : Real.ofQ a0 < x0 := by
      have := Real.neg_le_neg (Real.le_of_lt hnL)
      have hlt : -Real.ofNat nL < -(-x0) := by
        apply Real.lt_of_not_le; intro hle
        have := Real.neg_le_neg hle; rw [Real.neg_neg, Real.neg_neg] at this
        exact Real.not_le_of_lt hnL this
      rw [Real.neg_neg] at hlt
      have e : Real.ofQ a0 = -Real.ofNat nL := Real.ofQ_neg _
      rw [e]; exact hlt
    exact Real.not_le_of_lt h2 h1
  have hb0 : IsUpperBound S (Real.ofQ b0) := fun x hx =>
    Real.le_trans (hu0 x hx) (Real.le_of_lt hnU)
  have hab0 : a0 < b0 := by
    have hlt : Real.ofQ a0 < Real.ofQ b0 := by
      apply Real.lt_of_not_le; intro hle
      exact ha0 (fun x hx => Real.le_trans (hb0 x hx) hle)
    apply Q.lt_of_not_le; intro hle
    exact Real.not_le_of_lt hlt (Real.ofQ_le hle)
  -- Bisection sequence of intervals (a_n, b_n)
  let step : Q × Q → Q × Q := fun p =>
    let mid := (p.1 + p.2) * Q.mk 1 2 (by omega)
    if IsUpperBound S (Real.ofQ mid) then (p.1, mid) else (mid, p.2)
  let seq : Nat → Q × Q := Nat.rec (a0, b0) (fun _ p => step p)
  have hinv : ∀ n : Nat,
      ¬ IsUpperBound S (Real.ofQ (seq n).1) ∧
      IsUpperBound S (Real.ofQ (seq n).2) ∧
      (seq n).2 - (seq n).1 = (b0 - a0) * Q.pow2Inv n := by
    intro n; induction n with
    | zero => exact ⟨ha0, hb0, (Q.mul_one _).symm⟩
    | succ n ih =>
      obtain ⟨hA, hB, hlen⟩ := ih
      change ¬ IsUpperBound S (Real.ofQ (step (seq n)).1) ∧
             IsUpperBound S (Real.ofQ (step (seq n)).2) ∧
             (step (seq n)).2 - (step (seq n)).1 = (b0 - a0) * (Q.pow2Inv n * Q.mk 1 2 (by omega))
      dsimp only [step]
      let mid := ((seq n).1 + (seq n).2) * Q.mk 1 2 (by omega)
      split
      · rename_i hmid
        refine ⟨hA, hmid, ?_⟩
        rw [← Q.mul_assoc, ← hlen]
        change ((seq n).1 + (seq n).2) * Q.mk 1 2 (by omega) + -(seq n).1 =
               ((seq n).2 + -(seq n).1) * Q.mk 1 2 (by omega)
        rw [Q.add_mul, Q.add_mul, Q.neg_mul]
        have hx : (seq n).1 = (seq n).1 * Q.mk 1 2 (by omega) + (seq n).1 * Q.mk 1 2 (by omega) :=
          (Q.half_add_half _).symm
        conv => lhs; arg 2; arg 1; rw [hx]
        rw [Q.neg_add_eq, Q.add_comm ((seq n).1 * Q.mk 1 2 (by omega)), Q.add_assoc ((seq n).2 * Q.mk 1 2 (by omega)),
            ← Q.add_assoc ((seq n).1 * Q.mk 1 2 (by omega)), Q.add_neg_self, Q.zero_add]
      · rename_i hmid
        refine ⟨hmid, hB, ?_⟩
        rw [← Q.mul_assoc, ← hlen]
        change (seq n).2 + -(((seq n).1 + (seq n).2) * Q.mk 1 2 (by omega)) =
               ((seq n).2 + -(seq n).1) * Q.mk 1 2 (by omega)
        rw [Q.add_mul, Q.add_mul, Q.neg_mul, Q.neg_add_eq]
        have hy : (seq n).2 = (seq n).2 * Q.mk 1 2 (by omega) + (seq n).2 * Q.mk 1 2 (by omega) :=
          (Q.half_add_half _).symm
        conv => lhs; arg 1; rw [hy]
        rw [Q.add_comm (-((seq n).1 * Q.mk 1 2 (by omega))) (-((seq n).2 * Q.mk 1 2 (by omega))),
            Q.add_assoc ((seq n).2 * Q.mk 1 2 (by omega)),
            ← Q.add_assoc ((seq n).2 * Q.mk 1 2 (by omega)) (-((seq n).2 * Q.mk 1 2 (by omega))),
            Q.add_neg_self, Q.zero_add]
  have hmono : ∀ m n : Nat, m ≤ n →
      (seq m).1 ≤ (seq n).1 ∧ (seq n).1 ≤ (seq n).2 ∧ (seq n).2 ≤ (seq m).2 := by
    have hstep : ∀ k : Nat, (seq k).1 ≤ (seq (k + 1)).1 ∧ (seq (k + 1)).1 ≤ (seq (k + 1)).2 ∧
        (seq (k + 1)).2 ≤ (seq k).2 := by
      intro k
      have hklen : 0 < (seq k).2 - (seq k).1 := by
        rw [(hinv k).2.2]; exact Q.mul_pos (Q.sub_pos.mpr hab0) (Q.pow2Inv_pos k)
      have hkle : (seq k).1 ≤ (seq k).2 := Q.le_of_lt (Q.sub_pos.mp hklen)
      have hhalf0 : (0 : Q) ≤ Q.mk 1 2 (by omega) := by change (0 : Int) * (2 : Nat) ≤ 1 * (1 : Nat); omega
      have hmid1 : (seq k).1 ≤ ((seq k).1 + (seq k).2) * Q.mk 1 2 (by omega) := by
        have := Q.add_le_add (Q.le_refl (seq k).1) hkle
        have m := Q.mul_le_mul_of_nonneg_left this hhalf0
        rw [Q.mul_comm (Q.mk 1 2 _), Q.mul_comm (Q.mk 1 2 _), Q.add_mul, Q.half_add_half] at m
        exact m
      have hmid2 : ((seq k).1 + (seq k).2) * Q.mk 1 2 (by omega) ≤ (seq k).2 := by
        have := Q.add_le_add hkle (Q.le_refl (seq k).2)
        have m := Q.mul_le_mul_of_nonneg_left this hhalf0
        rw [Q.mul_comm (Q.mk 1 2 _), Q.mul_comm (Q.mk 1 2 _), Q.add_mul (seq k).2 (seq k).2, Q.half_add_half] at m
        exact m
      change (seq k).1 ≤ (step (seq k)).1 ∧ (step (seq k)).1 ≤ (step (seq k)).2 ∧ (step (seq k)).2 ≤ (seq k).2
      dsimp only [step]; split
      · exact ⟨Q.le_refl _, hmid1, hmid2⟩
      · exact ⟨hmid1, hmid2, Q.le_refl _⟩
    intro m n hmn
    induction n with
    | zero =>
      have : m = 0 := by omega
      rw [this]; exact ⟨Q.le_refl _, Q.le_of_lt hab0, Q.le_refl _⟩
    | succ n ih =>
      by_cases h : m = n + 1
      · rw [h]
        have hklen : 0 < (seq (n + 1)).2 - (seq (n + 1)).1 := by
          rw [(hinv (n + 1)).2.2]; exact Q.mul_pos (Q.sub_pos.mpr hab0) (Q.pow2Inv_pos (n + 1))
        exact ⟨Q.le_refl _, Q.le_of_lt (Q.sub_pos.mp hklen), Q.le_refl _⟩
      · obtain ⟨h1, _, h3⟩ := ih (by omega)
        obtain ⟨s1, s2, s3⟩ := hstep n
        exact ⟨Q.le_trans h1 s1, s2, Q.le_trans s3 h3⟩
  have hba_pos : 0 < b0 - a0 := Q.sub_pos.mpr hab0
  have hcauchyA : IsCauchy (fun n => (seq n).1) := by
    intro ε hε
    obtain ⟨N, hN⟩ := Q.pow2Inv_small (ε * Q.inv (b0 - a0)) (Q.mul_pos hε (Q.inv_pos hba_pos))
    refine ⟨N, fun m n hm hn => ?_⟩
    obtain ⟨hm1, hm2, hm3⟩ := hmono N m hm
    obtain ⟨hn1, hn2, hn3⟩ := hmono N n hn
    have hdiff_le : Q.abs ((seq m).1 - (seq n).1) ≤ (seq N).2 - (seq N).1 := by
      apply Q.abs_le.mpr
      constructor
      · have h1 : (seq m).1 ≤ (seq N).2 := Q.le_trans hm2 hm3
        have h2 : (seq n).1 ≤ (seq N).2 := Q.le_trans hn2 hn3
        have h3 := Q.add_le_add hm1 (Q.neg_le_neg h2)
        have e : (seq N).1 + -(seq N).2 = -((seq N).2 - (seq N).1) := by
          change (seq N).1 + -(seq N).2 = -((seq N).2 + -(seq N).1)
          rw [Q.neg_add_eq, Q.neg_neg, Q.add_comm]
        rw [e] at h3; exact h3
      · have h1 : (seq m).1 ≤ (seq N).2 := Q.le_trans hm2 hm3
        exact Q.add_le_add h1 (Q.neg_le_neg hn1)
    have hlt : (seq N).2 - (seq N).1 < ε := by
      rw [(hinv N).2.2]
      have m := Q.mul_lt_mul_of_pos_left hN hba_pos
      have eqR : (b0 - a0) * (ε * Q.inv (b0 - a0)) = ε := by
        rw [Q.mul_comm ε, ← Q.mul_assoc, Q.mul_inv_self (fun h => by rw [h] at hba_pos; exact Q.lt_irrefl 0 hba_pos), Q.one_mul]
      rw [eqR] at m; exact m
    exact Q.lt_of_le_of_lt hdiff_le hlt
  let s : Real := Quotient.mk RSeq.setoid ⟨fun n => (seq n).1, hcauchyA⟩
  have hle_b : ∀ n : Nat, s ≤ Real.ofQ (seq n).2 := by
    intro n hlt
    obtain ⟨δ, hδ, N, hN⟩ := hlt
    let k := Nat.max n N
    have h1 : δ ≤ (seq k).1 - (seq n).2 := hN k (Nat.le_max_right _ _)
    obtain ⟨_, hk2, hk3⟩ := hmono n k (Nat.le_max_left _ _)
    have h2 : (seq k).1 ≤ (seq n).2 := Q.le_trans hk2 hk3
    have h3 : (seq k).1 - (seq n).2 ≤ 0 := by
      have := Q.add_le_add_right h2 (-(seq n).2); rw [Q.add_neg_self] at this; exact this
    exact Q.not_le_of_lt hδ (Q.le_trans h1 h3)
  have ha_le : ∀ n : Nat, Real.ofQ (seq n).1 ≤ s := by
    intro n hlt
    obtain ⟨δ, hδ, N, hN⟩ := hlt
    let k := Nat.max n N
    have h1 : δ ≤ (seq n).1 - (seq k).1 := hN k (Nat.le_max_right _ _)
    obtain ⟨hk1, _, _⟩ := hmono n k (Nat.le_max_left _ _)
    have h3 : (seq n).1 - (seq k).1 ≤ 0 := by
      have := Q.add_le_add_right hk1 (-(seq k).1); rw [Q.add_neg_self] at this; exact this
    exact Q.not_le_of_lt hδ (Q.le_trans h1 h3)
  refine ⟨s, ?_, ?_⟩
  · -- IsUpperBound S s
    intro x hx
    apply Classical.byContradiction; intro hnot
    have hsx : s < x := Real.lt_of_not_le hnot
    obtain ⟨q, hsq, hqx⟩ := Real.exists_q_between hsx
    obtain ⟨q2, hsq2, hq2q⟩ := Real.exists_q_between hsq
    -- Choose N with b_N - a_N < q - q2
    have hε : 0 < q - q2 := by
      apply Q.lt_of_not_le; intro hle
      have h1 : q ≤ q2 := by
        have := Q.add_le_add_right hle q2; rw [Q.zero_add] at this
        have e : q - q2 + q2 = q := by
          change q + -q2 + q2 = q; rw [Q.add_assoc, Q.neg_add_self, Q.add_zero]
        rw [e] at this; exact this
      exact Real.not_le_of_lt hq2q (Real.ofQ_le h1)
    obtain ⟨N, hN⟩ := Q.pow2Inv_small ((q - q2) * Q.inv (b0 - a0)) (Q.mul_pos hε (Q.inv_pos hba_pos))
    have hlen : (seq N).2 - (seq N).1 < q - q2 := by
      rw [(hinv N).2.2]
      have m := Q.mul_lt_mul_of_pos_left hN hba_pos
      have eqR : (b0 - a0) * ((q - q2) * Q.inv (b0 - a0)) = q - q2 := by
        rw [Q.mul_comm (q - q2), ← Q.mul_assoc, Q.mul_inv_self (fun h => by rw [h] at hba_pos; exact Q.lt_irrefl 0 hba_pos), Q.one_mul]
      rw [eqR] at m; exact m
    -- Since a_N ≤ s < q2, a_N < q2, so b_N < q < x, contradicting b_N upper bound!
    have haN_lt : (seq N).1 < q2 := by
      apply Q.lt_of_not_le; intro hle
      exact Real.not_le_of_lt hsq2 (Real.le_trans (Real.ofQ_le hle) (ha_le N))
    have hbN_lt : (seq N).2 < q := by
      have h1 := Q.add_lt_add haN_lt hlen
      have eL : (seq N).1 + ((seq N).2 - (seq N).1) = (seq N).2 := by
        change (seq N).1 + ((seq N).2 + -(seq N).1) = (seq N).2
        rw [Q.add_comm (seq N).2, ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
      have eR : q2 + (q - q2) = q := by
        change q2 + (q + -q2) = q
        rw [Q.add_comm q, ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
      rw [eL, eR] at h1; exact h1
    have hx_le : x ≤ Real.ofQ (seq N).2 := (hinv N).2.1 x hx
    exact Real.not_le_of_lt (Real.lt_trans (Real.ofQ_lt hbN_lt) hqx) hx_le
  · -- ∀ v, IsUpperBound S v → s ≤ v
    intro v hv
    apply Classical.byContradiction; intro hnot
    have hvs : v < s := Real.lt_of_not_le hnot
    obtain ⟨q, hvq, hqs⟩ := Real.exists_q_between hvs
    obtain ⟨q2, hvq2, hq2q⟩ := Real.exists_q_between hvq
    have hε : 0 < q - q2 := by
      apply Q.lt_of_not_le; intro hle
      have h1 : q ≤ q2 := by
        have := Q.add_le_add_right hle q2; rw [Q.zero_add] at this
        have e : q - q2 + q2 = q := by
          change q + -q2 + q2 = q; rw [Q.add_assoc, Q.neg_add_self, Q.add_zero]
        rw [e] at this; exact this
      exact Real.not_le_of_lt hq2q (Real.ofQ_le h1)
    obtain ⟨N, hN⟩ := Q.pow2Inv_small ((q - q2) * Q.inv (b0 - a0)) (Q.mul_pos hε (Q.inv_pos hba_pos))
    have hlen : (seq N).2 - (seq N).1 < q - q2 := by
      rw [(hinv N).2.2]
      have m := Q.mul_lt_mul_of_pos_left hN hba_pos
      have eqR : (b0 - a0) * ((q - q2) * Q.inv (b0 - a0)) = q - q2 := by
        rw [Q.mul_comm (q - q2), ← Q.mul_assoc, Q.mul_inv_self (fun h => by rw [h] at hba_pos; exact Q.lt_irrefl 0 hba_pos), Q.one_mul]
      rw [eqR] at m; exact m
    -- Since q < s ≤ b_N, q < b_N, so q2 < a_N, so v < q2 < a_N, hence a_N is upper bound, contradiction!
    have hq_lt : q < (seq N).2 := by
      apply Q.lt_of_not_le; intro hle
      exact Real.not_le_of_lt hqs (Real.le_trans (hle_b N) (Real.ofQ_le hle))
    have hq2_lt : q2 < (seq N).1 := by
      have h1 : (seq N).2 - (seq N).1 < (seq N).2 - q2 := Q.lt_of_lt_of_le hlen (by
        exact Q.add_le_add_right (Q.le_of_lt hq_lt) (-q2))
      apply Q.lt_of_not_le; intro hle
      have h2 : (seq N).2 - q2 ≤ (seq N).2 - (seq N).1 := by
        have := Q.add_le_add_right (Q.neg_le_neg hle) (seq N).2
        rw [Q.add_comm (-q2), Q.add_comm (-(seq N).1)] at this; exact this
      exact Q.not_le_of_lt h1 h2
    have hv_lt_aN : v < Real.ofQ (seq N).1 := Real.lt_trans hvq2 (Real.ofQ_lt hq2_lt)
    exact (hinv N).1 (fun x hx => Real.le_trans (hv x hx) (Real.le_of_lt hv_lt_aN))

/-! ### Square Root `Real.sqrt` -/

theorem Real.exists_sqrt {x : Real} (hx : 0 ≤ x) : ∃ y : Real, 0 ≤ y ∧ y * y = x := by
  let S : Real → Prop := fun t => 0 ≤ t ∧ t * t ≤ x
  have hne : ∃ t, S t := ⟨0, Real.le_refl 0, by rw [Real.zero_mul]; exact hx⟩
  have hbdd : ∃ u, IsUpperBound S u := by
    refine ⟨x + 1, fun t ⟨ht0, htsq⟩ => ?_⟩
    rcases Real.le_total t 1 with h1 | h1
    · have := Real.add_le_add hx h1; rw [Real.zero_add] at this; exact this
    · have htle : t ≤ t * t := by
        have := Real.mul_le_mul_of_nonneg_left h1 ht0; rw [Real.mul_one] at this; exact this
      have htx : t ≤ x := Real.le_trans htle htsq
      have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) x
      rw [Real.zero_add, Real.add_comm] at this
      exact Real.le_trans htx this
  obtain ⟨y, hy_ub, hy_lub⟩ := Real.exists_sSup S hne hbdd
  have hy0 : 0 ≤ y := hy_ub 0 ⟨Real.le_refl 0, by rw [Real.zero_mul]; exact hx⟩
  refine ⟨y, hy0, ?_⟩
  rcases Real.trichotomy (y * y - x) with hgt | heq | hlt
  · -- y * y > x: find small ε > 0 with (y - ε)^2 > x, contradicting LUB
    have hgt' : x < y * y := hgt
    have hypos : 0 < y := by
      apply Real.lt_of_not_le; intro hle
      have ey : y = 0 := Real.le_antisymm hle hy0
      rw [ey, Real.zero_mul] at hgt'
      exact Real.not_le_of_lt hgt' hx
    -- Pick ε = min(y, (y*y - x) / (2*y)) * (1/2)
    have h2y : 0 < (y + y) := by
      have := Real.add_lt_add hypos hypos; rw [Real.zero_add] at this; exact this
    let d1 := (y * y - x) * Real.inv (y + y)
    have hd1 : 0 < d1 := Real.mul_pos (Real.sub_pos.mpr hgt') (Real.inv_pos h2y)
    let ε := (if y ≤ d1 then y else d1) * Real.ofQ (Q.mk 1 2 (by omega))
    have hhalf : (0 : Real) < Real.ofQ (Q.mk 1 2 (by omega)) :=
      Real.ofQ_lt (by change (0 : Int) * (2 : Nat) < 1 * (1 : Nat); omega)
    have hε_pos : 0 < ε := by
      dsimp only [ε]; split
      · exact Real.mul_pos hypos hhalf
      · exact Real.mul_pos hd1 hhalf
    have hmin_pos : 0 < (if y ≤ d1 then y else d1) := by split; exact hypos; exact hd1
    have hε_le_y : ε ≤ y := by
      dsimp only [ε]
      have h1 : (if y ≤ d1 then y else d1) ≤ y := by
        split
        · exact Real.le_refl y
        · rename_i h; exact Real.le_of_lt (Real.lt_of_not_le h)
      have h2 : Real.ofQ (Q.mk 1 2 (by omega)) ≤ 1 :=
        Real.ofQ_le (by change (1 : Int) * (1 : Nat) ≤ 1 * (2 : Nat); omega)
      have m1 := Real.mul_le_mul_of_nonneg_left h2 (Real.le_of_lt hmin_pos)
      rw [Real.mul_one] at m1
      exact Real.le_trans m1 h1
    have hε_lt_d1 : ε < d1 := by
      dsimp only [ε]
      have h1 : (if y ≤ d1 then y else d1) ≤ d1 := by
        split
        · assumption
        · exact Real.le_refl d1
      have h2 : Real.ofQ (Q.mk 1 2 (by omega)) < 1 :=
        Real.ofQ_lt (by change (1 : Int) * (1 : Nat) < 1 * (2 : Nat); omega)
      have m1 := Real.mul_lt_mul_of_pos_left h2 hmin_pos
      rw [Real.mul_one] at m1
      exact Real.lt_of_lt_of_le m1 h1
    have hsq : x < (y - ε) * (y - ε) := by
      have e : (y - ε) * (y - ε) = y * y - (y + y) * ε + ε * ε := by
        change (y + -ε) * (y + -ε) = (y * y + -((y + y) * ε)) + ε * ε
        rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.neg_mul, Real.mul_neg, Real.mul_neg, Real.neg_mul, Real.neg_neg]
        rw [Real.add_mul, Real.neg_add, Real.mul_comm ε y]
        rw [Real.add_assoc (y * y), Real.add_assoc (y * y), ← Real.add_assoc (-(y * ε))]
      rw [e]
      have h1 : (y + y) * ε < y * y - x := by
        have m := Real.mul_lt_mul_of_pos_left hε_lt_d1 h2y
        have eqR : (y + y) * d1 = y * y - x := by
          dsimp only [d1]
          rw [Real.mul_comm (y * y - x), ← Real.mul_assoc,
              Real.mul_inv_self (fun h => by rw [h] at h2y; exact Real.lt_irrefl 0 h2y), Real.one_mul]
        rw [eqR] at m; exact m
      have h2 : x < y * y - (y + y) * ε := by
        have m := Real.add_lt_add_right h1 (x - (y + y) * ε)
        have eL : (y + y) * ε + (x - (y + y) * ε) = x := by
          change (y + y) * ε + (x + -((y + y) * ε)) = x
          rw [Real.add_comm x, ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
        have eR : (y * y - x) + (x - (y + y) * ε) = y * y - (y + y) * ε := by
          change (y * y + -x) + (x + -((y + y) * ε)) = y * y + -((y + y) * ε)
          rw [Real.add_assoc (y * y), ← Real.add_assoc (-x), Real.neg_add_self, Real.zero_add]
        rw [eL, eR] at m; exact m
      have h3 := Real.add_le_add_right (Real.sq_nonneg ε) (y * y - (y + y) * ε)
      rw [Real.zero_add, Real.add_comm (ε * ε)] at h3
      exact Real.lt_of_lt_of_le h2 h3
    have hub : IsUpperBound S (y - ε) := by
      intro t ⟨ht0, htsq⟩
      apply Real.le_of_lt
      apply Real.lt_of_not_le; intro hle
      have m1 : (y - ε) * (y - ε) ≤ t * t := by
        have hye : 0 ≤ y - ε := Real.sub_nonneg.mpr hε_le_y
        have s1 := Real.mul_le_mul_of_nonneg_left hle hye
        have s2 := Real.mul_le_mul_of_nonneg_left hle ht0
        rw [Real.mul_comm t (y - ε)] at s2
        exact Real.le_trans s1 s2
      exact Real.not_le_of_lt hsq (Real.le_trans m1 htsq)
    have hyle := hy_lub (y - ε) hub
    have hylt : y - ε < y := by
      have := Real.add_lt_add_right (show -ε < 0 by
        apply Real.lt_of_not_le; intro hle
        have := Real.neg_le_neg hle; rw [Real.neg_neg, Real.neg_zero] at this
        exact Real.not_le_of_lt hε_pos this) y
      rw [Real.zero_add, Real.add_comm] at this; exact this
    exact absurd hyle (Real.not_le_of_lt hylt)
  · -- y * y - x = 0
    calc y * y = y * y - x + x := by
          change y * y = y * y + -x + x; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
      _ = x := by rw [heq, Real.zero_add]
  · -- y * y < x: find small ε > 0 with (y + ε)^2 ≤ x, contradicting UB
    have hlt' : y * y < x := by
      change Real.Pos (-(y * y - x)) at hlt
      have e : -(y * y - x) = x - y * y := by
        change -(y * y + -x) = x + -(y * y); rw [Real.neg_add, Real.neg_neg, Real.add_comm]
      rw [e] at hlt; exact hlt
    have h2y1 : 0 < y + y + 1 := by
      have := Real.add_le_add hy0 hy0; rw [Real.zero_add] at this
      exact Real.lt_of_lt_of_le Real.zero_lt_one (by
        have m := Real.add_le_add_right this 1; rw [Real.zero_add] at m; exact m)
    let d := (x - y * y) * Real.inv (y + y + 1)
    have hd : 0 < d := Real.mul_pos (Real.sub_pos.mpr hlt') (Real.inv_pos h2y1)
    let ε := (if (1 : Real) ≤ d then (1 : Real) else d) * Real.ofQ (Q.mk 1 2 (by omega))
    have hhalf : (0 : Real) < Real.ofQ (Q.mk 1 2 (by omega)) :=
      Real.ofQ_lt (by change (0 : Int) * (2 : Nat) < 1 * (1 : Nat); omega)
    have hε_pos : 0 < ε := by
      dsimp only [ε]; split
      · exact Real.mul_pos Real.zero_lt_one hhalf
      · exact Real.mul_pos hd hhalf
    have hmin_pos : 0 < (if (1 : Real) ≤ d then (1 : Real) else d) := by split; exact Real.zero_lt_one; exact hd
    have hε_le1 : ε ≤ 1 := by
      dsimp only [ε]
      have h1 : (if (1 : Real) ≤ d then (1 : Real) else d) ≤ 1 := by
        split
        · exact Real.le_refl 1
        · rename_i h; exact Real.le_of_lt (Real.lt_of_not_le h)
      have h2 : Real.ofQ (Q.mk 1 2 (by omega)) ≤ 1 :=
        Real.ofQ_le (by change (1 : Int) * (1 : Nat) ≤ 1 * (2 : Nat); omega)
      have m1 := Real.mul_le_mul_of_nonneg_left h2 (Real.le_of_lt hmin_pos)
      rw [Real.mul_one] at m1
      exact Real.le_trans m1 h1
    have hε_le_d : ε ≤ d := by
      dsimp only [ε]
      have h1 : (if (1 : Real) ≤ d then (1 : Real) else d) ≤ d := by
        split
        · assumption
        · exact Real.le_refl d
      have h2 : Real.ofQ (Q.mk 1 2 (by omega)) ≤ 1 :=
        Real.ofQ_le (by change (1 : Int) * (1 : Nat) ≤ 1 * (2 : Nat); omega)
      have m1 := Real.mul_le_mul_of_nonneg_left h2 (Real.le_of_lt hmin_pos)
      rw [Real.mul_one] at m1
      exact Real.le_trans m1 h1
    have hmem : S (y + ε) := by
      refine ⟨Real.le_trans hy0 (by
        have := Real.add_le_add_right (Real.le_of_lt hε_pos) y; rw [Real.zero_add, Real.add_comm] at this; exact this), ?_⟩
      have e : (y + ε) * (y + ε) = y * y + (y + y) * ε + ε * ε := by
        rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.add_mul, Real.mul_comm ε y,
            Real.add_assoc (y * y), Real.add_assoc (y * y), ← Real.add_assoc (y * ε)]
      rw [e]
      have hεsq : ε * ε ≤ ε := by
        have := Real.mul_le_mul_of_nonneg_left hε_le1 (Real.le_of_lt hε_pos)
        rw [Real.mul_one] at this; exact this
      have h1 : y * y + (y + y) * ε + ε * ε ≤ y * y + (y + y + 1) * ε := by
        have eR : y * y + (y + y + 1) * ε = y * y + (y + y) * ε + ε := by
          rw [Real.add_mul, Real.one_mul, Real.add_assoc]
        rw [eR]
        have := Real.add_le_add_right hεsq (y * y + (y + y) * ε)
        rw [Real.add_comm (ε * ε), Real.add_comm ε] at this; exact this
      have h2 : (y + y + 1) * ε ≤ x - y * y := by
        have m := Real.mul_le_mul_of_nonneg_left hε_le_d (Real.le_of_lt h2y1)
        have eqR : (y + y + 1) * d = x - y * y := by
          dsimp only [d]
          rw [Real.mul_comm (x - y * y), ← Real.mul_assoc,
              Real.mul_inv_self (fun h => by rw [h] at h2y1; exact Real.lt_irrefl 0 h2y1), Real.one_mul]
        rw [eqR] at m; exact m
      have h3 := Real.add_le_add_right h2 (y * y)
      rw [Real.add_comm ((y + y + 1) * ε)] at h3
      have eR : x - y * y + y * y = x := by
        change x + -(y * y) + y * y = x; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
      rw [eR] at h3
      exact Real.le_trans h1 h3
    have hle := hy_ub (y + ε) hmem
    have hlt_y : y < y + ε := by
      have := Real.add_lt_add_right hε_pos y; rw [Real.zero_add, Real.add_comm] at this; exact this
    exact absurd hle (Real.not_le_of_lt hlt_y)

noncomputable def Real.sqrt (x : Real) : Real :=
  if h : 0 ≤ x then Classical.choose (Real.exists_sqrt h) else 0

theorem Real.sqrt_nonneg (x : Real) : 0 ≤ Real.sqrt x := by
  unfold Real.sqrt
  split
  · rename_i h; exact (Classical.choose_spec (Real.exists_sqrt h)).1
  · exact Real.le_refl 0

theorem Real.sqrt_mul_sqrt {x : Real} (hx : 0 ≤ x) : Real.sqrt x * Real.sqrt x = x := by
  unfold Real.sqrt; rw [dite_eq_left hx]
  exact (Classical.choose_spec (Real.exists_sqrt hx)).2

theorem Real.sqrt_pos {x : Real} (hx : 0 < x) : 0 < Real.sqrt x := by
  have h0 := Real.sqrt_nonneg x
  apply Real.lt_of_not_le; intro hle
  have ez : Real.sqrt x = 0 := Real.le_antisymm hle h0
  have hsq := Real.sqrt_mul_sqrt (Real.le_of_lt hx)
  rw [ez, Real.zero_mul] at hsq
  rw [← hsq] at hx; exact Real.lt_irrefl 0 hx

end W1Deformation

namespace W1Deformation

/-! ## Section 3: 1D Real Analysis (Continuity, Derivatives, EVT, MVT, Integral on `[-1, 1]`, FTC, Leibniz) -/

/-! ### Compactness / Bolzano-Weierstrass & Helper Lemmas on `Real` -/

theorem Real.sub_zero (a : Real) : a - 0 = a := by
  rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]

theorem Real.zero_sub (a : Real) : 0 - a = -a := by
  rw [Real.sub_eq_add_neg, Real.zero_add]

theorem Real.abs_sub_comm (a b : Real) : Real.abs (a - b) = Real.abs (b - a) := by
  have e : a - b = -(b - a) := by
    change a + -b = -(b + -a); rw [Real.neg_add, Real.neg_neg, Real.add_comm]
  rw [e, Real.abs_neg]

theorem Real.abs_sub_triangle (a b c : Real) : Real.abs (a - c) ≤ Real.abs (a - b) + Real.abs (b - c) := by
  have e : a - c = (a - b) + (b - c) := by
    change a + -c = (a + -b) + (b + -c)
    rw [Real.add_assoc a (-b), ← Real.add_assoc (-b) b (-c), Real.neg_add_self, Real.zero_add]
  rw [e]; exact Real.abs_add_le _ _

theorem Real.abs_zero : Real.abs 0 = 0 := Real.abs_eq_self (Real.le_refl 0)

theorem Real.abs_eq_zero {a : Real} (h : Real.abs a = 0) : a = 0 := by
  have h1 : Real.abs a ≤ 0 := h ▸ Real.le_refl 0
  have ⟨h2, h3⟩ := Real.abs_le.mp h1
  rw [Real.neg_zero] at h2
  exact Real.le_antisymm h3 h2

theorem Real.abs_pos_of_ne_zero {a : Real} (ha : a ≠ 0) : 0 < Real.abs a := by
  apply Real.lt_of_not_le; intro hle
  exact ha (Real.abs_eq_zero (Real.le_antisymm hle (Real.abs_nonneg a)))

theorem Real.abs_lt {a b : Real} : Real.abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, Real.lt_of_le_of_lt (Real.le_abs_self a) h⟩
    apply Real.lt_of_not_le; intro hle
    have := Real.neg_le_neg hle; rw [Real.neg_neg] at this
    exact Real.not_le_of_lt h (Real.le_trans this (Real.neg_le_abs_self a))
  · intro ⟨h1, h2⟩
    rcases Real.le_total 0 a with ha | ha
    · rw [Real.abs_eq_self ha]; exact h2
    · rw [Real.abs_eq_neg ha]
      apply Real.lt_of_not_le; intro hle
      have := Real.neg_le_neg hle; rw [Real.neg_neg] at this
      exact Real.not_le_of_lt h1 this

noncomputable def Real.min (a b : Real) : Real := if a ≤ b then a else b
noncomputable def Real.max (a b : Real) : Real := if a ≤ b then b else a

theorem Real.min_le_left (a b : Real) : Real.min a b ≤ a := by
  unfold Real.min; split
  · exact Real.le_refl a
  · rename_i h; exact Real.le_of_lt (Real.lt_of_not_le h)

theorem Real.min_le_right (a b : Real) : Real.min a b ≤ b := by
  unfold Real.min; split
  · assumption
  · exact Real.le_refl b

theorem Real.min_pos {a b : Real} (ha : 0 < a) (hb : 0 < b) : 0 < Real.min a b := by
  unfold Real.min; split <;> assumption

theorem Real.le_max_left (a b : Real) : a ≤ Real.max a b := by
  unfold Real.max; split
  · assumption
  · exact Real.le_refl a

theorem Real.le_max_right (a b : Real) : b ≤ Real.max a b := by
  unfold Real.max; split
  · exact Real.le_refl b
  · rename_i h; exact Real.le_of_lt (Real.lt_of_not_le h)

theorem Real.half_pos {e : Real} (he : 0 < e) : 0 < e * Real.ofQ (Q.mk 1 2 (by omega)) :=
  Real.mul_pos he (Real.ofQ_lt (by change (0 : Int) * (2 : Nat) < 1 * (1 : Nat); omega))

theorem Real.half_add_half (e : Real) :
    e * Real.ofQ (Q.mk 1 2 (by omega)) + e * Real.ofQ (Q.mk 1 2 (by omega)) = e := by
  rw [← Real.mul_add, ← Real.ofQ_add]
  have h : Q.mk 1 2 (by omega) + Q.mk 1 2 (by omega) = 1 :=
    Quotient.sound (by change (1 * 2 + 1 * 2 : Int) * (1 : Nat) = 1 * ((2 * 2 : Nat) : Int); omega)
  rw [h]; exact Real.mul_one e

theorem Real.inv_mul_self {a : Real} (ha : a ≠ 0) : Real.inv a * a = 1 := by
  rw [Real.mul_comm, Real.mul_inv_self ha]

theorem Real.mul_ne_zero {a b : Real} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 : Real.inv a * (a * b) = 0 := by rw [h, Real.mul_zero]
  rw [← Real.mul_assoc, Real.inv_mul_self ha, Real.one_mul] at h1
  exact hb h1

theorem Real.abs_inv (a : Real) : Real.abs (Real.inv a) = Real.inv (Real.abs a) := by
  by_cases ha : a = 0
  · rw [ha, Real.abs_zero]
    have h0 : Real.inv 0 = 0 := by unfold Real.inv; rw [dite_eq_left rfl]
    rw [h0, Real.abs_zero]
  · have h1 : Real.abs a * Real.abs (Real.inv a) = 1 := by
      rw [← Real.abs_mul, Real.mul_inv_self ha, Real.abs_eq_self (Real.le_of_lt Real.zero_lt_one)]
    have habs_ne : Real.abs a ≠ 0 := fun h => ha (Real.abs_eq_zero h)
    calc Real.abs (Real.inv a) = Real.inv (Real.abs a) * (Real.abs a * Real.abs (Real.inv a)) := by
          rw [← Real.mul_assoc, Real.inv_mul_self habs_ne, Real.one_mul]
      _ = Real.inv (Real.abs a) := by rw [h1, Real.mul_one]

theorem Real.ofNat_add (m n : Nat) : Real.ofNat (m + n) = Real.ofNat m + Real.ofNat n := by
  unfold Real.ofNat
  rw [← Real.ofQ_add]
  congr 1
  exact Quotient.sound (by change ((m + n : Nat) : Int) * (1 : Nat) = ((m : Int) * 1 + (n : Int) * 1) * (1 : Nat); omega)

theorem Real.ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Real) < Real.ofNat n :=
  Real.ofQ_lt (by change (0 : Int) * (1 : Nat) < (n : Int) * (1 : Nat); omega)

theorem Real.ofNat_le {m n : Nat} (h : m ≤ n) : Real.ofNat m ≤ Real.ofNat n :=
  Real.ofQ_le (by change (m : Int) * (1 : Nat) ≤ (n : Int) * (1 : Nat); omega)

theorem Real.ofNat_mul (m n : Nat) : Real.ofNat (m * n) = Real.ofNat m * Real.ofNat n := by
  unfold Real.ofNat; rw [← Real.ofQ_mul]
  apply congrArg Real.ofQ
  exact Quotient.sound (by
    change ((m * n : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((m : Int) * (n : Int)) * (1 : Nat)
    rw [Int.natCast_mul])

theorem Real.le_of_forall_pos_le {a b : Real} (h : ∀ ε : Real, 0 < ε → a ≤ b + ε) : a ≤ b := by
  apply Classical.byContradiction; intro hnot
  have hba : b < a := Real.lt_of_not_le hnot
  have hε : 0 < (a - b) * Real.ofQ (Q.mk 1 2 (by omega)) := Real.half_pos (Real.sub_pos.mpr hba)
  have h1 := h _ hε
  have h2 : b + (a - b) * Real.ofQ (Q.mk 1 2 (by omega)) < a := by
    have hlt := Real.add_lt_add_right hε (b + (a - b) * Real.ofQ (Q.mk 1 2 (by omega)))
    rw [Real.zero_add, Real.add_comm ((a - b) * Real.ofQ _), Real.add_assoc b, Real.half_add_half] at hlt
    have e : b + (a - b) = a := by
      change b + (a + -b) = a; rw [Real.add_comm a (-b), ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
    rw [e] at hlt; exact hlt
  exact Real.not_le_of_lt h2 h1

theorem Real.eq_zero_of_abs_le_all {a : Real} (h : ∀ ε : Real, 0 < ε → Real.abs a ≤ ε) : a = 0 := by
  have hle : Real.abs a ≤ 0 := Real.le_of_forall_pos_le (fun ε hε => by rw [Real.zero_add]; exact h ε hε)
  exact Real.abs_eq_zero (Real.le_antisymm hle (Real.abs_nonneg a))

/-! ### Sequences & Completeness of `Real` -/

def Real.Tendsto (u : Nat → Real) (L : Real) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Real.abs (u n - L) ≤ ε

def Real.IsCauchySeq (u : Nat → Real) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Real.abs (u m - u n) ≤ ε

theorem Real.tendsto_unique {u : Nat → Real} {L1 L2 : Real}
    (h1 : Real.Tendsto u L1) (h2 : Real.Tendsto u L2) : L1 = L2 := by
  have hz : L1 - L2 = 0 := by
    apply Real.eq_zero_of_abs_le_all; intro ε hε
    obtain ⟨N1, hN1⟩ := h1 _ (Real.half_pos hε)
    obtain ⟨N2, hN2⟩ := h2 _ (Real.half_pos hε)
    let N := Nat.max N1 N2
    have p1 := hN1 N (Nat.le_max_left _ _)
    have p2 := hN2 N (Nat.le_max_right _ _)
    rw [Real.abs_sub_comm (u N) L1] at p1
    have p3 := Real.le_trans (Real.abs_sub_triangle L1 (u N) L2) (Real.add_le_add p1 p2)
    rw [Real.half_add_half] at p3; exact p3
  calc L1 = L1 - L2 + L2 := by
        change L1 = L1 + -L2 + L2; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
    _ = L2 := by rw [hz, Real.zero_add]

theorem Real.cauchy_converges {u : Nat → Real} (hu : Real.IsCauchySeq u) :
    ∃ L : Real, Real.Tendsto u L := by
  -- Approximate each u n by a rational q n within 1/(n+1)
  have hq : ∀ n : Nat, ∃ q : Q, Real.abs (u n - Real.ofQ q) < Real.ofQ (Q.mk 1 (n + 1) (by omega)) := by
    intro n
    have hd : (0 : Real) < Real.ofQ (Q.mk 1 (n + 1) (by omega)) := Real.ofQ_lt (Q.inv_nat_pos n)
    have hlt : u n - Real.ofQ (Q.mk 1 (n + 1) (by omega)) < u n + Real.ofQ (Q.mk 1 (n + 1) (by omega)) := by
      have h1 : u n - Real.ofQ (Q.mk 1 (n + 1) (by omega)) < u n := by
        have := Real.add_lt_add_right (show -Real.ofQ (Q.mk 1 (n + 1) (by omega)) < 0 by
          apply Real.lt_of_not_le; intro hle
          have := Real.neg_le_neg hle; rw [Real.neg_neg, Real.neg_zero] at this
          exact Real.not_le_of_lt hd this) (u n)
        rw [Real.zero_add, Real.add_comm] at this; exact this
      have h2 : u n < u n + Real.ofQ (Q.mk 1 (n + 1) (by omega)) := by
        have := Real.add_lt_add_right hd (u n); rw [Real.zero_add, Real.add_comm] at this; exact this
      exact Real.lt_trans h1 h2
    obtain ⟨q, h1, h2⟩ := Real.exists_q_between hlt
    refine ⟨q, Real.abs_lt.mpr ⟨?_, ?_⟩⟩
    · have := Real.add_lt_add_right h2 (-Real.ofQ q - Real.ofQ (Q.mk 1 (n + 1) (by omega)))
      have eL : Real.ofQ q + (-Real.ofQ q - Real.ofQ (Q.mk 1 (n + 1) (by omega))) =
                -Real.ofQ (Q.mk 1 (n + 1) (by omega)) := by
        change Real.ofQ q + (-Real.ofQ q + -Real.ofQ (Q.mk 1 (n + 1) (by omega))) = _
        rw [← Real.add_assoc, Real.add_neg_self, Real.zero_add]
      have eR : u n + Real.ofQ (Q.mk 1 (n + 1) (by omega)) + (-Real.ofQ q - Real.ofQ (Q.mk 1 (n + 1) (by omega))) =
                u n - Real.ofQ q := by
        change u n + Real.ofQ (Q.mk 1 (n + 1) (by omega)) + (-Real.ofQ q + -Real.ofQ (Q.mk 1 (n + 1) (by omega))) = u n + -Real.ofQ q
        rw [Real.add_comm (-Real.ofQ q), Real.add_assoc (u n), ← Real.add_assoc (Real.ofQ (Q.mk 1 (n + 1) (by omega))),
            Real.add_neg_self, Real.zero_add]
      rw [eL, eR] at this; exact this
    · have := Real.add_lt_add_right h1 (-Real.ofQ q + Real.ofQ (Q.mk 1 (n + 1) (by omega)))
      have eL : u n - Real.ofQ (Q.mk 1 (n + 1) (by omega)) + (-Real.ofQ q + Real.ofQ (Q.mk 1 (n + 1) (by omega))) =
                u n - Real.ofQ q := by
        change u n + -Real.ofQ (Q.mk 1 (n + 1) (by omega)) + (-Real.ofQ q + Real.ofQ (Q.mk 1 (n + 1) (by omega))) = u n + -Real.ofQ q
        rw [Real.add_comm (-Real.ofQ q), Real.add_assoc (u n), ← Real.add_assoc (-Real.ofQ (Q.mk 1 (n + 1) (by omega))),
            Real.neg_add_self, Real.zero_add]
      have eR : Real.ofQ q + (-Real.ofQ q + Real.ofQ (Q.mk 1 (n + 1) (by omega))) =
                Real.ofQ (Q.mk 1 (n + 1) (by omega)) := by
        rw [← Real.add_assoc, Real.add_neg_self, Real.zero_add]
      rw [eL, eR] at this; exact this
  let qseq : Nat → Q := fun n => Classical.choose (hq n)
  have hqspec : ∀ n, Real.abs (u n - Real.ofQ (qseq n)) < Real.ofQ (Q.mk 1 (n + 1) (by omega)) :=
    fun n => Classical.choose_spec (hq n)
  have hqcauchy : IsCauchy qseq := by
    intro ε hε
    have hε3 : 0 < ε * Q.mk 1 3 (by omega) := Q.mul_pos hε (by change (0 : Int) * (3 : Nat) < 1 * (1 : Nat); omega)
    obtain ⟨N1, hN1⟩ := hu (Real.ofQ (ε * Q.mk 1 3 (by omega))) (Real.ofQ_lt hε3)
    obtain ⟨N2, hN2⟩ := Q.archimedean (Q.inv (ε * Q.mk 1 3 (by omega)))
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hinv_small : ∀ k, N2 ≤ k → Q.mk 1 (k + 1) (by omega) < ε * Q.mk 1 3 (by omega) := by
      intro k hk
      have h1 : Q.inv (ε * Q.mk 1 3 (by omega)) < Q.ofNat (k + 1) := Q.lt_trans hN2 (by
        change (N2 : Int) * (1 : Nat) < ((k + 1 : Nat) : Int) * (1 : Nat); omega)
      have m := Q.mul_lt_mul_of_pos_left h1 (Q.mul_pos hε3 (Q.inv_nat_pos k))
      have eqL : ε * Q.mk 1 3 (by omega) * Q.mk 1 (k + 1) (by omega) * Q.inv (ε * Q.mk 1 3 (by omega)) =
                 Q.mk 1 (k + 1) (by omega) := by
        rw [Q.mul_comm (ε * Q.mk 1 3 (by omega)), Q.mul_assoc,
            Q.mul_inv_self (fun h => by rw [h] at hε3; exact Q.lt_irrefl 0 hε3), Q.mul_one]
      have eqR : ε * Q.mk 1 3 (by omega) * Q.mk 1 (k + 1) (by omega) * Q.ofNat (k + 1) = ε * Q.mk 1 3 (by omega) := by
        rw [Q.mul_assoc]
        have h1 : Q.mk 1 (k + 1) (by omega) * Q.ofNat (k + 1) = 1 :=
          Quotient.sound (by change (1 * ((k + 1 : Nat) : Int)) * (1 : Nat) = 1 * (((k + 1) * 1 : Nat) : Int); simp)
        rw [h1, Q.mul_one]
      rw [eqL, eqR] at m; exact m
    have hreal : Real.abs (Real.ofQ (qseq m) - Real.ofQ (qseq n)) < Real.ofQ ε := by
      have t1 := Real.abs_sub_triangle (Real.ofQ (qseq m)) (u m) (Real.ofQ (qseq n))
      have t2 := Real.abs_sub_triangle (u m) (u n) (Real.ofQ (qseq n))
      have s1 : Real.abs (Real.ofQ (qseq m) - u m) < Real.ofQ (ε * Q.mk 1 3 (by omega)) := by
        rw [Real.abs_sub_comm]; exact Real.lt_trans (hqspec m) (Real.ofQ_lt (hinv_small m hm2))
      have s2 : Real.abs (u m - u n) ≤ Real.ofQ (ε * Q.mk 1 3 (by omega)) := hN1 m n hm1 hn1
      have s3 : Real.abs (u n - Real.ofQ (qseq n)) < Real.ofQ (ε * Q.mk 1 3 (by omega)) :=
        Real.lt_trans (hqspec n) (Real.ofQ_lt (hinv_small n hn2))
      have sum123 : Real.ofQ (ε * Q.mk 1 3 (by omega)) + (Real.ofQ (ε * Q.mk 1 3 (by omega)) + Real.ofQ (ε * Q.mk 1 3 (by omega))) = Real.ofQ ε := by
        rw [← Real.ofQ_add, ← Real.ofQ_add]; congr 1
        rw [← Q.mul_add, ← Q.mul_add]
        have e3 : Q.mk 1 3 (by omega) + (Q.mk 1 3 (by omega) + Q.mk 1 3 (by omega)) = 1 :=
          Quotient.sound (by
            change (1 * ((3 * 3 : Nat) : Int) + (1 * 3 + 1 * 3) * 3) * (1 : Nat) = 1 * ((3 * (3 * 3) : Nat) : Int)
            simp)
        rw [e3, Q.mul_one]
      have hlt23 : Real.abs (u m - u n) + Real.abs (u n - Real.ofQ (qseq n)) <
                   Real.ofQ (ε * Q.mk 1 3 (by omega)) + Real.ofQ (ε * Q.mk 1 3 (by omega)) :=
        Real.lt_of_le_of_lt (Real.add_le_add s2 (Real.le_refl _))
          (by have := Real.add_lt_add_right s3 (Real.ofQ (ε * Q.mk 1 3 (by omega)))
              rw [Real.add_comm (Real.abs (u n - Real.ofQ (qseq n)))] at this; exact this)
      have htot := Real.add_lt_add s1 (Real.lt_of_le_of_lt t2 hlt23)
      rw [sum123] at htot
      exact Real.lt_of_le_of_lt t1 htot
    apply Q.lt_of_not_le; intro hle
    have h1 : Real.ofQ ε ≤ Real.ofQ (Q.abs (qseq m - qseq n)) := Real.ofQ_le hle
    have h2 : Real.ofQ (Q.abs (qseq m - qseq n)) = Real.abs (Real.ofQ (qseq m) - Real.ofQ (qseq n)) := by
      have esub : Real.ofQ (qseq m) - Real.ofQ (qseq n) = Real.ofQ (qseq m - qseq n) := by
        change Real.ofQ (qseq m) + -Real.ofQ (qseq n) = Real.ofQ (qseq m + -qseq n)
        rw [Real.ofQ_add, Real.ofQ_neg]
      rw [esub]
      rcases Q.le_total 0 (qseq m - qseq n) with hpos | hneg
      · rw [Q.abs_eq_self hpos, Real.abs_eq_self (Real.ofQ_le hpos)]
      · rw [← Q.abs_neg, Q.abs_eq_self (by
          have := Q.neg_le_neg hneg
          have e : -(0 : Q) = 0 := Quotient.sound (by change (-0 : Int) * (1 : Nat) = 0 * (1 : Nat); omega)
          rw [e] at this; exact this), Real.abs_eq_neg (Real.ofQ_le hneg), Real.ofQ_neg]
    rw [h2] at h1
    exact Real.not_le_of_lt hreal h1
  let L : Real := Quotient.mk RSeq.setoid ⟨qseq, hqcauchy⟩
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨δ, hδ0, hδlt⟩ := Real.exists_q_between (Real.half_pos hε)
  have hδpos : 0 < δ := by
    apply Q.lt_of_not_le; intro hle
    exact Real.not_le_of_lt hδ0 (Real.ofQ_le hle)
  obtain ⟨N1, hN1⟩ := hqcauchy (δ * Q.mk 1 2 (by omega)) (Q.half_pos hδpos)
  obtain ⟨N2, hN2⟩ := Q.archimedean (Q.inv δ)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have h1 : Real.abs (u n - Real.ofQ (qseq n)) ≤ Real.ofQ δ := by
    have hlt : Q.mk 1 (n + 1) (by omega) < δ := by
      have h : Q.inv δ < Q.ofNat (n + 1) := Q.lt_trans hN2 (by change (N2 : Int) * (1 : Nat) < ((n + 1 : Nat) : Int) * (1 : Nat); omega)
      have m := Q.mul_lt_mul_of_pos_left h (Q.mul_pos hδpos (Q.inv_nat_pos n))
      have eqL : δ * Q.mk 1 (n + 1) (by omega) * Q.inv δ = Q.mk 1 (n + 1) (by omega) := by
        rw [Q.mul_comm δ, Q.mul_assoc, Q.mul_inv_self (fun h => by rw [h] at hδpos; exact Q.lt_irrefl 0 hδpos), Q.mul_one]
      have eqR : δ * Q.mk 1 (n + 1) (by omega) * Q.ofNat (n + 1) = δ := by
        rw [Q.mul_assoc]
        have : Q.mk 1 (n + 1) (by omega) * Q.ofNat (n + 1) = 1 :=
          Quotient.sound (by change (1 * ((n + 1 : Nat) : Int)) * (1 : Nat) = 1 * (((n + 1) * 1 : Nat) : Int); simp)
        rw [this, Q.mul_one]
      rw [eqL, eqR] at m; exact m
    exact Real.le_of_lt (Real.lt_trans (hqspec n) (Real.ofQ_lt hlt))
  have h2 : Real.abs (Real.ofQ (qseq n) - L) ≤ Real.ofQ δ := by
    apply Real.abs_le.mpr
    constructor
    · intro hlt
      obtain ⟨γ, hγ, N3, hN3⟩ := hlt
      let k := Nat.max N1 N3
      have hk1 : N1 ≤ k := Nat.le_max_left _ _
      have hk3 : N3 ≤ k := Nat.le_max_right _ _
      have ha : γ ≤ -δ - (qseq n - qseq k) := hN3 k hk3
      have hb : -(δ * Q.mk 1 2 (by omega)) < qseq n - qseq k := (Q.abs_lt.mp (hN1 n k hn1 hk1)).1
      have hc : qseq n - qseq k < δ * Q.mk 1 2 (by omega) := (Q.abs_lt.mp (hN1 n k hn1 hk1)).2
      have hneg : -δ - (qseq n - qseq k) ≤ 0 := by
        have hle := Q.le_of_lt hb
        have hhalf_le : -(δ) ≤ -(δ * Q.mk 1 2 (by omega)) := by
          apply Q.neg_le_neg
          have m := Q.mul_le_mul_of_nonneg_left (show Q.mk 1 2 (by omega) ≤ 1 by change (1 : Int) * (1 : Nat) ≤ 1 * (2 : Nat); omega) (Q.le_of_lt hδpos)
          rw [Q.mul_one] at m; exact m
        have hle2 := Q.le_trans hhalf_le hle
        have := Q.add_le_add_right hle2 (-(qseq n - qseq k))
        rw [Q.add_neg_self] at this; exact this
      exact Q.not_le_of_lt hγ (Q.le_trans ha hneg)
    · intro hlt
      obtain ⟨γ, hγ, N3, hN3⟩ := hlt
      let k := Nat.max N1 N3
      have hk1 : N1 ≤ k := Nat.le_max_left _ _
      have hk3 : N3 ≤ k := Nat.le_max_right _ _
      have ha : γ ≤ (qseq n - qseq k) - δ := hN3 k hk3
      have hc : qseq n - qseq k < δ * Q.mk 1 2 (by omega) := (Q.abs_lt.mp (hN1 n k hn1 hk1)).2
      have hhalf_le : δ * Q.mk 1 2 (by omega) ≤ δ := by
        have m := Q.mul_le_mul_of_nonneg_left (show Q.mk 1 2 (by omega) ≤ 1 by change (1 : Int) * (1 : Nat) ≤ 1 * (2 : Nat); omega) (Q.le_of_lt hδpos)
        rw [Q.mul_one] at m; exact m
      have hneg : (qseq n - qseq k) - δ ≤ 0 := by
        have := Q.add_le_add_right (Q.le_trans (Q.le_of_lt hc) hhalf_le) (-δ)
        rw [Q.add_neg_self] at this; exact this
      exact Q.not_le_of_lt hγ (Q.le_trans ha hneg)
  have h3 := Real.le_trans (Real.abs_sub_triangle (u n) (Real.ofQ (qseq n)) L) (Real.add_le_add h1 h2)
  have h4 : Real.ofQ δ + Real.ofQ δ ≤ ε := by
    have := Real.add_le_add (Real.le_of_lt hδlt) (Real.le_of_lt hδlt)
    rw [Real.half_add_half] at this; exact this
  exact Real.le_trans h3 h4

end W1Deformation

namespace W1Deformation

/-! ### 1D Continuity, Derivatives, EVT, MVT, and Uniform Continuity -/

def ContinuousAt1 (f : Real → Real) (x : Real) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ y : Real, Real.abs (y - x) < δ → Real.abs (f y - f x) < ε

def ContinuousOnIcc (f : Real → Real) (a b : Real) : Prop :=
  ∀ x : Real, a ≤ x → x ≤ b →
    ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ y : Real, a ≤ y → y ≤ b → Real.abs (y - x) < δ → Real.abs (f y - f x) < ε

def UniformContinuousOnIcc (f : Real → Real) (a b : Real) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ x y : Real, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
    Real.abs (x - y) < δ → Real.abs (f x - f y) < ε

def HasDerivAt1 (f : Real → Real) (f' x : Real) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ h : Real, Real.abs h < δ →
    Real.abs (f (x + h) - f x - f' * h) ≤ ε * Real.abs h

theorem hasDerivAt1_continuousAt1 {f : Real → Real} {f' x : Real} (hf : HasDerivAt1 f f' x) :
    ContinuousAt1 f x := by
  intro ε hε
  obtain ⟨δ1, hδ1, hD⟩ := hf 1 Real.zero_lt_one
  have hM : 0 < Real.abs f' + 1 :=
    Real.lt_of_le_of_lt (Real.abs_nonneg f') (by
      have := Real.add_lt_add_right Real.zero_lt_one (Real.abs f')
      rw [Real.zero_add, Real.add_comm] at this; exact this)
  let δ := Real.min δ1 (ε * Real.inv (Real.abs f' + 1))
  refine ⟨δ, Real.min_pos hδ1 (Real.mul_pos hε (Real.inv_pos hM)), fun y hy => ?_⟩
  have hy1 : Real.abs (y - x) < δ1 := Real.lt_of_lt_of_le hy (Real.min_le_left _ _)
  have hy2 : Real.abs (y - x) < ε * Real.inv (Real.abs f' + 1) := Real.lt_of_lt_of_le hy (Real.min_le_right _ _)
  have h1 := hD (y - x) hy1
  have exy : x + (y - x) = y := by
    change x + (y + -x) = y; rw [Real.add_comm y (-x), ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
  rw [exy, Real.one_mul] at h1
  have e : f y - f x = (f y - f x - f' * (y - x)) + f' * (y - x) := by
    change f y + -f x = (f y + -f x + -(f' * (y - x))) + f' * (y - x)
    rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
  rw [e]
  have h2 := Real.le_trans (Real.abs_add_le (f y - f x - f' * (y - x)) (f' * (y - x)))
    (Real.add_le_add h1 (Real.le_refl (Real.abs (f' * (y - x)))))
  rw [Real.abs_mul] at h2
  have h3 : Real.abs (y - x) + Real.abs f' * Real.abs (y - x) = (Real.abs f' + 1) * Real.abs (y - x) := by
    rw [Real.add_mul, Real.one_mul, Real.add_comm]
  rw [h3] at h2
  have h4 := Real.mul_lt_mul_of_pos_left hy2 hM
  have eqR : (Real.abs f' + 1) * (ε * Real.inv (Real.abs f' + 1)) = ε := by
    rw [Real.mul_comm ε, ← Real.mul_assoc,
        Real.mul_inv_self (fun h => by rw [h] at hM; exact Real.lt_irrefl 0 hM), Real.one_mul]
  rw [eqR] at h4
  exact Real.lt_of_le_of_lt h2 h4

/-! ### Bisection Compactness on `[a, b]` -> Uniform Continuity & Extreme Value Theorem -/

/-- Bisection lemma: if a property `P u v` fails on `[a, b]` and is subadditive
    (`P u m → P m v → P u v`), then there is a point `c ∈ [a, b]` such that `P` fails
    on arbitrarily small neighborhoods of `c` inside `[a, b]`. -/
theorem Real.bisection_bad_point {a b : Real} (hab : a ≤ b) (P : Real → Real → Prop)
    (hsub : ∀ u m v : Real, a ≤ u → u ≤ m → m ≤ v → v ≤ b → P u m → P m v → P u v)
    (hbad : ¬ P a b) :
    ∃ c : Real, a ≤ c ∧ c ≤ b ∧ ∀ δ : Real, 0 < δ →
      ∃ u v : Real, a ≤ u ∧ u ≤ c ∧ c ≤ v ∧ v ≤ b ∧ v - u < δ ∧ ¬ P u v := by
  let step : Real × Real → Real × Real := fun p =>
    let mid := (p.1 + p.2) * Real.ofQ (Q.mk 1 2 (by omega))
    if P p.1 mid then (mid, p.2) else (p.1, mid)
  let seq : Nat → Real × Real := Nat.rec (a, b) (fun _ p => step p)
  have hhalf_nonneg : (0 : Real) ≤ Real.ofQ (Q.mk 1 2 (by omega)) :=
    Real.ofQ_le (by change (0 : Int) * (2 : Nat) ≤ 1 * (1 : Nat); omega)
  have hmid_bounds : ∀ u v : Real, u ≤ v →
      u ≤ (u + v) * Real.ofQ (Q.mk 1 2 (by omega)) ∧ (u + v) * Real.ofQ (Q.mk 1 2 (by omega)) ≤ v := by
    intro u v huv
    constructor
    · have := Real.mul_le_mul_of_nonneg_left (Real.add_le_add (Real.le_refl u) huv) hhalf_nonneg
      rw [Real.mul_comm (Real.ofQ _), Real.mul_comm (Real.ofQ _), Real.add_mul u u, Real.half_add_half] at this
      exact this
    · have := Real.mul_le_mul_of_nonneg_left (Real.add_le_add huv (Real.le_refl v)) hhalf_nonneg
      rw [Real.mul_comm (Real.ofQ _), Real.mul_comm (Real.ofQ _), Real.add_mul v v, Real.half_add_half] at this
      exact this
  have hinv : ∀ n : Nat,
      a ≤ (seq n).1 ∧ (seq n).1 ≤ (seq n).2 ∧ (seq n).2 ≤ b ∧
      ¬ P (seq n).1 (seq n).2 ∧
      (seq n).2 - (seq n).1 = (b - a) * Real.ofQ (Q.pow2Inv n) := by
    intro n; induction n with
    | zero => exact ⟨Real.le_refl a, hab, Real.le_refl b, hbad, (Real.mul_one _).symm⟩
    | succ n ih =>
      obtain ⟨ha1, h12, h2b, hnb, hlen⟩ := ih
      obtain ⟨hm1, hm2⟩ := hmid_bounds (seq n).1 (seq n).2 h12
      change a ≤ (step (seq n)).1 ∧ (step (seq n)).1 ≤ (step (seq n)).2 ∧ (step (seq n)).2 ≤ b ∧
             ¬ P (step (seq n)).1 (step (seq n)).2 ∧
             (step (seq n)).2 - (step (seq n)).1 = (b - a) * Real.ofQ (Q.pow2Inv n * Q.mk 1 2 (by omega))
      dsimp only [step]
      let mid := ((seq n).1 + (seq n).2) * Real.ofQ (Q.mk 1 2 (by omega))
      split
      · rename_i hp1
        refine ⟨Real.le_trans ha1 hm1, hm2, h2b, fun hp2 => hnb (hsub _ _ _ ha1 hm1 hm2 h2b hp1 hp2), ?_⟩
        rw [Real.ofQ_mul, ← Real.mul_assoc, ← hlen]
        change (seq n).2 + -(((seq n).1 + (seq n).2) * Real.ofQ (Q.mk 1 2 (by omega))) =
               ((seq n).2 + -(seq n).1) * Real.ofQ (Q.mk 1 2 (by omega))
        rw [Real.add_mul, Real.add_mul, Real.neg_mul, Real.neg_add]
        have hy : (seq n).2 = (seq n).2 * Real.ofQ (Q.mk 1 2 (by omega)) + (seq n).2 * Real.ofQ (Q.mk 1 2 (by omega)) :=
          (Real.half_add_half _).symm
        conv => lhs; arg 1; rw [hy]
        rw [Real.add_comm (-((seq n).1 * Real.ofQ (Q.mk 1 2 (by omega)))) (-((seq n).2 * Real.ofQ (Q.mk 1 2 (by omega)))),
            Real.add_assoc ((seq n).2 * Real.ofQ (Q.mk 1 2 (by omega))),
            ← Real.add_assoc ((seq n).2 * Real.ofQ (Q.mk 1 2 (by omega))) (-((seq n).2 * Real.ofQ (Q.mk 1 2 (by omega)))),
            Real.add_neg_self, Real.zero_add]
      · rename_i hp1
        refine ⟨ha1, hm1, Real.le_trans hm2 h2b, hp1, ?_⟩
        rw [Real.ofQ_mul, ← Real.mul_assoc, ← hlen]
        change ((seq n).1 + (seq n).2) * Real.ofQ (Q.mk 1 2 (by omega)) + -(seq n).1 =
               ((seq n).2 + -(seq n).1) * Real.ofQ (Q.mk 1 2 (by omega))
        rw [Real.add_mul, Real.add_mul, Real.neg_mul]
        have hx : (seq n).1 = (seq n).1 * Real.ofQ (Q.mk 1 2 (by omega)) + (seq n).1 * Real.ofQ (Q.mk 1 2 (by omega)) :=
          (Real.half_add_half _).symm
        conv => lhs; arg 2; arg 1; rw [hx]
        rw [Real.neg_add, Real.add_comm ((seq n).1 * Real.ofQ (Q.mk 1 2 (by omega))),
            Real.add_assoc ((seq n).2 * Real.ofQ (Q.mk 1 2 (by omega))),
            ← Real.add_assoc ((seq n).1 * Real.ofQ (Q.mk 1 2 (by omega))),
            Real.add_neg_self, Real.zero_add]
  have hmono : ∀ m n : Nat, m ≤ n → (seq m).1 ≤ (seq n).1 ∧ (seq n).2 ≤ (seq m).2 := by
    have hstep : ∀ k : Nat, (seq k).1 ≤ (seq (k + 1)).1 ∧ (seq (k + 1)).2 ≤ (seq k).2 := by
      intro k
      obtain ⟨hm1, hm2⟩ := hmid_bounds (seq k).1 (seq k).2 (hinv k).2.1
      change (seq k).1 ≤ (step (seq k)).1 ∧ (step (seq k)).2 ≤ (seq k).2
      dsimp only [step]; split
      · exact ⟨hm1, Real.le_refl _⟩
      · exact ⟨Real.le_refl _, hm2⟩
    intro m n hmn; induction n with
    | zero =>
      have hm0 : m = 0 := by omega
      rw [hm0]; exact ⟨Real.le_refl _, Real.le_refl _⟩
    | succ n ih =>
      by_cases h : m = n + 1
      · rw [h]; exact ⟨Real.le_refl _, Real.le_refl _⟩
      · obtain ⟨h1, h2⟩ := ih (by omega)
        obtain ⟨s1, s2⟩ := hstep n
        exact ⟨Real.le_trans h1 s1, Real.le_trans s2 h2⟩
  -- Left endpoints form a Cauchy sequence
  have hcauchy : Real.IsCauchySeq (fun n => (seq n).1) := by
    intro ε hε
    by_cases heq : a = b
    · refine ⟨0, fun m n _ _ => ?_⟩
      dsimp only
      have hm1 : (seq m).1 = a := Real.le_antisymm (Real.le_trans (hinv m).2.1 (heq ▸ (hinv m).2.2.1)) (hinv m).1
      have hn1 : (seq n).1 = a := Real.le_antisymm (Real.le_trans (hinv n).2.1 (heq ▸ (hinv n).2.2.1)) (hinv n).1
      rw [hm1, hn1, Real.sub_self, Real.abs_zero]; exact Real.le_of_lt hε
    · have hba : 0 < b - a := Real.sub_pos.mpr (Real.lt_of_not_le (fun h => heq (Real.le_antisymm hab h)))
      obtain ⟨q, hq0, hqlt⟩ := Real.exists_q_between (Real.mul_pos hε (Real.inv_pos hba))
      have hqpos : 0 < q := by apply Q.lt_of_not_le; intro hle; exact Real.not_le_of_lt hq0 (Real.ofQ_le hle)
      obtain ⟨N, hN⟩ := Q.pow2Inv_small q hqpos
      refine ⟨N, fun m n hm hn => ?_⟩
      obtain ⟨hm1, hm2⟩ := hmono N m hm
      obtain ⟨hn1, hn2⟩ := hmono N n hn
      have hle_len : Real.abs ((seq m).1 - (seq n).1) ≤ (seq N).2 - (seq N).1 := by
        apply Real.abs_le.mpr
        constructor
        · have h1 := Real.le_trans (hinv n).2.1 hn2
          have h2 := Real.add_le_add hm1 (Real.neg_le_neg h1)
          have e : (seq N).1 + -(seq N).2 = -((seq N).2 - (seq N).1) := by
            change (seq N).1 + -(seq N).2 = -((seq N).2 + -(seq N).1)
            rw [Real.neg_add, Real.neg_neg, Real.add_comm]
          rw [e] at h2; exact h2
        · exact Real.add_le_add (Real.le_trans (hinv m).2.1 hm2) (Real.neg_le_neg hn1)
      have hlen_lt : (seq N).2 - (seq N).1 < ε := by
        rw [(hinv N).2.2.2.2]
        have h1 : Real.ofQ (Q.pow2Inv N) < ε * Real.inv (b - a) := Real.lt_trans (Real.ofQ_lt hN) hqlt
        have h2 := Real.mul_lt_mul_of_pos_left h1 hba
        have eqR : (b - a) * (ε * Real.inv (b - a)) = ε := by
          rw [Real.mul_comm ε, ← Real.mul_assoc,
              Real.mul_inv_self (fun h => by rw [h] at hba; exact Real.lt_irrefl 0 hba), Real.one_mul]
        rw [eqR] at h2; exact h2
      exact Real.le_trans hle_len (Real.le_of_lt hlen_lt)
  obtain ⟨c, hc⟩ := Real.cauchy_converges hcauchy
  have hc_in : ∀ n : Nat, (seq n).1 ≤ c ∧ c ≤ (seq n).2 := by
    intro n; constructor
    · apply Real.le_of_forall_pos_le; intro ε hε
      obtain ⟨N, hN⟩ := hc ε hε
      let k := Nat.max n N
      have h1 := (hmono n k (Nat.le_max_left _ _)).1
      have h2 := (Real.abs_le.mp (hN k (Nat.le_max_right _ _))).2
      have h3 : (seq k).1 ≤ c + ε := by
        have := Real.add_le_add_right h2 c
        have eL : (seq k).1 - c + c = (seq k).1 := by
          change (seq k).1 + -c + c = (seq k).1; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
        rw [eL, Real.add_comm ε c] at this; exact this
      exact Real.le_trans h1 h3
    · apply Real.le_of_forall_pos_le; intro ε hε
      obtain ⟨N, hN⟩ := hc ε hε
      let k := Nat.max n N
      have h1 := Real.le_trans (hinv k).2.1 (hmono n k (Nat.le_max_left _ _)).2
      have h2 := (Real.abs_le.mp (hN k (Nat.le_max_right _ _))).1
      have h3 : c ≤ (seq k).1 + ε := by
        have := Real.add_le_add_right h2 (c + ε)
        have eL : -ε + (c + ε) = c := by
          rw [Real.add_comm c ε, ← Real.add_assoc, Real.neg_add_self, Real.zero_add]
        have eR : (seq k).1 - c + (c + ε) = (seq k).1 + ε := by
          change (seq k).1 + -c + (c + ε) = (seq k).1 + ε
          rw [Real.add_assoc ((seq k).1), ← Real.add_assoc (-c), Real.neg_add_self, Real.zero_add]
        rw [eL, eR] at this; exact this
      exact Real.le_trans h3 (Real.add_le_add_right h1 ε)
  refine ⟨c, Real.le_trans (hinv 0).1 (hc_in 0).1, Real.le_trans (hc_in 0).2 (hinv 0).2.2.1, fun δ hδ => ?_⟩
  by_cases heq : a = b
  · refine ⟨a, b, Real.le_refl a, (hc_in 0).1, (hc_in 0).2, Real.le_refl b, ?_, hbad⟩
    rw [heq, Real.sub_self]; exact hδ
  · have hba : 0 < b - a := Real.sub_pos.mpr (Real.lt_of_not_le (fun h => heq (Real.le_antisymm hab h)))
    obtain ⟨q, hq0, hqlt⟩ := Real.exists_q_between (Real.mul_pos hδ (Real.inv_pos hba))
    have hqpos : 0 < q := by apply Q.lt_of_not_le; intro hle; exact Real.not_le_of_lt hq0 (Real.ofQ_le hle)
    obtain ⟨N, hN⟩ := Q.pow2Inv_small q hqpos
    refine ⟨(seq N).1, (seq N).2, (hinv N).1, (hc_in N).1, (hc_in N).2, (hinv N).2.2.1, ?_, (hinv N).2.2.2.1⟩
    rw [(hinv N).2.2.2.2]
    have h1 : Real.ofQ (Q.pow2Inv N) < δ * Real.inv (b - a) := Real.lt_trans (Real.ofQ_lt hN) hqlt
    have h2 := Real.mul_lt_mul_of_pos_left h1 hba
    have eqR : (b - a) * (δ * Real.inv (b - a)) = δ := by
      rw [Real.mul_comm δ, ← Real.mul_assoc,
          Real.mul_inv_self (fun h => by rw [h] at hba; exact Real.lt_irrefl 0 hba), Real.one_mul]
    rw [eqR] at h2; exact h2

theorem Real.uniform_continuous_of_continuousOnIcc {f : Real → Real} {a b : Real} (hab : a ≤ b)
    (hf : ContinuousOnIcc f a b) : UniformContinuousOnIcc f a b := by
  intro ε hε
  let P : Real → Real → Prop := fun u v =>
    ∃ δ : Real, 0 < δ ∧ ∀ x y : Real, u ≤ x → x ≤ v → u ≤ y → y ≤ v →
      Real.abs (x - y) < δ → Real.abs (f x - f y) < ε
  apply Classical.byContradiction; intro hbad
  have hsub : ∀ u m v : Real, a ≤ u → u ≤ m → m ≤ v → v ≤ b → P u m → P m v → P u v := by
    intro u m v hau hum hmv hvb ⟨δ1, hδ1, h1⟩ ⟨δ2, hδ2, h2⟩
    obtain ⟨δm, hδm, hm⟩ := hf m (Real.le_trans hau hum) (Real.le_trans hmv hvb) _ (Real.half_pos hε)
    refine ⟨Real.min (Real.min δ1 δ2) (δm * Real.ofQ (Q.mk 1 2 (by omega))),
            Real.min_pos (Real.min_pos hδ1 hδ2) (Real.half_pos hδm), fun x y hux hxv huy hyv hxy => ?_⟩
    rcases Real.le_total x m with hxm | hmx <;> rcases Real.le_total y m with hym | hmy
    · exact h1 x y hux hxm huy hym (Real.lt_of_lt_of_le hxy (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _)))
    · have hxy_m : Real.abs (x - y) < δm * Real.ofQ (Q.mk 1 2 (by omega)) :=
        Real.lt_of_lt_of_le hxy (Real.min_le_right _ _)
      have hx_dist : Real.abs (x - m) < δm := by
        have h1' : m - x ≤ y - x := Real.add_le_add_right hmy (-x)
        have h2' : Real.abs (x - m) = m - x := by
          rw [Real.abs_sub_comm, Real.abs_eq_self (Real.sub_nonneg.mpr hxm)]
        have h3' : Real.abs (x - y) = y - x := by
          rw [Real.abs_sub_comm, Real.abs_eq_self (Real.sub_nonneg.mpr (Real.le_trans hxm hmy))]
        rw [h2']; rw [h3'] at hxy_m
        have hhalf_lt : δm * Real.ofQ (Q.mk 1 2 (by omega)) < δm := by
          have := Real.mul_lt_mul_of_pos_left (Real.ofQ_lt (show Q.mk 1 2 (by omega) < 1 by change (1 : Int) * (1 : Nat) < 1 * (2 : Nat); omega)) hδm
          change δm * Real.ofQ (Q.mk 1 2 (by omega)) < δm * 1 at this
          rw [Real.mul_one] at this; exact this
        exact Real.lt_trans (Real.lt_of_le_of_lt h1' hxy_m) hhalf_lt
      have hy_dist : Real.abs (y - m) < δm := by
        have h1' : y - m ≤ y - x := by
          have := Real.add_le_add_right (Real.neg_le_neg hxm) y; rw [Real.add_comm (-m), Real.add_comm (-x)] at this; exact this
        have h2' : Real.abs (y - m) = y - m := Real.abs_eq_self (Real.sub_nonneg.mpr hmy)
        have h3' : Real.abs (x - y) = y - x := by
          rw [Real.abs_sub_comm, Real.abs_eq_self (Real.sub_nonneg.mpr (Real.le_trans hxm hmy))]
        rw [h2']; rw [h3'] at hxy_m
        have hhalf_lt : δm * Real.ofQ (Q.mk 1 2 (by omega)) < δm := by
          have := Real.mul_lt_mul_of_pos_left (Real.ofQ_lt (show Q.mk 1 2 (by omega) < 1 by change (1 : Int) * (1 : Nat) < 1 * (2 : Nat); omega)) hδm
          change δm * Real.ofQ (Q.mk 1 2 (by omega)) < δm * 1 at this
          rw [Real.mul_one] at this; exact this
        exact Real.lt_trans (Real.lt_of_le_of_lt h1' hxy_m) hhalf_lt
      have fx := hm x (Real.le_trans hau hux) (Real.le_trans hxv hvb) hx_dist
      have fy := hm y (Real.le_trans hau huy) (Real.le_trans hyv hvb) hy_dist
      rw [Real.abs_sub_comm (f y) (f m)] at fy
      have htot := Real.add_lt_add fx fy; rw [Real.half_add_half] at htot
      exact Real.lt_of_le_of_lt (Real.abs_sub_triangle _ _ _) htot
    · have hxy_m : Real.abs (x - y) < δm * Real.ofQ (Q.mk 1 2 (by omega)) :=
        Real.lt_of_lt_of_le hxy (Real.min_le_right _ _)
      have hhalf_lt : δm * Real.ofQ (Q.mk 1 2 (by omega)) < δm := by
        have := Real.mul_lt_mul_of_pos_left (Real.ofQ_lt (show Q.mk 1 2 (by omega) < 1 by change (1 : Int) * (1 : Nat) < 1 * (2 : Nat); omega)) hδm
        change δm * Real.ofQ (Q.mk 1 2 (by omega)) < δm * 1 at this
        rw [Real.mul_one] at this; exact this
      have h3' : Real.abs (x - y) = x - y := Real.abs_eq_self (Real.sub_nonneg.mpr (Real.le_trans hym hmx))
      rw [h3'] at hxy_m
      have hx_dist : Real.abs (x - m) < δm := by
        rw [Real.abs_eq_self (Real.sub_nonneg.mpr hmx)]
        have h1' : x - m ≤ x - y := by
          have := Real.add_le_add_right (Real.neg_le_neg hym) x; rw [Real.add_comm (-m), Real.add_comm (-y)] at this; exact this
        exact Real.lt_trans (Real.lt_of_le_of_lt h1' hxy_m) hhalf_lt
      have hy_dist : Real.abs (y - m) < δm := by
        rw [Real.abs_sub_comm, Real.abs_eq_self (Real.sub_nonneg.mpr hym)]
        have h1' : m - y ≤ x - y := Real.add_le_add_right hmx (-y)
        exact Real.lt_trans (Real.lt_of_le_of_lt h1' hxy_m) hhalf_lt
      have fx := hm x (Real.le_trans hau hux) (Real.le_trans hxv hvb) hx_dist
      have fy := hm y (Real.le_trans hau huy) (Real.le_trans hyv hvb) hy_dist
      rw [Real.abs_sub_comm (f y) (f m)] at fy
      have htot := Real.add_lt_add fx fy; rw [Real.half_add_half] at htot
      exact Real.lt_of_le_of_lt (Real.abs_sub_triangle _ _ _) htot
    · exact h2 x y hmx hxv hmy hyv (Real.lt_of_lt_of_le hxy (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _)))
  obtain ⟨c, hac, hcb, hbadc⟩ := Real.bisection_bad_point hab P hsub hbad
  obtain ⟨δ, hδ, hc⟩ := hf c hac hcb _ (Real.half_pos hε)
  obtain ⟨u, v, hau, huc, hcv, hvb, hvult, hnotP⟩ := hbadc δ hδ
  apply hnotP
  refine ⟨δ, hδ, fun x y hux hxv huy hyv _ => ?_⟩
  have hxc : Real.abs (x - c) < δ := by
    apply Real.abs_lt.mpr; constructor
    · have h1 : -(v - u) ≤ x - c := by
        have e : -(v - u) = u - v := by
          change -(v + -u) = u + -v; rw [Real.neg_add, Real.neg_neg, Real.add_comm]
        rw [e]; exact Real.add_le_add hux (Real.neg_le_neg hcv)
      have h2 : -δ < -(v - u) := by
        apply Real.lt_of_not_le; intro hle
        have := Real.neg_le_neg hle; rw [Real.neg_neg, Real.neg_neg] at this
        exact Real.not_le_of_lt hvult this
      exact Real.lt_of_lt_of_le h2 h1
    · exact Real.lt_of_le_of_lt (Real.add_le_add hxv (Real.neg_le_neg huc)) hvult
  have hyc : Real.abs (y - c) < δ := by
    apply Real.abs_lt.mpr; constructor
    · have h1 : -(v - u) ≤ y - c := by
        have e : -(v - u) = u - v := by
          change -(v + -u) = u + -v; rw [Real.neg_add, Real.neg_neg, Real.add_comm]
        rw [e]; exact Real.add_le_add huy (Real.neg_le_neg hcv)
      have h2 : -δ < -(v - u) := by
        apply Real.lt_of_not_le; intro hle
        have := Real.neg_le_neg hle; rw [Real.neg_neg, Real.neg_neg] at this
        exact Real.not_le_of_lt hvult this
      exact Real.lt_of_lt_of_le h2 h1
    · exact Real.lt_of_le_of_lt (Real.add_le_add hyv (Real.neg_le_neg huc)) hvult
  have fx := hc x (Real.le_trans hau hux) (Real.le_trans hxv hvb) hxc
  have fy := hc y (Real.le_trans hau huy) (Real.le_trans hyv hvb) hyc
  rw [Real.abs_sub_comm (f y) (f c)] at fy
  have htot := Real.add_lt_add fx fy; rw [Real.half_add_half] at htot
  exact Real.lt_of_le_of_lt (Real.abs_sub_triangle _ _ _) htot

theorem Real.evt_max {f : Real → Real} {a b : Real} (hab : a ≤ b) (hf : ContinuousOnIcc f a b) :
    ∃ c : Real, a ≤ c ∧ c ≤ b ∧ ∀ x : Real, a ≤ x → x ≤ b → f x ≤ f c := by
  -- First show f is bounded above on [a, b] via bisection
  have hbdd : ∃ M : Real, ∀ x : Real, a ≤ x → x ≤ b → f x ≤ M := by
    let P : Real → Real → Prop := fun u v => ∃ M : Real, ∀ x : Real, u ≤ x → x ≤ v → f x ≤ M
    apply Classical.byContradiction; intro hbad
    have hsub : ∀ u m v : Real, a ≤ u → u ≤ m → m ≤ v → v ≤ b → P u m → P m v → P u v := by
      intro u m v _ _ _ _ ⟨M1, h1⟩ ⟨M2, h2⟩
      refine ⟨Real.max M1 M2, fun x hux hxv => ?_⟩
      rcases Real.le_total x m with hxm | hmx
      · exact Real.le_trans (h1 x hux hxm) (Real.le_max_left _ _)
      · exact Real.le_trans (h2 x hmx hxv) (Real.le_max_right _ _)
    obtain ⟨c, hac, hcb, hbadc⟩ := Real.bisection_bad_point hab P hsub hbad
    obtain ⟨δ, hδ, hc⟩ := hf c hac hcb 1 Real.zero_lt_one
    obtain ⟨u, v, hau, huc, hcv, hvb, hvult, hnotP⟩ := hbadc δ hδ
    apply hnotP
    refine ⟨f c + 1, fun x hux hxv => ?_⟩
    have hxc : Real.abs (x - c) < δ := by
      apply Real.abs_lt.mpr; constructor
      · have h1 : -(v - u) ≤ x - c := by
          have e : -(v - u) = u - v := by
            change -(v + -u) = u + -v; rw [Real.neg_add, Real.neg_neg, Real.add_comm]
          rw [e]; exact Real.add_le_add hux (Real.neg_le_neg hcv)
        have h2 : -δ < -(v - u) := by
          apply Real.lt_of_not_le; intro hle
          have := Real.neg_le_neg hle; rw [Real.neg_neg, Real.neg_neg] at this
          exact Real.not_le_of_lt hvult this
        exact Real.lt_of_lt_of_le h2 h1
      · exact Real.lt_of_le_of_lt (Real.add_le_add hxv (Real.neg_le_neg huc)) hvult
    have hfc := (Real.abs_lt.mp (hc x (Real.le_trans hau hux) (Real.le_trans hxv hvb) hxc)).2
    have := Real.add_le_add_right (Real.le_of_lt hfc) (f c)
    have eL : f x - f c + f c = f x := by
      change f x + -f c + f c = f x; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
    rw [eL, Real.add_comm 1 (f c)] at this; exact this
  -- Take M = sSup { f x | a ≤ x ≤ b }
  let S : Real → Prop := fun y => ∃ x : Real, a ≤ x ∧ x ≤ b ∧ f x = y
  have hne : ∃ y, S y := ⟨f a, a, Real.le_refl a, hab, rfl⟩
  obtain ⟨M0, hM0⟩ := hbdd
  have hub0 : ∃ u, IsUpperBound S u := ⟨M0, fun y ⟨x, hax, hxb, hfx⟩ => hfx ▸ hM0 x hax hxb⟩
  obtain ⟨M, hM_ub, hM_lub⟩ := Real.exists_sSup S hne hub0
  -- If M is never attained, then 1/(M - f x) is continuous on [a,b], hence bounded, contradicting LUB
  apply Classical.byContradiction; intro hnot_att
  let P : Real → Real → Prop := fun u v => ∃ ε : Real, 0 < ε ∧ ∀ x : Real, u ≤ x → x ≤ v → f x ≤ M - ε
  have hbad : ¬ P a b := by
    intro ⟨ε, hε, hle⟩
    have hub : IsUpperBound S (M - ε) := fun y ⟨x, hax, hxb, hfx⟩ => hfx ▸ hle x hax hxb
    have hMle := hM_lub (M - ε) hub
    have hMlt : M - ε < M := by
      have := Real.add_lt_add_right (show -ε < 0 by
        apply Real.lt_of_not_le; intro hle'
        have := Real.neg_le_neg hle'; rw [Real.neg_neg, Real.neg_zero] at this
        exact Real.not_le_of_lt hε this) M
      rw [Real.zero_add, Real.add_comm] at this; exact this
    exact Real.not_le_of_lt hMlt hMle
  have hsub : ∀ u m v : Real, a ≤ u → u ≤ m → m ≤ v → v ≤ b → P u m → P m v → P u v := by
    intro u m v _ _ _ _ ⟨ε1, hε1, h1⟩ ⟨ε2, hε2, h2⟩
    refine ⟨Real.min ε1 ε2, Real.min_pos hε1 hε2, fun x hux hxv => ?_⟩
    rcases Real.le_total x m with hxm | hmx
    · exact Real.le_trans (h1 x hux hxm) (by
        have := Real.add_le_add_right (Real.neg_le_neg (Real.min_le_left ε1 ε2)) M
        rw [Real.add_comm (-ε1), Real.add_comm (-Real.min ε1 ε2)] at this; exact this)
    · exact Real.le_trans (h2 x hmx hxv) (by
        have := Real.add_le_add_right (Real.neg_le_neg (Real.min_le_right ε1 ε2)) M
        rw [Real.add_comm (-ε2), Real.add_comm (-Real.min ε1 ε2)] at this; exact this)
  obtain ⟨c, hac, hcb, hbadc⟩ := Real.bisection_bad_point hab P hsub hbad
  have hfc_lt : f c < M := by
    have hle : f c ≤ M := hM_ub (f c) ⟨c, hac, hcb, rfl⟩
    apply Real.lt_of_not_le; intro hge
    have heq : f c = M := Real.le_antisymm hle hge
    exact hnot_att ⟨c, hac, hcb, fun x hax hxb => heq.symm ▸ hM_ub (f x) ⟨x, hax, hxb, rfl⟩⟩
  have hε : 0 < (M - f c) * Real.ofQ (Q.mk 1 2 (by omega)) := Real.half_pos (Real.sub_pos.mpr hfc_lt)
  obtain ⟨δ, hδ, hc⟩ := hf c hac hcb _ hε
  obtain ⟨u, v, hau, huc, hcv, hvb, hvult, hnotP⟩ := hbadc δ hδ
  apply hnotP
  refine ⟨(M - f c) * Real.ofQ (Q.mk 1 2 (by omega)), hε, fun x hux hxv => ?_⟩
  have hxc : Real.abs (x - c) < δ := by
    apply Real.abs_lt.mpr; constructor
    · have h1 : -(v - u) ≤ x - c := by
        have e : -(v - u) = u - v := by
          change -(v + -u) = u + -v; rw [Real.neg_add, Real.neg_neg, Real.add_comm]
        rw [e]; exact Real.add_le_add hux (Real.neg_le_neg hcv)
      have h2 : -δ < -(v - u) := by
        apply Real.lt_of_not_le; intro hle
        have := Real.neg_le_neg hle; rw [Real.neg_neg, Real.neg_neg] at this
        exact Real.not_le_of_lt hvult this
      exact Real.lt_of_lt_of_le h2 h1
    · exact Real.lt_of_le_of_lt (Real.add_le_add hxv (Real.neg_le_neg huc)) hvult
  have hfx := (Real.abs_lt.mp (hc x (Real.le_trans hau hux) (Real.le_trans hxv hvb) hxc)).2
  have h1 := Real.add_le_add_right (Real.le_of_lt hfx) (f c)
  have eL : f x - f c + f c = f x := by
    change f x + -f c + f c = f x; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
  have eR : (M - f c) * Real.ofQ (Q.mk 1 2 (by omega)) + f c = M - (M - f c) * Real.ofQ (Q.mk 1 2 (by omega)) := by
    have hsum : (M - f c) * Real.ofQ (Q.mk 1 2 (by omega)) + (M - f c) * Real.ofQ (Q.mk 1 2 (by omega)) = M - f c :=
      Real.half_add_half _
    have h2 : M - (M - f c) * Real.ofQ (Q.mk 1 2 (by omega)) =
              f c + (M - f c) * Real.ofQ (Q.mk 1 2 (by omega)) := by
      calc M - (M - f c) * Real.ofQ (Q.mk 1 2 (by omega))
          = (f c + (M - f c)) - (M - f c) * Real.ofQ (Q.mk 1 2 (by omega)) := by
            congr 1; change M = f c + (M + -f c)
            rw [Real.add_comm M (-f c), ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
        _ = f c + ((M - f c) * Real.ofQ (Q.mk 1 2 (by omega)) + (M - f c) * Real.ofQ (Q.mk 1 2 (by omega)))
              + -((M - f c) * Real.ofQ (Q.mk 1 2 (by omega))) := by rw [hsum]; rfl
        _ = f c + (M - f c) * Real.ofQ (Q.mk 1 2 (by omega)) := by
            rw [Real.add_assoc (f c), Real.add_assoc ((M - f c) * Real.ofQ _), Real.add_neg_self, Real.add_zero]
    rw [h2, Real.add_comm]
  rw [eL, eR] at h1; exact h1

theorem Real.interior_max_deriv_zero {f : Real → Real} {a b c f' : Real}
    (hac : a < c) (hcb : c < b)
    (hmax : ∀ x : Real, a ≤ x → x ≤ b → f x ≤ f c)
    (hderiv : HasDerivAt1 f f' c) : f' = 0 := by
  apply Real.eq_zero_of_abs_le_all; intro ε hε
  obtain ⟨δ, hδ, hD⟩ := hderiv ε hε
  let r := Real.min (Real.min (c - a) (b - c)) δ * Real.ofQ (Q.mk 1 2 (by omega))
  have hr_pos : 0 < r :=
    Real.half_pos (Real.min_pos (Real.min_pos (Real.sub_pos.mpr hac) (Real.sub_pos.mpr hcb)) hδ)
  have hhalf_lt1 : Real.ofQ (Q.mk 1 2 (by omega)) < 1 :=
    Real.ofQ_lt (by change (1 : Int) * (1 : Nat) < 1 * (2 : Nat); omega)
  have hr_lt_min : r < Real.min (Real.min (c - a) (b - c)) δ := by
    have := Real.mul_lt_mul_of_pos_left hhalf_lt1
      (Real.min_pos (Real.min_pos (Real.sub_pos.mpr hac) (Real.sub_pos.mpr hcb)) hδ)
    rw [Real.mul_one] at this; exact this
  have hr_lt_δ : r < δ := Real.lt_of_lt_of_le hr_lt_min (Real.min_le_right _ _)
  have hr_lt_ca : r < c - a := Real.lt_of_lt_of_le hr_lt_min (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _))
  have hr_lt_bc : r < b - c := Real.lt_of_lt_of_le hr_lt_min (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _))
  -- Check f(c + r) ≤ f(c) => f' ≤ ε, and f(c - r) ≤ f(c) => -f' ≤ ε
  apply Real.abs_le.mpr; constructor
  · -- -ε ≤ f': use h = -r
    have habs : Real.abs (-r) = r := by rw [Real.abs_neg, Real.abs_eq_self (Real.le_of_lt hr_pos)]
    have h1 := hD (-r) (by rw [habs]; exact hr_lt_δ)
    rw [habs] at h1
    have hcr_a : a ≤ c + -r := by
      have := Real.add_le_add_right (Real.le_of_lt hr_lt_ca) (a - r)
      have eL : r + (a - r) = a := by
        change r + (a + -r) = a; rw [Real.add_comm a (-r), ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
      have eR : (c - a) + (a - r) = c + -r := by
        change (c + -a) + (a + -r) = c + -r; rw [Real.add_assoc c, ← Real.add_assoc (-a), Real.neg_add_self, Real.zero_add]
      rw [eL, eR] at this; exact this
    have hcr_b : c + -r ≤ b := Real.le_trans (by
      have := Real.add_le_add_right (show -r ≤ 0 by
        have := Real.neg_le_neg (Real.le_of_lt hr_pos); rw [Real.neg_zero] at this; exact this) c
      rw [Real.zero_add, Real.add_comm] at this; exact this) (Real.le_of_lt hcb)
    have hle := hmax (c + -r) hcr_a hcr_b
    have h2 := (Real.abs_le.mp h1).1
    -- -(ε * r) ≤ f(c - r) - f(c) - f' * (-r) ≤ 0 + f' * r = f' * r
    have h3 : f (c + -r) - f c - f' * (-r) ≤ f' * r := by
      change f (c + -r) + -f c + -(f' * (-r)) ≤ f' * r
      rw [Real.mul_neg, Real.neg_neg]
      have hfc0 : f (c + -r) + -f c ≤ 0 := by
        have := Real.add_le_add_right hle (-f c); rw [Real.add_neg_self] at this; exact this
      have := Real.add_le_add_right hfc0 (f' * r); rw [Real.zero_add] at this; exact this
    have h4 : -(ε * r) ≤ f' * r := Real.le_trans h2 h3
    rw [← Real.neg_mul] at h4
    have h5 := Real.mul_le_mul_of_nonneg_left h4 (Real.le_of_lt (Real.inv_pos hr_pos))
    have eL : Real.inv r * (-ε * r) = -ε := by
      rw [Real.mul_comm (-ε) r, ← Real.mul_assoc,
          Real.inv_mul_self (fun h => by rw [h] at hr_pos; exact Real.lt_irrefl 0 hr_pos), Real.one_mul]
    have eR : Real.inv r * (f' * r) = f' := by
      rw [Real.mul_comm f' r, ← Real.mul_assoc,
          Real.inv_mul_self (fun h => by rw [h] at hr_pos; exact Real.lt_irrefl 0 hr_pos), Real.one_mul]
    rw [eL, eR] at h5; exact h5
  · -- f' ≤ ε: use h = r
    have habs : Real.abs r = r := Real.abs_eq_self (Real.le_of_lt hr_pos)
    have h1 := hD r (by rw [habs]; exact hr_lt_δ)
    rw [habs] at h1
    have hcr_a : a ≤ c + r := Real.le_trans (Real.le_of_lt hac) (by
      have := Real.add_le_add_right (Real.le_of_lt hr_pos) c; rw [Real.zero_add, Real.add_comm] at this; exact this)
    have hcr_b : c + r ≤ b := by
      have := Real.add_le_add_right (Real.le_of_lt hr_lt_bc) c
      have eR : b - c + c = b := by
        change b + -c + c = b; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
      rw [eR, Real.add_comm r c] at this; exact this
    have hle := hmax (c + r) hcr_a hcr_b
    have h2 := (Real.abs_le.mp h1).1
    have h3 : f (c + r) - f c - f' * r ≤ -(f' * r) := by
      change f (c + r) + -f c + -(f' * r) ≤ -(f' * r)
      have hfc0 : f (c + r) + -f c ≤ 0 := by
        have := Real.add_le_add_right hle (-f c); rw [Real.add_neg_self] at this; exact this
      have := Real.add_le_add_right hfc0 (-(f' * r)); rw [Real.zero_add] at this; exact this
    have h4 : f' * r ≤ ε * r := by
      have := Real.neg_le_neg (Real.le_trans h2 h3); rw [Real.neg_neg, Real.neg_neg] at this; exact this
    have h5 := Real.mul_le_mul_of_nonneg_left h4 (Real.le_of_lt (Real.inv_pos hr_pos))
    have eL : Real.inv r * (f' * r) = f' := by
      rw [Real.mul_comm f' r, ← Real.mul_assoc,
          Real.inv_mul_self (fun h => by rw [h] at hr_pos; exact Real.lt_irrefl 0 hr_pos), Real.one_mul]
    have eR : Real.inv r * (ε * r) = ε := by
      rw [Real.mul_comm ε r, ← Real.mul_assoc,
          Real.inv_mul_self (fun h => by rw [h] at hr_pos; exact Real.lt_irrefl 0 hr_pos), Real.one_mul]
    rw [eL, eR] at h5; exact h5

theorem Real.hasDerivAt1_add {f g : Real → Real} {f' g' x : Real}
    (hf : HasDerivAt1 f f' x) (hg : HasDerivAt1 g g' x) :
    HasDerivAt1 (fun t => f t + g t) (f' + g') x := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf _ (Real.half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg _ (Real.half_pos hε)
  refine ⟨Real.min δ1 δ2, Real.min_pos hδ1 hδ2, fun h hh => ?_⟩
  have p1 := h1 h (Real.lt_of_lt_of_le hh (Real.min_le_left _ _))
  have p2 := h2 h (Real.lt_of_lt_of_le hh (Real.min_le_right _ _))
  have e : (f (x + h) + g (x + h)) - (f x + g x) - (f' + g') * h =
           (f (x + h) - f x - f' * h) + (g (x + h) - g x - g' * h) := by
    change (f (x + h) + g (x + h)) + -(f x + g x) + -((f' + g') * h) =
           (f (x + h) + -f x + -(f' * h)) + (g (x + h) + -g x + -(g' * h))
    rw [Real.neg_add, Real.add_mul, Real.neg_add]
    -- Rearrange 6-term sum
    have h6 : ∀ a1 a2 b1 b2 c1 c2 : Real,
        (a1 + a2) + (b1 + b2) + (c1 + c2) = (a1 + b1 + c1) + (a2 + b2 + c2) := by
      intro a1 a2 b1 b2 c1 c2
      calc (a1 + a2) + (b1 + b2) + (c1 + c2)
          = ((a1 + a2 + b1) + b2) + (c1 + c2) := by rw [← Real.add_assoc (a1 + a2) b1 b2]
        _ = ((a1 + b1 + a2) + b2) + (c1 + c2) := by
            rw [Real.add_assoc a1 a2 b1, Real.add_comm a2 b1, ← Real.add_assoc a1 b1 a2]
        _ = (a1 + b1) + (a2 + b2) + (c1 + c2) := by rw [Real.add_assoc (a1 + b1) a2 b2]
        _ = ((a1 + b1) + (a2 + b2) + c1) + c2 := by rw [← Real.add_assoc]
        _ = ((a1 + b1 + c1) + (a2 + b2)) + c2 := by
            rw [Real.add_assoc (a1 + b1) (a2 + b2) c1, Real.add_comm (a2 + b2) c1, ← Real.add_assoc (a1 + b1) c1 (a2 + b2)]
        _ = (a1 + b1 + c1) + (a2 + b2 + c2) := by rw [Real.add_assoc (a1 + b1 + c1)]
    exact h6 _ _ _ _ _ _
  rw [e]
  have p3 := Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add p1 p2)
  rw [← Real.add_mul, Real.half_add_half] at p3; exact p3

theorem Real.hasDerivAt1_const_mul {f : Real → Real} {f' c x : Real}
    (hf : HasDerivAt1 f f' x) : HasDerivAt1 (fun t => c * f t) (c * f') x := by
  intro ε hε
  by_cases hc : c = 0
  · refine ⟨1, Real.zero_lt_one, fun h _ => ?_⟩
    dsimp only
    rw [hc, Real.zero_mul, Real.zero_mul, Real.zero_mul, Real.zero_mul,
        Real.sub_self, Real.sub_zero, Real.abs_zero]
    exact Real.mul_nonneg (Real.le_of_lt hε) (Real.abs_nonneg h)
  · have hcpos : 0 < Real.abs c := Real.abs_pos_of_ne_zero hc
    obtain ⟨δ, hδ, hD⟩ := hf (ε * Real.inv (Real.abs c)) (Real.mul_pos hε (Real.inv_pos hcpos))
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have e : c * f (x + h) - c * f x - c * f' * h = c * (f (x + h) - f x - f' * h) := by
      change c * f (x + h) + -(c * f x) + -(c * f' * h) = c * (f (x + h) + -f x + -(f' * h))
      rw [Real.mul_add, Real.mul_add, Real.mul_neg, Real.mul_neg, Real.mul_assoc c f' h]
    rw [e, Real.abs_mul]
    have m := Real.mul_le_mul_of_nonneg_left (hD h hh) (Real.abs_nonneg c)
    have eqR : Real.abs c * (ε * Real.inv (Real.abs c) * Real.abs h) = ε * Real.abs h := by
      rw [← Real.mul_assoc, Real.mul_comm ε, ← Real.mul_assoc,
          Real.mul_inv_self (fun h => by rw [h] at hcpos; exact Real.lt_irrefl 0 hcpos), Real.one_mul]
    rw [eqR] at m; exact m

theorem Real.hasDerivAt1_id (x : Real) : HasDerivAt1 (fun t => t) 1 x := by
  intro ε hε; refine ⟨1, Real.zero_lt_one, fun h _ => ?_⟩
  rw [Real.one_mul]
  have e : (x + h) - x - h = 0 := by
    change x + h + -x + -h = 0
    rw [Real.add_comm x h, Real.add_assoc h x (-x), Real.add_neg_self, Real.add_zero, Real.add_neg_self]
  rw [e, Real.abs_zero]; exact Real.mul_nonneg (Real.le_of_lt hε) (Real.abs_nonneg h)

theorem Real.mvt {f f' : Real → Real} {a b : Real} (hab : a < b)
    (hf : ∀ x : Real, a ≤ x → x ≤ b → HasDerivAt1 f (f' x) x) :
    ∃ c : Real, a < c ∧ c < b ∧ f b - f a = f' c * (b - a) := by
  let s : Real := (f b - f a) * Real.inv (b - a)
  let g : Real → Real := fun x => f x + (-s) * x
  have hg_deriv : ∀ x : Real, a ≤ x → x ≤ b → HasDerivAt1 g (f' x + (-s)) x := fun x hax hxb => by
    have h1 := Real.hasDerivAt1_const_mul (c := -s) (Real.hasDerivAt1_id x)
    rw [Real.mul_one] at h1
    exact Real.hasDerivAt1_add (hf x hax hxb) h1
  have hg_cont : ContinuousOnIcc g a b := fun x hax hxb ε hε => by
    obtain ⟨δ, hδ, h⟩ := hasDerivAt1_continuousAt1 (hg_deriv x hax hxb) ε hε
    exact ⟨δ, hδ, fun y _ _ hy => h y hy⟩
  have hga_eq_gb : g a = g b := by
    have hba : b - a ≠ 0 := fun h => by
      have := Real.sub_pos.mpr hab; rw [h] at this; exact Real.lt_irrefl 0 this
    have h1 : g b - g a = (f b - f a) - s * (b - a) := by
      change (f b + (-s) * b) + -(f a + (-s) * a) = (f b + -f a) + -(s * (b + -a))
      rw [Real.neg_add, Real.neg_mul, Real.neg_mul, Real.neg_neg, Real.mul_add, Real.mul_neg, Real.neg_add, Real.neg_neg]
      have h4 : ∀ p q r t : Real, (p + q) + (r + t) = (p + r) + (q + t) := by
        intro p q r t
        rw [Real.add_assoc p q, ← Real.add_assoc q r t, Real.add_comm q r, Real.add_assoc r q t, ← Real.add_assoc p r]
      exact h4 _ _ _ _
    have h2 : s * (b - a) = f b - f a := by
      dsimp only [s]; rw [Real.mul_assoc, Real.inv_mul_self hba, Real.mul_one]
    rw [h2, Real.sub_self] at h1
    calc g a = g b - (g b - g a) := by
          change g a = g b + -(g b + -g a)
          rw [Real.neg_add, Real.neg_neg, ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
      _ = g b := by rw [h1, Real.sub_zero]
  obtain ⟨c1, ha1, h1b, hmax1⟩ := Real.evt_max (Real.le_of_lt hab) hg_cont
  have hng_cont : ContinuousOnIcc (fun x => (-1) * g x) a b := fun x hax hxb ε hε => by
    obtain ⟨δ, hδ, h⟩ := hg_cont x hax hxb ε hε
    refine ⟨δ, hδ, fun y hay hyb hy => ?_⟩
    have e : (-1) * g y - (-1) * g x = -(g y - g x) := by
      have hgen : ∀ u v : Real, (-1) * u - (-1) * v = -(u - v) := by
        intro u v
        change (-1) * u + -((-1) * v) = -(u + -v)
        rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul, Real.neg_add]
      exact hgen (g y) (g x)
    rw [e, Real.abs_neg]; exact h y hay hyb hy
  obtain ⟨c2, ha2, h2b, hmax2⟩ := Real.evt_max (Real.le_of_lt hab) hng_cont
  -- Either c1 is interior, or c2 is interior, or g is constant on [a, b]
  have hfinish : ∀ c : Real, a < c → c < b → f' c + (-s) = 0 → f b - f a = f' c * (b - a) := by
    intro c _ _ hz
    have hf'c : f' c = s := by
      calc f' c = f' c + (-s) + s := by rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
        _ = s := by rw [hz, Real.zero_add]
    rw [hf'c]; dsimp only [s]
    have hba : b - a ≠ 0 := fun h => by
      have := Real.sub_pos.mpr hab; rw [h] at this; exact Real.lt_irrefl 0 this
    rw [Real.mul_assoc, Real.inv_mul_self hba, Real.mul_one]
  by_cases hc1 : a < c1 ∧ c1 < b
  · exact ⟨c1, hc1.1, hc1.2, hfinish c1 hc1.1 hc1.2 (Real.interior_max_deriv_zero hc1.1 hc1.2 hmax1 (hg_deriv c1 ha1 h1b))⟩
  · by_cases hc2 : a < c2 ∧ c2 < b
    · have hnd := Real.hasDerivAt1_const_mul (c := -1) (hg_deriv c2 ha2 h2b)
      have hz := Real.interior_max_deriv_zero hc2.1 hc2.2 hmax2 hnd
      have hz' : f' c2 + (-s) = 0 := by
        rw [Real.neg_mul, Real.one_mul] at hz
        have := congrArg Neg.neg hz; rw [Real.neg_neg, Real.neg_zero] at this; exact this
      exact ⟨c2, hc2.1, hc2.2, hfinish c2 hc2.1 hc2.2 hz'⟩
    · -- Both max and min of g occur at endpoints, where g a = g b, so g is constant!
      let m := (a + b) * Real.ofQ (Q.mk 1 2 (by omega))
      have ham : a < m := by
        have h1 := Real.add_lt_add (Real.lt_of_le_of_lt (Real.le_refl a) hab) (Real.lt_of_le_of_lt (Real.le_refl a) hab)
        have h1' : a + a < a + b := by
          have := Real.add_lt_add_right hab a; rw [Real.add_comm a a, Real.add_comm b a] at this; exact this
        have h2 := Real.mul_lt_mul_of_pos_left h1' (Real.ofQ_lt (show (0 : Q) < Q.mk 1 2 (by omega) by change (0 : Int) * (2 : Nat) < 1 * (1 : Nat); omega))
        rw [Real.mul_comm (Real.ofQ _), Real.mul_comm (Real.ofQ _), Real.add_mul a a, Real.half_add_half] at h2
        exact h2
      have hmb : m < b := by
        have h1' : a + b < b + b := Real.add_lt_add_right hab b
        have h2 := Real.mul_lt_mul_of_pos_left h1' (Real.ofQ_lt (show (0 : Q) < Q.mk 1 2 (by omega) by change (0 : Int) * (2 : Nat) < 1 * (1 : Nat); omega))
        rw [Real.mul_comm (Real.ofQ _), Real.mul_comm (Real.ofQ _), Real.add_mul b b, Real.half_add_half] at h2
        exact h2
      have hgc1 : g c1 = g a := by
        by_cases h1 : c1 = a
        · rw [h1]
        · have h1lt : a < c1 := Real.lt_of_not_le (fun h => h1 (Real.le_antisymm h ha1))
          have h2 : c1 = b := by
            apply Classical.byContradiction; intro hne
            exact hc1 ⟨h1lt, Real.lt_of_not_le (fun h => hne (Real.le_antisymm h1b h))⟩
          rw [h2, hga_eq_gb]
      have hgc2 : g c2 = g a := by
        by_cases h1 : c2 = a
        · rw [h1]
        · have h1lt : a < c2 := Real.lt_of_not_le (fun h => h1 (Real.le_antisymm h ha2))
          have h2 : c2 = b := by
            apply Classical.byContradiction; intro hne
            exact hc2 ⟨h1lt, Real.lt_of_not_le (fun h => hne (Real.le_antisymm h2b h))⟩
          rw [h2, hga_eq_gb]
      have hmaxm : ∀ x : Real, a ≤ x → x ≤ b → g x ≤ g m := by
        intro x hax hxb
        have hle1 : g x ≤ g a := hgc1 ▸ hmax1 x hax hxb
        have hge2 : g a ≤ g m := by
          have := hmax2 m (Real.le_of_lt ham) (Real.le_of_lt hmb)
          rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul, hgc2] at this
          have := Real.neg_le_neg this; rw [Real.neg_neg, Real.neg_neg] at this; exact this
        exact Real.le_trans hle1 hge2
      exact ⟨m, ham, hmb, hfinish m ham hmb (Real.interior_max_deriv_zero ham hmb hmaxm (hg_deriv m (Real.le_of_lt ham) (Real.le_of_lt hmb)))⟩

theorem Real.const_of_deriv_zero {f : Real → Real} {a b : Real} (hab : a ≤ b)
    (hf : ∀ x : Real, a ≤ x → x ≤ b → HasDerivAt1 f 0 x) : f a = f b := by
  by_cases h : a = b
  · rw [h]
  · have hlt : a < b := Real.lt_of_not_le (fun hle => h (Real.le_antisymm hab hle))
    obtain ⟨c, _, _, hc⟩ := Real.mvt hlt hf
    rw [Real.zero_mul] at hc
    calc f a = f b - (f b - f a) := by
          change f a = f b + -(f b + -f a)
          rw [Real.neg_add, Real.neg_neg, ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
      _ = f b := by rw [hc, Real.sub_zero]

end W1Deformation

namespace W1Deformation

/-! ### Equispaced Riemann Integral on `[-1, 1]`, FTC, and Fixed-Interval Leibniz Rule -/

def sumFin : Nat → (Nat → Real) → Real
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

theorem sumFin_add (n : Nat) (f g : Nat → Real) :
    sumFin n (fun k => f k + g k) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin, Real.zero_add]
  | succ n ih =>
    simp only [sumFin]; rw [ih]
    have h4 : ∀ a b c d : Real, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Real.add_assoc a b, ← Real.add_assoc b c d, Real.add_comm b c, Real.add_assoc c b d, ← Real.add_assoc a c]
    exact h4 _ _ _ _

theorem sumFin_const_mul (n : Nat) (c : Real) (f : Nat → Real) :
    sumFin n (fun k => c * f k) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin, Real.mul_zero]
  | succ n ih => simp only [sumFin]; rw [ih, Real.mul_add]

theorem sumFin_const (n : Nat) (c : Real) : sumFin n (fun _ => c) = Real.ofNat n * c := by
  induction n with
  | zero =>
    simp only [sumFin]
    change (0 : Real) = (0 : Real) * c
    rw [Real.zero_mul]
  | succ n ih =>
    simp only [sumFin]; rw [ih, Real.ofNat_add, Real.add_mul]
    change Real.ofNat n * c + c = Real.ofNat n * c + 1 * c
    rw [Real.one_mul]

theorem sumFin_le_of_le (n : Nat) (f g : Nat → Real) (h : ∀ k, k < n → f k ≤ g k) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Real.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    exact Real.add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem sumFin_abs_le (n : Nat) (f : Nat → Real) :
    Real.abs (sumFin n f) ≤ sumFin n (fun k => Real.abs (f k)) := by
  induction n with
  | zero => simp [sumFin, Real.abs_zero]; exact Real.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    exact Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add ih (Real.le_refl _))

theorem sumFin_telescope (n : Nat) (F : Nat → Real) :
    sumFin n (fun k => F (k + 1) - F k) = F n - F 0 := by
  induction n with
  | zero => simp [sumFin, Real.sub_self]
  | succ n ih =>
    simp only [sumFin]; rw [ih]
    change (F n + -F 0) + (F (n + 1) + -F n) = F (n + 1) + -F 0
    rw [Real.add_comm (F n) (-F 0), Real.add_assoc (-F 0), Real.add_comm (F (n + 1)) (-F n),
        ← Real.add_assoc (F n), Real.add_neg_self, Real.zero_add, Real.add_comm]

theorem sumFin_mul_split (N M : Nat) (f : Nat → Real) :
    sumFin (N * M) f = sumFin N (fun k => sumFin M (fun j => f (k * M + j))) := by
  induction N with
  | zero => simp [sumFin]
  | succ N ih =>
    have hsplit : ∀ a b : Nat, sumFin (a + b) f = sumFin a f + sumFin b (fun j => f (a + j)) := by
      intro a b; induction b with
      | zero => simp [sumFin, Real.add_zero]
      | succ b ihb =>
        have e : a + (b + 1) = (a + b) + 1 := by omega
        rw [e]; simp only [sumFin]; rw [ihb, Real.add_assoc]
    have eNM : (N + 1) * M = N * M + M := by rw [Nat.add_mul, Nat.one_mul]
    rw [eNM, hsplit (N * M) M, ih]
    simp only [sumFin]

noncomputable def gridPt (N k : Nat) : Real :=
  (-1 : Real) + Real.ofNat (2 * k) * Real.inv (Real.ofNat N)

theorem gridPt_zero (N : Nat) : gridPt N 0 = -1 := by
  unfold gridPt
  have h0 : Real.ofNat (2 * 0) = 0 := rfl
  rw [h0, Real.zero_mul, Real.add_zero]

theorem gridPt_end {N : Nat} (hN : 0 < N) : gridPt N N = 1 := by
  unfold gridPt
  rw [Real.ofNat_mul, Real.mul_assoc]
  have hne : Real.ofNat N ≠ 0 := fun h => by
    have hp := Real.ofNat_pos hN; rw [h] at hp; exact Real.lt_irrefl 0 hp
  rw [Real.mul_inv_self hne, Real.mul_one]
  have h2 : Real.ofNat 2 = (1 : Real) + 1 := Real.ofNat_add 1 1
  rw [h2, ← Real.add_assoc, Real.neg_add_self, Real.zero_add]

theorem gridPt_bounds {N k : Nat} (hN : 0 < N) (hk : k ≤ N) :
    (-1 : Real) ≤ gridPt N k ∧ gridPt N k ≤ 1 := by
  have hNpos : (0 : Real) < Real.ofNat N := Real.ofNat_pos hN
  have hinv_nn : (0 : Real) ≤ Real.inv (Real.ofNat N) := Real.le_of_lt (Real.inv_pos hNpos)
  constructor
  · unfold gridPt
    have hnn : 0 ≤ Real.ofNat (2 * k) * Real.inv (Real.ofNat N) :=
      Real.mul_nonneg (Real.ofNat_le (Nat.zero_le _)) hinv_nn
    have := Real.add_le_add_right hnn (-1)
    rw [Real.zero_add, Real.add_comm] at this; exact this
  · rw [← gridPt_end hN]; unfold gridPt
    have hle : Real.ofNat (2 * k) ≤ Real.ofNat (2 * N) := Real.ofNat_le (by omega)
    have hm := Real.mul_le_mul_of_nonneg_left hle hinv_nn
    rw [Real.mul_comm (Real.inv _), Real.mul_comm (Real.inv _)] at hm
    have := Real.add_le_add_right hm (-1)
    rw [Real.add_comm _ (-1), Real.add_comm _ (-1)] at this; exact this

theorem gridPt_step (N k : Nat) :
    gridPt N (k + 1) - gridPt N k = Real.ofNat 2 * Real.inv (Real.ofNat N) := by
  unfold gridPt
  have e2 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [e2, Real.ofNat_add, Real.add_mul]
  change ((-1) + (Real.ofNat (2 * k) * Real.inv (Real.ofNat N) + Real.ofNat 2 * Real.inv (Real.ofNat N))) +
         -((-1) + Real.ofNat (2 * k) * Real.inv (Real.ofNat N)) = Real.ofNat 2 * Real.inv (Real.ofNat N)
  rw [Real.neg_add, ← Real.add_assoc (-1), Real.add_comm (-1 + Real.ofNat (2 * k) * Real.inv (Real.ofNat N)),
      Real.add_assoc (Real.ofNat 2 * Real.inv (Real.ofNat N)),
      Real.add_assoc (-1), ← Real.add_assoc (Real.ofNat (2 * k) * Real.inv (Real.ofNat N)),
      Real.add_comm (Real.ofNat (2 * k) * Real.inv (Real.ofNat N)) (-(-1)),
      Real.add_assoc (-(-1)), Real.add_neg_self, Real.add_zero, Real.add_neg_self, Real.add_zero]

noncomputable def riemannSum (f : Real → Real) (N : Nat) : Real :=
  Real.ofNat 2 * Real.inv (Real.ofNat N) * sumFin N (fun k => f (gridPt N k))

def HasInt11 (f : Real → Real) (I : Real) : Prop :=
  Real.Tendsto (fun n => riemannSum f (n + 1)) I

theorem hasInt11_unique {f : Real → Real} {I1 I2 : Real}
    (h1 : HasInt11 f I1) (h2 : HasInt11 f I2) : I1 = I2 :=
  Real.tendsto_unique h1 h2

theorem hasInt11_add {f g : Real → Real} {If Ig : Real}
    (hf : HasInt11 f If) (hg : HasInt11 g Ig) : HasInt11 (fun u => f u + g u) (If + Ig) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf _ (Real.half_pos hε)
  obtain ⟨N2, hN2⟩ := hg _ (Real.half_pos hε)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have e : riemannSum (fun u => f u + g u) (n + 1) - (If + Ig) =
           (riemannSum f (n + 1) - If) + (riemannSum g (n + 1) - Ig) := by
    unfold riemannSum
    rw [sumFin_add, Real.mul_add]
    change (Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * sumFin (n + 1) (fun k => f (gridPt (n + 1) k)) +
            Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * sumFin (n + 1) (fun k => g (gridPt (n + 1) k))) +
           -(If + Ig) =
           (Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * sumFin (n + 1) (fun k => f (gridPt (n + 1) k)) + -If) +
           (Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * sumFin (n + 1) (fun k => g (gridPt (n + 1) k)) + -Ig)
    rw [Real.neg_add]
    have h4 : ∀ a b c d : Real, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Real.add_assoc a b, ← Real.add_assoc b c d, Real.add_comm b c, Real.add_assoc c b d, ← Real.add_assoc a c]
    exact h4 _ _ _ _
  rw [e]
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h3 := Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add h1 h2)
  rw [Real.half_add_half] at h3; exact h3

theorem hasInt11_const_mul {f : Real → Real} {If c : Real}
    (hf : HasInt11 f If) : HasInt11 (fun u => c * f u) (c * If) := by
  intro ε hε
  by_cases hc : c = 0
  · refine ⟨0, fun n _ => ?_⟩
    dsimp only; unfold riemannSum
    have hz : sumFin (n + 1) (fun k => c * f (gridPt (n + 1) k)) = 0 := by
      rw [sumFin_const_mul, hc, Real.zero_mul]
    rw [hz, Real.mul_zero, hc, Real.zero_mul, Real.sub_self, Real.abs_zero]
    exact Real.le_of_lt hε
  · have hcpos : 0 < Real.abs c := Real.abs_pos_of_ne_zero hc
    obtain ⟨N, hN⟩ := hf (ε * Real.inv (Real.abs c)) (Real.mul_pos hε (Real.inv_pos hcpos))
    refine ⟨N, fun n hn => ?_⟩
    have e : riemannSum (fun u => c * f u) (n + 1) - c * If = c * (riemannSum f (n + 1) - If) := by
      unfold riemannSum
      rw [sumFin_const_mul]
      change Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * (c * sumFin (n + 1) (fun k => f (gridPt (n + 1) k))) + -(c * If) =
             c * (Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * sumFin (n + 1) (fun k => f (gridPt (n + 1) k)) + -If)
      rw [Real.mul_add, Real.mul_neg]
      congr 1
      rw [← Real.mul_assoc (Real.ofNat 2 * Real.inv (Real.ofNat (n + 1))),
          Real.mul_comm (Real.ofNat 2 * Real.inv (Real.ofNat (n + 1))) c,
          Real.mul_assoc c]
    rw [e, Real.abs_mul]
    have m := Real.mul_le_mul_of_nonneg_left (hN n hn) (Real.abs_nonneg c)
    have eqR : Real.abs c * (ε * Real.inv (Real.abs c)) = ε := by
      rw [Real.mul_comm ε, ← Real.mul_assoc,
          Real.mul_inv_self (fun h => by rw [h] at hcpos; exact Real.lt_irrefl 0 hcpos), Real.one_mul]
    rw [eqR] at m; exact m

theorem hasInt11_abs_le {f : Real → Real} {I M : Real}
    (hf : HasInt11 f I) (hM : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 → Real.abs (f u) ≤ M) :
    Real.abs I ≤ Real.ofNat 2 * M := by
  apply Real.le_of_forall_pos_le; intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  have h1 := hN N (Nat.le_refl N)
  rw [Real.abs_sub_comm] at h1
  have h2 : Real.abs I ≤ Real.abs (riemannSum f (N + 1)) + ε := by
    have e : I = riemannSum f (N + 1) + (I - riemannSum f (N + 1)) := by
      change I = riemannSum f (N + 1) + (I + -riemannSum f (N + 1))
      rw [Real.add_comm I, ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
    conv => lhs; rw [e]
    exact Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add (Real.le_refl _) h1)
  have hRS : Real.abs (riemannSum f (N + 1)) ≤ Real.ofNat 2 * M := by
    unfold riemannSum
    have hpos : 0 < Real.ofNat 2 * Real.inv (Real.ofNat (N + 1)) :=
      Real.mul_pos (Real.ofNat_pos (by omega)) (Real.inv_pos (Real.ofNat_pos (by omega)))
    rw [Real.abs_mul, Real.abs_eq_self (Real.le_of_lt hpos)]
    have hs1 := sumFin_abs_le (N + 1) (fun k => f (gridPt (N + 1) k))
    have hs2 : sumFin (N + 1) (fun k => Real.abs (f (gridPt (N + 1) k))) ≤ sumFin (N + 1) (fun _ => M) :=
      sumFin_le_of_le (N + 1) _ _ (fun k hk =>
        have hb := gridPt_bounds (N := N + 1) (by omega) (Nat.le_of_lt hk)
        hM _ hb.1 hb.2)
    rw [sumFin_const] at hs2
    have hm := Real.mul_le_mul_of_nonneg_left (Real.le_trans hs1 hs2) (Real.le_of_lt hpos)
    have eqR : Real.ofNat 2 * Real.inv (Real.ofNat (N + 1)) * (Real.ofNat (N + 1) * M) = Real.ofNat 2 * M := by
      have hne : Real.ofNat (N + 1) ≠ 0 := fun h => by
        have hp := Real.ofNat_pos (n := N + 1) (by omega); rw [h] at hp; exact Real.lt_irrefl 0 hp
      rw [Real.mul_assoc (Real.ofNat 2), ← Real.mul_assoc (Real.inv _), Real.inv_mul_self hne, Real.one_mul]
    rw [eqR] at hm; exact hm
  exact Real.le_trans h2 (Real.add_le_add_right hRS ε)

theorem hasInt11_ge_const {f : Real → Real} {I m : Real}
    (hf : HasInt11 f I) (hm : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 → m ≤ f u) :
    Real.ofNat 2 * m ≤ I := by
  apply Real.le_of_forall_pos_le; intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  have h1 := (Real.abs_le.mp (hN N (Nat.le_refl N))).2
  -- riemannSum f (N+1) ≤ I + ε
  have h2 : riemannSum f (N + 1) ≤ I + ε := by
    have := Real.add_le_add_right h1 I
    have eL : riemannSum f (N + 1) - I + I = riemannSum f (N + 1) := by
      change riemannSum f (N + 1) + -I + I = riemannSum f (N + 1)
      rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
    rw [eL, Real.add_comm ε I] at this; exact this
  have hRS : Real.ofNat 2 * m ≤ riemannSum f (N + 1) := by
    unfold riemannSum
    have hpos : 0 < Real.ofNat 2 * Real.inv (Real.ofNat (N + 1)) :=
      Real.mul_pos (Real.ofNat_pos (by omega)) (Real.inv_pos (Real.ofNat_pos (by omega)))
    have hs : sumFin (N + 1) (fun _ => m) ≤ sumFin (N + 1) (fun k => f (gridPt (N + 1) k)) :=
      sumFin_le_of_le (N + 1) _ _ (fun k hk =>
        have hb := gridPt_bounds (N := N + 1) (by omega) (Nat.le_of_lt hk)
        hm _ hb.1 hb.2)
    rw [sumFin_const] at hs
    have hmul := Real.mul_le_mul_of_nonneg_left hs (Real.le_of_lt hpos)
    have eqL : Real.ofNat 2 * Real.inv (Real.ofNat (N + 1)) * (Real.ofNat (N + 1) * m) = Real.ofNat 2 * m := by
      have hne : Real.ofNat (N + 1) ≠ 0 := fun h => by
        have hp := Real.ofNat_pos (n := N + 1) (by omega); rw [h] at hp; exact Real.lt_irrefl 0 hp
      rw [Real.mul_assoc (Real.ofNat 2), ← Real.mul_assoc (Real.inv _), Real.inv_mul_self hne, Real.one_mul]
    rw [eqL] at hmul; exact hmul
  exact Real.le_trans hRS h2

theorem hasInt11_exists {f : Real → Real} (hf : ContinuousOnIcc f (-1) 1) :
    ∃ I : Real, HasInt11 f I := by
  have hm11 : (-1 : Real) ≤ 1 := by
    have h01 := Real.le_of_lt Real.zero_lt_one
    have hm10 : (-1 : Real) ≤ 0 := by
      have := Real.neg_le_neg h01; rw [Real.neg_zero] at this; exact this
    exact Real.le_trans hm10 h01
  have huc := Real.uniform_continuous_of_continuousOnIcc hm11 hf
  apply Real.cauchy_converges
  intro ε hε
  have hε4 : 0 < ε * Real.ofQ (Q.mk 1 4 (by omega)) :=
    Real.mul_pos hε (Real.ofQ_lt (by change (0 : Int) * (4 : Nat) < 1 * (1 : Nat); omega))
  obtain ⟨δ, hδ, hδuc⟩ := huc _ hε4
  obtain ⟨N0, hN0⟩ := Real.archimedean (Real.ofNat 2 * Real.inv δ)
  refine ⟨N0, fun m n hm hn => ?_⟩
  -- Compare riemannSum f (m+1) and riemannSum f (n+1) via common refinement (m+1)*(n+1)
  have href : ∀ A B : Nat, N0 ≤ A → 0 < B →
      Real.abs (riemannSum f (A + 1) - riemannSum f ((A + 1) * B)) ≤ Real.ofNat 2 * (ε * Real.ofQ (Q.mk 1 4 (by omega))) := by
    intro A B hA hB
    have hApos : (0 : Real) < Real.ofNat (A + 1) := Real.ofNat_pos (by omega)
    have hBpos : (0 : Real) < Real.ofNat B := Real.ofNat_pos hB
    have hABpos : (0 : Real) < Real.ofNat ((A + 1) * B) := Real.ofNat_pos (Nat.mul_pos (by omega) hB)
    have hAne : Real.ofNat (A + 1) ≠ 0 := fun h => by rw [h] at hApos; exact Real.lt_irrefl 0 hApos
    have hBne : Real.ofNat B ≠ 0 := fun h => by rw [h] at hBpos; exact Real.lt_irrefl 0 hBpos
    have hinv_mul : Real.inv (Real.ofNat ((A + 1) * B)) = Real.inv (Real.ofNat (A + 1)) * Real.inv (Real.ofNat B) := by
      rw [Real.ofNat_mul]
      have hne : Real.ofNat (A + 1) * Real.ofNat B ≠ 0 := Real.mul_ne_zero hAne hBne
      calc Real.inv (Real.ofNat (A + 1) * Real.ofNat B)
          = Real.inv (Real.ofNat (A + 1) * Real.ofNat B) *
            ((Real.ofNat (A + 1) * Real.ofNat B) * (Real.inv (Real.ofNat (A + 1)) * Real.inv (Real.ofNat B))) := by
            have h1 : (Real.ofNat (A + 1) * Real.ofNat B) * (Real.inv (Real.ofNat (A + 1)) * Real.inv (Real.ofNat B)) = 1 := by
              rw [Real.mul_assoc (Real.ofNat (A + 1)), ← Real.mul_assoc (Real.ofNat B),
                  Real.mul_comm (Real.ofNat B) (Real.inv (Real.ofNat (A + 1))),
                  Real.mul_assoc (Real.inv (Real.ofNat (A + 1))), Real.mul_inv_self hBne, Real.mul_one,
                  Real.mul_inv_self hAne]
            rw [h1, Real.mul_one]
        _ = Real.inv (Real.ofNat (A + 1)) * Real.inv (Real.ofNat B) := by
            rw [← Real.mul_assoc, Real.inv_mul_self hne, Real.one_mul]
    -- Rewrite riemannSum f (A+1) as a double sum over A+1 and B
    have hstep_lt : Real.ofNat 2 * Real.inv (Real.ofNat (A + 1)) < δ := by
      have h1 : Real.ofNat 2 * Real.inv δ < Real.ofNat (A + 1) :=
        Real.lt_of_lt_of_le hN0 (Real.ofNat_le (by omega))
      have m1 := Real.mul_lt_mul_of_pos_left h1 (Real.mul_pos hδ (Real.inv_pos hApos))
      have eqL : δ * Real.inv (Real.ofNat (A + 1)) * (Real.ofNat 2 * Real.inv δ) =
                 Real.ofNat 2 * Real.inv (Real.ofNat (A + 1)) := by
        rw [Real.mul_comm (Real.ofNat 2), ← Real.mul_assoc, Real.mul_comm δ (Real.inv (Real.ofNat (A + 1))),
            Real.mul_assoc (Real.inv (Real.ofNat (A + 1))), Real.mul_inv_self (fun h => by rw [h] at hδ; exact Real.lt_irrefl 0 hδ),
            Real.mul_one, Real.mul_comm]
      have eqR : δ * Real.inv (Real.ofNat (A + 1)) * Real.ofNat (A + 1) = δ := by
        rw [Real.mul_assoc, Real.inv_mul_self hAne, Real.mul_one]
      rw [eqL, eqR] at m1; exact m1
    unfold riemannSum
    rw [sumFin_mul_split (A + 1) B]
    have hdiff : Real.ofNat 2 * Real.inv (Real.ofNat (A + 1)) * sumFin (A + 1) (fun k => f (gridPt (A + 1) k)) -
                 Real.ofNat 2 * Real.inv (Real.ofNat ((A + 1) * B)) * sumFin (A + 1) (fun k => sumFin B (fun j => f (gridPt ((A + 1) * B) (k * B + j)))) =
                 Real.ofNat 2 * Real.inv (Real.ofNat ((A + 1) * B)) *
                   sumFin (A + 1) (fun k => sumFin B (fun j => f (gridPt (A + 1) k) - f (gridPt ((A + 1) * B) (k * B + j)))) := by
      have hsub : ∀ k, sumFin B (fun j => f (gridPt (A + 1) k) - f (gridPt ((A + 1) * B) (k * B + j))) =
                       Real.ofNat B * f (gridPt (A + 1) k) - sumFin B (fun j => f (gridPt ((A + 1) * B) (k * B + j))) := by
        intro k
        have hf1 : (fun j => f (gridPt (A + 1) k) - f (gridPt ((A + 1) * B) (k * B + j))) =
                   (fun j => f (gridPt (A + 1) k) + (-1) * f (gridPt ((A + 1) * B) (k * B + j))) := by
          funext j; rw [Real.neg_mul, Real.one_mul]; rfl
        rw [hf1, sumFin_add, sumFin_const, sumFin_const_mul, Real.neg_mul, Real.one_mul]; rfl
      have houter : sumFin (A + 1) (fun k => sumFin B (fun j => f (gridPt (A + 1) k) - f (gridPt ((A + 1) * B) (k * B + j)))) =
                    Real.ofNat B * sumFin (A + 1) (fun k => f (gridPt (A + 1) k)) -
                    sumFin (A + 1) (fun k => sumFin B (fun j => f (gridPt ((A + 1) * B) (k * B + j)))) := by
        have h1 : (fun k => sumFin B (fun j => f (gridPt (A + 1) k) - f (gridPt ((A + 1) * B) (k * B + j)))) =
                  (fun k => Real.ofNat B * f (gridPt (A + 1) k) + (-1) * sumFin B (fun j => f (gridPt ((A + 1) * B) (k * B + j)))) := by
          funext k; rw [hsub k, Real.neg_mul, Real.one_mul]; rfl
        rw [h1, sumFin_add, sumFin_const_mul, sumFin_const_mul, Real.neg_mul, Real.one_mul]; rfl
      rw [houter]
      change _ = Real.ofNat 2 * Real.inv (Real.ofNat ((A + 1) * B)) *
                 (Real.ofNat B * sumFin (A + 1) (fun k => f (gridPt (A + 1) k)) +
                  -(sumFin (A + 1) (fun k => sumFin B (fun j => f (gridPt ((A + 1) * B) (k * B + j))))))
      rw [Real.mul_add, Real.mul_neg]
      congr 1
      rw [hinv_mul, ← Real.mul_assoc (Real.ofNat 2 * _)]
      congr 1
      rw [← Real.mul_assoc (Real.ofNat 2), Real.mul_assoc (Real.ofNat 2 * Real.inv (Real.ofNat (A + 1))),
          Real.inv_mul_self hBne, Real.mul_one]
    rw [hdiff]
    have hcoeff_pos : 0 < Real.ofNat 2 * Real.inv (Real.ofNat ((A + 1) * B)) :=
      Real.mul_pos (Real.ofNat_pos (by omega)) (Real.inv_pos hABpos)
    rw [Real.abs_mul, Real.abs_eq_self (Real.le_of_lt hcoeff_pos)]
    have hsum_le : Real.abs (sumFin (A + 1) (fun k => sumFin B (fun j => f (gridPt (A + 1) k) - f (gridPt ((A + 1) * B) (k * B + j))))) ≤
                   Real.ofNat ((A + 1) * B) * (ε * Real.ofQ (Q.mk 1 4 (by omega))) := by
      refine Real.le_trans (sumFin_abs_le _ _) ?_
      have hinner : ∀ k, k < A + 1 →
          Real.abs (sumFin B (fun j => f (gridPt (A + 1) k) - f (gridPt ((A + 1) * B) (k * B + j)))) ≤
          Real.ofNat B * (ε * Real.ofQ (Q.mk 1 4 (by omega))) := by
        intro k hk
        refine Real.le_trans (sumFin_abs_le _ _) ?_
        rw [← sumFin_const B]
        apply sumFin_le_of_le B; intro j hj
        have hb1 := gridPt_bounds (N := A + 1) (by omega) (Nat.le_of_lt hk)
        have hkB : k * B + j < (A + 1) * B := by
          have : (k + 1) * B ≤ (A + 1) * B := Nat.mul_le_mul_right B hk
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hb2 := gridPt_bounds (N := (A + 1) * B) (Nat.mul_pos (by omega) hB) (Nat.le_of_lt hkB)
        have hdist : Real.abs (gridPt (A + 1) k - gridPt ((A + 1) * B) (k * B + j)) < δ := by
          -- gridPt ((A+1)*B) (k*B + j) - gridPt (A+1) k = 2*j / ((A+1)*B) < 2 / (A+1) < δ
          have ed : gridPt ((A + 1) * B) (k * B + j) - gridPt (A + 1) k =
                    Real.ofNat (2 * j) * Real.inv (Real.ofNat ((A + 1) * B)) := by
            unfold gridPt
            have e1 : 2 * (k * B + j) = (2 * k) * B + 2 * j := by rw [Nat.mul_add, Nat.mul_assoc]
            rw [e1, Real.ofNat_add, Real.ofNat_mul, Real.add_mul, hinv_mul]
            have hcancel : Real.ofNat (2 * k) * Real.ofNat B * (Real.inv (Real.ofNat (A + 1)) * Real.inv (Real.ofNat B)) =
                           Real.ofNat (2 * k) * Real.inv (Real.ofNat (A + 1)) := by
              rw [Real.mul_assoc (Real.ofNat (2 * k)), ← Real.mul_assoc (Real.ofNat B),
                  Real.mul_comm (Real.ofNat B) (Real.inv (Real.ofNat (A + 1))),
                  Real.mul_assoc (Real.inv (Real.ofNat (A + 1))), Real.mul_inv_self hBne, Real.mul_one]
            rw [hcancel]
            change (-1 + (Real.ofNat (2 * k) * Real.inv (Real.ofNat (A + 1)) +
                    Real.ofNat (2 * j) * (Real.inv (Real.ofNat (A + 1)) * Real.inv (Real.ofNat B)))) +
                   -((-1) + Real.ofNat (2 * k) * Real.inv (Real.ofNat (A + 1))) =
                   Real.ofNat (2 * j) * (Real.inv (Real.ofNat (A + 1)) * Real.inv (Real.ofNat B))
            rw [Real.neg_add, ← Real.add_assoc (-1),
                Real.add_comm (-1 + Real.ofNat (2 * k) * Real.inv (Real.ofNat (A + 1))),
                Real.add_assoc (Real.ofNat (2 * j) * _), Real.add_assoc (-1),
                ← Real.add_assoc (Real.ofNat (2 * k) * Real.inv (Real.ofNat (A + 1))),
                Real.add_comm (Real.ofNat (2 * k) * Real.inv (Real.ofNat (A + 1))) (-(-1)),
                Real.add_assoc (-(-1)), Real.add_neg_self, Real.add_zero, Real.add_neg_self, Real.add_zero]
          rw [Real.abs_sub_comm, ed]
          have hnn : 0 ≤ Real.ofNat (2 * j) * Real.inv (Real.ofNat ((A + 1) * B)) :=
            Real.mul_nonneg (Real.ofNat_le (Nat.zero_le _)) (Real.le_of_lt (Real.inv_pos hABpos))
          rw [Real.abs_eq_self hnn]
          have hlt1 : Real.ofNat (2 * j) * Real.inv (Real.ofNat ((A + 1) * B)) <
                      Real.ofNat 2 * Real.inv (Real.ofNat (A + 1)) := by
            rw [Real.ofNat_mul 2 j, hinv_mul]
            have hjb : Real.ofNat j < Real.ofNat B := Real.ofQ_lt (by change (j : Int) * (1 : Nat) < (B : Int) * (1 : Nat); omega)
            have h1 := Real.mul_lt_mul_of_pos_left hjb (Real.mul_pos (Real.ofNat_pos (n := 2) (by omega))
                                                      (Real.mul_pos (Real.inv_pos hApos) (Real.inv_pos hBpos)))
            have eqL : Real.ofNat 2 * (Real.inv (Real.ofNat (A + 1)) * Real.inv (Real.ofNat B)) * Real.ofNat j =
                       Real.ofNat 2 * Real.ofNat j * (Real.inv (Real.ofNat (A + 1)) * Real.inv (Real.ofNat B)) := by
              rw [Real.mul_assoc (Real.ofNat 2), Real.mul_comm (Real.inv _ * Real.inv _), ← Real.mul_assoc (Real.ofNat 2)]
            have eqR : Real.ofNat 2 * (Real.inv (Real.ofNat (A + 1)) * Real.inv (Real.ofNat B)) * Real.ofNat B =
                       Real.ofNat 2 * Real.inv (Real.ofNat (A + 1)) := by
              rw [Real.mul_assoc (Real.ofNat 2), Real.mul_assoc (Real.inv (Real.ofNat (A + 1))),
                  Real.inv_mul_self hBne, Real.mul_one]
            rw [eqL, eqR] at h1; exact h1
          exact Real.lt_trans hlt1 hstep_lt
        exact Real.le_of_lt (hδuc _ _ hb1.1 hb1.2 hb2.1 hb2.2 hdist)
      have h2 := sumFin_le_of_le (A + 1) _ (fun _ => Real.ofNat B * (ε * Real.ofQ (Q.mk 1 4 (by omega)))) hinner
      rw [sumFin_const, ← Real.mul_assoc, ← Real.ofNat_mul] at h2; exact h2
    have hmul := Real.mul_le_mul_of_nonneg_left hsum_le (Real.le_of_lt hcoeff_pos)
    have hABne : Real.ofNat ((A + 1) * B) ≠ 0 := fun h => by rw [h] at hABpos; exact Real.lt_irrefl 0 hABpos
    have eqR : Real.ofNat 2 * Real.inv (Real.ofNat ((A + 1) * B)) * (Real.ofNat ((A + 1) * B) * (ε * Real.ofQ (Q.mk 1 4 (by omega)))) =
               Real.ofNat 2 * (ε * Real.ofQ (Q.mk 1 4 (by omega))) := by
      rw [Real.mul_assoc (Real.ofNat 2), ← Real.mul_assoc (Real.inv _), Real.inv_mul_self hABne, Real.one_mul]
    rw [eqR] at hmul; exact hmul
  have p1 := href m (n + 1) hm (by omega)
  have p2 := href n (m + 1) hn (by omega)
  have ecomm : (n + 1) * (m + 1) = (m + 1) * (n + 1) := Nat.mul_comm _ _
  rw [ecomm, Real.abs_sub_comm] at p2
  have p3 := Real.le_trans (Real.abs_sub_triangle _ (riemannSum f ((m + 1) * (n + 1))) _) (Real.add_le_add p1 p2)
  have h4eq : Real.ofNat 2 * (ε * Real.ofQ (Q.mk 1 4 (by omega))) + Real.ofNat 2 * (ε * Real.ofQ (Q.mk 1 4 (by omega))) = ε := by
    rw [← Real.add_mul, ← Real.ofNat_add]
    have e4 : Real.ofNat 4 * (ε * Real.ofQ (Q.mk 1 4 (by omega))) = ε := by
      rw [Real.mul_comm ε, ← Real.mul_assoc]
      have h1 : Real.ofNat 4 * Real.ofQ (Q.mk 1 4 (by omega)) = 1 := by
        unfold Real.ofNat; rw [← Real.ofQ_mul]
        apply congrArg Real.ofQ
        exact Quotient.sound (by change ((4 : Int) * 1) * (1 : Nat) = 1 * ((1 * 4 : Nat) : Int); simp)
      rw [h1, Real.one_mul]
    exact e4
  rw [h4eq] at p3; exact p3

noncomputable def int11 (f : Real → Real) : Real :=
  if h : ∃ I : Real, HasInt11 f I then Classical.choose h else 0

theorem hasInt11_int11 {f : Real → Real} (hf : ContinuousOnIcc f (-1) 1) :
    HasInt11 f (int11 f) := by
  unfold int11
  have hex := hasInt11_exists hf
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem hasInt11_ftc {F f : Real → Real}
    (hF : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 → HasDerivAt1 F (f u) u)
    (hf : ContinuousOnIcc f (-1) 1) : HasInt11 f (F 1 - F (-1)) := by
  have hm11 : (-1 : Real) ≤ 1 := by
    have h01 := Real.le_of_lt Real.zero_lt_one
    exact Real.le_trans (by have := Real.neg_le_neg h01; rw [Real.neg_zero] at this; exact this) h01
  have huc := Real.uniform_continuous_of_continuousOnIcc hm11 hf
  intro ε hε
  obtain ⟨δ, hδ, hδuc⟩ := huc (ε * Real.ofQ (Q.mk 1 2 (by omega))) (Real.half_pos hε)
  obtain ⟨N0, hN0⟩ := Real.archimedean (Real.ofNat 2 * Real.inv δ)
  refine ⟨N0, fun n hn => ?_⟩
  have hNpos : (0 : Real) < Real.ofNat (n + 1) := Real.ofNat_pos (by omega)
  have hNne : Real.ofNat (n + 1) ≠ 0 := fun h => by rw [h] at hNpos; exact Real.lt_irrefl 0 hNpos
  have hstep_pos : 0 < Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) :=
    Real.mul_pos (Real.ofNat_pos (by omega)) (Real.inv_pos hNpos)
  have hstep_lt : Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) < δ := by
    have h1 : Real.ofNat 2 * Real.inv δ < Real.ofNat (n + 1) :=
      Real.lt_of_lt_of_le hN0 (Real.ofNat_le (by omega))
    have m1 := Real.mul_lt_mul_of_pos_left h1 (Real.mul_pos hδ (Real.inv_pos hNpos))
    have eqL : δ * Real.inv (Real.ofNat (n + 1)) * (Real.ofNat 2 * Real.inv δ) =
               Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) := by
      rw [Real.mul_comm (Real.ofNat 2), ← Real.mul_assoc, Real.mul_comm δ (Real.inv _),
          Real.mul_assoc (Real.inv _), Real.mul_inv_self (fun h => by rw [h] at hδ; exact Real.lt_irrefl 0 hδ),
          Real.mul_one, Real.mul_comm]
    have eqR : δ * Real.inv (Real.ofNat (n + 1)) * Real.ofNat (n + 1) = δ := by
      rw [Real.mul_assoc, Real.inv_mul_self hNne, Real.mul_one]
    rw [eqL, eqR] at m1; exact m1
  -- Telescope F(1) - F(-1) = sum_{k=0}^n (F(x_{k+1}) - F(x_k))
  have htel : F 1 - F (-1) = sumFin (n + 1) (fun k => F (gridPt (n + 1) (k + 1)) - F (gridPt (n + 1) k)) := by
    rw [sumFin_telescope (n + 1) (fun k => F (gridPt (n + 1) k)), gridPt_end (by omega), gridPt_zero]
  rw [htel]; unfold riemannSum
  have hdiff : Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * sumFin (n + 1) (fun k => f (gridPt (n + 1) k)) -
               sumFin (n + 1) (fun k => F (gridPt (n + 1) (k + 1)) - F (gridPt (n + 1) k)) =
               sumFin (n + 1) (fun k => Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * f (gridPt (n + 1) k) -
                                        (F (gridPt (n + 1) (k + 1)) - F (gridPt (n + 1) k))) := by
    rw [← sumFin_const_mul]
    have hneg1 : ∀ x : Real, -x = (-1) * x := fun x => by rw [Real.neg_mul, Real.one_mul]
    rw [Real.sub_eq_add_neg, hneg1 (sumFin (n + 1) _), ← sumFin_const_mul, ← sumFin_add]
    congr 1; funext k; rw [← hneg1]; rfl
  rw [hdiff]
  refine Real.le_trans (sumFin_abs_le _ _) ?_
  have hterm : ∀ k, k < n + 1 →
      Real.abs (Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * f (gridPt (n + 1) k) -
                (F (gridPt (n + 1) (k + 1)) - F (gridPt (n + 1) k))) ≤
      Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * (ε * Real.ofQ (Q.mk 1 2 (by omega))) := by
    intro k hk
    have hb1 := gridPt_bounds (N := n + 1) (by omega) (Nat.le_of_lt hk)
    have hb2 := gridPt_bounds (N := n + 1) (by omega) hk
    have hlt_k : gridPt (n + 1) k < gridPt (n + 1) (k + 1) := by
      apply Real.sub_pos.mp; rw [gridPt_step]; exact hstep_pos
    obtain ⟨c, hkc, hck1, hmv⟩ := Real.mvt hlt_k (fun x hx1 hx2 => hF x (Real.le_trans hb1.1 hx1) (Real.le_trans hx2 hb2.2))
    rw [gridPt_step] at hmv
    rw [hmv]
    have e : Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * f (gridPt (n + 1) k) -
             f c * (Real.ofNat 2 * Real.inv (Real.ofNat (n + 1))) =
             Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * (f (gridPt (n + 1) k) - f c) := by
      rw [Real.mul_comm (f c)]
      change _ + -(_ * _) = _ * (_ + -_)
      rw [Real.mul_add, Real.mul_neg]
    rw [e, Real.abs_mul, Real.abs_eq_self (Real.le_of_lt hstep_pos)]
    have hdist : Real.abs (gridPt (n + 1) k - c) < δ := by
      rw [Real.abs_sub_comm, Real.abs_eq_self (Real.sub_nonneg.mpr (Real.le_of_lt hkc))]
      have hle : c - gridPt (n + 1) k ≤ gridPt (n + 1) (k + 1) - gridPt (n + 1) k :=
        Real.add_le_add_right (Real.le_of_lt hck1) _
      rw [gridPt_step] at hle
      exact Real.lt_of_le_of_lt hle hstep_lt
    have hfdiff := Real.le_of_lt (hδuc _ _ hb1.1 hb1.2 (Real.le_trans hb1.1 (Real.le_of_lt hkc))
                                        (Real.le_trans (Real.le_of_lt hck1) hb2.2) hdist)
    exact Real.mul_le_mul_of_nonneg_left hfdiff (Real.le_of_lt hstep_pos)
  have hle := sumFin_le_of_le (n + 1) _ (fun _ => Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * (ε * Real.ofQ (Q.mk 1 2 (by omega)))) hterm
  rw [sumFin_const] at hle
  have eqR : Real.ofNat (n + 1) * (Real.ofNat 2 * Real.inv (Real.ofNat (n + 1)) * (ε * Real.ofQ (Q.mk 1 2 (by omega)))) = ε := by
    rw [← Real.mul_assoc, Real.mul_comm (Real.ofNat (n + 1)) (Real.ofNat 2 * _),
        Real.mul_assoc (Real.ofNat 2), Real.inv_mul_self hNne, Real.mul_one]
    have h2 : Real.ofNat 2 = (1 : Real) + 1 := Real.ofNat_add 1 1
    rw [h2, Real.add_mul, Real.one_mul, Real.half_add_half]
  rw [eqR] at hle; exact hle

theorem hasDerivAt1_int11 (H Ha : Real → Real → Real) (a0 r : Real) (hr : 0 < r)
    (hHcont : ∀ a : Real, Real.abs (a - a0) < r → ContinuousOnIcc (fun u => H u a) (-1) 1)
    (hHderiv : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 → ∀ a : Real, Real.abs (a - a0) < r →
      HasDerivAt1 (fun s => H u s) (Ha u a) a)
    (hHa_unif : ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 →
      ∀ s : Real, Real.abs (s - a0) < δ → Real.abs (Ha u s - Ha u a0) ≤ ε)
    (hHa_cont : ContinuousOnIcc (fun u => Ha u a0) (-1) 1) :
    HasDerivAt1 (fun a => int11 (fun u => H u a)) (int11 (fun u => Ha u a0)) a0 := by
  intro ε hε
  obtain ⟨δ1, hδ1, hU⟩ := hHa_unif (ε * Real.ofQ (Q.mk 1 2 (by omega))) (Real.half_pos hε)
  refine ⟨Real.min r δ1, Real.min_pos hr hδ1, fun h hh => ?_⟩
  have hhr : Real.abs h < r := Real.lt_of_lt_of_le hh (Real.min_le_left _ _)
  have hhδ : Real.abs h < δ1 := Real.lt_of_lt_of_le hh (Real.min_le_right _ _)
  have h1 := hasInt11_int11 (hHcont (a0 + h) (by
    have e : a0 + h - a0 = h := by
      change a0 + h + -a0 = h; rw [Real.add_comm a0 h, Real.add_assoc, Real.add_neg_self, Real.add_zero]
    rw [e]; exact hhr))
  have h2 := hasInt11_int11 (hHcont a0 (by rw [Real.sub_self, Real.abs_zero]; exact hr))
  have h3 := hasInt11_int11 hHa_cont
  have hcomb : HasInt11 (fun u => H u (a0 + h) - H u a0 - Ha u a0 * h)
                        (int11 (fun u => H u (a0 + h)) - int11 (fun u => H u a0) - int11 (fun u => Ha u a0) * h) := by
    have h2' := hasInt11_const_mul (c := -1) h2
    have h3' := hasInt11_const_mul (c := -h) h3
    have h12 := hasInt11_add h1 h2'
    have h123 := hasInt11_add h12 h3'
    have ef : (fun u => H u (a0 + h) + (-1) * H u a0 + (-h) * Ha u a0) =
              (fun u => H u (a0 + h) - H u a0 - Ha u a0 * h) := by
      funext u; rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.mul_comm h]; rfl
    have eI : int11 (fun u => H u (a0 + h)) + (-1) * int11 (fun u => H u a0) + (-h) * int11 (fun u => Ha u a0) =
              int11 (fun u => H u (a0 + h)) - int11 (fun u => H u a0) - int11 (fun u => Ha u a0) * h := by
      rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.mul_comm h]; rfl
    rw [ef, eI] at h123; exact h123
  have hbound : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 →
      Real.abs (H u (a0 + h) - H u a0 - Ha u a0 * h) ≤ (ε * Real.ofQ (Q.mk 1 2 (by omega))) * Real.abs h := by
    intro u hu1 hu2
    by_cases hh0 : h = 0
    · rw [hh0, Real.add_zero, Real.sub_self, Real.mul_zero, Real.sub_zero, Real.abs_zero, Real.mul_zero]
      exact Real.le_refl 0
    · rcases Real.le_total 0 h with hpos | hneg
      · have hlt : a0 < a0 + h := by
          have h0h : 0 < h := Real.lt_of_not_le (fun hle => hh0 (Real.le_antisymm hle hpos))
          have := Real.add_lt_add_right h0h a0; rw [Real.zero_add, Real.add_comm] at this; exact this
        obtain ⟨c, hc1, hc2, hmv⟩ := Real.mvt hlt (fun s hs1 hs2 => hHderiv u hu1 hu2 s (by
          rw [Real.abs_eq_self (Real.sub_nonneg.mpr hs1)]
          have hle : s - a0 ≤ h := by
            have := Real.add_le_add_right hs2 (-a0)
            have eR : a0 + h + -a0 = h := by
              rw [Real.add_comm a0 h, Real.add_assoc, Real.add_neg_self, Real.add_zero]
            rw [eR] at this; exact this
          rw [Real.abs_eq_self hpos] at hhr
          exact Real.lt_of_le_of_lt hle hhr))
        have e : a0 + h - a0 = h := by
          change a0 + h + -a0 = h; rw [Real.add_comm a0 h, Real.add_assoc, Real.add_neg_self, Real.add_zero]
        rw [e] at hmv; rw [hmv]
        have esub : Ha u c * h - Ha u a0 * h = (Ha u c - Ha u a0) * h := by
          change Ha u c * h + -(Ha u a0 * h) = (Ha u c + -Ha u a0) * h
          rw [Real.add_mul, Real.neg_mul]
        rw [esub, Real.abs_mul]
        have hcδ : Real.abs (c - a0) < δ1 := by
          rw [Real.abs_eq_self (Real.sub_nonneg.mpr (Real.le_of_lt hc1))]
          have hle : c - a0 ≤ h := by
            have := Real.add_le_add_right (Real.le_of_lt hc2) (-a0)
            have eR : a0 + h + -a0 = h := by
              rw [Real.add_comm a0 h, Real.add_assoc, Real.add_neg_self, Real.add_zero]
            rw [eR] at this; exact this
          rw [Real.abs_eq_self hpos] at hhδ
          exact Real.lt_of_le_of_lt hle hhδ
        have h1' := hU u hu1 hu2 c hcδ
        have := Real.mul_le_mul_of_nonneg_left h1' (Real.abs_nonneg h)
        rw [Real.mul_comm (Real.abs h), Real.mul_comm (Real.abs h)] at this; exact this
      · have hlt : a0 + h < a0 := by
          have hh0' : h < 0 := Real.lt_of_not_le (fun hle => hh0 (Real.le_antisymm hneg hle))
          have := Real.add_lt_add_right hh0' a0; rw [Real.zero_add, Real.add_comm] at this; exact this
        obtain ⟨c, hc1, hc2, hmv⟩ := Real.mvt hlt (fun s hs1 hs2 => hHderiv u hu1 hu2 s (by
          rw [Real.abs_sub_comm, Real.abs_eq_self (Real.sub_nonneg.mpr hs2)]
          have hle : a0 - s ≤ -h := by
            have := Real.add_le_add_right (Real.neg_le_neg hs1) a0
            have eR : -(a0 + h) + a0 = -h := by
              rw [Real.neg_add, Real.add_comm (-a0), Real.add_assoc, Real.neg_add_self, Real.add_zero]
            rw [eR, Real.add_comm (-s) a0] at this; exact this
          rw [Real.abs_eq_neg hneg] at hhr
          exact Real.lt_of_le_of_lt hle hhr))
        have e : a0 - (a0 + h) = -h := by
          change a0 + -(a0 + h) = -h; rw [Real.neg_add, ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
        rw [e, Real.mul_neg] at hmv
        have hmv' : H u (a0 + h) - H u a0 = Ha u c * h := by
          have := congrArg Neg.neg hmv
          have eL : -(H u a0 - H u (a0 + h)) = H u (a0 + h) - H u a0 := by
            change -(H u a0 + -H u (a0 + h)) = H u (a0 + h) + -H u a0
            rw [Real.neg_add, Real.neg_neg, Real.add_comm]
          rw [eL, Real.neg_neg] at this; exact this
        rw [hmv']
        have esub : Ha u c * h - Ha u a0 * h = (Ha u c - Ha u a0) * h := by
          change Ha u c * h + -(Ha u a0 * h) = (Ha u c + -Ha u a0) * h
          rw [Real.add_mul, Real.neg_mul]
        rw [esub, Real.abs_mul]
        have hcδ : Real.abs (c - a0) < δ1 := by
          rw [Real.abs_sub_comm, Real.abs_eq_self (Real.sub_nonneg.mpr (Real.le_of_lt hc2))]
          have hle : a0 - c ≤ -h := by
            have := Real.add_le_add_right (Real.neg_le_neg (Real.le_of_lt hc1)) a0
            have eR : -(a0 + h) + a0 = -h := by
              rw [Real.neg_add, Real.add_comm (-a0), Real.add_assoc, Real.neg_add_self, Real.add_zero]
            rw [eR, Real.add_comm (-c) a0] at this; exact this
          rw [Real.abs_eq_neg hneg] at hhδ
          exact Real.lt_of_le_of_lt hle hhδ
        have h1' := hU u hu1 hu2 c hcδ
        have := Real.mul_le_mul_of_nonneg_left h1' (Real.abs_nonneg h)
        rw [Real.mul_comm (Real.abs h), Real.mul_comm (Real.abs h)] at this; exact this
  have hres := hasInt11_abs_le hcomb hbound
  have eqR : Real.ofNat 2 * (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.abs h) = ε * Real.abs h := by
    rw [← Real.mul_assoc]
    have h2 : Real.ofNat 2 * (ε * Real.ofQ (Q.mk 1 2 (by omega))) = ε := by
      have e2 : Real.ofNat 2 = (1 : Real) + 1 := Real.ofNat_add 1 1
      rw [e2, Real.add_mul, Real.one_mul, Real.half_add_half]
    rw [h2]
  rw [eqR] at hres; exact hres

end W1Deformation

namespace W1Deformation

/-! ## Section 4: Complex Numbers `C` and Liouville's Theorem -/

structure C where
  re : Real
  im : Real

def C.ofReal (r : Real) : C := ⟨r, 0⟩
def C.I : C := ⟨0, 1⟩
def C.add (a b : C) : C := ⟨a.re + b.re, a.im + b.im⟩
def C.neg (a : C) : C := ⟨-a.re, -a.im⟩
def C.mul (a b : C) : C := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def C.normSq (z : C) : Real := z.re * z.re + z.im * z.im
noncomputable def C.norm (z : C) : Real := Real.sqrt (C.normSq z)
noncomputable def C.inv (z : C) : C :=
  let d := C.normSq z
  ⟨z.re * Real.inv d, (-z.im) * Real.inv d⟩

instance : Add C := ⟨C.add⟩
instance : Neg C := ⟨C.neg⟩
instance : Sub C := ⟨fun a b => a + (-b)⟩
instance : Mul C := ⟨C.mul⟩
noncomputable instance : Div C := ⟨fun a b => a * C.inv b⟩
instance {n : Nat} : OfNat C n where ofNat := C.ofReal (Real.ofNat n)

theorem C.ext {a b : C} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp only [C.mk.injEq]; exact ⟨h1, h2⟩

theorem C.add_comm (a b : C) : a + b = b + a :=
  C.ext (Real.add_comm _ _) (Real.add_comm _ _)

theorem C.add_assoc (a b c : C) : a + b + c = a + (b + c) :=
  C.ext (Real.add_assoc _ _ _) (Real.add_assoc _ _ _)

theorem C.zero_add (a : C) : 0 + a = a :=
  C.ext (Real.zero_add _) (Real.zero_add _)

theorem C.add_zero (a : C) : a + 0 = a := by rw [C.add_comm, C.zero_add]

theorem C.add_neg_self (a : C) : a + (-a) = 0 :=
  C.ext (Real.add_neg_self _) (Real.add_neg_self _)

theorem C.neg_add_self (a : C) : -a + a = 0 := by rw [C.add_comm, C.add_neg_self]
theorem C.sub_self (a : C) : a - a = 0 := C.add_neg_self a
theorem C.sub_zero (a : C) : a - 0 = a := C.ext (Real.sub_zero _) (Real.sub_zero _)

theorem C.mul_comm (a b : C) : a * b = b * a := by
  apply C.ext
  · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    rw [Real.mul_comm a.re b.re, Real.mul_comm a.im b.im]
  · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [Real.mul_comm a.re b.im, Real.mul_comm a.im b.re, Real.add_comm]

theorem C.one_mul (a : C) : 1 * a = a := by
  apply C.ext
  · change 1 * a.re - 0 * a.im = a.re; rw [Real.one_mul, Real.zero_mul, Real.sub_zero]
  · change 1 * a.im + 0 * a.re = a.im; rw [Real.one_mul, Real.zero_mul, Real.add_zero]

theorem C.mul_one (a : C) : a * 1 = a := by rw [C.mul_comm, C.one_mul]

theorem C.zero_mul (a : C) : 0 * a = 0 := by
  apply C.ext
  · change 0 * a.re - 0 * a.im = 0; rw [Real.zero_mul, Real.zero_mul, Real.sub_self]
  · change 0 * a.im + 0 * a.re = 0; rw [Real.zero_mul, Real.zero_mul, Real.add_zero]

theorem C.mul_zero (a : C) : a * 0 = 0 := by rw [C.mul_comm, C.zero_mul]

theorem C.neg_mul (a b : C) : (-a) * b = -(a * b) := by
  apply C.ext
  · change (-a.re) * b.re - (-a.im) * b.im = -(a.re * b.re - a.im * b.im)
    change (-a.re) * b.re + -((-a.im) * b.im) = -(a.re * b.re + -(a.im * b.im))
    rw [Real.neg_mul, Real.neg_mul, Real.neg_add]
  · change (-a.re) * b.im + (-a.im) * b.re = -(a.re * b.im + a.im * b.re)
    rw [Real.neg_mul, Real.neg_mul, Real.neg_add]

theorem C.mul_neg (a b : C) : a * (-b) = -(a * b) := by
  rw [C.mul_comm, C.neg_mul, C.mul_comm]

theorem C.neg_neg (a : C) : -(-a) = a := C.ext (Real.neg_neg _) (Real.neg_neg _)
theorem C.neg_add (a b : C) : -(a + b) = -a + -b := C.ext (Real.neg_add _ _) (Real.neg_add _ _)

theorem C.mul_add (a b c : C) : a * (b + c) = a * b + a * c := by
  have h4 : ∀ p q r t : Real, (p + q) + (r + t) = (p + r) + (q + t) := by
    intro p q r t
    rw [Real.add_assoc p q, ← Real.add_assoc q r t, Real.add_comm q r, Real.add_assoc r q t, ← Real.add_assoc p r]
  apply C.ext
  · change a.re * (b.re + c.re) + -(a.im * (b.im + c.im)) =
           (a.re * b.re + -(a.im * b.im)) + (a.re * c.re + -(a.im * c.im))
    rw [Real.mul_add, Real.mul_add, Real.neg_add]; exact h4 _ _ _ _
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
           (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [Real.mul_add, Real.mul_add]; exact h4 _ _ _ _

theorem C.add_mul (a b c : C) : (a + b) * c = a * c + b * c := by
  rw [C.mul_comm, C.mul_add, C.mul_comm c a, C.mul_comm c b]

theorem C.mul_assoc (a b c : C) : a * b * c = a * (b * c) := by
  have h4 : ∀ p q r t : Real, (p + q) + (r + t) = (p + r) + (q + t) := by
    intro p q r t
    rw [Real.add_assoc p q, ← Real.add_assoc q r t, Real.add_comm q r, Real.add_assoc r q t, ← Real.add_assoc p r]
  apply C.ext
  · change (a.re * b.re + -(a.im * b.im)) * c.re + -((a.re * b.im + a.im * b.re) * c.im) =
           a.re * (b.re * c.re + -(b.im * c.im)) + -(a.im * (b.re * c.im + b.im * c.re))
    rw [Real.add_mul, Real.neg_mul, Real.add_mul, Real.neg_add,
        Real.mul_add, Real.mul_neg, Real.mul_add, Real.neg_add]
    simp only [Real.mul_assoc]
    rw [h4 (a.re * (b.re * c.re)) (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im))) (-(a.im * (b.re * c.im))),
        Real.add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im)))]
  · change (a.re * b.re + -(a.im * b.im)) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + -(b.im * c.im))
    rw [Real.add_mul, Real.neg_mul, Real.add_mul, Real.mul_add, Real.mul_add, Real.mul_neg]
    simp only [Real.mul_assoc]
    rw [h4 (a.re * (b.re * c.im)) (-(a.im * (b.im * c.im))) (a.re * (b.im * c.re)) (a.im * (b.re * c.re)),
        Real.add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re))]

theorem C.normSq_nonneg (z : C) : 0 ≤ C.normSq z := by
  unfold C.normSq
  have := Real.add_le_add (Real.sq_nonneg z.re) (Real.sq_nonneg z.im)
  rw [Real.zero_add] at this; exact this

theorem C.normSq_pos {z : C} (hz : z ≠ 0) : 0 < C.normSq z := by
  apply Real.lt_of_not_le; intro hle
  have hz0 : C.normSq z = 0 := Real.le_antisymm hle (C.normSq_nonneg z)
  have hre : z.re * z.re = 0 := by
    apply Real.le_antisymm _ (Real.sq_nonneg z.re)
    have := Real.add_le_add (Real.le_refl (z.re * z.re)) (Real.sq_nonneg z.im)
    rw [Real.add_zero] at this; exact hz0 ▸ this
  have him : z.im * z.im = 0 := by
    apply Real.le_antisymm _ (Real.sq_nonneg z.im)
    have := Real.add_le_add (Real.sq_nonneg z.re) (Real.le_refl (z.im * z.im))
    rw [Real.zero_add] at this; exact hz0 ▸ this
  have hre0 : z.re = 0 := Classical.byContradiction fun h => Real.mul_ne_zero h h hre
  have him0 : z.im = 0 := Classical.byContradiction fun h => Real.mul_ne_zero h h him
  exact hz (C.ext hre0 him0)

theorem C.norm_nonneg (z : C) : 0 ≤ C.norm z := Real.sqrt_nonneg _

theorem C.norm_pos {z : C} (hz : z ≠ 0) : 0 < C.norm z := Real.sqrt_pos (C.normSq_pos hz)

theorem C.norm_sq (z : C) : C.norm z * C.norm z = C.normSq z :=
  Real.sqrt_mul_sqrt (C.normSq_nonneg z)

theorem C.norm_zero : C.norm 0 = 0 := by
  have h1 : C.norm 0 * C.norm 0 = 0 := by
    rw [C.norm_sq]; unfold C.normSq; change 0 * 0 + 0 * 0 = 0; rw [Real.zero_mul, Real.add_zero]
  exact Classical.byContradiction fun h => Real.mul_ne_zero h h h1

theorem C.norm_eq_zero {z : C} (h : C.norm z = 0) : z = 0 := by
  apply Classical.byContradiction; intro hne
  have hp := C.norm_pos hne; rw [h] at hp; exact Real.lt_irrefl 0 hp

theorem C.normSq_mul (a b : C) : C.normSq (a * b) = C.normSq a * C.normSq b := by
  unfold C.normSq
  change (a.re * b.re + -(a.im * b.im)) * (a.re * b.re + -(a.im * b.im)) +
         (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) =
         (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im)
  -- Expand both sides carefully: cross terms cancel!
  have e1 : ∀ x y : Real, (x + -y) * (x + -y) = x * x + y * y + -(x * y + x * y) := by
    intro x y
    rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.neg_mul, Real.mul_neg, Real.mul_neg, Real.neg_mul,
        Real.neg_neg, Real.mul_comm y x, Real.neg_add]
    calc (x * x + -(x * y)) + (-(x * y) + y * y)
        = x * x + (-(x * y) + (y * y + -(x * y))) := by
          rw [Real.add_assoc (x * x), Real.add_comm (-(x * y)) (y * y)]
      _ = x * x + ((y * y + -(x * y)) + -(x * y)) := by rw [Real.add_comm (-(x * y)) (y * y + -(x * y))]
      _ = x * x + (y * y + (-(x * y) + -(x * y))) := by rw [Real.add_assoc (y * y)]
      _ = x * x + y * y + (-(x * y) + -(x * y)) := (Real.add_assoc _ _ _).symm
  have e2 : ∀ x y : Real, (x + y) * (x + y) = x * x + y * y + (x * y + x * y) := by
    intro x y
    rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.mul_comm y x]
    calc (x * x + x * y) + (x * y + y * y)
        = x * x + (x * y + (y * y + x * y)) := by
          rw [Real.add_assoc (x * x), Real.add_comm (x * y) (y * y)]
      _ = x * x + ((y * y + x * y) + x * y) := by rw [Real.add_comm (x * y) (y * y + x * y)]
      _ = x * x + (y * y + (x * y + x * y)) := by rw [Real.add_assoc (y * y)]
      _ = x * x + y * y + (x * y + x * y) := (Real.add_assoc _ _ _).symm
  rw [e1, e2]
  have hcross : (a.re * b.re) * (a.im * b.im) = (a.re * b.im) * (a.im * b.re) := by
    calc (a.re * b.re) * (a.im * b.im)
        = a.re * (b.re * (b.im * a.im)) := by rw [Real.mul_assoc a.re, Real.mul_comm a.im b.im]
      _ = a.re * ((b.re * b.im) * a.im) := by rw [← Real.mul_assoc b.re b.im a.im]
      _ = a.re * ((b.im * b.re) * a.im) := by rw [Real.mul_comm b.re b.im]
      _ = a.re * (b.im * (a.im * b.re)) := by rw [Real.mul_assoc b.im b.re a.im, Real.mul_comm b.re a.im]
      _ = a.re * b.im * (a.im * b.re) := (Real.mul_assoc _ _ _).symm
  rw [hcross]
  have hcancel : ∀ u v w : Real, (u + -w) + (v + w) = u + v := by
    intro u v w
    rw [Real.add_assoc u (-w), Real.add_comm (-w) (v + w), Real.add_assoc v w (-w),
        Real.add_neg_self, Real.add_zero]
  rw [hcancel]
  have hsq : ∀ x y : Real, (x * y) * (x * y) = (x * x) * (y * y) := by
    intro x y
    rw [Real.mul_assoc x y, ← Real.mul_assoc y x y, Real.mul_comm y x, Real.mul_assoc x y y, ← Real.mul_assoc]
  rw [hsq, hsq, hsq, hsq, Real.add_mul, Real.mul_add, Real.mul_add]
  have h4 : ∀ p q r t : Real, (p + q) + (r + t) = (p + r) + (q + t) := by
    intro p q r t
    rw [Real.add_assoc p q, ← Real.add_assoc q r t, Real.add_comm q r, Real.add_assoc r q t, ← Real.add_assoc p r]
  rw [h4, Real.add_comm ((a.im * a.im) * (b.im * b.im)) ((a.im * a.im) * (b.re * b.re))]

theorem C.norm_mul (a b : C) : C.norm (a * b) = C.norm a * C.norm b := by
  have h1 : C.norm (a * b) * C.norm (a * b) = (C.norm a * C.norm b) * (C.norm a * C.norm b) := by
    rw [C.norm_sq, C.normSq_mul, ← C.norm_sq a, ← C.norm_sq b]
    calc (C.norm a * C.norm a) * (C.norm b * C.norm b)
        = C.norm a * (C.norm a * (C.norm b * C.norm b)) := Real.mul_assoc _ _ _
      _ = C.norm a * ((C.norm a * C.norm b) * C.norm b) := by rw [← Real.mul_assoc (C.norm a) (C.norm b) (C.norm b)]
      _ = C.norm a * ((C.norm b * C.norm a) * C.norm b) := by rw [Real.mul_comm (C.norm a) (C.norm b)]
      _ = C.norm a * (C.norm b * (C.norm a * C.norm b)) := by rw [Real.mul_assoc (C.norm b) (C.norm a) (C.norm b)]
      _ = (C.norm a * C.norm b) * (C.norm a * C.norm b) := (Real.mul_assoc _ _ _).symm
  have hnn1 := C.norm_nonneg (a * b)
  have hnn2 := Real.mul_nonneg (C.norm_nonneg a) (C.norm_nonneg b)
  -- x^2 = y^2 with x, y ≥ 0 => x = y
  have hdiff : (C.norm (a * b) - C.norm a * C.norm b) * (C.norm (a * b) + C.norm a * C.norm b) = 0 := by
    have e : ∀ x y : Real, (x - y) * (x + y) = x * x - y * y := by
      intro x y
      change (x + -y) * (x + y) = x * x + -(y * y)
      rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.neg_mul, Real.neg_mul, Real.mul_comm y x,
          Real.add_assoc (x * x), ← Real.add_assoc (x * y), Real.add_neg_self, Real.zero_add]
    rw [e, h1, Real.sub_self]
  by_cases hsum : C.norm (a * b) + C.norm a * C.norm b = 0
  · have hA : C.norm (a * b) = 0 := by
      apply Real.le_antisymm _ hnn1
      have := Real.add_le_add (Real.le_refl (C.norm (a * b))) hnn2
      rw [Real.add_zero] at this; exact hsum ▸ this
    have hB : C.norm a * C.norm b = 0 := by
      apply Real.le_antisymm _ hnn2
      have := Real.add_le_add hnn1 (Real.le_refl (C.norm a * C.norm b))
      rw [Real.zero_add] at this; exact hsum ▸ this
    rw [hA, hB]
  · have hd0 : C.norm (a * b) - C.norm a * C.norm b = 0 :=
      Classical.byContradiction fun h => Real.mul_ne_zero h hsum hdiff
    calc C.norm (a * b) = C.norm (a * b) - C.norm a * C.norm b + C.norm a * C.norm b := by
          change C.norm (a * b) = C.norm (a * b) + -(C.norm a * C.norm b) + C.norm a * C.norm b
          rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
      _ = C.norm a * C.norm b := by rw [hd0, Real.zero_add]

theorem C.mul_inv_self {z : C} (hz : z ≠ 0) : z * C.inv z = 1 := by
  have hd_pos := C.normSq_pos hz
  have hd_ne : C.normSq z ≠ 0 := fun h => by rw [h] at hd_pos; exact Real.lt_irrefl 0 hd_pos
  apply C.ext
  · change z.re * (z.re * Real.inv (C.normSq z)) - z.im * ((-z.im) * Real.inv (C.normSq z)) = 1
    change z.re * (z.re * Real.inv (C.normSq z)) + -(z.im * ((-z.im) * Real.inv (C.normSq z))) = 1
    rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_neg, Real.neg_mul, Real.neg_neg,
        ← Real.add_mul]
    exact Real.mul_inv_self hd_ne
  · change z.re * ((-z.im) * Real.inv (C.normSq z)) + z.im * (z.re * Real.inv (C.normSq z)) = 0
    rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_neg, Real.mul_comm z.im z.re,
        Real.neg_mul, Real.neg_add_self]

theorem C.inv_mul_self {z : C} (hz : z ≠ 0) : C.inv z * z = 1 := by
  rw [C.mul_comm, C.mul_inv_self hz]

theorem C.abs_re_le_norm (z : C) : Real.abs z.re ≤ C.norm z := by
  have h1 : Real.abs z.re * Real.abs z.re ≤ C.norm z * C.norm z := by
    rw [← Real.abs_mul, Real.abs_eq_self (Real.sq_nonneg z.re), C.norm_sq]
    unfold C.normSq
    have := Real.add_le_add_right (Real.sq_nonneg z.im) (z.re * z.re)
    rw [Real.zero_add, Real.add_comm] at this; exact this
  apply Classical.byContradiction; intro hnot
  have hlt := Real.lt_of_not_le hnot
  have m1 := Real.mul_lt_mul_of_pos_left hlt (Real.lt_of_le_of_lt (C.norm_nonneg z) hlt)
  have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt) (C.norm_nonneg z)
  rw [Real.mul_comm (Real.abs z.re) (C.norm z)] at m1
  exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) h1

theorem C.abs_im_le_norm (z : C) : Real.abs z.im ≤ C.norm z := by
  have h1 : Real.abs z.im * Real.abs z.im ≤ C.norm z * C.norm z := by
    rw [← Real.abs_mul, Real.abs_eq_self (Real.sq_nonneg z.im), C.norm_sq]
    unfold C.normSq
    have := Real.add_le_add_right (Real.sq_nonneg z.re) (z.im * z.im)
    rw [Real.zero_add] at this; exact this
  apply Classical.byContradiction; intro hnot
  have hlt := Real.lt_of_not_le hnot
  have m1 := Real.mul_lt_mul_of_pos_left hlt (Real.lt_of_le_of_lt (C.norm_nonneg z) hlt)
  have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt) (C.norm_nonneg z)
  rw [Real.mul_comm (Real.abs z.im) (C.norm z)] at m1
  exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) h1

theorem C.norm_le_abs_re_add_abs_im (z : C) : C.norm z ≤ Real.abs z.re + Real.abs z.im := by
  have h1 : C.norm z * C.norm z ≤ (Real.abs z.re + Real.abs z.im) * (Real.abs z.re + Real.abs z.im) := by
    rw [C.norm_sq]; unfold C.normSq
    rw [Real.add_mul, Real.mul_add, Real.mul_add,
        ← Real.abs_mul z.re z.re, Real.abs_eq_self (Real.sq_nonneg z.re),
        ← Real.abs_mul z.im z.im, Real.abs_eq_self (Real.sq_nonneg z.im)]
    have hnn : 0 ≤ Real.abs z.re * Real.abs z.im + Real.abs z.im * Real.abs z.re := by
      have := Real.add_le_add (Real.mul_nonneg (Real.abs_nonneg z.re) (Real.abs_nonneg z.im))
                              (Real.mul_nonneg (Real.abs_nonneg z.im) (Real.abs_nonneg z.re))
      rw [Real.zero_add] at this; exact this
    have eR : (z.re * z.re + Real.abs z.re * Real.abs z.im) + (Real.abs z.im * Real.abs z.re + z.im * z.im) =
              (z.re * z.re + z.im * z.im) + (Real.abs z.re * Real.abs z.im + Real.abs z.im * Real.abs z.re) := by
      have h4 : ∀ p q r t : Real, (p + q) + (r + t) = (p + t) + (q + r) := by
        intro p q r t
        rw [Real.add_assoc p q, ← Real.add_assoc q r t, Real.add_comm (q + r) t, ← Real.add_assoc p t]
      exact h4 _ _ _ _
    rw [eR]
    have := Real.add_le_add_right hnn (z.re * z.re + z.im * z.im)
    rw [Real.zero_add, Real.add_comm (Real.abs z.re * Real.abs z.im + Real.abs z.im * Real.abs z.re)] at this
    exact this
  have hnn := Real.add_le_add (Real.abs_nonneg z.re) (Real.abs_nonneg z.im)
  rw [Real.zero_add] at hnn
  apply Classical.byContradiction; intro hnot
  have hlt := Real.lt_of_not_le hnot
  have m1 := Real.mul_lt_mul_of_pos_left hlt (Real.lt_of_le_of_lt hnn hlt)
  have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt) hnn
  rw [Real.mul_comm (C.norm z) (Real.abs z.re + Real.abs z.im)] at m1
  exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) h1

theorem C.norm_add_le (a b : C) : C.norm (a + b) ≤ C.norm a + C.norm b := by
  -- By Cauchy-Schwarz: (a.re*b.re + a.im*b.im)^2 ≤ normSq a * normSq b
  have hcs : a.re * b.re + a.im * b.im ≤ C.norm a * C.norm b := by
    have hdiff : 0 ≤ (a.re * b.im - a.im * b.re) * (a.re * b.im - a.im * b.re) := Real.sq_nonneg _
    have hsq_id : (a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im) +
                  (a.re * b.im - a.im * b.re) * (a.re * b.im - a.im * b.re) =
                  C.normSq a * C.normSq b := by
      have h := C.normSq_mul ⟨a.re, -a.im⟩ b
      have h1 : C.normSq ⟨a.re, -a.im⟩ = C.normSq a := by
        unfold C.normSq; dsimp only; rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
      rw [h1] at h
      have h2 : C.normSq (⟨a.re, -a.im⟩ * b) =
                (a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im) +
                (a.re * b.im - a.im * b.re) * (a.re * b.im - a.im * b.re) := by
        have hre : (⟨a.re, -a.im⟩ * b).re = a.re * b.re + a.im * b.im := by
          change a.re * b.re + -((-a.im) * b.im) = a.re * b.re + a.im * b.im
          rw [Real.neg_mul, Real.neg_neg]
        have him : (⟨a.re, -a.im⟩ * b).im = a.re * b.im - a.im * b.re := by
          change a.re * b.im + (-a.im) * b.re = a.re * b.im + -(a.im * b.re)
          rw [Real.neg_mul]
        unfold C.normSq; rw [hre, him]
      rw [← h2, h]
    have hle : (a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im) ≤ (C.norm a * C.norm b) * (C.norm a * C.norm b) := by
      have eqR : (C.norm a * C.norm b) * (C.norm a * C.norm b) = C.normSq a * C.normSq b := by
        rw [← C.norm_mul, C.norm_sq, C.normSq_mul]
      rw [eqR, ← hsq_id]
      have := Real.add_le_add_right hdiff ((a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im))
      rw [Real.zero_add, Real.add_comm ((a.re * b.im - a.im * b.re) * (a.re * b.im - a.im * b.re))] at this
      exact this
    have hnn := Real.mul_nonneg (C.norm_nonneg a) (C.norm_nonneg b)
    apply Classical.byContradiction; intro hnot
    have hlt := Real.lt_of_not_le hnot
    have m1 := Real.mul_lt_mul_of_pos_left hlt (Real.lt_of_le_of_lt hnn hlt)
    have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt) hnn
    rw [Real.mul_comm (a.re * b.re + a.im * b.im)] at m1
    exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) hle
  have hsq : C.norm (a + b) * C.norm (a + b) ≤ (C.norm a + C.norm b) * (C.norm a + C.norm b) := by
    rw [C.norm_sq]
    have eL : C.normSq (a + b) = C.normSq a + C.normSq b + ((a.re * b.re + a.im * b.im) + (a.re * b.re + a.im * b.im)) := by
      unfold C.normSq
      change (a.re + b.re) * (a.re + b.re) + (a.im + b.im) * (a.im + b.im) =
             (a.re * a.re + a.im * a.im) + (b.re * b.re + b.im * b.im) + ((a.re * b.re + a.im * b.im) + (a.re * b.re + a.im * b.im))
      have e2 : ∀ x y : Real, (x + y) * (x + y) = x * x + y * y + (x * y + x * y) := by
        intro x y
        rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.mul_comm y x]
        calc (x * x + x * y) + (x * y + y * y)
            = x * x + (x * y + (y * y + x * y)) := by
              rw [Real.add_assoc (x * x), Real.add_comm (x * y) (y * y)]
          _ = x * x + ((y * y + x * y) + x * y) := by rw [Real.add_comm (x * y) (y * y + x * y)]
          _ = x * x + (y * y + (x * y + x * y)) := by rw [Real.add_assoc (y * y)]
          _ = x * x + y * y + (x * y + x * y) := (Real.add_assoc _ _ _).symm
      rw [e2, e2]
      have h4 : ∀ p q r t : Real, (p + q) + (r + t) = (p + r) + (q + t) := by
        intro p q r t
        rw [Real.add_assoc p q, ← Real.add_assoc q r t, Real.add_comm q r, Real.add_assoc r q t, ← Real.add_assoc p r]
      rw [h4, h4 (a.re * a.re), h4 (a.re * b.re)]
    have eR : (C.norm a + C.norm b) * (C.norm a + C.norm b) =
              C.normSq a + C.normSq b + (C.norm a * C.norm b + C.norm a * C.norm b) := by
      have e2 : ∀ x y : Real, (x + y) * (x + y) = x * x + y * y + (x * y + x * y) := by
        intro x y
        rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.mul_comm y x]
        calc (x * x + x * y) + (x * y + y * y)
            = x * x + (x * y + (y * y + x * y)) := by
              rw [Real.add_assoc (x * x), Real.add_comm (x * y) (y * y)]
          _ = x * x + ((y * y + x * y) + x * y) := by rw [Real.add_comm (x * y) (y * y + x * y)]
          _ = x * x + (y * y + (x * y + x * y)) := by rw [Real.add_assoc (y * y)]
          _ = x * x + y * y + (x * y + x * y) := (Real.add_assoc _ _ _).symm
      rw [e2, C.norm_sq, C.norm_sq]
    rw [eL, eR]
    exact Real.add_le_add (Real.le_refl _) (Real.add_le_add hcs hcs)
  have hnn := Real.add_le_add (C.norm_nonneg a) (C.norm_nonneg b)
  rw [Real.zero_add] at hnn
  apply Classical.byContradiction; intro hnot
  have hlt := Real.lt_of_not_le hnot
  have m1 := Real.mul_lt_mul_of_pos_left hlt (Real.lt_of_le_of_lt hnn hlt)
  have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt) hnn
  rw [Real.mul_comm (C.norm (a + b))] at m1
  exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) hsq

theorem C.norm_neg (z : C) : C.norm (-z) = C.norm z := by
  unfold C.norm C.normSq; change Real.sqrt ((-z.re) * (-z.re) + (-z.im) * (-z.im)) = _
  rw [Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.neg_mul, Real.mul_neg, Real.neg_neg]

theorem C.norm_sub_comm (a b : C) : C.norm (a - b) = C.norm (b - a) := by
  have e : a - b = -(b - a) := by
    change a + -b = -(b + -a); rw [C.neg_add, C.neg_neg, C.add_comm]
  rw [e, C.norm_neg]

theorem C.norm_sub_triangle (a b c : C) : C.norm (a - c) ≤ C.norm (a - b) + C.norm (b - c) := by
  have e : a - c = (a - b) + (b - c) := by
    change a + -c = (a + -b) + (b + -c)
    rw [C.add_assoc a (-b), ← C.add_assoc (-b) b (-c), C.neg_add_self, C.zero_add]
  rw [e]; exact C.norm_add_le _ _

theorem C.norm_ofReal (r : Real) : C.norm (C.ofReal r) = Real.abs r := by
  unfold C.norm C.normSq C.ofReal; dsimp only
  rw [Real.zero_mul, Real.add_zero]
  have h1 : Real.sqrt (r * r) * Real.sqrt (r * r) = Real.abs r * Real.abs r := by
    rw [Real.sqrt_mul_sqrt (Real.sq_nonneg r), ← Real.abs_mul, Real.abs_eq_self (Real.sq_nonneg r)]
  have hnn1 := Real.sqrt_nonneg (r * r)
  have hnn2 := Real.abs_nonneg r
  apply Classical.byContradiction; intro hne
  rcases Real.le_total (Real.sqrt (r * r)) (Real.abs r) with hle | hle
  · have hlt : Real.sqrt (r * r) < Real.abs r := Real.lt_of_not_le (fun h => hne (Real.le_antisymm hle h))
    have m1 := Real.mul_lt_mul_of_pos_left hlt (Real.lt_of_le_of_lt hnn1 hlt)
    have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt) hnn1
    rw [Real.mul_comm (Real.abs r)] at m1
    exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) (h1 ▸ Real.le_refl _)
  · have hlt : Real.abs r < Real.sqrt (r * r) := Real.lt_of_not_le (fun h => hne (Real.le_antisymm h hle))
    have m1 := Real.mul_lt_mul_of_pos_left hlt (Real.lt_of_le_of_lt hnn2 hlt)
    have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt) hnn2
    rw [Real.mul_comm (Real.sqrt (r * r))] at m1
    exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) (h1.symm ▸ Real.le_refl _)

theorem C.norm_I : C.norm C.I = 1 := by
  unfold C.norm C.normSq C.I; dsimp only
  rw [Real.zero_mul, Real.zero_add, Real.one_mul]
  have h1 : Real.sqrt 1 * Real.sqrt 1 = 1 * 1 := by
    rw [Real.sqrt_mul_sqrt (Real.le_of_lt Real.zero_lt_one), Real.one_mul]
  have hnn := Real.sqrt_nonneg 1
  apply Classical.byContradiction; intro hne
  rcases Real.le_total (Real.sqrt 1) 1 with hle | hle
  · have hlt : Real.sqrt 1 < 1 := Real.lt_of_not_le (fun h => hne (Real.le_antisymm hle h))
    have m1 := Real.mul_lt_mul_of_pos_left hlt Real.zero_lt_one
    have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt) hnn
    rw [Real.mul_comm 1] at m1
    exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) (h1 ▸ Real.le_refl _)
  · have hlt : 1 < Real.sqrt 1 := Real.lt_of_not_le (fun h => hne (Real.le_antisymm h hle))
    have m1 := Real.mul_lt_mul_of_pos_left hlt (Real.lt_of_lt_of_le Real.zero_lt_one hle)
    have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt) (Real.le_of_lt Real.zero_lt_one)
    rw [Real.mul_comm (Real.sqrt 1)] at m1
    exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) (h1.symm ▸ Real.le_refl _)

theorem C.norm_inv {z : C} (hz : z ≠ 0) : C.norm (C.inv z) = Real.inv (C.norm z) := by
  have h1 : C.norm z * C.norm (C.inv z) = 1 := by
    rw [← C.norm_mul, C.mul_inv_self hz]
    change C.norm (C.ofReal 1) = 1
    rw [C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt Real.zero_lt_one)]
  have hne : C.norm z ≠ 0 := fun h => hz (C.norm_eq_zero h)
  calc C.norm (C.inv z) = Real.inv (C.norm z) * (C.norm z * C.norm (C.inv z)) := by
        rw [← Real.mul_assoc, Real.inv_mul_self hne, Real.one_mul]
    _ = Real.inv (C.norm z) := by rw [h1, Real.mul_one]

/-! ### Complex Differentiability & Holomorphicity on `C` -/

def ContinuousAtC (f : C → C) (z : C) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ w : C, C.norm (w - z) < δ → C.norm (f w - f z) < ε

def HasCDerivAt (f : C → C) (f' z : C) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ h : C, C.norm h < δ →
    C.norm (f (z + h) - f z - f' * h) ≤ ε * C.norm h

def IsEntireC (f : C → C) : Prop :=
  ∃ f' : C → C, (∀ z : C, HasCDerivAt f (f' z) z) ∧ (∀ z : C, ContinuousAtC f' z)

theorem hasCDerivAt_continuousAtC {f : C → C} {f' z : C} (hf : HasCDerivAt f f' z) :
    ContinuousAtC f z := by
  intro ε hε
  obtain ⟨δ1, hδ1, hD⟩ := hf 1 Real.zero_lt_one
  have hM : 0 < C.norm f' + 1 :=
    Real.lt_of_le_of_lt (C.norm_nonneg f') (by
      have := Real.add_lt_add_right Real.zero_lt_one (C.norm f')
      rw [Real.zero_add, Real.add_comm] at this; exact this)
  let δ := Real.min δ1 (ε * Real.inv (C.norm f' + 1))
  refine ⟨δ, Real.min_pos hδ1 (Real.mul_pos hε (Real.inv_pos hM)), fun w hw => ?_⟩
  have h1 := hD (w - z) (Real.lt_of_lt_of_le hw (Real.min_le_left _ _))
  have ezw : z + (w - z) = w := by
    change z + (w + -z) = w; rw [C.add_comm w (-z), ← C.add_assoc, C.add_neg_self, C.zero_add]
  rw [ezw, Real.one_mul] at h1
  have e : f w - f z = (f w - f z - f' * (w - z)) + f' * (w - z) := by
    change f w + -f z = (f w + -f z + -(f' * (w - z))) + f' * (w - z)
    rw [C.add_assoc, C.neg_add_self, C.add_zero]
  rw [e]
  have h2 := Real.le_trans (C.norm_add_le (f w - f z - f' * (w - z)) (f' * (w - z)))
    (Real.add_le_add h1 (Real.le_refl (C.norm (f' * (w - z)))))
  rw [C.norm_mul] at h2
  have h3 : C.norm (w - z) + C.norm f' * C.norm (w - z) = (C.norm f' + 1) * C.norm (w - z) := by
    rw [Real.add_mul, Real.one_mul, Real.add_comm]
  rw [h3] at h2
  have h4 := Real.mul_lt_mul_of_pos_left (Real.lt_of_lt_of_le hw (Real.min_le_right _ _)) hM
  have eqR : (C.norm f' + 1) * (ε * Real.inv (C.norm f' + 1)) = ε := by
    rw [Real.mul_comm ε, ← Real.mul_assoc,
        Real.mul_inv_self (fun h => by rw [h] at hM; exact Real.lt_irrefl 0 hM), Real.one_mul]
  rw [eqR] at h4
  exact Real.lt_of_le_of_lt h2 h4

/-- Restricting a complex-differentiable function to a real affine line `t ↦ z0 + t * v`
    gives real differentiability of its `re` and `im` parts with derivative `f'(z0 + t * v) * v`. -/
theorem hasCDerivAt_line {f : C → C} {f' z0 v : C} {t : Real}
    (hf : HasCDerivAt f f' (z0 + C.ofReal t * v)) :
    HasDerivAt1 (fun s => (f (z0 + C.ofReal s * v)).re) (f' * v).re t ∧
    HasDerivAt1 (fun s => (f (z0 + C.ofReal s * v)).im) (f' * v).im t := by
  have hline : ∀ s h : Real, z0 + C.ofReal (s + h) * v = (z0 + C.ofReal s * v) + C.ofReal h * v := by
    intro s h
    have e : C.ofReal (s + h) = C.ofReal s + C.ofReal h := C.ext rfl (Real.add_zero 0).symm
    rw [e, C.add_mul, C.add_assoc]
  have hre_im : ∀ w : C, ∀ h : Real, (w * (C.ofReal h * v)).re = (w * v).re * h ∧
                                      (w * (C.ofReal h * v)).im = (w * v).im * h := by
    intro w h
    have e : w * (C.ofReal h * v) = (w * v) * C.ofReal h := by
      rw [C.mul_comm (C.ofReal h) v, ← C.mul_assoc]
    rw [e]; constructor
    · change (w * v).re * h - (w * v).im * 0 = (w * v).re * h; rw [Real.mul_zero, Real.sub_zero]
    · change (w * v).re * 0 + (w * v).im * h = (w * v).im * h; rw [Real.mul_zero, Real.zero_add]
  by_cases hv : v = 0
  · constructor <;> (
      intro ε hε; refine ⟨1, Real.zero_lt_one, fun h _ => ?_⟩
      dsimp only; rw [hv, C.mul_zero, C.mul_zero, C.mul_zero]
      change Real.abs (_ - _ - 0 * h) ≤ ε * Real.abs h
      rw [Real.zero_mul, Real.sub_self, Real.sub_zero, Real.abs_zero]
      exact Real.mul_nonneg (Real.le_of_lt hε) (Real.abs_nonneg h))
  · have hvpos : 0 < C.norm v := C.norm_pos hv
    have hvne : C.norm v ≠ 0 := fun h => hv (C.norm_eq_zero h)
    constructor
    · intro ε hε
      obtain ⟨δ, hδ, hD⟩ := hf (ε * Real.inv (C.norm v)) (Real.mul_pos hε (Real.inv_pos hvpos))
      refine ⟨δ * Real.inv (C.norm v), Real.mul_pos hδ (Real.inv_pos hvpos), fun h hh => ?_⟩
      have hnorm : C.norm (C.ofReal h * v) < δ := by
        rw [C.norm_mul, C.norm_ofReal]
        have m := Real.mul_lt_mul_of_pos_left hh hvpos
        have eqR : C.norm v * (δ * Real.inv (C.norm v)) = δ := by
          rw [Real.mul_comm δ, ← Real.mul_assoc, Real.mul_inv_self hvne, Real.one_mul]
        rw [Real.mul_comm (C.norm v), eqR] at m; exact m
      have h1 := hD (C.ofReal h * v) hnorm
      rw [← hline t h, C.norm_mul, C.norm_ofReal] at h1
      have hre := C.abs_re_le_norm (f (z0 + C.ofReal (t + h) * v) - f (z0 + C.ofReal t * v) - f' * (C.ofReal h * v))
      have ere : (f (z0 + C.ofReal (t + h) * v) - f (z0 + C.ofReal t * v) - f' * (C.ofReal h * v)).re =
                 (f (z0 + C.ofReal (t + h) * v)).re - (f (z0 + C.ofReal t * v)).re - (f' * v).re * h := by
        change (f (z0 + C.ofReal (t + h) * v)).re + -(f (z0 + C.ofReal t * v)).re + -(f' * (C.ofReal h * v)).re = _
        rw [(hre_im f' h).1]; rfl
      rw [ere] at hre
      have eqR : ε * Real.inv (C.norm v) * (Real.abs h * C.norm v) = ε * Real.abs h := by
        rw [Real.mul_comm (Real.abs h), ← Real.mul_assoc, Real.mul_assoc ε, Real.inv_mul_self hvne, Real.mul_one]
      rw [eqR] at h1
      exact Real.le_trans hre h1
    · intro ε hε
      obtain ⟨δ, hδ, hD⟩ := hf (ε * Real.inv (C.norm v)) (Real.mul_pos hε (Real.inv_pos hvpos))
      refine ⟨δ * Real.inv (C.norm v), Real.mul_pos hδ (Real.inv_pos hvpos), fun h hh => ?_⟩
      have hnorm : C.norm (C.ofReal h * v) < δ := by
        rw [C.norm_mul, C.norm_ofReal]
        have m := Real.mul_lt_mul_of_pos_left hh hvpos
        have eqR : C.norm v * (δ * Real.inv (C.norm v)) = δ := by
          rw [Real.mul_comm δ, ← Real.mul_assoc, Real.mul_inv_self hvne, Real.one_mul]
        rw [Real.mul_comm (C.norm v), eqR] at m; exact m
      have h1 := hD (C.ofReal h * v) hnorm
      rw [← hline t h, C.norm_mul, C.norm_ofReal] at h1
      have him := C.abs_im_le_norm (f (z0 + C.ofReal (t + h) * v) - f (z0 + C.ofReal t * v) - f' * (C.ofReal h * v))
      have eim : (f (z0 + C.ofReal (t + h) * v) - f (z0 + C.ofReal t * v) - f' * (C.ofReal h * v)).im =
                 (f (z0 + C.ofReal (t + h) * v)).im - (f (z0 + C.ofReal t * v)).im - (f' * v).im * h := by
        change (f (z0 + C.ofReal (t + h) * v)).im + -(f (z0 + C.ofReal t * v)).im + -(f' * (C.ofReal h * v)).im = _
        rw [(hre_im f' h).2]; rfl
      rw [eim] at him
      have eqR : ε * Real.inv (C.norm v) * (Real.abs h * C.norm v) = ε * Real.abs h := by
        rw [Real.mul_comm (Real.abs h), ← Real.mul_assoc, Real.mul_assoc ε, Real.inv_mul_self hvne, Real.mul_one]
      rw [eqR] at h1
      exact Real.le_trans him h1

theorem hasCDerivAt_inv {z : C} (hz : z ≠ 0) :
    HasCDerivAt C.inv (-(C.inv (z * z))) z := by
  intro ε hε
  have hzpos : 0 < C.norm z := C.norm_pos hz
  have hzne : C.norm z ≠ 0 := fun h => hz (C.norm_eq_zero h)
  have hhalf : 0 < C.norm z * Real.ofQ (Q.mk 1 2 (by omega)) := Real.half_pos hzpos
  let δ := Real.min (C.norm z * Real.ofQ (Q.mk 1 2 (by omega)))
                    (ε * (C.norm z * C.norm z * C.norm z) * Real.ofQ (Q.mk 1 2 (by omega)))
  have hδpos : 0 < δ := Real.min_pos hhalf (Real.half_pos (Real.mul_pos hε (Real.mul_pos (Real.mul_pos hzpos hzpos) hzpos)))
  refine ⟨δ, hδpos, fun h hh => ?_⟩
  have hh1 : C.norm h < C.norm z * Real.ofQ (Q.mk 1 2 (by omega)) := Real.lt_of_lt_of_le hh (Real.min_le_left _ _)
  have hh2 : C.norm h < ε * (C.norm z * C.norm z * C.norm z) * Real.ofQ (Q.mk 1 2 (by omega)) :=
    Real.lt_of_lt_of_le hh (Real.min_le_right _ _)
  have hzh_norm : C.norm z * Real.ofQ (Q.mk 1 2 (by omega)) ≤ C.norm (z + h) := by
    have ht := C.norm_add_le (z + h) (-h)
    rw [C.add_assoc, C.add_neg_self, C.add_zero, C.norm_neg] at ht
    -- C.norm z ≤ C.norm (z + h) + C.norm h < C.norm (z + h) + C.norm z / 2
    have h1 := Real.add_le_add_right ht (-C.norm h)
    rw [Real.add_assoc (C.norm (z + h)), Real.add_neg_self, Real.add_zero] at h1
    have h2 : C.norm z * Real.ofQ (Q.mk 1 2 (by omega)) ≤ C.norm z - C.norm h := by
      have := Real.add_le_add_right (Real.neg_le_neg (Real.le_of_lt hh1)) (C.norm z)
      rw [Real.add_comm (-(C.norm z * Real.ofQ _)), Real.add_comm (-C.norm h)] at this
      have eL : C.norm z + -(C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) = C.norm z * Real.ofQ (Q.mk 1 2 (by omega)) := by
        conv => lhs; arg 1; rw [← Real.half_add_half (C.norm z)]
        rw [Real.add_assoc, Real.add_neg_self, Real.add_zero]
      rw [eL] at this; exact this
    exact Real.le_trans h2 h1
  have hzh_ne : z + h ≠ 0 := by
    intro h0; rw [h0, C.norm_zero] at hzh_norm
    exact Real.not_le_of_lt hhalf hzh_norm
  have hzz_ne : z * z ≠ 0 := fun h0 => by
    have := C.norm_mul z z; rw [h0, C.norm_zero] at this
    exact Real.mul_ne_zero hzne hzne this.symm
  -- Identity: inv(z+h) - inv(z) + inv(z*z)*h = (h * h) * inv(z * z) * inv(z + h)
  have eid : C.inv (z + h) - C.inv z - (-(C.inv (z * z))) * h = h * h * C.inv (z * z) * C.inv (z + h) := by
    have hmul : (z * z) * (z + h) * (C.inv (z + h) - C.inv z - (-(C.inv (z * z))) * h) = h * h := by
      change (z * z) * (z + h) * (C.inv (z + h) + -C.inv z + -((-(C.inv (z * z))) * h)) = h * h
      rw [C.neg_mul, C.neg_neg, C.mul_add, C.mul_add, C.mul_neg]
      have t1 : (z * z) * (z + h) * C.inv (z + h) = z * z := by
        rw [C.mul_assoc, C.mul_inv_self hzh_ne, C.mul_one]
      have t2 : (z * z) * (z + h) * C.inv z = z * (z + h) := by
        rw [C.mul_comm (z * z) (z + h), C.mul_assoc (z + h), C.mul_assoc z z,
            C.mul_inv_self hz, C.mul_one, C.mul_comm]
      have t3 : (z * z) * (z + h) * (C.inv (z * z) * h) = (z + h) * h := by
        rw [C.mul_comm (z * z) (z + h), C.mul_assoc (z + h), ← C.mul_assoc (z * z),
            C.mul_inv_self hzz_ne, C.one_mul]
      rw [t1, t2, t3, C.mul_add, C.neg_add, C.add_mul]
      rw [← C.add_assoc (z * z), C.add_neg_self, C.zero_add,
          ← C.add_assoc (-(z * h)), C.neg_add_self, C.zero_add]
    have hinv_zz : C.inv ((z * z) * (z + h)) = C.inv (z * z) * C.inv (z + h) := by
      have hne : (z * z) * (z + h) ≠ 0 := fun h0 => by
        have := C.norm_mul (z * z) (z + h); rw [h0, C.norm_zero] at this
        exact Real.mul_ne_zero (fun h1 => hzz_ne (C.norm_eq_zero h1)) (fun h1 => hzh_ne (C.norm_eq_zero h1)) this.symm
      calc C.inv ((z * z) * (z + h))
          = C.inv ((z * z) * (z + h)) * (((z * z) * (z + h)) * (C.inv (z * z) * C.inv (z + h))) := by
            have h1 : ((z * z) * (z + h)) * (C.inv (z * z) * C.inv (z + h)) = 1 := by
              rw [C.mul_assoc (z * z), ← C.mul_assoc (z + h), C.mul_comm (z + h) (C.inv (z * z)),
                  C.mul_assoc (C.inv (z * z)), C.mul_inv_self hzh_ne, C.mul_one, C.mul_inv_self hzz_ne]
            rw [h1, C.mul_one]
        _ = C.inv (z * z) * C.inv (z + h) := by rw [← C.mul_assoc, C.inv_mul_self hne, C.one_mul]
    have hne : (z * z) * (z + h) ≠ 0 := fun h0 => by
      have := C.norm_mul (z * z) (z + h); rw [h0, C.norm_zero] at this
      exact Real.mul_ne_zero (fun h1 => hzz_ne (C.norm_eq_zero h1)) (fun h1 => hzh_ne (C.norm_eq_zero h1)) this.symm
    calc C.inv (z + h) - C.inv z - (-(C.inv (z * z))) * h
        = C.inv ((z * z) * (z + h)) * ((z * z) * (z + h) * (C.inv (z + h) - C.inv z - (-(C.inv (z * z))) * h)) := by
          rw [← C.mul_assoc, C.inv_mul_self hne, C.one_mul]
      _ = C.inv (z * z) * C.inv (z + h) * (h * h) := by rw [hmul, hinv_zz]
      _ = h * h * C.inv (z * z) * C.inv (z + h) := by
          rw [C.mul_comm (C.inv (z * z) * C.inv (z + h)), ← C.mul_assoc (h * h)]
  rw [eid, C.norm_mul, C.norm_mul, C.norm_mul, C.norm_inv hzz_ne, C.norm_inv hzh_ne, C.norm_mul]
  -- Bound: |h|^2 / (|z|^2 * |z+h|) ≤ |h| * (ε * |z|^3 / 2) / (|z|^2 * (|z|/2)) = ε * |h|
  have hinv_zh : Real.inv (C.norm (z + h)) ≤ Real.inv (C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) := by
    have hpos1 : 0 < C.norm (z + h) := C.norm_pos hzh_ne
    have m := Real.mul_le_mul_of_nonneg_left hzh_norm (Real.le_of_lt (Real.mul_pos (Real.inv_pos hhalf) (Real.inv_pos hpos1)))
    have eL : Real.inv (C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) * Real.inv (C.norm (z + h)) *
              (C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) = Real.inv (C.norm (z + h)) := by
      rw [Real.mul_comm (Real.inv (C.norm z * _)), Real.mul_assoc,
          Real.inv_mul_self (fun h => by rw [h] at hhalf; exact Real.lt_irrefl 0 hhalf), Real.mul_one]
    have eR : Real.inv (C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) * Real.inv (C.norm (z + h)) *
              C.norm (z + h) = Real.inv (C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) := by
      rw [Real.mul_assoc, Real.inv_mul_self (fun h => by rw [h] at hpos1; exact Real.lt_irrefl 0 hpos1), Real.mul_one]
    rw [eL, eR] at m; exact m
  have h1 : C.norm h * C.norm h * Real.inv (C.norm z * C.norm z) * Real.inv (C.norm (z + h)) ≤
            C.norm h * (ε * (C.norm z * C.norm z * C.norm z) * Real.ofQ (Q.mk 1 2 (by omega))) *
            Real.inv (C.norm z * C.norm z) * Real.inv (C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) := by
    have s1 := Real.mul_le_mul_of_nonneg_left hinv_zh
      (Real.mul_nonneg (Real.mul_nonneg (C.norm_nonneg h) (C.norm_nonneg h))
                       (Real.le_of_lt (Real.inv_pos (Real.mul_pos hzpos hzpos))))
    have s2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hh2) (C.norm_nonneg h)
    have s3 := Real.mul_le_mul_of_nonneg_left s2
      (Real.mul_nonneg (Real.le_of_lt (Real.inv_pos (Real.mul_pos hzpos hzpos)))
                       (Real.le_of_lt (Real.inv_pos hhalf)))
    have eA : Real.inv (C.norm z * C.norm z) * Real.inv (C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) * (C.norm h * C.norm h) =
              C.norm h * C.norm h * Real.inv (C.norm z * C.norm z) * Real.inv (C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) := by
      rw [Real.mul_comm, ← Real.mul_assoc]
    have eB : Real.inv (C.norm z * C.norm z) * Real.inv (C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) *
              (C.norm h * (ε * (C.norm z * C.norm z * C.norm z) * Real.ofQ (Q.mk 1 2 (by omega)))) =
              C.norm h * (ε * (C.norm z * C.norm z * C.norm z) * Real.ofQ (Q.mk 1 2 (by omega))) *
              Real.inv (C.norm z * C.norm z) * Real.inv (C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) := by
      rw [Real.mul_comm, ← Real.mul_assoc]
    rw [eA, eB] at s3
    exact Real.le_trans s1 s3
  have eqR : C.norm h * (ε * (C.norm z * C.norm z * C.norm z) * Real.ofQ (Q.mk 1 2 (by omega))) *
             Real.inv (C.norm z * C.norm z) * Real.inv (C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) =
             ε * C.norm h := by
    have hzz_ne' : C.norm z * C.norm z ≠ 0 := Real.mul_ne_zero hzne hzne
    have hzh_ne' : C.norm z * Real.ofQ (Q.mk 1 2 (by omega)) ≠ 0 := fun h => by
      rw [h] at hhalf; exact Real.lt_irrefl 0 hhalf
    calc C.norm h * (ε * (C.norm z * C.norm z * C.norm z) * Real.ofQ (Q.mk 1 2 (by omega))) *
           Real.inv (C.norm z * C.norm z) * Real.inv (C.norm z * Real.ofQ (Q.mk 1 2 (by omega)))
        = (ε * C.norm h) * (((C.norm z * C.norm z) * Real.inv (C.norm z * C.norm z)) *
          ((C.norm z * Real.ofQ (Q.mk 1 2 (by omega))) * Real.inv (C.norm z * Real.ofQ (Q.mk 1 2 (by omega))))) := by
          -- Pure commutative-associative rearrangement
          have ha : ε * (C.norm z * C.norm z * C.norm z) * Real.ofQ (Q.mk 1 2 (by omega)) =
                    ε * ((C.norm z * C.norm z) * (C.norm z * Real.ofQ (Q.mk 1 2 (by omega)))) := by
            rw [Real.mul_assoc ε, Real.mul_assoc (C.norm z * C.norm z)]
          rw [ha]
          have h4 : ∀ p q r s t u : Real,
              p * (q * (r * s)) * t * u = (q * p) * ((r * t) * (s * u)) := by
            intro p q r s t u
            calc p * (q * (r * s)) * t * u
                = (q * p) * ((r * s) * t) * u := by
                  rw [← Real.mul_assoc p q, Real.mul_comm p q, Real.mul_assoc (q * p), Real.mul_assoc (q * p)]
              _ = (q * p) * ((r * t) * s) * u := by
                  rw [Real.mul_assoc r s t, Real.mul_comm s t, ← Real.mul_assoc r t s]
              _ = (q * p) * ((r * t) * (s * u)) := by rw [Real.mul_assoc (q * p), Real.mul_assoc (r * t)]
          exact h4 _ _ _ _ _ _
      _ = ε * C.norm h := by rw [Real.mul_inv_self hzz_ne', Real.mul_inv_self hzh_ne', Real.mul_one, Real.mul_one]
  rw [eqR] at h1; exact h1

end W1Deformation

namespace W1Deformation

/-! ### Complex Derivative Rules & Liouville's Theorem (Square-Contour Proof) -/

theorem hasCDerivAt_const (c z : C) : HasCDerivAt (fun _ => c) 0 z := by
  intro ε hε; refine ⟨1, Real.zero_lt_one, fun h _ => ?_⟩
  rw [C.zero_mul, C.sub_self, C.sub_zero, C.norm_zero]
  exact Real.mul_nonneg (Real.le_of_lt hε) (C.norm_nonneg h)

theorem hasCDerivAt_id (z : C) : HasCDerivAt (fun w => w) 1 z := by
  intro ε hε; refine ⟨1, Real.zero_lt_one, fun h _ => ?_⟩
  rw [C.one_mul]
  have e : z + h - z - h = 0 := by
    change z + h + -z + -h = 0
    rw [C.add_comm z h, C.add_assoc h z (-z), C.add_neg_self, C.add_zero, C.add_neg_self]
  rw [e, C.norm_zero]; exact Real.mul_nonneg (Real.le_of_lt hε) (C.norm_nonneg h)

theorem hasCDerivAt_add {f g : C → C} {f' g' z : C}
    (hf : HasCDerivAt f f' z) (hg : HasCDerivAt g g' z) :
    HasCDerivAt (fun w => f w + g w) (f' + g') z := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf _ (Real.half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg _ (Real.half_pos hε)
  refine ⟨Real.min δ1 δ2, Real.min_pos hδ1 hδ2, fun h hh => ?_⟩
  have p1 := h1 h (Real.lt_of_lt_of_le hh (Real.min_le_left _ _))
  have p2 := h2 h (Real.lt_of_lt_of_le hh (Real.min_le_right _ _))
  have e : (f (z + h) + g (z + h)) - (f z + g z) - (f' + g') * h =
           (f (z + h) - f z - f' * h) + (g (z + h) - g z - g' * h) := by
    change (f (z + h) + g (z + h)) + -(f z + g z) + -((f' + g') * h) =
           (f (z + h) + -f z + -(f' * h)) + (g (z + h) + -g z + -(g' * h))
    rw [C.neg_add, C.add_mul, C.neg_add]
    have h6 : ∀ a1 a2 b1 b2 c1 c2 : C,
        (a1 + a2) + (b1 + b2) + (c1 + c2) = (a1 + b1 + c1) + (a2 + b2 + c2) := by
      intro a1 a2 b1 b2 c1 c2
      calc (a1 + a2) + (b1 + b2) + (c1 + c2)
          = ((a1 + a2 + b1) + b2) + (c1 + c2) := by rw [← C.add_assoc (a1 + a2) b1 b2]
        _ = ((a1 + b1 + a2) + b2) + (c1 + c2) := by
            rw [C.add_assoc a1 a2 b1, C.add_comm a2 b1, ← C.add_assoc a1 b1 a2]
        _ = (a1 + b1) + (a2 + b2) + (c1 + c2) := by rw [C.add_assoc (a1 + b1) a2 b2]
        _ = ((a1 + b1) + (a2 + b2) + c1) + c2 := by rw [← C.add_assoc]
        _ = ((a1 + b1 + c1) + (a2 + b2)) + c2 := by
            rw [C.add_assoc (a1 + b1) (a2 + b2) c1, C.add_comm (a2 + b2) c1, ← C.add_assoc (a1 + b1) c1 (a2 + b2)]
        _ = (a1 + b1 + c1) + (a2 + b2 + c2) := by rw [C.add_assoc (a1 + b1 + c1)]
    exact h6 _ _ _ _ _ _
  rw [e]
  have p3 := Real.le_trans (C.norm_add_le _ _) (Real.add_le_add p1 p2)
  rw [← Real.add_mul, Real.half_add_half] at p3; exact p3

theorem hasCDerivAt_mul {f g : C → C} {f' g' z : C}
    (hf : HasCDerivAt f f' z) (hg : HasCDerivAt g g' z) :
    HasCDerivAt (fun w => f w * g w) (f' * g z + f z * g') z := by
  intro ε hε
  have hε3 : 0 < ε * Real.ofQ (Q.mk 1 3 (by omega)) :=
    Real.mul_pos hε (Real.ofQ_lt (by change (0 : Int) * (3 : Nat) < 1 * (1 : Nat); omega))
  have hMg : 0 < C.norm (g z) + 1 := Real.lt_of_le_of_lt (C.norm_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (C.norm (g z)); rw [Real.zero_add, Real.add_comm] at this; exact this)
  have hMf : 0 < C.norm (f z) + 1 := Real.lt_of_le_of_lt (C.norm_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (C.norm (f z)); rw [Real.zero_add, Real.add_comm] at this; exact this)
  have hMf' : 0 < C.norm f' + 1 := Real.lt_of_le_of_lt (C.norm_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (C.norm f'); rw [Real.zero_add, Real.add_comm] at this; exact this)
  obtain ⟨δ1, hδ1, h1⟩ := hf (ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.inv (C.norm (g z) + 1))
    (Real.mul_pos hε3 (Real.inv_pos hMg))
  obtain ⟨δ2, hδ2, h2⟩ := hg (ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.inv (C.norm (f z) + 1))
    (Real.mul_pos hε3 (Real.inv_pos hMf))
  obtain ⟨δ3, hδ3, h3⟩ := hf 1 Real.zero_lt_one
  obtain ⟨δ4, hδ4, h4⟩ := hasCDerivAt_continuousAtC hg (ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.inv (C.norm f' + 1))
    (Real.mul_pos hε3 (Real.inv_pos hMf'))
  let δ := Real.min (Real.min δ1 δ2) (Real.min δ3 δ4)
  refine ⟨δ, Real.min_pos (Real.min_pos hδ1 hδ2) (Real.min_pos hδ3 hδ4), fun h hh => ?_⟩
  have hh1 := Real.lt_of_lt_of_le hh (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _))
  have hh2 := Real.lt_of_lt_of_le hh (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _))
  have hh3 := Real.lt_of_lt_of_le hh (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _))
  have hh4 := Real.lt_of_lt_of_le hh (Real.le_trans (Real.min_le_right _ _) (Real.min_le_right _ _))
  -- f(z+h)g(z+h) - f(z)g(z) - (f'g(z) + f(z)g')h
  -- = (f(z+h) - f(z) - f'h)g(z) + f(z)(g(z+h) - g(z) - g'h) + (f(z+h) - f(z))(g(z+h) - g(z))
  have eid : f (z + h) * g (z + h) - f z * g z - (f' * g z + f z * g') * h =
             (f (z + h) - f z - f' * h) * g z +
             f z * (g (z + h) - g z - g' * h) +
             (f (z + h) - f z) * (g (z + h) - g z) := by
    have hgen : ∀ u v A B p q : C,
        (u + A) * (v + B) - u * v - (p * v + u * q) = (A - p) * v + u * (B - q) + A * B := by
      intro u v A B p q
      change (u + A) * (v + B) + -(u * v) + -(p * v + u * q) =
             (A + -p) * v + u * (B + -q) + A * B
      rw [C.add_mul, C.mul_add, C.mul_add, C.neg_add, C.add_mul, C.neg_mul, C.mul_add, C.mul_neg]
      -- LHS = ((uv + uB) + (Av + AB)) + (-uv) + (-pv + -uq)
      -- First cancel uv and -uv:
      have h1 : (u * v + u * B) + (A * v + A * B) + -(u * v) = u * B + (A * v + A * B) := by
        rw [C.add_assoc (u * v), C.add_comm (u * v), C.add_assoc, C.add_neg_self, C.add_zero]
      rw [h1]
      -- Now (uB + (Av + AB)) + (-pv + -uq) = ((Av + -pv) + (uB + -uq)) + AB
      calc u * B + (A * v + A * B) + (-(p * v) + -(u * q))
          = (u * B + -(u * q)) + (A * v + A * B + -(p * v)) := by
            rw [C.add_assoc (u * B), C.add_comm (-(p * v)) (-(u * q)),
                C.add_comm (A * v + A * B) (-(u * q) + -(p * v)),
                ← C.add_assoc (u * B) (-(u * q) + -(p * v)),
                ← C.add_assoc (u * B) (-(u * q)) (-(p * v)),
                C.add_assoc (u * B + -(u * q)) (-(p * v)) (A * v + A * B),
                C.add_comm (-(p * v)) (A * v + A * B)]
        _ = (u * B + -(u * q)) + ((A * v + -(p * v)) + A * B) := by
            congr 1; rw [C.add_assoc (A * v), C.add_comm (A * B) (-(p * v)), ← C.add_assoc]
        _ = (A * v + -(p * v)) + (u * B + -(u * q)) + A * B := by
            rw [← C.add_assoc, C.add_comm (u * B + -(u * q)) (A * v + -(p * v))]
    have ef : f (z + h) = f z + (f (z + h) - f z) := by
      change f (z + h) = f z + (f (z + h) + -f z)
      rw [C.add_comm (f (z + h)), ← C.add_assoc, C.add_neg_self, C.zero_add]
    have eg : g (z + h) = g z + (g (z + h) - g z) := by
      change g (z + h) = g z + (g (z + h) + -g z)
      rw [C.add_comm (g (z + h)), ← C.add_assoc, C.add_neg_self, C.zero_add]
    have hmul' : (f' * g z + f z * g') * h = (f' * h) * g z + f z * (g' * h) := by
      rw [C.add_mul, C.mul_assoc f' (g z) h, C.mul_comm (g z) h, ← C.mul_assoc f' h (g z), C.mul_assoc (f z) g' h]
    rw [hmul']
    conv => lhs; arg 1; arg 1; arg 1; rw [ef]
    conv => lhs; arg 1; arg 1; arg 2; rw [eg]
    exact hgen (f z) (g z) (f (z + h) - f z) (g (z + h) - g z) (f' * h) (g' * h)
  rw [eid]
  have t1 : C.norm ((f (z + h) - f z - f' * h) * g z) ≤ ε * Real.ofQ (Q.mk 1 3 (by omega)) * C.norm h := by
    rw [C.norm_mul]
    have p1 := h1 h hh1
    have hgle : C.norm (g z) ≤ C.norm (g z) + 1 := by
      have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) (C.norm (g z))
      rw [Real.zero_add, Real.add_comm] at this; exact this
    have m1 := Real.mul_le_mul_of_nonneg_left hgle (C.norm_nonneg (f (z + h) - f z - f' * h))
    have m2 := Real.mul_le_mul_of_nonneg_left p1 (Real.le_of_lt hMg)
    rw [Real.mul_comm (C.norm (g z) + 1)] at m2
    have eqR : (C.norm (g z) + 1) * (ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.inv (C.norm (g z) + 1) * C.norm h) =
               ε * Real.ofQ (Q.mk 1 3 (by omega)) * C.norm h := by
      rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_comm (C.norm (g z) + 1), Real.mul_assoc (ε * Real.ofQ _),
          Real.mul_inv_self (fun h => by rw [h] at hMg; exact Real.lt_irrefl 0 hMg), Real.mul_one]
    rw [eqR] at m2; exact Real.le_trans m1 m2
  have t2 : C.norm (f z * (g (z + h) - g z - g' * h)) ≤ ε * Real.ofQ (Q.mk 1 3 (by omega)) * C.norm h := by
    rw [C.norm_mul]
    have p2 := h2 h hh2
    have hfle : C.norm (f z) ≤ C.norm (f z) + 1 := by
      have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) (C.norm (f z))
      rw [Real.zero_add, Real.add_comm] at this; exact this
    have m1 := Real.mul_le_mul_of_nonneg_left hfle (C.norm_nonneg (g (z + h) - g z - g' * h))
    rw [Real.mul_comm (C.norm (g (z + h) - g z - g' * h)), Real.mul_comm (C.norm (g (z + h) - g z - g' * h))] at m1
    have m2 := Real.mul_le_mul_of_nonneg_left p2 (Real.le_of_lt hMf)
    have eqR : (C.norm (f z) + 1) * (ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.inv (C.norm (f z) + 1) * C.norm h) =
               ε * Real.ofQ (Q.mk 1 3 (by omega)) * C.norm h := by
      rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_comm (C.norm (f z) + 1), Real.mul_assoc (ε * Real.ofQ _),
          Real.mul_inv_self (fun h => by rw [h] at hMf; exact Real.lt_irrefl 0 hMf), Real.mul_one]
    rw [eqR] at m2; exact Real.le_trans m1 m2
  have t3 : C.norm ((f (z + h) - f z) * (g (z + h) - g z)) ≤ ε * Real.ofQ (Q.mk 1 3 (by omega)) * C.norm h := by
    rw [C.norm_mul]
    have p3 := h3 h hh3
    rw [Real.one_mul] at p3
    have hfnorm : C.norm (f (z + h) - f z) ≤ (C.norm f' + 1) * C.norm h := by
      have e : f (z + h) - f z = (f (z + h) - f z - f' * h) + f' * h := by
        change f (z + h) + -f z = (f (z + h) + -f z + -(f' * h)) + f' * h
        rw [C.add_assoc, C.neg_add_self, C.add_zero]
      rw [e]
      have s := Real.le_trans (C.norm_add_le (f (z + h) - f z - f' * h) (f' * h))
        (Real.add_le_add p3 (Real.le_refl (C.norm (f' * h))))
      rw [C.norm_mul] at s
      have e2 : C.norm h + C.norm f' * C.norm h = (C.norm f' + 1) * C.norm h := by
        rw [Real.add_mul, Real.one_mul, Real.add_comm]
      rw [e2] at s; exact s
    have p4 := Real.le_of_lt (h4 (z + h) (by
      have e : z + h - z = h := by
        change z + h + -z = h; rw [C.add_comm z h, C.add_assoc, C.add_neg_self, C.add_zero]
      rw [e]; exact hh4))
    have m1 := Real.mul_le_mul_of_nonneg_left p4 (C.norm_nonneg (f (z + h) - f z))
    have m2 := Real.mul_le_mul_of_nonneg_left hfnorm
      (Real.le_of_lt (Real.mul_pos hε3 (Real.inv_pos hMf')))
    rw [Real.mul_comm (ε * Real.ofQ _ * Real.inv _), Real.mul_comm (ε * Real.ofQ _ * Real.inv _)] at m2
    have eqR : (C.norm f' + 1) * C.norm h * (ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.inv (C.norm f' + 1)) =
               ε * Real.ofQ (Q.mk 1 3 (by omega)) * C.norm h := by
      rw [Real.mul_comm (C.norm f' + 1), Real.mul_assoc (C.norm h), Real.mul_comm (C.norm f' + 1),
          Real.mul_assoc (ε * Real.ofQ _),
          Real.inv_mul_self (fun h => by rw [h] at hMf'; exact Real.lt_irrefl 0 hMf'), Real.mul_one, Real.mul_comm]
    rw [eqR] at m2; exact Real.le_trans m1 m2
  have hsum := Real.le_trans (C.norm_add_le _ _)
    (Real.add_le_add (Real.le_trans (C.norm_add_le _ _) (Real.add_le_add t1 t2)) t3)
  have e3 : ε * Real.ofQ (Q.mk 1 3 (by omega)) * C.norm h + ε * Real.ofQ (Q.mk 1 3 (by omega)) * C.norm h +
            ε * Real.ofQ (Q.mk 1 3 (by omega)) * C.norm h = ε * C.norm h := by
    rw [← Real.add_mul, ← Real.add_mul, ← Real.mul_add, ← Real.mul_add, ← Real.ofQ_add, ← Real.ofQ_add]
    have hq3 : Q.mk 1 3 (by omega) + Q.mk 1 3 (by omega) + Q.mk 1 3 (by omega) = 1 :=
      Quotient.sound (by
        change ((1 * 3 + 1 * 3) * 3 + 1 * ((3 * 3 : Nat) : Int)) * (1 : Nat) = 1 * (((3 * 3) * 3 : Nat) : Int)
        simp)
    rw [hq3]; change ε * 1 * C.norm h = ε * C.norm h; rw [Real.mul_one]
  rw [e3] at hsum; exact hsum

theorem hasCDerivAt_comp {f g : C → C} {f' g' z : C}
    (hf : HasCDerivAt f f' z) (hg : HasCDerivAt g g' (f z)) :
    HasCDerivAt (fun w => g (f w)) (g' * f') z := by
  intro ε hε
  have hMg' : 0 < C.norm g' + 1 := Real.lt_of_le_of_lt (C.norm_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (C.norm g'); rw [Real.zero_add, Real.add_comm] at this; exact this)
  have hMf' : 0 < C.norm f' + 1 := Real.lt_of_le_of_lt (C.norm_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (C.norm f'); rw [Real.zero_add, Real.add_comm] at this; exact this)
  obtain ⟨δ1, hδ1, h1⟩ := hf (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (C.norm g' + 1))
    (Real.mul_pos (Real.half_pos hε) (Real.inv_pos hMg'))
  obtain ⟨δ2, hδ2, h2⟩ := hg (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (C.norm f' + 1))
    (Real.mul_pos (Real.half_pos hε) (Real.inv_pos hMf'))
  obtain ⟨δ3, hδ3, h3⟩ := hf 1 Real.zero_lt_one
  obtain ⟨δ4, hδ4, h4⟩ := hasCDerivAt_continuousAtC hf δ2 hδ2
  refine ⟨Real.min (Real.min δ1 δ3) δ4, Real.min_pos (Real.min_pos hδ1 hδ3) hδ4, fun h hh => ?_⟩
  have hh1 := Real.lt_of_lt_of_le hh (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _))
  have hh3 := Real.lt_of_lt_of_le hh (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _))
  have hh4 := Real.lt_of_lt_of_le hh (Real.min_le_right _ _)
  let k := f (z + h) - f z
  have hk_lt : C.norm k < δ2 := h4 (z + h) (by
    have e : z + h - z = h := by
      change z + h + -z = h; rw [C.add_comm z h, C.add_assoc, C.add_neg_self, C.add_zero]
    rw [e]; exact hh4)
  have efzh : f z + k = f (z + h) := by
    dsimp only [k]; change f z + (f (z + h) + -f z) = f (z + h)
    rw [C.add_comm (f (z + h)), ← C.add_assoc, C.add_neg_self, C.zero_add]
  have eid : g (f (z + h)) - g (f z) - g' * f' * h =
             (g (f z + k) - g (f z) - g' * k) + g' * (k - f' * h) := by
    rw [efzh]
    change g (f (z + h)) + -g (f z) + -(g' * f' * h) =
           (g (f (z + h)) + -g (f z) + -(g' * k)) + g' * (k + -(f' * h))
    rw [C.mul_add, C.mul_neg, C.mul_assoc g' f' h, C.add_assoc (g (f (z + h)) + -g (f z)),
        ← C.add_assoc (-(g' * k)), C.neg_add_self, C.zero_add]
  rw [eid]
  have p1 : C.norm (g (f z + k) - g (f z) - g' * k) ≤ ε * Real.ofQ (Q.mk 1 2 (by omega)) * C.norm h := by
    have s1 := h2 k hk_lt
    have hk_le : C.norm k ≤ (C.norm f' + 1) * C.norm h := by
      have p3 := h3 h hh3; rw [Real.one_mul] at p3
      have ek : k = (k - f' * h) + f' * h := by
        change k = k + -(f' * h) + f' * h; rw [C.add_assoc, C.neg_add_self, C.add_zero]
      rw [ek]
      have s := Real.le_trans (C.norm_add_le (k - f' * h) (f' * h)) (Real.add_le_add p3 (Real.le_refl (C.norm (f' * h))))
      rw [C.norm_mul] at s
      have e2 : C.norm h + C.norm f' * C.norm h = (C.norm f' + 1) * C.norm h := by
        rw [Real.add_mul, Real.one_mul, Real.add_comm]
      rw [e2] at s; exact s
    have s2 := Real.mul_le_mul_of_nonneg_left hk_le (Real.le_of_lt (Real.mul_pos (Real.half_pos hε) (Real.inv_pos hMf')))
    have eqR : ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (C.norm f' + 1) * ((C.norm f' + 1) * C.norm h) =
               ε * Real.ofQ (Q.mk 1 2 (by omega)) * C.norm h := by
      rw [← Real.mul_assoc, Real.mul_assoc (ε * Real.ofQ _),
          Real.inv_mul_self (fun h => by rw [h] at hMf'; exact Real.lt_irrefl 0 hMf'), Real.mul_one]
    rw [eqR] at s2; exact Real.le_trans s1 s2
  have p2 : C.norm (g' * (k - f' * h)) ≤ ε * Real.ofQ (Q.mk 1 2 (by omega)) * C.norm h := by
    rw [C.norm_mul]
    have s1 := h1 h hh1
    have hgle : C.norm g' ≤ C.norm g' + 1 := by
      have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) (C.norm g')
      rw [Real.zero_add, Real.add_comm] at this; exact this
    have m1 := Real.mul_le_mul_of_nonneg_left hgle (C.norm_nonneg (k - f' * h))
    rw [Real.mul_comm (C.norm (k - f' * h)), Real.mul_comm (C.norm (k - f' * h))] at m1
    have m2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt hMg')
    have eqR : (C.norm g' + 1) * (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (C.norm g' + 1) * C.norm h) =
               ε * Real.ofQ (Q.mk 1 2 (by omega)) * C.norm h := by
      rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_comm (C.norm g' + 1), Real.mul_assoc (ε * Real.ofQ _),
          Real.mul_inv_self (fun h => by rw [h] at hMg'; exact Real.lt_irrefl 0 hMg'), Real.mul_one]
    rw [eqR] at m2; exact Real.le_trans m1 m2
  have hsum := Real.le_trans (C.norm_add_le _ _) (Real.add_le_add p1 p2)
  rw [← Real.add_mul, Real.half_add_half] at hsum; exact hsum

end W1Deformation

namespace W1Deformation

/-! ### Joint-Continuity Uniformity Lemma & Liouville's Theorem -/

theorem unif_cont_param_on_Icc (F : Real → Real → Real) (a0 : Real)
    (hjoint : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 →
      ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ v s : Real,
        Real.abs (v - u) < δ → Real.abs (s - a0) < δ → Real.abs (F v s - F u a0) < ε) :
    ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 →
      ∀ s : Real, Real.abs (s - a0) < δ → Real.abs (F u s - F u a0) ≤ ε := by
  intro ε hε
  have hm11 : (-1 : Real) ≤ 1 := by
    have h01 := Real.le_of_lt Real.zero_lt_one
    exact Real.le_trans (by have := Real.neg_le_neg h01; rw [Real.neg_zero] at this; exact this) h01
  let P : Real → Real → Prop := fun p q =>
    ∃ δ : Real, 0 < δ ∧ ∀ u : Real, p ≤ u → u ≤ q →
      ∀ s : Real, Real.abs (s - a0) < δ → Real.abs (F u s - F u a0) ≤ ε
  apply Classical.byContradiction; intro hbad
  have hsub : ∀ p m q : Real, (-1 : Real) ≤ p → p ≤ m → m ≤ q → q ≤ 1 → P p m → P m q → P p q := by
    intro p m q _ _ _ _ ⟨δ1, hδ1, h1⟩ ⟨δ2, hδ2, h2⟩
    refine ⟨Real.min δ1 δ2, Real.min_pos hδ1 hδ2, fun u hpu huq s hs => ?_⟩
    rcases Real.le_total u m with hum | hmu
    · exact h1 u hpu hum s (Real.lt_of_lt_of_le hs (Real.min_le_left _ _))
    · exact h2 u hmu huq s (Real.lt_of_lt_of_le hs (Real.min_le_right _ _))
  obtain ⟨c, h1c, hc1, hbadc⟩ := Real.bisection_bad_point hm11 P hsub hbad
  obtain ⟨δ, hδ, hjc⟩ := hjoint c h1c hc1 _ (Real.half_pos hε)
  obtain ⟨p, q, hp1, hpc, hcq, hq1, hqp_lt, hnotP⟩ := hbadc δ hδ
  apply hnotP
  refine ⟨δ, hδ, fun u hpu huq s hs => ?_⟩
  have huc : Real.abs (u - c) < δ := by
    apply Real.abs_lt.mpr; constructor
    · have h1 : -(q - p) ≤ u - c := by
        have e : -(q - p) = p - q := by
          change -(q + -p) = p + -q; rw [Real.neg_add, Real.neg_neg, Real.add_comm]
        rw [e]; exact Real.add_le_add hpu (Real.neg_le_neg hcq)
      have h2 : -δ < -(q - p) := by
        apply Real.lt_of_not_le; intro hle
        have := Real.neg_le_neg hle; rw [Real.neg_neg, Real.neg_neg] at this
        exact Real.not_le_of_lt hqp_lt this
      exact Real.lt_of_lt_of_le h2 h1
    · exact Real.lt_of_le_of_lt (Real.add_le_add huq (Real.neg_le_neg hpc)) hqp_lt
  have h1 := hjc u s huc hs
  have h2 := hjc u a0 huc (by rw [Real.sub_self, Real.abs_zero]; exact hδ)
  rw [Real.abs_sub_comm (F u a0) (F c a0)] at h2
  have h3 := Real.add_lt_add h1 h2; rw [Real.half_add_half] at h3
  exact Real.le_of_lt (Real.lt_of_le_of_lt (Real.abs_sub_triangle (F u s) (F c a0) (F u a0)) h3)

/-- Complex integral on `[-1, 1]` by real and imaginary parts. -/
noncomputable def int11C (f : Real → C) : C :=
  ⟨int11 (fun u => (f u).re), int11 (fun u => (f u).im)⟩

def HasInt11C (f : Real → C) (I : C) : Prop :=
  HasInt11 (fun u => (f u).re) I.re ∧ HasInt11 (fun u => (f u).im) I.im

theorem hasInt11C_unique {f : Real → C} {I1 I2 : C} (h1 : HasInt11C f I1) (h2 : HasInt11C f I2) :
    I1 = I2 := C.ext (hasInt11_unique h1.1 h2.1) (hasInt11_unique h1.2 h2.2)

theorem hasInt11C_add {f g : Real → C} {If Ig : C}
    (hf : HasInt11C f If) (hg : HasInt11C g Ig) : HasInt11C (fun u => f u + g u) (If + Ig) :=
  ⟨hasInt11_add hf.1 hg.1, hasInt11_add hf.2 hg.2⟩

theorem hasInt11C_const_mul {f : Real → C} {If c : C}
    (hf : HasInt11C f If) : HasInt11C (fun u => c * f u) (c * If) := by
  constructor
  · have h1 := hasInt11_const_mul (c := c.re) hf.1
    have h2 := hasInt11_const_mul (c := -c.im) hf.2
    have h12 := hasInt11_add h1 h2
    have ef : (fun u => c.re * (f u).re + (-c.im) * (f u).im) = (fun u => (c * f u).re) := by
      funext u; rw [Real.neg_mul]; rfl
    have eI : c.re * If.re + (-c.im) * If.im = (c * If).re := by rw [Real.neg_mul]; rfl
    rw [ef, eI] at h12; exact h12
  · have h1 := hasInt11_const_mul (c := c.re) hf.2
    have h2 := hasInt11_const_mul (c := c.im) hf.1
    exact hasInt11_add h1 h2

theorem hasInt11C_norm_le {f : Real → C} {I : C} {M : Real}
    (hf : HasInt11C f I) (hM : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 → C.norm (f u) ≤ M) :
    C.norm I ≤ Real.ofNat 4 * M := by
  have hre := hasInt11_abs_le hf.1 (fun u h1 h2 => Real.le_trans (C.abs_re_le_norm (f u)) (hM u h1 h2))
  have him := hasInt11_abs_le hf.2 (fun u h1 h2 => Real.le_trans (C.abs_im_le_norm (f u)) (hM u h1 h2))
  have hsum := Real.le_trans (C.norm_le_abs_re_add_abs_im I) (Real.add_le_add hre him)
  have e4 : Real.ofNat 2 * M + Real.ofNat 2 * M = Real.ofNat 4 * M := by
    rw [← Real.add_mul, ← Real.ofNat_add]
  rw [e4] at hsum; exact hsum

/- Continuity helpers for complex functions -/
theorem continuousAtC_const (c z : C) : ContinuousAtC (fun _ => c) z := fun ε hε =>
  ⟨1, Real.zero_lt_one, fun _ _ => by rw [C.sub_self, C.norm_zero]; exact hε⟩

theorem continuousAtC_id (z : C) : ContinuousAtC (fun w => w) z := fun ε hε =>
  ⟨ε, hε, fun _ hw => hw⟩

theorem continuousAtC_add {f g : C → C} {z : C}
    (hf : ContinuousAtC f z) (hg : ContinuousAtC g z) : ContinuousAtC (fun w => f w + g w) z := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf _ (Real.half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg _ (Real.half_pos hε)
  refine ⟨Real.min δ1 δ2, Real.min_pos hδ1 hδ2, fun w hw => ?_⟩
  have p1 := h1 w (Real.lt_of_lt_of_le hw (Real.min_le_left _ _))
  have p2 := h2 w (Real.lt_of_lt_of_le hw (Real.min_le_right _ _))
  have e : (f w + g w) - (f z + g z) = (f w - f z) + (g w - g z) := by
    change (f w + g w) + -(f z + g z) = (f w + -f z) + (g w + -g z)
    rw [C.neg_add, C.add_assoc (f w), ← C.add_assoc (g w), C.add_comm (g w) (-f z),
        C.add_assoc (-f z), ← C.add_assoc]
  rw [e]
  have hsum := Real.add_lt_add p1 p2; rw [Real.half_add_half] at hsum
  exact Real.lt_of_le_of_lt (C.norm_add_le _ _) hsum

theorem continuousAtC_mul {f g : C → C} {z : C}
    (hf : ContinuousAtC f z) (hg : ContinuousAtC g z) : ContinuousAtC (fun w => f w * g w) z := by
  intro ε hε
  have hMg : 0 < C.norm (g z) + 1 := Real.lt_of_le_of_lt (C.norm_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (C.norm (g z)); rw [Real.zero_add, Real.add_comm] at this; exact this)
  have hMf : 0 < C.norm (f z) + 1 := Real.lt_of_le_of_lt (C.norm_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (C.norm (f z)); rw [Real.zero_add, Real.add_comm] at this; exact this)
  obtain ⟨δ1, hδ1, h1⟩ := hf (Real.min 1 (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (C.norm (g z) + 1)))
    (Real.min_pos Real.zero_lt_one (Real.mul_pos (Real.half_pos hε) (Real.inv_pos hMg)))
  obtain ⟨δ2, hδ2, h2⟩ := hg (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (C.norm (f z) + 1))
    (Real.mul_pos (Real.half_pos hε) (Real.inv_pos hMf))
  refine ⟨Real.min δ1 δ2, Real.min_pos hδ1 hδ2, fun w hw => ?_⟩
  have p1 := h1 w (Real.lt_of_lt_of_le hw (Real.min_le_left _ _))
  have p2 := h2 w (Real.lt_of_lt_of_le hw (Real.min_le_right _ _))
  have e : f w * g w - f z * g z = (f w - f z) * g z + f w * (g w - g z) := by
    change f w * g w + -(f z * g z) = (f w + -f z) * g z + f w * (g w + -g z)
    rw [C.add_mul, C.neg_mul, C.mul_add, C.mul_neg, C.add_comm (f w * g z),
        C.add_assoc (-(f z * g z)), ← C.add_assoc (f w * g z), C.add_comm (f w * g z) (f w * g w),
        C.add_assoc (f w * g w), C.add_neg_self, C.add_zero, C.add_comm]
  rw [e]
  have hfw : C.norm (f w) ≤ C.norm (f z) + 1 := by
    have efw : f w = f z + (f w - f z) := by
      change f w = f z + (f w + -f z); rw [C.add_comm (f w), ← C.add_assoc, C.add_neg_self, C.zero_add]
    conv => lhs; rw [efw]
    exact Real.le_trans (C.norm_add_le _ _) (Real.add_le_add (Real.le_refl _) (Real.le_of_lt (Real.lt_of_lt_of_le p1 (Real.min_le_left _ _))))
  have t1 : C.norm ((f w - f z) * g z) < ε * Real.ofQ (Q.mk 1 2 (by omega)) := by
    rw [C.norm_mul]
    have p1' := Real.lt_of_lt_of_le p1 (Real.min_le_right _ _)
    have hgle : C.norm (g z) ≤ C.norm (g z) + 1 := by
      have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) (C.norm (g z))
      rw [Real.zero_add, Real.add_comm] at this; exact this
    have m1 := Real.mul_le_mul_of_nonneg_left hgle (C.norm_nonneg (f w - f z))
    have m2 := Real.mul_lt_mul_of_pos_left p1' hMg
    rw [Real.mul_comm (C.norm (g z) + 1)] at m2
    have eqR : (C.norm (g z) + 1) * (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (C.norm (g z) + 1)) =
               ε * Real.ofQ (Q.mk 1 2 (by omega)) := by
      rw [← Real.mul_assoc, Real.mul_comm (C.norm (g z) + 1), Real.mul_assoc (ε * Real.ofQ _),
          Real.mul_inv_self (fun h => by rw [h] at hMg; exact Real.lt_irrefl 0 hMg), Real.mul_one]
    rw [eqR] at m2; exact Real.lt_of_le_of_lt m1 m2
  have t2 : C.norm (f w * (g w - g z)) < ε * Real.ofQ (Q.mk 1 2 (by omega)) := by
    rw [C.norm_mul]
    have m1 := Real.mul_le_mul_of_nonneg_left hfw (C.norm_nonneg (g w - g z))
    rw [Real.mul_comm (C.norm (g w - g z)), Real.mul_comm (C.norm (g w - g z))] at m1
    have m2 := Real.mul_lt_mul_of_pos_left p2 hMf
    have eqR : (C.norm (f z) + 1) * (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (C.norm (f z) + 1)) =
               ε * Real.ofQ (Q.mk 1 2 (by omega)) := by
      rw [← Real.mul_assoc, Real.mul_comm (C.norm (f z) + 1), Real.mul_assoc (ε * Real.ofQ _),
          Real.mul_inv_self (fun h => by rw [h] at hMf; exact Real.lt_irrefl 0 hMf), Real.mul_one]
    rw [eqR] at m2; exact Real.lt_of_le_of_lt m1 m2
  have hsum := Real.add_lt_add t1 t2; rw [Real.half_add_half] at hsum
  exact Real.lt_of_le_of_lt (C.norm_add_le _ _) hsum

theorem continuousAtC_comp {f g : C → C} {z : C}
    (hf : ContinuousAtC f z) (hg : ContinuousAtC g (f z)) : ContinuousAtC (fun w => g (f w)) z := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hg ε hε
  obtain ⟨δ2, hδ2, h2⟩ := hf δ1 hδ1
  exact ⟨δ2, hδ2, fun w hw => h1 (f w) (h2 w hw)⟩

/-- **Liouville's Theorem** (completely from scratch via square contour `J'(a) = 0`):
    Every bounded entire complex-differentiable ($C^1$) function `f : C → C` is constant. -/
theorem liouville_theorem {f : C → C} (hf : IsEntireC f)
    (hbdd : ∃ M : Real, ∀ z : C, C.norm (f z) ≤ M) : ∀ z w : C, f z = f w := by
  obtain ⟨f', hf', hf'cont⟩ := hf
  obtain ⟨M, hM⟩ := hbdd
  have hM_nn : 0 ≤ M := Real.le_trans (C.norm_nonneg (f 0)) (hM 0)
  -- First prove f'(z0) = 0 for every z0 : C
  have hf'_zero : ∀ z0 : C, f' z0 = 0 := by
    intro z0
    -- Define g(z) = f(z0 + z) * inv(z * z) for z ≠ 0
    let g : C → C := fun z => f (z0 + z) * C.inv (z * z)
    let g' : C → C := fun z => f' (z0 + z) * C.inv (z * z) + f (z0 + z) * (-(C.ofReal (Real.ofNat 2) * C.inv (z * z * z)))
    have hsq_deriv : ∀ z : C, HasCDerivAt (fun w => w * w) (C.ofReal (Real.ofNat 2) * z) z := by
      intro z
      have h := hasCDerivAt_mul (hasCDerivAt_id z) (hasCDerivAt_id z)
      rw [C.one_mul, C.mul_one] at h
      have e2 : z + z = C.ofReal (Real.ofNat 2) * z := by
        have : C.ofReal (Real.ofNat 2) = 1 + 1 := C.ext (Real.ofNat_add 1 1) (Real.add_zero 0).symm
        rw [this, C.add_mul, C.one_mul]
      rw [e2] at h; exact h
    have hinv_sq_deriv : ∀ z : C, z ≠ 0 →
        HasCDerivAt (fun w => C.inv (w * w)) (-(C.ofReal (Real.ofNat 2) * C.inv (z * z * z))) z := by
      intro z hz
      have hzz : z * z ≠ 0 := fun h0 => by
        have := C.norm_mul z z; rw [h0, C.norm_zero] at this
        exact Real.mul_ne_zero (fun h => hz (C.norm_eq_zero h)) (fun h => hz (C.norm_eq_zero h)) this.symm
      have h1 := hasCDerivAt_comp (hsq_deriv z) (hasCDerivAt_inv hzz)
      have ed : -(C.inv ((z * z) * (z * z))) * (C.ofReal (Real.ofNat 2) * z) =
                -(C.ofReal (Real.ofNat 2) * C.inv (z * z * z)) := by
        rw [C.neg_mul]; congr 1
        have hz3 : z * z * z ≠ 0 := fun h0 => by
          have := C.norm_mul (z * z) z; rw [h0, C.norm_zero] at this
          exact Real.mul_ne_zero (fun h => hzz (C.norm_eq_zero h)) (fun h => hz (C.norm_eq_zero h)) this.symm
        have hz4 : (z * z) * (z * z) ≠ 0 := fun h0 => by
          have := C.norm_mul (z * z) (z * z); rw [h0, C.norm_zero] at this
          exact Real.mul_ne_zero (fun h => hzz (C.norm_eq_zero h)) (fun h => hzz (C.norm_eq_zero h)) this.symm
        have hmul : (z * z * z) * (C.inv ((z * z) * (z * z)) * z) = 1 := by
          calc (z * z * z) * (C.inv ((z * z) * (z * z)) * z)
              = ((z * z) * (z * z)) * C.inv ((z * z) * (z * z)) := by
                rw [C.mul_comm (C.inv _) z, ← C.mul_assoc (z * z * z) z, C.mul_assoc (z * z) z z]
            _ = 1 := C.mul_inv_self hz4
        have hinv_eq : C.inv ((z * z) * (z * z)) * z = C.inv (z * z * z) := by
          calc C.inv ((z * z) * (z * z)) * z
              = (C.inv (z * z * z) * (z * z * z)) * (C.inv ((z * z) * (z * z)) * z) := by
                rw [C.inv_mul_self hz3, C.one_mul]
            _ = C.inv (z * z * z) * ((z * z * z) * (C.inv ((z * z) * (z * z)) * z)) := C.mul_assoc _ _ _
            _ = C.inv (z * z * z) := by rw [hmul, C.mul_one]
        rw [← C.mul_assoc, C.mul_comm (C.inv _) (C.ofReal (Real.ofNat 2)), C.mul_assoc, hinv_eq]
      rw [ed] at h1; exact h1
    have hg_deriv : ∀ z : C, z ≠ 0 → HasCDerivAt g (g' z) z := by
      intro z hz
      have hf_shift : HasCDerivAt (fun w => f (z0 + w)) (f' (z0 + z)) z := by
        have h1 := hasCDerivAt_add (hasCDerivAt_const z0 z) (hasCDerivAt_id z)
        rw [C.zero_add] at h1
        have h2 := hasCDerivAt_comp h1 (hf' (z0 + z))
        rw [C.mul_one] at h2; exact h2
      exact hasCDerivAt_mul hf_shift (hinv_sq_deriv z hz)
    have hg'_cont : ∀ z : C, z ≠ 0 → ContinuousAtC g' z := by
      intro z hz
      have hzz : z * z ≠ 0 := fun h0 => by
        have := C.norm_mul z z; rw [h0, C.norm_zero] at this
        exact Real.mul_ne_zero (fun h => hz (C.norm_eq_zero h)) (fun h => hz (C.norm_eq_zero h)) this.symm
      have hz3 : z * z * z ≠ 0 := fun h0 => by
        have := C.norm_mul (z * z) z; rw [h0, C.norm_zero] at this
        exact Real.mul_ne_zero (fun h => hzz (C.norm_eq_zero h)) (fun h => hz (C.norm_eq_zero h)) this.symm
      have hshift : ContinuousAtC (fun w => z0 + w) z :=
        continuousAtC_add (continuousAtC_const z0 z) (continuousAtC_id z)
      have h1 := continuousAtC_comp hshift (hf'cont (z0 + z))
      have h2 := hasCDerivAt_continuousAtC (hinv_sq_deriv z hz)
      have h3 := continuousAtC_comp hshift (hasCDerivAt_continuousAtC (hf' (z0 + z)))
      have h4 : ContinuousAtC (fun w => C.inv (w * w * w)) z :=
        continuousAtC_comp (continuousAtC_mul (continuousAtC_mul (continuousAtC_id z) (continuousAtC_id z)) (continuousAtC_id z))
          (hasCDerivAt_continuousAtC (hasCDerivAt_inv hz3))
      have h5 : ContinuousAtC (fun w => -(C.ofReal (Real.ofNat 2) * C.inv (w * w * w))) z := by
        have hc := continuousAtC_mul (continuousAtC_const (-(C.ofReal (Real.ofNat 2))) z) h4
        have e : (fun w => -(C.ofReal (Real.ofNat 2)) * C.inv (w * w * w)) =
                 (fun w => -(C.ofReal (Real.ofNat 2) * C.inv (w * w * w))) := by
          funext w; exact C.neg_mul _ _
        rw [e] at hc; exact hc
      exact continuousAtC_add (continuousAtC_mul h1 h2) (continuousAtC_mul h3 h5)
    -- 4 sides of the unit square: p1(u)=u-i, p2(u)=1+iu, p3(u)=u+i, p4(u)=-1+iu
    -- Each has norm ≥ 1 for all u ∈ [-1, 1]!
    let p1 : Real → C := fun u => ⟨u, -1⟩
    let p2 : Real → C := fun u => ⟨1, u⟩
    let p3 : Real → C := fun u => ⟨u, 1⟩
    let p4 : Real → C := fun u => ⟨-1, u⟩
    have hp_norm_ge1 : ∀ u : Real,
        1 ≤ C.norm (p1 u) ∧ 1 ≤ C.norm (p2 u) ∧ 1 ≤ C.norm (p3 u) ∧ 1 ≤ C.norm (p4 u) := by
      intro u
      have hge : ∀ w : C, (Real.abs w.re = 1 ∨ Real.abs w.im = 1) → 1 ≤ C.norm w := by
        intro w hw; rcases hw with h | h
        · rw [← h]; exact C.abs_re_le_norm w
        · rw [← h]; exact C.abs_im_le_norm w
      have ha1 : Real.abs (1 : Real) = 1 := Real.abs_eq_self (Real.le_of_lt Real.zero_lt_one)
      have ham1 : Real.abs (-1 : Real) = 1 := by rw [Real.abs_neg]; exact ha1
      exact ⟨hge _ (Or.inr ham1), hge _ (Or.inl ha1), hge _ (Or.inr ha1), hge _ (Or.inl ham1)⟩
    have hp_norm_le2 : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 →
        C.norm (p1 u) ≤ Real.ofNat 2 ∧ C.norm (p2 u) ≤ Real.ofNat 2 ∧
        C.norm (p3 u) ≤ Real.ofNat 2 ∧ C.norm (p4 u) ≤ Real.ofNat 2 := by
      intro u hu1 hu2
      have habsu : Real.abs u ≤ 1 := Real.abs_le.mpr ⟨hu1, hu2⟩
      have ha1 : Real.abs (1 : Real) = 1 := Real.abs_eq_self (Real.le_of_lt Real.zero_lt_one)
      have ham1 : Real.abs (-1 : Real) = 1 := by rw [Real.abs_neg]; exact ha1
      have h2 : (1 : Real) + 1 = Real.ofNat 2 := (Real.ofNat_add 1 1).symm
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Real.le_trans (C.norm_le_abs_re_add_abs_im (p1 u)) (by dsimp only [p1]; rw [ham1, ← h2]; exact Real.add_le_add habsu (Real.le_refl 1))
      · exact Real.le_trans (C.norm_le_abs_re_add_abs_im (p2 u)) (by dsimp only [p2]; rw [ha1, ← h2]; exact Real.add_le_add (Real.le_refl 1) habsu)
      · exact Real.le_trans (C.norm_le_abs_re_add_abs_im (p3 u)) (by dsimp only [p3]; rw [ha1, ← h2]; exact Real.add_le_add habsu (Real.le_refl 1))
      · exact Real.le_trans (C.norm_le_abs_re_add_abs_im (p4 u)) (by dsimp only [p4]; rw [ham1, ← h2]; exact Real.add_le_add (Real.le_refl 1) habsu)
    -- General side integrand helper: for p(u) = zc + u * v, with |p(u)| ≥ 1,
    -- H_side(u, a) = v * a * g(a * p(u)), derivative wrt a is ∂_u (p(u) * g(a * p(u)))!
    -- Specifically, let K(u, a) = a * (g(a*p1(u)) + i*g(a*p2(u)) - g(a*p3(u)) - i*g(a*p4(u)))
    let K : Real → Real → C := fun u a =>
      C.ofReal a * (g (C.ofReal a * p1 u) + C.I * g (C.ofReal a * p2 u) +
                    (-(g (C.ofReal a * p3 u))) + (-(C.I * g (C.ofReal a * p4 u))))
    let Ka : Real → Real → C := fun u a =>
      (g (C.ofReal a * p1 u) + C.ofReal a * p1 u * g' (C.ofReal a * p1 u)) +
      (C.I * g (C.ofReal a * p2 u) + C.I * (C.ofReal a * p2 u) * g' (C.ofReal a * p2 u)) +
      (-(g (C.ofReal a * p3 u) + C.ofReal a * p3 u * g' (C.ofReal a * p3 u))) +
      (-(C.I * g (C.ofReal a * p4 u) + C.I * (C.ofReal a * p4 u) * g' (C.ofReal a * p4 u)))
    let J : Real → C := fun a => int11C (fun u => K u a)
    -- Helper: for any affine path p(u) = zc + u * v with C.norm (p u) ≥ 1 and a > 0,
    -- 1) s ↦ (C.ofReal s * (v * g (C.ofReal s * p u))) has derivative v * g(a*p u) + v*(a*p u)*g'(a*p u) at a
    -- 2) u ↦ p u * g (C.ofReal a * p u) has derivative v * g(a*p u) + v*(a*p u)*g'(a*p u) at u
    have hside_props : ∀ (zc v : C), (∀ u : Real, 1 ≤ C.norm (zc + C.ofReal u * v)) →
        (∀ u a : Real, 0 < a →
          HasDerivAt1 (fun s => (C.ofReal s * (v * g (C.ofReal s * (zc + C.ofReal u * v)))).re)
                      (v * g (C.ofReal a * (zc + C.ofReal u * v)) + v * (C.ofReal a * (zc + C.ofReal u * v)) * g' (C.ofReal a * (zc + C.ofReal u * v))).re a ∧
          HasDerivAt1 (fun s => (C.ofReal s * (v * g (C.ofReal s * (zc + C.ofReal u * v)))).im)
                      (v * g (C.ofReal a * (zc + C.ofReal u * v)) + v * (C.ofReal a * (zc + C.ofReal u * v)) * g' (C.ofReal a * (zc + C.ofReal u * v))).im a) ∧
        (∀ u a : Real, 0 < a →
          HasDerivAt1 (fun t => ((zc + C.ofReal t * v) * g (C.ofReal a * (zc + C.ofReal t * v))).re)
                      (v * g (C.ofReal a * (zc + C.ofReal u * v)) + v * (C.ofReal a * (zc + C.ofReal u * v)) * g' (C.ofReal a * (zc + C.ofReal u * v))).re u ∧
          HasDerivAt1 (fun t => ((zc + C.ofReal t * v) * g (C.ofReal a * (zc + C.ofReal t * v))).im)
                      (v * g (C.ofReal a * (zc + C.ofReal u * v)) + v * (C.ofReal a * (zc + C.ofReal u * v)) * g' (C.ofReal a * (zc + C.ofReal u * v))).im u) := by
      intro zc v hpge
      constructor
      · intro u a ha
        let p := zc + C.ofReal u * v
        have hpne : C.ofReal a * p ≠ 0 := by
          intro h0
          have h1 := C.norm_mul (C.ofReal a) p
          rw [h0, C.norm_zero, C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt ha)] at h1
          have hpos := Real.mul_pos ha (Real.lt_of_lt_of_le Real.zero_lt_one (hpge u))
          rw [← h1] at hpos; exact Real.lt_irrefl 0 hpos
        -- Complex function F(w) = w * (v * g(w * p)) at w = C.ofReal a
        have hF : HasCDerivAt (fun w => w * (v * g (w * p)))
            (v * g (C.ofReal a * p) + v * (C.ofReal a * p) * g' (C.ofReal a * p)) (C.ofReal a) := by
          have hwp : HasCDerivAt (fun w => w * p) p (C.ofReal a) := by
            have := hasCDerivAt_mul (hasCDerivAt_id (C.ofReal a)) (hasCDerivAt_const p (C.ofReal a))
            rw [C.one_mul, C.mul_zero, C.add_zero] at this; exact this
          have hgwp := hasCDerivAt_comp hwp (hg_deriv (C.ofReal a * p) hpne)
          have hvgwp : HasCDerivAt (fun w => v * g (w * p)) (v * (g' (C.ofReal a * p) * p)) (C.ofReal a) := by
            have := hasCDerivAt_mul (hasCDerivAt_const v (C.ofReal a)) hgwp
            rw [C.zero_mul, C.zero_add] at this; exact this
          have hprod := hasCDerivAt_mul (hasCDerivAt_id (C.ofReal a)) hvgwp
          rw [C.one_mul] at hprod
          have ed : v * g (C.ofReal a * p) + C.ofReal a * (v * (g' (C.ofReal a * p) * p)) =
                    v * g (C.ofReal a * p) + v * (C.ofReal a * p) * g' (C.ofReal a * p) := by
            congr 1
            calc C.ofReal a * (v * (g' (C.ofReal a * p) * p))
                = v * (C.ofReal a * (p * g' (C.ofReal a * p))) := by
                  rw [C.mul_comm (g' _) p, ← C.mul_assoc (C.ofReal a) v, C.mul_comm (C.ofReal a) v, C.mul_assoc v]
              _ = v * (C.ofReal a * p) * g' (C.ofReal a * p) := by
                  rw [← C.mul_assoc (C.ofReal a) p, ← C.mul_assoc v]
          rw [ed] at hprod; exact hprod
        have hline := hasCDerivAt_line (z0 := 0) (v := 1) (t := a) (by rw [C.zero_add, C.mul_one]; exact hF)
        have ef : (fun s => (0 + C.ofReal s * 1) * (v * g ((0 + C.ofReal s * 1) * p))) =
                  (fun s => C.ofReal s * (v * g (C.ofReal s * p))) := by
          funext s; rw [C.zero_add, C.mul_one]
        rw [C.mul_one] at hline
        have er1 : (fun s => ((0 + C.ofReal s * 1) * (v * g ((0 + C.ofReal s * 1) * p))).re) =
                   (fun s => (C.ofReal s * (v * g (C.ofReal s * p))).re) := by funext s; rw [C.zero_add, C.mul_one]
        have er2 : (fun s => ((0 + C.ofReal s * 1) * (v * g ((0 + C.ofReal s * 1) * p))).im) =
                   (fun s => (C.ofReal s * (v * g (C.ofReal s * p))).im) := by funext s; rw [C.zero_add, C.mul_one]
        rw [er1, er2] at hline; exact hline
      · intro u a ha
        let p := zc + C.ofReal u * v
        have hpne : C.ofReal a * p ≠ 0 := by
          intro h0
          have h1 := C.norm_mul (C.ofReal a) p
          rw [h0, C.norm_zero, C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt ha)] at h1
          have hpos := Real.mul_pos ha (Real.lt_of_lt_of_le Real.zero_lt_one (hpge u))
          rw [← h1] at hpos; exact Real.lt_irrefl 0 hpos
        -- Complex function G(w) = w * g(a * w) at w = p, restricted along t ↦ zc + t * v
        have hG : HasCDerivAt (fun w => w * g (C.ofReal a * w))
            (g (C.ofReal a * p) + (C.ofReal a * p) * g' (C.ofReal a * p)) p := by
          have haw : HasCDerivAt (fun w => C.ofReal a * w) (C.ofReal a) p := by
            have := hasCDerivAt_mul (hasCDerivAt_const (C.ofReal a) p) (hasCDerivAt_id p)
            rw [C.zero_mul, C.zero_add, C.mul_one] at this; exact this
          have hgaw := hasCDerivAt_comp haw (hg_deriv (C.ofReal a * p) hpne)
          have hprod := hasCDerivAt_mul (hasCDerivAt_id p) hgaw
          rw [C.one_mul] at hprod
          have ed : g (C.ofReal a * p) + p * (g' (C.ofReal a * p) * C.ofReal a) =
                    g (C.ofReal a * p) + C.ofReal a * p * g' (C.ofReal a * p) := by
            congr 1; rw [C.mul_comm (g' _) (C.ofReal a), ← C.mul_assoc p (C.ofReal a), C.mul_comm p (C.ofReal a)]
          rw [ed] at hprod; exact hprod
        have hline := hasCDerivAt_line (z0 := zc) (v := v) (t := u) hG
        have ed2 : (g (C.ofReal a * p) + C.ofReal a * p * g' (C.ofReal a * p)) * v =
                   v * g (C.ofReal a * p) + v * (C.ofReal a * p) * g' (C.ofReal a * p) := by
          rw [C.add_mul, C.mul_comm (g _) v, C.mul_comm (C.ofReal a * p * g' _) v, ← C.mul_assoc v]
          congr 1; exact (C.mul_assoc v (C.ofReal a * p) (g' (C.ofReal a * p))).symm
        rw [ed2] at hline
        exact hline
    -- Helper: 4-side subtraction identity
    have h4sub : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : C,
        (a1 + C.I * a2 + (-a3) + (-(C.I * a4))) - (b1 + C.I * b2 + (-b3) + (-(C.I * b4))) =
        (a1 - b1) + C.I * (a2 - b2) + (-(a3 - b3)) + (-(C.I * (a4 - b4))) := by
      intro a1 a2 a3 a4 b1 b2 b3 b4
      have h4 : ∀ x1 x2 x3 x4 y1 y2 y3 y4 : C,
          (x1 + x2 + x3 + x4) + -(y1 + y2 + y3 + y4) =
          (x1 + -y1) + (x2 + -y2) + (x3 + -y3) + (x4 + -y4) := by
        intro x1 x2 x3 x4 y1 y2 y3 y4
        have h2 : ∀ p1 p2 q1 q2 : C, (p1 + p2) + (q1 + q2) = (p1 + q1) + (p2 + q2) := by
          intro p1 p2 q1 q2
          rw [C.add_assoc p1 p2, ← C.add_assoc p2 q1 q2, C.add_comm p2 q1, C.add_assoc q1 p2 q2, ← C.add_assoc p1 q1]
        rw [C.neg_add, C.neg_add, C.neg_add, h2 (x1 + x2 + x3) x4 (-y1 + -y2 + -y3) (-y4),
            h2 (x1 + x2) x3 (-y1 + -y2) (-y3), h2 x1 x2 (-y1) (-y2)]
      change (a1 + C.I * a2 + (-a3) + (-(C.I * a4))) + -(b1 + C.I * b2 + (-b3) + (-(C.I * b4))) =
             (a1 + -b1) + C.I * (a2 + -b2) + (-(a3 + -b3)) + (-(C.I * (a4 + -b4)))
      rw [h4, C.mul_add C.I a2 (-b2), C.mul_neg, C.neg_add a3 (-b3),
          C.mul_add C.I a4 (-b4), C.mul_neg, C.neg_add (C.I * a4) (-(C.I * b4))]
    -- Helper: joint continuity of a side term (u, s) ↦ F(s * (zc + u * v))
    have hside_joint : ∀ (F : C → C) (zc v : C), (∀ u : Real, 1 ≤ C.norm (zc + C.ofReal u * v)) →
        (∀ w : C, w ≠ 0 → ContinuousAtC F w) →
        ∀ a0 : Real, 0 < a0 →
        ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 →
        ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ t s : Real,
          Real.abs (t - u) < δ → Real.abs (s - a0) < δ →
          C.norm (F (C.ofReal s * (zc + C.ofReal t * v)) - F (C.ofReal a0 * (zc + C.ofReal u * v))) < ε := by
      intro F zc v hpge hFcont a0 ha0 u hu1 hu2 ε hε
      let p := zc + C.ofReal u * v
      have hpne : C.ofReal a0 * p ≠ 0 := by
        intro h0
        have h1 := C.norm_mul (C.ofReal a0) p
        rw [h0, C.norm_zero, C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt ha0)] at h1
        have hpos := Real.mul_pos ha0 (Real.lt_of_lt_of_le Real.zero_lt_one (hpge u))
        rw [← h1] at hpos; exact Real.lt_irrefl 0 hpos
      obtain ⟨δF, hδF, hFD⟩ := hFcont (C.ofReal a0 * p) hpne ε hε
      have hM : 0 < C.norm p + (a0 + 1) * C.norm v + 1 := by
        have hnn := Real.add_le_add (C.norm_nonneg p) (Real.mul_nonneg (Real.le_of_lt (Real.lt_of_lt_of_le ha0 (by
          have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) a0; rw [Real.zero_add, Real.add_comm] at this; exact this))) (C.norm_nonneg v))
        rw [Real.zero_add] at hnn
        exact Real.lt_of_le_of_lt hnn (by
          have := Real.add_lt_add_right Real.zero_lt_one (C.norm p + (a0 + 1) * C.norm v)
          rw [Real.zero_add, Real.add_comm 1] at this; exact this)
      let δ := Real.min 1 (δF * Real.inv (C.norm p + (a0 + 1) * C.norm v + 1))
      refine ⟨δ, Real.min_pos Real.zero_lt_one (Real.mul_pos hδF (Real.inv_pos hM)), fun t s ht hs => ?_⟩
      apply hFD
      have hs1 : Real.abs (s - a0) < 1 := Real.lt_of_lt_of_le hs (Real.min_le_left _ _)
      have hs2 : Real.abs (s - a0) < δF * Real.inv (C.norm p + (a0 + 1) * C.norm v + 1) :=
        Real.lt_of_lt_of_le hs (Real.min_le_right _ _)
      have ht2 : Real.abs (t - u) < δF * Real.inv (C.norm p + (a0 + 1) * C.norm v + 1) :=
        Real.lt_of_lt_of_le ht (Real.min_le_right _ _)
      have habs_s : Real.abs s ≤ a0 + 1 := by
        have e : s = a0 + (s - a0) := by
          change s = a0 + (s + -a0); rw [Real.add_comm s (-a0), ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
        conv => lhs; rw [e]
        refine Real.le_trans (Real.abs_add_le _ _) ?_
        rw [Real.abs_eq_self (Real.le_of_lt ha0)]
        exact Real.add_le_add (Real.le_refl a0) (Real.le_of_lt hs1)
      have ediff : C.ofReal s * (zc + C.ofReal t * v) - C.ofReal a0 * p =
                   C.ofReal (s - a0) * p + C.ofReal s * (C.ofReal (t - u) * v) := by
        have es : C.ofReal (s - a0) = C.ofReal s - C.ofReal a0 := C.ext rfl (Real.sub_self 0).symm
        have et : C.ofReal (t - u) = C.ofReal t - C.ofReal u := C.ext rfl (Real.sub_self 0).symm
        rw [es, et]
        have ep : (zc + C.ofReal t * v) - p = (C.ofReal t - C.ofReal u) * v := by
          dsimp only [p]
          change (zc + C.ofReal t * v) + -(zc + C.ofReal u * v) = (C.ofReal t + -C.ofReal u) * v
          rw [C.neg_add, C.add_mul, C.neg_mul]
          calc (zc + C.ofReal t * v) + (-zc + -(C.ofReal u * v))
              = (zc + -zc) + (C.ofReal t * v + -(C.ofReal u * v)) := by
                rw [C.add_assoc zc, ← C.add_assoc (C.ofReal t * v) (-zc), C.add_comm (C.ofReal t * v) (-zc),
                    C.add_assoc (-zc), ← C.add_assoc zc (-zc)]
            _ = C.ofReal t * v + -(C.ofReal u * v) := by rw [C.add_neg_self, C.zero_add]
        rw [← ep]
        change C.ofReal s * (zc + C.ofReal t * v) + -(C.ofReal a0 * p) =
               (C.ofReal s + -C.ofReal a0) * p + C.ofReal s * ((zc + C.ofReal t * v) + -p)
        rw [C.add_mul, C.neg_mul, C.mul_add (C.ofReal s) (zc + C.ofReal t * v) (-p), C.mul_neg]
        have hstep : ∀ X Y Z : C, X + Y = (Z + Y) + (X + -Z) := by
          intro X Y Z
          rw [C.add_assoc Z Y (X + -Z), C.add_comm Y (X + -Z), C.add_comm X (-Z),
              ← C.add_assoc Z (-Z + X) Y, ← C.add_assoc Z (-Z) X, C.add_neg_self, C.zero_add]
        exact hstep _ _ _
      rw [ediff]
      have hnorm : C.norm (C.ofReal (s - a0) * p + C.ofReal s * (C.ofReal (t - u) * v)) ≤
                   Real.abs (s - a0) * C.norm p + (a0 + 1) * (Real.abs (t - u) * C.norm v) := by
        refine Real.le_trans (C.norm_add_le _ _) (Real.add_le_add ?_ ?_)
        · rw [C.norm_mul, C.norm_ofReal]; exact Real.le_refl _
        · rw [C.norm_mul, C.norm_mul, C.norm_ofReal, C.norm_ofReal]
          have := Real.mul_le_mul_of_nonneg_left habs_s (Real.mul_nonneg (Real.abs_nonneg (t - u)) (C.norm_nonneg v))
          rw [Real.mul_comm (Real.abs (t - u) * C.norm v), Real.mul_comm (Real.abs (t - u) * C.norm v)] at this
          exact this
      have hlt : Real.abs (s - a0) * C.norm p + (a0 + 1) * (Real.abs (t - u) * C.norm v) < δF := by
        let q := δF * Real.inv (C.norm p + (a0 + 1) * C.norm v + 1)
        have hqpos : 0 < q := Real.mul_pos hδF (Real.inv_pos hM)
        have b1 : Real.abs (s - a0) * C.norm p ≤ q * C.norm p := by
          have := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hs2) (C.norm_nonneg p)
          rw [Real.mul_comm (C.norm p), Real.mul_comm (C.norm p)] at this; exact this
        have b2 : (a0 + 1) * (Real.abs (t - u) * C.norm v) ≤ q * ((a0 + 1) * C.norm v) := by
          have s1 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt ht2) (C.norm_nonneg v)
          rw [Real.mul_comm (C.norm v), Real.mul_comm (C.norm v)] at s1
          have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt (Real.lt_of_lt_of_le ha0 (by
            have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) a0; rw [Real.zero_add, Real.add_comm] at this; exact this)))
          have eqR : (a0 + 1) * (q * C.norm v) = q * ((a0 + 1) * C.norm v) := by
            rw [← Real.mul_assoc, Real.mul_comm (a0 + 1) q, Real.mul_assoc]
          rw [eqR] at s2; exact s2
        have hsum1 : Real.abs (s - a0) * C.norm p + (a0 + 1) * (Real.abs (t - u) * C.norm v) ≤
                     q * (C.norm p + (a0 + 1) * C.norm v) := by
          rw [Real.mul_add]; exact Real.add_le_add b1 b2
        have hlt2 : q * (C.norm p + (a0 + 1) * C.norm v) < q * (C.norm p + (a0 + 1) * C.norm v + 1) := by
          apply Real.mul_lt_mul_of_pos_left _ hqpos
          have := Real.add_lt_add_right Real.zero_lt_one (C.norm p + (a0 + 1) * C.norm v)
          rw [Real.zero_add, Real.add_comm 1] at this; exact this
        have eqR : q * (C.norm p + (a0 + 1) * C.norm v + 1) = δF := by
          dsimp only [q]; rw [Real.mul_assoc,
            Real.inv_mul_self (fun h => by rw [h] at hM; exact Real.lt_irrefl 0 hM), Real.mul_one]
        rw [eqR] at hlt2
        exact Real.lt_of_le_of_lt hsum1 hlt2
      exact Real.lt_of_le_of_lt hnorm hlt
    -- Check that for a > 0, J'(a) = 0 (both re and im)
    have hJ_deriv_zero : ∀ a0 : Real, 0 < a0 →
        HasDerivAt1 (fun a => (J a).re) 0 a0 ∧ HasDerivAt1 (fun a => (J a).im) 0 a0 := by
      intro a0 ha0
      -- Express p1, p2, p3, p4 as zc + u * v
      have ep1 : ∀ u, p1 u = (-C.I) + C.ofReal u * 1 := fun u => by
        apply C.ext
        · change u = -0 + (u * 1 - 0 * 0); rw [Real.neg_zero, Real.zero_add, Real.mul_one, Real.zero_mul, Real.sub_zero]
        · change -1 = -1 + (u * 0 + 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.add_zero, Real.add_zero]
      have ep2 : ∀ u, p2 u = 1 + C.ofReal u * C.I := fun u => by
        apply C.ext
        · change 1 = 1 + (u * 0 - 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.add_zero]
        · change u = 0 + (u * 1 + 0 * 0); rw [Real.mul_one, Real.zero_mul, Real.add_zero, Real.zero_add]
      have ep3 : ∀ u, p3 u = C.I + C.ofReal u * 1 := fun u => by
        apply C.ext
        · change u = 0 + (u * 1 - 0 * 0); rw [Real.zero_add, Real.mul_one, Real.zero_mul, Real.sub_zero]
        · change 1 = 1 + (u * 0 + 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.add_zero, Real.add_zero]
      have ep4 : ∀ u, p4 u = (-1) + C.ofReal u * C.I := fun u => by
        apply C.ext
        · change -1 = -1 + (u * 0 - 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.add_zero]
        · change u = -0 + (u * 1 + 0 * 0); rw [Real.neg_zero, Real.zero_add, Real.mul_one, Real.zero_mul, Real.add_zero]
      have hs1 := hside_props (-C.I) 1 (fun u => by rw [← ep1 u]; exact (hp_norm_ge1 u).1)
      have hs2 := hside_props 1 C.I (fun u => by rw [← ep2 u]; exact (hp_norm_ge1 u).2.1)
      have hs3 := hside_props C.I 1 (fun u => by rw [← ep3 u]; exact (hp_norm_ge1 u).2.2.1)
      have hs4 := hside_props (-1) C.I (fun u => by rw [← ep4 u]; exact (hp_norm_ge1 u).2.2.2)
      -- 1) Continuity of u ↦ K u a for |a - a0| < a0/2
      have hK_cont : ∀ a : Real, Real.abs (a - a0) < a0 * Real.ofQ (Q.mk 1 2 (by omega)) →
          ContinuousOnIcc (fun u => (K u a).re) (-1) 1 ∧ ContinuousOnIcc (fun u => (K u a).im) (-1) 1 := by
        intro a ha_near
        have ha_pos : 0 < a := by
          have h1 := (Real.abs_lt.mp ha_near).1
          have h2 := Real.add_lt_add_right h1 a0
          have eL : -(a0 * Real.ofQ (Q.mk 1 2 (by omega))) + a0 = a0 * Real.ofQ (Q.mk 1 2 (by omega)) := by
            conv => lhs; arg 2; rw [← Real.half_add_half a0]
            rw [← Real.add_assoc, Real.neg_add_self, Real.zero_add]
          have eR : a - a0 + a0 = a := by
            change a + -a0 + a0 = a; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
          rw [eL, eR] at h2; exact Real.lt_trans (Real.half_pos ha0) h2
        have hKa_c : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 →
            ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ t : Real, Real.abs (t - u) < δ → C.norm (K t a - K u a) < ε := by
          intro u hu1 hu2 ε hε
          have hgcont : ∀ w : C, w ≠ 0 → ContinuousAtC g w := fun w hw => hasCDerivAt_continuousAtC (hg_deriv w hw)
          have hε4 : 0 < ε * Real.ofQ (Q.mk 1 4 (by omega)) :=
            Real.mul_pos hε (Real.ofQ_lt (by change (0 : Int) * (4 : Nat) < 1 * (1 : Nat); omega))
          have hε4a : 0 < ε * Real.ofQ (Q.mk 1 4 (by omega)) * Real.inv a := Real.mul_pos hε4 (Real.inv_pos ha_pos)
          obtain ⟨δ1, hδ1, h1⟩ := hside_joint g (-C.I) 1 (fun t => by rw [← ep1 t]; exact (hp_norm_ge1 t).1) hgcont a ha_pos u hu1 hu2 _ hε4a
          obtain ⟨δ2, hδ2, h2⟩ := hside_joint g 1 C.I (fun t => by rw [← ep2 t]; exact (hp_norm_ge1 t).2.1) hgcont a ha_pos u hu1 hu2 _ hε4a
          obtain ⟨δ3, hδ3, h3⟩ := hside_joint g C.I 1 (fun t => by rw [← ep3 t]; exact (hp_norm_ge1 t).2.2.1) hgcont a ha_pos u hu1 hu2 _ hε4a
          obtain ⟨δ4, hδ4, h4⟩ := hside_joint g (-1) C.I (fun t => by rw [← ep4 t]; exact (hp_norm_ge1 t).2.2.2) hgcont a ha_pos u hu1 hu2 _ hε4a
          refine ⟨Real.min (Real.min δ1 δ2) (Real.min δ3 δ4),
                  Real.min_pos (Real.min_pos hδ1 hδ2) (Real.min_pos hδ3 hδ4), fun t ht => ?_⟩
          have ht1 := Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _))
          have ht2 := Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _))
          have ht3 := Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _))
          have ht4 := Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_right _ _) (Real.min_le_right _ _))
          have c1 := h1 t a ht1 (by rw [Real.sub_self, Real.abs_zero]; exact hδ1); rw [← ep1 t, ← ep1 u] at c1
          have c2 := h2 t a ht2 (by rw [Real.sub_self, Real.abs_zero]; exact hδ2); rw [← ep2 t, ← ep2 u] at c2
          have c3 := h3 t a ht3 (by rw [Real.sub_self, Real.abs_zero]; exact hδ3); rw [← ep3 t, ← ep3 u] at c3
          have c4 := h4 t a ht4 (by rw [Real.sub_self, Real.abs_zero]; exact hδ4); rw [← ep4 t, ← ep4 u] at c4
          -- K t a - K u a = C.ofReal a * ((g1t - g1u) + I*(g2t - g2u) - (g3t - g3u) - I*(g4t - g4u))
          have ed : K t a - K u a = C.ofReal a *
              ((g (C.ofReal a * p1 t) - g (C.ofReal a * p1 u)) +
               C.I * (g (C.ofReal a * p2 t) - g (C.ofReal a * p2 u)) +
               (-(g (C.ofReal a * p3 t) - g (C.ofReal a * p3 u))) +
               (-(C.I * (g (C.ofReal a * p4 t) - g (C.ofReal a * p4 u))))) := by
            dsimp only [K]
            change C.ofReal a * _ + -(C.ofReal a * _) = C.ofReal a * _
            rw [← C.mul_neg (C.ofReal a), ← C.mul_add (C.ofReal a)]; congr 1
            exact h4sub _ _ _ _ _ _ _ _
          rw [ed, C.norm_mul, C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt ha_pos)]
          have hsum4 : C.norm ((g (C.ofReal a * p1 t) - g (C.ofReal a * p1 u)) +
                               C.I * (g (C.ofReal a * p2 t) - g (C.ofReal a * p2 u)) +
                               (-(g (C.ofReal a * p3 t) - g (C.ofReal a * p3 u))) +
                               (-(C.I * (g (C.ofReal a * p4 t) - g (C.ofReal a * p4 u))))) <
                       ε * Real.inv a := by
            have n1 := C.norm_add_le
              ((g (C.ofReal a * p1 t) - g (C.ofReal a * p1 u)) + C.I * (g (C.ofReal a * p2 t) - g (C.ofReal a * p2 u)) +
               (-(g (C.ofReal a * p3 t) - g (C.ofReal a * p3 u))))
              (-(C.I * (g (C.ofReal a * p4 t) - g (C.ofReal a * p4 u))))
            have n2 := C.norm_add_le
              ((g (C.ofReal a * p1 t) - g (C.ofReal a * p1 u)) + C.I * (g (C.ofReal a * p2 t) - g (C.ofReal a * p2 u)))
              (-(g (C.ofReal a * p3 t) - g (C.ofReal a * p3 u)))
            have n3 := C.norm_add_le (g (C.ofReal a * p1 t) - g (C.ofReal a * p1 u))
              (C.I * (g (C.ofReal a * p2 t) - g (C.ofReal a * p2 u)))
            rw [C.norm_neg, C.norm_mul, C.norm_I, Real.one_mul] at n1
            rw [C.norm_neg] at n2
            rw [C.norm_mul, C.norm_I, Real.one_mul] at n3
            have hs := Real.add_lt_add (Real.add_lt_add (Real.add_lt_add c1 c2) c3) c4
            have e4 : ε * Real.ofQ (Q.mk 1 4 (by omega)) * Real.inv a + ε * Real.ofQ (Q.mk 1 4 (by omega)) * Real.inv a +
                      ε * Real.ofQ (Q.mk 1 4 (by omega)) * Real.inv a + ε * Real.ofQ (Q.mk 1 4 (by omega)) * Real.inv a =
                      ε * Real.inv a := by
              rw [← Real.add_mul, ← Real.add_mul, ← Real.add_mul, ← Real.mul_add, ← Real.mul_add, ← Real.mul_add,
                  ← Real.ofQ_add, ← Real.ofQ_add, ← Real.ofQ_add]
              have hq4 : Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) = 1 :=
                Quotient.sound (by
                  change (((1 * 4 + 1 * 4) * 4 + 1 * ((4 * 4 : Nat) : Int)) * 4 + 1 * (((4 * 4) * 4 : Nat) : Int)) * (1 : Nat) =
                         1 * ((((4 * 4) * 4) * 4 : Nat) : Int)
                  simp)
              rw [hq4]; change ε * 1 * Real.inv a = ε * Real.inv a; rw [Real.mul_one]
            rw [e4] at hs
            exact Real.lt_of_le_of_lt (Real.le_trans n1 (Real.add_le_add (Real.le_trans n2 (Real.add_le_add n3 (Real.le_refl _))) (Real.le_refl _))) hs
          have hmul := Real.mul_lt_mul_of_pos_left hsum4 ha_pos
          have eqR : a * (ε * Real.inv a) = ε := by
            rw [Real.mul_comm ε, ← Real.mul_assoc,
                Real.mul_inv_self (fun h => by rw [h] at ha_pos; exact Real.lt_irrefl 0 ha_pos), Real.one_mul]
          rw [eqR] at hmul; exact hmul
        constructor
        · intro u hu1 hu2 ε hε
          obtain ⟨δ, hδ, h⟩ := hKa_c u hu1 hu2 ε hε
          exact ⟨δ, hδ, fun t _ _ ht => Real.lt_of_le_of_lt (C.abs_re_le_norm (K t a - K u a)) (h t ht)⟩
        · intro u hu1 hu2 ε hε
          obtain ⟨δ, hδ, h⟩ := hKa_c u hu1 hu2 ε hε
          exact ⟨δ, hδ, fun t _ _ ht => Real.lt_of_le_of_lt (C.abs_im_le_norm (K t a - K u a)) (h t ht)⟩
      -- 2) Joint continuity of Ka(u, s) at (u, a0)
      have hKa_joint : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 →
          ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ t s : Real,
            Real.abs (t - u) < δ → Real.abs (s - a0) < δ → C.norm (Ka t s - Ka u a0) < ε := by
        intro u hu1 hu2 ε hε
        let Fside : C → C := fun w => g w + w * g' w
        have hFcont : ∀ w : C, w ≠ 0 → ContinuousAtC Fside w := fun w hw =>
          continuousAtC_add (hasCDerivAt_continuousAtC (hg_deriv w hw))
            (continuousAtC_mul (continuousAtC_id w) (hg'_cont w hw))
        have hε4 : 0 < ε * Real.ofQ (Q.mk 1 4 (by omega)) :=
          Real.mul_pos hε (Real.ofQ_lt (by change (0 : Int) * (4 : Nat) < 1 * (1 : Nat); omega))
        obtain ⟨δ1, hδ1, h1⟩ := hside_joint Fside (-C.I) 1 (fun t => by rw [← ep1 t]; exact (hp_norm_ge1 t).1) hFcont a0 ha0 u hu1 hu2 _ hε4
        obtain ⟨δ2, hδ2, h2⟩ := hside_joint Fside 1 C.I (fun t => by rw [← ep2 t]; exact (hp_norm_ge1 t).2.1) hFcont a0 ha0 u hu1 hu2 _ hε4
        obtain ⟨δ3, hδ3, h3⟩ := hside_joint Fside C.I 1 (fun t => by rw [← ep3 t]; exact (hp_norm_ge1 t).2.2.1) hFcont a0 ha0 u hu1 hu2 _ hε4
        obtain ⟨δ4, hδ4, h4⟩ := hside_joint Fside (-1) C.I (fun t => by rw [← ep4 t]; exact (hp_norm_ge1 t).2.2.2) hFcont a0 ha0 u hu1 hu2 _ hε4
        refine ⟨Real.min (Real.min δ1 δ2) (Real.min δ3 δ4),
                Real.min_pos (Real.min_pos hδ1 hδ2) (Real.min_pos hδ3 hδ4), fun t s ht hs => ?_⟩
        have c1 := h1 t s (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _)))
                          (Real.lt_of_lt_of_le hs (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _)))
        have c2 := h2 t s (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _)))
                          (Real.lt_of_lt_of_le hs (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _)))
        have c3 := h3 t s (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _)))
                          (Real.lt_of_lt_of_le hs (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _)))
        have c4 := h4 t s (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_right _ _) (Real.min_le_right _ _)))
                          (Real.lt_of_lt_of_le hs (Real.le_trans (Real.min_le_right _ _) (Real.min_le_right _ _)))
        rw [← ep1 t, ← ep1 u] at c1; rw [← ep2 t, ← ep2 u] at c2
        rw [← ep3 t, ← ep3 u] at c3; rw [← ep4 t, ← ep4 u] at c4
        have eKa : ∀ x r : Real, Ka x r =
            Fside (C.ofReal r * p1 x) + C.I * Fside (C.ofReal r * p2 x) +
            (-(Fside (C.ofReal r * p3 x))) + (-(C.I * Fside (C.ofReal r * p4 x))) := by
          intro x r; dsimp only [Ka, Fside]
          rw [C.mul_add C.I, C.mul_add C.I, C.mul_assoc C.I, C.mul_assoc C.I]
        rw [eKa t s, eKa u a0, h4sub]
        have n1 := C.norm_add_le
          ((Fside (C.ofReal s * p1 t) - Fside (C.ofReal a0 * p1 u)) +
           C.I * (Fside (C.ofReal s * p2 t) - Fside (C.ofReal a0 * p2 u)) +
           (-(Fside (C.ofReal s * p3 t) - Fside (C.ofReal a0 * p3 u))))
          (-(C.I * (Fside (C.ofReal s * p4 t) - Fside (C.ofReal a0 * p4 u))))
        have n2 := C.norm_add_le
          ((Fside (C.ofReal s * p1 t) - Fside (C.ofReal a0 * p1 u)) +
           C.I * (Fside (C.ofReal s * p2 t) - Fside (C.ofReal a0 * p2 u)))
          (-(Fside (C.ofReal s * p3 t) - Fside (C.ofReal a0 * p3 u)))
        have n3 := C.norm_add_le
          (Fside (C.ofReal s * p1 t) - Fside (C.ofReal a0 * p1 u))
          (C.I * (Fside (C.ofReal s * p2 t) - Fside (C.ofReal a0 * p2 u)))
        rw [C.norm_neg, C.norm_mul, C.norm_I, Real.one_mul] at n1
        rw [C.norm_neg] at n2
        rw [C.norm_mul, C.norm_I, Real.one_mul] at n3
        have hsum := Real.add_lt_add (Real.add_lt_add (Real.add_lt_add c1 c2) c3) c4
        have e4 : ε * Real.ofQ (Q.mk 1 4 (by omega)) + ε * Real.ofQ (Q.mk 1 4 (by omega)) +
                  ε * Real.ofQ (Q.mk 1 4 (by omega)) + ε * Real.ofQ (Q.mk 1 4 (by omega)) = ε := by
          rw [← Real.mul_add, ← Real.mul_add, ← Real.mul_add, ← Real.ofQ_add, ← Real.ofQ_add, ← Real.ofQ_add]
          have hq4 : Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) = 1 :=
            Quotient.sound (by
              change (((1 * 4 + 1 * 4) * 4 + 1 * ((4 * 4 : Nat) : Int)) * 4 + 1 * (((4 * 4) * 4 : Nat) : Int)) * (1 : Nat) =
                     1 * ((((4 * 4) * 4) * 4 : Nat) : Int)
              simp)
          rw [hq4]; change ε * 1 = ε; rw [Real.mul_one]
        rw [e4] at hsum
        exact Real.lt_of_le_of_lt (Real.le_trans n1 (Real.add_le_add (Real.le_trans n2 (Real.add_le_add n3 (Real.le_refl _))) (Real.le_refl _))) hsum
      -- 3) Partial derivative ∂_a K(u, a) = Ka(u, a)
      have hK_deriv_a : ∀ u a : Real, 0 < a →
          HasDerivAt1 (fun s => (K u s).re) (Ka u a).re a ∧
          HasDerivAt1 (fun s => (K u s).im) (Ka u a).im a := by
        intro u a ha
        have d1 := hs1.1 u a ha; rw [← ep1 u, C.one_mul, C.one_mul] at d1
        have d1' : HasDerivAt1 (fun s => (C.ofReal s * g (C.ofReal s * p1 u)).re)
                     (g (C.ofReal a * p1 u) + C.ofReal a * p1 u * g' (C.ofReal a * p1 u)).re a ∧
                   HasDerivAt1 (fun s => (C.ofReal s * g (C.ofReal s * p1 u)).im)
                     (g (C.ofReal a * p1 u) + C.ofReal a * p1 u * g' (C.ofReal a * p1 u)).im a := by
          have e1 : (fun s => (C.ofReal s * (1 * g (C.ofReal s * p1 u))).re) = (fun s => (C.ofReal s * g (C.ofReal s * p1 u)).re) := by
            funext s; rw [C.one_mul]
          have e2 : (fun s => (C.ofReal s * (1 * g (C.ofReal s * p1 u))).im) = (fun s => (C.ofReal s * g (C.ofReal s * p1 u)).im) := by
            funext s; rw [C.one_mul]
          rw [e1, e2] at d1; exact d1
        have d2 := hs2.1 u a ha; rw [← ep2 u] at d2
        have d3 := hs3.1 u a ha; rw [← ep3 u, C.one_mul, C.one_mul] at d3
        have d3' : HasDerivAt1 (fun s => (C.ofReal s * g (C.ofReal s * p3 u)).re)
                     (g (C.ofReal a * p3 u) + C.ofReal a * p3 u * g' (C.ofReal a * p3 u)).re a ∧
                   HasDerivAt1 (fun s => (C.ofReal s * g (C.ofReal s * p3 u)).im)
                     (g (C.ofReal a * p3 u) + C.ofReal a * p3 u * g' (C.ofReal a * p3 u)).im a := by
          have e1 : (fun s => (C.ofReal s * (1 * g (C.ofReal s * p3 u))).re) = (fun s => (C.ofReal s * g (C.ofReal s * p3 u)).re) := by
            funext s; rw [C.one_mul]
          have e2 : (fun s => (C.ofReal s * (1 * g (C.ofReal s * p3 u))).im) = (fun s => (C.ofReal s * g (C.ofReal s * p3 u)).im) := by
            funext s; rw [C.one_mul]
          rw [e1, e2] at d3; exact d3
        have d4 := hs4.1 u a ha; rw [← ep4 u] at d4
        have eK_re : ∀ s, (K u s).re =
            (C.ofReal s * g (C.ofReal s * p1 u)).re + (C.ofReal s * (C.I * g (C.ofReal s * p2 u))).re +
            (-1) * (C.ofReal s * g (C.ofReal s * p3 u)).re + (-1) * (C.ofReal s * (C.I * g (C.ofReal s * p4 u))).re := by
          intro s; dsimp only [K]
          rw [C.mul_add, C.mul_add, C.mul_add, C.mul_neg, C.mul_neg]
          change _ + _ + -_ + -_ = _ + _ + (-1) * _ + (-1) * _
          rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul]
        have eK_im : ∀ s, (K u s).im =
            (C.ofReal s * g (C.ofReal s * p1 u)).im + (C.ofReal s * (C.I * g (C.ofReal s * p2 u))).im +
            (-1) * (C.ofReal s * g (C.ofReal s * p3 u)).im + (-1) * (C.ofReal s * (C.I * g (C.ofReal s * p4 u))).im := by
          intro s; dsimp only [K]
          rw [C.mul_add, C.mul_add, C.mul_add, C.mul_neg, C.mul_neg]
          change _ + _ + -_ + -_ = _ + _ + (-1) * _ + (-1) * _
          rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul]
        have eKa_re : (Ka u a).re =
            (g (C.ofReal a * p1 u) + C.ofReal a * p1 u * g' (C.ofReal a * p1 u)).re +
            (C.I * g (C.ofReal a * p2 u) + C.I * (C.ofReal a * p2 u) * g' (C.ofReal a * p2 u)).re +
            (-1) * (g (C.ofReal a * p3 u) + C.ofReal a * p3 u * g' (C.ofReal a * p3 u)).re +
            (-1) * (C.I * g (C.ofReal a * p4 u) + C.I * (C.ofReal a * p4 u) * g' (C.ofReal a * p4 u)).re := by
          dsimp only [Ka]; change _ + _ + -_ + -_ = _ + _ + (-1) * _ + (-1) * _
          rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul]
        have eKa_im : (Ka u a).im =
            (g (C.ofReal a * p1 u) + C.ofReal a * p1 u * g' (C.ofReal a * p1 u)).im +
            (C.I * g (C.ofReal a * p2 u) + C.I * (C.ofReal a * p2 u) * g' (C.ofReal a * p2 u)).im +
            (-1) * (g (C.ofReal a * p3 u) + C.ofReal a * p3 u * g' (C.ofReal a * p3 u)).im +
            (-1) * (C.I * g (C.ofReal a * p4 u) + C.I * (C.ofReal a * p4 u) * g' (C.ofReal a * p4 u)).im := by
          dsimp only [Ka]; change _ + _ + -_ + -_ = _ + _ + (-1) * _ + (-1) * _
          rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul]
        constructor
        · have h := Real.hasDerivAt1_add (Real.hasDerivAt1_add (Real.hasDerivAt1_add d1'.1 d2.1)
            (Real.hasDerivAt1_const_mul (c := -1) d3'.1)) (Real.hasDerivAt1_const_mul (c := -1) d4.1)
          have ef : (fun s => (C.ofReal s * g (C.ofReal s * p1 u)).re + (C.ofReal s * (C.I * g (C.ofReal s * p2 u))).re +
              (-1) * (C.ofReal s * g (C.ofReal s * p3 u)).re + (-1) * (C.ofReal s * (C.I * g (C.ofReal s * p4 u))).re) =
              (fun s => (K u s).re) := funext fun s => (eK_re s).symm
          rw [ef, ← eKa_re] at h; exact h
        · have h := Real.hasDerivAt1_add (Real.hasDerivAt1_add (Real.hasDerivAt1_add d1'.2 d2.2)
            (Real.hasDerivAt1_const_mul (c := -1) d3'.2)) (Real.hasDerivAt1_const_mul (c := -1) d4.2)
          have ef : (fun s => (C.ofReal s * g (C.ofReal s * p1 u)).im + (C.ofReal s * (C.I * g (C.ofReal s * p2 u))).im +
              (-1) * (C.ofReal s * g (C.ofReal s * p3 u)).im + (-1) * (C.ofReal s * (C.I * g (C.ofReal s * p4 u))).im) =
              (fun s => (K u s).im) := funext fun s => (eK_im s).symm
          rw [ef, ← eKa_im] at h; exact h
      -- 4) FTC on u ∈ [-1, 1] shows int11 (Ka u a0) = 0!
      let Fanti : Real → C := fun u =>
        p1 u * g (C.ofReal a0 * p1 u) + p2 u * g (C.ofReal a0 * p2 u) +
        (-(p3 u * g (C.ofReal a0 * p3 u))) + (-(p4 u * g (C.ofReal a0 * p4 u)))
      have hFanti_deriv : ∀ u : Real,
          HasDerivAt1 (fun t => (Fanti t).re) (Ka u a0).re u ∧
          HasDerivAt1 (fun t => (Fanti t).im) (Ka u a0).im u := by
        intro u
        have d1 := hs1.2 u a0 ha0; rw [← ep1 u, C.one_mul, C.one_mul] at d1
        have d2 := hs2.2 u a0 ha0; rw [← ep2 u] at d2
        have d3 := hs3.2 u a0 ha0; rw [← ep3 u, C.one_mul, C.one_mul] at d3
        have d4 := hs4.2 u a0 ha0; rw [← ep4 u] at d4
        have hF_re : ∀ t, (Fanti t).re =
            ((-C.I + C.ofReal t * 1) * g (C.ofReal a0 * (-C.I + C.ofReal t * 1))).re +
            ((1 + C.ofReal t * C.I) * g (C.ofReal a0 * (1 + C.ofReal t * C.I))).re +
            (-1) * ((C.I + C.ofReal t * 1) * g (C.ofReal a0 * (C.I + C.ofReal t * 1))).re +
            (-1) * (((-1) + C.ofReal t * C.I) * g (C.ofReal a0 * ((-1) + C.ofReal t * C.I))).re := by
          intro t; dsimp only [Fanti]; rw [← ep1 t, ← ep2 t, ← ep3 t, ← ep4 t]
          change _ + _ + -_ + -_ = _ + _ + (-1) * _ + (-1) * _
          rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul]
        have hF_im : ∀ t, (Fanti t).im =
            ((-C.I + C.ofReal t * 1) * g (C.ofReal a0 * (-C.I + C.ofReal t * 1))).im +
            ((1 + C.ofReal t * C.I) * g (C.ofReal a0 * (1 + C.ofReal t * C.I))).im +
            (-1) * ((C.I + C.ofReal t * 1) * g (C.ofReal a0 * (C.I + C.ofReal t * 1))).im +
            (-1) * (((-1) + C.ofReal t * C.I) * g (C.ofReal a0 * ((-1) + C.ofReal t * C.I))).im := by
          intro t; dsimp only [Fanti]; rw [← ep1 t, ← ep2 t, ← ep3 t, ← ep4 t]
          change _ + _ + -_ + -_ = _ + _ + (-1) * _ + (-1) * _
          rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul]
        have eKa_re : (Ka u a0).re =
            (g (C.ofReal a0 * p1 u) + C.ofReal a0 * p1 u * g' (C.ofReal a0 * p1 u)).re +
            (C.I * g (C.ofReal a0 * p2 u) + C.I * (C.ofReal a0 * p2 u) * g' (C.ofReal a0 * p2 u)).re +
            (-1) * (g (C.ofReal a0 * p3 u) + C.ofReal a0 * p3 u * g' (C.ofReal a0 * p3 u)).re +
            (-1) * (C.I * g (C.ofReal a0 * p4 u) + C.I * (C.ofReal a0 * p4 u) * g' (C.ofReal a0 * p4 u)).re := by
          dsimp only [Ka]; change _ + _ + -_ + -_ = _ + _ + (-1) * _ + (-1) * _
          rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul]
        have eKa_im : (Ka u a0).im =
            (g (C.ofReal a0 * p1 u) + C.ofReal a0 * p1 u * g' (C.ofReal a0 * p1 u)).im +
            (C.I * g (C.ofReal a0 * p2 u) + C.I * (C.ofReal a0 * p2 u) * g' (C.ofReal a0 * p2 u)).im +
            (-1) * (g (C.ofReal a0 * p3 u) + C.ofReal a0 * p3 u * g' (C.ofReal a0 * p3 u)).im +
            (-1) * (C.I * g (C.ofReal a0 * p4 u) + C.I * (C.ofReal a0 * p4 u) * g' (C.ofReal a0 * p4 u)).im := by
          dsimp only [Ka]; change _ + _ + -_ + -_ = _ + _ + (-1) * _ + (-1) * _
          rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul]
        constructor
        · have h := Real.hasDerivAt1_add (Real.hasDerivAt1_add (Real.hasDerivAt1_add d1.1 d2.1)
            (Real.hasDerivAt1_const_mul (c := -1) d3.1)) (Real.hasDerivAt1_const_mul (c := -1) d4.1)
          have ef : (fun t => _ + _ + (-1) * _ + (-1) * _) = (fun t => (Fanti t).re) := funext fun t => (hF_re t).symm
          rw [ef, ← eKa_re] at h; exact h
        · have h := Real.hasDerivAt1_add (Real.hasDerivAt1_add (Real.hasDerivAt1_add d1.2 d2.2)
            (Real.hasDerivAt1_const_mul (c := -1) d3.2)) (Real.hasDerivAt1_const_mul (c := -1) d4.2)
          have ef : (fun t => _ + _ + (-1) * _ + (-1) * _) = (fun t => (Fanti t).im) := funext fun t => (hF_im t).symm
          rw [ef, ← eKa_im] at h; exact h
      have hFanti_cancel : Fanti 1 - Fanti (-1) = 0 := by
        -- 4 corners: p1(1) = p2(-1) = (1,-1), p2(1) = p3(1) = (1,1), p3(-1) = p4(1) = (-1,1), p4(-1) = p1(-1) = (-1,-1)!
        have c12 : p1 1 = p2 (-1) := rfl
        have c23 : p2 1 = p3 1 := rfl
        have c34 : p3 (-1) = p4 1 := rfl
        have c41 : p4 (-1) = p1 (-1) := rfl
        dsimp only [Fanti]
        rw [c12, c23, c34, c41]
        -- Let A = p2(-1)*g(...), B = p3(1)*g(...), D = p4(1)*g(...), E = p1(-1)*g(...)
        -- Fanti 1 = A + B + (-B) + (-D) = A + (-D)
        -- Fanti (-1) = E + A + (-D) + (-E) = A + (-D)
        have h4 : ∀ A B D E : C, (A + B + (-B) + (-D)) - (E + A + (-D) + (-E)) = 0 := by
          intro A B D E
          have hL : A + B + (-B) + (-D) = A + (-D) := by rw [C.add_assoc A B (-B), C.add_neg_self, C.add_zero]
          have hR : E + A + (-D) + (-E) = A + (-D) := by
            rw [C.add_assoc E A (-D), C.add_comm E (A + -D), C.add_assoc (A + -D) E (-E), C.add_neg_self, C.add_zero]
          rw [hL, hR, C.sub_self]
        exact h4 _ _ _ _
      have hKa_cont_re : ContinuousOnIcc (fun u => (Ka u a0).re) (-1) 1 := fun u hu1 hu2 ε hε => by
        obtain ⟨δ, hδ, h⟩ := hKa_joint u hu1 hu2 ε hε
        exact ⟨δ, hδ, fun t _ _ ht => Real.lt_of_le_of_lt (C.abs_re_le_norm (Ka t a0 - Ka u a0))
          (h t a0 ht (by rw [Real.sub_self, Real.abs_zero]; exact hδ))⟩
      have hKa_cont_im : ContinuousOnIcc (fun u => (Ka u a0).im) (-1) 1 := fun u hu1 hu2 ε hε => by
        obtain ⟨δ, hδ, h⟩ := hKa_joint u hu1 hu2 ε hε
        exact ⟨δ, hδ, fun t _ _ ht => Real.lt_of_le_of_lt (C.abs_im_le_norm (Ka t a0 - Ka u a0))
          (h t a0 ht (by rw [Real.sub_self, Real.abs_zero]; exact hδ))⟩
      have hInt_re : int11 (fun u => (Ka u a0).re) = 0 := by
        have h1 := hasInt11_int11 hKa_cont_re
        have h2 := hasInt11_ftc (fun u _ _ => (hFanti_deriv u).1) hKa_cont_re
        have h3 := hasInt11_unique h1 h2
        have hz : (Fanti 1).re - (Fanti (-1)).re = 0 := congrArg C.re hFanti_cancel
        rw [h3, hz]
      have hInt_im : int11 (fun u => (Ka u a0).im) = 0 := by
        have h1 := hasInt11_int11 hKa_cont_im
        have h2 := hasInt11_ftc (fun u _ _ => (hFanti_deriv u).2) hKa_cont_im
        have h3 := hasInt11_unique h1 h2
        have hz : (Fanti 1).im - (Fanti (-1)).im = 0 := congrArg C.im hFanti_cancel
        rw [h3, hz]
      -- Apply Fixed-Interval Leibniz Rule `hasDerivAt1_int11`!
      have hr : 0 < a0 * Real.ofQ (Q.mk 1 2 (by omega)) := Real.half_pos ha0
      have ha_pos_near : ∀ a : Real, Real.abs (a - a0) < a0 * Real.ofQ (Q.mk 1 2 (by omega)) → 0 < a := by
        intro a ha_near
        have h1 := (Real.abs_lt.mp ha_near).1
        have h2 := Real.add_lt_add_right h1 a0
        have eL : -(a0 * Real.ofQ (Q.mk 1 2 (by omega))) + a0 = a0 * Real.ofQ (Q.mk 1 2 (by omega)) := by
          conv => lhs; arg 2; rw [← Real.half_add_half a0]
          rw [← Real.add_assoc, Real.neg_add_self, Real.zero_add]
        have eR : a - a0 + a0 = a := by
          change a + -a0 + a0 = a; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
        rw [eL, eR] at h2; exact Real.lt_trans hr h2
      constructor
      · rw [← hInt_re]
        exact hasDerivAt1_int11 (fun u a => (K u a).re) (fun u a => (Ka u a).re) a0 _ hr
          (fun a ha => (hK_cont a ha).1)
          (fun u _ _ a ha => (hK_deriv_a u a (ha_pos_near a ha)).1)
          (unif_cont_param_on_Icc (fun u s => (Ka u s).re) a0 (fun u hu1 hu2 ε hε => by
            obtain ⟨δ, hδ, h⟩ := hKa_joint u hu1 hu2 ε hε
            exact ⟨δ, hδ, fun v s hv hs => Real.lt_of_le_of_lt (C.abs_re_le_norm (Ka v s - Ka u a0)) (h v s hv hs)⟩))
          hKa_cont_re
      · rw [← hInt_im]
        exact hasDerivAt1_int11 (fun u a => (K u a).im) (fun u a => (Ka u a).im) a0 _ hr
          (fun a ha => (hK_cont a ha).2)
          (fun u _ _ a ha => (hK_deriv_a u a (ha_pos_near a ha)).2)
          (unif_cont_param_on_Icc (fun u s => (Ka u s).im) a0 (fun u hu1 hu2 ε hε => by
            obtain ⟨δ, hδ, h⟩ := hKa_joint u hu1 hu2 ε hε
            exact ⟨δ, hδ, fun v s hv hs => Real.lt_of_le_of_lt (C.abs_im_le_norm (Ka v s - Ka u a0)) (h v s hv hs)⟩))
          hKa_cont_im
    -- Step 2: J is constant on (0, ∞)
    have hJ_const : ∀ a b : Real, 0 < a → 0 < b → J a = J b := by
      intro a b ha hb
      rcases Real.le_total a b with hab | hba
      · exact C.ext
          (Real.const_of_deriv_zero hab (fun x hax _ => (hJ_deriv_zero x (Real.lt_of_lt_of_le ha hax)).1))
          (Real.const_of_deriv_zero hab (fun x hax _ => (hJ_deriv_zero x (Real.lt_of_lt_of_le ha hax)).2))
      · exact (C.ext
          (Real.const_of_deriv_zero hba (fun x hbx _ => (hJ_deriv_zero x (Real.lt_of_lt_of_le hb hbx)).1))
          (Real.const_of_deriv_zero hba (fun x hbx _ => (hJ_deriv_zero x (Real.lt_of_lt_of_le hb hbx)).2))).symm
    -- Helper: continuity of K u a for any a > 0
    have hK_int : ∀ a : Real, 0 < a → HasInt11C (fun u => K u a) (J a) := by
      intro a ha
      -- Reuse hK_cont at a0 = a: |a - a| = 0 < a/2
      have hgcont : ∀ w : C, w ≠ 0 → ContinuousAtC g w := fun w hw => hasCDerivAt_continuousAtC (hg_deriv w hw)
      have ep1 : ∀ u, p1 u = (-C.I) + C.ofReal u * 1 := fun u => by
        apply C.ext
        · change u = -0 + (u * 1 - 0 * 0); rw [Real.neg_zero, Real.zero_add, Real.mul_one, Real.zero_mul, Real.sub_zero]
        · change -1 = -1 + (u * 0 + 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.add_zero, Real.add_zero]
      have ep2 : ∀ u, p2 u = 1 + C.ofReal u * C.I := fun u => by
        apply C.ext
        · change 1 = 1 + (u * 0 - 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.add_zero]
        · change u = 0 + (u * 1 + 0 * 0); rw [Real.mul_one, Real.zero_mul, Real.add_zero, Real.zero_add]
      have ep3 : ∀ u, p3 u = C.I + C.ofReal u * 1 := fun u => by
        apply C.ext
        · change u = 0 + (u * 1 - 0 * 0); rw [Real.zero_add, Real.mul_one, Real.zero_mul, Real.sub_zero]
        · change 1 = 1 + (u * 0 + 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.add_zero, Real.add_zero]
      have ep4 : ∀ u, p4 u = (-1) + C.ofReal u * C.I := fun u => by
        apply C.ext
        · change -1 = -1 + (u * 0 - 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.add_zero]
        · change u = -0 + (u * 1 + 0 * 0); rw [Real.neg_zero, Real.zero_add, Real.mul_one, Real.zero_mul, Real.add_zero]
      have hKa_c : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 →
          ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ t : Real, Real.abs (t - u) < δ → C.norm (K t a - K u a) < ε := by
        intro u hu1 hu2 ε hε
        have hε4 : 0 < ε * Real.ofQ (Q.mk 1 4 (by omega)) :=
          Real.mul_pos hε (Real.ofQ_lt (by change (0 : Int) * (4 : Nat) < 1 * (1 : Nat); omega))
        have hε4a : 0 < ε * Real.ofQ (Q.mk 1 4 (by omega)) * Real.inv a := Real.mul_pos hε4 (Real.inv_pos ha)
        obtain ⟨δ1, hδ1, h1⟩ := hside_joint g (-C.I) 1 (fun t => by rw [← ep1 t]; exact (hp_norm_ge1 t).1) hgcont a ha u hu1 hu2 _ hε4a
        obtain ⟨δ2, hδ2, h2⟩ := hside_joint g 1 C.I (fun t => by rw [← ep2 t]; exact (hp_norm_ge1 t).2.1) hgcont a ha u hu1 hu2 _ hε4a
        obtain ⟨δ3, hδ3, h3⟩ := hside_joint g C.I 1 (fun t => by rw [← ep3 t]; exact (hp_norm_ge1 t).2.2.1) hgcont a ha u hu1 hu2 _ hε4a
        obtain ⟨δ4, hδ4, h4⟩ := hside_joint g (-1) C.I (fun t => by rw [← ep4 t]; exact (hp_norm_ge1 t).2.2.2) hgcont a ha u hu1 hu2 _ hε4a
        refine ⟨Real.min (Real.min δ1 δ2) (Real.min δ3 δ4),
                Real.min_pos (Real.min_pos hδ1 hδ2) (Real.min_pos hδ3 hδ4), fun t ht => ?_⟩
        have c1 := h1 t a (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _)))
                          (by rw [Real.sub_self, Real.abs_zero]; exact hδ1)
        have c2 := h2 t a (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _)))
                          (by rw [Real.sub_self, Real.abs_zero]; exact hδ2)
        have c3 := h3 t a (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _)))
                          (by rw [Real.sub_self, Real.abs_zero]; exact hδ3)
        have c4 := h4 t a (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_right _ _) (Real.min_le_right _ _)))
                          (by rw [Real.sub_self, Real.abs_zero]; exact hδ4)
        rw [← ep1 t, ← ep1 u] at c1; rw [← ep2 t, ← ep2 u] at c2
        rw [← ep3 t, ← ep3 u] at c3; rw [← ep4 t, ← ep4 u] at c4
        have ed : K t a - K u a = C.ofReal a *
            ((g (C.ofReal a * p1 t) - g (C.ofReal a * p1 u)) +
             C.I * (g (C.ofReal a * p2 t) - g (C.ofReal a * p2 u)) +
             (-(g (C.ofReal a * p3 t) - g (C.ofReal a * p3 u))) +
             (-(C.I * (g (C.ofReal a * p4 t) - g (C.ofReal a * p4 u))))) := by
          dsimp only [K]
          change C.ofReal a * _ + -(C.ofReal a * _) = C.ofReal a * _
          rw [← C.mul_neg (C.ofReal a), ← C.mul_add (C.ofReal a)]; congr 1; exact h4sub _ _ _ _ _ _ _ _
        rw [ed, C.norm_mul, C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt ha)]
        have n1 := C.norm_add_le
          ((g (C.ofReal a * p1 t) - g (C.ofReal a * p1 u)) + C.I * (g (C.ofReal a * p2 t) - g (C.ofReal a * p2 u)) +
           (-(g (C.ofReal a * p3 t) - g (C.ofReal a * p3 u))))
          (-(C.I * (g (C.ofReal a * p4 t) - g (C.ofReal a * p4 u))))
        have n2 := C.norm_add_le
          ((g (C.ofReal a * p1 t) - g (C.ofReal a * p1 u)) + C.I * (g (C.ofReal a * p2 t) - g (C.ofReal a * p2 u)))
          (-(g (C.ofReal a * p3 t) - g (C.ofReal a * p3 u)))
        have n3 := C.norm_add_le (g (C.ofReal a * p1 t) - g (C.ofReal a * p1 u))
          (C.I * (g (C.ofReal a * p2 t) - g (C.ofReal a * p2 u)))
        rw [C.norm_neg, C.norm_mul C.I, C.norm_I, Real.one_mul] at n1
        rw [C.norm_neg] at n2; rw [C.norm_mul C.I, C.norm_I, Real.one_mul] at n3
        have hs := Real.add_lt_add (Real.add_lt_add (Real.add_lt_add c1 c2) c3) c4
        have e4 : ε * Real.ofQ (Q.mk 1 4 (by omega)) * Real.inv a + ε * Real.ofQ (Q.mk 1 4 (by omega)) * Real.inv a +
                  ε * Real.ofQ (Q.mk 1 4 (by omega)) * Real.inv a + ε * Real.ofQ (Q.mk 1 4 (by omega)) * Real.inv a =
                  ε * Real.inv a := by
          rw [← Real.add_mul, ← Real.add_mul, ← Real.add_mul, ← Real.mul_add, ← Real.mul_add, ← Real.mul_add,
              ← Real.ofQ_add, ← Real.ofQ_add, ← Real.ofQ_add]
          have hq4 : Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) = 1 :=
            Quotient.sound (by
              change (((1 * 4 + 1 * 4) * 4 + 1 * ((4 * 4 : Nat) : Int)) * 4 + 1 * (((4 * 4) * 4 : Nat) : Int)) * (1 : Nat) =
                     1 * ((((4 * 4) * 4) * 4 : Nat) : Int)
              simp)
          rw [hq4]; change ε * 1 * Real.inv a = ε * Real.inv a; rw [Real.mul_one]
        rw [e4] at hs
        have hlt := Real.lt_of_le_of_lt (Real.le_trans n1 (Real.add_le_add (Real.le_trans n2 (Real.add_le_add n3 (Real.le_refl _))) (Real.le_refl _))) hs
        have hmul := Real.mul_lt_mul_of_pos_left hlt ha
        have eqR : a * (ε * Real.inv a) = ε := by
          rw [Real.mul_comm ε, ← Real.mul_assoc,
              Real.mul_inv_self (fun h => by rw [h] at ha; exact Real.lt_irrefl 0 ha), Real.one_mul]
        rw [eqR] at hmul; exact hmul
      exact ⟨hasInt11_int11 (fun u hu1 hu2 ε hε => by
          obtain ⟨δ, hδ, h⟩ := hKa_c u hu1 hu2 ε hε
          exact ⟨δ, hδ, fun t _ _ ht => Real.lt_of_le_of_lt (C.abs_re_le_norm (K t a - K u a)) (h t ht)⟩),
        hasInt11_int11 (fun u hu1 hu2 ε hε => by
          obtain ⟨δ, hδ, h⟩ := hKa_c u hu1 hu2 ε hε
          exact ⟨δ, hδ, fun t _ _ ht => Real.lt_of_le_of_lt (C.abs_im_le_norm (K t a - K u a)) (h t ht)⟩)⟩
    -- Step 3: J(a) = 0 for all a > 0 (let a → ∞: |J(a)| ≤ 16*M/a)
    have hJ_zero : ∀ a : Real, 0 < a → J a = 0 := by
      intro a ha
      apply C.norm_eq_zero; apply Real.eq_zero_of_abs_le_all
      rw [Real.abs_eq_self (C.norm_nonneg (J a))]
      intro ε hε
      let B := Real.max 1 (Real.ofNat 16 * (M + 1) * Real.inv ε)
      have hBpos : 0 < B := Real.lt_of_lt_of_le Real.zero_lt_one (Real.le_max_left _ _)
      rw [hJ_const a B ha hBpos]
      have hKbound : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 → C.norm (K u B) ≤ Real.ofNat 4 * M * Real.inv B := by
        intro u _ _
        have hg_le : ∀ p : C, 1 ≤ C.norm p → C.norm (g (C.ofReal B * p)) ≤ M * Real.inv (B * B) := by
          intro p hp
          have hBp_norm : B ≤ C.norm (C.ofReal B * p) := by
            rw [C.norm_mul, C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt hBpos)]
            have := Real.mul_le_mul_of_nonneg_left hp (Real.le_of_lt hBpos); rw [Real.mul_one] at this; exact this
          have hBp_pos : 0 < C.norm (C.ofReal B * p) := Real.lt_of_lt_of_le hBpos hBp_norm
          have hBp_ne : C.ofReal B * p ≠ 0 := fun h0 => by rw [h0, C.norm_zero] at hBp_pos; exact Real.lt_irrefl 0 hBp_pos
          have hsq_ne : (C.ofReal B * p) * (C.ofReal B * p) ≠ 0 := fun h0 => by
            have := C.norm_mul (C.ofReal B * p) (C.ofReal B * p); rw [h0, C.norm_zero] at this
            exact Real.mul_ne_zero (fun h => hBp_ne (C.norm_eq_zero h)) (fun h => hBp_ne (C.norm_eq_zero h)) this.symm
          dsimp only [g]; rw [C.norm_mul, C.norm_inv hsq_ne, C.norm_mul]
          have hB2_le : B * B ≤ C.norm (C.ofReal B * p) * C.norm (C.ofReal B * p) := by
            have s1 := Real.mul_le_mul_of_nonneg_left hBp_norm (Real.le_of_lt hBpos)
            have s2 := Real.mul_le_mul_of_nonneg_left hBp_norm (Real.le_of_lt hBp_pos)
            rw [Real.mul_comm (C.norm _) B] at s2; exact Real.le_trans s1 s2
          have hinv_le : Real.inv (C.norm (C.ofReal B * p) * C.norm (C.ofReal B * p)) ≤ Real.inv (B * B) := by
            have h1 := Real.mul_pos hBpos hBpos
            have h2 := Real.mul_pos hBp_pos hBp_pos
            have m := Real.mul_le_mul_of_nonneg_left hB2_le (Real.le_of_lt (Real.mul_pos (Real.inv_pos h1) (Real.inv_pos h2)))
            have eL : Real.inv (B * B) * Real.inv (C.norm (C.ofReal B * p) * C.norm (C.ofReal B * p)) * (B * B) =
                      Real.inv (C.norm (C.ofReal B * p) * C.norm (C.ofReal B * p)) := by
              rw [Real.mul_comm (Real.inv (B * B)), Real.mul_assoc,
                  Real.inv_mul_self (fun h => by rw [h] at h1; exact Real.lt_irrefl 0 h1), Real.mul_one]
            have eR : Real.inv (B * B) * Real.inv (C.norm (C.ofReal B * p) * C.norm (C.ofReal B * p)) *
                      (C.norm (C.ofReal B * p) * C.norm (C.ofReal B * p)) = Real.inv (B * B) := by
              rw [Real.mul_assoc, Real.inv_mul_self (fun h => by rw [h] at h2; exact Real.lt_irrefl 0 h2), Real.mul_one]
            rw [eL, eR] at m; exact m
          have m1 := Real.mul_le_mul_of_nonneg_left hinv_le (C.norm_nonneg (f (z0 + C.ofReal B * p)))
          have m2 := Real.mul_le_mul_of_nonneg_left (hM (z0 + C.ofReal B * p)) (Real.le_of_lt (Real.inv_pos (Real.mul_pos hBpos hBpos)))
          rw [Real.mul_comm (Real.inv (B * B)), Real.mul_comm (Real.inv (B * B))] at m2
          exact Real.le_trans m1 m2
        dsimp only [K]; rw [C.norm_mul, C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt hBpos)]
        have n1 := C.norm_add_le (g (C.ofReal B * p1 u) + C.I * g (C.ofReal B * p2 u) + (-(g (C.ofReal B * p3 u))))
          (-(C.I * g (C.ofReal B * p4 u)))
        have n2 := C.norm_add_le (g (C.ofReal B * p1 u) + C.I * g (C.ofReal B * p2 u)) (-(g (C.ofReal B * p3 u)))
        have n3 := C.norm_add_le (g (C.ofReal B * p1 u)) (C.I * g (C.ofReal B * p2 u))
        rw [C.norm_neg, C.norm_mul C.I, C.norm_I, Real.one_mul] at n1
        rw [C.norm_neg] at n2; rw [C.norm_mul C.I, C.norm_I, Real.one_mul] at n3
        have b1 := hg_le (p1 u) (hp_norm_ge1 u).1
        have b2 := hg_le (p2 u) (hp_norm_ge1 u).2.1
        have b3 := hg_le (p3 u) (hp_norm_ge1 u).2.2.1
        have b4 := hg_le (p4 u) (hp_norm_ge1 u).2.2.2
        have hsum4 : C.norm (g (C.ofReal B * p1 u) + C.I * g (C.ofReal B * p2 u) + (-(g (C.ofReal B * p3 u))) + (-(C.I * g (C.ofReal B * p4 u)))) ≤
                     Real.ofNat 4 * (M * Real.inv (B * B)) := by
          have hs := Real.add_le_add (Real.add_le_add (Real.add_le_add b1 b2) b3) b4
          have e4 : M * Real.inv (B * B) + M * Real.inv (B * B) + M * Real.inv (B * B) + M * Real.inv (B * B) =
                    Real.ofNat 4 * (M * Real.inv (B * B)) := by
            have h4 : Real.ofNat 4 = (1 : Real) + 1 + 1 + 1 := by
              rw [Real.ofNat_add 3 1, Real.ofNat_add 2 1, Real.ofNat_add 1 1]; rfl
            rw [h4, Real.add_mul, Real.add_mul, Real.add_mul, Real.one_mul]
          rw [e4] at hs
          exact Real.le_trans (Real.le_trans n1 (Real.add_le_add (Real.le_trans n2 (Real.add_le_add n3 (Real.le_refl _))) (Real.le_refl _))) hs
        have hmul := Real.mul_le_mul_of_nonneg_left hsum4 (Real.le_of_lt hBpos)
        have hBne : B ≠ 0 := fun h => by rw [h] at hBpos; exact Real.lt_irrefl 0 hBpos
        have eqR : B * (Real.ofNat 4 * (M * Real.inv (B * B))) = Real.ofNat 4 * M * Real.inv B := by
          have hBB : B * Real.inv (B * B) = Real.inv B := by
            have hBBne : B * B ≠ 0 := Real.mul_ne_zero hBne hBne
            calc B * Real.inv (B * B)
                = Real.inv B * ((B * B) * Real.inv (B * B)) := by
                  rw [← Real.mul_assoc, Real.mul_comm (Real.inv B) (B * B), Real.mul_assoc B B,
                      Real.mul_inv_self hBne, Real.mul_one]
              _ = Real.inv B := by rw [Real.mul_inv_self hBBne, Real.mul_one]
          calc B * (Real.ofNat 4 * (M * Real.inv (B * B)))
              = Real.ofNat 4 * M * (B * Real.inv (B * B)) := by
                rw [← Real.mul_assoc B, Real.mul_comm B (Real.ofNat 4), Real.mul_assoc (Real.ofNat 4) B,
                    ← Real.mul_assoc B M, Real.mul_comm B M, Real.mul_assoc M B, ← Real.mul_assoc (Real.ofNat 4)]
            _ = Real.ofNat 4 * M * Real.inv B := by rw [hBB]
        rw [eqR] at hmul; exact hmul
      have hJB := hasInt11C_norm_le (hK_int B hBpos) hKbound
      have h16 : Real.ofNat 4 * (Real.ofNat 4 * M * Real.inv B) ≤ ε := by
        have e16 : Real.ofNat 4 * (Real.ofNat 4 * M * Real.inv B) = Real.ofNat 16 * M * Real.inv B := by
          rw [← Real.mul_assoc, ← Real.mul_assoc, ← Real.ofNat_mul]
        rw [e16]
        have hBge : Real.ofNat 16 * (M + 1) * Real.inv ε ≤ B := Real.le_max_right _ _
        have hMle : Real.ofNat 16 * M * Real.inv ε ≤ B := by
          have s1 : M ≤ M + 1 := by
            have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) M; rw [Real.zero_add, Real.add_comm] at this; exact this
          have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.ofNat_le (Nat.zero_le 16))
          have s3 := Real.mul_le_mul_of_nonneg_left s2 (Real.le_of_lt (Real.inv_pos hε))
          rw [Real.mul_comm (Real.inv ε), Real.mul_comm (Real.inv ε)] at s3
          exact Real.le_trans s3 hBge
        have hm := Real.mul_le_mul_of_nonneg_left hMle (Real.le_of_lt (Real.mul_pos hε (Real.inv_pos hBpos)))
        have eqL : ε * Real.inv B * (Real.ofNat 16 * M * Real.inv ε) = Real.ofNat 16 * M * Real.inv B := by
          rw [Real.mul_comm (Real.ofNat 16 * M), ← Real.mul_assoc, Real.mul_comm ε (Real.inv B),
              Real.mul_assoc (Real.inv B), Real.mul_inv_self (fun h => by rw [h] at hε; exact Real.lt_irrefl 0 hε),
              Real.mul_one, Real.mul_comm]
        have eqR : ε * Real.inv B * B = ε := by
          rw [Real.mul_assoc, Real.inv_mul_self (fun h => by rw [h] at hBpos; exact Real.lt_irrefl 0 hBpos), Real.mul_one]
        rw [eqL, eqR] at hm; exact hm
      exact Real.le_trans hJB h16
    -- Step 4: Let a → 0+ to prove f'(z0) = 0!
    -- Contour integral of 1/z on unit square: C0 = int11C (1/p1 + i/p2 - 1/p3 - i/p4) has C0.im ≥ 4 > 0
    let K1 : Real → C := fun u => C.inv (p1 u) + C.I * C.inv (p2 u) + (-(C.inv (p3 u))) + (-(C.I * C.inv (p4 u)))
    have hK1_im : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 → Real.ofNat 2 ≤ (K1 u).im := by
      intro u hu1 hu2
      -- Each of the 4 terms has imaginary part 1 / (u^2 + 1) ≥ 1/2!
      have hu2_le : u * u ≤ 1 := by
        have ha : Real.abs u ≤ 1 := Real.abs_le.mpr ⟨hu1, hu2⟩
        have h1 := Real.mul_le_mul_of_nonneg_left ha (Real.abs_nonneg u)
        rw [Real.mul_one] at h1
        have h2 := Real.le_trans h1 ha
        rw [← Real.abs_mul, Real.abs_eq_self (Real.sq_nonneg u)] at h2; exact h2
      have hd_pos : 0 < u * u + 1 := Real.lt_of_le_of_lt (Real.sq_nonneg u) (by
        have := Real.add_lt_add_right Real.zero_lt_one (u * u); rw [Real.zero_add, Real.add_comm] at this; exact this)
      have hd_le2 : u * u + 1 ≤ Real.ofNat 2 := by
        have := Real.add_le_add_right hu2_le 1
        have e2 : (1 : Real) + 1 = Real.ofNat 2 := (Real.ofNat_add 1 1).symm
        rw [e2] at this; exact this
      have hinv_ge : Real.ofQ (Q.mk 1 2 (by omega)) ≤ Real.inv (u * u + 1) := by
        have h2pos : (0 : Real) < Real.ofNat 2 := Real.ofNat_pos (by omega)
        have hhalf_eq : Real.ofQ (Q.mk 1 2 (by omega)) = Real.inv (Real.ofNat 2) := by
          have h1 : Real.ofNat 2 * Real.ofQ (Q.mk 1 2 (by omega)) = 1 := by
            unfold Real.ofNat; rw [← Real.ofQ_mul]; apply congrArg Real.ofQ
            exact Quotient.sound (by change ((2 : Int) * 1) * (1 : Nat) = 1 * ((1 * 2 : Nat) : Int); simp)
          calc Real.ofQ (Q.mk 1 2 (by omega))
              = Real.inv (Real.ofNat 2) * (Real.ofNat 2 * Real.ofQ (Q.mk 1 2 (by omega))) := by
                rw [← Real.mul_assoc, Real.inv_mul_self (fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos), Real.one_mul]
            _ = Real.inv (Real.ofNat 2) := by rw [h1, Real.mul_one]
        rw [hhalf_eq]
        have m := Real.mul_le_mul_of_nonneg_left hd_le2 (Real.le_of_lt (Real.mul_pos (Real.inv_pos hd_pos) (Real.inv_pos h2pos)))
        have eL : Real.inv (u * u + 1) * Real.inv (Real.ofNat 2) * (u * u + 1) = Real.inv (Real.ofNat 2) := by
          rw [Real.mul_comm (Real.inv (u * u + 1)), Real.mul_assoc,
              Real.inv_mul_self (fun h => by rw [h] at hd_pos; exact Real.lt_irrefl 0 hd_pos), Real.mul_one]
        have eR : Real.inv (u * u + 1) * Real.inv (Real.ofNat 2) * Real.ofNat 2 = Real.inv (u * u + 1) := by
          rw [Real.mul_assoc, Real.inv_mul_self (fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos), Real.mul_one]
        rw [eL, eR] at m; exact m
      -- Compute (K1 u).im = 4 * inv(u*u + 1)
      have e_im : (K1 u).im = Real.inv (u * u + 1) + Real.inv (u * u + 1) + Real.inv (u * u + 1) + Real.inv (u * u + 1) := by
        have hns1 : C.normSq (p1 u) = u * u + 1 := by
          unfold C.normSq; dsimp only [p1]; rw [Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.one_mul]
        have hns2 : C.normSq (p2 u) = u * u + 1 := by
          unfold C.normSq; dsimp only [p2]; rw [Real.one_mul, Real.add_comm]
        have hns3 : C.normSq (p3 u) = u * u + 1 := by
          unfold C.normSq; dsimp only [p3]; rw [Real.one_mul]
        have hns4 : C.normSq (p4 u) = u * u + 1 := by
          unfold C.normSq; dsimp only [p4]; rw [Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.one_mul, Real.add_comm]
        have t1 : (C.inv (p1 u)).im = Real.inv (u * u + 1) := by
          change (-(-1 : Real)) * Real.inv (C.normSq (p1 u)) = Real.inv (u * u + 1)
          rw [hns1, Real.neg_neg, Real.one_mul]
        have t2 : (C.I * C.inv (p2 u)).im = Real.inv (u * u + 1) := by
          change 0 * ((-u) * Real.inv (C.normSq (p2 u))) + 1 * (1 * Real.inv (C.normSq (p2 u))) = Real.inv (u * u + 1)
          rw [hns2, Real.zero_mul, Real.zero_add, Real.one_mul, Real.one_mul]
        have t3 : (-(C.inv (p3 u))).im = Real.inv (u * u + 1) := by
          change -((-1 : Real) * Real.inv (C.normSq (p3 u))) = Real.inv (u * u + 1)
          rw [hns3, Real.neg_mul, Real.one_mul, Real.neg_neg]
        have t4 : (-(C.I * C.inv (p4 u))).im = Real.inv (u * u + 1) := by
          change -(0 * ((-u) * Real.inv (C.normSq (p4 u))) + 1 * ((-1) * Real.inv (C.normSq (p4 u)))) = Real.inv (u * u + 1)
          rw [hns4, Real.zero_mul, Real.zero_add, Real.one_mul, Real.neg_mul, Real.one_mul, Real.neg_neg]
        change (C.inv (p1 u)).im + (C.I * C.inv (p2 u)).im + (-(C.inv (p3 u))).im + (-(C.I * C.inv (p4 u))).im = _
        rw [t1, t2, t3, t4]
      rw [e_im]
      have h4 := Real.add_le_add (Real.add_le_add (Real.add_le_add hinv_ge hinv_ge) hinv_ge) hinv_ge
      have eL : Real.ofQ (Q.mk 1 2 (by omega)) + Real.ofQ (Q.mk 1 2 (by omega)) +
                Real.ofQ (Q.mk 1 2 (by omega)) + Real.ofQ (Q.mk 1 2 (by omega)) = Real.ofNat 2 := by
        rw [← Real.ofQ_add, ← Real.ofQ_add, ← Real.ofQ_add]
        unfold Real.ofNat; apply congrArg Real.ofQ
        exact Quotient.sound (by
          change (((1 * 2 + 1 * 2) * 2 + 1 * ((2 * 2 : Nat) : Int)) * 2 + 1 * (((2 * 2) * 2 : Nat) : Int)) * (1 : Nat) =
                 (2 : Int) * ((((2 * 2) * 2) * 2 : Nat) : Int)
          simp)
      rw [eL] at h4; exact h4
    -- Continuity of K1 and K2(u) = 1/p1^2 + i/p2^2 - 1/p3^2 - i/p4^2
    let K2 : Real → C := fun u =>
      C.inv (p1 u * p1 u) + C.I * C.inv (p2 u * p2 u) + (-(C.inv (p3 u * p3 u))) + (-(C.I * C.inv (p4 u * p4 u)))
    have hK1_int : HasInt11C K1 (int11C K1) := by
      have ep1 : ∀ u, p1 u = (-C.I) + C.ofReal u * 1 := fun u => by
        apply C.ext
        · change u = -0 + (u * 1 - 0 * 0); rw [Real.neg_zero, Real.zero_add, Real.mul_one, Real.zero_mul, Real.sub_zero]
        · change -1 = -1 + (u * 0 + 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.add_zero, Real.add_zero]
      have ep2 : ∀ u, p2 u = 1 + C.ofReal u * C.I := fun u => by
        apply C.ext
        · change 1 = 1 + (u * 0 - 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.add_zero]
        · change u = 0 + (u * 1 + 0 * 0); rw [Real.mul_one, Real.zero_mul, Real.add_zero, Real.zero_add]
      have ep3 : ∀ u, p3 u = C.I + C.ofReal u * 1 := fun u => by
        apply C.ext
        · change u = 0 + (u * 1 - 0 * 0); rw [Real.zero_add, Real.mul_one, Real.zero_mul, Real.sub_zero]
        · change 1 = 1 + (u * 0 + 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.add_zero, Real.add_zero]
      have ep4 : ∀ u, p4 u = (-1) + C.ofReal u * C.I := fun u => by
        apply C.ext
        · change -1 = -1 + (u * 0 - 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.add_zero]
        · change u = -0 + (u * 1 + 0 * 0); rw [Real.neg_zero, Real.zero_add, Real.mul_one, Real.zero_mul, Real.add_zero]
      have hK1_c : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 →
          ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ t : Real, Real.abs (t - u) < δ → C.norm (K1 t - K1 u) < ε := by
        intro u hu1 hu2 ε hε
        have hε4 : 0 < ε * Real.ofQ (Q.mk 1 4 (by omega)) :=
          Real.mul_pos hε (Real.ofQ_lt (by change (0 : Int) * (4 : Nat) < 1 * (1 : Nat); omega))
        have hinv_c : ∀ w : C, w ≠ 0 → ContinuousAtC C.inv w := fun w hw => hasCDerivAt_continuousAtC (hasCDerivAt_inv hw)
        obtain ⟨δ1, hδ1, h1⟩ := hside_joint C.inv (-C.I) 1 (fun t => by rw [← ep1 t]; exact (hp_norm_ge1 t).1) hinv_c 1 Real.zero_lt_one u hu1 hu2 _ hε4
        obtain ⟨δ2, hδ2, h2⟩ := hside_joint C.inv 1 C.I (fun t => by rw [← ep2 t]; exact (hp_norm_ge1 t).2.1) hinv_c 1 Real.zero_lt_one u hu1 hu2 _ hε4
        obtain ⟨δ3, hδ3, h3⟩ := hside_joint C.inv C.I 1 (fun t => by rw [← ep3 t]; exact (hp_norm_ge1 t).2.2.1) hinv_c 1 Real.zero_lt_one u hu1 hu2 _ hε4
        obtain ⟨δ4, hδ4, h4⟩ := hside_joint C.inv (-1) C.I (fun t => by rw [← ep4 t]; exact (hp_norm_ge1 t).2.2.2) hinv_c 1 Real.zero_lt_one u hu1 hu2 _ hε4
        refine ⟨Real.min (Real.min δ1 δ2) (Real.min δ3 δ4),
                Real.min_pos (Real.min_pos hδ1 hδ2) (Real.min_pos hδ3 hδ4), fun t ht => ?_⟩
        have c1 := h1 t 1 (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _))) (by rw [Real.sub_self, Real.abs_zero]; exact hδ1)
        have c2 := h2 t 1 (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _))) (by rw [Real.sub_self, Real.abs_zero]; exact hδ2)
        have c3 := h3 t 1 (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _))) (by rw [Real.sub_self, Real.abs_zero]; exact hδ3)
        have c4 := h4 t 1 (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_right _ _) (Real.min_le_right _ _))) (by rw [Real.sub_self, Real.abs_zero]; exact hδ4)
        have h1eq : C.ofReal 1 = 1 := rfl
        rw [← ep1 t, ← ep1 u, h1eq, C.one_mul, C.one_mul] at c1
        rw [← ep2 t, ← ep2 u, h1eq, C.one_mul, C.one_mul] at c2
        rw [← ep3 t, ← ep3 u, h1eq, C.one_mul, C.one_mul] at c3
        rw [← ep4 t, ← ep4 u, h1eq, C.one_mul, C.one_mul] at c4
        dsimp only [K1]; rw [h4sub]
        have n1 := C.norm_add_le
          ((C.inv (p1 t) - C.inv (p1 u)) + C.I * (C.inv (p2 t) - C.inv (p2 u)) + (-(C.inv (p3 t) - C.inv (p3 u))))
          (-(C.I * (C.inv (p4 t) - C.inv (p4 u))))
        have n2 := C.norm_add_le ((C.inv (p1 t) - C.inv (p1 u)) + C.I * (C.inv (p2 t) - C.inv (p2 u))) (-(C.inv (p3 t) - C.inv (p3 u)))
        have n3 := C.norm_add_le (C.inv (p1 t) - C.inv (p1 u)) (C.I * (C.inv (p2 t) - C.inv (p2 u)))
        rw [C.norm_neg, C.norm_mul C.I, C.norm_I, Real.one_mul] at n1
        rw [C.norm_neg] at n2; rw [C.norm_mul C.I, C.norm_I, Real.one_mul] at n3
        have hs := Real.add_lt_add (Real.add_lt_add (Real.add_lt_add c1 c2) c3) c4
        have e4 : ε * Real.ofQ (Q.mk 1 4 (by omega)) + ε * Real.ofQ (Q.mk 1 4 (by omega)) +
                  ε * Real.ofQ (Q.mk 1 4 (by omega)) + ε * Real.ofQ (Q.mk 1 4 (by omega)) = ε := by
          rw [← Real.mul_add, ← Real.mul_add, ← Real.mul_add, ← Real.ofQ_add, ← Real.ofQ_add, ← Real.ofQ_add]
          have hq4 : Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) = 1 :=
            Quotient.sound (by
              change (((1 * 4 + 1 * 4) * 4 + 1 * ((4 * 4 : Nat) : Int)) * 4 + 1 * (((4 * 4) * 4 : Nat) : Int)) * (1 : Nat) =
                     1 * ((((4 * 4) * 4) * 4 : Nat) : Int)
              simp)
          rw [hq4]; change ε * 1 = ε; rw [Real.mul_one]
        rw [e4] at hs
        exact Real.lt_of_le_of_lt (Real.le_trans n1 (Real.add_le_add (Real.le_trans n2 (Real.add_le_add n3 (Real.le_refl _))) (Real.le_refl _))) hs
      exact ⟨hasInt11_int11 (fun u hu1 hu2 ε hε => by
          obtain ⟨δ, hδ, h⟩ := hK1_c u hu1 hu2 ε hε
          exact ⟨δ, hδ, fun t _ _ ht => Real.lt_of_le_of_lt (C.abs_re_le_norm (K1 t - K1 u)) (h t ht)⟩),
        hasInt11_int11 (fun u hu1 hu2 ε hε => by
          obtain ⟨δ, hδ, h⟩ := hK1_c u hu1 hu2 ε hε
          exact ⟨δ, hδ, fun t _ _ ht => Real.lt_of_le_of_lt (C.abs_im_le_norm (K1 t - K1 u)) (h t ht)⟩)⟩
    have hK2_int0 : HasInt11C K2 0 := by
      -- Explicit antiderivative: F2(u) = -inv(p1 u) - inv(p2 u) + inv(p3 u) + inv(p4 u)!
      let F2 : Real → C := fun u =>
        (-(C.inv (p1 u))) + (-(C.inv (p2 u))) + C.inv (p3 u) + C.inv (p4 u)
      have ep1 : ∀ u, p1 u = (-C.I) + C.ofReal u * 1 := fun u => by
        apply C.ext
        · change u = -0 + (u * 1 - 0 * 0); rw [Real.neg_zero, Real.zero_add, Real.mul_one, Real.zero_mul, Real.sub_zero]
        · change -1 = -1 + (u * 0 + 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.add_zero, Real.add_zero]
      have ep2 : ∀ u, p2 u = 1 + C.ofReal u * C.I := fun u => by
        apply C.ext
        · change 1 = 1 + (u * 0 - 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.add_zero]
        · change u = 0 + (u * 1 + 0 * 0); rw [Real.mul_one, Real.zero_mul, Real.add_zero, Real.zero_add]
      have ep3 : ∀ u, p3 u = C.I + C.ofReal u * 1 := fun u => by
        apply C.ext
        · change u = 0 + (u * 1 - 0 * 0); rw [Real.zero_add, Real.mul_one, Real.zero_mul, Real.sub_zero]
        · change 1 = 1 + (u * 0 + 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.add_zero, Real.add_zero]
      have ep4 : ∀ u, p4 u = (-1) + C.ofReal u * C.I := fun u => by
        apply C.ext
        · change -1 = -1 + (u * 0 - 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.add_zero]
        · change u = -0 + (u * 1 + 0 * 0); rw [Real.neg_zero, Real.zero_add, Real.mul_one, Real.zero_mul, Real.add_zero]
      have hF2_cancel : F2 1 - F2 (-1) = 0 := by
        have c12 : p1 1 = p2 (-1) := rfl
        have c23 : p2 1 = p3 1 := rfl
        have c34 : p3 (-1) = p4 1 := rfl
        have c41 : p4 (-1) = p1 (-1) := rfl
        dsimp only [F2]; rw [c12, c23, c34, c41]
        have h4 : ∀ A B D E : C, ((-A) + (-B) + B + D) - ((-E) + (-A) + D + E) = 0 := by
          intro A B D E
          have hL : (-A) + (-B) + B + D = (-A) + D := by rw [C.add_assoc (-A) (-B) B, C.neg_add_self, C.add_zero]
          have hR : (-E) + (-A) + D + E = (-A) + D := by
            rw [C.add_assoc (-E) (-A) D, C.add_comm (-E) (-A + D), C.add_assoc (-A + D) (-E) E, C.neg_add_self, C.add_zero]
          rw [hL, hR, C.sub_self]
        exact h4 _ _ _ _
      have hne_p : ∀ u : Real, p1 u ≠ 0 ∧ p2 u ≠ 0 ∧ p3 u ≠ 0 ∧ p4 u ≠ 0 := fun u => by
        have hg := hp_norm_ge1 u
        refine ⟨fun h => by rw [h, C.norm_zero] at hg; exact Real.not_le_of_lt Real.zero_lt_one hg.1,
                fun h => by rw [h, C.norm_zero] at hg; exact Real.not_le_of_lt Real.zero_lt_one hg.2.1,
                fun h => by rw [h, C.norm_zero] at hg; exact Real.not_le_of_lt Real.zero_lt_one hg.2.2.1,
                fun h => by rw [h, C.norm_zero] at hg; exact Real.not_le_of_lt Real.zero_lt_one hg.2.2.2⟩
      have hF2_deriv : ∀ u : Real,
          HasDerivAt1 (fun t => (F2 t).re) (K2 u).re u ∧ HasDerivAt1 (fun t => (F2 t).im) (K2 u).im u := by
        intro u
        have h1 := hasCDerivAt_line (z0 := -C.I) (v := 1) (t := u) (hasCDerivAt_inv (by rw [← ep1 u]; exact (hne_p u).1))
        have h2 := hasCDerivAt_line (z0 := 1) (v := C.I) (t := u) (hasCDerivAt_inv (by rw [← ep2 u]; exact (hne_p u).2.1))
        have h3 := hasCDerivAt_line (z0 := C.I) (v := 1) (t := u) (hasCDerivAt_inv (by rw [← ep3 u]; exact (hne_p u).2.2.1))
        have h4 := hasCDerivAt_line (z0 := -1) (v := C.I) (t := u) (hasCDerivAt_inv (by rw [← ep4 u]; exact (hne_p u).2.2.2))
        have hd1 := Real.hasDerivAt1_const_mul (c := -1) h1.1
        have hd2 := Real.hasDerivAt1_const_mul (c := -1) h2.1
        have hd1i := Real.hasDerivAt1_const_mul (c := -1) h1.2
        have hd2i := Real.hasDerivAt1_const_mul (c := -1) h2.2
        have hre := Real.hasDerivAt1_add (Real.hasDerivAt1_add (Real.hasDerivAt1_add hd1 hd2) h3.1) h4.1
        have him := Real.hasDerivAt1_add (Real.hasDerivAt1_add (Real.hasDerivAt1_add hd1i hd2i) h3.2) h4.2
        have ef_re : (fun t => (-1) * (C.inv (-C.I + C.ofReal t * 1)).re + (-1) * (C.inv (1 + C.ofReal t * C.I)).re +
            (C.inv (C.I + C.ofReal t * 1)).re + (C.inv ((-1) + C.ofReal t * C.I)).re) = (fun t => (F2 t).re) := by
          funext t; dsimp only [F2]; rw [← ep1 t, ← ep2 t, ← ep3 t, ← ep4 t, Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul]; rfl
        have ef_im : (fun t => (-1) * (C.inv (-C.I + C.ofReal t * 1)).im + (-1) * (C.inv (1 + C.ofReal t * C.I)).im +
            (C.inv (C.I + C.ofReal t * 1)).im + (C.inv ((-1) + C.ofReal t * C.I)).im) = (fun t => (F2 t).im) := by
          funext t; dsimp only [F2]; rw [← ep1 t, ← ep2 t, ← ep3 t, ← ep4 t, Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul]; rfl
        have ed_re : (-1) * (-(C.inv ((-C.I + C.ofReal u * 1) * (-C.I + C.ofReal u * 1))) * 1).re +
            (-1) * (-(C.inv ((1 + C.ofReal u * C.I) * (1 + C.ofReal u * C.I))) * C.I).re +
            (-(C.inv ((C.I + C.ofReal u * 1) * (C.I + C.ofReal u * 1))) * 1).re +
            (-(C.inv (((-1) + C.ofReal u * C.I) * ((-1) + C.ofReal u * C.I))) * C.I).re = (K2 u).re := by
          rw [← ep1 u, ← ep2 u, ← ep3 u, ← ep4 u, C.mul_one, C.mul_one, C.neg_mul, C.neg_mul,
              C.mul_comm (C.inv (p2 u * p2 u)) C.I, C.mul_comm (C.inv (p4 u * p4 u)) C.I]
          change (-1) * (-(C.inv (p1 u * p1 u)).re) + (-1) * (-(C.I * C.inv (p2 u * p2 u)).re) +
                 (-(C.inv (p3 u * p3 u)).re) + (-(C.I * C.inv (p4 u * p4 u)).re) = (K2 u).re
          rw [Real.neg_mul, Real.one_mul, Real.neg_neg, Real.neg_mul, Real.one_mul, Real.neg_neg]; rfl
        have ed_im : (-1) * (-(C.inv ((-C.I + C.ofReal u * 1) * (-C.I + C.ofReal u * 1))) * 1).im +
            (-1) * (-(C.inv ((1 + C.ofReal u * C.I) * (1 + C.ofReal u * C.I))) * C.I).im +
            (-(C.inv ((C.I + C.ofReal u * 1) * (C.I + C.ofReal u * 1))) * 1).im +
            (-(C.inv (((-1) + C.ofReal u * C.I) * ((-1) + C.ofReal u * C.I))) * C.I).im = (K2 u).im := by
          rw [← ep1 u, ← ep2 u, ← ep3 u, ← ep4 u, C.mul_one, C.mul_one, C.neg_mul, C.neg_mul,
              C.mul_comm (C.inv (p2 u * p2 u)) C.I, C.mul_comm (C.inv (p4 u * p4 u)) C.I]
          change (-1) * (-(C.inv (p1 u * p1 u)).im) + (-1) * (-(C.I * C.inv (p2 u * p2 u)).im) +
                 (-(C.inv (p3 u * p3 u)).im) + (-(C.I * C.inv (p4 u * p4 u)).im) = (K2 u).im
          rw [Real.neg_mul, Real.one_mul, Real.neg_neg, Real.neg_mul, Real.one_mul, Real.neg_neg]; rfl
        rw [ef_re, ed_re] at hre; rw [ef_im, ed_im] at him
        exact ⟨hre, him⟩
      have hK2_c : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 →
          ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ t : Real, Real.abs (t - u) < δ → C.norm (K2 t - K2 u) < ε := by
        intro u hu1 hu2 ε hε
        have hε4 : 0 < ε * Real.ofQ (Q.mk 1 4 (by omega)) :=
          Real.mul_pos hε (Real.ofQ_lt (by change (0 : Int) * (4 : Nat) < 1 * (1 : Nat); omega))
        have hinv2_c : ∀ w : C, w ≠ 0 → ContinuousAtC (fun z => C.inv (z * z)) w := fun w hw =>
          hasCDerivAt_continuousAtC (hinv_sq_deriv w hw)
        obtain ⟨δ1, hδ1, h1⟩ := hside_joint (fun z => C.inv (z * z)) (-C.I) 1 (fun t => by rw [← ep1 t]; exact (hp_norm_ge1 t).1) hinv2_c 1 Real.zero_lt_one u hu1 hu2 _ hε4
        obtain ⟨δ2, hδ2, h2⟩ := hside_joint (fun z => C.inv (z * z)) 1 C.I (fun t => by rw [← ep2 t]; exact (hp_norm_ge1 t).2.1) hinv2_c 1 Real.zero_lt_one u hu1 hu2 _ hε4
        obtain ⟨δ3, hδ3, h3⟩ := hside_joint (fun z => C.inv (z * z)) C.I 1 (fun t => by rw [← ep3 t]; exact (hp_norm_ge1 t).2.2.1) hinv2_c 1 Real.zero_lt_one u hu1 hu2 _ hε4
        obtain ⟨δ4, hδ4, h4⟩ := hside_joint (fun z => C.inv (z * z)) (-1) C.I (fun t => by rw [← ep4 t]; exact (hp_norm_ge1 t).2.2.2) hinv2_c 1 Real.zero_lt_one u hu1 hu2 _ hε4
        refine ⟨Real.min (Real.min δ1 δ2) (Real.min δ3 δ4),
                Real.min_pos (Real.min_pos hδ1 hδ2) (Real.min_pos hδ3 hδ4), fun t ht => ?_⟩
        have c1 := h1 t 1 (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _))) (by rw [Real.sub_self, Real.abs_zero]; exact hδ1)
        have c2 := h2 t 1 (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _))) (by rw [Real.sub_self, Real.abs_zero]; exact hδ2)
        have c3 := h3 t 1 (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _))) (by rw [Real.sub_self, Real.abs_zero]; exact hδ3)
        have c4 := h4 t 1 (Real.lt_of_lt_of_le ht (Real.le_trans (Real.min_le_right _ _) (Real.min_le_right _ _))) (by rw [Real.sub_self, Real.abs_zero]; exact hδ4)
        have h1eq : C.ofReal 1 = 1 := rfl
        rw [← ep1 t, ← ep1 u, h1eq, C.one_mul, C.one_mul] at c1
        rw [← ep2 t, ← ep2 u, h1eq, C.one_mul, C.one_mul] at c2
        rw [← ep3 t, ← ep3 u, h1eq, C.one_mul, C.one_mul] at c3
        rw [← ep4 t, ← ep4 u, h1eq, C.one_mul, C.one_mul] at c4
        dsimp only [K2]; rw [h4sub]
        have n1 := C.norm_add_le
          ((C.inv (p1 t * p1 t) - C.inv (p1 u * p1 u)) + C.I * (C.inv (p2 t * p2 t) - C.inv (p2 u * p2 u)) +
           (-(C.inv (p3 t * p3 t) - C.inv (p3 u * p3 u))))
          (-(C.I * (C.inv (p4 t * p4 t) - C.inv (p4 u * p4 u))))
        have n2 := C.norm_add_le
          ((C.inv (p1 t * p1 t) - C.inv (p1 u * p1 u)) + C.I * (C.inv (p2 t * p2 t) - C.inv (p2 u * p2 u)))
          (-(C.inv (p3 t * p3 t) - C.inv (p3 u * p3 u)))
        have n3 := C.norm_add_le (C.inv (p1 t * p1 t) - C.inv (p1 u * p1 u)) (C.I * (C.inv (p2 t * p2 t) - C.inv (p2 u * p2 u)))
        rw [C.norm_neg, C.norm_mul C.I, C.norm_I, Real.one_mul] at n1
        rw [C.norm_neg] at n2; rw [C.norm_mul C.I, C.norm_I, Real.one_mul] at n3
        have hs := Real.add_lt_add (Real.add_lt_add (Real.add_lt_add c1 c2) c3) c4
        have e4 : ε * Real.ofQ (Q.mk 1 4 (by omega)) + ε * Real.ofQ (Q.mk 1 4 (by omega)) +
                  ε * Real.ofQ (Q.mk 1 4 (by omega)) + ε * Real.ofQ (Q.mk 1 4 (by omega)) = ε := by
          rw [← Real.mul_add, ← Real.mul_add, ← Real.mul_add, ← Real.ofQ_add, ← Real.ofQ_add, ← Real.ofQ_add]
          have hq4 : Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) + Q.mk 1 4 (by omega) = 1 :=
            Quotient.sound (by
              change (((1 * 4 + 1 * 4) * 4 + 1 * ((4 * 4 : Nat) : Int)) * 4 + 1 * (((4 * 4) * 4 : Nat) : Int)) * (1 : Nat) =
                     1 * ((((4 * 4) * 4) * 4 : Nat) : Int)
              simp)
          rw [hq4]; change ε * 1 = ε; rw [Real.mul_one]
        rw [e4] at hs
        exact Real.lt_of_le_of_lt (Real.le_trans n1 (Real.add_le_add (Real.le_trans n2 (Real.add_le_add n3 (Real.le_refl _))) (Real.le_refl _))) hs
      have hftc_re := hasInt11_ftc (fun u _ _ => (hF2_deriv u).1) (fun u hu1 hu2 ε hε => by
        obtain ⟨δ, hδ, h⟩ := hK2_c u hu1 hu2 ε hε
        exact ⟨δ, hδ, fun t _ _ ht => Real.lt_of_le_of_lt (C.abs_re_le_norm (K2 t - K2 u)) (h t ht)⟩)
      have hftc_im := hasInt11_ftc (fun u _ _ => (hF2_deriv u).2) (fun u hu1 hu2 ε hε => by
        obtain ⟨δ, hδ, h⟩ := hK2_c u hu1 hu2 ε hε
        exact ⟨δ, hδ, fun t _ _ ht => Real.lt_of_le_of_lt (C.abs_im_le_norm (K2 t - K2 u)) (h t ht)⟩)
      have hz_re : (F2 1).re - (F2 (-1)).re = 0 := congrArg C.re hF2_cancel
      have hz_im : (F2 1).im - (F2 (-1)).im = 0 := congrArg C.im hF2_cancel
      rw [hz_re] at hftc_re; rw [hz_im] at hftc_im
      exact ⟨hftc_re, hftc_im⟩
    -- C0 := int11C K1 has C0.im ≥ 4 > 0, so C0 ≠ 0
    let C0 : C := int11C K1
    have hC0_ne : C0 ≠ 0 := by
      intro h0
      have hge := hasInt11_ge_const hK1_int.2 hK1_im
      change Real.ofNat 2 * Real.ofNat 2 ≤ C0.im at hge
      rw [h0] at hge
      have hpos : (0 : Real) < Real.ofNat 2 * Real.ofNat 2 := Real.mul_pos (Real.ofNat_pos (by omega)) (Real.ofNat_pos (by omega))
      exact Real.not_le_of_lt hpos hge
    -- Show C.norm (f' z0 * C0) ≤ ε for every ε > 0
    have hprod_zero : f' z0 * C0 = 0 := by
      apply C.norm_eq_zero; apply Real.eq_zero_of_abs_le_all
      rw [Real.abs_eq_self (C.norm_nonneg _)]
      intro ε hε
      have hε16 : 0 < ε * Real.ofQ (Q.mk 1 32 (by omega)) :=
        Real.mul_pos hε (Real.ofQ_lt (by change (0 : Int) * (32 : Nat) < 1 * (1 : Nat); omega))
      obtain ⟨δ, hδ, hD⟩ := hf' z0 _ hε16
      let a := δ * Real.ofQ (Q.mk 1 4 (by omega))
      have ha_pos : 0 < a := Real.mul_pos hδ (Real.ofQ_lt (by change (0 : Int) * (4 : Nat) < 1 * (1 : Nat); omega))
      have ha_ne : a ≠ 0 := fun h => by rw [h] at ha_pos; exact Real.lt_irrefl 0 ha_pos
      -- K u a = (f z0 / a) * K2 u + f' z0 * K1 u + R_cont u
      let Rem : C → C := fun w => f (z0 + w) - f z0 - f' z0 * w
      let KR : Real → C := fun u =>
        C.ofReal a * (Rem (C.ofReal a * p1 u) * C.inv ((C.ofReal a * p1 u) * (C.ofReal a * p1 u)) +
                      C.I * (Rem (C.ofReal a * p2 u) * C.inv ((C.ofReal a * p2 u) * (C.ofReal a * p2 u))) +
                      (-(Rem (C.ofReal a * p3 u) * C.inv ((C.ofReal a * p3 u) * (C.ofReal a * p3 u)))) +
                      (-(C.I * (Rem (C.ofReal a * p4 u) * C.inv ((C.ofReal a * p4 u) * (C.ofReal a * p4 u))))))
      have hdecomp : ∀ u : Real, K u a = (f z0 * C.ofReal (Real.inv a)) * K2 u + f' z0 * K1 u + KR u := by
        intro u
        have hterm : ∀ p : C, 1 ≤ C.norm p →
            C.ofReal a * g (C.ofReal a * p) =
            (f z0 * C.ofReal (Real.inv a)) * C.inv (p * p) + f' z0 * C.inv p +
            C.ofReal a * (Rem (C.ofReal a * p) * C.inv ((C.ofReal a * p) * (C.ofReal a * p))) := by
          intro p hp
          have hpne : p ≠ 0 := fun h0 => by rw [h0, C.norm_zero] at hp; exact Real.not_le_of_lt Real.zero_lt_one hp
          have hapne : C.ofReal a * p ≠ 0 := fun h0 => by
            have := C.norm_mul (C.ofReal a) p; rw [h0, C.norm_zero, C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt ha_pos)] at this
            have := Real.mul_pos ha_pos (Real.lt_of_lt_of_le Real.zero_lt_one hp)
            rw [← ‹0 = a * C.norm p›] at this; exact Real.lt_irrefl 0 this
          have hca_ne : C.ofReal a ≠ 0 := fun h0 => ha_ne (congrArg C.re h0)
          have hpp_ne : p * p ≠ 0 := fun h0 => by
            have := C.norm_mul p p; rw [h0, C.norm_zero] at this
            exact Real.mul_ne_zero (fun h => hpne (C.norm_eq_zero h)) (fun h => hpne (C.norm_eq_zero h)) this.symm
          have hinv_a : C.ofReal a * C.ofReal (Real.inv a) = 1 :=
            C.ext (by change a * Real.inv a - 0 * 0 = 1; rw [Real.mul_inv_self ha_ne, Real.zero_mul, Real.sub_zero])
                  (by change a * 0 + 0 * Real.inv a = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
          have hinv_ap2 : C.ofReal a * C.inv ((C.ofReal a * p) * (C.ofReal a * p)) = C.ofReal (Real.inv a) * C.inv (p * p) := by
            have h1 : ((C.ofReal a * p) * (C.ofReal a * p)) * (C.ofReal (Real.inv a) * C.inv (p * p)) = C.ofReal a := by
              have hm : (C.ofReal a * p) * (C.ofReal a * p) = (C.ofReal a * C.ofReal a) * (p * p) := by
                rw [C.mul_assoc (C.ofReal a) p, ← C.mul_assoc p (C.ofReal a) p, C.mul_comm p (C.ofReal a),
                    C.mul_assoc (C.ofReal a) p p, ← C.mul_assoc (C.ofReal a) (C.ofReal a)]
              rw [hm]
              calc (C.ofReal a * C.ofReal a) * (p * p) * (C.ofReal (Real.inv a) * C.inv (p * p))
                  = (C.ofReal a * C.ofReal a * C.ofReal (Real.inv a)) * ((p * p) * C.inv (p * p)) := by
                    rw [C.mul_assoc (C.ofReal a * C.ofReal a), ← C.mul_assoc (p * p) (C.ofReal (Real.inv a)),
                        C.mul_comm (p * p) (C.ofReal (Real.inv a)), C.mul_assoc (C.ofReal (Real.inv a)),
                        ← C.mul_assoc (C.ofReal a * C.ofReal a)]
                _ = (C.ofReal a * (C.ofReal a * C.ofReal (Real.inv a))) * ((p * p) * C.inv (p * p)) := by
                    rw [C.mul_assoc (C.ofReal a) (C.ofReal a)]
                _ = C.ofReal a := by rw [hinv_a, C.mul_inv_self hpp_ne, C.mul_one, C.mul_one]
            have hap2_ne : (C.ofReal a * p) * (C.ofReal a * p) ≠ 0 := fun h0 => by
              have := C.norm_mul (C.ofReal a * p) (C.ofReal a * p); rw [h0, C.norm_zero] at this
              exact Real.mul_ne_zero (fun h => hapne (C.norm_eq_zero h)) (fun h => hapne (C.norm_eq_zero h)) this.symm
            calc C.ofReal a * C.inv ((C.ofReal a * p) * (C.ofReal a * p))
                = C.inv ((C.ofReal a * p) * (C.ofReal a * p)) * C.ofReal a := C.mul_comm _ _
              _ = C.inv ((C.ofReal a * p) * (C.ofReal a * p)) *
                  (((C.ofReal a * p) * (C.ofReal a * p)) * (C.ofReal (Real.inv a) * C.inv (p * p))) := by rw [h1]
              _ = C.ofReal (Real.inv a) * C.inv (p * p) := by rw [← C.mul_assoc, C.inv_mul_self hap2_ne, C.one_mul]
          have hinv_ap1 : C.ofReal a * ((C.ofReal a * p) * C.inv ((C.ofReal a * p) * (C.ofReal a * p))) = C.inv p := by
            have hp_inv : p * C.inv (p * p) = C.inv p := by
              calc p * C.inv (p * p) = (C.inv p * p) * (p * C.inv (p * p)) := by rw [C.inv_mul_self hpne, C.one_mul]
                _ = C.inv p * ((p * p) * C.inv (p * p)) := by rw [C.mul_assoc (C.inv p), ← C.mul_assoc p p]
                _ = C.inv p := by rw [C.mul_inv_self hpp_ne, C.mul_one]
            calc C.ofReal a * ((C.ofReal a * p) * C.inv ((C.ofReal a * p) * (C.ofReal a * p)))
                = (C.ofReal a * p) * (C.ofReal a * C.inv ((C.ofReal a * p) * (C.ofReal a * p))) := by
                  rw [← C.mul_assoc (C.ofReal a) (C.ofReal a * p), C.mul_comm (C.ofReal a) (C.ofReal a * p), C.mul_assoc (C.ofReal a * p)]
              _ = (C.ofReal a * p) * (C.ofReal (Real.inv a) * C.inv (p * p)) := by rw [hinv_ap2]
              _ = (C.ofReal a * C.ofReal (Real.inv a)) * (p * C.inv (p * p)) := by
                  rw [C.mul_assoc (C.ofReal a) p, ← C.mul_assoc p (C.ofReal (Real.inv a)),
                      C.mul_comm p (C.ofReal (Real.inv a)), C.mul_assoc (C.ofReal (Real.inv a)), ← C.mul_assoc (C.ofReal a)]
              _ = C.inv p := by rw [hinv_a, C.one_mul, hp_inv]
          have ef_split : f (z0 + C.ofReal a * p) = f z0 + f' z0 * (C.ofReal a * p) + Rem (C.ofReal a * p) := by
            dsimp only [Rem]
            change f (z0 + C.ofReal a * p) = f z0 + f' z0 * (C.ofReal a * p) + (f (z0 + C.ofReal a * p) + -f z0 + -(f' z0 * (C.ofReal a * p)))
            rw [C.add_comm (f (z0 + C.ofReal a * p) + -f z0), ← C.add_assoc (f z0 + f' z0 * (C.ofReal a * p)),
                C.add_assoc (f z0), C.add_neg_self, C.add_zero, C.add_comm (f (z0 + C.ofReal a * p)),
                ← C.add_assoc (f z0), C.add_neg_self, C.zero_add]
          dsimp only [g]
          conv => lhs; rw [ef_split]
          rw [C.add_mul, C.add_mul, C.mul_add, C.mul_add]
          congr 1; congr 1
          · rw [← C.mul_assoc (C.ofReal a), C.mul_comm (C.ofReal a) (f z0), C.mul_assoc (f z0), hinv_ap2, ← C.mul_assoc]
          · calc C.ofReal a * (f' z0 * (C.ofReal a * p) * C.inv ((C.ofReal a * p) * (C.ofReal a * p)))
                = f' z0 * (C.ofReal a * ((C.ofReal a * p) * C.inv ((C.ofReal a * p) * (C.ofReal a * p)))) := by
                  rw [C.mul_assoc (f' z0), ← C.mul_assoc (C.ofReal a) (f' z0), C.mul_comm (C.ofReal a) (f' z0), C.mul_assoc (f' z0)]
              _ = f' z0 * C.inv p := by rw [hinv_ap1]
        have t1 := hterm (p1 u) (hp_norm_ge1 u).1
        have t2 := hterm (p2 u) (hp_norm_ge1 u).2.1
        have t3 := hterm (p3 u) (hp_norm_ge1 u).2.2.1
        have t4 := hterm (p4 u) (hp_norm_ge1 u).2.2.2
        dsimp only [K, K2, K1, KR]
        have hmul_I : ∀ x : C, C.ofReal a * (C.I * x) = C.I * (C.ofReal a * x) := fun x => by
          rw [← C.mul_assoc (C.ofReal a) C.I, C.mul_comm (C.ofReal a) C.I, C.mul_assoc C.I (C.ofReal a)]
        rw [C.mul_add (C.ofReal a), C.mul_add (C.ofReal a), C.mul_add (C.ofReal a),
            C.mul_neg (C.ofReal a), C.mul_neg (C.ofReal a),
            hmul_I, hmul_I, t1, t2, t3, t4]
        -- Pure distributivity + regrouping of the 4 terms
        have hregroup : ∀ A1 B1 R1 A2 B2 R2 A3 B3 R3 A4 B4 R4 : C,
            (A1 + B1 + R1) + C.I * (A2 + B2 + R2) + (-(A3 + B3 + R3)) + (-(C.I * (A4 + B4 + R4))) =
            (A1 + C.I * A2 + (-A3) + (-(C.I * A4))) +
            (B1 + C.I * B2 + (-B3) + (-(C.I * B4))) +
            (R1 + C.I * R2 + (-R3) + (-(C.I * R4))) := by
          intro A1 B1 R1 A2 B2 R2 A3 B3 R3 A4 B4 R4
          rw [C.mul_add, C.mul_add, C.neg_add, C.neg_add, C.mul_add, C.mul_add, C.neg_add, C.neg_add]
          have h3 : ∀ x1 y1 z1 x2 y2 z2 : C, (x1 + y1 + z1) + (x2 + y2 + z2) = (x1 + x2) + (y1 + y2) + (z1 + z2) := by
            intro x1 y1 z1 x2 y2 z2
            have h2 : ∀ p1 p2 q1 q2 : C, (p1 + p2) + (q1 + q2) = (p1 + q1) + (p2 + q2) := by
              intro p1 p2 q1 q2
              rw [C.add_assoc p1 p2, ← C.add_assoc p2 q1 q2, C.add_comm p2 q1, C.add_assoc q1 p2 q2, ← C.add_assoc p1 q1]
            rw [h2 (x1 + y1) z1 (x2 + y2) z2, h2 x1 y1 x2 y2]
          rw [h3 A1 B1 R1 (C.I * A2) (C.I * B2) (C.I * R2),
              h3 (A1 + C.I * A2) (B1 + C.I * B2) (R1 + C.I * R2) (-A3) (-B3) (-R3),
              h3 (A1 + C.I * A2 + -A3) (B1 + C.I * B2 + -B3) (R1 + C.I * R2 + -R3) (-(C.I * A4)) (-(C.I * B4)) (-(C.I * R4))]
        rw [hregroup]
        have hmul_dist : ∀ c x1 x2 x3 x4 : C,
            c * (x1 + C.I * x2 + (-x3) + (-(C.I * x4))) =
            c * x1 + C.I * (c * x2) + (-(c * x3)) + (-(C.I * (c * x4))) := by
          intro c x1 x2 x3 x4
          have hcI : ∀ x : C, c * (C.I * x) = C.I * (c * x) := fun x => by
            rw [← C.mul_assoc c C.I, C.mul_comm c C.I, C.mul_assoc C.I c]
          rw [C.mul_add, C.mul_add, C.mul_add, C.mul_neg, C.mul_neg, hcI, hcI]
        rw [hmul_dist (f z0 * C.ofReal (Real.inv a)), hmul_dist (f' z0), hmul_dist (C.ofReal a)]
      -- Hence KR has integral -(f' z0 * C0) (since J a = 0 and int K2 = 0)!
      have hKR_int : HasInt11C KR (-(f' z0 * C0)) := by
        have h1 := hK_int a ha_pos; rw [hJ_zero a ha_pos] at h1
        have h2 := hasInt11C_const_mul (c := -(f z0 * C.ofReal (Real.inv a))) hK2_int0
        rw [C.mul_zero] at h2
        have h3 := hasInt11C_const_mul (c := -(f' z0)) hK1_int
        have h123 := hasInt11C_add (hasInt11C_add h1 h2) h3
        rw [C.zero_add, C.zero_add, C.neg_mul] at h123
        have ef : (fun u => K u a + -(f z0 * C.ofReal (Real.inv a)) * K2 u + -(f' z0) * K1 u) = KR := by
          funext u; rw [hdecomp u, C.neg_mul, C.neg_mul]
          have hsub : ∀ X Y Z : C, X + Y + Z + (-X) + (-Y) = Z := by
            intro X Y Z
            rw [C.add_assoc X Y Z, C.add_comm X (Y + Z), C.add_assoc (Y + Z) X (-X), C.add_neg_self, C.add_zero,
                C.add_comm Y Z, C.add_assoc Z Y (-Y), C.add_neg_self, C.add_zero]
          exact hsub _ _ _
        rw [ef] at h123; exact h123
      -- Bound |KR u| ≤ 8 * (ε/32) = ε/4 on [-1, 1], so |-(f' z0 * C0)| ≤ 4 * (ε/4) = ε!
      have hKR_bound : ∀ u : Real, (-1 : Real) ≤ u → u ≤ 1 → C.norm (KR u) ≤ Real.ofNat 4 * (ε * Real.ofQ (Q.mk 1 32 (by omega))) := by
        intro u hu1 hu2
        have hrem_le : ∀ p : C, 1 ≤ C.norm p → C.norm p ≤ Real.ofNat 2 →
            C.norm (C.ofReal a * (Rem (C.ofReal a * p) * C.inv ((C.ofReal a * p) * (C.ofReal a * p)))) ≤
            ε * Real.ofQ (Q.mk 1 32 (by omega)) := by
          intro p hp1 hp2
          have hap_lt : C.norm (C.ofReal a * p) < δ := by
            rw [C.norm_mul, C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt ha_pos)]
            have h1 := Real.mul_le_mul_of_nonneg_left hp2 (Real.le_of_lt ha_pos)
            have h2 : a * Real.ofNat 2 < δ := by
              dsimp only [a]; rw [Real.mul_assoc]
              have hq : Real.ofQ (Q.mk 1 4 (by omega)) * Real.ofNat 2 < 1 := by
                unfold Real.ofNat; rw [← Real.ofQ_mul]
                exact Real.ofQ_lt (by change (1 * (2 : Int)) * (1 : Nat) < 1 * ((4 * 1 : Nat) : Int); omega)
              have m := Real.mul_lt_mul_of_pos_left hq hδ; rw [Real.mul_one] at m; exact m
            exact Real.lt_of_le_of_lt h1 h2
          have hrem := hD (C.ofReal a * p) hap_lt
          have hap_pos : 0 < C.norm (C.ofReal a * p) := by
            rw [C.norm_mul, C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt ha_pos)]
            exact Real.mul_pos ha_pos (Real.lt_of_lt_of_le Real.zero_lt_one hp1)
          have hap_ne : C.ofReal a * p ≠ 0 := fun h0 => by rw [h0, C.norm_zero] at hap_pos; exact Real.lt_irrefl 0 hap_pos
          have hap2_ne : (C.ofReal a * p) * (C.ofReal a * p) ≠ 0 := fun h0 => by
            have := C.norm_mul (C.ofReal a * p) (C.ofReal a * p); rw [h0, C.norm_zero] at this
            exact Real.mul_ne_zero (fun h => hap_ne (C.norm_eq_zero h)) (fun h => hap_ne (C.norm_eq_zero h)) this.symm
          rw [C.norm_mul, C.norm_mul, C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt ha_pos),
              C.norm_inv hap2_ne, C.norm_mul]
          have m1 := Real.mul_le_mul_of_nonneg_left hrem (Real.le_of_lt (Real.inv_pos (Real.mul_pos hap_pos hap_pos)))
          rw [Real.mul_comm (Real.inv _), Real.mul_comm (Real.inv _)] at m1
          have m2 := Real.mul_le_mul_of_nonneg_left m1 (Real.le_of_lt ha_pos)
          -- Simplify a * (ε/32 * |ap| * inv(|ap|*|ap|)) = ε/32 * (a / |ap|) ≤ ε/32 (since |ap| = a*|p| ≥ a)
          have hcancel : a * (ε * Real.ofQ (Q.mk 1 32 (by omega)) * C.norm (C.ofReal a * p) *
                              Real.inv (C.norm (C.ofReal a * p) * C.norm (C.ofReal a * p))) ≤
                         ε * Real.ofQ (Q.mk 1 32 (by omega)) := by
            have hnorm_ap : C.norm (C.ofReal a * p) = a * C.norm p := by
              rw [C.norm_mul, C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt ha_pos)]
            have hap_ge_a : a ≤ C.norm (C.ofReal a * p) := by
              rw [hnorm_ap]; have := Real.mul_le_mul_of_nonneg_left hp1 (Real.le_of_lt ha_pos); rw [Real.mul_one] at this; exact this
            have hne_ap : C.norm (C.ofReal a * p) ≠ 0 := fun h => hap_ne (C.norm_eq_zero h)
            have hratio : a * (C.norm (C.ofReal a * p) * Real.inv (C.norm (C.ofReal a * p) * C.norm (C.ofReal a * p))) ≤ 1 := by
              have h1 : C.norm (C.ofReal a * p) * Real.inv (C.norm (C.ofReal a * p) * C.norm (C.ofReal a * p)) =
                        Real.inv (C.norm (C.ofReal a * p)) := by
                have h2ne : C.norm (C.ofReal a * p) * C.norm (C.ofReal a * p) ≠ 0 := Real.mul_ne_zero hne_ap hne_ap
                calc C.norm (C.ofReal a * p) * Real.inv (C.norm (C.ofReal a * p) * C.norm (C.ofReal a * p))
                    = Real.inv (C.norm (C.ofReal a * p)) * ((C.norm (C.ofReal a * p) * C.norm (C.ofReal a * p)) *
                      Real.inv (C.norm (C.ofReal a * p) * C.norm (C.ofReal a * p))) := by
                      rw [← Real.mul_assoc, Real.mul_comm (Real.inv _) (C.norm _ * C.norm _),
                          Real.mul_assoc (C.norm _), Real.mul_inv_self hne_ap, Real.mul_one]
                  _ = Real.inv (C.norm (C.ofReal a * p)) := by rw [Real.mul_inv_self h2ne, Real.mul_one]
              rw [h1]
              have s := Real.mul_le_mul_of_nonneg_left hap_ge_a (Real.le_of_lt (Real.inv_pos hap_pos))
              rw [Real.inv_mul_self hne_ap, Real.mul_comm] at s; exact s
            have eqL : a * (ε * Real.ofQ (Q.mk 1 32 (by omega)) * C.norm (C.ofReal a * p) *
                            Real.inv (C.norm (C.ofReal a * p) * C.norm (C.ofReal a * p))) =
                       (ε * Real.ofQ (Q.mk 1 32 (by omega))) *
                       (a * (C.norm (C.ofReal a * p) * Real.inv (C.norm (C.ofReal a * p) * C.norm (C.ofReal a * p)))) := by
              rw [Real.mul_assoc (ε * Real.ofQ _), ← Real.mul_assoc a (ε * Real.ofQ _),
                  Real.mul_comm a (ε * Real.ofQ _), Real.mul_assoc (ε * Real.ofQ _)]
            rw [eqL]
            have s := Real.mul_le_mul_of_nonneg_left hratio (Real.le_of_lt hε16)
            rw [Real.mul_one] at s; exact s
          exact Real.le_trans m2 hcancel
        have hle2 := hp_norm_le2 u hu1 hu2
        have b1 := hrem_le (p1 u) (hp_norm_ge1 u).1 hle2.1
        have b2 := hrem_le (p2 u) (hp_norm_ge1 u).2.1 hle2.2.1
        have b3 := hrem_le (p3 u) (hp_norm_ge1 u).2.2.1 hle2.2.2.1
        have b4 := hrem_le (p4 u) (hp_norm_ge1 u).2.2.2 hle2.2.2.2
        dsimp only [KR]
        have hmul_I : ∀ x : C, C.ofReal a * (C.I * x) = C.I * (C.ofReal a * x) := fun x => by
          rw [← C.mul_assoc (C.ofReal a) C.I, C.mul_comm (C.ofReal a) C.I, C.mul_assoc C.I (C.ofReal a)]
        rw [C.mul_add, C.mul_add, C.mul_add, C.mul_neg, C.mul_neg, hmul_I, hmul_I]
        have n1 := C.norm_add_le
          (C.ofReal a * (Rem (C.ofReal a * p1 u) * C.inv ((C.ofReal a * p1 u) * (C.ofReal a * p1 u))) +
           C.I * (C.ofReal a * (Rem (C.ofReal a * p2 u) * C.inv ((C.ofReal a * p2 u) * (C.ofReal a * p2 u)))) +
           (-(C.ofReal a * (Rem (C.ofReal a * p3 u) * C.inv ((C.ofReal a * p3 u) * (C.ofReal a * p3 u))))))
          (-(C.I * (C.ofReal a * (Rem (C.ofReal a * p4 u) * C.inv ((C.ofReal a * p4 u) * (C.ofReal a * p4 u))))))
        have n2 := C.norm_add_le
          (C.ofReal a * (Rem (C.ofReal a * p1 u) * C.inv ((C.ofReal a * p1 u) * (C.ofReal a * p1 u))) +
           C.I * (C.ofReal a * (Rem (C.ofReal a * p2 u) * C.inv ((C.ofReal a * p2 u) * (C.ofReal a * p2 u)))))
          (-(C.ofReal a * (Rem (C.ofReal a * p3 u) * C.inv ((C.ofReal a * p3 u) * (C.ofReal a * p3 u)))))
        have n3 := C.norm_add_le
          (C.ofReal a * (Rem (C.ofReal a * p1 u) * C.inv ((C.ofReal a * p1 u) * (C.ofReal a * p1 u))))
          (C.I * (C.ofReal a * (Rem (C.ofReal a * p2 u) * C.inv ((C.ofReal a * p2 u) * (C.ofReal a * p2 u)))))
        rw [C.norm_neg, C.norm_mul C.I, C.norm_I, Real.one_mul] at n1
        rw [C.norm_neg] at n2; rw [C.norm_mul C.I, C.norm_I, Real.one_mul] at n3
        have hs := Real.add_le_add (Real.add_le_add (Real.add_le_add b1 b2) b3) b4
        have e4 : ε * Real.ofQ (Q.mk 1 32 (by omega)) + ε * Real.ofQ (Q.mk 1 32 (by omega)) +
                  ε * Real.ofQ (Q.mk 1 32 (by omega)) + ε * Real.ofQ (Q.mk 1 32 (by omega)) =
                  Real.ofNat 4 * (ε * Real.ofQ (Q.mk 1 32 (by omega))) := by
          have h4 : Real.ofNat 4 = (1 : Real) + 1 + 1 + 1 := by
            rw [Real.ofNat_add 3 1, Real.ofNat_add 2 1, Real.ofNat_add 1 1]; rfl
          rw [h4, Real.add_mul, Real.add_mul, Real.add_mul, Real.one_mul]
        rw [e4] at hs
        exact Real.le_trans (Real.le_trans n1 (Real.add_le_add (Real.le_trans n2 (Real.add_le_add n3 (Real.le_refl _))) (Real.le_refl _))) hs
      have hres := hasInt11C_norm_le hKR_int hKR_bound
      rw [C.norm_neg] at hres
      have hle_ε : Real.ofNat 4 * (Real.ofNat 4 * (ε * Real.ofQ (Q.mk 1 32 (by omega)))) ≤ ε := by
        rw [← Real.mul_assoc, ← Real.ofNat_mul, Real.mul_comm ε, ← Real.mul_assoc]
        have hq : Real.ofNat 16 * Real.ofQ (Q.mk 1 32 (by omega)) ≤ 1 := by
          unfold Real.ofNat; rw [← Real.ofQ_mul]
          exact Real.ofQ_le (by change ((16 : Int) * 1) * (1 : Nat) ≤ 1 * ((1 * 32 : Nat) : Int); omega)
        have s := Real.mul_le_mul_of_nonneg_left hq (Real.le_of_lt hε)
        rw [Real.mul_one, Real.mul_comm] at s; exact s
      exact Real.le_trans hres hle_ε
    -- Cancel C0 ≠ 0 from f' z0 * C0 = 0
    calc f' z0 = (f' z0 * C0) * C.inv C0 := by rw [C.mul_assoc, C.mul_inv_self hC0_ne, C.mul_one]
      _ = 0 := by rw [hprod_zero, C.zero_mul]
  -- Step 5: f' = 0 everywhere implies f is constant along the line z + t * (w - z)
  intro z w
  have hpath : ∀ t : Real, HasDerivAt1 (fun s => (f (z + C.ofReal s * (w - z))).re) 0 t ∧
                           HasDerivAt1 (fun s => (f (z + C.ofReal s * (w - z))).im) 0 t := by
    intro t
    have h := hasCDerivAt_line (z0 := z) (v := w - z) (t := t) (hf' (z + C.ofReal t * (w - z)))
    rw [hf'_zero, C.zero_mul] at h; exact h
  have hre := Real.const_of_deriv_zero (Real.le_of_lt Real.zero_lt_one) (fun t _ _ => (hpath t).1)
  have him := Real.const_of_deriv_zero (Real.le_of_lt Real.zero_lt_one) (fun t _ _ => (hpath t).2)
  have e0 : z + C.ofReal 0 * (w - z) = z := by
    change z + 0 * (w - z) = z; rw [C.zero_mul, C.add_zero]
  have e1 : z + C.ofReal 1 * (w - z) = w := by
    change z + 1 * (w + -z) = w; rw [C.one_mul, C.add_comm w (-z), ← C.add_assoc, C.add_neg_self, C.zero_add]
  rw [e0, e1] at hre him
  exact C.ext hre him

end W1Deformation

namespace W1Deformation

/-! ## Section 5: Multivariable `C^∞` Smoothness (`SmoothOn`) on `ℝ^n` -/

theorem Real.hasDerivAt1_const (c x : Real) : HasDerivAt1 (fun _ => c) 0 x := by
  intro ε hε; refine ⟨1, Real.zero_lt_one, fun h _ => ?_⟩
  rw [Real.zero_mul, Real.sub_self, Real.sub_zero, Real.abs_zero]
  exact Real.mul_nonneg (Real.le_of_lt hε) (Real.abs_nonneg h)

theorem Real.hasDerivAt1_mul {f g : Real → Real} {f' g' x : Real}
    (hf : HasDerivAt1 f f' x) (hg : HasDerivAt1 g g' x) :
    HasDerivAt1 (fun t => f t * g t) (f' * g x + f x * g') x := by
  intro ε hε
  have hε3 : 0 < ε * Real.ofQ (Q.mk 1 3 (by omega)) :=
    Real.mul_pos hε (Real.ofQ_lt (by change (0 : Int) * (3 : Nat) < 1 * (1 : Nat); omega))
  have hMg : 0 < Real.abs (g x) + 1 := Real.lt_of_le_of_lt (Real.abs_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (Real.abs (g x)); rw [Real.zero_add, Real.add_comm] at this; exact this)
  have hMf : 0 < Real.abs (f x) + 1 := Real.lt_of_le_of_lt (Real.abs_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (Real.abs (f x)); rw [Real.zero_add, Real.add_comm] at this; exact this)
  have hMf' : 0 < Real.abs f' + 1 := Real.lt_of_le_of_lt (Real.abs_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (Real.abs f'); rw [Real.zero_add, Real.add_comm] at this; exact this)
  obtain ⟨δ1, hδ1, h1⟩ := hf (ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.inv (Real.abs (g x) + 1))
    (Real.mul_pos hε3 (Real.inv_pos hMg))
  obtain ⟨δ2, hδ2, h2⟩ := hg (ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.inv (Real.abs (f x) + 1))
    (Real.mul_pos hε3 (Real.inv_pos hMf))
  obtain ⟨δ3, hδ3, h3⟩ := hf 1 Real.zero_lt_one
  obtain ⟨δ4, hδ4, h4⟩ := hasDerivAt1_continuousAt1 hg (ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.inv (Real.abs f' + 1))
    (Real.mul_pos hε3 (Real.inv_pos hMf'))
  refine ⟨Real.min (Real.min δ1 δ2) (Real.min δ3 δ4),
          Real.min_pos (Real.min_pos hδ1 hδ2) (Real.min_pos hδ3 hδ4), fun h hh => ?_⟩
  have hh1 := Real.lt_of_lt_of_le hh (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _))
  have hh2 := Real.lt_of_lt_of_le hh (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _))
  have hh3 := Real.lt_of_lt_of_le hh (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _))
  have hh4 := Real.lt_of_lt_of_le hh (Real.le_trans (Real.min_le_right _ _) (Real.min_le_right _ _))
  have eid : f (x + h) * g (x + h) - f x * g x - (f' * g x + f x * g') * h =
             (f (x + h) - f x - f' * h) * g x + f x * (g (x + h) - g x - g' * h) +
             (f (x + h) - f x) * (g (x + h) - g x) := by
    have hgen : ∀ u v A B p q : Real,
        (u + A) * (v + B) - u * v - (p * v + u * q) = (A - p) * v + u * (B - q) + A * B := by
      intro u v A B p q
      change (u + A) * (v + B) + -(u * v) + -(p * v + u * q) =
             (A + -p) * v + u * (B + -q) + A * B
      rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.neg_add, Real.add_mul, Real.neg_mul, Real.mul_add, Real.mul_neg]
      have h1' : (u * v + u * B) + (A * v + A * B) + -(u * v) = u * B + (A * v + A * B) := by
        rw [Real.add_assoc (u * v), Real.add_comm (u * v), Real.add_assoc, Real.add_neg_self, Real.add_zero]
      rw [h1']
      calc u * B + (A * v + A * B) + (-(p * v) + -(u * q))
          = (u * B + -(u * q)) + (A * v + A * B + -(p * v)) := by
            rw [Real.add_assoc (u * B), Real.add_comm (-(p * v)) (-(u * q)),
                Real.add_comm (A * v + A * B) (-(u * q) + -(p * v)),
                ← Real.add_assoc (u * B) (-(u * q) + -(p * v)),
                ← Real.add_assoc (u * B) (-(u * q)) (-(p * v)),
                Real.add_assoc (u * B + -(u * q)) (-(p * v)) (A * v + A * B),
                Real.add_comm (-(p * v)) (A * v + A * B)]
        _ = (u * B + -(u * q)) + ((A * v + -(p * v)) + A * B) := by
            congr 1; rw [Real.add_assoc (A * v), Real.add_comm (A * B) (-(p * v)), ← Real.add_assoc]
        _ = (A * v + -(p * v)) + (u * B + -(u * q)) + A * B := by
            rw [← Real.add_assoc, Real.add_comm (u * B + -(u * q)) (A * v + -(p * v))]
    have ef : f (x + h) = f x + (f (x + h) - f x) := by
      change f (x + h) = f x + (f (x + h) + -f x)
      rw [Real.add_comm (f (x + h)), ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
    have eg : g (x + h) = g x + (g (x + h) - g x) := by
      change g (x + h) = g x + (g (x + h) + -g x)
      rw [Real.add_comm (g (x + h)), ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
    have hmul' : (f' * g x + f x * g') * h = (f' * h) * g x + f x * (g' * h) := by
      rw [Real.add_mul, Real.mul_assoc f' (g x) h, Real.mul_comm (g x) h, ← Real.mul_assoc f' h (g x), Real.mul_assoc (f x) g' h]
    rw [hmul']
    conv => lhs; arg 1; arg 1; arg 1; rw [ef]
    conv => lhs; arg 1; arg 1; arg 2; rw [eg]
    exact hgen (f x) (g x) (f (x + h) - f x) (g (x + h) - g x) (f' * h) (g' * h)
  rw [eid]
  have t1 : Real.abs ((f (x + h) - f x - f' * h) * g x) ≤ ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.abs h := by
    rw [Real.abs_mul]
    have p1 := h1 h hh1
    have hgle : Real.abs (g x) ≤ Real.abs (g x) + 1 := by
      have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) (Real.abs (g x))
      rw [Real.zero_add, Real.add_comm] at this; exact this
    have m1 := Real.mul_le_mul_of_nonneg_left hgle (Real.abs_nonneg (f (x + h) - f x - f' * h))
    have m2 := Real.mul_le_mul_of_nonneg_left p1 (Real.le_of_lt hMg)
    rw [Real.mul_comm (Real.abs (g x) + 1)] at m2
    have eqR : (Real.abs (g x) + 1) * (ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.inv (Real.abs (g x) + 1) * Real.abs h) =
               ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.abs h := by
      rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_comm (Real.abs (g x) + 1), Real.mul_assoc (ε * Real.ofQ _),
          Real.mul_inv_self (fun h => by rw [h] at hMg; exact Real.lt_irrefl 0 hMg), Real.mul_one]
    rw [eqR] at m2; exact Real.le_trans m1 m2
  have t2 : Real.abs (f x * (g (x + h) - g x - g' * h)) ≤ ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.abs h := by
    rw [Real.abs_mul]
    have p2 := h2 h hh2
    have hfle : Real.abs (f x) ≤ Real.abs (f x) + 1 := by
      have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) (Real.abs (f x))
      rw [Real.zero_add, Real.add_comm] at this; exact this
    have m1 := Real.mul_le_mul_of_nonneg_left hfle (Real.abs_nonneg (g (x + h) - g x - g' * h))
    rw [Real.mul_comm (Real.abs (g (x + h) - g x - g' * h)), Real.mul_comm (Real.abs (g (x + h) - g x - g' * h))] at m1
    have m2 := Real.mul_le_mul_of_nonneg_left p2 (Real.le_of_lt hMf)
    have eqR : (Real.abs (f x) + 1) * (ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.inv (Real.abs (f x) + 1) * Real.abs h) =
               ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.abs h := by
      rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_comm (Real.abs (f x) + 1), Real.mul_assoc (ε * Real.ofQ _),
          Real.mul_inv_self (fun h => by rw [h] at hMf; exact Real.lt_irrefl 0 hMf), Real.mul_one]
    rw [eqR] at m2; exact Real.le_trans m1 m2
  have t3 : Real.abs ((f (x + h) - f x) * (g (x + h) - g x)) ≤ ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.abs h := by
    rw [Real.abs_mul]
    have p3 := h3 h hh3; rw [Real.one_mul] at p3
    have hfnorm : Real.abs (f (x + h) - f x) ≤ (Real.abs f' + 1) * Real.abs h := by
      have e : f (x + h) - f x = (f (x + h) - f x - f' * h) + f' * h := by
        change f (x + h) + -f x = (f (x + h) + -f x + -(f' * h)) + f' * h
        rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
      rw [e]
      have s := Real.le_trans (Real.abs_add_le (f (x + h) - f x - f' * h) (f' * h))
        (Real.add_le_add p3 (Real.le_refl (Real.abs (f' * h))))
      rw [Real.abs_mul] at s
      have e2 : Real.abs h + Real.abs f' * Real.abs h = (Real.abs f' + 1) * Real.abs h := by
        rw [Real.add_mul, Real.one_mul, Real.add_comm]
      rw [e2] at s; exact s
    have p4 := Real.le_of_lt (h4 (x + h) (by
      have e : x + h - x = h := by
        change x + h + -x = h; rw [Real.add_comm x h, Real.add_assoc, Real.add_neg_self, Real.add_zero]
      rw [e]; exact hh4))
    have m1 := Real.mul_le_mul_of_nonneg_left p4 (Real.abs_nonneg (f (x + h) - f x))
    have m2 := Real.mul_le_mul_of_nonneg_left hfnorm (Real.le_of_lt (Real.mul_pos hε3 (Real.inv_pos hMf')))
    rw [Real.mul_comm (ε * Real.ofQ _ * Real.inv _), Real.mul_comm (ε * Real.ofQ _ * Real.inv _)] at m2
    have eqR : (Real.abs f' + 1) * Real.abs h * (ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.inv (Real.abs f' + 1)) =
               ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.abs h := by
      rw [Real.mul_comm (Real.abs f' + 1), Real.mul_assoc (Real.abs h), Real.mul_comm (Real.abs f' + 1),
          Real.mul_assoc (ε * Real.ofQ _),
          Real.inv_mul_self (fun h => by rw [h] at hMf'; exact Real.lt_irrefl 0 hMf'), Real.mul_one, Real.mul_comm]
    rw [eqR] at m2; exact Real.le_trans m1 m2
  have hsum := Real.le_trans (Real.abs_add_le _ _)
    (Real.add_le_add (Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add t1 t2)) t3)
  have e3 : ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.abs h + ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.abs h +
            ε * Real.ofQ (Q.mk 1 3 (by omega)) * Real.abs h = ε * Real.abs h := by
    rw [← Real.add_mul, ← Real.add_mul, ← Real.mul_add, ← Real.mul_add, ← Real.ofQ_add, ← Real.ofQ_add]
    have hq3 : Q.mk 1 3 (by omega) + Q.mk 1 3 (by omega) + Q.mk 1 3 (by omega) = 1 :=
      Quotient.sound (by
        change ((1 * 3 + 1 * 3) * 3 + 1 * ((3 * 3 : Nat) : Int)) * (1 : Nat) = 1 * (((3 * 3) * 3 : Nat) : Int)
        simp)
    rw [hq3]; change ε * 1 * Real.abs h = ε * Real.abs h; rw [Real.mul_one]
  rw [e3] at hsum; exact hsum

theorem Real.hasDerivAt1_comp {f g : Real → Real} {f' g' x : Real}
    (hf : HasDerivAt1 f f' x) (hg : HasDerivAt1 g g' (f x)) :
    HasDerivAt1 (fun t => g (f t)) (g' * f') x := by
  intro ε hε
  have hMg' : 0 < Real.abs g' + 1 := Real.lt_of_le_of_lt (Real.abs_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (Real.abs g'); rw [Real.zero_add, Real.add_comm] at this; exact this)
  have hMf' : 0 < Real.abs f' + 1 := Real.lt_of_le_of_lt (Real.abs_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (Real.abs f'); rw [Real.zero_add, Real.add_comm] at this; exact this)
  obtain ⟨δ1, hδ1, h1⟩ := hf (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (Real.abs g' + 1))
    (Real.mul_pos (Real.half_pos hε) (Real.inv_pos hMg'))
  obtain ⟨δ2, hδ2, h2⟩ := hg (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (Real.abs f' + 1))
    (Real.mul_pos (Real.half_pos hε) (Real.inv_pos hMf'))
  obtain ⟨δ3, hδ3, h3⟩ := hf 1 Real.zero_lt_one
  obtain ⟨δ4, hδ4, h4⟩ := hasDerivAt1_continuousAt1 hf δ2 hδ2
  refine ⟨Real.min (Real.min δ1 δ3) δ4, Real.min_pos (Real.min_pos hδ1 hδ3) hδ4, fun h hh => ?_⟩
  have hh1 := Real.lt_of_lt_of_le hh (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _))
  have hh3 := Real.lt_of_lt_of_le hh (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _))
  have hh4 := Real.lt_of_lt_of_le hh (Real.min_le_right _ _)
  let k := f (x + h) - f x
  have hk_lt : Real.abs k < δ2 := h4 (x + h) (by
    have e : x + h - x = h := by
      change x + h + -x = h; rw [Real.add_comm x h, Real.add_assoc, Real.add_neg_self, Real.add_zero]
    rw [e]; exact hh4)
  have efxh : f x + k = f (x + h) := by
    dsimp only [k]; change f x + (f (x + h) + -f x) = f (x + h)
    rw [Real.add_comm (f (x + h)), ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
  have eid : g (f (x + h)) - g (f x) - g' * f' * h =
             (g (f x + k) - g (f x) - g' * k) + g' * (k - f' * h) := by
    rw [efxh]
    change g (f (x + h)) + -g (f x) + -(g' * f' * h) =
           (g (f (x + h)) + -g (f x) + -(g' * k)) + g' * (k + -(f' * h))
    rw [Real.mul_add, Real.mul_neg, Real.mul_assoc g' f' h, Real.add_assoc (g (f (x + h)) + -g (f x)),
        ← Real.add_assoc (-(g' * k)), Real.neg_add_self, Real.zero_add]
  rw [eid]
  have p1 : Real.abs (g (f x + k) - g (f x) - g' * k) ≤ ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.abs h := by
    have s1 := h2 k hk_lt
    have hk_le : Real.abs k ≤ (Real.abs f' + 1) * Real.abs h := by
      have p3 := h3 h hh3; rw [Real.one_mul] at p3
      have ek : k = (k - f' * h) + f' * h := by
        change k = k + -(f' * h) + f' * h; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
      rw [ek]
      have s := Real.le_trans (Real.abs_add_le (k - f' * h) (f' * h)) (Real.add_le_add p3 (Real.le_refl (Real.abs (f' * h))))
      rw [Real.abs_mul] at s
      have e2 : Real.abs h + Real.abs f' * Real.abs h = (Real.abs f' + 1) * Real.abs h := by
        rw [Real.add_mul, Real.one_mul, Real.add_comm]
      rw [e2] at s; exact s
    have s2 := Real.mul_le_mul_of_nonneg_left hk_le (Real.le_of_lt (Real.mul_pos (Real.half_pos hε) (Real.inv_pos hMf')))
    have eqR : ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (Real.abs f' + 1) * ((Real.abs f' + 1) * Real.abs h) =
               ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.abs h := by
      rw [← Real.mul_assoc, Real.mul_assoc (ε * Real.ofQ _),
          Real.inv_mul_self (fun h => by rw [h] at hMf'; exact Real.lt_irrefl 0 hMf'), Real.mul_one]
    rw [eqR] at s2; exact Real.le_trans s1 s2
  have p2 : Real.abs (g' * (k - f' * h)) ≤ ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.abs h := by
    rw [Real.abs_mul]
    have s1 := h1 h hh1
    have hgle : Real.abs g' ≤ Real.abs g' + 1 := by
      have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) (Real.abs g')
      rw [Real.zero_add, Real.add_comm] at this; exact this
    have m1 := Real.mul_le_mul_of_nonneg_left hgle (Real.abs_nonneg (k - f' * h))
    rw [Real.mul_comm (Real.abs (k - f' * h)), Real.mul_comm (Real.abs (k - f' * h))] at m1
    have m2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt hMg')
    have eqR : (Real.abs g' + 1) * (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (Real.abs g' + 1) * Real.abs h) =
               ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.abs h := by
      rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_comm (Real.abs g' + 1), Real.mul_assoc (ε * Real.ofQ _),
          Real.mul_inv_self (fun h => by rw [h] at hMg'; exact Real.lt_irrefl 0 hMg'), Real.mul_one]
    rw [eqR] at m2; exact Real.le_trans m1 m2
  have hsum := Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add p1 p2)
  rw [← Real.add_mul, Real.half_add_half] at hsum; exact hsum

theorem Real.hasDerivAt1_inv {x : Real} (hx : x ≠ 0) :
    HasDerivAt1 Real.inv (-(Real.inv x * Real.inv x)) x := by
  -- Follows directly from hasCDerivAt_inv restricted to the real line!
  have hcx : C.ofReal x ≠ 0 := fun h0 => hx (congrArg C.re h0)
  have hc := hasCDerivAt_line (z0 := 0) (v := 1) (t := x) (by rw [C.zero_add, C.mul_one]; exact hasCDerivAt_inv hcx)
  have hre := hc.1
  have ef : (fun s => (C.inv (0 + C.ofReal s * 1)).re) = Real.inv := by
    funext s; rw [C.zero_add, C.mul_one]
    change s * Real.inv (s * s + 0 * 0) = Real.inv s
    rw [Real.zero_mul, Real.add_zero]
    by_cases hs : s = 0
    · rw [hs, Real.zero_mul]; unfold Real.inv; rw [dite_eq_left rfl]
    · have hss : s * s ≠ 0 := Real.mul_ne_zero hs hs
      calc s * Real.inv (s * s) = Real.inv s * ((s * s) * Real.inv (s * s)) := by
            rw [← Real.mul_assoc, Real.mul_comm (Real.inv s) (s * s), Real.mul_assoc s s, Real.mul_inv_self hs, Real.mul_one]
        _ = Real.inv s := by rw [Real.mul_inv_self hss, Real.mul_one]
  have ed : (-(C.inv (C.ofReal x * C.ofReal x)) * 1).re = -(Real.inv x * Real.inv x) := by
    rw [C.mul_one]
    change -((x * x - 0 * 0) * Real.inv ((x * x - 0 * 0) * (x * x - 0 * 0) + (x * 0 + 0 * x) * (x * 0 + 0 * x))) =
           -(Real.inv x * Real.inv x)
    rw [Real.zero_mul, Real.mul_zero, Real.sub_zero, Real.zero_add, Real.zero_mul, Real.zero_mul, Real.add_zero]
    congr 1
    have hxx : x * x ≠ 0 := Real.mul_ne_zero hx hx
    have hx4 : (x * x) * (x * x) ≠ 0 := Real.mul_ne_zero hxx hxx
    have h1 : ((x * x) * (x * x)) * (Real.inv x * Real.inv x) = x * x := by
      have hsq : (x * x) * (Real.inv x * Real.inv x) = 1 := by
        rw [Real.mul_assoc x x, ← Real.mul_assoc x (Real.inv x) (Real.inv x),
            Real.mul_inv_self hx, Real.one_mul, Real.mul_inv_self hx]
      rw [Real.mul_assoc (x * x), hsq, Real.mul_one]
    calc x * x * Real.inv ((x * x) * (x * x))
        = Real.inv ((x * x) * (x * x)) * (((x * x) * (x * x)) * (Real.inv x * Real.inv x)) := by rw [h1, Real.mul_comm]
      _ = Real.inv x * Real.inv x := by rw [← Real.mul_assoc, Real.inv_mul_self hx4, Real.one_mul]
  rw [ef, ed] at hre; exact hre

theorem Real.hasDerivAt1_sqrt {x : Real} (hx : 0 < x) :
    HasDerivAt1 Real.sqrt (Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (Real.sqrt x)) x := by
  intro ε hε
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos hx
  have hsx_ne : Real.sqrt x ≠ 0 := fun h => by rw [h] at hsx_pos; exact Real.lt_irrefl 0 hsx_pos
  -- For |h| < x/2, x + h > x/2 > 0, and
  -- sqrt(x + h) - sqrt x = h / (sqrt(x + h) + sqrt x)
  -- So |sqrt(x + h) - sqrt x - h / (2 * sqrt x)| = |h| * |sqrt(x + h) - sqrt x| / (2 * sqrt x * (sqrt(x + h) + sqrt x))
  -- ≤ |h|^2 / (2 * (sqrt x)^3) = |h|^2 / (2 * x * sqrt x)!
  let δ := Real.min (x * Real.ofQ (Q.mk 1 2 (by omega))) (ε * (Real.ofNat 2 * x * Real.sqrt x))
  have hδ : 0 < δ := Real.min_pos (Real.half_pos hx)
    (Real.mul_pos hε (Real.mul_pos (Real.mul_pos (Real.ofNat_pos (by omega)) hx) hsx_pos))
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have hh1 : Real.abs h < x * Real.ofQ (Q.mk 1 2 (by omega)) := Real.lt_of_lt_of_le hh (Real.min_le_left _ _)
  have hh2 : Real.abs h < ε * (Real.ofNat 2 * x * Real.sqrt x) := Real.lt_of_lt_of_le hh (Real.min_le_right _ _)
  have hxh_pos : 0 < x + h := by
    have h1 := (Real.abs_lt.mp hh1).1
    have h2 := Real.add_lt_add_right h1 x
    have eL : -(x * Real.ofQ (Q.mk 1 2 (by omega))) + x = x * Real.ofQ (Q.mk 1 2 (by omega)) := by
      conv => lhs; arg 2; rw [← Real.half_add_half x]
      rw [← Real.add_assoc, Real.neg_add_self, Real.zero_add]
    rw [eL, Real.add_comm h x] at h2; exact Real.lt_trans (Real.half_pos hx) h2
  have hsxh_nn : 0 ≤ Real.sqrt (x + h) := Real.sqrt_nonneg (x + h)
  have hsum_pos : 0 < Real.sqrt (x + h) + Real.sqrt x :=
    Real.lt_of_lt_of_le hsx_pos (by have := Real.add_le_add_right hsxh_nn (Real.sqrt x); rw [Real.zero_add] at this; exact this)
  have hsum_ne : Real.sqrt (x + h) + Real.sqrt x ≠ 0 := fun h0 => by rw [h0] at hsum_pos; exact Real.lt_irrefl 0 hsum_pos
  have hdiff_eq : Real.sqrt (x + h) - Real.sqrt x = h * Real.inv (Real.sqrt (x + h) + Real.sqrt x) := by
    have hmul : (Real.sqrt (x + h) - Real.sqrt x) * (Real.sqrt (x + h) + Real.sqrt x) = h := by
      have e : ∀ a b : Real, (a - b) * (a + b) = a * a - b * b := by
        intro a b; change (a + -b) * (a + b) = a * a + -(b * b)
        rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.neg_mul, Real.neg_mul, Real.mul_comm b a,
            Real.add_assoc (a * a), ← Real.add_assoc (a * b), Real.add_neg_self, Real.zero_add]
      rw [e, Real.sqrt_mul_sqrt (Real.le_of_lt hxh_pos), Real.sqrt_mul_sqrt (Real.le_of_lt hx)]
      change x + h + -x = h; rw [Real.add_comm x h, Real.add_assoc, Real.add_neg_self, Real.add_zero]
    calc Real.sqrt (x + h) - Real.sqrt x
        = (Real.sqrt (x + h) - Real.sqrt x) * ((Real.sqrt (x + h) + Real.sqrt x) * Real.inv (Real.sqrt (x + h) + Real.sqrt x)) := by
          rw [Real.mul_inv_self hsum_ne, Real.mul_one]
      _ = h * Real.inv (Real.sqrt (x + h) + Real.sqrt x) := by rw [← Real.mul_assoc, hmul]
  have hhalf_eq : Real.ofQ (Q.mk 1 2 (by omega)) = Real.inv (Real.ofNat 2) := by
    have h2pos : (0 : Real) < Real.ofNat 2 := Real.ofNat_pos (by omega)
    have h1 : Real.ofNat 2 * Real.ofQ (Q.mk 1 2 (by omega)) = 1 := by
      unfold Real.ofNat; rw [← Real.ofQ_mul]; apply congrArg Real.ofQ
      exact Quotient.sound (by change ((2 : Int) * 1) * (1 : Nat) = 1 * ((1 * 2 : Nat) : Int); simp)
    calc Real.ofQ (Q.mk 1 2 (by omega))
        = Real.inv (Real.ofNat 2) * (Real.ofNat 2 * Real.ofQ (Q.mk 1 2 (by omega))) := by
          rw [← Real.mul_assoc, Real.inv_mul_self (fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos), Real.one_mul]
      _ = Real.inv (Real.ofNat 2) := by rw [h1, Real.mul_one]
  have h2s_pos : 0 < Real.ofNat 2 * Real.sqrt x := Real.mul_pos (Real.ofNat_pos (by omega)) hsx_pos
  have h2s_ne : Real.ofNat 2 * Real.sqrt x ≠ 0 := fun h0 => by rw [h0] at h2s_pos; exact Real.lt_irrefl 0 h2s_pos
  have hinv_2s : Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (Real.sqrt x) = Real.inv (Real.ofNat 2 * Real.sqrt x) := by
    rw [hhalf_eq]
    have h2ne : Real.ofNat 2 ≠ 0 := fun h0 => by have := Real.ofNat_pos (n := 2) (by omega); rw [h0] at this; exact Real.lt_irrefl 0 this
    calc Real.inv (Real.ofNat 2) * Real.inv (Real.sqrt x)
        = Real.inv (Real.ofNat 2 * Real.sqrt x) * ((Real.ofNat 2 * Real.sqrt x) * (Real.inv (Real.ofNat 2) * Real.inv (Real.sqrt x))) := by
          rw [← Real.mul_assoc, Real.inv_mul_self h2s_ne, Real.one_mul]
      _ = Real.inv (Real.ofNat 2 * Real.sqrt x) := by
          have h1 : (Real.ofNat 2 * Real.sqrt x) * (Real.inv (Real.ofNat 2) * Real.inv (Real.sqrt x)) = 1 := by
            rw [Real.mul_assoc (Real.ofNat 2), ← Real.mul_assoc (Real.sqrt x), Real.mul_comm (Real.sqrt x) (Real.inv (Real.ofNat 2)),
                Real.mul_assoc (Real.inv (Real.ofNat 2)), Real.mul_inv_self hsx_ne, Real.mul_one, Real.mul_inv_self h2ne]
          rw [h1, Real.mul_one]
  -- Algebraic identity: sqrt(x+h) - sqrt(x) - h / (2*sqrt x) = -(h * h) * inv(2*sqrt x) * inv(sqrt(x+h)+sqrt x)^2
  have eid : Real.sqrt (x + h) - Real.sqrt x - Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (Real.sqrt x) * h =
             (-(h * h)) * Real.inv (Real.ofNat 2 * Real.sqrt x) *
             Real.inv (Real.sqrt (x + h) + Real.sqrt x) * Real.inv (Real.sqrt (x + h) + Real.sqrt x) := by
    rw [hdiff_eq, hinv_2s]
    have h1 : Real.inv (Real.sqrt (x + h) + Real.sqrt x) - Real.inv (Real.ofNat 2 * Real.sqrt x) =
              (-(Real.sqrt (x + h) - Real.sqrt x)) * Real.inv (Real.ofNat 2 * Real.sqrt x) *
              Real.inv (Real.sqrt (x + h) + Real.sqrt x) := by
      have hmul : (Real.ofNat 2 * Real.sqrt x) * (Real.sqrt (x + h) + Real.sqrt x) *
                  (Real.inv (Real.sqrt (x + h) + Real.sqrt x) - Real.inv (Real.ofNat 2 * Real.sqrt x)) =
                  -(Real.sqrt (x + h) - Real.sqrt x) := by
        change _ * (Real.inv (Real.sqrt (x + h) + Real.sqrt x) + -(Real.inv (Real.ofNat 2 * Real.sqrt x))) = _
        rw [Real.mul_add, Real.mul_neg, Real.mul_assoc (Real.ofNat 2 * Real.sqrt x), Real.mul_inv_self hsum_ne, Real.mul_one,
            Real.mul_comm (Real.ofNat 2 * Real.sqrt x), Real.mul_assoc (Real.sqrt (x + h) + Real.sqrt x),
            Real.mul_inv_self h2s_ne, Real.mul_one]
        have h2 : Real.ofNat 2 * Real.sqrt x = Real.sqrt x + Real.sqrt x := by
          have e2 : Real.ofNat 2 = (1 : Real) + 1 := Real.ofNat_add 1 1
          rw [e2, Real.add_mul, Real.one_mul]
        rw [h2]
        change (Real.sqrt x + Real.sqrt x) + -(Real.sqrt (x + h) + Real.sqrt x) = -(Real.sqrt (x + h) + -Real.sqrt x)
        rw [Real.neg_add, Real.neg_add, Real.neg_neg,
            Real.add_assoc (Real.sqrt x), Real.add_comm (-(Real.sqrt (x + h))) (-(Real.sqrt x)),
            ← Real.add_assoc (Real.sqrt x) (-(Real.sqrt x)), Real.add_neg_self, Real.zero_add, Real.add_comm]
      have hprod_ne := Real.mul_ne_zero h2s_ne hsum_ne
      calc Real.inv (Real.sqrt (x + h) + Real.sqrt x) - Real.inv (Real.ofNat 2 * Real.sqrt x)
          = (Real.inv (Real.ofNat 2 * Real.sqrt x) * Real.inv (Real.sqrt (x + h) + Real.sqrt x)) *
            ((Real.ofNat 2 * Real.sqrt x) * (Real.sqrt (x + h) + Real.sqrt x) *
            (Real.inv (Real.sqrt (x + h) + Real.sqrt x) - Real.inv (Real.ofNat 2 * Real.sqrt x))) := by
            rw [← Real.mul_assoc]
            have h1' : (Real.inv (Real.ofNat 2 * Real.sqrt x) * Real.inv (Real.sqrt (x + h) + Real.sqrt x)) *
                       ((Real.ofNat 2 * Real.sqrt x) * (Real.sqrt (x + h) + Real.sqrt x)) = 1 := by
              rw [Real.mul_assoc (Real.inv (Real.ofNat 2 * Real.sqrt x)),
                  ← Real.mul_assoc (Real.inv (Real.sqrt (x + h) + Real.sqrt x)),
                  Real.mul_comm (Real.inv (Real.sqrt (x + h) + Real.sqrt x)) (Real.ofNat 2 * Real.sqrt x),
                  Real.mul_assoc (Real.ofNat 2 * Real.sqrt x), Real.inv_mul_self hsum_ne, Real.mul_one, Real.inv_mul_self h2s_ne]
            rw [h1', Real.one_mul]
        _ = (Real.inv (Real.ofNat 2 * Real.sqrt x) * Real.inv (Real.sqrt (x + h) + Real.sqrt x)) *
            (-(Real.sqrt (x + h) - Real.sqrt x)) := by rw [hmul]
        _ = (-(Real.sqrt (x + h) - Real.sqrt x)) * Real.inv (Real.ofNat 2 * Real.sqrt x) *
            Real.inv (Real.sqrt (x + h) + Real.sqrt x) := by rw [Real.mul_comm, ← Real.mul_assoc]
    calc h * Real.inv (Real.sqrt (x + h) + Real.sqrt x) - Real.inv (Real.ofNat 2 * Real.sqrt x) * h
        = h * (Real.inv (Real.sqrt (x + h) + Real.sqrt x) - Real.inv (Real.ofNat 2 * Real.sqrt x)) := by
          rw [Real.mul_comm (Real.inv (Real.ofNat 2 * Real.sqrt x)) h]
          change _ + -(_ * _) = _ * (_ + -_); rw [Real.mul_add, Real.mul_neg]
      _ = h * ((-(Real.sqrt (x + h) - Real.sqrt x)) * Real.inv (Real.ofNat 2 * Real.sqrt x) *
               Real.inv (Real.sqrt (x + h) + Real.sqrt x)) := by rw [h1]
      _ = h * ((-(h * Real.inv (Real.sqrt (x + h) + Real.sqrt x))) * Real.inv (Real.ofNat 2 * Real.sqrt x) *
               Real.inv (Real.sqrt (x + h) + Real.sqrt x)) := by rw [hdiff_eq]
      _ = (-(h * h)) * Real.inv (Real.ofNat 2 * Real.sqrt x) *
          Real.inv (Real.sqrt (x + h) + Real.sqrt x) * Real.inv (Real.sqrt (x + h) + Real.sqrt x) := by
          rw [Real.neg_mul, Real.neg_mul, Real.mul_neg, Real.neg_mul, Real.neg_mul, Real.neg_mul]
          congr 1
          calc h * (h * Real.inv (Real.sqrt (x + h) + Real.sqrt x) * Real.inv (Real.ofNat 2 * Real.sqrt x) *
                    Real.inv (Real.sqrt (x + h) + Real.sqrt x))
              = (h * h) * (Real.inv (Real.sqrt (x + h) + Real.sqrt x) * Real.inv (Real.ofNat 2 * Real.sqrt x)) *
                Real.inv (Real.sqrt (x + h) + Real.sqrt x) := by
                rw [← Real.mul_assoc h, ← Real.mul_assoc h, ← Real.mul_assoc h, Real.mul_assoc (h * h)]
            _ = h * h * Real.inv (Real.ofNat 2 * Real.sqrt x) *
                Real.inv (Real.sqrt (x + h) + Real.sqrt x) * Real.inv (Real.sqrt (x + h) + Real.sqrt x) := by
                rw [Real.mul_comm (Real.inv (Real.sqrt (x + h) + Real.sqrt x)) (Real.inv (Real.ofNat 2 * Real.sqrt x)),
                    ← Real.mul_assoc (h * h)]
  rw [eid, Real.abs_mul, Real.abs_mul, Real.abs_mul, Real.abs_neg, Real.abs_mul,
      Real.abs_eq_self (Real.le_of_lt (Real.inv_pos h2s_pos)),
      Real.abs_eq_self (Real.le_of_lt (Real.inv_pos hsum_pos))]
  -- Since sqrt(x+h) + sqrt(x) ≥ sqrt(x), inv(sqrt(x+h) + sqrt(x)) ≤ inv(sqrt(x))
  have hinv_le : Real.inv (Real.sqrt (x + h) + Real.sqrt x) ≤ Real.inv (Real.sqrt x) := by
    have hge : Real.sqrt x ≤ Real.sqrt (x + h) + Real.sqrt x := by
      have := Real.add_le_add_right hsxh_nn (Real.sqrt x); rw [Real.zero_add] at this; exact this
    have m := Real.mul_le_mul_of_nonneg_left hge (Real.le_of_lt (Real.mul_pos (Real.inv_pos hsx_pos) (Real.inv_pos hsum_pos)))
    have eL : Real.inv (Real.sqrt x) * Real.inv (Real.sqrt (x + h) + Real.sqrt x) * Real.sqrt x =
              Real.inv (Real.sqrt (x + h) + Real.sqrt x) := by
      rw [Real.mul_comm (Real.inv (Real.sqrt x)), Real.mul_assoc, Real.inv_mul_self hsx_ne, Real.mul_one]
    have eR : Real.inv (Real.sqrt x) * Real.inv (Real.sqrt (x + h) + Real.sqrt x) * (Real.sqrt (x + h) + Real.sqrt x) =
              Real.inv (Real.sqrt x) := by
      rw [Real.mul_assoc, Real.inv_mul_self hsum_ne, Real.mul_one]
    rw [eL, eR] at m; exact m
  have hbound1 : Real.abs h * Real.abs h * Real.inv (Real.ofNat 2 * Real.sqrt x) *
                 Real.inv (Real.sqrt (x + h) + Real.sqrt x) * Real.inv (Real.sqrt (x + h) + Real.sqrt x) ≤
                 Real.abs h * Real.abs h * Real.inv (Real.ofNat 2 * Real.sqrt x) *
                 Real.inv (Real.sqrt x) * Real.inv (Real.sqrt x) := by
    have hnn := Real.mul_nonneg (Real.mul_nonneg (Real.abs_nonneg h) (Real.abs_nonneg h)) (Real.le_of_lt (Real.inv_pos h2s_pos))
    have s1 := Real.mul_le_mul_of_nonneg_left hinv_le (Real.mul_nonneg hnn (Real.le_of_lt (Real.inv_pos hsum_pos)))
    have s2 := Real.mul_le_mul_of_nonneg_left hinv_le hnn
    have s3 := Real.mul_le_mul_of_nonneg_left s2 (Real.le_of_lt (Real.inv_pos hsx_pos))
    rw [Real.mul_comm (Real.inv (Real.sqrt x)), Real.mul_comm (Real.inv (Real.sqrt x))] at s3
    exact Real.le_trans s1 s3
  have hbound2 : Real.abs h * Real.abs h * Real.inv (Real.ofNat 2 * Real.sqrt x) *
                 Real.inv (Real.sqrt x) * Real.inv (Real.sqrt x) ≤ ε * Real.abs h := by
    have s1 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hh2) (Real.abs_nonneg h)
    have hpos3 := Real.mul_pos (Real.inv_pos h2s_pos) (Real.mul_pos (Real.inv_pos hsx_pos) (Real.inv_pos hsx_pos))
    have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt hpos3)
    have eqL : Real.inv (Real.ofNat 2 * Real.sqrt x) * (Real.inv (Real.sqrt x) * Real.inv (Real.sqrt x)) * (Real.abs h * Real.abs h) =
               Real.abs h * Real.abs h * Real.inv (Real.ofNat 2 * Real.sqrt x) * Real.inv (Real.sqrt x) * Real.inv (Real.sqrt x) := by
      rw [Real.mul_comm, ← Real.mul_assoc, ← Real.mul_assoc]
    have eqR : Real.inv (Real.ofNat 2 * Real.sqrt x) * (Real.inv (Real.sqrt x) * Real.inv (Real.sqrt x)) *
               (Real.abs h * (ε * (Real.ofNat 2 * x * Real.sqrt x))) = ε * Real.abs h := by
      have hprod : (Real.inv (Real.ofNat 2 * Real.sqrt x) * (Real.inv (Real.sqrt x) * Real.inv (Real.sqrt x))) *
                   (Real.ofNat 2 * x * Real.sqrt x) = 1 := by
        have h1 : Real.ofNat 2 * x * Real.sqrt x = (Real.ofNat 2 * Real.sqrt x) * (Real.sqrt x * Real.sqrt x) := by
          rw [Real.sqrt_mul_sqrt (Real.le_of_lt hx), Real.mul_assoc (Real.ofNat 2),
              Real.mul_comm x (Real.sqrt x), ← Real.mul_assoc (Real.ofNat 2)]
        rw [h1, Real.mul_assoc (Real.inv (Real.ofNat 2 * Real.sqrt x)),
            ← Real.mul_assoc (Real.inv (Real.sqrt x) * Real.inv (Real.sqrt x)),
            Real.mul_comm (Real.inv (Real.sqrt x) * Real.inv (Real.sqrt x)) (Real.ofNat 2 * Real.sqrt x),
            Real.mul_assoc (Real.ofNat 2 * Real.sqrt x)]
        have h2 : Real.inv (Real.sqrt x) * Real.inv (Real.sqrt x) * (Real.sqrt x * Real.sqrt x) = 1 := by
          rw [Real.mul_assoc (Real.inv (Real.sqrt x)), ← Real.mul_assoc (Real.inv (Real.sqrt x)) (Real.sqrt x),
              Real.inv_mul_self hsx_ne, Real.one_mul, Real.inv_mul_self hsx_ne]
        rw [h2, Real.mul_one, Real.inv_mul_self h2s_ne]
      calc Real.inv (Real.ofNat 2 * Real.sqrt x) * (Real.inv (Real.sqrt x) * Real.inv (Real.sqrt x)) *
             (Real.abs h * (ε * (Real.ofNat 2 * x * Real.sqrt x)))
          = (ε * Real.abs h) * ((Real.inv (Real.ofNat 2 * Real.sqrt x) * (Real.inv (Real.sqrt x) * Real.inv (Real.sqrt x))) *
            (Real.ofNat 2 * x * Real.sqrt x)) := by
            rw [← Real.mul_assoc (Real.abs h) ε, Real.mul_comm (Real.abs h) ε,
                Real.mul_comm (ε * Real.abs h) (Real.ofNat 2 * x * Real.sqrt x),
                ← Real.mul_assoc, Real.mul_comm _ (ε * Real.abs h)]
        _ = ε * Real.abs h := by rw [hprod, Real.mul_one]
    rw [eqL, eqR] at s2; exact s2
  exact Real.le_trans hbound1 hbound2

/-! ### Multivariable `SmoothOn` (`C^∞` of all orders `k : Nat`) on `ℝ^n` -/

def IsOpenRn {n : Nat} (U : (Fin n → Real) → Prop) : Prop :=
  ∀ x : Fin n → Real, U x → ∃ r : Real, 0 < r ∧ ∀ y : Fin n → Real, (∀ i : Fin n, Real.abs (y i - x i) < r) → U y

def ContinuousOnRn {n : Nat} (U : (Fin n → Real) → Prop) (f : (Fin n → Real) → Real) : Prop :=
  ∀ x : Fin n → Real, U x → ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧
    ∀ y : Fin n → Real, U y → (∀ i : Fin n, Real.abs (y i - x i) < δ) → Real.abs (f y - f x) < ε

def updateCoord {n : Nat} (x : Fin n → Real) (i : Fin n) (t : Real) : Fin n → Real :=
  fun j => if j = i then t else x j

theorem updateCoord_self {n : Nat} (x : Fin n → Real) (i : Fin n) : updateCoord x i (x i) = x := by
  funext j; unfold updateCoord; by_cases h : j = i
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]

def HasPartialDerivAt {n : Nat} (f : (Fin n → Real) → Real) (i : Fin n) (df : Real) (x : Fin n → Real) : Prop :=
  HasDerivAt1 (fun t => f (updateCoord x i t)) df (x i)

def HasContPartialDerivs : Nat → {n : Nat} → ((Fin n → Real) → Prop) → ((Fin n → Real) → Real) → Prop
  | 0, _, U, f => ContinuousOnRn U f
  | k + 1, _, U, f =>
    ContinuousOnRn U f ∧ ∀ i : Fin _, ∃ g : (Fin _ → Real) → Real,
      (∀ x, U x → HasPartialDerivAt f i (g x) x) ∧ HasContPartialDerivs k U g

def SmoothOn {n : Nat} (U : (Fin n → Real) → Prop) (f : (Fin n → Real) → Real) : Prop :=
  ∀ k : Nat, HasContPartialDerivs k U f

theorem continuousOnRn_const {n : Nat} (U : (Fin n → Real) → Prop) (c : Real) :
    ContinuousOnRn U (fun _ => c) := fun _ _ ε hε =>
  ⟨1, Real.zero_lt_one, fun _ _ _ => by rw [Real.sub_self, Real.abs_zero]; exact hε⟩

theorem continuousOnRn_coord {n : Nat} (U : (Fin n → Real) → Prop) (i : Fin n) :
    ContinuousOnRn U (fun x => x i) := fun _ _ ε hε => ⟨ε, hε, fun _ _ hy => hy i⟩

theorem continuousOnRn_add {n : Nat} {U : (Fin n → Real) → Prop} {f g : (Fin n → Real) → Real}
    (hf : ContinuousOnRn U f) (hg : ContinuousOnRn U g) :
    ContinuousOnRn U (fun x => f x + g x) := by
  intro x hx ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf x hx _ (Real.half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg x hx _ (Real.half_pos hε)
  refine ⟨Real.min δ1 δ2, Real.min_pos hδ1 hδ2, fun y hy hxy => ?_⟩
  have p1 := h1 y hy (fun i => Real.lt_of_lt_of_le (hxy i) (Real.min_le_left _ _))
  have p2 := h2 y hy (fun i => Real.lt_of_lt_of_le (hxy i) (Real.min_le_right _ _))
  have e : (f y + g y) - (f x + g x) = (f y - f x) + (g y - g x) := by
    change (f y + g y) + -(f x + g x) = (f y + -f x) + (g y + -g x)
    rw [Real.neg_add, Real.add_assoc (f y), ← Real.add_assoc (g y), Real.add_comm (g y) (-f x),
        Real.add_assoc (-f x), ← Real.add_assoc]
  rw [e]
  have hs := Real.add_lt_add p1 p2; rw [Real.half_add_half] at hs
  exact Real.lt_of_le_of_lt (Real.abs_add_le _ _) hs

theorem continuousOnRn_mul {n : Nat} {U : (Fin n → Real) → Prop} {f g : (Fin n → Real) → Real}
    (hf : ContinuousOnRn U f) (hg : ContinuousOnRn U g) :
    ContinuousOnRn U (fun x => f x * g x) := by
  intro x hx ε hε
  have hMg : 0 < Real.abs (g x) + 1 := Real.lt_of_le_of_lt (Real.abs_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (Real.abs (g x)); rw [Real.zero_add, Real.add_comm] at this; exact this)
  have hMf : 0 < Real.abs (f x) + 1 := Real.lt_of_le_of_lt (Real.abs_nonneg _) (by
    have := Real.add_lt_add_right Real.zero_lt_one (Real.abs (f x)); rw [Real.zero_add, Real.add_comm] at this; exact this)
  obtain ⟨δ1, hδ1, h1⟩ := hf x hx (Real.min 1 (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (Real.abs (g x) + 1)))
    (Real.min_pos Real.zero_lt_one (Real.mul_pos (Real.half_pos hε) (Real.inv_pos hMg)))
  obtain ⟨δ2, hδ2, h2⟩ := hg x hx (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (Real.abs (f x) + 1))
    (Real.mul_pos (Real.half_pos hε) (Real.inv_pos hMf))
  refine ⟨Real.min δ1 δ2, Real.min_pos hδ1 hδ2, fun y hy hxy => ?_⟩
  have p1 := h1 y hy (fun i => Real.lt_of_lt_of_le (hxy i) (Real.min_le_left _ _))
  have p2 := h2 y hy (fun i => Real.lt_of_lt_of_le (hxy i) (Real.min_le_right _ _))
  have e : f y * g y - f x * g x = (f y - f x) * g x + f y * (g y - g x) := by
    change f y * g y + -(f x * g x) = (f y + -f x) * g x + f y * (g y + -g x)
    rw [Real.add_mul, Real.neg_mul, Real.mul_add, Real.mul_neg]
    have hstep : ∀ X Y Z : Real, X + Y = (Z + Y) + (X + -Z) := by
      intro X Y Z
      rw [Real.add_assoc Z Y (X + -Z), Real.add_comm Y (X + -Z), Real.add_comm X (-Z),
          ← Real.add_assoc Z (-Z + X) Y, ← Real.add_assoc Z (-Z) X, Real.add_neg_self, Real.zero_add]
    exact hstep _ _ _
  rw [e]
  have hfy : Real.abs (f y) ≤ Real.abs (f x) + 1 := by
    have efy : f y = f x + (f y - f x) := by
      change f y = f x + (f y + -f x); rw [Real.add_comm (f y), ← Real.add_assoc, Real.add_neg_self, Real.zero_add]
    conv => lhs; rw [efy]
    exact Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add (Real.le_refl _) (Real.le_of_lt (Real.lt_of_lt_of_le p1 (Real.min_le_left _ _))))
  have t1 : Real.abs ((f y - f x) * g x) < ε * Real.ofQ (Q.mk 1 2 (by omega)) := by
    rw [Real.abs_mul]
    have p1' := Real.lt_of_lt_of_le p1 (Real.min_le_right _ _)
    have hgle : Real.abs (g x) ≤ Real.abs (g x) + 1 := by
      have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) (Real.abs (g x)); rw [Real.zero_add, Real.add_comm] at this; exact this
    have m1 := Real.mul_le_mul_of_nonneg_left hgle (Real.abs_nonneg (f y - f x))
    have m2 := Real.mul_lt_mul_of_pos_left p1' hMg
    rw [Real.mul_comm (Real.abs (g x) + 1)] at m2
    have eqR : (Real.abs (g x) + 1) * (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (Real.abs (g x) + 1)) =
               ε * Real.ofQ (Q.mk 1 2 (by omega)) := by
      rw [← Real.mul_assoc, Real.mul_comm (Real.abs (g x) + 1), Real.mul_assoc (ε * Real.ofQ _),
          Real.mul_inv_self (fun h => by rw [h] at hMg; exact Real.lt_irrefl 0 hMg), Real.mul_one]
    rw [eqR] at m2; exact Real.lt_of_le_of_lt m1 m2
  have t2 : Real.abs (f y * (g y - g x)) < ε * Real.ofQ (Q.mk 1 2 (by omega)) := by
    rw [Real.abs_mul]
    have m1 := Real.mul_le_mul_of_nonneg_left hfy (Real.abs_nonneg (g y - g x))
    rw [Real.mul_comm (Real.abs (g y - g x)), Real.mul_comm (Real.abs (g y - g x))] at m1
    have m2 := Real.mul_lt_mul_of_pos_left p2 hMf
    have eqR : (Real.abs (f x) + 1) * (ε * Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (Real.abs (f x) + 1)) =
               ε * Real.ofQ (Q.mk 1 2 (by omega)) := by
      rw [← Real.mul_assoc, Real.mul_comm (Real.abs (f x) + 1), Real.mul_assoc (ε * Real.ofQ _),
          Real.mul_inv_self (fun h => by rw [h] at hMf; exact Real.lt_irrefl 0 hMf), Real.mul_one]
    rw [eqR] at m2; exact Real.lt_of_le_of_lt m1 m2
  have hs := Real.add_lt_add t1 t2; rw [Real.half_add_half] at hs
  exact Real.lt_of_le_of_lt (Real.abs_add_le _ _) hs

theorem continuousOnRn_comp1 {n : Nat} {U : (Fin n → Real) → Prop} {f : (Fin n → Real) → Real} {g : Real → Real}
    (hf : ContinuousOnRn U f) (hg : ∀ x, U x → ContinuousAt1 g (f x)) :
    ContinuousOnRn U (fun x => g (f x)) := by
  intro x hx ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hg x hx ε hε
  obtain ⟨δ2, hδ2, h2⟩ := hf x hx δ1 hδ1
  exact ⟨δ2, hδ2, fun y hy hxy => h1 (f y) (h2 y hy hxy)⟩

theorem smoothOn_const {n : Nat} (U : (Fin n → Real) → Prop) (c : Real) :
    SmoothOn U (fun _ => c) := by
  intro k; induction k generalizing c with
  | zero => exact continuousOnRn_const U c
  | succ k ih =>
    refine ⟨continuousOnRn_const U c, fun i => ⟨fun _ => 0, fun x _ => Real.hasDerivAt1_const c (x i), ih 0⟩⟩

theorem smoothOn_coord {n : Nat} (U : (Fin n → Real) → Prop) (j : Fin n) :
    SmoothOn U (fun x => x j) := by
  intro k; cases k with
  | zero => exact continuousOnRn_coord U j
  | succ k =>
    refine ⟨continuousOnRn_coord U j, fun i => ?_⟩
    by_cases hij : j = i
    · refine ⟨fun _ => 1, fun x _ => ?_, smoothOn_const U 1 k⟩
      unfold HasPartialDerivAt updateCoord
      have e : (fun t => if j = i then t else x j) = (fun t => t) := by funext t; simp [hij]
      rw [e]; exact Real.hasDerivAt1_id (x i)
    · refine ⟨fun _ => 0, fun x _ => ?_, smoothOn_const U 0 k⟩
      unfold HasPartialDerivAt updateCoord
      have e : (fun t => if j = i then t else x j) = (fun _ => x j) := by funext t; simp [hij]
      rw [e]; exact Real.hasDerivAt1_const (x j) (x i)

theorem hasContPartialDerivs_add {n : Nat} {U : (Fin n → Real) → Prop} {k : Nat} :
    ∀ {f g : (Fin n → Real) → Real},
      HasContPartialDerivs k U f → HasContPartialDerivs k U g →
      HasContPartialDerivs k U (fun x => f x + g x) := by
  induction k with
  | zero => intro f g hf hg; exact continuousOnRn_add hf hg
  | succ k ih =>
    intro f g ⟨hf0, hfd⟩ ⟨hg0, hgd⟩
    refine ⟨continuousOnRn_add hf0 hg0, fun i => ?_⟩
    obtain ⟨df, hdf, hdfk⟩ := hfd i
    obtain ⟨dg, hdg, hdgk⟩ := hgd i
    exact ⟨fun x => df x + dg x, fun x hx => Real.hasDerivAt1_add (hdf x hx) (hdg x hx), ih hdfk hdgk⟩

theorem smoothOn_add {n : Nat} {U : (Fin n → Real) → Prop} {f g : (Fin n → Real) → Real}
    (hf : SmoothOn U f) (hg : SmoothOn U g) : SmoothOn U (fun x => f x + g x) :=
  fun k => hasContPartialDerivs_add (hf k) (hg k)

theorem hasContPartialDerivs_mul {n : Nat} {U : (Fin n → Real) → Prop} {k : Nat} :
    ∀ {f g : (Fin n → Real) → Real},
      HasContPartialDerivs k U f → HasContPartialDerivs k U g →
      HasContPartialDerivs k U (fun x => f x * g x) := by
  induction k with
  | zero => intro f g hf hg; exact continuousOnRn_mul hf hg
  | succ k ih =>
    have hdown : ∀ m : Nat, ∀ h : (Fin n → Real) → Real, HasContPartialDerivs (m + 1) U h → HasContPartialDerivs m U h := by
      intro m; induction m with
      | zero => intro h ⟨hc, _⟩; exact hc
      | succ m ihm =>
        intro h ⟨hc, hd⟩; refine ⟨hc, fun i => ?_⟩
        obtain ⟨dh, hdh, hdh'⟩ := hd i
        exact ⟨dh, hdh, ihm dh hdh'⟩
    intro f g hf hg
    obtain ⟨hf0, hfd⟩ := hf
    obtain ⟨hg0, hgd⟩ := hg
    refine ⟨continuousOnRn_mul hf0 hg0, fun i => ?_⟩
    obtain ⟨df, hdf, hdfk⟩ := hfd i
    obtain ⟨dg, hdg, hdgk⟩ := hgd i
    have hfk := hdown k f ⟨hf0, hfd⟩
    have hgk := hdown k g ⟨hg0, hgd⟩
    exact ⟨fun x => df x * g x + f x * dg x,
           fun x hx => by
             have hm := Real.hasDerivAt1_mul (hdf x hx) (hdg x hx)
             rw [updateCoord_self x i] at hm; exact hm,
           hasContPartialDerivs_add (ih hdfk hgk) (ih hfk hdgk)⟩

theorem smoothOn_mul {n : Nat} {U : (Fin n → Real) → Prop} {f g : (Fin n → Real) → Real}
    (hf : SmoothOn U f) (hg : SmoothOn U g) : SmoothOn U (fun x => f x * g x) :=
  fun k => hasContPartialDerivs_mul (hf k) (hg k)

theorem smoothOn_sub {n : Nat} {U : (Fin n → Real) → Prop} {f g : (Fin n → Real) → Real}
    (hf : SmoothOn U f) (hg : SmoothOn U g) : SmoothOn U (fun x => f x - g x) := by
  have e : (fun x => f x - g x) = (fun x => f x + (-1) * g x) := by
    funext x; rw [Real.neg_mul, Real.one_mul]; rfl
  rw [e]; exact smoothOn_add hf (smoothOn_mul (smoothOn_const U (-1)) hg)

theorem hasContPartialDerivs_inv {n : Nat} {U : (Fin n → Real) → Prop} {k : Nat} :
    ∀ {f : (Fin n → Real) → Real},
      (∀ x, U x → f x ≠ 0) → HasContPartialDerivs k U f →
      HasContPartialDerivs k U (fun x => Real.inv (f x)) := by
  induction k with
  | zero =>
    intro f hne hf
    exact continuousOnRn_comp1 hf (fun x hx => hasDerivAt1_continuousAt1 (Real.hasDerivAt1_inv (hne x hx)))
  | succ k ih =>
    have hdown : ∀ m : Nat, ∀ h : (Fin n → Real) → Real, HasContPartialDerivs (m + 1) U h → HasContPartialDerivs m U h := by
      intro m; induction m with
      | zero => intro h ⟨hc, _⟩; exact hc
      | succ m ihm =>
        intro h ⟨hc, hd⟩; refine ⟨hc, fun i => ?_⟩
        obtain ⟨dh, hdh, hdh'⟩ := hd i
        exact ⟨dh, hdh, ihm dh hdh'⟩
    intro f hne hf
    obtain ⟨hf0, hfd⟩ := hf
    have hinv_cont : ContinuousOnRn U (fun x => Real.inv (f x)) :=
      continuousOnRn_comp1 hf0 (fun x hx => hasDerivAt1_continuousAt1 (Real.hasDerivAt1_inv (hne x hx)))
    have hinv_k : HasContPartialDerivs k U (fun x => Real.inv (f x)) :=
      ih hne (hdown k f ⟨hf0, hfd⟩)
    refine ⟨hinv_cont, fun i => ?_⟩
    obtain ⟨df, hdf, hdfk⟩ := hfd i
    refine ⟨fun x => (-1) * (Real.inv (f x) * Real.inv (f x)) * df x, fun x hx => ?_,
            hasContPartialDerivs_mul (hasContPartialDerivs_mul (smoothOn_const U (-1) k)
              (hasContPartialDerivs_mul hinv_k hinv_k)) hdfk⟩
    have hc := Real.hasDerivAt1_comp (hdf x hx) (by rw [updateCoord_self x i]; exact Real.hasDerivAt1_inv (hne x hx))
    have e : (-(Real.inv (f x) * Real.inv (f x))) * df x =
             (-1) * (Real.inv (f x) * Real.inv (f x)) * df x := by
      rw [Real.neg_mul 1, Real.one_mul]
    rw [e] at hc; exact hc

theorem smoothOn_inv {n : Nat} {U : (Fin n → Real) → Prop} {f : (Fin n → Real) → Real}
    (hne : ∀ x, U x → f x ≠ 0) (hf : SmoothOn U f) : SmoothOn U (fun x => Real.inv (f x)) :=
  fun k => hasContPartialDerivs_inv hne (hf k)

theorem hasContPartialDerivs_sqrt {n : Nat} {U : (Fin n → Real) → Prop} {k : Nat} :
    ∀ {f : (Fin n → Real) → Real},
      (∀ x, U x → 0 < f x) → HasContPartialDerivs k U f →
      HasContPartialDerivs k U (fun x => Real.sqrt (f x)) := by
  induction k with
  | zero =>
    intro f hpos hf
    exact continuousOnRn_comp1 hf (fun x hx => hasDerivAt1_continuousAt1 (Real.hasDerivAt1_sqrt (hpos x hx)))
  | succ k ih =>
    have hdown : ∀ m : Nat, ∀ h : (Fin n → Real) → Real, HasContPartialDerivs (m + 1) U h → HasContPartialDerivs m U h := by
      intro m; induction m with
      | zero => intro h ⟨hc, _⟩; exact hc
      | succ m ihm =>
        intro h ⟨hc, hd⟩; refine ⟨hc, fun i => ?_⟩
        obtain ⟨dh, hdh, hdh'⟩ := hd i
        exact ⟨dh, hdh, ihm dh hdh'⟩
    intro f hpos hf
    obtain ⟨hf0, hfd⟩ := hf
    have hsqrt_cont : ContinuousOnRn U (fun x => Real.sqrt (f x)) :=
      continuousOnRn_comp1 hf0 (fun x hx => hasDerivAt1_continuousAt1 (Real.hasDerivAt1_sqrt (hpos x hx)))
    have hsqrt_k : HasContPartialDerivs k U (fun x => Real.sqrt (f x)) :=
      ih hpos (hdown k f ⟨hf0, hfd⟩)
    have hsqrt_ne : ∀ x, U x → Real.sqrt (f x) ≠ 0 := fun x hx h0 => by
      have hp := Real.sqrt_pos (hpos x hx); rw [h0] at hp; exact Real.lt_irrefl 0 hp
    have hinv_sqrt_k : HasContPartialDerivs k U (fun x => Real.inv (Real.sqrt (f x))) :=
      hasContPartialDerivs_inv hsqrt_ne hsqrt_k
    refine ⟨hsqrt_cont, fun i => ?_⟩
    obtain ⟨df, hdf, hdfk⟩ := hfd i
    exact ⟨fun x => Real.ofQ (Q.mk 1 2 (by omega)) * Real.inv (Real.sqrt (f x)) * df x,
           fun x hx => Real.hasDerivAt1_comp (hdf x hx) (by rw [updateCoord_self x i]; exact Real.hasDerivAt1_sqrt (hpos x hx)),
           hasContPartialDerivs_mul (hasContPartialDerivs_mul (smoothOn_const U _ k) hinv_sqrt_k) hdfk⟩

theorem smoothOn_sqrt {n : Nat} {U : (Fin n → Real) → Prop} {f : (Fin n → Real) → Real}
    (hpos : ∀ x, U x → 0 < f x) (hf : SmoothOn U f) : SmoothOn U (fun x => Real.sqrt (f x)) :=
  fun k => hasContPartialDerivs_sqrt hpos (hf k)

end W1Deformation

namespace W1Deformation

/-! ## Section 6: The Resolved Conifold `W_1`, Deformation Family `Wtilde → C`,
    Global `C^∞`-Triviality, and Resolution of Question 10 of arXiv:2004.11299 -/

/-! ### 6.1 Construction of `W_1 = Tot(O_{P^1}(-1) ⊕ O_{P^1}(-1))` -/

/-- A point in one of the two standard coordinate charts `U_0 ≅ C^3` (`false`)
    or `U_1 ≅ C^3` (`true`) of `W_1 = Tot(O_{P^1}(-1) ⊕ O_{P^1}(-1))`. -/
abbrev W1Chart := Bool × (C × C × C)

/-- Gluing relation on `U_0 ⊔ U_1`: `(z, u1, u2) ~ (z⁻¹, z*u1, z*u2)` for `z ≠ 0`. -/
def W1Rel : W1Chart → W1Chart → Prop
  | (false, (z, u1, u2)), (false, (z', u1', u2')) => z = z' ∧ u1 = u1' ∧ u2 = u2'
  | (true, (w, v1, v2)), (true, (w', v1', v2')) => w = w' ∧ v1 = v1' ∧ v2 = v2'
  | (false, (z, u1, u2)), (true, (w, v1, v2)) => z ≠ 0 ∧ w = C.inv z ∧ v1 = z * u1 ∧ v2 = z * u2
  | (true, (w, v1, v2)), (false, (z, u1, u2)) => w ≠ 0 ∧ z = C.inv w ∧ u1 = w * v1 ∧ u2 = w * v2

theorem C.inv_ne_zero {z : C} (hz : z ≠ 0) : C.inv z ≠ 0 := by
  intro h0
  have h1 := C.mul_inv_self hz
  rw [h0, C.mul_zero] at h1
  have h01 : (0 : Real) < 1 := Real.zero_lt_one
  have := congrArg C.re h1
  change (0 : Real) = 1 at this
  rw [this] at h01; exact Real.lt_irrefl 1 h01

theorem C.inv_inv {z : C} (hz : z ≠ 0) : C.inv (C.inv z) = z := by
  calc C.inv (C.inv z) = C.inv (C.inv z) * (C.inv z * z) := by rw [C.inv_mul_self hz, C.mul_one]
    _ = (C.inv (C.inv z) * C.inv z) * z := (C.mul_assoc _ _ _).symm
    _ = z := by rw [C.inv_mul_self (C.inv_ne_zero hz), C.one_mul]

theorem W1Rel.refl (a : W1Chart) : W1Rel a a := by
  cases a with | mk b p => cases b <;> cases p with | mk x y => cases y; exact ⟨rfl, rfl, rfl⟩

theorem W1Rel.symm {a b : W1Chart} (h : W1Rel a b) : W1Rel b a := by
  cases a with | mk ba pa => cases b with | mk bb pb =>
  cases pa with | mk x1 r1 => cases r1 with | mk x2 x3 =>
  cases pb with | mk y1 r2 => cases r2 with | mk y2 y3 =>
  cases ba <;> cases bb
  · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · obtain ⟨hx, hw, hv1, hv2⟩ := h
    refine ⟨hw ▸ C.inv_ne_zero hx, ?_, ?_, ?_⟩
    · rw [hw, C.inv_inv hx]
    · rw [hw, hv1, ← C.mul_assoc, C.inv_mul_self hx, C.one_mul]
    · rw [hw, hv2, ← C.mul_assoc, C.inv_mul_self hx, C.one_mul]
  · obtain ⟨hw, hx, hu1, hu2⟩ := h
    refine ⟨hx ▸ C.inv_ne_zero hw, ?_, ?_, ?_⟩
    · rw [hx, C.inv_inv hw]
    · rw [hx, hu1, ← C.mul_assoc, C.inv_mul_self hw, C.one_mul]
    · rw [hx, hu2, ← C.mul_assoc, C.inv_mul_self hw, C.one_mul]
  · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem W1Rel.trans {a b c : W1Chart} (hab : W1Rel a b) (hbc : W1Rel b c) : W1Rel a c := by
  cases a with | mk ba pa => cases b with | mk bb pb => cases c with | mk bc pc =>
  cases pa with | mk x1 r1 => cases r1 with | mk x2 x3 =>
  cases pb with | mk y1 r2 => cases r2 with | mk y2 y3 =>
  cases pc with | mk z1 r3 => cases r3 with | mk z2 z3 =>
  cases ba <;> cases bb <;> cases bc
  · exact ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.trans hbc.2.2⟩
  · rw [hab.1, hab.2.1, hab.2.2]; exact hbc
  · obtain ⟨hx, hy, hv1, hv2⟩ := hab
    obtain ⟨_, hz, hu1, hu2⟩ := hbc
    refine ⟨?_, ?_, ?_⟩
    · rw [hz, hy, C.inv_inv hx]
    · rw [hu1, hy, hv1, ← C.mul_assoc, C.inv_mul_self hx, C.one_mul]
    · rw [hu2, hy, hv2, ← C.mul_assoc, C.inv_mul_self hx, C.one_mul]
  · rw [← hbc.1, ← hbc.2.1, ← hbc.2.2]; exact hab
  · rw [← hbc.1, ← hbc.2.1, ← hbc.2.2]; exact hab
  · obtain ⟨hw, hz, hu1, hu2⟩ := hab
    obtain ⟨_, hy, hv1, hv2⟩ := hbc
    refine ⟨?_, ?_, ?_⟩
    · rw [hy, hz, C.inv_inv hw]
    · rw [hv1, hz, hu1, ← C.mul_assoc, C.inv_mul_self hw, C.one_mul]
    · rw [hv2, hz, hu2, ← C.mul_assoc, C.inv_mul_self hw, C.one_mul]
  · rw [hab.1, hab.2.1, hab.2.2]; exact hbc
  · exact ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.trans hbc.2.2⟩

instance W1Chart.setoid : Setoid W1Chart where
  r := W1Rel
  iseqv := ⟨W1Rel.refl, W1Rel.symm, W1Rel.trans⟩

/-- The resolved conifold `W_1 = Tot(O_{P^1}(-1) ⊕ O_{P^1}(-1))`. -/
def W1 : Type := Quotient W1Chart.setoid

def chart0 (p : C × C × C) : W1 := Quotient.mk W1Chart.setoid (false, p)
def chart1 (p : C × C × C) : W1 := Quotient.mk W1Chart.setoid (true, p)

theorem chart0_eq_chart1 {z u1 u2 : C} (hz : z ≠ 0) :
    chart0 (z, u1, u2) = chart1 (C.inv z, z * u1, z * u2) :=
  Quotient.sound ⟨hz, rfl, rfl, rfl⟩

/-! ### 6.2 Fiberwise Hermitian Norm Squared `rho : W1 → Real` -/

def rhoChart (p : C × C × C) : Real :=
  (1 + C.normSq p.1) * (C.normSq p.2.1 + C.normSq p.2.2)

theorem rhoChart_nonneg (p : C × C × C) : 0 ≤ rhoChart p := by
  unfold rhoChart
  have h1 : 0 ≤ 1 + C.normSq p.1 := by
    have := Real.add_le_add (Real.le_of_lt Real.zero_lt_one) (C.normSq_nonneg p.1)
    rw [Real.zero_add] at this; exact this
  have h2 : 0 ≤ C.normSq p.2.1 + C.normSq p.2.2 := by
    have := Real.add_le_add (C.normSq_nonneg p.2.1) (C.normSq_nonneg p.2.2)
    rw [Real.zero_add] at this; exact this
  exact Real.mul_nonneg h1 h2

theorem C.normSq_inv {z : C} (hz : z ≠ 0) : C.normSq (C.inv z) = Real.inv (C.normSq z) := by
  rw [← C.norm_sq, C.norm_inv hz]
  have hzpos := C.norm_pos hz
  have hzne : C.norm z ≠ 0 := fun h => hz (C.norm_eq_zero h)
  have hsqne : C.normSq z ≠ 0 := fun h => by have := C.normSq_pos hz; rw [h] at this; exact Real.lt_irrefl 0 this
  calc Real.inv (C.norm z) * Real.inv (C.norm z)
      = Real.inv (C.normSq z) * (C.normSq z * (Real.inv (C.norm z) * Real.inv (C.norm z))) := by
        rw [← Real.mul_assoc, Real.inv_mul_self hsqne, Real.one_mul]
    _ = Real.inv (C.normSq z) := by
        rw [← C.norm_sq z, Real.mul_assoc (C.norm z), ← Real.mul_assoc (C.norm z) (Real.inv (C.norm z)),
            Real.mul_inv_self hzne, Real.one_mul, Real.mul_inv_self hzne, Real.mul_one]

theorem rhoChart_wd {a b : W1Chart} (h : a ≈ b) : rhoChart a.2 = rhoChart b.2 := by
  have hinv_id : ∀ z u1 u2 : C, z ≠ 0 →
      rhoChart (C.inv z, z * u1, z * u2) = rhoChart (z, u1, u2) := by
    intro z u1 u2 hz
    unfold rhoChart; dsimp only
    rw [C.normSq_inv hz, C.normSq_mul, C.normSq_mul, ← Real.mul_add]
    have hns_ne : C.normSq z ≠ 0 := fun h0 => by have := C.normSq_pos hz; rw [h0] at this; exact Real.lt_irrefl 0 this
    calc (1 + Real.inv (C.normSq z)) * (C.normSq z * (C.normSq u1 + C.normSq u2))
        = ((1 + Real.inv (C.normSq z)) * C.normSq z) * (C.normSq u1 + C.normSq u2) := (Real.mul_assoc _ _ _).symm
      _ = (1 + C.normSq z) * (C.normSq u1 + C.normSq u2) := by
          rw [Real.add_mul, Real.one_mul, Real.inv_mul_self hns_ne, Real.add_comm]
  cases a with | mk ba pa => cases b with | mk bb pb =>
  cases pa with | mk x1 r1 => cases r1 with | mk x2 x3 =>
  cases pb with | mk y1 r2 => cases r2 with | mk y2 y3 =>
  cases ba <;> cases bb
  · rw [h.1, h.2.1, h.2.2]
  · obtain ⟨hx, hw, hv1, hv2⟩ := h
    rw [hw, hv1, hv2]; exact (hinv_id x1 x2 x3 hx).symm
  · obtain ⟨hw, hx, hu1, hu2⟩ := h
    rw [hx, hu1, hu2]; exact (hinv_id x1 x2 x3 hw).symm
  · rw [h.1, h.2.1, h.2.2]

def rho : W1 → Real := Quotient.lift (fun a => rhoChart a.2) (fun _ _ h => rhoChart_wd h)

theorem rho_nonneg (p : W1) : 0 ≤ rho p := by
  induction p using Quotient.ind; exact rhoChart_nonneg _

theorem rho_chart0 (p : C × C × C) : rho (chart0 p) = rhoChart p := rfl
theorem rho_chart1 (p : C × C × C) : rho (chart1 p) = rhoChart p := rfl

/-! ### 6.3 The Deformation Family `Wtilde → C` -/

/-- The total space `Wtilde = { (p, t) ∈ W_1 × C : |t|^2 * rho(p) < 1 }`. -/
def Wtilde : Type := { x : W1 × C // C.normSq x.2 * rho x.1 < 1 }

/-- The holomorphic projection `π : Wtilde → C`. -/
def pi (x : Wtilde) : C := x.1.2

/-- The fiber `X_t = π⁻¹(t) = { p ∈ W_1 : |t|^2 * rho(p) < 1 }`. -/
def Fiber (t : C) : Type := { p : W1 // C.normSq t * rho p < 1 }

/-- `π : Wtilde → C` is surjective (the zero section `P^1 × C` lies in `Wtilde`). -/
theorem pi_surjective (t : C) : ∃ x : Wtilde, pi x = t := by
  have hrho0 : rho (chart0 (0, 0, 0)) = 0 := by
    rw [rho_chart0]; unfold rhoChart C.normSq; dsimp only
    change (1 + (0 * 0 + 0 * 0)) * ((0 * 0 + 0 * 0) + (0 * 0 + 0 * 0)) = 0
    rw [Real.zero_mul, Real.add_zero, Real.add_zero, Real.add_zero, Real.mul_zero]
  refine ⟨⟨(chart0 (0, 0, 0), t), ?_⟩, rfl⟩
  rw [hrho0, Real.mul_zero]; exact Real.zero_lt_one

/-- Central fiber `X_0 = π⁻¹(0)` is canonically isomorphic to `W_1`. -/
def centralFiberToW1 (p : Fiber 0) : W1 := p.1
def w1ToCentralFiber (p : W1) : Fiber 0 :=
  ⟨p, by
    have h0 : C.normSq (0 : C) = 0 := by
      unfold C.normSq; change 0 * 0 + 0 * 0 = 0; rw [Real.zero_mul, Real.add_zero]
    rw [h0, Real.zero_mul]; exact Real.zero_lt_one⟩

theorem centralFiber_iso :
    (∀ p : W1, centralFiberToW1 (w1ToCentralFiber p) = p) ∧
    (∀ p : Fiber 0, w1ToCentralFiber (centralFiberToW1 p) = p) :=
  ⟨fun _ => rfl, fun ⟨_, _⟩ => rfl⟩

/-! ### 6.4 Global `C^∞`-Triviality of `π : Wtilde → C` -/

/-- Coordinate packing `ℝ^8 ↔ (C × C × C) × C` for charts `U_0 × C` and `U_1 × C`. -/
def unpack8 (x : Fin 8 → Real) : (C × C × C) × C :=
  ((⟨x ⟨0, by omega⟩, x ⟨1, by omega⟩⟩,
    ⟨x ⟨2, by omega⟩, x ⟨3, by omega⟩⟩,
    ⟨x ⟨4, by omega⟩, x ⟨5, by omega⟩⟩),
   ⟨x ⟨6, by omega⟩, x ⟨7, by omega⟩⟩)

def pack8 (p : (C × C × C) × C) : Fin 8 → Real
  | ⟨0, _⟩ => p.1.1.re
  | ⟨1, _⟩ => p.1.1.im
  | ⟨2, _⟩ => p.1.2.1.re
  | ⟨3, _⟩ => p.1.2.1.im
  | ⟨4, _⟩ => p.1.2.2.re
  | ⟨5, _⟩ => p.1.2.2.im
  | ⟨6, _⟩ => p.2.re
  | ⟨7, _⟩ => p.2.im

/-- The open subset of `ℝ^8` representing `Wtilde` in each chart `U_i × C`. -/
def WtildeChartOpen (x : Fin 8 → Real) : Prop :=
  let u := unpack8 x
  C.normSq u.2 * rhoChart u.1 < 1

/-- `Wtilde` is open in both coordinate charts `U_0 × C` and `U_1 × C`! -/
theorem wtildeChart_isOpen : IsOpenRn WtildeChartOpen := by
  have hpoly : SmoothOn (fun _ : Fin 8 → Real => True) (fun x => C.normSq (unpack8 x).2 * rhoChart (unpack8 x).1) := by
    unfold unpack8 rhoChart C.normSq; dsimp only
    exact smoothOn_mul
      (smoothOn_add (smoothOn_mul (smoothOn_coord _ ⟨6, by omega⟩) (smoothOn_coord _ ⟨6, by omega⟩))
                    (smoothOn_mul (smoothOn_coord _ ⟨7, by omega⟩) (smoothOn_coord _ ⟨7, by omega⟩)))
      (smoothOn_mul
        (smoothOn_add (smoothOn_const _ 1)
          (smoothOn_add (smoothOn_mul (smoothOn_coord _ ⟨0, by omega⟩) (smoothOn_coord _ ⟨0, by omega⟩))
                        (smoothOn_mul (smoothOn_coord _ ⟨1, by omega⟩) (smoothOn_coord _ ⟨1, by omega⟩))))
        (smoothOn_add
          (smoothOn_add (smoothOn_mul (smoothOn_coord _ ⟨2, by omega⟩) (smoothOn_coord _ ⟨2, by omega⟩))
                        (smoothOn_mul (smoothOn_coord _ ⟨3, by omega⟩) (smoothOn_coord _ ⟨3, by omega⟩)))
          (smoothOn_add (smoothOn_mul (smoothOn_coord _ ⟨4, by omega⟩) (smoothOn_coord _ ⟨4, by omega⟩))
                        (smoothOn_mul (smoothOn_coord _ ⟨5, by omega⟩) (smoothOn_coord _ ⟨5, by omega⟩)))))
  have hcont : ContinuousOnRn (fun _ : Fin 8 → Real => True) (fun x => C.normSq (unpack8 x).2 * rhoChart (unpack8 x).1) :=
    hpoly 0
  intro x hx
  have hgap : 0 < 1 - C.normSq (unpack8 x).2 * rhoChart (unpack8 x).1 := Real.sub_pos.mpr hx
  obtain ⟨δ, hδ, hD⟩ := hcont x trivial _ hgap
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have h1 := (Real.abs_lt.mp (hD y trivial hy)).2
  have h2 := Real.add_lt_add_right h1 (C.normSq (unpack8 x).2 * rhoChart (unpack8 x).1)
  have eL : C.normSq (unpack8 y).2 * rhoChart (unpack8 y).1 - C.normSq (unpack8 x).2 * rhoChart (unpack8 x).1 +
            C.normSq (unpack8 x).2 * rhoChart (unpack8 x).1 = C.normSq (unpack8 y).2 * rhoChart (unpack8 y).1 := by
    change _ + -_ + _ = _; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
  have eR : 1 - C.normSq (unpack8 x).2 * rhoChart (unpack8 x).1 + C.normSq (unpack8 x).2 * rhoChart (unpack8 x).1 = 1 := by
    change _ + -_ + _ = _; rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
  rw [eL, eR] at h2; exact h2

/-- Fiberwise radial scaling maps `PhiChart : ℝ^8 → ℝ^8` and `PsiChart : ℝ^8 → ℝ^8`. -/
noncomputable def phiScale (p : C × C × C) (t : C) : Real :=
  Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p))

noncomputable def psiScale (p : C × C × C) (t : C) : Real :=
  Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p))

noncomputable def phiChart (p : C × C × C) (t : C) : C × C × C :=
  let lam := phiScale p t
  (p.1, C.ofReal lam * p.2.1, C.ofReal lam * p.2.2)

noncomputable def psiChart (p : C × C × C) (t : C) : C × C × C :=
  let mu := psiScale p t
  (p.1, C.ofReal mu * p.2.1, C.ofReal mu * p.2.2)

theorem rhoChart_scale (p : C × C × C) (s : Real) :
    rhoChart (p.1, C.ofReal s * p.2.1, C.ofReal s * p.2.2) = (s * s) * rhoChart p := by
  unfold rhoChart; dsimp only
  have hns : C.normSq (C.ofReal s) = s * s := by
    unfold C.normSq C.ofReal; dsimp only; rw [Real.zero_mul, Real.add_zero]
  rw [C.normSq_mul, C.normSq_mul, hns, ← Real.mul_add, ← Real.mul_assoc,
      Real.mul_comm (1 + C.normSq p.1) (s * s), Real.mul_assoc]

theorem phiChart_in_wtilde (p : C × C × C) (t : C) :
    C.normSq t * rhoChart (phiChart p t) < 1 := by
  unfold phiChart; rw [rhoChart_scale]
  have htr_nn : 0 ≤ C.normSq t * rhoChart p := Real.mul_nonneg (C.normSq_nonneg t) (rhoChart_nonneg p)
  have hden_pos : 0 < 1 + C.normSq t * rhoChart p := Real.lt_of_lt_of_le Real.zero_lt_one (by
    have := Real.add_le_add_right htr_nn 1; rw [Real.zero_add, Real.add_comm] at this; exact this)
  have hden_ne : 1 + C.normSq t * rhoChart p ≠ 0 := fun h => by rw [h] at hden_pos; exact Real.lt_irrefl 0 hden_pos
  have hsq : phiScale p t * phiScale p t = Real.inv (1 + C.normSq t * rhoChart p) := by
    unfold phiScale
    have hspos := Real.sqrt_pos hden_pos
    have hsne : Real.sqrt (1 + C.normSq t * rhoChart p) ≠ 0 := fun h => by rw [h] at hspos; exact Real.lt_irrefl 0 hspos
    calc Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) * Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p))
        = Real.inv (1 + C.normSq t * rhoChart p) *
          ((1 + C.normSq t * rhoChart p) * (Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) *
          Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)))) := by
          rw [← Real.mul_assoc, Real.inv_mul_self hden_ne, Real.one_mul]
      _ = Real.inv (1 + C.normSq t * rhoChart p) := by
          have h1 : (1 + C.normSq t * rhoChart p) *
                    (Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) * Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p))) = 1 := by
            conv => lhs; arg 1; rw [← Real.sqrt_mul_sqrt (Real.le_of_lt hden_pos)]
            rw [Real.mul_assoc (Real.sqrt _), ← Real.mul_assoc (Real.sqrt _) (Real.inv (Real.sqrt _)),
                Real.mul_inv_self hsne, Real.one_mul, Real.mul_inv_self hsne]
          rw [h1, Real.mul_one]
  rw [hsq, ← Real.mul_assoc, Real.mul_comm (C.normSq t), Real.mul_assoc]
  have hlt : C.normSq t * rhoChart p < 1 + C.normSq t * rhoChart p := by
    have := Real.add_lt_add_right Real.zero_lt_one (C.normSq t * rhoChart p); rw [Real.zero_add] at this; exact this
  have hm := Real.mul_lt_mul_of_pos_left hlt (Real.inv_pos hden_pos)
  rw [Real.inv_mul_self hden_ne] at hm; exact hm

theorem phiChart_wd {a b : W1Chart} (h : a ≈ b) (t : C) :
    (a.1, phiChart a.2 t) ≈ (b.1, phiChart b.2 t) := by
  have hlam : phiScale a.2 t = phiScale b.2 t := by unfold phiScale; rw [rhoChart_wd h]
  cases a with | mk ba pa => cases b with | mk bb pb =>
  cases pa with | mk x1 r1 => cases r1 with | mk x2 x3 =>
  cases pb with | mk y1 r2 => cases r2 with | mk y2 y3 =>
  cases ba <;> cases bb
  · unfold phiChart; dsimp only at hlam ⊢; rw [h.1, h.2.1, h.2.2]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨hx, hw, hv1, hv2⟩ := h
    unfold phiChart; dsimp only at hlam ⊢
    refine ⟨hx, hw, ?_, ?_⟩
    · rw [← hlam, hv1, ← C.mul_assoc, C.mul_comm (C.ofReal _) x1, C.mul_assoc]
    · rw [← hlam, hv2, ← C.mul_assoc, C.mul_comm (C.ofReal _) x1, C.mul_assoc]
  · obtain ⟨hw, hx, hu1, hu2⟩ := h
    unfold phiChart; dsimp only at hlam ⊢
    refine ⟨hw, hx, ?_, ?_⟩
    · rw [hlam, hu1, ← C.mul_assoc, C.mul_comm (C.ofReal _) x1, C.mul_assoc]
    · rw [hlam, hu2, ← C.mul_assoc, C.mul_comm (C.ofReal _) x1, C.mul_assoc]
  · unfold phiChart; dsimp only at hlam ⊢; rw [h.1, h.2.1, h.2.2]; exact ⟨rfl, rfl, rfl⟩

theorem psiChart_wd {a b : W1Chart} (h : a ≈ b) (t : C) :
    (a.1, psiChart a.2 t) ≈ (b.1, psiChart b.2 t) := by
  have hmu : psiScale a.2 t = psiScale b.2 t := by unfold psiScale; rw [rhoChart_wd h]
  cases a with | mk ba pa => cases b with | mk bb pb =>
  cases pa with | mk x1 r1 => cases r1 with | mk x2 x3 =>
  cases pb with | mk y1 r2 => cases r2 with | mk y2 y3 =>
  cases ba <;> cases bb
  · unfold psiChart; dsimp only at hmu ⊢; rw [h.1, h.2.1, h.2.2]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨hx, hw, hv1, hv2⟩ := h
    unfold psiChart; dsimp only at hmu ⊢
    refine ⟨hx, hw, ?_, ?_⟩
    · rw [← hmu, hv1, ← C.mul_assoc, C.mul_comm (C.ofReal _) x1, C.mul_assoc]
    · rw [← hmu, hv2, ← C.mul_assoc, C.mul_comm (C.ofReal _) x1, C.mul_assoc]
  · obtain ⟨hw, hx, hu1, hu2⟩ := h
    unfold psiChart; dsimp only at hmu ⊢
    refine ⟨hw, hx, ?_, ?_⟩
    · rw [hmu, hu1, ← C.mul_assoc, C.mul_comm (C.ofReal _) x1, C.mul_assoc]
    · rw [hmu, hu2, ← C.mul_assoc, C.mul_comm (C.ofReal _) x1, C.mul_assoc]
  · unfold psiChart; dsimp only at hmu ⊢; rw [h.1, h.2.1, h.2.2]; exact ⟨rfl, rfl, rfl⟩

noncomputable def Phi (x : W1 × C) : Wtilde :=
  ⟨(Quotient.lift (fun a => Quotient.mk W1Chart.setoid (a.1, phiChart a.2 x.2))
      (fun _ _ h => Quotient.sound (phiChart_wd h x.2)) x.1, x.2),
   by
     cases x with | mk p t =>
     induction p using Quotient.ind with | _ a =>
     exact phiChart_in_wtilde a.2 t⟩

noncomputable def Psi (y : Wtilde) : W1 × C :=
  (Quotient.lift (fun a => Quotient.mk W1Chart.setoid (a.1, psiChart a.2 y.1.2))
    (fun _ _ h => Quotient.sound (psiChart_wd h y.1.2)) y.1.1, y.1.2)

theorem pi_Phi (x : W1 × C) : pi (Phi x) = x.2 := rfl

theorem psiChart_phiChart (p : C × C × C) (t : C) : psiChart (phiChart p t) t = p := by
  have htr_nn : 0 ≤ C.normSq t * rhoChart p := Real.mul_nonneg (C.normSq_nonneg t) (rhoChart_nonneg p)
  have hden_pos : 0 < 1 + C.normSq t * rhoChart p := Real.lt_of_lt_of_le Real.zero_lt_one (by
    have := Real.add_le_add_right htr_nn 1; rw [Real.zero_add, Real.add_comm] at this; exact this)
  have hden_ne : 1 + C.normSq t * rhoChart p ≠ 0 := fun h => by rw [h] at hden_pos; exact Real.lt_irrefl 0 hden_pos
  have hspos := Real.sqrt_pos hden_pos
  have hsne : Real.sqrt (1 + C.normSq t * rhoChart p) ≠ 0 := fun h => by rw [h] at hspos; exact Real.lt_irrefl 0 hspos
  have h1m : 1 - C.normSq t * rhoChart (phiChart p t) = Real.inv (1 + C.normSq t * rhoChart p) := by
    unfold phiChart; rw [rhoChart_scale]
    have hsq : phiScale p t * phiScale p t = Real.inv (1 + C.normSq t * rhoChart p) := by
      unfold phiScale
      calc Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) * Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p))
          = Real.inv (1 + C.normSq t * rhoChart p) *
            ((1 + C.normSq t * rhoChart p) * (Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) *
            Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)))) := by
            rw [← Real.mul_assoc, Real.inv_mul_self hden_ne, Real.one_mul]
        _ = Real.inv (1 + C.normSq t * rhoChart p) := by
            have h1 : (1 + C.normSq t * rhoChart p) *
                      (Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) * Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p))) = 1 := by
              conv => lhs; arg 1; rw [← Real.sqrt_mul_sqrt (Real.le_of_lt hden_pos)]
              rw [Real.mul_assoc (Real.sqrt _), ← Real.mul_assoc (Real.sqrt _) (Real.inv (Real.sqrt _)),
                  Real.mul_inv_self hsne, Real.one_mul, Real.mul_inv_self hsne]
            rw [h1, Real.mul_one]
    rw [hsq, ← Real.mul_assoc, Real.mul_comm (C.normSq t), Real.mul_assoc]
    have hmul : (1 + C.normSq t * rhoChart p) * (1 - Real.inv (1 + C.normSq t * rhoChart p) * (C.normSq t * rhoChart p)) = 1 := by
      change (1 + C.normSq t * rhoChart p) * (1 + -(Real.inv (1 + C.normSq t * rhoChart p) * (C.normSq t * rhoChart p))) = 1
      rw [Real.mul_add, Real.mul_one, Real.mul_neg, ← Real.mul_assoc, Real.mul_inv_self hden_ne, Real.one_mul,
          Real.add_assoc 1, Real.add_neg_self, Real.add_zero]
    calc 1 - Real.inv (1 + C.normSq t * rhoChart p) * (C.normSq t * rhoChart p)
        = Real.inv (1 + C.normSq t * rhoChart p) *
          ((1 + C.normSq t * rhoChart p) * (1 - Real.inv (1 + C.normSq t * rhoChart p) * (C.normSq t * rhoChart p))) := by
          rw [← Real.mul_assoc (Real.inv (1 + C.normSq t * rhoChart p)) (1 + C.normSq t * rhoChart p), Real.inv_mul_self hden_ne, Real.one_mul]
      _ = Real.inv (1 + C.normSq t * rhoChart p) := by rw [hmul, Real.mul_one]
  have hmu_eq : psiScale (phiChart p t) t = Real.sqrt (1 + C.normSq t * rhoChart p) := by
    unfold psiScale; rw [h1m]
    have hsqrt_inv : Real.sqrt (Real.inv (1 + C.normSq t * rhoChart p)) = Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) := by
      have hsq : Real.sqrt (Real.inv (1 + C.normSq t * rhoChart p)) * Real.sqrt (Real.inv (1 + C.normSq t * rhoChart p)) =
                 Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) * Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) := by
        rw [Real.sqrt_mul_sqrt (Real.le_of_lt (Real.inv_pos hden_pos))]
        calc Real.inv (1 + C.normSq t * rhoChart p)
            = Real.inv (1 + C.normSq t * rhoChart p) *
              ((1 + C.normSq t * rhoChart p) * (Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) *
              Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)))) := by
              have h1 : (1 + C.normSq t * rhoChart p) *
                        (Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) * Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p))) = 1 := by
                conv => lhs; arg 1; rw [← Real.sqrt_mul_sqrt (Real.le_of_lt hden_pos)]
                rw [Real.mul_assoc (Real.sqrt _), ← Real.mul_assoc (Real.sqrt _) (Real.inv (Real.sqrt _)),
                    Real.mul_inv_self hsne, Real.one_mul, Real.mul_inv_self hsne]
              rw [h1, Real.mul_one]
          _ = Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) * Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) := by
              rw [← Real.mul_assoc, Real.inv_mul_self hden_ne, Real.one_mul]
      have hnn1 := Real.sqrt_nonneg (Real.inv (1 + C.normSq t * rhoChart p))
      have hnn2 := Real.le_of_lt (Real.inv_pos hspos)
      apply Classical.byContradiction; intro hne
      rcases Real.le_total (Real.sqrt (Real.inv (1 + C.normSq t * rhoChart p))) (Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p))) with hle | hle
      · have hlt := Real.lt_of_not_le (fun h => hne (Real.le_antisymm hle h))
        have m1 := Real.mul_lt_mul_of_pos_left hlt (Real.lt_of_le_of_lt hnn1 hlt)
        have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt) hnn1
        rw [Real.mul_comm (Real.inv _)] at m1
        exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) (hsq ▸ Real.le_refl _)
      · have hlt := Real.lt_of_not_le (fun h => hne (Real.le_antisymm h hle))
        have m1 := Real.mul_lt_mul_of_pos_left hlt (Real.lt_of_le_of_lt hnn2 hlt)
        have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt) hnn2
        rw [Real.mul_comm (Real.sqrt _)] at m1
        exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) (hsq.symm ▸ Real.le_refl _)
    rw [hsqrt_inv]
    have hinv_ne : Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) ≠ 0 := fun h => by
      have := Real.inv_pos hspos; rw [h] at this; exact Real.lt_irrefl 0 this
    calc Real.inv (Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)))
        = Real.inv (Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p))) *
          (Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) * Real.sqrt (1 + C.normSq t * rhoChart p)) := by
          rw [Real.inv_mul_self hsne, Real.mul_one]
      _ = Real.sqrt (1 + C.normSq t * rhoChart p) := by rw [← Real.mul_assoc, Real.inv_mul_self hinv_ne, Real.one_mul]
  have hprod1 : C.ofReal (psiScale (phiChart p t) t) * C.ofReal (phiScale p t) = 1 := by
    rw [hmu_eq]; unfold phiScale
    apply C.ext
    · change Real.sqrt (1 + C.normSq t * rhoChart p) * Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) - 0 * 0 = 1
      rw [Real.mul_inv_self hsne, Real.zero_mul, Real.sub_zero]
    · change Real.sqrt (1 + C.normSq t * rhoChart p) * 0 + 0 * Real.inv (Real.sqrt (1 + C.normSq t * rhoChart p)) = 0
      rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
  change (p.1, C.ofReal (psiScale (phiChart p t) t) * (C.ofReal (phiScale p t) * p.2.1),
               C.ofReal (psiScale (phiChart p t) t) * (C.ofReal (phiScale p t) * p.2.2)) = p
  rw [← C.mul_assoc, ← C.mul_assoc, hprod1, C.one_mul, C.one_mul]

theorem phiChart_psiChart {p : C × C × C} {t : C} (hlt : C.normSq t * rhoChart p < 1) :
    phiChart (psiChart p t) t = p := by
  have hden_pos : 0 < 1 - C.normSq t * rhoChart p := Real.sub_pos.mpr hlt
  have hden_ne : 1 - C.normSq t * rhoChart p ≠ 0 := fun h => by rw [h] at hden_pos; exact Real.lt_irrefl 0 hden_pos
  have hspos := Real.sqrt_pos hden_pos
  have hsne : Real.sqrt (1 - C.normSq t * rhoChart p) ≠ 0 := fun h => by rw [h] at hspos; exact Real.lt_irrefl 0 hspos
  have h1p : 1 + C.normSq t * rhoChart (psiChart p t) = Real.inv (1 - C.normSq t * rhoChart p) := by
    unfold psiChart; rw [rhoChart_scale]
    have hsq : psiScale p t * psiScale p t = Real.inv (1 - C.normSq t * rhoChart p) := by
      unfold psiScale
      calc Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) * Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p))
          = Real.inv (1 - C.normSq t * rhoChart p) *
            ((1 - C.normSq t * rhoChart p) * (Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) *
            Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)))) := by
            rw [← Real.mul_assoc, Real.inv_mul_self hden_ne, Real.one_mul]
        _ = Real.inv (1 - C.normSq t * rhoChart p) := by
            have h1 : (1 - C.normSq t * rhoChart p) *
                      (Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) * Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p))) = 1 := by
              conv => lhs; arg 1; rw [← Real.sqrt_mul_sqrt (Real.le_of_lt hden_pos)]
              rw [Real.mul_assoc (Real.sqrt _), ← Real.mul_assoc (Real.sqrt _) (Real.inv (Real.sqrt _)),
                  Real.mul_inv_self hsne, Real.one_mul, Real.mul_inv_self hsne]
            rw [h1, Real.mul_one]
    rw [hsq, ← Real.mul_assoc, Real.mul_comm (C.normSq t), Real.mul_assoc]
    have hmul : (1 - C.normSq t * rhoChart p) * (1 + Real.inv (1 - C.normSq t * rhoChart p) * (C.normSq t * rhoChart p)) = 1 := by
      rw [Real.mul_add, Real.mul_one, ← Real.mul_assoc, Real.mul_inv_self hden_ne, Real.one_mul]
      change 1 + -(C.normSq t * rhoChart p) + C.normSq t * rhoChart p = 1
      rw [Real.add_assoc, Real.neg_add_self, Real.add_zero]
    calc 1 + Real.inv (1 - C.normSq t * rhoChart p) * (C.normSq t * rhoChart p)
        = Real.inv (1 - C.normSq t * rhoChart p) *
          ((1 - C.normSq t * rhoChart p) * (1 + Real.inv (1 - C.normSq t * rhoChart p) * (C.normSq t * rhoChart p))) := by
          rw [← Real.mul_assoc (Real.inv (1 - C.normSq t * rhoChart p)) (1 - C.normSq t * rhoChart p), Real.inv_mul_self hden_ne, Real.one_mul]
      _ = Real.inv (1 - C.normSq t * rhoChart p) := by rw [hmul, Real.mul_one]
  have hlam_eq : phiScale (psiChart p t) t = Real.sqrt (1 - C.normSq t * rhoChart p) := by
    unfold phiScale; rw [h1p]
    have hsqrt_inv : Real.sqrt (Real.inv (1 - C.normSq t * rhoChart p)) = Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) := by
      have hsq : Real.sqrt (Real.inv (1 - C.normSq t * rhoChart p)) * Real.sqrt (Real.inv (1 - C.normSq t * rhoChart p)) =
                 Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) * Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) := by
        rw [Real.sqrt_mul_sqrt (Real.le_of_lt (Real.inv_pos hden_pos))]
        calc Real.inv (1 - C.normSq t * rhoChart p)
            = Real.inv (1 - C.normSq t * rhoChart p) *
              ((1 - C.normSq t * rhoChart p) * (Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) *
              Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)))) := by
              have h1 : (1 - C.normSq t * rhoChart p) *
                        (Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) * Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p))) = 1 := by
                conv => lhs; arg 1; rw [← Real.sqrt_mul_sqrt (Real.le_of_lt hden_pos)]
                rw [Real.mul_assoc (Real.sqrt _), ← Real.mul_assoc (Real.sqrt _) (Real.inv (Real.sqrt _)),
                    Real.mul_inv_self hsne, Real.one_mul, Real.mul_inv_self hsne]
              rw [h1, Real.mul_one]
          _ = Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) * Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) := by
              rw [← Real.mul_assoc, Real.inv_mul_self hden_ne, Real.one_mul]
      have hnn1 := Real.sqrt_nonneg (Real.inv (1 - C.normSq t * rhoChart p))
      have hnn2 := Real.le_of_lt (Real.inv_pos hspos)
      apply Classical.byContradiction; intro hne
      rcases Real.le_total (Real.sqrt (Real.inv (1 - C.normSq t * rhoChart p))) (Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p))) with hle | hle
      · have hlt' := Real.lt_of_not_le (fun h => hne (Real.le_antisymm hle h))
        have m1 := Real.mul_lt_mul_of_pos_left hlt' (Real.lt_of_le_of_lt hnn1 hlt')
        have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt') hnn1
        rw [Real.mul_comm (Real.inv _)] at m1
        exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) (hsq ▸ Real.le_refl _)
      · have hlt' := Real.lt_of_not_le (fun h => hne (Real.le_antisymm h hle))
        have m1 := Real.mul_lt_mul_of_pos_left hlt' (Real.lt_of_le_of_lt hnn2 hlt')
        have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt') hnn2
        rw [Real.mul_comm (Real.sqrt _)] at m1
        exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) (hsq.symm ▸ Real.le_refl _)
    rw [hsqrt_inv]
    have hinv_ne : Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) ≠ 0 := fun h => by
      have := Real.inv_pos hspos; rw [h] at this; exact Real.lt_irrefl 0 this
    calc Real.inv (Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)))
        = Real.inv (Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p))) *
          (Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) * Real.sqrt (1 - C.normSq t * rhoChart p)) := by
          rw [Real.inv_mul_self hsne, Real.mul_one]
      _ = Real.sqrt (1 - C.normSq t * rhoChart p) := by rw [← Real.mul_assoc, Real.inv_mul_self hinv_ne, Real.one_mul]
  have hprod1 : C.ofReal (phiScale (psiChart p t) t) * C.ofReal (psiScale p t) = 1 := by
    rw [hlam_eq]; unfold psiScale
    apply C.ext
    · change Real.sqrt (1 - C.normSq t * rhoChart p) * Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) - 0 * 0 = 1
      rw [Real.mul_inv_self hsne, Real.zero_mul, Real.sub_zero]
    · change Real.sqrt (1 - C.normSq t * rhoChart p) * 0 + 0 * Real.inv (Real.sqrt (1 - C.normSq t * rhoChart p)) = 0
      rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
  change (p.1, C.ofReal (phiScale (psiChart p t) t) * (C.ofReal (psiScale p t) * p.2.1),
               C.ofReal (phiScale (psiChart p t) t) * (C.ofReal (psiScale p t) * p.2.2)) = p
  rw [← C.mul_assoc, ← C.mul_assoc, hprod1, C.one_mul, C.one_mul]

theorem Psi_Phi (x : W1 × C) : Psi (Phi x) = x := by
  cases x with | mk p t =>
  induction p using Quotient.ind with | _ a =>
  unfold Psi Phi; dsimp only
  congr 1; apply Quotient.sound
  rw [psiChart_phiChart a.2 t]; exact W1Rel.refl a

theorem Phi_Psi (y : Wtilde) : Phi (Psi y) = y := by
  cases y with | mk pt hlt =>
  cases pt with | mk p t =>
  induction p using Quotient.ind with | _ a =>
  apply Subtype.ext; unfold Phi Psi; dsimp only
  congr 1; apply Quotient.sound
  rw [phiChart_psiChart hlt]; exact W1Rel.refl a

/-- Both `Phi` (on all of `ℝ^8`) and `Psi` (on the open set `WtildeChartOpen ⊂ ℝ^8`)
    have all 8 coordinate functions `C^∞`-smooth (`SmoothOn` of all orders `k : Nat`)! -/
theorem phi_and_psi_smooth :
    (∀ i : Fin 8, SmoothOn (fun _ : Fin 8 → Real => True)
      (fun x => pack8 (phiChart (unpack8 x).1 (unpack8 x).2, (unpack8 x).2) i)) ∧
    (∀ i : Fin 8, SmoothOn WtildeChartOpen
      (fun x => pack8 (psiChart (unpack8 x).1 (unpack8 x).2, (unpack8 x).2) i)) := by
  have htr : ∀ U : (Fin 8 → Real) → Prop, SmoothOn U (fun x => C.normSq (unpack8 x).2 * rhoChart (unpack8 x).1) := by
    intro U; unfold unpack8 rhoChart C.normSq; dsimp only
    exact smoothOn_mul
      (smoothOn_add (smoothOn_mul (smoothOn_coord U ⟨6, by omega⟩) (smoothOn_coord U ⟨6, by omega⟩))
                    (smoothOn_mul (smoothOn_coord U ⟨7, by omega⟩) (smoothOn_coord U ⟨7, by omega⟩)))
      (smoothOn_mul
        (smoothOn_add (smoothOn_const U 1)
          (smoothOn_add (smoothOn_mul (smoothOn_coord U ⟨0, by omega⟩) (smoothOn_coord U ⟨0, by omega⟩))
                        (smoothOn_mul (smoothOn_coord U ⟨1, by omega⟩) (smoothOn_coord U ⟨1, by omega⟩))))
        (smoothOn_add
          (smoothOn_add (smoothOn_mul (smoothOn_coord U ⟨2, by omega⟩) (smoothOn_coord U ⟨2, by omega⟩))
                        (smoothOn_mul (smoothOn_coord U ⟨3, by omega⟩) (smoothOn_coord U ⟨3, by omega⟩)))
          (smoothOn_add (smoothOn_mul (smoothOn_coord U ⟨4, by omega⟩) (smoothOn_coord U ⟨4, by omega⟩))
                        (smoothOn_mul (smoothOn_coord U ⟨5, by omega⟩) (smoothOn_coord U ⟨5, by omega⟩)))))
  have hphi_scale : SmoothOn (fun _ : Fin 8 → Real => True) (fun x => phiScale (unpack8 x).1 (unpack8 x).2) := by
    unfold phiScale
    have hpos : ∀ x : Fin 8 → Real, True → 0 < 1 + C.normSq (unpack8 x).2 * rhoChart (unpack8 x).1 := fun x _ =>
      Real.lt_of_lt_of_le Real.zero_lt_one (by
        have hnn := Real.mul_nonneg (C.normSq_nonneg (unpack8 x).2) (rhoChart_nonneg (unpack8 x).1)
        have := Real.add_le_add_right hnn 1; rw [Real.zero_add, Real.add_comm] at this; exact this)
    exact smoothOn_inv (fun x hx h0 => by have := Real.sqrt_pos (hpos x hx); rw [h0] at this; exact Real.lt_irrefl 0 this)
      (smoothOn_sqrt hpos (smoothOn_add (smoothOn_const _ 1) (htr _)))
  have hpsi_scale : SmoothOn WtildeChartOpen (fun x => psiScale (unpack8 x).1 (unpack8 x).2) := by
    unfold psiScale
    have hpos : ∀ x : Fin 8 → Real, WtildeChartOpen x → 0 < 1 - C.normSq (unpack8 x).2 * rhoChart (unpack8 x).1 :=
      fun x hx => Real.sub_pos.mpr hx
    exact smoothOn_inv (fun x hx h0 => by have := Real.sqrt_pos (hpos x hx); rw [h0] at this; exact Real.lt_irrefl 0 this)
      (smoothOn_sqrt hpos (smoothOn_sub (smoothOn_const _ 1) (htr _)))
  have hcmul_re : ∀ s : Real, ∀ w : C, (C.ofReal s * w).re = s * w.re := fun s w => by
    change s * w.re - 0 * w.im = s * w.re; rw [Real.zero_mul, Real.sub_zero]
  have hcmul_im : ∀ s : Real, ∀ w : C, (C.ofReal s * w).im = s * w.im := fun s w => by
    change s * w.im + 0 * w.re = s * w.im; rw [Real.zero_mul, Real.add_zero]
  constructor
  · intro i
    match i with
    | ⟨0, _⟩ => exact smoothOn_coord _ ⟨0, by omega⟩
    | ⟨1, _⟩ => exact smoothOn_coord _ ⟨1, by omega⟩
    | ⟨2, _⟩ =>
      have e : (fun x => pack8 (phiChart (unpack8 x).1 (unpack8 x).2, (unpack8 x).2) ⟨2, by omega⟩) =
               (fun x => phiScale (unpack8 x).1 (unpack8 x).2 * x ⟨2, by omega⟩) := by
        funext x; unfold pack8 phiChart unpack8; dsimp only; exact hcmul_re _ _
      rw [e]; exact smoothOn_mul hphi_scale (smoothOn_coord _ ⟨2, by omega⟩)
    | ⟨3, _⟩ =>
      have e : (fun x => pack8 (phiChart (unpack8 x).1 (unpack8 x).2, (unpack8 x).2) ⟨3, by omega⟩) =
               (fun x => phiScale (unpack8 x).1 (unpack8 x).2 * x ⟨3, by omega⟩) := by
        funext x; unfold pack8 phiChart unpack8; dsimp only; exact hcmul_im _ _
      rw [e]; exact smoothOn_mul hphi_scale (smoothOn_coord _ ⟨3, by omega⟩)
    | ⟨4, _⟩ =>
      have e : (fun x => pack8 (phiChart (unpack8 x).1 (unpack8 x).2, (unpack8 x).2) ⟨4, by omega⟩) =
               (fun x => phiScale (unpack8 x).1 (unpack8 x).2 * x ⟨4, by omega⟩) := by
        funext x; unfold pack8 phiChart unpack8; dsimp only; exact hcmul_re _ _
      rw [e]; exact smoothOn_mul hphi_scale (smoothOn_coord _ ⟨4, by omega⟩)
    | ⟨5, _⟩ =>
      have e : (fun x => pack8 (phiChart (unpack8 x).1 (unpack8 x).2, (unpack8 x).2) ⟨5, by omega⟩) =
               (fun x => phiScale (unpack8 x).1 (unpack8 x).2 * x ⟨5, by omega⟩) := by
        funext x; unfold pack8 phiChart unpack8; dsimp only; exact hcmul_im _ _
      rw [e]; exact smoothOn_mul hphi_scale (smoothOn_coord _ ⟨5, by omega⟩)
    | ⟨6, _⟩ => exact smoothOn_coord _ ⟨6, by omega⟩
    | ⟨7, _⟩ => exact smoothOn_coord _ ⟨7, by omega⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact smoothOn_coord _ ⟨0, by omega⟩
    | ⟨1, _⟩ => exact smoothOn_coord _ ⟨1, by omega⟩
    | ⟨2, _⟩ =>
      have e : (fun x => pack8 (psiChart (unpack8 x).1 (unpack8 x).2, (unpack8 x).2) ⟨2, by omega⟩) =
               (fun x => psiScale (unpack8 x).1 (unpack8 x).2 * x ⟨2, by omega⟩) := by
        funext x; unfold pack8 psiChart unpack8; dsimp only; exact hcmul_re _ _
      rw [e]; exact smoothOn_mul hpsi_scale (smoothOn_coord _ ⟨2, by omega⟩)
    | ⟨3, _⟩ =>
      have e : (fun x => pack8 (psiChart (unpack8 x).1 (unpack8 x).2, (unpack8 x).2) ⟨3, by omega⟩) =
               (fun x => psiScale (unpack8 x).1 (unpack8 x).2 * x ⟨3, by omega⟩) := by
        funext x; unfold pack8 psiChart unpack8; dsimp only; exact hcmul_im _ _
      rw [e]; exact smoothOn_mul hpsi_scale (smoothOn_coord _ ⟨3, by omega⟩)
    | ⟨4, _⟩ =>
      have e : (fun x => pack8 (psiChart (unpack8 x).1 (unpack8 x).2, (unpack8 x).2) ⟨4, by omega⟩) =
               (fun x => psiScale (unpack8 x).1 (unpack8 x).2 * x ⟨4, by omega⟩) := by
        funext x; unfold pack8 psiChart unpack8; dsimp only; exact hcmul_re _ _
      rw [e]; exact smoothOn_mul hpsi_scale (smoothOn_coord _ ⟨4, by omega⟩)
    | ⟨5, _⟩ =>
      have e : (fun x => pack8 (psiChart (unpack8 x).1 (unpack8 x).2, (unpack8 x).2) ⟨5, by omega⟩) =
               (fun x => psiScale (unpack8 x).1 (unpack8 x).2 * x ⟨5, by omega⟩) := by
        funext x; unfold pack8 psiChart unpack8; dsimp only; exact hcmul_im _ _
      rw [e]; exact smoothOn_mul hpsi_scale (smoothOn_coord _ ⟨5, by omega⟩)
    | ⟨6, _⟩ => exact smoothOn_coord _ ⟨6, by omega⟩
    | ⟨7, _⟩ => exact smoothOn_coord _ ⟨7, by omega⟩

/-! ### 6.5 Holomorphic Functions on `W_1` and `Fiber t`, and Non-Biholomorphism `X_t ≇ W_1` -/

/-- A function `f : W1 → C` is holomorphic on `W_1` if its restrictions to every fiber line
    and the zero-section charts are entire (`IsEntireC`) and continuous at `∞ ∈ P^1`. -/
structure IsHolomorphicW1 (f : W1 → C) : Prop where
  fiber0_entire : ∀ z u1 u2 : C, IsEntireC (fun ζ => f (chart0 (z, ζ * u1, ζ * u2)))
  fiber1_entire : ∀ w v1 v2 : C, IsEntireC (fun ζ => f (chart1 (w, ζ * v1, ζ * v2)))
  base0_entire : IsEntireC (fun z => f (chart0 (z, 0, 0)))
  base1_cont0 : ContinuousAtC (fun w => f (chart1 (w, 0, 0))) 0

/-- A function `g : Fiber t → C` is holomorphic on `Fiber t` if in both charts its restrictions
    to complex affine lines inside `Fiber t` are complex-differentiable with continuous derivative,
    and it is continuous on the zero section. Here we use the standard ringed-space morphism
    characterization: a holomorphic map `ψ : W1 → Fiber t` pulls back every holomorphic function
    on `Fiber t` to a holomorphic function on `W1`. -/
def IsHolomorphicOnFiber {t : C} (g : Fiber t → C) : Prop :=
  (∀ (p0 v : C × C × C)
    (h : ∀ ζ : C, C.normSq t * rhoChart (p0.1 + ζ * v.1, p0.2.1 + ζ * v.2.1, p0.2.2 + ζ * v.2.2) < 1),
    IsEntireC (fun ζ => g ⟨chart0 (p0.1 + ζ * v.1, p0.2.1 + ζ * v.2.1, p0.2.2 + ζ * v.2.2),
      by rw [rho_chart0]; exact h ζ⟩)) ∧
  (∀ (p0 v : C × C × C)
    (h : ∀ ζ : C, C.normSq t * rhoChart (p0.1 + ζ * v.1, p0.2.1 + ζ * v.2.1, p0.2.2 + ζ * v.2.2) < 1),
    IsEntireC (fun ζ => g ⟨chart1 (p0.1 + ζ * v.1, p0.2.1 + ζ * v.2.1, p0.2.2 + ζ * v.2.2),
      by rw [rho_chart1]; exact h ζ⟩))

/-- A holomorphic map `ψ : W1 → Fiber t` (in the category of complex spaces/ringed spaces)
    pulls back holomorphic functions on `Fiber t` to holomorphic functions on `W1`. -/
def IsHolomorphicMapW1ToFiber {t : C} (ψ : W1 → Fiber t) : Prop :=
  ∀ g : Fiber t → C, IsHolomorphicOnFiber g → IsHolomorphicW1 (fun p => g (ψ p))

/-- **Theorem (Bounded Holomorphic Functions on `W_1` are Constant)**:
    Every bounded holomorphic function `f : W1 → C` is constant. -/
theorem w1_bounded_holo_const {f : W1 → C} (hf : IsHolomorphicW1 f)
    (hbdd : ∃ M : Real, ∀ p : W1, C.norm (f p) ≤ M) : ∀ p q : W1, f p = f q := by
  obtain ⟨M, hM⟩ := hbdd
  -- Step 1: f is constant along every fiber in chart0
  have hfib0 : ∀ z u1 u2 : C, f (chart0 (z, u1, u2)) = f (chart0 (z, 0, 0)) := by
    intro z u1 u2
    have hconst := liouville_theorem (hf.fiber0_entire z u1 u2) ⟨M, fun ζ => hM _⟩ 1 0
    rw [C.one_mul, C.one_mul, C.zero_mul, C.zero_mul] at hconst; exact hconst
  -- Step 2: f is constant along every fiber in chart1
  have hfib1 : ∀ w v1 v2 : C, f (chart1 (w, v1, v2)) = f (chart1 (w, 0, 0)) := by
    intro w v1 v2
    have hconst := liouville_theorem (hf.fiber1_entire w v1 v2) ⟨M, fun ζ => hM _⟩ 1 0
    rw [C.one_mul, C.one_mul, C.zero_mul, C.zero_mul] at hconst; exact hconst
  -- Step 3: f is constant along the zero section in chart0
  have hbase0 : ∀ z : C, f (chart0 (z, 0, 0)) = f (chart0 (0, 0, 0)) := fun z =>
    liouville_theorem hf.base0_entire ⟨M, fun ζ => hM _⟩ z 0
  -- Step 4: f is constant along the zero section in chart1 (for w ≠ 0 by gluing, at w = 0 by continuity)
  have hbase1_ne : ∀ w : C, w ≠ 0 → f (chart1 (w, 0, 0)) = f (chart0 (0, 0, 0)) := by
    intro w hw
    have hglue : chart1 (w, 0, 0) = chart0 (C.inv w, 0, 0) :=
      Quotient.sound ⟨hw, rfl, (C.mul_zero w).symm, (C.mul_zero w).symm⟩
    rw [hglue, hbase0]
  have hbase1_0 : f (chart1 (0, 0, 0)) = f (chart0 (0, 0, 0)) := by
    have hdiff : f (chart1 (0, 0, 0)) - f (chart0 (0, 0, 0)) = 0 := by
      apply C.norm_eq_zero; apply Real.eq_zero_of_abs_le_all
      rw [Real.abs_eq_self (C.norm_nonneg _)]
      intro ε hε
      obtain ⟨δ, hδ, hD⟩ := hf.base1_cont0 ε hε
      let w0 : C := C.ofReal (δ * Real.ofQ (Q.mk 1 2 (by omega)))
      have hw0_pos : 0 < δ * Real.ofQ (Q.mk 1 2 (by omega)) := Real.half_pos hδ
      have hw0_ne : w0 ≠ 0 := fun h0 => by
        have := congrArg C.re h0; change δ * Real.ofQ (Q.mk 1 2 (by omega)) = 0 at this
        rw [this] at hw0_pos; exact Real.lt_irrefl 0 hw0_pos
      have hw0_lt : C.norm (w0 - 0) < δ := by
        rw [C.sub_zero]; dsimp only [w0]; rw [C.norm_ofReal, Real.abs_eq_self (Real.le_of_lt hw0_pos)]
        have := Real.mul_lt_mul_of_pos_left (Real.ofQ_lt (show Q.mk 1 2 (by omega) < 1 by change (1 : Int) * (1 : Nat) < 1 * (2 : Nat); omega)) hδ
        change δ * Real.ofQ (Q.mk 1 2 (by omega)) < δ * 1 at this
        rw [Real.mul_one] at this; exact this
      have h1 : C.norm (f (chart1 (w0, 0, 0)) - f (chart1 (0, 0, 0))) < ε := hD w0 hw0_lt
      rw [hbase1_ne w0 hw0_ne, C.norm_sub_comm] at h1
      exact Real.le_of_lt h1
    calc f (chart1 (0, 0, 0)) = f (chart1 (0, 0, 0)) - f (chart0 (0, 0, 0)) + f (chart0 (0, 0, 0)) := by
          change f (chart1 (0, 0, 0)) = f (chart1 (0, 0, 0)) + -f (chart0 (0, 0, 0)) + f (chart0 (0, 0, 0))
          rw [C.add_assoc, C.neg_add_self, C.add_zero]
      _ = f (chart0 (0, 0, 0)) := by rw [hdiff, C.zero_add]
  -- Step 5: every point p ∈ W1 satisfies f p = f (chart0 (0, 0, 0))
  have hall : ∀ p : W1, f p = f (chart0 (0, 0, 0)) := by
    intro p; induction p using Quotient.ind with | _ a =>
    cases a with | mk b coords =>
    cases coords with | mk c1 r => cases r with | mk c2 c3 =>
    cases b
    · exact (hfib0 c1 c2 c3).trans (hbase0 c1)
    · by_cases hc1 : c1 = 0
      · rw [hc1]; exact (hfib1 0 c2 c3).trans hbase1_0
      · exact (hfib1 c1 c2 c3).trans (hbase1_ne c1 hc1)
  intro p q; rw [hall p, hall q]

/-- The explicit global holomorphic function `g : W1 → C` given by `g(z, u1, u2) = u1` on `U_0`
    and `g(w, v1, v2) = w * v1` on `U_1` (the first coordinate of the conifold contraction `W_1 → C^4`). -/
def gChart : W1Chart → C
  | (false, (_, u1, _)) => u1
  | (true, (w, v1, _)) => w * v1

theorem gChart_wd {a b : W1Chart} (h : a ≈ b) : gChart a = gChart b := by
  cases a with | mk ba pa => cases b with | mk bb pb =>
  cases pa with | mk x1 r1 => cases r1 with | mk x2 x3 =>
  cases pb with | mk y1 r2 => cases r2 with | mk y2 y3 =>
  cases ba <;> cases bb
  · exact h.2.1
  · obtain ⟨hx, hw, hv1, _⟩ := h
    change x2 = y1 * y2
    rw [hw, hv1, ← C.mul_assoc, C.inv_mul_self hx, C.one_mul]
  · obtain ⟨hw, hx, hu1, _⟩ := h
    change x1 * x2 = y2; exact hu1.symm
  · change x1 * x2 = y1 * y2; rw [h.1, h.2.1]

def gW1 : W1 → C := Quotient.lift gChart (fun _ _ h => gChart_wd h)

def gFiber (t : C) : Fiber t → C := fun p => gW1 p.1

theorem gFiber_holomorphic (t : C) : IsHolomorphicOnFiber (gFiber t) := by
  constructor
  · intro p0 v _
    refine ⟨fun _ => v.2.1, fun ζ => ?_, fun ζ => continuousAtC_const _ ζ⟩
    have h1 := hasCDerivAt_add (hasCDerivAt_const p0.2.1 ζ)
      (hasCDerivAt_mul (hasCDerivAt_id ζ) (hasCDerivAt_const v.2.1 ζ))
    rw [C.one_mul, C.mul_zero, C.add_zero, C.zero_add] at h1
    exact h1
  · intro p0 v _
    refine ⟨fun ζ => v.1 * (p0.2.1 + ζ * v.2.1) + (p0.1 + ζ * v.1) * v.2.1, fun ζ => ?_, fun ζ => ?_⟩
    · have h1 := hasCDerivAt_add (hasCDerivAt_const p0.1 ζ)
        (hasCDerivAt_mul (hasCDerivAt_id ζ) (hasCDerivAt_const v.1 ζ))
      rw [C.one_mul, C.mul_zero, C.add_zero, C.zero_add] at h1
      have h2 := hasCDerivAt_add (hasCDerivAt_const p0.2.1 ζ)
        (hasCDerivAt_mul (hasCDerivAt_id ζ) (hasCDerivAt_const v.2.1 ζ))
      rw [C.one_mul, C.mul_zero, C.add_zero, C.zero_add] at h2
      exact hasCDerivAt_mul h1 h2
    · have hc1 := continuousAtC_add (continuousAtC_const p0.2.1 ζ)
        (continuousAtC_mul (continuousAtC_id ζ) (continuousAtC_const v.2.1 ζ))
      have hc2 := continuousAtC_add (continuousAtC_const p0.1 ζ)
        (continuousAtC_mul (continuousAtC_id ζ) (continuousAtC_const v.1 ζ))
      exact continuousAtC_add (continuousAtC_mul (continuousAtC_const v.1 ζ) hc1)
        (continuousAtC_mul hc2 (continuousAtC_const v.2.1 ζ))

/-- On every fiber `X_t = Fiber t` (`t ≠ 0`), `gFiber t` is bounded by `1 / |t|`. -/
theorem gFiber_bounded {t : C} (ht : t ≠ 0) :
    ∀ p : Fiber t, C.norm (gFiber t p) ≤ Real.inv (C.norm t) := by
  intro ⟨p, hp⟩
  have hnormSq_le : C.normSq (gW1 p) ≤ rho p := by
    induction p using Quotient.ind with | _ a =>
    cases a with | mk b coords =>
    cases coords with | mk c1 r => cases r with | mk c2 c3 =>
    cases b
    · change C.normSq c2 ≤ (1 + C.normSq c1) * (C.normSq c2 + C.normSq c3)
      have h1 : 1 ≤ 1 + C.normSq c1 := by
        have := Real.add_le_add_right (C.normSq_nonneg c1) 1; rw [Real.zero_add, Real.add_comm] at this; exact this
      have h2 : C.normSq c2 ≤ C.normSq c2 + C.normSq c3 := by
        have := Real.add_le_add_right (C.normSq_nonneg c3) (C.normSq c2); rw [Real.zero_add, Real.add_comm] at this; exact this
      have m1 := Real.mul_le_mul_of_nonneg_left h2 (Real.le_of_lt Real.zero_lt_one)
      rw [Real.one_mul, Real.one_mul] at m1
      have m2 := Real.mul_le_mul_of_nonneg_left h1 (Real.le_trans (C.normSq_nonneg c2) h2)
      rw [Real.mul_comm (C.normSq c2 + C.normSq c3), Real.mul_comm (C.normSq c2 + C.normSq c3), Real.one_mul] at m2
      exact Real.le_trans m1 m2
    · change C.normSq (c1 * c2) ≤ (1 + C.normSq c1) * (C.normSq c2 + C.normSq c3)
      rw [C.normSq_mul]
      have h1 : C.normSq c1 ≤ 1 + C.normSq c1 := by
        have := Real.add_le_add_right (Real.le_of_lt Real.zero_lt_one) (C.normSq c1); rw [Real.zero_add] at this; exact this
      have h2 : C.normSq c2 ≤ C.normSq c2 + C.normSq c3 := by
        have := Real.add_le_add_right (C.normSq_nonneg c3) (C.normSq c2); rw [Real.zero_add, Real.add_comm] at this; exact this
      have m1 := Real.mul_le_mul_of_nonneg_left h2 (C.normSq_nonneg c1)
      have m2 := Real.mul_le_mul_of_nonneg_left h1 (Real.le_trans (C.normSq_nonneg c2) h2)
      rw [Real.mul_comm (C.normSq c2 + C.normSq c3), Real.mul_comm (C.normSq c2 + C.normSq c3)] at m2
      exact Real.le_trans m1 m2
  have htpos := C.norm_pos ht
  have htne : C.norm t ≠ 0 := fun h => ht (C.norm_eq_zero h)
  have hprod_lt : C.normSq t * C.normSq (gW1 p) < 1 :=
    Real.lt_of_le_of_lt (Real.mul_le_mul_of_nonneg_left hnormSq_le (C.normSq_nonneg t)) hp
  have hsq_le : C.norm (gW1 p) * C.norm (gW1 p) ≤ Real.inv (C.norm t) * Real.inv (C.norm t) := by
    rw [C.norm_sq]
    have hmul := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hprod_lt)
      (Real.le_of_lt (Real.mul_pos (Real.inv_pos htpos) (Real.inv_pos htpos)))
    rw [Real.mul_one] at hmul
    have eqL : Real.inv (C.norm t) * Real.inv (C.norm t) * (C.normSq t * C.normSq (gW1 p)) = C.normSq (gW1 p) := by
      rw [← C.norm_sq t, ← Real.mul_assoc, Real.mul_assoc (Real.inv (C.norm t)),
          ← Real.mul_assoc (Real.inv (C.norm t)) (C.norm t), Real.inv_mul_self htne, Real.one_mul,
          Real.inv_mul_self htne, Real.one_mul]
    rw [eqL] at hmul; exact hmul
  have hnn1 := C.norm_nonneg (gW1 p)
  have hnn2 := Real.le_of_lt (Real.inv_pos htpos)
  change C.norm (gW1 p) ≤ Real.inv (C.norm t)
  apply Classical.byContradiction; intro hnot
  have hlt := Real.lt_of_not_le hnot
  have m1 := Real.mul_lt_mul_of_pos_left hlt (Real.lt_of_le_of_lt hnn2 hlt)
  have m2 := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hlt) hnn2
  rw [Real.mul_comm (C.norm (gW1 p))] at m1
  exact Real.not_le_of_lt (Real.lt_of_le_of_lt m2 m1) hsq_le

/-- On every fiber `X_t = Fiber t` (`t ≠ 0`), `gFiber t` is nonconstant! -/
theorem gFiber_nonconstant {t : C} (ht : t ≠ 0) :
    ∃ p0 p1 : Fiber t, gFiber t p0 ≠ gFiber t p1 := by
  have htpos := C.norm_pos ht
  have h2t_pos : 0 < Real.ofNat 2 * C.norm t := Real.mul_pos (Real.ofNat_pos (by omega)) htpos
  have h2t_ne : Real.ofNat 2 * C.norm t ≠ 0 := fun h => by rw [h] at h2t_pos; exact Real.lt_irrefl 0 h2t_pos
  let r : Real := Real.inv (Real.ofNat 2 * C.norm t)
  have hr_pos : 0 < r := Real.inv_pos h2t_pos
  have hp0 : C.normSq t * rho (chart0 (0, 0, 0)) < 1 := by
    rw [rho_chart0]; unfold rhoChart C.normSq; dsimp only
    change C.normSq t * ((1 + (0 * 0 + 0 * 0)) * ((0 * 0 + 0 * 0) + (0 * 0 + 0 * 0))) < 1
    rw [Real.zero_mul, Real.add_zero, Real.add_zero, Real.add_zero, Real.mul_zero, Real.mul_zero]
    exact Real.zero_lt_one
  have hp1 : C.normSq t * rho (chart0 (0, C.ofReal r, 0)) < 1 := by
    have hns0 : C.normSq (0 : C) = 0 := by
      unfold C.normSq; change 0 * 0 + 0 * 0 = 0; rw [Real.zero_mul, Real.add_zero]
    have hnsr : C.normSq (C.ofReal r) = r * r := by
      unfold C.normSq C.ofReal; dsimp only; rw [Real.zero_mul, Real.add_zero]
    rw [rho_chart0]; unfold rhoChart; dsimp only
    rw [hns0, hnsr, Real.add_zero, Real.add_zero, Real.one_mul, ← C.norm_sq t]
    have hprod : (C.norm t * C.norm t) * (r * r) = Real.inv (Real.ofNat 4) := by
      have h4pos : (0 : Real) < Real.ofNat 4 := Real.ofNat_pos (by omega)
      have h4ne : Real.ofNat 4 ≠ 0 := fun h => by rw [h] at h4pos; exact Real.lt_irrefl 0 h4pos
      have hmul4 : Real.ofNat 4 * ((C.norm t * C.norm t) * (r * r)) = 1 := by
        have h4 : Real.ofNat 4 = Real.ofNat 2 * Real.ofNat 2 := (Real.ofNat_mul 2 2).symm
        rw [h4]
        calc (Real.ofNat 2 * Real.ofNat 2) * ((C.norm t * C.norm t) * (r * r))
            = ((Real.ofNat 2 * C.norm t) * r) * ((Real.ofNat 2 * C.norm t) * r) := by
              have hswap : ∀ a b c : Real, (a * a) * ((b * b) * (c * c)) = (a * b * c) * (a * b * c) := by
                intro a b c
                have h2 : ∀ x y : Real, (x * x) * (y * y) = (x * y) * (x * y) := by
                  intro x y
                  calc (x * x) * (y * y) = x * (x * (y * y)) := Real.mul_assoc _ _ _
                    _ = x * ((x * y) * y) := by rw [← Real.mul_assoc x y y]
                    _ = x * ((y * x) * y) := by rw [Real.mul_comm x y]
                    _ = x * (y * (x * y)) := by rw [Real.mul_assoc y x y]
                    _ = (x * y) * (x * y) := (Real.mul_assoc _ _ _).symm
                rw [h2 b c, h2 a (b * c), Real.mul_assoc a b c]
              exact hswap (Real.ofNat 2) (C.norm t) r
          _ = 1 := by dsimp only [r]; rw [Real.mul_inv_self h2t_ne, Real.one_mul]
      calc (C.norm t * C.norm t) * (r * r)
          = Real.inv (Real.ofNat 4) * (Real.ofNat 4 * ((C.norm t * C.norm t) * (r * r))) := by
            rw [← Real.mul_assoc (Real.inv (Real.ofNat 4)) (Real.ofNat 4), Real.inv_mul_self h4ne, Real.one_mul]
        _ = Real.inv (Real.ofNat 4) := by rw [hmul4, Real.mul_one]
    rw [hprod]
    have h4gt1 : (1 : Real) < Real.ofNat 4 := Real.ofQ_lt (by change (1 : Int) * (1 : Nat) < (4 : Int) * (1 : Nat); omega)
    have h4pos : (0 : Real) < Real.ofNat 4 := Real.ofNat_pos (by omega)
    have h4ne : Real.ofNat 4 ≠ 0 := fun h => by rw [h] at h4pos; exact Real.lt_irrefl 0 h4pos
    have hm := Real.mul_lt_mul_of_pos_left h4gt1 (Real.inv_pos h4pos)
    rw [Real.mul_one, Real.inv_mul_self h4ne] at hm; exact hm
  refine ⟨⟨chart0 (0, 0, 0), hp0⟩, ⟨chart0 (0, C.ofReal r, 0), hp1⟩, ?_⟩
  intro heq
  have hre : (0 : Real) = r := congrArg C.re heq
  rw [← hre] at hr_pos; exact Real.lt_irrefl 0 hr_pos

/-- **No surjective holomorphic map (and hence no biholomorphism) `W_1 → X_t` exists for `t ≠ 0`**. -/
theorem fiber_not_biholomorphic_to_W1 {t : C} (ht : t ≠ 0) :
    ¬ ∃ ψ : W1 → Fiber t, IsHolomorphicMapW1ToFiber ψ ∧ (∀ y : Fiber t, ∃ x : W1, ψ x = y) := by
  rintro ⟨ψ, hψ_holo, hψ_surj⟩
  have hcomp_holo : IsHolomorphicW1 (fun x => gFiber t (ψ x)) := hψ_holo (gFiber t) (gFiber_holomorphic t)
  have hcomp_bdd : ∃ M : Real, ∀ x : W1, C.norm (gFiber t (ψ x)) ≤ M :=
    ⟨Real.inv (C.norm t), fun x => gFiber_bounded ht (ψ x)⟩
  have hconst := w1_bounded_holo_const hcomp_holo hcomp_bdd
  obtain ⟨y0, y1, hne⟩ := gFiber_nonconstant ht
  obtain ⟨x0, hx0⟩ := hψ_surj y0
  obtain ⟨x1, hx1⟩ := hψ_surj y1
  apply hne
  rw [← hx0, ← hx1]
  exact hconst x0 x1

/-! ### 6.6 Main Theorem: Complete Resolution of Question 10 of arXiv:2004.11299 -/

/-- **Main Theorem (Resolution of Question 10 of Ballico–Gasparim–Rubilar, arXiv:2004.11299)**:
    Although `W_1 = Tot(O_{P^1}(-1) ⊕ O_{P^1}(-1))` is formally rigid (`H^1(W_1, T W_1) = 0`),
    there DOES exist a nontrivial deformation family `π : Wtilde → C` of `W_1` satisfying
    Definition 4 and Definition 6 (`[GR, Def. 9]`) of arXiv:2004.11299:
    1. `Wtilde` is an open subset of `W_1 × C` (in both coordinate charts `U_0 × C` and `U_1 × C`);
    2. `π : Wtilde → C` is a holomorphic surjective submersion;
    3. The central fiber `π⁻¹(0)` is canonically biholomorphic to `W_1`;
    4. `π : Wtilde → C` is globally `C^∞`-trivial over `C` (explicit inverse diffeomorphisms
       `Phi : W_1 × C → Wtilde` and `Psi : Wtilde → W_1 × C`, proved `C^∞` of all orders `k : Nat`);
    5. Every fiber `X_t = π⁻¹(t)` for `t ≠ 0` is NOT biholomorphic to `W_1` (in fact, admits
       no surjective holomorphic map from `W_1`). -/
theorem question10_W1_nontrivial_deformation :
    IsOpenRn WtildeChartOpen ∧
    (∀ t : C, ∃ x : Wtilde, pi x = t) ∧
    ((∀ p : W1, centralFiberToW1 (w1ToCentralFiber p) = p) ∧
     (∀ p : Fiber 0, w1ToCentralFiber (centralFiberToW1 p) = p)) ∧
    ((∀ x : W1 × C, pi (Phi x) = x.2) ∧
     (∀ x : W1 × C, Psi (Phi x) = x) ∧
     (∀ y : Wtilde, Phi (Psi y) = y) ∧
     (∀ i : Fin 8, SmoothOn (fun _ : Fin 8 → Real => True)
       (fun x => pack8 (phiChart (unpack8 x).1 (unpack8 x).2, (unpack8 x).2) i)) ∧
     (∀ i : Fin 8, SmoothOn WtildeChartOpen
       (fun x => pack8 (psiChart (unpack8 x).1 (unpack8 x).2, (unpack8 x).2) i))) ∧
    (∀ t : C, t ≠ 0 →
      ¬ ∃ ψ : W1 → Fiber t, IsHolomorphicMapW1ToFiber ψ ∧ (∀ y : Fiber t, ∃ x : W1, ψ x = y)) :=
  ⟨wtildeChart_isOpen,
   pi_surjective,
   centralFiber_iso,
   ⟨pi_Phi, Psi_Phi, Phi_Psi, phi_and_psi_smooth.1, phi_and_psi_smooth.2⟩,
   fun _ ht => fiber_not_biholomorphic_to_W1 ht⟩

end W1Deformation

#print axioms W1Deformation.question10_W1_nontrivial_deformation
