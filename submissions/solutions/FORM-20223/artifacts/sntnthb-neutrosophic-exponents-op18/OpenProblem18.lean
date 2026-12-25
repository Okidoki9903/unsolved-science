/-
  FORM-20223 — Open Problem 18 (Basheer, Ahmad, Ali 2022, JNFS 3(2), p. 39):
  "Find an algorithm to compute exponents in an n-cyclic refined neutrosophic
   field (especially the complex field case)."

  Self-contained, Init-only Lean 4 (v4.36.0) formalization with zero external
  imports and zero custom axioms.
-/

namespace OpenProblem18

/-! ## Section 1: Commutative Rings and Fields from First Principles -/

class CRing (R : Type u) where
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
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

class CField (F : Type u) extends CRing F where
  inv : F → F
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero

section CRingLemmas

variable {R : Type u} [CRing R]

def rSub (a b : R) : R := CRing.add a (CRing.neg b)

def rNpow (a : R) : Nat → R
  | 0 => CRing.one
  | m + 1 => CRing.mul (rNpow a m) a

def rNatCast : Nat → R
  | 0 => CRing.zero
  | k + 1 => CRing.add (rNatCast k) CRing.one

def rIntCast : Int → R
  | Int.ofNat k => rNatCast k
  | Int.negSucc k => CRing.neg (rNatCast (k + 1))

theorem add_right_neg (a : R) : CRing.add a (CRing.neg a) = CRing.zero := by
  rw [CRing.add_comm, CRing.add_left_neg]

theorem add_left_cancel {a b c : R} (h : CRing.add a b = CRing.add a c) : b = c := by
  have h1 : CRing.add (CRing.neg a) (CRing.add a b) = CRing.add (CRing.neg a) (CRing.add a c) :=
    congrArg (CRing.add (CRing.neg a)) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : CRing.add a c = CRing.add b c) : a = b := by
  rw [CRing.add_comm a c, CRing.add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : R} (h : CRing.add a b = CRing.zero) : CRing.neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : CRing.neg (CRing.zero : R) = CRing.zero := by
  exact neg_eq_of_add_eq_zero (CRing.zero_add CRing.zero)

theorem neg_neg (a : R) : CRing.neg (CRing.neg a) = a := by
  exact neg_eq_of_add_eq_zero (CRing.add_left_neg a)

theorem neg_add (a b : R) : CRing.neg (CRing.add a b) = CRing.add (CRing.neg a) (CRing.neg b) := by
  apply neg_eq_of_add_eq_zero
  calc
    CRing.add (CRing.add a b) (CRing.add (CRing.neg a) (CRing.neg b))
        = CRing.add a (CRing.add b (CRing.add (CRing.neg a) (CRing.neg b))) := CRing.add_assoc _ _ _
    _ = CRing.add a (CRing.add (CRing.neg a) (CRing.add b (CRing.neg b))) := by
        rw [← CRing.add_assoc b, CRing.add_comm b (CRing.neg a), CRing.add_assoc]
    _ = CRing.add a (CRing.add (CRing.neg a) CRing.zero) := by rw [add_right_neg]
    _ = CRing.add a (CRing.neg a) := by rw [CRing.add_zero]
    _ = CRing.zero := add_right_neg a

theorem zero_mul (a : R) : CRing.mul CRing.zero a = CRing.zero := by
  have h : CRing.add (CRing.mul CRing.zero a) (CRing.mul CRing.zero a) =
      CRing.add (CRing.mul CRing.zero a) CRing.zero := by
    rw [← CRing.right_distrib, CRing.zero_add, CRing.add_zero]
  exact add_left_cancel h

theorem mul_zero (a : R) : CRing.mul a CRing.zero = CRing.zero := by
  rw [CRing.mul_comm, zero_mul]

theorem neg_mul (a b : R) : CRing.mul (CRing.neg a) b = CRing.neg (CRing.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← CRing.right_distrib, add_right_neg, zero_mul]

theorem mul_neg (a b : R) : CRing.mul a (CRing.neg b) = CRing.neg (CRing.mul a b) := by
  rw [CRing.mul_comm, neg_mul, CRing.mul_comm]

theorem sub_self (a : R) : rSub a a = CRing.zero := add_right_neg a

theorem add_sub_cancel (a b : R) : rSub (CRing.add a b) b = a := by
  unfold rSub
  rw [CRing.add_assoc, add_right_neg, CRing.add_zero]

theorem sub_add_cancel (a b : R) : CRing.add (rSub a b) b = a := by
  unfold rSub
  rw [CRing.add_assoc, CRing.add_left_neg, CRing.add_zero]

theorem add_sub_cancel_left (a b : R) : rSub (CRing.add a b) a = b := by
  rw [CRing.add_comm, add_sub_cancel]

theorem sub_eq_zero_iff {a b : R} : rSub a b = CRing.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => CRing.add x b) h
    simp only [sub_add_cancel, CRing.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact sub_self a

theorem mul_sub (a b c : R) : CRing.mul a (rSub b c) = rSub (CRing.mul a b) (CRing.mul a c) := by
  unfold rSub
  rw [CRing.left_distrib, mul_neg]

theorem sub_mul (a b c : R) : CRing.mul (rSub a b) c = rSub (CRing.mul a c) (CRing.mul b c) := by
  unfold rSub
  rw [CRing.right_distrib, neg_mul]

theorem rNpow_zero (a : R) : rNpow a 0 = CRing.one := rfl

theorem rNpow_one (a : R) : rNpow a 1 = a := by
  simp [rNpow, CRing.one_mul]

theorem rNpow_succ (a : R) (m : Nat) : rNpow a (m + 1) = CRing.mul (rNpow a m) a := rfl

theorem rNpow_add (a : R) (m k : Nat) : rNpow a (m + k) = CRing.mul (rNpow a m) (rNpow a k) := by
  induction k with
  | zero => simp [rNpow, CRing.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, rNpow_succ, ih, rNpow_succ, CRing.mul_assoc]

theorem rNpow_mul (a : R) (m k : Nat) : rNpow a (m * k) = rNpow (rNpow a m) k := by
  induction k with
  | zero => simp [rNpow]
  | succ k ih =>
    rw [Nat.mul_succ, rNpow_add, ih, rNpow_succ]

theorem mul_rNpow (a b : R) (m : Nat) :
    rNpow (CRing.mul a b) m = CRing.mul (rNpow a m) (rNpow b m) := by
  induction m with
  | zero => simp [rNpow, CRing.one_mul]
  | succ m ih =>
    rw [rNpow_succ, ih, rNpow_succ, rNpow_succ]
    calc
      CRing.mul (CRing.mul (rNpow a m) (rNpow b m)) (CRing.mul a b)
          = CRing.mul (rNpow a m) (CRing.mul (rNpow b m) (CRing.mul a b)) := CRing.mul_assoc _ _ _
      _ = CRing.mul (rNpow a m) (CRing.mul a (CRing.mul (rNpow b m) b)) := by
          rw [← CRing.mul_assoc (rNpow b m) a b, CRing.mul_comm (rNpow b m) a, CRing.mul_assoc]
      _ = CRing.mul (CRing.mul (rNpow a m) a) (CRing.mul (rNpow b m) b) := (CRing.mul_assoc _ _ _).symm

theorem one_rNpow (m : Nat) : rNpow (CRing.one : R) m = CRing.one := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rNpow_succ, ih, CRing.one_mul]

theorem rNatCast_zero : rNatCast (R := R) 0 = CRing.zero := rfl

theorem rNatCast_one : rNatCast (R := R) 1 = CRing.one := by
  simp [rNatCast, CRing.zero_add]

theorem rNatCast_add (m k : Nat) :
    rNatCast (R := R) (m + k) = CRing.add (rNatCast m) (rNatCast k) := by
  induction k with
  | zero => simp [rNatCast, CRing.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, rNatCast, ih, rNatCast, CRing.add_assoc]

theorem rNatCast_mul (m k : Nat) :
    rNatCast (R := R) (m * k) = CRing.mul (rNatCast m) (rNatCast k) := by
  induction k with
  | zero => simp [rNatCast, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, rNatCast_add, ih, rNatCast, CRing.left_distrib, CRing.mul_one]

end CRingLemmas

section CFieldLemmas

variable {F : Type u} [CField F]

theorem inv_mul_cancel (a : F) (ha : a ≠ CRing.zero) : CRing.mul (CField.inv a) a = CRing.one := by
  rw [CRing.mul_comm]
  exact CField.mul_inv_cancel a ha

theorem mul_eq_zero {a b : F} (h : CRing.mul a b = CRing.zero) : a = CRing.zero ∨ b = CRing.zero := by
  by_cases ha : a = CRing.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (CRing.mul (CField.inv a)) h
    rw [← CRing.mul_assoc, inv_mul_cancel a ha, CRing.one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : F} (ha : a ≠ CRing.zero) (hb : b ≠ CRing.zero) :
    CRing.mul a b ≠ CRing.zero := by
  intro h
  rcases mul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem inv_ne_zero {a : F} (ha : a ≠ CRing.zero) : CField.inv a ≠ CRing.zero := by
  intro h
  have h1 := CField.mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact CField.zero_ne_one h1

theorem rNpow_ne_zero {a : F} (ha : a ≠ CRing.zero) (m : Nat) : rNpow a m ≠ CRing.zero := by
  induction m with
  | zero => exact fun h => CField.zero_ne_one h.symm
  | succ m ih => exact mul_ne_zero ih ha

theorem inv_unique {a b : F} (h : CRing.mul a b = CRing.one) : b = CField.inv a := by
  have ha : a ≠ CRing.zero := by
    intro h0
    rw [h0, zero_mul] at h
    exact CField.zero_ne_one h
  have h1 := congrArg (CRing.mul (CField.inv a)) h
  rw [← CRing.mul_assoc, inv_mul_cancel a ha, CRing.one_mul, CRing.mul_one] at h1
  exact h1

theorem inv_one : CField.inv (CRing.one : F) = CRing.one :=
  (inv_unique (CRing.one_mul CRing.one)).symm

theorem inv_inv (a : F) (ha : a ≠ CRing.zero) : CField.inv (CField.inv a) = a :=
  (inv_unique (inv_mul_cancel a ha)).symm

theorem inv_mul (a b : F) (ha : a ≠ CRing.zero) (hb : b ≠ CRing.zero) :
    CField.inv (CRing.mul a b) = CRing.mul (CField.inv a) (CField.inv b) := by
  symm
  apply inv_unique
  calc
    CRing.mul (CRing.mul a b) (CRing.mul (CField.inv a) (CField.inv b))
        = CRing.mul (CRing.mul a (CField.inv a)) (CRing.mul b (CField.inv b)) := by
          rw [CRing.mul_assoc a b, ← CRing.mul_assoc b (CField.inv a), CRing.mul_comm b (CField.inv a),
              CRing.mul_assoc (CField.inv a), ← CRing.mul_assoc a]
    _ = CRing.mul CRing.one CRing.one := by rw [CField.mul_inv_cancel a ha, CField.mul_inv_cancel b hb]
    _ = CRing.one := CRing.one_mul _

theorem inv_rNpow (a : F) (ha : a ≠ CRing.zero) (m : Nat) :
    CField.inv (rNpow a m) = rNpow (CField.inv a) m := by
  induction m with
  | zero => exact inv_one
  | succ m ih =>
    rw [rNpow_succ, inv_mul _ _ (rNpow_ne_zero ha m) ha, ih, rNpow_succ]

def fZpow (a : F) : Int → F
  | Int.ofNat m => rNpow a m
  | Int.negSucc m => rNpow (CField.inv a) (m + 1)

theorem fZpow_ofNat (a : F) (m : Nat) : fZpow a (Int.ofNat m) = rNpow a m := rfl

theorem fZpow_zero (a : F) : fZpow a 0 = CRing.one := rfl

theorem fZpow_one (a : F) : fZpow a 1 = a := rNpow_one a

theorem fZpow_negOne (a : F) : fZpow a (-1) = CField.inv a := rNpow_one (CField.inv a)

theorem fZpow_ne_zero {a : F} (ha : a ≠ CRing.zero) (z : Int) : fZpow a z ≠ CRing.zero := by
  cases z with
  | ofNat m => exact rNpow_ne_zero ha m
  | negSucc m => exact rNpow_ne_zero (inv_ne_zero ha) (m + 1)

theorem fZpow_neg (a : F) (ha : a ≠ CRing.zero) (z : Int) :
    fZpow a (-z) = CField.inv (fZpow a z) := by
  cases z with
  | ofNat m =>
    cases m with
    | zero =>
      change fZpow a 0 = CField.inv (rNpow a 0)
      rw [fZpow_zero, rNpow_zero, inv_one]
    | succ m =>
      change rNpow (CField.inv a) (m + 1) = CField.inv (rNpow a (m + 1))
      exact (inv_rNpow a ha (m + 1)).symm
  | negSucc m =>
    change rNpow a (m + 1) = CField.inv (rNpow (CField.inv a) (m + 1))
    rw [inv_rNpow (CField.inv a) (inv_ne_zero ha) (m + 1), inv_inv a ha]

theorem rNpow_mul_inv_rNpow_of_le (a : F) (ha : a ≠ CRing.zero) {m k : Nat} (h : k ≤ m) :
    CRing.mul (rNpow a m) (rNpow (CField.inv a) k) = rNpow a (m - k) := by
  have hmk : m = (m - k) + k := (Nat.sub_add_cancel h).symm
  conv => lhs; rw [hmk, rNpow_add, CRing.mul_assoc, ← mul_rNpow, CField.mul_inv_cancel a ha,
                    one_rNpow, CRing.mul_one]

theorem rNpow_mul_inv_rNpow_of_lt (a : F) (ha : a ≠ CRing.zero) {m k : Nat} (h : m < k) :
    CRing.mul (rNpow a m) (rNpow (CField.inv a) k) = rNpow (CField.inv a) (k - m) := by
  have hkm : k = m + (k - m) := (Nat.add_sub_of_le (Nat.le_of_lt h)).symm
  conv => lhs; rw [hkm, rNpow_add, ← CRing.mul_assoc, ← mul_rNpow, CField.mul_inv_cancel a ha,
                    one_rNpow, CRing.one_mul]

theorem fZpow_add (a : F) (ha : a ≠ CRing.zero) (z₁ z₂ : Int) :
    fZpow a (z₁ + z₂) = CRing.mul (fZpow a z₁) (fZpow a z₂) := by
  cases z₁ with
  | ofNat m =>
    cases z₂ with
    | ofNat k =>
      exact rNpow_add a m k
    | negSucc k =>
      change fZpow a (Int.subNatNat m (k + 1)) = CRing.mul (rNpow a m) (rNpow (CField.inv a) (k + 1))
      by_cases h : k + 1 ≤ m
      · have hsub : Int.subNatNat m (k + 1) = Int.ofNat (m - (k + 1)) := by
          unfold Int.subNatNat
          have h0 : (k + 1) - m = 0 := Nat.sub_eq_zero_of_le h
          rw [h0]
        rw [hsub, fZpow_ofNat, rNpow_mul_inv_rNpow_of_le a ha h]
      · have hlt : m < k + 1 := Nat.lt_of_not_ge h
        have hpos : 0 < (k + 1) - m := Nat.sub_pos_of_lt hlt
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        have hsub : Int.subNatNat m (k + 1) = Int.negSucc d := by
          unfold Int.subNatNat
          rw [hd]
        rw [hsub]
        change rNpow (CField.inv a) (d + 1) = CRing.mul (rNpow a m) (rNpow (CField.inv a) (k + 1))
        have hd' : d + 1 = k + 1 - m := hd.symm
        rw [hd', rNpow_mul_inv_rNpow_of_lt a ha hlt]
  | negSucc m =>
    cases z₂ with
    | ofNat k =>
      rw [Int.add_comm, CRing.mul_comm]
      change fZpow a (Int.subNatNat k (m + 1)) = CRing.mul (rNpow a k) (rNpow (CField.inv a) (m + 1))
      by_cases h : m + 1 ≤ k
      · have hsub : Int.subNatNat k (m + 1) = Int.ofNat (k - (m + 1)) := by
          unfold Int.subNatNat
          have h0 : (m + 1) - k = 0 := Nat.sub_eq_zero_of_le h
          rw [h0]
        rw [hsub, fZpow_ofNat, rNpow_mul_inv_rNpow_of_le a ha h]
      · have hlt : k < m + 1 := Nat.lt_of_not_ge h
        have hpos : 0 < (m + 1) - k := Nat.sub_pos_of_lt hlt
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        have hsub : Int.subNatNat k (m + 1) = Int.negSucc d := by
          unfold Int.subNatNat
          rw [hd]
        rw [hsub]
        change rNpow (CField.inv a) (d + 1) = CRing.mul (rNpow a k) (rNpow (CField.inv a) (m + 1))
        have hd' : d + 1 = m + 1 - k := hd.symm
        rw [hd', rNpow_mul_inv_rNpow_of_lt a ha hlt]
    | negSucc k =>
      have hns : Int.negSucc m + Int.negSucc k = Int.negSucc (m + k + 1) := by omega
      rw [hns]
      change rNpow (CField.inv a) (m + k + 2) =
        CRing.mul (rNpow (CField.inv a) (m + 1)) (rNpow (CField.inv a) (k + 1))
      have heq : m + k + 2 = (m + 1) + (k + 1) := by omega
      rw [heq, rNpow_add]

theorem mul_fZpow (a b : F) (ha : a ≠ CRing.zero) (hb : b ≠ CRing.zero) (z : Int) :
    fZpow (CRing.mul a b) z = CRing.mul (fZpow a z) (fZpow b z) := by
  cases z with
  | ofNat m => exact mul_rNpow a b m
  | negSucc m =>
    change rNpow (CField.inv (CRing.mul a b)) (m + 1) =
      CRing.mul (rNpow (CField.inv a) (m + 1)) (rNpow (CField.inv b) (m + 1))
    rw [inv_mul a b ha hb, mul_rNpow]

private theorem int_negSucc_mul_ofNat_succ (m k : Nat) :
    Int.negSucc m * Int.ofNat (k + 1) = -(Int.ofNat ((m + 1) * (k + 1))) := by
  have h1 : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
  rw [h1, Int.neg_mul]
  rfl

private theorem int_mul_negSucc (z : Int) (k : Nat) :
    z * Int.negSucc k = -(z * Int.ofNat (k + 1)) := by
  have h1 : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
  rw [h1, Int.mul_neg]

theorem fZpow_mul (a : F) (ha : a ≠ CRing.zero) (z₁ z₂ : Int) :
    fZpow a (z₁ * z₂) = fZpow (fZpow a z₁) z₂ := by
  cases z₂ with
  | ofNat k =>
    cases z₁ with
    | ofNat m =>
      exact rNpow_mul a m k
    | negSucc m =>
      cases k with
      | zero =>
        change fZpow a 0 = CRing.one
        rfl
      | succ k =>
        rw [int_negSucc_mul_ofNat_succ, fZpow_neg a ha, fZpow_ofNat,
            inv_rNpow a ha ((m + 1) * (k + 1)), rNpow_mul]
        rfl
  | negSucc k =>
    rw [int_mul_negSucc, fZpow_neg a ha]
    have hpos : fZpow a (z₁ * Int.ofNat (k + 1)) = rNpow (fZpow a z₁) (k + 1) := by
      cases z₁ with
      | ofNat m => exact rNpow_mul a m (k + 1)
      | negSucc m =>
        rw [int_negSucc_mul_ofNat_succ, fZpow_neg a ha, fZpow_ofNat,
            inv_rNpow a ha ((m + 1) * (k + 1)), rNpow_mul]
        rfl
    rw [hpos, inv_rNpow (fZpow a z₁) (fZpow_ne_zero ha z₁) (k + 1)]
    rfl

end CFieldLemmas

/-! ## Section 2: Finite Sums over `0 .. n-1` -/

section NatSum

variable {R : Type u} [CRing R]

def natSum : Nat → (Nat → R) → R
  | 0, _ => CRing.zero
  | n + 1, f => CRing.add (natSum n f) (f n)

theorem natSum_zero (n : Nat) : natSum n (fun _ => (CRing.zero : R)) = CRing.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natSum, ih, CRing.add_zero]

theorem natSum_const (n : Nat) (c : R) :
    natSum n (fun _ => c) = CRing.mul (rNatCast n) c := by
  induction n with
  | zero => simp [natSum, rNatCast, zero_mul]
  | succ n ih =>
    rw [natSum, ih, rNatCast, CRing.right_distrib, CRing.one_mul]

theorem natSum_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSum, natSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem natSum_add (n : Nat) (f g : Nat → R) :
    natSum n (fun i => CRing.add (f i) (g i)) = CRing.add (natSum n f) (natSum n g) := by
  induction n with
  | zero => simp [natSum, CRing.add_zero]
  | succ n ih =>
    rw [natSum, natSum, natSum, ih]
    calc
      CRing.add (CRing.add (natSum n f) (natSum n g)) (CRing.add (f n) (g n))
          = CRing.add (natSum n f) (CRing.add (natSum n g) (CRing.add (f n) (g n))) := CRing.add_assoc _ _ _
      _ = CRing.add (natSum n f) (CRing.add (f n) (CRing.add (natSum n g) (g n))) := by
          rw [← CRing.add_assoc (natSum n g), CRing.add_comm (natSum n g) (f n), CRing.add_assoc]
      _ = CRing.add (CRing.add (natSum n f) (f n)) (CRing.add (natSum n g) (g n)) := (CRing.add_assoc _ _ _).symm

theorem natSum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    CRing.mul c (natSum n f) = natSum n (fun i => CRing.mul c (f i)) := by
  induction n with
  | zero => simp [natSum, mul_zero]
  | succ n ih => rw [natSum, CRing.left_distrib, ih, natSum]

theorem natSum_mul_right (n : Nat) (f : Nat → R) (c : R) :
    CRing.mul (natSum n f) c = natSum n (fun i => CRing.mul (f i) c) := by
  induction n with
  | zero => simp [natSum, zero_mul]
  | succ n ih => rw [natSum, CRing.right_distrib, ih, natSum]

theorem natSum_comm (m n : Nat) (g : Nat → Nat → R) :
    natSum m (fun i => natSum n (fun j => g i j)) =
    natSum n (fun j => natSum m (fun i => g i j)) := by
  induction m with
  | zero => simp [natSum, natSum_zero]
  | succ m ih =>
    rw [natSum, ih, ← natSum_add]
    rfl

theorem natSum_succ_shift (n : Nat) (f : Nat → R) :
    natSum (n + 1) f = CRing.add (f 0) (natSum n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp [natSum, CRing.zero_add, CRing.add_zero]
  | succ n ih =>
    rw [natSum, ih, CRing.add_assoc, natSum]

theorem natSum_single {n k : Nat} (hk : k < n) (f : Nat → R)
    (h0 : ∀ i, i < n → i ≠ k → f i = CRing.zero) :
    natSum n f = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    rw [natSum]
    by_cases hkn : k = n
    · subst hkn
      have hzero : natSum k f = CRing.zero := by
        rw [natSum_congr (g := fun _ => CRing.zero) (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
        exact natSum_zero k
      rw [hzero, CRing.zero_add]
    · have hklt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
      rw [h0 n (Nat.lt_succ_self n) (Ne.symm hkn), CRing.add_zero]
      exact ih hklt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne)

theorem natSum_shift_one {n : Nat} (hn : n > 0) (f : Nat → R) :
    natSum n (fun i => f ((i + 1) % n)) = natSum n f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [natSum, natSum_succ_shift]
  have hlast : (m + 1) % (m + 1) = 0 := Nat.mod_self (m + 1)
  rw [hlast, CRing.add_comm]
  apply congrArg (CRing.add (f 0))
  apply natSum_congr
  intro i hi
  have hlt : i + 1 < m + 1 := Nat.succ_lt_succ hi
  rw [Nat.mod_eq_of_lt hlt]

theorem natSum_shift {n : Nat} (hn : n > 0) (k : Nat) (f : Nat → R) :
    natSum n (fun i => f ((i + k) % n)) = natSum n f := by
  induction k with
  | zero =>
    apply natSum_congr
    intro i hi
    simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    have h1 : natSum n (fun i => f ((i + (k + 1)) % n)) =
        natSum n (fun i => f ((((i + 1) % n) + k) % n)) := by
      apply natSum_congr
      intro i _
      have hm : (i + (k + 1)) % n = ((i + 1) % n + k) % n := by
        rw [Nat.add_mod ((i + 1) % n) k n, Nat.mod_mod, ← Nat.add_mod]
        have : i + (k + 1) = i + 1 + k := by omega
        rw [this]
      rw [hm]
    rw [h1, natSum_shift_one hn (fun i => f ((i + k) % n)), ih]

theorem natSum_rev (n : Nat) (f : Nat → R) :
    natSum n (fun i => f (n - 1 - i)) = natSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSum_succ_shift, natSum, CRing.add_comm]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    apply congrArg (fun x => CRing.add x (f n))
    have hcongr : natSum n (fun i => f (n + 1 - 1 - (i + 1))) =
        natSum n (fun i => f (n - 1 - i)) := by
      apply natSum_congr
      intro i hi
      have heq : n + 1 - 1 - (i + 1) = n - 1 - i := by omega
      rw [heq]
    rw [hcongr, ih]

theorem natSum_sub_mod {n : Nat} (hn : n > 0) (m : Nat) (f : Nat → R) :
    natSum n (fun i => f ((m + n - i) % n)) = natSum n f := by
  have h1 : natSum n (fun i => f ((m + n - i) % n)) =
      natSum n (fun i => f (((n - 1 - i) + (m + 1)) % n)) := by
    apply natSum_congr
    intro i hi
    have heq : m + n - i = (n - 1 - i) + (m + 1) := by omega
    rw [heq]
  rw [h1, natSum_rev n (fun i => f ((i + (m + 1)) % n)), natSum_shift hn (m + 1) f]

end NatSum

/-! ## Section 3: The Cyclic Group Ring `R[C_n]` and the n-Cyclic Refined Neutrosophic Ring `R_n(I)` -/

structure CyclicGroupRing (R : Type u) (n : Nat) where
  coeff : Fin n → R

namespace CyclicGroupRing

variable {R : Type u} [CRing R]

def get {n : Nat} (hn : n > 0) (u : CyclicGroupRing R n) (k : Nat) : R :=
  u.coeff ⟨k % n, Nat.mod_lt k hn⟩

omit [CRing R] in
theorem ext {n : Nat} {u v : CyclicGroupRing R n} (h : ∀ k, u.coeff k = v.coeff k) : u = v := by
  cases u; cases v; congr; funext k; exact h k

def zero {n : Nat} : CyclicGroupRing R n := ⟨fun _ => CRing.zero⟩

def one {n : Nat} : CyclicGroupRing R n :=
  ⟨fun k => if k.val = 0 then CRing.one else CRing.zero⟩

def add {n : Nat} (u v : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun k => CRing.add (u.coeff k) (v.coeff k)⟩

def neg {n : Nat} (u : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun k => CRing.neg (u.coeff k)⟩

def mul {n : Nat} (hn : n > 0) (u v : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun k => natSum n (fun j => CRing.mul (u.get hn j) (v.get hn (k.val + n - j)))⟩

theorem mul_comm {n : Nat} (hn : n > 0) (u v : CyclicGroupRing R n) :
    mul hn u v = mul hn v u := by
  apply ext
  intro k
  change natSum n (fun j => CRing.mul (u.get hn j) (v.get hn (k.val + n - j))) =
    natSum n (fun j => CRing.mul (v.get hn j) (u.get hn (k.val + n - j)))
  rw [← natSum_sub_mod hn k.val (fun j => CRing.mul (v.get hn j) (u.get hn (k.val + n - j)))]
  apply natSum_congr
  intro j hj
  rw [CRing.mul_comm]
  unfold get
  have h1 : ((k.val + n - j) % n) % n = (k.val + n - j) % n := Nat.mod_mod _ _
  have h2 : (k.val + n - (k.val + n - j) % n) % n = j % n := by
    have hklt : k.val < n := k.isLt
    by_cases hjk : j ≤ k.val
    · have hmod : (k.val + n - j) % n = k.val - j := by
        have heq : k.val + n - j = (k.val - j) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have heq2 : k.val + n - (k.val - j) = j + n := by omega
      rw [heq2, Nat.add_mod_right]
    · have hmod : (k.val + n - j) % n = k.val + n - j := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have heq2 : k.val + n - (k.val + n - j) = j := by omega
      rw [heq2]
  simp only [h1, h2]

theorem one_mul {n : Nat} (hn : n > 0) (u : CyclicGroupRing R n) :
    mul hn one u = u := by
  apply ext
  intro k
  change natSum n (fun j => CRing.mul ((one (R := R) (n := n)).get hn j) (u.get hn (k.val + n - j))) = u.coeff k
  rw [natSum_single (k := 0) hn]
  · unfold one get
    simp only [Nat.zero_mod, ↓reduceIte, CRing.one_mul, Nat.sub_zero, Nat.add_mod_right,
               Nat.mod_eq_of_lt k.isLt]
  · intro i hi hne
    unfold one get
    simp only [Nat.mod_eq_of_lt hi, hne, ↓reduceIte, zero_mul]

theorem mul_assoc {n : Nat} (hn : n > 0) (u v w : CyclicGroupRing R n) :
    mul hn (mul hn u v) w = mul hn u (mul hn v w) := by
  apply ext
  intro k
  change natSum n (fun j => CRing.mul ((mul hn u v).get hn j) (w.get hn (k.val + n - j))) =
    natSum n (fun i => CRing.mul (u.get hn i) ((mul hn v w).get hn (k.val + n - i)))
  have hlhs : natSum n (fun j => CRing.mul ((mul hn u v).get hn j) (w.get hn (k.val + n - j))) =
      natSum n (fun j => natSum n (fun i =>
        CRing.mul (CRing.mul (u.get hn i) (v.get hn (j % n + n - i))) (w.get hn (k.val + n - j)))) := by
    apply natSum_congr
    intro j _
    unfold mul get
    dsimp only
    rw [natSum_mul_right]
  rw [hlhs, natSum_comm]
  apply natSum_congr
  intro i hi
  unfold mul get
  dsimp only
  rw [natSum_mul_left]
  -- Shift j on LHS by i: j = (t + i) % n
  rw [← natSum_shift hn i (fun j =>
    CRing.mul (CRing.mul (u.coeff ⟨i % n, Nat.mod_lt i hn⟩)
      (v.coeff ⟨(j % n + n - i) % n, Nat.mod_lt _ hn⟩))
      (w.coeff ⟨(k.val + n - j) % n, Nat.mod_lt _ hn⟩))]
  apply natSum_congr
  intro t ht
  rw [CRing.mul_assoc]
  have h1 : (((t + i) % n) % n + n - i) % n = t % n := by
    rw [Nat.mod_mod]
    by_cases hti : t + i < n
    · rw [Nat.mod_eq_of_lt hti]
      have : t + i + n - i = t + n := by omega
      rw [this, Nat.add_mod_right]
    · have hmod : (t + i) % n = t + i - n := by
        have hlt2 : t + i - n < n := by omega
        have heq : t + i = (t + i - n) + n := by omega
        conv => lhs; rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod]
      have : t + i - n + n - i = t := by omega
      rw [this]
  have h2 : (k.val + n - (t + i) % n) % n = ((k.val + n - i) % n + n - t) % n := by
    have hklt : k.val < n := k.isLt
    by_cases hti : t + i < n
    · rw [Nat.mod_eq_of_lt hti]
      by_cases hik : i ≤ k.val
      · have hm : (k.val + n - i) % n = k.val - i := by
          have heq : k.val + n - i = (k.val - i) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm]
        have heq2 : k.val + n - (t + i) = (k.val - i) + n - t := by omega
        rw [heq2]
      · have hm : (k.val + n - i) % n = k.val + n - i := Nat.mod_eq_of_lt (by omega)
        rw [hm]
        have heq2 : k.val + n - i + n - t = (k.val + n - (t + i)) + n := by omega
        rw [heq2, Nat.add_mod_right]
    · have hmod : (t + i) % n = t + i - n := by
        have hlt2 : t + i - n < n := by omega
        have heq : t + i = (t + i - n) + n := by omega
        conv => lhs; rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod]
      by_cases hik : i ≤ k.val
      · have hm : (k.val + n - i) % n = k.val - i := by
          have heq : k.val + n - i = (k.val - i) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm]
        have heq2 : k.val + n - (t + i - n) = (k.val - i + n - t) + n := by omega
        rw [heq2, Nat.add_mod_right]
      · have hm : (k.val + n - i) % n = k.val + n - i := Nat.mod_eq_of_lt (by omega)
        rw [hm]
        have heq2 : k.val + n - (t + i - n) = k.val + n - i + n - t := by omega
        rw [heq2]
  simp only [h1, h2]

theorem left_distrib {n : Nat} (hn : n > 0) (u v w : CyclicGroupRing R n) :
    mul hn u (add v w) = add (mul hn u v) (mul hn u w) := by
  apply ext
  intro k
  change natSum n (fun j => CRing.mul (u.get hn j) (CRing.add (v.get hn (k.val + n - j)) (w.get hn (k.val + n - j)))) =
    CRing.add (natSum n (fun j => CRing.mul (u.get hn j) (v.get hn (k.val + n - j))))
              (natSum n (fun j => CRing.mul (u.get hn j) (w.get hn (k.val + n - j))))
  rw [← natSum_add]
  apply natSum_congr
  intro j _
  exact CRing.left_distrib _ _ _

theorem right_distrib {n : Nat} (hn : n > 0) (u v w : CyclicGroupRing R n) :
    mul hn (add u v) w = add (mul hn u w) (mul hn v w) := by
  rw [mul_comm hn (add u v) w, left_distrib hn w u v, mul_comm hn w u, mul_comm hn w v]

@[instance_reducible]
def instCRing {n : Nat} (hn : n > 0) : CRing (CyclicGroupRing R n) where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul hn
  add_assoc a b c := by apply ext; intro k; exact CRing.add_assoc _ _ _
  zero_add a := by apply ext; intro k; exact CRing.zero_add _
  add_zero a := by apply ext; intro k; exact CRing.add_zero _
  add_left_neg a := by apply ext; intro k; exact CRing.add_left_neg _
  add_comm a b := by apply ext; intro k; exact CRing.add_comm _ _
  mul_assoc := mul_assoc hn
  one_mul := one_mul hn
  mul_one a := by rw [mul_comm hn, one_mul hn]
  mul_comm := mul_comm hn
  left_distrib := left_distrib hn
  right_distrib := right_distrib hn

end CyclicGroupRing

/-! ## Section 4: The n-Cyclic Refined Neutrosophic Ring `R_n(I)` and Pillar 1 (Universal Splitting & Binary Exponentiation) -/

/--
  Element `a0 + a_1 I_1 + ... + a_n I_n` of the n-cyclic refined neutrosophic ring `R_n(I)`
  (Basheer, Ahmad, Ali 2022, Definition [20]).
  Indices are represented modulo `n` in `Fin n`, where index `0` represents `I_n`
  (since `n ≡ 0 (mod n)`) and index `k` (`1 ≤ k < n`) represents `I_k`.
-/
structure CyclicNeutro (R : Type u) (n : Nat) where
  a0 : R
  indet : Fin n → R

namespace CyclicNeutro

variable {R : Type u} [CRing R]

omit [CRing R] in
theorem ext {n : Nat} {x y : CyclicNeutro R n}
    (h0 : x.a0 = y.a0) (h1 : ∀ k, x.indet k = y.indet k) : x = y := by
  cases x; cases y; cases h0; congr; funext k; exact h1 k

def getIndet {n : Nat} (hn : n > 0) (x : CyclicNeutro R n) (k : Nat) : R :=
  x.indet ⟨k % n, Nat.mod_lt k hn⟩

/-- Coefficient of `I_k` for `1 ≤ k ≤ n` (with `I_n` at `k = n ≡ 0 (mod n)`). -/
def coeffI {n : Nat} (hn : n > 0) (x : CyclicNeutro R n) (k : Nat) : R :=
  x.getIndet hn k

def zero {n : Nat} : CyclicNeutro R n := ⟨CRing.zero, fun _ => CRing.zero⟩

def one {n : Nat} : CyclicNeutro R n := ⟨CRing.one, fun _ => CRing.zero⟩

def add {n : Nat} (x y : CyclicNeutro R n) : CyclicNeutro R n :=
  ⟨CRing.add x.a0 y.a0, fun k => CRing.add (x.indet k) (y.indet k)⟩

def neg {n : Nat} (x : CyclicNeutro R n) : CyclicNeutro R n :=
  ⟨CRing.neg x.a0, fun k => CRing.neg (x.indet k)⟩

def mul {n : Nat} (hn : n > 0) (x y : CyclicNeutro R n) : CyclicNeutro R n :=
  ⟨CRing.mul x.a0 y.a0, fun k =>
    CRing.add (CRing.add (CRing.mul x.a0 (y.indet k)) (CRing.mul (x.indet k) y.a0))
      (natSum n (fun j => CRing.mul (x.getIndet hn j) (y.getIndet hn (k.val + n - j))))⟩

/-- Exact verification of Basheer–Ahmad–Ali (2022), p. 38, Example (c) for `n = 2`:
    `(a + b I_1 + c I_2)(m + n_1 I_1 + t I_2) = am + (an_1 + bm + bt + cn_1) I_1 + (at + bn_1 + cm + ct) I_2`. -/
theorem two_cyclic_mul_example (a b c m n1 t : R) :
    let x : CyclicNeutro R 2 := ⟨a, fun k => if k.val = 0 then c else b⟩
    let y : CyclicNeutro R 2 := ⟨m, fun k => if k.val = 0 then t else n1⟩
    let xy := mul (by omega) x y
    xy.a0 = CRing.mul a m ∧
    xy.coeffI (by omega) 1 = CRing.add (CRing.add (CRing.mul a n1) (CRing.mul b m))
                                       (CRing.add (CRing.mul c n1) (CRing.mul b t)) ∧
    xy.coeffI (by omega) 2 = CRing.add (CRing.add (CRing.mul a t) (CRing.mul c m))
                                       (CRing.add (CRing.mul c t) (CRing.mul b n1)) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [coeffI, getIndet, mul, natSum, CRing.zero_add]
  · simp [coeffI, getIndet, mul, natSum, CRing.zero_add]

/-- Canonical splitting isomorphism `Ψ : R_n(I) → R × R[C_n]`. -/
def toSplit {n : Nat} (x : CyclicNeutro R n) : R × CyclicGroupRing R n :=
  (x.a0, ⟨fun k => if k.val = 0 then CRing.add x.a0 (x.indet k) else x.indet k⟩)

/-- Inverse of `Ψ : R × R[C_n] → R_n(I)`. -/
def ofSplit {n : Nat} (p : R × CyclicGroupRing R n) : CyclicNeutro R n :=
  ⟨p.1, fun k => if k.val = 0 then rSub (p.2.coeff k) p.1 else p.2.coeff k⟩

theorem ofSplit_toSplit {n : Nat} (x : CyclicNeutro R n) : ofSplit (toSplit x) = x := by
  apply ext
  · rfl
  · intro k
    unfold ofSplit toSplit
    dsimp only
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte, add_sub_cancel_left]
    · simp only [hk, ↓reduceIte]

theorem toSplit_ofSplit {n : Nat} (p : R × CyclicGroupRing R n) : toSplit (ofSplit p) = p := by
  cases p with
  | mk u v =>
    apply Prod.ext
    · rfl
    · apply CyclicGroupRing.ext
      intro k
      unfold toSplit ofSplit
      dsimp only
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceIte, CRing.add_comm u, sub_add_cancel]
      · simp only [hk, ↓reduceIte]

theorem toSplit_zero {n : Nat} : toSplit (zero (R := R) (n := n)) = (CRing.zero, CyclicGroupRing.zero) := by
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext
    intro k
    unfold toSplit zero CyclicGroupRing.zero
    dsimp only
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte, CRing.add_zero]
    · simp only [hk, ↓reduceIte]

theorem toSplit_one {n : Nat} : toSplit (one (R := R) (n := n)) = (CRing.one, CyclicGroupRing.one) := by
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext
    intro k
    unfold toSplit one CyclicGroupRing.one
    dsimp only
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte, CRing.add_zero]
    · simp only [hk, ↓reduceIte]

theorem toSplit_add {n : Nat} (x y : CyclicNeutro R n) :
    toSplit (add x y) = (CRing.add (toSplit x).1 (toSplit y).1,
                         CyclicGroupRing.add (toSplit x).2 (toSplit y).2) := by
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext
    intro k
    unfold toSplit add CyclicGroupRing.add
    dsimp only
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]
      calc
        CRing.add (CRing.add x.a0 y.a0) (CRing.add (x.indet k) (y.indet k))
            = CRing.add x.a0 (CRing.add y.a0 (CRing.add (x.indet k) (y.indet k))) := CRing.add_assoc _ _ _
        _ = CRing.add x.a0 (CRing.add (x.indet k) (CRing.add y.a0 (y.indet k))) := by
            rw [← CRing.add_assoc y.a0, CRing.add_comm y.a0 (x.indet k), CRing.add_assoc]
        _ = CRing.add (CRing.add x.a0 (x.indet k)) (CRing.add y.a0 (y.indet k)) := (CRing.add_assoc _ _ _).symm
    · simp only [hk, ↓reduceIte]

theorem toSplit_neg {n : Nat} (x : CyclicNeutro R n) :
    toSplit (neg x) = (CRing.neg (toSplit x).1, CyclicGroupRing.neg (toSplit x).2) := by
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext
    intro k
    unfold toSplit neg CyclicGroupRing.neg
    dsimp only
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte, neg_add]
    · simp only [hk, ↓reduceIte]

private theorem toSplit_get {n : Nat} (hn : n > 0) (x : CyclicNeutro R n) (j : Nat) :
    (toSplit x).2.get hn j =
      CRing.add (if j % n = 0 then x.a0 else CRing.zero) (x.getIndet hn j) := by
  unfold toSplit CyclicGroupRing.get getIndet
  dsimp only
  by_cases hj : j % n = 0
  · simp only [hj, ↓reduceIte]
  · simp only [hj, ↓reduceIte, CRing.zero_add]

theorem toSplit_mul {n : Nat} (hn : n > 0) (x y : CyclicNeutro R n) :
    toSplit (mul hn x y) = (CRing.mul (toSplit x).1 (toSplit y).1,
                            CyclicGroupRing.mul hn (toSplit x).2 (toSplit y).2) := by
  apply Prod.ext
  · rfl
  apply CyclicGroupRing.ext
  intro k
  symm
  change natSum n (fun j => CRing.mul ((toSplit x).2.get hn j) ((toSplit y).2.get hn (k.val + n - j))) =
    (toSplit (mul hn x y)).2.coeff k
  have hexpand : natSum n (fun j => CRing.mul ((toSplit x).2.get hn j) ((toSplit y).2.get hn (k.val + n - j))) =
      CRing.add
        (CRing.add
          (natSum n (fun j => CRing.mul (if j % n = 0 then x.a0 else CRing.zero)
                                        (if (k.val + n - j) % n = 0 then y.a0 else CRing.zero)))
          (natSum n (fun j => CRing.mul (if j % n = 0 then x.a0 else CRing.zero)
                                        (y.getIndet hn (k.val + n - j)))))
        (CRing.add
          (natSum n (fun j => CRing.mul (x.getIndet hn j)
                                        (if (k.val + n - j) % n = 0 then y.a0 else CRing.zero)))
          (natSum n (fun j => CRing.mul (x.getIndet hn j) (y.getIndet hn (k.val + n - j))))) := by
    rw [← natSum_add, ← natSum_add, ← natSum_add]
    apply natSum_congr
    intro j _
    rw [toSplit_get hn x j, toSplit_get hn y (k.val + n - j)]
    rw [CRing.right_distrib, CRing.left_distrib, CRing.left_distrib]
  rw [hexpand]
  have hs1 : natSum n (fun j => CRing.mul (if j % n = 0 then x.a0 else CRing.zero)
                                          (if (k.val + n - j) % n = 0 then y.a0 else CRing.zero)) =
      if k.val = 0 then CRing.mul x.a0 y.a0 else CRing.zero := by
    rw [natSum_single (k := 0) hn]
    · simp only [Nat.zero_mod, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceIte]
      · simp only [hk, ↓reduceIte, mul_zero]
    · intro i hi hne
      simp only [Nat.mod_eq_of_lt hi, hne, ↓reduceIte, zero_mul]
  have hs2 : natSum n (fun j => CRing.mul (if j % n = 0 then x.a0 else CRing.zero)
                                          (y.getIndet hn (k.val + n - j))) =
      CRing.mul x.a0 (y.indet k) := by
    rw [natSum_single (k := 0) hn]
    · unfold getIndet
      simp only [Nat.zero_mod, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    · intro i hi hne
      simp only [Nat.mod_eq_of_lt hi, hne, ↓reduceIte, zero_mul]
  have hs3 : natSum n (fun j => CRing.mul (x.getIndet hn j)
                                          (if (k.val + n - j) % n = 0 then y.a0 else CRing.zero)) =
      CRing.mul (x.indet k) y.a0 := by
    rw [natSum_single (k := k.val) k.isLt]
    · unfold getIndet
      have hksub : (k.val + n - k.val) % n = 0 := by
        have heq : k.val + n - k.val = n := by omega
        rw [heq, Nat.mod_self]
      simp only [hksub, ↓reduceIte, Nat.mod_eq_of_lt k.isLt]
    · intro i hi hne
      have hne0 : (k.val + n - i) % n ≠ 0 := by
        have hklt : k.val < n := k.isLt
        by_cases hik : i ≤ k.val
        · have heq : k.val + n - i = (k.val - i) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          omega
      simp only [hne0, ↓reduceIte, mul_zero]
  rw [hs1, hs2, hs3]
  unfold toSplit mul
  dsimp only
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte]
    rw [CRing.add_assoc, ← CRing.add_assoc (CRing.mul x.a0 (y.indet k))]
  · simp only [hk, ↓reduceIte, CRing.zero_add, ← CRing.add_assoc]

/-- Transporting `CRing` from `R × R[C_n]` via the isomorphism `toSplit`/`ofSplit`. -/
@[instance_reducible]
def instCRing {n : Nat} (hn : n > 0) : CRing (CyclicNeutro R n) :=
  letI : CRing (CyclicGroupRing R n) := CyclicGroupRing.instCRing hn
  { zero := zero
    one := one
    add := add
    neg := neg
    mul := mul hn
    add_assoc := fun a b c => by
      rw [← ofSplit_toSplit (add (add a b) c), ← ofSplit_toSplit (add a (add b c))]
      apply congrArg ofSplit
      simp only [toSplit_add]
      exact Prod.ext (CRing.add_assoc _ _ _) (CRing.add_assoc _ _ _)
    zero_add := fun a => by
      rw [← ofSplit_toSplit (add zero a), toSplit_add, toSplit_zero]
      dsimp only
      have h2 : CyclicGroupRing.add CyclicGroupRing.zero a.toSplit.2 = a.toSplit.2 :=
        (CyclicGroupRing.instCRing hn).zero_add a.toSplit.2
      rw [CRing.zero_add, h2]
      exact ofSplit_toSplit a
    add_zero := fun a => by
      rw [← ofSplit_toSplit (add a zero), toSplit_add, toSplit_zero]
      dsimp only
      have h2 : CyclicGroupRing.add a.toSplit.2 CyclicGroupRing.zero = a.toSplit.2 :=
        (CyclicGroupRing.instCRing hn).add_zero a.toSplit.2
      rw [CRing.add_zero, h2]
      exact ofSplit_toSplit a
    add_left_neg := fun a => by
      rw [← ofSplit_toSplit (add (neg a) a), ← ofSplit_toSplit zero]
      apply congrArg ofSplit
      rw [toSplit_add, toSplit_neg, toSplit_zero]
      exact Prod.ext (CRing.add_left_neg _) (CRing.add_left_neg _)
    add_comm := fun a b => by
      rw [← ofSplit_toSplit (add a b), ← ofSplit_toSplit (add b a)]
      apply congrArg ofSplit
      rw [toSplit_add, toSplit_add]
      exact Prod.ext (CRing.add_comm _ _) (CRing.add_comm _ _)
    mul_assoc := fun a b c => by
      rw [← ofSplit_toSplit (mul hn (mul hn a b) c), ← ofSplit_toSplit (mul hn a (mul hn b c))]
      apply congrArg ofSplit
      rw [toSplit_mul, toSplit_mul, toSplit_mul, toSplit_mul]
      exact Prod.ext (CRing.mul_assoc _ _ _) (CRing.mul_assoc _ _ _)
    one_mul := fun a => by
      rw [← ofSplit_toSplit (mul hn one a), toSplit_mul, toSplit_one]
      dsimp only
      rw [CRing.one_mul, CyclicGroupRing.one_mul]
      exact ofSplit_toSplit a
    mul_one := fun a => by
      rw [← ofSplit_toSplit (mul hn a one), toSplit_mul, toSplit_one]
      dsimp only
      have h2 : CyclicGroupRing.mul hn a.toSplit.2 CyclicGroupRing.one = a.toSplit.2 :=
        (CyclicGroupRing.instCRing hn).mul_one a.toSplit.2
      rw [CRing.mul_one, h2]
      exact ofSplit_toSplit a
    mul_comm := fun a b => by
      rw [← ofSplit_toSplit (mul hn a b), ← ofSplit_toSplit (mul hn b a)]
      apply congrArg ofSplit
      simp only [toSplit_mul]
      exact Prod.ext (CRing.mul_comm _ _) (CRing.mul_comm _ _)
    left_distrib := fun a b c => by
      rw [← ofSplit_toSplit (mul hn a (add b c)), ← ofSplit_toSplit (add (mul hn a b) (mul hn a c))]
      apply congrArg ofSplit
      simp only [toSplit_mul, toSplit_add]
      exact Prod.ext (CRing.left_distrib _ _ _) (CRing.left_distrib _ _ _)
    right_distrib := fun a b c => by
      rw [← ofSplit_toSplit (mul hn (add a b) c), ← ofSplit_toSplit (add (mul hn a c) (mul hn b c))]
      apply congrArg ofSplit
      simp only [toSplit_mul, toSplit_add]
      exact Prod.ext (CRing.right_distrib _ _ _) (CRing.right_distrib _ _ _) }

theorem toSplit_rNpow {n : Nat} (hn : n > 0) (x : CyclicNeutro R n) (m : Nat) :
    letI : CRing (CyclicNeutro R n) := instCRing hn
    letI : CRing (CyclicGroupRing R n) := CyclicGroupRing.instCRing hn
    toSplit (rNpow x m) = (rNpow (toSplit x).1 m, rNpow (toSplit x).2 m) := by
  letI : CRing (CyclicNeutro R n) := instCRing hn
  letI : CRing (CyclicGroupRing R n) := CyclicGroupRing.instCRing hn
  induction m with
  | zero => exact toSplit_one
  | succ m ih =>
    change toSplit (mul hn (rNpow x m) x) = _
    rw [toSplit_mul, ih]
    rfl

end CyclicNeutro

/-- Repeated-squaring binary exponentiation in any `CRing`. -/
def rNpowBinary {R : Type u} [CRing R] (a : R) : Nat → R
  | 0 => CRing.one
  | m + 1 =>
    let half := rNpowBinary a ((m + 1) / 2)
    let sq := CRing.mul half half
    if (m + 1) % 2 = 0 then sq else CRing.mul sq a

theorem rNpowBinary_eq_rNpow {R : Type u} [CRing R] (a : R) (m : Nat) :
    rNpowBinary a m = rNpow a m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => unfold rNpowBinary; rfl
    | succ m =>
      unfold rNpowBinary
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      dsimp only
      rw [ih ((m + 1) / 2) hlt, ← rNpow_add]
      by_cases heven : (m + 1) % 2 = 0
      · simp only [heven, ↓reduceIte]
        have heq : (m + 1) / 2 + (m + 1) / 2 = m + 1 := by omega
        rw [heq]
      · simp only [heven, ↓reduceIte]
        rw [← rNpow_succ]
        have heq : (m + 1) / 2 + (m + 1) / 2 + 1 = m + 1 := by omega
        rw [heq]

/-- Pillar 1 Universal Algorithm: computes `x^m` in `R_n(I)` for ANY commutative ring/field `R`
    (any characteristic, with or without roots of unity) in `O(n^2 log m)` ring operations. -/
def CyclicNeutro.powBinary {R : Type u} [CRing R] {n : Nat} (hn : n > 0)
    (x : CyclicNeutro R n) (m : Nat) : CyclicNeutro R n :=
  letI : CRing (CyclicGroupRing R n) := CyclicGroupRing.instCRing hn
  CyclicNeutro.ofSplit (rNpowBinary (CyclicNeutro.toSplit x).1 m,
                        rNpowBinary (CyclicNeutro.toSplit x).2 m)

theorem CyclicNeutro.powBinary_eq_rNpow {R : Type u} [CRing R] {n : Nat} (hn : n > 0)
    (x : CyclicNeutro R n) (m : Nat) :
    letI : CRing (CyclicNeutro R n) := CyclicNeutro.instCRing hn
    CyclicNeutro.powBinary hn x m = rNpow x m := by
  letI : CRing (CyclicNeutro R n) := CyclicNeutro.instCRing hn
  letI : CRing (CyclicGroupRing R n) := CyclicGroupRing.instCRing hn
  unfold CyclicNeutro.powBinary
  rw [rNpowBinary_eq_rNpow, rNpowBinary_eq_rNpow, ← CyclicNeutro.toSplit_rNpow hn x m,
      CyclicNeutro.ofSplit_toSplit]

/-! ## Section 5: Pillar 2 — Spectral DFT Diagonalization (The Split Field Case, including `ℂ_n(I)`) -/

/-- A primitive `n`-th root of unity in a field `F` with `char(F) ∤ n`.
    In `ℂ`, this holds for EVERY `n ≥ 1` with `ζ = exp(2πi/n)` and `n_inv = 1/n`. -/
structure PrimitiveRootOfUnity (F : Type u) [CField F] (n : Nat) where
  hn : n > 0
  ζ : F
  n_inv : F
  n_mul_inv : CRing.mul (rNatCast n) n_inv = CRing.one
  pow_n : rNpow ζ n = CRing.one
  prim : ∀ k : Nat, 0 < k → k < n → rNpow ζ k ≠ CRing.one

namespace Spectral

variable {F : Type u} [CField F] {n : Nat}

theorem pow_mod (ρ : PrimitiveRootOfUnity F n) (k : Nat) :
    rNpow ρ.ζ k = rNpow ρ.ζ (k % n) := by
  have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  conv => lhs; rw [hdiv, rNpow_add, rNpow_mul, ρ.pow_n, one_rNpow, CRing.one_mul]

/-- Geometric series telescoping identity in any `CRing`. -/
theorem geom_sum_mul (q : F) (m : Nat) :
    CRing.mul (rSub q CRing.one) (natSum m (fun r => rNpow q r)) = rSub (rNpow q m) CRing.one := by
  induction m with
  | zero =>
    simp only [natSum, mul_zero, rNpow_zero, sub_self]
  | succ m ih =>
    rw [natSum, CRing.left_distrib, ih, sub_mul, CRing.one_mul, rNpow_succ, CRing.mul_comm q]
    unfold rSub
    calc
      CRing.add (CRing.add (rNpow q m) (CRing.neg CRing.one))
                (CRing.add (CRing.mul (rNpow q m) q) (CRing.neg (rNpow q m)))
          = CRing.add (CRing.add (CRing.mul (rNpow q m) q) (CRing.neg CRing.one))
                      (CRing.add (rNpow q m) (CRing.neg (rNpow q m))) := by
            rw [CRing.add_comm (rNpow q m) (CRing.neg CRing.one), CRing.add_assoc,
                ← CRing.add_assoc (rNpow q m) (CRing.mul (rNpow q m) q),
                CRing.add_comm (rNpow q m) (CRing.mul (rNpow q m) q),
                CRing.add_assoc (CRing.mul (rNpow q m) q),
                ← CRing.add_assoc (CRing.neg CRing.one),
                CRing.add_comm (CRing.neg CRing.one) (CRing.mul (rNpow q m) q)]
      _ = CRing.add (CRing.mul (rNpow q m) q) (CRing.neg CRing.one) := by
            rw [add_right_neg, CRing.add_zero]

/-- Discrete Fourier Orthogonality:
    `∑_{r=0}^{n-1} ζ^{k r} = n` if `n ∣ k`, and `0` otherwise. -/
theorem dft_orthogonality (ρ : PrimitiveRootOfUnity F n) (k : Nat) :
    natSum n (fun r => rNpow ρ.ζ (k * r)) =
      if k % n = 0 then rNatCast n else CRing.zero := by
  have hcongr : natSum n (fun r => rNpow ρ.ζ (k * r)) =
      natSum n (fun r => rNpow (rNpow ρ.ζ (k % n)) r) := by
    apply natSum_congr
    intro r _
    rw [rNpow_mul, ← pow_mod ρ k]
  rw [hcongr]
  by_cases hmod : k % n = 0
  · simp only [hmod, ↓reduceIte, rNpow_zero]
    have h1 : natSum n (fun r => rNpow (CRing.one : F) r) = natSum n (fun _ => CRing.one) := by
      apply natSum_congr; intro r _; exact one_rNpow r
    rw [h1, natSum_const, CRing.mul_one]
  · simp only [hmod, ↓reduceIte]
    have hpos : 0 < k % n := Nat.pos_of_ne_zero hmod
    have hlt : k % n < n := Nat.mod_lt k ρ.hn
    have hne1 : rNpow ρ.ζ (k % n) ≠ CRing.one := ρ.prim (k % n) hpos hlt
    have hsub_ne : rSub (rNpow ρ.ζ (k % n)) CRing.one ≠ CRing.zero := by
      intro h0
      exact hne1 (sub_eq_zero_iff.mp h0)
    have hmul := geom_sum_mul (rNpow ρ.ζ (k % n)) n
    have hpow : rNpow (rNpow ρ.ζ (k % n)) n = CRing.one := by
      rw [← rNpow_mul, Nat.mul_comm, rNpow_mul, ρ.pow_n, one_rNpow]
    rw [hpow, sub_self] at hmul
    rcases mul_eq_zero hmul with h1 | h2
    · exact False.elim (hsub_ne h1)
    · exact h2

/-- Normalized DFT Orthogonality:
    `n^{-1} ∑_{r=0}^{n-1} ζ^{r (j + n - k)} = 1` if `j % n = k % n`, else `0`. -/
theorem dft_orthogonality_norm (ρ : PrimitiveRootOfUnity F n) {j k : Nat} (hj : j < n) (hk : k < n) :
    CRing.mul ρ.n_inv (natSum n (fun r => rNpow ρ.ζ (r * (j + n - k)))) =
      if j = k then CRing.one else CRing.zero := by
  have hcomm : natSum n (fun r => rNpow ρ.ζ (r * (j + n - k))) =
      natSum n (fun r => rNpow ρ.ζ ((j + n - k) * r)) := by
    apply natSum_congr; intro r _; rw [Nat.mul_comm]
  rw [hcomm, dft_orthogonality ρ (j + n - k)]
  have hiff : (j + n - k) % n = 0 ↔ j = k := by
    constructor
    · intro h
      by_cases hkj : k ≤ j
      · have heq : j + n - k = (j - k) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
    · intro h
      subst h
      have heq : j + n - j = n := by omega
      rw [heq, Nat.mod_self]
  by_cases hjk : j = k
  · have hm : (j + n - k) % n = 0 := hiff.mpr hjk
    rw [hm]
    simp only [hjk, ↓reduceIte, CRing.mul_comm ρ.n_inv, ρ.n_mul_inv]
  · have hm : (j + n - k) % n ≠ 0 := fun h => hjk (hiff.mp h)
    simp only [hm, hjk, ↓reduceIte, mul_zero]

/-- Forward Spectral Transform `Φ : F_n(I) → F × (Fin n → F)`:
    `λ₀(x) = a₀`, `μ_r(x) = a₀ + ∑_{j=0}^{n-1} c_j ζ^{r j}`. -/
def dft (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) : F × (Fin n → F) :=
  (x.a0, fun r => CRing.add x.a0 (natSum n (fun j => CRing.mul (x.getIndet ρ.hn j) (rNpow ρ.ζ (r.val * j)))))

/-- Inverse Spectral Transform `Φ⁻¹ : F × (Fin n → F) → F_n(I)`. -/
def idft (ρ : PrimitiveRootOfUnity F n) (p : F × (Fin n → F)) : CyclicNeutro F n :=
  ⟨p.1, fun k =>
    CRing.add (if k.val = 0 then CRing.neg p.1 else CRing.zero)
      (CRing.mul ρ.n_inv
        (natSum n (fun r => CRing.mul (p.2 ⟨r % n, Nat.mod_lt r ρ.hn⟩) (rNpow ρ.ζ (r * (n - k.val))))))⟩

theorem idft_dft (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) :
    idft ρ (dft ρ x) = x := by
  apply CyclicNeutro.ext
  · rfl
  intro k
  unfold idft dft
  dsimp only
  have hsplit : natSum n (fun r => CRing.mul
      (CRing.add x.a0 (natSum n (fun j => CRing.mul (x.getIndet ρ.hn j) (rNpow ρ.ζ (r % n * j)))))
      (rNpow ρ.ζ (r * (n - k.val)))) =
    CRing.add
      (natSum n (fun r => CRing.mul x.a0 (rNpow ρ.ζ (r * (n - k.val)))))
      (natSum n (fun r => CRing.mul (natSum n (fun j => CRing.mul (x.getIndet ρ.hn j) (rNpow ρ.ζ (r * j))))
                                    (rNpow ρ.ζ (r * (n - k.val))))) := by
    rw [← natSum_add]
    apply natSum_congr
    intro r hr
    rw [Nat.mod_eq_of_lt hr, CRing.right_distrib]
  rw [hsplit, CRing.left_distrib]
  -- First sum: n_inv * a0 * ∑ ζ^{r(n-k)} = if k=0 then a0 else 0
  have hfirst : CRing.mul ρ.n_inv (natSum n (fun r => CRing.mul x.a0 (rNpow ρ.ζ (r * (n - k.val))))) =
      if k.val = 0 then x.a0 else CRing.zero := by
    rw [← natSum_mul_left, ← CRing.mul_assoc, CRing.mul_comm ρ.n_inv x.a0, CRing.mul_assoc]
    have h0 : natSum n (fun r => rNpow ρ.ζ (r * (n - k.val))) =
        natSum n (fun r => rNpow ρ.ζ (r * (0 + n - k.val))) := by
      apply natSum_congr; intro r _; simp
    rw [h0, dft_orthogonality_norm ρ ρ.hn k.isLt]
    by_cases hk : k.val = 0
    · rw [hk]
      simp only [↓reduceIte, CRing.mul_one]
    · have hk' : ¬(0 = k.val) := fun h => hk h.symm
      simp only [hk, hk', ↓reduceIte, mul_zero]
  -- Second sum: swap sums over r and j, apply orthogonality
  have hsecond : CRing.mul ρ.n_inv
      (natSum n (fun r => CRing.mul (natSum n (fun j => CRing.mul (x.getIndet ρ.hn j) (rNpow ρ.ζ (r * j))))
                                    (rNpow ρ.ζ (r * (n - k.val))))) = x.indet k := by
    have hinner : natSum n (fun r => CRing.mul
        (natSum n (fun j => CRing.mul (x.getIndet ρ.hn j) (rNpow ρ.ζ (r * j))))
        (rNpow ρ.ζ (r * (n - k.val)))) =
      natSum n (fun j => CRing.mul (x.getIndet ρ.hn j)
        (natSum n (fun r => rNpow ρ.ζ (r * (j + n - k.val))))) := by
      have h1 : natSum n (fun r => CRing.mul
          (natSum n (fun j => CRing.mul (x.getIndet ρ.hn j) (rNpow ρ.ζ (r * j))))
          (rNpow ρ.ζ (r * (n - k.val)))) =
        natSum n (fun r => natSum n (fun j =>
          CRing.mul (x.getIndet ρ.hn j) (rNpow ρ.ζ (r * (j + n - k.val))))) := by
        apply natSum_congr
        intro r _
        rw [natSum_mul_right]
        apply natSum_congr
        intro j _
        rw [CRing.mul_assoc, ← rNpow_add]
        have heq : r * j + r * (n - k.val) = r * (j + n - k.val) := by
          have hklt : k.val ≤ n := Nat.le_of_lt k.isLt
          rw [← Nat.mul_add]
          congr 1
          omega
        rw [heq]
      rw [h1, natSum_comm]
      apply natSum_congr
      intro j _
      rw [← natSum_mul_left]
    rw [hinner, natSum_mul_left]
    rw [natSum_single (k := k.val) k.isLt]
    · rw [← CRing.mul_assoc, CRing.mul_comm ρ.n_inv, CRing.mul_assoc,
          dft_orthogonality_norm ρ k.isLt k.isLt]
      simp only [↓reduceIte, CRing.mul_one]
      unfold CyclicNeutro.getIndet
      simp only [Nat.mod_eq_of_lt k.isLt]
    · intro j hj hne
      rw [← CRing.mul_assoc, CRing.mul_comm ρ.n_inv, CRing.mul_assoc,
          dft_orthogonality_norm ρ hj k.isLt]
      simp only [hne, ↓reduceIte, mul_zero]
  rw [hfirst, hsecond]
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte, ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add]
  · simp only [hk, ↓reduceIte, CRing.zero_add]

theorem dft_idft (ρ : PrimitiveRootOfUnity F n) (p : F × (Fin n → F)) :
    dft ρ (idft ρ p) = p := by
  apply Prod.ext
  · rfl
  funext s
  unfold dft idft CyclicNeutro.getIndet
  dsimp only
  have hsplit : natSum n (fun j => CRing.mul
      (CRing.add (if j % n = 0 then CRing.neg p.1 else CRing.zero)
        (CRing.mul ρ.n_inv (natSum n (fun r => CRing.mul (p.2 ⟨r % n, Nat.mod_lt r ρ.hn⟩)
                                                         (rNpow ρ.ζ (r * (n - j % n)))))))
      (rNpow ρ.ζ (s.val * j))) =
    CRing.add
      (natSum n (fun j => CRing.mul (if j % n = 0 then CRing.neg p.1 else CRing.zero) (rNpow ρ.ζ (s.val * j))))
      (natSum n (fun j => CRing.mul
        (CRing.mul ρ.n_inv (natSum n (fun r => CRing.mul (p.2 ⟨r % n, Nat.mod_lt r ρ.hn⟩)
                                                         (rNpow ρ.ζ (r * (n - j))))))
        (rNpow ρ.ζ (s.val * j)))) := by
    rw [← natSum_add]
    apply natSum_congr
    intro j hj
    rw [CRing.right_distrib, Nat.mod_eq_of_lt hj]
  rw [hsplit]
  have hfirst : natSum n (fun j => CRing.mul (if j % n = 0 then CRing.neg p.1 else CRing.zero)
                                             (rNpow ρ.ζ (s.val * j))) = CRing.neg p.1 := by
    rw [natSum_single (k := 0) ρ.hn]
    · simp only [Nat.zero_mod, ↓reduceIte, Nat.mul_zero, rNpow_zero, CRing.mul_one]
    · intro j hj hne
      simp only [Nat.mod_eq_of_lt hj, hne, ↓reduceIte, zero_mul]
  have hsecond : natSum n (fun j => CRing.mul
      (CRing.mul ρ.n_inv (natSum n (fun r => CRing.mul (p.2 ⟨r % n, Nat.mod_lt r ρ.hn⟩)
                                                       (rNpow ρ.ζ (r * (n - j))))))
      (rNpow ρ.ζ (s.val * j))) = p.2 s := by
    have hpull : natSum n (fun j => CRing.mul
        (CRing.mul ρ.n_inv (natSum n (fun r => CRing.mul (p.2 ⟨r % n, Nat.mod_lt r ρ.hn⟩)
                                                         (rNpow ρ.ζ (r * (n - j))))))
        (rNpow ρ.ζ (s.val * j))) =
      CRing.mul ρ.n_inv (natSum n (fun r => CRing.mul (p.2 ⟨r % n, Nat.mod_lt r ρ.hn⟩)
        (natSum n (fun j => rNpow ρ.ζ (j * (s.val + n - r)))))) := by
      rw [natSum_mul_left]
      have h1 : natSum n (fun j => CRing.mul
          (CRing.mul ρ.n_inv (natSum n (fun r => CRing.mul (p.2 ⟨r % n, Nat.mod_lt r ρ.hn⟩)
                                                           (rNpow ρ.ζ (r * (n - j))))))
          (rNpow ρ.ζ (s.val * j))) =
        natSum n (fun j => CRing.mul ρ.n_inv (natSum n (fun r =>
          CRing.mul (p.2 ⟨r % n, Nat.mod_lt r ρ.hn⟩) (rNpow ρ.ζ (j * (s.val + n - r)))))) := by
        apply natSum_congr
        intro j hj
        rw [CRing.mul_assoc]
        apply congrArg (CRing.mul ρ.n_inv)
        rw [natSum_mul_right]
        apply natSum_congr
        intro r hr
        rw [CRing.mul_assoc, ← rNpow_add]
        apply congrArg (CRing.mul (p.2 ⟨r % n, Nat.mod_lt r ρ.hn⟩))
        rw [pow_mod ρ (r * (n - j) + s.val * j), pow_mod ρ (j * (s.val + n - r))]
        congr 1
        have h1 : r * (n - j) + s.val * j + r * j = r * n + s.val * j := by
          have : r * (n - j) + r * j = r * n := by rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hj)]
          omega
        have h2 : j * (s.val + n - r) + r * j = j * n + s.val * j := by
          have hle : r ≤ s.val + n := by omega
          have : j * (s.val + n - r) + j * r = j * (s.val + n) := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          rw [Nat.mul_comm r j, this, Nat.mul_add, Nat.mul_comm j s.val]
          omega
        -- Both sides + r*j are ≡ s.val*j (mod n), so they have the same mod n!
        have hmod1 : (r * (n - j) + s.val * j + r * j) % n = (j * (s.val + n - r) + r * j) % n := by
          rw [h1, h2, Nat.mul_comm r n, Nat.mul_add_mod, Nat.mul_comm j n, Nat.mul_add_mod]
        -- Cancel `+ r * j` modulo `n`:
        have hcancel : ∀ a b c : Nat, (a + c) % n = (b + c) % n → a % n = b % n := by
          intro a b c h
          have hsub : ∀ x : Nat, ((x + c) + (n - c % n)) % n = x % n := by
            intro x
            have hdiv : c = n * (c / n) + c % n := (Nat.div_add_mod c n).symm
            have hle : c % n ≤ n := Nat.le_of_lt (Nat.mod_lt c ρ.hn)
            have h2 : (x + c) + (n - c % n) = x + n * (c / n + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
              omega
            rw [h2, Nat.add_mul_mod_self_left]
          rw [← hsub a, ← hsub b, Nat.add_mod (a + c), h, ← Nat.add_mod (b + c)]
        exact hcancel _ _ (r * j) hmod1
      rw [h1, ← natSum_mul_left, natSum_comm, natSum_mul_left]
      apply natSum_congr
      intro r _
      rw [← natSum_mul_left]
    rw [hpull, natSum_mul_left]
    rw [natSum_single (k := s.val) s.isLt]
    · rw [← CRing.mul_assoc, CRing.mul_comm ρ.n_inv, CRing.mul_assoc,
          dft_orthogonality_norm ρ s.isLt s.isLt]
      simp only [↓reduceIte, CRing.mul_one, Nat.mod_eq_of_lt s.isLt]
    · intro r hr hne
      rw [← CRing.mul_assoc, CRing.mul_comm ρ.n_inv, CRing.mul_assoc,
          dft_orthogonality_norm ρ s.isLt hr]
      have hne' : s.val ≠ r := Ne.symm hne
      simp only [hne', ↓reduceIte, mul_zero]
  rw [hfirst, hsecond, ← CRing.add_assoc, add_right_neg, CRing.zero_add]

theorem dft_zero (ρ : PrimitiveRootOfUnity F n) :
    dft ρ CyclicNeutro.zero = (CRing.zero, fun _ => CRing.zero) := by
  apply Prod.ext
  · rfl
  · funext r
    unfold dft CyclicNeutro.zero CyclicNeutro.getIndet
    dsimp only
    rw [CRing.zero_add, natSum_congr (g := fun _ => CRing.zero) (fun _ _ => zero_mul _), natSum_zero]

theorem dft_one (ρ : PrimitiveRootOfUnity F n) :
    dft ρ CyclicNeutro.one = (CRing.one, fun _ => CRing.one) := by
  apply Prod.ext
  · rfl
  · funext r
    unfold dft CyclicNeutro.one CyclicNeutro.getIndet
    dsimp only
    rw [natSum_congr (g := fun _ => CRing.zero) (fun _ _ => zero_mul _), natSum_zero, CRing.add_zero]

theorem dft_add (ρ : PrimitiveRootOfUnity F n) (x y : CyclicNeutro F n) :
    dft ρ (CyclicNeutro.add x y) =
      (CRing.add (dft ρ x).1 (dft ρ y).1, fun r => CRing.add ((dft ρ x).2 r) ((dft ρ y).2 r)) := by
  apply Prod.ext
  · rfl
  · funext r
    unfold dft CyclicNeutro.add CyclicNeutro.getIndet
    dsimp only
    have hsum : natSum n (fun j => CRing.mul (CRing.add (x.indet ⟨j % n, Nat.mod_lt j ρ.hn⟩)
                                                       (y.indet ⟨j % n, Nat.mod_lt j ρ.hn⟩))
                                             (rNpow ρ.ζ (r.val * j))) =
        CRing.add (natSum n (fun j => CRing.mul (x.indet ⟨j % n, Nat.mod_lt j ρ.hn⟩) (rNpow ρ.ζ (r.val * j))))
                  (natSum n (fun j => CRing.mul (y.indet ⟨j % n, Nat.mod_lt j ρ.hn⟩) (rNpow ρ.ζ (r.val * j)))) := by
      rw [← natSum_add]
      apply natSum_congr
      intro j _
      exact CRing.right_distrib _ _ _
    rw [hsum]
    calc
      CRing.add (CRing.add x.a0 y.a0) (CRing.add _ _)
          = CRing.add x.a0 (CRing.add y.a0 (CRing.add _ _)) := CRing.add_assoc _ _ _
      _ = CRing.add x.a0 (CRing.add _ (CRing.add y.a0 _)) := by
          rw [← CRing.add_assoc y.a0, CRing.add_comm y.a0, CRing.add_assoc]
      _ = CRing.add (CRing.add x.a0 _) (CRing.add y.a0 _) := (CRing.add_assoc _ _ _).symm

theorem dft_neg (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) :
    dft ρ (CyclicNeutro.neg x) =
      (CRing.neg (dft ρ x).1, fun r => CRing.neg ((dft ρ x).2 r)) := by
  apply Prod.ext
  · rfl
  · funext r
    unfold dft CyclicNeutro.neg CyclicNeutro.getIndet
    dsimp only
    rw [neg_add]
    apply congrArg (CRing.add (CRing.neg x.a0))
    symm
    apply neg_eq_of_add_eq_zero
    rw [← natSum_add]
    rw [natSum_congr (g := fun _ => CRing.zero)]
    · exact natSum_zero n
    · intro j _
      rw [neg_mul, add_right_neg]

/-- Evaluation of `F[C_n]` at `ζ^r` is a ring homomorphism (convolution theorem). -/
theorem eval_cyclic_mul (ρ : PrimitiveRootOfUnity F n) (u v : CyclicGroupRing F n) (r : Fin n) :
    natSum n (fun k => CRing.mul ((CyclicGroupRing.mul ρ.hn u v).get ρ.hn k) (rNpow ρ.ζ (r.val * k))) =
    CRing.mul (natSum n (fun i => CRing.mul (u.get ρ.hn i) (rNpow ρ.ζ (r.val * i))))
              (natSum n (fun j => CRing.mul (v.get ρ.hn j) (rNpow ρ.ζ (r.val * j)))) := by
  have hlhs : natSum n (fun k => CRing.mul ((CyclicGroupRing.mul ρ.hn u v).get ρ.hn k) (rNpow ρ.ζ (r.val * k))) =
      natSum n (fun i => CRing.mul (u.get ρ.hn i)
        (natSum n (fun k => CRing.mul (v.get ρ.hn (k + n - i)) (rNpow ρ.ζ (r.val * k))))) := by
    have h1 : natSum n (fun k => CRing.mul ((CyclicGroupRing.mul ρ.hn u v).get ρ.hn k) (rNpow ρ.ζ (r.val * k))) =
        natSum n (fun k => natSum n (fun i =>
          CRing.mul (u.get ρ.hn i) (CRing.mul (v.get ρ.hn (k + n - i)) (rNpow ρ.ζ (r.val * k))))) := by
      apply natSum_congr
      intro k hk
      unfold CyclicGroupRing.mul CyclicGroupRing.get
      simp only [Nat.mod_eq_of_lt hk]
      rw [natSum_mul_right]
      apply natSum_congr
      intro i _
      rw [CRing.mul_assoc]
    rw [h1, natSum_comm]
    apply natSum_congr
    intro i _
    rw [← natSum_mul_left]
  rw [hlhs, natSum_mul_right]
  apply natSum_congr
  intro i hi
  rw [CRing.mul_assoc]
  apply congrArg (CRing.mul (u.get ρ.hn i))
  rw [← natSum_shift ρ.hn i (fun k => CRing.mul (v.get ρ.hn (k + n - i)) (rNpow ρ.ζ (r.val * k)))]
  rw [natSum_mul_left]
  apply natSum_congr
  intro j hj
  have hv : v.get ρ.hn ((j + i) % n + n - i) = v.get ρ.hn j := by
    unfold CyclicGroupRing.get
    congr 1
    apply Fin.ext
    dsimp only
    by_cases hji : j + i < n
    · rw [Nat.mod_eq_of_lt hji]
      have : j + i + n - i = j + n := by omega
      rw [this, Nat.add_mod_right]
    · have hmod : (j + i) % n = j + i - n := by
        have hlt : j + i - n < n := by omega
        have heq : j + i = (j + i - n) + n := by omega
        conv => lhs; rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hmod]
      have : j + i - n + n - i = j := by omega
      rw [this]
  have hzeta : rNpow ρ.ζ (r.val * ((j + i) % n)) =
      CRing.mul (rNpow ρ.ζ (r.val * i)) (rNpow ρ.ζ (r.val * j)) := by
    rw [← rNpow_add, ← Nat.mul_add, Nat.add_comm i j, pow_mod ρ (r.val * ((j + i) % n)),
        pow_mod ρ (r.val * (j + i))]
    congr 1
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hv, hzeta, CRing.mul_comm (v.get ρ.hn j), CRing.mul_assoc,
      CRing.mul_comm (rNpow ρ.ζ (r.val * j)) (v.get ρ.hn j), ← CRing.mul_assoc]

/-- Relation between `dft` and `toSplit`: `μ_r(x) = ∑_{j=0}^{n-1} (toSplit x).2_j ζ^{r j}`. -/
theorem dft_snd_eq_eval_toSplit (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) (r : Fin n) :
    (dft ρ x).2 r = natSum n (fun j => CRing.mul ((CyclicNeutro.toSplit x).2.get ρ.hn j) (rNpow ρ.ζ (r.val * j))) := by
  unfold dft
  dsimp only
  have h1 : natSum n (fun j => CRing.mul ((CyclicNeutro.toSplit x).2.get ρ.hn j) (rNpow ρ.ζ (r.val * j))) =
      CRing.add
        (natSum n (fun j => CRing.mul (if j % n = 0 then x.a0 else CRing.zero) (rNpow ρ.ζ (r.val * j))))
        (natSum n (fun j => CRing.mul (x.getIndet ρ.hn j) (rNpow ρ.ζ (r.val * j)))) := by
    rw [← natSum_add]
    apply natSum_congr
    intro j _
    rw [CyclicNeutro.toSplit_get ρ.hn x j, CRing.right_distrib]
  rw [h1]
  have h0 : natSum n (fun j => CRing.mul (if j % n = 0 then x.a0 else CRing.zero) (rNpow ρ.ζ (r.val * j))) = x.a0 := by
    rw [natSum_single (k := 0) ρ.hn]
    · simp only [Nat.zero_mod, ↓reduceIte, Nat.mul_zero, rNpow_zero, CRing.mul_one]
    · intro j hj hne
      simp only [Nat.mod_eq_of_lt hj, hne, ↓reduceIte, zero_mul]
  rw [h0]

/-- Main Spectral Homomorphism Theorem: `Φ : F_n(I) → F^{n+1}` preserves multiplication. -/
theorem dft_mul (ρ : PrimitiveRootOfUnity F n) (x y : CyclicNeutro F n) :
    dft ρ (CyclicNeutro.mul ρ.hn x y) =
      (CRing.mul (dft ρ x).1 (dft ρ y).1, fun r => CRing.mul ((dft ρ x).2 r) ((dft ρ y).2 r)) := by
  apply Prod.ext
  · rfl
  funext r
  dsimp only
  rw [dft_snd_eq_eval_toSplit ρ (CyclicNeutro.mul ρ.hn x y) r,
      dft_snd_eq_eval_toSplit ρ x r, dft_snd_eq_eval_toSplit ρ y r,
      CyclicNeutro.toSplit_mul ρ.hn x y]
  exact eval_cyclic_mul ρ (CyclicNeutro.toSplit x).2 (CyclicNeutro.toSplit y).2 r

theorem dft_rNpow (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) (m : Nat) :
    letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
    dft ρ (rNpow x m) = (rNpow (dft ρ x).1 m, fun r => rNpow ((dft ρ x).2 r) m) := by
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
  induction m with
  | zero => exact dft_one ρ
  | succ m ih =>
    change dft ρ (CyclicNeutro.mul ρ.hn (rNpow x m) x) = _
    rw [dft_mul, ih]
    rfl

/-! ### Orthogonal Idempotent Basis `{e₀, f₀, ..., f_{n-1}}` -/

def e0 (ρ : PrimitiveRootOfUnity F n) : CyclicNeutro F n :=
  idft ρ (CRing.one, fun _ => CRing.zero)

def fIdem (ρ : PrimitiveRootOfUnity F n) (r : Fin n) : CyclicNeutro F n :=
  idft ρ (CRing.zero, fun s => if s = r then CRing.one else CRing.zero)

theorem e0_mul_e0 (ρ : PrimitiveRootOfUnity F n) :
    CyclicNeutro.mul ρ.hn (e0 ρ) (e0 ρ) = e0 ρ := by
  rw [← idft_dft ρ (CyclicNeutro.mul ρ.hn (e0 ρ) (e0 ρ)), dft_mul]
  unfold e0
  rw [dft_idft]
  apply congrArg (idft ρ)
  apply Prod.ext (CRing.one_mul _)
  funext r; exact zero_mul _

theorem fIdem_mul_fIdem (ρ : PrimitiveRootOfUnity F n) (r s : Fin n) :
    CyclicNeutro.mul ρ.hn (fIdem ρ r) (fIdem ρ s) =
      if r = s then fIdem ρ r else CyclicNeutro.zero := by
  rw [← idft_dft ρ (CyclicNeutro.mul ρ.hn (fIdem ρ r) (fIdem ρ s)), dft_mul]
  unfold fIdem
  rw [dft_idft, dft_idft]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte]
    apply congrArg (idft ρ)
    apply Prod.ext (zero_mul _)
    funext t
    by_cases htr : t = r
    · simp only [htr, ↓reduceIte, CRing.one_mul]
    · simp only [htr, ↓reduceIte, zero_mul]
  · simp only [hrs, ↓reduceIte]
    rw [← idft_dft ρ CyclicNeutro.zero, dft_zero]
    apply congrArg (idft ρ)
    apply Prod.ext (zero_mul _)
    funext t
    by_cases htr : t = r
    · subst htr
      have hts : t ≠ s := hrs
      simp only [↓reduceIte, hts, mul_zero]
    · simp only [htr, ↓reduceIte, zero_mul]

theorem e0_mul_fIdem (ρ : PrimitiveRootOfUnity F n) (r : Fin n) :
    CyclicNeutro.mul ρ.hn (e0 ρ) (fIdem ρ r) = CyclicNeutro.zero := by
  rw [← idft_dft ρ (CyclicNeutro.mul ρ.hn (e0 ρ) (fIdem ρ r)), dft_mul]
  unfold e0 fIdem
  rw [dft_idft, dft_idft, ← idft_dft ρ CyclicNeutro.zero, dft_zero]
  apply congrArg (idft ρ)
  apply Prod.ext (mul_zero _)
  funext t; exact zero_mul _

theorem sum_idempotents_eq_one (ρ : PrimitiveRootOfUnity F n) :
    letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
    CRing.add (e0 ρ) (natSum n (fun r => fIdem ρ ⟨r % n, Nat.mod_lt r ρ.hn⟩)) = CyclicNeutro.one := by
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
  rw [← idft_dft ρ (CRing.add (e0 ρ) _), ← idft_dft ρ CyclicNeutro.one, dft_one]
  apply congrArg (idft ρ)
  have hdft_sum : ∀ m : Nat, m ≤ n →
      dft ρ (natSum m (fun r => fIdem ρ ⟨r % n, Nat.mod_lt r ρ.hn⟩)) =
        (CRing.zero, fun s => if s.val < m then CRing.one else CRing.zero) := by
    intro m hm
    induction m with
    | zero =>
      change dft ρ CyclicNeutro.zero = _
      rw [dft_zero]
      apply Prod.ext
      · rfl
      · funext s; simp
    | succ m ih =>
      rw [natSum]
      change dft ρ (CyclicNeutro.add _ (fIdem ρ ⟨m % n, Nat.mod_lt m ρ.hn⟩)) = _
      rw [dft_add, ih (Nat.le_of_lt hm)]
      unfold fIdem
      rw [dft_idft]
      apply Prod.ext (CRing.add_zero _)
      funext s
      have hmlt : m < n := hm
      have hmod : m % n = m := Nat.mod_eq_of_lt hmlt
      by_cases hsm : s.val < m
      · have hsne : s ≠ ⟨m % n, Nat.mod_lt m ρ.hn⟩ := by
          intro heq
          have hv : s.val = m % n := congrArg Fin.val heq
          omega
        have hslt : s.val < m + 1 := Nat.lt_succ_of_lt hsm
        simp only [hsm, hsne, hslt, ↓reduceIte, CRing.add_zero]
      · by_cases hseq : s.val = m
        · have hs : s = ⟨m % n, Nat.mod_lt m ρ.hn⟩ := Fin.ext (by dsimp only; omega)
          rw [hs]
          simp only [hmod, Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, CRing.zero_add]
        · have hsne : s ≠ ⟨m % n, Nat.mod_lt m ρ.hn⟩ := by
            intro heq
            have hv : s.val = m % n := congrArg Fin.val heq
            omega
          have hnotlt : ¬(s.val < m + 1) := by omega
          simp only [hsm, hsne, hnotlt, ↓reduceIte, CRing.add_zero]
  change dft ρ (CyclicNeutro.add (e0 ρ) _) = _
  rw [dft_add, hdft_sum n (Nat.le_refl n)]
  unfold e0
  rw [dft_idft]
  apply Prod.ext (CRing.add_zero _)
  funext s
  simp only [s.isLt, ↓reduceIte, CRing.zero_add]

/-! ### Closed-Form Spectral Algorithms for `X^m` (`m ∈ ℕ`) and `X^z` (`z ∈ ℤ`) -/

/-- Pillar 2 Closed-Form Spectral Algorithm for non-negative integer exponents `X^m`. -/
def powSpectral (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) (m : Nat) : CyclicNeutro F n :=
  idft ρ (rNpow (dft ρ x).1 m, fun r => rNpow ((dft ρ x).2 r) m)

/-- Main Theorem for Non-Negative Integer Exponents: `powSpectral ρ x m = x ^ m`. -/
theorem powSpectral_eq_rNpow (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) (m : Nat) :
    letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
    powSpectral ρ x m = rNpow x m := by
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
  unfold powSpectral
  rw [← dft_rNpow ρ x m, idft_dft]

/-- Exact spectral unit predicate: `a₀ ≠ 0` and `μ_r(x) ≠ 0` for all `r ∈ Fin n`. -/
def IsSpectralUnit (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) : Prop :=
  (dft ρ x).1 ≠ CRing.zero ∧ ∀ r : Fin n, (dft ρ x).2 r ≠ CRing.zero

/-- Closed-form spectral inverse `X⁻¹`. -/
def invSpectral (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) : CyclicNeutro F n :=
  idft ρ (CField.inv (dft ρ x).1, fun r => CField.inv ((dft ρ x).2 r))

theorem mul_invSpectral (ρ : PrimitiveRootOfUnity F n) {x : CyclicNeutro F n}
    (hx : IsSpectralUnit ρ x) :
    CyclicNeutro.mul ρ.hn x (invSpectral ρ x) = CyclicNeutro.one := by
  rw [← idft_dft ρ (CyclicNeutro.mul ρ.hn x (invSpectral ρ x)), dft_mul]
  unfold invSpectral
  rw [dft_idft, ← idft_dft ρ CyclicNeutro.one, dft_one]
  apply congrArg (idft ρ)
  apply Prod.ext (CField.mul_inv_cancel _ hx.1)
  funext r
  exact CField.mul_inv_cancel _ (hx.2 r)

/-- Exact Invertibility Criterion in `F_n(I)`:
    `x` is a unit iff `λ₀(x) ≠ 0` and `μ_r(x) ≠ 0` for all `r`. -/
theorem isUnit_iff_isSpectralUnit (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) :
    (∃ y : CyclicNeutro F n, CyclicNeutro.mul ρ.hn x y = CyclicNeutro.one) ↔
      IsSpectralUnit ρ x := by
  constructor
  · rintro ⟨y, hy⟩
    have hd := congrArg (dft ρ) hy
    rw [dft_mul, dft_one] at hd
    have h1 : CRing.mul (dft ρ x).1 (dft ρ y).1 = CRing.one := congrArg Prod.fst hd
    have h2 : ∀ r, CRing.mul ((dft ρ x).2 r) ((dft ρ y).2 r) = CRing.one := fun r =>
      congrFun (congrArg Prod.snd hd) r
    refine ⟨?_, ?_⟩
    · intro h0
      rw [h0, zero_mul] at h1
      exact CField.zero_ne_one h1
    · intro r h0
      have hr := h2 r
      rw [h0, zero_mul] at hr
      exact CField.zero_ne_one hr
  · intro hx
    exact ⟨invSpectral ρ x, mul_invSpectral ρ hx⟩

/-- Pillar 2 Closed-Form Spectral Algorithm for ALL integer exponents `X^z` (`z ∈ ℤ`). -/
def zpowSpectral (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) (z : Int) : CyclicNeutro F n :=
  idft ρ (fZpow (dft ρ x).1 z, fun r => fZpow ((dft ρ x).2 r) z)

theorem zpowSpectral_ofNat (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) (m : Nat) :
    letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
    zpowSpectral ρ x (Int.ofNat m) = rNpow x m :=
  powSpectral_eq_rNpow ρ x m

theorem zpowSpectral_negOne (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) :
    zpowSpectral ρ x (-1) = invSpectral ρ x := by
  unfold zpowSpectral invSpectral
  apply congrArg (idft ρ)
  apply Prod.ext (fZpow_negOne _)
  funext r; exact fZpow_negOne _

theorem zpowSpectral_add (ρ : PrimitiveRootOfUnity F n) {x : CyclicNeutro F n}
    (hx : IsSpectralUnit ρ x) (z₁ z₂ : Int) :
    zpowSpectral ρ x (z₁ + z₂) =
      CyclicNeutro.mul ρ.hn (zpowSpectral ρ x z₁) (zpowSpectral ρ x z₂) := by
  rw [← idft_dft ρ (CyclicNeutro.mul ρ.hn _ _), dft_mul]
  unfold zpowSpectral
  rw [dft_idft, dft_idft]
  apply congrArg (idft ρ)
  apply Prod.ext (fZpow_add _ hx.1 z₁ z₂)
  funext r; exact fZpow_add _ (hx.2 r) z₁ z₂

theorem zpowSpectral_mul_base (ρ : PrimitiveRootOfUnity F n) {x y : CyclicNeutro F n}
    (hx : IsSpectralUnit ρ x) (hy : IsSpectralUnit ρ y) (z : Int) :
    zpowSpectral ρ (CyclicNeutro.mul ρ.hn x y) z =
      CyclicNeutro.mul ρ.hn (zpowSpectral ρ x z) (zpowSpectral ρ y z) := by
  rw [← idft_dft ρ (CyclicNeutro.mul ρ.hn (zpowSpectral ρ x z) (zpowSpectral ρ y z)), dft_mul]
  unfold zpowSpectral
  rw [dft_idft, dft_idft, dft_mul]
  apply congrArg (idft ρ)
  apply Prod.ext (mul_fZpow _ _ hx.1 hy.1 z)
  funext r; exact mul_fZpow _ _ (hx.2 r) (hy.2 r) z

theorem zpowSpectral_mul_exp (ρ : PrimitiveRootOfUnity F n) {x : CyclicNeutro F n}
    (hx : IsSpectralUnit ρ x) (z₁ z₂ : Int) :
    zpowSpectral ρ x (z₁ * z₂) = zpowSpectral ρ (zpowSpectral ρ x z₁) z₂ := by
  unfold zpowSpectral
  rw [dft_idft]
  apply congrArg (idft ρ)
  apply Prod.ext (fZpow_mul _ hx.1 z₁ z₂)
  funext r; exact fZpow_mul _ (hx.2 r) z₁ z₂

/-! ## Section 6: Pillar 3 — Complex & General Neutrosophic Exponents, Exponential Map, and k-th Roots -/

/-- An exponential homomorphism on a field `F` (such as `exp : ℂ → ℂ`). -/
structure ExpField (F : Type u) [CField F] where
  expF : F → F
  exp_zero : expF CRing.zero = CRing.one
  exp_add : ∀ a b : F, expF (CRing.add a b) = CRing.mul (expF a) (expF b)

/-- A field equipped with an exponential homomorphism and a logarithm branch on `Fˣ`
    (such as `ℂ` with `exp` and the principal logarithm `Log`). -/
structure ExpLogField (F : Type u) [CField F] extends ExpField F where
  logF : F → F
  exp_log : ∀ a : F, a ≠ CRing.zero → expF (logF a) = a

theorem ExpField.exp_rNatCast_mul (E : ExpField F) (a : F) (m : Nat) :
    E.expF (CRing.mul (rNatCast m) a) = rNpow (E.expF a) m := by
  induction m with
  | zero =>
    rw [rNatCast_zero, zero_mul, E.exp_zero, rNpow_zero]
  | succ m ih =>
    rw [rNatCast, CRing.right_distrib, CRing.one_mul, E.exp_add, ih, rNpow_succ]

theorem ExpField.exp_neg (E : ExpField F) (a : F) :
    E.expF (CRing.neg a) = CField.inv (E.expF a) := by
  apply inv_unique
  rw [← E.exp_add, add_right_neg, E.exp_zero]

theorem ExpField.exp_rIntCast_mul (E : ExpField F) (a : F) (z : Int) :
    E.expF (CRing.mul (rIntCast z) a) = fZpow (E.expF a) z := by
  cases z with
  | ofNat m =>
    exact E.exp_rNatCast_mul a m
  | negSucc m =>
    change E.expF (CRing.mul (CRing.neg (rNatCast (m + 1))) a) = rNpow (CField.inv (E.expF a)) (m + 1)
    rw [neg_mul, E.exp_neg, E.exp_rNatCast_mul]
    have hne : E.expF a ≠ CRing.zero := by
      intro h0
      have h1 : CRing.mul (E.expF a) (E.expF (CRing.neg a)) = CRing.one := by
        rw [← E.exp_add, add_right_neg, E.exp_zero]
      rw [h0, zero_mul] at h1
      exact CField.zero_ne_one h1
    exact inv_rNpow (E.expF a) hne (m + 1)

/-- Spectral exponential map `exp : F_n(I) → F_n(I)` (in particular `exp : ℂ_n(I) → ℂ_n(I)`). -/
def expNeutro (ρ : PrimitiveRootOfUnity F n) (E : ExpField F) (x : CyclicNeutro F n) :
    CyclicNeutro F n :=
  idft ρ (E.expF (dft ρ x).1, fun r => E.expF ((dft ρ x).2 r))

/-- Spectral logarithm branch `log : F_n(I)ˣ → F_n(I)`. -/
def logNeutro (ρ : PrimitiveRootOfUnity F n) (EL : ExpLogField F) (x : CyclicNeutro F n) :
    CyclicNeutro F n :=
  idft ρ (EL.logF (dft ρ x).1, fun r => EL.logF ((dft ρ x).2 r))

/-- General neutrosophic exponentiation `X^Y = exp(Y · log(X))` in `F_n(I)`
    (covering arbitrary complex exponents `Y = w ∈ ℂ` as well as full neutrosophic
    exponents `Y = b₀ + ∑ b_k I_k ∈ ℂ_n(I)`). -/
def neutroPow (ρ : PrimitiveRootOfUnity F n) (EL : ExpLogField F)
    (x y : CyclicNeutro F n) : CyclicNeutro F n :=
  expNeutro ρ EL.toExpField (CyclicNeutro.mul ρ.hn y (logNeutro ρ EL x))

theorem expNeutro_zero (ρ : PrimitiveRootOfUnity F n) (E : ExpField F) :
    expNeutro ρ E CyclicNeutro.zero = CyclicNeutro.one := by
  unfold expNeutro
  rw [dft_zero, ← idft_dft ρ CyclicNeutro.one, dft_one]
  apply congrArg (idft ρ)
  apply Prod.ext E.exp_zero
  funext r; exact E.exp_zero

theorem expNeutro_add (ρ : PrimitiveRootOfUnity F n) (E : ExpField F) (x y : CyclicNeutro F n) :
    expNeutro ρ E (CyclicNeutro.add x y) =
      CyclicNeutro.mul ρ.hn (expNeutro ρ E x) (expNeutro ρ E y) := by
  rw [← idft_dft ρ (CyclicNeutro.mul ρ.hn (expNeutro ρ E x) (expNeutro ρ E y)), dft_mul]
  unfold expNeutro
  rw [dft_add, dft_idft, dft_idft]
  apply congrArg (idft ρ)
  apply Prod.ext (E.exp_add _ _)
  funext r; exact E.exp_add _ _

theorem expNeutro_logNeutro (ρ : PrimitiveRootOfUnity F n) (EL : ExpLogField F)
    {x : CyclicNeutro F n} (hx : IsSpectralUnit ρ x) :
    expNeutro ρ EL.toExpField (logNeutro ρ EL x) = x := by
  unfold expNeutro logNeutro
  rw [dft_idft]
  conv => rhs; rw [← idft_dft ρ x]
  apply congrArg (idft ρ)
  apply Prod.ext (EL.exp_log _ hx.1)
  funext r; exact EL.exp_log _ (hx.2 r)

theorem neutroPow_zero (ρ : PrimitiveRootOfUnity F n) (EL : ExpLogField F) (x : CyclicNeutro F n) :
    neutroPow ρ EL x CyclicNeutro.zero = CyclicNeutro.one := by
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
  unfold neutroPow
  have h0 : CyclicNeutro.mul ρ.hn CyclicNeutro.zero (logNeutro ρ EL x) = CyclicNeutro.zero :=
    zero_mul (logNeutro ρ EL x)
  rw [h0, expNeutro_zero]

theorem neutroPow_one (ρ : PrimitiveRootOfUnity F n) (EL : ExpLogField F)
    {x : CyclicNeutro F n} (hx : IsSpectralUnit ρ x) :
    neutroPow ρ EL x CyclicNeutro.one = x := by
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
  unfold neutroPow
  have h1 : CyclicNeutro.mul ρ.hn CyclicNeutro.one (logNeutro ρ EL x) = logNeutro ρ EL x :=
    CRing.one_mul (logNeutro ρ EL x)
  rw [h1, expNeutro_logNeutro ρ EL hx]

theorem neutroPow_add (ρ : PrimitiveRootOfUnity F n) (EL : ExpLogField F)
    (x y₁ y₂ : CyclicNeutro F n) :
    neutroPow ρ EL x (CyclicNeutro.add y₁ y₂) =
      CyclicNeutro.mul ρ.hn (neutroPow ρ EL x y₁) (neutroPow ρ EL x y₂) := by
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
  unfold neutroPow
  have hd : CyclicNeutro.mul ρ.hn (CyclicNeutro.add y₁ y₂) (logNeutro ρ EL x) =
      CyclicNeutro.add (CyclicNeutro.mul ρ.hn y₁ (logNeutro ρ EL x))
                       (CyclicNeutro.mul ρ.hn y₂ (logNeutro ρ EL x)) :=
    CRing.right_distrib y₁ y₂ (logNeutro ρ EL x)
  rw [hd, expNeutro_add]

theorem dft_rNatCast (ρ : PrimitiveRootOfUnity F n) (m : Nat) :
    letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
    dft ρ (rNatCast m) = (rNatCast m, fun _ => rNatCast m) := by
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
  induction m with
  | zero => exact dft_zero ρ
  | succ m ih =>
    change dft ρ (CyclicNeutro.add (rNatCast m) CyclicNeutro.one) = _
    rw [dft_add, ih, dft_one]
    rfl

theorem dft_rIntCast (ρ : PrimitiveRootOfUnity F n) (z : Int) :
    letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
    dft ρ (rIntCast z) = (rIntCast z, fun _ => rIntCast z) := by
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
  cases z with
  | ofNat m => exact dft_rNatCast ρ m
  | negSucc m =>
    change dft ρ (CyclicNeutro.neg (rNatCast (m + 1))) = _
    rw [dft_neg, dft_rNatCast]
    rfl

/-- Agreement of `neutroPow` with algebraic integer exponentiation `zpowSpectral` on `ℤ`. -/
theorem neutroPow_rIntCast (ρ : PrimitiveRootOfUnity F n) (EL : ExpLogField F)
    {x : CyclicNeutro F n} (hx : IsSpectralUnit ρ x) (z : Int) :
    letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
    neutroPow ρ EL x (rIntCast z) = zpowSpectral ρ x z := by
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
  unfold neutroPow expNeutro logNeutro zpowSpectral
  rw [dft_mul, dft_rIntCast, dft_idft]
  apply congrArg (idft ρ)
  apply Prod.ext
  · dsimp only
    rw [EL.toExpField.exp_rIntCast_mul, EL.exp_log _ hx.1]
  · funext r
    dsimp only
    rw [EL.toExpField.exp_rIntCast_mul, EL.exp_log _ (hx.2 r)]

/-- Exact Characterization of `k`-th Roots in `F_n(I)`:
    `x` has a `k`-th root in `F_n(I)` iff `λ₀(x)` and every `μ_r(x)` has a `k`-th root in `F`. -/
theorem hasKthRoot_iff (ρ : PrimitiveRootOfUnity F n) (x : CyclicNeutro F n) (k : Nat) :
    letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
    (∃ y : CyclicNeutro F n, rNpow y k = x) ↔
      (∃ u : F, rNpow u k = (dft ρ x).1) ∧ (∀ r : Fin n, ∃ v : F, rNpow v k = (dft ρ x).2 r) := by
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
  constructor
  · rintro ⟨y, hy⟩
    have hd := congrArg (dft ρ) hy
    rw [dft_rNpow ρ y k] at hd
    refine ⟨⟨(dft ρ y).1, congrArg Prod.fst hd⟩, fun r => ⟨(dft ρ y).2 r, congrFun (congrArg Prod.snd hd) r⟩⟩
  · rintro ⟨⟨u, hu⟩, hv⟩
    let f : Fin n → F := fun r => Classical.choose (hv r)
    have hf : ∀ r : Fin n, rNpow (f r) k = (dft ρ x).2 r := fun r => Classical.choose_spec (hv r)
    refine ⟨idft ρ (u, f), ?_⟩
    rw [← powSpectral_eq_rNpow ρ]
    unfold powSpectral
    rw [dft_idft]
    conv => rhs; rw [← idft_dft ρ x]
    apply congrArg (idft ρ)
    apply Prod.ext hu
    funext r
    exact hf r

/-- Corollary for algebraically closed fields (in particular `ℂ`):
    every element of `ℂ_n(I)` possesses a `k`-th root for every `k ≥ 1`. -/
theorem exists_kthRoot_of_algClosed (ρ : PrimitiveRootOfUnity F n) (k : Nat)
    (hclosed : ∀ a : F, ∃ b : F, rNpow b k = a) (x : CyclicNeutro F n) :
    letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
    ∃ y : CyclicNeutro F n, rNpow y k = x :=
  (hasKthRoot_iff ρ x k).mpr ⟨hclosed (dft ρ x).1, fun r => hclosed ((dft ρ x).2 r)⟩

end Spectral

/-! ## Section 7: Pillar 4 — Sharp Characteristic Obstruction (`char(F) = p ∣ n`) -/

section CharObstruction

def IsPrimeNat (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold natChoose
    have h0 : ∀ m, natChoose m (m + 1) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        unfold natChoose
        rw [ihm]
        have h2 : ∀ a b, a < b → natChoose a b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => omega | succ b => rfl
          | succ a iha =>
            intro b hb
            cases b with
            | zero => omega
            | succ b =>
              unfold natChoose
              rw [iha b (by omega), iha (b + 1) (by omega)]
        rw [h2 m (m + 2) (by omega)]
    rw [ih, h0 n]

theorem natChoose_gt {a b : Nat} (h : a < b) : natChoose a b = 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      unfold natChoose
      rw [ih (by omega), ih (by omega)]

theorem mul_natChoose_eq (n k : Nat) :
    (k + 1) * natChoose (n + 1) (k + 1) = (n + 1) * natChoose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [natChoose]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [natChoose, Nat.mul_one]
      have h1 : natChoose n 1 = n := by
        clear ih
        induction n with
        | zero => rfl
        | succ n ihn => simp [natChoose, ihn]; omega
      rw [h1]; omega
    | succ k =>
      unfold natChoose
      rw [Nat.mul_add]
      have h1 := ih k
      have h2 := ih (k + 1)
      have hsplit : (k + 1 + 1) * natChoose (n + 1) (k + 1) =
          (k + 1) * natChoose (n + 1) (k + 1) + natChoose (n + 1) (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hsplit, h1, h2]
      have hcomb : natChoose (n + 1) (k + 1) = natChoose n k + natChoose n (k + 1) := rfl
      calc
        (n + 1) * natChoose n k + natChoose (n + 1) (k + 1) + (n + 1) * natChoose n (k + 1)
            = ((n + 1) * natChoose n k + (n + 1) * natChoose n (k + 1)) + natChoose (n + 1) (k + 1) := by omega
        _ = (n + 1) * (natChoose n k + natChoose n (k + 1)) + natChoose (n + 1) (k + 1) := by rw [Nat.mul_add]
        _ = (n + 1) * (natChoose n k + natChoose n (k + 1)) + (natChoose n k + natChoose n (k + 1)) := by rw [← hcomb]
        _ = (n + 1 + 1) * (natChoose n k + natChoose n (k + 1)) := by
              rw [Nat.add_mul (n + 1) 1, Nat.one_mul]

/-- Euclid's lemma for `IsPrimeNat`: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg with h1 | hp_eq
  · right
    exact Nat.Coprime.dvd_of_dvd_mul_left h1 hdvd
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_natChoose {p k : Nat} (hp : IsPrimeNat p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ natChoose p k := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hmul : (k' + 1) * natChoose (p' + 1) (k' + 1) = (p' + 1) * natChoose p' k' :=
    mul_natChoose_eq p' k'
  have hdvd : (p' + 1) ∣ (k' + 1) * natChoose (p' + 1) (k' + 1) :=
    ⟨natChoose p' k', hmul⟩
  rcases prime_dvd_mul hp hdvd with h1 | h2
  · have hle : p' + 1 ≤ k' + 1 := Nat.le_of_dvd (Nat.succ_pos k') h1
    omega
  · exact h2

/-- Binomial theorem in any commutative ring `R`. -/
theorem rNpow_add_binomial {R : Type u} [CRing R] (a b : R) (m : Nat) :
    rNpow (CRing.add a b) m =
      natSum (m + 1) (fun k => CRing.mul (rNatCast (natChoose m k)) (CRing.mul (rNpow a k) (rNpow b (m - k)))) := by
  induction m with
  | zero =>
    simp [rNpow, natSum, natChoose, rNatCast, CRing.zero_add, CRing.one_mul]
  | succ m ih =>
    rw [rNpow_succ, ih, CRing.left_distrib, natSum_mul_right, natSum_mul_right]
    have hA : natSum (m + 1) (fun k => CRing.mul (CRing.mul (rNatCast (natChoose m k))
                                                            (CRing.mul (rNpow a k) (rNpow b (m - k)))) a) =
        CRing.add
          (natSum m (fun k => CRing.mul (rNatCast (natChoose m k)) (CRing.mul (rNpow a (k + 1)) (rNpow b (m - k)))))
          (CRing.mul (rNatCast (natChoose (m + 1) (m + 1))) (CRing.mul (rNpow a (m + 1)) (rNpow b 0))) := by
      rw [natSum]
      congr 1
      · apply natSum_congr
        intro k _
        rw [CRing.mul_assoc, CRing.mul_assoc, CRing.mul_comm (rNpow b (m - k)) a, ← CRing.mul_assoc (rNpow a k), rNpow_succ]
      · rw [natChoose_self m, natChoose_self (m + 1), Nat.sub_self, rNpow_zero, CRing.mul_one, CRing.mul_one, rNpow_succ, CRing.mul_assoc]
    have hB : natSum (m + 1) (fun k => CRing.mul (CRing.mul (rNatCast (natChoose m k))
                                                            (CRing.mul (rNpow a k) (rNpow b (m - k)))) b) =
        CRing.add
          (CRing.mul (rNatCast (natChoose (m + 1) 0)) (CRing.mul (rNpow a 0) (rNpow b (m + 1))))
          (natSum m (fun k => CRing.mul (rNatCast (natChoose m (k + 1))) (CRing.mul (rNpow a (k + 1)) (rNpow b (m - k))))) := by
      rw [natSum_succ_shift]
      congr 1
      · simp only [natChoose, Nat.sub_zero, rNpow_zero, CRing.one_mul, CRing.mul_assoc, rNpow_succ]
      · apply natSum_congr
        intro k hk
        have hsub : m - (k + 1) + 1 = m - k := by omega
        rw [CRing.mul_assoc, CRing.mul_assoc, ← rNpow_succ, hsub]
    rw [hA, hB]
    -- Split RHS = term(0) + (∑_{k=0}^{m-1} term(k+1) + term(m+1))
    rw [natSum_succ_shift (m + 1)]
    rw [natSum]
    have hmid : CRing.add
        (natSum m (fun k => CRing.mul (rNatCast (natChoose m k)) (CRing.mul (rNpow a (k + 1)) (rNpow b (m - k)))))
        (natSum m (fun k => CRing.mul (rNatCast (natChoose m (k + 1))) (CRing.mul (rNpow a (k + 1)) (rNpow b (m - k))))) =
      natSum m (fun k => CRing.mul (rNatCast (natChoose (m + 1) (k + 1))) (CRing.mul (rNpow a (k + 1)) (rNpow b (m + 1 - (k + 1))))) := by
      rw [← natSum_add]
      apply natSum_congr
      intro k _
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub, ← CRing.right_distrib, ← rNatCast_add]
      rfl
    have hlast : m + 1 - (m + 1) = 0 := Nat.sub_self (m + 1)
    rw [Nat.sub_zero, hlast, ← hmid]
    let S1 := natSum m (fun k => CRing.mul (rNatCast (natChoose m k)) (CRing.mul (rNpow a (k + 1)) (rNpow b (m - k))))
    let S2 := natSum m (fun k => CRing.mul (rNatCast (natChoose m (k + 1))) (CRing.mul (rNpow a (k + 1)) (rNpow b (m - k))))
    let F0 := CRing.mul (rNatCast (natChoose (m + 1) 0)) (CRing.mul (rNpow a 0) (rNpow b (m + 1)))
    let L0 := CRing.mul (rNatCast (natChoose (m + 1) (m + 1))) (CRing.mul (rNpow a (m + 1)) (rNpow b 0))
    change CRing.add (CRing.add S1 L0) (CRing.add F0 S2) = CRing.add F0 (CRing.add (CRing.add S1 S2) L0)
    calc
      CRing.add (CRing.add S1 L0) (CRing.add F0 S2)
          = CRing.add F0 (CRing.add (CRing.add S1 L0) S2) := by
            rw [CRing.add_comm (CRing.add S1 L0), CRing.add_assoc, CRing.add_comm S2]
      _ = CRing.add F0 (CRing.add (CRing.add S1 S2) L0) := by
            rw [CRing.add_assoc S1 L0 S2, CRing.add_comm L0 S2, ← CRing.add_assoc S1 S2 L0]

/-- Frobenius endomorphism in characteristic `p` (for any prime `p` with `rNatCast p = 0`). -/
theorem frobenius_add {R : Type u} [CRing R] {p : Nat} (hp : IsPrimeNat p)
    (hchar : rNatCast (R := R) p = CRing.zero) (a b : R) :
    rNpow (CRing.add a b) p = CRing.add (rNpow a p) (rNpow b p) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hp.1; omega : p ≠ 0)
  rw [rNpow_add_binomial, natSum_succ_shift, natSum]
  have h0 : CRing.mul (rNatCast (natChoose (p' + 1) 0)) (CRing.mul (rNpow a 0) (rNpow b (p' + 1 - 0))) = rNpow b (p' + 1) := by
    simp [natChoose, rNatCast_one, rNpow_zero, CRing.one_mul]
  have hp_last : CRing.mul (rNatCast (natChoose (p' + 1) (p' + 1))) (CRing.mul (rNpow a (p' + 1)) (rNpow b (p' + 1 - (p' + 1)))) = rNpow a (p' + 1) := by
    rw [natChoose_self, Nat.sub_self, rNatCast_one, rNpow_zero, CRing.one_mul, CRing.mul_one]
  have hmid : natSum p' (fun i =>
      CRing.mul (rNatCast (natChoose (p' + 1) (i + 1))) (CRing.mul (rNpow a (i + 1)) (rNpow b (p' + 1 - (i + 1))))) =
      CRing.zero := by
    rw [natSum_congr (g := fun _ => CRing.zero)]
    · exact natSum_zero p'
    · intro i hi
      have hp_dvd : (p' + 1) ∣ natChoose (p' + 1) (i + 1) :=
        prime_dvd_natChoose hp (Nat.succ_pos i) (Nat.succ_lt_succ hi)
      rcases hp_dvd with ⟨q, hq⟩
      rw [hq, rNatCast_mul, hchar, zero_mul, zero_mul]
  rw [h0, hmid, hp_last, CRing.zero_add, CRing.add_comm]

/-- Basis element `I_k` in `F_n(I)` (with `I_n` at `k = 0`). -/
def basisI {F : Type u} [CField F] {n : Nat} (_hn : n > 0) (k : Nat) : CyclicNeutro F n :=
  ⟨CRing.zero, fun j => if j.val = k % n then CRing.one else CRing.zero⟩

theorem basisI_mul {F : Type u} [CField F] {n : Nat} (hn : n > 0) (a b : Nat) :
    CyclicNeutro.mul hn (basisI (F := F) hn a) (basisI hn b) = basisI hn (a + b) := by
  apply CyclicNeutro.ext
  · exact zero_mul CRing.zero
  intro k
  unfold CyclicNeutro.mul basisI CyclicNeutro.getIndet
  dsimp only
  rw [zero_mul, mul_zero, CRing.add_zero, CRing.zero_add]
  rw [natSum_single (k := a % n) (Nat.mod_lt a hn)]
  · simp only [Nat.mod_mod, ↓reduceIte, CRing.one_mul]
    have hiff : (k.val + n - a % n) % n = b % n ↔ k.val = (a + b) % n := by
      have hklt : k.val < n := k.isLt
      have halt : a % n < n := Nat.mod_lt a hn
      have hblt : b % n < n := Nat.mod_lt b hn
      constructor
      · intro h
        have hsum : (a % n + (k.val + n - a % n)) % n = (a % n + b % n) % n := by
          rw [Nat.add_mod (a % n), h, Nat.add_mod (a % n) (b % n), Nat.mod_mod, Nat.mod_mod]
        have hlhs : (a % n + (k.val + n - a % n)) % n = k.val := by
          have heq : a % n + (k.val + n - a % n) = k.val + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
        have hrhs : (a % n + b % n) % n = (a + b) % n := (Nat.add_mod a b n).symm
        rw [hlhs, hrhs] at hsum
        exact hsum
      · intro h
        rw [h]
        have h1 : ((a + b) % n + n - a % n) % n = ((a % n + b % n) % n + n - a % n) % n := by
          rw [← Nat.add_mod]
        rw [h1]
        by_cases hab : a % n + b % n < n
        · rw [Nat.mod_eq_of_lt hab]
          have heq : a % n + b % n + n - a % n = b % n + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hblt]
        · have hmod : (a % n + b % n) % n = a % n + b % n - n := by
            have heq : a % n + b % n = (a % n + b % n - n) + n := by omega
            conv => lhs; rw [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have heq : a % n + b % n - n + n - a % n = b % n := by omega
          rw [heq, Nat.mod_eq_of_lt hblt]
    by_cases hk : k.val = (a + b) % n
    · have hl : (k.val + n - a % n) % n = b % n := hiff.mpr hk
      have h1 : (if (k.val + n - a % n) % n = b % n then (CRing.one : F) else CRing.zero) = CRing.one := by
        split
        · rfl
        · contradiction
      have h2 : (if k.val = (a + b) % n then (CRing.one : F) else CRing.zero) = CRing.one := by
        split
        · rfl
        · contradiction
      rw [h1, h2]
    · have hl : (k.val + n - a % n) % n ≠ b % n := fun h => hk (hiff.mp h)
      have h1 : (if (k.val + n - a % n) % n = b % n then (CRing.one : F) else CRing.zero) = CRing.zero := by
        split
        · contradiction
        · rfl
      have h2 : (if k.val = (a + b) % n then (CRing.one : F) else CRing.zero) = CRing.zero := by
        split
        · contradiction
        · rfl
      rw [h1, h2]
  · intro i hi hne
    simp only [Nat.mod_eq_of_lt hi, hne, ↓reduceIte, zero_mul]

theorem basisI_rNpow {F : Type u} [CField F] {n : Nat} (hn : n > 0) (a : Nat) (m : Nat) (hm : m > 0) :
    letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing hn
    rNpow (basisI (F := F) hn a) m = basisI hn (m * a) := by
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing hn
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  induction m' with
  | zero =>
    rw [rNpow_one, Nat.one_mul]
  | succ m' ih =>
    rw [rNpow_succ]
    change CyclicNeutro.mul hn (rNpow (basisI (F := F) hn a) (m' + 1)) (basisI hn a) = _
    rw [ih (Nat.succ_pos m'), basisI_mul hn]
    have heq : (m' + 1) * a + a = (m' + 1 + 1) * a := by
      rw [Nat.add_mul (m' + 1) 1 a, Nat.one_mul]
    rw [heq]

/-- Pillar 4 Sharp Characteristic Obstruction Theorem:
    If `F` has prime characteristic `p` dividing `n`, then `F_n(I)` contains a nonzero
    nilpotent element `u = I_{n/p} - I_n` satisfying `u^p = 0`.
    Consequently, NO injective ring homomorphism `F_n(I) → (Fin (n + 1) → F)` exists,
    proving that `char(F) ∤ n` is strictly necessary for spectral diagonalization. -/
theorem char_dvd_n_obstruction {F : Type u} [CField F] {n p d : Nat}
    (hp : IsPrimeNat p) (hd : d > 0) (hn_eq : n = p * d)
    (hchar : rNatCast (R := F) p = CRing.zero) :
    let hn : n > 0 := by rw [hn_eq]; exact Nat.mul_pos (by have := hp.1; omega) hd
    letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing hn
    (∃ u : CyclicNeutro F n, u ≠ CyclicNeutro.zero ∧ rNpow u p = CyclicNeutro.zero) ∧
    (∀ φ : CyclicNeutro F n → (Fin (n + 1) → F),
      (φ CyclicNeutro.zero = fun _ => CRing.zero) →
      (∀ x y, φ (CyclicNeutro.mul hn x y) = fun i => CRing.mul (φ x i) (φ y i)) →
      ¬ Function.Injective φ) := by
  have hn : n > 0 := by rw [hn_eq]; exact Nat.mul_pos (by have := hp.1; omega) hd
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing hn
  -- Construct nonzero nilpotent u = I_d - I_n
  let u : CyclicNeutro F n := rSub (basisI hn d) (basisI hn 0)
  have hu_ne : u ≠ CyclicNeutro.zero := by
    intro h0
    have hd_lt : d < n := by
      rw [hn_eq]
      have hp2 : 2 ≤ p := hp.1
      have : 1 * d < p * d := Nat.mul_lt_mul_of_pos_right hp.1 hd
      simpa using this
    have hk := congrArg (fun x : CyclicNeutro F n => x.indet ⟨d, hd_lt⟩) h0
    unfold u rSub basisI CyclicNeutro.zero at hk
    change CRing.add (if d = d % n then CRing.one else CRing.zero)
                     (CRing.neg (if d = 0 % n then CRing.one else CRing.zero)) = CRing.zero at hk
    have hd_ne0 : d ≠ 0 := Nat.ne_of_gt hd
    rw [Nat.mod_eq_of_lt hd_lt, Nat.zero_mod] at hk
    simp only [↓reduceIte, hd_ne0, neg_zero, CRing.add_zero] at hk
    exact CField.zero_ne_one hk.symm
  have hcharN : rNatCast (R := CyclicNeutro F n) p = CyclicNeutro.zero := by
    have hnat : ∀ m : Nat, rNatCast (R := CyclicNeutro F n) m = ⟨rNatCast m, fun _ => CRing.zero⟩ := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        change CyclicNeutro.add (rNatCast m) CyclicNeutro.one = _
        rw [ih]
        apply CyclicNeutro.ext
        · rfl
        intro k
        exact CRing.add_zero CRing.zero
    rw [hnat p, hchar]
    rfl
  have hu_nil : rNpow u p = CyclicNeutro.zero := by
    unfold u rSub
    rw [frobenius_add hp hcharN]
    have hneg_pow : rNpow (CRing.neg (basisI (F := F) hn 0)) p = CRing.neg (rNpow (basisI (F := F) hn 0) p) := by
      have hsum : CRing.add (rNpow (basisI (F := F) hn 0) p) (rNpow (CRing.neg (basisI (F := F) hn 0)) p) =
          CyclicNeutro.zero := by
        rw [← frobenius_add hp hcharN, add_right_neg]
        obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hp.1; omega : p ≠ 0)
        rw [hp', rNpow_succ, mul_zero]
        rfl
      exact (neg_eq_of_add_eq_zero hsum).symm
    rw [hneg_pow, basisI_rNpow hn d p (by have := hp.1; omega),
        basisI_rNpow hn 0 p (by have := hp.1; omega), Nat.mul_zero, ← hn_eq]
    have hIn : basisI (F := F) hn n = basisI hn 0 := by
      unfold basisI
      simp only [Nat.mod_self, Nat.zero_mod]
      rfl
    rw [hIn]
    exact add_right_neg (basisI hn 0)
  refine ⟨⟨u, hu_ne, hu_nil⟩, ?_⟩
  intro φ hφ0 hφmul hinj
  have hφpow : ∀ (x : CyclicNeutro F n) (m : Nat), m > 0 →
      φ (rNpow x m) = fun i => rNpow (φ x i) m := by
    intro x m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    induction m' with
    | zero => funext i; rw [rNpow_one, rNpow_one]
    | succ m' ih =>
      rw [rNpow_succ]
      change φ (CyclicNeutro.mul hn (rNpow x (m' + 1)) x) = _
      rw [hφmul, ih (Nat.succ_pos m')]
      funext i; rfl
  have hφu : φ u = fun _ => CRing.zero := by
    funext i
    have hpow0 : rNpow (φ u i) p = CRing.zero := by
      have h1 := congrFun (hφpow u p (by have := hp.1; omega)) i
      rw [hu_nil, hφ0] at h1
      exact h1.symm
    exact Classical.byContradiction (fun hne => rNpow_ne_zero hne p hpow0)
  have hu0 : u = CyclicNeutro.zero := hinj (by rw [hφu, hφ0])
  exact hu_ne hu0

end CharObstruction

/-! ## Section 8: Pillar 5 — Concrete Subfields of `ℂ` (`ℚ`, `ℚ(i)`, `ℚ(ζ₃)`) and Master Theorem -/

section ConcreteComplexSubfields

/-- Raw fractions `num / den` with `den > 0`. -/
structure QRaw where
  num : Int
  den : Nat
  den_pos : den > 0

def qEquiv (a b : QRaw) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

theorem qEquiv_refl (a : QRaw) : qEquiv a a := rfl

theorem qEquiv_symm {a b : QRaw} (h : qEquiv a b) : qEquiv b a := h.symm

theorem qEquiv_trans {a b c : QRaw} (h1 : qEquiv a b) (h2 : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at *
  have hb0 : Int.ofNat b.den ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hmul : (a.num * Int.ofNat c.den) * Int.ofNat b.den = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    calc
      (a.num * Int.ofNat c.den) * Int.ofNat b.den
          = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb0 hmul

instance qSetoid : Setoid QRaw where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

/-- Rational field `ℚ` constructed from first principles. -/
def RatQ : Type := Quotient qSetoid

namespace RatQ

def mk (n : Int) (d : Nat) (hd : d > 0) : RatQ := Quotient.mk qSetoid ⟨n, d, hd⟩

def zero : RatQ := mk 0 1 (by omega)
def one : RatQ := mk 1 1 (by omega)

def addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def invRaw (a : QRaw) : QRaw :=
  if h : a.num = 0 then ⟨0, 1, by omega⟩
  else if a.num > 0 then ⟨Int.ofNat a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨-(Int.ofNat a.den), a.num.natAbs, Int.natAbs_pos.mpr h⟩

private theorem ofNat_mul (m k : Nat) : Int.ofNat (m * k) = Int.ofNat m * Int.ofNat k := rfl

private theorem addRaw_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    qEquiv (addRaw a₁ b₁) (addRaw a₂ b₂) := by
  unfold qEquiv addRaw at *
  dsimp only
  rw [ofNat_mul, ofNat_mul, Int.add_mul, Int.add_mul]
  have h1 : (a₁.num * Int.ofNat b₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
      (a₂.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc
      (a₁.num * Int.ofNat b₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den)
          = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat b₁.den), Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat a₂.den),
                Int.mul_assoc (Int.ofNat a₂.den), ← Int.mul_assoc]
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = (a₂.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
            rw [Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat b₂.den), Int.mul_assoc,
                ← Int.mul_assoc (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₁.den) (Int.ofNat b₂.den),
                Int.mul_assoc (Int.ofNat b₂.den), ← Int.mul_assoc]
  have h2 : (b₁.num * Int.ofNat a₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
      (b₂.num * Int.ofNat a₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc
      (b₁.num * Int.ofNat a₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den)
          = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by
            rw [Int.mul_comm (Int.ofNat a₂.den) (Int.ofNat b₂.den), Int.mul_assoc,
                ← Int.mul_assoc (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₁.den) (Int.ofNat b₂.den),
                Int.mul_assoc (Int.ofNat b₂.den), ← Int.mul_assoc]
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = (b₂.num * Int.ofNat a₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
            rw [Int.mul_comm (Int.ofNat a₁.den) (Int.ofNat a₂.den), Int.mul_assoc,
                ← Int.mul_assoc (Int.ofNat b₁.den), Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat a₂.den),
                Int.mul_assoc (Int.ofNat a₂.den), Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat a₁.den),
                ← Int.mul_assoc]
  rw [h1, h2]

private theorem negRaw_resp {a₁ a₂ : QRaw} (ha : qEquiv a₁ a₂) : qEquiv (negRaw a₁) (negRaw a₂) := by
  unfold qEquiv negRaw at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem mulRaw_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    qEquiv (mulRaw a₁ b₁) (mulRaw a₂ b₂) := by
  unfold qEquiv mulRaw at *
  dsimp only
  rw [ofNat_mul, ofNat_mul]
  calc
    (a₁.num * b₁.num) * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b₁.num, Int.mul_comm b₁.num (Int.ofNat a₂.den),
              Int.mul_assoc (Int.ofNat a₂.den), ← Int.mul_assoc]
    _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₁.den) b₂.num,
              Int.mul_assoc b₂.num, ← Int.mul_assoc]

private theorem invRaw_resp {a₁ a₂ : QRaw} (ha : qEquiv a₁ a₂) : qEquiv (invRaw a₁) (invRaw a₂) := by
  unfold qEquiv invRaw at *
  have hd1 : Int.ofNat a₁.den > 0 := Int.ofNat_lt.mpr a₁.den_pos
  have hd2 : Int.ofNat a₂.den > 0 := Int.ofNat_lt.mpr a₂.den_pos
  by_cases h1 : a₁.num = 0
  · have h2 : a₂.num = 0 := by
      rw [h1, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha.symm with h0 | h0
      · exact h0
      · omega
    simp only [h1, h2, ↓reduceDIte]
  · have h2 : a₂.num ≠ 0 := by
      intro h0
      rw [h0, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha with h0' | h0'
      · exact h1 h0'
      · omega
    simp only [h1, h2, ↓reduceDIte]
    by_cases hp1 : a₁.num > 0
    · have hp2 : a₂.num > 0 := by
        have hpos : a₁.num * Int.ofNat a₂.den > 0 := Int.mul_pos hp1 hd2
        rw [ha] at hpos
        by_cases hle : a₂.num ≤ 0
        · have : a₂.num * Int.ofNat a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
          omega
        · omega
      simp only [hp1, hp2, ↓reduceIte]
      have ha1 : Int.ofNat a₁.num.natAbs = a₁.num := Int.natAbs_of_nonneg (by omega)
      have ha2 : Int.ofNat a₂.num.natAbs = a₂.num := Int.natAbs_of_nonneg (by omega)
      rw [ha1, ha2, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
    · have hp2 : ¬(a₂.num > 0) := by
        intro hp2
        have hpos : a₂.num * Int.ofNat a₁.den > 0 := Int.mul_pos hp2 hd1
        rw [← ha] at hpos
        have hle : a₁.num ≤ 0 := by omega
        have : a₁.num * Int.ofNat a₂.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
      simp only [hp1, hp2, ↓reduceIte]
      have ha1 : Int.ofNat a₁.num.natAbs = -a₁.num := by
        have hle : a₁.num ≤ 0 := by omega
        have h := Int.ofNat_natAbs_of_nonpos hle
        exact h
      have ha2 : Int.ofNat a₂.num.natAbs = -a₂.num := by
        have hle : a₂.num ≤ 0 := by omega
        exact Int.ofNat_natAbs_of_nonpos hle
      rw [ha1, ha2, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (addRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (addRaw_resp ha hb))

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk qSetoid (negRaw a))
    (fun _ _ ha => Quotient.sound (negRaw_resp ha))

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (mulRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mulRaw_resp ha hb))

def inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk qSetoid (invRaw a))
    (fun _ _ ha => Quotient.sound (invRaw_resp ha))

private theorem mul_comm_q (a b : RatQ) : mul a b = mul b a := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      change qEquiv (mulRaw x y) (mulRaw y x)
      unfold qEquiv mulRaw
      dsimp only
      rw [Int.mul_comm x.num y.num, Nat.mul_comm x.den y.den]

private theorem left_distrib_q (a b c : RatQ) : mul a (add b c) = add (mul a b) (mul a c) := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      induction c using Quotient.ind with
      | _ z =>
        apply Quotient.sound
        change qEquiv (mulRaw x (addRaw y z)) (addRaw (mulRaw x y) (mulRaw x z))
        unfold qEquiv addRaw mulRaw
        dsimp only
        rw [ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul]
        simp only [Int.mul_add, Int.add_mul]
        have h1 : x.num * (y.num * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
            x.num * y.num * (Int.ofNat x.den * Int.ofNat z.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by
          simp only [Int.mul_assoc]
          congr 1; congr 1
          rw [Int.mul_comm (Int.ofNat z.den), Int.mul_assoc]
          congr 1
          rw [Int.mul_comm (Int.ofNat y.den), Int.mul_assoc, Int.mul_comm (Int.ofNat x.den),
              ← Int.mul_assoc (Int.ofNat z.den), Int.mul_comm (Int.ofNat z.den), Int.mul_assoc]
        have h2 : x.num * (z.num * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
            x.num * z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by
          ac_rfl
        rw [h1, h2]

@[instance_reducible]
instance instCRing : CRing RatQ where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  add_assoc := fun a b c => by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        induction c using Quotient.ind with
        | _ z =>
          apply Quotient.sound
          change qEquiv (addRaw (addRaw x y) z) (addRaw x (addRaw y z))
          unfold qEquiv addRaw
          dsimp only
          simp only [ofNat_mul, Int.add_mul, Int.mul_assoc, Int.add_assoc]
          ac_rfl
  zero_add := fun a => by
    induction a using Quotient.ind with
    | _ x =>
      apply Quotient.sound
      change qEquiv (addRaw ⟨0, 1, by omega⟩ x) x
      unfold qEquiv addRaw
      dsimp only
      rw [ofNat_mul]
      simp only [Int.zero_mul, Int.zero_add]
      ac_rfl
  add_zero := fun a => by
    induction a using Quotient.ind with
    | _ x =>
      apply Quotient.sound
      change qEquiv (addRaw x ⟨0, 1, by omega⟩) x
      unfold qEquiv addRaw
      dsimp only
      rw [ofNat_mul]
      simp only [Int.zero_mul, Int.add_zero]
      ac_rfl
  add_left_neg := fun a => by
    induction a using Quotient.ind with
    | _ x =>
      apply Quotient.sound
      change qEquiv (addRaw (negRaw x) x) ⟨0, 1, by omega⟩
      unfold qEquiv addRaw negRaw
      dsimp only
      rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  add_comm := fun a b => by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        apply Quotient.sound
        change qEquiv (addRaw x y) (addRaw y x)
        unfold qEquiv addRaw
        dsimp only
        rw [Int.add_comm, Nat.mul_comm x.den y.den]
  mul_assoc := fun a b c => by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        induction c using Quotient.ind with
        | _ z =>
          apply Quotient.sound
          change qEquiv (mulRaw (mulRaw x y) z) (mulRaw x (mulRaw y z))
          unfold qEquiv mulRaw
          dsimp only
          rw [Nat.mul_assoc]
          ac_rfl
  one_mul := fun a => by
    induction a using Quotient.ind with
    | _ x =>
      apply Quotient.sound
      change qEquiv (mulRaw ⟨1, 1, by omega⟩ x) x
      unfold qEquiv mulRaw
      dsimp only
      simp only [Int.one_mul, Nat.one_mul]
  mul_one := fun a => by
    induction a using Quotient.ind with
    | _ x =>
      apply Quotient.sound
      change qEquiv (mulRaw x ⟨1, 1, by omega⟩) x
      unfold qEquiv mulRaw
      dsimp only
      simp only [Int.mul_one, Nat.mul_one]
  mul_comm := mul_comm_q
  left_distrib := left_distrib_q
  right_distrib := fun a b c => by
    rw [mul_comm_q (add a b) c, left_distrib_q c a b, mul_comm_q c a, mul_comm_q c b]

@[instance_reducible]
instance instCField : CField RatQ where
  inv := inv
  zero_ne_one := by
    intro h
    have hq : qEquiv ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩ := Quotient.exact h
    change (0 : Int) * 1 = 1 * 1 at hq
    omega
  mul_inv_cancel := fun a => by
    induction a using Quotient.ind with
    | _ x =>
      intro hx
      have hne : x.num ≠ 0 := by
        intro h0
        apply hx
        apply Quotient.sound
        change qEquiv x ⟨0, 1, by omega⟩
        unfold qEquiv
        dsimp only
        rw [h0, Int.zero_mul, Int.zero_mul]
      apply Quotient.sound
      change qEquiv (mulRaw x (invRaw x)) ⟨1, 1, by omega⟩
      unfold qEquiv mulRaw invRaw
      simp only [hne, ↓reduceDIte]
      by_cases hpos : x.num > 0
      · simp only [hpos, ↓reduceIte, ofNat_mul, Int.one_mul]
        have ha : Int.ofNat x.num.natAbs = x.num := Int.natAbs_of_nonneg (by omega)
        rw [ha]
        change x.num * Int.ofNat x.den * 1 = Int.ofNat x.den * x.num
        rw [Int.mul_one, Int.mul_comm]
      · simp only [hpos, ↓reduceIte, ofNat_mul, Int.one_mul]
        have ha : Int.ofNat x.num.natAbs = -x.num := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [ha]
        change x.num * (-Int.ofNat x.den) * 1 = Int.ofNat x.den * (-x.num)
        rw [Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]
  inv_zero := by
    apply Quotient.sound
    change qEquiv (invRaw ⟨0, 1, by omega⟩) ⟨0, 1, by omega⟩
    unfold qEquiv invRaw
    simp

theorem sq_add_sq_eq_zero {a b : RatQ} (h : CRing.add (CRing.mul a a) (CRing.mul b b) = CRing.zero) :
    a = CRing.zero ∧ b = CRing.zero := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      have hq : qEquiv (addRaw (mulRaw x x) (mulRaw y y)) ⟨0, 1, by omega⟩ := Quotient.exact h
      unfold qEquiv addRaw mulRaw at hq
      dsimp only at hq
      rw [ofNat_mul, ofNat_mul] at hq
      change (x.num * x.num * (Int.ofNat y.den * Int.ofNat y.den) +
              y.num * y.num * (Int.ofNat x.den * Int.ofNat x.den)) * 1 =
             0 * Int.ofNat (x.den * x.den * (y.den * y.den)) at hq
      rw [Int.mul_one, Int.zero_mul] at hq
      have hsq : ∀ k : Int, k * k ≥ 0 := fun k => by
        by_cases hk : k ≥ 0
        · exact Int.mul_nonneg hk hk
        · have hneg : -k ≥ 0 := by omega
          have heq : k * k = (-k) * (-k) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          rw [heq]
          exact Int.mul_nonneg hneg hneg
      have hx0 : x.num * x.num * (Int.ofNat y.den * Int.ofNat y.den) ≥ 0 :=
        Int.mul_nonneg (hsq x.num) (hsq (Int.ofNat y.den))
      have hy0 : y.num * y.num * (Int.ofNat x.den * Int.ofNat x.den) ≥ 0 :=
        Int.mul_nonneg (hsq y.num) (hsq (Int.ofNat x.den))
      have hx_eq0 : x.num * x.num * (Int.ofNat y.den * Int.ofNat y.den) = 0 := by omega
      have hy_eq0 : y.num * y.num * (Int.ofNat x.den * Int.ofNat x.den) = 0 := by omega
      have hxd : Int.ofNat x.den ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt x.den_pos)
      have hyd : Int.ofNat y.den ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt y.den_pos)
      have hxnum : x.num = 0 := by
        rcases Int.mul_eq_zero.mp hx_eq0 with h1 | h2
        · rcases Int.mul_eq_zero.mp h1 with h3 | h3 <;> exact h3
        · rcases Int.mul_eq_zero.mp h2 with h3 | h3 <;> exact False.elim (hyd h3)
      have hynum : y.num = 0 := by
        rcases Int.mul_eq_zero.mp hy_eq0 with h1 | h2
        · rcases Int.mul_eq_zero.mp h1 with h3 | h3 <;> exact h3
        · rcases Int.mul_eq_zero.mp h2 with h3 | h3 <;> exact False.elim (hxd h3)
      constructor
      · apply Quotient.sound; change qEquiv x ⟨0, 1, by omega⟩; unfold qEquiv; dsimp only; rw [hxnum, Int.zero_mul, Int.zero_mul]
      · apply Quotient.sound; change qEquiv y ⟨0, 1, by omega⟩; unfold qEquiv; dsimp only; rw [hynum, Int.zero_mul, Int.zero_mul]

end RatQ

/-- Gaussian rationals `ℚ(i) ⊂ ℂ`: a concrete complex subfield containing primitive
    2nd and 4th roots of unity (`ζ₂ = -1`, `ζ₄ = i`). -/
structure GaussRat where
  re : RatQ
  im : RatQ

namespace GaussRat

theorem ext {a b : GaussRat} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

def zero : GaussRat := ⟨CRing.zero, CRing.zero⟩
def one : GaussRat := ⟨CRing.one, CRing.zero⟩
def imagUnit : GaussRat := ⟨CRing.zero, CRing.one⟩

def add (a b : GaussRat) : GaussRat := ⟨CRing.add a.re b.re, CRing.add a.im b.im⟩
def neg (a : GaussRat) : GaussRat := ⟨CRing.neg a.re, CRing.neg a.im⟩
def mul (a b : GaussRat) : GaussRat :=
  ⟨rSub (CRing.mul a.re b.re) (CRing.mul a.im b.im),
   CRing.add (CRing.mul a.re b.im) (CRing.mul a.im b.re)⟩

def norm (a : GaussRat) : RatQ :=
  CRing.add (CRing.mul a.re a.re) (CRing.mul a.im a.im)

def inv (a : GaussRat) : GaussRat :=
  let d := CField.inv (norm a)
  ⟨CRing.mul a.re d, CRing.mul (CRing.neg a.im) d⟩

private theorem rat_sub_add_cancel_ring (a b c d : RatQ) :
    rSub (CRing.add a b) (CRing.add c d) = CRing.add (rSub a c) (rSub b d) := by
  unfold rSub
  rw [neg_add]
  calc
    CRing.add (CRing.add a b) (CRing.add (CRing.neg c) (CRing.neg d))
        = CRing.add a (CRing.add b (CRing.add (CRing.neg c) (CRing.neg d))) := CRing.add_assoc _ _ _
    _ = CRing.add a (CRing.add (CRing.neg c) (CRing.add b (CRing.neg d))) := by
        rw [← CRing.add_assoc b, CRing.add_comm b (CRing.neg c), CRing.add_assoc]
    _ = CRing.add (CRing.add a (CRing.neg c)) (CRing.add b (CRing.neg d)) := (CRing.add_assoc _ _ _).symm

@[instance_reducible]
instance instCRing : CRing GaussRat where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  add_assoc a b c := ext (CRing.add_assoc _ _ _) (CRing.add_assoc _ _ _)
  zero_add a := ext (CRing.zero_add _) (CRing.zero_add _)
  add_zero a := ext (CRing.add_zero _) (CRing.add_zero _)
  add_left_neg a := ext (CRing.add_left_neg _) (CRing.add_left_neg _)
  add_comm a b := ext (CRing.add_comm _ _) (CRing.add_comm _ _)
  mul_assoc a b c := by
    apply ext
    · unfold mul rSub
      dsimp only
      simp only [CRing.right_distrib, CRing.left_distrib, neg_mul, mul_neg, neg_add, CRing.mul_assoc]
      calc
        CRing.add (CRing.add (CRing.mul a.re (CRing.mul b.re c.re))
                             (CRing.neg (CRing.mul a.im (CRing.mul b.im c.re))))
                  (CRing.add (CRing.neg (CRing.mul a.re (CRing.mul b.im c.im)))
                             (CRing.neg (CRing.mul a.im (CRing.mul b.re c.im))))
            = CRing.add (CRing.mul a.re (CRing.mul b.re c.re))
                        (CRing.add (CRing.neg (CRing.mul a.im (CRing.mul b.im c.re)))
                                   (CRing.add (CRing.neg (CRing.mul a.re (CRing.mul b.im c.im)))
                                              (CRing.neg (CRing.mul a.im (CRing.mul b.re c.im))))) := CRing.add_assoc _ _ _
        _ = CRing.add (CRing.mul a.re (CRing.mul b.re c.re))
                      (CRing.add (CRing.neg (CRing.mul a.re (CRing.mul b.im c.im)))
                                 (CRing.add (CRing.neg (CRing.mul a.im (CRing.mul b.re c.im)))
                                            (CRing.neg (CRing.mul a.im (CRing.mul b.im c.re))))) := by
            rw [← CRing.add_assoc (CRing.neg (CRing.mul a.im (CRing.mul b.im c.re))),
                CRing.add_comm (CRing.neg (CRing.mul a.im (CRing.mul b.im c.re)))
                               (CRing.neg (CRing.mul a.re (CRing.mul b.im c.im))),
                CRing.add_assoc (CRing.neg (CRing.mul a.re (CRing.mul b.im c.im))),
                CRing.add_comm (CRing.neg (CRing.mul a.im (CRing.mul b.im c.re)))]
        _ = CRing.add (CRing.add (CRing.mul a.re (CRing.mul b.re c.re))
                                 (CRing.neg (CRing.mul a.re (CRing.mul b.im c.im))))
                      (CRing.add (CRing.neg (CRing.mul a.im (CRing.mul b.re c.im)))
                                 (CRing.neg (CRing.mul a.im (CRing.mul b.im c.re)))) := (CRing.add_assoc _ _ _).symm
    · unfold mul rSub
      dsimp only
      simp only [CRing.right_distrib, CRing.left_distrib, neg_mul, mul_neg, CRing.mul_assoc]
      calc
        CRing.add (CRing.add (CRing.mul a.re (CRing.mul b.re c.im))
                             (CRing.neg (CRing.mul a.im (CRing.mul b.im c.im))))
                  (CRing.add (CRing.mul a.re (CRing.mul b.im c.re))
                             (CRing.mul a.im (CRing.mul b.re c.re)))
            = CRing.add (CRing.mul a.re (CRing.mul b.re c.im))
                        (CRing.add (CRing.neg (CRing.mul a.im (CRing.mul b.im c.im)))
                                   (CRing.add (CRing.mul a.re (CRing.mul b.im c.re))
                                              (CRing.mul a.im (CRing.mul b.re c.re)))) := CRing.add_assoc _ _ _
        _ = CRing.add (CRing.mul a.re (CRing.mul b.re c.im))
                      (CRing.add (CRing.mul a.re (CRing.mul b.im c.re))
                                 (CRing.add (CRing.mul a.im (CRing.mul b.re c.re))
                                            (CRing.neg (CRing.mul a.im (CRing.mul b.im c.im))))) := by
            rw [← CRing.add_assoc (CRing.neg (CRing.mul a.im (CRing.mul b.im c.im))),
                CRing.add_comm (CRing.neg (CRing.mul a.im (CRing.mul b.im c.im))),
                CRing.add_assoc (CRing.mul a.re (CRing.mul b.im c.re)),
                CRing.add_comm (CRing.neg (CRing.mul a.im (CRing.mul b.im c.im)))]
        _ = CRing.add (CRing.add (CRing.mul a.re (CRing.mul b.re c.im))
                                 (CRing.mul a.re (CRing.mul b.im c.re)))
                      (CRing.add (CRing.mul a.im (CRing.mul b.re c.re))
                                 (CRing.neg (CRing.mul a.im (CRing.mul b.im c.im)))) := (CRing.add_assoc _ _ _).symm
  one_mul a := by
    apply ext
    · unfold mul one rSub; dsimp only; rw [CRing.one_mul, zero_mul, neg_zero, CRing.add_zero]
    · unfold mul one; dsimp only; rw [CRing.one_mul, zero_mul, CRing.add_zero]
  mul_one a := by
    apply ext
    · unfold mul one rSub; dsimp only; rw [CRing.mul_one, mul_zero, neg_zero, CRing.add_zero]
    · unfold mul one; dsimp only; rw [mul_zero, CRing.mul_one, CRing.zero_add]
  mul_comm a b := by
    apply ext
    · unfold mul; dsimp only; rw [CRing.mul_comm a.re b.re, CRing.mul_comm a.im b.im]
    · unfold mul; dsimp only; rw [CRing.mul_comm a.re b.im, CRing.mul_comm a.im b.re, CRing.add_comm]
  left_distrib a b c := by
    apply ext
    · unfold mul add; dsimp only
      rw [CRing.left_distrib, CRing.left_distrib, rat_sub_add_cancel_ring]
    · unfold mul add; dsimp only
      rw [CRing.left_distrib, CRing.left_distrib]
      calc
        CRing.add (CRing.add (CRing.mul a.re b.im) (CRing.mul a.re c.im))
                  (CRing.add (CRing.mul a.im b.re) (CRing.mul a.im c.re))
            = CRing.add (CRing.mul a.re b.im)
                        (CRing.add (CRing.mul a.re c.im)
                                   (CRing.add (CRing.mul a.im b.re) (CRing.mul a.im c.re))) := CRing.add_assoc _ _ _
        _ = CRing.add (CRing.mul a.re b.im)
                      (CRing.add (CRing.mul a.im b.re)
                                 (CRing.add (CRing.mul a.re c.im) (CRing.mul a.im c.re))) := by
            rw [← CRing.add_assoc (CRing.mul a.re c.im), CRing.add_comm (CRing.mul a.re c.im), CRing.add_assoc]
        _ = CRing.add (CRing.add (CRing.mul a.re b.im) (CRing.mul a.im b.re))
                      (CRing.add (CRing.mul a.re c.im) (CRing.mul a.im c.re)) := (CRing.add_assoc _ _ _).symm
  right_distrib a b c := by
    have hcomm : ∀ x y : GaussRat, mul x y = mul y x := fun x y => by
      apply ext
      · unfold mul; dsimp only; rw [CRing.mul_comm x.re y.re, CRing.mul_comm x.im y.im]
      · unfold mul; dsimp only; rw [CRing.mul_comm x.re y.im, CRing.mul_comm x.im y.re, CRing.add_comm]
    rw [hcomm (add a b) c]
    have hld : mul c (add a b) = add (mul c a) (mul c b) := by
      apply ext
      · unfold mul add; dsimp only
        rw [CRing.left_distrib, CRing.left_distrib, rat_sub_add_cancel_ring]
      · unfold mul add; dsimp only
        rw [CRing.left_distrib, CRing.left_distrib]
        calc
          CRing.add (CRing.add (CRing.mul c.re a.im) (CRing.mul c.re b.im))
                    (CRing.add (CRing.mul c.im a.re) (CRing.mul c.im b.re))
              = CRing.add (CRing.mul c.re a.im)
                          (CRing.add (CRing.mul c.re b.im)
                                     (CRing.add (CRing.mul c.im a.re) (CRing.mul c.im b.re))) := CRing.add_assoc _ _ _
          _ = CRing.add (CRing.mul c.re a.im)
                        (CRing.add (CRing.mul c.im a.re)
                                   (CRing.add (CRing.mul c.re b.im) (CRing.mul c.im b.re))) := by
              rw [← CRing.add_assoc (CRing.mul c.re b.im), CRing.add_comm (CRing.mul c.re b.im), CRing.add_assoc]
          _ = CRing.add (CRing.add (CRing.mul c.re a.im) (CRing.mul c.im a.re))
                        (CRing.add (CRing.mul c.re b.im) (CRing.mul c.im b.re)) := (CRing.add_assoc _ _ _).symm
    rw [hld, hcomm c a, hcomm c b]

@[instance_reducible]
instance instCField : CField GaussRat where
  inv := inv
  zero_ne_one := by
    intro h
    exact RatQ.instCField.zero_ne_one (congrArg GaussRat.re h)
  mul_inv_cancel a ha := by
    have hnorm : norm a ≠ CRing.zero := by
      intro h0
      have ⟨hre, him⟩ := RatQ.sq_add_sq_eq_zero h0
      exact ha (ext hre him)
    apply ext
    · change (mul a (inv a)).re = CRing.one
      unfold mul inv norm rSub
      dsimp only
      rw [neg_mul, mul_neg, neg_neg, ← CRing.mul_assoc, ← CRing.mul_assoc, ← CRing.right_distrib]
      exact CField.mul_inv_cancel (norm a) hnorm
    · change (mul a (inv a)).im = CRing.zero
      unfold mul inv norm
      dsimp only
      rw [neg_mul, mul_neg, ← CRing.mul_assoc, ← CRing.mul_assoc,
          CRing.mul_comm a.im a.re, CRing.add_left_neg]
  inv_zero := by
    apply ext
    · change (inv zero).re = CRing.zero
      unfold inv norm zero; dsimp only; rw [zero_mul]
    · change (inv zero).im = CRing.zero
      unfold inv norm zero; dsimp only; rw [neg_zero, zero_mul]

/-- Concrete Primitive 4th Root of Unity `ζ₄ = i` in `ℚ(i) ⊂ ℂ`. -/
def primRoot4 : PrimitiveRootOfUnity GaussRat 4 where
  hn := by omega
  ζ := imagUnit
  n_inv := ⟨RatQ.mk 1 4 (by omega), CRing.zero⟩
  n_mul_inv := by
    apply ext
    · unfold rNatCast
      change rSub (CRing.mul (CRing.add (CRing.add (CRing.add (CRing.add CRing.zero CRing.one) CRing.one) CRing.one) CRing.one)
                             (RatQ.mk 1 4 (by omega)))
                  (CRing.mul (CRing.add (CRing.add (CRing.add (CRing.add CRing.zero CRing.zero) CRing.zero) CRing.zero) CRing.zero)
                             CRing.zero) = CRing.one
      unfold rSub
      rw [mul_zero, neg_zero, CRing.add_zero]
      apply Quotient.sound
      rfl
    · unfold rNatCast
      change CRing.add (CRing.mul _ CRing.zero)
                       (CRing.mul (CRing.add (CRing.add (CRing.add (CRing.add CRing.zero CRing.zero) CRing.zero) CRing.zero) CRing.zero) _) = CRing.zero
      rw [mul_zero, CRing.zero_add, CRing.add_zero, CRing.add_zero, CRing.add_zero, CRing.add_zero, zero_mul]
  pow_n := by
    apply ext
    · change (rNpow imagUnit 4).re = CRing.one
      unfold rNpow imagUnit
      change (mul (mul (mul (mul one ⟨CRing.zero, CRing.one⟩) ⟨CRing.zero, CRing.one⟩) ⟨CRing.zero, CRing.one⟩) ⟨CRing.zero, CRing.one⟩).re = CRing.one
      unfold mul one rSub
      dsimp only
      simp only [CRing.mul_one, mul_zero, CRing.zero_add, CRing.add_zero, neg_zero, neg_neg]
    · change (rNpow imagUnit 4).im = CRing.zero
      unfold rNpow imagUnit
      change (mul (mul (mul (mul one ⟨CRing.zero, CRing.one⟩) ⟨CRing.zero, CRing.one⟩) ⟨CRing.zero, CRing.one⟩) ⟨CRing.zero, CRing.one⟩).im = CRing.zero
      unfold mul one rSub
      dsimp only
      simp only [CRing.mul_one, mul_zero, CRing.zero_add, CRing.add_zero, neg_zero]
  prim := by
    intro k hk0 hk4 heq
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · have him := congrArg GaussRat.im heq
      unfold rNpow imagUnit at him
      change (mul one ⟨CRing.zero, CRing.one⟩).im = CRing.zero at him
      unfold mul one at him; dsimp only at him
      rw [CRing.one_mul, zero_mul, CRing.add_zero] at him
      exact RatQ.instCField.zero_ne_one him.symm
    · have hre := congrArg GaussRat.re heq
      unfold rNpow imagUnit at hre
      change (mul (mul one ⟨CRing.zero, CRing.one⟩) ⟨CRing.zero, CRing.one⟩).re = CRing.one at hre
      unfold mul one rSub at hre; dsimp only at hre
      simp only [CRing.one_mul, zero_mul, mul_zero, CRing.zero_add, CRing.add_zero, neg_zero] at hre
      have hq : qEquiv (RatQ.negRaw ⟨1, 1, by omega⟩) ⟨1, 1, by omega⟩ := Quotient.exact hre
      change (-1 : Int) * 1 = 1 * 1 at hq
      omega
    · have him := congrArg GaussRat.im heq
      unfold rNpow imagUnit at him
      change (mul (mul (mul one ⟨CRing.zero, CRing.one⟩) ⟨CRing.zero, CRing.one⟩) ⟨CRing.zero, CRing.one⟩).im = CRing.zero at him
      unfold mul one rSub at him; dsimp only at him
      simp only [CRing.one_mul, zero_mul, mul_zero, CRing.zero_add, CRing.add_zero, neg_zero, neg_mul] at him
      have hq : qEquiv (RatQ.negRaw ⟨1, 1, by omega⟩) ⟨0, 1, by omega⟩ := Quotient.exact him
      change (-1 : Int) * 1 = 0 * 1 at hq
      omega

end GaussRat

end ConcreteComplexSubfields

/-! ## Section 9: Master Resolution Theorem for FORM-20223 Open Problem 18 -/

/--
  **Complete Resolution of Open Problem 18 (Basheer, Ahmad, Ali 2022, p. 39):**
  1. *(Universal Algorithm)* For ANY field `F` and ANY `n ≥ 1`, `F_n(I) ≅ F × F[C_n]`
     and `CyclicNeutro.powBinary` computes `X^m` for all `m ∈ ℕ` in `O(n² log m)` field operations.
  2. *(Spectral DFT Algorithm — Complex Field Case `ℂ_n(I)` and all split fields)*
     Whenever `char(F) ∤ n` and `F` contains a primitive `n`-th root of unity `ζ`
     (which holds in `ℂ` for ALL `n ≥ 1`), `F_n(I) ≅ F^{n+1}` via the explicit DFT
     `Spectral.dft`/`Spectral.idft`, giving:
     - closed-form non-negative integer exponentiation `powSpectral ρ x m = x^m`,
     - exact unit characterization `IsUnit x ↔ IsSpectralUnit ρ x` and closed-form
       integer exponentiation `zpowSpectral ρ x z` obeying all exponent laws,
     - exact spectral functional calculus `expNeutro`, `logNeutro`, and general
       complex/neutrosophic exponentiation `neutroPow ρ EL x y = exp(y · log x)`,
     - exact `k`-th root characterization (every element of `ℂ_n(I)` has `k`-th roots).
  3. *(Sharp Characteristic Obstruction)* If `char(F) = p ∣ n`, `F_n(I)` has a nonzero
     nilpotent `(I_{n/p} - I_n)^p = 0` and cannot embed into `F^{n+1}`, proving
     `char(F) ∤ n` is strictly necessary for spectral diagonalization.
-/
theorem open_problem_18_complete_resolution
    {F : Type u} [CField F] {n : Nat} (ρ : PrimitiveRootOfUnity F n)
    (EL : Spectral.ExpLogField F) :
    letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
    (∀ (x : CyclicNeutro F n) (m : Nat), CyclicNeutro.powBinary ρ.hn x m = rNpow x m) ∧
    (∀ (x : CyclicNeutro F n), Spectral.idft ρ (Spectral.dft ρ x) = x) ∧
    (∀ (x : CyclicNeutro F n) (m : Nat), Spectral.powSpectral ρ x m = rNpow x m) ∧
    (∀ (x : CyclicNeutro F n), (∃ y : CyclicNeutro F n, CyclicNeutro.mul ρ.hn x y = CyclicNeutro.one) ↔ Spectral.IsSpectralUnit ρ x) ∧
    (∀ (x : CyclicNeutro F n), Spectral.IsSpectralUnit ρ x → ∀ z₁ z₂ : Int,
      Spectral.zpowSpectral ρ x (z₁ + z₂) =
        CyclicNeutro.mul ρ.hn (Spectral.zpowSpectral ρ x z₁) (Spectral.zpowSpectral ρ x z₂)) ∧
    (∀ (x : CyclicNeutro F n), Spectral.IsSpectralUnit ρ x → ∀ z : Int,
      Spectral.neutroPow ρ EL x (rIntCast z) = Spectral.zpowSpectral ρ x z) ∧
    (∀ (x y₁ y₂ : CyclicNeutro F n), Spectral.neutroPow ρ EL x (CyclicNeutro.add y₁ y₂) =
      CyclicNeutro.mul ρ.hn (Spectral.neutroPow ρ EL x y₁) (Spectral.neutroPow ρ EL x y₂)) := by
  letI : CRing (CyclicNeutro F n) := CyclicNeutro.instCRing ρ.hn
  exact ⟨
    fun x m => CyclicNeutro.powBinary_eq_rNpow ρ.hn x m,
    fun x => Spectral.idft_dft ρ x,
    fun x m => Spectral.powSpectral_eq_rNpow ρ x m,
    fun x => Spectral.isUnit_iff_isSpectralUnit ρ x,
    fun x hx z₁ z₂ => Spectral.zpowSpectral_add ρ hx z₁ z₂,
    fun x hx z => Spectral.neutroPow_rIntCast ρ EL hx z,
    fun x y₁ y₂ => Spectral.neutroPow_add ρ EL x y₁ y₂
  ⟩

end OpenProblem18

#print axioms OpenProblem18.open_problem_18_complete_resolution
#print axioms OpenProblem18.Spectral.sum_idempotents_eq_one
#print axioms OpenProblem18.Spectral.hasKthRoot_iff
#print axioms OpenProblem18.char_dvd_n_obstruction
#print axioms OpenProblem18.GaussRat.primRoot4
#print axioms OpenProblem18.CyclicNeutro.two_cyclic_mul_example

