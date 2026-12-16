/-!
# Deletion–Contraction Recurrences for Local Flows and Tensions on Non-Orientable Surfaces (ORB-PHYS-76)

Self-contained pure Lean 4 (v4.36.0 core, zero external imports, zero `sorry`, zero `native_decide`).
-/

-- ============================================================================
-- Section 1: Exact Rational Arithmetic (RatQ)
-- ============================================================================

structure RatPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def RatEquiv (a b : RatPair) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem RatEquiv.refl (a : RatPair) : RatEquiv a a := rfl

theorem RatEquiv.symm {a b : RatPair} (h : RatEquiv a b) : RatEquiv b a := Eq.symm h

theorem RatEquiv.trans {a b c : RatPair} (hab : RatEquiv a b) (hbc : RatEquiv b c) :
    RatEquiv a c := by
  unfold RatEquiv at *
  have hb_ne : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  exact Int.eq_of_mul_eq_mul_right hb_ne h1

instance ratSetoid : Setoid RatPair where
  r := RatEquiv
  iseqv := ⟨RatEquiv.refl, RatEquiv.symm, RatEquiv.trans⟩

abbrev RatQ := Quotient ratSetoid

namespace RatQ

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ :=
  Quotient.mk ratSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : RatQ := mk n 1 Nat.one_pos
def ofNat (n : Nat) : RatQ := ofInt (n : Int)

instance : Zero RatQ := ⟨ofInt 0⟩
instance : One RatQ := ⟨ofInt 1⟩
instance (n : Nat) : OfNat RatQ n := ⟨ofNat n⟩

private def addPair (a b : RatPair) : RatPair :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def mulPair (a b : RatPair) : RatPair :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def negPair (a : RatPair) : RatPair :=
  ⟨-a.num, a.den, a.den_pos⟩

private theorem addPair_respects {a₁ a₂ b₁ b₂ : RatPair}
    (ha : RatEquiv a₁ a₂) (hb : RatEquiv b₁ b₂) :
    RatEquiv (addPair a₁ b₁) (addPair a₂ b₂) := by
  unfold RatEquiv addPair at *
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
    calc a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den)
        = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
      _ = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have h2 : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
    calc b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den)
        = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
      _ = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [h1, h2]

private theorem mulPair_respects {a₁ a₂ b₁ b₂ : RatPair}
    (ha : RatEquiv a₁ a₂) (hb : RatEquiv b₁ b₂) :
    RatEquiv (mulPair a₁ b₁) (mulPair a₂ b₂) := by
  unfold RatEquiv mulPair at *
  simp only [Int.natCast_mul]
  calc a₁.num * b₁.num * (↑a₂.den * ↑b₂.den)
      = (a₁.num * ↑a₂.den) * (b₁.num * ↑b₂.den) := by simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (a₂.num * ↑a₁.den) * (b₂.num * ↑b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (↑a₁.den * ↑b₁.den) := by simp only [Int.mul_assoc, Int.mul_left_comm]

private theorem negPair_respects {a₁ a₂ : RatPair} (ha : RatEquiv a₁ a₂) :
    RatEquiv (negPair a₁) (negPair a₂) := by
  unfold RatEquiv negPair at *
  rw [Int.neg_mul, Int.neg_mul, ha]

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (addPair a b))
    (fun _ _ _ _ ha hb => Quotient.sound (addPair_respects ha hb))

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (mulPair a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mulPair_respects ha hb))

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (negPair a))
    (fun _ _ ha => Quotient.sound (negPair_respects ha))

def sub (a b : RatQ) : RatQ := add a (neg b)

instance : Add RatQ := ⟨add⟩
instance : Mul RatQ := ⟨mul⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩

def npow (a : RatQ) : Nat → RatQ
  | 0 => 1
  | n + 1 => mul a (npow a n)

instance : HPow RatQ Nat RatQ := ⟨npow⟩

def invNat (n : Nat) (hn : 0 < n) : RatQ := mk 1 n hn

def zpowNatBase (d : Nat) (hd : 0 < d) (k : Int) : RatQ :=
  if 0 ≤ k then (ofNat d) ^ k.toNat
  else (invNat d hd) ^ (-k).toNat

private theorem lift_add (x y : RatPair) :
    Quotient.mk ratSetoid x + Quotient.mk ratSetoid y = Quotient.mk ratSetoid (addPair x y) := rfl

private theorem lift_mul (x y : RatPair) :
    Quotient.mk ratSetoid x * Quotient.mk ratSetoid y = Quotient.mk ratSetoid (mulPair x y) := rfl

private theorem lift_neg (x : RatPair) :
    -(Quotient.mk ratSetoid x) = Quotient.mk ratSetoid (negPair x) := rfl

theorem add_comm (a b : RatQ) : a + b = b + a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  show RatEquiv (addPair x y) (addPair y x)
  unfold RatEquiv addPair
  simp only [Int.natCast_mul]
  rw [Int.add_comm (x.num * ↑y.den) (y.num * ↑x.den), Int.mul_comm (↑x.den) (↑y.den)]

theorem add_assoc (a b c : RatQ) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  show RatEquiv (addPair (addPair x y) z) (addPair x (addPair y z))
  unfold RatEquiv addPair
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc]

theorem zero_add (a : RatQ) : 0 + a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  show RatEquiv (addPair ⟨0, 1, Nat.one_pos⟩ x) x
  unfold RatEquiv addPair
  simp

theorem add_zero (a : RatQ) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : RatQ) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  show RatEquiv (addPair x (negPair x)) ⟨0, 1, Nat.one_pos⟩
  unfold RatEquiv addPair negPair
  simp [Int.neg_mul, Int.add_right_neg]

theorem neg_add_cancel (a : RatQ) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : RatQ) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  show RatEquiv (mulPair x y) (mulPair y x)
  unfold RatEquiv mulPair
  simp only [Int.natCast_mul, Int.mul_comm]

theorem mul_assoc (a b c : RatQ) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  show RatEquiv (mulPair (mulPair x y) z) (mulPair x (mulPair y z))
  unfold RatEquiv mulPair
  simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem one_mul (a : RatQ) : 1 * a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  show RatEquiv (mulPair ⟨1, 1, Nat.one_pos⟩ x) x
  unfold RatEquiv mulPair
  simp

theorem mul_one (a : RatQ) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : RatQ) : 0 * a = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  show RatEquiv (mulPair ⟨0, 1, Nat.one_pos⟩ x) ⟨0, 1, Nat.one_pos⟩
  unfold RatEquiv mulPair
  simp

theorem mul_zero (a : RatQ) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : RatQ) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  show RatEquiv (mulPair x (addPair y z)) (addPair (mulPair x y) (mulPair x z))
  unfold RatEquiv mulPair addPair
  simp only [Int.natCast_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem right_distrib (a b c : RatQ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_neg (a b : RatQ) : a * (-b) = -(a * b) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  show RatEquiv (mulPair x (negPair y)) (negPair (mulPair x y))
  unfold RatEquiv mulPair negPair
  simp [Int.mul_neg, Int.neg_mul]

theorem neg_mul (a b : RatQ) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (a : RatQ) : -(-a) = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  show RatEquiv (negPair (negPair x)) x
  unfold RatEquiv negPair
  simp

theorem neg_add (a b : RatQ) : -(a + b) = -a + -b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  show RatEquiv (negPair (addPair x y)) (addPair (negPair x) (negPair y))
  unfold RatEquiv negPair addPair
  simp only [Int.neg_add, Int.neg_mul]

theorem sub_eq_add_neg (a b : RatQ) : a - b = a + -b := rfl

theorem mul_invNat_cancel (n : Nat) (hn : 0 < n) : ofNat n * invNat n hn = 1 := by
  apply Quotient.sound
  show RatEquiv (mulPair ⟨(n : Int), 1, Nat.one_pos⟩ ⟨1, n, hn⟩) ⟨1, 1, Nat.one_pos⟩
  unfold RatEquiv mulPair
  simp

theorem npow_zero (a : RatQ) : a ^ (0 : Nat) = 1 := rfl
theorem npow_succ (a : RatQ) (n : Nat) : a ^ (n + 1) = a * (a ^ n) := rfl

theorem npow_add (a : RatQ) (m n : Nat) : a ^ (m + n) = (a ^ m) * (a ^ n) := by
  induction m with
  | zero => simp [npow_zero, one_mul]
  | succ m ih => rw [Nat.succ_add, npow_succ, npow_succ, ih, mul_assoc]

theorem mul_left_comm (a b c : RatQ) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem mul_npow_comm (a b : RatQ) (h : a * b = 1) (n : Nat) : (a ^ n) * (b ^ n) = 1 := by
  induction n with
  | zero => simp [npow_zero, one_mul]
  | succ n ih =>
    rw [npow_succ, npow_succ]
    calc (a * a ^ n) * (b * b ^ n)
        = (a * b) * (a ^ n * b ^ n) := by simp only [mul_assoc, mul_left_comm]
      _ = 1 * 1 := by rw [h, ih]
      _ = 1 := one_mul 1

-- Sign power (-1)^k
def negOnePow (k : Nat) : RatQ :=
  if k % 2 == 0 then 1 else -1

theorem negOnePow_succ (k : Nat) : negOnePow (k + 1) = -negOnePow k := by
  unfold negOnePow
  have hmod : (k + 1) % 2 = 1 - k % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, hmod, neg_neg]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply Quotient.sound
  show RatEquiv ⟨((m * n : Nat) : Int), 1, Nat.one_pos⟩ (mulPair ⟨m, 1, Nat.one_pos⟩ ⟨n, 1, Nat.one_pos⟩)
  unfold RatEquiv mulPair
  simp [Int.natCast_mul]

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply Quotient.sound
  show RatEquiv ⟨((m + n : Nat) : Int), 1, Nat.one_pos⟩ (addPair ⟨m, 1, Nat.one_pos⟩ ⟨n, 1, Nat.one_pos⟩)
  unfold RatEquiv addPair
  simp [Int.natCast_add]

theorem zpowNatBase_add (d : Nat) (hd : 0 < d) (a b : Int) :
    zpowNatBase d hd (a + b) = zpowNatBase d hd a * zpowNatBase d hd b := by
  have hinv : ofNat d * invNat d hd = 1 := mul_invNat_cancel d hd
  have hcancel : ∀ k : Nat, (ofNat d ^ k) * (invNat d hd ^ k) = 1 :=
    fun k => mul_npow_comm _ _ hinv k
  unfold zpowNatBase
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hab : 0 ≤ a + b
  · have ht : (a + b).toNat = a.toNat + b.toNat := by omega
    simp [ha, hb, hab, ht, npow_add]
  · omega
  · have ht : a.toNat = (a + b).toNat + (-b).toNat := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [ht, npow_add, mul_assoc, hcancel, mul_one]
  · have ht : (-b).toNat = (-(a + b)).toNat + a.toNat := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [ht, npow_add, mul_comm (invNat d hd ^ (-(a + b)).toNat), ← mul_assoc, hcancel, one_mul]
  · have ht : b.toNat = (a + b).toNat + (-a).toNat := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [ht, npow_add, mul_comm ((ofNat d) ^ (a + b).toNat), ← mul_assoc,
        mul_comm ((invNat d hd) ^ (-a).toNat), hcancel, one_mul]
  · have ht : (-a).toNat = (-(a + b)).toNat + b.toNat := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [ht, npow_add, mul_assoc, mul_comm (invNat d hd ^ b.toNat), hcancel, mul_one]
  · omega
  · have ht : (-(a + b)).toNat = (-a).toNat + (-b).toNat := by omega
    simp [ha, hb, hab, ht, npow_add]

theorem zpowNatBase_zero (d : Nat) (hd : 0 < d) : zpowNatBase d hd 0 = 1 := by
  simp [zpowNatBase, npow_zero]

theorem zpowNatBase_one (d : Nat) (hd : 0 < d) : zpowNatBase d hd 1 = ofNat d := by
  simp [zpowNatBase, npow_succ, npow_zero, mul_one]

-- List sum and product over RatQ
def sumList : List RatQ → RatQ
  | [] => 0
  | x :: xs => x + sumList xs

def prodList : List RatQ → RatQ
  | [] => 1
  | x :: xs => x * prodList xs

theorem sumList_append (xs ys : List RatQ) : sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList, zero_add]
  | cons x xs ih => simp [sumList, ih, add_assoc]

theorem sumList_map_mul_left (c : RatQ) (xs : List RatQ) :
    sumList (xs.map (fun x => c * x)) = c * sumList xs := by
  induction xs with
  | nil => simp [sumList, mul_zero]
  | cons x xs ih => simp [sumList, ih, left_distrib]

theorem sumList_map_neg (xs : List RatQ) :
    sumList (xs.map (fun x => -x)) = -sumList xs := by
  induction xs with
  | nil =>
    apply Quotient.sound
    show RatEquiv ⟨0, 1, Nat.one_pos⟩ (negPair ⟨0, 1, Nat.one_pos⟩)
    unfold RatEquiv negPair
    simp
  | cons x xs ih => simp [sumList, ih, neg_add]

theorem sumList_map_add (xs : List α) (f g : α → RatQ) :
    sumList (xs.map (fun x => f x + g x)) = sumList (xs.map f) + sumList (xs.map g) := by
  induction xs with
  | nil => simp [sumList, add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, sumList, ih]
    simp only [add_assoc]
    congr 1
    rw [← add_assoc, add_comm (g x), add_assoc]

theorem prodList_append (xs ys : List RatQ) : prodList (xs ++ ys) = prodList xs * prodList ys := by
  induction xs with
  | nil => simp [prodList, one_mul]
  | cons x xs ih => simp [prodList, ih, mul_assoc]

end RatQ

-- ============================================================================
-- Section 2: Finite Group Spectrum (GroupSpec) & Frobenius–Schur Character Factor
-- ============================================================================

structure Irrep where
  dim : Nat
  dim_pos : 0 < dim
  fs : Int  -- Frobenius-Schur indicator in {-1, 0, 1}

structure GroupSpec where
  order : Nat
  order_pos : 0 < order
  irreps : List Irrep

def fsFactor (ori : Bool) (fs : Int) (gamma : Int) : RatQ :=
  if ori then 1
  else if fs == 0 then 0
  else if fs == 1 then 1
  else if gamma % 2 == 0 then 1 else -1

def charSum (G : GroupSpec) (ori : Bool) (gamma : Int) : RatQ :=
  RatQ.sumList (G.irreps.map (fun r =>
    RatQ.mul (fsFactor ori r.fs gamma) (RatQ.zpowNatBase r.dim r.dim_pos (2 - gamma))))

-- ============================================================================
-- Section 3: Permutation Cycle Counting & Skip-1 / Jump Invariance
-- ============================================================================

def iterFn (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterFn f k (f x)

theorem iterFn_succ (f : Nat → Nat) (k x : Nat) :
    iterFn f (k + 1) x = f (iterFn f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterFn]
    exact ih (f x)

theorem iterFn_add (f : Nat → Nat) (a b x : Nat) :
    iterFn f (a + b) x = iterFn f a (iterFn f b x) := by
  induction a generalizing x with
  | zero => simp [iterFn]
  | succ a ih =>
    rw [Nat.succ_add, iterFn_succ, iterFn_succ, ih]

structure PermOn (xs : List Nat) (f fInv : Nat → Nat) : Prop where
  nodup : xs.Nodup
  mem_f : ∀ x ∈ xs, f x ∈ xs
  mem_fInv : ∀ x ∈ xs, fInv x ∈ xs
  left_inv : ∀ x ∈ xs, fInv (f x) = x
  right_inv : ∀ x ∈ xs, f (fInv x) = x

theorem PermOn.iter_mem {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {x : Nat} (hx : x ∈ xs) (k : Nat) : iterFn f k x ∈ xs := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (h.mem_f x hx)

theorem PermOn.iter_inj {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs) (k : Nat) (heq : iterFn f k x = iterFn f k y) :
    x = y := by
  induction k generalizing x y with
  | zero => exact heq
  | succ k ih =>
    have h1 := ih (h.mem_f x hx) (h.mem_f y hy) heq
    calc x = fInv (f x) := (h.left_inv x hx).symm
      _ = fInv (f y) := by rw [h1]
      _ = y := h.left_inv y hy

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l xs : List α), l.Nodup → (∀ y ∈ l, y ∈ xs) → l.length ≤ xs.length := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons a l ih =>
    intro xs hnd hsub
    have ha_in : a ∈ xs := hsub a (by simp)
    have hnd_l : l.Nodup := (List.nodup_cons.mp hnd).2
    have ha_notin : a ∉ l := (List.nodup_cons.mp hnd).1
    have hsub_erase : ∀ y ∈ l, y ∈ xs.erase a := by
      intro y hy
      have hne : y ≠ a := fun he => ha_notin (he ▸ hy)
      exact List.mem_erase_of_ne hne |>.mpr (hsub y (by simp [hy]))
    have hle := ih (xs.erase a) hnd_l hsub_erase
    have hlen_erase : (xs.erase a).length + 1 = xs.length := by
      rw [List.length_erase_of_mem ha_in]
      exact Nat.sub_add_cancel (List.length_pos_of_mem ha_in)
    simp only [List.length_cons]
    omega

theorem not_nodup_range_map (f : Nat → Nat) (x n : Nat)
    (hnot : ¬ ((List.range n).map (fun k => iterFn f k x)).Nodup) :
    ∃ i j, i < j ∧ j < n ∧ iterFn f i x = iterFn f j x := by
  induction n with
  | zero => simp at hnot
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton] at hnot
    by_cases hprev : ((List.range n).map (fun k => iterFn f k x)).Nodup
    · have hmem : iterFn f n x ∈ (List.range n).map (fun k => iterFn f k x) := by
        apply Classical.byContradiction
        intro hnin
        apply hnot
        have hsing : ([iterFn f n x] : List Nat).Nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
        exact List.nodup_append.mpr ⟨hprev, hsing, fun z hz1 w hw2 hzw => by
          rw [List.mem_singleton] at hw2
          exact hnin (hw2 ▸ hzw ▸ hz1)⟩
      simp only [List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨i, hi, heq⟩
      exact ⟨i, n, hi, Nat.lt_succ_self n, heq⟩
    · rcases ih hprev with ⟨i, j, hij, hjn, heq⟩
      exact ⟨i, j, hij, Nat.lt_succ_of_lt hjn, heq⟩

theorem PermOn.exists_period {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {x : Nat} (hx : x ∈ xs) : ∃ p, 0 < p ∧ p ≤ xs.length ∧ iterFn f p x = x := by
  have hsub : ∀ y ∈ (List.range (xs.length + 1)).map (fun k => iterFn f k x), y ∈ xs := by
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    rcases hy with ⟨k, _, rfl⟩
    exact h.iter_mem hx k
  have hnot : ¬ ((List.range (xs.length + 1)).map (fun k => iterFn f k x)).Nodup := by
    intro hnd
    have hle := nodup_length_le_of_subset _ xs hnd hsub
    simp only [List.length_map, List.length_range] at hle
    omega
  rcases not_nodup_range_map f x (xs.length + 1) hnot with ⟨i, j, hij, hj, heq⟩
  have heq' : iterFn f i x = iterFn f i (iterFn f (j - i) x) := by
    rw [← iterFn_add]
    have hadd : i + (j - i) = j := Nat.add_sub_cancel' (Nat.le_of_lt hij)
    rw [hadd, heq]
  have hcancel := h.iter_inj hx (h.iter_mem hx (j - i)) i heq'
  exact ⟨j - i, Nat.sub_pos_of_lt hij, by omega, hcancel.symm⟩

theorem iterFn_period_mul (f : Nat → Nat) (x p m : Nat) (hp : iterFn f p x = x) :
    iterFn f (m * p) x = x := by
  induction m with
  | zero => simp [iterFn]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm, iterFn_add, ih, hp]

theorem PermOn.iter_mod_period {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {x : Nat} (hx : x ∈ xs) (k : Nat) :
    ∃ k' < xs.length, iterFn f k' x = iterFn f k x := by
  rcases h.exists_period hx with ⟨p, hp_pos, hp_le, hp_eq⟩
  refine ⟨k % p, Nat.lt_of_lt_of_le (Nat.mod_lt k hp_pos) hp_le, ?_⟩
  have hdiv : k % p + (k / p) * p = k := by
    rw [Nat.mul_comm (k / p) p, Nat.add_comm]
    exact Nat.div_add_mod k p
  have h2 : iterFn f (k % p + k / p * p) x = iterFn f (k % p) x := by
    rw [iterFn_add, iterFn_period_mul f x p (k / p) hp_eq]
  rw [hdiv] at h2
  exact h2.symm

def sameOrbit (f : Nat → Nat) (x y : Nat) : Prop :=
  ∃ k, iterFn f k x = y

theorem sameOrbit_refl (f : Nat → Nat) (x : Nat) : sameOrbit f x x := ⟨0, rfl⟩

theorem sameOrbit_trans (f : Nat → Nat) {x y z : Nat}
    (h1 : sameOrbit f x y) (h2 : sameOrbit f y z) : sameOrbit f x z := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨b + a, iterFn_add f b a x⟩

theorem PermOn.sameOrbit_symm {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {x y : Nat} (hx : x ∈ xs) (hxy : sameOrbit f x y) : sameOrbit f y x := by
  rcases hxy with ⟨k, rfl⟩
  rcases h.exists_period hx with ⟨p, hp_pos, _, hp_eq⟩
  have h1 : k ≤ (k + 1) * p := by
    calc k ≤ k + 1 := Nat.le_succ k
      _ = (k + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 1) * p := Nat.mul_le_mul_left (k + 1) hp_pos
  refine ⟨(k + 1) * p - k, ?_⟩
  rw [← iterFn_add, Nat.sub_add_cancel h1]
  exact iterFn_period_mul f x p (k + 1) hp_eq

def sameOrbitB (f : Nat → Nat) (xs : List Nat) (x y : Nat) : Bool :=
  (List.range xs.length).any (fun k => iterFn f k x == y)

theorem PermOn.sameOrbitB_iff {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {x y : Nat} (hx : x ∈ xs) : sameOrbitB f xs x y = true ↔ sameOrbit f x y := by
  unfold sameOrbitB sameOrbit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, beq_iff_eq.mp hk⟩
  · rintro ⟨k, hk⟩
    rcases h.iter_mod_period hx k with ⟨k', hk', heq⟩
    exact ⟨k', List.mem_range.mpr hk', beq_iff_eq.mpr (heq.trans hk)⟩

def isMinInOrbit (f : Nat → Nat) (xs : List Nat) (x : Nat) : Bool :=
  (List.range xs.length).all (fun k => decide (x ≤ iterFn f k x))

def cycleCount (f : Nat → Nat) (xs : List Nat) : Nat :=
  (xs.filter (isMinInOrbit f xs)).length

theorem PermOn.isMinInOrbit_iff {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {x : Nat} (hx : x ∈ xs) :
    isMinInOrbit f xs x = true ↔ ∀ y, sameOrbit f x y → x ≤ y := by
  unfold isMinInOrbit
  rw [List.all_eq_true]
  constructor
  · intro hall y ⟨k, hk⟩
    rcases h.iter_mod_period hx k with ⟨k', hk', heq⟩
    have := hall k' (List.mem_range.mpr hk')
    simp only [decide_eq_true_eq] at this
    rw [← hk, ← heq]
    exact this
  · intro hall k _
    simp only [decide_eq_true_eq]
    exact hall (iterFn f k x) ⟨k, rfl⟩

theorem cycleCount_perm {xs ys : List Nat} {f fInv : Nat → Nat}
    (hx : PermOn xs f fInv) (hp : xs.Perm ys) :
    cycleCount f xs = cycleCount f ys := by
  have hy : PermOn ys f fInv :=
    ⟨hp.nodup_iff.mp hx.nodup,
     fun z hz => hp.mem_iff.mp (hx.mem_f z (hp.mem_iff.mpr hz)),
     fun z hz => hp.mem_iff.mp (hx.mem_fInv z (hp.mem_iff.mpr hz)),
     fun z hz => hx.left_inv z (hp.mem_iff.mpr hz),
     fun z hz => hx.right_inv z (hp.mem_iff.mpr hz)⟩
  unfold cycleCount
  have hfilt : (xs.filter (isMinInOrbit f xs)).Perm (ys.filter (isMinInOrbit f ys)) := by
    have h1 := hp.filter (isMinInOrbit f xs)
    have h2 : ys.filter (isMinInOrbit f xs) = ys.filter (isMinInOrbit f ys) := by
      apply List.filter_congr
      intro z hz
      have hzs : z ∈ xs := hp.mem_iff.mpr hz
      have h_iff : isMinInOrbit f xs z = true ↔ isMinInOrbit f ys z = true := by
        rw [hx.isMinInOrbit_iff hzs, hy.isMinInOrbit_iff hz]
      cases hL : isMinInOrbit f xs z <;> cases hR : isMinInOrbit f ys z <;> simp_all
    rw [h2] at h1
    exact h1
  exact hfilt.length_eq

def skip1 (f : Nat → Nat) (s x : Nat) : Nat :=
  if f x == s then f s else f x

theorem PermOn.perm_erase_skip1 {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {s : Nat} (hs : s ∈ xs) (hne : f s ≠ s) :
    PermOn (xs.erase s) (skip1 f s) (skip1 fInv s) := by
  have hfs_in : f s ∈ xs.erase s := List.mem_erase_of_ne hne |>.mpr (h.mem_f s hs)
  have hfi_ne : fInv s ≠ s := by
    intro heq
    have := congrArg f heq
    rw [h.right_inv s hs] at this
    exact hne this.symm
  have hfis_in : fInv s ∈ xs.erase s := List.mem_erase_of_ne hfi_ne |>.mpr (h.mem_fInv s hs)
  refine ⟨List.Nodup.erase s h.nodup, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx_xs : x ∈ xs := List.mem_of_mem_erase hx
    unfold skip1
    by_cases hfx : f x = s
    · simp [hfx, hfs_in]
    · simp only [beq_iff_eq, hfx, ↓reduceIte]
      exact List.mem_erase_of_ne hfx |>.mpr (h.mem_f x hx_xs)
  · intro x hx
    have hx_xs : x ∈ xs := List.mem_of_mem_erase hx
    unfold skip1
    by_cases hfix : fInv x = s
    · simp [hfix, hfis_in]
    · simp only [beq_iff_eq, hfix, ↓reduceIte]
      exact List.mem_erase_of_ne hfix |>.mpr (h.mem_fInv x hx_xs)
  · intro x hx
    have hx_xs : x ∈ xs := List.mem_of_mem_erase hx
    have hx_ne : x ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hx)
    unfold skip1
    by_cases hfx : f x = s
    · simp only [beq_iff_eq, hfx, ↓reduceIte]
      have hfis : fInv (f s) = s := h.left_inv s hs
      simp only [hfis, ↓reduceIte]
      rw [← hfx, h.left_inv x hx_xs]
    · simp only [beq_iff_eq, hfx, ↓reduceIte]
      rw [h.left_inv x hx_xs]
      simp [hx_ne]
  · intro x hx
    have hx_xs : x ∈ xs := List.mem_of_mem_erase hx
    have hx_ne : x ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hx)
    unfold skip1
    by_cases hfix : fInv x = s
    · simp only [beq_iff_eq, hfix, ↓reduceIte]
      have hfsi : f (fInv s) = s := h.right_inv s hs
      simp only [hfsi, ↓reduceIte]
      rw [← hfix, h.right_inv x hx_xs]
    · simp only [beq_iff_eq, hfix, ↓reduceIte]
      rw [h.right_inv x hx_xs]
      simp [hx_ne]

theorem PermOn.perm_erase_fixed {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {s : Nat} (hs : s ∈ xs) (hfix : f s = s) :
    PermOn (xs.erase s) (skip1 f s) (skip1 fInv s) := by
  have hfi_fix : fInv s = s := by
    have := congrArg fInv hfix
    rw [h.left_inv s hs] at this
    exact this.symm
  refine ⟨List.Nodup.erase s h.nodup, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx_xs : x ∈ xs := List.mem_of_mem_erase hx
    have hx_ne : x ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hx)
    have hfx_ne : f x ≠ s := fun hfx => hx_ne (h.iter_inj hx_xs hs 1 (hfx.trans hfix.symm))
    simp only [skip1, beq_iff_eq, hfx_ne, ↓reduceIte]
    exact List.mem_erase_of_ne hfx_ne |>.mpr (h.mem_f x hx_xs)
  · intro x hx
    have hx_xs : x ∈ xs := List.mem_of_mem_erase hx
    have hx_ne : x ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hx)
    have hfix_ne : fInv x ≠ s := fun hfx => by
      have := congrArg f hfx
      rw [h.right_inv x hx_xs, hfix] at this
      exact hx_ne this
    simp only [skip1, beq_iff_eq, hfix_ne, ↓reduceIte]
    exact List.mem_erase_of_ne hfix_ne |>.mpr (h.mem_fInv x hx_xs)
  · intro x hx
    have hx_xs : x ∈ xs := List.mem_of_mem_erase hx
    have hx_ne : x ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hx)
    have hfx_ne : f x ≠ s := fun hfx => hx_ne (h.iter_inj hx_xs hs 1 (hfx.trans hfix.symm))
    simp only [skip1, beq_iff_eq, hfx_ne, ↓reduceIte]
    rw [h.left_inv x hx_xs]
    simp [hx_ne]
  · intro x hx
    have hx_xs : x ∈ xs := List.mem_of_mem_erase hx
    have hx_ne : x ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hx)
    have hfix_ne : fInv x ≠ s := fun hfx => by
      have := congrArg f hfx
      rw [h.right_inv x hx_xs, hfix] at this
      exact hx_ne this
    simp only [skip1, beq_iff_eq, hfix_ne, ↓reduceIte]
    rw [h.right_inv x hx_xs]
    simp [hx_ne]

theorem skip1_sameOrbit_imp {f : Nat → Nat} (s x y : Nat)
    (h : sameOrbit (skip1 f s) x y) : sameOrbit f x y := by
  rcases h with ⟨k, hk⟩
  induction k generalizing x with
  | zero => exact ⟨0, hk⟩
  | succ k ih =>
    simp only [iterFn] at hk
    rcases ih (skip1 f s x) hk with ⟨m, hm⟩
    unfold skip1 at hm
    by_cases hfx : f x = s
    · simp only [beq_iff_eq, hfx, ↓reduceIte] at hm
      exact ⟨m + 2, by rw [iterFn_add, iterFn]; rw [← hfx] at hm; exact hm⟩
    · simp only [beq_iff_eq, hfx, ↓reduceIte] at hm
      exact ⟨m + 1, by rw [iterFn_add, iterFn]; exact hm⟩

theorem PermOn.sameOrbit_skip1_of_ne {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {s x y : Nat} (hs : s ∈ xs) (hne : f s ≠ s) (hx : x ∈ xs.erase s) (hy : y ∈ xs.erase s) :
    sameOrbit (skip1 f s) x y ↔ sameOrbit f x y := by
  constructor
  · exact skip1_sameOrbit_imp s x y
  · rintro ⟨k, hk⟩
    have hy_ne : y ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hy)
    suffices ∀ m z, z ∈ xs.erase s → iterFn f m z = y → sameOrbit (skip1 f s) z y by
      exact this k x hx hk
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro z hz hm
      cases m with
      | zero => exact ⟨0, hm⟩
      | succ m' =>
        by_cases hfz : f z = s
        · cases m' with
          | zero =>
            simp only [iterFn] at hm
            exact absurd (hm ▸ hfz) hy_ne
          | succ m'' =>
            have hstep : skip1 f s z = f s := by simp [skip1, hfz]
            have hm2 : iterFn f m'' (f s) = y := by rw [← hfz]; exact hm
            have hfs_in : f s ∈ xs.erase s := List.mem_erase_of_ne hne |>.mpr (h.mem_f s hs)
            rcases ih m'' (by omega) (f s) hfs_in hm2 with ⟨r, hr⟩
            exact ⟨r + 1, by simp only [iterFn]; rw [hstep]; exact hr⟩
        · have hstep : skip1 f s z = f z := by simp [skip1, hfz]
          have hfz_in : f z ∈ xs.erase s :=
            List.mem_erase_of_ne hfz |>.mpr (h.mem_f z (List.mem_of_mem_erase hz))
          rcases ih m' (by omega) (f z) hfz_in hm with ⟨r, hr⟩
          exact ⟨r + 1, by simp only [iterFn]; rw [hstep]; exact hr⟩

private theorem exists_min_in_list : ∀ (l : List Nat), l ≠ [] → ∃ m ∈ l, ∀ y ∈ l, m ≤ y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun y hy => by simp only [List.mem_singleton] at hy; omega⟩
  | a :: b :: rest, _ => by
    rcases exists_min_in_list (b :: rest) (by simp) with ⟨m, hm, hle⟩
    by_cases ha : a ≤ m
    · refine ⟨a, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Nat.le_refl y
      · exact Nat.le_trans ha (hle y hy')
    · refine ⟨m, by simp [hm], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact hle y hy'

private theorem filter_eq_sing_of_mem_nodup :
    ∀ (l : List Nat) (m : Nat), l.Nodup → m ∈ l → l.filter (fun x => x == m) = [m] := by
  intro l m hnd hm
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    have hnd_l := (List.nodup_cons.mp hnd).2
    have ha_notin := (List.nodup_cons.mp hnd).1
    rcases List.mem_cons.mp hm with rfl | hm'
    · have hfalse : l.filter (fun x => x == m) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        simp only [beq_iff_eq]
        exact fun he => ha_notin (he ▸ hz)
      simp [hfalse]
    · have hne : a ≠ m := fun he => ha_notin (he ▸ hm')
      simp [hne, ih hnd_l hm']

theorem filter_split_length (l : List Nat) (p q : Nat → Bool) :
    (l.filter p).length = (l.filter (fun x => p x && q x)).length + (l.filter (fun x => p x && !q x)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp [ih] <;> omega

theorem PermOn.cycleCount_skip1_fixed {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {s : Nat} (hs : s ∈ xs) (hfix : f s = s) :
    cycleCount f xs = 1 + cycleCount (skip1 f s) (xs.erase s) := by
  have hperm : xs.Perm (s :: xs.erase s) := List.perm_cons_erase hs
  have hcc := cycleCount_perm h hperm
  -- Wait: cycleCount f (s :: xs.erase s) = (if isMin f (s :: xs.erase s) s then 1 else 0) + ...
  -- Easier: compare isMinInOrbit f xs directly on (s :: xs.erase s)!
  have hlen_xs : ((s :: xs.erase s).filter (isMinInOrbit f xs)).length = (xs.filter (isMinInOrbit f xs)).length :=
    ((hperm.symm).filter (isMinInOrbit f xs)).length_eq
  unfold cycleCount
  rw [← hlen_xs, List.filter_cons]
  have hs_min : isMinInOrbit f xs s = true := by
    rw [h.isMinInOrbit_iff hs]
    intro y ⟨k, hk⟩
    have hconst : ∀ m, iterFn f m s = s := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [iterFn_succ, ih, hfix]
    rw [← hk, hconst k]
    exact Nat.le_refl s
  simp only [hs_min, ↓reduceIte, List.length_cons]
  have hperm_er := h.perm_erase_fixed hs hfix
  have heq_filt : (xs.erase s).filter (isMinInOrbit f xs) = (xs.erase s).filter (isMinInOrbit (skip1 f s) (xs.erase s)) := by
    apply List.filter_congr
    intro x hx
    have hx_xs := List.mem_of_mem_erase hx
    have hx_ne : x ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hx)
    have h_iff : isMinInOrbit f xs x = true ↔ isMinInOrbit (skip1 f s) (xs.erase s) x = true := by
      rw [h.isMinInOrbit_iff hx_xs, hperm_er.isMinInOrbit_iff hx]
      constructor
      · intro hall y hy
        exact hall y (skip1_sameOrbit_imp s x y hy)
      · intro hall y ⟨k, hk⟩
        have hiter_s_all : ∀ n, iterFn f n s = s := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => rw [iterFn_succ, ih, hfix]
        have hy_ne : y ≠ s := by
          intro hys
          have heq_s : iterFn f k x = iterFn f k s := hk.trans (hys.trans (hiter_s_all k).symm)
          exact hx_ne (h.iter_inj hx_xs hs k heq_s)
        have h_skip : sameOrbit (skip1 f s) x y := by
          refine ⟨k, ?_⟩
          have hno : ∀ n z, z ∈ xs → z ≠ s → iterFn f n z ≠ s := fun n z hz hzne hm =>
            hzne (h.iter_inj hz hs n (hm.trans (hiter_s_all n).symm))
          suffices ∀ n z, z ∈ xs → z ≠ s → iterFn f n z = y → iterFn (skip1 f s) n z = y from
            this k x hx_xs hx_ne hk
          intro n
          induction n with
          | zero => intro z _ _ hz; exact hz
          | succ n ih =>
            intro z hz hzne hzk
            simp only [iterFn] at hzk ⊢
            have hfz_ne : f z ≠ s := by
              have := hno 1 z hz hzne
              simpa [iterFn] using this
            have hstep : skip1 f s z = f z := by simp [skip1, hfz_ne]
            rw [hstep]
            exact ih (f z) (h.mem_f z hz) hfz_ne hzk
        exact hall y h_skip
    cases hL : isMinInOrbit f xs x <;> cases hR : isMinInOrbit (skip1 f s) (xs.erase s) x <;> simp_all
  rw [heq_filt]
  omega

theorem PermOn.cycleCount_skip1_ne {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {s : Nat} (hs : s ∈ xs) (hne : f s ≠ s) :
    cycleCount f xs = cycleCount (skip1 f s) (xs.erase s) := by
  let f' := skip1 f s
  let xs' := xs.erase s
  have hperm_er := h.perm_erase_skip1 hs hne
  have hperm : xs.Perm (s :: xs') := List.perm_cons_erase hs
  have hlen_xs : (xs.filter (isMinInOrbit f xs)).length = ((s :: xs').filter (isMinInOrbit f xs)).length :=
    (hperm.filter (isMinInOrbit f xs)).length_eq
  unfold cycleCount
  rw [hlen_xs, List.filter_cons]
  by_cases hs_min : isMinInOrbit f xs s = true
  · -- Subcase 1: s was minimal in its orbit
    simp only [hs_min, ↓reduceIte, List.length_cons]
    have hsplit_L := filter_split_length xs' (isMinInOrbit f xs) (fun x => sameOrbitB f xs x s)
    have hsplit_R := filter_split_length xs' (isMinInOrbit f' xs') (fun x => sameOrbitB f xs x s)
    -- In LHS, any x ∈ xs' with sameOrbit x s has s ≤ x and x ≠ s, so not minimal!
    have hL_same : (xs'.filter (fun x => isMinInOrbit f xs x && sameOrbitB f xs x s)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx
      simp only [Bool.and_eq_true]
      intro ⟨hxmin, hxsame⟩
      have hx_xs := List.mem_of_mem_erase hx
      have hx_ne : x ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hx)
      have h_so : sameOrbit f s x := h.sameOrbit_symm hx_xs ((h.sameOrbitB_iff hx_xs).mp hxsame)
      have hs_le : s ≤ x := (h.isMinInOrbit_iff hs).mp hs_min x h_so
      have hx_le : x ≤ s := (h.isMinInOrbit_iff hx_xs).mp hxmin s ((h.sameOrbitB_iff hx_xs).mp hxsame)
      exact hx_ne (Nat.le_antisymm hx_le hs_le)
    -- On !sameOrbit x s, isMinInOrbit f xs x = isMinInOrbit f' xs' x
    have h_diff : xs'.filter (fun x => isMinInOrbit f xs x && !sameOrbitB f xs x s) =
                  xs'.filter (fun x => isMinInOrbit f' xs' x && !sameOrbitB f xs x s) := by
      apply List.filter_congr
      intro x hx
      have hx_xs := List.mem_of_mem_erase hx
      cases hq : sameOrbitB f xs x s
      · simp only [Bool.not_false, Bool.and_true]
        have hnot : ¬ sameOrbit f x s := fun ho => by
          have := (h.sameOrbitB_iff hx_xs).mpr ho
          rw [hq] at this; cases this
        have h_iff : isMinInOrbit f xs x = true ↔ isMinInOrbit f' xs' x = true := by
          rw [h.isMinInOrbit_iff hx_xs, hperm_er.isMinInOrbit_iff hx]
          constructor
          · intro hall y hy
            exact hall y (skip1_sameOrbit_imp s x y hy)
          · intro hall y hy
            have hy_mem : y ∈ xs := by rcases hy with ⟨k, rfl⟩; exact h.iter_mem hx_xs k
            have hy_ne : y ≠ s := fun hys => hnot (hys ▸ hy)
            have hy_er : y ∈ xs' := List.mem_erase_of_ne hy_ne |>.mpr hy_mem
            exact hall y ((h.sameOrbit_skip1_of_ne hs hne hx hy_er).mpr hy)
        cases hL : isMinInOrbit f xs x <;> cases hR : isMinInOrbit f' xs' x <;> simp_all
      · simp
    -- On sameOrbit x s in xs', there is a unique minimum (length 1)!
    let O := xs'.filter (fun x => sameOrbitB f xs x s)
    have hO_ne : O ≠ [] := by
      intro hnil
      have hfs_er : f s ∈ xs' := List.mem_erase_of_ne hne |>.mpr (h.mem_f s hs)
      have hfs_so : sameOrbitB f xs (f s) s = true :=
        (h.sameOrbitB_iff (h.mem_f s hs)).mpr (h.sameOrbit_symm hs ⟨1, rfl⟩)
      have hfs_O : f s ∈ O := List.mem_filter.mpr ⟨hfs_er, hfs_so⟩
      rw [hnil] at hfs_O; simp at hfs_O
    rcases exists_min_in_list O hO_ne with ⟨m, hm_O, hm_min⟩
    have hm_er : m ∈ xs' := (List.mem_filter.mp hm_O).1
    have hm_soB : sameOrbitB f xs m s = true := (List.mem_filter.mp hm_O).2
    have hO_nodup : O.Nodup := (List.Nodup.erase s h.nodup).sublist (List.filter_sublist)
    have hR_same : (xs'.filter (fun x => isMinInOrbit f' xs' x && sameOrbitB f xs x s)).length = 1 := by
      have hre : xs'.filter (fun x => isMinInOrbit f' xs' x && sameOrbitB f xs x s) =
                 O.filter (fun x => x == m) := by
        rw [← List.filter_filter]
        apply List.filter_congr
        intro x hxO
        have hx_er : x ∈ xs' := (List.mem_filter.mp hxO).1
        have hx_xs := List.mem_of_mem_erase hx_er
        have hx_so : sameOrbit f x s := (h.sameOrbitB_iff hx_xs).mp (List.mem_filter.mp hxO).2
        have hm_xs := List.mem_of_mem_erase hm_er
        have hm_so : sameOrbit f m s := (h.sameOrbitB_iff hm_xs).mp hm_soB
        have hxm : sameOrbit f x m := sameOrbit_trans f hx_so (h.sameOrbit_symm hm_xs hm_so)
        have hxm' : sameOrbit f' x m := (h.sameOrbit_skip1_of_ne hs hne hx_er hm_er).mpr hxm
        have h_iff : isMinInOrbit f' xs' x = true ↔ x = m := by
          rw [hperm_er.isMinInOrbit_iff hx_er]
          constructor
          · intro hall
            have h1 := hall m hxm'
            have h2 := hm_min x hxO
            exact Nat.le_antisymm h1 h2
          · intro heq y hy
            rw [heq] at hy ⊢
            have hy_er : y ∈ xs' := by rcases hy with ⟨k, rfl⟩; exact hperm_er.iter_mem hm_er k
            have hy_xs := List.mem_of_mem_erase hy_er
            have hym : sameOrbit f m y := skip1_sameOrbit_imp s m y hy
            have hys : sameOrbit f y s := sameOrbit_trans f (h.sameOrbit_symm hm_xs hym) hm_so
            have hy_O : y ∈ O := List.mem_filter.mpr ⟨hy_er, (h.sameOrbitB_iff hy_xs).mpr hys⟩
            exact hm_min y hy_O
        cases hL : isMinInOrbit f' xs' x <;> by_cases hR : x = m <;> simp_all
      rw [hre, filter_eq_sing_of_mem_nodup O m hO_nodup hm_O]
      simp
    rw [hsplit_L, hsplit_R, hL_same, hR_same, h_diff]
    omega
  · -- Subcase 2: s was NOT minimal in its orbit
    have hfalse : isMinInOrbit f xs s = false := Bool.eq_false_iff.mpr hs_min
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hne_s : ∃ z, sameOrbit f s z ∧ z < s := by
      apply Classical.byContradiction
      intro hno
      apply hs_min
      rw [h.isMinInOrbit_iff hs]
      intro y hy
      apply Classical.byContradiction
      intro hlt
      exact hno ⟨y, hy, Nat.lt_of_not_le hlt⟩
    rcases hne_s with ⟨z, hsz, hzs_lt⟩
    have hz_ne : z ≠ s := Nat.ne_of_lt hzs_lt
    have hz_mem : z ∈ xs := by rcases hsz with ⟨k, rfl⟩; exact h.iter_mem hs k
    have hz_er : z ∈ xs' := List.mem_erase_of_ne hz_ne |>.mpr hz_mem
    have heq_filt : xs'.filter (isMinInOrbit f xs) = xs'.filter (isMinInOrbit f' xs') := by
      apply List.filter_congr
      intro x hx
      have hx_xs := List.mem_of_mem_erase hx
      have h_iff : isMinInOrbit f xs x = true ↔ isMinInOrbit f' xs' x = true := by
        rw [h.isMinInOrbit_iff hx_xs, hperm_er.isMinInOrbit_iff hx]
        constructor
        · intro hall y hy
          exact hall y (skip1_sameOrbit_imp s x y hy)
        · intro hall y hy
          have hy_mem : y ∈ xs := by rcases hy with ⟨k, rfl⟩; exact h.iter_mem hx_xs k
          by_cases hys : y = s
          · subst hys
            have hxz : sameOrbit f x z := sameOrbit_trans f hy hsz
            have hxz' : sameOrbit f' x z := (h.sameOrbit_skip1_of_ne hs hne hx hz_er).mpr hxz
            exact Nat.le_trans (hall z hxz') (Nat.le_of_lt hzs_lt)
          · have hy_er : y ∈ xs' := List.mem_erase_of_ne hys |>.mpr hy_mem
            exact hall y ((h.sameOrbit_skip1_of_ne hs hne hx hy_er).mpr hy)
      cases hL : isMinInOrbit f xs x <;> cases hR : isMinInOrbit f' xs' x <;> simp_all
    rw [heq_filt]

def skipList (f : Nat → Nat) : List Nat → Nat → Nat
  | [], x => f x
  | s :: ss, x => skipList (skip1 f s) ss x

def emptyBySkip (f : Nat → Nat) (xs : List Nat) : List Nat → Nat
  | [] => 0
  | s :: ss =>
    (if f s == s then 1 else 0) + emptyBySkip (skip1 f s) (xs.erase s) ss

theorem cycleCount_skipList_aux (ss : List Nat) :
    ∀ (xs : List Nat) (f fInv : Nat → Nat),
      PermOn xs f fInv → (∀ s ∈ ss, s ∈ xs) → ss.Nodup →
      PermOn (ss.foldl (fun l s => l.erase s) xs) (skipList f ss) (skipList fInv ss) ∧
      cycleCount f xs = emptyBySkip f xs ss + cycleCount (skipList f ss) (ss.foldl (fun l s => l.erase s) xs) := by
  induction ss with
  | nil =>
    intro xs f fInv h _ _
    exact ⟨h, by simp [emptyBySkip, skipList]⟩
  | cons s ss ih =>
    intro xs f fInv h hsub hnd
    have hs : s ∈ xs := hsub s (by simp)
    have hnd_ss : ss.Nodup := (List.nodup_cons.mp hnd).2
    have hs_notin : s ∉ ss := (List.nodup_cons.mp hnd).1
    have hsub_er : ∀ z ∈ ss, z ∈ xs.erase s := fun z hz => by
      refine List.mem_erase_of_ne ?_ |>.mpr (hsub z (by simp [hz]))
      intro he
      rw [he] at hz
      exact hs_notin hz
    by_cases hfix : f s = s
    · have hperm1 := h.perm_erase_fixed hs hfix
      have hcc1 := h.cycleCount_skip1_fixed hs hfix
      have ⟨hp2, hcc2⟩ := ih (xs.erase s) (skip1 f s) (skip1 fInv s) hperm1 hsub_er hnd_ss
      refine ⟨hp2, ?_⟩
      simp only [List.foldl_cons, skipList, emptyBySkip, hfix, beq_self_eq_true, ↓reduceIte]
      change cycleCount f xs = 1 + emptyBySkip (skip1 f s) (xs.erase s) ss +
        cycleCount (skipList (skip1 f s) ss) (List.foldl (fun l s => l.erase s) (xs.erase s) ss)
      omega
    · have hperm1 := h.perm_erase_skip1 hs hfix
      have hcc1 := h.cycleCount_skip1_ne hs hfix
      have ⟨hp2, hcc2⟩ := ih (xs.erase s) (skip1 f s) (skip1 fInv s) hperm1 hsub_er hnd_ss
      refine ⟨hp2, ?_⟩
      simp only [List.foldl_cons, skipList, emptyBySkip, beq_iff_eq, hfix, ↓reduceIte]
      change cycleCount f xs = 0 + emptyBySkip (skip1 f s) (xs.erase s) ss +
        cycleCount (skipList (skip1 f s) ss) (List.foldl (fun l s => l.erase s) (xs.erase s) ss)
      omega

theorem cycleCount_congr {xs : List Nat} {f g : Nat → Nat} {fInv : Nat → Nat}
    (h : PermOn xs f fInv) (hfg : ∀ x ∈ xs, f x = g x) :
    cycleCount f xs = cycleCount g xs := by
  have hiter : ∀ k x, x ∈ xs → iterFn f k x = iterFn g k x := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      simp only [iterFn]
      rw [← hfg x hx]
      exact ih (f x) (h.mem_f x hx)
  unfold cycleCount
  have hfilt : xs.filter (isMinInOrbit f xs) = xs.filter (isMinInOrbit g xs) := by
    apply List.filter_congr
    intro x hx
    unfold isMinInOrbit
    have hall : (List.range xs.length).all (fun k => decide (x ≤ iterFn f k x)) =
                (List.range xs.length).all (fun k => decide (x ≤ iterFn g k x)) := by
      have : ∀ k ∈ List.range xs.length, decide (x ≤ iterFn f k x) = decide (x ≤ iterFn g k x) := by
        intro k _
        rw [hiter k x hx]
      -- Use List.all_eq_true on both directions
      cases hL : (List.range xs.length).all (fun k => decide (x ≤ iterFn f k x))
      · symm
        apply Bool.eq_false_iff.mpr
        intro hR
        rw [List.all_eq_true] at hR
        have hL' : (List.range xs.length).all (fun k => decide (x ≤ iterFn f k x)) = true := by
          rw [List.all_eq_true]
          intro k hk
          rw [this k hk]
          exact hR k hk
        rw [hL'] at hL; cases hL
      · symm
        rw [List.all_eq_true]
        intro k hk
        rw [← this k hk]
        exact (List.all_eq_true.mp hL) k hk
    exact hall
  rw [hfilt]

theorem even_length_of_fpf_invol :
    ∀ (n : Nat) (L : List Nat) (inv : Nat → Nat),
      L.length ≤ n → L.Nodup →
      (∀ x ∈ L, inv x ∈ L ∧ inv (inv x) = x ∧ inv x ≠ x) →
      L.length % 2 = 0 := by
  intro n
  induction n with
  | zero =>
    intro L _ hlen _ _
    cases L with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L inv hlen hnd hinv
    cases L with
    | nil => simp
    | cons a rest =>
      have ha_in : a ∈ a :: rest := by simp
      rcases hinv a ha_in with ⟨hinv_in, hinv_inv, hinv_ne⟩
      have hinv_in_rest : inv a ∈ rest := by
        rcases List.mem_cons.mp hinv_in with heq | hr
        · exact absurd heq hinv_ne
        · exact hr
      let rest2 := rest.erase (inv a)
      have hperm : (a :: rest).Perm (a :: inv a :: rest2) :=
        List.Perm.cons a (List.perm_cons_erase hinv_in_rest)
      have hnd2 : (a :: inv a :: rest2).Nodup := hperm.nodup_iff.mp hnd
      have hnd_r2 : rest2.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).2
      have ha_notin_r2 : a ∉ rest2 := fun hm => (List.nodup_cons.mp hnd2).1 (by simp [hm])
      have hia_notin_r2 : inv a ∉ rest2 := (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1
      have hinv2 : ∀ x ∈ rest2, inv x ∈ rest2 ∧ inv (inv x) = x ∧ inv x ≠ x := by
        intro x hx
        have hx_in : x ∈ a :: rest := by simp [List.mem_of_mem_erase hx]
        rcases hinv x hx_in with ⟨hxi, hxii, hxne⟩
        have hxi_ne_a : inv x ≠ a := fun he => by
          have h1 := congrArg inv he
          rw [hxii] at h1
          rw [h1] at hx
          exact hia_notin_r2 hx
        have hxi_ne_ia : inv x ≠ inv a := fun he => by
          have h1 := congrArg inv he
          rw [hxii, hinv_inv] at h1
          rw [h1] at hx
          exact ha_notin_r2 hx
        have hxi_in_r2 : inv x ∈ rest2 := by
          rcases List.mem_cons.mp hxi with he | hr
          · exact absurd he hxi_ne_a
          · exact List.mem_erase_of_ne hxi_ne_ia |>.mpr hr
        exact ⟨hxi_in_r2, hxii, hxne⟩
      have hlen_eq : (a :: rest).length = rest2.length + 2 := by
        rw [hperm.length_eq]; simp
      have hle_n : rest2.length ≤ n := by omega
      have hmod := ih rest2 inv hle_n hnd_r2 hinv2
      omega

theorem PermOn.exists_orbitMin {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {x : Nat} (hx : x ∈ xs) :
    ∃ m ∈ xs, sameOrbit f x m ∧ isMinInOrbit f xs m = true := by
  let orb := xs.filter (fun y => sameOrbitB f xs x y)
  have hne : orb ≠ [] := by
    intro hnil
    have hx_o : x ∈ orb := List.mem_filter.mpr ⟨hx, (h.sameOrbitB_iff hx).mpr (sameOrbit_refl f x)⟩
    rw [hnil] at hx_o; simp at hx_o
  rcases exists_min_in_list orb hne with ⟨m, hm_o, hm_le⟩
  have hm_xs : m ∈ xs := (List.mem_filter.mp hm_o).1
  have hxm : sameOrbit f x m := (h.sameOrbitB_iff hx).mp (List.mem_filter.mp hm_o).2
  refine ⟨m, hm_xs, hxm, ?_⟩
  rw [h.isMinInOrbit_iff hm_xs]
  intro y hmy
  have hxy : sameOrbit f x y := sameOrbit_trans f hxm hmy
  have hy_xs : y ∈ xs := by rcases hxy with ⟨k, rfl⟩; exact h.iter_mem hx k
  have hy_o : y ∈ orb := List.mem_filter.mpr ⟨hy_xs, (h.sameOrbitB_iff hx).mpr hxy⟩
  exact hm_le y hy_o

-- ============================================================================
-- Section 4: Combinatorial Maps (Tutte Premaps) & Duality / Deletion / Contraction
-- ============================================================================

def theta0 (x : Nat) : Nat :=
  4 * (x / 4) + (if x % 4 = 0 then 1 else if x % 4 = 1 then 0 else if x % 4 = 2 then 3 else 2)

def sigma0 (x : Nat) : Nat :=
  4 * (x / 4) + (if x % 4 = 0 then 2 else if x % 4 = 1 then 3 else if x % 4 = 2 then 0 else 1)

theorem mul4_add_div (q r : Nat) (hr : r < 4) : (4 * q + r) / 4 = q := by omega
theorem mul4_add_mod (q r : Nat) (hr : r < 4) : (4 * q + r) % 4 = r := by omega

theorem theta0_invol (x : Nat) : theta0 (theta0 x) = x := by
  have hx : x = 4 * (x / 4) + x % 4 := (Nat.div_add_mod x 4).symm
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    simp [theta0, h, mul4_add_div] <;> omega

theorem sigma0_invol (x : Nat) : sigma0 (sigma0 x) = x := by
  have hx : x = 4 * (x / 4) + x % 4 := (Nat.div_add_mod x 4).symm
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    simp [sigma0, h, mul4_add_div] <;> omega

theorem theta0_sigma0_comm (x : Nat) : theta0 (sigma0 x) = sigma0 (theta0 x) := by
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    simp [theta0, sigma0, h, mul4_add_div]

theorem theta0_div4 (x : Nat) : theta0 x / 4 = x / 4 := by
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    simp [theta0, h, mul4_add_div]

theorem sigma0_div4 (x : Nat) : sigma0 x / 4 = x / 4 := by
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    simp [sigma0, h, mul4_add_div]

theorem theta0_ne (x : Nat) : theta0 x ≠ x := by
  have hx : x = 4 * (x / 4) + x % 4 := (Nat.div_add_mod x 4).symm
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    simp [theta0, h] <;> omega

theorem sigma0_ne (x : Nat) : sigma0 x ≠ x := by
  have hx : x = 4 * (x / 4) + x % 4 := (Nat.div_add_mod x 4).symm
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    simp [sigma0, h] <;> omega

def edgeCrosses (e : Nat) : List Nat := [4 * e, 4 * e + 1, 4 * e + 2, 4 * e + 3]

def activeCrosses (es : List Nat) : List Nat := es.flatMap edgeCrosses

theorem mem_edgeCrosses_iff (e x : Nat) : x ∈ edgeCrosses e ↔ x / 4 = e := by
  simp only [edgeCrosses, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem mem_activeCrosses_iff (es : List Nat) (x : Nat) :
    x ∈ activeCrosses es ↔ x / 4 ∈ es := by
  unfold activeCrosses
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hx⟩
    rw [mem_edgeCrosses_iff] at hx
    exact hx ▸ he
  · intro hdiv
    exact ⟨x / 4, hdiv, (mem_edgeCrosses_iff (x / 4) x).mpr rfl⟩

theorem edgeCrosses_nodup (e : Nat) : (edgeCrosses e).Nodup := by
  simp [edgeCrosses]

theorem activeCrosses_nodup : ∀ es : List Nat, es.Nodup → (activeCrosses es).Nodup := by
  intro es hnd
  induction es with
  | nil => simp [activeCrosses]
  | cons e es ih =>
    have hnd_es := (List.nodup_cons.mp hnd).2
    have he_nin : e ∉ es := (List.nodup_cons.mp hnd).1
    simp only [activeCrosses, List.flatMap_cons]
    refine List.nodup_append.mpr ⟨edgeCrosses_nodup e, ih hnd_es, fun x hx1 y hy2 hxy => ?_⟩
    rw [mem_edgeCrosses_iff] at hx1
    have hy2' : y / 4 ∈ es := (mem_activeCrosses_iff es y).mp hy2
    exact he_nin (hx1 ▸ hxy ▸ hy2')

theorem nodup_perm_of_mem_iff :
    ∀ (l₁ l₂ : List Nat), l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.Perm l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hmem
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons b _ => exact absurd ((hmem b).mpr (by simp)) (by simp)
  | cons a l₁ ih =>
    intro l₂ hnd1 hnd2 hmem
    have ha2 : a ∈ l₂ := (hmem a).mp (by simp)
    have hnd1' := (List.nodup_cons.mp hnd1).2
    have ha_nin1 := (List.nodup_cons.mp hnd1).1
    have hnd2' := List.Nodup.erase a hnd2
    have hmem' : ∀ x, x ∈ l₁ ↔ x ∈ l₂.erase a := by
      intro x
      constructor
      · intro hx1
        have hne : x ≠ a := fun he => ha_nin1 (he ▸ hx1)
        exact List.mem_erase_of_ne hne |>.mpr ((hmem x).mp (by simp [hx1]))
      · intro hx2
        have hne : x ≠ a := fun he => hnd2.not_mem_erase (he ▸ hx2)
        have hx_in := (hmem x).mpr (List.mem_of_mem_erase hx2)
        rcases List.mem_cons.mp hx_in with he | h1
        · exact absurd he hne
        · exact h1
    exact (ih (l₂.erase a) hnd1' hnd2' hmem').cons a |>.trans (List.perm_cons_erase ha2).symm

theorem perm_activeCrosses_erase (es : List Nat) (hnd : es.Nodup) {e : Nat} (_he : e ∈ es) :
    (activeCrosses (es.erase e)).Perm ((edgeCrosses e).foldl (fun l s => l.erase s) (activeCrosses es)) := by
  have hnd_fold : ∀ (ss l : List Nat), l.Nodup → (ss.foldl (fun a s => a.erase s) l).Nodup := by
    intro ss
    induction ss with
    | nil => intro l hl; exact hl
    | cons s ss ih => intro l hl; simp only [List.foldl_cons]; exact ih _ (List.Nodup.erase s hl)
  refine nodup_perm_of_mem_iff _ _ (activeCrosses_nodup _ (List.Nodup.erase e hnd))
    (hnd_fold (edgeCrosses e) (activeCrosses es) (activeCrosses_nodup es hnd)) ?_
  intro x
  have hmem_fold : ∀ (ss l : List Nat), l.Nodup → (x ∈ ss.foldl (fun a s => a.erase s) l ↔ x ∈ l ∧ x ∉ ss) := by
    intro ss
    induction ss with
    | nil => intro l _; simp
    | cons s ss ih =>
      intro l hl
      simp only [List.foldl_cons, List.mem_cons, not_or]
      rw [ih _ (List.Nodup.erase s hl)]
      constructor
      · rintro ⟨hx_er, hnin⟩
        have hx_l := List.mem_of_mem_erase hx_er
        have hne : x ≠ s := fun heq => hl.not_mem_erase (heq ▸ hx_er)
        exact ⟨hx_l, hne, hnin⟩
      · rintro ⟨hx_l, hne, hnin⟩
        exact ⟨List.mem_erase_of_ne hne |>.mpr hx_l, hnin⟩
  rw [hmem_fold _ _ (activeCrosses_nodup es hnd), mem_activeCrosses_iff, mem_activeCrosses_iff, mem_edgeCrosses_iff]
  constructor
  · intro hxer
    have hne : x / 4 ≠ e := fun heq => hnd.not_mem_erase (heq ▸ hxer)
    exact ⟨List.mem_of_mem_erase hxer, hne⟩
  · rintro ⟨hxes, hne⟩
    exact List.mem_erase_of_ne hne |>.mpr hxes

structure Premap where
  edges : List Nat
  oriDual : Bool
  tau : Nat → Nat
  tauInv : Nat → Nat
  emptyV : Nat

namespace Premap

def theta (M : Premap) (x : Nat) : Nat := if M.oriDual then sigma0 x else theta0 x
def sigma (M : Premap) (x : Nat) : Nat := if M.oriDual then theta0 x else sigma0 x

theorem theta_invol (M : Premap) (x : Nat) : M.theta (M.theta x) = x := by
  unfold theta; cases M.oriDual <;> simp [theta0_invol, sigma0_invol]

theorem sigma_invol (M : Premap) (x : Nat) : M.sigma (M.sigma x) = x := by
  unfold sigma; cases M.oriDual <;> simp [theta0_invol, sigma0_invol]

theorem theta_sigma_comm (M : Premap) (x : Nat) : M.theta (M.sigma x) = M.sigma (M.theta x) := by
  unfold theta sigma; cases M.oriDual <;> simp [theta0_sigma0_comm]

theorem theta_sigma_eq (M : Premap) (x : Nat) : M.theta (M.sigma x) = theta0 (sigma0 x) := by
  unfold theta sigma; cases M.oriDual <;> simp [theta0_sigma0_comm]

theorem theta_div4 (M : Premap) (x : Nat) : M.theta x / 4 = x / 4 := by
  unfold theta; cases M.oriDual <;> simp [theta0_div4, sigma0_div4]

theorem sigma_div4 (M : Premap) (x : Nat) : M.sigma x / 4 = x / 4 := by
  unfold sigma; cases M.oriDual <;> simp [theta0_div4, sigma0_div4]

theorem theta_ne (M : Premap) (x : Nat) : M.theta x ≠ x := by
  unfold theta; cases M.oriDual <;> simp [theta0_ne, sigma0_ne]

theorem sigma_ne (M : Premap) (x : Nat) : M.sigma x ≠ x := by
  unfold sigma; cases M.oriDual <;> simp [theta0_ne, sigma0_ne]

def phi (M : Premap) (x : Nat) : Nat := M.tau (theta0 (sigma0 x))
def phiInv (M : Premap) (x : Nat) : Nat := theta0 (sigma0 (M.tauInv x))

def crosses (M : Premap) : List Nat := activeCrosses M.edges

structure Valid (M : Premap) : Prop where
  edges_nodup : M.edges.Nodup
  tau_perm : PermOn M.crosses M.tau M.tauInv
  tau_sigma : ∀ x ∈ M.crosses, M.tau (M.sigma x) = M.sigma (M.tauInv x)
  tau_disjoint_sigma : ∀ x ∈ M.crosses, ¬ sameOrbit M.tau x (M.sigma x)

def dual (M : Premap) : Premap :=
  { edges := M.edges
    oriDual := !M.oriDual
    tau := M.phi
    tauInv := M.phiInv
    emptyV := M.emptyV }

theorem dual_dual (M : Premap) : M.dual.dual = M := by
  cases M with | mk es od t ti ev =>
  simp only [dual, Bool.not_not]
  congr 1
  · funext x; unfold phi; simp [theta0_invol, sigma0_invol, theta0_sigma0_comm]
  · funext x; unfold phiInv; simp [theta0_invol, sigma0_invol, theta0_sigma0_comm]

theorem Valid.crosses_mem_theta {M : Premap} {x : Nat} (hx : x ∈ M.crosses) : M.theta x ∈ M.crosses := by
  unfold crosses at *
  rw [mem_activeCrosses_iff] at hx ⊢
  rw [theta_div4]; exact hx

theorem Valid.crosses_mem_sigma {M : Premap} {x : Nat} (hx : x ∈ M.crosses) : M.sigma x ∈ M.crosses := by
  unfold crosses at *
  rw [mem_activeCrosses_iff] at hx ⊢
  rw [sigma_div4]; exact hx

theorem Valid.dual {M : Premap} (h : M.Valid) : M.dual.Valid := by
  have hphi_perm : PermOn M.crosses M.phi M.phiInv := by
    refine ⟨activeCrosses_nodup _ h.edges_nodup, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hts : theta0 (sigma0 x) ∈ M.crosses := by
        rw [← M.theta_sigma_eq]; exact Valid.crosses_mem_theta (Valid.crosses_mem_sigma hx)
      exact h.tau_perm.mem_f _ hts
    · intro x hx
      have hti := h.tau_perm.mem_fInv x hx
      unfold phiInv
      have := Valid.crosses_mem_theta (Valid.crosses_mem_sigma hti)
      rwa [M.theta_sigma_eq] at this
    · intro x hx
      have hts : theta0 (sigma0 x) ∈ M.crosses := by
        rw [← M.theta_sigma_eq]; exact Valid.crosses_mem_theta (Valid.crosses_mem_sigma hx)
      unfold phi phiInv
      rw [h.tau_perm.left_inv _ hts, theta0_sigma0_comm, theta0_invol, sigma0_invol]
    · intro x hx
      unfold phi phiInv
      rw [theta0_sigma0_comm, theta0_invol, sigma0_invol]
      exact h.tau_perm.right_inv x hx
  have hdual_ts : ∀ x ∈ M.crosses, M.dual.tau (M.dual.sigma x) = M.dual.sigma (M.dual.tauInv x) := by
    intro x hx
    have hsig : ∀ z, M.dual.sigma z = M.theta z := fun z => by
      simp only [sigma, theta, Premap.dual]; by_cases hM : M.oriDual <;> simp [hM]
    change M.phi (M.dual.sigma x) = M.dual.sigma (M.phiInv x)
    rw [hsig x, hsig (M.phiInv x)]
    unfold phi phiInv
    have hths : theta0 (sigma0 (M.theta x)) = M.sigma x := by
      rw [← M.theta_sigma_eq, ← M.theta_sigma_comm, M.theta_invol]
    rw [hths, h.tau_sigma x hx, ← M.theta_sigma_eq, M.theta_invol]
  have htheta_phi : ∀ x ∈ M.crosses, M.theta (M.phi x) = M.phiInv (M.theta x) := by
    intro x hx
    unfold phi phiInv
    have hx_th : M.theta x ∈ M.crosses := Valid.crosses_mem_theta hx
    have h1 : M.sigma (M.tauInv (M.theta x)) = M.tau (M.sigma (M.theta x)) := (h.tau_sigma (M.theta x) hx_th).symm
    have h2 : theta0 (sigma0 (M.tauInv (M.theta x))) = M.theta (M.sigma (M.tauInv (M.theta x))) := (M.theta_sigma_eq _).symm
    rw [h2, h1, ← M.theta_sigma_comm, M.theta_sigma_eq]
  have htheta_iter_phi : ∀ m x, x ∈ M.crosses →
      M.theta (iterFn M.phi m x) = iterFn M.phiInv m (M.theta x) := by
    intro m
    induction m with
    | zero => intro x _; rfl
    | succ m ih =>
      intro x hx
      simp only [iterFn]
      rw [ih (M.phi x) (hphi_perm.mem_f x hx), htheta_phi x hx]
  refine ⟨h.edges_nodup, hphi_perm, hdual_ts, ?_⟩
  intro x hx ⟨k, hk⟩
  have hsig : M.dual.sigma x = M.theta x := by
    simp only [sigma, theta, Premap.dual]; by_cases hM : M.oriDual <;> simp [hM]
  rw [hsig] at hk
  have hcancel : ∀ n z, z ∈ M.crosses → iterFn M.phiInv n (iterFn M.phi n z) = z := by
    intro n
    induction n with
    | zero => intro z _; rfl
    | succ n ih =>
      intro z hz
      rw [iterFn_succ M.phi]
      simp only [iterFn]
      rw [hphi_perm.left_inv _ (hphi_perm.iter_mem hz n)]
      exact ih z hz
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · let m := k / 2
    have hkm : k = m + m := by omega
    let b := iterFn M.phi m x
    have hb_mem : b ∈ M.crosses := hphi_perm.iter_mem hx m
    have hbm : iterFn M.phi m b = M.theta x := by
      simp only [b]; rw [← iterFn_add, ← hkm]; exact hk
    have hb_eq : M.theta b = b := by
      calc M.theta b = iterFn M.phiInv m (M.theta x) := htheta_iter_phi m x hx
        _ = iterFn M.phiInv m (iterFn M.phi m b) := by rw [hbm]
        _ = b := hcancel m b hb_mem
    exact M.theta_ne b hb_eq
  · let m := k / 2
    have hkm : k = m + (1 + m) := by omega
    let b := iterFn M.phi m x
    have hb_mem : b ∈ M.crosses := hphi_perm.iter_mem hx m
    have hbm : iterFn M.phi m (M.phi b) = M.theta x := by
      simp only [b]
      have hstep1 : M.phi (iterFn M.phi m x) = iterFn M.phi (1 + m) x := by
        rw [iterFn_add]; rfl
      rw [hstep1, ← iterFn_add, ← hkm]
      exact hk
    have hphi_b : M.phi b = M.theta b := by
      calc M.phi b = iterFn M.phiInv m (iterFn M.phi m (M.phi b)) := (hcancel m (M.phi b) (hphi_perm.mem_f b hb_mem)).symm
        _ = iterFn M.phiInv m (M.theta x) := by rw [hbm]
        _ = M.theta (iterFn M.phi m x) := (htheta_iter_phi m x hx).symm
    let c := theta0 (sigma0 b)
    have hc_mem : c ∈ M.crosses := by
      simp only [c]; rw [← M.theta_sigma_eq]; exact Valid.crosses_mem_theta (Valid.crosses_mem_sigma hb_mem)
    have htau_c : M.tau c = M.sigma c := by
      have hsc : M.sigma c = M.theta b := by
        simp only [c]; rw [← M.theta_sigma_eq, M.theta_sigma_comm, M.sigma_invol]
      rw [hsc]; exact hphi_b
    exact h.tau_disjoint_sigma c hc_mem ⟨1, by simpa [iterFn] using htau_c⟩

def delete (M : Premap) (e : Nat) : Premap :=
  let S := edgeCrosses e
  { edges := M.edges.erase e
    oriDual := M.oriDual
    tau := skipList M.tau S
    tauInv := skipList M.tauInv S
    emptyV := M.emptyV + emptyBySkip M.tau M.crosses S / 2 }

def contract (M : Premap) (e : Nat) : Premap :=
  (M.dual.delete e).dual

theorem dual_delete (M : Premap) (e : Nat) : (M.delete e).dual = M.dual.contract e := by
  unfold contract
  rw [dual_dual]

theorem dual_contract (M : Premap) (e : Nat) : (M.contract e).dual = M.dual.delete e := by
  unfold contract
  rw [dual_dual]

def vCount (M : Premap) : Nat := cycleCount M.tau M.crosses / 2 + M.emptyV
def bCount (M : Premap) : Nat := cycleCount M.phi M.crosses / 2 + M.emptyV

theorem bCount_eq_vCount_dual (M : Premap) : M.bCount = M.dual.vCount := rfl

theorem Valid.cycleCount_tau_even {M : Premap} (h : M.Valid) :
    cycleCount M.tau M.crosses % 2 = 0 := by
  let L := M.crosses.filter (isMinInOrbit M.tau M.crosses)
  have hL_nd : L.Nodup := h.tau_perm.nodup.sublist List.filter_sublist
  have hpartner : ∀ x ∈ L, ∃ y ∈ L, sameOrbit M.tau (M.sigma x) y ∧ isMinInOrbit M.tau M.crosses y = true := by
    intro x hx
    have hx_c : x ∈ M.crosses := (List.mem_filter.mp hx).1
    rcases h.tau_perm.exists_orbitMin (Valid.crosses_mem_sigma hx_c) with ⟨y, hy_c, hsy, hy_min⟩
    exact ⟨y, List.mem_filter.mpr ⟨hy_c, hy_min⟩, hsy, hy_min⟩
  -- Define canonical partner function using min of orbit of (M.sigma x)
  -- Since L is finite, use Classical.choose or explicit min! Explicit min is 3 lines:
  let partner (x : Nat) : Nat :=
    (M.crosses.filter (fun y => sameOrbitB M.tau M.crosses (M.sigma x) y && isMinInOrbit M.tau M.crosses y)).headD 0
  have hinv : ∀ x ∈ L, partner x ∈ L ∧ partner (partner x) = x ∧ partner x ≠ x := by
    intro x hx
    have hx_c : x ∈ M.crosses := (List.mem_filter.mp hx).1
    have hx_min : isMinInOrbit M.tau M.crosses x = true := (List.mem_filter.mp hx).2
    have hsig_c : M.sigma x ∈ M.crosses := Valid.crosses_mem_sigma hx_c
    have hfilt_eq : ∀ z ∈ M.crosses, ∀ hz_min : isMinInOrbit M.tau M.crosses z = true,
        M.crosses.filter (fun y => sameOrbitB M.tau M.crosses z y && isMinInOrbit M.tau M.crosses y) =
        M.crosses.filter (fun y => sameOrbitB M.tau M.crosses z y && isMinInOrbit M.tau M.crosses y) := fun _ _ _ => rfl
    -- Prove uniqueness of min in orbit of z:
    have unique_min : ∀ z ∈ M.crosses, ∃ m ∈ L,
        M.crosses.filter (fun y => sameOrbitB M.tau M.crosses z y && isMinInOrbit M.tau M.crosses y) = [m] ∧
        sameOrbit M.tau z m := by
      intro z hz
      rcases h.tau_perm.exists_orbitMin hz with ⟨m, hm_c, hzm, hm_min⟩
      have hm_L : m ∈ L := List.mem_filter.mpr ⟨hm_c, hm_min⟩
      refine ⟨m, hm_L, ?_, hzm⟩
      have hcongr : M.crosses.filter (fun y => sameOrbitB M.tau M.crosses z y && isMinInOrbit M.tau M.crosses y) =
                    M.crosses.filter (fun y => y == m) := by
        apply List.filter_congr
        intro y hy
        have h_iff : sameOrbitB M.tau M.crosses z y = true ∧ isMinInOrbit M.tau M.crosses y = true ↔ y = m := by
          rw [h.tau_perm.sameOrbitB_iff hz, h.tau_perm.isMinInOrbit_iff hy]
          constructor
          · rintro ⟨hzy, hy_min⟩
            have hym : sameOrbit M.tau y m := sameOrbit_trans M.tau (h.tau_perm.sameOrbit_symm hz hzy) hzm
            have hmy : sameOrbit M.tau m y := h.tau_perm.sameOrbit_symm hy hym
            exact Nat.le_antisymm (hy_min m hym) ((h.tau_perm.isMinInOrbit_iff hm_c).mp hm_min y hmy)
          · rintro rfl
            exact ⟨hzm, (h.tau_perm.isMinInOrbit_iff hm_c).mp hm_min⟩
        cases h1 : sameOrbitB M.tau M.crosses z y <;> cases h2 : isMinInOrbit M.tau M.crosses y <;>
          by_cases h3 : y = m <;> simp_all
      rw [hcongr]
      exact filter_eq_sing_of_mem_nodup M.crosses m h.tau_perm.nodup hm_c
    rcases unique_min (M.sigma x) hsig_c with ⟨p, hp_L, hp_filt, hsig_p⟩
    have hp_eq : partner x = p := by dsimp only [partner]; rw [hp_filt]; rfl
    rw [hp_eq]
    have hp_c : p ∈ M.crosses := (List.mem_filter.mp hp_L).1
    -- Show sameOrbit (M.sigma p) x:
    have hsig_orb : sameOrbit M.tau (M.sigma p) x := by
      have hps : sameOrbit M.tau p (M.sigma x) := h.tau_perm.sameOrbit_symm hsig_c hsig_p
      rcases hps with ⟨k, hk⟩
      have hcomm : ∀ n w, w ∈ M.crosses → iterFn M.tauInv n (M.sigma w) = M.sigma (iterFn M.tau n w) := by
        intro n
        induction n with
        | zero => intro w _; rfl
        | succ n ih =>
          intro w hw
          simp only [iterFn]
          have h1 : M.tauInv (M.sigma w) = M.sigma (M.tau w) := by
            have := h.tau_sigma (M.tau w) (h.tau_perm.mem_f w hw)
            rw [h.tau_perm.left_inv w hw] at this
            have := congrArg M.tauInv this
            rw [h.tau_perm.left_inv _ (Valid.crosses_mem_sigma (h.tau_perm.mem_f w hw))] at this
            exact this.symm
          rw [h1]
          exact ih (M.tau w) (h.tau_perm.mem_f w hw)
      have hinv_k : iterFn M.tauInv k (M.sigma p) = x := by
        rw [hcomm k p hp_c, hk, M.sigma_invol]
      have hinv_to_tau : ∀ n w, w ∈ M.crosses → sameOrbit M.tau (iterFn M.tauInv n w) w := by
        intro n
        induction n with
        | zero => intro w _; exact sameOrbit_refl _ _
        | succ n ih =>
          intro w hw
          simp only [iterFn]
          have hstep : sameOrbit M.tau (M.tauInv w) w := ⟨1, by simp [iterFn, h.tau_perm.right_inv w hw]⟩
          exact sameOrbit_trans M.tau (ih (M.tauInv w) (h.tau_perm.mem_fInv w hw)) hstep
      have h_x_sigp := hinv_to_tau k (M.sigma p) (Valid.crosses_mem_sigma hp_c)
      rw [hinv_k] at h_x_sigp
      exact h.tau_perm.sameOrbit_symm hx_c h_x_sigp
    rcases unique_min (M.sigma p) (Valid.crosses_mem_sigma hp_c) with ⟨q, hq_L, hq_filt, hsig_q⟩
    have hq_eq : partner p = q := by dsimp only [partner]; rw [hq_filt]; rfl
    have hq_c : q ∈ M.crosses := (List.mem_filter.mp hq_L).1
    have hq_min : isMinInOrbit M.tau M.crosses q = true := (List.mem_filter.mp hq_L).2
    have hqx : sameOrbit M.tau q x := sameOrbit_trans M.tau (h.tau_perm.sameOrbit_symm (Valid.crosses_mem_sigma hp_c) hsig_q) hsig_orb
    have hxq : sameOrbit M.tau x q := h.tau_perm.sameOrbit_symm hq_c hqx
    have hqx_eq : q = x := Nat.le_antisymm
      ((h.tau_perm.isMinInOrbit_iff hq_c).mp hq_min x hqx)
      ((h.tau_perm.isMinInOrbit_iff hx_c).mp hx_min q hxq)
    have hp_ne : p ≠ x := fun hpx => h.tau_disjoint_sigma x hx_c (h.tau_perm.sameOrbit_symm hsig_c (hpx ▸ hsig_p))
    exact ⟨hp_L, hq_eq.trans hqx_eq, hp_ne⟩
  exact even_length_of_fpf_invol L.length L partner (Nat.le_refl _) hL_nd hinv

def isFirstOut (f : Nat → Nat) (S : List Nat) (x y : Nat) : Prop :=
  ∃ k, 0 < k ∧ iterFn f k x = y ∧ y ∉ S ∧ ∀ j, 0 < j → j < k → iterFn f j x ∈ S

theorem isFirstOut_unique {f : Nat → Nat} {S : List Nat} {x y₁ y₂ : Nat}
    (h1 : isFirstOut f S x y₁) (h2 : isFirstOut f S x y₂) : y₁ = y₂ := by
  rcases h1 with ⟨k₁, hk1_pos, hk1_eq, hy1_nin, h1_in⟩
  rcases h2 with ⟨k₂, hk2_pos, hk2_eq, hy2_nin, h2_in⟩
  by_cases hlt : k₁ < k₂
  · exact absurd (hk1_eq ▸ h2_in k₁ hk1_pos hlt) hy1_nin
  · by_cases hgt : k₂ < k₁
    · exact absurd (hk2_eq ▸ h1_in k₂ hk2_pos hgt) hy2_nin
    · have heq : k₁ = k₂ := by omega
      rw [← hk1_eq, ← hk2_eq, heq]

theorem sameOrbit_skipList :
    ∀ (S : List Nat) (xs : List Nat) (f fInv : Nat → Nat),
      PermOn xs f fInv → S.Nodup → (∀ s ∈ S, s ∈ xs) →
      ∀ x y, x ∈ S.foldl (fun l s => l.erase s) xs → y ∈ S.foldl (fun l s => l.erase s) xs →
        (sameOrbit (skipList f S) x y ↔ sameOrbit f x y) := by
  intro S
  induction S with
  | nil => intro xs f fInv _ _ _ x y _ _; simp [skipList]
  | cons s ss ih =>
    intro xs f fInv h hndS hsubS x y hx hy
    have hs : s ∈ xs := hsubS s (by simp)
    have hnd_ss : ss.Nodup := (List.nodup_cons.mp hndS).2
    have hs_nin : s ∉ ss := (List.nodup_cons.mp hndS).1
    have hsub_er : ∀ z ∈ ss, z ∈ xs.erase s := fun z hz => by
      refine List.mem_erase_of_ne (fun he => by rw [he] at hz; exact hs_nin hz) |>.mpr (hsubS z (by simp [hz]))
    simp only [List.foldl_cons, skipList] at hx hy ⊢
    by_cases hfix : f s = s
    · have hperm1 := h.perm_erase_fixed hs hfix
      rw [ih (xs.erase s) (skip1 f s) (skip1 fInv s) hperm1 hnd_ss hsub_er x y hx hy]
      -- Show sameOrbit (skip1 f s) x y ↔ sameOrbit f x y when f s = s and x, y ∈ xs.erase s
      have h_fold_mem : ∀ (l : List Nat) (z : Nat), l.Nodup → z ∈ ss.foldl (fun a t => a.erase t) l → z ∈ l := by
        intro l z hndl hz
        have hperm_sub : ∀ (ts a : List Nat), a.Nodup → z ∈ ts.foldl (fun acc t => acc.erase t) a → z ∈ a := by
          intro ts
          induction ts with
          | nil => intro a _ hz'; exact hz'
          | cons t ts ih2 => intro a ha hz'; exact List.mem_of_mem_erase (ih2 _ (List.Nodup.erase t ha) hz')
        exact hperm_sub ss l hndl hz
      have hx_er : x ∈ xs.erase s := h_fold_mem (xs.erase s) x (List.Nodup.erase s h.nodup) hx
      have hy_er : y ∈ xs.erase s := h_fold_mem (xs.erase s) y (List.Nodup.erase s h.nodup) hy
      have hx_xs := List.mem_of_mem_erase hx_er
      have hx_ne : x ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hx_er)
      constructor
      · exact skip1_sameOrbit_imp s x y
      · rintro ⟨k, hk⟩
        have hiter_s : ∀ n, iterFn f n s = s := fun n => by
          induction n with
          | zero => rfl
          | succ n ih2 => rw [iterFn_succ, ih2, hfix]
        refine ⟨k, ?_⟩
        suffices ∀ n z, z ∈ xs → z ≠ s → iterFn f n z = y → iterFn (skip1 f s) n z = y from
          this k x hx_xs hx_ne hk
        intro n
        induction n with
        | zero => intro z _ _ hz; exact hz
        | succ n ih2 =>
          intro z hz hzne hzk
          simp only [iterFn] at hzk ⊢
          have hfz_ne : f z ≠ s := fun he => hzne (h.iter_inj hz hs 1 (he.trans hfix.symm))
          have hstep : skip1 f s z = f z := by simp [skip1, hfz_ne]
          rw [hstep]
          exact ih2 (f z) (h.mem_f z hz) hfz_ne hzk
    · have hperm1 := h.perm_erase_skip1 hs hfix
      rw [ih (xs.erase s) (skip1 f s) (skip1 fInv s) hperm1 hnd_ss hsub_er x y hx hy]
      have h_fold_mem : ∀ (ts a : List Nat) (z : Nat), a.Nodup → z ∈ ts.foldl (fun acc t => acc.erase t) a → z ∈ a := by
        intro ts
        induction ts with
        | nil => intro a z _ hz'; exact hz'
        | cons t ts ih2 => intro a z ha hz'; exact List.mem_of_mem_erase (ih2 _ z (List.Nodup.erase t ha) hz')
      have hx_er := h_fold_mem ss (xs.erase s) x (List.Nodup.erase s h.nodup) hx
      have hy_er := h_fold_mem ss (xs.erase s) y (List.Nodup.erase s h.nodup) hy
      exact h.sameOrbit_skip1_of_ne hs hfix hx_er hy_er

theorem isFirstOut_skipList :
    ∀ (S : List Nat) (xs : List Nat) (f fInv : Nat → Nat),
      PermOn xs f fInv → S.Nodup → (∀ s ∈ S, s ∈ xs) →
      ∀ x ∈ S.foldl (fun l s => l.erase s) xs,
        isFirstOut f S x (skipList f S x) := by
  intro S
  induction S with
  | nil =>
    intro xs f fInv _ _ _ x _
    refine ⟨1, Nat.one_pos, rfl, by simp, fun j hj1 hj2 => by omega⟩
  | cons s ss ih =>
    intro xs f fInv h hndS hsubS x hx
    have hs : s ∈ xs := hsubS s (by simp)
    have hnd_ss : ss.Nodup := (List.nodup_cons.mp hndS).2
    have hs_nin : s ∉ ss := (List.nodup_cons.mp hndS).1
    have hsub_er : ∀ z ∈ ss, z ∈ xs.erase s := fun z hz => by
      refine List.mem_erase_of_ne (fun he => by rw [he] at hz; exact hs_nin hz) |>.mpr (hsubS z (by simp [hz]))
    have hperm1 : PermOn (xs.erase s) (skip1 f s) (skip1 fInv s) := by
      by_cases hfix : f s = s
      · exact h.perm_erase_fixed hs hfix
      · exact h.perm_erase_skip1 hs hfix
    simp only [List.foldl_cons, skipList] at hx ⊢
    rcases ih (xs.erase s) (skip1 f s) (skip1 fInv s) hperm1 hnd_ss hsub_er x hx with ⟨k, hk_pos, hk_eq, hy_nin_ss, hk_in⟩
    -- Need to convert iterFn (skip1 f s) k x = y into iterFn f m x = y with all intermediate steps in s :: ss!
    have hx_er : x ∈ xs.erase s := by
      have h_fold_mem : ∀ (ts a : List Nat) (z : Nat), a.Nodup → z ∈ ts.foldl (fun acc t => acc.erase t) a → z ∈ a := by
        intro ts
        induction ts with
        | nil => intro a z _ hz'; exact hz'
        | cons t ts ih2 => intro a z ha hz'; exact List.mem_of_mem_erase (ih2 _ z (List.Nodup.erase t ha) hz')
      exact h_fold_mem ss (xs.erase s) x (List.Nodup.erase s h.nodup) hx
    have hy_er : skipList (skip1 f s) ss x ∈ xs.erase s := by
      rw [← hk_eq]; exact hperm1.iter_mem hx_er k
    have hy_ne_s : skipList (skip1 f s) ss x ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hy_er)
    have hy_nin : skipList (skip1 f s) ss x ∉ s :: ss := by
      simp [List.mem_cons, hy_ne_s, hy_nin_ss]
    -- Prove by induction on k that ∀ z, z ∈ xs.erase s → (∀ j, 0 < j → j < k → iterFn (skip1 f s) j z ∈ ss) →
    --   ∃ m, 0 < m ∧ iterFn f m z = iterFn (skip1 f s) k z ∧ ∀ r, 0 < r → r < m → iterFn f r z ∈ s :: ss
    suffices ∀ (n : Nat) (z : Nat), 0 < n → z ∈ xs.erase s →
        (∀ j, 0 < j → j < n → iterFn (skip1 f s) j z ∈ ss) →
        ∃ m, 0 < m ∧ iterFn f m z = iterFn (skip1 f s) n z ∧ ∀ r, 0 < r → r < m → iterFn f r z ∈ s :: ss by
      rcases this k x hk_pos hx_er hk_in with ⟨m, hm_pos, hm_eq, hm_in⟩
      exact ⟨m, hm_pos, hm_eq.trans hk_eq, hy_nin, hm_in⟩
    intro n
    induction n with
    | zero => intro _ h0; omega
    | succ n ih2 =>
      intro z _hnpos hz_er h_in
      by_cases hn0 : n = 0
      · subst hn0
        by_cases hfz : f z = s
        · refine ⟨2, by omega, ?_, fun r hr1 hr2 => ?_⟩
          · simp only [iterFn, skip1, beq_iff_eq, hfz, ↓reduceIte]
          · have hr : r = 1 := by omega
            subst hr; simp only [iterFn, hfz]; exact List.mem_cons_self
        · refine ⟨1, by omega, ?_, fun r hr1 hr2 => by omega⟩
          simp only [iterFn, skip1, beq_iff_eq, hfz, ↓reduceIte]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        let z₁ := skip1 f s z
        have hz1_er : z₁ ∈ xs.erase s := hperm1.mem_f z hz_er
        have hz1_ss : z₁ ∈ ss := by
          have := h_in 1 Nat.one_pos (by omega)
          simpa [iterFn] using this
        have h_in1 : ∀ j, 0 < j → j < n → iterFn (skip1 f s) j z₁ ∈ ss := by
          intro j hj1 hj2
          have := h_in (j + 1) (by omega) (by omega)
          simpa [iterFn] using this
        rcases ih2 z₁ hn_pos hz1_er h_in1 with ⟨m₁, hm1_pos, hm1_eq, hm1_in⟩
        by_cases hfz : f z = s
        · refine ⟨m₁ + 2, by omega, ?_, fun r hr1 hr2 => ?_⟩
          · have hz1_eq : z₁ = f s := by simp [z₁, skip1, hfz]
            have hstep : iterFn (skip1 f s) (n + 1) z = iterFn (skip1 f s) n z₁ := rfl
            rw [hstep, ← hm1_eq, hz1_eq, ← hfz]
            rw [iterFn_add]; rfl
          · by_cases hr1' : r = 1
            · subst hr1'; simp [iterFn, hfz]
            · by_cases hr2' : r = 2
              · subst hr2'; simp only [iterFn]; rw [hfz]; exact List.mem_cons_of_mem s (by
                  have hz1_eq : z₁ = f s := by simp [z₁, skip1, hfz]
                  rw [← hz1_eq]; exact hz1_ss)
              · have hr_sub : 0 < r - 2 ∧ r - 2 < m₁ := by omega
                have hr_eq : r = (r - 2) + 2 := by omega
                rw [hr_eq, iterFn_add]
                have hz1_eq : z₁ = f s := by simp [z₁, skip1, hfz]
                have h2 : iterFn f 2 z = z₁ := by simp [iterFn, hfz, hz1_eq]
                rw [h2]
                exact hm1_in (r - 2) hr_sub.1 hr_sub.2
        · refine ⟨m₁ + 1, by omega, ?_, fun r hr1 hr2 => ?_⟩
          · have hz1_eq : z₁ = f z := by simp [z₁, skip1, hfz]
            have hstep : iterFn (skip1 f s) (n + 1) z = iterFn (skip1 f s) n z₁ := rfl
            rw [hstep, ← hm1_eq, hz1_eq]
            rw [iterFn_add]; rfl
          · by_cases hr1' : r = 1
            · subst hr1'; have hz1_eq : z₁ = f z := by simp [z₁, skip1, hfz]
              simp only [iterFn]; rw [← hz1_eq]; exact List.mem_cons_of_mem s hz1_ss
            · have hr_sub : 0 < r - 1 ∧ r - 1 < m₁ := by omega
              have hr_eq : r = (r - 1) + 1 := by omega
              rw [hr_eq, iterFn_add]
              have hz1_eq : z₁ = f z := by simp [z₁, skip1, hfz]
              have h1 : iterFn f 1 z = z₁ := by simp [iterFn, hz1_eq]
              rw [h1]
              exact hm1_in (r - 1) hr_sub.1 hr_sub.2

theorem Valid.delete {M : Premap} (h : M.Valid) {e : Nat} (he : e ∈ M.edges) :
    (M.delete e).Valid := by
  let S := edgeCrosses e
  have hS_nd : S.Nodup := edgeCrosses_nodup e
  have hS_sub : ∀ s ∈ S, s ∈ M.crosses := fun s hs => by
    unfold crosses; rw [mem_activeCrosses_iff]; rw [mem_edgeCrosses_iff] at hs; exact hs ▸ he
  have h_aux := cycleCount_skipList_aux S M.crosses M.tau M.tauInv h.tau_perm hS_sub hS_nd
  have h_perm_er : (M.delete e).crosses.Perm (S.foldl (fun l s => l.erase s) M.crosses) :=
    perm_activeCrosses_erase M.edges h.edges_nodup he
  have htau_perm' : PermOn (M.delete e).crosses (M.delete e).tau (M.delete e).tauInv := by
    have hp := h_aux.1
    refine ⟨activeCrosses_nodup _ (List.Nodup.erase e h.edges_nodup), ?_, ?_, ?_, ?_⟩
    · intro x hx; exact h_perm_er.mem_iff.mpr (hp.mem_f x (h_perm_er.mem_iff.mp hx))
    · intro x hx; exact h_perm_er.mem_iff.mpr (hp.mem_fInv x (h_perm_er.mem_iff.mp hx))
    · intro x hx; exact hp.left_inv x (h_perm_er.mem_iff.mp hx)
    · intro x hx; exact hp.right_inv x (h_perm_er.mem_iff.mp hx)
  have hS_sigma : ∀ z, z ∈ S ↔ M.sigma z ∈ S := fun z => by
    simp only [S, mem_edgeCrosses_iff, M.sigma_div4]
  have htau_sig : ∀ x ∈ (M.delete e).crosses,
      (M.delete e).tau ((M.delete e).sigma x) = (M.delete e).sigma ((M.delete e).tauInv x) := by
    intro x hx
    have hsig_eq : (M.delete e).sigma = M.sigma := rfl
    rw [hsig_eq]
    have hx_fold : x ∈ S.foldl (fun l s => l.erase s) M.crosses := h_perm_er.mem_iff.mp hx
    have hsig_del : M.sigma x ∈ (M.delete e).crosses := Valid.crosses_mem_sigma hx
    have hsig_fold : M.sigma x ∈ S.foldl (fun l s => l.erase s) M.crosses := h_perm_er.mem_iff.mp hsig_del
    have h_fo1 := isFirstOut_skipList S M.crosses M.tau M.tauInv h.tau_perm hS_nd hS_sub (M.sigma x) hsig_fold
    have hinv_perm : PermOn M.crosses M.tauInv M.tau :=
      ⟨h.tau_perm.nodup, h.tau_perm.mem_fInv, h.tau_perm.mem_f, h.tau_perm.right_inv, h.tau_perm.left_inv⟩
    have h_fo2 := isFirstOut_skipList S M.crosses M.tauInv M.tau hinv_perm hS_nd hS_sub x hx_fold
    -- Prove isFirstOut M.tau S (M.sigma x) (M.sigma (skipList M.tauInv S x))
    have hcomm : ∀ n w, w ∈ M.crosses → iterFn M.tau n (M.sigma w) = M.sigma (iterFn M.tauInv n w) := by
      intro n
      induction n with
      | zero => intro w _; rfl
      | succ n ih =>
        intro w hw
        simp only [iterFn]
        rw [h.tau_sigma w hw]
        exact ih (M.tauInv w) (h.tau_perm.mem_fInv w hw)
    have hx_M : x ∈ M.crosses := by
      unfold crosses at hx ⊢
      rw [mem_activeCrosses_iff] at hx ⊢
      exact List.mem_of_mem_erase hx
    rcases h_fo2 with ⟨k, hk_pos, hk_eq, hy_nin, hk_in⟩
    have h_fo3 : isFirstOut M.tau S (M.sigma x) (M.sigma (skipList M.tauInv S x)) := by
      refine ⟨k, hk_pos, ?_, ?_, ?_⟩
      · rw [hcomm k x hx_M, hk_eq]
      · intro hsin; exact hy_nin ((hS_sigma _).mpr hsin)
      · intro j hj1 hj2
        rw [hcomm j x hx_M]
        exact (hS_sigma _).mp (hk_in j hj1 hj2)
    exact isFirstOut_unique h_fo1 h_fo3
  have hdisj : ∀ x ∈ (M.delete e).crosses, ¬ sameOrbit (M.delete e).tau x ((M.delete e).sigma x) := by
    intro x hx
    have hsig_eq : (M.delete e).sigma = M.sigma := rfl
    rw [hsig_eq]
    have hx_fold := h_perm_er.mem_iff.mp hx
    have hsig_fold := h_perm_er.mem_iff.mp (Valid.crosses_mem_sigma hx)
    have hx_M : x ∈ M.crosses := by
      unfold crosses at hx ⊢
      rw [mem_activeCrosses_iff] at hx ⊢
      exact List.mem_of_mem_erase hx
    change ¬ sameOrbit (skipList M.tau S) x (M.sigma x)
    rw [sameOrbit_skipList S M.crosses M.tau M.tauInv h.tau_perm hS_nd hS_sub x (M.sigma x) hx_fold hsig_fold]
    exact h.tau_disjoint_sigma x hx_M
  exact ⟨List.Nodup.erase e h.edges_nodup, htau_perm', htau_sig, hdisj⟩

theorem Valid.contract {M : Premap} (h : M.Valid) {e : Nat} (he : e ∈ M.edges) :
    (M.contract e).Valid :=
  (h.dual.delete he).dual

theorem Valid.vCount_delete {M : Premap} (h : M.Valid) {e : Nat} (he : e ∈ M.edges) :
    (M.delete e).vCount = M.vCount := by
  let S := edgeCrosses e
  have hS_nd : S.Nodup := edgeCrosses_nodup e
  have hS_sub : ∀ s ∈ S, s ∈ M.crosses := fun s hs => by
    unfold crosses; rw [mem_activeCrosses_iff]; rw [mem_edgeCrosses_iff] at hs; exact hs ▸ he
  have h_aux := cycleCount_skipList_aux S M.crosses M.tau M.tauInv h.tau_perm hS_sub hS_nd
  have h_perm_er : (M.delete e).crosses.Perm (S.foldl (fun l s => l.erase s) M.crosses) :=
    perm_activeCrosses_erase M.edges h.edges_nodup he
  have hcc_eq : cycleCount (M.delete e).tau (M.delete e).crosses =
      cycleCount (skipList M.tau S) (S.foldl (fun l s => l.erase s) M.crosses) :=
    cycleCount_perm (h.delete he).tau_perm h_perm_er
  have hcc := h_aux.2
  rw [← hcc_eq] at hcc
  have hev1 : cycleCount M.tau M.crosses % 2 = 0 := h.cycleCount_tau_even
  have hev2 : cycleCount (M.delete e).tau (M.delete e).crosses % 2 = 0 := (h.delete he).cycleCount_tau_even
  dsimp only [S] at hcc
  unfold vCount Premap.delete at *
  simp only at hcc hev2 ⊢
  omega

theorem Valid.bCount_contract {M : Premap} (h : M.Valid) {e : Nat} (he : e ∈ M.edges) :
    (M.contract e).bCount = M.bCount := by
  rw [bCount_eq_vCount_dual, bCount_eq_vCount_dual, dual_contract]
  exact h.dual.vCount_delete he

end Premap

def swap2 (u v x : Nat) : Nat :=
  if x == u then v else if x == v then u else x

theorem swap2_invol (u v x : Nat) : swap2 u v (swap2 u v x) = x := by
  unfold swap2
  by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp_all

theorem swap2_mem {xs : List Nat} {u v x : Nat} (_hu : u ∈ xs) (hv : v ∈ xs) (hx : x ∈ xs) :
    swap2 u v x ∈ xs := by
  unfold swap2
  by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp_all

theorem PermOn.compose_swap2 {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {u v : Nat} (hu : u ∈ xs) (hv : v ∈ xs) :
    PermOn xs (fun x => f (swap2 u v x)) (fun x => swap2 u v (fInv x)) := by
  refine ⟨h.nodup, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact h.mem_f _ (swap2_mem hu hv hx)
  · intro x hx; exact swap2_mem hu hv (h.mem_fInv x hx)
  · intro x hx; rw [h.left_inv _ (swap2_mem hu hv hx), swap2_invol]
  · intro x hx; rw [swap2_invol, h.right_inv x hx]

-- Wait: for cycleCount of (f ∘ swap2 u v) vs f, notice we only need:
-- If we insert/delete u? Even cleaner:
-- Let g x = f (swap2 u v x). Compare (xs.erase u) under skip1 f u vs skip1 g u?
-- Wait: when f v = u (and u ≠ v), skip1 g u = skip1 f u on (xs.erase u), and g u = f v = u!
-- What if f v ≠ u? Let's prove the general transposition lemma by induction on the distance k from v to u in f!
--Wait: if ¬ sameOrbit f u v, then in f' = f ∘ swap2 u v, u and v ARE in the same orbit (since f' v = f u), and (f' ∘ swap2 u v) = f!
-- So proving: (sameOrbit f u v → cycleCount (f ∘ swap2 u v) xs = cycleCount f xs + 1)
-- AUTOMATICALLY proves (¬ sameOrbit f u v → cycleCount f xs = cycleCount (f ∘ swap2 u v) xs + 1) by applying it to g = f ∘ swap2 u v (since g ∘ swap2 u v = f and sameOrbit g u v holds!)!!
theorem PermOn.sameOrbit_compose_swap2_of_not {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {u v : Nat} (_hu : u ∈ xs) (hv : v ∈ xs) (hnot : ¬ sameOrbit f u v) :
    sameOrbit (fun x => f (swap2 u v x)) u v := by
  -- From u, g u = f v; wait: follow f-orbit of v until returning to v!
  -- Actually, in f-orbit of v: v, f v, ..., f^{p-1} v, f^p v = v.
  -- Since ¬ sameOrbit f u v, NONE of f^k v (for k ≥ 0) equals u!
  -- Wait: for any z in f-orbit of v with z ≠ v, swap2 u v z = z, so g z = f z!
  -- And g u = f v, then g^k (f v) = f^k (f v) = f^{k+1} v until reaching v!!
  rcases h.exists_period hv with ⟨p, hp_pos, _, hp_eq⟩
  have hno_u : ∀ k, iterFn f k v ≠ u := fun k hk =>
    hnot (h.sameOrbit_symm hv ⟨k, hk⟩)
  have hg_u : f (swap2 u v u) = f v := by
    simp [swap2]
  have hiter_f_eq_g : ∀ m z, (∀ j, j < m → iterFn f j z ≠ u ∧ iterFn f j z ≠ v) →
      iterFn (fun x => f (swap2 u v x)) m z = iterFn f m z := by
    intro m
    induction m with
    | zero => intro z _; rfl
    | succ m ih =>
      intro z havoid
      simp only [iterFn]
      have h0 := havoid 0 (Nat.zero_lt_succ m)
      have hswap : swap2 u v z = z := by
        unfold swap2
        have hne1 : z ≠ u := h0.1
        have hne2 : z ≠ v := h0.2
        simp [hne1, hne2]
      rw [hswap]
      apply ih (f z)
      intro j hj
      have := havoid (j + 1) (by omega)
      simpa [iterFn] using this
  -- Let p_min be the smallest k > 0 with iterFn f k v = v. Actually use strong rec or any k!
  -- Even simpler: let k be the smallest k ≥ 1 such that iterFn f k v = v (exists since p ≥ 1 works).
  have hex : ∃ m, 0 < m ∧ iterFn f m v = v ∧ ∀ j, 0 < j → j < m → iterFn f j v ≠ v := by
    suffices ∀ bound, (∃ p', 0 < p' ∧ p' ≤ bound ∧ iterFn f p' v = v) →
        ∃ m, 0 < m ∧ iterFn f m v = v ∧ ∀ j, 0 < j → j < m → iterFn f j v ≠ v from
      this xs.length ⟨p, hp_pos, by omega, hp_eq⟩
    intro bound
    induction bound using Nat.strongRecOn with
    | ind b ih =>
      rintro ⟨p', hp1, hp2, hp3⟩
      by_cases hmin : ∀ j, 0 < j → j < p' → iterFn f j v ≠ v
      · exact ⟨p', hp1, hp3, hmin⟩
      · have h2 : ∃ j, 0 < j ∧ j < p' ∧ iterFn f j v = v := by
          apply Classical.byContradiction
          intro hno
          exact hmin (fun j hj1 hj2 heq => hno ⟨j, hj1, hj2, heq⟩)
        rcases h2 with ⟨j, hj1, hj2, hj3⟩
        exact ih j (Nat.lt_of_lt_of_le hj2 hp2) ⟨j, hj1, Nat.le_refl j, hj3⟩
  rcases hex with ⟨m, hm_pos, hm_eq, hm_min⟩
  refine ⟨m, ?_⟩
  cases m with
  | zero => omega
  | succ m' =>
    simp only [iterFn]
    rw [hg_u]
    have h_av : ∀ j, j < m' → iterFn f j (f v) ≠ u ∧ iterFn f j (f v) ≠ v := by
      intro j hj
      constructor
      · have := hno_u (j + 1); simpa [iterFn] using this
      · have := hm_min (j + 1) (by omega) (by omega); simpa [iterFn] using this
    rw [hiter_f_eq_g m' (f v) h_av]
    exact hm_eq

theorem PermOn.cycleCount_compose_swap2_same_aux :
    ∀ (n : Nat) (xs : List Nat) (f fInv : Nat → Nat),
      xs.length ≤ n → PermOn xs f fInv → ∀ u v, u ∈ xs → v ∈ xs → u ≠ v → sameOrbit f u v →
      cycleCount (fun x => f (swap2 u v x)) xs = cycleCount f xs + 1 := by
  intro n
  induction n with
  | zero =>
    intro xs _ _ hlen _ u _ hu _ _ _
    cases xs with
    | nil => simp at hu
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs f fInv hlen h u v hu hv hne hso
    let g := fun x => f (swap2 u v x)
    have hg_perm := h.compose_swap2 hu hv
    by_cases hfv : f v = u
    · -- f v = u => g u = u!
      have hgu : g u = u := by simp [g, swap2, hfv]
      have hfu_ne : f u ≠ u := fun hfu => hne (h.iter_inj hu hv 1 (hfu.trans hfv.symm))
      have hcc_f := h.cycleCount_skip1_ne hu hfu_ne
      have hcc_g := hg_perm.cycleCount_skip1_fixed hu hgu
      have hskip_eq : ∀ x ∈ xs.erase u, skip1 g u x = skip1 f u x := by
        intro x hx
        have hx_xs := List.mem_of_mem_erase hx
        have hx_ne : x ≠ u := fun he => h.nodup.not_mem_erase (he ▸ hx)
        unfold skip1 g
        by_cases hxv : x = v
        · subst hxv
          have hsw : swap2 u x x = u := by simp [swap2]
          simp only [hsw, beq_iff_eq, hfu_ne, ↓reduceIte, hfv, beq_self_eq_true]
        · have hsw : swap2 u v x = x := by simp [swap2, hx_ne, hxv]
          have hfx_ne : f x ≠ u := fun hfx => hxv (h.iter_inj hx_xs hv 1 (hfx.trans hfv.symm))
          simp [hsw, hfx_ne]
      have hcc_congr := cycleCount_congr (hg_perm.perm_erase_fixed hu hgu) hskip_eq
      rw [hcc_g, hcc_congr, ← hcc_f]
      omega
    · by_cases hfu_v : f u = v
      · -- f u = v => g v = v!
        have hgv : g v = v := by simp [g, swap2, hne.symm, hfu_v]
        have hfv_ne : f v ≠ v := fun hfv_eq => hne (h.iter_inj hv hu 1 (hfv_eq.trans hfu_v.symm)).symm
        have hcc_f := h.cycleCount_skip1_ne hv hfv_ne
        have hcc_g := hg_perm.cycleCount_skip1_fixed hv hgv
        have hskip_eq : ∀ x ∈ xs.erase v, skip1 g v x = skip1 f v x := by
          intro x hx
          have hx_xs := List.mem_of_mem_erase hx
          have hx_ne : x ≠ v := fun he => h.nodup.not_mem_erase (he ▸ hx)
          unfold skip1 g
          by_cases hxu : x = u
          · subst hxu; simp [swap2, hfu_v, hfv_ne]
          · have hsw : swap2 u v x = x := by simp [swap2, hxu, hx_ne]
            have hfx_ne : f x ≠ v := fun hfx => hxu (h.iter_inj hx_xs hu 1 (hfx.trans hfu_v.symm))
            simp [hsw, hfx_ne]
        have hcc_congr := cycleCount_congr (hg_perm.perm_erase_fixed hv hgv) hskip_eq
        rw [hcc_g, hcc_congr, ← hcc_f]
        omega
      · -- f v ≠ u and f u ≠ v!
        have hfv_ne : f v ≠ v := by
          intro hfv_eq
          rcases hso with ⟨k, hk⟩
          have hvu : sameOrbit f v u := h.sameOrbit_symm hu ⟨k, hk⟩
          rcases hvu with ⟨m, hm⟩
          have hconst : ∀ r, iterFn f r v = v := fun r => by
            induction r with
            | zero => rfl
            | succ r ih2 => rw [iterFn_succ, ih2, hfv_eq]
          rw [hconst m] at hm
          exact hne hm.symm
        have hgv_ne : g v ≠ v := by simp [g, swap2, hne.symm, hfu_v]
        have hcc_f := h.cycleCount_skip1_ne hv hfv_ne
        have hcc_g := hg_perm.cycleCount_skip1_ne hv hgv_ne
        let f₁ := skip1 f v
        let f₁Inv := skip1 fInv v
        let xs' := xs.erase v
        have hperm1 := h.perm_erase_skip1 hv hfv_ne
        have hperm1_g := hg_perm.perm_erase_skip1 hv hgv_ne
        let v' := fInv v
        have hv'_ne_v : v' ≠ v := fun he => by
          have h1 := congrArg f he
          rw [h.right_inv v hv] at h1
          exact hfv_ne h1.symm
        have hv'_ne_u : v' ≠ u := fun he => by
          have h1 := congrArg f he
          rw [h.right_inv v hv] at h1
          exact hfu_v h1.symm
        have hu_er : u ∈ xs' := List.mem_erase_of_ne hne |>.mpr hu
        have hv'_er : v' ∈ xs' := List.mem_erase_of_ne hv'_ne_v |>.mpr (h.mem_fInv v hv)
        have hskip_eq : ∀ x ∈ xs', skip1 g v x = f₁ (swap2 u v' x) := by
          intro x hx
          have hx_xs := List.mem_of_mem_erase hx
          have hx_ne : x ≠ v := fun he => h.nodup.not_mem_erase (he ▸ hx)
          unfold f₁ g skip1
          by_cases hxu : x = u
          · have hsw1 : swap2 u v x = v := by simp [swap2, hxu]
            have hsw2 : swap2 u v' x = v' := by simp [swap2, hxu]
            have hfv'_v : f v' = v := h.right_inv v hv
            simp only [hsw1, hsw2, beq_iff_eq, hfv_ne, ↓reduceIte, hfv'_v]
          · by_cases hxv' : x = v'
            · have hfx_v : f x = v := by rw [hxv']; exact h.right_inv v hv
              have hsw1 : swap2 u v' x = u := by simp [swap2, hxv']
              have hsw2 : swap2 u v x = x := by simp [swap2, hxu, hx_ne]
              have hgv_eq : f (swap2 u v v) = f u := by simp [swap2, hne.symm]
              simp only [hsw1, hsw2, beq_iff_eq, hfx_v, hfu_v, ↓reduceIte, hgv_eq]
            · have hfx_ne : f x ≠ v := fun hfx => hxv' (by
                calc x = fInv (f x) := (h.left_inv x hx_xs).symm
                  _ = fInv v := by rw [hfx])
              have hsw1 : swap2 u v' x = x := by simp [swap2, hxu, hxv']
              have hsw2 : swap2 u v x = x := by simp [swap2, hxu, hx_ne]
              simp only [hsw1, hsw2, beq_iff_eq, hfx_ne, ↓reduceIte]
        have hcc_congr := cycleCount_congr hperm1_g hskip_eq
        have hso_uv' : sameOrbit f u v' :=
          sameOrbit_trans f hso (h.sameOrbit_symm (h.mem_fInv v hv) ⟨1, by simp only [iterFn, v']; exact h.right_inv v hv⟩)
        have hso1 : sameOrbit f₁ u v' :=
          (h.sameOrbit_skip1_of_ne hv hfv_ne hu_er hv'_er).mpr hso_uv'
        have hlen_er : xs'.length ≤ n := by
          dsimp only [xs']
          rw [List.length_erase_of_mem hv]
          have := List.length_pos_of_mem hv
          omega
        have hih := ih xs' f₁ f₁Inv hlen_er hperm1 u v' hu_er hv'_er hv'_ne_u.symm hso1
        rw [hcc_g, hcc_congr, hih, ← hcc_f]

theorem PermOn.cycleCount_compose_swap2 {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {u v : Nat} (hu : u ∈ xs) (hv : v ∈ xs) (hne : u ≠ v) :
    (sameOrbit f u v → cycleCount (fun x => f (swap2 u v x)) xs = cycleCount f xs + 1) ∧
    (¬ sameOrbit f u v → cycleCount f xs = cycleCount (fun x => f (swap2 u v x)) xs + 1) := by
  constructor
  · intro hso
    exact h.cycleCount_compose_swap2_same_aux xs.length xs f fInv (Nat.le_refl _) u v hu hv hne hso
  · intro hnot
    let g := fun x => f (swap2 u v x)
    have hg_perm := h.compose_swap2 hu hv
    have hg_so := h.sameOrbit_compose_swap2_of_not hu hv hnot
    have hfg : ∀ x ∈ xs, f x = g (swap2 u v x) := fun x _ => by
      simp [g, swap2_invol]
    have hcc := hg_perm.cycleCount_compose_swap2_same_aux xs.length xs g (fun x => swap2 u v (fInv x))
      (Nat.le_refl _) u v hu hv hne hg_so
    rw [← cycleCount_congr h hfg] at hcc
    exact hcc

theorem emptyBySkip_congr :
    ∀ (S : List Nat) (xs ys : List Nat) (f g : Nat → Nat),
      (∀ x ∈ S, f x = g x) → emptyBySkip f xs S = emptyBySkip g ys S := by
  intro S
  induction S with
  | nil => intro _ _ _ _ _; rfl
  | cons s ss ih =>
    intro xs ys f g hfg
    simp only [emptyBySkip]
    have hs : f s = g s := hfg s (by simp)
    rw [hs]
    congr 1
    apply ih (xs.erase s) (ys.erase s)
    intro x hx
    unfold skip1
    rw [hfg x (by simp [hx]), hs]

namespace Premap

inductive EdgeType where
  | nonLoop
  | untwistedLoop
  | twistedLoop
  deriving DecidableEq

def edgeType (M : Premap) (e : Nat) : EdgeType :=
  let a := 4 * e
  let ta := M.theta a
  let tsa := M.theta (M.sigma a)
  if sameOrbitB M.tau M.crosses a ta then EdgeType.twistedLoop
  else if sameOrbitB M.tau M.crosses a tsa then EdgeType.untwistedLoop
  else EdgeType.nonLoop

def tauSwap (M : Premap) (e x : Nat) : Nat :=
  M.tau (if x / 4 == e then theta0 (sigma0 x) else x)

def tauSwapInv (M : Premap) (e x : Nat) : Nat :=
  let y := M.tauInv x
  if y / 4 == e then theta0 (sigma0 y) else y

theorem Valid.tauSwap_perm {M : Premap} (h : M.Valid) {e : Nat} :
    PermOn M.crosses (M.tauSwap e) (M.tauSwapInv e) := by
  refine ⟨h.tau_perm.nodup, ?_, ?_, ?_, ?_⟩
  · intro x hx
    unfold tauSwap
    by_cases hdiv : x / 4 = e
    · simp only [beq_iff_eq, hdiv, ↓reduceIte]
      have hts : theta0 (sigma0 x) ∈ M.crosses := by
        rw [← M.theta_sigma_eq]; exact Valid.crosses_mem_theta (Valid.crosses_mem_sigma hx)
      exact h.tau_perm.mem_f _ hts
    · simp only [beq_iff_eq, hdiv, ↓reduceIte]
      exact h.tau_perm.mem_f x hx
  · intro x hx
    unfold tauSwapInv
    have hy := h.tau_perm.mem_fInv x hx
    by_cases hdiv : M.tauInv x / 4 = e
    · simp only [beq_iff_eq, hdiv, ↓reduceIte]
      rw [← M.theta_sigma_eq]; exact Valid.crosses_mem_theta (Valid.crosses_mem_sigma hy)
    · simp only [beq_iff_eq, hdiv, ↓reduceIte]; exact hy
  · intro x hx
    unfold tauSwap tauSwapInv
    by_cases hdiv : x / 4 = e
    · simp only [beq_iff_eq, hdiv, ↓reduceIte]
      have hts : theta0 (sigma0 x) ∈ M.crosses := by
        rw [← M.theta_sigma_eq]; exact Valid.crosses_mem_theta (Valid.crosses_mem_sigma hx)
      rw [h.tau_perm.left_inv _ hts]
      have hdiv2 : theta0 (sigma0 x) / 4 = e := by rw [theta0_div4, sigma0_div4, hdiv]
      rw [theta0_sigma0_comm] at hdiv2
      rw [theta0_sigma0_comm]
      simp only [hdiv2, ↓reduceIte, theta0_invol, sigma0_invol]
    · simp only [beq_iff_eq, hdiv, ↓reduceIte, h.tau_perm.left_inv x hx]
  · intro x hx
    unfold tauSwap tauSwapInv
    have hy := h.tau_perm.mem_fInv x hx
    by_cases hdiv : M.tauInv x / 4 = e
    · simp only [beq_iff_eq, hdiv, ↓reduceIte]
      have hdiv2 : theta0 (sigma0 (M.tauInv x)) / 4 = e := by rw [theta0_div4, sigma0_div4, hdiv]
      rw [theta0_sigma0_comm] at hdiv2
      rw [theta0_sigma0_comm]
      simp only [hdiv2, ↓reduceIte, theta0_invol, sigma0_invol, h.tau_perm.right_inv x hx]
    · simp only [beq_iff_eq, hdiv, ↓reduceIte, h.tau_perm.right_inv x hx]

theorem Valid.contract_tau_eq_skipList {M : Premap} (h : M.Valid) {e : Nat} (he : e ∈ M.edges) :
    ∀ x ∈ (M.contract e).crosses, (M.contract e).tau x = skipList (M.tauSwap e) (edgeCrosses e) x := by
  intro x hx
  let S := edgeCrosses e
  have hS_nd : S.Nodup := edgeCrosses_nodup e
  have hS_sub : ∀ s ∈ S, s ∈ M.crosses := fun s hs => by
    unfold crosses; rw [mem_activeCrosses_iff]; rw [mem_edgeCrosses_iff] at hs; exact hs ▸ he
  have h_perm_er : (M.delete e).crosses.Perm (S.foldl (fun l s => l.erase s) M.crosses) :=
    perm_activeCrosses_erase M.edges h.edges_nodup he
  have hx_del : x ∈ (M.delete e).crosses := hx
  have hx_fold := h_perm_er.mem_iff.mp hx_del
  have hx_M : x ∈ M.crosses := by
    unfold crosses at hx_del ⊢
    rw [mem_activeCrosses_iff] at hx_del ⊢; exact List.mem_of_mem_erase hx_del
  have hts_M : theta0 (sigma0 x) ∈ M.crosses := by
    rw [← M.theta_sigma_eq]; exact Valid.crosses_mem_theta (Valid.crosses_mem_sigma hx_M)
  have hts_nin_S : theta0 (sigma0 x) ∉ S := by
    simp only [S, mem_edgeCrosses_iff, theta0_div4, sigma0_div4]
    intro hdiv
    unfold crosses at hx_del
    rw [mem_activeCrosses_iff] at hx_del
    exact h.edges_nodup.not_mem_erase (hdiv ▸ hx_del)
  have hts_fold : theta0 (sigma0 x) ∈ S.foldl (fun l s => l.erase s) M.crosses := by
    apply h_perm_er.mem_iff.mp
    unfold crosses at hx_del ⊢
    rw [mem_activeCrosses_iff] at hx_del ⊢
    rw [theta0_div4, sigma0_div4]; exact hx_del
  have hfo_phi := isFirstOut_skipList S M.crosses M.phi M.phiInv h.dual.tau_perm hS_nd hS_sub (theta0 (sigma0 x)) hts_fold
  have hfo_sw := isFirstOut_skipList S M.crosses (M.tauSwap e) (M.tauSwapInv e) h.tauSwap_perm hS_nd hS_sub x hx_fold
  have hiter_pos : ∀ k, 0 < k → (∀ j, 0 < j → j < k → iterFn (M.tauSwap e) j x ∈ S) →
      iterFn (M.tauSwap e) k x = iterFn M.phi k (theta0 (sigma0 x)) := by
    intro k
    induction k with
    | zero => intro h0 _; omega
    | succ k ih =>
      intro _ hin
      by_cases hk0 : k = 0
      · subst hk0
        have hx_nin : x / 4 ≠ e := by
          intro hdiv; exact hts_nin_S (by simp [S, mem_edgeCrosses_iff, theta0_div4, sigma0_div4, hdiv])
        simp only [iterFn, tauSwap, beq_iff_eq, hx_nin, ↓reduceIte, phi, theta0_sigma0_comm, theta0_invol, sigma0_invol]
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        have hin' : ∀ j, 0 < j → j < k → iterFn (M.tauSwap e) j x ∈ S := fun j hj1 hj2 => hin j hj1 (by omega)
        have hprev := ih hk_pos hin'
        rw [iterFn_succ (M.tauSwap e), iterFn_succ M.phi, hprev]
        have hk_in_S : iterFn (M.tauSwap e) k x ∈ S := hin k hk_pos (by omega)
        rw [← hprev]
        have hk_div : iterFn (M.tauSwap e) k x / 4 = e := (mem_edgeCrosses_iff e _).mp hk_in_S
        simp [tauSwap, hk_div, phi]
  rcases hfo_sw with ⟨k, hk_pos, hk_eq, hy_nin, hk_in⟩
  have heq_phi : iterFn M.phi k (theta0 (sigma0 x)) = skipList (M.tauSwap e) S x :=
    (hiter_pos k hk_pos hk_in).symm.trans hk_eq
  have hfo_phi2 : isFirstOut M.phi S (theta0 (sigma0 x)) (skipList (M.tauSwap e) S x) := by
    refine ⟨k, hk_pos, heq_phi, hy_nin, fun j hj1 hj2 => ?_⟩
    rw [← hiter_pos j hj1 (fun r hr1 hr2 => hk_in r hr1 (by omega))]
    exact hk_in j hj1 hj2
  have h_un := isFirstOut_unique hfo_phi hfo_phi2
  have h_con_tau : (M.contract e).tau x = skipList M.phi S (theta0 (sigma0 x)) := by
    dsimp only [Premap.contract, Premap.delete, Premap.dual, phi]
  rw [h_con_tau, h_un]

-- Equiv on Premap: same edge set (as Perm), same oriDual, same emptyV, and identical tau/tauInv on crosses
structure PremapEquiv (M₁ M₂ : Premap) : Prop where
  edges_perm : M₁.edges.Perm M₂.edges
  ori_eq : M₁.oriDual = M₂.oriDual
  empty_eq : M₁.emptyV = M₂.emptyV
  tau_eq : ∀ x ∈ M₁.crosses, M₁.tau x = M₂.tau x
  tauInv_eq : ∀ x ∈ M₁.crosses, M₁.tauInv x = M₂.tauInv x

theorem Valid.tauSwap_eq_two_swaps (M : Premap) (e : Nat) :
    let a := 4 * e
    let ta := M.theta a
    let sa := M.sigma a
    let tsa := M.theta sa
    ∀ x, M.tauSwap e x = M.tau (swap2 a tsa (swap2 sa ta x)) := by
  intro a ta sa tsa x
  unfold tauSwap
  by_cases hdiv : x / 4 = e
  · simp only [beq_iff_eq, hdiv, ↓reduceIte]
    have hx : x = 4 * e ∨ x = 4 * e + 1 ∨ x = 4 * e + 2 ∨ x = 4 * e + 3 := by omega
    cases hdual : M.oriDual <;>
    · rcases hx with rfl | rfl | rfl | rfl <;>
      simp [a, ta, sa, tsa, theta, sigma, theta0, sigma0, swap2, hdual, mul4_add_div]
  · have hne1 : x ≠ a := fun h => hdiv (by rw [h]; simp [a])
    have hne2 : x ≠ ta := fun h => hdiv (by rw [h, theta_div4]; simp [a])
    have hne3 : x ≠ sa := fun h => hdiv (by rw [h, sigma_div4]; simp [a])
    have hne4 : x ≠ tsa := fun h => hdiv (by rw [h, theta_div4, sigma_div4]; simp [a])
    simp [beq_iff_eq, hdiv, swap2, hne1, hne2, hne3, hne4]

theorem Valid.vCount_contract {M : Premap} (h : M.Valid) {e : Nat} (he : e ∈ M.edges) :
    (M.contract e).vCount = match M.edgeType e with
      | EdgeType.nonLoop => M.vCount - 1
      | EdgeType.untwistedLoop => M.vCount + 1
      | EdgeType.twistedLoop => M.vCount := by
  let S := edgeCrosses e
  have hS_nd : S.Nodup := edgeCrosses_nodup e
  have hS_sub : ∀ s ∈ S, s ∈ M.crosses := fun s hs => by
    unfold crosses; rw [mem_activeCrosses_iff]; rw [mem_edgeCrosses_iff] at hs; exact hs ▸ he
  have h_perm_er : (M.contract e).crosses.Perm (S.foldl (fun l s => l.erase s) M.crosses) :=
    perm_activeCrosses_erase M.edges h.edges_nodup he
  have h_aux := cycleCount_skipList_aux S M.crosses (M.tauSwap e) (M.tauSwapInv e) h.tauSwap_perm hS_sub hS_nd
  have hcc_con := cycleCount_congr (h.contract he).tau_perm (h.contract_tau_eq_skipList he)
  have hcc_perm := cycleCount_perm (h.contract he).tau_perm h_perm_er
  have hev_con : cycleCount (M.contract e).tau (M.contract e).crosses % 2 = 0 := (h.contract he).cycleCount_tau_even
  have hev_M : cycleCount M.tau M.crosses % 2 = 0 := h.cycleCount_tau_even
  -- Show emptyBySkip (M.tauSwap e) M.crosses S = emptyBySkip M.phi M.crosses S
  have hemp_eq : emptyBySkip (M.tauSwap e) M.crosses S = emptyBySkip M.phi M.crosses S := by
    apply emptyBySkip_congr
    intro z hz
    have hdiv : z / 4 = e := (mem_edgeCrosses_iff e z).mp hz
    simp [tauSwap, hdiv, phi]
  -- Now relate cycleCount (M.tauSwap e) M.crosses to cycleCount M.tau M.crosses!
  let a := 4 * e
  let ta := M.theta a
  let sa := M.sigma a
  let tsa := M.theta sa
  have ha_in : a ∈ M.crosses := hS_sub a (by simp [S, mem_edgeCrosses_iff, a])
  have hta_in : ta ∈ M.crosses := Valid.crosses_mem_theta ha_in
  have hsa_in : sa ∈ M.crosses := Valid.crosses_mem_sigma ha_in
  have htsa_in : tsa ∈ M.crosses := Valid.crosses_mem_theta hsa_in
  have hne_sa_ta : sa ≠ ta := by
    intro heq
    have h2 : a = theta0 (sigma0 a) := by
      calc a = M.sigma (M.sigma a) := (M.sigma_invol a).symm
        _ = M.sigma (M.theta a) := congrArg M.sigma heq
        _ = M.theta (M.sigma a) := (M.theta_sigma_comm a).symm
        _ = theta0 (sigma0 a) := M.theta_sigma_eq a
    have hdiv : a % 4 = 0 := by simp [a]
    simp [theta0, sigma0, hdiv, mul4_add_div] at h2
    omega
  have hne_a_tsa : a ≠ tsa := by
    intro heq
    have h2 : a = theta0 (sigma0 a) := by
      calc a = tsa := heq
        _ = M.theta (M.sigma a) := rfl
        _ = theta0 (sigma0 a) := M.theta_sigma_eq a
    have hdiv : a % 4 = 0 := by simp [a]
    simp [theta0, sigma0, hdiv, mul4_add_div] at h2
    omega
  have hne_a_ta : a ≠ ta := (M.theta_ne a).symm
  have hne_sa_tsa : sa ≠ tsa := (M.theta_ne sa).symm
  let f₁ := fun x => M.tau (swap2 sa ta x)
  let f₁Inv := fun x => swap2 sa ta (M.tauInv x)
  have hf1_perm : PermOn M.crosses f₁ f₁Inv := h.tau_perm.compose_swap2 hsa_in hta_in
  have htsw_eq : ∀ x ∈ M.crosses, M.tauSwap e x = f₁ (swap2 a tsa x) := by
    intro x _
    rw [Valid.tauSwap_eq_two_swaps M e]
    have hdisj_sw : swap2 a tsa (swap2 sa ta x) = swap2 sa ta (swap2 a tsa x) := by
      have h1 : a ≠ sa := (M.sigma_ne a).symm
      have h2 : tsa ≠ sa := hne_sa_tsa.symm
      have h3 : tsa ≠ ta := by
        intro heq
        have := congrArg M.theta heq
        rw [M.theta_invol, M.theta_invol] at this
        exact M.sigma_ne a this
      unfold swap2
      by_cases c1 : x = a <;> by_cases c2 : x = tsa <;> by_cases c3 : x = sa <;> by_cases c4 : x = ta <;>
        simp_all [h1.symm, h2.symm, h3.symm, hne_a_ta.symm, hne_a_tsa.symm, hne_sa_ta.symm]
    exact congrArg M.tau hdisj_sw
  have hcc_sw1 := h.tau_perm.cycleCount_compose_swap2 hsa_in hta_in hne_sa_ta
  have hcc_sw2 := hf1_perm.cycleCount_compose_swap2 ha_in htsa_in hne_a_tsa
  have hcc_sw_eq : cycleCount (M.tauSwap e) M.crosses = cycleCount (fun x => f₁ (swap2 a tsa x)) M.crosses :=
    cycleCount_congr h.tauSwap_perm htsw_eq
  have hso_sigma : ∀ u v, u ∈ M.crosses → v ∈ M.crosses →
      (sameOrbit M.tau u v ↔ sameOrbit M.tau (M.sigma u) (M.sigma v)) := by
    intro u v hu hv
    have hcomm : ∀ n w, w ∈ M.crosses → iterFn M.tauInv n (M.sigma w) = M.sigma (iterFn M.tau n w) := by
      intro n
      induction n with
      | zero => intro w _; rfl
      | succ n ih =>
        intro w hw
        simp only [iterFn]
        have h1 : M.tauInv (M.sigma w) = M.sigma (M.tau w) := by
          have := h.tau_sigma (M.tau w) (h.tau_perm.mem_f w hw)
          rw [h.tau_perm.left_inv w hw] at this
          have := congrArg M.tauInv this
          rw [h.tau_perm.left_inv _ (Valid.crosses_mem_sigma (h.tau_perm.mem_f w hw))] at this
          exact this.symm
        rw [h1]
        exact ih (M.tau w) (h.tau_perm.mem_f w hw)
    have hinv_to_tau : ∀ n w, w ∈ M.crosses → sameOrbit M.tau (iterFn M.tauInv n w) w := by
      intro n
      induction n with
      | zero => intro w _; exact sameOrbit_refl _ _
      | succ n ih =>
        intro w hw
        simp only [iterFn]
        exact sameOrbit_trans M.tau (ih (M.tauInv w) (h.tau_perm.mem_fInv w hw))
          ⟨1, by simp [iterFn, h.tau_perm.right_inv w hw]⟩
    constructor
    · rintro ⟨k, hk⟩
      have h1 : iterFn M.tauInv k (M.sigma u) = M.sigma v := by rw [hcomm k u hu, hk]
      have h2 := hinv_to_tau k (M.sigma u) (Valid.crosses_mem_sigma hu)
      rw [h1] at h2
      exact h.tau_perm.sameOrbit_symm (Valid.crosses_mem_sigma hv) h2
    · rintro ⟨k, hk⟩
      have h1 : iterFn M.tauInv k u = v := by
        have := hcomm k (M.sigma u) (Valid.crosses_mem_sigma hu)
        rw [M.sigma_invol, hk, M.sigma_invol] at this
        exact this
      have h2 := hinv_to_tau k u hu
      rw [h1] at h2
      exact h.tau_perm.sameOrbit_symm hv h2
  have hsig_sa : M.sigma sa = a := M.sigma_invol a
  have hsig_tsa : M.sigma tsa = ta := by
    simp only [tsa, sa]; rw [M.theta_sigma_comm, M.sigma_invol]
  have hsota_eq : sameOrbit M.tau sa ta ↔ sameOrbit M.tau a tsa := by
    calc sameOrbit M.tau sa ta
        ↔ sameOrbit M.tau (M.sigma sa) (M.sigma ta) := hso_sigma sa ta hsa_in hta_in
      _ ↔ sameOrbit M.tau a tsa := by rw [hsig_sa, ← hsig_tsa, M.sigma_invol]
  have hcon_cross_eq : cycleCount (skipList (M.tauSwap e) S) (M.contract e).crosses =
      cycleCount (skipList (M.tauSwap e) S) (S.foldl (fun l s => l.erase s) M.crosses) := by
    have hp := h_aux.1
    have hp' : PermOn (M.contract e).crosses (skipList (M.tauSwap e) S) (skipList (M.tauSwapInv e) S) :=
      ⟨activeCrosses_nodup _ (List.Nodup.erase e h.edges_nodup),
        fun x hx => h_perm_er.mem_iff.mpr (hp.mem_f x (h_perm_er.mem_iff.mp hx)),
        fun x hx => h_perm_er.mem_iff.mpr (hp.mem_fInv x (h_perm_er.mem_iff.mp hx)),
        fun x hx => hp.left_inv x (h_perm_er.mem_iff.mp hx),
        fun x hx => hp.right_inv x (h_perm_er.mem_iff.mp hx)⟩
    exact cycleCount_perm hp' h_perm_er
  have hcc_final : cycleCount (M.contract e).tau (M.contract e).crosses =
      cycleCount (skipList (M.tauSwap e) S) (S.foldl (fun l s => l.erase s) M.crosses) := by
    rw [hcc_con]; exact hcon_cross_eq
  have hcon_empty : (M.contract e).emptyV = M.emptyV + emptyBySkip M.phi M.crosses S / 2 := rfl
  have haux2 := h_aux.2
  rw [hcc_sw_eq, ← hcc_final, hemp_eq] at haux2
  -- Wait: haux2 : cycleCount (f1 ∘ swap2 a tsa) M.crosses = emptyBySkip M.phi M.crosses S + cycleCount (M.contract e).tau (M.contract e).crosses!
  -- And we also need: emptyBySkip M.phi M.crosses S % 2 = 0 (which follows from hev_con and cycleCount (tauSwap e) even? Wait: we know hev_M is even, and each swap2 changes parity by 1, 2 swaps -> same parity!!)!
  have hcc_sw1' : (sameOrbit M.tau sa ta → cycleCount f₁ M.crosses = cycleCount M.tau M.crosses + 1) ∧
      (¬ sameOrbit M.tau sa ta → cycleCount M.tau M.crosses = cycleCount f₁ M.crosses + 1) := hcc_sw1
  have hev_sw : cycleCount (fun x => f₁ (swap2 a tsa x)) M.crosses % 2 = 0 := by
    have : cycleCount f₁ M.crosses % 2 = 1 - cycleCount M.tau M.crosses % 2 := by
      by_cases h1 : sameOrbit M.tau sa ta
      · rw [hcc_sw1'.1 h1]; omega
      · have := hcc_sw1'.2 h1; omega
    have : cycleCount (fun x => f₁ (swap2 a tsa x)) M.crosses % 2 = 1 - cycleCount f₁ M.crosses % 2 := by
      by_cases h2 : sameOrbit f₁ a tsa
      · rw [hcc_sw2.1 h2]; omega
      · have := hcc_sw2.2 h2; omega
    omega
  have hemp_ev : emptyBySkip M.phi M.crosses S % 2 = 0 := by omega
  have heven_sum : cycleCount (M.contract e).tau (M.contract e).crosses / 2 +
      emptyBySkip M.phi M.crosses S / 2 =
      cycleCount (fun x => f₁ (swap2 a tsa x)) M.crosses / 2 := by omega
  unfold vCount
  rw [hcon_empty]
  unfold edgeType
  dsimp only
  change _ = match (if sameOrbitB M.tau M.crosses a ta then EdgeType.twistedLoop
      else if sameOrbitB M.tau M.crosses a tsa then EdgeType.untwistedLoop
      else EdgeType.nonLoop) with
    | EdgeType.nonLoop => cycleCount M.tau M.crosses / 2 + M.emptyV - 1
    | EdgeType.untwistedLoop => cycleCount M.tau M.crosses / 2 + M.emptyV + 1
    | EdgeType.twistedLoop => cycleCount M.tau M.crosses / 2 + M.emptyV
  by_cases htw : sameOrbitB M.tau M.crosses a ta = true
  · simp only [htw, ↓reduceIte]
    have hso_ata : sameOrbit M.tau a ta := (h.tau_perm.sameOrbitB_iff ha_in).mp htw
    have hnot_atsa : ¬ sameOrbit M.tau a tsa := fun h1 =>
      h.tau_disjoint_sigma tsa htsa_in (hsig_tsa.symm ▸ sameOrbit_trans M.tau (h.tau_perm.sameOrbit_symm ha_in h1) hso_ata)
    have hnot_sata : ¬ sameOrbit M.tau sa ta := fun h1 => hnot_atsa (hsota_eq.mp h1)
    have hso_f1_atsa : sameOrbit f₁ a tsa := by
      have hnot_asa : ¬ sameOrbit M.tau a sa := h.tau_disjoint_sigma a ha_in
      -- Step 1: a -> ta in f₁
      have hf1_a_ta : sameOrbit f₁ a ta := by
        -- Strong rec on k where iterFn M.tau k a = ta
        have hex : ∃ m, iterFn M.tau m a = ta ∧ ∀ j, j < m → iterFn M.tau j a ≠ ta := by
          rcases hso_ata with ⟨k, hk⟩
          suffices ∀ b, (∃ m ≤ b, iterFn M.tau m a = ta) → ∃ m, iterFn M.tau m a = ta ∧ ∀ j < m, iterFn M.tau j a ≠ ta from
            this k ⟨k, Nat.le_refl k, hk⟩
          intro b
          induction b using Nat.strongRecOn with
          | ind b ih =>
            rintro ⟨m, hm1, hm2⟩
            by_cases hmin : ∀ j < m, iterFn M.tau j a ≠ ta
            · exact ⟨m, hm2, hmin⟩
            · have h2 : ∃ j < m, iterFn M.tau j a = ta := by
                apply Classical.byContradiction; intro hno; exact hmin (fun j hj he => hno ⟨j, hj, he⟩)
              rcases h2 with ⟨j, hj1, hj2⟩
              exact ih j (Nat.lt_of_lt_of_le hj1 hm1) ⟨j, Nat.le_refl j, hj2⟩
        rcases hex with ⟨m, hm_eq, hm_min⟩
        refine ⟨m, ?_⟩
        have heq_m : ∀ n, n ≤ m → iterFn f₁ n a = iterFn M.tau n a := by
          intro n hn
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [iterFn_succ, iterFn_succ, ih (Nat.le_of_succ_le hn)]
            have hne1 : iterFn M.tau n a ≠ sa := fun he => hnot_asa ⟨n, he⟩
            have hne2 : iterFn M.tau n a ≠ ta := hm_min n hn
            simp [f₁, swap2, hne1, hne2]
        rw [heq_m m (Nat.le_refl m), hm_eq]
      -- Step 2: ta -> M.tau sa in f₁ (1 step)
      have hf1_ta_fsa : sameOrbit f₁ ta (M.tau sa) :=
        ⟨1, by simp [iterFn, f₁, swap2, hne_sa_ta.symm]⟩
      -- Step 3: M.tau sa -> tsa in f₁
      have hso_satsa : sameOrbit M.tau sa tsa := by
        have h1 := (hso_sigma a ta ha_in hta_in).mp hso_ata
        have hmt : M.sigma ta = tsa := by rw [← hsig_tsa, M.sigma_invol]
        rwa [hmt] at h1
      have hf1_fsa_tsa : sameOrbit f₁ (M.tau sa) tsa := by
        -- Find minimal k ≥ 1 with iterFn M.tau k sa = tsa
        have hex : ∃ m, 0 < m ∧ iterFn M.tau m sa = tsa ∧ ∀ j, 0 < j → j < m → iterFn M.tau j sa ≠ tsa := by
          rcases hso_satsa with ⟨k, hk⟩
          have hk_pos : 0 < k := by
            cases k with
            | zero => exact absurd hk hne_sa_tsa
            | succ _ => exact Nat.zero_lt_succ _
          suffices ∀ b, (∃ m, 0 < m ∧ m ≤ b ∧ iterFn M.tau m sa = tsa) →
              ∃ m, 0 < m ∧ iterFn M.tau m sa = tsa ∧ ∀ j, 0 < j → j < m → iterFn M.tau j sa ≠ tsa from
            this k ⟨k, hk_pos, Nat.le_refl k, hk⟩
          intro b
          induction b using Nat.strongRecOn with
          | ind b ih =>
            rintro ⟨m, hm0, hm1, hm2⟩
            by_cases hmin : ∀ j, 0 < j → j < m → iterFn M.tau j sa ≠ tsa
            · exact ⟨m, hm0, hm2, hmin⟩
            · have h2 : ∃ j, 0 < j ∧ j < m ∧ iterFn M.tau j sa = tsa := by
                apply Classical.byContradiction; intro hno; exact hmin (fun j hj1 hj2 he => hno ⟨j, hj1, hj2, he⟩)
              rcases h2 with ⟨j, hj1, hj2, hj3⟩
              exact ih j (Nat.lt_of_lt_of_le hj2 hm1) ⟨j, hj1, Nat.le_refl j, hj3⟩
        rcases hex with ⟨m, hm_pos, hm_eq, hm_min⟩
        cases m with
        | zero => omega
        | succ m' =>
          refine ⟨m', ?_⟩
          have h_av : ∀ n, n < m' → iterFn M.tau n (M.tau sa) ≠ sa ∧ iterFn M.tau n (M.tau sa) ≠ ta := by
            intro n hn
            constructor
            · intro heq
              have h1 : iterFn M.tau (n + 1) sa = sa := by simpa [iterFn] using heq
              have h2 : iterFn M.tau (m' + 1) sa = tsa := hm_eq
              have hsub : m' + 1 = (m' - n) + (n + 1) := by omega
              rw [hsub, iterFn_add, h1] at h2
              exact hm_min (m' - n) (by omega) (by omega) h2
            · intro heq
              exact hnot_sata ⟨n + 1, by simpa [iterFn] using heq⟩
          have heq_m : ∀ n, n ≤ m' → iterFn f₁ n (M.tau sa) = iterFn M.tau n (M.tau sa) := by
            intro n hn
            induction n with
            | zero => rfl
            | succ n ih =>
              rw [iterFn_succ, iterFn_succ, ih (Nat.le_of_succ_le hn)]
              have hav := h_av n hn
              simp [f₁, swap2, hav.1, hav.2]
          rw [heq_m m' (Nat.le_refl m')]
          simpa [iterFn] using hm_eq
      exact sameOrbit_trans f₁ (sameOrbit_trans f₁ hf1_a_ta hf1_ta_fsa) hf1_fsa_tsa
    have h1 := hcc_sw1'.2 hnot_sata
    have h2 := hcc_sw2.1 hso_f1_atsa
    have hc_eq : cycleCount (fun x => f₁ (swap2 a tsa x)) M.crosses = cycleCount M.tau M.crosses := by omega
    rw [hc_eq] at heven_sum
    rw [Nat.add_comm M.emptyV _, ← Nat.add_assoc, heven_sum]
  · have htw_f : sameOrbitB M.tau M.crosses a ta = false := Bool.eq_false_iff.mpr htw
    have hnot_ata : ¬ sameOrbit M.tau a ta := fun h1 => by
      have := (h.tau_perm.sameOrbitB_iff ha_in).mpr h1; rw [htw_f] at this; cases this
    by_cases huntw : sameOrbitB M.tau M.crosses a tsa = true
    · simp only [htw_f, huntw]
      have hso_atsa : sameOrbit M.tau a tsa := (h.tau_perm.sameOrbitB_iff ha_in).mp huntw
      have hso_sata : sameOrbit M.tau sa ta := hsota_eq.mpr hso_atsa
      have hso_f1_atsa : sameOrbit f₁ a tsa := by
        have hnot_asa : ¬ sameOrbit M.tau a sa := h.tau_disjoint_sigma a ha_in
        rcases hso_atsa with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have heq_it : ∀ m, iterFn f₁ m a = iterFn M.tau m a := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih2 =>
            rw [iterFn_succ, iterFn_succ, ih2]
            have hne1 : iterFn M.tau m a ≠ sa := fun he => hnot_asa ⟨m, he⟩
            have hne2 : iterFn M.tau m a ≠ ta := fun he => hnot_ata ⟨m, he⟩
            simp [f₁, swap2, hne1, hne2]
        rw [heq_it k, hk]
      have h1 := hcc_sw1'.1 hso_sata
      have h2 := hcc_sw2.1 hso_f1_atsa
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hc_eq : cycleCount (fun x => f₁ (swap2 a tsa x)) M.crosses = cycleCount M.tau M.crosses + 2 := by omega
      have hdiv_eq : cycleCount (fun x => f₁ (swap2 a tsa x)) M.crosses / 2 = cycleCount M.tau M.crosses / 2 + 1 := by omega
      rw [hdiv_eq] at heven_sum
      rw [Nat.add_assoc, Nat.add_comm (M.emptyV) _, ← Nat.add_assoc, heven_sum]
      omega
    · have huntw_f : sameOrbitB M.tau M.crosses a tsa = false := Bool.eq_false_iff.mpr huntw
      simp only [htw_f, huntw_f, Bool.false_eq_true, ↓reduceIte]
      have hnot_atsa : ¬ sameOrbit M.tau a tsa := fun h1 => by
        have := (h.tau_perm.sameOrbitB_iff ha_in).mpr h1; rw [huntw_f] at this; cases this
      have hnot_sata : ¬ sameOrbit M.tau sa ta := fun h1 => hnot_atsa (hsota_eq.mp h1)
      have hnot_f1_atsa : ¬ sameOrbit f₁ a tsa := by
        have hnot_asa : ¬ sameOrbit M.tau a sa := h.tau_disjoint_sigma a ha_in
        have heq_it : ∀ m, iterFn f₁ m a = iterFn M.tau m a := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih2 =>
            rw [iterFn_succ, iterFn_succ, ih2]
            have hne1 : iterFn M.tau m a ≠ sa := fun he => hnot_asa ⟨m, he⟩
            have hne2 : iterFn M.tau m a ≠ ta := fun he => hnot_ata ⟨m, he⟩
            simp [f₁, swap2, hne1, hne2]
        intro ⟨k, hk⟩
        rw [heq_it k] at hk
        exact hnot_atsa ⟨k, hk⟩
      have h1 := hcc_sw1'.2 hnot_sata
      have h2 := hcc_sw2.2 hnot_f1_atsa
      have hc_eq : cycleCount M.tau M.crosses = cycleCount (fun x => f₁ (swap2 a tsa x)) M.crosses + 2 := by omega
      have hdiv_eq : cycleCount M.tau M.crosses / 2 = cycleCount (fun x => f₁ (swap2 a tsa x)) M.crosses / 2 + 1 := by omega
      rw [hdiv_eq, Nat.add_comm M.emptyV _, ← Nat.add_assoc, heven_sum, Nat.add_right_comm _ 1 M.emptyV, Nat.add_sub_cancel]

/-! ### Equivalence, commutativity of deletion & contraction -/

theorem PremapEquiv.refl (M : Premap) : PremapEquiv M M :=
  ⟨List.Perm.refl _, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem activeCrosses_perm_of_perm {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) :
    (activeCrosses l₁).Perm (activeCrosses l₂) := by
  induction hp with
  | nil => exact List.Perm.refl _
  | cons x _ ih => unfold activeCrosses; simp only [List.flatMap_cons]; exact List.Perm.append_left _ ih
  | swap x y l =>
    unfold activeCrosses
    simp only [List.flatMap_cons]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem PremapEquiv.crosses_perm {M₁ M₂ : Premap} (heq : PremapEquiv M₁ M₂) :
    M₁.crosses.Perm M₂.crosses :=
  activeCrosses_perm_of_perm heq.edges_perm

theorem PremapEquiv.symm {M₁ M₂ : Premap} (heq : PremapEquiv M₁ M₂) :
    PremapEquiv M₂ M₁ :=
  ⟨heq.edges_perm.symm, heq.ori_eq.symm, heq.empty_eq.symm,
    fun x hx => (heq.tau_eq x (heq.crosses_perm.mem_iff.mpr hx)).symm,
    fun x hx => (heq.tauInv_eq x (heq.crosses_perm.mem_iff.mpr hx)).symm⟩

theorem PremapEquiv.trans {M₁ M₂ M₃ : Premap} (h12 : PremapEquiv M₁ M₂) (h23 : PremapEquiv M₂ M₃) :
    PremapEquiv M₁ M₃ :=
  ⟨h12.edges_perm.trans h23.edges_perm, h12.ori_eq.trans h23.ori_eq, h12.empty_eq.trans h23.empty_eq,
    fun x hx => (h12.tau_eq x hx).trans (h23.tau_eq x (h12.crosses_perm.mem_iff.mp hx)),
    fun x hx => (h12.tauInv_eq x hx).trans (h23.tauInv_eq x (h12.crosses_perm.mem_iff.mp hx))⟩

theorem PremapEquiv.vCount_eq {M₁ M₂ : Premap} (h₁ : M₁.Valid) (h₂ : M₂.Valid)
    (heq : PremapEquiv M₁ M₂) : M₁.vCount = M₂.vCount := by
  unfold vCount
  have h1 := cycleCount_congr h₁.tau_perm heq.tau_eq
  have h2 := cycleCount_perm h₂.tau_perm heq.crosses_perm.symm
  rw [h1, ← h2, heq.empty_eq]

theorem PremapEquiv.dual {M₁ M₂ : Premap} (heq : PremapEquiv M₁ M₂) :
    PremapEquiv M₁.dual M₂.dual :=
  ⟨heq.edges_perm, congrArg Bool.not heq.ori_eq, heq.empty_eq,
    fun x hx => by
      have hmem : theta0 (sigma0 x) ∈ M₁.crosses := by
        rw [← M₁.theta_sigma_eq]; exact Valid.crosses_mem_theta (Valid.crosses_mem_sigma hx)
      exact heq.tau_eq _ hmem,
    fun x hx => by
      change theta0 (sigma0 (M₁.tauInv x)) = theta0 (sigma0 (M₂.tauInv x))
      rw [heq.tauInv_eq _ hx]⟩

theorem PremapEquiv.bCount_eq {M₁ M₂ : Premap} (h₁ : M₁.Valid) (h₂ : M₂.Valid)
    (heq : PremapEquiv M₁ M₂) : M₁.bCount = M₂.bCount := by
  rw [bCount_eq_vCount_dual, bCount_eq_vCount_dual]
  exact heq.dual.vCount_eq h₁.dual h₂.dual

theorem PremapEquiv.sameOrbit_tau_iff {M₁ M₂ : Premap} (h₁ : M₁.Valid)
    (heq : PremapEquiv M₁ M₂) {x y : Nat} (hx : x ∈ M₁.crosses) :
    sameOrbit M₁.tau x y ↔ sameOrbit M₂.tau x y := by
  have hit : ∀ k, iterFn M₁.tau k x = iterFn M₂.tau k x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterFn_succ, iterFn_succ, ih]
      have hk_mem : iterFn M₁.tau k x ∈ M₁.crosses := h₁.tau_perm.iter_mem hx k
      rw [← ih]; exact heq.tau_eq _ hk_mem
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, (hit k).symm.trans hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, (hit k).trans hk⟩

theorem PremapEquiv.edgeType_eq {M₁ M₂ : Premap} (h₁ : M₁.Valid) (h₂ : M₂.Valid)
    (heq : PremapEquiv M₁ M₂) {e : Nat} (he : e ∈ M₁.edges) :
    M₁.edgeType e = M₂.edgeType e := by
  have ha1 : 4 * e ∈ M₁.crosses := by unfold crosses; rw [mem_activeCrosses_iff]; simpa using he
  have ha2 : 4 * e ∈ M₂.crosses := heq.crosses_perm.mem_iff.mp ha1
  have hth : M₁.theta (4 * e) = M₂.theta (4 * e) := by simp [theta, heq.ori_eq]
  have hts : M₁.theta (M₁.sigma (4 * e)) = M₂.theta (M₂.sigma (4 * e)) := by
    simp [theta, sigma, heq.ori_eq]
  have hb1 : sameOrbitB M₁.tau M₁.crosses (4 * e) (M₁.theta (4 * e)) =
      sameOrbitB M₂.tau M₂.crosses (4 * e) (M₂.theta (4 * e)) := by
    rw [Bool.eq_iff_iff, h₁.tau_perm.sameOrbitB_iff ha1, h₂.tau_perm.sameOrbitB_iff ha2, ← hth]
    exact heq.sameOrbit_tau_iff h₁ ha1
  have hb2 : sameOrbitB M₁.tau M₁.crosses (4 * e) (M₁.theta (M₁.sigma (4 * e))) =
      sameOrbitB M₂.tau M₂.crosses (4 * e) (M₂.theta (M₂.sigma (4 * e))) := by
    rw [Bool.eq_iff_iff, h₁.tau_perm.sameOrbitB_iff ha1, h₂.tau_perm.sameOrbitB_iff ha2, ← hts]
    exact heq.sameOrbit_tau_iff h₁ ha1
  unfold edgeType; dsimp only; rw [hb1, hb2]

theorem list_erase_comm (l : List Nat) (a b : Nat) :
    (l.erase a).erase b = (l.erase b).erase a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxa : x = a <;> by_cases hxb : x = b
    · subst hxa hxb; rfl
    · subst hxa; rw [List.erase_cons_head, List.erase_cons_tail (mt beq_iff_eq.mp hxb), List.erase_cons_head]
    · subst hxb; rw [List.erase_cons_head, List.erase_cons_tail (mt beq_iff_eq.mp hxa), List.erase_cons_head]
    · rw [List.erase_cons_tail (mt beq_iff_eq.mp hxa), List.erase_cons_tail (mt beq_iff_eq.mp hxb),
          List.erase_cons_tail (mt beq_iff_eq.mp hxb), List.erase_cons_tail (mt beq_iff_eq.mp hxa), ih]

theorem skipList_append (f : Nat → Nat) (S₁ S₂ : List Nat) (x : Nat) :
    skipList f (S₁ ++ S₂) x = skipList (skipList f S₁) S₂ x := by
  induction S₁ generalizing f with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, skipList]; exact ih (skip1 f s)

theorem isFirstOut_perm_list {f : Nat → Nat} {S₁ S₂ : List Nat} (hp : S₁.Perm S₂) {x y : Nat} :
    isFirstOut f S₁ x y ↔ isFirstOut f S₂ x y := by
  constructor <;> rintro ⟨k, hk_pos, hk_eq, hy_nin, h_in⟩ <;> refine ⟨k, hk_pos, hk_eq, ?_, ?_⟩
  · exact fun hy => hy_nin (hp.mem_iff.mpr hy)
  · exact fun j hj1 hj2 => hp.mem_iff.mp (h_in j hj1 hj2)
  · exact fun hy => hy_nin (hp.mem_iff.mp hy)
  · exact fun j hj1 hj2 => hp.mem_iff.mpr (h_in j hj1 hj2)

theorem nodup_foldl_erase : ∀ (ss l : List Nat), l.Nodup → (ss.foldl (fun a s => a.erase s) l).Nodup
  | [], _, hl => hl
  | s :: ss, l, hl => nodup_foldl_erase ss (l.erase s) (List.Nodup.erase s hl)

theorem mem_foldl_erase : ∀ (ss l : List Nat) (x : Nat), l.Nodup →
    (x ∈ ss.foldl (fun a s => a.erase s) l ↔ x ∈ l ∧ x ∉ ss)
  | [], _, _, _ => by simp
  | s :: ss, l, x, hl => by
    simp only [List.foldl_cons, List.mem_cons, not_or]
    rw [mem_foldl_erase ss (l.erase s) x (List.Nodup.erase s hl), hl.mem_erase_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h1⟩, h3⟩⟩

theorem perm_foldl_erase {ss₁ ss₂ l : List Nat} (hl : l.Nodup) (hp : ss₁.Perm ss₂) :
    (ss₁.foldl (fun a s => a.erase s) l).Perm (ss₂.foldl (fun a s => a.erase s) l) := by
  have hnd1 := nodup_foldl_erase ss₁ l hl
  have hnd2 := nodup_foldl_erase ss₂ l hl
  exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => by
    rw [mem_foldl_erase ss₁ l x hl, mem_foldl_erase ss₂ l x hl, hp.mem_iff]

theorem skipList_perm {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {S₁ S₂ : List Nat} (hnd : S₁.Nodup) (hsub : ∀ s ∈ S₁, s ∈ xs) (hp : S₁.Perm S₂) :
    ∀ x ∈ S₁.foldl (fun l s => l.erase s) xs, skipList f S₁ x = skipList f S₂ x := by
  intro x hx
  have h1 := isFirstOut_skipList S₁ xs f fInv h hnd hsub x hx
  have hnd2 : S₂.Nodup := hp.nodup_iff.mp hnd
  have hsub2 : ∀ s ∈ S₂, s ∈ xs := fun s hs => hsub s (hp.mem_iff.mpr hs)
  have hx2 : x ∈ S₂.foldl (fun l s => l.erase s) xs := (perm_foldl_erase h.nodup hp).mem_iff.mp hx
  have h2 := isFirstOut_skipList S₂ xs f fInv h hnd2 hsub2 x hx2
  exact isFirstOut_unique h1 ((isFirstOut_perm_list hp).mpr h2)

theorem emptyBySkip_append {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {S₁ S₂ : List Nat} (hnd : (S₁ ++ S₂).Nodup) (hsub : ∀ s ∈ S₁ ++ S₂, s ∈ xs) :
    emptyBySkip f xs (S₁ ++ S₂) =
      emptyBySkip f xs S₁ + emptyBySkip (skipList f S₁) (S₁.foldl (fun l s => l.erase s) xs) S₂ := by
  have hnd1 : S₁.Nodup := (List.nodup_append.mp hnd).1
  have hnd2 : S₂.Nodup := (List.nodup_append.mp hnd).2.1
  have hdisj := (List.nodup_append.mp hnd).2.2
  have hsub1 : ∀ s ∈ S₁, s ∈ xs := fun s hs => hsub s (List.mem_append_left _ hs)
  have hsub2 : ∀ s ∈ S₂, s ∈ S₁.foldl (fun l s => l.erase s) xs := fun s hs =>
    (mem_foldl_erase S₁ xs s h.nodup).mpr ⟨hsub s (List.mem_append_right _ hs), fun hs1 => hdisj s hs1 s hs rfl⟩
  have ha12 := cycleCount_skipList_aux (S₁ ++ S₂) xs f fInv h hsub hnd
  have ha1 := cycleCount_skipList_aux S₁ xs f fInv h hsub1 hnd1
  have ha2 := cycleCount_skipList_aux S₂ (S₁.foldl (fun l s => l.erase s) xs) (skipList f S₁) (skipList fInv S₁)
    ha1.1 hsub2 hnd2
  have hcc_eq : cycleCount (skipList f (S₁ ++ S₂)) ((S₁ ++ S₂).foldl (fun l s => l.erase s) xs) =
      cycleCount (skipList (skipList f S₁) S₂) (S₂.foldl (fun l s => l.erase s) (S₁.foldl (fun l s => l.erase s) xs)) := by
    rw [List.foldl_append]
    exact (cycleCount_congr ha2.1 (fun x _ => (skipList_append f S₁ S₂ x).symm)).symm
  omega

theorem emptyBySkip_perm {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {S₁ S₂ : List Nat} (hnd : S₁.Nodup) (hsub : ∀ s ∈ S₁, s ∈ xs) (hp : S₁.Perm S₂) :
    emptyBySkip f xs S₁ = emptyBySkip f xs S₂ := by
  have hnd2 : S₂.Nodup := hp.nodup_iff.mp hnd
  have hsub2 : ∀ s ∈ S₂, s ∈ xs := fun s hs => hsub s (hp.mem_iff.mpr hs)
  have ha1 := cycleCount_skipList_aux S₁ xs f fInv h hsub hnd
  have ha2 := cycleCount_skipList_aux S₂ xs f fInv h hsub2 hnd2
  have hcc1 := cycleCount_congr ha1.1 (skipList_perm h hnd hsub hp)
  have hcc2 := cycleCount_perm ha2.1 (perm_foldl_erase h.nodup hp).symm
  omega

theorem nodup_edgeCrosses_append {e f : Nat} (hne : e ≠ f) :
    (edgeCrosses e ++ edgeCrosses f).Nodup := by
  refine List.nodup_append.mpr ⟨edgeCrosses_nodup e, edgeCrosses_nodup f, ?_⟩
  intro x hx y hy heq
  rw [mem_edgeCrosses_iff] at hx hy
  subst heq
  exact hne (hx.symm.trans hy)

theorem perm_foldl_erase_xs {xs₁ xs₂ : List Nat} (S : List Nat) (hnd : xs₁.Nodup) (hp : xs₁.Perm xs₂) :
    (S.foldl (fun l s => l.erase s) xs₁).Perm (S.foldl (fun l s => l.erase s) xs₂) := by
  have hnd1 := nodup_foldl_erase S xs₁ hnd
  have hnd2 := nodup_foldl_erase S xs₂ (hp.nodup_iff.mp hnd)
  exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => by
    rw [mem_foldl_erase S xs₁ x hnd, mem_foldl_erase S xs₂ x (hp.nodup_iff.mp hnd), hp.mem_iff]

theorem emptyBySkip_perm_xs {xs₁ xs₂ : List Nat} {f fInv : Nat → Nat} (h : PermOn xs₁ f fInv)
    (hp : xs₁.Perm xs₂) {S : List Nat} (hnd : S.Nodup) (hsub : ∀ s ∈ S, s ∈ xs₁) :
    emptyBySkip f xs₁ S = emptyBySkip f xs₂ S := by
  have h2 : PermOn xs₂ f fInv :=
    ⟨hp.nodup_iff.mp h.nodup,
      fun x hx => hp.mem_iff.mp (h.mem_f x (hp.mem_iff.mpr hx)),
      fun x hx => hp.mem_iff.mp (h.mem_fInv x (hp.mem_iff.mpr hx)),
      fun x hx => h.left_inv x (hp.mem_iff.mpr hx),
      fun x hx => h.right_inv x (hp.mem_iff.mpr hx)⟩
  have hsub2 : ∀ s ∈ S, s ∈ xs₂ := fun s hs => hp.mem_iff.mp (hsub s hs)
  have ha1 := cycleCount_skipList_aux S xs₁ f fInv h hsub hnd
  have ha2 := cycleCount_skipList_aux S xs₂ f fInv h2 hsub2 hnd
  have hcc1 := cycleCount_perm h hp
  have hcc2 := cycleCount_perm ha1.1 (perm_foldl_erase_xs S h.nodup hp)
  omega

theorem PermOn.symm {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv) :
    PermOn xs fInv f :=
  ⟨h.nodup, h.mem_fInv, h.mem_f, h.right_inv, h.left_inv⟩

theorem delete_edges (M : Premap) (e : Nat) : (M.delete e).edges = M.edges.erase e := rfl
theorem delete_tau (M : Premap) (e : Nat) : (M.delete e).tau = skipList M.tau (edgeCrosses e) := rfl
theorem delete_tauInv (M : Premap) (e : Nat) : (M.delete e).tauInv = skipList M.tauInv (edgeCrosses e) := rfl
theorem delete_emptyV (M : Premap) (e : Nat) :
    (M.delete e).emptyV = M.emptyV + emptyBySkip M.tau M.crosses (edgeCrosses e) / 2 := rfl
theorem contract_eq_dual_delete_dual (M : Premap) (e : Nat) :
    M.contract e = (M.dual.delete e).dual := rfl
theorem contract_edges (M : Premap) (e : Nat) : (M.contract e).edges = M.edges.erase e := rfl
theorem contract_emptyV (M : Premap) (e : Nat) :
    (M.contract e).emptyV = M.emptyV + emptyBySkip M.phi M.crosses (edgeCrosses e) / 2 := rfl

theorem Valid.delete_delete_equiv {M : Premap} (h : M.Valid) {e f : Nat}
    (he : e ∈ M.edges) (hf : f ∈ M.edges) (hne : e ≠ f) :
    PremapEquiv ((M.delete e).delete f) ((M.delete f).delete e) := by
  let Se := edgeCrosses e
  let Sf := edgeCrosses f
  have hSe_sub : ∀ s ∈ Se, s ∈ M.crosses := fun s hs => by
    unfold crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff e s).mp hs ▸ he
  have hSf_sub : ∀ s ∈ Sf, s ∈ M.crosses := fun s hs => by
    unfold crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff f s).mp hs ▸ hf
  have hnd_ef : (Se ++ Sf).Nodup := nodup_edgeCrosses_append hne
  have hnd_fe : (Sf ++ Se).Nodup := nodup_edgeCrosses_append hne.symm
  have hsub_ef : ∀ s ∈ Se ++ Sf, s ∈ M.crosses := fun s hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact hSe_sub s hs
    · exact hSf_sub s hs
  have hp_ef : (Se ++ Sf).Perm (Sf ++ Se) := List.perm_append_comm
  have hsub_fe : ∀ s ∈ Sf ++ Se, s ∈ M.crosses := fun s hs => hsub_ef s (hp_ef.symm.mem_iff.mp hs)
  have he_mem : e ∈ M.edges.erase f := h.edges_nodup.mem_erase_iff.mpr ⟨hne, he⟩
  have hf_mem : f ∈ M.edges.erase e := h.edges_nodup.mem_erase_iff.mpr ⟨hne.symm, hf⟩
  have hcross_perm_e : (M.delete e).crosses.Perm (Se.foldl (fun l s => l.erase s) M.crosses) :=
    perm_activeCrosses_erase M.edges h.edges_nodup he
  have hcross_perm_f : (M.delete f).crosses.Perm (Sf.foldl (fun l s => l.erase s) M.crosses) :=
    perm_activeCrosses_erase M.edges h.edges_nodup hf
  have hcross_sub_ef : ∀ x ∈ ((M.delete e).delete f).crosses,
      x ∈ (Se ++ Sf).foldl (fun l s => l.erase s) M.crosses := by
    intro x hx
    unfold crosses at hx ⊢
    rw [mem_activeCrosses_iff] at hx
    rw [mem_foldl_erase _ _ x (activeCrosses_nodup _ h.edges_nodup)]
    refine ⟨(mem_activeCrosses_iff _ _).mpr (List.mem_of_mem_erase (List.mem_of_mem_erase hx)), ?_⟩
    intro hmem
    rcases List.mem_append.mp hmem with hm | hm
    · rw [mem_edgeCrosses_iff] at hm
      have h2 := List.mem_of_mem_erase hx
      rw [← hm] at h2
      exact (List.Nodup.not_mem_erase h.edges_nodup) h2
    · rw [mem_edgeCrosses_iff] at hm
      rw [← hm] at hx
      exact (List.Nodup.not_mem_erase (List.Nodup.erase e h.edges_nodup)) hx
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · simp only [delete_edges]; rw [list_erase_comm]
  · simp only [delete_emptyV, delete_tau]
    have hSf_del : ∀ s ∈ Sf, s ∈ (M.delete e).crosses := fun s hs => by
      unfold crosses; rw [delete_edges, mem_activeCrosses_iff]
      exact (mem_edgeCrosses_iff f s).mp hs ▸ hf_mem
    have hSe_del : ∀ s ∈ Se, s ∈ (M.delete f).crosses := fun s hs => by
      unfold crosses; rw [delete_edges, mem_activeCrosses_iff]
      exact (mem_edgeCrosses_iff e s).mp hs ▸ he_mem
    have h_px_f := emptyBySkip_perm_xs (h.delete he).tau_perm hcross_perm_e (edgeCrosses_nodup f) hSf_del
    have h_px_e := emptyBySkip_perm_xs (h.delete hf).tau_perm hcross_perm_f (edgeCrosses_nodup e) hSe_del
    rw [delete_tau] at h_px_f h_px_e
    have h_app_ef := emptyBySkip_append h.tau_perm hnd_ef hsub_ef
    have h_app_fe := emptyBySkip_append h.tau_perm hnd_fe hsub_fe
    have h_perm_emp := emptyBySkip_perm h.tau_perm hnd_ef hsub_ef hp_ef
    have hev_M := h.cycleCount_tau_even
    have hev_de := (h.delete he).cycleCount_tau_even
    have hev_df := (h.delete hf).cycleCount_tau_even
    have hev_def := ((h.delete he).delete hf_mem).cycleCount_tau_even
    have hev_dfe := ((h.delete hf).delete he_mem).cycleCount_tau_even
    have ha_e := (cycleCount_skipList_aux Se M.crosses M.tau M.tauInv h.tau_perm hSe_sub (edgeCrosses_nodup e)).2
    have ha_f := (cycleCount_skipList_aux Sf M.crosses M.tau M.tauInv h.tau_perm hSf_sub (edgeCrosses_nodup f)).2
    have ha_ef := (cycleCount_skipList_aux Sf (M.delete e).crosses (skipList M.tau Se) (skipList M.tauInv Se)
      (h.delete he).tau_perm hSf_del (edgeCrosses_nodup f)).2
    have ha_fe := (cycleCount_skipList_aux Se (M.delete f).crosses (skipList M.tau Sf) (skipList M.tauInv Sf)
      (h.delete hf).tau_perm hSe_del (edgeCrosses_nodup e)).2
    have hcc_de := cycleCount_perm (h.delete he).tau_perm hcross_perm_e
    have hcc_df := cycleCount_perm (h.delete hf).tau_perm hcross_perm_f
    rw [delete_tau] at hcc_de hev_de
    rw [delete_tau] at hcc_df hev_df
    have h_perm_def : ((M.delete e).delete f).crosses.Perm (Sf.foldl (fun l s => l.erase s) (M.delete e).crosses) :=
      perm_activeCrosses_erase (M.delete e).edges (h.delete he).edges_nodup hf_mem
    have h_perm_dfe : ((M.delete f).delete e).crosses.Perm (Se.foldl (fun l s => l.erase s) (M.delete f).crosses) :=
      perm_activeCrosses_erase (M.delete f).edges (h.delete hf).edges_nodup he_mem
    have hcc_def := cycleCount_perm ((h.delete he).delete hf_mem).tau_perm h_perm_def
    have hcc_dfe := cycleCount_perm ((h.delete hf).delete he_mem).tau_perm h_perm_dfe
    dsimp only [Se, Sf] at *
    rw [delete_tau, delete_tau] at hcc_def hev_def
    rw [delete_tau, delete_tau] at hcc_dfe hev_dfe
    rw [← hcc_de] at ha_e
    rw [← hcc_df] at ha_f
    rw [← hcc_def] at ha_ef
    rw [← hcc_dfe] at ha_fe
    have hev_emp_e : emptyBySkip M.tau M.crosses (edgeCrosses e) % 2 = 0 := by omega
    have hev_emp_f : emptyBySkip M.tau M.crosses (edgeCrosses f) % 2 = 0 := by omega
    have hev_emp_ef : emptyBySkip (skipList M.tau (edgeCrosses e)) (M.delete e).crosses (edgeCrosses f) % 2 = 0 := by omega
    have hev_emp_fe : emptyBySkip (skipList M.tau (edgeCrosses f)) (M.delete f).crosses (edgeCrosses e) % 2 = 0 := by omega
    omega
  · intro x hx
    simp only [delete_tau]
    rw [← skipList_append, ← skipList_append]
    exact skipList_perm h.tau_perm hnd_ef hsub_ef hp_ef x (hcross_sub_ef x hx)
  · intro x hx
    simp only [delete_tauInv]
    rw [← skipList_append, ← skipList_append]
    exact skipList_perm (PermOn.symm h.tau_perm) hnd_ef hsub_ef hp_ef x (hcross_sub_ef x hx)

theorem isFirstOut_congr {f g : Nat → Nat} {S : List Nat} {x y : Nat}
    (hfx : f x = g x) (hfS : ∀ s ∈ S, f s = g s) (hfo : isFirstOut f S x y) :
    isFirstOut g S x y := by
  rcases hfo with ⟨k, hk_pos, hk_eq, hy_nin, hk_in⟩
  have hit : ∀ m, 0 < m → m ≤ k → iterFn g m x = iterFn f m x := by
    intro m hm_pos hm_le
    induction m with
    | zero => omega
    | succ m ih =>
      rw [iterFn_succ, iterFn_succ]
      cases m with
      | zero => simp [iterFn, hfx]
      | succ m' =>
        have h1 := ih (by omega) (by omega)
        rw [h1]
        exact (hfS _ (hk_in (m' + 1) (by omega) (by omega))).symm
  exact ⟨k, hk_pos, (hit k hk_pos (Nat.le_refl k)).trans hk_eq, hy_nin,
    fun j hj1 hj2 => (hit j hj1 (Nat.le_of_lt hj2)).symm ▸ hk_in j hj1 hj2⟩

theorem PermOn.inv_eq_of_eq {xs₁ xs₂ : List Nat} {f₁ f₁Inv f₂ f₂Inv : Nat → Nat}
    (h₁ : PermOn xs₁ f₁ f₁Inv) (h₂ : PermOn xs₂ f₂ f₂Inv) (hp : xs₁.Perm xs₂)
    (heq : ∀ x ∈ xs₁, f₁ x = f₂ x) : ∀ x ∈ xs₁, f₁Inv x = f₂Inv x := by
  intro x hx
  have hy1 : f₁Inv x ∈ xs₁ := h₁.mem_fInv x hx
  have hy2 : f₁Inv x ∈ xs₂ := hp.mem_iff.mp hy1
  have hfy : f₂ (f₁Inv x) = x := by rw [← heq _ hy1, h₁.right_inv x hx]
  have := congrArg f₂Inv hfy
  rw [h₂.left_inv _ hy2] at this
  exact this

theorem Valid.emptyBySkip_tau_even {M : Premap} (h : M.Valid) {e : Nat} (he : e ∈ M.edges) :
    emptyBySkip M.tau M.crosses (edgeCrosses e) % 2 = 0 := by
  let S := edgeCrosses e
  have hS_sub : ∀ s ∈ S, s ∈ M.crosses := fun s hs => by
    unfold crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff e s).mp hs ▸ he
  have h_perm := perm_activeCrosses_erase M.edges h.edges_nodup he
  have ha := (cycleCount_skipList_aux S M.crosses M.tau M.tauInv h.tau_perm hS_sub (edgeCrosses_nodup e)).2
  have hcc := cycleCount_perm (h.delete he).tau_perm h_perm
  rw [delete_tau] at hcc
  have hev_M := h.cycleCount_tau_even
  have hev_del := (h.delete he).cycleCount_tau_even
  rw [delete_tau] at hev_del
  dsimp only [S] at ha
  change cycleCount (skipList M.tau (edgeCrosses e)) (M.delete e).crosses =
    cycleCount (skipList M.tau (edgeCrosses e)) (List.foldl (fun l s => l.erase s) M.crosses (edgeCrosses e)) at hcc
  rw [← hcc] at ha
  omega

theorem Valid.delete_contract_equiv {M : Premap} (h : M.Valid) {e f : Nat}
    (he : e ∈ M.edges) (hf : f ∈ M.edges) (hne : e ≠ f) :
    PremapEquiv ((M.delete e).contract f) ((M.contract f).delete e) := by
  let Se := edgeCrosses e
  let Sf := edgeCrosses f
  have hSe_sub : ∀ s ∈ Se, s ∈ M.crosses := fun s hs => by
    unfold crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff e s).mp hs ▸ he
  have hSf_sub : ∀ s ∈ Sf, s ∈ M.crosses := fun s hs => by
    unfold crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff f s).mp hs ▸ hf
  have he_mem : e ∈ M.edges.erase f := h.edges_nodup.mem_erase_iff.mpr ⟨hne, he⟩
  have hf_mem : f ∈ M.edges.erase e := h.edges_nodup.mem_erase_iff.mpr ⟨hne.symm, hf⟩
  have h_del_e := h.delete he
  have h_con_f := h.contract hf
  have h_dc := h_del_e.contract hf_mem
  have h_cd := h_con_f.delete he_mem
  have hnd_ef : (Se ++ Sf).Nodup := nodup_edgeCrosses_append hne
  have hnd_fe : (Sf ++ Se).Nodup := nodup_edgeCrosses_append hne.symm
  have hsub_ef : ∀ s ∈ Se ++ Sf, s ∈ M.crosses := fun s hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact hSe_sub s hs
    · exact hSf_sub s hs
  have hp_ef : (Se ++ Sf).Perm (Sf ++ Se) := List.perm_append_comm
  have hsub_fe : ∀ s ∈ Sf ++ Se, s ∈ M.crosses := fun s hs => hsub_ef s (hp_ef.symm.mem_iff.mp hs)
  have hSe_nin_Sf : ∀ s ∈ Se, s / 4 ≠ f := fun s hs heq => by
    rw [mem_edgeCrosses_iff] at hs; exact hne (hs.symm.trans heq)
  have hSf_nin_Se : ∀ s ∈ Sf, s ∉ Se := fun s hs hmem => by
    rw [mem_edgeCrosses_iff] at hs hmem; exact hne (hmem.symm.trans hs)
  -- Helper: sw on f fixes Se and leaves (M.crosses \ Se) in (M.crosses \ Se)
  have htsw_on_Se : ∀ s ∈ Se, M.tauSwap f s = M.tau s := fun s hs => by
    have hne_f : s / 4 ≠ f := hSe_nin_Sf s hs
    simp [tauSwap, beq_iff_eq, hne_f]
  have hdel_tsw_eq : ∀ z ∈ M.crosses, z ∉ Se →
      (M.delete e).tauSwap f z = skipList (M.tauSwap f) Se z := by
    intro z hz hz_nin
    have hz_del : z ∈ (M.delete e).crosses := by
      unfold crosses; rw [delete_edges, mem_activeCrosses_iff]
      rw [crosses, mem_activeCrosses_iff] at hz
      refine h.edges_nodup.mem_erase_iff.mpr ⟨?_, hz⟩
      intro hdiv; apply hz_nin; rw [mem_edgeCrosses_iff]; exact hdiv
    by_cases hzf : z / 4 = f
    · have hts_in : theta0 (sigma0 z) ∈ M.crosses := by
        rw [← M.theta_sigma_eq]; exact Valid.crosses_mem_theta (Valid.crosses_mem_sigma hz)
      have hts_nin : theta0 (sigma0 z) ∉ Se := fun hmem => by
        rw [mem_edgeCrosses_iff, theta0_div4, sigma0_div4] at hmem
        exact hne (hmem.symm.trans hzf)
      have hts_fold : theta0 (sigma0 z) ∈ Se.foldl (fun l s => l.erase s) M.crosses :=
        (mem_foldl_erase Se M.crosses _ (activeCrosses_nodup _ h.edges_nodup)).mpr ⟨hts_in, hts_nin⟩
      have hfo1 : isFirstOut M.tau Se (theta0 (sigma0 z)) (skipList M.tau Se (theta0 (sigma0 z))) :=
        isFirstOut_skipList Se M.crosses M.tau M.tauInv h.tau_perm (edgeCrosses_nodup e) hSe_sub _ hts_fold
      have hfo2 : isFirstOut (M.tauSwap f) Se z (skipList M.tau Se (theta0 (sigma0 z))) := by
        rcases hfo1 with ⟨k, hk_pos, hk_eq, hy_nin, hk_in⟩
        have hit : ∀ m, 0 < m → m ≤ k → iterFn (M.tauSwap f) m z = iterFn M.tau m (theta0 (sigma0 z)) := by
          intro m hm_pos hm_le
          induction m with
          | zero => omega
          | succ m ih =>
            rw [iterFn_succ, iterFn_succ]
            cases m with
            | zero => simp [iterFn, tauSwap, hzf]
            | succ m' =>
              have h1 := ih (by omega) (by omega)
              rw [h1]
              exact htsw_on_Se _ (hk_in (m' + 1) (by omega) (by omega))
        exact ⟨k, hk_pos, (hit k hk_pos (Nat.le_refl k)).trans hk_eq, hy_nin,
          fun j hj1 hj2 => (hit j hj1 (Nat.le_of_lt hj2)).symm ▸ hk_in j hj1 hj2⟩
      have hz_fold : z ∈ Se.foldl (fun l s => l.erase s) M.crosses :=
        (mem_foldl_erase Se M.crosses _ (activeCrosses_nodup _ h.edges_nodup)).mpr ⟨hz, hz_nin⟩
      have hfo3 := isFirstOut_skipList Se M.crosses (M.tauSwap f) (M.tauSwapInv f)
        (h.tauSwap_perm (e := f)) (edgeCrosses_nodup e) hSe_sub z hz_fold
      have hres := isFirstOut_unique hfo2 hfo3
      simpa [tauSwap, beq_iff_eq, hzf, delete_tau] using hres
    · have hz_fold : z ∈ Se.foldl (fun l s => l.erase s) M.crosses :=
        (mem_foldl_erase Se M.crosses _ (activeCrosses_nodup _ h.edges_nodup)).mpr ⟨hz, hz_nin⟩
      have hfo1 := isFirstOut_skipList Se M.crosses M.tau M.tauInv h.tau_perm (edgeCrosses_nodup e) hSe_sub z hz_fold
      have hfo2 := isFirstOut_congr (by simp [tauSwap, beq_iff_eq, hzf]) (fun s hs => (htsw_on_Se s hs).symm) hfo1
      have hfo3 := isFirstOut_skipList Se M.crosses (M.tauSwap f) (M.tauSwapInv f)
        (h.tauSwap_perm (e := f)) (edgeCrosses_nodup e) hSe_sub z hz_fold
      have hres := isFirstOut_unique hfo2 hfo3
      simpa [tauSwap, beq_iff_eq, hzf, delete_tau] using hres
  -- Now compare ((M.delete e).contract f).tau and ((M.contract f).delete e).tau on crosses
  have hcross_perm_e : (M.delete e).crosses.Perm (Se.foldl (fun l s => l.erase s) M.crosses) :=
    perm_activeCrosses_erase M.edges h.edges_nodup he
  have hcross_perm_f : (M.contract f).crosses.Perm (Sf.foldl (fun l s => l.erase s) M.crosses) :=
    perm_activeCrosses_erase M.edges h.edges_nodup hf
  have h_edges_eq : ((M.delete e).contract f).edges = ((M.contract f).delete e).edges := by
    rw [contract_edges, delete_edges, delete_edges, contract_edges, list_erase_comm]
  have h_cross_perm_dc_cd : ((M.delete e).contract f).crosses.Perm ((M.contract f).delete e).crosses :=
    activeCrosses_perm_of_perm (by rw [h_edges_eq])
  have hcross_sub_ef : ∀ x ∈ ((M.delete e).contract f).crosses,
      x ∈ (Se ++ Sf).foldl (fun l s => l.erase s) M.crosses := by
    intro x hx
    unfold crosses at hx ⊢
    rw [contract_edges, delete_edges, mem_activeCrosses_iff] at hx
    rw [mem_foldl_erase _ _ x (activeCrosses_nodup _ h.edges_nodup)]
    refine ⟨(mem_activeCrosses_iff _ _).mpr (List.mem_of_mem_erase (List.mem_of_mem_erase hx)), ?_⟩
    intro hmem
    rcases List.mem_append.mp hmem with hm | hm
    · rw [mem_edgeCrosses_iff] at hm
      have h2 := List.mem_of_mem_erase hx
      rw [← hm] at h2
      exact (List.Nodup.not_mem_erase h.edges_nodup) h2
    · rw [mem_edgeCrosses_iff] at hm
      rw [← hm] at hx
      exact (List.Nodup.not_mem_erase (List.Nodup.erase e h.edges_nodup)) hx
  have htau_dc_eq : ∀ x ∈ ((M.delete e).contract f).crosses,
      ((M.delete e).contract f).tau x = skipList (M.tauSwap f) (Se ++ Sf) x := by
    intro x hx
    rw [h_del_e.contract_tau_eq_skipList hf_mem x hx]
    have hx_del : x ∈ (M.delete e).crosses := by
      unfold crosses at hx ⊢
      rw [contract_edges, delete_edges, mem_activeCrosses_iff] at hx
      rw [delete_edges, mem_activeCrosses_iff]
      exact List.mem_of_mem_erase hx
    have hx_M : x ∈ M.crosses := by
      unfold crosses at hx_del ⊢; rw [delete_edges, mem_activeCrosses_iff] at hx_del
      rw [mem_activeCrosses_iff]; exact List.mem_of_mem_erase hx_del
    have hx_nin_Se : x ∉ Se := fun hm => by
      unfold crosses at hx_del; rw [delete_edges, mem_activeCrosses_iff] at hx_del
      rw [mem_edgeCrosses_iff] at hm; rw [← hm] at hx_del
      exact (List.Nodup.not_mem_erase h.edges_nodup) hx_del
    have hSf_del : ∀ s ∈ Sf, s ∈ (M.delete e).crosses := fun s hs => by
      unfold crosses; rw [delete_edges, mem_activeCrosses_iff]
      exact (mem_edgeCrosses_iff f s).mp hs ▸ hf_mem
    have h_perm_dc : ((M.delete e).contract f).crosses.Perm (Sf.foldl (fun l s => l.erase s) (M.delete e).crosses) :=
      perm_activeCrosses_erase (M.delete e).edges h_del_e.edges_nodup hf_mem
    have hx_fold1 : x ∈ Sf.foldl (fun l s => l.erase s) (M.delete e).crosses := h_perm_dc.mem_iff.mp hx
    have ha_se := cycleCount_skipList_aux Se M.crosses (M.tauSwap f) (M.tauSwapInv f)
      (h.tauSwap_perm (e := f)) hSe_sub (edgeCrosses_nodup e)
    have h_del_perm_se : PermOn (M.delete e).crosses (skipList (M.tauSwap f) Se) (skipList (M.tauSwapInv f) Se) :=
      ⟨activeCrosses_nodup _ h_del_e.edges_nodup,
        fun z hz => hcross_perm_e.symm.mem_iff.mp (ha_se.1.mem_f z (hcross_perm_e.mem_iff.mp hz)),
        fun z hz => hcross_perm_e.symm.mem_iff.mp (ha_se.1.mem_fInv z (hcross_perm_e.mem_iff.mp hz)),
        fun z hz => ha_se.1.left_inv z (hcross_perm_e.mem_iff.mp hz),
        fun z hz => ha_se.1.right_inv z (hcross_perm_e.mem_iff.mp hz)⟩
    have hfo1 := isFirstOut_skipList Sf (M.delete e).crosses ((M.delete e).tauSwap f) ((M.delete e).tauSwapInv f)
      (h_del_e.tauSwap_perm (e := f)) (edgeCrosses_nodup f) hSf_del x hx_fold1
    have hfo2 : isFirstOut (skipList (M.tauSwap f) Se) Sf x (skipList ((M.delete e).tauSwap f) Sf x) :=
      isFirstOut_congr (hdel_tsw_eq x hx_M hx_nin_Se)
        (fun s hs => hdel_tsw_eq s (hSf_sub s hs) (hSf_nin_Se s hs)) hfo1
    have hfo3 := isFirstOut_skipList Sf (M.delete e).crosses (skipList (M.tauSwap f) Se) (skipList (M.tauSwapInv f) Se)
      h_del_perm_se (edgeCrosses_nodup f) hSf_del x hx_fold1
    rw [skipList_append]
    exact isFirstOut_unique hfo2 hfo3
  have htau_cd_eq : ∀ x ∈ ((M.delete e).contract f).crosses,
      ((M.contract f).delete e).tau x = skipList (M.tauSwap f) (Sf ++ Se) x := by
    intro x hx
    have hx_cd : x ∈ ((M.contract f).delete e).crosses := h_cross_perm_dc_cd.mem_iff.mp hx
    have h_perm_cd : ((M.contract f).delete e).crosses.Perm (Se.foldl (fun l s => l.erase s) (M.contract f).crosses) :=
      perm_activeCrosses_erase (M.contract f).edges h_con_f.edges_nodup he_mem
    have hx_fold : x ∈ Se.foldl (fun l s => l.erase s) (M.contract f).crosses := h_perm_cd.mem_iff.mp hx_cd
    have hSe_con : ∀ s ∈ Se, s ∈ (M.contract f).crosses := fun s hs => by
      unfold crosses; rw [contract_edges, mem_activeCrosses_iff]
      exact (mem_edgeCrosses_iff e s).mp hs ▸ he_mem
    have ha_sf := cycleCount_skipList_aux Sf M.crosses (M.tauSwap f) (M.tauSwapInv f)
      (h.tauSwap_perm (e := f)) hSf_sub (edgeCrosses_nodup f)
    have h_con_perm_sf : PermOn (M.contract f).crosses (skipList (M.tauSwap f) Sf) (skipList (M.tauSwapInv f) Sf) :=
      ⟨activeCrosses_nodup _ h_con_f.edges_nodup,
        fun z hz => hcross_perm_f.symm.mem_iff.mp (ha_sf.1.mem_f z (hcross_perm_f.mem_iff.mp hz)),
        fun z hz => hcross_perm_f.symm.mem_iff.mp (ha_sf.1.mem_fInv z (hcross_perm_f.mem_iff.mp hz)),
        fun z hz => ha_sf.1.left_inv z (hcross_perm_f.mem_iff.mp hz),
        fun z hz => ha_sf.1.right_inv z (hcross_perm_f.mem_iff.mp hz)⟩
    have hfo1 := isFirstOut_skipList Se (M.contract f).crosses (M.contract f).tau (M.contract f).tauInv
      h_con_f.tau_perm (edgeCrosses_nodup e) hSe_con x hx_fold
    have hx_con : x ∈ (M.contract f).crosses := by
      unfold crosses at hx_cd ⊢; rw [delete_edges, mem_activeCrosses_iff] at hx_cd
      rw [mem_activeCrosses_iff]; exact List.mem_of_mem_erase hx_cd
    have hfo2 := isFirstOut_congr (h.contract_tau_eq_skipList hf x hx_con)
      (fun s hs => h.contract_tau_eq_skipList hf s (hSe_con s hs)) hfo1
    have hfo3 := isFirstOut_skipList Se (M.contract f).crosses (skipList (M.tauSwap f) Sf) (skipList (M.tauSwapInv f) Sf)
      h_con_perm_sf (edgeCrosses_nodup e) hSe_con x hx_fold
    rw [delete_tau, skipList_append]
    exact isFirstOut_unique hfo2 hfo3
  have htau_agree : ∀ x ∈ ((M.delete e).contract f).crosses,
      ((M.delete e).contract f).tau x = ((M.contract f).delete e).tau x := by
    intro x hx
    rw [htau_dc_eq x hx, htau_cd_eq x hx]
    exact skipList_perm (h.tauSwap_perm (e := f)) hnd_ef hsub_ef hp_ef x (hcross_sub_ef x hx)
  have htauInv_agree : ∀ x ∈ ((M.delete e).contract f).crosses,
      ((M.delete e).contract f).tauInv x = ((M.contract f).delete e).tauInv x :=
    PermOn.inv_eq_of_eq h_dc.tau_perm h_cd.tau_perm h_cross_perm_dc_cd htau_agree
  refine ⟨by rw [h_edges_eq], rfl, ?_, htau_agree, htauInv_agree⟩
  -- emptyV equality via cycleCount_skipList_aux on M.tauSwap f
  have h_emp_dc : ((M.delete e).contract f).emptyV =
      M.emptyV + emptyBySkip M.tau M.crosses Se / 2 +
        emptyBySkip (M.delete e).phi (M.delete e).crosses Sf / 2 := rfl
  have h_emp_cd : ((M.contract f).delete e).emptyV =
      M.emptyV + emptyBySkip M.phi M.crosses Sf / 2 +
        emptyBySkip (M.contract f).tau (M.contract f).crosses Se / 2 := rfl
  have heq_e1 : emptyBySkip M.tau M.crosses Se = emptyBySkip (M.tauSwap f) M.crosses Se :=
    emptyBySkip_congr Se M.crosses M.crosses M.tau (M.tauSwap f) (fun s hs => (htsw_on_Se s hs).symm)
  have heq_f1 : emptyBySkip M.phi M.crosses Sf = emptyBySkip (M.tauSwap f) M.crosses Sf :=
    emptyBySkip_congr Sf M.crosses M.crosses M.phi (M.tauSwap f) (fun s hs => by
      have hsf : s / 4 = f := (mem_edgeCrosses_iff f s).mp hs
      simp [tauSwap, hsf, phi])
  have hSf_del : ∀ s ∈ Sf, s ∈ (M.delete e).crosses := fun s hs => by
    unfold crosses; rw [delete_edges, mem_activeCrosses_iff]
    exact (mem_edgeCrosses_iff f s).mp hs ▸ hf_mem
  have hSe_con : ∀ s ∈ Se, s ∈ (M.contract f).crosses := fun s hs => by
    unfold crosses; rw [contract_edges, mem_activeCrosses_iff]
    exact (mem_edgeCrosses_iff e s).mp hs ▸ he_mem
  have heq_f2 : emptyBySkip (M.delete e).phi (M.delete e).crosses Sf =
      emptyBySkip (skipList (M.tauSwap f) Se) (M.delete e).crosses Sf :=
    emptyBySkip_congr Sf (M.delete e).crosses (M.delete e).crosses (M.delete e).phi (skipList (M.tauSwap f) Se)
      (fun s hs => by
        have hsf : s / 4 = f := (mem_edgeCrosses_iff f s).mp hs
        have h_eq1 : (M.delete e).phi s = (M.delete e).tauSwap f s := by
          simp [tauSwap, hsf, phi]
        rw [h_eq1]
        exact hdel_tsw_eq s (hSf_sub s hs) (hSf_nin_Se s hs))
  have heq_e2 : emptyBySkip (M.contract f).tau (M.contract f).crosses Se =
      emptyBySkip (skipList (M.tauSwap f) Sf) (M.contract f).crosses Se :=
    emptyBySkip_congr Se (M.contract f).crosses (M.contract f).crosses (M.contract f).tau (skipList (M.tauSwap f) Sf)
      (fun s hs => h.contract_tau_eq_skipList hf s (hSe_con s hs))
  have ha_se := cycleCount_skipList_aux Se M.crosses (M.tauSwap f) (M.tauSwapInv f)
    (h.tauSwap_perm (e := f)) hSe_sub (edgeCrosses_nodup e)
  have ha_sf := cycleCount_skipList_aux Sf M.crosses (M.tauSwap f) (M.tauSwapInv f)
    (h.tauSwap_perm (e := f)) hSf_sub (edgeCrosses_nodup f)
  have h_px_f := emptyBySkip_perm_xs ha_se.1 hcross_perm_e.symm (edgeCrosses_nodup f)
    (fun s hs => hcross_perm_e.mem_iff.mp (hSf_del s hs))
  have h_px_e := emptyBySkip_perm_xs ha_sf.1 hcross_perm_f.symm (edgeCrosses_nodup e)
    (fun s hs => hcross_perm_f.mem_iff.mp (hSe_con s hs))
  have h_app_ef := emptyBySkip_append (h.tauSwap_perm (e := f)) hnd_ef hsub_ef
  have h_app_fe := emptyBySkip_append (h.tauSwap_perm (e := f)) hnd_fe hsub_fe
  have h_perm_emp := emptyBySkip_perm (h.tauSwap_perm (e := f)) hnd_ef hsub_ef hp_ef
  -- Parities (via Valid.emptyBySkip_tau_even!)
  have hev_emp_e1 : emptyBySkip M.tau M.crosses Se % 2 = 0 := h.emptyBySkip_tau_even he
  have hev_emp_f1 : emptyBySkip M.phi M.crosses Sf % 2 = 0 := h.dual.emptyBySkip_tau_even hf
  have hev_emp_f2 : emptyBySkip (M.delete e).phi (M.delete e).crosses Sf % 2 = 0 :=
    h_del_e.dual.emptyBySkip_tau_even hf_mem
  have hev_emp_e2 : emptyBySkip (M.contract f).tau (M.contract f).crosses Se % 2 = 0 :=
    h_con_f.emptyBySkip_tau_even he_mem
  rw [h_emp_dc, h_emp_cd]
  dsimp only [Se, Sf] at *
  omega

theorem Valid.contract_contract_equiv {M : Premap} (h : M.Valid) {e f : Nat}
    (he : e ∈ M.edges) (hf : f ∈ M.edges) (hne : e ≠ f) :
    PremapEquiv ((M.contract e).contract f) ((M.contract f).contract e) := by
  have h1 : (M.contract e).contract f = ((M.dual.delete e).delete f).dual := by
    rw [contract_eq_dual_delete_dual, contract_eq_dual_delete_dual, dual_dual]
  have h2 : (M.contract f).contract e = ((M.dual.delete f).delete e).dual := by
    rw [contract_eq_dual_delete_dual, contract_eq_dual_delete_dual, dual_dual]
  rw [h1, h2]
  exact (h.dual.delete_delete_equiv he hf hne).dual

end Premap

/-! ## Section 5: Orientability-Aware Packaged Ribbon Graphs (`OriPackagedV`, `OriPackaged`) -/

section Packaged

open Premap

def newIsoBlocksDelete (M : Premap) (blockOf : Nat → Nat) (e : Nat) : List Nat :=
  let a := 4 * e
  let ta := M.theta a
  let sa := M.sigma a
  let tsa := M.theta sa
  (if M.tau a == a then [blockOf a] else []) ++
  (if M.tau ta == ta then [blockOf ta] else []) ++
  (if (M.tau a == ta && M.tau ta == a) || (M.tau a == tsa && M.tau tsa == a)
    then [blockOf a] else [])

structure OriPackagedV where
  M : Premap
  blockOf : Nat → Nat
  isoBlocks : List Nat
  blockIds : List Nat
  blockW : Nat → Nat
  blockNo : Nat → Bool
  ePlus : Nat → Bool

namespace OriPackagedV

structure Valid (P : OriPackagedV) : Prop where
  mValid : P.M.Valid
  isoLen : P.isoBlocks.length = P.M.emptyV
  blockIdsNodup : P.blockIds.Nodup
  blockOfMem : ∀ x ∈ P.M.crosses, P.blockOf x ∈ P.blockIds
  isoMem : ∀ b ∈ P.isoBlocks, b ∈ P.blockIds
  blockOfTau : ∀ x ∈ P.M.crosses, P.blockOf (P.M.tau x) = P.blockOf x
  blockOfSigma : ∀ x ∈ P.M.crosses, P.blockOf (P.M.sigma x) = P.blockOf x
  ePlusTau : ∀ x ∈ P.M.crosses, P.blockNo (P.blockOf x) = false → P.ePlus (P.M.tau x) = P.ePlus x
  ePlusSigma : ∀ x ∈ P.M.crosses, P.blockNo (P.blockOf x) = false → P.ePlus (P.M.sigma x) = !(P.ePlus x)

def mu (P : OriPackagedV) (e : Nat) : Nat :=
  let a := 4 * e
  if P.blockOf a == P.blockOf (P.M.theta a) then 1 else 2

def edgeSignB (P : OriPackagedV) (e : Nat) : Bool :=
  let a := 4 * e
  if P.ePlus a then P.ePlus (P.M.theta (P.M.sigma a)) else P.ePlus (P.M.theta a)

def delete (P : OriPackagedV) (e : Nat) : OriPackagedV :=
  { M := P.M.delete e
    blockOf := P.blockOf
    isoBlocks := P.isoBlocks ++ newIsoBlocksDelete P.M P.blockOf e
    blockIds := P.blockIds
    blockW := P.blockW
    blockNo := P.blockNo
    ePlus := P.ePlus }

theorem delete_M (P : OriPackagedV) (e : Nat) : (P.delete e).M = P.M.delete e := rfl
theorem delete_blockOf (P : OriPackagedV) (e : Nat) : (P.delete e).blockOf = P.blockOf := rfl
theorem delete_isoBlocks (P : OriPackagedV) (e : Nat) :
    (P.delete e).isoBlocks = P.isoBlocks ++ newIsoBlocksDelete P.M P.blockOf e := rfl
theorem delete_blockNo (P : OriPackagedV) (e : Nat) : (P.delete e).blockNo = P.blockNo := rfl
theorem delete_ePlus (P : OriPackagedV) (e : Nat) : (P.delete e).ePlus = P.ePlus := rfl

theorem contract_sigma (M : Premap) (e x : Nat) : (M.contract e).sigma x = M.sigma x := by
  have h_ori : (M.contract e).oriDual = M.oriDual := by
    unfold Premap.contract Premap.dual Premap.delete; simp
  unfold Premap.sigma; rw [h_ori]

def contract (P : OriPackagedV) (e : Nat) : OriPackagedV :=
  let a := 4 * e
  let ta := P.M.theta a
  let bu := P.blockOf a
  let bv := P.blockOf ta
  let keep := min bu bv
  let drop := max bu bv
  let sgn := P.edgeSignB e
  let extra := List.replicate (emptyBySkip P.M.phi P.M.crosses (edgeCrosses e) / 2) keep
  if bu == bv then
    { M := P.M.contract e
      blockOf := P.blockOf
      isoBlocks := P.isoBlocks ++ extra
      blockIds := P.blockIds
      blockW := fun b => if b == bu then P.blockW bu + 1 else P.blockW b
      blockNo := fun b => if b == bu then (P.blockNo bu || !sgn || (P.M.edgeType e == EdgeType.twistedLoop)) else P.blockNo b
      ePlus := P.ePlus }
  else
    let doFlip := (P.blockNo bu == false) && (P.blockNo bv == false) && (sgn == false)
    { M := P.M.contract e
      blockOf := fun x => if P.blockOf x == drop then keep else P.blockOf x
      isoBlocks := P.isoBlocks.map (fun b => if b == drop then keep else b) ++ extra
      blockIds := P.blockIds.erase drop
      blockW := fun b => if b == keep then P.blockW bu + P.blockW bv else P.blockW b
      blockNo := fun b => if b == keep then (P.blockNo bu || P.blockNo bv) else P.blockNo b
      ePlus := fun x => if doFlip && (P.blockOf x == bv) then !(P.ePlus x) else P.ePlus x }

theorem contract_eq_same (P : OriPackagedV) (e : Nat)
    (h : P.blockOf (4 * e) = P.blockOf (P.M.theta (4 * e))) :
    let a := 4 * e
    let bu := P.blockOf a
    let sgn := P.edgeSignB e
    let extra := List.replicate (emptyBySkip P.M.phi P.M.crosses (edgeCrosses e) / 2) bu
    P.contract e =
    { M := P.M.contract e
      blockOf := P.blockOf
      isoBlocks := P.isoBlocks ++ extra
      blockIds := P.blockIds
      blockW := fun b => if b == bu then P.blockW bu + 1 else P.blockW b
      blockNo := fun b => if b == bu then (P.blockNo bu || !sgn || (P.M.edgeType e == EdgeType.twistedLoop)) else P.blockNo b
      ePlus := P.ePlus } := by
  intro a bu sgn extra
  unfold contract
  dsimp only
  rw [if_pos (beq_iff_eq.mpr h)]
  have hmin : min (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) = bu := by
    dsimp only [bu, a]; rw [← h, Nat.min_self]
  dsimp only [extra]
  rw [hmin]

theorem contract_eq_diff (P : OriPackagedV) (e : Nat)
    (h : P.blockOf (4 * e) ≠ P.blockOf (P.M.theta (4 * e))) :
    let a := 4 * e
    let ta := P.M.theta a
    let bu := P.blockOf a
    let bv := P.blockOf ta
    let keep := min bu bv
    let drop := max bu bv
    let sgn := P.edgeSignB e
    let extra := List.replicate (emptyBySkip P.M.phi P.M.crosses (edgeCrosses e) / 2) keep
    let doFlip := (P.blockNo bu == false) && (P.blockNo bv == false) && (sgn == false)
    P.contract e =
    { M := P.M.contract e
      blockOf := fun x => if P.blockOf x == drop then keep else P.blockOf x
      isoBlocks := P.isoBlocks.map (fun b => if b == drop then keep else b) ++ extra
      blockIds := P.blockIds.erase drop
      blockW := fun b => if b == keep then P.blockW bu + P.blockW bv else P.blockW b
      blockNo := fun b => if b == keep then (P.blockNo bu || P.blockNo bv) else P.blockNo b
      ePlus := fun x => if doFlip && (P.blockOf x == bv) then !(P.ePlus x) else P.ePlus x } := by
  intro a ta bu bv keep drop sgn extra doFlip
  unfold contract
  dsimp only
  rw [if_neg (mt beq_iff_eq.mp h)]

theorem PermOn.inj {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs) (heq : f x = f y) : x = y := by
  have := congrArg fInv heq
  rwa [h.left_inv x hx, h.left_inv y hy] at this

theorem edgeCrosses_perm_atst (M : Premap) (e : Nat) :
    let a := 4 * e
    (edgeCrosses e).Perm [a, M.theta a, M.sigma a, M.theta (M.sigma a)] := by
  intro a
  have h1 : M.theta a = if M.oriDual then a + 2 else a + 1 := by
    unfold Premap.theta theta0 sigma0
    have hd : a / 4 = e := Nat.mul_div_right e (by decide)
    have hm : a % 4 = 0 := by omega
    cases M.oriDual <;> simp [a, hd, hm]
  have h2 : M.sigma a = if M.oriDual then a + 1 else a + 2 := by
    unfold Premap.sigma theta0 sigma0
    have hd : a / 4 = e := Nat.mul_div_right e (by decide)
    have hm : a % 4 = 0 := by omega
    cases M.oriDual <;> simp [a, hd, hm]
  have h3 : M.theta (M.sigma a) = a + 3 := by
    rw [h2]; unfold Premap.theta theta0 sigma0
    have hd1 : (a + 1) / 4 = e := by omega
    have hd2 : (a + 2) / 4 = e := by omega
    have hm1 : (a + 1) % 4 = 1 := by omega
    have hm2 : (a + 2) % 4 = 2 := by omega
    cases M.oriDual <;> simp [a, hd1, hd2, hm1, hm2]
  rw [h3, h1, h2]
  unfold edgeCrosses
  cases hdu : M.oriDual <;> simp only [hdu, ↓reduceIte, a]
  · exact List.Perm.refl _
  · exact List.Perm.cons (4 * e) (List.Perm.swap (4 * e + 2) (4 * e + 1) [4 * e + 3])

theorem emptyBySkip_edgeCrosses_eq_two_mul {M : Premap} (h : M.Valid)
    (blockOf : Nat → Nat) {e : Nat} (he : e ∈ M.edges) :
    emptyBySkip M.tau M.crosses (edgeCrosses e) = 2 * (newIsoBlocksDelete M blockOf e).length := by
  let a := 4 * e
  let ta := M.theta a
  let sa := M.sigma a
  let tsa := M.theta sa
  have ha_in : a ∈ M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa [a] using he
  have hta_in : ta ∈ M.crosses := Premap.Valid.crosses_mem_theta ha_in
  have hsa_in : sa ∈ M.crosses := Premap.Valid.crosses_mem_sigma ha_in
  have htsa_in : tsa ∈ M.crosses := Premap.Valid.crosses_mem_theta hsa_in
  have hS_sub : ∀ s ∈ edgeCrosses e, s ∈ M.crosses := fun s hs => by
    unfold Premap.crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff e s).mp hs ▸ he
  have hp := emptyBySkip_perm h.tau_perm (edgeCrosses_nodup e) hS_sub (edgeCrosses_perm_atst M e)
  rw [hp]
  -- Pairwise distinctness of a, ta, sa, tsa
  have hne_a_ta : a ≠ ta := (M.theta_ne a).symm
  have hne_a_sa : a ≠ sa := (M.sigma_ne a).symm
  have hne_sa_tsa : sa ≠ tsa := (M.theta_ne sa).symm
  have hne_ta_tsa : ta ≠ tsa := by
    intro heq
    have := congrArg M.theta heq
    rw [M.theta_invol, M.theta_invol] at this
    exact (M.sigma_ne a).symm this
  have hne_a_tsa : a ≠ tsa := by
    intro heq
    have h4 : theta0 (sigma0 a) = a := by
      calc theta0 (sigma0 a) = M.theta (M.sigma a) := (M.theta_sigma_eq a).symm
        _ = a := heq.symm
    have hm : a % 4 = 0 := by simp [a]
    simp [theta0, sigma0, hm] at h4
    omega
  have hne_ta_sa : ta ≠ sa := by
    intro heq
    have h4 : theta0 (sigma0 a) = a := by
      calc theta0 (sigma0 a) = M.theta (M.sigma a) := (M.theta_sigma_eq a).symm
        _ = M.sigma (M.theta a) := M.theta_sigma_comm a
        _ = M.sigma (M.sigma a) := congrArg M.sigma heq
        _ = a := M.sigma_invol a
    have hm : a % 4 = 0 := by simp [a]
    simp [theta0, sigma0, hm] at h4
    omega
  -- tau_sigma relationships:
  have hts_eq : ∀ x y, x ∈ M.crosses → y ∈ M.crosses → (M.tau x = y ↔ M.tau (M.sigma y) = M.sigma x) := by
    intro x y hx hy
    constructor
    · intro hxy
      have hti : M.tauInv y = x := by rw [← hxy]; exact h.tau_perm.left_inv x hx
      rw [h.tau_sigma y hy, hti]
    · intro hsig
      have hmx := h.tau_sigma (M.sigma x) (Premap.Valid.crosses_mem_sigma hx)
      rw [M.sigma_invol] at hmx
      have hinv : M.tauInv (M.sigma x) = M.sigma y := by
        rw [← hsig]; exact h.tau_perm.left_inv (M.sigma y) (Premap.Valid.crosses_mem_sigma hy)
      rw [hinv, M.sigma_invol] at hmx
      exact hmx
  have h_sa_a : M.tau a ≠ sa := fun heq => h.tau_disjoint_sigma a ha_in ⟨1, by simpa [iterFn] using heq⟩
  have h_a_sa' : M.tau sa ≠ a := fun heq => h.tau_disjoint_sigma sa hsa_in ⟨1, by
    change M.tau sa = M.sigma sa; simpa [sa, M.sigma_invol] using heq⟩
  have h_tsa_ta : M.tau ta ≠ tsa := fun heq => h.tau_disjoint_sigma ta hta_in ⟨1, by
    simpa [iterFn, ta, tsa, sa, M.theta_sigma_comm] using heq⟩
  have h_ta_tsa' : M.tau tsa ≠ ta := fun heq => h.tau_disjoint_sigma tsa htsa_in ⟨1, by
    simpa [iterFn, ta, tsa, sa, M.theta_sigma_comm, M.sigma_invol] using heq⟩
  have h_sa_sa : M.tau sa = sa ↔ M.tau a = a := by
    simpa [sa, M.sigma_invol] using (hts_eq a a ha_in ha_in).symm
  have h_tsa_tsa : M.tau tsa = tsa ↔ M.tau ta = ta := by
    have hsig_ta : M.sigma ta = tsa := by simp [ta, tsa, sa, M.theta_sigma_comm]
    simpa [hsig_ta] using (hts_eq ta ta hta_in hta_in).symm
  have h_sa_tsa : M.tau sa = tsa ↔ M.tau ta = a := by
    have hsig_ta : M.sigma ta = tsa := by simp [ta, tsa, sa, M.theta_sigma_comm]
    simpa [sa, hsig_ta] using (hts_eq ta a hta_in ha_in).symm
  have h_tsa_sa : M.tau tsa = sa ↔ M.tau a = ta := by
    have hsig_ta : M.sigma ta = tsa := by simp [ta, tsa, sa, M.theta_sigma_comm]
    simpa [sa, hsig_ta] using (hts_eq a ta ha_in hta_in).symm
  have h_sa_ta : M.tau sa = ta ↔ M.tau tsa = a := by
    have hsig_tsa : M.sigma tsa = ta := by simp [ta, tsa, sa, M.theta_sigma_comm, M.sigma_invol]
    simpa [sa, hsig_tsa] using (hts_eq tsa a htsa_in ha_in).symm
  have h_ta_sa' : M.tau ta = sa ↔ M.tau a = tsa := by
    have hsig_tsa : M.sigma tsa = ta := by simp [ta, tsa, sa, M.theta_sigma_comm, M.sigma_invol]
    simpa [sa, hsig_tsa] using (hts_eq a tsa ha_in htsa_in).symm
  dsimp only [emptyBySkip, newIsoBlocksDelete]
  change (if M.tau a == a then 1 else 0) +
      ((if skip1 M.tau a ta == ta then 1 else 0) +
        ((if skip1 (skip1 M.tau a) ta sa == sa then 1 else 0) +
          ((if skip1 (skip1 (skip1 M.tau a) ta) sa tsa == tsa then 1 else 0) + 0))) =
    2 * ((if M.tau a == a then [blockOf a] else []) ++
         (if M.tau ta == ta then [blockOf ta] else []) ++
         (if (M.tau a == ta && M.tau ta == a) || (M.tau a == tsa && M.tau tsa == a)
           then [blockOf a] else [])).length
  by_cases c1 : M.tau a = a
  · have c1_sa : M.tau sa = sa := h_sa_sa.mpr c1
    have hta_ne_a : M.tau ta ≠ a := fun heq => hne_a_ta (PermOn.inj h.tau_perm ha_in hta_in (c1.trans heq.symm))
    have htsa_ne_a : M.tau tsa ≠ a := fun heq => hne_a_tsa (PermOn.inj h.tau_perm ha_in htsa_in (c1.trans heq.symm))
    have hta_ne_sa : M.tau ta ≠ sa := fun heq => hne_ta_sa (PermOn.inj h.tau_perm hta_in hsa_in (heq.trans c1_sa.symm))
    have htsa_ne_sa : M.tau tsa ≠ sa := fun heq => hne_a_ta (c1.symm.trans (h_tsa_sa.mp heq))
    simp [skip1, beq_iff_eq, c1, c1_sa, hta_ne_a, htsa_ne_a, hta_ne_sa, htsa_ne_sa,
      hne_a_ta, hne_a_ta.symm, hne_a_tsa, hne_a_tsa.symm, hne_ta_sa, hne_ta_sa.symm,
      hne_sa_tsa, hne_sa_tsa.symm, hne_ta_tsa, hne_ta_tsa.symm, hne_a_sa, hne_a_sa.symm]
    by_cases c2 : M.tau ta = ta
    · have c2_tsa : M.tau tsa = tsa := h_tsa_tsa.mpr c2
      simp [c2, c2_tsa, hne_ta_tsa.symm, hne_sa_tsa.symm]
    · have c2_tsa : M.tau tsa ≠ tsa := fun heq => c2 (h_tsa_tsa.mp heq)
      simp [c2, c2_tsa, hne_ta_tsa.symm, hne_sa_tsa.symm, htsa_ne_sa, h_ta_tsa']
  · have c1_sa : M.tau sa ≠ sa := fun heq => c1 (h_sa_sa.mp heq)
    by_cases c2 : M.tau ta = ta
    · have c2_tsa : M.tau tsa = tsa := h_tsa_tsa.mpr c2
      have h_a_ne_ta : M.tau a ≠ ta := fun heq => hne_a_ta (PermOn.inj h.tau_perm ha_in hta_in (heq.trans c2.symm))
      have h_sa_ne_ta : M.tau sa ≠ ta := fun heq => hne_ta_sa.symm (PermOn.inj h.tau_perm hsa_in hta_in (heq.trans c2.symm))
      have h_a_ne_tsa : M.tau a ≠ tsa := fun heq => hne_a_tsa (PermOn.inj h.tau_perm ha_in htsa_in (heq.trans c2_tsa.symm))
      have h_sa_ne_tsa : M.tau sa ≠ tsa := fun heq => hne_a_ta ((h_sa_tsa.mp heq).symm.trans c2)
      simp [skip1, beq_iff_eq, c1, c1_sa, c2, c2_tsa, h_a_ne_ta, h_sa_ne_ta, h_a_ne_tsa, h_sa_ne_tsa,
        hne_a_ta, hne_a_ta.symm, hne_a_tsa, hne_a_tsa.symm, hne_ta_sa, hne_ta_sa.symm,
        hne_sa_tsa, hne_sa_tsa.symm, hne_ta_tsa, hne_ta_tsa.symm, hne_a_sa, hne_a_sa.symm, h_a_sa']
    · have c2_tsa : M.tau tsa ≠ tsa := fun heq => c2 (h_tsa_tsa.mp heq)
      by_cases c3 : M.tau a = ta ∧ M.tau ta = a
      · have h_sa_tsa' : M.tau sa = tsa := h_sa_tsa.mpr c3.2
        have h_tsa_sa' : M.tau tsa = sa := h_tsa_sa.mpr c3.1
        simp [skip1, beq_iff_eq, c3.1, c3.2, h_sa_tsa', h_tsa_sa',
          hne_a_ta, hne_a_ta.symm, hne_a_tsa, hne_a_tsa.symm, hne_ta_sa, hne_ta_sa.symm,
          hne_sa_tsa, hne_sa_tsa.symm, hne_ta_tsa, hne_ta_tsa.symm, hne_a_sa, hne_a_sa.symm]
      · by_cases c4 : M.tau a = tsa ∧ M.tau tsa = a
        · have h_sa_ta' : M.tau sa = ta := h_sa_ta.mpr c4.2
          have h_ta_sa'' : M.tau ta = sa := h_ta_sa'.mpr c4.1
          simp [skip1, beq_iff_eq, c4.1, c4.2, h_sa_ta', h_ta_sa'',
            hne_a_ta, hne_a_ta.symm, hne_a_tsa, hne_a_tsa.symm, hne_ta_sa, hne_ta_sa.symm,
            hne_sa_tsa, hne_sa_tsa.symm, hne_ta_tsa, hne_ta_tsa.symm, hne_a_sa, hne_a_sa.symm]
        · have h_c2 : skip1 M.tau a ta ≠ ta := by
            unfold skip1
            by_cases hta_a : M.tau ta = a
            · simp [beq_iff_eq, hta_a]; exact fun heq => c3 ⟨heq, hta_a⟩
            · simp [beq_iff_eq, hta_a, c2]
          have h_c3 : skip1 (skip1 M.tau a) ta sa ≠ sa := by
            unfold skip1
            by_cases h1 : M.tau sa = a
            · exact absurd h1 h_a_sa'
            · simp only [beq_iff_eq, h1, ↓reduceIte]
              by_cases h2 : M.tau sa = ta
              · have h_tsa_a : M.tau tsa = a := h_sa_ta.mp h2
                by_cases hta_a : M.tau ta = a
                · simp [h2, hta_a]; exact fun heq => h_sa_a heq
                · simp [h2, hta_a]; exact fun heq => c4 ⟨h_ta_sa'.mp heq, h_tsa_a⟩
              · simp [h2, c1_sa]
          have h_c4 : skip1 (skip1 (skip1 M.tau a) ta) sa tsa ≠ tsa := by
            let f1 := skip1 M.tau a
            let f2 := skip1 f1 ta
            have hf1_ne : ∀ y, f1 y = y → M.tau y = y ∨ (M.tau y = a ∧ M.tau a = y) := by
              intro y hy
              unfold f1 skip1 at hy
              by_cases hya : M.tau y = a
              · simp [beq_iff_eq, hya] at hy; exact Or.inr ⟨hya, hy⟩
              · simp [beq_iff_eq, hya] at hy; exact Or.inl hy
            have hf2_ne : ∀ y, f2 y = y → f1 y = y ∨ (f1 y = ta ∧ f1 ta = y) := by
              intro y hy
              unfold f2 skip1 at hy
              by_cases hyta : f1 y = ta
              · simp [beq_iff_eq, hyta] at hy; exact Or.inr ⟨hyta, hy⟩
              · simp [beq_iff_eq, hyta] at hy; exact Or.inl hy
            intro h3
            change skip1 f2 sa tsa = tsa at h3
            unfold skip1 at h3
            by_cases h3s : f2 tsa = sa
            · simp only [beq_iff_eq, h3s, ↓reduceIte] at h3
              have hf1_tsa : f1 tsa = sa := by
                change skip1 f1 ta tsa = sa at h3s
                unfold skip1 at h3s
                by_cases hft : f1 tsa = ta
                · exfalso
                  unfold f1 skip1 at hft
                  by_cases hma : M.tau tsa = a
                  · simp [beq_iff_eq, hma] at hft
                    exact hne_a_sa (PermOn.inj h.tau_perm ha_in hsa_in (hft.trans (h_sa_ta.mpr hma).symm))
                  · simp [beq_iff_eq, hma] at hft
                    exact h_ta_tsa' hft
                · simp [beq_iff_eq, hft] at h3s; exact h3s
              have hm_tsa : M.tau tsa = sa := by
                change skip1 M.tau a tsa = sa at hf1_tsa
                unfold skip1 at hf1_tsa
                by_cases hma : M.tau tsa = a
                · simp [beq_iff_eq, hma] at hf1_tsa; exact absurd hf1_tsa h_sa_a
                · simp [beq_iff_eq, hma] at hf1_tsa; exact hf1_tsa
              have hm_a : M.tau a = ta := h_tsa_sa.mp hm_tsa
              have h_sa_ne_a : M.tau sa ≠ a := h_a_sa'
              have h_sa_ne_ta : M.tau sa ≠ ta := fun heq => hne_a_sa (PermOn.inj h.tau_perm ha_in hsa_in (hm_a.trans heq.symm))
              have h_sa_ne_tsa : M.tau sa ≠ tsa := fun heq => c3 ⟨hm_a, h_sa_tsa.mp heq⟩
              have hf1_sa : f1 sa = M.tau sa := by unfold f1 skip1; simp [beq_iff_eq, h_sa_ne_a]
              have hf2_sa : f2 sa = M.tau sa := by unfold f2 skip1; simp [beq_iff_eq, hf1_sa, h_sa_ne_ta]
              exact h_sa_ne_tsa (hf2_sa ▸ h3)
            · simp only [beq_iff_eq, h3s, ↓reduceIte] at h3
              rcases hf2_ne tsa h3 with hf1t | ⟨hf1t, _⟩
              · rcases hf1_ne tsa hf1t with hm1 | ⟨hm1, hm2⟩
                · exact c2_tsa hm1
                · exact c4 ⟨hm2, hm1⟩
              · unfold f1 skip1 at hf1t
                by_cases hma : M.tau tsa = a
                · simp [beq_iff_eq, hma] at hf1t
                  have h_sa_ta' : M.tau sa = ta := h_sa_ta.mpr hma
                  exact hne_a_sa (PermOn.inj h.tau_perm ha_in hsa_in (hf1t.trans h_sa_ta'.symm))
                · simp [beq_iff_eq, hma] at hf1t
                  exact h_ta_tsa' hf1t
          simp [beq_iff_eq, c1, c2, h_c2, h_c3, h_c4]
          by_cases h3a : M.tau a = ta <;> by_cases h3b : M.tau ta = a <;>
            by_cases h4a : M.tau a = tsa <;> by_cases h4b : M.tau tsa = a <;> simp_all

theorem newIsoBlocksDelete_mem {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges) :
    ∀ b ∈ newIsoBlocksDelete P.M P.blockOf e, b ∈ P.blockIds := by
  intro b hb
  have ha_in : 4 * e ∈ P.M.crosses := by
    unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
  have hta_in : P.M.theta (4 * e) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha_in
  unfold newIsoBlocksDelete at hb
  simp only [List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · split at hb <;> simp at hb; exact hb ▸ h.blockOfMem _ ha_in
  · split at hb <;> simp at hb; exact hb ▸ h.blockOfMem _ hta_in
  · split at hb <;> simp at hb; exact hb ▸ h.blockOfMem _ ha_in

theorem iterFn_invariant {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {α : Type} (g : Nat → α) (hinv : ∀ z ∈ xs, g (f z) = g z) :
    ∀ x ∈ xs, ∀ k, g (iterFn f k x) = g x := by
  intro x hx k
  induction k with
  | zero => rfl
  | succ k ih => rw [iterFn_succ, hinv _ (h.iter_mem hx k), ih]

theorem iterFn_invariant_when {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {Q : Nat → Prop} {g : Nat → Bool}
    (hQ : ∀ z ∈ xs, Q z → Q (f z) ∧ g (f z) = g z) :
    ∀ x ∈ xs, Q x → ∀ k, Q (iterFn f k x) ∧ g (iterFn f k x) = g x := by
  intro x hx hqx k
  induction k with
  | zero => exact ⟨hqx, rfl⟩
  | succ k ih =>
    have h1 := hQ _ (h.iter_mem hx k) ih.1
    rw [iterFn_succ]
    exact ⟨h1.1, h1.2.trans ih.2⟩

theorem Valid.delete {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges) :
    (P.delete e).Valid := by
  have hm := h.mValid.delete he
  have hsub : ∀ x ∈ (P.M.delete e).crosses, x ∈ P.M.crosses := fun x hx => by
    unfold Premap.crosses at hx ⊢
    rw [delete_edges, mem_activeCrosses_iff] at hx
    rw [mem_activeCrosses_iff]
    exact List.mem_of_mem_erase hx
  have hperm_del : (P.M.delete e).crosses.Perm ((edgeCrosses e).foldl (fun l s => l.erase s) P.M.crosses) :=
    perm_activeCrosses_erase P.M.edges h.mValid.edges_nodup he
  have hS_sub : ∀ s ∈ edgeCrosses e, s ∈ P.M.crosses := fun s hs => by
    unfold Premap.crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff e s).mp hs ▸ he
  refine ⟨hm, ?_, h.blockIdsNodup, fun x hx => h.blockOfMem x (hsub x hx), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [delete_isoBlocks, delete_M, List.length_append, h.isoLen, delete_emptyV]
    rw [emptyBySkip_edgeCrosses_eq_two_mul h.mValid P.blockOf he]
    omega
  · intro b hb
    simp only [delete_isoBlocks, List.mem_append] at hb
    rcases hb with hb | hb
    · exact h.isoMem b hb
    · exact newIsoBlocksDelete_mem h he b hb
  · intro x hx
    simp only [delete_blockOf, delete_M]
    have hxM := hsub x hx
    change P.blockOf ((P.M.delete e).tau x) = P.blockOf x
    have h_eq : (P.M.delete e).tau x = skipList P.M.tau (edgeCrosses e) x := rfl
    rw [h_eq]
    rcases isFirstOut_skipList (edgeCrosses e) P.M.crosses P.M.tau P.M.tauInv h.mValid.tau_perm
        (edgeCrosses_nodup e) hS_sub x (hperm_del.mem_iff.mp hx) with ⟨k, _, hk_eq, _, _⟩
    rw [← hk_eq]
    exact iterFn_invariant h.mValid.tau_perm P.blockOf h.blockOfTau x hxM k
  · intro x hx
    simp only [delete_blockOf, delete_M]
    have hxM := hsub x hx
    have hsig : (P.M.delete e).sigma x = P.M.sigma x := rfl
    rw [hsig]; exact h.blockOfSigma x hxM
  · intro x hx hno
    simp only [delete_ePlus, delete_M, delete_blockNo, delete_blockOf] at hno ⊢
    have hxM := hsub x hx
    have h_eq : (P.M.delete e).tau x = skipList P.M.tau (edgeCrosses e) x := rfl
    rw [h_eq]
    rcases isFirstOut_skipList (edgeCrosses e) P.M.crosses P.M.tau P.M.tauInv h.mValid.tau_perm
        (edgeCrosses_nodup e) hS_sub x (hperm_del.mem_iff.mp hx) with ⟨k, _, hk_eq, _, _⟩
    rw [← hk_eq]
    exact (iterFn_invariant_when h.mValid.tau_perm
      (Q := fun z => P.blockNo (P.blockOf z) = false) (g := P.ePlus)
      (fun z hz hqz => ⟨by rw [h.blockOfTau z hz]; exact hqz, h.ePlusTau z hz hqz⟩)
      x hxM hno k).2
  · intro x hx hno
    simp only [delete_ePlus, delete_M, delete_blockNo, delete_blockOf] at hno ⊢
    have hxM := hsub x hx
    have hsig : (P.M.delete e).sigma x = P.M.sigma x := rfl
    rw [hsig]; exact h.ePlusSigma x hxM hno

theorem ePlus_theta_sigma_eq {M : Premap} (h : M.Valid) {e : Nat} (he : e ∈ M.edges)
    (ep : Nat → Bool) (Q : Nat → Prop)
    (ha_in : 4 * e ∈ M.crosses) (hta_in : M.theta (4 * e) ∈ M.crosses)
    (hQa : Q (4 * e)) (hQta : Q (M.theta (4 * e)))
    (hQsig : ∀ z ∈ M.crosses, Q z → Q (M.sigma z))
    (hep_sig : ∀ z ∈ M.crosses, Q z → ep (M.sigma z) = !(ep z))
    (hatst : ep (M.theta (M.sigma (4 * e))) = ep (4 * e)) :
    ∀ z ∈ edgeCrosses e, ep (theta0 (sigma0 z)) = ep z := by
  let a := 4 * e
  let ta := M.theta a
  have hsa_in : M.sigma a ∈ M.crosses := Premap.Valid.crosses_mem_sigma ha_in
  have hQsa : Q (M.sigma a) := hQsig a ha_in hQa
  have hQtsa : Q (M.theta (M.sigma a)) := by
    rw [M.theta_sigma_comm]; exact hQsig ta hta_in hQta
  have hep_ta_eq : ep ta = !(ep a) := by
    have h1 := hep_sig ta hta_in hQta
    have h2 : M.sigma ta = M.theta (M.sigma a) := by simp only [ta]; rw [M.theta_sigma_comm]
    rw [h2, hatst] at h1
    change ep a = !(ep ta) at h1
    cases hpa : ep a <;> cases hpt : ep ta <;> simp_all
  intro z hz
  have hz_atst := (edgeCrosses_perm_atst M e).mem_iff.mp hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz_atst
  rw [← M.theta_sigma_eq z]
  rcases hz_atst with rfl | rfl | rfl | rfl
  · exact hatst
  · have h1 : M.theta (M.sigma ta) = M.sigma a := by
      rw [M.theta_sigma_comm]; simp only [ta]; rw [M.theta_invol]
    rw [h1, hep_sig a ha_in hQa, hep_ta_eq]
  · have h1 : M.theta (M.sigma (M.sigma a)) = ta := by rw [M.sigma_invol]
    rw [h1, hep_sig a ha_in hQa, hep_ta_eq]
  · have h1 : M.theta (M.sigma (M.theta (M.sigma a))) = a := by
      rw [M.theta_sigma_comm, M.theta_invol, M.sigma_invol]
    rw [h1]; exact hatst.symm

theorem Valid.contract {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges) :
    (P.contract e).Valid := by
  have hm := h.mValid.contract he
  have hsub : ∀ x ∈ (P.M.contract e).crosses, x ∈ P.M.crosses := fun x hx => by
    unfold Premap.crosses at hx ⊢
    rw [contract_edges, mem_activeCrosses_iff] at hx
    rw [mem_activeCrosses_iff]
    exact List.mem_of_mem_erase hx
  have ha_in : 4 * e ∈ P.M.crosses := by
    unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
  have hta_in : P.M.theta (4 * e) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha_in
  have hbu_in : P.blockOf (4 * e) ∈ P.blockIds := h.blockOfMem _ ha_in
  have hbv_in : P.blockOf (P.M.theta (4 * e)) ∈ P.blockIds := h.blockOfMem _ hta_in
  have hS_sub : ∀ s ∈ edgeCrosses e, s ∈ P.M.crosses := fun s hs => by
    unfold Premap.crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff e s).mp hs ▸ he
  have h_perm_con : (P.M.contract e).crosses.Perm ((edgeCrosses e).foldl (fun l s => l.erase s) P.M.crosses) :=
    perm_activeCrosses_erase P.M.edges h.mValid.edges_nodup he
  -- Prove blockOf invariance under M.tauSwap e and ePlus invariance when needed
  let a := 4 * e
  let ta := P.M.theta a
  let bu := P.blockOf a
  let bv := P.blockOf ta
  let keep := min bu bv
  let drop := max bu bv
  let sgn := P.edgeSignB e
  have hbu_def : P.blockOf (4 * e) = bu := rfl
  have hbv_def : P.blockOf (P.M.theta (4 * e)) = bv := rfl
  have hbu_in' : bu ∈ P.blockIds := hbu_in
  have hbv_in' : bv ∈ P.blockIds := hbv_in
  have htsw_all : ∀ z ∈ edgeCrosses e, P.blockOf z = bu ∨ P.blockOf z = bv := by
    intro z hz
    have hz_atst : z ∈ [a, P.M.theta a, P.M.sigma a, P.M.theta (P.M.sigma a)] :=
      (edgeCrosses_perm_atst P.M e).mem_iff.mp hz
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz_atst
    rcases hz_atst with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl (h.blockOfSigma a ha_in)
    · rw [P.M.theta_sigma_comm]; exact Or.inr (h.blockOfSigma ta hta_in)
  have htsw_div : ∀ z ∈ edgeCrosses e, theta0 (sigma0 z) ∈ edgeCrosses e := by
    intro z hz
    rw [mem_edgeCrosses_iff] at hz ⊢
    rw [theta0_div4, sigma0_div4, hz]
  by_cases hbubv : bu = bv
  · rw [contract_eq_same P e hbubv]
    have h_blk_tsw : ∀ z ∈ P.M.crosses, P.blockOf (P.M.tauSwap e z) = P.blockOf z := by
      intro z hz
      unfold Premap.tauSwap
      by_cases hdiv : z / 4 = e
      · simp only [beq_iff_eq, hdiv, ↓reduceIte]
        have hz_e : z ∈ edgeCrosses e := (mem_edgeCrosses_iff e z).mpr hdiv
        have hts_e : theta0 (sigma0 z) ∈ edgeCrosses e := htsw_div z hz_e
        have hts_in : theta0 (sigma0 z) ∈ P.M.crosses := hS_sub _ hts_e
        rw [h.blockOfTau _ hts_in]
        rcases htsw_all z hz_e with h1 | h1 <;> rcases htsw_all _ hts_e with h2 | h2 <;>
          simp [h1, h2, hbubv]
      · simp only [beq_iff_eq, hdiv, ↓reduceIte]
        exact h.blockOfTau z hz
    refine ⟨hm, ?_, h.blockIdsNodup, fun x hx => h.blockOfMem x (hsub x hx), ?_, ?_, ?_, ?_, ?_⟩
    · simp [List.length_append, List.length_replicate, h.isoLen, contract_emptyV]
    · intro b hb
      simp only [List.mem_append, List.mem_replicate] at hb
      rcases hb with hb | ⟨_, rfl⟩
      · exact h.isoMem b hb
      · rw [hbu_def]; exact hbu_in'
    · intro x hx
      rw [h.mValid.contract_tau_eq_skipList he x hx]
      rcases isFirstOut_skipList (edgeCrosses e) P.M.crosses (P.M.tauSwap e) (P.M.tauSwapInv e)
        (h.mValid.tauSwap_perm (e := e)) (edgeCrosses_nodup e) hS_sub x (h_perm_con.mem_iff.mp hx)
        with ⟨k, _, hk_eq, _, _⟩
      rw [← hk_eq]
      exact iterFn_invariant (h.mValid.tauSwap_perm (e := e)) P.blockOf h_blk_tsw x (hsub x hx) k
    · intro x hx
      rw [contract_sigma, h.blockOfSigma x (hsub x hx)]
    · intro x hx hno
      have hxM := hsub x hx
      rw [hbu_def] at hno
      rw [h.mValid.contract_tau_eq_skipList he x hx]
      rcases isFirstOut_skipList (edgeCrosses e) P.M.crosses (P.M.tauSwap e) (P.M.tauSwapInv e)
        (h.mValid.tauSwap_perm (e := e)) (edgeCrosses_nodup e) hS_sub x (h_perm_con.mem_iff.mp hx)
        with ⟨k, _, hk_eq, _, _⟩
      rw [← hk_eq]
      by_cases hbx : P.blockOf x = bu
      · simp only [hbx, beq_self_eq_true, ↓reduceIte, Bool.or_eq_false_iff, Bool.not_eq_false'] at hno
        have hno_bu : P.blockNo bu = false := hno.1.1
        have hsgn_t : P.edgeSignB e = true := hno.1.2
        have h_atst : P.ePlus (P.M.theta (P.M.sigma a)) = P.ePlus a := by
          change (if P.ePlus a then P.ePlus (P.M.theta (P.M.sigma a)) else P.ePlus (P.M.theta a)) = true at hsgn_t
          by_cases hae : P.ePlus a = true
          · simp [hae] at hsgn_t; exact hsgn_t.trans hae.symm
          · have haef : P.ePlus a = false := Bool.eq_false_iff.mpr hae
            simp [haef] at hsgn_t
            have hno_bv : P.blockNo (P.blockOf (P.M.theta a)) = false := by
              rw [hbv_def, ← hbubv]; exact hno_bu
            rw [P.M.theta_sigma_comm, h.ePlusSigma _ hta_in hno_bv, hsgn_t, haef]; rfl
        have hts_ep := ePlus_theta_sigma_eq h.mValid he P.ePlus (fun z => P.blockOf z = bu)
          ha_in hta_in rfl hbubv.symm (fun z hz hq => by rw [h.blockOfSigma z hz]; exact hq)
          (fun z hz hq => h.ePlusSigma z hz (hq.symm ▸ hno_bu)) h_atst
        have he_tsw : ∀ z ∈ P.M.crosses, P.blockOf z = bu →
            P.ePlus (P.M.tauSwap e z) = P.ePlus z := by
          intro z hz hbz
          unfold Premap.tauSwap
          by_cases hdiv : z / 4 = e
          · simp only [beq_iff_eq, hdiv, ↓reduceIte]
            have hz_e : z ∈ edgeCrosses e := (mem_edgeCrosses_iff e z).mpr hdiv
            have hts_e : theta0 (sigma0 z) ∈ edgeCrosses e := htsw_div z hz_e
            have hts_in : theta0 (sigma0 z) ∈ P.M.crosses := hS_sub _ hts_e
            have hts_blk : P.blockOf (theta0 (sigma0 z)) = bu := by
              rcases htsw_all _ hts_e with h1 | h1 <;> simp [h1, hbubv]
            rw [h.ePlusTau _ hts_in (hts_blk.symm ▸ hno_bu), hts_ep z hz_e]
          · simp only [beq_iff_eq, hdiv, ↓reduceIte]
            exact h.ePlusTau z hz (hbz.symm ▸ hno_bu)
        exact (iterFn_invariant_when (h.mValid.tauSwap_perm (e := e))
          (Q := fun z => P.blockOf z = bu) (g := P.ePlus)
          (fun z hz hqz => ⟨by rw [h_blk_tsw z hz]; exact hqz, he_tsw z hz hqz⟩)
          x hxM hbx k).2
      · simp only [beq_iff_eq, hbx, ↓reduceIte] at hno
        exact (iterFn_invariant_when (h.mValid.tauSwap_perm (e := e))
          (Q := fun z => P.blockOf z = P.blockOf x) (g := P.ePlus)
          (fun z hz hqz => by
            have hne_e : z / 4 ≠ e := fun hdiv => by
              have hze := (mem_edgeCrosses_iff e _).mpr hdiv
              rcases htsw_all _ hze with h1 | h1
              · exact hbx (hqz.symm.trans h1)
              · exact hbx (hqz.symm.trans (h1.trans hbubv.symm))
            have htsw_z : P.M.tauSwap e z = P.M.tau z := by unfold Premap.tauSwap; simp [beq_iff_eq, hne_e]
            refine ⟨by rw [h_blk_tsw z hz]; exact hqz, ?_⟩
            rw [htsw_z]; exact h.ePlusTau z hz (hqz.symm ▸ hno))
          x hxM rfl k).2
    · intro x hx hno
      have hxM := hsub x hx
      rw [hbu_def] at hno
      rw [contract_sigma]
      by_cases hbx : P.blockOf x = bu
      · simp only [hbx, beq_self_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at hno
        exact h.ePlusSigma x hxM (hbx.symm ▸ hno.1.1)
      · simp only [beq_iff_eq, hbx, ↓reduceIte] at hno
        exact h.ePlusSigma x hxM hno
  · -- Case bu ≠ bv
    rw [contract_eq_diff P e hbubv]
    have hkd : keep ≠ drop := by dsimp [keep, drop]; omega
    have hkeep_in : keep ∈ P.blockIds := by
      dsimp [keep]; by_cases hle : bu ≤ bv <;> simp [Nat.min_def, hle, hbu_in', hbv_in']
    let blk' : Nat → Nat := fun b => if b == drop then keep else b
    have h_map_bu : blk' bu = keep := by
      dsimp [blk', keep, drop]; by_cases hle : bu ≤ bv <;> simp [Nat.min_def, Nat.max_def, hle] <;> omega
    have h_map_bv : blk' bv = keep := by
      dsimp [blk', keep, drop]; by_cases hle : bu ≤ bv <;> simp [Nat.min_def, Nat.max_def, hle] <;> omega
    have h_blk_tsw : ∀ z ∈ P.M.crosses, blk' (P.blockOf (P.M.tauSwap e z)) = blk' (P.blockOf z) := by
      intro z hz
      unfold Premap.tauSwap
      by_cases hdiv : z / 4 = e
      · simp only [beq_iff_eq, hdiv, ↓reduceIte]
        have hz_e : z ∈ edgeCrosses e := (mem_edgeCrosses_iff e z).mpr hdiv
        have hts_e : theta0 (sigma0 z) ∈ edgeCrosses e := htsw_div z hz_e
        have hts_in : theta0 (sigma0 z) ∈ P.M.crosses := hS_sub _ hts_e
        rw [h.blockOfTau _ hts_in]
        rcases htsw_all z hz_e with h1 | h1 <;> rcases htsw_all _ hts_e with h2 | h2 <;>
          simp only [h1, h2, h_map_bu, h_map_bv]
      · simp only [beq_iff_eq, hdiv, ↓reduceIte]
        rw [h.blockOfTau z hz]
    let doFlip := (P.blockNo bu == false) && (P.blockNo bv == false) && (sgn == false)
    let ep' : Nat → Bool := fun x => if doFlip && (P.blockOf x == bv) then !(P.ePlus x) else P.ePlus x
    refine ⟨hm, ?_, List.Nodup.erase drop h.blockIdsNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [List.length_append, List.length_map, List.length_replicate, h.isoLen, contract_emptyV]
    · intro x hx
      have hxM := hsub x hx
      dsimp only
      rw [hbu_def, hbv_def]
      change (if P.blockOf x == drop then keep else P.blockOf x) ∈ P.blockIds.erase drop
      by_cases hdx : P.blockOf x = drop
      · simp only [beq_iff_eq, hdx, ↓reduceIte, h.blockIdsNodup.mem_erase_iff]; exact ⟨hkd, hkeep_in⟩
      · simp only [beq_iff_eq, hdx, ↓reduceIte, h.blockIdsNodup.mem_erase_iff]; exact ⟨hdx, h.blockOfMem x hxM⟩
    · intro b hb
      dsimp only at hb
      rw [hbu_def, hbv_def] at hb
      change b ∈ P.isoBlocks.map (fun b0 => if b0 == drop then keep else b0) ++
          List.replicate (emptyBySkip P.M.phi P.M.crosses (edgeCrosses e) / 2) keep at hb
      change b ∈ P.blockIds.erase drop
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at hb
      rcases hb with ⟨b0, hb0, rfl⟩ | ⟨_, rfl⟩
      · by_cases hdb : b0 = drop
        · simp only [beq_iff_eq, hdb, ↓reduceIte, h.blockIdsNodup.mem_erase_iff]; exact ⟨hkd, hkeep_in⟩
        · simp only [beq_iff_eq, hdb, ↓reduceIte, h.blockIdsNodup.mem_erase_iff]; exact ⟨hdb, h.isoMem b0 hb0⟩
      · exact h.blockIdsNodup.mem_erase_iff.mpr ⟨hkd, hkeep_in⟩
    · intro x hx
      dsimp only
      rw [hbu_def, hbv_def, h.mValid.contract_tau_eq_skipList he x hx]
      rcases isFirstOut_skipList (edgeCrosses e) P.M.crosses (P.M.tauSwap e) (P.M.tauSwapInv e)
        (h.mValid.tauSwap_perm (e := e)) (edgeCrosses_nodup e) hS_sub x (h_perm_con.mem_iff.mp hx)
        with ⟨k, _, hk_eq, _, _⟩
      rw [← hk_eq]
      exact iterFn_invariant (h.mValid.tauSwap_perm (e := e)) (fun z => blk' (P.blockOf z)) h_blk_tsw x (hsub x hx) k
    · intro x hx
      dsimp only
      rw [hbu_def, hbv_def, contract_sigma, h.blockOfSigma x (hsub x hx)]
    · intro x hx hno
      have hxM := hsub x hx
      dsimp only at hno ⊢
      rw [hbu_def, hbv_def] at hno ⊢
      change (if blk' (P.blockOf x) == keep then P.blockNo bu || P.blockNo bv else P.blockNo (blk' (P.blockOf x))) = false at hno
      change ep' ((P.M.contract e).tau x) = ep' x
      rw [h.mValid.contract_tau_eq_skipList he x hx]
      rcases isFirstOut_skipList (edgeCrosses e) P.M.crosses (P.M.tauSwap e) (P.M.tauSwapInv e)
        (h.mValid.tauSwap_perm (e := e)) (edgeCrosses_nodup e) hS_sub x (h_perm_con.mem_iff.mp hx)
        with ⟨k, _, hk_eq, _, _⟩
      rw [← hk_eq]
      by_cases hbx : blk' (P.blockOf x) = keep
      · simp only [hbx, beq_self_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at hno
        have hno_bu : P.blockNo bu = false := hno.1
        have hno_bv : P.blockNo bv = false := hno.2
        have hno_in : ∀ z, P.blockOf z = bu ∨ P.blockOf z = bv → P.blockNo (P.blockOf z) = false := by
          intro z hz; rcases hz with hz | hz <;> simp [hz, hno_bu, hno_bv]
        have hep_tau : ∀ z ∈ P.M.crosses, P.blockOf z = bu ∨ P.blockOf z = bv →
            ep' (P.M.tau z) = ep' z := by
          intro z hz hbz
          dsimp [ep']
          rw [h.blockOfTau z hz, h.ePlusTau z hz (hno_in z hbz)]
        have hep_sig : ∀ z ∈ P.M.crosses, P.blockOf z = bu ∨ P.blockOf z = bv →
            ep' (P.M.sigma z) = !(ep' z) := by
          intro z hz hbz
          dsimp [ep']
          rw [h.blockOfSigma z hz, h.ePlusSigma z hz (hno_in z hbz)]
          cases doFlip && (P.blockOf z == bv) <;> rfl
        have hep_atst : ep' (P.M.theta (P.M.sigma a)) = ep' a := by
          dsimp [ep', doFlip]
          have hbsa : P.blockOf (P.M.theta (P.M.sigma a)) = bv := by
            rw [P.M.theta_sigma_comm, h.blockOfSigma ta hta_in]
          have hba : P.blockOf a = bu := rfl
          rw [hbsa, hba]
          have hbu_ne : (bu == bv) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hbubv)
          simp only [hno_bu, hno_bv, beq_self_eq_true, Bool.true_and, hbu_ne, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Bool.and_true]
          have hsgn_def : sgn = if P.ePlus a then P.ePlus (P.M.theta (P.M.sigma a)) else P.ePlus (P.M.theta a) := rfl
          by_cases hs : sgn = true
          · simp only [hs, beq_iff_eq, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
            rw [hsgn_def] at hs
            by_cases hae : P.ePlus a = true
            · simp [hae] at hs; exact hs.trans hae.symm
            · have haef : P.ePlus a = false := Bool.eq_false_iff.mpr hae
              simp [haef] at hs
              rw [P.M.theta_sigma_comm, h.ePlusSigma _ hta_in hno_bv, hs, haef]; rfl
          · have hsf : sgn = false := Bool.eq_false_iff.mpr hs
            simp only [hsf, beq_self_eq_true, ↓reduceIte]
            rw [hsgn_def] at hsf
            by_cases hae : P.ePlus a = true
            · simp [hae] at hsf; rw [hsf, hae]; rfl
            · have haef : P.ePlus a = false := Bool.eq_false_iff.mpr hae
              simp [haef] at hsf
              rw [P.M.theta_sigma_comm, h.ePlusSigma _ hta_in hno_bv, hsf, haef]; rfl
        have hts_ep := ePlus_theta_sigma_eq h.mValid he ep' (fun z => P.blockOf z = bu ∨ P.blockOf z = bv)
          ha_in hta_in (Or.inl rfl) (Or.inr rfl)
          (fun z hz hq => by rw [h.blockOfSigma z hz]; exact hq) hep_sig hep_atst
        have hep_tsw : ∀ z ∈ P.M.crosses, P.blockOf z = bu ∨ P.blockOf z = bv →
            ep' (P.M.tauSwap e z) = ep' z := by
          intro z hz hbz
          unfold Premap.tauSwap
          by_cases hdiv : z / 4 = e
          · simp only [beq_iff_eq, hdiv, ↓reduceIte]
            have hz_e : z ∈ edgeCrosses e := (mem_edgeCrosses_iff e z).mpr hdiv
            have hts_e : theta0 (sigma0 z) ∈ edgeCrosses e := htsw_div z hz_e
            have hts_in : theta0 (sigma0 z) ∈ P.M.crosses := hS_sub _ hts_e
            rw [hep_tau _ hts_in (htsw_all _ hts_e), hts_ep z hz_e]
          · simp only [beq_iff_eq, hdiv, ↓reduceIte]
            exact hep_tau z hz hbz
        have h_in_bubv : ∀ b, blk' b = keep → b = bu ∨ b = bv := by
          intro b hb
          dsimp [blk', keep, drop] at hb
          by_cases hbd : b = max bu bv
          · by_cases hle : bu ≤ bv <;> simp [Nat.max_def, hle] at hbd <;> first | exact Or.inr hbd | exact Or.inl hbd
          · simp [beq_iff_eq, hbd] at hb
            by_cases hle : bu ≤ bv <;> simp [Nat.min_def, hle] at hb <;> first | exact Or.inl hb | exact Or.inr hb
        exact (iterFn_invariant_when (h.mValid.tauSwap_perm (e := e))
          (Q := fun z => blk' (P.blockOf z) = keep) (g := ep')
          (fun z hz hqz => ⟨by rw [h_blk_tsw z hz]; exact hqz, hep_tsw z hz (h_in_bubv _ hqz)⟩)
          x hxM hbx k).2
      · have hne_bu : P.blockOf x ≠ bu := fun heq => hbx (by rw [heq]; exact h_map_bu)
        have hne_bv : P.blockOf x ≠ bv := fun heq => hbx (by rw [heq]; exact h_map_bv)
        have hbx_eq : blk' (P.blockOf x) = P.blockOf x := by
          dsimp [blk', drop]; by_cases hle : bu ≤ bv <;> simp [Nat.max_def, hle, beq_iff_eq, hne_bu, hne_bv]
        have hne_keep : P.blockOf x ≠ keep := fun heq => hbx (hbx_eq.trans heq)
        rw [hbx_eq] at hno
        have hno' : P.blockNo (P.blockOf x) = false := by
          simp [beq_iff_eq, hne_keep] at hno; exact hno
        exact (iterFn_invariant_when (h.mValid.tauSwap_perm (e := e))
          (Q := fun z => P.blockOf z = P.blockOf x) (g := ep')
          (fun z hz hqz => by
            have hne_e : z / 4 ≠ e := fun hdiv => by
              have hze := (mem_edgeCrosses_iff e _).mpr hdiv
              rcases htsw_all _ hze with h1 | h1 <;> rw [hqz] at h1 <;> first | exact hne_bu h1 | exact hne_bv h1
            have htsw_z : P.M.tauSwap e z = P.M.tau z := by unfold Premap.tauSwap; simp [beq_iff_eq, hne_e]
            refine ⟨by rw [htsw_z, h.blockOfTau z hz]; exact hqz, ?_⟩
            rw [htsw_z]
            dsimp [ep']
            rw [h.blockOfTau z hz, hqz]
            simp [beq_iff_eq, hne_bv, h.ePlusTau z hz (hqz.symm ▸ hno')])
          x hxM rfl k).2
    · intro x hx hno
      have hxM := hsub x hx
      dsimp only at hno ⊢
      rw [hbu_def, hbv_def] at hno ⊢
      change (if blk' (P.blockOf x) == keep then P.blockNo bu || P.blockNo bv else P.blockNo (blk' (P.blockOf x))) = false at hno
      change ep' ((P.M.contract e).sigma x) = !(ep' x)
      rw [contract_sigma]
      dsimp [ep']
      rw [h.blockOfSigma x hxM]
      have hno_x : P.blockNo (P.blockOf x) = false := by
        by_cases hbx : blk' (P.blockOf x) = keep
        · simp [hbx] at hno
          have h_in_bubv : ∀ b, blk' b = keep → b = bu ∨ b = bv := by
            intro b hb
            dsimp [blk', keep, drop] at hb
            by_cases hbd : b = max bu bv
            · by_cases hle : bu ≤ bv <;> simp [Nat.max_def, hle] at hbd <;> first | exact Or.inr hbd | exact Or.inl hbd
            · simp [beq_iff_eq, hbd] at hb
              by_cases hle : bu ≤ bv <;> simp [Nat.min_def, hle] at hb <;> first | exact Or.inl hb | exact Or.inr hb
          rcases h_in_bubv _ hbx with h1 | h1 <;> first | exact h1 ▸ hno.1 | exact h1 ▸ hno.2
        · have hne_bu : P.blockOf x ≠ bu := fun heq => hbx (by rw [heq]; exact h_map_bu)
          have hne_bv : P.blockOf x ≠ bv := fun heq => hbx (by rw [heq]; exact h_map_bv)
          have hbx_eq : blk' (P.blockOf x) = P.blockOf x := by
            dsimp [blk', drop]; by_cases hle : bu ≤ bv <;> simp [Nat.max_def, hle, beq_iff_eq, hne_bu, hne_bv]
          have hne_keep : P.blockOf x ≠ keep := fun heq => hbx (hbx_eq.trans heq)
          simp [beq_iff_eq, hbx_eq, hne_keep] at hno
          exact hno
      rw [h.ePlusSigma x hxM hno_x]
      cases doFlip && (P.blockOf x == bv) <;> rfl

/-! ### List counting, block-wise cycle counts, and `OriPackagedVEquiv` -/

def countVal (b : Nat) (l : List Nat) : Nat :=
  (l.filter (· == b)).length

theorem countVal_append (b : Nat) (l₁ l₂ : List Nat) :
    countVal b (l₁ ++ l₂) = countVal b l₁ + countVal b l₂ := by
  simp [countVal, List.filter_append, List.length_append]

theorem countVal_perm {b : Nat} {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) :
    countVal b l₁ = countVal b l₂ := by
  unfold countVal
  exact (hp.filter (· == b)).length_eq

theorem perm_of_countVal_eq (l₁ l₂ : List Nat) (h : ∀ b, countVal b l₁ = countVal b l₂) :
    l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.refl []
    | cons y ys =>
      have := h y
      simp [countVal] at this
  | cons x xs ih =>
    have hx_mem : x ∈ l₂ := by
      have := h x
      simp only [countVal, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at this
      have hpos : 0 < (l₂.filter (· == x)).length := by omega
      rcases List.length_pos_iff_exists_mem.mp hpos with ⟨z, hz⟩
      rw [List.mem_filter, beq_iff_eq] at hz
      exact hz.2 ▸ hz.1
    have hperm2 : l₂.Perm (x :: l₂.erase x) := List.perm_cons_erase hx_mem
    have h_rec : ∀ b, countVal b xs = countVal b (l₂.erase x) := by
      intro b
      have hb := h b
      rw [countVal_perm hperm2] at hb
      simp only [countVal, List.filter_cons] at hb
      by_cases hxb : x == b
      · simp [hxb] at hb; unfold countVal; omega
      · simp [hxb] at hb; exact hb
    exact (List.Perm.cons x (ih (l₂.erase x) h_rec)).trans hperm2.symm

def cycleCountInBlock (b : Nat) (blockOf : Nat → Nat) (f : Nat → Nat) (xs : List Nat) : Nat :=
  (xs.filter (fun x => isMinInOrbit f xs x && (blockOf x == b))).length

def emptyBySkipBlock (b : Nat) (blockOf : Nat → Nat) (f : Nat → Nat) (xs : List Nat) : List Nat → Nat
  | [] => 0
  | s :: ss =>
    (if f s == s && blockOf s == b then 1 else 0) +
      emptyBySkipBlock b blockOf (skip1 f s) (xs.erase s) ss

theorem cycleCountInBlock_skip1_fixed {b : Nat} {blockOf : Nat → Nat} {xs : List Nat}
    {f fInv : Nat → Nat} (h : PermOn xs f fInv) {s : Nat} (hs : s ∈ xs) (hfix : f s = s) :
    cycleCountInBlock b blockOf f xs =
      (if blockOf s == b then 1 else 0) + cycleCountInBlock b blockOf f (xs.erase s) := by
  have hs_min : isMinInOrbit f xs s = true := by
    rw [h.isMinInOrbit_iff hs]
    intro y hy
    rcases hy with ⟨k, rfl⟩
    have hit : ∀ m, iterFn f m s = s := by
      intro m; induction m with | zero => rfl | succ m ih => rw [iterFn_succ, ih, hfix]
    rw [hit k]
    exact Nat.le_refl s
  have hperm_er := h.perm_erase_fixed hs hfix
  have hperm_f_er : PermOn (xs.erase s) f fInv := by
    have hf_er : ∀ z ∈ xs.erase s, f z ∈ xs.erase s := fun z hz => by
      have hz_xs := List.mem_of_mem_erase hz
      have hne : z ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hz)
      have hfz_ne : f z ≠ s := fun he => hne (PermOn.inj h hz_xs hs (he.trans hfix.symm))
      exact h.nodup.mem_erase_iff.mpr ⟨hfz_ne, h.mem_f z hz_xs⟩
    have hfinv_er : ∀ z ∈ xs.erase s, fInv z ∈ xs.erase s := fun z hz => by
      have hz_xs := List.mem_of_mem_erase hz
      have hne : z ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hz)
      have hfixInv : fInv s = s := (congrArg fInv hfix.symm).trans (h.left_inv s hs)
      have hfiz_ne : fInv z ≠ s := fun he => hne (PermOn.inj (PermOn.symm h) hz_xs hs (he.trans hfixInv.symm))
      exact h.nodup.mem_erase_iff.mpr ⟨hfiz_ne, h.mem_fInv z hz_xs⟩
    exact ⟨h.nodup.erase s, hf_er, hfinv_er,
      fun z hz => h.left_inv z (List.mem_of_mem_erase hz),
      fun z hz => h.right_inv z (List.mem_of_mem_erase hz)⟩
  have hf_min : ∀ x ∈ xs.erase s, isMinInOrbit f xs x = isMinInOrbit f (xs.erase s) x := by
    intro x hx
    have hx_xs := List.mem_of_mem_erase hx
    rw [Bool.eq_iff_iff, h.isMinInOrbit_iff hx_xs, hperm_f_er.isMinInOrbit_iff hx]
  have h_part : (xs.filter (fun x => isMinInOrbit f xs x && (blockOf x == b))).Perm
      ((if blockOf s == b then [s] else []) ++
        ((xs.erase s).filter (fun x => isMinInOrbit f xs x && (blockOf x == b)))) := by
    have hp := List.perm_cons_erase hs
    have hfp := hp.filter (fun x => isMinInOrbit f xs x && (blockOf x == b))
    simp only [List.filter_cons, hs_min, Bool.true_and] at hfp
    by_cases hb : blockOf s == b
    · simpa [hb] using hfp
    · simpa [hb] using hfp
  have h_filt : (xs.erase s).filter (fun x => isMinInOrbit f xs x && (blockOf x == b)) =
      (xs.erase s).filter (fun x => isMinInOrbit f (xs.erase s) x && (blockOf x == b)) := by
    apply List.filter_congr
    intro x hx; rw [hf_min x hx]
  unfold cycleCountInBlock
  rw [h_part.length_eq, List.length_append, h_filt]
  by_cases hb : blockOf s == b <;> simp [hb]

theorem cycleCountInBlock_skip1_ne {b : Nat} {blockOf : Nat → Nat} {xs : List Nat}
    {f fInv : Nat → Nat} (h : PermOn xs f fInv) {s : Nat} (hs : s ∈ xs) (hne : f s ≠ s)
    (hblk : ∀ z ∈ xs, blockOf (f z) = blockOf z) :
    cycleCountInBlock b blockOf f xs = cycleCountInBlock b blockOf (skip1 f s) (xs.erase s) := by
  let f' := skip1 f s
  let f'Inv := skip1 fInv s
  let xs' := xs.erase s
  have hperm_er := h.perm_erase_skip1 hs hne
  have hperm : xs.Perm (s :: xs') := List.perm_cons_erase hs
  have hlen_xs : (xs.filter (fun x => isMinInOrbit f xs x && (blockOf x == b))).length =
      ((s :: xs').filter (fun x => isMinInOrbit f xs x && (blockOf x == b))).length :=
    (hperm.filter _).length_eq
  unfold cycleCountInBlock
  rw [hlen_xs, List.filter_cons]
  have h_so_blk : ∀ x y, x ∈ xs → sameOrbit f x y → blockOf x = blockOf y := by
    intro x y hx ⟨k, hk⟩
    rw [← hk]
    exact (iterFn_invariant h blockOf hblk x hx k).symm
  by_cases hs_min : isMinInOrbit f xs s = true
  · have hsplit_L := filter_split_length xs' (fun x => isMinInOrbit f xs x && (blockOf x == b))
      (fun x => sameOrbitB f xs x s)
    have hsplit_R := filter_split_length xs' (fun x => isMinInOrbit f' xs' x && (blockOf x == b))
      (fun x => sameOrbitB f xs x s)
    have hL_same : (xs'.filter (fun x => (isMinInOrbit f xs x && (blockOf x == b)) && sameOrbitB f xs x s)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx
      simp only [Bool.and_eq_true]
      rintro ⟨⟨hxmin, _⟩, hxsame⟩
      have hx_xs := List.mem_of_mem_erase hx
      have hx_ne : x ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hx)
      have h_so : sameOrbit f s x := h.sameOrbit_symm hx_xs ((h.sameOrbitB_iff hx_xs).mp hxsame)
      have hs_le : s ≤ x := (h.isMinInOrbit_iff hs).mp hs_min x h_so
      have hx_le : x ≤ s := (h.isMinInOrbit_iff hx_xs).mp hxmin s ((h.sameOrbitB_iff hx_xs).mp hxsame)
      exact hx_ne (Nat.le_antisymm hx_le hs_le)
    have h_diff : xs'.filter (fun x => (isMinInOrbit f xs x && (blockOf x == b)) && !sameOrbitB f xs x s) =
                  xs'.filter (fun x => (isMinInOrbit f' xs' x && (blockOf x == b)) && !sameOrbitB f xs x s) := by
      apply List.filter_congr
      intro x hx
      have hx_xs := List.mem_of_mem_erase hx
      cases hq : sameOrbitB f xs x s
      · simp only [Bool.not_false, Bool.and_true]
        have hnot : ¬ sameOrbit f x s := fun ho => by
          have := (h.sameOrbitB_iff hx_xs).mpr ho
          rw [hq] at this; cases this
        have h_iff : isMinInOrbit f xs x = true ↔ isMinInOrbit f' xs' x = true := by
          rw [h.isMinInOrbit_iff hx_xs, hperm_er.isMinInOrbit_iff hx]
          constructor
          · intro hall y hy; exact hall y (skip1_sameOrbit_imp s x y hy)
          · intro hall y hy
            have hy_mem : y ∈ xs := by rcases hy with ⟨k, rfl⟩; exact h.iter_mem hx_xs k
            have hy_ne : y ≠ s := fun hys => hnot (hys ▸ hy)
            have hy_er : y ∈ xs' := List.mem_erase_of_ne hy_ne |>.mpr hy_mem
            exact hall y ((h.sameOrbit_skip1_of_ne hs hne hx hy_er).mpr hy)
        cases hL : isMinInOrbit f xs x <;> cases hR : isMinInOrbit f' xs' x <;> simp_all
      · simp
    let O := xs'.filter (fun x => sameOrbitB f xs x s)
    have hO_ne : O ≠ [] := by
      intro hnil
      have hfs_er : f s ∈ xs' := List.mem_erase_of_ne hne |>.mpr (h.mem_f s hs)
      have hfs_so : sameOrbitB f xs (f s) s = true :=
        (h.sameOrbitB_iff (h.mem_f s hs)).mpr (h.sameOrbit_symm hs ⟨1, rfl⟩)
      have hfs_O : f s ∈ O := List.mem_filter.mpr ⟨hfs_er, hfs_so⟩
      rw [hnil] at hfs_O; simp at hfs_O
    rcases exists_min_in_list O hO_ne with ⟨m, hm_O, hm_min⟩
    have hm_er : m ∈ xs' := (List.mem_filter.mp hm_O).1
    have hm_xs := List.mem_of_mem_erase hm_er
    have hm_soB : sameOrbitB f xs m s = true := (List.mem_filter.mp hm_O).2
    have hm_so : sameOrbit f m s := (h.sameOrbitB_iff hm_xs).mp hm_soB
    have hblk_m : blockOf m = blockOf s := h_so_blk m s hm_xs hm_so
    have hO_nodup : O.Nodup := (List.Nodup.erase s h.nodup).sublist (List.filter_sublist)
    have hR_same : (xs'.filter (fun x => (isMinInOrbit f' xs' x && (blockOf x == b)) && sameOrbitB f xs x s)).length =
        (if blockOf s == b then 1 else 0) := by
      by_cases hsb : blockOf s == b
      · simp only [hsb, ↓reduceIte]
        have hre : xs'.filter (fun x => (isMinInOrbit f' xs' x && (blockOf x == b)) && sameOrbitB f xs x s) =
            O.filter (fun x => x == m) := by
          rw [← List.filter_filter]
          apply List.filter_congr
          intro x hxO
          have hx_er : x ∈ xs' := (List.mem_filter.mp hxO).1
          have hx_xs := List.mem_of_mem_erase hx_er
          have hx_so : sameOrbit f x s := (h.sameOrbitB_iff hx_xs).mp (List.mem_filter.mp hxO).2
          have hbx_eq : blockOf x = blockOf s := h_so_blk x s hx_xs hx_so
          have hxm : sameOrbit f x m := sameOrbit_trans f hx_so (h.sameOrbit_symm hm_xs hm_so)
          have hxm' : sameOrbit f' x m := (h.sameOrbit_skip1_of_ne hs hne hx_er hm_er).mpr hxm
          have h_iff : isMinInOrbit f' xs' x = true ↔ x = m := by
            rw [hperm_er.isMinInOrbit_iff hx_er]
            constructor
            · intro hall; exact Nat.le_antisymm (hall m hxm') (hm_min x hxO)
            · intro heq y hy
              rw [heq] at hy ⊢
              have hy_er : y ∈ xs' := by rcases hy with ⟨k, rfl⟩; exact hperm_er.iter_mem hm_er k
              have hy_xs := List.mem_of_mem_erase hy_er
              have hym : sameOrbit f m y := skip1_sameOrbit_imp s m y hy
              have hys : sameOrbit f y s := sameOrbit_trans f (h.sameOrbit_symm hm_xs hym) hm_so
              exact hm_min y (List.mem_filter.mpr ⟨hy_er, (h.sameOrbitB_iff hy_xs).mpr hys⟩)
          have hbx_b : (blockOf x == b) = true := by rw [hbx_eq]; exact hsb
          cases hL : isMinInOrbit f' xs' x <;> by_cases hR : x = m <;> simp_all
        rw [hre, filter_eq_sing_of_mem_nodup O m hO_nodup hm_O]; simp
      · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        simp only [Bool.and_eq_true]
        rintro ⟨⟨_, hxb⟩, hxs⟩
        have hx_xs := List.mem_of_mem_erase hx
        have hx_so : sameOrbit f x s := (h.sameOrbitB_iff hx_xs).mp hxs
        have hbx_eq : blockOf x = blockOf s := h_so_blk x s hx_xs hx_so
        rw [hbx_eq] at hxb; exact absurd hxb hsb
    by_cases hsb : blockOf s == b
    · simp only [hs_min, hsb, Bool.and_self, ↓reduceIte, List.length_cons] at hR_same ⊢
      rw [hsplit_L, hsplit_R, hL_same, hR_same, h_diff]; omega
    · simp only [hs_min, hsb, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hR_same ⊢
      rw [hsplit_L, hsplit_R, hL_same, hR_same, h_diff]
  · have hfalse : isMinInOrbit f xs s = false := Bool.eq_false_iff.mpr hs_min
    simp only [hfalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hne_s : ∃ z, sameOrbit f s z ∧ z < s := by
      apply Classical.byContradiction
      intro hno
      apply hs_min
      rw [h.isMinInOrbit_iff hs]
      intro y hy
      apply Classical.byContradiction
      intro hlt
      exact hno ⟨y, hy, Nat.lt_of_not_le hlt⟩
    rcases hne_s with ⟨z, hsz, hzs_lt⟩
    have hz_ne : z ≠ s := Nat.ne_of_lt hzs_lt
    have hz_mem : z ∈ xs := by rcases hsz with ⟨k, rfl⟩; exact h.iter_mem hs k
    have hz_er : z ∈ xs' := List.mem_erase_of_ne hz_ne |>.mpr hz_mem
    have heq_filt : xs'.filter (fun x => isMinInOrbit f xs x && (blockOf x == b)) =
        xs'.filter (fun x => isMinInOrbit f' xs' x && (blockOf x == b)) := by
      apply List.filter_congr
      intro x hx
      have hx_xs := List.mem_of_mem_erase hx
      have h_iff : isMinInOrbit f xs x = true ↔ isMinInOrbit f' xs' x = true := by
        rw [h.isMinInOrbit_iff hx_xs, hperm_er.isMinInOrbit_iff hx]
        constructor
        · intro hall y hy; exact hall y (skip1_sameOrbit_imp s x y hy)
        · intro hall y hy
          have hy_mem : y ∈ xs := by rcases hy with ⟨k, rfl⟩; exact h.iter_mem hx_xs k
          by_cases hys : y = s
          · subst hys
            have hxz : sameOrbit f x z := sameOrbit_trans f hy hsz
            have hxz' : sameOrbit f' x z := (h.sameOrbit_skip1_of_ne hs hne hx hz_er).mpr hxz
            exact Nat.le_trans (hall z hxz') (Nat.le_of_lt hzs_lt)
          · have hy_er : y ∈ xs' := List.mem_erase_of_ne hys |>.mpr hy_mem
            exact hall y ((h.sameOrbit_skip1_of_ne hs hne hx hy_er).mpr hy)
      cases hL : isMinInOrbit f xs x <;> cases hR : isMinInOrbit f' xs' x <;> simp_all
    rw [heq_filt]

theorem skip1_preserves_block {xs : List Nat} {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {blockOf : Nat → Nat} (hblk : ∀ z ∈ xs, blockOf (f z) = blockOf z)
    {s : Nat} (hs : s ∈ xs) :
    ∀ z ∈ xs.erase s, blockOf (skip1 f s z) = blockOf z := by
  intro z hz
  unfold skip1
  by_cases hfz : f z = s
  · simp only [beq_iff_eq, hfz, ↓reduceIte]
    rw [hblk s hs, ← hfz, hblk z (List.mem_of_mem_erase hz)]
  · simp only [beq_iff_eq, hfz, ↓reduceIte]
    exact hblk z (List.mem_of_mem_erase hz)

theorem cycleCountInBlock_skipList_aux (b : Nat) (blockOf : Nat → Nat) (ss : List Nat) :
    ∀ (xs : List Nat) (f fInv : Nat → Nat),
      PermOn xs f fInv → (∀ s ∈ ss, s ∈ xs) → ss.Nodup →
      (∀ z ∈ xs, blockOf (f z) = blockOf z) →
      cycleCountInBlock b blockOf f xs =
        emptyBySkipBlock b blockOf f xs ss +
          cycleCountInBlock b blockOf (skipList f ss) (ss.foldl (fun l s => l.erase s) xs) := by
  induction ss with
  | nil =>
    intro xs f fInv _ _ _ _
    simp [emptyBySkipBlock, skipList]
  | cons s ss ih =>
    intro xs f fInv h hsub hnd hblk
    have hs : s ∈ xs := hsub s (by simp)
    have hnd_ss : ss.Nodup := (List.nodup_cons.mp hnd).2
    have hs_nin : s ∉ ss := (List.nodup_cons.mp hnd).1
    have hsub_er : ∀ z ∈ ss, z ∈ xs.erase s := fun z hz => by
      refine List.mem_erase_of_ne (fun he => by rw [he] at hz; exact hs_nin hz) |>.mpr (hsub z (by simp [hz]))
    simp only [emptyBySkipBlock, skipList, List.foldl_cons]
    by_cases hfix : f s = s
    · have hperm_er := h.perm_erase_fixed hs hfix
      have hperm_f_er : PermOn (xs.erase s) f fInv := by
        have hf_er : ∀ z ∈ xs.erase s, f z ∈ xs.erase s := fun z hz => by
          have hz_xs := List.mem_of_mem_erase hz
          have hne : z ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hz)
          have hfz_ne : f z ≠ s := fun he => hne (PermOn.inj h hz_xs hs (he.trans hfix.symm))
          exact h.nodup.mem_erase_iff.mpr ⟨hfz_ne, h.mem_f z hz_xs⟩
        have hfinv_er : ∀ z ∈ xs.erase s, fInv z ∈ xs.erase s := fun z hz => by
          have hz_xs := List.mem_of_mem_erase hz
          have hne : z ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hz)
          have hfixInv : fInv s = s := (congrArg fInv hfix.symm).trans (h.left_inv s hs)
          have hfiz_ne : fInv z ≠ s := fun he => hne (PermOn.inj (PermOn.symm h) hz_xs hs (he.trans hfixInv.symm))
          exact h.nodup.mem_erase_iff.mpr ⟨hfiz_ne, h.mem_fInv z hz_xs⟩
        exact ⟨h.nodup.erase s, hf_er, hfinv_er,
          fun z hz => h.left_inv z (List.mem_of_mem_erase hz),
          fun z hz => h.right_inv z (List.mem_of_mem_erase hz)⟩
      have h_step := cycleCountInBlock_skip1_fixed (b := b) (blockOf := blockOf) h hs hfix
      have h_ih := ih (xs.erase s) (skip1 f s) (skip1 fInv s) hperm_er hsub_er hnd_ss
        (skip1_preserves_block h hblk hs)
      have hf_congr : ∀ z ∈ xs.erase s, skip1 f s z = f z := fun z hz => by
        unfold skip1
        have hne : z ≠ s := fun he => h.nodup.not_mem_erase (he ▸ hz)
        have hfz_ne : f z ≠ s := fun he => hne (PermOn.inj h (List.mem_of_mem_erase hz) hs (he.trans hfix.symm))
        simp [beq_iff_eq, hfz_ne]
      have h_cc_eq : cycleCountInBlock b blockOf f (xs.erase s) =
          cycleCountInBlock b blockOf (skip1 f s) (xs.erase s) := by
        unfold cycleCountInBlock
        congr 1
        apply List.filter_congr
        intro x hx
        have h_iff : isMinInOrbit f (xs.erase s) x = true ↔ isMinInOrbit (skip1 f s) (xs.erase s) x = true := by
          rw [hperm_f_er.isMinInOrbit_iff hx, hperm_er.isMinInOrbit_iff hx]
          have hit : ∀ k, iterFn f k x = iterFn (skip1 f s) k x := by
            intro k; induction k with
            | zero => rfl
            | succ k ih2 =>
              rw [iterFn_succ, iterFn_succ, ← ih2]
              exact (hf_congr _ (hperm_f_er.iter_mem hx k)).symm
          constructor <;> intro hall y ⟨k, hk⟩
          · exact hall y ⟨k, (hit k).trans hk⟩
          · exact hall y ⟨k, (hit k).symm.trans hk⟩
        cases h1 : isMinInOrbit f (xs.erase s) x <;> cases h2 : isMinInOrbit (skip1 f s) (xs.erase s) x <;> simp_all
      simp [hfix, h_step, h_cc_eq, h_ih, Nat.add_assoc]
    · have hperm_er := h.perm_erase_skip1 hs hfix
      have h_step := cycleCountInBlock_skip1_ne (b := b) h hs hfix hblk
      have h_ih := ih (xs.erase s) (skip1 f s) (skip1 fInv s) hperm_er hsub_er hnd_ss
        (skip1_preserves_block h hblk hs)
      simp [beq_iff_eq, hfix, h_step, h_ih]

theorem cycleCountInBlock_congr {b : Nat} {blockOf₁ blockOf₂ : Nat → Nat} {xs : List Nat}
    {f₁ f₁Inv f₂ f₂Inv : Nat → Nat} (h₁ : PermOn xs f₁ f₁Inv) (h₂ : PermOn xs f₂ f₂Inv)
    (heq_f : ∀ x ∈ xs, f₁ x = f₂ x) (heq_b : ∀ x ∈ xs, blockOf₁ x = blockOf₂ x) :
    cycleCountInBlock b blockOf₁ f₁ xs = cycleCountInBlock b blockOf₂ f₂ xs := by
  unfold cycleCountInBlock
  congr 1
  apply List.filter_congr
  intro x hx
  have hit : ∀ k, iterFn f₁ k x = iterFn f₂ k x := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterFn_succ, iterFn_succ, ih, ← ih]
      exact heq_f _ (h₁.iter_mem hx k)
  have hmin : isMinInOrbit f₁ xs x = isMinInOrbit f₂ xs x := by
    rw [Bool.eq_iff_iff, h₁.isMinInOrbit_iff hx, h₂.isMinInOrbit_iff hx]
    constructor <;> intro hall y ⟨k, hk⟩
    · exact hall y ⟨k, (hit k).trans hk⟩
    · exact hall y ⟨k, (hit k).symm.trans hk⟩
  rw [hmin, heq_b x hx]

theorem cycleCountInBlock_perm {b : Nat} {blockOf : Nat → Nat} {xs ys : List Nat}
    {f fInv : Nat → Nat} (h : PermOn xs f fInv) (hp : xs.Perm ys) :
    cycleCountInBlock b blockOf f xs = cycleCountInBlock b blockOf f ys := by
  have hy : PermOn ys f fInv :=
    ⟨hp.nodup_iff.mp h.nodup,
      fun x hx => hp.mem_iff.mp (h.mem_f x (hp.mem_iff.mpr hx)),
      fun x hx => hp.mem_iff.mp (h.mem_fInv x (hp.mem_iff.mpr hx)),
      fun x hx => h.left_inv x (hp.mem_iff.mpr hx),
      fun x hx => h.right_inv x (hp.mem_iff.mpr hx)⟩
  have hfilt : (xs.filter (fun x => isMinInOrbit f xs x && (blockOf x == b))).Perm
      (xs.filter (fun x => isMinInOrbit f ys x && (blockOf x == b))) := by
    apply List.Perm.of_eq
    apply List.filter_congr
    intro x hx
    have hiff : isMinInOrbit f xs x = isMinInOrbit f ys x := by
      rw [Bool.eq_iff_iff, h.isMinInOrbit_iff hx, hy.isMinInOrbit_iff (hp.mem_iff.mp hx)]
    rw [hiff]
  have hp2 := hp.filter (fun x => isMinInOrbit f ys x && (blockOf x == b))
  unfold cycleCountInBlock
  exact (hfilt.trans hp2).length_eq

theorem emptyBySkipBlock_perm {b : Nat} {blockOf : Nat → Nat} {xs : List Nat}
    {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {S₁ S₂ : List Nat} (hnd : S₁.Nodup) (hsub : ∀ s ∈ S₁, s ∈ xs) (hp : S₁.Perm S₂)
    (hblk : ∀ z ∈ xs, blockOf (f z) = blockOf z) :
    emptyBySkipBlock b blockOf f xs S₁ = emptyBySkipBlock b blockOf f xs S₂ := by
  have hnd2 : S₂.Nodup := hp.nodup_iff.mp hnd
  have hsub2 : ∀ s ∈ S₂, s ∈ xs := fun s hs => hsub s (hp.mem_iff.mpr hs)
  have ha1 := cycleCountInBlock_skipList_aux b blockOf S₁ xs f fInv h hsub hnd hblk
  have ha2 := cycleCountInBlock_skipList_aux b blockOf S₂ xs f fInv h hsub2 hnd2 hblk
  have ha1' := cycleCount_skipList_aux S₁ xs f fInv h hsub hnd
  have ha2' := cycleCount_skipList_aux S₂ xs f fInv h hsub2 hnd2
  have hp_fold := perm_foldl_erase h.nodup hp
  have ha2_on_1 : PermOn (S₁.foldl (fun l s => l.erase s) xs) (skipList f S₂) (skipList fInv S₂) :=
    ⟨ha1'.1.nodup,
      fun x hx => hp_fold.mem_iff.mpr (ha2'.1.mem_f x (hp_fold.mem_iff.mp hx)),
      fun x hx => hp_fold.mem_iff.mpr (ha2'.1.mem_fInv x (hp_fold.mem_iff.mp hx)),
      fun x hx => ha2'.1.left_inv x (hp_fold.mem_iff.mp hx),
      fun x hx => ha2'.1.right_inv x (hp_fold.mem_iff.mp hx)⟩
  have hcc1 := cycleCountInBlock_congr (b := b) (blockOf₁ := blockOf) (blockOf₂ := blockOf)
    ha1'.1 ha2_on_1 (skipList_perm h hnd hsub hp) (fun _ _ => rfl)
  have hcc2 := cycleCountInBlock_perm (b := b) (blockOf := blockOf) ha2'.1 hp_fold.symm
  omega

theorem emptyBySkipBlock_perm_xs {b : Nat} {blockOf : Nat → Nat} {xs₁ xs₂ : List Nat}
    {f fInv : Nat → Nat} (h : PermOn xs₁ f fInv) (hp : xs₁.Perm xs₂)
    {S : List Nat} (hnd : S.Nodup) (hsub : ∀ s ∈ S, s ∈ xs₁)
    (hblk : ∀ z ∈ xs₁, blockOf (f z) = blockOf z) :
    emptyBySkipBlock b blockOf f xs₁ S = emptyBySkipBlock b blockOf f xs₂ S := by
  have h2 : PermOn xs₂ f fInv :=
    ⟨hp.nodup_iff.mp h.nodup,
      fun x hx => hp.mem_iff.mp (h.mem_f x (hp.mem_iff.mpr hx)),
      fun x hx => hp.mem_iff.mp (h.mem_fInv x (hp.mem_iff.mpr hx)),
      fun x hx => h.left_inv x (hp.mem_iff.mpr hx),
      fun x hx => h.right_inv x (hp.mem_iff.mpr hx)⟩
  have hsub2 : ∀ s ∈ S, s ∈ xs₂ := fun s hs => hp.mem_iff.mp (hsub s hs)
  have hblk2 : ∀ z ∈ xs₂, blockOf (f z) = blockOf z := fun z hz => hblk z (hp.mem_iff.mpr hz)
  have ha1 := cycleCountInBlock_skipList_aux b blockOf S xs₁ f fInv h hsub hnd hblk
  have ha2 := cycleCountInBlock_skipList_aux b blockOf S xs₂ f fInv h2 hsub2 hnd hblk2
  have ha1' := cycleCount_skipList_aux S xs₁ f fInv h hsub hnd
  have hcc1 := cycleCountInBlock_perm (b := b) (blockOf := blockOf) h hp
  have hcc2 := cycleCountInBlock_perm (b := b) (blockOf := blockOf) ha1'.1 (perm_foldl_erase_xs S h.nodup hp)
  omega

theorem emptyBySkipBlock_append {b : Nat} {blockOf : Nat → Nat} {xs : List Nat}
    {f fInv : Nat → Nat} (h : PermOn xs f fInv)
    {S₁ S₂ : List Nat} (hnd : (S₁ ++ S₂).Nodup) (hsub : ∀ s ∈ S₁ ++ S₂, s ∈ xs)
    (hblk : ∀ z ∈ xs, blockOf (f z) = blockOf z) :
    emptyBySkipBlock b blockOf f xs (S₁ ++ S₂) =
      emptyBySkipBlock b blockOf f xs S₁ +
        emptyBySkipBlock b blockOf (skipList f S₁) (S₁.foldl (fun l s => l.erase s) xs) S₂ := by
  have hnd1 := (List.nodup_append.mp hnd).1
  have hnd2 := (List.nodup_append.mp hnd).2.1
  have hdisj := (List.nodup_append.mp hnd).2.2
  have hsub1 : ∀ s ∈ S₁, s ∈ xs := fun s hs => hsub s (List.mem_append_left _ hs)
  have hsub2 : ∀ s ∈ S₂, s ∈ S₁.foldl (fun l s => l.erase s) xs := fun s hs =>
    (mem_foldl_erase S₁ xs s h.nodup).mpr ⟨hsub s (List.mem_append_right _ hs), fun hs1 => hdisj s hs1 s hs rfl⟩
  have hblk_sk : ∀ z ∈ S₁.foldl (fun l s => l.erase s) xs, blockOf (skipList f S₁ z) = blockOf z := by
    intro z hz
    have ha1' := cycleCount_skipList_aux S₁ xs f fInv h hsub1 hnd1
    rcases isFirstOut_skipList S₁ xs f fInv h hnd1 hsub1 z hz with ⟨k, _, hk_eq, _, _⟩
    rw [← hk_eq]
    have hz_xs := (mem_foldl_erase S₁ xs z h.nodup).mp hz |>.1
    exact iterFn_invariant h blockOf hblk z hz_xs k
  have ha12 := cycleCountInBlock_skipList_aux b blockOf (S₁ ++ S₂) xs f fInv h hsub hnd hblk
  have ha1 := cycleCountInBlock_skipList_aux b blockOf S₁ xs f fInv h hsub1 hnd1 hblk
  have ha1' := cycleCount_skipList_aux S₁ xs f fInv h hsub1 hnd1
  have ha12' := cycleCount_skipList_aux (S₁ ++ S₂) xs f fInv h hsub hnd
  have ha2 := cycleCountInBlock_skipList_aux b blockOf S₂ (S₁.foldl (fun l s => l.erase s) xs)
    (skipList f S₁) (skipList fInv S₁) ha1'.1 hsub2 hnd2 hblk_sk
  have ha2' := cycleCount_skipList_aux S₂ (S₁.foldl (fun l s => l.erase s) xs)
    (skipList f S₁) (skipList fInv S₁) ha1'.1 hsub2 hnd2
  have hcc_eq : cycleCountInBlock b blockOf (skipList f (S₁ ++ S₂)) ((S₁ ++ S₂).foldl (fun l s => l.erase s) xs) =
      cycleCountInBlock b blockOf (skipList (skipList f S₁) S₂)
        (S₂.foldl (fun l s => l.erase s) (S₁.foldl (fun l s => l.erase s) xs)) := by
    rw [List.foldl_append] at ha12' ⊢
    exact cycleCountInBlock_congr ha12'.1 ha2'.1
      (fun x _ => skipList_append f S₁ S₂ x) (fun _ _ => rfl)
  omega

theorem emptyBySkipBlock_eq_of_all {b : Nat} {blockOf : Nat → Nat} {f : Nat → Nat} :
    ∀ (S xs : List Nat), (∀ s ∈ S, blockOf s = b) →
      emptyBySkipBlock b blockOf f xs S = emptyBySkip f xs S
  | [], _, _ => rfl
  | s :: ss, xs, hall => by
    simp only [emptyBySkipBlock, emptyBySkip, hall s (by simp), beq_self_eq_true, Bool.and_true]
    rw [emptyBySkipBlock_eq_of_all ss (xs.erase s) (fun z hz => hall z (by simp [hz]))]

theorem emptyBySkipBlock_eq_zero_of_none {b : Nat} {blockOf : Nat → Nat} {f : Nat → Nat} :
    ∀ (S xs : List Nat), (∀ s ∈ S, blockOf s ≠ b) →
      emptyBySkipBlock b blockOf f xs S = 0
  | [], _, _ => rfl
  | s :: ss, xs, hnone => by
    have hb : (blockOf s == b) = false :=
      Bool.eq_false_iff.mpr (fun heq => hnone s (by simp) (beq_iff_eq.mp heq))
    simp only [emptyBySkipBlock, hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact emptyBySkipBlock_eq_zero_of_none ss (xs.erase s) (fun z hz => hnone z (by simp [hz]))

theorem emptyBySkipBlock_edgeCrosses_eq_two_mul {M : Premap} (h : M.Valid)
    (blockOf : Nat → Nat) (hblk_tau : ∀ z ∈ M.crosses, blockOf (M.tau z) = blockOf z)
    (hblk_sig : ∀ z ∈ M.crosses, blockOf (M.sigma z) = blockOf z)
    {e : Nat} (he : e ∈ M.edges) (b : Nat) :
    emptyBySkipBlock b blockOf M.tau M.crosses (edgeCrosses e) =
      2 * countVal b (newIsoBlocksDelete M blockOf e) := by
  let a := 4 * e
  let ta := M.theta a
  let sa := M.sigma a
  let tsa := M.theta sa
  have ha_in : a ∈ M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa [a] using he
  have hta_in : ta ∈ M.crosses := Premap.Valid.crosses_mem_theta ha_in
  have hsa_in : sa ∈ M.crosses := Premap.Valid.crosses_mem_sigma ha_in
  have htsa_in : tsa ∈ M.crosses := Premap.Valid.crosses_mem_theta hsa_in
  have hS_sub : ∀ s ∈ edgeCrosses e, s ∈ M.crosses := fun s hs => by
    unfold Premap.crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff e s).mp hs ▸ he
  have h_blk_sa : blockOf sa = blockOf a := hblk_sig a ha_in
  have h_blk_tsa : blockOf tsa = blockOf ta := by
    change blockOf (M.theta (M.sigma a)) = blockOf (M.theta a)
    rw [M.theta_sigma_comm]; exact hblk_sig ta hta_in
  have hp := emptyBySkipBlock_perm (b := b) (blockOf := blockOf) h.tau_perm
    (edgeCrosses_nodup e) hS_sub (edgeCrosses_perm_atst M e) hblk_tau
  by_cases hba : blockOf a = b <;> by_cases hbta : blockOf ta = b
  · have hall : ∀ s ∈ edgeCrosses e, blockOf s = b := by
      intro s hs
      have hs' := (edgeCrosses_perm_atst M e).mem_iff.mp hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl
      · exact hba
      · exact hbta
      · exact h_blk_sa.trans hba
      · exact h_blk_tsa.trans hbta
    rw [emptyBySkipBlock_eq_of_all _ _ hall, emptyBySkip_edgeCrosses_eq_two_mul h blockOf he]
    have hall_iso : ∀ x ∈ newIsoBlocksDelete M blockOf e, x = b := by
      intro x hx
      unfold newIsoBlocksDelete at hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx <;> split at hx <;> simp at hx <;> rw [hx] <;> first | exact hba | exact hbta
    have hfilt : (newIsoBlocksDelete M blockOf e).filter (· == b) = newIsoBlocksDelete M blockOf e := by
      rw [List.filter_eq_self]
      intro x hx; simp [hall_iso x hx]
    unfold countVal; rw [hfilt]
  · have hbubv : blockOf a ≠ blockOf ta := fun heq => hbta (heq.symm.trans hba)
    have h_ne_at : M.tau a ≠ ta := fun heq => hbubv (by rw [← hblk_tau a ha_in, heq])
    have h_ne_ats : M.tau a ≠ tsa := fun heq => hbubv (by rw [← hblk_tau a ha_in, heq, h_blk_tsa])
    have h_ne_sa_a : M.tau sa ≠ a := fun heq => h.tau_disjoint_sigma sa hsa_in ⟨1, by
      change M.tau sa = M.sigma sa; simpa [sa, M.sigma_invol] using heq⟩
    have h_ne_tsa_a : M.tau tsa ≠ a := fun heq => hbubv (by rw [← heq, hblk_tau tsa htsa_in, h_blk_tsa])
    have h_ne_ta_sa : M.tau ta ≠ sa := fun heq => hbubv (by rw [← hblk_tau ta hta_in, heq, h_blk_sa])
    have h_ne_sa_ta : M.tau sa ≠ ta := fun heq => hbubv (by rw [← h_blk_sa, ← hblk_tau sa hsa_in, heq])
    have h_sa_sa : M.tau sa = sa ↔ M.tau a = a := by
      have h1 := h.tau_sigma a ha_in
      have h2 := h.tau_sigma sa hsa_in
      rw [show M.sigma sa = a from M.sigma_invol a] at h2
      constructor
      · intro hss
        have hinv := h.tau_perm.left_inv sa hsa_in
        rw [hss] at hinv
        rw [hinv] at h2
        rw [h2]
        exact M.sigma_invol a
      · intro haa
        have hinv := h.tau_perm.left_inv a ha_in
        rw [haa] at hinv
        rw [hinv] at h1
        exact h1
    rw [hp]
    dsimp only [emptyBySkipBlock, newIsoBlocksDelete, countVal]
    change (if M.tau a == a && blockOf a == b then 1 else 0) +
        ((if skip1 M.tau a ta == ta && blockOf ta == b then 1 else 0) +
          ((if skip1 (skip1 M.tau a) ta sa == sa && blockOf sa == b then 1 else 0) +
            ((if skip1 (skip1 (skip1 M.tau a) ta) sa tsa == tsa && blockOf tsa == b then 1 else 0) + 0))) =
      2 * (List.filter (· == b) ((if M.tau a == a then [blockOf a] else []) ++
        (if M.tau ta == ta then [blockOf ta] else []) ++
        (if (M.tau a == ta && M.tau ta == a) || (M.tau a == tsa && M.tau tsa == a)
          then [blockOf a] else []))).length
    have hne_a_ta : a ≠ ta := (M.theta_ne a).symm
    have hne_a_sa : a ≠ sa := (M.sigma_ne a).symm
    have hne_ta_sa : ta ≠ sa := fun heq => hbubv (by rw [heq, h_blk_sa])
    have hne_a_tsa : a ≠ tsa := fun heq => hbubv (by rw [heq, h_blk_tsa])
    have hbta_b : (blockOf ta == b) = false :=
      Bool.eq_false_iff.mpr (fun heq => hbta (beq_iff_eq.mp heq))
    have hba_b : (blockOf a == b) = true := beq_iff_eq.mpr hba
    by_cases ca : M.tau a = a
    · have csa := h_sa_sa.mpr ca
      have h_f2 : skip1 (skip1 M.tau a) ta sa = sa := by
        unfold skip1
        simp only [beq_iff_eq, csa, hne_a_sa.symm, hne_ta_sa.symm, ↓reduceIte]
      by_cases ct : M.tau ta = ta <;>
        simp [ca, ct, h_f2, hba_b, hbta_b, h_blk_sa, h_blk_tsa, hne_a_ta, hne_a_tsa]
    · have csa : M.tau sa ≠ sa := fun heq => ca (h_sa_sa.mp heq)
      have h_f2 : skip1 (skip1 M.tau a) ta sa ≠ sa := by
        unfold skip1
        simp only [beq_iff_eq, h_ne_sa_a, h_ne_sa_ta, ↓reduceIte]
        exact csa
      by_cases ct : M.tau ta = ta <;>
        simp [ca, ct, h_f2, hba_b, hbta_b, h_blk_sa, h_blk_tsa, h_ne_at, h_ne_ats]
  · have hbubv : blockOf a ≠ blockOf ta := fun heq => hba (heq.trans hbta)
    have h_ne_at : M.tau a ≠ ta := fun heq => hbubv (by rw [← hblk_tau a ha_in, heq])
    have h_ne_ats : M.tau a ≠ tsa := fun heq => hbubv (by rw [← hblk_tau a ha_in, heq, h_blk_tsa])
    have h_ne_ta_a : M.tau ta ≠ a := fun heq => hbubv (by rw [← hblk_tau ta hta_in, heq])
    have h_ne_tsa_a : M.tau tsa ≠ a := fun heq => hbubv (by rw [← heq, hblk_tau tsa htsa_in, h_blk_tsa])
    have h_ne_ta_sa : M.tau ta ≠ sa := fun heq => hbubv (by rw [← hblk_tau ta hta_in, heq, h_blk_sa])
    have h_ne_tsa_sa : M.tau tsa ≠ sa := fun heq => hbubv (by rw [← h_blk_sa, ← heq, hblk_tau tsa htsa_in, h_blk_tsa])
    have h_ne_tsa_ta : M.tau tsa ≠ ta := fun heq => h.tau_disjoint_sigma tsa htsa_in ⟨1, by
      change M.tau tsa = M.sigma tsa; have hsig : M.sigma tsa = ta := by
        simp [tsa, sa, ta, M.theta_sigma_comm, M.sigma_invol]
      simpa [hsig] using heq⟩
    have h_tsa_tsa : M.tau tsa = tsa ↔ M.tau ta = ta := by
      have hsig_ta : M.sigma ta = tsa := by simp [ta, tsa, sa, M.theta_sigma_comm]
      have h1 := h.tau_sigma ta hta_in
      have h2 := h.tau_sigma tsa htsa_in
      rw [hsig_ta] at h1
      have hsig_tsa : M.sigma tsa = ta := by simp [tsa, sa, ta, M.theta_sigma_comm, M.sigma_invol]
      rw [hsig_tsa] at h2
      constructor
      · intro hss
        have hinv := h.tau_perm.left_inv tsa htsa_in
        rw [hss] at hinv; rw [hinv] at h2; rw [h2]; exact hsig_tsa
      · intro htt
        have hinv := h.tau_perm.left_inv ta hta_in
        rw [htt] at hinv; rw [hinv] at h1; rw [h1, hsig_ta]
    rw [hp]
    dsimp only [emptyBySkipBlock, newIsoBlocksDelete, countVal]
    change (if M.tau a == a && blockOf a == b then 1 else 0) +
        ((if skip1 M.tau a ta == ta && blockOf ta == b then 1 else 0) +
          ((if skip1 (skip1 M.tau a) ta sa == sa && blockOf sa == b then 1 else 0) +
            ((if skip1 (skip1 (skip1 M.tau a) ta) sa tsa == tsa && blockOf tsa == b then 1 else 0) + 0))) =
      2 * (List.filter (· == b) ((if M.tau a == a then [blockOf a] else []) ++
        (if M.tau ta == ta then [blockOf ta] else []) ++
        (if (M.tau a == ta && M.tau ta == a) || (M.tau a == tsa && M.tau tsa == a)
          then [blockOf a] else []))).length
    have hba_b : (blockOf a == b) = false :=
      Bool.eq_false_iff.mpr (fun heq => hba (beq_iff_eq.mp heq))
    have hbta_b : (blockOf ta == b) = true := beq_iff_eq.mpr hbta
    have hne_ta_a : ta ≠ a := M.theta_ne a
    have hne_tsa_a : tsa ≠ a := fun heq => hbubv (by rw [← heq, h_blk_tsa])
    have hne_tsa_ta : tsa ≠ ta := fun heq => by
      have : M.sigma (M.theta a) = M.theta a := by
        simpa [tsa, sa, ta, M.theta_sigma_comm] using heq
      exact M.sigma_ne (M.theta a) this
    have hne_tsa_sa : tsa ≠ sa := fun heq => hbubv (by rw [← h_blk_sa, ← heq, h_blk_tsa])
    by_cases ct : M.tau ta = ta
    · have ctsa := h_tsa_tsa.mpr ct
      have h_f1 : skip1 M.tau a ta = ta := by
        unfold skip1; simp only [beq_iff_eq, ct, hne_ta_a, ↓reduceIte]
      have h_f3 : skip1 (skip1 (skip1 M.tau a) ta) sa tsa = tsa := by
        unfold skip1; simp only [beq_iff_eq, ctsa, hne_tsa_a, hne_tsa_ta, hne_tsa_sa, ↓reduceIte]
      by_cases ca : M.tau a = a <;>
        simp [ca, ct, h_f1, h_f3, hba_b, hbta_b, h_blk_sa, h_blk_tsa, h_ne_at, h_ne_ats, hne_ta_a.symm, hne_tsa_a.symm]
    · have ctsa : M.tau tsa ≠ tsa := fun heq => ct (h_tsa_tsa.mp heq)
      have h_f1 : skip1 M.tau a ta ≠ ta := by
        unfold skip1; simp only [beq_iff_eq, h_ne_ta_a, ↓reduceIte]; exact ct
      have h_f3 : skip1 (skip1 (skip1 M.tau a) ta) sa tsa ≠ tsa := by
        unfold skip1; simp only [beq_iff_eq, h_ne_tsa_a, h_ne_tsa_ta, h_ne_tsa_sa, ↓reduceIte]; exact ctsa
      by_cases ca : M.tau a = a <;>
        simp [ca, ct, h_f1, h_f3, hba_b, hbta_b, h_blk_sa, h_blk_tsa, h_ne_at, h_ne_ats, hne_ta_a.symm, hne_tsa_a.symm]
  · have hnone : ∀ s ∈ edgeCrosses e, blockOf s ≠ b := by
      intro s hs
      have hs' := (edgeCrosses_perm_atst M e).mem_iff.mp hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl
      · exact hba
      · exact hbta
      · rw [h_blk_sa]; exact hba
      · rw [h_blk_tsa]; exact hbta
    rw [emptyBySkipBlock_eq_zero_of_none _ _ hnone]
    have hnone_iso : ∀ x ∈ newIsoBlocksDelete M blockOf e, x ≠ b := by
      intro x hx
      unfold newIsoBlocksDelete at hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx <;> split at hx <;> simp at hx <;> rw [hx] <;> first | exact hba | exact hbta
    have hfilt : (newIsoBlocksDelete M blockOf e).filter (· == b) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; simp [hnone_iso x hx]
    unfold countVal; rw [hfilt]; rfl

structure OriPackagedVEquiv (P₁ P₂ : OriPackagedV) : Prop where
  mEquiv : PremapEquiv P₁.M P₂.M
  blockIds_perm : P₁.blockIds.Perm P₂.blockIds
  blockOf_eq : ∀ x ∈ P₁.M.crosses, P₁.blockOf x = P₂.blockOf x
  isoBlocks_perm : P₁.isoBlocks.Perm P₂.isoBlocks
  blockW_eq : ∀ b ∈ P₁.blockIds, P₁.blockW b = P₂.blockW b
  blockNo_eq : ∀ b ∈ P₁.blockIds, P₁.blockNo b = P₂.blockNo b
  ePlus_eq : ∀ x ∈ P₁.M.crosses, P₁.blockNo (P₁.blockOf x) = false → P₁.ePlus x = P₂.ePlus x

theorem OriPackagedVEquiv.refl (P : OriPackagedV) : OriPackagedVEquiv P P :=
  ⟨PremapEquiv.refl _, List.Perm.refl _, fun _ _ => rfl, List.Perm.refl _,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem OriPackagedVEquiv.symm {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (heq : OriPackagedVEquiv P₁ P₂) :
    OriPackagedVEquiv P₂ P₁ :=
  ⟨heq.mEquiv.symm, heq.blockIds_perm.symm,
    fun x hx => (heq.blockOf_eq x (heq.mEquiv.crosses_perm.mem_iff.mpr hx)).symm,
    heq.isoBlocks_perm.symm,
    fun b hb => (heq.blockW_eq b (heq.blockIds_perm.mem_iff.mpr hb)).symm,
    fun b hb => (heq.blockNo_eq b (heq.blockIds_perm.mem_iff.mpr hb)).symm,
    fun x hx hno => by
      have hx1 := heq.mEquiv.crosses_perm.mem_iff.mpr hx
      have hbo := heq.blockOf_eq x hx1
      have hno1 : P₁.blockNo (P₁.blockOf x) = false := by
        rw [heq.blockNo_eq _ (h₁.blockOfMem x hx1), hbo]; exact hno
      exact (heq.ePlus_eq x hx1 hno1).symm⟩

theorem OriPackagedVEquiv.trans {P₁ P₂ P₃ : OriPackagedV} (h₁ : P₁.Valid)
    (h12 : OriPackagedVEquiv P₁ P₂) (h23 : OriPackagedVEquiv P₂ P₃) :
    OriPackagedVEquiv P₁ P₃ :=
  ⟨h12.mEquiv.trans h23.mEquiv, h12.blockIds_perm.trans h23.blockIds_perm,
    fun x hx => (h12.blockOf_eq x hx).trans (h23.blockOf_eq x (h12.mEquiv.crosses_perm.mem_iff.mp hx)),
    h12.isoBlocks_perm.trans h23.isoBlocks_perm,
    fun b hb => (h12.blockW_eq b hb).trans (h23.blockW_eq b (h12.blockIds_perm.mem_iff.mp hb)),
    fun b hb => (h12.blockNo_eq b hb).trans (h23.blockNo_eq b (h12.blockIds_perm.mem_iff.mp hb)),
    fun x hx hno => by
      have hx2 := h12.mEquiv.crosses_perm.mem_iff.mp hx
      have hno2 : P₂.blockNo (P₂.blockOf x) = false := by
        rw [← h12.blockOf_eq x hx, ← h12.blockNo_eq _ (h₁.blockOfMem x hx)]; exact hno
      exact (h12.ePlus_eq x hx hno).trans (h23.ePlus_eq x hx2 hno2)⟩

theorem OriPackagedVEquiv.delete {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedVEquiv P₁ P₂) {e : Nat} (he : e ∈ P₁.M.edges) :
    OriPackagedVEquiv (P₁.delete e) (P₂.delete e) := by
  have he2 : e ∈ P₂.M.edges := heq.mEquiv.edges_perm.mem_iff.mp he
  have hM_del : PremapEquiv (P₁.M.delete e) (P₂.M.delete e) := by
    let Se := edgeCrosses e
    have hS1 : ∀ s ∈ Se, s ∈ P₁.M.crosses := fun s hs => by
      unfold Premap.crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff e s).mp hs ▸ he
    have hS2 : ∀ s ∈ Se, s ∈ P₂.M.crosses := fun s hs => heq.mEquiv.crosses_perm.mem_iff.mp (hS1 s hs)
    have hcross_p : (P₁.M.delete e).crosses.Perm (P₂.M.delete e).crosses :=
      activeCrosses_perm_of_perm (heq.mEquiv.edges_perm.erase e)
    have h_perm_e1 : (P₁.M.delete e).crosses.Perm (Se.foldl (fun l s => l.erase s) P₁.M.crosses) :=
      perm_activeCrosses_erase P₁.M.edges h₁.mValid.edges_nodup he
    have h_perm_e2 : (P₂.M.delete e).crosses.Perm (Se.foldl (fun l s => l.erase s) P₂.M.crosses) :=
      perm_activeCrosses_erase P₂.M.edges h₂.mValid.edges_nodup he2
    have hit_tau : ∀ x ∈ (P₁.M.delete e).crosses, (P₁.M.delete e).tau x = (P₂.M.delete e).tau x := by
      intro x hx
      have hx1 : x ∈ Se.foldl (fun l s => l.erase s) P₁.M.crosses := h_perm_e1.mem_iff.mp hx
      have hx2 : x ∈ Se.foldl (fun l s => l.erase s) P₂.M.crosses :=
        h_perm_e2.mem_iff.mp (hcross_p.mem_iff.mp hx)
      have hfo1 := isFirstOut_skipList Se P₁.M.crosses P₁.M.tau P₁.M.tauInv h₁.mValid.tau_perm
        (edgeCrosses_nodup e) hS1 x hx1
      have hfo2 := isFirstOut_skipList Se P₂.M.crosses P₂.M.tau P₂.M.tauInv h₂.mValid.tau_perm
        (edgeCrosses_nodup e) hS2 x hx2
      have hx_M1 : x ∈ P₁.M.crosses := (mem_foldl_erase Se P₁.M.crosses x h₁.mValid.tau_perm.nodup).mp hx1 |>.1
      have hfo1' := isFirstOut_congr (heq.mEquiv.tau_eq x hx_M1) (fun s hs => heq.mEquiv.tau_eq s (hS1 s hs)) hfo1
      exact isFirstOut_unique hfo1' hfo2
    have hit_inv := PermOn.inv_eq_of_eq (h₁.mValid.delete he).tau_perm (h₂.mValid.delete he2).tau_perm
      hcross_p hit_tau
    have hemp : (P₁.M.delete e).emptyV = (P₂.M.delete e).emptyV := by
      simp only [delete_emptyV]
      have ha1 := (cycleCount_skipList_aux Se P₁.M.crosses P₁.M.tau P₁.M.tauInv h₁.mValid.tau_perm hS1 (edgeCrosses_nodup e)).2
      have ha2 := (cycleCount_skipList_aux Se P₂.M.crosses P₂.M.tau P₂.M.tauInv h₂.mValid.tau_perm hS2 (edgeCrosses_nodup e)).2
      have hcc_M : cycleCount P₁.M.tau P₁.M.crosses = cycleCount P₂.M.tau P₂.M.crosses :=
        (cycleCount_congr h₁.mValid.tau_perm heq.mEquiv.tau_eq).trans
          (cycleCount_perm h₂.mValid.tau_perm heq.mEquiv.crosses_perm.symm).symm
      have hcc_del1 := cycleCount_perm (h₁.mValid.delete he).tau_perm h_perm_e1
      have hcc_del2 := cycleCount_perm (h₂.mValid.delete he2).tau_perm h_perm_e2
      have hcc_del_eq : cycleCount (P₁.M.delete e).tau (P₁.M.delete e).crosses =
          cycleCount (P₂.M.delete e).tau (P₂.M.delete e).crosses :=
        (cycleCount_congr (h₁.mValid.delete he).tau_perm hit_tau).trans
          (cycleCount_perm (h₂.mValid.delete he2).tau_perm hcross_p.symm).symm
      have hev1 := h₁.mValid.emptyBySkip_tau_even he
      have hev2 := h₂.mValid.emptyBySkip_tau_even he2
      have hev_eq := heq.mEquiv.empty_eq
      dsimp only [Se] at *
      simp only [delete_tau] at hcc_del1 hcc_del2 hcc_del_eq
      omega
    exact ⟨heq.mEquiv.edges_perm.erase e, heq.mEquiv.ori_eq, hemp, hit_tau, hit_inv⟩
  refine ⟨hM_del, heq.blockIds_perm, fun x hx => ?_, ?_, heq.blockW_eq, heq.blockNo_eq, fun x hx hno => ?_⟩
  · have hx1 : x ∈ P₁.M.crosses := by
      unfold Premap.crosses at hx ⊢; rw [delete_M, delete_edges, mem_activeCrosses_iff] at hx
      rw [mem_activeCrosses_iff]; exact List.mem_of_mem_erase hx
    exact heq.blockOf_eq x hx1
  · apply perm_of_countVal_eq
    intro b
    simp only [delete_isoBlocks, countVal_append]
    have hc0 := countVal_perm (b := b) heq.isoBlocks_perm
    have hb1 := emptyBySkipBlock_edgeCrosses_eq_two_mul h₁.mValid P₁.blockOf h₁.blockOfTau h₁.blockOfSigma he b
    have hb2 := emptyBySkipBlock_edgeCrosses_eq_two_mul h₂.mValid P₂.blockOf h₂.blockOfTau h₂.blockOfSigma he2 b
    -- Compare emptyBySkipBlock b P₁.blockOf P₁.M.tau P₁.M.crosses (edgeCrosses e) and P₂!
    have h_eb_eq : emptyBySkipBlock b P₁.blockOf P₁.M.tau P₁.M.crosses (edgeCrosses e) =
        emptyBySkipBlock b P₂.blockOf P₂.M.tau P₂.M.crosses (edgeCrosses e) := by
      let Se := edgeCrosses e
      have hS1 : ∀ s ∈ Se, s ∈ P₁.M.crosses := fun s hs => by
        unfold Premap.crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff e s).mp hs ▸ he
      have hS2 : ∀ s ∈ Se, s ∈ P₂.M.crosses := fun s hs => heq.mEquiv.crosses_perm.mem_iff.mp (hS1 s hs)
      have ha1 := cycleCountInBlock_skipList_aux b P₁.blockOf Se P₁.M.crosses P₁.M.tau P₁.M.tauInv
        h₁.mValid.tau_perm hS1 (edgeCrosses_nodup e) h₁.blockOfTau
      have ha2 := cycleCountInBlock_skipList_aux b P₂.blockOf Se P₂.M.crosses P₂.M.tau P₂.M.tauInv
        h₂.mValid.tau_perm hS2 (edgeCrosses_nodup e) h₂.blockOfTau
      have hP2_on_1 : PermOn P₁.M.crosses P₂.M.tau P₂.M.tauInv :=
        ⟨h₁.mValid.tau_perm.nodup,
          fun x hx => heq.mEquiv.crosses_perm.mem_iff.mpr (h₂.mValid.tau_perm.mem_f x (heq.mEquiv.crosses_perm.mem_iff.mp hx)),
          fun x hx => heq.mEquiv.crosses_perm.mem_iff.mpr (h₂.mValid.tau_perm.mem_fInv x (heq.mEquiv.crosses_perm.mem_iff.mp hx)),
          fun x hx => h₂.mValid.tau_perm.left_inv x (heq.mEquiv.crosses_perm.mem_iff.mp hx),
          fun x hx => h₂.mValid.tau_perm.right_inv x (heq.mEquiv.crosses_perm.mem_iff.mp hx)⟩
      have hcc_M : cycleCountInBlock b P₁.blockOf P₁.M.tau P₁.M.crosses =
          cycleCountInBlock b P₂.blockOf P₂.M.tau P₂.M.crosses :=
        (cycleCountInBlock_congr h₁.mValid.tau_perm hP2_on_1 heq.mEquiv.tau_eq heq.blockOf_eq).trans
          (cycleCountInBlock_perm h₂.mValid.tau_perm heq.mEquiv.crosses_perm.symm).symm
      have ha1' := cycleCount_skipList_aux Se P₁.M.crosses P₁.M.tau P₁.M.tauInv h₁.mValid.tau_perm hS1 (edgeCrosses_nodup e)
      have ha2' := cycleCount_skipList_aux Se P₂.M.crosses P₂.M.tau P₂.M.tauInv h₂.mValid.tau_perm hS2 (edgeCrosses_nodup e)
      have h_perm_e1 : (P₁.M.delete e).crosses.Perm (Se.foldl (fun l s => l.erase s) P₁.M.crosses) :=
        perm_activeCrosses_erase P₁.M.edges h₁.mValid.edges_nodup he
      have h_perm_e2 : (P₂.M.delete e).crosses.Perm (Se.foldl (fun l s => l.erase s) P₂.M.crosses) :=
        perm_activeCrosses_erase P₂.M.edges h₂.mValid.edges_nodup he2
      have h_cc_del1 := cycleCountInBlock_perm (b := b) (blockOf := P₁.blockOf) (h₁.mValid.delete he).tau_perm h_perm_e1
      have h_cc_del2 := cycleCountInBlock_perm (b := b) (blockOf := P₂.blockOf) (h₂.mValid.delete he2).tau_perm h_perm_e2
      have hP2d_on_1 : PermOn (P₁.M.delete e).crosses (P₂.M.delete e).tau (P₂.M.delete e).tauInv :=
        ⟨(h₁.mValid.delete he).tau_perm.nodup,
          fun x hx => hM_del.crosses_perm.mem_iff.mpr ((h₂.mValid.delete he2).tau_perm.mem_f x (hM_del.crosses_perm.mem_iff.mp hx)),
          fun x hx => hM_del.crosses_perm.mem_iff.mpr ((h₂.mValid.delete he2).tau_perm.mem_fInv x (hM_del.crosses_perm.mem_iff.mp hx)),
          fun x hx => (h₂.mValid.delete he2).tau_perm.left_inv x (hM_del.crosses_perm.mem_iff.mp hx),
          fun x hx => (h₂.mValid.delete he2).tau_perm.right_inv x (hM_del.crosses_perm.mem_iff.mp hx)⟩
      have h_cc_deleq : cycleCountInBlock b P₁.blockOf (P₁.M.delete e).tau (P₁.M.delete e).crosses =
          cycleCountInBlock b P₂.blockOf (P₂.M.delete e).tau (P₂.M.delete e).crosses :=
        (cycleCountInBlock_congr (h₁.mValid.delete he).tau_perm hP2d_on_1
          hM_del.tau_eq (fun x hx => by
            have hx1 : x ∈ P₁.M.crosses := by
              unfold Premap.crosses at hx ⊢; rw [delete_edges, mem_activeCrosses_iff] at hx
              rw [mem_activeCrosses_iff]; exact List.mem_of_mem_erase hx
            exact heq.blockOf_eq x hx1)).trans
          (cycleCountInBlock_perm (h₂.mValid.delete he2).tau_perm hM_del.crosses_perm.symm).symm
      dsimp only [Se] at *
      simp only [delete_tau] at h_cc_del1 h_cc_del2 h_cc_deleq
      omega
    omega
  · have hx1 : x ∈ P₁.M.crosses := by
      unfold Premap.crosses at hx ⊢; rw [delete_M, delete_edges, mem_activeCrosses_iff] at hx
      rw [mem_activeCrosses_iff]; exact List.mem_of_mem_erase hx
    exact heq.ePlus_eq x hx1 hno

theorem Valid.delete_delete_equiv {P : OriPackagedV} (h : P.Valid) {e f : Nat}
    (he : e ∈ P.M.edges) (hf : f ∈ P.M.edges) (hne : e ≠ f) :
    OriPackagedVEquiv ((P.delete e).delete f) ((P.delete f).delete e) := by
  have hm := h.mValid.delete_delete_equiv he hf hne
  have he_mem : e ∈ P.M.edges.erase f := h.mValid.edges_nodup.mem_erase_iff.mpr ⟨hne, he⟩
  have hf_mem : f ∈ P.M.edges.erase e := h.mValid.edges_nodup.mem_erase_iff.mpr ⟨hne.symm, hf⟩
  have hde := h.delete he
  have hdf := h.delete hf
  have hdef := hde.delete hf_mem
  have hdfe := hdf.delete he_mem
  refine ⟨hm, List.Perm.refl _, fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  apply perm_of_countVal_eq
  intro b
  simp only [delete_isoBlocks, delete_M, countVal_append]
  have hb_e := emptyBySkipBlock_edgeCrosses_eq_two_mul h.mValid P.blockOf h.blockOfTau h.blockOfSigma he b
  have hb_f := emptyBySkipBlock_edgeCrosses_eq_two_mul h.mValid P.blockOf h.blockOfTau h.blockOfSigma hf b
  have hb_ef := emptyBySkipBlock_edgeCrosses_eq_two_mul hde.mValid P.blockOf hde.blockOfTau hde.blockOfSigma hf_mem b
  have hb_fe := emptyBySkipBlock_edgeCrosses_eq_two_mul hdf.mValid P.blockOf hdf.blockOfTau hdf.blockOfSigma he_mem b
  let Se := edgeCrosses e
  let Sf := edgeCrosses f
  have hSe_sub : ∀ s ∈ Se, s ∈ P.M.crosses := fun s hs => by
    unfold Premap.crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff e s).mp hs ▸ he
  have hSf_sub : ∀ s ∈ Sf, s ∈ P.M.crosses := fun s hs => by
    unfold Premap.crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff f s).mp hs ▸ hf
  have hnd_ef : (Se ++ Sf).Nodup := nodup_edgeCrosses_append hne
  have hnd_fe : (Sf ++ Se).Nodup := nodup_edgeCrosses_append hne.symm
  have hsub_ef : ∀ s ∈ Se ++ Sf, s ∈ P.M.crosses := fun s hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact hSe_sub s hs
    · exact hSf_sub s hs
  have hp_ef : (Se ++ Sf).Perm (Sf ++ Se) := List.perm_append_comm
  have hsub_fe : ∀ s ∈ Sf ++ Se, s ∈ P.M.crosses := fun s hs => hsub_ef s (hp_ef.symm.mem_iff.mp hs)
  have h_app_ef := emptyBySkipBlock_append (b := b) h.mValid.tau_perm hnd_ef hsub_ef h.blockOfTau
  have h_app_fe := emptyBySkipBlock_append (b := b) h.mValid.tau_perm hnd_fe hsub_fe h.blockOfTau
  have h_perm_emp := emptyBySkipBlock_perm (b := b) h.mValid.tau_perm hnd_ef hsub_ef hp_ef h.blockOfTau
  have hcross_perm_e : (P.M.delete e).crosses.Perm (Se.foldl (fun l s => l.erase s) P.M.crosses) :=
    perm_activeCrosses_erase P.M.edges h.mValid.edges_nodup he
  have hcross_perm_f : (P.M.delete f).crosses.Perm (Sf.foldl (fun l s => l.erase s) P.M.crosses) :=
    perm_activeCrosses_erase P.M.edges h.mValid.edges_nodup hf
  have hSf_del : ∀ s ∈ Sf, s ∈ (P.M.delete e).crosses := fun s hs => by
    unfold Premap.crosses; rw [delete_edges, mem_activeCrosses_iff]
    exact (mem_edgeCrosses_iff f s).mp hs ▸ hf_mem
  have hSe_del : ∀ s ∈ Se, s ∈ (P.M.delete f).crosses := fun s hs => by
    unfold Premap.crosses; rw [delete_edges, mem_activeCrosses_iff]
    exact (mem_edgeCrosses_iff e s).mp hs ▸ he_mem
  have h_px_f := emptyBySkipBlock_perm_xs (b := b) hde.mValid.tau_perm hcross_perm_e (edgeCrosses_nodup f) hSf_del hde.blockOfTau
  have h_px_e := emptyBySkipBlock_perm_xs (b := b) hdf.mValid.tau_perm hcross_perm_f (edgeCrosses_nodup e) hSe_del hdf.blockOfTau
  simp only [delete_tau, delete_M, delete_blockOf] at hb_ef hb_fe h_px_f h_px_e ⊢
  dsimp only [Se, Sf] at *
  omega

/-! ### `countVal` sum, `Valid.delete_contract_equiv`, components, and orientability -/

theorem countVal_cons_eq (b x : Nat) (l : List Nat) :
    countVal b (x :: l) = (if x == b then 1 else 0) + countVal b l := by
  unfold countVal; simp only [List.filter_cons]
  split <;> simp [Nat.add_comm]

theorem ind_sum_zero_of_ne (x : Nat) :
    ∀ (l : List Nat), (∀ c ∈ l, c ≠ x) → (l.map (fun c => if x == c then 1 else 0)).sum = 0 := by
  intro l hl
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hne : x ≠ c := (hl c (by simp)).symm
    have hfalse : (x == c) = false := Bool.eq_false_iff.mpr (fun he => hne (beq_iff_eq.mp he))
    simp only [List.map_cons, List.sum_cons, hfalse, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun d hd => hl d (by simp [hd]))

theorem sum_countVal_eq_length (S L : List Nat) (hnd : S.Nodup) (hsub : ∀ x ∈ L, x ∈ S) :
    (S.map (fun b => countVal b L)).sum = L.length := by
  induction L with
  | nil =>
    simp only [countVal, List.filter_nil, List.length_nil]
    clear hnd hsub
    induction S with
    | nil => rfl
    | cons a as ih => simp [ih]
  | cons x xs ih =>
    have hxS : x ∈ S := hsub x (by simp)
    have hxs : ∀ z ∈ xs, z ∈ S := fun z hz => hsub z (by simp [hz])
    have ih_xs := ih hxs
    have hsum_step : (S.map (fun b => countVal b (x :: xs))).sum =
        (S.map (fun b => if x == b then 1 else 0)).sum + (S.map (fun b => countVal b xs)).sum := by
      clear ih ih_xs hxs hsub hxS
      induction S with
      | nil => simp
      | cons b bs ihb =>
        have hnd_bs := (List.nodup_cons.mp hnd).2
        simp only [List.map_cons, List.sum_cons]
        rw [ihb hnd_bs, countVal_cons_eq]
        omega
    have hx_one : (S.map (fun b => if x == b then 1 else 0)).sum = 1 := by
      clear ih ih_xs hsum_step hxs hsub
      induction S with
      | nil => simp at hxS
      | cons b bs ihb =>
        rcases List.nodup_cons.mp hnd with ⟨hb_nin, hnd_bs⟩
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hxS with rfl | hx_bs
        · have hz := ind_sum_zero_of_ne x bs (fun c hc he => hb_nin (he ▸ hc))
          have htrue : (x == x) = true := beq_self_eq_true x
          rw [htrue, if_pos rfl, hz]
        · have hne : x ≠ b := fun he => hb_nin (he ▸ hx_bs)
          have hfalse : (x == b) = false := Bool.eq_false_iff.mpr (fun he => hne (beq_iff_eq.mp he))
          rw [hfalse, if_neg Bool.false_ne_true, Nat.zero_add]
          exact ihb hnd_bs hx_bs
    rw [hsum_step, hx_one, ih_xs]
    simp [Nat.add_comm]

theorem eq_countVal_of_others_eq (S L₁ L₂ : List Nat) (k : Nat) (hnd : S.Nodup)
    (hk : k ∈ S) (hsub1 : ∀ x ∈ L₁, x ∈ S) (hsub2 : ∀ x ∈ L₂, x ∈ S)
    (hlen : L₁.length = L₂.length)
    (hother : ∀ b, b ≠ k → countVal b L₁ = countVal b L₂) :
    countVal k L₁ = countVal k L₂ := by
  have h1 := sum_countVal_eq_length S L₁ hnd hsub1
  have h2 := sum_countVal_eq_length S L₂ hnd hsub2
  have hdiff : ∀ (T : List Nat), k ∈ T → T.Nodup → (∀ b, b ≠ k → countVal b L₁ = countVal b L₂) →
      (T.map (fun b => countVal b L₁)).sum + countVal k L₂ =
        (T.map (fun b => countVal b L₂)).sum + countVal k L₁ := by
    intro T hkT hndT ho
    induction T with
    | nil => simp at hkT
    | cons t ts ih =>
      rcases List.nodup_cons.mp hndT with ⟨ht_nin, hnd_ts⟩
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hkT with rfl | hk_ts
      · have heq : ts.map (fun b => countVal b L₁) = ts.map (fun b => countVal b L₂) := by
          apply List.map_congr_left
          intro b hb
          exact ho b (fun he => ht_nin (he ▸ hb))
        rw [heq]; omega
      · have htk : t ≠ k := fun he => ht_nin (he ▸ hk_ts)
        have h12 := ho t htk
        have ih_ts := ih hk_ts hnd_ts
        omega
  have hd := hdiff S hk hnd hother
  omega

theorem countVal_map_rename (b keep drop : Nat) (hbk : b ≠ keep) (hbd : b ≠ drop) (L : List Nat) :
    countVal b (L.map (fun x => if x == drop then keep else x)) = countVal b L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, countVal_cons_eq]
    rw [ih]; congr 1
    by_cases hxd : x = drop
    · have h1 : (x == drop) = true := beq_iff_eq.mpr hxd
      have h2 : (keep == b) = false := Bool.eq_false_iff.mpr (fun he => hbk (beq_iff_eq.mp he).symm)
      have h3 : (x == b) = false := Bool.eq_false_iff.mpr (fun he => hbd (hxd ▸ (beq_iff_eq.mp he).symm))
      rw [if_pos h1, h2, h3]
    · have h1 : (x == drop) = false := Bool.eq_false_iff.mpr (fun he => hxd (beq_iff_eq.mp he))
      simp [h1, hxd]

theorem countVal_map_rename_drop (keep drop : Nat) (hkd : keep ≠ drop) (L : List Nat) :
    countVal drop (L.map (fun x => if x == drop then keep else x)) = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, countVal_cons_eq]
    rw [ih]
    by_cases hxd : x = drop
    · have h1 : (x == drop) = true := beq_iff_eq.mpr hxd
      have h2 : (keep == drop) = false := Bool.eq_false_iff.mpr (fun he => hkd (beq_iff_eq.mp he))
      rw [if_pos h1, h2]; rfl
    · have h1 : (x == drop) = false := Bool.eq_false_iff.mpr (fun he => hxd (beq_iff_eq.mp he))
      simp [h1, hxd]

theorem countVal_replicate_ne (b k n : Nat) (hne : k ≠ b) :
    countVal b (List.replicate n k) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, countVal_cons_eq, hne, ih]

theorem sameOrbit_delete_iff {M : Premap} (h : M.Valid) {e x y : Nat}
    (he : e ∈ M.edges) (hx : x ∈ (M.delete e).crosses) (hy : y ∈ (M.delete e).crosses) :
    sameOrbit (M.delete e).tau x y ↔ sameOrbit M.tau x y := by
  let S := edgeCrosses e
  have hS_sub : ∀ s ∈ S, s ∈ M.crosses := fun s hs => by
    unfold Premap.crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff e s).mp hs ▸ he
  have hperm := perm_activeCrosses_erase M.edges h.edges_nodup he
  exact sameOrbit_skipList S M.crosses M.tau M.tauInv h.tau_perm (edgeCrosses_nodup e) hS_sub
    x y (hperm.mem_iff.mp hx) (hperm.mem_iff.mp hy)

theorem edgeType_delete {M : Premap} (h : M.Valid) {e f : Nat}
    (he : e ∈ M.edges) (hf : f ∈ M.edges) (hne : e ≠ f) :
    (M.delete e).edgeType f = M.edgeType f := by
  have hf_del : f ∈ (M.delete e).edges := h.edges_nodup.mem_erase_iff.mpr ⟨hne.symm, hf⟩
  have hdel := h.delete he
  let a := 4 * f
  have ha_del : a ∈ (M.delete e).crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa [a] using hf_del
  have hta_del : (M.delete e).theta a ∈ (M.delete e).crosses := Premap.Valid.crosses_mem_theta ha_del
  have htsa_del : (M.delete e).theta ((M.delete e).sigma a) ∈ (M.delete e).crosses :=
    Premap.Valid.crosses_mem_theta (Premap.Valid.crosses_mem_sigma ha_del)
  have ha_M : a ∈ M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa [a] using hf
  have hta_M : M.theta a ∈ M.crosses := Premap.Valid.crosses_mem_theta ha_M
  have htsa_M : M.theta (M.sigma a) ∈ M.crosses := Premap.Valid.crosses_mem_theta (Premap.Valid.crosses_mem_sigma ha_M)
  have h_th : (M.delete e).theta a = M.theta a := rfl
  have h_ths : (M.delete e).theta ((M.delete e).sigma a) = M.theta (M.sigma a) := rfl
  have h1 : sameOrbitB (M.delete e).tau (M.delete e).crosses a ((M.delete e).theta a) =
      sameOrbitB M.tau M.crosses a (M.theta a) := by
    rw [Bool.eq_iff_iff, hdel.tau_perm.sameOrbitB_iff ha_del, h.tau_perm.sameOrbitB_iff ha_M, h_th]
    exact sameOrbit_delete_iff h he ha_del (h_th ▸ hta_del)
  have h2 : sameOrbitB (M.delete e).tau (M.delete e).crosses a ((M.delete e).theta ((M.delete e).sigma a)) =
      sameOrbitB M.tau M.crosses a (M.theta (M.sigma a)) := by
    rw [Bool.eq_iff_iff, hdel.tau_perm.sameOrbitB_iff ha_del, h.tau_perm.sameOrbitB_iff ha_M, h_ths]
    exact sameOrbit_delete_iff h he ha_del (h_ths ▸ htsa_del)
  unfold Premap.edgeType
  dsimp only [a] at h1 h2 ⊢
  rw [h1, h2]

theorem contract_tau_eq_of_block_ne {P : OriPackagedV} (h : P.Valid) {f x : Nat}
    (hf : f ∈ P.M.edges) (hx : x ∈ (P.M.contract f).crosses)
    (hbu : P.blockOf x ≠ P.blockOf (4 * f))
    (hbv : P.blockOf x ≠ P.blockOf (P.M.theta (4 * f))) :
    (P.M.contract f).tau x = P.M.tau x := by
  have hx_M : x ∈ P.M.crosses := by
    unfold Premap.crosses at hx ⊢; rw [contract_edges, mem_activeCrosses_iff] at hx
    rw [mem_activeCrosses_iff]; exact List.mem_of_mem_erase hx
  have hdiv : x / 4 ≠ f := fun he => by
    have h4 : 4 * f = 4 * (x / 4) := by rw [he]
    have hx_mem : x ∈ edgeCrosses f := (mem_edgeCrosses_iff f x).mpr he
    have hx' := (edgeCrosses_perm_atst P.M f).mem_iff.mp hx_mem
    have hfa : 4 * f ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf
    have hta : P.M.theta (4 * f) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta hfa
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl
    · exact hbu rfl
    · exact hbv rfl
    · exact hbu (h.blockOfSigma (4 * f) hfa)
    · rw [P.M.theta_sigma_comm] at hbv; exact hbv (h.blockOfSigma _ hta)
  have hS_sub : ∀ s ∈ edgeCrosses f, s ∈ P.M.crosses := fun s hs => by
    unfold Premap.crosses; rw [mem_activeCrosses_iff]; exact (mem_edgeCrosses_iff f s).mp hs ▸ hf
  have hperm := perm_activeCrosses_erase P.M.edges h.mValid.edges_nodup hf
  have hfo := isFirstOut_skipList (edgeCrosses f) P.M.crosses (P.M.tauSwap f) (P.M.tauSwapInv f)
    h.mValid.tauSwap_perm (edgeCrosses_nodup f) hS_sub x (hperm.mem_iff.mp hx)
  have hts_x : P.M.tauSwap f x = P.M.tau x := by
    unfold Premap.tauSwap; simp [beq_iff_eq, hdiv]
  have htau_nin : P.M.tau x ∉ edgeCrosses f := fun hmem => by
    have hx' := (edgeCrosses_perm_atst P.M f).mem_iff.mp hmem
    have hfa : 4 * f ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf
    have hta : P.M.theta (4 * f) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta hfa
    have hbt := h.blockOfTau x hx_M
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx'
    rcases hx' with he | he | he | he
    · exact hbu (hbt.symm.trans (congrArg P.blockOf he))
    · exact hbv (hbt.symm.trans (congrArg P.blockOf he))
    · exact hbu (hbt.symm.trans (congrArg P.blockOf he) |>.trans (h.blockOfSigma (4 * f) hfa))
    · have := h.blockOfSigma _ hta; rw [← P.M.theta_sigma_comm] at this
      exact hbv (hbt.symm.trans (congrArg P.blockOf he) |>.trans this)
  have hfo0 : isFirstOut (P.M.tauSwap f) (edgeCrosses f) x (P.M.tau x) :=
    ⟨1, Nat.zero_lt_succ 0, by simp [iterFn, hts_x], htau_nin, fun j hj1 hj2 => by omega⟩
  have hsk := isFirstOut_unique hfo hfo0
  rw [h.mValid.contract_tau_eq_skipList hf x hx]
  exact hsk

theorem delete_blockIds (P : OriPackagedV) (e : Nat) : (P.delete e).blockIds = P.blockIds := rfl
theorem delete_blockW (P : OriPackagedV) (e : Nat) : (P.delete e).blockW = P.blockW := rfl
theorem contract_M (P : OriPackagedV) (e : Nat) : (P.contract e).M = P.M.contract e := by
  by_cases hc : P.blockOf (4 * e) = P.blockOf (P.M.theta (4 * e))
  · rw [contract_eq_same P e hc]
  · rw [contract_eq_diff P e hc]

theorem countVal_newIsoBlocksDelete_contract_ne {P : OriPackagedV} (h : P.Valid) {e f b : Nat}
    (he : e ∈ P.M.edges) (hf : f ∈ P.M.edges) (hne : e ≠ f)
    (hbu : b ≠ P.blockOf (4 * f)) (hbv : b ≠ P.blockOf (P.M.theta (4 * f))) :
    countVal b (newIsoBlocksDelete P.M P.blockOf e) =
      countVal b (newIsoBlocksDelete (P.M.contract f) (P.contract f).blockOf e) := by
  have he_mem : e ∈ P.M.edges.erase f := h.mValid.edges_nodup.mem_erase_iff.mpr ⟨hne, he⟩
  have h_th_cf : ∀ z, (P.M.contract f).theta z = P.M.theta z := fun z => by
    unfold Premap.theta Premap.contract Premap.dual Premap.delete; simp
  let a := 4 * e
  let ta := P.M.theta a
  let sa := P.M.sigma a
  let tsa := P.M.theta sa
  have ha_cf : a ∈ (P.M.contract f).crosses := by
    unfold Premap.crosses; rw [contract_edges, mem_activeCrosses_iff]; simpa [a] using he_mem
  have hta_cf : ta ∈ (P.M.contract f).crosses := by
    change P.M.theta a ∈ (P.M.contract f).crosses
    rw [← h_th_cf a]; exact Premap.Valid.crosses_mem_theta ha_cf
  have htsa_cf : tsa ∈ (P.M.contract f).crosses := by
    change P.M.theta (P.M.sigma a) ∈ (P.M.contract f).crosses
    rw [← contract_sigma P.M f a, ← h_th_cf ((P.M.contract f).sigma a)]
    exact Premap.Valid.crosses_mem_theta (Premap.Valid.crosses_mem_sigma ha_cf)
  have ha_M : a ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa [a] using he
  have hta_M : ta ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha_M
  have h_thtsa_cf : (P.M.contract f).theta ((P.M.contract f).sigma a) = tsa := by
    rw [contract_sigma P.M f a, h_th_cf]
  have h_bof_eq : ∀ z, ((P.contract f).blockOf z = b ↔ P.blockOf z = b) := fun z => by
    by_cases hc : P.blockOf (4 * f) = P.blockOf (P.M.theta (4 * f))
    · rw [contract_eq_same P f hc]
    · rw [contract_eq_diff P f hc]; dsimp only
      let drop := max (P.blockOf (4 * f)) (P.blockOf (P.M.theta (4 * f)))
      let keep := min (P.blockOf (4 * f)) (P.blockOf (P.M.theta (4 * f)))
      have hbk : b ≠ keep := by dsimp only [keep]; omega
      have hbd : b ≠ drop := by dsimp only [drop]; omega
      by_cases hzd : (P.blockOf z == max (P.blockOf (4 * f)) (P.blockOf (P.M.theta (4 * f)))) = true
      · rw [if_pos hzd]
        have hzd' : P.blockOf z = max (P.blockOf (4 * f)) (P.blockOf (P.M.theta (4 * f))) := beq_iff_eq.mp hzd
        dsimp only [keep, drop] at hbk hbd
        rw [hzd']; exact ⟨fun he => absurd he.symm hbk, fun he => absurd he.symm hbd⟩
      · rw [if_neg hzd]
  unfold newIsoBlocksDelete
  dsimp only [a, ta, sa, tsa] at *
  rw [h_th_cf a, h_thtsa_cf]
  simp only [countVal_append]
  have heq1 : countVal b (if P.M.tau a == a then [P.blockOf a] else []) =
      countVal b (if (P.M.contract f).tau a == a then [(P.contract f).blockOf a] else []) := by
    by_cases hba : P.blockOf a = b
    · have htau_a : (P.M.contract f).tau a = P.M.tau a :=
        contract_tau_eq_of_block_ne h hf ha_cf (by rw [hba]; exact hbu) (by rw [hba]; exact hbv)
      have hba' : (P.contract f).blockOf a = b := (h_bof_eq a).mpr hba
      rw [htau_a, hba, hba']
    · have hba' : (P.contract f).blockOf a ≠ b := fun he => hba ((h_bof_eq a).mp he)
      by_cases h1 : P.M.tau a = a <;> by_cases h2 : (P.M.contract f).tau a = a <;>
        simp [countVal, h1, h2, hba, hba']
  have heq2 : countVal b (if P.M.tau ta == ta then [P.blockOf ta] else []) =
      countVal b (if (P.M.contract f).tau ta == ta then [(P.contract f).blockOf ta] else []) := by
    by_cases hbta : P.blockOf ta = b
    · have htau_ta : (P.M.contract f).tau ta = P.M.tau ta :=
        contract_tau_eq_of_block_ne h hf hta_cf (by rw [hbta]; exact hbu) (by rw [hbta]; exact hbv)
      have hbta' : (P.contract f).blockOf ta = b := (h_bof_eq ta).mpr hbta
      rw [htau_ta, hbta, hbta']
    · have hbta' : (P.contract f).blockOf ta ≠ b := fun he => hbta ((h_bof_eq ta).mp he)
      by_cases h1 : P.M.tau ta = ta <;> by_cases h2 : (P.M.contract f).tau ta = ta <;>
        simp [countVal, h1, h2, hbta, hbta']
  have heq3 : countVal b (if (P.M.tau a == ta && P.M.tau ta == a) || (P.M.tau a == tsa && P.M.tau tsa == a)
        then [P.blockOf a] else []) =
      countVal b (if ((P.M.contract f).tau a == ta && (P.M.contract f).tau ta == a) ||
          ((P.M.contract f).tau a == tsa && (P.M.contract f).tau tsa == a) then [(P.contract f).blockOf a] else []) := by
    by_cases hba : P.blockOf a = b
    · have hba' : (P.contract f).blockOf a = b := (h_bof_eq a).mpr hba
      have htau_a : (P.M.contract f).tau a = P.M.tau a :=
        contract_tau_eq_of_block_ne h hf ha_cf (by rw [hba]; exact hbu) (by rw [hba]; exact hbv)
      by_cases hbta : P.blockOf ta = b
      · have htau_ta : (P.M.contract f).tau ta = P.M.tau ta :=
          contract_tau_eq_of_block_ne h hf hta_cf (by rw [hbta]; exact hbu) (by rw [hbta]; exact hbv)
        have hbtsa : P.blockOf tsa = b := by
          change P.blockOf (P.M.theta (P.M.sigma a)) = b
          rw [P.M.theta_sigma_comm, h.blockOfSigma _ hta_M]; exact hbta
        have htau_tsa : (P.M.contract f).tau tsa = P.M.tau tsa :=
          contract_tau_eq_of_block_ne h hf htsa_cf (by rw [hbtsa]; exact hbu) (by rw [hbtsa]; exact hbv)
        rw [htau_a, htau_ta, htau_tsa, hba, hba']
      · have h1_ne : P.M.tau a ≠ ta := fun heq => hbta (by rw [← heq, h.blockOfTau a ha_M]; exact hba)
        have h2_ne : P.M.tau a ≠ tsa := fun heq => hbta (by
          have hbs := h.blockOfSigma _ hta_M; rw [← P.M.theta_sigma_comm] at hbs
          dsimp only [a, ta, sa, tsa] at heq hba
          rw [← hba, ← h.blockOfTau (4 * e) ha_M, heq, hbs])
        have h3_ne : (P.M.contract f).tau a ≠ ta := by rw [htau_a]; exact h1_ne
        have h4_ne : (P.M.contract f).tau a ≠ tsa := by rw [htau_a]; exact h2_ne
        simp [beq_iff_eq, h1_ne, h2_ne, h3_ne, h4_ne]
    · have hba' : (P.contract f).blockOf a ≠ b := fun he => hba ((h_bof_eq a).mp he)
      by_cases c1 : (P.M.tau a == ta && P.M.tau ta == a) || (P.M.tau a == tsa && P.M.tau tsa == a) <;>
        by_cases c2 : ((P.M.contract f).tau a == ta && (P.M.contract f).tau ta == a) ||
          ((P.M.contract f).tau a == tsa && (P.M.contract f).tau tsa == a) <;>
        simp [countVal, c1, c2, hba, hba']
  rw [heq1, heq2, heq3]

theorem Valid.delete_contract_equiv {P : OriPackagedV} (h : P.Valid) {e f : Nat}
    (he : e ∈ P.M.edges) (hf : f ∈ P.M.edges) (hne : e ≠ f) :
    OriPackagedVEquiv ((P.delete e).contract f) ((P.contract f).delete e) := by
  have hm_pre := h.mValid.delete_contract_equiv he hf hne
  have hm : PremapEquiv ((P.delete e).contract f).M ((P.contract f).delete e).M := by
    rw [contract_M, delete_M, delete_M, contract_M]; exact hm_pre
  have he_mem : e ∈ P.M.edges.erase f := h.mValid.edges_nodup.mem_erase_iff.mpr ⟨hne, he⟩
  have hf_mem : f ∈ P.M.edges.erase e := h.mValid.edges_nodup.mem_erase_iff.mpr ⟨hne.symm, hf⟩
  have he_cf : e ∈ (P.contract f).M.edges := by rw [contract_M, Premap.contract_edges]; exact he_mem
  have hde := h.delete he
  have hcf := h.contract hf
  have hdcf := hde.contract hf_mem
  have hcfe := hcf.delete he_cf
  have hth_del : (P.delete e).M.theta (4 * f) = P.M.theta (4 * f) := rfl
  have hblk_del : (P.delete e).blockOf = P.blockOf := rfl
  have hsgn_del : (P.delete e).edgeSignB f = P.edgeSignB f := rfl
  have het_del : (P.delete e).M.edgeType f = P.M.edgeType f := edgeType_delete h.mValid he hf hne
  let bu := P.blockOf (4 * f)
  let bv := P.blockOf (P.M.theta (4 * f))
  let keep := min bu bv
  let drop := max bu bv
  by_cases hbv : bu = bv
  · have h1 := contract_eq_same (P.delete e) f (by simpa [hth_del, hblk_del] using hbv)
    have h2 := contract_eq_same P f hbv
    have h_bids : ((P.delete e).contract f).blockIds = ((P.contract f).delete e).blockIds := by
      rw [h1, delete_blockIds, h2]; rfl
    have h_bof : ∀ x ∈ ((P.delete e).contract f).M.crosses,
        ((P.delete e).contract f).blockOf x = ((P.contract f).delete e).blockOf x := by
      intro x _; rw [h1, delete_blockOf, h2]; rfl
    have h_bw : ∀ b ∈ ((P.delete e).contract f).blockIds,
        ((P.delete e).contract f).blockW b = ((P.contract f).delete e).blockW b := by
      intro b _; rw [h1, delete_blockW, h2]; rfl
    have h_bno : ∀ b ∈ ((P.delete e).contract f).blockIds,
        ((P.delete e).contract f).blockNo b = ((P.contract f).delete e).blockNo b := by
      intro b _; rw [h1, delete_blockNo, h2, delete_blockNo, delete_blockOf, hsgn_del, het_del]
    have h_ep : ∀ x ∈ ((P.delete e).contract f).M.crosses,
        ((P.delete e).contract f).blockNo (((P.delete e).contract f).blockOf x) = false →
        ((P.delete e).contract f).ePlus x = ((P.contract f).delete e).ePlus x := by
      intro x _ _; rw [h1, delete_ePlus, h2]; rfl
    refine ⟨hm, h_bids ▸ List.Perm.refl _, h_bof, ?_, h_bw, h_bno, h_ep⟩
    apply perm_of_countVal_eq
    intro b
    by_cases hbu : b = bu
    · subst hbu
      apply eq_countVal_of_others_eq ((P.delete e).contract f).blockIds _ _ bu hdcf.blockIdsNodup
      · rw [h1]; exact h.blockOfMem (4 * f) (by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf)
      · exact hdcf.isoMem
      · intro x hx; rw [h_bids]; exact hcfe.isoMem x hx
      · rw [hdcf.isoLen, hcfe.isoLen, hm.empty_eq]
      · intro b' hb'
        have h1_iso : ((P.delete e).contract f).isoBlocks =
            P.isoBlocks ++ newIsoBlocksDelete P.M P.blockOf e ++
              List.replicate (emptyBySkip (P.M.delete e).phi (P.M.delete e).crosses (edgeCrosses f) / 2) bu := by
          rw [h1, delete_isoBlocks, delete_M]; rfl
        have h2_iso : ((P.contract f).delete e).isoBlocks =
            P.isoBlocks ++ List.replicate (emptyBySkip P.M.phi P.M.crosses (edgeCrosses f) / 2) bu ++
              newIsoBlocksDelete (P.M.contract f) (P.contract f).blockOf e := by
          rw [delete_isoBlocks, h2]
        rw [h1_iso, h2_iso]
        simp only [countVal_append, countVal_replicate_ne b' bu _ hb'.symm, Nat.add_zero]
        congr 1
        exact countVal_newIsoBlocksDelete_contract_ne h he hf hne hb' (by change b' ≠ bv; rw [← hbv]; exact hb')
    · have h1_iso : ((P.delete e).contract f).isoBlocks =
          P.isoBlocks ++ newIsoBlocksDelete P.M P.blockOf e ++
            List.replicate (emptyBySkip (P.M.delete e).phi (P.M.delete e).crosses (edgeCrosses f) / 2) bu := by
        rw [h1, delete_isoBlocks, delete_M]; rfl
      have h2_iso : ((P.contract f).delete e).isoBlocks =
          P.isoBlocks ++ List.replicate (emptyBySkip P.M.phi P.M.crosses (edgeCrosses f) / 2) bu ++
            newIsoBlocksDelete (P.M.contract f) (P.contract f).blockOf e := by
        rw [delete_isoBlocks, h2]
      rw [h1_iso, h2_iso]
      simp only [countVal_append, countVal_replicate_ne b bu _ (Ne.symm hbu), Nat.add_zero]
      congr 1
      exact countVal_newIsoBlocksDelete_contract_ne h he hf hne hbu (by change b ≠ bv; rw [← hbv]; exact hbu)
  · have h1 := contract_eq_diff (P.delete e) f (by simpa [hth_del, hblk_del] using hbv)
    have h2 := contract_eq_diff P f hbv
    have h_bids : ((P.delete e).contract f).blockIds = ((P.contract f).delete e).blockIds := by
      rw [h1, delete_blockIds, h2, delete_blockIds, hth_del, hblk_del]
    have h_bof : ∀ x ∈ ((P.delete e).contract f).M.crosses,
        ((P.delete e).contract f).blockOf x = ((P.contract f).delete e).blockOf x := by
      intro x _; rw [h1, delete_blockOf, h2]; rfl
    have h_bw : ∀ b ∈ ((P.delete e).contract f).blockIds,
        ((P.delete e).contract f).blockW b = ((P.contract f).delete e).blockW b := by
      intro b _; rw [h1, delete_blockW, h2]; rfl
    have h_bno : ∀ b ∈ ((P.delete e).contract f).blockIds,
        ((P.delete e).contract f).blockNo b = ((P.contract f).delete e).blockNo b := by
      intro b _; rw [h1, delete_blockNo, h2]; rfl
    have h_ep : ∀ x ∈ ((P.delete e).contract f).M.crosses,
        ((P.delete e).contract f).blockNo (((P.delete e).contract f).blockOf x) = false →
        ((P.delete e).contract f).ePlus x = ((P.contract f).delete e).ePlus x := by
      intro x _ _; rw [h1, delete_ePlus, h2]; rfl
    refine ⟨hm, h_bids ▸ List.Perm.refl _, h_bof, ?_, h_bw, h_bno, h_ep⟩
    apply perm_of_countVal_eq
    intro b
    by_cases hbk : b = keep
    · subst hbk
      apply eq_countVal_of_others_eq ((P.delete e).contract f).blockIds _ _ keep hdcf.blockIdsNodup
      · have hkeep_mem : keep ∈ P.blockIds := by
          have hfa : 4 * f ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf
          have hta : P.M.theta (4 * f) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta hfa
          dsimp only [keep, min]
          split
          · exact h.blockOfMem _ hfa
          · exact h.blockOfMem _ hta
        have hkd : keep ≠ drop := by dsimp only [keep, drop]; omega
        rw [h1]
        exact h.blockIdsNodup.mem_erase_iff.mpr ⟨hkd, hkeep_mem⟩
      · exact hdcf.isoMem
      · intro x hx; rw [h_bids]; exact hcfe.isoMem x hx
      · rw [hdcf.isoLen, hcfe.isoLen, hm.empty_eq]
      · intro b' hb'
        have h1_iso : ((P.delete e).contract f).isoBlocks =
            (P.isoBlocks ++ newIsoBlocksDelete P.M P.blockOf e).map (fun x => if x == drop then keep else x) ++
              List.replicate (emptyBySkip (P.M.delete e).phi (P.M.delete e).crosses (edgeCrosses f) / 2) keep := by
          rw [h1, delete_isoBlocks, delete_M]; rfl
        have h2_iso : ((P.contract f).delete e).isoBlocks =
            P.isoBlocks.map (fun x => if x == drop then keep else x) ++
              List.replicate (emptyBySkip P.M.phi P.M.crosses (edgeCrosses f) / 2) keep ++
              newIsoBlocksDelete (P.M.contract f) (P.contract f).blockOf e := by
          rw [delete_isoBlocks, h2]
        rw [h1_iso, h2_iso, List.map_append]
        simp only [countVal_append, countVal_replicate_ne b' keep _ hb'.symm, Nat.add_zero]
        congr 1
        by_cases hbd : b' = drop
        · subst hbd
          have hkd : keep ≠ drop := by dsimp only [keep, drop]; omega
          rw [countVal_map_rename_drop keep drop hkd]
          have hbof_ne : ∀ z, (P.contract f).blockOf z ≠ drop := fun z => by
            rw [h2]; dsimp only [drop, keep, bu, bv] at hkd ⊢
            by_cases hzd : (P.blockOf z == max (P.blockOf (4 * f)) (P.blockOf (P.M.theta (4 * f)))) = true
            · rw [if_pos hzd]; exact hkd
            · rw [if_neg hzd]; exact fun he => hzd (beq_iff_eq.mpr he)
          unfold newIsoBlocksDelete
          simp only [countVal_append]
          have hz1 : countVal drop (if (P.M.contract f).tau (4 * e) == 4 * e then [(P.contract f).blockOf (4 * e)] else []) = 0 := by
            by_cases hc : (P.M.contract f).tau (4 * e) = 4 * e <;> simp [countVal, hc, hbof_ne]
          have hz2 : countVal drop (if (P.M.contract f).tau ((P.M.contract f).theta (4 * e)) == (P.M.contract f).theta (4 * e)
              then [(P.contract f).blockOf ((P.M.contract f).theta (4 * e))] else []) = 0 := by
            by_cases hc : (P.M.contract f).tau ((P.M.contract f).theta (4 * e)) = (P.M.contract f).theta (4 * e) <;>
              simp [countVal, hc, hbof_ne]
          have hz3 : countVal drop (if ((P.M.contract f).tau (4 * e) == (P.M.contract f).theta (4 * e) &&
                  (P.M.contract f).tau ((P.M.contract f).theta (4 * e)) == 4 * e) ||
                ((P.M.contract f).tau (4 * e) == (P.M.contract f).theta ((P.M.contract f).sigma (4 * e)) &&
                  (P.M.contract f).tau ((P.M.contract f).theta ((P.M.contract f).sigma (4 * e))) == 4 * e)
              then [(P.contract f).blockOf (4 * e)] else []) = 0 := by
            by_cases hc : ((P.M.contract f).tau (4 * e) == (P.M.contract f).theta (4 * e) &&
                  (P.M.contract f).tau ((P.M.contract f).theta (4 * e)) == 4 * e) ||
                ((P.M.contract f).tau (4 * e) == (P.M.contract f).theta ((P.M.contract f).sigma (4 * e)) &&
                  (P.M.contract f).tau ((P.M.contract f).theta ((P.M.contract f).sigma (4 * e))) == 4 * e) <;>
              simp [countVal, hc, hbof_ne]
          rw [hz1, hz2, hz3]
        · have hne_bu : b' ≠ bu := fun he => by dsimp only [keep, drop] at hb' hbd; omega
          have hne_bv : b' ≠ bv := fun he => by dsimp only [keep, drop] at hb' hbd; omega
          rw [countVal_map_rename b' keep drop hb' hbd]
          exact countVal_newIsoBlocksDelete_contract_ne h he hf hne hne_bu hne_bv
    · have h1_iso : ((P.delete e).contract f).isoBlocks =
          (P.isoBlocks ++ newIsoBlocksDelete P.M P.blockOf e).map (fun x => if x == drop then keep else x) ++
            List.replicate (emptyBySkip (P.M.delete e).phi (P.M.delete e).crosses (edgeCrosses f) / 2) keep := by
        rw [h1, delete_isoBlocks, delete_M]; rfl
      have h2_iso : ((P.contract f).delete e).isoBlocks =
          P.isoBlocks.map (fun x => if x == drop then keep else x) ++
            List.replicate (emptyBySkip P.M.phi P.M.crosses (edgeCrosses f) / 2) keep ++
            newIsoBlocksDelete (P.M.contract f) (P.contract f).blockOf e := by
        rw [delete_isoBlocks, h2]
      rw [h1_iso, h2_iso, List.map_append]
      simp only [countVal_append, countVal_replicate_ne b keep _ (Ne.symm hbk), Nat.add_zero]
      congr 1
      by_cases hbd : b = drop
      · subst hbd
        have hkd : keep ≠ drop := by dsimp only [keep, drop]; omega
        rw [countVal_map_rename_drop keep drop hkd]
        have hbof_ne : ∀ z, (P.contract f).blockOf z ≠ drop := fun z => by
          rw [h2]; dsimp only [drop, keep, bu, bv] at hkd ⊢
          by_cases hzd : (P.blockOf z == max (P.blockOf (4 * f)) (P.blockOf (P.M.theta (4 * f)))) = true
          · rw [if_pos hzd]; exact hkd
          · rw [if_neg hzd]; exact fun he => hzd (beq_iff_eq.mpr he)
        unfold newIsoBlocksDelete
        simp only [countVal_append]
        have hz1 : countVal drop (if (P.M.contract f).tau (4 * e) == 4 * e then [(P.contract f).blockOf (4 * e)] else []) = 0 := by
          by_cases hc : (P.M.contract f).tau (4 * e) = 4 * e <;> simp [countVal, hc, hbof_ne]
        have hz2 : countVal drop (if (P.M.contract f).tau ((P.M.contract f).theta (4 * e)) == (P.M.contract f).theta (4 * e)
            then [(P.contract f).blockOf ((P.M.contract f).theta (4 * e))] else []) = 0 := by
          by_cases hc : (P.M.contract f).tau ((P.M.contract f).theta (4 * e)) = (P.M.contract f).theta (4 * e) <;>
            simp [countVal, hc, hbof_ne]
        have hz3 : countVal drop (if ((P.M.contract f).tau (4 * e) == (P.M.contract f).theta (4 * e) &&
                (P.M.contract f).tau ((P.M.contract f).theta (4 * e)) == 4 * e) ||
              ((P.M.contract f).tau (4 * e) == (P.M.contract f).theta ((P.M.contract f).sigma (4 * e)) &&
                (P.M.contract f).tau ((P.M.contract f).theta ((P.M.contract f).sigma (4 * e))) == 4 * e)
            then [(P.contract f).blockOf (4 * e)] else []) = 0 := by
          by_cases hc : ((P.M.contract f).tau (4 * e) == (P.M.contract f).theta (4 * e) &&
                (P.M.contract f).tau ((P.M.contract f).theta (4 * e)) == 4 * e) ||
              ((P.M.contract f).tau (4 * e) == (P.M.contract f).theta ((P.M.contract f).sigma (4 * e)) &&
                (P.M.contract f).tau ((P.M.contract f).theta ((P.M.contract f).sigma (4 * e))) == 4 * e) <;>
            simp [countVal, hc, hbof_ne]
        rw [hz1, hz2, hz3]
      · have hne_bu : b ≠ bu := fun he => by dsimp only [keep, drop] at hbk hbd; omega
        have hne_bv : b ≠ bv := fun he => by dsimp only [keep, drop] at hbk hbd; omega
        rw [countVal_map_rename b keep drop hbk hbd]
        exact countVal_newIsoBlocksDelete_contract_ne h he hf hne hne_bu hne_bv

/-! ### Components of `G(M; V)`, sub-premaps, signed genus, and orientability -/

inductive ReachV (P : OriPackagedV) : Nat → Nat → Prop where
  | refl {b : Nat} : b ∈ P.blockIds → ReachV P b b
  | step {b₁ b₂ e : Nat} : e ∈ P.M.edges →
      P.blockOf (4 * e) = b₁ → P.blockOf (P.M.theta (4 * e)) = b₂ → ReachV P b₁ b₂
  | symm {b₁ b₂ : Nat} : ReachV P b₁ b₂ → ReachV P b₂ b₁
  | trans {b₁ b₂ b₃ : Nat} : ReachV P b₁ b₂ → ReachV P b₂ b₃ → ReachV P b₁ b₃

theorem ReachV.mem_both {P : OriPackagedV} (h : P.Valid) {b₁ b₂ : Nat}
    (hr : ReachV P b₁ b₂) : b₁ ∈ P.blockIds ∧ b₂ ∈ P.blockIds := by
  induction hr with
  | refl hb => exact ⟨hb, hb⟩
  | @step b₁' b₂' e he h1 h2 =>
    have ha : 4 * e ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
    have hta := Premap.Valid.crosses_mem_theta ha
    exact ⟨h1 ▸ h.blockOfMem _ ha, h2 ▸ h.blockOfMem _ hta⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

theorem ReachV.mem_left {P : OriPackagedV} (h : P.Valid) {b₁ b₂ : Nat}
    (hr : ReachV P b₁ b₂) : b₁ ∈ P.blockIds :=
  (ReachV.mem_both h hr).1

theorem ReachV.mem_right {P : OriPackagedV} (h : P.Valid) {b₁ b₂ : Nat}
    (hr : ReachV P b₁ b₂) : b₂ ∈ P.blockIds :=
  (ReachV.mem_both h hr).2

def repFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (repFn f n x)

def adjEdgeB (P : OriPackagedV) (e b₁ b₂ : Nat) : Bool :=
  let u := P.blockOf (4 * e)
  let v := P.blockOf (P.M.theta (4 * e))
  (u == b₁ && v == b₂) || (v == b₁ && u == b₂)

def reachStep (P : OriPackagedV) (vis : List Nat) : List Nat :=
  P.blockIds.filter (fun b => vis.contains b ||
    P.M.edges.any (fun e => vis.any (fun v => adjEdgeB P e v b)))

def reachVB (P : OriPackagedV) (b₁ b₂ : Nat) : Bool :=
  (repFn (reachStep P) P.blockIds.length (if P.blockIds.contains b₁ then [b₁] else [])).contains b₂

theorem reachStep_mono {P : OriPackagedV} {vis : List Nat} {x : Nat}
    (hx_ids : x ∈ P.blockIds) (hx_vis : x ∈ vis) : x ∈ reachStep P vis := by
  unfold reachStep
  rw [List.mem_filter]
  refine ⟨hx_ids, ?_⟩
  simp only [Bool.or_eq_true, List.contains_iff_mem]
  exact Or.inl hx_vis

theorem reachStep_nodup (P : OriPackagedV) (hnd : P.blockIds.Nodup) (vis : List Nat) :
    (reachStep P vis).Nodup :=
  hnd.sublist List.filter_sublist

theorem reachStep_sub (P : OriPackagedV) (vis : List Nat) :
    ∀ x ∈ reachStep P vis, x ∈ P.blockIds := fun x hx =>
  (List.mem_filter.mp hx).1

theorem repeat_reachStep_sub (P : OriPackagedV) (b₁ : Nat) (k : Nat) :
    ∀ x ∈ repFn (reachStep P) k (if P.blockIds.contains b₁ then [b₁] else []), x ∈ P.blockIds := by
  induction k with
  | zero =>
    intro x hx
    change x ∈ (if P.blockIds.contains b₁ then [b₁] else []) at hx
    by_cases hcon : P.blockIds.contains b₁ = true
    · rw [if_pos hcon] at hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      subst hx; exact List.contains_iff_mem.mp hcon
    · rw [if_neg hcon] at hx; simp at hx
  | succ k _ =>
    intro x hx
    exact reachStep_sub P _ x hx

theorem repeat_reachStep_nodup (P : OriPackagedV) (hnd : P.blockIds.Nodup) (b₁ : Nat) (k : Nat) :
    (repFn (reachStep P) k (if P.blockIds.contains b₁ then [b₁] else [])).Nodup := by
  cases k with
  | zero =>
    change (if P.blockIds.contains b₁ then [b₁] else []).Nodup
    by_cases hcon : P.blockIds.contains b₁ = true
    · rw [if_pos hcon]
      exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    · rw [if_neg hcon]; exact List.nodup_nil
  | succ k =>
    exact reachStep_nodup P hnd _

theorem repeat_reachStep_mono (P : OriPackagedV) (b₁ : Nat) (k : Nat) :
    ∀ x ∈ repFn (reachStep P) k (if P.blockIds.contains b₁ then [b₁] else []),
      x ∈ repFn (reachStep P) (k + 1) (if P.blockIds.contains b₁ then [b₁] else []) := by
  intro x hx
  exact reachStep_mono (repeat_reachStep_sub P b₁ k x hx) hx

theorem repeat_reachStep_length_le (P : OriPackagedV) (hnd : P.blockIds.Nodup) (b₁ k : Nat) :
    (repFn (reachStep P) k (if P.blockIds.contains b₁ then [b₁] else [])).length ≤ P.blockIds.length := by
  cases k with
  | zero =>
    change (if P.blockIds.contains b₁ then [b₁] else []).length ≤ P.blockIds.length
    by_cases hcon : P.blockIds.contains b₁ = true
    · have hb := List.contains_iff_mem.mp hcon
      have hpos : 0 < P.blockIds.length := List.length_pos_iff_exists_mem.mpr ⟨b₁, hb⟩
      rw [if_pos hcon]; simp; omega
    · rw [if_neg hcon]; simp
  | succ k =>
    exact List.Sublist.length_le List.filter_sublist

theorem nodup_length_le_of_subset {A B : List Nat} (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_nin, hnd_as⟩
    have haB : a ∈ B := hsub a (by simp)
    have hsub_er : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun he => ha_nin (by rw [← he]; exact hx))).mpr (hsub x (by simp [hx]))
    have ih_len := ih hnd_as hsub_er
    have hpe := (List.perm_cons_erase haB).length_eq
    simp only [List.length_cons] at hpe ih_len ⊢
    omega

theorem nodup_mem_of_sub_length_le {A B : List Nat} (hndA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B)
    (hlen : B.length ≤ A.length) : ∀ x ∈ B, x ∈ A := by
  intro x hx
  by_cases hxin : x ∈ A
  · exact hxin
  · exfalso
    have hsub2 : ∀ z ∈ x :: A, z ∈ B := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact hsub z hz
    have hnd2 : (x :: A).Nodup := List.nodup_cons.mpr ⟨hxin, hndA⟩
    have hle := nodup_length_le_of_subset hnd2 hsub2
    simp only [List.length_cons] at hle
    omega

theorem reachStep_congr {P : OriPackagedV} {v₁ v₂ : List Nat}
    (heq : ∀ x, x ∈ v₁ ↔ x ∈ v₂) : reachStep P v₁ = reachStep P v₂ := by
  unfold reachStep
  apply List.filter_congr
  intro b _
  have h1 : v₁.contains b = v₂.contains b := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact heq b
  have h2 : P.M.edges.any (fun e => v₁.any (fun v => adjEdgeB P e v b)) =
      P.M.edges.any (fun e => v₂.any (fun v => adjEdgeB P e v b)) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor <;> rintro ⟨e, he, hv⟩ <;> refine ⟨e, he, ?_⟩
    · rw [List.any_eq_true] at hv ⊢
      rcases hv with ⟨v, hv1, hadj⟩
      exact ⟨v, (heq v).mp hv1, hadj⟩
    · rw [List.any_eq_true] at hv ⊢
      rcases hv with ⟨v, hv2, hadj⟩
      exact ⟨v, (heq v).mpr hv2, hadj⟩
  rw [h1, h2]

theorem reachStep_fixed_at_length (P : OriPackagedV) (hnd : P.blockIds.Nodup) (b₁ : Nat) :
    ∀ x ∈ reachStep P (repFn (reachStep P) P.blockIds.length (if P.blockIds.contains b₁ then [b₁] else [])),
      x ∈ repFn (reachStep P) P.blockIds.length (if P.blockIds.contains b₁ then [b₁] else []) := by
  let f : Nat → List Nat := fun k => repFn (reachStep P) k (if P.blockIds.contains b₁ then [b₁] else [])
  have hex : ∃ k ≤ P.blockIds.length, (f (k + 1)).length ≤ (f k).length := by
    have hbound : ∀ m, (∀ k < m, (f k).length < (f (k + 1)).length) → (f 0).length + m ≤ (f m).length := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := ih (fun k hk => hm k (Nat.lt_succ_of_lt hk))
        have h2 := hm m (Nat.lt_succ_self m)
        omega
    by_cases hneg : ∃ k ≤ P.blockIds.length, (f (k + 1)).length ≤ (f k).length
    · exact hneg
    · exfalso
      have hinc : ∀ k < P.blockIds.length + 1, (f k).length < (f (k + 1)).length := fun k hk => by
        by_cases hle : (f (k + 1)).length ≤ (f k).length
        · exact absurd ⟨k, Nat.lt_succ_iff.mp hk, hle⟩ hneg
        · omega
      have hbig := hbound (P.blockIds.length + 1) hinc
      have hle := repeat_reachStep_length_le P hnd b₁ (P.blockIds.length + 1)
      dsimp only [f] at hbig
      omega
  rcases hex with ⟨k, hk_le, hlen_le⟩
  have hmem_k : ∀ x, x ∈ f (k + 1) ↔ x ∈ f k := fun x =>
    ⟨fun hx => nodup_mem_of_sub_length_le (repeat_reachStep_nodup P hnd b₁ k)
        (repeat_reachStep_mono P b₁ k) hlen_le x hx,
     fun hx => repeat_reachStep_mono P b₁ k x hx⟩
  have hmem_add : ∀ d x, x ∈ f (k + d) ↔ x ∈ f k := by
    intro d
    induction d with
    | zero => intro x; rfl
    | succ d ih =>
      intro x
      have hstep : f (k + (d + 1)) = reachStep P (f (k + d)) := rfl
      rw [hstep, reachStep_congr ih]
      exact hmem_k x
  have hlen_eq : P.blockIds.length = k + (P.blockIds.length - k) := by omega
  have hF_eq : ∀ x, x ∈ f P.blockIds.length ↔ x ∈ f k := fun x => by
    rw [hlen_eq]; exact hmem_add (P.blockIds.length - k) x
  intro x hx
  change x ∈ reachStep P (f P.blockIds.length) at hx
  rw [reachStep_congr hF_eq] at hx
  exact (hF_eq x).mpr ((hmem_k x).mp hx)

theorem reachVB_iff {P : OriPackagedV} (h : P.Valid) (b₁ b₂ : Nat) :
    reachVB P b₁ b₂ = true ↔ ReachV P b₁ b₂ := by
  let F := repFn (reachStep P) P.blockIds.length (if P.blockIds.contains b₁ then [b₁] else [])
  have hF_iff : reachVB P b₁ b₂ = true ↔ b₂ ∈ F := List.contains_iff_mem
  rw [hF_iff]
  constructor
  · intro hb2
    have hind : ∀ k x, x ∈ repFn (reachStep P) k (if P.blockIds.contains b₁ then [b₁] else []) →
        ReachV P b₁ x := by
      intro k
      induction k with
      | zero =>
        intro x hx
        change x ∈ (if P.blockIds.contains b₁ then [b₁] else []) at hx
        by_cases hcon : P.blockIds.contains b₁ = true
        · rw [if_pos hcon] at hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          subst hx; exact ReachV.refl (List.contains_iff_mem.mp hcon)
        · rw [if_neg hcon] at hx; simp at hx
      | succ k ih =>
        intro x hx
        let vis := repFn (reachStep P) k (if P.blockIds.contains b₁ then [b₁] else [])
        change x ∈ reachStep P vis at hx
        unfold reachStep at hx
        rw [List.mem_filter] at hx
        rcases hx with ⟨_, hcond⟩
        simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hcond
        rcases hcond with hx_vis | ⟨e, he_edges, v, hv_vis, hadj⟩
        · exact ih x hx_vis
        · have hrv := ih v hv_vis
          unfold adjEdgeB at hadj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
          rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hrv.trans (ReachV.step he_edges rfl rfl)
          · exact hrv.trans (ReachV.symm (ReachV.step he_edges rfl rfl))
    exact hind P.blockIds.length b₂ hb2
  · intro hr
    have hb1 : b₁ ∈ F := by
      have hm : P.blockIds.contains b₁ = true := List.contains_iff_mem.mpr (hr.mem_left h)
      have h0 : b₁ ∈ repFn (reachStep P) 0 (if P.blockIds.contains b₁ then [b₁] else []) := by
        change b₁ ∈ (if P.blockIds.contains b₁ then [b₁] else [])
        rw [if_pos hm]; simp
      have hmono : ∀ k, b₁ ∈ repFn (reachStep P) k (if P.blockIds.contains b₁ then [b₁] else []) := by
        intro k
        induction k with
        | zero => exact h0
        | succ k ih => exact repeat_reachStep_mono P b₁ k b₁ ih
      exact hmono P.blockIds.length
    have hclosed : ∀ u v, ReachV P u v → (u ∈ F ↔ v ∈ F) := by
      intro u v huv
      induction huv with
      | refl _ => exact Iff.rfl
      | @step b₁' b₂' e he h1 h2 =>
        have hmem1 : b₁' ∈ P.blockIds := by
          rw [← h1]
          exact h.blockOfMem _ (by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he)
        have hmem2 : b₂' ∈ P.blockIds := by
          rw [← h2]
          exact h.blockOfMem _ (Premap.Valid.crosses_mem_theta
            (by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he))
        constructor
        · intro hb1'
          apply reachStep_fixed_at_length P h.blockIdsNodup b₁
          unfold reachStep
          rw [List.mem_filter]
          refine ⟨hmem2, ?_⟩
          simp only [Bool.or_eq_true, List.any_eq_true]
          right
          refine ⟨e, he, b₁', hb1', ?_⟩
          unfold adjEdgeB; simp [h1, h2]
        · intro hb2'
          apply reachStep_fixed_at_length P h.blockIdsNodup b₁
          unfold reachStep
          rw [List.mem_filter]
          refine ⟨hmem1, ?_⟩
          simp only [Bool.or_eq_true, List.any_eq_true]
          right
          refine ⟨e, he, b₂', hb2', ?_⟩
          unfold adjEdgeB; simp [h1, h2]
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hclosed b₁ b₂ hr).mp hb1

def compReps (P : OriPackagedV) : List Nat :=
  P.blockIds.filter (fun b => P.blockIds.all (fun b' => !reachVB P b' b || decide (b ≤ b')))

def compBlocks (P : OriPackagedV) (r : Nat) : List Nat :=
  P.blockIds.filter (reachVB P r)

def compEdges (P : OriPackagedV) (r : Nat) : List Nat :=
  P.M.edges.filter (fun e => reachVB P r (P.blockOf (4 * e)))

def compIsoCount (P : OriPackagedV) (r : Nat) : Nat :=
  (P.isoBlocks.filter (reachVB P r)).length

def compSubPremap (P : OriPackagedV) (r : Nat) : Premap :=
  { edges := compEdges P r
    oriDual := P.M.oriDual
    tau := P.M.tau
    tauInv := P.M.tauInv
    emptyV := compIsoCount P r }

theorem compSubPremap_crosses_iff {P : OriPackagedV} (h : P.Valid) (r x : Nat) :
    x ∈ (P.compSubPremap r).crosses ↔ x ∈ P.M.crosses ∧ ReachV P r (P.blockOf x) := by
  unfold Premap.crosses compSubPremap compEdges
  dsimp only
  rw [mem_activeCrosses_iff, mem_activeCrosses_iff]
  constructor
  · intro hmem
    rcases List.mem_filter.mp hmem with ⟨he, hr⟩
    rw [reachVB_iff h] at hr
    refine ⟨he, ?_⟩
    have hx_ec : x ∈ edgeCrosses (x / 4) := (mem_edgeCrosses_iff (x / 4) x).mpr rfl
    have hx' := (edgeCrosses_perm_atst P.M (x / 4)).mem_iff.mp hx_ec
    have ha_M : 4 * (x / 4) ∈ P.M.crosses := by
      unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
    have hta_M : P.M.theta (4 * (x / 4)) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha_M
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx'
    rcases hx' with h4 | h4 | h4 | h4
    · rw [h4]; exact hr
    · rw [h4]; exact hr.trans (ReachV.step he rfl rfl)
    · rw [h4, h.blockOfSigma _ ha_M]; exact hr
    · rw [h4, P.M.theta_sigma_comm, h.blockOfSigma _ hta_M]; exact hr.trans (ReachV.step he rfl rfl)
  · rintro ⟨he, hr⟩
    rw [List.mem_filter, reachVB_iff h]
    refine ⟨he, ?_⟩
    have hx_ec : x ∈ edgeCrosses (x / 4) := (mem_edgeCrosses_iff (x / 4) x).mpr rfl
    have hx' := (edgeCrosses_perm_atst P.M (x / 4)).mem_iff.mp hx_ec
    have ha_M : 4 * (x / 4) ∈ P.M.crosses := by
      unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
    have hta_M : P.M.theta (4 * (x / 4)) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha_M
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx'
    rcases hx' with h4 | h4 | h4 | h4
    · rw [← h4]; exact hr
    · rw [h4] at hr; exact hr.trans (ReachV.symm (ReachV.step he rfl rfl))
    · rw [h4, h.blockOfSigma _ ha_M] at hr; exact hr
    · rw [h4, P.M.theta_sigma_comm, h.blockOfSigma _ hta_M] at hr
      exact hr.trans (ReachV.symm (ReachV.step he rfl rfl))

theorem compSubPremap_valid {P : OriPackagedV} (h : P.Valid) (r : Nat) :
    (P.compSubPremap r).Valid := by
  have hsub : ∀ x ∈ (P.compSubPremap r).crosses, x ∈ P.M.crosses := fun x hx =>
    ((compSubPremap_crosses_iff h r x).mp hx).1
  have hnd_e : (P.compSubPremap r).edges.Nodup :=
    h.mValid.edges_nodup.sublist List.filter_sublist
  have htau : PermOn (P.compSubPremap r).crosses (P.compSubPremap r).tau (P.compSubPremap r).tauInv := by
    refine ⟨activeCrosses_nodup _ hnd_e, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases (compSubPremap_crosses_iff h r x).mp hx with ⟨hxM, hr⟩
      rw [compSubPremap_crosses_iff h r]
      refine ⟨h.mValid.tau_perm.mem_f x hxM, ?_⟩
      change ReachV P r (P.blockOf (P.M.tau x))
      rw [h.blockOfTau x hxM]; exact hr
    · intro x hx
      rcases (compSubPremap_crosses_iff h r x).mp hx with ⟨hxM, hr⟩
      rw [compSubPremap_crosses_iff h r]
      refine ⟨h.mValid.tau_perm.mem_fInv x hxM, ?_⟩
      change ReachV P r (P.blockOf (P.M.tauInv x))
      have hbt : P.blockOf (P.M.tauInv x) = P.blockOf x := by
        have h1 := h.blockOfTau (P.M.tauInv x) (h.mValid.tau_perm.mem_fInv x hxM)
        rw [h.mValid.tau_perm.right_inv x hxM] at h1
        exact h1.symm
      rw [hbt]; exact hr
    · intro x hx; exact h.mValid.tau_perm.left_inv x (hsub x hx)
    · intro x hx; exact h.mValid.tau_perm.right_inv x (hsub x hx)
  refine ⟨hnd_e, htau, ?_, ?_⟩
  · intro x hx; exact h.mValid.tau_sigma x (hsub x hx)
  · intro x hx hso; exact h.mValid.tau_disjoint_sigma x (hsub x hx) hso

def compW (P : OriPackagedV) (r : Nat) : Nat :=
  (P.compBlocks r).foldl (fun acc b => acc + P.blockW b) 0

def compGamma (P : OriPackagedV) (r : Nat) : Int :=
  (2 : Int) + (P.compEdges r).length - (P.compBlocks r).length + P.compW r - (P.compSubPremap r).bCount

def nullity (P : OriPackagedV) : Nat :=
  P.M.edges.length + P.compReps.length - P.blockIds.length

def isCompOrientable (P : OriPackagedV) (r : Nat) : Prop :=
  (∀ b ∈ P.compBlocks r, P.blockNo b = false) ∧
    ∃ col : Nat → Bool, ∀ e ∈ P.compEdges r,
      (col (P.blockOf (4 * e)) == col (P.blockOf (P.M.theta (4 * e)))) = P.edgeSignB e

def expandSignStep (P : OriPackagedV) (r : Nat) (pn : List Nat × List Nat) : List Nat × List Nat :=
  let pos := pn.1
  let neg := pn.2
  let bs := P.compBlocks r
  let es := P.compEdges r
  let pos' := bs.filter (fun b => pos.contains b ||
    es.any (fun e =>
      let u := P.blockOf (4 * e)
      let v := P.blockOf (P.M.theta (4 * e))
      let s := P.edgeSignB e
      ((u == b && (if s then pos.contains v else neg.contains v)) ||
       (v == b && (if s then pos.contains u else neg.contains u)))))
  let neg' := bs.filter (fun b => neg.contains b ||
    es.any (fun e =>
      let u := P.blockOf (4 * e)
      let v := P.blockOf (P.M.theta (4 * e))
      let s := P.edgeSignB e
      ((u == b && (if s then neg.contains v else pos.contains v)) ||
       (v == b && (if s then neg.contains u else pos.contains u)))))
  (pos', neg')

def isCompOrientableB (P : OriPackagedV) (r : Nat) : Bool :=
  let bs := P.compBlocks r
  let es := P.compEdges r
  let pn := repFn (expandSignStep P r) P.blockIds.length (if bs.contains r then [r] else [], [])
  let pos := pn.1
  let neg := pn.2
  bs.all (fun b => !P.blockNo b) &&
    pos.all (fun b => !neg.contains b) &&
    es.all (fun e => (pos.contains (P.blockOf (4 * e)) == pos.contains (P.blockOf (P.M.theta (4 * e)))) == P.edgeSignB e)

theorem isCompOrientableB_iff {P : OriPackagedV} (h : P.Valid) {r : Nat} (hr : r ∈ P.blockIds) :
    P.isCompOrientableB r = true ↔ P.isCompOrientable r := by
  let bs := P.compBlocks r
  let es := P.compEdges r
  let init := (if bs.contains r then [r] else [], ([] : List Nat))
  let pn := repFn (expandSignStep P r) P.blockIds.length init
  have hr_bs : r ∈ bs := by
    unfold bs compBlocks
    rw [List.mem_filter, reachVB_iff h]
    exact ⟨hr, ReachV.refl hr⟩
  have hr_con : bs.contains r = true := List.contains_iff_mem.mpr hr_bs
  have hinit_eq : init = ([r], []) := by dsimp only [init]; rw [if_pos hr_con]
  constructor
  · intro hb
    unfold isCompOrientableB at hb
    dsimp only [bs, es, init, pn] at *
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
    rcases hb with ⟨⟨hb_no, _⟩, he_all⟩
    refine ⟨fun b hb => hb_no b hb, pn.1.contains, fun e he => ?_⟩
    exact he_all e he
  · rintro ⟨hb_no, col0, hcol0⟩
    let col : Nat → Bool := fun b => if col0 r then col0 b else !(col0 b)
    have hcol_r : col r = true := by
      dsimp only [col]; cases col0 r <;> rfl
    have hcol : ∀ e ∈ es, (col (P.blockOf (4 * e)) == col (P.blockOf (P.M.theta (4 * e)))) = P.edgeSignB e := by
      intro e he
      have h0 := hcol0 e he
      dsimp only [col]
      cases hcr : col0 r <;> cases hcu : col0 (P.blockOf (4 * e)) <;>
        cases hcv : col0 (P.blockOf (P.M.theta (4 * e))) <;> simp_all
    have beq_bool_left : ∀ a b s : Bool, ((a == b) = s) → a = if s then b else !b := by
      intro a b s; cases a <;> cases b <;> cases s <;> decide
    have beq_bool_right : ∀ a b s : Bool, ((a == b) = s) → b = if s then a else !a := by
      intro a b s; cases a <;> cases b <;> cases s <;> decide
    have hstep_sound : ∀ k,
        (∀ b ∈ (repFn (expandSignStep P r) k init).1, b ∈ bs ∧ col b = true) ∧
        (∀ b ∈ (repFn (expandSignStep P r) k init).2, b ∈ bs ∧ col b = false) := by
      intro k
      induction k with
      | zero =>
        change (∀ b ∈ init.1, b ∈ bs ∧ col b = true) ∧ (∀ b ∈ init.2, b ∈ bs ∧ col b = false)
        rw [hinit_eq]
        constructor
        · intro b hb; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb; subst hb; exact ⟨hr_bs, hcol_r⟩
        · intro b hb; simp at hb
      | succ k ih =>
        let pnk := repFn (expandSignStep P r) k init
        change (∀ b ∈ (expandSignStep P r pnk).1, b ∈ bs ∧ col b = true) ∧
               (∀ b ∈ (expandSignStep P r pnk).2, b ∈ bs ∧ col b = false)
        unfold expandSignStep
        dsimp only [bs, es] at ih ⊢
        constructor
        · intro b hb
          rw [List.mem_filter] at hb
          rcases hb with ⟨hb_bs, hcond⟩
          refine ⟨hb_bs, ?_⟩
          simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hcond
          rcases hcond with h1 | ⟨e, he, hadj⟩
          · exact (ih.1 b h1).2
          · have hce := hcol e he
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
            rcases hadj with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
            · cases hs : P.edgeSignB e
              · rw [hs] at hv; simp only [Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem] at hv
                have hcv := (ih.2 _ hv).2
                exact (beq_bool_left _ _ _ hce).trans (by rw [hs, hcv]; rfl)
              · rw [hs] at hv; simp only [↓reduceIte, List.contains_iff_mem] at hv
                have hcv := (ih.1 _ hv).2
                exact (beq_bool_left _ _ _ hce).trans (by rw [hs, hcv]; rfl)
            · cases hs : P.edgeSignB e
              · rw [hs] at hu; simp only [Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem] at hu
                have hcu := (ih.2 _ hu).2
                exact (beq_bool_right _ _ _ hce).trans (by rw [hs, hcu]; rfl)
              · rw [hs] at hu; simp only [↓reduceIte, List.contains_iff_mem] at hu
                have hcu := (ih.1 _ hu).2
                exact (beq_bool_right _ _ _ hce).trans (by rw [hs, hcu]; rfl)
        · intro b hb
          rw [List.mem_filter] at hb
          rcases hb with ⟨hb_bs, hcond⟩
          refine ⟨hb_bs, ?_⟩
          simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hcond
          rcases hcond with h1 | ⟨e, he, hadj⟩
          · exact (ih.2 b h1).2
          · have hce := hcol e he
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
            rcases hadj with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
            · cases hs : P.edgeSignB e
              · rw [hs] at hv; simp only [Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem] at hv
                have hcv := (ih.1 _ hv).2
                exact (beq_bool_left _ _ _ hce).trans (by rw [hs, hcv]; rfl)
              · rw [hs] at hv; simp only [↓reduceIte, List.contains_iff_mem] at hv
                have hcv := (ih.2 _ hv).2
                exact (beq_bool_left _ _ _ hce).trans (by rw [hs, hcv]; rfl)
            · cases hs : P.edgeSignB e
              · rw [hs] at hu; simp only [Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem] at hu
                have hcu := (ih.1 _ hu).2
                exact (beq_bool_right _ _ _ hce).trans (by rw [hs, hcu]; rfl)
              · rw [hs] at hu; simp only [↓reduceIte, List.contains_iff_mem] at hu
                have hcu := (ih.2 _ hu).2
                exact (beq_bool_right _ _ _ hce).trans (by rw [hs, hcu]; rfl)
    have hreach_sound : ∀ k b, b ∈ repFn (reachStep P) k (if P.blockIds.contains r then [r] else []) →
        ReachV P r b := by
      intro k
      induction k with
      | zero =>
        intro b hb
        change b ∈ (if P.blockIds.contains r then [r] else []) at hb
        by_cases hr_c : P.blockIds.contains r = true
        · rw [if_pos hr_c] at hb
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
          subst hb; exact ReachV.refl hr
        · rw [if_neg hr_c] at hb; simp at hb
      | succ k ih =>
        intro b hb
        let vis := repFn (reachStep P) k (if P.blockIds.contains r then [r] else [])
        change b ∈ reachStep P vis at hb
        unfold reachStep at hb; rw [List.mem_filter] at hb
        rcases hb with ⟨_, hcond⟩
        simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hcond
        rcases hcond with h1 | ⟨e, he, v, hv, hadj⟩
        · exact ih b h1
        · unfold adjEdgeB at hadj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
          rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (ih _ hv).trans (ReachV.step he rfl rfl)
          · exact (ih _ hv).trans (ReachV.symm (ReachV.step he rfl rfl))
    have hcov : ∀ k b, b ∈ repFn (reachStep P) k (if P.blockIds.contains r then [r] else []) →
        b ∈ (repFn (expandSignStep P r) k init).1 ∨ b ∈ (repFn (expandSignStep P r) k init).2 := by
      intro k
      induction k with
      | zero =>
        intro b hb
        change b ∈ (if P.blockIds.contains r then [r] else []) at hb
        have hr_con2 : P.blockIds.contains r = true := List.contains_iff_mem.mpr hr
        rw [if_pos hr_con2] at hb
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
        subst hb; left
        change b ∈ init.1; rw [hinit_eq]; simp
      | succ k ih =>
        intro b hb
        have hr_b := hreach_sound (k + 1) b hb
        have hb_bs : b ∈ bs := by
          unfold bs compBlocks; rw [List.mem_filter, reachVB_iff h]
          exact ⟨hr_b.mem_right h, hr_b⟩
        let vis := repFn (reachStep P) k (if P.blockIds.contains r then [r] else [])
        let pnk := repFn (expandSignStep P r) k init
        change b ∈ reachStep P vis at hb
        unfold reachStep at hb
        rw [List.mem_filter] at hb
        rcases hb with ⟨_, hcond⟩
        simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hcond
        rcases hcond with h1 | ⟨e, he, v, hv, hadj⟩
        · rcases ih b h1 with hp | hn
          · left; change b ∈ (expandSignStep P r pnk).1; unfold expandSignStep; rw [List.mem_filter]
            refine ⟨hb_bs, ?_⟩
            simp only [Bool.or_eq_true, List.contains_iff_mem]
            exact Or.inl hp
          · right; change b ∈ (expandSignStep P r pnk).2; unfold expandSignStep; rw [List.mem_filter]
            refine ⟨hb_bs, ?_⟩
            simp only [Bool.or_eq_true, List.contains_iff_mem]
            exact Or.inl hn
        · have hr_v := hreach_sound k v hv
          have he_es : e ∈ es := by
            unfold es compEdges; rw [List.mem_filter, reachVB_iff h]
            refine ⟨he, ?_⟩
            unfold adjEdgeB at hadj
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
            rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hr_v
            · exact hr_v.trans (ReachV.symm (ReachV.step he rfl rfl))
          unfold adjEdgeB at hadj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
          rcases ih v hv with hvp | hvn
          · have hvp' : v ∈ pnk.1 := hvp
            cases hs : P.edgeSignB e
            · right; change b ∈ (expandSignStep P r pnk).2; unfold expandSignStep; rw [List.mem_filter]
              refine ⟨hb_bs, ?_⟩
              simp only [Bool.or_eq_true, List.any_eq_true]
              right; refine ⟨e, he_es, ?_⟩
              rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · right; simp [hs, hvp']
              · left; simp [hs, hvp']
            · left; change b ∈ (expandSignStep P r pnk).1; unfold expandSignStep; rw [List.mem_filter]
              refine ⟨hb_bs, ?_⟩
              simp only [Bool.or_eq_true, List.any_eq_true]
              right; refine ⟨e, he_es, ?_⟩
              rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · right; simp [hs, hvp']
              · left; simp [hs, hvp']
          · have hvn' : v ∈ pnk.2 := hvn
            cases hs : P.edgeSignB e
            · left; change b ∈ (expandSignStep P r pnk).1; unfold expandSignStep; rw [List.mem_filter]
              refine ⟨hb_bs, ?_⟩
              simp only [Bool.or_eq_true, List.any_eq_true]
              right; refine ⟨e, he_es, ?_⟩
              rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · right; simp [hs, hvn']
              · left; simp [hs, hvn']
            · right; change b ∈ (expandSignStep P r pnk).2; unfold expandSignStep; rw [List.mem_filter]
              refine ⟨hb_bs, ?_⟩
              simp only [Bool.or_eq_true, List.any_eq_true]
              right; refine ⟨e, he_es, ?_⟩
              rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · right; simp [hs, hvn']
              · left; simp [hs, hvn']
    unfold isCompOrientableB
    dsimp only [bs, es, init, pn] at *
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq]
    refine ⟨⟨fun b hb => Bool.eq_false_iff.mpr (by rw [hb_no b hb]; simp), fun b hb => ?_⟩, fun e he => ?_⟩
    · have h1 := ((hstep_sound P.blockIds.length).1 b hb).2
      exact Bool.eq_false_iff.mpr (fun hneg => by
        have h2 := ((hstep_sound P.blockIds.length).2 b (List.contains_iff_mem.mp hneg)).2
        rw [h1] at h2; simp at h2)
    · have hu_bs : P.blockOf (4 * e) ∈ bs := by
        have he_M : e ∈ P.M.edges := (List.mem_filter.mp he).1
        have hr_u : reachVB P r (P.blockOf (4 * e)) = true := (List.mem_filter.mp he).2
        unfold bs compBlocks
        rw [List.mem_filter]
        exact ⟨h.blockOfMem _ (by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he_M), hr_u⟩
      have hv_bs : P.blockOf (P.M.theta (4 * e)) ∈ bs := by
        have he_M : e ∈ P.M.edges := (List.mem_filter.mp he).1
        have hr_u : ReachV P r (P.blockOf (4 * e)) := (reachVB_iff h _ _).mp (List.mem_filter.mp he).2
        have hr_v : ReachV P r (P.blockOf (P.M.theta (4 * e))) := hr_u.trans (ReachV.step he_M rfl rfl)
        unfold bs compBlocks
        rw [List.mem_filter, reachVB_iff h]
        exact ⟨hr_v.mem_right h, hr_v⟩
      have hu_cov : P.blockOf (4 * e) ∈ pn.1 ∨ P.blockOf (4 * e) ∈ pn.2 := by
        unfold bs compBlocks at hu_bs; rw [List.mem_filter] at hu_bs
        exact hcov P.blockIds.length _ (List.contains_iff_mem.mp hu_bs.2)
      have hv_cov : P.blockOf (P.M.theta (4 * e)) ∈ pn.1 ∨ P.blockOf (P.M.theta (4 * e)) ∈ pn.2 := by
        unfold bs compBlocks at hv_bs; rw [List.mem_filter] at hv_bs
        exact hcov P.blockIds.length _ (List.contains_iff_mem.mp hv_bs.2)
      have hpu : pn.1.contains (P.blockOf (4 * e)) = col (P.blockOf (4 * e)) := by
        rcases hu_cov with hu1 | hu2
        · rw [List.contains_iff_mem.mpr hu1, ((hstep_sound P.blockIds.length).1 _ hu1).2]
        · have hnin : P.blockOf (4 * e) ∉ pn.1 := fun hmem => by
            have h1 := ((hstep_sound P.blockIds.length).1 _ hmem).2
            have h2 := ((hstep_sound P.blockIds.length).2 _ hu2).2
            rw [h1] at h2; simp at h2
          rw [Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hnin), ((hstep_sound P.blockIds.length).2 _ hu2).2]
      have hpv : pn.1.contains (P.blockOf (P.M.theta (4 * e))) = col (P.blockOf (P.M.theta (4 * e))) := by
        rcases hv_cov with hv1 | hv2
        · rw [List.contains_iff_mem.mpr hv1, ((hstep_sound P.blockIds.length).1 _ hv1).2]
        · have hnin : P.blockOf (P.M.theta (4 * e)) ∉ pn.1 := fun hmem => by
            have h1 := ((hstep_sound P.blockIds.length).1 _ hmem).2
            have h2 := ((hstep_sound P.blockIds.length).2 _ hv2).2
            rw [h1] at h2; simp at h2
          rw [Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hnin), ((hstep_sound P.blockIds.length).2 _ hv2).2]
      rw [hpu, hpv]
      exact hcol e he

/-! ### `OriPackagedVEquiv` component invariance, `ofPremap`, and `OriPackaged` -/

theorem foldl_add_init (f : Nat → Nat) (l : List Nat) (a b : Nat) :
    l.foldl (fun acc x => acc + f x) (a + b) = a + l.foldl (fun acc x => acc + f x) b := by
  induction l generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [Nat.add_assoc, ih a (b + f x)]

theorem foldl_add_perm {f : Nat → Nat} {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) (init : Nat) :
    l₁.foldl (fun acc x => acc + f x) init = l₂.foldl (fun acc x => acc + f x) init := by
  induction hp generalizing init with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons]; exact ih _
  | swap x y l =>
    simp only [List.foldl_cons]
    have hcomm : init + f y + f x = init + f x + f y := by omega
    rw [hcomm]
  | trans _ _ ih1 ih2 => exact (ih1 init).trans (ih2 init)

theorem foldl_add_congr {f₁ f₂ : Nat → Nat} {l : List Nat}
    (heq : ∀ x ∈ l, f₁ x = f₂ x) (init : Nat) :
    l.foldl (fun acc x => acc + f₁ x) init = l.foldl (fun acc x => acc + f₂ x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [heq x (by simp)]
    exact ih (fun z hz => heq z (by simp [hz])) _

theorem OriPackagedVEquiv.theta_eq {P₁ P₂ : OriPackagedV} (heq : OriPackagedVEquiv P₁ P₂) (z : Nat) :
    P₁.M.theta z = P₂.M.theta z := by
  unfold Premap.theta; rw [heq.mEquiv.ori_eq]

theorem OriPackagedVEquiv.sigma_eq {P₁ P₂ : OriPackagedV} (heq : OriPackagedVEquiv P₁ P₂) (z : Nat) :
    P₁.M.sigma z = P₂.M.sigma z := by
  unfold Premap.sigma; rw [heq.mEquiv.ori_eq]

theorem OriPackagedVEquiv.reachV_iff {P₁ P₂ : OriPackagedV} (heq : OriPackagedVEquiv P₁ P₂)
    (b₁ b₂ : Nat) : P₁.ReachV b₁ b₂ ↔ P₂.ReachV b₁ b₂ := by
  constructor
  · intro hr
    induction hr with
    | refl hb => exact ReachV.refl (heq.blockIds_perm.mem_iff.mp hb)
    | @step x y e he h1 h2 =>
      have he2 : e ∈ P₂.M.edges := heq.mEquiv.edges_perm.mem_iff.mp he
      have ha1 : 4 * e ∈ P₁.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
      have h1' : P₂.blockOf (4 * e) = x := (heq.blockOf_eq (4 * e) ha1).symm.trans h1
      have h2' : P₂.blockOf (P₂.M.theta (4 * e)) = y := by
        rw [← heq.theta_eq (4 * e), ← heq.blockOf_eq _ (Premap.Valid.crosses_mem_theta ha1)]; exact h2
      exact ReachV.step he2 h1' h2'
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hr
    induction hr with
    | refl hb => exact ReachV.refl (heq.blockIds_perm.mem_iff.mpr hb)
    | @step x y e he he1 he2 =>
      have he1_M : e ∈ P₁.M.edges := heq.mEquiv.edges_perm.mem_iff.mpr he
      have ha1 : 4 * e ∈ P₁.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he1_M
      have h1' : P₁.blockOf (4 * e) = x := (heq.blockOf_eq (4 * e) ha1).trans he1
      have h2' : P₁.blockOf (P₁.M.theta (4 * e)) = y := by
        rw [heq.blockOf_eq _ (Premap.Valid.crosses_mem_theta ha1), heq.theta_eq]; exact he2
      exact ReachV.step he1_M h1' h2'
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem OriPackagedVEquiv.reachVB_eq {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedVEquiv P₁ P₂) (b₁ b₂ : Nat) :
    P₁.reachVB b₁ b₂ = P₂.reachVB b₁ b₂ := by
  rw [Bool.eq_iff_iff, reachVB_iff h₁, reachVB_iff h₂]
  exact heq.reachV_iff b₁ b₂

theorem OriPackagedVEquiv.compReps_perm {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedVEquiv P₁ P₂) :
    P₁.compReps.Perm P₂.compReps := by
  unfold compReps
  have h_filt : P₁.blockIds.filter (fun b => P₁.blockIds.all (fun b' => !P₁.reachVB b' b || decide (b ≤ b'))) =
      P₁.blockIds.filter (fun b => P₂.blockIds.all (fun b' => !P₂.reachVB b' b || decide (b ≤ b'))) := by
    apply List.filter_congr
    intro b _
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro hall b' hb'
      have hb1 := heq.blockIds_perm.mem_iff.mpr hb'
      rw [← heq.reachVB_eq h₁ h₂ b' b]
      exact hall b' hb1
    · intro hall b' hb'
      have hb2 := heq.blockIds_perm.mem_iff.mp hb'
      rw [heq.reachVB_eq h₁ h₂ b' b]
      exact hall b' hb2
  rw [h_filt]
  exact heq.blockIds_perm.filter _

theorem OriPackagedVEquiv.compBlocks_perm {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedVEquiv P₁ P₂) (r : Nat) :
    (P₁.compBlocks r).Perm (P₂.compBlocks r) := by
  unfold compBlocks
  have h_filt : P₁.blockIds.filter (P₁.reachVB r) = P₁.blockIds.filter (P₂.reachVB r) := by
    apply List.filter_congr
    intro b _; exact heq.reachVB_eq h₁ h₂ r b
  rw [h_filt]
  exact heq.blockIds_perm.filter _

theorem OriPackagedVEquiv.compEdges_perm {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedVEquiv P₁ P₂) (r : Nat) :
    (P₁.compEdges r).Perm (P₂.compEdges r) := by
  unfold compEdges
  have h_filt : P₁.M.edges.filter (fun e => P₁.reachVB r (P₁.blockOf (4 * e))) =
      P₁.M.edges.filter (fun e => P₂.reachVB r (P₂.blockOf (4 * e))) := by
    apply List.filter_congr
    intro e he
    have ha : 4 * e ∈ P₁.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
    rw [heq.reachVB_eq h₁ h₂, heq.blockOf_eq _ ha]
  rw [h_filt]
  exact heq.mEquiv.edges_perm.filter _

theorem OriPackagedVEquiv.compIsoCount_eq {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedVEquiv P₁ P₂) (r : Nat) :
    P₁.compIsoCount r = P₂.compIsoCount r := by
  unfold compIsoCount
  have h_filt : P₁.isoBlocks.filter (P₁.reachVB r) = P₁.isoBlocks.filter (P₂.reachVB r) := by
    apply List.filter_congr
    intro b _; exact heq.reachVB_eq h₁ h₂ r b
  rw [h_filt]
  exact (heq.isoBlocks_perm.filter _).length_eq

theorem OriPackagedVEquiv.compW_eq {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedVEquiv P₁ P₂) (r : Nat) :
    P₁.compW r = P₂.compW r := by
  unfold compW
  have h1 := foldl_add_congr (l := P₁.compBlocks r) (fun b hb =>
    heq.blockW_eq b (List.mem_filter.mp hb).1) 0
  have h2 := foldl_add_perm (f := P₂.blockW) (heq.compBlocks_perm h₁ h₂ r) 0
  exact h1.trans h2

theorem OriPackagedVEquiv.compSubPremap_equiv {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedVEquiv P₁ P₂) (r : Nat) :
    PremapEquiv (P₁.compSubPremap r) (P₂.compSubPremap r) := by
  refine ⟨heq.compEdges_perm h₁ h₂ r, heq.mEquiv.ori_eq, heq.compIsoCount_eq h₁ h₂ r, ?_, ?_⟩
  · intro x hx
    have hx1 : x ∈ P₁.M.crosses := ((compSubPremap_crosses_iff h₁ r x).mp hx).1
    exact heq.mEquiv.tau_eq x hx1
  · intro x hx
    have hx1 : x ∈ P₁.M.crosses := ((compSubPremap_crosses_iff h₁ r x).mp hx).1
    exact heq.mEquiv.tauInv_eq x hx1

theorem OriPackagedVEquiv.compGamma_eq {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedVEquiv P₁ P₂) (r : Nat) :
    P₁.compGamma r = P₂.compGamma r := by
  unfold compGamma
  have h_e := (heq.compEdges_perm h₁ h₂ r).length_eq
  have h_v := (heq.compBlocks_perm h₁ h₂ r).length_eq
  have h_w := heq.compW_eq h₁ h₂ r
  have h_b := (heq.compSubPremap_equiv h₁ h₂ r).bCount_eq
    (compSubPremap_valid h₁ r) (compSubPremap_valid h₂ r)
  rw [h_e, h_v, h_w, h_b]

theorem OriPackagedVEquiv.edgeSignB_eq_of_no {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid)
    (heq : OriPackagedVEquiv P₁ P₂) {e : Nat} (he : e ∈ P₁.M.edges)
    (hno1 : P₁.blockNo (P₁.blockOf (4 * e)) = false)
    (hno2 : P₁.blockNo (P₁.blockOf (P₁.M.theta (4 * e))) = false) :
    P₁.edgeSignB e = P₂.edgeSignB e := by
  have ha : 4 * e ∈ P₁.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
  have hta := Premap.Valid.crosses_mem_theta ha
  have htsa := Premap.Valid.crosses_mem_theta (Premap.Valid.crosses_mem_sigma ha)
  have hno3 : P₁.blockNo (P₁.blockOf (P₁.M.theta (P₁.M.sigma (4 * e)))) = false := by
    rw [P₁.M.theta_sigma_comm, h₁.blockOfSigma _ hta]; exact hno2
  have he1 := heq.ePlus_eq (4 * e) ha hno1
  have he2 := heq.ePlus_eq _ hta hno2
  have he3 := heq.ePlus_eq _ htsa hno3
  have he2' : P₁.ePlus (P₁.M.theta (4 * e)) = P₂.ePlus (P₂.M.theta (4 * e)) := by
    rw [← heq.theta_eq (4 * e)]; exact he2
  have he3' : P₁.ePlus (P₁.M.theta (P₁.M.sigma (4 * e))) = P₂.ePlus (P₂.M.theta (P₂.M.sigma (4 * e))) := by
    rw [← heq.sigma_eq (4 * e), ← heq.theta_eq (P₁.M.sigma (4 * e))]; exact he3
  unfold edgeSignB; dsimp only
  rw [he1, he2', he3']

theorem OriPackagedVEquiv.isCompOrientable_iff {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedVEquiv P₁ P₂) (r : Nat) :
    P₁.isCompOrientable r ↔ P₂.isCompOrientable r := by
  unfold isCompOrientable
  have h_bp := heq.compBlocks_perm h₁ h₂ r
  have h_ep := heq.compEdges_perm h₁ h₂ r
  have h_no : (∀ b ∈ P₁.compBlocks r, P₁.blockNo b = false) ↔
      (∀ b ∈ P₂.compBlocks r, P₂.blockNo b = false) := by
    constructor <;> intro hall b hb
    · have hb1 : b ∈ P₁.compBlocks r := h_bp.mem_iff.mpr hb
      have hb_ids : b ∈ P₁.blockIds := (List.mem_filter.mp hb1).1
      rw [← heq.blockNo_eq b hb_ids]
      exact hall b hb1
    · have hb2 : b ∈ P₂.compBlocks r := h_bp.mem_iff.mp hb
      have hb_ids : b ∈ P₁.blockIds := (List.mem_filter.mp hb).1
      rw [heq.blockNo_eq b hb_ids]
      exact hall b hb2
  constructor
  · rintro ⟨hno1, col, hcol⟩
    refine ⟨h_no.mp hno1, col, fun e he => ?_⟩
    have he1 : e ∈ P₁.compEdges r := h_ep.mem_iff.mpr he
    have he_M : e ∈ P₁.M.edges := (List.mem_filter.mp he1).1
    have hr_u : P₁.ReachV r (P₁.blockOf (4 * e)) := (reachVB_iff h₁ _ _).mp (List.mem_filter.mp he1).2
    have hr_v : P₁.ReachV r (P₁.blockOf (P₁.M.theta (4 * e))) := hr_u.trans (ReachV.step he_M rfl rfl)
    have hbu_bs : P₁.blockOf (4 * e) ∈ P₁.compBlocks r := by
      unfold compBlocks; rw [List.mem_filter, reachVB_iff h₁]; exact ⟨hr_u.mem_right h₁, hr_u⟩
    have hbv_bs : P₁.blockOf (P₁.M.theta (4 * e)) ∈ P₁.compBlocks r := by
      unfold compBlocks; rw [List.mem_filter, reachVB_iff h₁]; exact ⟨hr_v.mem_right h₁, hr_v⟩
    have ha : 4 * e ∈ P₁.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he_M
    have hta := Premap.Valid.crosses_mem_theta ha
    rw [← heq.theta_eq (4 * e), ← heq.blockOf_eq (4 * e) ha, ← heq.blockOf_eq _ hta]
    rw [← heq.edgeSignB_eq_of_no h₁ he_M (hno1 _ hbu_bs) (hno1 _ hbv_bs)]
    exact hcol e he1
  · rintro ⟨hno2, col, hcol⟩
    have hno1 := h_no.mpr hno2
    refine ⟨hno1, col, fun e he => ?_⟩
    have he2 : e ∈ P₂.compEdges r := h_ep.mem_iff.mp he
    have he_M : e ∈ P₁.M.edges := (List.mem_filter.mp he).1
    have hr_u : P₁.ReachV r (P₁.blockOf (4 * e)) := (reachVB_iff h₁ _ _).mp (List.mem_filter.mp he).2
    have hr_v : P₁.ReachV r (P₁.blockOf (P₁.M.theta (4 * e))) := hr_u.trans (ReachV.step he_M rfl rfl)
    have hbu_bs : P₁.blockOf (4 * e) ∈ P₁.compBlocks r := by
      unfold compBlocks; rw [List.mem_filter, reachVB_iff h₁]; exact ⟨hr_u.mem_right h₁, hr_u⟩
    have hbv_bs : P₁.blockOf (P₁.M.theta (4 * e)) ∈ P₁.compBlocks r := by
      unfold compBlocks; rw [List.mem_filter, reachVB_iff h₁]; exact ⟨hr_v.mem_right h₁, hr_v⟩
    have ha : 4 * e ∈ P₁.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he_M
    have hta := Premap.Valid.crosses_mem_theta ha
    rw [heq.edgeSignB_eq_of_no h₁ he_M (hno1 _ hbu_bs) (hno1 _ hbv_bs)]
    rw [heq.blockOf_eq (4 * e) ha, heq.blockOf_eq _ hta, heq.theta_eq (4 * e)]
    exact hcol e he2

theorem OriPackagedVEquiv.nullity_eq {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedVEquiv P₁ P₂) : P₁.nullity = P₂.nullity := by
  unfold nullity
  rw [heq.mEquiv.edges_perm.length_eq, heq.blockIds_perm.length_eq,
    (heq.compReps_perm h₁ h₂).length_eq]

/-! ### Canonical `ofPremap` construction -/

def dedupList : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.contains x then dedupList xs else x :: dedupList xs

theorem mem_dedupList (x : Nat) (l : List Nat) : x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a as ih =>
    unfold dedupList
    by_cases ha : as.contains a = true
    · rw [if_pos ha, ih]
      have ham := List.contains_iff_mem.mp ha
      constructor <;> intro hmem
      · exact List.mem_cons_of_mem a hmem
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ham
        · exact hmem
    · rw [if_neg ha]
      simp only [List.mem_cons, ih]

theorem dedupList_nodup (l : List Nat) : (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    unfold dedupList
    by_cases ha : as.contains a = true
    · rw [if_pos ha]; exact ih
    · rw [if_neg ha]
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih⟩
      exact ha (List.contains_iff_mem.mpr ((mem_dedupList a as).mp hmem))

theorem foldl_max_ge (xs : List Nat) (init x : Nat) (hx : x ∈ xs) :
    x ≤ xs.foldl max init := by
  have hge_init : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => intro a; exact Nat.le_refl a
    | cons y ys ih =>
      intro a; simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left a y) (ih (max a y))
  induction xs generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · exact Nat.le_trans (Nat.le_max_right init x) (hge_init ys (max init x))
    · exact ih (max init y) hys

def orbitMin (f : Nat → Nat) (xs : List Nat) (x : Nat) : Nat :=
  let m0 := xs.foldl max 0
  xs.foldl (fun m y => if sameOrbitB f xs x y then min m y else m) m0

theorem orbitMin_le {f fInv : Nat → Nat} {xs : List Nat} (h : PermOn xs f fInv)
    {x : Nat} (hx : x ∈ xs) : orbitMin f xs x ≤ x := by
  unfold orbitMin
  have hgen : ∀ (l : List Nat) (acc : Nat), x ∈ l →
      l.foldl (fun m y => if sameOrbitB f xs x y then min m y else m) acc ≤ x := by
    intro l acc hxl
    induction l generalizing acc with
    | nil => simp at hxl
    | cons z zs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hxl with rfl | hzs
      · have hrefl : sameOrbitB f xs x x = true := (h.sameOrbitB_iff hx).mpr (sameOrbit_refl f x)
        rw [if_pos hrefl]
        have hstep : ∀ (l2 : List Nat) (a : Nat),
            l2.foldl (fun m y => if sameOrbitB f xs x y then min m y else m) a ≤ a := by
          intro l2; induction l2 with
          | nil => intro a; exact Nat.le_refl a
          | cons w ws ih2 =>
            intro a; simp only [List.foldl_cons]
            by_cases hw : sameOrbitB f xs x w = true
            · rw [if_pos hw]; exact Nat.le_trans (ih2 _) (Nat.min_le_left a w)
            · rw [if_neg hw]; exact ih2 a
        exact Nat.le_trans (hstep zs _) (Nat.min_le_right _ x)
      · exact ih _ hzs
  exact hgen xs _ hx

theorem orbitMin_prop {f fInv : Nat → Nat} {xs : List Nat} (h : PermOn xs f fInv)
    {x : Nat} (hx : x ∈ xs) : orbitMin f xs x ∈ xs ∧ sameOrbit f x (orbitMin f xs x) := by
  unfold orbitMin
  let m0 := xs.foldl max 0
  have hgen : ∀ (l : List Nat) (acc : Nat),
      (∀ z ∈ l, z ∈ xs) →
      ((acc ∈ xs ∧ sameOrbit f x acc) ∨
        ((∃ y ∈ l, sameOrbitB f xs x y = true) ∧ (∀ y ∈ xs, sameOrbitB f xs x y = true → y ≤ acc))) →
      let res := l.foldl (fun m y => if sameOrbitB f xs x y then min m y else m) acc
      res ∈ xs ∧ sameOrbit f x res := by
    intro l
    induction l with
    | nil =>
      intro acc _ hinv
      rcases hinv with h1 | ⟨⟨y, hy, _⟩, _⟩
      · exact h1
      · simp at hy
    | cons z zs ih =>
      intro acc hsub hinv
      simp only [List.foldl_cons]
      have hz_xs : z ∈ xs := hsub z (by simp)
      have hzs_sub : ∀ w ∈ zs, w ∈ xs := fun w hw => hsub w (by simp [hw])
      by_cases hzb : sameOrbitB f xs x z = true
      · rw [if_pos hzb]
        have hz_so : sameOrbit f x z := (h.sameOrbitB_iff hx).mp hzb
        apply ih (min acc z) hzs_sub
        left
        rcases hinv with ⟨hacc_xs, hacc_so⟩ | ⟨_, hle⟩
        · by_cases hlt : acc ≤ z
          · rw [Nat.min_eq_left hlt]; exact ⟨hacc_xs, hacc_so⟩
          · rw [Nat.min_eq_right (Nat.le_of_not_le hlt)]; exact ⟨hz_xs, hz_so⟩
        · have hz_le : z ≤ acc := hle z hz_xs hzb
          rw [Nat.min_eq_right hz_le]
          exact ⟨hz_xs, hz_so⟩
      · rw [if_neg hzb]
        apply ih acc hzs_sub
        rcases hinv with h1 | ⟨⟨y, hy, hyb⟩, hle⟩
        · exact Or.inl h1
        · right
          refine ⟨?_, hle⟩
          rcases List.mem_cons.mp hy with rfl | hy_zs
          · exact absurd hyb hzb
          · exact ⟨y, hy_zs, hyb⟩
  apply hgen xs m0 (fun z hz => hz)
  right
  refine ⟨⟨x, hx, (h.sameOrbitB_iff hx).mpr (sameOrbit_refl f x)⟩, ?_⟩
  intro y hy _
  exact foldl_max_ge xs 0 y hy

theorem orbitMin_mem {f fInv : Nat → Nat} {xs : List Nat} (h : PermOn xs f fInv)
    {x : Nat} (hx : x ∈ xs) : orbitMin f xs x ∈ xs :=
  (orbitMin_prop h hx).1

theorem orbitMin_sameOrbit {f fInv : Nat → Nat} {xs : List Nat} (h : PermOn xs f fInv)
    {x : Nat} (hx : x ∈ xs) : sameOrbit f x (orbitMin f xs x) :=
  (orbitMin_prop h hx).2

theorem orbitMin_eq_of_sameOrbit {f fInv : Nat → Nat} {xs : List Nat} (h : PermOn xs f fInv)
    {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs) (hso : sameOrbit f x y) :
    orbitMin f xs x = orbitMin f xs y := by
  unfold orbitMin
  have hcongr : ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun m z => if sameOrbitB f xs x z then min m z else m) acc =
      l.foldl (fun m z => if sameOrbitB f xs y z then min m z else m) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons z zs ih =>
      intro acc
      simp only [List.foldl_cons]
      have hsb : sameOrbitB f xs x z = sameOrbitB f xs y z := by
        rw [Bool.eq_iff_iff, h.sameOrbitB_iff hx, h.sameOrbitB_iff hy]
        exact ⟨fun hxz => sameOrbit_trans f (h.sameOrbit_symm hx hso) hxz,
               fun hyz => sameOrbit_trans f hso hyz⟩
      rw [hsb]
      exact ih _
  exact hcongr xs _

def vRep (M : Premap) (x : Nat) : Nat :=
  min (orbitMin M.tau M.crosses x) (orbitMin M.tau M.crosses (M.sigma x))

def ofPremap (M : Premap) : OriPackagedV :=
  let mOff := 1 + M.crosses.foldl max 0
  let nonIso := dedupList (M.crosses.map (vRep M))
  let isoIds := (List.range M.emptyV).map (fun i => mOff + i)
  { M := M
    blockOf := vRep M
    isoBlocks := isoIds
    blockIds := nonIso ++ isoIds
    blockW := fun _ => 0
    blockNo := fun _ => false
    ePlus := fun x => decide (orbitMin M.tau M.crosses x < orbitMin M.tau M.crosses (M.sigma x)) }

theorem Valid.ofPremap {M : Premap} (h : M.Valid) : (ofPremap M).Valid := by
  let mOff := 1 + M.crosses.foldl max 0
  let nonIso := dedupList (M.crosses.map (vRep M))
  let isoIds := (List.range M.emptyV).map (fun i => mOff + i)
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change isoIds.length = M.emptyV
    simp [isoIds]
  · change (nonIso ++ isoIds).Nodup
    rw [List.nodup_append]
    refine ⟨dedupList_nodup _, ?_, ?_⟩
    · have hmap : ∀ {l : List Nat}, l.Nodup → (l.map (fun i => mOff + i)).Nodup := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          exact ⟨fun ⟨y, hy, he⟩ => hx ((by omega : y = x) ▸ hy), ih hxs⟩
      exact hmap List.nodup_range
    · intro a ha b hb heq
      rw [mem_dedupList, List.mem_map] at ha
      rcases ha with ⟨x, hx, rfl⟩
      rw [List.mem_map] at hb
      rcases hb with ⟨i, _, rfl⟩
      have hle1 : vRep M x ≤ x := Nat.le_trans (Nat.min_le_left _ _) (orbitMin_le h.tau_perm hx)
      have hle2 : x ≤ M.crosses.foldl max 0 := foldl_max_ge M.crosses 0 x hx
      dsimp only [mOff] at heq
      omega
  · intro x hx
    change vRep M x ∈ nonIso ++ isoIds
    rw [List.mem_append]; left
    rw [mem_dedupList, List.mem_map]
    exact ⟨x, hx, rfl⟩
  · intro b hb
    change b ∈ nonIso ++ isoIds
    rw [List.mem_append]; right; exact hb
  · intro x hx
    change vRep M (M.tau x) = vRep M x
    have hx_sig : M.sigma x ∈ M.crosses := Premap.Valid.crosses_mem_sigma hx
    have htx : M.tau x ∈ M.crosses := h.tau_perm.mem_f x hx
    have hstx : M.sigma (M.tau x) ∈ M.crosses := Premap.Valid.crosses_mem_sigma htx
    have h1 : orbitMin M.tau M.crosses (M.tau x) = orbitMin M.tau M.crosses x :=
      orbitMin_eq_of_sameOrbit h.tau_perm htx hx (h.tau_perm.sameOrbit_symm hx ⟨1, rfl⟩)
    have h2 : orbitMin M.tau M.crosses (M.sigma (M.tau x)) = orbitMin M.tau M.crosses (M.sigma x) := by
      have hts := h.tau_sigma (M.tau x) htx
      rw [h.tau_perm.left_inv x hx] at hts
      exact orbitMin_eq_of_sameOrbit h.tau_perm hstx hx_sig ⟨1, hts⟩
    unfold vRep; rw [h1, h2]
  · intro x hx
    change vRep M (M.sigma x) = vRep M x
    unfold vRep; rw [M.sigma_invol x, Nat.min_comm]
  · intro x hx _
    change decide (orbitMin M.tau M.crosses (M.tau x) < orbitMin M.tau M.crosses (M.sigma (M.tau x))) =
        decide (orbitMin M.tau M.crosses x < orbitMin M.tau M.crosses (M.sigma x))
    have hx_sig : M.sigma x ∈ M.crosses := Premap.Valid.crosses_mem_sigma hx
    have htx : M.tau x ∈ M.crosses := h.tau_perm.mem_f x hx
    have hstx : M.sigma (M.tau x) ∈ M.crosses := Premap.Valid.crosses_mem_sigma htx
    have h1 : orbitMin M.tau M.crosses (M.tau x) = orbitMin M.tau M.crosses x :=
      orbitMin_eq_of_sameOrbit h.tau_perm htx hx (h.tau_perm.sameOrbit_symm hx ⟨1, rfl⟩)
    have h2 : orbitMin M.tau M.crosses (M.sigma (M.tau x)) = orbitMin M.tau M.crosses (M.sigma x) := by
      have hts := h.tau_sigma (M.tau x) htx
      rw [h.tau_perm.left_inv x hx] at hts
      exact orbitMin_eq_of_sameOrbit h.tau_perm hstx hx_sig ⟨1, hts⟩
    rw [h1, h2]
  · intro x hx _
    change decide (orbitMin M.tau M.crosses (M.sigma x) < orbitMin M.tau M.crosses (M.sigma (M.sigma x))) =
        !decide (orbitMin M.tau M.crosses x < orbitMin M.tau M.crosses (M.sigma x))
    rw [M.sigma_invol x]
    have hx_sig : M.sigma x ∈ M.crosses := Premap.Valid.crosses_mem_sigma hx
    have hne : orbitMin M.tau M.crosses x ≠ orbitMin M.tau M.crosses (M.sigma x) := fun heq => by
      have h1 := orbitMin_sameOrbit h.tau_perm hx
      have h2 := orbitMin_sameOrbit h.tau_perm hx_sig
      rw [heq] at h1
      exact h.tau_disjoint_sigma x hx (sameOrbit_trans M.tau h1 (h.tau_perm.sameOrbit_symm hx_sig h2))
    by_cases hlt : orbitMin M.tau M.crosses x < orbitMin M.tau M.crosses (M.sigma x)
    · have hngt : ¬(orbitMin M.tau M.crosses (M.sigma x) < orbitMin M.tau M.crosses x) := by omega
      simp [hlt, hngt]
    · have hgt : orbitMin M.tau M.crosses (M.sigma x) < orbitMin M.tau M.crosses x := by omega
      simp [hlt, hgt]

/-! ### Contraction Component Invariance -/

theorem emptyBySkip_xs_irrel (f : Nat → Nat) (xs₁ xs₂ ss : List Nat) :
    emptyBySkip f xs₁ ss = emptyBySkip f xs₂ ss := by
  induction ss generalizing f xs₁ xs₂ with
  | nil => rfl
  | cons s ss ih =>
    simp only [emptyBySkip]
    rw [ih (skip1 f s) (xs₁.erase s) (xs₂.erase s)]

theorem contract_theta (M : Premap) (e x : Nat) : (M.contract e).theta x = M.theta x := by
  have h_ori : (M.contract e).oriDual = M.oriDual := by
    unfold Premap.contract Premap.dual Premap.delete; simp
  unfold Premap.theta; rw [h_ori]

theorem tauInv_eq_of_tau_eq {M₁ M₂ : Premap} (h₁ : M₁.Valid) (h₂ : M₂.Valid)
    (hperm : M₁.edges.Perm M₂.edges) (htau : ∀ x ∈ M₁.crosses, M₁.tau x = M₂.tau x) :
    ∀ x ∈ M₁.crosses, M₁.tauInv x = M₂.tauInv x := by
  have hcr : M₁.crosses.Perm M₂.crosses := activeCrosses_perm_of_perm hperm
  exact PermOn.inv_eq_of_eq h₁.tau_perm h₂.tau_perm hcr htau

theorem exists_min_in_list (p : Nat → Bool) (l : List Nat) :
    (∃ x ∈ l, p x = true) → ∃ r ∈ l, p r = true ∧ ∀ z ∈ l, p z = true → r ≤ z := by
  induction l with
  | nil => rintro ⟨x, hx, _⟩; simp at hx
  | cons a as ih =>
    rintro ⟨x, hx, hpx⟩
    by_cases hpa : p a = true
    · by_cases has : ∃ z ∈ as, p z = true
      · rcases ih has with ⟨r0, hr0_as, hpr0, hmin0⟩
        by_cases har : a ≤ r0
        · refine ⟨a, by simp, hpa, fun z hz hpz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz_as
          · exact Nat.le_refl _
          · exact Nat.le_trans har (hmin0 z hz_as hpz)
        · refine ⟨r0, by simp [hr0_as], hpr0, fun z hz hpz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz_as
          · omega
          · exact hmin0 z hz_as hpz
      · refine ⟨a, by simp, hpa, fun z hz hpz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz_as
        · exact Nat.le_refl _
        · exact absurd ⟨z, hz_as, hpz⟩ has
    · rcases List.mem_cons.mp hx with rfl | hx_as
      · exact absurd hpx hpa
      · rcases ih ⟨x, hx_as, hpx⟩ with ⟨r0, hr0_as, hpr0, hmin0⟩
        refine ⟨r0, by simp [hr0_as], hpr0, fun z hz hpz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz_as
        · exact absurd hpz hpa
        · exact hmin0 z hz_as hpz

theorem mem_compReps_iff {P : OriPackagedV} (h : P.Valid) {r : Nat} :
    r ∈ P.compReps ↔ r ∈ P.blockIds ∧ ∀ b' ∈ P.blockIds, ReachV P b' r → r ≤ b' := by
  unfold compReps
  rw [List.mem_filter]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨hr, hall⟩
    refine ⟨hr, fun b' hb' hrb => ?_⟩
    rcases hall b' hb' with hfalse | hle
    · rw [(reachVB_iff h _ _).mpr hrb] at hfalse; simp at hfalse
    · exact hle
  · rintro ⟨hr, hall⟩
    refine ⟨hr, fun b' hb' => ?_⟩
    by_cases hrb : ReachV P b' r
    · right; exact hall b' hb' hrb
    · left; by_cases hrv : reachVB P b' r = true
      · exact absurd ((reachVB_iff h _ _).mp hrv) hrb
      · exact Bool.eq_false_iff.mpr hrv

theorem compReps_nodup {P : OriPackagedV} (h : P.Valid) : P.compReps.Nodup :=
  h.blockIdsNodup.sublist List.filter_sublist

theorem exists_compRep_of_mem {P : OriPackagedV} (h : P.Valid) {b : Nat} (hb : b ∈ P.blockIds) :
    ∃ r ∈ P.compReps, ReachV P r b := by
  have hex : ∃ x ∈ P.blockIds, reachVB P x b = true :=
    ⟨b, hb, (reachVB_iff h _ _).mpr (ReachV.refl hb)⟩
  rcases exists_min_in_list (fun x => reachVB P x b) P.blockIds hex with ⟨r, hr, hrb, hmin⟩
  have hr_reach : ReachV P r b := (reachVB_iff h _ _).mp hrb
  refine ⟨r, (mem_compReps_iff h).mpr ⟨hr, fun b' hb' hbr => ?_⟩, hr_reach⟩
  have hbb : reachVB P b' b = true := (reachVB_iff h _ _).mpr (hbr.trans hr_reach)
  exact hmin b' hb' hbb

def cMap (P : OriPackagedV) (e b : Nat) : Nat :=
  let bu := P.blockOf (4 * e)
  let bv := P.blockOf (P.M.theta (4 * e))
  if bu == bv then b else if b == max bu bv then min bu bv else b

theorem contract_blockOf_eq (P : OriPackagedV) (e x : Nat) :
    (P.contract e).blockOf x = P.cMap e (P.blockOf x) := by
  unfold contract cMap; dsimp only
  by_cases hsame : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true
  · simp [hsame]
  · simp [hsame]

theorem cMap_bu_eq_bv (P : OriPackagedV) (e : Nat) :
    P.cMap e (P.blockOf (4 * e)) = P.cMap e (P.blockOf (P.M.theta (4 * e))) := by
  unfold cMap; dsimp only
  by_cases hsame : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true
  · have heq : P.blockOf (4 * e) = P.blockOf (P.M.theta (4 * e)) := beq_iff_eq.mp hsame
    simp [hsame, heq]
  · have hne : P.blockOf (4 * e) ≠ P.blockOf (P.M.theta (4 * e)) := fun he => hsame (beq_iff_eq.mpr he)
    simp only [hsame, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    by_cases hle : P.blockOf (4 * e) ≤ P.blockOf (P.M.theta (4 * e))
    · have h1 : max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) = P.blockOf (P.M.theta (4 * e)) := by omega
      have h2 : min (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) = P.blockOf (4 * e) := by omega
      rw [h1, h2]
      simp [hne]
    · have h1 : max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) = P.blockOf (4 * e) := by omega
      have h2 : min (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) = P.blockOf (P.M.theta (4 * e)) := by omega
      rw [h1, h2]
      simp [hne.symm]

theorem contract_blockIds_subset {P : OriPackagedV} (e b : Nat)
    (hb : b ∈ (P.contract e).blockIds) : b ∈ P.blockIds := by
  unfold contract at hb; dsimp only at hb
  by_cases hsame : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true
  · simp [hsame] at hb; exact hb
  · simp [hsame] at hb; exact List.mem_of_mem_erase hb

theorem cMap_eq_self_of_mem_contract {P : OriPackagedV} (h : P.Valid) (e b : Nat)
    (hb : b ∈ (P.contract e).blockIds) : P.cMap e b = b := by
  unfold cMap; dsimp only
  by_cases hsame : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true
  · simp [hsame]
  · unfold contract at hb; dsimp only at hb
    simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hb
    have hne : b ≠ max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) := fun heq => by
      rw [heq] at hb
      exact h.blockIdsNodup.not_mem_erase hb
    simp [hsame, hne]

theorem cMap_mem_contract {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {b : Nat} (hb : b ∈ P.blockIds) : P.cMap e b ∈ (P.contract e).blockIds := by
  have ha : 4 * e ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
  have hbu : P.blockOf (4 * e) ∈ P.blockIds := h.blockOfMem _ ha
  have hbv : P.blockOf (P.M.theta (4 * e)) ∈ P.blockIds := h.blockOfMem _ (Premap.Valid.crosses_mem_theta ha)
  unfold contract cMap; dsimp only
  by_cases hsame : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true
  · simp [hsame, hb]
  · have hne : P.blockOf (4 * e) ≠ P.blockOf (P.M.theta (4 * e)) := fun heq => hsame (beq_iff_eq.mpr heq)
    simp only [hsame, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    by_cases hdrop : b = max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e)))
    · rw [if_pos hdrop]
      have hmin_ne : min (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) ≠
          max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) := by omega
      have hmin_mem : min (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) ∈ P.blockIds := by
        by_cases hle : P.blockOf (4 * e) ≤ P.blockOf (P.M.theta (4 * e))
        · rw [Nat.min_eq_left hle]; exact hbu
        · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; exact hbv
      exact (List.mem_erase_of_ne hmin_ne).mpr hmin_mem
    · rw [if_neg hdrop]
      exact (List.mem_erase_of_ne hdrop).mpr hb

theorem reachV_self_cMap {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {b : Nat} (hb : b ∈ P.blockIds) : ReachV P (P.cMap e b) b := by
  unfold cMap; dsimp only
  by_cases hsame : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true
  · simp only [hsame, ↓reduceIte]; exact ReachV.refl hb
  · simp only [hsame, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    by_cases hdrop : b = max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e)))
    · rw [if_pos hdrop]
      by_cases hle : P.blockOf (4 * e) ≤ P.blockOf (P.M.theta (4 * e))
      · have h1 : min (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) = P.blockOf (4 * e) := by omega
        have h2 : max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) = P.blockOf (P.M.theta (4 * e)) := by omega
        rw [h1, hdrop, h2]
        exact ReachV.step he rfl rfl
      · have h1 : min (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) = P.blockOf (P.M.theta (4 * e)) := by omega
        have h2 : max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) = P.blockOf (4 * e) := by omega
        rw [h1, hdrop, h2]
        exact ReachV.symm (ReachV.step he rfl rfl)
    · rw [if_neg hdrop]; exact ReachV.refl hb

theorem contract_reachV_of_reachV {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {b₁ b₂ : Nat} (hr : ReachV P b₁ b₂) :
    ReachV (P.contract e) (P.cMap e b₁) (P.cMap e b₂) := by
  induction hr with
  | refl hb => exact ReachV.refl (cMap_mem_contract h he hb)
  | @step u v f hf hu hv =>
    by_cases hfe : f = e
    · subst hfe
      have heq : P.cMap f u = P.cMap f v := by
        rw [← hu, ← hv]; exact cMap_bu_eq_bv P f
      rw [heq]
      have ha : 4 * f ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf
      exact ReachV.refl (cMap_mem_contract h hf (hv ▸ h.blockOfMem _ (Premap.Valid.crosses_mem_theta ha)))
    · have hf_c : f ∈ (P.contract e).M.edges := by
        rw [contract_M]
        change f ∈ P.M.edges.erase e
        exact (List.mem_erase_of_ne hfe).mpr hf
      have h1 : (P.contract e).blockOf (4 * f) = P.cMap e u := by
        rw [contract_blockOf_eq, hu]
      have h2 : (P.contract e).blockOf ((P.contract e).M.theta (4 * f)) = P.cMap e v := by
        rw [contract_M, contract_theta, contract_blockOf_eq, hv]
      exact ReachV.step hf_c h1 h2
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem reachV_of_contract_reachV {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {b₁ b₂ : Nat} (hr : ReachV (P.contract e) b₁ b₂) : ReachV P b₁ b₂ := by
  induction hr with
  | refl hb => exact ReachV.refl (contract_blockIds_subset e _ hb)
  | @step u v f hf hu hv =>
    have hf_P : f ∈ P.M.edges := by
      rw [contract_M] at hf
      change f ∈ P.M.edges.erase e at hf
      exact List.mem_of_mem_erase hf
    have ha : 4 * f ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf_P
    have hbu_mem : P.blockOf (4 * f) ∈ P.blockIds := h.blockOfMem _ ha
    have hbv_mem : P.blockOf (P.M.theta (4 * f)) ∈ P.blockIds :=
      h.blockOfMem _ (Premap.Valid.crosses_mem_theta ha)
    have h1 : u = P.cMap e (P.blockOf (4 * f)) := by rw [← hu, contract_blockOf_eq]
    have h2 : v = P.cMap e (P.blockOf (P.M.theta (4 * f))) := by
      rw [← hv, contract_M, contract_blockOf_eq, contract_theta]
    have hr1 : ReachV P u (P.blockOf (4 * f)) := h1 ▸ reachV_self_cMap h he hbu_mem
    have hr2 : ReachV P (P.blockOf (4 * f)) (P.blockOf (P.M.theta (4 * f))) := ReachV.step hf_P rfl rfl
    have hr3 : ReachV P (P.blockOf (P.M.theta (4 * f))) v :=
      ReachV.symm (h2 ▸ reachV_self_cMap h he hbv_mem)
    exact (hr1.trans hr2).trans hr3
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem contract_reachV_iff {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {r b : Nat} (hr : r ∈ (P.contract e).blockIds) (hb : b ∈ P.blockIds) :
    ReachV (P.contract e) r (P.cMap e b) ↔ ReachV P r b := by
  constructor
  · intro hrc
    have hrP := reachV_of_contract_reachV h he hrc
    exact hrP.trans (reachV_self_cMap h he hb)
  · intro hrP
    have hc := contract_reachV_of_reachV h he hrP
    rwa [cMap_eq_self_of_mem_contract h e r hr] at hc

theorem contract_reachV_iff_same {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {r b : Nat} (hr : r ∈ (P.contract e).blockIds) (hb : b ∈ (P.contract e).blockIds) :
    ReachV (P.contract e) r b ↔ ReachV P r b := by
  have hbP := contract_blockIds_subset e b hb
  have h1 := contract_reachV_iff h he hr hbP
  rwa [cMap_eq_self_of_mem_contract h e b hb] at h1

theorem compReps_sub_contract_blockIds {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {r : Nat} (hr : r ∈ P.compReps) : r ∈ (P.contract e).blockIds := by
  rcases (mem_compReps_iff h).mp hr with ⟨hr_ids, hmin⟩
  unfold contract; dsimp only
  by_cases hsame : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true
  · simp [hsame, hr_ids]
  · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
    have ha : 4 * e ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
    have hbu_ids : P.blockOf (4 * e) ∈ P.blockIds := h.blockOfMem _ ha
    have hbv_ids : P.blockOf (P.M.theta (4 * e)) ∈ P.blockIds :=
      h.blockOfMem _ (Premap.Valid.crosses_mem_theta ha)
    have hne_uv : P.blockOf (4 * e) ≠ P.blockOf (P.M.theta (4 * e)) := fun heq => hsame (beq_iff_eq.mpr heq)
    have hne_r : r ≠ max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) := by
      intro heq
      by_cases hle : P.blockOf (4 * e) ≤ P.blockOf (P.M.theta (4 * e))
      · have hmax : max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) = P.blockOf (P.M.theta (4 * e)) := by omega
        rw [hmax] at heq; subst heq
        have hle2 := hmin _ hbu_ids (ReachV.step he rfl rfl)
        omega
      · have hmax : max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) = P.blockOf (4 * e) := by omega
        rw [hmax] at heq; subst heq
        have hle2 := hmin _ hbv_ids (ReachV.symm (ReachV.step he rfl rfl))
        omega
    exact (List.mem_erase_of_ne hne_r).mpr hr_ids

theorem contract_compReps_perm {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges) :
    (P.contract e).compReps.Perm P.compReps := by
  have hc := h.contract he
  apply nodup_perm_of_mem_iff _ _ (compReps_nodup hc) (compReps_nodup h)
  intro r
  rw [mem_compReps_iff hc, mem_compReps_iff h]
  constructor
  · rintro ⟨hr_c, hmin_c⟩
    refine ⟨contract_blockIds_subset e r hr_c, fun b' hb' hbr => ?_⟩
    have hcm := (contract_reachV_iff h he hr_c hb').mpr (ReachV.symm hbr)
    have hle := hmin_c _ (cMap_mem_contract h he hb') (ReachV.symm hcm)
    unfold cMap at hle; dsimp only at hle
    by_cases hsame : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true
    · simp [hsame] at hle; exact hle
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hle
      by_cases hdrop : b' = max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e)))
      · rw [if_pos hdrop] at hle
        rw [hdrop]; omega
      · rw [if_neg hdrop] at hle; exact hle
  · rintro ⟨hr_P, hmin_P⟩
    have hr_c : r ∈ (P.contract e).blockIds :=
      compReps_sub_contract_blockIds h he ((mem_compReps_iff h).mpr ⟨hr_P, hmin_P⟩)
    refine ⟨hr_c, fun b' hb' hbr => ?_⟩
    exact hmin_P b' (contract_blockIds_subset e b' hb') (reachV_of_contract_reachV h he hbr)

theorem contract_compBlocks_same_perm {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    (hsame : P.blockOf (4 * e) = P.blockOf (P.M.theta (4 * e))) {r : Nat} (hr : r ∈ P.compReps) :
    ((P.contract e).compBlocks r).Perm (P.compBlocks r) := by
  have hc := h.contract he
  have hr_c : r ∈ (P.contract e).blockIds := compReps_sub_contract_blockIds h he hr
  have hnd1 : ((P.contract e).compBlocks r).Nodup := hc.blockIdsNodup.sublist List.filter_sublist
  have hnd2 : (P.compBlocks r).Nodup := h.blockIdsNodup.sublist List.filter_sublist
  apply nodup_perm_of_mem_iff _ _ hnd1 hnd2
  intro b
  unfold compBlocks
  rw [List.mem_filter, List.mem_filter, reachVB_iff hc, reachVB_iff h]
  have hids : (P.contract e).blockIds = P.blockIds := by
    unfold contract; dsimp only; simp [beq_iff_eq.mpr hsame]
  constructor
  · rintro ⟨hb_c, hrc⟩
    exact ⟨hids ▸ hb_c, (contract_reachV_iff_same h he hr_c hb_c).mp hrc⟩
  · rintro ⟨hb_P, hrP⟩
    have hb_c : b ∈ (P.contract e).blockIds := hids ▸ hb_P
    exact ⟨hb_c, (contract_reachV_iff_same h he hr_c hb_c).mpr hrP⟩

theorem contract_compBlocks_diff_other_perm {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    (hdiff : P.blockOf (4 * e) ≠ P.blockOf (P.M.theta (4 * e)))
    {r : Nat} (hr : r ∈ P.compReps) (hnot : ¬ ReachV P r (P.blockOf (4 * e))) :
    ((P.contract e).compBlocks r).Perm (P.compBlocks r) := by
  have hc := h.contract he
  have hr_c : r ∈ (P.contract e).blockIds := compReps_sub_contract_blockIds h he hr
  have hnd1 : ((P.contract e).compBlocks r).Nodup := hc.blockIdsNodup.sublist List.filter_sublist
  have hnd2 : (P.compBlocks r).Nodup := h.blockIdsNodup.sublist List.filter_sublist
  apply nodup_perm_of_mem_iff _ _ hnd1 hnd2
  intro b
  unfold compBlocks
  rw [List.mem_filter, List.mem_filter, reachVB_iff hc, reachVB_iff h]
  constructor
  · rintro ⟨hb_c, hrc⟩
    exact ⟨contract_blockIds_subset e b hb_c, (contract_reachV_iff_same h he hr_c hb_c).mp hrc⟩
  · rintro ⟨hb_P, hrP⟩
    have hdrop_reach : ReachV P (P.blockOf (4 * e)) (max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e)))) := by
      by_cases hle : P.blockOf (4 * e) ≤ P.blockOf (P.M.theta (4 * e))
      · rw [Nat.max_eq_right hle]; exact ReachV.step he rfl rfl
      · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]
        have ha : 4 * e ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
        exact ReachV.refl (h.blockOfMem _ ha)
    have hne_drop : b ≠ max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) := fun heq => by
      subst heq; exact hnot (hrP.trans (ReachV.symm hdrop_reach))
    have hb_c : b ∈ (P.contract e).blockIds := by
      unfold contract; dsimp only
      have hb_ne : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = false :=
        Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hdiff)
      rw [hb_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (List.mem_erase_of_ne hne_drop).mpr hb_P
    exact ⟨hb_c, (contract_reachV_iff_same h he hr_c hb_c).mpr hrP⟩

theorem contract_compBlocks_diff_hit_perm {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    (hdiff : P.blockOf (4 * e) ≠ P.blockOf (P.M.theta (4 * e)))
    {r : Nat} (hr : r ∈ P.compReps) (hhit : ReachV P r (P.blockOf (4 * e))) :
    (max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) :: (P.contract e).compBlocks r).Perm (P.compBlocks r) := by
  have hc := h.contract he
  have hr_c : r ∈ (P.contract e).blockIds := compReps_sub_contract_blockIds h he hr
  let drop := max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e)))
  have hdrop_nin : drop ∉ (P.contract e).compBlocks r := fun hmem => by
    unfold compBlocks at hmem; rw [List.mem_filter] at hmem
    unfold contract at hmem; dsimp only at hmem
    have hb_ne : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = false :=
      Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hdiff)
    rw [hb_ne] at hmem; simp only [Bool.false_eq_true, ↓reduceIte] at hmem
    exact h.blockIdsNodup.not_mem_erase hmem.1
  have hnd1 : (drop :: (P.contract e).compBlocks r).Nodup :=
    List.nodup_cons.mpr ⟨hdrop_nin, hc.blockIdsNodup.sublist List.filter_sublist⟩
  have hnd2 : (P.compBlocks r).Nodup := h.blockIdsNodup.sublist List.filter_sublist
  apply nodup_perm_of_mem_iff _ _ hnd1 hnd2
  intro b
  rw [List.mem_cons]
  unfold compBlocks
  rw [List.mem_filter, List.mem_filter, reachVB_iff hc, reachVB_iff h]
  have ha : 4 * e ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
  have hbu_ids : P.blockOf (4 * e) ∈ P.blockIds := h.blockOfMem _ ha
  have hbv_ids : P.blockOf (P.M.theta (4 * e)) ∈ P.blockIds :=
    h.blockOfMem _ (Premap.Valid.crosses_mem_theta ha)
  have hdrop_reach : ReachV P r drop := by
    dsimp only [drop]
    by_cases hle : P.blockOf (4 * e) ≤ P.blockOf (P.M.theta (4 * e))
    · rw [Nat.max_eq_right hle]; exact hhit.trans (ReachV.step he rfl rfl)
    · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]; exact hhit
  constructor
  · rintro (rfl | ⟨hb_c, hrc⟩)
    · exact ⟨hdrop_reach.mem_right h, hdrop_reach⟩
    · exact ⟨contract_blockIds_subset e b hb_c, (contract_reachV_iff_same h he hr_c hb_c).mp hrc⟩
  · rintro ⟨hb_P, hrP⟩
    by_cases hbd : b = drop
    · exact Or.inl hbd
    · right
      have hb_c : b ∈ (P.contract e).blockIds := by
        unfold contract; dsimp only
        have hb_ne : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = false :=
          Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hdiff)
        rw [hb_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (List.mem_erase_of_ne hbd).mpr hb_P
      exact ⟨hb_c, (contract_reachV_iff_same h he hr_c hb_c).mpr hrP⟩

theorem contract_compEdges_perm {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {r : Nat} (hr : r ∈ P.compReps) :
    ((P.contract e).compEdges r).Perm ((P.compEdges r).erase e) := by
  have hc := h.contract he
  have hr_c : r ∈ (P.contract e).blockIds := compReps_sub_contract_blockIds h he hr
  have hnd1 : ((P.contract e).compEdges r).Nodup := hc.mValid.edges_nodup.sublist List.filter_sublist
  have hnd2 : ((P.compEdges r).erase e).Nodup :=
    (h.mValid.edges_nodup.sublist List.filter_sublist).erase e
  apply nodup_perm_of_mem_iff _ _ hnd1 hnd2
  intro f
  unfold compEdges
  by_cases hfe : f = e
  · subst hfe
    constructor
    · intro hf_c
      rw [List.mem_filter, contract_M] at hf_c
      exact absurd (show f ∈ P.M.edges.erase f from hf_c.1) h.mValid.edges_nodup.not_mem_erase
    · intro hf_er
      exact absurd hf_er (h.mValid.edges_nodup.sublist List.filter_sublist).not_mem_erase
  · rw [List.mem_filter, List.mem_erase_of_ne hfe, List.mem_filter]
    rw [reachVB_iff hc, reachVB_iff h, contract_M]
    change (f ∈ P.M.edges.erase e ∧ ReachV (P.contract e) r ((P.contract e).blockOf (4 * f))) ↔
      (f ∈ P.M.edges ∧ ReachV P r (P.blockOf (4 * f)))
    rw [List.mem_erase_of_ne hfe]
    constructor
    · rintro ⟨hf_M, hrc⟩
      have ha_f : 4 * f ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf_M
      rw [contract_blockOf_eq] at hrc
      exact ⟨hf_M, (contract_reachV_iff h he hr_c (h.blockOfMem _ ha_f)).mp hrc⟩
    · rintro ⟨hf_M, hrP⟩
      have ha_f : 4 * f ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf_M
      rw [contract_blockOf_eq]
      exact ⟨hf_M, (contract_reachV_iff h he hr_c (h.blockOfMem _ ha_f)).mpr hrP⟩

theorem contract_compW_eq {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {r : Nat} (hr : r ∈ P.compReps) :
    (P.contract e).compW r =
      if P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e)) && reachVB P r (P.blockOf (4 * e))
      then P.compW r + 1 else P.compW r := by
  have hr_P : r ∈ P.blockIds := ((mem_compReps_iff h).mp hr).1
  by_cases hsame : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true
  · have hsame_eq : P.blockOf (4 * e) = P.blockOf (P.M.theta (4 * e)) := beq_iff_eq.mp hsame
    have hperm := contract_compBlocks_same_perm h he hsame_eq hr
    have hbw : ∀ b, (P.contract e).blockW b =
        if b == P.blockOf (4 * e) then P.blockW (P.blockOf (4 * e)) + 1 else P.blockW b := fun b => by
      unfold contract; dsimp only; simp [hsame]
    by_cases hhit : reachVB P r (P.blockOf (4 * e)) = true
    · simp only [hsame, hhit, Bool.and_self, ↓reduceIte]
      have hhit_r : ReachV P r (P.blockOf (4 * e)) := (reachVB_iff h _ _).mp hhit
      have hbu_mem : P.blockOf (4 * e) ∈ P.compBlocks r := by
        unfold compBlocks; rw [List.mem_filter]; exact ⟨hhit_r.mem_right h, hhit⟩
      have hperm2 := hperm.trans (List.perm_cons_erase hbu_mem)
      unfold compW
      rw [foldl_add_perm hperm2]
      have hnd_cb : (P.compBlocks r).Nodup := h.blockIdsNodup.sublist List.filter_sublist
      have hbu_nin : P.blockOf (4 * e) ∉ (P.compBlocks r).erase (P.blockOf (4 * e)) :=
        hnd_cb.not_mem_erase
      have hc1 : ((P.compBlocks r).erase (P.blockOf (4 * e))).foldl
          (fun acc b => acc + (P.contract e).blockW b) (0 + (P.contract e).blockW (P.blockOf (4 * e))) =
          ((P.compBlocks r).erase (P.blockOf (4 * e))).foldl
          (fun acc b => acc + P.blockW b) (0 + (P.blockW (P.blockOf (4 * e)) + 1)) := by
        rw [hbw (P.blockOf (4 * e)), beq_self_eq_true, if_pos rfl]
        apply foldl_add_congr
        intro b hb
        have hne : b ≠ P.blockOf (4 * e) := fun heq => hbu_nin (heq ▸ hb)
        rw [hbw b, Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne)]
        rfl
      have hc2 : (P.compBlocks r).foldl (fun acc b => acc + P.blockW b) 0 =
          ((P.compBlocks r).erase (P.blockOf (4 * e))).foldl (fun acc b => acc + P.blockW b)
            (0 + P.blockW (P.blockOf (4 * e))) := by
        rw [foldl_add_perm (List.perm_cons_erase hbu_mem)]
        rfl
      simp only [List.foldl_cons] at *
      rw [hc1, hc2]
      have ha1 := foldl_add_init P.blockW ((P.compBlocks r).erase (P.blockOf (4 * e))) 1 (0 + P.blockW (P.blockOf (4 * e)))
      have ha2 : 0 + (P.blockW (P.blockOf (4 * e)) + 1) = 1 + (0 + P.blockW (P.blockOf (4 * e))) := by omega
      rw [ha2, ha1]; omega
    · have hhit_f : reachVB P r (P.blockOf (4 * e)) = false := Bool.eq_false_iff.mpr hhit
      simp only [hsame, hhit_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hbu_nin : P.blockOf (4 * e) ∉ P.compBlocks r := fun hmem => by
        unfold compBlocks at hmem; rw [List.mem_filter] at hmem
        exact absurd hmem.2 hhit
      unfold compW
      rw [foldl_add_perm hperm]
      apply foldl_add_congr
      intro b hb
      have hne : b ≠ P.blockOf (4 * e) := fun heq => hbu_nin (heq ▸ hb)
      rw [hbw b, Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne)]
      rfl
  · have hdiff : P.blockOf (4 * e) ≠ P.blockOf (P.M.theta (4 * e)) := fun heq => hsame (beq_iff_eq.mpr heq)
    have hsame_f : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = false := Bool.eq_false_iff.mpr hsame
    simp only [hsame_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hbw : ∀ b, (P.contract e).blockW b =
        if b == min (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) then
          P.blockW (P.blockOf (4 * e)) + P.blockW (P.blockOf (P.M.theta (4 * e)))
        else P.blockW b := fun b => by
      unfold contract; dsimp only; simp [hsame_f]
    by_cases hhit : ReachV P r (P.blockOf (4 * e))
    · have hperm := contract_compBlocks_diff_hit_perm h he hdiff hr hhit
      let keep := min (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e)))
      let drop := max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e)))
      have ha : 4 * e ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
      have hbu_mem : P.blockOf (4 * e) ∈ P.blockIds := h.blockOfMem _ ha
      have hbv_mem : P.blockOf (P.M.theta (4 * e)) ∈ P.blockIds :=
        h.blockOfMem _ (Premap.Valid.crosses_mem_theta ha)
      have hkeep_reach : ReachV P r keep := by
        dsimp only [keep]
        by_cases hle : P.blockOf (4 * e) ≤ P.blockOf (P.M.theta (4 * e))
        · rw [Nat.min_eq_left hle]; exact hhit
        · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; exact hhit.trans (ReachV.step he rfl rfl)
      have hkeep_c : keep ∈ (P.contract e).blockIds := by
        unfold contract; dsimp only; rw [hsame_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hne_kd : keep ≠ drop := by dsimp only [keep, drop]; omega
        refine (List.mem_erase_of_ne hne_kd).mpr ?_
        by_cases hle : P.blockOf (4 * e) ≤ P.blockOf (P.M.theta (4 * e))
        · dsimp only [keep]; rw [Nat.min_eq_left hle]; exact hbu_mem
        · dsimp only [keep]; rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; exact hbv_mem
      have hr_c : r ∈ (P.contract e).blockIds := compReps_sub_contract_blockIds h he hr
      have hkeep_cb : keep ∈ (P.contract e).compBlocks r := by
        unfold compBlocks; rw [List.mem_filter, reachVB_iff (h.contract he)]
        exact ⟨hkeep_c, (contract_reachV_iff_same h he hr_c hkeep_c).mpr hkeep_reach⟩
      have hperm_c := List.perm_cons_erase hkeep_cb
      have hperm_P := hperm.symm.trans (List.Perm.cons drop hperm_c)
      unfold compW
      rw [foldl_add_perm hperm_c, foldl_add_perm hperm_P]
      simp only [List.foldl_cons]
      have hnd_c : ((P.contract e).compBlocks r).Nodup :=
        (h.contract he).blockIdsNodup.sublist List.filter_sublist
      have hkeep_nin : keep ∉ ((P.contract e).compBlocks r).erase keep := hnd_c.not_mem_erase
      have hcongr : ∀ acc,
          (((P.contract e).compBlocks r).erase keep).foldl (fun a b => a + (P.contract e).blockW b) acc =
          (((P.contract e).compBlocks r).erase keep).foldl (fun a b => a + P.blockW b) acc := fun acc =>
        foldl_add_congr (fun b hb => by
          have hne : b ≠ keep := fun heq => hkeep_nin (heq ▸ hb)
          rw [hbw b, Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne)]; rfl) acc
      have hsum_kd : P.blockW drop + P.blockW keep =
          P.blockW (P.blockOf (4 * e)) + P.blockW (P.blockOf (P.M.theta (4 * e))) := by
        dsimp only [keep, drop]
        by_cases hle : P.blockOf (4 * e) ≤ P.blockOf (P.M.theta (4 * e))
        · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; omega
        · rw [Nat.min_eq_right (Nat.le_of_not_le hle), Nat.max_eq_left (Nat.le_of_not_le hle)]
      rw [hbw keep, beq_self_eq_true, if_pos rfl]
      have h0 : 0 + (P.blockW (P.blockOf (4 * e)) + P.blockW (P.blockOf (P.M.theta (4 * e)))) =
          0 + P.blockW drop + P.blockW keep := by omega
      rw [h0]
      exact hcongr _
    · have hperm := contract_compBlocks_diff_other_perm h he hdiff hr hhit
      let keep := min (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e)))
      have hkeep_reach : ReachV P (P.blockOf (4 * e)) keep := by
        dsimp only [keep]
        by_cases hle : P.blockOf (4 * e) ≤ P.blockOf (P.M.theta (4 * e))
        · rw [Nat.min_eq_left hle]; exact ReachV.refl ((h.blockOfMem _ (by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he)))
        · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; exact ReachV.step he rfl rfl
      have hkeep_nin : keep ∉ P.compBlocks r := fun hmem => by
        unfold compBlocks at hmem; rw [List.mem_filter, reachVB_iff h] at hmem
        exact hhit (hmem.2.trans (ReachV.symm hkeep_reach))
      unfold compW
      rw [foldl_add_perm hperm]
      apply foldl_add_congr
      intro b hb
      have hne : b ≠ keep := fun heq => hkeep_nin (heq ▸ hb)
      rw [hbw b, Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne)]
      rfl

theorem contract_compIsoCount_eq {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {r : Nat} (hr : r ∈ P.compReps) :
    (P.contract e).compIsoCount r =
      P.compIsoCount r +
        if reachVB P r (P.blockOf (4 * e)) then emptyBySkip P.M.phi P.M.crosses (edgeCrosses e) / 2 else 0 := by
  have hc := h.contract he
  have hr_c : r ∈ (P.contract e).blockIds := compReps_sub_contract_blockIds h he hr
  let bu := P.blockOf (4 * e)
  let bv := P.blockOf (P.M.theta (4 * e))
  let keep := min bu bv
  let drop := max bu bv
  let extra := List.replicate (emptyBySkip P.M.phi P.M.crosses (edgeCrosses e) / 2) keep
  have hkeep_reach : ReachV P bu keep := by
    dsimp only [keep, bu, bv]
    by_cases hle : P.blockOf (4 * e) ≤ P.blockOf (P.M.theta (4 * e))
    · rw [Nat.min_eq_left hle]
      exact ReachV.refl (h.blockOfMem _ (by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he))
    · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
      exact ReachV.step he rfl rfl
  have hmap_reach : ∀ b ∈ P.isoBlocks,
      reachVB (P.contract e) r (P.cMap e b) = reachVB P r b := fun b hb => by
    rw [Bool.eq_iff_iff, reachVB_iff hc, reachVB_iff h]
    exact contract_reachV_iff h he hr_c (h.isoMem b hb)
  have hfilt_eq : (P.isoBlocks.map (P.cMap e)).filter (reachVB (P.contract e) r) =
      (P.isoBlocks.filter (reachVB P r)).map (P.cMap e) := by
    have hfilt_gen : ∀ l : List Nat,
        (∀ b ∈ l, reachVB (P.contract e) r (P.cMap e b) = reachVB P r b) →
        (l.map (P.cMap e)).filter (reachVB (P.contract e) r) =
          (l.filter (reachVB P r)).map (P.cMap e) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons b bs ih =>
        intro hl
        simp only [List.map_cons, List.filter_cons]
        have h1 := hl b (by simp)
        have h2 := ih (fun z hz => hl z (by simp [hz]))
        rw [h1]
        by_cases hr_b : reachVB P r b = true
        · rw [if_pos hr_b, if_pos hr_b, List.map_cons, h2]
        · rw [if_neg hr_b, if_neg hr_b, h2]
    exact hfilt_gen P.isoBlocks hmap_reach
  have h_iso_eq : (P.contract e).isoBlocks = P.isoBlocks.map (P.cMap e) ++ extra := by
    by_cases hsame : bu = bv
    · have hce := contract_eq_same P e hsame
      rw [hce]
      have hmin : min (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) = P.blockOf (4 * e) := by
        change min bu bv = bu; rw [hsame, Nat.min_self]
      have hmap_id : P.isoBlocks.map (P.cMap e) = P.isoBlocks := by
        have hgen : ∀ l : List Nat, l.map (P.cMap e) = l := by
          intro l
          induction l with
          | nil => rfl
          | cons b bs ih =>
            have hcb : P.cMap e b = b := by
              unfold cMap; dsimp only; rw [beq_iff_eq.mpr hsame, if_pos rfl]
            simp only [List.map_cons, hcb, ih]
        exact hgen P.isoBlocks
      dsimp only [extra, keep, bu, bv]
      rw [hmin, hmap_id]
    · have hce := contract_eq_diff P e hsame
      dsimp only at hce
      rw [hce]
      have hmap_eq : P.isoBlocks.map (P.cMap e) = P.isoBlocks.map (fun b => if b == drop then keep else b) := by
        apply List.map_congr_left
        intro b _
        unfold cMap; dsimp only
        have hsf : (bu == bv) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsame)
        rw [hsf]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hmap_eq]
  have hkeep_eq : reachVB (P.contract e) r keep = reachVB P r bu := by
    rw [Bool.eq_iff_iff, reachVB_iff hc, reachVB_iff h]
    have hke_mem : keep ∈ (P.contract e).blockIds := by
      have ha : 4 * e ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
      have hbu : bu ∈ P.blockIds := h.blockOfMem _ ha
      have hbv : bv ∈ P.blockIds := h.blockOfMem _ (Premap.Valid.crosses_mem_theta ha)
      have hkeep_P : keep ∈ P.blockIds := by
        dsimp only [keep]
        by_cases hle : bu ≤ bv
        · rw [Nat.min_eq_left hle]; exact hbu
        · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; exact hbv
      have hc_mem := cMap_mem_contract h he hkeep_P
      have hcm_eq : P.cMap e keep = keep := by
        unfold cMap; dsimp only
        by_cases hsame : (bu == bv) = true
        · rw [if_pos hsame]
        · have hne_uv : bu ≠ bv := fun heq => hsame (beq_iff_eq.mpr heq)
          have hne : keep ≠ drop := by dsimp only [keep, drop]; omega
          have hne_b : (keep == drop) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne)
          rw [if_neg hsame]
          change (if (keep == drop) = true then keep else keep) = keep
          rw [hne_b]; simp
      rwa [hcm_eq] at hc_mem
    rw [contract_reachV_iff_same h he hr_c hke_mem]
    exact ⟨fun hrk => hrk.trans (ReachV.symm hkeep_reach), fun hrb => hrb.trans hkeep_reach⟩
  unfold compIsoCount
  rw [h_iso_eq, List.filter_append, List.length_append, hfilt_eq, List.length_map]
  have hextra_len : (extra.filter (reachVB (P.contract e) r)).length =
      if reachVB P r bu then emptyBySkip P.M.phi P.M.crosses (edgeCrosses e) / 2 else 0 := by
    by_cases hrb : reachVB P r bu = true
    · rw [if_pos hrb]
      have hk_t : reachVB (P.contract e) r keep = true := hkeep_eq.trans hrb
      have hfilt_all : extra.filter (reachVB (P.contract e) r) = extra := by
        apply List.filter_eq_self.mpr
        intro b hb
        have hbk := List.eq_of_mem_replicate hb
        rw [hbk]; exact hk_t
      rw [hfilt_all, List.length_replicate]
    · have hrb_f : reachVB P r bu = false := Bool.eq_false_iff.mpr hrb
      rw [if_neg hrb]
      have hk_f : reachVB (P.contract e) r keep = false := hkeep_eq.trans hrb_f
      have hfilt_nil : extra.filter (reachVB (P.contract e) r) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        have hbk := List.eq_of_mem_replicate hb
        rw [hbk, hk_f]; simp
      rw [hfilt_nil]; rfl
  rw [hextra_len]

theorem contract_compSubPremap_bCount {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {r : Nat} (hr : r ∈ P.compReps) :
    ((P.contract e).compSubPremap r).bCount = (P.compSubPremap r).bCount := by
  have hc := h.contract he
  have hsub_v : (P.compSubPremap r).Valid := compSubPremap_valid h r
  have hc_v : ((P.contract e).compSubPremap r).Valid := compSubPremap_valid hc r
  by_cases hhit : reachVB P r (P.blockOf (4 * e)) = true
  · have he_comp : e ∈ P.compEdges r := by
      unfold compEdges; rw [List.mem_filter]; exact ⟨he, hhit⟩
    have heq_sub : PremapEquiv ((P.compSubPremap r).contract e) ((P.contract e).compSubPremap r) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change ((P.compEdges r).erase e).Perm ((P.contract e).compEdges r)
        exact (contract_compEdges_perm h he hr).symm
      · change ((P.compSubPremap r).contract e).oriDual = ((P.contract e).compSubPremap r).oriDual
        unfold compSubPremap; rw [contract_M]
        unfold Premap.contract Premap.dual Premap.delete; simp
      · change P.compIsoCount r +
            emptyBySkip (P.compSubPremap r).phi (P.compSubPremap r).crosses (edgeCrosses e) / 2 =
          (P.contract e).compIsoCount r
        rw [contract_compIsoCount_eq h he hr, if_pos hhit]
        have hphi_eq : (P.compSubPremap r).phi = P.M.phi := by
          funext x; unfold Premap.phi compSubPremap; rfl
        rw [hphi_eq, emptyBySkip_xs_irrel P.M.phi (P.compSubPremap r).crosses P.M.crosses (edgeCrosses e)]
      · intro x hx
        have hx_c : x ∈ ((P.contract e).compSubPremap r).crosses :=
          (activeCrosses_perm_of_perm (contract_compEdges_perm h he hr).symm).mem_iff.mp hx
        have hx_M_c : x ∈ (P.contract e).M.crosses := ((compSubPremap_crosses_iff hc r x).mp hx_c).1
        rw [Premap.Valid.contract_tau_eq_skipList hsub_v he_comp x hx]
        change skipList ((P.compSubPremap r).tauSwap e) (edgeCrosses e) x = (P.contract e).M.tau x
        rw [contract_M] at hx_M_c ⊢
        rw [Premap.Valid.contract_tau_eq_skipList h.mValid he x hx_M_c]
        rfl
      · intro x hx
        exact tauInv_eq_of_tau_eq (hsub_v.contract he_comp) hc_v
          (contract_compEdges_perm h he hr).symm (fun y hy => by
            have hy_c : y ∈ ((P.contract e).compSubPremap r).crosses :=
              (activeCrosses_perm_of_perm (contract_compEdges_perm h he hr).symm).mem_iff.mp hy
            have hy_M_c : y ∈ (P.contract e).M.crosses := ((compSubPremap_crosses_iff hc r y).mp hy_c).1
            rw [Premap.Valid.contract_tau_eq_skipList hsub_v he_comp y hy]
            change skipList ((P.compSubPremap r).tauSwap e) (edgeCrosses e) y = (P.contract e).M.tau y
            rw [contract_M] at hy_M_c ⊢
            rw [Premap.Valid.contract_tau_eq_skipList h.mValid he y hy_M_c]
            rfl) x hx
    rw [← PremapEquiv.bCount_eq (hsub_v.contract he_comp) hc_v heq_sub]
    exact Premap.Valid.bCount_contract hsub_v he_comp
  · have hhit_f : reachVB P r (P.blockOf (4 * e)) = false := Bool.eq_false_iff.mpr hhit
    have he_nin : e ∉ P.compEdges r := fun hmem => by
      unfold compEdges at hmem; rw [List.mem_filter] at hmem
      exact absurd hmem.2 hhit
    have he_er : (P.compEdges r).erase e = P.compEdges r := List.erase_of_not_mem he_nin
    have hperm_sub : (P.compEdges r).Perm ((P.contract e).compEdges r) := by
      rw [← he_er]; exact (contract_compEdges_perm h he hr).symm
    have htau_noop : ∀ x ∈ (P.compSubPremap r).crosses,
        (P.compSubPremap r).tau x = ((P.contract e).compSubPremap r).tau x := by
      intro x hx
      have hx_c : x ∈ ((P.contract e).compSubPremap r).crosses :=
        (activeCrosses_perm_of_perm hperm_sub).mem_iff.mp hx
      have hx_M_c : x ∈ (P.contract e).M.crosses := ((compSubPremap_crosses_iff hc r x).mp hx_c).1
      rcases (compSubPremap_crosses_iff h r x).mp hx with ⟨hx_M, hr_x⟩
      change P.M.tau x = (P.contract e).M.tau x
      rw [contract_M] at hx_M_c ⊢
      rw [Premap.Valid.contract_tau_eq_skipList h.mValid he x hx_M_c]
      have h_skip_noop : ∀ (ss : List Nat) (f : Nat → Nat) (z : Nat),
          z ∉ ss → f z ∉ ss → skipList f ss z = f z := by
        intro ss
        induction ss with
        | nil => intro f z _ _; rfl
        | cons s ss ih =>
          intro f z hz_nin hfz_nin
          have hzs : z ≠ s := fun heq => hz_nin (by simp [heq])
          have hfzs : f z ≠ s := fun heq => hfz_nin (by simp [heq])
          have hsk : skip1 f s z = f z := by
            unfold skip1
            rw [Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hfzs)]
            rfl
          change skipList (skip1 f s) ss z = f z
          rw [ih (skip1 f s) z (fun hm => hz_nin (by simp [hm])) (by rw [hsk]; exact fun hm => hfz_nin (by simp [hm]))]
          exact hsk
      have hreach_cross_ne : ∀ y ∈ P.M.crosses, ReachV P r (P.blockOf y) → y ∉ edgeCrosses e := by
        intro y hy hr_y hy_ec
        rw [mem_edgeCrosses_iff] at hy_ec
        have hy' := (edgeCrosses_perm_atst P.M e).mem_iff.mp ((mem_edgeCrosses_iff e y).mpr hy_ec)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy'
        have ha_e : 4 * e ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
        have hta_e : P.M.theta (4 * e) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha_e
        have hreach_bu : ReachV P (P.blockOf y) (P.blockOf (4 * e)) := by
          rcases hy' with rfl | rfl | rfl | rfl
          · exact ReachV.refl (h.blockOfMem _ ha_e)
          · exact ReachV.symm (ReachV.step he rfl rfl)
          · rw [h.blockOfSigma _ ha_e]; exact ReachV.refl (h.blockOfMem _ ha_e)
          · rw [P.M.theta_sigma_comm, h.blockOfSigma _ hta_e]; exact ReachV.symm (ReachV.step he rfl rfl)
        have hrb_true : reachVB P r (P.blockOf (4 * e)) = true :=
          (reachVB_iff h _ _).mpr (hr_y.trans hreach_bu)
        rw [hrb_true] at hhit_f; simp at hhit_f
      have hx_nin : x ∉ edgeCrosses e := hreach_cross_ne x hx_M hr_x
      have htx_M : P.M.tau x ∈ P.M.crosses := h.mValid.tau_perm.mem_f x hx_M
      have htx_nin : P.M.tau x ∉ edgeCrosses e :=
        hreach_cross_ne (P.M.tau x) htx_M (by rw [h.blockOfTau x hx_M]; exact hr_x)
      have h_swap_x : P.M.tauSwap e x = P.M.tau x := by
        unfold Premap.tauSwap
        have hdiv : x / 4 ≠ e := fun hd => hx_nin ((mem_edgeCrosses_iff e x).mpr hd)
        rw [Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hdiv)]
        simp only [Bool.false_eq_true, ↓reduceIte]
      have h_swap_nin : P.M.tauSwap e x ∉ edgeCrosses e := by rw [h_swap_x]; exact htx_nin
      rw [h_skip_noop (edgeCrosses e) (P.M.tauSwap e) x hx_nin h_swap_nin, h_swap_x]
    have heq_sub : PremapEquiv (P.compSubPremap r) ((P.contract e).compSubPremap r) := by
      refine ⟨hperm_sub, ?_, ?_, htau_noop, ?_⟩
      · change (P.compSubPremap r).oriDual = ((P.contract e).compSubPremap r).oriDual
        unfold compSubPremap; rw [contract_M]
        unfold Premap.contract Premap.dual Premap.delete; simp
      · change P.compIsoCount r = (P.contract e).compIsoCount r
        rw [contract_compIsoCount_eq h he hr, if_neg hhit]; omega
      · intro x hx
        exact tauInv_eq_of_tau_eq hsub_v hc_v hperm_sub htau_noop x hx
    exact (PremapEquiv.bCount_eq hsub_v hc_v heq_sub).symm

theorem contract_compGamma_eq {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {r : Nat} (hr : r ∈ P.compReps) :
    (P.contract e).compGamma r = P.compGamma r := by
  have hb := contract_compSubPremap_bCount h he hr
  have hw := contract_compW_eq h he hr
  have hep := contract_compEdges_perm h he hr
  unfold compGamma
  rw [hb, hw, hep.length_eq]
  by_cases hhit : reachVB P r (P.blockOf (4 * e)) = true
  · have he_comp : e ∈ P.compEdges r := by unfold compEdges; rw [List.mem_filter]; exact ⟨he, hhit⟩
    have h_elen : ((P.compEdges r).erase e).length + 1 = (P.compEdges r).length := by
      have hp := (List.perm_cons_erase he_comp).length_eq
      simp only [List.length_cons] at hp; omega
    by_cases hsame : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true
    · have hbp := (contract_compBlocks_same_perm h he (beq_iff_eq.mp hsame) hr).length_eq
      simp only [hsame, hhit, Bool.and_self, ↓reduceIte]
      rw [hbp]; omega
    · have hdiff : P.blockOf (4 * e) ≠ P.blockOf (P.M.theta (4 * e)) := fun heq => hsame (beq_iff_eq.mpr heq)
      have hhit_r : ReachV P r (P.blockOf (4 * e)) := (reachVB_iff h _ _).mp hhit
      have hbp := (contract_compBlocks_diff_hit_perm h he hdiff hr hhit_r).length_eq
      simp only [List.length_cons] at hbp
      simp only [hsame, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      omega
  · have hhit_f : reachVB P r (P.blockOf (4 * e)) = false := Bool.eq_false_iff.mpr hhit
    have he_nin : e ∉ P.compEdges r := fun hmem => by
      unfold compEdges at hmem; rw [List.mem_filter] at hmem; exact absurd hmem.2 hhit
    have h_elen : ((P.compEdges r).erase e).length = (P.compEdges r).length := by
      rw [List.erase_of_not_mem he_nin]
    have hbp : ((P.contract e).compBlocks r).length = (P.compBlocks r).length := by
      by_cases hsame : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true
      · exact (contract_compBlocks_same_perm h he (beq_iff_eq.mp hsame) hr).length_eq
      · have hdiff : P.blockOf (4 * e) ≠ P.blockOf (P.M.theta (4 * e)) := fun heq => hsame (beq_iff_eq.mpr heq)
        have hnot : ¬ ReachV P r (P.blockOf (4 * e)) := fun hr_b =>
          absurd ((reachVB_iff h _ _).mpr hr_b) hhit
        exact (contract_compBlocks_diff_other_perm h he hdiff hr hnot).length_eq
    rw [h_elen, hbp]
    simp [hhit_f]

theorem edgeType_twistedLoop_edgeSignB {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    (hno : P.blockNo (P.blockOf (4 * e)) = false)
    (htw : P.M.edgeType e = EdgeType.twistedLoop) :
    P.edgeSignB e = false := by
  have ha : 4 * e ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
  have hso_b : sameOrbitB P.M.tau P.M.crosses (4 * e) (P.M.theta (4 * e)) = true := by
    unfold Premap.edgeType at htw; dsimp only at htw
    by_cases h1 : sameOrbitB P.M.tau P.M.crosses (4 * e) (P.M.theta (4 * e)) = true
    · exact h1
    · exfalso
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at htw
      split at htw <;> simp at htw
  rcases (h.mValid.tau_perm.sameOrbitB_iff ha).mp hso_b with ⟨k, hk⟩
  have hiter_prop : ∀ m, P.blockOf (iterFn P.M.tau m (4 * e)) = P.blockOf (4 * e) ∧
      P.ePlus (iterFn P.M.tau m (4 * e)) = P.ePlus (4 * e) := by
    intro m
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      have hm_mem : iterFn P.M.tau m (4 * e) ∈ P.M.crosses := h.mValid.tau_perm.iter_mem ha m
      have hno_m : P.blockNo (P.blockOf (iterFn P.M.tau m (4 * e))) = false := by rw [ih.1]; exact hno
      refine ⟨?_, ?_⟩
      · rw [iterFn_succ, h.blockOfTau _ hm_mem, ih.1]
      · rw [iterFn_succ, h.ePlusTau _ hm_mem hno_m, ih.2]
  have ⟨hblk_ta, hep_ta⟩ := hiter_prop k
  rw [hk] at hblk_ta hep_ta
  have hta_mem : P.M.theta (4 * e) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha
  have hno_ta : P.blockNo (P.blockOf (P.M.theta (4 * e))) = false := by rw [hblk_ta]; exact hno
  have hep_tsa : P.ePlus (P.M.theta (P.M.sigma (4 * e))) = !(P.ePlus (4 * e)) := by
    rw [P.M.theta_sigma_comm, h.ePlusSigma _ hta_mem hno_ta, hep_ta]
  unfold edgeSignB; dsimp only
  rw [hep_ta, hep_tsa]
  cases P.ePlus (4 * e) <;> rfl

theorem edgeSignB_eq_xor {P : OriPackagedV} (h : P.Valid) {f : Nat} (hf : f ∈ P.M.edges)
    (hno : P.blockNo (P.blockOf (P.M.theta (4 * f))) = false) :
    P.edgeSignB f = ((P.ePlus (4 * f)) != (P.ePlus (P.M.theta (4 * f)))) := by
  have ha : 4 * f ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf
  have hta : P.M.theta (4 * f) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha
  have htsa : P.ePlus (P.M.theta (P.M.sigma (4 * f))) = !(P.ePlus (P.M.theta (4 * f))) := by
    rw [P.M.theta_sigma_comm, h.ePlusSigma _ hta hno]
  unfold edgeSignB; dsimp only
  rw [htsa]
  cases P.ePlus (4 * f) <;> cases P.ePlus (P.M.theta (4 * f)) <;> decide

theorem contract_isCompOrientable_iff {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    {r : Nat} (hr : r ∈ P.compReps) :
    (P.contract e).isCompOrientable r ↔ P.isCompOrientable r := by
  have hc := h.contract he
  unfold isCompOrientable
  have hed_perm := contract_compEdges_perm h he hr
  by_cases hsame : P.blockOf (4 * e) = P.blockOf (P.M.theta (4 * e))
  · have hbp := contract_compBlocks_same_perm h he hsame hr
    have hce := contract_eq_same P e hsame
    have h_eplus : (P.contract e).ePlus = P.ePlus := by rw [hce]
    have h_theta : (P.contract e).M.theta = P.M.theta := by rw [contract_M]; exact funext (contract_theta P.M e)
    have h_sigma : (P.contract e).M.sigma = P.M.sigma := by rw [contract_M]; exact funext (contract_sigma P.M e)
    have h_sgn : ∀ f, (P.contract e).edgeSignB f = P.edgeSignB f := fun f => by
      unfold edgeSignB; dsimp only; rw [h_eplus, h_theta, h_sigma]
    have h_blk : ∀ x, (P.contract e).blockOf x = P.blockOf x := fun x => by rw [hce]
    have h_no_b : ∀ b, (P.contract e).blockNo b =
        if b == P.blockOf (4 * e) then
          (P.blockNo (P.blockOf (4 * e)) || !P.edgeSignB e || (P.M.edgeType e == EdgeType.twistedLoop))
        else P.blockNo b := fun b => by rw [hce]
    by_cases hhit : ReachV P r (P.blockOf (4 * e))
    · have hbu_mem : P.blockOf (4 * e) ∈ P.compBlocks r := by
        unfold compBlocks; rw [List.mem_filter, reachVB_iff h]; exact ⟨hhit.mem_right h, hhit⟩
      have he_comp : e ∈ P.compEdges r := by
        unfold compEdges; rw [List.mem_filter, reachVB_iff h]; exact ⟨he, hhit⟩
      constructor
      · rintro ⟨hno_c, col, hcol_c⟩
        have hno_bu_c : (P.contract e).blockNo (P.blockOf (4 * e)) = false :=
          hno_c _ (hbp.mem_iff.mpr hbu_mem)
        rw [h_no_b, beq_self_eq_true, if_pos rfl] at hno_bu_c
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hno_bu_c
        rcases hno_bu_c with ⟨⟨hno_bu, hsgn⟩, _⟩
        refine ⟨fun b hb => ?_, col, fun f hf => ?_⟩
        · have hb_c := hbp.mem_iff.mpr hb
          have hb_no := hno_c b hb_c
          by_cases hbu : b = P.blockOf (4 * e)
          · subst hbu; exact hno_bu
          · rwa [h_no_b, Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hbu)] at hb_no
        · by_cases hfe : f = e
          · subst hfe; rw [← hsame, beq_self_eq_true, hsgn]
          · have hf_c : f ∈ (P.contract e).compEdges r :=
              hed_perm.mem_iff.mpr ((List.mem_erase_of_ne hfe).mpr hf)
            have hc_f := hcol_c f hf_c
            rwa [h_blk, h_theta, h_blk, h_sgn] at hc_f
      · rintro ⟨hno_P, col, hcol_P⟩
        have hno_bu : P.blockNo (P.blockOf (4 * e)) = false := hno_P _ hbu_mem
        have hsgn_t : P.edgeSignB e = true := by
          have hc_e := hcol_P e he_comp
          rw [← hsame, beq_self_eq_true] at hc_e
          exact hc_e.symm
        have hnot_tw : (P.M.edgeType e == EdgeType.twistedLoop) = false := by
          by_cases htw : P.M.edgeType e = EdgeType.twistedLoop
          · have hsf := edgeType_twistedLoop_edgeSignB h he hno_bu htw
            rw [hsf] at hsgn_t; simp at hsgn_t
          · exact Bool.eq_false_iff.mpr (mt beq_iff_eq.mp htw)
        refine ⟨fun b hb => ?_, col, fun f hf => ?_⟩
        · have hb_P := hbp.mem_iff.mp hb
          by_cases hbu : b = P.blockOf (4 * e)
          · rw [h_no_b, beq_iff_eq.mpr hbu, if_pos rfl, hno_bu, hsgn_t, hnot_tw]; rfl
          · rw [h_no_b, Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hbu)]
            exact hno_P b hb_P
        · have hf_P : f ∈ P.compEdges r := List.mem_of_mem_erase (hed_perm.mem_iff.mp hf)
          rw [h_blk, h_theta, h_blk, h_sgn]
          exact hcol_P f hf_P
    · have hbu_nin : P.blockOf (4 * e) ∉ P.compBlocks r := fun hmem => by
        unfold compBlocks at hmem; rw [List.mem_filter, reachVB_iff h] at hmem; exact hhit hmem.2
      have h_no_eq : ∀ b ∈ P.compBlocks r, (P.contract e).blockNo b = P.blockNo b := fun b hb => by
        have hne : b ≠ P.blockOf (4 * e) := fun heq => hbu_nin (heq ▸ hb)
        rw [h_no_b, Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne)]; rfl
      have he_nin : e ∉ P.compEdges r := fun hmem => by
        unfold compEdges at hmem; rw [List.mem_filter, reachVB_iff h] at hmem; exact hhit hmem.2
      have hed_P : ((P.contract e).compEdges r).Perm (P.compEdges r) := by
        rwa [List.erase_of_not_mem he_nin] at hed_perm
      constructor <;> rintro ⟨hno_x, col, hcol_x⟩ <;> refine ⟨fun b hb => ?_, col, fun f hf => ?_⟩
      · have hb_c := hbp.mem_iff.mpr hb
        rw [← h_no_eq b hb]; exact hno_x b hb_c
      · have hf_c := hed_P.mem_iff.mpr hf
        have hc_f := hcol_x f hf_c
        rwa [h_blk, h_theta, h_blk, h_sgn] at hc_f
      · have hb_P := hbp.mem_iff.mp hb
        rw [h_no_eq b hb_P]; exact hno_x b hb_P
      · have hf_P := hed_P.mem_iff.mp hf
        rw [h_blk, h_theta, h_blk, h_sgn]; exact hcol_x f hf_P
  · have ha_e : 4 * e ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
    have hbu_ids : P.blockOf (4 * e) ∈ P.blockIds := h.blockOfMem _ ha_e
    have hbv_ids : P.blockOf (P.M.theta (4 * e)) ∈ P.blockIds :=
      h.blockOfMem _ (Premap.Valid.crosses_mem_theta ha_e)
    have h_theta : (P.contract e).M.theta = P.M.theta := by rw [contract_M]; exact funext (contract_theta P.M e)
    let bu := P.blockOf (4 * e)
    let bv := P.blockOf (P.M.theta (4 * e))
    let keep := min bu bv
    let drop := max bu bv
    let doFlip := (P.blockNo bu == false) && (P.blockNo bv == false) && (P.edgeSignB e == false)
    have h_no_b : ∀ b, (P.contract e).blockNo b =
        if b == keep then (P.blockNo bu || P.blockNo bv) else P.blockNo b := fun b => by
      unfold contract; dsimp only
      have hf : (bu == bv) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsame)
      simp [hf, keep, bu, bv]
    have h_eplus : ∀ x, (P.contract e).ePlus x =
        if doFlip && (P.blockOf x == bv) then !(P.ePlus x) else P.ePlus x := fun x => by
      unfold contract; dsimp only
      have hf : (bu == bv) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsame)
      simp [hf, doFlip, bu, bv]
    by_cases hhit : ReachV P r bu
    · have hbp := contract_compBlocks_diff_hit_perm h he hsame hr hhit
      have hbu_mem : bu ∈ P.compBlocks r := by
        unfold compBlocks; rw [List.mem_filter, reachVB_iff h]; exact ⟨hbu_ids, hhit⟩
      have hbv_mem : bv ∈ P.compBlocks r := by
        unfold compBlocks; rw [List.mem_filter, reachVB_iff h]; exact ⟨hbv_ids, hhit.trans (ReachV.step he rfl rfl)⟩
      have hkeep_mem : keep ∈ (P.contract e).compBlocks r := by
        have hkd : keep = bu ∨ keep = bv := by
          dsimp only [keep]
          by_cases hle : bu ≤ bv
          · left; omega
          · right; omega
        have hkeep_P : keep ∈ P.compBlocks r := by rcases hkd with hk | hk <;> rw [hk] <;> assumption
        have hkeep_ne : keep ≠ drop := by dsimp only [keep, drop]; omega
        have hperm_m := hbp.mem_iff.mpr hkeep_P
        rcases List.mem_cons.mp hperm_m with hbad | hgood
        · exact absurd hbad hkeep_ne
        · exact hgood
      have he_comp : e ∈ P.compEdges r := by
        unfold compEdges; rw [List.mem_filter, reachVB_iff h]; exact ⟨he, hhit⟩
      have hno_iff : (∀ b ∈ (P.contract e).compBlocks r, (P.contract e).blockNo b = false) ↔
          (∀ b ∈ P.compBlocks r, P.blockNo b = false) := by
        constructor
        · intro hno_c b hb
          have hno_keep : (P.contract e).blockNo keep = false := hno_c keep hkeep_mem
          rw [h_no_b, beq_self_eq_true, if_pos rfl] at hno_keep
          simp only [Bool.or_eq_false_iff] at hno_keep
          by_cases hbu_b : b = bu
          · subst hbu_b; exact hno_keep.1
          · by_cases hbv_b : b = bv
            · subst hbv_b; exact hno_keep.2
            · have hne_drop : b ≠ drop := by dsimp only [drop]; omega
              have hne_keep : b ≠ keep := by dsimp only [keep]; omega
              have hb_c : b ∈ (P.contract e).compBlocks r := by
                rcases List.mem_cons.mp (hbp.mem_iff.mpr hb) with hbad | hgood
                · exact absurd hbad hne_drop
                · exact hgood
              have hbc := hno_c b hb_c
              rwa [h_no_b, Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne_keep)] at hbc
        · intro hno_P b hb
          have hno_bu : P.blockNo bu = false := hno_P bu hbu_mem
          have hno_bv : P.blockNo bv = false := hno_P bv hbv_mem
          by_cases hk : b = keep
          · rw [h_no_b, beq_iff_eq.mpr hk, if_pos rfl, hno_bu, hno_bv]; rfl
          · have hb_P : b ∈ P.compBlocks r := hbp.mem_iff.mp (List.mem_cons_of_mem drop hb)
            rw [h_no_b, Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hk)]
            exact hno_P b hb_P
      have hxor_c : ∀ f ∈ (P.contract e).compEdges r,
          (∀ b ∈ (P.contract e).compBlocks r, (P.contract e).blockNo b = false) →
          (P.contract e).edgeSignB f =
            (((((P.blockOf (4 * f) == bv) != (P.blockOf (P.M.theta (4 * f)) == bv)) && doFlip)) != P.edgeSignB f) := by
        intro f hf hno_c
        have hno_P := hno_iff.mp hno_c
        have hf_P : f ∈ P.compEdges r := List.mem_of_mem_erase (hed_perm.mem_iff.mp hf)
        have hf_M : f ∈ P.M.edges := (List.mem_filter.mp hf_P).1
        have hf_Mc : f ∈ (P.contract e).M.edges := (List.mem_filter.mp hf).1
        have hru : ReachV P r (P.blockOf (4 * f)) := (reachVB_iff h _ _).mp (List.mem_filter.mp hf_P).2
        have hrv : ReachV P r (P.blockOf (P.M.theta (4 * f))) := hru.trans (ReachV.step hf_M rfl rfl)
        have hu_mem : P.blockOf (4 * f) ∈ P.compBlocks r := by
          unfold compBlocks; rw [List.mem_filter, reachVB_iff h]; exact ⟨hru.mem_right h, hru⟩
        have hv_mem : P.blockOf (P.M.theta (4 * f)) ∈ P.compBlocks r := by
          unfold compBlocks; rw [List.mem_filter, reachVB_iff h]; exact ⟨hrv.mem_right h, hrv⟩
        have hno_v : P.blockNo (P.blockOf (P.M.theta (4 * f))) = false := hno_P _ hv_mem
        have hv_c_mem : (P.contract e).blockOf ((P.contract e).M.theta (4 * f)) ∈ (P.contract e).compBlocks r := by
          have hr_vc : ReachV (P.contract e) r ((P.contract e).blockOf ((P.contract e).M.theta (4 * f))) := by
            have hr_uc : ReachV (P.contract e) r ((P.contract e).blockOf (4 * f)) :=
              (reachVB_iff hc _ _).mp (List.mem_filter.mp hf).2
            exact hr_uc.trans (ReachV.step hf_Mc rfl rfl)
          unfold compBlocks; rw [List.mem_filter, reachVB_iff hc]; exact ⟨hr_vc.mem_right hc, hr_vc⟩
        have hno_vc : (P.contract e).blockNo ((P.contract e).blockOf ((P.contract e).M.theta (4 * f))) = false :=
          hno_c _ hv_c_mem
        rw [edgeSignB_eq_xor hc hf_Mc hno_vc, edgeSignB_eq_xor h hf_M hno_v, h_theta, h_eplus, h_eplus]
        cases hfl : doFlip <;>
        cases hbu1 : (P.blockOf (4 * f) == bv) <;>
        cases hbv1 : (P.blockOf (P.M.theta (4 * f)) == bv) <;>
        cases hp1 : P.ePlus (4 * f) <;>
        cases hp2 : P.ePlus (P.M.theta (4 * f)) <;> decide
      constructor
      · rintro ⟨hno_c, col', hcol_c⟩
        have hno_P := hno_iff.mp hno_c
        have hdo : doFlip = !(P.edgeSignB e) := by
          dsimp only [doFlip]; rw [hno_P bu hbu_mem, hno_P bv hbv_mem]
          cases P.edgeSignB e <;> decide
        let col : Nat → Bool := fun b =>
          if b == bv then (if doFlip then !(col' keep) else col' keep)
          else if b == bu then col' keep else col' b
        refine ⟨hno_P, col, fun f hf => ?_⟩
        by_cases hfe : f = e
        · subst hfe
          have hcb : col bu = col' keep := by
            dsimp only [col]
            have hne_f : (bu == bv) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsame)
            simp [hne_f]
          have hcv : col bv = if doFlip then !(col' keep) else col' keep := by
            dsimp only [col]; simp
          change (col bu == col bv) = P.edgeSignB f
          rw [hcb, hcv, hdo]
          cases col' keep <;> cases P.edgeSignB f <;> decide
        · have hf_c : f ∈ (P.contract e).compEdges r :=
            hed_perm.mem_iff.mpr ((List.mem_erase_of_ne hfe).mpr hf)
          have hc_f := hcol_c f hf_c
          rw [hxor_c f hf_c hno_c, h_theta] at hc_f
          rw [contract_blockOf_eq, contract_blockOf_eq] at hc_f
          have hcol_cMap : ∀ x, col x = (if doFlip && (x == bv) then !(col' (P.cMap e x)) else col' (P.cMap e x)) := by
            intro x
            have hne_f : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = false :=
              Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsame)
            have hcm_bu : P.cMap e bu = keep := by
              unfold cMap
              change (if (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true then bu
                else if (bu == drop) = true then keep else bu) = keep
              rw [hne_f]; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
              by_cases hbd : bu = drop
              · rw [if_pos hbd]
              · rw [if_neg hbd]; dsimp only [keep, drop] at hbd ⊢; omega
            have hcm_bv : P.cMap e bv = keep := by
              unfold cMap
              change (if (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true then bv
                else if (bv == drop) = true then keep else bv) = keep
              rw [hne_f]; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
              by_cases hbd : bv = drop
              · rw [if_pos hbd]
              · rw [if_neg hbd]; dsimp only [keep, drop] at hbd ⊢; omega
            have hcm_other : x ≠ bu → x ≠ bv → P.cMap e x = x := fun hx1 hx2 => by
              unfold cMap
              change (if (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true then x
                else if (x == drop) = true then keep else x) = x
              rw [hne_f]; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
              have hne_d : x ≠ drop := by dsimp only [drop]; omega
              rw [if_neg hne_d]
            dsimp only [col]
            by_cases hxv : x = bv
            · rw [hxv, hcm_bv, beq_self_eq_true, if_pos rfl, Bool.and_true]
            · by_cases hxu : x = bu
              · rw [hxu, hcm_bu]
                have hxf : (bu == bv) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsame)
                simp [hxf]
              · have hne_k : x ≠ keep := by dsimp only [keep]; omega
                have hxf1 : (x == bv) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hxv)
                have hxf2 : (x == bu) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hxu)
                rw [hcm_other hxu hxv, hxf1, hxf2]; simp
          have h_inv : ∀ a b c : Bool, (a = (b != c)) → (c = (b != a)) := by decide
          have hsgn_f := h_inv _ _ _ hc_f
          rw [hcol_cMap (P.blockOf (4 * f)), hcol_cMap (P.blockOf (P.M.theta (4 * f))), hsgn_f]
          cases hfl : doFlip <;>
          cases hb1 : (P.blockOf (4 * f) == bv) <;>
          cases hb2 : (P.blockOf (P.M.theta (4 * f)) == bv) <;>
          cases c1 : col' (P.cMap e (P.blockOf (4 * f))) <;>
          cases c2 : col' (P.cMap e (P.blockOf (P.M.theta (4 * f)))) <;> decide
      · rintro ⟨hno_P, col, hcol_P⟩
        have hno_c := hno_iff.mpr hno_P
        have hsgn_e : (col bu == col bv) = P.edgeSignB e := hcol_P e he_comp
        have hdo : doFlip = !(col bu == col bv) := by
          dsimp only [doFlip]; rw [hno_P bu hbu_mem, hno_P bv hbv_mem, hsgn_e]
          cases P.edgeSignB e <;> decide
        let col' : Nat → Bool := fun b => if b == keep then col bu else col b
        refine ⟨hno_c, col', fun f hf => ?_⟩
        have hf_P : f ∈ P.compEdges r := List.mem_of_mem_erase (hed_perm.mem_iff.mp hf)
        have hP_f := hcol_P f hf_P
        rw [hxor_c f hf hno_c, h_theta, contract_blockOf_eq, contract_blockOf_eq]
        have hcol'_cMap : ∀ x, col' (P.cMap e x) =
            if doFlip && (x == bv) then !(col x) else col x := by
          intro x
          have hne_f : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = false :=
            Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsame)
          have hcm_bu : P.cMap e bu = keep := by
            unfold cMap
            change (if (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true then bu
              else if (bu == drop) = true then keep else bu) = keep
            rw [hne_f]; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
            by_cases hbd : bu = drop
            · rw [if_pos hbd]
            · rw [if_neg hbd]; dsimp only [keep, drop] at hbd ⊢; omega
          have hcm_bv : P.cMap e bv = keep := by
            unfold cMap
            change (if (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true then bv
              else if (bv == drop) = true then keep else bv) = keep
            rw [hne_f]; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
            by_cases hbd : bv = drop
            · rw [if_pos hbd]
            · rw [if_neg hbd]; dsimp only [keep, drop] at hbd ⊢; omega
          have hcm_other : x ≠ bu → x ≠ bv → P.cMap e x = x := fun hx1 hx2 => by
            unfold cMap
            change (if (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true then x
              else if (x == drop) = true then keep else x) = x
            rw [hne_f]; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
            have hne_d : x ≠ drop := by dsimp only [drop]; omega
            rw [if_neg hne_d]
          dsimp only [col']
          by_cases hxv : x = bv
          · rw [hxv, hcm_bv, beq_self_eq_true, if_pos rfl, beq_self_eq_true, Bool.and_true, hdo]
            cases col bu <;> cases col bv <;> decide
          · by_cases hxu : x = bu
            · rw [hxu, hcm_bu, beq_self_eq_true, if_pos rfl]
              have hxf : (bu == bv) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsame)
              simp [hxf]
            · have hne_k : x ≠ keep := by dsimp only [keep]; omega
              rw [hcm_other hxu hxv]
              have hxf1 : (x == keep) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne_k)
              have hxf2 : (x == bv) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hxv)
              simp [hxf1, hxf2]
        rw [hcol'_cMap (P.blockOf (4 * f)), hcol'_cMap (P.blockOf (P.M.theta (4 * f))), ← hP_f]
        cases hfl : doFlip <;>
        cases hb1 : (P.blockOf (4 * f) == bv) <;>
        cases hb2 : (P.blockOf (P.M.theta (4 * f)) == bv) <;>
        cases c1 : col (P.blockOf (4 * f)) <;>
        cases c2 : col (P.blockOf (P.M.theta (4 * f))) <;> decide
    · have hbp := contract_compBlocks_diff_other_perm h he hsame hr hhit
      have he_nin : e ∉ P.compEdges r := fun hmem => by
        unfold compEdges at hmem; rw [List.mem_filter, reachVB_iff h] at hmem; exact hhit hmem.2
      have hed_P : ((P.contract e).compEdges r).Perm (P.compEdges r) := by
        rwa [List.erase_of_not_mem he_nin] at hed_perm
      have hkeep_nin : keep ∉ P.compBlocks r := fun hmem => by
        unfold compBlocks at hmem; rw [List.mem_filter, reachVB_iff h] at hmem
        have hk_bu : ReachV P keep bu := by
          dsimp only [keep]
          by_cases hle : bu ≤ bv
          · rw [Nat.min_eq_left hle]; exact ReachV.refl hbu_ids
          · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; exact ReachV.symm (ReachV.step he rfl rfl)
        exact hhit (hmem.2.trans hk_bu)
      have h_no_eq : ∀ b ∈ P.compBlocks r, (P.contract e).blockNo b = P.blockNo b := fun b hb => by
        have hne : b ≠ keep := fun heq => hkeep_nin (heq ▸ hb)
        rw [h_no_b, Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne)]; rfl
      have h_cross_not_ubv : ∀ x ∈ P.M.crosses, ReachV P r (P.blockOf x) →
          P.blockOf x ≠ bu ∧ P.blockOf x ≠ bv := fun x hx hrx => by
        constructor
        · intro heq; exact hhit (heq ▸ hrx)
        · intro heq; exact hhit ((heq ▸ hrx).trans (ReachV.symm (ReachV.step he rfl rfl)))
      have h_ep_eq : ∀ x ∈ P.M.crosses, ReachV P r (P.blockOf x) →
          (P.contract e).ePlus x = P.ePlus x := fun x hx hrx => by
        have hne_bv := (h_cross_not_ubv x hx hrx).2
        rw [h_eplus, Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne_bv), Bool.and_false]; rfl
      have h_blk_eq : ∀ x ∈ P.M.crosses, ReachV P r (P.blockOf x) →
          (P.contract e).blockOf x = P.blockOf x := fun x hx hrx => by
        have ⟨h1, h2⟩ := h_cross_not_ubv x hx hrx
        have hne_d : P.blockOf x ≠ drop := by dsimp only [drop]; omega
        rw [contract_blockOf_eq]; unfold cMap; dsimp only
        have hf1 : (bu == bv) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsame)
        have hf2 : (P.blockOf x == drop) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne_d)
        change (if (bu == bv) = true then P.blockOf x
          else if (P.blockOf x == drop) = true then keep else P.blockOf x) = P.blockOf x
        rw [hf1, hf2]; rfl
      have h_sigma : (P.contract e).M.sigma = P.M.sigma := by rw [contract_M]; exact funext (contract_sigma P.M e)
      have h_sgn_eq : ∀ f ∈ P.compEdges r, (P.contract e).edgeSignB f = P.edgeSignB f := fun f hf => by
        have hf_M : f ∈ P.M.edges := (List.mem_filter.mp hf).1
        have ha_f : 4 * f ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf_M
        have hta_f : P.M.theta (4 * f) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha_f
        have htsa_f : P.M.theta (P.M.sigma (4 * f)) ∈ P.M.crosses :=
          Premap.Valid.crosses_mem_theta (Premap.Valid.crosses_mem_sigma ha_f)
        have hru : ReachV P r (P.blockOf (4 * f)) := (reachVB_iff h _ _).mp (List.mem_filter.mp hf).2
        have hrv : ReachV P r (P.blockOf (P.M.theta (4 * f))) := hru.trans (ReachV.step hf_M rfl rfl)
        have hrv2 : ReachV P r (P.blockOf (P.M.theta (P.M.sigma (4 * f)))) := by
          rw [P.M.theta_sigma_comm, h.blockOfSigma _ hta_f]; exact hrv
        unfold edgeSignB; dsimp only
        rw [h_theta, h_sigma, h_ep_eq _ ha_f hru, h_ep_eq _ hta_f hrv, h_ep_eq _ htsa_f hrv2]
      constructor <;> rintro ⟨hno_x, col, hcol_x⟩ <;> refine ⟨fun b hb => ?_, col, fun f hf => ?_⟩
      · have hb_c := hbp.mem_iff.mpr hb
        rw [← h_no_eq b hb]; exact hno_x b hb_c
      · have hf_c := hed_P.mem_iff.mpr hf
        have hf_M : f ∈ P.M.edges := (List.mem_filter.mp hf).1
        have ha_f : 4 * f ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf_M
        have hta_f : P.M.theta (4 * f) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha_f
        have hru : ReachV P r (P.blockOf (4 * f)) := (reachVB_iff h _ _).mp (List.mem_filter.mp hf).2
        have hrv : ReachV P r (P.blockOf (P.M.theta (4 * f))) := hru.trans (ReachV.step hf_M rfl rfl)
        have hc_f := hcol_x f hf_c
        rwa [h_theta, h_blk_eq _ ha_f hru, h_blk_eq _ hta_f hrv, h_sgn_eq f hf] at hc_f
      · have hb_P := hbp.mem_iff.mp hb
        rw [h_no_eq b hb_P]; exact hno_x b hb_P
      · have hf_P := hed_P.mem_iff.mp hf
        have hf_M : f ∈ P.M.edges := (List.mem_filter.mp hf_P).1
        have ha_f : 4 * f ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf_M
        have hta_f : P.M.theta (4 * f) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha_f
        have hru : ReachV P r (P.blockOf (4 * f)) := (reachVB_iff h _ _).mp (List.mem_filter.mp hf_P).2
        have hrv : ReachV P r (P.blockOf (P.M.theta (4 * f))) := hru.trans (ReachV.step hf_M rfl rfl)
        rw [h_theta, h_blk_eq _ ha_f hru, h_blk_eq _ hta_f hrv, h_sgn_eq f hf_P]
        exact hcol_x f hf_P

theorem Valid.blockIds_length_le {P : OriPackagedV} (h : P.Valid) :
    P.blockIds.length ≤ P.M.edges.length + P.compReps.length := by
  have haux : ∀ n : Nat, ∀ Q : OriPackagedV, Q.Valid → Q.M.edges.length = n →
      Q.blockIds.length ≤ Q.M.edges.length + Q.compReps.length := by
    intro n
    induction n with
    | zero =>
      intro Q hQ hn
      have hed_nil : Q.M.edges = [] := List.eq_nil_of_length_eq_zero hn
      have hperm : Q.compReps.Perm Q.blockIds := by
        apply nodup_perm_of_mem_iff _ _ (compReps_nodup hQ) hQ.blockIdsNodup
        intro r
        rw [mem_compReps_iff hQ]
        constructor
        · exact fun hr => hr.1
        · intro hr
          refine ⟨hr, fun b' hb' hbr => ?_⟩
          have heq : b' = r := by
            clear hr hb'
            induction hbr with
            | refl => rfl
            | @step u v f hf => rw [hed_nil] at hf; simp at hf
            | symm _ ih => exact ih.symm
            | trans _ _ ih1 ih2 => exact ih1.trans ih2
          omega
      rw [hperm.length_eq]; omega
    | succ n ih =>
      intro Q hQ hn
      cases he_l : Q.M.edges with
      | nil => rw [he_l] at hn; simp at hn
      | cons e es =>
        have he : e ∈ Q.M.edges := by rw [he_l]; simp
        let Q' := Q.delete e
        have hQ' : Q'.Valid := hQ.delete he
        have hn' : Q'.M.edges.length = n := by
          have h1 : Q'.M.edges = Q.M.edges.erase e := rfl
          rw [h1, he_l, List.erase_cons_head]
          rw [he_l, List.length_cons] at hn; omega
        have hih := ih Q' hQ' hn'
        have h_ids : Q'.blockIds = Q.blockIds := rfl
        rw [h_ids, hn'] at hih
        have hreach_del_imp : ∀ x y, ReachV Q' x y → ReachV Q x y := by
          intro x y hxy
          induction hxy with
          | refl hx => exact ReachV.refl hx
          | @step u v f hf hu hv =>
            have hf_Q : f ∈ Q.M.edges := by
              change f ∈ Q.M.edges.erase e at hf; exact List.mem_of_mem_erase hf
            exact ReachV.step hf_Q hu hv
          | symm _ ihs => exact ihs.symm
          | trans _ _ ih1 ih2 => exact ih1.trans ih2
        let bu := Q.blockOf (4 * e)
        let bv := Q.blockOf (Q.M.theta (4 * e))
        have hreach_split : ∀ x y, ReachV Q x y →
            ReachV Q' x y ∨ ((ReachV Q' x bu ∨ ReachV Q' x bv) ∧ (ReachV Q' y bu ∨ ReachV Q' y bv)) := by
          intro x y hxy
          induction hxy with
          | refl hx => exact Or.inl (ReachV.refl hx)
          | @step u v f hf hu hv =>
            by_cases hfe : f = e
            · subst hfe
              right
              have ha_f : 4 * f ∈ Q.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf
              have hbu_m : bu ∈ Q'.blockIds := hQ.blockOfMem _ ha_f
              have hbv_m : bv ∈ Q'.blockIds := hQ.blockOfMem _ (Premap.Valid.crosses_mem_theta ha_f)
              exact ⟨Or.inl (hu ▸ ReachV.refl hbu_m), Or.inr (hv ▸ ReachV.refl hbv_m)⟩
            · left
              have hf_Q' : f ∈ Q'.M.edges := by
                change f ∈ Q.M.edges.erase e; exact (List.mem_erase_of_ne hfe).mpr hf
              exact ReachV.step hf_Q' hu hv
          | symm _ ihs =>
            rcases ihs with h1 | ⟨h1, h2⟩
            · exact Or.inl h1.symm
            · exact Or.inr ⟨h2, h1⟩
          | trans _ _ ih1 ih2 =>
            rcases ih1 with h1 | ⟨h1a, h1b⟩ <;> rcases ih2 with h2 | ⟨h2a, h2b⟩
            · exact Or.inl (h1.trans h2)
            · refine Or.inr ⟨?_, h2b⟩
              rcases h2a with h2u | h2v
              · exact Or.inl (h1.trans h2u)
              · exact Or.inr (h1.trans h2v)
            · refine Or.inr ⟨h1a, ?_⟩
              rcases h1b with h1u | h1v
              · exact Or.inl (h2.symm.trans h1u)
              · exact Or.inr (h2.symm.trans h1v)
            · exact Or.inr ⟨h1a, h2b⟩
        have ha_e : 4 * e ∈ Q.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
        have hbu_m : bu ∈ Q.blockIds := hQ.blockOfMem _ ha_e
        have hbv_m : bv ∈ Q.blockIds := hQ.blockOfMem _ (Premap.Valid.crosses_mem_theta ha_e)
        have hreach_bu_or_bv : ∀ x, ReachV Q x bu → ReachV Q' x bu ∨ ReachV Q' x bv := fun x hx => by
          rcases hreach_split x bu hx with h1 | ⟨h1, _⟩
          · exact Or.inl h1
          · exact h1
        have h_compRep_uniq : ∀ r₁ r₂ z, r₁ ∈ Q'.compReps → r₂ ∈ Q'.compReps →
            ReachV Q' r₁ z → ReachV Q' r₂ z → r₁ = r₂ := fun r₁ r₂ z hr1 hr2 h1 h2 => by
          rcases (mem_compReps_iff hQ').mp hr1 with ⟨hr1_ids, hm1⟩
          rcases (mem_compReps_iff hQ').mp hr2 with ⟨hr2_ids, hm2⟩
          have hle1 := hm1 r₂ hr2_ids (h2.trans h1.symm)
          have hle2 := hm2 r₁ hr1_ids (h1.trans h2.symm)
          omega
        rcases exists_compRep_of_mem hQ hbu_m with ⟨r₀, hr₀_rep, hr₀_reach⟩
        have hr₀_Q' : r₀ ∈ Q'.compReps := by
          rcases (mem_compReps_iff hQ).mp hr₀_rep with ⟨hr₀_ids, hmin⟩
          exact (mem_compReps_iff hQ').mpr ⟨hr₀_ids, fun b' hb' hbr => hmin b' hb' (hreach_del_imp b' r₀ hbr)⟩
        have hr₀_side : ReachV Q' r₀ bu ∨ ReachV Q' r₀ bv := hreach_bu_or_bv r₀ hr₀_reach
        let L_in := Q'.compReps.filter (fun r => Q.compReps.contains r)
        let L_out := Q'.compReps.filter (fun r => !Q.compReps.contains r)
        have h_sum_len : ∀ (l : List Nat) (p : Nat → Bool),
            (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
          intro l p
          induction l with
          | nil => simp
          | cons a as ih_l =>
            simp only [List.filter_cons]
            by_cases hpa : p a = true
            · have hnp : (!p a) = false := by rw [hpa]; rfl
              rw [if_pos hpa, if_neg (by rw [hnp]; simp)]
              simp only [List.length_cons]; omega
            · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
              have hnp : (!p a) = true := by rw [hpf]; rfl
              rw [if_neg hpa, if_pos hnp]
              simp only [List.length_cons]; omega
        have h_lin_le : L_in.length ≤ Q.compReps.length := by
          have hnd_in : L_in.Nodup := (compReps_nodup hQ').sublist List.filter_sublist
          refine nodup_length_le_of_subset hnd_in (fun r hr => ?_)
          have hr_mem := (List.mem_filter.mp hr).2
          exact List.contains_iff_mem.mp hr_mem
        have h_lout_eq : ∀ r₁ r₂, r₁ ∈ L_out → r₂ ∈ L_out → r₁ = r₂ := by
          have h_side_out : ∀ r ∈ L_out, ReachV Q' r bu ∨ ReachV Q' r bv := fun r hr => by
            rw [List.mem_filter] at hr
            have hr_Q' : r ∈ Q'.compReps := hr.1
            have hr_nin : r ∉ Q.compReps := fun hm => by
              have hc := List.contains_iff_mem.mpr hm
              rw [hc] at hr; simp at hr
            have hr_reach_bu : ReachV Q r bu := by
              by_cases hrb : ReachV Q r bu
              · exact hrb
              · exfalso; apply hr_nin
                rcases (mem_compReps_iff hQ').mp hr_Q' with ⟨hr_ids, hmin'⟩
                refine (mem_compReps_iff hQ).mpr ⟨hr_ids, fun b' hb' hbr => ?_⟩
                rcases hreach_split b' r hbr with h1 | ⟨_, h2b⟩
                · exact hmin' b' hb' h1
                · exfalso; apply hrb
                  rcases h2b with h2u | h2v
                  · exact hreach_del_imp r bu h2u
                  · exact (hreach_del_imp r bv h2v).trans (ReachV.symm (ReachV.step he rfl rfl))
            exact hreach_bu_or_bv r hr_reach_bu
          intro r₁ r₂ hr1 hr2
          have hr1_Q' : r₁ ∈ Q'.compReps := (List.mem_filter.mp hr1).1
          have hr2_Q' : r₂ ∈ Q'.compReps := (List.mem_filter.mp hr2).1
          have hr1_nin : r₁ ∉ Q.compReps := fun hm => by
            have hc := List.contains_iff_mem.mpr hm; rw [List.mem_filter] at hr1; rw [hc] at hr1; simp at hr1
          have hr2_nin : r₂ ∉ Q.compReps := fun hm => by
            have hc := List.contains_iff_mem.mpr hm; rw [List.mem_filter] at hr2; rw [hc] at hr2; simp at hr2
          have hs1 := h_side_out r₁ hr1
          have hs2 := h_side_out r₂ hr2
          rcases hr₀_side with h0u | h0v
          · rcases hs1 with h1u | h1v
            · exact absurd (h_compRep_uniq r₁ r₀ bu hr1_Q' hr₀_Q' h1u h0u) (fun heq => hr1_nin (heq ▸ hr₀_rep))
            · rcases hs2 with h2u | h2v
              · exact absurd (h_compRep_uniq r₂ r₀ bu hr2_Q' hr₀_Q' h2u h0u) (fun heq => hr2_nin (heq ▸ hr₀_rep))
              · exact h_compRep_uniq r₁ r₂ bv hr1_Q' hr2_Q' h1v h2v
          · rcases hs1 with h1u | h1v
            · rcases hs2 with h2u | h2v
              · exact h_compRep_uniq r₁ r₂ bu hr1_Q' hr2_Q' h1u h2u
              · exact absurd (h_compRep_uniq r₂ r₀ bv hr2_Q' hr₀_Q' h2v h0v) (fun heq => hr2_nin (heq ▸ hr₀_rep))
            · exact absurd (h_compRep_uniq r₁ r₀ bv hr1_Q' hr₀_Q' h1v h0v) (fun heq => hr1_nin (heq ▸ hr₀_rep))
        have h_lout_le : L_out.length ≤ 1 := by
          have hnd_out : L_out.Nodup := (compReps_nodup hQ').sublist List.filter_sublist
          cases hl : L_out with
          | nil => simp
          | cons a as =>
            cases as with
            | nil => simp
            | cons b bs =>
              exfalso
              rw [hl] at hnd_out
              have ha_nin := (List.nodup_cons.mp hnd_out).1
              have hab : a = b := h_lout_eq a b (by rw [hl]; simp) (by rw [hl]; simp)
              rw [hab] at ha_nin; exact ha_nin (by simp)
        have h_reps_le : Q'.compReps.length ≤ Q.compReps.length + 1 := by
          have hsum := h_sum_len Q'.compReps (fun r => Q.compReps.contains r)
          change L_in.length + L_out.length = Q'.compReps.length at hsum
          omega
        rw [← he_l, hn]
        omega
  exact haux P.M.edges.length P h rfl

theorem contract_nullity {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges) :
    (P.contract e).nullity + (2 - P.mu e) = P.nullity := by
  have hc := h.contract he
  have hle_P := h.blockIds_length_le
  have hle_c := hc.blockIds_length_le
  have h_er : (P.contract e).M.edges.length + 1 = P.M.edges.length := by
    have hp := (List.perm_cons_erase he).length_eq
    rw [contract_M]
    change (P.M.edges.erase e).length + 1 = P.M.edges.length
    simp only [List.length_cons] at hp; omega
  have h_cr : (P.contract e).compReps.length = P.compReps.length :=
    (contract_compReps_perm h he).length_eq
  unfold nullity mu
  dsimp only
  by_cases hsame : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = true
  · have hids : (P.contract e).blockIds = P.blockIds := by
      unfold contract; dsimp only; simp [hsame]
    rw [if_pos hsame]
    change (P.contract e).M.edges.length + (P.contract e).compReps.length - (P.contract e).blockIds.length + (2 - 1) =
      P.M.edges.length + P.compReps.length - P.blockIds.length
    rw [hids, h_cr, ← h_er]
    rw [hids, h_cr] at hle_c
    omega
  · have hsame_f : (P.blockOf (4 * e) == P.blockOf (P.M.theta (4 * e))) = false := Bool.eq_false_iff.mpr hsame
    rw [if_neg hsame]
    have ha_e : 4 * e ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
    have hbu_m : P.blockOf (4 * e) ∈ P.blockIds := h.blockOfMem _ ha_e
    have hbv_m : P.blockOf (P.M.theta (4 * e)) ∈ P.blockIds :=
      h.blockOfMem _ (Premap.Valid.crosses_mem_theta ha_e)
    have hdrop_m : max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e))) ∈ P.blockIds := by
      by_cases hle : P.blockOf (4 * e) ≤ P.blockOf (P.M.theta (4 * e))
      · rw [Nat.max_eq_right hle]; exact hbv_m
      · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]; exact hbu_m
    have hids_len : (P.contract e).blockIds.length + 1 = P.blockIds.length := by
      have hids : (P.contract e).blockIds = P.blockIds.erase (max (P.blockOf (4 * e)) (P.blockOf (P.M.theta (4 * e)))) := by
        unfold contract; dsimp only; simp [hsame_f]
      rw [hids]
      have hp := (List.perm_cons_erase hdrop_m).length_eq
      simp only [List.length_cons] at hp; omega
    change (P.contract e).M.edges.length + (P.contract e).compReps.length - (P.contract e).blockIds.length + (2 - 2) =
      P.M.edges.length + P.compReps.length - P.blockIds.length
    rw [h_cr, ← h_er, ← hids_len]
    omega

end OriPackagedV

structure OriPackaged where
  vPack : OriPackagedV
  fPack : OriPackagedV

namespace OriPackaged

def Valid (G : OriPackaged) : Prop :=
  G.vPack.Valid ∧ G.fPack.Valid ∧ G.fPack.M = G.vPack.M.dual

def ofPremap (M : Premap) : OriPackaged :=
  { vPack := OriPackagedV.ofPremap M
    fPack := OriPackagedV.ofPremap M.dual }

theorem Valid.ofPremap {M : Premap} (h : M.Valid) : (ofPremap M).Valid :=
  ⟨OriPackagedV.Valid.ofPremap h, OriPackagedV.Valid.ofPremap h.dual, rfl⟩

def dual (G : OriPackaged) : OriPackaged :=
  { vPack := G.fPack, fPack := G.vPack }

def delete (G : OriPackaged) (e : Nat) : OriPackaged :=
  { vPack := G.vPack.delete e, fPack := G.fPack.contract e }

def contract (G : OriPackaged) (e : Nat) : OriPackaged :=
  { vPack := G.vPack.contract e, fPack := G.fPack.delete e }

def edges (G : OriPackaged) : List Nat := G.vPack.M.edges
def mu (G : OriPackaged) (e : Nat) : Nat := G.vPack.mu e
def eta (G : OriPackaged) (e : Nat) : Nat := G.fPack.mu e

theorem Valid.dual {G : OriPackaged} (h : G.Valid) : G.dual.Valid := by
  refine ⟨h.2.1, h.1, ?_⟩
  change G.vPack.M = G.fPack.M.dual
  rw [h.2.2, Premap.dual_dual]

theorem Valid.delete {G : OriPackaged} (h : G.Valid) {e : Nat} (he : e ∈ G.edges) :
    (G.delete e).Valid := by
  have he_f : e ∈ G.fPack.M.edges := by rw [h.2.2]; exact he
  refine ⟨h.1.delete he, h.2.1.contract he_f, ?_⟩
  change (G.fPack.contract e).M = (G.vPack.delete e).M.dual
  rw [OriPackagedV.contract_M, OriPackagedV.delete_M, h.2.2, Premap.dual_delete]

theorem Valid.contract {G : OriPackaged} (h : G.Valid) {e : Nat} (he : e ∈ G.edges) :
    (G.contract e).Valid := by
  have he_f : e ∈ G.fPack.M.edges := by rw [h.2.2]; exact he
  refine ⟨h.1.contract he, h.2.1.delete he_f, ?_⟩
  change (G.fPack.delete e).M = (G.vPack.contract e).M.dual
  rw [OriPackagedV.delete_M, OriPackagedV.contract_M, h.2.2, Premap.dual_contract]

end OriPackaged
end Packaged

-- ============================================================================
-- Section 6: Universal Signed-Genus Packaged Surface Tutte Polynomial (T_pm)
-- ============================================================================

section TpmPoly

open Premap

inductive PMVar where
  | xGlobal
  | yGlobal
  | xComp (ori : Bool) (g : Int)
  | yComp (ori : Bool) (g : Int)
  deriving DecidableEq

def PMVar.dualSwap : PMVar → PMVar
  | .xGlobal => .yGlobal
  | .yGlobal => .xGlobal
  | .xComp o g => .yComp o g
  | .yComp o g => .xComp o g

abbrev RawPoly := List (List PMVar × Int)

structure CommRingOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  ofInt : Int → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ a b, ofInt (a + b) = add (ofInt a) (ofInt b)
  ofInt_mul : ∀ a b, ofInt (a * b) = mul (ofInt a) (ofInt b)
  ofInt_neg : ∀ a, ofInt (-a) = neg (ofInt a)

def RatQ.commRingOps : CommRingOps RatQ where
  zero := 0
  one := 1
  add := RatQ.add
  neg := RatQ.neg
  mul := RatQ.mul
  ofInt := RatQ.ofInt
  add_assoc := RatQ.add_assoc
  add_comm := RatQ.add_comm
  zero_add := RatQ.zero_add
  add_zero := RatQ.add_zero
  add_neg_cancel := RatQ.add_neg_cancel
  mul_assoc := RatQ.mul_assoc
  mul_comm := RatQ.mul_comm
  one_mul := RatQ.one_mul
  mul_one := RatQ.mul_one
  zero_mul := RatQ.zero_mul
  mul_zero := RatQ.mul_zero
  left_distrib := RatQ.left_distrib
  right_distrib := RatQ.right_distrib
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun a b => by
    apply Quotient.sound
    show RatEquiv ⟨a + b, 1, Nat.one_pos⟩ ⟨a * 1 + b * 1, 1 * 1, Nat.mul_pos Nat.one_pos Nat.one_pos⟩
    unfold RatEquiv; simp
  ofInt_mul := fun a b => by
    apply Quotient.sound
    show RatEquiv ⟨a * b, 1, Nat.one_pos⟩ ⟨a * b, 1 * 1, Nat.mul_pos Nat.one_pos Nat.one_pos⟩
    unfold RatEquiv; simp
  ofInt_neg := fun a => by
    apply Quotient.sound
    show RatEquiv ⟨-a, 1, Nat.one_pos⟩ ⟨-a, 1, Nat.one_pos⟩
    unfold RatEquiv; simp

namespace RingEval

def powR {R : Type} (ops : CommRingOps R) (x : R) : Nat → R
  | 0 => ops.one
  | n + 1 => ops.mul x (powR ops x n)

def sumListR {R : Type} (ops : CommRingOps R) : List R → R
  | [] => ops.zero
  | x :: xs => ops.add x (sumListR ops xs)

def prodListR {R : Type} (ops : CommRingOps R) : List R → R
  | [] => ops.one
  | x :: xs => ops.mul x (prodListR ops xs)

theorem powR_zero {R : Type} (ops : CommRingOps R) (x : R) : powR ops x 0 = ops.one := rfl
theorem powR_succ {R : Type} (ops : CommRingOps R) (x : R) (n : Nat) :
    powR ops x (n + 1) = ops.mul x (powR ops x n) := rfl

theorem powR_add {R : Type} (ops : CommRingOps R) (x : R) (m n : Nat) :
    powR ops x (m + n) = ops.mul (powR ops x m) (powR ops x n) := by
  induction m with
  | zero => simp [powR_zero, ops.one_mul]
  | succ m ih => rw [Nat.succ_add, powR_succ, powR_succ, ih, ops.mul_assoc]

theorem sumListR_append {R : Type} (ops : CommRingOps R) (xs ys : List R) :
    sumListR ops (xs ++ ys) = ops.add (sumListR ops xs) (sumListR ops ys) := by
  induction xs with
  | nil => simp [sumListR, ops.zero_add]
  | cons x xs ih => simp only [List.cons_append, sumListR, ih, ops.add_assoc]

theorem sumListR_perm {R : Type} (ops : CommRingOps R) {xs ys : List R} (hp : xs.Perm ys) :
    sumListR ops xs = sumListR ops ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumListR, ih]
  | swap x y l =>
    simp only [sumListR]
    rw [← ops.add_assoc, ops.add_comm y x, ops.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumListR_mul_left {R : Type} (ops : CommRingOps R) (c : R) (xs : List R) :
    ops.mul c (sumListR ops xs) = sumListR ops (xs.map (ops.mul c)) := by
  induction xs with
  | nil => simp [sumListR, ops.mul_zero]
  | cons x xs ih => simp only [sumListR, List.map_cons, ops.left_distrib, ih]

theorem sumListR_map_add {R : Type} (ops : CommRingOps R) {α : Type} (xs : List α) (f g : α → R) :
    sumListR ops (xs.map (fun x => ops.add (f x) (g x))) =
      ops.add (sumListR ops (xs.map f)) (sumListR ops (xs.map g)) := by
  induction xs with
  | nil => simp [sumListR, ops.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, sumListR, ih]
    rw [← ops.add_assoc, ← ops.add_assoc]
    congr 1
    rw [ops.add_assoc, ops.add_comm (g x), ← ops.add_assoc]

theorem prodListR_append {R : Type} (ops : CommRingOps R) (xs ys : List R) :
    prodListR ops (xs ++ ys) = ops.mul (prodListR ops xs) (prodListR ops ys) := by
  induction xs with
  | nil => simp [prodListR, ops.one_mul]
  | cons x xs ih => simp only [List.cons_append, prodListR, ih, ops.mul_assoc]

theorem prodListR_perm {R : Type} (ops : CommRingOps R) {xs ys : List R} (hp : xs.Perm ys) :
    prodListR ops xs = prodListR ops ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [prodListR, ih]
  | swap x y l =>
    simp only [prodListR]
    rw [← ops.mul_assoc, ops.mul_comm y x, ops.mul_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem prodListR_replicate {R : Type} (ops : CommRingOps R) (n : Nat) (x : R) :
    prodListR ops (List.replicate n x) = powR ops x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, prodListR, powR, ih]

theorem sumListR_map_congr {R : Type} (ops : CommRingOps R) {α : Type} {xs : List α} {f g : α → R}
    (hc : ∀ x ∈ xs, f x = g x) :
    sumListR ops (xs.map f) = sumListR ops (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumListR]
    rw [hc x (by simp), ih (fun z hz => hc z (by simp [hz]))]

theorem prodListR_map_congr {R : Type} (ops : CommRingOps R) {α : Type} {xs : List α} {f g : α → R}
    (hc : ∀ x ∈ xs, f x = g x) :
    prodListR ops (xs.map f) = prodListR ops (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, prodListR]
    rw [hc x (by simp), ih (fun z hz => hc z (by simp [hz]))]

end RingEval

open RingEval

def evalPoly {R : Type} (ops : CommRingOps R) (val : PMVar → R) (p : RawPoly) : R :=
  sumListR ops (p.map (fun (vs, c) => ops.mul (ops.ofInt c) (prodListR ops (vs.map val))))

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | e :: es =>
    let rest := subsets es
    rest ++ rest.map (e :: ·)

theorem mem_subsets_subset {es A : List Nat} (hA : A ∈ subsets es) : ∀ x ∈ A, x ∈ es := by
  induction es generalizing A with
  | nil =>
    simp only [subsets, List.mem_cons, List.mem_nil_iff, or_false] at hA
    subst hA; intro x hx; simp at hx
  | cons e es ih =>
    simp only [subsets, List.mem_append, List.mem_map] at hA
    rcases hA with h1 | ⟨A', hA', rfl⟩
    · intro x hx; exact List.mem_cons_of_mem e (ih h1 x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · exact List.mem_cons_of_mem e (ih hA' x hx')

theorem mem_subsets_nodup {es A : List Nat} (hnd : es.Nodup) (hA : A ∈ subsets es) : A.Nodup := by
  induction es generalizing A with
  | nil =>
    simp only [subsets, List.mem_cons, List.mem_nil_iff, or_false] at hA
    subst hA; exact List.nodup_nil
  | cons e es ih =>
    rcases List.nodup_cons.mp hnd with ⟨he_nin, hnd_es⟩
    simp only [subsets, List.mem_append, List.mem_map] at hA
    rcases hA with h1 | ⟨A', hA', rfl⟩
    · exact ih hnd_es h1
    · refine List.nodup_cons.mpr ⟨fun hm => he_nin (mem_subsets_subset hA' e hm), ih hnd_es hA'⟩

def Phi_pm_vars (P : OriPackagedV) (pref : Bool) : List PMVar :=
  List.replicate P.nullity (if pref then PMVar.yGlobal else PMVar.xGlobal) ++
  P.compReps.map (fun r =>
    if pref then PMVar.yComp (P.isCompOrientableB r) (P.compGamma r)
    else PMVar.xComp (P.isCompOrientableB r) (P.compGamma r))

def delNotIn (A es : List Nat) (P : OriPackagedV) : OriPackagedV :=
  (es.filter (fun x => !A.contains x)).foldl OriPackagedV.delete P

def delIn (A es : List Nat) (P : OriPackagedV) : OriPackagedV :=
  (es.filter (fun x => A.contains x)).foldl OriPackagedV.delete P

def T_pm (G : OriPackaged) : RawPoly :=
  (subsets G.edges).map (fun A =>
    (Phi_pm_vars (delNotIn A G.edges G.vPack) true ++
     Phi_pm_vars (delIn A G.edges G.fPack) false, 1))

/-! ### Invariance of `Phi_pm_vars` and `foldl delete` -/

theorem foldl_delete_M (S : List Nat) (P : OriPackagedV) :
    (S.foldl OriPackagedV.delete P).M = S.foldl Premap.delete P.M := by
  induction S generalizing P with
  | nil => rfl
  | cons e es ih => simp only [List.foldl_cons]; exact ih (P.delete e)

theorem foldl_delete_valid (S : List Nat) :
    ∀ P : OriPackagedV, P.Valid → S.Nodup → (∀ x ∈ S, x ∈ P.M.edges) →
      (S.foldl OriPackagedV.delete P).Valid := by
  induction S with
  | nil => intro P h _ _; exact h
  | cons e es ih =>
    intro P h hnd hsub
    rcases List.nodup_cons.mp hnd with ⟨he_nin, hnd_es⟩
    have he : e ∈ P.M.edges := hsub e (by simp)
    have hP' := h.delete he
    apply ih _ hP' hnd_es
    intro x hx
    have hne : x ≠ e := fun heq => he_nin (heq ▸ hx)
    change x ∈ P.M.edges.erase e
    exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))

theorem foldl_delete_edges (S : List Nat) (P : OriPackagedV) :
    (S.foldl OriPackagedV.delete P).M.edges = S.foldl List.erase P.M.edges := by
  induction S generalizing P with
  | nil => rfl
  | cons e es ih => simp only [List.foldl_cons]; exact ih (P.delete e)

theorem foldl_delete_congr (S : List Nat) :
    ∀ P₁ P₂ : OriPackagedV, P₁.Valid → P₂.Valid → OriPackagedV.OriPackagedVEquiv P₁ P₂ →
      S.Nodup → (∀ x ∈ S, x ∈ P₁.M.edges) →
      OriPackagedV.OriPackagedVEquiv (S.foldl OriPackagedV.delete P₁) (S.foldl OriPackagedV.delete P₂) := by
  induction S with
  | nil => intro P₁ _ _ _ heq _ _; exact heq
  | cons e es ih =>
    intro P₁ P₂ h1 h2 heq hnd hsub
    rcases List.nodup_cons.mp hnd with ⟨he_nin, hnd_es⟩
    have he1 : e ∈ P₁.M.edges := hsub e (by simp)
    have he2 : e ∈ P₂.M.edges := heq.mEquiv.edges_perm.mem_iff.mp he1
    apply ih (P₁.delete e) (P₂.delete e) (h1.delete he1) (h2.delete he2) (heq.delete h1 h2 he1) hnd_es
    intro x hx
    have hne : x ≠ e := fun heq_x => he_nin (heq_x ▸ hx)
    change x ∈ P₁.M.edges.erase e
    exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))

theorem mem_foldl_erase {S l : List Nat} (hnd : l.Nodup) {x : Nat} :
    x ∈ S.foldl List.erase l ↔ x ∈ l ∧ x ∉ S := by
  induction S generalizing l with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.mem_cons, not_or]
    rw [ih (hnd.erase a)]
    by_cases hxa : x = a
    · subst hxa; simp [hnd.not_mem_erase]
    · rw [List.mem_erase_of_ne hxa]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hxa, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩

theorem foldl_delete_perm {S₁ S₂ : List Nat} (hp : S₁.Perm S₂) :
    ∀ P : OriPackagedV, P.Valid → S₁.Nodup → (∀ x ∈ S₁, x ∈ P.M.edges) →
      OriPackagedV.OriPackagedVEquiv (S₁.foldl OriPackagedV.delete P) (S₂.foldl OriPackagedV.delete P) := by
  induction hp with
  | nil => intro P _ _ _; exact OriPackagedV.OriPackagedVEquiv.refl P
  | @cons a l₁ l₂ hp ih =>
    intro P h hnd hsub
    rcases List.nodup_cons.mp hnd with ⟨ha_nin, hnd1⟩
    have ha : a ∈ P.M.edges := hsub a (by simp)
    apply ih (P.delete a) (h.delete ha) hnd1
    intro x hx
    have hne : x ≠ a := fun heq => ha_nin (heq ▸ hx)
    change x ∈ P.M.edges.erase a
    exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
  | @swap x y l =>
    intro P h hnd hsub
    have hxy_ne : x ≠ y := by
      rcases List.nodup_cons.mp hnd with ⟨hy_nin, _⟩
      intro heq; exact hy_nin (by simp [heq])
    rcases List.nodup_cons.mp hnd with ⟨hy_nin, hnd_x⟩
    rcases List.nodup_cons.mp hnd_x with ⟨hx_nin, hnd_l⟩
    have hx : x ∈ P.M.edges := hsub x (by simp)
    have hy : y ∈ P.M.edges := hsub y (by simp)
    have hdd := OriPackagedV.Valid.delete_delete_equiv h hy hx hxy_ne.symm
    have hvyx := (h.delete hy).delete ((List.mem_erase_of_ne hxy_ne).mpr hx)
    have hvxy := (h.delete hx).delete ((List.mem_erase_of_ne hxy_ne.symm).mpr hy)
    simp only [List.foldl_cons]
    refine foldl_delete_congr l ((P.delete y).delete x) ((P.delete x).delete y) hvyx hvxy hdd hnd_l ?_
    intro z hz
    have hzx : z ≠ x := fun heq => hx_nin (heq ▸ hz)
    have hzy : z ≠ y := fun heq => hy_nin (List.mem_cons_of_mem x (heq ▸ hz))
    change z ∈ (P.M.edges.erase y).erase x
    exact (List.mem_erase_of_ne hzx).mpr ((List.mem_erase_of_ne hzy).mpr
      (hsub z (List.mem_cons_of_mem y (List.mem_cons_of_mem x hz))))
  | @trans l₁ l₂ l₃ h12 h23 ih1 ih2 =>
    intro P h hnd1 hsub1
    have hnd2 : l₂.Nodup := h12.nodup_iff.mp hnd1
    have hsub2 : ∀ x ∈ l₂, x ∈ P.M.edges := fun x hx => hsub1 x (h12.mem_iff.mpr hx)
    have hnd3 : l₃.Nodup := h23.nodup_iff.mp hnd2
    have hsub3 : ∀ x ∈ l₃, x ∈ P.M.edges := fun x hx => hsub2 x (h23.mem_iff.mpr hx)
    have hv1 := foldl_delete_valid l₁ P h hnd1 hsub1
    exact (ih1 P h hnd1 hsub1).trans hv1 (ih2 P h hnd2 hsub2)

theorem foldl_delete_contract_equiv (S : List Nat) :
    ∀ P : OriPackagedV, P.Valid → S.Nodup → (∀ x ∈ S, x ∈ P.M.edges) →
      ∀ e : Nat, e ∈ P.M.edges → e ∉ S →
      OriPackagedV.OriPackagedVEquiv ((S.foldl OriPackagedV.delete P).contract e)
        (S.foldl OriPackagedV.delete (P.contract e)) := by
  induction S with
  | nil =>
    intro P _ _ _ e _ _
    exact OriPackagedV.OriPackagedVEquiv.refl (P.contract e)
  | cons a as ih =>
    intro P h hnd hsub e he he_nin
    rcases List.nodup_cons.mp hnd with ⟨ha_nin, hnd_as⟩
    have ha : a ∈ P.M.edges := hsub a (by simp)
    have hne : a ≠ e := fun heq => he_nin (by simp [heq])
    have he_nin_as : e ∉ as := fun hm => he_nin (by simp [hm])
    have he_Pa : e ∈ (P.delete a).M.edges := by
      change e ∈ P.M.edges.erase a; exact (List.mem_erase_of_ne hne.symm).mpr he
    have hsub_Pa : ∀ x ∈ as, x ∈ (P.delete a).M.edges := fun x hx => by
      have hxa : x ≠ a := fun heq => ha_nin (heq ▸ hx)
      change x ∈ P.M.edges.erase a; exact (List.mem_erase_of_ne hxa).mpr (hsub x (by simp [hx]))
    have h1 := ih (P.delete a) (h.delete ha) hnd_as hsub_Pa e he_Pa he_nin_as
    have h_dc := OriPackagedV.Valid.delete_contract_equiv h ha he hne
    have ha_Pc : a ∈ (P.contract e).M.edges := by
      rw [OriPackagedV.contract_M]
      change a ∈ P.M.edges.erase e; exact (List.mem_erase_of_ne hne).mpr ha
    have hv_l := foldl_delete_valid as ((P.delete a).contract e) ((h.delete ha).contract he_Pa) hnd_as (fun x hx => by
      rw [OriPackagedV.contract_M]
      change x ∈ (P.delete a).M.edges.erase e
      have hxe : x ≠ e := fun heq => he_nin_as (heq ▸ hx)
      exact (List.mem_erase_of_ne hxe).mpr (hsub_Pa x hx))
    have h2 := foldl_delete_congr as ((P.delete a).contract e) ((P.contract e).delete a)
      ((h.delete ha).contract he_Pa) ((h.contract he).delete ha_Pc) h_dc hnd_as (fun x hx => by
        rw [OriPackagedV.contract_M]
        change x ∈ (P.delete a).M.edges.erase e
        have hxe : x ≠ e := fun heq => he_nin_as (heq ▸ hx)
        exact (List.mem_erase_of_ne hxe).mpr (hsub_Pa x hx))
    have hv_top : ((as.foldl OriPackagedV.delete (P.delete a)).contract e).Valid :=
      (foldl_delete_valid as (P.delete a) (h.delete ha) hnd_as hsub_Pa).contract (by
        rw [foldl_delete_edges]
        exact (mem_foldl_erase (h.delete ha).mValid.edges_nodup).mpr ⟨he_Pa, he_nin_as⟩)
    exact h1.trans hv_top h2

theorem delete_theta (M : Premap) (f x : Nat) : (M.delete f).theta x = M.theta x := by
  have h_ori : (M.delete f).oriDual = M.oriDual := rfl
  unfold Premap.theta; rw [h_ori]

theorem delete_mu (P : OriPackagedV) (f e : Nat) : (P.delete f).mu e = P.mu e := by
  unfold OriPackagedV.mu
  dsimp only
  rw [OriPackagedV.delete_M, OriPackagedV.delete_blockOf, delete_theta]

theorem foldl_delete_mu (S : List Nat) (P : OriPackagedV) (e : Nat) :
    (S.foldl OriPackagedV.delete P).mu e = P.mu e := by
  induction S generalizing P with
  | nil => rfl
  | cons f fs ih => simp only [List.foldl_cons]; rw [ih (P.delete f), delete_mu]

theorem Phi_pm_vars_equiv {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedV.OriPackagedVEquiv P₁ P₂) (pref : Bool) :
    (Phi_pm_vars P₁ pref).Perm (Phi_pm_vars P₂ pref) := by
  unfold Phi_pm_vars
  rw [heq.nullity_eq h₁ h₂]
  apply List.Perm.append (List.Perm.refl _)
  have hreps := heq.compReps_perm h₁ h₂
  have hmap_eq : (P₁.compReps.map (fun r =>
      if pref then PMVar.yComp (P₁.isCompOrientableB r) (P₁.compGamma r)
      else PMVar.xComp (P₁.isCompOrientableB r) (P₁.compGamma r))) =
      (P₁.compReps.map (fun r =>
      if pref then PMVar.yComp (P₂.isCompOrientableB r) (P₂.compGamma r)
      else PMVar.xComp (P₂.isCompOrientableB r) (P₂.compGamma r))) := by
    apply List.map_congr_left
    intro r hr
    have hr1 : r ∈ P₁.blockIds := ((OriPackagedV.mem_compReps_iff h₁).mp hr).1
    have hr2 : r ∈ P₂.blockIds := heq.blockIds_perm.mem_iff.mp hr1
    have hgamma := heq.compGamma_eq h₁ h₂ r
    have hori : P₁.isCompOrientableB r = P₂.isCompOrientableB r := by
      rw [Bool.eq_iff_iff, OriPackagedV.isCompOrientableB_iff h₁ hr1,
          OriPackagedV.isCompOrientableB_iff h₂ hr2]
      exact heq.isCompOrientable_iff h₁ h₂ r
    rw [hgamma, hori]
  rw [hmap_eq]
  exact hreps.map _

theorem replicate_add {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add]; simp only [List.replicate_succ, List.cons_append, ih]

theorem Phi_pm_vars_contract {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    (pref : Bool) :
    (List.replicate (2 - P.mu e) (if pref then PMVar.yGlobal else PMVar.xGlobal) ++
      Phi_pm_vars (P.contract e) pref).Perm (Phi_pm_vars P pref) := by
  have hc := h.contract he
  unfold Phi_pm_vars
  have hnul := OriPackagedV.contract_nullity h he
  have hrep_perm : (List.replicate (2 - P.mu e) (if pref then PMVar.yGlobal else PMVar.xGlobal) ++
      List.replicate (P.contract e).nullity (if pref then PMVar.yGlobal else PMVar.xGlobal)).Perm
      (List.replicate P.nullity (if pref then PMVar.yGlobal else PMVar.xGlobal)) := by
    rw [← replicate_add, Nat.add_comm, hnul]
  have hcreps := OriPackagedV.contract_compReps_perm h he
  have hmap_eq : ((P.contract e).compReps.map (fun r =>
      if pref then PMVar.yComp ((P.contract e).isCompOrientableB r) ((P.contract e).compGamma r)
      else PMVar.xComp ((P.contract e).isCompOrientableB r) ((P.contract e).compGamma r))) =
      ((P.contract e).compReps.map (fun r =>
      if pref then PMVar.yComp (P.isCompOrientableB r) (P.compGamma r)
      else PMVar.xComp (P.isCompOrientableB r) (P.compGamma r))) := by
    apply List.map_congr_left
    intro r hr_c
    have hr_P : r ∈ P.compReps := hcreps.mem_iff.mp hr_c
    have hr1 : r ∈ P.blockIds := ((OriPackagedV.mem_compReps_iff h).mp hr_P).1
    have hr2 : r ∈ (P.contract e).blockIds := ((OriPackagedV.mem_compReps_iff hc).mp hr_c).1
    have hgamma := OriPackagedV.contract_compGamma_eq h he hr_P
    have hori : (P.contract e).isCompOrientableB r = P.isCompOrientableB r := by
      rw [Bool.eq_iff_iff, OriPackagedV.isCompOrientableB_iff hc hr2,
          OriPackagedV.isCompOrientableB_iff h hr1]
      exact OriPackagedV.contract_isCompOrientable_iff h he hr_P
    rw [hgamma, hori]
  have hcomp_perm : ((P.contract e).compReps.map (fun r =>
      if pref then PMVar.yComp ((P.contract e).isCompOrientableB r) ((P.contract e).compGamma r)
      else PMVar.xComp ((P.contract e).isCompOrientableB r) ((P.contract e).compGamma r))).Perm
      (P.compReps.map (fun r =>
      if pref then PMVar.yComp (P.isCompOrientableB r) (P.compGamma r)
      else PMVar.xComp (P.isCompOrientableB r) (P.compGamma r))) := by
    rw [hmap_eq]; exact hcreps.map _
  rw [← List.append_assoc]
  exact hrep_perm.append hcomp_perm

theorem eval_Phi_pm_equiv {P₁ P₂ : OriPackagedV} (h₁ : P₁.Valid) (h₂ : P₂.Valid)
    (heq : OriPackagedV.OriPackagedVEquiv P₁ P₂) (pref : Bool)
    {R : Type} (ops : CommRingOps R) (val : PMVar → R) :
    prodListR ops ((Phi_pm_vars P₁ pref).map val) = prodListR ops ((Phi_pm_vars P₂ pref).map val) :=
  prodListR_perm ops ((Phi_pm_vars_equiv h₁ h₂ heq pref).map val)

theorem eval_Phi_pm_contract {P : OriPackagedV} (h : P.Valid) {e : Nat} (he : e ∈ P.M.edges)
    (pref : Bool) {R : Type} (ops : CommRingOps R) (val : PMVar → R) :
    ops.mul (powR ops (val (if pref then PMVar.yGlobal else PMVar.xGlobal)) (2 - P.mu e))
      (prodListR ops ((Phi_pm_vars (P.contract e) pref).map val)) =
    prodListR ops ((Phi_pm_vars P pref).map val) := by
  have h1 := prodListR_perm ops ((Phi_pm_vars_contract h he pref).map val)
  rw [List.map_append, List.map_replicate, prodListR_append, prodListR_replicate] at h1
  exact h1

theorem sumListR_subsets_perm {R : Type} (ops : CommRingOps R) (F : List Nat → R)
    (hF : ∀ A₁ A₂, A₁.Perm A₂ → F A₁ = F A₂) :
    ∀ {es₁ es₂ : List Nat}, es₁.Perm es₂ →
      sumListR ops ((subsets es₁).map F) = sumListR ops ((subsets es₂).map F) := by
  intro es₁ es₂ hp
  induction hp generalizing F with
  | nil => rfl
  | @cons a l₁ l₂ hp ih =>
    simp only [subsets, List.map_append, sumListR_append, List.map_map, Function.comp_def]
    rw [ih F hF, ih (fun A => F (a :: A)) (fun A₁ A₂ hA => hF _ _ (List.Perm.cons a hA))]
  | @swap x y l =>
    simp only [subsets, List.map_append, List.map_map, Function.comp_def, sumListR_append]
    have h4 : sumListR ops ((subsets l).map (fun A => F (y :: x :: A))) =
        sumListR ops ((subsets l).map (fun A => F (x :: y :: A))) :=
      sumListR_map_congr ops (fun A _ => hF _ _ (List.Perm.swap x y A))
    rw [h4, ops.add_assoc (sumListR ops ((subsets l).map F)),
        ops.add_assoc (sumListR ops ((subsets l).map F))]
    congr 1
    rw [← ops.add_assoc, ← ops.add_assoc]
    congr 1
    exact ops.add_comm _ _
  | trans _ _ ih1 ih2 => exact (ih1 F hF).trans (ih2 F hF)

theorem sumListR_subsets_flip {R : Type} (ops : CommRingOps R) :
    ∀ (es : List Nat), es.Nodup →
      ∀ (F : List Nat → List Nat → R),
      sumListR ops ((subsets es).map (fun A =>
        F (es.filter (fun x => !A.contains x)) (es.filter (fun x => A.contains x)))) =
      sumListR ops ((subsets es).map (fun A =>
        F (es.filter (fun x => A.contains x)) (es.filter (fun x => !A.contains x)))) := by
  intro es
  induction es with
  | nil => intro _ F; rfl
  | cons e es ih =>
    intro hnd F
    rcases List.nodup_cons.mp hnd with ⟨he_nin, hnd_es⟩
    have h_not_in : ∀ A ∈ subsets es,
        (e :: es).filter (fun x => !A.contains x) = e :: es.filter (fun x => !A.contains x) ∧
        (e :: es).filter (fun x => A.contains x) = es.filter (fun x => A.contains x) := by
      intro A hA
      have heA : e ∉ A := fun hm => he_nin (mem_subsets_subset hA e hm)
      have hce : A.contains e = false := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp heA)
      simp only [List.filter_cons, hce, Bool.not_false, ↓reduceIte]
      constructor <;> simp
    have h_in : ∀ A ∈ subsets es,
        (e :: es).filter (fun x => !(e :: A).contains x) = es.filter (fun x => !A.contains x) ∧
        (e :: es).filter (fun x => (e :: A).contains x) = e :: es.filter (fun x => A.contains x) := by
      intro A hA
      have hce : (e :: A).contains e = true := List.contains_iff_mem.mpr (by simp)
      have hfilt1 : es.filter (fun x => !(e :: A).contains x) = es.filter (fun x => !A.contains x) := by
        apply List.filter_congr
        intro x hx
        have hne : x ≠ e := fun heq => he_nin (heq ▸ hx)
        have hcon : (e :: A).contains x = A.contains x := by
          rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_cons]
          exact ⟨fun h => h.elim (fun h1 => absurd h1 hne) id, Or.inr⟩
        rw [hcon]
      have hfilt2 : es.filter (fun x => (e :: A).contains x) = es.filter (fun x => A.contains x) := by
        apply List.filter_congr
        intro x hx
        have hne : x ≠ e := fun heq => he_nin (heq ▸ hx)
        rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_cons]
        exact ⟨fun h => h.elim (fun h1 => absurd h1 hne) id, Or.inr⟩
      simp only [List.filter_cons, hce, Bool.not_true, ↓reduceIte, hfilt1, hfilt2]
      constructor <;> simp
    simp only [subsets, List.map_append, List.map_map, Function.comp_def, sumListR_append]
    have hL1 : sumListR ops ((subsets es).map (fun A =>
        F ((e :: es).filter (fun x => !A.contains x)) ((e :: es).filter (fun x => A.contains x)))) =
        sumListR ops ((subsets es).map (fun A =>
          F (e :: es.filter (fun x => !A.contains x)) (es.filter (fun x => A.contains x)))) :=
      sumListR_map_congr ops (fun A hA => by rw [(h_not_in A hA).1, (h_not_in A hA).2])
    have hL2 : sumListR ops ((subsets es).map (fun A =>
        F ((e :: es).filter (fun x => !(e :: A).contains x)) ((e :: es).filter (fun x => (e :: A).contains x)))) =
        sumListR ops ((subsets es).map (fun A =>
          F (es.filter (fun x => !A.contains x)) (e :: es.filter (fun x => A.contains x)))) :=
      sumListR_map_congr ops (fun A hA => by rw [(h_in A hA).1, (h_in A hA).2])
    have hR1 : sumListR ops ((subsets es).map (fun A =>
        F ((e :: es).filter (fun x => A.contains x)) ((e :: es).filter (fun x => !A.contains x)))) =
        sumListR ops ((subsets es).map (fun A =>
          F (es.filter (fun x => A.contains x)) (e :: es.filter (fun x => !A.contains x)))) :=
      sumListR_map_congr ops (fun A hA => by rw [(h_not_in A hA).1, (h_not_in A hA).2])
    have hR2 : sumListR ops ((subsets es).map (fun A =>
        F ((e :: es).filter (fun x => (e :: A).contains x)) ((e :: es).filter (fun x => !(e :: A).contains x)))) =
        sumListR ops ((subsets es).map (fun A =>
          F (e :: es.filter (fun x => A.contains x)) (es.filter (fun x => !A.contains x)))) :=
      sumListR_map_congr ops (fun A hA => by rw [(h_in A hA).1, (h_in A hA).2])
    rw [hL1, hL2, hR1, hR2]
    have ih1 := ih hnd_es (fun X Y => F (e :: X) Y)
    have ih2 := ih hnd_es (fun X Y => F X (e :: Y))
    rw [ih1, ← ih2, ops.add_comm]

theorem Phi_pm_edgeless_vars {P : OriPackagedV} (h : P.Valid) (hed : P.M.edges = [])
    (pref : Bool) {R : Type} (ops : CommRingOps R) (val : PMVar → R) :
    prodListR ops ((Phi_pm_vars P pref).map val) =
      prodListR ops (P.blockIds.map (fun b => val (if pref
        then PMVar.yComp (!P.blockNo b) (1 + (P.blockW b : Int) - (OriPackagedV.countVal b P.isoBlocks : Int))
        else PMVar.xComp (!P.blockNo b) (1 + (P.blockW b : Int) - (OriPackagedV.countVal b P.isoBlocks : Int))))) := by
  have hed_reach : ∀ u v, P.ReachV u v → u = v := fun u v huv => by
    induction huv with
    | refl => rfl
    | @step _ _ f hf => rw [hed] at hf; simp at hf
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hreps_perm : P.compReps.Perm P.blockIds := by
    apply nodup_perm_of_mem_iff _ _ (OriPackagedV.compReps_nodup h) h.blockIdsNodup
    intro r
    rw [OriPackagedV.mem_compReps_iff h]
    exact ⟨fun hr => hr.1, fun hr => ⟨hr, fun b' _ hbr => by rw [hed_reach b' r hbr]; exact Nat.le_refl _⟩⟩
  have hnul : P.nullity = 0 := by
    unfold OriPackagedV.nullity
    rw [hed, List.length_nil, hreps_perm.length_eq]; omega
  unfold Phi_pm_vars
  rw [hnul, List.replicate_zero, List.nil_append, prodListR_perm ops ((hreps_perm.map _).map val), List.map_map]
  apply prodListR_map_congr ops
  intro b hb
  have hcb_perm : P.compBlocks b = [b] ∨ (P.compBlocks b).Perm [b] := by
    right
    have hnd : (P.compBlocks b).Nodup := h.blockIdsNodup.sublist List.filter_sublist
    apply nodup_perm_of_mem_iff _ _ hnd (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
    intro z
    unfold OriPackagedV.compBlocks
    rw [List.mem_filter, OriPackagedV.reachVB_iff h, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨_, hrz⟩; exact (hed_reach b z hrz).symm
    · rintro rfl; exact ⟨hb, OriPackagedV.ReachV.refl hb⟩
  have hcb_perm' : (P.compBlocks b).Perm [b] := by
    rcases hcb_perm with h1 | h2
    · rw [h1]
    · exact h2
  have hce_nil : P.compEdges b = [] := by
    unfold OriPackagedV.compEdges
    rw [hed]; rfl
  have hori_eq : P.isCompOrientableB b = !P.blockNo b := by
    rw [Bool.eq_iff_iff, OriPackagedV.isCompOrientableB_iff h hb]
    unfold OriPackagedV.isCompOrientable
    constructor
    · rintro ⟨hno, _⟩
      have hbb : P.blockNo b = false := hno b (hcb_perm'.mem_iff.mpr (by simp))
      rw [hbb]; rfl
    · intro hnb
      have hbb : P.blockNo b = false := by cases h_b : P.blockNo b <;> simp_all
      refine ⟨fun z hz => ?_, fun _ => true, fun e he => by rw [hce_nil] at he; simp at he⟩
      have hz_eq := hcb_perm'.mem_iff.mp hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz_eq
      rw [hz_eq, hbb]
  have hgamma_eq : P.compGamma b =
      1 + (P.blockW b : Int) - (OriPackagedV.countVal b P.isoBlocks : Int) := by
    unfold OriPackagedV.compGamma
    have hce_len : (P.compEdges b).length = 0 := by rw [hce_nil]; rfl
    have hcb_len : (P.compBlocks b).length = 1 := hcb_perm'.length_eq
    have hcw_eq : P.compW b = P.blockW b := by
      unfold OriPackagedV.compW
      rw [OriPackagedV.foldl_add_perm hcb_perm']
      simp
    have hb_cnt : (P.compSubPremap b).bCount = P.compIsoCount b := by
      unfold Premap.bCount
      have hcr_nil : (P.compSubPremap b).crosses = [] := by
        unfold Premap.crosses OriPackagedV.compSubPremap; rw [hce_nil]; rfl
      rw [hcr_nil]
      have hcc0 : cycleCount (P.compSubPremap b).phi [] = 0 := by
        unfold cycleCount; rfl
      rw [hcc0]; simp [OriPackagedV.compSubPremap]
    have hiso_eq : P.compIsoCount b = OriPackagedV.countVal b P.isoBlocks := by
      unfold OriPackagedV.compIsoCount
      have h_filt_eq : P.isoBlocks.filter (P.reachVB b) = P.isoBlocks.filter (fun z => z == b) := by
        have hgen : ∀ l : List Nat, (∀ z ∈ l, z ∈ P.blockIds) →
            l.filter (P.reachVB b) = l.filter (fun z => z == b) := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons z zs ih =>
            intro hl
            simp only [List.filter_cons]
            have hz_ids : z ∈ P.blockIds := hl z (by simp)
            have hrb_eq : P.reachVB b z = (z == b) := by
              rw [Bool.eq_iff_iff, OriPackagedV.reachVB_iff h, beq_iff_eq]
              exact ⟨fun hrz => (hed_reach b z hrz).symm, fun hzb => hzb.symm ▸ OriPackagedV.ReachV.refl hb⟩
            rw [hrb_eq]
            by_cases hzb : (z == b) = true
            · rw [if_pos hzb, if_pos hzb, ih (fun w hw => hl w (by simp [hw]))]
            · rw [if_neg hzb, if_neg hzb, ih (fun w hw => hl w (by simp [hw]))]
        exact hgen P.isoBlocks h.isoMem
      rw [h_filt_eq]; rfl
    rw [hce_len, hcb_len, hcw_eq, hb_cnt, hiso_eq]
    omega
  dsimp only [Function.comp_def]
  rw [hori_eq, hgamma_eq]

theorem T_pm_edgeless {G : OriPackaged} (h : G.Valid) (hed : G.edges = [])
    {R : Type} (ops : CommRingOps R) (val : PMVar → R) :
    evalPoly ops val (T_pm G) =
      ops.mul
        (prodListR ops (G.vPack.blockIds.map (fun b =>
          val (PMVar.yComp (!G.vPack.blockNo b) (1 + (G.vPack.blockW b : Int) - (OriPackagedV.countVal b G.vPack.isoBlocks : Int))))))
        (prodListR ops (G.fPack.blockIds.map (fun b =>
          val (PMVar.xComp (!G.fPack.blockNo b) (1 + (G.fPack.blockW b : Int) - (OriPackagedV.countVal b G.fPack.isoBlocks : Int)))))) := by
  have hed_f : G.fPack.M.edges = [] := by rw [h.2.2]; exact hed
  unfold evalPoly T_pm
  rw [hed]
  simp only [subsets, delNotIn, delIn, List.filter_nil, List.foldl_nil, List.map_cons, List.map_nil,
    sumListR, ops.add_zero, ops.ofInt_one, ops.one_mul, List.map_append, prodListR_append]
  rw [Phi_pm_edgeless_vars h.1 hed true ops val, Phi_pm_edgeless_vars h.2.1 hed_f false ops val]
  rfl

theorem T_pm_duality {G : OriPackaged} (h : G.Valid)
    {R : Type} (ops : CommRingOps R) (val : PMVar → R) :
    evalPoly ops val (T_pm G.dual) = evalPoly ops (fun v => val v.dualSwap) (T_pm G) := by
  have h_ed_dual : G.dual.edges = G.edges := by
    change G.fPack.M.edges = G.vPack.M.edges
    rw [h.2.2]; rfl
  have h_nd : G.edges.Nodup := h.1.mValid.edges_nodup
  unfold evalPoly T_pm
  rw [h_ed_dual]
  simp only [List.map_map, Function.comp_def]
  let F : List Nat → List Nat → R := fun S_v S_f =>
    ops.mul
      (prodListR ops ((Phi_pm_vars (S_v.foldl OriPackagedV.delete G.fPack) true).map val))
      (prodListR ops ((Phi_pm_vars (S_f.foldl OriPackagedV.delete G.vPack) false).map val))
  have hL : sumListR ops ((subsets G.edges).map (fun A =>
      ops.mul (ops.ofInt 1) (prodListR ops ((Phi_pm_vars (delNotIn A G.edges G.dual.vPack) true ++
        Phi_pm_vars (delIn A G.edges G.dual.fPack) false).map val)))) =
      sumListR ops ((subsets G.edges).map (fun A =>
        F (G.edges.filter (fun x => !A.contains x)) (G.edges.filter (fun x => A.contains x)))) := by
    apply sumListR_map_congr ops
    intro A _
    dsimp only [F, delNotIn, delIn, OriPackaged.dual]
    rw [ops.ofInt_one, ops.one_mul, List.map_append, prodListR_append]
  have hR : sumListR ops ((subsets G.edges).map (fun A =>
      ops.mul (ops.ofInt 1) (prodListR ops ((Phi_pm_vars (delNotIn A G.edges G.vPack) true ++
        Phi_pm_vars (delIn A G.edges G.fPack) false).map (fun v => val v.dualSwap))))) =
      sumListR ops ((subsets G.edges).map (fun A =>
        F (G.edges.filter (fun x => A.contains x)) (G.edges.filter (fun x => !A.contains x)))) := by
    apply sumListR_map_congr ops
    intro A _
    dsimp only [F, delNotIn, delIn]
    rw [ops.ofInt_one, ops.one_mul, List.map_append, prodListR_append, ops.mul_comm]
    have h_swap : ∀ (P : OriPackagedV) (b : Bool),
        (Phi_pm_vars P b).map (fun v => val v.dualSwap) = (Phi_pm_vars P (!b)).map val := fun P b => by
      unfold Phi_pm_vars
      simp only [List.map_append, List.map_replicate, List.map_map]
      congr 1
      · cases b <;> rfl
      · apply List.map_congr_left
        intro r _
        cases b <;> rfl
    rw [h_swap _ true, h_swap _ false]
    rfl
  rw [hL, hR]
  exact sumListR_subsets_flip ops G.edges h_nd F

theorem T_pm_dc {G : OriPackaged} (h : G.Valid) {e : Nat} (he : e ∈ G.edges)
    {R : Type} (ops : CommRingOps R) (val : PMVar → R) :
    evalPoly ops val (T_pm G) =
      ops.add
        (ops.mul (powR ops (val PMVar.xGlobal) (2 - G.eta e)) (evalPoly ops val (T_pm (G.delete e))))
        (ops.mul (powR ops (val PMVar.yGlobal) (2 - G.mu e)) (evalPoly ops val (T_pm (G.contract e)))) := by
  let es' := G.edges.erase e
  have hnd : G.edges.Nodup := h.1.mValid.edges_nodup
  have he_nin : e ∉ es' := hnd.not_mem_erase
  have hnd_es' : es'.Nodup := hnd.erase e
  have h_perm_e : G.edges.Perm (e :: es') := List.perm_cons_erase he
  have h_del_edges : (G.delete e).edges = es' := rfl
  have h_con_edges : (G.contract e).edges = es' := by
    change (G.vPack.contract e).M.edges = es'
    rw [OriPackagedV.contract_M]; rfl
  have he_f : e ∈ G.fPack.M.edges := by rw [h.2.2]; exact he
  let termFn : List Nat → R := fun A =>
    ops.mul
      (prodListR ops ((Phi_pm_vars ((G.edges.filter (fun x => !A.contains x)).foldl OriPackagedV.delete G.vPack) true).map val))
      (prodListR ops ((Phi_pm_vars ((G.edges.filter (fun x => A.contains x)).foldl OriPackagedV.delete G.fPack) false).map val))
  have h_term_perm : ∀ A₁ A₂, A₁.Perm A₂ → termFn A₁ = termFn A₂ := by
    intro A₁ A₂ hA
    have hc1 : ∀ x, A₁.contains x = A₂.contains x := fun x => by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact hA.mem_iff
    have hf1 : G.edges.filter (fun x => !A₁.contains x) = G.edges.filter (fun x => !A₂.contains x) :=
      List.filter_congr (fun x _ => by rw [hc1 x])
    have hf2 : G.edges.filter (fun x => A₁.contains x) = G.edges.filter (fun x => A₂.contains x) :=
      List.filter_congr (fun x _ => by rw [hc1 x])
    dsimp only [termFn]; rw [hf1, hf2]
  have h_eval_G : evalPoly ops val (T_pm G) = sumListR ops ((subsets G.edges).map termFn) := by
    unfold evalPoly T_pm
    simp only [List.map_map, Function.comp_def]
    apply sumListR_map_congr ops
    intro A _
    dsimp only [termFn, delNotIn, delIn]
    rw [ops.ofInt_one, ops.one_mul, List.map_append, prodListR_append]
  have h_split : sumListR ops ((subsets G.edges).map termFn) =
      sumListR ops ((subsets (e :: es')).map termFn) :=
    sumListR_subsets_perm ops termFn h_term_perm h_perm_e
  rw [h_eval_G, h_split]
  simp only [subsets, List.map_append, List.map_map, Function.comp_def, sumListR_append]
  have h_not_e_branch : sumListR ops ((subsets es').map termFn) =
      ops.mul (powR ops (val PMVar.xGlobal) (2 - G.eta e)) (evalPoly ops val (T_pm (G.delete e))) := by
    unfold evalPoly T_pm
    rw [h_del_edges, List.map_map, sumListR_mul_left, List.map_map]
    simp only [Function.comp_def]
    apply sumListR_map_congr ops
    intro A hA
    have heA : e ∉ A := fun hm => he_nin (mem_subsets_subset hA e hm)
    have hS1_perm : (G.edges.filter (fun x => !A.contains x)).Perm (e :: es'.filter (fun x => !A.contains x)) := by
      have hp := h_perm_e.filter (fun x => !A.contains x)
      have hce : A.contains e = false := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp heA)
      rw [List.filter_cons, hce] at hp
      exact hp
    have hS2_perm : (G.edges.filter (fun x => A.contains x)).Perm (es'.filter (fun x => A.contains x)) := by
      have hp := h_perm_e.filter (fun x => A.contains x)
      have hce : A.contains e = false := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp heA)
      rw [List.filter_cons, hce] at hp
      exact hp
    have hnd1 : (G.edges.filter (fun x => !A.contains x)).Nodup := hnd.sublist List.filter_sublist
    have hnd2 : (G.edges.filter (fun x => A.contains x)).Nodup := hnd.sublist List.filter_sublist
    have hnd2' : (es'.filter (fun x => A.contains x)).Nodup := hnd_es'.sublist List.filter_sublist
    have hsub1 : ∀ x ∈ G.edges.filter (fun x => !A.contains x), x ∈ G.vPack.M.edges :=
      fun x hx => (List.mem_filter.mp hx).1
    have hsub2 : ∀ x ∈ G.edges.filter (fun x => A.contains x), x ∈ G.fPack.M.edges :=
      fun x hx => by rw [h.2.2]; exact (List.mem_filter.mp hx).1
    have hsub2' : ∀ x ∈ es'.filter (fun x => A.contains x), x ∈ G.fPack.M.edges :=
      fun x hx => by rw [h.2.2]; exact List.mem_of_mem_erase (List.mem_filter.mp hx).1
    have heq_v := foldl_delete_perm hS1_perm G.vPack h.1 hnd1 hsub1
    have hv_v1 := foldl_delete_valid _ G.vPack h.1 hnd1 hsub1
    have hv_v2 := foldl_delete_valid (e :: es'.filter (fun x => !A.contains x)) G.vPack h.1
      (hS1_perm.nodup_iff.mp hnd1) (fun x hx => hsub1 x (hS1_perm.mem_iff.mpr hx))
    have h_phi_v := eval_Phi_pm_equiv hv_v1 hv_v2 heq_v true ops val
    have heq_f1 := foldl_delete_perm hS2_perm G.fPack h.2.1 hnd2 hsub2
    have hv_f1 := foldl_delete_valid _ G.fPack h.2.1 hnd2 hsub2
    have hv_f2 := foldl_delete_valid (es'.filter (fun x => A.contains x)) G.fPack h.2.1 hnd2' hsub2'
    have h_phi_f1 := eval_Phi_pm_equiv hv_f1 hv_f2 heq_f1 false ops val
    let P_sub_f := (es'.filter (fun x => A.contains x)).foldl OriPackagedV.delete G.fPack
    have he_nin_f2 : e ∉ es'.filter (fun x => A.contains x) :=
      fun hm => he_nin (List.mem_filter.mp hm).1
    have he_Psub_f : e ∈ P_sub_f.M.edges := by
      dsimp only [P_sub_f]; rw [foldl_delete_edges]
      exact (mem_foldl_erase h.2.1.mValid.edges_nodup).mpr ⟨he_f, he_nin_f2⟩
    have h_mu_f : P_sub_f.mu e = G.eta e := foldl_delete_mu _ G.fPack e
    have h_con_f := eval_Phi_pm_contract hv_f2 he_Psub_f false ops val
    rw [h_mu_f] at h_con_f
    have heq_fc := foldl_delete_contract_equiv (es'.filter (fun x => A.contains x)) G.fPack h.2.1 hnd2' hsub2' e he_f he_nin_f2
    have hv_fc1 := hv_f2.contract he_Psub_f
    have hv_fc2 := foldl_delete_valid (es'.filter (fun x => A.contains x)) (G.fPack.contract e) (h.2.1.contract he_f) hnd2' (fun x hx => by
      rw [OriPackagedV.contract_M]
      change x ∈ G.fPack.M.edges.erase e
      have hxe : x ≠ e := fun heq => he_nin_f2 (heq ▸ hx)
      exact (List.mem_erase_of_ne hxe).mpr (hsub2' x hx))
    have h_phi_fc := eval_Phi_pm_equiv hv_fc1 hv_fc2 heq_fc false ops val
    dsimp only [termFn, delNotIn, delIn, OriPackaged.delete]
    rw [ops.ofInt_one, ops.one_mul, List.map_append, prodListR_append]
    rw [h_phi_v, h_phi_f1, ← h_con_f, h_phi_fc]
    rw [if_neg (by decide : ¬(false = true)), List.foldl_cons]
    rw [← ops.mul_assoc, ops.mul_comm (prodListR ops _), ops.mul_assoc]
  have h_in_e_branch : sumListR ops ((subsets es').map (fun A => termFn (e :: A))) =
      ops.mul (powR ops (val PMVar.yGlobal) (2 - G.mu e)) (evalPoly ops val (T_pm (G.contract e))) := by
    unfold evalPoly T_pm
    rw [h_con_edges, List.map_map, sumListR_mul_left, List.map_map]
    simp only [Function.comp_def]
    apply sumListR_map_congr ops
    intro A hA
    have hS1_perm : (G.edges.filter (fun x => !(e :: A).contains x)).Perm (es'.filter (fun x => !A.contains x)) := by
      have hp := h_perm_e.filter (fun x => !(e :: A).contains x)
      have hce : (e :: A).contains e = true := List.contains_iff_mem.mpr (by simp)
      have hfilt : es'.filter (fun x => !(e :: A).contains x) = es'.filter (fun x => !A.contains x) := by
        apply List.filter_congr; intro x hx
        have hne : x ≠ e := fun heq => he_nin (heq ▸ hx)
        have hcon : (e :: A).contains x = A.contains x := by
          rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_cons]
          exact ⟨fun h1 => h1.elim (fun h2 => absurd h2 hne) id, Or.inr⟩
        rw [hcon]
      rw [List.filter_cons, hce, hfilt] at hp
      exact hp
    have hS2_perm : (G.edges.filter (fun x => (e :: A).contains x)).Perm (e :: es'.filter (fun x => A.contains x)) := by
      have hp := h_perm_e.filter (fun x => (e :: A).contains x)
      have hce : (e :: A).contains e = true := List.contains_iff_mem.mpr (by simp)
      have hfilt : es'.filter (fun x => (e :: A).contains x) = es'.filter (fun x => A.contains x) := by
        apply List.filter_congr; intro x hx
        have hne : x ≠ e := fun heq => he_nin (heq ▸ hx)
        rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_cons]
        exact ⟨fun h1 => h1.elim (fun h2 => absurd h2 hne) id, Or.inr⟩
      rw [List.filter_cons, hce, hfilt] at hp
      exact hp
    have hnd1 : (G.edges.filter (fun x => !(e :: A).contains x)).Nodup := hnd.sublist List.filter_sublist
    have hnd1' : (es'.filter (fun x => !A.contains x)).Nodup := hnd_es'.sublist List.filter_sublist
    have hnd2 : (G.edges.filter (fun x => (e :: A).contains x)).Nodup := hnd.sublist List.filter_sublist
    have hsub1 : ∀ x ∈ G.edges.filter (fun x => !(e :: A).contains x), x ∈ G.vPack.M.edges :=
      fun x hx => (List.mem_filter.mp hx).1
    have hsub1' : ∀ x ∈ es'.filter (fun x => !A.contains x), x ∈ G.vPack.M.edges :=
      fun x hx => List.mem_of_mem_erase (List.mem_filter.mp hx).1
    have hsub2 : ∀ x ∈ G.edges.filter (fun x => (e :: A).contains x), x ∈ G.fPack.M.edges :=
      fun x hx => by rw [h.2.2]; exact (List.mem_filter.mp hx).1
    have heq_f := foldl_delete_perm hS2_perm G.fPack h.2.1 hnd2 hsub2
    have hv_f1 := foldl_delete_valid _ G.fPack h.2.1 hnd2 hsub2
    have hv_f2 := foldl_delete_valid (e :: es'.filter (fun x => A.contains x)) G.fPack h.2.1
      (hS2_perm.nodup_iff.mp hnd2) (fun x hx => hsub2 x (hS2_perm.mem_iff.mpr hx))
    have h_phi_f := eval_Phi_pm_equiv hv_f1 hv_f2 heq_f false ops val
    have heq_v1 := foldl_delete_perm hS1_perm G.vPack h.1 hnd1 hsub1
    have hv_v1 := foldl_delete_valid _ G.vPack h.1 hnd1 hsub1
    have hv_v2 := foldl_delete_valid (es'.filter (fun x => !A.contains x)) G.vPack h.1 hnd1' hsub1'
    have h_phi_v1 := eval_Phi_pm_equiv hv_v1 hv_v2 heq_v1 true ops val
    let P_sub_v := (es'.filter (fun x => !A.contains x)).foldl OriPackagedV.delete G.vPack
    have he_nin_v2 : e ∉ es'.filter (fun x => !A.contains x) :=
      fun hm => he_nin (List.mem_filter.mp hm).1
    have he_Psub_v : e ∈ P_sub_v.M.edges := by
      dsimp only [P_sub_v]; rw [foldl_delete_edges]
      exact (mem_foldl_erase h.1.mValid.edges_nodup).mpr ⟨he, he_nin_v2⟩
    have h_mu_v : P_sub_v.mu e = G.mu e := foldl_delete_mu _ G.vPack e
    have h_con_v := eval_Phi_pm_contract hv_v2 he_Psub_v true ops val
    rw [h_mu_v] at h_con_v
    have heq_vc := foldl_delete_contract_equiv (es'.filter (fun x => !A.contains x)) G.vPack h.1 hnd1' hsub1' e he he_nin_v2
    have hv_vc1 := hv_v2.contract he_Psub_v
    have hv_vc2 := foldl_delete_valid (es'.filter (fun x => !A.contains x)) (G.vPack.contract e) (h.1.contract he) hnd1' (fun x hx => by
      rw [OriPackagedV.contract_M]
      change x ∈ G.vPack.M.edges.erase e
      have hxe : x ≠ e := fun heq => he_nin_v2 (heq ▸ hx)
      exact (List.mem_erase_of_ne hxe).mpr (hsub1' x hx))
    have h_phi_vc := eval_Phi_pm_equiv hv_vc1 hv_vc2 heq_vc true ops val
    dsimp only [termFn, delNotIn, delIn, OriPackaged.contract]
    rw [ops.ofInt_one, ops.one_mul, List.map_append, prodListR_append]
    rw [h_phi_v1, h_phi_f, ← h_con_v, h_phi_vc]
    rw [if_pos rfl, List.foldl_cons]
    rw [ops.mul_assoc]
  rw [h_not_e_branch, h_in_e_branch]

end TpmPoly

-- ============================================================================
-- Section 7: Universal Flow & Tension Recurrences + GLRV Agreement
-- ============================================================================

section FlowsTensions

open Premap RingEval

theorem RatQ_powR_eq_npow (x : RatQ) (n : Nat) :
    powR RatQ.commRingOps x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powR_succ, RatQ.npow_succ, ih]; rfl

theorem RatQ_sumListR_eq (xs : List RatQ) :
    sumListR RatQ.commRingOps xs = RatQ.sumList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumListR, RatQ.sumList, ih]; rfl

theorem RatQ_prodListR_eq (xs : List RatQ) :
    prodListR RatQ.commRingOps xs = RatQ.prodList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [prodListR, RatQ.prodList, ih]; rfl

theorem RatQ_negOnePow_add (a b : Nat) :
    RatQ.negOnePow (a + b) = RatQ.negOnePow a * RatQ.negOnePow b := by
  unfold RatQ.negOnePow
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab, RatQ.one_mul]
  · have hab : (a + b) % 2 = 1 := by omega
    simp [ha, hb, hab, RatQ.one_mul]
  · have hab : (a + b) % 2 = 1 := by omega
    simp [ha, hb, hab, RatQ.mul_one]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg, RatQ.one_mul]

theorem RatQ_negOnePow_sq (a : Nat) :
    RatQ.negOnePow a * RatQ.negOnePow a = 1 := by
  rw [← RatQ_negOnePow_add]
  unfold RatQ.negOnePow
  have hmod : (a + a) % 2 = 0 := by omega
  simp [hmod]

theorem RatQ_negOnePow_mul_prod_neg {α : Type} (l : List α) (f : α → RatQ) :
    RatQ.negOnePow l.length * RatQ.prodList (l.map (fun x => -f x)) =
      RatQ.prodList (l.map f) := by
  induction l with
  | nil => simp [RatQ.negOnePow, RatQ.prodList, RatQ.one_mul]
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, RatQ.prodList, RatQ.negOnePow_succ]
    calc (-RatQ.negOnePow xs.length) * ((-f x) * RatQ.prodList (xs.map (fun y => -f y)))
        = f x * (RatQ.negOnePow xs.length * RatQ.prodList (xs.map (fun y => -f y))) := by
          simp only [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg, RatQ.mul_assoc, RatQ.mul_left_comm]
      _ = f x * RatQ.prodList (xs.map f) := by rw [ih]

theorem RatQ_npow_one (n : Nat) : (1 : RatQ) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [RatQ.npow_succ, ih, RatQ.one_mul]

theorem RatQ_prodList_all_one {α : Type} (l : List α) (f : α → RatQ) (h : ∀ x ∈ l, f x = 1) :
    RatQ.prodList (l.map f) = 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, RatQ.prodList, h x (by simp), RatQ.one_mul]
    exact ih (fun z hz => h z (by simp [hz]))

def qVal (G : GroupSpec) : PMVar → RatQ
  | .xGlobal => 1
  | .yGlobal => -(RatQ.ofNat G.order)
  | .xComp _ _ => 1
  | .yComp ori g => -(RatQ.invNat G.order G.order_pos * charSum G ori g)

def pVal (G : GroupSpec) : PMVar → RatQ :=
  fun v => qVal G v.dualSwap

def q_Gamma (P : OriPackaged) (G : GroupSpec) : RatQ :=
  RatQ.negOnePow (P.edges.length + P.vPack.blockIds.length) *
    evalPoly RatQ.commRingOps (qVal G) (T_pm P)

def p_Gamma (P : OriPackaged) (G : GroupSpec) : RatQ :=
  RatQ.negOnePow (P.edges.length + P.fPack.blockIds.length) *
    evalPoly RatQ.commRingOps (pVal G) (T_pm P)

def q_GLRV (M : Premap) (G : GroupSpec) : RatQ :=
  RatQ.sumList ((subsets M.edges).map (fun A =>
    let sub := (M.edges.filter (fun x => !A.contains x)).foldl Premap.delete M
    let C_sub := OriPackagedV.ofPremap sub
    RatQ.negOnePow (M.edges.length - A.length) *
      RatQ.prodList (C_sub.compReps.map (fun r =>
        RatQ.zpowNatBase G.order G.order_pos (((C_sub.compEdges r).length : Int) - ((C_sub.compBlocks r).length : Int)) *
        charSum G (C_sub.isCompOrientableB r) (C_sub.compGamma r)))))

def p_GLRV (M : Premap) (G : GroupSpec) : RatQ :=
  q_GLRV M.dual G

theorem p_Gamma_eq_q_Gamma_dual {P : OriPackaged} (h : P.Valid) (G : GroupSpec) :
    p_Gamma P G = q_Gamma P.dual G := by
  unfold p_Gamma q_Gamma pVal
  have hed : P.dual.edges = P.edges := by
    change P.fPack.M.edges = P.vPack.M.edges
    rw [h.2.2]; rfl
  have hv : P.dual.vPack = P.fPack := rfl
  rw [hed, hv, T_pm_duality h RatQ.commRingOps (qVal G)]

theorem q_Gamma_dc {P : OriPackaged} (h : P.Valid) {e : Nat} (he : e ∈ P.edges) (G : GroupSpec) :
    q_Gamma P G = (RatQ.ofNat G.order) ^ (2 - P.mu e) * q_Gamma (P.contract e) G - q_Gamma (P.delete e) G := by
  have hdc := T_pm_dc h he RatQ.commRingOps (qVal G)
  have h1 : powR RatQ.commRingOps (qVal G PMVar.xGlobal) (2 - P.eta e) = 1 := by
    rw [RatQ_powR_eq_npow]; exact RatQ_npow_one _
  have h2 : powR RatQ.commRingOps (qVal G PMVar.yGlobal) (2 - P.mu e) = (-(RatQ.ofNat G.order)) ^ (2 - P.mu e) :=
    RatQ_powR_eq_npow _ _
  change evalPoly RatQ.commRingOps (qVal G) (T_pm P) =
      (powR RatQ.commRingOps (qVal G PMVar.xGlobal) (2 - P.eta e) * evalPoly RatQ.commRingOps (qVal G) (T_pm (P.delete e))) +
      (powR RatQ.commRingOps (qVal G PMVar.yGlobal) (2 - P.mu e) * evalPoly RatQ.commRingOps (qVal G) (T_pm (P.contract e))) at hdc
  rw [h1, h2, RatQ.one_mul] at hdc
  have h_ed_len : P.edges.length = (P.edges.erase e).length + 1 := by
    have hp := (List.perm_cons_erase he).length_eq
    simpa [List.length_cons] using hp
  have h_del_ed : (P.delete e).edges.length = (P.edges.erase e).length := rfl
  have h_con_ed : (P.contract e).edges.length = (P.edges.erase e).length := by
    change (P.vPack.contract e).M.edges.length = (P.edges.erase e).length
    rw [OriPackagedV.contract_M]; rfl
  have h_del_v : (P.delete e).vPack.blockIds.length = P.vPack.blockIds.length := rfl
  have h_sg_del : RatQ.negOnePow (P.edges.length + P.vPack.blockIds.length) =
      -RatQ.negOnePow ((P.delete e).edges.length + (P.delete e).vPack.blockIds.length) := by
    rw [h_ed_len, h_del_ed, h_del_v]
    have hexp : (P.edges.erase e).length + 1 + P.vPack.blockIds.length =
        ((P.edges.erase e).length + P.vPack.blockIds.length) + 1 := by omega
    rw [hexp, RatQ.negOnePow_succ]
  unfold q_Gamma
  rw [hdc, RatQ.left_distrib, RatQ.add_comm]
  rw [RatQ.sub_eq_add_neg]
  congr 1
  · by_cases hsame : P.vPack.blockOf (4 * e) = P.vPack.blockOf (P.vPack.M.theta (4 * e))
    · have hmu : P.mu e = 1 := by
        unfold OriPackaged.mu OriPackagedV.mu; dsimp only
        rw [if_pos (beq_iff_eq.mpr hsame)]
      have h_con_v : (P.contract e).vPack.blockIds.length = P.vPack.blockIds.length := by
        change (P.vPack.contract e).blockIds.length = P.vPack.blockIds.length
        rw [OriPackagedV.contract_eq_same P.vPack e hsame]
      have h_sg_con : RatQ.negOnePow (P.edges.length + P.vPack.blockIds.length) =
          -RatQ.negOnePow ((P.contract e).edges.length + (P.contract e).vPack.blockIds.length) := by
        rw [h_ed_len, h_con_ed, h_con_v]
        have hexp : (P.edges.erase e).length + 1 + P.vPack.blockIds.length =
            ((P.edges.erase e).length + P.vPack.blockIds.length) + 1 := by omega
        rw [hexp, RatQ.negOnePow_succ]
      rw [hmu]
      simp only [Nat.reduceSub, RatQ.npow_succ, RatQ.npow_zero, RatQ.mul_one]
      rw [h_sg_con]
      simp only [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg, RatQ.mul_assoc, RatQ.mul_left_comm]
    · have hmu : P.mu e = 2 := by
        unfold OriPackaged.mu OriPackagedV.mu; dsimp only
        have hf : (P.vPack.blockOf (4 * e) == P.vPack.blockOf (P.vPack.M.theta (4 * e))) = false :=
          Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsame)
        rw [if_neg (by rw [hf]; simp)]
      have ha_e : 4 * e ∈ P.vPack.M.crosses := by
        unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa [OriPackaged.edges] using he
      have hbu_m : P.vPack.blockOf (4 * e) ∈ P.vPack.blockIds := h.1.blockOfMem _ ha_e
      have hbv_m : P.vPack.blockOf (P.vPack.M.theta (4 * e)) ∈ P.vPack.blockIds :=
        h.1.blockOfMem _ (Premap.Valid.crosses_mem_theta ha_e)
      have hdrop_m : max (P.vPack.blockOf (4 * e)) (P.vPack.blockOf (P.vPack.M.theta (4 * e))) ∈ P.vPack.blockIds := by
        by_cases hle : P.vPack.blockOf (4 * e) ≤ P.vPack.blockOf (P.vPack.M.theta (4 * e))
        · rw [Nat.max_eq_right hle]; exact hbv_m
        · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]; exact hbu_m
      have h_con_v : (P.contract e).vPack.blockIds.length + 1 = P.vPack.blockIds.length := by
        change (P.vPack.contract e).blockIds.length + 1 = P.vPack.blockIds.length
        rw [OriPackagedV.contract_eq_diff P.vPack e hsame]
        have hp := (List.perm_cons_erase hdrop_m).length_eq
        simpa [List.length_cons] using hp.symm
      have h_sg_con : RatQ.negOnePow (P.edges.length + P.vPack.blockIds.length) =
          RatQ.negOnePow ((P.contract e).edges.length + (P.contract e).vPack.blockIds.length) := by
        rw [h_ed_len, h_con_ed, ← h_con_v]
        have hexp : (P.edges.erase e).length + 1 + ((P.contract e).vPack.blockIds.length + 1) =
            ((P.edges.erase e).length + (P.contract e).vPack.blockIds.length) + 1 + 1 := by omega
        rw [hexp, RatQ.negOnePow_succ, RatQ.negOnePow_succ, RatQ.neg_neg]
      rw [hmu]
      simp only [Nat.sub_self, RatQ.npow_zero, RatQ.one_mul, h_sg_con]
  · rw [h_sg_del, RatQ.neg_mul]

theorem q_Gamma_edgeless {P : OriPackaged} (h : P.Valid) (hed : P.edges = []) (G : GroupSpec) :
    q_Gamma P G = RatQ.prodList (P.vPack.blockIds.map (fun b =>
      RatQ.invNat G.order G.order_pos *
        charSum G (!P.vPack.blockNo b) (1 + (P.vPack.blockW b : Int) - (OriPackagedV.countVal b P.vPack.isoBlocks : Int)))) := by
  have hed_t := T_pm_edgeless h hed RatQ.commRingOps (qVal G)
  have hf_one : prodListR RatQ.commRingOps (P.fPack.blockIds.map (fun b =>
      qVal G (PMVar.xComp (!P.fPack.blockNo b) (1 + (P.fPack.blockW b : Int) - (OriPackagedV.countVal b P.fPack.isoBlocks : Int))))) = 1 := by
    rw [RatQ_prodListR_eq]
    exact RatQ_prodList_all_one _ _ (fun _ _ => rfl)
  change evalPoly RatQ.commRingOps (qVal G) (T_pm P) =
      prodListR RatQ.commRingOps (P.vPack.blockIds.map (fun b =>
        qVal G (PMVar.yComp (!P.vPack.blockNo b) (1 + (P.vPack.blockW b : Int) - (OriPackagedV.countVal b P.vPack.isoBlocks : Int))))) *
      prodListR RatQ.commRingOps (P.fPack.blockIds.map (fun b =>
        qVal G (PMVar.xComp (!P.fPack.blockNo b) (1 + (P.fPack.blockW b : Int) - (OriPackagedV.countVal b P.fPack.isoBlocks : Int))))) at hed_t
  rw [hf_one, RatQ.mul_one, RatQ_prodListR_eq] at hed_t
  unfold q_Gamma
  rw [hed, List.length_nil, Nat.zero_add, hed_t]
  dsimp only [qVal]
  exact RatQ_negOnePow_mul_prod_neg P.vPack.blockIds (fun b =>
    RatQ.invNat G.order G.order_pos *
      charSum G (!P.vPack.blockNo b) (1 + (P.vPack.blockW b : Int) - (OriPackagedV.countVal b P.vPack.isoBlocks : Int)))

theorem p_Gamma_dc {P : OriPackaged} (h : P.Valid) {e : Nat} (he : e ∈ P.edges) (G : GroupSpec) :
    p_Gamma P G = (RatQ.ofNat G.order) ^ (2 - P.eta e) * p_Gamma (P.delete e) G - p_Gamma (P.contract e) G := by
  have he_dual : e ∈ P.dual.edges := by
    change e ∈ P.fPack.M.edges; rw [h.2.2]; exact he
  have h1 := q_Gamma_dc h.dual he_dual G
  have h_mu : P.dual.mu e = P.eta e := rfl
  have h_del_dual : (P.delete e).dual = P.dual.contract e := rfl
  have h_con_dual : (P.contract e).dual = P.dual.delete e := rfl
  rw [p_Gamma_eq_q_Gamma_dual h G, p_Gamma_eq_q_Gamma_dual (h.delete he) G,
      p_Gamma_eq_q_Gamma_dual (h.contract he) G, ← h_mu, h_del_dual, h_con_dual]
  exact h1

theorem p_Gamma_edgeless {P : OriPackaged} (h : P.Valid) (hed : P.edges = []) (G : GroupSpec) :
    p_Gamma P G = RatQ.prodList (P.fPack.blockIds.map (fun b =>
      RatQ.invNat G.order G.order_pos *
        charSum G (!P.fPack.blockNo b) (1 + (P.fPack.blockW b : Int) - (OriPackagedV.countVal b P.fPack.isoBlocks : Int)))) := by
  have hed_dual : P.dual.edges = [] := by
    change P.fPack.M.edges = []; rw [h.2.2]; exact hed
  rw [p_Gamma_eq_q_Gamma_dual h G]
  exact q_Gamma_edgeless h.dual hed_dual G

/-! ### Part B: Agreement with Goodall–Litjens–Regts–Vena (`q_GLRV`, `p_GLRV`) -/

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def firstMatch (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => if p x then x else firstMatch p xs

theorem firstMatch_spec (p : Nat → Bool) (l : List Nat) (h : ∃ x ∈ l, p x = true) :
    firstMatch p l ∈ l ∧ p (firstMatch p l) = true := by
  induction l with
  | nil => rcases h with ⟨x, hx, _⟩; simp at hx
  | cons y ys ih =>
    unfold firstMatch
    by_cases hy : p y = true
    · simp [hy]
    · have hyf : p y = false := Bool.eq_false_iff.mpr hy
      rw [hyf]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h' : ∃ x ∈ ys, p x = true := by
        rcases h with ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hpx hy
        · exact ⟨x, hx', hpx⟩
      rcases ih h' with ⟨h1, h2⟩
      exact ⟨List.mem_cons_of_mem y h1, h2⟩

theorem RatQ_negOnePow_mod2 (a b : Nat) (h : a % 2 = b % 2) :
    RatQ.negOnePow a = RatQ.negOnePow b := by
  unfold RatQ.negOnePow; rw [h]

theorem RatQ_prodList_map_mul {α : Type} (l : List α) (f g : α → RatQ) :
    RatQ.prodList (l.map (fun x => f x * g x)) =
      RatQ.prodList (l.map f) * RatQ.prodList (l.map g) := by
  induction l with
  | nil => simp [RatQ.prodList, RatQ.one_mul]
  | cons x xs ih =>
    simp only [List.map_cons, RatQ.prodList, ih]
    simp only [RatQ.mul_assoc]
    congr 1
    rw [← RatQ.mul_assoc, RatQ.mul_comm (g x) (RatQ.prodList (xs.map f)), RatQ.mul_assoc]

theorem RatQ_prodList_map_zpow {α : Type} (d : Nat) (hd : 0 < d) (l : List α) (k : α → Int) :
    RatQ.prodList (l.map (fun x => RatQ.zpowNatBase d hd (k x))) =
      RatQ.zpowNatBase d hd (sumInt (l.map k)) := by
  induction l with
  | nil => simp [RatQ.prodList, sumInt, RatQ.zpowNatBase_zero]
  | cons x xs ih =>
    simp only [List.map_cons, RatQ.prodList, sumInt, ih, RatQ.zpowNatBase_add]

theorem RatQ_zpowNatBase_sub (d : Nat) (hd : 0 < d) (a b : Nat) :
    (RatQ.ofNat d) ^ a * (RatQ.invNat d hd) ^ b =
      RatQ.zpowNatBase d hd ((a : Int) - (b : Int)) := by
  have ha : (RatQ.ofNat d) ^ a = RatQ.zpowNatBase d hd (a : Int) := by
    unfold RatQ.zpowNatBase
    have h0 : 0 ≤ (a : Int) := Int.natCast_nonneg a
    simp [h0, Int.toNat_natCast]
  have hb : (RatQ.invNat d hd) ^ b = RatQ.zpowNatBase d hd (-(b : Int)) := by
    cases b with
    | zero => simp [RatQ.npow_zero, RatQ.zpowNatBase_zero]
    | succ k =>
      unfold RatQ.zpowNatBase
      have hneg : ¬ (0 ≤ -((k + 1 : Nat) : Int)) := by omega
      have ht : (-(-((k + 1 : Nat) : Int))).toNat = k + 1 := by omega
      rw [if_neg hneg, ht]
  rw [ha, hb, ← RatQ.zpowNatBase_add]
  congr 1

theorem sumInt_sub {α : Type} (l : List α) (f g : α → Nat) :
    sumInt (l.map (fun x => (f x : Int) - (g x : Int))) =
      (sumNat (l.map f) : Int) - (sumNat (l.map g) : Int) := by
  induction l with
  | nil => simp [sumInt, sumNat]
  | cons x xs ih =>
    simp only [List.map_cons, sumInt, sumNat, ih, Int.natCast_add]
    omega

theorem RatQ_prodList_perm {xs ys : List RatQ} (h : xs.Perm ys) :
    RatQ.prodList xs = RatQ.prodList ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [RatQ.prodList, ih]
  | swap x y l =>
    simp only [RatQ.prodList, ← RatQ.mul_assoc, RatQ.mul_comm x y]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem RatQ_prodList_replicate (n : Nat) (c : RatQ) :
    RatQ.prodList (List.replicate n c) = c ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, RatQ.prodList, RatQ.npow_succ, ih]

theorem sum_filter_partition_cons {α β : Type} [DecidableEq α] (xs : List α) (b : β)
    (l : List β) (p : α → β → Bool) (hnd : xs.Nodup)
    (huniq : ∃ r ∈ xs, p r b = true ∧ ∀ r' ∈ xs, p r' b = true → r' = r) :
    sumNat (xs.map (fun r => ((b :: l).filter (p r)).length)) =
      1 + sumNat (xs.map (fun r => (l.filter (p r)).length)) := by
  induction xs with
  | nil => rcases huniq with ⟨r, hr, _⟩; simp at hr
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_nin, hnd_xs⟩
    simp only [List.map_cons, sumNat, List.filter_cons]
    by_cases hx : p x b = true
    · have hrest : ∀ r' ∈ xs, p r' b = false := fun r' hr' => by
        rcases huniq with ⟨r0, _, h0, hu⟩
        have hx0 : x = r0 := hu x (by simp) hx
        cases hpr : p r' b
        · rfl
        · have hr0 : r' = r0 := hu r' (List.mem_cons_of_mem x hr') hpr
          exact absurd (hx0 ▸ hr0 ▸ hr') hx_nin
      have hmap : xs.map (fun r => (if p r b = true then b :: l.filter (p r) else l.filter (p r)).length) =
          xs.map (fun r => (l.filter (p r)).length) := by
        apply List.map_congr_left
        intro r hr
        simp [hrest r hr]
      simp only [hx, ↓reduceIte, List.length_cons, hmap]
      omega
    · have hxf : p x b = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      have huniq' : ∃ r ∈ xs, p r b = true ∧ ∀ r' ∈ xs, p r' b = true → r' = r := by
        rcases huniq with ⟨r0, hr0, hp0, hu⟩
        rcases List.mem_cons.mp hr0 with rfl | hr0'
        · exact absurd hp0 hx
        · exact ⟨r0, hr0', hp0, fun r' hr' hpr' => hu r' (List.mem_cons_of_mem x hr') hpr'⟩
      have hih := ih hnd_xs huniq'
      simp only [List.filter_cons] at hih
      rw [hih]
      omega

theorem sum_filter_partition {α β : Type} [DecidableEq α] (xs : List α) (l : List β) (p : α → β → Bool)
    (hnd : xs.Nodup)
    (huniq : ∀ b ∈ l, ∃ r ∈ xs, p r b = true ∧ ∀ r' ∈ xs, p r' b = true → r' = r) :
    sumNat (xs.map (fun r => (l.filter (p r)).length)) = l.length := by
  induction l with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    clear hnd huniq
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, sumNat, ih]
  | cons b l' ih =>
    rw [sum_filter_partition_cons xs b l' p hnd (huniq b (by simp)),
        ih (fun x hx => huniq x (by simp [hx])), List.length_cons]
    omega

theorem compReps_unique_reach {P : OriPackagedV} (h : P.Valid) {b : Nat} (hb : b ∈ P.blockIds) :
    ∃ r ∈ P.compReps, P.reachVB r b = true ∧ ∀ r' ∈ P.compReps, P.reachVB r' b = true → r' = r := by
  rcases OriPackagedV.exists_compRep_of_mem h hb with ⟨r, hr, hrb⟩
  refine ⟨r, hr, (OriPackagedV.reachVB_iff h r b).mpr hrb, fun r' hr' hrb' => ?_⟩
  have hrb'' := (OriPackagedV.reachVB_iff h r' b).mp hrb'
  have hrr' : OriPackagedV.ReachV P r r' := hrb.trans (OriPackagedV.ReachV.symm hrb'')
  rcases (OriPackagedV.mem_compReps_iff h).mp hr with ⟨hr_ids, hmin1⟩
  rcases (OriPackagedV.mem_compReps_iff h).mp hr' with ⟨hr'_ids, hmin2⟩
  have h1 := hmin1 r' hr'_ids (OriPackagedV.ReachV.symm hrr')
  have h2 := hmin2 r hr_ids hrr'
  omega

theorem sum_compEdges_length {P : OriPackagedV} (h : P.Valid) :
    sumNat (P.compReps.map (fun r => (P.compEdges r).length)) = P.M.edges.length := by
  unfold OriPackagedV.compEdges
  refine sum_filter_partition P.compReps P.M.edges (fun r e => P.reachVB r (P.blockOf (4 * e)))
    (OriPackagedV.compReps_nodup h) ?_
  intro e he
  have ha : 4 * e ∈ P.M.crosses := by
    unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
  exact compReps_unique_reach h (h.blockOfMem _ ha)

theorem sum_compBlocks_length {P : OriPackagedV} (h : P.Valid) :
    sumNat (P.compReps.map (fun r => (P.compBlocks r).length)) = P.blockIds.length := by
  unfold OriPackagedV.compBlocks
  exact sum_filter_partition P.compReps P.blockIds (fun r b => P.reachVB r b)
    (OriPackagedV.compReps_nodup h) (fun b hb => compReps_unique_reach h hb)

theorem Premap.Valid.sameOrbit_sigma_of {M : Premap} (h : M.Valid) {x y : Nat}
    (hx : x ∈ M.crosses) (hso : sameOrbit M.tau x y) :
    sameOrbit M.tau (M.sigma x) (M.sigma y) := by
  rcases hso with ⟨k, rfl⟩
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have hzk : iterFn M.tau k x ∈ M.crosses := by
      clear ih
      induction k with
      | zero => exact hx
      | succ m ihm => rw [iterFn_succ]; exact h.tau_perm.mem_f _ ihm
    have htau_zk : M.tau (iterFn M.tau k x) ∈ M.crosses := h.tau_perm.mem_f _ hzk
    have hts_z := h.tau_sigma (M.tau (iterFn M.tau k x)) htau_zk
    rw [h.tau_perm.left_inv _ hzk] at hts_z
    have hstep : sameOrbit M.tau (M.sigma (iterFn M.tau k x)) (M.sigma (M.tau (iterFn M.tau k x))) :=
      h.tau_perm.sameOrbit_symm (Premap.Valid.crosses_mem_sigma htau_zk)
        ⟨1, by simpa [iterFn] using hts_z⟩
    rw [iterFn_succ]
    exact sameOrbit_trans M.tau ih hstep

theorem Premap.Valid.sameOrbit_sigma_iff {M : Premap} (h : M.Valid) {x y : Nat}
    (hx : x ∈ M.crosses) (hy : y ∈ M.crosses) :
    sameOrbit M.tau (M.sigma x) (M.sigma y) ↔ sameOrbit M.tau x y := by
  constructor
  · intro hso
    have h1 := h.sameOrbit_sigma_of (Premap.Valid.crosses_mem_sigma hx) hso
    rwa [M.sigma_invol, M.sigma_invol] at h1
  · exact h.sameOrbit_sigma_of hx

theorem Premap.Valid.sameOrbit_tau_sigma_symm {M : Premap} (h : M.Valid) {x y : Nat}
    (hx : x ∈ M.crosses) (hy : y ∈ M.crosses) :
    sameOrbit M.tau (M.sigma x) y ↔ sameOrbit M.tau x (M.sigma y) := by
  have h1 := h.sameOrbit_sigma_iff (Premap.Valid.crosses_mem_sigma hx) hy
  rw [M.sigma_invol] at h1
  exact h1.symm

theorem Premap.Valid.ePlus_eq_of_sameOrbit {P : OriPackagedV} (h : P.Valid)
    (hno : ∀ b, P.blockNo b = false) {x y : Nat} (hx : x ∈ P.M.crosses)
    (hso : sameOrbit P.M.tau x y) : P.ePlus y = P.ePlus x := by
  rcases hso with ⟨k, rfl⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hzk : iterFn P.M.tau k x ∈ P.M.crosses := by
      clear ih
      induction k with
      | zero => exact hx
      | succ m ihm => rw [iterFn_succ]; exact h.mValid.tau_perm.mem_f _ ihm
    rw [iterFn_succ, h.ePlusTau _ hzk (hno _), ih]

structure DelPremapInv (P : OriPackagedV) : Prop where
  valid : P.Valid
  bw_zero : ∀ b, P.blockW b = 0
  bno_false : ∀ b, P.blockNo b = false
  iso_nodup : P.isoBlocks.Nodup
  iso_no_cross : ∀ x ∈ P.M.crosses, P.blockOf x ∉ P.isoBlocks
  blockOf_iff : ∀ b ∈ P.blockIds, b ∉ P.isoBlocks ↔ ∃ x ∈ P.M.crosses, P.blockOf x = b
  tau_sigma_same_block : ∀ x y, x ∈ P.M.crosses → y ∈ P.M.crosses →
    (P.blockOf x = P.blockOf y ↔ sameOrbit P.M.tau x y ∨ sameOrbit P.M.tau (P.M.sigma x) y)

open OriPackagedV (dedupList mem_dedupList foldl_max_ge orbitMin orbitMin_le orbitMin_sameOrbit orbitMin_eq_of_sameOrbit) in
theorem DelPremapInv.ofPremap {M : Premap} (h : M.Valid) :
    DelPremapInv (OriPackagedV.ofPremap M) := by
  let mOff := 1 + M.crosses.foldl max 0
  let nonIso := dedupList (M.crosses.map (OriPackagedV.vRep M))
  let isoIds := (List.range M.emptyV).map (fun i => mOff + i)
  have hmap_nd : ∀ {l : List Nat}, l.Nodup → (l.map (fun i => mOff + i)).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      exact ⟨fun ⟨y, hy, he⟩ => hx ((by omega : y = x) ▸ hy), ih hxs⟩
  have hiso_nd : isoIds.Nodup := hmap_nd List.nodup_range
  have hno_cross : ∀ x ∈ M.crosses, (OriPackagedV.ofPremap M).blockOf x ∉ isoIds := by
    intro x hx hm
    rw [List.mem_map] at hm
    rcases hm with ⟨i, _, hi⟩
    have hi' : OriPackagedV.vRep M x = mOff + i := hi.symm
    have hle1 : OriPackagedV.vRep M x ≤ x :=
      Nat.le_trans (Nat.min_le_left _ _) (orbitMin_le h.tau_perm hx)
    have hle2 : x ≤ M.crosses.foldl max 0 := foldl_max_ge M.crosses 0 x hx
    dsimp only [mOff] at hi'
    omega
  refine ⟨OriPackagedV.Valid.ofPremap h, fun _ => rfl, fun _ => rfl, hiso_nd, hno_cross, ?_, ?_⟩
  · intro b hb
    change b ∈ nonIso ++ isoIds at hb
    rw [List.mem_append] at hb
    constructor
    · intro hni
      rcases hb with h1 | h2
      · rw [mem_dedupList, List.mem_map] at h1; exact h1
      · exact absurd h2 hni
    · rintro ⟨x, hx, hbx⟩
      rw [← hbx]
      exact hno_cross x hx
  · intro x y hx hy
    change OriPackagedV.vRep M x = OriPackagedV.vRep M y ↔
      sameOrbit M.tau x y ∨ sameOrbit M.tau (M.sigma x) y
    have hx' : x ∈ M.crosses := hx
    have hy' : y ∈ M.crosses := hy
    have hx_sig : M.sigma x ∈ M.crosses := Premap.Valid.crosses_mem_sigma hx'
    have hy_sig : M.sigma y ∈ M.crosses := Premap.Valid.crosses_mem_sigma hy'
    constructor
    · intro heq
      unfold OriPackagedV.vRep at heq
      by_cases h1 : orbitMin M.tau M.crosses x ≤ orbitMin M.tau M.crosses (M.sigma x)
      · by_cases h2 : orbitMin M.tau M.crosses y ≤ orbitMin M.tau M.crosses (M.sigma y)
        · rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at heq
          left
          have ha := orbitMin_sameOrbit h.tau_perm hx'
          have hb := orbitMin_sameOrbit h.tau_perm hy'
          rw [heq] at ha
          exact sameOrbit_trans M.tau ha (h.tau_perm.sameOrbit_symm hy' hb)
        · rw [Nat.min_eq_left h1, Nat.min_eq_right (Nat.le_of_not_le h2)] at heq
          right
          have ha := orbitMin_sameOrbit h.tau_perm hx'
          have hb := orbitMin_sameOrbit h.tau_perm hy_sig
          rw [heq] at ha
          have hxy_s : sameOrbit M.tau x (M.sigma y) :=
            sameOrbit_trans M.tau ha (h.tau_perm.sameOrbit_symm hy_sig hb)
          exact (h.sameOrbit_tau_sigma_symm hx' hy').mpr hxy_s
      · by_cases h2 : orbitMin M.tau M.crosses y ≤ orbitMin M.tau M.crosses (M.sigma y)
        · rw [Nat.min_eq_right (Nat.le_of_not_le h1), Nat.min_eq_left h2] at heq
          right
          have ha := orbitMin_sameOrbit h.tau_perm hx_sig
          have hb := orbitMin_sameOrbit h.tau_perm hy'
          rw [heq] at ha
          exact sameOrbit_trans M.tau ha (h.tau_perm.sameOrbit_symm hy' hb)
        · rw [Nat.min_eq_right (Nat.le_of_not_le h1), Nat.min_eq_right (Nat.le_of_not_le h2)] at heq
          left
          have ha := orbitMin_sameOrbit h.tau_perm hx_sig
          have hb := orbitMin_sameOrbit h.tau_perm hy_sig
          rw [heq] at ha
          exact (h.sameOrbit_sigma_iff hx' hy').mp
            (sameOrbit_trans M.tau ha (h.tau_perm.sameOrbit_symm hy_sig hb))
    · rintro (hxy | hxsy)
      · have h1 := orbitMin_eq_of_sameOrbit h.tau_perm hx' hy' hxy
        have h2 := orbitMin_eq_of_sameOrbit h.tau_perm hx_sig hy_sig ((h.sameOrbit_sigma_iff hx' hy').mpr hxy)
        unfold OriPackagedV.vRep; rw [h1, h2]
      · have h1 := orbitMin_eq_of_sameOrbit h.tau_perm hx_sig hy' hxsy
        have h2 := orbitMin_eq_of_sameOrbit h.tau_perm hx' hy_sig ((h.sameOrbit_tau_sigma_symm hx' hy').mp hxsy)
        unfold OriPackagedV.vRep; rw [h1, h2, Nat.min_comm]

theorem DelPremapInv.delete {P : OriPackagedV} (hP : DelPremapInv P) {e : Nat} (he : e ∈ P.M.edges) :
    DelPremapInv (P.delete e) := by
  let a := 4 * e
  let ta := P.M.theta a
  let sa := P.M.sigma a
  let tsa := P.M.theta sa
  have ha_in : a ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa [a] using he
  have hta_in : ta ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha_in
  have hsa_in : sa ∈ P.M.crosses := Premap.Valid.crosses_mem_sigma ha_in
  have htsa_in : tsa ∈ P.M.crosses := Premap.Valid.crosses_mem_theta hsa_in
  have hne_a_ta : a ≠ ta := (P.M.theta_ne a).symm
  have hne_a_sa : a ≠ sa := (P.M.sigma_ne a).symm
  have hne_sa_tsa : sa ≠ tsa := (P.M.theta_ne sa).symm
  have hne_ta_tsa : ta ≠ tsa := fun heq => by
    have := congrArg P.M.theta heq
    rw [P.M.theta_invol, P.M.theta_invol] at this
    exact (P.M.sigma_ne a).symm this
  have hne_a_tsa : a ≠ tsa := fun heq => by
    have h4 : theta0 (sigma0 a) = a := by
      calc theta0 (sigma0 a) = P.M.theta (P.M.sigma a) := (P.M.theta_sigma_eq a).symm
        _ = a := heq.symm
    have hm : a % 4 = 0 := by simp [a]
    simp [theta0, sigma0, hm] at h4
    omega
  have hne_ta_sa : ta ≠ sa := fun heq => by
    have h4 : theta0 (sigma0 a) = a := by
      calc theta0 (sigma0 a) = P.M.theta (P.M.sigma a) := (P.M.theta_sigma_eq a).symm
        _ = P.M.sigma (P.M.theta a) := P.M.theta_sigma_comm a
        _ = P.M.sigma (P.M.sigma a) := congrArg P.M.sigma heq
        _ = a := P.M.sigma_invol a
    have hm : a % 4 = 0 := by simp [a]
    simp [theta0, sigma0, hm] at h4
    omega
  have hts_eq : ∀ x y, x ∈ P.M.crosses → y ∈ P.M.crosses →
      (P.M.tau x = y ↔ P.M.tau (P.M.sigma y) = P.M.sigma x) := by
    intro x y hx hy
    constructor
    · intro hxy
      have hti : P.M.tauInv y = x := by rw [← hxy]; exact hP.valid.mValid.tau_perm.left_inv x hx
      rw [hP.valid.mValid.tau_sigma y hy, hti]
    · intro hsig
      have hmx := hP.valid.mValid.tau_sigma (P.M.sigma x) (Premap.Valid.crosses_mem_sigma hx)
      rw [P.M.sigma_invol] at hmx
      have hinv : P.M.tauInv (P.M.sigma x) = P.M.sigma y := by
        rw [← hsig]; exact hP.valid.mValid.tau_perm.left_inv (P.M.sigma y) (Premap.Valid.crosses_mem_sigma hy)
      rw [hinv, P.M.sigma_invol] at hmx
      exact hmx
  have h_sa_a : P.M.tau a ≠ sa := fun heq => hP.valid.mValid.tau_disjoint_sigma a ha_in ⟨1, by simpa [iterFn] using heq⟩
  have h_a_sa' : P.M.tau sa ≠ a := fun heq => hP.valid.mValid.tau_disjoint_sigma sa hsa_in ⟨1, by
    change P.M.tau sa = P.M.sigma sa; simpa [sa, P.M.sigma_invol] using heq⟩
  have h_tsa_ta : P.M.tau ta ≠ tsa := fun heq => hP.valid.mValid.tau_disjoint_sigma ta hta_in ⟨1, by
    simpa [iterFn, ta, tsa, sa, P.M.theta_sigma_comm] using heq⟩
  have h_ta_tsa' : P.M.tau tsa ≠ ta := fun heq => hP.valid.mValid.tau_disjoint_sigma tsa htsa_in ⟨1, by
    simpa [iterFn, ta, tsa, sa, P.M.theta_sigma_comm, P.M.sigma_invol] using heq⟩
  have h_sa_sa : P.M.tau sa = sa ↔ P.M.tau a = a := by
    simpa [sa, P.M.sigma_invol] using (hts_eq a a ha_in ha_in).symm
  have h_tsa_tsa : P.M.tau tsa = tsa ↔ P.M.tau ta = ta := by
    have hsig_ta : P.M.sigma ta = tsa := by simp [ta, tsa, sa, P.M.theta_sigma_comm]
    simpa [hsig_ta] using (hts_eq ta ta hta_in hta_in).symm
  have h_sa_tsa : P.M.tau sa = tsa ↔ P.M.tau ta = a := by
    have hsig_ta : P.M.sigma ta = tsa := by simp [ta, tsa, sa, P.M.theta_sigma_comm]
    simpa [sa, hsig_ta] using (hts_eq ta a hta_in ha_in).symm
  have h_tsa_sa : P.M.tau tsa = sa ↔ P.M.tau a = ta := by
    have hsig_ta : P.M.sigma ta = tsa := by simp [ta, tsa, sa, P.M.theta_sigma_comm]
    simpa [sa, hsig_ta] using (hts_eq a ta ha_in hta_in).symm
  have h_sa_ta : P.M.tau sa = ta ↔ P.M.tau tsa = a := by
    have hsig_tsa : P.M.sigma tsa = ta := by simp [ta, tsa, sa, P.M.theta_sigma_comm, P.M.sigma_invol]
    simpa [sa, hsig_tsa] using (hts_eq tsa a htsa_in ha_in).symm
  have h_ta_sa : P.M.tau ta = sa ↔ P.M.tau a = tsa := by
    have hsig_tsa : P.M.sigma tsa = ta := by simp [ta, tsa, sa, P.M.theta_sigma_comm, P.M.sigma_invol]
    simpa [sa, hsig_tsa] using (hts_eq a tsa ha_in htsa_in).symm
  have h_del_cross_iff : ∀ x, x ∈ (P.M.delete e).crosses ↔ x ∈ P.M.crosses ∧ x ∉ edgeCrosses e := by
    intro x
    unfold Premap.delete Premap.crosses
    dsimp only
    rw [mem_activeCrosses_iff, mem_activeCrosses_iff, mem_edgeCrosses_iff]
    by_cases hxe : x / 4 = e
    · simp [hxe, hP.valid.mValid.edges_nodup.not_mem_erase]
    · simp [hxe, List.mem_erase_of_ne hxe]
  have h_ec_mem : ∀ z, z ∈ edgeCrosses e ↔ z = a ∨ z = ta ∨ z = sa ∨ z = tsa := by
    intro z
    simpa [List.mem_cons, List.mem_nil_iff, or_false] using
      (OriPackagedV.edgeCrosses_perm_atst P.M e).mem_iff (a := z)
  have h_so_fixed : ∀ x y, P.M.tau x = x → sameOrbit P.M.tau x y → y = x := by
    intro x y hf hso
    rcases hso with ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ k ih => rw [iterFn_succ, ih, hf]
  have h_so_two : ∀ x z y, P.M.tau x = z → P.M.tau z = x → sameOrbit P.M.tau x y → y = x ∨ y = z := by
    intro x z y h1 h2 hso
    rcases hso with ⟨k, rfl⟩
    induction k with
    | zero => left; rfl
    | succ k ih =>
      rw [iterFn_succ]
      rcases ih with ih | ih <;> rw [ih]
      · right; exact h1
      · left; exact h2
  have h_ite_prop : ∀ (p : Prop) [Decidable p] (x y : Nat),
      x ∈ (if p then [y] else []) ↔ p ∧ x = y := fun p _ x y => by
    by_cases h : p <;> simp [h]
  have h_new_mem : ∀ b, b ∈ newIsoBlocksDelete P.M P.blockOf e ↔
      (P.M.tau a = a ∧ b = P.blockOf a) ∨
      (P.M.tau ta = ta ∧ b = P.blockOf ta) ∨
      (((P.M.tau a = ta ∧ P.M.tau ta = a) ∨ (P.M.tau a = tsa ∧ P.M.tau tsa = a)) ∧ b = P.blockOf a) := by
    intro b
    unfold newIsoBlocksDelete; dsimp only
    simp only [List.mem_append, h_ite_prop, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩
  have h_new_no_cross : ∀ b ∈ newIsoBlocksDelete P.M P.blockOf e,
      ∀ x ∈ (P.M.delete e).crosses, P.blockOf x ≠ b := by
    intro b hb x hx hbx
    rw [h_del_cross_iff] at hx
    rcases hx with ⟨hxM, hx_nec⟩
    rw [h_new_mem] at hb
    rcases hb with ⟨ht1, rfl⟩ | ⟨ht2, rfl⟩ | ⟨(⟨ht1, ht2⟩ | ⟨ht1, ht2⟩), rfl⟩
    · have hso := (hP.tau_sigma_same_block a x ha_in hxM).mp hbx.symm
      rcases hso with hso1 | hso2
      · have hxa := h_so_fixed a x ht1 hso1
        exact hx_nec ((h_ec_mem x).mpr (Or.inl hxa))
      · have hxsa := h_so_fixed sa x (h_sa_sa.mpr ht1) hso2
        exact hx_nec ((h_ec_mem x).mpr (Or.inr (Or.inr (Or.inl hxsa))))
    · have hso := (hP.tau_sigma_same_block ta x hta_in hxM).mp hbx.symm
      rcases hso with hso1 | hso2
      · have hxta := h_so_fixed ta x ht2 hso1
        exact hx_nec ((h_ec_mem x).mpr (Or.inr (Or.inl hxta)))
      · have hsig_ta : P.M.sigma ta = tsa := by simp [ta, tsa, sa, P.M.theta_sigma_comm]
        rw [hsig_ta] at hso2
        have hxtsa := h_so_fixed tsa x (h_tsa_tsa.mpr ht2) hso2
        exact hx_nec ((h_ec_mem x).mpr (Or.inr (Or.inr (Or.inr hxtsa))))
    · have hso := (hP.tau_sigma_same_block a x ha_in hxM).mp hbx.symm
      rcases hso with hso1 | hso2
      · rcases h_so_two a ta x ht1 ht2 hso1 with rfl | rfl
        · exact hx_nec ((h_ec_mem a).mpr (Or.inl rfl))
        · exact hx_nec ((h_ec_mem ta).mpr (Or.inr (Or.inl rfl)))
      · rcases h_so_two sa tsa x (h_sa_tsa.mpr ht2) (h_tsa_sa.mpr ht1) hso2 with rfl | rfl
        · exact hx_nec ((h_ec_mem sa).mpr (Or.inr (Or.inr (Or.inl rfl))))
        · exact hx_nec ((h_ec_mem tsa).mpr (Or.inr (Or.inr (Or.inr rfl))))
    · have hso := (hP.tau_sigma_same_block a x ha_in hxM).mp hbx.symm
      rcases hso with hso1 | hso2
      · rcases h_so_two a tsa x ht1 ht2 hso1 with rfl | rfl
        · exact hx_nec ((h_ec_mem a).mpr (Or.inl rfl))
        · exact hx_nec ((h_ec_mem tsa).mpr (Or.inr (Or.inr (Or.inr rfl))))
      · rcases h_so_two sa ta x (h_sa_ta.mpr ht2) (h_ta_sa.mpr ht1) hso2 with rfl | rfl
        · exact hx_nec ((h_ec_mem sa).mpr (Or.inr (Or.inr (Or.inl rfl))))
        · exact hx_nec ((h_ec_mem ta).mpr (Or.inr (Or.inl rfl)))
  have h_new_nd : (newIsoBlocksDelete P.M P.blockOf e).Nodup := by
    unfold newIsoBlocksDelete
    dsimp only
    by_cases h1 : (P.M.tau a == a) = true <;>
        by_cases h2 : (P.M.tau ta == ta) = true <;>
        by_cases h3 : ((P.M.tau a == ta && P.M.tau ta == a) || (P.M.tau a == tsa && P.M.tau tsa == a)) = true
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h3
      have h1e : P.M.tau a = a := beq_iff_eq.mp h1
      rcases h3 with ⟨ht, _⟩ | ⟨ht, _⟩
      · exact absurd (h1e.symm.trans ht) hne_a_ta
      · exact absurd (h1e.symm.trans ht) hne_a_tsa
    · have h1e : P.M.tau a = a := beq_iff_eq.mp h1
      have hba_ne_bta : P.blockOf a ≠ P.blockOf ta := fun heq => by
        rcases (hP.tau_sigma_same_block a ta ha_in hta_in).mp heq with hso1 | hso2
        · exact hne_a_ta (h_so_fixed a ta h1e hso1).symm
        · exact hne_ta_sa (h_so_fixed sa ta (h_sa_sa.mpr h1e) hso2)
      rw [if_pos h1, if_pos h2, if_neg h3]
      simp only [List.append_nil, List.singleton_append, List.nodup_cons, List.mem_cons,
        List.mem_nil_iff, or_false, not_false_eq_true, List.nodup_nil, and_true]
      exact hba_ne_bta
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h3
      have h1e : P.M.tau a = a := beq_iff_eq.mp h1
      rcases h3 with ⟨ht, _⟩ | ⟨ht, _⟩
      · exact absurd (h1e.symm.trans ht) hne_a_ta
      · exact absurd (h1e.symm.trans ht) hne_a_tsa
    · rw [if_pos h1, if_neg h2, if_neg h3]; simp
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h3
      have h2e : P.M.tau ta = ta := beq_iff_eq.mp h2
      rcases h3 with ⟨_, ht⟩ | ⟨ht1, _⟩
      · exact absurd (h2e.symm.trans ht) hne_a_ta.symm
      · exact absurd (h2e.symm.trans (h_ta_sa.mpr ht1)) hne_ta_sa
    · rw [if_neg h1, if_pos h2, if_neg h3]; simp
    · rw [if_neg h1, if_neg h2, if_pos h3]; simp
    · rw [if_neg h1, if_neg h2, if_neg h3]; simp
  have h_new_disj : ∀ b ∈ newIsoBlocksDelete P.M P.blockOf e, b ∉ P.isoBlocks := by
    intro b hb
    rw [h_new_mem] at hb
    rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hP.iso_no_cross a ha_in
    · exact hP.iso_no_cross ta hta_in
    · exact hP.iso_no_cross a ha_in
  refine ⟨hP.valid.delete he, hP.bw_zero, hP.bno_false, ?_, ?_, ?_, ?_⟩
  · rw [OriPackagedV.delete_isoBlocks, List.nodup_append]
    exact ⟨hP.iso_nodup, h_new_nd, fun b hb1 b2 hb2 heq => h_new_disj b2 hb2 (heq ▸ hb1)⟩
  · intro x hx
    change x ∈ (P.M.delete e).crosses at hx
    have hxM : x ∈ P.M.crosses := ((h_del_cross_iff x).mp hx).1
    change P.blockOf x ∉ P.isoBlocks ++ newIsoBlocksDelete P.M P.blockOf e
    rw [List.mem_append, not_or]
    exact ⟨hP.iso_no_cross x hxM, fun hm => h_new_no_cross _ hm x hx rfl⟩
  · intro b hb
    change b ∈ P.blockIds at hb
    change b ∉ P.isoBlocks ++ newIsoBlocksDelete P.M P.blockOf e ↔ ∃ x ∈ (P.M.delete e).crosses, P.blockOf x = b
    rw [List.mem_append, not_or]
    constructor
    · rintro ⟨hni_old, hni_new⟩
      by_cases hex : ∃ y ∈ (P.M.delete e).crosses, P.blockOf y = b
      · exact hex
      · exfalso
        have hno_del : ∀ z ∈ P.M.crosses, P.blockOf z = b → z ∈ edgeCrosses e := by
          intro z hz hzb
          exact Classical.byContradiction fun hnz => hex ⟨z, (h_del_cross_iff z).mpr ⟨hz, hnz⟩, hzb⟩
        rcases (hP.blockOf_iff b hb).mp hni_old with ⟨x, hxM, rfl⟩
        have hxe := hno_del x hxM rfl
        have h_tau_in : ∀ z ∈ P.M.crosses, P.blockOf z = P.blockOf x → P.M.tau z ∈ edgeCrosses e :=
          fun z hz hzb => hno_del (P.M.tau z) (hP.valid.mValid.tau_perm.mem_f z hz)
            ((hP.valid.blockOfTau z hz).trans hzb)
        have h_bot_new : ∀ {b' : Nat}, b' = P.blockOf x →
            ((b' = P.blockOf a ∧ P.M.tau a = a) ∨
             (b' = P.blockOf ta ∧ P.M.tau ta = ta) ∨
             (b' = P.blockOf a ∧ ((P.M.tau a = ta ∧ P.M.tau ta = a) ∨ (P.M.tau a = tsa ∧ P.M.tau tsa = a)))) →
            False := by
          intro b' hb' hc
          apply hni_new
          rw [← hb', h_new_mem]
          rcases hc with ⟨hba, ht⟩ | ⟨hbta, ht⟩ | ⟨hba, ht⟩
          · left; exact ⟨ht, hba⟩
          · right; left; exact ⟨ht, hbta⟩
          · right; right; exact ⟨ht, hba⟩
        have h_cases := (h_ec_mem x).mp hxe
        have h_tau_sa_eq : P.M.tau a = ta → P.M.tau ta ≠ sa := fun h1 h2 =>
          hne_ta_tsa (by rw [← h1, h_ta_sa.mp h2])
        have h_tau_tsa_eq : P.M.tau a = tsa → P.M.tau tsa ≠ sa := fun h1 h2 =>
          hne_ta_tsa ((h_tsa_sa.mp h2).symm.trans h1)
        rcases h_cases with rfl | rfl | rfl | rfl
        · have hta_ec := h_tau_in a ha_in rfl
          rcases (h_ec_mem (P.M.tau a)).mp hta_ec with ht | ht | ht | ht
          · exact h_bot_new rfl (Or.inl ⟨rfl, ht⟩)
          · have hbx_ta : P.blockOf ta = P.blockOf a := by
              have hbt := hP.valid.blockOfTau a ha_in; rwa [ht] at hbt
            have htta_ec := h_tau_in ta hta_in hbx_ta
            rcases (h_ec_mem (P.M.tau ta)).mp htta_ec with ht2 | ht2 | ht2 | ht2
            · exact h_bot_new rfl (Or.inr (Or.inr ⟨rfl, Or.inl ⟨ht, ht2⟩⟩))
            · have h_inj : a = ta := by
                have := congrArg P.M.tauInv (ht.trans ht2.symm)
                rwa [hP.valid.mValid.tau_perm.left_inv a ha_in,
                     hP.valid.mValid.tau_perm.left_inv ta hta_in] at this
              exact absurd h_inj hne_a_ta
            · exact absurd ht2 (h_tau_sa_eq ht)
            · exact absurd ht2 h_tsa_ta
          · exact absurd ht h_sa_a
          · have hbx_tsa : P.blockOf tsa = P.blockOf a := by
              have hbt := hP.valid.blockOfTau a ha_in; rwa [ht] at hbt
            have httsa_ec := h_tau_in tsa htsa_in hbx_tsa
            rcases (h_ec_mem (P.M.tau tsa)).mp httsa_ec with ht2 | ht2 | ht2 | ht2
            · exact h_bot_new rfl (Or.inr (Or.inr ⟨rfl, Or.inr ⟨ht, ht2⟩⟩))
            · exact absurd ht2 h_ta_tsa'
            · exact absurd ht2 (h_tau_tsa_eq ht)
            · have h_inj : a = tsa := by
                have := congrArg P.M.tauInv (ht.trans ht2.symm)
                rwa [hP.valid.mValid.tau_perm.left_inv a ha_in,
                     hP.valid.mValid.tau_perm.left_inv tsa htsa_in] at this
              exact absurd h_inj hne_a_tsa
        · have hta_ec := h_tau_in ta hta_in rfl
          rcases (h_ec_mem (P.M.tau ta)).mp hta_ec with ht | ht | ht | ht
          · have hbx_a : P.blockOf a = P.blockOf ta := by
              have hbt := hP.valid.blockOfTau ta hta_in; rwa [ht] at hbt
            have hta_ec2 := h_tau_in a ha_in hbx_a
            rcases (h_ec_mem (P.M.tau a)).mp hta_ec2 with ht2 | ht2 | ht2 | ht2
            · have h_inj : ta = a := by
                have := congrArg P.M.tauInv (ht.trans ht2.symm)
                rwa [hP.valid.mValid.tau_perm.left_inv ta hta_in,
                     hP.valid.mValid.tau_perm.left_inv a ha_in] at this
              exact absurd h_inj hne_a_ta.symm
            · exact h_bot_new hbx_a (Or.inr (Or.inr ⟨rfl, Or.inl ⟨ht2, ht⟩⟩))
            · exact absurd ht2 h_sa_a
            · exact absurd (ht.symm.trans (h_ta_sa.mpr ht2)) hne_a_sa
          · exact h_bot_new rfl (Or.inr (Or.inl ⟨rfl, ht⟩))
          · have htau_a : P.M.tau a = tsa := h_ta_sa.mp ht
            have hbx_tsa : P.blockOf tsa = P.blockOf ta := by
              have hsig_ta : P.M.sigma ta = tsa := by simp [ta, tsa, sa, P.M.theta_sigma_comm]
              rw [← hsig_ta]; exact hP.valid.blockOfSigma ta hta_in
            have hbx_a : P.blockOf a = P.blockOf ta := by
              have hbt := hP.valid.blockOfTau a ha_in
              rw [htau_a, hbx_tsa] at hbt
              exact hbt.symm
            have httsa_ec := h_tau_in tsa htsa_in hbx_tsa
            rcases (h_ec_mem (P.M.tau tsa)).mp httsa_ec with ht2 | ht2 | ht2 | ht2
            · exact h_bot_new hbx_a (Or.inr (Or.inr ⟨rfl, Or.inr ⟨htau_a, ht2⟩⟩))
            · exact absurd ht2 h_ta_tsa'
            · exact absurd ht2 (h_tau_tsa_eq htau_a)
            · have h_inj : a = tsa := by
                have := congrArg P.M.tauInv (htau_a.trans ht2.symm)
                rwa [hP.valid.mValid.tau_perm.left_inv a ha_in,
                     hP.valid.mValid.tau_perm.left_inv tsa htsa_in] at this
              exact absurd h_inj hne_a_tsa
          · exact absurd ht h_tsa_ta
        · have hbx_a : P.blockOf sa = P.blockOf a := hP.valid.blockOfSigma a ha_in
          have hta_ec := h_tau_in a ha_in hbx_a.symm
          rcases (h_ec_mem (P.M.tau a)).mp hta_ec with ht | ht | ht | ht
          · exact h_bot_new hbx_a.symm (Or.inl ⟨rfl, ht⟩)
          · have hbx_ta : P.blockOf ta = P.blockOf sa := by
              have hbt := hP.valid.blockOfTau a ha_in; rwa [ht, ← hbx_a] at hbt
            have htta_ec := h_tau_in ta hta_in hbx_ta
            rcases (h_ec_mem (P.M.tau ta)).mp htta_ec with ht2 | ht2 | ht2 | ht2
            · exact h_bot_new hbx_a.symm (Or.inr (Or.inr ⟨rfl, Or.inl ⟨ht, ht2⟩⟩))
            · have h_inj : a = ta := by
                have := congrArg P.M.tauInv (ht.trans ht2.symm)
                rwa [hP.valid.mValid.tau_perm.left_inv a ha_in,
                     hP.valid.mValid.tau_perm.left_inv ta hta_in] at this
              exact absurd h_inj hne_a_ta
            · exact absurd ht2 (h_tau_sa_eq ht)
            · exact absurd ht2 h_tsa_ta
          · exact absurd ht h_sa_a
          · have hbx_tsa : P.blockOf tsa = P.blockOf sa := by
              have hbt := hP.valid.blockOfTau a ha_in; rwa [ht, ← hbx_a] at hbt
            have httsa_ec := h_tau_in tsa htsa_in hbx_tsa
            rcases (h_ec_mem (P.M.tau tsa)).mp httsa_ec with ht2 | ht2 | ht2 | ht2
            · exact h_bot_new hbx_a.symm (Or.inr (Or.inr ⟨rfl, Or.inr ⟨ht, ht2⟩⟩))
            · exact absurd ht2 h_ta_tsa'
            · exact absurd ht2 (h_tau_tsa_eq ht)
            · have h_inj : a = tsa := by
                have := congrArg P.M.tauInv (ht.trans ht2.symm)
                rwa [hP.valid.mValid.tau_perm.left_inv a ha_in,
                     hP.valid.mValid.tau_perm.left_inv tsa htsa_in] at this
              exact absurd h_inj hne_a_tsa
        · have hsig_ta : P.M.sigma ta = tsa := by simp [ta, tsa, sa, P.M.theta_sigma_comm]
          have hbx_ta : P.blockOf tsa = P.blockOf ta := by rw [← hsig_ta]; exact hP.valid.blockOfSigma ta hta_in
          have hta_ec := h_tau_in ta hta_in hbx_ta.symm
          rcases (h_ec_mem (P.M.tau ta)).mp hta_ec with ht | ht | ht | ht
          · have hbx_a : P.blockOf a = P.blockOf tsa := by
              have hbt := hP.valid.blockOfTau ta hta_in; rwa [ht, ← hbx_ta] at hbt
            have hta_ec2 := h_tau_in a ha_in hbx_a
            rcases (h_ec_mem (P.M.tau a)).mp hta_ec2 with ht2 | ht2 | ht2 | ht2
            · have h_inj : ta = a := by
                have := congrArg P.M.tauInv (ht.trans ht2.symm)
                rwa [hP.valid.mValid.tau_perm.left_inv ta hta_in,
                     hP.valid.mValid.tau_perm.left_inv a ha_in] at this
              exact absurd h_inj hne_a_ta.symm
            · exact h_bot_new hbx_a (Or.inr (Or.inr ⟨rfl, Or.inl ⟨ht2, ht⟩⟩))
            · exact absurd ht2 h_sa_a
            · exact absurd (ht.symm.trans (h_ta_sa.mpr ht2)) hne_a_sa
          · exact h_bot_new hbx_ta.symm (Or.inr (Or.inl ⟨rfl, ht⟩))
          · have htau_a : P.M.tau a = tsa := h_ta_sa.mp ht
            have hbx_a : P.blockOf a = P.blockOf tsa := by
              have hbt := hP.valid.blockOfTau a ha_in
              rw [htau_a] at hbt
              exact hbt.symm
            have httsa_ec := h_tau_in tsa htsa_in rfl
            rcases (h_ec_mem (P.M.tau tsa)).mp httsa_ec with ht2 | ht2 | ht2 | ht2
            · exact h_bot_new hbx_a (Or.inr (Or.inr ⟨rfl, Or.inr ⟨htau_a, ht2⟩⟩))
            · exact absurd ht2 h_ta_tsa'
            · exact absurd ht2 (h_tau_tsa_eq htau_a)
            · have h_inj : a = tsa := by
                have := congrArg P.M.tauInv (htau_a.trans ht2.symm)
                rwa [hP.valid.mValid.tau_perm.left_inv a ha_in,
                     hP.valid.mValid.tau_perm.left_inv tsa htsa_in] at this
              exact absurd h_inj hne_a_tsa
          · exact absurd ht h_tsa_ta
    · rintro ⟨x, hx, rfl⟩
      have hxM : x ∈ P.M.crosses := ((h_del_cross_iff x).mp hx).1
      exact ⟨hP.iso_no_cross x hxM, fun hm => h_new_no_cross _ hm x hx rfl⟩
  · intro x y hx hy
    change x ∈ (P.M.delete e).crosses at hx
    change y ∈ (P.M.delete e).crosses at hy
    have hxM : x ∈ P.M.crosses := ((h_del_cross_iff x).mp hx).1
    have hyM : y ∈ P.M.crosses := ((h_del_cross_iff y).mp hy).1
    have hsig : (P.M.delete e).sigma x = P.M.sigma x := rfl
    have hx_sig : P.M.sigma x ∈ (P.M.delete e).crosses := by
      rw [h_del_cross_iff]
      refine ⟨Premap.Valid.crosses_mem_sigma hxM, fun hm => ?_⟩
      have hxs : x / 4 = e := by
        have hm' := (mem_edgeCrosses_iff e (P.M.sigma x)).mp hm
        have hdiv : P.M.sigma x / 4 = x / 4 := by
          have hmod4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
          unfold Premap.sigma theta0 sigma0
          cases P.M.oriDual <;> rcases hmod4 with hm | hm | hm | hm <;> simp [hm] <;> omega
        rw [hdiv] at hm'; exact hm'
      exact ((h_del_cross_iff x).mp hx).2 ((mem_edgeCrosses_iff e x).mpr hxs)
    change P.blockOf x = P.blockOf y ↔
      sameOrbit (P.M.delete e).tau x y ∨ sameOrbit (P.M.delete e).tau ((P.M.delete e).sigma x) y
    rw [hsig, hP.tau_sigma_same_block x y hxM hyM,
        OriPackagedV.sameOrbit_delete_iff hP.valid.mValid he hx hy,
        OriPackagedV.sameOrbit_delete_iff hP.valid.mValid he hx_sig hy]

theorem DelPremapInv.foldl_delete (S : List Nat) :
    ∀ P : OriPackagedV, DelPremapInv P → S.Nodup → (∀ x ∈ S, x ∈ P.M.edges) →
      DelPremapInv (S.foldl OriPackagedV.delete P) := by
  induction S with
  | nil => intro P hP _ _; exact hP
  | cons a as ih =>
    intro P hP hnd hsub
    rcases List.nodup_cons.mp hnd with ⟨ha_nin, hnd_as⟩
    have ha : a ∈ P.M.edges := hsub a (by simp)
    apply ih (P.delete a) (hP.delete ha) hnd_as
    intro x hx
    have hxa : x ≠ a := fun heq => ha_nin (heq ▸ hx)
    change x ∈ P.M.edges.erase a
    exact (List.mem_erase_of_ne hxa).mpr (hsub x (by simp [hx]))

theorem nodup_map_inj_on {α β : Type} (l : List α) (f : α → β) (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_nin, hnd_xs⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd_xs (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb]))⟩
    rintro ⟨y, hy, heq⟩
    have hxy : y = x := hinj y (by simp [hy]) x (by simp) heq
    exact hx_nin (hxy ▸ hy)

theorem RatQ_neg_npow (c : RatQ) (n : Nat) : (-c) ^ n = RatQ.negOnePow n * c ^ n := by
  induction n with
  | zero => simp [RatQ.npow_zero, RatQ.negOnePow, RatQ.one_mul]
  | succ n ih =>
    rw [RatQ.npow_succ, RatQ.npow_succ, ih, RatQ.negOnePow_succ]
    simp only [RatQ.neg_mul, RatQ.mul_neg, RatQ.mul_assoc, RatQ.mul_left_comm]

theorem RatQ_prodList_neg_mul_const {α : Type} (l : List α) (c : RatQ) (f : α → RatQ) :
    RatQ.prodList (l.map (fun x => -(c * f x))) =
      RatQ.negOnePow l.length * (c ^ l.length * RatQ.prodList (l.map f)) := by
  induction l with
  | nil => simp [RatQ.prodList, RatQ.negOnePow, RatQ.npow_zero, RatQ.one_mul]
  | cons x xs ih =>
    simp only [List.map_cons, RatQ.prodList, List.length_cons, ih, RatQ.negOnePow_succ, RatQ.npow_succ]
    simp only [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg, RatQ.mul_assoc, RatQ.mul_left_comm]

theorem foldl_erase_nodup {S l : List Nat} (hl : l.Nodup) : (S.foldl List.erase l).Nodup := by
  induction S generalizing l with
  | nil => exact hl
  | cons a as ih => exact ih (hl.erase a)

theorem foldl_delete_Premap_valid (S : List Nat) :
    ∀ M : Premap, M.Valid → S.Nodup → (∀ x ∈ S, x ∈ M.edges) →
      (S.foldl Premap.delete M).Valid := by
  induction S with
  | nil => intro M h _ _; exact h
  | cons a as ih =>
    intro M h hnd hsub
    rcases List.nodup_cons.mp hnd with ⟨ha_nin, hnd_as⟩
    have ha : a ∈ M.edges := hsub a (by simp)
    apply ih (M.delete a) (h.delete ha) hnd_as
    intro x hx
    have hxa : x ≠ a := fun heq => ha_nin (heq ▸ hx)
    change x ∈ M.edges.erase a
    exact (List.mem_erase_of_ne hxa).mpr (hsub x (by simp [hx]))

theorem foldl_delete_Premap_edges (S : List Nat) (M : Premap) :
    (S.foldl Premap.delete M).edges = S.foldl List.erase M.edges := by
  induction S generalizing M with
  | nil => rfl
  | cons a as ih => exact ih (M.delete a)

def witness (P : OriPackagedV) (b : Nat) : Nat :=
  firstMatch (fun x => P.blockOf x == b) P.M.crosses

theorem witness_spec {P : OriPackagedV} (hP : DelPremapInv P) {b : Nat}
    (hb : b ∈ P.blockIds) (hni : b ∉ P.isoBlocks) :
    witness P b ∈ P.M.crosses ∧ P.blockOf (witness P b) = b := by
  rcases (hP.blockOf_iff b hb).mp hni with ⟨x, hx, hbx⟩
  have hs := firstMatch_spec (fun z => P.blockOf z == b) P.M.crosses ⟨x, hx, beq_iff_eq.mpr hbx⟩
  exact ⟨hs.1, beq_iff_eq.mp hs.2⟩

def actBlocks (P : OriPackagedV) : List Nat :=
  P.blockIds.filter (fun b => !P.isoBlocks.contains b)

theorem mem_actBlocks_iff {P : OriPackagedV} {b : Nat} :
    b ∈ actBlocks P ↔ b ∈ P.blockIds ∧ b ∉ P.isoBlocks := by
  unfold actBlocks
  rw [List.mem_filter]
  simp [List.contains_iff_mem]

def phi12 (P₁ P₂ : OriPackagedV) (b : Nat) : Nat :=
  P₂.blockOf (witness P₁ b)

theorem phi12_blockOf {P₁ P₂ : OriPackagedV} (h₁ : DelPremapInv P₁) (h₂ : DelPremapInv P₂)
    (hM : P₁.M = P₂.M) {x : Nat} (hx : x ∈ P₁.M.crosses) :
    phi12 P₁ P₂ (P₁.blockOf x) = P₂.blockOf x := by
  have hb : P₁.blockOf x ∈ P₁.blockIds := h₁.valid.blockOfMem x hx
  have hni : P₁.blockOf x ∉ P₁.isoBlocks := h₁.iso_no_cross x hx
  rcases witness_spec h₁ hb hni with ⟨hw, hbw⟩
  have hw2 : witness P₁ (P₁.blockOf x) ∈ P₂.M.crosses := hM ▸ hw
  have hx2 : x ∈ P₂.M.crosses := hM ▸ hx
  have hso := (h₁.tau_sigma_same_block (witness P₁ (P₁.blockOf x)) x hw hx).mp hbw
  rw [hM] at hso
  exact (h₂.tau_sigma_same_block (witness P₁ (P₁.blockOf x)) x hw2 hx2).mpr hso

theorem phi12_mem {P₁ P₂ : OriPackagedV} (h₁ : DelPremapInv P₁) (h₂ : DelPremapInv P₂)
    (hM : P₁.M = P₂.M) {b : Nat} (hb : b ∈ actBlocks P₁) :
    phi12 P₁ P₂ b ∈ actBlocks P₂ := by
  rcases mem_actBlocks_iff.mp hb with ⟨hb_ids, hni⟩
  rcases witness_spec h₁ hb_ids hni with ⟨hw, _⟩
  have hw2 : witness P₁ b ∈ P₂.M.crosses := hM ▸ hw
  exact mem_actBlocks_iff.mpr ⟨h₂.valid.blockOfMem _ hw2, h₂.iso_no_cross _ hw2⟩

theorem phi12_inv {P₁ P₂ : OriPackagedV} (h₁ : DelPremapInv P₁) (h₂ : DelPremapInv P₂)
    (hM : P₁.M = P₂.M) {b : Nat} (hb : b ∈ actBlocks P₁) :
    phi12 P₂ P₁ (phi12 P₁ P₂ b) = b := by
  rcases mem_actBlocks_iff.mp hb with ⟨hb_ids, hni⟩
  rcases witness_spec h₁ hb_ids hni with ⟨hw, hbw⟩
  have hw2 : witness P₁ b ∈ P₂.M.crosses := hM ▸ hw
  change phi12 P₂ P₁ (P₂.blockOf (witness P₁ b)) = b
  rw [phi12_blockOf h₂ h₁ hM.symm hw2, hbw]

theorem actBlocks_perm {P₁ P₂ : OriPackagedV} (h₁ : DelPremapInv P₁) (h₂ : DelPremapInv P₂)
    (hM : P₁.M = P₂.M) :
    ((actBlocks P₁).map (phi12 P₁ P₂)).Perm (actBlocks P₂) := by
  have hnd1 : (actBlocks P₁).Nodup := h₁.valid.blockIdsNodup.sublist List.filter_sublist
  have hnd2 : (actBlocks P₂).Nodup := h₂.valid.blockIdsNodup.sublist List.filter_sublist
  have hnd_map : ((actBlocks P₁).map (phi12 P₁ P₂)).Nodup := by
    apply nodup_map_inj_on _ _ hnd1
    intro a ha b hb heq
    have ha' := congrArg (phi12 P₂ P₁) heq
    rwa [phi12_inv h₁ h₂ hM ha, phi12_inv h₁ h₂ hM hb] at ha'
  apply nodup_perm_of_mem_iff _ _ hnd_map hnd2
  intro b'
  rw [List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact phi12_mem h₁ h₂ hM hb
  · intro hb'
    refine ⟨phi12 P₂ P₁ b', phi12_mem h₂ h₁ hM.symm hb', phi12_inv h₂ h₁ hM.symm hb'⟩

theorem DelPremapInv.blockIds_perm_split {P : OriPackagedV} (hP : DelPremapInv P) :
    P.blockIds.Perm (actBlocks P ++ P.isoBlocks) := by
  have hnd1 : (actBlocks P).Nodup := hP.valid.blockIdsNodup.sublist List.filter_sublist
  have hnd_app : (actBlocks P ++ P.isoBlocks).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, hP.iso_nodup, fun a ha b hb heq => ?_⟩
    exact (mem_actBlocks_iff.mp ha).2 (heq ▸ hb)
  apply nodup_perm_of_mem_iff _ _ hP.valid.blockIdsNodup hnd_app
  intro b
  rw [List.mem_append, mem_actBlocks_iff]
  constructor
  · intro hb
    by_cases hi : b ∈ P.isoBlocks
    · exact Or.inr hi
    · exact Or.inl ⟨hb, hi⟩
  · rintro (⟨hb, _⟩ | hi)
    · exact hb
    · exact hP.valid.isoMem b hi

theorem DelPremapInv.blockIds_length_eq {P₁ P₂ : OriPackagedV}
    (h₁ : DelPremapInv P₁) (h₂ : DelPremapInv P₂) (hM : P₁.M = P₂.M) :
    P₁.blockIds.length = P₂.blockIds.length := by
  rw [h₁.blockIds_perm_split.length_eq, h₂.blockIds_perm_split.length_eq,
      List.length_append, List.length_append]
  have hlen_act := (actBlocks_perm h₁ h₂ hM).length_eq
  rw [List.length_map] at hlen_act
  have hlen_iso : P₁.isoBlocks.length = P₂.isoBlocks.length := by
    rw [h₁.valid.isoLen, h₂.valid.isoLen, hM]
  omega

theorem DelPremapInv.reachV_iso_eq_aux {P : OriPackagedV} (hP : DelPremapInv P) :
    ∀ {b₁ b₂ : Nat}, OriPackagedV.ReachV P b₁ b₂ →
      (b₁ ∈ P.isoBlocks ∨ b₂ ∈ P.isoBlocks) → b₁ = b₂ := by
  intro b₁ b₂ hr
  induction hr with
  | refl => intro _; rfl
  | @step u v f hf hu hv =>
    intro hor
    exfalso
    have ha : 4 * f ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf
    have hta : P.M.theta (4 * f) ∈ P.M.crosses := Premap.Valid.crosses_mem_theta ha
    rcases hor with hu_i | hv_i
    · exact hP.iso_no_cross _ ha (hu ▸ hu_i)
    · exact hP.iso_no_cross _ hta (hv ▸ hv_i)
  | symm _ ih => intro hor; exact (ih (Or.symm hor)).symm
  | @trans x y z _ _ ih1 ih2 =>
    intro hor
    rcases hor with hx | hz
    · have hxy := ih1 (Or.inl hx)
      have hyz := ih2 (Or.inl (hxy ▸ hx))
      exact hxy.trans hyz
    · have hyz := ih2 (Or.inr hz)
      have hxy := ih1 (Or.inr (hyz ▸ hz))
      exact hxy.trans hyz

theorem DelPremapInv.reachV_iso_eq {P : OriPackagedV} (hP : DelPremapInv P)
    {b₁ b₂ : Nat} (hi : b₁ ∈ P.isoBlocks) (hr : OriPackagedV.ReachV P b₁ b₂) : b₂ = b₁ :=
  (hP.reachV_iso_eq_aux hr (Or.inl hi)).symm

theorem DelPremapInv.reachV_act_mem {P : OriPackagedV} (hP : DelPremapInv P)
    {b₁ b₂ : Nat} (hr : OriPackagedV.ReachV P b₁ b₂) (hb1 : b₁ ∈ actBlocks P) :
    b₂ ∈ actBlocks P := by
  have hb2_ids := OriPackagedV.ReachV.mem_right hP.valid hr
  exact mem_actBlocks_iff.mpr ⟨hb2_ids, fun hb2_i =>
    (mem_actBlocks_iff.mp hb1).2 ((hP.reachV_iso_eq_aux hr (Or.inr hb2_i)) ▸ hb2_i)⟩

theorem DelPremapInv.reachV_act_of_reachV {P₁ P₂ : OriPackagedV}
    (h₁ : DelPremapInv P₁) (h₂ : DelPremapInv P₂) (hM : P₁.M = P₂.M) :
    ∀ {b₁ b₂ : Nat}, OriPackagedV.ReachV P₁ b₁ b₂ →
      b₁ ∈ actBlocks P₁ →
      OriPackagedV.ReachV P₂ (phi12 P₁ P₂ b₁) (phi12 P₁ P₂ b₂) := by
  intro b₁ b₂ hr
  induction hr with
  | refl =>
    intro hb1
    exact OriPackagedV.ReachV.refl (mem_actBlocks_iff.mp (phi12_mem h₁ h₂ hM hb1)).1
  | @step u v f hf hu hv =>
    intro _
    have hf2 : f ∈ P₂.M.edges := hM ▸ hf
    have ha : 4 * f ∈ P₁.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using hf
    have hta : P₁.M.theta (4 * f) ∈ P₁.M.crosses := Premap.Valid.crosses_mem_theta ha
    have h1 : phi12 P₁ P₂ u = P₂.blockOf (4 * f) := by rw [← hu]; exact phi12_blockOf h₁ h₂ hM ha
    have h2 : phi12 P₁ P₂ v = P₂.blockOf (P₂.M.theta (4 * f)) := by
      rw [← hv, ← hM]; exact phi12_blockOf h₁ h₂ hM hta
    exact OriPackagedV.ReachV.step hf2 h1.symm h2.symm
  | @symm u v huv ih =>
    intro hv
    exact (ih (h₁.reachV_act_mem (OriPackagedV.ReachV.symm huv) hv)).symm
  | @trans x y z hxy _ ih1 ih2 =>
    intro hx
    exact (ih1 hx).trans (ih2 (h₁.reachV_act_mem hxy hx))

theorem DelPremapInv.reachV_act_iff {P₁ P₂ : OriPackagedV}
    (h₁ : DelPremapInv P₁) (h₂ : DelPremapInv P₂) (hM : P₁.M = P₂.M)
    {b₁ b₂ : Nat} (hb1 : b₁ ∈ actBlocks P₁) (hb2 : b₂ ∈ actBlocks P₁) :
    OriPackagedV.ReachV P₁ b₁ b₂ ↔ OriPackagedV.ReachV P₂ (phi12 P₁ P₂ b₁) (phi12 P₁ P₂ b₂) := by
  constructor
  · intro hr; exact h₁.reachV_act_of_reachV h₂ hM hr hb1
  · intro hr
    have hback := h₂.reachV_act_of_reachV h₁ hM.symm hr (phi12_mem h₁ h₂ hM hb1)
    rwa [phi12_inv h₁ h₂ hM hb1, phi12_inv h₁ h₂ hM hb2] at hback

theorem nodup_eq_sing_of_mem {l : List Nat} {b : Nat} (hnd : l.Nodup) (hb : b ∈ l)
    (hall : ∀ x ∈ l, x = b) : l = [b] := by
  cases l with
  | nil => simp at hb
  | cons x xs =>
    have hxb : x = b := hall x (by simp)
    subst hxb
    rcases List.nodup_cons.mp hnd with ⟨hx_nin, _⟩
    have hxs : xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy =>
      hx_nin ((hall y (by simp [hy])).symm ▸ hy)
    rw [hxs]

theorem DelPremapInv.iso_compEdges_nil {P : OriPackagedV} (hP : DelPremapInv P)
    {b : Nat} (hb : b ∈ P.isoBlocks) : P.compEdges b = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  unfold OriPackagedV.compEdges at he
  rw [List.mem_filter, OriPackagedV.reachVB_iff hP.valid] at he
  have heq := hP.reachV_iso_eq hb he.2
  have ha : 4 * e ∈ P.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he.1
  exact hP.iso_no_cross _ ha (heq ▸ hb)

theorem DelPremapInv.iso_compBlocks_sing {P : OriPackagedV} (hP : DelPremapInv P)
    {b : Nat} (hb : b ∈ P.isoBlocks) : P.compBlocks b = [b] := by
  have hnd : (P.compBlocks b).Nodup := hP.valid.blockIdsNodup.sublist List.filter_sublist
  apply nodup_eq_sing_of_mem hnd
  · unfold OriPackagedV.compBlocks
    rw [List.mem_filter, OriPackagedV.reachVB_iff hP.valid]
    exact ⟨hP.valid.isoMem b hb, OriPackagedV.ReachV.refl (hP.valid.isoMem b hb)⟩
  · intro x hx
    unfold OriPackagedV.compBlocks at hx
    rw [List.mem_filter, OriPackagedV.reachVB_iff hP.valid] at hx
    exact hP.reachV_iso_eq hb hx.2

theorem DelPremapInv.iso_compIsoCount_one {P : OriPackagedV} (hP : DelPremapInv P)
    {b : Nat} (hb : b ∈ P.isoBlocks) : P.compIsoCount b = 1 := by
  unfold OriPackagedV.compIsoCount
  have hfilt : P.isoBlocks.filter (P.reachVB b) = [b] := by
    apply nodup_eq_sing_of_mem (hP.iso_nodup.sublist List.filter_sublist)
    · rw [List.mem_filter, OriPackagedV.reachVB_iff hP.valid]
      exact ⟨hb, OriPackagedV.ReachV.refl (hP.valid.isoMem b hb)⟩
    · intro x hx
      rw [List.mem_filter, OriPackagedV.reachVB_iff hP.valid] at hx
      exact hP.reachV_iso_eq hb hx.2
  rw [hfilt]; rfl

theorem DelPremapInv.iso_compGamma_zero {P : OriPackagedV} (hP : DelPremapInv P)
    {b : Nat} (hb : b ∈ P.isoBlocks) : P.compGamma b = 0 := by
  unfold OriPackagedV.compGamma OriPackagedV.compW
  rw [hP.iso_compEdges_nil hb, hP.iso_compBlocks_sing hb]
  have hsub_b : (P.compSubPremap b).bCount = 1 := by
    unfold Premap.bCount OriPackagedV.compSubPremap
    rw [hP.iso_compEdges_nil hb, hP.iso_compIsoCount_one hb]
    have hcr : Premap.crosses { edges := [], oriDual := P.M.oriDual, tau := P.M.tau, tauInv := P.M.tauInv, emptyV := 1 } = [] := rfl
    change cycleCount _ (Premap.crosses _) / 2 + 1 = 1
    rw [hcr]
    simp [cycleCount]
  rw [hsub_b]
  simp only [List.length_nil, List.length_cons, List.foldl_cons, List.foldl_nil, hP.bw_zero]
  omega

theorem DelPremapInv.iso_isCompOrientableB_true {P : OriPackagedV} (hP : DelPremapInv P)
    {b : Nat} (hb : b ∈ P.isoBlocks) : P.isCompOrientableB b = true := by
  rw [OriPackagedV.isCompOrientableB_iff hP.valid (hP.valid.isoMem b hb)]
  refine ⟨fun x _ => hP.bno_false x, fun _ => false, fun e he => ?_⟩
  rw [hP.iso_compEdges_nil hb] at he
  simp at he

def nonIsoReps (P : OriPackagedV) : List Nat :=
  P.compReps.filter (fun r => !P.isoBlocks.contains r)

theorem mem_nonIsoReps_iff {P : OriPackagedV} {r : Nat} :
    r ∈ nonIsoReps P ↔ r ∈ P.compReps ∧ r ∉ P.isoBlocks := by
  unfold nonIsoReps
  rw [List.mem_filter]
  simp [List.contains_iff_mem]

theorem DelPremapInv.compReps_perm_split {P : OriPackagedV} (hP : DelPremapInv P) :
    P.compReps.Perm (nonIsoReps P ++ P.isoBlocks) := by
  have hnd1 : (nonIsoReps P).Nodup := (OriPackagedV.compReps_nodup hP.valid).sublist List.filter_sublist
  have hnd_app : (nonIsoReps P ++ P.isoBlocks).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, hP.iso_nodup, fun a ha b hb heq => ?_⟩
    exact (mem_nonIsoReps_iff.mp ha).2 (heq ▸ hb)
  apply nodup_perm_of_mem_iff _ _ (OriPackagedV.compReps_nodup hP.valid) hnd_app
  intro r
  rw [List.mem_append, mem_nonIsoReps_iff]
  constructor
  · intro hr
    by_cases hi : r ∈ P.isoBlocks
    · exact Or.inr hi
    · exact Or.inl ⟨hr, hi⟩
  · rintro (⟨hr, _⟩ | hi)
    · exact hr
    · rw [OriPackagedV.mem_compReps_iff hP.valid]
      refine ⟨hP.valid.isoMem r hi, fun b' _ hbr => ?_⟩
      have heq := (hP.reachV_iso_eq_aux hbr (Or.inr hi)).symm
      omega

theorem DelPremapInv.nonIsoReps_sub_actBlocks {P : OriPackagedV} (hP : DelPremapInv P)
    {r : Nat} (hr : r ∈ nonIsoReps P) : r ∈ actBlocks P := by
  rcases mem_nonIsoReps_iff.mp hr with ⟨hr_c, hr_ni⟩
  have hr_ids := ((OriPackagedV.mem_compReps_iff hP.valid).mp hr_c).1
  exact mem_actBlocks_iff.mpr ⟨hr_ids, hr_ni⟩

def rep2 (P₁ P₂ : OriPackagedV) (r : Nat) : Nat :=
  firstMatch (fun r' => P₂.reachVB (phi12 P₁ P₂ r) r') (nonIsoReps P₂)

theorem rep2_spec {P₁ P₂ : OriPackagedV} (h₁ : DelPremapInv P₁) (h₂ : DelPremapInv P₂)
    (hM : P₁.M = P₂.M) {r : Nat} (hr : r ∈ nonIsoReps P₁) :
    rep2 P₁ P₂ r ∈ nonIsoReps P₂ ∧ OriPackagedV.ReachV P₂ (phi12 P₁ P₂ r) (rep2 P₁ P₂ r) := by
  have hr_act : r ∈ actBlocks P₁ := h₁.nonIsoReps_sub_actBlocks hr
  have hphi_act : phi12 P₁ P₂ r ∈ actBlocks P₂ := phi12_mem h₁ h₂ hM hr_act
  have hphi_ids : phi12 P₁ P₂ r ∈ P₂.blockIds := (mem_actBlocks_iff.mp hphi_act).1
  rcases OriPackagedV.exists_compRep_of_mem h₂.valid hphi_ids with ⟨r', hr'_c, hr'_r⟩
  have hr'_ni : r' ∉ P₂.isoBlocks := fun hi =>
    (mem_actBlocks_iff.mp hphi_act).2 ((h₂.reachV_iso_eq hi hr'_r) ▸ hi)
  have hex : ∃ x ∈ nonIsoReps P₂, P₂.reachVB (phi12 P₁ P₂ r) x = true :=
    ⟨r', mem_nonIsoReps_iff.mpr ⟨hr'_c, hr'_ni⟩,
      (OriPackagedV.reachVB_iff h₂.valid _ _).mpr (OriPackagedV.ReachV.symm hr'_r)⟩
  have hs := firstMatch_spec (fun x => P₂.reachVB (phi12 P₁ P₂ r) x) (nonIsoReps P₂) hex
  exact ⟨hs.1, (OriPackagedV.reachVB_iff h₂.valid _ _).mp hs.2⟩

theorem nonIsoReps_perm {P₁ P₂ : OriPackagedV} (h₁ : DelPremapInv P₁) (h₂ : DelPremapInv P₂)
    (hM : P₁.M = P₂.M) :
    ((nonIsoReps P₁).map (rep2 P₁ P₂)).Perm (nonIsoReps P₂) := by
  have hnd1 : (nonIsoReps P₁).Nodup := (OriPackagedV.compReps_nodup h₁.valid).sublist List.filter_sublist
  have hnd2 : (nonIsoReps P₂).Nodup := (OriPackagedV.compReps_nodup h₂.valid).sublist List.filter_sublist
  have hnd_map : ((nonIsoReps P₁).map (rep2 P₁ P₂)).Nodup := by
    apply nodup_map_inj_on _ _ hnd1
    intro a ha b hb heq
    rcases rep2_spec h₁ h₂ hM ha with ⟨_, hra⟩
    rcases rep2_spec h₁ h₂ hM hb with ⟨_, hrb⟩
    have h2 : OriPackagedV.ReachV P₂ (phi12 P₁ P₂ a) (phi12 P₁ P₂ b) :=
      hra.trans (heq ▸ OriPackagedV.ReachV.symm hrb)
    have h1 : OriPackagedV.ReachV P₁ a b :=
      (h₁.reachV_act_iff h₂ hM (h₁.nonIsoReps_sub_actBlocks ha) (h₁.nonIsoReps_sub_actBlocks hb)).mpr h2
    rcases (OriPackagedV.mem_compReps_iff h₁.valid).mp (mem_nonIsoReps_iff.mp ha).1 with ⟨ha_ids, hmina⟩
    rcases (OriPackagedV.mem_compReps_iff h₁.valid).mp (mem_nonIsoReps_iff.mp hb).1 with ⟨hb_ids, hminb⟩
    have hle1 := hmina b hb_ids (OriPackagedV.ReachV.symm h1)
    have hle2 := hminb a ha_ids h1
    omega
  apply nodup_perm_of_mem_iff _ _ hnd_map hnd2
  intro r2
  rw [List.mem_map]
  constructor
  · rintro ⟨r1, hr1, rfl⟩
    exact (rep2_spec h₁ h₂ hM hr1).1
  · intro hr2
    have hr2_act : r2 ∈ actBlocks P₂ := h₂.nonIsoReps_sub_actBlocks hr2
    have hphi_act : phi12 P₂ P₁ r2 ∈ actBlocks P₁ := phi12_mem h₂ h₁ hM.symm hr2_act
    have hphi_ids : phi12 P₂ P₁ r2 ∈ P₁.blockIds := (mem_actBlocks_iff.mp hphi_act).1
    rcases OriPackagedV.exists_compRep_of_mem h₁.valid hphi_ids with ⟨r1, hr1_c, hr1_r⟩
    have hr1_ni : r1 ∉ P₁.isoBlocks := fun hi =>
      (mem_actBlocks_iff.mp hphi_act).2 ((h₁.reachV_iso_eq hi hr1_r) ▸ hi)
    have hr1 : r1 ∈ nonIsoReps P₁ := mem_nonIsoReps_iff.mpr ⟨hr1_c, hr1_ni⟩
    refine ⟨r1, hr1, ?_⟩
    have h1 : OriPackagedV.ReachV P₁ r1 (phi12 P₂ P₁ r2) := hr1_r
    have h2 : OriPackagedV.ReachV P₂ (phi12 P₁ P₂ r1) r2 := by
      have hh := (h₁.reachV_act_iff h₂ hM (h₁.nonIsoReps_sub_actBlocks hr1) hphi_act).mp h1
      rwa [phi12_inv h₂ h₁ hM.symm hr2_act] at hh
    rcases rep2_spec h₁ h₂ hM hr1 with ⟨hrep_ni, hrep_r⟩
    have hrr : OriPackagedV.ReachV P₂ (rep2 P₁ P₂ r1) r2 :=
      (OriPackagedV.ReachV.symm hrep_r).trans h2
    rcases (OriPackagedV.mem_compReps_iff h₂.valid).mp (mem_nonIsoReps_iff.mp hrep_ni).1 with ⟨h1_ids, hmin1⟩
    rcases (OriPackagedV.mem_compReps_iff h₂.valid).mp (mem_nonIsoReps_iff.mp hr2).1 with ⟨h2_ids, hmin2⟩
    have hle1 := hmin1 r2 h2_ids (OriPackagedV.ReachV.symm hrr)
    have hle2 := hmin2 (rep2 P₁ P₂ r1) h1_ids hrr
    omega

theorem compEdges_match {P₁ P₂ : OriPackagedV} (h₁ : DelPremapInv P₁) (h₂ : DelPremapInv P₂)
    (hM : P₁.M = P₂.M) {r₁ : Nat} (hr1 : r₁ ∈ nonIsoReps P₁) :
    P₁.compEdges r₁ = P₂.compEdges (rep2 P₁ P₂ r₁) := by
  unfold OriPackagedV.compEdges
  rw [hM]
  apply List.filter_congr
  intro e he
  have he1 : e ∈ P₁.M.edges := hM ▸ he
  have ha1 : 4 * e ∈ P₁.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he1
  have hbu1 : P₁.blockOf (4 * e) ∈ actBlocks P₁ :=
    mem_actBlocks_iff.mpr ⟨h₁.valid.blockOfMem _ ha1, h₁.iso_no_cross _ ha1⟩
  have hr1_act : r₁ ∈ actBlocks P₁ := h₁.nonIsoReps_sub_actBlocks hr1
  rcases rep2_spec h₁ h₂ hM hr1 with ⟨_, hrep_r⟩
  apply Bool.eq_iff_iff.mpr
  rw [OriPackagedV.reachVB_iff h₁.valid, OriPackagedV.reachVB_iff h₂.valid]
  have hiff := h₁.reachV_act_iff h₂ hM hr1_act hbu1
  rw [phi12_blockOf h₁ h₂ hM ha1] at hiff
  exact hiff.trans ⟨fun h => (OriPackagedV.ReachV.symm hrep_r).trans h,
    fun h => hrep_r.trans h⟩

theorem compGamma_match {P₁ P₂ : OriPackagedV} (h₁ : DelPremapInv P₁) (h₂ : DelPremapInv P₂)
    (hM : P₁.M = P₂.M) {r₁ : Nat} (hr1 : r₁ ∈ nonIsoReps P₁) :
    P₁.compGamma r₁ = P₂.compGamma (rep2 P₁ P₂ r₁) := by
  let r₂ := rep2 P₁ P₂ r₁
  rcases rep2_spec h₁ h₂ hM hr1 with ⟨hr2, hrep_r⟩
  have hr1_act : r₁ ∈ actBlocks P₁ := h₁.nonIsoReps_sub_actBlocks hr1
  have hed : P₁.compEdges r₁ = P₂.compEdges r₂ := compEdges_match h₁ h₂ hM hr1
  have hblk_perm : ((P₁.compBlocks r₁).map (phi12 P₁ P₂)).Perm (P₂.compBlocks r₂) := by
    have hnd1 : (P₁.compBlocks r₁).Nodup := h₁.valid.blockIdsNodup.sublist List.filter_sublist
    have hnd2 : (P₂.compBlocks r₂).Nodup := h₂.valid.blockIdsNodup.sublist List.filter_sublist
    have hsub1 : ∀ b ∈ P₁.compBlocks r₁, b ∈ actBlocks P₁ := fun b hb => by
      unfold OriPackagedV.compBlocks at hb
      rw [List.mem_filter, OriPackagedV.reachVB_iff h₁.valid] at hb
      exact h₁.reachV_act_mem hb.2 hr1_act
    have hnd_map : ((P₁.compBlocks r₁).map (phi12 P₁ P₂)).Nodup := by
      apply nodup_map_inj_on _ _ hnd1
      intro a ha b hb heq
      have ha' := congrArg (phi12 P₂ P₁) heq
      rwa [phi12_inv h₁ h₂ hM (hsub1 a ha), phi12_inv h₁ h₂ hM (hsub1 b hb)] at ha'
    apply nodup_perm_of_mem_iff _ _ hnd_map hnd2
    intro b'
    rw [List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hb_act := hsub1 b hb
      unfold OriPackagedV.compBlocks at hb ⊢
      rw [List.mem_filter, OriPackagedV.reachVB_iff h₁.valid] at hb
      rw [List.mem_filter, OriPackagedV.reachVB_iff h₂.valid]
      refine ⟨(mem_actBlocks_iff.mp (phi12_mem h₁ h₂ hM hb_act)).1, ?_⟩
      exact (OriPackagedV.ReachV.symm hrep_r).trans ((h₁.reachV_act_iff h₂ hM hr1_act hb_act).mp hb.2)
    · intro hb'
      unfold OriPackagedV.compBlocks at hb'
      rw [List.mem_filter, OriPackagedV.reachVB_iff h₂.valid] at hb'
      have hb'_act : b' ∈ actBlocks P₂ := h₂.reachV_act_mem hb'.2 (h₂.nonIsoReps_sub_actBlocks hr2)
      let b := phi12 P₂ P₁ b'
      have hb_act : b ∈ actBlocks P₁ := phi12_mem h₂ h₁ hM.symm hb'_act
      have hrb : OriPackagedV.ReachV P₁ r₁ b := by
        rw [h₁.reachV_act_iff h₂ hM hr1_act hb_act]
        change OriPackagedV.ReachV P₂ (phi12 P₁ P₂ r₁) (phi12 P₁ P₂ (phi12 P₂ P₁ b'))
        rw [phi12_inv h₂ h₁ hM.symm hb'_act]
        exact hrep_r.trans hb'.2
      refine ⟨b, ?_, phi12_inv h₂ h₁ hM.symm hb'_act⟩
      unfold OriPackagedV.compBlocks
      rw [List.mem_filter, OriPackagedV.reachVB_iff h₁.valid]
      exact ⟨(mem_actBlocks_iff.mp hb_act).1, hrb⟩
  have hblk_len : (P₁.compBlocks r₁).length = (P₂.compBlocks r₂).length := by
    simpa [List.length_map] using hblk_perm.length_eq
  have hiso1 : P₁.compIsoCount r₁ = 0 := by
    unfold OriPackagedV.compIsoCount
    have hf : P₁.isoBlocks.filter (P₁.reachVB r₁) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
        rw [List.mem_filter, OriPackagedV.reachVB_iff h₁.valid] at hx
        exact (mem_actBlocks_iff.mp hr1_act).2 ((h₁.reachV_iso_eq hx.1 (OriPackagedV.ReachV.symm hx.2)) ▸ hx.1)
    rw [hf]; rfl
  have hiso2 : P₂.compIsoCount r₂ = 0 := by
    unfold OriPackagedV.compIsoCount
    have hr2_act := h₂.nonIsoReps_sub_actBlocks hr2
    have hf : P₂.isoBlocks.filter (P₂.reachVB r₂) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
        rw [List.mem_filter, OriPackagedV.reachVB_iff h₂.valid] at hx
        have hxr : x = r₂ := (h₂.reachV_iso_eq hx.1 (OriPackagedV.ReachV.symm hx.2)).symm
        have hr_iso : r₂ ∈ P₂.isoBlocks := hxr ▸ hx.1
        exact (mem_actBlocks_iff.mp hr2_act).2 hr_iso
    rw [hf]; rfl
  have hsub_eq : P₁.compSubPremap r₁ = P₂.compSubPremap r₂ := by
    unfold OriPackagedV.compSubPremap
    rw [hed, hiso1, hiso2, hM]
  have hfold_zero : ∀ (f : Nat → Nat) (hf : ∀ b, f b = 0) (l : List Nat) (acc : Nat),
      l.foldl (fun a b => a + f b) acc = acc := by
    intro f hf l
    induction l with
    | nil => intro acc; rfl
    | cons x xs ih => intro acc; rw [List.foldl_cons, hf x, Nat.add_zero]; exact ih acc
  have hw1 : P₁.compW r₁ = 0 := hfold_zero P₁.blockW h₁.bw_zero (P₁.compBlocks r₁) 0
  have hw2 : P₂.compW r₂ = 0 := hfold_zero P₂.blockW h₂.bw_zero (P₂.compBlocks r₂) 0
  unfold OriPackagedV.compGamma
  rw [hed, hblk_len, hsub_eq, hw1, hw2]

theorem isCompOrientableB_match {P₁ P₂ : OriPackagedV} (h₁ : DelPremapInv P₁) (h₂ : DelPremapInv P₂)
    (hM : P₁.M = P₂.M) {r₁ : Nat} (hr1 : r₁ ∈ nonIsoReps P₁) :
    P₁.isCompOrientableB r₁ = P₂.isCompOrientableB (rep2 P₁ P₂ r₁) := by
  let r₂ := rep2 P₁ P₂ r₁
  rcases rep2_spec h₁ h₂ hM hr1 with ⟨hr2, _⟩
  have hr1_ids : r₁ ∈ P₁.blockIds := (mem_actBlocks_iff.mp (h₁.nonIsoReps_sub_actBlocks hr1)).1
  have hr2_ids : r₂ ∈ P₂.blockIds := (mem_actBlocks_iff.mp (h₂.nonIsoReps_sub_actBlocks hr2)).1
  apply Bool.eq_iff_iff.mpr
  rw [OriPackagedV.isCompOrientableB_iff h₁.valid hr1_ids,
      OriPackagedV.isCompOrientableB_iff h₂.valid hr2_ids]
  let flip : Nat → Bool := fun b => P₁.ePlus (witness P₁ b) != P₂.ePlus (witness P₁ b)
  have hbne_not : ∀ u v : Bool, ((!u) != (!v)) = (u != v) := by decide
  have hbne_cancel : ∀ u v : Bool, (u != (u != v)) = v := by decide
  have hif_not : ∀ u v : Bool, (if u then !v else v) = !(u == v) := by decide
  have hxor_eq : ∀ u v a b : Bool, (!( (u != a) == (v != b) )) = ((!(u == v)) != (a != b)) := by decide
  have hcol_xor : ∀ u v a b : Bool, ((u != a) == (v != b)) = ((u == v) != (a != b)) := by decide
  have hePlus_rel : ∀ y ∈ P₁.M.crosses, P₂.ePlus y = (P₁.ePlus y != flip (P₁.blockOf y)) := by
    intro y hy
    have hb_ids : P₁.blockOf y ∈ P₁.blockIds := h₁.valid.blockOfMem y hy
    have hb_ni : P₁.blockOf y ∉ P₁.isoBlocks := h₁.iso_no_cross y hy
    rcases witness_spec h₁ hb_ids hb_ni with ⟨hw, hbw⟩
    have hso := (h₁.tau_sigma_same_block (witness P₁ (P₁.blockOf y)) y hw hy).mp hbw
    have hw2 : witness P₁ (P₁.blockOf y) ∈ P₂.M.crosses := hM ▸ hw
    have hy2 : y ∈ P₂.M.crosses := hM ▸ hy
    have hflip_y : (P₁.ePlus y != P₂.ePlus y) = flip (P₁.blockOf y) := by
      rcases hso with hso1 | hso2
      · have he1 := Premap.Valid.ePlus_eq_of_sameOrbit h₁.valid h₁.bno_false hw hso1
        have he2 := Premap.Valid.ePlus_eq_of_sameOrbit h₂.valid h₂.bno_false hw2 (hM ▸ hso1)
        rw [he1, he2]
      · have hsig1 := Premap.Valid.crosses_mem_sigma hw
        have hsig2 : P₂.M.sigma (witness P₁ (P₁.blockOf y)) ∈ P₂.M.crosses := Premap.Valid.crosses_mem_sigma hw2
        have he1 := (Premap.Valid.ePlus_eq_of_sameOrbit h₁.valid h₁.bno_false hsig1 hso2).trans
          (h₁.valid.ePlusSigma _ hw (h₁.bno_false _))
        have hso2' : sameOrbit P₂.M.tau (P₂.M.sigma (witness P₁ (P₁.blockOf y))) y := hM ▸ hso2
        have he2 := (Premap.Valid.ePlus_eq_of_sameOrbit h₂.valid h₂.bno_false hsig2 hso2').trans
          (h₂.valid.ePlusSigma _ hw2 (h₂.bno_false _))
        rw [he1, he2, hbne_not]
    rw [← hflip_y, hbne_cancel]
  have hedge_rel : ∀ e ∈ P₁.M.edges,
      P₂.edgeSignB e = (P₁.edgeSignB e != (flip (P₁.blockOf (4 * e)) != flip (P₁.blockOf (P₁.M.theta (4 * e))))) := by
    intro e he
    have ha1 : 4 * e ∈ P₁.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using he
    have hta1 : P₁.M.theta (4 * e) ∈ P₁.M.crosses := Premap.Valid.crosses_mem_theta ha1
    have ha2 : 4 * e ∈ P₂.M.crosses := hM ▸ ha1
    have hta2 : P₂.M.theta (4 * e) ∈ P₂.M.crosses := hM ▸ hta1
    have hes1 : P₁.edgeSignB e = !(P₁.ePlus (4 * e) == P₁.ePlus (P₁.M.theta (4 * e))) := by
      unfold OriPackagedV.edgeSignB; dsimp only
      rw [P₁.M.theta_sigma_comm, h₁.valid.ePlusSigma _ hta1 (h₁.bno_false _)]
      exact hif_not _ _
    have hes2 : P₂.edgeSignB e = !(P₂.ePlus (4 * e) == P₂.ePlus (P₂.M.theta (4 * e))) := by
      unfold OriPackagedV.edgeSignB; dsimp only
      rw [P₂.M.theta_sigma_comm, h₂.valid.ePlusSigma _ hta2 (h₂.bno_false _)]
      exact hif_not _ _
    rw [hes2, ← hM, hePlus_rel (4 * e) ha1, hePlus_rel (P₁.M.theta (4 * e)) hta1, hxor_eq, ← hes1]
  have hed_eq : P₁.compEdges r₁ = P₂.compEdges r₂ := compEdges_match h₁ h₂ hM hr1
  constructor
  · rintro ⟨_, col1, hcol1⟩
    refine ⟨fun b _ => h₂.bno_false b, fun b' => col1 (phi12 P₂ P₁ b') != flip (phi12 P₂ P₁ b'), fun e he => ?_⟩
    have he1 : e ∈ P₁.compEdges r₁ := hed_eq ▸ he
    have heM : e ∈ P₁.M.edges := (List.mem_filter.mp he1).1
    have ha1 : 4 * e ∈ P₁.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using heM
    have hta1 : P₁.M.theta (4 * e) ∈ P₁.M.crosses := Premap.Valid.crosses_mem_theta ha1
    have ha2 : 4 * e ∈ P₂.M.crosses := hM ▸ ha1
    have hta2 : P₂.M.theta (4 * e) ∈ P₂.M.crosses := hM ▸ hta1
    have ht_eq : P₂.M.theta (4 * e) = P₁.M.theta (4 * e) := by rw [hM]
    dsimp only
    rw [phi12_blockOf h₂ h₁ hM.symm ha2, phi12_blockOf h₂ h₁ hM.symm hta2, ht_eq]
    rw [hcol_xor, hcol1 e he1, ← hedge_rel e heM]
  · rintro ⟨_, col2, hcol2⟩
    refine ⟨fun b _ => h₁.bno_false b, fun b => col2 (phi12 P₁ P₂ b) != flip b, fun e he => ?_⟩
    have he2 : e ∈ P₂.compEdges r₂ := hed_eq ▸ he
    have heM : e ∈ P₁.M.edges := (List.mem_filter.mp he).1
    have ha1 : 4 * e ∈ P₁.M.crosses := by unfold Premap.crosses; rw [mem_activeCrosses_iff]; simpa using heM
    have hta1 : P₁.M.theta (4 * e) ∈ P₁.M.crosses := Premap.Valid.crosses_mem_theta ha1
    have ht_eq : P₂.M.theta (4 * e) = P₁.M.theta (4 * e) := by rw [hM]
    dsimp only
    rw [phi12_blockOf h₁ h₂ hM ha1, phi12_blockOf h₁ h₂ hM hta1, hcol_xor]
    have hc2 := hcol2 e he2
    rw [ht_eq] at hc2
    rw [hc2, hedge_rel e heM]
    exact (by decide : ∀ a b : Bool, ((a != b) != b) = a) _ _

theorem DelPremapInv.charSum_perm {P₁ P₂ : OriPackagedV} (h₁ : DelPremapInv P₁)
    (h₂ : DelPremapInv P₂) (hM : P₁.M = P₂.M) (G : GroupSpec) :
    (P₁.compReps.map (fun r => charSum G (P₁.isCompOrientableB r) (P₁.compGamma r))).Perm
      (P₂.compReps.map (fun r => charSum G (P₂.isCompOrientableB r) (P₂.compGamma r))) := by
  have hp1 := (h₁.compReps_perm_split).map (fun r => charSum G (P₁.isCompOrientableB r) (P₁.compGamma r))
  have hp2 := (h₂.compReps_perm_split).map (fun r => charSum G (P₂.isCompOrientableB r) (P₂.compGamma r))
  rw [List.map_append] at hp1 hp2
  have hnon_eq : (nonIsoReps P₁).map (fun r => charSum G (P₁.isCompOrientableB r) (P₁.compGamma r)) =
      ((nonIsoReps P₁).map (rep2 P₁ P₂)).map (fun r => charSum G (P₂.isCompOrientableB r) (P₂.compGamma r)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    dsimp only [Function.comp]
    rw [isCompOrientableB_match h₁ h₂ hM hr, compGamma_match h₁ h₂ hM hr]
  have hnon_perm : ((nonIsoReps P₁).map (fun r => charSum G (P₁.isCompOrientableB r) (P₁.compGamma r))).Perm
      ((nonIsoReps P₂).map (fun r => charSum G (P₂.isCompOrientableB r) (P₂.compGamma r))) := by
    rw [hnon_eq]
    exact (nonIsoReps_perm h₁ h₂ hM).map _
  have hiso_len : P₁.isoBlocks.length = P₂.isoBlocks.length := by
    rw [h₁.valid.isoLen, h₂.valid.isoLen, hM]
  have hiso1 : P₁.isoBlocks.map (fun r => charSum G (P₁.isCompOrientableB r) (P₁.compGamma r)) =
      List.replicate P₁.isoBlocks.length (charSum G true 0) := by
    have : P₁.isoBlocks.map (fun r => charSum G (P₁.isCompOrientableB r) (P₁.compGamma r)) =
        P₁.isoBlocks.map (fun _ => charSum G true 0) :=
      List.map_congr_left fun b hb => by rw [h₁.iso_isCompOrientableB_true hb, h₁.iso_compGamma_zero hb]
    rw [this, List.map_const']
  have hiso2 : P₂.isoBlocks.map (fun r => charSum G (P₂.isCompOrientableB r) (P₂.compGamma r)) =
      List.replicate P₂.isoBlocks.length (charSum G true 0) := by
    have : P₂.isoBlocks.map (fun r => charSum G (P₂.isCompOrientableB r) (P₂.compGamma r)) =
        P₂.isoBlocks.map (fun _ => charSum G true 0) :=
      List.map_congr_left fun b hb => by rw [h₂.iso_isCompOrientableB_true hb, h₂.iso_compGamma_zero hb]
    rw [this, List.map_const']
  have hiso_eq : P₁.isoBlocks.map (fun r => charSum G (P₁.isCompOrientableB r) (P₁.compGamma r)) =
      P₂.isoBlocks.map (fun r => charSum G (P₂.isCompOrientableB r) (P₂.compGamma r)) := by
    rw [hiso1, hiso2, hiso_len]
  exact hp1.trans ((hnon_perm.append (hiso_eq ▸ List.Perm.refl _)).trans hp2.symm)

theorem glrv_agreement_q {M : Premap} (h : M.Valid) (G : GroupSpec) :
    q_Gamma (OriPackaged.ofPremap M) G = q_GLRV M G := by
  unfold q_Gamma q_GLRV T_pm
  dsimp only [OriPackaged.edges, OriPackaged.ofPremap]
  have hnd_e : M.edges.Nodup := h.edges_nodup
  change RatQ.negOnePow (M.edges.length + (OriPackagedV.ofPremap M).blockIds.length) *
      evalPoly RatQ.commRingOps (qVal G)
        ((subsets M.edges).map (fun A =>
          (Phi_pm_vars (delNotIn A M.edges (OriPackagedV.ofPremap M)) true ++
           Phi_pm_vars (delIn A M.edges (OriPackagedV.ofPremap M.dual)) false, 1))) = _
  unfold evalPoly
  simp only [List.map_map, Function.comp_def]
  rw [RatQ_sumListR_eq, ← RatQ.sumList_map_mul_left, List.map_map]
  congr 1
  apply List.map_congr_left
  intro A hA
  dsimp only [Function.comp]
  have h1 : RatQ.commRingOps.ofInt 1 = 1 := rfl
  have hmul1 : ∀ z : RatQ, RatQ.commRingOps.mul 1 z = z := RatQ.one_mul
  rw [h1, hmul1, RatQ_prodListR_eq, List.map_append, RatQ.prodList_append]
  have hf_one : RatQ.prodList ((Phi_pm_vars (delIn A M.edges (OriPackagedV.ofPremap M.dual)) false).map (qVal G)) = 1 := by
    apply RatQ_prodList_all_one
    intro w hw
    unfold Phi_pm_vars at hw
    rw [List.mem_append, List.mem_replicate, List.mem_map] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨r, _, rfl⟩ <;> rfl
  rw [hf_one, RatQ.mul_one]
  let S_del := M.edges.filter (fun x => !A.contains x)
  let P₁ := delNotIn A M.edges (OriPackagedV.ofPremap M)
  let sub := S_del.foldl Premap.delete M
  let P₂ := OriPackagedV.ofPremap sub
  have hS_nd : S_del.Nodup := hnd_e.sublist List.filter_sublist
  have hS_sub : ∀ x ∈ S_del, x ∈ M.edges := fun x hx => (List.mem_filter.mp hx).1
  have hinv1 : DelPremapInv P₁ :=
    DelPremapInv.foldl_delete S_del (OriPackagedV.ofPremap M) (DelPremapInv.ofPremap h) hS_nd hS_sub
  have hsub_v : sub.Valid := foldl_delete_Premap_valid S_del M h hS_nd hS_sub
  have hinv2 : DelPremapInv P₂ := DelPremapInv.ofPremap hsub_v
  have hM_eq : P₁.M = P₂.M := foldl_delete_M S_del (OriPackagedV.ofPremap M)
  have h_blk_len : (OriPackagedV.ofPremap M).blockIds.length = P₁.blockIds.length := by
    have hfold_ids : ∀ (S : List Nat) (Q : OriPackagedV),
        (S.foldl OriPackagedV.delete Q).blockIds = Q.blockIds := by
      intro S
      induction S with
      | nil => intro Q; rfl
      | cons a as ih => intro Q; exact ih (Q.delete a)
    exact (hfold_ids S_del (OriPackagedV.ofPremap M)).symm ▸ rfl
  have h_blk_eq : P₁.blockIds.length = P₂.blockIds.length := hinv1.blockIds_length_eq hinv2 hM_eq
  have h_ed_perm : sub.edges.Perm A := by
    rw [foldl_delete_Premap_edges]
    apply nodup_perm_of_mem_iff _ _ (foldl_erase_nodup hnd_e) (mem_subsets_nodup hnd_e hA)
    intro x
    rw [mem_foldl_erase hnd_e]
    by_cases hxA : x ∈ A
    · simp [S_del, hxA, List.contains_eq_mem, mem_subsets_subset hA x hxA]
    · simp [S_del, hxA, List.contains_eq_mem]
  have h_ed_len : P₁.M.edges.length = A.length := by
    rw [hM_eq]; exact h_ed_perm.length_eq
  have hA_le : A.length ≤ M.edges.length := by
    have hsub_le : ∀ (S l : List Nat), (S.foldl List.erase l).length ≤ l.length := by
      intro S
      induction S with
      | nil => intro l; exact Nat.le_refl _
      | cons x xs ih => intro l; exact Nat.le_trans (ih _) List.length_erase_le
    have hsub_len : sub.edges.length ≤ M.edges.length := by
      rw [foldl_delete_Premap_edges]; exact hsub_le S_del M.edges
    rw [← h_ed_len, hM_eq]; exact hsub_len
  unfold Phi_pm_vars
  simp only [↓reduceIte, List.map_append, List.map_replicate, List.map_map, Function.comp_def]
  rw [RatQ.prodList_append, RatQ_prodList_replicate]
  dsimp only [qVal]
  rw [RatQ_neg_npow, RatQ_prodList_neg_mul_const]
  have hle_b := hinv1.valid.blockIds_length_le
  have hnull : P₁.nullity + P₁.blockIds.length = P₁.M.edges.length + P₁.compReps.length := by
    unfold OriPackagedV.nullity; omega
  have hmod : (M.edges.length + (OriPackagedV.ofPremap M).blockIds.length +
      (P₁.nullity + P₁.compReps.length)) % 2 = (M.edges.length - A.length) % 2 := by
    rw [h_blk_len]
    have heq_m : M.edges.length + P₁.blockIds.length + (P₁.nullity + P₁.compReps.length) =
        M.edges.length + A.length + 2 * P₁.compReps.length := by omega
    rw [heq_m]; omega
  have hpow_exp : ((P₁.nullity : Int) - (P₁.compReps.length : Int)) =
      ((P₂.M.edges.length : Int) - (P₂.blockIds.length : Int)) := by
    rw [← hM_eq, ← h_blk_eq]
    unfold OriPackagedV.nullity
    omega
  have hchar_perm : RatQ.prodList (P₁.compReps.map (fun r => charSum G (P₁.isCompOrientableB r) (P₁.compGamma r))) =
      RatQ.prodList (P₂.compReps.map (fun r => charSum G (P₂.isCompOrientableB r) (P₂.compGamma r))) :=
    RatQ_prodList_perm (hinv1.charSum_perm hinv2 hM_eq G)
  have hglrv_prod : RatQ.prodList (P₂.compReps.map (fun r =>
      RatQ.zpowNatBase G.order G.order_pos ((P₂.compEdges r).length - (P₂.compBlocks r).length) *
        charSum G (P₂.isCompOrientableB r) (P₂.compGamma r))) =
      RatQ.zpowNatBase G.order G.order_pos ((P₂.M.edges.length : Int) - (P₂.blockIds.length : Int)) *
        RatQ.prodList (P₂.compReps.map (fun r => charSum G (P₂.isCompOrientableB r) (P₂.compGamma r))) := by
    rw [RatQ_prodList_map_mul, RatQ_prodList_map_zpow, sumInt_sub,
        sum_compEdges_length hinv2.valid, sum_compBlocks_length hinv2.valid]
  rw [hglrv_prod, ← hchar_perm, ← hpow_exp, ← RatQ_zpowNatBase_sub]
  rw [← RatQ_negOnePow_mod2 _ _ hmod]
  dsimp only [P₁, S_del]
  simp only [RatQ_negOnePow_add, RatQ.mul_assoc, RatQ.mul_left_comm]

theorem glrv_agreement_p {M : Premap} (h : M.Valid) (G : GroupSpec) :
    p_Gamma (OriPackaged.ofPremap M) G = p_GLRV M G := by
  have h1 := p_Gamma_eq_q_Gamma_dual (OriPackaged.Valid.ofPremap h) G
  have hdual : (OriPackaged.ofPremap M).dual = OriPackaged.ofPremap M.dual := by
    unfold OriPackaged.dual OriPackaged.ofPremap
    rw [Premap.dual_dual]
  rw [h1, hdual]
  exact glrv_agreement_q h.dual G

end FlowsTensions

-- ============================================================================
-- Section 8: Thompson Euler-Genus Obstruction & Axiom Audit
-- ============================================================================

section Obstruction

open Premap

theorem iterFn_period4 (f : Nat → Nat) (xs : List Nat)
    (h4 : ∀ x ∈ xs, iterFn f 4 x = x) :
    ∀ k x, x ∈ xs → iterFn f k x = iterFn f (k % 4) x := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hx
    by_cases hk : k < 4
    · rw [Nat.mod_eq_of_lt hk]
    · have hkm : k = (k - 4) + 4 := by omega
      rw [hkm, iterFn_add, h4 x hx, ih (k - 4) (by omega) x hx]
      congr 1; omega

def torusTau : Nat → Nat
  | 0 => 4 | 4 => 3 | 3 => 7 | 7 => 0
  | 2 => 5 | 5 => 1 | 1 => 6 | 6 => 2
  | x => x

def torusTauInv : Nat → Nat
  | 4 => 0 | 3 => 4 | 7 => 3 | 0 => 7
  | 5 => 2 | 1 => 5 | 6 => 1 | 2 => 6
  | x => x

def kleinTau : Nat → Nat
  | 0 => 4 | 4 => 3 | 3 => 5 | 5 => 0
  | 2 => 7 | 7 => 1 | 1 => 6 | 6 => 2
  | x => x

def kleinTauInv : Nat → Nat
  | 4 => 0 | 3 => 4 | 5 => 3 | 0 => 5
  | 7 => 2 | 1 => 7 | 6 => 1 | 2 => 6
  | x => x

def torusBouquet : Premap :=
  { edges := [0, 1]
    oriDual := false
    tau := torusTau
    tauInv := torusTauInv
    emptyV := 0 }

def kleinBouquet : Premap :=
  { edges := [0, 1]
    oriDual := false
    tau := kleinTau
    tauInv := kleinTauInv
    emptyV := 0 }

theorem torusBouquet_valid : torusBouquet.Valid := by
  have hcr : torusBouquet.crosses = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have hnd : torusBouquet.edges.Nodup := by decide
  have hp : PermOn torusBouquet.crosses torusBouquet.tau torusBouquet.tauInv := by
    refine ⟨activeCrosses_nodup _ hnd, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hcr] at hx ⊢
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro x hx; rw [hcr] at hx ⊢
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro x hx; rw [hcr] at hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro x hx; rw [hcr] at hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨hnd, hp, ?_, ?_⟩
  · intro x hx; rw [hcr] at hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro x hx ⟨k, hk⟩
    have h4 : ∀ y ∈ torusBouquet.crosses, iterFn torusBouquet.tau 4 y = y := by
      intro y hy; rw [hcr] at hy
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [iterFn_period4 torusBouquet.tau torusBouquet.crosses h4 k x hx] at hk
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rw [hcr] at hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hmod with hm | hm | hm | hm <;> rw [hm] at hk <;> cases hk

theorem kleinBouquet_valid : kleinBouquet.Valid := by
  have hcr : kleinBouquet.crosses = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have hnd : kleinBouquet.edges.Nodup := by decide
  have hp : PermOn kleinBouquet.crosses kleinBouquet.tau kleinBouquet.tauInv := by
    refine ⟨activeCrosses_nodup _ hnd, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hcr] at hx ⊢
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro x hx; rw [hcr] at hx ⊢
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro x hx; rw [hcr] at hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro x hx; rw [hcr] at hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨hnd, hp, ?_, ?_⟩
  · intro x hx; rw [hcr] at hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro x hx ⟨k, hk⟩
    have h4 : ∀ y ∈ kleinBouquet.crosses, iterFn kleinBouquet.tau 4 y = y := by
      intro y hy; rw [hcr] at hy
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [iterFn_period4 kleinBouquet.tau kleinBouquet.crosses h4 k x hx] at hk
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rw [hcr] at hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hmod with hm | hm | hm | hm <;> rw [hm] at hk <;> cases hk

def Z3 : GroupSpec :=
  { order := 3
    order_pos := by omega
    irreps := [⟨1, Nat.one_pos, 1⟩, ⟨1, Nat.one_pos, 0⟩, ⟨1, Nat.one_pos, 0⟩] }

theorem RatQ_ofInt_inj {a b : Int} (h : RatQ.ofInt a = RatQ.ofInt b) : a = b := by
  have heq : RatEquiv ⟨a, 1, Nat.one_pos⟩ ⟨b, 1, Nat.one_pos⟩ := Quotient.exact h
  unfold RatEquiv at heq
  simpa using heq

theorem thompson_obstruction :
    let PA' := (OriPackaged.ofPremap torusBouquet).contract 0
    let PB' := (OriPackaged.ofPremap kleinBouquet).contract 0
    PA'.Valid ∧ PB'.Valid ∧
    PA'.edges = PB'.edges ∧
    PA'.vPack.blockIds = PB'.vPack.blockIds ∧
    PA'.vPack.isoBlocks = PB'.vPack.isoBlocks ∧
    (∀ b ∈ PA'.vPack.blockIds, PA'.vPack.blockW b = 1 ∧ PA'.vPack.blockNo b = false) ∧
    (∀ b ∈ PB'.vPack.blockIds, PB'.vPack.blockW b = 1 ∧ PB'.vPack.blockNo b = false) ∧
    (∀ r ∈ PA'.vPack.compReps, PA'.vPack.compGamma r = 2) ∧
    (∀ r ∈ PB'.vPack.compReps, PB'.vPack.compGamma r = 2) ∧
    PA'.fPack.blockIds = PB'.fPack.blockIds ∧
    PA'.fPack.isoBlocks = PB'.fPack.isoBlocks ∧
    (∀ b ∈ PA'.fPack.blockIds, PA'.fPack.blockW b = 0 ∧ PA'.fPack.blockNo b = false) ∧
    (∀ b ∈ PB'.fPack.blockIds, PB'.fPack.blockW b = 0 ∧ PB'.fPack.blockNo b = false) ∧
    (∀ r ∈ PA'.fPack.compReps, PA'.fPack.compGamma r = 0) ∧
    (∀ r ∈ PB'.fPack.compReps, PB'.fPack.compGamma r = 0) ∧
    PA'.vPack.M.vCount = 2 ∧ PB'.vPack.M.vCount = 2 ∧
    PA'.vPack.M.bCount = 1 ∧ PB'.vPack.M.bCount = 1 ∧
    (∀ r ∈ PA'.vPack.compReps, PA'.vPack.isCompOrientableB r = true) ∧
    (∀ r ∈ PB'.vPack.compReps, PB'.vPack.isCompOrientableB r = false) ∧
    q_Gamma PA' Z3 = RatQ.ofInt 2 ∧
    q_Gamma PB' Z3 = RatQ.ofInt 0 ∧
    q_Gamma PA' Z3 ≠ q_Gamma PB' Z3 := by
  intro PA' PB'
  have hPA : (OriPackaged.ofPremap torusBouquet).Valid := OriPackaged.Valid.ofPremap torusBouquet_valid
  have hPB : (OriPackaged.ofPremap kleinBouquet).Valid := OriPackaged.Valid.ofPremap kleinBouquet_valid
  have hPA' : PA'.Valid := hPA.contract (by decide : 0 ∈ (OriPackaged.ofPremap torusBouquet).edges)
  have hPB' : PB'.Valid := hPB.contract (by decide : 0 ∈ (OriPackaged.ofPremap kleinBouquet).edges)
  have h_z1_2 : RatQ.zpowNatBase 1 Nat.one_pos 2 = 1 := by
    unfold RatQ.zpowNatBase
    rw [if_pos (by omega)]
    exact RatQ_npow_one _
  have h_z1_0 : RatQ.zpowNatBase 1 Nat.one_pos 0 = 1 := RatQ.zpowNatBase_zero 1 Nat.one_pos
  have h_cs_t0 : charSum Z3 true 0 = RatQ.ofNat 3 := by
    unfold charSum Z3 fsFactor
    simp only [List.map_cons, List.map_nil, RatQ.sumList, ↓reduceIte]
    rw [show (2 - 0 : Int) = 2 from rfl, h_z1_2]
    change 1 * 1 + (1 * 1 + (1 * 1 + 0)) = RatQ.ofNat 3
    rw [RatQ.one_mul, RatQ.add_zero]
    rw [show (1 : RatQ) = RatQ.ofNat 1 from rfl, ← RatQ.ofNat_add, ← RatQ.ofNat_add]
  have h_cs_t2 : charSum Z3 true 2 = RatQ.ofNat 3 := by
    unfold charSum Z3 fsFactor
    simp only [List.map_cons, List.map_nil, RatQ.sumList, ↓reduceIte]
    rw [show (2 - 2 : Int) = 0 from rfl, h_z1_0]
    change 1 * 1 + (1 * 1 + (1 * 1 + 0)) = RatQ.ofNat 3
    rw [RatQ.one_mul, RatQ.add_zero]
    rw [show (1 : RatQ) = RatQ.ofNat 1 from rfl, ← RatQ.ofNat_add, ← RatQ.ofNat_add]
  have h_cs_f2 : charSum Z3 false 2 = 1 := by
    have hfs1 : fsFactor false 1 2 = 1 := by simp [fsFactor]
    have hfs0 : fsFactor false 0 2 = 0 := by simp [fsFactor]
    unfold charSum Z3
    simp only [List.map_cons, List.map_nil, RatQ.sumList]
    rw [show (2 - 2 : Int) = 0 from rfl, h_z1_0, hfs1, hfs0]
    change RatQ.mul 1 1 + (RatQ.mul 0 1 + (RatQ.mul 0 1 + 0)) = 1
    change (1 : RatQ) * 1 + ((0 : RatQ) * 1 + ((0 : RatQ) * 1 + 0)) = 1
    rw [RatQ.one_mul, RatQ.zero_mul, RatQ.add_zero, RatQ.add_zero, RatQ.add_zero]
  have h_inv_mul : RatQ.invNat Z3.order Z3.order_pos * RatQ.ofNat 3 = 1 := by
    change RatQ.invNat Z3.order Z3.order_pos * RatQ.ofNat Z3.order = 1
    exact (RatQ.mul_comm _ _).trans (RatQ.mul_invNat_cancel Z3.order Z3.order_pos)
  have hqA : q_Gamma PA' Z3 = RatQ.ofInt 2 := by
    have hdc := q_Gamma_dc hPA' (by decide : 1 ∈ PA'.edges) Z3
    have hmu : PA'.mu 1 = 1 := by decide
    have hc1 := q_Gamma_edgeless (hPA'.contract (by decide : 1 ∈ PA'.edges)) (by decide) Z3
    have hd1 := q_Gamma_edgeless (hPA'.delete (by decide : 1 ∈ PA'.edges)) (by decide) Z3
    have hl : (PA'.contract 1).vPack.blockIds = [0] := by decide
    have hr : (PA'.delete 1).vPack.blockIds = [0] := by decide
    have hc_ori : (!(PA'.contract 1).vPack.blockNo 0) = true := by decide
    have hc_gam : 1 + ((PA'.contract 1).vPack.blockW 0 : Int) -
        (OriPackagedV.countVal 0 (PA'.contract 1).vPack.isoBlocks : Int) = 2 := by decide
    have hd_ori : (!(PA'.delete 1).vPack.blockNo 0) = true := by decide
    have hd_gam : 1 + ((PA'.delete 1).vPack.blockW 0 : Int) -
        (OriPackagedV.countVal 0 (PA'.delete 1).vPack.isoBlocks : Int) = 0 := by decide
    rw [hl, List.map_singleton, hc_ori, hc_gam, h_cs_t2, h_inv_mul] at hc1
    have hc1' : q_Gamma (PA'.contract 1) Z3 = 1 := by simpa [RatQ.prodList, RatQ.mul_one] using hc1
    rw [hr, List.map_singleton, hd_ori, hd_gam, h_cs_t0, h_inv_mul] at hd1
    have hd1' : q_Gamma (PA'.delete 1) Z3 = 1 := by simpa [RatQ.prodList, RatQ.mul_one] using hd1
    rw [hmu, (by rfl : (2 - 1 : Nat) = 1), RatQ.npow_succ, RatQ.npow_zero, RatQ.mul_one, hc1', hd1'] at hdc
    rw [hdc, RatQ.mul_one]
    change RatQ.ofNat 3 - 1 = RatQ.ofInt 2
    rw [RatQ.sub_eq_add_neg]
    apply Quotient.sound; show RatEquiv _ _; unfold RatEquiv RatQ.addPair RatQ.negPair; simp
  have hqB : q_Gamma PB' Z3 = RatQ.ofInt 0 := by
    have hdc := q_Gamma_dc hPB' (by decide : 1 ∈ PB'.edges) Z3
    have hmu : PB'.mu 1 = 1 := by decide
    have hc1 := q_Gamma_edgeless (hPB'.contract (by decide : 1 ∈ PB'.edges)) (by decide) Z3
    have hd1 := q_Gamma_edgeless (hPB'.delete (by decide : 1 ∈ PB'.edges)) (by decide) Z3
    have hl : (PB'.contract 1).vPack.blockIds = [0] := by decide
    have hr : (PB'.delete 1).vPack.blockIds = [0] := by decide
    have hc_ori : (!(PB'.contract 1).vPack.blockNo 0) = false := by decide
    have hc_gam : 1 + ((PB'.contract 1).vPack.blockW 0 : Int) -
        (OriPackagedV.countVal 0 (PB'.contract 1).vPack.isoBlocks : Int) = 2 := by decide
    have hd_ori : (!(PB'.delete 1).vPack.blockNo 0) = true := by decide
    have hd_gam : 1 + ((PB'.delete 1).vPack.blockW 0 : Int) -
        (OriPackagedV.countVal 0 (PB'.delete 1).vPack.isoBlocks : Int) = 0 := by decide
    rw [hl, List.map_singleton, hc_ori, hc_gam, h_cs_f2, RatQ.mul_one] at hc1
    have hc1' : q_Gamma (PB'.contract 1) Z3 = RatQ.invNat Z3.order Z3.order_pos := by
      simpa [RatQ.prodList, RatQ.mul_one] using hc1
    rw [hr, List.map_singleton, hd_ori, hd_gam, h_cs_t0, h_inv_mul] at hd1
    have hd1' : q_Gamma (PB'.delete 1) Z3 = 1 := by simpa [RatQ.prodList, RatQ.mul_one] using hd1
    rw [hmu, (by rfl : (2 - 1 : Nat) = 1), RatQ.npow_succ, RatQ.npow_zero, RatQ.mul_one, hc1', hd1'] at hdc
    change q_Gamma PB' Z3 = RatQ.ofNat Z3.order * RatQ.invNat Z3.order Z3.order_pos - 1 at hdc
    rw [hdc, RatQ.mul_invNat_cancel]
    exact RatQ.add_neg_cancel 1
  have hneq : q_Gamma PA' Z3 ≠ q_Gamma PB' Z3 := by
    rw [hqA, hqB]
    intro heq
    have hinj := RatQ_ofInt_inj heq
    omega
  refine ⟨hPA', hPB', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hqA, hqB, hneq⟩
  · decide
  · decide
  · decide
  · intro b hb; rw [(by decide : PA'.vPack.blockIds = [0])] at hb; simp at hb; subst hb; exact ⟨by decide, by decide⟩
  · intro b hb; rw [(by decide : PB'.vPack.blockIds = [0])] at hb; simp at hb; subst hb; exact ⟨by decide, by decide⟩
  · intro r hr; rw [(by decide : PA'.vPack.compReps = [0])] at hr; simp at hr; subst hr; decide
  · intro r hr; rw [(by decide : PB'.vPack.compReps = [0])] at hr; simp at hr; subst hr; decide
  · decide
  · decide
  · intro b hb; rw [(by decide : PA'.fPack.blockIds = [0])] at hb; simp at hb; subst hb; exact ⟨by decide, by decide⟩
  · intro b hb; rw [(by decide : PB'.fPack.blockIds = [0])] at hb; simp at hb; subst hb; exact ⟨by decide, by decide⟩
  · intro r hr; rw [(by decide : PA'.fPack.compReps = [0])] at hr; simp at hr; subst hr; decide
  · intro r hr; rw [(by decide : PB'.fPack.compReps = [0])] at hr; simp at hr; subst hr; decide
  · decide
  · decide
  · decide
  · decide
  · intro r hr; rw [(by decide : PA'.vPack.compReps = [0])] at hr; simp at hr; subst hr; decide
  · intro r hr; rw [(by decide : PB'.vPack.compReps = [0])] at hr; simp at hr; subst hr; decide

end Obstruction

#print axioms T_pm_edgeless
#print axioms T_pm_duality
#print axioms T_pm_dc
#print axioms q_Gamma_dc
#print axioms q_Gamma_edgeless
#print axioms p_Gamma_dc
#print axioms p_Gamma_edgeless
#print axioms p_Gamma_eq_q_Gamma_dual
#print axioms glrv_agreement_q
#print axioms glrv_agreement_p
#print axioms thompson_obstruction



