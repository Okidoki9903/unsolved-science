/-
  Complete Formal Resolution of Conjecture 4 of Ladas, Lugo, and Palladino (2012)
  ===============================================================================
  Source:
    G. Ladas, G. Lugo, and F. J. Palladino,
    "Open problems and conjectures on rational systems in three dimensions",
    Sarajevo Journal of Mathematics, Vol. 8 (21), No. 2 (2012), pp. 311-321,
    DOI: 10.5644/SJM.08.2.11.

  Conjecture 4 (p. 314):
    Assume C > 0 and that an equilibrium point zbar of the difference equation
      z_{n+1} = (alpha + beta * z_n + gamma * z_{n-1}) / (A + B * z_n + C * z_{n-1}),
    n = 0, 1, ..., is locally asymptotically stable. Show that zbar is a global
    attractor of all positive solutions of equation (8).

  Standalone pure Lean 4 (v4.36.0), Init-only (zero external imports),
  zero custom axioms, pure kernel reduction only.
-/

namespace Conjecture4

/-! ## Section 1: Archimedean Ordered Field with Square Roots (`RealField`) -/

class RealField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  ofNat_arch : ∀ x : R, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)
  exists_sqrt : ∀ x : R, le zero x → ∃ s : R, le zero s ∧ mul s s = x
  exists_lub : ∀ P : R → Prop, (∃ x, P x) → (∃ M, ∀ x, P x → le x M) →
    ∃ s, (∀ x, P x → le x s) ∧ (∀ M, (∀ x, P x → le x M) → le s M)

section BasicField

attribute [local instance] Classical.propDecidable

variable {R : Type} [F : RealField R]

instance : Zero R := ⟨F.zero⟩
instance : One R := ⟨F.one⟩
instance : Add R := ⟨F.add⟩
instance : Neg R := ⟨F.neg⟩
instance : Sub R := ⟨fun a b => F.add a (F.neg b)⟩
instance : Mul R := ⟨F.mul⟩
instance : Div R := ⟨fun a b => F.mul a (F.inv b)⟩
instance : LE R := ⟨F.le⟩
instance : LT R := ⟨F.lt⟩

def ofNatR (n : Nat) : R := Nat.rec (0 : R) (fun _ acc => acc + 1) n
def ofIntR : Int → R
  | Int.ofNat n => ofNatR n
  | Int.negSucc n => -(ofNatR (n + 1))

def powR (x : R) : Nat → R
  | 0 => 1
  | n + 1 => powR x n * x

noncomputable def absR (x : R) : R := if 0 ≤ x then x else -x
noncomputable def maxR (x y : R) : R := if x ≤ y then y else x
noncomputable def minR (x y : R) : R := if x ≤ y then x else y

theorem add_assoc' (a b c : R) : (a + b) + c = a + (b + c) := F.add_assoc a b c
theorem add_comm' (a b : R) : a + b = b + a := F.add_comm a b
theorem zero_add' (a : R) : 0 + a = a := F.zero_add a
theorem add_zero' (a : R) : a + 0 = a := by rw [add_comm', zero_add']
theorem add_left_neg' (a : R) : -a + a = 0 := F.add_left_neg a
theorem add_right_neg' (a : R) : a + -a = 0 := by rw [add_comm', add_left_neg']
theorem sub_def' (a b : R) : a - b = a + -b := rfl
theorem sub_self' (a : R) : a - a = 0 := add_right_neg' a

theorem neg_zero' : -(0 : R) = 0 := by
  have h := add_left_neg' (0 : R)
  rw [add_zero'] at h
  exact h

theorem sub_zero' (a : R) : a - 0 = a := by
  rw [sub_def', neg_zero', add_zero']

theorem neg_neg' (a : R) : -(-a) = a := by
  have h : -(-a) + (-a) = 0 := add_left_neg' (-a)
  have h2 : (-(-a) + (-a)) + a = 0 + a := congrArg (· + a) h
  rw [add_assoc', add_left_neg', add_zero', zero_add'] at h2
  exact h2

theorem neg_add' (a b : R) : -(a + b) = -a + -b := by
  have h : -(a + b) + (a + b) = (-a + -b) + (a + b) := by
    rw [add_left_neg']
    have h1 : (-a + -b) + (a + b) = (-a + a) + (-b + b) := by
      rw [add_assoc', ← add_assoc' (-b) a b, add_comm' (-b) a, add_assoc' a (-b) b,
          ← add_assoc' (-a) a (-b + b)]
    rw [h1, add_left_neg', add_left_neg', zero_add']
  have h2 := congrArg (· + -(a + b)) h
  rw [add_assoc', add_right_neg', add_zero', add_assoc', add_right_neg', add_zero'] at h2
  exact h2

theorem mul_assoc' (a b c : R) : (a * b) * c = a * (b * c) := F.mul_assoc a b c
theorem mul_comm' (a b : R) : a * b = b * a := F.mul_comm a b
theorem one_mul' (a : R) : 1 * a = a := F.one_mul a
theorem mul_one' (a : R) : a * 1 = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : R) : a * (b + c) = a * b + a * c := F.left_distrib a b c
theorem right_distrib' (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem mul_zero' (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by
    rw [← left_distrib', zero_add']
  have h2 := congrArg (· + -(a * 0)) h
  rw [add_assoc', add_right_neg', add_zero'] at h2
  exact h2

theorem zero_mul' (a : R) : 0 * a = 0 := by rw [mul_comm', mul_zero']

theorem mul_neg' (a b : R) : a * (-b) = -(a * b) := by
  have h : a * (-b) + a * b = 0 := by
    rw [← left_distrib', add_left_neg', mul_zero']
  have h2 := congrArg (· + -(a * b)) h
  rw [add_assoc', add_right_neg', add_zero', zero_add'] at h2
  exact h2

theorem neg_mul' (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm', mul_neg', mul_comm']

theorem neg_one_mul' (a : R) : (-1 : R) * a = -a := by
  rw [neg_mul', one_mul']

theorem mul_sub' (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_def', left_distrib', mul_neg', sub_def']

theorem sub_mul' (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_def', right_distrib', neg_mul', sub_def']

theorem mul_inv_cancel' {a : R} (h : a ≠ 0) : a * F.inv a = 1 := F.mul_inv_cancel a h
theorem inv_mul_cancel' {a : R} (h : a ≠ 0) : F.inv a * a = 1 := by
  rw [mul_comm', mul_inv_cancel' h]

theorem div_mul_cancel' {a b : R} (h : b ≠ 0) : (a / b) * b = a := by
  change (a * F.inv b) * b = a
  rw [mul_assoc', inv_mul_cancel' h, mul_one']

theorem mul_div_cancel' {a b : R} (h : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm', div_mul_cancel' h]

theorem div_self' {a : R} (h : a ≠ 0) : a / a = 1 := mul_inv_cancel' h

theorem ofNatR_zero : ofNatR (R := R) 0 = 0 := rfl
theorem ofNatR_succ (n : Nat) : ofNatR (R := R) (n + 1) = ofNatR n + 1 := rfl
theorem ofNatR_add (m n : Nat) : ofNatR (R := R) (m + n) = ofNatR m + ofNatR n := by
  induction n with
  | zero => rw [Nat.add_zero, ofNatR_zero, add_zero']
  | succ k ih => rw [Nat.add_succ, ofNatR_succ, ih, ofNatR_succ, add_assoc']

theorem ofNatR_mul (m n : Nat) : ofNatR (R := R) (m * n) = ofNatR m * ofNatR n := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNatR_zero, mul_zero']
  | succ k ih => rw [Nat.mul_succ, ofNatR_add, ih, ofNatR_succ, left_distrib', mul_one']

theorem ofIntR_ofNat (n : Nat) : ofIntR (R := R) (Int.ofNat n) = ofNatR n := rfl
theorem ofIntR_zero : ofIntR (R := R) 0 = 0 := rfl
theorem ofIntR_one : ofIntR (R := R) 1 = 1 := by
  change (0 : R) + 1 = 1
  exact zero_add' 1

theorem ofIntR_neg (a : Int) : ofIntR (R := R) (-a) = -(ofIntR a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero'.symm
    | succ k => rfl
  | negSucc n =>
    change ofNatR (n + 1) = -(-(ofNatR (n + 1)))
    exact (neg_neg' _).symm

theorem ofNatR_sub_add (m n : Nat) (h : n ≤ m) :
    ofNatR (R := R) (m - n) + ofNatR n = ofNatR m := by
  rw [← ofNatR_add, Nat.sub_add_cancel h]

theorem ofIntR_subNatNat (m n : Nat) :
    ofIntR (R := R) (Int.subNatNat m n) = ofNatR m + -(ofNatR n) := by
  unfold Int.subNatNat
  by_cases h : n - m = 0
  · rw [h]
    have hle : n ≤ m := Nat.le_of_sub_eq_zero h
    show ofNatR (m - n) = ofNatR m + -(ofNatR n)
    have hs := ofNatR_sub_add (R := R) m n hle
    have hs2 := congrArg (· + -(ofNatR n)) hs
    rw [add_assoc', add_right_neg', add_zero'] at hs2
    exact hs2
  · cases hd : n - m with
    | zero => exact absurd hd h
    | succ k =>
      show -(ofNatR (k + 1)) = ofNatR m + -(ofNatR n)
      have hle : m ≤ n := Nat.le_of_lt (Nat.lt_of_sub_ne_zero h)
      have hsum : (k + 1) + m = n := by rw [← hd, Nat.sub_add_cancel hle]
      have h1 : ofNatR (R := R) (k + 1) + ofNatR m = ofNatR n := by
        rw [← ofNatR_add, hsum]
      have h2 := congrArg (fun t => -(ofNatR (k + 1)) + t + -(ofNatR n)) h1
      change -(ofNatR (k + 1)) + (ofNatR (k + 1) + ofNatR m) + -(ofNatR n) =
             -(ofNatR (k + 1)) + ofNatR n + -(ofNatR n) at h2
      rw [← add_assoc', add_left_neg', zero_add'] at h2
      have h3 : -(ofNatR (R := R) (k + 1)) + ofNatR n + -(ofNatR n) = -(ofNatR (k + 1)) := by
        rw [add_assoc', add_right_neg', add_zero']
      rw [h3] at h2
      exact h2.symm

theorem ofIntR_add (a b : Int) : ofIntR (R := R) (a + b) = ofIntR a + ofIntR b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_add m n
    | negSucc n => exact ofIntR_subNatNat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, add_comm']
      exact ofIntR_subNatNat n (m + 1)
    | negSucc n =>
      show -(ofNatR (m + n + 2)) = -(ofNatR (m + 1)) + -(ofNatR (n + 1))
      rw [← neg_add', ← ofNatR_add]
      have h : (m + 1) + (n + 1) = m + n + 2 := by omega
      rw [h]

theorem ofIntR_mul (a b : Int) : ofIntR (R := R) (a * b) = ofIntR a * ofIntR b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_mul m n
    | negSucc n =>
      show ofIntR (Int.negOfNat (m * (n + 1))) = ofNatR m * -(ofNatR (n + 1))
      rw [mul_neg', ← ofNatR_mul]
      cases hmn : m * (n + 1) with
      | zero => exact neg_zero'.symm
      | succ k => rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      show ofIntR (Int.negOfNat ((m + 1) * n)) = -(ofNatR (m + 1)) * ofNatR n
      rw [neg_mul', ← ofNatR_mul]
      cases hmn : (m + 1) * n with
      | zero => exact neg_zero'.symm
      | succ k => rfl
    | negSucc n =>
      show ofNatR ((m + 1) * (n + 1)) = -(ofNatR (m + 1)) * -(ofNatR (n + 1))
      rw [neg_mul', mul_neg', neg_neg', ofNatR_mul]

theorem powR_add (x : R) (m n : Nat) : powR x (m + n) = powR x m * powR x n := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (mul_one' _).symm
  | succ k ih => rw [Nat.add_succ, powR, ih, powR, mul_assoc']

-- Order lemmas
theorem le_refl' (a : R) : a ≤ a := F.le_refl a
theorem le_trans' {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := F.le_trans a b c h1 h2
theorem le_antisymm' {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := F.le_antisymm a b h1 h2
theorem le_of_lt' {a b : R} (h : a < b) : a ≤ b := (F.lt_iff_le_not_le a b).mp h |>.1
theorem not_le_of_lt' {a b : R} (h : a < b) : ¬ b ≤ a := (F.lt_iff_le_not_le a b).mp h |>.2
theorem lt_of_le_of_ne' {a b : R} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  (F.lt_iff_le_not_le a b).mpr ⟨h1, fun hba => h2 (le_antisymm' h1 hba)⟩
theorem ne_of_lt' {a b : R} (h : a < b) : a ≠ b := fun heq => not_le_of_lt' h (heq ▸ le_refl' a)
theorem ne_of_gt' {a b : R} (h : a < b) : b ≠ a := (ne_of_lt' h).symm
theorem lt_irrefl' (a : R) : ¬ a < a := fun h => not_le_of_lt' h (le_refl' a)
theorem lt_trans' {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  (F.lt_iff_le_not_le a c).mpr ⟨le_trans' (le_of_lt' h1) (le_of_lt' h2),
    fun hca => not_le_of_lt' h1 (le_trans' (le_of_lt' h2) hca)⟩
theorem lt_of_lt_of_le' {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  (F.lt_iff_le_not_le a c).mpr ⟨le_trans' (le_of_lt' h1) h2,
    fun hca => not_le_of_lt' h1 (le_trans' h2 hca)⟩
theorem lt_of_le_of_lt' {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  (F.lt_iff_le_not_le a c).mpr ⟨le_trans' h1 (le_of_lt' h2),
    fun hca => not_le_of_lt' h2 (le_trans' hca h1)⟩

theorem add_le_add_left' {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := F.add_le_add_left a b c h
theorem add_le_add_right' {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]; exact add_le_add_left' h c
theorem add_le_add' {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans' (add_le_add_right' h1 c) (add_le_add_left' h2 b)

theorem neg_le_neg' {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left' h (-a + -b)
  have hl : (-a + -b) + a = -b := by
    rw [add_comm' (-a) (-b), add_assoc', add_left_neg', add_zero']
  have hr : (-a + -b) + b = -a := by
    rw [add_assoc', add_left_neg', add_zero']
  rw [hl, hr] at h1
  exact h1

theorem sub_nonneg_of_le' {a b : R} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := add_le_add_right' h (-b)
  rw [add_right_neg'] at h1
  exact h1

theorem le_of_sub_nonneg' {a b : R} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right' h b
  rw [zero_add', sub_def', add_assoc', add_left_neg', add_zero'] at h1
  exact h1

theorem sq_nonneg' (a : R) : 0 ≤ a * a := by
  cases F.le_total 0 a with
  | inl h => exact F.mul_nonneg a a h h
  | inr h =>
    have hn : 0 ≤ -a := by
      have h1 := neg_le_neg' h
      rw [neg_zero'] at h1
      exact h1
    have h2 : 0 ≤ (-a) * (-a) := F.mul_nonneg (-a) (-a) hn hn
    rw [neg_mul', mul_neg', neg_neg'] at h2
    exact h2

theorem zero_lt_one' : (0 : R) < 1 := by
  have h01 : (0 : R) ≤ 1 := by
    have h := sq_nonneg' (1 : R)
    rw [one_mul'] at h
    exact h
  exact lt_of_le_of_ne' h01 F.zero_ne_one

theorem ofNatR_nonneg (n : Nat) : (0 : R) ≤ ofNatR n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih =>
    rw [ofNatR_succ]
    have h := add_le_add' ih (le_of_lt' zero_lt_one')
    rw [zero_add'] at h
    exact h

theorem ofIntR_nonneg {c : Int} (hc : 0 ≤ c) : (0 : R) ≤ ofIntR c := by
  cases c with
  | ofNat n => exact ofNatR_nonneg n
  | negSucc n => omega

theorem powR_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ powR x n := by
  induction n with
  | zero => exact le_of_lt' zero_lt_one'
  | succ k ih => exact F.mul_nonneg _ _ ih hx

end BasicField

/-! ## Section 2: Sound Multivariate Polynomial Reflection Engine (`SPoly`) -/

section PolyEngine

structure Mon where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat
  deriving BEq, DecidableEq

def Mon.add (a b : Mon) : Mon :=
  ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3, a.e4 + b.e4⟩

def Mon.beq (a b : Mon) : Bool :=
  Nat.beq a.e0 b.e0 && Nat.beq a.e1 b.e1 && Nat.beq a.e2 b.e2 &&
  Nat.beq a.e3 b.e3 && Nat.beq a.e4 b.e4

def intIsZero : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

def intIsNonneg : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

-- Each term is (bit-packed sort key, exact exponent tuple, coefficient).
-- The sort key gives O(1) Nat.blt comparison; Mon.beq guarantees zero-carry soundness.
abbrev SPoly := List (Nat × Mon × Int)

def sAddGo (ka : Nat) (ma : Mon) (ca : Int) (as : SPoly) (recAdd : SPoly → SPoly) : SPoly → SPoly
  | [] => (ka, ma, ca) :: as
  | (kb, mb, cb) :: bs =>
    if Nat.blt ka kb then (ka, ma, ca) :: recAdd ((kb, mb, cb) :: bs)
    else if Nat.blt kb ka then (kb, mb, cb) :: sAddGo ka ma ca as recAdd bs
    else if Mon.beq ma mb then
      let c := Int.add ca cb
      if intIsZero c then recAdd bs else (ka, ma, c) :: recAdd bs
    else (ka, ma, ca) :: (kb, mb, cb) :: recAdd bs

def sAdd : SPoly → SPoly → SPoly
  | [], bs => bs
  | (ka, ma, ca) :: as, bs => sAddGo ka ma ca as (sAdd as) bs

def sNeg (p : SPoly) : SPoly := p.map fun (k, m, c) => (k, m, Int.neg c)
def sSub (a b : SPoly) : SPoly := sAdd a (sNeg b)

def sScale (k : Nat) (m : Mon) (c : Int) (p : SPoly) : SPoly :=
  if intIsZero c then []
  else p.map fun (kp, mp, cp) => (Nat.add k kp, Mon.add m mp, Int.mul c cp)

def sMergePairs : List SPoly → List SPoly
  | [] => []
  | [p] => [p]
  | p1 :: p2 :: rest => sAdd p1 p2 :: sMergePairs rest

def sSumListAux : Nat → List SPoly → SPoly
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | fuel + 1, ps => sSumListAux fuel (sMergePairs ps)

def sMul (a b : SPoly) : SPoly :=
  let rows := a.map fun (k, m, c) => sScale k m c b
  sSumListAux (rows.length + 1) rows

def sAllNonneg (p : SPoly) : Bool := p.all fun (_, _, c) => intIsNonneg c

section Soundness

variable {R : Type} [F : RealField R]

def evalMon (m : Mon) (x0 x1 x2 x3 x4 : R) : R :=
  (((powR x0 m.e0 * powR x1 m.e1) * powR x2 m.e2) * powR x3 m.e3) * powR x4 m.e4

def evalP (p : SPoly) (x0 x1 x2 x3 x4 : R) : R :=
  match p with
  | [] => 0
  | (_, m, c) :: rest => ofIntR c * evalMon m x0 x1 x2 x3 x4 + evalP rest x0 x1 x2 x3 x4

def evalPList (ps : List SPoly) (x0 x1 x2 x3 x4 : R) : R :=
  match ps with
  | [] => 0
  | p :: rest => evalP p x0 x1 x2 x3 x4 + evalPList rest x0 x1 x2 x3 x4

theorem mon_eq_of_beq {a b : Mon} (h : Mon.beq a b = true) : a = b := by
  cases a with | mk a0 a1 a2 a3 a4 =>
  cases b with | mk b0 b1 b2 b3 b4 =>
  unfold Mon.beq at h
  simp only [Bool.and_eq_true] at h
  have h0 : a0 = b0 := Nat.eq_of_beq_eq_true h.1.1.1.1
  have h1 : a1 = b1 := Nat.eq_of_beq_eq_true h.1.1.1.2
  have h2 : a2 = b2 := Nat.eq_of_beq_eq_true h.1.1.2
  have h3 : a3 = b3 := Nat.eq_of_beq_eq_true h.1.2
  have h4 : a4 = b4 := Nat.eq_of_beq_eq_true h.2
  subst h0; subst h1; subst h2; subst h3; subst h4
  rfl

theorem int_eq_zero_of_isZero {c : Int} (h : intIsZero c = true) : c = 0 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => exact Bool.noConfusion h
  | negSucc n => exact Bool.noConfusion h

theorem int_nonneg_of_isNonneg {c : Int} (h : intIsNonneg c = true) : 0 ≤ c := by
  cases c with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => exact Bool.noConfusion h

theorem swap4' (p1 q1 p2 q2 : R) : (p1 * q1) * (p2 * q2) = (p1 * p2) * (q1 * q2) := by
  rw [mul_assoc', ← mul_assoc' q1 p2 q2, mul_comm' q1 p2, mul_assoc' p2 q1 q2, ← mul_assoc']

theorem evalMon_add (a b : Mon) (x0 x1 x2 x3 x4 : R) :
    evalMon (Mon.add a b) x0 x1 x2 x3 x4 =
    evalMon a x0 x1 x2 x3 x4 * evalMon b x0 x1 x2 x3 x4 := by
  unfold evalMon Mon.add
  rw [powR_add, powR_add, powR_add, powR_add, powR_add]
  rw [swap4' (powR x0 a.e0) (powR x0 b.e0) (powR x1 a.e1) (powR x1 b.e1)]
  rw [swap4' (powR x0 a.e0 * powR x1 a.e1) (powR x0 b.e0 * powR x1 b.e1) (powR x2 a.e2) (powR x2 b.e2)]
  rw [swap4' (powR x0 a.e0 * powR x1 a.e1 * powR x2 a.e2) (powR x0 b.e0 * powR x1 b.e1 * powR x2 b.e2) (powR x3 a.e3) (powR x3 b.e3)]
  rw [swap4' (powR x0 a.e0 * powR x1 a.e1 * powR x2 a.e2 * powR x3 a.e3) (powR x0 b.e0 * powR x1 b.e1 * powR x2 b.e2 * powR x3 b.e3) (powR x4 a.e4) (powR x4 b.e4)]

theorem evalMon_nonneg (m : Mon) {x0 x1 x2 x3 x4 : R}
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) :
    0 ≤ evalMon m x0 x1 x2 x3 x4 := by
  unfold evalMon
  exact F.mul_nonneg _ _ (F.mul_nonneg _ _ (F.mul_nonneg _ _ (F.mul_nonneg _ _
    (powR_nonneg h0 _) (powR_nonneg h1 _)) (powR_nonneg h2 _)) (powR_nonneg h3 _)) (powR_nonneg h4 _)

theorem eval_sAddGo (ka : Nat) (ma : Mon) (ca : Int) (as : SPoly) (recAdd : SPoly → SPoly)
    (x0 x1 x2 x3 x4 : R)
    (hrec : ∀ bs, evalP (recAdd bs) x0 x1 x2 x3 x4 = evalP as x0 x1 x2 x3 x4 + evalP bs x0 x1 x2 x3 x4)
    (b : SPoly) :
    evalP (sAddGo ka ma ca as recAdd b) x0 x1 x2 x3 x4 =
    evalP ((ka, ma, ca) :: as) x0 x1 x2 x3 x4 + evalP b x0 x1 x2 x3 x4 := by
  induction b with
  | nil => simp only [sAddGo, evalP]; exact (add_zero' _).symm
  | cons hdb bs ihb =>
    rcases hdb with ⟨kb, mb, cb⟩
    simp only [sAddGo]
    cases h1 : Nat.blt ka kb with
    | true =>
      simp only [ite_true, evalP]
      rw [hrec ((kb, mb, cb) :: bs), add_assoc']
      rfl
    | false =>
      cases h2 : Nat.blt kb ka with
      | true =>
        simp only [Bool.false_eq_true, ite_false, ite_true, evalP]
        rw [ihb]
        simp only [evalP]
        rw [← add_assoc', add_comm' (ofIntR cb * evalMon mb x0 x1 x2 x3 x4), add_assoc', add_assoc']
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases hmb : Mon.beq ma mb with
        | true =>
          have hmeq : ma = mb := mon_eq_of_beq hmb
          subst hmeq
          simp only [ite_true]
          cases h0 : intIsZero (Int.add ca cb) with
          | true =>
            have hcz : ca + cb = 0 := int_eq_zero_of_isZero h0
            simp only [ite_true]
            rw [hrec bs]
            simp only [evalP]
            have hcomb : (ofIntR ca * evalMon ma x0 x1 x2 x3 x4 + evalP as x0 x1 x2 x3 x4) +
                (ofIntR cb * evalMon ma x0 x1 x2 x3 x4 + evalP bs x0 x1 x2 x3 x4) =
                (ofIntR ca + ofIntR cb) * evalMon ma x0 x1 x2 x3 x4 +
                (evalP as x0 x1 x2 x3 x4 + evalP bs x0 x1 x2 x3 x4) := by
              rw [right_distrib', add_assoc', ← add_assoc' (evalP as x0 x1 x2 x3 x4),
                  add_comm' (evalP as x0 x1 x2 x3 x4), add_assoc', ← add_assoc']
            rw [hcomb, ← ofIntR_add, hcz, ofIntR_zero, zero_mul', zero_add']
          | false =>
            simp only [Bool.false_eq_true, ite_false, evalP]
            rw [hrec bs]
            have hcomb : (ofIntR ca * evalMon ma x0 x1 x2 x3 x4 + evalP as x0 x1 x2 x3 x4) +
                (ofIntR cb * evalMon ma x0 x1 x2 x3 x4 + evalP bs x0 x1 x2 x3 x4) =
                (ofIntR ca + ofIntR cb) * evalMon ma x0 x1 x2 x3 x4 +
                (evalP as x0 x1 x2 x3 x4 + evalP bs x0 x1 x2 x3 x4) := by
              rw [right_distrib', add_assoc', ← add_assoc' (evalP as x0 x1 x2 x3 x4),
                  add_comm' (evalP as x0 x1 x2 x3 x4), add_assoc', ← add_assoc']
            rw [hcomb, ← ofIntR_add]
            rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false, evalP]
          rw [hrec bs]
          rw [add_assoc', ← add_assoc' (ofIntR cb * evalMon mb x0 x1 x2 x3 x4),
              add_comm' (ofIntR cb * evalMon mb x0 x1 x2 x3 x4) (evalP as x0 x1 x2 x3 x4),
              add_assoc' (evalP as x0 x1 x2 x3 x4)]

theorem eval_sAdd (a b : SPoly) (x0 x1 x2 x3 x4 : R) :
    evalP (sAdd a b) x0 x1 x2 x3 x4 = evalP a x0 x1 x2 x3 x4 + evalP b x0 x1 x2 x3 x4 := by
  induction a generalizing b with
  | nil => simp only [sAdd, evalP]; exact (zero_add' _).symm
  | cons hda as iha =>
    rcases hda with ⟨ka, ma, ca⟩
    exact eval_sAddGo ka ma ca as (sAdd as) x0 x1 x2 x3 x4 iha b

theorem eval_sNeg (p : SPoly) (x0 x1 x2 x3 x4 : R) :
    evalP (sNeg p) x0 x1 x2 x3 x4 = -(evalP p x0 x1 x2 x3 x4) := by
  induction p with
  | nil => exact neg_zero'.symm
  | cons hd tl ih =>
    rcases hd with ⟨k, m, c⟩
    show ofIntR (-c) * evalMon m x0 x1 x2 x3 x4 + evalP (sNeg tl) x0 x1 x2 x3 x4 =
      -(ofIntR c * evalMon m x0 x1 x2 x3 x4 + evalP tl x0 x1 x2 x3 x4)
    rw [ih, ofIntR_neg, neg_mul', ← neg_add']

theorem eval_sSub (a b : SPoly) (x0 x1 x2 x3 x4 : R) :
    evalP (sSub a b) x0 x1 x2 x3 x4 = evalP a x0 x1 x2 x3 x4 - evalP b x0 x1 x2 x3 x4 := by
  rw [sSub, eval_sAdd, eval_sNeg, sub_def']

theorem eval_sScale (k : Nat) (m : Mon) (c : Int) (p : SPoly) (x0 x1 x2 x3 x4 : R) :
    evalP (sScale k m c p) x0 x1 x2 x3 x4 =
    ofIntR c * evalMon m x0 x1 x2 x3 x4 * evalP p x0 x1 x2 x3 x4 := by
  unfold sScale
  cases h0 : intIsZero c with
  | true =>
    have hc : c = 0 := int_eq_zero_of_isZero h0
    subst hc
    simp only [ite_true, evalP, ofIntR_zero, zero_mul']
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    induction p with
    | nil => simp only [List.map, evalP, mul_zero']
    | cons hd tl ih =>
      rcases hd with ⟨kp, mp, cp⟩
      simp only [List.map, evalP]
      rw [ih, evalMon_add, show Int.mul c cp = c * cp from rfl, ofIntR_mul, left_distrib']
      have hterm : ofIntR c * ofIntR cp * (evalMon m x0 x1 x2 x3 x4 * evalMon mp x0 x1 x2 x3 x4) =
          ofIntR c * evalMon m x0 x1 x2 x3 x4 * (ofIntR cp * evalMon mp x0 x1 x2 x3 x4) := by
        rw [mul_assoc', ← mul_assoc' (ofIntR cp) (evalMon m x0 x1 x2 x3 x4),
            mul_comm' (ofIntR cp) (evalMon m x0 x1 x2 x3 x4),
            mul_assoc' (evalMon m x0 x1 x2 x3 x4), ← mul_assoc']
      rw [hterm]

theorem eval_sMergePairs (ps : List SPoly) (x0 x1 x2 x3 x4 : R) :
    evalPList (sMergePairs ps) x0 x1 x2 x3 x4 = evalPList ps x0 x1 x2 x3 x4 := by
  match ps with
  | [] => rfl
  | [_] => rfl
  | p1 :: p2 :: rest =>
    simp only [sMergePairs, evalPList]
    rw [eval_sAdd, eval_sMergePairs rest, add_assoc']

theorem length_sMergePairs_le (ps : List SPoly) :
    (sMergePairs ps).length ≤ ps.length := by
  match ps with
  | [] => exact Nat.le_refl 0
  | [_] => exact Nat.le_refl 1
  | _ :: _ :: rest =>
    simp only [sMergePairs, List.length]
    have ih := length_sMergePairs_le rest
    omega

theorem length_sMergePairs_lt {p1 p2 : SPoly} {rest : List SPoly} :
    (sMergePairs (p1 :: p2 :: rest)).length < (p1 :: p2 :: rest).length := by
  simp only [sMergePairs, List.length]
  have h := length_sMergePairs_le rest
  omega

theorem eval_sSumListAux (fuel : Nat) (ps : List SPoly) (hf : ps.length ≤ fuel)
    (x0 x1 x2 x3 x4 : R) :
    evalP (sSumListAux fuel ps) x0 x1 x2 x3 x4 = evalPList ps x0 x1 x2 x3 x4 := by
  induction fuel generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons _ _ => simp at hf
  | succ f ih =>
    match ps with
    | [] => rfl
    | [p] => simp only [sSumListAux, evalPList, add_zero']
    | p1 :: p2 :: rest =>
      simp only [sSumListAux]
      have hlt : (sMergePairs (p1 :: p2 :: rest)).length < (p1 :: p2 :: rest).length :=
        length_sMergePairs_lt
      have hle : (sMergePairs (p1 :: p2 :: rest)).length ≤ f := by omega
      rw [ih _ hle, eval_sMergePairs]

theorem eval_sMul (a b : SPoly) (x0 x1 x2 x3 x4 : R) :
    evalP (sMul a b) x0 x1 x2 x3 x4 = evalP a x0 x1 x2 x3 x4 * evalP b x0 x1 x2 x3 x4 := by
  unfold sMul
  rw [eval_sSumListAux _ _ (Nat.le_succ _)]
  induction a with
  | nil => simp only [List.map, evalPList, evalP, zero_mul']
  | cons hd tl ih =>
    rcases hd with ⟨k, m, c⟩
    simp only [List.map, evalPList, evalP]
    rw [eval_sScale, ih, right_distrib']

theorem eval_sAllNonneg (p : SPoly) {x0 x1 x2 x3 x4 : R}
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4)
    (hall : sAllNonneg p = true) :
    0 ≤ evalP p x0 x1 x2 x3 x4 := by
  induction p with
  | nil => exact le_refl' 0
  | cons hd tl ih =>
    rcases hd with ⟨k, m, c⟩
    simp only [sAllNonneg, List.all_cons, Bool.and_eq_true] at hall
    simp only [evalP]
    have hc : 0 ≤ c := int_nonneg_of_isNonneg hall.1
    have hterm : 0 ≤ ofIntR c * evalMon m x0 x1 x2 x3 x4 :=
      F.mul_nonneg _ _ (ofIntR_nonneg hc) (evalMon_nonneg m h0 h1 h2 h3 h4)
    have hrest := ih hall.2
    have hsum := add_le_add' hterm hrest
    rw [zero_add'] at hsum
    exact hsum

theorem eval_eq_of_sSub_nil {a b : SPoly} {x0 x1 x2 x3 x4 : R} (h : sSub a b = []) :
    evalP a x0 x1 x2 x3 x4 = evalP b x0 x1 x2 x3 x4 := by
  have h1 : evalP a x0 x1 x2 x3 x4 - evalP b x0 x1 x2 x3 x4 = 0 := by
    rw [← eval_sSub, h]; rfl
  have h2 := congrArg (· + evalP b x0 x1 x2 x3 x4) h1
  change (evalP a x0 x1 x2 x3 x4 - evalP b x0 x1 x2 x3 x4) + evalP b x0 x1 x2 x3 x4 =
    0 + evalP b x0 x1 x2 x3 x4 at h2
  rw [sub_def', add_assoc', add_left_neg', add_zero', zero_add'] at h2
  exact h2

def pC1 : SPoly := [(0, ⟨0,0,0,0,0⟩, 1)]
def pC2 : SPoly := [(0, ⟨0,0,0,0,0⟩, 2)]
def pC3 : SPoly := [(0, ⟨0,0,0,0,0⟩, 3)]
def pC4 : SPoly := [(0, ⟨0,0,0,0,0⟩, 4)]
def pC6 : SPoly := [(0, ⟨0,0,0,0,0⟩, 6)]
def pV0 : SPoly := [(1, ⟨1,0,0,0,0⟩, 1)]
def pV1 : SPoly := [(64, ⟨0,1,0,0,0⟩, 1)]
def pV2 : SPoly := [(4096, ⟨0,0,1,0,0⟩, 1)]
def pV3 : SPoly := [(262144, ⟨0,0,0,1,0⟩, 1)]
def pV4 : SPoly := [(16777216, ⟨0,0,0,0,1⟩, 1)]

theorem eval_pC1 (x0 x1 x2 x3 x4 : R) : evalP pC1 x0 x1 x2 x3 x4 = 1 := by
  simp only [pC1, evalP, evalMon, powR, ofIntR_one, mul_one', add_zero']
theorem eval_pC2 (x0 x1 x2 x3 x4 : R) : evalP pC2 x0 x1 x2 x3 x4 = 1 + 1 := by
  simp only [pC2, evalP, evalMon, powR, mul_one', add_zero']
  show (0 : R) + 1 + 1 = 1 + 1
  rw [zero_add']
theorem eval_pC3 (x0 x1 x2 x3 x4 : R) : evalP pC3 x0 x1 x2 x3 x4 = 1 + 1 + 1 := by
  simp only [pC3, evalP, evalMon, powR, mul_one', add_zero']
  show (0 : R) + 1 + 1 + 1 = 1 + 1 + 1
  rw [zero_add']
theorem eval_pC6 (x0 x1 x2 x3 x4 : R) : evalP pC6 x0 x1 x2 x3 x4 = ofNatR 6 := by
  simp only [pC6, evalP, evalMon, powR, mul_one', add_zero']; rfl
theorem eval_pV0 (x0 x1 x2 x3 x4 : R) : evalP pV0 x0 x1 x2 x3 x4 = x0 := by
  simp only [pV0, evalP, evalMon, powR, ofIntR_one, one_mul', mul_one', add_zero']
theorem eval_pV1 (x0 x1 x2 x3 x4 : R) : evalP pV1 x0 x1 x2 x3 x4 = x1 := by
  simp only [pV1, evalP, evalMon, powR, ofIntR_one, one_mul', mul_one', add_zero']
theorem eval_pV2 (x0 x1 x2 x3 x4 : R) : evalP pV2 x0 x1 x2 x3 x4 = x2 := by
  simp only [pV2, evalP, evalMon, powR, ofIntR_one, one_mul', mul_one', add_zero']
theorem eval_pV3 (x0 x1 x2 x3 x4 : R) : evalP pV3 x0 x1 x2 x3 x4 = x3 := by
  simp only [pV3, evalP, evalMon, powR, ofIntR_one, one_mul', mul_one', add_zero']
theorem eval_pV4 (x0 x1 x2 x3 x4 : R) : evalP pV4 x0 x1 x2 x3 x4 = x4 := by
  simp only [pV4, evalP, evalMon, powR, ofIntR_one, one_mul', mul_one', add_zero']

end Soundness
end PolyEngine


/-! ## Section 2.2: Fast Nested Dense 4-Variable Polynomial Engine (`DensePoly4`) -/

section DensePoly4

def dIsZeroL {A : Type} : List A → Bool
  | [] => true
  | _ => false

def dAdd {A : Type} (addA : A → A → A) : List A → List A → List A
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => addA a b :: dAdd addA as bs

def dNeg {A : Type} (negA : A → A) : List A → List A
  | [] => []
  | a :: as => negA a :: dNeg negA as

def dScale {A : Type} (isZeroA : A → Bool) (mulA : A → A → A) (c : A) (bs : List A) : List A :=
  if isZeroA c then [] else bs.map (mulA c)

def dMul {A : Type} (zeroA : A) (isZeroA : A → Bool) (addA : A → A → A) (mulA : A → A → A) :
    List A → List A → List A
  | [], _ => []
  | a :: as, bs =>
    let rest := dMul zeroA isZeroA addA mulA as bs
    let shifted := match rest with | [] => [] | _ => zeroA :: rest
    if isZeroA a then shifted else dAdd addA (dScale isZeroA mulA a bs) shifted

def dAll {A : Type} (ok : A → Bool) : List A → Bool
  | [] => true
  | a :: as => ok a && dAll ok as

abbrev P1 := List Int
abbrev P2 := List P1
abbrev P3 := List P2
abbrev P4 := List P3

def add1 : P1 → P1 → P1 := dAdd Int.add
def neg1 : P1 → P1 := dNeg Int.neg
def mul1 : P1 → P1 → P1 := dMul (0 : Int) intIsZero Int.add Int.mul
def ok1 : P1 → Bool := dAll intIsNonneg

def add2 : P2 → P2 → P2 := dAdd add1
def neg2 : P2 → P2 := dNeg neg1
def mul2 : P2 → P2 → P2 := dMul ([] : P1) dIsZeroL add1 mul1
def ok2 : P2 → Bool := dAll ok1

def add3 : P3 → P3 → P3 := dAdd add2
def neg3 : P3 → P3 := dNeg neg2
def mul3 : P3 → P3 → P3 := dMul ([] : P2) dIsZeroL add2 mul2
def ok3 : P3 → Bool := dAll ok2

def add4 : P4 → P4 → P4 := dAdd add3
def neg4 : P4 → P4 := dNeg neg3
def sub4 (a b : P4) : P4 := add4 a (neg4 b)
def mul4 : P4 → P4 → P4 := dMul ([] : P3) dIsZeroL add3 mul3
def ok4 : P4 → Bool := dAll ok3

def dC1 : P4 := [[[[1]]]]
def dC2 : P4 := [[[[2]]]]
def dV0 : P4 := [[], [[[1]]]]
def dV1 : P4 := [[[], [[1]]]]
def dV2 : P4 := [[[[], [1]]]]
def dV3 : P4 := [[[[0, 1]]]]

section DenseSoundness4

variable {R : Type} [F : RealField R]

def evalL {A : Type} (evA : A → R) (x : R) : List A → R
  | [] => 0
  | a :: as => evA a + x * evalL evA x as

theorem evalL_dAdd {A : Type} (evA : A → R) (addA : A → A → A)
    (hadd : ∀ a b, evA (addA a b) = evA a + evA b) (x : R) (as bs : List A) :
    evalL evA x (dAdd addA as bs) = evalL evA x as + evalL evA x bs := by
  induction as generalizing bs with
  | nil => simp only [dAdd, evalL, zero_add']
  | cons a as ih =>
    cases bs with
    | nil => simp only [dAdd, evalL, add_zero']
    | cons b bs =>
      simp only [dAdd, evalL, hadd, ih, left_distrib']
      rw [add_assoc' (evA a) (evA b), ← add_assoc' (evA b) (x * evalL evA x as) (x * evalL evA x bs),
          add_comm' (evA b) (x * evalL evA x as),
          add_assoc' (x * evalL evA x as) (evA b) (x * evalL evA x bs), ← add_assoc']

theorem evalL_dNeg {A : Type} (evA : A → R) (negA : A → A)
    (hneg : ∀ a, evA (negA a) = -(evA a)) (x : R) (as : List A) :
    evalL evA x (dNeg negA as) = -(evalL evA x as) := by
  induction as with
  | nil => simp only [dNeg, evalL, neg_zero']
  | cons a as ih =>
    simp only [dNeg, evalL, hneg, ih, mul_neg', neg_add']

theorem evalL_dScale {A : Type} (evA : A → R) (isZeroA : A → Bool) (mulA : A → A → A)
    (hz : ∀ a, isZeroA a = true → evA a = 0)
    (hmul : ∀ a b, evA (mulA a b) = evA a * evA b) (x : R) (c : A) (bs : List A) :
    evalL evA x (dScale isZeroA mulA c bs) = evA c * evalL evA x bs := by
  unfold dScale
  cases hzc : isZeroA c with
  | true => simp only [ite_true, evalL, hz c hzc, zero_mul']
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    induction bs with
    | nil => simp only [List.map, evalL, mul_zero']
    | cons b bs ih =>
      simp only [List.map, evalL, hmul, ih, left_distrib']
      rw [← mul_assoc' (evA c) x (evalL evA x bs), mul_comm' (evA c) x,
          mul_assoc' x (evA c) (evalL evA x bs)]

theorem evalL_dMul {A : Type} (evA : A → R) (zeroA : A) (isZeroA : A → Bool)
    (addA : A → A → A) (mulA : A → A → A)
    (hz0 : evA zeroA = 0) (hz : ∀ a, isZeroA a = true → evA a = 0)
    (hadd : ∀ a b, evA (addA a b) = evA a + evA b)
    (hmul : ∀ a b, evA (mulA a b) = evA a * evA b)
    (x : R) (as bs : List A) :
    evalL evA x (dMul zeroA isZeroA addA mulA as bs) = evalL evA x as * evalL evA x bs := by
  induction as with
  | nil => simp only [dMul, evalL, zero_mul']
  | cons a as ih =>
    simp only [dMul]
    have hshift : evalL evA x (match dMul zeroA isZeroA addA mulA as bs with
        | [] => [] | _ => zeroA :: dMul zeroA isZeroA addA mulA as bs) =
        x * evalL evA x (dMul zeroA isZeroA addA mulA as bs) := by
      cases h : dMul zeroA isZeroA addA mulA as bs with
      | nil => simp only [evalL, mul_zero']
      | cons _ _ => simp only [evalL, hz0, zero_add']
    cases hza : isZeroA a with
    | true =>
      simp only [ite_true, hshift, ih, evalL, hz a hza, zero_add']
      rw [mul_assoc']
    | false =>
      simp only [Bool.false_eq_true, ite_false, evalL_dAdd evA addA hadd,
        evalL_dScale evA isZeroA mulA hz hmul, hshift, ih, evalL, right_distrib']
      rw [mul_assoc']

theorem evalL_dAll {A : Type} (evA : A → R) (okA : A → Bool)
    (hok : ∀ a, okA a = true → 0 ≤ evA a) {x : R} (hx : 0 ≤ x) (as : List A)
    (h : dAll okA as = true) : 0 ≤ evalL evA x as := by
  induction as with
  | nil => simp only [evalL]; exact le_refl' 0
  | cons a as ih =>
    simp only [dAll, Bool.and_eq_true] at h
    simp only [evalL]
    have h1 := hok a h.1
    have h2 := ih h.2
    have h3 := F.mul_nonneg x (evalL evA x as) hx h2
    have h4 := add_le_add' h1 h3
    rw [zero_add'] at h4
    exact h4

def eval1 (x3 : R) : P1 → R := evalL (ofIntR (R := R)) x3
def eval2 (x2 x3 : R) : P2 → R := evalL (eval1 x3) x2
def eval3 (x1 x2 x3 : R) : P3 → R := evalL (eval2 x2 x3) x1
def eval4 (x0 x1 x2 x3 : R) : P4 → R := evalL (eval3 x1 x2 x3) x0

theorem eval1_add (x3 : R) (a b : P1) : eval1 x3 (add1 a b) = eval1 x3 a + eval1 x3 b :=
  evalL_dAdd _ _ (fun _ _ => ofIntR_add _ _) x3 a b
theorem eval1_neg (x3 : R) (a : P1) : eval1 x3 (neg1 a) = -(eval1 x3 a) :=
  evalL_dNeg _ _ (fun _ => ofIntR_neg _) x3 a
theorem eval1_mul (x3 : R) (a b : P1) : eval1 x3 (mul1 a b) = eval1 x3 a * eval1 x3 b :=
  evalL_dMul _ _ _ _ _ ofIntR_zero
    (fun c hc => by
      cases c with
      | ofNat n => cases n with | zero => exact ofIntR_zero | succ _ => cases hc
      | negSucc _ => cases hc)
    (fun _ _ => ofIntR_add _ _) (fun _ _ => ofIntR_mul _ _) x3 a b
theorem eval1_ok {x3 : R} (hx3 : 0 ≤ x3) (a : P1) (h : ok1 a = true) : 0 ≤ eval1 x3 a :=
  evalL_dAll _ _
    (fun c hc => by
      cases c with
      | ofNat n => exact ofNatR_nonneg n
      | negSucc _ => simp [intIsNonneg] at hc)
    hx3 a h
theorem eval1_nil (x3 : R) : eval1 x3 ([] : P1) = 0 := rfl
theorem eval1_isZero {x3 : R} {a : P1} (h : dIsZeroL a = true) : eval1 x3 a = 0 := by
  cases a with | nil => rfl | cons _ _ => simp [dIsZeroL] at h

theorem eval2_add (x2 x3 : R) (a b : P2) : eval2 x2 x3 (add2 a b) = eval2 x2 x3 a + eval2 x2 x3 b :=
  evalL_dAdd _ _ (eval1_add x3) x2 a b
theorem eval2_neg (x2 x3 : R) (a : P2) : eval2 x2 x3 (neg2 a) = -(eval2 x2 x3 a) :=
  evalL_dNeg _ _ (eval1_neg x3) x2 a
theorem eval2_mul (x2 x3 : R) (a b : P2) : eval2 x2 x3 (mul2 a b) = eval2 x2 x3 a * eval2 x2 x3 b :=
  evalL_dMul _ _ _ _ _ (eval1_nil x3) (fun _ h => eval1_isZero h) (eval1_add x3) (eval1_mul x3) x2 a b
theorem eval2_ok {x2 x3 : R} (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (a : P2) (h : ok2 a = true) : 0 ≤ eval2 x2 x3 a :=
  evalL_dAll _ _ (fun _ ha => eval1_ok hx3 _ ha) hx2 a h
theorem eval2_nil (x2 x3 : R) : eval2 x2 x3 ([] : P2) = 0 := rfl
theorem eval2_isZero {x2 x3 : R} {a : P2} (h : dIsZeroL a = true) : eval2 x2 x3 a = 0 := by
  cases a with | nil => rfl | cons _ _ => simp [dIsZeroL] at h

theorem eval3_add (x1 x2 x3 : R) (a b : P3) :
    eval3 x1 x2 x3 (add3 a b) = eval3 x1 x2 x3 a + eval3 x1 x2 x3 b :=
  evalL_dAdd _ _ (eval2_add x2 x3) x1 a b
theorem eval3_neg (x1 x2 x3 : R) (a : P3) : eval3 x1 x2 x3 (neg3 a) = -(eval3 x1 x2 x3 a) :=
  evalL_dNeg _ _ (eval2_neg x2 x3) x1 a
theorem eval3_mul (x1 x2 x3 : R) (a b : P3) :
    eval3 x1 x2 x3 (mul3 a b) = eval3 x1 x2 x3 a * eval3 x1 x2 x3 b :=
  evalL_dMul _ _ _ _ _ (eval2_nil x2 x3) (fun _ h => eval2_isZero h) (eval2_add x2 x3) (eval2_mul x2 x3) x1 a b
theorem eval3_ok {x1 x2 x3 : R} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (a : P3) (h : ok3 a = true) : 0 ≤ eval3 x1 x2 x3 a :=
  evalL_dAll _ _ (fun _ ha => eval2_ok hx2 hx3 _ ha) hx1 a h
theorem eval3_nil (x1 x2 x3 : R) : eval3 x1 x2 x3 ([] : P3) = 0 := rfl
theorem eval3_isZero {x1 x2 x3 : R} {a : P3} (h : dIsZeroL a = true) : eval3 x1 x2 x3 a = 0 := by
  cases a with | nil => rfl | cons _ _ => simp [dIsZeroL] at h

theorem eval4_add (x0 x1 x2 x3 : R) (a b : P4) :
    eval4 x0 x1 x2 x3 (add4 a b) = eval4 x0 x1 x2 x3 a + eval4 x0 x1 x2 x3 b :=
  evalL_dAdd _ _ (eval3_add x1 x2 x3) x0 a b
theorem eval4_neg (x0 x1 x2 x3 : R) (a : P4) :
    eval4 x0 x1 x2 x3 (neg4 a) = -(eval4 x0 x1 x2 x3 a) :=
  evalL_dNeg _ _ (eval3_neg x1 x2 x3) x0 a
theorem eval4_sub (x0 x1 x2 x3 : R) (a b : P4) :
    eval4 x0 x1 x2 x3 (sub4 a b) = eval4 x0 x1 x2 x3 a - eval4 x0 x1 x2 x3 b := by
  unfold sub4; rw [eval4_add, eval4_neg]; rfl
theorem eval4_mul (x0 x1 x2 x3 : R) (a b : P4) :
    eval4 x0 x1 x2 x3 (mul4 a b) = eval4 x0 x1 x2 x3 a * eval4 x0 x1 x2 x3 b :=
  evalL_dMul _ _ _ _ _ (eval3_nil x1 x2 x3) (fun _ h => eval3_isZero h) (eval3_add x1 x2 x3) (eval3_mul x1 x2 x3) x0 a b
theorem eval4_ok4 {x0 x1 x2 x3 : R} (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (a : P4) (h : ok4 a = true) : 0 ≤ eval4 x0 x1 x2 x3 a :=
  evalL_dAll _ _ (fun _ ha => eval3_ok hx1 hx2 hx3 _ ha) hx0 a h

theorem eval4_dC1 (x0 x1 x2 x3 : R) : eval4 x0 x1 x2 x3 dC1 = 1 := by
  simp only [dC1, eval4, eval3, eval2, eval1, evalL, ofIntR_one, mul_zero', add_zero']
theorem eval4_dC2 (x0 x1 x2 x3 : R) : eval4 x0 x1 x2 x3 dC2 = 1 + 1 := by
  simp only [dC2, eval4, eval3, eval2, eval1, evalL, mul_zero', add_zero']
  show ofNatR (R := R) 2 = 1 + 1; show (0 : R) + 1 + 1 = 1 + 1; rw [zero_add']
theorem eval4_dV0 (x0 x1 x2 x3 : R) : eval4 x0 x1 x2 x3 dV0 = x0 := by
  simp only [dV0, eval4, eval3, eval2, eval1, evalL, ofIntR_one, mul_zero', add_zero', zero_add', mul_one']
theorem eval4_dV1 (x0 x1 x2 x3 : R) : eval4 x0 x1 x2 x3 dV1 = x1 := by
  simp only [dV1, eval4, eval3, eval2, eval1, evalL, ofIntR_one, mul_zero', add_zero', zero_add', mul_one']
theorem eval4_dV2 (x0 x1 x2 x3 : R) : eval4 x0 x1 x2 x3 dV2 = x2 := by
  simp only [dV2, eval4, eval3, eval2, eval1, evalL, ofIntR_one, mul_zero', add_zero', zero_add', mul_one']
theorem eval4_dV3 (x0 x1 x2 x3 : R) : eval4 x0 x1 x2 x3 dV3 = x3 := by
  simp only [dV3, eval4, eval3, eval2, eval1, evalL, ofIntR_zero, ofIntR_one, mul_zero', add_zero', zero_add', mul_one']

end DenseSoundness4

end DensePoly4

/-! ## Section 2.5: Ordered-Field Algebra, AM-GM, Telescoping & Archimedean Helpers -/

section FieldHelpers

attribute [local instance] Classical.propDecidable

variable {R : Type} [F : RealField R]

theorem lt_or_ge' (a b : R) : a < b ∨ b ≤ a := by
  cases F.le_total a b with
  | inl hab =>
    by_cases hba : b ≤ a
    · exact Or.inr hba
    · exact Or.inl ((F.lt_iff_le_not_le a b).mpr ⟨hab, hba⟩)
  | inr hba => exact Or.inr hba

theorem le_or_gt' (a b : R) : a ≤ b ∨ b < a := by
  cases lt_or_ge' b a with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl h

theorem lt_trichotomy' (a b : R) : a < b ∨ a = b ∨ b < a := by
  cases lt_or_ge' a b with
  | inl h => exact Or.inl h
  | inr hba =>
    cases lt_or_ge' b a with
    | inl h => exact Or.inr (Or.inr h)
    | inr hab => exact Or.inr (Or.inl (le_antisymm' hab hba))

theorem add_lt_add_left' {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  refine lt_of_le_of_ne' (add_le_add_left' (le_of_lt' h) c) ?_
  intro heq
  have h1 := congrArg (-c + ·) heq
  change -c + (c + a) = -c + (c + b) at h1
  rw [← add_assoc', add_left_neg', zero_add', ← add_assoc', add_left_neg', zero_add'] at h1
  exact ne_of_lt' h h1

theorem add_lt_add_right' {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm' a c, add_comm' b c]; exact add_lt_add_left' h c

theorem add_lt_add' {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans' (add_lt_add_right' h1 c) (add_lt_add_left' h2 b)

theorem add_pos' {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add' ha hb
  rw [zero_add'] at h
  exact h

theorem add_pos_of_pos_of_nonneg' {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := lt_of_lt_of_le' (add_lt_add_right' ha 0) (add_le_add_left' hb a)
  rw [zero_add'] at h
  exact h

theorem add_pos_of_nonneg_of_pos' {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm']; exact add_pos_of_pos_of_nonneg' hb ha

theorem add_nonneg' {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add' ha hb
  rw [zero_add'] at h
  exact h

theorem sub_pos_of_lt' {a b : R} (h : b < a) : 0 < a - b := by
  have h1 := add_lt_add_right' h (-b)
  rw [add_right_neg'] at h1
  exact h1

theorem lt_of_sub_pos' {a b : R} (h : 0 < a - b) : b < a := by
  have h1 := add_lt_add_right' h b
  rw [zero_add', sub_def', add_assoc', add_left_neg', add_zero'] at h1
  exact h1

theorem mul_nonneg' {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := F.mul_nonneg a b ha hb

theorem mul_pos' {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine lt_of_le_of_ne' (mul_nonneg' (le_of_lt' ha) (le_of_lt' hb)) ?_
  intro heq
  have hne : a ≠ 0 := ne_of_gt' ha
  have h1 := congrArg (F.inv a * ·) heq
  change F.inv a * 0 = F.inv a * (a * b) at h1
  rw [mul_zero', ← mul_assoc', inv_mul_cancel' hne, one_mul'] at h1
  exact ne_of_lt' hb h1

theorem mul_le_mul_of_nonneg_left' {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg'
  rw [← mul_sub']
  exact mul_nonneg' hc (sub_nonneg_of_le' h)

theorem mul_le_mul_of_nonneg_right' {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm' a c, mul_comm' b c]
  exact mul_le_mul_of_nonneg_left' h hc

theorem mul_lt_mul_of_pos_left' {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply lt_of_sub_pos'
  rw [← mul_sub']
  exact mul_pos' hc (sub_pos_of_lt' h)

theorem mul_lt_mul_of_pos_right' {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm' a c, mul_comm' b c]
  exact mul_lt_mul_of_pos_left' h hc

theorem inv_pos' {a : R} (ha : 0 < a) : 0 < F.inv a := by
  cases lt_or_ge' 0 (F.inv a) with
  | inl h => exact h
  | inr hle =>
    have hmul : F.inv a * a ≤ 0 * a := mul_le_mul_of_nonneg_right' hle (le_of_lt' ha)
    rw [inv_mul_cancel' (ne_of_gt' ha), zero_mul'] at hmul
    exact absurd hmul (not_le_of_lt' zero_lt_one')

theorem div_pos' {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos' ha (inv_pos' hb)

theorem div_nonneg' {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  mul_nonneg' ha (le_of_lt' (inv_pos' hb))

theorem div_le_iff' {a b c : R} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' hb)
    rw [div_mul_cancel' (ne_of_gt' hb)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' (inv_pos' hb))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hb), mul_one'] at h1
    exact h1

theorem le_div_iff' {a b c : R} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' hc)
    rw [div_mul_cancel' (ne_of_gt' hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' (inv_pos' hc))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hc), mul_one'] at h1
    exact h1

theorem div_lt_iff' {a b c : R} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' h hb
    rw [div_mul_cancel' (ne_of_gt' hb)] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' h (inv_pos' hb)
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hb), mul_one'] at h1
    exact h1

theorem lt_div_iff' {a b c : R} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' h hc
    rw [div_mul_cancel' (ne_of_gt' hc)] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' h (inv_pos' hc)
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hc), mul_one'] at h1
    exact h1

theorem div_le_div_of_nonneg_right' {a b c : R} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right' hab (le_of_lt' (inv_pos' hc))

theorem div_le_div_of_nonneg_left' {a b c : R} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := lt_of_lt_of_le' hb hbc
  have hmul : a * b ≤ a * c := mul_le_mul_of_nonneg_left' hbc ha
  have h1 : a ≤ (a * c) / b := (le_div_iff' hb).mpr hmul
  have heq : (a * c) / b = (a / b) * c := by
    change (a * c) * F.inv b = (a * F.inv b) * c
    rw [mul_assoc', mul_comm' c (F.inv b), ← mul_assoc']
  rw [heq] at h1
  exact (div_le_iff' hc).mpr h1

theorem div_add_div' {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := by
    intro h0
    have h1 := congrArg (F.inv b * ·) h0
    change F.inv b * (b * d) = F.inv b * 0 at h1
    rw [mul_zero', ← mul_assoc', inv_mul_cancel' hb, one_mul'] at h1
    exact hd h1
  have h := congrArg (· * F.inv (b * d)) (show (a / b + c / d) * (b * d) = a * d + c * b by
    rw [right_distrib']
    have t1 : (a / b) * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' hb]
    have t2 : (c / d) * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' hd]
    rw [t1, t2])
  change ((a / b + c / d) * (b * d)) * F.inv (b * d) = (a * d + c * b) / (b * d) at h
  rw [mul_assoc', mul_inv_cancel' hbd, mul_one'] at h
  exact h

theorem div_sub_div' {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have h : -(c / d) = (-c) / d := by
    change -(c * F.inv d) = (-c) * F.inv d
    rw [neg_mul']
  rw [sub_def', h, div_add_div' hb hd, neg_mul', ← sub_def']

theorem div_mul_div' (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := by
    intro h0
    have h1 := congrArg (F.inv b * ·) h0
    change F.inv b * (b * d) = F.inv b * 0 at h1
    rw [mul_zero', ← mul_assoc', inv_mul_cancel' hb, one_mul'] at h1
    exact hd h1
  have h : ((a / b) * (c / d)) * (b * d) = a * c := by
    rw [swap4' (a / b) (c / d) b d, div_mul_cancel' hb, div_mul_cancel' hd]
  have h2 := congrArg (· * F.inv (b * d)) h
  change (((a / b) * (c / d)) * (b * d)) * F.inv (b * d) = (a * c) / (b * d) at h2
  rw [mul_assoc', mul_inv_cancel' hbd, mul_one'] at h2
  exact h2

theorem div_div_cancel_right' {a b c : R} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / c) / (b / c) = a / b := by
  have hbc : b / c ≠ 0 := by
    intro h0
    have h1 := congrArg (· * c) h0
    change (b / c) * c = 0 * c at h1
    rw [zero_mul', div_mul_cancel' hc] at h1
    exact hb h1
  have h1 : ((a / c) / (b / c)) * b = a := by
    have h2 : ((a / c) / (b / c)) * (b / c) = a / c := div_mul_cancel' hbc
    have h3 := congrArg (· * c) h2
    change (((a / c) / (b / c)) * (b / c)) * c = (a / c) * c at h3
    rw [mul_assoc', div_mul_cancel' hc, div_mul_cancel' hc] at h3
    exact h3
  have h4 := congrArg (· * F.inv b) h1
  change (((a / c) / (b / c)) * b) * F.inv b = a / b at h4
  rw [mul_assoc', mul_inv_cancel' hb, mul_one'] at h4
  exact h4

theorem add_div' (a b c : R) : (a + b) / c = a / c + b / c := right_distrib' a b (F.inv c)

theorem absR_le_of_le_of_neg_le' {a b : R} (h1 : a ≤ b) (h2 : -a ≤ b) : absR a ≤ b := by
  unfold absR
  by_cases h : 0 ≤ a
  · simp [h]; exact h1
  · simp [h]; exact h2

theorem absR_nonneg (x : R) : 0 ≤ absR x := by
  unfold absR
  by_cases h : 0 ≤ x
  · simp [h]
  · simp [h]
    cases F.le_total 0 x with
    | inl h0 => exact absurd h0 h
    | inr hx0 =>
      have h1 := neg_le_neg' hx0
      rw [neg_zero'] at h1
      exact h1

theorem absR_of_nonneg {x : R} (h : 0 ≤ x) : absR x = x := by
  unfold absR; simp [h]

theorem absR_of_nonpos {x : R} (h : x ≤ 0) : absR x = -x := by
  unfold absR
  by_cases h0 : 0 ≤ x
  · simp [h0]
    have hx : x = 0 := le_antisymm' h h0
    subst hx; exact neg_zero'.symm
  · simp [h0]

theorem le_absR_self (x : R) : x ≤ absR x := by
  unfold absR
  by_cases h : 0 ≤ x
  · simp [h]; exact le_refl' x
  · simp [h]
    cases F.le_total 0 x with
    | inl h0 => exact absurd h0 h
    | inr hx0 =>
      have hn : 0 ≤ -x := by
        have h1 := neg_le_neg' hx0; rw [neg_zero'] at h1; exact h1
      exact le_trans' hx0 hn

theorem neg_le_absR_self (x : R) : -x ≤ absR x := by
  unfold absR
  by_cases h : 0 ≤ x
  · simp [h]
    have hn : -x ≤ 0 := by
      have h1 := neg_le_neg' h; rw [neg_zero'] at h1; exact h1
    exact le_trans' hn h
  · simp [h]; exact le_refl' (-x)

theorem absR_le_iff {x y : R} : absR x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    constructor
    · have h1 := neg_le_neg' (le_trans' (neg_le_absR_self x) h)
      rw [neg_neg'] at h1; exact h1
    · exact le_trans' (le_absR_self x) h
  · rintro ⟨h1, h2⟩
    unfold absR
    by_cases h0 : 0 ≤ x
    · simp [h0]; exact h2
    · simp [h0]
      have h3 := neg_le_neg' h1
      rw [neg_neg'] at h3; exact h3

theorem absR_lt_iff {x y : R} : absR x < y ↔ -y < x ∧ x < y := by
  constructor
  · intro h
    constructor
    · have h1 : -x < y := lt_of_le_of_lt' (neg_le_absR_self x) h
      have h2 := add_lt_add_left' (add_lt_add_right' h1 (-y)) x
      have hl : x + (-x + -y) = -y := by rw [← add_assoc', add_right_neg', zero_add']
      have hr : x + (y + -y) = x := by rw [add_right_neg', add_zero']
      rw [hl, hr] at h2; exact h2
    · exact lt_of_le_of_lt' (le_absR_self x) h
  · rintro ⟨h1, h2⟩
    unfold absR
    by_cases h0 : 0 ≤ x
    · simp [h0]; exact h2
    · simp [h0]
      have h3 := add_lt_add_left' (add_lt_add_right' h1 (-x)) y
      have hl : y + (-y + -x) = -x := by rw [← add_assoc', add_right_neg', zero_add']
      have hr : y + (x + -x) = y := by rw [add_right_neg', add_zero']
      rw [hl, hr] at h3; exact h3

theorem absR_add_le (x y : R) : absR (x + y) ≤ absR x + absR y := by
  rw [absR_le_iff]
  constructor
  · rw [neg_add']
    have hx : -absR x ≤ x := (absR_le_iff.mp (le_refl' (absR x))).1
    have hy : -absR y ≤ y := (absR_le_iff.mp (le_refl' (absR y))).1
    exact add_le_add' hx hy
  · exact add_le_add' (le_absR_self x) (le_absR_self y)

theorem absR_neg (x : R) : absR (-x) = absR x := by
  apply le_antisymm'
  · rw [absR_le_iff]
    constructor
    · exact neg_le_neg' (le_absR_self x)
    · exact neg_le_absR_self x
  · rw [absR_le_iff]
    constructor
    · have h := (absR_le_iff.mp (le_refl' (absR (-x)))).2
      have h2 := neg_le_neg' h; rw [neg_neg'] at h2; exact h2
    · have h := (absR_le_iff.mp (le_refl' (absR (-x)))).1
      have h2 := neg_le_neg' h; rw [neg_neg', neg_neg'] at h2; exact h2

theorem absR_mul (x y : R) : absR (x * y) = absR x * absR y := by
  cases F.le_total 0 x with
  | inl hx =>
    cases F.le_total 0 y with
    | inl hy =>
      rw [absR_of_nonneg hx, absR_of_nonneg hy, absR_of_nonneg (mul_nonneg' hx hy)]
    | inr hy =>
      have hny : 0 ≤ -y := by have h := neg_le_neg' hy; rw [neg_zero'] at h; exact h
      have hxy : x * y ≤ 0 := by
        have h : 0 ≤ x * (-y) := mul_nonneg' hx hny
        rw [mul_neg'] at h
        have h2 := neg_le_neg' h; rw [neg_neg', neg_zero'] at h2; exact h2
      rw [absR_of_nonneg hx, absR_of_nonpos hy, absR_of_nonpos hxy, mul_neg']
  | inr hx =>
    have hnx : 0 ≤ -x := by have h := neg_le_neg' hx; rw [neg_zero'] at h; exact h
    cases F.le_total 0 y with
    | inl hy =>
      have hxy : x * y ≤ 0 := by
        have h : 0 ≤ (-x) * y := mul_nonneg' hnx hy
        rw [neg_mul'] at h
        have h2 := neg_le_neg' h; rw [neg_neg', neg_zero'] at h2; exact h2
      rw [absR_of_nonpos hx, absR_of_nonneg hy, absR_of_nonpos hxy, neg_mul']
    | inr hy =>
      have hny : 0 ≤ -y := by have h := neg_le_neg' hy; rw [neg_zero'] at h; exact h
      have hxy : 0 ≤ x * y := by
        have h : 0 ≤ (-x) * (-y) := mul_nonneg' hnx hny
        rw [neg_mul', mul_neg', neg_neg'] at h; exact h
      rw [absR_of_nonpos hx, absR_of_nonpos hy, absR_of_nonneg hxy, neg_mul', mul_neg', neg_neg']

theorem absR_div {x y : R} (hy : 0 < y) : absR (x / y) = absR x / y := by
  change absR (x * F.inv y) = absR x * F.inv y
  rw [absR_mul, absR_of_nonneg (le_of_lt' (inv_pos' hy))]

theorem le_maxR_left (x y : R) : x ≤ maxR x y := by
  unfold maxR; by_cases h : x ≤ y <;> simp [h, le_refl']

theorem le_maxR_right (x y : R) : y ≤ maxR x y := by
  unfold maxR; by_cases h : x ≤ y
  · simp [h, le_refl']
  · simp [h]
    cases F.le_total x y with
    | inl hxy => exact absurd hxy h
    | inr hyx => exact hyx

theorem maxR_le {x y z : R} (hx : x ≤ z) (hy : y ≤ z) : maxR x y ≤ z := by
  unfold maxR; by_cases h : x ≤ y <;> simp [h, hx, hy]

theorem minR_le_left (x y : R) : minR x y ≤ x := by
  unfold minR; by_cases h : x ≤ y
  · simp [h, le_refl']
  · simp [h]
    cases F.le_total x y with
    | inl hxy => exact absurd hxy h
    | inr hyx => exact hyx

theorem minR_le_right (x y : R) : minR x y ≤ y := by
  unfold minR; by_cases h : x ≤ y <;> simp [h, le_refl']

theorem le_minR {x y z : R} (hx : z ≤ x) (hy : z ≤ y) : z ≤ minR x y := by
  unfold minR; by_cases h : x ≤ y <;> simp [h, hx, hy]

theorem minR_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < minR x y := by
  unfold minR; by_cases h : x ≤ y <;> simp [h, hx, hy]

-- 2-term and 3-term AM-GM (zero sqrt!)
theorem am_gm_two' {x : R} (hx : 0 < x) : (1 + 1 : R) ≤ x + 1 / x := by
  have hsq : 0 ≤ (x - 1) * (x - 1) / x := div_nonneg' (sq_nonneg' (x - 1)) hx
  apply le_of_sub_nonneg'
  have hid : (x + 1 / x) - (1 + 1) = (x - 1) * (x - 1) / x := by
    have hmul : ((x + 1 / x) - (1 + 1)) * x = (x - 1) * (x - 1) := by
      rw [sub_mul', right_distrib', div_mul_cancel' (ne_of_gt' hx), right_distrib', one_mul']
      rw [sub_mul', mul_sub', mul_sub', mul_one', one_mul']
      simp only [sub_def', neg_add', neg_neg']
      rw [add_assoc' (x * x) 1 (-x + -x), add_comm' 1 (-x + -x), ← add_assoc' (x * x),
          ← add_assoc' (x * x) (-x) (-x), add_assoc' (x * x + -x) (-x) 1, mul_one']
    have h2 := congrArg (· * F.inv x) hmul
    change (((x + 1 / x) - (1 + 1)) * x) * F.inv x = (x - 1) * (x - 1) / x at h2
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hx), mul_one'] at h2
    exact h2
  rw [hid]
  exact hsq

theorem am_gm_three_prod_one' {a b c : R} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hprod : a * b * c = 1) : (1 + 1 + 1 : R) ≤ a + b + c := by
  have ordered : ∀ p q r : R, 0 < p → 0 < q → 0 < r → p * q * r = 1 → p ≤ q → q ≤ r →
      (1 + 1 + 1 : R) ≤ p + q + r := by
    intro p q r hp hq hr hpqr hpq hqr
    have hp1 : p ≤ 1 := by
      cases F.le_total p 1 with
      | inl h => exact h
      | inr h1p =>
        have h1q : 1 ≤ q := le_trans' h1p hpq
        have h1r : 1 ≤ r := le_trans' h1q hqr
        have hpqr_ge : p ≤ p * q * r := by
          have hqr1 : 1 ≤ q * r := by
            have := mul_le_mul_of_nonneg_right' h1q (le_of_lt' hr)
            rw [one_mul'] at this; exact le_trans' h1r this
          have := mul_le_mul_of_nonneg_left' hqr1 (le_of_lt' hp)
          rw [mul_one', ← mul_assoc'] at this; exact this
        rw [hpqr] at hpqr_ge; exact hpqr_ge
    have h1r : 1 ≤ r := by
      cases F.le_total 1 r with
      | inl h => exact h
      | inr hr1 =>
        have hq1 : q ≤ 1 := le_trans' hqr hr1
        have hpq1 : p * q ≤ 1 := by
          have := mul_le_mul_of_nonneg_right' hp1 (le_of_lt' hq)
          rw [one_mul'] at this; exact le_trans' this hq1
        have hpqr_le : p * q * r ≤ r := by
          have := mul_le_mul_of_nonneg_right' hpq1 (le_of_lt' hr)
          rw [one_mul'] at this; exact this
        rw [hpqr] at hpqr_le; exact hpqr_le
    have hpr : 0 ≤ (1 - p) * (r - 1) :=
      mul_nonneg' (sub_nonneg_of_le' hp1) (sub_nonneg_of_le' h1r)
    have hpr2 : 1 + p * r ≤ p + r := by
      apply le_of_sub_nonneg'
      have heq : (p + r) - (1 + p * r) = (1 - p) * (r - 1) := by
        rw [sub_mul', mul_sub', mul_sub', one_mul', mul_one']
        simp only [sub_def', neg_add', neg_neg']
        rw [add_comm' p r, add_assoc' r p (-1 + -(p * r)), add_comm' p (-1 + -(p * r)),
            ← add_assoc' r (-1 + -(p * r)) p, ← add_assoc' r (-1) (-(p * r)),
            add_assoc' (r + -1) (-(p * r)) p, mul_one']
      rw [heq]; exact hpr
    have hpr_eq : p * r = 1 / q := by
      have h1 : (p * r) * q = 1 := by rw [mul_assoc', mul_comm' r q, ← mul_assoc', hpqr]
      have h2 := congrArg (· * F.inv q) h1
      change ((p * r) * q) * F.inv q = 1 / q at h2
      rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hq), mul_one'] at h2
      exact h2
    rw [hpr_eq] at hpr2
    have hq2 := am_gm_two' hq
    have hsum := add_le_add' hpr2 hq2
    have hl : (1 + 1 / q) + (1 + 1) = (1 + 1 + 1) + 1 / q := by
      rw [add_comm' (1 : R) (1 / q), add_assoc' (1 / q) 1 (1 + 1),
          add_comm' (1 / q) (1 + (1 + 1)), add_assoc' 1 1 1]
    have hr' : (p + r) + (q + 1 / q) = (p + q + r) + 1 / q := by
      rw [← add_assoc', add_assoc' p r q, add_comm' r q, ← add_assoc' p q r]
    rw [hl, hr'] at hsum
    have hfin := add_le_add_right' hsum (-(1 / q))
    rw [add_assoc' (1 + 1 + 1) (1 / q) (-(1 / q)), add_right_neg', add_zero',
        add_assoc' (p + q + r) (1 / q) (-(1 / q)), add_right_neg', add_zero'] at hfin
    exact hfin
  cases F.le_total a b with
  | inl hab =>
    cases F.le_total b c with
    | inl hbc => exact ordered a b c ha hb hc hprod hab hbc
    | inr hcb =>
      cases F.le_total a c with
      | inl hac =>
        have hp : a * c * b = 1 := by rw [mul_assoc', mul_comm' c b, ← mul_assoc', hprod]
        have h := ordered a c b ha hc hb hp hac hcb
        rw [add_assoc' a c b, add_comm' c b, ← add_assoc'] at h; exact h
      | inr hca =>
        have hp2 : c * a * b = 1 := by rw [mul_assoc', mul_comm' c (a * b), hprod]
        have h := ordered c a b hc ha hb hp2 hca hab
        rw [add_assoc' c a b, add_comm' c (a + b)] at h; exact h
  | inr hba =>
    cases F.le_total a c with
    | inl hac =>
      have hp : b * a * c = 1 := by rw [mul_comm' b a, hprod]
      have h := ordered b a c hb ha hc hp hba hac
      rw [add_comm' b a] at h; exact h
    | inr hca =>
      cases F.le_total b c with
      | inl hbc =>
        have hp : b * c * a = 1 := by rw [mul_comm' (b * c) a, ← mul_assoc', hprod]
        have h := ordered b c a hb hc ha hp hbc hca
        rw [add_comm' (b + c) a, ← add_assoc'] at h; exact h
      | inr hcb =>
        have hp : c * b * a = 1 := by rw [mul_assoc', mul_comm' b a, mul_comm' c (a * b), hprod]
        have h := ordered c b a hc hb ha hp hcb hba
        rw [add_assoc' c b a, add_comm' c (b + a), add_comm' b a] at h; exact h

theorem am_gm_three' {x y : R} (hx : 0 < x) (hy : 0 < y) :
    (1 + 1 + 1 : R) ≤ x + y + 1 / (x * y) := by
  have hxy : 0 < x * y := mul_pos' hx hy
  have hp : x * y * (1 / (x * y)) = 1 := by
    rw [mul_comm', div_mul_cancel' (ne_of_gt' hxy)]
  exact am_gm_three_prod_one' hx hy (div_pos' zero_lt_one' hxy) hp

theorem powR_pos' {x : R} (hx : 0 < x) (n : Nat) : 0 < powR x n := by
  induction n with
  | zero => exact zero_lt_one'
  | succ k ih => exact mul_pos' ih hx

theorem powR_mul_inv' {x : R} (hx : x ≠ 0) (n : Nat) : powR x n * powR (1 / x) n = 1 := by
  induction n with
  | zero => exact one_mul' 1
  | succ k ih =>
    rw [powR, powR, swap4' (powR x k) x (powR (1 / x) k) (1 / x), ih, one_mul',
        mul_div_cancel' hx]

theorem bernoulli_ge' {t : R} (ht : 0 ≤ t) (n : Nat) : 1 + ofNatR n * t ≤ powR (1 + t) n := by
  induction n with
  | zero =>
    rw [ofNatR_zero, zero_mul', add_zero', powR]; exact le_refl' 1
  | succ k ih =>
    rw [ofNatR_succ, powR]
    have h1t : 0 ≤ 1 + t := add_nonneg' (le_of_lt' zero_lt_one') ht
    have h1 := mul_le_mul_of_nonneg_right' ih h1t
    have h2 : 1 + (ofNatR k + 1) * t ≤ (1 + ofNatR k * t) * (1 + t) := by
      apply le_of_sub_nonneg'
      have heq : (1 + ofNatR k * t) * (1 + t) - (1 + (ofNatR k + 1) * t) = ofNatR k * (t * t) := by
        rw [right_distrib', left_distrib', left_distrib', one_mul', mul_one', right_distrib', one_mul']
        simp only [sub_def', neg_add']
        rw [mul_assoc' (ofNatR k) t t]
        have hr1 : (1 + t) + (ofNatR k * t + ofNatR k * (t * t)) =
            (1 + (ofNatR k * t + t)) + ofNatR k * (t * t) := by
          rw [add_assoc' 1 t, ← add_assoc' t (ofNatR k * t), add_comm' t (ofNatR k * t), ← add_assoc']
        rw [hr1, add_comm' (1 + (ofNatR k * t + t)) (ofNatR k * (t * t)), add_assoc',
            ← neg_add' (ofNatR k * t) t, ← neg_add' 1 (ofNatR k * t + t), add_right_neg', add_zero']
      rw [heq]
      exact mul_nonneg' (ofNatR_nonneg k) (sq_nonneg' t)
    exact le_trans' h2 h1

theorem archimedean_geom' {θ : R} (h0 : 0 < θ) (h1 : θ < 1) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, powR θ N < ε := by
  intro ε hε
  have ht : 0 < (1 - θ) / θ := div_pos' (sub_pos_of_lt' h1) h0
  have h1t : 1 + (1 - θ) / θ = 1 / θ := by
    have hne := ne_of_gt' h0
    have hmul : (1 + (1 - θ) / θ) * θ = 1 := by
      rw [right_distrib', one_mul', div_mul_cancel' hne, add_comm' θ (1 - θ),
          sub_def', add_assoc', add_left_neg', add_zero']
    have h2 := congrArg (· * F.inv θ) hmul
    change ((1 + (1 - θ) / θ) * θ) * F.inv θ = 1 / θ at h2
    rw [mul_assoc', mul_inv_cancel' hne, mul_one'] at h2
    exact h2
  rcases F.ofNat_arch ((1 / ε) / ((1 - θ) / θ)) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have hN' : (1 / ε) / ((1 - θ) / θ) < ofNatR N := hN
  have hNt : 1 / ε < ofNatR N * ((1 - θ) / θ) := (div_lt_iff' ht).mp hN'
  have hNt1 : 1 / ε < 1 + ofNatR N * ((1 - θ) / θ) := by
    have h := add_lt_add_right' zero_lt_one' (ofNatR N * ((1 - θ) / θ))
    rw [zero_add'] at h
    exact lt_trans' hNt h
  have hbern := bernoulli_ge' (le_of_lt' ht) N
  rw [h1t] at hbern
  have hpow : 1 / ε < powR (1 / θ) N := lt_of_lt_of_le' hNt1 hbern
  have hprod := powR_mul_inv' (ne_of_gt' h0) N
  have hpow_pos := powR_pos' h0 N
  have hmul := mul_lt_mul_of_pos_left' hpow hpow_pos
  rw [hprod] at hmul
  have hmul2 := mul_lt_mul_of_pos_right' hmul hε
  rw [one_mul', mul_assoc', div_mul_cancel' (ne_of_gt' hε), mul_one'] at hmul2
  exact hmul2

theorem powR_le_powR_of_le' {θ : R} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    powR θ n ≤ powR θ m := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm; exact le_refl' 1
  | succ k ih =>
    cases Nat.eq_or_lt_of_le hmn with
    | inl heq => subst heq; exact le_refl' _
    | inr hlt =>
      have hmk : m ≤ k := Nat.le_of_lt_succ hlt
      have hstep : powR θ (k + 1) ≤ powR θ k := by
        rw [powR]
        have h := mul_le_mul_of_nonneg_left' h1 (powR_nonneg h0 k)
        rw [mul_one'] at h; exact h
      exact le_trans' hstep (ih hmk)

def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => f (iterNat f k n)

theorem telescoping_eventually_good {E : Nat → R} {E0 δ : R} {step : Nat → Nat} {Good : Nat → Prop}
    (hδ : 0 < δ) (hlb : ∀ n, E0 ≤ E n)
    (hdrop : ∀ n, ¬ Good n → E (step n) ≤ E n - δ) (n0 : Nat) :
    ∃ k : Nat, Good (iterNat step k n0) := by
  by_cases hex : ∃ k : Nat, Good (iterNat step k n0)
  · exact hex
  · exfalso
    have hall : ∀ k, ¬ Good (iterNat step k n0) := fun k hk => hex ⟨k, hk⟩
    have hdec : ∀ k, E (iterNat step k n0) ≤ E n0 - ofNatR k * δ := by
      intro k
      induction k with
      | zero => rw [iterNat, ofNatR_zero, zero_mul', sub_zero']; exact le_refl' _
      | succ j ih =>
        rw [iterNat, ofNatR_succ, right_distrib', one_mul']
        have h1 := hdrop (iterNat step j n0) (hall j)
        have h2 := add_le_add_right' ih (-δ)
        have h3 : (E n0 - ofNatR j * δ) + -δ = E n0 - (ofNatR j * δ + δ) := by
          simp only [sub_def', neg_add', add_assoc']
        rw [h3] at h2
        exact le_trans' h1 h2
    rcases F.ofNat_arch ((E n0 - E0) / δ) with ⟨K, hK⟩
    have hK' : (E n0 - E0) / δ < ofNatR K := hK
    have hK2 : E n0 - E0 < ofNatR K * δ := (div_lt_iff' hδ).mp hK'
    have hlt : E n0 - ofNatR K * δ < E0 := by
      apply lt_of_sub_pos'
      have heq : E0 - (E n0 - ofNatR K * δ) = ofNatR K * δ - (E n0 - E0) := by
        simp only [sub_def', neg_add', neg_neg']
        rw [add_comm' E0 (-E n0 + ofNatR K * δ), add_assoc' (-E n0) (ofNatR K * δ) E0,
            add_comm' (ofNatR K * δ) E0, ← add_assoc' (-E n0) E0 (ofNatR K * δ),
            add_comm' (-E n0 + E0) (ofNatR K * δ)]
      rw [heq]; exact sub_pos_of_lt' hK2
    exact not_le_of_lt' (lt_of_le_of_lt' (hdec K) hlt) (hlb (iterNat step K n0))

theorem le_minR_iff {a b c : R} : c ≤ minR a b ↔ c ≤ a ∧ c ≤ b := by
  unfold minR
  by_cases h : a ≤ b
  · simp only [ite_true, h]; exact ⟨fun hc => ⟨hc, le_trans' hc h⟩, fun ⟨hc, _⟩ => hc⟩
  · simp only [ite_false, h]
    have hba : b ≤ a := by
      cases F.le_total a b with
      | inl hab => exact absurd hab h
      | inr hba => exact hba
    exact ⟨fun hc => ⟨le_trans' hc hba, hc⟩, fun ⟨_, hc⟩ => hc⟩

theorem lt_minR_iff {a b c : R} : c < minR a b ↔ c < a ∧ c < b := by
  unfold minR
  by_cases h : a ≤ b
  · simp only [ite_true, h]; exact ⟨fun hc => ⟨hc, lt_of_lt_of_le' hc h⟩, fun ⟨hc, _⟩ => hc⟩
  · simp only [ite_false, h]
    have hba : b ≤ a := by
      cases F.le_total a b with
      | inl hab => exact absurd hab h
      | inr hba => exact hba
    exact ⟨fun hc => ⟨lt_of_lt_of_le' hc hba, hc⟩, fun ⟨_, hc⟩ => hc⟩

theorem minR_eq_right {a b : R} (h : b ≤ a) : minR a b = b := by
  unfold minR
  by_cases hab : a ≤ b
  · simp [hab]; exact le_antisymm' hab h
  · simp [hab]

theorem sub_nonpos_of_le' {a b : R} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := add_le_add_right' h (-b)
  rw [add_right_neg'] at h1; exact h1

theorem sub_neg_of_lt' {a b : R} (h : a < b) : a - b < 0 := by
  have h1 := add_lt_add_right' h (-b)
  rw [add_right_neg'] at h1; exact h1

theorem div_one' (a : R) : a / 1 = a := by
  have h1 : F.inv (1 : R) = 1 := by
    have h := mul_inv_cancel' (ne_of_gt' (zero_lt_one' (R := R)))
    rw [one_mul'] at h; exact h
  show a * F.inv 1 = a
  rw [h1, mul_one']

theorem powR_pos {a : R} (ha : 0 < a) (n : Nat) : 0 < powR a n := powR_pos' ha n

end FieldHelpers


section MonotoneConvergence

attribute [local instance] Classical.propDecidable
variable {R : Type} [F : RealField R]

theorem mul_div_assoc' (a b c : R) : a * (b / c) = (a * b) / c := (mul_assoc' a b (F.inv c)).symm
theorem div_mul_eq_mul_div' (a b c : R) : (a / b) * c = (a * c) / b := by
  change (a * F.inv b) * c = (a * c) * F.inv b
  rw [mul_assoc', mul_comm' (F.inv b) c, ← mul_assoc']
theorem min_le_left' (a b : R) : minR a b ≤ a := by
  unfold minR; split
  · exact le_refl' a
  · rename_i h; cases F.le_total a b with | inl h1 => exact absurd h1 h | inr h2 => exact h2
theorem min_le_right' (a b : R) : minR a b ≤ b := by
  unfold minR; split
  · rename_i h; exact h
  · exact le_refl' b
theorem lt_min' {a b c : R} (h1 : a < b) (h2 : a < c) : a < minR b c := by
  unfold minR; split <;> assumption
theorem le_min' {a b c : R} (h1 : a ≤ b) (h2 : a ≤ c) : a ≤ minR b c := by
  unfold minR; split <;> assumption
theorem le_max_left' (a b : R) : a ≤ maxR a b := by
  unfold maxR; split
  · rename_i h; exact h
  · exact le_refl' a
theorem le_max_right' (a b : R) : b ≤ maxR a b := by
  unfold maxR; split
  · exact le_refl' b
  · rename_i h; cases F.le_total a b with | inl h1 => exact absurd h1 h | inr h2 => exact h2
theorem max_le' {a b c : R} (h1 : a ≤ c) (h2 : b ≤ c) : maxR a b ≤ c := by
  unfold maxR; split <;> assumption
theorem max_lt' {a b c : R} (h1 : a < c) (h2 : b < c) : maxR a b < c := by
  unfold maxR; split <;> assumption
theorem maxR_comm' (a b : R) : maxR a b = maxR b a :=
  le_antisymm' (max_le' (le_max_right' b a) (le_max_left' b a))
    (max_le' (le_max_right' a b) (le_max_left' a b))
theorem minR_comm' (a b : R) : minR a b = minR b a :=
  le_antisymm' (le_min' (min_le_right' a b) (min_le_left' a b))
    (le_min' (min_le_right' b a) (min_le_left' b a))
theorem absR_of_pos' {a : R} (ha : 0 < a) : absR a = a := by
  unfold absR; simp [le_of_lt' ha]
theorem add_lt_add_of_le_of_lt' {a b c d : R} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt' (add_le_add_right' h1 c) (add_lt_add_left' h2 b)
theorem le_div_iff_mul_le' {a b c : R} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' hc)
    rw [div_mul_cancel' (ne_of_gt' hc)] at h1; exact h1
  · intro h
    have h1 := div_le_div_of_nonneg_right' h hc
    rw [← mul_div_assoc', div_self' (ne_of_gt' hc), mul_one'] at h1; exact h1
theorem div_le_iff_le_mul' {a b c : R} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' hb)
    rw [div_mul_cancel' (ne_of_gt' hb)] at h1; exact h1
  · intro h
    have h1 := div_le_div_of_nonneg_right' h hb
    rw [← mul_div_assoc', div_self' (ne_of_gt' hb), mul_one'] at h1; exact h1
theorem div_lt_div_of_pos_right' {a b c : R} (h : a < b) (hc : 0 < c) : a / c < b / c := by
  have hinv : 0 < F.inv c := inv_pos' hc
  exact mul_lt_mul_of_pos_right' h hinv
theorem absR_zero' : absR (0 : R) = 0 := by
  unfold absR; split
  · rfl
  · rename_i h; exact absurd (le_refl' 0) h
theorem absR_neg' (a : R) : absR (-a) = absR a := by
  unfold absR
  cases F.le_total 0 a with
  | inl ha =>
    have hna : -a ≤ 0 := by have h := neg_le_neg' ha; rw [neg_zero'] at h; exact h
    split
    · rename_i h0
      have h1 : 0 = -a := le_antisymm' h0 hna
      have ha0 : a = 0 := by
        have h2 := congrArg (-·) h1; change -(0 : R) = -(-a) at h2; rw [neg_neg', neg_zero'] at h2; exact h2.symm
      rw [ha0, neg_zero']; split
      · rfl
      · rename_i hn; exact absurd (le_refl' 0) hn
    · rw [neg_neg']; split
      · rfl
      · rename_i hn; exact absurd ha hn
  | inr ha =>
    have hna : 0 ≤ -a := by have h := neg_le_neg' ha; rw [neg_zero'] at h; exact h
    split
    · split
      · rename_i _ h0; have ha0 := le_antisymm' ha h0; rw [ha0, neg_zero']
      · rfl
    · rename_i h; exact absurd hna h
theorem le_abs_self' (a : R) : a ≤ absR a := by
  unfold absR
  split
  · exact le_refl' a
  · rename_i h
    have ha : a ≤ 0 := by cases F.le_total 0 a with | inl h1 => exact absurd h1 h | inr h2 => exact h2
    have hna : 0 ≤ -a := by have h1 := neg_le_neg' ha; rw [neg_zero'] at h1; exact h1
    exact le_trans' ha hna
theorem neg_le_abs_self' (a : R) : -a ≤ absR a := by
  rw [← absR_neg' a]; exact le_abs_self' (-a)
theorem ofNatR_pos' {n : Nat} (hn : 0 < n) : (0 : R) < ofNatR n := by
  cases n with
  | zero => omega
  | succ k =>
    show (0 : R) < ofNatR k + 1
    exact add_pos_of_nonneg_of_pos' (ofNatR_nonneg k) zero_lt_one'
theorem sub_div' (a b c : R) : (a - b) / c = a / c - b / c := by
  change (a - b) * F.inv c = a * F.inv c - b * F.inv c
  exact sub_mul' a b (F.inv c)
theorem neg_div' (a b : R) : (-a) / b = -(a / b) := by
  change (-a) * F.inv b = -(a * F.inv b)
  exact neg_mul' a (F.inv b)
theorem add_pos_of_nonneg_of_nonneg' {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
  add_nonneg' ha hb
theorem not_lt_of_ge' {a b : R} (h : b ≤ a) : ¬ (a < b) := fun hlt => not_le_of_lt' hlt h
theorem mul_div_cancel_right' {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * F.inv b = a; rw [mul_assoc', mul_inv_cancel' hb, mul_one']
theorem absR_nonneg' (a : R) : 0 ≤ absR a := by
  unfold absR; split
  · assumption
  · rename_i h
    have ha : a ≤ 0 := by cases F.le_total 0 a with | inl h1 => exact absurd h1 h | inr h2 => exact h2
    have h1 := neg_le_neg' ha; rw [neg_zero'] at h1; exact h1
theorem absR_of_nonneg' {a : R} (ha : 0 ≤ a) : absR a = a := by
  unfold absR; split; rfl; rename_i h; exact absurd ha h
theorem absR_add_le' (a b : R) : absR (a + b) ≤ absR a + absR b := by
  unfold absR; split
  · exact add_le_add' (le_abs_self' a) (le_abs_self' b)
  · rw [neg_add']; exact add_le_add' (neg_le_abs_self' a) (neg_le_abs_self' b)
theorem absR_mul' (a b : R) : absR (a * b) = absR a * absR b := by
  cases F.le_total 0 a with
  | inl ha =>
    rw [absR_of_nonneg' ha]
    cases F.le_total 0 b with
    | inl hb => rw [absR_of_nonneg' hb, absR_of_nonneg' (mul_nonneg' ha hb)]
    | inr hb =>
      have hnb : 0 ≤ -b := by have h := neg_le_neg' hb; rw [neg_zero'] at h; exact h
      have h1 : absR b = -b := by rw [← absR_neg' b, absR_of_nonneg' hnb]
      rw [h1, ← absR_neg' (a * b), ← mul_neg', absR_of_nonneg' (mul_nonneg' ha hnb)]
  | inr ha =>
    have hna : 0 ≤ -a := by have h := neg_le_neg' ha; rw [neg_zero'] at h; exact h
    have h1 : absR a = -a := by rw [← absR_neg' a, absR_of_nonneg' hna]
    rw [h1]
    cases F.le_total 0 b with
    | inl hb =>
      rw [absR_of_nonneg' hb, ← absR_neg' (a * b), ← neg_mul', absR_of_nonneg' (mul_nonneg' hna hb)]
    | inr hb =>
      have hnb : 0 ≤ -b := by have h := neg_le_neg' hb; rw [neg_zero'] at h; exact h
      have h2 : absR b = -b := by rw [← absR_neg' b, absR_of_nonneg' hnb]
      have hprod : a * b = (-a) * (-b) := by rw [neg_mul', mul_neg', neg_neg']
      rw [h2, hprod, absR_of_nonneg' (mul_nonneg' hna hnb)]
theorem add_lt_add_of_lt_of_le' {a b c d : R} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le' (add_lt_add_right' h1 c) (add_le_add_left' h2 b)

theorem monotone_inc_converges {a : Nat → R} {M : R}
    (hinc : ∀ n, a n ≤ a (n + 1)) (hub : ∀ n, a n ≤ M) :
    ∃ L : R, (∀ n, a n ≤ L) ∧ L ≤ M ∧
      ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → L - ε < a n := by
  have hmono : ∀ i j, i ≤ j → a i ≤ a j := by
    intro i j hij
    induction hij with
    | refl => exact le_refl' _
    | step _ ih => exact le_trans' ih (hinc _)
  let P : R → Prop := fun x => ∃ n, a n = x
  have hne : ∃ x, P x := ⟨a 0, 0, rfl⟩
  have hbd : ∃ B, ∀ x, P x → x ≤ B := ⟨M, fun x ⟨n, hn⟩ => by rw [← hn]; exact hub n⟩
  rcases F.exists_lub P hne hbd with ⟨L, hL_ub, hL_lub⟩
  refine ⟨L, fun n => hL_ub (a n) ⟨n, rfl⟩, hL_lub M (fun x ⟨n, hn⟩ => by rw [← hn]; exact hub n), ?_⟩
  intro ε hε
  have hnot : ¬ (∀ n, a n ≤ L - ε) := by
    intro hall
    have hle : L ≤ L - ε := hL_lub (L - ε) (fun x ⟨n, hn⟩ => by rw [← hn]; exact hall n)
    have hlt : L - ε < L := by
      have h1 := add_lt_add_left' hε (L - ε)
      have hL : (L - ε) + 0 = L - ε := add_zero' _
      have hR : (L - ε) + ε = L := by rw [sub_def', add_assoc', add_left_neg', add_zero']
      rw [hL, hR] at h1
      exact h1
    exact not_le_of_lt' hlt hle
  have hex : ∃ N, ¬ (a N ≤ L - ε) := Classical.byContradiction fun h => hnot fun n =>
    Classical.byContradiction fun h1 => h ⟨n, h1⟩
  rcases hex with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hlt : L - ε < a N := by
    cases lt_or_ge' (L - ε) (a N) with
    | inl h => exact h
    | inr hle => exact absurd hle hN
  exact lt_of_lt_of_le' hlt (hmono N n hn)

theorem monotone_dec_converges {b : Nat → R} {m : R}
    (hdec : ∀ n, b (n + 1) ≤ b n) (hlb : ∀ n, m ≤ b n) :
    ∃ L : R, (∀ n, L ≤ b n) ∧ m ≤ L ∧
      ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → b n < L + ε := by
  let a : Nat → R := fun n => -(b n)
  have hinc : ∀ n, a n ≤ a (n + 1) := fun n => neg_le_neg' (hdec n)
  have hub : ∀ n, a n ≤ -m := fun n => neg_le_neg' (hlb n)
  rcases monotone_inc_converges hinc hub with ⟨L', hL'_ub, hL'_le, hconv⟩
  refine ⟨-L', fun n => ?_, ?_, ?_⟩
  · have h := neg_le_neg' (hL'_ub n); rw [neg_neg'] at h; exact h
  · have h := neg_le_neg' hL'_le; rw [neg_neg'] at h; exact h
  · intro ε hε
    rcases hconv ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have hneg : ∀ x y : R, x < y → -y < -x := by
      intro x y hxy
      have h := add_lt_add_right' hxy (-x + -y)
      have hL : x + (-x + -y) = -y := by rw [← add_assoc', add_right_neg', zero_add']
      have hR : y + (-x + -y) = -x := by
        rw [add_comm' (-x) (-y), ← add_assoc', add_right_neg', zero_add']
      rw [hL, hR] at h; exact h
    have h5 := hneg _ _ h1
    rw [neg_neg'] at h5
    have hid : -(L' - ε) = -L' + ε := by rw [sub_def', neg_add', neg_neg']
    rw [hid] at h5
    exact h5

end MonotoneConvergence

/-! ## Section 4: Zero Equilibrium (`zbar = 0`) -/

section ZeroEquilibrium

attribute [local instance] Classical.propDecidable
variable {R : Type} [F : RealField R]

/-- Define the rational recurrence sequence from two initial values. -/
def mkOrbit (α β γ A B C x0 x1 : R) : Nat → R
  | 0 => x0
  | 1 => x1
  | n + 2 =>
    let x_prev := mkOrbit α β γ A B C x0 x1 (n + 1)
    let x_prev2 := mkOrbit α β γ A B C x0 x1 n
    (α + β * x_prev + γ * x_prev2) / (A + B * x_prev + C * x_prev2)

theorem mkOrbit_rec (α β γ A B C x0 x1 : R) (n : Nat) :
    mkOrbit α β γ A B C x0 x1 (n + 2) =
      (α + β * mkOrbit α β γ A B C x0 x1 (n + 1) + γ * mkOrbit α β γ A B C x0 x1 n) /
      (A + B * mkOrbit α β γ A B C x0 x1 (n + 1) + C * mkOrbit α β γ A B C x0 x1 n) := rfl

/-- Helper: if `0 < A` and `0 ≤ M`, `0 ≤ ρ < 1`, and `∀ k, a (k + 1) ≤ ρ * a k`, then `a k → 0`. -/
theorem geom_to_zero {a : Nat → R} {ρ : R}
    (ha_nn : ∀ n, 0 ≤ a n) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hstep : ∀ k, a (k + 1) ≤ ρ * a k) :
    ∀ ε : R, 0 < ε → ∃ K : Nat, ∀ k : Nat, K ≤ k → a k < ε := by
  have hpow : ∀ k, a k ≤ powR ρ k * a 0 := by
    intro k
    induction k with
    | zero => simp only [powR, one_mul']; exact le_refl' _
    | succ k ih =>
      have h1 := hstep k
      have h2 := mul_le_mul_of_nonneg_left' ih hρ_nn
      have h3 : ρ * (powR ρ k * a 0) = (powR ρ k * ρ) * a 0 := by
        rw [← mul_assoc', mul_comm' ρ (powR ρ k)]
      rw [h3] at h2
      exact le_trans' h1 h2
  intro ε hε
  cases lt_or_ge' (0 : R) (a 0) with
  | inr ha0_le =>
    have ha0 : a 0 = 0 := le_antisymm' ha0_le (ha_nn 0)
    refine ⟨0, fun k _ => ?_⟩
    have h1 := hpow k; rw [ha0, mul_zero'] at h1
    exact lt_of_le_of_lt' h1 hε
  | inl ha0_pos =>
    have hρ_le : ρ ≤ 1 := le_of_lt' hρ_lt
    -- Use `powR_lt_eps` from FieldHelpers? Let's prove directly via Bernoulli!
    have h1mρ : 0 < 1 - ρ := sub_pos_of_lt' hρ_lt
    -- 1 / ρ > 1 if ρ > 0; if ρ = 0, immediate at k = 1!
    cases lt_or_ge' (0 : R) ρ with
    | inr hρ0_le =>
      have hρ0 : ρ = 0 := le_antisymm' hρ0_le hρ_nn
      refine ⟨1, fun k hk => ?_⟩
      cases k with
      | zero => omega
      | succ k' =>
        have h1 := hstep k'; rw [hρ0, zero_mul'] at h1
        exact lt_of_le_of_lt' h1 hε
    | inl hρ_pos =>
      let t := (1 - ρ) / ρ
      have ht_pos : 0 < t := div_pos' h1mρ hρ_pos
      have h1pt : 1 + t = 1 / ρ := by
        have hρ_ne : ρ ≠ 0 := ne_of_gt' hρ_pos
        have h1 : (1 + t) * ρ = 1 := by
          rw [right_distrib', one_mul', div_mul_cancel' hρ_ne, sub_def', add_comm' ρ (1 + -ρ),
              add_assoc', add_left_neg', add_zero']
        have h2 := congrArg (· / ρ) h1
        change (1 + t) * ρ / ρ = 1 / ρ at h2
        rw [← mul_div_assoc', div_self' hρ_ne, mul_one'] at h2
        exact h2
      -- Find N with a 0 / ε < ofNatR N * t
      rcases F.ofNat_arch ((a 0 / ε) / t) with ⟨N, hN⟩
      have hN' : a 0 / ε < ofNatR N * t := by
        have h1 := mul_lt_mul_of_pos_right' hN ht_pos
        rw [div_mul_cancel' (ne_of_gt' ht_pos)] at h1
        exact h1
      refine ⟨N, fun k hk => ?_⟩
      have hbern : 1 + ofNatR k * t ≤ powR (1 + t) k := by
        clear hpow hN hN' hk
        induction k with
        | zero =>
          show 1 + 0 * t ≤ 1
          rw [zero_mul', add_zero']; exact le_refl' 1
        | succ m ih =>
          have h1 : powR (1 + t) (m + 1) = powR (1 + t) m * (1 + t) := rfl
          rw [h1]
          have h1pt_nn : 0 ≤ 1 + t := le_of_lt' (add_pos' zero_lt_one' ht_pos)
          have h2 := mul_le_mul_of_nonneg_right' ih h1pt_nn
          have h3 : (1 + ofNatR m * t) * (1 + t) =
              1 + (ofNatR m + 1) * t + ofNatR m * (t * t) := by
            rw [left_distrib', mul_one', right_distrib', one_mul', right_distrib', one_mul',
                mul_assoc' (ofNatR m) t t]
            rw [add_assoc' 1 (ofNatR m * t) (t + ofNatR m * (t * t)),
                ← add_assoc' (ofNatR m * t) t (ofNatR m * (t * t)),
                ← add_assoc' 1 (ofNatR m * t + t) (ofNatR m * (t * t))]
          have hmt2 : 0 ≤ ofNatR m * (t * t) :=
            mul_nonneg' (ofNatR_nonneg m) (mul_nonneg' (le_of_lt' ht_pos) (le_of_lt' ht_pos))
          have h4 : 1 + (ofNatR m + 1) * t ≤ (1 + ofNatR m * t) * (1 + t) := by
            rw [h3]
            have h := add_le_add_left' hmt2 (1 + (ofNatR m + 1) * t)
            rw [add_zero'] at h; exact h
          exact le_trans' h4 h2
      have hpow_inv : powR ρ k * powR (1 + t) k = 1 := by
        clear hpow hN hN' hk hbern
        induction k with
        | zero => simp only [powR, one_mul']
        | succ m ih =>
          show (powR ρ m * ρ) * (powR (1 + t) m * (1 + t)) = 1
          have hmul : (powR ρ m * ρ) * (powR (1 + t) m * (1 + t)) =
              (powR ρ m * powR (1 + t) m) * (ρ * (1 + t)) := by
            rw [mul_assoc', ← mul_assoc' ρ (powR (1 + t) m) (1 + t),
                mul_comm' ρ (powR (1 + t) m), mul_assoc' (powR (1 + t) m) ρ (1 + t), ← mul_assoc']
          rw [hmul, ih, one_mul', h1pt, mul_div_cancel' (ne_of_gt' hρ_pos)]
      have hofNat_le : ofNatR (R := R) N ≤ ofNatR k := by
        clear hbern hpow_inv
        induction hk with
        | refl => exact le_refl' _
        | @step m _ ih =>
          have h1 : ofNatR (R := R) m ≤ ofNatR m + 1 := by
            have h := add_le_add_left' (le_of_lt' zero_lt_one') (ofNatR (R := R) m)
            rw [add_zero'] at h; exact h
          exact le_trans' ih h1
      have hlt_den : a 0 / ε < powR (1 + t) k := by
        have h1 : ofNatR N * t ≤ ofNatR k * t := mul_le_mul_of_nonneg_right' hofNat_le (le_of_lt' ht_pos)
        have h2 : ofNatR k * t < 1 + ofNatR k * t := by
          have h := add_lt_add_right' zero_lt_one' (ofNatR k * t); rw [zero_add'] at h; exact h
        exact lt_of_lt_of_le' (lt_of_lt_of_le' hN' h1) (le_trans' (le_of_lt' h2) hbern)
      have hpow_pos : 0 < powR (1 + t) k :=
        lt_trans' (div_pos' ha0_pos hε) hlt_den
      have hpow_ρ_lt : powR ρ k < ε / a 0 := by
        have h1 := mul_lt_mul_of_pos_left' hlt_den (powR_pos' hρ_pos k)
        rw [hpow_inv] at h1
        have h2 := mul_lt_mul_of_pos_right' h1 (div_pos' hε ha0_pos)
        rw [one_mul'] at h2
        have hR : powR ρ k * (a 0 / ε) * (ε / a 0) = powR ρ k := by
          rw [mul_assoc', mul_div_assoc', div_mul_cancel' (ne_of_gt' hε),
              div_self' (ne_of_gt' ha0_pos), mul_one']
        rw [hR] at h2
        exact h2
      have h3 := mul_lt_mul_of_pos_right' hpow_ρ_lt ha0_pos
      rw [div_mul_cancel' (ne_of_gt' ha0_pos)] at h3
      exact lt_of_le_of_lt' (hpow k) h3

theorem conj4_zero_eq
    {α β γ A B C : R}
    (hα : α = 0) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C)
    (hlas : ∃ δ : R, 0 < δ ∧
      ∀ w : Nat → R,
        0 < w 0 → 0 < w 1 →
        absR (w 0 - 0) < δ → absR (w 1 - 0) < δ →
        (∀ n, w (n + 2) = (α + β * w (n + 1) + γ * w n) / (A + B * w (n + 1) + C * w n)) →
        ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (w n - 0) < ε) :
    ∀ z : Nat → R,
      (∀ n, 0 < z n) →
      (∀ n, z (n + 2) = (α + β * z (n + 1) + γ * z n) / (A + B * z (n + 1) + C * z n)) →
      ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (z n - 0) < ε := by
  -- Step 1: Extract β + γ ≤ A from local attractivity at 0
  have hbg_le : β + γ ≤ A := by
    cases le_or_gt' (β + γ) A with
    | inl h => exact h
    | inr hgt =>
      rcases hlas with ⟨δ, hδ_pos, hδ⟩
      have hBC_pos : 0 < B + C := add_pos_of_nonneg_of_pos' hB hC
      let zeq := (β + γ - A) / (B + C)
      have hzeq_pos : 0 < zeq := div_pos' (sub_pos_of_lt' hgt) hBC_pos
      have h2pos : (0 : R) < 1 + 1 := add_pos' zero_lt_one' zero_lt_one'
      let s := minR (δ / (1 + 1)) (zeq / (1 + 1))
      have hs_pos : 0 < s := lt_min' (div_pos' hδ_pos h2pos) (div_pos' hzeq_pos h2pos)
      have hs_lt_δ : s < δ := by
        have h1 : s ≤ δ / (1 + 1) := min_le_left' _ _
        have h2 : δ / (1 + 1) < δ := by
          have h := mul_lt_mul_of_pos_left' (add_lt_add_left' zero_lt_one' (1 : R)) (div_pos' hδ_pos h2pos)
          rw [add_zero', mul_one', mul_comm' (δ / (1 + 1)) (1 + 1), mul_div_cancel' (ne_of_gt' h2pos)] at h
          exact h
        exact lt_of_le_of_lt' h1 h2
      let w := mkOrbit α β γ A B C s s
      have hw_rec : ∀ n, w (n + 2) = (α + β * w (n + 1) + γ * w n) / (A + B * w (n + 1) + C * w n) :=
        mkOrbit_rec α β γ A B C s s
      have hw_pos : ∀ n, 0 < w n := by
        intro n
        have hpair : ∀ k, 0 < w k ∧ 0 < w (k + 1) := by
          intro k
          induction k with
          | zero => exact ⟨hs_pos, hs_pos⟩
          | succ k ih =>
            refine ⟨ih.2, ?_⟩
            rw [hw_rec k, hα, zero_add']
            have hden : 0 < A + B * w (k + 1) + C * w k :=
              add_pos' (add_pos_of_pos_of_nonneg' hA (mul_nonneg' hB (le_of_lt' ih.2)))
                (mul_pos' hC ih.1)
            have hbg_pos : 0 < β + γ := lt_trans' hA hgt
            have hnum : 0 < β * w (k + 1) + γ * w k := by
              let m := minR (w (k + 1)) (w k)
              have hm : 0 < m := lt_min' ih.2 ih.1
              have h1 : (β + γ) * m ≤ β * w (k + 1) + γ * w k := by
                rw [right_distrib']
                exact add_le_add' (mul_le_mul_of_nonneg_left' (min_le_left' _ _) hβ)
                  (mul_le_mul_of_nonneg_left' (min_le_right' _ _) hγ)
              exact lt_of_lt_of_le' (mul_pos' hbg_pos hm) h1
            exact div_pos' hnum hden
        exact (hpair n).1
      have hw0_abs : absR (w 0 - 0) < δ := by
        show absR (s - 0) < δ; rw [sub_zero', absR_of_pos' hs_pos]; exact hs_lt_δ
      have hw_conv := hδ w hs_pos hs_pos hw0_abs hw0_abs hw_rec
      rcases hw_conv zeq hzeq_pos with ⟨N, hN⟩
      let m := minR (w N) (w (N + 1))
      have hm_pos : 0 < m := lt_min' (hw_pos N) (hw_pos (N + 1))
      have hge_m : ∀ k, m ≤ w (N + k) ∧ m ≤ w (N + k + 1) := by
        intro k
        induction k with
        | zero => exact ⟨min_le_left' _ _, min_le_right' _ _⟩
        | succ k ih =>
          refine ⟨ih.2, ?_⟩
          have h1 : w (N + k + 1) < zeq := by
            have ha := hN (N + k + 1) (by omega)
            rw [sub_zero', absR_of_pos' (hw_pos _)] at ha; exact ha
          have h2 : w (N + k) < zeq := by
            have ha := hN (N + k) (by omega)
            rw [sub_zero', absR_of_pos' (hw_pos _)] at ha; exact ha
          have hden_lt : A + B * w (N + k + 1) + C * w (N + k) < β + γ := by
            have hB1 : B * w (N + k + 1) ≤ B * zeq := mul_le_mul_of_nonneg_left' (le_of_lt' h1) hB
            have hC1 : C * w (N + k) < C * zeq := mul_lt_mul_of_pos_left' h2 hC
            have hBC1 : B * w (N + k + 1) + C * w (N + k) < (B + C) * zeq := by
              rw [right_distrib']; exact add_lt_add_of_le_of_lt' hB1 hC1
            have hBCeq : (B + C) * zeq = β + γ - A := by
              rw [mul_comm' (B + C) zeq]; exact div_mul_cancel' (ne_of_gt' hBC_pos)
            rw [hBCeq] at hBC1
            have h3 := add_lt_add_left' hBC1 A
            have hR : A + (β + γ - A) = β + γ := by
              rw [sub_def', add_comm' A ((β + γ) + -A), add_assoc', add_left_neg', add_zero']
            rw [← add_assoc', hR] at h3
            exact h3
          have hden_pos : 0 < A + B * w (N + k + 1) + C * w (N + k) :=
            add_pos' (add_pos_of_pos_of_nonneg' hA (mul_nonneg' hB (le_of_lt' (hw_pos _))))
              (mul_pos' hC (hw_pos _))
          have hnum_ge : (β + γ) * m ≤ β * w (N + k + 1) + γ * w (N + k) := by
            rw [right_distrib']
            exact add_le_add' (mul_le_mul_of_nonneg_left' ih.2 hβ)
              (mul_le_mul_of_nonneg_left' ih.1 hγ)
          have hstep : m ≤ w (N + (k + 1) + 1) := by
            have heq_idx : N + (k + 1) + 1 = (N + k) + 2 := by omega
            rw [heq_idx, hw_rec (N + k), hα, zero_add']
            have hmul : m * (A + B * w (N + k + 1) + C * w (N + k)) ≤ β * w (N + k + 1) + γ * w (N + k) :=
              le_trans' (mul_le_mul_of_nonneg_left' (le_of_lt' hden_lt) (le_of_lt' hm_pos))
                (by rw [mul_comm']; exact hnum_ge)
            exact (le_div_iff_mul_le' hden_pos).mpr hmul
          exact hstep
      rcases hw_conv m hm_pos with ⟨N2, hN2⟩
      let idx := Nat.max N N2
      have hN_le : N ≤ idx := Nat.le_max_left N N2
      have h1 : m ≤ w idx := by
        have hidx : idx = N + (idx - N) := by omega
        rw [hidx]; exact (hge_m (idx - N)).1
      have h2 : w idx < m := by
        have ha := hN2 idx (Nat.le_max_right N N2)
        rw [sub_zero', absR_of_pos' (hw_pos _)] at ha; exact ha
      exact absurd h1 (not_le_of_lt' h2)
  -- Step 2: Prove every positive solution z converges to 0
  intro z hz_pos hrec ε hε
  -- Define M k = maxR (z (2*k)) (z (2*k + 1))
  let M : Nat → R := fun k => maxR (z (2 * k)) (z (2 * k + 1))
  have hM_pos : ∀ k, 0 < M k := fun k => lt_of_lt_of_le' (hz_pos (2 * k)) (le_max_left' _ _)
  have hstep_gen : ∀ n, z (n + 2) ≤ ((β + γ) / A) * maxR (z (n + 1)) (z n) := by
    intro n
    rw [hrec n, hα, zero_add']
    have hden_ge : A ≤ A + B * z (n + 1) + C * z n := by
      have h1 : 0 ≤ B * z (n + 1) + C * z n :=
        add_nonneg' (mul_nonneg' hB (le_of_lt' (hz_pos _))) (mul_nonneg' (le_of_lt' hC) (le_of_lt' (hz_pos _)))
      have h2 := add_le_add_left' h1 A; rw [add_zero', ← add_assoc'] at h2; exact h2
    have hden_pos : 0 < A + B * z (n + 1) + C * z n := lt_of_lt_of_le' hA hden_ge
    have hnum_le : β * z (n + 1) + γ * z n ≤ (β + γ) * maxR (z (n + 1)) (z n) := by
      rw [right_distrib']
      exact add_le_add' (mul_le_mul_of_nonneg_left' (le_max_left' _ _) hβ)
        (mul_le_mul_of_nonneg_left' (le_max_right' _ _) hγ)
    have h1 : (β * z (n + 1) + γ * z n) / (A + B * z (n + 1) + C * z n) ≤
        ((β + γ) * maxR (z (n + 1)) (z n)) / A := by
      have hnum_nn : 0 ≤ β * z (n + 1) + γ * z n :=
        add_nonneg' (mul_nonneg' hβ (le_of_lt' (hz_pos _))) (mul_nonneg' hγ (le_of_lt' (hz_pos _)))
      exact le_trans' (div_le_div_of_nonneg_left' hnum_nn hA hden_ge)
        (div_le_div_of_nonneg_right' hnum_le hA)
    rw [div_mul_eq_mul_div']
    exact h1
  -- Subcase 2a: β + γ < A (geometric contraction)
  cases lt_or_ge' (β + γ) A with
  | inl hlt =>
    let ρ := (β + γ) / A
    have hρ_nn : 0 ≤ ρ := div_nonneg' (add_nonneg' hβ hγ) hA
    have hρ_lt : ρ < 1 := by
      have h := div_lt_div_of_pos_right' hlt hA
      rw [div_self' (ne_of_gt' hA)] at h; exact h
    have hM_step : ∀ k, M (k + 1) ≤ ρ * M k := by
      intro k
      have h1 : z (2 * k + 2) ≤ ρ * M k := by
        have hs := hstep_gen (2 * k)
        rw [maxR_comm' (z (2 * k + 1)) (z (2 * k))] at hs; exact hs
      have h2 : z (2 * k + 3) ≤ ρ * M k := by
        have hs := hstep_gen (2 * k + 1)
        have hm : maxR (z (2 * k + 2)) (z (2 * k + 1)) ≤ M k := by
          apply max_le'
          · exact le_trans' h1 (by
              have h := mul_le_mul_of_nonneg_right' (le_of_lt' hρ_lt) (le_of_lt' (hM_pos k))
              rw [one_mul'] at h; exact h)
          · exact le_max_right' _ _
        exact le_trans' hs (mul_le_mul_of_nonneg_left' hm hρ_nn)
      have heq1 : 2 * (k + 1) = 2 * k + 2 := by omega
      have heq2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      show maxR (z (2 * (k + 1))) (z (2 * (k + 1) + 1)) ≤ ρ * M k
      rw [heq2, heq1]; exact max_le' h1 h2
    rcases geom_to_zero (fun k => le_of_lt' (hM_pos k)) hρ_nn hρ_lt hM_step ε hε with ⟨K, hK⟩
    refine ⟨2 * K, fun n hn => ?_⟩
    rw [sub_zero', absR_of_pos' (hz_pos n)]
    have hle : z n ≤ M (n / 2) := by
      let q := n / 2
      have hdiv : n = 2 * q ∨ n = 2 * q + 1 := by omega
      cases hdiv with
      | inl h =>
        have hq : z n = z (2 * q) := congrArg z h
        rw [hq]; exact le_max_left' (z (2 * q)) (z (2 * q + 1))
      | inr h =>
        have hq : z n = z (2 * q + 1) := congrArg z h
        rw [hq]; exact le_max_right' (z (2 * q)) (z (2 * q + 1))
    exact lt_of_le_of_lt' hle (hK (n / 2) (by omega))
  | inr hge =>
    -- Subcase 2b: β + γ = A (non-hyperbolic boundary)
    have hbg_eq : β + γ = A := le_antisymm' hbg_le hge
    have hstep1 : ∀ n, z (n + 2) ≤ maxR (z (n + 1)) (z n) := by
      intro n
      have hs := hstep_gen n
      rw [hbg_eq, div_self' (ne_of_gt' hA), one_mul'] at hs; exact hs
    have hM_dec : ∀ k, M (k + 1) ≤ M k := by
      intro k
      have h1 : z (2 * k + 2) ≤ M k := by
        have hs := hstep1 (2 * k)
        rw [maxR_comm' (z (2 * k + 1)) (z (2 * k))] at hs; exact hs
      have h2 : z (2 * k + 3) ≤ M k := by
        have hs := hstep1 (2 * k + 1)
        exact le_trans' hs (max_le' h1 (le_max_right' _ _))
      have heq1 : 2 * (k + 1) = 2 * k + 2 := by omega
      have heq2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      show maxR (z (2 * (k + 1))) (z (2 * (k + 1) + 1)) ≤ M k
      rw [heq2, heq1]; exact max_le' h1 h2
    -- Split on β = 0, γ = 0, or both positive
    cases lt_or_ge' (0 : R) β with
    | inr hβ0_le =>
      -- β = 0, so γ = A: even and odd subsequences strictly decrease to 0
      have hβ0 : β = 0 := le_antisymm' hβ0_le hβ
      have hγA : γ = A := by rw [hβ0, zero_add'] at hbg_eq; exact hbg_eq
      have hsub_to_zero : ∀ r : Nat, ∀ δ : R, 0 < δ → ∃ K : Nat, ∀ k : Nat, K ≤ k → z (2 * k + r) < δ := by
        intro r
        let b : Nat → R := fun k => z (2 * k + r)
        have hb_dec : ∀ k, b (k + 1) ≤ b k := by
          intro k
          have heq : 2 * (k + 1) + r = (2 * k + r) + 2 := by omega
          show z (2 * (k + 1) + r) ≤ z (2 * k + r)
          rw [heq, hrec (2 * k + r), hα, hβ0, hγA, zero_add', zero_mul', zero_add']
          have hden_ge : A ≤ A + B * z (2 * k + r + 1) + C * z (2 * k + r) := by
            have h1 : 0 ≤ B * z (2 * k + r + 1) + C * z (2 * k + r) :=
              add_nonneg' (mul_nonneg' hB (le_of_lt' (hz_pos _))) (mul_nonneg' (le_of_lt' hC) (le_of_lt' (hz_pos _)))
            have h2 := add_le_add_left' h1 A; rw [add_zero', ← add_assoc'] at h2; exact h2
          have h1 := div_le_div_of_nonneg_left' (mul_nonneg' (le_of_lt' hA) (le_of_lt' (hz_pos (2 * k + r)))) hA hden_ge
          have hR : A * z (2 * k + r) / A = z (2 * k + r) := by
            rw [mul_comm' A (z (2 * k + r)), ← mul_div_assoc', div_self' (ne_of_gt' hA), mul_one']
          rw [hR] at h1
          exact h1
        rcases monotone_dec_converges hb_dec (fun k => le_of_lt' (hz_pos (2 * k + r))) with ⟨L, hL_lb, hL_nn, hL_conv⟩
        have hL0 : L = 0 := by
          cases lt_or_ge' (0 : R) L with
          | inr hle => exact le_antisymm' hle hL_nn
          | inl hL_pos =>
            let η := C * L * L / A
            have hη_pos : 0 < η := div_pos' (mul_pos' (mul_pos' hC hL_pos) hL_pos) hA
            rcases hL_conv η hη_pos with ⟨K, hK⟩
            have h1 : b K < L + η := hK K (Nat.le_refl K)
            have h2 : L ≤ b (K + 1) := hL_lb (K + 1)
            have heq : 2 * (K + 1) + r = (2 * K + r) + 2 := by omega
            have h3 : b (K + 1) ≤ A * b K / (A + C * L) := by
              show z (2 * (K + 1) + r) ≤ A * z (2 * K + r) / (A + C * L)
              rw [heq, hrec (2 * K + r), hα, hβ0, hγA, zero_add', zero_mul', zero_add']
              have hden_ge : A + C * L ≤ A + B * z (2 * K + r + 1) + C * z (2 * K + r) := by
                have hB1 : 0 ≤ B * z (2 * K + r + 1) := mul_nonneg' hB (le_of_lt' (hz_pos _))
                have hC1 : C * L ≤ C * z (2 * K + r) := mul_le_mul_of_nonneg_left' (hL_lb K) (le_of_lt' hC)
                have hA1 : A ≤ A + B * z (2 * K + r + 1) := by
                  have h := add_le_add_left' hB1 A; rw [add_zero'] at h; exact h
                exact add_le_add' hA1 hC1
              exact div_le_div_of_nonneg_left' (mul_nonneg' (le_of_lt' hA) (le_of_lt' (hz_pos (2 * K + r))))
                (add_pos' hA (mul_pos' hC hL_pos)) hden_ge
            have h4 : L * (A + C * L) ≤ A * b K :=
              (le_div_iff_mul_le' (add_pos' hA (mul_pos' hC hL_pos))).mp (le_trans' h2 h3)
            have h5 : A * b K < A * (L + η) := mul_lt_mul_of_pos_left' h1 hA
            have h6 : A * (L + η) = L * (A + C * L) := by
              rw [left_distrib', mul_div_cancel' (ne_of_gt' hA), left_distrib', mul_comm' L A,
                  mul_comm' L (C * L), mul_assoc' C L L]
            rw [h6] at h5
            exact absurd h4 (not_le_of_lt' h5)
        intro δ hδ
        rcases hL_conv δ hδ with ⟨K, hK⟩
        refine ⟨K, fun k hk => ?_⟩
        have h := hK k hk; rw [hL0, zero_add'] at h; exact h
      rcases hsub_to_zero 0 ε hε with ⟨K0, hK0⟩
      rcases hsub_to_zero 1 ε hε with ⟨K1, hK1⟩
      refine ⟨2 * Nat.max K0 K1, fun n hn => ?_⟩
      rw [sub_zero', absR_of_pos' (hz_pos n)]
      have hK0_le : K0 ≤ Nat.max K0 K1 := Nat.le_max_left K0 K1
      have hK1_le : K1 ≤ Nat.max K0 K1 := Nat.le_max_right K0 K1
      let q := n / 2
      have hdiv : n = 2 * q + 0 ∨ n = 2 * q + 1 := by omega
      cases hdiv with
      | inl h => rw [h]; exact hK0 q (by omega)
      | inr h => rw [h]; exact hK1 q (by omega)
    | inl hβ_pos =>
      cases lt_or_ge' (0 : R) γ with
      | inr hγ0_le =>
        -- γ = 0, so β = A: z (n + 1) strictly decreases to 0
        have hγ0 : γ = 0 := le_antisymm' hγ0_le hγ
        have hβA : β = A := by rw [hγ0, add_zero'] at hbg_eq; exact hbg_eq
        let b : Nat → R := fun k => z (k + 1)
        have hb_dec : ∀ k, b (k + 1) ≤ b k := by
          intro k
          show z (k + 2) ≤ z (k + 1)
          rw [hrec k, hα, hβA, hγ0, zero_add', zero_mul', add_zero']
          have hden_ge : A ≤ A + B * z (k + 1) + C * z k := by
            have h1 : 0 ≤ B * z (k + 1) + C * z k :=
              add_nonneg' (mul_nonneg' hB (le_of_lt' (hz_pos _))) (mul_nonneg' (le_of_lt' hC) (le_of_lt' (hz_pos _)))
            have h2 := add_le_add_left' h1 A; rw [add_zero', ← add_assoc'] at h2; exact h2
          have h1 := div_le_div_of_nonneg_left' (mul_nonneg' (le_of_lt' hA) (le_of_lt' (hz_pos (k + 1)))) hA hden_ge
          have hR : A * z (k + 1) / A = z (k + 1) := by
            rw [mul_comm' A (z (k + 1)), ← mul_div_assoc', div_self' (ne_of_gt' hA), mul_one']
          rw [hR] at h1
          exact h1
        rcases monotone_dec_converges hb_dec (fun k => le_of_lt' (hz_pos (k + 1))) with ⟨L, hL_lb, hL_nn, hL_conv⟩
        have hL0 : L = 0 := by
          cases lt_or_ge' (0 : R) L with
          | inr hle => exact le_antisymm' hle hL_nn
          | inl hL_pos =>
            let η := C * L * L / A
            have hη_pos : 0 < η := div_pos' (mul_pos' (mul_pos' hC hL_pos) hL_pos) hA
            rcases hL_conv η hη_pos with ⟨K, hK⟩
            have h1 : b (K + 1) < L + η := hK (K + 1) (by omega)
            have h2 : L ≤ b (K + 2) := hL_lb (K + 2)
            have h3 : b (K + 2) ≤ A * b (K + 1) / (A + C * L) := by
              show z ((K + 1) + 2) ≤ A * z (K + 2) / (A + C * L)
              rw [hrec (K + 1), hα, hβA, hγ0, zero_add', zero_mul', add_zero']
              have hden_ge : A + C * L ≤ A + B * z (K + 2) + C * z (K + 1) := by
                have hB1 : 0 ≤ B * z (K + 2) := mul_nonneg' hB (le_of_lt' (hz_pos _))
                have hC1 : C * L ≤ C * z (K + 1) := mul_le_mul_of_nonneg_left' (hL_lb K) (le_of_lt' hC)
                have hA1 : A ≤ A + B * z (K + 2) := by
                  have h := add_le_add_left' hB1 A; rw [add_zero'] at h; exact h
                exact add_le_add' hA1 hC1
              exact div_le_div_of_nonneg_left' (mul_nonneg' (le_of_lt' hA) (le_of_lt' (hz_pos (K + 2))))
                (add_pos' hA (mul_pos' hC hL_pos)) hden_ge
            have h4 : L * (A + C * L) ≤ A * b (K + 1) :=
              (le_div_iff_mul_le' (add_pos' hA (mul_pos' hC hL_pos))).mp (le_trans' h2 h3)
            have h5 : A * b (K + 1) < A * (L + η) := mul_lt_mul_of_pos_left' h1 hA
            have h6 : A * (L + η) = L * (A + C * L) := by
              rw [left_distrib', mul_div_cancel' (ne_of_gt' hA), left_distrib', mul_comm' L A,
                  mul_comm' L (C * L), mul_assoc' C L L]
            rw [h6] at h5
            exact absurd h4 (not_le_of_lt' h5)
        rcases hL_conv ε hε with ⟨K, hK⟩
        refine ⟨K + 1, fun n hn => ?_⟩
        rw [sub_zero', absR_of_pos' (hz_pos n)]
        have hn1 : n = (n - 1) + 1 := by omega
        rw [hn1]
        have h := hK (n - 1) (by omega); rw [hL0, zero_add'] at h; exact h
      | inl hγ_pos =>
        -- Both β > 0 and γ > 0, β + γ = A: M k decreases to L = 0
        rcases monotone_dec_converges hM_dec (fun k => le_of_lt' (hM_pos k)) with ⟨L, hL_lb, hL_nn, hL_conv⟩
        have hM_le0 : ∀ k, M k ≤ M 0 := by
          intro k; induction k with
          | zero => exact le_refl' _
          | succ k ih => exact le_trans' (hM_dec k) ih
        have hz_leM0 : ∀ n, z n ≤ M 0 := by
          intro n
          let q := n / 2
          have hdiv : n = 2 * q ∨ n = 2 * q + 1 := by omega
          cases hdiv with
          | inl h =>
            have hq : z n = z (2 * q) := congrArg z h
            rw [hq]; exact le_trans' (le_max_left' (z (2 * q)) (z (2 * q + 1))) (hM_le0 q)
          | inr h =>
            have hq : z n = z (2 * q + 1) := congrArg z h
            rw [hq]; exact le_trans' (le_max_right' (z (2 * q)) (z (2 * q + 1))) (hM_le0 q)
        have hL0 : L = 0 := by
          cases lt_or_ge' (0 : R) L with
          | inr hle => exact le_antisymm' hle hL_nn
          | inl hL_pos =>
            let D0 := A + (B + C) * M 0
            have hD0_pos : 0 < D0 := add_pos_of_pos_of_nonneg' hA
              (mul_nonneg' (add_nonneg' hB (le_of_lt' hC)) (le_of_lt' (hM_pos 0)))
            let μ := minR β γ
            have hμ_pos : 0 < μ := lt_min' hβ_pos hγ_pos
            -- Every z (n + 2) >= μ * L / D0!
            -- First show z (2k + 2) >= μ * L / D0, then z (2k + 3) >= μ * min(μ*L/D0, L) / D0
            have hden_le : ∀ n, A + B * z (n + 1) + C * z n ≤ D0 := by
              intro n
              have h1 : B * z (n + 1) + C * z n ≤ (B + C) * M 0 := by
                rw [right_distrib']
                exact add_le_add' (mul_le_mul_of_nonneg_left' (hz_leM0 _) hB)
                  (mul_le_mul_of_nonneg_left' (hz_leM0 _) (le_of_lt' hC))
              rw [add_assoc']; exact add_le_add_left' h1 A
            let η1 := μ * L / D0
            have hη1_pos : 0 < η1 := div_pos' (mul_pos' hμ_pos hL_pos) hD0_pos
            have heven_ge : ∀ k, η1 ≤ z (2 * k + 2) := by
              intro k
              rw [hrec (2 * k), hα, zero_add']
              have hnum : μ * L ≤ β * z (2 * k + 1) + γ * z (2 * k) := by
                have hMk : L ≤ M k := hL_lb k
                cases F.le_total (z (2 * k)) (z (2 * k + 1)) with
                | inl hle =>
                  have h1 : M k = z (2 * k + 1) := by
                    show maxR _ _ = _; unfold maxR; split
                    · rfl
                    · rename_i hn; exact absurd hle hn
                  rw [h1] at hMk
                  have h2 := mul_le_mul_of_nonneg_left' hMk (le_of_lt' hμ_pos)
                  have h3 : μ * z (2 * k + 1) ≤ β * z (2 * k + 1) :=
                    mul_le_mul_of_nonneg_right' (min_le_left' _ _) (le_of_lt' (hz_pos _))
                  have h4 := add_le_add_left' (mul_nonneg' hγ (le_of_lt' (hz_pos (2 * k)))) (β * z (2 * k + 1))
                  rw [add_zero'] at h4
                  exact le_trans' (le_trans' h2 h3) h4
                | inr hle =>
                  have h1 : M k = z (2 * k) := by
                    show maxR _ _ = _; unfold maxR
                    cases lt_or_ge' (z (2 * k + 1)) (z (2 * k)) with
                    | inl hlt =>
                      have hnot : ¬ (z (2 * k) ≤ z (2 * k + 1)) := not_le_of_lt' hlt
                      simp [hnot]
                    | inr hge =>
                      have heq := le_antisymm' hge hle
                      simp [heq, le_refl']
                  rw [h1] at hMk
                  have h2 := mul_le_mul_of_nonneg_left' hMk (le_of_lt' hμ_pos)
                  have h3 : μ * z (2 * k) ≤ γ * z (2 * k) :=
                    mul_le_mul_of_nonneg_right' (min_le_right' _ _) (le_of_lt' (hz_pos _))
                  have h4 := add_le_add_right' (mul_nonneg' hβ (le_of_lt' (hz_pos (2 * k + 1)))) (γ * z (2 * k))
                  rw [zero_add'] at h4
                  exact le_trans' (le_trans' h2 h3) h4
              have hden_pos : 0 < A + B * z (2 * k + 1) + C * z (2 * k) :=
                add_pos' (add_pos_of_pos_of_nonneg' hA (mul_nonneg' hB (le_of_lt' (hz_pos _))))
                  (mul_pos' hC (hz_pos _))
              exact le_trans' (div_le_div_of_nonneg_right' hnum hD0_pos)
                (div_le_div_of_nonneg_left'
                  (add_nonneg' (mul_nonneg' hβ (le_of_lt' (hz_pos _))) (mul_nonneg' hγ (le_of_lt' (hz_pos _))))
                  hden_pos (hden_le (2 * k)))
            let η2 := minR η1 (μ * η1 / D0)
            have hη2_pos : 0 < η2 := lt_min' hη1_pos (div_pos' (mul_pos' hμ_pos hη1_pos) hD0_pos)
            have hodd_ge : ∀ k, η2 ≤ z (2 * k + 3) := by
              intro k
              rw [hrec (2 * k + 1), hα, zero_add']
              have hnum : μ * η1 ≤ β * z (2 * k + 2) + γ * z (2 * k + 1) := by
                have h1 := mul_le_mul_of_nonneg_left' (heven_ge k) (le_of_lt' hμ_pos)
                have h2 : μ * z (2 * k + 2) ≤ β * z (2 * k + 2) :=
                  mul_le_mul_of_nonneg_right' (min_le_left' _ _) (le_of_lt' (hz_pos _))
                have h3 := add_le_add_left' (mul_nonneg' hγ (le_of_lt' (hz_pos (2 * k + 1)))) (β * z (2 * k + 2))
                rw [add_zero'] at h3
                exact le_trans' (le_trans' h1 h2) h3
              have hden_pos : 0 < A + B * z (2 * k + 2) + C * z (2 * k + 1) :=
                add_pos' (add_pos_of_pos_of_nonneg' hA (mul_nonneg' hB (le_of_lt' (hz_pos _))))
                  (mul_pos' hC (hz_pos _))
              have hdiv := le_trans' (div_le_div_of_nonneg_right' hnum hD0_pos)
                (div_le_div_of_nonneg_left'
                  (add_nonneg' (mul_nonneg' hβ (le_of_lt' (hz_pos _))) (mul_nonneg' hγ (le_of_lt' (hz_pos _))))
                  hden_pos (hden_le (2 * k + 1)))
              exact le_trans' (min_le_right' _ _) hdiv
            have hall_ge : ∀ n, 2 ≤ n → η2 ≤ z n := by
              intro n hn
              have hdiv : n = 2 * ((n - 2) / 2) + 2 ∨ n = 2 * ((n - 2) / 2) + 3 := by omega
              cases hdiv with
              | inl h => rw [h]; exact le_trans' (min_le_left' _ _) (heven_ge _)
              | inr h => rw [h]; exact hodd_ge _
            -- Now for all k >= 1, M (k + 1) <= (A / (A + C * η2)) * M k
            let ρ := A / (A + C * η2)
            have hAC_pos : 0 < A + C * η2 := add_pos' hA (mul_pos' hC hη2_pos)
            have hρ_lt : ρ < 1 := by
              have h := div_lt_div_of_pos_right' (add_lt_add_left' (mul_pos' hC hη2_pos) A) hAC_pos
              rw [add_zero', div_self' (ne_of_gt' hAC_pos)] at h; exact h
            have hρ_nn : 0 ≤ ρ := div_nonneg' (le_of_lt' hA) hAC_pos
            have hstep_ρ : ∀ n, 2 ≤ n → z (n + 2) ≤ ρ * maxR (z (n + 1)) (z n) := by
              intro n hn
              rw [hrec n, hα, zero_add']
              have hden_ge : A + C * η2 ≤ A + B * z (n + 1) + C * z n := by
                have hB1 : 0 ≤ B * z (n + 1) := mul_nonneg' hB (le_of_lt' (hz_pos _))
                have hC1 : C * η2 ≤ C * z n := mul_le_mul_of_nonneg_left' (hall_ge n hn) (le_of_lt' hC)
                have hA1 : A ≤ A + B * z (n + 1) := by
                  have h := add_le_add_left' hB1 A; rw [add_zero'] at h; exact h
                exact add_le_add' hA1 hC1
              have hnum_le : β * z (n + 1) + γ * z n ≤ A * maxR (z (n + 1)) (z n) := by
                rw [← hbg_eq, right_distrib']
                exact add_le_add' (mul_le_mul_of_nonneg_left' (le_max_left' _ _) hβ)
                  (mul_le_mul_of_nonneg_left' (le_max_right' _ _) hγ)
              have hnum_nn : 0 ≤ β * z (n + 1) + γ * z n :=
                add_nonneg' (mul_nonneg' hβ (le_of_lt' (hz_pos _))) (mul_nonneg' hγ (le_of_lt' (hz_pos _)))
              rw [div_mul_eq_mul_div']
              exact le_trans' (div_le_div_of_nonneg_left' hnum_nn hAC_pos hden_ge)
                (div_le_div_of_nonneg_right' hnum_le hAC_pos)
            have hM_ρ : ∀ k, 1 ≤ k → M (k + 1) ≤ ρ * M k := by
              intro k hk
              have h1 : z (2 * k + 2) ≤ ρ * M k := by
                have hs := hstep_ρ (2 * k) (by omega)
                rw [maxR_comm' (z (2 * k + 1)) (z (2 * k))] at hs; exact hs
              have h2 : z (2 * k + 3) ≤ ρ * M k := by
                have hs := hstep_ρ (2 * k + 1) (by omega)
                have hm : maxR (z (2 * k + 2)) (z (2 * k + 1)) ≤ M k := by
                  apply max_le'
                  · exact le_trans' h1 (by
                      have h := mul_le_mul_of_nonneg_right' (le_of_lt' hρ_lt) (le_of_lt' (hM_pos k))
                      rw [one_mul'] at h; exact h)
                  · exact le_max_right' _ _
                exact le_trans' hs (mul_le_mul_of_nonneg_left' hm hρ_nn)
              have heq1 : 2 * (k + 1) = 2 * k + 2 := by omega
              have heq2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
              show maxR (z (2 * (k + 1))) (z (2 * (k + 1) + 1)) ≤ ρ * M k
              rw [heq2, heq1]; exact max_le' h1 h2
            rcases geom_to_zero (a := fun k => M (k + 1))
              (fun k => le_of_lt' (hM_pos (k + 1))) hρ_nn hρ_lt
              (fun k => hM_ρ (k + 1) (by omega)) L hL_pos with ⟨K, hK⟩
            exact absurd (hL_lb (K + 1)) (not_le_of_lt' (hK K (Nat.le_refl K)))
        rcases hL_conv ε hε with ⟨K, hK⟩
        refine ⟨2 * K, fun n hn => ?_⟩
        rw [sub_zero', absR_of_pos' (hz_pos n)]
        have hle : z n ≤ M (n / 2) := by
          let q := n / 2
          have hdiv : n = 2 * q ∨ n = 2 * q + 1 := by omega
          cases hdiv with
          | inl h =>
            have hq : z n = z (2 * q) := congrArg z h
            rw [hq]; exact le_max_left' (z (2 * q)) (z (2 * q + 1))
          | inr h =>
            have hq : z n = z (2 * q + 1) := congrArg z h
            rw [hq]; exact le_max_right' (z (2 * q)) (z (2 * q + 1))
        have h := hK (n / 2) (by omega); rw [hL0, zero_add'] at h
        exact lt_of_le_of_lt' hle h

end ZeroEquilibrium

/-! ## Section 5: Positive Equilibrium — Extracting Algebraic LAS from Topological LAS -/

section LASExtract

attribute [local instance] Classical.propDecidable
variable {R : Type} [F : RealField R]

/-- Define normalized orbit for `u_{n+2} = (a + b * u_{n+1} + g * u_n) / (d + e * u_{n+1} + u_n)`. -/
def mkNormOrbit (a b g d e x0 x1 : R) : Nat → R :=
  mkOrbit a b g d e 1 x0 x1

theorem mkNormOrbit_rec (a b g d e x0 x1 : R) (n : Nat) :
    mkNormOrbit a b g d e x0 x1 (n + 2) =
      (a + b * mkNormOrbit a b g d e x0 x1 (n + 1) + g * mkNormOrbit a b g d e x0 x1 n) /
      (d + e * mkNormOrbit a b g d e x0 x1 (n + 1) + mkNormOrbit a b g d e x0 x1 n) := by
  unfold mkNormOrbit
  rw [mkOrbit_rec, one_mul']

set_option maxHeartbeats 1200000 in
/-- Extract `0 < d + e + g` and `g < d + b + 2 ∨ (g = d + b + 2 ∧ 1 < e)` from local attractivity at `1`. -/
theorem extract_algebraic_las
    {a b g d e : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hd : 0 ≤ d) (he : 0 ≤ e)
    (heq : a + b + g = d + e + 1)
    (hlas : ∃ δ : R, 0 < δ ∧
      ∀ w : Nat → R,
        0 < w 0 → 0 < w 1 →
        absR (w 0 - 1) < δ → absR (w 1 - 1) < δ →
        (∀ n, w (n + 2) = (a + b * w (n + 1) + g * w n) / (d + e * w (n + 1) + w n)) →
        ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (w n - 1) < ε) :
    0 < d + e + g ∧ (g < d + b + (1 + 1) ∨ (g = d + b + (1 + 1) ∧ 1 < e)) := by
  rcases hlas with ⟨δ, hδ_pos, hδ⟩
  have h2pos : (0 : R) < 1 + 1 := add_pos' zero_lt_one' zero_lt_one'
  let s := minR (δ / (1 + 1)) (1 / (1 + 1))
  have hs_pos : 0 < s := lt_min' (div_pos' hδ_pos h2pos) (div_pos' zero_lt_one' h2pos)
  have hs_lt_δ : s < δ := by
    have h1 : s ≤ δ / (1 + 1) := min_le_left' _ _
    have h2 : δ / (1 + 1) < δ := by
      have h := mul_lt_mul_of_pos_left' (add_lt_add_left' zero_lt_one' (1 : R)) (div_pos' hδ_pos h2pos)
      rw [add_zero', mul_one', mul_comm' (δ / (1 + 1)) (1 + 1), mul_div_cancel' (ne_of_gt' h2pos)] at h
      exact h
    exact lt_of_le_of_lt' h1 h2
  have hs_lt_1 : s < 1 := by
    have h1 : s ≤ (1 : R) / (1 + 1) := min_le_right' _ _
    have h2 : (1 : R) / (1 + 1) < 1 := by
      have h := mul_lt_mul_of_pos_left' (add_lt_add_left' zero_lt_one' (1 : R)) (div_pos' zero_lt_one' h2pos)
      rw [add_zero', mul_one', mul_comm' ((1 : R) / (1 + 1)) (1 + 1), mul_div_cancel' (ne_of_gt' h2pos)] at h
      exact h
    exact lt_of_le_of_lt' h1 h2
  have h1ps_pos : 0 < 1 + s := add_pos' zero_lt_one' hs_pos
  have h1ms_pos : 0 < 1 - s := sub_pos_of_lt' hs_lt_1
  -- Part 1: Prove 0 < d + e + g
  have hdeg_pos : 0 < d + e + g := by
    cases lt_or_ge' (0 : R) (d + e + g) with
    | inl h => exact h
    | inr hle =>
      have hdeg0 : d + e + g = 0 := le_antisymm' hle (add_nonneg' (add_nonneg' hd he) hg)
      have hd0 : d = 0 := by
        cases lt_or_ge' (0 : R) d with
        | inr h => exact le_antisymm' h hd
        | inl h => exact absurd (add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' h he) hg) (by rw [hdeg0]; exact lt_irrefl' 0)
      have he0 : e = 0 := by
        cases lt_or_ge' (0 : R) e with
        | inr h => exact le_antisymm' h he
        | inl h => exact absurd (add_pos_of_pos_of_nonneg' (add_pos_of_nonneg_of_pos' hd h) hg) (by rw [hdeg0]; exact lt_irrefl' 0)
      have hg0 : g = 0 := by
        cases lt_or_ge' (0 : R) g with
        | inr h => exact le_antisymm' h hg
        | inl h => exact absurd (add_pos_of_nonneg_of_pos' (add_nonneg' hd he) h) (by rw [hdeg0]; exact lt_irrefl' 0)
      have hab1 : a + b = 1 := by
        rw [hg0, add_zero', hd0, he0, zero_add', zero_add'] at heq; exact heq
      -- Start orbit at w 0 = 1, w 1 = 1 + s
      let w := mkNormOrbit a b g d e 1 (1 + s)
      have hw_rec : ∀ n, w (n + 2) = (a + b * w (n + 1) + g * w n) / (d + e * w (n + 1) + w n) :=
        mkNormOrbit_rec a b g d e 1 (1 + s)
      have hw_step : ∀ n, w (n + 2) = (a + b * w (n + 1)) / w n := by
        intro n
        rw [hw_rec n, hg0, hd0, he0, zero_mul', add_zero', zero_mul', zero_add', zero_add']
      have hw_pos : ∀ n, 0 < w n := by
        intro n
        have hp : ∀ k, 0 < w k ∧ 0 < w (k + 1) := by
          intro k; induction k with
          | zero => exact ⟨zero_lt_one', h1ps_pos⟩
          | succ k ih =>
            refine ⟨ih.2, ?_⟩
            rw [hw_step k]
            have hnum : 0 < a + b * w (k + 1) := by
              let m := minR 1 (w (k + 1))
              have hm : 0 < m := lt_min' zero_lt_one' ih.2
              have h1 : (a + b) * m ≤ a + b * w (k + 1) := by
                rw [right_distrib']
                exact add_le_add'
                  (by have h := mul_le_mul_of_nonneg_left' (min_le_left' 1 (w (k + 1))) ha; rw [mul_one'] at h; exact h)
                  (mul_le_mul_of_nonneg_left' (min_le_right' 1 (w (k + 1))) hb)
              rw [hab1, one_mul'] at h1
              exact lt_of_lt_of_le' hm h1
            exact div_pos' hnum ih.1
        exact (hp n).1
      have hw0_abs : absR (w 0 - 1) < δ := by
        show absR (1 - 1) < δ; rw [sub_self', absR_zero']; exact hδ_pos
      have hw1_abs : absR (w 1 - 1) < δ := by
        show absR ((1 + s) - 1) < δ
        have h1 : (1 + s) - 1 = s := by rw [sub_def', add_comm' 1 s, add_assoc', add_right_neg', add_zero']
        rw [h1, absR_of_pos' hs_pos]; exact hs_lt_δ
      have hw_conv := hδ w zero_lt_one' h1ps_pos hw0_abs hw1_abs hw_rec
      -- Case split on a = 0, b = 0, or both positive (Lyness invariant!)
      cases lt_or_ge' (0 : R) a with
      | inr ha0_le =>
        have ha0 : a = 0 := le_antisymm' ha0_le ha
        have hb1 : b = 1 := by rw [ha0, zero_add'] at hab1; exact hab1
        -- w (n + 2) = w (n + 1) / w n has period 6!
        have hw_div : ∀ n, w (n + 2) = w (n + 1) / w n := by
          intro n; rw [hw_step n, ha0, hb1, zero_add', one_mul']
        have hw6 : ∀ k, w (6 * k) = 1 ∧ w (6 * k + 1) = 1 + s := by
          intro k; induction k with
          | zero => exact ⟨rfl, rfl⟩
          | succ k ih =>
            have h2 : w (6 * k + 2) = 1 + s := by
              rw [hw_div (6 * k), ih.1, ih.2, div_one']
            have h3 : w (6 * k + 3) = 1 := by
              have hidx : 6 * k + 3 = (6 * k + 1) + 2 := by omega
              rw [hidx, hw_div (6 * k + 1), h2, ih.2, div_self' (ne_of_gt' h1ps_pos)]
            have h4 : w (6 * k + 4) = 1 / (1 + s) := by
              have hidx : 6 * k + 4 = (6 * k + 2) + 2 := by omega
              rw [hidx, hw_div (6 * k + 2), h3, h2]
            have h5 : w (6 * k + 5) = 1 / (1 + s) := by
              have hidx : 6 * k + 5 = (6 * k + 3) + 2 := by omega
              rw [hidx, hw_div (6 * k + 3), h4, h3, div_one']
            have h6 : w (6 * (k + 1)) = 1 := by
              have hidx : 6 * (k + 1) = (6 * k + 4) + 2 := by omega
              rw [hidx, hw_div (6 * k + 4), h5, h4, div_self' (ne_of_gt' (div_pos' zero_lt_one' h1ps_pos))]
            have h7 : w (6 * (k + 1) + 1) = 1 + s := by
              have hidx : 6 * (k + 1) + 1 = (6 * k + 5) + 2 := by omega
              have hidx2 : 6 * k + 5 + 1 = 6 * (k + 1) := by omega
              rw [hidx, hw_div (6 * k + 5), hidx2, h6, h5]
              have hinv : 1 / (1 / (1 + s)) = 1 + s := by
                have hne : 1 + s ≠ 0 := ne_of_gt' h1ps_pos
                have hne2 : 1 / (1 + s) ≠ 0 := ne_of_gt' (div_pos' zero_lt_one' h1ps_pos)
                have hmul : (1 / (1 / (1 + s))) * (1 / (1 + s)) = (1 + s) * (1 / (1 + s)) := by
                  rw [div_mul_cancel' hne2, mul_div_cancel' hne]
                have hdiv := congrArg (· * (1 + s)) hmul
                change (1 / (1 / (1 + s))) * (1 / (1 + s)) * (1 + s) = (1 + s) * (1 / (1 + s)) * (1 + s) at hdiv
                rw [mul_assoc', mul_assoc', div_mul_cancel' hne, mul_one', mul_one'] at hdiv
                exact hdiv
              exact hinv
            exact ⟨h6, h7⟩
        rcases hw_conv s hs_pos with ⟨N, hN⟩
        have ha1 := hN (6 * N + 1) (by omega)
        rw [(hw6 N).2] at ha1
        have h1 : (1 + s) - 1 = s := by rw [sub_def', add_comm' 1 s, add_assoc', add_right_neg', add_zero']
        rw [h1, absR_of_pos' hs_pos] at ha1
        exact absurd ha1 (lt_irrefl' s)
      | inl ha_pos =>
        cases lt_or_ge' (0 : R) b with
        | inr hb0_le =>
          have hb0 : b = 0 := le_antisymm' hb0_le hb
          have ha1 : a = 1 := by rw [hb0, add_zero'] at hab1; exact hab1
          -- w (n + 2) = 1 / w n has period 4!
          have hw_inv : ∀ n, w (n + 2) = 1 / w n := by
            intro n; rw [hw_step n, ha1, hb0, zero_mul', add_zero']
          have hw4 : ∀ k, w (4 * k) = 1 ∧ w (4 * k + 1) = 1 + s := by
            intro k; induction k with
            | zero => exact ⟨rfl, rfl⟩
            | succ k ih =>
              have h2 : w (4 * k + 2) = 1 := by rw [hw_inv (4 * k), ih.1, div_one']
              have h3 : w (4 * k + 3) = 1 / (1 + s) := by
                have hidx : 4 * k + 3 = (4 * k + 1) + 2 := by omega
                rw [hidx, hw_inv (4 * k + 1), ih.2]
              have h4 : w (4 * (k + 1)) = 1 := by
                have hidx : 4 * (k + 1) = (4 * k + 2) + 2 := by omega
                rw [hidx, hw_inv (4 * k + 2), h2, div_one']
              have h5 : w (4 * (k + 1) + 1) = 1 + s := by
                have hidx : 4 * (k + 1) + 1 = (4 * k + 3) + 2 := by omega
                rw [hidx, hw_inv (4 * k + 3), h3]
                have hne : 1 + s ≠ 0 := ne_of_gt' h1ps_pos
                have hne2 : 1 / (1 + s) ≠ 0 := ne_of_gt' (div_pos' zero_lt_one' h1ps_pos)
                have hmul : (1 / (1 / (1 + s))) * (1 / (1 + s)) = (1 + s) * (1 / (1 + s)) := by
                  rw [div_mul_cancel' hne2, mul_div_cancel' hne]
                have hdiv := congrArg (· * (1 + s)) hmul
                change (1 / (1 / (1 + s))) * (1 / (1 + s)) * (1 + s) = (1 + s) * (1 / (1 + s)) * (1 + s) at hdiv
                rw [mul_assoc', mul_assoc', div_mul_cancel' hne, mul_one', mul_one'] at hdiv
                exact hdiv
              exact ⟨h4, h5⟩
          rcases hw_conv s hs_pos with ⟨N, hN⟩
          have ha1' := hN (4 * N + 1) (by omega)
          rw [(hw4 N).2] at ha1'
          have h1 : (1 + s) - 1 = s := by rw [sub_def', add_comm' 1 s, add_assoc', add_right_neg', add_zero']
          rw [h1, absR_of_pos' hs_pos] at ha1'
          exact absurd ha1' (lt_irrefl' s)
        | inl hb_pos =>
          -- Both a > 0 and b > 0 with a + b = 1: exact Lyness invariant!
          -- V(x, y) = (x + b) * (y + b) * (a + b * x + b * y) / (x * y)
          let V : R → R → R := fun x y => (x + b) * (y + b) * (a + b * x + b * y) / (x * y)
          have hV_inv : ∀ n, V (w (n + 2)) (w (n + 1)) = V (w (n + 1)) (w n) := by
            intro n
            let x := w (n + 1); let y := w n
            have hx : 0 < x := hw_pos (n + 1); have hy : 0 < y := hw_pos n
            have hz : w (n + 2) = (a + b * x) / y := hw_step n
            show V (w (n + 2)) x = V x y
            rw [hz]
            have hax_pos : 0 < a + b * x := add_pos' ha_pos (mul_pos' hb_pos hx)
            have hne_x : x ≠ 0 := ne_of_gt' hx
            have hne_y : y ≠ 0 := ne_of_gt' hy
            have hne_ax : a + b * x ≠ 0 := ne_of_gt' hax_pos
            -- Cross-multiply to prove equality via SPoly!
            have hden1 : ((a + b * x) / y) * x ≠ 0 := ne_of_gt' (mul_pos' (div_pos' hax_pos hy) hx)
            have hden2 : x * y ≠ 0 := ne_of_gt' (mul_pos' hx hy)
            -- Multiply both sides by (a + b*x) * x * y * y:
            have hnum_eq : ((a + b * x) + b * y) * (x + b) * (a * y + b * (a + b * x) + b * x * y) =
                (x + b) * (y + b) * (a + b * x + b * y) * (a + b * x) := by
              -- Use a = 1 - b? Even simpler: identity holds for ALL a, b, x, y!
              let pL := sMul (sMul (sAdd (sAdd pV0 (sMul pV1 pV2)) (sMul pV1 pV3)) (sAdd pV2 pV1))
                (sAdd (sAdd (sMul pV0 pV3) (sMul pV1 (sAdd pV0 (sMul pV1 pV2)))) (sMul (sMul pV1 pV2) pV3))
              let pR := sMul (sMul (sMul (sAdd pV2 pV1) (sAdd pV3 pV1))
                (sAdd (sAdd pV0 (sMul pV1 pV2)) (sMul pV1 pV3))) (sAdd pV0 (sMul pV1 pV2))
              -- Wait: check if pL = pR without a + b = 1!
              -- LHS has (a*y + b*a + b^2*x + b*x*y) = (a + b*x)*(y + b) !! YES!! IDENTICAL FOR ALL a, b!!
              have hchk : sSub pL pR = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := x) (x3 := y) (x4 := 0) hchk
              simp only [pL, pR, eval_sAdd, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
              exact hev
            -- Rewrite V ((a + b * x) / y) x using hnum_eq
            have h1 : ((a + b * x) / y + b) * (x + b) * (a + b * ((a + b * x) / y) + b * x) * (y * y) =
                ((a + b * x) + b * y) * (x + b) * (a * y + b * (a + b * x) + b * x * y) := by
              have hA1 : ((a + b * x) / y + b) * y = (a + b * x) + b * y := by
                rw [right_distrib', div_mul_cancel' hne_y]
              have hA2 : (a + b * ((a + b * x) / y) + b * x) * y = a * y + b * (a + b * x) + b * x * y := by
                rw [right_distrib', right_distrib', mul_assoc', div_mul_cancel' hne_y]
              rw [← mul_assoc', mul_assoc' (((a + b * x) / y + b) * (x + b)) _ y, hA2]
              rw [mul_assoc', mul_comm' (a * y + b * (a + b * x) + b * x * y) y, ← mul_assoc',
                  mul_assoc' ((a + b * x) / y + b) (x + b) y, mul_comm' (x + b) y,
                  ← mul_assoc' ((a + b * x) / y + b) y (x + b), hA1]
            have h2 : (((a + b * x) / y) * x) * (y * y) = (a + b * x) * (x * y) := by
              rw [← mul_assoc', mul_assoc' ((a + b * x) / y) x y, mul_comm' x y,
                  ← mul_assoc' ((a + b * x) / y) y x, div_mul_cancel' hne_y, mul_assoc', mul_comm' x y]
            have hmul_eq : V ((a + b * x) / y) x * ((a + b * x) * (x * y)) =
                V x y * ((a + b * x) * (x * y)) := by
              have hL : V ((a + b * x) / y) x * ((a + b * x) * (x * y)) =
                  ((a + b * x) + b * y) * (x + b) * (a * y + b * (a + b * x) + b * x * y) := by
                show (((a + b * x) / y + b) * (x + b) * (a + b * ((a + b * x) / y) + b * x) /
                  (((a + b * x) / y) * x)) * ((a + b * x) * (x * y)) = _
                rw [← h2, ← mul_assoc', div_mul_cancel' hden1, h1]
              have hR : V x y * ((a + b * x) * (x * y)) =
                  (x + b) * (y + b) * (a + b * x + b * y) * (a + b * x) := by
                show ((x + b) * (y + b) * (a + b * x + b * y) / (x * y)) * ((a + b * x) * (x * y)) = _
                rw [mul_comm' (a + b * x) (x * y), ← mul_assoc', div_mul_cancel' hden2]
              rw [hL, hR, hnum_eq]
            have hne_all : (a + b * x) * (x * y) ≠ 0 := ne_of_gt' (mul_pos' hax_pos (mul_pos' hx hy))
            have hdiv := congrArg (· / ((a + b * x) * (x * y))) hmul_eq
            change V ((a + b * x) / y) x * ((a + b * x) * (x * y)) / ((a + b * x) * (x * y)) =
              V x y * ((a + b * x) * (x * y)) / ((a + b * x) * (x * y)) at hdiv
            rw [mul_div_cancel_right' hne_all, mul_div_cancel_right' hne_all] at hdiv
            exact hdiv
          have hV_const : ∀ n, V (w (n + 1)) (w n) = V (1 + s) 1 := by
            intro n; induction n with
            | zero => rfl
            | succ k ih => rw [hV_inv k, ih]
          -- Compute V(1 + s, 1) - V(1, 1) = (1 + b) * b * s^2 / (1 + s) > 0
          have ha_eq : a = 1 - b := by
            have h := congrArg (· - b) hab1
            change (a + b) - b = 1 - b at h
            rw [sub_def', add_assoc', add_right_neg', add_zero'] at h; exact h
          have hV_gt : V (1 + s) 1 - V 1 1 = (1 + b) * b * (s * s) / (1 + s) := by
            show (1 + s + b) * (1 + b) * (a + b * (1 + s) + b * 1) / ((1 + s) * 1) -
              (1 + b) * (1 + b) * (a + b * 1 + b * 1) / (1 * 1) = _
            rw [mul_one' (1 + s), mul_one' (1 : R), div_one']
            have hne : 1 + s ≠ 0 := ne_of_gt' h1ps_pos
            have h1 : (1 + s + b) * (1 + b) * (a + b * (1 + s) + b * 1) / (1 + s) -
                (1 + b) * (1 + b) * (a + b * 1 + b * 1) =
                ((1 + s + b) * (1 + b) * (a + b * (1 + s) + b * 1) -
                 (1 + b) * (1 + b) * (a + b * 1 + b * 1) * (1 + s)) / (1 + s) := by
              rw [sub_div', mul_div_cancel_right' hne]
            rw [h1]; congr 1
            rw [ha_eq]
            let pL := sSub (sMul (sMul (sAdd (sAdd pC1 pV1) pV0) (sAdd pC1 pV0))
                (sAdd (sAdd (sSub pC1 pV0) (sMul pV0 (sAdd pC1 pV1))) (sMul pV0 pC1)))
              (sMul (sMul (sMul (sAdd pC1 pV0) (sAdd pC1 pV0))
                (sAdd (sAdd (sSub pC1 pV0) (sMul pV0 pC1)) (sMul pV0 pC1))) (sAdd pC1 pV1))
            let pR := sMul (sMul (sAdd pC1 pV0) pV0) (sMul pV1 pV1)
            have hchk : sSub pL pR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := b) (x1 := s) (x2 := 0) (x3 := 0) (x4 := 0) hchk
            simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1] at hev
            exact hev
          -- For any x, y in (1/2, 2), |V x y - V 1 1| <= C * (|x-1| + |y-1|)!
          -- Even simpler: V x y <= V (1+ε) (1+ε) when 1-ε <= x, y <= 1+ε?
          -- Use exact algebraic formula: for x, y > 0,
          -- V x y - V 1 1 = (1 + b)*b * [ (x-1)^2/x + (y-1)^2/y ] + b*b*(x-y)^2/(x*y) + ...?
          -- Actually let's compute (V x y - V 1 1) * (x * y) directly in SPoly with a = 1 - b!
          -- Wait: at x = 1 + dx, y = 1 + dy, (V x y - V 1 1) * (x * y) =
          --   (1+b)*b*(dx^2*(1+dy) + dy^2*(1+dx)) + b^2*(dx - dy)^2 + b*(1-b)*... let's check!
          -- Even simpler: if 1 - ε < x < 1 + ε and 1 - ε < y < 1 + ε with 0 < ε < 1/2:
          --   V x y <= ((1+ε+b)*(1+ε+b)*(a + b*(1+ε) + b*(1+ε))) / ((1-ε)*(1-ε))
          -- Wait: for ε small enough, numerator <= (1+b)^2*(a+2b) + M*ε and denom >= 1 - 2*ε!
          let gapV := (1 + b) * b * (s * s) / (1 + s)
          have hgapV_pos : 0 < gapV :=
            div_pos' (mul_pos' (mul_pos' (add_pos' zero_lt_one' hb_pos) hb_pos) (mul_pos' hs_pos hs_pos)) h1ps_pos
          -- Upper bound on V(x, y) - V(1, 1) when |x - 1| < ε and |y - 1| < ε (0 < ε < 1/2):
          -- Direct bound: if x, y <= 1 + ε and 1/2 <= x, y:
          --   (V x y - V 1 1) * (x * y) = ((x+b)*(y+b)*(a+b*x+b*y) - (1+b)^2*(a+2b)*x*y)
          --   Since a = 1 - b, a + 2b = 1 + b!
          --   Check with SPoly: ((1+dx+b)*(1+dy+b)*(1+b+b*dx+b*dy) - (1+b)^3*(1+dx)*(1+dy))
          --     = b*(1+b)*(dx^2 + dy^2) + b*(1+b)*(dx^2*dy + dy^2*dx) + b^2*(dx - dy)^2 + ...
          --   In particular, for |dx|, |dy| <= ε <= 1:
          --   every monomial has degree >= 2 in (dx, dy) and |monomial| <= ε!
          --   Even simpler: bound V(x, y) <= (1 + ε + b)^2 * (1 + b + 2*b*ε) / (1 - ε)^2!
          --   Check: ((1+ε+b)^2 * (1 + b + 2*b*ε) - (1+b)^3 * (1 - ε)^2)
          --     = ε * [ (1+b)^2*(4 + 4b) + ... ] <= ε * K_V for 0 < ε <= 1/2!
          let KV := (1 + b) * (1 + b) * (1 + b) * (ofNatR 32) + ofNatR 32
          have hKV_pos : 0 < KV := by
            have h32 : (0 : R) < ofNatR 32 := ofNatR_pos' (by omega)
            have h1b3 : 0 ≤ (1 + b) * (1 + b) * (1 + b) :=
              mul_nonneg' (mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' hb_pos))
                (le_of_lt' (add_pos' zero_lt_one' hb_pos))) (le_of_lt' (add_pos' zero_lt_one' hb_pos))
            exact add_pos_of_nonneg_of_pos' (mul_nonneg' h1b3 (le_of_lt' h32)) h32
          let ε := minR (1 / (1 + 1 + 1 + 1)) (gapV / KV)
          have h4pos : (0 : R) < 1 + 1 + 1 + 1 := add_pos' (add_pos' h2pos zero_lt_one') zero_lt_one'
          have hε_pos : 0 < ε := lt_min' (div_pos' zero_lt_one' h4pos) (div_pos' hgapV_pos hKV_pos)
          have hε_le_q : ε ≤ 1 / (1 + 1 + 1 + 1) := min_le_left' _ _
          have hε_le_1 : ε ≤ 1 := by
            have h1 : (1 : R) ≤ 1 + 1 + 1 + 1 := by
              have h := add_le_add_left' (le_of_lt' (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one')) (1 : R)
              rw [add_zero', ← add_assoc', ← add_assoc'] at h; exact h
            have h2 := div_le_div_of_nonneg_left' (le_of_lt' zero_lt_one') zero_lt_one' h1
            rw [div_one'] at h2; exact le_trans' hε_le_q h2
          rcases hw_conv ε hε_pos with ⟨N, hN⟩
          have hx_abs := hN (N + 1) (by omega)
          have hy_abs := hN N (Nat.le_refl N)
          let x := w (N + 1); let y := w N
          have hx_ub : x ≤ 1 + ε := by
            have h1 := le_trans' (le_abs_self' (x - 1)) (le_of_lt' hx_abs)
            have h2 := add_le_add_left' h1 (1 : R)
            rw [sub_def', add_comm' 1 (x + -1), add_assoc', add_left_neg', add_zero'] at h2; exact h2
          have hy_ub : y ≤ 1 + ε := by
            have h1 := le_trans' (le_abs_self' (y - 1)) (le_of_lt' hy_abs)
            have h2 := add_le_add_left' h1 (1 : R)
            rw [sub_def', add_comm' 1 (y + -1), add_assoc', add_left_neg', add_zero'] at h2; exact h2
          have hx_lb : 1 - ε ≤ x := by
            have h1 := le_trans' (neg_le_abs_self' (x - 1)) (le_of_lt' hx_abs)
            have h2 := add_le_add_left' h1 x
            have hL : x + -(x - 1) = 1 := by rw [sub_def', neg_add', neg_neg', ← add_assoc', add_right_neg', zero_add']
            rw [hL] at h2
            have h3 := add_le_add_right' h2 (-ε)
            rw [add_assoc', add_right_neg', add_zero'] at h3; exact h3
          have hy_lb : 1 - ε ≤ y := by
            have h1 := le_trans' (neg_le_abs_self' (y - 1)) (le_of_lt' hy_abs)
            have h2 := add_le_add_left' h1 y
            have hL : y + -(y - 1) = 1 := by rw [sub_def', neg_add', neg_neg', ← add_assoc', add_right_neg', zero_add']
            rw [hL] at h2
            have h3 := add_le_add_right' h2 (-ε)
            rw [add_assoc', add_right_neg', add_zero'] at h3; exact h3
          have h1mε_ge_half : (1 : R) / (1 + 1) ≤ 1 - ε := by
            have h1 : (1 : R) / (1 + 1 + 1 + 1) ≤ (1 : R) / (1 + 1) := by
              have h2 : (1 + 1 : R) ≤ 1 + 1 + 1 + 1 := by
                have h := add_le_add_left' (le_of_lt' h2pos) (1 + 1 : R)
                rw [add_zero', ← add_assoc'] at h; exact h
              exact div_le_div_of_nonneg_left' (le_of_lt' zero_lt_one') h2pos h2
            have h2 := le_trans' hε_le_q h1
            have h3 : (1 : R) - (1 : R) / (1 + 1) = (1 : R) / (1 + 1) := by
              have hne : (1 + 1 : R) ≠ 0 := ne_of_gt' h2pos
              have hmul : ((1 : R) - (1 : R) / (1 + 1)) * (1 + 1) = 1 := by
                rw [sub_mul', one_mul', div_mul_cancel' hne, sub_def', add_assoc', add_right_neg', add_zero']
              have hdiv := congrArg (· / (1 + 1)) hmul
              change ((1 : R) - (1 : R) / (1 + 1)) * (1 + 1) / (1 + 1) = (1 : R) / (1 + 1) at hdiv
              rw [← mul_div_assoc', div_self' hne, mul_one'] at hdiv; exact hdiv
            rw [← h3]
            exact add_le_add_left' (neg_le_neg' h2) 1
          have h1mε_pos : 0 < 1 - ε := lt_of_lt_of_le' (div_pos' zero_lt_one' h2pos) h1mε_ge_half
          -- Bound V x y <= (1+ε+b)^2 * (1+b + 2*b*ε) / (1-ε)^2
          have hV_ub : V x y ≤ (1 + ε + b) * (1 + ε + b) * (1 + b + (1 + 1) * b * ε) / ((1 - ε) * (1 - ε)) := by
            show (x + b) * (y + b) * (a + b * x + b * y) / (x * y) ≤ _
            have h1 : x + b ≤ 1 + ε + b := add_le_add_right' hx_ub b
            have h2 : y + b ≤ 1 + ε + b := add_le_add_right' hy_ub b
            have h3 : a + b * x + b * y ≤ 1 + b + (1 + 1) * b * ε := by
              have h3a : a + b * x + b * y ≤ a + b * (1 + ε) + b * (1 + ε) :=
                add_le_add' (add_le_add_left' (mul_le_mul_of_nonneg_left' hx_ub hb) a)
                  (mul_le_mul_of_nonneg_left' hy_ub hb)
              have h3b : a + b * (1 + ε) + b * (1 + ε) = 1 + b + (1 + 1) * b * ε := by
                rw [ha_eq]
                let p1 := sAdd (sAdd (sSub pC1 pV0) (sMul pV0 (sAdd pC1 pV1))) (sMul pV0 (sAdd pC1 pV1))
                let p2 := sAdd (sAdd pC1 pV0) (sMul (sMul pC2 pV0) pV1)
                have hchk : sSub p1 p2 = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := b) (x1 := ε) (x2 := 0) (x3 := 0) (x4 := 0) hchk
                simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC2, eval_pV0, eval_pV1] at hev
                exact hev
              rw [h3b] at h3a; exact h3a
            have hnum_le : (x + b) * (y + b) * (a + b * x + b * y) ≤
                (1 + ε + b) * (1 + ε + b) * (1 + b + (1 + 1) * b * ε) := by
              have hxb_nn : 0 ≤ x + b := le_of_lt' (add_pos' (hw_pos (N + 1)) hb_pos)
              have hyb_nn : 0 ≤ y + b := le_of_lt' (add_pos' (hw_pos N) hb_pos)
              have h12 : (x + b) * (y + b) ≤ (1 + ε + b) * (1 + ε + b) :=
                le_trans' (mul_le_mul_of_nonneg_right' h1 hyb_nn)
                  (mul_le_mul_of_nonneg_left' h2 (le_of_lt' (add_pos' (add_pos' zero_lt_one' hε_pos) hb_pos)))
              have haxy_nn : 0 ≤ a + b * x + b * y :=
                le_of_lt' (add_pos' (add_pos' ha_pos (mul_pos' hb_pos (hw_pos (N + 1)))) (mul_pos' hb_pos (hw_pos N)))
              exact le_trans' (mul_le_mul_of_nonneg_right' h12 haxy_nn)
                (mul_le_mul_of_nonneg_left' h3
                  (mul_nonneg' (le_of_lt' (add_pos' (add_pos' zero_lt_one' hε_pos) hb_pos))
                    (le_of_lt' (add_pos' (add_pos' zero_lt_one' hε_pos) hb_pos))))
            have hden_ge : (1 - ε) * (1 - ε) ≤ x * y :=
              le_trans' (mul_le_mul_of_nonneg_right' hx_lb (le_of_lt' h1mε_pos))
                (mul_le_mul_of_nonneg_left' hy_lb (le_of_lt' (hw_pos (N + 1))))
            have hnum_nn : 0 ≤ (x + b) * (y + b) * (a + b * x + b * y) :=
              le_of_lt' (mul_pos' (mul_pos' (add_pos' (hw_pos (N + 1)) hb_pos) (add_pos' (hw_pos N) hb_pos))
                (add_pos' (add_pos' ha_pos (mul_pos' hb_pos (hw_pos (N + 1)))) (mul_pos' hb_pos (hw_pos N))))
            exact le_trans' (div_le_div_of_nonneg_left' hnum_nn (mul_pos' h1mε_pos h1mε_pos) hden_ge)
              (div_le_div_of_nonneg_right' hnum_le (mul_pos' h1mε_pos h1mε_pos))
          -- Now show (1+ε+b)^2*(1+b+2*b*ε) - (1+b)^3*(1-ε)^2 < gapV * (1-ε)^2!
          have hV11 : V 1 1 = (1 + b) * (1 + b) * (1 + b) := by
            show (1 + b) * (1 + b) * (a + b * 1 + b * 1) / (1 * 1) = _
            rw [mul_one' (1 : R), div_one', mul_one', ha_eq]
            congr 1
            rw [sub_def', add_assoc' 1 (-b) b, add_left_neg', add_zero']
          -- Check: for 0 < b < 1, 0 < ε <= 1:
          --   (1+ε+b)^2*(1+b+2*b*ε) - (1+b)^3*(1-ε)^2 <= 8 * (1+b)^3 * ε!
          -- Wait: since b <= 1 (from a + b = 1, a > 0), 1 + b <= 2, so (1+ε+b)^2*(1+b+2bε) - (1+b)^3*(1-ε)^2
          -- has polynomial expansion in (b, ε) with ALL terms <= 8 * (1+b)^3 * ε!
          have hpoly_ub : (1 + ε + b) * (1 + ε + b) * (1 + b + (1 + 1) * b * ε) -
              (1 + b) * (1 + b) * (1 + b) * ((1 - ε) * (1 - ε)) ≤
              ofNatR 8 * ((1 + b) * (1 + b) * (1 + b)) * ε := by
            -- Substitute ε <= 1: write 1 = ε + (1 - ε) where 1 - ε >= 0!
            -- Better: check (8*(1+b)^3*ε - [(1+ε+b)^2*(1+b+2bε) - (1+b)^3*(1-ε)^2]) in SPoly with vars (b, ε, 1 - ε)!
            -- At 1 = ε + r (r = 1 - ε >= 0): substitute ε^2 = ε*(1 - r) => just check (8*(1+b)^3*(ε+r)^2*ε - ...)?
            -- Even simpler: (1+ε+b)^2*(1+b+2bε) - (1+b)^3*(1-ε)^2 = ε * P(b, ε) where
            -- P(b, ε) <= 8*(1+b)^3 when ε <= 1 (replace ε by 1 - r with r = 1 - ε >= 0, no: ε = 1 - r has -r).
            -- Just replace 1 by ε + (1 - ε) in 8*(1+b)^3! No, ε <= 1 means ε^2 <= ε and ε^3 <= ε!
            have hε2 : ε * ε ≤ ε := by
              have h := mul_le_mul_of_nonneg_left' hε_le_1 (le_of_lt' hε_pos); rw [mul_one'] at h; exact h
            have hε3 : ε * ε * ε ≤ ε :=
              le_trans' (mul_le_mul_of_nonneg_right' hε2 (le_of_lt' hε_pos)) hε2
            -- Expand LHS explicitly via SPoly:
            -- (1+ε+b)^2*(1+b+2*b*ε) - (1+b)^3*(1-ε)^2 = 4*(1+b)^3*ε + (b^2 + 2*b - b^3)*ε^2 + 2*b*ε^3
            have hExp : (1 + ε + b) * (1 + ε + b) * (1 + b + (1 + 1) * b * ε) -
                (1 + b) * (1 + b) * (1 + b) * ((1 - ε) * (1 - ε)) =
                ((1 + 1) * (1 + 1) * ((1 + b) * (1 + b) * (1 + b))) * ε +
                (b * b + (1 + 1) * b - b * b * b) * (ε * ε) +
                ((1 + 1) * b) * (ε * ε * ε) := by
              let ob := sAdd pC1 pV0
              let p4 := sMul pC2 pC2
              let p1 := sSub (sMul (sMul (sAdd (sAdd pC1 pV1) pV0) (sAdd (sAdd pC1 pV1) pV0))
                  (sAdd ob (sMul (sMul pC2 pV0) pV1)))
                (sMul (sMul (sMul ob ob) ob) (sMul (sSub pC1 pV1) (sSub pC1 pV1)))
              let p2 := sAdd (sAdd (sMul (sMul p4 (sMul (sMul ob ob) ob)) pV1)
                  (sMul (sSub (sAdd (sMul pV0 pV0) (sMul pC2 pV0)) (sMul (sMul pV0 pV0) pV0)) (sMul pV1 pV1)))
                (sMul (sMul pC2 pV0) (sMul (sMul pV1 pV1) pV1))
              have hchk : sSub p1 p2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := b) (x1 := ε) (x2 := 0) (x3 := 0) (x4 := 0) hchk
              simp only [p1, p2, ob, p4, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC2, eval_pV0, eval_pV1] at hev
              exact hev
            rw [hExp]
            have hT2_le : (b * b + (1 + 1) * b - b * b * b) * (ε * ε) ≤ (b * b + (1 + 1) * b) * ε := by
              have hc : b * b + (1 + 1) * b - b * b * b ≤ b * b + (1 + 1) * b := by
                have hnn : 0 ≤ b * b * b := mul_nonneg' (mul_nonneg' hb hb) hb
                have h := add_le_add_left' (neg_le_neg' hnn) (b * b + (1 + 1) * b)
                rw [neg_zero', add_zero'] at h; exact h
              have h1 := mul_le_mul_of_nonneg_right' hc (mul_nonneg' (le_of_lt' hε_pos) (le_of_lt' hε_pos))
              have h2 := mul_le_mul_of_nonneg_left' hε2
                (add_nonneg' (mul_nonneg' hb hb) (mul_nonneg' (le_of_lt' h2pos) hb))
              exact le_trans' h1 h2
            have hT3_le : ((1 + 1) * b) * (ε * ε * ε) ≤ ((1 + 1) * b) * ε :=
              mul_le_mul_of_nonneg_left' hε3 (mul_nonneg' (le_of_lt' h2pos) hb)
            have hsum_le := add_le_add' (add_le_add_left' hT2_le ((1 + 1) * (1 + 1) * ((1 + b) * (1 + b) * (1 + b)) * ε)) hT3_le
            refine le_trans' hsum_le ?_
            have hcoeff : ((1 + 1) * (1 + 1) * ((1 + b) * (1 + b) * (1 + b))) +
                (b * b + (1 + 1) * b) + (1 + 1) * b ≤ ofNatR 8 * ((1 + b) * (1 + b) * (1 + b)) := by
              have h8 : ofNatR (R := R) 8 = (1 + 1) * (1 + 1) * (1 + 1) := by
                show (0 : R) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = _
                rw [zero_add']
                let p1 := sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd pC1 pC1) pC1) pC1) pC1) pC1) pC1) pC1
                let p2 := sMul (sMul pC2 pC2) pC2
                have hchk : sSub p1 p2 = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := 0) (x1 := 0) (x2 := 0) (x3 := 0) (x4 := 0) hchk
                simp only [p1, p2, eval_sAdd, eval_sMul, eval_pC1, eval_pC2] at hev; exact hev
              rw [h8]
              have hdiff : (1 + 1) * (1 + 1) * (1 + 1) * ((1 + b) * (1 + b) * (1 + b)) -
                  (((1 + 1) * (1 + 1) * ((1 + b) * (1 + b) * (1 + b))) +
                   (b * b + (1 + 1) * b) + (1 + 1) * b) =
                  (1 + 1) * (1 + 1) + (1 + 1) * (1 + 1) * (1 + 1) * b +
                  ((1 + 1) * (1 + 1) * (1 + 1) + (1 + 1 + 1)) * (b * b) +
                  (1 + 1) * (1 + 1) * (b * b * b) := by
                let ob := sAdd pC1 pV0; let p4 := sMul pC2 pC2; let p8 := sMul p4 pC2; let p11 := sAdd p8 (sAdd pC2 pC1)
                let p1 := sSub (sMul p8 (sMul (sMul ob ob) ob))
                  (sAdd (sAdd (sMul p4 (sMul (sMul ob ob) ob)) (sAdd (sMul pV0 pV0) (sMul pC2 pV0))) (sMul pC2 pV0))
                let p2 := sAdd (sAdd (sAdd p4 (sMul p8 pV0)) (sMul p11 (sMul pV0 pV0)))
                  (sMul p4 (sMul (sMul pV0 pV0) pV0))
                have hchk : sSub p1 p2 = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := b) (x1 := 0) (x2 := 0) (x3 := 0) (x4 := 0) hchk
                simp only [p1, p2, ob, p4, p8, p11, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC2, eval_pV0] at hev
                exact hev
              have hnn : 0 ≤ (1 + 1) * (1 + 1) + (1 + 1) * (1 + 1) * (1 + 1) * b +
                  ((1 + 1) * (1 + 1) * (1 + 1) + (1 + 1 + 1)) * (b * b) +
                  (1 + 1) * (1 + 1) * (b * b * b) := by
                have h4p : (0 : R) ≤ (1 + 1) * (1 + 1) := mul_nonneg' (le_of_lt' h2pos) (le_of_lt' h2pos)
                have h8p : (0 : R) ≤ (1 + 1) * (1 + 1) * (1 + 1) := mul_nonneg' h4p (le_of_lt' h2pos)
                have h11p : (0 : R) ≤ (1 + 1) * (1 + 1) * (1 + 1) + (1 + 1 + 1) :=
                  add_nonneg' h8p (le_of_lt' (add_pos' h2pos zero_lt_one'))
                exact add_nonneg' (add_nonneg' (add_nonneg' h4p (mul_nonneg' h8p hb))
                  (mul_nonneg' h11p (mul_nonneg' hb hb))) (mul_nonneg' h4p (mul_nonneg' (mul_nonneg' hb hb) hb))
              rw [← hdiff] at hnn
              exact le_of_sub_nonneg' hnn
            have hfac := mul_le_mul_of_nonneg_right' hcoeff (le_of_lt' hε_pos)
            rw [right_distrib', right_distrib'] at hfac
            exact hfac
          -- Now divide by (1 - ε)^2 >= 1/4:
          have h1mε_sq_ge : (1 : R) / (1 + 1 + 1 + 1) ≤ (1 - ε) * (1 - ε) := by
            have h1 := le_trans' (mul_le_mul_of_nonneg_right' h1mε_ge_half (le_of_lt' (div_pos' zero_lt_one' h2pos)))
              (mul_le_mul_of_nonneg_left' h1mε_ge_half (le_of_lt' h1mε_pos))
            have h2 : ((1 : R) / (1 + 1)) * ((1 : R) / (1 + 1)) = (1 : R) / (1 + 1 + 1 + 1) := by
              have hne2 : (1 + 1 : R) ≠ 0 := ne_of_gt' h2pos
              have h4eq : (1 + 1 : R) * (1 + 1) = 1 + 1 + 1 + 1 := by
                rw [left_distrib', mul_one', ← add_assoc']
              rw [← h4eq]
              have hne4 : (1 + 1 : R) * (1 + 1) ≠ 0 := ne_of_gt' (mul_pos' h2pos h2pos)
              have hmul : ((1 : R) / (1 + 1)) * ((1 : R) / (1 + 1)) * ((1 + 1) * (1 + 1)) = 1 := by
                rw [mul_assoc', ← mul_assoc' ((1 : R) / (1 + 1)) (1 + 1) (1 + 1), div_mul_cancel' hne2,
                    one_mul', div_mul_cancel' hne2]
              have hdiv := congrArg (· / ((1 + 1) * (1 + 1))) hmul
              change ((1 : R) / (1 + 1)) * ((1 : R) / (1 + 1)) * ((1 + 1) * (1 + 1)) / ((1 + 1) * (1 + 1)) =
                (1 : R) / ((1 + 1) * (1 + 1)) at hdiv
              rw [mul_div_cancel_right' hne4] at hdiv; exact hdiv
            rw [h2] at h1; exact h1
          have hV_diff_lt : V x y - V 1 1 < gapV := by
            have h1 : V x y - V 1 1 ≤
                ((1 + ε + b) * (1 + ε + b) * (1 + b + (1 + 1) * b * ε) -
                 (1 + b) * (1 + b) * (1 + b) * ((1 - ε) * (1 - ε))) / ((1 - ε) * (1 - ε)) := by
              have hne : (1 - ε) * (1 - ε) ≠ 0 := ne_of_gt' (mul_pos' h1mε_pos h1mε_pos)
              rw [sub_div', mul_div_cancel_right' hne, ← hV11]
              exact add_le_add_right' hV_ub (-V 1 1)
            have h2 : ((1 + ε + b) * (1 + ε + b) * (1 + b + (1 + 1) * b * ε) -
                (1 + b) * (1 + b) * (1 + b) * ((1 - ε) * (1 - ε))) / ((1 - ε) * (1 - ε)) ≤
                (ofNatR 8 * ((1 + b) * (1 + b) * (1 + b)) * ε) / (1 / (1 + 1 + 1 + 1)) := by
              have hnum_le := hpoly_ub
              have hR_nn : 0 ≤ ofNatR 8 * ((1 + b) * (1 + b) * (1 + b)) * ε :=
                mul_nonneg' (mul_nonneg' (ofNatR_nonneg 8)
                  (mul_nonneg' (mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' hb_pos))
                    (le_of_lt' (add_pos' zero_lt_one' hb_pos))) (le_of_lt' (add_pos' zero_lt_one' hb_pos))))
                  (le_of_lt' hε_pos)
              exact le_trans' (div_le_div_of_nonneg_right' hnum_le (mul_pos' h1mε_pos h1mε_pos))
                (div_le_div_of_nonneg_left' hR_nn (div_pos' zero_lt_one' h4pos) h1mε_sq_ge)
            have h3 : (ofNatR 8 * ((1 + b) * (1 + b) * (1 + b)) * ε) / (1 / (1 + 1 + 1 + 1)) =
                ((1 + b) * (1 + b) * (1 + b) * ofNatR 32) * ε := by
              have hne4 : (1 + 1 + 1 + 1 : R) ≠ 0 := ne_of_gt' h4pos
              have hne_inv : 1 / (1 + 1 + 1 + 1 : R) ≠ 0 := ne_of_gt' (div_pos' zero_lt_one' h4pos)
              have h32 : ofNatR (R := R) 8 * (1 + 1 + 1 + 1) = ofNatR 32 := by
                have h4eq : (1 + 1 + 1 + 1 : R) = ofNatR 4 := by
                  show 1 + 1 + 1 + 1 = 0 + 1 + 1 + 1 + 1; rw [zero_add']
                rw [h4eq, ← ofNatR_mul]
              have hmul : ∀ u : R, u / (1 / (1 + 1 + 1 + 1)) = u * (1 + 1 + 1 + 1) := by
                intro u
                have hm : (u / (1 / (1 + 1 + 1 + 1))) * (1 / (1 + 1 + 1 + 1)) =
                    (u * (1 + 1 + 1 + 1)) * (1 / (1 + 1 + 1 + 1)) := by
                  rw [div_mul_cancel' hne_inv, mul_assoc', mul_div_cancel' hne4, mul_one']
                have hd := congrArg (· * (1 + 1 + 1 + 1)) hm
                change (u / (1 / (1 + 1 + 1 + 1))) * (1 / (1 + 1 + 1 + 1)) * (1 + 1 + 1 + 1) =
                  (u * (1 + 1 + 1 + 1)) * (1 / (1 + 1 + 1 + 1)) * (1 + 1 + 1 + 1) at hd
                rw [mul_assoc', mul_assoc', div_mul_cancel' hne4, mul_one', mul_one'] at hd; exact hd
              rw [hmul, ← h32]
              let p1 := sMul (sMul (sMul pV0 pV1) pV2) pV3
              let p2 := sMul (sMul pV1 (sMul pV0 pV3)) pV2
              have hchk : sSub p1 p2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := ofNatR 8) (x1 := (1 + b) * (1 + b) * (1 + b))
                (x2 := ε) (x3 := 1 + 1 + 1 + 1) (x4 := 0) hchk
              simp only [p1, p2, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
            have h4 : ((1 + b) * (1 + b) * (1 + b) * ofNatR 32) * ε < KV * ε := by
              have hlt : (1 + b) * (1 + b) * (1 + b) * ofNatR 32 < KV := by
                have h := add_lt_add_left' (ofNatR_pos' (R := R) (n := 32) (by omega))
                  ((1 + b) * (1 + b) * (1 + b) * ofNatR 32)
                rw [add_zero'] at h; exact h
              exact mul_lt_mul_of_pos_right' hlt hε_pos
            have h5 : KV * ε ≤ gapV := by
              have h := mul_le_mul_of_nonneg_left' (min_le_right' (1 / (1 + 1 + 1 + 1)) (gapV / KV)) (le_of_lt' hKV_pos)
              rw [mul_div_cancel' (ne_of_gt' hKV_pos)] at h; exact h
            rw [h3] at h2
            exact lt_of_le_of_lt' (le_trans' h1 h2) (lt_of_lt_of_le' h4 h5)
          -- Contradiction: V x y = V (1 + s) 1 so V x y - V 1 1 = gapV!
          have heq_const : V x y = V (1 + s) 1 := hV_const N
          rw [heq_const, hV_gt] at hV_diff_lt
          exact absurd hV_diff_lt (lt_irrefl' gapV)
  -- Part 2: Prove g < d + b + 2 ∨ (g = d + b + 2 ∧ 1 < e)
  refine ⟨hdeg_pos, ?_⟩
  cases lt_or_ge' g (d + b + (1 + 1)) with
  | inl hlt => exact Or.inl hlt
  | inr hge =>
    cases lt_or_ge' (d + b + (1 + 1)) g with
    | inr hle =>
      -- g = d + b + 2
      have hg_eq : g = d + b + (1 + 1) := le_antisymm' hle hge
      right
      refine ⟨hg_eq, ?_⟩
      -- Show 1 < e
      have he_eq : e = a + (b + b) + 1 := by
        have h1 : a + b + (d + b + (1 + 1)) = d + e + 1 := by rw [← hg_eq]; exact heq
        -- Cancel d and 1
        have h2 : d + (a + (b + b) + 1) + 1 = d + e + 1 := by
          let pL := sAdd (sAdd pV3 (sAdd (sAdd pV0 (sAdd pV1 pV1)) pC1)) pC1
          let pR := sAdd (sAdd pV0 pV1) (sAdd (sAdd pV3 pV1) (sAdd pC1 pC1))
          have hchk : sSub pL pR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := 0) (x3 := d) (x4 := 0) hchk
          simp only [pL, pR, eval_sAdd, eval_pC1, eval_pV0, eval_pV1, eval_pV3] at hev
          rw [hev]; exact h1
        have h3 := congrArg (· + (-d + -1)) h2
        change d + (a + (b + b) + 1) + 1 + (-d + -1) = d + e + 1 + (-d + -1) at h3
        have hcancel : ∀ x : R, d + x + 1 + (-d + -1) = x := by
          intro x
          let pL := sAdd (sAdd (sAdd pV0 pV1) pC1) (sAdd (sNeg pV0) (sNeg pC1))
          have hchk : sSub pL pV1 = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := x) (x2 := 0) (x3 := 0) (x4 := 0) hchk
          simp only [pL, eval_sAdd, eval_sNeg, eval_pC1, eval_pV0, eval_pV1] at hev
          exact hev
        rw [hcancel, hcancel] at h3
        exact h3.symm
      cases lt_or_ge' (1 : R) e with
      | inl h => exact h
      | inr he_le =>
        -- e <= 1 with e = a + 2b + 1 forces a = 0, b = 0, e = 1, g = d + 2 -> period-2 orbit!
        have ha0 : a = 0 := by
          cases lt_or_ge' (0 : R) a with
          | inr h => exact le_antisymm' h ha
          | inl h =>
            have h1 : 1 < e := by
              rw [he_eq]
              have h2 := add_pos_of_pos_of_nonneg' h (add_nonneg' hb hb)
              have h3 := add_lt_add_right' h2 (1 : R); rw [zero_add'] at h3; exact h3
            exact absurd h1 (not_lt_of_ge' he_le)
        have hb0 : b = 0 := by
          cases lt_or_ge' (0 : R) b with
          | inr h => exact le_antisymm' h hb
          | inl h =>
            have h1 : 1 < e := by
              rw [he_eq, ha0, zero_add']
              have h3 := add_lt_add_right' (add_pos' h h) (1 : R); rw [zero_add'] at h3; exact h3
            exact absurd h1 (not_lt_of_ge' he_le)
        have he1 : e = 1 := by rw [he_eq, ha0, hb0, add_zero', zero_add', zero_add']
        have hg_d2 : g = d + (1 + 1) := by rw [hg_eq, hb0, add_zero']
        -- Prime period-2 orbit: w 0 = 1 - s, w 1 = 1 + s!
        let w := mkNormOrbit a b g d e (1 - s) (1 + s)
        have hw_rec : ∀ n, w (n + 2) = (a + b * w (n + 1) + g * w n) / (d + e * w (n + 1) + w n) :=
          mkNormOrbit_rec a b g d e (1 - s) (1 + s)
        have hw_per2 : ∀ k, w (2 * k) = 1 - s ∧ w (2 * k + 1) = 1 + s := by
          intro k; induction k with
          | zero => exact ⟨rfl, rfl⟩
          | succ k ih =>
            have hsum1 : (1 + s) + (1 - s) = 1 + 1 := by
              rw [sub_def', add_assoc' 1 s (1 + -s), add_comm' s (1 + -s), add_assoc' 1 (-s) s,
                  add_left_neg', add_zero']
            have hsum2 : (1 - s) + (1 + s) = 1 + 1 := by rw [add_comm', hsum1]
            have hden_pos : 0 < d + (1 + 1) := add_pos_of_nonneg_of_pos' hd h2pos
            have heven : w (2 * (k + 1)) = 1 - s := by
              have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
              rw [hidx, hw_rec (2 * k), ha0, hb0, he1, hg_d2, zero_add', zero_mul', zero_add',
                  one_mul', ih.1, ih.2, add_assoc' d (1 + s) (1 - s), hsum1,
                  mul_comm' (d + (1 + 1)) (1 - s), ← mul_div_assoc', div_self' (ne_of_gt' hden_pos), mul_one']
            have hodd : w (2 * (k + 1) + 1) = 1 + s := by
              have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
              have hidx2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
              rw [hidx, hw_rec (2 * k + 1), hidx2, ha0, hb0, he1, hg_d2, zero_add', zero_mul', zero_add',
                  one_mul', heven, ih.2, add_assoc' d (1 - s) (1 + s), hsum2,
                  mul_comm' (d + (1 + 1)) (1 + s), ← mul_div_assoc', div_self' (ne_of_gt' hden_pos), mul_one']
            exact ⟨heven, hodd⟩
        have hw0_abs : absR (w 0 - 1) < δ := by
          show absR ((1 - s) - 1) < δ
          have h1 : (1 - s) - 1 = -s := by rw [sub_def', sub_def', add_comm' 1 (-s), add_assoc', add_right_neg', add_zero']
          rw [h1, absR_neg', absR_of_pos' hs_pos]; exact hs_lt_δ
        have hw1_abs : absR (w 1 - 1) < δ := by
          show absR ((1 + s) - 1) < δ
          have h1 : (1 + s) - 1 = s := by rw [sub_def', add_comm' 1 s, add_assoc', add_right_neg', add_zero']
          rw [h1, absR_of_pos' hs_pos]; exact hs_lt_δ
        rcases hδ w h1ms_pos h1ps_pos hw0_abs hw1_abs hw_rec s hs_pos with ⟨N, hN⟩
        have ha1 := hN (2 * N + 1) (by omega)
        rw [(hw_per2 N).2] at ha1
        have h1 : (1 + s) - 1 = s := by rw [sub_def', add_comm' 1 s, add_assoc', add_right_neg', add_zero']
        rw [h1, absR_of_pos' hs_pos] at ha1
        exact absurd ha1 (lt_irrefl' s)
    | inl hgt =>
      -- g > d + b + 2: alternating orbit w 0 = 1 + s, w 1 = 1 - s cannot converge to 1!
      have hg_gt1 : 1 < g := by
        have h1 : 1 < d + b + (1 + 1) := by
          have h2 := add_pos_of_nonneg_of_pos' (add_nonneg' hd hb) zero_lt_one'
          have h3 := add_lt_add_right' h2 (1 : R); rw [zero_add', add_assoc'] at h3; exact h3
        exact lt_trans' h1 hgt
      have hgm1_pos : 0 < g - 1 := sub_pos_of_lt' hg_gt1
      have hemb_pos : 0 < e - b := by
        -- e - b = g - d - 1 + a > b + 1 + a > 0!
        have hid : e - b = (g - (d + b + (1 + 1))) + a + b + 1 := by
          have hL2 : (a + b + g) - (d + b + 1) = (g - (d + b + (1 + 1))) + a + b + 1 := by
            let p1 := sSub (sAdd (sAdd pV0 pV1) pV2) (sAdd (sAdd pV3 pV1) pC1)
            let p2 := sAdd (sAdd (sAdd (sSub pV2 (sAdd (sAdd pV3 pV1) (sAdd pC1 pC1))) pV0) pV1) pC1
            have hchk : sSub p1 p2 = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := d) (x4 := 0) hchk
            simp only [p1, p2, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
            exact hev
          have hR2 : (d + e + 1) - (d + b + 1) = e - b := by
            let p1 := sSub (sAdd (sAdd pV3 pV4) pC1) (sAdd (sAdd pV3 pV1) pC1)
            let p2 := sSub pV4 pV1
            have hchk : sSub p1 p2 = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := 0) (x1 := b) (x2 := 0) (x3 := d) (x4 := e) hchk
            simp only [p1, p2, eval_sAdd, eval_sSub, eval_pC1, eval_pV1, eval_pV3, eval_pV4] at hev
            exact hev
          have h3 := congrArg (· - (d + b + 1)) heq
          change (a + b + g) - (d + b + 1) = (d + e + 1) - (d + b + 1) at h3
          rw [hL2, hR2] at h3; exact h3.symm
        rw [hid]
        exact add_pos' (add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' (sub_pos_of_lt' hgt) ha) hb) zero_lt_one'
      -- Helper: exact step difference (a + b*x + g*y)/(d + e*x + y) - 1 = ((e - b)*(1 - x) + (g - 1)*(y - 1))/(d + e*x + y)
      have hstep_sub : ∀ x y : R, 0 < d + e * x + y →
          (a + b * x + g * y) / (d + e * x + y) - 1 =
          ((e - b) * (1 - x) + (g - 1) * (y - 1)) / (d + e * x + y) := by
        intro x y hden
        have hne : d + e * x + y ≠ 0 := ne_of_gt' hden
        have hdiv1 : (a + b * x + g * y) / (d + e * x + y) - 1 =
            ((a + b * x + g * y) - (d + e * x + y)) / (d + e * x + y) := by
          rw [sub_div', div_self' hne]
        rw [hdiv1]; congr 1
        have ha_eq : a = d + e + 1 - b - g := by
          have h := congrArg (· - b - g) heq
          have hL : (a + b + g) - b - g = a := by
            let p1 := sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV1) pV2
            have hchk : sSub p1 pV0 = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
            simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
          rw [hL] at h; exact h
        rw [ha_eq]
        have h2 : ∀ p1 p2 q1 q2 : R, (p1 + p2) - (q1 + q2) = (p1 - q1) + (p2 - q2) := by
          intro p1 p2 q1 q2
          let s1 := sSub (sAdd pV0 pV1) (sAdd pV2 pV3)
          let s2 := sAdd (sSub pV0 pV2) (sSub pV1 pV3)
          have hchk : sSub s1 s2 = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := p1) (x1 := p2) (x2 := q1) (x3 := q2) (x4 := 0) hchk
          simp only [s1, s2, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
          exact hev
        rw [h2 (d + e + 1 - b - g + b * x) (g * y) (d + e * x) y,
            h2 (d + e + 1 - b - g) (b * x) d (e * x)]
        rw [mul_sub', mul_one', mul_sub', mul_one', sub_mul', sub_mul', one_mul']
        have hbx : b * x - e * x = -(e * x - b * x) := by
          rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        rw [hbx]
        have hL3 : ((d + e + 1 - b - g) - d) + -(e * x - b * x) =
            (e - b) - (e * x - b * x) - (g - 1) := by
          let s1 := sAdd (sSub (sSub (sSub (sAdd (sAdd pV0 pV1) pC1) pV2) pV3) pV0) (sNeg pV4)
          let s2 := sSub (sSub (sSub pV1 pV2) pV4) (sSub pV3 pC1)
          have hchk : sSub s1 s2 = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := b) (x3 := g) (x4 := e * x - b * x) hchk
          simp only [s1, s2, eval_sAdd, eval_sSub, eval_sNeg, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
          exact hev
        rw [hL3]
        let s1 := sAdd (sSub (sSub pV0 pV1) pV2) pV3
        let s2 := sAdd (sSub pV0 pV1) (sSub pV3 pV2)
        have hchk : sSub s1 s2 = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := e - b) (x1 := e * x - b * x) (x2 := g - 1) (x3 := g * y - y) (x4 := 0) hchk
        simp only [s1, s2, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
        exact hev
      -- Start alternating orbit w 0 = 1 + s, w 1 = 1 - s
      let w := mkNormOrbit a b g d e (1 + s) (1 - s)
      have hw_rec : ∀ n, w (n + 2) = (a + b * w (n + 1) + g * w n) / (d + e * w (n + 1) + w n) :=
        mkNormOrbit_rec a b g d e (1 + s) (1 - s)
      have hw_pos_alt : ∀ k, (0 < w (2 * k) ∧ 1 < w (2 * k)) ∧ (0 < w (2 * k + 1) ∧ w (2 * k + 1) < 1) := by
        intro k; induction k with
        | zero =>
          refine ⟨⟨h1ps_pos, ?_⟩, ⟨h1ms_pos, ?_⟩⟩
          · have h := add_lt_add_left' hs_pos (1 : R); rw [add_zero'] at h; exact h
          · exact lt_of_sub_pos' (by
              have hid : 1 - (1 - s) = s := by rw [sub_def', sub_def', neg_add', neg_neg', ← add_assoc', add_right_neg', zero_add']
              show 0 < 1 - (1 - s); rw [hid]; exact hs_pos)
        | succ k ih =>
          have hden1 : 0 < d + e * w (2 * k + 1) + w (2 * k) :=
            add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' ih.2.1))) ih.1.1
          have h2k2_gt : 1 < w (2 * (k + 1)) := by
            have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
            rw [hidx, hw_rec (2 * k)]
            have hsub := hstep_sub (w (2 * k + 1)) (w (2 * k)) hden1
            have hpos : 0 < ((e - b) * (1 - w (2 * k + 1)) + (g - 1) * (w (2 * k) - 1)) /
                (d + e * w (2 * k + 1) + w (2 * k)) :=
              div_pos' (add_pos' (mul_pos' hemb_pos (sub_pos_of_lt' ih.2.2))
                (mul_pos' hgm1_pos (sub_pos_of_lt' ih.1.2))) hden1
            rw [← hsub] at hpos; exact lt_of_sub_pos' hpos
          have h2k2_pos : 0 < w (2 * (k + 1)) := lt_trans' zero_lt_one' h2k2_gt
          have hden2 : 0 < d + e * w (2 * (k + 1)) + w (2 * k + 1) :=
            add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' h2k2_pos))) ih.2.1
          have h2k3_lt : w (2 * (k + 1) + 1) < 1 := by
            have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
            have hidx2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
            rw [hidx, hw_rec (2 * k + 1), hidx2]
            have hsub := hstep_sub (w (2 * (k + 1))) (w (2 * k + 1)) hden2
            have hneg_num : 0 < (e - b) * (w (2 * (k + 1)) - 1) + (g - 1) * (1 - w (2 * k + 1)) :=
              add_pos' (mul_pos' hemb_pos (sub_pos_of_lt' h2k2_gt))
                (mul_pos' hgm1_pos (sub_pos_of_lt' ih.2.2))
            have hneg_eq : 1 - (a + b * w (2 * (k + 1)) + g * w (2 * k + 1)) / (d + e * w (2 * (k + 1)) + w (2 * k + 1)) =
                ((e - b) * (w (2 * (k + 1)) - 1) + (g - 1) * (1 - w (2 * k + 1))) / (d + e * w (2 * (k + 1)) + w (2 * k + 1)) := by
              have h1 : ∀ u : R, 1 - u = -(u - 1) := fun u => by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
              rw [h1, hsub, ← neg_div']
              congr 1
              have h2 : ∀ p q : R, -(p * (1 - q)) = p * (q - 1) := fun p q => by
                rw [← mul_neg', sub_def', neg_add', neg_neg', add_comm']; rfl
              have h3 : ∀ p q : R, -(p * (q - 1)) = p * (1 - q) := fun p q => by
                rw [← mul_neg', sub_def', neg_add', neg_neg', add_comm']; rfl
              rw [neg_add', h2, h3]
            exact lt_of_sub_pos' (by rw [hneg_eq]; exact div_pos' hneg_num hden2)
          have h2k3_pos : 0 < w (2 * (k + 1) + 1) := by
            have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
            have hidx2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
            rw [hidx, hw_rec (2 * k + 1), hidx2]
            have hnum_pos : 0 < a + b * w (2 * (k + 1)) + g * w (2 * k + 1) :=
              add_pos_of_nonneg_of_pos' (add_nonneg' ha (mul_nonneg' hb (le_of_lt' h2k2_pos)))
                (mul_pos' (lt_trans' zero_lt_one' hg_gt1) ih.2.1)
            exact div_pos' hnum_pos hden2
          exact ⟨⟨h2k2_pos, h2k2_gt⟩, ⟨h2k3_pos, h2k3_lt⟩⟩
      -- Now use convergence w n → 1 to get a contradiction!
      have hw0_abs : absR (w 0 - 1) < δ := by
        show absR ((1 + s) - 1) < δ
        have h1 : (1 + s) - 1 = s := by rw [sub_def', add_comm' 1 s, add_assoc', add_right_neg', add_zero']
        rw [h1, absR_of_pos' hs_pos]; exact hs_lt_δ
      have hw1_abs : absR (w 1 - 1) < δ := by
        show absR ((1 - s) - 1) < δ
        have h1 : (1 - s) - 1 = -s := by rw [sub_def', sub_def', add_comm' 1 (-s), add_assoc', add_right_neg', add_zero']
        rw [h1, absR_neg', absR_of_pos' hs_pos]; exact hs_lt_δ
      have hw_conv := hδ w h1ps_pos h1ms_pos hw0_abs hw1_abs hw_rec
      -- Gap: (e - b) + (g - 1) - (d + e + 1) = g - (d + b + 2) > 0!
      let gap := g - (d + b + (1 + 1))
      have hgap_pos : 0 < gap := sub_pos_of_lt' hgt
      have hgap_eq : (e - b) + (g - 1) = (d + e + 1) + gap := by
        let p1 := sAdd (sSub pV4 pV1) (sSub pV2 pC1)
        let p2 := sAdd (sAdd (sAdd pV3 pV4) pC1) (sSub pV2 (sAdd (sAdd pV3 pV1) (sAdd pC1 pC1)))
        have hchk : sSub p1 p2 = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := 0) (x1 := b) (x2 := g) (x3 := d) (x4 := e) hchk
        simp only [p1, p2, eval_sAdd, eval_sSub, eval_pC1, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
        exact hev
      let ε0 := gap / ((1 + 1) * (e + 1))
      have he1_pos : 0 < e + 1 := add_pos_of_nonneg_of_pos' he zero_lt_one'
      have hε0_pos : 0 < ε0 := div_pos' hgap_pos (mul_pos' h2pos he1_pos)
      rcases hw_conv ε0 hε0_pos with ⟨N0, hN0⟩
      let N := 2 * N0
      let m := minR (w N - 1) (1 - w (N + 1))
      have hm_pos : 0 < m := lt_min' (sub_pos_of_lt' (hw_pos_alt N0).1.2) (sub_pos_of_lt' (hw_pos_alt N0).2.2)
      -- Prove by induction that for all k, m <= w (N + 2k) - 1 and m <= 1 - w (N + 2k + 1)!
      have hge_m : ∀ k, m ≤ w (2 * (N0 + k)) - 1 ∧ m ≤ 1 - w (2 * (N0 + k) + 1) := by
        intro k; induction k with
        | zero =>
          have h0 : 2 * (N0 + 0) = N := by omega
          rw [h0]; exact ⟨min_le_left' _ _, min_le_right' _ _⟩
        | succ k ih =>
          have hden_lt : ∀ n, N ≤ n → d + e * w (n + 1) + w n < (e - b) + (g - 1) := by
            intro n hn
            have h1 : w (n + 1) < 1 + ε0 := by
              have ha1 := hN0 (n + 1) (by omega)
              have hle := le_trans' (le_abs_self' (w (n + 1) - 1)) (le_of_lt' ha1)
              have hlt := lt_of_le_of_lt' (le_abs_self' (w (n + 1) - 1)) ha1
              have h2 := add_lt_add_left' hlt (1 : R)
              rw [sub_def', add_comm' 1 (w (n + 1) + -1), add_assoc', add_left_neg', add_zero'] at h2
              exact h2
            have h2 : w n < 1 + ε0 := by
              have ha1 := hN0 n (by omega)
              have hlt := lt_of_le_of_lt' (le_abs_self' (w n - 1)) ha1
              have h3 := add_lt_add_left' hlt (1 : R)
              rw [sub_def', add_comm' 1 (w n + -1), add_assoc', add_left_neg', add_zero'] at h3
              exact h3
            have h3 : d + e * w (n + 1) + w n < d + e * (1 + ε0) + (1 + ε0) := by
              have he1 := mul_le_mul_of_nonneg_left' (le_of_lt' h1) he
              exact add_lt_add_of_le_of_lt' (add_le_add_left' he1 d) h2
            have h4 : d + e * (1 + ε0) + (1 + ε0) = (d + e + 1) + (e + 1) * ε0 := by
              rw [left_distrib', mul_one', right_distrib', one_mul']
              let p1 := sAdd (sAdd pV0 (sAdd pV1 (sMul pV1 pV2))) (sAdd pC1 pV2)
              let p2 := sAdd (sAdd (sAdd pV0 pV1) pC1) (sAdd (sMul pV1 pV2) pV2)
              have hchk : sSub p1 p2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := ε0) (x3 := 0) (x4 := 0) hchk
              simp only [p1, p2, eval_sAdd, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2] at hev
              exact hev
            have h5 : (e + 1) * ε0 < gap := by
              have hmul : (e + 1) * ε0 = gap / (1 + 1) := by
                show (e + 1) * (gap / ((1 + 1) * (e + 1))) = gap / (1 + 1)
                have hne1 : e + 1 ≠ 0 := ne_of_gt' he1_pos
                have hne2 : (1 + 1 : R) ≠ 0 := ne_of_gt' h2pos
                have hne3 : (1 + 1) * (e + 1) ≠ 0 := ne_of_gt' (mul_pos' h2pos he1_pos)
                have h6 : (e + 1) * (gap / ((1 + 1) * (e + 1))) * ((1 + 1) * (e + 1)) =
                    (gap / (1 + 1)) * ((1 + 1) * (e + 1)) := by
                  rw [mul_assoc', div_mul_cancel' hne3, mul_comm' (e + 1) gap,
                      ← mul_assoc' (gap / (1 + 1)) (1 + 1) (e + 1), div_mul_cancel' hne2]
                have h7 := congrArg (· / ((1 + 1) * (e + 1))) h6
                change (e + 1) * (gap / ((1 + 1) * (e + 1))) * ((1 + 1) * (e + 1)) / ((1 + 1) * (e + 1)) =
                  (gap / (1 + 1)) * ((1 + 1) * (e + 1)) / ((1 + 1) * (e + 1)) at h7
                rw [mul_div_cancel_right' hne3, mul_div_cancel_right' hne3] at h7
                exact h7
              rw [hmul]
              have h := mul_lt_mul_of_pos_left' (add_lt_add_left' zero_lt_one' (1 : R)) (div_pos' hgap_pos h2pos)
              rw [add_zero', mul_one', mul_comm' (gap / (1 + 1)) (1 + 1), mul_div_cancel' (ne_of_gt' h2pos)] at h
              exact h
            rw [h4] at h3
            rw [hgap_eq]
            exact lt_trans' h3 (add_lt_add_left' h5 (d + e + 1))
          have hden1 : 0 < d + e * w (2 * (N0 + k) + 1) + w (2 * (N0 + k)) :=
            add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' (hw_pos_alt (N0 + k)).2.1)))
              (hw_pos_alt (N0 + k)).1.1
          have hge1 : m ≤ w (2 * (N0 + (k + 1))) - 1 := by
            have hidx : 2 * (N0 + (k + 1)) = 2 * (N0 + k) + 2 := by omega
            rw [hidx, hw_rec (2 * (N0 + k)), hstep_sub _ _ hden1]
            have hnum : ((e - b) + (g - 1)) * m ≤
                (e - b) * (1 - w (2 * (N0 + k) + 1)) + (g - 1) * (w (2 * (N0 + k)) - 1) := by
              rw [right_distrib']
              exact add_le_add' (mul_le_mul_of_nonneg_left' ih.2 (le_of_lt' hemb_pos))
                (mul_le_mul_of_nonneg_left' ih.1 (le_of_lt' hgm1_pos))
            have hdl := le_of_lt' (hden_lt (2 * (N0 + k)) (by omega))
            have hmul : m * (d + e * w (2 * (N0 + k) + 1) + w (2 * (N0 + k))) ≤
                (e - b) * (1 - w (2 * (N0 + k) + 1)) + (g - 1) * (w (2 * (N0 + k)) - 1) :=
              le_trans' (mul_le_mul_of_nonneg_left' hdl (le_of_lt' hm_pos)) (by rw [mul_comm']; exact hnum)
            exact (le_div_iff_mul_le' hden1).mpr hmul
          have hden2 : 0 < d + e * w (2 * (N0 + (k + 1))) + w (2 * (N0 + k) + 1) :=
            add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' (hw_pos_alt (N0 + (k + 1))).1.1)))
              (hw_pos_alt (N0 + k)).2.1
          have hge2 : m ≤ 1 - w (2 * (N0 + (k + 1)) + 1) := by
            have hidx : 2 * (N0 + (k + 1)) + 1 = (2 * (N0 + k) + 1) + 2 := by omega
            have hidx2 : 2 * (N0 + k) + 1 + 1 = 2 * (N0 + (k + 1)) := by omega
            rw [hidx, hw_rec (2 * (N0 + k) + 1), hidx2]
            have hneg_eq : 1 - (a + b * w (2 * (N0 + (k + 1))) + g * w (2 * (N0 + k) + 1)) /
                (d + e * w (2 * (N0 + (k + 1))) + w (2 * (N0 + k) + 1)) =
                ((e - b) * (w (2 * (N0 + (k + 1))) - 1) + (g - 1) * (1 - w (2 * (N0 + k) + 1))) /
                (d + e * w (2 * (N0 + (k + 1))) + w (2 * (N0 + k) + 1)) := by
              have h1 : ∀ u : R, 1 - u = -(u - 1) := fun u => by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
              rw [h1, hstep_sub _ _ hden2, ← neg_div']
              congr 1
              have h2 : ∀ p q : R, -(p * (1 - q)) = p * (q - 1) := fun p q => by
                rw [← mul_neg', sub_def', neg_add', neg_neg', add_comm']; rfl
              have h3 : ∀ p q : R, -(p * (q - 1)) = p * (1 - q) := fun p q => by
                rw [← mul_neg', sub_def', neg_add', neg_neg', add_comm']; rfl
              rw [neg_add', h2, h3]
            rw [hneg_eq]
            have hnum : ((e - b) + (g - 1)) * m ≤
                (e - b) * (w (2 * (N0 + (k + 1))) - 1) + (g - 1) * (1 - w (2 * (N0 + k) + 1)) := by
              rw [right_distrib']
              exact add_le_add' (mul_le_mul_of_nonneg_left' hge1 (le_of_lt' hemb_pos))
                (mul_le_mul_of_nonneg_left' ih.2 (le_of_lt' hgm1_pos))
            have hdl := le_of_lt' (hden_lt (2 * (N0 + k) + 1) (by omega))
            rw [hidx2] at hdl
            have hmul : m * (d + e * w (2 * (N0 + (k + 1))) + w (2 * (N0 + k) + 1)) ≤
                (e - b) * (w (2 * (N0 + (k + 1))) - 1) + (g - 1) * (1 - w (2 * (N0 + k) + 1)) :=
              le_trans' (mul_le_mul_of_nonneg_left' hdl (le_of_lt' hm_pos)) (by rw [mul_comm']; exact hnum)
            exact (le_div_iff_mul_le' hden2).mpr hmul
          exact ⟨hge1, hge2⟩
      rcases hw_conv m hm_pos with ⟨N2, hN2⟩
      have h1 : m ≤ w (2 * (N0 + N2)) - 1 := (hge_m N2).1
      have h2 : absR (w (2 * (N0 + N2)) - 1) < m := hN2 (2 * (N0 + N2)) (by omega)
      rw [absR_of_pos' (lt_of_lt_of_le' hm_pos h1)] at h2
      exact absurd h1 (not_le_of_lt' h2)

end LASExtract

/-! ## Section 6: Four-Corner Nested-Box Contraction (Quadrants 1, 3, and 4) -/

section FourCorner

attribute [local instance] Classical.propDecidable
variable {R : Type} [F : RealField R]

def normF (a b g d e x y : R) : R :=
  (a + b * x + g * y) / (d + e * x + y)

noncomputable def boxMin (a b g d e m M : R) : R :=
  minR (minR (normF a b g d e m m) (normF a b g d e m M))
       (minR (normF a b g d e M m) (normF a b g d e M M))

noncomputable def boxMax (a b g d e m M : R) : R :=
  maxR (maxR (normF a b g d e m m) (normF a b g d e m M))
       (maxR (normF a b g d e M m) (normF a b g d e M M))

/-- Any linear-fractional function `(p + q*t)/(r + s*t)` with positive denominator on `[m, M]`
    lies between its endpoint values at `m` and `M`. -/
theorem linFrac_bounds {p q r s m M t : R}
    (hmt : m ≤ t) (htM : t ≤ M)
    (hdm : 0 < r + s * m) (hdt : 0 < r + s * t) (hdM : 0 < r + s * M) :
    minR ((p + q * m) / (r + s * m)) ((p + q * M) / (r + s * M)) ≤ (p + q * t) / (r + s * t) ∧
    (p + q * t) / (r + s * t) ≤ maxR ((p + q * m) / (r + s * m)) ((p + q * M) / (r + s * M)) := by
  have hdiff : ∀ u v : R, 0 < r + s * u → 0 < r + s * v →
      (p + q * v) / (r + s * v) - (p + q * u) / (r + s * u) =
      (q * r - p * s) * (v - u) / ((r + s * v) * (r + s * u)) := by
    intro u v hdu hdv
    have hneu : r + s * u ≠ 0 := ne_of_gt' hdu
    have hnev : r + s * v ≠ 0 := ne_of_gt' hdv
    have hne : (r + s * v) * (r + s * u) ≠ 0 := ne_of_gt' (mul_pos' hdv hdu)
    have hnum : (p + q * v) * (r + s * u) - (p + q * u) * (r + s * v) = (q * r - p * s) * (v - u) := by
      let p1 := sSub (sMul (sAdd pV0 (sMul pV1 pV4)) (sAdd pV2 (sMul pV3 pV4))) pV0
      -- 6 vars (p, q, r, s, u, v): prove directly with distrib!
      rw [right_distrib', right_distrib', left_distrib', left_distrib', left_distrib', left_distrib']
      have hc1 : q * v * (s * u) = q * u * (s * v) := by
        let s1 := sMul (sMul pV0 pV1) (sMul pV2 pV3)
        let s2 := sMul (sMul pV0 pV3) (sMul pV2 pV1)
        have hchk : sSub s1 s2 = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := q) (x1 := v) (x2 := s) (x3 := u) (x4 := 0) hchk
        simp only [s1, s2, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
      rw [hc1]
      have hsub : (p * r + p * (s * u) + (q * v * r + q * u * (s * v))) -
          (p * r + p * (s * v) + (q * u * r + q * u * (s * v))) =
          (q * r * v - q * r * u) - (p * s * v - p * s * u) := by
        have h1 : q * v * r = q * r * v := by rw [mul_assoc', mul_comm' v r, ← mul_assoc']
        have h2 : q * u * r = q * r * u := by rw [mul_assoc', mul_comm' u r, ← mul_assoc']
        have h3 : p * (s * u) = p * s * u := (mul_assoc' p s u).symm
        have h4 : p * (s * v) = p * s * v := (mul_assoc' p s v).symm
        rw [h1, h2, h3, h4]
        -- 5 vars: p*r, p*s*u, p*s*v, q*r*v, q*r*u, plus cancel q*u*(s*v)!
        have hc : ∀ A B C D : R, (A + D) - (B + D) = A - B := by
          intro A B C D
          let s1 := sSub (sAdd pV0 pV2) (sAdd pV1 pV2)
          have hchk : sSub s1 (sSub pV0 pV1) = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := A) (x1 := B) (x2 := D) (x3 := 0) (x4 := 0) hchk
          simp only [s1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
        rw [← add_assoc' (p * r + p * s * u) (q * r * v) (q * u * (s * v)),
            ← add_assoc' (p * r + p * s * v) (q * r * u) (q * u * (s * v)),
            hc _ _ (0 : R) (q * u * (s * v))]
        let s1 := sSub (sAdd (sAdd pV0 pV1) pV3) (sAdd (sAdd pV0 pV2) pV4)
        let s2 := sSub (sSub pV3 pV4) (sSub pV2 pV1)
        have hchk : sSub s1 s2 = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := p * r) (x1 := p * s * u) (x2 := p * s * v)
          (x3 := q * r * v) (x4 := q * r * u) hchk
        simp only [s1, s2, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
        exact hev
      rw [hsub, ← mul_sub', ← mul_sub', ← sub_mul']
    have hmul : ((p + q * v) / (r + s * v) - (p + q * u) / (r + s * u)) * ((r + s * v) * (r + s * u)) =
        (q * r - p * s) * (v - u) := by
      rw [sub_mul', ← mul_assoc' ((p + q * v) / (r + s * v)) (r + s * v) (r + s * u),
          div_mul_cancel' hnev, mul_comm' (r + s * v) (r + s * u),
          ← mul_assoc' ((p + q * u) / (r + s * u)) (r + s * u) (r + s * v),
          div_mul_cancel' hneu, hnum]
    have hdiv := congrArg (· / ((r + s * v) * (r + s * u))) hmul
    change ((p + q * v) / (r + s * v) - (p + q * u) / (r + s * u)) * ((r + s * v) * (r + s * u)) /
      ((r + s * v) * (r + s * u)) = _ at hdiv
    rw [mul_div_cancel_right' hne] at hdiv; exact hdiv
  cases F.le_total 0 (q * r - p * s) with
  | inl hpos =>
    have h1 : (p + q * m) / (r + s * m) ≤ (p + q * t) / (r + s * t) := by
      have hd := hdiff m t hdm hdt
      have hnn : 0 ≤ (q * r - p * s) * (t - m) / ((r + s * t) * (r + s * m)) :=
        div_nonneg' (mul_nonneg' hpos (sub_nonneg_of_le' hmt)) (mul_pos' hdt hdm)
      rw [← hd] at hnn; exact le_of_sub_nonneg' hnn
    have h2 : (p + q * t) / (r + s * t) ≤ (p + q * M) / (r + s * M) := by
      have hd := hdiff t M hdt hdM
      have hnn : 0 ≤ (q * r - p * s) * (M - t) / ((r + s * M) * (r + s * t)) :=
        div_nonneg' (mul_nonneg' hpos (sub_nonneg_of_le' htM)) (mul_pos' hdM hdt)
      rw [← hd] at hnn; exact le_of_sub_nonneg' hnn
    exact ⟨le_trans' (min_le_left' _ _) h1, le_trans' h2 (le_max_right' _ _)⟩
  | inr hneg =>
    have hneg' : 0 ≤ -(q * r - p * s) := by have h := neg_le_neg' hneg; rw [neg_zero'] at h; exact h
    have h1 : (p + q * M) / (r + s * M) ≤ (p + q * t) / (r + s * t) := by
      have hd := hdiff t M hdt hdM
      have hnn : 0 ≤ (-(q * r - p * s)) * (M - t) / ((r + s * M) * (r + s * t)) :=
        div_nonneg' (mul_nonneg' hneg' (sub_nonneg_of_le' htM)) (mul_pos' hdM hdt)
      rw [neg_mul', neg_div', ← hd] at hnn
      have hsub : -((p + q * M) / (r + s * M) - (p + q * t) / (r + s * t)) =
          (p + q * t) / (r + s * t) - (p + q * M) / (r + s * M) := by
        rw [sub_def', neg_add', neg_neg', add_comm']; rfl
      rw [hsub] at hnn; exact le_of_sub_nonneg' hnn
    have h2 : (p + q * t) / (r + s * t) ≤ (p + q * m) / (r + s * m) := by
      have hd := hdiff m t hdm hdt
      have hnn : 0 ≤ (-(q * r - p * s)) * (t - m) / ((r + s * t) * (r + s * m)) :=
        div_nonneg' (mul_nonneg' hneg' (sub_nonneg_of_le' hmt)) (mul_pos' hdt hdm)
      rw [neg_mul', neg_div', ← hd] at hnn
      have hsub : -((p + q * t) / (r + s * t) - (p + q * m) / (r + s * m)) =
          (p + q * m) / (r + s * m) - (p + q * t) / (r + s * t) := by
        rw [sub_def', neg_add', neg_neg', add_comm']; rfl
      rw [hsub] at hnn; exact le_of_sub_nonneg' hnn
    exact ⟨le_trans' (min_le_right' _ _) h1, le_trans' h2 (le_max_left' _ _)⟩

/-- `normF` on `[m, M] × [m, M]` is bounded by the min and max of its 4 corners. -/
theorem normF_bounds {a b g d e m M x y : R}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hm : 0 < m)
    (hmx : m ≤ x) (hxM : x ≤ M) (hmy : m ≤ y) (hyM : y ≤ M) :
    boxMin a b g d e m M ≤ normF a b g d e x y ∧
    normF a b g d e x y ≤ boxMax a b g d e m M := by
  have hM : 0 < M := lt_of_lt_of_le' hm (le_trans' hmx hxM)
  have hx : 0 < x := lt_of_lt_of_le' hm hmx
  have hy : 0 < y := lt_of_lt_of_le' hm hmy
  -- Step 1: Bound in x for fixed y
  have h1 : minR (normF a b g d e m y) (normF a b g d e M y) ≤ normF a b g d e x y ∧
      normF a b g d e x y ≤ maxR (normF a b g d e m y) (normF a b g d e M y) := by
    have hrew : ∀ u : R, normF a b g d e u y = ((a + g * y) + b * u) / ((d + y) + e * u) := by
      intro u; unfold normF
      rw [add_assoc' a (b * u) (g * y), add_comm' (b * u) (g * y), ← add_assoc' a (g * y) (b * u),
          add_assoc' d (e * u) y, add_comm' (e * u) y, ← add_assoc' d y (e * u)]
    rw [hrew m, hrew M, hrew x]
    exact linFrac_bounds hmx hxM
      (add_pos_of_pos_of_nonneg' (add_pos_of_nonneg_of_pos' hd hy) (mul_nonneg' he (le_of_lt' hm)))
      (add_pos_of_pos_of_nonneg' (add_pos_of_nonneg_of_pos' hd hy) (mul_nonneg' he (le_of_lt' hx)))
      (add_pos_of_pos_of_nonneg' (add_pos_of_nonneg_of_pos' hd hy) (mul_nonneg' he (le_of_lt' hM)))
  -- Step 2: Bound normF m y and normF M y in y
  have h2m : minR (normF a b g d e m m) (normF a b g d e m M) ≤ normF a b g d e m y ∧
      normF a b g d e m y ≤ maxR (normF a b g d e m m) (normF a b g d e m M) := by
    have hrew : ∀ v : R, normF a b g d e m v = ((a + b * m) + g * v) / ((d + e * m) + 1 * v) := by
      intro v; unfold normF; rw [one_mul']
    rw [hrew m, hrew M, hrew y]
    exact linFrac_bounds hmy hyM
      (add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hm))) (by rw [one_mul']; exact hm))
      (add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hm))) (by rw [one_mul']; exact hy))
      (add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hm))) (by rw [one_mul']; exact hM))
  have h2M : minR (normF a b g d e M m) (normF a b g d e M M) ≤ normF a b g d e M y ∧
      normF a b g d e M y ≤ maxR (normF a b g d e M m) (normF a b g d e M M) := by
    have hrew : ∀ v : R, normF a b g d e M v = ((a + b * M) + g * v) / ((d + e * M) + 1 * v) := by
      intro v; unfold normF; rw [one_mul']
    rw [hrew m, hrew M, hrew y]
    exact linFrac_bounds hmy hyM
      (add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hM))) (by rw [one_mul']; exact hm))
      (add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hM))) (by rw [one_mul']; exact hy))
      (add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hM))) (by rw [one_mul']; exact hM))
  constructor
  · exact le_trans' (le_min' (le_trans' (min_le_left' _ _) h2m.1) (le_trans' (min_le_right' _ _) h2M.1)) h1.1
  · exact le_trans' h1.2 (max_le' (le_trans' h2m.2 (le_max_left' _ _)) (le_trans' h2M.2 (le_max_right' _ _)))

/-- The core 4-corner algebraic theorem: if `0 < I ≤ 1 ≤ S` is a fixed point of `[I, S] ↦ [boxMin, boxMax]`
    under LAS and `b ≤ d + e + g` with `0 < e ∨ b < d + g`, then `I = 1 ∧ S = 1`. -/
theorem four_corner_fixed_point_eq_one
    {a b g d e I S : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hd : 0 ≤ d) (he : 0 ≤ e)
    (heq : a + b + g = d + e + 1)
    (hdeg : 0 < d + e + g)
    (hbgd : 0 < b + g + d)
    (hlas_g : g < d + b + (1 + 1) ∨ (g = d + b + (1 + 1) ∧ 1 < e))
    (hb_le : b ≤ d + e + g) (he_or : 0 < e ∨ b < d + g)
    (hI_pos : 0 < I) (hI_le1 : I ≤ 1) (h1_leS : 1 ≤ S)
    (hI_eq : I = boxMin a b g d e I S)
    (hS_eq : S = boxMax a b g d e I S) :
    I = 1 ∧ S = 1 := by
  have hS_pos : 0 < S := lt_of_lt_of_le' zero_lt_one' h1_leS
  -- Helper: normF u u - u = (1 - u) * (a + (e + 1) * u) / (d + (e + 1) * u)
  have hdiag : ∀ u : R, 0 < u →
      normF a b g d e u u - u = (1 - u) * (a + (e + 1) * u) / (d + (e + 1) * u) := by
    intro u hu
    have hden_eq : d + e * u + u = d + (e + 1) * u := by rw [right_distrib', one_mul', add_assoc']
    have hden_pos : 0 < d + (e + 1) * u :=
      add_pos_of_nonneg_of_pos' hd (mul_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hu)
    unfold normF; rw [hden_eq]
    have hne : d + (e + 1) * u ≠ 0 := ne_of_gt' hden_pos
    have h1 : (a + b * u + g * u) / (d + (e + 1) * u) - u =
        ((a + b * u + g * u) - u * (d + (e + 1) * u)) / (d + (e + 1) * u) := by
      rw [sub_div', mul_div_cancel_right' hne]
    rw [h1]; congr 1
    have hbg : b + g = d + e + 1 - a := by
      have h := congrArg (· - a) heq
      have hL : (a + b + g) - a = b + g := by
        let p1 := sSub (sAdd (sAdd pV0 pV1) pV2) pV0
        have hchk : sSub p1 (sAdd pV1 pV2) = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
        simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
      rw [hL] at h; exact h
    have hbu : a + b * u + g * u = a + (b + g) * u := by rw [add_assoc', ← right_distrib']
    rw [hbu, hbg]
    let p1 := sSub (sAdd pV0 (sMul (sSub (sAdd (sAdd pV1 pV2) pC1) pV0) pV3))
      (sMul pV3 (sAdd pV1 (sMul (sAdd pV2 pC1) pV3)))
    let p2 := sMul (sSub pC1 pV3) (sAdd pV0 (sMul (sAdd pV2 pC1) pV3))
    have hchk : sSub p1 p2 = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := d) (x2 := e) (x3 := u) (x4 := 0) hchk
    simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
    exact hev
  -- Suppose for contradiction that I < S!
  cases lt_or_ge' I S with
  | inr hge =>
    have hIS : I = S := le_antisymm' (le_trans' hI_le1 h1_leS) hge
    have hI1 : I = 1 := le_antisymm' hI_le1 (by rw [hIS]; exact h1_leS)
    exact ⟨hI1, by rw [← hIS, hI1]⟩
  | inl hI_lt_S =>
    exfalso
    -- Helper: min of 4 values equals one of them, max equals one of them
    have hmin_cases : ∀ v1 v2 v3 v4 : R,
        minR (minR v1 v2) (minR v3 v4) = v1 ∨ minR (minR v1 v2) (minR v3 v4) = v2 ∨
        minR (minR v1 v2) (minR v3 v4) = v3 ∨ minR (minR v1 v2) (minR v3 v4) = v4 := by
      intro v1 v2 v3 v4
      have h2 : ∀ x y : R, minR x y = x ∨ minR x y = y := by
        intro x y; unfold minR; split; exact Or.inl rfl; exact Or.inr rfl
      cases h2 (minR v1 v2) (minR v3 v4) with
      | inl h => rw [h]; cases h2 v1 v2 with | inl h' => exact Or.inl h' | inr h' => exact Or.inr (Or.inl h')
      | inr h => rw [h]; cases h2 v3 v4 with | inl h' => exact Or.inr (Or.inr (Or.inl h')) | inr h' => exact Or.inr (Or.inr (Or.inr h'))
    have hmax_cases : ∀ v1 v2 v3 v4 : R,
        maxR (maxR v1 v2) (maxR v3 v4) = v1 ∨ maxR (maxR v1 v2) (maxR v3 v4) = v2 ∨
        maxR (maxR v1 v2) (maxR v3 v4) = v3 ∨ maxR (maxR v1 v2) (maxR v3 v4) = v4 := by
      intro v1 v2 v3 v4
      have h2 : ∀ x y : R, maxR x y = x ∨ maxR x y = y := by
        intro x y; unfold maxR; split; exact Or.inr rfl; exact Or.inl rfl
      cases h2 (maxR v1 v2) (maxR v3 v4) with
      | inl h => rw [h]; cases h2 v1 v2 with | inl h' => exact Or.inl h' | inr h' => exact Or.inr (Or.inl h')
      | inr h => rw [h]; cases h2 v3 v4 with | inl h' => exact Or.inr (Or.inr (Or.inl h')) | inr h' => exact Or.inr (Or.inr (Or.inr h'))
    -- Check I = 1 < S first!
    cases lt_or_ge' I 1 with
    | inr hI_ge1 =>
      have hI1 : I = 1 := le_antisymm' hI_le1 hI_ge1
      have h1_ltS : 1 < S := by rw [← hI1]; exact hI_lt_S
      rw [hI1] at hS_eq
      -- S = max(f(1,1), f(1,S), f(S,1), f(S,S)).
      -- f(1,1) = 1 < S, f(S,S) < S.
      have hf11 : normF a b g d e 1 1 = 1 := by
        unfold normF; rw [mul_one', mul_one', mul_one', heq]
        exact div_self' (ne_of_gt' (add_pos_of_nonneg_of_pos' (add_nonneg' hd he) zero_lt_one'))
      have hfSS_lt : normF a b g d e S S < S := by
        have hdS := hdiag S hS_pos
        have hpos : 0 < (S - 1) * (a + (e + 1) * S) / (d + (e + 1) * S) :=
          div_pos' (mul_pos' (sub_pos_of_lt' h1_ltS)
            (add_pos_of_nonneg_of_pos' ha (mul_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hS_pos)))
            (add_pos_of_nonneg_of_pos' hd (mul_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hS_pos))
        have hneg : S - normF a b g d e S S = (S - 1) * (a + (e + 1) * S) / (d + (e + 1) * S) := by
          have h1 : S - normF a b g d e S S = -(normF a b g d e S S - S) := by
            rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [h1, hdS, ← neg_div', ← neg_mul']
          congr 2; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        exact lt_of_sub_pos' (by rw [hneg]; exact hpos)
      -- f(1, S) < S!
      have hf1S_lt : normF a b g d e 1 S < S := by
        have hden : 0 < d + e * 1 + S := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' zero_lt_one'))) hS_pos
        have hdiff : S * (d + e * 1 + S) - (a + b * 1 + g * S) = (S - 1) * (S + a + b) := by
          rw [mul_one', mul_one']
          have hg_eq : g = d + e + 1 - a - b := by
            have h := congrArg (· - a - b) heq
            have hL : (a + b + g) - a - b = g := by
              let p1 := sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV0) pV1
              have hchk : sSub p1 pV2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
              simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
            rw [hL] at h; exact h
          rw [hg_eq]
          let p1 := sSub (sMul pV4 (sAdd (sAdd pV2 pV3) pV4))
            (sAdd (sAdd pV0 pV1) (sMul (sSub (sSub (sAdd (sAdd pV2 pV3) pC1) pV0) pV1) pV4))
          let p2 := sMul (sSub pV4 pC1) (sAdd (sAdd pV4 pV0) pV1)
          have hchk : sSub p1 p2 = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := d) (x3 := e) (x4 := S) hchk
          simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
          exact hev
        have hpos : 0 < S * (d + e * 1 + S) - (a + b * 1 + g * S) := by
          rw [hdiff]; exact mul_pos' (sub_pos_of_lt' h1_ltS) (add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hS_pos ha) hb)
        have hlt := lt_of_sub_pos' hpos
        have hdiv := div_lt_div_of_pos_right' hlt hden
        rw [mul_div_cancel_right' (ne_of_gt' hden)] at hdiv; exact hdiv
      -- f(S, 1) < S!
      have hfS1_lt : normF a b g d e S 1 < S := by
        have hden : 0 < d + e * S + 1 := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hS_pos))) zero_lt_one'
        have hdiff : S * (d + e * S + 1) - (a + b * S + g * 1) = (S - 1) * (e * S + a + g) := by
          rw [mul_one']
          have hb_eq : b = d + e + 1 - a - g := by
            have h := congrArg (· - a - g) heq
            have hL : (a + b + g) - a - g = b := by
              let p1 := sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV0) pV2
              have hchk : sSub p1 pV1 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
              simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
            rw [hL] at h; exact h
          rw [hb_eq]
          let p1 := sSub (sMul pV4 (sAdd (sAdd pV2 (sMul pV3 pV4)) pC1))
            (sAdd (sAdd pV0 (sMul (sSub (sSub (sAdd (sAdd pV2 pV3) pC1) pV0) pV1) pV4)) pV1)
          let p2 := sMul (sSub pV4 pC1) (sAdd (sAdd (sMul pV3 pV4) pV0) pV1)
          have hchk : sSub p1 p2 = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := g) (x2 := d) (x3 := e) (x4 := S) hchk
          simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
          exact hev
        have heag_pos : 0 < e * S + a + g := by
          cases he_or with
          | inl he_pos => exact add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' (mul_pos' he_pos hS_pos) ha) hg
          | inr hb_lt =>
            -- b < d + g and a + b + g = d + e + 1 => a + g > e + 1 - g? Wait: b = d + e + 1 - a - g < d + g => e + 1 < a + 2*g => a + g > 0!
            cases lt_or_ge' (0 : R) (a + g) with
            | inl h => rw [add_assoc']; exact add_pos_of_nonneg_of_pos' (mul_nonneg' he (le_of_lt' hS_pos)) h
            | inr hle =>
              have hag0 : a + g = 0 := le_antisymm' hle (add_nonneg' ha hg)
              have hg0 : g = 0 := by
                cases lt_or_ge' (0 : R) g with
                | inr h => exact le_antisymm' h hg
                | inl h => exact absurd (add_pos_of_nonneg_of_pos' ha h) (by rw [hag0]; exact lt_irrefl' 0)
              have ha0 : a = 0 := by rw [hg0, add_zero'] at hag0; exact hag0
              have hbe : b = d + e + 1 := by rw [ha0, hg0, zero_add', add_zero'] at heq; exact heq
              have hgt : d + g < b := by
                rw [hbe, hg0, add_zero']
                have h := add_lt_add_left' (add_pos_of_nonneg_of_pos' he zero_lt_one') d
                rw [add_zero', ← add_assoc'] at h; exact h
              exact absurd hgt (not_lt_of_ge' (le_of_lt' hb_lt))
        have hpos : 0 < S * (d + e * S + 1) - (a + b * S + g * 1) := by
          rw [hdiff]; exact mul_pos' (sub_pos_of_lt' h1_ltS) heag_pos
        have hlt := lt_of_sub_pos' hpos
        have hdiv := div_lt_div_of_pos_right' hlt hden
        rw [mul_div_cancel_right' (ne_of_gt' hden)] at hdiv; exact hdiv
      have hmax_lt : boxMax a b g d e 1 S < S :=
        max_lt' (max_lt' (by rw [hf11]; exact h1_ltS) hf1S_lt) (max_lt' hfS1_lt hfSS_lt)
      rw [← hS_eq] at hmax_lt; exact lt_irrefl' S hmax_lt
    | inl hI_lt1 =>
      -- Check I < 1 = S next!
      cases lt_or_ge' 1 S with
      | inr hS_le1 =>
        have hS1 : S = 1 := le_antisymm' hS_le1 h1_leS
        rw [hS1] at hI_eq
        have hf11 : normF a b g d e 1 1 = 1 := by
          unfold normF; rw [mul_one', mul_one', mul_one', heq]
          exact div_self' (ne_of_gt' (add_pos_of_nonneg_of_pos' (add_nonneg' hd he) zero_lt_one'))
        have hfII_gt : I < normF a b g d e I I := by
          have hdI := hdiag I hI_pos
          have hpos : 0 < (1 - I) * (a + (e + 1) * I) / (d + (e + 1) * I) :=
            div_pos' (mul_pos' (sub_pos_of_lt' hI_lt1)
              (add_pos_of_nonneg_of_pos' ha (mul_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hI_pos)))
              (add_pos_of_nonneg_of_pos' hd (mul_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hI_pos))
          rw [← hdI] at hpos; exact lt_of_sub_pos' hpos
        have hf1I_gt : I < normF a b g d e 1 I := by
          have hden : 0 < d + e * 1 + I := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' zero_lt_one'))) hI_pos
          have hdiff : (a + b * 1 + g * I) - I * (d + e * 1 + I) = (1 - I) * (I + a + b) := by
            rw [mul_one', mul_one']
            have hg_eq : g = d + e + 1 - a - b := by
              have h := congrArg (· - a - b) heq
              have hL : (a + b + g) - a - b = g := by
                let p1 := sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV0) pV1
                have hchk : sSub p1 pV2 = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
                simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
              rw [hL] at h; exact h
            rw [hg_eq]
            let p1 := sSub (sAdd (sAdd pV0 pV1) (sMul (sSub (sSub (sAdd (sAdd pV2 pV3) pC1) pV0) pV1) pV4))
              (sMul pV4 (sAdd (sAdd pV2 pV3) pV4))
            let p2 := sMul (sSub pC1 pV4) (sAdd (sAdd pV4 pV0) pV1)
            have hchk : sSub p1 p2 = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := d) (x3 := e) (x4 := I) hchk
            simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
            exact hev
          have hpos : 0 < (a + b * 1 + g * I) - I * (d + e * 1 + I) := by
            rw [hdiff]; exact mul_pos' (sub_pos_of_lt' hI_lt1) (add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hI_pos ha) hb)
          have hdiv := div_lt_div_of_pos_right' (lt_of_sub_pos' hpos) hden
          rw [mul_div_cancel_right' (ne_of_gt' hden)] at hdiv; exact hdiv
        have hfI1_gt : I < normF a b g d e I 1 := by
          have hden : 0 < d + e * I + 1 := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hI_pos))) zero_lt_one'
          have hdiff : (a + b * I + g * 1) - I * (d + e * I + 1) = (1 - I) * (e * I + a + g) := by
            rw [mul_one']
            have hb_eq : b = d + e + 1 - a - g := by
              have h := congrArg (· - a - g) heq
              have hL : (a + b + g) - a - g = b := by
                let p1 := sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV0) pV2
                have hchk : sSub p1 pV1 = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
                simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
              rw [hL] at h; exact h
            rw [hb_eq]
            let p1 := sSub (sAdd (sAdd pV0 (sMul (sSub (sSub (sAdd (sAdd pV2 pV3) pC1) pV0) pV1) pV4)) pV1)
              (sMul pV4 (sAdd (sAdd pV2 (sMul pV3 pV4)) pC1))
            let p2 := sMul (sSub pC1 pV4) (sAdd (sAdd (sMul pV3 pV4) pV0) pV1)
            have hchk : sSub p1 p2 = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := g) (x2 := d) (x3 := e) (x4 := I) hchk
            simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
            exact hev
          have heag_pos : 0 < e * I + a + g := by
            cases he_or with
            | inl he_pos => exact add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' (mul_pos' he_pos hI_pos) ha) hg
            | inr hb_lt =>
              cases lt_or_ge' (0 : R) (a + g) with
              | inl h => rw [add_assoc']; exact add_pos_of_nonneg_of_pos' (mul_nonneg' he (le_of_lt' hI_pos)) h
              | inr hle =>
                have hag0 : a + g = 0 := le_antisymm' hle (add_nonneg' ha hg)
                have hg0 : g = 0 := by
                  cases lt_or_ge' (0 : R) g with
                  | inr h => exact le_antisymm' h hg
                  | inl h => exact absurd (add_pos_of_nonneg_of_pos' ha h) (by rw [hag0]; exact lt_irrefl' 0)
                have ha0 : a = 0 := by rw [hg0, add_zero'] at hag0; exact hag0
                have hbe : b = d + e + 1 := by rw [ha0, hg0, zero_add', add_zero'] at heq; exact heq
                have hgt : d + g < b := by
                  rw [hbe, hg0, add_zero']
                  have h := add_lt_add_left' (add_pos_of_nonneg_of_pos' he zero_lt_one') d
                  rw [add_zero', ← add_assoc'] at h; exact h
                exact absurd hgt (not_lt_of_ge' (le_of_lt' hb_lt))
          have hpos : 0 < (a + b * I + g * 1) - I * (d + e * I + 1) := by
            rw [hdiff]; exact mul_pos' (sub_pos_of_lt' hI_lt1) heag_pos
          have hdiv := div_lt_div_of_pos_right' (lt_of_sub_pos' hpos) hden
          rw [mul_div_cancel_right' (ne_of_gt' hden)] at hdiv; exact hdiv
        have hmin_gt : I < boxMin a b g d e I 1 :=
          lt_min' (lt_min' hfII_gt hfI1_gt) (lt_min' hf1I_gt (by rw [hf11]; exact hI_lt1))
        rw [← hI_eq] at hmin_gt; exact lt_irrefl' I hmin_gt
      | inl h1_ltS =>
        -- Main case: 0 < I < 1 < S!
        -- f(I, I) > I and f(S, S) < S!
        have hfII_gt : I < normF a b g d e I I := by
          have hdI := hdiag I hI_pos
          have hpos : 0 < (1 - I) * (a + (e + 1) * I) / (d + (e + 1) * I) :=
            div_pos' (mul_pos' (sub_pos_of_lt' hI_lt1)
              (add_pos_of_nonneg_of_pos' ha (mul_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hI_pos)))
              (add_pos_of_nonneg_of_pos' hd (mul_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hI_pos))
          rw [← hdI] at hpos; exact lt_of_sub_pos' hpos
        have hfSS_lt : normF a b g d e S S < S := by
          have hdS := hdiag S hS_pos
          have hpos : 0 < (S - 1) * (a + (e + 1) * S) / (d + (e + 1) * S) :=
            div_pos' (mul_pos' (sub_pos_of_lt' h1_ltS)
              (add_pos_of_nonneg_of_pos' ha (mul_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hS_pos)))
              (add_pos_of_nonneg_of_pos' hd (mul_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hS_pos))
          have hneg : S - normF a b g d e S S = (S - 1) * (a + (e + 1) * S) / (d + (e + 1) * S) := by
            have h1 : S - normF a b g d e S S = -(normF a b g d e S S - S) := by
              rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
            rw [h1, hdS, ← neg_div', ← neg_mul']
            congr 2; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          exact lt_of_sub_pos' (by rw [hneg]; exact hpos)
        -- Extract which corner attains I and which attains S!
        have hSmI_pos : 0 < S - I := sub_pos_of_lt' hI_lt_S
        have hI_corner : normF a b g d e I S ≤ I ∨ normF a b g d e S I ≤ I ∨ normF a b g d e S S ≤ I := by
          unfold boxMin at hI_eq
          rcases hmin_cases (normF a b g d e I I) (normF a b g d e I S)
            (normF a b g d e S I) (normF a b g d e S S) with h | h | h | h
          · rw [h] at hI_eq; rw [← hI_eq] at hfII_gt; exact absurd hfII_gt (lt_irrefl' I)
          · rw [h] at hI_eq; exact Or.inl (by rw [← hI_eq]; exact le_refl' I)
          · rw [h] at hI_eq; exact Or.inr (Or.inl (by rw [← hI_eq]; exact le_refl' I))
          · rw [h] at hI_eq; exact Or.inr (Or.inr (by rw [← hI_eq]; exact le_refl' I))
        have hS_corner : S ≤ normF a b g d e I I ∨ S ≤ normF a b g d e I S ∨ S ≤ normF a b g d e S I := by
          unfold boxMax at hS_eq
          rcases hmax_cases (normF a b g d e I I) (normF a b g d e I S)
            (normF a b g d e S I) (normF a b g d e S S) with h | h | h | h
          · rw [h] at hS_eq; exact Or.inl (by rw [← hS_eq]; exact le_refl' S)
          · rw [h] at hS_eq; exact Or.inr (Or.inl (by rw [← hS_eq]; exact le_refl' S))
          · rw [h] at hS_eq; exact Or.inr (Or.inr (by rw [← hS_eq]; exact le_refl' S))
          · rw [h] at hS_eq; rw [← hS_eq] at hfSS_lt; exact absurd hfSS_lt (lt_irrefl' S)
        -- Helper: clear denominator for normF x y <= z and z <= normF x y
        have hle_num : ∀ x y z : R, 0 < x → 0 < y → normF a b g d e x y ≤ z →
            a + b * x + g * y ≤ z * (d + e * x + y) := by
          intro x y z hx hy h
          have hden : 0 < d + e * x + y := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hx))) hy
          exact (div_le_iff_le_mul' hden).mp h
        have hge_num : ∀ x y z : R, 0 < x → 0 < y → z ≤ normF a b g d e x y →
            z * (d + e * x + y) ≤ a + b * x + g * y := by
          intro x y z hx hy h
          have hden : 0 < d + e * x + y := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hx))) hy
          exact (le_div_iff_mul_le' hden).mp h
        -- Helper: if A <= B and C <= D then A - D <= B - C
        have hsub_ineq : ∀ A B C D : R, A ≤ B → C ≤ D → A - D ≤ B - C := by
          intro A B C D h1 h2; exact add_le_add' h1 (neg_le_neg' h2)
        -- Check all 3 x 3 = 9 corner combinations!
        rcases hI_corner with hIS_le | hSI_le | hSS_le
        · -- Case I >= f(I, S)
          rcases hS_corner with hII_ge | hIS_ge | hSI_ge
          · -- Pair 8: f(I, S) <= I and f(I, I) >= S => (g + d + e*I)*(S - I) <= 0
            have h1 := hle_num I S I hI_pos hS_pos hIS_le
            have h2 := hge_num I I S hI_pos hI_pos hII_ge
            have h3 := hsub_ineq _ _ _ _ h2 h1
            have hid : (S * (d + e * I + I) - I * (d + e * I + S)) -
                ((a + b * I + g * I) - (a + b * I + g * S)) = (g + d + e * I) * (S - I) := by
              -- 4-step direct cancellation of (a + b*I) and I*S
              have hA : (a + b * I + g * I) - (a + b * I + g * S) = g * (I - S) := by
                rw [mul_sub']
                let p1 := sSub (sAdd pV0 pV1) (sAdd pV0 pV2)
                have hchk : sSub p1 (sSub pV1 pV2) = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := a + b * I) (x1 := g * I) (x2 := g * S) (x3 := 0) (x4 := 0) hchk
                simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
              rw [hA]
              let p1 := sSub (sSub (sMul pV4 (sAdd (sAdd pV0 (sMul pV1 pV3)) pV3))
                  (sMul pV3 (sAdd (sAdd pV0 (sMul pV1 pV3)) pV4))) (sMul pV2 (sSub pV3 pV4))
              let p2 := sMul (sAdd (sAdd pV2 pV0) (sMul pV1 pV3)) (sSub pV4 pV3)
              have hchk : sSub p1 p2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := g) (x3 := I) (x4 := S) hchk
              simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
              exact hev
            have hle0 : (g + d + e * I) * (S - I) ≤ 0 := by
              rw [← hid]; exact sub_nonpos_of_le' h3
            have hpos : 0 < (g + d + e * I) * (S - I) := by
              have hc : 0 < g + d + e * I := by
                have hm : minR 1 I * (d + e + g) ≤ g + d + e * I := by
                  have h1 : minR 1 I * d ≤ d := by
                    have h := mul_le_mul_of_nonneg_right' (min_le_left' 1 I) hd; rw [one_mul'] at h; exact h
                  have h2 : minR 1 I * g ≤ g := by
                    have h := mul_le_mul_of_nonneg_right' (min_le_left' 1 I) hg; rw [one_mul'] at h; exact h
                  have h3 : minR 1 I * e ≤ e * I := by
                    rw [mul_comm' e I]; exact mul_le_mul_of_nonneg_right' (min_le_right' 1 I) he
                  rw [left_distrib', left_distrib']
                  have hsum := add_le_add' (add_le_add' h2 h1) h3
                  have hL : minR 1 I * g + minR 1 I * d + minR 1 I * e = minR 1 I * d + minR 1 I * e + minR 1 I * g := by
                    rw [add_comm' (minR 1 I * g) (minR 1 I * d), add_assoc', add_comm' (minR 1 I * g) (minR 1 I * e), ← add_assoc']
                  rw [hL] at hsum; exact hsum
                exact lt_of_lt_of_le' (mul_pos' (lt_min' zero_lt_one' hI_pos) hdeg) hm
              exact mul_pos' hc hSmI_pos
            exact absurd hle0 (not_le_of_lt' hpos)
          · -- Pair 1: f(I, S) <= I and S <= f(I, S) => S <= I, impossible!
            exact absurd (le_trans' hIS_ge hIS_le) (not_le_of_lt' hI_lt_S)
          · -- Pair 4: f(I, S) <= I and f(S, I) >= S => e*(S + I) + d + g <= b
            have h1 := hle_num I S I hI_pos hS_pos hIS_le
            have h2 := hge_num S I S hS_pos hI_pos hSI_ge
            have h3 := hsub_ineq _ _ _ _ h2 h1
            have hid : (S * (d + e * S + I) - I * (d + e * I + S)) -
                ((a + b * S + g * I) - (a + b * I + g * S)) = (e * (S + I) + d + g - b) * (S - I) := by
              have hA : (a + b * S + g * I) - (a + b * I + g * S) = (b - g) * (S - I) := by
                have hA1 : (a + b * S + g * I) - (a + b * I + g * S) = (b * S - b * I) - (g * S - g * I) := by
                  let p1 := sSub (sAdd (sAdd pV0 pV1) pV2) (sAdd (sAdd pV0 pV3) pV4)
                  let p2 := sSub (sSub pV1 pV3) (sSub pV4 pV2)
                  have hchk : sSub p1 p2 = [] := rfl
                  have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b * S) (x2 := g * I)
                    (x3 := b * I) (x4 := g * S) hchk
                  simp only [p1, p2, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
                  exact hev
                rw [hA1, ← mul_sub', ← mul_sub', ← sub_mul']
              rw [hA]
              let p1 := sSub (sSub (sMul pV4 (sAdd (sAdd pV0 (sMul pV1 pV4)) pV3))
                  (sMul pV3 (sAdd (sAdd pV0 (sMul pV1 pV3)) pV4))) (sMul pV2 (sSub pV4 pV3))
              let p2 := sMul (sSub (sAdd (sMul pV1 (sAdd pV4 pV3)) pV0) pV2) (sSub pV4 pV3)
              have hchk : sSub p1 p2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := b - g) (x3 := I) (x4 := S) hchk
              simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
              rw [hev]; congr 1
              let q1 := sSub (sAdd pV0 pV1) (sSub pV2 pV3)
              let q2 := sSub (sAdd (sAdd pV0 pV1) pV3) pV2
              have hchk2 : sSub q1 q2 = [] := rfl
              have hev2 := eval_eq_of_sSub_nil (R := R) (x0 := e * (S + I)) (x1 := d) (x2 := b) (x3 := g) (x4 := 0) hchk2
              simp only [q1, q2, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev2
              exact hev2
            have hle0 : (e * (S + I) + d + g - b) * (S - I) ≤ 0 := by
              rw [← hid]; exact sub_nonpos_of_le' h3
            have hgt0 : 0 < e * (S + I) + d + g - b := by
              apply sub_pos_of_lt'
              cases he_or with
              | inl he_pos =>
                have hSI_gt1 : 1 < S + I := lt_trans' h1_ltS (by
                  have h := add_lt_add_left' hI_pos S; rw [add_zero'] at h; exact h)
                have heSI : e < e * (S + I) := by
                  have h := mul_lt_mul_of_pos_left' hSI_gt1 he_pos; rw [mul_one'] at h; exact h
                have hsum : d + e + g < e * (S + I) + d + g := by
                  have h := add_lt_add_right' (add_lt_add_right' heSI d) g
                  have hL : e + d + g = d + e + g := by rw [add_comm' e d]
                  rw [hL] at h; exact h
                exact lt_of_le_of_lt' hb_le hsum
              | inr hb_lt =>
                have hnn : 0 ≤ e * (S + I) := mul_nonneg' he (le_of_lt' (add_pos' hS_pos hI_pos))
                have h1 : d + g ≤ e * (S + I) + d + g := by
                  have h := add_le_add_right' (add_le_add_right' hnn d) g
                  rw [zero_add'] at h; exact h
                exact lt_of_lt_of_le' hb_lt h1
            exact absurd hle0 (not_le_of_lt' (mul_pos' hgt0 hSmI_pos))
        · -- Case I >= f(S, I)
          rcases hS_corner with hII_ge | hIS_ge | hSI_ge
          · -- Pair 9: f(S, I) <= I and f(I, I) >= S => (b + d + I)*(S - I) <= 0
            have h1 := hle_num S I I hS_pos hI_pos hSI_le
            have h2 := hge_num I I S hI_pos hI_pos hII_ge
            have h3 := hsub_ineq _ _ _ _ h2 h1
            have hid : (S * (d + e * I + I) - I * (d + e * S + I)) -
                ((a + b * I + g * I) - (a + b * S + g * I)) = (b + d + I) * (S - I) := by
              have hA : (a + b * I + g * I) - (a + b * S + g * I) = b * (I - S) := by
                rw [mul_sub']
                let p1 := sSub (sAdd (sAdd pV0 pV1) pV3) (sAdd (sAdd pV0 pV2) pV3)
                have hchk : sSub p1 (sSub pV1 pV2) = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b * I) (x2 := b * S) (x3 := g * I) (x4 := 0) hchk
                simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
              rw [hA]
              let p1 := sSub (sSub (sMul pV4 (sAdd (sAdd pV0 (sMul pV1 pV3)) pV3))
                  (sMul pV3 (sAdd (sAdd pV0 (sMul pV1 pV4)) pV3))) (sMul pV2 (sSub pV3 pV4))
              let p2 := sMul (sAdd (sAdd pV2 pV0) pV3) (sSub pV4 pV3)
              have hchk : sSub p1 p2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := b) (x3 := I) (x4 := S) hchk
              simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
              exact hev
            have hle0 : (b + d + I) * (S - I) ≤ 0 := by rw [← hid]; exact sub_nonpos_of_le' h3
            have hpos : 0 < (b + d + I) * (S - I) :=
              mul_pos' (add_pos_of_nonneg_of_pos' (add_nonneg' hb hd) hI_pos) hSmI_pos
            exact absurd hle0 (not_le_of_lt' hpos)
          · -- Pair 3: f(S, I) <= I and f(I, S) >= S (the LAS period-2 obstruction!)
            have h1 := hle_num S I I hS_pos hI_pos hSI_le
            have h2 := hge_num I S S hI_pos hS_pos hIS_ge
            -- Step 3a: Subtract => I + S <= g - d - b!
            have h3 := hsub_ineq _ _ _ _ h2 h1
            have hid1 : (S * (d + e * I + S) - I * (d + e * S + I)) -
                ((a + b * I + g * S) - (a + b * S + g * I)) = (I + S + d + b - g) * (S - I) := by
              have hA : (a + b * I + g * S) - (a + b * S + g * I) = (g - b) * (S - I) := by
                have hA1 : (a + b * I + g * S) - (a + b * S + g * I) = (g * S - g * I) - (b * S - b * I) := by
                  let p1 := sSub (sAdd (sAdd pV0 pV1) pV2) (sAdd (sAdd pV0 pV3) pV4)
                  let p2 := sSub (sSub pV2 pV4) (sSub pV3 pV1)
                  have hchk : sSub p1 p2 = [] := rfl
                  have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b * I) (x2 := g * S)
                    (x3 := b * S) (x4 := g * I) hchk
                  simp only [p1, p2, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
                  exact hev
                rw [hA1, ← mul_sub', ← mul_sub', ← sub_mul']
              rw [hA]
              let p1 := sSub (sSub (sMul pV4 (sAdd (sAdd pV0 (sMul pV1 pV3)) pV4))
                  (sMul pV3 (sAdd (sAdd pV0 (sMul pV1 pV4)) pV3))) (sMul pV2 (sSub pV4 pV3))
              let p2 := sMul (sSub (sAdd (sAdd pV3 pV4) pV0) pV2) (sSub pV4 pV3)
              have hchk : sSub p1 p2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := g - b) (x3 := I) (x4 := S) hchk
              simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
              rw [hev]; congr 1
              let q1 := sSub (sAdd pV0 pV1) (sSub pV2 pV3)
              let q2 := sSub (sAdd (sAdd pV0 pV1) pV3) pV2
              have hchk2 : sSub q1 q2 = [] := rfl
              have hev2 := eval_eq_of_sSub_nil (R := R) (x0 := I + S) (x1 := d) (x2 := g) (x3 := b) (x4 := 0) hchk2
              simp only [q1, q2, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev2
              exact hev2
            have hsum_le : I + S ≤ g - d - b := by
              have hle0 : (I + S + d + b - g) * (S - I) ≤ 0 := by rw [← hid1]; exact sub_nonpos_of_le' h3
              have hle0' : I + S + d + b - g ≤ 0 := by
                cases lt_or_ge' (0 : R) (I + S + d + b - g) with
                | inr h => exact h
                | inl h => exact absurd hle0 (not_le_of_lt' (mul_pos' h hSmI_pos))
              have h4 := add_le_add_right' hle0' (g - d - b)
              have hL : (I + S + d + b - g) + (g - d - b) = I + S := by
                let p1 := sAdd (sSub (sAdd (sAdd pV0 pV1) pV2) pV3) (sSub (sSub pV3 pV1) pV2)
                have hchk : sSub p1 pV0 = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := I + S) (x1 := d) (x2 := b) (x3 := g) (x4 := 0) hchk
                simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
              rw [hL, zero_add'] at h4; exact h4
            -- Step 3b: I * h2 - S * h1 => (1 - e)*I*S + b*(I + S) + a <= 0, i.e., a + b*(I + S) <= (e - 1)*I*S!
            have h2I := mul_le_mul_of_nonneg_left' h2 (le_of_lt' hI_pos)
            have h1S := mul_le_mul_of_nonneg_left' h1 (le_of_lt' hS_pos)
            have hcomb := hsub_ineq _ _ _ _ h2I h1S
            have hid2 : (I * (S * (d + e * I + S)) - S * (I * (d + e * S + I))) -
                (I * (a + b * I + g * S) - S * (a + b * S + g * I)) =
                (a + b * (I + S) + (1 - e) * (I * S)) * (S - I) := by
              -- Split into (d, e, I, S) part and (a, b, g, I, S) part!
              have hP1 : I * (S * (d + e * I + S)) - S * (I * (d + e * S + I)) =
                  (1 - e) * (I * S) * (S - I) := by
                let p1 := sSub (sMul pV2 (sMul pV3 (sAdd (sAdd pV0 (sMul pV1 pV2)) pV3)))
                  (sMul pV3 (sMul pV2 (sAdd (sAdd pV0 (sMul pV1 pV3)) pV2)))
                let p2 := sMul (sMul (sSub pC1 pV1) (sMul pV2 pV3)) (sSub pV3 pV2)
                have hchk : sSub p1 p2 = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := I) (x3 := S) (x4 := 0) hchk
                simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
                exact hev
              have hP2 : S * (a + b * S + g * I) - I * (a + b * I + g * S) =
                  (a + b * (I + S)) * (S - I) := by
                let p1 := sSub (sMul pV4 (sAdd (sAdd pV0 (sMul pV1 pV4)) (sMul pV2 pV3)))
                  (sMul pV3 (sAdd (sAdd pV0 (sMul pV1 pV3)) (sMul pV2 pV4)))
                let p2 := sMul (sAdd pV0 (sMul pV1 (sAdd pV3 pV4))) (sSub pV4 pV3)
                have hchk : sSub p1 p2 = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := I) (x4 := S) hchk
                simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
                exact hev
              have hneg_P2 : -(I * (a + b * I + g * S) - S * (a + b * S + g * I)) =
                  S * (a + b * S + g * I) - I * (a + b * I + g * S) := by
                rw [sub_def', neg_add', neg_neg', add_comm']; rfl
              rw [hP1, sub_def', hneg_P2, hP2, ← right_distrib', add_comm' ((1 - e) * (I * S))]
            have hprod_le : a + b * (I + S) ≤ (e - 1) * (I * S) := by
              have hle0 : (a + b * (I + S) + (1 - e) * (I * S)) * (S - I) ≤ 0 := by
                rw [← hid2]; exact sub_nonpos_of_le' hcomb
              have hle0' : a + b * (I + S) + (1 - e) * (I * S) ≤ 0 := by
                cases lt_or_ge' (0 : R) (a + b * (I + S) + (1 - e) * (I * S)) with
                | inr h => exact h
                | inl h => exact absurd hle0 (not_le_of_lt' (mul_pos' h hSmI_pos))
              have h4 := add_le_add_right' hle0' ((e - 1) * (I * S))
              have hL : a + b * (I + S) + (1 - e) * (I * S) + (e - 1) * (I * S) = a + b * (I + S) := by
                rw [add_assoc', ← right_distrib']
                have h0 : (1 - e) + (e - 1) = 0 := by
                  rw [sub_def', sub_def', add_assoc' 1 (-e) (e + -1), ← add_assoc' (-e) e (-1),
                      add_left_neg', zero_add', add_right_neg']
                rw [h0, zero_mul', add_zero']
              rw [hL, zero_add'] at h4; exact h4
            -- Step 3c: Derive contradiction using LAS (`g < d + b + 2 ∨ (g = d + b + 2 ∧ 1 < e)`)!
            have hσ_pos : 0 < I + S := add_pos' hI_pos hS_pos
            have h4IS_lt : (1 + 1 + 1 + 1) * (I * S) < (I + S) * (I + S) := by
              have hdiff : (I + S) * (I + S) - (1 + 1 + 1 + 1) * (I * S) = (S - I) * (S - I) := by
                let p4 := sAdd pC2 pC2
                let p1 := sSub (sMul (sAdd pV0 pV1) (sAdd pV0 pV1)) (sMul p4 (sMul pV0 pV1))
                let p2 := sMul (sSub pV1 pV0) (sSub pV1 pV0)
                have hchk : sSub p1 p2 = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := I) (x1 := S) (x2 := 0) (x3 := 0) (x4 := 0) hchk
                simp only [p1, p2, p4, eval_sAdd, eval_sSub, eval_sMul, eval_pC2, eval_pV0, eval_pV1] at hev
                have h4eq : (1 + 1 : R) + (1 + 1) = 1 + 1 + 1 + 1 := by rw [← add_assoc' (1 + 1 : R) 1 1]
                rw [h4eq] at hev; exact hev
              exact lt_of_sub_pos' (by rw [hdiff]; exact mul_pos' hSmI_pos hSmI_pos)
            cases lt_or_ge' (1 : R) e with
            | inr he_le1 =>
              -- e <= 1 => (e - 1)*I*S <= 0 <= a + b*(I + S) => a = 0, b = 0, e = 1!
              have hem1_np : e - 1 ≤ 0 := sub_nonpos_of_le' he_le1
              have hRHS_np : (e - 1) * (I * S) ≤ 0 := by
                have h1 := mul_le_mul_of_nonneg_right' hem1_np (le_of_lt' (mul_pos' hI_pos hS_pos))
                rw [zero_mul'] at h1; exact h1
              have hLHS_nn : 0 ≤ a + b * (I + S) := add_nonneg' ha (mul_nonneg' hb (le_of_lt' hσ_pos))
              have hLHS0 : a + b * (I + S) = 0 := le_antisymm' (le_trans' hprod_le hRHS_np) hLHS_nn
              have ha0 : a = 0 := by
                cases lt_or_ge' (0 : R) a with
                | inr h => exact le_antisymm' h ha
                | inl h => exact absurd (add_pos_of_pos_of_nonneg' h (mul_nonneg' hb (le_of_lt' hσ_pos))) (by rw [hLHS0]; exact lt_irrefl' 0)
              have hb0 : b = 0 := by
                cases lt_or_ge' (0 : R) b with
                | inr h => exact le_antisymm' h hb
                | inl h => exact absurd (add_pos_of_nonneg_of_pos' ha (mul_pos' h hσ_pos)) (by rw [hLHS0]; exact lt_irrefl' 0)
              have he1 : e = 1 := by
                have hRHS0 : (e - 1) * (I * S) = 0 := le_antisymm' hRHS_np (by rw [← hLHS0]; exact hprod_le)
                cases lt_or_ge' e 1 with
                | inr h => exact le_antisymm' he_le1 h
                | inl hlt =>
                  have hpos : 0 < (1 - e) * (I * S) := mul_pos' (sub_pos_of_lt' hlt) (mul_pos' hI_pos hS_pos)
                  have hneg : (1 - e) * (I * S) = -((e - 1) * (I * S)) := by
                    rw [← neg_mul']; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
                  rw [hneg, hRHS0, neg_zero'] at hpos; exact absurd hpos (lt_irrefl' 0)
              -- Now g = d + e + 1 - a - b = d + 2, contradicting hlas_g (since e = 1 is not > 1)!
              have hg_eq : g = d + b + (1 + 1) := by
                rw [ha0, hb0, he1, zero_add', zero_add'] at heq
                rw [hb0, add_zero', heq, add_assoc']
              cases hlas_g with
              | inl hlt => rw [hg_eq] at hlt; exact lt_irrefl' _ hlt
              | inr h => rw [he1] at h; exact lt_irrefl' 1 h.2
            | inl he_gt1 =>
              -- e > 1: Q(σ) = (e - 1)*σ^2 - 4*b*σ - 4*a > 0, while σ <= 2 and Q(0) <= 0, Q(2) <= 0!
              have hσ_le2 : I + S ≤ 1 + 1 := by
                have hg_le : g ≤ d + b + (1 + 1) := by
                  cases hlas_g with | inl h => exact le_of_lt' h | inr h => rw [h.1]; exact le_refl' _
                have hgdb_le2 : g - d - b ≤ 1 + 1 := by
                  have h := add_le_add_right' hg_le (-d + -b)
                  have hR : d + b + (1 + 1) + (-d + -b) = 1 + 1 := by
                    let p1 := sAdd (sAdd (sAdd pV0 pV1) pC2) (sAdd (sNeg pV0) (sNeg pV1))
                    have hchk : sSub p1 pC2 = [] := rfl
                    have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := b) (x2 := 0) (x3 := 0) (x4 := 0) hchk
                    simp only [p1, eval_sAdd, eval_sNeg, eval_pC2, eval_pV0, eval_pV1] at hev; exact hev
                  have hL : g + (-d + -b) = g - d - b := by rw [sub_def', sub_def', add_assoc']
                  rw [hL, hR] at h; exact h
                exact le_trans' hsum_le hgdb_le2
              have hQ_pos : (1 + 1 + 1 + 1) * (a + b * (I + S)) < (e - 1) * ((I + S) * (I + S)) := by
                have h4pos : (0 : R) < 1 + 1 + 1 + 1 := add_pos' (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one') zero_lt_one'
                have h1 := mul_le_mul_of_nonneg_left' hprod_le (le_of_lt' h4pos)
                have h2 := mul_lt_mul_of_pos_left' h4IS_lt (sub_pos_of_lt' he_gt1)
                have hcomm : (1 + 1 + 1 + 1) * ((e - 1) * (I * S)) = (e - 1) * ((1 + 1 + 1 + 1) * (I * S)) := by
                  rw [← mul_assoc', mul_comm' (1 + 1 + 1 + 1) (e - 1), mul_assoc']
                rw [hcomm] at h1
                exact lt_of_le_of_lt' h1 h2
              -- Since 0 < σ <= 2: (e - 1)*σ^2 <= 2*(e - 1)*σ? No, use convexity directly:
              -- (e - 1)*σ^2 - 4*b*σ - 4*a <= (σ/2)*Q(2) + (1 - σ/2)*Q(0) <= 0!
              -- Even simpler: (1 + 1)*((e - 1)*σ^2 - 4*b*σ - 4*a) =
              --   σ * [ 4*(g - d - b - 2) ] + (2 - σ) * [ -4*a - (e - 1)*2*σ ] <= 0 !!
              -- CHECK THAT IDENTITY!!
              --   σ*(4*(e - 1) - 8*b - 4*a) - (2 - σ)*(4*a + 2*(e - 1)*σ)
              --   = 4*(e-1)*σ - 8*b*σ - 4*a*σ - 8*a + 4*a*σ - 4*(e-1)*σ + 2*(e-1)*σ^2
              --   = 2*(e-1)*σ^2 - 8*b*σ - 8*a = 2 * [ (e - 1)*σ^2 - 4*b*σ - 4*a ] !!
              -- OMG!! ONE LINE ALGEBRAIC IDENTITY!!
              have hQ2_np : (1 + 1 + 1 + 1) * (e - 1) - (1 + 1 + 1 + 1) * ((1 + 1) * b) - (1 + 1 + 1 + 1) * a ≤ 0 := by
                have h4eq : (1 + 1 + 1 + 1) * (e - 1) - (1 + 1 + 1 + 1) * ((1 + 1) * b) - (1 + 1 + 1 + 1) * a =
                    (1 + 1 + 1 + 1) * (g - (d + b + (1 + 1))) := by
                  have ha_eq : a = d + e + 1 - b - g := by
                    have h := congrArg (· - b - g) heq
                    have hL : (a + b + g) - b - g = a := by
                      let p1 := sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV1) pV2
                      have hchk : sSub p1 pV0 = [] := rfl
                      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
                      simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
                    rw [hL] at h; exact h
                  rw [ha_eq]
                  let p4 := sAdd pC2 pC2
                  let p1 := sSub (sSub (sMul p4 (sSub pV3 pC1)) (sMul p4 (sMul pC2 pV0)))
                    (sMul p4 (sSub (sSub (sAdd (sAdd pV2 pV3) pC1) pV0) pV1))
                  let p2 := sMul p4 (sSub pV1 (sAdd (sAdd pV2 pV0) pC2))
                  have hchk : sSub p1 p2 = [] := rfl
                  have hev := eval_eq_of_sSub_nil (R := R) (x0 := b) (x1 := g) (x2 := d) (x3 := e) (x4 := 0) hchk
                  simp only [p1, p2, p4, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC2, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
                  have h4eq : (1 + 1 : R) + (1 + 1) = 1 + 1 + 1 + 1 := by rw [← add_assoc' (1 + 1 : R) 1 1]
                  rw [h4eq] at hev; exact hev
                rw [h4eq]
                have hg_le : g - (d + b + (1 + 1)) ≤ 0 := sub_nonpos_of_le' (by
                  cases hlas_g with | inl h => exact le_of_lt' h | inr h => rw [h.1]; exact le_refl' _)
                have h4pos : (0 : R) < 1 + 1 + 1 + 1 := add_pos' (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one') zero_lt_one'
                have h := mul_le_mul_of_nonneg_left' hg_le (le_of_lt' h4pos); rw [mul_zero'] at h; exact h
              have hconv_id : (1 + 1) * ((e - 1) * ((I + S) * (I + S)) - (1 + 1 + 1 + 1) * (a + b * (I + S))) =
                  (I + S) * ((1 + 1 + 1 + 1) * (e - 1) - (1 + 1 + 1 + 1) * ((1 + 1) * b) - (1 + 1 + 1 + 1) * a) -
                  ((1 + 1) - (I + S)) * ((1 + 1 + 1 + 1) * a + (1 + 1) * (e - 1) * (I + S)) := by
                let p4 := sAdd pC2 pC2
                let p1 := sMul pC2 (sSub (sMul pV0 (sMul pV3 pV3)) (sMul p4 (sAdd pV1 (sMul pV2 pV3))))
                let p2 := sSub (sMul pV3 (sSub (sSub (sMul p4 pV0) (sMul p4 (sMul pC2 pV2))) (sMul p4 pV1)))
                  (sMul (sSub pC2 pV3) (sAdd (sMul p4 pV1) (sMul (sMul pC2 pV0) pV3)))
                have hchk : sSub p1 p2 = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := e - 1) (x1 := a) (x2 := b) (x3 := I + S) (x4 := 0) hchk
                simp only [p1, p2, p4, eval_sAdd, eval_sSub, eval_sMul, eval_pC2, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
                have h4eq : (1 + 1 : R) + (1 + 1) = 1 + 1 + 1 + 1 := by rw [← add_assoc' (1 + 1 : R) 1 1]
                rw [h4eq] at hev; exact hev
              have hLHS_pos : 0 < (1 + 1) * ((e - 1) * ((I + S) * (I + S)) - (1 + 1 + 1 + 1) * (a + b * (I + S))) :=
                mul_pos' (add_pos' zero_lt_one' zero_lt_one') (sub_pos_of_lt' hQ_pos)
              have hRHS_np : (I + S) * ((1 + 1 + 1 + 1) * (e - 1) - (1 + 1 + 1 + 1) * ((1 + 1) * b) - (1 + 1 + 1 + 1) * a) -
                  ((1 + 1) - (I + S)) * ((1 + 1 + 1 + 1) * a + (1 + 1) * (e - 1) * (I + S)) ≤ 0 := by
                have hT1 : (I + S) * ((1 + 1 + 1 + 1) * (e - 1) - (1 + 1 + 1 + 1) * ((1 + 1) * b) - (1 + 1 + 1 + 1) * a) ≤ 0 := by
                  have h := mul_le_mul_of_nonneg_left' hQ2_np (le_of_lt' hσ_pos); rw [mul_zero'] at h; exact h
                have hT2 : 0 ≤ ((1 + 1) - (I + S)) * ((1 + 1 + 1 + 1) * a + (1 + 1) * (e - 1) * (I + S)) :=
                  mul_nonneg' (sub_nonneg_of_le' hσ_le2)
                    (add_nonneg' (mul_nonneg' (le_of_lt' (add_pos' (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one') zero_lt_one')) ha)
                      (mul_nonneg' (mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' zero_lt_one')) (le_of_lt' (sub_pos_of_lt' he_gt1))) (le_of_lt' hσ_pos)))
                have h := add_le_add' hT1 (neg_le_neg' hT2); rw [neg_zero', add_zero'] at h; exact h
              rw [hconv_id] at hLHS_pos
              exact absurd hRHS_np (not_le_of_lt' hLHS_pos)
          · -- Pair 2: f(S, I) <= I and S <= f(S, I) => S <= I, impossible!
            exact absurd (le_trans' hSI_ge hSI_le) (not_le_of_lt' hI_lt_S)
        · -- Case I >= f(S, S)
          rcases hS_corner with hII_ge | hIS_ge | hSI_ge
          · -- Pair 5: f(S, S) <= I and f(I, I) >= S => (b + g + d)*(S - I) <= 0
            have h1 := hle_num S S I hS_pos hS_pos hSS_le
            have h2 := hge_num I I S hI_pos hI_pos hII_ge
            have h3 := hsub_ineq _ _ _ _ h2 h1
            have hid : (S * (d + e * I + I) - I * (d + e * S + S)) -
                ((a + b * I + g * I) - (a + b * S + g * S)) = (b + g + d) * (S - I) := by
              have hA : (a + b * I + g * I) - (a + b * S + g * S) = (b + g) * (I - S) := by
                have h1' : a + b * I + g * I = a + (b + g) * I := by rw [add_assoc', ← right_distrib']
                have h2' : a + b * S + g * S = a + (b + g) * S := by rw [add_assoc', ← right_distrib']
                rw [h1', h2', mul_sub']
                let p1 := sSub (sAdd pV0 pV1) (sAdd pV0 pV2)
                have hchk : sSub p1 (sSub pV1 pV2) = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := (b + g) * I) (x2 := (b + g) * S) (x3 := 0) (x4 := 0) hchk
                simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
              rw [hA]
              let p1 := sSub (sSub (sMul pV4 (sAdd (sAdd pV0 (sMul pV1 pV3)) pV3))
                  (sMul pV3 (sAdd (sAdd pV0 (sMul pV1 pV4)) pV4))) (sMul pV2 (sSub pV3 pV4))
              let p2 := sMul (sAdd pV2 pV0) (sSub pV4 pV3)
              have hchk : sSub p1 p2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := b + g) (x3 := I) (x4 := S) hchk
              simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
              exact hev
            have hle0 : (b + g + d) * (S - I) ≤ 0 := by rw [← hid]; exact sub_nonpos_of_le' h3
            exact absurd hle0 (not_le_of_lt' (mul_pos' hbgd hSmI_pos))
          · -- Pair 6: f(S, S) <= I and f(I, S) >= S => (b + d + S)*(S - I) <= 0
            have h1 := hle_num S S I hS_pos hS_pos hSS_le
            have h2 := hge_num I S S hI_pos hS_pos hIS_ge
            have h3 := hsub_ineq _ _ _ _ h2 h1
            have hid : (S * (d + e * I + S) - I * (d + e * S + S)) -
                ((a + b * I + g * S) - (a + b * S + g * S)) = (b + d + S) * (S - I) := by
              have hA : (a + b * I + g * S) - (a + b * S + g * S) = b * (I - S) := by
                rw [mul_sub']
                let p1 := sSub (sAdd (sAdd pV0 pV1) pV3) (sAdd (sAdd pV0 pV2) pV3)
                have hchk : sSub p1 (sSub pV1 pV2) = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b * I) (x2 := b * S) (x3 := g * S) (x4 := 0) hchk
                simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
              rw [hA]
              let p1 := sSub (sSub (sMul pV4 (sAdd (sAdd pV0 (sMul pV1 pV3)) pV4))
                  (sMul pV3 (sAdd (sAdd pV0 (sMul pV1 pV4)) pV4))) (sMul pV2 (sSub pV3 pV4))
              let p2 := sMul (sAdd (sAdd pV2 pV0) pV4) (sSub pV4 pV3)
              have hchk : sSub p1 p2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := b) (x3 := I) (x4 := S) hchk
              simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
              exact hev
            have hle0 : (b + d + S) * (S - I) ≤ 0 := by rw [← hid]; exact sub_nonpos_of_le' h3
            exact absurd hle0 (not_le_of_lt' (mul_pos' (add_pos_of_nonneg_of_pos' (add_nonneg' hb hd) hS_pos) hSmI_pos))
          · -- Pair 7: f(S, S) <= I and f(S, I) >= S => (g + d + e*S)*(S - I) <= 0
            have h1 := hle_num S S I hS_pos hS_pos hSS_le
            have h2 := hge_num S I S hS_pos hI_pos hSI_ge
            have h3 := hsub_ineq _ _ _ _ h2 h1
            have hid : (S * (d + e * S + I) - I * (d + e * S + S)) -
                ((a + b * S + g * I) - (a + b * S + g * S)) = (g + d + e * S) * (S - I) := by
              have hA : (a + b * S + g * I) - (a + b * S + g * S) = g * (I - S) := by
                rw [mul_sub']
                let p1 := sSub (sAdd pV0 pV1) (sAdd pV0 pV2)
                have hchk : sSub p1 (sSub pV1 pV2) = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := a + b * S) (x1 := g * I) (x2 := g * S) (x3 := 0) (x4 := 0) hchk
                simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
              rw [hA]
              let p1 := sSub (sSub (sMul pV4 (sAdd (sAdd pV0 (sMul pV1 pV4)) pV3))
                  (sMul pV3 (sAdd (sAdd pV0 (sMul pV1 pV4)) pV4))) (sMul pV2 (sSub pV3 pV4))
              let p2 := sMul (sAdd (sAdd pV2 pV0) (sMul pV1 pV4)) (sSub pV4 pV3)
              have hchk : sSub p1 p2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := g) (x3 := I) (x4 := S) hchk
              simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
              exact hev
            have hle0 : (g + d + e * S) * (S - I) ≤ 0 := by rw [← hid]; exact sub_nonpos_of_le' h3
            have hpos : 0 < g + d + e * S := by
              have heS : e ≤ e * S := by
                have h := mul_le_mul_of_nonneg_left' h1_leS he; rw [mul_one'] at h; exact h
              have hsum : d + e + g ≤ g + d + e * S := by
                have h := add_le_add_left' heS (g + d)
                have hL : g + d + e = d + e + g := by rw [add_comm' g d, add_assoc', add_comm' g e, ← add_assoc']
                rw [hL] at h; exact h
              exact lt_of_lt_of_le' hdeg hsum
            exact absurd hle0 (not_le_of_lt' (mul_pos' hpos hSmI_pos))

/-- Iterate the 4-corner box `[m_k, M_k] ↦ [boxMin, boxMax]`. -/
noncomputable def boxIter (a b g d e m0 M0 : R) : Nat → R × R
  | 0 => (m0, M0)
  | k + 1 =>
    let p := boxIter a b g d e m0 M0 k
    (boxMin a b g d e p.1 p.2, boxMax a b g d e p.1 p.2)

/-- Lipschitz continuity of `normF` on `[m0, M0] × [m0, M0]`. -/
theorem normF_lipschitz {a b g d e m0 M0 x1 y1 x2 y2 : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hm0 : 0 < m0) (h1 : m0 ≤ x1) (h2 : x1 ≤ M0) (h3 : m0 ≤ y1) (h4 : y1 ≤ M0)
    (h5 : m0 ≤ x2) (_h6 : x2 ≤ M0) (h7 : m0 ≤ y2) (_h8 : y2 ≤ M0) :
    absR (normF a b g d e x1 y1 - normF a b g d e x2 y2) ≤
      (((a + b * M0 + g * M0) * (e + 1) + (d + e * M0 + M0) * (b + g)) / (m0 * m0)) *
      maxR (absR (x1 - x2)) (absR (y1 - y2)) := by
  have hM0 : 0 < M0 := lt_of_lt_of_le' hm0 (le_trans' h1 h2)
  have hden1_ge : m0 ≤ d + e * x1 + y1 := by
    have hnn : 0 ≤ d + e * x1 := add_nonneg' hd (mul_nonneg' he (le_of_lt' (lt_of_lt_of_le' hm0 h1)))
    have h := add_le_add' hnn h3; rw [zero_add'] at h; exact h
  have hden2_ge : m0 ≤ d + e * x2 + y2 := by
    have hnn : 0 ≤ d + e * x2 := add_nonneg' hd (mul_nonneg' he (le_of_lt' (lt_of_lt_of_le' hm0 h5)))
    have h := add_le_add' hnn h7; rw [zero_add'] at h; exact h
  have hden1_pos : 0 < d + e * x1 + y1 := lt_of_lt_of_le' hm0 hden1_ge
  have hden2_pos : 0 < d + e * x2 + y2 := lt_of_lt_of_le' hm0 hden2_ge
  have hden1_le : d + e * x1 + y1 ≤ d + e * M0 + M0 :=
    add_le_add' (add_le_add_left' (mul_le_mul_of_nonneg_left' h2 he) d) h4
  have hnum1_le : a + b * x1 + g * y1 ≤ a + b * M0 + g * M0 :=
    add_le_add' (add_le_add_left' (mul_le_mul_of_nonneg_left' h2 hb) a) (mul_le_mul_of_nonneg_left' h4 hg)
  have hnum1_nn : 0 ≤ a + b * x1 + g * y1 :=
    add_nonneg' (add_nonneg' ha (mul_nonneg' hb (le_of_lt' (lt_of_lt_of_le' hm0 h1))))
      (mul_nonneg' hg (le_of_lt' (lt_of_lt_of_le' hm0 h3)))
  let N1 := a + b * x1 + g * y1
  let D1 := d + e * x1 + y1
  let N2 := a + b * x2 + g * y2
  let D2 := d + e * x2 + y2
  have hdiff : normF a b g d e x1 y1 - normF a b g d e x2 y2 =
      ((N1 - N2) * D1 + N1 * (D2 - D1)) / (D1 * D2) := by
    unfold normF
    have hne1 : D1 ≠ 0 := ne_of_gt' hden1_pos
    have hne2 : D2 ≠ 0 := ne_of_gt' hden2_pos
    have hne : D1 * D2 ≠ 0 := ne_of_gt' (mul_pos' hden1_pos hden2_pos)
    have hmul : (N1 / D1 - N2 / D2) * (D1 * D2) = (N1 - N2) * D1 + N1 * (D2 - D1) := by
      rw [sub_mul', ← mul_assoc' (N1 / D1) D1 D2, div_mul_cancel' hne1,
          mul_comm' D1 D2, ← mul_assoc' (N2 / D2) D2 D1, div_mul_cancel' hne2]
      let p1 := sSub (sMul pV0 pV3) (sMul pV2 pV1)
      let p2 := sAdd (sMul (sSub pV0 pV2) pV1) (sMul pV0 (sSub pV3 pV1))
      have hchk : sSub p1 p2 = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := N1) (x1 := D1) (x2 := N2) (x3 := D2) (x4 := 0) hchk
      simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
      exact hev
    have hdiv := congrArg (· / (D1 * D2)) hmul
    change (N1 / D1 - N2 / D2) * (D1 * D2) / (D1 * D2) = _ at hdiv
    rw [mul_div_cancel_right' hne] at hdiv; exact hdiv
  let δ := maxR (absR (x1 - x2)) (absR (y1 - y2))
  have hδ_nn : 0 ≤ δ := le_trans' (absR_nonneg' (x1 - x2)) (le_max_left' _ _)
  have hN_diff : absR (N1 - N2) ≤ (b + g) * δ := by
    have h1 : N1 - N2 = b * (x1 - x2) + g * (y1 - y2) := by
      rw [mul_sub', mul_sub']
      let p1 := sSub (sAdd (sAdd pV0 pV1) pV2) (sAdd (sAdd pV0 pV3) pV4)
      let p2 := sAdd (sSub pV1 pV3) (sSub pV2 pV4)
      have hchk : sSub p1 p2 = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b * x1) (x2 := g * y1) (x3 := b * x2) (x4 := g * y2) hchk
      simp only [p1, p2, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
    rw [h1, right_distrib']
    refine le_trans' (absR_add_le' _ _) (add_le_add' ?_ ?_)
    · rw [absR_mul', absR_of_nonneg' hb]; exact mul_le_mul_of_nonneg_left' (le_max_left' _ _) hb
    · rw [absR_mul', absR_of_nonneg' hg]; exact mul_le_mul_of_nonneg_left' (le_max_right' _ _) hg
  have hD_diff : absR (D2 - D1) ≤ (e + 1) * δ := by
    have h1 : D2 - D1 = e * (x2 - x1) + (y2 - y1) := by
      rw [mul_sub']
      let p1 := sSub (sAdd (sAdd pV0 pV1) pV2) (sAdd (sAdd pV0 pV3) pV4)
      let p2 := sAdd (sSub pV1 pV3) (sSub pV2 pV4)
      have hchk : sSub p1 p2 = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e * x2) (x2 := y2) (x3 := e * x1) (x4 := y1) hchk
      simp only [p1, p2, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
    rw [h1, right_distrib', one_mul']
    refine le_trans' (absR_add_le' _ _) (add_le_add' ?_ ?_)
    · rw [absR_mul', absR_of_nonneg' he]
      have hswap : absR (x2 - x1) = absR (x1 - x2) := by
        rw [← absR_neg' (x1 - x2)]; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [hswap]; exact mul_le_mul_of_nonneg_left' (le_max_left' _ _) he
    · have hswap : absR (y2 - y1) = absR (y1 - y2) := by
        rw [← absR_neg' (y1 - y2)]; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [hswap]; exact le_max_right' _ _
  rw [hdiff]
  have hD12_pos : 0 < D1 * D2 := mul_pos' hden1_pos hden2_pos
  have hD12_ge : m0 * m0 ≤ D1 * D2 :=
    le_trans' (mul_le_mul_of_nonneg_right' hden1_ge (le_of_lt' hm0))
      (mul_le_mul_of_nonneg_left' hden2_ge (le_of_lt' hden1_pos))
  have habs_div : absR (((N1 - N2) * D1 + N1 * (D2 - D1)) / (D1 * D2)) =
      absR ((N1 - N2) * D1 + N1 * (D2 - D1)) / (D1 * D2) := by
    change absR (((N1 - N2) * D1 + N1 * (D2 - D1)) * F.inv (D1 * D2)) = _
    rw [absR_mul', absR_of_pos' (inv_pos' hD12_pos)]; rfl
  rw [habs_div]
  have hnum_abs : absR ((N1 - N2) * D1 + N1 * (D2 - D1)) ≤
      ((a + b * M0 + g * M0) * (e + 1) + (d + e * M0 + M0) * (b + g)) * δ := by
    refine le_trans' (absR_add_le' _ _) ?_
    rw [absR_mul', absR_mul', absR_of_pos' hden1_pos, absR_of_nonneg' hnum1_nn]
    have hT1 : absR (N1 - N2) * D1 ≤ (d + e * M0 + M0) * (b + g) * δ := by
      have h1 := le_trans' (mul_le_mul_of_nonneg_right' hN_diff (le_of_lt' hden1_pos))
        (mul_le_mul_of_nonneg_left' hden1_le (mul_nonneg' (add_nonneg' hb hg) hδ_nn))
      have hcomm : (b + g) * δ * (d + e * M0 + M0) = (d + e * M0 + M0) * (b + g) * δ := by
        rw [mul_comm' ((b + g) * δ), mul_assoc']
      rw [hcomm] at h1; exact h1
    have hT2 : N1 * absR (D2 - D1) ≤ (a + b * M0 + g * M0) * (e + 1) * δ := by
      have h1 := le_trans' (mul_le_mul_of_nonneg_left' hD_diff hnum1_nn)
        (mul_le_mul_of_nonneg_right' hnum1_le (mul_nonneg' (add_nonneg' he (le_of_lt' zero_lt_one')) hδ_nn))
      rw [← mul_assoc'] at h1; exact h1
    rw [right_distrib' ((a + b * M0 + g * M0) * (e + 1)) ((d + e * M0 + M0) * (b + g)) δ,
        add_comm' ((a + b * M0 + g * M0) * (e + 1) * δ)]
    exact add_le_add' hT1 hT2
  rw [div_mul_eq_mul_div']
  exact le_trans' (div_le_div_of_nonneg_right' hnum_abs hD12_pos)
    (div_le_div_of_nonneg_left'
      (mul_nonneg' (add_nonneg' (mul_nonneg' (add_nonneg' (add_nonneg' ha (mul_nonneg' hb (le_of_lt' hM0))) (mul_nonneg' hg (le_of_lt' hM0)))
        (add_nonneg' he (le_of_lt' zero_lt_one')))
        (mul_nonneg' (add_nonneg' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hM0))) (le_of_lt' hM0)) (add_nonneg' hb hg))) hδ_nn)
      (mul_pos' hm0 hm0) hD12_ge)

/-- Given an invariant box `[m0, M0]` at `N0`, nested 4-corner contraction proves `u n → 1`. -/
theorem four_corner_converges
    {a b g d e m0 M0 : R} {u : Nat → R} {N0 : Nat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hd : 0 ≤ d) (he : 0 ≤ e)
    (heq : a + b + g = d + e + 1)
    (hdeg : 0 < d + e + g) (hbgd : 0 < b + g + d)
    (hlas_g : g < d + b + (1 + 1) ∨ (g = d + b + (1 + 1) ∧ 1 < e))
    (hb_le : b ≤ d + e + g) (he_or : 0 < e ∨ b < d + g)
    (hm0 : 0 < m0) (hm0_le1 : m0 ≤ 1) (h1_leM0 : 1 ≤ M0)
    (hinv_min : m0 ≤ boxMin a b g d e m0 M0)
    (hinv_max : boxMax a b g d e m0 M0 ≤ M0)
    (hu0 : m0 ≤ u N0 ∧ u N0 ≤ M0)
    (hu1 : m0 ≤ u (N0 + 1) ∧ u (N0 + 1) ≤ M0)
    (hrec : ∀ n, u (n + 2) = normF a b g d e (u (n + 1)) (u n)) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (u n - 1) < ε := by
  let m : Nat → R := fun k => (boxIter a b g d e m0 M0 k).1
  let M : Nat → R := fun k => (boxIter a b g d e m0 M0 k).2
  have hf11 : normF a b g d e 1 1 = 1 := by
    unfold normF; rw [mul_one', mul_one', mul_one', heq]
    exact div_self' (ne_of_gt' (add_pos_of_nonneg_of_pos' (add_nonneg' hd he) zero_lt_one'))
  -- Step 1: Monotonicity of [m k, M k]: m0 <= m k <= m (k+1) <= 1 <= M (k+1) <= M k <= M0
  have hbox_mono : ∀ k, m0 ≤ m k ∧ m k ≤ m (k + 1) ∧ m (k + 1) ≤ 1 ∧
      1 ≤ M (k + 1) ∧ M (k + 1) ≤ M k ∧ M k ≤ M0 := by
    intro k; induction k with
    | zero =>
      have hm1 : m 1 = boxMin a b g d e m0 M0 := rfl
      have hM1 : M 1 = boxMax a b g d e m0 M0 := rfl
      have h1_in := normF_bounds (a := a) (b := b) (g := g) hd he hm0 hm0_le1 h1_leM0 hm0_le1 h1_leM0
      rw [hf11] at h1_in
      exact ⟨le_refl' m0, hinv_min, h1_in.1, h1_in.2, hinv_max, le_refl' M0⟩
    | succ k ih =>
      -- Since [m (k+1), M (k+1)] ⊆ [m k, M k], every corner of [m (k+1), M (k+1)] lies in [m (k+1), M (k+1)]!
      -- Wait: corner of [m (k+1), M (k+1)] lies in [m k, M k]^2, so its f-value lies in [boxMin(m k, M k), boxMax(m k, M k)] = [m (k+1), M (k+1)]!
      have hmk_pos : 0 < m k := lt_of_lt_of_le' hm0 ih.1
      have hmk1_pos : 0 < m (k + 1) := lt_of_lt_of_le' hmk_pos ih.2.1
      have hmk1_leM : m (k + 1) ≤ M (k + 1) := le_trans' ih.2.2.1 ih.2.2.2.1
      have hmk1_leMk : m (k + 1) ≤ M k := le_trans' hmk1_leM ih.2.2.2.2.1
      have hmk_leMk1 : m k ≤ M (k + 1) := le_trans' ih.2.1 hmk1_leM
      have hc1 := normF_bounds (a := a) (b := b) (g := g) hd he hmk_pos ih.2.1 hmk1_leMk ih.2.1 hmk1_leMk
      have hc2 := normF_bounds (a := a) (b := b) (g := g) hd he hmk_pos ih.2.1 hmk1_leMk hmk_leMk1 ih.2.2.2.2.1
      have hc3 := normF_bounds (a := a) (b := b) (g := g) hd he hmk_pos hmk_leMk1 ih.2.2.2.2.1 ih.2.1 hmk1_leMk
      have hc4 := normF_bounds (a := a) (b := b) (g := g) hd he hmk_pos hmk_leMk1 ih.2.2.2.2.1 hmk_leMk1 ih.2.2.2.2.1
      have h1_in := normF_bounds (a := a) (b := b) (g := g) hd he hmk1_pos ih.2.2.1 ih.2.2.2.1 ih.2.2.1 ih.2.2.2.1
      rw [hf11] at h1_in
      refine ⟨le_trans' ih.1 ih.2.1, ?_, h1_in.1, h1_in.2, ?_, le_trans' ih.2.2.2.2.1 ih.2.2.2.2.2⟩
      · exact le_min' (le_min' hc1.1 hc2.1) (le_min' hc3.1 hc4.1)
      · exact max_le' (max_le' hc1.2 hc2.2) (max_le' hc3.2 hc4.2)
  -- Step 2: Orbit containment: ∀ k n, N0 + 2 * k ≤ n → m k ≤ u n ∧ u n ≤ M k
  have horbit_in : ∀ k n, N0 + 2 * k ≤ n → m k ≤ u n ∧ u n ≤ M k := by
    intro k; induction k with
    | zero =>
      intro n hn
      -- Strong induction on n - N0
      have hpair : ∀ j, (m 0 ≤ u (N0 + j) ∧ u (N0 + j) ≤ M 0) ∧
          (m 0 ≤ u (N0 + j + 1) ∧ u (N0 + j + 1) ≤ M 0) := by
        intro j; induction j with
        | zero => exact ⟨hu0, hu1⟩
        | succ j ihj =>
          refine ⟨ihj.2, ?_⟩
          have hidx : N0 + (j + 1) + 1 = (N0 + j) + 2 := by omega
          rw [hidx, hrec (N0 + j)]
          have hb := normF_bounds (a := a) (b := b) (g := g) hd he hm0 ihj.2.1 ihj.2.2 ihj.1.1 ihj.1.2
          exact ⟨le_trans' hinv_min hb.1, le_trans' hb.2 hinv_max⟩
      have hn' : n = N0 + (n - N0) := by omega
      rw [hn']; exact (hpair (n - N0)).1
    | succ k ih =>
      intro n hn
      have hidx : n = (n - 2) + 2 := by omega
      rw [hidx, hrec (n - 2)]
      have h1 := ih (n - 1) (by omega)
      have h2 := ih (n - 2) (by omega)
      have hmk_pos : 0 < m k := lt_of_lt_of_le' hm0 (hbox_mono k).1
      have hidx1 : (n - 2) + 1 = n - 1 := by omega
      rw [hidx1]
      exact normF_bounds (a := a) (b := b) (g := g) hd he hmk_pos h1.1 h1.2 h2.1 h2.2
  -- Step 3: Limits I = lim m_k and S = lim M_k exist
  rcases monotone_inc_converges (fun k => (hbox_mono k).2.1) (fun k => le_trans' (hbox_mono k).2.1 (hbox_mono k).2.2.1)
    with ⟨I, hI_ub, hI_le1, hI_conv⟩
  rcases monotone_dec_converges (fun k => (hbox_mono k).2.2.2.2.1) (fun k => le_trans' (hbox_mono k).2.2.2.1 (hbox_mono k).2.2.2.2.1)
    with ⟨S, hS_lb, h1_leS, hS_conv⟩
  have hI_ge_m0 : m0 ≤ I := hI_ub 0
  have hI_pos : 0 < I := lt_of_lt_of_le' hm0 hI_ge_m0
  have hS_le_M0 : S ≤ M0 := hS_lb 0
  -- Step 4: Continuity gives I = boxMin I S and S = boxMax I S!
  let L := ((a + b * M0 + g * M0) * (e + 1) + (d + e * M0 + M0) * (b + g)) / (m0 * m0)
  have hL_nn : 0 ≤ L := div_nonneg'
    (add_nonneg' (mul_nonneg' (add_nonneg' (add_nonneg' ha (mul_nonneg' hb (le_of_lt' (lt_of_lt_of_le' zero_lt_one' h1_leM0))))
      (mul_nonneg' hg (le_of_lt' (lt_of_lt_of_le' zero_lt_one' h1_leM0)))) (add_nonneg' he (le_of_lt' zero_lt_one')))
      (mul_nonneg' (add_nonneg' (add_nonneg' hd (mul_nonneg' he (le_of_lt' (lt_of_lt_of_le' zero_lt_one' h1_leM0))))
        (le_of_lt' (lt_of_lt_of_le' zero_lt_one' h1_leM0))) (add_nonneg' hb hg)))
    (mul_pos' hm0 hm0)
  have hmin_lip : ∀ x1 y1 x2 y2 : R, absR (minR x1 y1 - minR x2 y2) ≤ maxR (absR (x1 - x2)) (absR (y1 - y2)) := by
    intro x1 y1 x2 y2
    have hle1 : minR x1 y1 - minR x2 y2 ≤ maxR (absR (x1 - x2)) (absR (y1 - y2)) := by
      cases F.le_total x2 y2 with
      | inl hxy =>
        have h2 : minR x2 y2 = x2 := by unfold minR; split; rfl; rename_i hn; exact absurd hxy hn
        rw [h2]
        exact le_trans' (add_le_add_right' (min_le_left' x1 y1) (-x2)) (le_trans' (le_abs_self' (x1 - x2)) (le_max_left' _ _))
      | inr hyx =>
        have h2 : minR x2 y2 = y2 := by
          unfold minR; split
          · rename_i hxy; exact le_antisymm' hxy hyx
          · rfl
        rw [h2]
        exact le_trans' (add_le_add_right' (min_le_right' x1 y1) (-y2)) (le_trans' (le_abs_self' (y1 - y2)) (le_max_right' _ _))
    have hle2 : -(minR x1 y1 - minR x2 y2) ≤ maxR (absR (x1 - x2)) (absR (y1 - y2)) := by
      have hswap : -(minR x1 y1 - minR x2 y2) = minR x2 y2 - minR x1 y1 := by
        rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [hswap]
      cases F.le_total x1 y1 with
      | inl hxy =>
        have h1 : minR x1 y1 = x1 := by unfold minR; split; rfl; rename_i hn; exact absurd hxy hn
        rw [h1]
        have h2 : absR (x2 - x1) = absR (x1 - x2) := by
          rw [← absR_neg' (x1 - x2)]; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        exact le_trans' (add_le_add_right' (min_le_left' x2 y2) (-x1)) (le_trans' (le_abs_self' (x2 - x1)) (by rw [h2]; exact le_max_left' _ _))
      | inr hyx =>
        have h1 : minR x1 y1 = y1 := by
          unfold minR; split
          · rename_i hxy; exact le_antisymm' hxy hyx
          · rfl
        rw [h1]
        have h2 : absR (y2 - y1) = absR (y1 - y2) := by
          rw [← absR_neg' (y1 - y2)]; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        exact le_trans' (add_le_add_right' (min_le_right' x2 y2) (-y1)) (le_trans' (le_abs_self' (y2 - y1)) (by rw [h2]; exact le_max_right' _ _))
    unfold absR; split; exact hle1; exact hle2
  have hmax_lip : ∀ x1 y1 x2 y2 : R, absR (maxR x1 y1 - maxR x2 y2) ≤ maxR (absR (x1 - x2)) (absR (y1 - y2)) := by
    intro x1 y1 x2 y2
    have hle1 : maxR x1 y1 - maxR x2 y2 ≤ maxR (absR (x1 - x2)) (absR (y1 - y2)) := by
      unfold maxR; split
      · -- max x1 y1 = y1 => y1 - max x2 y2 <= y1 - y2 <= |y1 - y2|
        have h1 : y2 ≤ (if x2 ≤ y2 then y2 else x2) := le_max_right' x2 y2
        exact le_trans' (add_le_add_left' (neg_le_neg' h1) y1) (le_trans' (le_abs_self' (y1 - y2)) (le_max_right' _ _))
      · have h1 : x2 ≤ (if x2 ≤ y2 then y2 else x2) := le_max_left' x2 y2
        exact le_trans' (add_le_add_left' (neg_le_neg' h1) x1) (le_trans' (le_abs_self' (x1 - x2)) (le_max_left' _ _))
    have hle2 : -(maxR x1 y1 - maxR x2 y2) ≤ maxR (absR (x1 - x2)) (absR (y1 - y2)) := by
      have hswap : -(maxR x1 y1 - maxR x2 y2) = maxR x2 y2 - maxR x1 y1 := by
        rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [hswap]
      unfold maxR; split
      · have h1 : y1 ≤ (if x1 ≤ y1 then y1 else x1) := le_max_right' x1 y1
        have h2 : absR (y2 - y1) = absR (y1 - y2) := by
          rw [← absR_neg' (y1 - y2)]; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        exact le_trans' (add_le_add_left' (neg_le_neg' h1) y2) (le_trans' (le_abs_self' (y2 - y1)) (by rw [h2]; exact le_max_right' _ _))
      · have h1 : x1 ≤ (if x1 ≤ y1 then y1 else x1) := le_max_left' x1 y1
        have h2 : absR (x2 - x1) = absR (x1 - x2) := by
          rw [← absR_neg' (x1 - x2)]; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        exact le_trans' (add_le_add_left' (neg_le_neg' h1) x2) (le_trans' (le_abs_self' (x2 - x1)) (by rw [h2]; exact le_max_left' _ _))
    unfold absR; split; exact hle1; exact hle2
  have hI_eq : I = boxMin a b g d e I S := by
    have habs0 : ∀ η : R, 0 < η → absR (I - boxMin a b g d e I S) < η := by
      intro η hη
      have hLp1 : 0 < L + 1 := add_pos_of_nonneg_of_pos' hL_nn zero_lt_one'
      let δ := η / (L + 1)
      have hδ_pos : 0 < δ := div_pos' hη hLp1
      rcases hI_conv δ hδ_pos with ⟨K1, hK1⟩
      rcases hS_conv δ hδ_pos with ⟨K2, hK2⟩
      let k := Nat.max K1 K2
      have hmk_abs : absR (m k - I) < δ := by
        have h1 : I - δ < m k := hK1 k (Nat.le_max_left K1 K2)
        have h2 : m k ≤ I := hI_ub k
        have hsub : absR (m k - I) = I - m k := by
          rw [← absR_neg' (m k - I)]
          have hs : -(m k - I) = I - m k := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [hs, absR_of_nonneg' (sub_nonneg_of_le' h2)]
        rw [hsub]
        have h3 := add_lt_add_right' h1 (δ - m k)
        have hL : I - δ + (δ - m k) = I - m k := by
          let p1 := sAdd (sSub pV0 pV1) (sSub pV1 pV2)
          have hchk : sSub p1 (sSub pV0 pV2) = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := I) (x1 := δ) (x2 := m k) (x3 := 0) (x4 := 0) hchk
          simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
        have hR : m k + (δ - m k) = δ := by
          rw [sub_def', add_comm' δ (-m k), ← add_assoc', add_right_neg', zero_add']
        rw [hL, hR] at h3; exact h3
      have hmk1_abs : absR (I - m (k + 1)) < δ := by
        have h1 : I - δ < m (k + 1) := hK1 (k + 1) (Nat.le_trans (Nat.le_max_left K1 K2) (Nat.le_succ _))
        have h2 : m (k + 1) ≤ I := hI_ub (k + 1)
        rw [absR_of_nonneg' (sub_nonneg_of_le' h2)]
        have h3 := add_lt_add_right' h1 (δ - m (k + 1))
        have hL : I - δ + (δ - m (k + 1)) = I - m (k + 1) := by
          let p1 := sAdd (sSub pV0 pV1) (sSub pV1 pV2)
          have hchk : sSub p1 (sSub pV0 pV2) = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := I) (x1 := δ) (x2 := m (k + 1)) (x3 := 0) (x4 := 0) hchk
          simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
        have hR : m (k + 1) + (δ - m (k + 1)) = δ := by
          rw [sub_def', add_comm' δ (-m (k + 1)), ← add_assoc', add_right_neg', zero_add']
        rw [hL, hR] at h3; exact h3
      have hMk_abs : absR (M k - S) < δ := by
        have h1 : M k < S + δ := hK2 k (Nat.le_max_right K1 K2)
        have h2 : S ≤ M k := hS_lb k
        rw [absR_of_nonneg' (sub_nonneg_of_le' h2)]
        have h3 := add_lt_add_right' h1 (-S)
        have hR : S + δ + -S = δ := by rw [add_comm' S δ, add_assoc', add_right_neg', add_zero']
        rw [hR] at h3; exact h3
      have hbox_d : absR (m (k + 1) - boxMin a b g d e I S) ≤ L * maxR (absR (m k - I)) (absR (M k - S)) := by
        show absR (boxMin a b g d e (m k) (M k) - boxMin a b g d e I S) ≤ _
        have hmk_in := (hbox_mono k).1
        have hmk_leM0 : m k ≤ M0 := le_trans' (le_trans' (hbox_mono k).2.1 (hbox_mono k).2.2.1) h1_leM0
        have hMk_in := (hbox_mono k).2.2.2.2.2
        have hMk_gem0 : m0 ≤ M k := le_trans' hm0_le1 (le_trans' (hbox_mono k).2.2.2.1 (hbox_mono k).2.2.2.2.1)
        have hI_leM0 : I ≤ M0 := le_trans' hI_le1 h1_leM0
        have hS_gem0 : m0 ≤ S := le_trans' hm0_le1 h1_leS
        let D := maxR (absR (m k - I)) (absR (M k - S))
        have hD_mm : maxR (absR (m k - I)) (absR (m k - I)) ≤ D := max_le' (le_max_left' _ _) (le_max_left' _ _)
        have hD_mM : maxR (absR (m k - I)) (absR (M k - S)) ≤ D := le_refl' D
        have hD_Mm : maxR (absR (M k - S)) (absR (m k - I)) ≤ D := max_le' (le_max_right' _ _) (le_max_left' _ _)
        have hD_MM : maxR (absR (M k - S)) (absR (M k - S)) ≤ D := max_le' (le_max_right' _ _) (le_max_right' _ _)
        have hc1 := le_trans' (normF_lipschitz ha hb hg hd he hm0 hmk_in hmk_leM0 hmk_in hmk_leM0 hI_ge_m0 hI_leM0 hI_ge_m0 hI_leM0)
          (mul_le_mul_of_nonneg_left' hD_mm hL_nn)
        have hc2 := le_trans' (normF_lipschitz ha hb hg hd he hm0 hmk_in hmk_leM0 hMk_gem0 hMk_in hI_ge_m0 hI_leM0 hS_gem0 hS_le_M0)
          (mul_le_mul_of_nonneg_left' hD_mM hL_nn)
        have hc3 := le_trans' (normF_lipschitz ha hb hg hd he hm0 hMk_gem0 hMk_in hmk_in hmk_leM0 hS_gem0 hS_le_M0 hI_ge_m0 hI_leM0)
          (mul_le_mul_of_nonneg_left' hD_Mm hL_nn)
        have hc4 := le_trans' (normF_lipschitz ha hb hg hd he hm0 hMk_gem0 hMk_in hMk_gem0 hMk_in hS_gem0 hS_le_M0 hS_gem0 hS_le_M0)
          (mul_le_mul_of_nonneg_left' hD_MM hL_nn)
        unfold boxMin
        exact le_trans' (hmin_lip _ _ _ _) (max_le' (le_trans' (hmin_lip _ _ _ _) (max_le' hc1 hc2))
          (le_trans' (hmin_lip _ _ _ _) (max_le' hc3 hc4)))
      have htri : absR (I - boxMin a b g d e I S) ≤ absR (I - m (k + 1)) + absR (m (k + 1) - boxMin a b g d e I S) := by
        have h1 : I - boxMin a b g d e I S = (I - m (k + 1)) + (m (k + 1) - boxMin a b g d e I S) := by
          let p1 := sAdd (sSub pV0 pV1) (sSub pV1 pV2)
          have hchk : sSub p1 (sSub pV0 pV2) = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := I) (x1 := m (k + 1)) (x2 := boxMin a b g d e I S) (x3 := 0) (x4 := 0) hchk
          simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev.symm
        rw [h1]; exact absR_add_le' _ _
      have hD_le : maxR (absR (m k - I)) (absR (M k - S)) ≤ δ := max_le' (le_of_lt' hmk_abs) (le_of_lt' hMk_abs)
      have htot : absR (I - m (k + 1)) + absR (m (k + 1) - boxMin a b g d e I S) < δ + L * δ :=
        add_lt_add_of_lt_of_le' hmk1_abs (le_trans' hbox_d (mul_le_mul_of_nonneg_left' hD_le hL_nn))
      have heq_η : δ + L * δ = η := by
        have h1 : δ + L * δ = (L + 1) * δ := by rw [right_distrib', one_mul', add_comm']
        rw [h1, mul_div_cancel' (ne_of_gt' hLp1)]
      rw [heq_η] at htot
      exact lt_of_le_of_lt' htri htot
    cases lt_or_ge' (0 : R) (absR (I - boxMin a b g d e I S)) with
    | inl hpos => exact absurd (habs0 _ hpos) (lt_irrefl' _)
    | inr hle =>
      have h0 : absR (I - boxMin a b g d e I S) = 0 := le_antisymm' hle (absR_nonneg' _)
      have hdiff0 : I - boxMin a b g d e I S = 0 := by
        unfold absR at h0; split at h0
        · exact h0
        · have h := congrArg (-·) h0; change -(-(I - boxMin a b g d e I S)) = -(0 : R) at h
          rw [neg_neg', neg_zero'] at h; exact h
      have h := congrArg (· + boxMin a b g d e I S) hdiff0
      change I - boxMin a b g d e I S + boxMin a b g d e I S = 0 + boxMin a b g d e I S at h
      rw [sub_def', add_assoc', add_left_neg', add_zero', zero_add'] at h; exact h
  have hS_eq : S = boxMax a b g d e I S := by
    have habs0 : ∀ η : R, 0 < η → absR (S - boxMax a b g d e I S) < η := by
      intro η hη
      have hLp1 : 0 < L + 1 := add_pos_of_nonneg_of_pos' hL_nn zero_lt_one'
      let δ := η / (L + 1)
      have hδ_pos : 0 < δ := div_pos' hη hLp1
      rcases hI_conv δ hδ_pos with ⟨K1, hK1⟩
      rcases hS_conv δ hδ_pos with ⟨K2, hK2⟩
      let k := Nat.max K1 K2
      have hmk_abs : absR (m k - I) < δ := by
        have h1 : I - δ < m k := hK1 k (Nat.le_max_left K1 K2)
        have h2 : m k ≤ I := hI_ub k
        have hsub : absR (m k - I) = I - m k := by
          rw [← absR_neg' (m k - I)]
          have hs : -(m k - I) = I - m k := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [hs, absR_of_nonneg' (sub_nonneg_of_le' h2)]
        rw [hsub]
        have h3 := add_lt_add_right' h1 (δ - m k)
        have hL : I - δ + (δ - m k) = I - m k := by
          let p1 := sAdd (sSub pV0 pV1) (sSub pV1 pV2)
          have hchk : sSub p1 (sSub pV0 pV2) = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := I) (x1 := δ) (x2 := m k) (x3 := 0) (x4 := 0) hchk
          simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
        have hR : m k + (δ - m k) = δ := by
          rw [sub_def', add_comm' δ (-m k), ← add_assoc', add_right_neg', zero_add']
        rw [hL, hR] at h3; exact h3
      have hMk_abs : absR (M k - S) < δ := by
        have h1 : M k < S + δ := hK2 k (Nat.le_max_right K1 K2)
        have h2 : S ≤ M k := hS_lb k
        rw [absR_of_nonneg' (sub_nonneg_of_le' h2)]
        have h3 := add_lt_add_right' h1 (-S)
        have hR : S + δ + -S = δ := by rw [add_comm' S δ, add_assoc', add_right_neg', add_zero']
        rw [hR] at h3; exact h3
      have hMk1_abs : absR (S - M (k + 1)) < δ := by
        have h1 : M (k + 1) < S + δ := hK2 (k + 1) (Nat.le_trans (Nat.le_max_right K1 K2) (Nat.le_succ _))
        have h2 : S ≤ M (k + 1) := hS_lb (k + 1)
        have hsub : absR (S - M (k + 1)) = M (k + 1) - S := by
          rw [← absR_neg' (S - M (k + 1))]
          have hs : -(S - M (k + 1)) = M (k + 1) - S := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [hs, absR_of_nonneg' (sub_nonneg_of_le' h2)]
        rw [hsub]
        have h3 := add_lt_add_right' h1 (-S)
        have hR : S + δ + -S = δ := by rw [add_comm' S δ, add_assoc', add_right_neg', add_zero']
        rw [hR] at h3; exact h3
      have hbox_d : absR (M (k + 1) - boxMax a b g d e I S) ≤ L * maxR (absR (m k - I)) (absR (M k - S)) := by
        show absR (boxMax a b g d e (m k) (M k) - boxMax a b g d e I S) ≤ _
        have hmk_in := (hbox_mono k).1
        have hmk_leM0 : m k ≤ M0 := le_trans' (le_trans' (hbox_mono k).2.1 (hbox_mono k).2.2.1) h1_leM0
        have hMk_in := (hbox_mono k).2.2.2.2.2
        have hMk_gem0 : m0 ≤ M k := le_trans' hm0_le1 (le_trans' (hbox_mono k).2.2.2.1 (hbox_mono k).2.2.2.2.1)
        have hI_leM0 : I ≤ M0 := le_trans' hI_le1 h1_leM0
        have hS_gem0 : m0 ≤ S := le_trans' hm0_le1 h1_leS
        let D := maxR (absR (m k - I)) (absR (M k - S))
        have hD_mm : maxR (absR (m k - I)) (absR (m k - I)) ≤ D := max_le' (le_max_left' _ _) (le_max_left' _ _)
        have hD_mM : maxR (absR (m k - I)) (absR (M k - S)) ≤ D := le_refl' D
        have hD_Mm : maxR (absR (M k - S)) (absR (m k - I)) ≤ D := max_le' (le_max_right' _ _) (le_max_left' _ _)
        have hD_MM : maxR (absR (M k - S)) (absR (M k - S)) ≤ D := max_le' (le_max_right' _ _) (le_max_right' _ _)
        have hc1 := le_trans' (normF_lipschitz ha hb hg hd he hm0 hmk_in hmk_leM0 hmk_in hmk_leM0 hI_ge_m0 hI_leM0 hI_ge_m0 hI_leM0)
          (mul_le_mul_of_nonneg_left' hD_mm hL_nn)
        have hc2 := le_trans' (normF_lipschitz ha hb hg hd he hm0 hmk_in hmk_leM0 hMk_gem0 hMk_in hI_ge_m0 hI_leM0 hS_gem0 hS_le_M0)
          (mul_le_mul_of_nonneg_left' hD_mM hL_nn)
        have hc3 := le_trans' (normF_lipschitz ha hb hg hd he hm0 hMk_gem0 hMk_in hmk_in hmk_leM0 hS_gem0 hS_le_M0 hI_ge_m0 hI_leM0)
          (mul_le_mul_of_nonneg_left' hD_Mm hL_nn)
        have hc4 := le_trans' (normF_lipschitz ha hb hg hd he hm0 hMk_gem0 hMk_in hMk_gem0 hMk_in hS_gem0 hS_le_M0 hS_gem0 hS_le_M0)
          (mul_le_mul_of_nonneg_left' hD_MM hL_nn)
        unfold boxMax
        exact le_trans' (hmax_lip _ _ _ _) (max_le' (le_trans' (hmax_lip _ _ _ _) (max_le' hc1 hc2))
          (le_trans' (hmax_lip _ _ _ _) (max_le' hc3 hc4)))
      have htri : absR (S - boxMax a b g d e I S) ≤ absR (S - M (k + 1)) + absR (M (k + 1) - boxMax a b g d e I S) := by
        have h1 : S - boxMax a b g d e I S = (S - M (k + 1)) + (M (k + 1) - boxMax a b g d e I S) := by
          let p1 := sAdd (sSub pV0 pV1) (sSub pV1 pV2)
          have hchk : sSub p1 (sSub pV0 pV2) = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := S) (x1 := M (k + 1)) (x2 := boxMax a b g d e I S) (x3 := 0) (x4 := 0) hchk
          simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev.symm
        rw [h1]; exact absR_add_le' _ _
      have hD_le : maxR (absR (m k - I)) (absR (M k - S)) ≤ δ := max_le' (le_of_lt' hmk_abs) (le_of_lt' hMk_abs)
      have htot : absR (S - M (k + 1)) + absR (M (k + 1) - boxMax a b g d e I S) < δ + L * δ :=
        add_lt_add_of_lt_of_le' hMk1_abs (le_trans' hbox_d (mul_le_mul_of_nonneg_left' hD_le hL_nn))
      have heq_η : δ + L * δ = η := by
        have h1 : δ + L * δ = (L + 1) * δ := by rw [right_distrib', one_mul', add_comm']
        rw [h1, mul_div_cancel' (ne_of_gt' hLp1)]
      rw [heq_η] at htot
      exact lt_of_le_of_lt' htri htot
    cases lt_or_ge' (0 : R) (absR (S - boxMax a b g d e I S)) with
    | inl hpos => exact absurd (habs0 _ hpos) (lt_irrefl' _)
    | inr hle =>
      have h0 : absR (S - boxMax a b g d e I S) = 0 := le_antisymm' hle (absR_nonneg' _)
      have hdiff0 : S - boxMax a b g d e I S = 0 := by
        unfold absR at h0; split at h0
        · exact h0
        · have h := congrArg (-·) h0; change -(-(S - boxMax a b g d e I S)) = -(0 : R) at h
          rw [neg_neg', neg_zero'] at h; exact h
      have h := congrArg (· + boxMax a b g d e I S) hdiff0
      change S - boxMax a b g d e I S + boxMax a b g d e I S = 0 + boxMax a b g d e I S at h
      rw [sub_def', add_assoc', add_left_neg', add_zero', zero_add'] at h; exact h
  -- Step 5: Apply four_corner_fixed_point_eq_one => I = 1 ∧ S = 1!
  have hIS1 := four_corner_fixed_point_eq_one ha hb hg hd he heq hdeg hbgd hlas_g hb_le he_or
    hI_pos hI_le1 h1_leS hI_eq hS_eq
  -- Step 6: Conclude u n → 1!
  intro ε hε
  rcases hI_conv ε hε with ⟨K1, hK1⟩
  rcases hS_conv ε hε with ⟨K2, hK2⟩
  let K := Nat.max K1 K2
  refine ⟨N0 + 2 * K, fun n hn => ?_⟩
  have hbound := horbit_in K n hn
  have hm_gt : 1 - ε < m K := by rw [← hIS1.1]; exact hK1 K (Nat.le_max_left K1 K2)
  have hM_lt : M K < 1 + ε := by rw [← hIS1.2]; exact hK2 K (Nat.le_max_right K1 K2)
  have hu_gt : 1 - ε < u n := lt_of_lt_of_le' hm_gt hbound.1
  have hu_lt : u n < 1 + ε := lt_of_le_of_lt' hbound.2 hM_lt
  unfold absR; split
  · have h := add_lt_add_right' hu_lt (-1)
    rw [add_comm' 1 ε, add_assoc', add_right_neg', add_zero'] at h; exact h
  · have h := add_lt_add_right' hu_gt (ε - u n)
    have hL : 1 - ε + (ε - u n) = -(u n - 1) := by
      let p1 := sAdd (sSub pC1 pV0) (sSub pV0 pV1)
      let p2 := sNeg (sSub pV1 pC1)
      have hchk : sSub p1 p2 = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := ε) (x1 := u n) (x2 := 0) (x3 := 0) (x4 := 0) hchk
      simp only [p1, p2, eval_sAdd, eval_sSub, eval_sNeg, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
    have hR : u n + (ε - u n) = ε := by rw [sub_def', add_comm' ε (-u n), ← add_assoc', add_right_neg', zero_add']
    rw [hL, hR] at h; exact h

/-- Quadrants 1 (`b ≤ e ∧ g ≤ 1`) and 4 (`e ≤ b ∧ 1 ≤ g`):
    Cayley-Möbius transform `w = (u - 1) / (u + 1)` gives immediate invariant box `[m0, M0]`,
    and either `four_corner_converges` (when `0 < b + g + d`) or 3-step negative-convex-combination
    contraction (when `b = g = d = 0`, `a = e + 1`) proves `u n → 1`. -/
theorem quadrant14_converges
    {a b g d e : R} {u : Nat → R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hd : 0 ≤ d) (he : 0 ≤ e)
    (heq : a + b + g = d + e + 1)
    (hdeg : 0 < d + e + g)
    (hlas_g : g < d + b + (1 + 1) ∨ (g = d + b + (1 + 1) ∧ 1 < e))
    (hquad : (b ≤ e ∧ g ≤ 1) ∨ (e ≤ b ∧ 1 ≤ g))
    (hu_pos : ∀ n, 0 < u n)
    (hrec : ∀ n, u (n + 2) = normF a b g d e (u (n + 1)) (u n)) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (u n - 1) < ε := by
  -- Cayley-Möbius step identity for any x, y > 0:
  -- w(z) = ((b - e)*(x + 1)*w(x) + (g - 1)*(y + 1)*w(y)) / ((a + d) + (b + e)*x + (g + 1)*y)
  let w : R → R := fun x => (x - 1) / (x + 1)
  have hw_step : ∀ x y : R, 0 < x → 0 < y →
      w (normF a b g d e x y) =
      ((b - e) * (x + 1) * w x + (g - 1) * (y + 1) * w y) / ((a + d) + (b + e) * x + (g + 1) * y) := by
    intro x y hx hy
    have hden_f : 0 < d + e * x + y := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hx))) hy
    have hnum_f : 0 ≤ a + b * x + g * y := add_nonneg' (add_nonneg' ha (mul_nonneg' hb (le_of_lt' hx))) (mul_nonneg' hg (le_of_lt' hy))
    have hD_pos : 0 < (a + d) + (b + e) * x + (g + 1) * y :=
      add_pos_of_nonneg_of_pos' (add_nonneg' (add_nonneg' ha hd) (mul_nonneg' (add_nonneg' hb he) (le_of_lt' hx)))
        (mul_pos' (add_pos_of_nonneg_of_pos' hg zero_lt_one') hy)
    have hD_eq : (a + b * x + g * y) + (d + e * x + y) = (a + d) + (b + e) * x + (g + 1) * y := by
      rw [right_distrib' b e x, right_distrib' g 1 y, one_mul']
      have h1 : (a + b * x + g * y) + (d + e * x + y) = (a + d) + (b * x + e * x) + (g * y + y) := by
        have h2 : ∀ p1 p2 q1 q2 : R, (p1 + p2) + (q1 + q2) = (p1 + q1) + (p2 + q2) := by
          intro p1 p2 q1 q2
          let s1 := sAdd (sAdd pV0 pV1) (sAdd pV2 pV3)
          let s2 := sAdd (sAdd pV0 pV2) (sAdd pV1 pV3)
          have hchk : sSub s1 s2 = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := p1) (x1 := p2) (x2 := q1) (x3 := q2) (x4 := 0) hchk
          simp only [s1, s2, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
        rw [h2 (a + b * x) (g * y) (d + e * x) y, h2 a (b * x) d (e * x)]
      exact h1
    have hN_eq : (a + b * x + g * y) - (d + e * x + y) = (b - e) * (x - 1) + (g - 1) * (y - 1) := by
      have ha_eq : a = d + e + 1 - b - g := by
        have h := congrArg (· - b - g) heq
        have hL : (a + b + g) - b - g = a := by
          let p1 := sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV1) pV2
          have hchk : sSub p1 pV0 = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
          simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
        rw [hL] at h; exact h
      rw [ha_eq]
      have h2 : ∀ p1 p2 q1 q2 : R, (p1 + p2) - (q1 + q2) = (p1 - q1) + (p2 - q2) := by
        intro p1 p2 q1 q2
        let s1 := sSub (sAdd pV0 pV1) (sAdd pV2 pV3)
        let s2 := sAdd (sSub pV0 pV2) (sSub pV1 pV3)
        have hchk : sSub s1 s2 = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := p1) (x1 := p2) (x2 := q1) (x3 := q2) (x4 := 0) hchk
        simp only [s1, s2, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
      rw [h2 (d + e + 1 - b - g + b * x) (g * y) (d + e * x) y,
          h2 (d + e + 1 - b - g) (b * x) d (e * x)]
      rw [mul_sub', mul_one', mul_sub', mul_one', sub_mul', sub_mul', one_mul']
      have hL3 : ((d + e + 1 - b - g) - d) + (b * x - e * x) =
          (b * x - e * x) - (b - e) - (g - 1) := by
        let s1 := sAdd (sSub (sSub (sSub (sAdd (sAdd pV0 pV1) pC1) pV2) pV3) pV0) pV4
        let s2 := sSub (sSub pV4 (sSub pV2 pV1)) (sSub pV3 pC1)
        have hchk : sSub s1 s2 = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := b) (x3 := g) (x4 := b * x - e * x) hchk
        simp only [s1, s2, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
        exact hev
      rw [hL3]
      let s1 := sAdd (sSub (sSub pV0 pV1) pV2) pV3
      let s2 := sAdd (sSub pV0 pV1) (sSub pV3 pV2)
      have hchk : sSub s1 s2 = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := b * x - e * x) (x1 := b - e) (x2 := g - 1) (x3 := g * y - y) (x4 := 0) hchk
      simp only [s1, s2, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
      exact hev
    have hwx : (x + 1) * w x = x - 1 := mul_div_cancel' (ne_of_gt' (add_pos' hx zero_lt_one'))
    have hwy : (y + 1) * w y = y - 1 := mul_div_cancel' (ne_of_gt' (add_pos' hy zero_lt_one'))
    rw [mul_assoc' (b - e) (x + 1) (w x), hwx, mul_assoc' (g - 1) (y + 1) (w y), hwy]
    -- Show w (N/D) = (N - D) / (N + D)
    have hf_sub : normF a b g d e x y - 1 = ((a + b * x + g * y) - (d + e * x + y)) / (d + e * x + y) := by
      unfold normF; rw [sub_div', div_self' (ne_of_gt' hden_f)]
    have hf_add : normF a b g d e x y + 1 = ((a + b * x + g * y) + (d + e * x + y)) / (d + e * x + y) := by
      unfold normF; rw [add_div' (a + b * x + g * y) (d + e * x + y), div_self' (ne_of_gt' hden_f)]
    show (normF a b g d e x y - 1) / (normF a b g d e x y + 1) = _
    rw [hf_sub, hf_add, hN_eq, hD_eq]
    have hne_f : d + e * x + y ≠ 0 := ne_of_gt' hden_f
    have hne_D : (a + d) + (b + e) * x + (g + 1) * y ≠ 0 := ne_of_gt' hD_pos
    have hne_D' : ((a + d) + (b + e) * x + (g + 1) * y) / (d + e * x + y) ≠ 0 :=
      ne_of_gt' (div_pos' hD_pos hden_f)
    have hmul : (((b - e) * (x - 1) + (g - 1) * (y - 1)) / (d + e * x + y) /
        (((a + d) + (b + e) * x + (g + 1) * y) / (d + e * x + y))) * ((a + d) + (b + e) * x + (g + 1) * y) =
        ((b - e) * (x - 1) + (g - 1) * (y - 1)) := by
      have h1 : (((b - e) * (x - 1) + (g - 1) * (y - 1)) / (d + e * x + y) /
          (((a + d) + (b + e) * x + (g + 1) * y) / (d + e * x + y))) *
          (((a + d) + (b + e) * x + (g + 1) * y) / (d + e * x + y)) =
          ((b - e) * (x - 1) + (g - 1) * (y - 1)) / (d + e * x + y) := div_mul_cancel' hne_D'
      have h2 := congrArg (· * (d + e * x + y)) h1
      change _ * (((a + d) + (b + e) * x + (g + 1) * y) / (d + e * x + y)) * (d + e * x + y) =
        ((b - e) * (x - 1) + (g - 1) * (y - 1)) / (d + e * x + y) * (d + e * x + y) at h2
      rw [mul_assoc', div_mul_cancel' hne_f, div_mul_cancel' hne_f] at h2; exact h2
    have hdiv := congrArg (· / ((a + d) + (b + e) * x + (g + 1) * y)) hmul
    change _ * ((a + d) + (b + e) * x + (g + 1) * y) / ((a + d) + (b + e) * x + (g + 1) * y) = _ at hdiv
    rw [mul_div_cancel_right' hne_D] at hdiv; exact hdiv
  -- L1 bound: |b - e|*(x + 1) + |g - 1|*(y + 1) <= (a + d) + (b + e)*x + (g + 1)*y!
  have hl1_bound : ∀ x y : R, 0 < x → 0 < y →
      absR (b - e) * (x + 1) + absR (g - 1) * (y + 1) ≤ (a + d) + (b + e) * x + (g + 1) * y := by
    intro x y hx hy
    have h1 : absR (b - e) ≤ b + e := by
      cases F.le_total 0 (b - e) with
      | inl h => rw [absR_of_nonneg' h]; exact add_le_add_left' (le_trans' (by have h' := neg_le_neg' he; rw [neg_zero'] at h'; exact h') he) b
      | inr h =>
        have h' : 0 ≤ e - b := by
          have h1 := neg_le_neg' h; rw [neg_zero'] at h1
          have hid : -(b - e) = e - b := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [hid] at h1; exact h1
        have heq_abs : absR (b - e) = e - b := by
          rw [← absR_neg' (b - e)]
          have hid : -(b - e) = e - b := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [hid, absR_of_nonneg' h']
        rw [heq_abs, add_comm' b e]
        exact add_le_add_left' (le_trans' (by have h1 := neg_le_neg' hb; rw [neg_zero'] at h1; exact h1) hb) e
    have h2 : absR (g - 1) ≤ g + 1 := by
      cases F.le_total 0 (g - 1) with
      | inl h =>
        rw [absR_of_nonneg' h]
        have h01 : (0 : R) ≤ 1 := le_of_lt' zero_lt_one'
        have hneg10 : (-1 : R) ≤ 0 := by have h' := neg_le_neg' h01; rw [neg_zero'] at h'; exact h'
        exact add_le_add_left' (le_trans' hneg10 h01) g
      | inr h =>
        have h' : 0 ≤ 1 - g := by
          have h1 := neg_le_neg' h; rw [neg_zero'] at h1
          have hid : -(g - 1) = 1 - g := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [hid] at h1; exact h1
        have heq_abs : absR (g - 1) = 1 - g := by
          rw [← absR_neg' (g - 1)]
          have hid : -(g - 1) = 1 - g := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [hid, absR_of_nonneg' h']
        rw [heq_abs, add_comm' g 1]
        exact add_le_add_left' (le_trans' (by have h1 := neg_le_neg' hg; rw [neg_zero'] at h1; exact h1) hg) 1
    have hconst : absR (b - e) + absR (g - 1) ≤ a + d := by
      cases hquad with
      | inl hq =>
        have hbe : absR (b - e) = e - b := by
          rw [← absR_neg' (b - e)]
          have hid : -(b - e) = e - b := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [hid, absR_of_nonneg' (sub_nonneg_of_le' hq.1)]
        have hg1 : absR (g - 1) = 1 - g := by
          rw [← absR_neg' (g - 1)]
          have hid : -(g - 1) = 1 - g := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [hid, absR_of_nonneg' (sub_nonneg_of_le' hq.2)]
        rw [hbe, hg1]
        have hid : (a + d) - ((e - b) + (1 - g)) = d + d := by
          have ha_eq : a = d + e + 1 - b - g := by
            have h := congrArg (· - b - g) heq
            have hL : (a + b + g) - b - g = a := by
              let p1 := sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV1) pV2
              have hchk : sSub p1 pV0 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
              simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
            rw [hL] at h; exact h
          rw [ha_eq]
          let p1 := sSub (sAdd (sSub (sSub (sAdd (sAdd pV0 pV1) pC1) pV2) pV3) pV0)
            (sAdd (sSub pV1 pV2) (sSub pC1 pV3))
          have hchk : sSub p1 (sAdd pV0 pV0) = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := b) (x3 := g) (x4 := 0) hchk
          simp only [p1, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
        exact le_of_sub_nonneg' (by rw [hid]; exact add_nonneg' hd hd)
      | inr hq =>
        rw [absR_of_nonneg' (sub_nonneg_of_le' hq.1), absR_of_nonneg' (sub_nonneg_of_le' hq.2)]
        have hid : (a + d) - ((b - e) + (g - 1)) = a + a := by
          have hd_eq : d = a + b + g - e - 1 := by
            have h := congrArg (· - e - 1) heq
            have hR : (d + e + 1) - e - 1 = d := by
              let p1 := sSub (sSub (sAdd (sAdd pV0 pV1) pC1) pV1) pC1
              have hchk : sSub p1 pV0 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := 0) (x3 := 0) (x4 := 0) hchk
              simp only [p1, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
            rw [hR] at h; exact h.symm
          rw [hd_eq]
          let p1 := sSub (sAdd pV0 (sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV3) pC1))
            (sAdd (sSub pV1 pV3) (sSub pV2 pC1))
          have hchk : sSub p1 (sAdd pV0 pV0) = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := e) (x4 := 0) hchk
          simp only [p1, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
        exact le_of_sub_nonneg' (by rw [hid]; exact add_nonneg' ha ha)
    rw [left_distrib', mul_one', left_distrib', mul_one']
    have hL : absR (b - e) * x + absR (b - e) + (absR (g - 1) * y + absR (g - 1)) =
        (absR (b - e) + absR (g - 1)) + absR (b - e) * x + absR (g - 1) * y := by
      let p1 := sAdd (sAdd pV0 pV1) (sAdd pV2 pV3)
      let p2 := sAdd (sAdd (sAdd pV1 pV3) pV0) pV2
      have hchk : sSub p1 p2 = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := absR (b - e) * x) (x1 := absR (b - e))
        (x2 := absR (g - 1) * y) (x3 := absR (g - 1)) (x4 := 0) hchk
      simp only [p1, p2, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
    rw [hL]
    exact add_le_add' (add_le_add' hconst (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hx)))
      (mul_le_mul_of_nonneg_right' h2 (le_of_lt' hy))
  -- Therefore |w(f(x, y))| <= max(|w(x)|, |w(y)|)!
  have hw_noninc : ∀ x y : R, 0 < x → 0 < y →
      absR (w (normF a b g d e x y)) ≤ maxR (absR (w x)) (absR (w y)) := by
    intro x y hx hy
    rw [hw_step x y hx hy]
    have hD_pos : 0 < (a + d) + (b + e) * x + (g + 1) * y :=
      add_pos_of_nonneg_of_pos' (add_nonneg' (add_nonneg' ha hd) (mul_nonneg' (add_nonneg' hb he) (le_of_lt' hx)))
        (mul_pos' (add_pos_of_nonneg_of_pos' hg zero_lt_one') hy)
    have habs_div : absR (((b - e) * (x + 1) * w x + (g - 1) * (y + 1) * w y) /
        ((a + d) + (b + e) * x + (g + 1) * y)) =
        absR ((b - e) * (x + 1) * w x + (g - 1) * (y + 1) * w y) / ((a + d) + (b + e) * x + (g + 1) * y) := by
      change absR (_ * F.inv _) = _; rw [absR_mul', absR_of_pos' (inv_pos' hD_pos)]; rfl
    rw [habs_div]
    let M := maxR (absR (w x)) (absR (w y))
    have hM_nn : 0 ≤ M := le_trans' (absR_nonneg' _) (le_max_left' _ _)
    have hnum_le : absR ((b - e) * (x + 1) * w x + (g - 1) * (y + 1) * w y) ≤
        (absR (b - e) * (x + 1) + absR (g - 1) * (y + 1)) * M := by
      refine le_trans' (absR_add_le' _ _) ?_
      rw [absR_mul', absR_mul', absR_mul', absR_mul',
          absR_of_pos' (add_pos' hx zero_lt_one'), absR_of_pos' (add_pos' hy zero_lt_one'), right_distrib']
      exact add_le_add'
        (mul_le_mul_of_nonneg_left' (le_max_left' _ _) (mul_nonneg' (absR_nonneg' _) (le_of_lt' (add_pos' hx zero_lt_one'))))
        (mul_le_mul_of_nonneg_left' (le_max_right' _ _) (mul_nonneg' (absR_nonneg' _) (le_of_lt' (add_pos' hy zero_lt_one'))))
    have hle := le_trans' hnum_le (mul_le_mul_of_nonneg_right' (hl1_bound x y hx hy) hM_nn)
    rw [mul_comm' ((a + d) + (b + e) * x + (g + 1) * y) M] at hle
    exact (div_le_iff_le_mul' hD_pos).mpr hle
  -- Construct the invariant box [m0, M0] from M_w = max(|w(u 0)|, |w(u 1)|) < 1!
  have hw_lt1 : ∀ x : R, 0 < x → absR (w x) < 1 := by
    intro x hx
    have hx1 : 0 < x + 1 := add_pos' hx zero_lt_one'
    show absR ((x - 1) / (x + 1)) < 1
    have habs_div : absR ((x - 1) / (x + 1)) = absR (x - 1) / (x + 1) := by
      change absR ((x - 1) * F.inv (x + 1)) = _; rw [absR_mul', absR_of_pos' (inv_pos' hx1)]; rfl
    rw [habs_div]
    have hlt : absR (x - 1) < x + 1 := by
      unfold absR; split
      · have h := add_lt_add_left' (add_pos' zero_lt_one' zero_lt_one') (x - 1)
        have hR : x - 1 + (1 + 1) = x + 1 := by
          rw [sub_def', add_assoc', ← add_assoc' (-1) 1 1, add_left_neg', zero_add']
        rw [add_zero', hR] at h; exact h
      · have hneg : -(x - 1) = 1 - x := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        rw [hneg]
        have h := add_lt_add_left' (add_pos' hx hx) (1 - x)
        have hR : 1 - x + (x + x) = x + 1 := by
          rw [sub_def', add_assoc', ← add_assoc' (-x) x x, add_left_neg', zero_add', add_comm']
        rw [add_zero', hR] at h; exact h
    have hdiv := div_lt_div_of_pos_right' hlt hx1
    rw [div_self' (ne_of_gt' hx1)] at hdiv; exact hdiv
  let Mw := maxR (absR (w (u 0))) (absR (w (u 1)))
  have hMw_nn : 0 ≤ Mw := le_trans' (absR_nonneg' _) (le_max_left' _ _)
  have hMw_lt1 : Mw < 1 := max_lt' (hw_lt1 (u 0) (hu_pos 0)) (hw_lt1 (u 1) (hu_pos 1))
  let m0 := (1 - Mw) / (1 + Mw)
  let M0 := (1 + Mw) / (1 - Mw)
  have h1mMw : 0 < 1 - Mw := sub_pos_of_lt' hMw_lt1
  have h1pMw : 0 < 1 + Mw := add_pos_of_pos_of_nonneg' zero_lt_one' hMw_nn
  have hm0_pos : 0 < m0 := div_pos' h1mMw h1pMw
  have hm0_le1 : m0 ≤ 1 := (div_le_iff_le_mul' h1pMw).mpr (by
    rw [one_mul']; exact add_le_add_left' (le_trans' (by have h := neg_le_neg' hMw_nn; rw [neg_zero'] at h; exact h) hMw_nn) 1)
  have h1_leM0 : 1 ≤ M0 := (le_div_iff_mul_le' h1mMw).mpr (by
    rw [one_mul']; exact add_le_add_left' (le_trans' (by have h := neg_le_neg' hMw_nn; rw [neg_zero'] at h; exact h) hMw_nn) 1)
  -- Equivalence: for x > 0, absR (w x) <= Mw <-> m0 <= x ∧ x <= M0!
  have hw_iff_box : ∀ x : R, 0 < x → (absR (w x) ≤ Mw ↔ m0 ≤ x ∧ x ≤ M0) := by
    intro x hx
    have hx1 : 0 < x + 1 := add_pos' hx zero_lt_one'
    have hle_Mw : absR (w x) ≤ Mw ↔ -(Mw * (x + 1)) ≤ x - 1 ∧ x - 1 ≤ Mw * (x + 1) := by
      have habs_div : absR (w x) = absR (x - 1) / (x + 1) := by
        show absR ((x - 1) * F.inv (x + 1)) = _; rw [absR_mul', absR_of_pos' (inv_pos' hx1)]; rfl
      rw [habs_div, div_le_iff_le_mul' hx1]
      constructor
      · intro h
        refine ⟨?_, le_trans' (le_abs_self' (x - 1)) h⟩
        have h1 := neg_le_neg' (le_trans' (neg_le_abs_self' (x - 1)) h)
        rw [neg_neg'] at h1; exact h1
      · intro ⟨h1, h2⟩
        unfold absR; split
        · exact h2
        · have h3 := neg_le_neg' h1; rw [neg_neg'] at h3; exact h3
    rw [hle_Mw]
    constructor
    · intro ⟨h1, h2⟩
      constructor
      · -- -(Mw*(x+1)) <= x - 1 => 1 - Mw <= (1 + Mw)*x => m0 <= x
        have h3 : 1 - Mw ≤ x * (1 + Mw) := by
          have h4 := add_le_add_right' h1 (1 + Mw * x)
          have hL : -(Mw * (x + 1)) + (1 + Mw * x) = 1 - Mw := by
            rw [left_distrib', mul_one', neg_add']
            let p1 := sAdd (sAdd (sNeg pV0) (sNeg pV1)) (sAdd pC1 pV0)
            have hchk : sSub p1 (sSub pC1 pV1) = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := Mw * x) (x1 := Mw) (x2 := 0) (x3 := 0) (x4 := 0) hchk
            simp only [p1, eval_sAdd, eval_sSub, eval_sNeg, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
          have hR : x - 1 + (1 + Mw * x) = x * (1 + Mw) := by
            rw [left_distrib', mul_one', mul_comm' x Mw]
            let p1 := sAdd (sSub pV0 pC1) (sAdd pC1 pV1)
            have hchk : sSub p1 (sAdd pV0 pV1) = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := Mw * x) (x2 := 0) (x3 := 0) (x4 := 0) hchk
            simp only [p1, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
          rw [hL, hR] at h4; exact h4
        exact (div_le_iff_le_mul' h1pMw).mpr h3
      · -- x - 1 <= Mw*(x+1) => x*(1 - Mw) <= 1 + Mw => x <= M0
        have h3 : x * (1 - Mw) ≤ 1 + Mw := by
          have h4 := add_le_add_right' h2 (1 - Mw * x)
          have hL : x - 1 + (1 - Mw * x) = x * (1 - Mw) := by
            rw [mul_sub', mul_one', mul_comm' x Mw]
            let p1 := sAdd (sSub pV0 pC1) (sSub pC1 pV1)
            have hchk : sSub p1 (sSub pV0 pV1) = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := Mw * x) (x2 := 0) (x3 := 0) (x4 := 0) hchk
            simp only [p1, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
          have hR : Mw * (x + 1) + (1 - Mw * x) = 1 + Mw := by
            rw [left_distrib', mul_one']
            let p1 := sAdd (sAdd pV0 pV1) (sSub pC1 pV0)
            have hchk : sSub p1 (sAdd pC1 pV1) = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := Mw * x) (x1 := Mw) (x2 := 0) (x3 := 0) (x4 := 0) hchk
            simp only [p1, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
          rw [hL, hR] at h4; exact h4
        exact (le_div_iff_mul_le' h1mMw).mpr h3
    · intro ⟨h1, h2⟩
      have h1' := (div_le_iff_le_mul' h1pMw).mp h1
      have h2' := (le_div_iff_mul_le' h1mMw).mp h2
      constructor
      · have h3 := add_le_add_right' h1' (-1 - Mw * x)
        have hL : 1 - Mw + (-1 - Mw * x) = -(Mw * (x + 1)) := by
          rw [left_distrib', mul_one', neg_add']
          let p1 := sAdd (sSub pC1 pV1) (sSub (sNeg pC1) pV0)
          let p2 := sAdd (sNeg pV0) (sNeg pV1)
          have hchk : sSub p1 p2 = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := Mw * x) (x1 := Mw) (x2 := 0) (x3 := 0) (x4 := 0) hchk
          simp only [p1, p2, eval_sAdd, eval_sSub, eval_sNeg, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
        have hR : x * (1 + Mw) + (-1 - Mw * x) = x - 1 := by
          rw [left_distrib', mul_one', mul_comm' x Mw]
          let p1 := sAdd (sAdd pV0 pV1) (sSub (sNeg pC1) pV1)
          have hchk : sSub p1 (sSub pV0 pC1) = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := Mw * x) (x2 := 0) (x3 := 0) (x4 := 0) hchk
          simp only [p1, eval_sAdd, eval_sSub, eval_sNeg, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
        rw [hL, hR] at h3; exact h3
      · have h3 := add_le_add_right' h2' (Mw * x - 1)
        have hL : x * (1 - Mw) + (Mw * x - 1) = x - 1 := by
          rw [mul_sub', mul_one', mul_comm' x Mw]
          let p1 := sAdd (sSub pV0 pV1) (sSub pV1 pC1)
          have hchk : sSub p1 (sSub pV0 pC1) = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := Mw * x) (x2 := 0) (x3 := 0) (x4 := 0) hchk
          simp only [p1, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
        have hR : 1 + Mw + (Mw * x - 1) = Mw * (x + 1) := by
          rw [left_distrib', mul_one']
          let p1 := sAdd (sAdd pC1 pV1) (sSub pV0 pC1)
          have hchk : sSub p1 (sAdd pV0 pV1) = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := Mw * x) (x1 := Mw) (x2 := 0) (x3 := 0) (x4 := 0) hchk
          simp only [p1, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
        rw [hL, hR] at h3; exact h3
  -- Now split on 0 < b + g + d vs b = g = d = 0!
  cases lt_or_ge' (0 : R) (b + g + d) with
  | inl hbgd =>
    -- Use four_corner_converges!
    have hM0_pos : 0 < M0 := lt_of_lt_of_le' zero_lt_one' h1_leM0
    have hcorner_in : ∀ x y : R, (m0 ≤ x ∧ x ≤ M0) → (m0 ≤ y ∧ y ≤ M0) →
        m0 ≤ normF a b g d e x y ∧ normF a b g d e x y ≤ M0 := by
      intro x y hx hy
      have hx_pos : 0 < x := lt_of_lt_of_le' hm0_pos hx.1
      have hy_pos : 0 < y := lt_of_lt_of_le' hm0_pos hy.1
      have hwx := (hw_iff_box x hx_pos).mpr hx
      have hwy := (hw_iff_box y hy_pos).mpr hy
      have hwf : absR (w (normF a b g d e x y)) ≤ Mw :=
        le_trans' (hw_noninc x y hx_pos hy_pos) (max_le' hwx hwy)
      -- Need normF x y > 0: since a + b + g = d + e + 1 >= 1 > 0, at least one of a, b, g > 0!
      have hf_pos : 0 < normF a b g d e x y := by
        unfold normF
        have hden : 0 < d + e * x + y := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hx_pos))) hy_pos
        let mn := minR 1 (minR x y)
        have hmn_pos : 0 < mn := lt_min' zero_lt_one' (lt_min' hx_pos hy_pos)
        have hnum_ge : (a + b + g) * mn ≤ a + b * x + g * y := by
          rw [right_distrib', right_distrib']
          exact add_le_add' (add_le_add'
            (by have h := mul_le_mul_of_nonneg_left' (min_le_left' 1 (minR x y)) ha; rw [mul_one'] at h; exact h)
            (mul_le_mul_of_nonneg_left' (le_trans' (min_le_right' 1 (minR x y)) (min_le_left' x y)) hb))
            (mul_le_mul_of_nonneg_left' (le_trans' (min_le_right' 1 (minR x y)) (min_le_right' x y)) hg)
        have habg_pos : 0 < a + b + g := by
          rw [heq]; exact add_pos_of_nonneg_of_pos' (add_nonneg' hd he) zero_lt_one'
        exact div_pos' (lt_of_lt_of_le' (mul_pos' habg_pos hmn_pos) hnum_ge) hden
      exact (hw_iff_box _ hf_pos).mp hwf
    have hm0_in : m0 ≤ m0 ∧ m0 ≤ M0 := ⟨le_refl' m0, le_trans' hm0_le1 h1_leM0⟩
    have hM0_in : m0 ≤ M0 ∧ M0 ≤ M0 := ⟨le_trans' hm0_le1 h1_leM0, le_refl' M0⟩
    have hc1 := hcorner_in m0 m0 hm0_in hm0_in
    have hc2 := hcorner_in m0 M0 hm0_in hM0_in
    have hc3 := hcorner_in M0 m0 hM0_in hm0_in
    have hc4 := hcorner_in M0 M0 hM0_in hM0_in
    have hb_le : b ≤ d + e + g := by
      cases hquad with
      | inl hq =>
        have h1 : e ≤ d + e + g := by
          have h := add_le_add_right' (add_le_add_left' hd e) g
          have hL : e + 0 + 0 = e := by rw [add_zero', add_zero']
          have h2 : 0 + e + 0 ≤ d + e + g := add_le_add' (add_le_add_right' hd e) hg
          rw [zero_add', add_zero'] at h2; exact h2
        exact le_trans' hq.1 h1
      | inr hq =>
        -- g >= 1 => b = d + e + 1 - a - g <= d + e <= d + e + g!
        have h1 : b ≤ d + e := by
          have hdiff : (d + e) - b = a + (g - 1) := by
            have hb_eq : b = d + e + 1 - a - g := by
              have h := congrArg (· - a - g) heq
              have hL : (a + b + g) - a - g = b := by
                let p1 := sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV0) pV2
                have hchk : sSub p1 pV1 = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
                simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
              rw [hL] at h; exact h
            rw [hb_eq]
            let p1 := sSub (sAdd pV0 pV1) (sSub (sSub (sAdd (sAdd pV0 pV1) pC1) pV2) pV3)
            let p2 := sAdd pV2 (sSub pV3 pC1)
            have hchk : sSub p1 p2 = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := a) (x3 := g) (x4 := 0) hchk
            simp only [p1, p2, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
            exact hev
          exact le_of_sub_nonneg' (by rw [hdiff]; exact add_nonneg' ha (sub_nonneg_of_le' hq.2))
        have h2 := add_le_add_left' hg (d + e); rw [add_zero'] at h2; exact le_trans' h1 h2
    have he_or : 0 < e ∨ b < d + g := by
      cases lt_or_ge' (0 : R) e with
      | inl h => exact Or.inl h
      | inr he_le =>
        have he0 : e = 0 := le_antisymm' he_le he
        right
        cases hquad with
        | inl hq =>
          have hb0 : b = 0 := le_antisymm' (by rw [he0] at hq; exact hq.1) hb
          rw [hb0]; rw [he0, add_zero'] at hdeg; exact hdeg
        | inr hq =>
          have h1 : b ≤ d := by
            have hdiff : d - b = a + (g - 1) := by
              have hb_eq : b = d + 1 - a - g := by
                rw [he0, add_zero'] at heq
                have h := congrArg (· - a - g) heq
                have hL : (a + b + g) - a - g = b := by
                  let p1 := sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV0) pV2
                  have hchk : sSub p1 pV1 = [] := rfl
                  have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
                  simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
                rw [hL] at h; exact h
              rw [hb_eq]
              let p1 := sSub pV0 (sSub (sSub (sAdd pV0 pC1) pV1) pV2)
              let p2 := sAdd pV1 (sSub pV2 pC1)
              have hchk : sSub p1 p2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := a) (x2 := g) (x3 := 0) (x4 := 0) hchk
              simp only [p1, p2, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
            exact le_of_sub_nonneg' (by rw [hdiff]; exact add_nonneg' ha (sub_nonneg_of_le' hq.2))
          have h2 := add_lt_add_left' (lt_of_lt_of_le' zero_lt_one' hq.2) d; rw [add_zero'] at h2
          exact lt_of_le_of_lt' h1 h2
    exact four_corner_converges (N0 := 0) ha hb hg hd he heq hdeg hbgd hlas_g hb_le he_or
      hm0_pos hm0_le1 h1_leM0
      (le_min' (le_min' hc1.1 hc2.1) (le_min' hc3.1 hc4.1))
      (max_le' (max_le' hc1.2 hc2.2) (max_le' hc3.2 hc4.2))
      ((hw_iff_box (u 0) (hu_pos 0)).mp (le_max_left' _ _))
      ((hw_iff_box (u 1) (hu_pos 1)).mp (le_max_right' _ _))
      hrec
  | inr hbgd_le =>
    -- Special case: b = g = d = 0, e > 0, a = e + 1: 3-step negative convex combination contraction!
    have hbgd0 : b + g + d = 0 := le_antisymm' hbgd_le (add_nonneg' (add_nonneg' hb hg) hd)
    have hb0 : b = 0 := by
      cases lt_or_ge' (0 : R) b with
      | inr h => exact le_antisymm' h hb
      | inl h => exact absurd (add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' h hg) hd) (by rw [hbgd0]; exact lt_irrefl' 0)
    have hg0 : g = 0 := by
      cases lt_or_ge' (0 : R) g with
      | inr h => exact le_antisymm' h hg
      | inl h => exact absurd (add_pos_of_pos_of_nonneg' (add_pos_of_nonneg_of_pos' hb h) hd) (by rw [hbgd0]; exact lt_irrefl' 0)
    have hd0 : d = 0 := by
      cases lt_or_ge' (0 : R) d with
      | inr h => exact le_antisymm' h hd
      | inl h => exact absurd (add_pos_of_nonneg_of_pos' (add_nonneg' hb hg) h) (by rw [hbgd0]; exact lt_irrefl' 0)
    have he_pos : 0 < e := by rw [hd0, hg0, zero_add', add_zero'] at hdeg; exact hdeg
    have ha_eq : a = e + 1 := by rw [hb0, hg0, hd0, add_zero', add_zero', zero_add'] at heq; exact heq
    -- All u n stay in [m0, M0]!
    have hu_in : ∀ n, m0 ≤ u n ∧ u n ≤ M0 := by
      intro n
      have hp : ∀ k, absR (w (u k)) ≤ Mw ∧ absR (w (u (k + 1))) ≤ Mw := by
        intro k; induction k with
        | zero => exact ⟨le_max_left' _ _, le_max_right' _ _⟩
        | succ k ih =>
          refine ⟨ih.2, ?_⟩
          rw [hrec k]
          exact le_trans' (hw_noninc (u (k + 1)) (u k) (hu_pos _) (hu_pos _)) (max_le' ih.2 ih.1)
      exact (hw_iff_box (u n) (hu_pos n)).mp (hp n).1
    -- For every n, w (u (n+2)) = -(α_n * w (u (n+1)) + (1 - α_n) * w (u n)) with α_n ∈ [δ0, 1 - δ0]!
    let δ0 := minR (e * (m0 + 1) / (e * (M0 + 1) + (M0 + 1))) ((m0 + 1) / (e * (M0 + 1) + (M0 + 1)))
    have hDmax_pos : 0 < e * (M0 + 1) + (M0 + 1) :=
      add_pos' (mul_pos' he_pos (add_pos' (lt_of_lt_of_le' zero_lt_one' h1_leM0) zero_lt_one'))
        (add_pos' (lt_of_lt_of_le' zero_lt_one' h1_leM0) zero_lt_one')
    have hδ0_pos : 0 < δ0 := lt_min'
      (div_pos' (mul_pos' he_pos (add_pos' hm0_pos zero_lt_one')) hDmax_pos)
      (div_pos' (add_pos' hm0_pos zero_lt_one') hDmax_pos)
    have hδ0_le1 : δ0 ≤ 1 := by
      have h1 : m0 + 1 ≤ e * (M0 + 1) + (M0 + 1) := by
        have hmM : m0 + 1 ≤ M0 + 1 := add_le_add_right' (le_trans' hm0_le1 h1_leM0) 1
        have hnn : 0 ≤ e * (M0 + 1) := mul_nonneg' he (le_of_lt' (add_pos' (lt_of_lt_of_le' zero_lt_one' h1_leM0) zero_lt_one'))
        have h2 := add_le_add' hnn hmM; rw [zero_add'] at h2; exact h2
      have h2 := div_le_div_of_nonneg_right' h1 hDmax_pos
      rw [div_self' (ne_of_gt' hDmax_pos)] at h2
      exact le_trans' (min_le_right' _ _) h2
    -- Express w(u (n+2)) = -(α * w(u (n+1)) + (1 - α) * w(u n))
    have hneg_conv : ∀ n, ∃ α : R, δ0 ≤ α ∧ α ≤ 1 - δ0 ∧
        w (u (n + 2)) = -(α * w (u (n + 1)) + (1 - α) * w (u n)) := by
      intro n
      let x := u (n + 1); let y := u n
      have hx_in := hu_in (n + 1); have hy_in := hu_in n
      let D := e * (x + 1) + (y + 1)
      have hD_pos : 0 < D := add_pos' (mul_pos' he_pos (add_pos' (hu_pos (n + 1)) zero_lt_one'))
        (add_pos' (hu_pos n) zero_lt_one')
      have hD_le : D ≤ e * (M0 + 1) + (M0 + 1) :=
        add_le_add' (mul_le_mul_of_nonneg_left' (add_le_add_right' hx_in.2 1) he) (add_le_add_right' hy_in.2 1)
      let α := e * (x + 1) / D
      have h1mα : 1 - α = (y + 1) / D := by
        have hne : D ≠ 0 := ne_of_gt' hD_pos
        have hmul : (1 - α) * D = y + 1 := by
          rw [sub_mul', one_mul', div_mul_cancel' hne]
          show e * (x + 1) + (y + 1) - e * (x + 1) = y + 1
          rw [sub_def', add_comm' (e * (x + 1)) (y + 1), add_assoc', add_right_neg', add_zero']
        have hdiv := congrArg (· / D) hmul
        change (1 - α) * D / D = (y + 1) / D at hdiv
        rw [mul_div_cancel_right' hne] at hdiv; exact hdiv
      refine ⟨α, ?_, ?_, ?_⟩
      · have h1 := div_le_div_of_nonneg_right' (mul_le_mul_of_nonneg_left' (add_le_add_right' hx_in.1 1) he) hDmax_pos
        have h2 := div_le_div_of_nonneg_left' (mul_nonneg' he (le_of_lt' (add_pos' (hu_pos (n + 1)) zero_lt_one'))) hD_pos hD_le
        exact le_trans' (min_le_left' _ _) (le_trans' h1 h2)
      · have h1 := div_le_div_of_nonneg_right' (add_le_add_right' hy_in.1 1) hDmax_pos
        have h2 := div_le_div_of_nonneg_left' (le_of_lt' (add_pos' (hu_pos n) zero_lt_one')) hD_pos hD_le
        have h3 : δ0 ≤ 1 - α := by rw [h1mα]; exact le_trans' (min_le_right' _ _) (le_trans' h1 h2)
        have h4 := add_le_add_right' h3 (α - δ0)
        have hL : δ0 + (α - δ0) = α := by rw [sub_def', add_comm' α (-δ0), ← add_assoc', add_right_neg', zero_add']
        have hR : 1 - α + (α - δ0) = 1 - δ0 := by
          rw [sub_def', sub_def', add_assoc', ← add_assoc' (-α) α (-δ0), add_left_neg', zero_add']; rfl
        rw [hL, hR] at h4; exact h4
      · rw [hrec n, hw_step x y (hu_pos (n + 1)) (hu_pos n), hb0, hg0, hd0, ha_eq]
        rw [add_zero', zero_add', zero_add', one_mul']
        have hD_eq : (e + 1) + e * x + y = D := by
          show (e + 1) + e * x + y = e * (x + 1) + (y + 1)
          rw [left_distrib', mul_one']
          let p1 := sAdd (sAdd (sAdd pV0 pC1) pV1) pV2
          let p2 := sAdd (sAdd pV1 pV0) (sAdd pV2 pC1)
          have hchk : sSub p1 p2 = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := e) (x1 := e * x) (x2 := y) (x3 := 0) (x4 := 0) hchk
          simp only [p1, p2, eval_sAdd, eval_pC1, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
        rw [hD_eq, h1mα, div_mul_eq_mul_div', div_mul_eq_mul_div', ← add_div', ← neg_div']
        congr 1
        have h0e : (0 : R) - e = -e := by rw [sub_def', zero_add']
        have h01 : (0 : R) - 1 = -1 := by rw [sub_def', zero_add']
        rw [h0e, h01, neg_mul', neg_mul', neg_mul', neg_mul', one_mul', neg_add']
    -- 3-step contraction: max(|w (u (n+3))|, |w (u (n+4))|) <= (1 - δ0*δ0) * max(|w (u n)|, |w (u (n+1))|)!
    let ρ := 1 - δ0 * δ0
    have hρ_lt1 : ρ < 1 := by
      have h := add_lt_add_left' (mul_pos' hδ0_pos hδ0_pos) ρ
      change 1 - δ0 * δ0 + 0 < 1 - δ0 * δ0 + δ0 * δ0 at h
      rw [add_zero', sub_def', add_assoc', add_left_neg', add_zero'] at h; exact h
    have hρ_nn : 0 ≤ ρ := sub_nonneg_of_le' (by
      have h := mul_le_mul_of_nonneg_left' hδ0_le1 (le_of_lt' hδ0_pos)
      rw [mul_one'] at h; exact le_trans' h hδ0_le1)
    -- Helper: if x and y have opposite signs (x*y <= 0), |α*x + (1-α)*y| <= (1 - δ0) * max(|x|, |y|)!
    have hopp_sign : ∀ x y α : R, δ0 ≤ α → α ≤ 1 - δ0 →
        ((0 ≤ x ∧ y ≤ 0) ∨ (x ≤ 0 ∧ 0 ≤ y)) →
        absR (-(α * x + (1 - α) * y)) ≤ (1 - δ0) * maxR (absR x) (absR y) := by
      intro x y α hα1 hα2 hsign
      rw [absR_neg']
      have hα_nn : 0 ≤ α := le_trans' (le_of_lt' hδ0_pos) hα1
      have h1mα_nn : 0 ≤ 1 - α := le_trans' (le_of_lt' hδ0_pos) (by
        have h1 := add_le_add_right' (neg_le_neg' hα2) 1
        have hL1 : -(1 - δ0) + 1 = δ0 := by rw [sub_def', neg_add', neg_neg', add_comm', ← add_assoc', add_right_neg', zero_add']
        have hR1 : -α + 1 = 1 - α := by rw [add_comm', sub_def']
        rw [hL1, hR1] at h1; exact h1)
      have h1mα_le : 1 - α ≤ 1 - δ0 := add_le_add_left' (neg_le_neg' hα1) 1
      let K := maxR (absR x) (absR y)
      have hK_nn : 0 ≤ K := le_trans' (absR_nonneg' x) (le_max_left' _ _)
      have hx_le : absR x ≤ K := le_max_left' _ _
      have hy_le : absR y ≤ K := le_max_right' _ _
      rcases hsign with ⟨hx_nn, hy_np⟩ | ⟨hx_np, hy_nn⟩
      · have hy_abs : -y ≤ K := by
          have h := le_trans' (neg_le_abs_self' y) hy_le; exact h
        have hup : α * x + (1 - α) * y ≤ (1 - δ0) * K := by
          have h1 : (1 - α) * y ≤ 0 := by
            have h := mul_le_mul_of_nonneg_left' hy_np h1mα_nn; rw [mul_zero'] at h; exact h
          have h2 : α * x ≤ (1 - δ0) * K :=
            le_trans' (mul_le_mul_of_nonneg_left' (by rw [← absR_of_nonneg' hx_nn]; exact hx_le) hα_nn)
              (mul_le_mul_of_nonneg_right' hα2 hK_nn)
          have h3 := add_le_add' h2 h1; rw [add_zero'] at h3; exact h3
        have hdn : -(α * x + (1 - α) * y) ≤ (1 - δ0) * K := by
          rw [neg_add', ← mul_neg' (1 - α) y]
          have h1 : -(α * x) ≤ 0 := by
            have h := neg_le_neg' (mul_nonneg' hα_nn hx_nn); rw [neg_zero'] at h; exact h
          have h2 : (1 - α) * (-y) ≤ (1 - δ0) * K :=
            le_trans' (mul_le_mul_of_nonneg_left' hy_abs h1mα_nn) (mul_le_mul_of_nonneg_right' h1mα_le hK_nn)
          have h3 := add_le_add' h1 h2; rw [zero_add'] at h3; exact h3
        exact absR_le_of_le_of_neg_le' hup hdn
      · have hx_abs : -x ≤ K := le_trans' (neg_le_abs_self' x) hx_le
        have hup : α * x + (1 - α) * y ≤ (1 - δ0) * K := by
          have h1 : α * x ≤ 0 := by
            have h := mul_le_mul_of_nonneg_left' hx_np hα_nn; rw [mul_zero'] at h; exact h
          have h2 : (1 - α) * y ≤ (1 - δ0) * K :=
            le_trans' (mul_le_mul_of_nonneg_left' (by rw [← absR_of_nonneg' hy_nn]; exact hy_le) h1mα_nn)
              (mul_le_mul_of_nonneg_right' h1mα_le hK_nn)
          have h3 := add_le_add' h1 h2; rw [zero_add'] at h3; exact h3
        have hdn : -(α * x + (1 - α) * y) ≤ (1 - δ0) * K := by
          rw [neg_add', ← mul_neg']
          have h1 : -((1 - α) * y) ≤ 0 := by
            have h := neg_le_neg' (mul_nonneg' h1mα_nn hy_nn); rw [neg_zero'] at h; exact h
          have h2 : α * (-x) ≤ (1 - δ0) * K :=
            le_trans' (mul_le_mul_of_nonneg_left' hx_abs hα_nn) (mul_le_mul_of_nonneg_right' hα2 hK_nn)
          have h3 := add_le_add' h2 h1; rw [add_zero'] at h3; exact h3
        exact absR_le_of_le_of_neg_le' hup hdn
    -- Now prove 3-step contraction on W k = max(|w (u (3*k))|, |w (u (3*k + 1))|)!
    have h3step : ∀ n, maxR (absR (w (u (n + 3)))) (absR (w (u (n + 4)))) ≤
        ρ * maxR (absR (w (u n))) (absR (w (u (n + 1)))) := by
      intro n
      let K := maxR (absR (w (u n))) (absR (w (u (n + 1))))
      have hK_nn : 0 ≤ K := le_trans' (absR_nonneg' _) (le_max_left' _ _)
      have h1mδ_le_ρ : 1 - δ0 ≤ ρ := by
        have h := mul_le_mul_of_nonneg_left' hδ0_le1 (le_of_lt' hδ0_pos); rw [mul_one'] at h
        exact add_le_add_left' (neg_le_neg' h) 1
      have hw2_le : absR (w (u (n + 2))) ≤ K := by
        rw [hrec n]
        exact le_trans' (hw_noninc _ _ (hu_pos _) (hu_pos _)) (by rw [maxR_comm']; exact le_refl' K)
      -- Helper: if |w (u m)| <= (1 - δ0)*K and |w (u (m-1))| <= K, then |w (u (m+1))| <= ρ*K!
      have hprop_next : ∀ m, absR (w (u (m + 1))) ≤ (1 - δ0) * K → absR (w (u m)) ≤ K →
          absR (w (u (m + 2))) ≤ ρ * K := by
        intro m hm1 hm0
        rcases hneg_conv m with ⟨α, hα1, hα2, hαeq⟩
        have hα_nn : 0 ≤ α := le_trans' (le_of_lt' hδ0_pos) hα1
        have h1mα_nn : 0 ≤ 1 - α := le_trans' (le_of_lt' hδ0_pos) (by
          have h1 := add_le_add_right' (neg_le_neg' hα2) 1
          have hL1 : -(1 - δ0) + 1 = δ0 := by rw [sub_def', neg_add', neg_neg', add_comm', ← add_assoc', add_right_neg', zero_add']
          have hR1 : -α + 1 = 1 - α := by rw [add_comm', sub_def']
          rw [hL1, hR1] at h1; exact h1)
        rw [hαeq, absR_neg']
        refine le_trans' (absR_add_le' _ _) ?_
        rw [absR_mul', absR_mul', absR_of_nonneg' hα_nn, absR_of_nonneg' h1mα_nn]
        have hsum : α * absR (w (u (m + 1))) + (1 - α) * absR (w (u m)) ≤ (α * (1 - δ0) + (1 - α)) * K := by
          rw [right_distrib', mul_assoc']
          exact add_le_add' (mul_le_mul_of_nonneg_left' hm1 hα_nn) (mul_le_mul_of_nonneg_left' hm0 h1mα_nn)
        have hcoeff : α * (1 - δ0) + (1 - α) ≤ ρ := by
          have hid : α * (1 - δ0) + (1 - α) = 1 - α * δ0 := by
            rw [mul_sub', mul_one']
            let p1 := sAdd (sSub pV0 pV1) (sSub pC1 pV0)
            have hchk : sSub p1 (sSub pC1 pV1) = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := α) (x1 := α * δ0) (x2 := 0) (x3 := 0) (x4 := 0) hchk
            simp only [p1, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
          rw [hid]
          exact add_le_add_left' (neg_le_neg' (mul_le_mul_of_nonneg_right' hα1 (le_of_lt' hδ0_pos))) 1
        exact le_trans' hsum (mul_le_mul_of_nonneg_right' hcoeff hK_nn)
      -- Also if |w (u m)| <= (1 - δ0)*K and |w (u (m+1))| <= ρ*K, then |w (u (m+2))| <= ρ*K!
      have hprop_both : ∀ m, absR (w (u m)) ≤ ρ * K → absR (w (u (m + 1))) ≤ ρ * K →
          absR (w (u (m + 2))) ≤ ρ * K := by
        intro m hm0 hm1
        rw [hrec m]
        exact le_trans' (hw_noninc _ _ (hu_pos _) (hu_pos _)) (max_le' hm1 hm0)
      -- Split on signs of w (u n) and w (u (n + 1))!
      cases F.le_total 0 (w (u n)) with
      | inl h0_nn =>
        cases F.le_total 0 (w (u (n + 1))) with
        | inl h1_nn =>
          -- Same sign (>= 0): w (u (n+2)) <= 0, so w (u (n+1)) and w (u (n+2)) have opposite signs!
          have h2_np : w (u (n + 2)) ≤ 0 := by
            rcases hneg_conv n with ⟨α, hα1, hα2, hαeq⟩
            have hα_nn : 0 ≤ α := le_trans' (le_of_lt' hδ0_pos) hα1
            have h1mα_nn : 0 ≤ 1 - α := le_trans' (le_of_lt' hδ0_pos) (by
              have h1 := add_le_add_right' (neg_le_neg' hα2) 1
              have hL1 : -(1 - δ0) + 1 = δ0 := by rw [sub_def', neg_add', neg_neg', add_comm', ← add_assoc', add_right_neg', zero_add']
              have hR1 : -α + 1 = 1 - α := by rw [add_comm', sub_def']
              rw [hL1, hR1] at h1; exact h1)
            rw [hαeq]
            have h := neg_le_neg' (add_nonneg' (mul_nonneg' hα_nn h1_nn) (mul_nonneg' h1mα_nn h0_nn))
            rw [neg_zero'] at h; exact h
          rcases hneg_conv (n + 1) with ⟨α1, hα1a, hα1b, hα1eq⟩
          have hw3_le : absR (w (u (n + 3))) ≤ (1 - δ0) * K := by
            rw [hα1eq]
            have h1 := hopp_sign (w (u (n + 2))) (w (u (n + 1))) α1 hα1a hα1b (Or.inr ⟨h2_np, h1_nn⟩)
            exact le_trans' h1 (mul_le_mul_of_nonneg_left' (max_le' hw2_le (le_max_right' _ _))
              (sub_nonneg_of_le' hδ0_le1))
          have hw4_le : absR (w (u (n + 4))) ≤ ρ * K := hprop_next (n + 2) hw3_le hw2_le
          exact max_le' (le_trans' hw3_le (mul_le_mul_of_nonneg_right' h1mδ_le_ρ hK_nn)) hw4_le
        | inr h1_np =>
          -- Opposite signs: |w (u (n+2))| <= (1 - δ0)*K => |w (u (n+3))| <= ρ*K and |w (u (n+4))| <= ρ*K!
          rcases hneg_conv n with ⟨α, hαa, hαb, hαeq⟩
          have hw2_str : absR (w (u (n + 2))) ≤ (1 - δ0) * K := by
            rw [hαeq]
            have h1 := hopp_sign (w (u (n + 1))) (w (u n)) α hαa hαb (Or.inr ⟨h1_np, h0_nn⟩)
            rw [maxR_comm'] at h1; exact h1
          have hw3_le : absR (w (u (n + 3))) ≤ ρ * K := hprop_next (n + 1) hw2_str (le_max_right' _ _)
          have hw4_le : absR (w (u (n + 4))) ≤ ρ * K :=
            hprop_both (n + 2) (le_trans' hw2_str (mul_le_mul_of_nonneg_right' h1mδ_le_ρ hK_nn)) hw3_le
          exact max_le' hw3_le hw4_le
      | inr h0_np =>
        cases F.le_total 0 (w (u (n + 1))) with
        | inl h1_nn =>
          rcases hneg_conv n with ⟨α, hαa, hαb, hαeq⟩
          have hw2_str : absR (w (u (n + 2))) ≤ (1 - δ0) * K := by
            rw [hαeq]
            have h1 := hopp_sign (w (u (n + 1))) (w (u n)) α hαa hαb (Or.inl ⟨h1_nn, h0_np⟩)
            rw [maxR_comm'] at h1; exact h1
          have hw3_le : absR (w (u (n + 3))) ≤ ρ * K := hprop_next (n + 1) hw2_str (le_max_right' _ _)
          have hw4_le : absR (w (u (n + 4))) ≤ ρ * K :=
            hprop_both (n + 2) (le_trans' hw2_str (mul_le_mul_of_nonneg_right' h1mδ_le_ρ hK_nn)) hw3_le
          exact max_le' hw3_le hw4_le
        | inr h1_np =>
          have h2_nn : 0 ≤ w (u (n + 2)) := by
            rcases hneg_conv n with ⟨α, hα1, hα2, hαeq⟩
            have hα_nn : 0 ≤ α := le_trans' (le_of_lt' hδ0_pos) hα1
            have h1mα_nn : 0 ≤ 1 - α := le_trans' (le_of_lt' hδ0_pos) (by
              have h1 := add_le_add_right' (neg_le_neg' hα2) 1
              have hL1 : -(1 - δ0) + 1 = δ0 := by rw [sub_def', neg_add', neg_neg', add_comm', ← add_assoc', add_right_neg', zero_add']
              have hR1 : -α + 1 = 1 - α := by rw [add_comm', sub_def']
              rw [hL1, hR1] at h1; exact h1)
            rw [hαeq]
            have h1 : α * w (u (n + 1)) ≤ 0 := by have h := mul_le_mul_of_nonneg_left' h1_np hα_nn; rw [mul_zero'] at h; exact h
            have h2 : (1 - α) * w (u n) ≤ 0 := by have h := mul_le_mul_of_nonneg_left' h0_np h1mα_nn; rw [mul_zero'] at h; exact h
            have h3 := neg_le_neg' (add_le_add' h1 h2); rw [add_zero', neg_zero'] at h3; exact h3
          rcases hneg_conv (n + 1) with ⟨α1, hα1a, hα1b, hα1eq⟩
          have hw3_le : absR (w (u (n + 3))) ≤ (1 - δ0) * K := by
            rw [hα1eq]
            have h1 := hopp_sign (w (u (n + 2))) (w (u (n + 1))) α1 hα1a hα1b (Or.inl ⟨h2_nn, h1_np⟩)
            exact le_trans' h1 (mul_le_mul_of_nonneg_left' (max_le' hw2_le (le_max_right' _ _))
              (sub_nonneg_of_le' hδ0_le1))
          have hw4_le : absR (w (u (n + 4))) ≤ ρ * K := hprop_next (n + 2) hw3_le hw2_le
          exact max_le' (le_trans' hw3_le (mul_le_mul_of_nonneg_right' h1mδ_le_ρ hK_nn)) hw4_le
    -- Apply geom_to_zero to W k = max(|w (u (3*k))|, |w (u (3*k + 1))|)!
    let W : Nat → R := fun k => maxR (absR (w (u (3 * k)))) (absR (w (u (3 * k + 1))))
    have hW_step : ∀ k, W (k + 1) ≤ ρ * W k := by
      intro k
      have heq1 : 3 * (k + 1) = 3 * k + 3 := by omega
      have heq2 : 3 * (k + 1) + 1 = 3 * k + 4 := by omega
      show maxR (absR (w (u (3 * (k + 1))))) (absR (w (u (3 * (k + 1) + 1)))) ≤ ρ * W k
      rw [heq2, heq1]; exact h3step (3 * k)
    intro ε hε
    have hM0_p1 : 0 < M0 + 1 := add_pos' (lt_of_lt_of_le' zero_lt_one' h1_leM0) zero_lt_one'
    rcases geom_to_zero (a := W) (fun k => le_trans' (absR_nonneg' _) (le_max_left' _ _)) hρ_nn hρ_lt1 hW_step
      (ε / (M0 + 1)) (div_pos' hε hM0_p1) with ⟨K, hK⟩
    refine ⟨3 * K, fun n hn => ?_⟩
    -- Notice |w (u n)| <= W (n / 3) (since w (u (3*q + 2)) <= max(|w(3*q)|, |w(3*q+1)|) = W q)!
    have hw_n_le : absR (w (u n)) ≤ W (n / 3) := by
      let q := n / 3
      have hdiv : n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := by omega
      rcases hdiv with h | h | h
      · have hq : u n = u (3 * q) := congrArg u h
        rw [hq]; exact le_max_left' _ _
      · have hq : u n = u (3 * q + 1) := congrArg u h
        rw [hq]; exact le_max_right' _ _
      · have hq : u n = u (3 * q + 2) := congrArg u h
        rw [hq, hrec (3 * q)]
        exact le_trans' (hw_noninc _ _ (hu_pos _) (hu_pos _)) (by rw [maxR_comm']; exact le_refl' (W q))
    have hw_lt : absR (w (u n)) < ε / (M0 + 1) := lt_of_le_of_lt' hw_n_le (hK (n / 3) (by omega))
    -- |u n - 1| = |w (u n)| * (u n + 1) <= |w (u n)| * (M0 + 1) < ε!
    have heq_abs : absR (u n - 1) = absR (w (u n)) * (u n + 1) := by
      have h1 : u n - 1 = w (u n) * (u n + 1) := (div_mul_cancel' (ne_of_gt' (add_pos' (hu_pos n) zero_lt_one'))).symm
      rw [h1, absR_mul', absR_of_pos' (add_pos' (hu_pos n) zero_lt_one')]
    rw [heq_abs]
    have h1 := mul_le_mul_of_nonneg_left' (add_le_add_right' (hu_in n).2 1) (absR_nonneg' (w (u n)))
    have h2 := mul_lt_mul_of_pos_right' hw_lt hM0_p1
    rw [div_mul_cancel' (ne_of_gt' hM0_p1)] at h2
    exact lt_of_le_of_lt' h1 h2

/-- Quadrant 3 (`b < e ∧ 1 < g`):
    Construct an invariant box `[m0, M0]` at `N0` in all three subcases (`b > 0`, `b = 0 ∧ a > 0`,
    `b = 0 ∧ a = 0`), then apply `four_corner_converges`. -/
theorem quadrant3_converges
    {a b g d e : R} {u : Nat → R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hd : 0 ≤ d) (he : 0 ≤ e)
    (heq : a + b + g = d + e + 1)
    (hdeg : 0 < d + e + g)
    (hlas_g : g < d + b + (1 + 1) ∨ (g = d + b + (1 + 1) ∧ 1 < e))
    (hb_lt_e : b < e) (hg_gt1 : 1 < g)
    (hu_pos : ∀ n, 0 < u n)
    (hrec : ∀ n, u (n + 2) = normF a b g d e (u (n + 1)) (u n)) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (u n - 1) < ε := by
  have he_pos : 0 < e := lt_of_le_of_lt' hb hb_lt_e
  have hg_pos : 0 < g := lt_trans' zero_lt_one' hg_gt1
  have hbgd : 0 < b + g + d := add_pos_of_pos_of_nonneg' (add_pos_of_nonneg_of_pos' hb hg_pos) hd
  have hb_le : b ≤ d + e + g := by
    have h1 : e ≤ d + e + g := by
      have h := add_le_add' (add_le_add_right' hd e) hg; rw [zero_add', add_zero'] at h; exact h
    exact le_trans' (le_of_lt' hb_lt_e) h1
  -- Helper: f(m, M) <= M, f(M, m) <= M, f(m, M) >= m, f(M, M) >= m for 0 < m <= 1 <= M
  -- whenever M >= g + (a + b) + (a + g)/e + 1 and m <= min(g/(d + e + 1), (b + g)/(d + e + 1))!
  have hS_pos : 0 < d + e + 1 := add_pos_of_nonneg_of_pos' (add_nonneg' hd he) zero_lt_one'
  have hM_std : ∀ m M : R, 0 < m → m ≤ 1 → 1 ≤ M →
      g + a + b ≤ M → (a + g) / e + 1 ≤ M →
      normF a b g d e m M ≤ M ∧ normF a b g d e M m ≤ M ∧
      normF a b g d e M M ≤ M := by
    intro m M hm hm1 h1M hMg hMe
    have hM_pos : 0 < M := lt_of_lt_of_le' zero_lt_one' h1M
    refine ⟨?_, ?_, ?_⟩
    · -- f(m, M) <= M <=> a + b*m + g*M <= M*(d + e*m + M)
      have hden : 0 < d + e * m + M := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hm))) hM_pos
      apply (div_le_iff_le_mul' hden).mpr
      have h1 : a + b * m + g * M ≤ (g + a + b) * M := by
        rw [right_distrib', right_distrib']
        have ha1 : a ≤ a * M := by have h := mul_le_mul_of_nonneg_left' h1M ha; rw [mul_one'] at h; exact h
        have hb1 : b * m ≤ b * M := mul_le_mul_of_nonneg_left' (le_trans' hm1 h1M) hb
        have hsum := add_le_add' (add_le_add' ha1 hb1) (le_refl' (g * M))
        have hR : a * M + b * M + g * M = g * M + a * M + b * M := by
          rw [add_comm' (a * M + b * M) (g * M), ← add_assoc']
        rw [hR] at hsum; exact hsum
      have h2 : (g + a + b) * M ≤ M * M := mul_le_mul_of_nonneg_right' hMg (le_of_lt' hM_pos)
      have h3 : M * M ≤ M * (d + e * m + M) := by
        have hnn : 0 ≤ d + e * m := add_nonneg' hd (mul_nonneg' he (le_of_lt' hm))
        have h := add_le_add_right' hnn M; rw [zero_add'] at h
        exact mul_le_mul_of_nonneg_left' h (le_of_lt' hM_pos)
      exact le_trans' (le_trans' h1 h2) h3
    · -- f(M, m) <= M <=> a + b*M + g*m <= M*(d + e*M + m)
      -- Wait: b < e => b*M < e*M, and for M >= (a + g)/e + 1: a + g*m <= a + g <= e*(M - 1) <= e*M*(M - 1)?
      -- Check: e*M^2 - b*M = (e*M - b)*M >= e*(M - 1)*M >= e*(M - 1) >= a + g >= a + g*m!
      have hden : 0 < d + e * M + m := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hM_pos))) hm
      apply (div_le_iff_le_mul' hden).mpr
      have hag : a + g * m ≤ e * (M - 1) := by
        have h1 : a + g * m ≤ a + g := add_le_add_left' (by have h := mul_le_mul_of_nonneg_left' hm1 hg; rw [mul_one'] at h; exact h) a
        have h2 : (a + g) / e ≤ M - 1 := by
          have h := add_le_add_right' hMe (-1)
          rw [add_assoc', add_right_neg', add_zero'] at h; exact h
        have h3 := mul_le_mul_of_nonneg_left' h2 (le_of_lt' he_pos)
        rw [mul_div_cancel' (ne_of_gt' he_pos)] at h3
        exact le_trans' h1 h3
      have h4 : e * (M - 1) ≤ e * (M - 1) * M := by
        have h := mul_le_mul_of_nonneg_left' h1M (mul_nonneg' he (sub_nonneg_of_le' h1M))
        rw [mul_one'] at h; exact h
      have h5 : b * M ≤ e * M := mul_le_mul_of_nonneg_right' (le_of_lt' hb_lt_e) (le_of_lt' hM_pos)
      have h6 : a + b * M + g * m ≤ e * (M * M) := by
        have hL : a + b * M + g * m = (a + g * m) + b * M := by
          rw [add_assoc', add_comm' (b * M) (g * m), ← add_assoc']
        rw [hL]
        have hsum := add_le_add' (le_trans' hag h4) h5
        have hR : e * (M - 1) * M + e * M = e * (M * M) := by
          rw [mul_sub', mul_one', sub_mul', mul_assoc' e M M, sub_def', add_assoc', add_left_neg', add_zero']
        rw [hR] at hsum; exact hsum
      have h7 : e * (M * M) ≤ M * (d + e * M + m) := by
        have h1 : e * M ≤ d + e * M + m := by
          have h := add_le_add' (add_le_add_right' hd (e * M)) (le_of_lt' hm)
          rw [zero_add', add_zero'] at h; exact h
        have h2 := mul_le_mul_of_nonneg_left' h1 (le_of_lt' hM_pos)
        have hL : M * (e * M) = e * (M * M) := by rw [← mul_assoc', mul_comm' M e, mul_assoc']
        rw [hL] at h2; exact h2
      exact le_trans' h6 h7
    · -- f(M, M) <= M (always true for M >= 1!)
      have hden : 0 < d + e * M + M := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hM_pos))) hM_pos
      apply (div_le_iff_le_mul' hden).mpr
      have hdiff : M * (d + e * M + M) - (a + b * M + g * M) = (M - 1) * (a + (e + 1) * M) := by
        have hbg : b + g = d + e + 1 - a := by
          have h := congrArg (· - a) heq
          have hL : (a + b + g) - a = b + g := by
            let p1 := sSub (sAdd (sAdd pV0 pV1) pV2) pV0
            have hchk : sSub p1 (sAdd pV1 pV2) = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
            simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
          rw [hL] at h; exact h
        have h1 : a + b * M + g * M = a + (b + g) * M := by rw [add_assoc', ← right_distrib']
        rw [h1, hbg]
        let p1 := sSub (sMul pV3 (sAdd (sAdd pV1 (sMul pV2 pV3)) pV3))
          (sAdd pV0 (sMul (sSub (sAdd (sAdd pV1 pV2) pC1) pV0) pV3))
        let p2 := sMul (sSub pV3 pC1) (sAdd pV0 (sMul (sAdd pV2 pC1) pV3))
        have hchk : sSub p1 p2 = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := d) (x2 := e) (x3 := M) (x4 := 0) hchk
        simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
        exact hev
      exact le_of_sub_nonneg' (by
        rw [hdiff]; exact mul_nonneg' (sub_nonneg_of_le' h1M)
          (add_nonneg' ha (mul_nonneg' (add_nonneg' he (le_of_lt' zero_lt_one')) (le_of_lt' hM_pos))))
  -- Helper: f(m, m) >= m, f(m, M) >= m, f(M, M) >= m whenever m <= g / (d + e + 1) and m <= 1 <= M!
  have hm_std : ∀ m M : R, 0 < m → m ≤ 1 → 1 ≤ M → m ≤ g / (d + e + 1) →
      m ≤ normF a b g d e m m ∧ m ≤ normF a b g d e m M ∧ m ≤ normF a b g d e M M := by
    intro m M hm hm1 h1M hmg
    have hM_pos : 0 < M := lt_of_lt_of_le' zero_lt_one' h1M
    refine ⟨?_, ?_, ?_⟩
    · -- f(m, m) >= m (always true for 0 < m <= 1!)
      have hden : 0 < d + e * m + m := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hm))) hm
      apply (le_div_iff_mul_le' hden).mpr
      have hdiff : (a + b * m + g * m) - m * (d + e * m + m) = (1 - m) * (a + (e + 1) * m) := by
        have hbg : b + g = d + e + 1 - a := by
          have h := congrArg (· - a) heq
          have hL : (a + b + g) - a = b + g := by
            let p1 := sSub (sAdd (sAdd pV0 pV1) pV2) pV0
            have hchk : sSub p1 (sAdd pV1 pV2) = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
            simp only [p1, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
          rw [hL] at h; exact h
        have h1 : a + b * m + g * m = a + (b + g) * m := by rw [add_assoc', ← right_distrib']
        rw [h1, hbg]
        let p1 := sSub (sAdd pV0 (sMul (sSub (sAdd (sAdd pV1 pV2) pC1) pV0) pV3))
          (sMul pV3 (sAdd (sAdd pV1 (sMul pV2 pV3)) pV3))
        let p2 := sMul (sSub pC1 pV3) (sAdd pV0 (sMul (sAdd pV2 pC1) pV3))
        have hchk : sSub p1 p2 = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := d) (x2 := e) (x3 := m) (x4 := 0) hchk
        simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
        exact hev
      exact le_of_sub_nonneg' (by
        rw [hdiff]; exact mul_nonneg' (sub_nonneg_of_le' hm1)
          (add_nonneg' ha (mul_nonneg' (add_nonneg' he (le_of_lt' zero_lt_one')) (le_of_lt' hm))))
    · -- f(m, M) >= m: m*(d + e*m + M) <= m*(d + e + 1)*M <= g*M <= a + b*m + g*M!
      have hden : 0 < d + e * m + M := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hm))) hM_pos
      apply (le_div_iff_mul_le' hden).mpr
      have h1 : d + e * m + M ≤ (d + e + 1) * M := by
        rw [right_distrib', right_distrib', one_mul']
        have hd1 : d ≤ d * M := by have h := mul_le_mul_of_nonneg_left' h1M hd; rw [mul_one'] at h; exact h
        have he1 : e * m ≤ e * M := mul_le_mul_of_nonneg_left' (le_trans' hm1 h1M) he
        exact add_le_add' (add_le_add' hd1 he1) (le_refl' M)
      have h2 : m * (d + e + 1) ≤ g := (le_div_iff_mul_le' hS_pos).mp hmg
      have h3 : m * (d + e * m + M) ≤ g * M :=
        le_trans' (mul_le_mul_of_nonneg_left' h1 (le_of_lt' hm))
          (by rw [← mul_assoc']; exact mul_le_mul_of_nonneg_right' h2 (le_of_lt' hM_pos))
      have h4 : g * M ≤ a + b * m + g * M := by
        have h := add_le_add_right' (add_nonneg' ha (mul_nonneg' hb (le_of_lt' hm))) (g * M)
        rw [zero_add'] at h; exact h
      exact le_trans' h3 h4
    · -- f(M, M) >= m: m*(d + e*M + M) <= m*(d + e + 1)*M <= g*M <= a + b*M + g*M!
      have hden : 0 < d + e * M + M := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hM_pos))) hM_pos
      apply (le_div_iff_mul_le' hden).mpr
      have h1 : d + e * M + M ≤ (d + e + 1) * M := by
        rw [right_distrib', right_distrib', one_mul']
        have hd1 : d ≤ d * M := by have h := mul_le_mul_of_nonneg_left' h1M hd; rw [mul_one'] at h; exact h
        exact add_le_add' (add_le_add_right' hd1 (e * M)) (le_refl' M)
      have h2 : m * (d + e + 1) ≤ g := (le_div_iff_mul_le' hS_pos).mp hmg
      have h3 : m * (d + e * M + M) ≤ g * M :=
        le_trans' (mul_le_mul_of_nonneg_left' h1 (le_of_lt' hm))
          (by rw [← mul_assoc']; exact mul_le_mul_of_nonneg_right' h2 (le_of_lt' hM_pos))
      have h4 : g * M ≤ a + b * M + g * M := by
        have h := add_le_add_right' (add_nonneg' ha (mul_nonneg' hb (le_of_lt' hM_pos))) (g * M)
        rw [zero_add'] at h; exact h
      exact le_trans' h3 h4
  -- Now split into 3 subcases: Case 3a (b > 0), Case 3b (b = 0 ∧ a > 0), Case 3c (b = 0 ∧ a = 0)!
  cases lt_or_ge' (0 : R) b with
  | inl hb_pos =>
    -- Case 3a: b > 0! Immediate invariant box at N0 = 0!
    let m0 := minR (minR (u 0) (u 1)) (minR 1 (minR (g / (d + e + 1)) (b / (d + e + 1))))
    have hm0_pos : 0 < m0 := lt_min' (lt_min' (hu_pos 0) (hu_pos 1))
      (lt_min' zero_lt_one' (lt_min' (div_pos' hg_pos hS_pos) (div_pos' hb_pos hS_pos)))
    have hm0_le1 : m0 ≤ 1 := le_trans' (min_le_right' _ _) (min_le_left' _ _)
    have hm0_leg : m0 ≤ g / (d + e + 1) := le_trans' (min_le_right' _ _) (le_trans' (min_le_right' _ _) (min_le_left' _ _))
    have hm0_leb : m0 ≤ b / (d + e + 1) := le_trans' (min_le_right' _ _) (le_trans' (min_le_right' _ _) (min_le_right' _ _))
    let M0 := maxR (maxR (u 0) (u 1)) (maxR (maxR 1 (g + a + b)) (maxR ((a + g) / e + 1) (normF a b g d e m0 m0)))
    have h1_leM0 : 1 ≤ M0 := le_trans' (le_max_left' 1 (g + a + b)) (le_trans' (le_max_left' _ _) (le_max_right' _ _))
    have hM0_pos : 0 < M0 := lt_of_lt_of_le' zero_lt_one' h1_leM0
    have hM_up := hM_std m0 M0 hm0_pos hm0_le1 h1_leM0
      (le_trans' (le_max_right' 1 (g + a + b)) (le_trans' (le_max_left' _ _) (le_max_right' _ _)))
      (le_trans' (le_max_left' _ _) (le_trans' (le_max_right' _ _) (le_max_right' _ _)))
    have hm_dn := hm_std m0 M0 hm0_pos hm0_le1 h1_leM0 hm0_leg
    have hfmm_le : normF a b g d e m0 m0 ≤ M0 :=
      le_trans' (le_max_right' _ _) (le_trans' (le_max_right' _ _) (le_max_right' _ _))
    have hfMm_ge : m0 ≤ normF a b g d e M0 m0 := by
      have hden : 0 < d + e * M0 + m0 := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hM0_pos))) hm0_pos
      apply (le_div_iff_mul_le' hden).mpr
      have h1 : d + e * M0 + m0 ≤ (d + e + 1) * M0 := by
        rw [right_distrib', right_distrib', one_mul']
        have hd1 : d ≤ d * M0 := by have h := mul_le_mul_of_nonneg_left' h1_leM0 hd; rw [mul_one'] at h; exact h
        exact add_le_add' (add_le_add_right' hd1 (e * M0)) (le_trans' hm0_le1 h1_leM0)
      have h2 : m0 * (d + e + 1) ≤ b := (le_div_iff_mul_le' hS_pos).mp hm0_leb
      have h3 : m0 * (d + e * M0 + m0) ≤ b * M0 :=
        le_trans' (mul_le_mul_of_nonneg_left' h1 (le_of_lt' hm0_pos))
          (by rw [← mul_assoc']; exact mul_le_mul_of_nonneg_right' h2 (le_of_lt' hM0_pos))
      have h4 : b * M0 ≤ a + b * M0 + g * m0 := by
        have h := add_le_add' (add_le_add_right' ha (b * M0)) (mul_nonneg' hg (le_of_lt' hm0_pos))
        rw [zero_add', add_zero'] at h; exact h
      exact le_trans' h3 h4
    exact four_corner_converges (N0 := 0) ha hb hg hd he heq hdeg hbgd hlas_g hb_le (Or.inl he_pos)
      hm0_pos hm0_le1 h1_leM0
      (le_min' (le_min' hm_dn.1 hm_dn.2.1) (le_min' hfMm_ge hm_dn.2.2))
      (max_le' (max_le' hfmm_le hM_up.1) (max_le' hM_up.2.1 hM_up.2.2))
      ⟨le_trans' (min_le_left' _ _) (min_le_left' _ _), le_trans' (le_max_left' _ _) (le_max_left' _ _)⟩
      ⟨le_trans' (min_le_left' _ _) (min_le_right' _ _), le_trans' (le_max_right' _ _) (le_max_left' _ _)⟩
      hrec
  | inr hb0_le =>
    have hb0 : b = 0 := le_antisymm' hb0_le hb
    cases lt_or_ge' (0 : R) a with
    | inl ha_pos =>
      -- Case 3b: b = 0 ∧ a > 0! Pick M0 large and m0 = a / ((e + 1/2) * M0)!
      have h2pos : (0 : R) < 1 + 1 := add_pos' zero_lt_one' zero_lt_one'
      let eh := e + 1 / (1 + 1)
      have heh_pos : 0 < eh := add_pos' he_pos (div_pos' zero_lt_one' h2pos)
      let M_req := maxR (maxR (u 0) (u 1))
        (maxR (maxR 1 (maxR (g + a + b) ((a + g) / e + 1)))
          (maxR (maxR ((1 + 1) * (d + 1)) ((1 + 1) * g))
            (maxR (a / eh / minR (minR (u 0) (u 1)) (minR 1 (g / (d + e + 1)))) 1)))
      let M0 := M_req
      have h1_leM0 : 1 ≤ M0 := le_trans' (le_max_left' 1 _) (le_trans' (le_max_left' _ _) (le_max_right' _ _))
      have hM0_pos : 0 < M0 := lt_of_lt_of_le' zero_lt_one' h1_leM0
      let m0 := a / (eh * M0)
      have hm0_pos : 0 < m0 := div_pos' ha_pos (mul_pos' heh_pos hM0_pos)
      -- m0 <= min(u 0, u 1, 1, g/(d+e+1))!
      let m_cap := minR (minR (u 0) (u 1)) (minR 1 (g / (d + e + 1)))
      have hm_cap_pos : 0 < m_cap := lt_min' (lt_min' (hu_pos 0) (hu_pos 1)) (lt_min' zero_lt_one' (div_pos' hg_pos hS_pos))
      have hm0_le_cap : m0 ≤ m_cap := by
        have hM_ge : a / eh / m_cap ≤ M0 :=
          le_trans' (le_max_left' _ 1) (le_trans' (le_max_right' _ _) (le_trans' (le_max_right' _ _) (le_max_right' _ _)))
        have h1 : a / eh ≤ m_cap * M0 := by
          have h := (div_le_iff_le_mul' hm_cap_pos).mp hM_ge
          rw [mul_comm' M0 m_cap] at h; exact h
        have h2 : a ≤ m_cap * (eh * M0) := by
          have h := (div_le_iff_le_mul' heh_pos).mp h1
          rw [mul_assoc', mul_comm' M0 eh] at h; exact h
        exact (div_le_iff_le_mul' (mul_pos' heh_pos hM0_pos)).mpr h2
      have hm0_le1 : m0 ≤ 1 := le_trans' hm0_le_cap (le_trans' (min_le_right' _ _) (min_le_left' _ _))
      have hm0_leg : m0 ≤ g / (d + e + 1) := le_trans' hm0_le_cap (le_trans' (min_le_right' _ _) (min_le_right' _ _))
      have hM_up := hM_std m0 M0 hm0_pos hm0_le1 h1_leM0
        (le_trans' (le_max_left' (g + a + b) _) (le_trans' (le_max_right' 1 _) (le_trans' (le_max_left' _ _) (le_max_right' _ _))))
        (le_trans' (le_max_right' (g + a + b) _) (le_trans' (le_max_right' 1 _) (le_trans' (le_max_left' _ _) (le_max_right' _ _))))
      have hm_dn := hm_std m0 M0 hm0_pos hm0_le1 h1_leM0 hm0_leg
      -- Check f(m0, m0) <= M0!
      -- f(m0, m0) = (a + g*m0)/(d + (e+1)*m0) <= (a + g*m0)/((e+1)*m0) = (eh/(e+1))*M0 + g/(e+1) <= M0
      -- since M0 >= 2*g and (1 - eh/(e+1)) = (1/2)/(e+1) so (1/2)/(e+1) * M0 >= g/(e+1)!
      have hfmm_le : normF a b g d e m0 m0 ≤ M0 := by
        unfold normF; rw [hb0, zero_mul', add_zero']
        have hden : 0 < d + e * m0 + m0 := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hm0_pos))) hm0_pos
        apply (div_le_iff_le_mul' hden).mpr
        have h2g : (1 + 1) * g ≤ M0 :=
          le_trans' (le_max_right' _ _) (le_trans' (le_max_left' _ _) (le_trans' (le_max_right' _ _) (le_max_right' _ _)))
        have hg_le : g ≤ (1 / (1 + 1)) * M0 := by
          have h := div_le_div_of_nonneg_right' h2g h2pos
          rw [mul_comm' (1 + 1) g, mul_div_cancel_right' (ne_of_gt' h2pos)] at h
          rw [div_mul_eq_mul_div', one_mul']; exact h
        have ha_eq_m : a = eh * M0 * m0 := (mul_div_cancel' (ne_of_gt' (mul_pos' heh_pos hM0_pos))).symm
        have h1 : a + g * m0 ≤ M0 * ((e + 1) * m0) := by
          rw [ha_eq_m]
          have hgm : g * m0 ≤ (1 / (1 + 1)) * M0 * m0 := mul_le_mul_of_nonneg_right' hg_le (le_of_lt' hm0_pos)
          have hsum := add_le_add_left' hgm (eh * M0 * m0)
          have hR : eh * M0 * m0 + (1 / (1 + 1)) * M0 * m0 = M0 * ((e + 1) * m0) := by
            show (e + 1 / (1 + 1)) * M0 * m0 + (1 / (1 + 1)) * M0 * m0 = M0 * ((e + 1) * m0)
            have hhalf : (1 : R) / (1 + 1) + (1 : R) / (1 + 1) = 1 := by
              rw [← add_div', div_self' (ne_of_gt' h2pos)]
            rw [← right_distrib', ← right_distrib', add_assoc', hhalf, mul_comm' (e + 1) M0, mul_assoc']
          rw [hR] at hsum; exact hsum
        have h2 : M0 * ((e + 1) * m0) ≤ M0 * (d + e * m0 + m0) := by
          have h := add_le_add_right' hd (e * m0 + m0)
          rw [zero_add', ← add_assoc'] at h
          rw [right_distrib' e 1 m0, one_mul']
          exact mul_le_mul_of_nonneg_left' h (le_of_lt' hM0_pos)
        exact le_trans' h1 h2
      -- Check f(M0, m0) >= m0!
      -- d + e*M0 + m0 <= d + 1 + e*M0 <= (1/2)*M0 + e*M0 = eh*M0 => m0*(d + e*M0 + m0) <= m0*eh*M0 = a <= a + g*m0!
      have hfMm_ge : m0 ≤ normF a b g d e M0 m0 := by
        unfold normF; rw [hb0, zero_mul', add_zero']
        have hden : 0 < d + e * M0 + m0 := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hM0_pos))) hm0_pos
        apply (le_div_iff_mul_le' hden).mpr
        have h2d1 : (1 + 1) * (d + 1) ≤ M0 :=
          le_trans' (le_max_left' _ _) (le_trans' (le_max_left' _ _) (le_trans' (le_max_right' _ _) (le_max_right' _ _)))
        have hd1_le : d + 1 ≤ (1 / (1 + 1)) * M0 := by
          have h := div_le_div_of_nonneg_right' h2d1 h2pos
          rw [mul_comm' (1 + 1) (d + 1), mul_div_cancel_right' (ne_of_gt' h2pos)] at h
          rw [div_mul_eq_mul_div', one_mul']; exact h
        have hden_le : d + e * M0 + m0 ≤ eh * M0 := by
          have h1 : d + e * M0 + m0 ≤ (d + 1) + e * M0 := by
            have h := add_le_add_left' hm0_le1 (d + e * M0)
            have hR : d + e * M0 + 1 = (d + 1) + e * M0 := by
              rw [add_assoc', add_comm' (e * M0) 1, ← add_assoc']
            rw [hR] at h; exact h
          have h2 : (d + 1) + e * M0 ≤ eh * M0 := by
            have h := add_le_add_right' hd1_le (e * M0)
            have hR : (1 / (1 + 1)) * M0 + e * M0 = eh * M0 := by
              rw [add_comm', ← right_distrib']
            rw [hR] at h; exact h
          exact le_trans' h1 h2
        have hmul := mul_le_mul_of_nonneg_left' hden_le (le_of_lt' hm0_pos)
        have hR : m0 * (eh * M0) = a := div_mul_cancel' (ne_of_gt' (mul_pos' heh_pos hM0_pos))
        rw [hR] at hmul
        have h3 := add_le_add_left' (mul_nonneg' hg (le_of_lt' hm0_pos)) a; rw [add_zero'] at h3
        exact le_trans' hmul h3
      exact four_corner_converges (N0 := 0) ha hb hg hd he heq hdeg hbgd hlas_g hb_le (Or.inl he_pos)
        hm0_pos hm0_le1 h1_leM0
        (le_min' (le_min' hm_dn.1 hm_dn.2.1) (le_min' hfMm_ge hm_dn.2.2))
        (max_le' (max_le' hfmm_le hM_up.1) (max_le' hM_up.2.1 hM_up.2.2))
        ⟨le_trans' hm0_le_cap (le_trans' (min_le_left' _ _) (min_le_left' _ _)),
         le_trans' (le_max_left' _ _) (le_max_left' _ _)⟩
        ⟨le_trans' hm0_le_cap (le_trans' (min_le_left' _ _) (min_le_right' _ _)),
         le_trans' (le_max_right' _ _) (le_max_left' _ _)⟩
        hrec
    | inr ha0_le =>
      -- Case 3c: b = 0 ∧ a = 0! Then g = d + e + 1, and LAS forces e < 1!
      have ha0 : a = 0 := le_antisymm' ha0_le ha
      have hg_eq : g = d + e + 1 := by rw [ha0, hb0, zero_add', zero_add'] at heq; exact heq
      have he_lt1 : e < 1 := by
        cases hlas_g with
        | inl hlt =>
          rw [hg_eq, hb0, add_zero'] at hlt
          have h1 := add_lt_add_left' hlt (-d + -1)
          have hL : -d + -1 + (d + e + 1) = e := by
            let p1 := sAdd (sAdd (sNeg pV0) (sNeg pC1)) (sAdd (sAdd pV0 pV1) pC1)
            have hchk : sSub p1 pV1 = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := 0) (x3 := 0) (x4 := 0) hchk
            simp only [p1, eval_sAdd, eval_sNeg, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
          have hR : -d + -1 + (d + (1 + 1)) = 1 := by
            let p1 := sAdd (sAdd (sNeg pV0) (sNeg pC1)) (sAdd pV0 pC2)
            have hchk : sSub p1 pC1 = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := 0) (x2 := 0) (x3 := 0) (x4 := 0) hchk
            simp only [p1, eval_sAdd, eval_sNeg, eval_pC1, eval_pC2, eval_pV0] at hev; exact hev
          rw [hL, hR] at h1; exact h1
        | inr h =>
          -- g = d + 2 and 1 < e contradicts g = d + e + 1!
          have he1 : e = 1 := by
            have h1 := h.1; rw [hg_eq, hb0, add_zero'] at h1
            have h2 := congrArg (fun x => -d + -1 + x) h1
            have hL : -d + -1 + (d + e + 1) = e := by
              let p1 := sAdd (sAdd (sNeg pV0) (sNeg pC1)) (sAdd (sAdd pV0 pV1) pC1)
              have hchk : sSub p1 pV1 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := 0) (x3 := 0) (x4 := 0) hchk
              simp only [p1, eval_sAdd, eval_sNeg, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
            have hR : -d + -1 + (d + (1 + 1)) = 1 := by
              let p1 := sAdd (sAdd (sNeg pV0) (sNeg pC1)) (sAdd pV0 pC2)
              have hchk : sSub p1 pC1 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := 0) (x2 := 0) (x3 := 0) (x4 := 0) hchk
              simp only [p1, eval_sAdd, eval_sNeg, eval_pC1, eval_pC2, eval_pV0] at hev; exact hev
            rw [hL, hR] at h2; exact h2
          rw [he1] at h; exact absurd h.2 (lt_irrefl' 1)
      -- Iterate upper bound M_seq 0 = g, M_seq (k + 1) = g * M_seq k / (d + M_seq k) -> e + 1!
      let M_seq : Nat → R := fun k => Nat.rec g (fun _ acc => g * acc / (d + acc)) k
      have hM_seq_ge : ∀ k, e + 1 ≤ M_seq k := by
        intro k; induction k with
        | zero =>
          show e + 1 ≤ g; rw [hg_eq]
          have h := add_le_add_right' hd (e + 1); rw [zero_add', ← add_assoc'] at h; exact h
        | succ k ih =>
          show e + 1 ≤ g * M_seq k / (d + M_seq k)
          have hMk_pos : 0 < M_seq k := lt_of_lt_of_le' (add_pos' he_pos zero_lt_one') ih
          have hden : 0 < d + M_seq k := add_pos_of_nonneg_of_pos' hd hMk_pos
          apply (le_div_iff_mul_le' hden).mpr
          have hdiff : g * M_seq k - (e + 1) * (d + M_seq k) = d * (M_seq k - (e + 1)) := by
            rw [hg_eq]
            let p1 := sSub (sMul (sAdd (sAdd pV0 pV1) pC1) pV2) (sMul (sAdd pV1 pC1) (sAdd pV0 pV2))
            let p2 := sMul pV0 (sSub pV2 (sAdd pV1 pC1))
            have hchk : sSub p1 p2 = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := M_seq k) (x3 := 0) (x4 := 0) hchk
            simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
          exact le_of_sub_nonneg' (by rw [hdiff]; exact mul_nonneg' hd (sub_nonneg_of_le' ih))
      have hM_seq_dec : ∀ k, M_seq (k + 1) ≤ M_seq k := by
        intro k
        show g * M_seq k / (d + M_seq k) ≤ M_seq k
        have hMk_pos : 0 < M_seq k := lt_of_lt_of_le' (add_pos' he_pos zero_lt_one') (hM_seq_ge k)
        have hden : 0 < d + M_seq k := add_pos_of_nonneg_of_pos' hd hMk_pos
        apply (div_le_iff_le_mul' hden).mpr
        have hdiff : M_seq k * (d + M_seq k) - g * M_seq k = M_seq k * (M_seq k - (e + 1)) := by
          rw [hg_eq]
          let p1 := sSub (sMul pV2 (sAdd pV0 pV2)) (sMul (sAdd (sAdd pV0 pV1) pC1) pV2)
          let p2 := sMul pV2 (sSub pV2 (sAdd pV1 pC1))
          have hchk : sSub p1 p2 = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := M_seq k) (x3 := 0) (x4 := 0) hchk
          simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
        exact le_of_sub_nonneg' (by rw [hdiff]; exact mul_nonneg' (le_of_lt' hMk_pos) (sub_nonneg_of_le' (hM_seq_ge k)))
      -- M_seq k converges to L = e + 1!
      rcases monotone_dec_converges hM_seq_dec hM_seq_ge with ⟨L, hL_lb, hL_ge, hL_conv⟩
      have hL_eq : L = e + 1 := by
        cases lt_or_ge' (e + 1) L with
        | inr hle => exact le_antisymm' hle hL_ge
        | inl hlt =>
          -- L > e + 1 => M_seq (k + 1) = g * M_seq k / (d + M_seq k) < L for M_seq k close to L!
          have hL_pos : 0 < L := lt_trans' (add_pos' he_pos zero_lt_one') hlt
          have hdenL : 0 < d + L := add_pos_of_nonneg_of_pos' hd hL_pos
          -- Since L > e + 1, d + L > d + e + 1 = g, so g * L / (d + L) < L!
          have hg_lt_dL : g < d + L := by
            rw [hg_eq, add_assoc']; exact add_lt_add_left' hlt d
          let δ := L * (d + L - g) / g
          have hδ_pos : 0 < δ := div_pos' (mul_pos' hL_pos (sub_pos_of_lt' hg_lt_dL)) hg_pos
          rcases hL_conv δ hδ_pos with ⟨K, hK⟩
          have hMK_lt : M_seq K < L + δ := hK K (Nat.le_refl K)
          have hMK1_ge : L ≤ M_seq (K + 1) := hL_lb (K + 1)
          have hMK_ge : L ≤ M_seq K := hL_lb K
          have hMK_pos : 0 < M_seq K := lt_of_lt_of_le' hL_pos hMK_ge
          have hdenK : 0 < d + M_seq K := add_pos_of_nonneg_of_pos' hd hMK_pos
          have h1 : L * (d + L) ≤ g * M_seq K := by
            have h1a := (le_div_iff_mul_le' hdenK).mp hMK1_ge
            exact le_trans' (mul_le_mul_of_nonneg_left' (add_le_add_left' hMK_ge d) (le_of_lt' hL_pos)) h1a
          have h2 : g * M_seq K < g * (L + δ) := mul_lt_mul_of_pos_left' hMK_lt hg_pos
          have h3 : g * (L + δ) = L * (d + L) := by
            rw [left_distrib', mul_div_cancel' (ne_of_gt' hg_pos), mul_sub',
                add_comm' (g * L), sub_def', add_assoc', mul_comm' L g, add_left_neg', add_zero']
          rw [h3] at h2
          exact absurd h1 (not_le_of_lt' h2)
      -- Orbit upper bound: ∀ k n, 2 + 2 * k ≤ n → u n ≤ M_seq k!
      have hu_le_M : ∀ k n, 2 + 2 * k ≤ n → u n ≤ M_seq k := by
        intro k; induction k with
        | zero =>
          intro n hn
          have hidx : n = (n - 2) + 2 := by omega
          rw [hidx, hrec (n - 2)]
          show normF a b g d e (u (n - 2 + 1)) (u (n - 2)) ≤ g
          unfold normF; rw [ha0, hb0, zero_add', zero_mul', zero_add']
          have hden : 0 < d + e * u (n - 2 + 1) + u (n - 2) :=
            add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' (hu_pos _)))) (hu_pos _)
          apply (div_le_iff_le_mul' hden).mpr
          have h1 : u (n - 2) ≤ d + e * u (n - 2 + 1) + u (n - 2) := by
            have h := add_le_add_right' (add_nonneg' hd (mul_nonneg' he (le_of_lt' (hu_pos (n - 2 + 1))))) (u (n - 2))
            rw [zero_add'] at h; exact h
          exact mul_le_mul_of_nonneg_left' h1 (le_of_lt' hg_pos)
        | succ k ih =>
          intro n hn
          have hidx : n = (n - 2) + 2 := by omega
          rw [hidx, hrec (n - 2)]
          show normF a b g d e (u (n - 2 + 1)) (u (n - 2)) ≤ g * M_seq k / (d + M_seq k)
          unfold normF; rw [ha0, hb0, zero_add', zero_mul', zero_add']
          have h1 : u (n - 2) ≤ M_seq k := ih (n - 2) (by omega)
          have hden1 : 0 < d + e * u (n - 2 + 1) + u (n - 2) :=
            add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' (hu_pos (n - 2 + 1))))) (hu_pos (n - 2))
          have hden2 : 0 < d + u (n - 2) := add_pos_of_nonneg_of_pos' hd (hu_pos (n - 2))
          have hden3 : 0 < d + M_seq k := add_pos_of_nonneg_of_pos' hd (lt_of_lt_of_le' (add_pos' he_pos zero_lt_one') (hM_seq_ge k))
          have hstep1 : g * u (n - 2) / (d + e * u (n - 2 + 1) + u (n - 2)) ≤ g * u (n - 2) / (d + u (n - 2)) := by
            have hd_ge : d + u (n - 2) ≤ d + e * u (n - 2 + 1) + u (n - 2) := by
              have h := add_le_add_right' (add_le_add_left' (mul_nonneg' he (le_of_lt' (hu_pos (n - 2 + 1)))) d) (u (n - 2))
              rw [add_zero'] at h; exact h
            exact div_le_div_of_nonneg_left' (mul_nonneg' (le_of_lt' hg_pos) (le_of_lt' (hu_pos (n - 2)))) hden2 hd_ge
          have hstep2 : g * u (n - 2) / (d + u (n - 2)) ≤ g * M_seq k / (d + M_seq k) := by
            apply (div_le_iff_le_mul' hden2).mpr
            rw [div_mul_eq_mul_div']
            apply (le_div_iff_mul_le' hden3).mpr
            have hdiff : g * M_seq k * (d + u (n - 2)) - g * u (n - 2) * (d + M_seq k) =
                g * d * (M_seq k - u (n - 2)) := by
              let p1 := sSub (sMul (sMul pV0 pV3) (sAdd pV1 pV2)) (sMul (sMul pV0 pV2) (sAdd pV1 pV3))
              let p2 := sMul (sMul pV0 pV1) (sSub pV3 pV2)
              have hchk : sSub p1 p2 = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := g) (x1 := d) (x2 := u (n - 2)) (x3 := M_seq k) (x4 := 0) hchk
              simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
            exact le_of_sub_nonneg' (by rw [hdiff]; exact mul_nonneg' (mul_nonneg' (le_of_lt' hg_pos) hd) (sub_nonneg_of_le' h1))
          exact le_trans' hstep1 hstep2
      -- Since e < 1, d + e * (e + 1) < g! Pick k0 with d + e * M_seq k0 < g!
      have hgap_e : 0 < g - (d + e * (e + 1)) := by
        have hdiff : g - (d + e * (e + 1)) = (1 - e) * (1 + e) := by
          rw [hg_eq]
          let p1 := sSub (sAdd (sAdd pV0 pV1) pC1) (sAdd pV0 (sMul pV1 (sAdd pV1 pC1)))
          let p2 := sMul (sSub pC1 pV1) (sAdd pC1 pV1)
          have hchk : sSub p1 p2 = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := 0) (x3 := 0) (x4 := 0) hchk
          simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
        rw [hdiff]; exact mul_pos' (sub_pos_of_lt' he_lt1) (add_pos' zero_lt_one' he_pos)
      let ε_e := (g - (d + e * (e + 1))) / e
      have hε_e_pos : 0 < ε_e := div_pos' hgap_e he_pos
      rcases hL_conv ε_e hε_e_pos with ⟨k0, hk0⟩
      let M0 := M_seq k0
      have h1_leM0 : 1 ≤ M0 := le_trans' (by have h := add_le_add_right' he (1 : R); rw [zero_add'] at h; exact h) (hM_seq_ge k0)
      have hM0_pos : 0 < M0 := lt_of_lt_of_le' zero_lt_one' h1_leM0
      have hdeM0_lt_g : d + e * M0 < g := by
        have h1 : M0 < e + 1 + ε_e := by rw [← hL_eq]; exact hk0 k0 (Nat.le_refl k0)
        have h2 := mul_lt_mul_of_pos_left' h1 he_pos
        rw [left_distrib', mul_div_cancel' (ne_of_gt' he_pos)] at h2
        have h3 := add_lt_add_left' h2 d
        have hR : d + (e * (e + 1) + (g - (d + e * (e + 1)))) = g := by
          rw [← add_assoc', sub_def', add_comm' (d + e * (e + 1)) (g + -(d + e * (e + 1))),
              add_assoc', add_left_neg', add_zero']
        rw [hR] at h3; exact h3
      let N0 := 2 + 2 * k0
      let m0 := minR (minR (u N0) (u (N0 + 1))) (minR 1 (minR (g / (d + e + 1)) (g - (d + e * M0))))
      have hm0_pos : 0 < m0 := lt_min' (lt_min' (hu_pos N0) (hu_pos (N0 + 1)))
        (lt_min' zero_lt_one' (lt_min' (div_pos' hg_pos hS_pos) (sub_pos_of_lt' hdeM0_lt_g)))
      have hm0_le1 : m0 ≤ 1 := le_trans' (min_le_right' _ _) (min_le_left' _ _)
      have hm0_leg : m0 ≤ g / (d + e + 1) := le_trans' (min_le_right' _ _) (le_trans' (min_le_right' _ _) (min_le_left' _ _))
      have hm0_leg2 : m0 ≤ g - (d + e * M0) := le_trans' (min_le_right' _ _) (le_trans' (min_le_right' _ _) (min_le_right' _ _))
      have hm_dn := hm_std m0 M0 hm0_pos hm0_le1 h1_leM0 hm0_leg
      -- Check all 4 upper bounds <= M0:
      -- f(x, y) = g*y / (d + e*x + y) <= g*M0 / (d + M0) = M_seq (k0 + 1) <= M0!
      have hf_le_M0 : ∀ x y : R, 0 < x → 0 < y → y ≤ M0 → normF a b g d e x y ≤ M0 := by
        intro x y hx hy hyM
        unfold normF; rw [ha0, hb0, zero_add', zero_mul', zero_add']
        have hden1 : 0 < d + e * x + y := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hx))) hy
        have hden2 : 0 < d + y := add_pos_of_nonneg_of_pos' hd hy
        have hden3 : 0 < d + M0 := add_pos_of_nonneg_of_pos' hd hM0_pos
        have hstep1 : g * y / (d + e * x + y) ≤ g * y / (d + y) := by
          have hd_ge : d + y ≤ d + e * x + y := by
            have h := add_le_add_right' (add_le_add_left' (mul_nonneg' he (le_of_lt' hx)) d) y
            rw [add_zero'] at h; exact h
          exact div_le_div_of_nonneg_left' (mul_nonneg' (le_of_lt' hg_pos) (le_of_lt' hy)) hden2 hd_ge
        have hstep2 : g * y / (d + y) ≤ g * M0 / (d + M0) := by
          apply (div_le_iff_le_mul' hden2).mpr
          rw [div_mul_eq_mul_div']
          apply (le_div_iff_mul_le' hden3).mpr
          have hdiff : g * M0 * (d + y) - g * y * (d + M0) = g * d * (M0 - y) := by
            let p1 := sSub (sMul (sMul pV0 pV3) (sAdd pV1 pV2)) (sMul (sMul pV0 pV2) (sAdd pV1 pV3))
            let p2 := sMul (sMul pV0 pV1) (sSub pV3 pV2)
            have hchk : sSub p1 p2 = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := g) (x1 := d) (x2 := y) (x3 := M0) (x4 := 0) hchk
            simp only [p1, p2, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
          exact le_of_sub_nonneg' (by rw [hdiff]; exact mul_nonneg' (mul_nonneg' (le_of_lt' hg_pos) hd) (sub_nonneg_of_le' hyM))
        exact le_trans' (le_trans' hstep1 hstep2) (hM_seq_dec k0)
      -- Check f(M0, m0) >= m0: d + e*M0 + m0 <= g => m0*(d + e*M0 + m0) <= g*m0!
      have hfMm_ge : m0 ≤ normF a b g d e M0 m0 := by
        unfold normF; rw [ha0, hb0, zero_add', zero_mul', zero_add']
        have hden : 0 < d + e * M0 + m0 := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hM0_pos))) hm0_pos
        apply (le_div_iff_mul_le' hden).mpr
        have hden_le : d + e * M0 + m0 ≤ g := by
          have h := add_le_add_left' hm0_leg2 (d + e * M0)
          have hR : d + e * M0 + (g - (d + e * M0)) = g := by
            rw [sub_def', add_comm' (d + e * M0) (g + -(d + e * M0)), add_assoc', add_left_neg', add_zero']
          rw [hR] at h; exact h
        have hmul := mul_le_mul_of_nonneg_left' hden_le (le_of_lt' hm0_pos)
        rw [mul_comm' m0 g] at hmul; exact hmul
      exact four_corner_converges (N0 := N0) ha hb hg hd he heq hdeg hbgd hlas_g hb_le (Or.inl he_pos)
        hm0_pos hm0_le1 h1_leM0
        (le_min' (le_min' hm_dn.1 hm_dn.2.1) (le_min' hfMm_ge hm_dn.2.2))
        (max_le' (max_le' (hf_le_M0 m0 m0 hm0_pos hm0_pos (le_trans' hm0_le1 h1_leM0))
                          (hf_le_M0 m0 M0 hm0_pos hM0_pos (le_refl' M0)))
                 (max_le' (hf_le_M0 M0 m0 hM0_pos hm0_pos (le_trans' hm0_le1 h1_leM0))
                          (hf_le_M0 M0 M0 hM0_pos hM0_pos (le_refl' M0))))
        ⟨le_trans' (min_le_left' _ _) (min_le_left' _ _), hu_le_M k0 N0 (Nat.le_refl N0)⟩
        ⟨le_trans' (min_le_left' _ _) (min_le_right' _ _), hu_le_M k0 (N0 + 1) (by omega)⟩
        hrec

end FourCorner

/-! ==========================================================================
    SECTION 7: Quadrant 2 Subcase II.1 (b > e, g < 1, a > d)
    Parametric Lyness functional + 4-variable 2-step certificates + LaSalle
    ========================================================================== -/

section Quadrant2Sub1

attribute [local instance] Classical.propDecidable

variable {R : Type} [F : RealField R]

def Vlyness (r s x y : R) : R :=
  (x + r) * (y + r) * (s + x + y) / (x * y)

theorem Vlyness_pos {r s x y : R} (hr : 0 < r) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    0 < Vlyness r s x y :=
  div_pos' (mul_pos' (mul_pos' (add_pos' hx hr) (add_pos' hy hr)) (add_pos' (add_pos' hs hx) hy))
    (mul_pos' hx hy)

theorem Vlyness_bounds {r s x y V0 : R} (hr : 0 < r) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (hV : Vlyness r s x y ≤ V0) :
    x ≤ V0 ∧ y ≤ V0 ∧ r * s / V0 ≤ x ∧ r * s / V0 ≤ y := by
  have hxy : 0 < x * y := mul_pos' hx hy
  have hV0 : 0 < V0 := lt_of_lt_of_le' (Vlyness_pos hr hs hx hy) hV
  have hnum : (x + r) * (y + r) * (s + x + y) ≤ V0 * (x * y) := (div_le_iff' hxy).mp hV
  have hxr : x ≤ x + r := by have h := add_le_add_left' (le_of_lt' hr) x; rw [add_zero'] at h; exact h
  have hyr : y ≤ y + r := by have h := add_le_add_left' (le_of_lt' hr) y; rw [add_zero'] at h; exact h
  have hr_xr : r ≤ x + r := by have h := add_le_add_right' (le_of_lt' hx) r; rw [zero_add'] at h; exact h
  have hr_yr : r ≤ y + r := by have h := add_le_add_right' (le_of_lt' hy) r; rw [zero_add'] at h; exact h
  have hs_sxy : s ≤ s + x + y := by
    have h1 := add_le_add_left' (le_of_lt' hx) s; rw [add_zero'] at h1
    have h2 := add_le_add_left' (le_of_lt' hy) (s + x); rw [add_zero'] at h2
    exact le_trans' h1 h2
  have hx_sxy : x ≤ s + x + y := by
    have h1 := add_le_add_right' (le_of_lt' hs) x; rw [zero_add'] at h1
    have h2 := add_le_add_left' (le_of_lt' hy) (s + x); rw [add_zero'] at h2
    exact le_trans' h1 h2
  have hy_sxy : y ≤ s + x + y := by
    have h1 := add_le_add_right' (le_of_lt' (add_pos' hs hx)) y; rw [zero_add'] at h1; exact h1
  have hxy_le : x * y ≤ (x + r) * (y + r) :=
    le_trans' (mul_le_mul_of_nonneg_right' hxr (le_of_lt' hy))
      (mul_le_mul_of_nonneg_left' hyr (le_of_lt' (add_pos' hx hr)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : x * (x * y) ≤ V0 * (x * y) := by
      have h2 := le_trans' (mul_le_mul_of_nonneg_right' hxy_le (le_of_lt' hx))
        (mul_le_mul_of_nonneg_left' hx_sxy (le_of_lt' (mul_pos' (add_pos' hx hr) (add_pos' hy hr))))
      rw [mul_comm' (x * y) x] at h2
      exact le_trans' h2 hnum
    have h3 := mul_le_mul_of_nonneg_right' h1 (le_of_lt' (inv_pos' hxy))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hxy), mul_one', mul_assoc', mul_inv_cancel' (ne_of_gt' hxy), mul_one'] at h3
    exact h3
  · have h1 : y * (x * y) ≤ V0 * (x * y) := by
      have h2 := le_trans' (mul_le_mul_of_nonneg_right' hxy_le (le_of_lt' hy))
        (mul_le_mul_of_nonneg_left' hy_sxy (le_of_lt' (mul_pos' (add_pos' hx hr) (add_pos' hy hr))))
      rw [mul_comm' (x * y) y] at h2
      exact le_trans' h2 hnum
    have h3 := mul_le_mul_of_nonneg_right' h1 (le_of_lt' (inv_pos' hxy))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hxy), mul_one', mul_assoc', mul_inv_cancel' (ne_of_gt' hxy), mul_one'] at h3
    exact h3
  · apply (div_le_iff' hV0).mpr
    have h1 : r * y * s ≤ (x + r) * (y + r) * (s + x + y) :=
      le_trans' (mul_le_mul_of_nonneg_right'
          (le_trans' (mul_le_mul_of_nonneg_right' hr_xr (le_of_lt' hy))
            (mul_le_mul_of_nonneg_left' hyr (le_of_lt' (add_pos' hx hr)))) (le_of_lt' hs))
        (mul_le_mul_of_nonneg_left' hs_sxy (le_of_lt' (mul_pos' (add_pos' hx hr) (add_pos' hy hr))))
    have h2 : r * s * y ≤ x * V0 * y := by
      have hL : r * s * y = r * y * s := by rw [mul_assoc', mul_comm' s y, ← mul_assoc']
      have hR : x * V0 * y = V0 * (x * y) := by rw [mul_comm' x V0, mul_assoc']
      rw [hL, hR]; exact le_trans' h1 hnum
    have h3 := mul_le_mul_of_nonneg_right' h2 (le_of_lt' (inv_pos' hy))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hy), mul_one', mul_assoc', mul_inv_cancel' (ne_of_gt' hy), mul_one'] at h3
    exact h3
  · apply (div_le_iff' hV0).mpr
    have h1 : x * r * s ≤ (x + r) * (y + r) * (s + x + y) :=
      le_trans' (mul_le_mul_of_nonneg_right'
          (le_trans' (mul_le_mul_of_nonneg_right' hxr (le_of_lt' hr))
            (mul_le_mul_of_nonneg_left' hr_yr (le_of_lt' (add_pos' hx hr)))) (le_of_lt' hs))
        (mul_le_mul_of_nonneg_left' hs_sxy (le_of_lt' (mul_pos' (add_pos' hx hr) (add_pos' hy hr))))
    have h2 : r * s * x ≤ y * V0 * x := by
      have hL : r * s * x = x * r * s := by rw [mul_comm' (r * s) x, ← mul_assoc']
      have hR : y * V0 * x = V0 * (x * y) := by rw [mul_comm' y V0, mul_assoc', mul_comm' y x]
      rw [hL, hR]; exact le_trans' h1 hnum
    have h3 := mul_le_mul_of_nonneg_right' h2 (le_of_lt' (inv_pos' hx))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hx), mul_one', mul_assoc', mul_inv_cancel' (ne_of_gt' hx), mul_one'] at h3
    exact h3

theorem Vlyness_diff_eq {r s x y z : R} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Vlyness r s x y - Vlyness r s z x =
      (x + r) * (y - z) * (y * z - r * (s + x)) / (x * y * z) := by
  have hxy : x * y ≠ 0 := ne_of_gt' (mul_pos' hx hy)
  have hzx : z * x ≠ 0 := ne_of_gt' (mul_pos' hz hx)
  have hxyz : x * y * z ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' hx hy) hz)
  have h1 : Vlyness r s x y = (x + r) * (y + r) * (s + x + y) * z / (x * y * z) := by
    unfold Vlyness
    have h := div_mul_div' ((x + r) * (y + r) * (s + x + y)) (x * y) z z hxy (ne_of_gt' hz)
    rw [div_self' (ne_of_gt' hz), mul_one'] at h; exact h
  have h2 : Vlyness r s z x = (z + r) * (x + r) * (s + z + x) * y / (x * y * z) := by
    unfold Vlyness
    have h := div_mul_div' ((z + r) * (x + r) * (s + z + x)) (z * x) y y hzx (ne_of_gt' hy)
    rw [div_self' (ne_of_gt' hy), mul_one'] at h
    have hden : z * x * y = x * y * z := by rw [mul_comm' z x, mul_assoc', mul_comm' z y, ← mul_assoc']
    rw [hden] at h; exact h
  rw [h1, h2, ← sub_div']
  congr 1
  let pL := sSub (sMul (sMul (sMul (sAdd pV2 pV0) (sAdd pV3 pV0)) (sAdd (sAdd pV1 pV2) pV3)) pV4)
                 (sMul (sMul (sMul (sAdd pV4 pV0) (sAdd pV2 pV0)) (sAdd (sAdd pV1 pV4) pV2)) pV3)
  let pR := sMul (sMul (sAdd pV2 pV0) (sSub pV3 pV4)) (sSub (sMul pV3 pV4) (sMul pV0 (sAdd pV1 pV2)))
  have hchk : sSub pL pR = [] := rfl
  have hev := eval_eq_of_sSub_nil (R := R) (x0 := r) (x1 := s) (x2 := x) (x3 := y) (x4 := z) hchk
  simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
  exact hev

theorem Vlyness_step_eq {B L1 x y : R} (hB : 0 < B) (hL1 : 0 < L1) (hx : 0 < x) (hy : 0 < y) :
    let C := 1 + B
    let r := B / C
    let s := 1 / B
    let z1 := (1 + B * x + L1) / (C * y + L1)
    Vlyness r s x y - Vlyness r s z1 x =
      L1 * (x + r) * (z1 - 1) * (z1 - y) / (C * x * y * z1) := by
  intro C r s z1
  have hC : 0 < C := add_pos' zero_lt_one' hB
  have hden1 : 0 < C * y + L1 := add_pos' (mul_pos' hC hy) hL1
  have hnum1 : 0 < 1 + B * x + L1 := add_pos' (add_pos' zero_lt_one' (mul_pos' hB hx)) hL1
  have hz1 : 0 < z1 := div_pos' hnum1 hden1
  rw [Vlyness_diff_eq hx hy hz1]
  have hmul_z1 : z1 * (C * y + L1) = 1 + B * x + L1 := div_mul_cancel' (ne_of_gt' hden1)
  have hrs : r * (s + x) = (1 + B * x) / C := by
    have h1 : r * s = 1 / C := by
      show (B / C) * (1 / B) = 1 / C
      rw [div_mul_div' B C 1 B (ne_of_gt' hC) (ne_of_gt' hB), mul_one', mul_comm' C B]
      have h2 := div_div_cancel_right' (a := (1 : R)) (b := C) (c := B) (ne_of_gt' hC) (ne_of_gt' hB)
      -- Simpler: (B / (B * C)) * C = 1
      have h3 : B / (B * C) = 1 / C := by
        have h4 := congrArg (· / C) (div_self' (ne_of_gt' hB))
        have h5 : B / (B * C) * (B * C) = (1 / C) * (B * C) := by
          rw [div_mul_cancel' (ne_of_gt' (mul_pos' hB hC)), mul_comm' B C, ← mul_assoc',
              div_mul_cancel' (ne_of_gt' hC), one_mul']
        have h6 := congrArg (· / (B * C)) h5
        change B / (B * C) * (B * C) / (B * C) = 1 / C * (B * C) / (B * C) at h6
        rw [mul_div_cancel_right' (ne_of_gt' (mul_pos' hB hC)),
            mul_div_cancel_right' (ne_of_gt' (mul_pos' hB hC))] at h6
        exact h6
      exact h3
    rw [left_distrib', h1]
    show 1 / C + B / C * x = (1 + B * x) / C
    rw [div_mul_eq_mul_div', ← add_div']
  have hyz1_sub : y * z1 - r * (s + x) = L1 * (1 - z1) / C := by
    rw [hrs]
    have h1 : y * z1 * C - (1 + B * x) = L1 * (1 - z1) := by
      have h2 : z1 * (C * y) + z1 * L1 = (1 + B * x) + L1 := by
        rw [← left_distrib', hmul_z1]
      have h3 := congrArg (fun t => t - (1 + B * x) - z1 * L1) h2
      have hL : z1 * (C * y) + z1 * L1 - (1 + B * x) - z1 * L1 = y * z1 * C - (1 + B * x) := by
        let pL := sSub (sSub (sAdd (sMul pV0 (sMul pV1 pV2)) pV3) pV4) pV3
        let pR := sSub (sMul (sMul pV2 pV0) pV1) pV4
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := z1) (x1 := C) (x2 := y) (x3 := z1 * L1) (x4 := 1 + B * x) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
        exact hev
      have hR : (1 + B * x) + L1 - (1 + B * x) - z1 * L1 = L1 * (1 - z1) := by
        let pL := sSub (sSub (sAdd pV0 pV1) pV0) (sMul pV2 pV1)
        let pR := sMul pV1 (sSub pC1 pV2)
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := 1 + B * x) (x1 := L1) (x2 := z1) (x3 := 0) (x4 := 0) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2] at hev
        exact hev
      rw [hL, hR] at h3; exact h3
    rw [← h1, sub_div', mul_div_cancel_right' (ne_of_gt' hC)]
  rw [hyz1_sub]
  have hCxyz : C * x * y * z1 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hC hx) hy) hz1)
  have hxyz : x * y * z1 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' hx hy) hz1)
  have hmul_eq : (x + r) * (y - z1) * (L1 * (1 - z1) / C) / (x * y * z1) * (C * x * y * z1) =
      L1 * (x + r) * (z1 - 1) * (z1 - y) := by
    have hA : (x + r) * (y - z1) * (L1 * (1 - z1) / C) / (x * y * z1) * (C * x * y * z1) =
        (x + r) * (y - z1) * (L1 * (1 - z1)) := by
      have hre : C * x * y * z1 = (x * y * z1) * C := by
        rw [mul_assoc' C x y, mul_assoc' C (x * y) z1, mul_comm' C ((x * y) * z1)]
      rw [hre, ← mul_assoc', div_mul_cancel' hxyz, mul_assoc' ((x + r) * (y - z1)),
          div_mul_cancel' (ne_of_gt' hC)]
    rw [hA]
    let pL := sMul (sMul pV0 (sSub pV1 pV2)) (sMul pV3 (sSub pC1 pV2))
    let pR := sMul (sMul (sMul pV3 pV0) (sSub pV2 pC1)) (sSub pV2 pV1)
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := x + r) (x1 := y) (x2 := z1) (x3 := L1) (x4 := 0) hchk
    simp only [pL, pR, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
    exact hev
  have hdiv := congrArg (· / (C * x * y * z1)) hmul_eq
  change _ * (C * x * y * z1) / (C * x * y * z1) = _ at hdiv
  rw [mul_div_cancel_right' hCxyz] at hdiv; exact hdiv

theorem Vlyness_mono_lambda {B z1 x lam1 lam2 : R}
    (hB : 0 < B) (hz1 : 0 < z1) (hx : 0 < x) (hlam1 : 0 < lam1) (hle : lam1 ≤ lam2)
    (hcase : (1 < z1 ∧ 1 + B * z1 < (1 + B) * x) ∨ (z1 < 1 ∧ (1 + B) * x < 1 + B * z1)) :
    let C := 1 + B
    let r := B / C
    let s := 1 / B
    let z2a := (1 + B * z1 + lam1) / (C * x + lam1)
    let z2b := (1 + B * z1 + lam2) / (C * x + lam2)
    Vlyness r s z2b z1 ≤ Vlyness r s z2a z1 := by
  intro C r s z2a z2b
  have hC : 0 < C := add_pos' zero_lt_one' hB
  have hlam2 : 0 < lam2 := lt_of_lt_of_le' hlam1 hle
  have hDa : 0 < C * x + lam1 := add_pos' (mul_pos' hC hx) hlam1
  have hDb : 0 < C * x + lam2 := add_pos' (mul_pos' hC hx) hlam2
  have hNa : 0 < 1 + B * z1 + lam1 := add_pos' (add_pos' zero_lt_one' (mul_pos' hB hz1)) hlam1
  have hNb : 0 < 1 + B * z1 + lam2 := add_pos' (add_pos' zero_lt_one' (mul_pos' hB hz1)) hlam2
  have hz2a : 0 < z2a := div_pos' hNa hDa
  have hz2b : 0 < z2b := div_pos' hNb hDb
  -- V(z2b, z1) - V(z2a, z1) = (z1 + r) * (z2b - z2a) * (z2b * z2a - r * (s + z1)) / (z1 * z2b * z2a)
  have hVsym : ∀ u v : R, Vlyness r s u v = Vlyness r s v u := by
    intro u v; unfold Vlyness
    rw [mul_comm' (u + r) (v + r), add_assoc' s u v, add_comm' u v, ← add_assoc' s v u, mul_comm' u v]
  have hdiff : Vlyness r s z2b z1 - Vlyness r s z2a z1 =
      (z1 + r) * (z2b - z2a) * (z2b * z2a - r * (s + z1)) / (z1 * z2b * z2a) := by
    rw [hVsym z2b z1]; exact Vlyness_diff_eq hz1 hz2b hz2a
  have hz2_diff : z2b - z2a = (lam2 - lam1) * (C * x - (1 + B * z1)) / ((C * x + lam2) * (C * x + lam1)) := by
    show (1 + B * z1 + lam2) / (C * x + lam2) - (1 + B * z1 + lam1) / (C * x + lam1) = _
    rw [div_sub_div' (ne_of_gt' hDb) (ne_of_gt' hDa)]
    congr 1
    let pL := sSub (sMul (sAdd pV0 pV3) (sAdd pV1 pV2)) (sMul (sAdd pV0 pV2) (sAdd pV1 pV3))
    let pR := sMul (sSub pV3 pV2) (sSub pV1 pV0)
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := 1 + B * z1) (x1 := C * x) (x2 := lam1) (x3 := lam2) (x4 := 0) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
    exact hev
  have hrs_z1 : r * (s + z1) = (1 + B * z1) / C := by
    have h1 : r * s = 1 / C := by
      show (B / C) * (1 / B) = 1 / C
      rw [div_mul_div' B C 1 B (ne_of_gt' hC) (ne_of_gt' hB), mul_one', mul_comm' C B]
      have h5 : B / (B * C) * (B * C) = (1 / C) * (B * C) := by
        rw [div_mul_cancel' (ne_of_gt' (mul_pos' hB hC)), mul_comm' B C, ← mul_assoc',
            div_mul_cancel' (ne_of_gt' hC), one_mul']
      have h6 := congrArg (· / (B * C)) h5
      change B / (B * C) * (B * C) / (B * C) = 1 / C * (B * C) / (B * C) at h6
      rw [mul_div_cancel_right' (ne_of_gt' (mul_pos' hB hC)),
          mul_div_cancel_right' (ne_of_gt' (mul_pos' hB hC))] at h6
      exact h6
    rw [left_distrib', h1]
    show 1 / C + B / C * z1 = (1 + B * z1) / C
    rw [div_mul_eq_mul_div', ← add_div']
  have hden_pos : 0 < z1 * z2b * z2a := mul_pos' (mul_pos' hz1 hz2b) hz2a
  have hz1r_pos : 0 < z1 + r := add_pos' hz1 (div_pos' hB hC)
  apply le_of_sub_nonneg'
  have hneg_diff : Vlyness r s z2a z1 - Vlyness r s z2b z1 =
      -(Vlyness r s z2b z1 - Vlyness r s z2a z1) := by
    rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
  rw [hneg_diff, hdiff, ← neg_div']
  apply div_nonneg' _ hden_pos
  rcases hcase with ⟨hz1_gt1, hCx_gt⟩ | ⟨hz1_lt1, hCx_lt⟩
  · -- Subcase (i): 1 < z1 and 1 + B*z1 < C*x => z2b >= z2a, z2a < 1, z2b < 1, r*(s+z1) > 1!
    have hzd_nn : 0 ≤ z2b - z2a := by
      rw [hz2_diff]
      exact div_nonneg' (mul_nonneg' (sub_nonneg_of_le' hle) (le_of_lt' (sub_pos_of_lt' hCx_gt))) (mul_pos' hDb hDa)
    have hz2a_lt1 : z2a < 1 := by
      apply (div_lt_iff' hDa).mpr; rw [one_mul']; exact add_lt_add_right' hCx_gt lam1
    have hz2b_lt1 : z2b < 1 := by
      apply (div_lt_iff' hDb).mpr; rw [one_mul']; exact add_lt_add_right' hCx_gt lam2
    have hprod_lt1 : z2b * z2a < 1 := by
      have h1 := mul_lt_mul_of_pos_right' hz2b_lt1 hz2a; rw [one_mul'] at h1; exact lt_trans' h1 hz2a_lt1
    have h1_lt_rs : 1 < r * (s + z1) := by
      rw [hrs_z1]; apply (lt_div_iff' hC).mpr; rw [one_mul']
      show 1 + B < 1 + B * z1
      have h1 := mul_lt_mul_of_pos_left' hz1_gt1 hB; rw [mul_one'] at h1; exact add_lt_add_left' h1 1
    have h2 : 0 < r * (s + z1) - z2b * z2a := sub_pos_of_lt' (lt_trans' hprod_lt1 h1_lt_rs)
    have hrew : -((z1 + r) * (z2b - z2a) * (z2b * z2a - r * (s + z1))) =
        (z1 + r) * (z2b - z2a) * (r * (s + z1) - z2b * z2a) := by
      rw [← mul_neg']; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
    rw [hrew]
    exact mul_nonneg' (mul_nonneg' (le_of_lt' hz1r_pos) hzd_nn) (le_of_lt' h2)
  · -- Subcase (ii): z1 < 1 and C*x < 1 + B*z1 => z2a >= z2b, z2a > 1, z2b > 1, r*(s+z1) < 1!
    have hzd_nn : 0 ≤ z2a - z2b := by
      have hneg : z2a - z2b = -(z2b - z2a) := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [hneg, hz2_diff, ← neg_div', ← mul_neg']
      have hflip : -(C * x - (1 + B * z1)) = (1 + B * z1) - C * x := by
        rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [hflip]
      exact div_nonneg' (mul_nonneg' (sub_nonneg_of_le' hle) (le_of_lt' (sub_pos_of_lt' hCx_lt))) (mul_pos' hDb hDa)
    have hz2a_gt1 : 1 < z2a := by
      apply (lt_div_iff' hDa).mpr; rw [one_mul']; exact add_lt_add_right' hCx_lt lam1
    have hz2b_gt1 : 1 < z2b := by
      apply (lt_div_iff' hDb).mpr; rw [one_mul']; exact add_lt_add_right' hCx_lt lam2
    have hprod_gt1 : 1 < z2b * z2a := by
      have h1 := mul_lt_mul_of_pos_right' hz2b_gt1 hz2a; rw [one_mul'] at h1; exact lt_trans' hz2a_gt1 h1
    have hrs_lt1 : r * (s + z1) < 1 := by
      rw [hrs_z1]; apply (div_lt_iff' hC).mpr; rw [one_mul']
      show 1 + B * z1 < 1 + B
      have h1 := mul_lt_mul_of_pos_left' hz1_lt1 hB; rw [mul_one'] at h1; exact add_lt_add_left' h1 1
    have h2 : 0 < z2b * z2a - r * (s + z1) := sub_pos_of_lt' (lt_trans' hrs_lt1 hprod_gt1)
    have hrew : -((z1 + r) * (z2b - z2a) * (z2b * z2a - r * (s + z1))) =
        (z1 + r) * (z2a - z2b) * (z2b * z2a - r * (s + z1)) := by
      rw [← neg_mul', ← mul_neg']; congr 2; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
    rw [hrew]
    exact mul_nonneg' (mul_nonneg' (le_of_lt' hz1r_pos) hzd_nn) (le_of_lt' h2)

-- 4-variable polynomial certificate for Quadrant 2 Subcase II.1(i): (L1, B, v, u)
def p_2i : P4 :=
  let L1 := dV0; let B := dV1; let v := dV2; let u := dV3
  let C := add4 dC1 B; let z1 := add4 dC1 u; let y := add4 z1 v
  let Xn := add4 (mul4 u L1) (add4 (add4 u v) (mul4 (add4 u (mul4 B z1)) y))
  let L2n := mul4 z1 (mul4 B L1)
  let N2 := add4 (mul4 (add4 dC1 (mul4 B z1)) (mul4 B Xn)) (mul4 B L2n)
  let D2 := add4 (mul4 C (mul4 Xn Xn)) (mul4 B L2n)
  let T1 := mul4 (add4 (mul4 C Xn) (mul4 B B)) (mul4 (mul4 u v) (mul4 Xn (mul4 N2 D2)))
  let T2 := mul4 (mul4 z1 B) (mul4 (add4 (mul4 C z1) B) (mul4 (sub4 N2 D2) (mul4 (sub4 (mul4 N2 B) (mul4 D2 Xn)) y)))
  let B2 := mul4 B B
  let lb := mul4 (mul4 B2 B2) (mul4 u u)
  sub4 (sub4 T2 T1) lb

-- 4-variable polynomial certificate for Quadrant 2 Subcase II.1(ii): (L1, v, q, u)
def p_2ii : P4 :=
  let L1 := dV0; let v := dV1; let q := dV2; let u := dV3
  let P := add4 dC1 u; let Q := add4 P v; let R := add4 dC1 q
  let PQR := mul4 (mul4 P Q) R; let QR := mul4 Q R
  let QPm1 := add4 (add4 (mul4 dC2 u) (mul4 u u)) (add4 v (mul4 u v))
  let Bn := add4 (mul4 R QPm1) (mul4 QR (mul4 u L1))
  let Cn := add4 q Bn
  let L1qQ := mul4 L1 (mul4 q Q)
  let N2 := add4 (add4 (mul4 q PQR) (mul4 Bn QR)) L1qQ
  let D2 := add4 Cn L1qQ
  let T1 := mul4 Q (mul4 (mul4 R R) (mul4 (mul4 u v) (mul4 N2 D2)))
  let T2 := mul4 (sub4 N2 D2) (sub4 (mul4 N2 PQR) D2)
  let u2 := mul4 u u
  let lb := mul4 (mul4 u2 u2) (mul4 q q)
  sub4 (sub4 T2 T1) lb

theorem Vlyness_two_step_sub1 {B d' e' g' x y m M : R}
    (hchk_2i : ok4 p_2i = true)
    (hB : 0 < B) (hd' : 0 ≤ d') (he' : 0 ≤ e') (hg' : 0 ≤ g') (hdeg : 0 < d' + e' + g')
    (hm : 0 < m) (hmx : m ≤ x) (hxM : x ≤ M) (hmy : m ≤ y) (hyM : y ≤ M)
    (h1_z1 : 1 < (1 + B * x + (d' + e' * x + g' * y)) / ((1 + B) * y + (d' + e' * x + g' * y)))
    (hz1_y : (1 + B * x + (d' + e' * x + g' * y)) / ((1 + B) * y + (d' + e' * x + g' * y)) < y) :
    let C := 1 + B
    let r := B / C
    let s := 1 / B
    let L1 := d' + e' * x + g' * y
    let z1 := (1 + B * x + L1) / (C * y + L1)
    let L2 := d' + e' * z1 + g' * x
    let z2 := (1 + B * z1 + L2) / (C * x + L2)
    let Lmin := d' + (e' + g') * minR m 1
    let Lmax := d' + (e' + g') * M
    let N2max := (1 + B * M) * (B * (B * M)) + B * (M * B * Lmax)
    let D2max := C * ((B * M) * (B * M)) + B * (M * B * Lmax)
    let Kden := (C * C) * M * M * ((B * M) * (B * M)) * N2max * D2max
    (Lmin * ((B * B) * (B * B)) / Kden) * ((z1 - 1) * (z1 - 1)) ≤
      Vlyness r s x y - Vlyness r s z2 z1 := by
  intro C r s L1 z1 L2 z2 Lmin Lmax N2max D2max Kden
  have hC : 0 < C := add_pos' zero_lt_one' hB
  have hx : 0 < x := lt_of_lt_of_le' hm hmx
  have hy : 0 < y := lt_of_lt_of_le' hm hmy
  have hM : 0 < M := lt_of_lt_of_le' hx hxM
  have hz1 : 0 < z1 := lt_trans' zero_lt_one' h1_z1
  have hz1M : z1 ≤ M := le_trans' (le_of_lt' hz1_y) hyM
  have hLmin_pos : 0 < Lmin := by
    have hm1 : 0 < minR m 1 := lt_min' hm zero_lt_one'
    cases lt_or_ge' 0 d' with
    | inl hd_pos => exact add_pos_of_pos_of_nonneg' hd_pos (mul_nonneg' (add_nonneg' he' hg') (le_of_lt' hm1))
    | inr hd0 =>
      have hd_eq : d' = 0 := le_antisymm' hd0 hd'
      have heg_pos : 0 < e' + g' := by
        rw [hd_eq, zero_add'] at hdeg; exact hdeg
      exact add_pos_of_nonneg_of_pos' hd' (mul_pos' heg_pos hm1)
  have hL1_ge : Lmin ≤ L1 := by
    have h1 : (e' + g') * minR m 1 ≤ e' * x + g' * y := by
      rw [right_distrib']
      exact add_le_add' (mul_le_mul_of_nonneg_left' (le_trans' (min_le_left' m 1) hmx) he')
        (mul_le_mul_of_nonneg_left' (le_trans' (min_le_left' m 1) hmy) hg')
    show d' + (e' + g') * minR m 1 ≤ d' + e' * x + g' * y
    rw [add_assoc' d' (e' * x) (g' * y)]
    exact add_le_add_left' h1 d'
  have hL1_pos : 0 < L1 := lt_of_lt_of_le' hLmin_pos hL1_ge
  have hL1_le : L1 ≤ Lmax := by
    have h1 : e' * x + g' * y ≤ (e' + g') * M := by
      rw [right_distrib']
      exact add_le_add' (mul_le_mul_of_nonneg_left' hxM he') (mul_le_mul_of_nonneg_left' hyM hg')
    show d' + e' * x + g' * y ≤ d' + (e' + g') * M
    rw [add_assoc' d' (e' * x) (g' * y)]
    exact add_le_add_left' h1 d'
  have hden1 : 0 < C * y + L1 := add_pos' (mul_pos' hC hy) hL1_pos
  have hmul1 : z1 * (C * y + L1) = 1 + B * x + L1 := div_mul_cancel' (ne_of_gt' hden1)
  -- Express u = z1 - 1 > 0, v = y - z1 > 0, Xn = B * x
  let u := z1 - 1
  let v := y - z1
  have hu : 0 < u := sub_pos_of_lt' h1_z1
  have hv : 0 < v := sub_pos_of_lt' hz1_y
  have hz1_eq : 1 + u = z1 := by show 1 + (z1 - 1) = z1; rw [sub_def', add_comm' z1 (-1), ← add_assoc', add_right_neg', zero_add']
  have hy_eq : z1 + v = y := by show z1 + (y - z1) = y; rw [sub_def', add_comm' y (-z1), ← add_assoc', add_right_neg', zero_add']
  let Xn := u * L1 + ((u + v) + (u + B * z1) * y)
  have hXn_eq : B * x = Xn := by
    have h1 : B * x = z1 * (C * y + L1) - 1 - L1 := by
      have h := congrArg (fun t => t - 1 - L1) hmul1.symm
      have hL : 1 + B * x + L1 - 1 - L1 = B * x := by
        let pL := sSub (sSub (sAdd (sAdd pC1 pV0) pV1) pC1) pV1
        have hchk : sSub pL pV0 = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := B * x) (x1 := L1) (x2 := 0) (x3 := 0) (x4 := 0) hchk
        simp only [pL, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
      rw [hL] at h; exact h
    dsimp only [Xn, C]
    rw [h1, ← hy_eq, ← hz1_eq]
    let pL := sSub (sSub (sMul (sAdd pC1 pV0) (sAdd (sMul (sAdd pC1 pV2) (sAdd (sAdd pC1 pV0) pV1)) pV3)) pC1) pV3
    let pR := sAdd (sMul pV0 pV3) (sAdd (sAdd pV0 pV1) (sMul (sAdd pV0 (sMul pV2 (sAdd pC1 pV0))) (sAdd (sAdd pC1 pV0) pV1)))
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := u) (x1 := v) (x2 := B) (x3 := L1) (x4 := 0) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
    exact hev
  have hXn_pos : 0 < Xn := by rw [← hXn_eq]; exact mul_pos' hB hx
  -- Show y < x and 1 + B * z1 < C * x and (z1 / x) * L1 <= L2
  have hy_lt_x : y < x := by
    have h1 : B * y < B * x := by
      rw [hXn_eq]
      have hBy : B * y < (u + B * z1) * y := by
        have hBz : B < u + B * z1 := by
          have h2 : B < B * z1 := by have h := mul_lt_mul_of_pos_left' h1_z1 hB; rw [mul_one'] at h; exact h
          have h3 := add_lt_add_right' hu (B * z1); rw [zero_add'] at h3
          exact lt_trans' h2 h3
        exact mul_lt_mul_of_pos_right' hBz hy
      have hpos_rest : 0 < u * L1 + (u + v) := add_pos' (mul_pos' hu hL1_pos) (add_pos' hu hv)
      have h2 := add_lt_add' hpos_rest hBy
      rw [zero_add'] at h2
      rw [add_assoc' (u * L1) (u + v) ((u + B * z1) * y)] at h2
      exact h2
    have h2 := mul_lt_mul_of_pos_left' h1 (inv_pos' hB)
    rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hB), one_mul', ← mul_assoc', inv_mul_cancel' (ne_of_gt' hB), one_mul'] at h2
    exact h2
  have hz1_lt_x : z1 < x := lt_trans' hz1_y hy_lt_x
  have hCx_gt : 1 + B * z1 < C * x := by
    have h1 : 1 + B * z1 < C * z1 := by
      show 1 + B * z1 < (1 + B) * z1
      rw [right_distrib', one_mul']; exact add_lt_add_right' h1_z1 (B * z1)
    exact lt_trans' h1 (mul_lt_mul_of_pos_left' hz1_lt_x hC)
  let L2' := (z1 / x) * L1
  have hL2'_pos : 0 < L2' := mul_pos' (div_pos' hz1 hx) hL1_pos
  have hz1x_lt1 : z1 / x < 1 := by apply (div_lt_iff' hx).mpr; rw [one_mul']; exact hz1_lt_x
  have hL2'_le : L2' ≤ L2 := by
    show (z1 / x) * (d' + e' * x + g' * y) ≤ d' + e' * z1 + g' * x
    rw [left_distrib', left_distrib']
    have t1 : (z1 / x) * d' ≤ d' := by
      have h := mul_le_mul_of_nonneg_right' (le_of_lt' hz1x_lt1) hd'; rw [one_mul'] at h; exact h
    have t2 : (z1 / x) * (e' * x) = e' * z1 := by
      rw [mul_comm' e' x, ← mul_assoc', div_mul_cancel' (ne_of_gt' hx), mul_comm']
    have t3 : (z1 / x) * (g' * y) ≤ g' * x := by
      have h1 : (z1 / x) * (g' * y) ≤ g' * y := by
        have h := mul_le_mul_of_nonneg_right' (le_of_lt' hz1x_lt1) (mul_nonneg' hg' (le_of_lt' hy))
        rw [one_mul'] at h; exact h
      exact le_trans' h1 (mul_le_mul_of_nonneg_left' (le_of_lt' hy_lt_x) hg')
    rw [t2]; exact add_le_add' (add_le_add_right' t1 (e' * z1)) t3
  -- Monotonicity in L2: V(z2, z1) <= V(z2', z1)
  let z2' := (1 + B * z1 + L2') / (C * x + L2')
  have hVmono : Vlyness r s z2 z1 ≤ Vlyness r s z2' z1 :=
    Vlyness_mono_lambda hB hz1 hx hL2'_pos hL2'_le (Or.inl ⟨h1_z1, hCx_gt⟩)
  -- Express z2' = N2 / D2 and apply check_2i
  let L2n := z1 * (B * L1)
  let N2 := (1 + B * z1) * (B * Xn) + B * L2n
  let D2 := C * (Xn * Xn) + B * L2n
  have hL2n_pos : 0 < L2n := mul_pos' hz1 (mul_pos' hB hL1_pos)
  have hN2_pos : 0 < N2 := add_pos' (mul_pos' (add_pos' zero_lt_one' (mul_pos' hB hz1)) (mul_pos' hB hXn_pos)) (mul_pos' hB hL2n_pos)
  have hD2_pos : 0 < D2 := add_pos' (mul_pos' hC (mul_pos' hXn_pos hXn_pos)) (mul_pos' hB hL2n_pos)
  have hL2'_eq : L2' = L2n / Xn := by
    have hmul : L2' * Xn = L2n := by
      show (z1 / x) * L1 * Xn = z1 * (B * L1)
      rw [← hXn_eq]
      have hre : (z1 / x) * L1 * (B * x) = ((z1 / x) * x) * (B * L1) := by
        let pL := sMul (sMul pV0 pV1) (sMul pV2 pV3)
        let pR := sMul (sMul pV0 pV3) (sMul pV2 pV1)
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := z1 / x) (x1 := L1) (x2 := B) (x3 := x) (x4 := 0) hchk
        simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
      rw [hre, div_mul_cancel' (ne_of_gt' hx)]
    have hdiv := congrArg (· / Xn) hmul
    change L2' * Xn / Xn = L2n / Xn at hdiv
    rw [mul_div_cancel_right' (ne_of_gt' hXn_pos)] at hdiv; exact hdiv
  have hz2'_eq : z2' = N2 / D2 := by
    have hBXn : B * Xn ≠ 0 := ne_of_gt' (mul_pos' hB hXn_pos)
    have h1 : (1 + B * z1 + L2') * (B * Xn) = N2 := by
      rw [hL2'_eq, right_distrib']
      have h2 : (L2n / Xn) * (B * Xn) = B * L2n := by
        rw [mul_comm' B Xn, ← mul_assoc', div_mul_cancel' (ne_of_gt' hXn_pos), mul_comm']
      rw [h2]
    have h2 : (C * x + L2') * (B * Xn) = D2 := by
      rw [hL2'_eq, right_distrib']
      have h2a : (C * x) * (B * Xn) = C * (Xn * Xn) := by
        rw [← hXn_eq]
        let pL := sMul (sMul pV0 pV1) (sMul pV2 (sMul pV2 pV1))
        let pR := sMul pV0 (sMul (sMul pV2 pV1) (sMul pV2 pV1))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := C) (x1 := x) (x2 := B) (x3 := 0) (x4 := 0) hchk
        simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
      have h2b : (L2n / Xn) * (B * Xn) = B * L2n := by
        rw [mul_comm' B Xn, ← mul_assoc', div_mul_cancel' (ne_of_gt' hXn_pos), mul_comm']
      rw [h2a, h2b]
    have hden' : C * x + L2' ≠ 0 := ne_of_gt' (add_pos' (mul_pos' hC hx) hL2'_pos)
    have h3 : z2' * D2 = N2 := by
      rw [← h2, ← mul_assoc', div_mul_cancel' hden', h1]
    have h4 := congrArg (· / D2) h3
    change z2' * D2 / D2 = N2 / D2 at h4
    rw [mul_div_cancel_right' (ne_of_gt' hD2_pos)] at h4; exact h4
  -- Evaluate V(x,y) - V(z2', z1) = L1 * (T2 - T1) / Den
  let T1 := (C * Xn + B * B) * ((u * v) * (Xn * (N2 * D2)))
  let T2 := (z1 * B) * ((C * z1 + B) * ((N2 - D2) * ((N2 * B - D2 * Xn) * y)))
  let Den := (C * C) * z1 * y * (Xn * Xn) * N2 * D2
  have hDen_pos : 0 < Den :=
    mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hC hC) hz1) hy) (mul_pos' hXn_pos hXn_pos)) hN2_pos) hD2_pos
  have hV_id : Vlyness r s x y - Vlyness r s z2' z1 = L1 * (T2 - T1) / Den := by
    have hsplit : Vlyness r s x y - Vlyness r s z2' z1 =
        (Vlyness r s x y - Vlyness r s z1 x) + (Vlyness r s z1 x - Vlyness r s z2' z1) := by
      rw [sub_def', sub_def', sub_def', add_assoc', ← add_assoc' (-Vlyness r s z1 x) (Vlyness r s z1 x),
          add_left_neg', zero_add']
    rw [hsplit, Vlyness_step_eq hB hL1_pos hx hy, Vlyness_step_eq hB hL2'_pos hz1 hx]
    have hterm1 : L1 * (x + r) * (z1 - 1) * (z1 - y) / (C * x * y * z1) = -(L1 * T1) / Den := by
      have hmul : L1 * (x + r) * (z1 - 1) * (z1 - y) / (C * x * y * z1) * Den = -(L1 * T1) := by
        have hden1' : C * x * y * z1 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hC hx) hy) hz1)
        have hxr : (x + r) * (B * C) = C * Xn + B * B := by
          show (x + B / C) * (B * C) = C * Xn + B * B
          rw [right_distrib', mul_comm' B C, ← mul_assoc' (B / C) C B, div_mul_cancel' (ne_of_gt' hC), ← hXn_eq]
          rw [mul_comm' x (C * B), ← mul_assoc' C B x, mul_assoc' C B x]
        have hDen_fac : Den = (C * x * y * z1) * ((B * C) * (Xn * (N2 * D2))) := by
          show (C * C) * z1 * y * (Xn * Xn) * N2 * D2 = (C * x * y * z1) * ((B * C) * (Xn * (N2 * D2)))
          -- Replace one Xn by B * x
          have h1 : Xn * Xn = (B * x) * Xn := by rw [← hXn_eq]
          rw [h1]
          let pL := sMul (sMul (sMul (sMul (sMul (sMul pV0 pV0) pV1) pV2) (sMul (sMul pV3 pV4) pV3)) pV0) pV0
          -- Easier: factor out N2*D2 and use 5-var sSub in (C, B, x, y*z1, Xn)
          have h2 : (C * C) * z1 * y * (B * x * Xn) = (C * x * y * z1) * ((B * C) * Xn) := by
            let qL := sMul (sMul (sMul pV0 pV0) pV3) (sMul (sMul pV1 pV2) pV4)
            let qR := sMul (sMul (sMul pV0 pV2) pV3) (sMul (sMul pV1 pV0) pV4)
            have hchk : sSub qL qR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := C) (x1 := B) (x2 := x) (x3 := z1 * y) (x4 := Xn) hchk
            simp only [qL, qR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
            have hL1 : (C * C) * z1 * y = (C * C) * (z1 * y) := by rw [mul_assoc']
            have hR1 : C * x * y * z1 = C * x * (z1 * y) := by rw [mul_assoc' (C * x) y z1, mul_comm' y z1]
            rw [hL1, hR1]; exact hev
          rw [mul_assoc' ((C * C) * z1 * y * (B * x * Xn)) N2 D2, h2,
              mul_assoc' (C * x * y * z1), mul_assoc' (B * C) Xn (N2 * D2)]
        rw [hDen_fac, ← mul_assoc', div_mul_cancel' hden1']
        have hvy : z1 - y = -v := by show z1 - y = -(y - z1); rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        rw [hvy]
        show L1 * (x + r) * u * (-v) * ((B * C) * (Xn * (N2 * D2))) =
          -(L1 * ((C * Xn + B * B) * ((u * v) * (Xn * (N2 * D2)))))
        rw [← hxr]
        let pL := sMul (sMul (sMul (sMul pV0 pV1) pV2) (sNeg pV3)) (sMul pV4 pV0)
        -- Use 5-var identity in (L1, x+r, u, v, (B*C)*(Xn*(N2*D2)))? Even simpler: 5 vars (L1, (x+r)*(B*C), u, v, Xn*(N2*D2))
        have hre : L1 * (x + r) * u * (-v) * ((B * C) * (Xn * (N2 * D2))) =
            -(L1 * (((x + r) * (B * C)) * ((u * v) * (Xn * (N2 * D2))))) := by
          let qL := sMul (sMul (sMul (sMul pV0 pV1) pV2) (sNeg pV3)) (sMul pV4 pV4)
          -- Just commute (x+r) and (B*C) first!
          have hc1 : L1 * (x + r) * u * (-v) * ((B * C) * (Xn * (N2 * D2))) =
              -((L1 * (((x + r) * (B * C)) * (u * v))) * (Xn * (N2 * D2))) := by
            rw [mul_neg' (L1 * (x + r) * u) v, neg_mul', ← mul_assoc' (L1 * (x + r) * u * v) (B * C)]
            congr 1; congr 1
            let rL := sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4
            let rR := sMul pV0 (sMul (sMul pV1 pV4) (sMul pV2 pV3))
            have hchk : sSub rL rR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := L1) (x1 := x + r) (x2 := u) (x3 := v) (x4 := B * C) hchk
            simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
          rw [hc1, mul_assoc' L1, mul_assoc' ((x + r) * (B * C))]
        exact hre
      have hdiv := congrArg (· / Den) hmul
      change _ * Den / Den = _ at hdiv
      rw [mul_div_cancel_right' (ne_of_gt' hDen_pos)] at hdiv; exact hdiv
    have hterm2 : L2' * (z1 + r) * (z2' - 1) * (z2' - x) / (C * z1 * x * z2') = (L1 * T2) / Den := by
      have hden2' : C * z1 * x * z2' ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hC hz1) hx) (by rw [hz2'_eq]; exact div_pos' hN2_pos hD2_pos))
      have hmul : L2' * (z1 + r) * (z2' - 1) * (z2' - x) / (C * z1 * x * z2') * Den = L1 * T2 := by
        have hDen_fac : Den = (C * z1 * x * z2') * (C * y * B * Xn * D2 * D2) := by
          rw [hz2'_eq]
          have h1 : C * z1 * x * (N2 / D2) * (C * y * B * Xn * D2 * D2) =
              C * z1 * x * N2 * (C * y * B * Xn * D2) := by
            have hre : C * z1 * x * (N2 / D2) * (C * y * B * Xn * D2 * D2) =
                (C * z1 * x * (N2 / D2) * D2) * (C * y * B * Xn * D2) := by
              rw [mul_assoc' (C * z1 * x * (N2 / D2)), mul_comm' (C * y * B * Xn * D2) D2, ← mul_assoc']
            rw [hre, mul_assoc' (C * z1 * x) (N2 / D2) D2, div_mul_cancel' (ne_of_gt' hD2_pos)]
          rw [h1]
          show (C * C) * z1 * y * (Xn * Xn) * N2 * D2 = C * z1 * x * N2 * (C * y * B * Xn * D2)
          have h2 : Xn * Xn = (B * x) * Xn := by rw [← hXn_eq]
          rw [h2]
          have h3 : (C * C) * z1 * y * (B * x * Xn) = (C * z1 * x) * (C * y * B * Xn) := by
            let qL := sMul (sMul (sMul (sMul pV0 pV0) pV1) pV2) (sMul (sMul pV3 pV4) pV0)
            -- Use 5 vars (C, z1, y, B*x, Xn)
            have h3a : (C * C) * z1 * y * (B * x * Xn) = (C * z1 * (B * x)) * (C * y * Xn) := by
              let rL := sMul (sMul (sMul (sMul pV0 pV0) pV1) pV2) (sMul pV3 pV4)
              let rR := sMul (sMul (sMul pV0 pV1) pV3) (sMul (sMul pV0 pV2) pV4)
              have hchk : sSub rL rR = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := C) (x1 := z1) (x2 := y) (x3 := B * x) (x4 := Xn) hchk
              simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
            rw [h3a]
            let rL := sMul (sMul pV0 (sMul pV1 pV2)) (sMul pV3 pV4)
            let rR := sMul (sMul pV0 pV2) (sMul (sMul pV3 pV1) pV4)
            have hchk : sSub rL rR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := C * z1) (x1 := B) (x2 := x) (x3 := C * y) (x4 := Xn) hchk
            simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
          have h4 : (C * z1 * x) * (C * y * B * Xn) * N2 * D2 = C * z1 * x * N2 * (C * y * B * Xn * D2) := by
            let rL := sMul (sMul (sMul pV0 pV1) pV2) pV3
            let rR := sMul (sMul pV0 pV2) (sMul pV1 pV3)
            have hchk : sSub rL rR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := C * z1 * x) (x1 := C * y * B * Xn) (x2 := N2) (x3 := D2) (x4 := 0) hchk
            simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
          rw [h3, h4]
        rw [hDen_fac, ← mul_assoc', div_mul_cancel' hden2']
        have hf1 : L2' * Xn = L2n := by rw [hL2'_eq, div_mul_cancel' (ne_of_gt' hXn_pos)]
        have hf2 : (z1 + r) * C = C * z1 + B := by
          show (z1 + B / C) * C = C * z1 + B
          rw [right_distrib', div_mul_cancel' (ne_of_gt' hC), mul_comm' z1 C]
        have hf3 : (z2' - 1) * D2 = N2 - D2 := by
          rw [hz2'_eq, sub_mul', div_mul_cancel' (ne_of_gt' hD2_pos), one_mul']
        have hf4 : (z2' - x) * (B * D2) = N2 * B - D2 * Xn := by
          rw [hz2'_eq, sub_mul', mul_comm' B D2, ← mul_assoc' (N2 / D2) D2 B,
              div_mul_cancel' (ne_of_gt' hD2_pos), mul_comm' x (D2 * B),
              mul_assoc' D2 B x, hXn_eq]
        -- Group the 4 factors with (C * y * B * Xn * D2 * D2) = (Xn) * (C) * (D2) * (B * D2) * y!
        have hreg : L2' * (z1 + r) * (z2' - 1) * (z2' - x) * (C * y * B * Xn * D2 * D2) =
            (L2' * Xn) * ((z1 + r) * C) * ((z2' - 1) * D2) * ((z2' - x) * (B * D2)) * y := by
          have hfac : C * y * B * Xn * D2 * D2 = Xn * C * D2 * (B * D2) * y := by
            let rL := sMul (sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4) pV4
            let rR := sMul (sMul (sMul (sMul pV3 pV0) pV4) (sMul pV2 pV4)) pV1
            have hchk : sSub rL rR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := C) (x1 := y) (x2 := B) (x3 := Xn) (x4 := D2) hchk
            simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
          rw [hfac]
          have hpair : ∀ a1 a2 a3 a4 b1 b2 b3 b4 c : R,
              a1 * a2 * a3 * a4 * (b1 * b2 * b3 * b4 * c) =
              (a1 * b1) * (a2 * b2) * (a3 * b3) * (a4 * b4) * c := by
            intro a1 a2 a3 a4 b1 b2 b3 b4 c
            rw [← mul_assoc' (a1 * a2 * a3 * a4) (b1 * b2 * b3 * b4) c]
            congr 1
            rw [mul_assoc' (a1 * a2) a3 a4, mul_assoc' (b1 * b2) b3 b4,
                swap4' (a1 * a2) (a3 * a4) (b1 * b2) (b3 * b4),
                swap4' a1 a2 b1 b2, swap4' a3 a4 b3 b4, ← mul_assoc' ((a1 * b1) * (a2 * b2))]
          exact hpair _ _ _ _ _ _ _ _ _
        rw [hreg, hf1, hf2, hf3, hf4]
        show z1 * (B * L1) * (C * z1 + B) * (N2 - D2) * (N2 * B - D2 * Xn) * y =
          L1 * ((z1 * B) * ((C * z1 + B) * ((N2 - D2) * ((N2 * B - D2 * Xn) * y))))
        have h1 : z1 * (B * L1) = L1 * (z1 * B) := by rw [← mul_assoc', mul_comm' (z1 * B) L1]
        rw [h1, mul_assoc' L1, mul_assoc' L1, mul_assoc' L1, mul_assoc' L1,
            mul_assoc' (z1 * B), mul_assoc' (z1 * B), mul_assoc' (z1 * B),
            mul_assoc' (C * z1 + B), mul_assoc' (C * z1 + B), mul_assoc' (N2 - D2)]
      have hdiv := congrArg (· / Den) hmul
      change _ * Den / Den = _ at hdiv
      rw [mul_div_cancel_right' (ne_of_gt' hDen_pos)] at hdiv; exact hdiv
    rw [hterm1, hterm2, ← add_div', add_comm', ← sub_def', mul_sub']
  -- Apply 4-variable certificate check_2i: 0 <= T2 - T1 - (B*B)*(B*B)*(u*u)
  have hpoly : 0 ≤ (T2 - T1) - ((B * B) * (B * B)) * (u * u) := by
    have hev := eval4_ok4 (le_of_lt' hL1_pos) (le_of_lt' hB) (le_of_lt' hv) (le_of_lt' hu) p_2i hchk_2i
    have heq : eval4 L1 B v u p_2i = (T2 - T1) - ((B * B) * (B * B)) * (u * u) := by
      unfold p_2i
      simp only [eval4_add, eval4_sub, eval4_mul, eval4_dC1, eval4_dV0, eval4_dV1, eval4_dV2, eval4_dV3]
      rw [hz1_eq, hy_eq]
    rw [heq] at hev; exact hev
  have hT_ge : ((B * B) * (B * B)) * (u * u) ≤ T2 - T1 := by
    have h := add_le_add_right' hpoly (((B * B) * (B * B)) * (u * u))
    rw [zero_add', sub_def', add_assoc', add_left_neg', add_zero'] at h; exact h
  -- Bound Den <= Kden
  have hXn_le : Xn ≤ B * M := by rw [← hXn_eq]; exact mul_le_mul_of_nonneg_left' hxM (le_of_lt' hB)
  have hL2n_le : L2n ≤ M * B * Lmax := by
    show z1 * (B * L1) ≤ M * B * Lmax
    rw [← mul_assoc' z1 B L1]
    exact le_trans' (mul_le_mul_of_nonneg_right' (mul_le_mul_of_nonneg_right' hz1M (le_of_lt' hB)) (le_of_lt' hL1_pos))
      (mul_le_mul_of_nonneg_left' hL1_le (mul_nonneg' (le_of_lt' hM) (le_of_lt' hB)))
  have hN2_le : N2 ≤ N2max := by
    have h1 : 1 + B * z1 ≤ 1 + B * M := add_le_add_left' (mul_le_mul_of_nonneg_left' hz1M (le_of_lt' hB)) 1
    have h2 : B * Xn ≤ B * (B * M) := mul_le_mul_of_nonneg_left' hXn_le (le_of_lt' hB)
    exact add_le_add'
      (le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' (mul_pos' hB hXn_pos)))
        (mul_le_mul_of_nonneg_left' h2 (le_of_lt' (add_pos' zero_lt_one' (mul_pos' hB hM)))))
      (mul_le_mul_of_nonneg_left' hL2n_le (le_of_lt' hB))
  have hD2_le : D2 ≤ D2max := by
    have h1 : Xn * Xn ≤ (B * M) * (B * M) :=
      le_trans' (mul_le_mul_of_nonneg_right' hXn_le (le_of_lt' hXn_pos))
        (mul_le_mul_of_nonneg_left' hXn_le (le_of_lt' (mul_pos' hB hM)))
    exact add_le_add' (mul_le_mul_of_nonneg_left' h1 (le_of_lt' hC)) (mul_le_mul_of_nonneg_left' hL2n_le (le_of_lt' hB))
  have hDen_le : Den ≤ Kden := by
    have h1 : (C * C) * z1 ≤ (C * C) * M := mul_le_mul_of_nonneg_left' hz1M (le_of_lt' (mul_pos' hC hC))
    have h2 : (C * C) * z1 * y ≤ (C * C) * M * M :=
      le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hy))
        (mul_le_mul_of_nonneg_left' hyM (le_of_lt' (mul_pos' (mul_pos' hC hC) hM)))
    have hXn2 : Xn * Xn ≤ (B * M) * (B * M) :=
      le_trans' (mul_le_mul_of_nonneg_right' hXn_le (le_of_lt' hXn_pos))
        (mul_le_mul_of_nonneg_left' hXn_le (le_of_lt' (mul_pos' hB hM)))
    have h3 : (C * C) * z1 * y * (Xn * Xn) ≤ (C * C) * M * M * ((B * M) * (B * M)) :=
      le_trans' (mul_le_mul_of_nonneg_right' h2 (le_of_lt' (mul_pos' hXn_pos hXn_pos)))
        (mul_le_mul_of_nonneg_left' hXn2 (le_of_lt' (mul_pos' (mul_pos' (mul_pos' hC hC) hM) hM)))
    have h4 : (C * C) * z1 * y * (Xn * Xn) * N2 ≤ (C * C) * M * M * ((B * M) * (B * M)) * N2max :=
      le_trans' (mul_le_mul_of_nonneg_right' h3 (le_of_lt' hN2_pos))
        (mul_le_mul_of_nonneg_left' hN2_le (le_of_lt' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hC hC) hM) hM) (mul_pos' (mul_pos' hB hM) (mul_pos' hB hM)))))
    exact le_trans' (mul_le_mul_of_nonneg_right' h4 (le_of_lt' hD2_pos))
      (mul_le_mul_of_nonneg_left' hD2_le (le_of_lt' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hC hC) hM) hM) (mul_pos' (mul_pos' hB hM) (mul_pos' hB hM))) (lt_of_lt_of_le' hN2_pos hN2_le))))
  -- Conclude!
  have h1 : Lmin * ((B * B) * (B * B)) / Kden * (u * u) ≤ L1 * (T2 - T1) / Den := by
    have hnum_le : Lmin * ((B * B) * (B * B)) * (u * u) ≤ L1 * (T2 - T1) := by
      have ha := mul_le_mul_of_nonneg_left' hT_ge (le_of_lt' hL1_pos)
      have hb := mul_le_mul_of_nonneg_right' hL1_ge (mul_nonneg' (le_of_lt' (mul_pos' (mul_pos' hB hB) (mul_pos' hB hB))) (sq_nonneg' u))
      rw [mul_assoc' Lmin]
      exact le_trans' hb ha
    rw [div_mul_eq_mul_div']
    exact le_trans' (div_le_div_of_nonneg_right' hnum_le (lt_of_lt_of_le' hDen_pos hDen_le))
      (div_le_div_of_nonneg_left' (le_trans' (mul_nonneg' (mul_nonneg' (le_of_lt' hLmin_pos) (le_of_lt' (mul_pos' (mul_pos' hB hB) (mul_pos' hB hB)))) (sq_nonneg' u)) hnum_le) hDen_pos hDen_le)
  have hVge : Vlyness r s x y - Vlyness r s z2' z1 ≤ Vlyness r s x y - Vlyness r s z2 z1 :=
    add_le_add_left' (neg_le_neg' hVmono) (Vlyness r s x y)
  rw [← hV_id] at h1
  exact le_trans' h1 hVge

theorem Vlyness_two_step_sub2 {B d' e' g' x y m : R}
    (hchk_2ii : ok4 p_2ii = true)
    (hB : 0 < B) (hd' : 0 ≤ d') (he' : 0 ≤ e') (hg' : 0 ≤ g') (hdeg : 0 < d' + e' + g')
    (hm : 0 < m) (hmx : m ≤ x) (hmy : m ≤ y)
    (hy_z1 : y < (1 + B * x + (d' + e' * x + g' * y)) / ((1 + B) * y + (d' + e' * x + g' * y)))
    (hz1_1 : (1 + B * x + (d' + e' * x + g' * y)) / ((1 + B) * y + (d' + e' * x + g' * y)) < 1) :
    let C := 1 + B
    let r := B / C
    let s := 1 / B
    let L1 := d' + e' * x + g' * y
    let z1 := (1 + B * x + L1) / (C * y + L1)
    let L2 := d' + e' * z1 + g' * x
    let z2 := (1 + B * z1 + L2) / (C * x + L2)
    let Lmin := d' + (e' + g') * minR m 1
    let Lmax := d' + e' + g'
    let im := 1 / m
    let im2 := im * im
    let im3 := im2 * im
    let im4 := im2 * im2
    let N2max := im4 + B * im3 + Lmax * im2
    let D2max := C * im + Lmax * im2
    let Kden := C * im2 * N2max * D2max * (B * B)
    (Lmin / Kden) * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1))) ≤
      Vlyness r s x y - Vlyness r s z2 z1 := by
  intro C r s L1 z1 L2 z2 Lmin Lmax im im2 im3 im4 N2max D2max Kden
  have hC : 0 < C := add_pos' zero_lt_one' hB
  have hx : 0 < x := lt_of_lt_of_le' hm hmx
  have hy : 0 < y := lt_of_lt_of_le' hm hmy
  have hz1 : 0 < z1 := lt_trans' hy hy_z1
  have hy1 : y < 1 := lt_trans' hy_z1 hz1_1
  have hmz1 : m ≤ z1 := le_of_lt' (lt_of_le_of_lt' hmy hy_z1)
  have h1mz1 : 0 < 1 - z1 := sub_pos_of_lt' hz1_1
  have hLmin_pos : 0 < Lmin := by
    have hm1 : 0 < minR m 1 := lt_min' hm zero_lt_one'
    cases lt_or_ge' 0 d' with
    | inl hd_pos => exact add_pos_of_pos_of_nonneg' hd_pos (mul_nonneg' (add_nonneg' he' hg') (le_of_lt' hm1))
    | inr hd0 =>
      have hd_eq : d' = 0 := le_antisymm' hd0 hd'
      have heg_pos : 0 < e' + g' := by rw [hd_eq, zero_add'] at hdeg; exact hdeg
      exact add_pos_of_nonneg_of_pos' hd' (mul_pos' heg_pos hm1)
  have hL1_ge : Lmin ≤ L1 := by
    have h1 : (e' + g') * minR m 1 ≤ e' * x + g' * y := by
      rw [right_distrib']
      exact add_le_add' (mul_le_mul_of_nonneg_left' (le_trans' (min_le_left' m 1) hmx) he')
        (mul_le_mul_of_nonneg_left' (le_trans' (min_le_left' m 1) hmy) hg')
    show d' + (e' + g') * minR m 1 ≤ d' + e' * x + g' * y
    rw [add_assoc' d' (e' * x) (g' * y)]
    exact add_le_add_left' h1 d'
  have hL1_pos : 0 < L1 := lt_of_lt_of_le' hLmin_pos hL1_ge
  have hden1 : 0 < C * y + L1 := add_pos' (mul_pos' hC hy) hL1_pos
  have hmul1 : z1 * (C * y + L1) = 1 + B * x + L1 := div_mul_cancel' (ne_of_gt' hden1)
  -- Key identity: B * (y * z1 - x) = (1 - y * z1) + L1 * (1 - z1) > 1 - z1 > 0
  have hyz1_lt_z1 : y * z1 < z1 := by
    have h := mul_lt_mul_of_pos_right' hy1 hz1; rw [one_mul'] at h; exact h
  have hyz1_lt1 : y * z1 < 1 := lt_trans' hyz1_lt_z1 hz1_1
  have hByz1_x : B * (y * z1 - x) = (1 - y * z1) + L1 * (1 - z1) := by
    have h1 : B * x = z1 * (C * y + L1) - 1 - L1 := by
      have h := congrArg (fun t => t - 1 - L1) hmul1.symm
      have hL : 1 + B * x + L1 - 1 - L1 = B * x := by
        let pL := sSub (sSub (sAdd (sAdd pC1 pV0) pV1) pC1) pV1
        have hchk : sSub pL pV0 = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := B * x) (x1 := L1) (x2 := 0) (x3 := 0) (x4 := 0) hchk
        simp only [pL, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
      rw [hL] at h; exact h
    rw [mul_sub', h1]
    show B * (y * z1) - (z1 * ((1 + B) * y + L1) - 1 - L1) = (1 - y * z1) + L1 * (1 - z1)
    let pL := sSub (sMul pV0 (sMul pV1 pV2)) (sSub (sSub (sMul pV2 (sAdd (sMul (sAdd pC1 pV0) pV1) pV3)) pC1) pV3)
    let pR := sAdd (sSub pC1 (sMul pV1 pV2)) (sMul pV3 (sSub pC1 pV2))
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := B) (x1 := y) (x2 := z1) (x3 := L1) (x4 := 0) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
    exact hev
  have hyz1_gt_x : x < y * z1 := by
    have hpos : 0 < B * (y * z1 - x) := by
      rw [hByz1_x]; exact add_pos' (sub_pos_of_lt' hyz1_lt1) (mul_pos' hL1_pos h1mz1)
    have h1 := mul_lt_mul_of_pos_left' hpos (inv_pos' hB)
    rw [mul_zero', ← mul_assoc', inv_mul_cancel' (ne_of_gt' hB), one_mul'] at h1
    exact lt_of_sub_pos' h1
  have hx_lt_z1 : x < z1 := lt_trans' hyz1_gt_x hyz1_lt_z1
  have hx1 : x < 1 := lt_trans' hx_lt_z1 hz1_1
  have hL1_le : L1 ≤ Lmax := by
    have h1 : e' * x ≤ e' := by have h := mul_le_mul_of_nonneg_left' (le_of_lt' hx1) he'; rw [mul_one'] at h; exact h
    have h2 : g' * y ≤ g' := by have h := mul_le_mul_of_nonneg_left' (le_of_lt' hy1) hg'; rw [mul_one'] at h; exact h
    exact add_le_add' (add_le_add_left' h1 d') h2
  -- Define P = 1/z1, Q = 1/y, R = y*z1/x, u = P-1, v = Q-P, q = R-1
  let P := 1 / z1
  let Q := 1 / y
  let Rv := (y * z1) / x
  let u := P - 1
  let v := Q - P
  let q := Rv - 1
  have hP_pos : 0 < P := div_pos' zero_lt_one' hz1
  have hQ_pos : 0 < Q := div_pos' zero_lt_one' hy
  have hR_pos : 0 < Rv := div_pos' (mul_pos' hy hz1) hx
  have hP_gt1 : 1 < P := by apply (lt_div_iff' hz1).mpr; rw [one_mul']; exact hz1_1
  have hQ_gtP : P < Q := by
    apply (div_lt_iff' hz1).mpr
    have h1 : (1 / y) * z1 = z1 / y := by rw [div_mul_eq_mul_div', one_mul']
    rw [h1]; apply (lt_div_iff' hy).mpr; rw [one_mul']; exact hy_z1
  have hR_gt1 : 1 < Rv := by apply (lt_div_iff' hx).mpr; rw [one_mul']; exact hyz1_gt_x
  have hu : 0 < u := sub_pos_of_lt' hP_gt1
  have hv : 0 < v := sub_pos_of_lt' hQ_gtP
  have hq : 0 < q := sub_pos_of_lt' hR_gt1
  have hP_eq : 1 + u = P := by show 1 + (P - 1) = P; rw [sub_def', add_comm' P (-1), ← add_assoc', add_right_neg', zero_add']
  have hQ_eq : P + v = Q := by show P + (Q - P) = Q; rw [sub_def', add_comm' Q (-P), ← add_assoc', add_right_neg', zero_add']
  have hR_eq : 1 + q = Rv := by show 1 + (Rv - 1) = Rv; rw [sub_def', add_comm' Rv (-1), ← add_assoc', add_right_neg', zero_add']
  have hz1_P : z1 * P = 1 := mul_div_cancel' (ne_of_gt' hz1)
  have hy_Q : y * Q = 1 := mul_div_cancel' (ne_of_gt' hy)
  have hx_PQR : x * (P * Q * Rv) = 1 := by
    have h1 : x * Rv = y * z1 := mul_div_cancel' (ne_of_gt' hx)
    have h2 : x * (P * Q * Rv) = (z1 * P) * (y * Q) := by
      have hre : x * (P * Q * Rv) = (x * Rv) * (P * Q) := by
        rw [mul_comm' (P * Q) Rv, ← mul_assoc' x Rv (P * Q)]
      rw [hre, h1]
      let pL := sMul (sMul pV0 pV1) (sMul pV2 pV3)
      let pR := sMul (sMul pV1 pV2) (sMul pV0 pV3)
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := y) (x1 := z1) (x2 := P) (x3 := Q) (x4 := 0) hchk
      simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
      exact hev
    rw [h2, hz1_P, hy_Q, one_mul']
  -- Lower bounds: 1 - z1 <= u and (1 - z1) / B <= q
  have h1mz1_le_u : 1 - z1 ≤ u := by
    have h1 : u = (1 - z1) / z1 := by
      show 1 / z1 - 1 = (1 - z1) / z1
      rw [sub_div', div_self' (ne_of_gt' hz1)]
    rw [h1]; apply (le_div_iff' hz1).mpr
    have h2 := mul_le_mul_of_nonneg_left' (le_of_lt' hz1_1) (le_of_lt' h1mz1)
    rw [mul_one'] at h2; exact h2
  have h1mz1B_le_q : (1 - z1) / B ≤ q := by
    have h1 : q = (y * z1 - x) / x := by
      show (y * z1) / x - 1 = (y * z1 - x) / x
      rw [sub_div', div_self' (ne_of_gt' hx)]
    have h2 : 1 - z1 ≤ B * (y * z1 - x) := by
      rw [hByz1_x]
      have ha : 1 - z1 < 1 - y * z1 := by
        apply lt_of_sub_pos'
        have hd : (1 - y * z1) - (1 - z1) = z1 - y * z1 := by
          let pL := sSub (sSub pC1 pV0) (sSub pC1 pV1)
          let pR := sSub pV1 pV0
          have hchk : sSub pL pR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := y * z1) (x1 := z1) (x2 := 0) (x3 := 0) (x4 := 0) hchk
          simp only [pL, pR, eval_sSub, eval_pC1, eval_pV0, eval_pV1] at hev; exact hev
        rw [hd]; exact sub_pos_of_lt' hyz1_lt_z1
      have hb := add_le_add_left' (le_of_lt' (mul_pos' hL1_pos h1mz1)) (1 - y * z1)
      rw [add_zero'] at hb; exact le_trans' (le_of_lt' ha) hb
    have h3 : (1 - z1) / B ≤ y * z1 - x := by
      apply (div_le_iff' hB).mpr; rw [mul_comm']; exact h2
    rw [h1]; apply (le_div_iff' hx).mpr
    have h4 := mul_le_mul_of_nonneg_left' (le_of_lt' hx1) (le_of_lt' (div_pos' h1mz1 hB))
    rw [mul_one'] at h4; exact le_trans' h4 h3
  -- Monotonicity in L2: L2' = L1 / (P * Rv) <= L2 and C * x < 1 + B * z1
  have hCx_lt : C * x < 1 + B * z1 := by
    have h1 : C * x < C * z1 := mul_lt_mul_of_pos_left' hx_lt_z1 hC
    have h2 : C * z1 < 1 + B * z1 := by
      show (1 + B) * z1 < 1 + B * z1
      rw [right_distrib', one_mul']; exact add_lt_add_right' hz1_1 (B * z1)
    exact lt_trans' h1 h2
  let L2' := L1 / (P * Rv)
  have hPR_gt1 : 1 < P * Rv := by
    have h := mul_lt_mul_of_pos_right' hP_gt1 hR_pos; rw [one_mul'] at h; exact lt_trans' hR_gt1 h
  have hPR_pos : 0 < P * Rv := mul_pos' hP_pos hR_pos
  have hL2'_pos : 0 < L2' := div_pos' hL1_pos hPR_pos
  have hL2'_le : L2' ≤ L2 := by
    show (d' + e' * x + g' * y) / (P * Rv) ≤ d' + e' * z1 + g' * x
    rw [add_div', add_div']
    have t1 : d' / (P * Rv) ≤ d' := by
      apply (div_le_iff' hPR_pos).mpr
      have h := mul_le_mul_of_nonneg_left' (le_of_lt' hPR_gt1) hd'; rw [mul_one'] at h; exact h
    have t2 : (e' * x) / (P * Rv) ≤ e' * z1 := by
      apply (div_le_iff' hPR_pos).mpr
      have h1 : e' * x ≤ e' * z1 := mul_le_mul_of_nonneg_left' (le_of_lt' hx_lt_z1) he'
      have h2 := mul_le_mul_of_nonneg_left' (le_of_lt' hPR_gt1) (mul_nonneg' he' (le_of_lt' hz1))
      rw [mul_one'] at h2; exact le_trans' h1 h2
    have t3 : (g' * y) / (P * Rv) = g' * x := by
      have h1 : y = x * (P * Rv) := by
        have h2 := congrArg (· * y) hx_PQR
        change x * (P * Q * Rv) * y = 1 * y at h2
        rw [one_mul'] at h2
        have hre : x * (P * Q * Rv) * y = x * (P * Rv) * (y * Q) := by
          let pL := sMul (sMul pV0 (sMul (sMul pV1 pV2) pV3)) pV4
          let pR := sMul (sMul pV0 (sMul pV1 pV3)) (sMul pV4 pV2)
          have hchk : sSub pL pR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := P) (x2 := Q) (x3 := Rv) (x4 := y) hchk
          simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
        rw [hre, hy_Q, mul_one'] at h2; exact h2.symm
      rw [h1, ← mul_assoc' g' x (P * Rv), mul_div_cancel_right' (ne_of_gt' hPR_pos)]
    rw [t3]; exact add_le_add' (add_le_add' t1 t2) (le_refl' (g' * x))
  let z2' := (1 + B * z1 + L2') / (C * x + L2')
  have hVmono : Vlyness r s z2 z1 ≤ Vlyness r s z2' z1 :=
    Vlyness_mono_lambda hB hz1 hx hL2'_pos hL2'_le (Or.inr ⟨hz1_1, hCx_lt⟩)
  -- Express B = Bn / q, C = Cn / q, z2' = N2 / D2
  let PQR := P * Q * Rv
  let QR := Q * Rv
  let QPm1 := ((1 + 1) * u + u * u) + (v + u * v)
  let Bn := Rv * QPm1 + QR * (u * L1)
  let Cn := q + Bn
  let L1qQ := L1 * (q * Q)
  let N2 := (q * PQR + Bn * QR) + L1qQ
  let D2 := Cn + L1qQ
  have hQPm1_eq : QPm1 = P * Q - 1 := by
    show ((1 + 1) * u + u * u) + (v + u * v) = P * Q - 1
    rw [← hQ_eq, ← hP_eq]
    let pL := sAdd (sAdd (sMul pC2 pV0) (sMul pV0 pV0)) (sAdd pV1 (sMul pV0 pV1))
    let pR := sSub (sMul (sAdd pC1 pV0) (sAdd (sAdd pC1 pV0) pV1)) pC1
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := u) (x1 := v) (x2 := 0) (x3 := 0) (x4 := 0) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC2, eval_pV0, eval_pV1] at hev; exact hev
  have hBn_eq : B * q = Bn := by
    have hmul := congrArg (· * PQR) hByz1_x
    change B * (y * z1 - x) * PQR = ((1 - y * z1) + L1 * (1 - z1)) * PQR at hmul
    have hL : B * (y * z1 - x) * PQR = B * q := by
      have h1 : (y * z1 - x) * PQR = q := by
        rw [sub_mul', hx_PQR]
        have h2 : y * z1 * PQR = Rv := by
          have hre : y * z1 * (P * Q * Rv) = (z1 * P) * (y * Q) * Rv := by
            let pL := sMul (sMul pV0 pV1) (sMul (sMul pV2 pV3) pV4)
            let pR := sMul (sMul (sMul pV1 pV2) (sMul pV0 pV3)) pV4
            have hchk : sSub pL pR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := y) (x1 := z1) (x2 := P) (x3 := Q) (x4 := Rv) hchk
            simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
          rw [hre, hz1_P, hy_Q, one_mul', one_mul']
        rw [h2]
      rw [mul_assoc' B (y * z1 - x) PQR, h1]
    have hR : ((1 - y * z1) + L1 * (1 - z1)) * PQR = Bn := by
      rw [right_distrib']
      have h1 : (1 - y * z1) * PQR = Rv * QPm1 := by
        rw [hQPm1_eq, sub_mul', one_mul']
        have h2 : y * z1 * PQR = Rv := by
          have hre : y * z1 * (P * Q * Rv) = (z1 * P) * (y * Q) * Rv := by
            let pL := sMul (sMul pV0 pV1) (sMul (sMul pV2 pV3) pV4)
            let pR := sMul (sMul (sMul pV1 pV2) (sMul pV0 pV3)) pV4
            have hchk : sSub pL pR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := y) (x1 := z1) (x2 := P) (x3 := Q) (x4 := Rv) hchk
            simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
          rw [hre, hz1_P, hy_Q, one_mul', one_mul']
        rw [h2, mul_sub', mul_one', mul_comm' Rv (P * Q)]
      have h2 : L1 * (1 - z1) * PQR = QR * (u * L1) := by
        have h2a : (1 - z1) * P = u := by
          rw [sub_mul', one_mul', hz1_P]
        have hre : L1 * (1 - z1) * (P * Q * Rv) = (Q * Rv) * (((1 - z1) * P) * L1) := by
          let pL := sMul (sMul pV0 pV1) (sMul (sMul pV2 pV3) pV4)
          let pR := sMul (sMul pV3 pV4) (sMul (sMul pV1 pV2) pV0)
          have hchk : sSub pL pR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := L1) (x1 := 1 - z1) (x2 := P) (x3 := Q) (x4 := Rv) hchk
          simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
        rw [hre, h2a]
      rw [h1, h2]
    rw [hL, hR] at hmul; exact hmul
  have hCn_eq : C * q = Cn := by
    show (1 + B) * q = q + Bn
    rw [right_distrib', one_mul', hBn_eq]
  have hBn_pos : 0 < Bn := by rw [← hBn_eq]; exact mul_pos' hB hq
  have hCn_pos : 0 < Cn := by rw [← hCn_eq]; exact mul_pos' hC hq
  have hPQR_pos : 0 < PQR := mul_pos' (mul_pos' hP_pos hQ_pos) hR_pos
  have hQR_pos : 0 < QR := mul_pos' hQ_pos hR_pos
  have hN2_pos : 0 < N2 := add_pos' (add_pos' (mul_pos' hq hPQR_pos) (mul_pos' hBn_pos hQR_pos)) (mul_pos' hL1_pos (mul_pos' hq hQ_pos))
  have hD2_pos : 0 < D2 := add_pos' hCn_pos (mul_pos' hL1_pos (mul_pos' hq hQ_pos))
  have hz2'_eq : z2' = N2 / D2 := by
    have hqPQR : q * PQR ≠ 0 := ne_of_gt' (mul_pos' hq hPQR_pos)
    have h1 : (1 + B * z1 + L2') * (q * PQR) = N2 := by
      rw [right_distrib', right_distrib', one_mul']
      have ha : B * z1 * (q * PQR) = Bn * QR := by
        have hre : B * z1 * (q * (P * Q * Rv)) = (B * q) * (Q * Rv) * (z1 * P) := by
          let pL := sMul (sMul pV0 pV1) (sMul pV2 (sMul (sMul pV3 pV4) pV0))
          -- Direct 5-var in (B, z1, q, P, Q*Rv)
          let rL := sMul (sMul pV0 pV1) (sMul pV2 (sMul pV3 pV4))
          let rR := sMul (sMul (sMul pV0 pV2) pV4) (sMul pV1 pV3)
          have hchk : sSub rL rR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := B) (x1 := z1) (x2 := q) (x3 := P) (x4 := Q * Rv) hchk
          simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
          rw [mul_assoc' P Q Rv]; exact hev
        rw [hre, hBn_eq, hz1_P, mul_one']
      have hb : L2' * (q * PQR) = L1qQ := by
        show (L1 / (P * Rv)) * (q * (P * Q * Rv)) = L1 * (q * Q)
        have hre : q * (P * Q * Rv) = (P * Rv) * (q * Q) := by
          let rL := sMul pV0 (sMul (sMul pV1 pV2) pV3)
          let rR := sMul (sMul pV1 pV3) (sMul pV0 pV2)
          have hchk : sSub rL rR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := q) (x1 := P) (x2 := Q) (x3 := Rv) (x4 := 0) hchk
          simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
        rw [hre, ← mul_assoc', div_mul_cancel' (ne_of_gt' hPR_pos)]
      rw [ha, hb]
    have h2 : (C * x + L2') * (q * PQR) = D2 := by
      rw [right_distrib']
      have ha : C * x * (q * PQR) = Cn := by
        rw [swap4' C x q PQR, hCn_eq, hx_PQR, mul_one']
      have hb : L2' * (q * PQR) = L1qQ := by
        show (L1 / (P * Rv)) * (q * (P * Q * Rv)) = L1 * (q * Q)
        have hre : q * (P * Q * Rv) = (P * Rv) * (q * Q) := by
          let rL := sMul pV0 (sMul (sMul pV1 pV2) pV3)
          let rR := sMul (sMul pV1 pV3) (sMul pV0 pV2)
          have hchk : sSub rL rR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := q) (x1 := P) (x2 := Q) (x3 := Rv) (x4 := 0) hchk
          simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
        rw [hre, ← mul_assoc', div_mul_cancel' (ne_of_gt' hPR_pos)]
      rw [ha, hb]
    have hden' : C * x + L2' ≠ 0 := ne_of_gt' (add_pos' (mul_pos' hC hx) hL2'_pos)
    have h3 : z2' * D2 = N2 := by rw [← h2, ← mul_assoc', div_mul_cancel' hden', h1]
    have h4 := congrArg (· / D2) h3
    change z2' * D2 / D2 = N2 / D2 at h4
    rw [mul_div_cancel_right' (ne_of_gt' hD2_pos)] at h4; exact h4
  -- Evaluate V(x,y) - V(z2', z1) >= L1 * q * (Cn + P * Bn) * (T2 - T1) / (Cn * Cn * P * Rv * N2 * D2)
  let T1 := Q * ((Rv * Rv) * ((u * v) * (N2 * D2)))
  let T2 := (N2 - D2) * (N2 * PQR - D2)
  let Den := (Cn * Cn) * P * Rv * N2 * D2
  have hDen_pos : 0 < Den :=
    mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hCn_pos hCn_pos) hP_pos) hR_pos) hN2_pos) hD2_pos
  have hsplit : Vlyness r s x y - Vlyness r s z2' z1 =
      (Vlyness r s x y - Vlyness r s z1 x) + (Vlyness r s z1 x - Vlyness r s z2' z1) := by
    rw [sub_def', sub_def', sub_def', add_assoc', ← add_assoc' (-Vlyness r s z1 x) (Vlyness r s z1 x),
        add_left_neg', zero_add']
  -- Term 2 exact: V(z1, x) - V(z2', z1) = L1 * q * (Cn + P * Bn) * T2 / Den
  have hterm2 : Vlyness r s z1 x - Vlyness r s z2' z1 = L1 * q * (Cn + P * Bn) * T2 / Den := by
    rw [Vlyness_step_eq hB hL2'_pos hz1 hx]
    have hden2' : C * z1 * x * z2' ≠ 0 :=
      ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hC hz1) hx) (by rw [hz2'_eq]; exact div_pos' hN2_pos hD2_pos))
    have hmul : L2' * (z1 + r) * (z2' - 1) * (z2' - x) / (C * z1 * x * z2') * Den =
        L1 * q * (Cn + P * Bn) * T2 := by
      -- Notice Den = (C * z1 * x * z2') * (P * Rv * Cn * P * D2 * (PQR * D2) * q) -- wait check factor!
      -- C * z1 * x * z2' = (Cn / q) * (1/P) * (1/PQR) * (N2/D2) = Cn * N2 / (q * P * PQR * D2)
      -- So Den / (C * z1 * x * z2') = (Cn * P * Rv * D2) * (q * P * PQR * D2) = (P * Rv) * (Cn * P) * D2 * (PQR * D2) * q!
      have hDen_fac : Den = (C * z1 * x * z2') * ((P * Rv) * (Cn * P) * D2 * (PQR * D2) * q) := by
        rw [hz2'_eq]
        have h1 : C * z1 * x * (N2 / D2) * ((P * Rv) * (Cn * P) * D2 * (PQR * D2) * q) =
            (C * q) * (z1 * P) * (x * PQR) * ((N2 / D2) * D2) * (Cn * P * Rv * D2) := by
          -- Step by step using sSub on 5 vars twice
          have ha : (P * Rv) * (Cn * P) * D2 * (PQR * D2) * q = (q * P * PQR * D2) * (Cn * P * Rv * D2) := by
            let rL := sMul (sMul (sMul (sMul (sMul pV0 pV1) (sMul pV2 pV0)) pV3) (sMul pV4 pV3)) pV0
            -- Separate q first
            have h1a : (P * Rv) * (Cn * P) * D2 * (PQR * D2) = (P * PQR * D2) * (Cn * P * Rv * D2) := by
              let sL := sMul (sMul (sMul (sMul pV0 pV1) (sMul pV2 pV0)) pV3) (sMul pV4 pV3)
              let sR := sMul (sMul (sMul pV0 pV4) pV3) (sMul (sMul (sMul pV2 pV0) pV1) pV3)
              have hchk : sSub sL sR = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := P) (x1 := Rv) (x2 := Cn) (x3 := D2) (x4 := PQR) hchk
              simp only [sL, sR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
            rw [h1a, mul_comm' ((P * PQR * D2) * (Cn * P * Rv * D2)) q,
                ← mul_assoc' q (P * PQR * D2) (Cn * P * Rv * D2),
                ← mul_assoc' q (P * PQR) D2, ← mul_assoc' q P PQR]
          rw [ha, ← mul_assoc' (C * z1 * x * (N2 / D2)) (q * P * PQR * D2) (Cn * P * Rv * D2)]
          congr 1
          rw [mul_assoc' (C * z1) x (N2 / D2), mul_assoc' (q * P) PQR D2,
              swap4' (C * z1) (x * (N2 / D2)) (q * P) (PQR * D2),
              swap4' C z1 q P, swap4' x (N2 / D2) PQR D2, ← mul_assoc' ((C * q) * (z1 * P))]
        rw [h1, hCn_eq, hz1_P, hx_PQR, div_mul_cancel' (ne_of_gt' hD2_pos), mul_one', mul_one']
        show (Cn * Cn) * P * Rv * N2 * D2 = Cn * N2 * (Cn * P * Rv * D2)
        let rL := sMul (sMul (sMul (sMul (sMul pV0 pV0) pV1) pV2) pV3) pV4
        let rR := sMul (sMul pV0 pV3) (sMul (sMul (sMul pV0 pV1) pV2) pV4)
        have hchk : sSub rL rR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := Cn) (x1 := P) (x2 := Rv) (x3 := N2) (x4 := D2) hchk
        simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
      rw [hDen_fac, ← mul_assoc', div_mul_cancel' hden2']
      have hf1 : L2' * (P * Rv) = L1 := div_mul_cancel' (ne_of_gt' hPR_pos)
      have hf2 : (z1 + r) * (Cn * P) = Cn + P * Bn := by
        show (z1 + B / C) * (Cn * P) = Cn + P * Bn
        rw [right_distrib']
        have ha : z1 * (Cn * P) = Cn := by rw [mul_comm' Cn P, ← mul_assoc', hz1_P, one_mul']
        have hb : (B / C) * (Cn * P) = P * Bn := by
          rw [← hCn_eq, mul_assoc' C q P, ← mul_assoc' (B / C) C (q * P), div_mul_cancel' (ne_of_gt' hC),
              ← mul_assoc' B q P, hBn_eq, mul_comm']
        rw [ha, hb]
      have hf3 : (z2' - 1) * D2 = N2 - D2 := by
        rw [hz2'_eq, sub_mul', div_mul_cancel' (ne_of_gt' hD2_pos), one_mul']
      have hf4 : (z2' - x) * (PQR * D2) = N2 * PQR - D2 := by
        rw [hz2'_eq, sub_mul', mul_comm' PQR D2, ← mul_assoc' (N2 / D2) D2 PQR,
            div_mul_cancel' (ne_of_gt' hD2_pos), mul_comm' D2 PQR, ← mul_assoc' x PQR D2, hx_PQR, one_mul']
      have hpair : L2' * (z1 + r) * (z2' - 1) * (z2' - x) * ((P * Rv) * (Cn * P) * D2 * (PQR * D2) * q) =
          (L2' * (P * Rv)) * ((z1 + r) * (Cn * P)) * ((z2' - 1) * D2) * ((z2' - x) * (PQR * D2)) * q := by
        rw [← mul_assoc' (L2' * (z1 + r) * (z2' - 1) * (z2' - x)) ((P * Rv) * (Cn * P) * D2 * (PQR * D2)) q]
        congr 1
        rw [mul_assoc' (L2' * (z1 + r)) (z2' - 1) (z2' - x),
            mul_assoc' ((P * Rv) * (Cn * P)) D2 (PQR * D2),
            swap4' (L2' * (z1 + r)) ((z2' - 1) * (z2' - x)) ((P * Rv) * (Cn * P)) (D2 * (PQR * D2)),
            swap4' L2' (z1 + r) (P * Rv) (Cn * P), swap4' (z2' - 1) (z2' - x) D2 (PQR * D2),
            ← mul_assoc' ((L2' * (P * Rv)) * ((z1 + r) * (Cn * P)))]
      rw [hpair, hf1, hf2, hf3, hf4]
      show L1 * (Cn + P * Bn) * (N2 - D2) * (N2 * PQR - D2) * q = L1 * q * (Cn + P * Bn) * ((N2 - D2) * (N2 * PQR - D2))
      let rL := sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4
      let rR := sMul (sMul (sMul pV0 pV4) pV1) (sMul pV2 pV3)
      have hchk : sSub rL rR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := L1) (x1 := Cn + P * Bn) (x2 := N2 - D2) (x3 := N2 * PQR - D2) (x4 := q) hchk
      simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
    have hdiv := congrArg (· / Den) hmul
    change _ * Den / Den = _ at hdiv
    rw [mul_div_cancel_right' (ne_of_gt' hDen_pos)] at hdiv; exact hdiv
  -- Term 1 bound: -(L1 * q * (Cn + P * Bn) * T1) / Den <= V(x, y) - V(z1, x)
  have hterm1 : -(L1 * q * (Cn + P * Bn) * T1) / Den ≤ Vlyness r s x y - Vlyness r s z1 x := by
    rw [Vlyness_step_eq hB hL1_pos hx hy]
    have hden1' : C * x * y * z1 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hC hx) hy) hz1)
    -- Exact formula for V(x,y) - V(z1,x) = -(L1 * q * (Cn + PQR * Bn) * (Rv * u * v * N2 * D2)) / Den
    have hexact : L1 * (x + r) * (z1 - 1) * (z1 - y) / (C * x * y * z1) =
        -(L1 * q * (Cn + PQR * Bn) * (Rv * (u * v) * (N2 * D2))) / Den := by
      have hmul : L1 * (x + r) * (z1 - 1) * (z1 - y) / (C * x * y * z1) * Den =
          -(L1 * q * (Cn + PQR * Bn) * (Rv * (u * v) * (N2 * D2))) := by
        -- Den = (C * x * y * z1) * ((Cn * PQR) * P * (P * Q) * (Rv * (N2 * D2)) * q)
        have hDen_fac : Den = (C * x * y * z1) * ((Cn * PQR) * P * (P * Q) * (Rv * (N2 * D2)) * q) := by
          have h1 : (C * x * y * z1) * ((Cn * PQR) * P * (P * Q) * (Rv * (N2 * D2)) * q) =
              (C * q) * (x * PQR) * (y * Q) * (z1 * P) * (Cn * P * Rv * (N2 * D2)) := by
            have ha : (Cn * PQR) * P * (P * Q) * (Rv * (N2 * D2)) * q =
                (q * PQR * Q * P) * (Cn * P * Rv * (N2 * D2)) := by
              have h1a : (Cn * PQR) * P * (P * Q) * (Rv * (N2 * D2)) =
                  (PQR * Q * P) * (Cn * P * Rv * (N2 * D2)) := by
                let sL := sMul (sMul (sMul (sMul pV0 pV1) pV2) (sMul pV2 pV3)) pV4
                let sR := sMul (sMul (sMul pV1 pV3) pV2) (sMul (sMul pV0 pV2) pV4)
                have hchk : sSub sL sR = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := Cn) (x1 := PQR) (x2 := P) (x3 := Q) (x4 := Rv * (N2 * D2)) hchk
                simp only [sL, sR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
                rw [← mul_assoc' (Cn * P) Rv (N2 * D2)] at hev; exact hev
              rw [h1a, mul_comm' ((PQR * Q * P) * (Cn * P * Rv * (N2 * D2))) q,
                  ← mul_assoc' q (PQR * Q * P), ← mul_assoc' q (PQR * Q) P, ← mul_assoc' q PQR Q]
            rw [ha, ← mul_assoc' (C * x * y * z1) (q * PQR * Q * P) (Cn * P * Rv * (N2 * D2))]
            congr 1
            rw [mul_assoc' (C * x) y z1, mul_assoc' (q * PQR) Q P,
                swap4' (C * x) (y * z1) (q * PQR) (Q * P),
                swap4' C x q PQR, swap4' y z1 Q P, ← mul_assoc' ((C * q) * (x * PQR))]
          rw [h1, hCn_eq, hx_PQR, hy_Q, hz1_P, mul_one', mul_one', mul_one']
          show (Cn * Cn) * P * Rv * N2 * D2 = Cn * (Cn * P * Rv * (N2 * D2))
          rw [← mul_assoc' Cn (Cn * P * Rv) (N2 * D2), ← mul_assoc' Cn (Cn * P) Rv,
              ← mul_assoc' Cn Cn P, ← mul_assoc' (Cn * Cn * P * Rv) N2 D2]
        rw [hDen_fac, ← mul_assoc', div_mul_cancel' hden1']
        have hf1 : (x + r) * (Cn * PQR) = Cn + PQR * Bn := by
          show (x + B / C) * (Cn * PQR) = Cn + PQR * Bn
          rw [right_distrib']
          have ha : x * (Cn * PQR) = Cn := by rw [mul_comm' Cn PQR, ← mul_assoc', hx_PQR, one_mul']
          have hb : (B / C) * (Cn * PQR) = PQR * Bn := by
            rw [← hCn_eq, mul_assoc' C q PQR, ← mul_assoc' (B / C) C (q * PQR), div_mul_cancel' (ne_of_gt' hC),
                ← mul_assoc' B q PQR, hBn_eq, mul_comm']
          rw [ha, hb]
        have hf2 : (z1 - 1) * P = -u := by
          rw [sub_mul', hz1_P, one_mul']; show 1 - P = -(P - 1); rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        have hf3 : (z1 - y) * (P * Q) = v := by
          rw [sub_mul']
          have ha : z1 * (P * Q) = Q := by rw [← mul_assoc', hz1_P, one_mul']
          have hb : y * (P * Q) = P := by rw [mul_comm' P Q, ← mul_assoc', hy_Q, one_mul']
          rw [ha, hb]
        have hpair : L1 * (x + r) * (z1 - 1) * (z1 - y) * ((Cn * PQR) * P * (P * Q) * (Rv * (N2 * D2)) * q) =
            L1 * ((x + r) * (Cn * PQR)) * ((z1 - 1) * P) * ((z1 - y) * (P * Q)) * (Rv * (N2 * D2)) * q := by
          have h1 : L1 * (x + r) * (z1 - 1) * (z1 - y) * ((Cn * PQR) * P * (P * Q) * (Rv * (N2 * D2)) * q) =
              (L1 * (x + r) * (z1 - 1) * (z1 - y) * ((Cn * PQR) * P * (P * Q))) * (Rv * (N2 * D2)) * q := by
            rw [← mul_assoc' (L1 * (x + r) * (z1 - 1) * (z1 - y)) ((Cn * PQR) * P * (P * Q) * (Rv * (N2 * D2))) q,
                ← mul_assoc' (L1 * (x + r) * (z1 - 1) * (z1 - y)) ((Cn * PQR) * P * (P * Q)) (Rv * (N2 * D2))]
          rw [h1]; congr 2
          have h3 : ∀ a0 a1 a2 a3 b1 b2 b3 : R,
              a0 * a1 * a2 * a3 * (b1 * b2 * b3) = a0 * (a1 * b1) * (a2 * b2) * (a3 * b3) := by
            intro a0 a1 a2 a3 b1 b2 b3
            rw [mul_assoc' (a0 * a1) a2 a3, mul_assoc' b1 b2 b3,
                swap4' (a0 * a1) (a2 * a3) b1 (b2 * b3),
                mul_assoc' a0 a1 b1, swap4' a2 a3 b2 b3, ← mul_assoc' (a0 * (a1 * b1))]
          exact h3 _ _ _ _ _ _ _
        rw [hpair, hf1, hf2, hf3]
        rw [mul_neg' (L1 * (Cn + PQR * Bn)) u, neg_mul', neg_mul', neg_mul']
        congr 1
        let rL := sMul (sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4) pV0
        -- 6 vars: L1, Cn+PQR*Bn, u, v, Rv*(N2*D2), q -> pull q in first
        have hre : L1 * (Cn + PQR * Bn) * u * v * (Rv * (N2 * D2)) * q =
            L1 * q * (Cn + PQR * Bn) * (Rv * (u * v) * (N2 * D2)) := by
          have ha : L1 * (Cn + PQR * Bn) * u * v * (Rv * (N2 * D2)) =
              L1 * (Cn + PQR * Bn) * (Rv * (u * v) * (N2 * D2)) := by
            let sL := sMul (sMul (sMul pV0 pV1) pV2) (sMul pV3 pV4)
            let sR := sMul pV0 (sMul (sMul pV3 (sMul pV1 pV2)) pV4)
            have hchk : sSub sL sR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := L1 * (Cn + PQR * Bn)) (x1 := u) (x2 := v) (x3 := Rv) (x4 := N2 * D2) hchk
            simp only [sL, sR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
          rw [ha]
          let sL := sMul (sMul (sMul pV0 pV1) pV2) pV3
          let sR := sMul (sMul (sMul pV0 pV3) pV1) pV2
          have hchk : sSub sL sR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := L1) (x1 := Cn + PQR * Bn) (x2 := Rv * (u * v) * (N2 * D2)) (x3 := q) (x4 := 0) hchk
          simp only [sL, sR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
        exact hre
      have hdiv := congrArg (· / Den) hmul
      change _ * Den / Den = _ at hdiv
      rw [mul_div_cancel_right' (ne_of_gt' hDen_pos)] at hdiv; exact hdiv
    rw [hexact]
    apply div_le_div_of_nonneg_right' _ hDen_pos
    apply neg_le_neg'
    -- Need: L1 * q * (Cn + PQR * Bn) * (Rv * (u * v) * (N2 * D2)) <= L1 * q * (Cn + P * Bn) * (Q * (Rv * Rv * (u * v * (N2 * D2))))
    -- Since Cn + PQR * Bn <= (Q * Rv) * (Cn + P * Bn) (as Q * Rv > 1)!
    have hQR_gt1 : 1 < QR := by
      have hQ_gt1 : 1 < Q := lt_trans' hP_gt1 hQ_gtP
      have h := mul_lt_mul_of_pos_right' hQ_gt1 hR_pos; rw [one_mul'] at h; exact lt_trans' hR_gt1 h
    have hCn_le : Cn + PQR * Bn ≤ QR * (Cn + P * Bn) := by
      have h1 : Cn ≤ QR * Cn := by
        have h := mul_le_mul_of_nonneg_right' (le_of_lt' hQR_gt1) (le_of_lt' hCn_pos)
        rw [one_mul'] at h; exact h
      have h2 : PQR * Bn = QR * (P * Bn) := by
        show P * Q * Rv * Bn = (Q * Rv) * (P * Bn)
        let sL := sMul (sMul (sMul pV0 pV1) pV2) pV3
        let sR := sMul (sMul pV1 pV2) (sMul pV0 pV3)
        have hchk : sSub sL sR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := P) (x1 := Q) (x2 := Rv) (x3 := Bn) (x4 := 0) hchk
        simp only [sL, sR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
      rw [left_distrib' QR Cn (P * Bn), h2]; exact add_le_add_right' h1 (QR * (P * Bn))
    have hmul_le := mul_le_mul_of_nonneg_left'
      (mul_le_mul_of_nonneg_right' hCn_le (le_of_lt' (mul_pos' (mul_pos' hR_pos (mul_pos' hu hv)) (mul_pos' hN2_pos hD2_pos))))
      (le_of_lt' (mul_pos' hL1_pos hq))
    have hL_eq : L1 * q * ((Cn + PQR * Bn) * (Rv * (u * v) * (N2 * D2))) =
        L1 * q * (Cn + PQR * Bn) * (Rv * (u * v) * (N2 * D2)) := by rw [← mul_assoc']
    have hR_eq : L1 * q * (QR * (Cn + P * Bn) * (Rv * (u * v) * (N2 * D2))) =
        L1 * q * (Cn + P * Bn) * T1 := by
      show L1 * q * ((Q * Rv) * (Cn + P * Bn) * (Rv * (u * v) * (N2 * D2))) =
        L1 * q * (Cn + P * Bn) * (Q * (Rv * Rv * (u * v * (N2 * D2))))
      have h1 : (Q * Rv) * (Cn + P * Bn) * (Rv * (u * v) * (N2 * D2)) =
          (Cn + P * Bn) * (Q * (Rv * Rv * (u * v * (N2 * D2)))) := by
        let sL := sMul (sMul (sMul pV0 pV1) pV2) (sMul (sMul pV1 pV3) pV4)
        let sR := sMul pV2 (sMul pV0 (sMul (sMul pV1 pV1) (sMul pV3 pV4)))
        have hchk : sSub sL sR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := Q) (x1 := Rv) (x2 := Cn + P * Bn) (x3 := u * v) (x4 := N2 * D2) hchk
        simp only [sL, sR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
      rw [h1, ← mul_assoc' (L1 * q) (Cn + P * Bn)]
    rw [hL_eq, hR_eq] at hmul_le; exact hmul_le
  -- Combine Term 1 + Term 2 and apply check_2ii: T2 - T1 >= (u*u)*(u*u)*(q*q)
  have hpoly : 0 ≤ (T2 - T1) - ((u * u) * (u * u)) * (q * q) := by
    have hev := eval4_ok4 (le_of_lt' hL1_pos) (le_of_lt' hv) (le_of_lt' hq) (le_of_lt' hu) p_2ii hchk_2ii
    have heq : eval4 L1 v q u p_2ii = (T2 - T1) - ((u * u) * (u * u)) * (q * q) := by
      unfold p_2ii
      simp only [eval4_add, eval4_sub, eval4_mul, eval4_dC1, eval4_dC2, eval4_dV0, eval4_dV1, eval4_dV2, eval4_dV3]
      rw [hP_eq, hQ_eq, hR_eq]
    rw [heq] at hev; exact hev
  have hT_ge : ((u * u) * (u * u)) * (q * q) ≤ T2 - T1 := by
    have h := add_le_add_right' hpoly (((u * u) * (u * u)) * (q * q))
    rw [zero_add', sub_def', add_assoc', add_left_neg', add_zero'] at h; exact h
  have hV'_ge : L1 * q * (Cn + P * Bn) * (((u * u) * (u * u)) * (q * q)) / Den ≤
      Vlyness r s x y - Vlyness r s z2' z1 := by
    rw [hsplit, hterm2]
    have h1 := add_le_add_right' hterm1 (L1 * q * (Cn + P * Bn) * T2 / Den)
    rw [← add_div', add_comm', ← sub_def', ← mul_sub'] at h1
    have h2 := div_le_div_of_nonneg_right'
      (mul_le_mul_of_nonneg_left' hT_ge (le_of_lt' (mul_pos' (mul_pos' hL1_pos hq) (add_pos' hCn_pos (mul_pos' hP_pos hBn_pos)))))
      hDen_pos
    exact le_trans' h2 h1
  -- Drop P * Bn from (Cn + P * Bn) and cancel q * Cn against Cn * Cn = (C * q) * Cn!
  have hV'_ge2 : L1 * (((u * u) * (u * u)) * (q * q)) / (C * P * Rv * N2 * D2) ≤
      Vlyness r s x y - Vlyness r s z2' z1 := by
    have hdrop : Cn ≤ Cn + P * Bn := by
      have h := add_le_add_left' (le_of_lt' (mul_pos' hP_pos hBn_pos)) Cn; rw [add_zero'] at h; exact h
    have h1 : L1 * q * Cn * (((u * u) * (u * u)) * (q * q)) / Den ≤
        L1 * q * (Cn + P * Bn) * (((u * u) * (u * u)) * (q * q)) / Den :=
      div_le_div_of_nonneg_right'
        (mul_le_mul_of_nonneg_right' (mul_le_mul_of_nonneg_left' hdrop (le_of_lt' (mul_pos' hL1_pos hq)))
          (le_of_lt' (mul_pos' (mul_pos' (mul_pos' hu hu) (mul_pos' hu hu)) (mul_pos' hq hq)))) hDen_pos
    have hcancel : L1 * q * Cn * (((u * u) * (u * u)) * (q * q)) / Den =
        L1 * (((u * u) * (u * u)) * (q * q)) / (C * P * Rv * N2 * D2) := by
      have hDen_eq : Den = (C * P * Rv * N2 * D2) * (q * Cn) := by
        show (Cn * Cn) * P * Rv * N2 * D2 = C * P * Rv * N2 * D2 * (q * Cn)
        rw [← hCn_eq]
        let sL := sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4
        let sR := sMul (sMul (sMul pV0 pV3) pV4) (sMul pV1 pV2)
        -- 5 vars: C*q, Cn, P*Rv, N2, D2
        have h1a : (C * q * (C * q)) * P * Rv * N2 * D2 = (C * P * Rv * N2 * D2) * (q * (C * q)) := by
          let rL := sMul (sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4) pV0
          -- Use 5 vars: C, q, C*q, P*Rv, N2*D2
          let tL := sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4
          let tR := sMul (sMul (sMul pV0 pV3) pV4) (sMul pV1 pV2)
          have hchk : sSub tL tR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := C) (x1 := q) (x2 := C * q) (x3 := P * Rv) (x4 := N2 * D2) hchk
          simp only [tL, tR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
          have hL' : (C * q * (C * q)) * P * Rv * N2 * D2 = (C * q * (C * q)) * (P * Rv) * (N2 * D2) := by
            rw [mul_assoc' (C * q * (C * q)) P Rv, mul_assoc' (C * q * (C * q) * (P * Rv)) N2 D2]
          have hR' : C * P * Rv * N2 * D2 = C * (P * Rv) * (N2 * D2) := by
            rw [mul_assoc' C P Rv, mul_assoc' (C * (P * Rv)) N2 D2]
          rw [hL', hR']; exact hev
        exact h1a
      have hNum_eq : L1 * q * Cn * (((u * u) * (u * u)) * (q * q)) =
          L1 * (((u * u) * (u * u)) * (q * q)) * (q * Cn) := by
        rw [mul_assoc' L1 q Cn, mul_assoc' L1 (q * Cn), mul_comm' (q * Cn) (((u * u) * (u * u)) * (q * q)), ← mul_assoc']
      rw [hDen_eq, hNum_eq]
      have hne1 : C * P * Rv * N2 * D2 ≠ 0 :=
        ne_of_gt' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hC hP_pos) hR_pos) hN2_pos) hD2_pos)
      have hne2 : q * Cn ≠ 0 := ne_of_gt' (mul_pos' hq hCn_pos)
      have h := div_mul_div' (L1 * (((u * u) * (u * u)) * (q * q))) (C * P * Rv * N2 * D2) (q * Cn) (q * Cn) hne1 hne2
      rw [div_self' hne2, mul_one'] at h; exact h.symm
    rw [hcancel] at h1; exact le_trans' h1 hV'_ge
  -- Bound P, Q, Rv, q, Bn, Cn, N2, D2 in terms of im = 1/m
  have him_pos : 0 < im := div_pos' zero_lt_one' hm
  have hP_le : P ≤ im := div_le_div_of_nonneg_left' (le_of_lt' zero_lt_one') hm hmz1
  have hQ_le : Q ≤ im := div_le_div_of_nonneg_left' (le_of_lt' zero_lt_one') hm hmy
  have hR_le : Rv ≤ im :=
    le_trans' (div_le_div_of_nonneg_right' (le_of_lt' hyz1_lt1) hx)
      (div_le_div_of_nonneg_left' (le_of_lt' zero_lt_one') hm hmx)
  have hq_le : q ≤ im := le_trans' (by
    show Rv - 1 ≤ Rv; apply le_of_sub_nonneg'
    have hd : Rv - (Rv - 1) = 1 := by rw [sub_def', sub_def', neg_add', neg_neg', ← add_assoc', add_right_neg', zero_add']
    rw [hd]; exact le_of_lt' zero_lt_one') hR_le
  have hBn_le : Bn ≤ B * im := by rw [← hBn_eq]; exact mul_le_mul_of_nonneg_left' hq_le (le_of_lt' hB)
  have hCn_le : Cn ≤ C * im := by rw [← hCn_eq]; exact mul_le_mul_of_nonneg_left' hq_le (le_of_lt' hC)
  have hPQ_le : P * Q ≤ im2 :=
    le_trans' (mul_le_mul_of_nonneg_right' hP_le (le_of_lt' hQ_pos)) (mul_le_mul_of_nonneg_left' hQ_le (le_of_lt' him_pos))
  have hQR_le : QR ≤ im2 :=
    le_trans' (mul_le_mul_of_nonneg_right' hQ_le (le_of_lt' hR_pos)) (mul_le_mul_of_nonneg_left' hR_le (le_of_lt' him_pos))
  have hPR_le : P * Rv ≤ im2 :=
    le_trans' (mul_le_mul_of_nonneg_right' hP_le (le_of_lt' hR_pos)) (mul_le_mul_of_nonneg_left' hR_le (le_of_lt' him_pos))
  have hPQR_le : PQR ≤ im3 :=
    le_trans' (mul_le_mul_of_nonneg_right' hPQ_le (le_of_lt' hR_pos)) (mul_le_mul_of_nonneg_left' hR_le (le_of_lt' (mul_pos' him_pos him_pos)))
  have hqPQR_le : q * PQR ≤ im4 := by
    have h1 := le_trans' (mul_le_mul_of_nonneg_right' hq_le (le_of_lt' hPQR_pos)) (mul_le_mul_of_nonneg_left' hPQR_le (le_of_lt' him_pos))
    have him4_eq : im * im3 = im4 := by show im * (im * im * im) = im * im * (im * im); rw [← mul_assoc' im (im * im) im, ← mul_assoc' im im im, mul_assoc' (im * im) im im]
    rw [him4_eq] at h1; exact h1
  have hBnQR_le : Bn * QR ≤ B * im3 := by
    have h1 := le_trans' (mul_le_mul_of_nonneg_right' hBn_le (le_of_lt' hQR_pos))
      (mul_le_mul_of_nonneg_left' hQR_le (le_of_lt' (mul_pos' hB him_pos)))
    have h3 : B * im * im2 = B * im3 := by
      show B * im * (im * im) = B * (im * im * im)
      rw [mul_assoc' B im (im * im), ← mul_assoc' im im im]
    rw [h3] at h1; exact h1
  have hL1qQ_le : L1qQ ≤ Lmax * im2 := by
    have hqQ_le : q * Q ≤ im2 :=
      le_trans' (mul_le_mul_of_nonneg_right' hq_le (le_of_lt' hQ_pos)) (mul_le_mul_of_nonneg_left' hQ_le (le_of_lt' him_pos))
    exact le_trans' (mul_le_mul_of_nonneg_right' hL1_le (le_of_lt' (mul_pos' hq hQ_pos)))
      (mul_le_mul_of_nonneg_left' hqQ_le (le_of_lt' (lt_of_lt_of_le' hL1_pos hL1_le)))
  have hN2_le : N2 ≤ N2max := add_le_add' (add_le_add' hqPQR_le hBnQR_le) hL1qQ_le
  have hD2_le : D2 ≤ D2max := add_le_add' hCn_le hL1qQ_le
  have hDen2_pos : 0 < C * P * Rv * N2 * D2 :=
    mul_pos' (mul_pos' (mul_pos' (mul_pos' hC hP_pos) hR_pos) hN2_pos) hD2_pos
  have hDen2_le : C * P * Rv * N2 * D2 ≤ C * im2 * N2max * D2max := by
    have h1 : C * P * Rv ≤ C * im2 := by rw [mul_assoc' C P Rv]; exact mul_le_mul_of_nonneg_left' hPR_le (le_of_lt' hC)
    have h2 : C * P * Rv * N2 ≤ C * im2 * N2max :=
      le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hN2_pos))
        (mul_le_mul_of_nonneg_left' hN2_le (le_of_lt' (mul_pos' hC (mul_pos' him_pos him_pos))))
    exact le_trans' (mul_le_mul_of_nonneg_right' h2 (le_of_lt' hD2_pos))
      (mul_le_mul_of_nonneg_left' hD2_le (le_of_lt' (mul_pos' (mul_pos' hC (mul_pos' him_pos him_pos)) (lt_of_lt_of_le' hN2_pos hN2_le))))
  -- Lower bound u^4 * q^2 >= (1 - z1)^6 / (B * B)
  have hu4q2 : ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) / (B * B) ≤
      ((u * u) * (u * u)) * (q * q) := by
    have hu2 : (1 - z1) * (1 - z1) ≤ u * u :=
      le_trans' (mul_le_mul_of_nonneg_right' h1mz1_le_u (le_of_lt' h1mz1)) (mul_le_mul_of_nonneg_left' h1mz1_le_u (le_of_lt' hu))
    have hu4 : ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) ≤ (u * u) * (u * u) :=
      le_trans' (mul_le_mul_of_nonneg_right' hu2 (sq_nonneg' (1 - z1))) (mul_le_mul_of_nonneg_left' hu2 (sq_nonneg' u))
    have hq2 : ((1 - z1) * (1 - z1)) / (B * B) ≤ q * q := by
      have h1 : ((1 - z1) / B) * ((1 - z1) / B) ≤ q * q :=
        le_trans' (mul_le_mul_of_nonneg_right' h1mz1B_le_q (le_of_lt' (div_pos' h1mz1 hB)))
          (mul_le_mul_of_nonneg_left' h1mz1B_le_q (le_of_lt' hq))
      rw [div_mul_div' (1 - z1) B (1 - z1) B (ne_of_gt' hB) (ne_of_gt' hB)] at h1; exact h1
    have h3 := le_trans' (mul_le_mul_of_nonneg_right' hu4 (le_of_lt' (div_pos' (mul_pos' h1mz1 h1mz1) (mul_pos' hB hB))))
      (mul_le_mul_of_nonneg_left' hq2 (mul_nonneg' (sq_nonneg' u) (sq_nonneg' u)))
    have hL3 : ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1) / (B * B)) =
        ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) / (B * B) := by
      rw [mul_comm' (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1))), div_mul_eq_mul_div', mul_comm' ((1 - z1) * (1 - z1))]
    rw [hL3] at h3; exact h3
  -- Conclude!
  have hfin : Lmin / Kden * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1))) ≤
      L1 * (((u * u) * (u * u)) * (q * q)) / (C * P * Rv * N2 * D2) := by
    have h1 : Lmin * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) / (B * B)) ≤
        L1 * (((u * u) * (u * u)) * (q * q)) :=
      le_trans' (mul_le_mul_of_nonneg_right' hL1_ge (le_of_lt' (div_pos' (mul_pos' (mul_pos' (mul_pos' h1mz1 h1mz1) (mul_pos' h1mz1 h1mz1)) (mul_pos' h1mz1 h1mz1)) (mul_pos' hB hB))))
        (mul_le_mul_of_nonneg_left' hu4q2 (le_of_lt' hL1_pos))
    have h2 : Lmin / Kden * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1))) =
        Lmin * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) / (B * B)) / (C * im2 * N2max * D2max) := by
      have hneA : C * im2 * N2max * D2max ≠ 0 :=
        ne_of_gt' (lt_of_lt_of_le' hDen2_pos hDen2_le)
      have hneB : B * B ≠ 0 := ne_of_gt' (mul_pos' hB hB)
      have hneK : Kden ≠ 0 := ne_of_gt' (mul_pos' (lt_of_lt_of_le' hDen2_pos hDen2_le) (mul_pos' hB hB))
      have hmul : Lmin / Kden * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1))) * Kden =
          Lmin * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) / (B * B)) / (C * im2 * N2max * D2max) * Kden := by
        have hL : Lmin / Kden * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1))) * Kden =
            Lmin * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1))) := by
          rw [mul_comm' (Lmin / Kden), mul_assoc', mul_comm' (Lmin / Kden) Kden, mul_div_cancel' hneK, mul_comm']
        have hR : Lmin * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) / (B * B)) / (C * im2 * N2max * D2max) * Kden =
            Lmin * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1))) := by
          show _ / (C * im2 * N2max * D2max) * (C * im2 * N2max * D2max * (B * B)) = _
          rw [← mul_assoc', div_mul_cancel' hneA, mul_assoc' Lmin, div_mul_cancel' hneB]
        rw [hL, hR]
      have hdiv := congrArg (· / Kden) hmul
      change _ * Kden / Kden = _ * Kden / Kden at hdiv
      rw [mul_div_cancel_right' hneK, mul_div_cancel_right' hneK] at hdiv; exact hdiv
    rw [h2]
    exact le_trans'
      (div_le_div_of_nonneg_right' h1 (lt_of_lt_of_le' hDen2_pos hDen2_le))
      (div_le_div_of_nonneg_left' (mul_nonneg' (le_of_lt' hL1_pos) (le_of_lt' (mul_pos' (mul_pos' (mul_pos' hu hu) (mul_pos' hu hu)) (mul_pos' hq hq)))) hDen2_pos hDen2_le)
  have hVge : Vlyness r s x y - Vlyness r s z2' z1 ≤ Vlyness r s x y - Vlyness r s z2 z1 :=
    add_le_add_left' (neg_le_neg' hVmono) (Vlyness r s x y)
  exact le_trans' (le_trans' hfin hV'_ge2) hVge

set_option maxHeartbeats 1000000 in
theorem Vlyness_ge_min {B x y : R} (hB : 0 < B) (hx : 0 < x) (hy : 0 < y) :
    let C := 1 + B
    let r := B / C
    let s := 1 / B
    (x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y ≤ Vlyness r s x y - Vlyness r s 1 1 := by
  intro C r s
  have hC : 0 < C := add_pos' zero_lt_one' hB
  have h2 : (0 : R) < 1 + 1 := add_pos' zero_lt_one' zero_lt_one'
  have hden : 0 < (1 + 1) * (C * C) * (x * y) :=
    mul_pos' (mul_pos' h2 (mul_pos' hC hC)) (mul_pos' hx hy)
  -- Exact identity: 2 * C^2 * x * y * (V(x,y) - V(1,1))
  --   = 2 * C^2 * (y*(x-1)^2 + x*(y-1)^2) + B*(1 + 2*B)*(x-y)^2 + B*((x-1)^2 + (y-1)^2)
  have hid : (Vlyness r s x y - Vlyness r s 1 1) * ((1 + 1) * (C * C) * (x * y)) =
      (1 + 1) * (C * C) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))) +
      (B * (1 + (1 + 1) * B) * ((x - y) * (x - y)) + B * ((x - 1) * (x - 1) + (y - 1) * (y - 1))) := by
    have hVxy : Vlyness r s x y * (B * (C * C) * (x * y)) =
        (C * x + B) * (C * y + B) * (1 + B * (x + y)) := by
      unfold Vlyness
      have h1 : (x + r) * C = C * x + B := by
        show (x + B / C) * C = C * x + B; rw [right_distrib', div_mul_cancel' (ne_of_gt' hC), mul_comm' x C]
      have h2 : (y + r) * C = C * y + B := by
        show (y + B / C) * C = C * y + B; rw [right_distrib', div_mul_cancel' (ne_of_gt' hC), mul_comm' y C]
      have h3 : (s + x + y) * B = 1 + B * (x + y) := by
        show (1 / B + x + y) * B = 1 + B * (x + y)
        rw [add_assoc' (1 / B) x y, right_distrib', div_mul_cancel' (ne_of_gt' hB), mul_comm' (x + y) B]
      have hfac : B * (C * C) * (x * y) = (x * y) * (C * C * B) := by
        rw [mul_comm' B (C * C), mul_comm' (C * C * B) (x * y)]
      rw [hfac, ← mul_assoc', div_mul_cancel' (ne_of_gt' (mul_pos' hx hy))]
      have hpair : (x + r) * (y + r) * (s + x + y) * (C * C * B) =
          ((x + r) * C) * ((y + r) * C) * ((s + x + y) * B) := by
        rw [swap4' ((x + r) * (y + r)) (s + x + y) (C * C) B, swap4' (x + r) (y + r) C C]
      rw [hpair, h1, h2, h3]
    have hV11 : Vlyness r s 1 1 * (B * (C * C) * (x * y)) =
        (C + B) * (C + B) * (1 + (1 + 1) * B) * (x * y) := by
      unfold Vlyness; rw [one_mul', div_one']
      have h1 : (1 + r) * C = C + B := by
        show (1 + B / C) * C = C + B; rw [right_distrib', one_mul', div_mul_cancel' (ne_of_gt' hC)]
      have h3 : (s + 1 + 1) * B = 1 + (1 + 1) * B := by
        show (1 / B + 1 + 1) * B = 1 + (1 + 1) * B
        rw [add_assoc' (1 / B) 1 1, right_distrib', div_mul_cancel' (ne_of_gt' hB), mul_comm' (1 + 1) B]
      have hfac : B * (C * C) * (x * y) = (C * C * B) * (x * y) := by rw [mul_comm' B (C * C)]
      rw [hfac, ← mul_assoc']
      congr 1
      rw [swap4' ((1 + r) * (1 + r)) (s + 1 + 1) (C * C) B, swap4' (1 + r) (1 + r) C C, h1, h3]
    -- Check polynomial identity multiplied by B:
    have hBmul : ((Vlyness r s x y - Vlyness r s 1 1) * ((1 + 1) * (C * C) * (x * y))) * B =
        ((1 + 1) * (C * C) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))) +
        (B * (1 + (1 + 1) * B) * ((x - y) * (x - y)) + B * ((x - 1) * (x - 1) + (y - 1) * (y - 1)))) * B := by
      have hL : ((Vlyness r s x y - Vlyness r s 1 1) * ((1 + 1) * (C * C) * (x * y))) * B =
          (1 + 1) * ((C * x + B) * (C * y + B) * (1 + B * (x + y)) -
            (C + B) * (C + B) * (1 + (1 + 1) * B) * (x * y)) := by
        have hre : ((1 + 1) * (C * C) * (x * y)) * B = (1 + 1) * (B * (C * C) * (x * y)) := by
          let pL := sMul (sMul (sMul pC2 pV0) pV1) pV2
          let pR := sMul pC2 (sMul (sMul pV2 pV0) pV1)
          have hchk : sSub pL pR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := C * C) (x1 := x * y) (x2 := B) (x3 := 0) (x4 := 0) hchk
          simp only [pL, pR, eval_sMul, eval_pC2, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
        rw [mul_assoc', hre, mul_comm' (1 + 1), ← mul_assoc', sub_mul', hVxy, hV11, mul_comm' _ (1 + 1)]
      rw [hL]
      show (1 + 1) * (((1 + B) * x + B) * ((1 + B) * y + B) * (1 + B * (x + y)) -
            ((1 + B) + B) * ((1 + B) + B) * (1 + (1 + 1) * B) * (x * y)) =
        ((1 + 1) * ((1 + B) * (1 + B)) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))) +
        (B * (1 + (1 + 1) * B) * ((x - y) * (x - y)) + B * ((x - 1) * (x - 1) + (y - 1) * (y - 1)))) * B
      -- Verify via 4-var DensePoly4 in 0.01s!
      let vB := dV0; let vx := dV1; let vy := dV2
      let vC := add4 dC1 vB
      let pL := mul4 dC2 (sub4
        (mul4 (mul4 (add4 (mul4 vC vx) vB) (add4 (mul4 vC vy) vB)) (add4 dC1 (mul4 vB (add4 vx vy))))
        (mul4 (mul4 (mul4 (add4 vC vB) (add4 vC vB)) (add4 dC1 (mul4 dC2 vB))) (mul4 vx vy)))
      let x1 := sub4 vx dC1; let y1 := sub4 vy dC1; let xy := sub4 vx vy
      let pR := mul4 (add4
        (mul4 (mul4 dC2 (mul4 vC vC)) (add4 (mul4 vy (mul4 x1 x1)) (mul4 vx (mul4 y1 y1))))
        (add4 (mul4 (mul4 vB (add4 dC1 (mul4 dC2 vB))) (mul4 xy xy))
              (mul4 vB (add4 (mul4 x1 x1) (mul4 y1 y1))))) vB
      have hchk1 : ok4 (sub4 pL pR) = true := rfl
      have hchk2 : ok4 (sub4 pR pL) = true := rfl
      have h1 := eval4_ok4 (le_of_lt' hB) (le_of_lt' hx) (le_of_lt' hy) (le_refl' 0) (sub4 pL pR) hchk1
      have h2 := eval4_ok4 (le_of_lt' hB) (le_of_lt' hx) (le_of_lt' hy) (le_refl' 0) (sub4 pR pL) hchk2
      rw [eval4_sub] at h1 h2
      have heq := le_antisymm' (le_of_sub_nonneg' h2) (le_of_sub_nonneg' h1)
      simp only [pL, pR, vB, vx, vy, vC, x1, y1, xy, eval4_add, eval4_sub, eval4_mul, eval4_dC1, eval4_dC2,
        eval4_dV0, eval4_dV1, eval4_dV2] at heq
      exact heq
    have hdiv := congrArg (· / B) hBmul
    change _ * B / B = _ * B / B at hdiv
    rw [mul_div_cancel_right' (ne_of_gt' hB), mul_div_cancel_right' (ne_of_gt' hB)] at hdiv
    exact hdiv
  have hextra_nn : 0 ≤ B * (1 + (1 + 1) * B) * ((x - y) * (x - y)) + B * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) :=
    add_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' hB) (le_of_lt' (add_pos' zero_lt_one' (mul_pos' h2 hB)))) (sq_nonneg' (x - y)))
      (mul_nonneg' (le_of_lt' hB) (add_nonneg' (sq_nonneg' (x - 1)) (sq_nonneg' (y - 1))))
  have hge : (1 + 1) * (C * C) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))) ≤
      (Vlyness r s x y - Vlyness r s 1 1) * ((1 + 1) * (C * C) * (x * y)) := by
    rw [hid]
    have h := add_le_add_left' hextra_nn ((1 + 1) * (C * C) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))))
    rw [add_zero'] at h; exact h
  have h1 := (div_le_iff' hden).mpr hge
  -- Show LHS = (x-1)^2/x + (y-1)^2/y
  have hLHS : ((1 + 1) * (C * C) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1)))) /
      ((1 + 1) * (C * C) * (x * y)) = (x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y := by
    have hmul : ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y) * ((1 + 1) * (C * C) * (x * y)) =
        (1 + 1) * (C * C) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))) := by
      rw [mul_comm' ((1 + 1) * (C * C)) (x * y), ← mul_assoc', right_distrib']
      have ha : (x - 1) * (x - 1) / x * (x * y) = y * ((x - 1) * (x - 1)) := by
        rw [← mul_assoc', div_mul_cancel' (ne_of_gt' hx), mul_comm']
      have hb : (y - 1) * (y - 1) / y * (x * y) = x * ((y - 1) * (y - 1)) := by
        rw [mul_comm' x y, ← mul_assoc', div_mul_cancel' (ne_of_gt' hy), mul_comm']
      rw [ha, hb, mul_comm']
    have hdiv := congrArg (· / ((1 + 1) * (C * C) * (x * y))) hmul
    change _ * ((1 + 1) * (C * C) * (x * y)) / ((1 + 1) * (C * C) * (x * y)) = _ at hdiv
    rw [mul_div_cancel_right' (ne_of_gt' hden)] at hdiv; exact hdiv.symm
  rw [hLHS] at h1; exact h1

private theorem approx_p2_E2 {a b g d e x y z1 z2 : R}
    (h1 : z1 * (d + e * x + y) = a + b * x + g * y)
    (h2 : z2 * (d + e * z1 + x) = a + b * z1 + g * x) :
    (y - x) * (d + b - g + x + y) = (z2 - x) * (d + e * z1 + x) - (z1 - y) * (d + b + y) := by
  let δ1 := z1 - y; let δ2 := z2 - x
  have hsub : z1 * (d + e * x + y) - z2 * (d + e * z1 + x) = b * (x - z1) + g * (y - x) := by
    rw [h1, h2]
    have ha_can : (a + b * x + g * y) - (a + b * z1 + g * x) = (b * x - b * z1) + (g * y - g * x) := by
      let qL := sSub (sAdd (sAdd pV0 pV1) pV2) (sAdd (sAdd pV0 pV3) pV4)
      let qR := sAdd (sSub pV1 pV3) (sSub pV2 pV4)
      have hchk : sSub qL qR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b * x) (x2 := g * y) (x3 := b * z1) (x4 := g * x) hchk
      simp only [qL, qR, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
    rw [ha_can, mul_sub', mul_sub']
  have hd_p : (y - x) * d - (δ2 * d - δ1 * d) = z1 * d - z2 * d := by
    let qL := sSub (sMul (sSub pV1 pV0) pV4) (sSub (sMul (sSub pV3 pV0) pV4) (sMul (sSub pV2 pV1) pV4))
    let qR := sSub (sMul pV2 pV4) (sMul pV3 pV4)
    have hchk : sSub qL qR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := z1) (x3 := z2) (x4 := d) hchk
    simp only [qL, qR, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
  have hb_p : (y - x) * b + δ1 * b = -(b * (x - z1)) := by
    let qL := sAdd (sMul (sSub pV1 pV0) pV4) (sMul (sSub pV2 pV1) pV4)
    let qR := sNeg (sMul pV4 (sSub pV0 pV2))
    have hchk : sSub qL qR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := z1) (x3 := 0) (x4 := b) hchk
    simp only [qL, qR, eval_sAdd, eval_sSub, eval_sNeg, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV4] at hev; exact hev
  have hg_p : (y - x) * (-g) = -(g * (y - x)) := by rw [mul_neg', mul_comm']
  have he_p : -(δ2 * (e * z1)) = z1 * (e * x) - z2 * (e * z1) := by
    let qL := sNeg (sMul (sSub pV3 pV0) (sMul pV4 pV2))
    let qR := sSub (sMul pV2 (sMul pV4 pV0)) (sMul pV3 (sMul pV4 pV2))
    have hchk : sSub qL qR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := 0) (x2 := z1) (x3 := z2) (x4 := e) hchk
    simp only [qL, qR, eval_sSub, eval_sNeg, eval_sMul, eval_pV0, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
  have hxy_p : (y - x) * (x + y) - (δ2 * x - δ1 * y) = z1 * y - z2 * x := by
    let qL := sSub (sMul (sSub pV1 pV0) (sAdd pV0 pV1)) (sSub (sMul (sSub pV3 pV0) pV0) (sMul (sSub pV2 pV1) pV1))
    let qR := sSub (sMul pV2 pV1) (sMul pV3 pV0)
    have hchk : sSub qL qR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := z1) (x3 := z2) (x4 := 0) hchk
    simp only [qL, qR, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
  have hadd3 : ∀ u1 u2 u3 v1 v2 v3 : R, (u1 + u2 + u3) + (v1 + v2 + v3) = (u1 + v1) + (u2 + v2) + (u3 + v3) := by
    intro u1 u2 u3 v1 v2 v3
    let qL := sAdd (sAdd pV0 pV1) (sAdd pV2 pV3)
    let qR := sAdd (sAdd pV0 pV2) (sAdd pV1 pV3)
    have hchk : sSub qL qR = [] := rfl
    have h4 := fun a1 a2 b1 b2 => by
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a1) (x1 := a2) (x2 := b1) (x3 := b2) (x4 := 0) hchk
      simp only [qL, qR, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
    rw [h4 (u1 + u2) u3 (v1 + v2) v3, h4 u1 u2 v1 v2]
  have hL : (y - x) * (d + b - g + x + y) - (δ2 * (d + e * z1 + x) - δ1 * (d + b + y)) =
      ((y - x) * d - (δ2 * d - δ1 * d)) + ((y - x) * b + δ1 * b) + (y - x) * (-g) +
      (-(δ2 * (e * z1))) + ((y - x) * (x + y) - (δ2 * x - δ1 * y)) := by
    rw [add_assoc' (d + b - g) x y, left_distrib' (y - x) (d + b - g) (x + y),
        sub_def' (d + b) g, left_distrib' (y - x) (d + b) (-g), left_distrib' (y - x) d b,
        left_distrib' δ2 (d + e * z1) x, left_distrib' δ2 d (e * z1),
        left_distrib' δ1 (d + b) y, left_distrib' δ1 d b]
    have hlin : ∀ a1 a2 a3 a4 b1 b2 b3 c1 c2 c3 : R,
        (a1 + a2 + a3 + a4) - ((b1 + b2 + b3) - (c1 + c2 + c3)) =
        (a1 - (b1 - c1)) + (a2 + c2) + a3 + (-b2) + (a4 - (b3 - c3)) := by
      intro a1 a2 a3 a4 b1 b2 b3 c1 c2 c3
      have hA : (a1 + a2 + a3 + a4) - ((b1 + b2 + b3) - (c1 + c2 + c3)) =
          ((a1 + a2 + a3) + a4) + ((-b1 + -b2 + -b3) + (c1 + c2 + c3)) := by
        rw [sub_def', sub_def', neg_add', neg_neg', neg_add', neg_add']
      rw [hA, hadd3 (-b1) (-b2) (-b3) c1 c2 c3]
      have hB : ((a1 + a2 + a3) + a4) + ((-b1 + c1) + (-b2 + c2) + (-b3 + c3)) =
          ((a1 + a2 + a3) + ((-b1 + c1) + (-b2 + c2))) + (a4 + (-b3 + c3)) := by
        let qL := sAdd (sAdd pV0 pV1) (sAdd pV2 pV3)
        let qR := sAdd (sAdd pV0 pV2) (sAdd pV1 pV3)
        have hchk : sSub qL qR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := a1 + a2 + a3) (x1 := a4) (x2 := (-b1 + c1) + (-b2 + c2)) (x3 := -b3 + c3) (x4 := 0) hchk
        simp only [qL, qR, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
      rw [hB]
      have hC : a4 + (-b3 + c3) = a4 - (b3 - c3) := by
        rw [sub_def', sub_def', neg_add', neg_neg']
      have hD : (a1 + a2 + a3) + ((-b1 + c1) + (-b2 + c2)) =
          (a1 - (b1 - c1)) + (a2 + c2) + a3 + (-b2) := by
        have h1 : a1 - (b1 - c1) = a1 + (-b1 + c1) := by rw [sub_def', sub_def', neg_add', neg_neg']
        rw [h1]
        let qL := sAdd (sAdd (sAdd pV0 pV1) pV2) (sAdd pV3 pV4)
        let qR := sAdd (sAdd (sAdd (sAdd pV0 pV3) pV1) pV2) pV4
        have hchk : sSub qL qR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := a1) (x1 := a2) (x2 := a3) (x3 := -b1 + c1) (x4 := -b2 + c2) hchk
        simp only [qL, qR, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
        rw [hev]
        let rL := sAdd (sAdd (sAdd pV0 pV1) pV2) (sAdd pV3 pV4)
        let rR := sAdd (sAdd (sAdd pV0 (sAdd pV1 pV4)) pV2) pV3
        have hchk2 : sSub rL rR = [] := rfl
        have hev2 := eval_eq_of_sSub_nil (R := R) (x0 := a1 + (-b1 + c1)) (x1 := a2) (x2 := a3) (x3 := -b2) (x4 := c2) hchk2
        simp only [rL, rR, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev2
        exact hev2
      rw [hC, hD]
    exact hlin _ _ _ _ _ _ _ _ _ _
  have hR : (z1 * (d + e * x + y) - z2 * (d + e * z1 + x)) - (b * (x - z1) + g * (y - x)) =
      (z1 * d - z2 * d) + (-(b * (x - z1))) + (-(g * (y - x))) +
      (z1 * (e * x) - z2 * (e * z1)) + (z1 * y - z2 * x) := by
    rw [left_distrib' z1 (d + e * x) y, left_distrib' z1 d (e * x),
        left_distrib' z2 (d + e * z1) x, left_distrib' z2 d (e * z1)]
    have h1 : (z1 * d + z1 * (e * x) + z1 * y) - (z2 * d + z2 * (e * z1) + z2 * x) =
        (z1 * d - z2 * d) + (z1 * (e * x) - z2 * (e * z1)) + (z1 * y - z2 * x) := by
      rw [sub_def', neg_add', neg_add', hadd3, ← sub_def', ← sub_def', ← sub_def']
    rw [h1, sub_def', neg_add']
    let qL := sAdd (sAdd (sAdd pV0 pV1) pV2) (sAdd pV3 pV4)
    let qR := sAdd (sAdd (sAdd (sAdd pV0 pV3) pV4) pV1) pV2
    have hchk : sSub qL qR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := z1 * d - z2 * d) (x1 := z1 * (e * x) - z2 * (e * z1))
      (x2 := z1 * y - z2 * x) (x3 := -(b * (x - z1))) (x4 := -(g * (y - x))) hchk
    simp only [qL, qR, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
  have hzero : (y - x) * (d + b - g + x + y) - (δ2 * (d + e * z1 + x) - δ1 * (d + b + y)) = 0 := by
    rw [hL, hd_p, hb_p, hg_p, he_p, hxy_p, ← hR, hsub, sub_self']
  have hfin := congrArg (· + (δ2 * (d + e * z1 + x) - δ1 * (d + b + y))) hzero
  rw [sub_def', add_assoc', add_left_neg', add_zero', zero_add'] at hfin
  exact hfin

/-- Uniform approximate period-2 elimination for Quadrant 2 Subcase II.1 (`a > d`, `b > e`, `g < 1`). -/
theorem quadrant2_sub1_approx_period2 {a b g d e m M : R}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hg : 0 ≤ g)
    (heq : a + b + g = d + e + 1) (ha_gt_d : d < a) (hb_gt_e : e < b) (hg_lt1 : g < 1)
    (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C : R, 0 < C ∧ ∀ x y : R, m ≤ x → x ≤ M → m ≤ y → y ≤ M → normF a b g d e x y ≤ M →
      let z1 := normF a b g d e x y
      let z2 := normF a b g d e z1 x
      absR (x - 1) ≤ C * (absR (z1 - y) + absR (z2 - x)) ∧
      absR (y - 1) ≤ C * (absR (z1 - y) + absR (z2 - x)) := by
  have ha : 0 < a := lt_of_le_of_lt' hd ha_gt_d
  have hb : 0 < b := lt_of_le_of_lt' he hb_gt_e
  have hM : 0 < M := lt_of_lt_of_le' hm hmM
  let Dmax := d + e * M + M
  have hDmax : 0 < Dmax := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hM))) hM
  let K := Dmax + (d + b + M)
  have hK_pos : 0 < K := add_pos' hDmax (add_pos' (add_pos_of_nonneg_of_pos' hd hb) hM)
  have hC1_ex : ∃ C1 : R, 0 < C1 ∧
      ∀ x y : R, m ≤ x → x ≤ M → m ≤ y → y ≤ M → normF a b g d e x y ≤ M →
        absR (y - x) ≤ C1 * (absR (normF a b g d e x y - y) + absR (normF a b g d e (normF a b g d e x y) x - x)) := by
    cases lt_or_ge' e 1 with
    | inr he_ge1 =>
      have hbg_pos : 0 < b - g := sub_pos_of_lt' (lt_trans' hg_lt1 (lt_of_le_of_lt' he_ge1 hb_gt_e))
      refine ⟨K / (b - g), div_pos' hK_pos hbg_pos, fun x y hmx hxM hmy hyM hz1M => ?_⟩
      let z1 := normF a b g d e x y; let z2 := normF a b g d e z1 x
      let δ1 := z1 - y; let δ2 := z2 - x
      have hx : 0 < x := lt_of_lt_of_le' hm hmx
      have hy : 0 < y := lt_of_lt_of_le' hm hmy
      have hD1 : 0 < d + e * x + y := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hx))) hy
      have hz1_pos : 0 < z1 := div_pos' (add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' ha (mul_nonneg' (le_of_lt' hb) (le_of_lt' hx))) (mul_nonneg' hg (le_of_lt' hy))) hD1
      have hD2 : 0 < d + e * z1 + x := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hz1_pos))) hx
      have h1 : z1 * (d + e * x + y) = a + b * x + g * y := div_mul_cancel' (ne_of_gt' hD1)
      have h2 : z2 * (d + e * z1 + x) = a + b * z1 + g * x := div_mul_cancel' (ne_of_gt' hD2)
      have hE2 : (y - x) * (d + b - g + x + y) = δ2 * (d + e * z1 + x) - δ1 * (d + b + y) :=
        approx_p2_E2 h1 h2
      have hD2_le : d + e * z1 + x ≤ Dmax := add_le_add' (add_le_add_left' (mul_le_mul_of_nonneg_left' hz1M he) d) hxM
      have hE2_abs : absR ((y - x) * (d + b - g + x + y)) ≤ K * (absR δ1 + absR δ2) := by
        rw [hE2, sub_def']
        have ht := absR_add_le' (δ2 * (d + e * z1 + x)) (-(δ1 * (d + b + y)))
        rw [absR_neg', absR_mul', absR_mul', absR_of_nonneg' (le_of_lt' hD2),
            absR_of_nonneg' (le_of_lt' (add_pos' (add_pos_of_nonneg_of_pos' hd hb) hy))] at ht
        have h2a : absR δ2 * (d + e * z1 + x) ≤ K * absR δ2 := by
          rw [mul_comm' K (absR δ2)]; apply mul_le_mul_of_nonneg_left' _ (absR_nonneg' δ2)
          have h := add_le_add_left' (le_of_lt' (add_pos' (add_pos_of_nonneg_of_pos' hd hb) hM)) Dmax
          rw [add_zero'] at h; exact le_trans' hD2_le h
        have h3a : absR δ1 * (d + b + y) ≤ K * absR δ1 := by
          rw [mul_comm' K (absR δ1)]; apply mul_le_mul_of_nonneg_left' _ (absR_nonneg' δ1)
          have h := add_le_add_right' (le_of_lt' hDmax) (d + b + M)
          rw [zero_add'] at h; exact le_trans' (add_le_add_left' hyM (d + b)) h
        rw [left_distrib' K (absR δ1) (absR δ2), add_comm' (K * absR δ1)]; exact le_trans' ht (add_le_add' h2a h3a)
      have hfac_ge : b - g ≤ d + b - g + x + y := by
        have h1 : b - g ≤ d + b - g := by
          rw [sub_def', sub_def', add_assoc' d b (-g)]; have h := add_le_add_right' hd (b + -g); rw [zero_add'] at h; exact h
        have h2 := add_le_add_left' (le_of_lt' (add_pos' hx hy)) (d + b - g)
        rw [add_zero', ← add_assoc' (d + b - g) x y] at h2; exact le_trans' h1 h2
      rw [absR_mul', absR_of_nonneg' (le_of_lt' (lt_of_lt_of_le' hbg_pos hfac_ge))] at hE2_abs
      have h1a : absR (y - x) * (b - g) ≤ K * (absR δ1 + absR δ2) :=
        le_trans' (mul_le_mul_of_nonneg_left' hfac_ge (absR_nonneg' (y - x))) hE2_abs
      rw [div_mul_eq_mul_div']; exact (le_div_iff' hbg_pos).mpr h1a
    | inl he_lt1 =>
      refine ⟨(M * K + M * Dmax) / a, div_pos' (add_pos' (mul_pos' hM hK_pos) (mul_pos' hM hDmax)) ha,
        fun x y hmx hxM hmy hyM hz1M => ?_⟩
      let z1 := normF a b g d e x y; let z2 := normF a b g d e z1 x
      let δ1 := z1 - y; let δ2 := z2 - x
      have hx : 0 < x := lt_of_lt_of_le' hm hmx
      have hy : 0 < y := lt_of_lt_of_le' hm hmy
      have hD1 : 0 < d + e * x + y := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hx))) hy
      have hz1_pos : 0 < z1 := div_pos' (add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' ha (mul_nonneg' (le_of_lt' hb) (le_of_lt' hx))) (mul_nonneg' hg (le_of_lt' hy))) hD1
      have hD2 : 0 < d + e * z1 + x := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hz1_pos))) hx
      have h1 : z1 * (d + e * x + y) = a + b * x + g * y := div_mul_cancel' (ne_of_gt' hD1)
      have h2 : z2 * (d + e * z1 + x) = a + b * z1 + g * x := div_mul_cancel' (ne_of_gt' hD2)
      have hE1 : y * (d + e * x + y) - (a + b * x + g * y) = -δ1 * (d + e * x + y) := by
        rw [← h1, ← sub_mul']; congr 1; show y - z1 = -(z1 - y); rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      have hE2 : (y - x) * (d + b - g + x + y) = δ2 * (d + e * z1 + x) - δ1 * (d + b + y) :=
        approx_p2_E2 h1 h2
      have hD1_le : d + e * x + y ≤ Dmax := add_le_add' (add_le_add_left' (mul_le_mul_of_nonneg_left' hxM he) d) hyM
      have hD2_le : d + e * z1 + x ≤ Dmax := add_le_add' (add_le_add_left' (mul_le_mul_of_nonneg_left' hz1M he) d) hxM
      have hE2_abs : absR ((y - x) * (d + b - g + x + y)) ≤ K * (absR δ1 + absR δ2) := by
        rw [hE2, sub_def']
        have ht := absR_add_le' (δ2 * (d + e * z1 + x)) (-(δ1 * (d + b + y)))
        rw [absR_neg', absR_mul', absR_mul', absR_of_nonneg' (le_of_lt' hD2),
            absR_of_nonneg' (le_of_lt' (add_pos' (add_pos_of_nonneg_of_pos' hd hb) hy))] at ht
        have h2a : absR δ2 * (d + e * z1 + x) ≤ K * absR δ2 := by
          rw [mul_comm' K (absR δ2)]; apply mul_le_mul_of_nonneg_left' _ (absR_nonneg' δ2)
          have h := add_le_add_left' (le_of_lt' (add_pos' (add_pos_of_nonneg_of_pos' hd hb) hM)) Dmax
          rw [add_zero'] at h; exact le_trans' hD2_le h
        have h3a : absR δ1 * (d + b + y) ≤ K * absR δ1 := by
          rw [mul_comm' K (absR δ1)]; apply mul_le_mul_of_nonneg_left' _ (absR_nonneg' δ1)
          have h := add_le_add_right' (le_of_lt' hDmax) (d + b + M)
          rw [zero_add'] at h; exact le_trans' (add_le_add_left' hyM (d + b)) h
        rw [left_distrib' K (absR δ1) (absR δ2), add_comm' (K * absR δ1)]; exact le_trans' ht (add_le_add' h2a h3a)
      have hpos_fac : a ≤ (1 - e) * (x * y) + a + b * (x + y) := by
        have h1 := add_le_add_right' (mul_nonneg' (le_of_lt' (sub_pos_of_lt' he_lt1)) (le_of_lt' (mul_pos' hx hy))) a
        rw [zero_add'] at h1
        have h2 := add_le_add_left' (mul_nonneg' (le_of_lt' hb) (le_of_lt' (add_pos' hx hy))) ((1 - e) * (x * y) + a)
        rw [add_zero'] at h2; exact le_trans' h1 h2
      have hfac_pos : 0 < (1 - e) * (x * y) + a + b * (x + y) := lt_of_lt_of_le' ha hpos_fac
      have hid_e : (y - x) * ((1 - e) * (x * y) + a + b * (x + y)) =
          y * ((y - x) * (d + b - g + x + y)) + (y - x) * (δ1 * (d + e * x + y)) := by
        have hinner : (1 - e) * (x * y) + a + b * (x + y) =
            y * (d + b - g + x + y) - (y * (d + e * x + y) - (a + b * x + g * y)) := by
          have h1 : y * (d + b - g + x + y) - y * (d + e * x + y) = y * (b - g + x - e * x) := by
            rw [← mul_sub']; congr 1
            let qL := sSub (sAdd (sAdd (sAdd pV0 pV1) pV2) pV3) (sAdd (sAdd pV0 pV4) pV3)
            let qR := sSub (sAdd pV1 pV2) pV4
            have hchk : sSub qL qR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := b - g) (x2 := x) (x3 := y) (x4 := e * x) hchk
            simp only [qL, qR, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
            have hbg : d + b - g = d + (b - g) := by rw [sub_def', sub_def', add_assoc']
            rw [hbg]; exact hev
          have hsubsub : ∀ u v w : R, u - (v - w) = (u - v) + w := by
            intro u v w; rw [sub_def', sub_def', neg_add', neg_neg', ← add_assoc', ← sub_def']
          rw [hsubsub, h1]
          have h2 : y * (b - g + x - e * x) + (a + b * x + g * y) = (1 - e) * (x * y) + a + b * (x + y) := by
            rw [sub_def' (b - g + x) (e * x), left_distrib' y (b - g + x) (-(e * x)),
                left_distrib' y (b - g) x, mul_sub' y b g]
            have hgy_can : (y * b - y * g + y * x + y * -(e * x)) + (a + b * x + g * y) =
                (y * b + y * x - y * (e * x)) + (a + b * x) := by
              rw [mul_neg', mul_comm' g y]
              let rL := sAdd (sAdd (sAdd (sSub pV0 pV1) pV2) (sNeg pV3)) (sAdd pV4 pV1)
              let rR := sAdd (sSub (sAdd pV0 pV2) pV3) pV4
              have hchk : sSub rL rR = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := y * b) (x1 := y * g) (x2 := y * x) (x3 := y * (e * x)) (x4 := a + b * x) hchk
              simp only [rL, rR, eval_sAdd, eval_sSub, eval_sNeg, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
              exact hev
            rw [hgy_can]
            let rL := sAdd (sSub (sAdd (sMul pV1 pV3) (sMul pV1 pV0)) (sMul pV1 (sMul pV4 pV0))) (sAdd pV2 (sMul pV3 pV0))
            let rR := sAdd (sAdd (sMul (sSub pC1 pV4) (sMul pV0 pV1)) pV2) (sMul pV3 (sAdd pV0 pV1))
            have hchk : sSub rL rR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := a) (x3 := b) (x4 := e) hchk
            simp only [rL, rR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
            exact hev
          exact h2.symm
        rw [hinner, hE1, neg_mul', sub_def' (y * (d + b - g + x + y)), neg_neg', left_distrib',
            mul_comm' (y - x) (y * (d + b - g + x + y)),
            mul_assoc' y (d + b - g + x + y) (y - x), mul_comm' (d + b - g + x + y) (y - x)]
      have hyx_le_M : absR (y - x) ≤ M := by
        apply absR_le_of_le_of_neg_le'
        · have h := add_le_add_left' (by have h' := neg_le_neg' (le_of_lt' hx); rw [neg_zero'] at h'; exact h') y
          rw [add_zero'] at h; exact le_trans' h hyM
        · have hneg : -(y - x) = x - y := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [hneg]
          have h := add_le_add_left' (by have h' := neg_le_neg' (le_of_lt' hy); rw [neg_zero'] at h'; exact h') x
          rw [add_zero'] at h; exact le_trans' h hxM
      have habs_tot : absR (y - x) * a ≤ (M * K + M * Dmax) * (absR δ1 + absR δ2) := by
        have h1 : absR (y - x) * a ≤ absR ((y - x) * ((1 - e) * (x * y) + a + b * (x + y))) := by
          rw [absR_mul', absR_of_nonneg' (le_of_lt' hfac_pos)]
          exact mul_le_mul_of_nonneg_left' hpos_fac (absR_nonneg' (y - x))
        rw [hid_e] at h1
        have h2 : absR (y * ((y - x) * (d + b - g + x + y)) + (y - x) * (δ1 * (d + e * x + y))) ≤
            M * (K * (absR δ1 + absR δ2)) + M * (absR δ1 * Dmax) := by
          have ht := absR_add_le' (y * ((y - x) * (d + b - g + x + y))) ((y - x) * (δ1 * (d + e * x + y)))
          have ha1 : absR (y * ((y - x) * (d + b - g + x + y))) ≤ M * (K * (absR δ1 + absR δ2)) := by
            rw [absR_mul', absR_of_nonneg' (le_of_lt' hy)]
            exact le_trans' (mul_le_mul_of_nonneg_right' hyM (absR_nonneg' _))
              (mul_le_mul_of_nonneg_left' hE2_abs (le_of_lt' hM))
          have ha2 : absR ((y - x) * (δ1 * (d + e * x + y))) ≤ M * (absR δ1 * Dmax) := by
            rw [absR_mul', absR_mul', absR_of_nonneg' (le_of_lt' hD1)]
            exact le_trans' (mul_le_mul_of_nonneg_right' hyx_le_M (mul_nonneg' (absR_nonneg' δ1) (le_of_lt' hD1)))
              (mul_le_mul_of_nonneg_left' (mul_le_mul_of_nonneg_left' hD1_le (absR_nonneg' δ1)) (le_of_lt' hM))
          exact le_trans' ht (add_le_add' ha1 ha2)
        have h3 : M * (K * (absR δ1 + absR δ2)) + M * (absR δ1 * Dmax) ≤
            (M * K + M * Dmax) * (absR δ1 + absR δ2) := by
          rw [right_distrib' (M * K) (M * Dmax) (absR δ1 + absR δ2), mul_assoc' M K, mul_assoc' M Dmax]
          apply add_le_add_left'
          apply mul_le_mul_of_nonneg_left' _ (le_of_lt' hM)
          rw [mul_comm' (absR δ1) Dmax]
          have h := add_le_add_left' (absR_nonneg' δ2) (absR δ1); rw [add_zero'] at h
          exact mul_le_mul_of_nonneg_left' h (le_of_lt' hDmax)
        exact le_trans' h1 (le_trans' h2 h3)
      rw [div_mul_eq_mul_div']; exact (le_div_iff' ha).mpr habs_tot
  rcases hC1_ex with ⟨C1, hC1_pos, hyx_le_all⟩
  let C2 := ((C1 + 1) * Dmax + (g + M) * C1) / a
  have hC2_pos : 0 < C2 := div_pos'
    (add_pos' (mul_pos' (add_pos' hC1_pos zero_lt_one') hDmax)
      (mul_pos' (add_pos_of_nonneg_of_pos' hg hM) hC1_pos)) ha
  refine ⟨C1 + C2, add_pos' hC1_pos hC2_pos, fun x y hmx hxM hmy hyM hz1M => ?_⟩
  intro z1 z2
  have hyx_le := hyx_le_all x y hmx hxM hmy hyM hz1M
  have hx : 0 < x := lt_of_lt_of_le' hm hmx
  have hy : 0 < y := lt_of_lt_of_le' hm hmy
  have hD1 : 0 < d + e * x + y := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hx))) hy
  have h1 : z1 * (d + e * x + y) = a + b * x + g * y := div_mul_cancel' (ne_of_gt' hD1)
  have hD1_le : d + e * x + y ≤ Dmax := add_le_add' (add_le_add_left' (mul_le_mul_of_nonneg_left' hxM he) d) hyM
  let δ1 := z1 - y; let δ2 := z2 - x
  have hx1_id : (x - 1) * (a + (e + 1) * x) =
      (x - y - δ1) * (d + e * x + y) + (g - x) * (y - x) := by
    have hL : (x - 1) * (a + (e + 1) * x) = x * (d + e * x + x) - (a + b * x + g * x) := by
      have hbg : b + g = d + e + 1 - a := by
        have h := congrArg (· - a) heq
        have hL' : a + b + g - a = b + g := by
          rw [add_assoc' a b g, add_comm' a (b + g), sub_def', add_assoc', add_right_neg', add_zero']
        rw [hL'] at h; exact h
      have hsub_eq : a + b * x + g * x = a + (b + g) * x := by rw [right_distrib', add_assoc']
      rw [hsub_eq, hbg]
      let pL := sMul (sSub pV0 pC1) (sAdd pV1 (sMul (sAdd pV3 pC1) pV0))
      let pR := sSub (sMul pV0 (sAdd (sAdd pV2 (sMul pV3 pV0)) pV0))
        (sAdd pV1 (sMul (sSub (sAdd (sAdd pV2 pV3) pC1) pV1) pV0))
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := a) (x2 := d) (x3 := e) (x4 := 0) hchk
      simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
      exact hev
    rw [hL]
    have hsub1 : a + b * x + g * x = z1 * (d + e * x + y) - g * (y - x) := by
      rw [h1, mul_sub']
      let pL := sAdd pV0 (sMul pV1 pV2)
      let pR := sSub (sAdd pV0 (sMul pV1 pV3)) (sSub (sMul pV1 pV3) (sMul pV1 pV2))
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a + b * x) (x1 := g) (x2 := x) (x3 := y) (x4 := 0) hchk
      simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
    rw [hsub1]
    have hxz1 : x - y - δ1 = x - z1 := by
      show x - y - (z1 - y) = x - z1
      let pL := sSub (sSub pV0 pV1) (sSub pV2 pV1)
      let pR := sSub pV0 pV2
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := z1) (x3 := 0) (x4 := 0) hchk
      simp only [pL, pR, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
    rw [hxz1]
    let pL := sSub (sMul pV0 (sAdd pV4 pV0)) (sSub (sMul pV2 (sAdd pV4 pV1)) (sMul pV3 (sSub pV1 pV0)))
    let pR := sAdd (sMul (sSub pV0 pV2) (sAdd pV4 pV1)) (sMul (sSub pV3 pV0) (sSub pV1 pV0))
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := z1) (x3 := g) (x4 := d + e * x) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
    exact hev
  have haex_ge : a ≤ a + (e + 1) * x := by
    have h := add_le_add_left' (mul_nonneg' (le_of_lt' (add_pos_of_nonneg_of_pos' he zero_lt_one')) (le_of_lt' hx)) a
    rw [add_zero'] at h; exact h
  have hgx_abs : absR (g - x) ≤ g + M := by
    rw [sub_def']
    have h := absR_add_le' g (-x)
    rw [absR_of_nonneg' hg, absR_neg', absR_of_nonneg' (le_of_lt' hx)] at h
    exact le_trans' h (add_le_add_left' hxM g)
  have hx1_abs : absR (x - 1) * a ≤ ((C1 + 1) * Dmax + (g + M) * C1) * (absR δ1 + absR δ2) := by
    have h1a : absR (x - 1) * a ≤ absR ((x - 1) * (a + (e + 1) * x)) := by
      rw [absR_mul', absR_of_nonneg' (le_of_lt' (lt_of_lt_of_le' ha haex_ge))]
      exact mul_le_mul_of_nonneg_left' haex_ge (absR_nonneg' (x - 1))
    rw [hx1_id] at h1a
    have hxy_abs : absR (x - y) = absR (y - x) := by
      rw [← absR_neg' (y - x)]; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
    have h2 : absR ((x - y - δ1) * (d + e * x + y)) ≤ (C1 + 1) * Dmax * (absR δ1 + absR δ2) := by
      rw [absR_mul', absR_of_nonneg' (le_of_lt' hD1)]
      have h3 : absR (x - y - δ1) ≤ (C1 + 1) * (absR δ1 + absR δ2) := by
        rw [sub_def']
        have ht := absR_add_le' (x - y) (-δ1)
        rw [hxy_abs, absR_neg'] at ht
        have hδ1_le : absR δ1 ≤ 1 * (absR δ1 + absR δ2) := by
          rw [one_mul']; have h := add_le_add_left' (absR_nonneg' δ2) (absR δ1); rw [add_zero'] at h; exact h
        rw [right_distrib']
        exact le_trans' ht (add_le_add' hyx_le hδ1_le)
      have h4 := le_trans' (mul_le_mul_of_nonneg_right' h3 (le_of_lt' hD1))
        (mul_le_mul_of_nonneg_left' hD1_le (mul_nonneg' (le_of_lt' (add_pos' hC1_pos zero_lt_one')) (add_nonneg' (absR_nonneg' δ1) (absR_nonneg' δ2))))
      have hR : (C1 + 1) * (absR δ1 + absR δ2) * Dmax = (C1 + 1) * Dmax * (absR δ1 + absR δ2) := by
        rw [mul_assoc', mul_comm' (absR δ1 + absR δ2), ← mul_assoc']
      rw [hR] at h4; exact h4
    have h3 : absR ((g - x) * (y - x)) ≤ (g + M) * C1 * (absR δ1 + absR δ2) := by
      rw [absR_mul']
      have h4 := le_trans' (mul_le_mul_of_nonneg_right' hgx_abs (absR_nonneg' (y - x)))
        (mul_le_mul_of_nonneg_left' hyx_le (le_of_lt' (add_pos_of_nonneg_of_pos' hg hM)))
      rw [← mul_assoc'] at h4; exact h4
    rw [right_distrib']
    exact le_trans' h1a (le_trans' (absR_add_le' _ _) (add_le_add' h2 h3))
  have hx1_le : absR (x - 1) ≤ C2 * (absR δ1 + absR δ2) := by
    rw [div_mul_eq_mul_div']; exact (le_div_iff' ha).mpr hx1_abs
  have hy1_le : absR (y - 1) ≤ (C1 + C2) * (absR δ1 + absR δ2) := by
    have hsplit : y - 1 = (y - x) + (x - 1) := by
      rw [sub_def', sub_def', sub_def', add_assoc', ← add_assoc' (-x) x (-1), add_left_neg', zero_add']
    rw [hsplit, right_distrib']
    exact le_trans' (absR_add_le' (y - x) (x - 1)) (add_le_add' hyx_le hx1_le)
  have hC2_le : C2 ≤ C1 + C2 := by have h := add_le_add_right' (le_of_lt' hC1_pos) C2; rw [zero_add'] at h; exact h
  exact ⟨le_trans' hx1_le (mul_le_mul_of_nonneg_right' hC2_le (add_nonneg' (absR_nonneg' δ1) (absR_nonneg' δ2))), hy1_le⟩

set_option maxHeartbeats 1000000 in
/-- Complete proof of convergence in Quadrant 2 Subcase II.1 (`b > e`, `g < 1`, `a > d`). -/
theorem quadrant2_sub1_converges {a b g d e : R} {u : Nat → R}
    (hchk_2i : ok4 p_2i = true) (hchk_2ii : ok4 p_2ii = true)
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hg : 0 ≤ g) (hd : 0 ≤ d) (he : 0 ≤ e)
    (heq : a + b + g = d + e + 1) (hdeg : 0 < d + e + g)
    (ha_gt_d : d < a) (hb_gt_e : e < b) (hg_lt1 : g < 1)
    (hu_pos : ∀ n, 0 < u n)
    (hrec : ∀ n, u (n + 2) = normF a b g d e (u (n + 1)) (u n)) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (u n - 1) < ε := by
  let A := a - d
  have hA : 0 < A := sub_pos_of_lt' ha_gt_d
  let B := (b - e) / A
  let C := 1 + B
  let d' := d / A
  let e' := e / A
  let g' := g / A
  have hB : 0 < B := div_pos' (sub_pos_of_lt' hb_gt_e) hA
  have hC : 0 < C := add_pos' zero_lt_one' hB
  have hd' : 0 ≤ d' := div_nonneg' hd hA
  have he' : 0 ≤ e' := div_nonneg' he hA
  have hg' : 0 ≤ g' := div_nonneg' hg hA
  have hdeg' : 0 < d' + e' + g' := by
    show 0 < d / A + e / A + g / A
    rw [← add_div', ← add_div']; exact div_pos' hdeg hA
  have hC_eq : C = (1 - g) / A := by
    have hmul : C * A = 1 - g := by
      show (1 + (b - e) / A) * A = 1 - g
      rw [right_distrib', one_mul', div_mul_cancel' (ne_of_gt' hA)]
      dsimp only [A]
      have h := congrArg (fun t => t - d - e - g) heq
      have hL : a + b + g - d - e - g = (a - d) + (b - e) := by
        let pL := sSub (sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV3) pV4) pV2
        let pR := sAdd (sSub pV0 pV3) (sSub pV1 pV4)
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := d) (x4 := e) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
      have hR : d + e + 1 - d - e - g = 1 - g := by
        let pL := sSub (sSub (sSub (sAdd (sAdd pV0 pV1) pC1) pV0) pV1) pV2
        let pR := sSub pC1 pV2
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := g) (x3 := 0) (x4 := 0) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
      rw [hL, hR] at h; exact h
    have hdiv := congrArg (· / A) hmul
    change C * A / A = (1 - g) / A at hdiv
    rw [mul_div_cancel_right' (ne_of_gt' hA)] at hdiv; exact hdiv
  have hnorm_eq : ∀ x y : R, 0 < x → 0 < y →
      normF a b g d e x y = (1 + B * x + (d' + e' * x + g' * y)) / (C * y + (d' + e' * x + g' * y)) := by
    intro x y hx hy
    have hden1 : 0 < d + e * x + y := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hx))) hy
    have hNum : (1 + B * x + (d' + e' * x + g' * y)) * A = a + b * x + g * y := by
      rw [right_distrib', right_distrib', right_distrib', right_distrib', one_mul']
      have ha1 : B * x * A = (b - e) * x := by
        show (b - e) / A * x * A = (b - e) * x
        rw [mul_comm' ((b - e) / A) x, mul_assoc', div_mul_cancel' (ne_of_gt' hA), mul_comm']
      have ha2 : d' * A = d := div_mul_cancel' (ne_of_gt' hA)
      have ha3 : e' * x * A = e * x := by
        show e / A * x * A = e * x
        rw [mul_comm' (e / A) x, mul_assoc', div_mul_cancel' (ne_of_gt' hA), mul_comm']
      have ha4 : g' * y * A = g * y := by
        show g / A * y * A = g * y
        rw [mul_comm' (g / A) y, mul_assoc', div_mul_cancel' (ne_of_gt' hA), mul_comm']
      rw [ha1, ha2, ha3, ha4]
      show (a - d) + (b - e) * x + (d + e * x + g * y) = a + b * x + g * y
      let pL := sAdd (sAdd (sSub pV0 pV3) (sMul (sSub pV1 pV4) pV2)) (sAdd (sAdd pV3 (sMul pV4 pV2)) pV0)
      -- Use 5 vars: a, d, (b-e)*x, e*x, g*y -> wait (b-e)*x + e*x = b*x
      have hbe : (b - e) * x + e * x = b * x := by
        rw [sub_mul', sub_def', add_assoc', add_left_neg', add_zero']
      let qL := sAdd (sAdd (sSub pV0 pV1) pV2) (sAdd (sAdd pV1 pV3) pV4)
      let qR := sAdd (sAdd pV0 (sAdd pV2 pV3)) pV4
      have hchk : sSub qL qR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := d) (x2 := (b - e) * x) (x3 := e * x) (x4 := g * y) hchk
      simp only [qL, qR, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
      rw [hev, hbe]
    have hDen : (C * y + (d' + e' * x + g' * y)) * A = d + e * x + y := by
      rw [right_distrib' (C * y), right_distrib' (d' + e' * x), right_distrib' d']
      have ha1 : C * y * A = (1 - g) * y := by
        rw [hC_eq, mul_comm' ((1 - g) / A) y, mul_assoc', div_mul_cancel' (ne_of_gt' hA), mul_comm']
      have ha2 : d' * A = d := div_mul_cancel' (ne_of_gt' hA)
      have ha3 : e' * x * A = e * x := by
        show e / A * x * A = e * x
        rw [mul_comm' (e / A) x, mul_assoc', div_mul_cancel' (ne_of_gt' hA), mul_comm']
      have ha4 : g' * y * A = g * y := by
        show g / A * y * A = g * y
        rw [mul_comm' (g / A) y, mul_assoc', div_mul_cancel' (ne_of_gt' hA), mul_comm']
      rw [ha1, ha2, ha3, ha4]
      have h1g : (1 - g) * y + g * y = y := by
        rw [sub_mul', one_mul', sub_def', add_assoc', add_left_neg', add_zero']
      let qL := sAdd pV0 (sAdd (sAdd pV1 pV2) pV3)
      let qR := sAdd (sAdd pV1 pV2) (sAdd pV0 pV3)
      have hchk : sSub qL qR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := (1 - g) * y) (x1 := d) (x2 := e * x) (x3 := g * y) (x4 := 0) hchk
      simp only [qL, qR, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
      rw [hev, h1g]
    have hden2 : C * y + (d' + e' * x + g' * y) ≠ 0 := by
      intro h0; rw [h0, zero_mul'] at hDen; exact ne_of_gt' hden1 hDen.symm
    unfold normF
    have h := div_mul_div' (1 + B * x + (d' + e' * x + g' * y)) (C * y + (d' + e' * x + g' * y)) A A hden2 (ne_of_gt' hA)
    rw [div_self' (ne_of_gt' hA), mul_one', hNum, hDen] at h; exact h.symm
  let r := B / C
  let s := 1 / B
  have hr : 0 < r := div_pos' hB hC
  have hs : 0 < s := div_pos' zero_lt_one' hB
  let V : Nat → R := fun k => Vlyness r s (u (k + 1)) (u k)
  let V0 := V 0
  have hV0_pos : 0 < V0 := Vlyness_pos hr hs (hu_pos 1) (hu_pos 0)
  let m0 := minR (r * s / V0) 1
  let M0 := maxR V0 1
  have hm0_pos : 0 < m0 := lt_min' (div_pos' (mul_pos' hr hs) hV0_pos) zero_lt_one'
  have hm0_le1 : m0 ≤ 1 := min_le_right' _ _
  have h1_leM0 : 1 ≤ M0 := le_max_right' _ _
  have hM0_pos : 0 < M0 := lt_of_lt_of_le' zero_lt_one' h1_leM0
  have hbox_of_V : ∀ k, V k ≤ V0 → m0 ≤ u k ∧ u k ≤ M0 ∧ m0 ≤ u (k + 1) ∧ u (k + 1) ≤ M0 := by
    intro k hVk
    have hb := Vlyness_bounds hr hs (hu_pos (k + 1)) (hu_pos k) hVk
    exact ⟨le_trans' (min_le_left' _ _) hb.2.2.2, le_trans' hb.2.1 (le_max_left' _ _),
           le_trans' (min_le_left' _ _) hb.2.2.1, le_trans' hb.1 (le_max_left' _ _)⟩
  -- Define greedy block sequence t : Nat → Nat with t 0 = 0, step = 1 if (u(k+2)-1)*(u(k+2)-u k) >= 0 else 2!
  let isTwoStep : Nat → Prop := fun k => (u (k + 2) - 1) * (u (k + 2) - u k) < 0
  let stepOf : Nat → Nat := fun k => if Classical.propDecidable (isTwoStep k) |>.decide then 2 else 1
  let t : Nat → Nat := fun j => Nat.rec 0 (fun _ k => k + stepOf k) j
  have ht_step : ∀ j, (¬ isTwoStep (t j) ∧ t (j + 1) = t j + 1) ∨ (isTwoStep (t j) ∧ t (j + 1) = t j + 2) := by
    intro j
    show (¬ isTwoStep (t j) ∧ t j + stepOf (t j) = t j + 1) ∨ (isTwoStep (t j) ∧ t j + stepOf (t j) = t j + 2)
    dsimp only [stepOf]
    cases h : (Classical.propDecidable (isTwoStep (t j))).decide with
    | true => exact Or.inr ⟨of_decide_eq_true h, rfl⟩
    | false => exact Or.inl ⟨of_decide_eq_false h, rfl⟩
  -- Constants for 1-step and 2-step drops!
  let Lmin := d' + (e' + g') * minR m0 1
  let Lmax := d' + (e' + g') * M0
  have hLmin_pos : 0 < Lmin := by
    have hm1 : 0 < minR m0 1 := lt_min' hm0_pos zero_lt_one'
    cases lt_or_ge' 0 d' with
    | inl hd_pos => exact add_pos_of_pos_of_nonneg' hd_pos (mul_nonneg' (add_nonneg' he' hg') (le_of_lt' hm1))
    | inr hd0 =>
      have hd_eq : d' = 0 := le_antisymm' hd0 hd'
      have heg_pos : 0 < e' + g' := by rw [hd_eq, zero_add'] at hdeg'; exact hdeg'
      exact add_pos_of_nonneg_of_pos' hd' (mul_pos' heg_pos hm1)
  let c1 := Lmin * r / (C * M0 * M0 * M0)
  have hc1_pos : 0 < c1 := div_pos' (mul_pos' hLmin_pos hr) (mul_pos' (mul_pos' (mul_pos' hC hM0_pos) hM0_pos) hM0_pos)
  let N2max := (1 + B * M0) * (B * (B * M0)) + B * (M0 * B * Lmax)
  let D2max := C * ((B * M0) * (B * M0)) + B * (M0 * B * Lmax)
  let Kden1 := (C * C) * M0 * M0 * ((B * M0) * (B * M0)) * N2max * D2max
  let c2i := Lmin * ((B * B) * (B * B)) / Kden1
  have hc2i_pos : 0 < c2i := by
    have hLmax_pos : 0 < Lmax :=
      lt_of_lt_of_le' hLmin_pos (add_le_add_left' (mul_le_mul_of_nonneg_left' (le_trans' (min_le_right' m0 1) h1_leM0) (add_nonneg' he' hg')) d')
    have hN2m : 0 < N2max := add_pos' (mul_pos' (add_pos' zero_lt_one' (mul_pos' hB hM0_pos)) (mul_pos' hB (mul_pos' hB hM0_pos)))
      (mul_pos' hB (mul_pos' (mul_pos' hM0_pos hB) hLmax_pos))
    have hD2m : 0 < D2max := add_pos' (mul_pos' hC (mul_pos' (mul_pos' hB hM0_pos) (mul_pos' hB hM0_pos)))
      (mul_pos' hB (mul_pos' (mul_pos' hM0_pos hB) hLmax_pos))
    exact div_pos' (mul_pos' hLmin_pos (mul_pos' (mul_pos' hB hB) (mul_pos' hB hB)))
      (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hC hC) hM0_pos) hM0_pos) (mul_pos' (mul_pos' hB hM0_pos) (mul_pos' hB hM0_pos))) hN2m) hD2m)
  let im := 1 / m0; let im2 := im * im; let im3 := im2 * im; let im4 := im2 * im2
  let N2max2 := im4 + B * im3 + (d' + e' + g') * im2
  let D2max2 := C * im + (d' + e' + g') * im2
  let Kden2 := C * im2 * N2max2 * D2max2 * (B * B)
  let c2ii := Lmin / Kden2
  have hc2ii_pos : 0 < c2ii := by
    have him : 0 < im := div_pos' zero_lt_one' hm0_pos
    have him2 : 0 < im2 := mul_pos' him him
    have him3 : 0 < im3 := mul_pos' him2 him
    have him4 : 0 < im4 := mul_pos' him2 him2
    have hN2 : 0 < N2max2 := add_pos' (add_pos' him4 (mul_pos' hB him3)) (mul_pos' hdeg' him2)
    have hD2 : 0 < D2max2 := add_pos' (mul_pos' hC him) (mul_pos' hdeg' him2)
    exact div_pos' hLmin_pos (mul_pos' (mul_pos' (mul_pos' (mul_pos' hC him2) hN2) hD2) (mul_pos' hB hB))
  -- Core step lemma: if V k <= V0, then either 1-step drop or 2-step drop!
  have hstep_drop : ∀ k, V k ≤ V0 →
      (¬ isTwoStep k → V (k + 1) ≤ V k ∧ c1 * (absR (u (k + 2) - 1) * absR (u (k + 2) - u k)) ≤ V k - V (k + 1)) ∧
      (isTwoStep k → V (k + 2) ≤ V k ∧
        ((1 < u (k + 2) ∧ u (k + 2) < u k ∧ c2i * ((u (k + 2) - 1) * (u (k + 2) - 1)) ≤ V k - V (k + 2)) ∨
         (u k < u (k + 2) ∧ u (k + 2) < 1 ∧ c2ii * (((1 - u (k + 2)) * (1 - u (k + 2))) * ((1 - u (k + 2)) * (1 - u (k + 2))) * ((1 - u (k + 2)) * (1 - u (k + 2)))) ≤ V k - V (k + 2)))) := by
    intro k hVk
    have hbk := hbox_of_V k hVk
    have hu2_eq : u (k + 2) = (1 + B * u (k + 1) + (d' + e' * u (k + 1) + g' * u k)) /
        (C * u k + (d' + e' * u (k + 1) + g' * u k)) := by
      rw [hrec k]; exact hnorm_eq (u (k + 1)) (u k) (hu_pos (k + 1)) (hu_pos k)
    have hu3_eq : u (k + 3) = (1 + B * u (k + 2) + (d' + e' * u (k + 2) + g' * u (k + 1))) /
        (C * u (k + 1) + (d' + e' * u (k + 2) + g' * u (k + 1))) := by
      rw [hrec (k + 1)]; exact hnorm_eq (u (k + 2)) (u (k + 1)) (hu_pos (k + 2)) (hu_pos (k + 1))
    have hL1_ge : Lmin ≤ d' + e' * u (k + 1) + g' * u k := by
      have h1 : (e' + g') * minR m0 1 ≤ e' * u (k + 1) + g' * u k := by
        rw [right_distrib']
        exact add_le_add' (mul_le_mul_of_nonneg_left' (le_trans' (min_le_left' m0 1) hbk.2.2.1) he')
          (mul_le_mul_of_nonneg_left' (le_trans' (min_le_left' m0 1) hbk.1) hg')
      show d' + (e' + g') * minR m0 1 ≤ d' + e' * u (k + 1) + g' * u k
      rw [add_assoc' d' (e' * u (k + 1)) (g' * u k)]; exact add_le_add_left' h1 d'
    have hL1_pos : 0 < d' + e' * u (k + 1) + g' * u k := lt_of_lt_of_le' hLmin_pos hL1_ge
    constructor
    · intro hnot
      have hprod_nn : 0 ≤ (u (k + 2) - 1) * (u (k + 2) - u k) := by
        cases lt_or_ge' ((u (k + 2) - 1) * (u (k + 2) - u k)) 0 with
        | inl h => exact absurd h hnot
        | inr h => exact h
      have hVdiff : V k - V (k + 1) =
          (d' + e' * u (k + 1) + g' * u k) * (u (k + 1) + r) * (u (k + 2) - 1) * (u (k + 2) - u k) /
          (C * u (k + 1) * u k * u (k + 2)) := by
        show Vlyness r s (u (k + 1)) (u k) - Vlyness r s (u (k + 2)) (u (k + 1)) = _
        have h := Vlyness_step_eq hB hL1_pos (hu_pos (k + 1)) (hu_pos k)
        dsimp only at h
        rw [← hu2_eq] at h; exact h
      have hden_pos : 0 < C * u (k + 1) * u k * u (k + 2) :=
        mul_pos' (mul_pos' (mul_pos' hC (hu_pos (k + 1))) (hu_pos k)) (hu_pos (k + 2))
      have hdrop_nn : 0 ≤ V k - V (k + 1) := by
        rw [hVdiff, mul_assoc' ((d' + e' * u (k + 1) + g' * u k) * (u (k + 1) + r)) (u (k + 2) - 1) (u (k + 2) - u k)]
        exact div_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' hL1_pos) (le_of_lt' (add_pos' (hu_pos (k + 1)) hr))) hprod_nn) hden_pos
      have hVk1_le : V (k + 1) ≤ V k := le_of_sub_nonneg' hdrop_nn
      have hbk1 := hbox_of_V (k + 1) (le_trans' hVk1_le hVk)
      refine ⟨hVk1_le, ?_⟩
      rw [hVdiff, mul_assoc' ((d' + e' * u (k + 1) + g' * u k) * (u (k + 1) + r)) (u (k + 2) - 1) (u (k + 2) - u k)]
      have habs_eq : absR (u (k + 2) - 1) * absR (u (k + 2) - u k) = (u (k + 2) - 1) * (u (k + 2) - u k) := by
        rw [← absR_mul', absR_of_nonneg' hprod_nn]
      rw [habs_eq]
      have hnum_le : Lmin * r ≤ (d' + e' * u (k + 1) + g' * u k) * (u (k + 1) + r) := by
        have hr_le : r ≤ u (k + 1) + r := by have h := add_le_add_right' (le_of_lt' (hu_pos (k + 1))) r; rw [zero_add'] at h; exact h
        exact le_trans' (mul_le_mul_of_nonneg_right' hL1_ge (le_of_lt' hr))
          (mul_le_mul_of_nonneg_left' hr_le (le_of_lt' hL1_pos))
      have hden_le : C * u (k + 1) * u k * u (k + 2) ≤ C * M0 * M0 * M0 := by
        have h1 := mul_le_mul_of_nonneg_left' hbk.2.2.2 (le_of_lt' hC)
        have h2 := le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' (hu_pos k))) (mul_le_mul_of_nonneg_left' hbk.2.1 (le_of_lt' (mul_pos' hC hM0_pos)))
        exact le_trans' (mul_le_mul_of_nonneg_right' h2 (le_of_lt' (hu_pos (k + 2)))) (mul_le_mul_of_nonneg_left' hbk1.2.2.2 (le_of_lt' (mul_pos' (mul_pos' hC hM0_pos) hM0_pos)))
      have hfrac_le : c1 ≤ (d' + e' * u (k + 1) + g' * u k) * (u (k + 1) + r) / (C * u (k + 1) * u k * u (k + 2)) :=
        le_trans' (div_le_div_of_nonneg_right' hnum_le (mul_pos' (mul_pos' (mul_pos' hC hM0_pos) hM0_pos) hM0_pos))
          (div_le_div_of_nonneg_left' (mul_nonneg' (le_of_lt' hL1_pos) (le_of_lt' (add_pos' (hu_pos (k + 1)) hr))) hden_pos hden_le)
      rw [← div_mul_eq_mul_div']
      exact mul_le_mul_of_nonneg_right' hfrac_le hprod_nn
    · intro htwo
      -- Product (u(k+2)-1)*(u(k+2)-u k) < 0 => either 1 < u(k+2) < u k OR u k < u(k+2) < 1!
      have hcases : (1 < u (k + 2) ∧ u (k + 2) < u k) ∨ (u k < u (k + 2) ∧ u (k + 2) < 1) := by
        cases lt_or_ge' 1 (u (k + 2)) with
        | inl h1 =>
          have h2 : u (k + 2) < u k := by
            cases lt_or_ge' (u (k + 2)) (u k) with
            | inl h => exact h
            | inr hge =>
              have hnn := mul_nonneg' (le_of_lt' (sub_pos_of_lt' h1)) (sub_nonneg_of_le' hge)
              exact absurd htwo (not_lt_of_ge' hnn)
          exact Or.inl ⟨h1, h2⟩
        | inr h1 =>
          have h1lt : u (k + 2) < 1 := by
            cases lt_or_ge' (u (k + 2)) 1 with
            | inl h => exact h
            | inr hge =>
              have heq1 : u (k + 2) = 1 := le_antisymm' h1 hge
              change (u (k + 2) - 1) * (u (k + 2) - u k) < 0 at htwo
              rw [heq1, sub_self', zero_mul'] at htwo; exact absurd htwo (lt_irrefl' 0)
          have h2 : u k < u (k + 2) := by
            cases lt_or_ge' (u k) (u (k + 2)) with
            | inl h => exact h
            | inr hge =>
              have hnn : 0 ≤ (u (k + 2) - 1) * (u (k + 2) - u k) := by
                have hrew : (u (k + 2) - 1) * (u (k + 2) - u k) = (1 - u (k + 2)) * (u k - u (k + 2)) := by
                  have f1 : -(1 - u (k + 2)) = u (k + 2) - 1 := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
                  have f2 : -(u k - u (k + 2)) = u (k + 2) - u k := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
                  rw [← f1, ← f2, neg_mul', mul_neg', neg_neg']
                rw [hrew]; exact mul_nonneg' (le_of_lt' (sub_pos_of_lt' h1lt)) (sub_nonneg_of_le' hge)
              exact absurd htwo (not_lt_of_ge' hnn)
          exact Or.inr ⟨h2, h1lt⟩
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hdrop := Vlyness_two_step_sub1 hchk_2i hB hd' he' hg' hdeg' hm0_pos hbk.2.2.1 hbk.2.2.2 hbk.1 hbk.2.1
          (by rw [← hu2_eq]; exact h1) (by rw [← hu2_eq]; exact h2)
        dsimp only at hdrop
        rw [← hu2_eq, ← hu3_eq] at hdrop
        have hdrop_nn : 0 ≤ V k - V (k + 2) :=
          le_trans' (mul_nonneg' (le_of_lt' hc2i_pos) (sq_nonneg' (u (k + 2) - 1))) hdrop
        exact ⟨le_of_sub_nonneg' hdrop_nn, Or.inl ⟨h1, h2, hdrop⟩⟩
      · have hdrop := Vlyness_two_step_sub2 hchk_2ii hB hd' he' hg' hdeg' hm0_pos hbk.2.2.1 hbk.1
          (by rw [← hu2_eq]; exact h1) (by rw [← hu2_eq]; exact h2)
        dsimp only at hdrop
        rw [← hu2_eq, ← hu3_eq] at hdrop
        have hdrop_nn : 0 ≤ V k - V (k + 2) :=
          le_trans' (mul_nonneg' (le_of_lt' hc2ii_pos) (mul_nonneg' (mul_nonneg' (sq_nonneg' _) (sq_nonneg' _)) (sq_nonneg' _))) hdrop
        exact ⟨le_of_sub_nonneg' hdrop_nn, Or.inr ⟨h1, h2, hdrop⟩⟩
  -- Induction: V (t j) is monotonically decreasing and <= V0!
  have hVt_dec_and_le : ∀ j, V (t j) ≤ V0 ∧ V (t (j + 1)) ≤ V (t j) := by
    intro j; induction j with
    | zero =>
      have h0 : V (t 0) ≤ V0 := le_refl' V0
      refine ⟨h0, ?_⟩
      rcases ht_step 0 with ⟨hn, heq1⟩ | ⟨ht, heq2⟩
      · rw [heq1]; exact ((hstep_drop (t 0) h0).1 hn).1
      · rw [heq2]; exact ((hstep_drop (t 0) h0).2 ht).1
    | succ j ih =>
      have hle : V (t (j + 1)) ≤ V0 := le_trans' ih.2 ih.1
      refine ⟨hle, ?_⟩
      rcases ht_step (j + 1) with ⟨hn, heq1⟩ | ⟨ht, heq2⟩
      · rw [heq1]; exact ((hstep_drop (t (j + 1)) hle).1 hn).1
      · rw [heq2]; exact ((hstep_drop (t (j + 1)) hle).2 ht).1
  have hVt_lb : ∀ j, Vlyness r s 1 1 ≤ V (t j) := by
    intro j
    have h := Vlyness_ge_min hB (hu_pos (t j + 1)) (hu_pos (t j))
    have hnn : 0 ≤ (u (t j + 1) - 1) * (u (t j + 1) - 1) / u (t j + 1) +
        (u (t j) - 1) * (u (t j) - 1) / u (t j) :=
      add_nonneg' (div_nonneg' (sq_nonneg' _) (hu_pos _)) (div_nonneg' (sq_nonneg' _) (hu_pos _))
    exact le_of_sub_nonneg' (le_trans' hnn h)
  -- V (t j) converges monotonically to V_inf >= V(1, 1)!
  rcases monotone_dec_converges (fun j => (hVt_dec_and_le j).2) hVt_lb with ⟨Vinf, hVinf_lb, hVinf_ge, hVinf_conv⟩
  -- For any η > 0, there exists J such that for all j >= J, either |u(t j + 2) - 1| < η OR (1-step ∧ |u(t j + 2) - u(t j)| < η)!
  have hsmall_block : ∀ η : R, 0 < η → ∃ J : Nat, ∀ j : Nat, J ≤ j →
      absR (u (t j + 2) - 1) < η ∨ (t (j + 1) = t j + 1 ∧ absR (u (t j + 2) - u (t j)) < η) := by
    intro η hη
    let η2 := η * η
    let η6 := (η2 * η2) * η2
    let δ := minR (c1 * η2) (minR (c2i * η2) (c2ii * η6))
    have hδ_pos : 0 < δ := lt_min' (mul_pos' hc1_pos (mul_pos' hη hη))
      (lt_min' (mul_pos' hc2i_pos (mul_pos' hη hη)) (mul_pos' hc2ii_pos (mul_pos' (mul_pos' (mul_pos' hη hη) (mul_pos' hη hη)) (mul_pos' hη hη))))
    rcases hVinf_conv δ hδ_pos with ⟨J, hJ⟩
    refine ⟨J, fun j hj => ?_⟩
    have hdrop_lt : V (t j) - V (t (j + 1)) < δ := by
      have h1 : V (t j) < Vinf + δ := hJ j hj
      have h2 : Vinf ≤ V (t (j + 1)) := hVinf_lb (j + 1)
      have h3 := add_lt_add_of_lt_of_le' h1 (neg_le_neg' h2)
      have hR : Vinf + δ + -Vinf = δ := by rw [add_comm' Vinf δ, add_assoc', add_right_neg', add_zero']
      rw [hR] at h3; exact h3
    rcases ht_step j with ⟨hn, heq1⟩ | ⟨ht, heq2⟩
    · have hd := ((hstep_drop (t j) (hVt_dec_and_le j).1).1 hn).2
      rw [← heq1] at hd
      have hprod_lt : absR (u (t j + 2) - 1) * absR (u (t j + 2) - u (t j)) < η * η := by
        have h1 : c1 * (absR (u (t j + 2) - 1) * absR (u (t j + 2) - u (t j))) < c1 * (η * η) :=
          lt_of_le_of_lt' hd (lt_of_lt_of_le' hdrop_lt (min_le_left' _ _))
        have h2 := mul_lt_mul_of_pos_left' h1 (inv_pos' hc1_pos)
        rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hc1_pos), one_mul', ← mul_assoc', inv_mul_cancel' (ne_of_gt' hc1_pos), one_mul'] at h2
        exact h2
      cases lt_or_ge' (absR (u (t j + 2) - 1)) η with
      | inl h => exact Or.inl h
      | inr hge =>
        refine Or.inr ⟨heq1, ?_⟩
        cases lt_or_ge' (absR (u (t j + 2) - u (t j))) η with
        | inl h => exact h
        | inr hge2 =>
          have hmul := le_trans' (mul_le_mul_of_nonneg_right' hge (le_of_lt' hη)) (mul_le_mul_of_nonneg_left' hge2 (absR_nonneg' _))
          exact absurd hprod_lt (not_lt_of_ge' hmul)
    · left
      rcases ((hstep_drop (t j) (hVt_dec_and_le j).1).2 ht).2 with ⟨h1, _, hd⟩ | ⟨_, h2, hd⟩
      · rw [heq2] at hdrop_lt
        have hsq_lt : (u (t j + 2) - 1) * (u (t j + 2) - 1) < η * η := by
          have hlt := lt_of_le_of_lt' hd (lt_of_lt_of_le' hdrop_lt (le_trans' (min_le_right' _ _) (min_le_left' _ _)))
          dsimp only [η2] at hlt
          have hmul := mul_lt_mul_of_pos_left' hlt (inv_pos' hc2i_pos)
          rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hc2i_pos), one_mul', ← mul_assoc', inv_mul_cancel' (ne_of_gt' hc2i_pos), one_mul'] at hmul
          exact hmul
        rw [absR_of_nonneg' (le_of_lt' (sub_pos_of_lt' h1))]
        cases lt_or_ge' (u (t j + 2) - 1) η with
        | inl h => exact h
        | inr hge =>
          have hm := le_trans' (mul_le_mul_of_nonneg_right' hge (le_of_lt' hη)) (mul_le_mul_of_nonneg_left' hge (le_of_lt' (sub_pos_of_lt' h1)))
          exact absurd hsq_lt (not_lt_of_ge' hm)
      · rw [heq2] at hdrop_lt
        have h6_lt : ((1 - u (t j + 2)) * (1 - u (t j + 2))) * ((1 - u (t j + 2)) * (1 - u (t j + 2))) * ((1 - u (t j + 2)) * (1 - u (t j + 2))) < η6 := by
          have hlt := lt_of_le_of_lt' hd (lt_of_lt_of_le' hdrop_lt (le_trans' (min_le_right' _ _) (min_le_right' _ _)))
          have hmul := mul_lt_mul_of_pos_left' hlt (inv_pos' hc2ii_pos)
          rw [← mul_assoc' (F.inv c2ii) c2ii, inv_mul_cancel' (ne_of_gt' hc2ii_pos), one_mul',
              ← mul_assoc' (F.inv c2ii) c2ii, inv_mul_cancel' (ne_of_gt' hc2ii_pos), one_mul'] at hmul
          exact hmul
        have h1m : absR (u (t j + 2) - 1) = 1 - u (t j + 2) := by
          rw [← absR_neg']; have hf : -(u (t j + 2) - 1) = 1 - u (t j + 2) := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [hf, absR_of_nonneg' (le_of_lt' (sub_pos_of_lt' h2))]
        rw [h1m]
        cases lt_or_ge' (1 - u (t j + 2)) η with
        | inl h => exact h
        | inr hge =>
          have h2le : η * η ≤ (1 - u (t j + 2)) * (1 - u (t j + 2)) :=
            le_trans' (mul_le_mul_of_nonneg_right' hge (le_of_lt' hη)) (mul_le_mul_of_nonneg_left' hge (le_of_lt' (sub_pos_of_lt' h2)))
          have h4le : (η * η) * (η * η) ≤ ((1 - u (t j + 2)) * (1 - u (t j + 2))) * ((1 - u (t j + 2)) * (1 - u (t j + 2))) :=
            le_trans' (mul_le_mul_of_nonneg_right' h2le (sq_nonneg' η)) (mul_le_mul_of_nonneg_left' h2le (sq_nonneg' _))
          have h6le : η6 ≤ ((1 - u (t j + 2)) * (1 - u (t j + 2))) * ((1 - u (t j + 2)) * (1 - u (t j + 2))) * ((1 - u (t j + 2)) * (1 - u (t j + 2))) :=
            le_trans' (mul_le_mul_of_nonneg_right' h4le (sq_nonneg' η)) (mul_le_mul_of_nonneg_left' h2le (mul_nonneg' (sq_nonneg' _) (sq_nonneg' _)))
          exact absurd h6_lt (not_lt_of_ge' h6le)
  -- Show Vinf = Vlyness r s 1 1!
  -- First, Lipschitz bound on Vlyness r s x y - Vlyness r s 1 1 on [m0, M0]^2:
  have hV_lip : ∃ LV : R, 0 < LV ∧ ∀ x y : R, m0 ≤ x → x ≤ M0 → m0 ≤ y → y ≤ M0 →
      Vlyness r s x y - Vlyness r s 1 1 ≤ LV * (absR (x - 1) + absR (y - 1)) := by
    -- From V(x,y) - V(1,1) = (V(x,y) - V(1,y)) + (V(1,y) - V(1,1)) using Vlyness_diff_eq!
    let LV := (M0 + r) * (M0 + r * (s + M0)) / (m0 * m0)
    have hLV_pos : 0 < LV := div_pos' (mul_pos' (add_pos' hM0_pos hr) (add_pos' hM0_pos (mul_pos' hr (add_pos' hs hM0_pos)))) (mul_pos' hm0_pos hm0_pos)
    refine ⟨LV, hLV_pos, fun x y hmx hxM hmy hyM => ?_⟩
    have hx : 0 < x := lt_of_lt_of_le' hm0_pos hmx
    have hy : 0 < y := lt_of_lt_of_le' hm0_pos hmy
    have hVsym : ∀ u v : R, Vlyness r s u v = Vlyness r s v u := by
      intro u v; unfold Vlyness
      rw [mul_comm' (u + r) (v + r), add_assoc' s u v, add_comm' u v, ← add_assoc' s v u, mul_comm' u v]
    have hsplit : Vlyness r s x y - Vlyness r s 1 1 =
        (Vlyness r s y x - Vlyness r s 1 y) + (Vlyness r s 1 y - Vlyness r s 1 1) := by
      rw [hVsym y x, sub_def', sub_def', sub_def', add_assoc', ← add_assoc' (-Vlyness r s 1 y) (Vlyness r s 1 y),
          add_left_neg', zero_add']
    have h1 : Vlyness r s y x - Vlyness r s 1 y ≤ LV * absR (x - 1) := by
      rw [Vlyness_diff_eq hy hx zero_lt_one', mul_one', mul_one']
      have hden_ge : m0 * m0 ≤ y * x :=
        le_trans' (mul_le_mul_of_nonneg_left' hmx (le_of_lt' hm0_pos)) (mul_le_mul_of_nonneg_right' hmy (le_of_lt' hx))
      have hfac1 : absR (y + r) ≤ M0 + r := by rw [absR_of_nonneg' (le_of_lt' (add_pos' hy hr))]; exact add_le_add_right' hyM r
      have hfac2 : absR (x - r * (s + y)) ≤ M0 + r * (s + M0) := by
        rw [sub_def']
        have ht := absR_add_le' x (-(r * (s + y)))
        rw [absR_of_nonneg' (le_of_lt' hx), absR_neg', absR_of_nonneg' (le_of_lt' (mul_pos' hr (add_pos' hs hy)))] at ht
        exact le_trans' ht (add_le_add' hxM (mul_le_mul_of_nonneg_left' (add_le_add_left' hyM s) (le_of_lt' hr)))
      have hnum : (y + r) * (x - 1) * (x - r * (s + y)) ≤ (M0 + r) * (M0 + r * (s + M0)) * absR (x - 1) := by
        have hle := le_abs_self' ((y + r) * (x - 1) * (x - r * (s + y)))
        rw [absR_mul', absR_mul'] at hle
        have hprod := le_trans' (mul_le_mul_of_nonneg_right' (le_trans' (mul_le_mul_of_nonneg_right' hfac1 (absR_nonneg' (x - 1)))
          (le_refl' _)) (absR_nonneg' _))
          (mul_le_mul_of_nonneg_left' hfac2 (mul_nonneg' (le_of_lt' (add_pos' hM0_pos hr)) (absR_nonneg' (x - 1))))
        have hR : (M0 + r) * absR (x - 1) * (M0 + r * (s + M0)) = (M0 + r) * (M0 + r * (s + M0)) * absR (x - 1) := by
          rw [mul_assoc', mul_comm' (absR (x - 1)), ← mul_assoc']
        rw [hR] at hprod; exact le_trans' hle hprod
      dsimp only [LV]
      rw [div_mul_eq_mul_div' ((M0 + r) * (M0 + r * (s + M0))) (m0 * m0)]
      exact le_trans' (div_le_div_of_nonneg_right' hnum (mul_pos' hy hx))
        (div_le_div_of_nonneg_left' (mul_nonneg' (mul_nonneg' (le_of_lt' (add_pos' hM0_pos hr)) (le_of_lt' (add_pos' hM0_pos (mul_pos' hr (add_pos' hs hM0_pos))))) (absR_nonneg' (x - 1))) (mul_pos' hm0_pos hm0_pos) hden_ge)
    have h2 : Vlyness r s 1 y - Vlyness r s 1 1 ≤ LV * absR (y - 1) := by
      rw [Vlyness_diff_eq zero_lt_one' hy zero_lt_one', one_mul', mul_one']
      have hden_ge : m0 * m0 ≤ y := by
        have h1 : m0 * m0 ≤ m0 * 1 := mul_le_mul_of_nonneg_left' hm0_le1 (le_of_lt' hm0_pos)
        rw [mul_one'] at h1; exact le_trans' h1 hmy
      have hfac1 : absR (1 + r) ≤ M0 + r := by rw [absR_of_nonneg' (le_of_lt' (add_pos' zero_lt_one' hr))]; exact add_le_add_right' h1_leM0 r
      have hfac2 : absR (y - r * (s + 1)) ≤ M0 + r * (s + M0) := by
        rw [sub_def']
        have ht := absR_add_le' y (-(r * (s + 1)))
        rw [absR_of_nonneg' (le_of_lt' hy), absR_neg', absR_of_nonneg' (le_of_lt' (mul_pos' hr (add_pos' hs zero_lt_one')))] at ht
        exact le_trans' ht (add_le_add' hyM (mul_le_mul_of_nonneg_left' (add_le_add_left' h1_leM0 s) (le_of_lt' hr)))
      have hnum : (1 + r) * (y - 1) * (y - r * (s + 1)) ≤ (M0 + r) * (M0 + r * (s + M0)) * absR (y - 1) := by
        have hle := le_abs_self' ((1 + r) * (y - 1) * (y - r * (s + 1)))
        rw [absR_mul', absR_mul'] at hle
        have hprod := le_trans' (mul_le_mul_of_nonneg_right' (le_trans' (mul_le_mul_of_nonneg_right' hfac1 (absR_nonneg' (y - 1)))
          (le_refl' _)) (absR_nonneg' _))
          (mul_le_mul_of_nonneg_left' hfac2 (mul_nonneg' (le_of_lt' (add_pos' hM0_pos hr)) (absR_nonneg' (y - 1))))
        have hR : (M0 + r) * absR (y - 1) * (M0 + r * (s + M0)) = (M0 + r) * (M0 + r * (s + M0)) * absR (y - 1) := by
          rw [mul_assoc', mul_comm' (absR (y - 1)), ← mul_assoc']
        rw [hR] at hprod; exact le_trans' hle hprod
      dsimp only [LV]
      rw [div_mul_eq_mul_div' ((M0 + r) * (M0 + r * (s + M0))) (m0 * m0)]
      exact le_trans' (div_le_div_of_nonneg_right' hnum hy)
        (div_le_div_of_nonneg_left' (mul_nonneg' (mul_nonneg' (le_of_lt' (add_pos' hM0_pos hr)) (le_of_lt' (add_pos' hM0_pos (mul_pos' hr (add_pos' hs hM0_pos))))) (absR_nonneg' (y - 1))) (mul_pos' hm0_pos hm0_pos) hden_ge)
    rw [hsplit, left_distrib']; exact add_le_add' h1 h2
  rcases hV_lip with ⟨LV, hLV_pos, hV_lip_bound⟩
  -- Helper: from |u(t j + 2) - 1| < η (with j >= J), find some r >= J with |u(t r) - 1| + |u(t r + 1) - 1| <= C_near * η!
  let Cf := ((1 + 1) * (d + e * M0 + M0) + (1 - g)) / (b - e)
  have hCf_pos : 0 < Cf := div_pos'
    (add_pos' (mul_pos' (add_pos' zero_lt_one' zero_lt_one') (add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hM0_pos))) hM0_pos)) (sub_pos_of_lt' hg_lt1))
    (sub_pos_of_lt' hb_gt_e)
  let Lf := ((b - e) + (1 - g)) / m0
  have hLf_pos : 0 < Lf := div_pos' (add_pos' (sub_pos_of_lt' hb_gt_e) (sub_pos_of_lt' hg_lt1)) hm0_pos
  have hVinf_eq : Vinf = Vlyness r s 1 1 := by
    cases lt_or_ge' (Vlyness r s 1 1) Vinf with
    | inr hle => exact le_antisymm' hle hVinf_ge
    | inl hlt =>
      -- Pick a uniform C_all so that V(t r) - V(1, 1) < Vinf - V(1, 1), contradiction!
      let gap := Vinf - Vlyness r s 1 1
      have hgap : 0 < gap := sub_pos_of_lt' hlt
      -- Notice t j is strictly increasing and jumps by 1 or 2, so for any m >= t J, either ∃ r, t r = m OR ∃ r, t r + 1 = m ∧ t (r + 1) = m + 1!
      have ht_cover : ∀ j0 m : Nat, t j0 ≤ m → (∃ r, j0 ≤ r ∧ t r = m) ∨ (∃ r, j0 ≤ r ∧ t r + 1 = m ∧ t (r + 1) = m + 1) := by
        intro j0 m hm
        have hstep_le2 : ∀ k, t k + 1 ≤ t (k + 1) ∧ t (k + 1) ≤ t k + 2 := by
          intro k; rcases ht_step k with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        -- Strong induction on m - t j0!
        have hmain : ∀ d : Nat, ∀ k : Nat, t k + d = m →
            (∃ r, k ≤ r ∧ t r = m) ∨ (∃ r, k ≤ r ∧ t r + 1 = m ∧ t (r + 1) = m + 1) := by
          intro d
          induction d using Nat.strongRecOn with
          | ind d ih =>
            intro k hkd
            by_cases hd0 : d = 0
            · exact Or.inl ⟨k, Nat.le_refl k, by omega⟩
            · by_cases hd1 : d = 1
              · rcases ht_step k with ⟨_, h1⟩ | ⟨_, h2⟩
                · exact Or.inl ⟨k + 1, by omega, by omega⟩
                · exact Or.inr ⟨k, Nat.le_refl k, by omega, by omega⟩
              · rcases ht_step k with ⟨_, h1⟩ | ⟨_, h2⟩
                · rcases ih (d - 1) (by omega) (k + 1) (by omega) with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2, hr3⟩
                  · exact Or.inl ⟨r, by omega, hr2⟩
                  · exact Or.inr ⟨r, by omega, hr2, hr3⟩
                · rcases ih (d - 2) (by omega) (k + 1) (by omega) with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2, hr3⟩
                  · exact Or.inl ⟨r, by omega, hr2⟩
                  · exact Or.inr ⟨r, by omega, hr2, hr3⟩
        exact hmain (m - t j0) j0 (by omega)
      rcases quadrant2_sub1_approx_period2 hd he hg heq ha_gt_d hb_gt_e hg_lt1 hm0_pos (le_trans' hm0_le1 h1_leM0) with
        ⟨Cp2, hCp2_pos, hCp2⟩
      -- Uniform constant C_all so that from any J, we get r >= J with V(t r) - V(1, 1) <= LV * C_all * η!
      let C_all := maxR ((1 + 1) * (1 + 1) * Cp2) (maxR (1 + Cf) (1 + Lf))
      have hC_all_pos : 0 < C_all :=
        lt_of_lt_of_le' (mul_pos' (mul_pos' (add_pos' zero_lt_one' zero_lt_one') (add_pos' zero_lt_one' zero_lt_one')) hCp2_pos) (le_max_left' _ _)
      let η := gap / ((1 + 1) * LV * C_all)
      have hη_pos : 0 < η := div_pos' hgap (mul_pos' (mul_pos' (add_pos' zero_lt_one' zero_lt_one') hLV_pos) hC_all_pos)
      rcases hsmall_block η hη_pos with ⟨J, hJ⟩
      -- Helper: if ∃ k >= J with |u (t k + 2) - 1| < η, then ∃ r >= J with |u(t r) - 1| + |u(t r + 1) - 1| <= C_all * η!
      have hnear_from_one : ∀ k : Nat, J ≤ k → absR (u (t k + 2) - 1) < η →
          ∃ r : Nat, J ≤ r ∧ absR (u (t r) - 1) + absR (u (t r + 1) - 1) ≤ C_all * η := by
        intro k hk hu_near
        let m := t k + 2
        have htm : t J ≤ m := by
          have hmono : ∀ a b, a ≤ b → t a ≤ t b := by
            intro a b hab; induction hab with
            | refl => exact Nat.le_refl _
            | step _ ih =>
              rename_i k' _
              have hstep_k : t k' ≤ t (k' + 1) := by rcases ht_step k' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
              exact Nat.le_trans ih hstep_k
          have h1 := hmono J k hk; omega
        rcases ht_cover J m htm with ⟨r, hrJ, htr⟩ | ⟨r, hrJ, htr1, htr2⟩
        · -- Subcase A: t r = m! Then |u(t r) - 1| < η, and at block r, |u(t r + 2) - 1| < 2*η, forcing |u(t r + 1) - 1| <= Cf*η!
          have hy_near : absR (u (t r) - 1) < η := by rw [htr]; exact hu_near
          have hz1_near : absR (u (t r + 2) - 1) < (1 + 1) * η := by
            rcases hJ r hrJ with h1 | ⟨_, h2⟩
            · have hle : η < (1 + 1) * η := by rw [right_distrib', one_mul']; have h := add_lt_add_left' hη_pos η; rw [add_zero'] at h; exact h
              exact lt_trans' h1 hle
            · have hsplit : u (t r + 2) - 1 = (u (t r + 2) - u (t r)) + (u (t r) - 1) := by
                rw [sub_def', sub_def', sub_def', add_assoc', ← add_assoc' (-u (t r)) (u (t r)) (-1), add_left_neg', zero_add']
              rw [hsplit, right_distrib', one_mul']
              exact lt_of_le_of_lt' (absR_add_le' _ _) (add_lt_add' h2 hy_near)
          -- Use (b - e)*(x - 1) = (z1 - 1)*(d + e*x + y) + (1 - g)*(y - 1)
          have hbr := hbox_of_V (t r) (hVt_dec_and_le r).1
          have hx_near : absR (u (t r + 1) - 1) ≤ Cf * η := by
            let x := u (t r + 1); let y := u (t r); let z1 := u (t r + 2)
            have hD1 : 0 < d + e * x + y := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' (hu_pos _)))) (hu_pos _)
            have hmul1 : z1 * (d + e * x + y) = a + b * x + g * y := by
              show u (t r + 2) * (d + e * x + y) = a + b * x + g * y
              rw [hrec (t r)]; unfold normF; exact div_mul_cancel' (ne_of_gt' hD1)
            have hid : (b - e) * (x - 1) = (z1 - 1) * (d + e * x + y) + (1 - g) * (y - 1) := by
              have h1 : (z1 - 1) * (d + e * x + y) = (a + b * x + g * y) - (d + e * x + y) := by
                rw [sub_mul', one_mul', hmul1]
              rw [h1]
              have ha_eq : a = d + e + 1 - b - g := by
                have h := congrArg (fun t => t - b - g) heq
                have hL : a + b + g - b - g = a := by
                  let pL := sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV1) pV2
                  have hchk : sSub pL pV0 = [] := rfl
                  have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
                  simp only [pL, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
                rw [hL] at h; exact h
              rw [ha_eq]
              -- Cancel d first, then 5-var sSub in (b, e, g, x, y)!
              have hd_can : (d + e + 1 - b - g + b * x + g * y) - (d + e * x + y) =
                  (e + 1 - b - g + b * x + g * y) - (e * x + y) := by
                let pL := sSub (sAdd (sAdd (sSub (sSub (sAdd (sAdd pV0 pV1) pC1) pV2) pV3) pV4) pV4) (sAdd pV0 pV4)
                -- 5 vars: d, e+1-b-g, b*x+g*y, e*x+y
                have h1a : d + e + 1 - b - g = d + (e + 1 - b - g) := by
                  let qL := sSub (sSub (sAdd (sAdd pV0 pV1) pC1) pV2) pV3
                  let qR := sAdd pV0 (sSub (sSub (sAdd pV1 pC1) pV2) pV3)
                  have hchk : sSub qL qR = [] := rfl
                  have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := b) (x3 := g) (x4 := 0) hchk
                  simp only [qL, qR, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
                rw [h1a]
                let qL := sSub (sAdd (sAdd (sAdd pV0 pV1) pV2) pV3) (sAdd (sAdd pV0 pV4) pV4)
                -- Even simpler: (d + A) - (d + B) = A - B!
                have h2a : d + (e + 1 - b - g) + b * x + g * y = d + (e + 1 - b - g + b * x + g * y) := by
                  rw [add_assoc' d, add_assoc' d]
                have h2b : d + e * x + y = d + (e * x + y) := by rw [add_assoc']
                rw [h2a, h2b]
                let rL := sSub (sAdd pV0 pV1) (sAdd pV0 pV2)
                let rR := sSub pV1 pV2
                have hchk : sSub rL rR = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e + 1 - b - g + b * x + g * y) (x2 := e * x + y) (x3 := 0) (x4 := 0) hchk
                simp only [rL, rR, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
              rw [hd_can]
              let pL := sMul (sSub pV0 pV1) (sSub pV3 pC1)
              let pR := sAdd (sSub (sAdd (sAdd (sSub (sSub (sAdd pV1 pC1) pV0) pV2) (sMul pV0 pV3)) (sMul pV2 pV4)) (sAdd (sMul pV1 pV3) pV4))
                (sMul (sSub pC1 pV2) (sSub pV4 pC1))
              have hchk : sSub pL pR = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := b) (x1 := e) (x2 := g) (x3 := x) (x4 := y) hchk
              simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
              exact hev
            have hD1_le : d + e * x + y ≤ d + e * M0 + M0 :=
              add_le_add' (add_le_add_left' (mul_le_mul_of_nonneg_left' hbr.2.2.2 he) d) hbr.2.1
            have habs : (b - e) * absR (x - 1) ≤ ((1 + 1) * (d + e * M0 + M0) + (1 - g)) * η := by
              have h1 := congrArg absR hid
              rw [absR_mul', absR_of_nonneg' (le_of_lt' (sub_pos_of_lt' hb_gt_e))] at h1
              rw [h1]
              have ht := absR_add_le' ((z1 - 1) * (d + e * x + y)) ((1 - g) * (y - 1))
              rw [absR_mul', absR_mul', absR_of_nonneg' (le_of_lt' hD1), absR_of_nonneg' (le_of_lt' (sub_pos_of_lt' hg_lt1))] at ht
              have ha1 : absR (z1 - 1) * (d + e * x + y) ≤ (1 + 1) * (d + e * M0 + M0) * η := by
                have h2 := le_trans' (mul_le_mul_of_nonneg_right' (le_of_lt' hz1_near) (le_of_lt' hD1))
                  (mul_le_mul_of_nonneg_left' hD1_le (le_of_lt' (mul_pos' (add_pos' zero_lt_one' zero_lt_one') hη_pos)))
                have hR : (1 + 1) * η * (d + e * M0 + M0) = (1 + 1) * (d + e * M0 + M0) * η := by
                  rw [mul_assoc', mul_comm' η, ← mul_assoc']
                rw [hR] at h2; exact h2
              have ha2 : (1 - g) * absR (y - 1) ≤ (1 - g) * η :=
                mul_le_mul_of_nonneg_left' (le_of_lt' hy_near) (le_of_lt' (sub_pos_of_lt' hg_lt1))
              rw [right_distrib']
              exact le_trans' ht (add_le_add' ha1 ha2)
            rw [mul_comm' (b - e)] at habs
            rw [div_mul_eq_mul_div']; exact (le_div_iff' (sub_pos_of_lt' hb_gt_e)).mpr habs
          refine ⟨r, hrJ, ?_⟩
          have hsum : absR (u (t r) - 1) + absR (u (t r + 1) - 1) ≤ (1 + Cf) * η := by
            rw [right_distrib', one_mul']; exact add_le_add' (le_of_lt' hy_near) hx_near
          have hle : 1 + Cf ≤ C_all := le_trans' (le_max_left' _ _) (le_max_right' _ _)
          exact le_trans' hsum (mul_le_mul_of_nonneg_right' hle (le_of_lt' hη_pos))
        · -- Subcase B: t r + 1 = m and t (r + 1) = m + 1! So r is a 2-step block, hence |u(m + 1) - 1| < η too!
          have hu_m1 : absR (u (m + 1) - 1) < η := by
            have hidx : t r + 2 = m + 1 := by omega
            rcases hJ r hrJ with h1 | ⟨hstep1, _⟩
            · rw [hidx] at h1; exact h1
            · omega
          -- Since |u m - 1| < η and |u (m + 1) - 1| < η, |u (m + 2) - 1| <= Lf * η!
          have hu_m2 : absR (u (m + 2) - 1) ≤ Lf * η := by
            let x := u (m + 1); let y := u m
            have hD1 : 0 < d + e * x + y := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' (hu_pos _)))) (hu_pos _)
            have hD1_ge : m0 ≤ d + e * x + y := by
              -- u m = u (t r + 1) >= m0 since V (t r) <= V0!
              have hbr := hbox_of_V (t r) (hVt_dec_and_le r).1
              have hym : m0 ≤ y := by show m0 ≤ u m; rw [← htr1]; exact hbr.2.2.1
              have h := add_le_add_right' (add_nonneg' hd (mul_nonneg' he (le_of_lt' (hu_pos (m + 1))))) y
              rw [zero_add'] at h; exact le_trans' hym h
            have hnum : u (m + 2) - 1 = ((b - e) * (x - 1) + (g - 1) * (y - 1)) / (d + e * x + y) := by
              rw [hrec m]; unfold normF
              have hmul : ((a + b * x + g * y) / (d + e * x + y) - 1) * (d + e * x + y) =
                  (b - e) * (x - 1) + (g - 1) * (y - 1) := by
                rw [sub_mul', div_mul_cancel' (ne_of_gt' hD1), one_mul']
                have ha_eq : a = d + e + 1 - b - g := by
                  have h := congrArg (fun t => t - b - g) heq
                  have hL : a + b + g - b - g = a := by
                    let pL := sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV1) pV2
                    have hchk : sSub pL pV0 = [] := rfl
                    have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := 0) (x4 := 0) hchk
                    simp only [pL, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
                  rw [hL] at h; exact h
                rw [ha_eq]
                have h1a : d + e + 1 - b - g = d + (e + 1 - b - g) := by
                  let qL := sSub (sSub (sAdd (sAdd pV0 pV1) pC1) pV2) pV3
                  let qR := sAdd pV0 (sSub (sSub (sAdd pV1 pC1) pV2) pV3)
                  have hchk : sSub qL qR = [] := rfl
                  have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := b) (x3 := g) (x4 := 0) hchk
                  simp only [qL, qR, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
                rw [h1a]
                have h2a : d + (e + 1 - b - g) + b * x + g * y = d + (e + 1 - b - g + b * x + g * y) := by rw [add_assoc' d, add_assoc' d]
                have h2b : d + e * x + y = d + (e * x + y) := by rw [add_assoc']
                rw [h2a, h2b]
                have hd_can : (d + (e + 1 - b - g + b * x + g * y)) - (d + (e * x + y)) = (e + 1 - b - g + b * x + g * y) - (e * x + y) := by
                  let rL := sSub (sAdd pV0 pV1) (sAdd pV0 pV2)
                  let rR := sSub pV1 pV2
                  have hchk : sSub rL rR = [] := rfl
                  have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e + 1 - b - g + b * x + g * y) (x2 := e * x + y) (x3 := 0) (x4 := 0) hchk
                  simp only [rL, rR, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
                rw [hd_can]
                let pL := sSub (sAdd (sAdd (sSub (sSub (sAdd pV1 pC1) pV0) pV2) (sMul pV0 pV3)) (sMul pV2 pV4)) (sAdd (sMul pV1 pV3) pV4)
                let pR := sAdd (sMul (sSub pV0 pV1) (sSub pV3 pC1)) (sMul (sSub pV2 pC1) (sSub pV4 pC1))
                have hchk : sSub pL pR = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := b) (x1 := e) (x2 := g) (x3 := x) (x4 := y) hchk
                simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
                exact hev
              have hdiv := congrArg (· / (d + e * x + y)) hmul
              change _ * (d + e * x + y) / (d + e * x + y) = _ at hdiv
              rw [mul_div_cancel_right' (ne_of_gt' hD1)] at hdiv; exact hdiv
            rw [hnum]
            have habs_div : absR (((b - e) * (x - 1) + (g - 1) * (y - 1)) / (d + e * x + y)) =
                absR ((b - e) * (x - 1) + (g - 1) * (y - 1)) / (d + e * x + y) := by
              change absR (((b - e) * (x - 1) + (g - 1) * (y - 1)) * F.inv (d + e * x + y)) = _
              rw [absR_mul', absR_of_nonneg' (le_of_lt' (inv_pos' hD1))]; rfl
            rw [habs_div]
            have hnum_le : absR ((b - e) * (x - 1) + (g - 1) * (y - 1)) ≤ ((b - e) + (1 - g)) * η := by
              have ht := absR_add_le' ((b - e) * (x - 1)) ((g - 1) * (y - 1))
              have hg1 : absR (g - 1) = 1 - g := by
                rw [← absR_neg']; have hf : -(g - 1) = 1 - g := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
                rw [hf, absR_of_nonneg' (le_of_lt' (sub_pos_of_lt' hg_lt1))]
              rw [absR_mul', absR_mul', absR_of_nonneg' (le_of_lt' (sub_pos_of_lt' hb_gt_e)), hg1] at ht
              rw [right_distrib']
              exact le_trans' ht (add_le_add'
                (mul_le_mul_of_nonneg_left' (le_of_lt' hu_m1) (le_of_lt' (sub_pos_of_lt' hb_gt_e)))
                (mul_le_mul_of_nonneg_left' (le_of_lt' hu_near) (le_of_lt' (sub_pos_of_lt' hg_lt1))))
            rw [div_mul_eq_mul_div']
            exact le_trans' (div_le_div_of_nonneg_right' hnum_le hD1)
              (div_le_div_of_nonneg_left' (mul_nonneg' (le_of_lt' (add_pos' (sub_pos_of_lt' hb_gt_e) (sub_pos_of_lt' hg_lt1))) (le_of_lt' hη_pos)) hm0_pos hD1_ge)
          refine ⟨r + 1, by omega, ?_⟩
          rw [htr2]
          have hsum : absR (u (m + 1) - 1) + absR (u (m + 1 + 1) - 1) ≤ (1 + Lf) * η := by
            rw [right_distrib', one_mul']; exact add_le_add' (le_of_lt' hu_m1) hu_m2
          have hle : 1 + Lf ≤ C_all := le_trans' (le_max_right' _ _) (le_max_right' _ _)
          exact le_trans' hsum (mul_le_mul_of_nonneg_right' hle (le_of_lt' hη_pos))
      -- Now inspect blocks J and J + 1 to obtain r >= J with |u(t r) - 1| + |u(t r + 1) - 1| <= C_all * η!
      have hex_r : ∃ r : Nat, J ≤ r ∧ absR (u (t r) - 1) + absR (u (t r + 1) - 1) ≤ C_all * η := by
        rcases hJ J (Nat.le_refl J) with h1 | ⟨hstepJ, hδ1⟩
        · exact hnear_from_one J (Nat.le_refl J) h1
        · rcases hJ (J + 1) (by omega) with h2 | ⟨_, hδ2⟩
          · exact hnear_from_one (J + 1) (by omega) h2
          · -- Both J and J + 1 are 1-step with |u(t J + 2) - u(t J)| < η and |u(t J + 3) - u(t J + 1)| < η!
            have hidx2 : t (J + 1) + 2 = t J + 3 := by omega
            rw [hstepJ] at hδ2
            have hδ2' : absR (u (t J + 3) - u (t J + 1)) < η := hδ2
            have hbJ := hbox_of_V (t J) (hVt_dec_and_le J).1
            have hbJ1 := hbox_of_V (t (J + 1)) (hVt_dec_and_le (J + 1)).1
            have hz1M : normF a b g d e (u (t J + 1)) (u (t J)) ≤ M0 := by
              rw [← hrec (t J)]
              have hidx1 : t J + 2 = t (J + 1) + 1 := by omega
              rw [hidx1]; exact hbJ1.2.2.2
            have hp2 := hCp2 (u (t J + 1)) (u (t J)) hbJ.2.2.1 hbJ.2.2.2 hbJ.1 hbJ.2.1 hz1M
            have hδ_sum : absR (normF a b g d e (u (t J + 1)) (u (t J)) - u (t J)) +
                absR (normF a b g d e (normF a b g d e (u (t J + 1)) (u (t J))) (u (t J + 1)) - u (t J + 1)) ≤ (1 + 1) * η := by
              rw [← hrec (t J), ← hrec (t J + 1), right_distrib', one_mul']
              exact add_le_add' (le_of_lt' hδ1) (le_of_lt' hδ2')
            have hx_le := le_trans' hp2.1 (mul_le_mul_of_nonneg_left' hδ_sum (le_of_lt' hCp2_pos))
            have hy_le := le_trans' hp2.2 (mul_le_mul_of_nonneg_left' hδ_sum (le_of_lt' hCp2_pos))
            refine ⟨J, Nat.le_refl J, ?_⟩
            have hsum : absR (u (t J) - 1) + absR (u (t J + 1) - 1) ≤ (1 + 1) * (1 + 1) * Cp2 * η := by
              have h1 := add_le_add' hy_le hx_le
              have hR : Cp2 * ((1 + 1) * η) + Cp2 * ((1 + 1) * η) = (1 + 1) * (1 + 1) * Cp2 * η := by
                let pL := sAdd (sMul pV0 (sMul pC2 pV1)) (sMul pV0 (sMul pC2 pV1))
                let pR := sMul (sMul (sMul pC2 pC2) pV0) pV1
                have hchk : sSub pL pR = [] := rfl
                have hev := eval_eq_of_sSub_nil (R := R) (x0 := Cp2) (x1 := η) (x2 := 0) (x3 := 0) (x4 := 0) hchk
                simp only [pL, pR, eval_sAdd, eval_sMul, eval_pC2, eval_pV0, eval_pV1] at hev; exact hev
              rw [hR] at h1; exact h1
            exact le_trans' hsum (mul_le_mul_of_nonneg_right' (le_max_left' _ _) (le_of_lt' hη_pos))
      rcases hex_r with ⟨r_idx, _, hr_near⟩
      have hbr := hbox_of_V (t r_idx) (hVt_dec_and_le r_idx).1
      have hV_le : V (t r_idx) - Vlyness r s 1 1 ≤ gap / (1 + 1) := by
        have h1 := hV_lip_bound (u (t r_idx + 1)) (u (t r_idx)) hbr.2.2.1 hbr.2.2.2 hbr.1 hbr.2.1
        rw [add_comm' (absR (u (t r_idx + 1) - 1)) (absR (u (t r_idx) - 1))] at h1
        have h2 := le_trans' h1 (mul_le_mul_of_nonneg_left' hr_near (le_of_lt' hLV_pos))
        have hR : LV * (C_all * η) = gap / (1 + 1) := by
          show LV * (C_all * (gap / ((1 + 1) * LV * C_all))) = gap / (1 + 1)
          have h2p : (0 : R) < 1 + 1 := add_pos' zero_lt_one' zero_lt_one'
          have hne_all : (1 + 1) * LV * C_all ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' h2p hLV_pos) hC_all_pos)
          have hmul : LV * (C_all * (gap / ((1 + 1) * LV * C_all))) * ((1 + 1) * LV * C_all) =
              gap / (1 + 1) * ((1 + 1) * LV * C_all) := by
            have hL : LV * (C_all * (gap / ((1 + 1) * LV * C_all))) * ((1 + 1) * LV * C_all) = LV * C_all * gap := by
              rw [← mul_assoc' LV C_all, mul_assoc' (LV * C_all), div_mul_cancel' hne_all]
            have hR' : gap / (1 + 1) * ((1 + 1) * LV * C_all) = LV * C_all * gap := by
              rw [mul_assoc' (1 + 1) LV C_all, ← mul_assoc' (gap / (1 + 1)) (1 + 1) (LV * C_all),
                  div_mul_cancel' (ne_of_gt' h2p), mul_comm']
            rw [hL, hR']
          have hdiv := congrArg (· / ((1 + 1) * LV * C_all)) hmul
          change _ * ((1 + 1) * LV * C_all) / ((1 + 1) * LV * C_all) = _ * ((1 + 1) * LV * C_all) / ((1 + 1) * LV * C_all) at hdiv
          rw [mul_div_cancel_right' hne_all, mul_div_cancel_right' hne_all] at hdiv; exact hdiv
        rw [hR] at h2; exact h2
      have hgap_le : gap ≤ V (t r_idx) - Vlyness r s 1 1 := add_le_add_right' (hVinf_lb r_idx) (-Vlyness r s 1 1)
      have hcontra : gap ≤ gap / (1 + 1) := le_trans' hgap_le hV_le
      have h2p : (0 : R) < 1 + 1 := add_pos' zero_lt_one' zero_lt_one'
      have hlt_half : gap / (1 + 1) < gap := by
        apply (div_lt_iff' h2p).mpr
        rw [left_distrib', mul_one']; have h := add_lt_add_left' hgap gap; rw [add_zero'] at h; exact h
      exact absurd hcontra (not_le_of_lt' hlt_half)
  -- Final step: V (t j) -> V (1, 1) implies u n -> 1!
  intro ε hε
  let δ := ε * ε / M0
  have hδ : 0 < δ := div_pos' (mul_pos' hε hε) hM0_pos
  rcases hVinf_conv δ hδ with ⟨J, hJ⟩
  refine ⟨t J, fun n hn => ?_⟩
  -- For any n >= t J, either n = t r_idx (r_idx >= J) or n = t r_idx + 1 (r_idx >= J)!
  have hV_near : ∀ r_idx, J ≤ r_idx → absR (u (t r_idx) - 1) < ε ∧ absR (u (t r_idx + 1) - 1) < ε := by
    intro r_idx hr
    have hVlt : V (t r_idx) - Vlyness r s 1 1 < δ := by
      have h1 : V (t r_idx) < Vinf + δ := hJ r_idx hr
      rw [hVinf_eq] at h1
      have h2 := add_lt_add_right' h1 (-Vlyness r s 1 1)
      have hR : Vlyness r s 1 1 + δ + -Vlyness r s 1 1 = δ := by
        rw [add_comm' (Vlyness r s 1 1) δ, add_assoc', add_right_neg', add_zero']
      rw [hR] at h2; exact h2
    have hge := Vlyness_ge_min hB (hu_pos (t r_idx + 1)) (hu_pos (t r_idx))
    have hbr := hbox_of_V (t r_idx) (hVt_dec_and_le r_idx).1
    have h1 : (u (t r_idx) - 1) * (u (t r_idx) - 1) / M0 < δ := by
      have ha : (u (t r_idx) - 1) * (u (t r_idx) - 1) / M0 ≤ (u (t r_idx) - 1) * (u (t r_idx) - 1) / u (t r_idx) :=
        div_le_div_of_nonneg_left' (sq_nonneg' _) (hu_pos (t r_idx)) hbr.2.1
      have hb : (u (t r_idx) - 1) * (u (t r_idx) - 1) / u (t r_idx) ≤
          (u (t r_idx + 1) - 1) * (u (t r_idx + 1) - 1) / u (t r_idx + 1) + (u (t r_idx) - 1) * (u (t r_idx) - 1) / u (t r_idx) := by
        have h := add_le_add_right' (div_nonneg' (sq_nonneg' (u (t r_idx + 1) - 1)) (hu_pos (t r_idx + 1))) ((u (t r_idx) - 1) * (u (t r_idx) - 1) / u (t r_idx))
        rw [zero_add'] at h; exact h
      exact lt_of_le_of_lt' (le_trans' (le_trans' ha hb) hge) hVlt
    have h2 : (u (t r_idx + 1) - 1) * (u (t r_idx + 1) - 1) / M0 < δ := by
      have ha : (u (t r_idx + 1) - 1) * (u (t r_idx + 1) - 1) / M0 ≤ (u (t r_idx + 1) - 1) * (u (t r_idx + 1) - 1) / u (t r_idx + 1) :=
        div_le_div_of_nonneg_left' (sq_nonneg' _) (hu_pos (t r_idx + 1)) hbr.2.2.2
      have hb : (u (t r_idx + 1) - 1) * (u (t r_idx + 1) - 1) / u (t r_idx + 1) ≤
          (u (t r_idx + 1) - 1) * (u (t r_idx + 1) - 1) / u (t r_idx + 1) + (u (t r_idx) - 1) * (u (t r_idx) - 1) / u (t r_idx) := by
        have h := add_le_add_left' (div_nonneg' (sq_nonneg' (u (t r_idx) - 1)) (hu_pos (t r_idx))) ((u (t r_idx + 1) - 1) * (u (t r_idx + 1) - 1) / u (t r_idx + 1))
        rw [add_zero'] at h; exact h
      exact lt_of_le_of_lt' (le_trans' (le_trans' ha hb) hge) hVlt
    have hsq_lt : ∀ z : R, (z - 1) * (z - 1) / M0 < ε * ε / M0 → absR (z - 1) < ε := by
      intro z hz
      have hm := mul_lt_mul_of_pos_right' hz hM0_pos
      rw [div_mul_cancel' (ne_of_gt' hM0_pos), div_mul_cancel' (ne_of_gt' hM0_pos)] at hm
      cases lt_or_ge' (absR (z - 1)) ε with
      | inl h => exact h
      | inr hge =>
        have hsq : ε * ε ≤ absR (z - 1) * absR (z - 1) :=
          le_trans' (mul_le_mul_of_nonneg_right' hge (le_of_lt' hε)) (mul_le_mul_of_nonneg_left' hge (absR_nonneg' _))
        have habs2 : absR (z - 1) * absR (z - 1) = (z - 1) * (z - 1) := by
          rw [← absR_mul', absR_of_nonneg' (sq_nonneg' (z - 1))]
        rw [habs2] at hsq; exact absurd hm (not_lt_of_ge' hsq)
    exact ⟨hsq_lt _ h1, hsq_lt _ h2⟩
  -- Find r >= J with t r <= n < t (r + 1) (so n = t r or n = t r + 1)!
  have hfind : ∀ d : Nat, ∀ k : Nat, t k + d = n → ∃ r, k ≤ r ∧ (n = t r ∨ n = t r + 1) := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k hkd
      by_cases hd0 : d = 0
      · exact ⟨k, Nat.le_refl k, Or.inl (by omega)⟩
      · by_cases hd1 : d = 1
        · exact ⟨k, Nat.le_refl k, Or.inr (by omega)⟩
        · rcases ht_step k with ⟨_, h1⟩ | ⟨_, h2⟩
          · rcases ih (d - 1) (by omega) (k + 1) (by omega) with ⟨r, hr1, hr2⟩
            exact ⟨r, by omega, hr2⟩
          · rcases ih (d - 2) (by omega) (k + 1) (by omega) with ⟨r, hr1, hr2⟩
            exact ⟨r, by omega, hr2⟩
  rcases hfind (n - t J) J (by omega) with ⟨r, hrJ, rfl | rfl⟩
  · exact (hV_near r hrJ).1
  · exact (hV_near r hrJ).2

end Quadrant2Sub1


/-! ==========================================================================
    SECTION 8: Quadrant 2 Subcase II.2 (b > e, g < 1, a ≤ d)
    Classic Lyness functional + 4-variable crossing certificates + state machine
    ========================================================================== -/

section Quadrant2Sub2

attribute [local instance] Classical.propDecidable

variable {R : Type} [F : RealField R]

def Llyness (x y : R) : R :=
  (1 + x) * (1 + y) * (x + y) / (x * y)

theorem Llyness_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < Llyness x y :=
  div_pos' (mul_pos' (mul_pos' (add_pos' zero_lt_one' hx) (add_pos' zero_lt_one' hy)) (add_pos' hx hy))
    (mul_pos' hx hy)

theorem Llyness_bounds {x y L0 : R} (hx : 0 < x) (hy : 0 < y) (hL : Llyness x y ≤ L0) :
    x ≤ L0 ∧ y ≤ L0 ∧ 1 / L0 ≤ x ∧ 1 / L0 ≤ y := by
  have hxy : 0 < x * y := mul_pos' hx hy
  have hL0 : 0 < L0 := lt_of_lt_of_le' (Llyness_pos hx hy) hL
  have hnum : (1 + x) * (1 + y) * (x + y) ≤ L0 * (x * y) := (div_le_iff' hxy).mp hL
  have h1x : 1 ≤ 1 + x := by have h := add_le_add_left' (le_of_lt' hx) (1 : R); rw [add_zero'] at h; exact h
  have h1y : 1 ≤ 1 + y := by have h := add_le_add_left' (le_of_lt' hy) (1 : R); rw [add_zero'] at h; exact h
  have hx1x : x ≤ 1 + x := by have h := add_le_add_right' (le_of_lt' zero_lt_one') x; rw [zero_add'] at h; exact h
  have hy1y : y ≤ 1 + y := by have h := add_le_add_right' (le_of_lt' zero_lt_one') y; rw [zero_add'] at h; exact h
  have hxx : x ≤ x + y := by have h := add_le_add_left' (le_of_lt' hy) x; rw [add_zero'] at h; exact h
  have hyy : y ≤ x + y := by have h := add_le_add_right' (le_of_lt' hx) y; rw [zero_add'] at h; exact h
  have hxy_le : x * y ≤ (1 + x) * (1 + y) :=
    le_trans' (mul_le_mul_of_nonneg_right' hx1x (le_of_lt' hy))
      (mul_le_mul_of_nonneg_left' hy1y (le_of_lt' (add_pos' zero_lt_one' hx)))
  have h1_le : 1 ≤ (1 + x) * (1 + y) := by
    have h := le_trans' (mul_le_mul_of_nonneg_right' h1x (le_of_lt' zero_lt_one'))
      (mul_le_mul_of_nonneg_left' h1y (le_of_lt' (add_pos' zero_lt_one' hx)))
    rw [one_mul'] at h; exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : x * (x * y) ≤ L0 * (x * y) := by
      have h2 := le_trans' (mul_le_mul_of_nonneg_right' hxy_le (le_of_lt' hx))
        (mul_le_mul_of_nonneg_left' hxx (le_of_lt' (mul_pos' (add_pos' zero_lt_one' hx) (add_pos' zero_lt_one' hy))))
      rw [mul_comm' (x * y) x] at h2; exact le_trans' h2 hnum
    have h3 := mul_le_mul_of_nonneg_right' h1 (le_of_lt' (inv_pos' hxy))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hxy), mul_one', mul_assoc', mul_inv_cancel' (ne_of_gt' hxy), mul_one'] at h3
    exact h3
  · have h1 : y * (x * y) ≤ L0 * (x * y) := by
      have h2 := le_trans' (mul_le_mul_of_nonneg_right' hxy_le (le_of_lt' hy))
        (mul_le_mul_of_nonneg_left' hyy (le_of_lt' (mul_pos' (add_pos' zero_lt_one' hx) (add_pos' zero_lt_one' hy))))
      rw [mul_comm' (x * y) y] at h2; exact le_trans' h2 hnum
    have h3 := mul_le_mul_of_nonneg_right' h1 (le_of_lt' (inv_pos' hxy))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hxy), mul_one', mul_assoc', mul_inv_cancel' (ne_of_gt' hxy), mul_one'] at h3
    exact h3
  · apply (div_le_iff' hL0).mpr
    have h1 : 1 * y ≤ (1 + x) * (1 + y) * (x + y) :=
      le_trans' (mul_le_mul_of_nonneg_right' h1_le (le_of_lt' hy))
        (mul_le_mul_of_nonneg_left' hyy (le_of_lt' (mul_pos' (add_pos' zero_lt_one' hx) (add_pos' zero_lt_one' hy))))
    have h2 : 1 * y ≤ (x * L0) * y := by
      have hR : x * L0 * y = L0 * (x * y) := by rw [mul_comm' x L0, mul_assoc']
      rw [hR]; exact le_trans' h1 hnum
    have h3 := mul_le_mul_of_nonneg_right' h2 (le_of_lt' (inv_pos' hy))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hy), mul_one', mul_assoc', mul_inv_cancel' (ne_of_gt' hy), mul_one'] at h3
    exact h3
  · apply (div_le_iff' hL0).mpr
    have h1 : 1 * x ≤ (1 + x) * (1 + y) * (x + y) :=
      le_trans' (mul_le_mul_of_nonneg_right' h1_le (le_of_lt' hx))
        (mul_le_mul_of_nonneg_left' hxx (le_of_lt' (mul_pos' (add_pos' zero_lt_one' hx) (add_pos' zero_lt_one' hy))))
    have h2 : 1 * x ≤ (y * L0) * x := by
      have hR : y * L0 * x = L0 * (x * y) := by rw [mul_comm' y L0, mul_assoc', mul_comm' y x]
      rw [hR]; exact le_trans' h1 hnum
    have h3 := mul_le_mul_of_nonneg_right' h2 (le_of_lt' (inv_pos' hx))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hx), mul_one', mul_assoc', mul_inv_cancel' (ne_of_gt' hx), mul_one'] at h3
    exact h3

theorem Llyness_ge_min {x y : R} (hx : 0 < x) (hy : 0 < y) :
    (x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y ≤ Llyness x y - Llyness 1 1 := by
  have hxy : 0 < x * y := mul_pos' hx hy
  have hL11 : Llyness (1 : R) 1 = (1 + 1) * (1 + 1) * (1 + 1) := by
    unfold Llyness; rw [one_mul', div_one']
  have hid : (Llyness x y - Llyness 1 1) * (x * y) =
      y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1)) + (x - y) * (x - y) := by
    rw [sub_mul', hL11]
    have h1 : Llyness x y * (x * y) = (1 + x) * (1 + y) * (x + y) := by
      unfold Llyness; exact div_mul_cancel' (ne_of_gt' hxy)
    rw [h1]
    let pL := sSub (sMul (sMul (sAdd pC1 pV0) (sAdd pC1 pV1)) (sAdd pV0 pV1))
      (sMul (sMul (sMul pC2 pC2) pC2) (sMul pV0 pV1))
    let pR := sAdd (sAdd (sMul pV1 (sMul (sSub pV0 pC1) (sSub pV0 pC1)))
                         (sMul pV0 (sMul (sSub pV1 pC1) (sSub pV1 pC1))))
                   (sMul (sSub pV0 pV1) (sSub pV0 pV1))
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := 0) (x3 := 0) (x4 := 0) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC2, eval_pV0, eval_pV1] at hev
    exact hev
  have hge : y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1)) ≤ (Llyness x y - Llyness 1 1) * (x * y) := by
    rw [hid]; have h := add_le_add_left' (sq_nonneg' (x - y)) (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1)))
    rw [add_zero'] at h; exact h
  have h1 := (div_le_iff' hxy).mpr hge
  have hLHS : (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))) / (x * y) =
      (x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y := by
    have hmul : ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y) * (x * y) =
        y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1)) := by
      rw [right_distrib']
      have ha : (x - 1) * (x - 1) / x * (x * y) = y * ((x - 1) * (x - 1)) := by
        rw [← mul_assoc', div_mul_cancel' (ne_of_gt' hx), mul_comm']
      have hb : (y - 1) * (y - 1) / y * (x * y) = x * ((y - 1) * (y - 1)) := by
        rw [mul_comm' x y, ← mul_assoc', div_mul_cancel' (ne_of_gt' hy), mul_comm']
      rw [ha, hb]
    have hdiv := congrArg (· / (x * y)) hmul
    change _ * (x * y) / (x * y) = _ at hdiv
    rw [mul_div_cancel_right' (ne_of_gt' hxy)] at hdiv; exact hdiv.symm
  rw [hLHS] at h1; exact h1

theorem Llyness_diff_eq {x y z : R} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Llyness x y - Llyness z x = (1 + x) * (z - y) * (x - y * z) / (x * y * z) := by
  have hxy : x * y ≠ 0 := ne_of_gt' (mul_pos' hx hy)
  have hzx : z * x ≠ 0 := ne_of_gt' (mul_pos' hz hx)
  have h1 : Llyness x y = (1 + x) * (1 + y) * (x + y) * z / (x * y * z) := by
    unfold Llyness
    have h := div_mul_div' ((1 + x) * (1 + y) * (x + y)) (x * y) z z hxy (ne_of_gt' hz)
    rw [div_self' (ne_of_gt' hz), mul_one'] at h; exact h
  have h2 : Llyness z x = (1 + z) * (1 + x) * (z + x) * y / (x * y * z) := by
    unfold Llyness
    have h := div_mul_div' ((1 + z) * (1 + x) * (z + x)) (z * x) y y hzx (ne_of_gt' hy)
    rw [div_self' (ne_of_gt' hy), mul_one'] at h
    have hden : z * x * y = x * y * z := by rw [mul_comm' z x, mul_assoc', mul_comm' z y, ← mul_assoc']
    rw [hden] at h; exact h
  rw [h1, h2, ← sub_div']
  congr 1
  let pL := sSub (sMul (sMul (sMul (sAdd pC1 pV0) (sAdd pC1 pV1)) (sAdd pV0 pV1)) pV2)
                 (sMul (sMul (sMul (sAdd pC1 pV2) (sAdd pC1 pV0)) (sAdd pV2 pV0)) pV1)
  let pR := sMul (sMul (sAdd pC1 pV0) (sSub pV2 pV1)) (sSub pV0 (sMul pV1 pV2))
  have hchk : sSub pL pR = [] := rfl
  have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := z) (x3 := 0) (x4 := 0) hchk
  simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2] at hev
  exact hev

theorem Llyness_quasiconvex_lambda {f z1 x la l lb : R}
    (hf : 0 ≤ f) (hz1 : 0 < z1) (hx : 0 < x) (hla : 0 ≤ la) (hl1 : la ≤ l) (hl2 : l ≤ lb) :
    let z2 := fun lam => ((1 + f) * z1 + lam) / (x + f + lam)
    Llyness (z2 l) z1 ≤ maxR (Llyness (z2 la) z1) (Llyness (z2 lb) z1) := by
  intro z2
  have hl : 0 ≤ l := le_trans' hla hl1
  have hlb : 0 ≤ lb := le_trans' hl hl2
  have h1f : 0 < 1 + f := add_pos_of_pos_of_nonneg' zero_lt_one' hf
  have hD : ∀ lam : R, 0 ≤ lam → 0 < x + f + lam := fun lam hlam =>
    add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hx hf) hlam
  have hN : ∀ lam : R, 0 ≤ lam → 0 < (1 + f) * z1 + lam := fun lam hlam =>
    add_pos_of_pos_of_nonneg' (mul_pos' h1f hz1) hlam
  have hz2_pos : ∀ lam : R, 0 ≤ lam → 0 < z2 lam := fun lam hlam => div_pos' (hN lam hlam) (hD lam hlam)
  have hza := hz2_pos la hla; have hzl := hz2_pos l hl; have hzb := hz2_pos lb hlb
  -- z2 is monotone in lam: z2 u - z2 v = (u - v) * (x + f - (1 + f) * z1) / ((x + f + u) * (x + f + v))
  have hz2_diff : ∀ u v : R, 0 ≤ u → 0 ≤ v →
      z2 u - z2 v = (u - v) * (x + f - (1 + f) * z1) / ((x + f + u) * (x + f + v)) := by
    intro u v hu hv
    show ((1 + f) * z1 + u) / (x + f + u) - ((1 + f) * z1 + v) / (x + f + v) = _
    rw [div_sub_div' (ne_of_gt' (hD u hu)) (ne_of_gt' (hD v hv))]
    congr 1
    let pL := sSub (sMul (sAdd pV0 pV2) (sAdd pV1 pV3)) (sMul (sAdd pV0 pV3) (sAdd pV1 pV2))
    let pR := sMul (sSub pV2 pV3) (sSub pV1 pV0)
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := (1 + f) * z1) (x1 := x + f) (x2 := u) (x3 := v) (x4 := 0) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
  -- So z2 l lies between z2 la and z2 lb!
  have hbetween : (z2 la ≤ z2 l ∧ z2 l ≤ z2 lb) ∨ (z2 lb ≤ z2 l ∧ z2 l ≤ z2 la) := by
    cases F.le_total 0 (x + f - (1 + f) * z1) with
    | inl hnn =>
      left; constructor
      · exact le_of_sub_nonneg' (by rw [hz2_diff l la hl hla]; exact div_nonneg' (mul_nonneg' (sub_nonneg_of_le' hl1) hnn) (mul_pos' (hD l hl) (hD la hla)))
      · exact le_of_sub_nonneg' (by rw [hz2_diff lb l hlb hl]; exact div_nonneg' (mul_nonneg' (sub_nonneg_of_le' hl2) hnn) (mul_pos' (hD lb hlb) (hD l hl)))
    | inr hnp =>
      have hnn : 0 ≤ -(x + f - (1 + f) * z1) := by have h := neg_le_neg' hnp; rw [neg_zero'] at h; exact h
      right; constructor
      · exact le_of_sub_nonneg' (by
          rw [hz2_diff l lb hl hlb]
          have h1 : (l - lb) * (x + f - (1 + f) * z1) = (lb - l) * (-(x + f - (1 + f) * z1)) := by
            rw [mul_neg', ← neg_mul']; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [h1]; exact div_nonneg' (mul_nonneg' (sub_nonneg_of_le' hl2) hnn) (mul_pos' (hD l hl) (hD lb hlb)))
      · exact le_of_sub_nonneg' (by
          rw [hz2_diff la l hla hl]
          have h1 : (la - l) * (x + f - (1 + f) * z1) = (l - la) * (-(x + f - (1 + f) * z1)) := by
            rw [mul_neg', ← neg_mul']; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [h1]; exact div_nonneg' (mul_nonneg' (sub_nonneg_of_le' hl1) hnn) (mul_pos' (hD la hla) (hD l hl)))
  -- Quasiconvexity of Llyness z z1 in z > 0:
  have hqconv : ∀ u v w : R, 0 < u → 0 < v → 0 < w → u ≤ v → v ≤ w →
      Llyness v z1 ≤ maxR (Llyness u z1) (Llyness w z1) := by
    intro u v w hu hv hw huv hvw
    have hLsym : ∀ a b : R, Llyness a b = Llyness b a := by
      intro a b; unfold Llyness; rw [mul_comm' (1 + a) (1 + b), add_comm' a b, mul_comm' a b]
    cases F.le_total (v * v) z1 with
    | inl hvv =>
      -- v*v <= z1 => u*v <= z1 => L(u, z1) - L(v, z1) = (1+z1)*(v-u)*(z1 - u*v)/(z1*u*v) >= 0!
      have huv_le : u * v ≤ z1 := le_trans' (mul_le_mul_of_nonneg_right' huv (le_of_lt' hv)) hvv
      have hle : Llyness v z1 ≤ Llyness u z1 := by
        apply le_of_sub_nonneg'
        rw [hLsym u z1, Llyness_diff_eq hz1 hu hv]
        exact div_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' hz1)) (sub_nonneg_of_le' huv)) (sub_nonneg_of_le' huv_le)) (mul_pos' (mul_pos' hz1 hu) hv)
      exact le_trans' hle (le_max_left' _ _)
    | inr hvv =>
      -- z1 <= v*v => z1 <= v*w => L(w, z1) - L(v, z1) = (1+z1)*(w-v)*(v*w - z1)/(z1*w*v) >= 0!
      have hvw_ge : z1 ≤ v * w := le_trans' hvv (mul_le_mul_of_nonneg_left' hvw (le_of_lt' hv))
      have hle : Llyness v z1 ≤ Llyness w z1 := by
        apply le_of_sub_nonneg'
        rw [hLsym w z1, Llyness_diff_eq hz1 hw hv]
        have hrew : (1 + z1) * (v - w) * (z1 - w * v) = (1 + z1) * (w - v) * (v * w - z1) := by
          have f1 : -(w - v) = v - w := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          have f2 : -(v * w - z1) = z1 - w * v := by rw [mul_comm' v w, sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [← f1, ← f2, mul_neg' (1 + z1), neg_mul', mul_neg', neg_neg']
        rw [hrew]
        exact div_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' hz1)) (sub_nonneg_of_le' hvw)) (sub_nonneg_of_le' hvw_ge)) (mul_pos' (mul_pos' hz1 hw) hv)
      exact le_trans' hle (le_max_right' _ _)
  rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hqconv (z2 la) (z2 l) (z2 lb) hza hzl hzb h1 h2
  · have h := hqconv (z2 lb) (z2 l) (z2 la) hzb hzl hza h1 h2
    exact le_trans' h (max_le' (le_max_right' _ _) (le_max_left' _ _))

-- 4-variable polynomial certificates for Quadrant 2 Subcase II.2 UP & DN:
def p_up_a : P4 :=
  let L1 := dV0; let f := dV1; let u := dV2; let v := dV3
  let X := add4 dC1 u; let Y := add4 dC1 v; let XY := mul4 X Y
  let N1 := add4 (mul4 (add4 dC1 f) XY) (mul4 L1 Y)
  let D1 := add4 dC1 (mul4 (add4 f L1) Y)
  let N2 := add4 (mul4 (add4 dC1 f) N1) (mul4 L1 D1)
  let D2r := add4 (add4 X f) L1
  let T1 := mul4 (add4 dC1 X) (mul4 (sub4 (mul4 N1 Y) D1) (mul4 (sub4 (mul4 XY D1) N1) (mul4 N2 D2r)))
  let T2 := mul4 Y (mul4 (add4 D1 N1) (mul4 (sub4 N2 (mul4 X (mul4 D2r D1))) (sub4 (mul4 N1 D2r) (mul4 X N2))))
  let lb := mul4 (add4 L1 f) (add4 (mul4 u u) (mul4 v v))
  sub4 (add4 T1 T2) lb

def p_up_b : P4 :=
  let L1 := dV0; let f := dV1; let u := dV2; let v := dV3
  let X := add4 dC1 u; let Y := add4 dC1 v; let XY := mul4 X Y
  let L2 := mul4 XY L1
  let N1 := add4 (mul4 (add4 dC1 f) XY) (mul4 L1 Y)
  let D1 := add4 dC1 (mul4 (add4 f L1) Y)
  let N2 := add4 (mul4 (add4 dC1 f) N1) (mul4 L2 D1)
  let D2r := add4 (add4 X f) L2
  let T1 := mul4 (add4 dC1 X) (mul4 (sub4 (mul4 N1 Y) D1) (mul4 (sub4 (mul4 XY D1) N1) (mul4 N2 D2r)))
  let T2 := mul4 Y (mul4 (add4 D1 N1) (mul4 (sub4 N2 (mul4 X (mul4 D2r D1))) (sub4 (mul4 N1 D2r) (mul4 X N2))))
  let lb := mul4 (add4 L1 f) (add4 (mul4 u u) (mul4 v v))
  sub4 (add4 T1 T2) lb

def p_dn_a : P4 :=
  let L1 := dV0; let f := dV1; let u := dV2; let v := dV3
  let X := add4 dC1 u; let Y := add4 dC1 v; let XY := mul4 X Y
  let N1 := add4 (add4 dC1 f) (mul4 L1 X)
  let D1r := add4 (add4 Y f) L1
  let N2 := mul4 (add4 dC1 f) N1
  let D2r := add4 dC1 (mul4 f X)
  let T1 := mul4 (add4 X dC1) (mul4 (sub4 N1 (mul4 XY D1r)) (mul4 (sub4 D1r (mul4 Y N1)) (mul4 N2 D2r)))
  let T2 := mul4 Y (mul4 (add4 (mul4 X D1r) N1) (mul4 (sub4 (mul4 X N2) (mul4 D2r D1r)) (sub4 (mul4 N1 D2r) N2)))
  let lb := mul4 (add4 L1 f) (add4 (mul4 u u) (mul4 v v))
  sub4 (add4 T1 T2) lb

def p_dn_b : P4 :=
  let L1 := dV0; let f := dV1; let u := dV2; let v := dV3
  let X := add4 dC1 u; let Y := add4 dC1 v; let XY := mul4 X Y
  let N1 := add4 (add4 dC1 f) (mul4 L1 X)
  let D1r := add4 (add4 Y f) L1
  let N2 := add4 (mul4 (add4 dC1 f) N1) (mul4 L1 (mul4 X D1r))
  let D2r := add4 dC1 (mul4 (add4 f L1) X)
  let T1 := mul4 (add4 X dC1) (mul4 (sub4 N1 (mul4 XY D1r)) (mul4 (sub4 D1r (mul4 Y N1)) (mul4 N2 D2r)))
  let T2 := mul4 Y (mul4 (add4 (mul4 X D1r) N1) (mul4 (sub4 (mul4 X N2) (mul4 D2r D1r)) (sub4 (mul4 N1 D2r) N2)))
  let lb := mul4 (add4 L1 f) (add4 (mul4 u u) (mul4 v v))
  sub4 (add4 T1 T2) lb

private theorem Llyness_UP_endpoint_eq {L1 f lam2 X Y : R}
    (hL1 : 0 ≤ L1) (hf : 0 ≤ f) (hlam2 : 0 ≤ lam2) (hX : 0 < X) (hY : 0 < Y) :
    let x := X; let y := 1 / Y; let XY := X * Y
    let N1 := (1 + f) * XY + L1 * Y
    let D1 := 1 + (f + L1) * Y
    let N2 := (1 + f) * N1 + lam2 * D1
    let D2r := X + f + lam2
    let z1 := ((1 + f) * x + L1) / (y + f + L1)
    let z2 := ((1 + f) * z1 + lam2) / (x + f + lam2)
    let T1 := (1 + X) * ((N1 * Y - D1) * ((XY * D1 - N1) * (N2 * D2r)))
    let T2 := Y * ((D1 + N1) * ((N2 - X * (D2r * D1)) * (N1 * D2r - X * N2)))
    Llyness x y - Llyness z2 z1 = (T1 + T2) / (X * Y * N1 * D1 * N2 * D2r) := by
  intro x y XY N1 D1 N2 D2r z1 z2 T1 T2
  have h1f : 0 < 1 + f := add_pos_of_pos_of_nonneg' zero_lt_one' hf
  have hy : 0 < y := div_pos' zero_lt_one' hY
  have hN1 : 0 < N1 := add_pos_of_pos_of_nonneg' (mul_pos' h1f (mul_pos' hX hY)) (mul_nonneg' hL1 (le_of_lt' hY))
  have hD1 : 0 < D1 := add_pos_of_pos_of_nonneg' zero_lt_one' (mul_nonneg' (add_nonneg' hf hL1) (le_of_lt' hY))
  have hN2 : 0 < N2 := add_pos_of_pos_of_nonneg' (mul_pos' h1f hN1) (mul_nonneg' hlam2 (le_of_lt' hD1))
  have hD2r : 0 < D2r := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hX hf) hlam2
  have hyY : y * Y = 1 := div_mul_cancel' (ne_of_gt' hY)
  have hz1_eq : z1 = N1 / D1 := by
    have h1 : ((1 + f) * x + L1) * Y = N1 := by rw [right_distrib', mul_assoc' (1 + f) X Y]
    have h2 : (y + f + L1) * Y = D1 := by
      rw [add_assoc' y f L1, right_distrib', hyY]
    have hd : y + f + L1 ≠ 0 := ne_of_gt' (add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hy hf) hL1)
    have h := div_mul_div' ((1 + f) * x + L1) (y + f + L1) Y Y hd (ne_of_gt' hY)
    rw [div_self' (ne_of_gt' hY), mul_one', h1, h2] at h; exact h
  have hz2_eq : z2 = N2 / (D2r * D1) := by
    dsimp only [z2]
    rw [hz1_eq]
    have h1 : ((1 + f) * (N1 / D1) + lam2) * D1 = N2 := by
      rw [right_distrib', mul_assoc' (1 + f), div_mul_cancel' (ne_of_gt' hD1)]
    have h := div_mul_div' ((1 + f) * (N1 / D1) + lam2) D2r D1 D1 (ne_of_gt' hD2r) (ne_of_gt' hD1)
    rw [div_self' (ne_of_gt' hD1), mul_one', h1] at h; exact h
  have hz1 : 0 < z1 := by rw [hz1_eq]; exact div_pos' hN1 hD1
  have hz2 : 0 < z2 := by rw [hz2_eq]; exact div_pos' hN2 (mul_pos' hD2r hD1)
  have hsplit : Llyness x y - Llyness z2 z1 = (Llyness x y - Llyness z1 x) + (Llyness z1 x - Llyness z2 z1) := by
    rw [sub_def', sub_def', sub_def', add_assoc', ← add_assoc' (-Llyness z1 x) (Llyness z1 x), add_left_neg', zero_add']
  let Den := X * Y * N1 * D1 * N2 * D2r
  have hDen : 0 < Den := mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hX hY) hN1) hD1) hN2) hD2r
  have hterm1 : Llyness x y - Llyness z1 x = T1 / Den := by
    rw [Llyness_diff_eq hX hy hz1]
    have hmul : (1 + x) * (z1 - y) * (x - y * z1) / (x * y * z1) * Den = T1 := by
      have hden1 : x * y * z1 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' hX hy) hz1)
      have hDen_fac : Den = (x * y * z1) * ((Y * D1) * (Y * D1) * (N2 * D2r)) := by
        rw [hz1_eq]
        have h1 : x * y * (N1 / D1) * ((Y * D1) * (Y * D1) * (N2 * D2r)) =
            X * (y * Y) * ((N1 / D1) * D1) * (Y * D1) * (N2 * D2r) := by
          have ha : x * y * (N1 / D1) * ((Y * D1) * (Y * D1)) = X * (y * Y) * ((N1 / D1) * D1) * (Y * D1) := by
            let pL := sMul (sMul (sMul pV0 pV1) pV2) (sMul (sMul pV3 pV4) (sMul pV3 pV4))
            let pR := sMul (sMul (sMul pV0 (sMul pV1 pV3)) (sMul pV2 pV4)) (sMul pV3 pV4)
            have hchk : sSub pL pR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := X) (x1 := y) (x2 := N1 / D1) (x3 := Y) (x4 := D1) hchk
            simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
          rw [← mul_assoc' (x * y * (N1 / D1)) ((Y * D1) * (Y * D1)) (N2 * D2r), ha]
        rw [h1, hyY, div_mul_cancel' (ne_of_gt' hD1), mul_one']
        let pL := sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4
        let pR := sMul (sMul (sMul pV0 pV2) (sMul pV1 pV3)) pV4
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := X) (x1 := Y) (x2 := N1) (x3 := D1) (x4 := N2 * D2r) hchk
        simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
        show X * Y * N1 * D1 * N2 * D2r = X * N1 * (Y * D1) * (N2 * D2r)
        rw [mul_assoc' (X * Y * N1 * D1) N2 D2r]; exact hev
      rw [hDen_fac, ← mul_assoc', div_mul_cancel' hden1]
      have hf1 : (z1 - y) * (Y * D1) = N1 * Y - D1 := by
        rw [hz1_eq, sub_mul', mul_comm' Y D1, ← mul_assoc' (N1 / D1) D1 Y, div_mul_cancel' (ne_of_gt' hD1),
            mul_comm' D1 Y, ← mul_assoc' y Y D1, hyY, one_mul']
      have hf2 : (x - y * z1) * (Y * D1) = XY * D1 - N1 := by
        rw [hz1_eq, sub_mul', ← mul_assoc' X Y D1, swap4' y (N1 / D1) Y D1, hyY, div_mul_cancel' (ne_of_gt' hD1), one_mul']
      have hpair : (1 + x) * (z1 - y) * (x - y * z1) * ((Y * D1) * (Y * D1) * (N2 * D2r)) =
          (1 + X) * (((z1 - y) * (Y * D1)) * (((x - y * z1) * (Y * D1)) * (N2 * D2r))) := by
        let pL := sMul (sMul (sMul pV0 pV1) pV2) (sMul (sMul pV3 pV3) pV4)
        let pR := sMul pV0 (sMul (sMul pV1 pV3) (sMul (sMul pV2 pV3) pV4))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := 1 + X) (x1 := z1 - y) (x2 := x - y * z1) (x3 := Y * D1) (x4 := N2 * D2r) hchk
        simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
      rw [hpair, hf1, hf2]
    have hdiv := congrArg (· / Den) hmul
    change _ * Den / Den = _ at hdiv; rw [mul_div_cancel_right' (ne_of_gt' hDen)] at hdiv; exact hdiv
  have hterm2 : Llyness z1 x - Llyness z2 z1 = T2 / Den := by
    rw [Llyness_diff_eq hz1 hX hz2]
    have hmul : (1 + z1) * (z2 - x) * (z1 - x * z2) / (z1 * x * z2) * Den = T2 := by
      have hden2 : z1 * x * z2 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' hz1 hX) hz2)
      have hDen_fac : Den = (z1 * x * z2) * (Y * D1 * (D2r * D1) * (D2r * D1)) := by
        rw [hz1_eq, hz2_eq]
        have h1 : (N1 / D1) * X * (N2 / (D2r * D1)) * (Y * D1 * (D2r * D1) * (D2r * D1)) =
            ((N1 / D1) * D1) * ((N2 / (D2r * D1)) * (D2r * D1)) * (X * Y * (D2r * D1)) := by
          let pL := sMul (sMul (sMul pV0 pV1) pV2) (sMul (sMul (sMul pV3 pV4) pV0) pV0)
          -- Use 5 vars: N1/D1, N2/(D2r*D1), X*Y, D1, D2r*D1
          have ha : (N1 / D1) * X * (N2 / (D2r * D1)) * (Y * D1 * (D2r * D1) * (D2r * D1)) =
              ((N1 / D1) * D1) * ((N2 / (D2r * D1)) * (D2r * D1)) * ((X * Y) * (D2r * D1)) := by
            have hb : (N1 / D1) * X * (N2 / (D2r * D1)) * (Y * D1) = (N1 / D1) * (N2 / (D2r * D1)) * (X * Y) * D1 := by
              let rL := sMul (sMul (sMul pV0 pV1) pV2) (sMul pV3 pV4)
              let rR := sMul (sMul (sMul pV0 pV2) (sMul pV1 pV3)) pV4
              have hchk : sSub rL rR = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := N1 / D1) (x1 := X) (x2 := N2 / (D2r * D1)) (x3 := Y) (x4 := D1) hchk
              simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
            rw [← mul_assoc' ((N1 / D1) * X * (N2 / (D2r * D1))) (Y * D1 * (D2r * D1)) (D2r * D1),
                ← mul_assoc' ((N1 / D1) * X * (N2 / (D2r * D1))) (Y * D1) (D2r * D1), hb]
            let rL := sMul (sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4) pV4
            let rR := sMul (sMul (sMul pV0 pV3) (sMul pV1 pV4)) (sMul pV2 pV4)
            have hchk : sSub rL rR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := N1 / D1) (x1 := N2 / (D2r * D1)) (x2 := X * Y) (x3 := D1) (x4 := D2r * D1) hchk
            simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
          exact ha
        rw [h1, div_mul_cancel' (ne_of_gt' hD1), div_mul_cancel' (ne_of_gt' (mul_pos' hD2r hD1))]
        show X * Y * N1 * D1 * N2 * D2r = N1 * N2 * (X * Y * (D2r * D1))
        let rL := sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4
        let rR := sMul (sMul pV1 pV3) (sMul pV0 (sMul pV4 pV2))
        have hchk : sSub rL rR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := X * Y) (x1 := N1) (x2 := D1) (x3 := N2) (x4 := D2r) hchk
        simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
      rw [hDen_fac, ← mul_assoc', div_mul_cancel' hden2]
      have hf1 : (1 + z1) * D1 = D1 + N1 := by
        rw [hz1_eq, right_distrib', one_mul', div_mul_cancel' (ne_of_gt' hD1)]
      have hf2 : (z2 - x) * (D2r * D1) = N2 - X * (D2r * D1) := by
        rw [hz2_eq, sub_mul', div_mul_cancel' (ne_of_gt' (mul_pos' hD2r hD1))]
      have hf3 : (z1 - x * z2) * (D2r * D1) = N1 * D2r - X * N2 := by
        rw [hz1_eq, hz2_eq, sub_mul']
        have ha : (N1 / D1) * (D2r * D1) = N1 * D2r := by
          rw [mul_comm' D2r D1, ← mul_assoc', div_mul_cancel' (ne_of_gt' hD1)]
        have hb : X * (N2 / (D2r * D1)) * (D2r * D1) = X * N2 := by
          rw [mul_assoc' X, div_mul_cancel' (ne_of_gt' (mul_pos' hD2r hD1))]
        rw [ha, hb]
      have hpair : (1 + z1) * (z2 - x) * (z1 - x * z2) * (Y * D1 * (D2r * D1) * (D2r * D1)) =
          Y * (((1 + z1) * D1) * (((z2 - x) * (D2r * D1)) * ((z1 - x * z2) * (D2r * D1)))) := by
        -- 5 vars: 1+z1, z2-x, z1-x*z2, Y*D1 -> wait 6 vars, pull Y out first!
        have h1 : Y * D1 * (D2r * D1) * (D2r * D1) = Y * (D1 * (D2r * D1) * (D2r * D1)) := by
          rw [mul_assoc' Y D1 (D2r * D1), mul_assoc' Y (D1 * (D2r * D1)) (D2r * D1)]
        rw [h1, mul_comm' Y, ← mul_assoc', mul_comm' _ Y]
        congr 1
        let pL := sMul (sMul (sMul pV0 pV1) pV2) (sMul (sMul pV3 pV4) pV4)
        let pR := sMul (sMul pV0 pV3) (sMul (sMul pV1 pV4) (sMul pV2 pV4))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := 1 + z1) (x1 := z2 - x) (x2 := z1 - x * z2) (x3 := D1) (x4 := D2r * D1) hchk
        simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
      rw [hpair, hf1, hf2, hf3]
    have hdiv := congrArg (· / Den) hmul
    change _ * Den / Den = _ at hdiv; rw [mul_div_cancel_right' (ne_of_gt' hDen)] at hdiv; exact hdiv
  rw [hsplit, hterm1, hterm2, ← add_div']

private theorem Llyness_DN_endpoint_eq {L1 f lam2 X Y : R}
    (hL1 : 0 ≤ L1) (hf : 0 ≤ f) (hlam2 : 0 ≤ lam2) (hX : 0 < X) (hY : 0 < Y) :
    let x := 1 / X; let y := Y; let XY := X * Y
    let N1 := (1 + f) + L1 * X
    let D1r := Y + f + L1
    let N2 := (1 + f) * N1 + lam2 * (X * D1r)
    let D2r := 1 + (f + lam2) * X
    let z1 := ((1 + f) * x + L1) / (y + f + L1)
    let z2 := ((1 + f) * z1 + lam2) / (x + f + lam2)
    let T1 := (X + 1) * ((N1 - XY * D1r) * ((D1r - Y * N1) * (N2 * D2r)))
    let T2 := Y * ((X * D1r + N1) * ((X * N2 - D2r * D1r) * (N1 * D2r - N2)))
    Llyness x y - Llyness z2 z1 = (T1 + T2) / (X * Y * N1 * D1r * N2 * D2r) := by
  intro x y XY N1 D1r N2 D2r z1 z2 T1 T2
  have h1f : 0 < 1 + f := add_pos_of_pos_of_nonneg' zero_lt_one' hf
  have hx : 0 < x := div_pos' zero_lt_one' hX
  have hN1 : 0 < N1 := add_pos_of_pos_of_nonneg' h1f (mul_nonneg' hL1 (le_of_lt' hX))
  have hD1r : 0 < D1r := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hY hf) hL1
  have hN2 : 0 < N2 := add_pos_of_pos_of_nonneg' (mul_pos' h1f hN1) (mul_nonneg' hlam2 (le_of_lt' (mul_pos' hX hD1r)))
  have hD2r : 0 < D2r := add_pos_of_pos_of_nonneg' zero_lt_one' (mul_nonneg' (add_nonneg' hf hlam2) (le_of_lt' hX))
  have hxX : x * X = 1 := div_mul_cancel' (ne_of_gt' hX)
  have hz1_eq : z1 = N1 / (X * D1r) := by
    have h1 : ((1 + f) * x + L1) * X = N1 := by
      rw [right_distrib', mul_assoc' (1 + f) x X, hxX, mul_one']
    have h := div_mul_div' ((1 + f) * x + L1) D1r X X (ne_of_gt' hD1r) (ne_of_gt' hX)
    rw [div_self' (ne_of_gt' hX), mul_one', h1, mul_comm' D1r X] at h; exact h
  have hz2_eq : z2 = N2 / (D1r * D2r) := by
    dsimp only [z2]
    rw [hz1_eq]
    have h1 : ((1 + f) * (N1 / (X * D1r)) + lam2) * (X * D1r) = N2 := by
      rw [right_distrib', mul_assoc' (1 + f), div_mul_cancel' (ne_of_gt' (mul_pos' hX hD1r))]
    have h2 : (x + f + lam2) * (X * D1r) = D1r * D2r := by
      have ha : (x + f + lam2) * X = D2r := by
        rw [add_assoc' x f lam2, right_distrib', hxX]
      rw [← mul_assoc', ha, mul_comm']
    have hd : x + f + lam2 ≠ 0 := ne_of_gt' (add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hx hf) hlam2)
    have h := div_mul_div' ((1 + f) * (N1 / (X * D1r)) + lam2) (x + f + lam2) (X * D1r) (X * D1r) hd (ne_of_gt' (mul_pos' hX hD1r))
    rw [div_self' (ne_of_gt' (mul_pos' hX hD1r)), mul_one', h1, h2] at h; exact h
  have hz1 : 0 < z1 := by rw [hz1_eq]; exact div_pos' hN1 (mul_pos' hX hD1r)
  have hz2 : 0 < z2 := by rw [hz2_eq]; exact div_pos' hN2 (mul_pos' hD1r hD2r)
  have hsplit : Llyness x y - Llyness z2 z1 = (Llyness x y - Llyness z1 x) + (Llyness z1 x - Llyness z2 z1) := by
    rw [sub_def', sub_def', sub_def', add_assoc', ← add_assoc' (-Llyness z1 x) (Llyness z1 x), add_left_neg', zero_add']
  let Den := X * Y * N1 * D1r * N2 * D2r
  have hDen : 0 < Den := mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hX hY) hN1) hD1r) hN2) hD2r
  have hterm1 : Llyness x y - Llyness z1 x = T1 / Den := by
    rw [Llyness_diff_eq hx hY hz1]
    have hmul : (1 + x) * (z1 - y) * (x - y * z1) / (x * y * z1) * Den = T1 := by
      have hden1 : x * y * z1 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' hx hY) hz1)
      have hDen_fac : Den = (x * y * z1) * (X * (X * D1r) * (X * D1r) * (N2 * D2r)) := by
        rw [hz1_eq]
        have h1 : x * Y * (N1 / (X * D1r)) * (X * (X * D1r) * (X * D1r) * (N2 * D2r)) =
            (x * X) * ((N1 / (X * D1r)) * (X * D1r)) * (X * Y * D1r) * (N2 * D2r) := by
          rw [← mul_assoc' (x * Y * (N1 / (X * D1r))) (X * (X * D1r) * (X * D1r)) (N2 * D2r)]
          congr 1
          let pL := sMul (sMul (sMul pV0 pV1) pV2) (sMul (sMul pV3 pV4) pV4)
          let pR := sMul (sMul (sMul pV0 pV3) (sMul pV2 pV4)) (sMul (sMul pV3 pV1) pV4)
          -- Wait: pV4 is X*D1r, so pV3*pV1*pV4 would have extra X! Use pV4 = X*D1r, need X*Y*D1r = Y*(X*D1r)!
          let rL := sMul (sMul (sMul pV0 pV1) pV2) (sMul (sMul pV3 pV4) pV4)
          let rR := sMul (sMul (sMul pV0 pV3) (sMul pV2 pV4)) (sMul pV1 pV4)
          have hchk : sSub rL rR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := Y) (x2 := N1 / (X * D1r)) (x3 := X) (x4 := X * D1r) hchk
          simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
          have hY_eq : Y * (X * D1r) = X * Y * D1r := by rw [← mul_assoc', mul_comm' Y X]
          rw [hY_eq] at hev; exact hev
        rw [h1, hxX, div_mul_cancel' (ne_of_gt' (mul_pos' hX hD1r)), one_mul']
        show X * Y * N1 * D1r * N2 * D2r = N1 * (X * Y * D1r) * (N2 * D2r)
        let rL := sMul (sMul (sMul pV0 pV1) pV2) pV3
        let rR := sMul (sMul pV1 (sMul pV0 pV2)) pV3
        have hchk : sSub rL rR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := X * Y) (x1 := N1) (x2 := D1r) (x3 := N2 * D2r) (x4 := 0) hchk
        simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
        rw [mul_assoc' (X * Y * N1 * D1r) N2 D2r]; exact hev
      rw [hDen_fac, ← mul_assoc', div_mul_cancel' hden1]
      have hf1 : (1 + x) * X = X + 1 := by rw [right_distrib', one_mul', hxX]
      have hf2 : (z1 - y) * (X * D1r) = N1 - XY * D1r := by
        rw [hz1_eq, sub_mul', div_mul_cancel' (ne_of_gt' (mul_pos' hX hD1r)), ← mul_assoc' Y X D1r, mul_comm' Y X]
      have hf3 : (x - y * z1) * (X * D1r) = D1r - Y * N1 := by
        rw [hz1_eq, sub_mul', ← mul_assoc' x X D1r, hxX, one_mul', mul_assoc' Y, div_mul_cancel' (ne_of_gt' (mul_pos' hX hD1r))]
      have hpair : (1 + x) * (z1 - y) * (x - y * z1) * (X * (X * D1r) * (X * D1r) * (N2 * D2r)) =
          ((1 + x) * X) * (((z1 - y) * (X * D1r)) * (((x - y * z1) * (X * D1r)) * (N2 * D2r))) := by
        rw [← mul_assoc' ((1 + x) * (z1 - y) * (x - y * z1)) (X * (X * D1r) * (X * D1r)) (N2 * D2r)]
        have h1 : (1 + x) * (z1 - y) * (x - y * z1) * (X * (X * D1r) * (X * D1r)) =
            ((1 + x) * X) * ((z1 - y) * (X * D1r)) * ((x - y * z1) * (X * D1r)) := by
          let rL := sMul (sMul (sMul pV0 pV1) pV2) (sMul (sMul pV3 pV4) pV4)
          let rR := sMul (sMul (sMul pV0 pV3) (sMul pV1 pV4)) (sMul pV2 pV4)
          have hchk : sSub rL rR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := 1 + x) (x1 := z1 - y) (x2 := x - y * z1) (x3 := X) (x4 := X * D1r) hchk
          simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
        rw [h1, mul_assoc' ((1 + x) * X), mul_assoc' ((1 + x) * X), mul_assoc' ((z1 - y) * (X * D1r))]
      rw [hpair, hf1, hf2, hf3]
    have hdiv := congrArg (· / Den) hmul
    change _ * Den / Den = _ at hdiv; rw [mul_div_cancel_right' (ne_of_gt' hDen)] at hdiv; exact hdiv
  have hterm2 : Llyness z1 x - Llyness z2 z1 = T2 / Den := by
    rw [Llyness_diff_eq hz1 hx hz2]
    have hmul : (1 + z1) * (z2 - x) * (z1 - x * z2) / (z1 * x * z2) * Den = T2 := by
      have hden2 : z1 * x * z2 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' hz1 hx) hz2)
      have hDen_fac : Den = (z1 * x * z2) * (Y * (X * D1r) * (X * (D1r * D2r)) * (X * (D1r * D2r))) := by
        -- Wait: check powers of X!
        -- z1*x*z2 = (N1/(X*D1r)) * (1/X) * (N2/(D1r*D2r)) = N1*N2 / (X^2 * D1r^2 * D2r)
        -- Den = X * Y * N1 * D1r * N2 * D2r
        -- So Den / (z1*x*z2) = Y * X^3 * D1r^3 * D2r^2 = Y * (X*D1r) * (X*D1r*D2r) * (X*D1r*D2r)!
        rw [hz1_eq, hz2_eq]
        have h1 : (N1 / (X * D1r)) * x * (N2 / (D1r * D2r)) * (Y * (X * D1r) * (X * (D1r * D2r)) * (X * (D1r * D2r))) =
            ((N1 / (X * D1r)) * (X * D1r)) * (x * X) * ((N2 / (D1r * D2r)) * (D1r * D2r)) * (Y * X * (D1r * D2r)) := by
          have ha : Y * (X * D1r) * (X * (D1r * D2r)) * (X * (D1r * D2r)) =
              ((X * D1r) * X * (D1r * D2r)) * (Y * X * (D1r * D2r)) := by
            let rL := sMul (sMul (sMul pV0 pV1) (sMul pV2 pV3)) (sMul pV2 pV3)
            let rR := sMul (sMul (sMul pV1 pV2) pV3) (sMul (sMul pV0 pV2) pV3)
            have hchk : sSub rL rR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := Y) (x1 := X * D1r) (x2 := X) (x3 := D1r * D2r) (x4 := 0) hchk
            simp only [rL, rR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
          rw [ha, ← mul_assoc' ((N1 / (X * D1r)) * x * (N2 / (D1r * D2r))) ((X * D1r) * X * (D1r * D2r)) (Y * X * (D1r * D2r))]
          congr 1
          rw [swap4' ((N1 / (X * D1r)) * x) (N2 / (D1r * D2r)) ((X * D1r) * X) (D1r * D2r),
              swap4' (N1 / (X * D1r)) x (X * D1r) X]
        rw [h1, div_mul_cancel' (ne_of_gt' (mul_pos' hX hD1r)), hxX, div_mul_cancel' (ne_of_gt' (mul_pos' hD1r hD2r)), mul_one']
        show X * Y * N1 * D1r * N2 * D2r = N1 * N2 * (Y * X * (D1r * D2r))
        let rL := sMul (sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4) pV0
        -- 5 vars: X*Y, N1, D1r, N2, D2r
        rw [mul_comm' Y X]
        let sL := sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4
        let sR := sMul (sMul pV1 pV3) (sMul pV0 (sMul pV2 pV4))
        have hchk : sSub sL sR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := X * Y) (x1 := N1) (x2 := D1r) (x3 := N2) (x4 := D2r) hchk
        simp only [sL, sR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
      rw [hDen_fac, ← mul_assoc', div_mul_cancel' hden2]
      have hf1 : (1 + z1) * (X * D1r) = X * D1r + N1 := by
        rw [hz1_eq, right_distrib', one_mul', div_mul_cancel' (ne_of_gt' (mul_pos' hX hD1r))]
      have hf2 : (z2 - x) * (X * (D1r * D2r)) = X * N2 - D2r * D1r := by
        rw [hz2_eq, sub_mul']
        have ha : (N2 / (D1r * D2r)) * (X * (D1r * D2r)) = X * N2 := by
          rw [mul_comm' X (D1r * D2r), ← mul_assoc', div_mul_cancel' (ne_of_gt' (mul_pos' hD1r hD2r)), mul_comm']
        have hb : x * (X * (D1r * D2r)) = D2r * D1r := by
          rw [← mul_assoc', hxX, one_mul', mul_comm']
        rw [ha, hb]
      have hf3 : (z1 - x * z2) * (X * (D1r * D2r)) = N1 * D2r - N2 := by
        rw [hz1_eq, hz2_eq, sub_mul']
        have ha : (N1 / (X * D1r)) * (X * (D1r * D2r)) = N1 * D2r := by
          rw [← mul_assoc' X D1r D2r, ← mul_assoc', div_mul_cancel' (ne_of_gt' (mul_pos' hX hD1r))]
        have hb : x * (N2 / (D1r * D2r)) * (X * (D1r * D2r)) = N2 := by
          rw [swap4' x (N2 / (D1r * D2r)) X (D1r * D2r), hxX, div_mul_cancel' (ne_of_gt' (mul_pos' hD1r hD2r)), one_mul']
        rw [ha, hb]
      have hpair : (1 + z1) * (z2 - x) * (z1 - x * z2) * (Y * (X * D1r) * (X * (D1r * D2r)) * (X * (D1r * D2r))) =
          Y * (((1 + z1) * (X * D1r)) * (((z2 - x) * (X * (D1r * D2r))) * ((z1 - x * z2) * (X * (D1r * D2r))))) := by
        have h1 : Y * (X * D1r) * (X * (D1r * D2r)) * (X * (D1r * D2r)) =
            Y * ((X * D1r) * (X * (D1r * D2r)) * (X * (D1r * D2r))) := by
          rw [mul_assoc' Y (X * D1r), mul_assoc' Y ((X * D1r) * (X * (D1r * D2r)))]
        rw [h1, mul_comm' Y, ← mul_assoc', mul_comm' _ Y]
        congr 1
        let pL := sMul (sMul (sMul pV0 pV1) pV2) (sMul (sMul pV3 pV4) pV4)
        let pR := sMul (sMul pV0 pV3) (sMul (sMul pV1 pV4) (sMul pV2 pV4))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := 1 + z1) (x1 := z2 - x) (x2 := z1 - x * z2) (x3 := X * D1r) (x4 := X * (D1r * D2r)) hchk
        simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
      rw [hpair, hf1, hf2, hf3]
    have hdiv := congrArg (· / Den) hmul
    change _ * Den / Den = _ at hdiv; rw [mul_div_cancel_right' (ne_of_gt' hDen)] at hdiv; exact hdiv
  rw [hsplit, hterm1, hterm2, ← add_div']

/-- Uniform 2-step Lyapunov drop at an UP crossing (`m0 ≤ y ≤ 1 < x ≤ M0`) in Quadrant 2 Subcase II.2. -/
theorem Llyness_UP_two_step {a' e' g' f m0 M0 : R}
    (hchk_up_a : ok4 p_up_a = true) (hchk_up_b : ok4 p_up_b = true)
    (ha' : 0 ≤ a') (he' : 0 ≤ e') (hg' : 0 ≤ g') (hf : 0 ≤ f) (hdeg : 0 < a' + f + e' + g')
    (hm0 : 0 < m0) (hm0_le1 : m0 ≤ 1) (h1_leM0 : 1 ≤ M0) :
    ∃ c_up : R, 0 < c_up ∧
      ∀ x y : R, m0 ≤ y → y ≤ 1 → 1 < x → x ≤ M0 →
        let L1 := a' + e' * x + g' * y
        let z1 := ((1 + f) * x + L1) / (y + f + L1)
        let L2 := a' + e' * z1 + g' * x
        let z2 := ((1 + f) * z1 + L2) / (x + f + L2)
        1 < z1 ∧ z2 ≤ z1 ∧
        c_up * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤ Llyness x y - Llyness z2 z1 := by
  have hM0 : 0 < M0 := lt_of_lt_of_le' zero_lt_one' h1_leM0
  have h1f : 0 < 1 + f := add_pos_of_pos_of_nonneg' zero_lt_one' hf
  let μmin := (a' + f) + (e' + g') * m0
  have hμmin : 0 < μmin := by
    cases lt_or_ge' 0 (a' + f) with
    | inl h => exact add_pos_of_pos_of_nonneg' h (mul_nonneg' (add_nonneg' he' hg') (le_of_lt' hm0))
    | inr hle =>
      have h0 : a' + f = 0 := le_antisymm' hle (add_nonneg' ha' hf)
      have heg : 0 < e' + g' := by rw [h0, zero_add'] at hdeg; exact hdeg
      exact add_pos_of_nonneg_of_pos' (add_nonneg' ha' hf) (mul_pos' heg hm0)
  let Lmax := a' + (e' + g') * M0
  have hLmax_nn : 0 ≤ Lmax := add_nonneg' ha' (mul_nonneg' (add_nonneg' he' hg') (le_of_lt' hM0))
  let Ymax := 1 / m0
  have hYmax : 0 < Ymax := div_pos' zero_lt_one' hm0
  let XYmax := M0 * Ymax
  have hXYmax : 0 < XYmax := mul_pos' hM0 hYmax
  let N1max := (1 + f) * XYmax + Lmax * Ymax
  let D1max := 1 + (f + Lmax) * Ymax
  let L2max_b := XYmax * Lmax
  let N2max := (1 + f) * N1max + L2max_b * D1max
  let D2rmax := M0 + f + L2max_b
  let Kpoly := M0 * Ymax * N1max * D1max * N2max * D2rmax
  have hN1max : 0 < N1max := add_pos_of_pos_of_nonneg' (mul_pos' h1f hXYmax) (mul_nonneg' hLmax_nn (le_of_lt' hYmax))
  have hD1max : 0 < D1max := add_pos_of_pos_of_nonneg' zero_lt_one' (mul_nonneg' (add_nonneg' hf hLmax_nn) (le_of_lt' hYmax))
  have hN2max : 0 < N2max := add_pos_of_pos_of_nonneg' (mul_pos' h1f hN1max) (mul_nonneg' (mul_nonneg' (le_of_lt' hXYmax) hLmax_nn) (le_of_lt' hD1max))
  have hD2rmax : 0 < D2rmax := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hM0 hf) (mul_nonneg' (le_of_lt' hXYmax) hLmax_nn)
  have hKpoly : 0 < Kpoly := mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hM0 hYmax) hN1max) hD1max) hN2max) hD2rmax
  let Dstep := M0 + f + Lmax
  have hDstep : 0 < Dstep := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hM0 hf) hLmax_nn
  let Kdir := M0 * M0 * M0 * Dstep * Dstep
  have hKdir : 0 < Kdir := mul_pos' (mul_pos' (mul_pos' (mul_pos' hM0 hM0) hM0) hDstep) hDstep
  let c_up := minR (μmin / Kpoly) (μmin / Kdir)
  have hc_up : 0 < c_up := lt_min' (div_pos' hμmin hKpoly) (div_pos' hμmin hKdir)
  refine ⟨c_up, hc_up, fun x y hmy hy1 h1x hxM => ?_⟩
  intro L1 z1 L2 z2
  have hx : 0 < x := lt_trans' zero_lt_one' h1x
  have hy : 0 < y := lt_of_lt_of_le' hm0 hmy
  have hL1_nn : 0 ≤ L1 := add_nonneg' (add_nonneg' ha' (mul_nonneg' he' (le_of_lt' hx))) (mul_nonneg' hg' (le_of_lt' hy))
  have hL1_le : L1 ≤ Lmax := by
    have h1 : e' * x + g' * y ≤ (e' + g') * M0 := by
      rw [right_distrib']
      exact add_le_add' (mul_le_mul_of_nonneg_left' hxM he') (mul_le_mul_of_nonneg_left' (le_trans' hy1 h1_leM0) hg')
    show a' + e' * x + g' * y ≤ a' + (e' + g') * M0
    rw [add_assoc' a']; exact add_le_add_left' h1 a'
  have hL1f_ge : μmin ≤ L1 + f := by
    have h1 : (e' + g') * m0 ≤ e' * x + g' * y := by
      rw [right_distrib']
      exact add_le_add' (mul_le_mul_of_nonneg_left' (le_trans' hm0_le1 (le_of_lt' h1x)) he')
        (mul_le_mul_of_nonneg_left' hmy hg')
    have hL1f_eq : L1 + f = (a' + f) + (e' * x + g' * y) := by
      show a' + e' * x + g' * y + f = (a' + f) + (e' * x + g' * y)
      let pL := sAdd (sAdd (sAdd pV0 pV1) pV2) pV3
      let pR := sAdd (sAdd pV0 pV3) (sAdd pV1 pV2)
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a') (x1 := e' * x) (x2 := g' * y) (x3 := f) (x4 := 0) hchk
      simp only [pL, pR, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
    rw [hL1f_eq]; exact add_le_add_left' h1 (a' + f)
  have hD1 : 0 < y + f + L1 := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hy hf) hL1_nn
  -- Always 1 < z1 and z2 <= z1!
  have hz1_gt1 : 1 < z1 := by
    apply (lt_div_iff' hD1).mpr; rw [one_mul']
    have h1 : y + f + L1 < (1 + f) * x + L1 := by
      have ha : y + f < (1 + f) * x := by
        have h1a : 1 + f < (1 + f) * x := by have h := mul_lt_mul_of_pos_left' h1x h1f; rw [mul_one'] at h; exact h
        exact lt_of_le_of_lt' (add_le_add_right' hy1 f) h1a
      exact add_lt_add_right' ha L1
    exact h1
  have hz1 : 0 < z1 := lt_trans' zero_lt_one' hz1_gt1
  have hL2_nn : 0 ≤ L2 := add_nonneg' (add_nonneg' ha' (mul_nonneg' he' (le_of_lt' hz1))) (mul_nonneg' hg' (le_of_lt' hx))
  have hD2 : 0 < x + f + L2 := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hx hf) hL2_nn
  have hz2_le_z1 : z2 ≤ z1 := by
    apply (div_le_iff' hD2).mpr
    have h1 : (1 + f) * z1 + L2 ≤ z1 * (x + f + L2) := by
      rw [left_distrib', left_distrib', right_distrib', one_mul']
      have ha : z1 ≤ z1 * x := by have h := mul_le_mul_of_nonneg_left' (le_of_lt' h1x) (le_of_lt' hz1); rw [mul_one'] at h; exact h
      have hb : L2 ≤ z1 * L2 := by have h := mul_le_mul_of_nonneg_right' (le_of_lt' hz1_gt1) hL2_nn; rw [one_mul'] at h; exact h
      rw [mul_comm' z1 f]
      exact add_le_add' (add_le_add_right' ha (f * z1)) hb
    exact h1
  refine ⟨hz1_gt1, hz2_le_z1, ?_⟩
  cases lt_or_ge' x z1 with
  | inl hx_lt_z1 =>
    -- Case 1: z1 > x => L1 <= L2 <= X*Y*L1, apply quasiconvexity + p_up_a & p_up_b!
    let X := x; let Y := 1 / y
    have hY_ge1 : 1 ≤ Y := by apply (le_div_iff' hy).mpr; rw [one_mul']; exact hy1
    have hY_pos : 0 < Y := lt_of_lt_of_le' zero_lt_one' hY_ge1
    have hY_le : Y ≤ Ymax := div_le_div_of_nonneg_left' (le_of_lt' zero_lt_one') hm0 hmy
    have hXY_gt1 : 1 < X * Y := by
      have h := mul_lt_mul_of_pos_right' h1x hY_pos; rw [one_mul'] at h; exact lt_of_le_of_lt' hY_ge1 h
    have hy_eq : y = 1 / Y := by
      have h := div_mul_cancel' (a := (1 : R)) (b := y) (ne_of_gt' hy)
      have h2 := congrArg (· / Y) h; change (1 / y * y) / Y = 1 / Y at h2
      rw [mul_comm' (1 / y) y, mul_div_cancel_right' (ne_of_gt' hY_pos)] at h2; exact h2
    have hz1_le_XY : z1 ≤ X * Y := by
      apply (div_le_iff' hD1).mpr
      have h1 : (1 + f) * x + L1 ≤ (x * Y) * (y + f + L1) := by
        rw [left_distrib', left_distrib', right_distrib', one_mul']
        have ha : x = x * Y * y := by
          rw [mul_assoc', mul_comm' Y y]; show x = x * (y * (1 / y))
          rw [mul_div_cancel' (ne_of_gt' hy), mul_one']
        have hb : f * x ≤ x * Y * f := by
          rw [mul_comm' (x * Y) f, ← mul_assoc' f x Y]
          have h := mul_le_mul_of_nonneg_left' hY_ge1 (mul_nonneg' hf (le_of_lt' hx)); rw [mul_one'] at h; exact h
        have hc : L1 ≤ x * Y * L1 := by
          have h := mul_le_mul_of_nonneg_right' (le_of_lt' hXY_gt1) hL1_nn; rw [one_mul'] at h; exact h
        rw [← ha]; exact add_le_add' (add_le_add_left' hb x) hc
      exact h1
    have hL1_le_L2 : L1 ≤ L2 :=
      add_le_add' (add_le_add_left' (mul_le_mul_of_nonneg_left' (le_of_lt' hx_lt_z1) he') a')
        (mul_le_mul_of_nonneg_left' (le_of_lt' (lt_of_le_of_lt' hy1 h1x)) hg')
    have hL2_le_XY : L2 ≤ (X * Y) * L1 := by
      show a' + e' * z1 + g' * x ≤ (X * Y) * (a' + e' * x + g' * y)
      rw [left_distrib', left_distrib']
      have ha : a' ≤ X * Y * a' := by have h := mul_le_mul_of_nonneg_right' (le_of_lt' hXY_gt1) ha'; rw [one_mul'] at h; exact h
      have hb : e' * z1 ≤ X * Y * (e' * x) := by
        have h1 : z1 ≤ X * Y * x := by
          have h := mul_le_mul_of_nonneg_left' (le_of_lt' h1x) (le_of_lt' (mul_pos' hx hY_pos))
          rw [mul_one'] at h; exact le_trans' hz1_le_XY h
        have h2 := mul_le_mul_of_nonneg_left' h1 he'
        have hR : e' * (X * Y * x) = X * Y * (e' * x) := by rw [mul_comm' e', mul_assoc', mul_comm' x e']
        rw [hR] at h2; exact h2
      have hc : g' * x = X * Y * (g' * y) := by
        have h1 : Y * y = 1 := by show (1 / y) * y = 1; exact div_mul_cancel' (ne_of_gt' hy)
        have hR : X * Y * (g' * y) = g' * (X * (Y * y)) := by
          let pL := sMul (sMul pV0 pV1) (sMul pV2 pV3)
          let pR := sMul pV2 (sMul pV0 (sMul pV1 pV3))
          have hchk : sSub pL pR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := X) (x1 := Y) (x2 := g') (x3 := y) (x4 := 0) hchk
          simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
        rw [hR, h1, mul_one']
      rw [hc]; exact add_le_add' (add_le_add' ha hb) (le_refl' _)
    have hqconv := Llyness_quasiconvex_lambda hf hz1 hx hL1_nn hL1_le_L2 hL2_le_XY
    let z2a := ((1 + f) * z1 + L1) / (x + f + L1)
    let z2b := ((1 + f) * z1 + (X * Y) * L1) / (x + f + (X * Y) * L1)
    let u := X - 1; let v := Y - 1
    have hu : 0 < u := sub_pos_of_lt' h1x
    have hv : 0 ≤ v := sub_nonneg_of_le' hY_ge1
    have hX_eq : 1 + u = X := by show 1 + (X - 1) = X; rw [sub_def', add_comm' X (-1), ← add_assoc', add_right_neg', zero_add']
    have hY_eq : 1 + v = Y := by show 1 + (Y - 1) = Y; rw [sub_def', add_comm' Y (-1), ← add_assoc', add_right_neg', zero_add']
    have hv_ge : (y - 1) * (y - 1) ≤ v * v := by
      have h1 : 1 - y ≤ v := by
        have hv1 : v = (1 - y) / y := by show 1 / y - 1 = (1 - y) / y; rw [sub_div', div_self' (ne_of_gt' hy)]
        rw [hv1]; apply (le_div_iff' hy).mpr
        have h := mul_le_mul_of_nonneg_left' hy1 (sub_nonneg_of_le' hy1); rw [mul_one'] at h; exact h
      have hsq : (y - 1) * (y - 1) = (1 - y) * (1 - y) := by
        have hf1 : -(1 - y) = y - 1 := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        rw [← hf1, neg_mul', mul_neg', neg_neg']
      rw [hsq]
      exact le_trans' (mul_le_mul_of_nonneg_right' h1 (sub_nonneg_of_le' hy1)) (mul_le_mul_of_nonneg_left' h1 hv)
    -- Helper to bound endpoint drop for lam2 = L1 or lam2 = X*Y*L1!
    have hend : ∀ lam2 : R, 0 ≤ lam2 → lam2 ≤ L2max_b →
        (∀ T1 T2 : R,
          let N1 := (1 + f) * (X * Y) + L1 * Y
          let D1 := 1 + (f + L1) * Y
          let N2 := (1 + f) * N1 + lam2 * D1
          let D2r := X + f + lam2
          T1 = (1 + X) * ((N1 * Y - D1) * ((X * Y * D1 - N1) * (N2 * D2r))) →
          T2 = Y * ((D1 + N1) * ((N2 - X * (D2r * D1)) * (N1 * D2r - X * N2))) →
          (L1 + f) * (u * u + v * v) ≤ T1 + T2) →
        c_up * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
          Llyness x y - Llyness (((1 + f) * z1 + lam2) / (x + f + lam2)) z1 := by
      intro lam2 hlam2 hlam2_le hpoly_ge
      have hid := Llyness_UP_endpoint_eq hL1_nn hf hlam2 hx hY_pos
      dsimp only at hid
      rw [← hy_eq] at hid
      rw [hid]
      let N1 := (1 + f) * (X * Y) + L1 * Y
      let D1 := 1 + (f + L1) * Y
      let N2 := (1 + f) * N1 + lam2 * D1
      let D2r := X + f + lam2
      have hN1_pos : 0 < N1 := add_pos_of_pos_of_nonneg' (mul_pos' h1f (mul_pos' hx hY_pos)) (mul_nonneg' hL1_nn (le_of_lt' hY_pos))
      have hD1_pos : 0 < D1 := add_pos_of_pos_of_nonneg' zero_lt_one' (mul_nonneg' (add_nonneg' hf hL1_nn) (le_of_lt' hY_pos))
      have hN2_pos : 0 < N2 := add_pos_of_pos_of_nonneg' (mul_pos' h1f hN1_pos) (mul_nonneg' hlam2 (le_of_lt' hD1_pos))
      have hD2r_pos : 0 < D2r := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hx hf) hlam2
      have hDen_pos : 0 < X * Y * N1 * D1 * N2 * D2r :=
        mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hx hY_pos) hN1_pos) hD1_pos) hN2_pos) hD2r_pos
      have hXY_le : X * Y ≤ XYmax :=
        le_trans' (mul_le_mul_of_nonneg_right' hxM (le_of_lt' hY_pos)) (mul_le_mul_of_nonneg_left' hY_le (le_of_lt' hM0))
      have hN1_le : N1 ≤ N1max :=
        add_le_add' (mul_le_mul_of_nonneg_left' hXY_le (le_of_lt' h1f))
          (le_trans' (mul_le_mul_of_nonneg_right' hL1_le (le_of_lt' hY_pos)) (mul_le_mul_of_nonneg_left' hY_le hLmax_nn))
      have hD1_le : D1 ≤ D1max :=
        add_le_add_left' (le_trans' (mul_le_mul_of_nonneg_right' (add_le_add_left' hL1_le f) (le_of_lt' hY_pos))
          (mul_le_mul_of_nonneg_left' hY_le (add_nonneg' hf hLmax_nn))) 1
      have hN2_le : N2 ≤ N2max :=
        add_le_add' (mul_le_mul_of_nonneg_left' hN1_le (le_of_lt' h1f))
          (le_trans' (mul_le_mul_of_nonneg_right' hlam2_le (le_of_lt' hD1_pos)) (mul_le_mul_of_nonneg_left' hD1_le (mul_nonneg' (le_of_lt' hXYmax) hLmax_nn)))
      have hD2r_le : D2r ≤ D2rmax := add_le_add' (add_le_add_right' hxM f) hlam2_le
      have hDen_le : X * Y * N1 * D1 * N2 * D2r ≤ Kpoly := by
        have h1 := le_trans' (mul_le_mul_of_nonneg_right' hXY_le (le_of_lt' hN1_pos)) (mul_le_mul_of_nonneg_left' hN1_le (le_of_lt' hXYmax))
        have h2 := le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hD1_pos)) (mul_le_mul_of_nonneg_left' hD1_le (le_of_lt' (mul_pos' hXYmax hN1max)))
        have h3 := le_trans' (mul_le_mul_of_nonneg_right' h2 (le_of_lt' hN2_pos)) (mul_le_mul_of_nonneg_left' hN2_le (le_of_lt' (mul_pos' (mul_pos' hXYmax hN1max) hD1max)))
        exact le_trans' (mul_le_mul_of_nonneg_right' h3 (le_of_lt' hD2r_pos)) (mul_le_mul_of_nonneg_left' hD2r_le (le_of_lt' (mul_pos' (mul_pos' (mul_pos' hXYmax hN1max) hD1max) hN2max)))
      have hT_ge := hpoly_ge _ _ rfl rfl
      have hnum_ge : μmin * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤ (L1 + f) * (u * u + v * v) :=
        le_trans' (mul_le_mul_of_nonneg_right' hL1f_ge (add_nonneg' (sq_nonneg' _) (sq_nonneg' _)))
          (mul_le_mul_of_nonneg_left' (add_le_add_left' hv_ge (u * u)) (le_of_lt' (lt_of_lt_of_le' hμmin hL1f_ge)))
      have hdiv_le : μmin / Kpoly * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
          ((1 + X) * ((N1 * Y - D1) * ((X * Y * D1 - N1) * (N2 * D2r))) +
           Y * ((D1 + N1) * ((N2 - X * (D2r * D1)) * (N1 * D2r - X * N2)))) / (X * Y * N1 * D1 * N2 * D2r) := by
        rw [div_mul_eq_mul_div']
        exact le_trans' (div_le_div_of_nonneg_right' (le_trans' hnum_ge hT_ge) hKpoly)
          (div_le_div_of_nonneg_left' (le_trans' (mul_nonneg' (le_of_lt' hμmin) (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))) (le_trans' hnum_ge hT_ge)) hDen_pos hDen_le)
      exact le_trans' (mul_le_mul_of_nonneg_right' (min_le_left' _ _) (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))) hdiv_le
    have hL1_le_b : L1 ≤ L2max_b := by
      have h1 : 1 ≤ XYmax := le_trans' (le_of_lt' hXY_gt1)
        (le_trans' (mul_le_mul_of_nonneg_right' hxM (le_of_lt' hY_pos)) (mul_le_mul_of_nonneg_left' hY_le (le_of_lt' hM0)))
      have h2 := mul_le_mul_of_nonneg_right' h1 hLmax_nn; rw [one_mul'] at h2; exact le_trans' hL1_le h2
    have hXY_L1_le : X * Y * L1 ≤ L2max_b :=
      le_trans' (mul_le_mul_of_nonneg_right' (le_trans' (mul_le_mul_of_nonneg_right' hxM (le_of_lt' hY_pos)) (mul_le_mul_of_nonneg_left' hY_le (le_of_lt' hM0))) hL1_nn)
        (mul_le_mul_of_nonneg_left' hL1_le (le_of_lt' hXYmax))
    have hdrop_a : c_up * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤ Llyness x y - Llyness z2a z1 := by
      apply hend L1 hL1_nn hL1_le_b
      intro T1 T2 N1 D1 N2 D2r hT1 hT2
      have hev := eval4_ok4 hL1_nn hf (le_of_lt' hu) hv p_up_a hchk_up_a
      unfold p_up_a at hev
      simp only [eval4_add, eval4_sub, eval4_mul, eval4_dC1, eval4_dV0, eval4_dV1, eval4_dV2, eval4_dV3] at hev
      rw [hX_eq, hY_eq] at hev
      have h := le_of_sub_nonneg' hev
      rw [hT1, hT2]; exact h
    have hdrop_b : c_up * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤ Llyness x y - Llyness z2b z1 := by
      apply hend (X * Y * L1) (mul_nonneg' (le_of_lt' (mul_pos' hx hY_pos)) hL1_nn) hXY_L1_le
      intro T1 T2 N1 D1 N2 D2r hT1 hT2
      have hev := eval4_ok4 hL1_nn hf (le_of_lt' hu) hv p_up_b hchk_up_b
      unfold p_up_b at hev
      simp only [eval4_add, eval4_sub, eval4_mul, eval4_dC1, eval4_dV0, eval4_dV1, eval4_dV2, eval4_dV3] at hev
      rw [hX_eq, hY_eq] at hev
      have h := le_of_sub_nonneg' hev
      rw [hT1, hT2]; exact h
    -- Combine via quasiconvexity!
    dsimp only at hqconv
    cases F.le_total (Llyness z2a z1) (Llyness z2b z1) with
    | inl hle =>
      have hle_b : Llyness z2 z1 ≤ Llyness z2b z1 := le_trans' hqconv (max_le' hle (le_refl' _))
      exact le_trans' hdrop_b (add_le_add_left' (neg_le_neg' hle_b) (Llyness x y))
    | inr hle =>
      have hle_a : Llyness z2 z1 ≤ Llyness z2a z1 := le_trans' hqconv (max_le' (le_refl' _) hle)
      exact le_trans' hdrop_a (add_le_add_left' (neg_le_neg' hle_a) (Llyness x y))
  | inr hz1_le_x =>
    -- Case 2: z1 <= x => direct 2-step sum (Step 1 + Step 2) >= (μmin / Kdir) * ((x-1)^2 + (y-1)^2)!
    have hz1M : z1 ≤ M0 := le_trans' hz1_le_x hxM
    have hL2_le : L2 ≤ Lmax := by
      have h1 : e' * z1 + g' * x ≤ (e' + g') * M0 := by
        rw [right_distrib']; exact add_le_add' (mul_le_mul_of_nonneg_left' hz1M he') (mul_le_mul_of_nonneg_left' hxM hg')
      show a' + e' * z1 + g' * x ≤ a' + (e' + g') * M0
      rw [add_assoc' a']; exact add_le_add_left' h1 a'
    have hD1_le : y + f + L1 ≤ Dstep := add_le_add' (add_le_add_right' (le_trans' hy1 h1_leM0) f) hL1_le
    have hD2_le : x + f + L2 ≤ Dstep := add_le_add' (add_le_add_right' hxM f) hL2_le
    have hz2_pos : 0 < z2 := div_pos' (add_pos_of_pos_of_nonneg' (mul_pos' h1f hz1) hL2_nn) hD2
    have hz2M : z2 ≤ M0 := le_trans' hz2_le_z1 hz1M
    have hsplit : Llyness x y - Llyness z2 z1 = (Llyness x y - Llyness z1 x) + (Llyness z1 x - Llyness z2 z1) := by
      rw [sub_def', sub_def', sub_def', add_assoc', ← add_assoc' (-Llyness z1 x) (Llyness z1 x), add_left_neg', zero_add']
    -- Step 1 bound: L(x,y) - L(z1,x) >= (L1*(x-y)^2 + f*(1-y)^2) / Kdir
    have hstep1 : (L1 * ((x - y) * (x - y)) + f * ((1 - y) * (1 - y))) / Kdir ≤ Llyness x y - Llyness z1 x := by
      rw [Llyness_diff_eq hx hy hz1]
      have hz1_y : (x - y) / (y + f + L1) ≤ z1 - y := by
        have hid : z1 - y = ((x - y * y) + f * (x - y) + L1 * (1 - y)) / (y + f + L1) := by
          have hmul : (z1 - y) * (y + f + L1) = (x - y * y) + f * (x - y) + L1 * (1 - y) := by
            rw [sub_mul', div_mul_cancel' (ne_of_gt' hD1)]
            let pL := sSub (sAdd (sMul (sAdd pC1 pV2) pV0) pV3) (sMul pV1 (sAdd (sAdd pV1 pV2) pV3))
            let pR := sAdd (sAdd (sSub pV0 (sMul pV1 pV1)) (sMul pV2 (sSub pV0 pV1))) (sMul pV3 (sSub pC1 pV1))
            have hchk : sSub pL pR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := f) (x3 := L1) (x4 := 0) hchk
            simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
          have hdiv := congrArg (· / (y + f + L1)) hmul
          change _ * (y + f + L1) / (y + f + L1) = _ at hdiv
          rw [mul_div_cancel_right' (ne_of_gt' hD1)] at hdiv; exact hdiv
        rw [hid]; apply div_le_div_of_nonneg_right' _ hD1
        have hy2_le : y * y ≤ y := by have h := mul_le_mul_of_nonneg_left' hy1 (le_of_lt' hy); rw [mul_one'] at h; exact h
        have h1 : x - y ≤ x - y * y := add_le_add_left' (neg_le_neg' hy2_le) x
        have h2 := add_le_add_left' (add_nonneg' (mul_nonneg' hf (le_of_lt' (sub_pos_of_lt' (lt_of_le_of_lt' hy1 h1x)))) (mul_nonneg' hL1_nn (sub_nonneg_of_le' hy1))) (x - y * y)
        rw [add_zero', ← add_assoc'] at h2; exact le_trans' h1 h2
      have hxyz1 : (L1 * (x - y) + f * (1 - y)) / (y + f + L1) ≤ x - y * z1 := by
        have hid : x - y * z1 = (L1 * (x - y) + f * x * (1 - y)) / (y + f + L1) := by
          have hmul : (x - y * z1) * (y + f + L1) = L1 * (x - y) + f * x * (1 - y) := by
            rw [sub_mul', mul_assoc' y z1, div_mul_cancel' (ne_of_gt' hD1)]
            let pL := sSub (sMul pV0 (sAdd (sAdd pV1 pV2) pV3)) (sMul pV1 (sAdd (sMul (sAdd pC1 pV2) pV0) pV3))
            let pR := sAdd (sMul pV3 (sSub pV0 pV1)) (sMul (sMul pV2 pV0) (sSub pC1 pV1))
            have hchk : sSub pL pR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := f) (x3 := L1) (x4 := 0) hchk
            simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
          have hdiv := congrArg (· / (y + f + L1)) hmul
          change _ * (y + f + L1) / (y + f + L1) = _ at hdiv
          rw [mul_div_cancel_right' (ne_of_gt' hD1)] at hdiv; exact hdiv
        rw [hid]; apply div_le_div_of_nonneg_right' _ hD1
        have hfx : f ≤ f * x := by have h := mul_le_mul_of_nonneg_left' (le_of_lt' h1x) hf; rw [mul_one'] at h; exact h
        exact add_le_add_left' (mul_le_mul_of_nonneg_right' hfx (sub_nonneg_of_le' hy1)) (L1 * (x - y))
      have hxy_pos : 0 < x - y := sub_pos_of_lt' (lt_of_le_of_lt' hy1 h1x)
      have h1y_nn : 0 ≤ 1 - y := sub_nonneg_of_le' hy1
      have hprod : (L1 * ((x - y) * (x - y)) + f * ((1 - y) * (1 - y))) / ((y + f + L1) * (y + f + L1)) ≤
          (1 + x) * (z1 - y) * (x - y * z1) := by
        have h1 : (L1 * ((x - y) * (x - y)) + f * ((1 - y) * (1 - y))) ≤ (x - y) * (L1 * (x - y) + f * (1 - y)) := by
          rw [left_distrib', mul_comm' (x - y) (L1 * (x - y)), mul_assoc' L1 (x - y) (x - y)]
          apply add_le_add_left'
          have h1y_le : 1 - y ≤ x - y := add_le_add_right' (le_of_lt' h1x) (-y)
          have h2 := mul_le_mul_of_nonneg_right' h1y_le (mul_nonneg' hf h1y_nn)
          have hL2 : (1 - y) * (f * (1 - y)) = f * ((1 - y) * (1 - y)) := by rw [← mul_assoc', mul_comm' (1 - y) f, mul_assoc']
          rw [hL2] at h2; exact h2
        have h2 : (x - y) / (y + f + L1) * ((L1 * (x - y) + f * (1 - y)) / (y + f + L1)) ≤ (z1 - y) * (x - y * z1) :=
          le_trans' (mul_le_mul_of_nonneg_right' hz1_y (div_nonneg' (add_nonneg' (mul_nonneg' hL1_nn (le_of_lt' hxy_pos)) (mul_nonneg' hf h1y_nn)) hD1))
            (mul_le_mul_of_nonneg_left' hxyz1 (le_trans' (div_nonneg' (le_of_lt' hxy_pos) hD1) hz1_y))
        rw [div_mul_div' _ _ _ _ (ne_of_gt' hD1) (ne_of_gt' hD1)] at h2
        have h3 : 1 ≤ 1 + x := by have h := add_le_add_left' (le_of_lt' hx) (1 : R); rw [add_zero'] at h; exact h
        have h4 := mul_le_mul_of_nonneg_right' h3 (le_trans' (div_nonneg' (mul_nonneg' (le_of_lt' hxy_pos) (add_nonneg' (mul_nonneg' hL1_nn (le_of_lt' hxy_pos)) (mul_nonneg' hf h1y_nn))) (mul_pos' hD1 hD1)) h2)
        rw [one_mul', ← mul_assoc'] at h4
        exact le_trans' (div_le_div_of_nonneg_right' h1 (mul_pos' hD1 hD1)) (le_trans' h2 h4)
      have hxyz_le : x * y * z1 ≤ M0 * M0 * M0 :=
        le_trans' (mul_le_mul_of_nonneg_right' (le_trans' (mul_le_mul_of_nonneg_right' hxM (le_of_lt' hy)) (mul_le_mul_of_nonneg_left' (le_trans' hy1 h1_leM0) (le_of_lt' hM0))) (le_of_lt' hz1))
          (mul_le_mul_of_nonneg_left' hz1M (le_of_lt' (mul_pos' hM0 hM0)))
      have hD1sq_le : (y + f + L1) * (y + f + L1) ≤ Dstep * Dstep :=
        le_trans' (mul_le_mul_of_nonneg_right' hD1_le (le_of_lt' hD1)) (mul_le_mul_of_nonneg_left' hD1_le (le_of_lt' hDstep))
      have htot_den : (x * y * z1) * ((y + f + L1) * (y + f + L1)) ≤ Kdir := by
        show x * y * z1 * ((y + f + L1) * (y + f + L1)) ≤ M0 * M0 * M0 * Dstep * Dstep
        rw [mul_assoc' (M0 * M0 * M0) Dstep Dstep]
        exact le_trans' (mul_le_mul_of_nonneg_right' hxyz_le (le_of_lt' (mul_pos' hD1 hD1)))
          (mul_le_mul_of_nonneg_left' hD1sq_le (le_of_lt' (mul_pos' (mul_pos' hM0 hM0) hM0)))
      have hdiv1 := div_le_div_of_nonneg_right' hprod (mul_pos' (mul_pos' hx hy) hz1)
      have hL_rew : (L1 * ((x - y) * (x - y)) + f * ((1 - y) * (1 - y))) / ((y + f + L1) * (y + f + L1)) / (x * y * z1) =
          (L1 * ((x - y) * (x - y)) + f * ((1 - y) * (1 - y))) / ((x * y * z1) * ((y + f + L1) * (y + f + L1))) := by
        have hne1 : (y + f + L1) * (y + f + L1) ≠ 0 := ne_of_gt' (mul_pos' hD1 hD1)
        have hne2 : x * y * z1 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' hx hy) hz1)
        have hmul : (L1 * ((x - y) * (x - y)) + f * ((1 - y) * (1 - y))) / ((y + f + L1) * (y + f + L1)) / (x * y * z1) * ((x * y * z1) * ((y + f + L1) * (y + f + L1))) =
            L1 * ((x - y) * (x - y)) + f * ((1 - y) * (1 - y)) := by
          rw [← mul_assoc', div_mul_cancel' hne2, div_mul_cancel' hne1]
        have hdiv := congrArg (· / ((x * y * z1) * ((y + f + L1) * (y + f + L1)))) hmul
        change _ * _ / _ = _ at hdiv
        rw [mul_div_cancel_right' (ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hx hy) hz1) (mul_pos' hD1 hD1)))] at hdiv; exact hdiv
      rw [hL_rew] at hdiv1
      exact le_trans' (div_le_div_of_nonneg_left' (add_nonneg' (mul_nonneg' hL1_nn (sq_nonneg' _)) (mul_nonneg' hf (sq_nonneg' _)))
        (mul_pos' (mul_pos' (mul_pos' hx hy) hz1) (mul_pos' hD1 hD1)) htot_den) hdiv1
    -- Step 2 bound: L(z1,x) - L(z2,z1) >= f * (x - 1)^2 / Kdir
    have hstep2 : (f * ((x - 1) * (x - 1))) / Kdir ≤ Llyness z1 x - Llyness z2 z1 := by
      rw [Llyness_diff_eq hz1 hx hz2_pos]
      have hrew : (1 + z1) * (z2 - x) * (z1 - x * z2) = (1 + z1) * (x - z2) * (x * z2 - z1) := by
        have f1 : -(x - z2) = z2 - x := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        have f2 : -(x * z2 - z1) = z1 - x * z2 := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        rw [← f1, ← f2, mul_neg' (1 + z1), neg_mul', mul_neg', neg_neg']
      rw [hrew]
      have hx_z2 : (x - 1) / (x + f + L2) ≤ x - z2 := by
        have hid : x - z2 = ((x * x - z1) + f * (x - z1) + L2 * (x - 1)) / (x + f + L2) := by
          have hmul : (x - z2) * (x + f + L2) = (x * x - z1) + f * (x - z1) + L2 * (x - 1) := by
            rw [sub_mul', div_mul_cancel' (ne_of_gt' hD2)]
            let pL := sSub (sMul pV0 (sAdd (sAdd pV0 pV2) pV3)) (sAdd (sMul (sAdd pC1 pV2) pV1) pV3)
            let pR := sAdd (sAdd (sSub (sMul pV0 pV0) pV1) (sMul pV2 (sSub pV0 pV1))) (sMul pV3 (sSub pV0 pC1))
            have hchk : sSub pL pR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := z1) (x2 := f) (x3 := L2) (x4 := 0) hchk
            simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
          have hdiv := congrArg (· / (x + f + L2)) hmul
          change _ * (x + f + L2) / (x + f + L2) = _ at hdiv
          rw [mul_div_cancel_right' (ne_of_gt' hD2)] at hdiv; exact hdiv
        rw [hid]; apply div_le_div_of_nonneg_right' _ hD2
        have h1 : x - 1 ≤ x * x - z1 := by
          have ha : x - 1 ≤ x * x - x := by
            have hd : (x * x - x) - (x - 1) = (x - 1) * (x - 1) := by
              let pL := sSub (sSub (sMul pV0 pV0) pV0) (sSub pV0 pC1)
              let pR := sMul (sSub pV0 pC1) (sSub pV0 pC1)
              have hchk : sSub pL pR = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := 0) (x2 := 0) (x3 := 0) (x4 := 0) hchk
              simp only [pL, pR, eval_sSub, eval_sMul, eval_pC1, eval_pV0] at hev; exact hev
            exact le_of_sub_nonneg' (by rw [hd]; exact sq_nonneg' _)
          exact le_trans' ha (add_le_add_left' (neg_le_neg' hz1_le_x) (x * x))
        have h2 := add_le_add_left' (add_nonneg' (mul_nonneg' hf (sub_nonneg_of_le' hz1_le_x)) (mul_nonneg' hL2_nn (le_of_lt' (sub_pos_of_lt' h1x)))) (x * x - z1)
        rw [add_zero', ← add_assoc'] at h2; exact le_trans' h1 h2
      have hxz2_z1 : (f * (x - 1)) / (x + f + L2) ≤ x * z2 - z1 := by
        have hid : x * z2 - z1 = (L2 * (x - z1) + f * z1 * (x - 1)) / (x + f + L2) := by
          have hmul : (x * z2 - z1) * (x + f + L2) = L2 * (x - z1) + f * z1 * (x - 1) := by
            rw [sub_mul', mul_assoc' x z2, div_mul_cancel' (ne_of_gt' hD2)]
            let pL := sSub (sMul pV0 (sAdd (sMul (sAdd pC1 pV2) pV1) pV3)) (sMul pV1 (sAdd (sAdd pV0 pV2) pV3))
            let pR := sAdd (sMul pV3 (sSub pV0 pV1)) (sMul (sMul pV2 pV1) (sSub pV0 pC1))
            have hchk : sSub pL pR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := z1) (x2 := f) (x3 := L2) (x4 := 0) hchk
            simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
          have hdiv := congrArg (· / (x + f + L2)) hmul
          change _ * (x + f + L2) / (x + f + L2) = _ at hdiv
          rw [mul_div_cancel_right' (ne_of_gt' hD2)] at hdiv; exact hdiv
        rw [hid]; apply div_le_div_of_nonneg_right' _ hD2
        have hfz : f ≤ f * z1 := by have h := mul_le_mul_of_nonneg_left' (le_of_lt' hz1_gt1) hf; rw [mul_one'] at h; exact h
        have h1 := mul_le_mul_of_nonneg_right' hfz (le_of_lt' (sub_pos_of_lt' h1x))
        have h2 := add_le_add_right' (mul_nonneg' hL2_nn (sub_nonneg_of_le' hz1_le_x)) (f * z1 * (x - 1))
        rw [zero_add'] at h2; exact le_trans' h1 h2
      have hprod : (f * ((x - 1) * (x - 1))) / ((x + f + L2) * (x + f + L2)) ≤ (1 + z1) * (x - z2) * (x * z2 - z1) := by
        have h1 : (x - 1) / (x + f + L2) * (f * (x - 1) / (x + f + L2)) ≤ (x - z2) * (x * z2 - z1) :=
          le_trans' (mul_le_mul_of_nonneg_right' hx_z2 (div_nonneg' (mul_nonneg' hf (le_of_lt' (sub_pos_of_lt' h1x))) hD2))
            (mul_le_mul_of_nonneg_left' hxz2_z1 (le_trans' (div_nonneg' (le_of_lt' (sub_pos_of_lt' h1x)) hD2) hx_z2))
        rw [div_mul_div' _ _ _ _ (ne_of_gt' hD2) (ne_of_gt' hD2)] at h1
        have hnum_eq : (x - 1) * (f * (x - 1)) = f * ((x - 1) * (x - 1)) := by rw [← mul_assoc', mul_comm' (x - 1) f, mul_assoc']
        rw [hnum_eq] at h1
        have h3 : 1 ≤ 1 + z1 := by have h := add_le_add_left' (le_of_lt' hz1) (1 : R); rw [add_zero'] at h; exact h
        have h4 := mul_le_mul_of_nonneg_right' h3 (le_trans' (div_nonneg' (mul_nonneg' hf (sq_nonneg' _)) (mul_pos' hD2 hD2)) h1)
        rw [one_mul', ← mul_assoc'] at h4; exact le_trans' h1 h4
      have hz1xz2_le : z1 * x * z2 ≤ M0 * M0 * M0 :=
        le_trans' (mul_le_mul_of_nonneg_right' (le_trans' (mul_le_mul_of_nonneg_right' hz1M (le_of_lt' hx)) (mul_le_mul_of_nonneg_left' hxM (le_of_lt' hM0))) (le_of_lt' hz2_pos))
          (mul_le_mul_of_nonneg_left' hz2M (le_of_lt' (mul_pos' hM0 hM0)))
      have hD2sq_le : (x + f + L2) * (x + f + L2) ≤ Dstep * Dstep :=
        le_trans' (mul_le_mul_of_nonneg_right' hD2_le (le_of_lt' hD2)) (mul_le_mul_of_nonneg_left' hD2_le (le_of_lt' hDstep))
      have htot_den : (z1 * x * z2) * ((x + f + L2) * (x + f + L2)) ≤ Kdir := by
        show z1 * x * z2 * ((x + f + L2) * (x + f + L2)) ≤ M0 * M0 * M0 * Dstep * Dstep
        rw [mul_assoc' (M0 * M0 * M0) Dstep Dstep]
        exact le_trans' (mul_le_mul_of_nonneg_right' hz1xz2_le (le_of_lt' (mul_pos' hD2 hD2)))
          (mul_le_mul_of_nonneg_left' hD2sq_le (le_of_lt' (mul_pos' (mul_pos' hM0 hM0) hM0)))
      have hdiv1 := div_le_div_of_nonneg_right' hprod (mul_pos' (mul_pos' hz1 hx) hz2_pos)
      have hL_rew : (f * ((x - 1) * (x - 1))) / ((x + f + L2) * (x + f + L2)) / (z1 * x * z2) =
          (f * ((x - 1) * (x - 1))) / ((z1 * x * z2) * ((x + f + L2) * (x + f + L2))) := by
        have hne1 : (x + f + L2) * (x + f + L2) ≠ 0 := ne_of_gt' (mul_pos' hD2 hD2)
        have hne2 : z1 * x * z2 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' hz1 hx) hz2_pos)
        have hmul : (f * ((x - 1) * (x - 1))) / ((x + f + L2) * (x + f + L2)) / (z1 * x * z2) * ((z1 * x * z2) * ((x + f + L2) * (x + f + L2))) =
            f * ((x - 1) * (x - 1)) := by
          rw [← mul_assoc', div_mul_cancel' hne2, div_mul_cancel' hne1]
        have hdiv := congrArg (· / ((z1 * x * z2) * ((x + f + L2) * (x + f + L2)))) hmul
        change _ * _ / _ = _ at hdiv
        rw [mul_div_cancel_right' (ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hz1 hx) hz2_pos) (mul_pos' hD2 hD2)))] at hdiv; exact hdiv
      rw [hL_rew] at hdiv1
      exact le_trans' (div_le_div_of_nonneg_left' (mul_nonneg' hf (sq_nonneg' _))
        (mul_pos' (mul_pos' (mul_pos' hz1 hx) hz2_pos) (mul_pos' hD2 hD2)) htot_den) hdiv1
    -- Add Step 1 + Step 2!
    rw [hsplit]
    have hsum := add_le_add' hstep1 hstep2
    rw [← add_div'] at hsum
    have hxy_sq : (x - 1) * (x - 1) + (y - 1) * (y - 1) ≤ (x - y) * (x - y) := by
      have hid : (x - y) * (x - y) - ((x - 1) * (x - 1) + (y - 1) * (y - 1)) = (1 + 1) * ((x - 1) * (1 - y)) := by
        let pL := sSub (sMul (sSub pV0 pV1) (sSub pV0 pV1)) (sAdd (sMul (sSub pV0 pC1) (sSub pV0 pC1)) (sMul (sSub pV1 pC1) (sSub pV1 pC1)))
        let pR := sMul pC2 (sMul (sSub pV0 pC1) (sSub pC1 pV1))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := 0) (x3 := 0) (x4 := 0) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC2, eval_pV0, eval_pV1] at hev; exact hev
      exact le_of_sub_nonneg' (by rw [hid]; exact mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' zero_lt_one')) (mul_nonneg' (le_of_lt' (sub_pos_of_lt' h1x)) (sub_nonneg_of_le' hy1)))
    have h1y_sq : (y - 1) * (y - 1) = (1 - y) * (1 - y) := by
      have hf1 : -(1 - y) = y - 1 := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [← hf1, neg_mul', mul_neg', neg_neg']
    have hnum_ge : (L1 + f) * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
        L1 * ((x - y) * (x - y)) + f * ((1 - y) * (1 - y)) + f * ((x - 1) * (x - 1)) := by
      rw [right_distrib', left_distrib' f, add_assoc' (L1 * ((x - y) * (x - y))),
          add_comm' (f * ((1 - y) * (1 - y))) (f * ((x - 1) * (x - 1))), ← h1y_sq]
      exact add_le_add_right' (mul_le_mul_of_nonneg_left' hxy_sq hL1_nn) _
    have hfin : μmin / Kdir * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
        (L1 * ((x - y) * (x - y)) + f * ((1 - y) * (1 - y)) + f * ((x - 1) * (x - 1))) / Kdir := by
      rw [div_mul_eq_mul_div']
      exact div_le_div_of_nonneg_right'
        (le_trans' (mul_le_mul_of_nonneg_right' hL1f_ge (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))) hnum_ge) hKdir
    exact le_trans' (mul_le_mul_of_nonneg_right' (min_le_right' _ _) (add_nonneg' (sq_nonneg' _) (sq_nonneg' _)))
      (le_trans' hfin hsum)

/-- Uniform 2-step Lyapunov drop at a DN crossing (`m0 ≤ x < 1 ≤ y ≤ M0`) in Quadrant 2 Subcase II.2. -/
theorem Llyness_DN_two_step {a' e' g' f m0 M0 : R}
    (hchk_dn_a : ok4 p_dn_a = true) (hchk_dn_b : ok4 p_dn_b = true)
    (ha' : 0 ≤ a') (he' : 0 ≤ e') (hg' : 0 ≤ g') (hf : 0 ≤ f) (hdeg : 0 < a' + f + e' + g')
    (hm0 : 0 < m0) (hm0_le1 : m0 ≤ 1) (h1_leM0 : 1 ≤ M0) :
    ∃ c_dn : R, 0 < c_dn ∧
      ∀ x y : R, m0 ≤ x → x < 1 → 1 ≤ y → y ≤ M0 →
        let L1 := a' + e' * x + g' * y
        let z1 := ((1 + f) * x + L1) / (y + f + L1)
        let L2 := a' + e' * z1 + g' * x
        let z2 := ((1 + f) * z1 + L2) / (x + f + L2)
        z1 < 1 ∧ z1 ≤ z2 ∧
        c_dn * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤ Llyness x y - Llyness z2 z1 := by
  have hM0 : 0 < M0 := lt_of_lt_of_le' zero_lt_one' h1_leM0
  have h1f : 0 < 1 + f := add_pos_of_pos_of_nonneg' zero_lt_one' hf
  let μmin := (a' + f) + (e' + g') * m0
  have hμmin : 0 < μmin := by
    cases lt_or_ge' 0 (a' + f) with
    | inl h => exact add_pos_of_pos_of_nonneg' h (mul_nonneg' (add_nonneg' he' hg') (le_of_lt' hm0))
    | inr hle =>
      have h0 : a' + f = 0 := le_antisymm' hle (add_nonneg' ha' hf)
      have heg : 0 < e' + g' := by rw [h0, zero_add'] at hdeg; exact hdeg
      exact add_pos_of_nonneg_of_pos' (add_nonneg' ha' hf) (mul_pos' heg hm0)
  let Lmax := a' + (e' + g') * M0
  have hLmax_nn : 0 ≤ Lmax := add_nonneg' ha' (mul_nonneg' (add_nonneg' he' hg') (le_of_lt' hM0))
  let Xmax := 1 / m0
  have hXmax : 0 < Xmax := div_pos' zero_lt_one' hm0
  let N1max := (1 + f) + Lmax * Xmax
  let D1rmax := M0 + f + Lmax
  let N2max := (1 + f) * N1max + Lmax * (Xmax * D1rmax)
  let D2rmax := 1 + (f + Lmax) * Xmax
  let Kpoly := Xmax * M0 * N1max * D1rmax * N2max * D2rmax
  have hN1max : 0 < N1max := add_pos_of_pos_of_nonneg' h1f (mul_nonneg' hLmax_nn (le_of_lt' hXmax))
  have hD1rmax : 0 < D1rmax := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hM0 hf) hLmax_nn
  have hN2max : 0 < N2max := add_pos_of_pos_of_nonneg' (mul_pos' h1f hN1max) (mul_nonneg' hLmax_nn (le_of_lt' (mul_pos' hXmax hD1rmax)))
  have hD2rmax : 0 < D2rmax := add_pos_of_pos_of_nonneg' zero_lt_one' (mul_nonneg' (add_nonneg' hf hLmax_nn) (le_of_lt' hXmax))
  have hKpoly : 0 < Kpoly := mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hXmax hM0) hN1max) hD1rmax) hN2max) hD2rmax
  let Dstep := M0 + f + Lmax
  have hDstep : 0 < Dstep := hD1rmax
  let Kdir := M0 * M0 * M0 * Dstep * Dstep
  have hKdir : 0 < Kdir := mul_pos' (mul_pos' (mul_pos' (mul_pos' hM0 hM0) hM0) hDstep) hDstep
  let c_dn := minR (μmin / Kpoly) (m0 * m0 * μmin / Kdir)
  have hc_dn : 0 < c_dn := lt_min' (div_pos' hμmin hKpoly) (div_pos' (mul_pos' (mul_pos' hm0 hm0) hμmin) hKdir)
  refine ⟨c_dn, hc_dn, fun x y hmx hx1 h1y hyM => ?_⟩
  intro L1 z1 L2 z2
  have hx : 0 < x := lt_of_lt_of_le' hm0 hmx
  have hy : 0 < y := lt_of_lt_of_le' zero_lt_one' h1y
  have hL1_nn : 0 ≤ L1 := add_nonneg' (add_nonneg' ha' (mul_nonneg' he' (le_of_lt' hx))) (mul_nonneg' hg' (le_of_lt' hy))
  have hL1_le : L1 ≤ Lmax := by
    have h1 : e' * x + g' * y ≤ (e' + g') * M0 := by
      rw [right_distrib']
      exact add_le_add' (mul_le_mul_of_nonneg_left' (le_trans' (le_of_lt' hx1) h1_leM0) he') (mul_le_mul_of_nonneg_left' hyM hg')
    show a' + e' * x + g' * y ≤ a' + (e' + g') * M0
    rw [add_assoc' a']; exact add_le_add_left' h1 a'
  have hL1f_ge : μmin ≤ L1 + f := by
    have h1 : (e' + g') * m0 ≤ e' * x + g' * y := by
      rw [right_distrib']
      exact add_le_add' (mul_le_mul_of_nonneg_left' hmx he')
        (mul_le_mul_of_nonneg_left' (le_trans' hm0_le1 h1y) hg')
    have hL1f_eq : L1 + f = (a' + f) + (e' * x + g' * y) := by
      show a' + e' * x + g' * y + f = (a' + f) + (e' * x + g' * y)
      let pL := sAdd (sAdd (sAdd pV0 pV1) pV2) pV3
      let pR := sAdd (sAdd pV0 pV3) (sAdd pV1 pV2)
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a') (x1 := e' * x) (x2 := g' * y) (x3 := f) (x4 := 0) hchk
      simp only [pL, pR, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
    rw [hL1f_eq]; exact add_le_add_left' h1 (a' + f)
  have hD1 : 0 < y + f + L1 := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hy hf) hL1_nn
  -- Always z1 < 1 and z1 <= z2!
  have hz1_lt1 : z1 < 1 := by
    apply (div_lt_iff' hD1).mpr; rw [one_mul']
    have ha : (1 + f) * x < y + f := by
      have h1a : (1 + f) * x < 1 + f := by have h := mul_lt_mul_of_pos_left' hx1 h1f; rw [mul_one'] at h; exact h
      exact lt_of_lt_of_le' h1a (add_le_add_right' h1y f)
    exact add_lt_add_right' ha L1
  have hz1 : 0 < z1 := div_pos' (add_pos_of_pos_of_nonneg' (mul_pos' h1f hx) hL1_nn) hD1
  have hL2_nn : 0 ≤ L2 := add_nonneg' (add_nonneg' ha' (mul_nonneg' he' (le_of_lt' hz1))) (mul_nonneg' hg' (le_of_lt' hx))
  have hD2 : 0 < x + f + L2 := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hx hf) hL2_nn
  have hz1_le_z2 : z1 ≤ z2 := by
    apply (le_div_iff' hD2).mpr
    rw [left_distrib', left_distrib', right_distrib', one_mul']
    have ha : z1 * x ≤ z1 := by have h := mul_le_mul_of_nonneg_left' (le_of_lt' hx1) (le_of_lt' hz1); rw [mul_one'] at h; exact h
    have hb : z1 * L2 ≤ L2 := by have h := mul_le_mul_of_nonneg_right' (le_of_lt' hz1_lt1) hL2_nn; rw [one_mul'] at h; exact h
    rw [mul_comm' z1 f]
    exact add_le_add' (add_le_add_right' ha (f * z1)) hb
  refine ⟨hz1_lt1, hz1_le_z2, ?_⟩
  cases lt_or_ge' z1 x with
  | inl hz1_lt_x =>
    -- Case 1: z1 < x => 0 <= L2 <= L1, apply quasiconvexity + p_dn_a & p_dn_b!
    let X := 1 / x; let Y := y
    have hX_gt1 : 1 < X := by apply (lt_div_iff' hx).mpr; rw [one_mul']; exact hx1
    have hX_pos : 0 < X := lt_trans' zero_lt_one' hX_gt1
    have hX_le : X ≤ Xmax := div_le_div_of_nonneg_left' (le_of_lt' zero_lt_one') hm0 hmx
    have hx_eq : x = 1 / X := by
      have h := div_mul_cancel' (a := (1 : R)) (b := x) (ne_of_gt' hx)
      have h2 := congrArg (· / X) h; change (1 / x * x) / X = 1 / X at h2
      rw [mul_comm' (1 / x) x, mul_div_cancel_right' (ne_of_gt' hX_pos)] at h2; exact h2
    have hL2_le_L1 : L2 ≤ L1 :=
      add_le_add' (add_le_add_left' (mul_le_mul_of_nonneg_left' (le_of_lt' hz1_lt_x) he') a')
        (mul_le_mul_of_nonneg_left' (le_of_lt' (lt_of_lt_of_le' hx1 h1y)) hg')
    have hqconv := Llyness_quasiconvex_lambda hf hz1 hx (le_refl' 0) hL2_nn hL2_le_L1
    let z2a := ((1 + f) * z1 + 0) / (x + f + 0)
    let z2b := ((1 + f) * z1 + L1) / (x + f + L1)
    let u := X - 1; let v := Y - 1
    have hu : 0 < u := sub_pos_of_lt' hX_gt1
    have hv : 0 ≤ v := sub_nonneg_of_le' h1y
    have hX_eq : 1 + u = X := by show 1 + (X - 1) = X; rw [sub_def', add_comm' X (-1), ← add_assoc', add_right_neg', zero_add']
    have hY_eq : 1 + v = Y := by show 1 + (Y - 1) = Y; rw [sub_def', add_comm' Y (-1), ← add_assoc', add_right_neg', zero_add']
    have hu_ge : (x - 1) * (x - 1) ≤ u * u := by
      have h1 : 1 - x ≤ u := by
        have hu1 : u = (1 - x) / x := by show 1 / x - 1 = (1 - x) / x; rw [sub_div', div_self' (ne_of_gt' hx)]
        rw [hu1]; apply (le_div_iff' hx).mpr
        have h := mul_le_mul_of_nonneg_left' (le_of_lt' hx1) (le_of_lt' (sub_pos_of_lt' hx1)); rw [mul_one'] at h; exact h
      have hsq : (x - 1) * (x - 1) = (1 - x) * (1 - x) := by
        have hf1 : -(1 - x) = x - 1 := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        rw [← hf1, neg_mul', mul_neg', neg_neg']
      rw [hsq]
      exact le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' (sub_pos_of_lt' hx1))) (mul_le_mul_of_nonneg_left' h1 (le_of_lt' hu))
    have hend : ∀ lam2 : R, 0 ≤ lam2 → lam2 ≤ Lmax →
        (∀ T1 T2 : R,
          let N1 := (1 + f) + L1 * X
          let D1r := Y + f + L1
          let N2 := (1 + f) * N1 + lam2 * (X * D1r)
          let D2r := 1 + (f + lam2) * X
          T1 = (X + 1) * ((N1 - X * Y * D1r) * ((D1r - Y * N1) * (N2 * D2r))) →
          T2 = Y * ((X * D1r + N1) * ((X * N2 - D2r * D1r) * (N1 * D2r - N2))) →
          (L1 + f) * (u * u + v * v) ≤ T1 + T2) →
        c_dn * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
          Llyness x y - Llyness (((1 + f) * z1 + lam2) / (x + f + lam2)) z1 := by
      intro lam2 hlam2 hlam2_le hpoly_ge
      have hid := Llyness_DN_endpoint_eq hL1_nn hf hlam2 hX_pos hy
      dsimp only at hid
      rw [← hx_eq] at hid
      rw [hid]
      let N1 := (1 + f) + L1 * X
      let D1r := Y + f + L1
      let N2 := (1 + f) * N1 + lam2 * (X * D1r)
      let D2r := 1 + (f + lam2) * X
      have hN1_pos : 0 < N1 := add_pos_of_pos_of_nonneg' h1f (mul_nonneg' hL1_nn (le_of_lt' hX_pos))
      have hD1r_pos : 0 < D1r := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hy hf) hL1_nn
      have hN2_pos : 0 < N2 := add_pos_of_pos_of_nonneg' (mul_pos' h1f hN1_pos) (mul_nonneg' hlam2 (le_of_lt' (mul_pos' hX_pos hD1r_pos)))
      have hD2r_pos : 0 < D2r := add_pos_of_pos_of_nonneg' zero_lt_one' (mul_nonneg' (add_nonneg' hf hlam2) (le_of_lt' hX_pos))
      have hDen_pos : 0 < X * Y * N1 * D1r * N2 * D2r :=
        mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hX_pos hy) hN1_pos) hD1r_pos) hN2_pos) hD2r_pos
      have hN1_le : N1 ≤ N1max :=
        add_le_add_left' (le_trans' (mul_le_mul_of_nonneg_right' hL1_le (le_of_lt' hX_pos)) (mul_le_mul_of_nonneg_left' hX_le hLmax_nn)) (1 + f)
      have hD1r_le : D1r ≤ D1rmax := add_le_add' (add_le_add_right' hyM f) hL1_le
      have hN2_le : N2 ≤ N2max :=
        add_le_add' (mul_le_mul_of_nonneg_left' hN1_le (le_of_lt' h1f))
          (le_trans' (mul_le_mul_of_nonneg_right' hlam2_le (le_of_lt' (mul_pos' hX_pos hD1r_pos)))
            (mul_le_mul_of_nonneg_left' (le_trans' (mul_le_mul_of_nonneg_right' hX_le (le_of_lt' hD1r_pos)) (mul_le_mul_of_nonneg_left' hD1r_le (le_of_lt' hXmax))) hLmax_nn))
      have hD2r_le : D2r ≤ D2rmax :=
        add_le_add_left' (le_trans' (mul_le_mul_of_nonneg_right' (add_le_add_left' hlam2_le f) (le_of_lt' hX_pos))
          (mul_le_mul_of_nonneg_left' hX_le (add_nonneg' hf hLmax_nn))) 1
      have hDen_le : X * Y * N1 * D1r * N2 * D2r ≤ Kpoly := by
        have h0 := le_trans' (mul_le_mul_of_nonneg_right' hX_le (le_of_lt' hy)) (mul_le_mul_of_nonneg_left' hyM (le_of_lt' hXmax))
        have h1 := le_trans' (mul_le_mul_of_nonneg_right' h0 (le_of_lt' hN1_pos)) (mul_le_mul_of_nonneg_left' hN1_le (le_of_lt' (mul_pos' hXmax hM0)))
        have h2 := le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hD1r_pos)) (mul_le_mul_of_nonneg_left' hD1r_le (le_of_lt' (mul_pos' (mul_pos' hXmax hM0) hN1max)))
        have h3 := le_trans' (mul_le_mul_of_nonneg_right' h2 (le_of_lt' hN2_pos)) (mul_le_mul_of_nonneg_left' hN2_le (le_of_lt' (mul_pos' (mul_pos' (mul_pos' hXmax hM0) hN1max) hD1rmax)))
        exact le_trans' (mul_le_mul_of_nonneg_right' h3 (le_of_lt' hD2r_pos)) (mul_le_mul_of_nonneg_left' hD2r_le (le_of_lt' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hXmax hM0) hN1max) hD1rmax) hN2max)))
      have hT_ge := hpoly_ge _ _ rfl rfl
      have hnum_ge : μmin * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤ (L1 + f) * (u * u + v * v) :=
        le_trans' (mul_le_mul_of_nonneg_right' hL1f_ge (add_nonneg' (sq_nonneg' _) (sq_nonneg' _)))
          (mul_le_mul_of_nonneg_left' (add_le_add_right' hu_ge (v * v)) (le_of_lt' (lt_of_lt_of_le' hμmin hL1f_ge)))
      have hdiv_le : μmin / Kpoly * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
          ((X + 1) * ((N1 - X * Y * D1r) * ((D1r - Y * N1) * (N2 * D2r))) +
           Y * ((X * D1r + N1) * ((X * N2 - D2r * D1r) * (N1 * D2r - N2)))) / (X * Y * N1 * D1r * N2 * D2r) := by
        rw [div_mul_eq_mul_div']
        exact le_trans' (div_le_div_of_nonneg_right' (le_trans' hnum_ge hT_ge) hKpoly)
          (div_le_div_of_nonneg_left' (le_trans' (mul_nonneg' (le_of_lt' hμmin) (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))) (le_trans' hnum_ge hT_ge)) hDen_pos hDen_le)
      exact le_trans' (mul_le_mul_of_nonneg_right' (min_le_left' _ _) (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))) hdiv_le
    have hdrop_a : c_dn * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤ Llyness x y - Llyness z2a z1 := by
      apply hend 0 (le_refl' 0) hLmax_nn
      intro T1 T2 N1 D1r N2 D2r hT1 hT2
      have hev := eval4_ok4 hL1_nn hf (le_of_lt' hu) hv p_dn_a hchk_dn_a
      unfold p_dn_a at hev
      simp only [eval4_add, eval4_sub, eval4_mul, eval4_dC1, eval4_dV0, eval4_dV1, eval4_dV2, eval4_dV3] at hev
      rw [hX_eq, hY_eq] at hev
      have h := le_of_sub_nonneg' hev
      rw [hT1, hT2]; dsimp only [N2, D2r]; rw [zero_mul', add_zero', add_zero']; exact h
    have hdrop_b : c_dn * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤ Llyness x y - Llyness z2b z1 := by
      apply hend L1 hL1_nn hL1_le
      intro T1 T2 N1 D1r N2 D2r hT1 hT2
      have hev := eval4_ok4 hL1_nn hf (le_of_lt' hu) hv p_dn_b hchk_dn_b
      unfold p_dn_b at hev
      simp only [eval4_add, eval4_sub, eval4_mul, eval4_dC1, eval4_dV0, eval4_dV1, eval4_dV2, eval4_dV3] at hev
      rw [hX_eq, hY_eq] at hev
      have h := le_of_sub_nonneg' hev
      rw [hT1, hT2]; exact h
    dsimp only at hqconv
    cases F.le_total (Llyness z2a z1) (Llyness z2b z1) with
    | inl hle =>
      have hle_b : Llyness z2 z1 ≤ Llyness z2b z1 := le_trans' hqconv (max_le' hle (le_refl' _))
      exact le_trans' hdrop_b (add_le_add_left' (neg_le_neg' hle_b) (Llyness x y))
    | inr hle =>
      have hle_a : Llyness z2 z1 ≤ Llyness z2a z1 := le_trans' hqconv (max_le' (le_refl' _) hle)
      exact le_trans' hdrop_a (add_le_add_left' (neg_le_neg' hle_a) (Llyness x y))
  | inr hx_le_z1 =>
    -- Case 2: x <= z1 < 1 => direct 2-step sum (Step 1 + Step 2) >= (m0*m0*μmin / Kdir) * ((x-1)^2 + (y-1)^2)!
    have hmz1 : m0 ≤ z1 := le_trans' hmx hx_le_z1
    have hz1M : z1 ≤ M0 := le_trans' (le_of_lt' hz1_lt1) h1_leM0
    have hxM : x ≤ M0 := le_trans' (le_of_lt' hx1) h1_leM0
    have hL2_le : L2 ≤ Lmax := by
      have h1 : e' * z1 + g' * x ≤ (e' + g') * M0 := by
        rw [right_distrib']; exact add_le_add' (mul_le_mul_of_nonneg_left' hz1M he') (mul_le_mul_of_nonneg_left' hxM hg')
      show a' + e' * z1 + g' * x ≤ a' + (e' + g') * M0
      rw [add_assoc' a']; exact add_le_add_left' h1 a'
    have hD1_le : y + f + L1 ≤ Dstep := add_le_add' (add_le_add_right' hyM f) hL1_le
    have hD2_le : x + f + L2 ≤ Dstep := add_le_add' (add_le_add_right' hxM f) hL2_le
    have hz2_pos : 0 < z2 := div_pos' (add_pos_of_pos_of_nonneg' (mul_pos' h1f hz1) hL2_nn) hD2
    have hz1xz2_le : z1 * x * z2 ≤ M0 * M0 * M0 := by
      have hxz2_le1 : x * z2 ≤ 1 := by
        dsimp only [z2]
        rw [mul_comm' x, div_mul_eq_mul_div']
        apply (div_le_iff' hD2).mpr; rw [one_mul']
        rw [right_distrib' ((1 + f) * z1) L2 x]
        have h1 : (1 + f) * z1 * x ≤ x + f * x := by
          have ha : (1 + f) * z1 ≤ 1 + f := by have h := mul_le_mul_of_nonneg_left' (le_of_lt' hz1_lt1) (le_of_lt' h1f); rw [mul_one'] at h; exact h
          have hb := mul_le_mul_of_nonneg_right' ha (le_of_lt' hx)
          rw [right_distrib' (1 : R) f x, one_mul'] at hb; exact hb
        have h2 : f * x ≤ f := by have h := mul_le_mul_of_nonneg_left' (le_of_lt' hx1) hf; rw [mul_one'] at h; exact h
        have h3 : L2 * x ≤ L2 := by have h := mul_le_mul_of_nonneg_left' (le_of_lt' hx1) hL2_nn; rw [mul_one'] at h; exact h
        exact add_le_add' (le_trans' h1 (add_le_add_left' h2 x)) h3
      have h1 : z1 * x * z2 ≤ 1 := by
        rw [mul_assoc' z1 x z2]
        have ha := mul_le_mul_of_nonneg_left' hxz2_le1 (le_of_lt' hz1); rw [mul_one'] at ha
        exact le_trans' ha (le_of_lt' hz1_lt1)
      have h1_M3 : 1 ≤ M0 * M0 * M0 := by
        have h2 := mul_le_mul_of_nonneg_left' h1_leM0 (le_of_lt' hM0); rw [mul_one'] at h2
        have h3 := mul_le_mul_of_nonneg_left' h1_leM0 (le_of_lt' (mul_pos' hM0 hM0)); rw [mul_one'] at h3
        exact le_trans' h1_leM0 (le_trans' h2 h3)
      exact le_trans' h1 h1_M3
    have hsplit : Llyness x y - Llyness z2 z1 = (Llyness x y - Llyness z1 x) + (Llyness z1 x - Llyness z2 z1) := by
      rw [sub_def', sub_def', sub_def', add_assoc', ← add_assoc' (-Llyness z1 x) (Llyness z1 x), add_left_neg', zero_add']
    -- Step 1 bound: L(x,y) - L(z1,x) >= (m0 * (L1*(y-x)^2 + f*(y-1)^2)) / Kdir
    have hstep1 : (m0 * m0 * (L1 * ((y - x) * (y - x)) + f * ((y - 1) * (y - 1)))) / Kdir ≤ Llyness x y - Llyness z1 x := by
      rw [Llyness_diff_eq hx hy hz1]
      have hrew : (1 + x) * (z1 - y) * (x - y * z1) = (1 + x) * (y - z1) * (y * z1 - x) := by
        have f1 : -(y - z1) = z1 - y := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        have f2 : -(y * z1 - x) = x - y * z1 := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        rw [← f1, ← f2, mul_neg' (1 + x), neg_mul', mul_neg', neg_neg']
      rw [hrew]
      have hy_z1 : (y - x) / (y + f + L1) ≤ y - z1 := by
        have hid : y - z1 = ((y * y - x) + f * (y - x) + L1 * (y - 1)) / (y + f + L1) := by
          have hmul : (y - z1) * (y + f + L1) = (y * y - x) + f * (y - x) + L1 * (y - 1) := by
            rw [sub_mul', div_mul_cancel' (ne_of_gt' hD1)]
            let pL := sSub (sMul pV1 (sAdd (sAdd pV1 pV2) pV3)) (sAdd (sMul (sAdd pC1 pV2) pV0) pV3)
            let pR := sAdd (sAdd (sSub (sMul pV1 pV1) pV0) (sMul pV2 (sSub pV1 pV0))) (sMul pV3 (sSub pV1 pC1))
            have hchk : sSub pL pR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := f) (x3 := L1) (x4 := 0) hchk
            simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
          have hdiv := congrArg (· / (y + f + L1)) hmul
          change _ * (y + f + L1) / (y + f + L1) = _ at hdiv
          rw [mul_div_cancel_right' (ne_of_gt' hD1)] at hdiv; exact hdiv
        rw [hid]; apply div_le_div_of_nonneg_right' _ hD1
        have hy_le_y2 : y ≤ y * y := by have h := mul_le_mul_of_nonneg_left' h1y (le_of_lt' hy); rw [mul_one'] at h; exact h
        have h1 : y - x ≤ y * y - x := add_le_add_right' hy_le_y2 (-x)
        have h2 := add_le_add_left' (add_nonneg' (mul_nonneg' hf (le_of_lt' (sub_pos_of_lt' (lt_of_lt_of_le' hx1 h1y)))) (mul_nonneg' hL1_nn (sub_nonneg_of_le' h1y))) (y * y - x)
        rw [add_zero', ← add_assoc'] at h2; exact le_trans' h1 h2
      have hyz1_x : (m0 * (L1 * (y - x) + f * (y - 1))) / (y + f + L1) ≤ y * z1 - x := by
        have hid : y * z1 - x = (L1 * (y - x) + f * x * (y - 1)) / (y + f + L1) := by
          have hmul : (y * z1 - x) * (y + f + L1) = L1 * (y - x) + f * x * (y - 1) := by
            rw [sub_mul', mul_assoc' y z1, div_mul_cancel' (ne_of_gt' hD1)]
            let pL := sSub (sMul pV1 (sAdd (sMul (sAdd pC1 pV2) pV0) pV3)) (sMul pV0 (sAdd (sAdd pV1 pV2) pV3))
            let pR := sAdd (sMul pV3 (sSub pV1 pV0)) (sMul (sMul pV2 pV0) (sSub pV1 pC1))
            have hchk : sSub pL pR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := f) (x3 := L1) (x4 := 0) hchk
            simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
          have hdiv := congrArg (· / (y + f + L1)) hmul
          change _ * (y + f + L1) / (y + f + L1) = _ at hdiv
          rw [mul_div_cancel_right' (ne_of_gt' hD1)] at hdiv; exact hdiv
        rw [hid]; apply div_le_div_of_nonneg_right' _ hD1
        rw [left_distrib' m0]
        have ha : m0 * (L1 * (y - x)) ≤ L1 * (y - x) := by
          have h := mul_le_mul_of_nonneg_right' hm0_le1 (mul_nonneg' hL1_nn (le_of_lt' (sub_pos_of_lt' (lt_of_lt_of_le' hx1 h1y))))
          rw [one_mul'] at h; exact h
        have hb : m0 * (f * (y - 1)) ≤ f * x * (y - 1) := by
          rw [← mul_assoc', mul_comm' m0 f]
          exact mul_le_mul_of_nonneg_right' (mul_le_mul_of_nonneg_left' hmx hf) (sub_nonneg_of_le' h1y)
        exact add_le_add' ha hb
      have hyx_pos : 0 < y - x := sub_pos_of_lt' (lt_of_lt_of_le' hx1 h1y)
      have hy1_nn : 0 ≤ y - 1 := sub_nonneg_of_le' h1y
      have hprod : (m0 * m0 * (L1 * ((y - x) * (y - x)) + f * ((y - 1) * (y - 1)))) / ((y + f + L1) * (y + f + L1)) ≤
          (1 + x) * (y - z1) * (y * z1 - x) := by
        have h1 : m0 * m0 * (L1 * ((y - x) * (y - x)) + f * ((y - 1) * (y - 1))) ≤
            (y - x) * (m0 * (L1 * (y - x) + f * (y - 1))) := by
          have hm0sq : m0 * m0 ≤ m0 := by have h := mul_le_mul_of_nonneg_left' hm0_le1 (le_of_lt' hm0); rw [mul_one'] at h; exact h
          have ha : m0 * m0 * (L1 * ((y - x) * (y - x)) + f * ((y - 1) * (y - 1))) ≤
              m0 * (L1 * ((y - x) * (y - x)) + f * ((y - 1) * (y - 1))) :=
            mul_le_mul_of_nonneg_right' hm0sq (add_nonneg' (mul_nonneg' hL1_nn (sq_nonneg' _)) (mul_nonneg' hf (sq_nonneg' _)))
          have hb : L1 * ((y - x) * (y - x)) + f * ((y - 1) * (y - 1)) ≤ (y - x) * (L1 * (y - x) + f * (y - 1)) := by
            rw [left_distrib', mul_comm' (y - x) (L1 * (y - x)), mul_assoc' L1 (y - x) (y - x)]
            apply add_le_add_left'
            have hy1_le : y - 1 ≤ y - x := add_le_add_left' (neg_le_neg' (le_of_lt' hx1)) y
            have h2 := mul_le_mul_of_nonneg_right' hy1_le (mul_nonneg' hf hy1_nn)
            have hL2 : (y - 1) * (f * (y - 1)) = f * ((y - 1) * (y - 1)) := by rw [← mul_assoc', mul_comm' (y - 1) f, mul_assoc']
            rw [hL2] at h2; exact h2
          have hc := mul_le_mul_of_nonneg_left' hb (le_of_lt' hm0)
          rw [← mul_assoc' m0 (y - x), mul_comm' m0 (y - x), mul_assoc' (y - x) m0] at hc
          exact le_trans' ha hc
        have h2 : (y - x) / (y + f + L1) * (m0 * (L1 * (y - x) + f * (y - 1)) / (y + f + L1)) ≤ (y - z1) * (y * z1 - x) :=
          le_trans' (mul_le_mul_of_nonneg_right' hy_z1 (div_nonneg' (mul_nonneg' (le_of_lt' hm0) (add_nonneg' (mul_nonneg' hL1_nn (le_of_lt' hyx_pos)) (mul_nonneg' hf hy1_nn))) hD1))
            (mul_le_mul_of_nonneg_left' hyz1_x (le_trans' (div_nonneg' (le_of_lt' hyx_pos) hD1) hy_z1))
        rw [div_mul_div' _ _ _ _ (ne_of_gt' hD1) (ne_of_gt' hD1)] at h2
        have h3 : 1 ≤ 1 + x := by have h := add_le_add_left' (le_of_lt' hx) (1 : R); rw [add_zero'] at h; exact h
        have h4 := mul_le_mul_of_nonneg_right' h3 (le_trans' (div_nonneg' (mul_nonneg' (le_of_lt' hyx_pos) (mul_nonneg' (le_of_lt' hm0) (add_nonneg' (mul_nonneg' hL1_nn (le_of_lt' hyx_pos)) (mul_nonneg' hf hy1_nn)))) (mul_pos' hD1 hD1)) h2)
        rw [one_mul', ← mul_assoc'] at h4
        exact le_trans' (div_le_div_of_nonneg_right' h1 (mul_pos' hD1 hD1)) (le_trans' h2 h4)
      have hxyz_le : x * y * z1 ≤ M0 * M0 * M0 :=
        le_trans' (mul_le_mul_of_nonneg_right' (le_trans' (mul_le_mul_of_nonneg_right' hxM (le_of_lt' hy)) (mul_le_mul_of_nonneg_left' hyM (le_of_lt' hM0))) (le_of_lt' hz1))
          (mul_le_mul_of_nonneg_left' hz1M (le_of_lt' (mul_pos' hM0 hM0)))
      have hD1sq_le : (y + f + L1) * (y + f + L1) ≤ Dstep * Dstep :=
        le_trans' (mul_le_mul_of_nonneg_right' hD1_le (le_of_lt' hD1)) (mul_le_mul_of_nonneg_left' hD1_le (le_of_lt' hDstep))
      have htot_den : (x * y * z1) * ((y + f + L1) * (y + f + L1)) ≤ Kdir := by
        show x * y * z1 * ((y + f + L1) * (y + f + L1)) ≤ M0 * M0 * M0 * Dstep * Dstep
        rw [mul_assoc' (M0 * M0 * M0) Dstep Dstep]
        exact le_trans' (mul_le_mul_of_nonneg_right' hxyz_le (le_of_lt' (mul_pos' hD1 hD1)))
          (mul_le_mul_of_nonneg_left' hD1sq_le (le_of_lt' (mul_pos' (mul_pos' hM0 hM0) hM0)))
      have hdiv1 := div_le_div_of_nonneg_right' hprod (mul_pos' (mul_pos' hx hy) hz1)
      have hL_rew : (m0 * m0 * (L1 * ((y - x) * (y - x)) + f * ((y - 1) * (y - 1)))) / ((y + f + L1) * (y + f + L1)) / (x * y * z1) =
          (m0 * m0 * (L1 * ((y - x) * (y - x)) + f * ((y - 1) * (y - 1)))) / ((x * y * z1) * ((y + f + L1) * (y + f + L1))) := by
        have hne1 : (y + f + L1) * (y + f + L1) ≠ 0 := ne_of_gt' (mul_pos' hD1 hD1)
        have hne2 : x * y * z1 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' hx hy) hz1)
        have hmul : (m0 * m0 * (L1 * ((y - x) * (y - x)) + f * ((y - 1) * (y - 1)))) / ((y + f + L1) * (y + f + L1)) / (x * y * z1) * ((x * y * z1) * ((y + f + L1) * (y + f + L1))) =
            m0 * m0 * (L1 * ((y - x) * (y - x)) + f * ((y - 1) * (y - 1))) := by
          rw [← mul_assoc', div_mul_cancel' hne2, div_mul_cancel' hne1]
        have hdiv := congrArg (· / ((x * y * z1) * ((y + f + L1) * (y + f + L1)))) hmul
        change _ * _ / _ = _ at hdiv
        rw [mul_div_cancel_right' (ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hx hy) hz1) (mul_pos' hD1 hD1)))] at hdiv; exact hdiv
      rw [hL_rew] at hdiv1
      exact le_trans' (div_le_div_of_nonneg_left' (mul_nonneg' (mul_nonneg' (le_of_lt' hm0) (le_of_lt' hm0)) (add_nonneg' (mul_nonneg' hL1_nn (sq_nonneg' _)) (mul_nonneg' hf (sq_nonneg' _))))
        (mul_pos' (mul_pos' (mul_pos' hx hy) hz1) (mul_pos' hD1 hD1)) htot_den) hdiv1
    -- Step 2 bound: L(z1,x) - L(z2,z1) >= m0 * m0 * f * (1 - x)^2 / Kdir
    have hstep2 : (m0 * m0 * (f * ((1 - x) * (1 - x)))) / Kdir ≤ Llyness z1 x - Llyness z2 z1 := by
      rw [Llyness_diff_eq hz1 hx hz2_pos]
      have hz2_x : (m0 * (1 - x)) / (x + f + L2) ≤ z2 - x := by
        have hid : z2 - x = ((z1 - x * x) + f * (z1 - x) + L2 * (1 - x)) / (x + f + L2) := by
          have hmul : (z2 - x) * (x + f + L2) = (z1 - x * x) + f * (z1 - x) + L2 * (1 - x) := by
            rw [sub_mul', div_mul_cancel' (ne_of_gt' hD2)]
            let pL := sSub (sAdd (sMul (sAdd pC1 pV2) pV1) pV3) (sMul pV0 (sAdd (sAdd pV0 pV2) pV3))
            let pR := sAdd (sAdd (sSub pV1 (sMul pV0 pV0)) (sMul pV2 (sSub pV1 pV0))) (sMul pV3 (sSub pC1 pV0))
            have hchk : sSub pL pR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := z1) (x2 := f) (x3 := L2) (x4 := 0) hchk
            simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
          have hdiv := congrArg (· / (x + f + L2)) hmul
          change _ * (x + f + L2) / (x + f + L2) = _ at hdiv
          rw [mul_div_cancel_right' (ne_of_gt' hD2)] at hdiv; exact hdiv
        rw [hid]; apply div_le_div_of_nonneg_right' _ hD2
        have h1 : m0 * (1 - x) ≤ z1 - x * x := by
          have ha : x * (1 - x) = x - x * x := by rw [mul_sub', mul_one']
          have hb : m0 * (1 - x) ≤ x - x * x := by rw [← ha]; exact mul_le_mul_of_nonneg_right' hmx (le_of_lt' (sub_pos_of_lt' hx1))
          exact le_trans' hb (add_le_add_right' hx_le_z1 (-(x * x)))
        have h2 := add_le_add_left' (add_nonneg' (mul_nonneg' hf (sub_nonneg_of_le' hx_le_z1)) (mul_nonneg' hL2_nn (le_of_lt' (sub_pos_of_lt' hx1)))) (z1 - x * x)
        rw [add_zero', ← add_assoc'] at h2; exact le_trans' h1 h2
      have hz1_xz2 : (m0 * f * (1 - x)) / (x + f + L2) ≤ z1 - x * z2 := by
        have hid : z1 - x * z2 = (L2 * (z1 - x) + f * z1 * (1 - x)) / (x + f + L2) := by
          have hmul : (z1 - x * z2) * (x + f + L2) = L2 * (z1 - x) + f * z1 * (1 - x) := by
            rw [sub_mul', mul_assoc' x z2, div_mul_cancel' (ne_of_gt' hD2)]
            let pL := sSub (sMul pV1 (sAdd (sAdd pV0 pV2) pV3)) (sMul pV0 (sAdd (sMul (sAdd pC1 pV2) pV1) pV3))
            let pR := sAdd (sMul pV3 (sSub pV1 pV0)) (sMul (sMul pV2 pV1) (sSub pC1 pV0))
            have hchk : sSub pL pR = [] := rfl
            have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := z1) (x2 := f) (x3 := L2) (x4 := 0) hchk
            simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
          have hdiv := congrArg (· / (x + f + L2)) hmul
          change _ * (x + f + L2) / (x + f + L2) = _ at hdiv
          rw [mul_div_cancel_right' (ne_of_gt' hD2)] at hdiv; exact hdiv
        rw [hid]; apply div_le_div_of_nonneg_right' _ hD2
        have hfz : m0 * f ≤ f * z1 := by rw [mul_comm' m0 f]; exact mul_le_mul_of_nonneg_left' hmz1 hf
        have h1 := mul_le_mul_of_nonneg_right' hfz (le_of_lt' (sub_pos_of_lt' hx1))
        have h2 := add_le_add_right' (mul_nonneg' hL2_nn (sub_nonneg_of_le' hx_le_z1)) (f * z1 * (1 - x))
        rw [zero_add'] at h2; exact le_trans' h1 h2
      have hprod : (m0 * m0 * (f * ((1 - x) * (1 - x)))) / ((x + f + L2) * (x + f + L2)) ≤ (1 + z1) * (z2 - x) * (z1 - x * z2) := by
        have h1 : (m0 * (1 - x)) / (x + f + L2) * (m0 * f * (1 - x) / (x + f + L2)) ≤ (z2 - x) * (z1 - x * z2) :=
          le_trans' (mul_le_mul_of_nonneg_right' hz2_x (div_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' hm0) hf) (le_of_lt' (sub_pos_of_lt' hx1))) hD2))
            (mul_le_mul_of_nonneg_left' hz1_xz2 (le_trans' (div_nonneg' (mul_nonneg' (le_of_lt' hm0) (le_of_lt' (sub_pos_of_lt' hx1))) hD2) hz2_x))
        rw [div_mul_div' _ _ _ _ (ne_of_gt' hD2) (ne_of_gt' hD2)] at h1
        have hnum_eq : (m0 * (1 - x)) * (m0 * f * (1 - x)) = m0 * m0 * (f * ((1 - x) * (1 - x))) := by
          let pL := sMul (sMul pV0 pV2) (sMul (sMul pV0 pV1) pV2)
          let pR := sMul (sMul pV0 pV0) (sMul pV1 (sMul pV2 pV2))
          have hchk : sSub pL pR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := m0) (x1 := f) (x2 := 1 - x) (x3 := 0) (x4 := 0) hchk
          simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
        rw [hnum_eq] at h1
        have h3 : 1 ≤ 1 + z1 := by have h := add_le_add_left' (le_of_lt' hz1) (1 : R); rw [add_zero'] at h; exact h
        have h4 := mul_le_mul_of_nonneg_right' h3 (le_trans' (div_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' hm0) (le_of_lt' hm0)) (mul_nonneg' hf (sq_nonneg' _))) (mul_pos' hD2 hD2)) h1)
        rw [one_mul', ← mul_assoc'] at h4; exact le_trans' h1 h4
      have hD2sq_le : (x + f + L2) * (x + f + L2) ≤ Dstep * Dstep :=
        le_trans' (mul_le_mul_of_nonneg_right' hD2_le (le_of_lt' hD2)) (mul_le_mul_of_nonneg_left' hD2_le (le_of_lt' hDstep))
      have htot_den : (z1 * x * z2) * ((x + f + L2) * (x + f + L2)) ≤ Kdir := by
        show z1 * x * z2 * ((x + f + L2) * (x + f + L2)) ≤ M0 * M0 * M0 * Dstep * Dstep
        rw [mul_assoc' (M0 * M0 * M0) Dstep Dstep]
        exact le_trans' (mul_le_mul_of_nonneg_right' hz1xz2_le (le_of_lt' (mul_pos' hD2 hD2)))
          (mul_le_mul_of_nonneg_left' hD2sq_le (le_of_lt' (mul_pos' (mul_pos' hM0 hM0) hM0)))
      have hdiv1 := div_le_div_of_nonneg_right' hprod (mul_pos' (mul_pos' hz1 hx) hz2_pos)
      have hL_rew : (m0 * m0 * (f * ((1 - x) * (1 - x)))) / ((x + f + L2) * (x + f + L2)) / (z1 * x * z2) =
          (m0 * m0 * (f * ((1 - x) * (1 - x)))) / ((z1 * x * z2) * ((x + f + L2) * (x + f + L2))) := by
        have hne1 : (x + f + L2) * (x + f + L2) ≠ 0 := ne_of_gt' (mul_pos' hD2 hD2)
        have hne2 : z1 * x * z2 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' hz1 hx) hz2_pos)
        have hmul : (m0 * m0 * (f * ((1 - x) * (1 - x)))) / ((x + f + L2) * (x + f + L2)) / (z1 * x * z2) * ((z1 * x * z2) * ((x + f + L2) * (x + f + L2))) =
            m0 * m0 * (f * ((1 - x) * (1 - x))) := by
          rw [← mul_assoc', div_mul_cancel' hne2, div_mul_cancel' hne1]
        have hdiv := congrArg (· / ((z1 * x * z2) * ((x + f + L2) * (x + f + L2)))) hmul
        change _ * _ / _ = _ at hdiv
        rw [mul_div_cancel_right' (ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hz1 hx) hz2_pos) (mul_pos' hD2 hD2)))] at hdiv; exact hdiv
      rw [hL_rew] at hdiv1
      exact le_trans' (div_le_div_of_nonneg_left' (mul_nonneg' (mul_nonneg' (le_of_lt' hm0) (le_of_lt' hm0)) (mul_nonneg' hf (sq_nonneg' _)))
        (mul_pos' (mul_pos' (mul_pos' hz1 hx) hz2_pos) (mul_pos' hD2 hD2)) htot_den) hdiv1
    -- Add Step 1 + Step 2!
    rw [hsplit]
    have hsum := add_le_add' hstep1 hstep2
    rw [← add_div', ← left_distrib' (m0 * m0)] at hsum
    have hyx_sq : (x - 1) * (x - 1) + (y - 1) * (y - 1) ≤ (y - x) * (y - x) := by
      have hid : (y - x) * (y - x) - ((x - 1) * (x - 1) + (y - 1) * (y - 1)) = (1 + 1) * ((1 - x) * (y - 1)) := by
        let pL := sSub (sMul (sSub pV1 pV0) (sSub pV1 pV0)) (sAdd (sMul (sSub pV0 pC1) (sSub pV0 pC1)) (sMul (sSub pV1 pC1) (sSub pV1 pC1)))
        let pR := sMul pC2 (sMul (sSub pC1 pV0) (sSub pV1 pC1))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := 0) (x3 := 0) (x4 := 0) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC2, eval_pV0, eval_pV1] at hev; exact hev
      exact le_of_sub_nonneg' (by rw [hid]; exact mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' zero_lt_one')) (mul_nonneg' (le_of_lt' (sub_pos_of_lt' hx1)) (sub_nonneg_of_le' h1y)))
    have h1x_sq : (x - 1) * (x - 1) = (1 - x) * (1 - x) := by
      have hf1 : -(1 - x) = x - 1 := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [← hf1, neg_mul', mul_neg', neg_neg']
    have hnum_ge : (L1 + f) * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
        L1 * ((y - x) * (y - x)) + f * ((y - 1) * (y - 1)) + f * ((1 - x) * (1 - x)) := by
      rw [right_distrib', left_distrib' f, add_assoc' (L1 * ((y - x) * (y - x))),
          add_comm' (f * ((y - 1) * (y - 1))) (f * ((1 - x) * (1 - x))), ← h1x_sq]
      exact add_le_add_right' (mul_le_mul_of_nonneg_left' hyx_sq hL1_nn) _
    have hfin : (m0 * m0 * μmin) / Kdir * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
        (m0 * m0 * (L1 * ((y - x) * (y - x)) + f * ((y - 1) * (y - 1)) + f * ((1 - x) * (1 - x)))) / Kdir := by
      rw [div_mul_eq_mul_div', mul_assoc' (m0 * m0) μmin]
      exact div_le_div_of_nonneg_right'
        (mul_le_mul_of_nonneg_left' (le_trans' (mul_le_mul_of_nonneg_right' hL1f_ge (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))) hnum_ge) (mul_nonneg' (le_of_lt' hm0) (le_of_lt' hm0))) hKdir
    exact le_trans' (mul_le_mul_of_nonneg_right' (min_le_right' _ _) (add_nonneg' (sq_nonneg' _) (sq_nonneg' _)))
      (le_trans' hfin hsum)

set_option maxHeartbeats 1000000 in
/-- Complete proof of convergence in Quadrant 2 Subcase II.2 (`b > e`, `g < 1`, `a ≤ d`). -/
theorem quadrant2_sub2_converges {a b g d e : R} {u : Nat → R}
    (hchk_up_a : ok4 p_up_a = true) (hchk_up_b : ok4 p_up_b = true)
    (hchk_dn_a : ok4 p_dn_a = true) (hchk_dn_b : ok4 p_dn_b = true)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hg : 0 ≤ g) (hd : 0 ≤ d) (he : 0 ≤ e)
    (heq : a + b + g = d + e + 1) (hdeg : 0 < d + e + g)
    (ha_le_d : a ≤ d) (_hb_gt_e : e < b) (hg_lt1 : g < 1)
    (hu_pos : ∀ n, 0 < u n)
    (hrec : ∀ n, u (n + 2) = normF a b g d e (u (n + 1)) (u n)) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (u n - 1) < ε := by
  let h := 1 - g
  have hh : 0 < h := sub_pos_of_lt' hg_lt1
  let a' := a / h; let d' := d / h; let e' := e / h; let g' := g / h
  let f := d' - a'
  have ha' : 0 ≤ a' := div_nonneg' ha hh
  have he' : 0 ≤ e' := div_nonneg' he hh
  have hg' : 0 ≤ g' := div_nonneg' hg hh
  have hf : 0 ≤ f := sub_nonneg_of_le' (div_le_div_of_nonneg_right' ha_le_d hh)
  have haf_eq : a' + f = d' := by show a' + (d' - a') = d'; rw [sub_def', add_comm' d' (-a'), ← add_assoc', add_right_neg', zero_add']
  have hdeg' : 0 < a' + f + e' + g' := by
    rw [haf_eq]; show 0 < d / h + e / h + g / h
    rw [← add_div', ← add_div']; exact div_pos' hdeg hh
  have h1f_eq : (1 + f) * h = b - e := by
    show (1 + (d / h - a / h)) * h = b - e
    rw [right_distrib', one_mul', sub_mul', div_mul_cancel' (ne_of_gt' hh), div_mul_cancel' (ne_of_gt' hh)]
    show (1 - g) + (d - a) = b - e
    have h1 := congrArg (fun t => t - a - g - e) heq
    have hL : a + b + g - a - g - e = b - e := by
      let pL := sSub (sSub (sSub (sAdd (sAdd pV0 pV1) pV2) pV0) pV2) pV3
      let pR := sSub pV1 pV3
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b) (x2 := g) (x3 := e) (x4 := 0) hchk
      simp only [pL, pR, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
    have hR : d + e + 1 - a - g - e = (1 - g) + (d - a) := by
      let pL := sSub (sSub (sSub (sAdd (sAdd pV0 pV1) pC1) pV2) pV3) pV1
      let pR := sAdd (sSub pC1 pV3) (sSub pV0 pV2)
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := d) (x1 := e) (x2 := a) (x3 := g) (x4 := 0) hchk
      simp only [pL, pR, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
    rw [hL, hR] at h1; exact h1.symm
  have hnorm_eq : ∀ x y : R, 0 < x → 0 < y →
      normF a b g d e x y = ((1 + f) * x + (a' + e' * x + g' * y)) / (y + f + (a' + e' * x + g' * y)) := by
    intro x y hx hy
    have hden1 : 0 < d + e * x + y := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hx))) hy
    have hNum : ((1 + f) * x + (a' + e' * x + g' * y)) * h = a + b * x + g * y := by
      rw [right_distrib' ((1 + f) * x), right_distrib' (a' + e' * x), right_distrib' a']
      have ha1 : (1 + f) * x * h = (b - e) * x := by
        rw [mul_comm' (1 + f) x, mul_assoc' x (1 + f) h, h1f_eq, mul_comm']
      have ha2 : a' * h = a := div_mul_cancel' (ne_of_gt' hh)
      have ha3 : e' * x * h = e * x := by show e / h * x * h = e * x; rw [mul_comm' (e / h) x, mul_assoc', div_mul_cancel' (ne_of_gt' hh), mul_comm']
      have ha4 : g' * y * h = g * y := by show g / h * y * h = g * y; rw [mul_comm' (g / h) y, mul_assoc', div_mul_cancel' (ne_of_gt' hh), mul_comm']
      rw [ha1, ha2, ha3, ha4]
      have hbe : (b - e) * x + e * x = b * x := by rw [sub_mul', sub_def', add_assoc', add_left_neg', add_zero']
      let qL := sAdd pV0 (sAdd (sAdd pV1 pV2) pV3)
      let qR := sAdd (sAdd pV1 (sAdd pV0 pV2)) pV3
      have hchk : sSub qL qR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := (b - e) * x) (x1 := a) (x2 := e * x) (x3 := g * y) (x4 := 0) hchk
      simp only [qL, qR, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
      rw [hev, hbe]
    have hDen : (y + f + (a' + e' * x + g' * y)) * h = d + e * x + y := by
      rw [right_distrib' (y + f), right_distrib' y f, right_distrib' (a' + e' * x), right_distrib' a']
      have ha1 : y * h = (1 - g) * y := by rw [mul_comm']
      have ha2 : f * h = d - a := by show (d / h - a / h) * h = d - a; rw [sub_mul', div_mul_cancel' (ne_of_gt' hh), div_mul_cancel' (ne_of_gt' hh)]
      have ha3 : a' * h = a := div_mul_cancel' (ne_of_gt' hh)
      have ha4 : e' * x * h = e * x := by show e / h * x * h = e * x; rw [mul_comm' (e / h) x, mul_assoc', div_mul_cancel' (ne_of_gt' hh), mul_comm']
      have ha5 : g' * y * h = g * y := by show g / h * y * h = g * y; rw [mul_comm' (g / h) y, mul_assoc', div_mul_cancel' (ne_of_gt' hh), mul_comm']
      rw [ha1, ha2, ha3, ha4, ha5]
      have hda : (d - a) + a = d := by rw [sub_def', add_assoc', add_left_neg', add_zero']
      have h1g : (1 - g) * y + g * y = y := by rw [sub_mul', one_mul', sub_def', add_assoc', add_left_neg', add_zero']
      let qL := sAdd (sAdd pV0 pV1) (sAdd (sAdd pV2 pV3) pV4)
      let qR := sAdd (sAdd (sAdd pV1 pV2) pV3) (sAdd pV0 pV4)
      have hchk : sSub qL qR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := (1 - g) * y) (x1 := d - a) (x2 := a) (x3 := e * x) (x4 := g * y) hchk
      simp only [qL, qR, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
      rw [hev, hda, h1g]
    have hden2 : y + f + (a' + e' * x + g' * y) ≠ 0 := by
      intro h0; rw [h0, zero_mul'] at hDen; exact ne_of_gt' hden1 hDen.symm
    unfold normF
    have hdiv := div_mul_div' ((1 + f) * x + (a' + e' * x + g' * y)) (y + f + (a' + e' * x + g' * y)) h h hden2 (ne_of_gt' hh)
    rw [div_self' (ne_of_gt' hh), mul_one', hNum, hDen] at hdiv; exact hdiv.symm
  -- Same-side monotonicity helpers:
  have habove_step : ∀ x y : R, 1 ≤ x → 1 ≤ y → normF a b g d e x y ≤ x := by
    intro x y hx1 hy1
    have hx : 0 < x := lt_of_lt_of_le' zero_lt_one' hx1
    have hy : 0 < y := lt_of_lt_of_le' zero_lt_one' hy1
    rw [hnorm_eq x y hx hy]
    let L1 := a' + e' * x + g' * y
    have hL1 : 0 ≤ L1 := add_nonneg' (add_nonneg' ha' (mul_nonneg' he' (le_of_lt' hx))) (mul_nonneg' hg' (le_of_lt' hy))
    have hD1 : 0 < y + f + L1 := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hy hf) hL1
    apply (div_le_iff' hD1).mpr
    rw [left_distrib', left_distrib', right_distrib', one_mul']
    have h1 : x ≤ x * y := by have h := mul_le_mul_of_nonneg_left' hy1 (le_of_lt' hx); rw [mul_one'] at h; exact h
    have h2 : L1 ≤ x * L1 := by have h := mul_le_mul_of_nonneg_right' hx1 hL1; rw [one_mul'] at h; exact h
    rw [mul_comm' x f]; exact add_le_add' (add_le_add_right' h1 (f * x)) h2
  have hbelow_step : ∀ x y : R, 0 < x → x ≤ 1 → 0 < y → y ≤ 1 → x ≤ normF a b g d e x y := by
    intro x y hx hx1 hy hy1
    rw [hnorm_eq x y hx hy]
    let L1 := a' + e' * x + g' * y
    have hL1 : 0 ≤ L1 := add_nonneg' (add_nonneg' ha' (mul_nonneg' he' (le_of_lt' hx))) (mul_nonneg' hg' (le_of_lt' hy))
    have hD1 : 0 < y + f + L1 := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hy hf) hL1
    apply (le_div_iff' hD1).mpr
    rw [left_distrib', left_distrib', right_distrib', one_mul']
    have h1 : x * y ≤ x := by have h := mul_le_mul_of_nonneg_left' hy1 (le_of_lt' hx); rw [mul_one'] at h; exact h
    have h2 : x * L1 ≤ L1 := by have h := mul_le_mul_of_nonneg_right' hx1 hL1; rw [one_mul'] at h; exact h
    rw [mul_comm' x f]; exact add_le_add' (add_le_add_right' h1 (f * x)) h2
  -- Ordered-Above and Ordered-Below exact 1-step Lyapunov non-increase!
  have hord_above_L : ∀ x y : R, 1 ≤ x → x ≤ y → Llyness (normF a b g d e x y) x ≤ Llyness x y := by
    intro x y hx1 hxy
    have hx : 0 < x := lt_of_lt_of_le' zero_lt_one' hx1
    have hy : 0 < y := lt_of_lt_of_le' hx hxy
    have hy1 : 1 ≤ y := le_trans' hx1 hxy
    have hz1_le : normF a b g d e x y ≤ x := habove_step x y hx1 hy1
    let L1 := a' + e' * x + g' * y
    have hL1 : 0 ≤ L1 := add_nonneg' (add_nonneg' ha' (mul_nonneg' he' (le_of_lt' hx))) (mul_nonneg' hg' (le_of_lt' hy))
    have hD1 : 0 < y + f + L1 := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hy hf) hL1
    have hz1_eq := hnorm_eq x y hx hy
    have hz1_pos : 0 < normF a b g d e x y := by rw [hz1_eq]; exact div_pos' (add_pos_of_pos_of_nonneg' (mul_pos' (add_pos_of_pos_of_nonneg' zero_lt_one' hf) hx) hL1) hD1
    apply le_of_sub_nonneg'
    rw [Llyness_diff_eq hx hy hz1_pos]
    have hrew : (1 + x) * (normF a b g d e x y - y) * (x - y * normF a b g d e x y) =
        (1 + x) * (y - normF a b g d e x y) * (y * normF a b g d e x y - x) := by
      have f1 : -(y - normF a b g d e x y) = normF a b g d e x y - y := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      have f2 : -(y * normF a b g d e x y - x) = x - y * normF a b g d e x y := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [← f1, ← f2, mul_neg' (1 + x), neg_mul', mul_neg', neg_neg']
    rw [hrew]
    have h1 : 0 ≤ y - normF a b g d e x y := sub_nonneg_of_le' (le_trans' hz1_le hxy)
    have h2 : 0 ≤ y * normF a b g d e x y - x := by
      have hmul : (y * normF a b g d e x y - x) * (y + f + L1) = L1 * (y - x) + f * x * (y - 1) := by
        rw [hz1_eq, sub_mul', mul_assoc' y, div_mul_cancel' (ne_of_gt' hD1)]
        let pL := sSub (sMul pV1 (sAdd (sMul (sAdd pC1 pV2) pV0) pV3)) (sMul pV0 (sAdd (sAdd pV1 pV2) pV3))
        let pR := sAdd (sMul pV3 (sSub pV1 pV0)) (sMul (sMul pV2 pV0) (sSub pV1 pC1))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := f) (x3 := L1) (x4 := 0) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
      have hnn : 0 ≤ (y * normF a b g d e x y - x) * (y + f + L1) := by
        rw [hmul]; exact add_nonneg' (mul_nonneg' hL1 (sub_nonneg_of_le' hxy)) (mul_nonneg' (mul_nonneg' hf (le_of_lt' hx)) (sub_nonneg_of_le' hy1))
      have h := mul_le_mul_of_nonneg_right' hnn (le_of_lt' (inv_pos' hD1))
      rw [zero_mul', mul_assoc', mul_inv_cancel' (ne_of_gt' hD1), mul_one'] at h; exact h
    exact div_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' hx)) h1) h2) (mul_pos' (mul_pos' hx hy) hz1_pos)
  have hord_below_L : ∀ x y : R, 0 < y → y ≤ x → x ≤ 1 → Llyness (normF a b g d e x y) x ≤ Llyness x y := by
    intro x y hy hyx hx1
    have hx : 0 < x := lt_of_lt_of_le' hy hyx
    have hy1 : y ≤ 1 := le_trans' hyx hx1
    have hz1_ge : x ≤ normF a b g d e x y := hbelow_step x y hx hx1 hy hy1
    let L1 := a' + e' * x + g' * y
    have hL1 : 0 ≤ L1 := add_nonneg' (add_nonneg' ha' (mul_nonneg' he' (le_of_lt' hx))) (mul_nonneg' hg' (le_of_lt' hy))
    have hD1 : 0 < y + f + L1 := add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' hy hf) hL1
    have hz1_eq := hnorm_eq x y hx hy
    have hz1_pos : 0 < normF a b g d e x y := lt_of_lt_of_le' hx hz1_ge
    apply le_of_sub_nonneg'
    rw [Llyness_diff_eq hx hy hz1_pos]
    have h1 : 0 ≤ normF a b g d e x y - y := sub_nonneg_of_le' (le_trans' hyx hz1_ge)
    have h2 : 0 ≤ x - y * normF a b g d e x y := by
      have hmul : (x - y * normF a b g d e x y) * (y + f + L1) = L1 * (x - y) + f * x * (1 - y) := by
        rw [hz1_eq, sub_mul', mul_assoc' y, div_mul_cancel' (ne_of_gt' hD1)]
        let pL := sSub (sMul pV0 (sAdd (sAdd pV1 pV2) pV3)) (sMul pV1 (sAdd (sMul (sAdd pC1 pV2) pV0) pV3))
        let pR := sAdd (sMul pV3 (sSub pV0 pV1)) (sMul (sMul pV2 pV0) (sSub pC1 pV1))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := f) (x3 := L1) (x4 := 0) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
      have hnn : 0 ≤ (x - y * normF a b g d e x y) * (y + f + L1) := by
        rw [hmul]; exact add_nonneg' (mul_nonneg' hL1 (sub_nonneg_of_le' hyx)) (mul_nonneg' (mul_nonneg' hf (le_of_lt' hx)) (sub_nonneg_of_le' hy1))
      have h := mul_le_mul_of_nonneg_right' hnn (le_of_lt' (inv_pos' hD1))
      rw [zero_mul', mul_assoc', mul_inv_cancel' (ne_of_gt' hD1), mul_one'] at h; exact h
    exact div_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' hx)) h1) h2) (mul_pos' (mul_pos' hx hy) hz1_pos)
  -- State machine invariant Good k:
  let isUP : Nat → Prop := fun k => u k ≤ 1 ∧ 1 < u (k + 1)
  let isDN : Nat → Prop := fun k => u (k + 1) < 1 ∧ 1 ≤ u k
  let isCross : Nat → Prop := fun k => isUP k ∨ isDN k
  let isOrdA : Nat → Prop := fun k => 1 ≤ u (k + 1) ∧ u (k + 1) ≤ u k
  let isOrdB : Nat → Prop := fun k => u k ≤ u (k + 1) ∧ u (k + 1) ≤ 1
  let Good : Nat → Prop := fun k => isCross k ∨ isOrdA k ∨ isOrdB k
  -- Find k0 ∈ {0, 1} with Good k0!
  have hk0_ex : ∃ k0 : Nat, Good k0 := by
    cases lt_or_ge' 1 (u 1) with
    | inl h1u1 =>
      cases F.le_total (u 0) 1 with
      | inl hu01 => exact ⟨0, Or.inl (Or.inl ⟨hu01, h1u1⟩)⟩
      | inr h1u0 =>
        have hu2_le : u 2 ≤ u 1 := by rw [hrec 0]; exact habove_step (u 1) (u 0) (le_of_lt' h1u1) h1u0
        cases lt_or_ge' (u 2) 1 with
        | inl hu2_lt1 => exact ⟨1, Or.inl (Or.inr ⟨hu2_lt1, le_of_lt' h1u1⟩)⟩
        | inr h1_le_u2 => exact ⟨1, Or.inr (Or.inl ⟨h1_le_u2, hu2_le⟩)⟩
    | inr hu1_le1 =>
      cases lt_or_ge' (u 1) 1 with
      | inl hu1_lt1 =>
        cases F.le_total 1 (u 0) with
        | inl h1u0 => exact ⟨0, Or.inl (Or.inr ⟨hu1_lt1, h1u0⟩)⟩
        | inr hu01 =>
          have hu1_le_u2 : u 1 ≤ u 2 := by rw [hrec 0]; exact hbelow_step (u 1) (u 0) (hu_pos 1) hu1_le1 (hu_pos 0) hu01
          cases lt_or_ge' 1 (u 2) with
          | inl h1_lt_u2 => exact ⟨1, Or.inl (Or.inl ⟨hu1_le1, h1_lt_u2⟩)⟩
          | inr hu2_le1 => exact ⟨1, Or.inr (Or.inr ⟨hu1_le_u2, hu2_le1⟩)⟩
      | inr h1_le_u1 =>
        have hu1_eq1 : u 1 = 1 := le_antisymm' hu1_le1 h1_le_u1
        cases F.le_total 1 (u 0) with
        | inl h1u0 => exact ⟨0, Or.inr (Or.inl ⟨h1_le_u1, by rw [hu1_eq1]; exact h1u0⟩)⟩
        | inr hu01 => exact ⟨0, Or.inr (Or.inr ⟨by rw [hu1_eq1]; exact hu01, hu1_le1⟩)⟩
  rcases hk0_ex with ⟨k0, hGood0⟩
  let L : Nat → R := fun k => Llyness (u (k + 1)) (u k)
  let L0 := L k0
  have hL0_pos : 0 < L0 := Llyness_pos (hu_pos (k0 + 1)) (hu_pos k0)
  let m0 := minR (1 / L0) 1
  let M0 := maxR L0 1
  have hm0_pos : 0 < m0 := lt_min' (div_pos' zero_lt_one' hL0_pos) zero_lt_one'
  have hm0_le1 : m0 ≤ 1 := min_le_right' _ _
  have h1_leM0 : 1 ≤ M0 := le_max_right' _ _
  have hM0_pos : 0 < M0 := lt_of_lt_of_le' zero_lt_one' h1_leM0
  have hbox_of_L : ∀ k, L k ≤ L0 → m0 ≤ u k ∧ u k ≤ M0 ∧ m0 ≤ u (k + 1) ∧ u (k + 1) ≤ M0 := by
    intro k hLk
    have hb := Llyness_bounds (hu_pos (k + 1)) (hu_pos k) hLk
    exact ⟨le_trans' (min_le_left' _ _) hb.2.2.2, le_trans' hb.2.1 (le_max_left' _ _),
           le_trans' (min_le_left' _ _) hb.2.2.1, le_trans' hb.1 (le_max_left' _ _)⟩
  rcases Llyness_UP_two_step hchk_up_a hchk_up_b ha' he' hg' hf hdeg' hm0_pos hm0_le1 h1_leM0 with ⟨c_up, hc_up, hUP_drop⟩
  rcases Llyness_DN_two_step hchk_dn_a hchk_dn_b ha' he' hg' hf hdeg' hm0_pos hm0_le1 h1_leM0 with ⟨c_dn, hc_dn, hDN_drop⟩
  let c_cr := minR c_up c_dn
  have hc_cr : 0 < c_cr := lt_min' hc_up hc_dn
  -- Define greedy block sequence t : Nat → Nat starting at k0!
  let stepOf : Nat → Nat := fun k => @ite _ (isCross k) (Classical.propDecidable _) 2 1
  let t : Nat → Nat := fun j => Nat.rec k0 (fun _ k => k + stepOf k) j
  have ht_step : ∀ j, (¬ isCross (t j) ∧ t (j + 1) = t j + 1) ∨ (isCross (t j) ∧ t (j + 1) = t j + 2) := by
    intro j
    show (¬ isCross (t j) ∧ t j + stepOf (t j) = t j + 1) ∨ (isCross (t j) ∧ t j + stepOf (t j) = t j + 2)
    dsimp only [stepOf]
    by_cases h : isCross (t j)
    · exact Or.inr ⟨h, by simp [h]⟩
    · exact Or.inl ⟨h, by simp [h]⟩
  -- Core step lemma: Good k ∧ L k ≤ L0 preserves Good & decreases L, with quadratic drop at crossings!
  have hstep : ∀ k, Good k → L k ≤ L0 →
      (isCross k → Good (k + 2) ∧ L (k + 2) ≤ L k ∧
        c_cr * ((u (k + 1) - 1) * (u (k + 1) - 1) + (u k - 1) * (u k - 1)) ≤ L k - L (k + 2)) ∧
      (¬ isCross k → Good (k + 1) ∧ L (k + 1) ≤ L k) := by
    intro k hGk hLk
    have hbk := hbox_of_L k hLk
    constructor
    · intro hcr
      have hu2_eq : u (k + 2) = ((1 + f) * u (k + 1) + (a' + e' * u (k + 1) + g' * u k)) /
          (u k + f + (a' + e' * u (k + 1) + g' * u k)) := by
        rw [hrec k]; exact hnorm_eq (u (k + 1)) (u k) (hu_pos (k + 1)) (hu_pos k)
      have hu3_eq : u (k + 3) = ((1 + f) * u (k + 2) + (a' + e' * u (k + 2) + g' * u (k + 1))) /
          (u (k + 1) + f + (a' + e' * u (k + 2) + g' * u (k + 1))) := by
        rw [hrec (k + 1)]; exact hnorm_eq (u (k + 2)) (u (k + 1)) (hu_pos (k + 2)) (hu_pos (k + 1))
      rcases hcr with ⟨huk1, h1uk1⟩ | ⟨huk1_lt1, h1uk⟩
      · have hd := hUP_drop (u (k + 1)) (u k) hbk.1 huk1 h1uk1 hbk.2.2.2
        dsimp only at hd
        rw [← hu2_eq, ← hu3_eq] at hd
        have hdrop : c_cr * ((u (k + 1) - 1) * (u (k + 1) - 1) + (u k - 1) * (u k - 1)) ≤ L k - L (k + 2) :=
          le_trans' (mul_le_mul_of_nonneg_right' (min_le_left' _ _) (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))) hd.2.2
        have hLk2 : L (k + 2) ≤ L k := le_of_sub_nonneg' (le_trans' (mul_nonneg' (le_of_lt' hc_cr) (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))) hdrop)
        have hGk2 : Good (k + 2) := by
          cases lt_or_ge' (u (k + 3)) 1 with
          | inl hlt => exact Or.inl (Or.inr ⟨hlt, le_of_lt' hd.1⟩)
          | inr hge => exact Or.inr (Or.inl ⟨hge, hd.2.1⟩)
        exact ⟨hGk2, hLk2, hdrop⟩
      · have hd := hDN_drop (u (k + 1)) (u k) hbk.2.2.1 huk1_lt1 h1uk hbk.2.1
        dsimp only at hd
        rw [← hu2_eq, ← hu3_eq] at hd
        have hdrop : c_cr * ((u (k + 1) - 1) * (u (k + 1) - 1) + (u k - 1) * (u k - 1)) ≤ L k - L (k + 2) :=
          le_trans' (mul_le_mul_of_nonneg_right' (min_le_right' _ _) (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))) hd.2.2
        have hLk2 : L (k + 2) ≤ L k := le_of_sub_nonneg' (le_trans' (mul_nonneg' (le_of_lt' hc_cr) (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))) hdrop)
        have hGk2 : Good (k + 2) := by
          cases lt_or_ge' 1 (u (k + 3)) with
          | inl hlt => exact Or.inl (Or.inl ⟨le_of_lt' hd.1, hlt⟩)
          | inr hge => exact Or.inr (Or.inr ⟨hd.2.1, hge⟩)
        exact ⟨hGk2, hLk2, hdrop⟩
    · intro hnot
      rcases hGk with hcr | ⟨h1u1, hu1u0⟩ | ⟨hu0u1, hu11⟩
      · exact absurd hcr hnot
      · have hu2_le : u (k + 2) ≤ u (k + 1) := by rw [hrec k]; exact habove_step (u (k + 1)) (u k) h1u1 (le_trans' h1u1 hu1u0)
        have hLk1 : L (k + 1) ≤ L k := by show Llyness (u (k + 2)) (u (k + 1)) ≤ Llyness (u (k + 1)) (u k); rw [hrec k]; exact hord_above_L (u (k + 1)) (u k) h1u1 hu1u0
        have hGk1 : Good (k + 1) := by
          cases lt_or_ge' (u (k + 2)) 1 with
          | inl hlt => exact Or.inl (Or.inr ⟨hlt, h1u1⟩)
          | inr hge => exact Or.inr (Or.inl ⟨hge, hu2_le⟩)
        exact ⟨hGk1, hLk1⟩
      · have hu1_le_u2 : u (k + 1) ≤ u (k + 2) := by rw [hrec k]; exact hbelow_step (u (k + 1)) (u k) (hu_pos (k + 1)) hu11 (hu_pos k) (le_trans' hu0u1 hu11)
        have hLk1 : L (k + 1) ≤ L k := by show Llyness (u (k + 2)) (u (k + 1)) ≤ Llyness (u (k + 1)) (u k); rw [hrec k]; exact hord_below_L (u (k + 1)) (u k) (hu_pos k) hu0u1 hu11
        have hGk1 : Good (k + 1) := by
          cases lt_or_ge' 1 (u (k + 2)) with
          | inl hlt => exact Or.inl (Or.inl ⟨hu11, hlt⟩)
          | inr hge => exact Or.inr (Or.inr ⟨hu1_le_u2, hge⟩)
        exact ⟨hGk1, hLk1⟩
  -- Induction: Good (t j) ∧ L (t j) ≤ L0 ∧ L (t (j + 1)) ≤ L (t j) for all j!
  have hInv : ∀ j, Good (t j) ∧ L (t j) ≤ L0 ∧ L (t (j + 1)) ≤ L (t j) := by
    intro j; induction j with
    | zero =>
      have hL0_le : L (t 0) ≤ L0 := le_refl' L0
      refine ⟨hGood0, hL0_le, ?_⟩
      rcases ht_step 0 with ⟨hn, heq1⟩ | ⟨hc, heq2⟩
      · rw [heq1]; exact ((hstep (t 0) hGood0 hL0_le).2 hn).2
      · rw [heq2]; exact ((hstep (t 0) hGood0 hL0_le).1 hc).2.1
    | succ j ih =>
      have hG1 : Good (t (j + 1)) := by
        rcases ht_step j with ⟨hn, heq1⟩ | ⟨hc, heq2⟩
        · rw [heq1]; exact ((hstep (t j) ih.1 ih.2.1).2 hn).1
        · rw [heq2]; exact ((hstep (t j) ih.1 ih.2.1).1 hc).1
      have hL1 : L (t (j + 1)) ≤ L0 := le_trans' ih.2.2 ih.2.1
      refine ⟨hG1, hL1, ?_⟩
      rcases ht_step (j + 1) with ⟨hn, heq1⟩ | ⟨hc, heq2⟩
      · rw [heq1]; exact ((hstep (t (j + 1)) hG1 hL1).2 hn).2
      · rw [heq2]; exact ((hstep (t (j + 1)) hG1 hL1).1 hc).2.1
  -- Dichotomy: either finitely many crossings (monotone tail -> 1) OR infinitely many crossings (L(t j) -> L(1,1) -> u n -> 1)!
  by_cases hinf : ∀ J : Nat, ∃ j : Nat, J ≤ j ∧ isCross (t j)
  · -- Case B: infinitely many crossings!
    have hLt_lb : ∀ j, Llyness (1 : R) 1 ≤ L (t j) := by
      intro j
      have h := Llyness_ge_min (hu_pos (t j + 1)) (hu_pos (t j))
      have hnn : 0 ≤ (u (t j + 1) - 1) * (u (t j + 1) - 1) / u (t j + 1) + (u (t j) - 1) * (u (t j) - 1) / u (t j) :=
        add_nonneg' (div_nonneg' (sq_nonneg' _) (hu_pos _)) (div_nonneg' (sq_nonneg' _) (hu_pos _))
      exact le_of_sub_nonneg' (le_trans' hnn h)
    rcases monotone_dec_converges (fun j => (hInv j).2.2) hLt_lb with ⟨Linf, hLinf_lb, hLinf_ge, hLinf_conv⟩
    -- Lipschitz bound on Llyness x y - Llyness 1 1 on [m0, M0]^2:
    let LL := (1 + M0) * (M0 + M0) / (m0 * m0)
    have hLL_pos : 0 < LL := div_pos' (mul_pos' (add_pos' zero_lt_one' hM0_pos) (add_pos' hM0_pos hM0_pos)) (mul_pos' hm0_pos hm0_pos)
    have hL_lip : ∀ x y : R, m0 ≤ x → x ≤ M0 → m0 ≤ y → y ≤ M0 →
        Llyness x y - Llyness 1 1 ≤ LL * (absR (x - 1) + absR (y - 1)) := by
      intro x y hmx hxM hmy hyM
      have hx : 0 < x := lt_of_lt_of_le' hm0_pos hmx
      have hy : 0 < y := lt_of_lt_of_le' hm0_pos hmy
      have hLsym : ∀ p q : R, Llyness p q = Llyness q p := by
        intro p q; unfold Llyness; rw [mul_comm' (1 + p) (1 + q), add_comm' p q, mul_comm' p q]
      have hsplit : Llyness x y - Llyness 1 1 = (Llyness y x - Llyness 1 y) + (Llyness 1 y - Llyness 1 1) := by
        rw [hLsym y x, sub_def', sub_def', sub_def', add_assoc', ← add_assoc' (-Llyness 1 y) (Llyness 1 y), add_left_neg', zero_add']
      have h1 : Llyness y x - Llyness 1 y ≤ LL * absR (x - 1) := by
        rw [Llyness_diff_eq hy hx zero_lt_one', mul_one', mul_one']
        have hden_ge : m0 * m0 ≤ y * x := le_trans' (mul_le_mul_of_nonneg_left' hmx (le_of_lt' hm0_pos)) (mul_le_mul_of_nonneg_right' hmy (le_of_lt' hx))
        have hfac1 : absR (1 + y) ≤ 1 + M0 := by rw [absR_of_nonneg' (le_of_lt' (add_pos' zero_lt_one' hy))]; exact add_le_add_left' hyM 1
        have hfac2 : absR (y - x) ≤ M0 + M0 := by
          rw [sub_def']; have ht := absR_add_le' y (-x); rw [absR_of_nonneg' (le_of_lt' hy), absR_neg', absR_of_nonneg' (le_of_lt' hx)] at ht
          exact le_trans' ht (add_le_add' hyM hxM)
        have hnum : (1 + y) * (1 - x) * (y - x) ≤ (1 + M0) * (M0 + M0) * absR (x - 1) := by
          have hle := le_abs_self' ((1 + y) * (1 - x) * (y - x))
          have h1x : absR (1 - x) = absR (x - 1) := by rw [← absR_neg' (x - 1)]; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [absR_mul', absR_mul', h1x] at hle
          have hprod := le_trans' (mul_le_mul_of_nonneg_right' (mul_le_mul_of_nonneg_right' hfac1 (absR_nonneg' (x - 1))) (absR_nonneg' (y - x)))
            (mul_le_mul_of_nonneg_left' hfac2 (mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' hM0_pos)) (absR_nonneg' (x - 1))))
          have hR : (1 + M0) * absR (x - 1) * (M0 + M0) = (1 + M0) * (M0 + M0) * absR (x - 1) := by
            rw [mul_assoc', mul_comm' (absR (x - 1)), ← mul_assoc']
          rw [hR] at hprod; exact le_trans' hle hprod
        dsimp only [LL]; rw [div_mul_eq_mul_div' ((1 + M0) * (M0 + M0)) (m0 * m0)]
        exact le_trans' (div_le_div_of_nonneg_right' hnum (mul_pos' hy hx))
          (div_le_div_of_nonneg_left' (mul_nonneg' (mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' hM0_pos)) (le_of_lt' (add_pos' hM0_pos hM0_pos))) (absR_nonneg' (x - 1))) (mul_pos' hm0_pos hm0_pos) hden_ge)
      have h2 : Llyness 1 y - Llyness 1 1 ≤ LL * absR (y - 1) := by
        rw [Llyness_diff_eq zero_lt_one' hy zero_lt_one', one_mul', mul_one']
        have hden_ge : m0 * m0 ≤ y := by have h := mul_le_mul_of_nonneg_left' hm0_le1 (le_of_lt' hm0_pos); rw [mul_one'] at h; exact le_trans' h hmy
        have hfac1 : absR ((1 : R) + 1) ≤ 1 + M0 := by rw [absR_of_nonneg' (le_of_lt' (add_pos' zero_lt_one' zero_lt_one'))]; exact add_le_add_left' h1_leM0 1
        have hfac2 : absR (1 - y) ≤ M0 + M0 := by
          rw [sub_def']; have ht := absR_add_le' (1 : R) (-y); rw [absR_of_nonneg' (le_of_lt' zero_lt_one'), absR_neg', absR_of_nonneg' (le_of_lt' hy)] at ht
          exact le_trans' ht (add_le_add' h1_leM0 hyM)
        have hnum : (1 + 1) * (1 - y) * (1 - y) ≤ (1 + M0) * (M0 + M0) * absR (y - 1) := by
          have hle := le_abs_self' ((1 + 1) * (1 - y) * (1 - y))
          have h1y : absR (1 - y) = absR (y - 1) := by rw [← absR_neg' (y - 1)]; congr 1; rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
          rw [absR_mul', absR_mul', h1y] at hle
          rw [h1y] at hfac2
          have hprod := le_trans' (mul_le_mul_of_nonneg_right' (mul_le_mul_of_nonneg_right' hfac1 (absR_nonneg' (y - 1))) (absR_nonneg' (y - 1)))
            (mul_le_mul_of_nonneg_left' hfac2 (mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' hM0_pos)) (absR_nonneg' (y - 1))))
          have hR : (1 + M0) * absR (y - 1) * (M0 + M0) = (1 + M0) * (M0 + M0) * absR (y - 1) := by
            rw [mul_assoc', mul_comm' (absR (y - 1)), ← mul_assoc']
          rw [hR] at hprod; exact le_trans' hle hprod
        dsimp only [LL]; rw [div_mul_eq_mul_div' ((1 + M0) * (M0 + M0)) (m0 * m0)]
        exact le_trans' (div_le_div_of_nonneg_right' hnum hy)
          (div_le_div_of_nonneg_left' (mul_nonneg' (mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' hM0_pos)) (le_of_lt' (add_pos' hM0_pos hM0_pos))) (absR_nonneg' (y - 1))) (mul_pos' hm0_pos hm0_pos) hden_ge)
      rw [hsplit, left_distrib']; exact add_le_add' h1 h2
    -- Prove Linf = Llyness 1 1!
    have hLinf_eq : Linf = Llyness 1 1 := by
      cases lt_or_ge' (Llyness (1 : R) 1) Linf with
      | inr hle => exact le_antisymm' hle hLinf_ge
      | inl hlt =>
        let gap := Linf - Llyness 1 1
        have hgap : 0 < gap := sub_pos_of_lt' hlt
        let η := gap / ((1 + 1) * (1 + 1) * LL)
        have h2p : (0 : R) < 1 + 1 := add_pos' zero_lt_one' zero_lt_one'
        have hη : 0 < η := div_pos' hgap (mul_pos' (mul_pos' h2p h2p) hLL_pos)
        rcases hLinf_conv (c_cr * (η * η)) (mul_pos' hc_cr (mul_pos' hη hη)) with ⟨J, hJ⟩
        rcases hinf J with ⟨j, hjJ, hcr⟩
        have hstep2 : t (j + 1) = t j + 2 := by
          rcases ht_step j with ⟨hn, _⟩ | ⟨_, h2⟩
          · exact absurd hcr hn
          · exact h2
        have hdrop_lt : L (t j) - L (t j + 2) < c_cr * (η * η) := by
          have h1 : L (t j) < Linf + c_cr * (η * η) := hJ j hjJ
          have h2 : Linf ≤ L (t j + 2) := by rw [← hstep2]; exact hLinf_lb (j + 1)
          have h3 := add_lt_add_of_lt_of_le' h1 (neg_le_neg' h2)
          have hR : Linf + c_cr * (η * η) + -Linf = c_cr * (η * η) := by rw [add_comm' Linf, add_assoc', add_right_neg', add_zero']
          rw [hR] at h3; exact h3
        have hdrop_ge := ((hstep (t j) (hInv j).1 (hInv j).2.1).1 hcr).2.2
        have hsum_lt : (u (t j + 1) - 1) * (u (t j + 1) - 1) + (u (t j) - 1) * (u (t j) - 1) < η * η := by
          have h1 := lt_of_le_of_lt' hdrop_ge hdrop_lt
          have h2 := mul_lt_mul_of_pos_left' h1 (inv_pos' hc_cr)
          rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hc_cr), one_mul', ← mul_assoc', inv_mul_cancel' (ne_of_gt' hc_cr), one_mul'] at h2
          exact h2
        have hsq_lt : ∀ z : R, (z - 1) * (z - 1) < η * η → absR (z - 1) < η := by
          intro z hz
          cases lt_or_ge' (absR (z - 1)) η with
          | inl h => exact h
          | inr hge =>
            have hm := le_trans' (mul_le_mul_of_nonneg_right' hge (le_of_lt' hη)) (mul_le_mul_of_nonneg_left' hge (absR_nonneg' _))
            have ha2 : absR (z - 1) * absR (z - 1) = (z - 1) * (z - 1) := by rw [← absR_mul', absR_of_nonneg' (sq_nonneg' _)]
            rw [ha2] at hm; exact absurd hz (not_lt_of_ge' hm)
        have hx_lt : absR (u (t j + 1) - 1) < η := hsq_lt _ (lt_of_le_of_lt' (by have h := add_le_add_left' (sq_nonneg' (u (t j) - 1)) ((u (t j + 1) - 1) * (u (t j + 1) - 1)); rw [add_zero'] at h; exact h) hsum_lt)
        have hy_lt : absR (u (t j) - 1) < η := hsq_lt _ (lt_of_le_of_lt' (by have h := add_le_add_right' (sq_nonneg' (u (t j + 1) - 1)) ((u (t j) - 1) * (u (t j) - 1)); rw [zero_add'] at h; exact h) hsum_lt)
        have hbj := hbox_of_L (t j) (hInv j).2.1
        have hL_le := hL_lip (u (t j + 1)) (u (t j)) hbj.2.2.1 hbj.2.2.2 hbj.1 hbj.2.1
        have hL_lt : L (t j) - Llyness 1 1 < gap / (1 + 1) := by
          have h1 : absR (u (t j + 1) - 1) + absR (u (t j) - 1) < (1 + 1) * η := by
            rw [right_distrib', one_mul']; exact add_lt_add' hx_lt hy_lt
          have h2 := lt_of_le_of_lt' hL_le (mul_lt_mul_of_pos_left' h1 hLL_pos)
          have hR : LL * ((1 + 1) * η) = gap / (1 + 1) := by
            show LL * ((1 + 1) * (gap / ((1 + 1) * (1 + 1) * LL))) = gap / (1 + 1)
            have hne : (1 + 1) * (1 + 1) * LL ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' h2p h2p) hLL_pos)
            have hmul : LL * ((1 + 1) * (gap / ((1 + 1) * (1 + 1) * LL))) * ((1 + 1) * (1 + 1) * LL) =
                gap / (1 + 1) * ((1 + 1) * (1 + 1) * LL) := by
              have hL1 : LL * ((1 + 1) * (gap / ((1 + 1) * (1 + 1) * LL))) * ((1 + 1) * (1 + 1) * LL) = LL * (1 + 1) * gap := by
                rw [← mul_assoc' LL (1 + 1), mul_assoc' (LL * (1 + 1)), div_mul_cancel' hne]
              have hR1 : gap / (1 + 1) * ((1 + 1) * (1 + 1) * LL) = LL * (1 + 1) * gap := by
                rw [mul_assoc' (1 + 1) (1 + 1) LL, ← mul_assoc' (gap / (1 + 1)) (1 + 1) ((1 + 1) * LL),
                    div_mul_cancel' (ne_of_gt' h2p), mul_comm' gap, mul_comm' (1 + 1) LL]
              rw [hL1, hR1]
            have hdiv := congrArg (· / ((1 + 1) * (1 + 1) * LL)) hmul
            change _ * _ / _ = _ * _ / _ at hdiv
            rw [mul_div_cancel_right' hne, mul_div_cancel_right' hne] at hdiv; exact hdiv
          rw [hR] at h2; exact h2
        have hgap_le : gap ≤ L (t j) - Llyness 1 1 := add_le_add_right' (hLinf_lb j) (-Llyness 1 1)
        have hlt_half : gap / (1 + 1) < gap := by
          apply (div_lt_iff' h2p).mpr; rw [left_distrib', mul_one']; have h := add_lt_add_left' hgap gap; rw [add_zero'] at h; exact h
        exact absurd (lt_of_le_of_lt' hgap_le hL_lt) (not_lt_of_ge' (le_of_lt' hlt_half))
    -- Conclude u n -> 1 from L (t j) -> Llyness 1 1!
    intro ε hε
    let δ := ε * ε / M0
    have hδ : 0 < δ := div_pos' (mul_pos' hε hε) hM0_pos
    rcases hLinf_conv δ hδ with ⟨J, hJ⟩
    refine ⟨t J, fun n hn => ?_⟩
    have hL_near : ∀ r_idx, J ≤ r_idx → absR (u (t r_idx) - 1) < ε ∧ absR (u (t r_idx + 1) - 1) < ε := by
      intro r_idx hr
      have hLlt : L (t r_idx) - Llyness 1 1 < δ := by
        have h1 : L (t r_idx) < Linf + δ := hJ r_idx hr
        rw [hLinf_eq] at h1
        have h2 := add_lt_add_right' h1 (-Llyness 1 1)
        have hR : Llyness 1 1 + δ + -Llyness 1 1 = δ := by rw [add_comm' (Llyness 1 1) δ, add_assoc', add_right_neg', add_zero']
        rw [hR] at h2; exact h2
      have hge := Llyness_ge_min (hu_pos (t r_idx + 1)) (hu_pos (t r_idx))
      have hbr := hbox_of_L (t r_idx) (hInv r_idx).2.1
      have hsq_lt : ∀ z : R, (z - 1) * (z - 1) / M0 < ε * ε / M0 → absR (z - 1) < ε := by
        intro z hz
        have hm := mul_lt_mul_of_pos_right' hz hM0_pos
        rw [div_mul_cancel' (ne_of_gt' hM0_pos), div_mul_cancel' (ne_of_gt' hM0_pos)] at hm
        cases lt_or_ge' (absR (z - 1)) ε with
        | inl h => exact h
        | inr hge =>
          have hsq := le_trans' (mul_le_mul_of_nonneg_right' hge (le_of_lt' hε)) (mul_le_mul_of_nonneg_left' hge (absR_nonneg' _))
          have habs2 : absR (z - 1) * absR (z - 1) = (z - 1) * (z - 1) := by rw [← absR_mul', absR_of_nonneg' (sq_nonneg' _)]
          rw [habs2] at hsq; exact absurd hm (not_lt_of_ge' hsq)
      have h1 : (u (t r_idx) - 1) * (u (t r_idx) - 1) / M0 < δ := by
        have ha := div_le_div_of_nonneg_left' (sq_nonneg' (u (t r_idx) - 1)) (hu_pos (t r_idx)) hbr.2.1
        have hb : (u (t r_idx) - 1) * (u (t r_idx) - 1) / u (t r_idx) ≤
            (u (t r_idx + 1) - 1) * (u (t r_idx + 1) - 1) / u (t r_idx + 1) + (u (t r_idx) - 1) * (u (t r_idx) - 1) / u (t r_idx) := by
          have h := add_le_add_right' (div_nonneg' (sq_nonneg' (u (t r_idx + 1) - 1)) (hu_pos (t r_idx + 1))) ((u (t r_idx) - 1) * (u (t r_idx) - 1) / u (t r_idx))
          rw [zero_add'] at h; exact h
        exact lt_of_le_of_lt' (le_trans' (le_trans' ha hb) hge) hLlt
      have h2 : (u (t r_idx + 1) - 1) * (u (t r_idx + 1) - 1) / M0 < δ := by
        have ha := div_le_div_of_nonneg_left' (sq_nonneg' (u (t r_idx + 1) - 1)) (hu_pos (t r_idx + 1)) hbr.2.2.2
        have hb : (u (t r_idx + 1) - 1) * (u (t r_idx + 1) - 1) / u (t r_idx + 1) ≤
            (u (t r_idx + 1) - 1) * (u (t r_idx + 1) - 1) / u (t r_idx + 1) + (u (t r_idx) - 1) * (u (t r_idx) - 1) / u (t r_idx) := by
          have h := add_le_add_left' (div_nonneg' (sq_nonneg' (u (t r_idx) - 1)) (hu_pos (t r_idx))) ((u (t r_idx + 1) - 1) * (u (t r_idx + 1) - 1) / u (t r_idx + 1))
          rw [add_zero'] at h; exact h
        exact lt_of_le_of_lt' (le_trans' (le_trans' ha hb) hge) hLlt
      exact ⟨hsq_lt _ h1, hsq_lt _ h2⟩
    have hfind : ∀ d : Nat, ∀ k : Nat, t k + d = n → ∃ r_idx, k ≤ r_idx ∧ (n = t r_idx ∨ n = t r_idx + 1) := by
      intro d; induction d using Nat.strongRecOn with
      | ind d ih =>
        intro k hkd
        by_cases hd0 : d = 0
        · exact ⟨k, Nat.le_refl k, Or.inl (by omega)⟩
        · by_cases hd1 : d = 1
          · exact ⟨k, Nat.le_refl k, Or.inr (by omega)⟩
          · rcases ht_step k with ⟨_, h1⟩ | ⟨_, h2⟩
            · rcases ih (d - 1) (by omega) (k + 1) (by omega) with ⟨r_idx, hr1, hr2⟩
              exact ⟨r_idx, by omega, hr2⟩
            · rcases ih (d - 2) (by omega) (k + 1) (by omega) with ⟨r_idx, hr1, hr2⟩
              exact ⟨r_idx, by omega, hr2⟩
    rcases hfind (n - t J) J (by omega) with ⟨r_idx, hrJ, rfl | rfl⟩
    · exact (hL_near r_idx hrJ).1
    · exact (hL_near r_idx hrJ).2
  · -- Case A: finitely many crossings => ∃ J, ∀ j >= J, ¬ isCross (t j) => monotone tail!
    have hex_J : ∃ J : Nat, ∀ j : Nat, J ≤ j → ¬ isCross (t j) :=
      Classical.byContradiction fun h => hinf fun J =>
        Classical.byContradiction fun h1 => h ⟨J, fun j hj hcr => h1 ⟨j, hj, hcr⟩⟩
    rcases hex_J with ⟨J, hJ_nocr⟩
    have ht_lin : ∀ k : Nat, t (J + k) = t J + k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        have h1 : t (J + k + 1) = t (J + k) + 1 := by
          rcases ht_step (J + k) with ⟨_, h⟩ | ⟨hc, _⟩
          · exact h
          · exact absurd hc (hJ_nocr (J + k) (by omega))
        show t (J + k + 1) = t J + (k + 1); omega
    have hnocr_all : ∀ k : Nat, ¬ isCross (t J + k) := by
      intro k; rw [← ht_lin k]; exact hJ_nocr (J + k) (by omega)
    have hGood_all : ∀ k : Nat, Good (t J + k) := by
      intro k; rw [← ht_lin k]; exact (hInv (J + k)).1
    -- Either u (t J + k) is monotonically decreasing >= 1 OR monotonically increasing <= 1!
    have hstart := hGood_all 0
    rcases hstart with hcr | hordA0 | hordB0
    · exact absurd hcr (hnocr_all 0)
    · -- Monotone decreasing >= 1!
      have hdec : ∀ k, 1 ≤ u (t J + k + 1) ∧ u (t J + k + 1) ≤ u (t J + k) := by
        intro k; induction k with
        | zero => exact hordA0
        | succ k ih =>
          have hG := hGood_all (k + 1)
          rcases hG with hcr | hA | hB
          · exact absurd hcr (hnocr_all (k + 1))
          · exact hA
          · -- isOrdB (t J + k + 1): u (t J + k + 1) <= u (t J + k + 2) <= 1, and ih.1 gives 1 <= u (t J + k + 1), so both = 1!
            have hidx : t J + (k + 1) = t J + k + 1 := by omega
            have heq1 : u (t J + (k + 1)) = 1 := le_antisymm' (le_trans' hB.1 hB.2) (by rw [hidx]; exact ih.1)
            have heq2 : u (t J + (k + 1) + 1) = 1 := le_antisymm' hB.2 (by rw [← heq1]; exact hB.1)
            rw [heq2, heq1]; exact ⟨le_refl' 1, le_refl' 1⟩
      let seq : Nat → R := fun k => u (t J + k)
      have hseq_dec : ∀ k, seq (k + 1) ≤ seq k := fun k => (hdec k).2
      have hseq_lb : ∀ k, 1 ≤ seq k := by
        intro k; cases k with
        | zero => exact le_trans' hordA0.1 hordA0.2
        | succ k => exact (hdec k).1
      rcases monotone_dec_converges hseq_dec hseq_lb with ⟨Lim, hLim_lb, h1_le_Lim, hLim_conv⟩
      have hLim_eq1 : Lim = 1 := by
        cases lt_or_ge' 1 Lim with
        | inr hle => exact le_antisymm' hle h1_le_Lim
        | inl h1_lt_Lim =>
          -- Since Lim > 1, normF(Lim, Lim) < Lim, contradicting Lim <= seq (k+2) = normF(seq(k+1), seq k)!
          have hLim_pos : 0 < Lim := lt_trans' zero_lt_one' h1_lt_Lim
          have hD_Lim : 0 < d + e * Lim + Lim := add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hLim_pos))) hLim_pos
          have hgap_Lim : 0 < Lim * (d + e * Lim + Lim) - (a + b * Lim + g * Lim) := by
            have hid : Lim * (d + e * Lim + Lim) - (a + b * Lim + g * Lim) = (Lim - 1) * (a + (e + 1) * Lim) := by
              have hbg : b + g = d + e + 1 - a := by
                have h := congrArg (· - a) heq
                have hL : a + b + g - a = b + g := by rw [add_assoc' a b g, add_comm' a (b + g), sub_def', add_assoc', add_right_neg', add_zero']
                rw [hL] at h; exact h
              have h1 : a + b * Lim + g * Lim = a + (b + g) * Lim := by rw [right_distrib', add_assoc']
              rw [h1, hbg]
              let pL := sSub (sMul pV0 (sAdd (sAdd pV2 (sMul pV3 pV0)) pV0)) (sAdd pV1 (sMul (sSub (sAdd (sAdd pV2 pV3) pC1) pV1) pV0))
              let pR := sMul (sSub pV0 pC1) (sAdd pV1 (sMul (sAdd pV3 pC1) pV0))
              have hchk : sSub pL pR = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := Lim) (x1 := a) (x2 := d) (x3 := e) (x4 := 0) hchk
              simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
            rw [hid]; exact mul_pos' (sub_pos_of_lt' h1_lt_Lim) (add_pos_of_nonneg_of_pos' ha (mul_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hLim_pos))
          let K_bg := b + g + 1
          have hK_bg : 0 < K_bg := add_pos_of_nonneg_of_pos' (add_nonneg' _hb hg) zero_lt_one'
          let δ := (Lim * (d + e * Lim + Lim) - (a + b * Lim + g * Lim)) / K_bg
          have hδ : 0 < δ := div_pos' hgap_Lim hK_bg
          rcases hLim_conv δ hδ with ⟨K, hK⟩
          have h1 : seq (K + 1) < Lim + δ := hK (K + 1) (by omega)
          have h2 : seq K < Lim + δ := hK K (Nat.le_refl K)
          have h3 : Lim ≤ seq (K + 2) := hLim_lb (K + 2)
          have hrecK : seq (K + 2) = normF a b g d e (seq (K + 1)) (seq K) := by
            show u (t J + (K + 2)) = normF a b g d e (u (t J + (K + 1))) (u (t J + K))
            have hi1 : t J + (K + 2) = (t J + K) + 2 := by omega
            have hi2 : t J + (K + 1) = (t J + K) + 1 := by omega
            rw [hi1, hi2]; exact hrec (t J + K)
          rw [hrecK] at h3
          have hD_K : 0 < d + e * seq (K + 1) + seq K :=
            add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' (lt_of_lt_of_le' hLim_pos (hLim_lb (K + 1)))))) (lt_of_lt_of_le' hLim_pos (hLim_lb K))
          have hmul3 := (le_div_iff' hD_K).mp h3
          have hL_ge : Lim * (d + e * Lim + Lim) ≤ Lim * (d + e * seq (K + 1) + seq K) :=
            mul_le_mul_of_nonneg_left' (add_le_add' (add_le_add_left' (mul_le_mul_of_nonneg_left' (hLim_lb (K + 1)) he) d) (hLim_lb K)) (le_of_lt' hLim_pos)
          have hR_lt : a + b * seq (K + 1) + g * seq K < Lim * (d + e * Lim + Lim) := by
            have hb1 : b * seq (K + 1) ≤ b * (Lim + δ) := mul_le_mul_of_nonneg_left' (le_of_lt' h1) _hb
            have hg1 : g * seq K ≤ g * (Lim + δ) := mul_le_mul_of_nonneg_left' (le_of_lt' h2) hg
            have hsum : a + b * seq (K + 1) + g * seq K ≤ a + b * (Lim + δ) + g * (Lim + δ) :=
              add_le_add' (add_le_add_left' hb1 a) hg1
            have hR_eq : a + b * (Lim + δ) + g * (Lim + δ) = (a + b * Lim + g * Lim) + (b + g) * δ := by
              rw [left_distrib' b, left_distrib' g, right_distrib' b g δ]
              let pL := sAdd (sAdd pV0 (sAdd pV1 pV2)) (sAdd pV3 pV4)
              let pR := sAdd (sAdd (sAdd pV0 pV1) pV3) (sAdd pV2 pV4)
              have hchk : sSub pL pR = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b * Lim) (x2 := b * δ) (x3 := g * Lim) (x4 := g * δ) hchk
              simp only [pL, pR, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
            rw [hR_eq] at hsum
            have hlt_bg : (b + g) * δ < K_bg * δ :=
              mul_lt_mul_of_pos_right' (by show b + g < b + g + 1; have h := add_lt_add_left' zero_lt_one' (b + g); rw [add_zero'] at h; exact h) hδ
            have hKδ : K_bg * δ = Lim * (d + e * Lim + Lim) - (a + b * Lim + g * Lim) := by
              rw [mul_comm', div_mul_cancel' (ne_of_gt' hK_bg)]
            rw [hKδ] at hlt_bg
            have hfin := add_lt_add_left' hlt_bg (a + b * Lim + g * Lim)
            have hR2 : a + b * Lim + g * Lim + (Lim * (d + e * Lim + Lim) - (a + b * Lim + g * Lim)) = Lim * (d + e * Lim + Lim) := by
              rw [sub_def', add_comm' (a + b * Lim + g * Lim), add_assoc', add_left_neg', add_zero']
            rw [hR2] at hfin; exact lt_of_le_of_lt' hsum hfin
          exact absurd (le_trans' hL_ge hmul3) (not_le_of_lt' hR_lt)
      intro ε hε
      rcases hLim_conv ε hε with ⟨K, hK⟩
      refine ⟨t J + K, fun n hn => ?_⟩
      have hidx : n = t J + (n - t J) := by omega
      rw [hidx]
      have hge1 : 1 ≤ seq (n - t J) := hseq_lb (n - t J)
      have hlt : seq (n - t J) < 1 + ε := by rw [← hLim_eq1]; exact hK (n - t J) (by omega)
      show absR (seq (n - t J) - 1) < ε
      rw [absR_of_nonneg' (sub_nonneg_of_le' hge1)]
      have h1 := add_lt_add_right' hlt (-1)
      have hR : 1 + ε + -1 = ε := by rw [add_comm' (1 : R) ε, add_assoc', add_right_neg', add_zero']
      rw [hR] at h1; exact h1
    · -- Monotone increasing <= 1!
      have hinc : ∀ k, u (t J + k) ≤ u (t J + k + 1) ∧ u (t J + k + 1) ≤ 1 := by
        intro k; induction k with
        | zero => exact hordB0
        | succ k ih =>
          have hG := hGood_all (k + 1)
          rcases hG with hcr | hA | hB
          · exact absurd hcr (hnocr_all (k + 1))
          · have hidx : t J + (k + 1) = t J + k + 1 := by omega
            have heq1 : u (t J + (k + 1)) = 1 := le_antisymm' (by rw [hidx]; exact ih.2) (le_trans' hA.1 hA.2)
            have heq2 : u (t J + (k + 1) + 1) = 1 := le_antisymm' (by rw [← heq1]; exact hA.2) hA.1
            rw [heq2, heq1]; exact ⟨le_refl' 1, le_refl' 1⟩
          · exact hB
      let seq : Nat → R := fun k => u (t J + k)
      have hseq_inc : ∀ k, seq k ≤ seq (k + 1) := fun k => (hinc k).1
      have hseq_ub : ∀ k, seq k ≤ 1 := by
        intro k; cases k with
        | zero => exact le_trans' hordB0.1 hordB0.2
        | succ k => exact (hinc k).2
      rcases monotone_inc_converges hseq_inc hseq_ub with ⟨Lim, hLim_ub, hLim_le1, hLim_conv⟩
      have hLim_pos : 0 < Lim := lt_of_lt_of_le' (hu_pos (t J)) (hLim_ub 0)
      have hLim_eq1 : Lim = 1 := by
        cases lt_or_ge' Lim 1 with
        | inr hge => exact le_antisymm' hLim_le1 hge
        | inl hLim_lt1 =>
          have hgap_Lim : 0 < (a + b * Lim + g * Lim) - Lim * (d + e * Lim + Lim) := by
            have hid : (a + b * Lim + g * Lim) - Lim * (d + e * Lim + Lim) = (1 - Lim) * (a + (e + 1) * Lim) := by
              have hbg : b + g = d + e + 1 - a := by
                have h := congrArg (· - a) heq
                have hL : a + b + g - a = b + g := by rw [add_assoc' a b g, add_comm' a (b + g), sub_def', add_assoc', add_right_neg', add_zero']
                rw [hL] at h; exact h
              have h1 : a + b * Lim + g * Lim = a + (b + g) * Lim := by rw [right_distrib', add_assoc']
              rw [h1, hbg]
              let pL := sSub (sAdd pV1 (sMul (sSub (sAdd (sAdd pV2 pV3) pC1) pV1) pV0)) (sMul pV0 (sAdd (sAdd pV2 (sMul pV3 pV0)) pV0))
              let pR := sMul (sSub pC1 pV0) (sAdd pV1 (sMul (sAdd pV3 pC1) pV0))
              have hchk : sSub pL pR = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := Lim) (x1 := a) (x2 := d) (x3 := e) (x4 := 0) hchk
              simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
            rw [hid]; exact mul_pos' (sub_pos_of_lt' hLim_lt1) (add_pos_of_nonneg_of_pos' ha (mul_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hLim_pos))
          let K_bg := b + g + 1
          have hK_bg : 0 < K_bg := add_pos_of_nonneg_of_pos' (add_nonneg' _hb hg) zero_lt_one'
          let δ := ((a + b * Lim + g * Lim) - Lim * (d + e * Lim + Lim)) / K_bg
          have hδ : 0 < δ := div_pos' hgap_Lim hK_bg
          rcases hLim_conv δ hδ with ⟨K, hK⟩
          have h1 : Lim - δ < seq (K + 1) := hK (K + 1) (by omega)
          have h2 : Lim - δ < seq K := hK K (Nat.le_refl K)
          have h3 : seq (K + 2) ≤ Lim := hLim_ub (K + 2)
          have hrecK : seq (K + 2) = normF a b g d e (seq (K + 1)) (seq K) := by
            show u (t J + (K + 2)) = normF a b g d e (u (t J + (K + 1))) (u (t J + K))
            have hi1 : t J + (K + 2) = (t J + K) + 2 := by omega
            have hi2 : t J + (K + 1) = (t J + K) + 1 := by omega
            rw [hi1, hi2]; exact hrec (t J + K)
          rw [hrecK] at h3
          have hD_K : 0 < d + e * seq (K + 1) + seq K :=
            add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' (hu_pos _)))) (hu_pos _)
          have hmul3 := (div_le_iff' hD_K).mp h3
          have hR_le : Lim * (d + e * seq (K + 1) + seq K) ≤ Lim * (d + e * Lim + Lim) :=
            mul_le_mul_of_nonneg_left' (add_le_add' (add_le_add_left' (mul_le_mul_of_nonneg_left' (hLim_ub (K + 1)) he) d) (hLim_ub K)) (le_of_lt' hLim_pos)
          have hL_gt : Lim * (d + e * Lim + Lim) < a + b * seq (K + 1) + g * seq K := by
            have hb1 : b * (Lim - δ) ≤ b * seq (K + 1) := mul_le_mul_of_nonneg_left' (le_of_lt' h1) _hb
            have hg1 : g * (Lim - δ) ≤ g * seq K := mul_le_mul_of_nonneg_left' (le_of_lt' h2) hg
            have hsum : a + b * (Lim - δ) + g * (Lim - δ) ≤ a + b * seq (K + 1) + g * seq K :=
              add_le_add' (add_le_add_left' hb1 a) hg1
            have hL_eq : a + b * (Lim - δ) + g * (Lim - δ) = (a + b * Lim + g * Lim) - (b + g) * δ := by
              rw [mul_sub' b, mul_sub' g, right_distrib' b g δ]
              let pL := sAdd (sAdd pV0 (sSub pV1 pV2)) (sSub pV3 pV4)
              let pR := sSub (sAdd (sAdd pV0 pV1) pV3) (sAdd pV2 pV4)
              have hchk : sSub pL pR = [] := rfl
              have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := b * Lim) (x2 := b * δ) (x3 := g * Lim) (x4 := g * δ) hchk
              simp only [pL, pR, eval_sAdd, eval_sSub, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
            rw [hL_eq] at hsum
            have hlt_bg : (b + g) * δ < K_bg * δ :=
              mul_lt_mul_of_pos_right' (by show b + g < b + g + 1; have h := add_lt_add_left' zero_lt_one' (b + g); rw [add_zero'] at h; exact h) hδ
            have hKδ : K_bg * δ = (a + b * Lim + g * Lim) - Lim * (d + e * Lim + Lim) := by
              rw [mul_comm', div_mul_cancel' (ne_of_gt' hK_bg)]
            rw [hKδ] at hlt_bg
            have hneg_lt : -((a + b * Lim + g * Lim) - Lim * (d + e * Lim + Lim)) < -((b + g) * δ) := by
              have h := add_lt_add_right' hlt_bg (-((b + g) * δ) + -((a + b * Lim + g * Lim) - Lim * (d + e * Lim + Lim)))
              have hL' : (b + g) * δ + (-((b + g) * δ) + -((a + b * Lim + g * Lim) - Lim * (d + e * Lim + Lim))) = -((a + b * Lim + g * Lim) - Lim * (d + e * Lim + Lim)) := by
                rw [← add_assoc', add_right_neg', zero_add']
              have hR' : ((a + b * Lim + g * Lim) - Lim * (d + e * Lim + Lim)) + (-((b + g) * δ) + -((a + b * Lim + g * Lim) - Lim * (d + e * Lim + Lim))) = -((b + g) * δ) := by
                rw [add_comm' (-((b + g) * δ)), ← add_assoc', add_right_neg', zero_add']
              rw [hL', hR'] at h; exact h
            have hfin := add_lt_add_left' hneg_lt (a + b * Lim + g * Lim)
            have hL2 : a + b * Lim + g * Lim + -((a + b * Lim + g * Lim) - Lim * (d + e * Lim + Lim)) = Lim * (d + e * Lim + Lim) := by
              rw [sub_def', neg_add', neg_neg', ← add_assoc', add_right_neg', zero_add']
            rw [hL2] at hfin; exact lt_of_lt_of_le' hfin hsum
          exact absurd (le_trans' hmul3 hR_le) (not_le_of_lt' hL_gt)
      intro ε hε
      rcases hLim_conv ε hε with ⟨K, hK⟩
      refine ⟨t J + K, fun n hn => ?_⟩
      have hidx : n = t J + (n - t J) := by omega
      rw [hidx]
      have hle1 : seq (n - t J) ≤ 1 := hseq_ub (n - t J)
      have hgt : 1 - ε < seq (n - t J) := by rw [← hLim_eq1]; exact hK (n - t J) (by omega)
      show absR (seq (n - t J) - 1) < ε
      rw [← absR_neg']
      have hf : -(seq (n - t J) - 1) = 1 - seq (n - t J) := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [hf, absR_of_nonneg' (sub_nonneg_of_le' hle1)]
      have h1 := add_lt_add_right' hgt (ε + -seq (n - t J))
      have hL : 1 - ε + (ε + -seq (n - t J)) = 1 - seq (n - t J) := by
        rw [sub_def', add_assoc' (1 : R) (-ε), ← add_assoc' (-ε) ε, add_left_neg', zero_add', ← sub_def']
      have hR : seq (n - t J) + (ε + -seq (n - t J)) = ε := by
        rw [add_comm' ε, ← add_assoc', add_right_neg', zero_add']
      rw [hL, hR] at h1; exact h1

end Quadrant2Sub2


/-! ==========================================================================
    SECTION 9: Kernel Polynomial Certificates & Main Theorem (Conjecture 4)
    ========================================================================== -/

section MainTheorem

attribute [local instance] Classical.propDecidable

variable {R : Type} [F : RealField R]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem check_up_a : ok4 p_up_a = true := rfl

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem check_up_b : ok4 p_up_b = true := rfl

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem check_dn_a : ok4 p_dn_a = true := rfl

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem check_dn_b : ok4 p_dn_b = true := rfl

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem check_2i : ok4 p_2i = true := rfl

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem check_2ii : ok4 p_2ii = true := rfl

/--
**Conjecture 4 of Ladas, Lugo, and Palladino (2012)** (p. 314, *Sarajevo Journal of
Mathematics*, Vol. 8 (21), No. 2, pp. 311-321):

Assume `α, β, γ, A, B ≥ 0`, `C > 0`, and that an equilibrium point `zbar ≥ 0`
(with well-defined denominator `A + B * zbar + C * zbar > 0`) of the second-order
rational difference equation
  `z (n + 2) = (α + β * z (n + 1) + γ * z n) / (A + B * z (n + 1) + C * z n)`
is locally asymptotically stable (in fact, even merely locally attractive on
positive orbits near `zbar`). Then `zbar` is a global attractor of all positive
solutions of the equation.
-/
theorem conjecture4_ladas_lugo_palladino_2012
    {α β γ A B C zbar : R}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C)
    (hzbar_nn : 0 ≤ zbar)
    (hden_eq : 0 < A + B * zbar + C * zbar)
    (heq_pt : zbar = (α + β * zbar + γ * zbar) / (A + B * zbar + C * zbar))
    (hlas : ∃ δ : R, 0 < δ ∧
      ∀ w : Nat → R,
        0 < w 0 → 0 < w 1 →
        absR (w 0 - zbar) < δ → absR (w 1 - zbar) < δ →
        (∀ n, w (n + 2) = (α + β * w (n + 1) + γ * w n) / (A + B * w (n + 1) + C * w n)) →
        ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (w n - zbar) < ε) :
    ∀ z : Nat → R,
      (∀ n, 0 < z n) →
      (∀ n, z (n + 2) = (α + β * z (n + 1) + γ * z n) / (A + B * z (n + 1) + C * z n)) →
      ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (z n - zbar) < ε := by
  intro z hz_pos hz_rec
  cases lt_or_ge' (0 : R) zbar with
  | inr hzbar_le0 =>
    have hzbar0 : zbar = 0 := le_antisymm' hzbar_le0 hzbar_nn
    rw [hzbar0] at hden_eq heq_pt hlas ⊢
    have hA_pos : 0 < A := by
      rw [mul_zero', mul_zero', add_zero', add_zero'] at hden_eq
      exact hden_eq
    have hα0 : α = 0 := by
      rw [mul_zero', mul_zero', mul_zero', mul_zero', add_zero', add_zero', add_zero', add_zero'] at heq_pt
      have hmul := congrArg (· * A) heq_pt
      change 0 * A = α / A * A at hmul
      rw [zero_mul', div_mul_cancel' (ne_of_gt' hA_pos)] at hmul
      exact hmul.symm
    exact conj4_zero_eq hα0 hβ hγ hA_pos hB hC hlas z hz_pos hz_rec
  | inl hzbar_pos =>
    let Cz := C * zbar
    have hCz : 0 < Cz := mul_pos' hC hzbar_pos
    let Cz2 := Cz * zbar
    have hCz2 : 0 < Cz2 := mul_pos' hCz hzbar_pos
    let a := α / Cz2
    let b := β / Cz
    let g := γ / Cz
    let d := A / Cz
    let e := B / C
    have ha : 0 ≤ a := div_nonneg' hα hCz2
    have hb : 0 ≤ b := div_nonneg' hβ hCz
    have hg : 0 ≤ g := div_nonneg' hγ hCz
    have hd : 0 ≤ d := div_nonneg' hA hCz
    have he : 0 ≤ e := div_nonneg' hB hC
    have hnum_eq : ∀ x y : R, (a + b * x + g * y) * Cz2 = α + β * (zbar * x) + γ * (zbar * y) := by
      intro x y
      rw [right_distrib', right_distrib']
      have h1 : a * Cz2 = α := div_mul_cancel' (ne_of_gt' hCz2)
      have h2 : (b * x) * Cz2 = β * (zbar * x) := by
        show β / Cz * x * (Cz * zbar) = β * (zbar * x)
        have hre : β / Cz * x * (Cz * zbar) = (β / Cz * Cz) * (zbar * x) := by
          let pL := sMul (sMul pV0 pV1) (sMul pV2 pV3)
          let pR := sMul (sMul pV0 pV2) (sMul pV3 pV1)
          have hchk : sSub pL pR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := β / Cz) (x1 := x) (x2 := Cz) (x3 := zbar) (x4 := 0) hchk
          simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
        rw [hre, div_mul_cancel' (ne_of_gt' hCz)]
      have h3 : (g * y) * Cz2 = γ * (zbar * y) := by
        show γ / Cz * y * (Cz * zbar) = γ * (zbar * y)
        have hre : γ / Cz * y * (Cz * zbar) = (γ / Cz * Cz) * (zbar * y) := by
          let pL := sMul (sMul pV0 pV1) (sMul pV2 pV3)
          let pR := sMul (sMul pV0 pV2) (sMul pV3 pV1)
          have hchk : sSub pL pR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := γ / Cz) (x1 := y) (x2 := Cz) (x3 := zbar) (x4 := 0) hchk
          simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
        rw [hre, div_mul_cancel' (ne_of_gt' hCz)]
      rw [h1, h2, h3]
    have hden_eq' : ∀ x y : R, (d + e * x + y) * Cz2 = (A + B * (zbar * x) + C * (zbar * y)) * zbar := by
      intro x y
      rw [right_distrib', right_distrib', right_distrib', right_distrib']
      have h1 : d * Cz2 = A * zbar := by
        show A / Cz * (Cz * zbar) = A * zbar
        rw [← mul_assoc', div_mul_cancel' (ne_of_gt' hCz)]
      have h2 : (e * x) * Cz2 = B * (zbar * x) * zbar := by
        show B / C * x * (C * zbar * zbar) = B * (zbar * x) * zbar
        have hre : B / C * x * (C * zbar * zbar) = (B / C * C) * (zbar * x) * zbar := by
          let pL := sMul (sMul pV0 pV1) (sMul (sMul pV2 pV3) pV3)
          let pR := sMul (sMul (sMul pV0 pV2) (sMul pV3 pV1)) pV3
          have hchk : sSub pL pR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := B / C) (x1 := x) (x2 := C) (x3 := zbar) (x4 := 0) hchk
          simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
        rw [hre, div_mul_cancel' (ne_of_gt' hC)]
      have h3 : y * Cz2 = C * (zbar * y) * zbar := by
        show y * (C * zbar * zbar) = C * (zbar * y) * zbar
        let pL := sMul pV0 (sMul (sMul pV1 pV2) pV2)
        let pR := sMul (sMul pV1 (sMul pV2 pV0)) pV2
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := y) (x1 := C) (x2 := zbar) (x3 := 0) (x4 := 0) hchk
        simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2] at hev; exact hev
      rw [h1, h2, h3]
    have heq : a + b + g = d + e + 1 := by
      have hmul_eq : zbar * (A + B * zbar + C * zbar) = α + β * zbar + γ * zbar := by
        have h := congrArg (· * (A + B * zbar + C * zbar)) heq_pt
        change zbar * (A + B * zbar + C * zbar) = (α + β * zbar + γ * zbar) / (A + B * zbar + C * zbar) * (A + B * zbar + C * zbar) at h
        rw [div_mul_cancel' (ne_of_gt' hden_eq)] at h
        exact h
      have hL : (a + b + g) * Cz2 = α + β * zbar + γ * zbar := by
        have h := hnum_eq 1 1
        rw [mul_one', mul_one', mul_one'] at h
        exact h
      have hR : (d + e + 1) * Cz2 = zbar * (A + B * zbar + C * zbar) := by
        have h := hden_eq' 1 1
        rw [mul_one', mul_one', mul_comm' (A + B * zbar + C * zbar) zbar] at h
        exact h
      have hboth : (a + b + g) * Cz2 = (d + e + 1) * Cz2 := by rw [hL, hR, hmul_eq]
      have hdiv := congrArg (· / Cz2) hboth
      change (a + b + g) * Cz2 / Cz2 = (d + e + 1) * Cz2 / Cz2 at hdiv
      rw [mul_div_cancel_right' (ne_of_gt' hCz2), mul_div_cancel_right' (ne_of_gt' hCz2)] at hdiv
      exact hdiv
    have hscale : ∀ x y : R, 0 < x → 0 < y →
        ((α + β * (zbar * x) + γ * (zbar * y)) / (A + B * (zbar * x) + C * (zbar * y))) / zbar =
          normF a b g d e x y := by
      intro x y hx hy
      unfold normF
      have hD1 : 0 < A + B * (zbar * x) + C * (zbar * y) :=
        add_pos_of_nonneg_of_pos' (add_nonneg' hA (mul_nonneg' hB (le_of_lt' (mul_pos' hzbar_pos hx))))
          (mul_pos' hC (mul_pos' hzbar_pos hy))
      have hD2 : 0 < d + e * x + y :=
        add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hx))) hy
      have hne_tot : (d + e * x + y) * Cz2 ≠ 0 := ne_of_gt' (mul_pos' hD2 hCz2)
      have hmul : ((α + β * (zbar * x) + γ * (zbar * y)) / (A + B * (zbar * x) + C * (zbar * y))) / zbar * ((d + e * x + y) * Cz2) =
          (a + b * x + g * y) / (d + e * x + y) * ((d + e * x + y) * Cz2) := by
        have hL : ((α + β * (zbar * x) + γ * (zbar * y)) / (A + B * (zbar * x) + C * (zbar * y))) / zbar * ((d + e * x + y) * Cz2) =
            α + β * (zbar * x) + γ * (zbar * y) := by
          rw [hden_eq' x y, mul_comm' (A + B * (zbar * x) + C * (zbar * y)) zbar,
              ← mul_assoc', div_mul_cancel' (ne_of_gt' hzbar_pos), div_mul_cancel' (ne_of_gt' hD1)]
        have hR : (a + b * x + g * y) / (d + e * x + y) * ((d + e * x + y) * Cz2) =
            α + β * (zbar * x) + γ * (zbar * y) := by
          rw [← mul_assoc', div_mul_cancel' (ne_of_gt' hD2), hnum_eq x y]
        rw [hL, hR]
      have hdiv := congrArg (· / ((d + e * x + y) * Cz2)) hmul
      change _ * ((d + e * x + y) * Cz2) / ((d + e * x + y) * Cz2) = _ * ((d + e * x + y) * Cz2) / ((d + e * x + y) * Cz2) at hdiv
      rw [mul_div_cancel_right' hne_tot, mul_div_cancel_right' hne_tot] at hdiv
      exact hdiv
    -- Transfer local attractivity to the normalized equation at equilibrium 1
    have hlas_norm : ∃ δ : R, 0 < δ ∧
        ∀ w : Nat → R,
          0 < w 0 → 0 < w 1 →
          absR (w 0 - 1) < δ → absR (w 1 - 1) < δ →
          (∀ n, w (n + 2) = (a + b * w (n + 1) + g * w n) / (d + e * w (n + 1) + w n)) →
          ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (w n - 1) < ε := by
      rcases hlas with ⟨δ, hδ, hδ_att⟩
      refine ⟨δ / zbar, div_pos' hδ hzbar_pos, ?_⟩
      intro w hw0 hw1 h0 h1 hw_rec ε hε
      have hw_pos : ∀ n : Nat, 0 < w n := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          match n with
          | 0 => exact hw0
          | 1 => exact hw1
          | m + 2 =>
            have hm0 : 0 < w m := ih m (by omega)
            have hm1 : 0 < w (m + 1) := ih (m + 1) (by omega)
            rw [hw_rec m]
            have hD : 0 < d + e * w (m + 1) + w m :=
              add_pos_of_nonneg_of_pos' (add_nonneg' hd (mul_nonneg' he (le_of_lt' hm1))) hm0
            have hN : 0 < a + b * w (m + 1) + g * w m := by
              have hsum_pos : 0 < a + b + g := by
                rw [heq]; exact add_pos_of_nonneg_of_pos' (add_nonneg' hd he) zero_lt_one'
              cases lt_or_ge' (0 : R) a with
              | inl ha_pos =>
                exact add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' ha_pos (mul_nonneg' hb (le_of_lt' hm1))) (mul_nonneg' hg (le_of_lt' hm0))
              | inr ha_le0 =>
                cases lt_or_ge' (0 : R) b with
                | inl hb_pos =>
                  exact add_pos_of_pos_of_nonneg' (add_pos_of_nonneg_of_pos' ha (mul_pos' hb_pos hm1)) (mul_nonneg' hg (le_of_lt' hm0))
                | inr hb_le0 =>
                  have hg_pos : 0 < g := by
                    have h0ab : a + b ≤ 0 := by
                      have h := add_le_add' ha_le0 hb_le0; rw [add_zero'] at h; exact h
                    have hle := add_le_add_right' h0ab g
                    rw [zero_add'] at hle
                    exact lt_of_lt_of_le' hsum_pos hle
                  exact add_pos_of_nonneg_of_pos' (add_nonneg' ha (mul_nonneg' hb (le_of_lt' hm1))) (mul_pos' hg_pos hm0)
            exact div_pos' hN hD
      let v : Nat → R := fun n => zbar * w n
      have hv0 : 0 < v 0 := mul_pos' hzbar_pos hw0
      have hv1 : 0 < v 1 := mul_pos' hzbar_pos hw1
      have habs_scale : ∀ x : R, absR (zbar * x - zbar) = zbar * absR (x - 1) := by
        intro x
        have h1 : zbar * x - zbar = zbar * (x - 1) := by rw [mul_sub', mul_one']
        rw [h1, absR_mul', absR_of_nonneg' (le_of_lt' hzbar_pos)]
      have hv0_near : absR (v 0 - zbar) < δ := by
        show absR (zbar * w 0 - zbar) < δ
        rw [habs_scale]
        have hm := mul_lt_mul_of_pos_left' h0 hzbar_pos
        rw [mul_comm' zbar (δ / zbar), div_mul_cancel' (ne_of_gt' hzbar_pos)] at hm
        exact hm
      have hv1_near : absR (v 1 - zbar) < δ := by
        show absR (zbar * w 1 - zbar) < δ
        rw [habs_scale]
        have hm := mul_lt_mul_of_pos_left' h1 hzbar_pos
        rw [mul_comm' zbar (δ / zbar), div_mul_cancel' (ne_of_gt' hzbar_pos)] at hm
        exact hm
      have hv_rec : ∀ n, v (n + 2) = (α + β * v (n + 1) + γ * v n) / (A + B * v (n + 1) + C * v n) := by
        intro n
        show zbar * w (n + 2) = (α + β * (zbar * w (n + 1)) + γ * (zbar * w n)) / (A + B * (zbar * w (n + 1)) + C * (zbar * w n))
        have hs := hscale (w (n + 1)) (w n) (hw_pos (n + 1)) (hw_pos n)
        unfold normF at hs
        rw [← hw_rec n] at hs
        have hmul := congrArg (zbar * ·) hs
        change zbar * (((α + β * (zbar * w (n + 1)) + γ * (zbar * w n)) / (A + B * (zbar * w (n + 1)) + C * (zbar * w n))) / zbar) = zbar * w (n + 2) at hmul
        rw [mul_comm' zbar, div_mul_cancel' (ne_of_gt' hzbar_pos)] at hmul
        exact hmul.symm
      rcases hδ_att v hv0 hv1 hv0_near hv1_near hv_rec (zbar * ε) (mul_pos' hzbar_pos hε) with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have hvn : absR (zbar * w n - zbar) < zbar * ε := hN n hn
      rw [habs_scale] at hvn
      have hdiv := mul_lt_mul_of_pos_left' hvn (div_pos' zero_lt_one' hzbar_pos)
      have hL : (1 / zbar) * (zbar * absR (w n - 1)) = absR (w n - 1) := by
        rw [← mul_assoc', div_mul_cancel' (ne_of_gt' hzbar_pos), one_mul']
      have hR : (1 / zbar) * (zbar * ε) = ε := by
        rw [← mul_assoc', div_mul_cancel' (ne_of_gt' hzbar_pos), one_mul']
      rw [hL, hR] at hdiv
      exact hdiv
    -- Extract algebraic LAS conditions
    have ⟨hdeg, hlas_g⟩ := extract_algebraic_las ha hb hg hd he heq hlas_norm
    -- Normalize the given positive orbit z to u n = z n / zbar
    let u : Nat → R := fun n => z n / zbar
    have hu_pos : ∀ n, 0 < u n := fun n => div_pos' (hz_pos n) hzbar_pos
    have hu_rec : ∀ n, u (n + 2) = normF a b g d e (u (n + 1)) (u n) := by
      intro n
      show z (n + 2) / zbar = normF a b g d e (u (n + 1)) (u n)
      have hs := hscale (u (n + 1)) (u n) (hu_pos (n + 1)) (hu_pos n)
      have hzu : ∀ k, zbar * u k = z k := fun k => by
        show zbar * (z k / zbar) = z k
        rw [mul_comm', div_mul_cancel' (ne_of_gt' hzbar_pos)]
      rw [hzu (n + 1), hzu n, ← hz_rec n] at hs
      exact hs
    -- Four-quadrant convergence of u n -> 1
    have hu_conv : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (u n - 1) < ε := by
      cases lt_or_ge' b e with
      | inl hb_lt_e =>
        cases lt_or_ge' (1 : R) g with
        | inl hg_gt1 =>
          exact quadrant3_converges ha hb hg hd he heq hdeg hlas_g hb_lt_e hg_gt1 hu_pos hu_rec
        | inr hg_le1 =>
          exact quadrant14_converges ha hb hg hd he heq hdeg hlas_g (Or.inl ⟨le_of_lt' hb_lt_e, hg_le1⟩) hu_pos hu_rec
      | inr he_le_b =>
        cases lt_or_ge' g (1 : R) with
        | inr h1_le_g =>
          exact quadrant14_converges ha hb hg hd he heq hdeg hlas_g (Or.inr ⟨he_le_b, h1_le_g⟩) hu_pos hu_rec
        | inl hg_lt1 =>
          cases lt_or_ge' e b with
          | inr hb_le_e =>
            exact quadrant14_converges ha hb hg hd he heq hdeg hlas_g (Or.inl ⟨hb_le_e, le_of_lt' hg_lt1⟩) hu_pos hu_rec
          | inl he_lt_b =>
            cases lt_or_ge' d a with
            | inl hd_lt_a =>
              exact quadrant2_sub1_converges check_2i check_2ii ha hb hg hd he heq hdeg hd_lt_a he_lt_b hg_lt1 hu_pos hu_rec
            | inr ha_le_d =>
              exact quadrant2_sub2_converges check_up_a check_up_b check_dn_a check_dn_b ha hb hg hd he heq hdeg ha_le_d he_lt_b hg_lt1 hu_pos hu_rec
    -- Scale u n -> 1 back to z n -> zbar
    intro ε hε
    rcases hu_conv (ε / zbar) (div_pos' hε hzbar_pos) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hdiff : z n - zbar = zbar * (u n - 1) := by
      show z n - zbar = zbar * (z n / zbar - 1)
      rw [mul_sub', mul_one', mul_comm' zbar (z n / zbar), div_mul_cancel' (ne_of_gt' hzbar_pos)]
    rw [hdiff, absR_mul', absR_of_nonneg' (le_of_lt' hzbar_pos)]
    have hm := mul_lt_mul_of_pos_left' (hN n hn) hzbar_pos
    rw [mul_comm' zbar (ε / zbar), div_mul_cancel' (ne_of_gt' hzbar_pos)] at hm
    exact hm

end MainTheorem

end Conjecture4

#print axioms Conjecture4.conjecture4_ladas_lugo_palladino_2012
