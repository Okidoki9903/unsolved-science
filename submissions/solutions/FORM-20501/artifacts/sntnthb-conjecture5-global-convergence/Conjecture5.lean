/-
  Complete Formal Resolution of Conjecture 5 of Ladas, Lugo, and Palladino (2012)
  ===============================================================================
  Source:
    G. Ladas, G. Lugo, and F. J. Palladino,
    "Open problems and conjectures on rational systems in three dimensions",
    Sarajevo Journal of Mathematics, Vol. 8 (21), No. 2 (2012), pp. 311-321,
    DOI: 10.5644/SJM.08.2.11.

  Conjecture 5 (p. 314):
    For the difference equation
      z_{n+1} = (alpha + beta * z_n) / (A + z_n + C * z_{n-1}),  n = 0, 1, ...,
    assume A >= 0, all other parameters positive, and nonnegative initial
    conditions such that the denominators are never zero. Show that every
    solution of (9) converges.

  This also resolves Special Cases #68 (A = 0) and #141 (A > 0) of
  M. R. S. Kulenovic and G. Ladas (2001).

  Standalone pure Lean 4 (v4.36.0), Init-only (zero external imports),
  zero custom axioms, pure kernel reduction only.
-/

namespace Conjecture5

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

/-! ## Section 2.2: Fast Nested Dense 5-Variable Polynomial Engine (`DensePoly5`) -/

section DensePoly5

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
abbrev P5 := List P4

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
def mul4 : P4 → P4 → P4 := dMul ([] : P3) dIsZeroL add3 mul3
def ok4 : P4 → Bool := dAll ok3

def add5 : P5 → P5 → P5 := dAdd add4
def neg5 : P5 → P5 := dNeg neg4
def sub5 (a b : P5) : P5 := add5 a (neg5 b)
def mul5 : P5 → P5 → P5 := dMul ([] : P4) dIsZeroL add4 mul4
def ok5 : P5 → Bool := dAll ok4

def dC1 : P5 := [[[[[1]]]]]
def dC2 : P5 := [[[[[2]]]]]
def dC6 : P5 := [[[[[6]]]]]
def dV0 : P5 := [[], [[[[1]]]]]
def dV1 : P5 := [[[], [[[1]]]]]
def dV2 : P5 := [[[[], [[1]]]]]
def dV3 : P5 := [[[[[], [1]]]]]
def dV4 : P5 := [[[[[0, 1]]]]]

section DenseSoundness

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
      rw [← mul_assoc' (evA c) x, mul_comm' (evA c) x, mul_assoc' x (evA c)]

theorem evalL_dMul {A : Type} (evA : A → R) (zeroA : A) (isZeroA : A → Bool)
    (addA : A → A → A) (mulA : A → A → A)
    (hz0 : evA zeroA = 0)
    (hz : ∀ a, isZeroA a = true → evA a = 0)
    (hadd : ∀ a b, evA (addA a b) = evA a + evA b)
    (hmul : ∀ a b, evA (mulA a b) = evA a * evA b)
    (x : R) (as bs : List A) :
    evalL evA x (dMul zeroA isZeroA addA mulA as bs) = evalL evA x as * evalL evA x bs := by
  induction as with
  | nil => simp only [dMul, evalL, zero_mul']
  | cons a as ih =>
    simp only [dMul]
    have hshift : evalL evA x (match dMul zeroA isZeroA addA mulA as bs with | [] => [] | _ => zeroA :: dMul zeroA isZeroA addA mulA as bs) =
        x * (evalL evA x as * evalL evA x bs) := by
      cases hr : dMul zeroA isZeroA addA mulA as bs with
      | nil =>
        have h0 : evalL evA x as * evalL evA x bs = 0 := by rw [← ih, hr]; rfl
        rw [h0, mul_zero']; rfl
      | cons r rs =>
        simp only [evalL, hz0, zero_add']
        have h2 : evA r + x * evalL evA x rs = evalL evA x (r :: rs) := rfl
        rw [h2, ← hr, ih]
    cases hza : isZeroA a with
    | true =>
      simp only [ite_true, hshift, evalL, hz a hza, zero_add', mul_assoc']
    | false =>
      simp only [Bool.false_eq_true, ite_false, evalL_dAdd evA addA hadd,
        evalL_dScale evA isZeroA mulA hz hmul, hshift, evalL, right_distrib', mul_assoc']

theorem evalL_dAll {A : Type} (evA : A → R) (okA : A → Bool)
    (hok : ∀ a, okA a = true → 0 ≤ evA a) {x : R} (hx : 0 ≤ x) (as : List A)
    (hall : dAll okA as = true) : 0 ≤ evalL evA x as := by
  induction as with
  | nil => exact le_refl' 0
  | cons a as ih =>
    simp only [dAll, Bool.and_eq_true] at hall
    simp only [evalL]
    have h1 := hok a hall.1
    have h2 := F.mul_nonneg x (evalL evA x as) hx (ih hall.2)
    have hsum := add_le_add' h1 h2
    rw [zero_add'] at hsum
    exact hsum

def eval1 (x4 : R) : P1 → R := evalL ofIntR x4
def eval2 (x3 x4 : R) : P2 → R := evalL (eval1 x4) x3
def eval3 (x2 x3 x4 : R) : P3 → R := evalL (eval2 x3 x4) x2
def eval4 (x1 x2 x3 x4 : R) : P4 → R := evalL (eval3 x2 x3 x4) x1
def eval5 (p : P5) (x0 x1 x2 x3 x4 : R) : R := evalL (eval4 x1 x2 x3 x4) x0 p

theorem evalL_nil_of_dIsZeroL {A : Type} (evA : A → R) (x : R) (as : List A)
    (h : dIsZeroL as = true) : evalL evA x as = 0 := by
  cases as with
  | nil => rfl
  | cons _ _ => cases h

theorem eval1_add1 (x4 : R) (a b : P1) : eval1 x4 (add1 a b) = eval1 x4 a + eval1 x4 b :=
  evalL_dAdd ofIntR Int.add ofIntR_add x4 a b
theorem eval1_neg1 (x4 : R) (a : P1) : eval1 x4 (neg1 a) = -(eval1 x4 a) :=
  evalL_dNeg ofIntR Int.neg ofIntR_neg x4 a
theorem eval1_mul1 (x4 : R) (a b : P1) : eval1 x4 (mul1 a b) = eval1 x4 a * eval1 x4 b :=
  evalL_dMul ofIntR 0 intIsZero Int.add Int.mul rfl
    (fun c hc => by
      cases c with
      | ofNat n => cases n with | zero => rfl | succ _ => cases hc
      | negSucc _ => cases hc)
    ofIntR_add ofIntR_mul x4 a b
theorem eval1_ok1 {x4 : R} (h4 : 0 ≤ x4) (a : P1) (h : ok1 a = true) : 0 ≤ eval1 x4 a :=
  evalL_dAll ofIntR intIsNonneg (fun _ hc => ofIntR_nonneg (int_nonneg_of_isNonneg hc)) h4 a h

theorem eval2_add2 (x3 x4 : R) (a b : P2) : eval2 x3 x4 (add2 a b) = eval2 x3 x4 a + eval2 x3 x4 b :=
  evalL_dAdd (eval1 x4) add1 (eval1_add1 x4) x3 a b
theorem eval2_neg2 (x3 x4 : R) (a : P2) : eval2 x3 x4 (neg2 a) = -(eval2 x3 x4 a) :=
  evalL_dNeg (eval1 x4) neg1 (eval1_neg1 x4) x3 a
theorem eval2_mul2 (x3 x4 : R) (a b : P2) : eval2 x3 x4 (mul2 a b) = eval2 x3 x4 a * eval2 x3 x4 b :=
  evalL_dMul (eval1 x4) [] dIsZeroL add1 mul1 rfl (evalL_nil_of_dIsZeroL ofIntR x4)
    (eval1_add1 x4) (eval1_mul1 x4) x3 a b
theorem eval2_ok2 {x3 x4 : R} (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (a : P2) (h : ok2 a = true) : 0 ≤ eval2 x3 x4 a :=
  evalL_dAll (eval1 x4) ok1 (eval1_ok1 h4) h3 a h

theorem eval3_add3 (x2 x3 x4 : R) (a b : P3) : eval3 x2 x3 x4 (add3 a b) = eval3 x2 x3 x4 a + eval3 x2 x3 x4 b :=
  evalL_dAdd (eval2 x3 x4) add2 (eval2_add2 x3 x4) x2 a b
theorem eval3_neg3 (x2 x3 x4 : R) (a : P3) : eval3 x2 x3 x4 (neg3 a) = -(eval3 x2 x3 x4 a) :=
  evalL_dNeg (eval2 x3 x4) neg2 (eval2_neg2 x3 x4) x2 a
theorem eval3_mul3 (x2 x3 x4 : R) (a b : P3) : eval3 x2 x3 x4 (mul3 a b) = eval3 x2 x3 x4 a * eval3 x2 x3 x4 b :=
  evalL_dMul (eval2 x3 x4) [] dIsZeroL add2 mul2 rfl (evalL_nil_of_dIsZeroL (eval1 x4) x3)
    (eval2_add2 x3 x4) (eval2_mul2 x3 x4) x2 a b
theorem eval3_ok3 {x2 x3 x4 : R} (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (a : P3) (h : ok3 a = true) :
    0 ≤ eval3 x2 x3 x4 a :=
  evalL_dAll (eval2 x3 x4) ok2 (eval2_ok2 h3 h4) h2 a h

theorem eval4_add4 (x1 x2 x3 x4 : R) (a b : P4) :
    eval4 x1 x2 x3 x4 (add4 a b) = eval4 x1 x2 x3 x4 a + eval4 x1 x2 x3 x4 b :=
  evalL_dAdd (eval3 x2 x3 x4) add3 (eval3_add3 x2 x3 x4) x1 a b
theorem eval4_neg4 (x1 x2 x3 x4 : R) (a : P4) :
    eval4 x1 x2 x3 x4 (neg4 a) = -(eval4 x1 x2 x3 x4 a) :=
  evalL_dNeg (eval3 x2 x3 x4) neg3 (eval3_neg3 x2 x3 x4) x1 a
theorem eval4_mul4 (x1 x2 x3 x4 : R) (a b : P4) :
    eval4 x1 x2 x3 x4 (mul4 a b) = eval4 x1 x2 x3 x4 a * eval4 x1 x2 x3 x4 b :=
  evalL_dMul (eval3 x2 x3 x4) [] dIsZeroL add3 mul3 rfl (evalL_nil_of_dIsZeroL (eval2 x3 x4) x2)
    (eval3_add3 x2 x3 x4) (eval3_mul3 x2 x3 x4) x1 a b
theorem eval4_ok4 {x1 x2 x3 x4 : R} (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4)
    (a : P4) (h : ok4 a = true) : 0 ≤ eval4 x1 x2 x3 x4 a :=
  evalL_dAll (eval3 x2 x3 x4) ok3 (eval3_ok3 h2 h3 h4) h1 a h

theorem eval5_add5 (a b : P5) (x0 x1 x2 x3 x4 : R) :
    eval5 (add5 a b) x0 x1 x2 x3 x4 = eval5 a x0 x1 x2 x3 x4 + eval5 b x0 x1 x2 x3 x4 :=
  evalL_dAdd (eval4 x1 x2 x3 x4) add4 (eval4_add4 x1 x2 x3 x4) x0 a b
theorem eval5_neg5 (a : P5) (x0 x1 x2 x3 x4 : R) :
    eval5 (neg5 a) x0 x1 x2 x3 x4 = -(eval5 a x0 x1 x2 x3 x4) :=
  evalL_dNeg (eval4 x1 x2 x3 x4) neg4 (eval4_neg4 x1 x2 x3 x4) x0 a
theorem eval5_sub5 (a b : P5) (x0 x1 x2 x3 x4 : R) :
    eval5 (sub5 a b) x0 x1 x2 x3 x4 = eval5 a x0 x1 x2 x3 x4 - eval5 b x0 x1 x2 x3 x4 := by
  rw [sub5, eval5_add5, eval5_neg5, sub_def']
theorem eval5_mul5 (a b : P5) (x0 x1 x2 x3 x4 : R) :
    eval5 (mul5 a b) x0 x1 x2 x3 x4 = eval5 a x0 x1 x2 x3 x4 * eval5 b x0 x1 x2 x3 x4 :=
  evalL_dMul (eval4 x1 x2 x3 x4) [] dIsZeroL add4 mul4 rfl (evalL_nil_of_dIsZeroL (eval3 x2 x3 x4) x1)
    (eval4_add4 x1 x2 x3 x4) (eval4_mul4 x1 x2 x3 x4) x0 a b
theorem eval5_ok5 (p : P5) {x0 x1 x2 x3 x4 : R}
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4)
    (h : ok5 p = true) : 0 ≤ eval5 p x0 x1 x2 x3 x4 :=
  evalL_dAll (eval4 x1 x2 x3 x4) ok4 (eval4_ok4 h1 h2 h3 h4) h0 p h

theorem eval5_dC1 (x0 x1 x2 x3 x4 : R) : eval5 dC1 x0 x1 x2 x3 x4 = 1 := by
  simp only [dC1, eval5, eval4, eval3, eval2, eval1, evalL, mul_zero', add_zero', ofIntR_one]
theorem eval5_dC2 (x0 x1 x2 x3 x4 : R) : eval5 dC2 x0 x1 x2 x3 x4 = 1 + 1 := by
  simp only [dC2, eval5, eval4, eval3, eval2, eval1, evalL, mul_zero', add_zero']
  show (0 : R) + 1 + 1 = 1 + 1; rw [zero_add']
theorem eval5_dC6 (x0 x1 x2 x3 x4 : R) : eval5 dC6 x0 x1 x2 x3 x4 = ofNatR 6 := by
  simp only [dC6, eval5, eval4, eval3, eval2, eval1, evalL, mul_zero', add_zero']; rfl
theorem eval5_dV0 (x0 x1 x2 x3 x4 : R) : eval5 dV0 x0 x1 x2 x3 x4 = x0 := by
  simp only [dV0, eval5, eval4, eval3, eval2, eval1, evalL, mul_zero', add_zero', zero_add', ofIntR_one, mul_one']
theorem eval5_dV1 (x0 x1 x2 x3 x4 : R) : eval5 dV1 x0 x1 x2 x3 x4 = x1 := by
  simp only [dV1, eval5, eval4, eval3, eval2, eval1, evalL, mul_zero', add_zero', zero_add', ofIntR_one, mul_one']
theorem eval5_dV2 (x0 x1 x2 x3 x4 : R) : eval5 dV2 x0 x1 x2 x3 x4 = x2 := by
  simp only [dV2, eval5, eval4, eval3, eval2, eval1, evalL, mul_zero', add_zero', zero_add', ofIntR_one, mul_one']
theorem eval5_dV3 (x0 x1 x2 x3 x4 : R) : eval5 dV3 x0 x1 x2 x3 x4 = x3 := by
  simp only [dV3, eval5, eval4, eval3, eval2, eval1, evalL, mul_zero', add_zero', zero_add', ofIntR_one, mul_one']
theorem eval5_dV4 (x0 x1 x2 x3 x4 : R) : eval5 dV4 x0 x1 x2 x3 x4 = x4 := by
  simp only [dV4, eval5, eval4, eval3, eval2, eval1, evalL, mul_zero', add_zero', ofIntR_one, mul_one']
  show (0 : R) + x4 = x4; rw [zero_add']

end DenseSoundness
end DensePoly5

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

/-! ## Section 3: Normalized Equation & Case 1 (`b ≤ d + 1`) -/

section Case1

attribute [local instance] Classical.propDecidable

variable {R : Type} [F : RealField R]

def uStep (a b c d x y : R) : R := (a + b * x) / (d + x + c * y)

theorem uStep_pos {a b c d x y : R} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (hx : 0 < x) (hy : 0 < y) : 0 < uStep a b c d x y := by
  unfold uStep
  apply div_pos'
  · exact add_pos' ha (mul_pos' hb hx)
  · exact add_pos' (add_pos_of_nonneg_of_pos' hd hx) (mul_pos' hc hy)

theorem seq_pos {a b c d : R} {u : Nat → R}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (hu0 : 0 < u 0) (hu1 : 0 < u 1)
    (hrec : ∀ n, u (n + 2) = uStep a b c d (u (n + 1)) (u n)) :
    ∀ n, 0 < u n := by
  have hpair : ∀ n, 0 < u n ∧ 0 < u (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨hu0, hu1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec k]
      exact uStep_pos ha hb hc hd ih.2 ih.1
  intro n
  exact (hpair n).1

def mobius (x : R) : R := (x - 1) / (x + 1)

theorem mobius_abs_lt_one {x : R} (hx : 0 < x) : absR (mobius x) < 1 := by
  have hx1 : 0 < x + 1 := add_pos' hx zero_lt_one'
  rw [mobius, absR_div hx1, div_lt_iff' hx1, one_mul', absR_lt_iff]
  constructor
  · apply lt_of_sub_pos'
    have h2 : (x - 1) - -(x + 1) = x + x := by
      rw [sub_def', neg_neg', sub_def', add_assoc', add_comm' (-1 : R) (x + 1),
          add_assoc' x 1 (-1), add_right_neg', add_zero']
    rw [h2]; exact add_pos' hx hx
  · apply lt_of_sub_pos'
    have h2 : (x + 1) - (x - 1) = 1 + 1 := by
      rw [sub_def', sub_def', neg_add', neg_neg', add_assoc' x 1 (-x + 1),
          add_comm' (1 : R) (-x + 1), ← add_assoc' x (-x + 1) 1,
          ← add_assoc' x (-x) 1, add_right_neg', zero_add']
    rw [h2]; exact add_pos' zero_lt_one' zero_lt_one'

theorem mobius_step_eq {a b c d x y : R}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (heq : a + b = d + 1 + c) (hx : 0 < x) (hy : 0 < y) :
    let z := uStep a b c d x y
    mobius z = ((b - 1) * (x + 1) * mobius x - c * (y + 1) * mobius y) /
               ((a + d) + (b + 1) * x + c * y) := by
  intro z
  have hD : 0 < d + x + c * y := add_pos' (add_pos_of_nonneg_of_pos' hd hx) (mul_pos' hc hy)
  have hDne : d + x + c * y ≠ 0 := ne_of_gt' hD
  have hx1 : x + 1 ≠ 0 := ne_of_gt' (add_pos' hx zero_lt_one')
  have hy1 : y + 1 ≠ 0 := ne_of_gt' (add_pos' hy zero_lt_one')
  have hmx : (x + 1) * mobius x = x - 1 := mul_div_cancel' hx1
  have hmy : (y + 1) * mobius y = y - 1 := mul_div_cancel' hy1
  have hnum : z - 1 = ((b - 1) * (x - 1) - c * (y - 1)) / (d + x + c * y) := by
    have h1 : (z - 1) * (d + x + c * y) = (b - 1) * (x - 1) - c * (y - 1) := by
      rw [sub_mul', one_mul']
      have hzD : z * (d + x + c * y) = a + b * x := div_mul_cancel' hDne
      rw [hzD]
      -- (a + b * x) - (d + x + c * y) = (b - 1) * (x - 1) - c * (y - 1)
      -- Use a = (d + 1 + c) - b
      have ha_eq : a = d + 1 + c - b := by
        have h := congrArg (· + -b) heq
        change (a + b) + -b = (d + 1 + c) + -b at h
        rw [add_assoc', add_right_neg', add_zero'] at h
        exact h
      rw [ha_eq]
      -- Verify via polynomial identity in (b, c, d, x, y) using SPoly? Even faster by direct ring algebra!
      -- Expand RHS: (b-1)*(x-1) - c*(y-1) = b*x - b - x + 1 - c*y + c
      -- Expand LHS: (d + 1 + c - b + b*x) - (d + x + c*y)
      have hR : (b - 1) * (x - 1) - c * (y - 1) =
          (b * x + -b + -x + 1) + (-(c * y) + c) := by
        rw [sub_mul', mul_sub', mul_sub', mul_one', one_mul', mul_sub', mul_one']
        simp only [sub_def', neg_add', neg_neg', mul_one']
        rw [← add_assoc' (b * x + -b) (-x) 1]
      have hL : (d + 1 + c - b + b * x) - (d + x + c * y) =
          (b * x + -b + -x + 1) + (-(c * y) + c) := by
        simp only [sub_def', neg_add']
        have hd_cancel : d + 1 + c + -b + b * x + (-d + -x + -(c * y)) =
            (d + -d) + (1 + c + -b + b * x + (-x + -(c * y))) := by
          rw [add_assoc' d 1 c, add_assoc' d (1 + c) (-b), add_assoc' d (1 + c + -b) (b * x),
              add_assoc' d (1 + c + -b + b * x) (-d + -x + -(c * y)),
              add_assoc' (-d) (-x) (-(c * y)),
              add_comm' (1 + c + -b + b * x) (-d + (-x + -(c * y))),
              add_assoc' (-d) (-x + -(c * y)) (1 + c + -b + b * x),
              ← add_assoc' d (-d),
              add_comm' (-x + -(c * y)) (1 + c + -b + b * x)]
        rw [hd_cancel, add_right_neg', zero_add']
        have hr1 : 1 + c + -b + b * x + (-x + -(c * y)) =
            (b * x + -b + -x + 1) + (-(c * y) + c) := by
          rw [add_comm' (1 : R) c, add_assoc' c 1 (-b), add_assoc' c (1 + -b) (b * x),
              add_assoc' c (1 + -b + b * x) (-x + -(c * y)),
              add_comm' c (1 + -b + b * x + (-x + -(c * y))),
              ← add_assoc' (1 + -b + b * x) (-x) (-(c * y)),
              add_assoc' (1 + -b + b * x + -x) (-(c * y)) c]
          have h12 : 1 + -b + b * x + -x = b * x + -b + -x + 1 := by
            rw [add_comm' (1 : R) (-b), add_assoc' (-b) 1 (b * x), add_comm' (1 : R) (b * x),
                ← add_assoc' (-b) (b * x) 1, add_comm' (-b) (b * x),
                add_assoc' (b * x + -b) 1 (-x), add_comm' (1 : R) (-x), ← add_assoc']
          rw [h12]
        exact hr1
      rw [hR, hL]
    have h2 := congrArg (· * F.inv (d + x + c * y)) h1
    change ((z - 1) * (d + x + c * y)) * F.inv (d + x + c * y) =
      ((b - 1) * (x - 1) - c * (y - 1)) / (d + x + c * y) at h2
    rw [mul_assoc', mul_inv_cancel' hDne, mul_one'] at h2
    exact h2
  have hden : z + 1 = ((a + d) + (b + 1) * x + c * y) / (d + x + c * y) := by
    have h1 : (z + 1) * (d + x + c * y) = (a + d) + (b + 1) * x + c * y := by
      have hzD : z * (d + x + c * y) = a + b * x := div_mul_cancel' hDne
      rw [right_distrib', one_mul', hzD, right_distrib', one_mul']
      rw [← add_assoc' (a + b * x) (d + x) (c * y), ← add_assoc' (a + b * x) d x,
          add_assoc' a (b * x) d, add_comm' (b * x) d, ← add_assoc' a d (b * x),
          add_assoc' (a + d) (b * x) x]
    have h2 := congrArg (· * F.inv (d + x + c * y)) h1
    change ((z + 1) * (d + x + c * y)) * F.inv (d + x + c * y) =
      ((a + d) + (b + 1) * x + c * y) / (d + x + c * y) at h2
    rw [mul_assoc', mul_inv_cancel' hDne, mul_one'] at h2
    exact h2
  have hden_pos : 0 < (a + d) + (b + 1) * x + c * y :=
    add_pos' (add_pos' (add_pos_of_pos_of_nonneg' ha hd) (mul_pos' (add_pos' hb zero_lt_one') hx)) (mul_pos' hc hy)
  rw [mobius, hnum, hden, div_div_cancel_right' (ne_of_gt' hden_pos) hDne,
      mul_assoc' (b - 1), hmx, mul_assoc' c, hmy]

theorem case1_coeff_bound {a b c d : R} (heq : a + b = d + 1 + c) (hd : 0 ≤ d) (hbd : b ≤ d + 1) :
    absR (b - 1) + c ≤ a + d := by
  have ha : a = d + 1 + c - b := by
    have h := congrArg (· + -b) heq
    change (a + b) + -b = (d + 1 + c) + -b at h
    rw [add_assoc', add_right_neg', add_zero'] at h; exact h
  cases F.le_total 1 b with
  | inl h1b =>
    rw [absR_of_nonneg (sub_nonneg_of_le' h1b)]
    apply le_of_sub_nonneg'
    rw [ha]
    have hid : (d + 1 + c - b + d) - (b - 1 + c) = (d + 1 - b) + (d + 1 - b) := by
      simp only [sub_def', neg_add', neg_neg']
      -- Cancel c and -c
      have h1 : d + 1 + c + -b + d + (-b + 1 + -c) =
          (c + -c) + (d + 1 + -b + d + (-b + 1)) := by
        rw [add_assoc' (d + 1) c (-b), add_comm' c (-b), ← add_assoc' (d + 1) (-b) c,
            add_assoc' (d + 1 + -b) c d, add_comm' c d, ← add_assoc' (d + 1 + -b) d c,
            add_assoc' (d + 1 + -b + d) c (-b + 1 + -c),
            add_comm' c (-b + 1 + -c), add_assoc' (-b + 1) (-c) c, add_comm' (-c) c,
            ← add_assoc' (d + 1 + -b + d) (-b + 1) (c + -c), add_comm' _ (c + -c)]
      rw [h1, add_right_neg', zero_add']
      rw [add_assoc' (d + 1 + -b) d (-b + 1), add_comm' (-b) (1 : R), ← add_assoc' d 1 (-b)]
    rw [hid]
    exact add_nonneg' (sub_nonneg_of_le' hbd) (sub_nonneg_of_le' hbd)
  | inr hb1 =>
    have hle0 : b - 1 ≤ 0 := by
      have h := add_le_add_right' hb1 (-1 : R)
      rw [add_right_neg'] at h; exact h
    rw [absR_of_nonpos hle0]
    apply le_of_sub_nonneg'
    rw [ha]
    have hid : (d + 1 + c - b + d) - (-(b - 1) + c) = d + d := by
      simp only [sub_def', neg_add', neg_neg']
      -- (d + 1 + c + -b + d) + (b + -1 + -c) = d + d
      have h1 : d + 1 + c + -b + d + (b + -1 + -c) =
          (d + d) + ((1 + -1) + ((c + -c) + (-b + b))) := by
        -- Move d to front
        have s1 : d + 1 + c + -b + d = (d + d) + (1 + c + -b) := by
          rw [add_assoc' d 1 c, add_assoc' d (1 + c) (-b), add_assoc' d (1 + c + -b) d,
              add_comm' (1 + c + -b) d, ← add_assoc' d d]
        rw [s1, add_assoc' (d + d) (1 + c + -b) (b + -1 + -c)]
        congr 1
        rw [add_assoc' (1 + c) (-b) (b + -1 + -c), add_assoc' b (-1) (-c),
            ← add_assoc' (-b) b (-1 + -c), add_comm' (-b + b) (-1 + -c),
            ← add_assoc' (1 + c) (-1 + -c) (-b + b),
            add_assoc' 1 c (-1 + -c), add_comm' (-1) (-c), ← add_assoc' c (-c) (-1),
            add_comm' (c + -c) (-1), ← add_assoc' 1 (-1) (c + -c),
            add_assoc' (1 + -1) (c + -c) (-b + b)]
      rw [h1, add_right_neg', add_right_neg', add_left_neg', zero_add', zero_add', add_zero']
    rw [hid]
    exact add_nonneg' hd hd

theorem case1_x_gap {b : R} (hb : 0 < b) :
    (b + 1) - absR (b - 1) = (1 + 1) * minR b 1 := by
  cases F.le_total b 1 with
  | inl hb1 =>
    have hle0 : b - 1 ≤ 0 := by
      have h := add_le_add_right' hb1 (-1 : R); rw [add_right_neg'] at h; exact h
    rw [absR_of_nonpos hle0]
    have hmin : minR b 1 = b := by unfold minR; exact ite_eq_left hb1
    rw [hmin, right_distrib', one_mul']
    simp only [sub_def', neg_add', neg_neg']
    rw [add_assoc' b 1 (b + -1), add_comm' (1 : R) (b + -1), ← add_assoc' b (b + -1) 1,
        ← add_assoc' b b (-1), add_assoc' (b + b) (-1) 1, add_left_neg', add_zero']
  | inr h1b =>
    rw [absR_of_nonneg (sub_nonneg_of_le' h1b)]
    by_cases heq : b ≤ 1
    · have hmin : minR b 1 = b := by unfold minR; exact ite_eq_left heq
      rw [hmin]
      have hb1 : b = 1 := le_antisymm' heq h1b
      subst hb1; rw [sub_self', sub_zero', mul_one']
    · have hmin : minR b 1 = 1 := by unfold minR; exact ite_eq_right heq
      rw [hmin, mul_one']
      simp only [sub_def', neg_add', neg_neg']
      rw [add_assoc' b 1 (-b + 1), add_comm' (1 : R) (-b + 1), ← add_assoc' b (-b + 1) 1,
          ← add_assoc' b (-b) 1, add_right_neg', zero_add']

theorem case1_mobius_le {a b c d x y : R}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (heq : a + b = d + 1 + c) (hbd : b ≤ d + 1) (hx : 0 < x) (hy : 0 < y) :
    absR (mobius (uStep a b c d x y)) ≤ maxR (absR (mobius x)) (absR (mobius y)) := by
  let M := maxR (absR (mobius x)) (absR (mobius y))
  have hM0 : 0 ≤ M := le_trans' (absR_nonneg _) (le_maxR_left _ _)
  have hD : 0 < (a + d) + (b + 1) * x + c * y :=
    add_pos' (add_pos' (add_pos_of_pos_of_nonneg' ha hd) (mul_pos' (add_pos' hb zero_lt_one') hx)) (mul_pos' hc hy)
  rw [mobius_step_eq ha hb hc hd heq hx hy, absR_div hD, div_le_iff' hD]
  have htri : absR ((b - 1) * (x + 1) * mobius x - c * (y + 1) * mobius y) ≤
      absR (b - 1) * (x + 1) * absR (mobius x) + c * (y + 1) * absR (mobius y) := by
    rw [sub_def']
    have h1 := absR_add_le ((b - 1) * (x + 1) * mobius x) (-(c * (y + 1) * mobius y))
    rw [absR_neg, absR_mul, absR_mul, absR_mul, absR_mul,
        absR_of_nonneg (le_of_lt' (add_pos' hx zero_lt_one')),
        absR_of_nonneg (le_of_lt' hc),
        absR_of_nonneg (le_of_lt' (add_pos' hy zero_lt_one'))] at h1
    exact h1
  have hMbound : absR (b - 1) * (x + 1) * absR (mobius x) + c * (y + 1) * absR (mobius y) ≤
      (absR (b - 1) * (x + 1) + c * (y + 1)) * M := by
    rw [right_distrib']
    apply add_le_add'
    · exact mul_le_mul_of_nonneg_left' (le_maxR_left _ _)
        (mul_nonneg' (absR_nonneg _) (le_of_lt' (add_pos' hx zero_lt_one')))
    · exact mul_le_mul_of_nonneg_left' (le_maxR_right _ _)
        (mul_nonneg' (le_of_lt' hc) (le_of_lt' (add_pos' hy zero_lt_one')))
  have hnum_le_den : absR (b - 1) * (x + 1) + c * (y + 1) ≤ (a + d) + (b + 1) * x + c * y := by
    rw [left_distrib', mul_one', left_distrib', mul_one']
    have h1 : absR (b - 1) * x + absR (b - 1) + (c * y + c) =
        (absR (b - 1) + c) + absR (b - 1) * x + c * y := by
      rw [add_assoc' (absR (b - 1) * x) (absR (b - 1)) (c * y + c),
          add_comm' (c * y) c, ← add_assoc' (absR (b - 1)) c (c * y),
          ← add_assoc' (absR (b - 1) * x) (absR (b - 1) + c) (c * y),
          add_comm' (absR (b - 1) * x) (absR (b - 1) + c)]
    rw [h1]
    apply add_le_add_right'
    apply add_le_add'
    · exact case1_coeff_bound heq hd hbd
    · have hgap := case1_x_gap hb
      have hmin : 0 < (1 + 1) * minR b 1 := mul_pos' (add_pos' zero_lt_one' zero_lt_one') (minR_pos hb zero_lt_one')
      have hle : absR (b - 1) ≤ b + 1 := by
        apply le_of_sub_nonneg'; rw [hgap]; exact le_of_lt' hmin
      exact mul_le_mul_of_nonneg_right' hle (le_of_lt' hx)
  exact le_trans' htri (le_trans' hMbound (by
    rw [mul_comm' M]; exact mul_le_mul_of_nonneg_right' hnum_le_den hM0))

theorem case1_converges {a b c d : R} {u : Nat → R}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (heq : a + b = d + 1 + c) (hbd : b ≤ d + 1)
    (hu0 : 0 < u 0) (hu1 : 0 < u 1)
    (hrec : ∀ n, u (n + 2) = uStep a b c d (u (n + 1)) (u n)) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (u n - 1) < ε := by
  have hpos := seq_pos ha hb hc hd hu0 hu1 hrec
  let M0 := maxR (absR (mobius (u 0))) (absR (mobius (u 1)))
  have hM0_nonneg : 0 ≤ M0 := le_trans' (absR_nonneg _) (le_maxR_left _ _)
  have hM0_lt1 : M0 < 1 := by
    change maxR (absR (mobius (u 0))) (absR (mobius (u 1))) < 1
    unfold maxR
    by_cases h : absR (mobius (u 0)) ≤ absR (mobius (u 1))
    · rw [ite_eq_left h]; exact mobius_abs_lt_one hu1
    · rw [ite_eq_right h]; exact mobius_abs_lt_one hu0
  have hmob_le_M0 : ∀ n, absR (mobius (u n)) ≤ M0 := by
    have hpair : ∀ n, absR (mobius (u n)) ≤ M0 ∧ absR (mobius (u (n + 1))) ≤ M0 := by
      intro n
      induction n with
      | zero => exact ⟨le_maxR_left _ _, le_maxR_right _ _⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [hrec k]
        exact le_trans' (case1_mobius_le ha hb hc hd heq hbd (hpos (k + 1)) (hpos k)) (maxR_le ih.2 ih.1)
    intro n; exact (hpair n).1
  -- Compact box [m, M] for u n
  let m := (1 - M0) / (1 + M0)
  let M := (1 + M0) / (1 - M0)
  have h1m : 0 < 1 - M0 := sub_pos_of_lt' hM0_lt1
  have h1p : 0 < 1 + M0 := add_pos_of_pos_of_nonneg' zero_lt_one' hM0_nonneg
  have hm_pos : 0 < m := div_pos' h1m h1p
  have hM_pos : 0 < M := div_pos' h1p h1m
  have hbox : ∀ n, m ≤ u n ∧ u n ≤ M := by
    intro n
    have hbn := hmob_le_M0 n
    have hup : 0 < u n + 1 := add_pos' (hpos n) zero_lt_one'
    have h1 : -M0 ≤ (u n - 1) / (u n + 1) ∧ (u n - 1) / (u n + 1) ≤ M0 := absR_le_iff.mp hbn
    constructor
    · -- m ≤ u n ↔ (1 - M0) ≤ u n * (1 + M0)
      rw [div_le_iff' h1p]
      have h2 := mul_le_mul_of_nonneg_right' h1.1 (le_of_lt' hup)
      rw [div_mul_cancel' (ne_of_gt' hup), neg_mul', left_distrib', mul_one', neg_add'] at h2
      -- -(M0 * u n) + -M0 ≤ u n - 1  =>  1 - M0 ≤ u n * (1 + M0)
      apply le_of_sub_nonneg'
      have hid : u n * (1 + M0) - (1 - M0) = (u n - 1) - (-(M0 * u n) + -M0) := by
        rw [left_distrib', mul_one', mul_comm' (u n) M0]
        simp only [sub_def', neg_add', neg_neg']
        rw [add_assoc' (u n) (M0 * u n) (-1 + M0), add_comm' (M0 * u n) (-1 + M0),
            add_assoc' (-1 : R) M0 (M0 * u n), add_comm' M0 (M0 * u n),
            ← add_assoc' (u n) (-1) (M0 * u n + M0)]
      rw [hid]; exact sub_nonneg_of_le' h2
    · -- u n ≤ M ↔ u n * (1 - M0) ≤ 1 + M0
      rw [le_div_iff' h1m]
      have h2 := mul_le_mul_of_nonneg_right' h1.2 (le_of_lt' hup)
      rw [div_mul_cancel' (ne_of_gt' hup), left_distrib', mul_one'] at h2
      apply le_of_sub_nonneg'
      have hid : (1 + M0) - u n * (1 - M0) = (M0 * u n + M0) - (u n - 1) := by
        rw [mul_sub', mul_one', mul_comm' (u n) M0]
        simp only [sub_def', neg_add', neg_neg']
        rw [add_assoc' 1 M0 (-u n + M0 * u n), add_comm' (-u n) (M0 * u n),
            ← add_assoc' M0 (M0 * u n) (-u n), add_comm' M0 (M0 * u n),
            add_comm' (1 : R) (M0 * u n + M0 + -u n), add_assoc' (M0 * u n + M0) (-u n) 1]
      rw [hid]; exact sub_nonneg_of_le' h2
  -- Uniform contraction factor θ ∈ (0, 1)
  let gap := (1 + 1) * minR b 1 * m
  let Dmax := (a + d) + (b + 1) * M + c * M
  have hgap_pos : 0 < gap := mul_pos' (mul_pos' (add_pos' zero_lt_one' zero_lt_one') (minR_pos hb zero_lt_one')) hm_pos
  have hDmax_pos : 0 < Dmax :=
    add_pos' (add_pos' (add_pos_of_pos_of_nonneg' ha hd) (mul_pos' (add_pos' hb zero_lt_one') hM_pos)) (mul_pos' hc hM_pos)
  let θ := 1 - gap / Dmax
  have hgap_lt_Dmax : gap < Dmax := by
    have hm_le_M : m ≤ M := le_trans' (hbox 0).1 (hbox 0).2
    have h1 : (1 + 1) * minR b 1 ≤ b + 1 := by
      rw [← case1_x_gap hb]
      apply le_of_sub_nonneg'
      have : (b + 1) - ((b + 1) - absR (b - 1)) = absR (b - 1) := by
        rw [sub_def', sub_def', neg_add', neg_neg', ← add_assoc' (b + 1) (-(b + 1)), add_right_neg', zero_add']
      rw [this]; exact absR_nonneg _
    have h2 : gap ≤ (b + 1) * M := le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hm_pos))
      (mul_le_mul_of_nonneg_left' hm_le_M (le_of_lt' (add_pos' hb zero_lt_one')))
    have h3 : (b + 1) * M < Dmax := by
      have hpos1 : 0 < (a + d) + c * M := add_pos' (add_pos_of_pos_of_nonneg' ha hd) (mul_pos' hc hM_pos)
      have h := add_lt_add_left' hpos1 ((b + 1) * M)
      rw [add_zero'] at h
      have heq' : (b + 1) * M + ((a + d) + c * M) = (a + d) + (b + 1) * M + c * M := by
        rw [← add_assoc', add_comm' ((b + 1) * M) (a + d)]
      rw [heq'] at h; exact h
    exact lt_of_le_of_lt' h2 h3
  have hθ_pos : 0 < θ := sub_pos_of_lt' ((div_lt_iff' hDmax_pos).mpr (by rw [one_mul']; exact hgap_lt_Dmax))
  have hθ_lt1 : θ < 1 := by
    apply lt_of_sub_pos'
    have : 1 - θ = gap / Dmax := by
      change 1 - (1 - gap / Dmax) = gap / Dmax
      simp only [sub_def', neg_add', neg_neg', ← add_assoc', add_right_neg', zero_add']
    rw [this]; exact div_pos' hgap_pos hDmax_pos
  have hstep : ∀ n, absR (mobius (u (n + 2))) ≤ θ * maxR (absR (mobius (u (n + 1)))) (absR (mobius (u n))) := by
    intro n
    let x := u (n + 1)
    let y := u n
    let Mn := maxR (absR (mobius x)) (absR (mobius y))
    have hMn0 : 0 ≤ Mn := le_trans' (absR_nonneg _) (le_maxR_left _ _)
    have hx := hpos (n + 1)
    have hy := hpos n
    have hD : 0 < (a + d) + (b + 1) * x + c * y :=
      add_pos' (add_pos' (add_pos_of_pos_of_nonneg' ha hd) (mul_pos' (add_pos' hb zero_lt_one') hx)) (mul_pos' hc hy)
    have hD_le : (a + d) + (b + 1) * x + c * y ≤ Dmax := by
      apply add_le_add'
      · apply add_le_add_left'
        exact mul_le_mul_of_nonneg_left' (hbox (n + 1)).2 (le_of_lt' (add_pos' hb zero_lt_one'))
      · exact mul_le_mul_of_nonneg_left' (hbox n).2 (le_of_lt' hc)
    rw [hrec n, mobius_step_eq ha hb hc hd heq hx hy, absR_div hD, div_le_iff' hD]
    have htri : absR ((b - 1) * (x + 1) * mobius x - c * (y + 1) * mobius y) ≤
        (absR (b - 1) * (x + 1) + c * (y + 1)) * Mn := by
      rw [sub_def', right_distrib']
      have h1 := absR_add_le ((b - 1) * (x + 1) * mobius x) (-(c * (y + 1) * mobius y))
      rw [absR_neg, absR_mul, absR_mul, absR_mul, absR_mul,
          absR_of_nonneg (le_of_lt' (add_pos' hx zero_lt_one')),
          absR_of_nonneg (le_of_lt' hc),
          absR_of_nonneg (le_of_lt' (add_pos' hy zero_lt_one'))] at h1
      exact le_trans' h1 (add_le_add'
        (mul_le_mul_of_nonneg_left' (le_maxR_left _ _) (mul_nonneg' (absR_nonneg _) (le_of_lt' (add_pos' hx zero_lt_one'))))
        (mul_le_mul_of_nonneg_left' (le_maxR_right _ _) (mul_nonneg' (le_of_lt' hc) (le_of_lt' (add_pos' hy zero_lt_one')))))
    have hnum_gap : absR (b - 1) * (x + 1) + c * (y + 1) ≤ ((a + d) + (b + 1) * x + c * y) - gap := by
      apply le_of_sub_nonneg'
      have h1 : ((a + d) + (b + 1) * x + c * y - gap) - (absR (b - 1) * (x + 1) + c * (y + 1)) =
          ((a + d) - (absR (b - 1) + c)) + (((b + 1) - absR (b - 1)) * x - gap) := by
        have hgen (P Q S T G U : R) :
            (P + Q + S - G) - (T + U + (S + c)) = (P - (U + c)) + ((Q - T) - G) := by
          have hsub_add (A B C D : R) : (A + B) - (C + D) = (A - C) + (B - D) := by
            simp only [sub_def', neg_add']
            rw [add_assoc' A B (-C + -D), ← add_assoc' B (-C) (-D), add_comm' B (-C),
                add_assoc' (-C) B (-D), ← add_assoc' A (-C)]
          have h1 : P + Q + S - G = S + (P + Q - G) := by
            rw [sub_def', sub_def', add_comm' (P + Q) S, add_assoc' S (P + Q) (-G)]
          have h2 : T + U + (S + c) = S + (T + U + c) := by
            rw [add_comm' S c, ← add_assoc' (T + U) c S, add_comm' (T + U + c) S]
          rw [h1, h2, hsub_add, sub_self', zero_add']
          have h3 : P + Q - G = P + (Q - G) := by rw [sub_def', sub_def', add_assoc']
          have h4 : T + U + c = (U + c) + T := by
            rw [add_comm' T U, add_assoc' U T c, add_comm' T c, ← add_assoc']
          rw [h3, h4, hsub_add]
          congr 1
          rw [sub_def', sub_def', sub_def', sub_def', add_assoc' Q (-G) (-T), add_comm' (-G) (-T),
              ← add_assoc']
        rw [left_distrib', mul_one', left_distrib', mul_one', sub_mul']
        exact hgen (a + d) ((b + 1) * x) (c * y) (absR (b - 1) * x) gap (absR (b - 1))
      rw [h1]
      apply add_nonneg'
      · exact sub_nonneg_of_le' (case1_coeff_bound heq hd hbd)
      · rw [case1_x_gap hb]
        exact sub_nonneg_of_le' (mul_le_mul_of_nonneg_left' (hbox (n + 1)).1
          (le_of_lt' (mul_pos' (add_pos' zero_lt_one' zero_lt_one') (minR_pos hb zero_lt_one'))))
    have hD_theta : ((a + d) + (b + 1) * x + c * y) - gap ≤ θ * ((a + d) + (b + 1) * x + c * y) := by
      change ((a + d) + (b + 1) * x + c * y) - gap ≤ (1 - gap / Dmax) * ((a + d) + (b + 1) * x + c * y)
      rw [sub_mul', one_mul']
      apply le_of_sub_nonneg'
      have hsub_id (D E : R) : (D - E) - (D - gap) = gap - E := by
        rw [sub_def', sub_def', sub_def', neg_add', neg_neg',
            add_assoc' D (-E) (-D + gap), add_comm' (-E) (-D + gap),
            add_assoc' (-D) gap (-E), ← add_assoc' D (-D) (gap + -E),
            add_right_neg', zero_add', ← sub_def']
      rw [hsub_id]
      apply sub_nonneg_of_le'
      have h1 := mul_le_mul_of_nonneg_left' hD_le (le_of_lt' (div_pos' hgap_pos hDmax_pos))
      rw [div_mul_cancel' (ne_of_gt' hDmax_pos)] at h1
      exact h1
    have hfin := le_trans' htri (mul_le_mul_of_nonneg_right' (le_trans' hnum_gap hD_theta) hMn0)
    rw [mul_assoc' θ ((a + d) + (b + 1) * x + c * y) Mn,
        mul_comm' ((a + d) + (b + 1) * x + c * y) Mn,
        ← mul_assoc' θ Mn ((a + d) + (b + 1) * x + c * y)] at hfin
    exact hfin
  -- Geometric decay by 2-step induction
  have hdecay : ∀ k, maxR (absR (mobius (u (2 * k)))) (absR (mobius (u (2 * k + 1)))) ≤ powR θ k * M0 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, powR, one_mul']
      exact le_refl' M0
    | succ j ih =>
      have h2j2 : 2 * (j + 1) = 2 * j + 2 := by omega
      have h2j3 : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by omega
      rw [h2j3, h2j2, powR]
      have hA : absR (mobius (u (2 * j + 2))) ≤ θ * (powR θ j * M0) := by
        have h1 := hstep (2 * j)
        have h2 : maxR (absR (mobius (u (2 * j + 1)))) (absR (mobius (u (2 * j)))) ≤ powR θ j * M0 :=
          maxR_le (le_trans' (le_maxR_right _ _) ih) (le_trans' (le_maxR_left _ _) ih)
        exact le_trans' h1 (mul_le_mul_of_nonneg_left' h2 (le_of_lt' hθ_pos))
      have hB : absR (mobius (u (2 * j + 1 + 2))) ≤ θ * (powR θ j * M0) := by
        have h1 := hstep (2 * j + 1)
        have hA_le : absR (mobius (u (2 * j + 2))) ≤ powR θ j * M0 :=
          le_trans' hA (by
            have h := mul_le_mul_of_nonneg_right' (le_of_lt' hθ_lt1) (mul_nonneg' (powR_nonneg (le_of_lt' hθ_pos) j) hM0_nonneg)
            rw [one_mul'] at h; exact h)
        have h2 : maxR (absR (mobius (u (2 * j + 2)))) (absR (mobius (u (2 * j + 1)))) ≤ powR θ j * M0 :=
          maxR_le hA_le (le_trans' (le_maxR_right _ _) ih)
        exact le_trans' h1 (mul_le_mul_of_nonneg_left' h2 (le_of_lt' hθ_pos))
      have hcomm : θ * (powR θ j * M0) = powR θ j * θ * M0 := by
        rw [← mul_assoc', mul_comm' θ (powR θ j)]
      rw [hcomm] at hA hB
      exact maxR_le hA hB
  -- Conclude convergence u n → 1
  intro ε hε
  have hM1 : 0 < M + 1 := add_pos' hM_pos zero_lt_one'
  have hδ : 0 < ε / ((M + 1) * (M0 + 1)) := div_pos' hε (mul_pos' hM1 (add_pos_of_nonneg_of_pos' hM0_nonneg zero_lt_one'))
  rcases archimedean_geom' hθ_pos hθ_lt1 (ε / ((M + 1) * (M0 + 1))) hδ with ⟨K, hK⟩
  refine ⟨2 * K, ?_⟩
  intro n hn
  have hkn : K ≤ n / 2 := by omega
  have hmob_n : absR (mobius (u n)) ≤ powR θ (n / 2) * M0 := by
    let q := n / 2
    have hdk := hdecay q
    have hmod : n = 2 * q ∨ n = 2 * q + 1 := by omega
    cases hmod with
    | inl hev =>
      have hq : 2 * q / 2 = q := by omega
      rw [hev, hq]; exact le_trans' (le_maxR_left _ _) hdk
    | inr hodd =>
      have hq : (2 * q + 1) / 2 = q := by omega
      rw [hodd, hq]; exact le_trans' (le_maxR_right _ _) hdk
  have hpow_le : powR θ (n / 2) ≤ powR θ K := powR_le_powR_of_le' (le_of_lt' hθ_pos) (le_of_lt' hθ_lt1) hkn
  have hmob_lt : absR (mobius (u n)) < ε / (M + 1) := by
    have h1 : absR (mobius (u n)) ≤ powR θ K * M0 :=
      le_trans' hmob_n (mul_le_mul_of_nonneg_right' hpow_le hM0_nonneg)
    have h2 : powR θ K * M0 < (ε / ((M + 1) * (M0 + 1))) * (M0 + 1) := by
      have hM0_lt : M0 < M0 + 1 := by
        have h := add_lt_add_left' zero_lt_one' M0; rw [add_zero'] at h; exact h
      exact lt_of_le_of_lt'
        (mul_le_mul_of_nonneg_right' (le_of_lt' hK) hM0_nonneg)
        (mul_lt_mul_of_pos_left' hM0_lt hδ)
    have h3 : (ε / ((M + 1) * (M0 + 1))) * (M0 + 1) = ε / (M + 1) := by
      have hne1 := ne_of_gt' hM1
      have hne2 := ne_of_gt' (add_pos_of_nonneg_of_pos' hM0_nonneg zero_lt_one')
      have hmul : ((ε / ((M + 1) * (M0 + 1))) * (M0 + 1)) * (M + 1) = ε := by
        rw [mul_assoc', mul_comm' (M0 + 1) (M + 1), div_mul_cancel' (by
          intro h0
          have h := mul_pos' hM1 (add_pos_of_nonneg_of_pos' hM0_nonneg zero_lt_one')
          exact ne_of_gt' h h0)]
      have h4 := congrArg (· * F.inv (M + 1)) hmul
      change (((ε / ((M + 1) * (M0 + 1))) * (M0 + 1)) * (M + 1)) * F.inv (M + 1) = ε / (M + 1) at h4
      rw [mul_assoc', mul_inv_cancel' hne1, mul_one'] at h4
      exact h4
    rw [h3] at h2
    exact lt_of_le_of_lt' h1 h2
  have hun1 : u n - 1 = (u n + 1) * mobius (u n) := (mul_div_cancel' (ne_of_gt' (add_pos' (hpos n) zero_lt_one'))).symm
  rw [hun1, absR_mul, absR_of_nonneg (le_of_lt' (add_pos' (hpos n) zero_lt_one'))]
  have hle_M1 : u n + 1 ≤ M + 1 := add_le_add_right' (hbox n).2 1
  have h4 : (u n + 1) * absR (mobius (u n)) < (M + 1) * (ε / (M + 1)) :=
    lt_of_le_of_lt' (mul_le_mul_of_nonneg_right' hle_M1 (absR_nonneg _))
      (mul_lt_mul_of_pos_left' hmob_lt hM1)
  rw [mul_div_cancel' (ne_of_gt' hM1)] at h4
  exact h4

end Case1

/-! ## Section 4: Case 2 (`b > 1` and `a > d`) — 2-Step Lyness Lyapunov Function -/

section Case2

attribute [local instance] Classical.propDecidable

variable {R : Type} [F : RealField R]

def Vlyness (r s x y : R) : R := (x + r) * (y + r) * (s + x + y) / (x * y)

theorem Vlyness_diff_ge {r s x y : R} (hr0 : 0 < r) (hr1 : r < 1)
    (hs : s = (1 - r) / r) (hx : 0 < x) (hy : 0 < y) :
    let V0 := Vlyness r s 1 1
    (1 - r + r * r) * ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y) ≤ Vlyness r s x y - V0 := by
  intro V0
  have hxy : 0 < x * y := mul_pos' hx hy
  have hrxy : 0 < r * (x * y) := mul_pos' hr0 hxy
  have h1mr : 0 < 1 - r := sub_pos_of_lt' hr1
  -- Exact polynomial identity: r * x * y * (V(x,y) - V(1,1)) =
  --   r * (1 - r + r^2) * (y*(x-1)^2 + x*(y-1)^2) + r^2*(x-y)^2 + r^2*(1-r)*(x^2*y + x*y^2 + 1 - 3*x*y)
  have hpoly :
      (x + r) * (y + r) * (1 - r + r * x + r * y) -
      (1 + r) * (1 + r) * (1 + r) * (x * y) =
      r * (1 - r + r * r) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))) +
      r * r * ((x - y) * (x - y)) +
      r * r * (1 - r) * (x * x * y + x * y * y + 1 - (1 + 1 + 1) * (x * y)) := by
    let pL := sSub
      (sMul (sMul (sAdd pV1 pV0) (sAdd pV2 pV0)) (sAdd (sAdd (sSub pC1 pV0) (sMul pV0 pV1)) (sMul pV0 pV2)))
      (sMul (sMul (sMul (sAdd pC1 pV0) (sAdd pC1 pV0)) (sAdd pC1 pV0)) (sMul pV1 pV2))
    let pR := sAdd
      (sAdd
        (sMul (sMul pV0 (sAdd (sSub pC1 pV0) (sMul pV0 pV0)))
          (sAdd (sMul pV2 (sMul (sSub pV1 pC1) (sSub pV1 pC1))) (sMul pV1 (sMul (sSub pV2 pC1) (sSub pV2 pC1)))))
        (sMul (sMul pV0 pV0) (sMul (sSub pV1 pV2) (sSub pV1 pV2))))
      (sMul (sMul (sMul pV0 pV0) (sSub pC1 pV0))
        (sSub (sAdd (sAdd (sMul (sMul pV1 pV1) pV2) (sMul (sMul pV1 pV2) pV2)) pC1) (sMul pC3 (sMul pV1 pV2))))
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := r) (x1 := x) (x2 := y) (x3 := 0) (x4 := 0) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC3, eval_pV0, eval_pV1, eval_pV2] at hev
    exact hev
  -- Connect LHS of hpoly to r * (x * y) * (Vlyness r s x y - V0)
  have hLHS : r * (x * y) * (Vlyness r s x y - V0) =
      (x + r) * (y + r) * (1 - r + r * x + r * y) - (1 + r) * (1 + r) * (1 + r) * (x * y) := by
    rw [mul_sub']
    have ht1 : r * (x * y) * Vlyness r s x y = (x + r) * (y + r) * (1 - r + r * x + r * y) := by
      unfold Vlyness
      have hsr : r * (s + x + y) = 1 - r + r * x + r * y := by
        rw [left_distrib', left_distrib', hs, mul_div_cancel' (ne_of_gt' hr0)]
      rw [mul_assoc', mul_div_cancel' (ne_of_gt' hxy), mul_comm' r, mul_assoc',
          mul_comm' (s + x + y) r, hsr]
    have ht2 : r * (x * y) * V0 = (1 + r) * (1 + r) * (1 + r) * (x * y) := by
      change r * (x * y) * ((1 + r) * (1 + r) * (s + 1 + 1) / (1 * 1)) = _
      have hdiv1 (t : R) : t / (1 * 1) = t := by
        rw [one_mul']
        change t * F.inv 1 = t
        have hinv1 : F.inv (1 : R) = 1 := by
          have h := mul_inv_cancel' (ne_of_gt' (zero_lt_one' (R := R)))
          rw [one_mul'] at h; exact h
        rw [hinv1, mul_one']
      rw [hdiv1]
      have hs2 : r * (s + 1 + 1) = 1 + r := by
        rw [left_distrib', left_distrib', mul_one', hs, mul_div_cancel' (ne_of_gt' hr0),
            sub_def', add_assoc' (1 : R) (-r) r, add_left_neg', add_zero']
      rw [mul_comm' r (x * y), mul_assoc' (x * y) r, mul_comm' r ((1 + r) * (1 + r) * (s + 1 + 1)),
          mul_assoc' ((1 + r) * (1 + r)) (s + 1 + 1) r, mul_comm' (s + 1 + 1) r, hs2, mul_comm' (x * y)]
    rw [ht1, ht2]
  -- Nonnegativity of the two extra terms
  have ham : 0 ≤ x * x * y + x * y * y + 1 - (1 + 1 + 1) * (x * y) := by
    have h3 := am_gm_three' hx hy
    have hmul := mul_le_mul_of_nonneg_right' h3 (le_of_lt' hxy)
    have hRmul : (x + y + 1 / (x * y)) * (x * y) = x * x * y + x * y * y + 1 := by
      rw [right_distrib', right_distrib', div_mul_cancel' (ne_of_gt' hxy),
          ← mul_assoc' x x y, mul_comm' y (x * y)]
    rw [hRmul] at hmul
    exact sub_nonneg_of_le' hmul
  have hextra : 0 ≤ r * r * ((x - y) * (x - y)) +
      r * r * (1 - r) * (x * x * y + x * y * y + 1 - (1 + 1 + 1) * (x * y)) :=
    add_nonneg' (mul_nonneg' (sq_nonneg' r) (sq_nonneg' (x - y)))
      (mul_nonneg' (mul_nonneg' (sq_nonneg' r) (le_of_lt' h1mr)) ham)
  have hge : r * (1 - r + r * r) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))) ≤
      r * (x * y) * (Vlyness r s x y - V0) := by
    rw [hLHS, hpoly]
    apply le_of_sub_nonneg'
    have hsub : ∀ P Q : R, (P + Q) - P = Q := fun P Q => by
      rw [add_comm' P Q, sub_def', add_assoc', add_right_neg', add_zero']
    rw [add_assoc', hsub]
    exact hextra
  -- Divide by r * (x * y) > 0
  have hRHS_eq : r * (1 - r + r * r) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))) =
      r * (x * y) * ((1 - r + r * r) * ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y)) := by
    have h1 : (x * y) * ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y) =
        y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1)) := by
      rw [left_distrib' (x * y)]
      have t1 : x * y * ((x - 1) * (x - 1) / x) = y * ((x - 1) * (x - 1)) := by
        rw [mul_comm' x y, mul_assoc', mul_div_cancel' (ne_of_gt' hx)]
      have t2 : x * y * ((y - 1) * (y - 1) / y) = x * ((y - 1) * (y - 1)) := by
        rw [mul_assoc', mul_div_cancel' (ne_of_gt' hy)]
      rw [t1, t2]
    rw [← mul_assoc' (r * (x * y)) (1 - r + r * r), mul_assoc' r (x * y) (1 - r + r * r),
        mul_comm' (x * y) (1 - r + r * r), ← mul_assoc' r (1 - r + r * r) (x * y),
        mul_assoc' (r * (1 - r + r * r)) (x * y), h1]
  rw [hRHS_eq] at hge
  have hfin := mul_le_mul_of_nonneg_left' hge (le_of_lt' (inv_pos' hrxy))
  rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hrxy), one_mul',
      ← mul_assoc', inv_mul_cancel' (ne_of_gt' hrxy), one_mul'] at hfin
  exact hfin

theorem one_sub_r_add_sq_ge {r : R} : (1 + 1 + 1 : R) / (1 + 1 + 1 + 1) ≤ 1 - r + r * r := by
  have h4 : (0 : R) < 1 + 1 + 1 + 1 :=
    add_pos' (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one') zero_lt_one'
  rw [div_le_iff' h4]
  apply le_of_sub_nonneg'
  have hid : (1 - r + r * r) * (1 + 1 + 1 + 1) - (1 + 1 + 1) = ((1 + 1) * r - 1) * ((1 + 1) * r - 1) := by
    let pL := sSub (sMul (sAdd (sSub pC1 pV0) (sMul pV0 pV0)) pC4) pC3
    let pR := sMul (sSub (sMul pC2 pV0) pC1) (sSub (sMul pC2 pV0) pC1)
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := r) (x1 := 0) (x2 := 0) (x3 := 0) (x4 := 0) hchk
    have hc4 : evalP pC4 r (0 : R) 0 0 0 = 1 + 1 + 1 + 1 := by
      simp only [pC4, evalP, evalMon, powR, mul_one', add_zero']
      show (0 : R) + 1 + 1 + 1 + 1 = 1 + 1 + 1 + 1; rw [zero_add']
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC2, eval_pC3, hc4, eval_pV0] at hev
    exact hev
  rw [hid]
  exact sq_nonneg' _

theorem Vlyness_coercive {r s x y K : R} (hr : 0 < r) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (hK : Vlyness r s x y ≤ K) :
    r * r * s / (K * K) ≤ x ∧ x ≤ K ∧ r * r * s / (K * K) ≤ y ∧ y ≤ K := by
  have hxy : 0 < x * y := mul_pos' hx hy
  have hV_gt_x : x ≤ Vlyness r s x y := by
    unfold Vlyness
    rw [le_div_iff' hxy]
    have h1 : x ≤ x + r := by
      have h := add_le_add_left' (le_of_lt' hr) x; rw [add_zero'] at h; exact h
    have h2 : y ≤ y + r := by
      have h := add_le_add_left' (le_of_lt' hr) y; rw [add_zero'] at h; exact h
    have h3 : x ≤ s + x + y := by
      have h := add_le_add' (add_le_add_right' (le_of_lt' hs) x) (le_of_lt' hy)
      rw [zero_add', add_zero'] at h; exact h
    have h12 : x * y ≤ (x + r) * (y + r) :=
      le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hy))
        (mul_le_mul_of_nonneg_left' h2 (le_of_lt' (add_pos' hx hr)))
    have h123 := le_trans' (mul_le_mul_of_nonneg_right' h12 (le_of_lt' hx))
      (mul_le_mul_of_nonneg_left' h3 (le_of_lt' (mul_pos' (add_pos' hx hr) (add_pos' hy hr))))
    rw [mul_comm' (x * y) x] at h123
    exact h123
  have hV_gt_y : y ≤ Vlyness r s x y := by
    unfold Vlyness
    rw [le_div_iff' hxy]
    have h1 : x ≤ x + r := by
      have h := add_le_add_left' (le_of_lt' hr) x; rw [add_zero'] at h; exact h
    have h2 : y ≤ y + r := by
      have h := add_le_add_left' (le_of_lt' hr) y; rw [add_zero'] at h; exact h
    have h3 : y ≤ s + x + y := by
      have h := add_le_add_right' (le_of_lt' (add_pos' hs hx)) y
      rw [zero_add'] at h; exact h
    have h12 : x * y ≤ (x + r) * (y + r) :=
      le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hy))
        (mul_le_mul_of_nonneg_left' h2 (le_of_lt' (add_pos' hx hr)))
    have h123 := le_trans' (mul_le_mul_of_nonneg_right' h12 (le_of_lt' hy))
      (mul_le_mul_of_nonneg_left' h3 (le_of_lt' (mul_pos' (add_pos' hx hr) (add_pos' hy hr))))
    rw [mul_comm' (x * y) y] at h123
    exact h123
  have hxK : x ≤ K := le_trans' hV_gt_x hK
  have hyK : y ≤ K := le_trans' hV_gt_y hK
  have hKpos : 0 < K := lt_of_lt_of_le' hx hxK
  have hV_gt_inv : r * r * s / (x * y) ≤ Vlyness r s x y := by
    unfold Vlyness
    apply div_le_div_of_nonneg_right' _ hxy
    have h1 : r ≤ x + r := by have h := add_le_add_right' (le_of_lt' hx) r; rw [zero_add'] at h; exact h
    have h2 : r ≤ y + r := by have h := add_le_add_right' (le_of_lt' hy) r; rw [zero_add'] at h; exact h
    have h3 : s ≤ s + x + y := by
      have h := add_le_add_left' (le_of_lt' (add_pos' hx hy)) s
      rw [add_zero', ← add_assoc'] at h; exact h
    have h12 : r * r ≤ (x + r) * (y + r) :=
      le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hr))
        (mul_le_mul_of_nonneg_left' h2 (le_of_lt' (add_pos' hx hr)))
    exact le_trans' (mul_le_mul_of_nonneg_right' h12 (le_of_lt' hs))
      (mul_le_mul_of_nonneg_left' h3 (le_of_lt' (mul_pos' (add_pos' hx hr) (add_pos' hy hr))))
  have hrrs : r * r * s ≤ K * (x * y) := (div_le_iff' hxy).mp (le_trans' hV_gt_inv hK)
  have hxlb : r * r * s / (K * K) ≤ x := by
    rw [div_le_iff' (mul_pos' hKpos hKpos)]
    have h1 : K * (x * y) ≤ K * (x * K) :=
      mul_le_mul_of_nonneg_left' (mul_le_mul_of_nonneg_left' hyK (le_of_lt' hx)) (le_of_lt' hKpos)
    have h2 : K * (x * K) = x * (K * K) := by rw [mul_comm' x K, ← mul_assoc', mul_comm' (K * K) x]
    rw [h2] at h1
    exact le_trans' hrrs h1
  have hylb : r * r * s / (K * K) ≤ y := by
    rw [div_le_iff' (mul_pos' hKpos hKpos)]
    have h1 : K * (x * y) ≤ K * (K * y) :=
      mul_le_mul_of_nonneg_left' (mul_le_mul_of_nonneg_right' hxK (le_of_lt' hy)) (le_of_lt' hKpos)
    have h2 : K * (K * y) = y * (K * K) := by rw [← mul_assoc', mul_comm' (K * K) y]
    rw [h2] at h1
    exact le_trans' hrrs h1
  exact ⟨hxlb, hxK, hylb, hyK⟩

def pVstep_L1 : SPoly :=
  let pA := pV0; let pB := pV1; let pd := pV2; let px := pV3; let py := pV4
  let pa := sAdd pd pA; let pb := sAdd pC1 pB; let pc := sAdd pA pB
  let pD := sAdd (sAdd pd px) (sMul pc py); let pN := sAdd pa (sMul pb px)
  sMul (sMul (sAdd (sMul pc pN) (sMul pB pD))
    (sAdd (sAdd (sMul pA pD) (sMul pB pN)) (sMul (sMul pB px) pD))) py

def pVstep_L2 : SPoly :=
  let pA := pV0; let pB := pV1; let pd := pV2; let px := pV3; let py := pV4
  let pa := sAdd pd pA; let pb := sAdd pC1 pB; let pc := sAdd pA pB
  let pD := sAdd (sAdd pd px) (sMul pc py); let pN := sAdd pa (sMul pb px)
  sMul (sMul (sAdd (sMul pc py) pB)
    (sAdd (sAdd pA (sMul pB px)) (sMul pB py))) (sMul pN pD)

def pVstep_R : SPoly :=
  let pA := pV0; let pB := pV1; let pd := pV2; let px := pV3; let py := pV4
  let pa := sAdd pd pA; let pb := sAdd pC1 pB; let pc := sAdd pA pB
  let pD := sAdd (sAdd pd px) (sMul pc py); let pN := sAdd pa (sMul pb px)
  sMul (sMul (sMul pB (sAdd pd px)) (sSub pN pD)) (sSub (sMul py pD) pN)

set_option maxRecDepth 200000 in
private theorem check_Vstep : sSub (sSub pVstep_L1 pVstep_L2) pVstep_R = [] := rfl

theorem Vlyness_step_eq {A B d x y : R} (hA : 0 < A) (hB : 0 < B) (hd : 0 ≤ d)
    (hx : 0 < x) (hy : 0 < y) :
    let a := d + A
    let b := 1 + B
    let c := A + B
    let r := B / c
    let s := A / B
    let z1 := uStep a b c d x y
    Vlyness r s z1 x - Vlyness r s x y =
      (d + x) * (x + r) / (c * x * y * z1) * ((z1 - 1) * (y - z1)) := by
  intro a b c r s z1
  have hc : 0 < c := add_pos' hA hB
  have ha : 0 < a := add_pos_of_nonneg_of_pos' hd hA
  have hb : 0 < b := add_pos' zero_lt_one' hB
  have hD : 0 < d + x + c * y := add_pos' (add_pos_of_nonneg_of_pos' hd hx) (mul_pos' hc hy)
  have hN : 0 < a + b * x := add_pos' ha (mul_pos' hb hx)
  have hz1 : 0 < z1 := div_pos' hN hD
  have hden_pos : 0 < B * c * c * x * y * (a + b * x) * (d + x + c * y) :=
    mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hB hc) hc) hx) hy) hN) hD
  let D := d + x + c * y
  let N := a + b * x
  have hDne : D ≠ 0 := ne_of_gt' hD
  have hNne : N ≠ 0 := ne_of_gt' hN
  have hcne : c ≠ 0 := ne_of_gt' hc
  have hBne : B ≠ 0 := ne_of_gt' hB
  have hxne : x ≠ 0 := ne_of_gt' hx
  have hyne : y ≠ 0 := ne_of_gt' hy
  have hz1D : z1 * D = N := div_mul_cancel' hDne
  have hzr : (z1 + r) * (c * D) = c * N + B * D := by
    rw [right_distrib', mul_comm' c D, ← mul_assoc' z1 D c, hz1D, mul_comm' N c,
        mul_comm' D c, ← mul_assoc' r c D, div_mul_cancel' hcne]
  have hxr : (x + r) * c = c * x + B := by
    rw [right_distrib', mul_comm' x c, div_mul_cancel' hcne]
  have hyr : (y + r) * c = c * y + B := by
    rw [right_distrib', mul_comm' y c, div_mul_cancel' hcne]
  have hs_z1x : (s + z1 + x) * (B * D) = A * D + B * N + B * x * D := by
    rw [right_distrib', right_distrib', ← mul_assoc' s B D, div_mul_cancel' hBne,
        mul_comm' B D, ← mul_assoc' z1 D B, hz1D, mul_comm' N B,
        mul_comm' D B, ← mul_assoc' x B D, mul_comm' x B]
  have hs_xy : (s + x + y) * B = A + B * x + B * y := by
    rw [right_distrib', right_distrib', div_mul_cancel' hBne, mul_comm' x B, mul_comm' y B]
  -- Simplify LHS * (B * c * c * x * y * N * D)
  have hL1 : Vlyness r s z1 x * (B * c * c * x * y * N * D) =
      (c * N + B * D) * (c * x + B) * (A * D + B * N + B * x * D) * y := by
    unfold Vlyness
    have hzx_ne : z1 * x ≠ 0 := ne_of_gt' (mul_pos' hz1 hx)
    -- (z1 + r)*(x + r)*(s + z1 + x) / (z1 * x) * (B*c*c*x*y*N*D)
    -- Note N = z1 * D, so B*c*c*x*y*N*D = (z1 * x) * ((c * D) * c * (B * D) * y)
    have hfac : B * c * c * x * y * N * D = (z1 * x) * ((c * D) * c * (B * D) * y) := by
      rw [← hz1D]
      have s1 : B * c * c * x * y * (z1 * D) * D = (z1 * x) * (B * c * c * D * D * y) := by
        rw [← mul_assoc' (B * c * c * x * y) z1 D,
            mul_assoc' (B * c * c * x) y z1, mul_comm' y z1, ← mul_assoc' (B * c * c * x) z1 y,
            mul_assoc' (B * c * c) x z1, mul_comm' x z1, mul_comm' (B * c * c) (z1 * x),
            mul_assoc' (z1 * x) (B * c * c) y, mul_assoc' (z1 * x) (B * c * c * y) D,
            mul_assoc' (z1 * x) (B * c * c * y * D) D]
        congr 1
        rw [mul_assoc' (B * c * c) y D, mul_comm' y D, ← mul_assoc' (B * c * c) D y,
            mul_assoc' (B * c * c * D) y D, mul_comm' y D, ← mul_assoc' (B * c * c * D) D y]
      rw [s1]; congr 1
      rw [mul_assoc' (c * D) c (B * D), mul_comm' c (B * D), ← mul_assoc' (c * D) (B * D) c,
          mul_comm' (c * D) (B * D), mul_assoc' B D (c * D), mul_comm' D (c * D),
          ← mul_assoc' B (c * D) D, mul_assoc' (B * (c * D)) D c, mul_comm' D c,
          ← mul_assoc' (B * (c * D)) c D, ← mul_assoc' B c D, mul_assoc' (B * c) D c,
          mul_comm' D c, ← mul_assoc' (B * c) c D]
    rw [hfac, ← mul_assoc', div_mul_cancel' hzx_ne]
    rw [← mul_assoc' ((z1 + r) * (x + r) * (s + z1 + x)) ((c * D) * c * (B * D)) y]
    congr 1
    rw [swap4' ((z1 + r) * (x + r)) (s + z1 + x) ((c * D) * c) (B * D), hs_z1x,
        swap4' (z1 + r) (x + r) (c * D) c, hzr, hxr]
  have hL2 : Vlyness r s x y * (B * c * c * x * y * N * D) =
      (c * x + B) * (c * y + B) * (A + B * x + B * y) * (N * D) := by
    unfold Vlyness
    have hxy_ne : x * y ≠ 0 := ne_of_gt' (mul_pos' hx hy)
    have hfac : B * c * c * x * y * N * D = (x * y) * (c * c * B * (N * D)) := by
      rw [mul_assoc' (B * c * c * x * y) N D, mul_assoc' (B * c * c) x y,
          mul_comm' (B * c * c) (x * y), mul_assoc' (x * y) (B * c * c) (N * D)]
      congr 1
      rw [mul_comm' B c, mul_assoc' c B c, mul_comm' B c, ← mul_assoc' c c B]
    rw [hfac, ← mul_assoc', div_mul_cancel' hxy_ne]
    rw [← mul_assoc' ((x + r) * (y + r) * (s + x + y)) (c * c * B) (N * D)]
    congr 1
    rw [swap4' ((x + r) * (y + r)) (s + x + y) (c * c) B, hs_xy,
        swap4' (x + r) (y + r) c c, hxr, hyr]
  -- Simplify RHS * (B * c * c * x * y * N * D)
  have hR : ((d + x) * (x + r) / (c * x * y * z1) * ((z1 - 1) * (y - z1))) *
      (B * c * c * x * y * N * D) =
      B * (d + x) * (c * x + B) * (N - D) * (y * D - N) := by
    have hden_ne : c * x * y * z1 ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hc hx) hy) hz1)
    have hfac : B * c * c * x * y * N * D = (c * x * y * z1) * (B * c * (D * D)) := by
      rw [← hz1D]
      rw [← mul_assoc' (B * c * c * x * y) z1 D, mul_assoc' (B * c * c * x * y * z1) D D,
          ← mul_assoc' (c * x * y * z1) (B * c) (D * D)]
      congr 1
      have hcomm1 : B * c * c = c * c * B := by
        rw [mul_comm' B c, mul_assoc' c B c, mul_comm' B c, ← mul_assoc' c c B]
      rw [hcomm1, mul_assoc' (c * c) B x, mul_comm' B x, ← mul_assoc' (c * c) x B,
          mul_assoc' (c * c * x) B y, mul_comm' B y, ← mul_assoc' (c * c * x) y B,
          mul_assoc' (c * c * x * y) B z1, mul_comm' B z1, ← mul_assoc' (c * c * x * y) z1 B,
          mul_assoc' c c x, mul_assoc' c (c * x) y, mul_assoc' c (c * x * y) z1,
          mul_comm' c (c * x * y * z1), mul_assoc' (c * x * y * z1) c B, mul_comm' c B]
    rw [mul_assoc', mul_comm' ((z1 - 1) * (y - z1)), ← mul_assoc', hfac,
        ← mul_assoc' ((d + x) * (x + r) / (c * x * y * z1)), div_mul_cancel' hden_ne]
    have hz1_1 : (z1 - 1) * D = N - D := by rw [sub_mul', one_mul', hz1D]
    have hy_z1 : (y - z1) * D = y * D - N := by rw [sub_mul', hz1D]
    have hprodD : ((z1 - 1) * (y - z1)) * (D * D) = (N - D) * (y * D - N) := by
      rw [swap4' (z1 - 1) (y - z1) D D, hz1_1, hy_z1]
    rw [← mul_assoc' ((d + x) * (x + r)) (B * c) (D * D),
        mul_assoc' (((d + x) * (x + r)) * (B * c)) (D * D) ((z1 - 1) * (y - z1)),
        mul_comm' (D * D) ((z1 - 1) * (y - z1)), hprodD]
    have hfront : ((d + x) * (x + r)) * (B * c) = B * (d + x) * (c * x + B) := by
      rw [mul_comm' B c, ← mul_assoc' ((d + x) * (x + r)) c B, mul_assoc' (d + x) (x + r) c,
          hxr, mul_comm' ((d + x) * (c * x + B)) B, ← mul_assoc' B (d + x) (c * x + B)]
    rw [hfront, mul_assoc' (B * (d + x) * (c * x + B)) (N - D) (y * D - N)]
  -- Verify polynomial identity in (A, B, d, x, y) using SPoly (with common factor (c*x+B) factored out!)
  have hpoly_core :
      (c * N + B * D) * (A * D + B * N + B * x * D) * y -
      (c * y + B) * (A + B * x + B * y) * (N * D) =
      B * (d + x) * (N - D) * (y * D - N) := by
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := A) (x1 := B) (x2 := d) (x3 := x) (x4 := y) check_Vstep
    simp only [pVstep_L1, pVstep_L2, pVstep_R,
      eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
    exact hev
  have hpoly :
      (c * N + B * D) * (c * x + B) * (A * D + B * N + B * x * D) * y -
      (c * x + B) * (c * y + B) * (A + B * x + B * y) * (N * D) =
      B * (d + x) * (c * x + B) * (N - D) * (y * D - N) := by
    have h1 : (c * N + B * D) * (c * x + B) * (A * D + B * N + B * x * D) * y =
        (c * x + B) * ((c * N + B * D) * (A * D + B * N + B * x * D) * y) := by
      rw [mul_comm' (c * N + B * D) (c * x + B), mul_assoc' (c * x + B), mul_assoc' (c * x + B)]
    have h2 : (c * x + B) * (c * y + B) * (A + B * x + B * y) * (N * D) =
        (c * x + B) * ((c * y + B) * (A + B * x + B * y) * (N * D)) := by
      rw [mul_assoc' (c * x + B), mul_assoc' (c * x + B)]
    have h3 : B * (d + x) * (c * x + B) * (N - D) * (y * D - N) =
        (c * x + B) * (B * (d + x) * (N - D) * (y * D - N)) := by
      rw [mul_comm' (B * (d + x)) (c * x + B), mul_assoc' (c * x + B), mul_assoc' (c * x + B)]
    rw [h1, h2, h3, ← mul_sub', hpoly_core]
  have hmul :
      (Vlyness r s z1 x - Vlyness r s x y) * (B * c * c * x * y * N * D) =
      ((d + x) * (x + r) / (c * x * y * z1) * ((z1 - 1) * (y - z1))) *
        (B * c * c * x * y * N * D) := by
    rw [sub_mul', hL1, hL2, hR, hpoly]
  have hfin := congrArg (· * F.inv (B * c * c * x * y * N * D)) hmul
  change ((Vlyness r s z1 x - Vlyness r s x y) * (B * c * c * x * y * N * D)) *
      F.inv (B * c * c * x * y * N * D) =
    (((d + x) * (x + r) / (c * x * y * z1) * ((z1 - 1) * (y - z1))) *
      (B * c * c * x * y * N * D)) * F.inv (B * c * c * x * y * N * D) at hfin
  rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hden_pos), mul_one',
      mul_assoc', mul_inv_cancel' (ne_of_gt' hden_pos), mul_one'] at hfin
  exact hfin

-- Case 2(i) polynomial certificate: (v0,v1,v2,v3,v4) = (A, u, v, w, d)
def p2i_diff : SPoly :=
  let vA := pV0; let vu := pV1; let vv := pV2; let vw := pV3; let vd := pV4
  let B := sAdd vu vw
  let a := sAdd vd vA
  let b := sAdd pC1 B
  let c := sAdd vA B
  let z1 := sAdd pC1 vu
  let y := sAdd z1 vv
  let X_num := sSub (sMul z1 (sAdd vd (sMul c y))) a
  let f1 := sAdd (sMul vd vw) X_num
  let f2 := sAdd (sMul c X_num) (sMul B vw)
  let f3 := sAdd a (sMul b z1)
  let LHS := sMul vu (sMul vv (sMul f3 (sMul f1 f2)))
  let g1 := sAdd vd z1
  let g2 := sAdd (sMul c z1) B
  let g3 := sSub X_num vw
  let g4 := sSub (sMul c g3) (sMul vu (sMul vw B))
  let RHS := sMul g1 (sMul y (sMul g2 (sMul g3 g4)))
  let mon := sMul vA (sMul vA (sMul vu vu))
  sSub (sSub RHS LHS) mon

set_option maxRecDepth 200000 in
private theorem check_2i : sAllNonneg p2i_diff = true := rfl

theorem Vlyness_two_step_drop_subcase1 {A B d x y M : R}
    (hA : 0 < A) (hB : 0 < B) (hd : 0 ≤ d)
    (hx : 0 < x) (hy : 0 < y) (hxM : x ≤ M) (hyM : y ≤ M)
    (h1z1 : 1 < uStep (d + A) (1 + B) (A + B) d x y)
    (hz1y : uStep (d + A) (1 + B) (A + B) d x y < y) :
    let a := d + A
    let b := 1 + B
    let c := A + B
    let r := B / c
    let s := A / B
    let z1 := uStep a b c d x y
    let z2 := uStep a b c d z1 x
    A * A / (c * c * M * M * M * (a + b * M) * B * B) * ((z1 - 1) * (z1 - 1)) ≤
      Vlyness r s x y - Vlyness r s z2 z1 := by
  intro a b c r s z1 z2
  have hc : 0 < c := add_pos' hA hB
  have ha : 0 < a := add_pos_of_nonneg_of_pos' hd hA
  have hb : 0 < b := add_pos' zero_lt_one' hB
  have hz1 : 0 < z1 := lt_trans' zero_lt_one' h1z1
  have hz1M : z1 ≤ M := le_trans' (le_of_lt' hz1y) hyM
  have hM : 0 < M := lt_of_lt_of_le' hx hxM
  have hD1 : 0 < d + x + c * y := add_pos' (add_pos_of_nonneg_of_pos' hd hx) (mul_pos' hc hy)
  have hD2 : 0 < d + z1 + c * x := add_pos' (add_pos_of_nonneg_of_pos' hd hz1) (mul_pos' hc hx)
  have hN2 : 0 < a + b * z1 := add_pos' ha (mul_pos' hb hz1)
  have hz2 : 0 < z2 := div_pos' hN2 hD2
  -- Introduce u = z1 - 1 > 0, v = y - z1 > 0, w = B - u > 0
  let u := z1 - 1
  let v := y - z1
  let w := B - u
  have hu : 0 < u := sub_pos_of_lt' h1z1
  have hv : 0 < v := sub_pos_of_lt' hz1y
  have hz1_eq : z1 = 1 + u := by
    show z1 = 1 + (z1 - 1); rw [sub_def', add_comm' z1 (-1), ← add_assoc', add_right_neg', zero_add']
  have hy_eq : y = z1 + v := by
    show y = z1 + (y - z1); rw [sub_def', add_comm' y (-z1), ← add_assoc', add_right_neg', zero_add']
  have hB_eq : B = u + w := by
    show B = u + (B - u); rw [sub_def', add_comm' B (-u), ← add_assoc', add_right_neg', zero_add']
  -- Key relation: w * x = z1 * (d + c * y) - a
  have hwx : w * x = z1 * (d + c * y) - a := by
    have hmul : z1 * (d + x + c * y) = a + b * x := by
      show uStep a b c d x y * (d + x + c * y) = a + b * x
      unfold uStep
      exact div_mul_cancel' (ne_of_gt' hD1)
    have hb_sub : b - z1 = w := by
      show (1 + B) - z1 = B - (z1 - 1)
      rw [sub_def', sub_def', sub_def', neg_add', neg_neg', add_comm' (1 : R) B,
          add_assoc' B 1 (-z1), add_comm' (-z1) (1 : R)]
    have h1 : (b - z1) * x = z1 * (d + c * y) - a := by
      have h2 : a + b * x = z1 * (d + c * y) + z1 * x := by
        rw [← hmul, add_assoc' d x (c * y), add_comm' x (c * y), ← add_assoc' d (c * y) x, left_distrib']
      rw [sub_mul']
      have h3 := congrArg (fun t => t - a - z1 * x) h2
      change (a + b * x) - a - z1 * x = (z1 * (d + c * y) + z1 * x) - a - z1 * x at h3
      have hL : (a + b * x) - a - z1 * x = b * x - z1 * x := by
        rw [sub_def', sub_def', add_comm' a (b * x), add_assoc' (b * x) a (-a), add_right_neg', add_zero', ← sub_def']
      have hR : (z1 * (d + c * y) + z1 * x) - a - z1 * x = z1 * (d + c * y) - a := by
        rw [sub_def', sub_def', add_assoc' (z1 * (d + c * y)), add_comm' (z1 * x) (-a),
            ← add_assoc' (z1 * (d + c * y)), add_assoc' (z1 * (d + c * y) + -a),
            add_right_neg', add_zero', ← sub_def']
      rw [hL, hR] at h3
      exact h3
    rw [← hb_sub]; exact h1
  -- Show x > y > 1 and w > 0
  have h1y : 1 < y := lt_trans' h1z1 hz1y
  have hyx : y < x := by
    have hgt : d + x + c * y < a + b * x := by
      have hmul := mul_lt_mul_of_pos_right' h1z1 hD1
      rw [one_mul'] at hmul
      have hcancel : z1 * (d + x + c * y) = a + b * x := by
        show uStep a b c d x y * (d + x + c * y) = a + b * x
        unfold uStep; exact div_mul_cancel' (ne_of_gt' hD1)
      rw [hcancel] at hmul; exact hmul
    have hAB : 0 < B * (x - y) - A * (y - 1) := by
      have hdiff : (a + b * x) - (d + x + c * y) = B * (x - y) - A * (y - 1) := by
        show ((d + A) + (1 + B) * x) - (d + x + (A + B) * y) = B * (x - y) - A * (y - 1)
        let pL := sSub (sAdd (sAdd pV2 pV0) (sMul (sAdd pC1 pV1) pV3))
          (sAdd (sAdd pV2 pV3) (sMul (sAdd pV0 pV1) pV4))
        let pR := sSub (sMul pV1 (sSub pV3 pV4)) (sMul pV0 (sSub pV4 pC1))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := A) (x1 := B) (x2 := d) (x3 := x) (x4 := y) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
        exact hev
      rw [← hdiff]; exact sub_pos_of_lt' hgt
    have hAy : 0 < A * (y - 1) := mul_pos' hA (sub_pos_of_lt' h1y)
    have hBxy : 0 < B * (x - y) := lt_trans' hAy (lt_of_sub_pos' hAB)
    have hxy : 0 < x - y := by
      cases lt_or_ge' 0 (x - y) with
      | inl h => exact h
      | inr h =>
        have hle : B * (x - y) ≤ B * 0 := mul_le_mul_of_nonneg_left' h (le_of_lt' hB)
        rw [mul_zero'] at hle
        exact absurd hle (not_le_of_lt' hBxy)
    exact lt_of_sub_pos' hxy
  have h1x : 1 < x := lt_trans' h1y hyx
  have hwx_pos : 0 < w * x := by
    rw [hwx]
    have h1 : a < z1 * (d + c * y) := by
      have hdy : d + A < d + c * y := by
        have hcy : A < c * y := by
          have hAc : A < c := by
            have := add_lt_add_left' hB A; rw [add_zero'] at this; exact this
          have hcy1 : c < c * y := by
            have := mul_lt_mul_of_pos_left' h1y hc; rw [mul_one'] at this; exact this
          exact lt_trans' hAc hcy1
        exact add_lt_add_left' hcy d
      have hdy2 : d + c * y < z1 * (d + c * y) := by
        have := mul_lt_mul_of_pos_right' h1z1 (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hy))
        rw [one_mul'] at this; exact this
      exact lt_trans' hdy hdy2
    exact sub_pos_of_lt' h1
  have hw : 0 < w := by
    cases lt_or_ge' 0 w with
    | inl h => exact h
    | inr h =>
      have hle : w * x ≤ 0 * x := mul_le_mul_of_nonneg_right' h (le_of_lt' hx)
      rw [zero_mul'] at hle
      exact absurd hle (not_le_of_lt' hwx_pos)
  have hwB : w ≤ B := by
    have h1 : w + u = B := by rw [add_comm', ← hB_eq]
    have h2 := add_le_add_left' (le_of_lt' hu) w
    rw [add_zero', h1] at h2; exact h2
  -- Show z2 < 1 so 1 - z2 > 0 and x - z2 > x - 1 > 0
  have hcx_gt : a + b * z1 < d + z1 + c * x := by
    have hdiff : (d + z1 + c * x) - (a + b * z1) = c * (x - 1) - B * (z1 - 1) := by
      show (d + z1 + (A + B) * x) - ((d + A) + (1 + B) * z1) = (A + B) * (x - 1) - B * (z1 - 1)
      let pL := sSub (sAdd (sAdd pV2 pV4) (sMul (sAdd pV0 pV1) pV3))
        (sAdd (sAdd pV2 pV0) (sMul (sAdd pC1 pV1) pV4))
      let pR := sSub (sMul (sAdd pV0 pV1) (sSub pV3 pC1)) (sMul pV1 (sSub pV4 pC1))
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := A) (x1 := B) (x2 := d) (x3 := x) (x4 := z1) hchk
      simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
      exact hev
    have hpos : 0 < c * (x - 1) - B * (z1 - 1) := by
      have h1 : B * (z1 - 1) < B * (x - 1) := mul_lt_mul_of_pos_left' (add_lt_add_right' (lt_trans' hz1y hyx) (-1)) hB
      have h2 : B * (x - 1) < c * (x - 1) := by
        have hBc : B < c := by
          have := add_lt_add_right' hA B; rw [zero_add'] at this; exact this
        exact mul_lt_mul_of_pos_right' hBc (sub_pos_of_lt' h1x)
      exact sub_pos_of_lt' (lt_trans' h1 h2)
    rw [← hdiff] at hpos
    exact lt_of_sub_pos' hpos
  have hz2_lt1 : z2 < 1 := by
    show (a + b * z1) / (d + z1 + c * x) < 1
    have h := mul_lt_mul_of_pos_right' hcx_gt (inv_pos' hD2)
    rw [mul_inv_cancel' (ne_of_gt' hD2)] at h
    exact h
  have h1mz2 : 0 < 1 - z2 := sub_pos_of_lt' hz2_lt1
  have hxm1_lt : x - 1 < x - z2 := by
    apply lt_of_sub_pos'
    have hdiff : (x - z2) - (x - 1) = 1 - z2 := by
      rw [sub_def', sub_def', sub_def', neg_add', neg_neg', add_comm' x (-z2),
          add_assoc' (-z2) x, ← add_assoc' x (-x) 1, add_right_neg', zero_add', add_comm', ← sub_def']
    rw [hdiff]; exact h1mz2
  -- Apply Vlyness_step_eq to both steps
  have hstep1 := Vlyness_step_eq hA hB hd hx hy
  have hstep2 := Vlyness_step_eq hA hB hd hz1 hx
  -- V(x,y) - V(z2,z1) = (V(z1,x) - V(z2,z1)) - (V(z1,x) - V(x,y))
  have hdecomp : Vlyness r s x y - Vlyness r s z2 z1 =
      (d + z1) * (z1 + r) / (c * z1 * x * z2) * ((1 - z2) * (x - z2)) -
      (d + x) * (x + r) / (c * x * y * z1) * ((z1 - 1) * (y - z1)) := by
    have h1 : Vlyness r s x y - Vlyness r s z2 z1 =
        -(Vlyness r s z2 z1 - Vlyness r s z1 x) - (Vlyness r s z1 x - Vlyness r s x y) := by
      rw [sub_def', sub_def', sub_def', sub_def', neg_add', neg_neg',
          add_comm' (-(Vlyness r s z2 z1)) (Vlyness r s z1 x),
          add_assoc' (Vlyness r s z1 x), neg_add', neg_neg',
          add_comm' (-(Vlyness r s z1 x)) (Vlyness r s x y),
          ← add_assoc' (Vlyness r s z1 x), add_comm' (Vlyness r s z1 x),
          add_assoc' (-(Vlyness r s z2 z1)),
          add_comm' (Vlyness r s x y) (-(Vlyness r s z1 x)),
          ← add_assoc' (Vlyness r s z1 x) (-(Vlyness r s z1 x)),
          add_right_neg', zero_add', add_comm']
    have h2 : -((z2 - 1) * (x - z2)) = (1 - z2) * (x - z2) := by
      rw [← neg_mul', sub_def', neg_add', neg_neg', add_comm', ← sub_def']
    rw [h1, hstep2, hstep1, ← mul_neg', h2]
  -- Lower bound x - z2 by x - 1 and substitute (1 - z2) / z2 = (c*(x-1) - B*(z1-1)) / (a + b*z1)
  have h1mz2_div_z2 : (1 - z2) / z2 = (c * (x - 1) - B * u) / (a + b * z1) := by
    have h1 : 1 - z2 = (c * (x - 1) - B * u) / (d + z1 + c * x) := by
      have hnum : (d + z1 + c * x) - (a + b * z1) = c * (x - 1) - B * u := by
        show (d + z1 + (A + B) * x) - ((d + A) + (1 + B) * z1) = (A + B) * (x - 1) - B * (z1 - 1)
        let pL := sSub (sAdd (sAdd pV2 pV4) (sMul (sAdd pV0 pV1) pV3))
          (sAdd (sAdd pV2 pV0) (sMul (sAdd pC1 pV1) pV4))
        let pR := sSub (sMul (sAdd pV0 pV1) (sSub pV3 pC1)) (sMul pV1 (sSub pV4 pC1))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := A) (x1 := B) (x2 := d) (x3 := x) (x4 := z1) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
        exact hev
      rw [← hnum]
      show 1 - (a + b * z1) * F.inv (d + z1 + c * x) = ((d + z1 + c * x) - (a + b * z1)) * F.inv (d + z1 + c * x)
      rw [sub_mul', mul_inv_cancel' (ne_of_gt' hD2)]
    rw [h1]
    show ((c * (x - 1) - B * u) / (d + z1 + c * x)) / ((a + b * z1) / (d + z1 + c * x)) = _
    exact div_div_cancel_right' (ne_of_gt' hN2) (ne_of_gt' hD2)
  -- Lower bound first term using x - z2 > x - 1
  have hterm1_ge : (d + z1) * (z1 + r) / (c * z1 * x) * ((c * (x - 1) - B * u) / (a + b * z1)) * (x - 1) ≤
      (d + z1) * (z1 + r) / (c * z1 * x * z2) * ((1 - z2) * (x - z2)) := by
    have hcoeff_pos : 0 < (d + z1) * (z1 + r) / (c * z1 * x) * ((1 - z2) / z2) :=
      mul_pos' (div_pos' (mul_pos' (add_pos_of_nonneg_of_pos' hd hz1) (add_pos' hz1 (div_pos' hB hc)))
        (mul_pos' (mul_pos' hc hz1) hx)) (div_pos' h1mz2 hz2)
    have hle := mul_le_mul_of_nonneg_left' (le_of_lt' hxm1_lt) (le_of_lt' hcoeff_pos)
    have hR : (d + z1) * (z1 + r) / (c * z1 * x) * ((1 - z2) / z2) * (x - z2) =
        (d + z1) * (z1 + r) / (c * z1 * x * z2) * ((1 - z2) * (x - z2)) := by
      rw [div_mul_div' _ _ _ _ (ne_of_gt' (mul_pos' (mul_pos' hc hz1) hx)) (ne_of_gt' hz2)]
      change (((d + z1) * (z1 + r) * (1 - z2)) * F.inv (c * z1 * x * z2)) * (x - z2) =
        (((d + z1) * (z1 + r)) * F.inv (c * z1 * x * z2)) * ((1 - z2) * (x - z2))
      rw [mul_assoc' ((d + z1) * (z1 + r)) (1 - z2), mul_comm' (1 - z2) (F.inv (c * z1 * x * z2)),
          ← mul_assoc' ((d + z1) * (z1 + r)), mul_assoc' (((d + z1) * (z1 + r)) * F.inv (c * z1 * x * z2))]
    rw [h1mz2_div_z2] at hle
    rw [← h1mz2_div_z2]
    rw [← h1mz2_div_z2] at hle
    rw [hR] at hle
    exact hle
  -- Now apply check_2i to bound the numerator difference!
  have hpoly_nonneg : 0 ≤ evalP p2i_diff A u v w d :=
    eval_sAllNonneg p2i_diff (le_of_lt' hA) (le_of_lt' hu) (le_of_lt' hv) (le_of_lt' hw) hd check_2i
  -- Clear positive denominator Kden = c * c * x * y * z1 * (a + b * z1) * w * w
  have hKden : 0 < c * c * x * y * z1 * (a + b * z1) * w * w :=
    mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hc hc) hx) hy) hz1) hN2) hw) hw
  have hKden_le : c * c * x * y * z1 * (a + b * z1) * w * w ≤
      c * c * M * M * M * (a + b * M) * B * B := by
    have h1 : x * y ≤ M * M := le_trans' (mul_le_mul_of_nonneg_right' hxM (le_of_lt' hy))
      (mul_le_mul_of_nonneg_left' hyM (le_of_lt' hM))
    have h2 : x * y * z1 ≤ M * M * M := le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hz1))
      (mul_le_mul_of_nonneg_left' hz1M (F.mul_nonneg _ _ (le_of_lt' hM) (le_of_lt' hM)))
    have h3 : a + b * z1 ≤ a + b * M := add_le_add_left' (mul_le_mul_of_nonneg_left' hz1M (le_of_lt' hb)) a
    have h4 : x * y * z1 * (a + b * z1) ≤ M * M * M * (a + b * M) :=
      le_trans' (mul_le_mul_of_nonneg_right' h2 (le_of_lt' hN2))
        (mul_le_mul_of_nonneg_left' h3 (F.mul_nonneg _ _ (F.mul_nonneg _ _ (le_of_lt' hM) (le_of_lt' hM)) (le_of_lt' hM)))
    have h5 : c * c * (x * y * z1 * (a + b * z1)) ≤ c * c * (M * M * M * (a + b * M)) :=
      mul_le_mul_of_nonneg_left' h4 (F.mul_nonneg _ _ (le_of_lt' hc) (le_of_lt' hc))
    have h6 : w * w ≤ B * B := le_trans' (mul_le_mul_of_nonneg_right' hwB (le_of_lt' hw))
      (mul_le_mul_of_nonneg_left' hwB (le_of_lt' hB))
    have h7 := le_trans' (mul_le_mul_of_nonneg_right' h5 (F.mul_nonneg _ _ (le_of_lt' hw) (le_of_lt' hw)))
      (mul_le_mul_of_nonneg_left' h6
        (F.mul_nonneg _ _ (F.mul_nonneg _ _ (le_of_lt' hc) (le_of_lt' hc))
          (F.mul_nonneg _ _ (F.mul_nonneg _ _ (F.mul_nonneg _ _ (le_of_lt' hM) (le_of_lt' hM)) (le_of_lt' hM))
            (le_of_lt' (add_pos' ha (mul_pos' hb hM))))))
    have hL : c * c * x * y * z1 * (a + b * z1) * w * w =
        c * c * (x * y * z1 * (a + b * z1)) * (w * w) := by
      rw [mul_assoc' (c * c) x, mul_assoc' (c * c) (x * y), mul_assoc' (c * c) (x * y * z1),
          mul_assoc' (c * c * (x * y * z1 * (a + b * z1))) w w]
    have hR : c * c * M * M * M * (a + b * M) * B * B =
        c * c * (M * M * M * (a + b * M)) * (B * B) := by
      rw [mul_assoc' (c * c) M, mul_assoc' (c * c) (M * M), mul_assoc' (c * c) (M * M * M),
          mul_assoc' (c * c * (M * M * M * (a + b * M))) B B]
    rw [hL, hR]; exact h7
  -- Connect evalP p2i_diff A u v w d to Kden * (term1_lb - term2) - A^2 * u^2
  have hident :
      ((d + z1) * (z1 + r) / (c * z1 * x) * ((c * (x - 1) - B * u) / (a + b * z1)) * (x - 1) -
       (d + x) * (x + r) / (c * x * y * z1) * (u * v)) *
        (c * c * x * y * z1 * (a + b * z1) * w * w) - A * A * (u * u) =
      evalP p2i_diff A u v w d := by
    simp only [p2i_diff, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4]
    have huw : u + w = B := hB_eq.symm
    have h1u : 1 + u = z1 := hz1_eq.symm
    have hz1v : z1 + v = y := hy_eq.symm
    rw [huw, h1u, hz1v]
    have hXn : z1 * (d + (A + B) * y) - (d + A) = w * x := hwx.symm
    rw [hXn]
    have hcne : c ≠ 0 := ne_of_gt' hc
    have hN2ne : a + b * z1 ≠ 0 := ne_of_gt' hN2
    have hT1 : (d + z1) * (z1 + r) / (c * z1 * x) * ((c * (x - 1) - B * u) / (a + b * z1)) * (x - 1) *
        (c * c * x * y * z1 * (a + b * z1) * w * w) =
        (d + z1) * (y * ((c * z1 + B) * ((w * x - w) * (c * (w * x - w) - u * (w * B))))) := by
      have hcr : (z1 + r) * c = c * z1 + B := by
        show (z1 + B / c) * c = c * z1 + B
        rw [right_distrib', mul_comm' z1 c, div_mul_cancel' hcne]
      have hwxm : w * (x - 1) = w * x - w := by rw [mul_sub', mul_one']
      have hwg4 : w * (c * (x - 1) - B * u) = c * (w * x - w) - u * (w * B) := by
        rw [mul_sub', ← mul_assoc' w c, mul_comm' w c, mul_assoc' c w, hwxm,
            ← mul_assoc' w B u, mul_comm' (w * B) u]
      have hfac : c * c * x * y * z1 * (a + b * z1) * w * w =
          (c * z1 * x) * ((a + b * z1) * (c * y * w * w)) := by
        have h1 : c * c * x * y * z1 = (c * z1 * x) * (c * y) := by
          rw [mul_assoc' c c x, mul_comm' c (c * x),
              mul_assoc' (c * x) c y, mul_comm' c y, ← mul_assoc' (c * x) y c,
              mul_assoc' (c * x * y) c z1, mul_comm' c z1, ← mul_assoc' (c * x * y) z1 c,
              mul_assoc' (c * x) y z1, mul_comm' y z1, ← mul_assoc' (c * x) z1 y,
              mul_assoc' c x z1, mul_comm' x z1, ← mul_assoc' c z1 x,
              mul_assoc' (c * z1 * x) y c, mul_comm' y c, mul_comm' c z1]
        rw [h1, mul_assoc' (c * z1 * x) (c * y), mul_assoc' (c * z1 * x) ((c * y) * (a + b * z1)),
            mul_assoc' (c * z1 * x) ((c * y) * (a + b * z1) * w),
            mul_comm' (c * y) (a + b * z1), mul_assoc' (a + b * z1) (c * y) w,
            mul_assoc' (a + b * z1) (c * y * w) w]
      have hcancel1 : (d + z1) * (z1 + r) / (c * z1 * x) * ((c * (x - 1) - B * u) / (a + b * z1)) * (x - 1) *
          ((c * z1 * x) * ((a + b * z1) * (c * y * w * w))) =
          (d + z1) * (z1 + r) * ((c * (x - 1) - B * u) * (c * y * w * w) * (x - 1)) := by
        rw [mul_assoc' ((d + z1) * (z1 + r) / (c * z1 * x)) ((c * (x - 1) - B * u) / (a + b * z1)) (x - 1),
            mul_assoc' ((d + z1) * (z1 + r) / (c * z1 * x)),
            mul_comm' (((c * (x - 1) - B * u) / (a + b * z1)) * (x - 1)) ((c * z1 * x) * ((a + b * z1) * (c * y * w * w))),
            ← mul_assoc' ((d + z1) * (z1 + r) / (c * z1 * x)) ((c * z1 * x) * ((a + b * z1) * (c * y * w * w))),
            ← mul_assoc' ((d + z1) * (z1 + r) / (c * z1 * x)) (c * z1 * x),
            div_mul_cancel' (ne_of_gt' (mul_pos' (mul_pos' hc hz1) hx)),
            mul_assoc' ((d + z1) * (z1 + r)) ((a + b * z1) * (c * y * w * w))]
        congr 1
        rw [mul_comm' ((a + b * z1) * (c * y * w * w)) (((c * (x - 1) - B * u) / (a + b * z1)) * (x - 1)),
            mul_assoc' ((c * (x - 1) - B * u) / (a + b * z1)) (x - 1),
            mul_comm' (x - 1) ((a + b * z1) * (c * y * w * w)),
            ← mul_assoc' ((c * (x - 1) - B * u) / (a + b * z1)) ((a + b * z1) * (c * y * w * w)),
            ← mul_assoc' ((c * (x - 1) - B * u) / (a + b * z1)) (a + b * z1),
            div_mul_cancel' hN2ne]
      rw [hfac, hcancel1, mul_assoc' (d + z1) (z1 + r)]
      congr 1
      have hcyww : c * y * w * w = y * (c * (w * w)) := by
        rw [mul_comm' c y, mul_assoc' y c w, mul_assoc' y (c * w) w, mul_assoc' c w w]
      rw [hcyww]
      have hmid : (z1 + r) * ((c * (x - 1) - B * u) * (y * (c * (w * w))) * (x - 1)) =
          y * (((z1 + r) * c) * ((w * (x - 1)) * (w * (c * (x - 1) - B * u)))) := by
        have hs1 : (c * (x - 1) - B * u) * (y * (c * (w * w))) =
            y * (c * (w * (w * (c * (x - 1) - B * u)))) := by
          rw [mul_comm' (c * (x - 1) - B * u) (y * (c * (w * w))),
              mul_assoc' y (c * (w * w)), mul_assoc' c (w * w), mul_assoc' w w]
        rw [hs1, mul_assoc' y, mul_comm' (z1 + r) (y * _), mul_assoc' y,
            mul_comm' _ (z1 + r), mul_assoc' c (w * (w * (c * (x - 1) - B * u))) (x - 1),
            ← mul_assoc' (z1 + r) c]
        congr 1; congr 1
        rw [mul_assoc' w (w * (c * (x - 1) - B * u)) (x - 1),
            mul_comm' (w * (c * (x - 1) - B * u)) (x - 1),
            ← mul_assoc' w (x - 1)]
      rw [hmid, hcr, hwxm, hwg4]
    have hT2 : (d + x) * (x + r) / (c * x * y * z1) * (u * v) *
        (c * c * x * y * z1 * (a + b * z1) * w * w) =
        u * (v * ((a + b * z1) * ((d * w + w * x) * (c * (w * x) + B * w)))) := by
      have hcr : (x + r) * c = c * x + B := by
        show (x + B / c) * c = c * x + B
        rw [right_distrib', mul_comm' x c, div_mul_cancel' hcne]
      have hfac : c * c * x * y * z1 * (a + b * z1) * w * w =
          (c * x * y * z1) * (c * (a + b * z1) * w * w) := by
        have h1 : c * c * x * y * z1 = (c * x * y * z1) * c := by
          rw [mul_assoc' c c x, mul_comm' c (c * x),
              mul_assoc' (c * x) c y, mul_comm' c y, ← mul_assoc' (c * x) y c,
              mul_assoc' (c * x * y) c z1, mul_comm' c z1, ← mul_assoc' (c * x * y) z1 c]
        rw [h1, mul_assoc' (c * x * y * z1) c (a + b * z1),
            mul_assoc' (c * x * y * z1) (c * (a + b * z1)) w,
            mul_assoc' (c * x * y * z1) (c * (a + b * z1) * w) w]
      rw [hfac, mul_assoc' ((d + x) * (x + r) / (c * x * y * z1)),
          mul_comm' (u * v) ((c * x * y * z1) * (c * (a + b * z1) * w * w)),
          ← mul_assoc' ((d + x) * (x + r) / (c * x * y * z1)),
          ← mul_assoc' ((d + x) * (x + r) / (c * x * y * z1)) (c * x * y * z1),
          div_mul_cancel' (ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hc hx) hy) hz1))]
      have hdw : (d + x) * w = d * w + w * x := by rw [right_distrib', mul_comm' x w]
      have hcw : (c * x + B) * w = c * (w * x) + B * w := by
        rw [right_distrib', mul_assoc' c x w, mul_comm' x w]
      have hmid : (d + x) * (x + r) * (c * (a + b * z1) * w * w * (u * v)) =
          u * (v * ((a + b * z1) * (((d + x) * w) * (((x + r) * c) * w)))) := by
        have h1 : c * (a + b * z1) * w * w * (u * v) = u * (v * ((a + b * z1) * (c * (w * w)))) := by
          rw [mul_comm' (c * (a + b * z1) * w * w) (u * v), mul_assoc' u v,
              mul_assoc' c (a + b * z1) w, mul_assoc' c ((a + b * z1) * w) w,
              mul_comm' c ((a + b * z1) * w * w), mul_assoc' (a + b * z1) w w,
              mul_assoc' (a + b * z1) (w * w) c, mul_comm' (w * w) c]
        rw [h1, mul_comm' ((d + x) * (x + r)) (u * _), mul_assoc' u, mul_assoc' v,
            mul_comm' (a + b * z1) (c * (w * w)), mul_assoc' (c * (w * w)) (a + b * z1),
            mul_comm' (a + b * z1) ((d + x) * (x + r)), ← mul_assoc' (c * (w * w)),
            mul_comm' (c * (w * w) * ((d + x) * (x + r))) (a + b * z1)]
        congr 1; congr 1; congr 1
        rw [mul_comm' (c * (w * w)) ((d + x) * (x + r)),
            mul_assoc' (d + x) (x + r) (c * (w * w)),
            ← mul_assoc' (x + r) c (w * w), ← mul_assoc' ((x + r) * c) w w,
            mul_comm' ((x + r) * c * w) w, ← mul_assoc' (d + x) w]
      rw [mul_assoc' ((d + x) * (x + r)), hmid, hcr, hdw, hcw]
    rw [sub_mul', hT1, hT2, ← mul_assoc' A A (u * u)]
  -- From hpoly_nonneg and hident, conclude!
  rw [← hident] at hpoly_nonneg
  have hge_num : A * A * (u * u) ≤
      ((d + z1) * (z1 + r) / (c * z1 * x) * ((c * (x - 1) - B * u) / (a + b * z1)) * (x - 1) -
       (d + x) * (x + r) / (c * x * y * z1) * (u * v)) *
        (c * c * x * y * z1 * (a + b * z1) * w * w) := by
    have h1 := add_le_add_right' hpoly_nonneg (A * A * (u * u))
    rw [zero_add', sub_def', add_assoc', add_left_neg', add_zero'] at h1
    exact h1
  have hge_div : A * A / (c * c * x * y * z1 * (a + b * z1) * w * w) * (u * u) ≤
      (d + z1) * (z1 + r) / (c * z1 * x) * ((c * (x - 1) - B * u) / (a + b * z1)) * (x - 1) -
      (d + x) * (x + r) / (c * x * y * z1) * (u * v) := by
    have h1 := mul_le_mul_of_nonneg_right' hge_num (le_of_lt' (inv_pos' hKden))
    rw [mul_assoc' _ (c * c * x * y * z1 * (a + b * z1) * w * w),
        mul_inv_cancel' (ne_of_gt' hKden), mul_one'] at h1
    have hL : A * A * (u * u) * F.inv (c * c * x * y * z1 * (a + b * z1) * w * w) =
        A * A / (c * c * x * y * z1 * (a + b * z1) * w * w) * (u * u) := by
      change A * A * (u * u) * F.inv (c * c * x * y * z1 * (a + b * z1) * w * w) =
        (A * A * F.inv (c * c * x * y * z1 * (a + b * z1) * w * w)) * (u * u)
      rw [mul_assoc' (A * A) (u * u), mul_comm' (u * u), ← mul_assoc' (A * A)]
    rw [hL] at h1
    exact h1
  have hmono_den : A * A / (c * c * M * M * M * (a + b * M) * B * B) * (u * u) ≤
      A * A / (c * c * x * y * z1 * (a + b * z1) * w * w) * (u * u) := by
    have h1 := div_le_div_of_nonneg_left' (F.mul_nonneg _ _ (le_of_lt' hA) (le_of_lt' hA)) hKden hKden_le
    exact mul_le_mul_of_nonneg_right' h1 (F.mul_nonneg _ _ (le_of_lt' hu) (le_of_lt' hu))
  have hVge : (d + z1) * (z1 + r) / (c * z1 * x) * ((c * (x - 1) - B * u) / (a + b * z1)) * (x - 1) -
      (d + x) * (x + r) / (c * x * y * z1) * (u * v) ≤
      Vlyness r s x y - Vlyness r s z2 z1 := by
    rw [hdecomp, sub_def', sub_def']
    exact add_le_add_right' hterm1_ge _
  exact le_trans' (le_trans' hmono_den hge_div) hVge

-- Case 2(ii) compact polynomial certificate (2,468 terms): (v0,v1,v2,v3,v4) = (A, d, u, v, q)
def p2ii_diff : P5 :=
  let vA := dV0; let vd := dV1; let vu := dV2; let vv := dV3; let vq := dV4
  let P := add5 dC1 vu
  let Q := add5 P vv
  let R := add5 dC1 vq
  let PQ := mul5 P Q
  let PQR := mul5 PQ R
  let Bn := add5 (mul5 vu (add5 (mul5 vd PQR) dC1)) (mul5 vA (mul5 P (mul5 R (sub5 PQ dC1))))
  let Bd := mul5 vq P
  let Cn := add5 (mul5 vA Bd) Bn
  let bn := add5 Bd Bn
  let An_z1 := add5 (mul5 (add5 vd vA) (mul5 Bd P)) bn
  let M_n := sub5 (mul5 Cn (sub5 PQR dC1)) (mul5 vu (mul5 Q (mul5 R Bn)))
  let D2n := add5 (mul5 (add5 (mul5 vd P) dC1) (mul5 Bd (mul5 Q R))) Cn
  let Q2 := mul5 Q Q
  let R2 := mul5 R R
  let fR := mul5 P (mul5 (add5 (mul5 vd P) dC1) (mul5 M_n (sub5 (mul5 An_z1 (mul5 P (mul5 Q2 R2))) D2n)))
  let fL := mul5 vu (mul5 vv (mul5 (mul5 Q R) (mul5 (add5 (mul5 vd PQR) dC1) (mul5 An_z1 D2n))))
  let u2 := mul5 vu vu
  let u4 := mul5 u2 u2
  let mon := mul5 dC6 (mul5 u4 vq)
  sub5 (sub5 fR fL) mon

private theorem add5_reorder {R : Type} [F : RealField R] (x0 x1 x2 x3 x4 : R) :
    x0 + ((x1 + x2) + (x3 + x4)) = ((x0 + x4) + (x1 + x2)) + x3 := by
  let pL := sAdd pV0 (sAdd (sAdd pV1 pV2) (sAdd pV3 pV4))
  let pR := sAdd (sAdd (sAdd pV0 pV4) (sAdd pV1 pV2)) pV3
  have hchk : sSub pL pR = [] := rfl
  have hev := eval_eq_of_sSub_nil (R := R) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) hchk
  simp only [pL, pR, eval_sAdd, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
  exact hev

private theorem add7_reorder {R : Type} [F : RealField R] (s1 s2 s3 s4 s5 s6 s7 : R) :
    ((s1 + s2) + s3) + ((s4 + s5) + (s6 + s7)) =
    s7 + ((s1 + s4) + (s3 + s6)) + (s2 + s5) := by
  rw [add_comm' s6 s7, ← add_assoc' (s4 + s5) s7 s6, add_comm' (s4 + s5) s7,
      add_assoc' s7 (s4 + s5) s6,
      ← add_assoc' ((s1 + s2) + s3) s7, add_comm' ((s1 + s2) + s3) s7,
      add_assoc' s7 ((s1 + s2) + s3), add_assoc' s7 ((s1 + s4) + (s3 + s6)) (s2 + s5)]
  congr 1
  rw [add_assoc' s1 s2 s3, add_comm' s2 s3, ← add_assoc' s1 s3 s2,
      add_assoc' (s1 + s3) s2, add_comm' s2 ((s4 + s5) + s6),
      ← add_assoc' (s1 + s3) ((s4 + s5) + s6) s2,
      add_assoc' s4 s5 s6, add_comm' s5 s6, ← add_assoc' s4 s6 s5,
      ← add_assoc' (s1 + s3) (s4 + s6) s5, add_assoc' ((s1 + s3) + (s4 + s6)) s5 s2,
      add_comm' s5 s2]
  congr 1
  rw [add_assoc' s1 s3 (s4 + s6), ← add_assoc' s3 s4 s6, add_comm' s3 s4,
      add_assoc' s4 s3 s6, ← add_assoc' s1 s4 (s3 + s6)]

private theorem hz2_sub_1_num_eq {R : Type} [F : RealField R]
    (A d Bd Bn P QR u : R) (hP_eq : 1 + u = P) :
    ((d + A) * (Bd * P) + (Bd + Bn)) * QR - ((d * P + 1) * (Bd * QR) + (A * Bd + Bn)) =
    (A * Bd + Bn) * (P * QR - 1) - u * (QR * Bn) := by
  have h1 : ((d + A) * (Bd * P) + (Bd + Bn)) * QR =
      (d * P + 1) * (Bd * QR) + (A * Bd * (P * QR) + Bn * QR) := by
    rw [right_distrib' d A, right_distrib', right_distrib', right_distrib',
        right_distrib' (d * P) 1, one_mul']
    have td : d * (Bd * P) * QR = d * P * (Bd * QR) := by
      rw [mul_comm' Bd P, ← mul_assoc' d P Bd, mul_assoc' (d * P) Bd QR]
    have tA : A * (Bd * P) * QR = A * Bd * (P * QR) := by
      rw [← mul_assoc' A Bd P, mul_assoc' (A * Bd) P QR]
    rw [td, tA]
    have hre : ∀ a b c e : R, (a + b) + (c + e) = (a + c) + (b + e) := by
      intro a b c e
      rw [add_assoc' a b (c + e), ← add_assoc' b c e, add_comm' b c, add_assoc' c b e, ← add_assoc' a c (b + e)]
    exact hre _ _ _ _
  have hLHS : ((d + A) * (Bd * P) + (Bd + Bn)) * QR -
      ((d * P + 1) * (Bd * QR) + (A * Bd + Bn)) =
      A * Bd * (P * QR - 1) + Bn * (QR - 1) := by
    rw [h1]
    have hcan : ∀ x y z : R, (x + y) - (x + z) = y - z := by
      intro x y z
      rw [sub_def', neg_add', add_assoc' x y, add_comm' y (-x + -z),
          ← add_assoc' x (-x + -z) y, ← add_assoc' x (-x) (-z),
          add_right_neg', zero_add', add_comm', ← sub_def']
    rw [hcan]
    have hsplit : ∀ a b c e : R, (a + b) - (c + e) = (a - c) + (b - e) := by
      intro a b c e
      rw [sub_def', neg_add', add_assoc' a b, ← add_assoc' b (-c) (-e),
          add_comm' b (-c), add_assoc' (-c) b (-e), ← add_assoc' a (-c), ← sub_def', ← sub_def']
    rw [hsplit, mul_sub', mul_sub', mul_one', mul_one']
  have hRHS : (A * Bd + Bn) * (P * QR - 1) - u * (QR * Bn) =
      A * Bd * (P * QR - 1) + Bn * (QR - 1) := by
    rw [right_distrib', sub_def', add_assoc' (A * Bd * (P * QR - 1)), ← sub_def']
    congr 1
    rw [mul_sub', mul_one', mul_sub', mul_one', ← hP_eq, right_distrib' (1 : R) u, one_mul',
        left_distrib' Bn, mul_comm' Bn (u * QR), mul_assoc' u QR Bn,
        sub_def', sub_def', add_comm' (Bn * QR) (u * (QR * Bn)),
        add_assoc' (u * (QR * Bn)) (Bn * QR) (-Bn),
        add_comm' (u * (QR * Bn)) (Bn * QR + -Bn),
        add_assoc' (Bn * QR + -Bn) (u * (QR * Bn)),
        add_right_neg', add_zero', ← sub_def']
  rw [hLHS, hRHS]

private theorem mon_den1_eq {R : Type} [F : RealField R] (P QR Cn An D2 : R) :
    (P * P) * (P * P) * (QR * QR) * Cn * An * D2 =
    (An * QR) * (P * QR * D2) * (P * Cn) * P * P := by
  let pL := sMul (sMul (sMul (sMul (sMul (sMul pV0 pV0) (sMul pV0 pV0)) (sMul pV1 pV1)) pV2) pV3) pV4
  let pR := sMul (sMul (sMul (sMul (sMul pV3 pV1) (sMul (sMul pV0 pV1) pV4)) (sMul pV0 pV2)) pV0) pV0
  have hchk : sSub pL pR = [] := rfl
  have hev := eval_eq_of_sSub_nil (R := R) (x0 := P) (x1 := QR) (x2 := Cn) (x3 := An) (x4 := D2) hchk
  simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
  exact hev

private theorem mon_t1_eq {R : Type} [F : RealField R] (x0 x1 x2 x3 x4 : R) :
    x0 * x1 * x2 * x3 * x4 * x4 = x4 * ((x0 * x4) * ((x1 * x3) * x2)) := by
  let pL := sMul (sMul (sMul (sMul (sMul pV0 pV1) pV2) pV3) pV4) pV4
  let pR := sMul pV4 (sMul (sMul pV0 pV4) (sMul (sMul pV1 pV3) pV2))
  have hchk : sSub pL pR = [] := rfl
  have hev := eval_eq_of_sSub_nil (R := R) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) hchk
  simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
  exact hev

private theorem mon_den2_eq {R : Type} [F : RealField R] (P Q Rv Cn : R) :
    Q * ((P * P) * (P * P)) * (Q * Q) * (Rv * Rv) * Cn =
    (P * Q * Rv) * (P * Q * Rv * Cn) * P * (P * Q) := by
  let pL := sMul (sMul (sMul (sMul pV1 (sMul (sMul pV0 pV0) (sMul pV0 pV0))) (sMul pV1 pV1)) (sMul pV2 pV2)) pV3
  let pR := sMul (sMul (sMul (sMul (sMul pV0 pV1) pV2) (sMul (sMul (sMul pV0 pV1) pV2) pV3)) pV0) (sMul pV0 pV1)
  have hchk : sSub pL pR = [] := rfl
  have hev := eval_eq_of_sSub_nil (R := R) (x0 := P) (x1 := Q) (x2 := Rv) (x3 := Cn) (x4 := 0) hchk
  simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev
  exact hev

set_option maxRecDepth 200000 in
theorem Vlyness_two_step_drop_subcase2 {A B d x y m : R}
    (hchk_2ii : ok5 p2ii_diff = true)
    (hA : 0 < A) (hB : 0 < B) (hd : 0 ≤ d) (hm : 0 < m)
    (hmx : m ≤ x) (hmy : m ≤ y)
    (hyz1 : y < uStep (d + A) (1 + B) (A + B) d x y)
    (hz11 : uStep (d + A) (1 + B) (A + B) d x y < 1) :
    let a := d + A
    let b := 1 + B
    let c := A + B
    let r := B / c
    let s := A / B
    let z1 := uStep a b c d x y
    let z2 := uStep a b c d z1 x
    let K_den := c * c * (a + b) * (d + 1 + c) * powR (1 / m) 18
    (ofNatR 6 * A / b) / K_den * powR (1 - z1) 6 ≤
      Vlyness r s x y - Vlyness r s z2 z1 := by
  intro a b c r s z1 z2 K_den
  have hc : 0 < c := add_pos' hA hB
  have ha : 0 < a := add_pos_of_nonneg_of_pos' hd hA
  have hb : 0 < b := add_pos' zero_lt_one' hB
  have hx : 0 < x := lt_of_lt_of_le' hm hmx
  have hy : 0 < y := lt_of_lt_of_le' hm hmy
  have hz1 : 0 < z1 := lt_trans' hy hyz1
  have hy1 : y < 1 := lt_trans' hyz1 hz11
  have hmz1 : m ≤ z1 := le_of_lt' (lt_of_le_of_lt' hmy hyz1)
  have h1mz1 : 0 < 1 - z1 := sub_pos_of_lt' hz11
  have hD1 : 0 < d + x + c * y := add_pos' (add_pos_of_nonneg_of_pos' hd hx) (mul_pos' hc hy)
  have hD2 : 0 < d + z1 + c * x := add_pos' (add_pos_of_nonneg_of_pos' hd hz1) (mul_pos' hc hx)
  have hN2 : 0 < a + b * z1 := add_pos' ha (mul_pos' hb hz1)
  have hz2 : 0 < z2 := div_pos' hN2 hD2
  -- Key relation: z1 * (d + x + c * y) = a + b * x
  have hstep_mul : z1 * (d + x + c * y) = a + b * x := by
    show uStep a b c d x y * (d + x + c * y) = a + b * x
    unfold uStep; exact div_mul_cancel' (ne_of_gt' hD1)
  -- Show x < y * z1 and y * z1 - x >= (A / b) * (1 - z1)
  have hyz1_lt_z1 : y * z1 < z1 := by
    have h := mul_lt_mul_of_pos_right' hy1 hz1; rw [one_mul'] at h; exact h
  have hyz1_lt_1 : y * z1 < 1 := lt_trans' hyz1_lt_z1 hz11
  have h1_m_yz1_gt : 1 - z1 < 1 - y * z1 := by
    apply lt_of_sub_pos'
    have hdiff : (1 - y * z1) - (1 - z1) = z1 - y * z1 := by
      rw [sub_def', sub_def', sub_def', neg_add', neg_neg', add_comm' (1 : R) (-(y * z1)),
          add_assoc' (-(y * z1)) 1, ← add_assoc' (1 : R) (-1) z1, add_right_neg', zero_add',
          add_comm', ← sub_def']
    rw [hdiff]; exact sub_pos_of_lt' hyz1_lt_z1
  have hbmz1_pos : 0 < b - z1 := by
    have h1 : z1 < 1 + B := lt_trans' hz11 (by have := add_lt_add_left' hB (1 : R); rw [add_zero'] at this; exact this)
    exact sub_pos_of_lt' h1
  have hbmz1_lt_b : b - z1 < b := by
    have h := add_lt_add_left' (sub_pos_of_lt' (lt_trans' (by have := add_lt_add_left' hz1 (-z1); rw [add_left_neg'] at this; exact this) (by exact hz1))) b
    -- Simpler: b - z1 < b iff 0 < z1
    apply lt_of_sub_pos'
    have hdiff : b - (b - z1) = z1 := by
      rw [sub_def', sub_def', neg_add', neg_neg', ← add_assoc', add_right_neg', zero_add']
    rw [hdiff]; exact hz1
  have hyz1_sub_x_id : (b - z1) * (y * z1 - x) =
      d * (1 - z1) + A * (1 - y * z1) + y * z1 * (1 - z1) := by
    have hrel : (b - z1) * x = z1 * (d + c * y) - a := by
      have h2 : a + b * x = z1 * (d + c * y) + z1 * x := by
        rw [← hstep_mul, add_assoc' d x (c * y), add_comm' x (c * y), ← add_assoc' d (c * y) x, left_distrib']
      rw [sub_mul']
      have h3 := congrArg (fun t => t - a - z1 * x) h2
      change (a + b * x) - a - z1 * x = (z1 * (d + c * y) + z1 * x) - a - z1 * x at h3
      have hL : (a + b * x) - a - z1 * x = b * x - z1 * x := by
        rw [sub_def', sub_def', add_comm' a (b * x), add_assoc' (b * x) a (-a), add_right_neg', add_zero', ← sub_def']
      have hR : (z1 * (d + c * y) + z1 * x) - a - z1 * x = z1 * (d + c * y) - a := by
        rw [sub_def', sub_def', add_assoc' (z1 * (d + c * y)), add_comm' (z1 * x) (-a),
            ← add_assoc' (z1 * (d + c * y)), add_assoc' (z1 * (d + c * y) + -a),
            add_right_neg', add_zero', ← sub_def']
      rw [hL, hR] at h3; exact h3
    rw [mul_sub', hrel]
    show (1 + B - z1) * (y * z1) - (z1 * (d + (A + B) * y) - (d + A)) =
      d * (1 - z1) + A * (1 - y * z1) + y * z1 * (1 - z1)
    let pL := sSub (sMul (sSub (sAdd pC1 pV1) pV4) (sMul pV3 pV4))
      (sSub (sMul pV4 (sAdd pV2 (sMul (sAdd pV0 pV1) pV3))) (sAdd pV2 pV0))
    let pR := sAdd (sAdd (sMul pV2 (sSub pC1 pV4)) (sMul pV0 (sSub pC1 (sMul pV3 pV4))))
      (sMul (sMul pV3 pV4) (sSub pC1 pV4))
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := A) (x1 := B) (x2 := d) (x3 := y) (x4 := z1) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
    exact hev
  have hA1mz1_le : A * (1 - z1) ≤ (b - z1) * (y * z1 - x) := by
    rw [hyz1_sub_x_id]
    have h1 : A * (1 - z1) ≤ A * (1 - y * z1) := mul_le_mul_of_nonneg_left' (le_of_lt' h1_m_yz1_gt) (le_of_lt' hA)
    have h2 : 0 ≤ d * (1 - z1) := mul_nonneg' hd (le_of_lt' h1mz1)
    have h3 : 0 ≤ y * z1 * (1 - z1) := mul_nonneg' (mul_nonneg' (le_of_lt' hy) (le_of_lt' hz1)) (le_of_lt' h1mz1)
    have h4 : A * (1 - y * z1) ≤ d * (1 - z1) + A * (1 - y * z1) := by
      have := add_le_add_right' h2 (A * (1 - y * z1)); rw [zero_add'] at this; exact this
    have h5 : d * (1 - z1) + A * (1 - y * z1) ≤ d * (1 - z1) + A * (1 - y * z1) + y * z1 * (1 - z1) := by
      have := add_le_add_left' h3 (d * (1 - z1) + A * (1 - y * z1)); rw [add_zero'] at this; exact this
    exact le_trans' h1 (le_trans' h4 h5)
  have hyz1_sub_x_pos : 0 < y * z1 - x := by
    have hpos : 0 < (b - z1) * (y * z1 - x) := lt_of_lt_of_le' (mul_pos' hA h1mz1) hA1mz1_le
    cases lt_or_ge' 0 (y * z1 - x) with
    | inl h => exact h
    | inr hle =>
      have hm := mul_le_mul_of_nonneg_left' hle (le_of_lt' hbmz1_pos)
      rw [mul_zero'] at hm
      exact absurd hm (not_le_of_lt' hpos)
  have hx_lt_yz1 : x < y * z1 := lt_of_sub_pos' hyz1_sub_x_pos
  have hx_lt_1 : x < 1 := lt_trans' hx_lt_yz1 hyz1_lt_1
  have hyz1_sub_x_ge : A / b * (1 - z1) ≤ y * z1 - x := by
    have h1 : (b - z1) * (y * z1 - x) ≤ b * (y * z1 - x) :=
      mul_le_mul_of_nonneg_right' (le_of_lt' hbmz1_lt_b) (le_of_lt' hyz1_sub_x_pos)
    have h2 : A * (1 - z1) ≤ b * (y * z1 - x) := le_trans' hA1mz1_le h1
    have h3 := mul_le_mul_of_nonneg_left' h2 (le_of_lt' (inv_pos' hb))
    rw [← mul_assoc' (F.inv b) b, inv_mul_cancel' (ne_of_gt' hb), one_mul'] at h3
    have hL : F.inv b * (A * (1 - z1)) = A / b * (1 - z1) := by
      change F.inv b * (A * (1 - z1)) = (A * F.inv b) * (1 - z1)
      rw [← mul_assoc', mul_comm' (F.inv b) A]
    rw [hL] at h3; exact h3
  -- Define P = 1/z1, Q = 1/y, R_var = y*z1/x, u = P-1, v = Q-P, q = R_var-1
  let P := 1 / z1
  let Q := 1 / y
  let R_var := (y * z1) / x
  let u := P - 1
  let v := Q - P
  let q := R_var - 1
  have hP_pos : 0 < P := div_pos' zero_lt_one' hz1
  have hQ_pos : 0 < Q := div_pos' zero_lt_one' hy
  have hR_pos : 0 < R_var := div_pos' (mul_pos' hy hz1) hx
  have h1P : 1 < P := by
    show 1 < 1 / z1
    have h := (lt_div_iff' hz1).mpr (by rw [one_mul']; exact hz11)
    exact h
  have hPQ : P < Q := by
    show 1 / z1 < 1 / y
    have h := (lt_div_iff' hy).mpr (by
      have h1 : 1 / z1 * y < 1 / z1 * z1 := mul_lt_mul_of_pos_left' hyz1 hP_pos
      rw [div_mul_cancel' (ne_of_gt' hz1)] at h1; exact h1)
    exact h
  have h1R : 1 < R_var := (lt_div_iff' hx).mpr (by rw [one_mul']; exact hx_lt_yz1)
  have hu : 0 < u := sub_pos_of_lt' h1P
  have hv : 0 < v := sub_pos_of_lt' hPQ
  have hq : 0 < q := sub_pos_of_lt' h1R
  have hP_eq : 1 + u = P := by
    show 1 + (P - 1) = P; rw [sub_def', add_comm' P (-1), ← add_assoc', add_right_neg', zero_add']
  have hQ_eq : P + v = Q := by
    show P + (Q - P) = Q; rw [sub_def', add_comm' Q (-P), ← add_assoc', add_right_neg', zero_add']
  have hR_eq : 1 + q = R_var := by
    show 1 + (R_var - 1) = R_var; rw [sub_def', add_comm' R_var (-1), ← add_assoc', add_right_neg', zero_add']
  have hPz1 : P * z1 = 1 := div_mul_cancel' (ne_of_gt' hz1)
  have hQy : Q * y = 1 := div_mul_cancel' (ne_of_gt' hy)
  have hPQRx : P * Q * R_var * x = 1 := by
    have hRx : R_var * x = y * z1 := div_mul_cancel' (ne_of_gt' hx)
    rw [mul_assoc' (P * Q) R_var x, hRx, mul_assoc' P Q (y * z1), ← mul_assoc' Q y z1, hQy, one_mul', hPz1]
  have h1mz1_le_u : 1 - z1 ≤ u := by
    have hu_eq : u = (1 - z1) / z1 := by
      show 1 * F.inv z1 - 1 = (1 - z1) * F.inv z1
      rw [sub_mul', mul_inv_cancel' (ne_of_gt' hz1)]
    rw [hu_eq]
    exact (le_div_iff' hz1).mpr (by
      have h := mul_le_mul_of_nonneg_left' (le_of_lt' hz11) (le_of_lt' h1mz1)
      rw [mul_one'] at h; exact h)
  have hq_ge : A / b * (1 - z1) ≤ q := by
    have hq_eq : q = (y * z1 - x) / x := by
      show (y * z1) * F.inv x - 1 = (y * z1 - x) * F.inv x
      rw [sub_mul', mul_inv_cancel' (ne_of_gt' hx)]
    rw [hq_eq]
    have h1 : y * z1 - x ≤ (y * z1 - x) / x :=
      (le_div_iff' hx).mpr (by
        have h := mul_le_mul_of_nonneg_left' (le_of_lt' hx_lt_1) (le_of_lt' hyz1_sub_x_pos)
        rw [mul_one'] at h; exact h)
    exact le_trans' hyz1_sub_x_ge h1
  -- Define Bd, Bn, Cn, bn, An_z1, M_n, D2n matching p2ii_diff
  let Bd := q * P
  let Bn := B * Bd
  let Cn := c * Bd
  let bn := b * Bd
  let An_z1 := a * (Bd * P) + bn
  let M_n := Cn * (P * Q * R_var - 1) - u * (Q * (R_var * Bn))
  let D2n := (d * P + 1) * (Bd * (Q * R_var)) + Cn
  have hBd : 0 < Bd := mul_pos' hq hP_pos
  have hBn : 0 < Bn := mul_pos' hB hBd
  have hCn : 0 < Cn := mul_pos' hc hBd
  have hbn : 0 < bn := mul_pos' hb hBd
  have hAn : 0 < An_z1 := add_pos' (mul_pos' ha (mul_pos' hBd hP_pos)) hbn
  have hD2n : 0 < D2n := add_pos' (mul_pos' (add_pos_of_nonneg_of_pos' (mul_nonneg' hd (le_of_lt' hP_pos)) zero_lt_one')
    (mul_pos' hBd (mul_pos' hQ_pos hR_pos))) hCn
  -- Verify Bn = u * (d * (P*Q*R_var) + 1) + A * (P * (R_var * (P*Q - 1)))
  have hBn_eq : Bn = u * (d * (P * Q * R_var) + 1) + A * (P * (R_var * (P * Q - 1))) := by
    -- Multiply z1 * (d + x + (A + B) * y) = (d + A) + (1 + B) * x by P * P * Q * R_var
    have hmul := congrArg (· * (P * P * Q * R_var)) hstep_mul
    change (z1 * (d + x + c * y)) * (P * P * Q * R_var) = (a + b * x) * (P * P * Q * R_var) at hmul
    -- Simplify using P*z1 = 1, Q*y = 1, P*Q*R_var*x = 1
    have hL : (z1 * (d + x + c * y)) * (P * P * Q * R_var) =
        d * (P * Q * R_var) + 1 + c * (P * R_var) := by
      have h1 : z1 * (P * P * Q * R_var) = P * Q * R_var := by
        rw [mul_assoc' P P Q, mul_assoc' P (P * Q) R_var, ← mul_assoc' z1 P, mul_comm' z1 P, hPz1, one_mul']
      have h2 : (z1 * (d + x + c * y)) * (P * P * Q * R_var) =
          (d + x + c * y) * (P * Q * R_var) := by
        rw [mul_comm' z1 (d + x + c * y), mul_assoc' (d + x + c * y) z1, h1]
      rw [h2, right_distrib', right_distrib']
      have hx1 : x * (P * Q * R_var) = 1 := by rw [mul_comm', hPQRx]
      have hy1 : (c * y) * (P * Q * R_var) = c * (P * R_var) := by
        have hyPQR : y * (P * Q * R_var) = P * R_var := by
          rw [mul_assoc' P Q R_var, mul_comm' y (P * (Q * R_var)), mul_assoc' P (Q * R_var) y,
              mul_comm' (Q * R_var) y, ← mul_assoc' y Q R_var, mul_comm' y Q, hQy, one_mul']
        rw [mul_assoc' c y, hyPQR]
      rw [hx1, hy1]
    have hR : (a + b * x) * (P * P * Q * R_var) = a * (P * P * Q * R_var) + b * P := by
      rw [right_distrib']
      have hbx : (b * x) * (P * P * Q * R_var) = b * P := by
        have hxPP : x * (P * P * Q * R_var) = P := by
          have hre : P * P * Q * R_var = P * (P * Q * R_var) := by
            rw [mul_assoc' P P Q, mul_assoc' P (P * Q) R_var]
          rw [hre, mul_comm' P (P * Q * R_var), ← mul_assoc' x (P * Q * R_var) P,
              mul_comm' x (P * Q * R_var), hPQRx, one_mul']
        rw [mul_assoc' b x, hxPP]
      rw [hbx]
    rw [hL, hR] at hmul
    -- Now solve for Bn = B * (q * P) from hmul using P = 1 + u, R_var = 1 + q
    have h1 : B * (q * P) + (a * (P * P * Q * R_var) + b * P) =
        (u * (d * (P * Q * R_var) + 1) + A * (P * (R_var * (P * Q - 1)))) +
        (d * (P * Q * R_var) + 1 + c * (P * R_var)) := by
      have hB_pc : B * (q * P) + B * P = B * (P * R_var) := by
        rw [← left_distrib', mul_comm' q P, ← hR_eq, left_distrib' P 1 q, mul_one', add_comm' P (P * q)]
      have hd_pc : d * (P * P * Q * R_var) = u * (d * (P * Q * R_var)) + d * (P * Q * R_var) := by
        have hP2 : P * P * Q * R_var = (u + 1) * (P * Q * R_var) := by
          rw [add_comm' u 1, hP_eq, mul_assoc' P P Q, mul_assoc' P (P * Q) R_var]
        rw [hP2, right_distrib', one_mul', left_distrib', mul_comm' d (u * (P * Q * R_var)),
            mul_assoc' u (P * Q * R_var) d, mul_comm' (P * Q * R_var) d]
      have hA_pc : A * (P * P * Q * R_var) = A * (P * (R_var * (P * Q - 1))) + A * (P * R_var) := by
        rw [← left_distrib', ← left_distrib', mul_sub', mul_one', sub_def', add_assoc',
            add_left_neg', add_zero', mul_comm' R_var (P * Q), ← mul_assoc' P (P * Q) R_var,
            ← mul_assoc' P P Q]
      have h1_pc : P = u * 1 + 1 := by rw [mul_one', add_comm', hP_eq]
      have hLHS_exp : B * (q * P) + (a * (P * P * Q * R_var) + b * P) =
          (B * (q * P) + B * P) + (d * (P * P * Q * R_var) + A * (P * P * Q * R_var)) + P := by
        show B * (q * P) + ((d + A) * (P * P * Q * R_var) + (1 + B) * P) = _
        rw [right_distrib' d A, right_distrib' (1 : R) B, one_mul']
        exact add5_reorder _ _ _ _ _
      have hRHS_exp : (u * (d * (P * Q * R_var) + 1) + A * (P * (R_var * (P * Q - 1)))) +
          (d * (P * Q * R_var) + 1 + c * (P * R_var)) =
          B * (P * R_var) + ((u * (d * (P * Q * R_var)) + d * (P * Q * R_var)) +
            (A * (P * (R_var * (P * Q - 1))) + A * (P * R_var))) + (u * 1 + 1) := by
        show (u * (d * (P * Q * R_var) + 1) + A * (P * (R_var * (P * Q - 1)))) +
          (d * (P * Q * R_var) + 1 + (A + B) * (P * R_var)) = _
        rw [left_distrib' u, right_distrib' A B]
        exact add7_reorder _ _ _ _ _ _ _
      rw [hLHS_exp, hRHS_exp, hB_pc, hd_pc, hA_pc, h1_pc]
    rw [hmul] at h1
    have h2 := congrArg (· - (a * (P * P * Q * R_var) + b * P)) h1
    change (B * (q * P) + (a * (P * P * Q * R_var) + b * P)) - (a * (P * P * Q * R_var) + b * P) =
      ((u * (d * (P * Q * R_var) + 1) + A * (P * (R_var * (P * Q - 1)))) +
       (a * (P * P * Q * R_var) + b * P)) - (a * (P * P * Q * R_var) + b * P) at h2
    rw [sub_def', add_assoc', add_right_neg', add_zero',
        sub_def', add_assoc', add_right_neg', add_zero'] at h2
    exact h2
  have hCn_eq : Cn = A * Bd + Bn := by
    show (A + B) * Bd = A * Bd + B * Bd; exact right_distrib' A B Bd
  have hbn_eq : bn = Bd + Bn := by
    show (1 + B) * Bd = Bd + B * Bd; rw [right_distrib', one_mul']
  have ha_bz1_eq : a + b * z1 = An_z1 / (Bd * P) := by
    have hmul : (a + b * z1) * (Bd * P) = An_z1 := by
      rw [right_distrib', mul_assoc' b z1 (Bd * P), mul_comm' Bd P, ← mul_assoc' z1 P Bd,
          mul_comm' z1 P, hPz1, one_mul', mul_comm' P Bd]
    have h1 := congrArg (· * F.inv (Bd * P)) hmul
    change ((a + b * z1) * (Bd * P)) * F.inv (Bd * P) = An_z1 / (Bd * P) at h1
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' (mul_pos' hBd hP_pos)), mul_one'] at h1
    exact h1
  have hD2_eq : d + z1 + c * x = D2n / (Bd * P * Q * R_var) := by
    have hmul : (d + z1 + c * x) * (Bd * P * Q * R_var) = D2n := by
      have hre : Bd * P * Q * R_var = (Bd * (Q * R_var)) * P := by
        rw [mul_assoc' Bd P Q, mul_assoc' Bd (P * Q) R_var, mul_comm' P Q,
            mul_assoc' Q P R_var, mul_comm' P R_var, ← mul_assoc' Q R_var P, ← mul_assoc' Bd (Q * R_var) P]
      have hre2 : Bd * P * Q * R_var = Bd * (P * Q * R_var) := by
        rw [mul_assoc' Bd P Q, mul_assoc' Bd (P * Q) R_var]
      rw [right_distrib', right_distrib']
      have t1 : d * (Bd * P * Q * R_var) = (d * P) * (Bd * (Q * R_var)) := by
        rw [hre, mul_comm' (Bd * (Q * R_var)) P, ← mul_assoc' d P]
      have t2 : z1 * (Bd * P * Q * R_var) = 1 * (Bd * (Q * R_var)) := by
        rw [hre, mul_comm' (Bd * (Q * R_var)) P, ← mul_assoc' z1 P, mul_comm' z1 P, hPz1]
      have t3 : (c * x) * (Bd * P * Q * R_var) = Cn := by
        rw [hre2, mul_assoc' c x, mul_comm' Bd (P * Q * R_var), ← mul_assoc' x (P * Q * R_var) Bd,
            mul_comm' x (P * Q * R_var), hPQRx, one_mul']
      rw [t1, t2, t3, ← right_distrib']
    have h1 := congrArg (· * F.inv (Bd * P * Q * R_var)) hmul
    change ((d + z1 + c * x) * (Bd * P * Q * R_var)) * F.inv (Bd * P * Q * R_var) =
      D2n / (Bd * P * Q * R_var) at h1
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hBd hP_pos) hQ_pos) hR_pos)),
        mul_one'] at h1
    exact h1
  have hz2_eq : z2 = (An_z1 * (Q * R_var)) / D2n := by
    show (a + b * z1) / (d + z1 + c * x) = _
    rw [ha_bz1_eq, hD2_eq]
    have hAn_re : An_z1 / (Bd * P) = (An_z1 * (Q * R_var)) / (Bd * P * Q * R_var) := by
      have hmul : (An_z1 / (Bd * P)) * (Bd * P * Q * R_var) = An_z1 * (Q * R_var) := by
        rw [mul_assoc' (Bd * P) Q R_var, ← mul_assoc' (An_z1 / (Bd * P)) (Bd * P) (Q * R_var),
            div_mul_cancel' (ne_of_gt' (mul_pos' hBd hP_pos))]
      have h1 := congrArg (· * F.inv (Bd * P * Q * R_var)) hmul
      change ((An_z1 / (Bd * P)) * (Bd * P * Q * R_var)) * F.inv (Bd * P * Q * R_var) = _ at h1
      rw [mul_assoc', mul_inv_cancel' (ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hBd hP_pos) hQ_pos) hR_pos)),
          mul_one'] at h1
      exact h1
    rw [hAn_re]
    exact div_div_cancel_right' (ne_of_gt' hD2n)
      (ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hBd hP_pos) hQ_pos) hR_pos))
  have hz2_sub_1 : z2 - 1 = M_n / D2n := by
    rw [hz2_eq]
    have hnum : An_z1 * (Q * R_var) - D2n = M_n := by
      have hAn_d : An_z1 = (d + A) * (Bd * P) + bn := rfl
      have hD2_d : D2n = (d * P + 1) * (Bd * (Q * R_var)) + Cn := rfl
      have hMn_d : M_n = Cn * (P * Q * R_var - 1) - u * (Q * (R_var * Bn)) := rfl
      rw [hAn_d, hD2_d, hMn_d, hbn_eq, hCn_eq, mul_assoc' P Q R_var, ← mul_assoc' Q R_var Bn]
      exact hz2_sub_1_num_eq A d Bd Bn P (Q * R_var) u hP_eq
    rw [← hnum]
    show (An_z1 * (Q * R_var)) * F.inv D2n - 1 = (An_z1 * (Q * R_var) - D2n) * F.inv D2n
    rw [sub_mul', mul_inv_cancel' (ne_of_gt' hD2n)]
  have hz2_sub_x : z2 - x = (An_z1 * (P * (Q * Q * (R_var * R_var))) - D2n) / (P * Q * R_var * D2n) := by
    have hx_eq : x = 1 / (P * Q * R_var) := by
      have h1 := congrArg (· * F.inv (P * Q * R_var)) hPQRx
      change (P * Q * R_var * x) * F.inv (P * Q * R_var) = 1 / (P * Q * R_var) at h1
      rw [mul_comm' (P * Q * R_var) x, mul_assoc',
          mul_inv_cancel' (ne_of_gt' (mul_pos' (mul_pos' hP_pos hQ_pos) hR_pos)), mul_one'] at h1
      exact h1
    have hprod : An_z1 * (Q * R_var) * (P * Q * R_var) = An_z1 * (P * (Q * Q * (R_var * R_var))) := by
      have h1 : (Q * R_var) * (P * Q * R_var) = P * (Q * Q * (R_var * R_var)) := by
        rw [mul_assoc' P Q R_var, mul_comm' (Q * R_var) (P * (Q * R_var)), mul_assoc' P (Q * R_var) (Q * R_var),
            swap4' Q R_var Q R_var]
      rw [mul_assoc' An_z1 (Q * R_var) (P * Q * R_var), h1]
    rw [hz2_eq, hx_eq, div_sub_div' (ne_of_gt' hD2n) (ne_of_gt' (mul_pos' (mul_pos' hP_pos hQ_pos) hR_pos)),
        one_mul', mul_comm' D2n (P * Q * R_var), hprod]
  -- Apply Vlyness_step_eq to both steps and clear common denominator Den_big!
  have hstep1 := Vlyness_step_eq hA hB hd hx hy
  have hstep2 := Vlyness_step_eq hA hB hd hz1 hx
  have hdecomp : Vlyness r s x y - Vlyness r s z2 z1 =
      (d + z1) * (z1 + r) / (c * z1 * x * z2) * ((z2 - 1) * (z2 - x)) -
      (d + x) * (x + r) / (c * x * y * z1) * ((1 - z1) * (z1 - y)) := by
    have h1 : Vlyness r s x y - Vlyness r s z2 z1 =
        -(Vlyness r s z2 z1 - Vlyness r s z1 x) - (Vlyness r s z1 x - Vlyness r s x y) := by
      rw [sub_def', sub_def', sub_def', sub_def', neg_add', neg_neg',
          add_comm' (-(Vlyness r s z2 z1)) (Vlyness r s z1 x),
          add_assoc' (Vlyness r s z1 x), neg_add', neg_neg',
          add_comm' (-(Vlyness r s z1 x)) (Vlyness r s x y),
          ← add_assoc' (Vlyness r s z1 x), add_comm' (Vlyness r s z1 x),
          add_assoc' (-(Vlyness r s z2 z1)),
          add_comm' (Vlyness r s x y) (-(Vlyness r s z1 x)),
          ← add_assoc' (Vlyness r s z1 x) (-(Vlyness r s z1 x)),
          add_right_neg', zero_add', add_comm']
    have h2 : -((z2 - 1) * (x - z2)) = (z2 - 1) * (z2 - x) := by
      rw [← mul_neg', sub_def' x z2, neg_add', neg_neg', add_comm', ← sub_def']
    have h3 : (z1 - 1) * (y - z1) = (1 - z1) * (z1 - y) := by
      have ha' : z1 - 1 = -(1 - z1) := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      have hb' : y - z1 = -(z1 - y) := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [ha', hb', neg_mul', mul_neg', neg_neg']
    rw [h1, hstep2, hstep1, ← mul_neg', h2, h3]
  -- Common denominator Den = c * z1 * x * (P*P*P*P) * (Q*Q) * (R_var*R_var) * Cn * An_z1 * D2n
  let P2 := P * P
  let Q2 := Q * Q
  let R2 := R_var * R_var
  let Den := c * z1 * x * (P2 * P2) * Q2 * R2 * Cn * An_z1 * D2n
  have hP2 : 0 < P2 := mul_pos' hP_pos hP_pos
  have hQ2 : 0 < Q2 := mul_pos' hQ_pos hQ_pos
  have hR2 : 0 < R2 := mul_pos' hR_pos hR_pos
  have hDen : 0 < Den :=
    mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hc hz1) hx)
      (mul_pos' hP2 hP2)) hQ2) hR2) hCn) hAn) hD2n
  -- Compact certificate: (V(x,y) - V(z2,z1)) * Den = fR - fL >= (Cn + P*Bn) * (fR_s - fL_s)
  have hpoly_nonneg : 0 ≤ eval5 p2ii_diff A d u v q :=
    eval5_ok5 p2ii_diff (le_of_lt' hA) hd (le_of_lt' hu) (le_of_lt' hv) (le_of_lt' hq) hchk_2ii
  have hident_small :
      P * ((d * P + 1) * (M_n * (An_z1 * (P * (Q2 * R2)) - D2n))) -
      u * (v * ((Q * R_var) * ((d * (P * Q * R_var) + 1) * (An_z1 * D2n)))) -
      ofNatR 6 * (((u * u) * (u * u)) * q) = eval5 p2ii_diff A d u v q := by
    simp only [p2ii_diff, eval5_add5, eval5_sub5, eval5_mul5, eval5_dC1, eval5_dC6,
      eval5_dV0, eval5_dV1, eval5_dV2, eval5_dV3, eval5_dV4]
    rw [hP_eq, hQ_eq, hR_eq]
    have hBn_sub : u * (d * (P * Q * R_var) + 1) + A * (P * (R_var * (P * Q - 1))) = Bn := hBn_eq.symm
    have hCn_sub : A * (q * P) + Bn = Cn := hCn_eq.symm
    have hbn_sub : q * P + Bn = bn := hbn_eq.symm
    rw [hBn_sub, hCn_sub, hbn_sub]
  have hident_raw : (Vlyness r s x y - Vlyness r s z2 z1) * Den =
      P * ((d * P + 1) * ((Cn + P * Bn) * (M_n * (An_z1 * (P * (Q2 * R2)) - D2n)))) -
      u * (v * ((d * (P * Q * R_var) + 1) * ((Cn + P * Q * R_var * Bn) * (An_z1 * D2n)))) := by
    -- Show Term1 * Den = fR and Term2 * Den = fL
    have hr_eq : r = Bn / Cn := by
      show B / c = (B * Bd) / (c * Bd)
      have h1 : B / c = (B / (1 / Bd)) / (c / (1 / Bd)) := by
        exact (div_div_cancel_right' (ne_of_gt' hc) (ne_of_gt' (div_pos' zero_lt_one' hBd))).symm
      -- Simpler: (B * Bd) / (c * Bd) * c = B
      have hmul : (B * Bd) / (c * Bd) * c = B := by
        have h2 : ((B * Bd) / (c * Bd) * c) * Bd = B * Bd := by
          rw [mul_assoc' ((B * Bd) / (c * Bd)) c Bd, div_mul_cancel' (ne_of_gt' hCn)]
        have h3 := congrArg (· * F.inv Bd) h2
        change (((B * Bd) / (c * Bd) * c) * Bd) * F.inv Bd = (B * Bd) * F.inv Bd at h3
        rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hBd), mul_one',
            mul_assoc', mul_inv_cancel' (ne_of_gt' hBd), mul_one'] at h3
        exact h3
      have h4 := congrArg (· * F.inv c) hmul
      change ((B * Bd) / (c * Bd) * c) * F.inv c = B / c at h4
      rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hc), mul_one'] at h4
      exact h4.symm
    -- Term 1: (d+z1)*(z1+r)/(c*z1*x*z2) * ((z2-1)*(z2-x)) * Den = fR
    have hT1 : (d + z1) * (z1 + r) / (c * z1 * x * z2) * ((z2 - 1) * (z2 - x)) * Den =
        P * ((d * P + 1) * ((Cn + P * Bn) * (M_n * (An_z1 * (P * (Q2 * R2)) - D2n)))) := by
      -- Multiply both sides by (c * z1 * x * z2) * D2n * (P * Q * R_var * D2n) * Cn?
      -- Even simpler: compute each factor with its denominator cleared!
      have hd1 : (d + z1) * P = d * P + 1 := by rw [right_distrib', mul_comm' z1 P, hPz1]
      have hz1r : (z1 + r) * (P * Cn) = Cn + P * Bn := by
        rw [hr_eq, right_distrib', ← mul_assoc' z1 P Cn, mul_comm' z1 P, hPz1, one_mul',
            mul_comm' P Cn, ← mul_assoc' (Bn / Cn) Cn P, div_mul_cancel' (ne_of_gt' hCn), mul_comm' Bn P]
      have hDen1 : Den = (c * z1 * x) * (An_z1 * (Q * R_var)) * (P * Q * R_var * D2n) * (P * Cn) * P * P := by
        -- Pure commutative-associative check on 7 factors: (c*z1*x, P, Q, R_var, Cn, An_z1, D2n)
        -- Split Den = (c*z1*x) * ((P2*P2)*Q2*R2*Cn*An_z1*D2n)
        have hczx : Den = (c * z1 * x) * (P2 * P2 * Q2 * R2 * Cn * An_z1 * D2n) := by
          show c * z1 * x * (P2 * P2) * Q2 * R2 * Cn * An_z1 * D2n = _
          rw [mul_assoc' (c * z1 * x) (P2 * P2) Q2, mul_assoc' (c * z1 * x) (P2 * P2 * Q2) R2,
              mul_assoc' (c * z1 * x) (P2 * P2 * Q2 * R2) Cn,
              mul_assoc' (c * z1 * x) (P2 * P2 * Q2 * R2 * Cn) An_z1,
              mul_assoc' (c * z1 * x) (P2 * P2 * Q2 * R2 * Cn * An_z1) D2n]
        have hR' : (c * z1 * x) * (An_z1 * (Q * R_var)) * (P * Q * R_var * D2n) * (P * Cn) * P * P =
            (c * z1 * x) * ((An_z1 * (Q * R_var)) * (P * Q * R_var * D2n) * (P * Cn) * P * P) := by
          rw [mul_assoc' (c * z1 * x) (An_z1 * (Q * R_var)),
              mul_assoc' (c * z1 * x) ((An_z1 * (Q * R_var)) * (P * Q * R_var * D2n)),
              mul_assoc' (c * z1 * x) ((An_z1 * (Q * R_var)) * (P * Q * R_var * D2n) * (P * Cn)),
              mul_assoc' (c * z1 * x) ((An_z1 * (Q * R_var)) * (P * Q * R_var * D2n) * (P * Cn) * P)]
        rw [hczx, hR']
        have hQR2 : Q2 * R2 = (Q * R_var) * (Q * R_var) := (swap4' Q R_var Q R_var).symm
        have hPQR' : P * Q * R_var = P * (Q * R_var) := mul_assoc' P Q R_var
        have hcore : P2 * P2 * Q2 * R2 * Cn * An_z1 * D2n =
            An_z1 * (Q * R_var) * (P * Q * R_var * D2n) * (P * Cn) * P * P := by
          rw [mul_assoc' (P2 * P2) Q2 R2, hQR2, hPQR']
          exact mon_den1_eq P (Q * R_var) Cn An_z1 D2n
        rw [hcore]
      -- Substitute z2 = An_z1*(Q*R_var)/D2n, z2 - 1 = M_n/D2n, z2 - x = (...)/(P*Q*R_var*D2n)
      rw [hz2_sub_1, hz2_sub_x, hz2_eq]
      -- Multiply LHS by 1 = ... via clearing denominators directly
      have hczx_ne : c * z1 * x ≠ 0 := ne_of_gt' (mul_pos' (mul_pos' hc hz1) hx)
      have hAnQR_ne : An_z1 * (Q * R_var) ≠ 0 := ne_of_gt' (mul_pos' hAn (mul_pos' hQ_pos hR_pos))
      have hD2n_ne : D2n ≠ 0 := ne_of_gt' hD2n
      have hPQRD_ne : P * Q * R_var * D2n ≠ 0 :=
        ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hP_pos hQ_pos) hR_pos) hD2n)
      have hdiv_z2 : (d + z1) * (z1 + r) / (c * z1 * x * (An_z1 * (Q * R_var) / D2n)) *
          ((M_n / D2n) * ((An_z1 * (P * (Q2 * R2)) - D2n) / (P * Q * R_var * D2n))) *
          ((c * z1 * x) * (An_z1 * (Q * R_var)) * (P * Q * R_var * D2n)) =
          (d + z1) * (z1 + r) * (M_n * (An_z1 * (P * (Q2 * R2)) - D2n)) := by
        -- Prove by multiplying both sides by D2n * (c*z1*x * (An_z1*(Q*R_var)/D2n)) * (P*Q*R_var*D2n)
        -- Actually even cleaner: use div_mul_div' twice!
        have hprod1 : (M_n / D2n) * ((An_z1 * (P * (Q2 * R2)) - D2n) / (P * Q * R_var * D2n)) =
            (M_n * (An_z1 * (P * (Q2 * R2)) - D2n)) / (D2n * (P * Q * R_var * D2n)) :=
          div_mul_div' _ _ _ _ hD2n_ne hPQRD_ne
        have hczx_z2 : c * z1 * x * (An_z1 * (Q * R_var) / D2n) =
            (c * z1 * x * (An_z1 * (Q * R_var))) / D2n := by
          change c * z1 * x * (An_z1 * (Q * R_var) * F.inv D2n) = _
          rw [← mul_assoc']; rfl
        have hczx_z2_ne : (c * z1 * x * (An_z1 * (Q * R_var))) / D2n ≠ 0 :=
          ne_of_gt' (div_pos' (mul_pos' (mul_pos' (mul_pos' hc hz1) hx) (mul_pos' hAn (mul_pos' hQ_pos hR_pos))) hD2n)
        rw [hprod1, hczx_z2,
            div_mul_div' _ _ _ _ hczx_z2_ne (ne_of_gt' (mul_pos' hD2n (mul_pos' (mul_pos' (mul_pos' hP_pos hQ_pos) hR_pos) hD2n)))]
        have hden_cancel : (c * z1 * x * (An_z1 * (Q * R_var))) / D2n * (D2n * (P * Q * R_var * D2n)) =
            (c * z1 * x) * (An_z1 * (Q * R_var)) * (P * Q * R_var * D2n) := by
          rw [← mul_assoc' ((c * z1 * x * (An_z1 * (Q * R_var))) / D2n) D2n (P * Q * R_var * D2n),
              div_mul_cancel' hD2n_ne]
        rw [hden_cancel]
        exact div_mul_cancel' (ne_of_gt' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hc hz1) hx)
          (mul_pos' hAn (mul_pos' hQ_pos hR_pos))) (mul_pos' (mul_pos' (mul_pos' hP_pos hQ_pos) hR_pos) hD2n)))
      rw [hDen1,
          ← mul_assoc' _ ((c * z1 * x) * (An_z1 * (Q * R_var)) * (P * Q * R_var * D2n) * (P * Cn) * P) P,
          ← mul_assoc' _ ((c * z1 * x) * (An_z1 * (Q * R_var)) * (P * Q * R_var * D2n) * (P * Cn)) P,
          ← mul_assoc' _ ((c * z1 * x) * (An_z1 * (Q * R_var)) * (P * Q * R_var * D2n)) (P * Cn),
          hdiv_z2]
      -- Now match (d+z1)*(z1+r)*(M_n*(...)) * (P*Cn) * P * P = P*((d*P+1)*((Cn+P*Bn)*(M_n*(...))))
      rw [← hd1, ← hz1r]
      exact mon_t1_eq (d + z1) (z1 + r) (M_n * (An_z1 * (P * (Q2 * R2)) - D2n)) (P * Cn) P
    -- Term 2: (d+x)*(x+r)/(c*x*y*z1) * ((1-z1)*(z1-y)) * Den = fL
    have hT2 : (d + x) * (x + r) / (c * x * y * z1) * ((1 - z1) * (z1 - y)) * Den =
        u * (v * ((d * (P * Q * R_var) + 1) * ((Cn + P * Q * R_var * Bn) * (An_z1 * D2n)))) := by
      have hdx : (d + x) * (P * Q * R_var) = d * (P * Q * R_var) + 1 := by
        rw [right_distrib', mul_comm' x (P * Q * R_var), hPQRx]
      have hxr : (x + r) * (P * Q * R_var * Cn) = Cn + P * Q * R_var * Bn := by
        rw [hr_eq, right_distrib', ← mul_assoc' x (P * Q * R_var) Cn, mul_comm' x (P * Q * R_var),
            hPQRx, one_mul', mul_comm' (P * Q * R_var) Cn, ← mul_assoc' (Bn / Cn) Cn (P * Q * R_var),
            div_mul_cancel' (ne_of_gt' hCn), mul_comm' Bn (P * Q * R_var)]
      have h1mz1_P : (1 - z1) * P = u := by
        rw [sub_mul', one_mul', mul_comm' z1 P, hPz1]
      have hz1my_PQ : (z1 - y) * (P * Q) = v := by
        rw [sub_mul', ← mul_assoc' z1 P Q, mul_comm' z1 P, hPz1, one_mul',
            mul_comm' P Q, ← mul_assoc' y Q P, mul_comm' y Q, hQy, one_mul']
      have hDen2 : Den = (c * x * y * z1) * (P * Q * R_var) * (P * Q * R_var * Cn) * P * (P * Q) * (An_z1 * D2n) := by
        have hczx : c * z1 * x = (c * x * y * z1) * Q := by
          rw [mul_assoc' (c * x) y z1, mul_comm' y z1, ← mul_assoc' (c * x) z1 y,
              mul_assoc' (c * x * z1) y Q, mul_comm' y Q, hQy, mul_one',
              mul_assoc' c x z1, mul_comm' x z1, ← mul_assoc' c z1 x]
        show c * z1 * x * (P2 * P2) * Q2 * R2 * Cn * An_z1 * D2n = _
        rw [hczx]
        have hL' : (c * x * y * z1) * Q * (P2 * P2) * Q2 * R2 * Cn * An_z1 * D2n =
            (c * x * y * z1) * (Q * (P2 * P2) * Q2 * R2 * Cn * (An_z1 * D2n)) := by
          rw [mul_assoc' (c * x * y * z1) Q (P2 * P2), mul_assoc' (c * x * y * z1) (Q * (P2 * P2)) Q2,
              mul_assoc' (c * x * y * z1) (Q * (P2 * P2) * Q2) R2,
              mul_assoc' (c * x * y * z1) (Q * (P2 * P2) * Q2 * R2) Cn,
              mul_assoc' (c * x * y * z1) (Q * (P2 * P2) * Q2 * R2 * Cn) An_z1,
              mul_assoc' (c * x * y * z1) (Q * (P2 * P2) * Q2 * R2 * Cn * An_z1) D2n,
              mul_assoc' (Q * (P2 * P2) * Q2 * R2 * Cn) An_z1 D2n]
        have hR' : (c * x * y * z1) * (P * Q * R_var) * (P * Q * R_var * Cn) * P * (P * Q) * (An_z1 * D2n) =
            (c * x * y * z1) * ((P * Q * R_var) * (P * Q * R_var * Cn) * P * (P * Q) * (An_z1 * D2n)) := by
          rw [mul_assoc' (c * x * y * z1) (P * Q * R_var),
              mul_assoc' (c * x * y * z1) ((P * Q * R_var) * (P * Q * R_var * Cn)),
              mul_assoc' (c * x * y * z1) ((P * Q * R_var) * (P * Q * R_var * Cn) * P),
              mul_assoc' (c * x * y * z1) ((P * Q * R_var) * (P * Q * R_var * Cn) * P * (P * Q))]
        rw [hL', hR', mon_den2_eq P Q R_var Cn]
      rw [hDen2]
      have hcancel2 : (d + x) * (x + r) / (c * x * y * z1) * ((1 - z1) * (z1 - y)) *
          ((c * x * y * z1) * (P * Q * R_var) * (P * Q * R_var * Cn) * P * (P * Q) * (An_z1 * D2n)) =
          (d + x) * (x + r) * ((1 - z1) * (z1 - y)) *
          ((P * Q * R_var) * (P * Q * R_var * Cn) * P * (P * Q) * (An_z1 * D2n)) := by
        have hre : (c * x * y * z1) * (P * Q * R_var) * (P * Q * R_var * Cn) * P * (P * Q) * (An_z1 * D2n) =
            (c * x * y * z1) * ((P * Q * R_var) * (P * Q * R_var * Cn) * P * (P * Q) * (An_z1 * D2n)) := by
          rw [mul_assoc' (c * x * y * z1) (P * Q * R_var),
              mul_assoc' (c * x * y * z1) ((P * Q * R_var) * (P * Q * R_var * Cn)),
              mul_assoc' (c * x * y * z1) ((P * Q * R_var) * (P * Q * R_var * Cn) * P),
              mul_assoc' (c * x * y * z1) ((P * Q * R_var) * (P * Q * R_var * Cn) * P * (P * Q))]
        rw [hre, mul_assoc' ((d + x) * (x + r) / (c * x * y * z1)) ((1 - z1) * (z1 - y)),
            mul_comm' ((1 - z1) * (z1 - y)) ((c * x * y * z1) * _),
            ← mul_assoc' ((d + x) * (x + r) / (c * x * y * z1)) ((c * x * y * z1) * _),
            ← mul_assoc' ((d + x) * (x + r) / (c * x * y * z1)) (c * x * y * z1),
            div_mul_cancel' (ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hc hx) hy) hz1)),
            mul_assoc' ((d + x) * (x + r)) _ ((1 - z1) * (z1 - y)),
            mul_comm' _ ((1 - z1) * (z1 - y)),
            ← mul_assoc' ((d + x) * (x + r)) ((1 - z1) * (z1 - y))]
      rw [hcancel2, ← hdx, ← hxr, ← h1mz1_P, ← hz1my_PQ]
      have hmatch : (d + x) * (x + r) * ((1 - z1) * (z1 - y)) *
          ((P * Q * R_var) * (P * Q * R_var * Cn) * P * (P * Q) * (An_z1 * D2n)) =
          ((1 - z1) * P) * (((z1 - y) * (P * Q)) * (((d + x) * (P * Q * R_var)) *
            (((x + r) * (P * Q * R_var * Cn)) * (An_z1 * D2n)))) := by
        have h1 : (d + x) * (x + r) * ((1 - z1) * (z1 - y)) *
            ((P * Q * R_var) * (P * Q * R_var * Cn) * P * (P * Q)) =
            ((1 - z1) * P) * (((z1 - y) * (P * Q)) * (((d + x) * (P * Q * R_var)) *
              ((x + r) * (P * Q * R_var * Cn)))) := by
          rw [mul_assoc' ((P * Q * R_var) * (P * Q * R_var * Cn)) P (P * Q),
              swap4' ((d + x) * (x + r)) ((1 - z1) * (z1 - y))
              ((P * Q * R_var) * (P * Q * R_var * Cn)) (P * (P * Q)),
              swap4' (d + x) (x + r) (P * Q * R_var) (P * Q * R_var * Cn),
              swap4' (1 - z1) (z1 - y) P (P * Q),
              mul_comm' (((d + x) * (P * Q * R_var)) * ((x + r) * (P * Q * R_var * Cn)))
                (((1 - z1) * P) * ((z1 - y) * (P * Q))),
              mul_assoc' ((1 - z1) * P) ((z1 - y) * (P * Q))]
        rw [← mul_assoc' ((d + x) * (x + r) * ((1 - z1) * (z1 - y)))
              ((P * Q * R_var) * (P * Q * R_var * Cn) * P * (P * Q)) (An_z1 * D2n),
            h1, mul_assoc' ((1 - z1) * P), mul_assoc' ((z1 - y) * (P * Q)),
            mul_assoc' ((d + x) * (P * Q * R_var))]
      exact hmatch
    rw [hdecomp, sub_mul', hT1, hT2]
  -- Factor out (Cn + P*Bn) using Cn + P*Q*R_var*Bn <= (Q*R_var)*(Cn + P*Bn) and u <= Cn + P*Bn
  have hge_num : ofNatR 6 * (u * ((u * u) * (u * u)) * q) ≤ (Vlyness r s x y - Vlyness r s z2 z1) * Den := by
    rw [hident_raw]
    have h1leQR : 1 ≤ Q * R_var := by
      have h1P : 1 ≤ P := by rw [← hP_eq]; have := add_le_add_left' (le_of_lt' hu) (1 : R); rw [add_zero'] at this; exact this
      have h1Q : 1 ≤ Q := le_trans' h1P (by rw [← hQ_eq]; have := add_le_add_left' (le_of_lt' hv) P; rw [add_zero'] at this; exact this)
      have h1R : 1 ≤ R_var := by rw [← hR_eq]; have := add_le_add_left' (le_of_lt' hq) (1 : R); rw [add_zero'] at this; exact this
      have := mul_le_mul_of_nonneg_right' h1Q (le_of_lt' hR_pos); rw [one_mul'] at this; exact le_trans' h1R this
    have hCn_le : Cn + P * Q * R_var * Bn ≤ (Q * R_var) * (Cn + P * Bn) := by
      rw [left_distrib' (Q * R_var) Cn (P * Bn)]
      have h1 : Cn ≤ (Q * R_var) * Cn := by
        have := mul_le_mul_of_nonneg_right' h1leQR (le_of_lt' hCn); rw [one_mul'] at this; exact this
      have h2 : P * Q * R_var * Bn = (Q * R_var) * (P * Bn) := by
        rw [mul_assoc' P Q R_var, mul_comm' P (Q * R_var), mul_assoc' (Q * R_var) P Bn]
      rw [h2]; exact add_le_add_right' h1 _
    have hT2_le : u * (v * ((d * (P * Q * R_var) + 1) * ((Cn + P * Q * R_var * Bn) * (An_z1 * D2n)))) ≤
        (Cn + P * Bn) * (u * (v * ((Q * R_var) * ((d * (P * Q * R_var) + 1) * (An_z1 * D2n))))) := by
      have hnonneg_rest : 0 ≤ u * v * (d * (P * Q * R_var) + 1) * (An_z1 * D2n) :=
        mul_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' hu) (le_of_lt' hv))
          (le_of_lt' (add_pos_of_nonneg_of_pos' (mul_nonneg' hd (le_of_lt' (mul_pos' (mul_pos' hP_pos hQ_pos) hR_pos))) zero_lt_one')))
          (le_of_lt' (mul_pos' hAn hD2n))
      have hstep := mul_le_mul_of_nonneg_right' hCn_le hnonneg_rest
      have hL : (Cn + P * Q * R_var * Bn) * (u * v * (d * (P * Q * R_var) + 1) * (An_z1 * D2n)) =
          u * (v * ((d * (P * Q * R_var) + 1) * ((Cn + P * Q * R_var * Bn) * (An_z1 * D2n)))) := by
        let pL := sMul pV0 (sMul (sMul (sMul pV1 pV2) pV3) pV4)
        let pR := sMul pV1 (sMul pV2 (sMul pV3 (sMul pV0 pV4)))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := Cn + P * Q * R_var * Bn) (x1 := u) (x2 := v)
          (x3 := d * (P * Q * R_var) + 1) (x4 := An_z1 * D2n) hchk
        simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
      have hR : ((Q * R_var) * (Cn + P * Bn)) * (u * v * (d * (P * Q * R_var) + 1) * (An_z1 * D2n)) =
          (Cn + P * Bn) * (u * (v * ((Q * R_var) * ((d * (P * Q * R_var) + 1) * (An_z1 * D2n))))) := by
        rw [mul_comm' (Q * R_var) (Cn + P * Bn), mul_assoc' (Cn + P * Bn) (Q * R_var)]
        have hinner : (Q * R_var) * (u * v * (d * (P * Q * R_var) + 1) * (An_z1 * D2n)) =
            u * (v * ((Q * R_var) * ((d * (P * Q * R_var) + 1) * (An_z1 * D2n)))) := by
          let pL := sMul pV0 (sMul (sMul (sMul pV1 pV2) pV3) pV4)
          let pR := sMul pV1 (sMul pV2 (sMul pV0 (sMul pV3 pV4)))
          have hchk : sSub pL pR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := Q * R_var) (x1 := u) (x2 := v)
            (x3 := d * (P * Q * R_var) + 1) (x4 := An_z1 * D2n) hchk
          simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev; exact hev
        rw [hinner]
      rw [hL, hR] at hstep; exact hstep
    have hT1_eq : P * ((d * P + 1) * ((Cn + P * Bn) * (M_n * (An_z1 * (P * (Q2 * R2)) - D2n)))) =
        (Cn + P * Bn) * (P * ((d * P + 1) * (M_n * (An_z1 * (P * (Q2 * R2)) - D2n)))) := by
      let pL := sMul pV0 (sMul pV1 (sMul pV2 pV3))
      let pR := sMul pV2 (sMul pV0 (sMul pV1 pV3))
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := P) (x1 := d * P + 1) (x2 := Cn + P * Bn)
        (x3 := M_n * (An_z1 * (P * (Q2 * R2)) - D2n)) (x4 := 0) hchk
      simp only [pL, pR, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3] at hev; exact hev
    have hsub_ge : (Cn + P * Bn) * (ofNatR 6 * (((u * u) * (u * u)) * q)) ≤
        P * ((d * P + 1) * ((Cn + P * Bn) * (M_n * (An_z1 * (P * (Q2 * R2)) - D2n)))) -
        u * (v * ((d * (P * Q * R_var) + 1) * ((Cn + P * Q * R_var * Bn) * (An_z1 * D2n)))) := by
      rw [hT1_eq]
      have h1 : (Cn + P * Bn) * (P * ((d * P + 1) * (M_n * (An_z1 * (P * (Q2 * R2)) - D2n))) -
          u * (v * ((Q * R_var) * ((d * (P * Q * R_var) + 1) * (An_z1 * D2n))))) ≤
          (Cn + P * Bn) * (P * ((d * P + 1) * (M_n * (An_z1 * (P * (Q2 * R2)) - D2n)))) -
          u * (v * ((d * (P * Q * R_var) + 1) * ((Cn + P * Q * R_var * Bn) * (An_z1 * D2n)))) := by
        rw [mul_sub']; exact add_le_add_left' (neg_le_neg' hT2_le) _
      have h2 : ofNatR 6 * (((u * u) * (u * u)) * q) ≤
          P * ((d * P + 1) * (M_n * (An_z1 * (P * (Q2 * R2)) - D2n))) -
          u * (v * ((Q * R_var) * ((d * (P * Q * R_var) + 1) * (An_z1 * D2n)))) := by
        rw [← hident_small] at hpoly_nonneg
        have h := add_le_add_right' hpoly_nonneg (ofNatR 6 * (((u * u) * (u * u)) * q))
        rw [zero_add', sub_def', add_assoc', add_left_neg', add_zero'] at h; exact h
      exact le_trans' (mul_le_mul_of_nonneg_left' h2 (le_of_lt' (add_pos' hCn (mul_pos' hP_pos hBn)))) h1
    have hu_le_CnPBn : u ≤ Cn + P * Bn := by
      have hu_le_Bn : u ≤ Bn := by
        rw [hBn_eq]
        have h1 : u ≤ u * (d * (P * Q * R_var) + 1) := by
          have hge1 : 1 ≤ d * (P * Q * R_var) + 1 := by
            have := add_le_add_right' (mul_nonneg' hd (le_of_lt' (mul_pos' (mul_pos' hP_pos hQ_pos) hR_pos))) (1 : R)
            rw [zero_add'] at this; exact this
          have := mul_le_mul_of_nonneg_left' hge1 (le_of_lt' hu); rw [mul_one'] at this; exact this
        have h2 : 0 ≤ A * (P * (R_var * (P * Q - 1))) := by
          have hPQ1 : 1 ≤ P * Q := by
            have h1P : 1 ≤ P := by rw [← hP_eq]; have := add_le_add_left' (le_of_lt' hu) (1 : R); rw [add_zero'] at this; exact this
            have h1Q : 1 ≤ Q := le_trans' h1P (by rw [← hQ_eq]; have := add_le_add_left' (le_of_lt' hv) P; rw [add_zero'] at this; exact this)
            have := mul_le_mul_of_nonneg_right' h1P (le_of_lt' hQ_pos); rw [one_mul'] at this; exact le_trans' h1Q this
          exact mul_nonneg' (le_of_lt' hA) (mul_nonneg' (le_of_lt' hP_pos) (mul_nonneg' (le_of_lt' hR_pos) (sub_nonneg_of_le' hPQ1)))
        have h3 := add_le_add_left' h2 (u * (d * (P * Q * R_var) + 1)); rw [add_zero'] at h3
        exact le_trans' h1 h3
      have hBn_le_Cn : Bn ≤ Cn := by
        rw [hCn_eq]; have := add_le_add_right' (le_of_lt' (mul_pos' hA hBd)) Bn; rw [zero_add'] at this; exact this
      have hCn_le_sum : Cn ≤ Cn + P * Bn := by
        have := add_le_add_left' (le_of_lt' (mul_pos' hP_pos hBn)) Cn; rw [add_zero'] at this; exact this
      exact le_trans' hu_le_Bn (le_trans' hBn_le_Cn hCn_le_sum)
    have h6_eq : ofNatR 6 * (u * ((u * u) * (u * u)) * q) = u * (ofNatR 6 * (((u * u) * (u * u)) * q)) := by
      rw [mul_assoc' u ((u * u) * (u * u)) q, ← mul_assoc' (ofNatR 6) u (((u * u) * (u * u)) * q),
          mul_comm' (ofNatR 6) u, mul_assoc' u (ofNatR 6)]
    rw [h6_eq]
    exact le_trans' (mul_le_mul_of_nonneg_right' hu_le_CnPBn
      (mul_nonneg' (ofNatR_nonneg 6) (mul_nonneg' (mul_nonneg' (sq_nonneg' u) (sq_nonneg' u)) (le_of_lt' hq)))) hsub_ge
  -- Lower bound 6 * u^5 * q >= (6 * A / b) * (1 - z1)^6
  have hpow6 : ofNatR 6 * A / b * powR (1 - z1) 6 ≤ ofNatR 6 * (u * ((u * u) * (u * u)) * q) := by
    have hu5 : powR (1 - z1) 5 ≤ u * ((u * u) * (u * u)) := by
      have h1 : (1 - z1) * (1 - z1) ≤ u * u :=
        le_trans' (mul_le_mul_of_nonneg_right' h1mz1_le_u (le_of_lt' h1mz1))
          (mul_le_mul_of_nonneg_left' h1mz1_le_u (le_of_lt' hu))
      have h2 : ((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1)) ≤ (u * u) * (u * u) :=
        le_trans' (mul_le_mul_of_nonneg_right' h1 (mul_nonneg' (le_of_lt' h1mz1) (le_of_lt' h1mz1)))
          (mul_le_mul_of_nonneg_left' h1 (mul_nonneg' (le_of_lt' hu) (le_of_lt' hu)))
      have h3 : (1 - z1) * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1))) ≤ u * ((u * u) * (u * u)) :=
        le_trans' (mul_le_mul_of_nonneg_right' h1mz1_le_u (mul_nonneg' (mul_nonneg' (le_of_lt' h1mz1) (le_of_lt' h1mz1))
          (mul_nonneg' (le_of_lt' h1mz1) (le_of_lt' h1mz1))))
          (mul_le_mul_of_nonneg_left' h2 (le_of_lt' hu))
      have heq5 : powR (1 - z1) 5 = (1 - z1) * (((1 - z1) * (1 - z1)) * ((1 - z1) * (1 - z1))) := by
        simp only [powR, one_mul']
        rw [mul_assoc' (1 - z1) (1 - z1) (1 - z1), mul_assoc' (1 - z1) ((1 - z1) * (1 - z1)) (1 - z1),
            mul_assoc' (1 - z1) ((1 - z1) * (1 - z1) * (1 - z1)) (1 - z1),
            mul_assoc' ((1 - z1) * (1 - z1)) (1 - z1) (1 - z1)]
      rw [heq5]; exact h3
    have hu5q : powR (1 - z1) 5 * (A / b * (1 - z1)) ≤ u * ((u * u) * (u * u)) * q :=
      le_trans' (mul_le_mul_of_nonneg_right' hu5 (mul_nonneg' (le_of_lt' (div_pos' hA hb)) (le_of_lt' h1mz1)))
        (mul_le_mul_of_nonneg_left' hq_ge (mul_nonneg' (le_of_lt' hu)
          (mul_nonneg' (mul_nonneg' (le_of_lt' hu) (le_of_lt' hu)) (mul_nonneg' (le_of_lt' hu) (le_of_lt' hu)))))
    have h6 := mul_le_mul_of_nonneg_left' hu5q (ofNatR_nonneg 6)
    have hL6 : ofNatR 6 * (powR (1 - z1) 5 * (A / b * (1 - z1))) = ofNatR 6 * A / b * powR (1 - z1) 6 := by
      have hp6 : powR (1 - z1) 6 = powR (1 - z1) 5 * (1 - z1) := rfl
      rw [hp6]
      change ofNatR 6 * (powR (1 - z1) 5 * ((A * F.inv b) * (1 - z1))) =
        ((ofNatR 6 * A) * F.inv b) * (powR (1 - z1) 5 * (1 - z1))
      rw [mul_comm' (A * F.inv b) (1 - z1), ← mul_assoc' (powR (1 - z1) 5) (1 - z1) (A * F.inv b),
          mul_comm' (powR (1 - z1) 5 * (1 - z1)) (A * F.inv b),
          ← mul_assoc' (ofNatR 6) (A * F.inv b), ← mul_assoc' (ofNatR 6) A (F.inv b)]
    rw [hL6] at h6; exact h6
  -- Upper bound Den <= K_den = c * c * (a + b) * (d + 1 + c) * powR (1 / m) 18
  have h1m_pos : 0 < 1 / m := div_pos' zero_lt_one' hm
  have hP_le : P ≤ 1 / m := div_le_div_of_nonneg_left' (le_of_lt' zero_lt_one') hm hmz1
  have hQ_le : Q ≤ 1 / m := div_le_div_of_nonneg_left' (le_of_lt' zero_lt_one') hm hmy
  have hR_le : R_var ≤ 1 / m := by
    show (y * z1) / x ≤ 1 / m
    exact le_trans' (div_le_div_of_nonneg_right' (le_of_lt' hyz1_lt_1) hx)
      (div_le_div_of_nonneg_left' (le_of_lt' zero_lt_one') hm hmx)
  have hq_le : q ≤ 1 / m := le_trans' (by
    show R_var - 1 ≤ R_var
    apply le_of_sub_nonneg'
    have hdiff : R_var - (R_var - 1) = 1 := by
      rw [sub_def', sub_def', neg_add', neg_neg', ← add_assoc', add_right_neg', zero_add']
    rw [hdiff]; exact le_of_lt' zero_lt_one') hR_le
  have hczx_le : c * z1 * x ≤ c := by
    have h1 : z1 * x ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left' (le_of_lt' hx_lt_1) (le_of_lt' hz1)
      rw [mul_one'] at h2; exact le_trans' h2 (le_of_lt' hz11)
    have h3 := mul_le_mul_of_nonneg_left' h1 (le_of_lt' hc)
    rw [mul_one', ← mul_assoc'] at h3; exact h3
  have hBd_le : Bd ≤ powR (1 / m) 2 := by
    show q * P ≤ (1 * (1 / m)) * (1 / m)
    rw [one_mul']
    exact le_trans' (mul_le_mul_of_nonneg_right' hq_le (le_of_lt' hP_pos))
      (mul_le_mul_of_nonneg_left' hP_le (le_of_lt' h1m_pos))
  have hCn_le : Cn ≤ c * powR (1 / m) 2 := mul_le_mul_of_nonneg_left' hBd_le (le_of_lt' hc)
  have hAn_le : An_z1 ≤ (a + b) * powR (1 / m) 3 := by
    have h1 : An_z1 = (a + b * z1) * (Bd * P) := by
      rw [ha_bz1_eq, div_mul_cancel' (ne_of_gt' (mul_pos' hBd hP_pos))]
    have h2 : a + b * z1 ≤ a + b := by
      have h3 := mul_le_mul_of_nonneg_left' (le_of_lt' hz11) (le_of_lt' hb)
      rw [mul_one'] at h3; exact add_le_add_left' h3 a
    have h3 : Bd * P ≤ powR (1 / m) 3 := by
      show Bd * P ≤ powR (1 / m) 2 * (1 / m)
      exact le_trans' (mul_le_mul_of_nonneg_right' hBd_le (le_of_lt' hP_pos))
        (mul_le_mul_of_nonneg_left' hP_le (powR_nonneg (le_of_lt' h1m_pos) 2))
    rw [h1]
    exact le_trans' (mul_le_mul_of_nonneg_right' h2 (le_of_lt' (mul_pos' hBd hP_pos)))
      (mul_le_mul_of_nonneg_left' h3 (le_of_lt' (add_pos' ha hb)))
  have hD2n_le : D2n ≤ (d + 1 + c) * powR (1 / m) 5 := by
    have h1 : D2n = (d + z1 + c * x) * (Bd * P * Q * R_var) := by
      rw [hD2_eq, div_mul_cancel' (ne_of_gt' (mul_pos' (mul_pos' (mul_pos' hBd hP_pos) hQ_pos) hR_pos))]
    have h2 : d + z1 + c * x ≤ d + 1 + c := by
      have hcx : c * x ≤ c := by
        have := mul_le_mul_of_nonneg_left' (le_of_lt' hx_lt_1) (le_of_lt' hc); rw [mul_one'] at this; exact this
      exact add_le_add' (add_le_add_left' (le_of_lt' hz11) d) hcx
    have hBdP : Bd * P ≤ powR (1 / m) 3 :=
      le_trans' (mul_le_mul_of_nonneg_right' hBd_le (le_of_lt' hP_pos))
        (mul_le_mul_of_nonneg_left' hP_le (powR_nonneg (le_of_lt' h1m_pos) 2))
    have hBdPQ : Bd * P * Q ≤ powR (1 / m) 4 :=
      le_trans' (mul_le_mul_of_nonneg_right' hBdP (le_of_lt' hQ_pos))
        (mul_le_mul_of_nonneg_left' hQ_le (powR_nonneg (le_of_lt' h1m_pos) 3))
    have hBdPQR : Bd * P * Q * R_var ≤ powR (1 / m) 5 :=
      le_trans' (mul_le_mul_of_nonneg_right' hBdPQ (le_of_lt' hR_pos))
        (mul_le_mul_of_nonneg_left' hR_le (powR_nonneg (le_of_lt' h1m_pos) 4))
    rw [h1]
    exact le_trans' (mul_le_mul_of_nonneg_right' h2 (le_of_lt' (mul_pos' (mul_pos' (mul_pos' hBd hP_pos) hQ_pos) hR_pos)))
      (mul_le_mul_of_nonneg_left' hBdPQR (le_of_lt' (add_pos' (add_pos_of_nonneg_of_pos' hd zero_lt_one') hc)))
  have hP2_le : P2 ≤ powR (1 / m) 2 := by
    show P * P ≤ (1 * (1 / m)) * (1 / m); rw [one_mul']
    exact le_trans' (mul_le_mul_of_nonneg_right' hP_le (le_of_lt' hP_pos))
      (mul_le_mul_of_nonneg_left' hP_le (le_of_lt' h1m_pos))
  have hQ2_le : Q2 ≤ powR (1 / m) 2 := by
    show Q * Q ≤ (1 * (1 / m)) * (1 / m); rw [one_mul']
    exact le_trans' (mul_le_mul_of_nonneg_right' hQ_le (le_of_lt' hQ_pos))
      (mul_le_mul_of_nonneg_left' hQ_le (le_of_lt' h1m_pos))
  have hR2_le : R2 ≤ powR (1 / m) 2 := by
    show R_var * R_var ≤ (1 * (1 / m)) * (1 / m); rw [one_mul']
    exact le_trans' (mul_le_mul_of_nonneg_right' hR_le (le_of_lt' hR_pos))
      (mul_le_mul_of_nonneg_left' hR_le (le_of_lt' h1m_pos))
  have hP4_le : P2 * P2 ≤ powR (1 / m) 4 := by
    rw [show (4 : Nat) = 2 + 2 from rfl, powR_add]
    exact le_trans' (mul_le_mul_of_nonneg_right' hP2_le (le_of_lt' hP2))
      (mul_le_mul_of_nonneg_left' hP2_le (powR_nonneg (le_of_lt' h1m_pos) 2))
  have hDen_le : Den ≤ K_den := by
    have hpow_nonneg : ∀ k, 0 ≤ powR (1 / m) k := fun k => powR_nonneg (le_of_lt' h1m_pos) k
    have h1 : c * z1 * x * (P2 * P2) ≤ c * powR (1 / m) 4 :=
      le_trans' (mul_le_mul_of_nonneg_right' hczx_le (le_of_lt' (mul_pos' hP2 hP2)))
        (mul_le_mul_of_nonneg_left' hP4_le (le_of_lt' hc))
    have h2 : c * z1 * x * (P2 * P2) * Q2 ≤ c * powR (1 / m) 6 := by
      have ht := le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hQ2))
        (mul_le_mul_of_nonneg_left' hQ2_le (mul_nonneg' (le_of_lt' hc) (hpow_nonneg 4)))
      rw [mul_assoc' c (powR (1 / m) 4) (powR (1 / m) 2), ← powR_add] at ht; exact ht
    have h3 : c * z1 * x * (P2 * P2) * Q2 * R2 ≤ c * powR (1 / m) 8 := by
      have ht := le_trans' (mul_le_mul_of_nonneg_right' h2 (le_of_lt' hR2))
        (mul_le_mul_of_nonneg_left' hR2_le (mul_nonneg' (le_of_lt' hc) (hpow_nonneg 6)))
      rw [mul_assoc' c (powR (1 / m) 6) (powR (1 / m) 2), ← powR_add] at ht; exact ht
    have h4 : c * z1 * x * (P2 * P2) * Q2 * R2 * Cn ≤ c * c * powR (1 / m) 10 := by
      have ht := le_trans' (mul_le_mul_of_nonneg_right' h3 (le_of_lt' hCn))
        (mul_le_mul_of_nonneg_left' hCn_le (mul_nonneg' (le_of_lt' hc) (hpow_nonneg 8)))
      rw [swap4' c (powR (1 / m) 8) c (powR (1 / m) 2), ← powR_add] at ht; exact ht
    have h5 : c * z1 * x * (P2 * P2) * Q2 * R2 * Cn * An_z1 ≤ c * c * (a + b) * powR (1 / m) 13 := by
      have ht := le_trans' (mul_le_mul_of_nonneg_right' h4 (le_of_lt' hAn))
        (mul_le_mul_of_nonneg_left' hAn_le (mul_nonneg' (mul_nonneg' (le_of_lt' hc) (le_of_lt' hc)) (hpow_nonneg 10)))
      rw [swap4' (c * c) (powR (1 / m) 10) (a + b) (powR (1 / m) 3), ← powR_add] at ht; exact ht
    have h6 : Den ≤ c * c * (a + b) * (d + 1 + c) * powR (1 / m) 18 := by
      have ht := le_trans' (mul_le_mul_of_nonneg_right' h5 (le_of_lt' hD2n))
        (mul_le_mul_of_nonneg_left' hD2n_le
          (mul_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' hc) (le_of_lt' hc)) (le_of_lt' (add_pos' ha hb))) (hpow_nonneg 13)))
      rw [swap4' (c * c * (a + b)) (powR (1 / m) 13) (d + 1 + c) (powR (1 / m) 5), ← powR_add] at ht; exact ht
    exact h6
  -- Conclude!
  have hge_tot : ofNatR 6 * A / b * powR (1 - z1) 6 ≤ (Vlyness r s x y - Vlyness r s z2 z1) * Den :=
    le_trans' hpow6 hge_num
  have hge_div : (ofNatR 6 * A / b) / Den * powR (1 - z1) 6 ≤ Vlyness r s x y - Vlyness r s z2 z1 := by
    have h1 := mul_le_mul_of_nonneg_right' hge_tot (le_of_lt' (inv_pos' hDen))
    rw [mul_assoc' _ Den, mul_inv_cancel' (ne_of_gt' hDen), mul_one'] at h1
    have hL : (ofNatR 6 * A / b) * powR (1 - z1) 6 * F.inv Den =
        (ofNatR 6 * A / b) / Den * powR (1 - z1) 6 := by
      change ((ofNatR 6 * A / b) * powR (1 - z1) 6) * F.inv Den =
        ((ofNatR 6 * A / b) * F.inv Den) * powR (1 - z1) 6
      rw [mul_assoc', mul_comm' (powR (1 - z1) 6), ← mul_assoc']
    rw [hL] at h1; exact h1
  have hmono := mul_le_mul_of_nonneg_right'
    (div_le_div_of_nonneg_left' (le_of_lt' (div_pos' (mul_pos' (by
      show (0 : R) < 0 + 1 + 1 + 1 + 1 + 1 + 1
      exact add_pos' (add_pos' (add_pos' (add_pos' (add_pos' (add_pos_of_nonneg_of_pos' (le_refl' 0) zero_lt_one') zero_lt_one') zero_lt_one') zero_lt_one') zero_lt_one') zero_lt_one') hA) hb))
      hDen hDen_le)
    (powR_nonneg (le_of_lt' h1mz1) 6)
  exact le_trans' hmono hge_div

/-- Quantitative approximate period-2 elimination for Case 2:
    if `x, y, z1, z2 ∈ [m, M]`, then `|x - 1|` and `|y - 1|` are controlled by `|z1 - y| + |z2 - x|`. -/
theorem case2_approx_period2 {A B d x y m M : R}
    (hA : 0 < A) (hB : 0 < B) (hd : 0 ≤ d) (hm : 0 < m)
    (hmx : m ≤ x) (hxM : x ≤ M) (hmy : m ≤ y) (hyM : y ≤ M)
    (hz1M : uStep (d + A) (1 + B) (A + B) d x y ≤ M) :
    let a := d + A
    let b := 1 + B
    let c := A + B
    let z1 := uStep a b c d x y
    let z2 := uStep a b c d z1 x
    let C1 := (d + (1 + c) * M + b) / b
    let C2 := 1 + (1 + B / m) * C1
    absR (x - 1) ≤ C2 * (absR (z1 - y) + absR (z2 - x)) ∧
    absR (y - 1) ≤ C2 * (absR (z1 - y) + absR (z2 - x)) := by
  intro a b c z1 z2 C1 C2
  have hc : 0 < c := add_pos' hA hB
  have ha : 0 < a := add_pos_of_nonneg_of_pos' hd hA
  have hb : 0 < b := add_pos' zero_lt_one' hB
  have hx : 0 < x := lt_of_lt_of_le' hm hmx
  have hy : 0 < y := lt_of_lt_of_le' hm hmy
  have hM : 0 < M := lt_of_lt_of_le' hx hxM
  have hD1 : 0 < d + x + c * y := add_pos' (add_pos_of_nonneg_of_pos' hd hx) (mul_pos' hc hy)
  have hz1 : 0 < z1 := div_pos' (add_pos' ha (mul_pos' hb hx)) hD1
  have hD2 : 0 < d + z1 + c * x := add_pos' (add_pos_of_nonneg_of_pos' hd hz1) (mul_pos' hc hx)
  have h1 : z1 * (d + x + c * y) = a + b * x := div_mul_cancel' (ne_of_gt' hD1)
  have h2 : z2 * (d + z1 + c * x) = a + b * z1 := div_mul_cancel' (ne_of_gt' hD2)
  -- Exact identity: (y - x) * (d + b + c * (x + y)) = (d + z1 + c * x) * (z2 - x) - (d + c * y + b) * (z1 - y)
  have hdiff_id : (y - x) * (d + b + c * (x + y)) =
      (d + z1 + c * x) * (z2 - x) - (d + c * y + b) * (z1 - y) := by
    have hsub : z1 * (d + x + c * y) - z2 * (d + z1 + c * x) = b * (x - z1) := by
      rw [h1, h2]
      have hcan : (a + b * x) - (a + b * z1) = b * x - b * z1 := by
        rw [sub_def', neg_add', add_assoc' a (b * x), add_comm' (b * x) (-a + -(b * z1)),
            ← add_assoc' a (-a + -(b * z1)) (b * x), ← add_assoc' a (-a) (-(b * z1)),
            add_right_neg', zero_add', add_comm', ← sub_def']
      rw [hcan, mul_sub']
    -- Show (y - x) * (d + b + c*(x+y)) - ((d + z1 + c*x)*(z2 - x) - (d + c*y + b)*(z1 - y)) =
    --   (z1*(d + x + c*y) - z2*(d + z1 + c*x)) - b*(x - z1)
    have hzero : (y - x) * (d + b + c * (x + y)) -
        ((d + z1 + c * x) * (z2 - x) - (d + c * y + b) * (z1 - y)) =
        (z1 * (d + x + c * y) - z2 * (d + z1 + c * x)) - b * (x - z1) := by
      -- Group by (d, b, c): check each of the 3 linear parts via 5-var poly in (x, y, z1, z2, c)?
      -- Even better: separate d-part, b-part, c-part, and x*z1 - z1*z2 part!
      have hd_p : (y - x) * d - (d * (z2 - x) - d * (z1 - y)) = z1 * d - z2 * d := by
        let pL := sSub (sMul (sSub pV1 pV0) pV4) (sSub (sMul pV4 (sSub pV3 pV0)) (sMul pV4 (sSub pV2 pV1)))
        let pR := sSub (sMul pV2 pV4) (sMul pV3 pV4)
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := z1) (x3 := z2) (x4 := d) hchk
        simp only [pL, pR, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
        exact hev
      have hb_p : (y - x) * b - (0 - b * (z1 - y)) = - (b * (x - z1)) := by
        let pL := sSub (sMul (sSub pV1 pV0) pV4) (sNeg (sMul pV4 (sSub pV2 pV1)))
        let pR := sNeg (sMul pV4 (sSub pV0 pV2))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := z1) (x3 := z2) (x4 := b) hchk
        simp only [pL, pR, eval_sSub, eval_sNeg, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV4] at hev
        rw [sub_def' 0, zero_add']
        exact hev
      have hc_p : (y - x) * (c * (x + y)) - ((c * x) * (z2 - x) - (c * y) * (z1 - y)) =
          z1 * (c * y) - z2 * (c * x) := by
        let pL := sSub (sMul (sSub pV1 pV0) (sMul pV4 (sAdd pV0 pV1)))
          (sSub (sMul (sMul pV4 pV0) (sSub pV3 pV0)) (sMul (sMul pV4 pV1) (sSub pV2 pV1)))
        let pR := sSub (sMul pV2 (sMul pV4 pV1)) (sMul pV3 (sMul pV4 pV0))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := z1) (x3 := z2) (x4 := c) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
        exact hev
      have hz_p : -(z1 * (z2 - x)) = z1 * x - z2 * z1 := by
        rw [mul_sub', sub_def', neg_add', neg_neg', add_comm', mul_comm' z1 z2, ← sub_def']
      -- Sum hd_p + hb_p + hc_p + hz_p!
      have hsumL : (y - x) * (d + b + c * (x + y)) -
          ((d + z1 + c * x) * (z2 - x) - (d + c * y + b) * (z1 - y)) =
          ((y - x) * d - (d * (z2 - x) - d * (z1 - y))) +
          ((y - x) * b - (0 - b * (z1 - y))) +
          ((y - x) * (c * (x + y)) - ((c * x) * (z2 - x) - (c * y) * (z1 - y))) +
          (-(z1 * (z2 - x))) := by
        -- Expand left side into the 9 atomic terms and verify by rearranging
        rw [left_distrib' (y - x), left_distrib' (y - x),
            right_distrib' (d + z1) (c * x), right_distrib' d z1,
            right_distrib' (d + c * y) b, right_distrib' d (c * y)]
        -- Substitute each atomic term as a variable? No, 8 terms: use 2-step grouping
        let t1 := (y - x) * d; let t2 := (y - x) * b; let t3 := (y - x) * (c * (x + y))
        let u1 := d * (z2 - x); let u2 := z1 * (z2 - x); let u3 := c * x * (z2 - x)
        let v1 := d * (z1 - y); let v2 := c * y * (z1 - y); let v3 := b * (z1 - y)
        show t1 + t2 + t3 - (u1 + u2 + u3 - (v1 + v2 + v3)) =
          (t1 - (u1 - v1)) + (t2 - (0 - v3)) + (t3 - (u3 - v2)) + -u2
        have hstep : ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : R,
            a1 + a2 + a3 - (b1 + b2 + b3 - (c1 + c2 + c3)) =
            (a1 - (b1 - c1)) + (a2 - (0 - c3)) + (a3 - (b3 - c2)) + -b2 := by
          intro a1 a2 a3 b1 b2 b3 c1 c2 c3
          have hs : ∀ p q r s : R, (p + q) - (r + s) = (p - r) + (q - s) := by
            intro p q r s
            rw [sub_def', neg_add', add_assoc' p q, ← add_assoc' q (-r) (-s),
                add_comm' q (-r), add_assoc' (-r) q (-s), ← add_assoc' p (-r), ← sub_def', ← sub_def']
          have hsub3 : ∀ x1 x2 x3 y1 y2 y3 : R,
              (x1 + x2 + x3) - (y1 + y2 + y3) = (x1 - y1) + (x2 - y2) + (x3 - y3) := by
            intro x1 x2 x3 y1 y2 y3
            rw [hs (x1 + x2) x3 (y1 + y2) y3, hs x1 x2 y1 y2]
          have h0 : (0 : R) - c3 = -c3 := by rw [sub_def', zero_add']
          have h1' : b1 + b2 + b3 - (c1 + c2 + c3) = (b1 - c1) + (b3 - c2) + (-c3 + b2) := by
            rw [hsub3 b1 b2 b3 c1 c2 c3, add_assoc' (b1 - c1) (b2 - c2) (b3 - c3),
                sub_def' b2 c2, sub_def' b3 c3,
                add_assoc' b2 (-c2) (b3 + -c3), add_comm' (-c2) (b3 + -c3),
                add_assoc' b3 (-c3) (-c2), add_comm' (-c3) (-c2), ← add_assoc' b3 (-c2) (-c3),
                add_comm' b2 ((b3 + -c2) + -c3), add_assoc' (b3 + -c2) (-c3) b2,
                ← add_assoc' (b1 - c1) (b3 + -c2) (-c3 + b2), ← sub_def']
          have h2' : a2 - (0 - c3) = a2 + c3 := by rw [h0, sub_def', neg_neg']
          have h3' : a3 - (b3 - c2) = a3 + -(b3 - c2) := sub_def' _ _
          rw [h1', hs (a1 + a2) a3 ((b1 - c1) + (b3 - c2)) (-c3 + b2),
              hs a1 a2 (b1 - c1) (b3 - c2), h2', h3',
              sub_def' a2 (b3 - c2), sub_def' a3 (-c3 + b2), neg_add', neg_neg',
              add_assoc' (a1 - (b1 - c1)) (a2 + -(b3 - c2)) (a3 + (c3 + -b2)),
              add_comm' a2 (-(b3 - c2)), add_assoc' (-(b3 - c2)) a2 (a3 + (c3 + -b2)),
              add_comm' a3 (c3 + -b2), ← add_assoc' a2 (c3 + -b2) a3,
              ← add_assoc' a2 c3 (-b2), add_assoc' (a2 + c3) (-b2) a3,
              add_comm' (-b2) a3, ← add_assoc' (a2 + c3) a3 (-b2),
              ← add_assoc' (-(b3 - c2)) ((a2 + c3) + a3) (-b2),
              add_comm' (-(b3 - c2)) ((a2 + c3) + a3),
              add_assoc' (a2 + c3) a3 (-(b3 - c2)),
              ← add_assoc' (a1 - (b1 - c1)) ((a2 + c3) + (a3 + -(b3 - c2))) (-b2),
              ← add_assoc' (a1 - (b1 - c1)) (a2 + c3) (a3 + -(b3 - c2))]
        exact hstep t1 t2 t3 u1 u2 u3 v1 v2 v3
      have hsumR : (z1 * (d + x + c * y) - z2 * (d + z1 + c * x)) - b * (x - z1) =
          (z1 * d - z2 * d) + (-(b * (x - z1))) + (z1 * (c * y) - z2 * (c * x)) + (z1 * x - z2 * z1) := by
        rw [left_distrib' z1, left_distrib' z1, left_distrib' z2, left_distrib' z2]
        have hs : ∀ p1 p2 p3 q1 q2 q3 w : R,
            ((p1 + p2 + p3) - (q1 + q2 + q3)) - w = (p1 - q1) + -w + (p3 - q3) + (p2 - q2) := by
          intro p1 p2 p3 q1 q2 q3 w
          have hsub2 : ∀ x1 x2 y1 y2 : R, (x1 + x2) - (y1 + y2) = (x1 - y1) + (x2 - y2) := by
            intro x1 x2 y1 y2
            rw [sub_def', neg_add', add_assoc' x1 x2, ← add_assoc' x2 (-y1) (-y2),
                add_comm' x2 (-y1), add_assoc' (-y1) x2 (-y2), ← add_assoc' x1 (-y1), ← sub_def', ← sub_def']
          have hsub3 : (p1 + p2 + p3) - (q1 + q2 + q3) = (p1 - q1) + (p2 - q2) + (p3 - q3) := by
            rw [hsub2 (p1 + p2) p3 (q1 + q2) q3, hsub2 p1 p2 q1 q2]
          rw [hsub3, sub_def', add_assoc' (p1 - q1) (p2 - q2) (p3 - q3),
              add_assoc' (p1 - q1) ((p2 - q2) + (p3 - q3)) (-w),
              add_comm' ((p2 - q2) + (p3 - q3)) (-w),
              ← add_assoc' (p1 - q1) (-w) ((p2 - q2) + (p3 - q3)),
              add_comm' (p2 - q2) (p3 - q3),
              ← add_assoc' ((p1 - q1) + -w) (p3 - q3) (p2 - q2)]
        exact hs _ _ _ _ _ _ _
      rw [hsumL, hsumR, hd_p, hb_p, hc_p, hz_p]
    rw [hsub, sub_def' (b * (x - z1)), add_right_neg'] at hzero
    have hfin := congrArg (· + ((d + z1 + c * x) * (z2 - x) - (d + c * y + b) * (z1 - y))) hzero
    change ((y - x) * (d + b + c * (x + y)) - ((d + z1 + c * x) * (z2 - x) - (d + c * y + b) * (z1 - y))) +
      ((d + z1 + c * x) * (z2 - x) - (d + c * y + b) * (z1 - y)) =
      0 + ((d + z1 + c * x) * (z2 - x) - (d + c * y + b) * (z1 - y)) at hfin
    rw [sub_def', add_assoc', add_left_neg', add_zero', zero_add'] at hfin
    exact hfin
  -- Bound |y - x| <= C1 * (|z1 - y| + |z2 - x|)
  have hfac_ge : b ≤ d + b + c * (x + y) := by
    have h1 : 0 ≤ d + c * (x + y) := add_nonneg' hd (mul_nonneg' (le_of_lt' hc) (le_of_lt' (add_pos' hx hy)))
    have h2 := add_le_add_right' h1 b
    rw [zero_add', add_assoc' d (c * (x + y)) b, add_comm' (c * (x + y)) b, ← add_assoc' d b (c * (x + y))] at h2
    exact h2
  have hfac_pos : 0 < d + b + c * (x + y) := lt_of_lt_of_le' hb hfac_ge
  have hcoeff1_le : d + z1 + c * x ≤ d + (1 + c) * M + b := by
    have h1 : z1 + c * x ≤ (1 + c) * M := by
      rw [right_distrib' (1 : R) c M, one_mul']
      exact add_le_add' hz1M (mul_le_mul_of_nonneg_left' hxM (le_of_lt' hc))
    have h2 : d + z1 + c * x ≤ d + (1 + c) * M := by
      rw [add_assoc' d z1 (c * x)]; exact add_le_add_left' h1 d
    have h3 := add_le_add_left' (le_of_lt' hb) (d + (1 + c) * M)
    rw [add_zero'] at h3; exact le_trans' h2 h3
  have hcoeff2_le : d + c * y + b ≤ d + (1 + c) * M + b := by
    have h1 : c * y ≤ (1 + c) * M := by
      rw [right_distrib' (1 : R) c M, one_mul']
      have h2 := add_le_add_left' (mul_le_mul_of_nonneg_left' hyM (le_of_lt' hc)) M
      have h3 := add_le_add_right' (le_of_lt' hM) (c * y)
      rw [zero_add'] at h3; exact le_trans' h3 h2
    exact add_le_add_right' (add_le_add_left' h1 d) b
  have h_yx_abs : absR (y - x) ≤ C1 * (absR (z1 - y) + absR (z2 - x)) := by
    have h1 : absR ((y - x) * (d + b + c * (x + y))) =
        absR (y - x) * (d + b + c * (x + y)) := by
      rw [absR_mul, absR_of_nonneg (le_of_lt' hfac_pos)]
    have h2 : absR ((d + z1 + c * x) * (z2 - x) - (d + c * y + b) * (z1 - y)) ≤
        (d + (1 + c) * M + b) * (absR (z1 - y) + absR (z2 - x)) := by
      rw [sub_def']
      have ht := absR_add_le ((d + z1 + c * x) * (z2 - x)) (-((d + c * y + b) * (z1 - y)))
      rw [absR_neg, absR_mul, absR_mul,
          absR_of_nonneg (le_of_lt' hD2),
          absR_of_nonneg (le_of_lt' (add_pos' (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hy)) hb))] at ht
      have h3 := add_le_add'
        (mul_le_mul_of_nonneg_right' hcoeff1_le (absR_nonneg (z2 - x)))
        (mul_le_mul_of_nonneg_right' hcoeff2_le (absR_nonneg (z1 - y)))
      rw [← left_distrib', add_comm' (absR (z2 - x)) (absR (z1 - y))] at h3
      exact le_trans' ht h3
    rw [← hdiff_id, h1] at h2
    have h3 : absR (y - x) * b ≤ (d + (1 + c) * M + b) * (absR (z1 - y) + absR (z2 - x)) :=
      le_trans' (mul_le_mul_of_nonneg_left' hfac_ge (absR_nonneg (y - x))) h2
    have h4 := (le_div_iff' hb).mpr h3
    -- Simplify ((d+(1+c)*M+b) * (...)) / b = C1 * (...)
    have h5 : (d + (1 + c) * M + b) * (absR (z1 - y) + absR (z2 - x)) / b =
        C1 * (absR (z1 - y) + absR (z2 - x)) := by
      change ((d + (1 + c) * M + b) * (absR (z1 - y) + absR (z2 - x))) * F.inv b =
        ((d + (1 + c) * M + b) * F.inv b) * (absR (z1 - y) + absR (z2 - x))
      rw [mul_assoc', mul_comm' (absR (z1 - y) + absR (z2 - x)), ← mul_assoc']
    rw [h5] at h4; exact h4
  -- Now bound |y - 1| from (y - 1) * (1 + A / D1) = (y - z1) + (B / D1) * (x - y)
  have hy1_id : (y - 1) * (1 + A / (d + x + c * y)) = (y - z1) + B / (d + x + c * y) * (x - y) := by
    have hz1_m1 : z1 - 1 = (B * (x - y) - A * (y - 1)) / (d + x + c * y) := by
      have hnum : (a + b * x) - (d + x + c * y) = B * (x - y) - A * (y - 1) := by
        show ((d + A) + (1 + B) * x) - (d + x + (A + B) * y) = B * (x - y) - A * (y - 1)
        let pL := sSub (sAdd (sAdd pV2 pV0) (sMul (sAdd pC1 pV1) pV3))
          (sAdd (sAdd pV2 pV3) (sMul (sAdd pV0 pV1) pV4))
        let pR := sSub (sMul pV1 (sSub pV3 pV4)) (sMul pV0 (sSub pV4 pC1))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := A) (x1 := B) (x2 := d) (x3 := x) (x4 := y) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
        exact hev
      rw [← hnum]
      show (a + b * x) * F.inv (d + x + c * y) - 1 = ((a + b * x) - (d + x + c * y)) * F.inv (d + x + c * y)
      rw [sub_mul', mul_inv_cancel' (ne_of_gt' hD1)]
    have hsplit : (B * (x - y) - A * (y - 1)) / (d + x + c * y) =
        B / (d + x + c * y) * (x - y) - A / (d + x + c * y) * (y - 1) := by
      change (B * (x - y) - A * (y - 1)) * F.inv (d + x + c * y) =
        (B * F.inv (d + x + c * y)) * (x - y) - (A * F.inv (d + x + c * y)) * (y - 1)
      rw [sub_mul', mul_assoc' B (x - y), mul_comm' (x - y), ← mul_assoc' B,
          mul_assoc' A (y - 1), mul_comm' (y - 1), ← mul_assoc' A]
    rw [hsplit] at hz1_m1
    rw [left_distrib', mul_one', mul_comm' (y - 1) (A / (d + x + c * y))]
    have hre : (y - 1) = (y - z1) + (z1 - 1) := by
      rw [sub_def', sub_def', sub_def', add_assoc' y (-z1), ← add_assoc' (-z1) z1 (-1),
          add_left_neg', zero_add']
    have h1 : y - 1 = (y - z1) + (B / (d + x + c * y) * (x - y) - A / (d + x + c * y) * (y - 1)) :=
      hre.trans (congrArg ((y - z1) + ·) hz1_m1)
    have hstep : (y - 1) + A / (d + x + c * y) * (y - 1) =
        ((y - z1) + (B / (d + x + c * y) * (x - y) - A / (d + x + c * y) * (y - 1))) +
        A / (d + x + c * y) * (y - 1) :=
      congrArg (· + A / (d + x + c * y) * (y - 1)) h1
    rw [hstep, add_assoc' (y - z1), sub_def' (B / (d + x + c * y) * (x - y)),
        add_assoc' (B / (d + x + c * y) * (x - y)), add_left_neg', add_zero']
  have h1A_ge : 1 ≤ 1 + A / (d + x + c * y) := by
    have h := add_le_add_left' (le_of_lt' (div_pos' hA hD1)) (1 : R)
    rw [add_zero'] at h; exact h
  have hB_D1_le : B / (d + x + c * y) ≤ B / m := by
    have hm_le_D1 : m ≤ d + x + c * y := by
      have h1 : 0 ≤ d + c * y := add_nonneg' hd (mul_nonneg' (le_of_lt' hc) (le_of_lt' hy))
      have h2 := add_le_add' hmx h1
      rw [add_zero'] at h2
      have h3 : x + (d + c * y) = d + x + c * y := by
        rw [← add_assoc', add_comm' x d]
      rw [h3] at h2; exact h2
    exact div_le_div_of_nonneg_left' (le_of_lt' hB) hm hm_le_D1
  have h_y1_abs : absR (y - 1) ≤ absR (z1 - y) + B / m * absR (y - x) := by
    have h1 : absR (y - 1) ≤ absR ((y - 1) * (1 + A / (d + x + c * y))) := by
      rw [absR_mul, absR_of_nonneg (le_of_lt' (lt_of_lt_of_le' zero_lt_one' h1A_ge))]
      have h := mul_le_mul_of_nonneg_left' h1A_ge (absR_nonneg (y - 1))
      rw [mul_one'] at h; exact h
    rw [hy1_id] at h1
    have h2 : absR ((y - z1) + B / (d + x + c * y) * (x - y)) ≤
        absR (z1 - y) + B / m * absR (y - x) := by
      have ht := absR_add_le (y - z1) (B / (d + x + c * y) * (x - y))
      have hneg1 : absR (y - z1) = absR (z1 - y) := by
        rw [← absR_neg (y - z1), sub_def', neg_add', neg_neg', add_comm', ← sub_def']
      have hneg2 : absR (x - y) = absR (y - x) := by
        rw [← absR_neg (x - y), sub_def', neg_add', neg_neg', add_comm', ← sub_def']
      rw [hneg1, absR_mul, absR_of_nonneg (le_of_lt' (div_pos' hB hD1)), hneg2] at ht
      exact le_trans' ht (add_le_add_left' (mul_le_mul_of_nonneg_right' hB_D1_le (absR_nonneg (y - x))) _)
    exact le_trans' h1 h2
  have h_x1_abs : absR (x - 1) ≤ absR (y - x) + absR (y - 1) := by
    have hre : x - 1 = -(y - x) + (y - 1) := by
      rw [sub_def', sub_def', sub_def', neg_add', neg_neg', add_comm' (-y) x,
          add_assoc' x (-y), ← add_assoc' (-y) y (-1), add_left_neg', zero_add']
    rw [hre]
    have ht := absR_add_le (-(y - x)) (y - 1)
    rw [absR_neg] at ht; exact ht
  have hsum_nonneg : 0 ≤ absR (z1 - y) + absR (z2 - x) :=
    add_nonneg' (absR_nonneg _) (absR_nonneg _)
  have h_y1_final : absR (y - 1) ≤ (1 + B / m * C1) * (absR (z1 - y) + absR (z2 - x)) := by
    have h1 : absR (z1 - y) ≤ 1 * (absR (z1 - y) + absR (z2 - x)) := by
      rw [one_mul']
      have := add_le_add_left' (absR_nonneg (z2 - x)) (absR (z1 - y)); rw [add_zero'] at this; exact this
    have h2 : B / m * absR (y - x) ≤ (B / m * C1) * (absR (z1 - y) + absR (z2 - x)) := by
      rw [mul_assoc']
      exact mul_le_mul_of_nonneg_left' h_yx_abs (le_of_lt' (div_pos' hB hm))
    have h3 := add_le_add' h1 h2
    rw [← right_distrib'] at h3
    exact le_trans' h_y1_abs h3
  have h_x1_final : absR (x - 1) ≤ C2 * (absR (z1 - y) + absR (z2 - x)) := by
    have h1 := add_le_add' h_yx_abs h_y1_final
    rw [← right_distrib'] at h1
    have hC2_eq : C1 + (1 + B / m * C1) = C2 := by
      show C1 + (1 + B / m * C1) = 1 + (1 + B / m) * C1
      rw [right_distrib' (1 : R) (B / m) C1, one_mul', add_comm' C1 (1 + B / m * C1),
          add_assoc' (1 : R) (B / m * C1) C1, add_comm' (B / m * C1) C1]
    rw [hC2_eq] at h1; exact le_trans' h_x1_abs h1
  have h_y1_le_C2 : absR (y - 1) ≤ C2 * (absR (z1 - y) + absR (z2 - x)) := by
    have hC1_nonneg : 0 ≤ C1 :=
      le_of_lt' (div_pos' (add_pos' (add_pos_of_nonneg_of_pos' hd (mul_pos' (add_pos' zero_lt_one' hc) hM)) hb) hb)
    have hle : 1 + B / m * C1 ≤ C2 := by
      show 1 + B / m * C1 ≤ 1 + (1 + B / m) * C1
      rw [right_distrib' (1 : R) (B / m) C1, one_mul']
      have h := add_le_add_right' hC1_nonneg (B / m * C1)
      rw [zero_add'] at h
      exact add_le_add_left' h 1
    exact le_trans' h_y1_final (mul_le_mul_of_nonneg_right' hle hsum_nonneg)
  exact ⟨h_x1_final, h_y1_le_C2⟩

noncomputable def nextIdx2 {R : Type} [F : RealField R] (u : Nat → R) (n : Nat) : Nat :=
  if 0 < (u (n + 2) - 1) * (u n - u (n + 2)) then n + 2 else n + 1

noncomputable def idx2 {R : Type} [F : RealField R] (u : Nat → R) : Nat → Nat
  | 0 => 0
  | k + 1 => nextIdx2 u (idx2 u k)

theorem idx2_step {R : Type} [F : RealField R] (u : Nat → R) (k : Nat) :
    idx2 u (k + 1) = idx2 u k + 1 ∨ idx2 u (k + 1) = idx2 u k + 2 := by
  change nextIdx2 u (idx2 u k) = idx2 u k + 1 ∨ nextIdx2 u (idx2 u k) = idx2 u k + 2
  unfold nextIdx2
  by_cases h : 0 < (u (idx2 u k + 2) - 1) * (u (idx2 u k) - u (idx2 u k + 2))
  · simp only [h, ite_true]; exact Or.inr True.intro
  · simp only [h, ite_false]; exact Or.inl True.intro

theorem idx2_covers {R : Type} [F : RealField R] (u : Nat → R) (K n : Nat) (hKn : idx2 u K ≤ n) :
    ∃ k : Nat, K ≤ k ∧ (n = idx2 u k ∨ n = idx2 u k + 1) := by
  induction n with
  | zero =>
    have h0 : idx2 u K = 0 := by omega
    exact ⟨K, Nat.le_refl K, Or.inl h0.symm⟩
  | succ m ih =>
    by_cases heq : idx2 u K = m + 1
    · exact ⟨K, Nat.le_refl K, Or.inl heq.symm⟩
    · have hle : idx2 u K ≤ m := by omega
      rcases ih hle with ⟨k, hKk, hcov⟩
      cases hcov with
      | inl hm => exact ⟨k, hKk, Or.inr (by omega)⟩
      | inr hm =>
        cases idx2_step u k with
        | inl h1 => exact ⟨k + 1, by omega, Or.inr (by omega)⟩
        | inr h2 => exact ⟨k + 1, by omega, Or.inl (by omega)⟩

theorem uStep_sub_one {A B d x y : R} (hA : 0 < A) (hB : 0 < B) (hd : 0 ≤ d) (hx : 0 < x) (hy : 0 < y) :
    let a := d + A
    let b := 1 + B
    let c := A + B
    uStep a b c d x y - 1 = (B * (x - 1) - c * (y - 1)) / (d + x + c * y) := by
  intro a b c
  have hD : 0 < d + x + c * y := add_pos' (add_pos_of_nonneg_of_pos' hd hx) (mul_pos' (add_pos' hA hB) hy)
  have hnum : (a + b * x) - (d + x + c * y) = B * (x - 1) - c * (y - 1) := by
    show ((d + A) + (1 + B) * x) - (d + x + (A + B) * y) = B * (x - 1) - (A + B) * (y - 1)
    let pL := sSub (sAdd (sAdd pV2 pV0) (sMul (sAdd pC1 pV1) pV3))
      (sAdd (sAdd pV2 pV3) (sMul (sAdd pV0 pV1) pV4))
    let pR := sSub (sMul pV1 (sSub pV3 pC1)) (sMul (sAdd pV0 pV1) (sSub pV4 pC1))
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := A) (x1 := B) (x2 := d) (x3 := x) (x4 := y) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
    exact hev
  rw [← hnum]
  show (a + b * x) * F.inv (d + x + c * y) - 1 = ((a + b * x) - (d + x + c * y)) * F.inv (d + x + c * y)
  rw [sub_mul', mul_inv_cancel' (ne_of_gt' hD)]

theorem powR_six_le_sq_of_le_one {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    powR t 6 ≤ t * t := by
  have ht2 : t * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left' ht1 ht0; rw [mul_one'] at h; exact le_trans' h ht1
  have ht4 : (t * t) * (t * t) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left' ht2 (mul_nonneg' ht0 ht0); rw [mul_one'] at h; exact le_trans' h ht2
  have h6 : powR t 6 = (t * t) * ((t * t) * (t * t)) := by
    simp only [powR, one_mul']
    rw [mul_assoc' (t * t) t t, mul_assoc' (t * t) (t * t) t, mul_assoc' (t * t) (t * t * t) t,
        mul_assoc' (t * t) t t]
  rw [h6]
  have h := mul_le_mul_of_nonneg_left' ht4 (mul_nonneg' ht0 ht0)
  rw [mul_one'] at h; exact h

theorem powR_mono {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) :
    powR a k ≤ powR b k := by
  induction k with
  | zero => exact le_refl' 1
  | succ n ih =>
    have hb : 0 ≤ b := le_trans' ha hab
    exact le_trans' (mul_le_mul_of_nonneg_right' ih ha) (mul_le_mul_of_nonneg_left' hab (powR_nonneg hb n))

/-- Upper bound on `V(x, y) - V(1, 1)` on `[m, M]^2` when `|x - 1| ≤ γ` and `|y - 1| ≤ γ` (`γ ≤ 1`). -/
theorem Vlyness_sub_V11_le {r s x y m M γ : R}
    (hr0 : 0 < r) (hr1 : r < 1) (hrs : r * s = 1 - r)
    (hm : 0 < m) (hmx : m ≤ x) (hxM : x ≤ M) (hmy : m ≤ y) (_hyM : y ≤ M)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hxγ : absR (x - 1) ≤ γ) (hyγ : absR (y - 1) ≤ γ) :
    Vlyness r s x y - Vlyness r s 1 1 ≤
      (ofNatR 2 / m + ofNatR 4 / (m * m) + ofNatR 2 + (M + 1) / (m * m)) * γ := by
  have hx : 0 < x := lt_of_lt_of_le' hm hmx
  have hy : 0 < y := lt_of_lt_of_le' hm hmy
  have hM : 0 < M := lt_of_lt_of_le' hx hxM
  have hxy : 0 < x * y := mul_pos' hx hy
  have h1mr : 0 < 1 - r := sub_pos_of_lt' hr1
  have hrxy : 0 < r * (x * y) := mul_pos' hr0 hxy
  -- Reuse the exact identity from Vlyness_diff_ge:
  -- V(x,y) - V(1,1) = (1 - r + r^2)*((x-1)^2/x + (y-1)^2/y) + r*(x-y)^2/(x*y) + r*(1-r)*(x + y + 1/(x*y) - 3)
  have hV_id : Vlyness r s x y - Vlyness r s 1 1 =
      (1 - r + r * r) * ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y) +
      r * ((x - y) * (x - y) / (x * y)) +
      r * (1 - r) * (x + y + 1 / (x * y) - ofNatR 3) := by
    -- Multiply both sides by r * (x * y) and check polynomial identity
    have hpoly :
        (x + r) * (y + r) * (1 - r + r * x + r * y) -
        (1 + r) * (1 + r) * (1 + r) * (x * y) =
        r * (1 - r + r * r) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))) +
        r * r * ((x - y) * (x - y)) +
        r * r * (1 - r) * (x * x * y + x * y * y + 1 - ofNatR 3 * (x * y)) := by
      let pL := sSub
        (sMul (sMul (sAdd pV1 pV0) (sAdd pV2 pV0)) (sAdd (sAdd (sSub pC1 pV0) (sMul pV0 pV1)) (sMul pV0 pV2)))
        (sMul (sMul (sMul (sAdd pC1 pV0) (sAdd pC1 pV0)) (sAdd pC1 pV0)) (sMul pV1 pV2))
      let pR := sAdd
        (sAdd
          (sMul (sMul pV0 (sAdd (sSub pC1 pV0) (sMul pV0 pV0)))
            (sAdd (sMul pV2 (sMul (sSub pV1 pC1) (sSub pV1 pC1))) (sMul pV1 (sMul (sSub pV2 pC1) (sSub pV2 pC1)))))
          (sMul (sMul pV0 pV0) (sMul (sSub pV1 pV2) (sSub pV1 pV2))))
        (sMul (sMul (sMul pV0 pV0) (sSub pC1 pV0))
          (sSub (sAdd (sAdd (sMul (sMul pV1 pV1) pV2) (sMul (sMul pV1 pV2) pV2)) pC1) (sMul pC3 (sMul pV1 pV2))))
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := r) (x1 := x) (x2 := y) (x3 := 0) (x4 := 0) hchk
      simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC3, eval_pV0, eval_pV1, eval_pV2] at hev
      have h3 : (1 : R) + 1 + 1 = ofNatR 3 := by
        show (1 : R) + 1 + 1 = 0 + 1 + 1 + 1; rw [zero_add']
      rw [h3] at hev; exact hev
    have hL : r * (x * y) * (Vlyness r s x y - Vlyness r s 1 1) =
        (x + r) * (y + r) * (1 - r + r * x + r * y) - (1 + r) * (1 + r) * (1 + r) * (x * y) := by
      rw [mul_sub']
      have ht1 : r * (x * y) * Vlyness r s x y = (x + r) * (y + r) * (1 - r + r * x + r * y) := by
        unfold Vlyness
        rw [mul_assoc' r (x * y), mul_comm' (x * y), div_mul_cancel' (ne_of_gt' hxy),
            mul_comm' r, mul_assoc' ((x + r) * (y + r)),
            right_distrib' (s + x) y r, right_distrib' s x r,
            mul_comm' s r, hrs, mul_comm' x r, mul_comm' y r]
      have ht2 : r * (x * y) * Vlyness r s 1 1 = (1 + r) * (1 + r) * (1 + r) * (x * y) := by
        unfold Vlyness
        rw [mul_one', div_one', mul_comm' r (x * y), mul_assoc' (x * y) r,
            mul_comm' r ((1 + r) * (1 + r) * (s + 1 + 1)), mul_assoc' ((1 + r) * (1 + r)),
            right_distrib' (s + 1) 1 r, right_distrib' s 1 r,
            mul_comm' s r, hrs, one_mul',
            sub_def', add_assoc' (1 : R) (-r) r, add_left_neg', add_zero', mul_comm' (x * y)]
      rw [ht1, ht2]
    have hR : r * (x * y) * ((1 - r + r * r) * ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y) +
        r * ((x - y) * (x - y) / (x * y)) + r * (1 - r) * (x + y + 1 / (x * y) - ofNatR 3)) =
        r * (1 - r + r * r) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))) +
        r * r * ((x - y) * (x - y)) +
        r * r * (1 - r) * (x * x * y + x * y * y + 1 - ofNatR 3 * (x * y)) := by
      rw [left_distrib', left_distrib']
      have ha' : r * (x * y) * ((1 - r + r * r) * ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y)) =
          r * (1 - r + r * r) * (y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1))) := by
        rw [swap4' r (x * y) (1 - r + r * r) ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y)]
        have hsum : (x * y) * ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y) =
            y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1)) := by
          rw [left_distrib']
          have hx' : (x * y) * ((x - 1) * (x - 1) / x) = y * ((x - 1) * (x - 1)) := by
            rw [mul_comm' x y, mul_assoc' y x, mul_comm' x, div_mul_cancel' (ne_of_gt' hx)]
          have hy' : (x * y) * ((y - 1) * (y - 1) / y) = x * ((y - 1) * (y - 1)) := by
            rw [mul_assoc' x y, mul_comm' y, div_mul_cancel' (ne_of_gt' hy)]
          rw [hx', hy']
        rw [hsum]
      have hb' : r * (x * y) * (r * ((x - y) * (x - y) / (x * y))) = r * r * ((x - y) * (x - y)) := by
        rw [swap4' r (x * y) r ((x - y) * (x - y) / (x * y)), mul_comm' (x * y), div_mul_cancel' (ne_of_gt' hxy)]
      have hc' : r * (x * y) * (r * (1 - r) * (x + y + 1 / (x * y) - ofNatR 3)) =
          r * r * (1 - r) * (x * x * y + x * y * y + 1 - ofNatR 3 * (x * y)) := by
        rw [swap4' r (x * y) (r * (1 - r)) (x + y + 1 / (x * y) - ofNatR 3), ← mul_assoc' r r (1 - r)]
        have h3' : (x * y) * (x + y + 1 / (x * y) - ofNatR 3) =
            x * x * y + x * y * y + 1 - ofNatR 3 * (x * y) := by
          rw [mul_sub', left_distrib', left_distrib', mul_comm' (x * y) (1 / (x * y)),
              div_mul_cancel' (ne_of_gt' hxy), mul_comm' (x * y) (ofNatR 3)]
          have t1 : (x * y) * x = x * x * y := by rw [mul_comm' (x * y) x, ← mul_assoc' x x y]
          have t2 : (x * y) * y = x * y * y := rfl
          rw [t1]
        rw [h3']
      rw [ha', hb', hc']
    have heq := hL.trans (hpoly.trans hR.symm)
    have hfin := congrArg (F.inv (r * (x * y)) * ·) heq
    change F.inv (r * (x * y)) * (r * (x * y) * _) = F.inv (r * (x * y)) * (r * (x * y) * _) at hfin
    rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hrxy), one_mul',
        ← mul_assoc', inv_mul_cancel' (ne_of_gt' hrxy), one_mul'] at hfin
    exact hfin
  rw [hV_id]
  -- Bound each of the 3 terms!
  have h1mr_r2_le1 : 1 - r + r * r ≤ 1 := by
    apply le_of_sub_nonneg'
    have hd'' : 1 - (1 - r + r * r) = r * (1 - r) := by
      let pL := sSub pC1 (sAdd (sSub pC1 pV0) (sMul pV0 pV0))
      let pR := sMul pV0 (sSub pC1 pV0)
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := r) (x1 := 0) (x2 := 0) (x3 := 0) (x4 := 0) hchk
      simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0] at hev
      exact hev
    rw [hd'']; exact mul_nonneg' (le_of_lt' hr0) (le_of_lt' h1mr)
  have hx1_sq : (x - 1) * (x - 1) ≤ γ := by
    have h1 : (x - 1) * (x - 1) = absR (x - 1) * absR (x - 1) := by
      rw [← absR_mul, absR_of_nonneg (sq_nonneg' (x - 1))]
    rw [h1]
    have h2 : absR (x - 1) * absR (x - 1) ≤ γ * γ :=
      le_trans' (mul_le_mul_of_nonneg_right' hxγ (absR_nonneg _)) (mul_le_mul_of_nonneg_left' hxγ hγ0)
    have h3 : γ * γ ≤ γ := by
      have h := mul_le_mul_of_nonneg_left' hγ1 hγ0; rw [mul_one'] at h; exact h
    exact le_trans' h2 h3
  have hy1_sq : (y - 1) * (y - 1) ≤ γ := by
    have h1 : (y - 1) * (y - 1) = absR (y - 1) * absR (y - 1) := by
      rw [← absR_mul, absR_of_nonneg (sq_nonneg' (y - 1))]
    rw [h1]
    have h2 : absR (y - 1) * absR (y - 1) ≤ γ * γ :=
      le_trans' (mul_le_mul_of_nonneg_right' hyγ (absR_nonneg _)) (mul_le_mul_of_nonneg_left' hyγ hγ0)
    have h3 : γ * γ ≤ γ := by
      have h := mul_le_mul_of_nonneg_left' hγ1 hγ0; rw [mul_one'] at h; exact h
    exact le_trans' h2 h3
  have ht1 : (1 - r + r * r) * ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y) ≤ ofNatR 2 / m * γ := by
    have hsum : (x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y ≤ ofNatR 2 / m * γ := by
      have ha' : (x - 1) * (x - 1) / x ≤ γ / m :=
        le_trans' (div_le_div_of_nonneg_right' hx1_sq hx) (div_le_div_of_nonneg_left' hγ0 hm hmx)
      have hb' : (y - 1) * (y - 1) / y ≤ γ / m :=
        le_trans' (div_le_div_of_nonneg_right' hy1_sq hy) (div_le_div_of_nonneg_left' hγ0 hm hmy)
      have hc' := add_le_add' ha' hb'
      have h2m : γ / m + γ / m = ofNatR 2 / m * γ := by
        show γ * F.inv m + γ * F.inv m = ((0 + 1 + 1) * F.inv m) * γ
        rw [zero_add', right_distrib', one_mul', right_distrib', mul_comm' (F.inv m) γ]
      rw [h2m] at hc'; exact hc'
    have hnonneg : 0 ≤ (x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y :=
      add_nonneg' (div_nonneg' (sq_nonneg' _) hx) (div_nonneg' (sq_nonneg' _) hy)
    have h1 := mul_le_mul_of_nonneg_right' h1mr_r2_le1 hnonneg
    rw [one_mul'] at h1; exact le_trans' h1 hsum
  have ht2 : r * ((x - y) * (x - y) / (x * y)) ≤ ofNatR 4 / (m * m) * γ := by
    have hxy_abs : absR (x - y) ≤ ofNatR 2 * γ := by
      have hre : x - y = (x - 1) + -(y - 1) := by
        rw [sub_def', sub_def', sub_def', neg_add', neg_neg', add_assoc' x (-1),
            add_comm' (-y) (1 : R), ← add_assoc' (-1 : R) 1 (-y), add_left_neg', zero_add']
      rw [hre]
      have h1 := absR_add_le (x - 1) (-(y - 1))
      rw [absR_neg] at h1
      have h2 := add_le_add' hxγ hyγ
      have h2g : γ + γ = ofNatR 2 * γ := by
        show γ + γ = (0 + 1 + 1) * γ; rw [zero_add', right_distrib', one_mul']
      rw [h2g] at h2; exact le_trans' h1 h2
    have hxy_sq : (x - y) * (x - y) ≤ ofNatR 4 * γ := by
      have h1 : (x - y) * (x - y) = absR (x - y) * absR (x - y) := by
        rw [← absR_mul, absR_of_nonneg (sq_nonneg' _)]
      rw [h1]
      have h2 : absR (x - y) * absR (x - y) ≤ (ofNatR 2 * γ) * (ofNatR 2 * γ) :=
        le_trans' (mul_le_mul_of_nonneg_right' hxy_abs (absR_nonneg _))
          (mul_le_mul_of_nonneg_left' hxy_abs (mul_nonneg' (ofNatR_nonneg 2) hγ0))
      have h3 : (ofNatR 2 * γ) * (ofNatR 2 * γ) = ofNatR 4 * (γ * γ) := by
        rw [swap4' (ofNatR 2) γ (ofNatR 2) γ, ← ofNatR_mul]
      have h4 : γ * γ ≤ γ := by
        have h := mul_le_mul_of_nonneg_left' hγ1 hγ0; rw [mul_one'] at h; exact h
      exact le_trans' h2 (by rw [h3]; exact mul_le_mul_of_nonneg_left' h4 (ofNatR_nonneg 4))
    have hmm_le : m * m ≤ x * y :=
      le_trans' (mul_le_mul_of_nonneg_right' hmx (le_of_lt' hm)) (mul_le_mul_of_nonneg_left' hmy (le_of_lt' hx))
    have hdiv : (x - y) * (x - y) / (x * y) ≤ ofNatR 4 / (m * m) * γ := by
      have h1 := le_trans' (div_le_div_of_nonneg_right' hxy_sq hxy)
        (div_le_div_of_nonneg_left' (mul_nonneg' (ofNatR_nonneg 4) hγ0) (mul_pos' hm hm) hmm_le)
      have hR : ofNatR 4 * γ / (m * m) = ofNatR 4 / (m * m) * γ := by
        change (ofNatR 4 * γ) * F.inv (m * m) = (ofNatR 4 * F.inv (m * m)) * γ
        rw [mul_assoc', mul_comm' γ, ← mul_assoc']
      rw [hR] at h1; exact h1
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' hr1) (div_nonneg' (sq_nonneg' (x - y)) hxy)
    rw [one_mul'] at h1; exact le_trans' h1 hdiv
  have ht3 : r * (1 - r) * (x + y + 1 / (x * y) - ofNatR 3) ≤ (ofNatR 2 + (M + 1) / (m * m)) * γ := by
    have hr1r_le1 : r * (1 - r) ≤ 1 := by
      have h1 : 1 - r ≤ 1 := by
        apply le_of_sub_nonneg'
        have hd' : 1 - (1 - r) = r := by
          rw [sub_def', sub_def', neg_add', neg_neg', ← add_assoc', add_right_neg', zero_add']
        rw [hd']; exact le_of_lt' hr0
      have h2 := mul_le_mul_of_nonneg_left' h1 (le_of_lt' hr0)
      rw [mul_one'] at h2; exact le_trans' h2 (le_of_lt' hr1)
    have h3_nonneg : 0 ≤ x + y + 1 / (x * y) - ofNatR 3 := by
      have h := am_gm_three' hx hy
      have h3eq : (1 : R) + 1 + 1 = ofNatR 3 := by show (1 : R) + 1 + 1 = 0 + 1 + 1 + 1; rw [zero_add']
      rw [h3eq] at h; exact sub_nonneg_of_le' h
    have hsum3 : x + y + 1 / (x * y) - ofNatR 3 = (x - 1) + (y - 1) + (1 - x * y) / (x * y) := by
      have h3eq : ofNatR (R := R) 3 = 1 + 1 + 1 := by show (0 : R) + 1 + 1 + 1 = 1 + 1 + 1; rw [zero_add']
      have hdiv1 : (1 - x * y) / (x * y) = 1 / (x * y) - 1 := by
        show (1 - x * y) * F.inv (x * y) = 1 * F.inv (x * y) - 1
        rw [sub_mul', mul_inv_cancel' (ne_of_gt' hxy)]
      rw [h3eq, hdiv1]
      let pL := sSub (sAdd (sAdd pV0 pV1) pV2) (sAdd (sAdd pC1 pC1) pC1)
      let pR := sAdd (sAdd (sSub pV0 pC1) (sSub pV1 pC1)) (sSub pV2 pC1)
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := 1 / (x * y)) (x3 := 0) (x4 := 0) hchk
      simp only [pL, pR, eval_sAdd, eval_sSub, eval_pC1, eval_pV0, eval_pV1, eval_pV2] at hev
      exact hev
    have h1mxy_le : 1 - x * y ≤ (M + 1) * γ := by
      have hre : 1 - x * y = x * (1 - y) + (1 - x) := by
        rw [mul_sub', mul_one', sub_def', sub_def', sub_def', add_assoc' x (-(x * y)),
            add_comm' (-(x * y)) (1 + -x), ← add_assoc' x (1 + -x) (-(x * y)),
            add_comm' (1 : R) (-x), ← add_assoc' x (-x) 1, add_right_neg', zero_add']
      have h1my : 1 - y ≤ γ := by
        have h := le_absR_self (1 - y)
        have heq : absR (1 - y) = absR (y - 1) := by
          rw [← absR_neg (1 - y), sub_def', neg_add', neg_neg', add_comm', ← sub_def']
        rw [heq] at h; exact le_trans' h hyγ
      have h1mx : 1 - x ≤ γ := by
        have h := le_absR_self (1 - x)
        have heq : absR (1 - x) = absR (x - 1) := by
          rw [← absR_neg (1 - x), sub_def', neg_add', neg_neg', add_comm', ← sub_def']
        rw [heq] at h; exact le_trans' h hxγ
      have hx1my : x * (1 - y) ≤ M * γ :=
        le_trans' (mul_le_mul_of_nonneg_left' h1my (le_of_lt' hx)) (mul_le_mul_of_nonneg_right' hxM hγ0)
      rw [hre, right_distrib', one_mul']; exact add_le_add' hx1my h1mx
    have hdiv_le : (1 - x * y) / (x * y) ≤ (M + 1) / (m * m) * γ := by
      have hmm_le : m * m ≤ x * y :=
        le_trans' (mul_le_mul_of_nonneg_right' hmx (le_of_lt' hm)) (mul_le_mul_of_nonneg_left' hmy (le_of_lt' hx))
      have h1 := le_trans' (div_le_div_of_nonneg_right' h1mxy_le hxy)
        (div_le_div_of_nonneg_left' (mul_nonneg' (le_of_lt' (add_pos' hM zero_lt_one')) hγ0) (mul_pos' hm hm) hmm_le)
      have hR : (M + 1) * γ / (m * m) = (M + 1) / (m * m) * γ := by
        change ((M + 1) * γ) * F.inv (m * m) = ((M + 1) * F.inv (m * m)) * γ
        rw [mul_assoc', mul_comm' γ, ← mul_assoc']
      rw [hR] at h1; exact h1
    have htot : x + y + 1 / (x * y) - ofNatR 3 ≤ (ofNatR 2 + (M + 1) / (m * m)) * γ := by
      rw [hsum3, right_distrib']
      have h2g : (x - 1) + (y - 1) ≤ ofNatR 2 * γ := by
        have h1 := add_le_add' (le_trans' (le_absR_self _) hxγ) (le_trans' (le_absR_self _) hyγ)
        have h2 : γ + γ = ofNatR 2 * γ := by show γ + γ = (0 + 1 + 1) * γ; rw [zero_add', right_distrib', one_mul']
        rw [h2] at h1; exact h1
      exact add_le_add' h2g hdiv_le
    have h1 := mul_le_mul_of_nonneg_right' hr1r_le1 h3_nonneg
    rw [one_mul'] at h1; exact le_trans' h1 htot
  have hsum_all := add_le_add' (add_le_add' ht1 ht2) ht3
  rw [← right_distrib', ← right_distrib', ← add_assoc' (ofNatR 2 / m + ofNatR 4 / (m * m)) (ofNatR 2)] at hsum_all
  exact hsum_all

private theorem half_add_half {R : Type} [F : RealField R] (z : R) :
    z / ofNatR 2 + z / ofNatR 2 = z := by
  have h2pos : (0 : R) < ofNatR 2 := by
    show (0 : R) < 0 + 1 + 1; rw [zero_add']; exact add_pos' zero_lt_one' zero_lt_one'
  have h1 : z / ofNatR 2 + z / ofNatR 2 = (ofNatR 2 * z) / ofNatR 2 := by
    show z * F.inv (ofNatR 2) + z * F.inv (ofNatR 2) = ((0 + 1 + 1) * z) * F.inv (ofNatR 2)
    rw [zero_add', right_distrib', one_mul', right_distrib']
  rw [h1]
  show (ofNatR 2 * z) * F.inv (ofNatR 2) = z
  rw [mul_comm' (ofNatR 2) z, mul_assoc', mul_inv_cancel' (ne_of_gt' h2pos), mul_one']

private theorem sub_half_eq {R : Type} [F : RealField R] (z : R) :
    z + -(z / ofNatR 2) = z / ofNatR 2 := by
  have h := congrArg (· + -(z / ofNatR 2)) (half_add_half z).symm
  change z + -(z / ofNatR 2) = (z / ofNatR 2 + z / ofNatR 2) + -(z / ofNatR 2) at h
  rw [add_assoc', add_right_neg', add_zero'] at h
  exact h

private theorem quarter_add_quarter {R : Type} [F : RealField R] {z D : R} (hD : 0 < D) :
    z / (ofNatR 4 * D) + z / (ofNatR 4 * D) = z / (ofNatR 2 * D) := by
  have h2pos : (0 : R) < ofNatR 2 := by
    show (0 : R) < 0 + 1 + 1; rw [zero_add']; exact add_pos' zero_lt_one' zero_lt_one'
  have h4pos : (0 : R) < ofNatR 4 := by
    show (0 : R) < 0 + 1 + 1 + 1 + 1; rw [zero_add']
    exact add_pos' (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one') zero_lt_one'
  have h4eq : ofNatR (R := R) 4 = ofNatR 2 * ofNatR 2 := ofNatR_mul 2 2
  have hmul : (z / (ofNatR 4 * D) + z / (ofNatR 4 * D)) * (ofNatR 2 * D) = z := by
    rw [right_distrib']
    have hterm : z / (ofNatR 4 * D) * (ofNatR 2 * D) = z / ofNatR 2 := by
      have hm2 : (z / (ofNatR 4 * D) * (ofNatR 2 * D)) * ofNatR 2 = z := by
        have hmul4 : (ofNatR 2 * D) * ofNatR 2 = ofNatR 4 * D := by
          rw [mul_comm' (ofNatR 2 * D) (ofNatR 2), ← mul_assoc' (ofNatR 2) (ofNatR 2) D, ← h4eq]
        rw [mul_assoc', hmul4, div_mul_cancel' (ne_of_gt' (mul_pos' h4pos hD))]
      have h3 := congrArg (· * F.inv (ofNatR 2)) hm2
      change ((z / (ofNatR 4 * D) * (ofNatR 2 * D)) * ofNatR 2) * F.inv (ofNatR 2) = z / ofNatR 2 at h3
      rw [mul_assoc', mul_inv_cancel' (ne_of_gt' h2pos), mul_one'] at h3; exact h3
    rw [hterm, half_add_half]
  have h3 := congrArg (· * F.inv (ofNatR 2 * D)) hmul
  change ((z / (ofNatR 4 * D) + z / (ofNatR 4 * D)) * (ofNatR 2 * D)) * F.inv (ofNatR 2 * D) = _ at h3
  rw [mul_assoc', mul_inv_cancel' (ne_of_gt' (mul_pos' h2pos hD)), mul_one'] at h3; exact h3

set_option maxRecDepth 200000 in
/-- Complete Case 2 convergence: `b > 1` and `a > d` implies `u n → 1`. -/
theorem case2_converges {a b c d : R} {u : Nat → R}
    (hchk_2ii : ok5 p2ii_diff = true)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (heq : a + b = d + 1 + c)
    (hb1 : 1 < b) (had : d < a)
    (hu0 : 0 < u 0) (hu1 : 0 < u 1)
    (hrec : ∀ n, u (n + 2) = uStep a b c d (u (n + 1)) (u n)) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (u n - 1) < ε := by
  let A := a - d
  let B := b - 1
  have hA : 0 < A := sub_pos_of_lt' had
  have hB : 0 < B := sub_pos_of_lt' hb1
  have ha_eq : a = d + A := by
    show a = d + (a - d); rw [sub_def', add_comm' a (-d), ← add_assoc', add_right_neg', zero_add']
  have hb_eq : b = 1 + B := by
    show b = 1 + (b - 1); rw [sub_def', add_comm' b (-1), ← add_assoc', add_right_neg', zero_add']
  have hc_eq : c = A + B := by
    have h1 : (d + A) + (1 + B) = d + 1 + c := by rw [← ha_eq, ← hb_eq]; exact heq
    have h2 : (d + A) + (1 + B) = d + 1 + (A + B) := by
      rw [add_assoc' d A (1 + B), ← add_assoc' A 1 B, add_comm' A 1, add_assoc' 1 A B, ← add_assoc' d 1 (A + B)]
    rw [h2] at h1
    have h3 := congrArg (-(d + 1) + ·) h1
    change -(d + 1) + (d + 1 + (A + B)) = -(d + 1) + (d + 1 + c) at h3
    rw [← add_assoc', add_left_neg', zero_add', ← add_assoc', add_left_neg', zero_add'] at h3
    exact h3.symm
  let r := B / c
  let s := A / B
  have hr0 : 0 < r := div_pos' hB hc
  have hr1 : r < 1 := by
    show B / c < 1
    apply (div_lt_iff' hc).mpr
    rw [one_mul', hc_eq]
    have h := add_lt_add_right' hA B; rw [zero_add'] at h; exact h
  have hs0 : 0 < s := div_pos' hA hB
  have hrs : r * s = 1 - r := by
    have hmul : (r * s) * c = (1 - r) * c := by
      show ((B / c) * (A / B)) * c = (1 - B / c) * c
      rw [mul_assoc' (B / c) (A / B) c, mul_comm' (A / B) c, ← mul_assoc' (B / c) c (A / B),
          div_mul_cancel' (ne_of_gt' hc), mul_comm' B (A / B), div_mul_cancel' (ne_of_gt' hB),
          sub_mul', one_mul', div_mul_cancel' (ne_of_gt' hc), hc_eq, sub_def', add_assoc',
          add_right_neg', add_zero']
    have h1 := congrArg (· * F.inv c) hmul
    change ((r * s) * c) * F.inv c = ((1 - r) * c) * F.inv c at h1
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hc), mul_one',
        mul_assoc', mul_inv_cancel' (ne_of_gt' hc), mul_one'] at h1
    exact h1
  have hrs_div : s = (1 - r) / r := by
    have h1 := congrArg (· * F.inv r) hrs
    change (r * s) * F.inv r = (1 - r) / r at h1
    rw [mul_comm' r s, mul_assoc', mul_inv_cancel' (ne_of_gt' hr0), mul_one'] at h1
    exact h1
  have hpos : ∀ n, 0 < u n := seq_pos ha hb hc hd hu0 hu1 hrec
  let V0 := Vlyness r s 1 1
  let K := Vlyness r s (u 1) (u 0)
  have hV_ge_V0 : ∀ x y : R, 0 < x → 0 < y → V0 ≤ Vlyness r s x y := by
    intro x y hx hy
    have hdiff := Vlyness_diff_ge hr0 hr1 hrs_div hx hy
    have h0 : 0 ≤ (1 - r + r * r) * ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y) :=
      mul_nonneg' (le_trans' (by
        have h3 : (0 : R) < (1 + 1 + 1) / (1 + 1 + 1 + 1) := div_pos'
          (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one')
          (add_pos' (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one') zero_lt_one')
        exact le_of_lt' h3) (one_sub_r_add_sq_ge (r := r)))
        (add_nonneg' (div_nonneg' (sq_nonneg' _) hx) (div_nonneg' (sq_nonneg' _) hy))
    exact le_of_sub_nonneg' (le_trans' h0 hdiff)
  have hK_pos : 0 < K := by
    unfold K Vlyness
    exact div_pos' (mul_pos' (mul_pos' (add_pos' hu1 hr0) (add_pos' hu0 hr0))
      (add_pos' (add_pos' hs0 hu1) hu0)) (mul_pos' hu1 hu0)
  let m := r * r * s / (K * K)
  let M := K
  have hm_pos : 0 < m := div_pos' (mul_pos' (mul_pos' hr0 hr0) hs0) (mul_pos' hK_pos hK_pos)
  have hM_pos : 0 < M := hK_pos
  -- Step monotonicity and invariance of [m, M] along idx2 u
  have h_inv_step : ∀ n, m ≤ u n → u n ≤ M → m ≤ u (n + 1) → u (n + 1) ≤ M →
      Vlyness r s (u (nextIdx2 u n + 1)) (u (nextIdx2 u n)) ≤ Vlyness r s (u (n + 1)) (u n) := by
    intro n hmn hnM hmn1 hn1M
    unfold nextIdx2
    by_cases hcond : 0 < (u (n + 2) - 1) * (u n - u (n + 2))
    · simp only [hcond, ite_true]
      have hrec1 : u (n + 2) = uStep (d + A) (1 + B) (A + B) d (u (n + 1)) (u n) := by
        rw [← ha_eq, ← hb_eq, ← hc_eq]; exact hrec n
      have hrec2 : u (n + 3) = uStep (d + A) (1 + B) (A + B) d (u (n + 2)) (u (n + 1)) := by
        rw [← ha_eq, ← hb_eq, ← hc_eq]; exact hrec (n + 1)
      cases lt_trichotomy' 1 (u (n + 2)) with
      | inl h1z1 =>
        have hz1y : u (n + 2) < u n := by
          cases lt_or_ge' (u (n + 2)) (u n) with
          | inl h => exact h
          | inr hle =>
            have hnp : (u (n + 2) - 1) * (u n - u (n + 2)) ≤ 0 := by
              have h1 := mul_le_mul_of_nonneg_left' (sub_nonpos_of_le' hle) (le_of_lt' (sub_pos_of_lt' h1z1))
              rw [mul_zero'] at h1; exact h1
            exact absurd hnp (not_le_of_lt' hcond)
        have hdrop := Vlyness_two_step_drop_subcase1 hA hB hd (hpos (n + 1)) (hpos n) hn1M hnM
          (hrec1 ▸ h1z1) (hrec1 ▸ hz1y)
        dsimp only at hdrop
        have h0 : 0 ≤ A * A / ((A + B) * (A + B) * M * M * M * (d + A + (1 + B) * M) * B * B) *
            ((u (n + 2) - 1) * (u (n + 2) - 1)) :=
          mul_nonneg' (div_nonneg' (mul_nonneg' (le_of_lt' hA) (le_of_lt' hA))
            (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (add_pos' hA hB) (add_pos' hA hB)) hM_pos) hM_pos) hM_pos)
              (add_pos' (add_pos_of_nonneg_of_pos' hd hA) (mul_pos' (add_pos' zero_lt_one' hB) hM_pos))) hB) hB))
            (sq_nonneg' _)
        have hge : 0 ≤ Vlyness r s (u (n + 1)) (u n) - Vlyness r s (u (n + 3)) (u (n + 2)) := by
          have h1 : Vlyness (B / (A + B)) (A / B) (u (n + 1)) (u n) -
              Vlyness (B / (A + B)) (A / B) (u (n + 3)) (u (n + 2)) =
              Vlyness r s (u (n + 1)) (u n) - Vlyness r s (u (n + 3)) (u (n + 2)) := by
            show Vlyness (B / (A + B)) (A / B) (u (n + 1)) (u n) -
              Vlyness (B / (A + B)) (A / B) (u (n + 3)) (u (n + 2)) =
              Vlyness (B / c) (A / B) (u (n + 1)) (u n) - Vlyness (B / c) (A / B) (u (n + 3)) (u (n + 2))
            rw [hc_eq]
          rw [← h1]
          have h2 : uStep (d + A) (1 + B) (A + B) d (uStep (d + A) (1 + B) (A + B) d (u (n + 1)) (u n)) (u (n + 1)) = u (n + 3) := by
            rw [← hrec1, ← hrec2]
          rw [h2, ← hrec1] at hdrop
          exact le_trans' h0 hdrop
        exact le_of_sub_nonneg' hge
      | inr hrest =>
        cases hrest with
        | inl heq1 =>
          rw [← heq1, sub_def', add_right_neg', zero_mul'] at hcond
          exact absurd hcond (lt_irrefl' 0)
        | inr hz11 =>
          have hyz1 : u n < u (n + 2) := by
            cases lt_or_ge' (u n) (u (n + 2)) with
            | inl h => exact h
            | inr hle =>
              have hnp : (u (n + 2) - 1) * (u n - u (n + 2)) ≤ 0 := by
                have h1 := mul_le_mul_of_nonneg_right' (sub_nonpos_of_le' (le_of_lt' hz11)) (sub_nonneg_of_le' hle)
                rw [zero_mul'] at h1; exact h1
              exact absurd hnp (not_le_of_lt' hcond)
          have hdrop := Vlyness_two_step_drop_subcase2 hchk_2ii hA hB hd hm_pos hmn1 hmn
            (hrec1 ▸ hyz1) (hrec1 ▸ hz11)
          dsimp only at hdrop
          have h0 : 0 ≤ (ofNatR 6 * A / (1 + B)) /
              ((A + B) * (A + B) * (d + A + (1 + B)) * (d + 1 + (A + B)) * powR (1 / m) 18) *
              powR (1 - u (n + 2)) 6 :=
            mul_nonneg' (div_nonneg' (div_nonneg' (mul_nonneg' (ofNatR_nonneg 6) (le_of_lt' hA)) (add_pos' zero_lt_one' hB))
              (mul_pos' (mul_pos' (mul_pos' (mul_pos' (add_pos' hA hB) (add_pos' hA hB))
                (add_pos' (add_pos_of_nonneg_of_pos' hd hA) (add_pos' zero_lt_one' hB)))
                (add_pos' (add_pos_of_nonneg_of_pos' hd zero_lt_one') (add_pos' hA hB)))
                (powR_pos (div_pos' zero_lt_one' hm_pos) 18)))
              (powR_nonneg (le_of_lt' (sub_pos_of_lt' hz11)) 6)
          have hge : 0 ≤ Vlyness r s (u (n + 1)) (u n) - Vlyness r s (u (n + 3)) (u (n + 2)) := by
            have h1 : Vlyness (B / (A + B)) (A / B) (u (n + 1)) (u n) -
                Vlyness (B / (A + B)) (A / B) (u (n + 3)) (u (n + 2)) =
                Vlyness r s (u (n + 1)) (u n) - Vlyness r s (u (n + 3)) (u (n + 2)) := by
              show Vlyness (B / (A + B)) (A / B) (u (n + 1)) (u n) -
                Vlyness (B / (A + B)) (A / B) (u (n + 3)) (u (n + 2)) =
                Vlyness (B / c) (A / B) (u (n + 1)) (u n) - Vlyness (B / c) (A / B) (u (n + 3)) (u (n + 2))
              rw [hc_eq]
            rw [← h1]
            have h2 : uStep (d + A) (1 + B) (A + B) d (uStep (d + A) (1 + B) (A + B) d (u (n + 1)) (u n)) (u (n + 1)) = u (n + 3) := by
              rw [← hrec1, ← hrec2]
            rw [h2, ← hrec1] at hdrop
            exact le_trans' h0 hdrop
          exact le_of_sub_nonneg' hge
    · simp only [hcond, ite_false]
      have hnp : (u (n + 2) - 1) * (u n - u (n + 2)) ≤ 0 := by
        cases lt_or_ge' 0 ((u (n + 2) - 1) * (u n - u (n + 2))) with
        | inl h => exact absurd h hcond
        | inr h => exact h
      have hstep := Vlyness_step_eq hA hB hd (hpos (n + 1)) (hpos n)
      dsimp only at hstep
      have hrec1 : u (n + 2) = uStep (d + A) (1 + B) (A + B) d (u (n + 1)) (u n) := by
        rw [← ha_eq, ← hb_eq, ← hc_eq]; exact hrec n
      have h1 : Vlyness r s (u (n + 2)) (u (n + 1)) - Vlyness r s (u (n + 1)) (u n) =
          (d + u (n + 1)) * (u (n + 1) + r) / (c * u (n + 1) * u n * u (n + 2)) *
          ((u (n + 2) - 1) * (u n - u (n + 2))) := by
        have hr' : B / (A + B) = r := by show B / (A + B) = B / c; rw [hc_eq]
        rw [← hrec1, hr', ← hc_eq] at hstep
        exact hstep
      have hcoeff : 0 < (d + u (n + 1)) * (u (n + 1) + r) / (c * u (n + 1) * u n * u (n + 2)) :=
        div_pos' (mul_pos' (add_pos_of_nonneg_of_pos' hd (hpos (n + 1))) (add_pos' (hpos (n + 1)) hr0))
          (mul_pos' (mul_pos' (mul_pos' hc (hpos (n + 1))) (hpos n)) (hpos (n + 2)))
      have hle0 : Vlyness r s (u (n + 2)) (u (n + 1)) - Vlyness r s (u (n + 1)) (u n) ≤ 0 := by
        rw [h1]
        have h := mul_le_mul_of_nonneg_left' hnp (le_of_lt' hcoeff)
        rw [mul_zero'] at h; exact h
      exact le_of_sub_nonneg' (by
        have h := neg_le_neg' hle0
        rw [neg_zero', sub_def', neg_add', neg_neg', add_comm', ← sub_def'] at h
        exact h)
  -- Induction along idx2 u: V(idx2 u k) <= K and u(idx2 u k), u(idx2 u k + 1) in [m, M]
  have h_idx_inv : ∀ k, Vlyness r s (u (idx2 u k + 1)) (u (idx2 u k)) ≤ K ∧
      m ≤ u (idx2 u k) ∧ u (idx2 u k) ≤ M ∧ m ≤ u (idx2 u k + 1) ∧ u (idx2 u k + 1) ≤ M := by
    intro k
    induction k with
    | zero =>
      have hco := Vlyness_coercive hr0 hs0 (hpos 1) (hpos 0) (le_refl' K)
      exact ⟨le_refl' K, hco.2.2.1, hco.2.2.2, hco.1, hco.2.1⟩
    | succ k ih =>
      rcases ih with ⟨hVk, hmk, hkM, hmk1, hk1M⟩
      have hstep := h_inv_step (idx2 u k) hmk hkM hmk1 hk1M
      have hVk1 : Vlyness r s (u (idx2 u (k + 1) + 1)) (u (idx2 u (k + 1))) ≤ K := le_trans' hstep hVk
      have hco := Vlyness_coercive hr0 hs0 (hpos (idx2 u (k + 1) + 1)) (hpos (idx2 u (k + 1))) hVk1
      exact ⟨hVk1, hco.2.2.1, hco.2.2.2, hco.1, hco.2.1⟩
  -- Therefore EVERY u n is in [m, M]!
  have h_all_bounds : ∀ n, m ≤ u n ∧ u n ≤ M := by
    intro n
    rcases idx2_covers u 0 n (Nat.zero_le n) with ⟨k, _, hcov⟩
    rcases h_idx_inv k with ⟨_, hmk, hkM, hmk1, hk1M⟩
    cases hcov with
    | inl h => rw [h]; exact ⟨hmk, hkM⟩
    | inr h => rw [h]; exact ⟨hmk1, hk1M⟩
  have hV_mono_step : ∀ k, Vlyness r s (u (idx2 u (k + 1) + 1)) (u (idx2 u (k + 1))) ≤
      Vlyness r s (u (idx2 u k + 1)) (u (idx2 u k)) := by
    intro k
    exact h_inv_step (idx2 u k) (h_all_bounds _).1 (h_all_bounds _).2 (h_all_bounds _).1 (h_all_bounds _).2
  have hV_mono : ∀ k1 k2, k1 ≤ k2 →
      Vlyness r s (u (idx2 u k2 + 1)) (u (idx2 u k2)) ≤
      Vlyness r s (u (idx2 u k1 + 1)) (u (idx2 u k1)) := by
    intro k1 k2 hle
    induction hle with
    | refl => exact le_refl' _
    | step _ ih => exact le_trans' (hV_mono_step _) ih
  -- Quantitative drop constants on [m, M]
  let c1 := A * A / (c * c * M * M * M * (a + b * M) * B * B)
  let c2 := (ofNatR 6 * A / b) / (c * c * (a + b) * (d + 1 + c) * powR (1 / m) 18)
  let c_skip := minR c1 c2
  let c_one := m * r / (c * M * M * M)
  have hc1_pos : 0 < c1 := div_pos' (mul_pos' hA hA)
    (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hc hc) hM_pos) hM_pos) hM_pos)
      (add_pos' ha (mul_pos' hb hM_pos))) hB) hB)
  have hc2_pos : 0 < c2 := div_pos' (div_pos' (mul_pos' (by
    show (0 : R) < 0 + 1 + 1 + 1 + 1 + 1 + 1
    exact add_pos' (add_pos' (add_pos' (add_pos' (add_pos' (add_pos_of_nonneg_of_pos' (le_refl' 0) zero_lt_one') zero_lt_one') zero_lt_one') zero_lt_one') zero_lt_one') zero_lt_one') hA) hb)
    (mul_pos' (mul_pos' (mul_pos' (mul_pos' hc hc) (add_pos' ha hb))
      (add_pos' (add_pos_of_nonneg_of_pos' hd zero_lt_one') hc)) (powR_pos (div_pos' zero_lt_one' hm_pos) 18))
  have hc_skip_pos : 0 < c_skip := lt_minR_iff.mpr ⟨hc1_pos, hc2_pos⟩
  have hc_one_pos : 0 < c_one := div_pos' (mul_pos' hm_pos hr0) (mul_pos' (mul_pos' (mul_pos' hc hM_pos) hM_pos) hM_pos)
  -- Quantitative drop when nextIdx2 u n = n + 2
  have hDrop_skip : ∀ n, 0 < (u (n + 2) - 1) * (u n - u (n + 2)) →
      c_skip * powR (minR 1 (absR (u (n + 2) - 1))) 6 ≤
      Vlyness r s (u (n + 1)) (u n) - Vlyness r s (u (n + 3)) (u (n + 2)) := by
    intro n hcond
    have hrec1 : u (n + 2) = uStep (d + A) (1 + B) (A + B) d (u (n + 1)) (u n) := by
      rw [← ha_eq, ← hb_eq, ← hc_eq]; exact hrec n
    have hrec2 : u (n + 3) = uStep (d + A) (1 + B) (A + B) d (u (n + 2)) (u (n + 1)) := by
      rw [← ha_eq, ← hb_eq, ← hc_eq]; exact hrec (n + 1)
    let t := minR 1 (absR (u (n + 2) - 1))
    have ht0 : 0 ≤ t := le_minR_iff.mpr ⟨le_of_lt' zero_lt_one', absR_nonneg _⟩
    have ht1 : t ≤ 1 := minR_le_left _ _
    have hta : t ≤ absR (u (n + 2) - 1) := minR_le_right _ _
    cases lt_trichotomy' 1 (u (n + 2)) with
    | inl h1z1 =>
      have hz1y : u (n + 2) < u n := by
        cases lt_or_ge' (u (n + 2)) (u n) with
        | inl h => exact h
        | inr hle =>
          have hnp := mul_le_mul_of_nonneg_left' (sub_nonpos_of_le' hle) (le_of_lt' (sub_pos_of_lt' h1z1))
          rw [mul_zero'] at hnp; exact absurd hnp (not_le_of_lt' hcond)
      have hdrop := Vlyness_two_step_drop_subcase1 hA hB hd (hpos (n + 1)) (hpos n)
        (h_all_bounds (n + 1)).2 (h_all_bounds n).2 (hrec1 ▸ h1z1) (hrec1 ▸ hz1y)
      dsimp only at hdrop
      have h2 : uStep (d + A) (1 + B) (A + B) d (uStep (d + A) (1 + B) (A + B) d (u (n + 1)) (u n)) (u (n + 1)) = u (n + 3) := by
        rw [← hrec1, ← hrec2]
      rw [h2, ← hrec1, ← ha_eq, ← hb_eq, ← hc_eq] at hdrop
      have ht_sq : powR t 6 ≤ (u (n + 2) - 1) * (u (n + 2) - 1) := by
        have h1 := powR_six_le_sq_of_le_one ht0 ht1
        have h2' : absR (u (n + 2) - 1) = u (n + 2) - 1 := absR_of_nonneg (le_of_lt' (sub_pos_of_lt' h1z1))
        rw [h2'] at hta
        have h3 : t * t ≤ (u (n + 2) - 1) * (u (n + 2) - 1) :=
          le_trans' (mul_le_mul_of_nonneg_right' hta ht0) (mul_le_mul_of_nonneg_left' hta (le_of_lt' (sub_pos_of_lt' h1z1)))
        exact le_trans' h1 h3
      exact le_trans' (le_trans' (mul_le_mul_of_nonneg_right' (minR_le_left c1 c2) (powR_nonneg ht0 6))
        (mul_le_mul_of_nonneg_left' ht_sq (le_of_lt' hc1_pos))) hdrop
    | inr hrest =>
      cases hrest with
      | inl heq1 =>
        rw [← heq1, sub_def', add_right_neg', zero_mul'] at hcond
        exact absurd hcond (lt_irrefl' 0)
      | inr hz11 =>
        have hyz1 : u n < u (n + 2) := by
          cases lt_or_ge' (u n) (u (n + 2)) with
          | inl h => exact h
          | inr hle =>
            have hnp := mul_le_mul_of_nonneg_right' (sub_nonpos_of_le' (le_of_lt' hz11)) (sub_nonneg_of_le' hle)
            rw [zero_mul'] at hnp; exact absurd hnp (not_le_of_lt' hcond)
        have hdrop := Vlyness_two_step_drop_subcase2 hchk_2ii hA hB hd hm_pos
          (h_all_bounds (n + 1)).1 (h_all_bounds n).1 (hrec1 ▸ hyz1) (hrec1 ▸ hz11)
        dsimp only at hdrop
        have h2 : uStep (d + A) (1 + B) (A + B) d (uStep (d + A) (1 + B) (A + B) d (u (n + 1)) (u n)) (u (n + 1)) = u (n + 3) := by
          rw [← hrec1, ← hrec2]
        rw [h2, ← hrec1, ← ha_eq, ← hb_eq, ← hc_eq] at hdrop
        have ht_le : t ≤ 1 - u (n + 2) := by
          have h1 : absR (u (n + 2) - 1) = 1 - u (n + 2) := by
            rw [absR_of_nonpos (le_of_lt' (sub_neg_of_lt' hz11)), sub_def', neg_add', neg_neg', add_comm', ← sub_def']
          rw [← h1]; exact hta
        have ht6 : powR t 6 ≤ powR (1 - u (n + 2)) 6 := powR_mono ht0 ht_le 6
        exact le_trans' (le_trans' (mul_le_mul_of_nonneg_right' (minR_le_right c1 c2) (powR_nonneg ht0 6))
          (mul_le_mul_of_nonneg_left' ht6 (le_of_lt' hc2_pos))) hdrop
  -- Quantitative drop when nextIdx2 u n = n + 1
  have hDrop_one : ∀ n, ¬ 0 < (u (n + 2) - 1) * (u n - u (n + 2)) →
      c_one * (absR (u (n + 2) - 1) * absR (u n - u (n + 2))) ≤
      Vlyness r s (u (n + 1)) (u n) - Vlyness r s (u (n + 2)) (u (n + 1)) := by
    intro n hcond
    have hnp : (u (n + 2) - 1) * (u n - u (n + 2)) ≤ 0 := by
      cases lt_or_ge' 0 ((u (n + 2) - 1) * (u n - u (n + 2))) with
      | inl h => exact absurd h hcond
      | inr h => exact h
    have hstep := Vlyness_step_eq hA hB hd (hpos (n + 1)) (hpos n)
    dsimp only at hstep
    have hrec1 : u (n + 2) = uStep (d + A) (1 + B) (A + B) d (u (n + 1)) (u n) := by
      rw [← ha_eq, ← hb_eq, ← hc_eq]; exact hrec n
    have hr' : B / (A + B) = r := by show B / (A + B) = B / c; rw [hc_eq]
    rw [← hrec1, hr', ← hc_eq] at hstep
    have hdiff : Vlyness r s (u (n + 1)) (u n) - Vlyness r s (u (n + 2)) (u (n + 1)) =
        (d + u (n + 1)) * (u (n + 1) + r) / (c * u (n + 1) * u n * u (n + 2)) *
        (absR (u (n + 2) - 1) * absR (u n - u (n + 2))) := by
      have hneg : Vlyness r s (u (n + 1)) (u n) - Vlyness r s (u (n + 2)) (u (n + 1)) =
          -(Vlyness r s (u (n + 2)) (u (n + 1)) - Vlyness r s (u (n + 1)) (u n)) := by
        rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [hneg, hstep, ← mul_neg', ← absR_mul, absR_of_nonpos hnp]
    rw [hdiff]
    have hcoeff_ge : c_one ≤ (d + u (n + 1)) * (u (n + 1) + r) / (c * u (n + 1) * u n * u (n + 2)) := by
      have hnum_ge : m * r ≤ (d + u (n + 1)) * (u (n + 1) + r) := by
        have h1 : m ≤ d + u (n + 1) := by
          have := add_le_add_right' hd (u (n + 1)); rw [zero_add'] at this; exact le_trans' (h_all_bounds (n + 1)).1 this
        have h2 : r ≤ u (n + 1) + r := by
          have := add_le_add_right' (le_of_lt' (hpos (n + 1))) r; rw [zero_add'] at this; exact this
        exact le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hr0))
          (mul_le_mul_of_nonneg_left' h2 (le_of_lt' (add_pos_of_nonneg_of_pos' hd (hpos (n + 1)))))
      have hden_le : c * u (n + 1) * u n * u (n + 2) ≤ c * M * M * M := by
        have h1 := mul_le_mul_of_nonneg_left' (h_all_bounds (n + 1)).2 (le_of_lt' hc)
        have h2 := le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' (hpos n)))
          (mul_le_mul_of_nonneg_left' (h_all_bounds n).2 (le_of_lt' (mul_pos' hc hM_pos)))
        exact le_trans' (mul_le_mul_of_nonneg_right' h2 (le_of_lt' (hpos (n + 2))))
          (mul_le_mul_of_nonneg_left' (h_all_bounds (n + 2)).2 (le_of_lt' (mul_pos' (mul_pos' hc hM_pos) hM_pos)))
      exact le_trans'
        (div_le_div_of_nonneg_left' (le_of_lt' (mul_pos' hm_pos hr0))
          (mul_pos' (mul_pos' (mul_pos' hc (hpos (n + 1))) (hpos n)) (hpos (n + 2))) hden_le)
        (div_le_div_of_nonneg_right' hnum_ge (mul_pos' (mul_pos' (mul_pos' hc (hpos (n + 1))) (hpos n)) (hpos (n + 2))))
    exact mul_le_mul_of_nonneg_right' hcoeff_ge (mul_nonneg' (absR_nonneg _) (absR_nonneg _))
  -- Unified 1-step drop whenever both |u(n+2) - 1| >= g and |u n - u(n+2)| >= g
  let dropFn : R → R := fun g => minR (c_skip * powR (minR 1 g) 6) (c_one * (g * g))
  have hdropFn_pos : ∀ g, 0 < g → 0 < dropFn g := by
    intro g hg
    exact lt_minR_iff.mpr ⟨mul_pos' hc_skip_pos (powR_pos (lt_minR_iff.mpr ⟨zero_lt_one', hg⟩) 6),
      mul_pos' hc_one_pos (mul_pos' hg hg)⟩
  have hDrop_both : ∀ n g, 0 < g → g ≤ absR (u (n + 2) - 1) → g ≤ absR (u n - u (n + 2)) →
      dropFn g ≤ Vlyness r s (u (n + 1)) (u n) - Vlyness r s (u (nextIdx2 u n + 1)) (u (nextIdx2 u n)) := by
    intro n g hg hg1 hg2
    unfold nextIdx2
    by_cases hcond : 0 < (u (n + 2) - 1) * (u n - u (n + 2))
    · simp only [hcond, ite_true]
      have h1 := hDrop_skip n hcond
      have hmin_le : minR 1 g ≤ minR 1 (absR (u (n + 2) - 1)) :=
        le_minR_iff.mpr ⟨minR_le_left _ _, le_trans' (minR_le_right _ _) hg1⟩
      have hpow := powR_mono (le_of_lt' (lt_minR_iff.mpr ⟨zero_lt_one', hg⟩)) hmin_le 6
      exact le_trans' (minR_le_left _ _) (le_trans' (mul_le_mul_of_nonneg_left' hpow (le_of_lt' hc_skip_pos)) h1)
    · simp only [hcond, ite_false]
      have h1 := hDrop_one n hcond
      have hmul : g * g ≤ absR (u (n + 2) - 1) * absR (u n - u (n + 2)) :=
        le_trans' (mul_le_mul_of_nonneg_right' hg1 (le_of_lt' hg))
          (mul_le_mul_of_nonneg_left' hg2 (absR_nonneg _))
      exact le_trans' (minR_le_right _ _) (le_trans' (mul_le_mul_of_nonneg_left' hmul (le_of_lt' hc_one_pos)) h1)
  -- Linear relation bounds on [m, M]
  let Dmax := d + M + c * M
  have hDmax_pos : 0 < Dmax := add_pos' (add_pos_of_nonneg_of_pos' hd hM_pos) (mul_pos' hc hM_pos)
  have hDn_le : ∀ n, d + u (n + 1) + c * u n ≤ Dmax := by
    intro n
    exact add_le_add' (add_le_add_left' (h_all_bounds (n + 1)).2 d)
      (mul_le_mul_of_nonneg_left' (h_all_bounds n).2 (le_of_lt' hc))
  have hlin : ∀ n, (d + u (n + 1) + c * u n) * (u (n + 2) - 1) = B * (u (n + 1) - 1) - c * (u n - 1) := by
    intro n
    have h1 := uStep_sub_one hA hB hd (hpos (n + 1)) (hpos n)
    dsimp only at h1
    have hrec1 : u (n + 2) = uStep (d + A) (1 + B) (A + B) d (u (n + 1)) (u n) := by
      rw [← ha_eq, ← hb_eq, ← hc_eq]; exact hrec n
    rw [← hrec1, ← hc_eq] at h1
    rw [h1, mul_comm', div_mul_cancel' (ne_of_gt' (add_pos' (add_pos_of_nonneg_of_pos' hd (hpos (n + 1))) (mul_pos' hc (hpos n))))]
  -- Helper A: if |u(n+2) - 1| <= c*g/(2*Dmax) and (|u(n+1)-1| >= g or |u n - 1| >= g), then |u(n+1) - 1| >= g/2
  have hNear_prev : ∀ n g, 0 < g →
      absR (u (n + 2) - 1) ≤ c * g / (ofNatR 2 * Dmax) →
      (g ≤ absR (u (n + 1) - 1) ∨ g ≤ absR (u n - 1)) →
      g / ofNatR 2 ≤ absR (u (n + 1) - 1) := by
    intro n g hg hsmall hbig
    have h2pos : (0 : R) < ofNatR 2 := by
      show (0 : R) < 0 + 1 + 1; rw [zero_add']; exact add_pos' zero_lt_one' zero_lt_one'
    cases hbig with
    | inl h1 =>
      have hg2 : g / ofNatR 2 ≤ g := (div_le_iff' h2pos).mpr (by
        show g ≤ g * (0 + 1 + 1); rw [zero_add', left_distrib', mul_one']
        have := add_le_add_left' (le_of_lt' hg) g; rw [add_zero'] at this; exact this)
      exact le_trans' hg2 h1
    | inr h2 =>
      have hDpos : 0 < d + u (n + 1) + c * u n :=
        add_pos' (add_pos_of_nonneg_of_pos' hd (hpos (n + 1))) (mul_pos' hc (hpos n))
      have htri : c * absR (u n - 1) ≤ B * absR (u (n + 1) - 1) + Dmax * absR (u (n + 2) - 1) := by
        have hre : c * (u n - 1) = B * (u (n + 1) - 1) + -((d + u (n + 1) + c * u n) * (u (n + 2) - 1)) := by
          rw [hlin n, sub_def' (B * (u (n + 1) - 1)), neg_add', neg_neg', ← add_assoc', add_right_neg', zero_add']
        have habs := absR_add_le (B * (u (n + 1) - 1)) (-((d + u (n + 1) + c * u n) * (u (n + 2) - 1)))
        rw [← hre, absR_mul, absR_of_nonneg (le_of_lt' hc), absR_neg, absR_mul, absR_mul,
            absR_of_nonneg (le_of_lt' hB), absR_of_nonneg (le_of_lt' hDpos)] at habs
        exact le_trans' habs (add_le_add_left' (mul_le_mul_of_nonneg_right' (hDn_le n) (absR_nonneg _)) _)
      have hDsmall : Dmax * absR (u (n + 2) - 1) ≤ c * g / ofNatR 2 := by
        have h1 := mul_le_mul_of_nonneg_left' hsmall (le_of_lt' hDmax_pos)
        have h2' : Dmax * (c * g / (ofNatR 2 * Dmax)) = c * g / ofNatR 2 := by
          have hmul : (Dmax * (c * g / (ofNatR 2 * Dmax))) * ofNatR 2 = c * g := by
            rw [mul_comm' Dmax, mul_assoc', mul_comm' Dmax (ofNatR 2), div_mul_cancel' (ne_of_gt' (mul_pos' h2pos hDmax_pos))]
          have h3 := congrArg (· * F.inv (ofNatR 2)) hmul
          change ((Dmax * (c * g / (ofNatR 2 * Dmax))) * ofNatR 2) * F.inv (ofNatR 2) = c * g / ofNatR 2 at h3
          rw [mul_assoc', mul_inv_cancel' (ne_of_gt' h2pos), mul_one'] at h3
          exact h3
        rw [h2'] at h1; exact h1
      have hcg : c * g ≤ B * absR (u (n + 1) - 1) + c * g / ofNatR 2 :=
        le_trans' (mul_le_mul_of_nonneg_left' h2 (le_of_lt' hc))
          (le_trans' htri (add_le_add_left' hDsmall _))
      have hhalf : c * g / ofNatR 2 ≤ B * absR (u (n + 1) - 1) := by
        have h1 := add_le_add_right' hcg (-(c * g / ofNatR 2))
        rw [add_assoc', add_right_neg', add_zero', sub_half_eq] at h1; exact h1
      have hBc : B ≤ c := by
        rw [hc_eq]; have := add_le_add_right' (le_of_lt' hA) B; rw [zero_add'] at this; exact this
      have hBg : B * (g / ofNatR 2) ≤ B * absR (u (n + 1) - 1) := by
        have h1 : B * (g / ofNatR 2) ≤ c * (g / ofNatR 2) :=
          mul_le_mul_of_nonneg_right' hBc (le_of_lt' (div_pos' hg h2pos))
        have h2' : c * (g / ofNatR 2) = c * g / ofNatR 2 := by
          change c * (g * F.inv (ofNatR 2)) = (c * g) * F.inv (ofNatR 2); rw [mul_assoc']
        rw [h2'] at h1; exact le_trans' h1 hhalf
      have hfin := mul_le_mul_of_nonneg_left' hBg (le_of_lt' (inv_pos' hB))
      rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hB), one_mul',
          ← mul_assoc', inv_mul_cancel' (ne_of_gt' hB), one_mul'] at hfin
      exact hfin
  -- Helper B: if |u n - 1| <= eta_y and |u(n+1) - 1| >= g, then 1 nextIdx2-step drops by >= dropFn(B*g/(4*Dmax))
  have hDrop_y_near : ∀ n g, 0 < g →
      absR (u n - 1) ≤ minR (B * g / (ofNatR 2 * c)) (B * g / (ofNatR 4 * Dmax)) →
      g ≤ absR (u (n + 1) - 1) →
      dropFn (B * g / (ofNatR 4 * Dmax)) ≤
      Vlyness r s (u (n + 1)) (u n) - Vlyness r s (u (nextIdx2 u n + 1)) (u (nextIdx2 u n)) := by
    intro n g hg hy_sm hx_bg
    have h2pos : (0 : R) < ofNatR 2 := by show (0 : R) < 0 + 1 + 1; rw [zero_add']; exact add_pos' zero_lt_one' zero_lt_one'
    have h4pos : (0 : R) < ofNatR 4 := by
      show (0 : R) < 0 + 1 + 1 + 1 + 1; rw [zero_add']
      exact add_pos' (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one') zero_lt_one'
    have hDpos : 0 < d + u (n + 1) + c * u n :=
      add_pos' (add_pos_of_nonneg_of_pos' hd (hpos (n + 1))) (mul_pos' hc (hpos n))
    have hnum_ge : B * g / ofNatR 2 ≤ absR (B * (u (n + 1) - 1) - c * (u n - 1)) := by
      have htri : B * absR (u (n + 1) - 1) ≤ absR (B * (u (n + 1) - 1) - c * (u n - 1)) + c * absR (u n - 1) := by
        have hre : B * (u (n + 1) - 1) = (B * (u (n + 1) - 1) - c * (u n - 1)) + c * (u n - 1) := by
          rw [sub_def' (B * (u (n + 1) - 1)), add_assoc', add_left_neg', add_zero']
        have h1 := absR_add_le (B * (u (n + 1) - 1) - c * (u n - 1)) (c * (u n - 1))
        rw [← hre, absR_mul, absR_of_nonneg (le_of_lt' hB), absR_mul, absR_of_nonneg (le_of_lt' hc)] at h1
        exact h1
      have hcy : c * absR (u n - 1) ≤ B * g / ofNatR 2 := by
        have h1 := mul_le_mul_of_nonneg_left' (le_trans' hy_sm (minR_le_left _ _)) (le_of_lt' hc)
        have h2 : c * (B * g / (ofNatR 2 * c)) = B * g / ofNatR 2 := by
          have hmul : (c * (B * g / (ofNatR 2 * c))) * ofNatR 2 = B * g := by
            rw [mul_comm' c, mul_assoc', mul_comm' c (ofNatR 2), div_mul_cancel' (ne_of_gt' (mul_pos' h2pos hc))]
          have h3 := congrArg (· * F.inv (ofNatR 2)) hmul
          change ((c * (B * g / (ofNatR 2 * c))) * ofNatR 2) * F.inv (ofNatR 2) = B * g / ofNatR 2 at h3
          rw [mul_assoc', mul_inv_cancel' (ne_of_gt' h2pos), mul_one'] at h3; exact h3
        rw [h2] at h1; exact h1
      have hBg := le_trans' (mul_le_mul_of_nonneg_left' hx_bg (le_of_lt' hB)) (le_trans' htri (add_le_add_left' hcy _))
      have h1 := add_le_add_right' hBg (-(B * g / ofNatR 2))
      rw [add_assoc', add_right_neg', add_zero', sub_half_eq] at h1; exact h1
    have hz1_ge : B * g / (ofNatR 2 * Dmax) ≤ absR (u (n + 2) - 1) := by
      have h1 : B * g / ofNatR 2 ≤ Dmax * absR (u (n + 2) - 1) := by
        rw [← hlin n, absR_mul, absR_of_nonneg (le_of_lt' hDpos)] at hnum_ge
        exact le_trans' hnum_ge (mul_le_mul_of_nonneg_right' (hDn_le n) (absR_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left' h1 (le_of_lt' (inv_pos' hDmax_pos))
      rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hDmax_pos), one_mul'] at h2
      have hL : F.inv Dmax * (B * g / ofNatR 2) = B * g / (ofNatR 2 * Dmax) := by
        have hmul : (F.inv Dmax * (B * g / ofNatR 2)) * (ofNatR 2 * Dmax) = B * g := by
          rw [mul_comm' (ofNatR 2) Dmax, mul_assoc' (F.inv Dmax) (B * g / ofNatR 2),
              mul_comm' (B * g / ofNatR 2) (Dmax * ofNatR 2),
              ← mul_assoc' (F.inv Dmax) (Dmax * ofNatR 2),
              ← mul_assoc' (F.inv Dmax) Dmax (ofNatR 2),
              inv_mul_cancel' (ne_of_gt' hDmax_pos), one_mul',
              mul_comm' (ofNatR 2), div_mul_cancel' (ne_of_gt' h2pos)]
        have h3 := congrArg (· * F.inv (ofNatR 2 * Dmax)) hmul
        change ((F.inv Dmax * (B * g / ofNatR 2)) * (ofNatR 2 * Dmax)) * F.inv (ofNatR 2 * Dmax) = _ at h3
        rw [mul_assoc', mul_inv_cancel' (ne_of_gt' (mul_pos' h2pos hDmax_pos)), mul_one'] at h3; exact h3
      rw [hL] at h2; exact h2
    have h4_eq_half : B * g / (ofNatR 4 * Dmax) + B * g / (ofNatR 4 * Dmax) = B * g / (ofNatR 2 * Dmax) :=
      quarter_add_quarter hDmax_pos
    have hz1_ge4 : B * g / (ofNatR 4 * Dmax) ≤ absR (u (n + 2) - 1) := by
      have h1 : B * g / (ofNatR 4 * Dmax) ≤ B * g / (ofNatR 2 * Dmax) := by
        rw [← h4_eq_half]
        have := add_le_add_left' (le_of_lt' (div_pos' (mul_pos' hB hg) (mul_pos' h4pos hDmax_pos)))
          (B * g / (ofNatR 4 * Dmax))
        rw [add_zero'] at this; exact this
      exact le_trans' h1 hz1_ge
    have hyz1_ge4 : B * g / (ofNatR 4 * Dmax) ≤ absR (u n - u (n + 2)) := by
      have htri : absR (u (n + 2) - 1) ≤ absR (u n - u (n + 2)) + absR (u n - 1) := by
        have hre : u (n + 2) - 1 = -(u n - u (n + 2)) + (u n - 1) := by
          rw [sub_def', sub_def', sub_def', neg_add', neg_neg', add_comm' (-(u n)) (u (n + 2)),
              add_assoc' (u (n + 2)) (-(u n)), ← add_assoc' (-(u n)) (u n) (-1), add_left_neg', zero_add']
        rw [hre]
        have h := absR_add_le (-(u n - u (n + 2))) (u n - 1)
        rw [absR_neg] at h; exact h
      have h1 : B * g / (ofNatR 4 * Dmax) + B * g / (ofNatR 4 * Dmax) ≤
          absR (u n - u (n + 2)) + B * g / (ofNatR 4 * Dmax) := by
        rw [h4_eq_half]
        exact le_trans' hz1_ge (le_trans' htri (add_le_add_left' (le_trans' hy_sm (minR_le_right _ _)) _))
      have h2 := add_le_add_right' h1 (-(B * g / (ofNatR 4 * Dmax)))
      rw [add_assoc', add_right_neg', add_zero', add_assoc', add_right_neg', add_zero'] at h2
      exact h2
    exact hDrop_both n (B * g / (ofNatR 4 * Dmax))
      (div_pos' (mul_pos' hB hg) (mul_pos' h4pos hDmax_pos)) hz1_ge4 hyz1_ge4
  -- Helper C: if |u(n+1) - 1| <= eta_x and |u n - 1| >= g, then 1 nextIdx2-step drops by >= dropFn(c*g/(4*Dmax))
  have hDrop_x_near : ∀ n g, 0 < g →
      absR (u (n + 1) - 1) ≤ minR (c * g / (ofNatR 2 * B)) (c * g / (ofNatR 4 * Dmax)) →
      g ≤ absR (u n - 1) →
      dropFn (minR g (c * g / (ofNatR 2 * Dmax))) ≤
      Vlyness r s (u (n + 1)) (u n) - Vlyness r s (u (nextIdx2 u n + 1)) (u (nextIdx2 u n)) := by
    intro n g hg hx_sm hy_bg
    have h2pos : (0 : R) < ofNatR 2 := by show (0 : R) < 0 + 1 + 1; rw [zero_add']; exact add_pos' zero_lt_one' zero_lt_one'
    have hDpos : 0 < d + u (n + 1) + c * u n :=
      add_pos' (add_pos_of_nonneg_of_pos' hd (hpos (n + 1))) (mul_pos' hc (hpos n))
    have hBx : B * absR (u (n + 1) - 1) ≤ c * g / ofNatR 2 := by
      have h1 := mul_le_mul_of_nonneg_left' (le_trans' hx_sm (minR_le_left _ _)) (le_of_lt' hB)
      have h2 : B * (c * g / (ofNatR 2 * B)) = c * g / ofNatR 2 := by
        have hmul : (B * (c * g / (ofNatR 2 * B))) * ofNatR 2 = c * g := by
          rw [mul_comm' B, mul_assoc', mul_comm' B (ofNatR 2), div_mul_cancel' (ne_of_gt' (mul_pos' h2pos hB))]
        have h3 := congrArg (· * F.inv (ofNatR 2)) hmul
        change ((B * (c * g / (ofNatR 2 * B))) * ofNatR 2) * F.inv (ofNatR 2) = c * g / ofNatR 2 at h3
        rw [mul_assoc', mul_inv_cancel' (ne_of_gt' h2pos), mul_one'] at h3; exact h3
      rw [h2] at h1; exact h1
    have hnum_ge : c * g / ofNatR 2 ≤ absR (B * (u (n + 1) - 1) - c * (u n - 1)) := by
      have htri : c * absR (u n - 1) ≤ absR (B * (u (n + 1) - 1) - c * (u n - 1)) + B * absR (u (n + 1) - 1) := by
        have hre : c * (u n - 1) = -(B * (u (n + 1) - 1) - c * (u n - 1)) + B * (u (n + 1) - 1) := by
          rw [sub_def' (B * (u (n + 1) - 1)), neg_add', neg_neg',
              add_comm' (-(B * (u (n + 1) - 1))) (c * (u n - 1)),
              add_assoc', add_left_neg', add_zero']
        have h1 := absR_add_le (-(B * (u (n + 1) - 1) - c * (u n - 1))) (B * (u (n + 1) - 1))
        rw [← hre, absR_neg, absR_mul, absR_of_nonneg (le_of_lt' hc), absR_mul, absR_of_nonneg (le_of_lt' hB)] at h1
        exact h1
      have hcg := le_trans' (mul_le_mul_of_nonneg_left' hy_bg (le_of_lt' hc)) (le_trans' htri (add_le_add_left' hBx _))
      have h1 := add_le_add_right' hcg (-(c * g / ofNatR 2))
      rw [add_assoc', add_right_neg', add_zero', sub_half_eq] at h1; exact h1
    have hz1_ge : c * g / (ofNatR 2 * Dmax) ≤ absR (u (n + 2) - 1) := by
      have h1 : c * g / ofNatR 2 ≤ Dmax * absR (u (n + 2) - 1) := by
        rw [← hlin n, absR_mul, absR_of_nonneg (le_of_lt' hDpos)] at hnum_ge
        exact le_trans' hnum_ge (mul_le_mul_of_nonneg_right' (hDn_le n) (absR_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left' h1 (le_of_lt' (inv_pos' hDmax_pos))
      rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hDmax_pos), one_mul'] at h2
      have hL : F.inv Dmax * (c * g / ofNatR 2) = c * g / (ofNatR 2 * Dmax) := by
        have hmul : (F.inv Dmax * (c * g / ofNatR 2)) * (ofNatR 2 * Dmax) = c * g := by
          rw [mul_comm' (ofNatR 2) Dmax, mul_assoc' (F.inv Dmax) (c * g / ofNatR 2),
              mul_comm' (c * g / ofNatR 2) (Dmax * ofNatR 2),
              ← mul_assoc' (F.inv Dmax) (Dmax * ofNatR 2),
              ← mul_assoc' (F.inv Dmax) Dmax (ofNatR 2),
              inv_mul_cancel' (ne_of_gt' hDmax_pos), one_mul',
              mul_comm' (ofNatR 2), div_mul_cancel' (ne_of_gt' h2pos)]
        have h3 := congrArg (· * F.inv (ofNatR 2 * Dmax)) hmul
        change ((F.inv Dmax * (c * g / ofNatR 2)) * (ofNatR 2 * Dmax)) * F.inv (ofNatR 2 * Dmax) = _ at h3
        rw [mul_assoc', mul_inv_cancel' (ne_of_gt' (mul_pos' h2pos hDmax_pos)), mul_one'] at h3; exact h3
      rw [hL] at h2; exact h2
    -- Also (u n - 1) and (u(n+2) - 1) have opposite signs, so |u n - u(n+2)| >= |u n - 1| >= g!
    have hopp : (u n - 1) * (u (n + 2) - 1) ≤ 0 := by
      have hprod : (d + u (n + 1) + c * u n) * ((u n - 1) * (u (n + 2) - 1)) ≤ 0 := by
        have hre : (d + u (n + 1) + c * u n) * ((u n - 1) * (u (n + 2) - 1)) =
            (u n - 1) * (B * (u (n + 1) - 1) - c * (u n - 1)) := by
          rw [← hlin n, ← mul_assoc' (d + u (n + 1) + c * u n) (u n - 1),
              mul_comm' (d + u (n + 1) + c * u n) (u n - 1), mul_assoc']
        rw [hre, mul_sub']
        have h1 : (u n - 1) * (B * (u (n + 1) - 1)) ≤ c * g / ofNatR 2 * absR (u n - 1) := by
          have ha1 : (u n - 1) * (B * (u (n + 1) - 1)) ≤ absR (u n - 1) * (B * absR (u (n + 1) - 1)) := by
            have h := le_absR_self ((u n - 1) * (B * (u (n + 1) - 1)))
            rw [absR_mul, absR_mul, absR_of_nonneg (le_of_lt' hB)] at h; exact h
          have ha2 := mul_le_mul_of_nonneg_left' hBx (absR_nonneg (u n - 1))
          rw [mul_comm' (absR (u n - 1)) (c * g / ofNatR 2)] at ha2; exact le_trans' ha1 ha2
        have h2 : c * g / ofNatR 2 * absR (u n - 1) ≤ (u n - 1) * (c * (u n - 1)) := by
          have hsq : (u n - 1) * (c * (u n - 1)) = c * (absR (u n - 1) * absR (u n - 1)) := by
            rw [← mul_assoc', mul_comm' (u n - 1) c, mul_assoc', ← absR_mul, absR_of_nonneg (sq_nonneg' _)]
          rw [hsq, ← mul_assoc']
          have hhalf_le : c * g / ofNatR 2 ≤ c * absR (u n - 1) := by
            have hcg2 : c * g / ofNatR 2 ≤ c * g := (div_le_iff' h2pos).mpr (by
              show c * g ≤ (c * g) * (0 + 1 + 1); rw [zero_add', left_distrib', mul_one']
              have := add_le_add_left' (le_of_lt' (mul_pos' hc hg)) (c * g); rw [add_zero'] at this; exact this)
            exact le_trans' hcg2 (mul_le_mul_of_nonneg_left' hy_bg (le_of_lt' hc))
          exact mul_le_mul_of_nonneg_right' hhalf_le (absR_nonneg _)
        exact sub_nonpos_of_le' (le_trans' h1 h2)
      have h1 := mul_le_mul_of_nonneg_left' hprod (le_of_lt' (inv_pos' hDpos))
      rw [mul_zero', ← mul_assoc', inv_mul_cancel' (ne_of_gt' hDpos), one_mul'] at h1; exact h1
    have hyz1_ge : g ≤ absR (u n - u (n + 2)) := by
      have hge_y : absR (u n - 1) ≤ absR (u n - u (n + 2)) := by
        have hre : u n - u (n + 2) = (u n - 1) - (u (n + 2) - 1) := by
          rw [sub_def' (u n) 1, sub_def' (u (n + 2)) 1, sub_def' (u n + -1),
              neg_add', neg_neg', add_assoc' (u n) (-1),
              add_comm' (-(u (n + 2))) (1 : R), ← add_assoc' (-1 : R) 1 (-(u (n + 2))),
              add_left_neg', zero_add', ← sub_def']
        rw [hre]
        cases F.le_total 0 (u n - 1) with
        | inl hy0 =>
          have hz0 : u (n + 2) - 1 ≤ 0 := by
            cases lt_or_ge' 0 (u (n + 2) - 1) with
            | inr h => exact h
            | inl hposz =>
              have hypos : 0 < u n - 1 := by
                have := lt_of_lt_of_le' hg hy_bg
                rw [absR_of_nonneg hy0] at this; exact this
              exact absurd hopp (not_le_of_lt' (mul_pos' hypos hposz))
          have h1 : 0 ≤ -(u (n + 2) - 1) := by have := neg_le_neg' hz0; rw [neg_zero'] at this; exact this
          have h2 : u n - 1 ≤ (u n - 1) - (u (n + 2) - 1) := by
            rw [sub_def']; have := add_le_add_left' h1 (u n - 1); rw [add_zero'] at this; exact this
          rw [absR_of_nonneg hy0]; exact le_trans' h2 (le_absR_self _)
        | inr hy0 =>
          have hz0 : 0 ≤ u (n + 2) - 1 := by
            cases lt_or_ge' (u (n + 2) - 1) 0 with
            | inr h => exact h
            | inl hnegz =>
              have hyneg : u n - 1 < 0 := by
                have := lt_of_lt_of_le' hg hy_bg
                rw [absR_of_nonpos hy0] at this
                have h1 := add_lt_add_right' this (u n - 1)
                rw [zero_add', add_left_neg'] at h1; exact h1
              have hprod_pos : 0 < (u n - 1) * (u (n + 2) - 1) := by
                have h1 := mul_pos' (by have := add_lt_add_right' hyneg (-(u n - 1)); rw [add_right_neg', zero_add'] at this; exact this)
                  (by have := add_lt_add_right' hnegz (-(u (n + 2) - 1)); rw [add_right_neg', zero_add'] at this; exact this)
                rw [neg_mul', mul_neg', neg_neg'] at h1; exact h1
              exact absurd hopp (not_le_of_lt' hprod_pos)
          have h1 : -(u n - 1) ≤ -((u n - 1) - (u (n + 2) - 1)) := by
            rw [sub_def' (u n - 1) (u (n + 2) - 1), neg_add', neg_neg']
            have := add_le_add_left' hz0 (-(u n - 1)); rw [add_zero'] at this; exact this
          rw [absR_of_nonpos hy0]; exact le_trans' h1 (neg_le_absR_self _)
      exact le_trans' hy_bg hge_y
    let g' := minR g (c * g / (ofNatR 2 * Dmax))
    have hg'_pos : 0 < g' := lt_minR_iff.mpr ⟨hg, div_pos' (mul_pos' hc hg) (mul_pos' h2pos hDmax_pos)⟩
    exact hDrop_both n g' hg'_pos (le_trans' (minR_le_right _ _) hz1_ge) (le_trans' (minR_le_left _ _) hyz1_ge)
  -- Helper D: 3-step guaranteed drop whenever |u(idx2 u k) - 1| >= g or |u(idx2 u k + 1) - 1| >= g
  have h3step : ∀ g, 0 < g → ∃ δ, 0 < δ ∧ ∀ k,
      (g ≤ absR (u (idx2 u k) - 1) ∨ g ≤ absR (u (idx2 u k + 1) - 1)) →
      δ ≤ Vlyness r s (u (idx2 u k + 1)) (u (idx2 u k)) -
          Vlyness r s (u (idx2 u (k + 3) + 1)) (u (idx2 u (k + 3))) := by
    intro g hg
    have h2pos : (0 : R) < ofNatR 2 := by show (0 : R) < 0 + 1 + 1; rw [zero_add']; exact add_pos' zero_lt_one' zero_lt_one'
    have h4pos : (0 : R) < ofNatR 4 := by
      show (0 : R) < 0 + 1 + 1 + 1 + 1; rw [zero_add']
      exact add_pos' (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one') zero_lt_one'
    let g1 := g / ofNatR 2
    let g2 := g1 / ofNatR 2
    let g3 := c * g2 / (ofNatR 2 * Dmax)
    have hg1 : 0 < g1 := div_pos' hg h2pos
    have hg2 : 0 < g2 := div_pos' hg1 h2pos
    have hg3 : 0 < g3 := div_pos' (mul_pos' hc hg2) (mul_pos' h2pos hDmax_pos)
    let C1 := (d + (1 + c) * M + b) / b
    let C2 := 1 + (1 + B / m) * C1
    have hC2_pos : 0 < C2 := add_pos' zero_lt_one' (mul_pos' (add_pos' zero_lt_one' (div_pos' hB hm_pos))
      (div_pos' (add_pos' (add_pos_of_nonneg_of_pos' hd (mul_pos' (add_pos' zero_lt_one' hc) hM_pos)) hb) hb))
    -- Smallness threshold eta small enough for ALL 4 subcases simultaneously
    let eta := minR (minR (minR (c * g2 / (ofNatR 2 * Dmax)) (B * g3 / (ofNatR 2 * c)))
                         (minR (B * g3 / (ofNatR 4 * Dmax)) (c * g2 / (ofNatR 2 * B))))
                    (minR (minR (c * g2 / (ofNatR 4 * Dmax)) (g / (ofNatR 4 * C2)))
                         (minR (g / ofNatR 2) (1 : R)))
    have heta_pos : 0 < eta :=
      lt_minR_iff.mpr ⟨lt_minR_iff.mpr ⟨lt_minR_iff.mpr ⟨div_pos' (mul_pos' hc hg2) (mul_pos' h2pos hDmax_pos),
        div_pos' (mul_pos' hB hg3) (mul_pos' h2pos hc)⟩,
        lt_minR_iff.mpr ⟨div_pos' (mul_pos' hB hg3) (mul_pos' h4pos hDmax_pos),
        div_pos' (mul_pos' hc hg2) (mul_pos' h2pos hB)⟩⟩,
        lt_minR_iff.mpr ⟨lt_minR_iff.mpr ⟨div_pos' (mul_pos' hc hg2) (mul_pos' h4pos hDmax_pos),
        div_pos' hg (mul_pos' h4pos hC2_pos)⟩,
        lt_minR_iff.mpr ⟨div_pos' hg h2pos, zero_lt_one'⟩⟩⟩
    let δ := minR (minR (dropFn (B * g3 / (ofNatR 4 * Dmax))) (dropFn (minR g2 (c * g2 / (ofNatR 2 * Dmax)))))
                  (dropFn eta)
    have hδ_pos : 0 < δ :=
      lt_minR_iff.mpr ⟨lt_minR_iff.mpr ⟨hdropFn_pos _ (div_pos' (mul_pos' hB hg3) (mul_pos' h4pos hDmax_pos)),
        hdropFn_pos _ (lt_minR_iff.mpr ⟨hg2, div_pos' (mul_pos' hc hg2) (mul_pos' h2pos hDmax_pos)⟩)⟩,
        hdropFn_pos _ heta_pos⟩
    refine ⟨δ, hδ_pos, ?_⟩
    intro k hbig
    -- Note V(idx k) - V(idx(k+3)) = D0 + D1 + D2 >= each D_j individually!
    let n0 := idx2 u k
    let n1 := idx2 u (k + 1)
    let n2 := idx2 u (k + 2)
    let n3 := idx2 u (k + 3)
    have hD0_le : Vlyness r s (u (n0 + 1)) (u n0) - Vlyness r s (u (n1 + 1)) (u n1) ≤
        Vlyness r s (u (n0 + 1)) (u n0) - Vlyness r s (u (n3 + 1)) (u n3) := by
      rw [sub_def', sub_def']
      exact add_le_add_left' (neg_le_neg' (hV_mono (k + 1) (k + 3) (by omega))) _
    have hD1_le : Vlyness r s (u (n1 + 1)) (u n1) - Vlyness r s (u (n2 + 1)) (u n2) ≤
        Vlyness r s (u (n0 + 1)) (u n0) - Vlyness r s (u (n3 + 1)) (u n3) := by
      rw [sub_def', sub_def']
      exact add_le_add' (hV_mono k (k + 1) (by omega)) (neg_le_neg' (hV_mono (k + 2) (k + 3) (by omega)))
    have hD2_le : Vlyness r s (u (n2 + 1)) (u n2) - Vlyness r s (u (n3 + 1)) (u n3) ≤
        Vlyness r s (u (n0 + 1)) (u n0) - Vlyness r s (u (n3 + 1)) (u n3) := by
      rw [sub_def', sub_def']
      exact add_le_add_right' (hV_mono k (k + 2) (by omega)) _
    -- Extract the bounds from eta
    have heta_1 : eta ≤ c * g2 / (ofNatR 2 * Dmax) := le_trans' (minR_le_left _ _) (le_trans' (minR_le_left _ _) (minR_le_left _ _))
    have heta_2 : eta ≤ B * g3 / (ofNatR 2 * c) := le_trans' (minR_le_left _ _) (le_trans' (minR_le_left _ _) (minR_le_right _ _))
    have heta_3 : eta ≤ B * g3 / (ofNatR 4 * Dmax) := le_trans' (minR_le_left _ _) (le_trans' (minR_le_right _ _) (minR_le_left _ _))
    have heta_4 : eta ≤ c * g2 / (ofNatR 2 * B) := le_trans' (minR_le_left _ _) (le_trans' (minR_le_right _ _) (minR_le_right _ _))
    have heta_5 : eta ≤ c * g2 / (ofNatR 4 * Dmax) := le_trans' (minR_le_right _ _) (le_trans' (minR_le_left _ _) (minR_le_left _ _))
    have heta_6 : eta ≤ g / (ofNatR 4 * C2) := le_trans' (minR_le_right _ _) (le_trans' (minR_le_left _ _) (minR_le_right _ _))
    have heta_7 : eta ≤ g / ofNatR 2 := le_trans' (minR_le_right _ _) (le_trans' (minR_le_right _ _) (minR_le_left _ _))
    have heta_8 : eta ≤ 1 := le_trans' (minR_le_right _ _) (le_trans' (minR_le_right _ _) (minR_le_right _ _))
    have hg2_le_g : g2 ≤ g := by
      have h1 : g1 ≤ g := (div_le_iff' h2pos).mpr (by
        show g ≤ g * (0 + 1 + 1); rw [zero_add', left_distrib', mul_one']
        have := add_le_add_left' (le_of_lt' hg) g; rw [add_zero'] at this; exact this)
      have h2 : g2 ≤ g1 := (div_le_iff' h2pos).mpr (by
        show g1 ≤ g1 * (0 + 1 + 1); rw [zero_add', left_distrib', mul_one']
        have := add_le_add_left' (le_of_lt' hg1) g1; rw [add_zero'] at this; exact this)
      exact le_trans' h2 h1
    have hbig2 : g2 ≤ absR (u n0 - 1) ∨ g2 ≤ absR (u (n0 + 1) - 1) :=
      hbig.imp (le_trans' hg2_le_g) (le_trans' hg2_le_g)
    -- Helper: if |u(m+2) - 1| <= eta and (|u(m+1) - 1| >= g2 or |u m - 1| >= g2) and nextIdx2 u m = m + 2:
    -- then at m + 2, |u(m+2) - 1| <= eta and |u(m+3) - 1| >= g3, so 1 step from m+2 drops by >= δ!
    have hSkipSmall : ∀ m0,
        absR (u (m0 + 2) - 1) ≤ eta →
        (g1 ≤ absR (u m0 - 1) ∨ g1 ≤ absR (u (m0 + 1) - 1)) →
        δ ≤ Vlyness r s (u (m0 + 3)) (u (m0 + 2)) -
            Vlyness r s (u (nextIdx2 u (m0 + 2) + 1)) (u (nextIdx2 u (m0 + 2))) := by
      intro m0 hsm hbg
      have hg2_le_g1 : g2 ≤ g1 := (div_le_iff' h2pos).mpr (by
        show g1 ≤ g1 * (0 + 1 + 1); rw [zero_add', left_distrib', mul_one']
        have := add_le_add_left' (le_of_lt' hg1) g1; rw [add_zero'] at this; exact this)
      have hprev : g2 ≤ absR (u (m0 + 1) - 1) :=
        hNear_prev m0 g1 hg1 (le_trans' hsm (le_trans' heta_1 (div_le_div_of_nonneg_right'
          (mul_le_mul_of_nonneg_left' hg2_le_g1 (le_of_lt' hc)) (mul_pos' h2pos hDmax_pos)))) (Or.symm hbg)
      -- Now from |u(m0+2) - 1| <= eta and |u(m0+1) - 1| >= g2, get |u(m0+3) - 1| >= g3!
      have hDpos' : 0 < d + u (m0 + 2) + c * u (m0 + 1) :=
        add_pos' (add_pos_of_nonneg_of_pos' hd (hpos (m0 + 2))) (mul_pos' hc (hpos (m0 + 1)))
      have hBx' : B * absR (u (m0 + 2) - 1) ≤ c * g2 / ofNatR 2 := by
        have h1 := mul_le_mul_of_nonneg_left' (le_trans' hsm heta_4) (le_of_lt' hB)
        have h2 : B * (c * g2 / (ofNatR 2 * B)) = c * g2 / ofNatR 2 := by
          have hmul : (B * (c * g2 / (ofNatR 2 * B))) * ofNatR 2 = c * g2 := by
            rw [mul_comm' B, mul_assoc', mul_comm' B (ofNatR 2), div_mul_cancel' (ne_of_gt' (mul_pos' h2pos hB))]
          have h3 := congrArg (· * F.inv (ofNatR 2)) hmul
          change ((B * (c * g2 / (ofNatR 2 * B))) * ofNatR 2) * F.inv (ofNatR 2) = c * g2 / ofNatR 2 at h3
          rw [mul_assoc', mul_inv_cancel' (ne_of_gt' h2pos), mul_one'] at h3; exact h3
        rw [h2] at h1; exact h1
      have hnum' : c * g2 / ofNatR 2 ≤ absR (B * (u (m0 + 2) - 1) - c * (u (m0 + 1) - 1)) := by
        have htri : c * absR (u (m0 + 1) - 1) ≤
            absR (B * (u (m0 + 2) - 1) - c * (u (m0 + 1) - 1)) + B * absR (u (m0 + 2) - 1) := by
          have hre : c * (u (m0 + 1) - 1) = -(B * (u (m0 + 2) - 1) - c * (u (m0 + 1) - 1)) + B * (u (m0 + 2) - 1) := by
            rw [sub_def' (B * (u (m0 + 2) - 1)), neg_add', neg_neg',
                add_comm' (-(B * (u (m0 + 2) - 1))) (c * (u (m0 + 1) - 1)),
                add_assoc', add_left_neg', add_zero']
          have h1 := absR_add_le (-(B * (u (m0 + 2) - 1) - c * (u (m0 + 1) - 1))) (B * (u (m0 + 2) - 1))
          rw [← hre, absR_neg, absR_mul, absR_of_nonneg (le_of_lt' hc), absR_mul, absR_of_nonneg (le_of_lt' hB)] at h1
          exact h1
        have hcg := le_trans' (mul_le_mul_of_nonneg_left' hprev (le_of_lt' hc)) (le_trans' htri (add_le_add_left' hBx' _))
        have h1 := add_le_add_right' hcg (-(c * g2 / ofNatR 2))
        rw [add_assoc', add_right_neg', add_zero', sub_half_eq] at h1; exact h1
      have hz2_ge : g3 ≤ absR (u (m0 + 3) - 1) := by
        have h1 : c * g2 / ofNatR 2 ≤ Dmax * absR (u (m0 + 3) - 1) := by
          rw [← hlin (m0 + 1), absR_mul, absR_of_nonneg (le_of_lt' hDpos')] at hnum'
          exact le_trans' hnum' (mul_le_mul_of_nonneg_right' (hDn_le (m0 + 1)) (absR_nonneg _))
        have h2 := mul_le_mul_of_nonneg_left' h1 (le_of_lt' (inv_pos' hDmax_pos))
        rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hDmax_pos), one_mul'] at h2
        have hL : F.inv Dmax * (c * g2 / ofNatR 2) = g3 := by
          have hmul : (F.inv Dmax * (c * g2 / ofNatR 2)) * (ofNatR 2 * Dmax) = c * g2 := by
            rw [mul_comm' (ofNatR 2) Dmax, mul_assoc' (F.inv Dmax) (c * g2 / ofNatR 2),
                mul_comm' (c * g2 / ofNatR 2) (Dmax * ofNatR 2),
                ← mul_assoc' (F.inv Dmax) (Dmax * ofNatR 2),
                ← mul_assoc' (F.inv Dmax) Dmax (ofNatR 2),
                inv_mul_cancel' (ne_of_gt' hDmax_pos), one_mul',
                mul_comm' (ofNatR 2), div_mul_cancel' (ne_of_gt' h2pos)]
          have h3 := congrArg (· * F.inv (ofNatR 2 * Dmax)) hmul
          change ((F.inv Dmax * (c * g2 / ofNatR 2)) * (ofNatR 2 * Dmax)) * F.inv (ofNatR 2 * Dmax) = g3 at h3
          rw [mul_assoc', mul_inv_cancel' (ne_of_gt' (mul_pos' h2pos hDmax_pos)), mul_one'] at h3; exact h3
        rw [hL] at h2; exact h2
      have hdrop := hDrop_y_near (m0 + 2) g3 hg3 (le_minR_iff.mpr ⟨le_trans' hsm heta_2, le_trans' hsm heta_3⟩) hz2_ge
      exact le_trans' (le_trans' (minR_le_left _ _) (minR_le_left _ _)) hdrop
    -- Now split on step 0: nextIdx2 u n0 = n0 + 2 vs n0 + 1
    by_cases hc0 : 0 < (u (n0 + 2) - 1) * (u n0 - u (n0 + 2))
    · have hn1_eq : n1 = n0 + 2 := by show nextIdx2 u n0 = n0 + 2; unfold nextIdx2; simp [hc0]
      cases F.le_total eta (absR (u (n0 + 2) - 1)) with
      | inl hge =>
        have h1 := hDrop_skip n0 hc0
        have hmin_eq : minR 1 eta = eta := minR_eq_right heta_8
        have hmin_le : minR 1 eta ≤ minR 1 (absR (u (n0 + 2) - 1)) :=
          le_minR_iff.mpr ⟨minR_le_left _ _, le_trans' (minR_le_right _ _) hge⟩
        have hdrop : dropFn eta ≤ Vlyness r s (u (n0 + 1)) (u n0) - Vlyness r s (u (n1 + 1)) (u n1) := by
          rw [hn1_eq]
          exact le_trans' (minR_le_left _ _) (le_trans' (mul_le_mul_of_nonneg_left'
            (powR_mono (le_of_lt' (lt_minR_iff.mpr ⟨zero_lt_one', heta_pos⟩)) hmin_le 6) (le_of_lt' hc_skip_pos)) h1)
        exact le_trans' (minR_le_right _ _) (le_trans' hdrop hD0_le)
      | inr hsm =>
        have hg1_le_g : g1 ≤ g := (div_le_iff' h2pos).mpr (by
          show g ≤ g * (0 + 1 + 1); rw [zero_add', left_distrib', mul_one']
          have := add_le_add_left' (le_of_lt' hg) g; rw [add_zero'] at this; exact this)
        have hbig1 : g1 ≤ absR (u n0 - 1) ∨ g1 ≤ absR (u (n0 + 1) - 1) :=
          hbig.imp (le_trans' hg1_le_g) (le_trans' hg1_le_g)
        have hdrop := hSkipSmall n0 hsm hbig1
        have hn2_eq : n2 = nextIdx2 u (n0 + 2) := by show nextIdx2 u n1 = nextIdx2 u (n0 + 2); rw [hn1_eq]
        have hn1_p1 : n0 + 3 = n1 + 1 := by omega
        rw [← hn2_eq, hn1_p1, ← hn1_eq] at hdrop
        exact le_trans' hdrop hD1_le
    · have hn1_eq : n1 = n0 + 1 := by show nextIdx2 u n0 = n0 + 1; unfold nextIdx2; simp [hc0]
      cases F.le_total eta (absR (u (n0 + 2) - 1)) with
      | inr hsm =>
        -- |u(n0+2) - 1| <= eta: at n1 = n0 + 1, |u(n1+1) - 1| <= eta and |u n1 - 1| >= g1 >= g2!
        have hg1_le_g : g1 ≤ g := (div_le_iff' h2pos).mpr (by
          show g ≤ g * (0 + 1 + 1); rw [zero_add', left_distrib', mul_one']
          have := add_le_add_left' (le_of_lt' hg) g; rw [add_zero'] at this; exact this)
        have hg2_le_g1 : g2 ≤ g1 := (div_le_iff' h2pos).mpr (by
          show g1 ≤ g1 * (0 + 1 + 1); rw [zero_add', left_distrib', mul_one']
          have := add_le_add_left' (le_of_lt' hg1) g1; rw [add_zero'] at this; exact this)
        have hprev : g2 ≤ absR (u (n0 + 1) - 1) :=
          le_trans' hg2_le_g1 (hNear_prev n0 g hg (le_trans' hsm (le_trans' heta_1 (div_le_div_of_nonneg_right'
            (mul_le_mul_of_nonneg_left' hg2_le_g (le_of_lt' hc)) (mul_pos' h2pos hDmax_pos)))) (Or.symm hbig))
        have hdrop := hDrop_x_near n1 g2 hg2 (by rw [hn1_eq]; exact le_minR_iff.mpr ⟨le_trans' hsm heta_4, le_trans' hsm heta_5⟩)
          (by rw [hn1_eq]; exact hprev)
        exact le_trans' (le_trans' (minR_le_left _ _) (minR_le_right _ _)) (le_trans' hdrop hD1_le)
      | inl hge1 =>
        cases F.le_total eta (absR (u n0 - u (n0 + 2))) with
        | inl hge2 =>
          have hdrop := hDrop_both n0 eta heta_pos hge1 hge2
          exact le_trans' (minR_le_right _ _) (le_trans' hdrop hD0_le)
        | inr hsm_y =>
          -- |u n0 - u(n0+2)| <= eta! Look at step 1 from n1 = n0 + 1!
          -- Note: max(|u(n1+1) - 1|, |u n1 - 1|) >= g1 (since |u n0 - u(n0+2)| <= eta <= g/2)
          have hbig_n1 : g1 ≤ absR (u n1 - 1) ∨ g1 ≤ absR (u (n1 + 1) - 1) := by
            rw [hn1_eq]
            cases hbig with
            | inr hx_bg =>
              have hg1_le_g : g1 ≤ g := (div_le_iff' h2pos).mpr (by
                show g ≤ g * (0 + 1 + 1); rw [zero_add', left_distrib', mul_one']
                have := add_le_add_left' (le_of_lt' hg) g; rw [add_zero'] at this; exact this)
              exact Or.inl (le_trans' hg1_le_g hx_bg)
            | inl hy_bg =>
              apply Or.inr
              have htri : absR (u n0 - 1) ≤ absR (u n0 - u (n0 + 2)) + absR (u (n0 + 2) - 1) := by
                have hre : u n0 - 1 = (u n0 - u (n0 + 2)) + (u (n0 + 2) - 1) := by
                  rw [sub_def', sub_def', sub_def', add_assoc' (u n0), ← add_assoc' (-(u (n0 + 2))),
                      add_left_neg', zero_add']
                rw [hre]; exact absR_add_le _ _
              have h1 : g ≤ g1 + absR (u (n0 + 2) - 1) :=
                le_trans' hy_bg (le_trans' htri (add_le_add_right' (le_trans' hsm_y heta_7) _))
              have h2 := add_le_add_right' h1 (-g1)
              rw [add_comm' g1, add_assoc', add_right_neg', add_zero', sub_half_eq] at h2; exact h2
          -- Split on step 1: nextIdx2 u n1 = n1 + 2 vs n1 + 1
          by_cases hc1 : 0 < (u (n1 + 2) - 1) * (u n1 - u (n1 + 2))
          · have hn2_eq : n2 = n1 + 2 := by show nextIdx2 u n1 = n1 + 2; unfold nextIdx2; simp [hc1]
            cases F.le_total eta (absR (u (n1 + 2) - 1)) with
            | inl hge =>
              have h1 := hDrop_skip n1 hc1
              have hmin_le : minR 1 eta ≤ minR 1 (absR (u (n1 + 2) - 1)) :=
                le_minR_iff.mpr ⟨minR_le_left _ _, le_trans' (minR_le_right _ _) hge⟩
              have hdrop : dropFn eta ≤ Vlyness r s (u (n1 + 1)) (u n1) - Vlyness r s (u (n2 + 1)) (u n2) := by
                rw [hn2_eq]
                exact le_trans' (minR_le_left _ _) (le_trans' (mul_le_mul_of_nonneg_left'
                  (powR_mono (le_of_lt' (lt_minR_iff.mpr ⟨zero_lt_one', heta_pos⟩)) hmin_le 6) (le_of_lt' hc_skip_pos)) h1)
              exact le_trans' (minR_le_right _ _) (le_trans' hdrop hD1_le)
            | inr hsm =>
              have hdrop := hSkipSmall n1 hsm hbig_n1
              have hn3_eq : n3 = nextIdx2 u (n1 + 2) := by show nextIdx2 u n2 = nextIdx2 u (n1 + 2); rw [hn2_eq]
              have hn2_p1 : n1 + 3 = n2 + 1 := by omega
              rw [← hn3_eq, hn2_p1, ← hn2_eq] at hdrop
              exact le_trans' hdrop hD2_le
          · have hn2_eq : n2 = n1 + 1 := by show nextIdx2 u n1 = n1 + 1; unfold nextIdx2; simp [hc1]
            cases F.le_total eta (absR (u (n1 + 2) - 1)) with
            | inr hsm =>
              have hprev : g2 ≤ absR (u (n1 + 1) - 1) :=
                hNear_prev n1 g1 hg1 (le_trans' hsm (le_trans' heta_1 (div_le_div_of_nonneg_right'
                  (mul_le_mul_of_nonneg_left' (by
                    exact (div_le_iff' h2pos).mpr (by
                      show g1 ≤ g1 * (0 + 1 + 1); rw [zero_add', left_distrib', mul_one']
                      have := add_le_add_left' (le_of_lt' hg1) g1; rw [add_zero'] at this; exact this)) (le_of_lt' hc))
                  (mul_pos' h2pos hDmax_pos)))) (Or.symm hbig_n1)
              have hdrop := hDrop_x_near n2 g2 hg2
                (by rw [hn2_eq]; exact le_minR_iff.mpr ⟨le_trans' hsm heta_4, le_trans' hsm heta_5⟩)
                (by rw [hn2_eq]; exact hprev)
              exact le_trans' (le_trans' (minR_le_left _ _) (minR_le_right _ _)) (le_trans' hdrop hD2_le)
            | inl hge1' =>
              cases F.le_total eta (absR (u n1 - u (n1 + 2))) with
              | inl hge2' =>
                have hdrop := hDrop_both n1 eta heta_pos hge1' hge2'
                exact le_trans' (minR_le_right _ _) (le_trans' hdrop hD1_le)
              | inr hsm_x =>
                -- BOTH |u n0 - u(n0+2)| <= eta AND |u(n0+1) - u(n0+3)| <= eta! Contradicts approx period-2!
                have hrec1 : u (n0 + 2) = uStep (d + A) (1 + B) (A + B) d (u (n0 + 1)) (u n0) := by
                  rw [← ha_eq, ← hb_eq, ← hc_eq]; exact hrec n0
                have hrec2 : u (n0 + 3) = uStep (d + A) (1 + B) (A + B) d (u (n0 + 2)) (u (n0 + 1)) := by
                  rw [← ha_eq, ← hb_eq, ← hc_eq]; exact hrec (n0 + 1)
                have hp2 := case2_approx_period2 hA hB hd hm_pos
                  (h_all_bounds (n0 + 1)).1 (h_all_bounds (n0 + 1)).2
                  (h_all_bounds n0).1 (h_all_bounds n0).2 (hrec1 ▸ (h_all_bounds (n0 + 2)).2)
                dsimp only at hp2
                have h2_eq : uStep (d + A) (1 + B) (A + B) d (uStep (d + A) (1 + B) (A + B) d (u (n0 + 1)) (u n0)) (u (n0 + 1)) = u (n0 + 3) := by
                  rw [← hrec1, ← hrec2]
                rw [h2_eq, ← hrec1, ← hb_eq, ← hc_eq] at hp2
                have hsum_le : absR (u (n0 + 2) - u n0) + absR (u (n0 + 3) - u (n0 + 1)) ≤ g / (ofNatR 2 * C2) := by
                  have hflip1 : absR (u (n0 + 2) - u n0) = absR (u n0 - u (n0 + 2)) := by
                    rw [← absR_neg (u (n0 + 2) - u n0), sub_def', neg_add', neg_neg', add_comm', ← sub_def']
                  have hflip2 : absR (u (n0 + 3) - u (n0 + 1)) = absR (u n1 - u (n1 + 2)) := by
                    rw [hn1_eq, ← absR_neg (u (n0 + 3) - u (n0 + 1)), sub_def', neg_add', neg_neg', add_comm', ← sub_def']
                  rw [hflip1, hflip2]
                  have h1 := add_le_add' (le_trans' hsm_y heta_6) (le_trans' hsm_x heta_6)
                  rw [quarter_add_quarter hC2_pos] at h1; exact h1
                have hC2_mul : C2 * (g / (ofNatR 2 * C2)) = g / ofNatR 2 := by
                  have hmul : (C2 * (g / (ofNatR 2 * C2))) * ofNatR 2 = g := by
                    rw [mul_comm' C2, mul_assoc', mul_comm' C2 (ofNatR 2), div_mul_cancel' (ne_of_gt' (mul_pos' h2pos hC2_pos))]
                  have h3 := congrArg (· * F.inv (ofNatR 2)) hmul
                  change ((C2 * (g / (ofNatR 2 * C2))) * ofNatR 2) * F.inv (ofNatR 2) = g / ofNatR 2 at h3
                  rw [mul_assoc', mul_inv_cancel' (ne_of_gt' h2pos), mul_one'] at h3; exact h3
                have hlt_g : g / ofNatR 2 < g := (div_lt_iff' h2pos).mpr (by
                  show g < g * (0 + 1 + 1); rw [zero_add', left_distrib', mul_one']
                  have := add_lt_add_left' hg g; rw [add_zero'] at this; exact this)
                cases hbig with
                | inl hy_bg =>
                  have hle : absR (u n0 - 1) ≤ g / ofNatR 2 := by
                    have hmul := mul_le_mul_of_nonneg_left' hsum_le (le_of_lt' hC2_pos)
                    rw [hC2_mul] at hmul
                    exact le_trans' hp2.2 hmul
                  exact absurd (le_trans' hy_bg hle) (not_le_of_lt' hlt_g)
                | inr hx_bg =>
                  have hle : absR (u (n0 + 1) - 1) ≤ g / ofNatR 2 := by
                    have hmul := mul_le_mul_of_nonneg_left' hsum_le (le_of_lt' hC2_pos)
                    rw [hC2_mul] at hmul
                    exact le_trans' hp2.1 hmul
                  exact absurd (le_trans' hx_bg hle) (not_le_of_lt' hlt_g)
  -- Finally, given ε > 0, apply telescoping_eventually_good!
  intro ε hε
  have h2pos : (0 : R) < ofNatR 2 := by show (0 : R) < 0 + 1 + 1; rw [zero_add']; exact add_pos' zero_lt_one' zero_lt_one'
  have h3pos : (0 : R) < ofNatR 3 := by
    show (0 : R) < 0 + 1 + 1 + 1; rw [zero_add']; exact add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one'
  have h4pos : (0 : R) < ofNatR 4 := by
    show (0 : R) < 0 + 1 + 1 + 1 + 1; rw [zero_add']
    exact add_pos' (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one') zero_lt_one'
  let η_V := (ofNatR 3 / (ofNatR 4 * M)) * (ε * ε)
  have hηV_pos : 0 < η_V := mul_pos' (div_pos' h3pos (mul_pos' h4pos hM_pos)) (mul_pos' hε hε)
  let C_lip := ofNatR 2 / m + ofNatR 4 / (m * m) + ofNatR 2 + (M + 1) / (m * m)
  have hClip_pos : 0 < C_lip :=
    add_pos' (add_pos' (add_pos' (div_pos' h2pos hm_pos) (div_pos' h4pos (mul_pos' hm_pos hm_pos))) h2pos)
      (div_pos' (add_pos' hM_pos zero_lt_one') (mul_pos' hm_pos hm_pos))
  let g := minR 1 (η_V / (ofNatR 2 * C_lip))
  have hg_pos : 0 < g := lt_minR_iff.mpr ⟨zero_lt_one', div_pos' hηV_pos (mul_pos' h2pos hClip_pos)⟩
  rcases h3step g hg_pos with ⟨δ, hδ_pos, hδ_drop⟩
  let f : Nat → R := fun k => Vlyness r s (u (idx2 u (3 * k) + 1)) (u (idx2 u (3 * k)))
  have hf_lb : ∀ k, V0 ≤ f k := fun k => hV_ge_V0 _ _ (hpos _) (hpos _)
  have hf_step : ∀ k, ¬ (f k < V0 + η_V) → f (k + 1) ≤ f k - δ := by
    intro k hnot
    have hge_V : V0 + η_V ≤ f k := by
      cases lt_or_ge' (f k) (V0 + η_V) with
      | inl h => exact absurd h hnot
      | inr h => exact h
    have hbig : g ≤ absR (u (idx2 u (3 * k)) - 1) ∨ g ≤ absR (u (idx2 u (3 * k) + 1) - 1) := by
      cases lt_or_ge' (absR (u (idx2 u (3 * k)) - 1)) g with
      | inr h => exact Or.inl h
      | inl h1 =>
        cases lt_or_ge' (absR (u (idx2 u (3 * k) + 1) - 1)) g with
        | inr h => exact Or.inr h
        | inl h2 =>
          have hlip := Vlyness_sub_V11_le hr0 hr1 hrs hm_pos
            (h_all_bounds _).1 (h_all_bounds _).2 (h_all_bounds _).1 (h_all_bounds _).2
            (le_of_lt' hg_pos) (minR_le_left _ _) (le_of_lt' h2) (le_of_lt' h1)
          have hCg : C_lip * g ≤ η_V / ofNatR 2 := by
            have ha' := mul_le_mul_of_nonneg_left' (minR_le_right 1 (η_V / (ofNatR 2 * C_lip))) (le_of_lt' hClip_pos)
            have hb' : C_lip * (η_V / (ofNatR 2 * C_lip)) = η_V / ofNatR 2 := by
              have hmul : (C_lip * (η_V / (ofNatR 2 * C_lip))) * ofNatR 2 = η_V := by
                rw [mul_comm' C_lip, mul_assoc', mul_comm' C_lip (ofNatR 2),
                    div_mul_cancel' (ne_of_gt' (mul_pos' h2pos hClip_pos))]
              have h3 := congrArg (· * F.inv (ofNatR 2)) hmul
              change ((C_lip * (η_V / (ofNatR 2 * C_lip))) * ofNatR 2) * F.inv (ofNatR 2) = η_V / ofNatR 2 at h3
              rw [mul_assoc', mul_inv_cancel' (ne_of_gt' h2pos), mul_one'] at h3; exact h3
            rw [hb'] at ha'; exact ha'
          have hlt : η_V / ofNatR 2 < η_V := (div_lt_iff' h2pos).mpr (by
            show η_V < η_V * (0 + 1 + 1); rw [zero_add', left_distrib', mul_one']
            have := add_lt_add_left' hηV_pos η_V; rw [add_zero'] at this; exact this)
          have hdiff_ge : η_V ≤ f k - V0 := by
            have h := add_le_add_right' hge_V (-V0)
            rw [add_comm' V0 η_V, add_assoc', add_right_neg', add_zero'] at h; exact h
          exact absurd (le_trans' hdiff_ge (le_trans' hlip hCg)) (not_le_of_lt' hlt)
    have hdrop := hδ_drop (3 * k) hbig
    have h3eq : 3 * (k + 1) = 3 * k + 3 := by omega
    show Vlyness r s (u (idx2 u (3 * (k + 1)) + 1)) (u (idx2 u (3 * (k + 1)))) ≤ f k - δ
    rw [h3eq]
    have h1 := add_le_add_right' hdrop (Vlyness r s (u (idx2 u (3 * k + 3) + 1)) (u (idx2 u (3 * k + 3))) - δ)
    have hL : δ + (Vlyness r s (u (idx2 u (3 * k + 3) + 1)) (u (idx2 u (3 * k + 3))) - δ) =
        Vlyness r s (u (idx2 u (3 * k + 3) + 1)) (u (idx2 u (3 * k + 3))) := by
      rw [sub_def', add_comm' _ (-δ), ← add_assoc', add_right_neg', zero_add']
    have hR : (f k - Vlyness r s (u (idx2 u (3 * k + 3) + 1)) (u (idx2 u (3 * k + 3)))) +
        (Vlyness r s (u (idx2 u (3 * k + 3) + 1)) (u (idx2 u (3 * k + 3))) - δ) = f k - δ := by
      rw [sub_def', sub_def', add_assoc' (f k), ← add_assoc' (-(Vlyness r s (u (idx2 u (3 * k + 3) + 1)) (u (idx2 u (3 * k + 3))))),
          add_left_neg', zero_add', ← sub_def']
    rw [hL, hR] at h1; exact h1
  rcases telescoping_eventually_good (E := f) (E0 := V0) (δ := δ) (step := Nat.succ)
      (Good := fun k => f k < V0 + η_V) hδ_pos hf_lb hf_step 0 with ⟨K0, hK0⟩
  have hiter : ∀ k, iterNat Nat.succ k 0 = k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih => simp only [iterNat, ih]
  rw [hiter K0] at hK0
  refine ⟨idx2 u (3 * K0), ?_⟩
  intro n hn
  rcases idx2_covers u (3 * K0) n hn with ⟨k, hKk, hcov⟩
  have hVk : Vlyness r s (u (idx2 u k + 1)) (u (idx2 u k)) < V0 + η_V :=
    lt_of_le_of_lt' (hV_mono (3 * K0) k hKk) hK0
  -- From V(x, y) - V0 < η_V = (3/(4*M)) * ε^2, deduce |x - 1| < ε and |y - 1| < ε
  have hbound_pair : ∀ x y : R, m ≤ x → x ≤ M → m ≤ y → y ≤ M →
      Vlyness r s x y < V0 + η_V → absR (x - 1) < ε ∧ absR (y - 1) < ε := by
    intro x y hmx hxM hmy hyM hVlt
    have hx : 0 < x := lt_of_lt_of_le' hm_pos hmx
    have hy : 0 < y := lt_of_lt_of_le' hm_pos hmy
    have hdiff_lt : Vlyness r s x y - V0 < η_V := by
      have h := add_lt_add_right' hVlt (-V0)
      rw [add_comm' V0 η_V, add_assoc', add_right_neg', add_zero'] at h; exact h
    have hge := Vlyness_diff_ge hr0 hr1 hrs_div hx hy
    have h34 : ofNatR 3 / ofNatR 4 ≤ 1 - r + r * r := by
      have h3eq : ofNatR (R := R) 3 = 1 + 1 + 1 := by show (0 : R) + 1 + 1 + 1 = 1 + 1 + 1; rw [zero_add']
      have h4eq : ofNatR (R := R) 4 = 1 + 1 + 1 + 1 := by show (0 : R) + 1 + 1 + 1 + 1 = 1 + 1 + 1 + 1; rw [zero_add']
      rw [h3eq, h4eq]; exact one_sub_r_add_sq_ge (r := r)
    have hsum_nonneg : 0 ≤ (x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y :=
      add_nonneg' (div_nonneg' (sq_nonneg' _) hx) (div_nonneg' (sq_nonneg' _) hy)
    have hge1 : ofNatR 3 / ofNatR 4 * ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y) < η_V :=
      lt_of_le_of_lt' (le_trans' (mul_le_mul_of_nonneg_right' h34 hsum_nonneg) hge) hdiff_lt
    have hge_x : (ofNatR 3 / (ofNatR 4 * M)) * ((x - 1) * (x - 1)) < η_V := by
      have hx1 : (x - 1) * (x - 1) / M ≤ (x - 1) * (x - 1) / x :=
        div_le_div_of_nonneg_left' (sq_nonneg' _) hx hxM
      have hx2 : (x - 1) * (x - 1) / x ≤ (x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y := by
        have := add_le_add_left' (div_nonneg' (sq_nonneg' (y - 1)) hy) ((x - 1) * (x - 1) / x)
        rw [add_zero'] at this; exact this
      have hx3 := mul_le_mul_of_nonneg_left' (le_trans' hx1 hx2) (le_of_lt' (div_pos' h3pos h4pos))
      have hL : ofNatR 3 / ofNatR 4 * ((x - 1) * (x - 1) / M) = (ofNatR 3 / (ofNatR 4 * M)) * ((x - 1) * (x - 1)) := by
        rw [div_mul_div' _ _ _ _ (ne_of_gt' h4pos) (ne_of_gt' hM_pos)]
        change (ofNatR 3 * ((x - 1) * (x - 1))) * F.inv (ofNatR 4 * M) =
          (ofNatR 3 * F.inv (ofNatR 4 * M)) * ((x - 1) * (x - 1))
        rw [mul_assoc', mul_comm' ((x - 1) * (x - 1)), ← mul_assoc']
      rw [hL] at hx3; exact lt_of_le_of_lt' hx3 hge1
    have hge_y : (ofNatR 3 / (ofNatR 4 * M)) * ((y - 1) * (y - 1)) < η_V := by
      have hy1 : (y - 1) * (y - 1) / M ≤ (y - 1) * (y - 1) / y :=
        div_le_div_of_nonneg_left' (sq_nonneg' (y - 1)) hy hyM
      have hy2 : (y - 1) * (y - 1) / y ≤ (x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y := by
        have := add_le_add_right' (div_nonneg' (sq_nonneg' (x - 1)) hx) ((y - 1) * (y - 1) / y)
        rw [zero_add'] at this; exact this
      have hy3 := mul_le_mul_of_nonneg_left' (le_trans' hy1 hy2) (le_of_lt' (div_pos' h3pos h4pos))
      have hL : ofNatR 3 / ofNatR 4 * ((y - 1) * (y - 1) / M) = (ofNatR 3 / (ofNatR 4 * M)) * ((y - 1) * (y - 1)) := by
        rw [div_mul_div' _ _ _ _ (ne_of_gt' h4pos) (ne_of_gt' hM_pos)]
        change (ofNatR 3 * ((y - 1) * (y - 1))) * F.inv (ofNatR 4 * M) =
          (ofNatR 3 * F.inv (ofNatR 4 * M)) * ((y - 1) * (y - 1))
        rw [mul_assoc', mul_comm' ((y - 1) * (y - 1)), ← mul_assoc']
      rw [hL] at hy3; exact lt_of_le_of_lt' hy3 hge1
    have hcoeff_pos : 0 < ofNatR 3 / (ofNatR 4 * M) := div_pos' h3pos (mul_pos' h4pos hM_pos)
    have hsq_lt : ∀ z : R, (ofNatR 3 / (ofNatR 4 * M)) * (z * z) < η_V → absR z < ε := by
      intro z hz
      have h1 := mul_lt_mul_of_pos_left' hz (inv_pos' hcoeff_pos)
      rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hcoeff_pos), one_mul',
          ← mul_assoc', inv_mul_cancel' (ne_of_gt' hcoeff_pos), one_mul'] at h1
      cases lt_or_ge' (absR z) ε with
      | inl h => exact h
      | inr hle =>
        have hsq : ε * ε ≤ z * z := by
          have h2 : ε * ε ≤ absR z * absR z :=
            le_trans' (mul_le_mul_of_nonneg_right' hle (le_of_lt' hε)) (mul_le_mul_of_nonneg_left' hle (absR_nonneg z))
          rw [← absR_mul, absR_of_nonneg (sq_nonneg' z)] at h2; exact h2
        exact absurd hsq (not_le_of_lt' h1)
    exact ⟨hsq_lt (x - 1) hge_x, hsq_lt (y - 1) hge_y⟩
  have hpair := hbound_pair (u (idx2 u k + 1)) (u (idx2 u k))
    (h_all_bounds _).1 (h_all_bounds _).2 (h_all_bounds _).1 (h_all_bounds _).2 hVk
  cases hcov with
  | inl h => rw [h]; exact hpair.2
  | inr h => rw [h]; exact hpair.1

end Case2

/-! ## Section 5: Case 3 (`b > d + 1` and `a ≤ d`) via Plain Lyness Functional -/

section Case3

attribute [local instance] Classical.propDecidable

variable {R : Type} [F : RealField R]

def Llyness (x y : R) : R :=
  (x + 1) * (y + 1) * (x + y) / (x * y)

theorem Llyness_diff_eq {x y : R} (hx : 0 < x) (hy : 0 < y) :
    Llyness x y - ofNatR 8 =
      (x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y + (x - y) * (x - y) / (x * y) := by
  have hxy : 0 < x * y := mul_pos' hx hy
  have h8 : ofNatR (R := R) 8 = (1 + 1) * ((1 + 1) * (1 + 1)) := by
    have h2 : ofNatR (R := R) 2 = 1 + 1 := by show (0 : R) + 1 + 1 = 1 + 1; rw [zero_add']
    have h4 : ofNatR (R := R) 4 = ofNatR 2 * ofNatR 2 := ofNatR_mul 2 2
    have h8' : ofNatR (R := R) 8 = ofNatR 2 * ofNatR 4 := ofNatR_mul 2 4
    rw [h8', h4, h2]
  have hpoly : (x + 1) * (y + 1) * (x + y) - (1 + 1) * ((1 + 1) * (1 + 1)) * (x * y) =
      y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1)) + (x - y) * (x - y) := by
    let pL := sSub (sMul (sMul (sAdd pV0 pC1) (sAdd pV1 pC1)) (sAdd pV0 pV1))
      (sMul (sMul pC2 (sMul pC2 pC2)) (sMul pV0 pV1))
    let pR := sAdd (sAdd (sMul pV1 (sMul (sSub pV0 pC1) (sSub pV0 pC1)))
      (sMul pV0 (sMul (sSub pV1 pC1) (sSub pV1 pC1)))) (sMul (sSub pV0 pV1) (sSub pV0 pV1))
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := 0) (x3 := 0) (x4 := 0) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC2, eval_pV0, eval_pV1] at hev
    exact hev
  have hL : (x * y) * (Llyness x y - ofNatR 8) =
      (x + 1) * (y + 1) * (x + y) - (1 + 1) * ((1 + 1) * (1 + 1)) * (x * y) := by
    unfold Llyness
    rw [mul_sub', mul_comm' (x * y), div_mul_cancel' (ne_of_gt' hxy), h8, mul_comm' (x * y)]
  have hR : (x * y) * ((x - 1) * (x - 1) / x + (y - 1) * (y - 1) / y + (x - y) * (x - y) / (x * y)) =
      y * ((x - 1) * (x - 1)) + x * ((y - 1) * (y - 1)) + (x - y) * (x - y) := by
    rw [left_distrib', left_distrib']
    have hx' : (x * y) * ((x - 1) * (x - 1) / x) = y * ((x - 1) * (x - 1)) := by
      rw [mul_comm' x y, mul_assoc' y x, mul_comm' x, div_mul_cancel' (ne_of_gt' hx)]
    have hy' : (x * y) * ((y - 1) * (y - 1) / y) = x * ((y - 1) * (y - 1)) := by
      rw [mul_assoc' x y, mul_comm' y, div_mul_cancel' (ne_of_gt' hy)]
    have hxy' : (x * y) * ((x - y) * (x - y) / (x * y)) = (x - y) * (x - y) := by
      rw [mul_comm' (x * y), div_mul_cancel' (ne_of_gt' hxy)]
    rw [hx', hy', hxy']
  have heq := hL.trans (hpoly.trans hR.symm)
  have hfin := congrArg (F.inv (x * y) * ·) heq
  change F.inv (x * y) * ((x * y) * _) = F.inv (x * y) * ((x * y) * _) at hfin
  rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hxy), one_mul',
      ← mul_assoc', inv_mul_cancel' (ne_of_gt' hxy), one_mul'] at hfin
  exact hfin

theorem Llyness_ge_eight {x y : R} (hx : 0 < x) (hy : 0 < y) : ofNatR 8 ≤ Llyness x y := by
  apply le_of_sub_nonneg'
  rw [Llyness_diff_eq hx hy]
  exact add_nonneg' (add_nonneg' (div_nonneg' (sq_nonneg' _) hx) (div_nonneg' (sq_nonneg' _) hy))
    (div_nonneg' (sq_nonneg' _) (mul_pos' hx hy))

theorem Llyness_coercive {x y K : R} (hx : 0 < x) (hy : 0 < y) (hK : Llyness x y ≤ K) :
    1 / K ≤ x ∧ x ≤ K ∧ 1 / K ≤ y ∧ y ≤ K := by
  have hxy : 0 < x * y := mul_pos' hx hy
  have hKpos : 0 < K := lt_of_lt_of_le' (by
    have h1 : (0 : R) < ofNatR 8 := by
      have h2 : (0 : R) < ofNatR 2 := by show (0 : R) < 0 + 1 + 1; rw [zero_add']; exact add_pos' zero_lt_one' zero_lt_one'
      have h4 : ofNatR (R := R) 4 = ofNatR 2 * ofNatR 2 := ofNatR_mul 2 2
      have h8 : ofNatR (R := R) 8 = ofNatR 2 * ofNatR 4 := ofNatR_mul 2 4
      rw [h8, h4]; exact mul_pos' h2 (mul_pos' h2 h2)
    exact lt_of_lt_of_le' h1 (Llyness_ge_eight hx hy)) hK
  have hx_le : x ≤ Llyness x y := by
    unfold Llyness
    rw [le_div_iff' hxy]
    have h1 : x ≤ x + 1 := by have := add_le_add_left' (le_of_lt' zero_lt_one') x; rw [add_zero'] at this; exact this
    have h2 : y ≤ y + 1 := by have := add_le_add_left' (le_of_lt' zero_lt_one') y; rw [add_zero'] at this; exact this
    have h3 : x ≤ x + y := by have := add_le_add_left' (le_of_lt' hy) x; rw [add_zero'] at this; exact this
    have h12 := le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hy))
      (mul_le_mul_of_nonneg_left' h2 (le_of_lt' (add_pos' hx zero_lt_one')))
    have h123 := le_trans' (mul_le_mul_of_nonneg_right' h12 (le_of_lt' hx))
      (mul_le_mul_of_nonneg_left' h3 (le_of_lt' (mul_pos' (add_pos' hx zero_lt_one') (add_pos' hy zero_lt_one'))))
    rw [mul_comm' (x * y) x] at h123; exact h123
  have hy_le : y ≤ Llyness x y := by
    unfold Llyness
    rw [le_div_iff' hxy]
    have h1 : x ≤ x + 1 := by have := add_le_add_left' (le_of_lt' zero_lt_one') x; rw [add_zero'] at this; exact this
    have h2 : y ≤ y + 1 := by have := add_le_add_left' (le_of_lt' zero_lt_one') y; rw [add_zero'] at this; exact this
    have h3 : y ≤ x + y := by have := add_le_add_right' (le_of_lt' hx) y; rw [zero_add'] at this; exact this
    have h12 := le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hy))
      (mul_le_mul_of_nonneg_left' h2 (le_of_lt' (add_pos' hx zero_lt_one')))
    have h123 := le_trans' (mul_le_mul_of_nonneg_right' h12 (le_of_lt' hy))
      (mul_le_mul_of_nonneg_left' h3 (le_of_lt' (mul_pos' (add_pos' hx zero_lt_one') (add_pos' hy zero_lt_one'))))
    rw [mul_comm' (x * y) y] at h123; exact h123
  have h1x_le : 1 / x ≤ Llyness x y := by
    unfold Llyness
    rw [le_div_iff' hxy]
    have hL : 1 / x * (x * y) = y := by
      rw [← mul_assoc', div_mul_cancel' (ne_of_gt' hx), one_mul']
    rw [hL]
    have h1 : 1 ≤ x + 1 := by have := add_le_add_right' (le_of_lt' hx) (1 : R); rw [zero_add'] at this; exact this
    have h2 : 1 ≤ y + 1 := by have := add_le_add_right' (le_of_lt' hy) (1 : R); rw [zero_add'] at this; exact this
    have h3 : y ≤ x + y := by have := add_le_add_right' (le_of_lt' hx) y; rw [zero_add'] at this; exact this
    have h12 := le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' zero_lt_one'))
      (mul_le_mul_of_nonneg_left' h2 (le_of_lt' (add_pos' hx zero_lt_one')))
    rw [mul_one'] at h12
    have h123 := le_trans' (mul_le_mul_of_nonneg_right' h12 (le_of_lt' hy))
      (mul_le_mul_of_nonneg_left' h3 (le_of_lt' (mul_pos' (add_pos' hx zero_lt_one') (add_pos' hy zero_lt_one'))))
    rw [one_mul'] at h123; exact h123
  have h1y_le : 1 / y ≤ Llyness x y := by
    unfold Llyness
    rw [le_div_iff' hxy]
    have hL : 1 / y * (x * y) = x := by
      rw [mul_comm' x y, ← mul_assoc', div_mul_cancel' (ne_of_gt' hy), one_mul']
    rw [hL]
    have h1 : 1 ≤ x + 1 := by have := add_le_add_right' (le_of_lt' hx) (1 : R); rw [zero_add'] at this; exact this
    have h2 : 1 ≤ y + 1 := by have := add_le_add_right' (le_of_lt' hy) (1 : R); rw [zero_add'] at this; exact this
    have h3 : x ≤ x + y := by have := add_le_add_left' (le_of_lt' hy) x; rw [add_zero'] at this; exact this
    have h12 := le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' zero_lt_one'))
      (mul_le_mul_of_nonneg_left' h2 (le_of_lt' (add_pos' hx zero_lt_one')))
    rw [mul_one'] at h12
    have h123 := le_trans' (mul_le_mul_of_nonneg_right' h12 (le_of_lt' hx))
      (mul_le_mul_of_nonneg_left' h3 (le_of_lt' (mul_pos' (add_pos' hx zero_lt_one') (add_pos' hy zero_lt_one'))))
    rw [one_mul'] at h123; exact h123
  have h1Kx : 1 / K ≤ x := by
    have h1 : 1 / x ≤ K := le_trans' h1x_le hK
    have h2 : 1 ≤ K * x := (div_le_iff' hx).mp h1
    rw [mul_comm' K x] at h2
    exact (div_le_iff' hKpos).mpr h2
  have h1Ky : 1 / K ≤ y := by
    have h1 : 1 / y ≤ K := le_trans' h1y_le hK
    have h2 : 1 ≤ K * y := (div_le_iff' hy).mp h1
    rw [mul_comm' K y] at h2
    exact (div_le_iff' hKpos).mpr h2
  exact ⟨h1Kx, le_trans' hx_le hK, h1Ky, le_trans' hy_le hK⟩

/-- Universal 1-step Lyness difference identity for ANY `x, y, z1 > 0`. -/
theorem Llyness_one_step_universal {x y z1 : R} (hx : 0 < x) (hy : 0 < y) (hz1 : 0 < z1) :
    Llyness x y - Llyness z1 x = (1 + x) * (z1 - y) * (x - y * z1) / (x * y * z1) := by
  have hxy : 0 < x * y := mul_pos' hx hy
  have hxz1 : 0 < z1 * x := mul_pos' hz1 hx
  have hxyz1 : 0 < x * y * z1 := mul_pos' hxy hz1
  have hpoly : (x + 1) * (y + 1) * (x + y) * z1 - (z1 + 1) * (x + 1) * (z1 + x) * y =
      (1 + x) * (z1 - y) * (x - y * z1) := by
    let pL := sSub (sMul (sMul (sMul (sAdd pV0 pC1) (sAdd pV1 pC1)) (sAdd pV0 pV1)) pV2)
      (sMul (sMul (sMul (sAdd pV2 pC1) (sAdd pV0 pC1)) (sAdd pV2 pV0)) pV1)
    let pR := sMul (sMul (sAdd pC1 pV0) (sSub pV2 pV1)) (sSub pV0 (sMul pV1 pV2))
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := z1) (x3 := 0) (x4 := 0) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2] at hev
    exact hev
  have hL : (x * y * z1) * (Llyness x y - Llyness z1 x) =
      (x + 1) * (y + 1) * (x + y) * z1 - (z1 + 1) * (x + 1) * (z1 + x) * y := by
    unfold Llyness
    rw [mul_sub']
    have t1 : (x * y * z1) * ((x + 1) * (y + 1) * (x + y) / (x * y)) =
        (x + 1) * (y + 1) * (x + y) * z1 := by
      rw [mul_comm' (x * y) z1, mul_assoc' z1 (x * y), mul_comm' (x * y),
          div_mul_cancel' (ne_of_gt' hxy), mul_comm' z1]
    have t2 : (x * y * z1) * ((z1 + 1) * (x + 1) * (z1 + x) / (z1 * x)) =
        (z1 + 1) * (x + 1) * (z1 + x) * y := by
      have hre : x * y * z1 = y * (z1 * x) := by
        rw [mul_comm' x y, mul_assoc' y x z1, mul_comm' x z1]
      rw [hre, mul_assoc' y (z1 * x), mul_comm' (z1 * x),
          div_mul_cancel' (ne_of_gt' hxz1), mul_comm' y]
    rw [t1, t2]
  have hR : (x * y * z1) * ((1 + x) * (z1 - y) * (x - y * z1) / (x * y * z1)) =
      (1 + x) * (z1 - y) * (x - y * z1) := by
    rw [mul_comm', div_mul_cancel' (ne_of_gt' hxyz1)]
  have heq := hL.trans (hpoly.trans hR.symm)
  have hfin := congrArg (F.inv (x * y * z1) * ·) heq
  change F.inv (x * y * z1) * ((x * y * z1) * _) = F.inv (x * y * z1) * ((x * y * z1) * _) at hfin
  rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hxyz1), one_mul',
      ← mul_assoc', inv_mul_cancel' (ne_of_gt' hxyz1), one_mul'] at hfin
  exact hfin

/-- Exact Case 3 1-step Lyness identity:
    `L(x, y) - L(z1, x) = (1 + x) * (z1 - y) * ((a + x)*(x - y) + e*x*(1 - y)) / (x * y * z1 * (d + x + c * y))`. -/
theorem Llyness_step_eq_case3 {a e c x y : R} (ha : 0 < a) (he : 0 ≤ e) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) :
    let d := a + e
    let b := e + 1 + c
    let z1 := uStep a b c d x y
    Llyness x y - Llyness z1 x =
      (1 + x) * (z1 - y) * ((a + x) * (x - y) + e * x * (1 - y)) / (x * y * z1 * (d + x + c * y)) := by
  intro d b z1
  have hd : 0 ≤ d := add_nonneg' (le_of_lt' ha) he
  have hb : 0 < b := add_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hc
  have hD : 0 < d + x + c * y := add_pos' (add_pos_of_nonneg_of_pos' hd hx) (mul_pos' hc hy)
  have hz1 : 0 < z1 := div_pos' (add_pos' ha (mul_pos' hb hx)) hD
  rw [Llyness_one_step_universal hx hy hz1]
  have hnum : (x - y * z1) * (d + x + c * y) = (a + x) * (x - y) + e * x * (1 - y) := by
    have hmul : z1 * (d + x + c * y) = a + b * x := div_mul_cancel' (ne_of_gt' hD)
    rw [sub_mul', mul_assoc' y z1, hmul]
    show x * (a + e + x + c * y) - y * (a + (e + 1 + c) * x) = (a + x) * (x - y) + e * x * (1 - y)
    let pL := sSub (sMul pV3 (sAdd (sAdd (sAdd pV0 pV1) pV3) (sMul pV2 pV4)))
      (sMul pV4 (sAdd pV0 (sMul (sAdd (sAdd pV1 pC1) pV2) pV3)))
    let pR := sAdd (sMul (sAdd pV0 pV3) (sSub pV3 pV4)) (sMul (sMul pV1 pV3) (sSub pC1 pV4))
    have hchk : sSub pL pR = [] := rfl
    have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := e) (x2 := c) (x3 := x) (x4 := y) hchk
    simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
    exact hev
  have hxyz1D : 0 < x * y * z1 * (d + x + c * y) := mul_pos' (mul_pos' (mul_pos' hx hy) hz1) hD
  have hmul : ((1 + x) * (z1 - y) * (x - y * z1) / (x * y * z1)) * (x * y * z1 * (d + x + c * y)) =
      (1 + x) * (z1 - y) * ((a + x) * (x - y) + e * x * (1 - y)) := by
    rw [← mul_assoc' ((1 + x) * (z1 - y) * (x - y * z1) / (x * y * z1)) (x * y * z1) (d + x + c * y),
        div_mul_cancel' (ne_of_gt' (mul_pos' (mul_pos' hx hy) hz1)),
        mul_assoc' ((1 + x) * (z1 - y)) (x - y * z1) (d + x + c * y), hnum]
  have hfin := congrArg (· * F.inv (x * y * z1 * (d + x + c * y))) hmul
  change (((1 + x) * (z1 - y) * (x - y * z1) / (x * y * z1)) * (x * y * z1 * (d + x + c * y))) *
      F.inv (x * y * z1 * (d + x + c * y)) = _ at hfin
  rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hxyz1D), mul_one'] at hfin
  exact hfin

/-- Case 3 same-side monotonicity: `1 ≤ x, 1 ≤ y` gives `z1 ≤ x` with explicit drop. -/
theorem case3_above_step {a e c x y : R} (ha : 0 < a) (he : 0 ≤ e) (hc : 0 < c)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) :
    let d := a + e
    let b := e + 1 + c
    let z1 := uStep a b c d x y
    ((x - 1) * (a + x)) / (d + x + c * y) ≤ x - z1 ∧ z1 ≤ x := by
  intro d b z1
  have hx : 0 < x := lt_of_lt_of_le' zero_lt_one' hx1
  have hy : 0 < y := lt_of_lt_of_le' zero_lt_one' hy1
  have hd : 0 ≤ d := add_nonneg' (le_of_lt' ha) he
  have hD : 0 < d + x + c * y := add_pos' (add_pos_of_nonneg_of_pos' hd hx) (mul_pos' hc hy)
  have hdiff : x - z1 = ((x - 1) * (a + x) + c * x * (y - 1)) / (d + x + c * y) := by
    have hnum : x * (d + x + c * y) - (a + b * x) = (x - 1) * (a + x) + c * x * (y - 1) := by
      show x * (a + e + x + c * y) - (a + (e + 1 + c) * x) = (x - 1) * (a + x) + c * x * (y - 1)
      let pL := sSub (sMul pV3 (sAdd (sAdd (sAdd pV0 pV1) pV3) (sMul pV2 pV4)))
        (sAdd pV0 (sMul (sAdd (sAdd pV1 pC1) pV2) pV3))
      let pR := sAdd (sMul (sSub pV3 pC1) (sAdd pV0 pV3)) (sMul (sMul pV2 pV3) (sSub pV4 pC1))
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := e) (x2 := c) (x3 := x) (x4 := y) hchk
      simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
      exact hev
    rw [← hnum]
    show x - (a + b * x) * F.inv (d + x + c * y) = (x * (d + x + c * y) - (a + b * x)) * F.inv (d + x + c * y)
    rw [sub_mul', mul_assoc' x (d + x + c * y), mul_inv_cancel' (ne_of_gt' hD), mul_one']
  have hge : (x - 1) * (a + x) / (d + x + c * y) ≤ x - z1 := by
    rw [hdiff]
    apply div_le_div_of_nonneg_right' _ hD
    have hcxy : 0 ≤ c * x * (y - 1) := mul_nonneg' (mul_nonneg' (le_of_lt' hc) (le_of_lt' hx)) (sub_nonneg_of_le' hy1)
    have := add_le_add_left' hcxy ((x - 1) * (a + x)); rw [add_zero'] at this; exact this
  have h0 : 0 ≤ x - z1 :=
    le_trans' (div_nonneg' (mul_nonneg' (sub_nonneg_of_le' hx1) (le_of_lt' (add_pos' ha hx))) hD) hge
  exact ⟨hge, le_of_sub_nonneg' h0⟩

/-- Case 3 same-side monotonicity: `x ≤ 1, y ≤ 1` gives `x ≤ z1` with explicit drop. -/
theorem case3_below_step {a e c x y : R} (ha : 0 < a) (he : 0 ≤ e) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    let d := a + e
    let b := e + 1 + c
    let z1 := uStep a b c d x y
    ((1 - x) * (a + x)) / (d + x + c * y) ≤ z1 - x ∧ x ≤ z1 := by
  intro d b z1
  have hd : 0 ≤ d := add_nonneg' (le_of_lt' ha) he
  have hD : 0 < d + x + c * y := add_pos' (add_pos_of_nonneg_of_pos' hd hx) (mul_pos' hc hy)
  have hdiff : z1 - x = ((1 - x) * (a + x) + c * x * (1 - y)) / (d + x + c * y) := by
    have hnum : (a + b * x) - x * (d + x + c * y) = (1 - x) * (a + x) + c * x * (1 - y) := by
      show (a + (e + 1 + c) * x) - x * (a + e + x + c * y) = (1 - x) * (a + x) + c * x * (1 - y)
      let pL := sSub (sAdd pV0 (sMul (sAdd (sAdd pV1 pC1) pV2) pV3))
        (sMul pV3 (sAdd (sAdd (sAdd pV0 pV1) pV3) (sMul pV2 pV4)))
      let pR := sAdd (sMul (sSub pC1 pV3) (sAdd pV0 pV3)) (sMul (sMul pV2 pV3) (sSub pC1 pV4))
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := e) (x2 := c) (x3 := x) (x4 := y) hchk
      simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
      exact hev
    rw [← hnum]
    show (a + b * x) * F.inv (d + x + c * y) - x = ((a + b * x) - x * (d + x + c * y)) * F.inv (d + x + c * y)
    rw [sub_mul', mul_assoc' x (d + x + c * y), mul_inv_cancel' (ne_of_gt' hD), mul_one']
  have hge : (1 - x) * (a + x) / (d + x + c * y) ≤ z1 - x := by
    rw [hdiff]
    apply div_le_div_of_nonneg_right' _ hD
    have hcxy : 0 ≤ c * x * (1 - y) := mul_nonneg' (mul_nonneg' (le_of_lt' hc) (le_of_lt' hx)) (sub_nonneg_of_le' hy1)
    have := add_le_add_left' hcxy ((1 - x) * (a + x)); rw [add_zero'] at this; exact this
  have h0 : 0 ≤ z1 - x :=
    le_trans' (div_nonneg' (mul_nonneg' (sub_nonneg_of_le' hx1) (le_of_lt' (add_pos' ha hx))) hD) hge
  exact ⟨hge, le_of_sub_nonneg' h0⟩

-- Case 3 UP polynomial certificate (3,410 terms): (v0,v1,v2,v3,v4) = (a, e, c, u, v)
def p3up_diff : P5 :=
  let va := dV0; let ve := dV1; let vc := dV2; let vu := dV3; let vv := dV4
  let d := add5 va ve
  let b := add5 ve (add5 dC1 vc)
  let V1 := add5 dC1 vv
  let X := add5 dC1 vu
  let Z1n := mul5 V1 (add5 va (mul5 b X))
  let Z1d := add5 (mul5 V1 (add5 d X)) vc
  let Z2n := add5 (mul5 va Z1d) (mul5 b Z1n)
  let Z2d := add5 (mul5 (add5 d (mul5 vc X)) Z1d) Z1n
  let t1 := mul5 (add5 dC1 X) (mul5 (sub5 (mul5 Z1n V1) Z1d) (mul5 (sub5 (mul5 X (mul5 Z1d V1)) Z1n) (mul5 Z2d Z2n)))
  let t2 := mul5 V1 (mul5 (add5 Z1d Z1n) (mul5 (sub5 Z2n (mul5 X Z2d)) (sub5 (mul5 X (mul5 Z2n Z1d)) (mul5 Z1n Z2d))))
  let mon := mul5 dC2 (add5 (mul5 vu vu) (mul5 vv vv))
  sub5 (sub5 t1 t2) mon

-- Case 3 DN polynomial certificate (2,410 terms): (v0,v1,v2,v3,v4) = (a, e, c, u, v)
def p3dn_diff : P5 :=
  let va := dV0; let ve := dV1; let vc := dV2; let vu := dV3; let vv := dV4
  let d := add5 va ve
  let b := add5 ve (add5 dC1 vc)
  let U1 := add5 dC1 vu
  let Y := add5 dC1 vv
  let Z1n := add5 (mul5 va U1) b
  let Z1d := add5 (mul5 U1 (add5 d (mul5 vc Y))) dC1
  let Z2n := mul5 U1 (add5 (mul5 va Z1d) (mul5 b Z1n))
  let Z2d := add5 (mul5 (add5 (mul5 U1 d) vc) Z1d) (mul5 U1 Z1n)
  let t1 := mul5 (add5 U1 dC1) (mul5 (sub5 (mul5 Y Z1d) Z1n) (mul5 (sub5 (mul5 U1 (mul5 Y Z1n)) Z1d) (mul5 Z2d Z2n)))
  let t2 := mul5 Y (mul5 (add5 Z1d Z1n) (mul5 (sub5 (mul5 U1 Z2n) Z2d) (sub5 (mul5 Z2n Z1d) (mul5 U1 (mul5 Z1n Z2d)))))
  let mon := mul5 dC2 (add5 (mul5 vu vu) (mul5 vv vv))
  sub5 (sub5 t1 t2) mon

set_option maxRecDepth 200000 in
/-- Case 3 UP crossing (`y ≤ 1 < x`): 1-step strict drop `L(z1, x) < L(x, y)`, `1 < z1`,
    `z2 ≤ z1`, and 2-step quantitative drop `L(x, y) - L(z2, z1) ≥ c_up * ((x - 1)^2 + (y - 1)^2)`. -/
theorem case3_crossing_up {a e c x y K : R}
    (hchk_3up : ok5 p3up_diff = true)
    (ha : 0 < a) (he : 0 ≤ e) (hc : 0 < c)
    (hx1 : 1 < x) (hy : 0 < y) (hy1 : y ≤ 1)
    (hL : Llyness x y ≤ K) :
    let d := a + e
    let b := e + 1 + c
    let z1 := uStep a b c d x y
    let z2 := uStep a b c d z1 x
    let K_den := K * K * (K * (d + K) + c) * (K * (a + b * K)) *
                 ((d + c * K) * (K * (d + K) + c) + K * (a + b * K)) *
                 (a * (K * (d + K) + c) + b * (K * (a + b * K)))
    1 < z1 ∧ Llyness z1 x ≤ Llyness x y ∧ z2 ≤ z1 ∧
    ofNatR 2 / K_den * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
      Llyness x y - Llyness z2 z1 := by
  intro d b z1 z2 K_den
  have hd : 0 ≤ d := add_nonneg' (le_of_lt' ha) he
  have hb : 0 < b := add_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hc
  have hx : 0 < x := lt_trans' zero_lt_one' hx1
  have hD1 : 0 < d + x + c * y := add_pos' (add_pos_of_nonneg_of_pos' hd hx) (mul_pos' hc hy)
  have hz1 : 0 < z1 := div_pos' (add_pos' ha (mul_pos' hb hx)) hD1
  have hD2 : 0 < d + z1 + c * x := add_pos' (add_pos_of_nonneg_of_pos' hd hz1) (mul_pos' hc hx)
  have hz2 : 0 < z2 := div_pos' (add_pos' ha (mul_pos' hb hz1)) hD2
  have hco := Llyness_coercive hx hy hL
  have hKpos : 0 < K := lt_of_lt_of_le' hx hco.2.1
  -- 1) Show 1 < z1
  have h1z1 : 1 < z1 := by
    show 1 < (a + b * x) / (d + x + c * y)
    apply (lt_div_iff' hD1).mpr
    rw [one_mul']
    apply lt_of_sub_pos'
    have hdiff : (a + b * x) - (d + x + c * y) = e * (x - 1) + c * (x - y) := by
      show (a + (e + 1 + c) * x) - (a + e + x + c * y) = e * (x - 1) + c * (x - y)
      let pL := sSub (sAdd pV0 (sMul (sAdd (sAdd pV1 pC1) pV2) pV3))
        (sAdd (sAdd (sAdd pV0 pV1) pV3) (sMul pV2 pV4))
      let pR := sAdd (sMul pV1 (sSub pV3 pC1)) (sMul pV2 (sSub pV3 pV4))
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := e) (x2 := c) (x3 := x) (x4 := y) hchk
      simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
      exact hev
    rw [hdiff]
    exact add_pos_of_nonneg_of_pos' (mul_nonneg' he (le_of_lt' (sub_pos_of_lt' hx1)))
      (mul_pos' hc (sub_pos_of_lt' (lt_of_le_of_lt' hy1 hx1)))
  -- 2) Show L(z1, x) <= L(x, y) by Llyness_step_eq_case3
  have hL1 : Llyness z1 x ≤ Llyness x y := by
    apply le_of_sub_nonneg'
    rw [Llyness_step_eq_case3 ha he hc hx hy]
    apply div_nonneg' _ (mul_pos' (mul_pos' (mul_pos' hx hy) hz1) hD1)
    have h1 : 0 ≤ (1 + x) * (z1 - y) :=
      mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' hx)) (le_of_lt' (sub_pos_of_lt' (lt_of_le_of_lt' hy1 h1z1)))
    have h2 : 0 ≤ (a + x) * (x - y) + e * x * (1 - y) :=
      add_nonneg' (mul_nonneg' (le_of_lt' (add_pos' ha hx)) (le_of_lt' (sub_pos_of_lt' (lt_of_le_of_lt' hy1 hx1))))
        (mul_nonneg' (mul_nonneg' he (le_of_lt' hx)) (sub_nonneg_of_le' hy1))
    exact mul_nonneg' h1 h2
  -- 3) Show z2 <= z1 by case3_above_step
  have hz2_le : z2 ≤ z1 := (case3_above_step ha he hc (le_of_lt' h1z1) (le_of_lt' hx1)).2
  -- 4) 2-step quantitative drop via p3up_diff
  let u := x - 1
  let V1 := 1 / y
  let v := V1 - 1
  have hu : 0 < u := sub_pos_of_lt' hx1
  have hV1 : 0 < V1 := div_pos' zero_lt_one' hy
  have hv : 0 ≤ v := sub_nonneg_of_le' ((le_div_iff' hy).mpr (by rw [one_mul']; exact hy1))
  have hx_eq : 1 + u = x := by
    show 1 + (x - 1) = x; rw [sub_def', add_comm' x (-1), ← add_assoc', add_right_neg', zero_add']
  have hV1_eq : 1 + v = V1 := by
    show 1 + (V1 - 1) = V1; rw [sub_def', add_comm' V1 (-1), ← add_assoc', add_right_neg', zero_add']
  have hV1y : V1 * y = 1 := div_mul_cancel' (ne_of_gt' hy)
  let Z1n := V1 * (a + b * x)
  let Z1d := V1 * (d + x) + c
  let Z2n := a * Z1d + b * Z1n
  let Z2d := (d + c * x) * Z1d + Z1n
  have hZ1n : 0 < Z1n := mul_pos' hV1 (add_pos' ha (mul_pos' hb hx))
  have hZ1d : 0 < Z1d := add_pos' (mul_pos' hV1 (add_pos_of_nonneg_of_pos' hd hx)) hc
  have hZ2n : 0 < Z2n := add_pos' (mul_pos' ha hZ1d) (mul_pos' hb hZ1n)
  have hZ2d : 0 < Z2d := add_pos' (mul_pos' (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hx)) hZ1d) hZ1n
  have hz1_eq : z1 = Z1n / Z1d := by
    have hmul : z1 * Z1d = Z1n := by
      have hD_eq : Z1d = V1 * (d + x + c * y) := by
        rw [left_distrib' V1 (d + x) (c * y), mul_comm' c y, ← mul_assoc' V1 y c, hV1y, one_mul']
      rw [hD_eq, mul_comm' V1 (d + x + c * y), ← mul_assoc' z1 (d + x + c * y) V1]
      show (a + b * x) / (d + x + c * y) * (d + x + c * y) * V1 = Z1n
      rw [div_mul_cancel' (ne_of_gt' hD1), mul_comm' (a + b * x) V1]
    have h1 := congrArg (· * F.inv Z1d) hmul
    change (z1 * Z1d) * F.inv Z1d = Z1n / Z1d at h1
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hZ1d), mul_one'] at h1; exact h1
  have hz2_eq : z2 = Z2n / Z2d := by
    have hmul : z2 * Z2d = Z2n := by
      have hD_eq : Z2d = (d + z1 + c * x) * Z1d := by
        rw [hz1_eq, right_distrib' (d + Z1n / Z1d) (c * x) Z1d, right_distrib' d (Z1n / Z1d) Z1d,
            div_mul_cancel' (ne_of_gt' hZ1d), add_assoc' (d * Z1d) Z1n (c * x * Z1d),
            add_comm' Z1n (c * x * Z1d), ← add_assoc' (d * Z1d) (c * x * Z1d) Z1n, ← right_distrib']
      have hN_eq : Z2n = (a + b * z1) * Z1d := by
        rw [hz1_eq, right_distrib' a (b * (Z1n / Z1d)) Z1d, mul_assoc' b (Z1n / Z1d) Z1d,
            div_mul_cancel' (ne_of_gt' hZ1d)]
      rw [hD_eq, hN_eq, ← mul_assoc' z2 (d + z1 + c * x) Z1d]
      show (a + b * z1) / (d + z1 + c * x) * (d + z1 + c * x) * Z1d = (a + b * z1) * Z1d
      rw [div_mul_cancel' (ne_of_gt' hD2)]
    have h1 := congrArg (· * F.inv Z2d) hmul
    change (z2 * Z2d) * F.inv Z2d = Z2n / Z2d at h1
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hZ2d), mul_one'] at h1; exact h1
  -- Cleared-denominator identity: (L(x, y) - L(z2, z1)) * Den = t1 - t2
  let Den := x * V1 * Z1d * Z1n * Z2d * Z2n
  have hDen : 0 < Den := mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hx hV1) hZ1d) hZ1n) hZ2d) hZ2n
  have hpoly_nonneg : 0 ≤ eval5 p3up_diff a e c u v :=
    eval5_ok5 p3up_diff (le_of_lt' ha) he (le_of_lt' hc) (le_of_lt' hu) hv hchk_3up
  have hident : (Llyness x y - Llyness z2 z1) * Den -
      ofNatR 2 * (u * u + v * v) = eval5 p3up_diff a e c u v := by
    simp only [p3up_diff, eval5_add5, eval5_sub5, eval5_mul5, eval5_dC1, eval5_dC2,
      eval5_dV0, eval5_dV1, eval5_dV2, eval5_dV3, eval5_dV4]
    rw [hx_eq, hV1_eq]
    have h2eq : (1 : R) + 1 = ofNatR 2 := by show (1 : R) + 1 = 0 + 1 + 1; rw [zero_add']
    rw [h2eq]
    -- Show L(x,y) - L(z2,z1) = (L(x,y) - L(z1,x)) - (L(z2,z1) - L(z1,x))
    have hsplit : Llyness x y - Llyness z2 z1 = (Llyness x y - Llyness z1 x) - (Llyness z2 z1 - Llyness z1 x) := by
      rw [sub_def', sub_def', sub_def', sub_def', neg_add', neg_neg',
          add_comm' (-(Llyness z2 z1)) (Llyness z1 x),
          add_assoc' (Llyness x y) (-(Llyness z1 x)),
          ← add_assoc' (-(Llyness z1 x)) (Llyness z1 x) (-(Llyness z2 z1)),
          add_left_neg', zero_add']
    have hT1 : (Llyness x y - Llyness z1 x) * Den =
        (1 + x) * ((Z1n * V1 - Z1d) * ((x * (Z1d * V1) - Z1n) * (Z2d * Z2n))) := by
      rw [Llyness_one_step_universal hx hy hz1, hz1_eq]
      have hfac1 : (Z1n / Z1d - y) * (V1 * Z1d) = Z1n * V1 - Z1d := by
        rw [sub_mul', mul_comm' V1 Z1d, ← mul_assoc' (Z1n / Z1d) Z1d V1, div_mul_cancel' (ne_of_gt' hZ1d),
            ← mul_assoc' y Z1d V1, mul_comm' y Z1d, mul_assoc' Z1d y V1, mul_comm' y V1, hV1y, mul_one']
      have hfac2 : (x - y * (Z1n / Z1d)) * (V1 * Z1d) = x * (Z1d * V1) - Z1n := by
        rw [sub_mul', mul_comm' V1 Z1d, mul_assoc' y (Z1n / Z1d) (Z1d * V1),
            ← mul_assoc' (Z1n / Z1d) Z1d V1, div_mul_cancel' (ne_of_gt' hZ1d),
            ← mul_assoc' y Z1n V1, mul_comm' y Z1n, mul_assoc' Z1n y V1, mul_comm' y V1, hV1y, mul_one']
      have hden_cancel : x * y * (Z1n / Z1d) * (V1 * Z1d) = x * Z1n := by
        rw [mul_comm' V1 Z1d, mul_assoc' (x * y) (Z1n / Z1d) (Z1d * V1),
            ← mul_assoc' (Z1n / Z1d) Z1d V1, div_mul_cancel' (ne_of_gt' hZ1d),
            mul_assoc' x y (Z1n * V1), mul_comm' Z1n V1, ← mul_assoc' y V1 Z1n,
            mul_comm' y V1, hV1y, one_mul']
      have hDen_re : Den = (x * y * (Z1n / Z1d)) * ((V1 * Z1d) * (V1 * Z1d) * (Z2d * Z2n)) := by
        have h1 : (x * y * (Z1n / Z1d)) * ((V1 * Z1d) * (V1 * Z1d)) = x * V1 * Z1d * Z1n := by
          rw [← mul_assoc' (x * y * (Z1n / Z1d)) (V1 * Z1d) (V1 * Z1d), hden_cancel,
              mul_assoc' x Z1n (V1 * Z1d), mul_comm' Z1n (V1 * Z1d), ← mul_assoc' x (V1 * Z1d) Z1n,
              ← mul_assoc' x V1 Z1d]
        show x * V1 * Z1d * Z1n * Z2d * Z2n = _
        rw [mul_assoc' (x * V1 * Z1d * Z1n) Z2d Z2n, ← h1, mul_assoc' (x * y * (Z1n / Z1d))]
      rw [hDen_re, ← mul_assoc' _ (x * y * (Z1n / Z1d)),
          div_mul_cancel' (ne_of_gt' (mul_pos' (mul_pos' hx hy) (div_pos' hZ1n hZ1d)))]
      rw [mul_assoc' (1 + x) (Z1n / Z1d - y) (x - y * (Z1n / Z1d)),
          mul_assoc' (1 + x) ((Z1n / Z1d - y) * (x - y * (Z1n / Z1d))),
          ← mul_assoc' ((Z1n / Z1d - y) * (x - y * (Z1n / Z1d))) ((V1 * Z1d) * (V1 * Z1d)) (Z2d * Z2n),
          swap4' (Z1n / Z1d - y) (x - y * (Z1n / Z1d)) (V1 * Z1d) (V1 * Z1d),
          hfac1, hfac2, mul_assoc' (Z1n * V1 - Z1d)]
    have hT2 : (Llyness z2 z1 - Llyness z1 x) * Den =
        V1 * ((Z1d + Z1n) * ((Z2n - x * Z2d) * (x * (Z2n * Z1d) - Z1n * Z2d))) := by
      have hneg : Llyness z2 z1 - Llyness z1 x = -(Llyness z1 x - Llyness z2 z1) := by
        rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [hneg, Llyness_one_step_universal hz1 hx hz2, hz1_eq, hz2_eq]
      have hsign : -((1 + Z1n / Z1d) * (Z2n / Z2d - x) * (Z1n / Z1d - x * (Z2n / Z2d)) /
          (Z1n / Z1d * x * (Z2n / Z2d))) =
          (1 + Z1n / Z1d) * (Z2n / Z2d - x) * (x * (Z2n / Z2d) - Z1n / Z1d) /
          (Z1n / Z1d * x * (Z2n / Z2d)) := by
        change -(((1 + Z1n / Z1d) * (Z2n / Z2d - x) * (Z1n / Z1d - x * (Z2n / Z2d))) *
          F.inv (Z1n / Z1d * x * (Z2n / Z2d))) = _
        rw [← neg_mul', ← mul_neg']
        have hfl : -(Z1n / Z1d - x * (Z2n / Z2d)) = x * (Z2n / Z2d) - Z1n / Z1d := by
          rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        rw [hfl]; rfl
      rw [hsign]
      have hf1 : (1 + Z1n / Z1d) * Z1d = Z1d + Z1n := by
        rw [right_distrib', one_mul', div_mul_cancel' (ne_of_gt' hZ1d)]
      have hf2 : (Z2n / Z2d - x) * Z2d = Z2n - x * Z2d := by
        rw [sub_mul', div_mul_cancel' (ne_of_gt' hZ2d)]
      have hf3 : (x * (Z2n / Z2d) - Z1n / Z1d) * (Z1d * Z2d) = x * (Z2n * Z1d) - Z1n * Z2d := by
        rw [sub_mul', mul_assoc' x (Z2n / Z2d) (Z1d * Z2d), mul_comm' Z1d Z2d,
            ← mul_assoc' (Z2n / Z2d) Z2d Z1d, div_mul_cancel' (ne_of_gt' hZ2d),
            mul_comm' Z2d Z1d, ← mul_assoc' (Z1n / Z1d) Z1d Z2d, div_mul_cancel' (ne_of_gt' hZ1d)]
      have hDen_re : Den = (Z1n / Z1d * x * (Z2n / Z2d)) * (V1 * (Z1d * (Z2d * (Z1d * Z2d)))) := by
        have h1 : (Z1n / Z1d * x * (Z2n / Z2d)) * (Z1d * Z2d) = x * Z1n * Z2n := by
          rw [mul_comm' (Z1n / Z1d) x, mul_assoc' x (Z1n / Z1d) (Z2n / Z2d),
              mul_assoc' x ((Z1n / Z1d) * (Z2n / Z2d)) (Z1d * Z2d),
              swap4' (Z1n / Z1d) (Z2n / Z2d) Z1d Z2d,
              div_mul_cancel' (ne_of_gt' hZ1d), div_mul_cancel' (ne_of_gt' hZ2d), ← mul_assoc']
        show x * V1 * Z1d * Z1n * Z2d * Z2n = _
        have hR : (Z1n / Z1d * x * (Z2n / Z2d)) * (V1 * (Z1d * (Z2d * (Z1d * Z2d)))) =
            (x * Z1n * Z2n) * (V1 * (Z1d * Z2d)) := by
          rw [← mul_assoc' Z1d Z2d (Z1d * Z2d), mul_comm' V1 ((Z1d * Z2d) * (Z1d * Z2d)),
              mul_assoc' (Z1d * Z2d) (Z1d * Z2d) V1, ← mul_assoc' (Z1n / Z1d * x * (Z2n / Z2d)) (Z1d * Z2d),
              h1, mul_comm' (Z1d * Z2d) V1]
        rw [hR]
        rw [mul_assoc' x V1 Z1d, mul_comm' V1 Z1d, ← mul_assoc' x Z1d V1,
            mul_assoc' (x * Z1d) V1 Z1n, mul_comm' V1 Z1n, ← mul_assoc' (x * Z1d) Z1n V1,
            mul_assoc' x Z1d Z1n, mul_comm' Z1d Z1n, ← mul_assoc' x Z1n Z1d,
            mul_assoc' (x * Z1n * Z1d) V1 Z2d, mul_comm' V1 Z2d, ← mul_assoc' (x * Z1n * Z1d) Z2d V1,
            mul_assoc' (x * Z1n) Z1d Z2d, mul_assoc' (x * Z1n) (Z1d * Z2d) V1,
            mul_comm' (Z1d * Z2d) V1,
            mul_assoc' (x * Z1n) (V1 * (Z1d * Z2d)) Z2n, mul_comm' (V1 * (Z1d * Z2d)) Z2n,
            ← mul_assoc' (x * Z1n) Z2n (V1 * (Z1d * Z2d))]
      rw [hDen_re, ← mul_assoc' _ (Z1n / Z1d * x * (Z2n / Z2d)),
          div_mul_cancel' (ne_of_gt' (mul_pos' (mul_pos' (div_pos' hZ1n hZ1d) hx) (div_pos' hZ2n hZ2d)))]
      rw [mul_comm' ((1 + Z1n / Z1d) * (Z2n / Z2d - x) * (x * (Z2n / Z2d) - Z1n / Z1d)) (V1 * _),
          mul_assoc' V1 (Z1d * (Z2d * (Z1d * Z2d))),
          mul_comm' (Z1d * (Z2d * (Z1d * Z2d))),
          ← mul_assoc' Z1d Z2d (Z1d * Z2d),
          swap4' ((1 + Z1n / Z1d) * (Z2n / Z2d - x)) (x * (Z2n / Z2d) - Z1n / Z1d) (Z1d * Z2d) (Z1d * Z2d),
          swap4' (1 + Z1n / Z1d) (Z2n / Z2d - x) Z1d Z2d,
          hf1, hf2, hf3, mul_assoc' (Z1d + Z1n)]
    rw [hsplit, sub_mul', hT1, hT2]
    dsimp only [Z1n, Z1d, Z2n, Z2d, b, d]
    rw [add_assoc' e 1 c]
  -- Upper bound Den <= K_den
  have hV1_le : V1 ≤ K := by
    show 1 / y ≤ K
    have h1 := (div_le_iff' hKpos).mp hco.2.2.1
    rw [mul_comm' y K] at h1
    exact (div_le_iff' hy).mpr h1
  have hZ1n_le : Z1n ≤ K * (a + b * K) :=
    le_trans' (mul_le_mul_of_nonneg_right' hV1_le (le_of_lt' (add_pos' ha (mul_pos' hb hx))))
      (mul_le_mul_of_nonneg_left' (add_le_add_left' (mul_le_mul_of_nonneg_left' hco.2.1 (le_of_lt' hb)) a) (le_of_lt' hKpos))
  have hZ1d_le : Z1d ≤ K * (d + K) + c :=
    add_le_add_right' (le_trans' (mul_le_mul_of_nonneg_right' hV1_le (le_of_lt' (add_pos_of_nonneg_of_pos' hd hx)))
      (mul_le_mul_of_nonneg_left' (add_le_add_left' hco.2.1 d) (le_of_lt' hKpos))) c
  have hZ2n_le : Z2n ≤ a * (K * (d + K) + c) + b * (K * (a + b * K)) :=
    add_le_add' (mul_le_mul_of_nonneg_left' hZ1d_le (le_of_lt' ha)) (mul_le_mul_of_nonneg_left' hZ1n_le (le_of_lt' hb))
  have hZ2d_le : Z2d ≤ (d + c * K) * (K * (d + K) + c) + K * (a + b * K) :=
    add_le_add' (le_trans' (mul_le_mul_of_nonneg_right' (add_le_add_left' (mul_le_mul_of_nonneg_left' hco.2.1 (le_of_lt' hc)) d) (le_of_lt' hZ1d))
      (mul_le_mul_of_nonneg_left' hZ1d_le (le_of_lt' (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hKpos))))) hZ1n_le
  have hDen_le : Den ≤ K_den := by
    have h1 : x * V1 ≤ K * K :=
      le_trans' (mul_le_mul_of_nonneg_right' hco.2.1 (le_of_lt' hV1)) (mul_le_mul_of_nonneg_left' hV1_le (le_of_lt' hKpos))
    have h2 : x * V1 * Z1d ≤ K * K * (K * (d + K) + c) :=
      le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hZ1d))
        (mul_le_mul_of_nonneg_left' hZ1d_le (mul_nonneg' (le_of_lt' hKpos) (le_of_lt' hKpos)))
    have h3 : x * V1 * Z1d * Z1n ≤ K * K * (K * (d + K) + c) * (K * (a + b * K)) :=
      le_trans' (mul_le_mul_of_nonneg_right' h2 (le_of_lt' hZ1n))
        (mul_le_mul_of_nonneg_left' hZ1n_le (mul_nonneg' (mul_nonneg' (le_of_lt' hKpos) (le_of_lt' hKpos))
          (le_of_lt' (add_pos' (mul_pos' hKpos (add_pos_of_nonneg_of_pos' hd hKpos)) hc))))
    have h4 : x * V1 * Z1d * Z1n * Z2d ≤ K * K * (K * (d + K) + c) * (K * (a + b * K)) *
        ((d + c * K) * (K * (d + K) + c) + K * (a + b * K)) :=
      le_trans' (mul_le_mul_of_nonneg_right' h3 (le_of_lt' hZ2d))
        (mul_le_mul_of_nonneg_left' hZ2d_le (le_of_lt' (mul_pos' (mul_pos' (mul_pos' hKpos hKpos)
          (add_pos' (mul_pos' hKpos (add_pos_of_nonneg_of_pos' hd hKpos)) hc)) (mul_pos' hKpos (add_pos' ha (mul_pos' hb hKpos))))))
    exact le_trans' (mul_le_mul_of_nonneg_right' h4 (le_of_lt' hZ2n))
      (mul_le_mul_of_nonneg_left' hZ2n_le (le_of_lt' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hKpos hKpos)
        (add_pos' (mul_pos' hKpos (add_pos_of_nonneg_of_pos' hd hKpos)) hc)) (mul_pos' hKpos (add_pos' ha (mul_pos' hb hKpos))))
        (add_pos' (mul_pos' (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hKpos))
          (add_pos' (mul_pos' hKpos (add_pos_of_nonneg_of_pos' hd hKpos)) hc)) (mul_pos' hKpos (add_pos' ha (mul_pos' hb hKpos)))))))
  -- Lower bound v >= 1 - y so (y - 1)^2 <= v^2
  have hv_ge : 1 - y ≤ v := by
    have hv_eq : v = (1 - y) / y := by
      show 1 * F.inv y - 1 = (1 - y) * F.inv y; rw [sub_mul', mul_inv_cancel' (ne_of_gt' hy)]
    rw [hv_eq]
    exact (le_div_iff' hy).mpr (by
      have h := mul_le_mul_of_nonneg_left' hy1 (sub_nonneg_of_le' hy1); rw [mul_one'] at h; exact h)
  have hyv_sq : (y - 1) * (y - 1) ≤ v * v := by
    have h1 : (y - 1) * (y - 1) = (1 - y) * (1 - y) := by
      have ha' : y - 1 = -(1 - y) := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [ha', neg_mul', mul_neg', neg_neg']
    rw [h1]
    exact le_trans' (mul_le_mul_of_nonneg_right' hv_ge (sub_nonneg_of_le' hy1)) (mul_le_mul_of_nonneg_left' hv_ge hv)
  -- Conclude!
  rw [← hident] at hpoly_nonneg
  have hge_num : ofNatR 2 * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
      (Llyness x y - Llyness z2 z1) * Den := by
    have h1 := add_le_add_right' hpoly_nonneg (ofNatR 2 * (u * u + v * v))
    rw [zero_add', sub_def', add_assoc', add_left_neg', add_zero'] at h1
    exact le_trans' (mul_le_mul_of_nonneg_left' (add_le_add_left' hyv_sq (u * u)) (ofNatR_nonneg 2)) h1
  have hge_div : ofNatR 2 / Den * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
      Llyness x y - Llyness z2 z1 := by
    have h1 := mul_le_mul_of_nonneg_right' hge_num (le_of_lt' (inv_pos' hDen))
    rw [mul_assoc' _ Den, mul_inv_cancel' (ne_of_gt' hDen), mul_one'] at h1
    have hL' : ofNatR 2 * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) * F.inv Den =
        ofNatR 2 / Den * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) := by
      change (ofNatR 2 * ((x - 1) * (x - 1) + (y - 1) * (y - 1))) * F.inv Den =
        (ofNatR 2 * F.inv Den) * ((x - 1) * (x - 1) + (y - 1) * (y - 1))
      rw [mul_assoc', mul_comm' ((x - 1) * (x - 1) + (y - 1) * (y - 1)), ← mul_assoc']
    rw [hL'] at h1; exact h1
  have hmono := mul_le_mul_of_nonneg_right'
    (div_le_div_of_nonneg_left' (ofNatR_nonneg 2) hDen hDen_le)
    (add_nonneg' (sq_nonneg' (x - 1)) (sq_nonneg' (y - 1)))
  exact ⟨h1z1, hL1, hz2_le, le_trans' hmono hge_div⟩

set_option maxRecDepth 200000 in
/-- Case 3 DN crossing (`x < 1 ≤ y`): 1-step drop `L(z1, x) ≤ L(x, y)`, `z1 < 1`,
    `z1 ≤ z2`, and 2-step quantitative drop `L(x, y) - L(z2, z1) ≥ c_dn * ((x - 1)^2 + (y - 1)^2)`. -/
theorem case3_crossing_dn {a e c x y K : R}
    (hchk_3dn : ok5 p3dn_diff = true)
    (ha : 0 < a) (he : 0 ≤ e) (hc : 0 < c)
    (hx : 0 < x) (hx1 : x < 1) (hy1 : 1 ≤ y)
    (hL : Llyness x y ≤ K) :
    let d := a + e
    let b := e + 1 + c
    let z1 := uStep a b c d x y
    let z2 := uStep a b c d z1 x
    let K_den := K * K * (K * (d + c * K) + 1) * (a * K + b) *
                 ((K * d + c) * (K * (d + c * K) + 1) + K * (a * K + b)) *
                 (K * (a * (K * (d + c * K) + 1) + b * (a * K + b)))
    z1 < 1 ∧ Llyness z1 x ≤ Llyness x y ∧ z1 ≤ z2 ∧
    ofNatR 2 / K_den * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
      Llyness x y - Llyness z2 z1 := by
  intro d b z1 z2 K_den
  have hd : 0 ≤ d := add_nonneg' (le_of_lt' ha) he
  have hb : 0 < b := add_pos' (add_pos_of_nonneg_of_pos' he zero_lt_one') hc
  have hy : 0 < y := lt_of_lt_of_le' zero_lt_one' hy1
  have hD1 : 0 < d + x + c * y := add_pos' (add_pos_of_nonneg_of_pos' hd hx) (mul_pos' hc hy)
  have hz1 : 0 < z1 := div_pos' (add_pos' ha (mul_pos' hb hx)) hD1
  have hD2 : 0 < d + z1 + c * x := add_pos' (add_pos_of_nonneg_of_pos' hd hz1) (mul_pos' hc hx)
  have hz2 : 0 < z2 := div_pos' (add_pos' ha (mul_pos' hb hz1)) hD2
  have hco := Llyness_coercive hx hy hL
  have hKpos : 0 < K := lt_of_lt_of_le' hy hco.2.2.2
  -- 1) Show z1 < 1
  have hz11 : z1 < 1 := by
    show (a + b * x) / (d + x + c * y) < 1
    apply (div_lt_iff' hD1).mpr
    rw [one_mul']
    apply lt_of_sub_pos'
    have hdiff : (d + x + c * y) - (a + b * x) = e * (1 - x) + c * (y - x) := by
      show (a + e + x + c * y) - (a + (e + 1 + c) * x) = e * (1 - x) + c * (y - x)
      let pL := sSub (sAdd (sAdd (sAdd pV0 pV1) pV3) (sMul pV2 pV4))
        (sAdd pV0 (sMul (sAdd (sAdd pV1 pC1) pV2) pV3))
      let pR := sAdd (sMul pV1 (sSub pC1 pV3)) (sMul pV2 (sSub pV4 pV3))
      have hchk : sSub pL pR = [] := rfl
      have hev := eval_eq_of_sSub_nil (R := R) (x0 := a) (x1 := e) (x2 := c) (x3 := x) (x4 := y) hchk
      simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
      exact hev
    rw [hdiff]
    exact add_pos_of_nonneg_of_pos' (mul_nonneg' he (le_of_lt' (sub_pos_of_lt' hx1)))
      (mul_pos' hc (sub_pos_of_lt' (lt_of_lt_of_le' hx1 hy1)))
  -- 2) Show L(z1, x) <= L(x, y)
  have hL1 : Llyness z1 x ≤ Llyness x y := by
    apply le_of_sub_nonneg'
    rw [Llyness_step_eq_case3 ha he hc hx hy]
    apply div_nonneg' _ (mul_pos' (mul_pos' (mul_pos' hx hy) hz1) hD1)
    have h1 : z1 - y ≤ 0 := sub_nonpos_of_le' (le_of_lt' (lt_of_lt_of_le' hz11 hy1))
    have h2 : (a + x) * (x - y) + e * x * (1 - y) ≤ 0 := by
      have ha' : (a + x) * (x - y) ≤ 0 := by
        have h := mul_le_mul_of_nonneg_left' (sub_nonpos_of_le' (le_of_lt' (lt_of_lt_of_le' hx1 hy1))) (le_of_lt' (add_pos' ha hx))
        rw [mul_zero'] at h; exact h
      have hb' : e * x * (1 - y) ≤ 0 := by
        have h := mul_le_mul_of_nonneg_left' (sub_nonpos_of_le' hy1) (mul_nonneg' he (le_of_lt' hx))
        rw [mul_zero'] at h; exact h
      have h := add_le_add' ha' hb'; rw [add_zero'] at h; exact h
    have h3 : 0 ≤ (z1 - y) * ((a + x) * (x - y) + e * x * (1 - y)) := by
      have hn1 : 0 ≤ -(z1 - y) := by have := neg_le_neg' h1; rw [neg_zero'] at this; exact this
      have hn2 : 0 ≤ -((a + x) * (x - y) + e * x * (1 - y)) := by have := neg_le_neg' h2; rw [neg_zero'] at this; exact this
      have hm := mul_nonneg' hn1 hn2
      rw [neg_mul', mul_neg', neg_neg'] at hm; exact hm
    rw [mul_assoc' (1 + x)]
    exact mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' hx)) h3
  -- 3) Show z1 <= z2 by case3_below_step
  have hz1_le : z1 ≤ z2 := (case3_below_step ha he hc hz1 hx (le_of_lt' hz11) (le_of_lt' hx1)).2
  -- 4) 2-step quantitative drop via p3dn_diff
  let U1 := 1 / x
  let u := U1 - 1
  let v := y - 1
  have hU1 : 0 < U1 := div_pos' zero_lt_one' hx
  have hu : 0 < u := sub_pos_of_lt' ((lt_div_iff' hx).mpr (by rw [one_mul']; exact hx1))
  have hv : 0 ≤ v := sub_nonneg_of_le' hy1
  have hU1_eq : 1 + u = U1 := by
    show 1 + (U1 - 1) = U1; rw [sub_def', add_comm' U1 (-1), ← add_assoc', add_right_neg', zero_add']
  have hy_eq : 1 + v = y := by
    show 1 + (y - 1) = y; rw [sub_def', add_comm' y (-1), ← add_assoc', add_right_neg', zero_add']
  have hU1x : U1 * x = 1 := div_mul_cancel' (ne_of_gt' hx)
  let Z1n := a * U1 + b
  let Z1d := U1 * (d + c * y) + 1
  let Z2n := U1 * (a * Z1d + b * Z1n)
  let Z2d := (U1 * d + c) * Z1d + U1 * Z1n
  have hZ1n : 0 < Z1n := add_pos' (mul_pos' ha hU1) hb
  have hZ1d : 0 < Z1d := add_pos' (mul_pos' hU1 (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hy))) zero_lt_one'
  have hZ2n : 0 < Z2n := mul_pos' hU1 (add_pos' (mul_pos' ha hZ1d) (mul_pos' hb hZ1n))
  have hZ2d : 0 < Z2d := add_pos' (mul_pos' (add_pos_of_nonneg_of_pos' (mul_nonneg' (le_of_lt' hU1) hd) hc) hZ1d)
    (mul_pos' hU1 hZ1n)
  have hz1_eq : z1 = Z1n / Z1d := by
    have hmul : z1 * Z1d = Z1n := by
      have hD_eq : Z1d = U1 * (d + x + c * y) := by
        rw [add_assoc' d x (c * y), add_comm' x (c * y), ← add_assoc' d (c * y) x,
            left_distrib' U1 (d + c * y) x, hU1x]
      have hN_eq : Z1n = U1 * (a + b * x) := by
        rw [left_distrib' U1 a (b * x), mul_comm' U1 a, mul_comm' b x, ← mul_assoc' U1 x b, hU1x, one_mul']
      rw [hD_eq, hN_eq, mul_comm' U1 (d + x + c * y), ← mul_assoc' z1 (d + x + c * y) U1]
      show (a + b * x) / (d + x + c * y) * (d + x + c * y) * U1 = U1 * (a + b * x)
      rw [div_mul_cancel' (ne_of_gt' hD1), mul_comm' (a + b * x) U1]
    have h1 := congrArg (· * F.inv Z1d) hmul
    change (z1 * Z1d) * F.inv Z1d = Z1n / Z1d at h1
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hZ1d), mul_one'] at h1; exact h1
  have hz2_eq : z2 = Z2n / Z2d := by
    have hmul : z2 * Z2d = Z2n := by
      have hD_eq : Z2d = (d + z1 + c * x) * (U1 * Z1d) := by
        rw [hz1_eq, right_distrib' (d + Z1n / Z1d) (c * x) (U1 * Z1d), right_distrib' d (Z1n / Z1d) (U1 * Z1d)]
        have t1 : d * (U1 * Z1d) = (U1 * d) * Z1d := by rw [← mul_assoc', mul_comm' d U1]
        have t2 : Z1n / Z1d * (U1 * Z1d) = U1 * Z1n := by
          rw [mul_comm' U1 Z1d, ← mul_assoc' (Z1n / Z1d) Z1d U1, div_mul_cancel' (ne_of_gt' hZ1d), mul_comm' Z1n U1]
        have t3 : c * x * (U1 * Z1d) = c * Z1d := by
          rw [mul_assoc' c x (U1 * Z1d), ← mul_assoc' x U1 Z1d, mul_comm' x U1, hU1x, one_mul']
        rw [t1, t2, t3, add_assoc' (U1 * d * Z1d) (U1 * Z1n) (c * Z1d),
            add_comm' (U1 * Z1n) (c * Z1d), ← add_assoc' (U1 * d * Z1d) (c * Z1d) (U1 * Z1n), ← right_distrib']
      have hN_eq : Z2n = (a + b * z1) * (U1 * Z1d) := by
        rw [hz1_eq, right_distrib' a (b * (Z1n / Z1d)) (U1 * Z1d)]
        have t1 : a * (U1 * Z1d) = U1 * (a * Z1d) := by rw [← mul_assoc', mul_comm' a U1, mul_assoc']
        have t2 : b * (Z1n / Z1d) * (U1 * Z1d) = U1 * (b * Z1n) := by
          rw [mul_comm' U1 Z1d, mul_assoc' b (Z1n / Z1d) (Z1d * U1), ← mul_assoc' (Z1n / Z1d) Z1d U1,
              div_mul_cancel' (ne_of_gt' hZ1d), ← mul_assoc' b Z1n U1, mul_comm' (b * Z1n) U1]
        rw [t1, t2, ← left_distrib']
      rw [hD_eq, hN_eq, ← mul_assoc' z2 (d + z1 + c * x) (U1 * Z1d)]
      show (a + b * z1) / (d + z1 + c * x) * (d + z1 + c * x) * (U1 * Z1d) = (a + b * z1) * (U1 * Z1d)
      rw [div_mul_cancel' (ne_of_gt' hD2)]
    have h1 := congrArg (· * F.inv Z2d) hmul
    change (z2 * Z2d) * F.inv Z2d = Z2n / Z2d at h1
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hZ2d), mul_one'] at h1; exact h1
  -- Cleared-denominator identity: (L(x, y) - L(z2, z1)) * Den = t1 - t2
  let Den := y * U1 * Z1d * Z1n * Z2d * Z2n
  have hDen : 0 < Den := mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hy hU1) hZ1d) hZ1n) hZ2d) hZ2n
  have hpoly_nonneg : 0 ≤ eval5 p3dn_diff a e c u v :=
    eval5_ok5 p3dn_diff (le_of_lt' ha) he (le_of_lt' hc) (le_of_lt' hu) hv hchk_3dn
  have hident : (Llyness x y - Llyness z2 z1) * Den -
      ofNatR 2 * (u * u + v * v) = eval5 p3dn_diff a e c u v := by
    simp only [p3dn_diff, eval5_add5, eval5_sub5, eval5_mul5, eval5_dC1, eval5_dC2,
      eval5_dV0, eval5_dV1, eval5_dV2, eval5_dV3, eval5_dV4]
    rw [hU1_eq, hy_eq]
    have h2eq : (1 : R) + 1 = ofNatR 2 := by show (1 : R) + 1 = 0 + 1 + 1; rw [zero_add']
    rw [h2eq]
    have hsplit : Llyness x y - Llyness z2 z1 = (Llyness x y - Llyness z1 x) - (Llyness z2 z1 - Llyness z1 x) := by
      rw [sub_def', sub_def', sub_def', sub_def', neg_add', neg_neg',
          add_comm' (-(Llyness z2 z1)) (Llyness z1 x),
          add_assoc' (Llyness x y) (-(Llyness z1 x)),
          ← add_assoc' (-(Llyness z1 x)) (Llyness z1 x) (-(Llyness z2 z1)),
          add_left_neg', zero_add']
    have hT1 : (Llyness x y - Llyness z1 x) * Den =
        (U1 + 1) * ((y * Z1d - Z1n) * ((U1 * (y * Z1n) - Z1d) * (Z2d * Z2n))) := by
      rw [Llyness_one_step_universal hx hy hz1, hz1_eq]
      -- (1 + x) * (z1 - y) * (x - y * z1) = (1 + x) * (y - z1) * (y * z1 - x)
      have hflip : (Z1n / Z1d - y) * (x - y * (Z1n / Z1d)) = (y - Z1n / Z1d) * (y * (Z1n / Z1d) - x) := by
        have h1 : Z1n / Z1d - y = -(y - Z1n / Z1d) := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        have h2 : x - y * (Z1n / Z1d) = -(y * (Z1n / Z1d) - x) := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        rw [h1, h2, neg_mul', mul_neg', neg_neg']
      rw [mul_assoc' (1 + x), hflip]
      have hf1 : (1 + x) * U1 = U1 + 1 := by rw [right_distrib', one_mul', mul_comm' x U1, hU1x]
      have hf2 : (y - Z1n / Z1d) * Z1d = y * Z1d - Z1n := by rw [sub_mul', div_mul_cancel' (ne_of_gt' hZ1d)]
      have hf3 : (y * (Z1n / Z1d) - x) * (U1 * Z1d) = U1 * (y * Z1n) - Z1d := by
        rw [sub_mul', mul_comm' U1 Z1d, mul_assoc' y (Z1n / Z1d) (Z1d * U1),
            ← mul_assoc' (Z1n / Z1d) Z1d U1, div_mul_cancel' (ne_of_gt' hZ1d),
            mul_comm' Z1n U1, ← mul_assoc' y U1 Z1n,
            mul_comm' y U1, mul_assoc' U1 y Z1n,
            mul_comm' Z1d U1, ← mul_assoc' x U1 Z1d, mul_comm' x U1, hU1x, one_mul']
      have hden_cancel : (x * y * (Z1n / Z1d)) * (U1 * Z1d) = y * Z1n := by
        rw [mul_comm' U1 Z1d, mul_assoc' (x * y) (Z1n / Z1d) (Z1d * U1),
            ← mul_assoc' (Z1n / Z1d) Z1d U1, div_mul_cancel' (ne_of_gt' hZ1d),
            mul_comm' x y, mul_assoc' y x (Z1n * U1), mul_comm' Z1n U1, ← mul_assoc' x U1 Z1n,
            mul_comm' x U1, hU1x, one_mul']
      have hDen_re : Den = (x * y * (Z1n / Z1d)) * (U1 * (Z1d * (U1 * Z1d)) * (Z2d * Z2n)) := by
        have h1 : (x * y * (Z1n / Z1d)) * (U1 * (Z1d * (U1 * Z1d))) = y * U1 * Z1d * Z1n := by
          rw [← mul_assoc' U1 Z1d (U1 * Z1d), mul_comm' (U1 * Z1d) (U1 * Z1d),
              ← mul_assoc' (x * y * (Z1n / Z1d)) (U1 * Z1d) (U1 * Z1d), hden_cancel,
              mul_assoc' y Z1n (U1 * Z1d), mul_comm' Z1n (U1 * Z1d), ← mul_assoc' y (U1 * Z1d) Z1n,
              ← mul_assoc' y U1 Z1d]
        show y * U1 * Z1d * Z1n * Z2d * Z2n = _
        rw [mul_assoc' (y * U1 * Z1d * Z1n) Z2d Z2n, ← h1, mul_assoc' (x * y * (Z1n / Z1d))]
      rw [hDen_re, ← mul_assoc' _ (x * y * (Z1n / Z1d)),
          div_mul_cancel' (ne_of_gt' (mul_pos' (mul_pos' hx hy) (div_pos' hZ1n hZ1d)))]
      rw [← mul_assoc' ((1 + x) * ((y - Z1n / Z1d) * (y * (Z1n / Z1d) - x))) (U1 * (Z1d * (U1 * Z1d))) (Z2d * Z2n),
          swap4' (1 + x) ((y - Z1n / Z1d) * (y * (Z1n / Z1d) - x)) U1 (Z1d * (U1 * Z1d)),
          swap4' (y - Z1n / Z1d) (y * (Z1n / Z1d) - x) Z1d (U1 * Z1d),
          hf1, hf2, hf3, mul_assoc' (U1 + 1), mul_assoc' (y * Z1d - Z1n)]
    have hT2 : (Llyness z2 z1 - Llyness z1 x) * Den =
        y * ((Z1d + Z1n) * ((U1 * Z2n - Z2d) * (Z2n * Z1d - U1 * (Z1n * Z2d)))) := by
      have hneg : Llyness z2 z1 - Llyness z1 x = -(Llyness z1 x - Llyness z2 z1) := by
        rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [hneg, Llyness_one_step_universal hz1 hx hz2, hz1_eq, hz2_eq]
      have hsign : -((1 + Z1n / Z1d) * (Z2n / Z2d - x) * (Z1n / Z1d - x * (Z2n / Z2d)) /
          (Z1n / Z1d * x * (Z2n / Z2d))) =
          (1 + Z1n / Z1d) * (Z2n / Z2d - x) * (x * (Z2n / Z2d) - Z1n / Z1d) /
          (Z1n / Z1d * x * (Z2n / Z2d)) := by
        change -(((1 + Z1n / Z1d) * (Z2n / Z2d - x) * (Z1n / Z1d - x * (Z2n / Z2d))) *
          F.inv (Z1n / Z1d * x * (Z2n / Z2d))) = _
        rw [← neg_mul', ← mul_neg']
        have hfl : -(Z1n / Z1d - x * (Z2n / Z2d)) = x * (Z2n / Z2d) - Z1n / Z1d := by
          rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        rw [hfl]; rfl
      rw [hsign]
      have hf1 : (1 + Z1n / Z1d) * Z1d = Z1d + Z1n := by
        rw [right_distrib', one_mul', div_mul_cancel' (ne_of_gt' hZ1d)]
      have hf2 : (Z2n / Z2d - x) * (U1 * Z2d) = U1 * Z2n - Z2d := by
        rw [sub_mul', mul_comm' U1 Z2d, ← mul_assoc' (Z2n / Z2d) Z2d U1, div_mul_cancel' (ne_of_gt' hZ2d),
            mul_comm' Z2n U1, mul_comm' Z2d U1, ← mul_assoc' x U1 Z2d, mul_comm' x U1, hU1x, one_mul']
      have hf3 : (x * (Z2n / Z2d) - Z1n / Z1d) * (U1 * (Z1d * Z2d)) = Z2n * Z1d - U1 * (Z1n * Z2d) := by
        rw [sub_mul']
        have t1 : x * (Z2n / Z2d) * (U1 * (Z1d * Z2d)) = Z2n * Z1d := by
          rw [mul_assoc' x (Z2n / Z2d) (U1 * (Z1d * Z2d)), mul_comm' (Z2n / Z2d) (U1 * (Z1d * Z2d)),
              ← mul_assoc' x (U1 * (Z1d * Z2d)) (Z2n / Z2d), ← mul_assoc' x U1 (Z1d * Z2d),
              mul_comm' x U1, hU1x, one_mul', mul_assoc' Z1d Z2d (Z2n / Z2d), mul_comm' Z2d (Z2n / Z2d),
              div_mul_cancel' (ne_of_gt' hZ2d), mul_comm' Z1d Z2n]
        have t2 : Z1n / Z1d * (U1 * (Z1d * Z2d)) = U1 * (Z1n * Z2d) := by
          rw [mul_comm' U1 (Z1d * Z2d), ← mul_assoc' (Z1n / Z1d) (Z1d * Z2d) U1,
              ← mul_assoc' (Z1n / Z1d) Z1d Z2d, div_mul_cancel' (ne_of_gt' hZ1d), mul_comm' (Z1n * Z2d) U1]
        rw [t1, t2]
      have hDen_re : Den = (Z1n / Z1d * x * (Z2n / Z2d)) * (y * (Z1d * ((U1 * Z2d) * (U1 * (Z1d * Z2d))))) := by
        have h1 : (Z1n / Z1d * x * (Z2n / Z2d)) * (U1 * (Z1d * Z2d)) = Z1n * Z2n := by
          rw [mul_comm' (Z1n / Z1d) x, mul_assoc' x (Z1n / Z1d) (Z2n / Z2d),
              mul_assoc' x ((Z1n / Z1d) * (Z2n / Z2d)) (U1 * (Z1d * Z2d)),
              mul_comm' ((Z1n / Z1d) * (Z2n / Z2d)) (U1 * (Z1d * Z2d)),
              ← mul_assoc' x (U1 * (Z1d * Z2d)) ((Z1n / Z1d) * (Z2n / Z2d)),
              ← mul_assoc' x U1 (Z1d * Z2d), mul_comm' x U1, hU1x, one_mul',
              mul_comm' (Z1d * Z2d) ((Z1n / Z1d) * (Z2n / Z2d)),
              swap4' (Z1n / Z1d) (Z2n / Z2d) Z1d Z2d,
              div_mul_cancel' (ne_of_gt' hZ1d), div_mul_cancel' (ne_of_gt' hZ2d)]
        have hR : (Z1n / Z1d * x * (Z2n / Z2d)) * (y * (Z1d * ((U1 * Z2d) * (U1 * (Z1d * Z2d))))) =
            (Z1n * Z2n) * (y * (Z1d * (U1 * Z2d))) := by
          have h2 : y * (Z1d * ((U1 * Z2d) * (U1 * (Z1d * Z2d)))) =
              (U1 * (Z1d * Z2d)) * (y * (Z1d * (U1 * Z2d))) := by
            rw [mul_comm' (U1 * Z2d) (U1 * (Z1d * Z2d)), ← mul_assoc' Z1d (U1 * (Z1d * Z2d)) (U1 * Z2d),
                mul_comm' Z1d (U1 * (Z1d * Z2d)), mul_assoc' (U1 * (Z1d * Z2d)) Z1d (U1 * Z2d),
                ← mul_assoc' y (U1 * (Z1d * Z2d)), mul_comm' y (U1 * (Z1d * Z2d)), mul_assoc' (U1 * (Z1d * Z2d))]
          rw [h2, ← mul_assoc' (Z1n / Z1d * x * (Z2n / Z2d)) (U1 * (Z1d * Z2d)), h1]
        rw [hR]
        show y * U1 * Z1d * Z1n * Z2d * Z2n = (Z1n * Z2n) * (y * (Z1d * (U1 * Z2d)))
        have hL1 : y * (Z1d * (U1 * Z2d)) = y * U1 * Z1d * Z2d := by
          rw [mul_comm' Z1d (U1 * Z2d), mul_assoc' U1 Z2d Z1d, mul_comm' Z2d Z1d,
              ← mul_assoc' U1 Z1d Z2d, ← mul_assoc' y (U1 * Z1d) Z2d, ← mul_assoc' y U1 Z1d]
        rw [mul_comm' (Z1n * Z2n) (y * (Z1d * (U1 * Z2d))), hL1,
            mul_assoc' (y * U1 * Z1d) Z2d (Z1n * Z2n), mul_comm' Z2d (Z1n * Z2n),
            ← mul_assoc' (y * U1 * Z1d) (Z1n * Z2n) Z2d,
            ← mul_assoc' (y * U1 * Z1d) Z1n Z2n, mul_assoc' (y * U1 * Z1d * Z1n) Z2n Z2d,
            mul_comm' Z2n Z2d, ← mul_assoc' (y * U1 * Z1d * Z1n) Z2d Z2n]
      rw [hDen_re, ← mul_assoc' _ (Z1n / Z1d * x * (Z2n / Z2d)),
          div_mul_cancel' (ne_of_gt' (mul_pos' (mul_pos' (div_pos' hZ1n hZ1d) hx) (div_pos' hZ2n hZ2d)))]
      rw [mul_comm' ((1 + Z1n / Z1d) * (Z2n / Z2d - x) * (x * (Z2n / Z2d) - Z1n / Z1d)) (y * _),
          mul_assoc' y (Z1d * ((U1 * Z2d) * (U1 * (Z1d * Z2d)))),
          mul_comm' (Z1d * ((U1 * Z2d) * (U1 * (Z1d * Z2d)))),
          ← mul_assoc' Z1d (U1 * Z2d) (U1 * (Z1d * Z2d)),
          swap4' ((1 + Z1n / Z1d) * (Z2n / Z2d - x)) (x * (Z2n / Z2d) - Z1n / Z1d) (Z1d * (U1 * Z2d)) (U1 * (Z1d * Z2d)),
          swap4' (1 + Z1n / Z1d) (Z2n / Z2d - x) Z1d (U1 * Z2d),
          hf1, hf2, hf3, mul_assoc' (Z1d + Z1n)]
    rw [hsplit, sub_mul', hT1, hT2]
    dsimp only [Z1n, Z1d, Z2n, Z2d, b, d]
    rw [add_assoc' e 1 c]
  -- Upper bound Den <= K_den
  have hU1_le : U1 ≤ K := by
    show 1 / x ≤ K
    have h1 := (div_le_iff' hKpos).mp hco.1
    rw [mul_comm' x K] at h1
    exact (div_le_iff' hx).mpr h1
  have hZ1n_le : Z1n ≤ a * K + b := add_le_add_right' (mul_le_mul_of_nonneg_left' hU1_le (le_of_lt' ha)) b
  have hZ1d_le : Z1d ≤ K * (d + c * K) + 1 :=
    add_le_add_right' (le_trans' (mul_le_mul_of_nonneg_right' hU1_le (le_of_lt' (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hy))))
      (mul_le_mul_of_nonneg_left' (add_le_add_left' (mul_le_mul_of_nonneg_left' hco.2.2.2 (le_of_lt' hc)) d) (le_of_lt' hKpos))) 1
  have hZ2n_le : Z2n ≤ K * (a * (K * (d + c * K) + 1) + b * (a * K + b)) :=
    le_trans' (mul_le_mul_of_nonneg_right' hU1_le (le_of_lt' (add_pos' (mul_pos' ha hZ1d) (mul_pos' hb hZ1n))))
      (mul_le_mul_of_nonneg_left' (add_le_add' (mul_le_mul_of_nonneg_left' hZ1d_le (le_of_lt' ha))
        (mul_le_mul_of_nonneg_left' hZ1n_le (le_of_lt' hb))) (le_of_lt' hKpos))
  have hZ2d_le : Z2d ≤ (K * d + c) * (K * (d + c * K) + 1) + K * (a * K + b) :=
    add_le_add' (le_trans' (mul_le_mul_of_nonneg_right' (add_le_add_right' (mul_le_mul_of_nonneg_right' hU1_le hd) c) (le_of_lt' hZ1d))
      (mul_le_mul_of_nonneg_left' hZ1d_le (le_of_lt' (add_pos_of_nonneg_of_pos' (mul_nonneg' (le_of_lt' hKpos) hd) hc))))
      (le_trans' (mul_le_mul_of_nonneg_right' hU1_le (le_of_lt' hZ1n)) (mul_le_mul_of_nonneg_left' hZ1n_le (le_of_lt' hKpos)))
  have hDen_le : Den ≤ K_den := by
    have h1 : y * U1 ≤ K * K :=
      le_trans' (mul_le_mul_of_nonneg_right' hco.2.2.2 (le_of_lt' hU1)) (mul_le_mul_of_nonneg_left' hU1_le (le_of_lt' hKpos))
    have h2 : y * U1 * Z1d ≤ K * K * (K * (d + c * K) + 1) :=
      le_trans' (mul_le_mul_of_nonneg_right' h1 (le_of_lt' hZ1d))
        (mul_le_mul_of_nonneg_left' hZ1d_le (mul_nonneg' (le_of_lt' hKpos) (le_of_lt' hKpos)))
    have h3 : y * U1 * Z1d * Z1n ≤ K * K * (K * (d + c * K) + 1) * (a * K + b) :=
      le_trans' (mul_le_mul_of_nonneg_right' h2 (le_of_lt' hZ1n))
        (mul_le_mul_of_nonneg_left' hZ1n_le (le_of_lt' (mul_pos' (mul_pos' hKpos hKpos)
          (add_pos' (mul_pos' hKpos (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hKpos))) zero_lt_one'))))
    have h4 : y * U1 * Z1d * Z1n * Z2d ≤ K * K * (K * (d + c * K) + 1) * (a * K + b) *
        ((K * d + c) * (K * (d + c * K) + 1) + K * (a * K + b)) :=
      le_trans' (mul_le_mul_of_nonneg_right' h3 (le_of_lt' hZ2d))
        (mul_le_mul_of_nonneg_left' hZ2d_le (le_of_lt' (mul_pos' (mul_pos' (mul_pos' hKpos hKpos)
          (add_pos' (mul_pos' hKpos (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hKpos))) zero_lt_one')) (add_pos' (mul_pos' ha hKpos) hb))))
    exact le_trans' (mul_le_mul_of_nonneg_right' h4 (le_of_lt' hZ2n))
      (mul_le_mul_of_nonneg_left' hZ2n_le (le_of_lt' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hKpos hKpos)
        (add_pos' (mul_pos' hKpos (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hKpos))) zero_lt_one')) (add_pos' (mul_pos' ha hKpos) hb))
        (add_pos' (mul_pos' (add_pos_of_nonneg_of_pos' (mul_nonneg' (le_of_lt' hKpos) hd) hc)
          (add_pos' (mul_pos' hKpos (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hKpos))) zero_lt_one'))
          (mul_pos' hKpos (add_pos' (mul_pos' ha hKpos) hb))))))
  -- Lower bound u >= 1 - x so (x - 1)^2 <= u^2
  have hu_ge : 1 - x ≤ u := by
    have hu_eq : u = (1 - x) / x := by
      show 1 * F.inv x - 1 = (1 - x) * F.inv x; rw [sub_mul', mul_inv_cancel' (ne_of_gt' hx)]
    rw [hu_eq]
    exact (le_div_iff' hx).mpr (by
      have h := mul_le_mul_of_nonneg_left' (le_of_lt' hx1) (le_of_lt' (sub_pos_of_lt' hx1)); rw [mul_one'] at h; exact h)
  have hxu_sq : (x - 1) * (x - 1) ≤ u * u := by
    have h1 : (x - 1) * (x - 1) = (1 - x) * (1 - x) := by
      have ha' : x - 1 = -(1 - x) := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
      rw [ha', neg_mul', mul_neg', neg_neg']
    rw [h1]
    exact le_trans' (mul_le_mul_of_nonneg_right' hu_ge (le_of_lt' (sub_pos_of_lt' hx1))) (mul_le_mul_of_nonneg_left' hu_ge (le_of_lt' hu))
  -- Conclude!
  rw [← hident] at hpoly_nonneg
  have hge_num : ofNatR 2 * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
      (Llyness x y - Llyness z2 z1) * Den := by
    have h1 := add_le_add_right' hpoly_nonneg (ofNatR 2 * (u * u + v * v))
    rw [zero_add', sub_def', add_assoc', add_left_neg', add_zero'] at h1
    exact le_trans' (mul_le_mul_of_nonneg_left' (add_le_add_right' hxu_sq (v * v)) (ofNatR_nonneg 2)) h1
  have hge_div : ofNatR 2 / Den * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) ≤
      Llyness x y - Llyness z2 z1 := by
    have h1 := mul_le_mul_of_nonneg_right' hge_num (le_of_lt' (inv_pos' hDen))
    rw [mul_assoc' _ Den, mul_inv_cancel' (ne_of_gt' hDen), mul_one'] at h1
    have hL' : ofNatR 2 * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) * F.inv Den =
        ofNatR 2 / Den * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) := by
      change (ofNatR 2 * ((x - 1) * (x - 1) + (y - 1) * (y - 1))) * F.inv Den =
        (ofNatR 2 * F.inv Den) * ((x - 1) * (x - 1) + (y - 1) * (y - 1))
      rw [mul_assoc', mul_comm' ((x - 1) * (x - 1) + (y - 1) * (y - 1)), ← mul_assoc']
    rw [hL'] at h1; exact h1
  have hmono := mul_le_mul_of_nonneg_right'
    (div_le_div_of_nonneg_left' (ofNatR_nonneg 2) hDen hDen_le)
    (add_nonneg' (sq_nonneg' (x - 1)) (sq_nonneg' (y - 1)))
  exact ⟨hz11, hL1, hz1_le, le_trans' hmono hge_div⟩

def isCross3 {R : Type} [F : RealField R] (u : Nat → R) (n : Nat) : Prop :=
  (u n ≤ 1 ∧ 1 < u (n + 1)) ∨ (u (n + 1) < 1 ∧ 1 ≤ u n)

def isGood3 {R : Type} [F : RealField R] (u : Nat → R) (n : Nat) : Prop :=
  (1 ≤ u (n + 1) ∧ u (n + 1) ≤ u n) ∨ (u n ≤ u (n + 1) ∧ u (n + 1) ≤ 1) ∨ isCross3 u n

noncomputable def nextIdx3 {R : Type} [F : RealField R] (u : Nat → R) (n : Nat) : Nat :=
  if isCross3 u n then n + 2 else n + 1

noncomputable def idx3 {R : Type} [F : RealField R] (u : Nat → R) (n0 : Nat) : Nat → Nat
  | 0 => n0
  | k + 1 => nextIdx3 u (idx3 u n0 k)

theorem idx3_step {R : Type} [F : RealField R] (u : Nat → R) (n0 k : Nat) :
    idx3 u n0 (k + 1) = idx3 u n0 k + 1 ∨ idx3 u n0 (k + 1) = idx3 u n0 k + 2 := by
  change nextIdx3 u (idx3 u n0 k) = idx3 u n0 k + 1 ∨ nextIdx3 u (idx3 u n0 k) = idx3 u n0 k + 2
  unfold nextIdx3
  by_cases h : isCross3 u (idx3 u n0 k)
  · simp only [h, ite_true]; exact Or.inr True.intro
  · simp only [h, ite_false]; exact Or.inl True.intro

theorem idx3_covers {R : Type} [F : RealField R] (u : Nat → R) (n0 K n : Nat) (hKn : idx3 u n0 K ≤ n) :
    ∃ k : Nat, K ≤ k ∧ (n = idx3 u n0 k ∨ n = idx3 u n0 k + 1) := by
  induction n with
  | zero =>
    have h0 : idx3 u n0 K = 0 := by omega
    exact ⟨K, Nat.le_refl K, Or.inl h0.symm⟩
  | succ m ih =>
    by_cases heq : idx3 u n0 K = m + 1
    · exact ⟨K, Nat.le_refl K, Or.inl heq.symm⟩
    · have hle : idx3 u n0 K ≤ m := by omega
      rcases ih hle with ⟨k, hKk, hcov⟩
      cases hcov with
      | inl hm => exact ⟨k, hKk, Or.inr (by omega)⟩
      | inr hm =>
        cases idx3_step u n0 k with
        | inl h1 => exact ⟨k + 1, by omega, Or.inr (by omega)⟩
        | inr h2 => exact ⟨k + 1, by omega, Or.inl (by omega)⟩

set_option maxRecDepth 200000 in
/-- Complete Case 3 convergence: `b > d + 1` and `a ≤ d` implies `u n → 1`. -/
theorem case3_converges {a b c d : R} {u : Nat → R}
    (hchk_3up : ok5 p3up_diff = true)
    (hchk_3dn : ok5 p3dn_diff = true)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (heq : a + b = d + 1 + c)
    (had : a ≤ d)
    (hu0 : 0 < u 0) (hu1 : 0 < u 1)
    (hrec : ∀ n, u (n + 2) = uStep a b c d (u (n + 1)) (u n)) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (u n - 1) < ε := by
  let e := d - a
  have he : 0 ≤ e := sub_nonneg_of_le' had
  have hd_eq : d = a + e := by
    show d = a + (d - a); rw [sub_def', add_comm' d (-a), ← add_assoc', add_right_neg', zero_add']
  have hb_eq : b = e + 1 + c := by
    have h1 : a + b = (a + e) + 1 + c := by rw [← hd_eq]; exact heq
    have h2 : (a + e) + 1 + c = a + (e + 1 + c) := by
      rw [add_assoc' a e 1, add_assoc' a (e + 1) c]
    rw [h2] at h1
    have h3 := congrArg (-a + ·) h1
    change -a + (a + b) = -a + (a + (e + 1 + c)) at h3
    rw [← add_assoc', add_left_neg', zero_add', ← add_assoc', add_left_neg', zero_add'] at h3
    exact h3
  have hpos : ∀ n, 0 < u n := seq_pos ha hb hc hd hu0 hu1 hrec
  have hrec' : ∀ n, u (n + 2) = uStep a (e + 1 + c) c (a + e) (u (n + 1)) (u n) := by
    intro n; rw [← hb_eq, ← hd_eq]; exact hrec n
  -- Choose n0 = 2 if isCross3 u 0 else 1, so isGood3 u n0 ALWAYS holds!
  let n0 : Nat := if isCross3 u 0 then 2 else 1
  have hn0_good : isGood3 u n0 := by
    unfold n0
    by_cases hc0 : isCross3 u 0
    · simp only [hc0, ite_true]
      cases hc0 with
      | inl hup =>
        have hcr := case3_crossing_up hchk_3up ha he hc hup.2 (hpos 0) hup.1 (le_refl' (Llyness (u 1) (u 0)))
        dsimp only at hcr
        rw [← hrec' 0, ← hrec' 1] at hcr
        cases F.le_total 1 (u 3) with
        | inl h13 => exact Or.inl ⟨h13, hcr.2.2.1⟩
        | inr h31 =>
          cases lt_or_ge' (u 3) 1 with
          | inl h3lt => exact Or.inr (Or.inr (Or.inr ⟨h3lt, le_of_lt' hcr.1⟩))
          | inr h13 => exact Or.inl ⟨h13, hcr.2.2.1⟩
      | inr hdn =>
        have hcr := case3_crossing_dn hchk_3dn ha he hc (hpos 1) hdn.1 hdn.2 (le_refl' (Llyness (u 1) (u 0)))
        dsimp only at hcr
        rw [← hrec' 0, ← hrec' 1] at hcr
        cases F.le_total (u 3) 1 with
        | inl h31 => exact Or.inr (Or.inl ⟨hcr.2.2.1, h31⟩)
        | inr h13 =>
          cases lt_or_ge' 1 (u 3) with
          | inl h1lt => exact Or.inr (Or.inr (Or.inl ⟨le_of_lt' hcr.1, h1lt⟩))
          | inr h31 => exact Or.inr (Or.inl ⟨hcr.2.2.1, h31⟩)
    · simp only [hc0, ite_false]
      -- ¬ isCross3 u 0 implies (1 ≤ u 0 ∧ 1 ≤ u 1) ∨ (u 0 ≤ 1 ∧ u 1 ≤ 1)
      cases F.le_total 1 (u 0) with
      | inl h10 =>
        have h11 : 1 ≤ u 1 := by
          cases lt_or_ge' (u 1) 1 with
          | inl h => exact absurd (Or.inr ⟨h, h10⟩) hc0
          | inr h => exact h
        have hab := (case3_above_step ha he hc h11 h10).2
        rw [← hrec' 0] at hab
        cases F.le_total 1 (u 2) with
        | inl h12 => exact Or.inl ⟨h12, hab⟩
        | inr h21 =>
          cases lt_or_ge' (u 2) 1 with
          | inl h2lt => exact Or.inr (Or.inr (Or.inr ⟨h2lt, h11⟩))
          | inr h12 => exact Or.inl ⟨h12, hab⟩
      | inr h01 =>
        have h11 : u 1 ≤ 1 := by
          cases lt_or_ge' 1 (u 1) with
          | inl h => exact absurd (Or.inl ⟨h01, h⟩) hc0
          | inr h => exact h
        have hbl := (case3_below_step ha he hc (hpos 1) (hpos 0) h11 h01).2
        rw [← hrec' 0] at hbl
        cases F.le_total (u 2) 1 with
        | inl h21 => exact Or.inr (Or.inl ⟨hbl, h21⟩)
        | inr h12 =>
          cases lt_or_ge' 1 (u 2) with
          | inl h1lt => exact Or.inr (Or.inr (Or.inl ⟨h11, h1lt⟩))
          | inr h21 => exact Or.inr (Or.inl ⟨hbl, h21⟩)
  let K := Llyness (u (n0 + 1)) (u n0)
  have hKpos : 0 < K := lt_of_lt_of_le' (by
    have h2 : (0 : R) < ofNatR 2 := by show (0 : R) < 0 + 1 + 1; rw [zero_add']; exact add_pos' zero_lt_one' zero_lt_one'
    have h4 : ofNatR (R := R) 4 = ofNatR 2 * ofNatR 2 := ofNatR_mul 2 2
    have h8 : ofNatR (R := R) 8 = ofNatR 2 * ofNatR 4 := ofNatR_mul 2 4
    rw [h8, h4]; exact mul_pos' h2 (mul_pos' h2 h2)) (Llyness_ge_eight (hpos _) (hpos _))
  -- Step invariance: isGood3 u n ∧ L(u(n+1), u n) ≤ K → isGood3 u (nextIdx3 u n) ∧ L(nextIdx3) ≤ L(n)
  have hstep_inv : ∀ n, isGood3 u n → Llyness (u (n + 1)) (u n) ≤ K →
      isGood3 u (nextIdx3 u n) ∧ Llyness (u (nextIdx3 u n + 1)) (u (nextIdx3 u n)) ≤ Llyness (u (n + 1)) (u n) := by
    intro n hgood hLn
    unfold nextIdx3
    by_cases hcr : isCross3 u n
    · simp only [hcr, ite_true]
      cases hcr with
      | inl hup =>
        have hres := case3_crossing_up hchk_3up ha he hc hup.2 (hpos n) hup.1 hLn
        dsimp only at hres; rw [← hrec' n, ← hrec' (n + 1)] at hres
        have hdrop0 : 0 ≤ Llyness (u (n + 1)) (u n) - Llyness (u (n + 3)) (u (n + 2)) :=
          le_trans' (mul_nonneg' (div_nonneg' (ofNatR_nonneg 2)
            (by
              have h1 : 0 < K * (d + K) + c := add_pos' (mul_pos' hKpos (add_pos_of_nonneg_of_pos' hd hKpos)) hc
              have h2 : 0 < K * (a + b * K) := mul_pos' hKpos (add_pos' ha (mul_pos' hb hKpos))
              rw [← hd_eq, ← hb_eq]
              exact mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hKpos hKpos) h1) h2)
                (add_pos' (mul_pos' (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hKpos)) h1) h2))
                (add_pos' (mul_pos' ha h1) (mul_pos' hb h2))))
            (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))) hres.2.2.2
        have hgood' : isGood3 u (n + 2) := by
          cases F.le_total 1 (u (n + 3)) with
          | inl h13 => exact Or.inl ⟨h13, hres.2.2.1⟩
          | inr h31 =>
            cases lt_or_ge' (u (n + 3)) 1 with
            | inl h3lt => exact Or.inr (Or.inr (Or.inr ⟨h3lt, le_of_lt' hres.1⟩))
            | inr h13 => exact Or.inl ⟨h13, hres.2.2.1⟩
        exact ⟨hgood', le_of_sub_nonneg' hdrop0⟩
      | inr hdn =>
        have hres := case3_crossing_dn hchk_3dn ha he hc (hpos (n + 1)) hdn.1 hdn.2 hLn
        dsimp only at hres; rw [← hrec' n, ← hrec' (n + 1)] at hres
        have hdrop0 : 0 ≤ Llyness (u (n + 1)) (u n) - Llyness (u (n + 3)) (u (n + 2)) :=
          le_trans' (mul_nonneg' (div_nonneg' (ofNatR_nonneg 2)
            (by
              have h1 : 0 < K * (d + c * K) + 1 := add_pos' (mul_pos' hKpos (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hKpos))) zero_lt_one'
              have h2 : 0 < a * K + b := add_pos' (mul_pos' ha hKpos) hb
              rw [← hd_eq, ← hb_eq]
              exact mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hKpos hKpos) h1) h2)
                (add_pos' (mul_pos' (add_pos_of_nonneg_of_pos' (mul_nonneg' (le_of_lt' hKpos) hd) hc) h1) (mul_pos' hKpos h2)))
                (mul_pos' hKpos (add_pos' (mul_pos' ha h1) (mul_pos' hb h2)))))
            (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))) hres.2.2.2
        have hgood' : isGood3 u (n + 2) := by
          cases F.le_total (u (n + 3)) 1 with
          | inl h31 => exact Or.inr (Or.inl ⟨hres.2.2.1, h31⟩)
          | inr h13 =>
            cases lt_or_ge' 1 (u (n + 3)) with
            | inl h1lt => exact Or.inr (Or.inr (Or.inl ⟨le_of_lt' hres.1, h1lt⟩))
            | inr h31 => exact Or.inr (Or.inl ⟨hres.2.2.1, h31⟩)
        exact ⟨hgood', le_of_sub_nonneg' hdrop0⟩
    · simp only [hcr, ite_false]
      cases hgood with
      | inl hab =>
        have hstep := case3_above_step ha he hc hab.1 (le_trans' hab.1 hab.2)
        dsimp only at hstep; rw [← hrec' n] at hstep
        have hLdec : Llyness (u (n + 2)) (u (n + 1)) ≤ Llyness (u (n + 1)) (u n) := by
          apply le_of_sub_nonneg'
          have hst := Llyness_step_eq_case3 ha he hc (hpos (n + 1)) (hpos n)
          dsimp only at hst; rw [← hrec' n] at hst; rw [hst]
          have hden : 0 < u (n + 1) * u n * u (n + 2) * (a + e + u (n + 1) + c * u n) :=
            mul_pos' (mul_pos' (mul_pos' (hpos (n + 1)) (hpos n)) (hpos (n + 2)))
              (add_pos' (add_pos_of_nonneg_of_pos' (add_nonneg' (le_of_lt' ha) he) (hpos (n + 1))) (mul_pos' hc (hpos n)))
          apply div_nonneg' _ hden
          have h1 : u (n + 2) - u n ≤ 0 := sub_nonpos_of_le' (le_trans' hstep.2 hab.2)
          have h2 : (a + u (n + 1)) * (u (n + 1) - u n) + e * u (n + 1) * (1 - u n) ≤ 0 := by
            have ha' : (a + u (n + 1)) * (u (n + 1) - u n) ≤ 0 := by
              have h := mul_le_mul_of_nonneg_left' (sub_nonpos_of_le' hab.2) (le_of_lt' (add_pos' ha (hpos (n + 1))))
              rw [mul_zero'] at h; exact h
            have hb' : e * u (n + 1) * (1 - u n) ≤ 0 := by
              have h := mul_le_mul_of_nonneg_left' (sub_nonpos_of_le' (le_trans' hab.1 hab.2)) (mul_nonneg' he (le_of_lt' (hpos (n + 1))))
              rw [mul_zero'] at h; exact h
            have h := add_le_add' ha' hb'; rw [add_zero'] at h; exact h
          have h3 : 0 ≤ (u (n + 2) - u n) * ((a + u (n + 1)) * (u (n + 1) - u n) + e * u (n + 1) * (1 - u n)) := by
            have hn1 : 0 ≤ -(u (n + 2) - u n) := by have := neg_le_neg' h1; rw [neg_zero'] at this; exact this
            have hn2 : 0 ≤ -((a + u (n + 1)) * (u (n + 1) - u n) + e * u (n + 1) * (1 - u n)) := by have := neg_le_neg' h2; rw [neg_zero'] at this; exact this
            have hm := mul_nonneg' hn1 hn2; rw [neg_mul', mul_neg', neg_neg'] at hm; exact hm
          rw [mul_assoc' (1 + u (n + 1))]
          exact mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' (hpos (n + 1)))) h3
        have hgood' : isGood3 u (n + 1) := by
          cases F.le_total 1 (u (n + 2)) with
          | inl h12 => exact Or.inl ⟨h12, hstep.2⟩
          | inr h21 =>
            cases lt_or_ge' (u (n + 2)) 1 with
            | inl h2lt => exact Or.inr (Or.inr (Or.inr ⟨h2lt, hab.1⟩))
            | inr h12 => exact Or.inl ⟨h12, hstep.2⟩
        exact ⟨hgood', hLdec⟩
      | inr hrest =>
        cases hrest with
        | inr hc' => exact absurd hc' hcr
        | inl hbl =>
          have hstep := case3_below_step ha he hc (hpos (n + 1)) (hpos n) hbl.2 (le_trans' hbl.1 hbl.2)
          dsimp only at hstep; rw [← hrec' n] at hstep
          have hLdec : Llyness (u (n + 2)) (u (n + 1)) ≤ Llyness (u (n + 1)) (u n) := by
            apply le_of_sub_nonneg'
            have hst := Llyness_step_eq_case3 ha he hc (hpos (n + 1)) (hpos n)
            dsimp only at hst; rw [← hrec' n] at hst; rw [hst]
            have hden : 0 < u (n + 1) * u n * u (n + 2) * (a + e + u (n + 1) + c * u n) :=
              mul_pos' (mul_pos' (mul_pos' (hpos (n + 1)) (hpos n)) (hpos (n + 2)))
                (add_pos' (add_pos_of_nonneg_of_pos' (add_nonneg' (le_of_lt' ha) he) (hpos (n + 1))) (mul_pos' hc (hpos n)))
            apply div_nonneg' _ hden
            have h1 : 0 ≤ u (n + 2) - u n := sub_nonneg_of_le' (le_trans' hbl.1 hstep.2)
            have h2 : 0 ≤ (a + u (n + 1)) * (u (n + 1) - u n) + e * u (n + 1) * (1 - u n) :=
              add_nonneg' (mul_nonneg' (le_of_lt' (add_pos' ha (hpos (n + 1)))) (sub_nonneg_of_le' hbl.1))
                (mul_nonneg' (mul_nonneg' he (le_of_lt' (hpos (n + 1)))) (sub_nonneg_of_le' (le_trans' hbl.1 hbl.2)))
            rw [mul_assoc' (1 + u (n + 1))]
            exact mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' (hpos (n + 1)))) (mul_nonneg' h1 h2)
          have hgood' : isGood3 u (n + 1) := by
            cases F.le_total (u (n + 2)) 1 with
            | inl h21 => exact Or.inr (Or.inl ⟨hstep.2, h21⟩)
            | inr h12 =>
              cases lt_or_ge' 1 (u (n + 2)) with
              | inl h1lt => exact Or.inr (Or.inr (Or.inl ⟨hbl.2, h1lt⟩))
              | inr h21 => exact Or.inr (Or.inl ⟨hstep.2, h21⟩)
          exact ⟨hgood', hLdec⟩
  -- Induction along idx3 u n0
  have h_idx_inv : ∀ k, isGood3 u (idx3 u n0 k) ∧ Llyness (u (idx3 u n0 k + 1)) (u (idx3 u n0 k)) ≤ K := by
    intro k
    induction k with
    | zero => exact ⟨hn0_good, le_refl' K⟩
    | succ k ih =>
      have hst := hstep_inv (idx3 u n0 k) ih.1 ih.2
      exact ⟨hst.1, le_trans' hst.2 ih.2⟩
  have hL_mono_step : ∀ k, Llyness (u (idx3 u n0 (k + 1) + 1)) (u (idx3 u n0 (k + 1))) ≤
      Llyness (u (idx3 u n0 k + 1)) (u (idx3 u n0 k)) := fun k =>
    (hstep_inv (idx3 u n0 k) (h_idx_inv k).1 (h_idx_inv k).2).2
  have hL_mono : ∀ k1 k2, k1 ≤ k2 →
      Llyness (u (idx3 u n0 k2 + 1)) (u (idx3 u n0 k2)) ≤
      Llyness (u (idx3 u n0 k1 + 1)) (u (idx3 u n0 k1)) := by
    intro k1 k2 hle
    induction hle with
    | refl => exact le_refl' _
    | step _ ih => exact le_trans' (hL_mono_step _) ih
  -- Every n >= n0 has u n in [1/K, K]
  have h_all_bounds : ∀ n, n0 ≤ n → 1 / K ≤ u n ∧ u n ≤ K := by
    intro n hn
    rcases idx3_covers u n0 0 n hn with ⟨k, _, hcov⟩
    have hco := Llyness_coercive (hpos (idx3 u n0 k + 1)) (hpos (idx3 u n0 k)) (h_idx_inv k).2
    cases hcov with
    | inl h => rw [h]; exact ⟨hco.2.2.1, hco.2.2.2⟩
    | inr h => rw [h]; exact ⟨hco.1, hco.2.1⟩
  -- Split classically: infinitely many crossings vs finitely many crossings
  intro ε hε
  by_cases hinf : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ isCross3 u (idx3 u n0 k)
  · -- Infinitely many crossings: telescoping on L at crossing indices!
    have h2pos : (0 : R) < ofNatR 2 := by show (0 : R) < 0 + 1 + 1; rw [zero_add']; exact add_pos' zero_lt_one' zero_lt_one'
    have h4pos : (0 : R) < ofNatR 4 := by
      show (0 : R) < 0 + 1 + 1 + 1 + 1; rw [zero_add']
      exact add_pos' (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one') zero_lt_one'
    let η_L := (1 / K) * (ε * ε)
    have hηL_pos : 0 < η_L := mul_pos' (div_pos' zero_lt_one' hKpos) (mul_pos' hε hε)
    -- If L(x, y) - 8 >= η_L and x, y in [1/K, K], then (x - 1)^2 + (y - 1)^2 >= γ_sq > 0
    -- Because L(x, y) - 8 = (x-1)^2/x + (y-1)^2/y + (x-y)^2/(x*y) <= (K + 2*K^2)*((x-1)^2 + (y-1)^2)!
    let C_L := K + ofNatR 2 * (K * K)
    have hCL_pos : 0 < C_L := add_pos' hKpos (mul_pos' h2pos (mul_pos' hKpos hKpos))
    have hL_upper : ∀ x y : R, 1 / K ≤ x → 1 / K ≤ y →
        Llyness x y - ofNatR 8 ≤ C_L * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) := by
      intro x y h1x h1y
      have hx : 0 < x := lt_of_lt_of_le' (div_pos' zero_lt_one' hKpos) h1x
      have hy : 0 < y := lt_of_lt_of_le' (div_pos' zero_lt_one' hKpos) h1y
      rw [Llyness_diff_eq hx hy]
      have hxK : 1 / x ≤ K := by
        have h := (div_le_iff' hKpos).mp h1x; rw [mul_comm' x K] at h; exact (div_le_iff' hx).mpr h
      have hyK : 1 / y ≤ K := by
        have h := (div_le_iff' hKpos).mp h1y; rw [mul_comm' y K] at h; exact (div_le_iff' hy).mpr h
      have ht1 : (x - 1) * (x - 1) / x ≤ K * ((x - 1) * (x - 1)) := by
        have h := mul_le_mul_of_nonneg_right' hxK (sq_nonneg' (x - 1))
        have hL' : 1 / x * ((x - 1) * (x - 1)) = (x - 1) * (x - 1) / x := by
          change (1 * F.inv x) * ((x - 1) * (x - 1)) = ((x - 1) * (x - 1)) * F.inv x
          rw [one_mul', mul_comm']
        rw [hL'] at h; exact h
      have ht2 : (y - 1) * (y - 1) / y ≤ K * ((y - 1) * (y - 1)) := by
        have h := mul_le_mul_of_nonneg_right' hyK (sq_nonneg' (y - 1))
        have hL' : 1 / y * ((y - 1) * (y - 1)) = (y - 1) * (y - 1) / y := by
          change (1 * F.inv y) * ((y - 1) * (y - 1)) = ((y - 1) * (y - 1)) * F.inv y
          rw [one_mul', mul_comm']
        rw [hL'] at h; exact h
      have hxy_sq : (x - y) * (x - y) ≤ ofNatR 2 * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) := by
        apply le_of_sub_nonneg'
        have hid : ofNatR 2 * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) - (x - y) * (x - y) =
            ((x - 1) + (y - 1)) * ((x - 1) + (y - 1)) := by
          have h2eq : ofNatR (R := R) 2 = 1 + 1 := by show (0 : R) + 1 + 1 = 1 + 1; rw [zero_add']
          rw [h2eq]
          let pL := sSub (sMul pC2 (sAdd (sMul (sSub pV0 pC1) (sSub pV0 pC1)) (sMul (sSub pV1 pC1) (sSub pV1 pC1))))
            (sMul (sSub pV0 pV1) (sSub pV0 pV1))
          let pR := sMul (sAdd (sSub pV0 pC1) (sSub pV1 pC1)) (sAdd (sSub pV0 pC1) (sSub pV1 pC1))
          have hchk : sSub pL pR = [] := rfl
          have hev := eval_eq_of_sSub_nil (R := R) (x0 := x) (x1 := y) (x2 := 0) (x3 := 0) (x4 := 0) hchk
          simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC2, eval_pV0, eval_pV1] at hev
          exact hev
        rw [hid]; exact sq_nonneg' _
      have h1xy_le : 1 / (x * y) ≤ K * K := by
        have h1 : 1 / (x * y) = (1 / x) * (1 / y) := by
          rw [div_mul_div' _ _ _ _ (ne_of_gt' hx) (ne_of_gt' hy), one_mul']
        rw [h1]
        exact le_trans' (mul_le_mul_of_nonneg_right' hxK (le_of_lt' (div_pos' zero_lt_one' hy)))
          (mul_le_mul_of_nonneg_left' hyK (le_of_lt' hKpos))
      have ht3 : (x - y) * (x - y) / (x * y) ≤ ofNatR 2 * (K * K) * ((x - 1) * (x - 1) + (y - 1) * (y - 1)) := by
        have h1 : (x - y) * (x - y) / (x * y) = (1 / (x * y)) * ((x - y) * (x - y)) := by
          change ((x - y) * (x - y)) * F.inv (x * y) = (1 * F.inv (x * y)) * ((x - y) * (x - y))
          rw [one_mul', mul_comm']
        rw [h1]
        have h2 := le_trans' (mul_le_mul_of_nonneg_right' h1xy_le (sq_nonneg' (x - y)))
          (mul_le_mul_of_nonneg_left' hxy_sq (mul_nonneg' (le_of_lt' hKpos) (le_of_lt' hKpos)))
        rw [← mul_assoc' (K * K) (ofNatR 2), mul_comm' (K * K) (ofNatR 2)] at h2; exact h2
      have h12 := add_le_add' ht1 ht2
      rw [← left_distrib'] at h12
      have h123 := add_le_add' h12 ht3
      rw [← right_distrib'] at h123; exact h123
    -- Crossing drop constant c_cross = min(c_up, c_dn)
    let K_den_up := K * K * (K * (d + K) + c) * (K * (a + b * K)) *
      ((d + c * K) * (K * (d + K) + c) + K * (a + b * K)) *
      (a * (K * (d + K) + c) + b * (K * (a + b * K)))
    let K_den_dn := K * K * (K * (d + c * K) + 1) * (a * K + b) *
      ((K * d + c) * (K * (d + c * K) + 1) + K * (a * K + b)) *
      (K * (a * (K * (d + c * K) + 1) + b * (a * K + b)))
    have hKdu_pos : 0 < K_den_up := by
      have h1 : 0 < K * (d + K) + c := add_pos' (mul_pos' hKpos (add_pos_of_nonneg_of_pos' hd hKpos)) hc
      have h2 : 0 < K * (a + b * K) := mul_pos' hKpos (add_pos' ha (mul_pos' hb hKpos))
      exact mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hKpos hKpos) h1) h2)
        (add_pos' (mul_pos' (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hKpos)) h1) h2))
        (add_pos' (mul_pos' ha h1) (mul_pos' hb h2))
    have hKdd_pos : 0 < K_den_dn := by
      have h1 : 0 < K * (d + c * K) + 1 := add_pos' (mul_pos' hKpos (add_pos_of_nonneg_of_pos' hd (mul_pos' hc hKpos))) zero_lt_one'
      have h2 : 0 < a * K + b := add_pos' (mul_pos' ha hKpos) hb
      exact mul_pos' (mul_pos' (mul_pos' (mul_pos' (mul_pos' hKpos hKpos) h1) h2)
        (add_pos' (mul_pos' (add_pos_of_nonneg_of_pos' (mul_nonneg' (le_of_lt' hKpos) hd) hc) h1) (mul_pos' hKpos h2)))
        (mul_pos' hKpos (add_pos' (mul_pos' ha h1) (mul_pos' hb h2)))
    let c_cross := minR (ofNatR 2 / K_den_up) (ofNatR 2 / K_den_dn)
    have hcc_pos : 0 < c_cross :=
      lt_minR_iff.mpr ⟨div_pos' h2pos hKdu_pos, div_pos' h2pos hKdd_pos⟩
    let δ := c_cross * (η_L / C_L)
    have hδ_pos : 0 < δ := mul_pos' hcc_pos (div_pos' hηL_pos hCL_pos)
    -- Crossing subsequence: crossK 0 = first crossing, crossK (j+1) = next crossing >= crossK j + 1
    let crossK : Nat → Nat := fun j =>
      Nat.rec (Classical.choose (hinf 0)) (fun _ prev => Classical.choose (hinf (prev + 1))) j
    have hcrossK_cr : ∀ j, isCross3 u (idx3 u n0 (crossK j)) := by
      intro j
      cases j with
      | zero => exact (Classical.choose_spec (hinf 0)).2
      | succ j' => exact (Classical.choose_spec (hinf (crossK j' + 1))).2
    have hcrossK_inc : ∀ j, crossK j + 1 ≤ crossK (j + 1) := by
      intro j; exact (Classical.choose_spec (hinf (crossK j + 1))).1
    let E : Nat → R := fun j => Llyness (u (idx3 u n0 (crossK j) + 1)) (u (idx3 u n0 (crossK j)))
    have hE_lb : ∀ j, ofNatR 8 ≤ E j := fun j =>
      Llyness_ge_eight (hpos (idx3 u n0 (crossK j) + 1)) (hpos (idx3 u n0 (crossK j)))
    have hE_step : ∀ j, ¬ (E j < ofNatR 8 + η_L) → E (j + 1) ≤ E j - δ := by
      intro j hnot
      let k := crossK j
      let m := idx3 u n0 k
      have hcr : isCross3 u m := hcrossK_cr j
      have hLmK : Llyness (u (m + 1)) (u m) ≤ K := (h_idx_inv k).2
      have hco := Llyness_coercive (hpos (m + 1)) (hpos m) hLmK
      have hEj_ge : ofNatR 8 + η_L ≤ Llyness (u (m + 1)) (u m) := by
        cases lt_or_ge' (Llyness (u (m + 1)) (u m)) (ofNatR 8 + η_L) with
        | inl h => exact absurd h hnot
        | inr h => exact h
      have hdiff_ge : η_L ≤ Llyness (u (m + 1)) (u m) - ofNatR 8 := by
        have h := add_le_add_right' hEj_ge (-ofNatR 8)
        rw [add_comm' (ofNatR 8) η_L, add_assoc', add_right_neg', add_zero'] at h; exact h
      have hsq_ge : η_L / C_L ≤ (u (m + 1) - 1) * (u (m + 1) - 1) + (u m - 1) * (u m - 1) := by
        rw [div_le_iff' hCL_pos, mul_comm']
        exact le_trans' hdiff_ge (hL_upper (u (m + 1)) (u m) hco.1 hco.2.2.1)
      have hnext_eq : idx3 u n0 (k + 1) = m + 2 := by
        change nextIdx3 u m = m + 2; unfold nextIdx3; simp only [hcr, ite_true]
      have hdrop_k : δ ≤ Llyness (u (m + 1)) (u m) - Llyness (u (m + 3)) (u (m + 2)) := by
        cases hcr with
        | inl hup =>
          have hres := case3_crossing_up hchk_3up ha he hc hup.2 (hpos m) hup.1 hLmK
          dsimp only at hres; rw [← hrec' m, ← hrec' (m + 1), ← hd_eq, ← hb_eq] at hres
          have hcc_le : c_cross ≤ ofNatR 2 / K_den_up := (le_minR_iff.mp (le_refl' c_cross)).1
          have h1 : c_cross * (η_L / C_L) ≤ (ofNatR 2 / K_den_up) *
              ((u (m + 1) - 1) * (u (m + 1) - 1) + (u m - 1) * (u m - 1)) :=
            le_trans' (mul_le_mul_of_nonneg_right' hcc_le (le_of_lt' (div_pos' hηL_pos hCL_pos)))
              (mul_le_mul_of_nonneg_left' hsq_ge (le_of_lt' (div_pos' h2pos hKdu_pos)))
          exact le_trans' h1 hres.2.2.2
        | inr hdn =>
          have hres := case3_crossing_dn hchk_3dn ha he hc (hpos (m + 1)) hdn.1 hdn.2 hLmK
          dsimp only at hres; rw [← hrec' m, ← hrec' (m + 1), ← hd_eq, ← hb_eq] at hres
          have hcc_le : c_cross ≤ ofNatR 2 / K_den_dn := (le_minR_iff.mp (le_refl' c_cross)).2
          have h1 : c_cross * (η_L / C_L) ≤ (ofNatR 2 / K_den_dn) *
              ((u (m + 1) - 1) * (u (m + 1) - 1) + (u m - 1) * (u m - 1)) :=
            le_trans' (mul_le_mul_of_nonneg_right' hcc_le (le_of_lt' (div_pos' hηL_pos hCL_pos)))
              (mul_le_mul_of_nonneg_left' hsq_ge (le_of_lt' (div_pos' h2pos hKdd_pos)))
          exact le_trans' h1 hres.2.2.2
      have hLk1_le : Llyness (u (idx3 u n0 (k + 1) + 1)) (u (idx3 u n0 (k + 1))) ≤ Llyness (u (m + 1)) (u m) - δ := by
        rw [hnext_eq]
        have h1 := add_le_add_right' hdrop_k (Llyness (u (m + 3)) (u (m + 2)) - δ)
        have hL : δ + (Llyness (u (m + 3)) (u (m + 2)) - δ) = Llyness (u (m + 3)) (u (m + 2)) := by
          rw [sub_def', add_comm' _ (-δ), ← add_assoc', add_right_neg', zero_add']
        have hR : (Llyness (u (m + 1)) (u m) - Llyness (u (m + 3)) (u (m + 2))) +
            (Llyness (u (m + 3)) (u (m + 2)) - δ) = Llyness (u (m + 1)) (u m) - δ := by
          rw [sub_def', sub_def', add_assoc' (Llyness (u (m + 1)) (u m)),
              ← add_assoc' (-(Llyness (u (m + 3)) (u (m + 2)))), add_left_neg', zero_add', ← sub_def']
        rw [hL, hR] at h1; exact h1
      exact le_trans' (hL_mono (k + 1) (crossK (j + 1)) (hcrossK_inc j)) hLk1_le
    rcases telescoping_eventually_good (E := E) (E0 := ofNatR 8) (δ := δ) (step := Nat.succ)
        (Good := fun j => E j < ofNatR 8 + η_L) hδ_pos hE_lb hE_step 0 with ⟨J0, hJ0⟩
    have hiter : ∀ k, iterNat Nat.succ k 0 = k := by
      intro k; induction k with
      | zero => rfl
      | succ j ih => simp only [iterNat, ih]
    rw [hiter J0] at hJ0
    refine ⟨idx3 u n0 (crossK J0), ?_⟩
    intro n hn
    rcases idx3_covers u n0 (crossK J0) n hn with ⟨k, hKk, hcov⟩
    have hLk_lt : Llyness (u (idx3 u n0 k + 1)) (u (idx3 u n0 k)) < ofNatR 8 + η_L :=
      lt_of_le_of_lt' (hL_mono (crossK J0) k hKk) hJ0
    have hdiff_lt : Llyness (u (idx3 u n0 k + 1)) (u (idx3 u n0 k)) - ofNatR 8 < η_L := by
      have h := add_lt_add_right' hLk_lt (-ofNatR 8)
      rw [add_comm' (ofNatR 8) η_L, add_assoc', add_right_neg', add_zero'] at h; exact h
    have hco := Llyness_coercive (hpos (idx3 u n0 k + 1)) (hpos (idx3 u n0 k)) (h_idx_inv k).2
    have hsq_lt : (u n - 1) * (u n - 1) < ε * ε := by
      rw [Llyness_diff_eq (hpos (idx3 u n0 k + 1)) (hpos (idx3 u n0 k))] at hdiff_lt
      have hterm_le : (u n - 1) * (u n - 1) / K < η_L := by
        cases hcov with
        | inl h =>
          rw [h]
          have h1 : (u (idx3 u n0 k) - 1) * (u (idx3 u n0 k) - 1) / K ≤
              (u (idx3 u n0 k) - 1) * (u (idx3 u n0 k) - 1) / u (idx3 u n0 k) :=
            div_le_div_of_nonneg_left' (sq_nonneg' _) (hpos _) hco.2.2.2
          have h2 : (u (idx3 u n0 k) - 1) * (u (idx3 u n0 k) - 1) / u (idx3 u n0 k) ≤
              (u (idx3 u n0 k + 1) - 1) * (u (idx3 u n0 k + 1) - 1) / u (idx3 u n0 k + 1) +
              (u (idx3 u n0 k) - 1) * (u (idx3 u n0 k) - 1) / u (idx3 u n0 k) +
              (u (idx3 u n0 k + 1) - u (idx3 u n0 k)) * (u (idx3 u n0 k + 1) - u (idx3 u n0 k)) /
                (u (idx3 u n0 k + 1) * u (idx3 u n0 k)) := by
            have ha1 := add_le_add_right' (div_nonneg' (sq_nonneg' (u (idx3 u n0 k + 1) - 1)) (hpos (idx3 u n0 k + 1)))
              ((u (idx3 u n0 k) - 1) * (u (idx3 u n0 k) - 1) / u (idx3 u n0 k))
            rw [zero_add'] at ha1
            have ha2 := add_le_add_left' (div_nonneg' (sq_nonneg' (u (idx3 u n0 k + 1) - u (idx3 u n0 k)))
              (mul_pos' (hpos (idx3 u n0 k + 1)) (hpos (idx3 u n0 k))))
              ((u (idx3 u n0 k + 1) - 1) * (u (idx3 u n0 k + 1) - 1) / u (idx3 u n0 k + 1) +
              (u (idx3 u n0 k) - 1) * (u (idx3 u n0 k) - 1) / u (idx3 u n0 k))
            rw [add_zero'] at ha2; exact le_trans' ha1 ha2
          exact lt_of_le_of_lt' (le_trans' h1 h2) hdiff_lt
        | inr h =>
          rw [h]
          have h1 : (u (idx3 u n0 k + 1) - 1) * (u (idx3 u n0 k + 1) - 1) / K ≤
              (u (idx3 u n0 k + 1) - 1) * (u (idx3 u n0 k + 1) - 1) / u (idx3 u n0 k + 1) :=
            div_le_div_of_nonneg_left' (sq_nonneg' _) (hpos (idx3 u n0 k + 1)) hco.2.1
          have h2 : (u (idx3 u n0 k + 1) - 1) * (u (idx3 u n0 k + 1) - 1) / u (idx3 u n0 k + 1) ≤
              (u (idx3 u n0 k + 1) - 1) * (u (idx3 u n0 k + 1) - 1) / u (idx3 u n0 k + 1) +
              (u (idx3 u n0 k) - 1) * (u (idx3 u n0 k) - 1) / u (idx3 u n0 k) +
              (u (idx3 u n0 k + 1) - u (idx3 u n0 k)) * (u (idx3 u n0 k + 1) - u (idx3 u n0 k)) /
                (u (idx3 u n0 k + 1) * u (idx3 u n0 k)) := by
            have ha1 := add_le_add_left' (div_nonneg' (sq_nonneg' (u (idx3 u n0 k) - 1)) (hpos (idx3 u n0 k)))
              ((u (idx3 u n0 k + 1) - 1) * (u (idx3 u n0 k + 1) - 1) / u (idx3 u n0 k + 1))
            rw [add_zero'] at ha1
            have ha2 := add_le_add_left' (div_nonneg' (sq_nonneg' (u (idx3 u n0 k + 1) - u (idx3 u n0 k)))
              (mul_pos' (hpos (idx3 u n0 k + 1)) (hpos (idx3 u n0 k))))
              ((u (idx3 u n0 k + 1) - 1) * (u (idx3 u n0 k + 1) - 1) / u (idx3 u n0 k + 1) +
              (u (idx3 u n0 k) - 1) * (u (idx3 u n0 k) - 1) / u (idx3 u n0 k))
            rw [add_zero'] at ha2; exact le_trans' ha1 ha2
          exact lt_of_le_of_lt' (le_trans' h1 h2) hdiff_lt
      have hmul := mul_lt_mul_of_pos_right' hterm_le hKpos
      rw [div_mul_cancel' (ne_of_gt' hKpos)] at hmul
      have hR : η_L * K = ε * ε := by
        show ((1 * F.inv K) * (ε * ε)) * K = ε * ε
        rw [one_mul', mul_comm' (F.inv K) (ε * ε), mul_assoc', inv_mul_cancel' (ne_of_gt' hKpos), mul_one']
      rw [hR] at hmul; exact hmul
    cases lt_or_ge' (absR (u n - 1)) ε with
    | inl h => exact h
    | inr hge =>
      have hsq_ge : ε * ε ≤ absR (u n - 1) * absR (u n - 1) :=
        le_trans' (mul_le_mul_of_nonneg_left' hge (le_of_lt' hε))
          (mul_le_mul_of_nonneg_right' hge (absR_nonneg _))
      have habs_sq : absR (u n - 1) * absR (u n - 1) = (u n - 1) * (u n - 1) := by
        unfold absR
        by_cases h0 : 0 ≤ u n - 1
        · simp only [h0, ite_true]
        · simp only [h0, ite_false]; rw [neg_mul', mul_neg', neg_neg']
      rw [habs_sq] at hsq_ge; exact absurd hsq_ge (not_le_of_lt' hsq_lt)
  · -- Finitely many crossings: eventually monotone above 1 or below 1!
    have hfin : ∃ K0 : Nat, ∀ k : Nat, K0 ≤ k → ¬ isCross3 u (idx3 u n0 k) := by
      apply Classical.byContradiction
      intro hnot
      apply hinf
      intro N
      apply Classical.byContradiction
      intro hno
      apply hnot
      exact ⟨N, fun k hk hcr => hno ⟨k, hk, hcr⟩⟩
    rcases hfin with ⟨K0, hno_cross⟩
    let N0 := idx3 u n0 K0
    have hidx_eq : ∀ j, idx3 u n0 (K0 + j) = N0 + j := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        have hstep_k : idx3 u n0 (K0 + (j + 1)) = nextIdx3 u (idx3 u n0 (K0 + j)) := by
          have : K0 + (j + 1) = (K0 + j) + 1 := by omega
          rw [this]; rfl
        rw [hstep_k]
        have hnc : ¬ isCross3 u (idx3 u n0 (K0 + j)) := hno_cross (K0 + j) (by omega)
        unfold nextIdx3; simp only [hnc, ite_false]; rw [ih]; omega
    have hgood_j : ∀ j, isGood3 u (N0 + j) := fun j => by
      have h := (h_idx_inv (K0 + j)).1; rw [hidx_eq j] at h; exact h
    have hnocr_j : ∀ j, ¬ isCross3 u (N0 + j) := fun j => by
      have h := hno_cross (K0 + j) (by omega); rw [hidx_eq j] at h; exact h
    have hbnd_j : ∀ j, u (N0 + j) ≤ K := fun j => by
      have hco := Llyness_coercive (hpos (idx3 u n0 (K0 + j) + 1)) (hpos (idx3 u n0 (K0 + j))) (h_idx_inv (K0 + j)).2
      rw [hidx_eq j] at hco; exact hco.2.2.2
    let denMax := d + K + c * K
    have hdenMax_pos : 0 < denMax := add_pos' (add_pos_of_nonneg_of_pos' hd hKpos) (mul_pos' hc hKpos)
    have hden_le : ∀ j, d + u (N0 + j + 1) + c * u (N0 + j) ≤ denMax := fun j =>
      add_le_add' (add_le_add_left' (hbnd_j (j + 1)) d) (mul_le_mul_of_nonneg_left' (hbnd_j j) (le_of_lt' hc))
    let δ_m := ε * a / denMax
    have hδm_pos : 0 < δ_m := div_pos' (mul_pos' hε ha) hdenMax_pos
    have hside0 : (1 ≤ u (N0 + 1) ∧ u (N0 + 1) ≤ u N0) ∨ (u N0 ≤ u (N0 + 1) ∧ u (N0 + 1) ≤ 1) := by
      rcases hgood_j 0 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hnocr_j 0)
    cases hside0 with
    | inl hab0 =>
      -- Monotone nonincreasing above 1
      have habove : ∀ j, 1 ≤ u (N0 + j + 1) ∧ u (N0 + j + 1) ≤ u (N0 + j) := by
        intro j
        induction j with
        | zero => exact hab0
        | succ j ih =>
          have h10 : 1 ≤ u (N0 + j) := le_trans' ih.1 ih.2
          have hst := (case3_above_step ha he hc ih.1 h10).2
          rw [← hrec' (N0 + j)] at hst
          have h12 : 1 ≤ u (N0 + j + 2) := by
            cases lt_or_ge' (u (N0 + j + 2)) 1 with
            | inl hlt => exact absurd (Or.inr ⟨hlt, ih.1⟩) (hnocr_j (j + 1))
            | inr hge => exact hge
          exact ⟨h12, hst⟩
      let Ea : Nat → R := fun j => u (N0 + j + 1)
      have hEa_lb : ∀ j, 1 ≤ Ea j := fun j => (habove j).1
      have hEa_step : ∀ j, ¬ (Ea j < 1 + ε) → Ea (j + 1) ≤ Ea j - δ_m := by
        intro j hnot
        have hge : 1 + ε ≤ Ea j := by
          cases lt_or_ge' (Ea j) (1 + ε) with
          | inl h => exact absurd h hnot
          | inr h => exact h
        have hε_le : ε ≤ Ea j - 1 := by
          have h := add_le_add_right' hge (-1 : R)
          rw [add_comm' (1 : R) ε, add_assoc', add_right_neg', add_zero'] at h; exact h
        have h10 : 1 ≤ u (N0 + j) := le_trans' (habove j).1 (habove j).2
        have hst := (case3_above_step ha he hc (habove j).1 h10).1
        rw [← hrec' (N0 + j)] at hst
        have hD_pos : 0 < d + u (N0 + j + 1) + c * u (N0 + j) :=
          add_pos' (add_pos_of_nonneg_of_pos' hd (hpos _)) (mul_pos' hc (hpos _))
        have hnum_ge : ε * a ≤ (Ea j - 1) * (a + Ea j) := by
          have ha_le : a ≤ a + Ea j := by
            have := add_le_add_left' (le_of_lt' (hpos (N0 + j + 1))) a; rw [add_zero'] at this; exact this
          exact le_trans' (mul_le_mul_of_nonneg_right' hε_le (le_of_lt' ha))
            (mul_le_mul_of_nonneg_left' ha_le (sub_nonneg_of_le' (habove j).1))
        have hdrop : δ_m ≤ Ea j - Ea (j + 1) :=
          le_trans' (div_le_div_of_nonneg_left' (mul_nonneg' (le_of_lt' hε) (le_of_lt' ha)) hD_pos (hden_le j))
            (le_trans' (div_le_div_of_nonneg_right' hnum_ge hD_pos) (by
              have : d = a + e := hd_eq; rw [← this] at hst; exact hst))
        have h1 := add_le_add_right' hdrop (Ea (j + 1) - δ_m)
        have hL : δ_m + (Ea (j + 1) - δ_m) = Ea (j + 1) := by
          rw [sub_def', add_comm' _ (-δ_m), ← add_assoc', add_right_neg', zero_add']
        have hR : (Ea j - Ea (j + 1)) + (Ea (j + 1) - δ_m) = Ea j - δ_m := by
          rw [sub_def', sub_def', add_assoc' (Ea j), ← add_assoc' (-(Ea (j + 1))), add_left_neg', zero_add', ← sub_def']
        rw [hL, hR] at h1; exact h1
      rcases telescoping_eventually_good (E := Ea) (E0 := 1) (δ := δ_m) (step := Nat.succ)
          (Good := fun j => Ea j < 1 + ε) hδm_pos hEa_lb hEa_step 0 with ⟨J, hJ⟩
      have hiter : ∀ k, iterNat Nat.succ k 0 = k := by
        intro k; induction k with
        | zero => rfl
        | succ j ih => simp only [iterNat, ih]
      rw [hiter J] at hJ
      have hEa_mono : ∀ j1 j2, j1 ≤ j2 → Ea j2 ≤ Ea j1 := by
        intro j1 j2 hle
        induction hle with
        | refl => exact le_refl' _
        | step _ ih => exact le_trans' (habove (_ + 1)).2 ih
      refine ⟨N0 + J + 1, ?_⟩
      intro n hn
      have hn_eq : n = N0 + (n - (N0 + 1)) + 1 := by omega
      have hle_j : J ≤ n - (N0 + 1) := by omega
      have hu_lt : u n < 1 + ε := by rw [hn_eq]; exact lt_of_le_of_lt' (hEa_mono J _ hle_j) hJ
      have hu_ge : 1 ≤ u n := by rw [hn_eq]; exact (habove _).1
      rw [absR_of_nonneg (sub_nonneg_of_le' hu_ge)]
      have h := add_lt_add_right' hu_lt (-1 : R)
      rw [add_comm' (1 : R) ε, add_assoc', add_right_neg', add_zero'] at h; exact h
    | inr hbl0 =>
      -- Monotone nondecreasing below 1
      have hbelow : ∀ j, u (N0 + j) ≤ u (N0 + j + 1) ∧ u (N0 + j + 1) ≤ 1 := by
        intro j
        induction j with
        | zero => exact hbl0
        | succ j ih =>
          have h01 : u (N0 + j) ≤ 1 := le_trans' ih.1 ih.2
          have hst := (case3_below_step ha he hc (hpos _) (hpos _) ih.2 h01).2
          rw [← hrec' (N0 + j)] at hst
          have h21 : u (N0 + j + 2) ≤ 1 := by
            cases lt_or_ge' 1 (u (N0 + j + 2)) with
            | inl hlt => exact absurd (Or.inl ⟨ih.2, hlt⟩) (hnocr_j (j + 1))
            | inr hle => exact hle
          exact ⟨hst, h21⟩
      let Eb : Nat → R := fun j => -(u (N0 + j + 1))
      have hEb_lb : ∀ j, (-1 : R) ≤ Eb j := fun j => neg_le_neg' (hbelow j).2
      have hEb_step : ∀ j, ¬ (1 - ε < u (N0 + j + 1)) → Eb (j + 1) ≤ Eb j - δ_m := by
        intro j hnot
        have hle : u (N0 + j + 1) ≤ 1 - ε := by
          cases lt_or_ge' (1 - ε) (u (N0 + j + 1)) with
          | inl h => exact absurd h hnot
          | inr h => exact h
        have hε_le : ε ≤ 1 - u (N0 + j + 1) := by
          have h := add_le_add_left' (neg_le_neg' hle) (1 : R)
          rw [sub_def' (1 : R) ε, neg_add', neg_neg', ← add_assoc', add_right_neg', zero_add'] at h
          exact h
        have h01 : u (N0 + j) ≤ 1 := le_trans' (hbelow j).1 (hbelow j).2
        have hst := (case3_below_step ha he hc (hpos _) (hpos _) (hbelow j).2 h01).1
        rw [← hrec' (N0 + j)] at hst
        have hD_pos : 0 < d + u (N0 + j + 1) + c * u (N0 + j) :=
          add_pos' (add_pos_of_nonneg_of_pos' hd (hpos _)) (mul_pos' hc (hpos _))
        have hnum_ge : ε * a ≤ (1 - u (N0 + j + 1)) * (a + u (N0 + j + 1)) := by
          have ha_le : a ≤ a + u (N0 + j + 1) := by
            have := add_le_add_left' (le_of_lt' (hpos (N0 + j + 1))) a; rw [add_zero'] at this; exact this
          exact le_trans' (mul_le_mul_of_nonneg_right' hε_le (le_of_lt' ha))
            (mul_le_mul_of_nonneg_left' ha_le (sub_nonneg_of_le' (hbelow j).2))
        have hdrop : δ_m ≤ u (N0 + j + 2) - u (N0 + j + 1) :=
          le_trans' (div_le_div_of_nonneg_left' (mul_nonneg' (le_of_lt' hε) (le_of_lt' ha)) hD_pos (hden_le j))
            (le_trans' (div_le_div_of_nonneg_right' hnum_ge hD_pos) (by
              have : d = a + e := hd_eq; rw [← this] at hst; exact hst))
        have h1 := add_le_add_left' (neg_le_neg' hdrop) (Eb j)
        have hL : Eb j + -(u (N0 + j + 2) - u (N0 + j + 1)) = Eb (j + 1) := by
          show -(u (N0 + j + 1)) + -(u (N0 + j + 2) - u (N0 + j + 1)) = -(u (N0 + j + 2))
          rw [sub_def', neg_add', neg_neg', add_comm' (-(u (N0 + j + 2))), ← add_assoc', add_left_neg', zero_add']
        rw [hL] at h1; exact h1
      rcases telescoping_eventually_good (E := Eb) (E0 := -1) (δ := δ_m) (step := Nat.succ)
          (Good := fun j => 1 - ε < u (N0 + j + 1)) hδm_pos hEb_lb hEb_step 0 with ⟨J, hJ⟩
      have hiter : ∀ k, iterNat Nat.succ k 0 = k := by
        intro k; induction k with
        | zero => rfl
        | succ j ih => simp only [iterNat, ih]
      rw [hiter J] at hJ
      have hEb_mono : ∀ j1 j2, j1 ≤ j2 → u (N0 + j1 + 1) ≤ u (N0 + j2 + 1) := by
        intro j1 j2 hle
        induction hle with
        | refl => exact le_refl' _
        | step _ ih => exact le_trans' ih (hbelow (_ + 1)).1
      refine ⟨N0 + J + 1, ?_⟩
      intro n hn
      have hn_eq : n = N0 + (n - (N0 + 1)) + 1 := by omega
      have hle_j : J ≤ n - (N0 + 1) := by omega
      have hu_gt : 1 - ε < u n := by rw [hn_eq]; exact lt_of_lt_of_le' hJ (hEb_mono J _ hle_j)
      have hu_le : u n ≤ 1 := by rw [hn_eq]; exact (hbelow _).2
      rw [absR_of_nonpos (sub_nonpos_of_le' hu_le)]
      have h := add_lt_add_right' hu_gt (ε - u n)
      have hL : (1 - ε) + (ε - u n) = -(u n - 1) := by
        rw [sub_def', sub_def', sub_def', neg_add', neg_neg',
            add_assoc' (1 : R) (-ε) (ε + -(u n)), ← add_assoc' (-ε) ε (-(u n)),
            add_left_neg', zero_add', add_comm']
      have hR : u n + (ε - u n) = ε := by
        rw [sub_def', add_comm' ε (-(u n)), ← add_assoc', add_right_neg', zero_add']
      rw [hL, hR] at h; exact h

end Case3

/-! ## Section 6: Polynomial Certificates & Main Theorem (Conjecture 5) -/

section MainTheorem

attribute [local instance] Classical.propDecidable

private def p3up_Z1n_lit : P5 := [[[[[1,1],[1,1]],[[1,1],[1,1]]],[[[1,1],[1,1]]]],[[[[1,1]]]]]
private def p3up_Z1d_lit : P5 := [[[[[1,1],[1,1]],[[1]]],[[[1,1]]]],[[[[1,1]]]]]
private def p3up_Z2n_lit : P5 := [[[[[1,1],[1,1]],[[2,2],[2,2]],[[1,1],[1,1]]],[[[2,2],[2,2]],[[2,2],[2,2]]],[[[1,1],[1,1]]]],[[[[2,2],[1,1]],[[2,1]]],[[[2,2]]]],[[[[1,1]]]]]
private def p3up_Z2d_lit : P5 := [[[[[1,1],[1,1]],[[2,2],[3,3],[1,1]],[[1],[1]]],[[[2,2],[2,2]],[[2,1],[1,1]]],[[[1,1]]]],[[[[2,2],[1,1]],[[2,1],[1,1]]],[[[2,2]]]],[[[[1,1]]]]]
private def p3up_t1a_lit : P5 := [[[[[0,1,1],[0,1,1]],[[0,2,1],[1,2,1]]],[[[0,1,1],[1,2,1]]]],[[[[0,1,1]]]]]
private def p3up_t1b_lit : P5 := [[[[[0,1,1],[1,3,2],[1,2,1]],[[0,0],[0,0]]],[[[0,1,1],[0,1,1]]]],[[[[0,1,1],[1,2,1]]]]]
private def p3up_t1c_lit : P5 := [[[[[1,2,1],[2,4,2],[1,2,1]],[[4,8,4],[9,18,9],[6,12,6],[1,2,1]],[[6,11,5],[14,26,12],[10,19,9],[2,4,2]],[[4,6,2],[9,14,5],[6,10,4],[1,2,1]],[[1,1],[2,2],[1,1]]],[[[4,8,4],[8,16,8],[4,8,4]],[[12,23,11],[25,49,24],[15,30,15],[2,4,2]],[[12,20,8],[24,42,18],[14,26,12],[2,4,2]],[[4,5,1],[7,9,2],[3,4,1]]],[[[6,12,6],[11,22,11],[5,10,5]],[[12,22,10],[21,40,19],[10,20,10],[1,2,1]],[[6,9,3],[9,14,5],[3,5,2]]],[[[4,8,4],[6,12,6],[2,4,2]],[[4,7,3],[5,9,4],[1,2,1]]],[[[1,2,1],[1,2,1]]]],[[[[4,8,4],[6,12,6],[2,4,2]],[[12,22,10],[19,36,17],[8,16,8],[1,2,1]],[[12,18,6],[18,28,10],[6,10,4]],[[4,4,1],[5,6,2],[1,2,1]]],[[[12,24,12],[16,32,16],[4,8,4]],[[24,42,18],[30,55,25],[7,14,7]],[[12,16,5],[12,19,7],[2,4,2]]],[[[12,24,12],[12,24,12],[1,2,1]],[[12,20,8],[9,17,8],[1,2,1]]],[[[4,8,4],[2,4,2]]]],[[[[6,12,6],[6,12,6],[1,2,1]],[[12,20,8],[11,20,9],[2,4,2]],[[6,7,2],[4,6,2]]],[[[12,24,12],[8,16,8]],[[12,19,7],[5,10,5]]],[[[6,12,6],[1,2,1]]]],[[[[4,8,4],[2,4,2]],[[4,6,2],[1,2,1]]],[[[4,8,4]]]],[[[[1,2,1]]]]]
private def p3up_t2a_lit : P5 := [[[[[2,2],[2,2]],[[2,1],[1,1]]],[[[2,2],[1,1]]]],[[[[2,2]]]]]
private def p3up_t2b_lit : P5 := [[[[[0,0],[-1,-1],[-1,-1]],[[0,0],[-3,-3],[-4,-4],[-1,-1]],[[0,1],[-1,1],[-1]]],[[[0,0],[-2,-2],[-2,-2]],[[0,1],[-1,0],[-1,-1]]],[[[0,0],[0,0]]]],[[[[0,0],[-2,-2],[-1,-1]],[[0,0],[-3,-2],[-1,-1]]],[[[0,0],[-2,-2]]]],[[[[0,0],[-1,-1]]]]]
private def p3up_t2c_lit : P5 := [[[[[0,0,0],[1,2,1],[2,4,2],[1,2,1]],[[0,-1,-1],[1,0,-1],[2,3,1],[1,2,1]],[[0,-1,-1],[0,-2,-2],[0,-1,-1],[0,0,0]],[[0,0],[0,0],[0,0]]],[[[0,0,0],[2,4,2],[4,8,4],[2,4,2]],[[0,-1,-1],[2,1,-1],[3,4,1],[1,2,1]],[[0,0,0],[1,1,0],[1,1,0]]],[[[0,0,0],[2,4,2],[3,6,3],[1,2,1]],[[0,0,0],[2,3,1],[2,3,1]]],[[[0,0,0],[1,2,1],[1,2,1]]]],[[[[0,0,0],[3,6,3],[4,8,4],[1,2,1]],[[0,-2,-2],[2,0,-2],[2,2,0]],[[0,-1,0],[0,-1,0],[0,0,0]]],[[[0,0,0],[4,8,4],[4,8,4]],[[0,-1,-1],[2,2,0],[1,2,1]]],[[[0,0,0],[2,4,2],[1,2,1]]]],[[[[0,0,0],[3,6,3],[2,4,2]],[[0,-1,-1],[1,0,-1]]],[[[0,0,0],[2,4,2]]]],[[[[0,0,0],[1,2,1]]]]]
private theorem h_p3up_Z1n : mul5 (add5 dC1 dV4) (add5 dV0 (mul5 (add5 dV1 (add5 dC1 dV2)) (add5 dC1 dV3))) = p3up_Z1n_lit := rfl
private theorem h_p3up_Z1d : add5 (mul5 (add5 dC1 dV4) (add5 (add5 dV0 dV1) (add5 dC1 dV3))) dV2 = p3up_Z1d_lit := rfl
private theorem h_p3up_Z2n : add5 (mul5 dV0 p3up_Z1d_lit) (mul5 (add5 dV1 (add5 dC1 dV2)) p3up_Z1n_lit) = p3up_Z2n_lit := rfl
private theorem h_p3up_Z2d : add5 (mul5 (add5 (add5 dV0 dV1) (mul5 dV2 (add5 dC1 dV3))) p3up_Z1d_lit) p3up_Z1n_lit = p3up_Z2d_lit := rfl
private theorem h_p3up_t1a : sub5 (mul5 p3up_Z1n_lit (add5 dC1 dV4)) p3up_Z1d_lit = p3up_t1a_lit := rfl
private theorem h_p3up_t1b : sub5 (mul5 (add5 dC1 dV3) (mul5 p3up_Z1d_lit (add5 dC1 dV4))) p3up_Z1n_lit = p3up_t1b_lit := rfl
private theorem h_p3up_t1c : mul5 p3up_Z2d_lit p3up_Z2n_lit = p3up_t1c_lit := rfl
private theorem h_p3up_t2a : add5 p3up_Z1d_lit p3up_Z1n_lit = p3up_t2a_lit := rfl
private theorem h_p3up_t2b : sub5 p3up_Z2n_lit (mul5 (add5 dC1 dV3) p3up_Z2d_lit) = p3up_t2b_lit := rfl
private theorem h_p3up_t2c : sub5 (mul5 (add5 dC1 dV3) (mul5 p3up_Z2n_lit p3up_Z1d_lit)) (mul5 p3up_Z1n_lit p3up_Z2d_lit) = p3up_t2c_lit := rfl
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
/-- Kernel-verified polynomial positivity certificate for Case 3 UP crossing (`p3up_diff`). -/
private theorem check_3up : ok5 p3up_diff = true := by
  dsimp only [p3up_diff]
  rw [h_p3up_Z1n, h_p3up_Z1d, h_p3up_Z2n, h_p3up_Z2d, h_p3up_t1a, h_p3up_t1b, h_p3up_t1c, h_p3up_t2a, h_p3up_t2b, h_p3up_t2c]
  rfl

private def p3dn_Z1n_lit : P5 := [[[[[1]],[[1]]],[[[1]]]],[[[[1],[1]]]]]
private def p3dn_Z1d_lit : P5 := [[[[[1]],[[1,1],[1,1]]],[[[1],[1]]]],[[[[1],[1]]]]]
private def p3dn_Z2n_lit : P5 := [[[[[1],[1]],[[2],[2]],[[1],[1]]],[[[2],[2]],[[2],[2]]],[[[1],[1]]]],[[[[2],[3],[1]],[[2,1],[4,2],[2,1]]],[[[2],[4],[2]]]],[[[[1],[2],[1]]]]]
private def p3dn_Z2d_lit : P5 := [[[[[1],[1]],[[2],[1]],[[1,1],[1,1]]],[[[2],[2]],[[2,1],[3,2],[1,1]]],[[[1],[2],[1]]]],[[[[2],[3],[1]],[[2,1],[3,2],[1,1]]],[[[2],[4],[2]]]],[[[[1],[2],[1]]]]]
private def p3dn_t1a_lit : P5 := [[[[[0,1]],[[0,2,1],[1,2,1]]],[[[0,1],[1,1]]]],[[[[0,1],[0,1]]]]]
private def p3dn_t1b_lit : P5 := [[[[[0,1],[1,1]],[[0,0],[0,0]]],[[[0,1],[0,1]]]],[[[[0,1],[1,2],[1,1]]]]]
private def p3dn_t1c_lit : P5 := [[[[[1],[2],[1]],[[4],[7],[3]],[[6,1],[10,2],[4,1]],[[4,2],[7,4],[3,2]],[[1,1],[2,2],[1,1]]],[[[4],[8],[4]],[[12,1],[23,3],[12,3],[1,1]],[[12,4],[24,10],[14,8],[2,2]],[[4,3],[9,7],[6,5],[1,1]]],[[[6],[13],[8],[1]],[[12,2],[27,6],[19,6],[4,2]],[[6,3],[15,8],[12,7],[3,2]]],[[[4],[10],[8],[2]],[[4,1],[11,3],[10,3],[3,1]]],[[[1],[3],[3],[1]]]],[[[[4],[10],[8],[2]],[[12,2],[29,6],[23,6],[6,2]],[[12,6],[30,16],[24,14],[6,4]],[[4,4,1],[11,12,3],[10,12,3],[3,4,1]]],[[[12],[32],[28],[8]],[[24,6],[66,19],[61,21],[20,9],[1,1]],[[12,8,1],[36,27,4],[38,33,6],[16,17,4],[2,3,1]]],[[[12],[36],[37],[14],[1]],[[12,4],[39,15],[46,21],[23,13],[4,3]]],[[[4],[14],[18],[10],[2]]]],[[[[6],[18],[19],[8],[1]],[[12,4],[37,14],[41,18],[19,10],[3,2]],[[6,5,1],[20,18,4],[24,24,6],[12,14,4],[2,3,1]]],[[[12],[40],[48],[24],[4]],[[12,5],[43,20],[57,30],[33,20],[7,5]]],[[[6],[23],[33],[21],[5]]]],[[[[4],[14],[18],[10],[2]],[[4,2],[15,8],[21,12],[13,8],[3,2]]],[[[4],[16],[24],[16],[4]]]],[[[[1],[4],[6],[4],[1]]]]]
private def p3dn_t2a_lit : P5 := [[[[[2]],[[2,1],[1,1]]],[[[2],[1]]]],[[[[2],[2]]]]]
private def p3dn_t2b_lit : P5 := [[[[[0],[1],[1]],[[0],[3],[2]],[[0,-1],[1,-1],[1]]],[[[0],[2],[2]],[[0,-1],[1,-2],[1,-1]]],[[[0],[0],[0]]]],[[[[0],[2],[3],[1]],[[0,0],[3,1],[5,2],[2,1]]],[[[0],[2],[4],[2]]]],[[[[0],[1],[2],[1]]]]]
private def p3dn_t2c_lit : P5 := [[[[[0],[-1],[-1]],[[0,1],[-1,2],[-1,1]],[[0,1],[0,2],[0,1]],[[0,0],[0,0],[0,0]]],[[[0],[-2],[-2]],[[0,1],[-2,1],[-3,-1],[-1,-1]],[[0,0],[-1,-1],[-2,-2],[-1,-1]]],[[[0],[-2],[-3],[-1]],[[0,0],[-2,-1],[-4,-2],[-2,-1]]],[[[0],[-1],[-2],[-1]]]],[[[[0],[-3],[-5],[-2]],[[0,2],[-2,4],[-4,2],[-2,0]],[[0,1,1],[0,3,3],[0,3,3],[0,1,1]]],[[[0],[-4],[-8],[-4]],[[0,1],[-2,2],[-5,0],[-4,-2],[-1,-1]]],[[[0],[-2],[-5],[-4],[-1]]]],[[[[0],[-3],[-7],[-5],[-1]],[[0,1],[-1,2],[-3,0],[-3,-2],[-1,-1]]],[[[0],[-2],[-6],[-6],[-2]]]],[[[[0],[-1],[-3],[-3],[-1]]]]]
private theorem h_p3dn_Z1n : add5 (mul5 dV0 (add5 dC1 dV3)) (add5 dV1 (add5 dC1 dV2)) = p3dn_Z1n_lit := rfl
private theorem h_p3dn_Z1d : add5 (mul5 (add5 dC1 dV3) (add5 (add5 dV0 dV1) (mul5 dV2 (add5 dC1 dV4)))) dC1 = p3dn_Z1d_lit := rfl
private theorem h_p3dn_Z2n : mul5 (add5 dC1 dV3) (add5 (mul5 dV0 p3dn_Z1d_lit) (mul5 (add5 dV1 (add5 dC1 dV2)) p3dn_Z1n_lit)) = p3dn_Z2n_lit := rfl
private theorem h_p3dn_Z2d : add5 (mul5 (add5 (mul5 (add5 dC1 dV3) (add5 dV0 dV1)) dV2) p3dn_Z1d_lit) (mul5 (add5 dC1 dV3) p3dn_Z1n_lit) = p3dn_Z2d_lit := rfl
private theorem h_p3dn_t1a : sub5 (mul5 (add5 dC1 dV4) p3dn_Z1d_lit) p3dn_Z1n_lit = p3dn_t1a_lit := rfl
private theorem h_p3dn_t1b : sub5 (mul5 (add5 dC1 dV3) (mul5 (add5 dC1 dV4) p3dn_Z1n_lit)) p3dn_Z1d_lit = p3dn_t1b_lit := rfl
private theorem h_p3dn_t1c : mul5 p3dn_Z2d_lit p3dn_Z2n_lit = p3dn_t1c_lit := rfl
private theorem h_p3dn_t2a : add5 p3dn_Z1d_lit p3dn_Z1n_lit = p3dn_t2a_lit := rfl
private theorem h_p3dn_t2b : sub5 (mul5 (add5 dC1 dV3) p3dn_Z2n_lit) p3dn_Z2d_lit = p3dn_t2b_lit := rfl
private theorem h_p3dn_t2c : sub5 (mul5 p3dn_Z2n_lit p3dn_Z1d_lit) (mul5 (add5 dC1 dV3) (mul5 p3dn_Z1n_lit p3dn_Z2d_lit)) = p3dn_t2c_lit := rfl
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
/-- Kernel-verified polynomial positivity certificate for Case 3 DN crossing (`p3dn_diff`). -/
private theorem check_3dn : ok5 p3dn_diff = true := by
  dsimp only [p3dn_diff]
  rw [h_p3dn_Z1n, h_p3dn_Z1d, h_p3dn_Z2n, h_p3dn_Z2d, h_p3dn_t1a, h_p3dn_t1b, h_p3dn_t1c, h_p3dn_t2a, h_p3dn_t2b, h_p3dn_t2c]
  rfl

private def p2ii_PQ_lit : P5 := [[[[[1],[1]],[[2],[1]],[[1]]]]]
private def p2ii_PQR_lit : P5 := [[[[[1,1],[1,1]],[[2,2],[1,1]],[[1,1]]]]]
private def p2ii_Bn_lit : P5 := [[[[],[[1]]],[[],[[1,1],[1,1]],[[2,2],[1,1]],[[1,1]]]],[[[[0,0],[1,1]],[[2,2],[2,2]],[[3,3],[1,1]],[[1,1]]]]]
private def p2ii_Bd_lit : P5 := [[[[[0,1]],[[0,1]]]]]
private def p2ii_Cn_lit : P5 := [[[[],[[1]]],[[],[[1,1],[1,1]],[[2,2],[1,1]],[[1,1]]]],[[[[0,1],[1,1]],[[2,3],[2,2]],[[3,3],[1,1]],[[1,1]]]]]
private def p2ii_bn_lit : P5 := [[[[[0,1]],[[1,1]]],[[],[[1,1],[1,1]],[[2,2],[1,1]],[[1,1]]]],[[[[0,0],[1,1]],[[2,2],[2,2]],[[3,3],[1,1]],[[1,1]]]]]
private def p2ii_An_lit : P5 := [[[[[0,1]],[[1,1]]],[[[0,1]],[[1,3],[1,1]],[[2,3],[1,1]],[[1,1]]]],[[[[0,1],[1,1]],[[2,4],[2,2]],[[3,4],[1,1]],[[1,1]]]]]
private def p2ii_Mn_lit : P5 := [[[[],[[0,1],[1,1]],[[1,1],[0,0]],[[0,0]]],[[],[[0,1,1],[1,3,2],[1,2,1]],[[1,4,3],[3,7,4],[1,2,1]],[[2,5,3],[2,4,2],[0,0,0]],[[1,2,1],[0,0,0]],[[0,0,0]]]],[[[[0,0,1],[0,2,2],[1,2,1]],[[0,4,5],[3,10,7],[2,4,2]],[[2,10,8],[5,12,7],[1,2,1]],[[3,8,5],[2,4,2],[0,0,0]],[[1,2,1],[0,0,0]],[[0,0,0]]]]]
private def p2ii_D2n_lit : P5 := [[[[[0,1,1],[0,1,1]],[[1,2,2],[0,1,1]],[[0,1,1]]],[[[0,1,1],[0,1,1]],[[1,4,3],[1,3,2]],[[2,5,3],[1,2,1]],[[1,2,1]]]],[[[[0,1],[1,1]],[[2,3],[2,2]],[[3,3],[1,1]],[[1,1]]]]]
private def p2ii_Q2_lit : P5 := [[[[[1],[2],[1]],[[2],[2]],[[1]]]]]
private def p2ii_R2_lit : P5 := [[[[[1,2,1]]]]]
private def p2ii_fRa_lit : P5 := [[[[[0,0,1,1],[0,1,3,2],[0,1,2,1]],[[0,4,7,4],[2,9,13,6],[1,4,5,2]],[[3,11,14,6],[4,14,16,6],[1,3,3,1]],[[3,10,11,4],[2,6,6,2]],[[1,3,3,1]]],[[[0,0,1,1],[0,1,3,2],[0,1,2,1]],[[0,4,10,6],[2,14,23,11],[3,12,15,6],[1,3,3,1]],[[3,20,32,15],[11,46,59,24],[9,30,33,12],[2,6,6,2]],[[9,38,49,20],[18,62,70,26],[9,28,29,10],[1,3,3,1]],[[10,35,40,15],[12,38,40,14],[3,9,9,3]],[[5,16,17,6],[3,9,9,3]],[[1,3,3,1]]]],[[[[0,0,2,1],[0,4,7,3],[2,7,8,3],[1,3,3,1]],[[0,8,16,7],[7,33,43,17],[10,33,36,13],[3,9,9,3]],[[6,34,47,19],[23,83,96,36],[17,54,57,20],[3,9,9,3]],[[15,57,68,26],[28,92,100,36],[12,37,38,13],[1,3,3,1]],[[14,47,52,19],[15,47,49,17],[3,9,9,3]],[[6,19,20,7],[3,9,9,3]],[[1,3,3,1]]]]]
private def p2ii_fLa_lit : P5 := [[[[[0,0,1,1],[0,0,1,1]],[[0,2,4,3],[0,1,3,2]],[[1,3,5,3],[0,1,2,1]],[[0,1,2,1]]],[[[0,0,2,2],[0,0,2,2]],[[0,4,12,9],[0,4,12,8],[0,1,2,1]],[[2,14,26,16],[2,12,22,12],[0,2,4,2]],[[4,17,26,14],[2,10,16,8],[0,1,2,1]],[[2,8,12,6],[0,2,4,2]],[[0,1,2,1]]],[[[0,0,1,1],[0,0,1,1]],[[0,2,8,6],[0,3,9,6],[0,1,2,1]],[[1,11,25,15],[2,15,27,14],[1,5,7,3]],[[4,24,40,20],[6,27,37,16],[2,7,8,3]],[[6,26,35,15],[6,21,24,9],[1,3,3,1]],[[4,14,16,6],[2,6,6,2]],[[1,3,3,1]]]],[[[[0,0,2,1],[0,2,4,2],[0,1,2,1]],[[0,6,12,6],[2,11,18,9],[0,3,6,3]],[[4,19,26,13],[4,18,28,14],[0,3,6,3]],[[6,20,26,13],[2,11,18,9],[0,1,2,1]],[[2,8,12,6],[0,2,4,2]],[[0,1,2,1]]],[[[0,0,2,1],[0,2,4,2],[0,1,2,1]],[[0,6,16,7],[2,17,26,11],[2,8,10,4]],[[4,31,49,19],[12,52,63,23],[6,18,18,6]],[[14,62,75,26],[22,71,72,23],[6,16,14,4]],[[18,60,61,19],[16,44,39,11],[2,5,4,1]],[[10,28,25,7],[4,10,8,2]],[[2,5,4,1]]]],[[[[0,0,1],[0,2,2],[1,2,1]],[[0,4,7],[4,15,11],[4,8,4]],[[4,20,19],[14,37,23],[6,12,6]],[[12,37,26],[18,41,23],[4,8,4]],[[13,32,19],[10,21,11],[1,2,1]],[[6,13,7],[2,4,2]],[[1,2,1]]]]]
private theorem h_p2ii_PQ : mul5 (add5 dC1 dV2) (add5 (add5 dC1 dV2) dV3) = p2ii_PQ_lit := rfl
private theorem h_p2ii_PQR : mul5 p2ii_PQ_lit (add5 dC1 dV4) = p2ii_PQR_lit := rfl
private theorem h_p2ii_Bn : add5 (mul5 dV2 (add5 (mul5 dV1 p2ii_PQR_lit) dC1)) (mul5 dV0 (mul5 (add5 dC1 dV2) (mul5 (add5 dC1 dV4) (sub5 p2ii_PQ_lit dC1)))) = p2ii_Bn_lit := rfl
private theorem h_p2ii_Bd : mul5 dV4 (add5 dC1 dV2) = p2ii_Bd_lit := rfl
private theorem h_p2ii_Cn : add5 (mul5 dV0 p2ii_Bd_lit) p2ii_Bn_lit = p2ii_Cn_lit := rfl
private theorem h_p2ii_bn : add5 p2ii_Bd_lit p2ii_Bn_lit = p2ii_bn_lit := rfl
private theorem h_p2ii_An : add5 (mul5 (add5 dV1 dV0) (mul5 p2ii_Bd_lit (add5 dC1 dV2))) p2ii_bn_lit = p2ii_An_lit := rfl
private theorem h_p2ii_Mn : sub5 (mul5 p2ii_Cn_lit (sub5 p2ii_PQR_lit dC1)) (mul5 dV2 (mul5 (add5 (add5 dC1 dV2) dV3) (mul5 (add5 dC1 dV4) p2ii_Bn_lit))) = p2ii_Mn_lit := rfl
private theorem h_p2ii_D2n : add5 (mul5 (add5 (mul5 dV1 (add5 dC1 dV2)) dC1) (mul5 p2ii_Bd_lit (mul5 (add5 (add5 dC1 dV2) dV3) (add5 dC1 dV4)))) p2ii_Cn_lit = p2ii_D2n_lit := rfl
private theorem h_p2ii_Q2 : mul5 (add5 (add5 dC1 dV2) dV3) (add5 (add5 dC1 dV2) dV3) = p2ii_Q2_lit := rfl
private theorem h_p2ii_R2 : mul5 (add5 dC1 dV4) (add5 dC1 dV4) = p2ii_R2_lit := rfl
private theorem h_p2ii_fRa : sub5 (mul5 p2ii_An_lit (mul5 (add5 dC1 dV2) (mul5 p2ii_Q2_lit p2ii_R2_lit))) p2ii_D2n_lit = p2ii_fRa_lit := rfl
private theorem h_p2ii_fLa : mul5 p2ii_An_lit p2ii_D2n_lit = p2ii_fLa_lit := rfl
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
/-- Kernel-verified polynomial positivity certificate for Case 2 Subcase (ii) (`p2ii_diff`). -/
private theorem check_2ii : ok5 p2ii_diff = true := by
  dsimp only [p2ii_diff]
  rw [h_p2ii_PQ, h_p2ii_PQR, h_p2ii_Bn, h_p2ii_Bd, h_p2ii_Cn, h_p2ii_bn, h_p2ii_An, h_p2ii_Mn, h_p2ii_D2n, h_p2ii_Q2, h_p2ii_R2, h_p2ii_fRa, h_p2ii_fLa]
  rfl

/--
**Conjecture 5 of Ladas, Lugo, and Palladino (2012), p. 314**
(also resolving Special Cases #68 (`A = 0`) and #141 (`A > 0`) of Kulenovic-Ladas 2001):

For the second-order rational difference equation
  `z_{n+2} = (α + β * z_{n+1}) / (A + z_{n+1} + C * z_n)`,  `n = 0, 1, ...`,
with `A ≥ 0`, `α > 0`, `β > 0`, `C > 0`, and nonnegative initial conditions `z 0 ≥ 0, z 1 ≥ 0`
such that the denominators `A + z (n + 1) + C * z n` are never zero, every solution converges
to the unique positive equilibrium `L > 0`.
-/
theorem conjecture5_ladas_lugo_palladino_2012
    {R : Type} [F : RealField R] {α β A C : R} {z : Nat → R}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 ≤ A) (hC : 0 < C)
    (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1)
    (hden : ∀ n, A + z (n + 1) + C * z n ≠ 0)
    (hrec : ∀ n, z (n + 2) = (α + β * z (n + 1)) / (A + z (n + 1) + C * z n)) :
    ∃ L : R, 0 < L ∧ ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (z n - L) < ε := by
  -- 1) Construct the unique positive equilibrium zbar > 0
  have h1C : 0 < 1 + C := add_pos' zero_lt_one' hC
  have h2pos : (0 : R) < ofNatR 2 := by
    show (0 : R) < 0 + 1 + 1; rw [zero_add']; exact add_pos' zero_lt_one' zero_lt_one'
  have h4pos : (0 : R) < ofNatR 4 := by
    show (0 : R) < 0 + 1 + 1 + 1 + 1; rw [zero_add']
    exact add_pos' (add_pos' (add_pos' zero_lt_one' zero_lt_one') zero_lt_one') zero_lt_one'
  have h4eq : ofNatR (R := R) 4 = ofNatR 2 * ofNatR 2 := ofNatR_mul 2 2
  let Δ := (β - A) * (β - A) + ofNatR 4 * α * (1 + C)
  have h4αC : 0 < ofNatR 4 * α * (1 + C) := mul_pos' (mul_pos' h4pos hα) h1C
  have hΔ_gt : (β - A) * (β - A) < Δ := by
    have h := add_lt_add_left' h4αC ((β - A) * (β - A)); rw [add_zero'] at h; exact h
  have hΔ_pos : 0 < Δ := lt_of_le_of_lt' (sq_nonneg' (β - A)) hΔ_gt
  rcases F.exists_sqrt Δ (le_of_lt' hΔ_pos) with ⟨s, hs_nn, hs_sq⟩
  change 0 ≤ s at hs_nn
  change s * s = Δ at hs_sq
  have hs_pos : 0 < s := by
    cases lt_or_ge' (0 : R) s with
    | inl h => exact h
    | inr hle =>
      have hs0 : s = 0 := le_antisymm' hle hs_nn
      rw [hs0, mul_zero'] at hs_sq
      exact absurd hs_sq (ne_of_lt' hΔ_pos)
  have hnum_pos : 0 < (β - A) + s := by
    cases F.le_total (0 : R) (β - A) with
    | inl hnn => exact add_pos_of_nonneg_of_pos' hnn hs_pos
    | inr hnp =>
      have hAb : 0 ≤ A - β := by
        have h := neg_le_neg' hnp; rw [neg_zero'] at h
        have hid : -(β - A) = A - β := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
        rw [hid] at h; exact h
      have hAb_lt_s : A - β < s := by
        cases lt_or_ge' (A - β) s with
        | inl h => exact h
        | inr hge =>
          have hsq : s * s ≤ (A - β) * (A - β) :=
            le_trans' (mul_le_mul_of_nonneg_right' hge hs_nn) (mul_le_mul_of_nonneg_left' hge hAb)
          have hAb_sq : (A - β) * (A - β) = (β - A) * (β - A) := by
            have hid : A - β = -(β - A) := by rw [sub_def', sub_def', neg_add', neg_neg', add_comm']
            rw [hid, neg_mul', mul_neg', neg_neg']
          rw [hs_sq, hAb_sq] at hsq
          exact absurd hsq (not_le_of_lt' hΔ_gt)
      have h1 := add_lt_add_left' hAb_lt_s (β - A)
      have hL : (β - A) + (A - β) = 0 := by
        rw [sub_def', sub_def', add_assoc' β (-A) (A + -β), ← add_assoc' (-A) A (-β),
            add_left_neg', zero_add', add_right_neg']
      rw [hL] at h1; exact h1
  let zbar := ((β - A) + s) / (ofNatR 2 * (1 + C))
  have h2C_pos : 0 < ofNatR 2 * (1 + C) := mul_pos' h2pos h1C
  have hzbar_pos : 0 < zbar := div_pos' hnum_pos h2C_pos
  have hzbar_ne : zbar ≠ 0 := ne_of_gt' hzbar_pos
  have hzbar_sq_pos : 0 < zbar * zbar := mul_pos' hzbar_pos hzbar_pos
  have hzbar_sq_ne : zbar * zbar ≠ 0 := ne_of_gt' hzbar_sq_pos
  -- Equilibrium equation: α + β * zbar = (A + zbar + C * zbar) * zbar
  have heq_zbar : α + β * zbar = A * zbar + zbar * zbar + C * (zbar * zbar) := by
    have h2z : ofNatR 2 * (1 + C) * zbar = (β - A) + s := by
      rw [mul_comm' (ofNatR 2 * (1 + C)) zbar]; exact div_mul_cancel' (ne_of_gt' h2C_pos)
    have hquad_scaled : ofNatR 4 * (1 + C) * (A * zbar + zbar * zbar + C * (zbar * zbar) - (α + β * zbar)) = 0 := by
      have hL : ofNatR 4 * (1 + C) * (A * zbar + zbar * zbar + C * (zbar * zbar) - (α + β * zbar)) =
          (ofNatR 2 * (1 + C) * zbar) * (ofNatR 2 * (1 + C) * zbar) -
          ofNatR 2 * (β - A) * (ofNatR 2 * (1 + C) * zbar) - ofNatR 4 * α * (1 + C) := by
        have h2eq : ofNatR (R := R) 2 = 1 + 1 := by show (0 : R) + 1 + 1 = 1 + 1; rw [zero_add']
        rw [h4eq, h2eq]
        let pL := sMul (sMul (sMul pC2 pC2) (sAdd pC1 pV3))
          (sSub (sAdd (sAdd (sMul pV2 pV4) (sMul pV4 pV4)) (sMul pV3 (sMul pV4 pV4)))
            (sAdd pV0 (sMul pV1 pV4)))
        let t := sMul (sMul pC2 (sAdd pC1 pV3)) pV4
        let pR := sSub (sSub (sMul t t) (sMul (sMul pC2 (sSub pV1 pV2)) t))
          (sMul (sMul (sMul pC2 pC2) pV0) (sAdd pC1 pV3))
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := α) (x1 := β) (x2 := A) (x3 := C) (x4 := zbar) hchk
        simp only [pL, pR, t, eval_sAdd, eval_sSub, eval_sMul, eval_pC1, eval_pC2,
          eval_pV0, eval_pV1, eval_pV2, eval_pV3, eval_pV4] at hev
        exact hev
      rw [hL, h2z]
      have hid : ((β - A) + s) * ((β - A) + s) - ofNatR 2 * (β - A) * ((β - A) + s) =
          s * s - (β - A) * (β - A) := by
        have h2eq : ofNatR (R := R) 2 = 1 + 1 := by show (0 : R) + 1 + 1 = 1 + 1; rw [zero_add']
        rw [h2eq]
        let pL := sSub (sMul (sAdd pV0 pV1) (sAdd pV0 pV1)) (sMul (sMul pC2 pV0) (sAdd pV0 pV1))
        let pR := sSub (sMul pV1 pV1) (sMul pV0 pV0)
        have hchk : sSub pL pR = [] := rfl
        have hev := eval_eq_of_sSub_nil (R := R) (x0 := β - A) (x1 := s) (x2 := 0) (x3 := 0) (x4 := 0) hchk
        simp only [pL, pR, eval_sAdd, eval_sSub, eval_sMul, eval_pC2, eval_pV0, eval_pV1] at hev
        exact hev
      rw [hid, hs_sq]
      show ((β - A) * (β - A) + ofNatR 4 * α * (1 + C)) - (β - A) * (β - A) - ofNatR 4 * α * (1 + C) = 0
      rw [sub_def', sub_def', add_comm' ((β - A) * (β - A)) (ofNatR 4 * α * (1 + C)),
          add_assoc' (ofNatR 4 * α * (1 + C)), add_right_neg', add_zero', add_right_neg']
    have h4C_ne : ofNatR 4 * (1 + C) ≠ 0 := ne_of_gt' (mul_pos' h4pos h1C)
    have hzero : A * zbar + zbar * zbar + C * (zbar * zbar) - (α + β * zbar) = 0 := by
      have h1 := congrArg (F.inv (ofNatR 4 * (1 + C)) * ·) hquad_scaled
      change F.inv (ofNatR 4 * (1 + C)) * (ofNatR 4 * (1 + C) * _) = F.inv (ofNatR 4 * (1 + C)) * 0 at h1
      rw [← mul_assoc', inv_mul_cancel' h4C_ne, one_mul', mul_zero'] at h1; exact h1
    have h1 := congrArg (· + (α + β * zbar)) hzero
    change (A * zbar + zbar * zbar + C * (zbar * zbar) - (α + β * zbar)) + (α + β * zbar) =
      0 + (α + β * zbar) at h1
    rw [sub_def', add_assoc', add_left_neg', add_zero', zero_add'] at h1
    exact h1.symm
  -- 2) Normalized parameters a, b, c, d with a + b = d + 1 + c
  let a := α / (zbar * zbar)
  let b := β / zbar
  let c := C
  let d := A / zbar
  have ha : 0 < a := div_pos' hα hzbar_sq_pos
  have hb : 0 < b := div_pos' hβ hzbar_pos
  have hc : 0 < c := hC
  have hd : 0 ≤ d := div_nonneg' hA hzbar_pos
  have heq : a + b = d + 1 + c := by
    have hmul : (a + b) * (zbar * zbar) = (d + 1 + c) * (zbar * zbar) := by
      rw [right_distrib' a b (zbar * zbar), right_distrib' (d + 1) c (zbar * zbar),
          right_distrib' d 1 (zbar * zbar), one_mul']
      have ha' : a * (zbar * zbar) = α := div_mul_cancel' hzbar_sq_ne
      have hb' : b * (zbar * zbar) = β * zbar := by
        rw [← mul_assoc' b zbar zbar, div_mul_cancel' hzbar_ne]
      have hd' : d * (zbar * zbar) = A * zbar := by
        rw [← mul_assoc' d zbar zbar, div_mul_cancel' hzbar_ne]
      rw [ha', hb', hd']; exact heq_zbar
    have h1 := congrArg (· * F.inv (zbar * zbar)) hmul
    change ((a + b) * (zbar * zbar)) * F.inv (zbar * zbar) =
      ((d + 1 + c) * (zbar * zbar)) * F.inv (zbar * zbar) at h1
    rw [mul_assoc', mul_inv_cancel' hzbar_sq_ne, mul_one',
        mul_assoc', mul_inv_cancel' hzbar_sq_ne, mul_one'] at h1
    exact h1
  -- 3) Every term z n ≥ 0, and z (n + 2) > 0
  have hz_pair : ∀ n, 0 ≤ z n ∧ 0 ≤ z (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨hz0, hz1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec k]
      have hD_nn : 0 ≤ A + z (k + 1) + C * z k :=
        add_nonneg' (add_nonneg' hA ih.2) (mul_nonneg' (le_of_lt' hC) ih.1)
      have hD_pos : 0 < A + z (k + 1) + C * z k := by
        cases lt_or_ge' (0 : R) (A + z (k + 1) + C * z k) with
        | inl h => exact h
        | inr hle => exact absurd (le_antisymm' hle hD_nn) (hden k)
      have hN_pos : 0 < α + β * z (k + 1) :=
        add_pos_of_pos_of_nonneg' hα (mul_nonneg' (le_of_lt' hβ) ih.2)
      exact le_of_lt' (div_pos' hN_pos hD_pos)
  have hz_pos_shift : ∀ n, 0 < z (n + 2) := by
    intro n
    rw [hrec n]
    have hD_nn : 0 ≤ A + z (n + 1) + C * z n :=
      add_nonneg' (add_nonneg' hA (hz_pair n).2) (mul_nonneg' (le_of_lt' hC) (hz_pair n).1)
    have hD_pos : 0 < A + z (n + 1) + C * z n := by
      cases lt_or_ge' (0 : R) (A + z (n + 1) + C * z n) with
      | inl h => exact h
      | inr hle => exact absurd (le_antisymm' hle hD_nn) (hden n)
    have hN_pos : 0 < α + β * z (n + 1) :=
      add_pos_of_pos_of_nonneg' hα (mul_nonneg' (le_of_lt' hβ) (hz_pair n).2)
    exact div_pos' hN_pos hD_pos
  -- 4) Shifted normalized sequence u n := z (n + 2) / zbar
  let u : Nat → R := fun n => z (n + 2) / zbar
  have hu0 : 0 < u 0 := div_pos' (hz_pos_shift 0) hzbar_pos
  have hu1 : 0 < u 1 := div_pos' (hz_pos_shift 1) hzbar_pos
  have hrec_u : ∀ n, u (n + 2) = uStep a b c d (u (n + 1)) (u n) := by
    intro n
    show z (n + 4) / zbar = (a + b * (z (n + 3) / zbar)) / (d + z (n + 3) / zbar + c * (z (n + 2) / zbar))
    rw [hrec (n + 2)]
    have hD_pos : 0 < A + z (n + 3) + C * z (n + 2) :=
      add_pos' (add_pos_of_nonneg_of_pos' hA (hz_pos_shift (n + 1))) (mul_pos' hC (hz_pos_shift n))
    have hD_ne : A + z (n + 3) + C * z (n + 2) ≠ 0 := ne_of_gt' hD_pos
    have hDu_eq : d + z (n + 3) / zbar + c * (z (n + 2) / zbar) = (A + z (n + 3) + C * z (n + 2)) / zbar := by
      change A * F.inv zbar + z (n + 3) * F.inv zbar + C * (z (n + 2) * F.inv zbar) =
        (A + z (n + 3) + C * z (n + 2)) * F.inv zbar
      rw [← mul_assoc' C (z (n + 2)) (F.inv zbar), right_distrib', right_distrib']
    have hNu_eq : a + b * (z (n + 3) / zbar) = (α + β * z (n + 3)) / (zbar * zbar) := by
      have hb_mul : b * (z (n + 3) / zbar) = (β * z (n + 3)) / (zbar * zbar) :=
        div_mul_div' β zbar (z (n + 3)) zbar hzbar_ne hzbar_ne
      rw [hb_mul]
      change α * F.inv (zbar * zbar) + (β * z (n + 3)) * F.inv (zbar * zbar) =
        (α + β * z (n + 3)) * F.inv (zbar * zbar)
      rw [← right_distrib']
    rw [hNu_eq, hDu_eq]
    have hDuz_pos : 0 < (A + z (n + 3) + C * z (n + 2)) / zbar := div_pos' hD_pos hzbar_pos
    have hDuz_ne : (A + z (n + 3) + C * z (n + 2)) / zbar ≠ 0 := ne_of_gt' hDuz_pos
    -- Cross-multiply by ((A + z (n+3) + C * z (n+2)) / zbar)
    have hcross : (α + β * z (n + 3)) / (A + z (n + 3) + C * z (n + 2)) / zbar *
        ((A + z (n + 3) + C * z (n + 2)) / zbar) = (α + β * z (n + 3)) / (zbar * zbar) := by
      rw [div_mul_div' _ zbar _ zbar hzbar_ne hzbar_ne, div_mul_cancel' hD_ne]
    have h1 := congrArg (· * F.inv ((A + z (n + 3) + C * z (n + 2)) / zbar)) hcross
    change ((α + β * z (n + 3)) / (A + z (n + 3) + C * z (n + 2)) / zbar *
      ((A + z (n + 3) + C * z (n + 2)) / zbar)) * F.inv ((A + z (n + 3) + C * z (n + 2)) / zbar) =
      (α + β * z (n + 3)) / (zbar * zbar) / ((A + z (n + 3) + C * z (n + 2)) / zbar) at h1
    rw [mul_assoc', mul_inv_cancel' hDuz_ne, mul_one'] at h1
    exact h1
  -- 5) Exhaustive 3-way split on normalized parameters (a, b, c, d)
  have hu_conv : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (u n - 1) < ε := by
    cases F.le_total b (d + 1) with
    | inl hbd => exact case1_converges ha hb hc hd heq hbd hu0 hu1 hrec_u
    | inr hdb =>
      by_cases hbd : b ≤ d + 1
      · exact case1_converges ha hb hc hd heq hbd hu0 hu1 hrec_u
      · have hdb_lt : d + 1 < b := (F.lt_iff_le_not_le (d + 1) b).mpr ⟨hdb, hbd⟩
        have h1b : 1 < b := lt_of_le_of_lt' (by
          have h := add_le_add_right' hd (1 : R); rw [zero_add'] at h; exact h) hdb_lt
        cases F.le_total a d with
        | inl had => exact case3_converges check_3up check_3dn ha hb hc hd heq had hu0 hu1 hrec_u
        | inr hda =>
          by_cases had : a ≤ d
          · exact case3_converges check_3up check_3dn ha hb hc hd heq had hu0 hu1 hrec_u
          · have hda_lt : d < a := (F.lt_iff_le_not_le d a).mpr ⟨hda, had⟩
            exact case2_converges check_2ii ha hb hc hd heq h1b hda_lt hu0 hu1 hrec_u
  -- 6) Unscale convergence of u n -> 1 to z n -> zbar
  refine ⟨zbar, hzbar_pos, ?_⟩
  intro ε hε
  rcases hu_conv (ε / zbar) (div_pos' hε hzbar_pos) with ⟨N, hN⟩
  refine ⟨N + 2, ?_⟩
  intro n hn
  have hn_eq : n = (n - 2) + 2 := by omega
  have hle : N ≤ n - 2 := by omega
  have hu_lt : absR (u (n - 2) - 1) < ε / zbar := hN (n - 2) hle
  have hmul := mul_lt_mul_of_pos_right' hu_lt hzbar_pos
  rw [div_mul_cancel' hzbar_ne] at hmul
  have habs_eq : absR (u (n - 2) - 1) * zbar = absR (z n - zbar) := by
    have h1 : absR (u (n - 2) - 1) * zbar = absR (u (n - 2) - 1) * absR zbar := by
      rw [absR_of_nonneg (le_of_lt' hzbar_pos)]
    rw [h1, ← absR_mul, sub_mul', one_mul']
    have hu_mul : u (n - 2) * zbar = z n := by
      show z ((n - 2) + 2) / zbar * zbar = z n
      rw [div_mul_cancel' hzbar_ne, ← hn_eq]
    rw [hu_mul]
  rw [habs_eq] at hmul; exact hmul

end MainTheorem

end Conjecture5

#print axioms Conjecture5.conjecture5_ladas_lugo_palladino_2012

