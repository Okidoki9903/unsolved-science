/-!
# Resolution of Open Problems in the Theory of Fuzzy Metric Spaces
(Savchenko & Zarichnyi, *Matematychni Studii* 43(1) (2015), 110–112, DOI: 10.15330/ms.43.1.110-112)

Strictly disjoint from Question 1 (Nonseparability of fuzzy Gromov–Hausdorff spaces, PR #2364),
this file formally resolves TWO open problems from Savchenko & Zarichnyi (2015) for EVERY
continuous t-norm `*`:

1. **Question 2 (Affirmative):** The space of finite fuzzy metric spaces is dense in `CFM`
   (both topologically and sequentially), and the same holds for the subclass of stationary
   fuzzy metric spaces.
2. **Completability Conjecture (Disproved):** `CFM` is NOT completable — in fact, `CFM`
   (even restricted to 1-point and 2-point fuzzy metric spaces) has NO `M_GH`-preserving
   embedding into ANY complete George–Veeramani fuzzy metric space.

All foundations — including rational arithmetic `Q` and the complete ordered real line `Real`
constructed via Dedekind cuts — are built from scratch in pure `Init`-only Lean 4 (`v4.36.0`)
with zero external imports, zero custom axioms, and complete proofs.
-/

namespace FuzzyGH

/-! ## Section 1: Concrete Rationals `Q` -/

/-- Unreduced rational numbers `num / den` with `den > 0`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def denInt (q : Q) : Int := (q.den : Int)

theorem denInt_pos (q : Q) : (0 : Int) < q.denInt := by
  unfold denInt; have := q.den_pos; omega

def le (a b : Q) : Prop := a.num * b.denInt ≤ b.num * a.denInt
def lt (a b : Q) : Prop := a.num * b.denInt < b.num * a.denInt
def eqv (a b : Q) : Prop := a.num * b.denInt = b.num * a.denInt

instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

def ofInt (n : Int) : Q := ⟨n, 1, Nat.one_pos⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.one_pos⟩
def mkFrac (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, d, hd⟩

instance : OfNat Q 0 := ⟨ofNat 0⟩
instance : OfNat Q 1 := ⟨ofNat 1⟩
instance : OfNat Q 2 := ⟨ofNat 2⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.denInt + b.num * a.denInt, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩

def invPos (a : Q) (ha : (0 : Q) < a) : Q :=
  ⟨a.denInt, a.num.toNat, by
    have h : (0 : Int) * a.denInt < a.num * (1 : Int) := ha
    omega⟩

theorem invPos_denInt (a : Q) (ha : (0 : Q) < a) : (invPos a ha).denInt = a.num := by
  have h : (0 : Int) * a.denInt < a.num * (1 : Int) := ha
  change (a.num.toNat : Int) = a.num
  omega

def divPos (a b : Q) (hb : (0 : Q) < b) : Q := a * invPos b hb

def half : Q := mkFrac 1 2 (by omega)

theorem half_pos : (0 : Q) < half := by
  show (0 : Int) * (2 : Int) < (1 : Int) * (1 : Int); omega

theorem le_refl (a : Q) : a ≤ a := Int.le_refl _
theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := Int.le_of_lt h
theorem not_le_of_lt {a b : Q} (h : a < b) : ¬ b ≤ a := Int.not_le.mpr h
theorem not_lt_of_le {a b : Q} (h : a ≤ b) : ¬ b < a := Int.not_lt.mpr h
theorem lt_of_not_le {a b : Q} (h : ¬ b ≤ a) : a < b := Int.lt_of_not_ge h
theorem le_of_not_lt {a b : Q} (h : ¬ b < a) : a ≤ b := Int.le_of_not_gt h
theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := Int.le_total _ _
theorem lt_irrefl (a : Q) : ¬ a < a := Int.lt_irrefl _

private theorem int_mul_pos_cancel_right {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  cases Int.le_total x y with
  | inl hxy => exact hxy
  | inr hyx =>
    by_cases heq : y = x
    · omega
    · have hlt : y < x := by omega
      have : y * c < x * c := Int.mul_lt_mul_of_pos_right hlt hc
      omega

private theorem int_mul_pos_cancel_right_lt {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  cases Int.le_total y x with
  | inl hyx =>
    have : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right hyx (Int.le_of_lt hc)
    omega
  | inr hxy =>
    by_cases heq : x = y
    · subst heq; omega
    · omega

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have h1' : a.num * c.denInt * b.denInt ≤ b.num * a.denInt * c.denInt := by
    have := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.denInt_pos)
    have hl : a.num * b.denInt * c.denInt = a.num * c.denInt * b.denInt := by grind
    rwa [hl] at this
  have h2' : b.num * a.denInt * c.denInt ≤ c.num * a.denInt * b.denInt := by
    have := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.denInt_pos)
    have hl : b.num * c.denInt * a.denInt = b.num * a.denInt * c.denInt := by grind
    have hr : c.num * b.denInt * a.denInt = c.num * a.denInt * b.denInt := by grind
    rwa [hl, hr] at this
  exact int_mul_pos_cancel_right b.denInt_pos (Int.le_trans h1' h2')

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have h1' : a.num * c.denInt * b.denInt ≤ b.num * a.denInt * c.denInt := by
    have := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.denInt_pos)
    have hl : a.num * b.denInt * c.denInt = a.num * c.denInt * b.denInt := by grind
    rwa [hl] at this
  have h2' : b.num * a.denInt * c.denInt < c.num * a.denInt * b.denInt := by
    have := Int.mul_lt_mul_of_pos_right h2 a.denInt_pos
    have hl : b.num * c.denInt * a.denInt = b.num * a.denInt * c.denInt := by grind
    have hr : c.num * b.denInt * a.denInt = c.num * a.denInt * b.denInt := by grind
    rwa [hl, hr] at this
  exact int_mul_pos_cancel_right_lt b.denInt_pos (Int.lt_of_le_of_lt h1' h2')

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have h1' : a.num * c.denInt * b.denInt < b.num * a.denInt * c.denInt := by
    have := Int.mul_lt_mul_of_pos_right h1 c.denInt_pos
    have hl : a.num * b.denInt * c.denInt = a.num * c.denInt * b.denInt := by grind
    rwa [hl] at this
  have h2' : b.num * a.denInt * c.denInt ≤ c.num * a.denInt * b.denInt := by
    have := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.denInt_pos)
    have hl : b.num * c.denInt * a.denInt = b.num * a.denInt * c.denInt := by grind
    have hr : c.num * b.denInt * a.denInt = c.num * a.denInt * b.denInt := by grind
    rwa [hl, hr] at this
  exact int_mul_pos_cancel_right_lt b.denInt_pos (Int.lt_of_lt_of_le h1' h2')

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem eqv_iff_le_and_le {a b : Q} : eqv a b ↔ a ≤ b ∧ b ≤ a :=
  ⟨fun h => ⟨Int.le_of_eq h, Int.le_of_eq h.symm⟩, fun ⟨h1, h2⟩ => Int.le_antisymm h1 h2⟩

theorem eqv_refl (a : Q) : eqv a a := rfl
theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm
theorem eqv_trans {a b c : Q} (h1 : eqv a b) (h2 : eqv b c) : eqv a c :=
  eqv_iff_le_and_le.mpr
    ⟨le_trans (eqv_iff_le_and_le.mp h1).1 (eqv_iff_le_and_le.mp h2).1,
     le_trans (eqv_iff_le_and_le.mp h2).2 (eqv_iff_le_and_le.mp h1).2⟩

theorem denInt_mul (a b : Q) : (a * b).denInt = a.denInt * b.denInt := Int.natCast_mul a.den b.den
theorem denInt_add (a b : Q) : (a + b).denInt = a.denInt * b.denInt := Int.natCast_mul a.den b.den
theorem denInt_sub (a b : Q) : (a - b).denInt = a.denInt * b.denInt := Int.natCast_mul a.den b.den

theorem add_comm_eqv (a b : Q) : eqv (a + b) (b + a) := by
  show (a.num * b.denInt + b.num * a.denInt) * (b + a).denInt =
       (b.num * a.denInt + a.num * b.denInt) * (a + b).denInt
  rw [denInt_add, denInt_add]; grind

theorem add_assoc_eqv (a b c : Q) : eqv ((a + b) + c) (a + (b + c)) := by
  show ((a.num * b.denInt + b.num * a.denInt) * c.denInt + c.num * (a + b).denInt) * (a + (b + c)).denInt =
       (a.num * (b + c).denInt + (b.num * c.denInt + c.num * b.denInt) * a.denInt) * ((a + b) + c).denInt
  rw [denInt_add, denInt_add, denInt_add, denInt_add, denInt_add]; grind

theorem add_zero_eqv (a : Q) : eqv (a + 0) a := by
  show (a.num * (1 : Int) + 0 * a.denInt) * a.denInt = a.num * (a + 0).denInt
  rw [denInt_add]; change (a.num * 1 + 0 * a.denInt) * a.denInt = a.num * (a.denInt * 1); grind

theorem add_neg_eqv (a : Q) : eqv (a + (-a)) 0 := by
  show (a.num * a.denInt + (-a.num) * a.denInt) * (1 : Int) = 0 * (a + (-a)).denInt; grind

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  show (a.num * c.denInt + c.num * a.denInt) * (b + d).denInt ≤
       (b.num * d.denInt + d.num * b.denInt) * (a + c).denInt
  rw [denInt_add, denInt_add, Int.add_mul, Int.add_mul]
  have hp1 : a.num * c.denInt * (b.denInt * d.denInt) ≤ b.num * d.denInt * (a.denInt * c.denInt) := by
    have := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos c.denInt_pos d.denInt_pos))
    have hl : a.num * b.denInt * (c.denInt * d.denInt) = a.num * c.denInt * (b.denInt * d.denInt) := by grind
    have hr : b.num * a.denInt * (c.denInt * d.denInt) = b.num * d.denInt * (a.denInt * c.denInt) := by grind
    rwa [hl, hr] at this
  have hp2 : c.num * a.denInt * (b.denInt * d.denInt) ≤ d.num * b.denInt * (a.denInt * c.denInt) := by
    have := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos a.denInt_pos b.denInt_pos))
    have hl : c.num * d.denInt * (a.denInt * b.denInt) = c.num * a.denInt * (b.denInt * d.denInt) := by grind
    have hr : d.num * c.denInt * (a.denInt * b.denInt) = d.num * b.denInt * (a.denInt * c.denInt) := by grind
    rwa [hl, hr] at this
  exact Int.add_le_add hp1 hp2

theorem add_lt_add_right {a b : Q} (c : Q) (h : a < b) : a + c < b + c := by
  show (a.num * c.denInt + c.num * a.denInt) * (b + c).denInt <
       (b.num * c.denInt + c.num * b.denInt) * (a + c).denInt
  rw [denInt_add, denInt_add, Int.add_mul, Int.add_mul]
  have hp1 : a.num * c.denInt * (b.denInt * c.denInt) < b.num * c.denInt * (a.denInt * c.denInt) := by
    have := Int.mul_lt_mul_of_pos_right h (Int.mul_pos c.denInt_pos c.denInt_pos)
    have hl : a.num * b.denInt * (c.denInt * c.denInt) = a.num * c.denInt * (b.denInt * c.denInt) := by grind
    have hr : b.num * a.denInt * (c.denInt * c.denInt) = b.num * c.denInt * (a.denInt * c.denInt) := by grind
    rwa [hl, hr] at this
  have hp2 : c.num * a.denInt * (b.denInt * c.denInt) = c.num * b.denInt * (a.denInt * c.denInt) := by grind
  rw [hp2]
  exact Int.add_lt_add_right hp1 _

theorem add_lt_add_left {a b : Q} (c : Q) (h : a < b) : c + a < c + b :=
  lt_of_le_of_lt (eqv_iff_le_and_le.mp (add_comm_eqv c a)).1
    (lt_of_lt_of_le (add_lt_add_right c h) (eqv_iff_le_and_le.mp (add_comm_eqv b c)).1)

theorem neg_lt_neg {a b : Q} (h : a < b) : -b < -a := by
  show (-b.num) * a.denInt < (-a.num) * b.denInt
  rw [Int.neg_mul, Int.neg_mul]; exact Int.neg_lt_neg h

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  show (-b.num) * a.denInt ≤ (-a.num) * b.denInt
  rw [Int.neg_mul, Int.neg_mul]; exact Int.neg_le_neg h

theorem neg_neg (a : Q) : -(-a) = a := by
  cases a with | mk n d hd =>
    show Q.mk (-(-n)) d hd = Q.mk n d hd
    rw [Int.neg_neg]

theorem mul_pos_lt_mul_left {c a b : Q} (hc : (0 : Q) < c) (h : a < b) : c * a < c * b := by
  have hcnum : 0 < c.num := by have : (0 : Int) * c.denInt < c.num * (1 : Int) := hc; omega
  show (c.num * a.num) * (c * b).denInt < (c.num * b.num) * (c * a).denInt
  rw [denInt_mul, denInt_mul]
  have h1 := Int.mul_lt_mul_of_pos_left h (Int.mul_pos hcnum c.denInt_pos)
  have hl : c.num * c.denInt * (a.num * b.denInt) = c.num * a.num * (c.denInt * b.denInt) := by grind
  have hr : c.num * c.denInt * (b.num * a.denInt) = c.num * b.num * (c.denInt * a.denInt) := by grind
  rwa [hl, hr] at h1

theorem mul_pos_le_mul_left {c a b : Q} (hc : (0 : Q) < c) (h : a ≤ b) : c * a ≤ c * b := by
  have hcnum : 0 < c.num := by have : (0 : Int) * c.denInt < c.num * (1 : Int) := hc; omega
  show (c.num * a.num) * (c * b).denInt ≤ (c.num * b.num) * (c * a).denInt
  rw [denInt_mul, denInt_mul]
  have h1 := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (Int.mul_pos hcnum c.denInt_pos))
  have hl : c.num * c.denInt * (a.num * b.denInt) = c.num * a.num * (c.denInt * b.denInt) := by grind
  have hr : c.num * c.denInt * (b.num * a.denInt) = c.num * b.num * (c.denInt * a.denInt) := by grind
  rwa [hl, hr] at h1

theorem mul_comm_eqv (a b : Q) : eqv (a * b) (b * a) := by
  show (a.num * b.num) * (b * a).denInt = (b.num * a.num) * (a * b).denInt
  rw [denInt_mul, denInt_mul]; grind

theorem mul_pos_lt_mul_right {c a b : Q} (hc : (0 : Q) < c) (h : a < b) : a * c < b * c :=
  lt_of_le_of_lt (eqv_iff_le_and_le.mp (mul_comm_eqv a c)).1
    (lt_of_lt_of_le (mul_pos_lt_mul_left hc h) (eqv_iff_le_and_le.mp (mul_comm_eqv c b)).1)

theorem mul_pos_le_mul_right {c a b : Q} (hc : (0 : Q) < c) (h : a ≤ b) : a * c ≤ b * c :=
  le_trans (eqv_iff_le_and_le.mp (mul_comm_eqv a c)).1
    (le_trans (mul_pos_le_mul_left hc h) (eqv_iff_le_and_le.mp (mul_comm_eqv c b)).1)

theorem invPos_pos (c : Q) (hc : (0 : Q) < c) : (0 : Q) < invPos c hc := by
  show (0 : Int) * (invPos c hc).denInt < c.denInt * (1 : Int)
  have := c.denInt_pos; omega

theorem mul_divPos_cancel (c : Q) (hc : (0 : Q) < c) (a : Q) :
    eqv (divPos (c * a) c hc) a := by
  show ((c.num * a.num) * c.denInt) * a.denInt = a.num * ((c * a).denInt * (invPos c hc).denInt)
  rw [denInt_mul, invPos_denInt c hc]; grind

theorem mul_divPos_left_cancel (c : Q) (hc : (0 : Q) < c) (a : Q) :
    eqv (c * divPos a c hc) a := by
  show (c.num * (a.num * c.denInt)) * a.denInt = a.num * (c.denInt * (a.denInt * (invPos c hc).denInt))
  rw [invPos_denInt c hc]; grind

theorem divPos_add_eqv (c : Q) (hc : (0 : Q) < c) (a b : Q) :
    eqv (divPos (a + b) c hc) (divPos a c hc + divPos b c hc) := by
  unfold divPos
  show ((a.num * b.denInt + b.num * a.denInt) * c.denInt) * (a * invPos c hc + b * invPos c hc).denInt =
       ((a.num * c.denInt) * (b * invPos c hc).denInt + (b.num * c.denInt) * (a * invPos c hc).denInt) *
        ((a + b) * invPos c hc).denInt
  rw [denInt_add, denInt_mul, denInt_mul, denInt_mul, denInt_add]; grind

theorem dense {a b : Q} (h : a < b) : ∃ m : Q, a < m ∧ m < b := by
  refine ⟨half * (a + b), ?_, ?_⟩
  · show a.num * (half * (a + b)).denInt < (1 * (a.num * b.denInt + b.num * a.denInt)) * a.denInt
    rw [denInt_mul, denInt_add]
    have h2 : half.denInt = 2 := rfl
    rw [h2]
    have h1 := Int.mul_lt_mul_of_pos_right h a.denInt_pos
    grind
  · show (1 * (a.num * b.denInt + b.num * a.denInt)) * b.denInt < b.num * (half * (a + b)).denInt
    rw [denInt_mul, denInt_add]
    have h2 : half.denInt = 2 := rfl
    rw [h2]
    have h1 := Int.mul_lt_mul_of_pos_right h b.denInt_pos
    grind

theorem archimedean (r : Q) (hr : (0 : Q) < r) :
    ∃ n : Nat, ∃ hn : 0 < n, mkFrac 1 n hn < r := by
  have hnum : 0 < r.num := by have : (0 : Int) * r.denInt < r.num * (1 : Int) := hr; omega
  refine ⟨r.den + 1, Nat.succ_pos _, ?_⟩
  show (1 : Int) * r.denInt < r.num * ((r.den + 1 : Nat) : Int)
  have h2 : (1 : Int) * ((r.den + 1 : Nat) : Int) ≤ r.num * ((r.den + 1 : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  change (1 : Int) * (r.den : Int) < r.num * ((r.den + 1 : Nat) : Int)
  omega

theorem sub_pos_iff {a b : Q} : (0 : Q) < b - a ↔ a < b := by
  change (0 : Int) * (b + (-a)).denInt < (b.num * a.denInt + (-a.num) * b.denInt) * (1 : Int) ↔
         a.num * b.denInt < b.num * a.denInt
  grind

end Q

/-! ## Section 2: Concrete Dedekind-Cut Real Numbers -/

/-- Concrete real numbers constructed as Dedekind cuts of `Q`. -/
structure Real where
  cut : Q → Prop
  downward : ∀ {q₁ q₂ : Q}, q₁ ≤ q₂ → cut q₂ → cut q₁
  nonempty : ∃ q : Q, cut q
  bounded : ∃ q : Q, ¬ cut q
  no_max : ∀ {q : Q}, cut q → ∃ q' : Q, q < q' ∧ cut q'

namespace Real

theorem ext {x y : Real} (h : ∀ q, x.cut q ↔ y.cut q) : x = y := by
  cases x; cases y; simp only [mk.injEq]; funext q; exact propext (h q)

def le (x y : Real) : Prop := ∀ q, x.cut q → y.cut q
def lt (x y : Real) : Prop := ∃ q, y.cut q ∧ ¬ x.cut q

instance : LE Real := ⟨Real.le⟩
instance : LT Real := ⟨Real.lt⟩

theorem le_refl (x : Real) : x ≤ x := fun _ h => h
theorem le_trans {x y z : Real} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := fun q h => h2 q (h1 q h)
theorem le_antisymm {x y : Real} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  ext (fun q => ⟨h1 q, h2 q⟩)

theorem lt_iff_le_not_le {x y : Real} : x < y ↔ x ≤ y ∧ ¬ y ≤ x := by
  constructor
  · rintro ⟨q, hy, hnx⟩
    refine ⟨?_, fun hyx => hnx (hyx q hy)⟩
    intro r hr
    rcases Q.le_total r q with hrq | hqr
    · exact y.downward hrq hy
    · exact False.elim (hnx (x.downward hqr hr))
  · rintro ⟨_, hnyx⟩
    exact Classical.byContradiction fun hall =>
      hnyx fun q hq => Classical.byContradiction fun hnx => hall ⟨q, hq, hnx⟩

theorem le_of_lt {x y : Real} (h : x < y) : x ≤ y := (lt_iff_le_not_le.mp h).1
theorem not_le_of_lt {x y : Real} (h : x < y) : ¬ y ≤ x := (lt_iff_le_not_le.mp h).2
theorem not_lt_of_le {x y : Real} (h : x ≤ y) : ¬ y < x := fun hlt => not_le_of_lt hlt h
theorem lt_of_not_le {x y : Real} (h : ¬ y ≤ x) : x < y :=
  Classical.byContradiction fun hall =>
    h fun q hq => Classical.byContradiction fun hnx => hall ⟨q, hq, hnx⟩
theorem le_of_not_lt {x y : Real} (h : ¬ y < x) : x ≤ y :=
  Classical.byContradiction fun hnl => h (lt_of_not_le hnl)

theorem le_total (x y : Real) : x ≤ y ∨ y ≤ x := by
  by_cases h : x ≤ y
  · exact Or.inl h
  · exact Or.inr (le_of_lt (lt_of_not_le h))

theorem lt_of_le_of_lt {x y z : Real} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  let ⟨q, hz, hny⟩ := h2; ⟨q, hz, fun hx => hny (h1 q hx)⟩

theorem lt_of_lt_of_le {x y z : Real} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  let ⟨q, hy, hnx⟩ := h1; ⟨q, h2 q hy, hnx⟩

theorem lt_trans {x y z : Real} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem lt_irrefl (x : Real) : ¬ x < x := fun h => not_le_of_lt h (le_refl x)
theorem ne_of_lt {x y : Real} (h : x < y) : x ≠ y := fun heq => lt_irrefl x (heq ▸ h)

/-- Embedding `Q → Real`. -/
def ofQ (r : Q) : Real where
  cut := fun q => q < r
  downward := fun h1 h2 => Q.lt_of_le_of_lt h1 h2
  nonempty := ⟨r - 1, by
    show (r.num * (1 : Int) + (-1) * r.denInt) * r.denInt < r.num * (r + (-1)).denInt
    rw [Q.denInt_add]
    have hr := r.denInt_pos
    have : 0 < r.denInt * r.denInt := Int.mul_pos hr hr
    change (r.num * 1 + -1 * r.denInt) * r.denInt < r.num * (r.denInt * 1)
    grind⟩
  bounded := ⟨r, Q.lt_irrefl r⟩
  no_max := fun h => Q.dense h

instance : OfNat Real 0 := ⟨ofQ 0⟩
instance : OfNat Real 1 := ⟨ofQ 1⟩

theorem ofQ_zero : ofQ 0 = (0 : Real) := rfl
theorem ofQ_one : ofQ 1 = (1 : Real) := rfl

theorem ofQ_le_iff {a b : Q} : ofQ a ≤ ofQ b ↔ a ≤ b := by
  constructor
  · intro h
    exact Classical.byContradiction fun hna =>
      Q.lt_irrefl b (h b (Q.lt_of_not_le hna))
  · intro h q hq
    exact Q.lt_of_lt_of_le hq h

theorem ofQ_lt_iff {a b : Q} : ofQ a < ofQ b ↔ a < b := by
  constructor
  · rintro ⟨q, hqb, hna⟩
    exact Q.lt_of_le_of_lt (Q.le_of_not_lt hna) hqb
  · intro h
    exact ⟨a, h, Q.lt_irrefl a⟩

theorem ofQ_eq_of_eqv {a b : Q} (h : Q.eqv a b) : ofQ a = ofQ b :=
  le_antisymm (ofQ_le_iff.mpr (Q.eqv_iff_le_and_le.mp h).1)
              (ofQ_le_iff.mpr (Q.eqv_iff_le_and_le.mp h).2)

theorem cut_iff_ofQ_lt {x : Real} {q : Q} : x.cut q ↔ ofQ q < x := by
  constructor
  · intro hq; exact ⟨q, hq, Q.lt_irrefl q⟩
  · rintro ⟨r, hxr, hnr⟩
    exact x.downward (Q.le_of_not_lt hnr) hxr

theorem exists_Q_between {x y : Real} (h : x < y) :
    ∃ q : Q, x < ofQ q ∧ ofQ q < y := by
  rcases h with ⟨q₁, hy₁, hnx₁⟩
  rcases y.no_max hy₁ with ⟨q₂, hq12, hy₂⟩
  exact ⟨q₂, ⟨q₁, hq12, hnx₁⟩, cut_iff_ofQ_lt.mp hy₂⟩

/-- Addition of Dedekind cuts. -/
def add (x y : Real) : Real where
  cut := fun q => ∃ a b, x.cut a ∧ y.cut b ∧ q ≤ a + b
  downward := fun hle ⟨a, b, ha, hb, hq⟩ => ⟨a, b, ha, hb, Q.le_trans hle hq⟩
  nonempty := let ⟨a, ha⟩ := x.nonempty; let ⟨b, hb⟩ := y.nonempty; ⟨a + b, a, b, ha, hb, Q.le_refl _⟩
  bounded := by
    rcases x.bounded with ⟨a, hna⟩
    rcases y.bounded with ⟨b, hnb⟩
    refine ⟨a + b, ?_⟩
    rintro ⟨a', b', ha', hb', hle⟩
    have h1 : a' < a := Q.lt_of_not_le (fun h => hna (x.downward h ha'))
    have h2 : b' < b := Q.lt_of_not_le (fun h => hnb (y.downward h hb'))
    exact Q.not_le_of_lt (Q.lt_trans (Q.add_lt_add_right b' h1) (Q.add_lt_add_left a h2)) hle
  no_max := by
    rintro q ⟨a, b, ha, hb, hle⟩
    rcases x.no_max ha with ⟨a', ha', hxa'⟩
    exact ⟨a' + b, Q.lt_of_le_of_lt hle (Q.add_lt_add_right b ha'), a', b, hxa', hb, Q.le_refl _⟩

instance : Add Real := ⟨Real.add⟩

theorem add_comm (x y : Real) : x + y = y + x := by
  apply ext; intro q; constructor
  · rintro ⟨a, b, ha, hb, hle⟩
    exact ⟨b, a, hb, ha, Q.le_trans hle (Q.eqv_iff_le_and_le.mp (Q.add_comm_eqv a b)).1⟩
  · rintro ⟨a, b, ha, hb, hle⟩
    exact ⟨b, a, hb, ha, Q.le_trans hle (Q.eqv_iff_le_and_le.mp (Q.add_comm_eqv a b)).1⟩

theorem add_assoc (x y z : Real) : (x + y) + z = x + (y + z) := by
  apply ext; intro q; constructor
  · rintro ⟨ab, c, ⟨a, b, ha, hb, hab⟩, hc, hle⟩
    refine ⟨a, b + c, ha, ⟨b, c, hb, hc, Q.le_refl _⟩, ?_⟩
    exact Q.le_trans hle (Q.le_trans (Q.add_le_add hab (Q.le_refl c))
      (Q.eqv_iff_le_and_le.mp (Q.add_assoc_eqv a b c)).1)
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, hbc⟩, hle⟩
    refine ⟨a + b, c, ⟨a, b, ha, hb, Q.le_refl _⟩, hc, ?_⟩
    exact Q.le_trans hle (Q.le_trans (Q.add_le_add (Q.le_refl a) hbc)
      (Q.eqv_iff_le_and_le.mp (Q.add_assoc_eqv a b c)).2)

theorem add_zero (x : Real) : x + 0 = x := by
  apply ext; intro q; constructor
  · rintro ⟨a, b, ha, hb, hle⟩
    have h1 : a + b < a + 0 := Q.add_lt_add_left a hb
    have h2 : a + b ≤ a := Q.le_of_lt (Q.lt_of_lt_of_le h1 (Q.eqv_iff_le_and_le.mp (Q.add_zero_eqv a)).1)
    exact x.downward (Q.le_trans hle h2) ha
  · intro hq
    rcases x.no_max hq with ⟨a, hqa, ha⟩
    refine ⟨a, q - a, ha, ?_, ?_⟩
    · show (q.num * a.denInt + (-a.num) * q.denInt) * (1 : Int) < 0 * (q + (-a)).denInt
      have hlt : q.num * a.denInt < a.num * q.denInt := hqa
      grind
    · have h1 : Q.eqv (a + (q - a)) q := by
        show (a.num * (q + (-a)).denInt + (q.num * a.denInt + (-a.num) * q.denInt) * a.denInt) * q.denInt =
             q.num * (a + (q + (-a))).denInt
        rw [Q.denInt_add, Q.denInt_add]; change (a.num * (q.denInt * a.denInt) + (q.num * a.denInt + -a.num * q.denInt) * a.denInt) * q.denInt = q.num * (a.denInt * (q.denInt * a.denInt)); grind
      exact (Q.eqv_iff_le_and_le.mp h1).2

theorem zero_add (x : Real) : 0 + x = x := by rw [add_comm, add_zero]

theorem add_le_add {x₁ x₂ y₁ y₂ : Real} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : x₁ + y₁ ≤ x₂ + y₂ :=
  fun _ ⟨a, b, ha, hb, hle⟩ => ⟨a, b, hx a ha, hy b hb, hle⟩

theorem add_le_add_left {x y : Real} (z : Real) (h : x ≤ y) : z + x ≤ z + y :=
  add_le_add (le_refl z) h

theorem add_le_add_right {x y : Real} (z : Real) (h : x ≤ y) : x + z ≤ y + z :=
  add_le_add h (le_refl z)

theorem ofQ_add (a b : Q) : ofQ (a + b) = ofQ a + ofQ b := by
  apply ext; intro q; constructor
  · intro hq
    rcases Q.dense hq with ⟨m, hqm, hmb⟩
    have hmba : m - b < a := by
      have h1 := Q.add_lt_add_right (-b) hmb
      have h2 : Q.eqv ((a + b) + (-b)) a := by
        show ((a.num * b.denInt + b.num * a.denInt) * b.denInt + (-b.num) * (a + b).denInt) * a.denInt =
             a.num * ((a + b) + (-b)).denInt
        rw [Q.denInt_add, Q.denInt_add]; change ((a.num * b.denInt + b.num * a.denInt) * b.denInt + -b.num * (a.denInt * b.denInt)) * a.denInt = a.num * (a.denInt * b.denInt * b.denInt); grind
      exact Q.lt_of_lt_of_le h1 (Q.eqv_iff_le_and_le.mp h2).1
    rcases Q.dense hmba with ⟨a', h1, ha'⟩
    have hqb : q - a' < b := by
      have h2 := Q.add_lt_add_right b h1
      have h3 : Q.eqv ((m - b) + b) m := by
        show ((m.num * b.denInt + (-b.num) * m.denInt) * b.denInt + b.num * (m + (-b)).denInt) * m.denInt =
             m.num * ((m + (-b)) + b).denInt
        rw [Q.denInt_add, Q.denInt_add]; change ((m.num * b.denInt + -b.num * m.denInt) * b.denInt + b.num * (m.denInt * b.denInt)) * m.denInt = m.num * (m.denInt * b.denInt * b.denInt); grind
      have h4 : q < a' + b := Q.lt_trans hqm (Q.lt_of_le_of_lt (Q.eqv_iff_le_and_le.mp h3).2 h2)
      have h5 := Q.add_lt_add_right (-a') h4
      have h6 : Q.eqv ((a' + b) + (-a')) b := by
        show ((a'.num * b.denInt + b.num * a'.denInt) * a'.denInt + (-a'.num) * (a' + b).denInt) * b.denInt =
             b.num * ((a' + b) + (-a')).denInt
        rw [Q.denInt_add, Q.denInt_add]; change ((a'.num * b.denInt + b.num * a'.denInt) * a'.denInt + -a'.num * (a'.denInt * b.denInt)) * b.denInt = b.num * (a'.denInt * b.denInt * a'.denInt); grind
      exact Q.lt_of_lt_of_le h5 (Q.eqv_iff_le_and_le.mp h6).1
    refine ⟨a', q - a', ha', hqb, ?_⟩
    have h7 : Q.eqv (a' + (q - a')) q := by
      show (a'.num * (q + (-a')).denInt + (q.num * a'.denInt + (-a'.num) * q.denInt) * a'.denInt) * q.denInt =
           q.num * (a' + (q + (-a'))).denInt
      rw [Q.denInt_add, Q.denInt_add]; change (a'.num * (q.denInt * a'.denInt) + (q.num * a'.denInt + -a'.num * q.denInt) * a'.denInt) * q.denInt = q.num * (a'.denInt * (q.denInt * a'.denInt)); grind
    exact (Q.eqv_iff_le_and_le.mp h7).2
  · rintro ⟨a', b', ha', hb', hle⟩
    exact Q.lt_of_le_of_lt hle (Q.lt_trans (Q.add_lt_add_right b' ha') (Q.add_lt_add_left a hb'))

/-- Negation of a Dedekind cut. -/
def neg (x : Real) : Real where
  cut := fun q => ∃ r : Q, q < r ∧ ¬ x.cut (-r)
  downward := fun hle ⟨r, hqr, hnx⟩ => ⟨r, Q.lt_of_le_of_lt hle hqr, hnx⟩
  nonempty := by
    rcases x.bounded with ⟨b, hnb⟩
    refine ⟨-b - 1, -b, ?_, ?_⟩
    · show ((-b).num * (1 : Int) + (-1) * (-b).denInt) * (-b).denInt < (-b).num * ((-b) + (-1)).denInt
      rw [Q.denInt_add]
      have hb := b.denInt_pos
      have : 0 < b.denInt * b.denInt := Int.mul_pos hb hb
      change (-b.num * 1 + -1 * b.denInt) * b.denInt < -b.num * (b.denInt * 1)
      grind
    · rwa [Q.neg_neg]
  bounded := by
    rcases x.nonempty with ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    rintro ⟨r, hlt, hnx⟩
    have : -r < a := by have := Q.neg_lt_neg hlt; rwa [Q.neg_neg] at this
    exact hnx (x.downward (Q.le_of_lt this) ha)
  no_max := by
    rintro q ⟨r, hqr, hnx⟩
    rcases Q.dense hqr with ⟨m, hqm, hmr⟩
    exact ⟨m, hqm, r, hmr, hnx⟩

instance : Neg Real := ⟨Real.neg⟩
instance : Sub Real := ⟨fun x y => x + (-y)⟩

theorem sub_eq_add_neg (x y : Real) : x - y = x + (-y) := rfl

private theorem cut_gap (x : Real) (d : Q) (hd : (0 : Q) < d) :
    ∃ a b : Q, x.cut a ∧ ¬ x.cut b ∧ b - a ≤ d := by
  rcases x.nonempty with ⟨a₀, ha₀⟩
  rcases x.bounded with ⟨b₀, hb₀⟩
  have hlt : a₀ < b₀ := Q.lt_of_not_le (fun h => hb₀ (x.downward h ha₀))
  have hdiff_pos : (0 : Q) < b₀ - a₀ := Q.sub_pos_iff.mpr hlt
  have hquot_pos : (0 : Q) < Q.divPos d (b₀ - a₀) hdiff_pos := by
    have h1 := Q.mul_pos_lt_mul_left hd (Q.invPos_pos (b₀ - a₀) hdiff_pos)
    have h0 : Q.eqv (d * 0) 0 := by
      show (d.num * 0) * (1 : Int) = 0 * (d * 0).denInt; grind
    exact Q.lt_of_le_of_lt (Q.eqv_iff_le_and_le.mp h0).2 h1
  rcases Q.archimedean _ hquot_pos with ⟨N, hNpos, hN⟩
  let step := Q.mkFrac 1 N hNpos * (b₀ - a₀)
  have hstep_le : step ≤ d := by
    have h1 := Q.mul_pos_lt_mul_right hdiff_pos hN
    have h2 : Q.eqv (Q.divPos d (b₀ - a₀) hdiff_pos * (b₀ - a₀)) d :=
      Q.eqv_trans (Q.mul_comm_eqv _ _) (Q.mul_divPos_left_cancel (b₀ - a₀) hdiff_pos d)
    exact Q.le_of_lt (Q.lt_of_lt_of_le h1 (Q.eqv_iff_le_and_le.mp h2).1)
  have hwalk : ∀ k : Nat, ¬ x.cut (a₀ + Q.ofNat k * step) →
      ∃ j : Nat, x.cut (a₀ + Q.ofNat j * step) ∧ ¬ x.cut (a₀ + Q.ofNat (j + 1) * step) := by
    intro k
    induction k with
    | zero =>
      intro h0
      have heq : Q.eqv (a₀ + Q.ofNat 0 * step) a₀ := by
        show (a₀.num * (Q.ofNat 0 * step).denInt + (0 * step.num) * a₀.denInt) * a₀.denInt =
             a₀.num * (a₀ + Q.ofNat 0 * step).denInt
        rw [Q.denInt_add]; grind
      exact False.elim (h0 (x.downward (Q.eqv_iff_le_and_le.mp heq).1 ha₀))
    | succ k ih =>
      intro hk
      by_cases hprev : x.cut (a₀ + Q.ofNat k * step)
      · exact ⟨k, hprev, hk⟩
      · exact ih hprev
  have hbN : ¬ x.cut (a₀ + Q.ofNat N * step) := by
    intro hcut
    have hle : b₀ ≤ a₀ + Q.ofNat N * step := by
      have hNstep : Q.eqv (Q.ofNat N * step) (b₀ - a₀) := by
        show ((N : Int) * (1 * (b₀ - a₀).num)) * (b₀ - a₀).denInt =
             (b₀ - a₀).num * (Q.ofNat N * step).denInt
        rw [Q.denInt_mul, Q.denInt_mul]
        change ((N : Int) * (1 * (b₀ - a₀).num)) * (b₀ - a₀).denInt =
               (b₀ - a₀).num * (1 * ((N : Int) * (b₀ - a₀).denInt))
        grind
      have hsum : Q.eqv (a₀ + (b₀ - a₀)) b₀ := by
        show (a₀.num * (b₀ + (-a₀)).denInt + (b₀.num * a₀.denInt + (-a₀.num) * b₀.denInt) * a₀.denInt) * b₀.denInt =
             b₀.num * (a₀ + (b₀ + (-a₀))).denInt
        rw [Q.denInt_add, Q.denInt_add]; change (a₀.num * (b₀.denInt * a₀.denInt) + (b₀.num * a₀.denInt + -a₀.num * b₀.denInt) * a₀.denInt) * b₀.denInt = b₀.num * (a₀.denInt * (b₀.denInt * a₀.denInt)); grind
      exact Q.le_trans (Q.eqv_iff_le_and_le.mp hsum).2
        (Q.add_le_add (Q.le_refl a₀) (Q.eqv_iff_le_and_le.mp hNstep).2)
    exact hb₀ (x.downward hle hcut)
  rcases hwalk N hbN with ⟨j, hj1, hj2⟩
  refine ⟨a₀ + Q.ofNat j * step, a₀ + Q.ofNat (j + 1) * step, hj1, hj2, ?_⟩
  have hdiff : Q.eqv ((a₀ + Q.ofNat (j + 1) * step) - (a₀ + Q.ofNat j * step)) step := by
    have hcast : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
    show ((a₀ + Q.ofNat (j + 1) * step).num * (a₀ + Q.ofNat j * step).denInt +
          (-(a₀ + Q.ofNat j * step).num) * (a₀ + Q.ofNat (j + 1) * step).denInt) * step.denInt =
         step.num * ((a₀ + Q.ofNat (j + 1) * step) + (-(a₀ + Q.ofNat j * step))).denInt
    have hd1 : (a₀ + Q.ofNat (j + 1) * step).denInt = a₀.denInt * (1 * step.denInt) := by
      rw [Q.denInt_add, Q.denInt_mul]; rfl
    have hd2 : (a₀ + Q.ofNat j * step).denInt = a₀.denInt * (1 * step.denInt) := by
      rw [Q.denInt_add, Q.denInt_mul]; rfl
    have hd_all : ((a₀ + Q.ofNat (j + 1) * step) + (-(a₀ + Q.ofNat j * step))).denInt =
        (a₀.denInt * (1 * step.denInt)) * (a₀.denInt * (1 * step.denInt)) := by
      rw [Q.denInt_add, hd1]; exact congrArg (_ * ·) hd2
    rw [hd1, hd2, hd_all]
    change ((a₀.num * (Q.ofNat (j + 1) * step).denInt + ((j + 1 : Nat) : Int) * step.num * a₀.denInt) *
            (a₀.denInt * (1 * step.denInt)) +
            -(a₀.num * (Q.ofNat j * step).denInt + (j : Int) * step.num * a₀.denInt) *
            (a₀.denInt * (1 * step.denInt))) * step.denInt =
           step.num * (a₀.denInt * (1 * step.denInt) * (a₀.denInt * (1 * step.denInt)))
    have hq1 : (Q.ofNat (j + 1) * step).denInt = 1 * step.denInt := by rw [Q.denInt_mul]; rfl
    have hq2 : (Q.ofNat j * step).denInt = 1 * step.denInt := by rw [Q.denInt_mul]; rfl
    rw [hq1, hq2, hcast]
    grind
  exact Q.le_trans (Q.eqv_iff_le_and_le.mp hdiff).1 hstep_le

theorem add_neg_cancel (x : Real) : x + (-x) = 0 := by
  apply ext; intro q; constructor
  · rintro ⟨a, b, ha, ⟨r, hbr, hnx⟩, hle⟩
    show q < 0
    have har : a < -r := Q.lt_of_not_le (fun h => hnx (x.downward h ha))
    have h1 : a + b < (-r) + r := Q.lt_trans (Q.add_lt_add_right b har) (Q.add_lt_add_left (-r) hbr)
    have h2 : Q.eqv ((-r) + r) 0 := Q.eqv_trans (Q.add_comm_eqv (-r) r) (Q.add_neg_eqv r)
    exact Q.lt_of_le_of_lt hle (Q.lt_of_lt_of_le h1 (Q.eqv_iff_le_and_le.mp h2).1)
  · intro hq
    have hpos : (0 : Q) < -q := Q.neg_lt_neg hq
    have hhalf_pos : (0 : Q) < Q.half * (-q) := by
      have h1 := Q.mul_pos_lt_mul_left Q.half_pos hpos
      have h0 : Q.eqv (Q.half * 0) 0 := by
        show (1 * 0) * (1 : Int) = 0 * (Q.half * 0).denInt; grind
      exact Q.lt_of_le_of_lt (Q.eqv_iff_le_and_le.mp h0).2 h1
    rcases cut_gap x (Q.half * (-q)) hhalf_pos with ⟨a, b, ha, hnb, hba⟩
    refine ⟨a, q - a, ha, ?_, ?_⟩
    · refine ⟨-b, ?_, ?_⟩
      · have hhalf_lt : Q.half * (-q) < -q := by
          show (1 * (-q.num)) * q.denInt < (-q.num) * (Q.half * (-q)).denInt
          rw [Q.denInt_mul]
          have hqneg : 0 < -q.num := by have : q.num * (1 : Int) < (0 : Int) * q.denInt := hq; omega
          have h1 : 0 < (-q.num) * q.denInt := Int.mul_pos hqneg q.denInt_pos
          change (1 * -q.num) * q.denInt < -q.num * (2 * q.denInt)
          grind
        have hba_lt : b - a < -q := Q.lt_of_le_of_lt hba hhalf_lt
        have h1 : (b - a) + (q - b) < (-q) + (q - b) := Q.add_lt_add_right (q - b) hba_lt
        have hl : Q.eqv ((b - a) + (q - b)) (q - a) := by
          show ((b.num * a.denInt + (-a.num) * b.denInt) * (q + (-b)).denInt +
                (q.num * b.denInt + (-b.num) * q.denInt) * (b + (-a)).denInt) * (q + (-a)).denInt =
               (q.num * a.denInt + (-a.num) * q.denInt) * ((b + (-a)) + (q + (-b))).denInt
          rw [Q.denInt_add, Q.denInt_add, Q.denInt_add, Q.denInt_add]
          change ((b.num * a.denInt + -a.num * b.denInt) * (q.denInt * b.denInt) +
                  (q.num * b.denInt + -b.num * q.denInt) * (b.denInt * a.denInt)) * (q.denInt * a.denInt) =
                 (q.num * a.denInt + -a.num * q.denInt) * (b.denInt * a.denInt * (q.denInt * b.denInt))
          grind
        have hr : Q.eqv ((-q) + (q - b)) (-b) := by
          show ((-q.num) * (q + (-b)).denInt + (q.num * b.denInt + (-b.num) * q.denInt) * q.denInt) * b.denInt =
               (-b.num) * ((-q) + (q + (-b))).denInt
          rw [Q.denInt_add, Q.denInt_add]
          change (-q.num * (q.denInt * b.denInt) + (q.num * b.denInt + -b.num * q.denInt) * q.denInt) * b.denInt =
                 -b.num * (q.denInt * (q.denInt * b.denInt))
          grind
        exact Q.lt_of_le_of_lt (Q.eqv_iff_le_and_le.mp hl).2
          (Q.lt_of_lt_of_le h1 (Q.eqv_iff_le_and_le.mp hr).1)
      · rwa [Q.neg_neg]
    · have h1 : Q.eqv (a + (q - a)) q := by
        show (a.num * (q + (-a)).denInt + (q.num * a.denInt + (-a.num) * q.denInt) * a.denInt) * q.denInt =
             q.num * (a + (q + (-a))).denInt
        rw [Q.denInt_add, Q.denInt_add]
        change (a.num * (q.denInt * a.denInt) + (q.num * a.denInt + -a.num * q.denInt) * a.denInt) * q.denInt =
               q.num * (a.denInt * (q.denInt * a.denInt))
        grind
      exact (Q.eqv_iff_le_and_le.mp h1).2

theorem neg_add_cancel (x : Real) : (-x) + x = 0 := by rw [add_comm, add_neg_cancel]

theorem add_lt_add_left {x y : Real} (z : Real) (h : x < y) : z + x < z + y := by
  apply lt_of_not_le
  intro hle
  have h1 : (-z) + (z + y) ≤ (-z) + (z + x) := add_le_add_left (-z) hle
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {x y : Real} (z : Real) (h : x < y) : x + z < y + z := by
  rw [add_comm x z, add_comm y z]; exact add_lt_add_left z h

theorem neg_le_neg {x y : Real} (h : x ≤ y) : -y ≤ -x :=
  fun _ ⟨r, hqr, hny⟩ => ⟨r, hqr, fun hx => hny (h (-r) hx)⟩

theorem neg_lt_neg {x y : Real} (h : x < y) : -y < -x := by
  have h1 : (-y) + x < (-y) + y := add_lt_add_left (-y) h
  rw [neg_add_cancel] at h1
  have h2 : ((-y) + x) + (-x) < 0 + (-x) := add_lt_add_right (-x) h1
  rwa [add_assoc, add_neg_cancel, add_zero, zero_add] at h2

theorem neg_neg (x : Real) : -(-x) = x := by
  have h1 : (-(-x)) + (-x) = 0 := neg_add_cancel (-x)
  have h2 : ((-(-x)) + (-x)) + x = 0 + x := congrArg (· + x) h1
  rwa [add_assoc, neg_add_cancel, add_zero, zero_add] at h2

theorem ofQ_neg (r : Q) : ofQ (-r) = -(ofQ r) := by
  have h : ofQ (-r) + ofQ r = 0 := by
    rw [← ofQ_add]
    exact ofQ_eq_of_eqv (Q.eqv_trans (Q.add_comm_eqv (-r) r) (Q.add_neg_eqv r))
  have h2 := congrArg (· + (-(ofQ r))) h
  rwa [add_assoc, add_neg_cancel, add_zero, zero_add] at h2

theorem ofQ_sub (a b : Q) : ofQ (a - b) = ofQ a - ofQ b := by
  change ofQ (a + (-b)) = ofQ a + (-(ofQ b))
  rw [ofQ_add, ofQ_neg]

theorem sub_pos {x y : Real} : 0 < y - x ↔ x < y := by
  constructor
  · intro h
    have h1 : 0 + x < (y - x) + x := add_lt_add_right x h
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  · intro h
    have h1 : x + (-x) < y + (-x) := add_lt_add_right (-x) h
    rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

theorem sub_nonneg {x y : Real} : 0 ≤ y - x ↔ x ≤ y := by
  constructor
  · intro h
    have h1 : 0 + x ≤ (y - x) + x := add_le_add_right x h
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  · intro h
    have h1 : x + (-x) ≤ y + (-x) := add_le_add_right (-x) h
    rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

/-- Minimum and maximum of two reals. -/
def min (x y : Real) : Real where
  cut := fun q => x.cut q ∧ y.cut q
  downward := fun hle ⟨hx, hy⟩ => ⟨x.downward hle hx, y.downward hle hy⟩
  nonempty := by
    rcases x.nonempty with ⟨a, ha⟩
    rcases y.nonempty with ⟨b, hb⟩
    rcases Q.le_total a b with hab | hba
    · exact ⟨a, ha, y.downward hab hb⟩
    · exact ⟨b, x.downward hba ha, hb⟩
  bounded := let ⟨a, hna⟩ := x.bounded; ⟨a, fun ⟨hx, _⟩ => hna hx⟩
  no_max := by
    rintro q ⟨hx, hy⟩
    rcases x.no_max hx with ⟨a, hqa, hxa⟩
    rcases y.no_max hy with ⟨b, hqb, hyb⟩
    rcases Q.le_total a b with hab | hba
    · exact ⟨a, hqa, hxa, y.downward hab hyb⟩
    · exact ⟨b, hqb, x.downward hba hxa, hyb⟩

def max (x y : Real) : Real where
  cut := fun q => x.cut q ∨ y.cut q
  downward := fun hle h => h.elim (fun hx => Or.inl (x.downward hle hx)) (fun hy => Or.inr (y.downward hle hy))
  nonempty := let ⟨a, ha⟩ := x.nonempty; ⟨a, Or.inl ha⟩
  bounded := by
    rcases x.bounded with ⟨a, hna⟩
    rcases y.bounded with ⟨b, hnb⟩
    rcases Q.le_total a b with hab | hba
    · exact ⟨b, fun h => h.elim (fun hx => hna (x.downward hab hx)) hnb⟩
    · exact ⟨a, fun h => h.elim hna (fun hy => hnb (y.downward hba hy))⟩
  no_max := by
    rintro q (hx | hy)
    · rcases x.no_max hx with ⟨a, hqa, hxa⟩; exact ⟨a, hqa, Or.inl hxa⟩
    · rcases y.no_max hy with ⟨b, hqb, hyb⟩; exact ⟨b, hqb, Or.inr hyb⟩

theorem min_le_left (x y : Real) : min x y ≤ x := fun _ h => h.1
theorem min_le_right (x y : Real) : min x y ≤ y := fun _ h => h.2
theorem le_min {z x y : Real} (hx : z ≤ x) (hy : z ≤ y) : z ≤ min x y := fun q h => ⟨hx q h, hy q h⟩
theorem lt_min {z x y : Real} (hx : z < x) (hy : z < y) : z < min x y := by
  rcases hx with ⟨a, hxa, hnza⟩
  rcases hy with ⟨b, hyb, hnzb⟩
  rcases Q.le_total a b with hab | hba
  · exact ⟨a, ⟨hxa, y.downward hab hyb⟩, hnza⟩
  · exact ⟨b, ⟨x.downward hba hxa, hyb⟩, hnzb⟩

theorem le_max_left (x y : Real) : x ≤ max x y := fun _ h => Or.inl h
theorem le_max_right (x y : Real) : y ≤ max x y := fun _ h => Or.inr h
theorem max_le {x y z : Real} (hx : x ≤ z) (hy : y ≤ z) : max x y ≤ z :=
  fun q h => h.elim (hx q) (hy q)
theorem max_lt {x y z : Real} (hx : x < z) (hy : y < z) : max x y < z := by
  rcases le_total x y with hxy | hyx
  · have : max x y = y := le_antisymm (max_le hxy (le_refl y)) (le_max_right x y)
    rwa [this]
  · have : max x y = x := le_antisymm (max_le (le_refl x) hyx) (le_max_left x y)
    rwa [this]

def abs (x : Real) : Real := max x (-x)

theorem le_abs_self (x : Real) : x ≤ abs x := le_max_left x (-x)
theorem neg_le_abs (x : Real) : -x ≤ abs x := le_max_right x (-x)

theorem abs_lt {x ε : Real} : abs x < ε ↔ -ε < x ∧ x < ε := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_abs_self x) h⟩
    have h1 : -x < ε := lt_of_le_of_lt (neg_le_abs x) h
    have h2 := neg_lt_neg h1
    rwa [neg_neg] at h2
  · rintro ⟨h1, h2⟩
    have h1' : -x < ε := by have := neg_lt_neg h1; rwa [neg_neg] at this
    exact max_lt h2 h1'

theorem abs_sub_comm (x y : Real) : abs (x - y) = abs (y - x) := by
  have h : -(x - y) = y - x := by
    have h1 : (x - y) + (y - x) = 0 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y) y (-x),
          neg_add_cancel, zero_add, add_neg_cancel]
    have h2 := congrArg ((-(x - y)) + ·) h1
    rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
    exact h2.symm
  unfold abs
  rw [h]
  have h2 : -(y - x) = x - y := by rw [← h, neg_neg]
  rw [h2]
  apply ext; intro _; exact Or.comm

/-- Multiplication of a real number by a positive rational scalar `c > 0`. -/
def smulPosQ (c : Q) (hc : (0 : Q) < c) (x : Real) : Real where
  cut := fun q => x.cut (Q.divPos q c hc)
  downward := fun hle hx =>
    x.downward (Q.mul_pos_le_mul_right (Q.invPos_pos c hc) hle) hx
  nonempty := by
    rcases x.nonempty with ⟨a, ha⟩
    exact ⟨c * a, x.downward (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_cancel c hc a)).1 ha⟩
  bounded := by
    rcases x.bounded with ⟨b, hnb⟩
    exact ⟨c * b, fun hx => hnb (x.downward (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_cancel c hc b)).2 hx)⟩
  no_max := by
    intro q hq
    rcases x.no_max hq with ⟨a', ha', hxa'⟩
    refine ⟨c * a', ?_, x.downward (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_cancel c hc a')).1 hxa'⟩
    exact Q.lt_of_le_of_lt (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_left_cancel c hc q)).2
      (Q.mul_pos_lt_mul_left hc ha')

theorem smulPosQ_le {c : Q} (hc : (0 : Q) < c) {x y : Real} (h : x ≤ y) :
    smulPosQ c hc x ≤ smulPosQ c hc y := fun q hq => h (Q.divPos q c hc) hq

theorem smulPosQ_lt {c : Q} (hc : (0 : Q) < c) {x y : Real} (h : x < y) :
    smulPosQ c hc x < smulPosQ c hc y := by
  rcases h with ⟨q, hy, hnx⟩
  exact ⟨c * q,
    y.downward (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_cancel c hc q)).1 hy,
    fun hx => hnx (x.downward (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_cancel c hc q)).2 hx)⟩

theorem smulPosQ_ofQ (c : Q) (hc : (0 : Q) < c) (r : Q) :
    smulPosQ c hc (ofQ r) = ofQ (c * r) := by
  apply ext; intro q; constructor
  · intro hq
    exact Q.lt_of_le_of_lt (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_left_cancel c hc q)).2
      (Q.mul_pos_lt_mul_left hc hq)
  · intro hq
    exact Q.lt_of_lt_of_le (Q.mul_pos_lt_mul_right (Q.invPos_pos c hc) hq)
      (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_cancel c hc r)).1

theorem smulPosQ_add (c : Q) (hc : (0 : Q) < c) (x y : Real) :
    smulPosQ c hc (x + y) = smulPosQ c hc x + smulPosQ c hc y := by
  apply ext; intro q; constructor
  · rintro ⟨a, b, ha, hb, hle⟩
    refine ⟨c * a, c * b,
      x.downward (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_cancel c hc a)).1 ha,
      y.downward (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_cancel c hc b)).1 hb, ?_⟩
    have h1 := Q.mul_pos_le_mul_left hc hle
    have h2 : Q.eqv (c * (a + b)) (c * a + c * b) := by
      show (c.num * (a.num * b.denInt + b.num * a.denInt)) * (c * a + c * b).denInt =
           ((c.num * a.num) * (c * b).denInt + (c.num * b.num) * (c * a).denInt) * (c * (a + b)).denInt
      rw [Q.denInt_add, Q.denInt_mul, Q.denInt_mul, Q.denInt_mul, Q.denInt_add]; grind
    exact Q.le_trans (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_left_cancel c hc q)).2
      (Q.le_trans h1 (Q.eqv_iff_le_and_le.mp h2).1)
  · rintro ⟨a, b, ha, hb, hle⟩
    refine ⟨Q.divPos a c hc, Q.divPos b c hc, ha, hb, ?_⟩
    exact Q.le_trans (Q.mul_pos_le_mul_right (Q.invPos_pos c hc) hle)
      (Q.eqv_iff_le_and_le.mp (Q.divPos_add_eqv c hc a b)).1

theorem smulPosQ_neg (c : Q) (hc : (0 : Q) < c) (x : Real) :
    smulPosQ c hc (-x) = -(smulPosQ c hc x) := by
  have h : smulPosQ c hc (-x) + smulPosQ c hc x = 0 := by
    rw [← smulPosQ_add, neg_add_cancel, ← ofQ_zero, smulPosQ_ofQ]
    exact ofQ_eq_of_eqv (by show (c.num * 0) * (1 : Int) = 0 * (c * 0).denInt; grind)
  have h2 := congrArg (· + -(smulPosQ c hc x)) h
  rwa [add_assoc, add_neg_cancel, add_zero, zero_add] at h2

theorem smulPosQ_sub (c : Q) (hc : (0 : Q) < c) (x y : Real) :
    smulPosQ c hc (x - y) = smulPosQ c hc x - smulPosQ c hc y := by
  rw [sub_eq_add_neg, smulPosQ_add, smulPosQ_neg, ← sub_eq_add_neg]

theorem smulPosQ_abs (c : Q) (hc : (0 : Q) < c) (x : Real) :
    abs (smulPosQ c hc x) = smulPosQ c hc (abs x) := by
  unfold abs
  rw [← smulPosQ_neg]
  apply ext; intro _; rfl

/-- Order-complete supremum of a nonempty bounded-above subset of `Real`. -/
def sSup (S : Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ b, ∀ x, S x → x ≤ b) : Real where
  cut := fun q => ∃ x, S x ∧ x.cut q
  downward := fun hle ⟨x, hx, hxq⟩ => ⟨x, hx, x.downward hle hxq⟩
  nonempty := let ⟨x, hx⟩ := hne; let ⟨q, hq⟩ := x.nonempty; ⟨q, x, hx, hq⟩
  bounded := let ⟨b, hb⟩ := hbdd; let ⟨q, hnb⟩ := b.bounded; ⟨q, fun ⟨x, hx, hxq⟩ => hnb (hb x hx q hxq)⟩
  no_max := fun ⟨x, hx, hxq⟩ => let ⟨q', hqq', hxq'⟩ := x.no_max hxq; ⟨q', hqq', x, hx, hxq'⟩

theorem le_sSup {S : Real → Prop} (hne : ∃ x, S x) (hbdd : ∃ b, ∀ x, S x → x ≤ b)
    {x : Real} (hx : S x) : x ≤ sSup S hne hbdd :=
  fun _ hq => ⟨x, hx, hq⟩

theorem sSup_le {S : Real → Prop} (hne : ∃ x, S x) (hbdd : ∃ b, ∀ x, S x → x ≤ b)
    {b : Real} (hb : ∀ x, S x → x ≤ b) : sSup S hne hbdd ≤ b :=
  fun q ⟨x, hx, hxq⟩ => hb x hx q hxq

/-- Order-complete infimum of a nonempty bounded-below subset of `Real`. -/
def sInf (S : Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ a, ∀ x, S x → a ≤ x) : Real :=
  sSup (fun y => ∀ x, S x → y ≤ x) hbdd
    (let ⟨x₀, hx₀⟩ := hne; ⟨x₀, fun _ hy => hy x₀ hx₀⟩)

theorem sInf_le {S : Real → Prop} (hne : ∃ x, S x) (hbdd : ∃ a, ∀ x, S x → a ≤ x)
    {x : Real} (hx : S x) : sInf S hne hbdd ≤ x :=
  sSup_le _ _ (fun _ hy => hy x hx)

theorem le_sInf {S : Real → Prop} (hne : ∃ x, S x) (hbdd : ∃ a, ∀ x, S x → a ≤ x)
    {a : Real} (ha : ∀ x, S x → a ≤ x) : a ≤ sInf S hne hbdd :=
  le_sSup _ _ ha

/-- Archimedean property of `Real`. -/
theorem archimedean {ε : Real} (hε : 0 < ε) :
    ∃ n : Nat, ∃ hn : 0 < n, ofQ (Q.mkFrac 1 n hn) < ε := by
  rcases exists_Q_between hε with ⟨q, h0q, hqε⟩
  rcases Q.archimedean q (ofQ_lt_iff.mp h0q) with ⟨n, hn, hnq⟩
  exact ⟨n, hn, lt_trans (ofQ_lt_iff.mpr hnq) hqε⟩

/-- Halving helper: `x / 2`. -/
def half (x : Real) : Real := smulPosQ Q.half Q.half_pos x

theorem half_pos {x : Real} (hx : 0 < x) : 0 < half x := by
  have h := smulPosQ_lt Q.half_pos hx
  rw [← ofQ_zero, smulPosQ_ofQ] at h
  have h0 : ofQ (Q.half * 0) = 0 :=
    ofQ_eq_of_eqv (by show (1 * 0) * (1 : Int) = 0 * (Q.half * 0).denInt; grind)
  rwa [h0] at h

theorem half_add_half (x : Real) : half x + half x = x := by
  unfold half
  apply ext; intro q; constructor
  · rintro ⟨a, b, ha, hb, hle⟩
    let qa := Q.divPos a Q.half Q.half_pos
    let qb := Q.divPos b Q.half Q.half_pos
    rcases Q.le_total qa qb with hab | hba
    · have h1 : q ≤ qb := by
        have h2 : a ≤ b := by
          have := Q.mul_pos_le_mul_left Q.half_pos hab
          exact Q.le_trans (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_left_cancel Q.half Q.half_pos a)).2
            (Q.le_trans this (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_left_cancel Q.half Q.half_pos b)).1)
        have h3 : a + b ≤ b + b := Q.add_le_add h2 (Q.le_refl b)
        have h4 : Q.eqv (b + b) qb := by
          show (b.num * b.denInt + b.num * b.denInt) * qb.denInt =
               qb.num * (b + b).denInt
          rw [Q.denInt_add]
          have hqb : qb.denInt = b.denInt * 1 := by
            change (b * Q.invPos Q.half Q.half_pos).denInt = b.denInt * 1
            rw [Q.denInt_mul]; rfl
          rw [hqb]
          change (b.num * b.denInt + b.num * b.denInt) * (b.denInt * 1) =
                 (b.num * 2) * (b.denInt * b.denInt)
          grind
        exact Q.le_trans hle (Q.le_trans h3 (Q.eqv_iff_le_and_le.mp h4).1)
      exact x.downward h1 hb
    · have h1 : q ≤ qa := by
        have h2 : b ≤ a := by
          have := Q.mul_pos_le_mul_left Q.half_pos hba
          exact Q.le_trans (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_left_cancel Q.half Q.half_pos b)).2
            (Q.le_trans this (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_left_cancel Q.half Q.half_pos a)).1)
        have h3 : a + b ≤ a + a := Q.add_le_add (Q.le_refl a) h2
        have h4 : Q.eqv (a + a) qa := by
          show (a.num * a.denInt + a.num * a.denInt) * qa.denInt =
               qa.num * (a + a).denInt
          rw [Q.denInt_add]
          have hqa : qa.denInt = a.denInt * 1 := by
            change (a * Q.invPos Q.half Q.half_pos).denInt = a.denInt * 1
            rw [Q.denInt_mul]; rfl
          rw [hqa]
          change (a.num * a.denInt + a.num * a.denInt) * (a.denInt * 1) =
                 (a.num * 2) * (a.denInt * a.denInt)
          grind
        exact Q.le_trans hle (Q.le_trans h3 (Q.eqv_iff_le_and_le.mp h4).1)
      exact x.downward h1 ha
  · intro hq
    refine ⟨Q.half * q, Q.half * q, ?_, ?_, ?_⟩
    · exact x.downward (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_cancel Q.half Q.half_pos q)).1 hq
    · exact x.downward (Q.eqv_iff_le_and_le.mp (Q.mul_divPos_cancel Q.half Q.half_pos q)).1 hq
    · show q.num * (Q.half * q + Q.half * q).denInt ≤
           ((1 * q.num) * (Q.half * q).denInt + (1 * q.num) * (Q.half * q).denInt) * q.denInt
      rw [Q.denInt_add, Q.denInt_mul]
      change q.num * (2 * q.denInt * (2 * q.denInt)) ≤
             (1 * q.num * (2 * q.denInt) + 1 * q.num * (2 * q.denInt)) * q.denInt
      grind

theorem half_lt_self {x : Real} (hx : 0 < x) : half x < x := by
  have h1 : half x + 0 < half x + half x := add_lt_add_left (half x) (half_pos hx)
  rwa [add_zero, half_add_half] at h1

theorem zero_lt_one : (0 : Real) < 1 := ofQ_lt_iff.mpr (by show (0 : Int) * 1 < 1 * 1; omega)

theorem sub_self (x : Real) : x - x = 0 := add_neg_cancel x

theorem add_pos {x y : Real} (hx : 0 < x) (hy : 0 < y) : 0 < x + y := by
  have h1 : 0 + 0 < x + y := lt_trans (add_lt_add_right 0 hx) (add_lt_add_left x hy)
  rwa [add_zero] at h1

theorem sub_lt_sub_left {a b c : Real} (h : b < c) : a - c < a - b :=
  add_lt_add_left a (neg_lt_neg h)

theorem sub_le_sub_left {a b c : Real} (h : b ≤ c) : a - c ≤ a - b :=
  add_le_add_left a (neg_le_neg h)

theorem sub_zero (x : Real) : x - 0 = x := by
  rw [sub_eq_add_neg, ← ofQ_zero, ← ofQ_neg,
      ofQ_eq_of_eqv (by show (-0 : Int) * 1 = 0 * 1; omega : Q.eqv (-0) 0),
      ofQ_zero, add_zero]

theorem neg_zero : -(0 : Real) = 0 := by
  rw [← ofQ_zero, ← ofQ_neg]
  exact ofQ_eq_of_eqv (by show (-0 : Int) * 1 = 0 * 1; omega)

theorem sub_sub_self_cancel (a b : Real) : a - (a - b) = b := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  have hneg : -(a + -b) = (-a) + b := by
    have h1 : (a + -b) + ((-a) + b) = 0 := by
      rw [add_assoc, ← add_assoc (-b) (-a) b, add_comm (-b) (-a),
          add_assoc (-a) (-b) b, neg_add_cancel, add_zero, add_neg_cancel]
    have h2 := congrArg ((-(a + -b)) + ·) h1
    rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
    exact h2.symm
  rw [hneg, ← add_assoc, add_neg_cancel, zero_add]

theorem abs_zero : abs 0 = 0 := by
  unfold abs
  rw [neg_zero]
  exact le_antisymm (max_le (le_refl 0) (le_refl 0)) (le_max_left 0 0)

theorem abs_sub_self (x : Real) : abs (x - x) = 0 := by rw [sub_self, abs_zero]

end Real

/-! ## Section 3: Continuous t-Norms and George–Veeramani Fuzzy Metric Spaces -/

/-- Definition 1 (Savchenko & Zarichnyi, 2015, p. 110): A continuous t-norm on `[0, 1]`. -/
structure ContinuousTNorm where
  op : Real → Real → Real
  range : ∀ {a b : Real}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ op a b ∧ op a b ≤ 1
  comm : ∀ {a b : Real}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → op a b = op b a
  assoc : ∀ {a b c : Real}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
    op (op a b) c = op a (op b c)
  one_right : ∀ {a : Real}, 0 ≤ a → a ≤ 1 → op a 1 = a
  mono : ∀ {a b c d : Real}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 → 0 ≤ d → d ≤ 1 →
    a ≤ c → b ≤ d → op a b ≤ op c d
  cont : ∀ {a b ε : Real}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 < ε →
    ∃ δ : Real, 0 < δ ∧ ∀ {a' b' : Real}, 0 ≤ a' → a' ≤ 1 → 0 ≤ b' → b' ≤ 1 →
      Real.abs (a - a') < δ → Real.abs (b - b') < δ → Real.abs (op a b - op a' b') < ε

namespace ContinuousTNorm

theorem le_left (T : ContinuousTNorm) {a b : Real}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    T.op a b ≤ a := by
  have h := T.mono ha0 ha1 hb0 hb1 ha0 ha1 (Real.le_of_lt Real.zero_lt_one) (Real.le_refl 1) (Real.le_refl a) hb1
  rwa [T.one_right ha0 ha1] at h

theorem le_right (T : ContinuousTNorm) {a b : Real}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    T.op a b ≤ b := by
  rw [T.comm ha0 ha1 hb0 hb1]
  exact T.le_left hb0 hb1 ha0 ha1

theorem le_min (T : ContinuousTNorm) {a b : Real}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    T.op a b ≤ Real.min a b :=
  Real.le_min (T.le_left ha0 ha1 hb0 hb1) (T.le_right ha0 ha1 hb0 hb1)

end ContinuousTNorm

/-- Definition 2 (Savchenko & Zarichnyi, 2015, pp. 110–111): George–Veeramani fuzzy metric space. -/
structure FuzzyMetricSpace.{u} (T : ContinuousTNorm) where
  Carrier : Type u
  M : Carrier → Carrier → (t : Real) → 0 < t → Real
  pos : ∀ (x y : Carrier) (t : Real) (ht : 0 < t), 0 < M x y t ht
  le_one : ∀ (x y : Carrier) (t : Real) (ht : 0 < t), M x y t ht ≤ 1
  eq_one_iff : ∀ (x y : Carrier) (t : Real) (ht : 0 < t), M x y t ht = 1 ↔ x = y
  symm : ∀ (x y : Carrier) (t : Real) (ht : 0 < t), M x y t ht = M y x t ht
  triangle : ∀ (x y z : Carrier) (t s : Real) (ht : 0 < t) (hs : 0 < s),
    T.op (M x y t ht) (M y z s hs) ≤ M x z (t + s) (Real.add_pos ht hs)
  cont_t : ∀ (x y : Carrier) (t : Real) (ht : 0 < t) (ε : Real), 0 < ε →
    ∃ δ : Real, 0 < δ ∧ ∀ (t' : Real) (ht' : 0 < t'),
      Real.abs (t - t') < δ → Real.abs (M x y t ht - M x y t' ht') < ε

namespace FuzzyMetricSpace

variable {T : ContinuousTNorm}

theorem nonneg (X : FuzzyMetricSpace T) (x y : X.Carrier) (t : Real) (ht : 0 < t) :
    0 ≤ X.M x y t ht := Real.le_of_lt (X.pos x y t ht)

theorem self_eq_one (X : FuzzyMetricSpace T) (x : X.Carrier) (t : Real) (ht : 0 < t) :
    X.M x x t ht = 1 := (X.eq_one_iff x x t ht).mpr rfl

theorem M_proof_irrel (X : FuzzyMetricSpace T) (x y : X.Carrier) {t₁ t₂ : Real}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (h : t₁ = t₂) :
    X.M x y t₁ ht₁ = X.M x y t₂ ht₂ := by
  subst h; rfl

/-- Every George–Veeramani fuzzy metric `M(x, y, t)` is non-decreasing in `t`. -/
theorem mono_t (X : FuzzyMetricSpace T) (x y : X.Carrier) {t₁ t₂ : Real}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hle : t₁ ≤ t₂) :
    X.M x y t₁ ht₁ ≤ X.M x y t₂ ht₂ := by
  by_cases heq : t₁ = t₂
  · rw [X.M_proof_irrel x y ht₁ ht₂ heq]; exact Real.le_refl _
  · have hlt : t₁ < t₂ := Real.lt_of_not_le fun h => heq (Real.le_antisymm hle h)
    have hdiff : 0 < t₂ - t₁ := Real.sub_pos.mpr hlt
    have htri := X.triangle x y y t₁ (t₂ - t₁) ht₁ hdiff
    rw [X.self_eq_one y (t₂ - t₁) hdiff, T.one_right (X.nonneg x y t₁ ht₁) (X.le_one x y t₁ ht₁)] at htri
    have hsum : t₁ + (t₂ - t₁) = t₂ := by
      rw [Real.sub_eq_add_neg, Real.add_comm t₂ (-t₁), ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
    rwa [X.M_proof_irrel x y (Real.add_pos ht₁ hdiff) ht₂ hsum] at htri

/-- George–Veeramani open ball `B(x, r, t) = {y | 1 - r < M(x, y, t)}`. -/
def OpenBall (X : FuzzyMetricSpace T) (x : X.Carrier) (r : Real) (t : Real) (ht : 0 < t) :
    X.Carrier → Prop :=
  fun y => 1 - r < X.M x y t ht

/-- Induced George–Veeramani topology `τ_M`. -/
def IsOpen (X : FuzzyMetricSpace T) (U : X.Carrier → Prop) : Prop :=
  ∀ x, U x → ∃ r : Real, ∃ t : Real, ∃ ht : 0 < t,
    0 < r ∧ r < 1 ∧ ∀ y, X.OpenBall x r t ht y → U y

/-- George & Veeramani (1994), Theorem 3.1: Every open ball `B(x, r, t)` is open in `τ_M`. -/
theorem openBall_isOpen (X : FuzzyMetricSpace T) (x : X.Carrier) (r : Real)
    (_hr0 : 0 < r) (_hr1 : r < 1) (t : Real) (ht : 0 < t) :
    X.IsOpen (X.OpenBall x r t ht) := by
  intro y hy
  -- hy : 1 - r < X.M x y t ht
  have hgap : 0 < X.M x y t ht - (1 - r) := Real.sub_pos.mpr hy
  rcases X.cont_t x y t ht (X.M x y t ht - (1 - r)) hgap with ⟨δ, hδpos, hδ⟩
  -- Pick t₀ ∈ (0, t) with |t - t₀| < δ: take d = min (half t) (half δ), t₀ = t - d
  let d := Real.min (Real.half t) (Real.half δ)
  have hd_pos : 0 < d := Real.lt_min (Real.half_pos ht) (Real.half_pos hδpos)
  have hd_lt_t : d < t := Real.lt_of_le_of_lt (Real.min_le_left _ _) (Real.half_lt_self ht)
  have hd_lt_δ : d < δ := Real.lt_of_le_of_lt (Real.min_le_right _ _) (Real.half_lt_self hδpos)
  let t₀ := t - d
  have ht₀ : 0 < t₀ := Real.sub_pos.mpr hd_lt_t
  have hdiff_t : t - t₀ = d := Real.sub_sub_self_cancel t d
  have habs_t : Real.abs (t - t₀) < δ := by
    rw [hdiff_t]
    exact Real.abs_lt.mpr ⟨Real.lt_trans (by have := Real.neg_lt_neg hδpos; rwa [Real.neg_zero] at this) hd_pos, hd_lt_δ⟩
  have hMt₀_near := hδ t₀ ht₀ habs_t
  have hr₀_gt : 1 - r < X.M x y t₀ ht₀ := by
    have hlt := (Real.abs_lt.mp hMt₀_near).2
    have h1 := Real.add_lt_add_left (-(X.M x y t ht)) hlt
    rw [Real.sub_eq_add_neg (X.M x y t ht), Real.sub_eq_add_neg (X.M x y t ht),
        ← Real.add_assoc, ← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.zero_add] at h1
    have h2 := Real.neg_lt_neg h1
    rwa [Real.neg_neg, Real.neg_neg] at h2
  -- Now r₀ = X.M x y t₀ ht₀ > 1 - r, and T.op r₀ 1 = r₀ > 1 - r
  let r₀ := X.M x y t₀ ht₀
  have hr₀_0 : 0 ≤ r₀ := X.nonneg x y t₀ ht₀
  have hr₀_1 : r₀ ≤ 1 := X.le_one x y t₀ ht₀
  have hgap2 : 0 < r₀ - (1 - r) := Real.sub_pos.mpr hr₀_gt
  rcases T.cont hr₀_0 hr₀_1 (Real.le_of_lt Real.zero_lt_one) (Real.le_refl 1) hgap2 with ⟨η, hηpos, hη⟩
  -- Pick s = min (half η) (half 1) ∈ (0, 1) with s < η
  let s := Real.min (Real.half η) (Real.half 1)
  have hs0 : 0 < s := Real.lt_min (Real.half_pos hηpos) (Real.half_pos Real.zero_lt_one)
  have hs1 : s < 1 := Real.lt_of_le_of_lt (Real.min_le_right _ _) (Real.half_lt_self Real.zero_lt_one)
  have hs_lt_η : s < η := Real.lt_of_le_of_lt (Real.min_le_left _ _) (Real.half_lt_self hηpos)
  refine ⟨s, d, hd_pos, hs0, hs1, ?_⟩
  intro z hz
  -- hz : 1 - s < X.M y z d hd_pos
  have h1s_0 : 0 ≤ 1 - s := Real.le_of_lt (Real.sub_pos.mpr hs1)
  have h1s_1 : 1 - s ≤ 1 := by
    have := Real.sub_le_sub_left (a := (1 : Real)) (Real.le_of_lt hs0)
    rwa [Real.sub_zero] at this
  have habs_r₀ : Real.abs (r₀ - r₀) < η := by rw [Real.abs_sub_self]; exact hηpos
  have habs_s : Real.abs (1 - (1 - s)) < η := by
    rw [Real.sub_sub_self_cancel]
    exact Real.abs_lt.mpr ⟨Real.lt_trans (by have := Real.neg_lt_neg hηpos; rwa [Real.neg_zero] at this) hs0, hs_lt_η⟩
  have hop_near := hη hr₀_0 hr₀_1 h1s_0 h1s_1 habs_r₀ habs_s
  rw [T.one_right hr₀_0 hr₀_1] at hop_near
  have hop_gt : 1 - r < T.op r₀ (1 - s) := by
    have hlt := (Real.abs_lt.mp hop_near).2
    have h1 := Real.add_lt_add_left (-r₀) hlt
    rw [Real.sub_eq_add_neg r₀ (T.op r₀ (1 - s)), Real.sub_eq_add_neg r₀ (1 - r),
        ← Real.add_assoc, ← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.zero_add] at h1
    have h2 := Real.neg_lt_neg h1
    rwa [Real.neg_neg, Real.neg_neg] at h2
  have hmono : T.op r₀ (1 - s) ≤ T.op r₀ (X.M y z d hd_pos) :=
    T.mono hr₀_0 hr₀_1 h1s_0 h1s_1 hr₀_0 hr₀_1 (X.nonneg y z d hd_pos) (X.le_one y z d hd_pos)
      (Real.le_refl r₀) (Real.le_of_lt hz)
  have htri := X.triangle x y z t₀ d ht₀ hd_pos
  have hsum : t₀ + d = t := by
    show (t - d) + d = t
    rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
  rw [X.M_proof_irrel x z (Real.add_pos ht₀ hd_pos) ht hsum] at htri
  exact Real.lt_of_lt_of_le hop_gt (Real.le_trans hmono htri)

/-- Compactness of a George–Veeramani fuzzy metric space `(X, M, *)`. -/
def IsCompact (X : FuzzyMetricSpace.{u} T) : Prop :=
  ∀ (ι : Type u) (U : ι → X.Carrier → Prop),
    (∀ i, X.IsOpen (U i)) →
    (∀ x, ∃ i, U i x) →
    ∃ L : List ι, ∀ x, ∃ i ∈ L, U i x

/-- Finiteness of a fuzzy metric space (carrier covered by a finite list). -/
def IsFinite (X : FuzzyMetricSpace.{u} T) : Prop :=
  ∃ L : List X.Carrier, ∀ x : X.Carrier, x ∈ L

/-- Stationarity (Savchenko & Zarichnyi, 2015, p. 111): `M` does not depend on `t`. -/
def IsStationary (X : FuzzyMetricSpace.{u} T) : Prop :=
  ∀ (x y : X.Carrier) (t₁ t₂ : Real) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂),
    X.M x y t₁ ht₁ = X.M x y t₂ ht₂

end FuzzyMetricSpace

/-- A nonempty compact George–Veeramani fuzzy metric space (an element of `CFM`). -/
structure CompactFMS.{u} (T : ContinuousTNorm) where
  space : FuzzyMetricSpace.{u} T
  nonempty : Nonempty space.Carrier
  compact : space.IsCompact

/-! ## Section 4: Hausdorff (`M_H`) and Gromov–Hausdorff (`M_GH`) Fuzzy Metrics -/

section HausdorffGromovHausdorff

variable {T : ContinuousTNorm}

/-- Isometric embedding between two fuzzy metric spaces with the same continuous t-norm `T`. -/
def IsIsometricEmbedding (X : FuzzyMetricSpace.{u} T) (Z : FuzzyMetricSpace.{v} T)
    (F : X.Carrier → Z.Carrier) : Prop :=
  ∀ (x₁ x₂ : X.Carrier) (t : Real) (ht : 0 < t),
    Z.M (F x₁) (F x₂) t ht = X.M x₁ x₂ t ht

/-- Point-to-set fuzzy distance `M(x, B, t) = sup_{y ∈ B} M(x, y, t)`. -/
noncomputable def distPtSet (Z : FuzzyMetricSpace.{u} T) (x : Z.Carrier)
    (B : Z.Carrier → Prop) (hB : ∃ y, B y) (t : Real) (ht : 0 < t) : Real :=
  Real.sSup (fun v => ∃ y, B y ∧ v = Z.M x y t ht)
    (let ⟨y, hy⟩ := hB; ⟨Z.M x y t ht, y, hy, rfl⟩)
    ⟨1, fun _ ⟨y, _, heq⟩ => heq ▸ Z.le_one x y t ht⟩

theorem distPtSet_nonneg (Z : FuzzyMetricSpace.{u} T) (x : Z.Carrier)
    (B : Z.Carrier → Prop) (hB : ∃ y, B y) (t : Real) (ht : 0 < t) :
    0 ≤ distPtSet Z x B hB t ht := by
  rcases hB with ⟨y, hy⟩
  exact Real.le_trans (Z.nonneg x y t ht) (Real.le_sSup _ _ ⟨y, hy, rfl⟩)

theorem distPtSet_le_one (Z : FuzzyMetricSpace.{u} T) (x : Z.Carrier)
    (B : Z.Carrier → Prop) (hB : ∃ y, B y) (t : Real) (ht : 0 < t) :
    distPtSet Z x B hB t ht ≤ 1 :=
  Real.sSup_le _ _ (fun _ ⟨y, _, heq⟩ => heq ▸ Z.le_one x y t ht)

theorem le_distPtSet (Z : FuzzyMetricSpace.{u} T) (x : Z.Carrier)
    (B : Z.Carrier → Prop) (hB : ∃ y, B y) (t : Real) (ht : 0 < t)
    {y : Z.Carrier} (hy : B y) :
    Z.M x y t ht ≤ distPtSet Z x B hB t ht :=
  Real.le_sSup _ _ ⟨y, hy, rfl⟩

/-- Directed Hausdorff fuzzy distance `inf_{x ∈ A} M(x, B, t)`. -/
noncomputable def dirHausdorff (Z : FuzzyMetricSpace.{u} T)
    (A B : Z.Carrier → Prop) (hA : ∃ x, A x) (hB : ∃ y, B y) (t : Real) (ht : 0 < t) : Real :=
  Real.sInf (fun v => ∃ x, A x ∧ v = distPtSet Z x B hB t ht)
    (let ⟨x, hx⟩ := hA; ⟨distPtSet Z x B hB t ht, x, hx, rfl⟩)
    ⟨0, fun _ ⟨x, _, heq⟩ => heq ▸ distPtSet_nonneg Z x B hB t ht⟩

theorem dirHausdorff_le_one (Z : FuzzyMetricSpace.{u} T)
    (A B : Z.Carrier → Prop) (hA : ∃ x, A x) (hB : ∃ y, B y) (t : Real) (ht : 0 < t) :
    dirHausdorff Z A B hA hB t ht ≤ 1 := by
  rcases hA with ⟨x, hx⟩
  exact Real.le_trans (Real.sInf_le _ _ ⟨x, hx, rfl⟩) (distPtSet_le_one Z x B hB t ht)

theorem le_dirHausdorff (Z : FuzzyMetricSpace.{u} T)
    (A B : Z.Carrier → Prop) (hA : ∃ x, A x) (hB : ∃ y, B y) (t : Real) (ht : 0 < t)
    {c : Real} (hc : ∀ x, A x → c ≤ distPtSet Z x B hB t ht) :
    c ≤ dirHausdorff Z A B hA hB t ht :=
  Real.le_sInf _ _ (fun _ ⟨x, hx, heq⟩ => heq ▸ hc x hx)

/-- Hausdorff fuzzy metric `M_H(A, B, t)` (Rodríguez-López & Romaguera, 2004). -/
noncomputable def M_H (Z : FuzzyMetricSpace.{u} T)
    (A B : Z.Carrier → Prop) (hA : ∃ x, A x) (hB : ∃ y, B y) (t : Real) (ht : 0 < t) : Real :=
  Real.min (dirHausdorff Z A B hA hB t ht) (dirHausdorff Z B A hB hA t ht)

theorem M_H_le_one (Z : FuzzyMetricSpace.{u} T)
    (A B : Z.Carrier → Prop) (hA : ∃ x, A x) (hB : ∃ y, B y) (t : Real) (ht : 0 < t) :
    M_H Z A B hA hB t ht ≤ 1 :=
  Real.le_trans (Real.min_le_left _ _) (dirHausdorff_le_one Z A B hA hB t ht)

/-- Image predicate of a map `F : α → β`. -/
def SetImage {α : Type u} {β : Type v} (F : α → β) : β → Prop :=
  fun z => ∃ x, F x = z

theorem setImage_nonempty {α : Type u} {β : Type v} (hα : Nonempty α) (F : α → β) :
    ∃ z, SetImage F z :=
  let ⟨x⟩ := hα; ⟨F x, x, rfl⟩

/-- The set of achievable Hausdorff distances for `M_GH(X₁, X₂, t)` (Savchenko & Zarichnyi, 2015, p. 111). -/
def GHSet (X₁ X₂ : CompactFMS.{u} T) (t : Real) (ht : 0 < t) : Real → Prop :=
  fun v => ∃ (Z : FuzzyMetricSpace.{u} T)
             (F₁ : X₁.space.Carrier → Z.Carrier)
             (F₂ : X₂.space.Carrier → Z.Carrier),
    IsIsometricEmbedding X₁.space Z F₁ ∧
    IsIsometricEmbedding X₂.space Z F₂ ∧
    v = M_H Z (SetImage F₁) (SetImage F₂)
          (setImage_nonempty X₁.nonempty F₁) (setImage_nonempty X₂.nonempty F₂) t ht

theorem GHSet_bdd (X₁ X₂ : CompactFMS.{u} T) (t : Real) (ht : 0 < t) :
    ∃ b : Real, ∀ v, GHSet X₁ X₂ t ht v → v ≤ b :=
  ⟨1, fun _ ⟨Z, _, _, _, _, hv⟩ => hv ▸ M_H_le_one Z _ _ _ _ t ht⟩

/-- Fuzzy Gromov–Hausdorff distance `M_GH(X₁, X₂, t)` (Savchenko & Zarichnyi, 2015, p. 111),
    defined as `sup { M_H(F₁(X₁), F₂(X₂), t) | Fᵢ : Xᵢ → Z isometric embeddings }`
    whenever at least one common ambient space `Z` exists. -/
noncomputable def M_GH (X₁ X₂ : CompactFMS.{u} T) (t : Real) (ht : 0 < t)
    (hne : ∃ v, GHSet X₁ X₂ t ht v) : Real :=
  Real.sSup (GHSet X₁ X₂ t ht) hne (GHSet_bdd X₁ X₂ t ht)

theorem le_M_GH {X₁ X₂ : CompactFMS.{u} T} {t : Real} {ht : 0 < t}
    (hne : ∃ v, GHSet X₁ X₂ t ht v)
    (Z : FuzzyMetricSpace.{u} T)
    (F₁ : X₁.space.Carrier → Z.Carrier) (F₂ : X₂.space.Carrier → Z.Carrier)
    (hF₁ : IsIsometricEmbedding X₁.space Z F₁) (hF₂ : IsIsometricEmbedding X₂.space Z F₂) :
    M_H Z (SetImage F₁) (SetImage F₂)
      (setImage_nonempty X₁.nonempty F₁) (setImage_nonempty X₂.nonempty F₂) t ht ≤
    M_GH X₁ X₂ t ht hne :=
  Real.le_sSup _ _ ⟨Z, F₁, F₂, hF₁, hF₂, rfl⟩

theorem M_GH_le {X₁ X₂ : CompactFMS.{u} T} {t : Real} {ht : 0 < t}
    (hne : ∃ v, GHSet X₁ X₂ t ht v) {b : Real}
    (hb : ∀ (Z : FuzzyMetricSpace.{u} T)
            (F₁ : X₁.space.Carrier → Z.Carrier) (F₂ : X₂.space.Carrier → Z.Carrier),
      IsIsometricEmbedding X₁.space Z F₁ → IsIsometricEmbedding X₂.space Z F₂ →
      M_H Z (SetImage F₁) (SetImage F₂)
        (setImage_nonempty X₁.nonempty F₁) (setImage_nonempty X₂.nonempty F₂) t ht ≤ b) :
    M_GH X₁ X₂ t ht hne ≤ b :=
  Real.sSup_le _ _ (fun _ ⟨Z, F₁, F₂, hF₁, hF₂, hv⟩ => hv ▸ hb Z F₁ F₂ hF₁ hF₂)

end HausdorffGromovHausdorff

/-! ## Section 5: Theorem 2 — Affirmative Resolution of Question 2
(Savchenko & Zarichnyi, 2015, p. 111: "Is the space of finite fuzzy metric spaces dense in CFM?") -/

section Question2

variable {T : ContinuousTNorm}

/-- Restriction of a fuzzy metric space `X` to a finite nonempty list `L` of points. -/
def finiteSubspace (X : FuzzyMetricSpace.{u} T) (L : List X.Carrier) : FuzzyMetricSpace.{u} T where
  Carrier := {x : X.Carrier // x ∈ L}
  M := fun x y t ht => X.M x.val y.val t ht
  pos := fun x y t ht => X.pos x.val y.val t ht
  le_one := fun x y t ht => X.le_one x.val y.val t ht
  eq_one_iff := fun x y t ht => by
    rw [X.eq_one_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  symm := fun x y t ht => X.symm x.val y.val t ht
  triangle := fun x y z t s ht hs => X.triangle x.val y.val z.val t s ht hs
  cont_t := fun x y t ht ε hε => X.cont_t x.val y.val t ht ε hε

private def attachList {α : Type u} (L : List α) : List {x : α // x ∈ L} :=
  L.attach

private theorem mem_attachList {α : Type u} (L : List α) (x : {y : α // y ∈ L}) :
    x ∈ attachList L :=
  List.mem_attach L x

theorem finiteSubspace_isFinite (X : FuzzyMetricSpace.{u} T) (L : List X.Carrier) :
    (finiteSubspace X L).IsFinite :=
  ⟨attachList L, fun x => mem_attachList L x⟩

theorem finiteSubspace_isCompact (X : FuzzyMetricSpace.{u} T) (L : List X.Carrier) :
    (finiteSubspace X L).IsCompact := by
  intro ι U _ hcov
  -- By induction on any list K of elements of finiteSubspace X L, we can cover K by finitely many indices
  have hcover : ∀ K : List (finiteSubspace X L).Carrier,
      ∃ I : List ι, ∀ x ∈ K, ∃ i ∈ I, U i x := by
    intro K
    induction K with
    | nil => exact ⟨[], fun _ hx => nomatch hx⟩
    | cons a as ih =>
      rcases hcov a with ⟨ia, hia⟩
      rcases ih with ⟨I, hI⟩
      refine ⟨ia :: I, ?_⟩
      intro x hx
      cases hx with
      | head => exact ⟨ia, List.Mem.head I, hia⟩
      | tail _ hmem =>
        rcases hI x hmem with ⟨i, hi, hui⟩
        exact ⟨i, List.Mem.tail ia hi, hui⟩
  rcases hcover (attachList L) with ⟨I, hI⟩
  exact ⟨I, fun x => hI x (mem_attachList L x)⟩

theorem finiteSubspace_isStationary (X : FuzzyMetricSpace.{u} T) (L : List X.Carrier)
    (hstat : X.IsStationary) : (finiteSubspace X L).IsStationary :=
  fun x y t₁ t₂ ht₁ ht₂ => hstat x.val y.val t₁ t₂ ht₁ ht₂

/-- **Theorem 2 (Affirmative Resolution of Question 2, Topological Density):**
    For EVERY continuous t-norm `T`, EVERY nonempty compact fuzzy metric space `X`,
    EVERY `r ∈ (0, 1)`, and EVERY `t > 0`, there exists a finite nonempty compact fuzzy
    metric space `F` (with `F` stationary whenever `X` is stationary) such that
    `1 - r < M_GH(X, F, t)`. -/
theorem finite_fms_dense_in_CFM (X : CompactFMS.{u} T)
    (r : Real) (hr0 : 0 < r) (hr1 : r < 1) (t : Real) (ht : 0 < t) :
    ∃ (F : CompactFMS.{u} T) (hne : ∃ v, GHSet X F t ht v),
      F.space.IsFinite ∧
      (X.space.IsStationary → F.space.IsStationary) ∧
      1 - r < M_GH X F t ht hne := by
  let r' := Real.half r
  have hr'0 : 0 < r' := Real.half_pos hr0
  have hr'_lt_r : r' < r := Real.half_lt_self hr0
  have hr'1 : r' < 1 := Real.lt_trans hr'_lt_r hr1
  -- Open cover of X by open balls B(x, r/2, t)
  let U : X.space.Carrier → X.space.Carrier → Prop :=
    fun c y => X.space.OpenBall c r' t ht y
  have hU_open : ∀ c, X.space.IsOpen (U c) :=
    fun c => X.space.openBall_isOpen c r' hr'0 hr'1 t ht
  have hU_cov : ∀ y, ∃ c, U c y := by
    intro y
    refine ⟨y, ?_⟩
    show 1 - r' < X.space.M y y t ht
    rw [X.space.self_eq_one y t ht]
    have h1 := Real.sub_lt_sub_left (a := (1 : Real)) hr'0
    rwa [Real.sub_eq_add_neg 1 0, ← Real.ofQ_zero, ← Real.ofQ_neg,
         Real.ofQ_eq_of_eqv (by show (-0 : Int) * 1 = 0 * 1; omega : Q.eqv (-0) 0),
         Real.ofQ_zero, Real.add_zero] at h1
  rcases X.compact X.space.Carrier U hU_open hU_cov with ⟨L, hL⟩
  -- L is nonempty because X is nonempty
  have hL_ne : Nonempty (finiteSubspace X.space L).Carrier := by
    rcases X.nonempty with ⟨x₀⟩
    rcases hL x₀ with ⟨c, hcL, _⟩
    exact ⟨⟨c, hcL⟩⟩
  let F : CompactFMS.{u} T :=
    { space := finiteSubspace X.space L
      nonempty := hL_ne
      compact := finiteSubspace_isCompact X.space L }
  -- Isometric embeddings into Z = X.space: id and Subtype.val
  have hid : IsIsometricEmbedding X.space X.space id := fun _ _ _ _ => rfl
  have hincl : IsIsometricEmbedding F.space X.space Subtype.val := fun _ _ _ _ => rfl
  have hne : ∃ v, GHSet X F t ht v :=
    ⟨M_H X.space (SetImage id) (SetImage Subtype.val)
       (setImage_nonempty X.nonempty id) (setImage_nonempty F.nonempty Subtype.val) t ht,
     X.space, id, Subtype.val, hid, hincl, rfl⟩
  refine ⟨F, hne, finiteSubspace_isFinite X.space L, finiteSubspace_isStationary X.space L, ?_⟩
  -- Show 1 - r < 1 - r' ≤ M_H(X, F, t) ≤ M_GH(X, F, t)
  have h1r_lt : 1 - r < 1 - r' := Real.sub_lt_sub_left hr'_lt_r
  have hMH_ge : 1 - r' ≤ M_H X.space (SetImage id) (SetImage Subtype.val)
      (setImage_nonempty X.nonempty id) (setImage_nonempty F.nonempty Subtype.val) t ht := by
    apply Real.le_min
    · -- dirHausdorff X F ≥ 1 - r'
      apply le_dirHausdorff
      intro x _
      rcases hL x with ⟨c, hcL, hcx⟩
      have hsym : 1 - r' < X.space.M x c t ht := by
        rw [X.space.symm x c t ht]; exact hcx
      exact Real.le_trans (Real.le_of_lt hsym)
        (le_distPtSet X.space x (SetImage Subtype.val) _ t ht ⟨⟨c, hcL⟩, rfl⟩)
    · -- dirHausdorff F X = 1 ≥ 1 - r'
      apply le_dirHausdorff
      intro y hy
      have h1 : X.space.M y y t ht = 1 := X.space.self_eq_one y t ht
      have hle1 : 1 - r' ≤ 1 := by
        have := Real.sub_le_sub_left (a := (1 : Real)) (Real.le_of_lt hr'0)
        rwa [Real.sub_eq_add_neg 1 0, ← Real.ofQ_zero, ← Real.ofQ_neg,
             Real.ofQ_eq_of_eqv (by show (-0 : Int) * 1 = 0 * 1; omega : Q.eqv (-0) 0),
             Real.ofQ_zero, Real.add_zero] at this
      exact Real.le_trans hle1
        (h1 ▸ le_distPtSet X.space y (SetImage id) _ t ht ⟨y, rfl⟩)
  exact Real.lt_of_lt_of_le h1r_lt (Real.le_trans hMH_ge (le_M_GH hne X.space id Subtype.val hid hincl))

/-- **Theorem 2b (Sequential Density of Finite Fuzzy Metric Spaces in `CFM`):**
    Every nonempty compact fuzzy metric space `X` is the `M_GH`-limit of a sequence of
    finite nonempty fuzzy metric spaces `(F_n)` (stationary whenever `X` is stationary):
    for every `ε > 0` and `t > 0`, there exists `N` such that `1 - ε < M_GH(X, F_n, t)`
    for all `n ≥ N`. -/
theorem finite_fms_seq_dense_in_CFM (X : CompactFMS.{u} T) :
    ∃ F : Nat → CompactFMS.{u} T,
      (∀ n, (F n).space.IsFinite) ∧
      (X.space.IsStationary → ∀ n, (F n).space.IsStationary) ∧
      (∀ (n : Nat) (t : Real) (ht : 0 < t), ∃ v, GHSet X (F n) t ht v) ∧
      (∀ (ε : Real), 0 < ε → ∀ (t : Real) (ht : 0 < t),
        ∃ N : Nat, ∀ (n : Nat), N ≤ n →
          ∀ (hne : ∃ v, GHSet X (F n) t ht v), 1 - ε < M_GH X (F n) t ht hne) := by
  -- For each n, construct Fn directly along with its ambient witness
  have hstep : ∀ n : Nat,
      ∃ (Fn : CompactFMS.{u} T),
        Fn.space.IsFinite ∧
        (X.space.IsStationary → Fn.space.IsStationary) ∧
        (∀ (t : Real) (ht : 0 < t), ∃ v, GHSet X Fn t ht v) ∧
        (∀ (t : Real) (ht : 0 < t),
          Real.ofQ (Q.mkFrac 1 (n + 1) (Nat.succ_pos n)) ≤ t →
          ∀ (hne : ∃ v, GHSet X Fn t ht v),
            1 - Real.ofQ (Q.mkFrac 1 (n + 2) (Nat.succ_pos (n + 1))) < M_GH X Fn t ht hne) := by
    intro n
    let rn := Real.ofQ (Q.mkFrac 1 (n + 2) (Nat.succ_pos (n + 1)))
    let tn := Real.ofQ (Q.mkFrac 1 (n + 1) (Nat.succ_pos n))
    have hrn0 : 0 < rn := Real.ofQ_lt_iff.mpr (by show (0 : Int) * ((n + 2 : Nat) : Int) < 1 * 1; omega)
    have hrn1 : rn < 1 := Real.ofQ_lt_iff.mpr (by show (1 : Int) * 1 < 1 * ((n + 2 : Nat) : Int); omega)
    have htn0 : 0 < tn := Real.ofQ_lt_iff.mpr (by show (0 : Int) * ((n + 1 : Nat) : Int) < 1 * 1; omega)
    let r' := Real.half rn
    have hr'0 : 0 < r' := Real.half_pos hrn0
    have hr'_lt : r' < rn := Real.half_lt_self hrn0
    have hr'1 : r' < 1 := Real.lt_trans hr'_lt hrn1
    let U : X.space.Carrier → X.space.Carrier → Prop := fun c y => X.space.OpenBall c r' tn htn0 y
    have hU_open : ∀ c, X.space.IsOpen (U c) := fun c => X.space.openBall_isOpen c r' hr'0 hr'1 tn htn0
    have hU_cov : ∀ y, ∃ c, U c y := by
      intro y; refine ⟨y, ?_⟩
      show 1 - r' < X.space.M y y tn htn0
      rw [X.space.self_eq_one y tn htn0]
      have h1 := Real.sub_lt_sub_left (a := (1 : Real)) hr'0
      rwa [Real.sub_zero] at h1
    rcases X.compact X.space.Carrier U hU_open hU_cov with ⟨L, hL⟩
    have hL_ne : Nonempty (finiteSubspace X.space L).Carrier := by
      rcases X.nonempty with ⟨x₀⟩
      rcases hL x₀ with ⟨c, hcL, _⟩
      exact ⟨⟨c, hcL⟩⟩
    let Fn : CompactFMS.{u} T :=
      { space := finiteSubspace X.space L
        nonempty := hL_ne
        compact := finiteSubspace_isCompact X.space L }
    have hid : IsIsometricEmbedding X.space X.space id := fun _ _ _ _ => rfl
    have hincl : IsIsometricEmbedding Fn.space X.space Subtype.val := fun _ _ _ _ => rfl
    refine ⟨Fn, finiteSubspace_isFinite X.space L, finiteSubspace_isStationary X.space L,
      fun t ht => ⟨_, X.space, id, Subtype.val, hid, hincl, rfl⟩, ?_⟩
    intro t ht hle hne
    have h1r_lt : 1 - rn < 1 - r' := Real.sub_lt_sub_left hr'_lt
    have hMH_ge : 1 - r' ≤ M_H X.space (SetImage id) (SetImage Subtype.val)
        (setImage_nonempty X.nonempty id) (setImage_nonempty Fn.nonempty Subtype.val) t ht := by
      apply Real.le_min
      · apply le_dirHausdorff
        intro x _
        rcases hL x with ⟨c, hcL, hcx⟩
        have hsym : 1 - r' < X.space.M x c tn htn0 := by rw [X.space.symm x c tn htn0]; exact hcx
        have hmono : X.space.M x c tn htn0 ≤ X.space.M x c t ht := X.space.mono_t x c htn0 ht hle
        exact Real.le_trans (Real.le_of_lt (Real.lt_of_lt_of_le hsym hmono))
          (le_distPtSet X.space x (SetImage Subtype.val) _ t ht ⟨⟨c, hcL⟩, rfl⟩)
      · apply le_dirHausdorff
        intro y _
        have h1 : X.space.M y y t ht = 1 := X.space.self_eq_one y t ht
        have hle1 : 1 - r' ≤ 1 := by
          have := Real.sub_le_sub_left (a := (1 : Real)) (Real.le_of_lt hr'0)
          rwa [Real.sub_zero] at this
        exact Real.le_trans hle1 (h1 ▸ le_distPtSet X.space y (SetImage id) _ t ht ⟨y, rfl⟩)
    exact Real.lt_of_lt_of_le h1r_lt (Real.le_trans hMH_ge (le_M_GH hne X.space id Subtype.val hid hincl))
  let F : Nat → CompactFMS.{u} T := fun n => Classical.choose (hstep n)
  have hF_spec := fun n => Classical.choose_spec (hstep n)
  refine ⟨F,
    fun n => (hF_spec n).1,
    fun hst n => (hF_spec n).2.1 hst,
    fun n t ht => (hF_spec n).2.2.1 t ht,
    ?_⟩
  intro ε hε t ht
  rcases Real.archimedean hε with ⟨N₁, hN₁, hε1⟩
  rcases Real.archimedean ht with ⟨N₂, hN₂, ht1⟩
  refine ⟨N₁ + N₂, ?_⟩
  intro n hn hne
  have htn_le : Real.ofQ (Q.mkFrac 1 (n + 1) (Nat.succ_pos n)) ≤ t := by
    have hq : Q.mkFrac 1 (n + 1) (Nat.succ_pos n) ≤ Q.mkFrac 1 N₂ hN₂ := by
      show (1 : Int) * (N₂ : Int) ≤ (1 : Int) * ((n + 1 : Nat) : Int); omega
    exact Real.le_trans (Real.ofQ_le_iff.mpr hq) (Real.le_of_lt ht1)
  have hrn_lt : Real.ofQ (Q.mkFrac 1 (n + 2) (Nat.succ_pos (n + 1))) < ε := by
    have hq : Q.mkFrac 1 (n + 2) (Nat.succ_pos (n + 1)) ≤ Q.mkFrac 1 N₁ hN₁ := by
      show (1 : Int) * (N₁ : Int) ≤ (1 : Int) * ((n + 2 : Nat) : Int); omega
    exact Real.lt_of_le_of_lt (Real.ofQ_le_iff.mpr hq) hε1
  have h1 := (hF_spec n).2.2.2 t ht htn_le hne
  exact Real.lt_trans (Real.sub_lt_sub_left hrn_lt) h1

end Question2

/-! ## Section 6: Theorem 1 — Disproof of the Completability Conjecture for `CFM`
(Savchenko & Zarichnyi, 2015, p. 111: "One can also conjecture that the fuzzy metric space
CFM is completable ... and the elements of its completion can be naturally described as
complete separable fuzzy metric spaces.") -/

section CompletabilityDisproof

variable {T : ContinuousTNorm}

/-- Convergence of a sequence in a George–Veeramani fuzzy metric space (George & Veeramani, 1994, Thm 3.11). -/
def Converges (Y : FuzzyMetricSpace.{u} T) (x : Nat → Y.Carrier) (lim : Y.Carrier) : Prop :=
  ∀ (ε : Real), 0 < ε → ∀ (t : Real) (ht : 0 < t),
    ∃ N : Nat, ∀ n : Nat, N ≤ n → 1 - ε < Y.M (x n) lim t ht

/-- Cauchy sequence in a George–Veeramani fuzzy metric space (George & Veeramani, 1994, Def 3.13). -/
def IsCauchy (Y : FuzzyMetricSpace.{u} T) (x : Nat → Y.Carrier) : Prop :=
  ∀ (ε : Real), 0 < ε → ∀ (t : Real) (ht : 0 < t),
    ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m → 1 - ε < Y.M (x n) (x m) t ht

/-- Completeness of a George–Veeramani fuzzy metric space. -/
def IsComplete (Y : FuzzyMetricSpace.{u} T) : Prop :=
  ∀ x : Nat → Y.Carrier, IsCauchy Y x → ∃ lim : Y.Carrier, Converges Y x lim

/-! ### 6.1: Rational level separation for an arbitrary continuous t-norm -/

theorem exists_rational_levels (T : ContinuousTNorm) :
    ∃ (α γ β : Q),
      (0 : Q) < α ∧ α < γ ∧ γ < β ∧ β < (1 : Q) ∧
      Real.ofQ α < T.op (Real.ofQ γ) (Real.ofQ γ) := by
  have h10 : (0 : Real) ≤ 1 := Real.le_of_lt Real.zero_lt_one
  have hhalf_pos : (0 : Real) < Real.ofQ Q.half := Real.ofQ_lt_iff.mpr Q.half_pos
  rcases T.cont h10 (Real.le_refl 1) h10 (Real.le_refl 1) hhalf_pos with ⟨δ, hδpos, hδ⟩
  -- Pick γ ∈ (max(0, 1 - δ), 1)
  let lo := Real.max 0 (1 - δ)
  have hlo_lt_1 : lo < 1 := Real.max_lt Real.zero_lt_one (by
    have h := Real.sub_lt_sub_left (a := (1 : Real)) hδpos
    rwa [Real.sub_zero] at h)
  rcases Real.exists_Q_between hlo_lt_1 with ⟨γ, hlo_γ, hγ_1⟩
  rcases Real.exists_Q_between hγ_1 with ⟨β, hγ_β, hβ_1⟩
  have hγ_pos : (0 : Real) < Real.ofQ γ := Real.lt_of_le_of_lt (Real.le_max_left _ _) hlo_γ
  have hmin_pos : (0 : Real) < Real.min (Real.ofQ γ) (Real.ofQ Q.half) :=
    Real.lt_min hγ_pos hhalf_pos
  rcases Real.exists_Q_between hmin_pos with ⟨α, h0_α, hα_min⟩
  have hγ0 : (0 : Real) ≤ Real.ofQ γ := Real.le_of_lt hγ_pos
  have hγ1 : Real.ofQ γ ≤ 1 := Real.le_of_lt hγ_1
  have h1mγ_lt_δ : Real.abs (1 - Real.ofQ γ) < δ := by
    have hpos : 0 < 1 - Real.ofQ γ := Real.sub_pos.mpr hγ_1
    have hlt : 1 - Real.ofQ γ < δ := by
      have h1 : 1 - δ < Real.ofQ γ := Real.lt_of_le_of_lt (Real.le_max_right _ _) hlo_γ
      have h2 := Real.sub_lt_sub_left (a := (1 : Real)) h1
      rwa [Real.sub_sub_self_cancel] at h2
    exact Real.abs_lt.mpr ⟨Real.lt_trans (by have := Real.neg_lt_neg hδpos; rwa [Real.neg_zero] at this) hpos, hlt⟩
  have hnear := hδ hγ0 hγ1 hγ0 hγ1 h1mγ_lt_δ h1mγ_lt_δ
  rw [T.one_right h10 (Real.le_refl 1)] at hnear
  have hTγγ_gt : Real.ofQ Q.half < T.op (Real.ofQ γ) (Real.ofQ γ) := by
    have hlt := (Real.abs_lt.mp hnear).2
    -- 1 - T.op γ γ < 1/2 implies 1/2 < T.op γ γ
    have hhalf_eq : (1 : Real) - Real.ofQ Q.half = Real.ofQ Q.half := by
      rw [← Real.ofQ_one, ← Real.ofQ_sub]
      exact Real.ofQ_eq_of_eqv (by show (1 * 2 + (-1) * 1) * 2 = 1 * (1 * 2); omega)
    rw [← hhalf_eq] at hlt
    have h1 := Real.add_lt_add_left (-(1 : Real)) hlt
    rw [Real.sub_eq_add_neg 1 (T.op (Real.ofQ γ) (Real.ofQ γ)), Real.sub_eq_add_neg 1 (Real.ofQ Q.half),
        ← Real.add_assoc, ← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.zero_add] at h1
    have h2 := Real.neg_lt_neg h1
    rwa [Real.neg_neg, Real.neg_neg] at h2
  exact ⟨α, γ, β,
    Real.ofQ_lt_iff.mp h0_α,
    Real.ofQ_lt_iff.mp (Real.lt_of_lt_of_le hα_min (Real.min_le_left _ _)),
    Real.ofQ_lt_iff.mp hγ_β,
    Real.ofQ_lt_iff.mp hβ_1,
    Real.lt_trans (Real.lt_of_lt_of_le hα_min (Real.min_le_right _ _)) hTγγ_gt⟩

/-! ### 6.2: Lipschitz continuous piecewise-linear ramp function -/

private theorem abs_max_zero_sub_le (x y : Real) :
    Real.abs (Real.max 0 x - Real.max 0 y) ≤ Real.abs (x - y) := by
  have h1 : ∀ a b : Real, Real.max 0 a - Real.max 0 b ≤ Real.abs (a - b) := by
    intro a b
    rcases Real.le_total 0 a with ha | ha
    · have hma : Real.max 0 a = a := Real.le_antisymm (Real.max_le ha (Real.le_refl a)) (Real.le_max_right 0 a)
      rw [hma]
      have hmb : b ≤ Real.max 0 b := Real.le_max_right 0 b
      exact Real.le_trans (Real.sub_le_sub_left hmb) (Real.le_abs_self (a - b))
    · have hma : Real.max 0 a = 0 := Real.le_antisymm (Real.max_le (Real.le_refl 0) ha) (Real.le_max_left 0 a)
      rw [hma]
      have hmb : 0 ≤ Real.max 0 b := Real.le_max_left 0 b
      have hle0 : (0 : Real) - Real.max 0 b ≤ 0 := by
        have := Real.sub_le_sub_left (a := (0 : Real)) hmb
        rwa [Real.sub_self] at this
      have habs0 : 0 ≤ Real.abs (a - b) := by
        rcases Real.le_total 0 (a - b) with h | h
        · exact Real.le_trans h (Real.le_abs_self _)
        · have : 0 ≤ -(a - b) := by have := Real.neg_le_neg h; rwa [Real.neg_zero] at this
          exact Real.le_trans this (Real.neg_le_abs _)
      exact Real.le_trans hle0 habs0
  apply Real.max_le (h1 x y)
  have hneg : -(Real.max 0 x - Real.max 0 y) = Real.max 0 y - Real.max 0 x := by
    have ha : (Real.max 0 x - Real.max 0 y) + (Real.max 0 y - Real.max 0 x) = 0 := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc,
          ← Real.add_assoc (-(Real.max 0 y)) (Real.max 0 y), Real.neg_add_cancel,
          Real.zero_add, Real.add_neg_cancel]
    have hb := congrArg ((-(Real.max 0 x - Real.max 0 y)) + ·) ha
    rw [← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.add_zero] at hb
    exact hb.symm
  rw [hneg, Real.abs_sub_comm]
  exact h1 y x

private theorem abs_min_const_sub_le (B x y : Real) :
    Real.abs (Real.min B x - Real.min B y) ≤ Real.abs (x - y) := by
  have h1 : ∀ a b : Real, Real.min B a - Real.min B b ≤ Real.abs (a - b) := by
    intro a b
    rcases Real.le_total b B with hb | hb
    · have hmb : Real.min B b = b := Real.le_antisymm (Real.min_le_right B b) (Real.le_min hb (Real.le_refl b))
      rw [hmb]
      exact Real.le_trans (Real.add_le_add_right (-b) (Real.min_le_right B a)) (Real.le_abs_self (a - b))
    · have hmb : Real.min B b = B := Real.le_antisymm (Real.min_le_left B b) (Real.le_min (Real.le_refl B) hb)
      rw [hmb]
      have hle0 : Real.min B a - B ≤ 0 := by
        have := Real.add_le_add_right (-B) (Real.min_le_left B a)
        rwa [Real.add_neg_cancel] at this
      have habs0 : 0 ≤ Real.abs (a - b) := by
        rcases Real.le_total 0 (a - b) with h | h
        · exact Real.le_trans h (Real.le_abs_self _)
        · have : 0 ≤ -(a - b) := by have := Real.neg_le_neg h; rwa [Real.neg_zero] at this
          exact Real.le_trans this (Real.neg_le_abs _)
      exact Real.le_trans hle0 habs0
  apply Real.max_le (h1 x y)
  have hneg : -(Real.min B x - Real.min B y) = Real.min B y - Real.min B x := by
    have ha : (Real.min B x - Real.min B y) + (Real.min B y - Real.min B x) = 0 := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc,
          ← Real.add_assoc (-(Real.min B y)) (Real.min B y), Real.neg_add_cancel,
          Real.zero_add, Real.add_neg_cancel]
    have hb := congrArg ((-(Real.min B x - Real.min B y)) + ·) ha
    rw [← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.add_zero] at hb
    exact hb.symm
  rw [hneg, Real.abs_sub_comm]
  exact h1 y x

private theorem q_divPos_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) :
    (0 : Q) < Q.divPos a b hb := by
  have h1 := Q.mul_pos_lt_mul_left ha (Q.invPos_pos b hb)
  have h0 : Q.eqv (a * 0) 0 := by show (a.num * 0) * (1 : Int) = 0 * (a * 0).denInt; grind
  exact Q.lt_of_le_of_lt (Q.eqv_iff_le_and_le.mp h0).2 h1

/-- Piecewise-linear ramp from `(a, lo)` to `(b, hi)`, constant `lo` for `s ≤ a` and `hi` for `s ≥ b`. -/
def ramp (a b lo hi : Q) (hab : a < b) (hlohi : lo < hi) (s : Real) : Real :=
  let slope := Q.divPos (hi - lo) (b - a) (Q.sub_pos_iff.mpr hab)
  let hslope : (0 : Q) < slope := q_divPos_pos (Q.sub_pos_iff.mpr hlohi) (Q.sub_pos_iff.mpr hab)
  Real.ofQ lo + Real.smulPosQ slope hslope (Real.min (Real.ofQ (b - a)) (Real.max 0 (s - Real.ofQ a)))

theorem ramp_mono {a b lo hi : Q} (hab : a < b) (hlohi : lo < hi) {s₁ s₂ : Real} (h : s₁ ≤ s₂) :
    ramp a b lo hi hab hlohi s₁ ≤ ramp a b lo hi hab hlohi s₂ := by
  unfold ramp
  apply Real.add_le_add_left
  apply Real.smulPosQ_le
  apply Real.le_min (Real.min_le_left _ _)
  exact Real.le_trans (Real.min_le_right _ _)
    (Real.max_le (Real.le_max_left _ _) (Real.le_trans (Real.add_le_add_right _ h) (Real.le_max_right _ _)))

theorem ramp_ge_lo {a b lo hi : Q} (hab : a < b) (hlohi : lo < hi) (s : Real) :
    Real.ofQ lo ≤ ramp a b lo hi hab hlohi s := by
  unfold ramp
  have h0 : (0 : Real) ≤ Real.min (Real.ofQ (b - a)) (Real.max 0 (s - Real.ofQ a)) :=
    Real.le_min (Real.le_of_lt (Real.ofQ_lt_iff.mpr (Q.sub_pos_iff.mpr hab))) (Real.le_max_left _ _)
  have hsmul : (0 : Real) ≤ Real.smulPosQ _ (q_divPos_pos (Q.sub_pos_iff.mpr hlohi) (Q.sub_pos_iff.mpr hab))
      (Real.min (Real.ofQ (b - a)) (Real.max 0 (s - Real.ofQ a))) := by
    have h1 := Real.smulPosQ_le (q_divPos_pos (Q.sub_pos_iff.mpr hlohi) (Q.sub_pos_iff.mpr hab)) h0
    rw [← Real.ofQ_zero, Real.smulPosQ_ofQ] at h1
    have hzero : Real.ofQ (Q.divPos (hi - lo) (b - a) (Q.sub_pos_iff.mpr hab) * 0) = 0 :=
      Real.ofQ_eq_of_eqv (by show ((Q.divPos (hi - lo) (b - a) _).num * 0) * (1 : Int) = 0 * _; grind)
    rwa [hzero] at h1
  have hadd := Real.add_le_add_left (Real.ofQ lo) hsmul
  rwa [Real.add_zero] at hadd

theorem ramp_le_hi {a b lo hi : Q} (hab : a < b) (hlohi : lo < hi) (s : Real) :
    ramp a b lo hi hab hlohi s ≤ Real.ofQ hi := by
  unfold ramp
  have h1 := Real.smulPosQ_le (q_divPos_pos (Q.sub_pos_iff.mpr hlohi) (Q.sub_pos_iff.mpr hab))
    (Real.min_le_left (Real.ofQ (b - a)) (Real.max 0 (s - Real.ofQ a)))
  rw [Real.smulPosQ_ofQ] at h1
  have hcancel : Real.ofQ (Q.divPos (hi - lo) (b - a) (Q.sub_pos_iff.mpr hab) * (b - a)) = Real.ofQ hi - Real.ofQ lo := by
    rw [← Real.ofQ_sub]
    exact Real.ofQ_eq_of_eqv (Q.eqv_trans (Q.mul_comm_eqv _ _) (Q.mul_divPos_left_cancel (b - a) _ (hi - lo)))
  rw [hcancel] at h1
  have h2 := Real.add_le_add_left (Real.ofQ lo) h1
  have hsum : Real.ofQ lo + (Real.ofQ hi - Real.ofQ lo) = Real.ofQ hi := by
    rw [Real.sub_eq_add_neg, Real.add_comm (Real.ofQ hi) (-(Real.ofQ lo)),
        ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
  rwa [hsum] at h2

theorem ramp_eq_lo {a b lo hi : Q} (hab : a < b) (hlohi : lo < hi) {s : Real} (hs : s ≤ Real.ofQ a) :
    ramp a b lo hi hab hlohi s = Real.ofQ lo := by
  apply Real.le_antisymm _ (ramp_ge_lo hab hlohi s)
  unfold ramp
  have hsub : s - Real.ofQ a ≤ 0 := by
    have := Real.add_le_add_right (-(Real.ofQ a)) hs
    rwa [Real.add_neg_cancel] at this
  have hmax : Real.max 0 (s - Real.ofQ a) = 0 :=
    Real.le_antisymm (Real.max_le (Real.le_refl 0) hsub) (Real.le_max_left _ _)
  have hmin : Real.min (Real.ofQ (b - a)) (Real.max 0 (s - Real.ofQ a)) ≤ 0 := by
    rw [hmax]; exact Real.min_le_right _ _
  have hsmul := Real.smulPosQ_le (q_divPos_pos (Q.sub_pos_iff.mpr hlohi) (Q.sub_pos_iff.mpr hab)) hmin
  rw [← Real.ofQ_zero, Real.smulPosQ_ofQ] at hsmul
  have hzero : Real.ofQ (Q.divPos (hi - lo) (b - a) (Q.sub_pos_iff.mpr hab) * 0) = 0 :=
    Real.ofQ_eq_of_eqv (by show ((Q.divPos (hi - lo) (b - a) _).num * 0) * (1 : Int) = 0 * _; grind)
  rw [hzero] at hsmul
  have hadd := Real.add_le_add_left (Real.ofQ lo) hsmul
  rwa [Real.add_zero] at hadd

theorem ramp_eq_hi {a b lo hi : Q} (hab : a < b) (hlohi : lo < hi) {s : Real} (hs : Real.ofQ b ≤ s) :
    ramp a b lo hi hab hlohi s = Real.ofQ hi := by
  apply Real.le_antisymm (ramp_le_hi hab hlohi s)
  unfold ramp
  have hba_le : Real.ofQ (b - a) ≤ s - Real.ofQ a := by
    rw [Real.ofQ_sub]; exact Real.add_le_add_right (-(Real.ofQ a)) hs
  have hmin : Real.ofQ (b - a) ≤ Real.min (Real.ofQ (b - a)) (Real.max 0 (s - Real.ofQ a)) :=
    Real.le_min (Real.le_refl _) (Real.le_trans hba_le (Real.le_max_right _ _))
  have hsmul := Real.smulPosQ_le (q_divPos_pos (Q.sub_pos_iff.mpr hlohi) (Q.sub_pos_iff.mpr hab)) hmin
  rw [Real.smulPosQ_ofQ] at hsmul
  have hcancel : Real.ofQ (Q.divPos (hi - lo) (b - a) (Q.sub_pos_iff.mpr hab) * (b - a)) = Real.ofQ (hi - lo) :=
    Real.ofQ_eq_of_eqv (Q.eqv_trans (Q.mul_comm_eqv _ _) (Q.mul_divPos_left_cancel (b - a) _ (hi - lo)))
  rw [hcancel, Real.ofQ_sub] at hsmul
  have h2 := Real.add_le_add_left (Real.ofQ lo) hsmul
  have hsum : Real.ofQ lo + (Real.ofQ hi - Real.ofQ lo) = Real.ofQ hi := by
    rw [Real.sub_eq_add_neg, Real.add_comm (Real.ofQ hi) (-(Real.ofQ lo)),
        ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
  rwa [hsum] at h2

theorem ramp_lipschitz {a b lo hi : Q} (hab : a < b) (hlohi : lo < hi) (s₁ s₂ : Real) :
    Real.abs (ramp a b lo hi hab hlohi s₁ - ramp a b lo hi hab hlohi s₂) ≤
    Real.smulPosQ (Q.divPos (hi - lo) (b - a) (Q.sub_pos_iff.mpr hab))
      (q_divPos_pos (Q.sub_pos_iff.mpr hlohi) (Q.sub_pos_iff.mpr hab)) (Real.abs (s₁ - s₂)) := by
  unfold ramp
  let c := Q.divPos (hi - lo) (b - a) (Q.sub_pos_iff.mpr hab)
  let hc : (0 : Q) < c := q_divPos_pos (Q.sub_pos_iff.mpr hlohi) (Q.sub_pos_iff.mpr hab)
  let u₁ := Real.min (Real.ofQ (b - a)) (Real.max 0 (s₁ - Real.ofQ a))
  let u₂ := Real.min (Real.ofQ (b - a)) (Real.max 0 (s₂ - Real.ofQ a))
  have hcancel : (Real.ofQ lo + Real.smulPosQ c hc u₁) - (Real.ofQ lo + Real.smulPosQ c hc u₂) =
      Real.smulPosQ c hc (u₁ - u₂) := by
    rw [Real.smulPosQ_sub, Real.sub_eq_add_neg, Real.sub_eq_add_neg]
    have hneg : -(Real.ofQ lo + Real.smulPosQ c hc u₂) = -(Real.ofQ lo) + -(Real.smulPosQ c hc u₂) := by
      have ha : (Real.ofQ lo + Real.smulPosQ c hc u₂) + (-(Real.ofQ lo) + -(Real.smulPosQ c hc u₂)) = 0 := by
        rw [Real.add_assoc, ← Real.add_assoc (Real.smulPosQ c hc u₂) (-(Real.ofQ lo)),
            Real.add_comm (Real.smulPosQ c hc u₂) (-(Real.ofQ lo)), Real.add_assoc (-(Real.ofQ lo)),
            Real.add_neg_cancel, Real.add_zero, Real.add_neg_cancel]
      have hb := congrArg ((-(Real.ofQ lo + Real.smulPosQ c hc u₂)) + ·) ha
      rw [← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.add_zero] at hb
      exact hb.symm
    rw [hneg, Real.add_assoc, ← Real.add_assoc (Real.smulPosQ c hc u₁) (-(Real.ofQ lo)),
        Real.add_comm (Real.smulPosQ c hc u₁) (-(Real.ofQ lo)),
        Real.add_assoc (-(Real.ofQ lo)),
        ← Real.add_assoc (Real.ofQ lo) (-(Real.ofQ lo)),
        Real.add_neg_cancel, Real.zero_add]
  rw [hcancel, Real.smulPosQ_abs]
  apply Real.smulPosQ_le hc
  have h1 : Real.abs (u₁ - u₂) ≤ Real.abs (Real.max 0 (s₁ - Real.ofQ a) - Real.max 0 (s₂ - Real.ofQ a)) :=
    abs_min_const_sub_le _ _ _
  have h2 : Real.abs (Real.max 0 (s₁ - Real.ofQ a) - Real.max 0 (s₂ - Real.ofQ a)) ≤
      Real.abs ((s₁ - Real.ofQ a) - (s₂ - Real.ofQ a)) :=
    abs_max_zero_sub_le _ _
  have h3 : (s₁ - Real.ofQ a) - (s₂ - Real.ofQ a) = s₁ - s₂ := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg]
    have hneg : -(s₂ + -(Real.ofQ a)) = (-s₂) + Real.ofQ a := by
      have ha : (s₂ + -(Real.ofQ a)) + ((-s₂) + Real.ofQ a) = 0 := by
        rw [Real.add_assoc, ← Real.add_assoc (-(Real.ofQ a)) (-s₂), Real.add_comm (-(Real.ofQ a)) (-s₂),
            Real.add_assoc (-s₂), Real.neg_add_cancel, Real.add_zero, Real.add_neg_cancel]
      have hb := congrArg ((-(s₂ + -(Real.ofQ a))) + ·) ha
      rw [← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.add_zero] at hb
      exact hb.symm
    rw [hneg, Real.add_assoc, ← Real.add_assoc (-(Real.ofQ a)) (-s₂), Real.add_comm (-(Real.ofQ a)) (-s₂),
        Real.add_assoc (-s₂), Real.neg_add_cancel, Real.add_zero]
    rfl
  rw [h3] at h2
  exact Real.le_trans h1 h2

theorem ramp_cont {a b lo hi : Q} (hab : a < b) (hlohi : lo < hi) (t : Real) (ε : Real) (hε : 0 < ε) :
    ∃ δ : Real, 0 < δ ∧ ∀ t' : Real, Real.abs (t - t') < δ →
      Real.abs (ramp a b lo hi hab hlohi t - ramp a b lo hi hab hlohi t') < ε := by
  let c := Q.divPos (hi - lo) (b - a) (Q.sub_pos_iff.mpr hab)
  let hc : (0 : Q) < c := q_divPos_pos (Q.sub_pos_iff.mpr hlohi) (Q.sub_pos_iff.mpr hab)
  let cInv := Q.invPos c hc
  let hcInv : (0 : Q) < cInv := Q.invPos_pos c hc
  refine ⟨Real.smulPosQ cInv hcInv ε, ?_, ?_⟩
  · have h := Real.smulPosQ_lt hcInv hε
    rw [← Real.ofQ_zero, Real.smulPosQ_ofQ] at h
    have h0 : Real.ofQ (cInv * 0) = 0 :=
      Real.ofQ_eq_of_eqv (by show (cInv.num * 0) * (1 : Int) = 0 * (cInv * 0).denInt; grind)
    rwa [h0] at h
  · intro t' ht'
    have h1 := ramp_lipschitz hab hlohi t t'
    have h2 := Real.smulPosQ_lt hc ht'
    have hcomp : Real.smulPosQ c hc (Real.smulPosQ cInv hcInv ε) = ε := by
      apply Real.ext; intro q
      show ε.cut (Q.divPos (Q.divPos q c hc) cInv hcInv) ↔ ε.cut q
      have heqv : Q.eqv (Q.divPos (Q.divPos q c hc) cInv hcInv) q := by
        unfold Q.divPos
        show ((q.num * cInv.num) * (Q.invPos cInv hcInv).num) * q.denInt =
             q.num * ((q * cInv) * Q.invPos cInv hcInv).denInt
        rw [Q.denInt_mul, Q.denInt_mul, Q.invPos_denInt cInv hcInv]
        have h1 : (Q.invPos cInv hcInv).num = cInv.denInt := rfl
        have h2 : cInv.num = c.denInt := rfl
        have h3 : cInv.denInt = c.num := Q.invPos_denInt c hc
        rw [h1, h2, h3]; grind
      exact ⟨fun h => ε.downward (Q.eqv_iff_le_and_le.mp heqv).2 h,
             fun h => ε.downward (Q.eqv_iff_le_and_le.mp heqv).1 h⟩
    rw [hcomp] at h2
    exact Real.lt_of_le_of_lt h1 h2

/-! ### 6.3: The 1-point space `P` and the Cauchy sequence of 2-point spaces `(X_n)` -/

/-- Helper: any fuzzy metric space whose carrier is covered by a finite list is compact. -/
private theorem isCompact_of_list {X : FuzzyMetricSpace.{0} T} (L : List X.Carrier)
    (hL : ∀ x : X.Carrier, x ∈ L) : X.IsCompact := by
  intro ι U _ hcov
  have hcover : ∀ K : List X.Carrier, ∃ I : List ι, ∀ x ∈ K, ∃ i ∈ I, U i x := by
    intro K
    induction K with
    | nil => exact ⟨[], fun _ hx => nomatch hx⟩
    | cons a as ih =>
      rcases hcov a with ⟨ia, hia⟩
      rcases ih with ⟨I, hI⟩
      refine ⟨ia :: I, fun x hx => ?_⟩
      cases hx with
      | head => exact ⟨ia, List.Mem.head I, hia⟩
      | tail _ hmem =>
        rcases hI x hmem with ⟨i, hi, hui⟩
        exact ⟨i, List.Mem.tail ia hi, hui⟩
  rcases hcover L with ⟨I, hI⟩
  exact ⟨I, fun x => hI x (hL x)⟩

/-- The 1-point compact fuzzy metric space `P = ({*}, const 1, T)`. -/
def onePointFMS (T : ContinuousTNorm) : CompactFMS.{0} T where
  space :=
    { Carrier := Unit
      M := fun _ _ _ _ => 1
      pos := fun _ _ _ _ => Real.zero_lt_one
      le_one := fun _ _ _ _ => Real.le_refl 1
      eq_one_iff := fun x y _ _ => ⟨fun _ => by cases x; cases y; rfl, fun _ => rfl⟩
      symm := fun _ _ _ _ => rfl
      triangle := fun _ _ _ _ _ _ _ => by
        rw [T.one_right (Real.le_of_lt Real.zero_lt_one) (Real.le_refl 1)]
        exact Real.le_refl 1
      cont_t := fun _ _ _ _ ε hε => ⟨1, Real.zero_lt_one, fun _ _ _ => by
        rw [Real.abs_sub_self]; exact hε⟩ }
  nonempty := ⟨()⟩
  compact := isCompact_of_list [()] (fun x => by cases x; exact List.Mem.head _)

private def invNatQ (n : Nat) (hn : 0 < n) : Q := Q.mkFrac 1 n hn

private theorem one_sub_invNatQ_lt_one (n : Nat) (hn : 0 < n) :
    (1 : Q) - invNatQ n hn < (1 : Q) := by
  show (1 * (n : Int) + (-1) * 1) * (1 : Int) < 1 * (1 * (n : Int))
  omega

/-- The ramp `f_n(s)` transitioning from `α` to `β` on `[1 - 1/n, 1]`. -/
def fRamp (α β : Q) (hαβ : α < β) (n : Nat) (hn : 0 < n) (s : Real) : Real :=
  ramp ((1 : Q) - invNatQ n hn) (1 : Q) α β (one_sub_invNatQ_lt_one n hn) hαβ s

private theorem fRamp_mono_n {α β : Q} (hαβ : α < β) {n m : Nat}
    (hn : 0 < n) (hm : 0 < m) (hnm : n ≤ m) (s : Real) :
    fRamp α β hαβ m hm s ≤ fRamp α β hαβ n hn s := by
  -- For n ≤ m: 1 - 1/n ≤ 1 - 1/m. Compare s against 1 - 1/m and 1:
  -- In fact, on (0, ∞), f_m(s) ≤ f_n(s) directly:
  -- if s ≤ 1 - 1/m then f_m(s) = α ≤ f_n(s);
  -- if 1 ≤ s then f_m(s) = β = f_n(s);
  -- if 1 - 1/m ≤ s ≤ 1, then m*(s - (1 - 1/m)) = m*s - m + 1 ≤ n*s - n + 1 = n*(s - (1 - 1/n)) because (m - n)*(s - 1) ≤ 0!
  rcases Real.le_total s (Real.ofQ ((1 : Q) - invNatQ m hm)) with hs1 | hs1
  · rw [fRamp, ramp_eq_lo _ _ hs1]; exact ramp_ge_lo _ _ s
  · rcases Real.le_total (Real.ofQ (1 : Q)) s with hs2 | hs2
    · rw [fRamp, ramp_eq_hi _ _ hs2, fRamp, ramp_eq_hi _ _ hs2]; exact Real.le_refl _
    · -- 1 - 1/m ≤ s ≤ 1: compare the ramp expressions directly
      unfold fRamp ramp
      apply Real.add_le_add_left
      have hsub_m_nonneg : (0 : Real) ≤ s - Real.ofQ ((1 : Q) - invNatQ m hm) :=
        Real.sub_nonneg.mpr hs1
      have hle_inv_nm : (1 : Q) - invNatQ n hn ≤ (1 : Q) - invNatQ m hm := by
        show (1 * (n : Int) + (-1) * 1) * (1 * (m : Int)) ≤ (1 * (m : Int) + (-1) * 1) * (1 * (n : Int))
        have : (n : Int) ≤ (m : Int) := by omega
        grind
      have hs1_n : Real.ofQ ((1 : Q) - invNatQ n hn) ≤ s :=
        Real.le_trans (Real.ofQ_le_iff.mpr hle_inv_nm) hs1
      have hsub_n_nonneg : (0 : Real) ≤ s - Real.ofQ ((1 : Q) - invNatQ n hn) :=
        Real.sub_nonneg.mpr hs1_n
      have hmax_m : Real.max 0 (s - Real.ofQ ((1 : Q) - invNatQ m hm)) =
          s - Real.ofQ ((1 : Q) - invNatQ m hm) :=
        Real.le_antisymm (Real.max_le hsub_m_nonneg (Real.le_refl _)) (Real.le_max_right _ _)
      have hmax_n : Real.max 0 (s - Real.ofQ ((1 : Q) - invNatQ n hn)) =
          s - Real.ofQ ((1 : Q) - invNatQ n hn) :=
        Real.le_antisymm (Real.max_le hsub_n_nonneg (Real.le_refl _)) (Real.le_max_right _ _)
      have hmin_m : Real.min (Real.ofQ ((1 : Q) - ((1 : Q) - invNatQ m hm)))
          (Real.max 0 (s - Real.ofQ ((1 : Q) - invNatQ m hm))) =
          s - Real.ofQ ((1 : Q) - invNatQ m hm) := by
        rw [hmax_m]
        apply Real.le_antisymm (Real.min_le_right _ _)
        apply Real.le_min _ (Real.le_refl _)
        rw [Real.ofQ_sub (1 : Q) ((1 : Q) - invNatQ m hm)]
        exact Real.add_le_add_right (-(Real.ofQ ((1 : Q) - invNatQ m hm))) hs2
      have hmin_n : Real.min (Real.ofQ ((1 : Q) - ((1 : Q) - invNatQ n hn)))
          (Real.max 0 (s - Real.ofQ ((1 : Q) - invNatQ n hn))) =
          s - Real.ofQ ((1 : Q) - invNatQ n hn) := by
        rw [hmax_n]
        apply Real.le_antisymm (Real.min_le_right _ _)
        apply Real.le_min _ (Real.le_refl _)
        rw [Real.ofQ_sub (1 : Q) ((1 : Q) - invNatQ n hn)]
        exact Real.add_le_add_right (-(Real.ofQ ((1 : Q) - invNatQ n hn))) hs2
      rw [hmin_m, hmin_n]
      let sm := Q.divPos (β - α) ((1 : Q) - ((1 : Q) - invNatQ m hm)) (Q.sub_pos_iff.mpr (one_sub_invNatQ_lt_one m hm))
      let hsm : (0 : Q) < sm := q_divPos_pos (Q.sub_pos_iff.mpr hαβ) (Q.sub_pos_iff.mpr (one_sub_invNatQ_lt_one m hm))
      let sn := Q.divPos (β - α) ((1 : Q) - ((1 : Q) - invNatQ n hn)) (Q.sub_pos_iff.mpr (one_sub_invNatQ_lt_one n hn))
      let hsn : (0 : Q) < sn := q_divPos_pos (Q.sub_pos_iff.mpr hαβ) (Q.sub_pos_iff.mpr (one_sub_invNatQ_lt_one n hn))
      intro q hq
      have hlt_m : Real.ofQ (Q.divPos q sm hsm) < s - Real.ofQ ((1 : Q) - invNatQ m hm) :=
        Real.cut_iff_ofQ_lt.mp hq
      show (s - Real.ofQ ((1 : Q) - invNatQ n hn)).cut (Q.divPos q sn hsn)
      apply Real.cut_iff_ofQ_lt.mpr
      have hqm_lt : Q.divPos q sm hsm < invNatQ m hm := by
        have h1 : Real.ofQ (Q.divPos q sm hsm) + Real.ofQ ((1 : Q) - invNatQ m hm) < s := by
          have := Real.add_lt_add_right (Real.ofQ ((1 : Q) - invNatQ m hm)) hlt_m
          rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at this
        have h2 : Real.ofQ (Q.divPos q sm hsm + ((1 : Q) - invNatQ m hm)) < Real.ofQ (1 : Q) := by
          rw [Real.ofQ_add]; exact Real.lt_of_lt_of_le h1 hs2
        have h3 := Real.ofQ_lt_iff.mp h2
        let r := Q.divPos q sm hsm
        show r.num * (invNatQ m hm).denInt < (invNatQ m hm).num * r.denInt
        have h3' : (r.num * ((1 : Q) - invNatQ m hm).denInt + ((1 : Q) - invNatQ m hm).num * r.denInt) * (1 : Int) <
            1 * (r.denInt * ((1 : Q) - invNatQ m hm).denInt) := h3
        change r.num * (m : Int) < 1 * r.denInt
        have hdm : ((1 : Q) - invNatQ m hm).denInt = 1 * (m : Int) := by rw [Q.denInt_sub]; rfl
        have hnm' : ((1 : Q) - invNatQ m hm).num = 1 * (m : Int) + (-1) * 1 := rfl
        rw [hdm, hnm'] at h3'
        grind
      have hshift_q : Q.divPos q sn hsn + ((1 : Q) - invNatQ n hn) ≤
                      Q.divPos q sm hsm + ((1 : Q) - invNatQ m hm) := by
        have hba_pos : (0 : Q) < β - α := Q.sub_pos_iff.mpr hαβ
        have hba_num : 0 < (β - α).num := by have : (0 : Int) * (β - α).denInt < (β - α).num * 1 := hba_pos; omega
        have hsm_den : sm.denInt =
            (β - α).denInt * (1 * (1 * (m : Int)) + (-(1 * (m : Int) + (-1) * 1)) * 1) := by
          change ((β - α) * Q.invPos _ _).denInt = _
          rw [Q.denInt_mul, Q.invPos_denInt]; rfl
        have hsm_num : sm.num = (β - α).num * (1 * (1 * (m : Int))) := by
          change (β - α).num * ((1 : Q) - ((1 : Q) - invNatQ m hm)).denInt = _
          rw [Q.denInt_sub, Q.denInt_sub]; rfl
        have hsn_den : sn.denInt =
            (β - α).denInt * (1 * (1 * (n : Int)) + (-(1 * (n : Int) + (-1) * 1)) * 1) := by
          change ((β - α) * Q.invPos _ _).denInt = _
          rw [Q.denInt_mul, Q.invPos_denInt]; rfl
        have hsn_num : sn.num = (β - α).num * (1 * (1 * (n : Int))) := by
          change (β - α).num * ((1 : Q) - ((1 : Q) - invNatQ n hn)).denInt = _
          rw [Q.denInt_sub, Q.denInt_sub]; rfl
        have hq_lt_ba : q.num * (β - α).denInt < (β - α).num * q.denInt := by
          have hraw : (q.num * sm.denInt) * (m : Int) < 1 * (q.denInt * sm.num) := by
            have h1 : (q.num * sm.denInt) * (m : Int) < 1 * (q * Q.invPos sm hsm).denInt := hqm_lt
            rw [Q.denInt_mul, Q.invPos_denInt sm hsm] at h1
            exact h1
          rw [hsm_den, hsm_num] at hraw
          have hm_pos : (0 : Int) < (m : Int) := by omega
          have h1 : (q.num * (β - α).denInt) * (m : Int) < ((β - α).num * q.denInt) * (m : Int) := by grind
          cases Int.le_total ((β - α).num * q.denInt) (q.num * (β - α).denInt) with
          | inl hle =>
            have := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hm_pos); omega
          | inr _ =>
            by_cases heq : q.num * (β - α).denInt = (β - α).num * q.denInt
            · rw [heq] at h1; omega
            · omega
        show ((q.num * sn.denInt) * ((1 : Q) - invNatQ n hn).denInt +
              ((1 : Q) - invNatQ n hn).num * (q.divPos sn hsn).denInt) *
              (q.divPos sm hsm + ((1 : Q) - invNatQ m hm)).denInt ≤
             ((q.num * sm.denInt) * ((1 : Q) - invNatQ m hm).denInt +
              ((1 : Q) - invNatQ m hm).num * (q.divPos sm hsm).denInt) *
              (q.divPos sn hsn + ((1 : Q) - invNatQ n hn)).denInt
        have hdm : ((1 : Q) - invNatQ m hm).denInt = 1 * (m : Int) := by rw [Q.denInt_sub]; rfl
        have hdn : ((1 : Q) - invNatQ n hn).denInt = 1 * (n : Int) := by rw [Q.denInt_sub]; rfl
        have hqm_d : (q.divPos sm hsm).denInt = q.denInt * sm.num := by
          change (q * Q.invPos sm hsm).denInt = _; rw [Q.denInt_mul, Q.invPos_denInt sm hsm]
        have hqn_d : (q.divPos sn hsn).denInt = q.denInt * sn.num := by
          change (q * Q.invPos sn hsn).denInt = _; rw [Q.denInt_mul, Q.invPos_denInt sn hsn]
        rw [Q.denInt_add, Q.denInt_add, hdm, hdn, hqm_d, hqn_d]
        have hnum_m : ((1 : Q) - invNatQ m hm).num = 1 * (m : Int) + (-1) * 1 := rfl
        have hnum_n : ((1 : Q) - invNatQ n hn).num = 1 * (n : Int) + (-1) * 1 := rfl
        rw [hnum_m, hnum_n, hsm_den, hsm_num, hsn_den, hsn_num]
        have hdiff_pos : 0 ≤ ((β - α).num * q.denInt - q.num * (β - α).denInt) := by omega
        have hmn_nonneg : (0 : Int) ≤ (m : Int) - (n : Int) := by omega
        have hprod_nonneg : 0 ≤ ((m : Int) - (n : Int)) * ((β - α).num * q.denInt - q.num * (β - α).denInt) *
            ((β - α).num * q.denInt * ((m : Int) * (n : Int))) := by
          have hp1 : 0 ≤ ((m : Int) - (n : Int)) * ((β - α).num * q.denInt - q.num * (β - α).denInt) :=
            Int.mul_nonneg hmn_nonneg hdiff_pos
          have hp2 : 0 ≤ (β - α).num * q.denInt := Int.mul_nonneg (Int.le_of_lt hba_num) (Int.le_of_lt q.denInt_pos)
          have hp3 : 0 ≤ (m : Int) * (n : Int) := Int.mul_nonneg (by omega) (by omega)
          exact Int.mul_nonneg hp1 (Int.mul_nonneg hp2 hp3)
        grind
      have h1 : Real.ofQ (Q.divPos q sn hsn) + Real.ofQ ((1 : Q) - invNatQ n hn) ≤
                Real.ofQ (Q.divPos q sm hsm) + Real.ofQ ((1 : Q) - invNatQ m hm) := by
        rw [← Real.ofQ_add, ← Real.ofQ_add]
        exact Real.ofQ_le_iff.mpr hshift_q
      have h2 : Real.ofQ (Q.divPos q sm hsm) + Real.ofQ ((1 : Q) - invNatQ m hm) < s := by
        have := Real.add_lt_add_right (Real.ofQ ((1 : Q) - invNatQ m hm)) hlt_m
        rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at this
      have h3 := Real.lt_of_le_of_lt h1 h2
      have h4 := Real.add_lt_add_right (-(Real.ofQ ((1 : Q) - invNatQ n hn))) h3
      rwa [Real.add_assoc, Real.add_neg_cancel, Real.add_zero, ← Real.sub_eq_add_neg] at h4

/-- Key shift inequality: for `n ≤ m` and ALL `s : Real`, `f_n(s) ≤ f_m(s + 1/n)`. -/
private theorem fRamp_shift {α β : Q} (hαβ : α < β) {n m : Nat}
    (hn : 0 < n) (hm : 0 < m) (s : Real) :
    fRamp α β hαβ n hn s ≤ fRamp α β hαβ m hm (s + Real.ofQ (invNatQ n hn)) := by
  rcases Real.le_total s (Real.ofQ ((1 : Q) - invNatQ n hn)) with hs | hs
  · rw [fRamp, ramp_eq_lo _ _ hs]; exact ramp_ge_lo _ _ _
  · have hge1 : Real.ofQ (1 : Q) ≤ s + Real.ofQ (invNatQ n hn) := by
      have h1 := Real.add_le_add_right (Real.ofQ (invNatQ n hn)) hs
      rw [← Real.ofQ_add] at h1
      have heq : Real.ofQ (((1 : Q) - invNatQ n hn) + invNatQ n hn) = Real.ofQ (1 : Q) :=
        Real.ofQ_eq_of_eqv (by
          show ((1 * (n : Int) + (-1) * 1) * (n : Int) + 1 * (1 * (n : Int))) * 1 =
               1 * (((1 : Q) - invNatQ n hn) + invNatQ n hn).denInt
          rw [Q.denInt_add, Q.denInt_sub]
          change ((1 * (n : Int) + -1 * 1) * (n : Int) + 1 * (1 * (n : Int))) * 1 = 1 * (1 * (n : Int) * (n : Int))
          grind)
      rwa [heq] at h1
    have hhi : fRamp α β hαβ m hm (s + Real.ofQ (invNatQ n hn)) = Real.ofQ β := ramp_eq_hi _ _ hge1
    rw [hhi]; exact ramp_le_hi _ _ _

/-- The 2-point compact fuzzy metric space `X_n` on `Bool` with `M(false, true, t) = f_n(t)`. -/
def twoPointFMS (T : ContinuousTNorm) (α β : Q) (hα : (0 : Q) < α) (hαβ : α < β) (hβ : β < (1 : Q))
    (n : Nat) (hn : 0 < n) : CompactFMS.{0} T where
  space :=
    { Carrier := Bool
      M := fun x y t _ => if x = y then 1 else fRamp α β hαβ n hn t
      pos := fun x y t _ => by
        by_cases h : x = y
        · simp [h]; exact Real.zero_lt_one
        · simp [h]
          exact Real.lt_of_lt_of_le (Real.ofQ_lt_iff.mpr hα) (ramp_ge_lo _ _ t)
      le_one := fun x y t _ => by
        by_cases h : x = y
        · simp [h]; exact Real.le_refl 1
        · simp [h]
          exact Real.le_trans (ramp_le_hi _ _ t) (Real.le_of_lt (Real.ofQ_lt_iff.mpr hβ))
      eq_one_iff := fun x y t _ => by
        by_cases h : x = y
        · simp [h]
        · simp [h]
          exact Real.ne_of_lt (Real.lt_of_le_of_lt (ramp_le_hi _ _ t) (Real.ofQ_lt_iff.mpr hβ))
      symm := fun x y t _ => by
        by_cases h : x = y
        · subst h; simp
        · have h' : y ≠ x := fun heq => h heq.symm
          simp [h, h']
      triangle := fun x y z t s ht hs => by
        by_cases hxz : x = z
        · subst hxz; simp
          have hpos1 : 0 ≤ (if x = y then (1 : Real) else fRamp α β hαβ n hn t) := by
            by_cases hxy : x = y
            · simp [hxy]; exact Real.le_of_lt Real.zero_lt_one
            · simp [hxy]; exact Real.le_of_lt (Real.lt_of_lt_of_le (Real.ofQ_lt_iff.mpr hα) (ramp_ge_lo _ _ t))
          have hle1 : (if x = y then (1 : Real) else fRamp α β hαβ n hn t) ≤ 1 := by
            by_cases hxy : x = y
            · simp [hxy]; exact Real.le_refl 1
            · simp [hxy]; exact Real.le_trans (ramp_le_hi _ _ t) (Real.le_of_lt (Real.ofQ_lt_iff.mpr hβ))
          have hpos2 : 0 ≤ (if y = x then (1 : Real) else fRamp α β hαβ n hn s) := by
            by_cases hyx : y = x
            · simp [hyx]; exact Real.le_of_lt Real.zero_lt_one
            · simp [hyx]; exact Real.le_of_lt (Real.lt_of_lt_of_le (Real.ofQ_lt_iff.mpr hα) (ramp_ge_lo _ _ s))
          have hle2 : (if y = x then (1 : Real) else fRamp α β hαβ n hn s) ≤ 1 := by
            by_cases hyx : y = x
            · simp [hyx]; exact Real.le_refl 1
            · simp [hyx]; exact Real.le_trans (ramp_le_hi _ _ s) (Real.le_of_lt (Real.ofQ_lt_iff.mpr hβ))
          exact (T.range hpos1 hle1 hpos2 hle2).2
        · -- x ≠ z, so either y = x or y = z (since Carrier = Bool)
          simp only [hxz, ↓reduceIte]
          cases x <;> cases y <;> cases z <;> simp_all
          all_goals
            unfold fRamp
            first
            | (rw [T.one_right (Real.le_of_lt (Real.lt_of_lt_of_le (Real.ofQ_lt_iff.mpr hα) (ramp_ge_lo _ _ _)))
                               (Real.le_trans (ramp_le_hi _ _ _) (Real.le_of_lt (Real.ofQ_lt_iff.mpr hβ)))]
               exact ramp_mono _ _ (Real.le_of_lt (by have := Real.add_lt_add_left t hs; rwa [Real.add_zero] at this)))
            | (rw [T.comm (Real.le_of_lt Real.zero_lt_one) (Real.le_refl 1)
                          (Real.le_of_lt (Real.lt_of_lt_of_le (Real.ofQ_lt_iff.mpr hα) (ramp_ge_lo _ _ _)))
                          (Real.le_trans (ramp_le_hi _ _ _) (Real.le_of_lt (Real.ofQ_lt_iff.mpr hβ))),
                   T.one_right (Real.le_of_lt (Real.lt_of_lt_of_le (Real.ofQ_lt_iff.mpr hα) (ramp_ge_lo _ _ _)))
                               (Real.le_trans (ramp_le_hi _ _ _) (Real.le_of_lt (Real.ofQ_lt_iff.mpr hβ)))]
               exact ramp_mono _ _ (Real.le_of_lt (by have := Real.add_lt_add_right s ht; rwa [Real.zero_add] at this)))
      cont_t := fun x y t _ ε hε => by
        by_cases h : x = y
        · simp [h]; exact ⟨1, Real.zero_lt_one, fun _ _ _ => by rw [Real.abs_sub_self]; exact hε⟩
        · simp [h]
          rcases ramp_cont (one_sub_invNatQ_lt_one n hn) hαβ t ε hε with ⟨δ, hδpos, hδ⟩
          exact ⟨δ, hδpos, fun t' _ hlt => hδ t' hlt⟩ }
  nonempty := ⟨false⟩
  compact := isCompact_of_list [false, true] (fun b => by cases b <;> simp)

/-! ### 6.4: 4-point gluing space `Z_{n, m}` proving `(X_n)` is `M_GH`-Cauchy -/

private def twoInvNatQ (n : Nat) (hn : 0 < n) : Q := Q.mkFrac 2 n hn

private theorem invNatQ_lt_twoInvNatQ (n : Nat) (hn : 0 < n) :
    invNatQ n hn < twoInvNatQ n hn := by
  show (1 : Int) * (n : Int) < (2 : Int) * (n : Int); omega

/-- The cross-ramp `g_n(s)` transitioning from `α` to `1 - 1/n` on `[1/n, 2/n]`. -/
def gRamp (α : Q) (n : Nat) (hn : 0 < n) (hαn : α < (1 : Q) - invNatQ n hn) (s : Real) : Real :=
  ramp (invNatQ n hn) (twoInvNatQ n hn) α ((1 : Q) - invNatQ n hn)
    (invNatQ_lt_twoInvNatQ n hn) hαn s

/-- Four-point carrier for the Cauchy gluing space `Z_{n, m}`. -/
inductive Pt4 : Type
  | a1 | b1 | a2 | b2
  deriving DecidableEq

/-- Four-point distance table parameterized by abstract functions `fn, fm, gn`. -/
private def dist4Table (fn fm gn : Real → Real) (i j : Pt4) (s : Real) : Real :=
  match i, j with
  | .a1, .a1 | .b1, .b1 | .a2, .a2 | .b2, .b2 => 1
  | .a1, .b1 | .b1, .a1 => fn s
  | .a2, .b2 | .b2, .a2 => fm s
  | .a1, .a2 | .a2, .a1 | .b1, .b2 | .b2, .b1 => gn s
  | .a1, .b2 | .b2, .a1 | .b1, .a2 | .a2, .b1 => fn s

private theorem dist4Table_tri (fn fm gn : Real → Real) (u v : Real)
    (hfn_lt1 : ∀ s, fn s < 1) (hfm_lt1 : ∀ s, fm s < 1) (hgn_lt1 : ∀ s, gn s < 1)
    (hfn_u : fn u ≤ fn (u + v)) (hfn_v : fn v ≤ fn (u + v))
    (hfm_u : fm u ≤ fm (u + v)) (hfm_v : fm v ≤ fm (u + v))
    (hgn_u : gn u ≤ gn (u + v)) (hgn_v : gn v ≤ gn (u + v))
    (hfm_fn_u : fm u ≤ fn (u + v)) (hfm_fn_v : fm v ≤ fn (u + v))
    (hT4 : Real.min (fn u) (gn v) ≤ fm (u + v))
    (hT4' : Real.min (gn u) (fn v) ≤ fm (u + v))
    (hT5 : Real.min (fn u) (fn v) ≤ gn (u + v))
    (hT5_l : Real.min (fm u) (fn v) ≤ gn (u + v))
    (hT5_r : Real.min (fn u) (fm v) ≤ gn (u + v))
    (i j k : Pt4) :
    Real.min (dist4Table fn fm gn i j u) (dist4Table fn fm gn j k v) ≤ dist4Table fn fm gn i k (u + v) := by
  match i, j, k with
  | .a1, .a1, .a1 | .b1, .b1, .b1 | .a2, .a2, .a2 | .b2, .b2, .b2 => exact Real.min_le_left 1 1
  | .a1, .a1, .b1 | .b1, .b1, .a1 | .a1, .a1, .b2 | .b2, .b2, .a1 | .b1, .b1, .a2 | .a2, .a2, .b1 => exact Real.le_trans (Real.min_le_right _ _) hfn_v
  | .a1, .b1, .b1 | .b1, .a1, .a1 | .a1, .b2, .b2 | .b2, .a1, .a1 | .b1, .a2, .a2 | .a2, .b1, .b1 => exact Real.le_trans (Real.min_le_left _ _) hfn_u
  | .a2, .a2, .b2 | .b2, .b2, .a2 => exact Real.le_trans (Real.min_le_right _ _) hfm_v
  | .a2, .b2, .b2 | .b2, .a2, .a2 => exact Real.le_trans (Real.min_le_left _ _) hfm_u
  | .a1, .a1, .a2 | .a2, .a2, .a1 | .b1, .b1, .b2 | .b2, .b2, .b1 => exact Real.le_trans (Real.min_le_right _ _) hgn_v
  | .a1, .a2, .a2 | .a2, .a1, .a1 | .b1, .b2, .b2 | .b2, .b1, .b1 => exact Real.le_trans (Real.min_le_left _ _) hgn_u
  | .a1, .b1, .a1 | .b1, .a1, .b1 | .a1, .b2, .a1 | .b2, .a1, .b2 | .b1, .a2, .b1 | .a2, .b1, .a2 => exact Real.le_trans (Real.min_le_left _ _) (Real.le_of_lt (hfn_lt1 _))
  | .a2, .b2, .a2 | .b2, .a2, .b2 => exact Real.le_trans (Real.min_le_left _ _) (Real.le_of_lt (hfm_lt1 _))
  | .a1, .a2, .a1 | .a2, .a1, .a2 | .b1, .b2, .b1 | .b2, .b1, .b2 => exact Real.le_trans (Real.min_le_left _ _) (Real.le_of_lt (hgn_lt1 _))
  | .a1, .a2, .b1 | .b1, .b2, .a1 => exact Real.le_trans (Real.min_le_right _ _) hfn_v
  | .b1, .a2, .a1 | .a1, .b2, .b1 => exact Real.le_trans (Real.min_le_left _ _) hfn_u
  | .a1, .b1, .b2 | .b1, .a1, .a2 => exact Real.le_trans (Real.min_le_left _ _) hfn_u
  | .b2, .b1, .a1 | .a2, .a1, .b1 => exact Real.le_trans (Real.min_le_right _ _) hfn_v
  | .a1, .a2, .b2 | .b1, .b2, .a2 => exact Real.le_trans (Real.min_le_right _ _) hfm_fn_v
  | .b2, .a2, .a1 | .a2, .b2, .b1 => exact Real.le_trans (Real.min_le_left _ _) hfm_fn_u
  | .a2, .a1, .b2 | .b2, .b1, .a2 => exact hT4'
  | .a2, .b1, .b2 | .b2, .a1, .a2 => exact hT4
  | .a1, .b1, .a2 | .b1, .a1, .b2 => exact hT5
  | .a2, .b2, .a1 | .b2, .a2, .b1 => exact hT5_l
  | .a1, .b2, .a2 | .b1, .a2, .b2 => exact hT5_r
  | .a2, .b1, .a1 | .b2, .a1, .b1 => exact hT5

/-- 4-point gluing space `Z_{n, m}` on `Pt4` (`a1, b1` = `X_n`, `a2, b2` = `X_m`) for `n ≤ m` and `n` large. -/
def gluing4Space (T : ContinuousTNorm) (α β : Q) (hα : (0 : Q) < α) (hαβ : α < β) (hβ : β < (1 : Q))
    (n m : Nat) (hn4 : 4 ≤ n) (hnm : n ≤ m)
    (hβn : β < (1 : Q) - invNatQ n (by omega)) :
    FuzzyMetricSpace.{0} T := by
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  have hαn : α < (1 : Q) - invNatQ n hn := Q.lt_trans hαβ hβn
  let fn := fRamp α β hαβ n hn
  let fm := fRamp α β hαβ m hm
  let gn := gRamp α n hn hαn
  have hfn_pos : ∀ s, 0 < fn s := fun s => Real.lt_of_lt_of_le (Real.ofQ_lt_iff.mpr hα) (ramp_ge_lo _ _ s)
  have hfm_pos : ∀ s, 0 < fm s := fun s => Real.lt_of_lt_of_le (Real.ofQ_lt_iff.mpr hα) (ramp_ge_lo _ _ s)
  have hgn_pos : ∀ s, 0 < gn s := fun s => Real.lt_of_lt_of_le (Real.ofQ_lt_iff.mpr hα) (ramp_ge_lo _ _ s)
  have hfn_lt1 : ∀ s, fn s < 1 := fun s => Real.lt_of_le_of_lt (ramp_le_hi _ _ s) (Real.ofQ_lt_iff.mpr hβ)
  have hfm_lt1 : ∀ s, fm s < 1 := fun s => Real.lt_of_le_of_lt (ramp_le_hi _ _ s) (Real.ofQ_lt_iff.mpr hβ)
  have hgn_lt1 : ∀ s, gn s < 1 := fun s =>
    Real.lt_of_le_of_lt (ramp_le_hi _ _ s) (Real.ofQ_lt_iff.mpr (one_sub_invNatQ_lt_one n hn))
  have hfm_le_fn : ∀ s, fm s ≤ fn s := fun s => fRamp_mono_n hαβ hn hm hnm s
  have hfn_mono : ∀ {u v : Real}, u ≤ v → fn u ≤ fn v := fun h => ramp_mono _ _ h
  have hfm_mono : ∀ {u v : Real}, u ≤ v → fm u ≤ fm v := fun h => ramp_mono _ _ h
  have hgn_mono : ∀ {u v : Real}, u ≤ v → gn u ≤ gn v := fun h => ramp_mono _ _ h
  have hT4 : ∀ (u v : Real), 0 < u → 0 < v → Real.min (fn u) (gn v) ≤ fm (u + v) := by
    intro u v _ _
    rcases Real.le_total v (Real.ofQ (invNatQ n hn)) with hv | hv
    · have hgv : gn v = Real.ofQ α := ramp_eq_lo _ _ hv
      exact Real.le_trans (Real.min_le_right _ _) (hgv ▸ ramp_ge_lo _ _ (u + v))
    · have h1 : fn u ≤ fm (u + Real.ofQ (invNatQ n hn)) := fRamp_shift hαβ hn hm u
      have h2 : fm (u + Real.ofQ (invNatQ n hn)) ≤ fm (u + v) := hfm_mono (Real.add_le_add_left u hv)
      exact Real.le_trans (Real.min_le_left _ _) (Real.le_trans h1 h2)
  have hT5 : ∀ (u v : Real), 0 < u → 0 < v → Real.min (fn u) (fn v) ≤ gn (u + v) := by
    intro u v _ hv
    rcases Real.le_total (u + v) (Real.ofQ (twoInvNatQ n hn)) with huv | huv
    · have hu_le : u ≤ Real.ofQ ((1 : Q) - invNatQ n hn) := by
        have hu_lt : u < u + v := by have := Real.add_lt_add_left u hv; rwa [Real.add_zero] at this
        have hq : twoInvNatQ n hn ≤ (1 : Q) - invNatQ n hn := by
          show (2 : Int) * ((1 : Q) - invNatQ n hn).denInt ≤ ((1 : Q) - invNatQ n hn).num * (n : Int)
          have hd : ((1 : Q) - invNatQ n hn).denInt = 1 * (n : Int) := by rw [Q.denInt_sub]; rfl
          rw [hd]
          change (2 : Int) * (1 * (n : Int)) ≤ (1 * (n : Int) + (-1) * 1) * (n : Int)
          have h4 : (4 : Int) ≤ (n : Int) := by omega
          have hprod : (0 : Int) ≤ ((n : Int) - 3) * (n : Int) := Int.mul_nonneg (by omega) (by omega)
          grind
        exact Real.le_trans (Real.le_of_lt hu_lt) (Real.le_trans huv (Real.ofQ_le_iff.mpr hq))
      have hfu : fn u = Real.ofQ α := ramp_eq_lo _ _ hu_le
      exact Real.le_trans (Real.min_le_left _ _) (hfu ▸ ramp_ge_lo _ _ (u + v))
    · have hguv : gn (u + v) = Real.ofQ ((1 : Q) - invNatQ n hn) := ramp_eq_hi _ _ huv
      rw [hguv]
      exact Real.le_trans (Real.min_le_left _ _)
        (Real.le_trans (ramp_le_hi _ _ u) (Real.le_of_lt (Real.ofQ_lt_iff.mpr hβn)))
  refine
    { Carrier := Pt4
      M := fun i j t _ => dist4Table fn fm gn i j t
      pos := fun i j t _ => by
        match i, j with
        | .a1, .a1 | .b1, .b1 | .a2, .a2 | .b2, .b2 => exact Real.zero_lt_one
        | .a1, .b1 | .b1, .a1 | .a1, .b2 | .b2, .a1 | .b1, .a2 | .a2, .b1 => exact hfn_pos t
        | .a2, .b2 | .b2, .a2 => exact hfm_pos t
        | .a1, .a2 | .a2, .a1 | .b1, .b2 | .b2, .b1 => exact hgn_pos t
      le_one := fun i j t _ => by
        match i, j with
        | .a1, .a1 | .b1, .b1 | .a2, .a2 | .b2, .b2 => exact Real.le_refl 1
        | .a1, .b1 | .b1, .a1 | .a1, .b2 | .b2, .a1 | .b1, .a2 | .a2, .b1 => exact Real.le_of_lt (hfn_lt1 t)
        | .a2, .b2 | .b2, .a2 => exact Real.le_of_lt (hfm_lt1 t)
        | .a1, .a2 | .a2, .a1 | .b1, .b2 | .b2, .b1 => exact Real.le_of_lt (hgn_lt1 t)
      eq_one_iff := fun i j t _ => by
        match i, j with
        | .a1, .a1 | .b1, .b1 | .a2, .a2 | .b2, .b2 => exact ⟨fun _ => rfl, fun _ => rfl⟩
        | .a1, .b1 | .b1, .a1 | .a1, .b2 | .b2, .a1 | .b1, .a2 | .a2, .b1 =>
          exact ⟨fun h => False.elim (Real.ne_of_lt (hfn_lt1 t) h), fun h => nomatch h⟩
        | .a2, .b2 | .b2, .a2 =>
          exact ⟨fun h => False.elim (Real.ne_of_lt (hfm_lt1 t) h), fun h => nomatch h⟩
        | .a1, .a2 | .a2, .a1 | .b1, .b2 | .b2, .b1 =>
          exact ⟨fun h => False.elim (Real.ne_of_lt (hgn_lt1 t) h), fun h => nomatch h⟩
      symm := fun i j t _ => by
        cases i <;> cases j <;> rfl
      triangle := fun i j k u v hu hv => by
        have hpos_ij : 0 ≤ dist4Table fn fm gn i j u := by
          match i, j with
          | .a1, .a1 | .b1, .b1 | .a2, .a2 | .b2, .b2 => exact Real.le_of_lt Real.zero_lt_one
          | .a1, .b1 | .b1, .a1 | .a1, .b2 | .b2, .a1 | .b1, .a2 | .a2, .b1 => exact Real.le_of_lt (hfn_pos u)
          | .a2, .b2 | .b2, .a2 => exact Real.le_of_lt (hfm_pos u)
          | .a1, .a2 | .a2, .a1 | .b1, .b2 | .b2, .b1 => exact Real.le_of_lt (hgn_pos u)
        have hle_ij : dist4Table fn fm gn i j u ≤ 1 := by
          match i, j with
          | .a1, .a1 | .b1, .b1 | .a2, .a2 | .b2, .b2 => exact Real.le_refl 1
          | .a1, .b1 | .b1, .a1 | .a1, .b2 | .b2, .a1 | .b1, .a2 | .a2, .b1 => exact Real.le_of_lt (hfn_lt1 u)
          | .a2, .b2 | .b2, .a2 => exact Real.le_of_lt (hfm_lt1 u)
          | .a1, .a2 | .a2, .a1 | .b1, .b2 | .b2, .b1 => exact Real.le_of_lt (hgn_lt1 u)
        have hpos_jk : 0 ≤ dist4Table fn fm gn j k v := by
          match j, k with
          | .a1, .a1 | .b1, .b1 | .a2, .a2 | .b2, .b2 => exact Real.le_of_lt Real.zero_lt_one
          | .a1, .b1 | .b1, .a1 | .a1, .b2 | .b2, .a1 | .b1, .a2 | .a2, .b1 => exact Real.le_of_lt (hfn_pos v)
          | .a2, .b2 | .b2, .a2 => exact Real.le_of_lt (hfm_pos v)
          | .a1, .a2 | .a2, .a1 | .b1, .b2 | .b2, .b1 => exact Real.le_of_lt (hgn_pos v)
        have hle_jk : dist4Table fn fm gn j k v ≤ 1 := by
          match j, k with
          | .a1, .a1 | .b1, .b1 | .a2, .a2 | .b2, .b2 => exact Real.le_refl 1
          | .a1, .b1 | .b1, .a1 | .a1, .b2 | .b2, .a1 | .b1, .a2 | .a2, .b1 => exact Real.le_of_lt (hfn_lt1 v)
          | .a2, .b2 | .b2, .a2 => exact Real.le_of_lt (hfm_lt1 v)
          | .a1, .a2 | .a2, .a1 | .b1, .b2 | .b2, .b1 => exact Real.le_of_lt (hgn_lt1 v)
        refine Real.le_trans (T.le_min hpos_ij hle_ij hpos_jk hle_jk) ?_
        have hu_le : u ≤ u + v := Real.le_of_lt (by have := Real.add_lt_add_left u hv; rwa [Real.add_zero] at this)
        have hv_le : v ≤ u + v := Real.le_of_lt (by have := Real.add_lt_add_right v hu; rwa [Real.zero_add] at this)
        exact dist4Table_tri fn fm gn u v hfn_lt1 hfm_lt1 hgn_lt1
          (hfn_mono hu_le) (hfn_mono hv_le) (hfm_mono hu_le) (hfm_mono hv_le)
          (hgn_mono hu_le) (hgn_mono hv_le)
          (Real.le_trans (hfm_le_fn u) (hfn_mono hu_le))
          (Real.le_trans (hfm_le_fn v) (hfn_mono hv_le))
          (hT4 u v hu hv)
          (by rw [Real.add_comm u v]; exact Real.le_trans (Real.le_min (Real.min_le_right _ _) (Real.min_le_left _ _)) (hT4 v u hv hu))
          (hT5 u v hu hv)
          (Real.le_trans (Real.le_min (Real.le_trans (Real.min_le_left _ _) (hfm_le_fn u)) (Real.min_le_right _ _)) (hT5 u v hu hv))
          (Real.le_trans (Real.le_min (Real.min_le_left _ _) (Real.le_trans (Real.min_le_right _ _) (hfm_le_fn v))) (hT5 u v hu hv))
          i j k
      cont_t := fun i j t _ ε hε => by
        have h1 : ∃ δ : Real, 0 < δ ∧ ∀ t' : Real, 0 < t' → Real.abs (t - t') < δ → Real.abs ((1 : Real) - 1) < ε :=
          ⟨1, Real.zero_lt_one, fun _ _ _ => by rw [Real.abs_sub_self]; exact hε⟩
        have hfn_c : ∃ δ : Real, 0 < δ ∧ ∀ t' : Real, 0 < t' → Real.abs (t - t') < δ → Real.abs (fn t - fn t') < ε := by
          rcases ramp_cont (one_sub_invNatQ_lt_one n hn) hαβ t ε hε with ⟨δ, hδpos, hδ⟩
          exact ⟨δ, hδpos, fun t' _ hlt => hδ t' hlt⟩
        have hfm_c : ∃ δ : Real, 0 < δ ∧ ∀ t' : Real, 0 < t' → Real.abs (t - t') < δ → Real.abs (fm t - fm t') < ε := by
          rcases ramp_cont (one_sub_invNatQ_lt_one m hm) hαβ t ε hε with ⟨δ, hδpos, hδ⟩
          exact ⟨δ, hδpos, fun t' _ hlt => hδ t' hlt⟩
        have hgn_c : ∃ δ : Real, 0 < δ ∧ ∀ t' : Real, 0 < t' → Real.abs (t - t') < δ → Real.abs (gn t - gn t') < ε := by
          rcases ramp_cont (invNatQ_lt_twoInvNatQ n hn) hαn t ε hε with ⟨δ, hδpos, hδ⟩
          exact ⟨δ, hδpos, fun t' _ hlt => hδ t' hlt⟩
        match i, j with
        | .a1, .a1 | .b1, .b1 | .a2, .a2 | .b2, .b2 => exact h1
        | .a1, .b1 | .b1, .a1 | .a1, .b2 | .b2, .a1 | .b1, .a2 | .a2, .b1 => exact hfn_c
        | .a2, .b2 | .b2, .a2 => exact hfm_c
        | .a1, .a2 | .a2, .a1 | .b1, .b2 | .b2, .b1 => exact hgn_c }

/-- Lower bound on `M_GH(X_n, X_m, t)` via `gluing4Space`: `g_n(t) ≤ M_GH(X_n, X_m, t)` for `n ≤ m`. -/
theorem M_GH_twoPoint_ge (T : ContinuousTNorm) (α β : Q) (hα : (0 : Q) < α) (hαβ : α < β) (hβ : β < (1 : Q))
    (n m : Nat) (hn4 : 4 ≤ n) (hnm : n ≤ m)
    (hβn : β < (1 : Q) - invNatQ n (by omega))
    (t : Real) (ht : 0 < t) :
    ∃ hne : ∃ v, GHSet (twoPointFMS T α β hα hαβ hβ n (by omega))
                       (twoPointFMS T α β hα hαβ hβ m (by omega)) t ht v,
      gRamp α n (by omega) (Q.lt_trans hαβ hβn) t ≤
      M_GH (twoPointFMS T α β hα hαβ hβ n (by omega))
           (twoPointFMS T α β hα hαβ hβ m (by omega)) t ht hne := by
  let Z := gluing4Space T α β hα hαβ hβ n m hn4 hnm hβn
  let F₁ : Bool → Pt4 := fun b => if b then .b1 else .a1
  let F₂ : Bool → Pt4 := fun b => if b then .b2 else .a2
  have hF₁ : IsIsometricEmbedding (twoPointFMS T α β hα hαβ hβ n (by omega)).space Z F₁ := by
    intro x y s hs; cases x <;> cases y <;> rfl
  have hF₂ : IsIsometricEmbedding (twoPointFMS T α β hα hαβ hβ m (by omega)).space Z F₂ := by
    intro x y s hs; cases x <;> cases y <;> rfl
  have hne : ∃ v, GHSet (twoPointFMS T α β hα hαβ hβ n (by omega))
                        (twoPointFMS T α β hα hαβ hβ m (by omega)) t ht v :=
    ⟨_, Z, F₁, F₂, hF₁, hF₂, rfl⟩
  refine ⟨hne, Real.le_trans ?_ (le_M_GH hne Z F₁ F₂ hF₁ hF₂)⟩
  apply Real.le_min
  · apply le_dirHausdorff
    rintro z ⟨b, rfl⟩
    cases b
    · exact le_distPtSet Z (F₁ false) (SetImage F₂) _ t ht ⟨false, rfl⟩
    · exact le_distPtSet Z (F₁ true) (SetImage F₂) _ t ht ⟨true, rfl⟩
  · apply le_dirHausdorff
    rintro z ⟨b, rfl⟩
    cases b
    · exact le_distPtSet Z (F₂ false) (SetImage F₁) _ t ht ⟨false, rfl⟩
    · exact le_distPtSet Z (F₂ true) (SetImage F₁) _ t ht ⟨true, rfl⟩

/-! ### 6.5: 3-point space `Z'_n` and exact separation of `M_GH(X_n, P, t)` across `t = 1/2` -/

/-- Three-point carrier for the lower-bound gluing space `Z'_n`. -/
inductive Pt3 : Type
  | a | b | p
  deriving DecidableEq

/-- 3-point gluing space `Z'_n` on `Pt3` (`a, b` = `X_n`, `p` = `P`) giving `f_n(2t) ≤ M_GH(X_n, P, t)`. -/
def gluing3Space (T : ContinuousTNorm) (α β : Q) (hα : (0 : Q) < α) (hαβ : α < β) (hβ : β < (1 : Q))
    (n : Nat) (hn : 0 < n) : FuzzyMetricSpace.{0} T := by
  let fn := fRamp α β hαβ n hn
  let dist3 : Pt3 → Pt3 → Real → Real := fun i j s =>
    match i, j with
    | .a, .a | .b, .b | .p, .p => 1
    | .a, .b | .b, .a => fn s
    | .a, .p | .p, .a | .b, .p | .p, .b => fn (s + s)
  have hfn_pos : ∀ s, 0 < fn s := fun s => Real.lt_of_lt_of_le (Real.ofQ_lt_iff.mpr hα) (ramp_ge_lo _ _ s)
  have hfn_lt1 : ∀ s, fn s < 1 := fun s => Real.lt_of_le_of_lt (ramp_le_hi _ _ s) (Real.ofQ_lt_iff.mpr hβ)
  have hfn_mono : ∀ {u v : Real}, u ≤ v → fn u ≤ fn v := fun h => ramp_mono _ _ h
  have hmin_2 : ∀ (u v : Real), Real.min (fn (u + u)) (fn (v + v)) ≤ fn (u + v) := by
    intro u v
    rcases Real.le_total u v with huv | hvu
    · exact Real.le_trans (Real.min_le_left _ _) (hfn_mono (Real.add_le_add_left u huv))
    · exact Real.le_trans (Real.min_le_right _ _) (hfn_mono (Real.add_le_add_right v hvu))
  refine
    { Carrier := Pt3
      M := fun i j t _ => dist3 i j t
      pos := fun i j t _ => by
        cases i <;> cases j
        all_goals first | exact Real.zero_lt_one | exact hfn_pos _
      le_one := fun i j t _ => by
        cases i <;> cases j
        all_goals first | exact Real.le_refl 1 | exact Real.le_of_lt (hfn_lt1 _)
      eq_one_iff := fun i j t _ => by
        cases i <;> cases j
        all_goals
          first
          | exact ⟨fun _ => rfl, fun _ => rfl⟩
          | exact ⟨fun h => False.elim (Real.ne_of_lt (hfn_lt1 _) h), fun h => nomatch h⟩
      symm := fun i j t _ => by
        cases i <;> cases j <;> rfl
      triangle := fun i j k u v hu hv => by
        have hpos_ij : 0 ≤ dist3 i j u := by
          cases i <;> cases j
          all_goals first | exact Real.le_of_lt Real.zero_lt_one | exact Real.le_of_lt (hfn_pos _)
        have hle_ij : dist3 i j u ≤ 1 := by
          cases i <;> cases j
          all_goals first | exact Real.le_refl 1 | exact Real.le_of_lt (hfn_lt1 _)
        have hpos_jk : 0 ≤ dist3 j k v := by
          cases j <;> cases k
          all_goals first | exact Real.le_of_lt Real.zero_lt_one | exact Real.le_of_lt (hfn_pos _)
        have hle_jk : dist3 j k v ≤ 1 := by
          cases j <;> cases k
          all_goals first | exact Real.le_refl 1 | exact Real.le_of_lt (hfn_lt1 _)
        refine Real.le_trans (T.le_min hpos_ij hle_ij hpos_jk hle_jk) ?_
        have hu_le : u ≤ u + v := Real.le_of_lt (by have := Real.add_lt_add_left u hv; rwa [Real.add_zero] at this)
        have hv_le : v ≤ u + v := Real.le_of_lt (by have := Real.add_lt_add_right v hu; rwa [Real.zero_add] at this)
        have hu_le2 : u ≤ (u + v) + (u + v) := Real.le_trans hu_le (Real.le_of_lt (by
          have := Real.add_lt_add_left (u + v) (Real.add_pos hu hv); rwa [Real.add_zero] at this))
        have hv_le2 : v ≤ (u + v) + (u + v) := Real.le_trans hv_le (Real.le_of_lt (by
          have := Real.add_lt_add_left (u + v) (Real.add_pos hu hv); rwa [Real.add_zero] at this))
        have hu2_le2 : u + u ≤ (u + v) + (u + v) := Real.add_le_add hu_le hu_le
        have hv2_le2 : v + v ≤ (u + v) + (u + v) := Real.add_le_add hv_le hv_le
        cases i <;> cases j <;> cases k <;> dsimp only [dist3]
        all_goals
          first
          | exact Real.le_trans (Real.min_le_left _ _) (Real.le_refl 1)
          | exact Real.le_trans (Real.min_le_left _ _) (Real.le_of_lt (hfn_lt1 _))
          | exact Real.le_trans (Real.min_le_left _ _) (hfn_mono hu_le)
          | exact Real.le_trans (Real.min_le_right _ _) (hfn_mono hv_le)
          | exact Real.le_trans (Real.min_le_left _ _) (hfn_mono hu_le2)
          | exact Real.le_trans (Real.min_le_right _ _) (hfn_mono hv_le2)
          | exact Real.le_trans (Real.min_le_left _ _) (hfn_mono hu2_le2)
          | exact Real.le_trans (Real.min_le_right _ _) (hfn_mono hv2_le2)
          | exact hmin_2 u v
      cont_t := fun i j t _ ε hε => by
        have hcont2 : ∃ δ : Real, 0 < δ ∧ ∀ t' : Real, Real.abs (t - t') < δ →
            Real.abs (fn (t + t) - fn (t' + t')) < ε := by
          rcases ramp_cont (one_sub_invNatQ_lt_one n hn) hαβ (t + t) ε hε with ⟨δ, hδpos, hδ⟩
          refine ⟨Real.half δ, Real.half_pos hδpos, fun t' ht' => hδ (t' + t') ?_⟩
          have hsub : (t + t) - (t' + t') = (t - t') + (t - t') := by
            rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]
            have hneg : -(t' + t') = (-t') + (-t') := by
              have ha : (t' + t') + ((-t') + (-t')) = 0 := by
                rw [Real.add_assoc, ← Real.add_assoc t' (-t'), Real.add_neg_cancel, Real.zero_add, Real.add_neg_cancel]
              have hb := congrArg ((-(t' + t')) + ·) ha
              rw [← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.add_zero] at hb
              exact hb.symm
            rw [hneg, Real.add_assoc, ← Real.add_assoc t (-t'), Real.add_comm t (-t'),
                Real.add_assoc (-t') t (-t'), ← Real.add_assoc t (-t'), Real.add_comm (-t') t]
          rw [hsub]
          have hlt := Real.abs_lt.mp ht'
          apply Real.abs_lt.mpr
          constructor
          · have h1 := Real.add_lt_add_left (-(Real.half δ)) hlt.1
            have h2 := Real.add_lt_add_right (t - t') hlt.1
            have h3 := Real.lt_trans h1 h2
            have hneg : -(Real.half δ) + -(Real.half δ) = -δ := by
              have ha : (Real.half δ + Real.half δ) + (-(Real.half δ) + -(Real.half δ)) = 0 := by
                rw [Real.add_assoc, ← Real.add_assoc (Real.half δ) (-(Real.half δ)),
                    Real.add_neg_cancel, Real.zero_add, Real.add_neg_cancel]
              rw [Real.half_add_half] at ha
              have hb := congrArg ((-δ) + ·) ha
              rw [← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.add_zero] at hb
              exact hb
            rwa [hneg] at h3
          · have h1 := Real.add_lt_add_left (Real.half δ) hlt.2
            have h2 := Real.add_lt_add_right (t - t') hlt.2
            have h3 := Real.lt_trans h2 h1
            rwa [Real.half_add_half] at h3
        cases i <;> cases j <;> dsimp only [dist3]
        all_goals
          first
          | exact ⟨1, Real.zero_lt_one, fun _ _ _ => by rw [Real.abs_sub_self]; exact hε⟩
          | (rcases ramp_cont (one_sub_invNatQ_lt_one n hn) hαβ t ε hε with ⟨δ, hδpos, hδ⟩; exact ⟨δ, hδpos, fun t' _ hlt => hδ t' hlt⟩)
          | (rcases hcont2 with ⟨δ, hδpos, hδ⟩; exact ⟨δ, hδpos, fun t' _ hlt => hδ t' hlt⟩) }

/-- Lower bound: `f_n(2t) ≤ M_GH(X_n, P, t)`. -/
theorem M_GH_twoPoint_onePoint_ge (T : ContinuousTNorm) (α β : Q) (hα : (0 : Q) < α) (hαβ : α < β) (hβ : β < (1 : Q))
    (n : Nat) (hn : 0 < n) (t : Real) (ht : 0 < t) :
    ∃ hne : ∃ v, GHSet (twoPointFMS T α β hα hαβ hβ n hn) (onePointFMS T) t ht v,
      fRamp α β hαβ n hn (t + t) ≤
      M_GH (twoPointFMS T α β hα hαβ hβ n hn) (onePointFMS T) t ht hne := by
  let Z := gluing3Space T α β hα hαβ hβ n hn
  let F₁ : Bool → Pt3 := fun b => if b then .b else .a
  let F₂ : Unit → Pt3 := fun _ => .p
  have hF₁ : IsIsometricEmbedding (twoPointFMS T α β hα hαβ hβ n hn).space Z F₁ := by
    intro x y s hs; cases x <;> cases y <;> rfl
  have hF₂ : IsIsometricEmbedding (onePointFMS T).space Z F₂ := by
    intro x y s hs; cases x; cases y; rfl
  have hne : ∃ v, GHSet (twoPointFMS T α β hα hαβ hβ n hn) (onePointFMS T) t ht v :=
    ⟨_, Z, F₁, F₂, hF₁, hF₂, rfl⟩
  refine ⟨hne, Real.le_trans ?_ (le_M_GH hne Z F₁ F₂ hF₁ hF₂)⟩
  apply Real.le_min
  · apply le_dirHausdorff
    rintro z ⟨b, rfl⟩
    cases b
    · exact le_distPtSet Z (F₁ false) (SetImage F₂) _ t ht ⟨(), rfl⟩
    · exact le_distPtSet Z (F₁ true) (SetImage F₂) _ t ht ⟨(), rfl⟩
  · apply le_dirHausdorff
    rintro z ⟨u, rfl⟩
    cases u
    exact le_distPtSet Z (F₂ ()) (SetImage F₁) _ t ht ⟨false, rfl⟩

/-- Upper bound: for `2t ≤ 1 - 1/n`, `M_GH(X_n, P, t) ≤ ofQ γ` (where `ofQ α < T.op (ofQ γ) (ofQ γ)`). -/
theorem M_GH_twoPoint_onePoint_le (T : ContinuousTNorm) (α γ β : Q)
    (hα : (0 : Q) < α) (hαγ : α < γ) (hγβ : γ < β) (hβ : β < (1 : Q))
    (hsep : Real.ofQ α < T.op (Real.ofQ γ) (Real.ofQ γ))
    (n : Nat) (hn : 0 < n) (t : Real) (ht : 0 < t)
    (ht_small : t + t ≤ Real.ofQ ((1 : Q) - invNatQ n hn))
    (hne : ∃ v, GHSet (twoPointFMS T α β hα (Q.lt_trans hαγ hγβ) hβ n hn) (onePointFMS T) t ht v) :
    M_GH (twoPointFMS T α β hα (Q.lt_trans hαγ hγβ) hβ n hn) (onePointFMS T) t ht hne ≤ Real.ofQ γ := by
  apply M_GH_le
  intro Z F₁ F₂ hF₁ hF₂
  let a := F₁ false
  let b := F₁ true
  let z := F₂ ()
  have hne1 : ∃ x, SetImage F₁ x := setImage_nonempty ⟨false⟩ F₁
  have hne2 : ∃ x, SetImage F₂ x := setImage_nonempty ⟨()⟩ F₂
  let c := M_H Z (SetImage F₁) (SetImage F₂) hne1 hne2 t ht
  have hc_a : c ≤ Z.M a z t ht := by
    have h1 : c ≤ dirHausdorff Z (SetImage F₁) (SetImage F₂) hne1 hne2 t ht := Real.min_le_left _ _
    have h2 : dirHausdorff Z (SetImage F₁) (SetImage F₂) hne1 hne2 t ht ≤ distPtSet Z a (SetImage F₂) hne2 t ht :=
      Real.sInf_le _ _ ⟨a, ⟨false, rfl⟩, rfl⟩
    have h3 : distPtSet Z a (SetImage F₂) hne2 t ht ≤ Z.M a z t ht :=
      Real.sSup_le _ _ (fun _ ⟨w, ⟨u, hu⟩, hv⟩ => by cases u; subst hu; rw [hv]; exact Real.le_refl _)
    exact Real.le_trans h1 (Real.le_trans h2 h3)
  have hc_b : c ≤ Z.M z b t ht := by
    rw [Z.symm z b t ht]
    have h1 : c ≤ dirHausdorff Z (SetImage F₁) (SetImage F₂) hne1 hne2 t ht := Real.min_le_left _ _
    have h2 : dirHausdorff Z (SetImage F₁) (SetImage F₂) hne1 hne2 t ht ≤ distPtSet Z b (SetImage F₂) hne2 t ht :=
      Real.sInf_le _ _ ⟨b, ⟨true, rfl⟩, rfl⟩
    have h3 : distPtSet Z b (SetImage F₂) hne2 t ht ≤ Z.M b z t ht :=
      Real.sSup_le _ _ (fun _ ⟨w, ⟨u, hu⟩, hv⟩ => by cases u; subst hu; rw [hv]; exact Real.le_refl _)
    exact Real.le_trans h1 (Real.le_trans h2 h3)
  -- If ofQ γ < c, then T.op (ofQ γ) (ofQ γ) ≤ T.op (M a z t) (M z b t) ≤ M a b (2t) = f_n(2t) = ofQ α, contradiction!
  apply Real.le_of_not_lt
  intro hlt
  have hγ0 : (0 : Real) ≤ Real.ofQ γ := Real.le_of_lt (Real.ofQ_lt_iff.mpr (Q.lt_trans hα hαγ))
  have hγ1 : Real.ofQ γ ≤ 1 := Real.le_of_lt (Real.ofQ_lt_iff.mpr (Q.lt_trans hγβ hβ))
  have hmono : T.op (Real.ofQ γ) (Real.ofQ γ) ≤ T.op (Z.M a z t ht) (Z.M z b t ht) :=
    T.mono hγ0 hγ1 hγ0 hγ1 (Z.nonneg a z t ht) (Z.le_one a z t ht) (Z.nonneg z b t ht) (Z.le_one z b t ht)
      (Real.le_trans (Real.le_of_lt hlt) hc_a) (Real.le_trans (Real.le_of_lt hlt) hc_b)
  have htri : T.op (Z.M a z t ht) (Z.M z b t ht) ≤ Z.M a b (t + t) (Real.add_pos ht ht) :=
    Z.triangle a z b t t ht ht
  have hiso : Z.M a b (t + t) (Real.add_pos ht ht) = fRamp α β (Q.lt_trans hαγ hγβ) n hn (t + t) :=
    hF₁ false true (t + t) (Real.add_pos ht ht)
  have hfn_eq : fRamp α β (Q.lt_trans hαγ hγβ) n hn (t + t) = Real.ofQ α :=
    ramp_eq_lo _ _ ht_small
  rw [hiso, hfn_eq] at htri
  exact Real.not_le_of_lt hsep (Real.le_trans hmono htri)

/-! ### 6.6: Continuity of `M(·, y, t)` along convergent sequences and Main Theorem 1 -/

/-- In any George–Veeramani fuzzy metric space, if `x_n → lim` and `M(x_n, y, t) ≥ c` eventually,
    then `M(lim, y, t) ≥ c`. -/
theorem ge_of_converges_ge {Y : FuzzyMetricSpace.{u} T} {x : Nat → Y.Carrier} {lim y : Y.Carrier}
    (hconv : Converges Y x lim) (t : Real) (ht : 0 < t) (c : Real)
    (hevent : ∃ N : Nat, ∀ n : Nat, N ≤ n → c ≤ Y.M (x n) y t ht) :
    c ≤ Y.M lim y t ht := by
  apply Real.le_of_not_lt
  intro hlt
  -- hlt : M(lim, y, t) < c. Set gap = (c - M(lim, y, t)) / 2 > 0.
  let gap := Real.half (c - Y.M lim y t ht)
  have hgap : 0 < gap := Real.half_pos (Real.sub_pos.mpr hlt)
  -- By cont_t of M(lim, y, -) at t, pick δ > 0 so |M(lim, y, t) - M(lim, y, t')| < gap
  rcases Y.cont_t lim y t ht gap hgap with ⟨δ, hδpos, hδ⟩
  let d := Real.half δ
  have hd_pos : 0 < d := Real.half_pos hδpos
  have hd_lt_δ : d < δ := Real.half_lt_self hδpos
  have htd_pos : 0 < t + d := Real.add_pos ht hd_pos
  have habs_d : Real.abs (t - (t + d)) < δ := by
    have h1 : t - (t + d) = -d := by
      rw [Real.sub_eq_add_neg]
      have hneg : -(t + d) = (-t) + (-d) := by
        have ha : (t + d) + ((-t) + (-d)) = 0 := by
          rw [Real.add_assoc, ← Real.add_assoc d (-t), Real.add_comm d (-t),
              Real.add_assoc (-t) d (-d), Real.add_neg_cancel, Real.add_zero, Real.add_neg_cancel]
        have hb := congrArg ((-(t + d)) + ·) ha
        rw [← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.add_zero] at hb
        exact hb.symm
      rw [hneg, ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
    rw [h1]
    exact Real.abs_lt.mpr ⟨Real.neg_lt_neg hd_lt_δ,
      Real.lt_trans (by have := Real.neg_lt_neg hd_pos; rwa [Real.neg_zero] at this) hδpos⟩
  have hMtd_lt : Y.M lim y (t + d) htd_pos < Y.M lim y t ht + gap := by
    have h1 := (Real.abs_lt.mp (hδ (t + d) htd_pos habs_d)).1
    -- -gap < M(t) - M(t+d) → M(t+d) < M(t) + gap
    have h2 := Real.add_lt_add_right (Y.M lim y (t + d) htd_pos) h1
    rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at h2
    have h3 := Real.add_lt_add_left gap h2
    rwa [← Real.add_assoc, Real.add_neg_cancel, Real.zero_add, Real.add_comm gap] at h3
  -- Notice M(lim, y, t) + gap = c - gap, so c - M(lim, y, t+d) > gap > 0.
  -- Since c ≤ M(x_n, y, t) ≤ 1 and T.op c 1 = c, pick ε > 0 so T.op c (1 - ε) > M(lim, y, t+d).
  rcases hevent with ⟨N₁, hN₁⟩
  have hc_le1 : c ≤ 1 := Real.le_trans (hN₁ N₁ (Nat.le_refl _)) (Y.le_one (x N₁) y t ht)
  have hc_pos : 0 < c := Real.lt_of_le_of_lt (Y.nonneg lim y t ht) hlt
  have hMtd_lt_c : Y.M lim y (t + d) htd_pos < c := by
    have hsum : Y.M lim y t ht + gap < c := by
      have h1 : gap < c - Y.M lim y t ht := Real.half_lt_self (Real.sub_pos.mpr hlt)
      have h2 := Real.add_lt_add_left (Y.M lim y t ht) h1
      rwa [Real.sub_eq_add_neg, Real.add_comm c (-(Y.M lim y t ht)), ← Real.add_assoc,
           Real.add_neg_cancel, Real.zero_add] at h2
    exact Real.lt_trans hMtd_lt hsum
  have hgap2 : 0 < c - Y.M lim y (t + d) htd_pos := Real.sub_pos.mpr hMtd_lt_c
  rcases T.cont (Real.le_of_lt hc_pos) hc_le1 (Real.le_of_lt Real.zero_lt_one) (Real.le_refl 1) hgap2 with ⟨η, hηpos, hη⟩
  let ε := Real.min (Real.half η) (Real.half 1)
  have hε0 : 0 < ε := Real.lt_min (Real.half_pos hηpos) (Real.half_pos Real.zero_lt_one)
  have hε1 : ε < 1 := Real.lt_of_le_of_lt (Real.min_le_right _ _) (Real.half_lt_self Real.zero_lt_one)
  have hεη : ε < η := Real.lt_of_le_of_lt (Real.min_le_left _ _) (Real.half_lt_self hηpos)
  rcases hconv ε hε0 d hd_pos with ⟨N₂, hN₂⟩
  let n := N₁ + N₂
  have hxn_y : c ≤ Y.M (x n) y t ht := hN₁ n (Nat.le_add_right _ _)
  have hxn_lim : 1 - ε < Y.M (x n) lim d hd_pos := hN₂ n (Nat.le_add_left _ _)
  have h1ε_0 : 0 ≤ 1 - ε := Real.le_of_lt (Real.sub_pos.mpr hε1)
  have h1ε_1 : 1 - ε ≤ 1 := by have := Real.sub_le_sub_left (a := (1 : Real)) (Real.le_of_lt hε0); rwa [Real.sub_zero] at this
  have hnear := hη (Real.le_of_lt hc_pos) hc_le1 h1ε_0 h1ε_1
    (by rw [Real.abs_sub_self]; exact hηpos)
    (by
      rw [Real.sub_sub_self_cancel]
      exact Real.abs_lt.mpr ⟨Real.lt_trans (by have := Real.neg_lt_neg hηpos; rwa [Real.neg_zero] at this) hε0, hεη⟩)
  rw [T.one_right (Real.le_of_lt hc_pos) hc_le1] at hnear
  have hT_gt : Y.M lim y (t + d) htd_pos < T.op c (1 - ε) := by
    have hlt2 := (Real.abs_lt.mp hnear).2
    have h1 := Real.add_lt_add_left (-c) hlt2
    rw [Real.sub_eq_add_neg c (T.op c (1 - ε)), Real.sub_eq_add_neg c (Y.M lim y (t + d) htd_pos),
        ← Real.add_assoc, ← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.zero_add] at h1
    have h2 := Real.neg_lt_neg h1
    rwa [Real.neg_neg, Real.neg_neg] at h2
  have hmono : T.op c (1 - ε) ≤ T.op (Y.M lim (x n) d hd_pos) (Y.M (x n) y t ht) := by
    rw [T.comm (Y.nonneg lim (x n) d hd_pos) (Y.le_one lim (x n) d hd_pos) (Y.nonneg (x n) y t ht) (Y.le_one (x n) y t ht)]
    rw [Y.symm lim (x n) d hd_pos]
    exact T.mono (Real.le_of_lt hc_pos) hc_le1 h1ε_0 h1ε_1
      (Y.nonneg (x n) y t ht) (Y.le_one (x n) y t ht) (Y.nonneg (x n) lim d hd_pos) (Y.le_one (x n) lim d hd_pos)
      hxn_y (Real.le_of_lt hxn_lim)
  have htri := Y.triangle lim (x n) y d t hd_pos ht
  rw [Y.M_proof_irrel lim y (Real.add_pos hd_pos ht) htd_pos (Real.add_comm d t)] at htri
  exact Real.lt_irrefl _ (Real.lt_of_lt_of_le hT_gt (Real.le_trans hmono htri))

/-- In any George–Veeramani fuzzy metric space, if `x_n → lim` and `M(x_n, y, t) ≤ c` eventually,
    then `M(lim, y, t) ≤ c`. -/
theorem le_of_converges_le {Y : FuzzyMetricSpace.{u} T} {x : Nat → Y.Carrier} {lim y : Y.Carrier}
    (hconv : Converges Y x lim) (t : Real) (ht : 0 < t) (c : Real)
    (hevent : ∃ N : Nat, ∀ n : Nat, N ≤ n → Y.M (x n) y t ht ≤ c) :
    Y.M lim y t ht ≤ c := by
  apply Real.le_of_not_lt
  intro hlt
  -- hlt : c < M(lim, y, t). Set gap = (M(lim, y, t) - c) / 2 > 0.
  let gap := Real.half (Y.M lim y t ht - c)
  have hgap : 0 < gap := Real.half_pos (Real.sub_pos.mpr hlt)
  rcases Y.cont_t lim y t ht gap hgap with ⟨δ, hδpos, hδ⟩
  let d := Real.min (Real.half t) (Real.half δ)
  have hd_pos : 0 < d := Real.lt_min (Real.half_pos ht) (Real.half_pos hδpos)
  have hd_lt_t : d < t := Real.lt_of_le_of_lt (Real.min_le_left _ _) (Real.half_lt_self ht)
  have hd_lt_δ : d < δ := Real.lt_of_le_of_lt (Real.min_le_right _ _) (Real.half_lt_self hδpos)
  let t₀ := t - d
  have ht₀ : 0 < t₀ := Real.sub_pos.mpr hd_lt_t
  have habs_t : Real.abs (t - t₀) < δ := by
    rw [Real.sub_sub_self_cancel]
    exact Real.abs_lt.mpr ⟨Real.lt_trans (by have := Real.neg_lt_neg hδpos; rwa [Real.neg_zero] at this) hd_pos, hd_lt_δ⟩
  have hMt₀_gt : c < Y.M lim y t₀ ht₀ := by
    have h1 := (Real.abs_lt.mp (hδ t₀ ht₀ habs_t)).2
    have hgap_lt : gap < Y.M lim y t ht - c := Real.half_lt_self (Real.sub_pos.mpr hlt)
    have h2 := Real.lt_trans h1 hgap_lt
    have h3 := Real.add_lt_add_left (-(Y.M lim y t ht)) h2
    rw [Real.sub_eq_add_neg (Y.M lim y t ht) (Y.M lim y t₀ ht₀), Real.sub_eq_add_neg (Y.M lim y t ht) c,
        ← Real.add_assoc, ← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.zero_add] at h3
    have h4 := Real.neg_lt_neg h3
    rwa [Real.neg_neg, Real.neg_neg] at h4
  let r₀ := Y.M lim y t₀ ht₀
  have hgap2 : 0 < r₀ - c := Real.sub_pos.mpr hMt₀_gt
  rcases T.cont (Y.nonneg lim y t₀ ht₀) (Y.le_one lim y t₀ ht₀) (Real.le_of_lt Real.zero_lt_one) (Real.le_refl 1) hgap2 with ⟨η, hηpos, hη⟩
  let ε := Real.min (Real.half η) (Real.half 1)
  have hε0 : 0 < ε := Real.lt_min (Real.half_pos hηpos) (Real.half_pos Real.zero_lt_one)
  have hε1 : ε < 1 := Real.lt_of_le_of_lt (Real.min_le_right _ _) (Real.half_lt_self Real.zero_lt_one)
  have hεη : ε < η := Real.lt_of_le_of_lt (Real.min_le_left _ _) (Real.half_lt_self hηpos)
  rcases hevent with ⟨N₁, hN₁⟩
  rcases hconv ε hε0 d hd_pos with ⟨N₂, hN₂⟩
  let n := N₁ + N₂
  have hxn_y : Y.M (x n) y t ht ≤ c := hN₁ n (Nat.le_add_right _ _)
  have hxn_lim : 1 - ε < Y.M (x n) lim d hd_pos := hN₂ n (Nat.le_add_left _ _)
  have h1ε_0 : 0 ≤ 1 - ε := Real.le_of_lt (Real.sub_pos.mpr hε1)
  have h1ε_1 : 1 - ε ≤ 1 := by have := Real.sub_le_sub_left (a := (1 : Real)) (Real.le_of_lt hε0); rwa [Real.sub_zero] at this
  have hnear := hη (Y.nonneg lim y t₀ ht₀) (Y.le_one lim y t₀ ht₀) h1ε_0 h1ε_1
    (by rw [Real.abs_sub_self]; exact hηpos)
    (by
      rw [Real.sub_sub_self_cancel]
      exact Real.abs_lt.mpr ⟨Real.lt_trans (by have := Real.neg_lt_neg hηpos; rwa [Real.neg_zero] at this) hε0, hεη⟩)
  rw [T.one_right (Y.nonneg lim y t₀ ht₀) (Y.le_one lim y t₀ ht₀)] at hnear
  have hT_gt : c < T.op r₀ (1 - ε) := by
    have hlt2 := (Real.abs_lt.mp hnear).2
    have h1 := Real.add_lt_add_left (-r₀) hlt2
    rw [Real.sub_eq_add_neg r₀ (T.op r₀ (1 - ε)), Real.sub_eq_add_neg r₀ c,
        ← Real.add_assoc, ← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.zero_add] at h1
    have h2 := Real.neg_lt_neg h1
    rwa [Real.neg_neg, Real.neg_neg] at h2
  have hmono : T.op r₀ (1 - ε) ≤ T.op (Y.M (x n) lim d hd_pos) r₀ := by
    rw [T.comm (Y.nonneg (x n) lim d hd_pos) (Y.le_one (x n) lim d hd_pos) (Y.nonneg lim y t₀ ht₀) (Y.le_one lim y t₀ ht₀)]
    exact T.mono (Y.nonneg lim y t₀ ht₀) (Y.le_one lim y t₀ ht₀) h1ε_0 h1ε_1
      (Y.nonneg lim y t₀ ht₀) (Y.le_one lim y t₀ ht₀) (Y.nonneg (x n) lim d hd_pos) (Y.le_one (x n) lim d hd_pos)
      (Real.le_refl _) (Real.le_of_lt hxn_lim)
  have htri := Y.triangle (x n) lim y d t₀ hd_pos ht₀
  have hsum : d + t₀ = t := by
    show d + (t - d) = t
    rw [Real.sub_eq_add_neg, Real.add_comm t (-d), ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
  rw [Y.M_proof_irrel (x n) y (Real.add_pos hd_pos ht₀) ht hsum] at htri
  exact Real.lt_irrefl c (Real.lt_of_lt_of_le hT_gt (Real.le_trans hmono (Real.le_trans htri hxn_y)))

/-- **Theorem 1 (Disproof of the Completability Conjecture for `CFM`):**
    For EVERY continuous t-norm `T`, the fuzzy Gromov–Hausdorff space `CFM` is NOT
    completable: there does NOT exist ANY complete George–Veeramani fuzzy metric space
    `(Y, M_Y, T)` and ANY `M_GH`-preserving embedding `Φ : CompactFMS.{0} T → Y.Carrier`. -/
theorem CFM_not_completable (T : ContinuousTNorm) :
    ¬ ∃ (Y : FuzzyMetricSpace.{u} T) (Φ : CompactFMS.{0} T → Y.Carrier),
        IsComplete Y ∧
        ∀ (X₁ X₂ : CompactFMS.{0} T) (t : Real) (ht : 0 < t) (hne : ∃ v, GHSet X₁ X₂ t ht v),
          Y.M (Φ X₁) (Φ X₂) t ht = M_GH X₁ X₂ t ht hne := by
  rintro ⟨Y, Φ, hcomp, hiso⟩
  rcases exists_rational_levels T with ⟨α, γ, β, hα, hαγ, hγβ, hβ, hsep⟩
  have hαβ : α < β := Q.lt_trans hαγ hγβ
  -- Pick N₀ ≥ 4 such that 1 / N₀ < 1 - β (so β < 1 - 1/n for all n ≥ N₀)
  rcases Q.archimedean ((1 : Q) - β) (Q.sub_pos_iff.mpr hβ) with ⟨N₁, hN₁, h1N₁⟩
  let N₀ : Nat := N₁ + 4
  have hβn : ∀ k : Nat, β < (1 : Q) - invNatQ (N₀ + k) (by omega) := by
    intro k
    have hle : invNatQ (N₀ + k) (by omega) ≤ Q.mkFrac 1 N₁ hN₁ := by
      show (1 : Int) * (N₁ : Int) ≤ (1 : Int) * ((N₀ + k : Nat) : Int); omega
    have hlt : invNatQ (N₀ + k) (by omega) < (1 : Q) - β := Q.lt_of_le_of_lt hle h1N₁
    have h1 := Q.add_lt_add_left β hlt
    have h2 := Q.add_lt_add_right (-(invNatQ (N₀ + k) (by omega))) h1
    -- β + 1/n < 1 → β < 1 - 1/n
    show β.num * ((1 : Q) - invNatQ (N₀ + k) (by omega)).denInt <
         ((1 : Q) - invNatQ (N₀ + k) (by omega)).num * β.denInt
    have hraw : (1 : Int) * ((1 : Q) - β).denInt < ((1 : Q) - β).num * ((N₀ + k : Nat) : Int) := hlt
    have hd1 : ((1 : Q) - β).denInt = 1 * β.denInt := by rw [Q.denInt_sub]; rfl
    have hn1 : ((1 : Q) - β).num = 1 * β.denInt + (-β.num) * 1 := rfl
    have hd2 : ((1 : Q) - invNatQ (N₀ + k) (by omega)).denInt = 1 * ((N₀ + k : Nat) : Int) := by rw [Q.denInt_sub]; rfl
    have hn2 : ((1 : Q) - invNatQ (N₀ + k) (by omega)).num = 1 * ((N₀ + k : Nat) : Int) + (-1) * 1 := rfl
    rw [hd1, hn1] at hraw; rw [hd2, hn2]; grind
  -- Define the sequence X k := twoPointFMS (N₀ + k)
  let X : Nat → CompactFMS.{0} T := fun k => twoPointFMS T α β hα hαβ hβ (N₀ + k) (by omega)
  let P : CompactFMS.{0} T := onePointFMS T
  -- Step 1: (Φ (X k)) is Cauchy in Y
  have hCauchy : IsCauchy Y (fun k => Φ (X k)) := by
    intro ε hε t ht
    rcases Real.archimedean hε with ⟨K₁, hK₁, hε1⟩
    rcases Real.archimedean (Real.half_pos ht) with ⟨K₂, hK₂, ht2⟩
    refine ⟨K₁ + K₂, ?_⟩
    intro i j hi hj
    -- WLOG handle i ≤ j and j ≤ i via symmetry of Y.M
    have hle_case : ∀ a b : Nat, K₁ + K₂ ≤ a → a ≤ b → 1 - ε < Y.M (Φ (X a)) (Φ (X b)) t ht := by
      intro a b ha hab
      rcases M_GH_twoPoint_ge T α β hα hαβ hβ (N₀ + a) (N₀ + b) (by omega) (by omega) (hβn a) t ht with ⟨hne, hge⟩
      rw [hiso (X a) (X b) t ht hne]
      -- Show 2/(N₀ + a) ≤ t, so gRamp = 1 - 1/(N₀ + a) > 1 - ε
      have h2t : Real.ofQ (twoInvNatQ (N₀ + a) (by omega)) ≤ t := by
        have h1 : Real.ofQ (invNatQ (N₀ + a) (by omega)) ≤ Real.half t := by
          have hq : invNatQ (N₀ + a) (by omega) ≤ Q.mkFrac 1 K₂ hK₂ := by
            show (1 : Int) * (K₂ : Int) ≤ (1 : Int) * ((N₀ + a : Nat) : Int); omega
          exact Real.le_trans (Real.ofQ_le_iff.mpr hq) (Real.le_of_lt ht2)
        have h2 := Real.add_le_add h1 h1
        rw [Real.half_add_half, ← Real.ofQ_add] at h2
        have heq : Real.ofQ (invNatQ (N₀ + a) (by omega) + invNatQ (N₀ + a) (by omega)) =
                   Real.ofQ (twoInvNatQ (N₀ + a) (by omega)) :=
          Real.ofQ_eq_of_eqv (by
            show (1 * ((N₀ + a : Nat) : Int) + 1 * ((N₀ + a : Nat) : Int)) * ((N₀ + a : Nat) : Int) =
                 2 * (invNatQ (N₀ + a) (by omega) + invNatQ (N₀ + a) (by omega)).denInt
            rw [Q.denInt_add]
            change (1 * ((N₀ + a : Nat) : Int) + 1 * ((N₀ + a : Nat) : Int)) * ((N₀ + a : Nat) : Int) =
                   2 * (((N₀ + a : Nat) : Int) * ((N₀ + a : Nat) : Int))
            grind)
        rwa [heq] at h2
      have hgeq : gRamp α (N₀ + a) (by omega) (Q.lt_trans hαβ (hβn a)) t =
          Real.ofQ ((1 : Q) - invNatQ (N₀ + a) (by omega)) :=
        ramp_eq_hi _ _ h2t
      rw [hgeq, Real.ofQ_sub, Real.ofQ_one] at hge
      have hinv_lt : Real.ofQ (invNatQ (N₀ + a) (by omega)) < ε := by
        have hq : invNatQ (N₀ + a) (by omega) ≤ Q.mkFrac 1 K₁ hK₁ := by
          show (1 : Int) * (K₁ : Int) ≤ (1 : Int) * ((N₀ + a : Nat) : Int); omega
        exact Real.lt_of_le_of_lt (Real.ofQ_le_iff.mpr hq) hε1
      exact Real.lt_of_lt_of_le (Real.sub_lt_sub_left hinv_lt) hge
    rcases Nat.le_total i j with hij | hji
    · exact hle_case i j hi hij
    · rw [Y.symm (Φ (X i)) (Φ (X j)) t ht]; exact hle_case j i hj hji
  -- Step 2: By completeness of Y, Φ (X k) converges to some lim : Y.Carrier
  rcases hcomp (fun k => Φ (X k)) hCauchy with ⟨lim, hconv⟩
  -- Step 3: At t = 1/2, M_Y(lim, Φ P, 1/2) ≥ ofQ β
  have hhalf_pos : (0 : Real) < Real.ofQ Q.half := Real.ofQ_lt_iff.mpr Q.half_pos
  have hlim_ge_β : Real.ofQ β ≤ Y.M lim (Φ P) (Real.ofQ Q.half) hhalf_pos := by
    apply ge_of_converges_ge hconv (Real.ofQ Q.half) hhalf_pos (Real.ofQ β)
    refine ⟨0, fun k _ => ?_⟩
    rcases M_GH_twoPoint_onePoint_ge T α β hα hαβ hβ (N₀ + k) (by omega) (Real.ofQ Q.half) hhalf_pos with ⟨hne, hge⟩
    rw [hiso (X k) P (Real.ofQ Q.half) hhalf_pos hne]
    have h2half : Real.ofQ (1 : Q) ≤ Real.ofQ Q.half + Real.ofQ Q.half := by
      rw [← Real.ofQ_add]
      exact Real.ofQ_le_iff.mpr (by show (1 : Int) * (2 * 2) ≤ (1 * 2 + 1 * 2) * 1; omega)
    have hfn_eq : fRamp α β hαβ (N₀ + k) (by omega) (Real.ofQ Q.half + Real.ofQ Q.half) = Real.ofQ β :=
      ramp_eq_hi _ _ h2half
    rwa [hfn_eq] at hge
  -- Step 4: For EVERY t' ∈ (0, 1/2), M_Y(lim, Φ P, t') ≤ ofQ γ
  have hlim_le_γ : ∀ (t' : Real) (ht' : 0 < t'), t' < Real.ofQ Q.half →
      Y.M lim (Φ P) t' ht' ≤ Real.ofQ γ := by
    intro t' ht' ht'_lt
    apply le_of_converges_le hconv t' ht' (Real.ofQ γ)
    have h2t_lt1 : t' + t' < 1 := by
      have h1 := Real.add_lt_add_left t' ht'_lt
      have h2 := Real.add_lt_add_right (Real.ofQ Q.half) ht'_lt
      have h3 := Real.lt_trans h1 h2
      have hsum : Real.ofQ Q.half + Real.ofQ Q.half = 1 := by
        rw [← Real.ofQ_add, ← Real.ofQ_one]
        exact Real.ofQ_eq_of_eqv (by
          show (1 * 2 + 1 * 2) * (1 : Int) = 1 * (Q.half + Q.half).denInt
          rw [Q.denInt_add]; rfl)
      rwa [hsum] at h3
    rcases Real.archimedean (Real.sub_pos.mpr h2t_lt1) with ⟨K, hK, hKlt⟩
    refine ⟨K, fun k hk => ?_⟩
    rcases M_GH_twoPoint_onePoint_ge T α β hα hαβ hβ (N₀ + k) (by omega) t' ht' with ⟨hne, _⟩
    rw [hiso (X k) P t' ht' hne]
    apply M_GH_twoPoint_onePoint_le T α γ β hα hαγ hγβ hβ hsep (N₀ + k) (by omega) t' ht' _ hne
    have hinv_lt : Real.ofQ (invNatQ (N₀ + k) (by omega)) < 1 - (t' + t') := by
      have hq : invNatQ (N₀ + k) (by omega) ≤ Q.mkFrac 1 K hK := by
        show (1 : Int) * (K : Int) ≤ (1 : Int) * ((N₀ + k : Nat) : Int); omega
      exact Real.lt_of_le_of_lt (Real.ofQ_le_iff.mpr hq) hKlt
    have hsub := Real.sub_lt_sub_left (a := (1 : Real)) hinv_lt
    rw [Real.sub_sub_self_cancel, ← Real.ofQ_one, ← Real.ofQ_sub] at hsub
    exact Real.le_of_lt hsub
  -- Step 5: Contradiction with continuity of M_Y(lim, Φ P, -) at t = 1/2!
  have hgap : 0 < Real.ofQ β - Real.ofQ γ := Real.sub_pos.mpr (Real.ofQ_lt_iff.mpr hγβ)
  rcases Y.cont_t lim (Φ P) (Real.ofQ Q.half) hhalf_pos (Real.ofQ β - Real.ofQ γ) hgap with ⟨δ, hδpos, hδ⟩
  let d := Real.min (Real.half δ) (Real.half (Real.ofQ Q.half))
  have hd_pos : 0 < d := Real.lt_min (Real.half_pos hδpos) (Real.half_pos hhalf_pos)
  have hd_lt_δ : d < δ := Real.lt_of_le_of_lt (Real.min_le_left _ _) (Real.half_lt_self hδpos)
  have hd_lt_half : d < Real.ofQ Q.half := Real.lt_of_le_of_lt (Real.min_le_right _ _) (Real.half_lt_self hhalf_pos)
  let t' := Real.ofQ Q.half - d
  have ht'_pos : 0 < t' := Real.sub_pos.mpr hd_lt_half
  have ht'_lt : t' < Real.ofQ Q.half := by
    have := Real.sub_lt_sub_left (a := Real.ofQ Q.half) hd_pos; rwa [Real.sub_zero] at this
  have habs_t : Real.abs (Real.ofQ Q.half - t') < δ := by
    rw [Real.sub_sub_self_cancel]
    exact Real.abs_lt.mpr ⟨Real.lt_trans (by have := Real.neg_lt_neg hδpos; rwa [Real.neg_zero] at this) hd_pos, hd_lt_δ⟩
  have hnear := (Real.abs_lt.mp (hδ t' ht'_pos habs_t)).2
  have hdiff_ge : Real.ofQ β - Real.ofQ γ ≤ Y.M lim (Φ P) (Real.ofQ Q.half) hhalf_pos - Y.M lim (Φ P) t' ht'_pos :=
    Real.add_le_add hlim_ge_β (Real.neg_le_neg (hlim_le_γ t' ht'_pos ht'_lt))
  exact Real.not_le_of_lt hnear hdiff_ge

end CompletabilityDisproof

end FuzzyGH

/-! ## Section 7: Axiom Audit -/

#print axioms FuzzyGH.finite_fms_dense_in_CFM
#print axioms FuzzyGH.finite_fms_seq_dense_in_CFM
#print axioms FuzzyGH.CFM_not_completable
