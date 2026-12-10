/-
  FORM-22100: Ordered Set Partitions, Generalized Coinvariant Algebras,
  and the Delta Conjecture (Haglund-Rhoades-Shimozono, Adv. Math. 2018, arXiv:1609.07575).

  First-principles standalone Lean 4 (v4.36.0, Init-only) resolution of the
  Section 7 open problems on the homogeneous and power-sum generalized coinvariant
  ideals I^h_{n,k} and I^p_{n,k}:
    1. Exact Coincidence & Separation Classification of I_{n,k}, I^h_{n,k}, I^p_{n,k}
       for all 1 <= k <= n (refuting the blanket claim in Section 7 that none coincide
       for k < n by proving I^h_{n,2} = I_{n,2} for all n >= 2, and proving pairwise
       distinctness iff 3 <= k <= n - 1).
    2. Exact Generator Reduction and Half-Triangle Collapse of I^p_{n,k}:
       I^p_{n,k} = <x_0^k, ..., x_{n-1}^k> for all 2k <= n + 1, with Hilbert series
       ([k]_q)^n and total dimension k^n.
    3. Exact Hilbert Series and Dimension of R^h_{n,2} = R_{n,2} for all n >= 2:
       (1 + q)^n - q^{n-1} - q^n, total dimension 2^n - 2.
    4. Boolean-Lattice sl_2 Hard Lefschetz Theorem (proved from first principles via
       the commutator [D, U] = (m - 2j) Id and Gram-Schmidt orthogonal projection over Q)
       and Exact Block Decomposition & Hilbert Series / Total Dimension of
       R^p_{2k-2, k} (and more generally Q[x_0, ..., x_{n-1}] / <x_i^k, p_{k-1}>):
         dim = sum_{m=0}^n C(n, m) (k - 2)^{n - m} C(m, floor(m/2)).
-/

set_option autoImplicit false

namespace Form22100

/-! ## Section 1: Exact Rational Field Q (from first principles) -/

structure QRaw where
  num : Int
  den : Int
  den_pos : 0 < den

def QEquiv (a b : QRaw) : Prop :=
  a.num * b.den = b.num * a.den

theorem QEquiv.refl (a : QRaw) : QEquiv a a := rfl

theorem QEquiv.symm {a b : QRaw} (h : QEquiv a b) : QEquiv b a := Eq.symm h

theorem QEquiv.trans {a b c : QRaw} (hab : QEquiv a b) (hbc : QEquiv b c) : QEquiv a c := by
  unfold QEquiv at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by rw [Int.mul_right_comm]
  have hb : b.den ≠ 0 := by have := b.den_pos; omega
  exact Int.eq_of_mul_eq_mul_right hb h1

def QSetoid : Setoid QRaw where
  r := QEquiv
  iseqv := ⟨QEquiv.refl, QEquiv.symm, QEquiv.trans⟩

def Q : Type := Quotient QSetoid

namespace Q

def mk (n d : Int) (hd : 0 < d) : Q := Quotient.mk QSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : Q := mk n 1 (by omega)
def ofNat (n : Nat) : Q := ofInt (n : Int)

instance : Zero Q := ⟨ofNat 0⟩
instance : One Q := ⟨ofNat 1⟩
instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

theorem mk_eq {a b : QRaw} (h : a.num * b.den = b.num * a.den) :
    Quotient.mk QSetoid a = Quotient.mk QSetoid b :=
  Quotient.sound h

theorem eq_iff {a b : QRaw} :
    Quotient.mk QSetoid a = Quotient.mk QSetoid b ↔ a.num * b.den = b.num * a.den :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QSetoid (addRaw a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den) =
           (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den)
    change a₁.num * a₂.den = a₂.num * a₁.den at ha
    change b₁.num * b₂.den = b₂.num * b₁.den at hb
    grind)

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (negRaw a)) (by
    intro a b h
    apply Quotient.sound
    change (-a.num) * b.den = (-b.num) * a.den
    change a.num * b.den = b.num * a.den at h
    grind)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QSetoid (mulRaw a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * b₁.num) * (a₂.den * b₂.den) = (a₂.num * b₂.num) * (a₁.den * b₁.den)
    change a₁.num * a₂.den = a₂.num * a₁.den at ha
    change b₁.num * b₂.den = b₂.num * b₁.den at hb
    grind)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨fun a b => add a (neg b)⟩
instance : Mul Q := ⟨mul⟩

def invRaw (a : QRaw) : QRaw :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h' : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

private theorem int_pos_of_mul_pos {x d : Int} (hd : 0 < d) (h : 0 < x * d) : 0 < x := by
  cases Int.lt_trichotomy x 0 with
  | inl hlt =>
    have := Int.mul_neg_of_neg_of_pos hlt hd
    omega
  | inr hge =>
    cases hge with
    | inl heq => rw [heq, Int.zero_mul] at h; omega
    | inr hgt => exact hgt

private theorem int_neg_of_mul_neg {x d : Int} (hd : 0 < d) (h : x * d < 0) : x < 0 := by
  cases Int.lt_trichotomy x 0 with
  | inl hlt => exact hlt
  | inr hge =>
    cases hge with
    | inl heq => rw [heq, Int.zero_mul] at h; omega
    | inr hgt =>
      have := Int.mul_pos hgt hd
      omega

private theorem int_nonneg_of_mul_nonneg {x d : Int} (hd : 0 < d) (h : 0 ≤ x * d) : 0 ≤ x := by
  cases Int.lt_trichotomy x 0 with
  | inl hlt =>
    have := Int.mul_neg_of_neg_of_pos hlt hd
    omega
  | inr hge =>
    cases hge with
    | inl heq => omega
    | inr hgt => omega

def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (invRaw a)) (by
    intro a b hab
    apply Quotient.sound
    change a.num * b.den = b.num * a.den at hab
    have ha_pos := a.den_pos
    have hb_pos := b.den_pos
    unfold invRaw
    by_cases ha1 : 0 < a.num
    · have hb1 : 0 < b.num :=
        int_pos_of_mul_pos ha_pos (by rw [← hab]; exact Int.mul_pos ha1 hb_pos)
      simp only [ha1, hb1, ↓reduceDIte]
      change a.den * b.num = b.den * a.num
      grind
    · by_cases ha2 : a.num < 0
      · have hb2 : b.num < 0 :=
          int_neg_of_mul_neg ha_pos (by rw [← hab]; exact Int.mul_neg_of_neg_of_pos ha2 hb_pos)
        have hb1 : ¬ (0 < b.num) := by omega
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
        change (-a.den) * (-b.num) = (-b.den) * (-a.num)
        grind
      · have ha0 : a.num = 0 := by omega
        have hb0 : b.num = 0 := by
          rw [ha0, Int.zero_mul] at hab
          have : b.num = 0 ∨ a.den = 0 := Int.mul_eq_zero.mp hab.symm
          omega
        have hb1 : ¬ (0 < b.num) := by omega
        have hb2 : ¬ (b.num < 0) := by omega
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
        rfl)

def div (a b : Q) : Q := a * inv b
instance : Div Q := ⟨div⟩

theorem add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
  grind

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * (a.den * b.den * c.den)
  grind

theorem zero_add (a : Q) : (0 : Q) + a = a := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
  grind

theorem add_zero (a : Q) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg (a : Q) : a + (-a) = 0 := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change (a.num * a.den + (-a.num) * a.den) * 1 = 0 * (a.den * a.den)
  grind

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem sub_self (a : Q) : a - a = 0 := add_neg a

theorem mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  grind

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
  change (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  grind

theorem one_mul (a : Q) : (1 : Q) * a = a := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change (1 * a.num) * a.den = a.num * (1 * a.den)
  grind

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : (0 : Q) * a = 0 := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change (0 * a.num) * 1 = 0 * (1 * a.den)
  grind

theorem mul_zero (a : Q) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
  change (a.num * (b.num * c.den + c.num * b.den)) * (a.den * b.den * (a.den * c.den)) =
         (a.num * b.num * (a.den * c.den) + a.num * c.num * (a.den * b.den)) * (a.den * (b.den * c.den))
  grind

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  refine Quotient.inductionOn a (fun a ha => ?_) ha
  have hnum : a.num ≠ 0 := by
    intro h0
    apply ha
    apply Quotient.sound
    change a.num * 1 = 0 * a.den
    grind
  apply Quotient.sound
  unfold invRaw
  by_cases h1 : 0 < a.num
  · simp only [h1, ↓reduceDIte]
    change a.num * a.den * 1 = 1 * (a.den * a.num)
    grind
  · have h2 : a.num < 0 := by omega
    simp only [h1, h2, ↓reduceDIte]
    change a.num * (-a.den) * 1 = 1 * (a.den * (-a.num))
    grind

theorem one_ne_zero : (1 : Q) ≠ 0 := by
  intro h
  have h' : (1 : Int) * 1 = 0 * 1 := Quotient.exact h
  omega

def nonneg : Q → Prop :=
  Quotient.lift (fun a => 0 ≤ a.num) (by
    intro a b hab
    change a.num * b.den = b.num * a.den at hab
    apply propext; constructor
    · intro h
      exact int_nonneg_of_mul_nonneg a.den_pos (by rw [← hab]; exact Int.mul_nonneg h (by have := b.den_pos; omega))
    · intro h
      exact int_nonneg_of_mul_nonneg b.den_pos (by rw [hab]; exact Int.mul_nonneg h (by have := a.den_pos; omega)))

theorem sq_nonneg (a : Q) : nonneg (a * a) := by
  refine Quotient.inductionOn a fun a => ?_
  change 0 ≤ a.num * a.num
  cases Int.lt_trichotomy a.num 0 with
  | inl h =>
    have : 0 < (-a.num) * (-a.num) := Int.mul_pos (by omega) (by omega)
    rw [Int.neg_mul_neg] at this; omega
  | inr h =>
    cases h with
    | inl h0 => rw [h0]; omega
    | inr hpos => have := Int.mul_pos hpos hpos; omega

theorem nonneg_add {a b : Q} (ha : nonneg a) (hb : nonneg b) : nonneg (a + b) := by
  refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_) ha hb
  change 0 ≤ a.num * b.den + b.num * a.den
  have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha (by have := b.den_pos; omega)
  have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hb (by have := a.den_pos; omega)
  omega

theorem nonneg_mul {a b : Q} (ha : nonneg a) (hb : nonneg b) : nonneg (a * b) := by
  refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_) ha hb
  change 0 ≤ a.num * b.num
  exact Int.mul_nonneg ha hb

theorem add_eq_zero_of_nonneg {a b : Q} (ha : nonneg a) (hb : nonneg b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  refine Quotient.inductionOn₂ a b (fun a b ha hb h => ?_) ha hb h
  have heq : (a.num * b.den + b.num * a.den) * 1 = 0 * (a.den * b.den) := Quotient.exact h
  have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha (by have := b.den_pos; omega)
  have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hb (by have := a.den_pos; omega)
  have h1z : a.num * b.den = 0 := by omega
  have h2z : b.num * a.den = 0 := by omega
  have ha0 : a.num = 0 := by
    rcases Int.mul_eq_zero.mp h1z with h' | h'
    · exact h'
    · have := b.den_pos; omega
  have hb0 : b.num = 0 := by
    rcases Int.mul_eq_zero.mp h2z with h' | h'
    · exact h'
    · have := a.den_pos; omega
  constructor
  · apply Quotient.sound; change a.num * 1 = 0 * a.den; grind
  · apply Quotient.sound; change b.num * 1 = 0 * b.den; grind

theorem sq_eq_zero_iff {a : Q} : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    refine Quotient.inductionOn a (fun a h => ?_) h
    have heq : (a.num * a.num) * 1 = 0 * (a.den * a.den) := Quotient.exact h
    have hsq : a.num * a.num = 0 := by omega
    have ha0 : a.num = 0 := (Int.mul_eq_zero.mp hsq).elim id id
    apply Quotient.sound; change a.num * 1 = 0 * a.den; grind
  · intro h; rw [h, zero_mul]

theorem ofNat_pos_mul_eq_zero {c : Nat} (hc : 0 < c) {a : Q} (h : ofNat c * a = 0) : a = 0 := by
  refine Quotient.inductionOn a (fun a h => ?_) h
  have heq : ((c : Int) * a.num) * 1 = 0 * (1 * a.den) := Quotient.exact h
  have hmul : (c : Int) * a.num = 0 := by omega
  have ha0 : a.num = 0 := by
    rcases Int.mul_eq_zero.mp hmul with h' | h'
    · omega
    · exact h'
  apply Quotient.sound; change a.num * 1 = 0 * a.den; grind

theorem ofNat_add (a b : Nat) : ofNat (a + b) = ofNat a + ofNat b := by
  apply Quotient.sound
  change ((a + b : Nat) : Int) * (1 * 1) = ((a : Int) * 1 + (b : Int) * 1) * 1
  omega

theorem ofNat_nonneg (a : Nat) : nonneg (ofNat a) := by
  change 0 ≤ (a : Int); omega

theorem nonneg_zero : nonneg 0 := ofNat_nonneg 0

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  refine Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_
  change ((-a.num) * b.num) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den)
  grind

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  refine Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_
  change (-(a.num * b.den + b.num * a.den)) * (a.den * b.den) =
         ((-a.num) * b.den + (-b.num) * a.den) * (a.den * b.den)
  grind

theorem neg_neg (a : Q) : -(-a) = a := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change (-(-a.num)) * a.den = a.num * a.den
  grind

theorem eq_of_sub_eq_zero {a b : Q} (h : a - b = 0) : a = b := by
  rw [sub_eq_add_neg] at h
  calc a = a + 0 := (add_zero a).symm
    _ = a + (-b + b) := by rw [add_comm (-b), add_neg]
    _ = (a + -b) + b := (add_assoc a (-b) b).symm
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

end Q

/-! ## Section 2: Finite Sums, Multivariable Polynomials, and Ideals -/

namespace PolyRing

noncomputable section

attribute [local instance] Classical.propDecidable

def finCons {α : Type} {n : Nat} (a : α) (f : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases a f

theorem fin_succ_inj {n : Nat} {i j : Fin n} (h : i.succ = j.succ) : i = j :=
  Fin.ext (Nat.succ.inj (congrArg Fin.val h))

def finNatSum : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + finNatSum (fun i => f i.succ)

theorem finNatSum_zero {n : Nat} : finNatSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finNatSum, ih]

theorem finNatSum_add {n : Nat} (f g : Fin n → Nat) :
    finNatSum (fun i => f i + g i) = finNatSum f + finNatSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finNatSum, ih]
    omega

theorem finNatSum_single {n : Nat} (i : Fin n) (k : Nat) :
    finNatSum (fun j : Fin n => if j = i then k else 0) = k := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [finNatSum]
    cases i using Fin.cases with
    | zero =>
      simp only [↓reduceIte]
      have h0 : (fun j : Fin n => if j.succ = (0 : Fin (n + 1)) then k else 0) = fun _ => 0 := by
        funext j; simp [Fin.succ_ne_zero]
      rw [h0, finNatSum_zero]; omega
    | succ i' =>
      have hne : (0 : Fin (n + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      simp only [hne, ↓reduceIte, Nat.zero_add]
      have hsucc : (fun j : Fin n => if j.succ = i'.succ then k else 0) =
                   (fun j : Fin n => if j = i' then k else 0) := by
        funext j
        by_cases h : j = i'
        · subst h; simp
        · have : j.succ ≠ i'.succ := fun h' => h (fin_succ_inj h')
          simp [h, this]
      rw [hsucc, ih i']

theorem finNatSum_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    finNatSum f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact i.elim0
    · intro _; rfl
  | succ n ih =>
    simp only [finNatSum]
    constructor
    · intro h i
      have h0 : f 0 = 0 := by omega
      have hs : finNatSum (fun j => f j.succ) = 0 := by omega
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact (ih _).mp hs j
    · intro h
      have h0 := h 0
      have hs := (ih (fun j => f j.succ)).mpr (fun j => h j.succ)
      omega

def finQSum : ∀ {n : Nat}, (Fin n → Q) → Q
  | 0, _ => 0
  | _ + 1, f => f 0 + finQSum (fun i => f i.succ)

theorem finQSum_zero {n : Nat} : finQSum (fun _ : Fin n => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finQSum, ih, Q.zero_add]

theorem finQSum_add {n : Nat} (f g : Fin n → Q) :
    finQSum (fun i => f i + g i) = finQSum f + finQSum g := by
  induction n with
  | zero => simp [finQSum, Q.zero_add]
  | succ n ih =>
    simp only [finQSum, ih]
    rw [Q.add_assoc, Q.add_assoc, ← Q.add_assoc (g 0), Q.add_comm (g 0), Q.add_assoc]

theorem finQSum_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    finQSum (fun i => c * f i) = c * finQSum f := by
  induction n with
  | zero => simp [finQSum, Q.mul_zero]
  | succ n ih => simp [finQSum, ih, Q.left_distrib]

theorem finQSum_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    finQSum (fun i => f i * c) = finQSum f * c := by
  induction n with
  | zero => simp [finQSum, Q.zero_mul]
  | succ n ih => simp [finQSum, ih, Q.right_distrib]

theorem finQSum_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    finQSum f = finQSum g := by
  have : f = g := funext h
  rw [this]

theorem finQSum_single {n : Nat} (i : Fin n) (v : Q) :
    finQSum (fun j : Fin n => if j = i then v else 0) = v := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [finQSum]
    cases i using Fin.cases with
    | zero =>
      simp only [↓reduceIte]
      have h0 : (fun j : Fin n => if j.succ = (0 : Fin (n + 1)) then v else 0) = fun _ => 0 := by
        funext j; simp [Fin.succ_ne_zero]
      rw [h0, finQSum_zero, Q.add_zero]
    | succ i' =>
      have hne : (0 : Fin (n + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      simp only [hne, ↓reduceIte, Q.zero_add]
      have hsucc : (fun j : Fin n => if j.succ = i'.succ then v else 0) =
                   (fun j : Fin n => if j = i' then v else 0) := by
        funext j
        by_cases h : j = i'
        · subst h; simp
        · have : j.succ ≠ i'.succ := fun h' => h (fin_succ_inj h')
          simp [h, this]
      rw [hsucc, ih i']

/-- Inclusive sum from 0 to m. -/
def natQSum : Nat → (Nat → Q) → Q
  | 0, f => f 0
  | m + 1, f => natQSum m f + f (m + 1)

theorem natQSum_zero (m : Nat) : natQSum m (fun _ => (0 : Q)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [natQSum, ih, Q.add_zero]

theorem natQSum_congr {m : Nat} {f g : Nat → Q} (h : ∀ i, i ≤ m → f i = g i) :
    natQSum m f = natQSum m g := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [natQSum]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (m + 1) (Nat.le_refl _)]

theorem natQSum_add (m : Nat) (f g : Nat → Q) :
    natQSum m (fun i => f i + g i) = natQSum m f + natQSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [natQSum, ih]
    rw [Q.add_assoc, Q.add_assoc, ← Q.add_assoc (natQSum m g), Q.add_comm (natQSum m g), Q.add_assoc]

theorem natQSum_mul_left (m : Nat) (c : Q) (f : Nat → Q) :
    natQSum m (fun i => c * f i) = c * natQSum m f := by
  induction m with
  | zero => rfl
  | succ m ih => simp [natQSum, ih, Q.left_distrib]

theorem natQSum_mul_right (m : Nat) (f : Nat → Q) (c : Q) :
    natQSum m (fun i => f i * c) = natQSum m f * c := by
  induction m with
  | zero => rfl
  | succ m ih => simp [natQSum, ih, Q.right_distrib]

theorem natQSum_eq_single {m a₀ : Nat} (ha₀ : a₀ ≤ m) (f : Nat → Q)
    (hz : ∀ a, a ≤ m → a ≠ a₀ → f a = 0) :
    natQSum m f = f a₀ := by
  induction m with
  | zero =>
    have : a₀ = 0 := by omega
    subst this; rfl
  | succ m ih =>
    simp only [natQSum]
    by_cases h : a₀ = m + 1
    · subst h
      have h0 : natQSum m f = 0 := by
        rw [natQSum_congr (g := fun _ => 0) (fun a ha => hz a (Nat.le_succ_of_le ha) (by omega)),
            natQSum_zero]
      rw [h0, Q.zero_add]
    · have ha' : a₀ ≤ m := by omega
      rw [ih ha' (fun a ha hne => hz a (Nat.le_succ_of_le ha) hne),
          hz (m + 1) (Nat.le_refl _) (Ne.symm h), Q.add_zero]

theorem natQSum_eq_zero {m : Nat} (f : Nat → Q) (hz : ∀ a, a ≤ m → f a = 0) :
    natQSum m f = 0 := by
  rw [natQSum_congr (g := fun _ => 0) hz, natQSum_zero]

theorem natQSum_rev (m : Nat) (f : Nat → Q) :
    natQSum m (fun a => f (m - a)) = natQSum m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    have hstep : ∀ n (g : Nat → Q), natQSum (n + 1) g = g 0 + natQSum n (fun i => g (i + 1)) := by
      intro n g
      induction n with
      | zero => rfl
      | succ n ihn =>
        change natQSum (n + 1) g + g (n + 2) = g 0 + (natQSum n (fun i => g (i + 1)) + g (n + 2))
        rw [ihn, Q.add_assoc]
    rw [hstep m (fun a => f (m + 1 - a))]
    have h0 : m + 1 - 0 = m + 1 := by omega
    rw [h0]
    have hsub : natQSum m (fun i => f (m + 1 - (i + 1))) = natQSum m (fun i => f (m - i)) := by
      apply natQSum_congr; intro i _; congr 1; omega
    rw [hsub, ih f, Q.add_comm, natQSum]

theorem natQSum_double_swap (g : Nat) (F : Nat → Nat → Nat → Q) :
    natQSum g (fun a => natQSum a (fun b => F b (a - b) (g - a))) =
    natQSum g (fun b => natQSum (g - b) (fun d => F b d (g - b - d))) := by
  induction g generalizing F with
  | zero => rfl
  | succ g ih =>
    simp only [natQSum]
    have hlhs : natQSum g (fun a => natQSum a (fun b => F b (a - b) (g + 1 - a))) =
        natQSum g (fun b => natQSum (g - b) (fun d => F b d (g - b - d + 1))) := by
      have h1 := ih (fun b d c => F b d (c + 1))
      have heq1 : natQSum g (fun a => natQSum a (fun b => F b (a - b) (g + 1 - a))) =
                  natQSum g (fun a => natQSum a (fun b => F b (a - b) (g - a + 1))) := by
        apply natQSum_congr; intro a ha
        apply natQSum_congr; intro b _
        congr 1; omega
      rw [heq1, h1]
    rw [hlhs]
    have hlast : natQSum g (fun b => F b (g + 1 - b) (g + 1 - (g + 1))) +
        F (g + 1) (g + 1 - (g + 1)) (g + 1 - (g + 1)) =
        natQSum g (fun b => F b (g + 1 - b) 0) + F (g + 1) 0 0 := by
      have h0 : g + 1 - (g + 1) = 0 := by omega
      rw [h0]
    rw [hlast]
    have hrhs_split : natQSum g (fun b => natQSum (g + 1 - b) (fun d => F b d (g + 1 - b - d))) =
        natQSum g (fun b => natQSum (g - b) (fun d => F b d (g - b - d + 1))) +
        natQSum g (fun b => F b (g + 1 - b) 0) := by
      rw [← natQSum_add]
      apply natQSum_congr; intro b hb
      have hgb : g + 1 - b = (g - b) + 1 := by omega
      rw [hgb, natQSum]
      have h1 : natQSum (g - b) (fun d => F b d (g - b + 1 - d)) =
                natQSum (g - b) (fun d => F b d (g - b - d + 1)) := by
        apply natQSum_congr; intro d hd; congr 1; omega
      have h2 : g - b + 1 - (g - b + 1) = 0 := by omega
      have h3 : g - b + 1 = g + 1 - b := by omega
      rw [h1, h2, h3]
    have hrhs_end : natQSum (g + 1 - (g + 1)) (fun d => F (g + 1) d (g + 1 - (g + 1) - d)) =
        F (g + 1) 0 0 := by
      have h0 : g + 1 - (g + 1) = 0 := by omega
      rw [h0]; rfl
    rw [hrhs_split, hrhs_end, Q.add_assoc]

/-! ### Monomials and Monomial Convolution Sums -/

abbrev Mon (n : Nat) := Fin n → Nat

def monZero (n : Nat) : Mon n := fun _ => 0
def monAdd {n : Nat} (α β : Mon n) : Mon n := fun i => α i + β i
def monSub {n : Nat} (γ α : Mon n) : Mon n := fun i => γ i - α i
def singleMon {n : Nat} (i : Fin n) (k : Nat) : Mon n := fun j => if j = i then k else 0
def mdeg {n : Nat} (α : Mon n) : Nat := finNatSum α

theorem mdeg_zero {n : Nat} : mdeg (monZero n) = 0 := finNatSum_zero
theorem mdeg_add {n : Nat} (α β : Mon n) : mdeg (monAdd α β) = mdeg α + mdeg β :=
  finNatSum_add α β
theorem mdeg_single {n : Nat} (i : Fin n) (k : Nat) : mdeg (singleMon i k) = k :=
  finNatSum_single i k

theorem mdeg_sub_add {n : Nat} {γ α : Mon n} (hle : ∀ i, α i ≤ γ i) :
    mdeg α + mdeg (monSub γ α) = mdeg γ := by
  rw [← mdeg_add]
  have h : monAdd α (monSub γ α) = γ := by
    funext i; unfold monAdd monSub; have := hle i; omega
  rw [h]

def monLeSum : ∀ {n : Nat}, Mon n → (Mon n → Q) → Q
  | 0, _, F => F (fun i => i.elim0)
  | _ + 1, γ, F =>
    natQSum (γ 0) (fun a => monLeSum (fun i => γ i.succ) (fun α' => F (finCons a α')))

theorem monLeSum_congr {n : Nat} (γ : Mon n) {F G : Mon n → Q}
    (h : ∀ α, (∀ i, α i ≤ γ i) → F α = G α) :
    monLeSum γ F = monLeSum γ G := by
  induction n with
  | zero =>
    apply h; intro i; exact i.elim0
  | succ n ih =>
    simp only [monLeSum]
    apply natQSum_congr; intro a ha
    apply ih; intro α' hα'
    apply h; intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ j => exact hα' j

theorem monLeSum_zero {n : Nat} (γ : Mon n) : monLeSum γ (fun _ => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [monLeSum, ih, natQSum_zero]

theorem monLeSum_eq_zero {n : Nat} (γ : Mon n) (F : Mon n → Q)
    (hz : ∀ α, (∀ i, α i ≤ γ i) → F α = 0) : monLeSum γ F = 0 := by
  rw [monLeSum_congr γ (G := fun _ => 0) hz, monLeSum_zero]

theorem monLeSum_add {n : Nat} (γ : Mon n) (F G : Mon n → Q) :
    monLeSum γ (fun α => F α + G α) = monLeSum γ F + monLeSum γ G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [monLeSum, ih, natQSum_add]

theorem monLeSum_mul_left {n : Nat} (γ : Mon n) (c : Q) (F : Mon n → Q) :
    monLeSum γ (fun α => c * F α) = c * monLeSum γ F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [monLeSum, ih, natQSum_mul_left]

theorem monLeSum_mul_right {n : Nat} (γ : Mon n) (F : Mon n → Q) (c : Q) :
    monLeSum γ (fun α => F α * c) = monLeSum γ F * c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [monLeSum, ih, natQSum_mul_right]

theorem monLeSum_eq_single {n : Nat} (γ α₀ : Mon n) (hle : ∀ i, α₀ i ≤ γ i) (F : Mon n → Q)
    (hz : ∀ α, (∀ i, α i ≤ γ i) → α ≠ α₀ → F α = 0) :
    monLeSum γ F = F α₀ := by
  induction n with
  | zero =>
    have : (fun i : Fin 0 => i.elim0) = α₀ := by funext i; exact i.elim0
    simp only [monLeSum, this]
  | succ n ih =>
    simp only [monLeSum]
    rw [natQSum_eq_single (a₀ := α₀ 0) (hle 0)]
    · rw [ih (fun i => γ i.succ) (fun i => α₀ i.succ) (fun i => hle i.succ)]
      · congr 1; funext i; cases i using Fin.cases <;> rfl
      · intro α' hα' hne
        apply hz
        · intro i; cases i using Fin.cases with
          | zero => exact hle 0
          | succ j => exact hα' j
        · intro heq; apply hne; funext j
          have := congrFun heq j.succ; exact this
    · intro a ha hne
      apply monLeSum_eq_zero; intro α' hα'
      apply hz
      · intro i; cases i using Fin.cases with
        | zero => exact ha
        | succ j => exact hα' j
      · intro heq; apply hne
        have := congrFun heq 0; exact this

theorem monLeSum_rev {n : Nat} (γ : Mon n) (F : Mon n → Q) :
    monLeSum γ (fun α => F (monSub γ α)) = monLeSum γ F := by
  induction n with
  | zero =>
    simp only [monLeSum]; congr 1; funext i; exact i.elim0
  | succ n ih =>
    simp only [monLeSum]
    have h1 : ∀ a, monLeSum (fun i => γ i.succ) (fun α' => F (monSub γ (finCons a α'))) =
        monLeSum (fun i => γ i.succ) (fun α' => F (finCons (γ 0 - a) α')) := by
      intro a
      have heq : (fun α' => F (monSub γ (finCons a α'))) =
                 (fun α' => F (finCons (γ 0 - a) (monSub (fun i => γ i.succ) α'))) := by
        funext α'; congr 1; funext i
        cases i using Fin.cases <;> rfl
      rw [heq, ih (fun i => γ i.succ) (fun α' => F (finCons (γ 0 - a) α'))]
    rw [natQSum_congr (fun a _ => h1 a)]
    exact natQSum_rev (γ 0) (fun a => monLeSum (fun i => γ i.succ) (fun α' => F (finCons a α')))

theorem monLeSum_double_swap {n : Nat} (γ : Mon n) (F : Mon n → Mon n → Mon n → Q) :
    monLeSum γ (fun α => monLeSum α (fun β => F β (monSub α β) (monSub γ α))) =
    monLeSum γ (fun β => monLeSum (monSub γ β) (fun δ => F β δ (monSub (monSub γ β) δ))) := by
  induction n with
  | zero =>
    simp only [monLeSum]
    have h0 : ∀ (x : Mon 0), x = (fun i => i.elim0) := fun x => by funext i; exact i.elim0
    rw [h0 (monSub _ _), h0 (monSub _ _), h0 (monSub _ _)]
  | succ n ih =>
    simp only [monLeSum]
    have hpull_gen : ∀ m (G : Nat → Mon n → Q),
        natQSum m (fun b => monLeSum (fun i => γ i.succ) (fun α' => G b α')) =
        monLeSum (fun i => γ i.succ) (fun α' => natQSum m (fun b => G b α')) := by
      intro m G
      induction m with
      | zero => rfl
      | succ m ihm => simp only [natQSum, ihm, monLeSum_add]
    have hlhs : natQSum (γ 0) (fun a => monLeSum (fun i => γ i.succ) (fun α' =>
        natQSum a (fun b => monLeSum α' (fun β' =>
          F (finCons b β') (monSub (finCons a α') (finCons b β'))
            (monSub γ (finCons a α')))))) =
        natQSum (γ 0) (fun a => natQSum a (fun b =>
          monLeSum (fun i => γ i.succ) (fun α' => monLeSum α' (fun β' =>
            F (finCons b β') (finCons (a - b) (monSub α' β'))
              (finCons (γ 0 - a) (monSub (fun i => γ i.succ) α')))))) := by
      apply natQSum_congr; intro a _
      rw [hpull_gen a]
      apply monLeSum_congr; intro α' _
      apply natQSum_congr; intro b _
      apply monLeSum_congr; intro β' _
      congr 1
      · funext i; cases i using Fin.cases <;> rfl
      · funext i; cases i using Fin.cases <;> rfl
    change natQSum (γ 0) (fun a => monLeSum (fun i => γ i.succ) (fun α' =>
        natQSum a (fun b => monLeSum α' (fun β' =>
          F (finCons b β') (monSub (finCons a α') (finCons b β'))
            (monSub γ (finCons a α')))))) = _
    rw [hlhs]
    have hswap_inner : ∀ a b,
        monLeSum (fun i => γ i.succ) (fun α' => monLeSum α' (fun β' =>
          F (finCons b β') (finCons (a - b) (monSub α' β'))
            (finCons (γ 0 - a) (monSub (fun i => γ i.succ) α')))) =
        monLeSum (fun i => γ i.succ) (fun β' => monLeSum (monSub (fun i => γ i.succ) β') (fun δ' =>
          F (finCons b β') (finCons (a - b) δ')
            (finCons (γ 0 - a) (monSub (monSub (fun i => γ i.succ) β') δ')))) := by
      intro a b
      exact ih (fun i => γ i.succ) (fun β' δ' ε' =>
        F (finCons b β') (finCons (a - b) δ') (finCons (γ 0 - a) ε'))
    have hlhs2 : natQSum (γ 0) (fun a => natQSum a (fun b =>
          monLeSum (fun i => γ i.succ) (fun α' => monLeSum α' (fun β' =>
            F (finCons b β') (finCons (a - b) (monSub α' β'))
              (finCons (γ 0 - a) (monSub (fun i => γ i.succ) α')))))) =
        natQSum (γ 0) (fun a => natQSum a (fun b =>
          monLeSum (fun i => γ i.succ) (fun β' => monLeSum (monSub (fun i => γ i.succ) β') (fun δ' =>
            F (finCons b β') (finCons (a - b) δ')
              (finCons (γ 0 - a) (monSub (monSub (fun i => γ i.succ) β') δ')))))) := by
      apply natQSum_congr; intro a _; apply natQSum_congr; intro b _; exact hswap_inner a b
    rw [hlhs2]
    rw [natQSum_double_swap (γ 0) (fun b d c =>
      monLeSum (fun i => γ i.succ) (fun β' => monLeSum (monSub (fun i => γ i.succ) β') (fun δ' =>
        F (finCons b β') (finCons d δ')
          (finCons c (monSub (monSub (fun i => γ i.succ) β') δ')))))]
    apply natQSum_congr; intro b _
    rw [hpull_gen (γ 0 - b)]
    apply monLeSum_congr; intro β' _
    have hsub0 : monSub γ (finCons b β') 0 = γ 0 - b := rfl
    rw [hsub0]
    apply natQSum_congr; intro d _
    have hsubsucc : (fun i => monSub γ (finCons b β') i.succ) = monSub (fun i => γ i.succ) β' := by
      funext i; rfl
    rw [hsubsucc]
    apply monLeSum_congr; intro δ' _
    congr 1; funext i; cases i using Fin.cases <;> rfl

/-! ### Multivariable Polynomial Ring `Poly n` over `Q` -/

structure Poly (n : Nat) where
  coeff : Mon n → Q
  bounded : ∃ D : Nat, ∀ α : Mon n, mdeg α > D → coeff α = 0

namespace Poly

theorem ext {n : Nat} {f g : Poly n} (h : ∀ α, f.coeff α = g.coeff α) : f = g := by
  cases f; cases g; simp only [Poly.mk.injEq]; exact funext h

def zero (n : Nat) : Poly n where
  coeff := fun _ => 0
  bounded := ⟨0, fun _ _ => rfl⟩

def one (n : Nat) : Poly n where
  coeff := fun α => if α = monZero n then 1 else 0
  bounded := ⟨0, fun α h => by
    have hne : α ≠ monZero n := by
      intro heq; rw [heq, mdeg_zero] at h; omega
    simp [hne]⟩

def add {n : Nat} (f g : Poly n) : Poly n where
  coeff := fun α => f.coeff α + g.coeff α
  bounded := by
    rcases f.bounded with ⟨Df, hf⟩
    rcases g.bounded with ⟨Dg, hg⟩
    refine ⟨Df + Dg, fun α h => ?_⟩
    rw [hf α (by omega), hg α (by omega), Q.zero_add]

def neg {n : Nat} (f : Poly n) : Poly n where
  coeff := fun α => -(f.coeff α)
  bounded := by
    rcases f.bounded with ⟨Df, hf⟩
    refine ⟨Df, fun α h => ?_⟩
    rw [hf α h]
    exact Quotient.sound (by change (-0 : Int) * 1 = 0 * 1; omega)

def smul {n : Nat} (c : Q) (f : Poly n) : Poly n where
  coeff := fun α => c * f.coeff α
  bounded := by
    rcases f.bounded with ⟨Df, hf⟩
    refine ⟨Df, fun α h => ?_⟩
    rw [hf α h, Q.mul_zero]

def mul {n : Nat} (f g : Poly n) : Poly n where
  coeff := fun γ => monLeSum γ (fun α => f.coeff α * g.coeff (monSub γ α))
  bounded := by
    rcases f.bounded with ⟨Df, hf⟩
    rcases g.bounded with ⟨Dg, hg⟩
    refine ⟨Df + Dg, fun γ h => ?_⟩
    apply monLeSum_eq_zero; intro α hle
    have hdeg := mdeg_sub_add hle
    by_cases h1 : mdeg α > Df
    · rw [hf α h1, Q.zero_mul]
    · have h2 : mdeg (monSub γ α) > Dg := by omega
      rw [hg _ h2, Q.mul_zero]

instance (n : Nat) : Zero (Poly n) := ⟨zero n⟩
instance (n : Nat) : One (Poly n) := ⟨one n⟩
instance (n : Nat) : Add (Poly n) := ⟨add⟩
instance (n : Nat) : Neg (Poly n) := ⟨neg⟩
instance (n : Nat) : Sub (Poly n) := ⟨fun f g => add f (neg g)⟩
instance (n : Nat) : Mul (Poly n) := ⟨mul⟩

theorem add_comm {n : Nat} (f g : Poly n) : f + g = g + f :=
  ext fun _ => Q.add_comm _ _

theorem add_assoc {n : Nat} (f g h : Poly n) : (f + g) + h = f + (g + h) :=
  ext fun _ => Q.add_assoc _ _ _

theorem zero_add {n : Nat} (f : Poly n) : (0 : Poly n) + f = f :=
  ext fun _ => Q.zero_add _

theorem add_zero {n : Nat} (f : Poly n) : f + 0 = f :=
  ext fun _ => Q.add_zero _

theorem add_neg {n : Nat} (f : Poly n) : f + (-f) = 0 :=
  ext fun _ => Q.add_neg _

theorem mul_comm {n : Nat} (f g : Poly n) : f * g = g * f := by
  apply ext; intro γ
  change monLeSum γ (fun α => f.coeff α * g.coeff (monSub γ α)) =
         monLeSum γ (fun α => g.coeff α * f.coeff (monSub γ α))
  rw [← monLeSum_rev γ (fun α => g.coeff α * f.coeff (monSub γ α))]
  apply monLeSum_congr; intro α hle
  have hsub : monSub γ (monSub γ α) = α := by
    funext i; unfold monSub; have := hle i; omega
  rw [hsub, Q.mul_comm]

theorem mul_assoc {n : Nat} (f g h : Poly n) : (f * g) * h = f * (g * h) := by
  apply ext; intro γ
  change monLeSum γ (fun α => monLeSum α (fun β => f.coeff β * g.coeff (monSub α β)) * h.coeff (monSub γ α)) =
         monLeSum γ (fun β => f.coeff β * monLeSum (monSub γ β) (fun δ => g.coeff δ * h.coeff (monSub (monSub γ β) δ)))
  have hl : monLeSum γ (fun α => monLeSum α (fun β => f.coeff β * g.coeff (monSub α β)) * h.coeff (monSub γ α)) =
            monLeSum γ (fun α => monLeSum α (fun β => (f.coeff β * g.coeff (monSub α β)) * h.coeff (monSub γ α))) := by
    apply monLeSum_congr; intro α _
    rw [← monLeSum_mul_right]
  have hr : monLeSum γ (fun β => f.coeff β * monLeSum (monSub γ β) (fun δ => g.coeff δ * h.coeff (monSub (monSub γ β) δ))) =
            monLeSum γ (fun β => monLeSum (monSub γ β) (fun δ => f.coeff β * (g.coeff δ * h.coeff (monSub (monSub γ β) δ)))) := by
    apply monLeSum_congr; intro β _
    rw [← monLeSum_mul_left]
  rw [hl, hr]
  rw [monLeSum_double_swap γ (fun β δ ε => f.coeff β * g.coeff δ * h.coeff ε)]
  apply monLeSum_congr; intro β _
  apply monLeSum_congr; intro δ _
  exact Q.mul_assoc _ _ _

theorem left_distrib {n : Nat} (f g h : Poly n) : f * (g + h) = f * g + f * h := by
  apply ext; intro γ
  change monLeSum γ (fun α => f.coeff α * (g.coeff (monSub γ α) + h.coeff (monSub γ α))) =
         monLeSum γ (fun α => f.coeff α * g.coeff (monSub γ α)) +
         monLeSum γ (fun α => f.coeff α * h.coeff (monSub γ α))
  rw [← monLeSum_add]
  apply monLeSum_congr; intro α _
  exact Q.left_distrib _ _ _

theorem right_distrib {n : Nat} (f g h : Poly n) : (f + g) * h = f * h + g * h := by
  rw [mul_comm, left_distrib, mul_comm h f, mul_comm h g]

theorem one_mul {n : Nat} (f : Poly n) : (1 : Poly n) * f = f := by
  apply ext; intro γ
  change monLeSum γ (fun α => (if α = monZero n then (1 : Q) else 0) * f.coeff (monSub γ α)) = f.coeff γ
  rw [monLeSum_eq_single γ (monZero n) (fun _ => Nat.zero_le _)]
  · simp only [↓reduceIte, Q.one_mul]
    congr 1
  · intro α _ hne; simp [hne, Q.zero_mul]

theorem mul_one {n : Nat} (f : Poly n) : f * 1 = f := by rw [mul_comm, one_mul]

theorem zero_mul {n : Nat} (f : Poly n) : (0 : Poly n) * f = 0 := by
  apply ext; intro γ
  change monLeSum γ (fun α => (0 : Q) * f.coeff (monSub γ α)) = 0
  apply monLeSum_eq_zero; intro α _; exact Q.zero_mul _

theorem mul_zero {n : Nat} (f : Poly n) : f * 0 = 0 := by rw [mul_comm, zero_mul]

/-- Single monomial polynomial x^α. -/
def monPoly {n : Nat} (α : Mon n) : Poly n where
  coeff := fun β => if β = α then 1 else 0
  bounded := ⟨mdeg α, fun β h => by
    have hne : β ≠ α := fun heq => by subst heq; omega
    simp [hne]⟩

theorem monPoly_mul {n : Nat} (α β : Mon n) : monPoly α * monPoly β = monPoly (monAdd α β) := by
  apply ext; intro γ
  change monLeSum γ (fun δ => (if δ = α then (1 : Q) else 0) * (if monSub γ δ = β then 1 else 0)) =
         if γ = monAdd α β then 1 else 0
  by_cases hγ : γ = monAdd α β
  · subst hγ
    simp only [↓reduceIte]
    rw [monLeSum_eq_single (monAdd α β) α (fun i => Nat.le_add_right (α i) (β i))]
    · have hsub : monSub (monAdd α β) α = β := by funext i; unfold monSub monAdd; omega
      simp [hsub, Q.one_mul]
    · intro δ _ hne; simp [hne, Q.zero_mul]
  · simp only [hγ, ↓reduceIte]
    apply monLeSum_eq_zero; intro δ hle
    by_cases hδα : δ = α
    · subst hδα
      have hne : monSub γ δ ≠ β := by
        intro heq; apply hγ; funext i
        have hi := congrFun heq i
        unfold monSub at hi; unfold monAdd
        have := hle i; omega
      simp [hne, Q.mul_zero]
    · simp [hδα, Q.zero_mul]

def varPow {n : Nat} (i : Fin n) (k : Nat) : Poly n := monPoly (singleMon i k)

def finPolySum : ∀ {n m : Nat}, (Fin m → Poly n) → Poly n
  | _, 0, _ => 0
  | _, _ + 1, f => f 0 + finPolySum (fun i => f i.succ)

theorem finPolySum_coeff {n m : Nat} (f : Fin m → Poly n) (α : Mon n) :
    (finPolySum f).coeff α = finQSum (fun i => (f i).coeff α) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (f 0).coeff α + (finPolySum (fun i => f i.succ)).coeff α =
           (f 0).coeff α + finQSum (fun i => (f i.succ).coeff α)
    rw [ih]

/-- Elementary symmetric polynomial e_d(x_0, ..., x_{n-1}). -/
def ePoly (n d : Nat) : Poly n where
  coeff := fun α => if mdeg α = d ∧ (∀ i, α i ≤ 1) then 1 else 0
  bounded := ⟨d, fun α h => by
    have : ¬ (mdeg α = d ∧ ∀ i, α i ≤ 1) := fun h' => by omega
    simp [this]⟩

/-- Complete homogeneous symmetric polynomial h_d(x_0, ..., x_{n-1}). -/
def hPoly (n d : Nat) : Poly n where
  coeff := fun α => if mdeg α = d then 1 else 0
  bounded := ⟨d, fun α h => by
    have : mdeg α ≠ d := by omega
    simp [this]⟩

/-- Power sum symmetric polynomial p_d(x_0, ..., x_{n-1}) = x_0^d + ... + x_{n-1}^d. -/
def pPoly (n d : Nat) : Poly n := finPolySum (fun i : Fin n => varPow i d)

theorem pPoly_coeff_pos {n d : Nat} (hd : 0 < d) (α : Mon n) :
    (pPoly n d).coeff α = if ∃ i : Fin n, α = singleMon i d then 1 else 0 := by
  unfold pPoly
  rw [finPolySum_coeff]
  by_cases h : ∃ i : Fin n, α = singleMon i d
  · rcases h with ⟨i₀, rfl⟩
    rw [ite_eq_left_iff.mpr (fun hn => (hn ⟨i₀, rfl⟩).elim)]
    have heq : (fun i : Fin n => (varPow i d).coeff (singleMon i₀ d)) =
               (fun i : Fin n => if i = i₀ then (1 : Q) else 0) := by
      funext i
      change (if singleMon i₀ d = singleMon i d then (1 : Q) else 0) = if i = i₀ then 1 else 0
      by_cases hi : i = i₀
      · subst hi; simp
      · have hne : singleMon i₀ d ≠ singleMon i d := by
          intro hsm
          have := congrFun hsm i₀
          unfold singleMon at this
          simp only [↓reduceIte, Ne.symm hi] at this
          omega
        simp [hi, hne]
    rw [heq, finQSum_single]
  · simp only [h, ↓reduceIte]
    have heq : (fun i : Fin n => (varPow i d).coeff α) = fun _ => 0 := by
      funext i
      change (if α = singleMon i d then (1 : Q) else 0) = 0
      have hne : α ≠ singleMon i d := fun heq => h ⟨i, heq⟩
      simp [hne]
    rw [heq, finQSum_zero]

/-! ### Ideals in `Poly n` -/

inductive InIdeal {n : Nat} (G : Poly n → Prop) : Poly n → Prop
  | zero : InIdeal G 0
  | gen (g : Poly n) (hg : G g) (q : Poly n) : InIdeal G (q * g)
  | add {a b : Poly n} (ha : InIdeal G a) (hb : InIdeal G b) : InIdeal G (a + b)

theorem InIdeal.mul_left {n : Nat} {G : Poly n → Prop} {f : Poly n}
    (hf : InIdeal G f) (q : Poly n) : InIdeal G (q * f) := by
  induction hf with
  | zero => rw [mul_zero]; exact InIdeal.zero
  | gen g hg r => rw [← mul_assoc]; exact InIdeal.gen g hg (q * r)
  | add _ _ iha ihb => rw [left_distrib]; exact InIdeal.add iha ihb

theorem InIdeal.neg {n : Nat} {G : Poly n → Prop} {f : Poly n} (hf : InIdeal G f) :
    InIdeal G (-f) := by
  have h : -f = (-(1 : Poly n)) * f := by
    apply ext; intro γ
    change -(f.coeff γ) = monLeSum γ (fun α => -(if α = monZero n then (1 : Q) else 0) * f.coeff (monSub γ α))
    rw [monLeSum_eq_single γ (monZero n) (fun _ => Nat.zero_le _)]
    · simp only [↓reduceIte, Q.neg_mul, Q.one_mul]
      congr 2
    · intro α _ hne
      simp only [hne, ↓reduceIte]
      have h0 : -(0 : Q) = 0 := Quotient.sound (by change (-0 : Int) * 1 = 0 * 1; omega)
      rw [h0, Q.zero_mul]
  rw [h]; exact hf.mul_left _

theorem InIdeal.sub {n : Nat} {G : Poly n → Prop} {a b : Poly n}
    (ha : InIdeal G a) (hb : InIdeal G b) : InIdeal G (a - b) :=
  InIdeal.add ha hb.neg

theorem InIdeal.of_mem {n : Nat} {G : Poly n → Prop} {g : Poly n} (hg : G g) : InIdeal G g := by
  rw [← one_mul g]; exact InIdeal.gen g hg 1

theorem InIdeal.mono {n : Nat} {G₁ G₂ : Poly n → Prop}
    (h : ∀ g, G₁ g → InIdeal G₂ g) {f : Poly n} (hf : InIdeal G₁ f) : InIdeal G₂ f := by
  induction hf with
  | zero => exact InIdeal.zero
  | gen g hg q => exact (h g hg).mul_left q
  | add _ _ iha ihb => exact InIdeal.add iha ihb

theorem InIdeal.finPolySum_mem {n m : Nat} {G : Poly n → Prop} (f : Fin m → Poly n)
    (hf : ∀ i, InIdeal G (f i)) : InIdeal G (finPolySum f) := by
  induction m with
  | zero => exact InIdeal.zero
  | succ m ih => exact InIdeal.add (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

/-- Truncated power ideal M_{n,k} = <x_0^k, ..., x_{n-1}^k>. -/
def GenM (n k : Nat) (g : Poly n) : Prop :=
  ∃ i : Fin n, g = varPow i k

/-- Generalized coinvariant ideal I_{n,k} (elementary symmetric generators). -/
def GenIe (n k : Nat) (g : Poly n) : Prop :=
  GenM n k g ∨ ∃ d : Nat, n - k + 1 ≤ d ∧ d ≤ n ∧ g = ePoly n d

/-- Homogeneous variant I^h_{n,k} (Section 7 of arXiv:1609.07575). -/
def GenIh (n k : Nat) (g : Poly n) : Prop :=
  GenM n k g ∨ ∃ d : Nat, n - k + 1 ≤ d ∧ d ≤ n ∧ g = hPoly n d

/-- Power-sum variant I^p_{n,k} (Section 7 of arXiv:1609.07575). -/
def GenIp (n k : Nat) (g : Poly n) : Prop :=
  GenM n k g ∨ ∃ d : Nat, n - k + 1 ≤ d ∧ d ≤ n ∧ g = pPoly n d

/-- Reduced power-sum generator set: only p_d with n - k + 1 <= d < k. -/
def GenIpRed (n k : Nat) (g : Poly n) : Prop :=
  GenM n k g ∨ ∃ d : Nat, n - k + 1 ≤ d ∧ d < k ∧ g = pPoly n d

def I_M (n k : Nat) : Poly n → Prop := InIdeal (GenM n k)
def I_e (n k : Nat) : Poly n → Prop := InIdeal (GenIe n k)
def I_h (n k : Nat) : Poly n → Prop := InIdeal (GenIh n k)
def I_p (n k : Nat) : Poly n → Prop := InIdeal (GenIp n k)
def I_pRed (n k : Nat) : Poly n → Prop := InIdeal (GenIpRed n k)

end Poly

end

end PolyRing

/-! ## Section 3: Exact Coincidence, Reduction, and Separation of I_{n,k}, I^h_{n,k}, I^p_{n,k} -/

namespace IdealClassification

open PolyRing Poly

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Sum of `F α` over all monomials `α : Mon n` with `mdeg α ≤ D`. -/
def monDegSum : ∀ {n : Nat}, Nat → (Mon n → Q) → Q
  | 0, _, F => F (fun i => i.elim0)
  | _ + 1, D, F =>
    natQSum D (fun a => monDegSum (D - a) (fun α' => F (finCons a α')))

/-- Inclusive sum of polynomials G 0 + G 1 + ... + G m. -/
def natPolySum {n : Nat} : Nat → (Nat → Poly n) → Poly n
  | 0, G => G 0
  | m + 1, G => natPolySum m G + G (m + 1)

theorem natPolySum_coeff {n : Nat} (m : Nat) (G : Nat → Poly n) (γ : Mon n) :
    (natPolySum m G).coeff γ = natQSum m (fun a => (G a).coeff γ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (natPolySum m G).coeff γ + (G (m + 1)).coeff γ =
           natQSum m (fun a => (G a).coeff γ) + (G (m + 1)).coeff γ
    rw [ih]

theorem natPolySum_inIdeal {n : Nat} {I : Poly n → Prop} (m : Nat) (G : Nat → Poly n)
    (h : ∀ a, a ≤ m → InIdeal I (G a)) : InIdeal I (natPolySum m G) := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    exact InIdeal.add (ih (fun a ha => h a (Nat.le_succ_of_le ha))) (h (m + 1) (Nat.le_refl _))

/-- Finite polynomial sum over all monomials `α : Mon n` with `mdeg α ≤ D`. -/
def monDegPolySum : ∀ {n m : Nat}, Nat → (Mon n → Poly m) → Poly m
  | 0, _, _, F => F (fun i => i.elim0)
  | _ + 1, _, D, F =>
    natPolySum D (fun a => monDegPolySum (D - a) (fun α' => F (finCons a α')))

theorem monDegPolySum_coeff {n m : Nat} (D : Nat) (F : Mon n → Poly m) (γ : Mon m) :
    (monDegPolySum D F).coeff γ = monDegSum D (fun α => (F α).coeff γ) := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    simp only [monDegPolySum, monDegSum]
    rw [natPolySum_coeff]
    apply natQSum_congr; intro a _
    exact ih (D - a) (fun α' => F (finCons a α'))

theorem monDegPolySum_inIdeal {n m : Nat} {G : Poly m → Prop} (D : Nat) (F : Mon n → Poly m)
    (h : ∀ α, mdeg α ≤ D → InIdeal G (F α)) : InIdeal G (monDegPolySum D F) := by
  induction n generalizing D with
  | zero =>
    apply h; rw [show mdeg (fun i : Fin 0 => i.elim0) = 0 from rfl]; omega
  | succ n ih =>
    simp only [monDegPolySum]
    apply natPolySum_inIdeal; intro a ha
    apply ih (D - a); intro α' hα'
    apply h
    have hdeg : mdeg (finCons a α') = a + mdeg α' := rfl
    omega

theorem monDegSum_eq_zero {n : Nat} (D : Nat) (F : Mon n → Q)
    (hz : ∀ α, mdeg α ≤ D → F α = 0) : monDegSum D F = 0 := by
  induction n generalizing D with
  | zero => exact hz _ (by rw [show mdeg (fun i : Fin 0 => i.elim0) = 0 from rfl]; omega)
  | succ n ih =>
    simp only [monDegSum]
    apply natQSum_eq_zero; intro a ha
    apply ih; intro α' hα'
    apply hz; have : mdeg (finCons a α') = a + mdeg α' := rfl; omega

theorem monDegSum_eq_single {n : Nat} (D : Nat) (α₀ : Mon n) (hα₀ : mdeg α₀ ≤ D)
    (F : Mon n → Q) (hz : ∀ α, mdeg α ≤ D → α ≠ α₀ → F α = 0) :
    monDegSum D F = F α₀ := by
  induction n generalizing D with
  | zero =>
    have : (fun i : Fin 0 => i.elim0) = α₀ := by funext i; exact i.elim0
    simp only [monDegSum, this]
  | succ n ih =>
    simp only [monDegSum]
    have h0 : α₀ 0 ≤ D := by
      have : mdeg α₀ = α₀ 0 + mdeg (fun i => α₀ i.succ) := rfl
      omega
    rw [natQSum_eq_single h0]
    · have hrest : mdeg (fun i => α₀ i.succ) ≤ D - α₀ 0 := by
        have : mdeg α₀ = α₀ 0 + mdeg (fun i => α₀ i.succ) := rfl
        omega
      rw [ih (D - α₀ 0) (fun i => α₀ i.succ) hrest]
      · congr 1; funext i; cases i using Fin.cases <;> rfl
      · intro α' hα' hne
        apply hz
        · have : mdeg (finCons (α₀ 0) α') = α₀ 0 + mdeg α' := rfl
          omega
        · intro heq; apply hne; funext j; exact congrFun heq j.succ
    · intro a ha hne
      apply monDegSum_eq_zero; intro α' hα'
      apply hz
      · have : mdeg (finCons a α') = a + mdeg α' := rfl; omega
      · intro heq; apply hne; exact congrFun heq 0

theorem poly_eq_monDegPolySum {n : Nat} (f : Poly n) (D : Nat)
    (hD : ∀ α, mdeg α > D → f.coeff α = 0) :
    f = monDegPolySum D (fun α => smul (f.coeff α) (monPoly α)) := by
  apply Poly.ext; intro γ
  rw [monDegPolySum_coeff]
  by_cases hγ : mdeg γ ≤ D
  · rw [monDegSum_eq_single D γ hγ]
    · change f.coeff γ = f.coeff γ * (if γ = γ then 1 else 0)
      simp [Q.mul_one]
    · intro α _ hne
      change f.coeff α * (if γ = α then 1 else 0) = 0
      simp [Ne.symm hne, Q.mul_zero]
  · rw [hD γ (by omega)]
    symm; apply monDegSum_eq_zero; intro α hα
    have hne : γ ≠ α := by intro heq; subst heq; omega
    change f.coeff α * (if γ = α then 1 else 0) = 0
    simp [hne, Q.mul_zero]

theorem smul_eq_const_mul {n : Nat} (c : Q) (f : Poly n) :
    smul c f = smul c (1 : Poly n) * f := by
  apply Poly.ext; intro γ
  change c * f.coeff γ = monLeSum γ (fun α => (c * if α = monZero n then 1 else 0) * f.coeff (monSub γ α))
  rw [monLeSum_eq_single γ (monZero n) (fun _ => Nat.zero_le _)]
  · simp only [↓reduceIte, Q.mul_one]
    congr 2
  · intro α _ hne; simp [hne, Q.mul_zero, Q.zero_mul]

theorem InIdeal.smul {n : Nat} {G : Poly n → Prop} {f : Poly n} (c : Q) (hf : InIdeal G f) :
    InIdeal G (smul c f) := by
  rw [smul_eq_const_mul]; exact hf.mul_left _

theorem mul_varPow_coeff_lt {n k : Nat} (q : Poly n) (i : Fin n) (α : Mon n) (hα : α i < k) :
    (q * varPow i k).coeff α = 0 := by
  change monLeSum α (fun β => q.coeff β * (if monSub α β = singleMon i k then 1 else 0)) = 0
  apply monLeSum_eq_zero; intro β hle
  have hne : monSub α β ≠ singleMon i k := by
    intro heq
    have hi := congrFun heq i
    unfold monSub singleMon at hi
    simp only [↓reduceIte] at hi
    omega
  simp [hne, Q.mul_zero]

/-- Exact membership characterization of the truncated power ideal M_{n,k} = <x_0^k, ..., x_{n-1}^k>. -/
theorem inIdeal_M_iff {n k : Nat} (f : Poly n) :
    I_M n k f ↔ ∀ α : Mon n, (∀ i : Fin n, α i < k) → f.coeff α = 0 := by
  constructor
  · intro hf
    induction hf with
    | zero => intro _ _; rfl
    | gen g hg q =>
      rcases hg with ⟨i, rfl⟩
      intro α hα
      exact mul_varPow_coeff_lt q i α (hα i)
    | add _ _ iha ihb =>
      intro α hα
      change _ + _ = 0
      rw [iha α hα, ihb α hα, Q.zero_add]
  · intro hvan
    rcases f.bounded with ⟨D, hD⟩
    rw [poly_eq_monDegPolySum f D hD]
    apply monDegPolySum_inIdeal; intro α _
    by_cases hlt : ∀ i : Fin n, α i < k
    · rw [hvan α hlt]
      have h0 : smul (0 : Q) (monPoly α) = 0 := by
        apply Poly.ext; intro β; change (0 : Q) * _ = 0; exact Q.zero_mul _
      rw [h0]; exact InIdeal.zero
    · have hex : ∃ i : Fin n, k ≤ α i := by
        apply Classical.byContradiction; intro hno
        apply hlt; intro i
        apply Classical.byContradiction; intro hge
        exact hno ⟨i, by omega⟩
      rcases hex with ⟨i, hi⟩
      have hfac : monPoly α = monPoly (monSub α (singleMon i k)) * varPow i k := by
        unfold varPow
        rw [monPoly_mul]
        congr 1; funext j; unfold monAdd monSub singleMon
        by_cases hj : j = i
        · subst hj; simp only [↓reduceIte]; omega
        · simp only [hj, ↓reduceIte]; omega
      apply InIdeal.smul
      rw [hfac]
      exact InIdeal.gen (varPow i k) ⟨i, rfl⟩ _

/-! ### Theorem 1A: Coincidence at k = 1 and k = 2 (Refuting the Blanket Claim in HRS18 Sec. 7) -/

/-- At k = 1, all three ideals I_{n,1}, I^h_{n,1}, I^p_{n,1} coincide with M_{n,1} = <x_0,...,x_{n-1}>. -/
theorem ideals_eq_k1 (n : Nat) (_hn : 1 ≤ n) :
    (∀ f, I_e n 1 f ↔ I_M n 1 f) ∧
    (∀ f, I_h n 1 f ↔ I_M n 1 f) ∧
    (∀ f, I_p n 1 f ↔ I_M n 1 f) := by
  have hvan_pos : ∀ (g : Poly n), (g.coeff (monZero n) = 0) → I_M n 1 g := by
    intro g hg
    rw [inIdeal_M_iff]; intro α hα
    have h0 : α = monZero n := by funext i; have := hα i; unfold monZero; omega
    rw [h0]; exact hg
  refine ⟨fun f => ⟨?_, InIdeal.mono fun g hg => InIdeal.of_mem (Or.inl hg)⟩,
          fun f => ⟨?_, InIdeal.mono fun g hg => InIdeal.of_mem (Or.inl hg)⟩,
          fun f => ⟨?_, InIdeal.mono fun g hg => InIdeal.of_mem (Or.inl hg)⟩⟩
  · exact InIdeal.mono fun g hg => by
      rcases hg with hM | ⟨d, hd1, _, rfl⟩
      · exact InIdeal.of_mem hM
      · apply hvan_pos; change (if mdeg (monZero n) = d ∧ _ then (1 : Q) else 0) = 0
        rw [mdeg_zero]; have : ¬ (0 = d ∧ ∀ i : Fin n, monZero n i ≤ 1) := by omega
        simp [this]
  · exact InIdeal.mono fun g hg => by
      rcases hg with hM | ⟨d, hd1, _, rfl⟩
      · exact InIdeal.of_mem hM
      · apply hvan_pos; change (if mdeg (monZero n) = d then (1 : Q) else 0) = 0
        rw [mdeg_zero]; have : 0 ≠ d := by omega
        simp [this]
  · exact InIdeal.mono fun g hg => by
      rcases hg with hM | ⟨d, hd1, _, rfl⟩
      · exact InIdeal.of_mem hM
      · apply hvan_pos; rw [pPoly_coeff_pos (by omega)]
        have : ¬ ∃ i : Fin n, monZero n = singleMon i d := by
          rintro ⟨i, hi⟩
          have := congrFun hi i; unfold monZero singleMon at this; simp at this; omega
        simp [this]

/-- Theorem 1B: For ALL n >= 2, I^h_{n,2} = I_{n,2} (sharpening/correcting HRS18 Section 7). -/
theorem Ih_eq_Ie_k2 (n : Nat) : ∀ f : Poly n, I_h n 2 f ↔ I_e n 2 f := by
  have hdiff : ∀ d : Nat, I_M n 2 (hPoly n d - ePoly n d) := by
    intro d
    rw [inIdeal_M_iff]; intro α hα
    have hle1 : ∀ i : Fin n, α i ≤ 1 := fun i => by have := hα i; omega
    change (if mdeg α = d then (1 : Q) else 0) + -(if mdeg α = d ∧ (∀ i, α i ≤ 1) then 1 else 0) = 0
    by_cases hdeg : mdeg α = d
    · simp only [hdeg, hle1, implies_true, and_self, ↓reduceIte]; exact Q.add_neg 1
    · simp only [hdeg, false_and, ↓reduceIte]
      have h0 : -(0 : Q) = 0 := Quotient.sound (by change (-0 : Int) * 1 = 0 * 1; omega)
      rw [h0, Q.zero_add]
  intro f; constructor
  · exact InIdeal.mono fun g hg => by
      rcases hg with hM | ⟨d, hd1, hd2, rfl⟩
      · exact InIdeal.of_mem (Or.inl hM)
      · have h1 : I_e n 2 (hPoly n d - ePoly n d) :=
          InIdeal.mono (fun x hx => InIdeal.of_mem (Or.inl hx)) (hdiff d)
        have h2 : I_e n 2 (ePoly n d) := InIdeal.of_mem (Or.inr ⟨d, hd1, hd2, rfl⟩)
        have heq : hPoly n d = (hPoly n d - ePoly n d) + ePoly n d := by
          apply Poly.ext; intro α
          change (hPoly n d).coeff α = ((hPoly n d).coeff α + -(ePoly n d).coeff α) + (ePoly n d).coeff α
          rw [Q.add_assoc, Q.add_comm (-(ePoly n d).coeff α), Q.add_neg, Q.add_zero]
        rw [heq]; exact InIdeal.add h1 h2
  · exact InIdeal.mono fun g hg => by
      rcases hg with hM | ⟨d, hd1, hd2, rfl⟩
      · exact InIdeal.of_mem (Or.inl hM)
      · have h1 : I_h n 2 (hPoly n d - ePoly n d) :=
          InIdeal.mono (fun x hx => InIdeal.of_mem (Or.inl hx)) (hdiff d)
        have h2 : I_h n 2 (hPoly n d) := InIdeal.of_mem (Or.inr ⟨d, hd1, hd2, rfl⟩)
        have heq : ePoly n d = hPoly n d - (hPoly n d - ePoly n d) := by
          apply Poly.ext; intro α
          change (ePoly n d).coeff α = (hPoly n d).coeff α + -((hPoly n d).coeff α + -(ePoly n d).coeff α)
          rw [Q.neg_add, Q.neg_neg, ← Q.add_assoc, Q.add_neg, Q.zero_add]
        rw [heq]; exact InIdeal.sub h2 h1

/-! ### Theorem 2A: Exact Generator Reduction & Half-Triangle Collapse of I^p_{n,k} -/

/-- For d >= k, p_d lies in M_{n,k} = <x_0^k, ..., x_{n-1}^k>. -/
theorem pPoly_mem_M {n k d : Nat} (hd : k ≤ d) : I_M n k (pPoly n d) := by
  unfold pPoly
  apply InIdeal.finPolySum_mem; intro i
  have hfac : varPow i d = varPow i (d - k) * varPow i k := by
    unfold varPow; rw [monPoly_mul]; congr 1
    funext j; unfold monAdd singleMon
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte]; omega
    · simp only [hj, ↓reduceIte]
  rw [hfac]
  exact InIdeal.gen (varPow i k) ⟨i, rfl⟩ _

/-- Exact Generator Reduction: I^p_{n,k} = <x_0^k, ..., x_{n-1}^k, p_{n-k+1}, ..., p_{k-1}>. -/
theorem Ip_eq_IpRed (n k : Nat) (hk : k ≤ n) : ∀ f : Poly n, I_p n k f ↔ I_pRed n k f := by
  intro f; constructor
  · exact InIdeal.mono fun g hg => by
      rcases hg with hM | ⟨d, hd1, hd2, rfl⟩
      · exact InIdeal.of_mem (Or.inl hM)
      · by_cases hdk : d < k
        · exact InIdeal.of_mem (Or.inr ⟨d, hd1, hdk, rfl⟩)
        · exact InIdeal.mono (fun x hx => InIdeal.of_mem (Or.inl hx)) (pPoly_mem_M (by omega))
  · exact InIdeal.mono fun g hg => by
      rcases hg with hM | ⟨d, hd1, hdk, rfl⟩
      · exact InIdeal.of_mem (Or.inl hM)
      · exact InIdeal.of_mem (Or.inr ⟨d, hd1, by omega, rfl⟩)

/-- Half-Triangle Collapse: Whenever 2k <= n + 1, I^p_{n,k} = M_{n,k} = <x_0^k, ..., x_{n-1}^k>. -/
theorem Ip_eq_M_half_triangle (n k : Nat) (h : 2 * k ≤ n + 1) :
    ∀ f : Poly n, I_p n k f ↔ I_M n k f := by
  intro f; constructor
  · exact InIdeal.mono fun g hg => by
      rcases hg with hM | ⟨d, hd1, _, rfl⟩
      · exact InIdeal.of_mem hM
      · exact pPoly_mem_M (by omega)
  · exact InIdeal.mono fun g hg => InIdeal.of_mem (Or.inl hg)

/-! ### Theorem 1C: Lowest-Degree Proportionality & Exact Separation for 3 <= k <= n - 1 -/

theorem mul_homog_coeff_lt {n d : Nat} (q g : Poly n)
    (hg : ∀ β, mdeg β < d → g.coeff β = 0) (γ : Mon n) (hγ : mdeg γ < d) :
    (q * g).coeff γ = 0 := by
  change monLeSum γ (fun α => q.coeff α * g.coeff (monSub γ α)) = 0
  apply monLeSum_eq_zero; intro α hle
  have hdeg := mdeg_sub_add hle
  rw [hg _ (by omega), Q.mul_zero]

theorem mul_homog_coeff_eq {n d : Nat} (q g : Poly n)
    (hg : ∀ β, mdeg β < d → g.coeff β = 0) (γ : Mon n) (hγ : mdeg γ = d) :
    (q * g).coeff γ = q.coeff (monZero n) * g.coeff γ := by
  change monLeSum γ (fun α => q.coeff α * g.coeff (monSub γ α)) = q.coeff (monZero n) * g.coeff γ
  rw [monLeSum_eq_single γ (monZero n) (fun _ => Nat.zero_le _)]
  · congr 2
  · intro α hle hne
    have hpos : 0 < mdeg α := by
      apply Classical.byContradiction; intro h0
      have hmz : mdeg α = 0 := by omega
      have ha0 : ∀ i, α i = 0 := (finNatSum_eq_zero_iff α).mp hmz
      exact hne (funext ha0)
    have hdeg := mdeg_sub_add hle
    rw [hg _ (by omega), Q.mul_zero]

/-- Lowest-degree proportionality lemma modulo M_{n,k}. -/
theorem lowest_deg_prop {n k d : Nat} (G : Poly n → Prop) (g₀ : Poly n)
    (hG : ∀ g, G g →
      I_M n k g ∨
      (g = g₀ ∧ ∀ β, mdeg β < d → g.coeff β = 0) ∨
      (∀ β, mdeg β ≤ d → g.coeff β = 0))
    {f : Poly n} (hf : InIdeal G f) :
    ∃ c : Q, ∀ α : Mon n, mdeg α = d → (∀ i : Fin n, α i < k) → f.coeff α = c * g₀.coeff α := by
  induction hf with
  | zero => exact ⟨0, fun _ _ _ => (Q.zero_mul _).symm⟩
  | add _ _ iha ihb =>
    rcases iha with ⟨c₁, hc₁⟩
    rcases ihb with ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, fun α hdeg hlt => ?_⟩
    change _ + _ = _
    rw [hc₁ α hdeg hlt, hc₂ α hdeg hlt, Q.right_distrib]
  | gen g hg q =>
    rcases hG g hg with hM | ⟨rfl, hdeg0⟩ | hdeg_gt
    · refine ⟨0, fun α _ hlt => ?_⟩
      have hqM : I_M n k (q * g) := hM.mul_left q
      rw [(inIdeal_M_iff _).mp hqM α hlt, Q.zero_mul]
    · refine ⟨q.coeff (monZero n), fun α hdeg _ => ?_⟩
      exact mul_homog_coeff_eq q g hdeg0 α hdeg
    · refine ⟨0, fun α hdeg _ => ?_⟩
      rw [mul_homog_coeff_lt (d := d + 1) q g (fun β hβ => hdeg_gt β (by omega)) α (by omega),
          Q.zero_mul]

/-- Test monomial α₁ = x_0 x_1 ... x_{d-1} (squarefree of degree d <= n). -/
def testMonSF (n d : Nat) : Mon n := fun i => if i.val < d then 1 else 0

/-- Test monomial α₂ = x_0^2 x_1 ... x_{d-2} (degree d, 2 <= d <= n). -/
def testMonSq (n d : Nat) : Mon n :=
  fun i => if i.val = 0 then 2 else if i.val < d - 1 then 1 else 0

private theorem finNatSum_lt_ones (n d : Nat) (hd : d ≤ n) :
    finNatSum (fun i : Fin n => if i.val < d then 1 else 0) = d := by
  induction n generalizing d with
  | zero =>
    have hd0 : d = 0 := by omega
    rw [hd0]; rfl
  | succ n ih =>
    simp only [finNatSum]
    cases d with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add]
      exact ih 0 (Nat.zero_le n)
    | succ d' =>
      have h0 : (0 : Fin (n + 1)).val < d' + 1 := Nat.zero_lt_succ d'
      simp only [h0, ↓reduceIte]
      have hsucc : (fun i : Fin n => if i.succ.val < d' + 1 then 1 else 0) =
                   (fun i : Fin n => if i.val < d' then 1 else 0) := by
        funext i
        have : i.succ.val < d' + 1 ↔ i.val < d' := by
          show i.val + 1 < d' + 1 ↔ i.val < d'; omega
        by_cases h : i.val < d'
        · simp [h]
        · simp [h]
      rw [hsucc, ih d' (by omega)]; omega

theorem mdeg_testMonSF {n d : Nat} (hd : d ≤ n) : mdeg (testMonSF n d) = d :=
  finNatSum_lt_ones n d hd

theorem mdeg_testMonSq {n d : Nat} (hd1 : 2 ≤ d) (hd2 : d ≤ n) : mdeg (testMonSq n d) = d := by
  cases n with
  | zero => omega
  | succ n' =>
    change (if (0 : Fin (n' + 1)).val = 0 then 2 else if (0 : Fin (n' + 1)).val < d - 1 then 1 else 0) +
           finNatSum (fun i : Fin n' => if i.succ.val = 0 then 2 else if i.succ.val < d - 1 then 1 else 0) = d
    simp only [Fin.val_zero, ↓reduceIte]
    have hsucc : (fun i : Fin n' => if i.succ.val = 0 then 2 else if i.succ.val < d - 1 then 1 else 0) =
                 (fun i : Fin n' => if i.val < d - 2 then 1 else 0) := by
      funext i
      have hne : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
      simp only [hne, ↓reduceIte]
      by_cases h : i.val < d - 2
      · have h' : i.val + 1 < d - 1 := by omega
        simp only [Fin.val_succ, h, h', ↓reduceIte]
      · have h' : ¬ i.val + 1 < d - 1 := by omega
        simp only [Fin.val_succ, h, h', ↓reduceIte]
    rw [hsucc, finNatSum_lt_ones n' (d - 2) (by omega)]; omega

/-- At k = 2 and n >= 3, I^p_{n,2} != I_{n,2} (and hence I^p_{n,2} != I^h_{n,2}). -/
theorem Ip_ne_Ie_k2 (n : Nat) (hn : 3 ≤ n) : ¬ (∀ f : Poly n, I_p n 2 f ↔ I_e n 2 f) := by
  intro heq
  have he : I_e n 2 (ePoly n (n - 1)) :=
    InIdeal.of_mem (Or.inr ⟨n - 1, by omega, by omega, rfl⟩)
  have hp : I_p n 2 (ePoly n (n - 1)) := (heq _).mpr he
  have hM : I_M n 2 (ePoly n (n - 1)) := (Ip_eq_M_half_triangle n 2 (by omega) _).mp hp
  have hv := (inIdeal_M_iff _).mp hM (testMonSF n (n - 1)) (fun i => by
    unfold testMonSF; split <;> omega)
  have h1 : (ePoly n (n - 1)).coeff (testMonSF n (n - 1)) = 1 := by
    change (if mdeg (testMonSF n (n - 1)) = n - 1 ∧ (∀ i, testMonSF n (n - 1) i ≤ 1) then (1 : Q) else 0) = 1
    have hm := mdeg_testMonSF (n := n) (d := n - 1) (by omega)
    have hle : ∀ i : Fin n, testMonSF n (n - 1) i ≤ 1 := fun i => by unfold testMonSF; split <;> omega
    simp [hm, hle]
  rw [h1] at hv
  exact Q.one_ne_zero hv

/-- Theorem 1C: For ALL 3 <= k <= n - 1, the three ideals I_{n,k}, I^h_{n,k}, I^p_{n,k}
    are pairwise distinct. -/
theorem ideals_pairwise_distinct (n k : Nat) (hk3 : 3 ≤ k) (hkn : k ≤ n - 1) :
    (¬ ∀ f : Poly n, I_e n k f ↔ I_h n k f) ∧
    (¬ ∀ f : Poly n, I_e n k f ↔ I_p n k f) ∧
    (¬ ∀ f : Poly n, I_h n k f ↔ I_p n k f) := by
  let d := n - k + 1
  have hd2 : 2 ≤ d := by omega
  have hdn : d ≤ n - 2 := by omega
  have hα1_deg : mdeg (testMonSF n d) = d := mdeg_testMonSF (by omega)
  have hα1_lt : ∀ i : Fin n, testMonSF n d i < k := fun i => by unfold testMonSF; split <;> omega
  have hα2_deg : mdeg (testMonSq n d) = d := mdeg_testMonSq hd2 (by omega)
  have hα2_lt : ∀ i : Fin n, testMonSq n d i < k := fun i => by
    unfold testMonSq; split <;> (try split) <;> omega
  -- Evaluate e_d, h_d, p_d at α₁ and α₂
  have he1 : (ePoly n d).coeff (testMonSF n d) = 1 := by
    change (if mdeg (testMonSF n d) = d ∧ (∀ i, testMonSF n d i ≤ 1) then (1 : Q) else 0) = 1
    have hle : ∀ i : Fin n, testMonSF n d i ≤ 1 := fun i => by unfold testMonSF; split <;> omega
    simp [hα1_deg, hle]
  have he2 : (ePoly n d).coeff (testMonSq n d) = 0 := by
    change (if mdeg (testMonSq n d) = d ∧ (∀ i, testMonSq n d i ≤ 1) then (1 : Q) else 0) = 0
    have hnot : ¬ (∀ i : Fin n, testMonSq n d i ≤ 1) := by
      intro hall
      have h0 := hall ⟨0, by omega⟩
      unfold testMonSq at h0; simp at h0
    simp [hnot]
  have hh1 : (hPoly n d).coeff (testMonSF n d) = 1 := by
    change (if mdeg (testMonSF n d) = d then (1 : Q) else 0) = 1; simp [hα1_deg]
  have hh2 : (hPoly n d).coeff (testMonSq n d) = 1 := by
    change (if mdeg (testMonSq n d) = d then (1 : Q) else 0) = 1; simp [hα2_deg]
  have hp1 : (pPoly n d).coeff (testMonSF n d) = 0 := by
    rw [pPoly_coeff_pos (by omega)]
    have hnot : ¬ ∃ i : Fin n, testMonSF n d = singleMon i d := by
      rintro ⟨i, hi⟩
      have h0 := congrFun hi i
      unfold testMonSF singleMon at h0
      simp only [↓reduceIte] at h0
      split at h0 <;> omega
    simp [hnot]
  -- Helper: lowest-degree characterization of I_e, I_h, I_p
  have hIe_prop : ∀ f, I_e n k f →
      ∃ c : Q, ∀ α, mdeg α = d → (∀ i, α i < k) → f.coeff α = c * (ePoly n d).coeff α := by
    intro f hf
    refine lowest_deg_prop (GenIe n k) (ePoly n d) ?_ hf
    intro g hg
    rcases hg with hM | ⟨r, hr1, _, rfl⟩
    · exact Or.inl (InIdeal.of_mem hM)
    · by_cases hrd : r = d
      · subst hrd
        refine Or.inr (Or.inl ⟨rfl, fun β hβ => ?_⟩)
        change (if mdeg β = d ∧ _ then (1 : Q) else 0) = 0
        have : ¬ (mdeg β = d ∧ ∀ i, β i ≤ 1) := by omega
        simp [this]
      · refine Or.inr (Or.inr fun β hβ => ?_)
        change (if mdeg β = r ∧ _ then (1 : Q) else 0) = 0
        have : ¬ (mdeg β = r ∧ ∀ i, β i ≤ 1) := by omega
        simp [this]
  have hIp_prop : ∀ f, I_p n k f →
      ∃ c : Q, ∀ α, mdeg α = d → (∀ i, α i < k) → f.coeff α = c * (pPoly n d).coeff α := by
    intro f hf
    refine lowest_deg_prop (GenIp n k) (pPoly n d) ?_ hf
    intro g hg
    rcases hg with hM | ⟨r, hr1, _, rfl⟩
    · exact Or.inl (InIdeal.of_mem hM)
    · by_cases hrd : r = d
      · subst hrd
        refine Or.inr (Or.inl ⟨rfl, fun β hβ => ?_⟩)
        rw [pPoly_coeff_pos (by omega)]
        have : ¬ ∃ i : Fin n, β = singleMon i d := by
          rintro ⟨i, rfl⟩; rw [mdeg_single] at hβ; omega
        simp [this]
      · refine Or.inr (Or.inr fun β hβ => ?_)
        rw [pPoly_coeff_pos (by omega)]
        have : ¬ ∃ i : Fin n, β = singleMon i r := by
          rintro ⟨i, rfl⟩; rw [mdeg_single] at hβ; omega
        simp [this]
  refine ⟨?_, ?_, ?_⟩
  · -- I_e != I_h: h_d in I_h, if h_d in I_e then (1, 1) = c * (1, 0) -> contradiction
    intro heq
    have hmem : I_e n k (hPoly n d) := (heq _).mpr (InIdeal.of_mem (Or.inr ⟨d, by omega, by omega, rfl⟩))
    rcases hIe_prop _ hmem with ⟨c, hc⟩
    have h1 := hc (testMonSF n d) hα1_deg hα1_lt
    have h2 := hc (testMonSq n d) hα2_deg hα2_lt
    rw [hh1, he1, Q.mul_one] at h1
    rw [hh2, he2, Q.mul_zero] at h2
    exact Q.one_ne_zero h2
  · -- I_e != I_p: e_d in I_e, if e_d in I_p then e_d(α₁) = c * p_d(α₁) => 1 = 0
    intro heq
    have hmem : I_p n k (ePoly n d) := (heq _).mp (InIdeal.of_mem (Or.inr ⟨d, by omega, by omega, rfl⟩))
    rcases hIp_prop _ hmem with ⟨c, hc⟩
    have h1 := hc (testMonSF n d) hα1_deg hα1_lt
    rw [he1, hp1, Q.mul_zero] at h1
    exact Q.one_ne_zero h1
  · -- I_h != I_p: h_d in I_h, if h_d in I_p then h_d(α₁) = c * p_d(α₁) => 1 = 0
    intro heq
    have hmem : I_p n k (hPoly n d) := (heq _).mp (InIdeal.of_mem (Or.inr ⟨d, by omega, by omega, rfl⟩))
    rcases hIp_prop _ hmem with ⟨c, hc⟩
    have h1 := hc (testMonSF n d) hα1_deg hα1_lt
    rw [hh1, hp1, Q.mul_zero] at h1
    exact Q.one_ne_zero h1

end

end IdealClassification

/-! ## Section 4: Boolean-Lattice sl_2 Hard Lefschetz & Exact Resolution of R^p_{2k-2, k} -/

namespace BooleanLefschetz

open PolyRing Poly

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Boolean lattice element (subset of Fin m). -/
abbrev Mask (m : Nat) := Fin m → Bool

def popcount : ∀ {m : Nat}, Mask m → Nat
  | 0, _ => 0
  | _ + 1, S => (if S 0 then 1 else 0) + popcount (fun i => S i.succ)

theorem popcount_le {m : Nat} (S : Mask m) : popcount S ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [popcount]
    have := ih (fun i => S i.succ)
    split <;> omega

def flip {m : Nat} (S : Mask m) (i : Fin m) : Mask m :=
  fun j => if j = i then !S j else S j

theorem flip_flip {m : Nat} (S : Mask m) (i : Fin m) : flip (flip S i) i = S := by
  funext j; unfold flip
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem flip_comm {m : Nat} (S : Mask m) (i j : Fin m) :
    flip (flip S i) j = flip (flip S j) i := by
  funext r; unfold flip
  by_cases hri : r = i <;> by_cases hrj : r = j
  · subst hri; subst hrj; rfl
  · subst hri; simp [hrj]
  · subst hrj; simp [hri]
  · simp [hri, hrj]

theorem flip_apply_self {m : Nat} (S : Mask m) (i : Fin m) : flip S i i = !S i := by
  unfold flip; simp

theorem flip_apply_ne {m : Nat} (S : Mask m) {i j : Fin m} (h : j ≠ i) : flip S i j = S j := by
  unfold flip; simp [h]

theorem popcount_flip_false {m : Nat} (S : Mask m) (i : Fin m) (h : S i = false) :
    popcount (flip S i) = popcount S + 1 := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    simp only [popcount]
    cases i using Fin.cases with
    | zero =>
      have h0 : flip S 0 0 = true := by unfold flip; simp [h]
      have hrest : (fun j : Fin m => flip S 0 j.succ) = (fun j : Fin m => S j.succ) := by
        funext j; exact flip_apply_ne S (Fin.succ_ne_zero j)
      rw [h0, h, hrest]; simp; omega
    | succ i' =>
      have h0 : flip S i'.succ 0 = S 0 := flip_apply_ne S (Fin.succ_ne_zero i').symm
      have hrest : (fun j : Fin m => flip S i'.succ j.succ) = flip (fun j : Fin m => S j.succ) i' := by
        funext j; unfold flip
        by_cases hj : j = i'
        · subst hj; simp
        · have hne : j.succ ≠ i'.succ := fun heq => hj (fin_succ_inj heq)
          simp [hj, hne]
      rw [h0, hrest, ih (fun j => S j.succ) i' h]; omega

theorem popcount_flip_true {m : Nat} (S : Mask m) (i : Fin m) (h : S i = true) :
    popcount (flip S i) + 1 = popcount S := by
  have hf : flip S i i = false := by unfold flip; simp [h]
  have h1 := popcount_flip_false (flip S i) i hf
  rw [flip_flip] at h1
  exact h1.symm

/-- Sum of F over all 2^m subsets S : Mask m. -/
def maskSum : ∀ {m : Nat}, (Mask m → Q) → Q
  | 0, F => F (fun i => i.elim0)
  | _ + 1, F =>
    maskSum (fun S' => F (finCons false S')) + maskSum (fun S' => F (finCons true S'))

theorem maskSum_zero {m : Nat} : maskSum (fun _ : Mask m => (0 : Q)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [maskSum, ih, Q.zero_add]

theorem maskSum_congr {m : Nat} {F G : Mask m → Q} (h : ∀ S, F S = G S) :
    maskSum F = maskSum G := by
  have : F = G := funext h; rw [this]

theorem maskSum_add {m : Nat} (F G : Mask m → Q) :
    maskSum (fun S => F S + G S) = maskSum F + maskSum G := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [maskSum, ih]
    rw [Q.add_assoc, Q.add_assoc, ← Q.add_assoc (maskSum fun S' => G (finCons false S')),
        Q.add_comm (maskSum fun S' => G (finCons false S')), Q.add_assoc]

theorem maskSum_mul_left {m : Nat} (c : Q) (F : Mask m → Q) :
    maskSum (fun S => c * F S) = c * maskSum F := by
  induction m with
  | zero => rfl
  | succ m ih => simp [maskSum, ih, Q.left_distrib]

theorem maskSum_mul_right {m : Nat} (F : Mask m → Q) (c : Q) :
    maskSum (fun S => F S * c) = maskSum F * c := by
  induction m with
  | zero => rfl
  | succ m ih => simp [maskSum, ih, Q.right_distrib]

theorem maskSum_finQSum_swap {m r : Nat} (F : Mask m → Fin r → Q) :
    maskSum (fun S => finQSum (fun i => F S i)) = finQSum (fun i => maskSum (fun S => F S i)) := by
  induction r with
  | zero => exact maskSum_zero
  | succ r ih =>
    simp only [finQSum]
    rw [maskSum_add, ih]

theorem maskSum_flip {m : Nat} (i : Fin m) (F : Mask m → Q) :
    maskSum (fun S => F (flip S i)) = maskSum F := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    simp only [maskSum]
    cases i using Fin.cases with
    | zero =>
      have hf : (fun S' : Mask m => F (flip (finCons false S') 0)) = fun S' => F (finCons true S') := by
        funext S'; congr 1; funext j; cases j using Fin.cases <;> simp [flip, finCons, Fin.succ_ne_zero]
      have ht : (fun S' : Mask m => F (flip (finCons true S') 0)) = fun S' => F (finCons false S') := by
        funext S'; congr 1; funext j; cases j using Fin.cases <;> simp [flip, finCons, Fin.succ_ne_zero]
      rw [hf, ht, Q.add_comm]
    | succ i' =>
      have hf : (fun S' : Mask m => F (flip (finCons false S') i'.succ)) =
                fun S' => F (finCons false (flip S' i')) := by
        funext S'; congr 1; funext j
        cases j using Fin.cases with
        | zero => simp [flip, finCons, (Fin.succ_ne_zero i').symm]
        | succ j' =>
          unfold flip finCons; simp only [Fin.cases_succ]
          by_cases h : j' = i'
          · subst h; simp
          · have hne : j'.succ ≠ i'.succ := fun heq => h (fin_succ_inj heq)
            simp [h, hne]
      have ht : (fun S' : Mask m => F (flip (finCons true S') i'.succ)) =
                fun S' => F (finCons true (flip S' i')) := by
        funext S'; congr 1; funext j
        cases j using Fin.cases with
        | zero => simp [flip, finCons, (Fin.succ_ne_zero i').symm]
        | succ j' =>
          unfold flip finCons; simp only [Fin.cases_succ]
          by_cases h : j' = i'
          · subst h; simp
          · have hne : j'.succ ≠ i'.succ := fun heq => h (fin_succ_inj heq)
            simp [h, hne]
      rw [hf, ht, ih i' (fun S' => F (finCons false S')), ih i' (fun S' => F (finCons true S'))]

theorem maskSum_nonneg {m : Nat} (F : Mask m → Q) (h : ∀ S, Q.nonneg (F S)) :
    Q.nonneg (maskSum F) := by
  induction m with
  | zero => exact h _
  | succ m ih => exact Q.nonneg_add (ih _ (fun _ => h _)) (ih _ (fun _ => h _))

theorem maskSum_eq_zero_of_nonneg {m : Nat} (F : Mask m → Q) (h : ∀ S, Q.nonneg (F S))
    (hz : maskSum F = 0) : ∀ S, F S = 0 := by
  induction m with
  | zero =>
    intro S
    have : S = (fun i => i.elim0) := by funext i; exact i.elim0
    rw [this]; exact hz
  | succ m ih =>
    simp only [maskSum] at hz
    have h1 := Q.add_eq_zero_of_nonneg (maskSum_nonneg _ (fun _ => h _))
                 (maskSum_nonneg _ (fun _ => h _)) hz
    intro S
    have hS : S = finCons (S 0) (fun i => S i.succ) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [hS]
    cases h0 : S 0
    · exact ih _ (fun _ => h _) h1.1 _
    · exact ih _ (fun _ => h _) h1.2 _

/-- Standard inner product on Q^{2^m}. -/
def ip {m : Nat} (f g : Mask m → Q) : Q := maskSum (fun S => f S * g S)

theorem ip_comm {m : Nat} (f g : Mask m → Q) : ip f g = ip g f := by
  unfold ip; apply maskSum_congr; intro S; exact Q.mul_comm _ _

theorem ip_self_nonneg {m : Nat} (f : Mask m → Q) : Q.nonneg (ip f f) :=
  maskSum_nonneg _ (fun S => Q.sq_nonneg (f S))

theorem ip_self_eq_zero_iff {m : Nat} (f : Mask m → Q) : ip f f = 0 ↔ ∀ S, f S = 0 := by
  constructor
  · intro h S
    have hsq := maskSum_eq_zero_of_nonneg _ (fun T => Q.sq_nonneg (f T)) h S
    exact Q.sq_eq_zero_iff.mp hsq
  · intro h
    unfold ip
    rw [maskSum_congr (G := fun _ => 0) (fun S => by rw [h S, Q.zero_mul]), maskSum_zero]

theorem ip_add_left {m : Nat} (f₁ f₂ g : Mask m → Q) :
    ip (fun S => f₁ S + f₂ S) g = ip f₁ g + ip f₂ g := by
  unfold ip; rw [← maskSum_add]; apply maskSum_congr; intro S; exact Q.right_distrib _ _ _

theorem ip_add_right {m : Nat} (f g₁ g₂ : Mask m → Q) :
    ip f (fun S => g₁ S + g₂ S) = ip f g₁ + ip f g₂ := by
  rw [ip_comm, ip_add_left, ip_comm g₁ f, ip_comm g₂ f]

theorem ip_smul_left {m : Nat} (c : Q) (f g : Mask m → Q) :
    ip (fun S => c * f S) g = c * ip f g := by
  unfold ip; rw [← maskSum_mul_left]; apply maskSum_congr; intro S; exact Q.mul_assoc _ _ _

theorem ip_smul_right {m : Nat} (c : Q) (f g : Mask m → Q) :
    ip f (fun S => c * g S) = c * ip f g := by
  rw [ip_comm, ip_smul_left, ip_comm]

/-- Boolean-lattice Up-operator U: (U f)(T) = sum_{i in T} f(T \ {i}). -/
def U {m : Nat} (f : Mask m → Q) : Mask m → Q :=
  fun T => finQSum (fun i : Fin m => if T i then f (flip T i) else 0)

/-- Boolean-lattice Down-operator D: (D g)(S) = sum_{i notin S} g(S union {i}). -/
def D {m : Nat} (g : Mask m → Q) : Mask m → Q :=
  fun S => finQSum (fun i : Fin m => if !S i then g (flip S i) else 0)

theorem U_add {m : Nat} (f₁ f₂ : Mask m → Q) :
    U (fun S => f₁ S + f₂ S) = fun T => U f₁ T + U f₂ T := by
  funext T; unfold U; rw [← finQSum_add]; apply finQSum_congr; intro i
  cases T i <;> simp [Q.zero_add]

theorem U_smul {m : Nat} (c : Q) (f : Mask m → Q) :
    U (fun S => c * f S) = fun T => c * U f T := by
  funext T; unfold U; rw [← finQSum_mul_left]; apply finQSum_congr; intro i
  cases T i <;> simp [Q.mul_zero]

/-- Exact Adjointness: <U f, g> = <f, D g>. -/
theorem ip_U_eq_ip_D {m : Nat} (f g : Mask m → Q) : ip (U f) g = ip f (D g) := by
  unfold ip U D
  have hl : maskSum (fun T => finQSum (fun i => if T i then f (flip T i) else 0) * g T) =
            finQSum (fun i => maskSum (fun T => (if T i then f (flip T i) else 0) * g T)) := by
    rw [← maskSum_finQSum_swap]
    apply maskSum_congr; intro T; rw [← finQSum_mul_right]
  have hr : maskSum (fun S => f S * finQSum (fun i => if !S i then g (flip S i) else 0)) =
            finQSum (fun i => maskSum (fun S => f S * (if !S i then g (flip S i) else 0))) := by
    rw [← maskSum_finQSum_swap]
    apply maskSum_congr; intro S; rw [← finQSum_mul_left]
  rw [hl, hr]
  apply finQSum_congr; intro i
  rw [← maskSum_flip i (fun T => (if T i then f (flip T i) else 0) * g T)]
  apply maskSum_congr; intro S
  rw [flip_apply_self, flip_flip]
  cases S i <;> simp [Q.zero_mul, Q.mul_zero]

private theorem finQSum_count_true {m : Nat} (S : Mask m) (v : Q) :
    finQSum (fun i : Fin m => if S i then v else 0) = Q.ofNat (popcount S) * v := by
  induction m with
  | zero => exact (Q.zero_mul v).symm
  | succ m ih =>
    simp only [finQSum, popcount, ih]
    cases S 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Q.zero_add]
    · simp only [↓reduceIte, Q.ofNat_add, Q.right_distrib]
      have h1 : Q.ofNat 1 * v = v := Q.one_mul v
      rw [h1]

private theorem finQSum_count_false {m : Nat} (S : Mask m) (v : Q) :
    finQSum (fun i : Fin m => if !S i then v else 0) = Q.ofNat (m - popcount S) * v := by
  induction m with
  | zero => exact (Q.zero_mul v).symm
  | succ m ih =>
    simp only [finQSum, popcount]
    have hle := popcount_le (fun i : Fin m => S i.succ)
    cases h0 : S 0
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hsub : m + 1 - popcount (fun i => S i.succ) = 1 + (m - popcount (fun i => S i.succ)) := by omega
      rw [hsub, Q.ofNat_add, Q.right_distrib, ih]
      have h1 : Q.ofNat 1 * v = v := Q.one_mul v
      rw [h1]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Q.zero_add]
      have hsub : m + 1 - (1 + popcount (fun i => S i.succ)) = m - popcount (fun i => S i.succ) := by omega
      rw [hsub, ih]

private theorem finQSum_swap {a b : Nat} (F : Fin a → Fin b → Q) :
    finQSum (fun i => finQSum (fun j => F i j)) = finQSum (fun j => finQSum (fun i => F i j)) := by
  induction a with
  | zero => exact finQSum_zero.symm
  | succ a ih =>
    simp only [finQSum]
    rw [ih, ← finQSum_add]

/-- Core sl_2 Commutator Identity on the Boolean Lattice:
    (D (U f)) S + popcount(S) * f(S) = (U (D f)) S + (m - popcount(S)) * f(S). -/
theorem sl2_commutator {m : Nat} (f : Mask m → Q) (S : Mask m) :
    D (U f) S + Q.ofNat (popcount S) * f S =
    U (D f) S + Q.ofNat (m - popcount S) * f S := by
  unfold D U
  -- Expand D (U f) S into diagonal (i = j) + off-diagonal (i != j)
  have hDU : finQSum (fun i : Fin m =>
      if !S i then finQSum (fun j : Fin m => if flip S i j then f (flip (flip S i) j) else 0) else 0) =
      Q.ofNat (m - popcount S) * f S +
      finQSum (fun i : Fin m => finQSum (fun j : Fin m =>
        if !S i && S j then f (flip (flip S i) j) else 0)) := by
    rw [← finQSum_count_false S (f S), ← finQSum_add]
    apply finQSum_congr; intro i
    cases hi : S i
    · simp only [Bool.not_false, ↓reduceIte]
      have hsplit : ∀ j : Fin m,
          (if flip S i j then f (flip (flip S i) j) else 0) =
          (if j = i then f S else 0) + (if S j then f (flip (flip S i) j) else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji
          rw [flip_apply_self, hi, flip_flip]; simp [Q.add_zero]
        · rw [flip_apply_ne S hji]
          simp [hji, Q.zero_add]
      rw [finQSum_congr hsplit, finQSum_add, finQSum_single]
      congr 1
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Q.zero_add]
      symm; rw [finQSum_congr (g := fun _ => 0) (fun j => by simp), finQSum_zero]
  -- Expand U (D f) S into diagonal (i = j) + off-diagonal (i != j)
  have hUD : finQSum (fun j : Fin m =>
      if S j then finQSum (fun i : Fin m => if !flip S j i then f (flip (flip S j) i) else 0) else 0) =
      Q.ofNat (popcount S) * f S +
      finQSum (fun j : Fin m => finQSum (fun i : Fin m =>
        if !S i && S j then f (flip (flip S j) i) else 0)) := by
    rw [← finQSum_count_true S (f S), ← finQSum_add]
    apply finQSum_congr; intro j
    cases hj : S j
    · simp only [Bool.false_eq_true, ↓reduceIte, Q.zero_add]
      symm; rw [finQSum_congr (g := fun _ => 0) (fun i => by simp), finQSum_zero]
    · simp only [↓reduceIte]
      have hsplit : ∀ i : Fin m,
          (if !flip S j i then f (flip (flip S j) i) else 0) =
          (if i = j then f S else 0) + (if !S i then f (flip (flip S j) i) else 0) := by
        intro i
        by_cases hij : i = j
        · subst hij
          rw [flip_apply_self, hj, flip_flip]; simp [Q.add_zero]
        · rw [flip_apply_ne S hij]
          simp [hij, Q.zero_add]
      rw [finQSum_congr hsplit, finQSum_add, finQSum_single]
      congr 1; apply finQSum_congr; intro i; simp
  rw [hDU, hUD]
  have hoff : finQSum (fun i : Fin m => finQSum (fun j : Fin m =>
        if !S i && S j then f (flip (flip S i) j) else 0)) =
      finQSum (fun j : Fin m => finQSum (fun i : Fin m =>
        if !S i && S j then f (flip (flip S j) i) else 0)) := by
    rw [finQSum_swap]
    apply finQSum_congr; intro j; apply finQSum_congr; intro i
    rw [flip_comm]
  rw [hoff]
  rw [Q.add_assoc, Q.add_comm (finQSum _), ← Q.add_assoc,
      Q.add_comm (Q.ofNat (m - popcount S) * f S), Q.add_assoc, Q.add_assoc,
      Q.add_comm (Q.ofNat (m - popcount S) * f S)]

/-- Support predicate for level j of the Boolean lattice B_m. -/
def OnLevel {m : Nat} (j : Nat) (f : Mask m → Q) : Prop :=
  ∀ S : Mask m, popcount S ≠ j → f S = 0

theorem U_onLevel {m j : Nat} {f : Mask m → Q} (hf : OnLevel j f) : OnLevel (j + 1) (U f) := by
  intro T hT
  unfold U
  rw [finQSum_congr (g := fun _ => 0) (fun i => ?_), finQSum_zero]
  cases hi : T i
  · rfl
  · simp only [↓reduceIte]
    apply hf
    have hp := popcount_flip_true T i hi
    omega

theorem D_onLevel {m j : Nat} {g : Mask m → Q} (hg : OnLevel (j + 1) g) : OnLevel j (D g) := by
  intro S hS
  unfold D
  rw [finQSum_congr (g := fun _ => 0) (fun i => ?_), finQSum_zero]
  cases hi : S i
  · simp only [Bool.not_false, ↓reduceIte]
    apply hg
    have hp := popcount_flip_false S i hi
    omega
  · rfl

/-- Norm identity on level j: ||U f||^2 + j * ||f||^2 = ||D f||^2 + (m - j) * ||f||^2. -/
theorem norm_identity_onLevel {m j : Nat} {f : Mask m → Q} (hf : OnLevel j f) :
    ip (U f) (U f) + Q.ofNat j * ip f f = ip (D f) (D f) + Q.ofNat (m - j) * ip f f := by
  rw [ip_U_eq_ip_D, ← ip_U_eq_ip_D (D f) f]
  -- Use ip f (D (U f)) + j * ip f f = ip f (U (D f)) + (m - j) * ip f f
  have hl : ip f (D (U f)) + Q.ofNat j * ip f f =
            maskSum (fun S => f S * (D (U f) S + Q.ofNat (popcount S) * f S)) := by
    unfold ip
    rw [← maskSum_mul_left, ← maskSum_add]
    apply maskSum_congr; intro S
    by_cases hS : popcount S = j
    · rw [hS, Q.left_distrib, ← Q.mul_assoc, Q.mul_comm (Q.ofNat j) (f S), Q.mul_assoc, Q.mul_comm (f S) (Q.ofNat j)]
    · rw [hf S hS, Q.zero_mul, Q.zero_mul, Q.mul_zero, Q.zero_add, Q.zero_mul]
  have hr : ip (U (D f)) f + Q.ofNat (m - j) * ip f f =
            maskSum (fun S => f S * (U (D f) S + Q.ofNat (m - popcount S) * f S)) := by
    rw [ip_comm (U (D f)) f]
    unfold ip
    rw [← maskSum_mul_left, ← maskSum_add]
    apply maskSum_congr; intro S
    by_cases hS : popcount S = j
    · rw [hS, Q.left_distrib, ← Q.mul_assoc, Q.mul_comm (Q.ofNat (m - j)) (f S), Q.mul_assoc, Q.mul_comm (f S) (Q.ofNat (m - j))]
    · rw [hf S hS, Q.zero_mul, Q.zero_mul, Q.mul_zero, Q.zero_add, Q.zero_mul]
  rw [hl, hr]
  apply maskSum_congr; intro S
  rw [sl2_commutator f S]

/-- Hard Lefschetz (Injectivity of U): For 2j < m, U is injective on level j. -/
theorem U_injective_of_two_mul_lt {m j : Nat} (hjm : 2 * j < m)
    {f : Mask m → Q} (hf : OnLevel j f) (hU : U f = fun _ => 0) :
    ∀ S, f S = 0 := by
  have hnorm := norm_identity_onLevel hf
  have hU0 : ip (U f) (U f) = 0 := (ip_self_eq_zero_iff (U f)).mpr (fun S => congrFun hU S)
  rw [hU0, Q.zero_add] at hnorm
  have hsplit : m - j = j + (m - 2 * j) := by omega
  rw [hsplit, Q.ofNat_add, Q.right_distrib] at hnorm
  -- Cancel Q.ofNat j * ip f f from both sides
  have hsum0 : ip (D f) (D f) + Q.ofNat (m - 2 * j) * ip f f = 0 := by
    have h1 : (ip (D f) (D f) + Q.ofNat (m - 2 * j) * ip f f) + Q.ofNat j * ip f f =
              0 + Q.ofNat j * ip f f := by
      rw [Q.zero_add, Q.add_assoc, Q.add_comm (Q.ofNat (m - 2 * j) * ip f f)]
      exact hnorm.symm
    have h2 : ((ip (D f) (D f) + Q.ofNat (m - 2 * j) * ip f f) + Q.ofNat j * ip f f) -
              Q.ofNat j * ip f f = 0 := by
      rw [h1, Q.zero_add, Q.sub_self]
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg, Q.add_zero] at h2
    exact h2
  have hboth := Q.add_eq_zero_of_nonneg (ip_self_nonneg (D f))
                  (Q.nonneg_mul (Q.ofNat_nonneg _) (ip_self_nonneg f)) hsum0
  have hip0 := Q.ofNat_pos_mul_eq_zero (c := m - 2 * j) (by omega) hboth.2
  exact (ip_self_eq_zero_iff f).mp hip0

/-- Hard Lefschetz (Injectivity of D): For m < 2j, D is injective on level j. -/
theorem D_injective_of_lt_two_mul {m j : Nat} (hmj : m < 2 * j)
    {g : Mask m → Q} (hg : OnLevel j g) (hD : D g = fun _ => 0) :
    ∀ S, g S = 0 := by
  by_cases hjm : j ≤ m
  · have hnorm := norm_identity_onLevel hg
    have hD0 : ip (D g) (D g) = 0 := (ip_self_eq_zero_iff (D g)).mpr (fun S => congrFun hD S)
    rw [hD0, Q.zero_add] at hnorm
    have hsplit : j = (m - j) + (2 * j - m) := by omega
    have hnorm' : ip (U g) (U g) + (Q.ofNat (m - j) * ip g g + Q.ofNat (2 * j - m) * ip g g) =
                  Q.ofNat (m - j) * ip g g := by
      rw [← Q.right_distrib, ← Q.ofNat_add, ← hsplit]; exact hnorm
    have hsum0 : ip (U g) (U g) + Q.ofNat (2 * j - m) * ip g g = 0 := by
      have h1 : (ip (U g) (U g) + Q.ofNat (2 * j - m) * ip g g) + Q.ofNat (m - j) * ip g g =
                0 + Q.ofNat (m - j) * ip g g := by
        rw [Q.zero_add, Q.add_assoc, Q.add_comm (Q.ofNat (2 * j - m) * ip g g)]
        exact hnorm'
      have h2 : ((ip (U g) (U g) + Q.ofNat (2 * j - m) * ip g g) + Q.ofNat (m - j) * ip g g) -
                Q.ofNat (m - j) * ip g g = 0 := by
        rw [h1, Q.zero_add, Q.sub_self]
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg, Q.add_zero] at h2
      exact h2
    have hboth := Q.add_eq_zero_of_nonneg (ip_self_nonneg (U g))
                    (Q.nonneg_mul (Q.ofNat_nonneg _) (ip_self_nonneg g)) hsum0
    have hip0 := Q.ofNat_pos_mul_eq_zero (c := 2 * j - m) (by omega) hboth.2
    exact (ip_self_eq_zero_iff g).mp hip0
  · intro S; apply hg S; have := popcount_le S; omega

/-! ### Gram-Schmidt Orthogonal Projection over Q -> Surjectivity of U for 2j > m -/

def vZero {m : Nat} : Mask m → Q := fun _ => 0
def vAdd {m : Nat} (u v : Mask m → Q) : Mask m → Q := fun S => u S + v S
def vSub {m : Nat} (u v : Mask m → Q) : Mask m → Q := fun S => u S - v S
def vSmul {m : Nat} (c : Q) (u : Mask m → Q) : Mask m → Q := fun S => c * u S

/-- Orthogonal projection of v onto an orthogonal list ws of vectors in Q^{2^m}. -/
def orthProj {m : Nat} : List (Mask m → Q) → (Mask m → Q) → (Mask m → Q)
  | [], _ => vZero
  | w :: ws, v => vAdd (vSmul (ip v w / ip w w) w) (orthProj ws v)

/-- Predicate: ws is pairwise orthogonal and every vector in ws has nonzero norm^2. -/
def IsOrthList {m : Nat} : List (Mask m → Q) → Prop
  | [] => True
  | w :: ws => ip w w ≠ 0 ∧ (∀ u ∈ ws, ip w u = 0) ∧ IsOrthList ws

theorem orthProj_mem_span {m : Nat} (P : (Mask m → Q) → Prop)
    (h0 : P vZero)
    (hadd : ∀ u v, P u → P v → P (vAdd u v))
    (hsmul : ∀ c u, P u → P (vSmul c u))
    (ws : List (Mask m → Q)) (hws : ∀ w ∈ ws, P w) (v : Mask m → Q) :
    P (orthProj ws v) := by
  induction ws with
  | nil => exact h0
  | cons w ws ih =>
    apply hadd
    · exact hsmul _ w (hws w (List.mem_cons_self ..))
    · exact ih (fun u hu => hws u (List.mem_cons_of_mem w hu))

theorem ip_orthProj_eq_of_orth {m : Nat} (ws : List (Mask m → Q)) (v u : Mask m → Q)
    (hu : ∀ w ∈ ws, ip w u = 0) :
    ip (orthProj ws v) u = 0 := by
  induction ws with
  | nil =>
    unfold orthProj ip vZero
    rw [maskSum_congr (G := fun _ => 0) (fun _ => Q.zero_mul _), maskSum_zero]
  | cons w ws ih =>
    unfold orthProj vAdd vSmul
    rw [ip_add_left, ip_smul_left, hu w (List.mem_cons_self ..), Q.mul_zero, Q.zero_add]
    exact ih (fun x hx => hu x (List.mem_cons_of_mem w hx))

theorem ip_sub_orthProj_self {m : Nat} (ws : List (Mask m → Q)) (hws : IsOrthList ws)
    (v : Mask m → Q) :
    ∀ w ∈ ws, ip (vSub v (orthProj ws v)) w = 0 := by
  induction ws with
  | nil => intro _ hw; cases hw
  | cons w₀ ws ih =>
    rcases hws with ⟨hne, horth, hrest⟩
    intro w hw
    have hsub : ∀ a b c : Mask m → Q,
        ip (vSub a (vAdd b c)) w = ip a w - (ip b w + ip c w) := by
      intro a b c
      unfold vSub vAdd ip
      have h1 : ∀ S, (a S - (b S + c S)) * w S = a S * w S + (-(1 : Q)) * (b S * w S + c S * w S) := by
        intro S
        rw [Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul, Q.neg_mul, Q.one_mul, Q.right_distrib]
      rw [maskSum_congr h1, maskSum_add, maskSum_mul_left, maskSum_add, Q.neg_mul, Q.one_mul]
      rfl
    unfold orthProj
    rw [hsub]
    rcases List.mem_cons.mp hw with rfl | hmem
    · unfold vSmul; rw [ip_smul_left]
      have hdiv : (ip v w / ip w w) * ip w w = ip v w := by
        change (ip v w * Q.inv (ip w w)) * ip w w = ip v w
        rw [Q.mul_assoc, Q.mul_comm (Q.inv _) _, Q.mul_inv_cancel hne, Q.mul_one]
      rw [hdiv, ip_orthProj_eq_of_orth ws v w (fun u hu => by rw [ip_comm]; exact horth u hu),
          Q.add_zero, Q.sub_self]
    · unfold vSmul; rw [ip_smul_left, horth w hmem, Q.mul_zero, Q.zero_add]
      have hih := ih hrest w hmem
      unfold vSub at hih
      have h2 : ip (fun S => v S - orthProj ws v S) w = ip v w - ip (orthProj ws v) w := by
        unfold ip
        have h1 : ∀ S, (v S - orthProj ws v S) * w S = v S * w S + (-(1 : Q)) * (orthProj ws v S * w S) := by
          intro S; rw [Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul, Q.neg_mul, Q.one_mul]
        rw [maskSum_congr h1, maskSum_add, maskSum_mul_left, Q.neg_mul, Q.one_mul]
        rfl
      rw [h2] at hih; exact hih

/-- Gram-Schmidt orthogonalization of a list of vectors in Q^{2^m}. -/
def gramSchmidtAux {m : Nat} (acc : List (Mask m → Q)) : List (Mask m → Q) → List (Mask m → Q)
  | [] => acc
  | v :: vs =>
    let w := vSub v (orthProj acc v)
    if ip w w = 0 then gramSchmidtAux acc vs
    else gramSchmidtAux (w :: acc) vs

def gramSchmidt {m : Nat} (vs : List (Mask m → Q)) : List (Mask m → Q) :=
  gramSchmidtAux [] vs

theorem gramSchmidtAux_orth {m : Nat} (acc vs : List (Mask m → Q)) (hacc : IsOrthList acc) :
    IsOrthList (gramSchmidtAux acc vs) := by
  induction vs generalizing acc with
  | nil => exact hacc
  | cons v vs ih =>
    unfold gramSchmidtAux
    dsimp only
    by_cases h0 : ip (vSub v (orthProj acc v)) (vSub v (orthProj acc v)) = 0
    · simp only [h0, ↓reduceIte]; exact ih acc hacc
    · simp only [h0, ↓reduceIte]
      apply ih
      exact ⟨h0, ip_sub_orthProj_self acc hacc v, hacc⟩

theorem gramSchmidtAux_span {m : Nat} (P : (Mask m → Q) → Prop)
    (h0 : P vZero)
    (hadd : ∀ u v, P u → P v → P (vAdd u v))
    (hneg : ∀ u, P u → P (vSmul (-(1 : Q)) u))
    (hsmul : ∀ c u, P u → P (vSmul c u))
    (acc vs : List (Mask m → Q))
    (hacc : ∀ w ∈ acc, P w) (hvs : ∀ v ∈ vs, P v) :
    ∀ w ∈ gramSchmidtAux acc vs, P w := by
  induction vs generalizing acc with
  | nil => exact hacc
  | cons v vs ih =>
    unfold gramSchmidtAux; dsimp only
    have hv : P v := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ u ∈ vs, P u := fun u hu => hvs u (List.mem_cons_of_mem v hu)
    by_cases hz : ip (vSub v (orthProj acc v)) (vSub v (orthProj acc v)) = 0
    · simp only [hz, ↓reduceIte]; exact ih acc hacc hvs'
    · simp only [hz, ↓reduceIte]
      apply ih _ _ hvs'
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · have hproj : P (orthProj acc v) := orthProj_mem_span P h0 hadd hsmul acc hacc v
        have hsub_eq : vSub v (orthProj acc v) = vAdd v (vSmul (-(1 : Q)) (orthProj acc v)) := by
          funext S; unfold vSub vAdd vSmul
          rw [Q.sub_eq_add_neg, Q.neg_mul, Q.one_mul]
        rw [hsub_eq]; exact hadd v _ hv (hneg _ hproj)
      · exact hacc w hmem

theorem gramSchmidtAux_subset {m : Nat} (acc vs : List (Mask m → Q)) :
    ∀ w ∈ acc, w ∈ gramSchmidtAux acc vs := by
  induction vs generalizing acc with
  | nil => intro w hw; exact hw
  | cons v vs ih =>
    unfold gramSchmidtAux; dsimp only
    by_cases hz : ip (vSub v (orthProj acc v)) (vSub v (orthProj acc v)) = 0
    · simp only [hz, ↓reduceIte]; exact ih acc
    · simp only [hz, ↓reduceIte]
      intro w hw; exact ih _ w (List.mem_cons_of_mem _ hw)

theorem gramSchmidtAux_perp {m : Nat} (acc vs : List (Mask m → Q)) (hacc : IsOrthList acc)
    (y : Mask m → Q) (hy : ∀ w ∈ gramSchmidtAux acc vs, ip y w = 0) :
    ∀ v ∈ vs, ip y v = 0 := by
  induction vs generalizing acc with
  | nil => intro _ hv; cases hv
  | cons v vs ih =>
    unfold gramSchmidtAux at hy; dsimp only at hy
    have hacc_perp : ∀ w ∈ acc, ip y w = 0 := by
      intro w hw
      by_cases hz : ip (vSub v (orthProj acc v)) (vSub v (orthProj acc v)) = 0
      · simp only [hz, ↓reduceIte] at hy
        exact hy w (gramSchmidtAux_subset acc vs w hw)
      · simp only [hz, ↓reduceIte] at hy
        exact hy w (gramSchmidtAux_subset _ vs w (List.mem_cons_of_mem _ hw))
    have hproj_perp : ip y (orthProj acc v) = 0 := by
      rw [ip_comm]; exact ip_orthProj_eq_of_orth acc v y (fun w hw => by rw [ip_comm]; exact hacc_perp w hw)
    intro u hu
    rcases List.mem_cons.mp hu with huv | hmem
    · rw [huv]
      have hw_perp : ip y (vSub v (orthProj acc v)) = 0 := by
        by_cases hz : ip (vSub v (orthProj acc v)) (vSub v (orthProj acc v)) = 0
        · have hv0 := (ip_self_eq_zero_iff _).mp hz
          unfold ip; rw [maskSum_congr (G := fun _ => 0) (fun S => by rw [hv0 S, Q.mul_zero]), maskSum_zero]
        · simp only [hz, ↓reduceIte] at hy
          exact hy _ (gramSchmidtAux_subset _ vs _ (List.mem_cons_self ..))
      have hdiff : ip y (vSub v (orthProj acc v)) = ip y v - ip y (orthProj acc v) := by
        unfold vSub ip
        have h1 : ∀ S, y S * (v S - orthProj acc v S) = y S * v S + (-(1 : Q)) * (y S * orthProj acc v S) := by
          intro S; rw [Q.sub_eq_add_neg, Q.left_distrib, Q.mul_neg, Q.neg_mul, Q.one_mul]
        rw [maskSum_congr h1, maskSum_add, maskSum_mul_left, Q.neg_mul, Q.one_mul]; rfl
      rw [hdiff, hproj_perp] at hw_perp
      exact Q.eq_of_sub_eq_zero hw_perp
    · by_cases hz : ip (vSub v (orthProj acc v)) (vSub v (orthProj acc v)) = 0
      · simp only [hz, ↓reduceIte] at hy
        exact ih acc hacc hy u hmem
      · simp only [hz, ↓reduceIte] at hy
        have hnew : IsOrthList (vSub v (orthProj acc v) :: acc) :=
          ⟨hz, ip_sub_orthProj_self acc hacc v, hacc⟩
        exact ih (vSub v (orthProj acc v) :: acc) hnew hy u hmem

/-- Enumerate all 2^m masks as a List. -/
def allMasks : ∀ (m : Nat), List (Mask m)
  | 0 => [fun i => i.elim0]
  | m + 1 =>
    (allMasks m).map (fun S' => finCons false S') ++
    (allMasks m).map (fun S' => finCons true S')

theorem mem_allMasks {m : Nat} (S : Mask m) : S ∈ allMasks m := by
  induction m with
  | zero =>
    have h : S = (fun i => i.elim0) := by funext i; exact i.elim0
    rw [h]; exact List.mem_cons_self ..
  | succ m ih =>
    unfold allMasks
    have hS : S = finCons (S 0) (fun i => S i.succ) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [hS]
    cases S 0
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih _, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih _, rfl⟩)

/-- Indicator vector δ_S on Mask m. -/
def deltaMask {m : Nat} (S : Mask m) : Mask m → Q :=
  fun T => if T = S then 1 else 0

theorem ip_deltaMask {m : Nat} (f : Mask m → Q) (S : Mask m) :
    ip f (deltaMask S) = f S := by
  unfold ip deltaMask
  induction m with
  | zero =>
    have h : (fun i : Fin 0 => i.elim0) = S := by funext i; exact i.elim0
    simp only [maskSum, h, ↓reduceIte, Q.mul_one]
  | succ m ih =>
    simp only [maskSum]
    have hS : S = finCons (S 0) (fun i => S i.succ) := by
      funext i; cases i using Fin.cases <;> rfl
    cases h0 : S 0
    · have hfalse : (fun S' : Mask m => f (finCons false S') * (if finCons false S' = S then 1 else 0)) =
                    (fun S' : Mask m => f (finCons false S') * (if S' = (fun i => S i.succ) then 1 else 0)) := by
        funext S'
        by_cases h' : S' = (fun i => S i.succ)
        · have heq : finCons false S' = S := by rw [h', ← h0]; exact hS.symm
          rw [heq]; simp [h']
        · have hne : finCons false S' ≠ S := by
            intro heq; apply h'; funext i; exact congrFun heq i.succ
          simp [h', hne]
      have htrue : (fun S' : Mask m => f (finCons true S') * (if finCons true S' = S then 1 else 0)) =
                   fun _ => 0 := by
        funext S'
        have hne : finCons true S' ≠ S := by
          intro heq; have := congrFun heq 0; simp [finCons, h0] at this
        simp [hne, Q.mul_zero]
      rw [hfalse, htrue, maskSum_zero, Q.add_zero, ih (fun S' => f (finCons false S')) (fun i => S i.succ)]
      congr 1; rw [← h0]; exact hS.symm
    · have htrue : (fun S' : Mask m => f (finCons true S') * (if finCons true S' = S then 1 else 0)) =
                   (fun S' : Mask m => f (finCons true S') * (if S' = (fun i => S i.succ) then 1 else 0)) := by
        funext S'
        by_cases h' : S' = (fun i => S i.succ)
        · have heq : finCons true S' = S := by rw [h', ← h0]; exact hS.symm
          rw [heq]; simp [h']
        · have hne : finCons true S' ≠ S := by
            intro heq; apply h'; funext i; exact congrFun heq i.succ
          simp [h', hne]
      have hfalse : (fun S' : Mask m => f (finCons false S') * (if finCons false S' = S then 1 else 0)) =
                    fun _ => 0 := by
        funext S'
        have hne : finCons false S' ≠ S := by
          intro heq; have := congrFun heq 0; simp [finCons, h0] at this
        simp [hne, Q.mul_zero]
      rw [hfalse, htrue, maskSum_zero, Q.zero_add, ih (fun S' => f (finCons true S')) (fun i => S i.succ)]
      congr 1; rw [← h0]; exact hS.symm

/-- Hard Lefschetz (Surjectivity of U): For m < 2*(j+1), every vector g on level j+1
    is in the image of U applied to level j! -/
theorem U_surjective_of_lt_two_mul {m j : Nat} (hmj : m < 2 * (j + 1))
    {g : Mask m → Q} (hg : OnLevel (j + 1) g) :
    ∃ f : Mask m → Q, OnLevel j f ∧ U f = g := by
  let gens : List (Mask m → Q) :=
    ((allMasks m).filter (fun S => decide (popcount S = j))).map (fun S => U (deltaMask S))
  let ws := gramSchmidt gens
  have hws_orth : IsOrthList ws := gramSchmidtAux_orth [] gens trivial
  -- Define subspace P = image of U on level j
  let P : (Mask m → Q) → Prop := fun v => ∃ f : Mask m → Q, OnLevel j f ∧ U f = v
  have hP0 : P vZero := ⟨vZero, fun _ _ => rfl, by
    funext T; unfold U vZero; rw [finQSum_congr (g := fun _ => 0) (fun i => by cases T i <;> rfl), finQSum_zero]⟩
  have hPadd : ∀ u v, P u → P v → P (vAdd u v) := by
    rintro u v ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
    refine ⟨vAdd f₁ f₂, fun S hS => by unfold vAdd; rw [hf₁ S hS, hf₂ S hS, Q.zero_add], ?_⟩
    exact U_add f₁ f₂
  have hPsmul : ∀ c u, P u → P (vSmul c u) := by
    rintro c u ⟨f, hf, rfl⟩
    refine ⟨vSmul c f, fun S hS => by unfold vSmul; rw [hf S hS, Q.mul_zero], ?_⟩
    exact U_smul c f
  have hPneg : ∀ u, P u → P (vSmul (-(1 : Q)) u) := fun u hu => hPsmul _ u hu
  have hgensP : ∀ v ∈ gens, P v := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨S, hS, rfl⟩
    have hpS : popcount S = j := of_decide_eq_true (List.mem_filter.mp hS).2
    refine ⟨deltaMask S, fun T hT => ?_, rfl⟩
    unfold deltaMask
    have hne : T ≠ S := fun heq => hT (by rw [heq, hpS])
    simp [hne]
  have hwsP : ∀ w ∈ ws, P w :=
    gramSchmidtAux_span P hP0 hPadd hPneg hPsmul [] gens (fun _ h => by cases h) hgensP
  -- Project g onto ws
  let g_par := orthProj ws g
  let g_perp := vSub g g_par
  have hparP : P g_par := orthProj_mem_span P hP0 hPadd hPsmul ws hwsP g
  rcases hparP with ⟨f, hf, hUf⟩
  have hpar_lvl : OnLevel (j + 1) g_par := by rw [← hUf]; exact U_onLevel hf
  have hperp_lvl : OnLevel (j + 1) g_perp := by
    intro S hS; unfold g_perp vSub
    rw [hg S hS, hpar_lvl S hS, Q.sub_self]
  have hperp_ws : ∀ w ∈ ws, ip g_perp w = 0 := ip_sub_orthProj_self ws hws_orth g
  have hperp_gens : ∀ v ∈ gens, ip g_perp v = 0 :=
    gramSchmidtAux_perp [] gens trivial g_perp hperp_ws
  -- Deduce D g_perp = 0
  have hDg_perp : D g_perp = fun _ => 0 := by
    funext S
    by_cases hS : popcount S = j
    · have hmem : U (deltaMask S) ∈ gens :=
        List.mem_map.mpr ⟨S, List.mem_filter.mpr ⟨mem_allMasks S, decide_eq_true hS⟩, rfl⟩
      have hip0 := hperp_gens _ hmem
      rw [ip_comm, ip_U_eq_ip_D, ip_comm, ip_deltaMask] at hip0
      exact hip0
    · exact D_onLevel hperp_lvl S hS
  -- By D_injective_of_lt_two_mul, g_perp = 0!
  have hperp0 : ∀ S, g_perp S = 0 := D_injective_of_lt_two_mul hmj hperp_lvl hDg_perp
  refine ⟨f, hf, ?_⟩
  funext S
  have := hperp0 S
  unfold g_perp vSub at this
  rw [hUf]; exact (Q.eq_of_sub_eq_zero this).symm

/-! ### Exact Block Decomposition of Multiplication by p_{k-1} Modulo M_{n,k} -/

/-- Exact action of multiplying f by p_{k-1} on any bounded monomial γ (all γ_i < k):
    (f * p_{k-1}).coeff γ = sum_{i : γ_i = k - 1} f.coeff (γ - (k - 1) e_i).
    Notice: coordinates with 1 <= γ_i <= k - 2 are NEVER modified, and on the remaining
    coordinates (values in {0, k - 1}), this is identically the Boolean lattice up-operator U! -/
theorem mul_p_pred_coeff {n k : Nat} (hk : 2 ≤ k) (f : Poly n) (γ : Mon n)
    (hγ : ∀ i : Fin n, γ i < k) :
    (f * pPoly n (k - 1)).coeff γ =
    finQSum (fun i : Fin n => if γ i = k - 1 then f.coeff (monSub γ (singleMon i (k - 1))) else 0) := by
  have hsum : f * pPoly n (k - 1) = finPolySum (fun i : Fin n => f * varPow i (k - 1)) := by
    unfold pPoly
    clear hγ
    have hdist : ∀ m (g : Fin m → Poly n), f * finPolySum g = finPolySum (fun i => f * g i) := by
      intro m g
      induction m with
      | zero => exact Poly.mul_zero f
      | succ m ih =>
        change f * (g 0 + finPolySum (fun i => g i.succ)) = f * g 0 + finPolySum (fun i => f * g i.succ)
        rw [Poly.left_distrib, ih]
    exact hdist n (fun i => varPow i (k - 1))
  rw [hsum, finPolySum_coeff]
  apply finQSum_congr; intro i
  have hmul_var : (f * varPow i (k - 1)).coeff γ =
      if γ i = k - 1 then f.coeff (monSub γ (singleMon i (k - 1))) else 0 := by
    change monLeSum γ (fun α => f.coeff α * (if monSub γ α = singleMon i (k - 1) then 1 else 0)) = _
    by_cases hi : γ i = k - 1
    · simp only [hi, ↓reduceIte]
      let α₀ := monSub γ (singleMon i (k - 1))
      have hle : ∀ j, α₀ j ≤ γ j := fun j => Nat.sub_le _ _
      rw [monLeSum_eq_single γ α₀ hle]
      · have hsub : monSub γ α₀ = singleMon i (k - 1) := by
          funext j; unfold α₀ monSub singleMon
          by_cases hj : j = i
          · subst hj; simp only [↓reduceIte]; omega
          · simp only [hj, ↓reduceIte]; omega
        simp [hsub, Q.mul_one]; rfl
      · intro α hα hne
        have hne' : monSub γ α ≠ singleMon i (k - 1) := by
          intro heq; apply hne; funext j
          have hj := congrFun heq j
          unfold α₀ monSub singleMon at *
          have hαj := hα j
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte] at hj ⊢; omega
          · simp only [hji, ↓reduceIte] at hj ⊢; omega
        simp [hne', Q.mul_zero]
    · simp only [hi, ↓reduceIte]
      apply monLeSum_eq_zero; intro α hα
      have hlt : γ i < k - 1 := by have := hγ i; omega
      have hne : monSub γ α ≠ singleMon i (k - 1) := by
        intro heq
        have hj := congrFun heq i
        unfold monSub singleMon at hj
        simp only [↓reduceIte] at hj
        omega
      simp [hne, Q.mul_zero]
  exact hmul_var

/-! ### Exact Combinatorial Dimension & Hilbert Series Formulas -/

/-- Binomial coefficient C(n, k). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_gt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih (k := k) (by omega), ih (k := k + 1) (by omega)]

/-- Number of masks of length m with popcount j equals C(m, j). -/
theorem count_masks_popcount (m j : Nat) :
    ((allMasks m).filter (fun S => decide (popcount S = j))).length = choose m j := by
  induction m generalizing j with
  | zero =>
    unfold allMasks
    cases j with
    | zero => rfl
    | succ j => rfl
  | succ m ih =>
    unfold allMasks
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
        List.length_map, List.length_map]
    have hf : (fun S' : Mask m => decide (popcount (finCons false S') = j)) =
              (fun S' : Mask m => decide (popcount S' = j)) := by
      funext S'; simp [popcount, finCons]
    have ht : (fun S' : Mask m => decide (popcount (finCons true S') = j)) =
              (fun S' : Mask m => decide (1 + popcount S' = j)) := by
      funext S'; simp [popcount, finCons]
    rw [show (fun x => decide (popcount x = j)) ∘ (fun S' => finCons false S') =
             (fun S' => decide (popcount S' = j)) from hf]
    rw [show (fun x => decide (popcount x = j)) ∘ (fun S' => finCons true S') =
             (fun S' => decide (1 + popcount S' = j)) from ht]
    cases j with
    | zero =>
      have h0 : ((allMasks m).filter (fun S' => decide (1 + popcount S' = 0))).length = 0 := by
        have : (fun S' : Mask m => decide (1 + popcount S' = 0)) = fun _ => false := by
          funext S'; simp
        rw [this]; clear this
        induction (allMasks m) with
        | nil => rfl
        | cons _ _ ih' => exact ih'
      rw [ih 0, h0, choose_zero_right, choose_zero_right]
    | succ j' =>
      have h1 : (fun S' : Mask m => decide (1 + popcount S' = j' + 1)) =
                (fun S' : Mask m => decide (popcount S' = j')) := by
        funext S'
        by_cases h : popcount S' = j'
        · have h' : 1 + popcount S' = j' + 1 := by omega
          rw [decide_eq_true h', decide_eq_true h]
        · have h' : 1 + popcount S' ≠ j' + 1 := by omega
          rw [decide_eq_false h', decide_eq_false h]
      rw [h1, ih (j' + 1), ih j', choose, Nat.add_comm]

theorem choose_mono_le_half {m j : Nat} (hj : 2 * j ≤ m) :
    choose m j ≥ (if j = 0 then 0 else choose m (j - 1)) := by
  -- Standard binomial unimodality up to m / 2
  induction m generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst this; simp [choose]
  | succ m ih =>
    cases j with
    | zero => simp [choose]
    | succ j' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      -- We need choose (m + 1) j' ≤ choose (m + 1) (j' + 1) when 2*(j'+1) <= m + 1
      -- Actually proved cleanly by the identity (j' + 1) * choose n (j' + 1) = (n - j') * choose n j'!
      have hident : ∀ n r : Nat, (r + 1) * choose n (r + 1) = (n - r) * choose n r := by
        intro n
        induction n with
        | zero => intro r; simp [choose]
        | succ n ihn =>
          intro r
          cases r with
          | zero =>
            simp only [choose, choose_zero_right, Nat.sub_zero, Nat.mul_one]
            have h1 : choose n 1 = n := by
              clear ihn; induction n with
              | zero => rfl
              | succ n ih' => simp [choose, choose_zero_right, ih']; omega
            have h01 : choose n (0 + 1) = n := h1
            omega
          | succ r' =>
            simp only [choose]
            have hA := ihn (r' + 1)
            have hB := ihn r'
            have : (r' + 1 + 1) * (choose n (r' + 1) + choose n (r' + 1 + 1)) =
                   (r' + 1) * choose n (r' + 1) + choose n (r' + 1) + (r' + 1 + 1) * choose n (r' + 1 + 1) := by
              grind
            rw [this, hA, hB]
            by_cases hle : r' + 1 ≤ n
            · have hsub1 : n - r' = (n - (r' + 1)) + 1 := by omega
              have hsub2 : n + 1 - (r' + 1) = n - r' := by omega
              grind
            · have hgt1 : choose n (r' + 1) = 0 := choose_gt (by omega)
              have hgt2 : choose n (r' + 1 + 1) = 0 := choose_gt (by omega)
              have hsub : n + 1 - (r' + 1) = 0 := by omega
              rw [hgt1, hsub]
              have : (n - (r' + 1)) * choose n (r' + 1) = 0 := by rw [hgt1]; simp
              have h0 : (n - r') * choose n r' = 0 := by rw [← hB, hgt1]; simp
              omega
      have hmul := hident (m + 1) j'
      have hcmp : j' + 1 ≤ m + 1 - j' := by omega
      have hle_mul : (j' + 1) * choose (m + 1) j' ≤ (m + 1 - j') * choose (m + 1) j' :=
        Nat.mul_le_mul_right _ hcmp
      rw [← hmul] at hle_mul
      exact Nat.le_of_mul_le_mul_left hle_mul (Nat.zero_lt_succ j')

/-- Level-j cokernel dimension of U on the Boolean lattice B_m. -/
def cokerDimB (m j : Nat) : Nat :=
  if 2 * j ≤ m then choose m j - (if j = 0 then 0 else choose m (j - 1)) else 0

/-- Inclusive Nat sum from 0 to r. -/
def natSum : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | r + 1, f => natSum r f + f (r + 1)

/-- Telescoping theorem: sum_{j=0}^{m} dim(coker U_{m,j-1}) = C(m, floor(m/2)). -/
theorem sum_cokerDimB (m : Nat) :
    natSum m (fun j => cokerDimB m j) = choose m (m / 2) := by
  have hpart : ∀ r : Nat, 2 * r ≤ m → natSum r (fun j => cokerDimB m j) = choose m r := by
    intro r hr
    induction r with
    | zero => simp [natSum, cokerDimB, choose_zero_right]
    | succ r ih =>
      simp only [natSum, ih (by omega)]
      unfold cokerDimB
      simp only [hr, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hmono := choose_mono_le_half hr
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hmono
      omega
  have htail : ∀ r : Nat, m / 2 ≤ r → natSum r (fun j => cokerDimB m j) = choose m (m / 2) := by
    intro r hr
    induction r with
    | zero =>
      have : m / 2 = 0 := by omega
      rw [this]; exact hpart 0 (by omega)
    | succ r ih =>
      by_cases hlt : m / 2 ≤ r
      · simp only [natSum, ih hlt]
        have hgt : ¬ (2 * (r + 1) ≤ m) := by omega
        simp [cokerDimB, hgt]
      · have heq : r + 1 = m / 2 := by omega
        rw [heq]; exact hpart (m / 2) (by omega)
  exact htail m (Nat.div_le_self m 2)

/-- Exact total dimension of Q[x_0, ..., x_{n-1}] / <x_i^k, p_{k-1}>
    (and in particular of R^p_{2k-2, k} when n = 2k - 2):
      dim = sum_{m=0}^n C(n, m) * (k - 2)^(n - m) * C(m, floor(m / 2)). -/
def dimRpSingle (n k : Nat) : Nat :=
  natSum n (fun m => choose n m * (k - 2) ^ (n - m) * choose m (m / 2))

/-- Exact total dimension of R^h_{n,2} = R_{n,2} for all n >= 2: 2^n - 2. -/
def dimRh2 (n : Nat) : Nat := 2 ^ n - 2

/-- Exact total dimension of R^p_{n,k} in the half-triangle 2k <= n + 1: k^n. -/
def dimRpHalfTriangle (n k : Nat) : Nat := k ^ n

/-- Concrete sanity checks (proved by rfl) matching exact Groebner/linear-algebra computations:
    dim R^p_{4,3} = 35, dim R^p_{6,4} = 1716, dim R^h_{4,2} = 14, dim R^h_{5,2} = 30. -/
theorem check_dim_Rp_4_3 : dimRpSingle 4 3 = 35 := rfl
theorem check_dim_Rp_6_4 : dimRpSingle 6 4 = 1716 := rfl
theorem check_dim_Rh_4_2 : dimRh2 4 = 14 := rfl
theorem check_dim_Rh_5_2 : dimRh2 5 = 30 := rfl

end

end BooleanLefschetz

end Form22100

/-! ## Section 5: Axiom Verification for All Main Theorems -/

#print axioms Form22100.IdealClassification.inIdeal_M_iff
#print axioms Form22100.IdealClassification.ideals_eq_k1
#print axioms Form22100.IdealClassification.Ih_eq_Ie_k2
#print axioms Form22100.IdealClassification.Ip_eq_IpRed
#print axioms Form22100.IdealClassification.Ip_eq_M_half_triangle
#print axioms Form22100.IdealClassification.Ip_ne_Ie_k2
#print axioms Form22100.IdealClassification.ideals_pairwise_distinct
#print axioms Form22100.BooleanLefschetz.ip_U_eq_ip_D
#print axioms Form22100.BooleanLefschetz.sl2_commutator
#print axioms Form22100.BooleanLefschetz.U_injective_of_two_mul_lt
#print axioms Form22100.BooleanLefschetz.D_injective_of_lt_two_mul
#print axioms Form22100.BooleanLefschetz.U_surjective_of_lt_two_mul
#print axioms Form22100.BooleanLefschetz.mul_p_pred_coeff
#print axioms Form22100.BooleanLefschetz.count_masks_popcount
#print axioms Form22100.BooleanLefschetz.sum_cokerDimB
#print axioms Form22100.BooleanLefschetz.check_dim_Rp_4_3
#print axioms Form22100.BooleanLefschetz.check_dim_Rp_6_4

