/-
  EvolutionReductionModP.lean
  Complete standalone pure Lean 4 (v4.36.0, Init-only) resolution of Question 45 (q:reduction)
  from I. Kaygorodov, C. Martin Gonzalez, and A. Viruel,
  "Evolution algebras: a survey of results and a list of open problems", arXiv:2610.22248.
-/

namespace EvolutionReductionModP

/-! ### Section 1: Primes, Divisibility, and Euclid's Lemma -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem isPrime_ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := by
  have := hp.1; omega

theorem isPrime_ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by
  have := hp.1; omega

/-- Extended GCD identity in `Int` via `Nat.gcd` induction. -/
theorem bezout_nat (a b : Nat) : ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    refine ⟨0, 1, ?_⟩
    simp [Nat.gcd_zero_left]
  | H1 a b ha ih =>
    rcases ih with ⟨x, y, hxy⟩
    have hdiv : (b : Int) = (a : Int) * ((b / a : Nat) : Int) + ((b % a : Nat) : Int) := by
      have h := Nat.div_add_mod b a
      omega
    refine ⟨y - x * ((b / a : Nat) : Int), x, ?_⟩
    have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
    rw [hgcd, ← hxy]
    grind

theorem IsPrime.gcd_eq_one_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hdvd with h1 | h2
  · exact h1
  · exfalso
    apply hnd
    rw [← h2]
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd : Nat.gcd p a = 1 := hp.gcd_eq_one_of_not_dvd ha
    rcases bezout_nat p a with ⟨x, y, hxy⟩
    rw [hgcd] at hxy
    rcases h with ⟨k, hk⟩
    have hk' : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by exact_mod_cast hk
    have hb : (b : Int) = (p : Int) * ((b : Int) * x + (k : Int) * y) := by grind
    have hdvdInt : (p : Int) ∣ (b : Int) := ⟨(b : Int) * x + (k : Int) * y, hb⟩
    exact Int.ofNat_dvd.mp hdvdInt

theorem IsPrime.dvd_mul_int {p : Nat} {a b : Int} (hp : IsPrime p) (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases hp.dvd_mul_nat hnat with ha | hb
  · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hb)

theorem IsPrime.dvd_pow_nat {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at h
    exact absurd h (isPrime_ne_one hp)
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul_nat h with h1 | h2
    · exact ih h1
    · exact h2

/-! ### Section 2: p-adic Valuation on `Nat` and `Int` -/

def vpNat (p : Nat) (n : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < n ∧ p ∣ n then
    1 + vpNat p (n / p)
  else
    0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 (by omega)

theorem vpNat_eq_zero_of_not_dvd {p n : Nat} (hnd : ¬ p ∣ n) : vpNat p n = 0 := by
  rw [vpNat]; simp [hnd]

theorem vpNat_zero (p : Nat) : vpNat p 0 = 0 := by
  rw [vpNat]; simp

theorem vpNat_one (p : Nat) : vpNat p 1 = 0 := by
  rw [vpNat]
  split
  · rename_i h
    have : p = 1 := Nat.dvd_one.mp h.2.2
    omega
  · rfl

theorem vpNat_step {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) (hdvd : p ∣ n) :
    vpNat p n = 1 + vpNat p (n / p) := by
  rw [vpNat]
  simp [hp, hn, hdvd]

theorem vpNat_mul_self {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    vpNat p (p * n) = 1 + vpNat p n := by
  have hpos : 0 < p * n := Nat.mul_pos (by omega) hn
  have hdvd : p ∣ p * n := Nat.dvd_mul_right p n
  rw [vpNat_step hp hpos hdvd, Nat.mul_div_cancel_left n (by omega)]

theorem vpNat_self {p : Nat} (hp : 2 ≤ p) : vpNat p p = 1 := by
  have h := vpNat_mul_self hp (n := 1) (by omega)
  rw [Nat.mul_one, vpNat_one] at h
  exact h

theorem vpNat_pow_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) : p ^ vpNat p n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hdvd : p ∣ n
    · rw [vpNat_step hp hn hdvd, Nat.pow_add, Nat.pow_one]
      rcases hdvd with ⟨m, rfl⟩
      have hm_pos : 0 < m := by
        cases m with
        | zero => simp at hn
        | succ _ => exact Nat.succ_pos _
      have hm_lt : m < p * m := by
        calc m = 1 * m := (Nat.one_mul m).symm
          _ < p * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
      rw [Nat.mul_div_cancel_left m (by omega)]
      exact Nat.mul_dvd_mul_left p (ih m hm_lt hm_pos)
    · rw [vpNat_eq_zero_of_not_dvd hdvd, Nat.pow_zero]
      exact Nat.one_dvd n

theorem vpNat_not_dvd_quot {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    ¬ p ∣ (n / p ^ vpNat p n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hdvd : p ∣ n
    · rw [vpNat_step hp hn hdvd, Nat.pow_add, Nat.pow_one]
      rcases hdvd with ⟨m, rfl⟩
      have hm_pos : 0 < m := by
        cases m with
        | zero => simp at hn
        | succ _ => exact Nat.succ_pos _
      have hm_lt : m < p * m := by
        calc m = 1 * m := (Nat.one_mul m).symm
          _ < p * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
      rw [Nat.mul_div_cancel_left m (by omega)]
      rw [Nat.mul_div_mul_left m (p ^ vpNat p m) (by omega)]
      exact ih m hm_lt hm_pos
    · rw [vpNat_eq_zero_of_not_dvd hdvd, Nat.pow_zero, Nat.div_one]
      exact hdvd

theorem vpNat_pow_mul_not_dvd {p k m : Nat} (hp : 2 ≤ p) (hm : 0 < m) (hnd : ¬ p ∣ m) :
    vpNat p (p ^ k * m) = k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact vpNat_eq_zero_of_not_dvd hnd
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
    rw [vpNat_mul_self hp (Nat.mul_pos (Nat.pow_pos (by omega)) hm), ih]
    omega

theorem vpNat_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    vpNat p (a * b) = vpNat p a + vpNat p b := by
  have hp2 : 2 ≤ p := hp.1
  have hpa := vpNat_pow_dvd hp2 ha
  have hpb := vpNat_pow_dvd hp2 hb
  let va := vpNat p a
  let vb := vpNat p b
  let a' := a / p ^ va
  let b' := b / p ^ vb
  have ha_eq : a = p ^ va * a' := (Nat.mul_div_cancel' hpa).symm
  have hb_eq : b = p ^ vb * b' := (Nat.mul_div_cancel' hpb).symm
  have ha'_nd : ¬ p ∣ a' := vpNat_not_dvd_quot hp2 ha
  have hb'_nd : ¬ p ∣ b' := vpNat_not_dvd_quot hp2 hb
  have hab'_nd : ¬ p ∣ (a' * b') := by
    intro h
    rcases hp.dvd_mul_nat h with h1 | h2
    · exact ha'_nd h1
    · exact hb'_nd h2
  have ha'_pos : 0 < a' := by
    cases h : a' with
    | zero => rw [h, Nat.mul_zero] at ha_eq; omega
    | succ _ => exact Nat.succ_pos _
  have hb'_pos : 0 < b' := by
    cases h : b' with
    | zero => rw [h, Nat.mul_zero] at hb_eq; omega
    | succ _ => exact Nat.succ_pos _
  have hprod : a * b = p ^ (va + vb) * (a' * b') := by
    rw [ha_eq, hb_eq, Nat.pow_add]; grind
  rw [hprod]
  exact vpNat_pow_mul_not_dvd hp2 (Nat.mul_pos ha'_pos hb'_pos) hab'_nd

theorem vpNat_pow {p a k : Nat} (hp : IsPrime p) (ha : 0 < a) :
    vpNat p (a ^ k) = k * vpNat p a := by
  induction k with
  | zero => simp [vpNat_one]
  | succ k ih =>
    rw [Nat.pow_succ, vpNat_mul hp (Nat.pow_pos ha) ha, ih, Nat.succ_mul]

theorem vpNat_pow_self {p k : Nat} (hp : IsPrime p) :
    vpNat p (p ^ k) = k := by
  rw [vpNat_pow hp (isPrime_pos hp), vpNat_self hp.1, Nat.mul_one]

theorem vpNat_ge_of_pow_dvd {p n k : Nat} (hp : IsPrime p) (hn : 0 < n) (h : p ^ k ∣ n) :
    k ≤ vpNat p n := by
  rcases h with ⟨m, rfl⟩
  have hm : 0 < m := by
    cases m with
    | zero => simp at hn
    | succ _ => exact Nat.succ_pos _
  rw [vpNat_mul hp (Nat.pow_pos (isPrime_pos hp)) hm, vpNat_pow_self hp]
  omega

theorem pow_dvd_iff_le_vpNat {p n k : Nat} (hp : IsPrime p) (hn : 0 < n) :
    p ^ k ∣ n ↔ k ≤ vpNat p n := by
  constructor
  · exact vpNat_ge_of_pow_dvd hp hn
  · intro hk
    have h1 : p ^ k ∣ p ^ vpNat p n := Nat.pow_dvd_pow p hk
    exact Nat.dvd_trans h1 (vpNat_pow_dvd hp.1 hn)

/-- `vpInt p a` for `a : Int`. -/
def vpInt (p : Nat) (a : Int) : Nat := vpNat p a.natAbs

theorem vpInt_mul {p : Nat} {a b : Int} (hp : IsPrime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    vpInt p (a * b) = vpInt p a + vpInt p b := by
  unfold vpInt
  rw [Int.natAbs_mul]
  exact vpNat_mul hp (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hb)

theorem vpInt_neg (p : Nat) (a : Int) : vpInt p (-a) = vpInt p a := by
  unfold vpInt; rw [Int.natAbs_neg]

theorem vpInt_add_ge {p : Nat} {a b : Int} (hp : IsPrime p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    Nat.min (vpInt p a) (vpInt p b) ≤ vpInt p (a + b) := by
  let m := Nat.min (vpInt p a) (vpInt p b)
  have hma : m ≤ vpInt p a := Nat.min_le_left _ _
  have hmb : m ≤ vpInt p b := Nat.min_le_right _ _
  have hda : p ^ m ∣ a.natAbs := (pow_dvd_iff_le_vpNat hp (Int.natAbs_pos.mpr ha)).mpr hma
  have hdb : p ^ m ∣ b.natAbs := (pow_dvd_iff_le_vpNat hp (Int.natAbs_pos.mpr hb)).mpr hmb
  have hda' : ((p ^ m : Nat) : Int) ∣ a := Int.ofNat_dvd_left.mpr hda
  have hdb' : ((p ^ m : Nat) : Int) ∣ b := Int.ofNat_dvd_left.mpr hdb
  have hdab' : ((p ^ m : Nat) : Int) ∣ (a + b) := Int.dvd_add hda' hdb'
  have hdab : p ^ m ∣ (a + b).natAbs := Int.ofNat_dvd_left.mp hdab'
  exact (pow_dvd_iff_le_vpNat hp (Int.natAbs_pos.mpr hab)).mp hdab

/-! ### Section 3: Exact Rational Field `RatQ` -/

structure RatRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def RatRel (x y : RatRaw) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

theorem ratRel_refl (x : RatRaw) : RatRel x x := rfl
theorem ratRel_symm {x y : RatRaw} (h : RatRel x y) : RatRel y x := h.symm
theorem ratRel_trans {x y z : RatRaw} (h1 : RatRel x y) (h2 : RatRel y z) : RatRel x z := by
  unfold RatRel at *
  have hy : (y.den : Int) ≠ 0 := by have := y.den_pos; omega
  have hmul : (x.num * (z.den : Int)) * (y.den : Int) = (z.num * (x.den : Int)) * (y.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hy hmul

instance ratSetoid : Setoid RatRaw where
  r := RatRel
  iseqv := ⟨ratRel_refl, ratRel_symm, ratRel_trans⟩

abbrev RatQ : Type := Quotient ratSetoid

namespace RatQ

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩
def ofInt (n : Int) : RatQ := mk n 1 (by omega)
def ofNat (n : Nat) : RatQ := ofInt (n : Int)

instance : Zero RatQ := ⟨ofInt 0⟩
instance : One RatQ := ⟨ofInt 1⟩
instance : OfNat RatQ n := ⟨ofNat n⟩

theorem sound {x y : RatRaw} (h : RatRel x y) : Quotient.mk ratSetoid x = Quotient.mk ratSetoid y :=
  Quotient.sound h

theorem exact {x y : RatRaw} (h : Quotient.mk ratSetoid x = Quotient.mk ratSetoid y) : RatRel x y :=
  Quotient.exact h

def addRaw (x y : RatRaw) : RatRaw :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def negRaw (x : RatRaw) : RatRaw := ⟨-x.num, x.den, x.den_pos⟩

def mulRaw (x y : RatRaw) : RatRaw :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def invRaw (x : RatRaw) : RatRaw :=
  if h : x.num = 0 then ⟨0, 1, by omega⟩
  else if x.num > 0 then ⟨(x.den : Int), x.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨-(x.den : Int), x.num.natAbs, Int.natAbs_pos.mpr h⟩

theorem addRaw_congr {x1 x2 y1 y2 : RatRaw} (hx : RatRel x1 x2) (hy : RatRel y1 y2) :
    RatRel (addRaw x1 y1) (addRaw x2 y2) := by
  unfold RatRel addRaw at *
  simp only [Int.natCast_mul]
  grind

theorem negRaw_congr {x1 x2 : RatRaw} (hx : RatRel x1 x2) :
    RatRel (negRaw x1) (negRaw x2) := by
  unfold RatRel negRaw at *; grind

theorem mulRaw_congr {x1 x2 y1 y2 : RatRaw} (hx : RatRel x1 x2) (hy : RatRel y1 y2) :
    RatRel (mulRaw x1 y1) (mulRaw x2 y2) := by
  unfold RatRel mulRaw at *
  simp only [Int.natCast_mul]; grind

theorem invRaw_congr {x1 x2 : RatRaw} (hx : RatRel x1 x2) :
    RatRel (invRaw x1) (invRaw x2) := by
  unfold RatRel invRaw at *
  have hd1 : (0 : Int) < x1.den := by have := x1.den_pos; omega
  have hd2 : (0 : Int) < x2.den := by have := x2.den_pos; omega
  by_cases h1 : x1.num = 0
  · have h2 : x2.num = 0 := by
      rw [h1, Int.zero_mul] at hx
      rcases Int.mul_eq_zero.mp hx.symm with h | h
      · exact h
      · omega
    simp [h1, h2]
  · have h2 : x2.num ≠ 0 := by
      intro hz
      rw [hz, Int.zero_mul] at hx
      rcases Int.mul_eq_zero.mp hx with h | h
      · exact h1 h
      · omega
    simp only [h1, h2, dite_false]
    by_cases hp1 : x1.num > 0
    · have hp2 : x2.num > 0 := by
        have hpos : x1.num * (x2.den : Int) > 0 := Int.mul_pos hp1 hd2
        rw [hx] at hpos
        exact Classical.byContradiction fun hle => by
          have hneg : x2.num * (x1.den : Int) ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      simp only [hp1, hp2, ite_true]
      have ha1 : (x1.num.natAbs : Int) = x1.num := by omega
      have ha2 : (x2.num.natAbs : Int) = x2.num := by omega
      rw [ha1, ha2]; grind
    · have hp2 : ¬ x2.num > 0 := by
        intro hgt
        have hpos : x2.num * (x1.den : Int) > 0 := Int.mul_pos hgt hd1
        rw [← hx] at hpos
        have hneg : x1.num * (x2.den : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      simp only [hp1, hp2, ite_false]
      have ha1 : (x1.num.natAbs : Int) = -x1.num := by omega
      have ha2 : (x2.num.natAbs : Int) = -x2.num := by omega
      rw [ha1, ha2]; grind

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun x y => Quotient.mk ratSetoid (addRaw x y))
    (fun _ _ _ _ hx hy => sound (addRaw_congr hx hy))

def neg : RatQ → RatQ :=
  Quotient.lift (fun x => Quotient.mk ratSetoid (negRaw x))
    (fun _ _ h => sound (negRaw_congr h))

def sub (x y : RatQ) : RatQ := add x (neg y)

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun x y => Quotient.mk ratSetoid (mulRaw x y))
    (fun _ _ _ _ hx hy => sound (mulRaw_congr hx hy))

def inv : RatQ → RatQ :=
  Quotient.lift (fun x => Quotient.mk ratSetoid (invRaw x))
    (fun _ _ h => sound (invRaw_congr h))

instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨fun x y => mul x (inv y)⟩

theorem add_comm (x y : RatQ) : x + y = y + x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply sound; unfold RatRel addRaw; simp only [Int.natCast_mul]; grind

theorem add_assoc (x y z : RatQ) : (x + y) + z = x + (y + z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply sound; unfold RatRel addRaw; simp only [Int.natCast_mul]; grind

theorem zero_add (x : RatQ) : 0 + x = x := by
  induction x using Quotient.ind with | _ a =>
  apply sound; unfold RatRel addRaw; simp

theorem add_zero (x : RatQ) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : RatQ) : x + (-x) = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply sound; unfold RatRel addRaw negRaw; simp; grind

theorem sub_eq_add_neg (x y : RatQ) : x - y = x + (-y) := rfl

theorem mul_comm (x y : RatQ) : x * y = y * x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply sound; unfold RatRel mulRaw; simp only [Int.natCast_mul]; grind

theorem mul_assoc (x y z : RatQ) : (x * y) * z = x * (y * z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply sound; unfold RatRel mulRaw; simp only [Int.natCast_mul]; grind

theorem one_mul (x : RatQ) : 1 * x = x := by
  induction x using Quotient.ind with | _ a =>
  apply sound; unfold RatRel mulRaw; simp

theorem mul_one (x : RatQ) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : RatQ) : 0 * x = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply sound; unfold RatRel mulRaw; simp

theorem mul_zero (x : RatQ) : x * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (x y z : RatQ) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply sound; unfold RatRel addRaw mulRaw; simp only [Int.natCast_mul]; grind

theorem right_distrib (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem eq_zero_iff (a : RatRaw) : (Quotient.mk ratSetoid a : RatQ) = 0 ↔ a.num = 0 := by
  constructor
  · intro h
    have hr := exact h
    unfold RatRel at hr; simp at hr; exact hr
  · intro h
    change Quotient.mk ratSetoid a = Quotient.mk ratSetoid ⟨0, 1, by omega⟩
    apply sound; unfold RatRel; simp [h]

theorem mul_inv_cancel {x : RatQ} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quotient.ind with | _ a =>
  have ha : a.num ≠ 0 := fun hz => hx ((eq_zero_iff a).mpr hz)
  apply sound
  unfold RatRel mulRaw invRaw
  simp only [ha, dite_false]
  by_cases hp : a.num > 0
  · simp only [hp, ite_true, Int.natCast_mul]
    have hna : (a.num.natAbs : Int) = a.num := by omega
    rw [hna]; grind
  · simp only [hp, ite_false, Int.natCast_mul]
    have hna : (a.num.natAbs : Int) = -a.num := by omega
    rw [hna]; grind

theorem inv_mul_cancel {x : RatQ} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem mul_eq_zero {x y : RatQ} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  change Quotient.mk ratSetoid (mulRaw a b) = 0 ↔
    Quotient.mk ratSetoid a = 0 ∨ Quotient.mk ratSetoid b = 0
  rw [eq_zero_iff, eq_zero_iff, eq_zero_iff]
  exact Int.mul_eq_zero

theorem mul_ne_zero {x y : RatQ} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h; rcases mul_eq_zero.mp h with h1 | h2
  · exact hx h1
  · exact hy h2

theorem inv_ne_zero {x : RatQ} (hx : x ≠ 0) : inv x ≠ 0 := by
  intro h
  have h1 := mul_inv_cancel hx
  rw [h, mul_zero] at h1
  have h01 : (0 : RatQ) ≠ 1 := by
    intro heq
    have := exact heq
    unfold RatRel at this; simp at this
  exact h01 h1

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  change Quotient.mk ratSetoid ⟨a + b, 1, _⟩ = Quotient.mk ratSetoid (addRaw ⟨a, 1, _⟩ ⟨b, 1, _⟩)
  apply sound; unfold RatRel addRaw; simp

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  change Quotient.mk ratSetoid ⟨a * b, 1, _⟩ = Quotient.mk ratSetoid (mulRaw ⟨a, 1, _⟩ ⟨b, 1, _⟩)
  apply sound; unfold RatRel mulRaw; simp

theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by
  change Quotient.mk ratSetoid ⟨-a, 1, _⟩ = Quotient.mk ratSetoid (negRaw ⟨a, 1, _⟩)
  apply sound; unfold RatRel negRaw; simp

theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := by
  have hr := exact h; unfold RatRel at hr; simp at hr; exact hr

/-- Order on `RatQ` -/
def leRaw (x y : RatRaw) : Prop := x.num * (y.den : Int) ≤ y.num * (x.den : Int)

theorem leRaw_congr {x1 x2 y1 y2 : RatRaw} (hx : RatRel x1 x2) (hy : RatRel y1 y2) :
    leRaw x1 y1 ↔ leRaw x2 y2 := by
  unfold leRaw RatRel at *
  have hd1 : (0 : Int) < x1.den := by have := x1.den_pos; omega
  have hd2 : (0 : Int) < x2.den := by have := x2.den_pos; omega
  have he1 : (0 : Int) < y1.den := by have := y1.den_pos; omega
  have he2 : (0 : Int) < y2.den := by have := y2.den_pos; omega
  constructor
  · intro h
    have hmul : (x1.num * y1.den) * (x2.den * y2.den) ≤ (y1.num * x1.den) * (x2.den * y2.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd2 he2))
    have hmul2 : (x2.num * y2.den) * (x1.den * y1.den) ≤ (y2.num * x2.den) * (x1.den * y1.den) := by
      have eqL : (x2.num * y2.den) * (x1.den * y1.den) = (x1.num * y1.den) * (x2.den * y2.den) := by grind
      have eqR : (y2.num * x2.den) * (x1.den * y1.den) = (y1.num * x1.den) * (x2.den * y2.den) := by grind
      omega
    exact Int.le_of_mul_le_mul_right hmul2 (Int.mul_pos hd1 he1)
  · intro h
    have hmul : (x2.num * y2.den) * (x1.den * y1.den) ≤ (y2.num * x2.den) * (x1.den * y1.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd1 he1))
    have hmul2 : (x1.num * y1.den) * (x2.den * y2.den) ≤ (y1.num * x1.den) * (x2.den * y2.den) := by
      have eqL : (x1.num * y1.den) * (x2.den * y2.den) = (x2.num * y2.den) * (x1.den * y1.den) := by grind
      have eqR : (y1.num * x1.den) * (x2.den * y2.den) = (y2.num * x2.den) * (x1.den * y1.den) := by grind
      omega
    exact Int.le_of_mul_le_mul_right hmul2 (Int.mul_pos hd2 he2)

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂ leRaw (fun _ _ _ _ hx hy => propext (leRaw_congr hx hy))

def lt (x y : RatQ) : Prop := le x y ∧ x ≠ y

instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

theorem le_refl (x : RatQ) : x ≤ x := by
  induction x using Quotient.ind with | _ a => exact Int.le_refl _

theorem le_antisymm {x y : RatQ} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  change leRaw a b at h1; change leRaw b a at h2
  apply sound; unfold leRaw RatRel at *; omega

theorem le_total (x y : RatQ) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  change leRaw a b ∨ leRaw b a; unfold leRaw; omega

theorem le_trans {x y z : RatQ} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  change leRaw a b at h1; change leRaw b c at h2; change leRaw a c
  unfold leRaw at *
  have hb : (0 : Int) < b.den := by have := b.den_pos; omega
  have h1' : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by have := c.den_pos; omega)
  have h2' : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by have := a.den_pos; omega)
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    have e1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by grind
    have e2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by grind
    have e3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by grind
    omega
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_iff_not_le {x y : RatQ} : x < y ↔ ¬ (y ≤ x) := by
  constructor
  · intro ⟨hle, hne⟩ hyx
    exact hne (le_antisymm hle hyx)
  · intro hnot
    rcases le_total x y with h | h
    · refine ⟨h, fun heq => hnot (heq ▸ le_refl x)⟩
    · exact absurd h hnot

theorem sq_pos {x : RatQ} (hx : x ≠ 0) : (0 : RatQ) < x * x := by
  induction x using Quotient.ind with | _ a =>
  have ha : a.num ≠ 0 := fun hz => hx ((eq_zero_iff a).mpr hz)
  rw [lt_iff_not_le]
  intro hle
  change leRaw (mulRaw a a) ⟨0, 1, by omega⟩ at hle
  unfold leRaw mulRaw at hle
  simp at hle
  have hsq : a.num * a.num > 0 := by
    by_cases hp : a.num > 0
    · exact Int.mul_pos hp hp
    · have hn : -a.num > 0 := by omega
      have : a.num * a.num = (-a.num) * (-a.num) := by grind
      rw [this]; exact Int.mul_pos hn hn
  omega

theorem lt_sq_of_one_lt {x : RatQ} (hx : (1 : RatQ) < x) : x < x * x := by
  induction x using Quotient.ind with | _ a =>
  rw [lt_iff_not_le] at hx ⊢
  intro hle
  apply hx
  change leRaw a ⟨1, 1, by omega⟩
  change leRaw (mulRaw a a) a at hle
  unfold leRaw at hle ⊢
  unfold mulRaw at hle
  simp only [Int.natCast_mul, Int.one_mul] at hle ⊢
  have hd : (0 : Int) < a.den := by have := a.den_pos; omega
  exact Classical.byContradiction fun hgt => by
    have hgt' : (a.den : Int) < a.num := by omega
    have hpos : (0 : Int) < a.num := by omega
    have h1 : (a.num * a.den) < a.num * a.num := by
      have : 0 < a.num * (a.num - a.den) := Int.mul_pos hpos (by omega)
      grind
    have h2 : (a.num * a.den) * a.den < (a.num * a.num) * a.den :=
      Int.mul_lt_mul_of_pos_right h1 hd
    have e1 : (a.num * a.den) * a.den = a.num * ((a.den : Int) * a.den) := by grind
    omega

theorem sq_lt_of_pos_lt_one {x : RatQ} (h0 : (0 : RatQ) < x) (h1 : x < 1) : x * x < x := by
  induction x using Quotient.ind with | _ a =>
  rw [lt_iff_not_le] at h0 h1 ⊢
  intro hle
  have hpos : (0 : Int) < a.num := Classical.byContradiction fun hle0 => by
    apply h0; change leRaw a ⟨0, 1, by omega⟩; unfold leRaw; simp; omega
  have hlt : a.num < (a.den : Int) := Classical.byContradiction fun hge => by
    apply h1; change leRaw ⟨1, 1, by omega⟩ a; unfold leRaw; simp; omega
  change leRaw a (mulRaw a a) at hle
  unfold leRaw mulRaw at hle
  simp only [Int.natCast_mul] at hle
  have hd : (0 : Int) < a.den := by have := a.den_pos; omega
  have hsq : a.num * a.num < a.num * a.den := by
    have : 0 < a.num * ((a.den : Int) - a.num) := Int.mul_pos hpos (by omega)
    grind
  have h2 : (a.num * a.num) * a.den < (a.num * a.den) * a.den :=
    Int.mul_lt_mul_of_pos_right hsq hd
  have e1 : (a.num * a.den) * a.den = a.num * ((a.den : Int) * a.den) := by grind
  omega

end RatQ

/-! ### Section 4: p-adic Valuation on `RatQ` and `Z_(p)` -/

def vpRaw (p : Nat) (x : RatRaw) : Int :=
  (vpInt p x.num : Int) - (vpNat p x.den : Int)

theorem vpRaw_congr {p : Nat} (hp : IsPrime p) {x y : RatRaw}
    (hx : x.num ≠ 0) (hy : y.num ≠ 0) (hrel : RatRel x y) :
    vpRaw p x = vpRaw p y := by
  unfold vpRaw RatRel at *
  have hdx : (x.den : Int) ≠ 0 := by have := x.den_pos; omega
  have hdy : (y.den : Int) ≠ 0 := by have := y.den_pos; omega
  have h1 := vpInt_mul hp hx hdy
  have h2 := vpInt_mul hp hy hdx
  rw [hrel] at h1
  have hcastx : vpInt p (x.den : Int) = vpNat p x.den := by unfold vpInt; simp
  have hcasty : vpInt p (y.den : Int) = vpNat p y.den := by unfold vpInt; simp
  rw [hcastx] at h2
  rw [hcasty] at h1
  omega

/-- p-adic valuation `vpQ p hp x : Int` (takes value `0` on `0` as a total function; used for `x ≠ 0`). -/
def vpQ (p : Nat) (hp : IsPrime p) (x : RatQ) : Int :=
  Quotient.lift (fun r => if r.num = 0 then 0 else vpRaw p r)
    (fun a b hrel => by
      change RatRel a b at hrel
      by_cases ha : a.num = 0
      · have hb : b.num = 0 := by
          unfold RatRel at hrel; rw [ha, Int.zero_mul] at hrel
          have hd : (a.den : Int) ≠ 0 := by have := a.den_pos; omega
          rcases Int.mul_eq_zero.mp hrel.symm with h | h
          · exact h
          · exact absurd h hd
        simp [ha, hb]
      · have hb : b.num ≠ 0 := by
          intro hz; unfold RatRel at hrel; rw [hz, Int.zero_mul] at hrel
          have hd : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
          rcases Int.mul_eq_zero.mp hrel with h | h
          · exact ha h
          · exact hd h
        simp [ha, hb, vpRaw_congr hp ha hb hrel])
    x

theorem vpQ_ofInt {p : Nat} (hp : IsPrime p) {a : Int} (ha : a ≠ 0) :
    vpQ p hp (RatQ.ofInt a) = (vpInt p a : Int) := by
  change (if a = 0 then 0 else (vpInt p a : Int) - (vpNat p 1 : Int)) = (vpInt p a : Int)
  simp [ha, vpNat_one]

theorem vpQ_one {p : Nat} (hp : IsPrime p) : vpQ p hp 1 = 0 := by
  have h := vpQ_ofInt hp (a := 1) (by omega)
  rw [show vpInt p 1 = 0 from vpNat_one p] at h
  exact h

theorem vpQ_mul {p : Nat} (hp : IsPrime p) {x y : RatQ} (hx : x ≠ 0) (hy : y ≠ 0) :
    vpQ p hp (x * y) = vpQ p hp x + vpQ p hp y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  have ha : a.num ≠ 0 := fun hz => hx ((RatQ.eq_zero_iff a).mpr hz)
  have hb : b.num ≠ 0 := fun hz => hy ((RatQ.eq_zero_iff b).mpr hz)
  have hab : a.num * b.num ≠ 0 := Int.mul_ne_zero ha hb
  change (if a.num * b.num = 0 then 0 else vpRaw p (RatQ.mulRaw a b))
    = (if a.num = 0 then 0 else vpRaw p a) + (if b.num = 0 then 0 else vpRaw p b)
  simp only [ha, hb, hab, ite_false]
  unfold vpRaw RatQ.mulRaw
  rw [vpInt_mul hp ha hb, vpNat_mul hp a.den_pos b.den_pos]
  omega

theorem vpQ_inv {p : Nat} (hp : IsPrime p) {x : RatQ} (hx : x ≠ 0) :
    vpQ p hp (RatQ.inv x) = -vpQ p hp x := by
  have h1 := vpQ_mul hp hx (RatQ.inv_ne_zero hx)
  rw [RatQ.mul_inv_cancel hx, vpQ_one hp] at h1
  omega

theorem vpQ_add_ge {p : Nat} (hp : IsPrime p) {x y : RatQ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (vpQ p hp x) (vpQ p hp y) ≤ vpQ p hp (x + y) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  have ha : a.num ≠ 0 := fun hz => hx ((RatQ.eq_zero_iff a).mpr hz)
  have hb : b.num ≠ 0 := fun hz => hy ((RatQ.eq_zero_iff b).mpr hz)
  have hab : a.num * (b.den : Int) + b.num * (a.den : Int) ≠ 0 :=
    fun hz => hxy ((RatQ.eq_zero_iff (RatQ.addRaw a b)).mpr hz)
  change min (if a.num = 0 then 0 else vpRaw p a) (if b.num = 0 then 0 else vpRaw p b)
    ≤ (if a.num * b.den + b.num * a.den = 0 then 0 else vpRaw p (RatQ.addRaw a b))
  simp only [ha, hb, hab, ite_false]
  unfold vpRaw RatQ.addRaw
  rw [vpNat_mul hp a.den_pos b.den_pos]
  have hda : (a.den : Int) ≠ 0 := by have := a.den_pos; omega
  have hdb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hge := vpInt_add_ge hp (Int.mul_ne_zero ha hdb) (Int.mul_ne_zero hb hda) hab
  rw [vpInt_mul hp ha hdb, vpInt_mul hp hb hda] at hge
  have hca : vpInt p (a.den : Int) = vpNat p a.den := by unfold vpInt; simp
  have hcb : vpInt p (b.den : Int) = vpNat p b.den := by unfold vpInt; simp
  rw [hca, hcb] at hge
  dsimp only
  simp only [Nat.min_def] at hge
  split at hge <;> omega

/-- Membership in the local ring `Z_(p)` and its unit group `Z_(p)^*`. -/
def isZp (p : Nat) (hp : IsPrime p) (x : RatQ) : Prop :=
  x = 0 ∨ 0 ≤ vpQ p hp x

def isZpUnit (p : Nat) (hp : IsPrime p) (x : RatQ) : Prop :=
  x ≠ 0 ∧ vpQ p hp x = 0

theorem isZp_zero {p : Nat} (hp : IsPrime p) : isZp p hp 0 := Or.inl rfl

theorem isZp_one {p : Nat} (hp : IsPrime p) : isZp p hp 1 := by
  right; rw [vpQ_one hp]; omega

theorem isZp_ofInt {p : Nat} (hp : IsPrime p) (a : Int) : isZp p hp (RatQ.ofInt a) := by
  by_cases ha : a = 0
  · left; rw [ha]; rfl
  · right; rw [vpQ_ofInt hp ha]; omega

theorem isZp_mul {p : Nat} (hp : IsPrime p) {x y : RatQ}
    (hx : isZp p hp x) (hy : isZp p hp y) : isZp p hp (x * y) := by
  by_cases hx0 : x = 0
  · left; rw [hx0, RatQ.zero_mul]
  · by_cases hy0 : y = 0
    · left; rw [hy0, RatQ.mul_zero]
    · right
      rcases hx with rfl | hx; · exact absurd rfl hx0
      rcases hy with rfl | hy; · exact absurd rfl hy0
      rw [vpQ_mul hp hx0 hy0]; omega

theorem isZp_add {p : Nat} (hp : IsPrime p) {x y : RatQ}
    (hx : isZp p hp x) (hy : isZp p hp y) : isZp p hp (x + y) := by
  by_cases hx0 : x = 0
  · rw [hx0, RatQ.zero_add]; exact hy
  · by_cases hy0 : y = 0
    · rw [hy0, RatQ.add_zero]; exact hx
    · by_cases hxy0 : x + y = 0
      · exact Or.inl hxy0
      · right
        rcases hx with rfl | hx; · exact absurd rfl hx0
        rcases hy with rfl | hy; · exact absurd rfl hy0
        have hge := vpQ_add_ge hp hx0 hy0 hxy0
        omega

theorem isZp_neg {p : Nat} (hp : IsPrime p) {x : RatQ} (hx : isZp p hp x) :
    isZp p hp (-x) := by
  have hneg : -x = RatQ.ofInt (-1) * x := by
    induction x using Quotient.ind with | _ a =>
    apply RatQ.sound; unfold RatRel RatQ.negRaw RatQ.mulRaw; simp
  rw [hneg]
  exact isZp_mul hp (isZp_ofInt hp (-1)) hx

theorem isZp_of_unit {p : Nat} (hp : IsPrime p) {x : RatQ} (hx : isZpUnit p hp x) :
    isZp p hp x := Or.inr (by rw [hx.2]; exact Int.le_refl 0)

/-! ### Section 5: Finite Field `Fp p` and Reduction Homomorphism `redMod : Z_(p) → Fp p` -/

structure Fp (p : Nat) where
  val : Nat
  lt : val < p

namespace Fp

theorem ext {p : Nat} {x y : Fp p} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

def ofNat (p : Nat) (hp : 0 < p) (n : Nat) : Fp p := ⟨n % p, Nat.mod_lt n hp⟩

def ofInt (p : Nat) (hp : 0 < p) (a : Int) : Fp p :=
  ⟨(a % (p : Int)).toNat, by
    have hnn : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
    have hlt : a % (p : Int) < (p : Int) := Int.emod_lt_of_pos a (by omega)
    omega⟩

def zero (p : Nat) (hp : 0 < p) : Fp p := ⟨0, hp⟩
def one (p : Nat) (hp : IsPrime p) : Fp p := ⟨1, by have := hp.1; omega⟩

def add {p : Nat} (hp : 0 < p) (x y : Fp p) : Fp p := ⟨(x.val + y.val) % p, Nat.mod_lt _ hp⟩
def neg {p : Nat} (hp : 0 < p) (x : Fp p) : Fp p := ⟨(p - x.val) % p, Nat.mod_lt _ hp⟩
def mul {p : Nat} (hp : 0 < p) (x y : Fp p) : Fp p := ⟨(x.val * y.val) % p, Nat.mod_lt _ hp⟩

theorem ofInt_val_mod {p : Nat} (hp : 0 < p) (a : Int) :
    ((ofInt p hp a).val : Int) = a % (p : Int) := by
  unfold ofInt
  have hnn : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  exact Int.toNat_of_nonneg hnn

theorem ofInt_eq_iff {p : Nat} (hp : 0 < p) (a b : Int) :
    ofInt p hp a = ofInt p hp b ↔ (p : Int) ∣ (a - b) := by
  constructor
  · intro h
    have hv : ((ofInt p hp a).val : Int) = ((ofInt p hp b).val : Int) := by rw [h]
    rw [ofInt_val_mod, ofInt_val_mod] at hv
    have hmod : (a - b) % (p : Int) = 0 := by
      rw [Int.sub_emod, hv, Int.sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero hmod
  · intro hdvd
    apply ext
    have hmod : a % (p : Int) = b % (p : Int) := by
      rcases hdvd with ⟨k, hk⟩
      have ha : a = b + (p : Int) * k := by omega
      rw [ha, Int.add_mul_emod_self_left]
    unfold ofInt; simp [hmod]

theorem ofInt_add {p : Nat} (hp : 0 < p) (a b : Int) :
    ofInt p hp (a + b) = add hp (ofInt p hp a) (ofInt p hp b) := by
  apply ext
  have h1 := ofInt_val_mod hp a
  have h2 := ofInt_val_mod hp b
  have h3 := ofInt_val_mod hp (a + b)
  unfold add; dsimp only
  have hmod : (a + b) % (p : Int) = (((ofInt p hp a).val + (ofInt p hp b).val : Nat) % p : Nat) := by
    have : ((ofInt p hp a).val + (ofInt p hp b).val : Int) % (p : Int) = (a + b) % (p : Int) := by
      rw [h1, h2]; exact (Int.add_emod a b p).symm
    have hnat : ((((ofInt p hp a).val + (ofInt p hp b).val) % p : Nat) : Int)
        = ((ofInt p hp a).val + (ofInt p hp b).val : Int) % (p : Int) := by
      exact_mod_cast rfl
    omega
  omega

theorem ofInt_mul {p : Nat} (hp : 0 < p) (a b : Int) :
    ofInt p hp (a * b) = mul hp (ofInt p hp a) (ofInt p hp b) := by
  apply ext
  have h1 := ofInt_val_mod hp a
  have h2 := ofInt_val_mod hp b
  have h3 := ofInt_val_mod hp (a * b)
  unfold mul; dsimp only
  have hmod : (a * b) % (p : Int) = (((ofInt p hp a).val * (ofInt p hp b).val : Nat) % p : Nat) := by
    have : (((ofInt p hp a).val : Int) * ((ofInt p hp b).val : Int)) % (p : Int) = (a * b) % (p : Int) := by
      rw [h1, h2]; exact (Int.mul_emod a b p).symm
    have hnat : ((((ofInt p hp a).val * (ofInt p hp b).val) % p : Nat) : Int)
        = (((ofInt p hp a).val : Int) * ((ofInt p hp b).val : Int)) % (p : Int) := by
      exact_mod_cast rfl
    omega
  omega

theorem ofInt_neg {p : Nat} (hp : 0 < p) (a : Int) :
    ofInt p hp (-a) = neg hp (ofInt p hp a) := by
  apply ext
  have h1 := ofInt_val_mod hp a
  have h2 := ofInt_val_mod hp (-a)
  have hlt := (ofInt p hp a).lt
  unfold neg
  dsimp only
  have hmod : (-a) % (p : Int) = ((p - (ofInt p hp a).val) % p : Nat) := by
    have hsub : ((p : Int) - ((ofInt p hp a).val : Int)) % (p : Int) = (-a) % (p : Int) := by
      rw [h1]
      have hd : (p : Int) * (a / (p : Int)) + a % (p : Int) = a := Int.mul_ediv_add_emod a (p : Int)
      have : ((p : Int) - a % (p : Int)) = -a + (p : Int) * (1 + a / (p : Int)) := by grind
      rw [this, Int.add_mul_emod_self_left]
    have hnat : (((p - (ofInt p hp a).val) % p : Nat) : Int)
        = ((p : Int) - ((ofInt p hp a).val : Int)) % (p : Int) := by
      have hcast : ((p - (ofInt p hp a).val : Nat) : Int) = (p : Int) - ((ofInt p hp a).val : Int) := by omega
      rw [← hcast]; exact_mod_cast rfl
    omega
  omega

theorem ofInt_zero {p : Nat} (hp : 0 < p) : ofInt p hp 0 = zero p hp := by
  apply ext; unfold ofInt zero; simp

theorem ofInt_one {p : Nat} (hp : IsPrime p) : ofInt p (isPrime_pos hp) 1 = one p hp := by
  apply ext; unfold ofInt one
  have hp2 := hp.1
  have : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  simp [this]

theorem exists_inv {p : Nat} (hp : IsPrime p) (x : Fp p) (hx : x ≠ zero p (isPrime_pos hp)) :
    ∃ y : Fp p, mul (isPrime_pos hp) x y = one p hp := by
  have hx0 : x.val ≠ 0 := fun h => hx (ext h)
  have hnd : ¬ p ∣ x.val := by
    intro ⟨k, hk⟩
    have hlt := x.lt
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      have : p ≤ p * (k + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k)
      omega
  have hgcd : Nat.gcd p x.val = 1 := hp.gcd_eq_one_of_not_dvd hnd
  rcases bezout_nat p x.val with ⟨u, v, huv⟩
  rw [hgcd] at huv
  refine ⟨ofInt p (isPrime_pos hp) v, ?_⟩
  have hx_rep : x = ofInt p (isPrime_pos hp) (x.val : Int) := by
    apply ext; unfold ofInt
    have hlt := x.lt
    have : (x.val : Int) % (p : Int) = (x.val : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    simp [this]
  rw [hx_rep, ← ofInt_mul, ← ofInt_one hp, ofInt_eq_iff]
  refine ⟨-u, ?_⟩
  grind

noncomputable def inv {p : Nat} (hp : IsPrime p) (x : Fp p) : Fp p :=
  open Classical in
  if h : x = zero p (isPrime_pos hp) then zero p (isPrime_pos hp)
  else Classical.choose (exists_inv hp x h)

theorem mul_inv_cancel {p : Nat} (hp : IsPrime p) {x : Fp p} (hx : x ≠ zero p (isPrime_pos hp)) :
    mul (isPrime_pos hp) x (inv hp x) = one p hp := by
  unfold inv
  simp only [hx, dite_false]
  exact Classical.choose_spec (exists_inv hp x hx)

theorem add_comm {p : Nat} {hp : 0 < p} (x y : Fp p) : add hp x y = add hp y x := by
  apply ext; unfold add; simp [Nat.add_comm]

theorem add_assoc {p : Nat} {hp : 0 < p} (x y z : Fp p) :
    add hp (add hp x y) z = add hp x (add hp y z) := by
  apply ext; unfold add; dsimp only; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem zero_add {p : Nat} (hp : 0 < p) (x : Fp p) : add hp (zero p hp) x = x := by
  apply ext; unfold add zero; simp [Nat.mod_eq_of_lt x.lt]

theorem add_neg_cancel {p : Nat} (hp : 0 < p) (x : Fp p) : add hp x (neg hp x) = zero p hp := by
  apply ext; unfold add neg zero
  have hlt := x.lt
  dsimp only
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : x.val + (p - x.val) = p := by omega
  rw [this, Nat.mod_self]

theorem mul_comm {p : Nat} {hp : 0 < p} (x y : Fp p) : mul hp x y = mul hp y x := by
  apply ext; unfold mul; simp [Nat.mul_comm]

theorem mul_assoc {p : Nat} {hp : 0 < p} (x y z : Fp p) :
    mul hp (mul hp x y) z = mul hp x (mul hp y z) := by
  apply ext; unfold mul; dsimp only; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem one_mul {p : Nat} (hp : IsPrime p) (x : Fp p) : mul (isPrime_pos hp) (one p hp) x = x := by
  apply ext; unfold mul one; simp [Nat.mod_eq_of_lt x.lt]

theorem left_distrib {p : Nat} {hp : 0 < p} (x y z : Fp p) :
    mul hp x (add hp y z) = add hp (mul hp x y) (mul hp x z) := by
  apply ext; unfold mul add
  dsimp only
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

theorem zero_ne_one {p : Nat} (hp : IsPrime p) : zero p (isPrime_pos hp) ≠ one p hp := by
  intro h
  have := congrArg Fp.val h
  unfold zero one at this; simp at this

theorem mul_eq_zero {p : Nat} (hp : IsPrime p) {x y : Fp p} :
    mul (isPrime_pos hp) x y = zero p (isPrime_pos hp) ↔
      x = zero p (isPrime_pos hp) ∨ y = zero p (isPrime_pos hp) := by
  constructor
  · intro h
    have hv : (x.val * y.val) % p = 0 := congrArg Fp.val h
    have hdvd : p ∣ x.val * y.val := Nat.dvd_of_mod_eq_zero hv
    rcases hp.dvd_mul_nat hdvd with hx | hy
    · left; apply ext; unfold zero; dsimp only
      rcases hx with ⟨k, hk⟩
      cases k with
      | zero => simp at hk; exact hk
      | succ k =>
        have : p ≤ p * (k + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k)
        have := x.lt; omega
    · right; apply ext; unfold zero; dsimp only
      rcases hy with ⟨k, hk⟩
      cases k with
      | zero => simp at hk; exact hk
      | succ k =>
        have : p ≤ p * (k + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k)
        have := y.lt; omega
  · intro h
    rcases h with rfl | rfl
    · apply ext; unfold mul zero; simp
    · apply ext; unfold mul zero; simp

end Fp

/-! ### Reduction Homomorphism `redMod : Z_(p) → Fp p` -/

theorem exists_coprime_rep {p : Nat} (hp : IsPrime p) {x : RatQ} (hx : isZp p hp x) :
    ∃ (a : Int) (b : Nat) (hb : 0 < b), ¬ p ∣ b ∧ x = RatQ.mk a b hb := by
  induction x using Quotient.ind with | _ r =>
  by_cases hr0 : r.num = 0
  · refine ⟨0, 1, by omega, ?_, ?_⟩
    · intro h; have := Nat.dvd_one.mp h; have := hp.1; omega
    · apply RatQ.sound; unfold RatRel; simp [hr0]
  · have hx0 : (Quotient.mk ratSetoid r : RatQ) ≠ 0 :=
      fun hz => hr0 ((RatQ.eq_zero_iff r).mp hz)
    rcases hx with h0 | hv
    · exact absurd h0 hx0
    · have hvp : vpNat p r.den ≤ vpInt p r.num := by
        change 0 ≤ (if r.num = 0 then 0 else vpRaw p r) at hv
        simp only [hr0, ite_false] at hv
        unfold vpRaw at hv; omega
      let k := vpNat p r.den
      have hdk : p ^ k ∣ r.den := vpNat_pow_dvd hp.1 r.den_pos
      have hnd : ¬ p ∣ (r.den / p ^ k) := vpNat_not_dvd_quot hp.1 r.den_pos
      have hb_pos : 0 < r.den / p ^ k := by
        cases h : r.den / p ^ k with
        | zero =>
          have heq := Nat.mul_div_cancel' hdk
          rw [h, Nat.mul_zero] at heq
          have := r.den_pos; omega
        | succ _ => exact Nat.succ_pos _
      have hnk : p ^ k ∣ r.num.natAbs :=
        (pow_dvd_iff_le_vpNat hp (Int.natAbs_pos.mpr hr0)).mpr hvp
      have hnk' : ((p ^ k : Nat) : Int) ∣ r.num := Int.ofNat_dvd_left.mpr hnk
      rcases hnk' with ⟨a, ha⟩
      refine ⟨a, r.den / p ^ k, hb_pos, hnd, ?_⟩
      apply RatQ.sound
      unfold RatRel
      have hdeq : (r.den : Int) = ((p ^ k : Nat) : Int) * ((r.den / p ^ k : Nat) : Int) := by
        have := (Nat.mul_div_cancel' hdk).symm
        exact_mod_cast this
      rw [ha, hdeq]
      grind

noncomputable def redMod (p : Nat) (hp : IsPrime p) (x : RatQ) : Fp p :=
  open Classical in
  if h : isZp p hp x then
    let a := Classical.choose (exists_coprime_rep hp h)
    let h1 := Classical.choose_spec (exists_coprime_rep hp h)
    let b := Classical.choose h1
    Fp.mul (isPrime_pos hp) (Fp.ofInt p (isPrime_pos hp) a)
      (Fp.inv hp (Fp.ofInt p (isPrime_pos hp) (b : Int)))
  else
    Fp.zero p (isPrime_pos hp)

theorem fpOfInt_ne_zero_of_not_dvd {p b : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ b) :
    Fp.ofInt p (isPrime_pos hp) (b : Int) ≠ Fp.zero p (isPrime_pos hp) := by
  intro h
  rw [← Fp.ofInt_zero (isPrime_pos hp), Fp.ofInt_eq_iff] at h
  rw [Int.sub_zero] at h
  exact hnd (Int.ofNat_dvd.mp h)

theorem redMod_eq_of_rep {p : Nat} (hp : IsPrime p) {x : RatQ}
    {a : Int} {b : Nat} (hb : 0 < b) (hnd : ¬ p ∣ b) (hx : x = RatQ.mk a b hb) :
    redMod p hp x = Fp.mul (isPrime_pos hp) (Fp.ofInt p (isPrime_pos hp) a)
      (Fp.inv hp (Fp.ofInt p (isPrime_pos hp) (b : Int))) := by
  have hzp : isZp p hp x := by
    rw [hx]
    by_cases ha : a = 0
    · left; apply RatQ.sound; unfold RatRel; simp [ha]
    · right
      change 0 ≤ (if a = 0 then 0 else vpRaw p ⟨a, b, hb⟩)
      simp only [ha, ite_false]
      unfold vpRaw
      rw [vpNat_eq_zero_of_not_dvd hnd]; omega
  unfold redMod
  simp only [hzp, dite_true]
  let a0 := Classical.choose (exists_coprime_rep hp hzp)
  have h1 := Classical.choose_spec (exists_coprime_rep hp hzp)
  let b0 := Classical.choose h1
  have h2 := Classical.choose_spec h1
  rcases h2 with ⟨hb0, hnd0, hx0⟩
  have hrel : a0 * (b : Int) = a * (b0 : Int) := by
    have heq : RatQ.mk a0 b0 hb0 = RatQ.mk a b hb := hx0.symm.trans hx
    exact RatQ.exact heq
  have hfb0 : Fp.ofInt p (isPrime_pos hp) (b0 : Int) ≠ Fp.zero p (isPrime_pos hp) :=
    fpOfInt_ne_zero_of_not_dvd hp hnd0
  have hfb : Fp.ofInt p (isPrime_pos hp) (b : Int) ≠ Fp.zero p (isPrime_pos hp) :=
    fpOfInt_ne_zero_of_not_dvd hp hnd
  have hfa : Fp.mul (isPrime_pos hp) (Fp.ofInt p (isPrime_pos hp) a0) (Fp.ofInt p (isPrime_pos hp) (b : Int))
      = Fp.mul (isPrime_pos hp) (Fp.ofInt p (isPrime_pos hp) a) (Fp.ofInt p (isPrime_pos hp) (b0 : Int)) := by
    rw [← Fp.ofInt_mul, ← Fp.ofInt_mul, hrel]
  -- Multiply both sides by inv(b0) * inv(b)
  let hpos := isPrime_pos hp
  calc Fp.mul hpos (Fp.ofInt p hpos a0) (Fp.inv hp (Fp.ofInt p hpos (b0 : Int)))
      = Fp.mul hpos (Fp.mul hpos (Fp.ofInt p hpos a0) (Fp.inv hp (Fp.ofInt p hpos (b0 : Int)))) (Fp.one p hp) := by
        rw [Fp.mul_comm _ (Fp.one p hp), Fp.one_mul]
    _ = Fp.mul hpos (Fp.mul hpos (Fp.ofInt p hpos a0) (Fp.inv hp (Fp.ofInt p hpos (b0 : Int))))
          (Fp.mul hpos (Fp.ofInt p hpos (b : Int)) (Fp.inv hp (Fp.ofInt p hpos (b : Int)))) := by
        rw [Fp.mul_inv_cancel hp hfb]
    _ = Fp.mul hpos (Fp.mul hpos (Fp.ofInt p hpos a0) (Fp.ofInt p hpos (b : Int)))
          (Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b0 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b : Int)))) := by
        rw [Fp.mul_assoc, ← Fp.mul_assoc (Fp.inv hp _), Fp.mul_comm (Fp.inv hp (Fp.ofInt p hpos (b0 : Int))),
            Fp.mul_assoc, ← Fp.mul_assoc]
    _ = Fp.mul hpos (Fp.mul hpos (Fp.ofInt p hpos a) (Fp.ofInt p hpos (b0 : Int)))
          (Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b0 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b : Int)))) := by
        rw [hfa]
    _ = Fp.mul hpos (Fp.ofInt p hpos a)
          (Fp.mul hpos (Fp.mul hpos (Fp.ofInt p hpos (b0 : Int)) (Fp.inv hp (Fp.ofInt p hpos (b0 : Int))))
            (Fp.inv hp (Fp.ofInt p hpos (b : Int)))) := by
        rw [Fp.mul_assoc, ← Fp.mul_assoc (Fp.ofInt p hpos (b0 : Int))]
    _ = Fp.mul hpos (Fp.ofInt p hpos a) (Fp.inv hp (Fp.ofInt p hpos (b : Int))) := by
        rw [Fp.mul_inv_cancel hp hfb0, Fp.one_mul]

theorem redMod_ofInt {p : Nat} (hp : IsPrime p) (a : Int) :
    redMod p hp (RatQ.ofInt a) = Fp.ofInt p (isPrime_pos hp) a := by
  have hnd : ¬ p ∣ 1 := by intro h; have := Nat.dvd_one.mp h; have := hp.1; omega
  rw [redMod_eq_of_rep hp (x := RatQ.ofInt a) (a := a) (b := 1) (by omega) hnd rfl]
  have h1 : Fp.ofInt p (isPrime_pos hp) (1 : Int) = Fp.one p hp := Fp.ofInt_one hp
  have hinv1 : Fp.inv hp (Fp.one p hp) = Fp.one p hp := by
    have := Fp.mul_inv_cancel hp (Fp.zero_ne_one hp).symm
    rw [Fp.one_mul] at this; exact this
  rw [show ((1 : Nat) : Int) = 1 from rfl, h1, hinv1, Fp.mul_comm _ (Fp.one p hp), Fp.one_mul]

theorem redMod_zero {p : Nat} (hp : IsPrime p) :
    redMod p hp 0 = Fp.zero p (isPrime_pos hp) := by
  change redMod p hp (RatQ.ofInt 0) = _
  rw [redMod_ofInt, Fp.ofInt_zero]

theorem redMod_one {p : Nat} (hp : IsPrime p) :
    redMod p hp 1 = Fp.one p hp := by
  change redMod p hp (RatQ.ofInt 1) = _
  rw [redMod_ofInt, Fp.ofInt_one]

theorem redMod_mul {p : Nat} (hp : IsPrime p) {x y : RatQ}
    (hx : isZp p hp x) (hy : isZp p hp y) :
    redMod p hp (x * y) = Fp.mul (isPrime_pos hp) (redMod p hp x) (redMod p hp y) := by
  rcases exists_coprime_rep hp hx with ⟨a1, b1, hb1, hnd1, rfl⟩
  rcases exists_coprime_rep hp hy with ⟨a2, b2, hb2, hnd2, rfl⟩
  have hnd12 : ¬ p ∣ (b1 * b2) := by
    intro h; rcases hp.dvd_mul_nat h with h1 | h2
    · exact hnd1 h1
    · exact hnd2 h2
  have hmul : RatQ.mk a1 b1 hb1 * RatQ.mk a2 b2 hb2 = RatQ.mk (a1 * a2) (b1 * b2) (Nat.mul_pos hb1 hb2) := rfl
  rw [hmul, redMod_eq_of_rep hp (Nat.mul_pos hb1 hb2) hnd12 rfl,
      redMod_eq_of_rep hp hb1 hnd1 rfl, redMod_eq_of_rep hp hb2 hnd2 rfl]
  let hpos := isPrime_pos hp
  have hb1ne : Fp.ofInt p hpos (b1 : Int) ≠ Fp.zero p hpos := fpOfInt_ne_zero_of_not_dvd hp hnd1
  have hb2ne : Fp.ofInt p hpos (b2 : Int) ≠ Fp.zero p hpos := fpOfInt_ne_zero_of_not_dvd hp hnd2
  have hb12ne : Fp.ofInt p hpos ((b1 * b2 : Nat) : Int) ≠ Fp.zero p hpos := fpOfInt_ne_zero_of_not_dvd hp hnd12
  have hinv_mul : Fp.inv hp (Fp.ofInt p hpos ((b1 * b2 : Nat) : Int))
      = Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int))) := by
    have h1 : Fp.mul hpos (Fp.ofInt p hpos ((b1 * b2 : Nat) : Int))
        (Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int))))
        = Fp.one p hp := by
      rw [Int.natCast_mul, Fp.ofInt_mul]
      calc Fp.mul hpos (Fp.mul hpos (Fp.ofInt p hpos (b1 : Int)) (Fp.ofInt p hpos (b2 : Int)))
              (Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int))))
          = Fp.mul hpos (Fp.mul hpos (Fp.ofInt p hpos (b1 : Int)) (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))))
              (Fp.mul hpos (Fp.ofInt p hpos (b2 : Int)) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int)))) := by
            rw [Fp.mul_assoc, ← Fp.mul_assoc (Fp.ofInt p hpos (b2 : Int)),
                Fp.mul_comm (Fp.ofInt p hpos (b2 : Int)) (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))),
                Fp.mul_assoc, ← Fp.mul_assoc]
        _ = Fp.one p hp := by
            rw [Fp.mul_inv_cancel hp hb1ne, Fp.mul_inv_cancel hp hb2ne, Fp.one_mul]
    calc Fp.inv hp (Fp.ofInt p hpos ((b1 * b2 : Nat) : Int))
        = Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos ((b1 * b2 : Nat) : Int))) (Fp.one p hp) := by
          rw [Fp.mul_comm, Fp.one_mul]
      _ = Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos ((b1 * b2 : Nat) : Int)))
            (Fp.mul hpos (Fp.ofInt p hpos ((b1 * b2 : Nat) : Int))
              (Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int))))) := by
          rw [h1]
      _ = Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int))) := by
          rw [← Fp.mul_assoc, Fp.mul_comm (Fp.inv hp _), Fp.mul_inv_cancel hp hb12ne, Fp.one_mul]
  rw [Fp.ofInt_mul, hinv_mul]
  rw [Fp.mul_assoc, ← Fp.mul_assoc (Fp.ofInt p hpos a2),
      Fp.mul_comm (Fp.ofInt p hpos a2) (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))),
      Fp.mul_assoc, ← Fp.mul_assoc]

theorem redMod_add {p : Nat} (hp : IsPrime p) {x y : RatQ}
    (hx : isZp p hp x) (hy : isZp p hp y) :
    redMod p hp (x + y) = Fp.add (isPrime_pos hp) (redMod p hp x) (redMod p hp y) := by
  rcases exists_coprime_rep hp hx with ⟨a1, b1, hb1, hnd1, rfl⟩
  rcases exists_coprime_rep hp hy with ⟨a2, b2, hb2, hnd2, rfl⟩
  have hnd12 : ¬ p ∣ (b1 * b2) := by
    intro h; rcases hp.dvd_mul_nat h with h1 | h2
    · exact hnd1 h1
    · exact hnd2 h2
  have hadd : RatQ.mk a1 b1 hb1 + RatQ.mk a2 b2 hb2
      = RatQ.mk (a1 * (b2 : Int) + a2 * (b1 : Int)) (b1 * b2) (Nat.mul_pos hb1 hb2) := rfl
  rw [hadd, redMod_eq_of_rep hp (Nat.mul_pos hb1 hb2) hnd12 rfl,
      redMod_eq_of_rep hp hb1 hnd1 rfl, redMod_eq_of_rep hp hb2 hnd2 rfl]
  let hpos := isPrime_pos hp
  have hb1ne : Fp.ofInt p hpos (b1 : Int) ≠ Fp.zero p hpos := fpOfInt_ne_zero_of_not_dvd hp hnd1
  have hb2ne : Fp.ofInt p hpos (b2 : Int) ≠ Fp.zero p hpos := fpOfInt_ne_zero_of_not_dvd hp hnd2
  have hb12ne : Fp.ofInt p hpos ((b1 * b2 : Nat) : Int) ≠ Fp.zero p hpos := fpOfInt_ne_zero_of_not_dvd hp hnd12
  -- Multiply both sides by b1*b2 is easiest, or expand directly:
  have hinv_mul : Fp.inv hp (Fp.ofInt p hpos ((b1 * b2 : Nat) : Int))
      = Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int))) := by
    have h1 : Fp.mul hpos (Fp.ofInt p hpos ((b1 * b2 : Nat) : Int))
        (Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int))))
        = Fp.one p hp := by
      rw [Int.natCast_mul, Fp.ofInt_mul]
      rw [Fp.mul_assoc, ← Fp.mul_assoc (Fp.ofInt p hpos (b2 : Int)),
          Fp.mul_comm (Fp.ofInt p hpos (b2 : Int)) (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))),
          Fp.mul_assoc, ← Fp.mul_assoc, Fp.mul_inv_cancel hp hb1ne, Fp.mul_inv_cancel hp hb2ne, Fp.one_mul]
    calc Fp.inv hp (Fp.ofInt p hpos ((b1 * b2 : Nat) : Int))
        = Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos ((b1 * b2 : Nat) : Int))) (Fp.one p hp) := by
          rw [Fp.mul_comm, Fp.one_mul]
      _ = Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos ((b1 * b2 : Nat) : Int)))
            (Fp.mul hpos (Fp.ofInt p hpos ((b1 * b2 : Nat) : Int))
              (Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int))))) := by
          rw [h1]
      _ = Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int))) := by
          rw [← Fp.mul_assoc, Fp.mul_comm (Fp.inv hp _), Fp.mul_inv_cancel hp hb12ne, Fp.one_mul]
  rw [hinv_mul, Fp.ofInt_add, Fp.ofInt_mul, Fp.ofInt_mul,
      Fp.mul_comm (Fp.add _ _ _), Fp.left_distrib,
      Fp.mul_comm (Fp.mul hpos (Fp.inv hp _) _), Fp.mul_comm (Fp.mul hpos (Fp.inv hp _) _)]
  congr 1
  · calc Fp.mul hpos (Fp.mul hpos (Fp.ofInt p hpos a1) (Fp.ofInt p hpos (b2 : Int)))
            (Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int))))
        = Fp.mul hpos (Fp.mul hpos (Fp.ofInt p hpos a1) (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))))
            (Fp.mul hpos (Fp.ofInt p hpos (b2 : Int)) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int)))) := by
          rw [Fp.mul_assoc, ← Fp.mul_assoc (Fp.ofInt p hpos (b2 : Int)),
              Fp.mul_comm (Fp.ofInt p hpos (b2 : Int)) (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))),
              Fp.mul_assoc, ← Fp.mul_assoc]
      _ = Fp.mul hpos (Fp.ofInt p hpos a1) (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))) := by
          rw [Fp.mul_inv_cancel hp hb2ne, Fp.mul_comm, Fp.one_mul]
  · calc Fp.mul hpos (Fp.mul hpos (Fp.ofInt p hpos a2) (Fp.ofInt p hpos (b1 : Int)))
            (Fp.mul hpos (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int))))
        = Fp.mul hpos (Fp.ofInt p hpos a2)
            (Fp.mul hpos (Fp.mul hpos (Fp.ofInt p hpos (b1 : Int)) (Fp.inv hp (Fp.ofInt p hpos (b1 : Int))))
              (Fp.inv hp (Fp.ofInt p hpos (b2 : Int)))) := by
          rw [Fp.mul_assoc, ← Fp.mul_assoc (Fp.ofInt p hpos (b1 : Int))]
      _ = Fp.mul hpos (Fp.ofInt p hpos a2) (Fp.inv hp (Fp.ofInt p hpos (b2 : Int))) := by
          rw [Fp.mul_inv_cancel hp hb1ne, Fp.one_mul]

theorem redMod_neg {p : Nat} (hp : IsPrime p) {x : RatQ} (hx : isZp p hp x) :
    redMod p hp (-x) = Fp.neg (isPrime_pos hp) (redMod p hp x) := by
  have hsum : Fp.add (isPrime_pos hp) (redMod p hp x) (redMod p hp (-x)) = Fp.zero p (isPrime_pos hp) := by
    rw [← redMod_add hp hx (isZp_neg hp hx), RatQ.add_neg_cancel, redMod_zero]
  let hpos := isPrime_pos hp
  calc redMod p hp (-x)
      = Fp.add hpos (Fp.zero p hpos) (redMod p hp (-x)) := (Fp.zero_add hpos _).symm
    _ = Fp.add hpos (Fp.add hpos (Fp.neg hpos (redMod p hp x)) (redMod p hp x)) (redMod p hp (-x)) := by
        rw [Fp.add_comm (Fp.neg _ _), Fp.add_neg_cancel]
    _ = Fp.add hpos (Fp.neg hpos (redMod p hp x)) (Fp.add hpos (redMod p hp x) (redMod p hp (-x))) := by
        rw [Fp.add_assoc]
    _ = Fp.neg hpos (redMod p hp x) := by
        rw [hsum, Fp.add_comm, Fp.zero_add]

theorem redMod_ne_zero_iff {p : Nat} (hp : IsPrime p) {x : RatQ} (hx : isZp p hp x) :
    redMod p hp x ≠ Fp.zero p (isPrime_pos hp) ↔ isZpUnit p hp x := by
  rcases exists_coprime_rep hp hx with ⟨a, b, hb, hnd, rfl⟩
  rw [redMod_eq_of_rep hp hb hnd rfl]
  let hpos := isPrime_pos hp
  have hbne : Fp.ofInt p hpos (b : Int) ≠ Fp.zero p hpos := fpOfInt_ne_zero_of_not_dvd hp hnd
  have hinvne : Fp.inv hp (Fp.ofInt p hpos (b : Int)) ≠ Fp.zero p hpos := by
    intro hz
    have h1 := Fp.mul_inv_cancel hp hbne
    rw [hz] at h1
    have h0 : Fp.mul hpos (Fp.ofInt p hpos (b : Int)) (Fp.zero p hpos) = Fp.zero p hpos :=
      (Fp.mul_eq_zero hp).mpr (Or.inr rfl)
    rw [h0] at h1
    exact Fp.zero_ne_one hp h1
  constructor
  · intro hne
    have hane : Fp.ofInt p hpos a ≠ Fp.zero p hpos := by
      intro hz; apply hne; rw [hz]; exact (Fp.mul_eq_zero hp).mpr (Or.inl rfl)
    have hnda : ¬ ((p : Int) ∣ a) := by
      intro hdvd; apply hane
      rw [← Fp.ofInt_zero hpos, Fp.ofInt_eq_iff, Int.sub_zero]; exact hdvd
    have ha0 : a ≠ 0 := fun hz => hnda (hz ▸ Int.dvd_zero _)
    have hx0 : RatQ.mk a b hb ≠ 0 := fun hz => ha0 ((RatQ.eq_zero_iff ⟨a, b, hb⟩).mp hz)
    refine ⟨hx0, ?_⟩
    change (if a = 0 then 0 else vpRaw p ⟨a, b, hb⟩) = 0
    simp only [ha0, ite_false]
    unfold vpRaw
    dsimp only
    have hva : vpInt p a = 0 := vpNat_eq_zero_of_not_dvd (fun h => hnda (Int.ofNat_dvd_left.mpr h))
    have hvb : vpNat p b = 0 := vpNat_eq_zero_of_not_dvd hnd
    omega
  · intro ⟨hx0, hv0⟩
    have ha0 : a ≠ 0 := fun hz => hx0 ((RatQ.eq_zero_iff ⟨a, b, hb⟩).mpr hz)
    have hva : vpInt p a = 0 := by
      change (if a = 0 then 0 else vpRaw p ⟨a, b, hb⟩) = 0 at hv0
      simp only [ha0, ite_false] at hv0
      unfold vpRaw at hv0
      dsimp only at hv0
      rw [vpNat_eq_zero_of_not_dvd hnd] at hv0
      omega
    have hnda : ¬ ((p : Int) ∣ a) := by
      intro hdvd
      have hdnat : p ∣ a.natAbs := Int.ofNat_dvd_left.mp hdvd
      have hge : 1 ≤ vpInt p a := by
        have := (pow_dvd_iff_le_vpNat hp (Int.natAbs_pos.mpr ha0) (k := 1)).mp (by simpa using hdnat)
        exact this
      omega
    have hane : Fp.ofInt p hpos a ≠ Fp.zero p hpos := by
      intro hz; rw [← Fp.ofInt_zero hpos, Fp.ofInt_eq_iff, Int.sub_zero] at hz
      exact hnda hz
    intro hmul0
    rcases (Fp.mul_eq_zero hp).mp hmul0 with h1 | h2
    · exact hane h1
    · exact hinvne h2

/-! ### Section 6: Finite Sums, Products, Matrices, Determinants, and Adjugates over Any Field -/

class CommField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ x, x ≠ zero → mul x (inv x) = one

namespace CommField

variable {K : Type} [F : CommField K]

theorem add_zero (x : K) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

theorem mul_one (x : K) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (x y z : K) : F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]

theorem add_left_cancel {x y z : K} (h : F.add x y = F.add x z) : y = z := by
  have h1 : F.add (F.neg x) (F.add x y) = F.add (F.neg x) (F.add x z) := by rw [h]
  rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg x) x, F.add_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero (x : K) : F.mul x F.zero = F.zero := by
  have h : F.add (F.mul x F.zero) (F.mul x F.zero) = F.add (F.mul x F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (x : K) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {x y : K} (h : F.add x y = F.zero) : y = F.neg x := by
  apply add_left_cancel (x := x)
  rw [h, F.add_neg]

theorem neg_zero : F.neg F.zero = F.zero := by
  exact (neg_eq_of_add_eq_zero (F.zero_add F.zero)).symm

theorem neg_neg (x : K) : F.neg (F.neg x) = x := by
  exact (neg_eq_of_add_eq_zero (by rw [F.add_comm, F.add_neg])).symm

theorem neg_add (x y : K) : F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
  symm; apply neg_eq_of_add_eq_zero
  calc F.add (F.add x y) (F.add (F.neg x) (F.neg y))
      = F.add (F.add x (F.neg x)) (F.add y (F.neg y)) := by
        rw [F.add_assoc, ← F.add_assoc y, F.add_comm y (F.neg x), F.add_assoc (F.neg x), ← F.add_assoc]
    _ = F.zero := by rw [F.add_neg, F.add_neg, F.zero_add]

theorem mul_neg (x y : K) : F.mul x (F.neg y) = F.neg (F.mul x y) := by
  apply neg_eq_of_add_eq_zero
  rw [← F.left_distrib, F.add_neg, mul_zero]

theorem neg_mul (x y : K) : F.mul (F.neg x) y = F.neg (F.mul x y) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem inv_mul {x : K} (hx : x ≠ F.zero) : F.mul (F.inv x) x = F.one := by
  rw [F.mul_comm, F.mul_inv x hx]

theorem mul_eq_zero {x y : K} (h : F.mul x y = F.zero) : x = F.zero ∨ y = F.zero := by
  by_cases hx : x = F.zero
  · exact Or.inl hx
  · right
    calc y = F.mul F.one y := (F.one_mul y).symm
      _ = F.mul (F.mul (F.inv x) x) y := by rw [inv_mul hx]
      _ = F.mul (F.inv x) (F.mul x y) := F.mul_assoc _ _ _
      _ = F.zero := by rw [h, mul_zero]

def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => F.zero
  | n + 1, f => F.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum (fun i : Fin n => f i.succ))

def finProd : {n : Nat} → (Fin n → K) → K
  | 0, _ => F.one
  | n + 1, f => F.mul (f ⟨0, Nat.zero_lt_succ n⟩) (finProd (fun i : Fin n => f i.succ))

theorem finSum_zero {n : Nat} : finSum (K := K) (n := n) (fun _ => F.zero) = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih => unfold finSum; rw [ih, F.zero_add]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h i.succ)]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => F.add (f i) (g i)) = F.add (finSum f) (finSum g) := by
  induction n with
  | zero => unfold finSum; rw [F.zero_add]
  | succ n ih =>
    unfold finSum; rw [ih]
    rw [F.add_assoc, ← F.add_assoc (g _), F.add_comm (g _) (finSum _), F.add_assoc (finSum _), ← F.add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum (fun i => F.neg (f i)) = F.neg (finSum f) := by
  induction n with
  | zero => unfold finSum; exact neg_zero.symm
  | succ n ih => unfold finSum; rw [ih, neg_add]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => F.mul c (f i)) = F.mul c (finSum f) := by
  induction n with
  | zero => unfold finSum; exact (mul_zero c).symm
  | succ n ih => unfold finSum; rw [ih, F.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => F.mul (f i) c) = F.mul (finSum f) c := by
  induction n with
  | zero => unfold finSum; exact (zero_mul c).symm
  | succ n ih => unfold finSum; rw [ih, right_distrib]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    change F.zero = finSum (fun _ : Fin n => F.zero)
    exact (finSum_zero (K := K) (n := n)).symm
  | succ m ih =>
    change F.add (finSum (fun j => f ⟨0, Nat.zero_lt_succ m⟩ j))
        (finSum (fun i : Fin m => finSum (fun j => f i.succ j))) =
      finSum (fun j => F.add (f ⟨0, Nat.zero_lt_succ m⟩ j) (finSum (fun i : Fin m => f i.succ j)))
    rw [ih, finSum_add]

theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n → K) (h : ∀ i, i ≠ k → f i = F.zero) :
    finSum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    unfold finSum
    cases k using Fin.cases with
    | zero =>
      have hz : finSum (fun i : Fin n => f i.succ) = F.zero := by
        rw [finSum_congr (fun i => h i.succ (Fin.succ_ne_zero i)), finSum_zero]
      rw [hz, add_zero]; rfl
    | succ k' =>
      have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = F.zero := h ⟨0, Nat.zero_lt_succ n⟩ (Fin.succ_ne_zero k').symm
      rw [h0, F.zero_add]
      exact ih k' (fun i => f i.succ) (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

def signK (k : Nat) : K := if k % 2 = 0 then F.one else F.neg F.one

theorem signK_zero : signK (K := K) 0 = F.one := rfl

theorem signK_succ (k : Nat) : signK (K := K) (k + 1) = F.neg (signK k) := by
  unfold signK
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1, neg_neg]

def matMul {n : Nat} (A B : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i j => finSum (fun k => F.mul (A i k) (B k j))

def matId (n : Nat) : Fin n → Fin n → K :=
  fun i j => if i = j then F.one else F.zero

theorem matMul_assoc {n : Nat} (A B C : Fin n → Fin n → K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  calc finSum (fun k => F.mul (finSum (fun l => F.mul (A i l) (B l k))) (C k j))
      = finSum (fun k => finSum (fun l => F.mul (F.mul (A i l) (B l k)) (C k j))) := by
        apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum (fun l => finSum (fun k => F.mul (F.mul (A i l) (B l k)) (C k j))) := finSum_comm _
    _ = finSum (fun l => finSum (fun k => F.mul (A i l) (F.mul (B l k) (C k j)))) := by
        apply finSum_congr; intro l; apply finSum_congr; intro k; exact F.mul_assoc _ _ _
    _ = finSum (fun l => F.mul (A i l) (finSum (fun k => F.mul (B l k) (C k j)))) := by
        apply finSum_congr; intro l; exact finSum_mul_left _ _

theorem matMul_id_left {n : Nat} (A : Fin n → Fin n → K) :
    matMul (matId n) A = A := by
  funext i j
  unfold matMul matId
  rw [finSum_single i _ (fun k hk => by simp [Ne.symm hk, zero_mul])]
  simp [F.one_mul]

theorem matMul_id_right {n : Nat} (A : Fin n → Fin n → K) :
    matMul A (matId n) = A := by
  funext i j
  unfold matMul matId
  rw [finSum_single j _ (fun k hk => by simp [hk, mul_zero])]
  simp [mul_one]

def IsInvertible {n : Nat} (A : Fin n → Fin n → K) : Prop :=
  ∃ B : Fin n → Fin n → K, matMul A B = matId n ∧ matMul B A = matId n

theorem row_nonzero_of_invertible {n : Nat} {A : Fin n → Fin n → K}
    (hinv : IsInvertible A) (i : Fin n) : ∃ j : Fin n, A i j ≠ F.zero := by
  rcases hinv with ⟨B, hAB, _⟩
  exact Classical.byContradiction fun h => by
    have hall : ∀ j, A i j = F.zero := fun j => Classical.byContradiction fun hne => h ⟨j, hne⟩
    have hii : matMul A B i i = matId n i i := by rw [hAB]
    unfold matMul matId at hii
    simp only [ite_true] at hii
    rw [finSum_congr (fun k => by rw [hall k, zero_mul]), finSum_zero] at hii
    exact F.zero_ne_one hii

theorem col_nonzero_of_invertible {n : Nat} {A : Fin n → Fin n → K}
    (hinv : IsInvertible A) (j : Fin n) : ∃ i : Fin n, A i j ≠ F.zero := by
  rcases hinv with ⟨B, _, hBA⟩
  exact Classical.byContradiction fun h => by
    have hall : ∀ i, A i j = F.zero := fun i => Classical.byContradiction fun hne => h ⟨i, hne⟩
    have hjj : matMul B A j j = matId n j j := by rw [hBA]
    unfold matMul matId at hjj
    simp only [ite_true] at hjj
    rw [finSum_congr (fun k => by rw [hall k, mul_zero]), finSum_zero] at hjj
    exact F.zero_ne_one hjj

/-- Minor obtained by deleting row `r` and column `c` from an `(n+1)×(n+1)` matrix. -/
def skipIdx {n : Nat} (r : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

def minor {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → K) (r c : Fin (n + 1)) :
    Fin n → Fin n → K :=
  fun i j => A (skipIdx r i) (skipIdx c j)

/-- Determinant via Laplace expansion along row 0. -/
def det : {n : Nat} → (Fin n → Fin n → K) → K
  | 0, _ => F.one
  | n + 1, A =>
    finSum (fun j : Fin (n + 1) => F.mul (signK j.val) (F.mul (A ⟨0, Nat.zero_lt_succ n⟩ j) (det (minor A ⟨0, Nat.zero_lt_succ n⟩ j))))

/-- Replace row `r` of `A` with `v`. -/
def updateRow {n : Nat} (A : Fin n → Fin n → K) (r : Fin n) (v : Fin n → K) : Fin n → Fin n → K :=
  fun i => if i = r then v else A i

omit F in
theorem minor_zero_updateRow_zero {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → K) (v : Fin (n + 1) → K)
    (j : Fin (n + 1)) :
    minor (updateRow A (0 : Fin (n + 1)) v) ⟨0, Nat.zero_lt_succ n⟩ j = minor A ⟨0, Nat.zero_lt_succ n⟩ j := by
  funext i k
  unfold minor updateRow skipIdx
  simp

omit F in
theorem minor_zero_updateRow_succ {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → K) (r : Fin n)
    (v : Fin (n + 1) → K) (j : Fin (n + 1)) :
    minor (updateRow A r.succ v) ⟨0, Nat.zero_lt_succ n⟩ j =
      updateRow (minor A ⟨0, Nat.zero_lt_succ n⟩ j) r (fun k => v (skipIdx j k)) := by
  funext i k
  unfold minor updateRow skipIdx
  simp only [Nat.not_lt_zero, ite_false]
  by_cases h : i = r
  · subst h
    have heq : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = i.succ := rfl
    simp [heq]
  · have hne : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ≠ r.succ := by
      intro heq; apply h; exact Fin.ext (by have := congrArg Fin.val heq; simp [Fin.succ] at this; exact this)
    simp [h, hne]

theorem det_updateRow_add {n : Nat} (A : Fin n → Fin n → K) (r : Fin n) (u v : Fin n → K) :
    det (updateRow A r (fun j => F.add (u j) (v j))) =
      F.add (det (updateRow A r u)) (det (updateRow A r v)) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    cases r using Fin.cases with
    | zero =>
      unfold det
      rw [← finSum_add]
      apply finSum_congr; intro j
      rw [minor_zero_updateRow_zero, minor_zero_updateRow_zero, minor_zero_updateRow_zero]
      unfold updateRow; simp only [show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 from rfl, ite_true]
      rw [right_distrib, F.left_distrib]
    | succ r' =>
      unfold det
      rw [← finSum_add]
      apply finSum_congr; intro j
      rw [minor_zero_updateRow_succ, minor_zero_updateRow_succ, minor_zero_updateRow_succ]
      rw [ih (minor A ⟨0, Nat.zero_lt_succ n⟩ j) r' (fun k => u (skipIdx j k)) (fun k => v (skipIdx j k))]
      have h0 : updateRow A r'.succ (fun j => F.add (u j) (v j)) ⟨0, Nat.zero_lt_succ n⟩ j = A ⟨0, Nat.zero_lt_succ n⟩ j := by
        unfold updateRow; simp [Ne.symm (Fin.succ_ne_zero r')]
      have h1 : updateRow A r'.succ u ⟨0, Nat.zero_lt_succ n⟩ j = A ⟨0, Nat.zero_lt_succ n⟩ j := by
        unfold updateRow; simp [Ne.symm (Fin.succ_ne_zero r')]
      have h2 : updateRow A r'.succ v ⟨0, Nat.zero_lt_succ n⟩ j = A ⟨0, Nat.zero_lt_succ n⟩ j := by
        unfold updateRow; simp [Ne.symm (Fin.succ_ne_zero r')]
      rw [h0, h1, h2, F.left_distrib, F.left_distrib]

theorem det_updateRow_mul {n : Nat} (A : Fin n → Fin n → K) (r : Fin n) (c : K) (u : Fin n → K) :
    det (updateRow A r (fun j => F.mul c (u j))) = F.mul c (det (updateRow A r u)) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    cases r using Fin.cases with
    | zero =>
      unfold det
      rw [← finSum_mul_left]
      apply finSum_congr; intro j
      rw [minor_zero_updateRow_zero, minor_zero_updateRow_zero]
      unfold updateRow; simp only [show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 from rfl, ite_true]
      rw [F.mul_assoc, ← F.mul_assoc (signK j.val), F.mul_comm (signK j.val) c, F.mul_assoc]
    | succ r' =>
      unfold det
      rw [← finSum_mul_left]
      apply finSum_congr; intro j
      rw [minor_zero_updateRow_succ, minor_zero_updateRow_succ]
      rw [ih (minor A ⟨0, Nat.zero_lt_succ n⟩ j) r' (fun k => u (skipIdx j k))]
      have h0 : updateRow A r'.succ (fun j => F.mul c (u j)) ⟨0, Nat.zero_lt_succ n⟩ j = A ⟨0, Nat.zero_lt_succ n⟩ j := by
        unfold updateRow; simp [Ne.symm (Fin.succ_ne_zero r')]
      have h1 : updateRow A r'.succ u ⟨0, Nat.zero_lt_succ n⟩ j = A ⟨0, Nat.zero_lt_succ n⟩ j := by
        unfold updateRow; simp [Ne.symm (Fin.succ_ne_zero r')]
      rw [h0, h1]
      rw [← F.mul_assoc, ← F.mul_assoc (F.mul _ _), F.mul_comm _ c, F.mul_assoc c, F.mul_assoc (signK j.val)]

/-- Scaling all rows by `r i` multiplies `det` by `finProd r`. -/
theorem det_scale_rows {n : Nat} (r : Fin n → K) (A : Fin n → Fin n → K) :
    det (fun i j => F.mul (r i) (A i j)) = F.mul (finProd r) (det A) := by
  induction n with
  | zero => unfold det finProd; rw [F.one_mul]
  | succ n ih =>
    unfold det finProd
    rw [← finSum_mul_left]
    apply finSum_congr; intro j
    have hmin : minor (fun i k => F.mul (r i) (A i k)) ⟨0, Nat.zero_lt_succ n⟩ j
        = fun i k => F.mul (r i.succ) (minor A ⟨0, Nat.zero_lt_succ n⟩ j i k) := by
      funext i k; unfold minor skipIdx; simp [Fin.succ]
    rw [hmin, ih (fun i => r i.succ) (minor A ⟨0, Nat.zero_lt_succ n⟩ j)]
    -- Rearrange: sign * (r 0 * A 0 j) * (finProd r_tail * det minor) = (r 0 * finProd r_tail) * (sign * (A 0 j * det minor))
    calc F.mul (signK j.val) (F.mul (F.mul (r ⟨0, Nat.zero_lt_succ n⟩) (A ⟨0, Nat.zero_lt_succ n⟩ j))
            (F.mul (finProd (fun i => r i.succ)) (det (minor A ⟨0, Nat.zero_lt_succ n⟩ j))))
        = F.mul (signK j.val) (F.mul (F.mul (r ⟨0, Nat.zero_lt_succ n⟩) (finProd (fun i => r i.succ)))
            (F.mul (A ⟨0, Nat.zero_lt_succ n⟩ j) (det (minor A ⟨0, Nat.zero_lt_succ n⟩ j)))) := by
          congr 1
          rw [F.mul_assoc, ← F.mul_assoc (A _ _), F.mul_comm (A _ _) (finProd _), F.mul_assoc (finProd _), ← F.mul_assoc]
      _ = F.mul (F.mul (r ⟨0, Nat.zero_lt_succ n⟩) (finProd (fun i => r i.succ)))
            (F.mul (signK j.val) (F.mul (A ⟨0, Nat.zero_lt_succ n⟩ j) (det (minor A ⟨0, Nat.zero_lt_succ n⟩ j)))) := by
          rw [← F.mul_assoc, F.mul_comm (signK j.val), F.mul_assoc]

theorem finProd_skipIdx {n : Nat} (c : Fin (n + 1) → K) (j : Fin (n + 1)) :
    F.mul (c j) (finProd (fun k : Fin n => c (skipIdx j k))) = finProd c := by
  induction n with
  | zero =>
    have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := j.isLt; omega)
    subst hj
    change F.mul (c ⟨0, Nat.zero_lt_succ 0⟩) F.one = F.mul (c ⟨0, Nat.zero_lt_succ 0⟩) F.one
    rfl
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      change F.mul (c ⟨0, Nat.zero_lt_succ (n + 1)⟩) (finProd (fun k : Fin (n + 1) => c (skipIdx ⟨0, Nat.zero_lt_succ (n + 1)⟩ k)))
        = F.mul (c ⟨0, Nat.zero_lt_succ (n + 1)⟩) (finProd (fun k : Fin (n + 1) => c k.succ))
      congr 1
    | succ j' =>
      have h0 : skipIdx j'.succ ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
        unfold skipIdx; simp [Fin.succ]
      have hsucc : (fun k : Fin n => c (skipIdx j'.succ k.succ)) = fun k => c (skipIdx j' k).succ := by
        funext k; unfold skipIdx; simp only [Fin.succ]
        by_cases h : k.val < j'.val
        · have h1 : k.val + 1 < j'.val + 1 := by omega
          simp [h, h1]
        · have h1 : ¬ (k.val + 1 < j'.val + 1) := by omega
          simp [h, h1]
      change F.mul (c j'.succ) (F.mul (c (skipIdx j'.succ ⟨0, Nat.zero_lt_succ n⟩))
          (finProd (fun k : Fin n => c (skipIdx j'.succ k.succ))))
        = F.mul (c ⟨0, Nat.zero_lt_succ (n + 1)⟩) (finProd (fun k : Fin (n + 1) => c k.succ))
      rw [h0, hsucc, ← F.mul_assoc, F.mul_comm (c j'.succ) (c ⟨0, Nat.zero_lt_succ (n + 1)⟩),
          F.mul_assoc, ih (fun k => c k.succ) j']

/-- Scaling all columns by `c j` multiplies `det` by `finProd c`. -/
theorem det_scale_cols {n : Nat} (c : Fin n → K) (A : Fin n → Fin n → K) :
    det (fun i j => F.mul (A i j) (c j)) = F.mul (finProd c) (det A) := by
  induction n with
  | zero => unfold det finProd; rw [F.one_mul]
  | succ n ih =>
    unfold det
    rw [← finSum_mul_left]
    apply finSum_congr; intro j
    have hmin : minor (fun i k => F.mul (A i k) (c k)) ⟨0, Nat.zero_lt_succ n⟩ j
        = fun i k => F.mul (minor A ⟨0, Nat.zero_lt_succ n⟩ j i k) (c (skipIdx j k)) := by
      funext i k; rfl
    rw [hmin, ih (fun k => c (skipIdx j k)) (minor A ⟨0, Nat.zero_lt_succ n⟩ j)]
    calc F.mul (signK j.val) (F.mul (F.mul (A ⟨0, Nat.zero_lt_succ n⟩ j) (c j))
            (F.mul (finProd (fun k => c (skipIdx j k))) (det (minor A ⟨0, Nat.zero_lt_succ n⟩ j))))
        = F.mul (signK j.val) (F.mul (F.mul (c j) (finProd (fun k => c (skipIdx j k))))
            (F.mul (A ⟨0, Nat.zero_lt_succ n⟩ j) (det (minor A ⟨0, Nat.zero_lt_succ n⟩ j)))) := by
          congr 1
          rw [F.mul_comm (A _ _) (c j), F.mul_assoc, ← F.mul_assoc (A _ _),
              F.mul_comm (A _ _) (finProd _), F.mul_assoc (finProd _), ← F.mul_assoc]
      _ = F.mul (finProd c) (F.mul (signK j.val)
            (F.mul (A ⟨0, Nat.zero_lt_succ n⟩ j) (det (minor A ⟨0, Nat.zero_lt_succ n⟩ j)))) := by
          rw [finProd_skipIdx c j, ← F.mul_assoc, F.mul_comm (signK j.val), F.mul_assoc]

/-! #### Alternating property, row expansion, adjugate, and multiplicativity of `det` -/

theorem det_id {n : Nat} : det (K := K) (matId n) = F.one := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold det
    rw [finSum_single ⟨0, Nat.zero_lt_succ n⟩ _ (fun j hj => by
      have hne : (0 : Fin (n + 1)) ≠ j := Ne.symm hj
      unfold matId; simp [hne, zero_mul, mul_zero])]
    have hmin : minor (matId (K := K) (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ = matId n := by
      funext i j; unfold minor matId skipIdx; simp [Fin.ext_iff]
    rw [hmin, ih]
    unfold matId signK; simp [F.one_mul]

theorem det_eq_zero_of_row_zero {n : Nat} (A : Fin n → Fin n → K) (r : Fin n)
    (hz : ∀ j, A r j = F.zero) : det A = F.zero := by
  have hA : A = updateRow A r (fun j => F.mul F.zero (A r j)) := by
    funext i j; unfold updateRow
    by_cases h : i = r
    · subst h; simp [hz j, zero_mul]
    · simp [h]
  calc det A = det (updateRow A r (fun j => F.mul F.zero (A r j))) := congrArg det hA
    _ = F.zero := by rw [det_updateRow_mul, zero_mul]

/-- Swap two rows `r1` and `r2` of `A`. -/
def swapRows {n : Nat} (A : Fin n → Fin n → K) (r1 r2 : Fin n) : Fin n → Fin n → K :=
  fun i => if i = r1 then A r2 else if i = r2 then A r1 else A i

theorem skipIdx_lt_comm {n : Nat} (j : Fin (n + 2)) (k : Fin (n + 1)) :
    skipIdx j k ≠ j := by
  unfold skipIdx
  by_cases h : k.val < j.val
  · simp [h]; intro heq; have := congrArg Fin.val heq; simp at this; omega
  · simp [h]; intro heq; have := congrArg Fin.val heq; simp at this; omega

/-- Bijection between pairs `(j, k) : Fin (n+2) × Fin (n+1)` indexing distinct columns `(j, skipIdx j k)`
    and their swapped partner `(j', k')` with `j' = skipIdx j k` and `skipIdx j' k' = j`. -/
def swapColPair {n : Nat} (j : Fin (n + 2)) (k : Fin (n + 1)) : Fin (n + 2) × Fin (n + 1) :=
  (skipIdx j k, if h : k.val < j.val then ⟨j.val - 1, by have := j.isLt; omega⟩ else ⟨j.val, by have := k.isLt; omega⟩)

theorem swapColPair_fst {n : Nat} (j : Fin (n + 2)) (k : Fin (n + 1)) :
    (swapColPair j k).1 = skipIdx j k := rfl

theorem swapColPair_snd_skip {n : Nat} (j : Fin (n + 2)) (k : Fin (n + 1)) :
    skipIdx (swapColPair j k).1 (swapColPair j k).2 = j := by
  unfold swapColPair skipIdx
  apply Fin.ext
  by_cases h : k.val < j.val
  · simp only [h, dite_true, ite_true]
    split <;> simp_all <;> omega
  · simp only [h, dite_false, ite_false]
    split <;> simp_all <;> omega

theorem swapColPair_invol {n : Nat} (j : Fin (n + 2)) (k : Fin (n + 1)) :
    swapColPair (swapColPair j k).1 (swapColPair j k).2 = (j, k) := by
  apply Prod.ext
  · exact swapColPair_snd_skip j k
  · unfold swapColPair skipIdx
    apply Fin.ext
    by_cases h : k.val < j.val
    · simp only [h, dite_true, ite_true]
      split <;> simp_all <;> omega
    · simp only [h, dite_false, ite_false]
      split <;> simp_all <;> omega

theorem swapColPair_sign {n : Nat} (j : Fin (n + 2)) (k : Fin (n + 1)) :
    F.mul (signK (K := K) (swapColPair j k).1.val) (signK (swapColPair j k).2.val) =
      F.neg (F.mul (signK j.val) (signK k.val)) := by
  unfold swapColPair skipIdx signK
  by_cases h : k.val < j.val
  · simp only [h, ite_true]
    have hpar : (k.val + (j.val - 1)) % 2 ≠ (j.val + k.val) % 2 := by omega
    by_cases hj : j.val % 2 = 0 <;> by_cases hk : k.val % 2 = 0
    · have hj1 : (j.val - 1) % 2 ≠ 0 := by omega
      simp [hj, hk, hj1, F.one_mul]
    · have hj1 : (j.val - 1) % 2 ≠ 0 := by omega
      simp [hj, hk, hj1, F.one_mul, mul_neg, neg_mul, neg_neg]
    · have hj1 : (j.val - 1) % 2 = 0 := by omega
      simp [hj, hk, hj1, F.one_mul, neg_mul, neg_neg]
    · have hj1 : (j.val - 1) % 2 = 0 := by omega
      simp [hj, hk, hj1, F.one_mul, mul_neg, neg_mul, neg_neg]
  · simp only [h, ite_false]
    by_cases hj : j.val % 2 = 0 <;> by_cases hk : k.val % 2 = 0
    · have hk1 : (k.val + 1) % 2 ≠ 0 := by omega
      simp [hj, hk, hk1, F.one_mul, neg_mul]
    · have hk1 : (k.val + 1) % 2 = 0 := by omega
      simp [hj, hk, hk1, F.one_mul, neg_neg]
    · have hk1 : (k.val + 1) % 2 ≠ 0 := by omega
      simp [hj, hk, hk1, F.one_mul, mul_neg, neg_mul, neg_neg]
    · have hk1 : (k.val + 1) % 2 = 0 := by omega
      simp [hj, hk, hk1, F.one_mul, mul_neg, neg_mul, neg_neg]

theorem skipIdx_val {n : Nat} (r : Fin (n + 1)) (i : Fin n) :
    (skipIdx r i).val = if i.val < r.val then i.val else i.val + 1 := by
  unfold skipIdx; split <;> rfl

theorem skipIdx_swapColPair_minor {n : Nat} (j : Fin (n + 2)) (k : Fin (n + 1)) (c : Fin n) :
    skipIdx (swapColPair j k).1 (skipIdx (swapColPair j k).2 c) = skipIdx j (skipIdx k c) := by
  apply Fin.ext
  rw [skipIdx_val, skipIdx_val, skipIdx_val, skipIdx_val]
  unfold swapColPair
  dsimp only
  rw [skipIdx_val]
  by_cases h1 : k.val < j.val
  · simp only [h1, dite_true, ite_true]
    by_cases h2 : c.val < j.val - 1 <;> by_cases h3 : c.val < k.val <;> simp only [h2, h3, ite_true, ite_false] <;> (try split) <;> (try split) <;> omega
  · simp only [h1, dite_false, ite_false]
    by_cases h2 : c.val < j.val <;> by_cases h3 : c.val < k.val <;> simp only [h2, h3, ite_true, ite_false] <;> (try split) <;> (try split) <;> omega

/-- Reindexing a double sum over `Fin (n+2) × Fin (n+1)` by the involution `swapColPair`. -/
theorem finSum_swapColPair {n : Nat} (f : Fin (n + 2) → Fin (n + 1) → K) :
    finSum (fun j : Fin (n + 2) => finSum (fun k : Fin (n + 1) => f (swapColPair j k).1 (swapColPair j k).2))
      = finSum (fun j : Fin (n + 2) => finSum (fun k : Fin (n + 1) => f j k)) := by
  -- Express as sum over `j'` of sum over `k'` using indicator Kronecker delta!
  have hinner : ∀ j : Fin (n + 2), ∀ k : Fin (n + 1),
      f (swapColPair j k).1 (swapColPair j k).2 =
        finSum (fun j' : Fin (n + 2) => finSum (fun k' : Fin (n + 1) =>
          if (swapColPair j k).1 = j' ∧ (swapColPair j k).2 = k' then f j' k' else F.zero)) := by
    intro j k
    rw [finSum_single (swapColPair j k).1 _ (fun j' hj' => by
      rw [finSum_congr (g := fun _ => F.zero) (fun k' => by simp [Ne.symm hj']), finSum_zero])]
    rw [finSum_single (swapColPair j k).2 _ (fun k' hk' => by simp [Ne.symm hk'])]
    simp
  rw [finSum_congr (fun j => finSum_congr (fun k => hinner j k))]
  -- Swap sums: ∑ j, ∑ k, ∑ j', ∑ k' = ∑ j', ∑ k', ∑ j, ∑ k
  rw [finSum_congr (fun j => finSum_comm _), finSum_comm _]
  apply finSum_congr; intro j'
  rw [finSum_congr (fun j => finSum_comm _), finSum_comm _]
  apply finSum_congr; intro k'
  -- Now ∑ j, ∑ k, if swapColPair j k = (j', k') then f j' k' else 0 = f j' k'
  rw [finSum_single (swapColPair j' k').1 _ (fun j hj => by
    rw [finSum_congr (g := fun _ => F.zero) (fun k => by
      have hne : ¬ ((swapColPair j k).1 = j' ∧ (swapColPair j k).2 = k') := by
        intro ⟨h1, h2⟩
        apply hj
        have hin := swapColPair_invol j k
        rw [h1, h2] at hin
        exact (Prod.mk.inj hin).1.symm
      simp [hne]), finSum_zero])]
  rw [finSum_single (swapColPair j' k').2 _ (fun k hk => by
    have hne : ¬ ((swapColPair (swapColPair j' k').1 k).1 = j' ∧ (swapColPair (swapColPair j' k').1 k).2 = k') := by
      intro ⟨h1, h2⟩
      apply hk
      have hin := swapColPair_invol (swapColPair j' k').1 k
      rw [h1, h2] at hin
      exact (Prod.mk.inj hin).2.symm
    simp [hne])]
  have hin := swapColPair_invol j' k'
  have h1 : (swapColPair (swapColPair j' k').1 (swapColPair j' k').2).1 = j' := by rw [hin]
  have h2 : (swapColPair (swapColPair j' k').1 (swapColPair j' k').2).2 = k' := by rw [hin]
  simp [h1, h2]

/-- Double expansion of `det` along rows `0` and `1` for `(n+2)×(n+2)` matrices. -/
theorem det_expand_01 {n : Nat} (A : Fin (n + 2) → Fin (n + 2) → K) :
    det A = finSum (fun j : Fin (n + 2) => finSum (fun k : Fin (n + 1) =>
      F.mul (F.mul (signK j.val) (signK k.val))
        (F.mul (F.mul (A ⟨0, by omega⟩ j) (A ⟨1, by omega⟩ (skipIdx j k)))
          (det (minor (minor A ⟨0, by omega⟩ j) ⟨0, by omega⟩ k))))) := by
  change finSum (fun j : Fin (n + 2) => F.mul (signK j.val) (F.mul (A ⟨0, by omega⟩ j)
      (finSum (fun k : Fin (n + 1) => F.mul (signK k.val)
        (F.mul (minor A ⟨0, by omega⟩ j ⟨0, by omega⟩ k)
          (det (minor (minor A ⟨0, by omega⟩ j) ⟨0, by omega⟩ k))))))) = _
  apply finSum_congr; intro j
  rw [← finSum_mul_left, ← finSum_mul_left]
  apply finSum_congr; intro k
  have hm : minor A ⟨0, by omega⟩ j ⟨0, by omega⟩ k = A ⟨1, by omega⟩ (skipIdx j k) := by
    unfold minor skipIdx; simp
  rw [hm]
  -- Rearrange 5-fold product
  rw [F.mul_assoc (signK j.val), F.mul_assoc (A ⟨0, by omega⟩ j)]
  congr 1
  rw [← F.mul_assoc (A ⟨0, by omega⟩ j), F.mul_comm (A ⟨0, by omega⟩ j) (signK k.val), F.mul_assoc]

/-- Swapping rows 0 and 1 negates `det`. -/
theorem det_swap01 {n : Nat} (A : Fin (n + 2) → Fin (n + 2) → K) :
    det (swapRows A ⟨0, by omega⟩ ⟨1, by omega⟩) = F.neg (det A) := by
  rw [det_expand_01, det_expand_01, ← finSum_neg]
  rw [← finSum_swapColPair]
  apply finSum_congr; intro j
  rw [← finSum_neg]
  apply finSum_congr; intro k
  have h0 : swapRows A ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ (swapColPair j k).1 = A ⟨1, by omega⟩ (skipIdx j k) := by
    unfold swapRows; simp [swapColPair_fst]
  have h1 : swapRows A ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ (skipIdx (swapColPair j k).1 (swapColPair j k).2) = A ⟨0, by omega⟩ j := by
    rw [swapColPair_snd_skip]
    unfold swapRows; simp
  have hmin : minor (minor (swapRows A ⟨0, by omega⟩ ⟨1, by omega⟩) ⟨0, by omega⟩ (swapColPair j k).1) ⟨0, by omega⟩ (swapColPair j k).2
      = minor (minor A ⟨0, by omega⟩ j) ⟨0, by omega⟩ k := by
    funext r c
    unfold minor
    rw [skipIdx_swapColPair_minor]
    unfold skipIdx swapRows
    simp only [Nat.not_lt_zero, ite_false]
    have hr0 : (⟨r.val + 1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hr1 : (⟨r.val + 1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    simp only [hr0, hr1, ite_false]
  rw [h0, h1, hmin, swapColPair_sign, neg_mul, F.mul_comm (A ⟨1, by omega⟩ (skipIdx j k)) (A ⟨0, by omega⟩ j)]

/-- If row 0 equals row 1, then `det A = 0` (valid in ALL characteristics including char 2!). -/
theorem det_eq_zero_of_row0_eq_row1 {n : Nat} (A : Fin (n + 2) → Fin (n + 2) → K)
    (heq : A ⟨0, by omega⟩ = A ⟨1, by omega⟩) : det A = F.zero := by
  -- Split the sum into pairs `(j, k)` with `j < skipIdx j k` and `skipIdx j k < j`, which cancel!
  let T : Fin (n + 2) → Fin (n + 1) → K := fun j k =>
    F.mul (F.mul (signK j.val) (signK k.val))
      (F.mul (F.mul (A ⟨0, by omega⟩ j) (A ⟨1, by omega⟩ (skipIdx j k)))
        (det (minor (minor A ⟨0, by omega⟩ j) ⟨0, by omega⟩ k)))
  have hT_swap : ∀ j k, T (swapColPair j k).1 (swapColPair j k).2 = F.neg (T j k) := by
    intro j k
    dsimp only [T]
    have hmin : minor (minor A ⟨0, by omega⟩ (swapColPair j k).1) ⟨0, by omega⟩ (swapColPair j k).2
        = minor (minor A ⟨0, by omega⟩ j) ⟨0, by omega⟩ k := by
      funext r c; unfold minor; rw [skipIdx_swapColPair_minor]
    rw [hmin, swapColPair_snd_skip, swapColPair_sign, swapColPair_fst, neg_mul]
    rw [← heq, F.mul_comm (A ⟨0, by omega⟩ (skipIdx j k)) (A ⟨0, by omega⟩ j)]
  -- Split T = T_lt + T_gt where T_lt keeps k.val ≥ j.val (i.e. j < skipIdx j k) and T_gt keeps k.val < j.val
  let Tlt : Fin (n + 2) → Fin (n + 1) → K := fun j k => if j.val < (skipIdx j k).val then T j k else F.zero
  let Tgt : Fin (n + 2) → Fin (n + 1) → K := fun j k => if (skipIdx j k).val < j.val then T j k else F.zero
  have hsplit : ∀ j k, T j k = F.add (Tlt j k) (Tgt j k) := by
    intro j k
    have hne : (skipIdx j k).val ≠ j.val := fun h => skipIdx_lt_comm j k (Fin.ext h)
    dsimp only [Tlt, Tgt]
    by_cases h : j.val < (skipIdx j k).val
    · have h2 : ¬ ((skipIdx j k).val < j.val) := by omega
      simp [h, h2, add_zero]
    · have h2 : (skipIdx j k).val < j.val := by omega
      simp [h, h2, F.zero_add]
  have hgt_eq : finSum (fun j => finSum (fun k => Tgt j k))
      = F.neg (finSum (fun j => finSum (fun k => Tlt j k))) := by
    rw [← finSum_swapColPair Tgt, ← finSum_neg]
    apply finSum_congr; intro j
    rw [← finSum_neg]
    apply finSum_congr; intro k
    dsimp only [Tgt, Tlt]
    rw [swapColPair_snd_skip]
    have hfst : (swapColPair j k).1 = skipIdx j k := rfl
    by_cases h : j.val < (skipIdx j k).val
    · have h' : j.val < (swapColPair j k).1.val := by rw [hfst]; exact h
      simp only [h, h', ite_true]
      exact hT_swap j k
    · have h' : ¬ (j.val < (swapColPair j k).1.val) := by rw [hfst]; exact h
      simp only [h, h', ite_false, neg_zero]
  rw [det_expand_01]
  change finSum (fun j => finSum (fun k => T j k)) = F.zero
  rw [finSum_congr (fun j => finSum_congr (fun k => hsplit j k))]
  rw [finSum_congr (fun j => finSum_add _ _), finSum_add, hgt_eq, F.add_neg]

/-- Swapping any two adjacent rows `i` and `i+1` negates `det`. -/
theorem det_swap_adj {n : Nat} (A : Fin n → Fin n → K) (i : Nat) (hi : i + 1 < n) :
    det (swapRows A ⟨i, by omega⟩ ⟨i + 1, hi⟩) = F.neg (det A) := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero =>
      cases m with
      | zero => omega
      | succ k => exact det_swap01 A
    | succ i' =>
      unfold det
      rw [← finSum_neg]
      apply finSum_congr; intro j
      have hrow0 : swapRows A ⟨i' + 1, by omega⟩ ⟨i' + 2, hi⟩ ⟨0, Nat.zero_lt_succ m⟩ j
          = A ⟨0, Nat.zero_lt_succ m⟩ j := by
        unfold swapRows
        have h1 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨i' + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have h2 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨i' + 2, hi⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp only [h1, h2, ite_false]
      have hmin : minor (swapRows A ⟨i' + 1, by omega⟩ ⟨i' + 2, hi⟩) ⟨0, Nat.zero_lt_succ m⟩ j
          = swapRows (minor A ⟨0, Nat.zero_lt_succ m⟩ j) ⟨i', by omega⟩ ⟨i' + 1, by omega⟩ := by
        funext r c
        unfold minor swapRows skipIdx
        simp only [Nat.not_lt_zero, ite_false]
        by_cases hr1 : r = ⟨i', by omega⟩
        · subst hr1
          have heq : (⟨i' + 1, by omega⟩ : Fin (m + 1)) = ⟨i' + 1, by omega⟩ := rfl
          simp [heq]
        · have hne1 : (⟨r.val + 1, by omega⟩ : Fin (m + 1)) ≠ ⟨i' + 1, by omega⟩ := by
            intro h; apply hr1; exact Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)
          by_cases hr2 : r = ⟨i' + 1, by omega⟩
          · subst hr2
            have heq : (⟨i' + 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨i' + 2, hi⟩ := rfl
            simp [hne1, heq]
          · have hne2 : (⟨r.val + 1, by omega⟩ : Fin (m + 1)) ≠ ⟨i' + 2, hi⟩ := by
              intro h; apply hr2; exact Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)
            simp [hr1, hr2, hne1, hne2]
      rw [hrow0, hmin, ih (minor A ⟨0, Nat.zero_lt_succ m⟩ j) i' (by omega), mul_neg, mul_neg]

/-- If two adjacent rows `i` and `i+1` are equal, then `det A = 0`. -/
theorem det_eq_zero_of_adj_eq {n : Nat} (A : Fin n → Fin n → K) (i : Nat) (hi : i + 1 < n)
    (heq : A ⟨i, by omega⟩ = A ⟨i + 1, hi⟩) : det A = F.zero := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero =>
      cases m with
      | zero => omega
      | succ k => exact det_eq_zero_of_row0_eq_row1 A heq
    | succ i' =>
      unfold det
      rw [finSum_congr (fun j => by
        have hmin_eq : minor A ⟨0, Nat.zero_lt_succ m⟩ j ⟨i', by omega⟩
            = minor A ⟨0, Nat.zero_lt_succ m⟩ j ⟨i' + 1, by omega⟩ := by
          funext c; unfold minor skipIdx; simp only [Nat.not_lt_zero, ite_false]
          exact congrFun heq (skipIdx j c)
        rw [ih (minor A ⟨0, Nat.zero_lt_succ m⟩ j) i' (by omega) hmin_eq, mul_zero, mul_zero])]
      exact finSum_zero

/-- Move row `r` down to row `0` by `r` adjacent swaps; its rows are `row 0 = A r`, `row (i+1) = A (skipIdx r i)`. -/
def moveRowToZero {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → K) (r : Fin (n + 1)) :
    Fin (n + 1) → Fin (n + 1) → K :=
  fun i => if i.val = 0 then A r else if i.val ≤ r.val then A ⟨i.val - 1, by omega⟩ else A i

omit F in
theorem moveRowToZero_zero {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → K) :
    moveRowToZero A ⟨0, Nat.zero_lt_succ n⟩ = A := by
  funext i j; unfold moveRowToZero
  by_cases h : i.val = 0
  · simp [h]; congr 1; exact Fin.ext h.symm
  · have h2 : ¬ (i.val ≤ 0) := by omega
    simp [h, h2]

omit F in
theorem moveRowToZero_step {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → K) (k : Nat) (hk : k + 1 < n + 1) :
    moveRowToZero A ⟨k + 1, hk⟩ = moveRowToZero (swapRows A ⟨k, by omega⟩ ⟨k + 1, hk⟩) ⟨k, by omega⟩ := by
  funext i j; unfold moveRowToZero swapRows
  by_cases hi0 : i.val = 0
  · simp [hi0]
  · simp only [hi0, ite_false]
    by_cases hle : i.val ≤ k
    · have hle1 : i.val ≤ k + 1 := by omega
      have hne1 : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨k, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne2 : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hle, hle1, hne1, hne2]
    · by_cases heq : i.val = k + 1
      · have hi_eq : i = ⟨k + 1, hk⟩ := Fin.ext heq
        have hne1 : (⟨k + 1, hk⟩ : Fin (n + 1)) ≠ ⟨k, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hnk : ¬ (k + 1 ≤ k) := by omega
        simp [hi_eq, hne1, hnk]
      · have hle1 : ¬ (i.val ≤ k + 1) := by omega
        have hne1 : i ≠ ⟨k, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
        have hne2 : i ≠ ⟨k + 1, hk⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hle, hle1, hne1, hne2]

theorem det_moveRowToZero {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → K) (r : Fin (n + 1)) :
    det (moveRowToZero A r) = F.mul (signK r.val) (det A) := by
  rcases r with ⟨rval, hr⟩
  induction rval generalizing A with
  | zero =>
    rw [moveRowToZero_zero, signK_zero, F.one_mul]
  | succ k ih =>
    rw [moveRowToZero_step A k hr, ih (swapRows A ⟨k, by omega⟩ ⟨k + 1, hr⟩) (by omega)]
    rw [det_swap_adj A k hr, mul_neg, signK_succ, neg_mul]

omit F in
theorem minor_moveRowToZero {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → K) (r j : Fin (n + 1)) :
    minor (moveRowToZero A r) ⟨0, Nat.zero_lt_succ n⟩ j = minor A r j := by
  funext i c
  unfold minor moveRowToZero skipIdx
  simp only [Nat.not_lt_zero, ite_false]
  have hne0 : (⟨i.val + 1, by omega⟩ : Fin (n + 1)).val ≠ 0 := by simp
  simp only [hne0, ite_false]
  by_cases h : i.val < r.val
  · have hle : i.val + 1 ≤ r.val := by omega
    simp [h, hle]
  · have hle : ¬ (i.val + 1 ≤ r.val) := by omega
    simp [h, hle]

/-- Laplace expansion along ANY row `r`. -/
theorem det_row_expand {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → K) (r : Fin (n + 1)) :
    det A = finSum (fun j : Fin (n + 1) =>
      F.mul (signK (r.val + j.val)) (F.mul (A r j) (det (minor A r j)))) := by
  have hsign_sq : ∀ k : Nat, F.mul (signK (K := K) k) (signK k) = F.one := by
    intro k; unfold signK
    by_cases h : k % 2 = 0
    · simp [h, F.one_mul]
    · simp [h, mul_neg, neg_mul, F.one_mul, neg_neg]
  have hsign_add : ∀ a b : Nat, F.mul (signK (K := K) a) (signK b) = signK (a + b) := by
    intro a b; unfold signK
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
    · have hab : (a + b) % 2 = 0 := by omega
      simp [ha, hb, hab, F.one_mul]
    · have hab : (a + b) % 2 ≠ 0 := by omega
      simp [ha, hb, hab, F.one_mul]
    · have hab : (a + b) % 2 ≠ 0 := by omega
      simp [ha, hb, hab, neg_mul, F.one_mul]
    · have hab : (a + b) % 2 = 0 := by omega
      simp [ha, hb, hab, mul_neg, neg_mul, F.one_mul, neg_neg]
  calc det A = F.mul (signK r.val) (F.mul (signK r.val) (det A)) := by
        rw [← F.mul_assoc, hsign_sq, F.one_mul]
    _ = F.mul (signK r.val) (det (moveRowToZero A r)) := by rw [det_moveRowToZero]
    _ = finSum (fun j : Fin (n + 1) =>
          F.mul (signK r.val) (F.mul (signK j.val)
            (F.mul (moveRowToZero A r ⟨0, Nat.zero_lt_succ n⟩ j)
              (det (minor (moveRowToZero A r) ⟨0, Nat.zero_lt_succ n⟩ j))))) := by
        exact (finSum_mul_left (signK r.val) _).symm
    _ = finSum (fun j : Fin (n + 1) =>
          F.mul (signK (r.val + j.val)) (F.mul (A r j) (det (minor A r j)))) := by
        apply finSum_congr; intro j
        rw [minor_moveRowToZero, ← F.mul_assoc, hsign_add]
        have h0 : moveRowToZero A r ⟨0, Nat.zero_lt_succ n⟩ j = A r j := by
          unfold moveRowToZero; simp
        rw [h0]

/-- If ANY two distinct rows `r1 ≠ r2` of `A` are equal, then `det A = 0`. -/
theorem det_eq_zero_of_eq_rows {n : Nat} (A : Fin n → Fin n → K) {r1 r2 : Fin n}
    (hne : r1 ≠ r2) (heq : A r1 = A r2) : det A = F.zero := by
  -- WLOG r1.val < r2.val (else swap r1, r2)
  have hlt_case : ∀ (a b : Fin n), a.val < b.val → A a = A b → det A = F.zero := by
    intro a b hlt hab
    cases n with
    | zero => exact Fin.elim0 a
    | succ m =>
      -- Move row `b` to row `0`, then row `a` is at index `a.val + 1`; better: move `a` to `0`, then `b` is at `b.val`, then move `b` to `1`!
      -- Even simpler: prove by induction on `b.val - a.val` using `det_swap_adj`!
      have hdist : ∀ d : Nat, ∀ (M : Fin (m + 1) → Fin (m + 1) → K) (x y : Fin (m + 1)),
          x.val < y.val → y.val - x.val = d → M x = M y → det M = F.zero := by
        intro d
        induction d with
        | zero => intro M x y hxy h0; omega
        | succ d' ih =>
          intro M x y hxy hd hM
          cases d' with
          | zero =>
            have hy : y = ⟨x.val + 1, by omega⟩ := Fin.ext (by simp; omega)
            rw [hy] at hM
            exact det_eq_zero_of_adj_eq M x.val (by omega) hM
          | succ d'' =>
            have hswap := det_swap_adj M x.val (by omega)
            have hM' : swapRows M ⟨x.val, by omega⟩ ⟨x.val + 1, by omega⟩ ⟨x.val + 1, by omega⟩
                = swapRows M ⟨x.val, by omega⟩ ⟨x.val + 1, by omega⟩ y := by
              unfold swapRows
              have hne1 : (⟨x.val + 1, by omega⟩ : Fin (m + 1)) ≠ ⟨x.val, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this
              have hy1 : y ≠ ⟨x.val, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              have hy2 : y ≠ ⟨x.val + 1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              simp [hne1, hy1, hy2, hM]
            have hz : det (swapRows M ⟨x.val, by omega⟩ ⟨x.val + 1, by omega⟩) = F.zero :=
              ih (swapRows M ⟨x.val, by omega⟩ ⟨x.val + 1, by omega⟩) ⟨x.val + 1, by omega⟩ y
                (by dsimp; omega) (by dsimp; omega) hM'
            rw [hswap] at hz
            calc det M = F.neg (F.neg (det M)) := (neg_neg _).symm
              _ = F.neg F.zero := by rw [hz]
              _ = F.zero := neg_zero
      exact hdist (b.val - a.val) A a b hlt rfl hab
  by_cases h : r1.val < r2.val
  · exact hlt_case r1 r2 h heq
  · have h2 : r2.val < r1.val := by
      have : r1.val ≠ r2.val := fun he => hne (Fin.ext he)
      omega
    exact hlt_case r2 r1 h2 heq.symm

/-- Adding `c • row r1` to `row r2` (`r1 ≠ r2`) preserves `det`. -/
theorem det_add_row_mul {n : Nat} (A : Fin n → Fin n → K) {r1 r2 : Fin n} (hne : r1 ≠ r2) (c : K) :
    det (updateRow A r2 (fun j => F.add (A r2 j) (F.mul c (A r1 j)))) = det A := by
  rw [det_updateRow_add, det_updateRow_mul]
  have h1 : updateRow A r2 (A r2) = A := by
    funext i j; unfold updateRow; split <;> simp_all
  have h2 : det (updateRow A r2 (A r1)) = F.zero := by
    apply det_eq_zero_of_eq_rows _ hne
    unfold updateRow; simp [hne]
  rw [h1, h2, mul_zero, add_zero]

/-- Adjugate matrix `adj A`. -/
def adj {n : Nat} (A : Fin n → Fin n → K) : Fin n → Fin n → K :=
  match n with
  | 0 => fun i => Fin.elim0 i
  | _ + 1 => fun i j => F.mul (signK (i.val + j.val)) (det (minor A j i))

/-- Fundamental adjugate identity: `A * adj A = det A • I`. -/
theorem matMul_adj {n : Nat} (A : Fin n → Fin n → K) (i k : Fin n) :
    matMul A (adj A) i k = if i = k then det A else F.zero := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    unfold matMul adj
    have hsum : finSum (fun j : Fin (m + 1) => F.mul (A i j) (F.mul (signK (j.val + k.val)) (det (minor A k j))))
        = det (updateRow A k (A i)) := by
      rw [det_row_expand (updateRow A k (A i)) k]
      apply finSum_congr; intro j
      have hrow : updateRow A k (A i) k j = A i j := by unfold updateRow; simp
      have hmin : minor (updateRow A k (A i)) k j = minor A k j := by
        funext r c; unfold minor updateRow
        have hne : skipIdx k r ≠ k := by
          unfold skipIdx; by_cases h : r.val < k.val
          · simp [h]; intro he; have := congrArg Fin.val he; simp at this; omega
          · simp [h]; intro he; have := congrArg Fin.val he; simp at this; omega
        simp [hne]
      rw [hrow, hmin, Nat.add_comm k.val j.val, ← F.mul_assoc, F.mul_comm (A i j) (signK (j.val + k.val)), F.mul_assoc]
    rw [hsum]
    by_cases hik : i = k
    · subst hik
      have hup : updateRow A i (A i) = A := by funext r c; unfold updateRow; split <;> simp_all
      simp [hup]
    · simp only [hik, ite_false]
      apply det_eq_zero_of_eq_rows _ hik
      unfold updateRow; simp [hik]

/-- Swapping ANY two distinct rows `r1 ≠ r2` negates `det`. -/
theorem det_swap_rows {n : Nat} (A : Fin n → Fin n → K) {r1 r2 : Fin n} (hne : r1 ≠ r2) :
    det (swapRows A r1 r2) = F.neg (det A) := by
  -- Use bilinearity + alternating: det(u + v, u + v) = 0 => det(u, v) + det(v, u) = 0!
  let B := updateRow (updateRow A r1 (fun j => F.add (A r1 j) (A r2 j)))
             r2 (fun j => F.add (A r1 j) (A r2 j))
  have hB0 : det B = F.zero := by
    apply det_eq_zero_of_eq_rows B hne
    unfold B updateRow; simp [hne]
  have hB_exp : det B = F.add (det A) (det (swapRows A r1 r2)) := by
    unfold B
    rw [det_updateRow_add]
    have h1 : updateRow (updateRow A r1 (fun j => F.add (A r1 j) (A r2 j))) r2 (A r1)
        = updateRow (updateRow A r2 (A r1)) r1 (fun j => F.add (A r1 j) (A r2 j)) := by
      funext i j; unfold updateRow
      by_cases h1 : i = r2 <;> by_cases h2 : i = r1 <;> simp_all
    have h2 : updateRow (updateRow A r1 (fun j => F.add (A r1 j) (A r2 j))) r2 (A r2)
        = updateRow A r1 (fun j => F.add (A r1 j) (A r2 j)) := by
      funext i j; unfold updateRow
      by_cases h1 : i = r2 <;> by_cases h2 : i = r1 <;> simp_all
    rw [h1, h2, det_updateRow_add, det_updateRow_add]
    have hz1 : det (updateRow (updateRow A r2 (A r1)) r1 (A r1)) = F.zero := by
      apply det_eq_zero_of_eq_rows _ hne; unfold updateRow; simp
    have hz2 : det (updateRow A r1 (A r2)) = F.zero := by
      apply det_eq_zero_of_eq_rows _ hne; unfold updateRow; simp
    have hA : updateRow A r1 (A r1) = A := by funext i j; unfold updateRow; split <;> simp_all
    have hS : updateRow (updateRow A r2 (A r1)) r1 (A r2) = swapRows A r1 r2 := by
      funext i j; unfold updateRow swapRows
      by_cases h1 : i = r1 <;> by_cases h2 : i = r2 <;> simp_all
    rw [hz1, hz2, hA, hS, F.zero_add, add_zero, F.add_comm]
  rw [hB_exp] at hB0
  exact neg_eq_of_add_eq_zero hB0

/-- Row operations commute with right multiplication by `B`:
    if `det(A * B) = det A * det B` holds after an elementary row operation on `A`, it holds for `A`. -/
theorem matMul_swapRows {n : Nat} (A B : Fin n → Fin n → K) (r1 r2 : Fin n) :
    matMul (swapRows A r1 r2) B = swapRows (matMul A B) r1 r2 := by
  funext i j; unfold matMul swapRows
  by_cases h1 : i = r1
  · simp [h1]
  · by_cases h2 : i = r2
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem matMul_scaleRow {n : Nat} (A B : Fin n → Fin n → K) (r : Fin n) (c : K) :
    matMul (updateRow A r (fun k => F.mul c (A r k))) B
      = updateRow (matMul A B) r (fun j => F.mul c (matMul A B r j)) := by
  funext i j; unfold matMul updateRow
  by_cases h : i = r
  · subst h; simp only [ite_true]
    rw [← finSum_mul_left]; apply finSum_congr; intro k; exact F.mul_assoc _ _ _
  · simp [h]

theorem matMul_addRow {n : Nat} (A B : Fin n → Fin n → K) (r1 r2 : Fin n) (c : K) :
    matMul (updateRow A r2 (fun k => F.add (A r2 k) (F.mul c (A r1 k)))) B
      = updateRow (matMul A B) r2 (fun j => F.add (matMul A B r2 j) (F.mul c (matMul A B r1 j))) := by
  funext i j; unfold matMul updateRow
  by_cases h : i = r2
  · subst h; simp only [ite_true]
    rw [← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro k; rw [right_distrib, F.mul_assoc]
  · simp [h]

/-- Helper: clear column `c` in all rows `< m` (except `r`) by adding multiples of row `r`. -/
theorem det_mul_clear_rows {n : Nat} (B : Fin n → Fin n → K) (r c : Fin n)
    (M : Fin n → Fin n → K) (hr : M r c = F.one)
    (hrow_r_zero : ∀ j : Fin n, j.val < c.val → M r j = F.zero) :
    ∀ (m : Nat) (_hm : m ≤ n),
    (∀ M' : Fin n → Fin n → K,
      (∀ i j, j.val < c.val → M' i j = M i j) →
      (M' r = M r) →
      (∀ i : Fin n, i.val < m → i ≠ r → M' i c = F.zero) →
      (∀ i : Fin n, m ≤ i.val → M' i = M i) →
      det (matMul M' B) = F.mul (det M') (det B)) →
    det (matMul M B) = F.mul (det M) (det B) := by
  intro m
  induction m generalizing M with
  | zero =>
    intro _ hcont
    exact hcont M (fun _ _ _ => rfl) rfl (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ _ => rfl)
  | succ m' ih =>
    intro hm hcont
    let rowIdx : Fin n := ⟨m', by omega⟩
    by_cases hrr : rowIdx = r
    · apply ih M hr hrow_r_zero (by omega)
      intro M' hlt hMr hclr hge
      apply hcont M' hlt hMr
      · intro i hi hne
        by_cases him : i.val < m'
        · exact hclr i him hne
        · exfalso; apply hne
          have : i = rowIdx := Fin.ext (by simp [rowIdx]; omega)
          rw [this, hrr]
      · intro i hi; exact hge i (by omega)
    · let coef := F.neg (M rowIdx c)
      let M1 := updateRow M rowIdx (fun j => F.add (M rowIdx j) (F.mul coef (M r j)))
      have hdet_M1 : det M1 = det M := det_add_row_mul M (Ne.symm hrr) coef
      have hdet_MB1 : det (matMul M1 B) = det (matMul M B) := by
        rw [matMul_addRow]
        exact det_add_row_mul (matMul M B) (Ne.symm hrr) coef
      rw [← hdet_M1, ← hdet_MB1]
      have hM1_r : M1 r = M r := by
        funext j; unfold M1 updateRow; simp [Ne.symm hrr]
      have hM1_rc : M1 r c = F.one := by rw [hM1_r]; exact hr
      have hM1_rz : ∀ j : Fin n, j.val < c.val → M1 r j = F.zero := by
        intro j hj; rw [hM1_r]; exact hrow_r_zero j hj
      have hM1_lt : ∀ i j : Fin n, j.val < c.val → M1 i j = M i j := by
        intro i j hj; unfold M1 updateRow
        by_cases hi : i = rowIdx
        · subst hi; simp only [ite_true]; rw [hrow_r_zero j hj, mul_zero, add_zero]
        · simp [hi]
      have hM1_clr : M1 rowIdx c = F.zero := by
        unfold M1 updateRow; simp only [ite_true]
        rw [hr, mul_one]; exact F.add_neg _
      apply ih M1 hM1_rc hM1_rz (by omega)
      intro M' hlt hMr hclr hge
      apply hcont M'
      · intro i j hj; rw [hlt i j hj, hM1_lt i j hj]
      · rw [hMr, hM1_r]
      · intro i hi hne
        by_cases him : i.val < m'
        · exact hclr i him hne
        · have hi_eq : i = rowIdx := Fin.ext (by simp [rowIdx]; omega)
          rw [hi_eq, hge rowIdx (by simp [rowIdx])]
          exact hM1_clr
      · intro i hi
        rw [hge i (by omega)]
        unfold M1 updateRow
        have hne : i ≠ rowIdx := by intro h; subst h; simp [rowIdx] at hi; omega
        simp [hne]

/-- Multiplicativity of determinant: `det (A * B) = det A * det B`, proved by Gaussian elimination on `A`. -/
theorem det_mul {n : Nat} (A B : Fin n → Fin n → K) :
    det (matMul A B) = F.mul (det A) (det B) := by
  have hgauss : ∀ (d : Nat) (c r : Nat) (hc : c + d = n) (hr : r ≤ c) (M : Fin n → Fin n → K),
      (∀ (i j : Fin n), r ≤ i.val → j.val < c → M i j = F.zero) →
      (r = c → ∀ (i j : Fin n), j.val < c → M i j = if i = j then F.one else F.zero) →
      det (matMul M B) = F.mul (det M) (det B) := by
    intro d
    induction d with
    | zero =>
      intro c r hc hr M hzero hid
      have hcn : c = n := by omega
      by_cases hrn : r < n
      · have hrow0 : ∀ j : Fin n, M ⟨r, hrn⟩ j = F.zero := fun j =>
          hzero ⟨r, hrn⟩ j (Nat.le_refl r) (by omega)
        have hM0 : det M = F.zero := det_eq_zero_of_row_zero M ⟨r, hrn⟩ hrow0
        have hMB0 : det (matMul M B) = F.zero := by
          apply det_eq_zero_of_row_zero (matMul M B) ⟨r, hrn⟩
          intro j; unfold matMul
          rw [finSum_congr (g := fun _ => F.zero) (fun k => by rw [hrow0 k, zero_mul]), finSum_zero]
        rw [hM0, hMB0, zero_mul]
      · have hreq : r = c := by omega
        have hMid : M = matId n := by
          funext i j; exact hid hreq i j (by omega)
        rw [hMid, matMul_id_left, det_id, F.one_mul]
    | succ d' ih =>
      intro c r hc hr M hzero hid
      let cIdx : Fin n := ⟨c, by omega⟩
      by_cases hpiv : ∃ i : Fin n, r ≤ i.val ∧ M i cIdx ≠ F.zero
      · rcases hpiv with ⟨pIdx, hp_ge, hp_ne⟩
        let rIdx : Fin n := ⟨r, by omega⟩
        -- Step 1: swap row pIdx and row rIdx (if pIdx ≠ rIdx)
        have hstep1 : ∀ M1 : Fin n → Fin n → K,
            M1 rIdx cIdx ≠ F.zero →
            (∀ (i j : Fin n), r ≤ i.val → j.val < c → M1 i j = F.zero) →
            (r = c → ∀ (i j : Fin n), j.val < c → M1 i j = if i = j then F.one else F.zero) →
            det (matMul M1 B) = F.mul (det M1) (det B) := by
          intro M1 hne1 hzero1 hid1
          -- Step 2: scale row rIdx by inv (M1 rIdx cIdx)
          let s := F.inv (M1 rIdx cIdx)
          let M2 := updateRow M1 rIdx (fun j => F.mul s (M1 rIdx j))
          have hs_ne : s ≠ F.zero := by
            intro hs0
            have h1 := F.mul_inv (M1 rIdx cIdx) hne1
            change F.mul (M1 rIdx cIdx) s = F.one at h1
            rw [hs0, mul_zero] at h1
            exact F.zero_ne_one h1
          have hdet2 : det M2 = F.mul s (det M1) := by
            have := det_updateRow_mul M1 rIdx s (M1 rIdx)
            have hup : updateRow M1 rIdx (M1 rIdx) = M1 := by
              funext i j; unfold updateRow; split <;> simp_all
            rw [hup] at this; exact this
          have hdetMB2 : det (matMul M2 B) = F.mul s (det (matMul M1 B)) := by
            rw [matMul_scaleRow]
            have := det_updateRow_mul (matMul M1 B) rIdx s (matMul M1 B rIdx)
            have hup : updateRow (matMul M1 B) rIdx (matMul M1 B rIdx) = matMul M1 B := by
              funext i j; unfold updateRow; split <;> simp_all
            rw [hup] at this; exact this
          have hM2_rc : M2 rIdx cIdx = F.one := by
            unfold M2 updateRow; simp only [ite_true]; exact inv_mul hne1
          have hM2_rz : ∀ j : Fin n, j.val < c → M2 rIdx j = F.zero := by
            intro j hj; unfold M2 updateRow; simp only [ite_true]
            rw [hzero1 rIdx j (Nat.le_refl r) hj, mul_zero]
          have hM2_eq : det (matMul M2 B) = F.mul (det M2) (det B) := by
            apply det_mul_clear_rows B rIdx cIdx M2 hM2_rc hM2_rz n (Nat.le_refl n)
            intro M3 hlt3 hMr3 hclr3 _
            apply ih (c + 1) (r + 1) (by omega) (by omega) M3
            · intro i j hir hjc
              by_cases hj : j.val < c
              · rw [hlt3 i j hj]
                unfold M2 updateRow
                have hne : i ≠ rIdx := by intro h; subst h; simp [rIdx] at hir; omega
                simp [hne, hzero1 i j (by omega) hj]
              · have hjeq : j = cIdx := Fin.ext (by simp [cIdx]; omega)
                rw [hjeq]
                apply hclr3 i i.isLt
                intro h; subst h; simp [rIdx] at hir; omega
            · intro hrc i j hjc
              have hrc0 : r = c := by omega
              by_cases hj : j.val < c
              · rw [hlt3 i j hj]
                unfold M2 updateRow
                by_cases hir : i = rIdx
                · subst hir; simp only [ite_true]
                  rw [hzero1 rIdx j (Nat.le_refl r) hj, mul_zero]
                  have hne : rIdx ≠ j := by intro h; subst h; simp [rIdx] at hj; omega
                  simp [hne]
                · simp only [hir, ite_false]; exact hid1 hrc0 i j hj
              · have hjeq : j = cIdx := Fin.ext (by simp [cIdx]; omega)
                rw [hjeq]
                have hrc_idx : rIdx = cIdx := Fin.ext (by simp [rIdx, cIdx]; exact hrc0)
                by_cases hir : i = rIdx
                · subst hir; rw [hMr3, hM2_rc, hrc_idx]; simp
                · rw [hclr3 i i.isLt hir, ← hrc_idx]; simp [hir]
          rw [hdetMB2, hdet2, F.mul_assoc] at hM2_eq
          calc det (matMul M1 B) = F.mul (F.mul (F.inv s) s) (det (matMul M1 B)) := by rw [inv_mul hs_ne, F.one_mul]
            _ = F.mul (F.inv s) (F.mul s (det (matMul M1 B))) := F.mul_assoc _ _ _
            _ = F.mul (F.inv s) (F.mul s (F.mul (det M1) (det B))) := by rw [hM2_eq]
            _ = F.mul (det M1) (det B) := by rw [← F.mul_assoc, inv_mul hs_ne, F.one_mul]
        by_cases hpr : pIdx = rIdx
        · rw [hpr] at hp_ne; exact hstep1 M hp_ne hzero hid
        · let M1 := swapRows M rIdx pIdx
          have hdet1 : det M1 = F.neg (det M) := det_swap_rows M (Ne.symm hpr)
          have hdetMB1 : det (matMul M1 B) = F.neg (det (matMul M B)) := by
            rw [matMul_swapRows]; exact det_swap_rows (matMul M B) (Ne.symm hpr)
          have h1 : det (matMul M1 B) = F.mul (det M1) (det B) := by
            apply hstep1 M1
            · unfold M1 swapRows; simp [hp_ne]
            · intro i j hir hjc
              unfold M1 swapRows
              by_cases h1 : i = rIdx
              · simp only [h1, ite_true]; exact hzero pIdx j hp_ge hjc
              · by_cases h2 : i = pIdx
                · simp only [h2, hpr, ite_false, ite_true]; exact hzero rIdx j (Nat.le_refl r) hjc
                · simp only [h1, h2, ite_false]; exact hzero i j hir hjc
            · intro hrc i j hjc
              unfold M1 swapRows
              by_cases h1 : i = rIdx
              · simp only [h1, ite_true]
                rw [hzero pIdx j hp_ge hjc]
                have hne : rIdx ≠ j := by intro h; subst h; simp [rIdx] at hjc; omega
                simp [hne]
              · by_cases h2 : i = pIdx
                · simp only [h2, hpr, ite_false, ite_true]
                  rw [hzero rIdx j (Nat.le_refl r) hjc]
                  have hne : pIdx ≠ j := by intro h; subst h; omega
                  simp [hne]
                · simp only [h1, h2, ite_false]; exact hid hrc i j hjc
          rw [hdetMB1, hdet1, neg_mul] at h1
          calc det (matMul M B) = F.neg (F.neg (det (matMul M B))) := (neg_neg _).symm
            _ = F.neg (F.neg (F.mul (det M) (det B))) := by rw [h1]
            _ = F.mul (det M) (det B) := neg_neg _
      · -- No pivot in column `c` among rows `≥ r`
        apply ih (c + 1) r (by omega) (by omega) M
        · intro i j hir hjc
          by_cases hj : j.val < c
          · exact hzero i j hir hj
          · have hjeq : j = cIdx := Fin.ext (by simp [cIdx]; omega)
            rw [hjeq]
            exact Classical.byContradiction fun hne => hpiv ⟨i, hir, hne⟩
        · intro hrc; omega
  exact hgauss n 0 0 (Nat.zero_add n) (Nat.le_refl 0) A
    (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))

/-- Over any field `K`, a matrix `A` is invertible iff `det A ≠ 0`. -/
theorem det_ne_zero_iff_invertible {n : Nat} (A : Fin n → Fin n → K) :
    det A ≠ F.zero ↔ IsInvertible A := by
  constructor
  · intro hne
    let invA : Fin n → Fin n → K := fun i j => F.mul (F.inv (det A)) (adj A i j)
    have hright : matMul A invA = matId n := by
      funext i k
      unfold matMul invA matId
      have hpull : finSum (fun j => F.mul (A i j) (F.mul (F.inv (det A)) (adj A j k)))
          = F.mul (F.inv (det A)) (matMul A (adj A) i k) := by
        unfold matMul; rw [← finSum_mul_left]
        apply finSum_congr; intro j
        rw [← F.mul_assoc, F.mul_comm (A i j) (F.inv (det A)), F.mul_assoc]
      rw [hpull, matMul_adj]
      by_cases hik : i = k
      · simp [hik, inv_mul hne]
      · simp [hik, mul_zero]
    have hdet_inv : det invA ≠ F.zero := by
      intro hz
      have h1 : det (matMul A invA) = F.one := by rw [hright, det_id]
      rw [det_mul, hz, mul_zero] at h1
      exact F.zero_ne_one h1
    -- invA also has a right inverse C, and then A = A * (invA * C) = (A * invA) * C = C!
    let C : Fin n → Fin n → K := fun i j => F.mul (F.inv (det invA)) (adj invA i j)
    have hrightC : matMul invA C = matId n := by
      funext i k
      unfold matMul C matId
      have hpull : finSum (fun j => F.mul (invA i j) (F.mul (F.inv (det invA)) (adj invA j k)))
          = F.mul (F.inv (det invA)) (matMul invA (adj invA) i k) := by
        unfold matMul; rw [← finSum_mul_left]
        apply finSum_congr; intro j
        rw [← F.mul_assoc, F.mul_comm (invA i j) (F.inv (det invA)), F.mul_assoc]
      rw [hpull, matMul_adj]
      by_cases hik : i = k
      · simp [hik, inv_mul hdet_inv]
      · simp [hik, mul_zero]
    have hAC : A = C := by
      calc A = matMul A (matId n) := (matMul_id_right A).symm
        _ = matMul A (matMul invA C) := by rw [hrightC]
        _ = matMul (matMul A invA) C := (matMul_assoc A invA C).symm
        _ = matMul (matId n) C := by rw [hright]
        _ = C := matMul_id_left C
    refine ⟨invA, hright, ?_⟩
    rw [hAC]; exact hrightC
  · intro ⟨B, hAB, _⟩ hz
    have h1 : det (matMul A B) = F.one := by rw [hAB, det_id]
    rw [det_mul, hz, zero_mul] at h1
    exact F.zero_ne_one h1

end CommField

instance instCommFieldRatQ : CommField RatQ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := RatQ.inv
  add_comm := RatQ.add_comm
  add_assoc := RatQ.add_assoc
  zero_add := RatQ.zero_add
  add_neg := RatQ.add_neg_cancel
  mul_comm := RatQ.mul_comm
  mul_assoc := RatQ.mul_assoc
  one_mul := RatQ.one_mul
  left_distrib := RatQ.left_distrib
  zero_ne_one := by
    intro h; have := RatQ.exact h; unfold RatRel at this; simp at this
  mul_inv := fun _ hx => RatQ.mul_inv_cancel hx

@[instance_reducible]
noncomputable def instCommFieldFp (p : Nat) (hp : IsPrime p) : CommField (Fp p) where
  zero := Fp.zero p (isPrime_pos hp)
  one := Fp.one p hp
  add := Fp.add (isPrime_pos hp)
  neg := Fp.neg (isPrime_pos hp)
  mul := Fp.mul (isPrime_pos hp)
  inv := Fp.inv hp
  add_comm := Fp.add_comm
  add_assoc := Fp.add_assoc
  zero_add := Fp.zero_add (isPrime_pos hp)
  add_neg := Fp.add_neg_cancel (isPrime_pos hp)
  mul_comm := Fp.mul_comm
  mul_assoc := Fp.mul_assoc
  one_mul := Fp.one_mul hp
  left_distrib := Fp.left_distrib
  zero_ne_one := Fp.zero_ne_one hp
  mul_inv := fun _ hx => Fp.mul_inv_cancel hp hx

/-! ### Section 7: Part 1 — Good-Reduction Primes for Perfect Evolution Q-Algebras -/

/-- Matrix reduction modulo `p` (entrywise `redMod`). -/
noncomputable def redMat {n : Nat} (p : Nat) (hp : IsPrime p) (M : Fin n → Fin n → RatQ) :
    Fin n → Fin n → Fp p :=
  fun i j => redMod p hp (M i j)

/-- A matrix `M` has all entries in `Z_(p)`. -/
def isZpMat {n : Nat} (p : Nat) (hp : IsPrime p) (M : Fin n → Fin n → RatQ) : Prop :=
  ∀ i j : Fin n, isZp p hp (M i j)

theorem finSum_isZp {n : Nat} (p : Nat) (hp : IsPrime p) {f : Fin n → RatQ}
    (hf : ∀ i, isZp p hp (f i)) : isZp p hp (CommField.finSum f) := by
  induction n with
  | zero => exact isZp_zero hp
  | succ n ih => exact isZp_add hp (hf ⟨0, Nat.zero_lt_succ n⟩) (ih (fun i => hf i.succ))

theorem redMod_finSum {n : Nat} (p : Nat) (hp : IsPrime p) {f : Fin n → RatQ}
    (hf : ∀ i, isZp p hp (f i)) :
    redMod p hp (CommField.finSum f) =
      @CommField.finSum (Fp p) (instCommFieldFp p hp) n (fun i => redMod p hp (f i)) := by
  induction n with
  | zero => exact redMod_zero hp
  | succ n ih =>
    change redMod p hp (f ⟨0, Nat.zero_lt_succ n⟩ + CommField.finSum (fun i : Fin n => f i.succ))
      = Fp.add (isPrime_pos hp) (redMod p hp (f ⟨0, Nat.zero_lt_succ n⟩))
          (@CommField.finSum (Fp p) (instCommFieldFp p hp) n (fun i => redMod p hp (f i.succ)))
    rw [redMod_add hp (hf _) (finSum_isZp p hp (fun i => hf i.succ)), ih (fun i => hf i.succ)]

theorem redMod_signK (p : Nat) (hp : IsPrime p) (k : Nat) :
    redMod p hp (CommField.signK (K := RatQ) k) = @CommField.signK (Fp p) (instCommFieldFp p hp) k := by
  unfold CommField.signK
  by_cases h : k % 2 = 0
  · simp only [h, ite_true]; exact redMod_one hp
  · simp only [h, ite_false]
    change redMod p hp (- (1 : RatQ)) = Fp.neg (isPrime_pos hp) (Fp.one p hp)
    rw [redMod_neg hp (isZp_one hp), redMod_one hp]

theorem signK_isZp (p : Nat) (hp : IsPrime p) (k : Nat) :
    isZp p hp (CommField.signK (K := RatQ) k) := by
  unfold CommField.signK
  by_cases h : k % 2 = 0
  · simp [h]; exact isZp_one hp
  · simp [h]; exact isZp_neg hp (isZp_one hp)

theorem det_isZp {n : Nat} (p : Nat) (hp : IsPrime p) {M : Fin n → Fin n → RatQ}
    (hM : isZpMat p hp M) : isZp p hp (CommField.det M) := by
  induction n with
  | zero => exact isZp_one hp
  | succ n ih =>
    apply finSum_isZp p hp
    intro j
    exact isZp_mul hp (signK_isZp p hp j.val)
      (isZp_mul hp (hM _ _) (ih (fun r c => hM _ _)))

theorem det_redMod {n : Nat} (p : Nat) (hp : IsPrime p) {M : Fin n → Fin n → RatQ}
    (hM : isZpMat p hp M) :
    redMod p hp (CommField.det M) =
      @CommField.det (Fp p) (instCommFieldFp p hp) n (redMat p hp M) := by
  induction n with
  | zero => exact redMod_one hp
  | succ n ih =>
    change redMod p hp (CommField.finSum (fun j : Fin (n + 1) =>
        CommField.signK j.val * (M ⟨0, Nat.zero_lt_succ n⟩ j * CommField.det (CommField.minor M ⟨0, Nat.zero_lt_succ n⟩ j))))
      = @CommField.finSum (Fp p) (instCommFieldFp p hp) (n + 1) (fun j =>
          Fp.mul (isPrime_pos hp) (@CommField.signK (Fp p) (instCommFieldFp p hp) j.val)
            (Fp.mul (isPrime_pos hp) (redMat p hp M ⟨0, Nat.zero_lt_succ n⟩ j)
              (@CommField.det (Fp p) (instCommFieldFp p hp) n (CommField.minor (redMat p hp M) ⟨0, Nat.zero_lt_succ n⟩ j))))
    rw [redMod_finSum p hp (f := fun j => CommField.signK j.val * (M ⟨0, Nat.zero_lt_succ n⟩ j * CommField.det (CommField.minor M ⟨0, Nat.zero_lt_succ n⟩ j)))
        (fun j => isZp_mul hp (signK_isZp p hp j.val)
        (isZp_mul hp (hM _ _) (det_isZp p hp (fun r c => hM _ _))))]
    apply @CommField.finSum_congr (Fp p) (instCommFieldFp p hp)
    intro j
    have hmin_zp : isZpMat p hp (CommField.minor M ⟨0, Nat.zero_lt_succ n⟩ j) := fun r c => hM _ _
    rw [redMod_mul hp (signK_isZp p hp j.val)
          (isZp_mul hp (hM ⟨0, Nat.zero_lt_succ n⟩ j) (det_isZp p hp hmin_zp)),
        redMod_mul hp (hM ⟨0, Nat.zero_lt_succ n⟩ j) (det_isZp p hp hmin_zp),
        redMod_signK p hp j.val,
        ih hmin_zp]
    rfl

theorem adj_isZp {n : Nat} (p : Nat) (hp : IsPrime p) {M : Fin n → Fin n → RatQ}
    (hM : isZpMat p hp M) : isZpMat p hp (CommField.adj M) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    intro i j
    unfold CommField.adj
    exact isZp_mul hp (signK_isZp p hp (i.val + j.val)) (det_isZp p hp (fun r c => hM _ _))

/-- If `M ∈ M_n(Z_(p))` and `det M ∈ Z_(p)^*`, then `M⁻¹ ∈ M_n(Z_(p))`. -/
theorem inv_isZp_of_unit_det {n : Nat} (p : Nat) (hp : IsPrime p)
    {M N : Fin n → Fin n → RatQ} (hM : isZpMat p hp M)
    (hunit : isZpUnit p hp (CommField.det M))
    (_hMN : CommField.matMul M N = CommField.matId n)
    (hNM : CommField.matMul N M = CommField.matId n) :
    isZpMat p hp N := by
  let invM : Fin n → Fin n → RatQ := fun i j => RatQ.inv (CommField.det M) * CommField.adj M i j
  have hright : CommField.matMul M invM = CommField.matId n := by
    funext i k
    change CommField.finSum (fun j => M i j * (RatQ.inv (CommField.det M) * CommField.adj M j k))
      = CommField.matId n i k
    have hpull : CommField.finSum (fun j => M i j * (RatQ.inv (CommField.det M) * CommField.adj M j k))
        = RatQ.inv (CommField.det M) * CommField.matMul M (CommField.adj M) i k := by
      change CommField.finSum (fun j => M i j * (RatQ.inv (CommField.det M) * CommField.adj M j k))
        = CommField.mul (RatQ.inv (CommField.det M)) (CommField.finSum (fun j => CommField.mul (M i j) (CommField.adj M j k)))
      rw [← CommField.finSum_mul_left]
      apply CommField.finSum_congr; intro j
      change M i j * (RatQ.inv (CommField.det M) * CommField.adj M j k)
        = RatQ.inv (CommField.det M) * (M i j * CommField.adj M j k)
      rw [← RatQ.mul_assoc, RatQ.mul_comm (M i j), RatQ.mul_assoc]
    rw [hpull, CommField.matMul_adj]
    unfold CommField.matId
    by_cases hik : i = k
    · simp [hik]; exact RatQ.inv_mul_cancel hunit.1
    · simp [hik]; exact RatQ.mul_zero _
  have hNeq : N = invM := by
    calc N = CommField.matMul N (CommField.matId n) := (CommField.matMul_id_right N).symm
      _ = CommField.matMul N (CommField.matMul M invM) := by rw [hright]
      _ = CommField.matMul (CommField.matMul N M) invM := (CommField.matMul_assoc N M invM).symm
      _ = CommField.matMul (CommField.matId n) invM := by rw [hNM]
      _ = invM := CommField.matMul_id_left invM
  rw [hNeq]
  intro i j
  have hinv_zp : isZp p hp (RatQ.inv (CommField.det M)) := by
    right; rw [vpQ_inv hp hunit.1, hunit.2]; omega
  exact isZp_mul hp hinv_zp (adj_isZp p hp hM i j)

/-- Rescaled structure matrix under natural-basis rescaling `e'_i = c_i * e_i`:
    `M'_{ij} = (c_i^2 / c_j) * M_{ij}`. -/
def rescaleMat {n : Nat} (c : Fin n → RatQ) (M : Fin n → Fin n → RatQ) : Fin n → Fin n → RatQ :=
  fun i j => (c i * c i) * RatQ.inv (c j) * M i j

/-- Sum of `Fin n → Int`. -/
def sumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumInt (fun i : Fin n => f i.succ)

theorem finProd_ne_zero {n : Nat} {c : Fin n → RatQ} (hc : ∀ i, c i ≠ 0) :
    CommField.finProd c ≠ 0 := by
  induction n with
  | zero => exact (instCommFieldRatQ.zero_ne_one).symm
  | succ n ih => exact RatQ.mul_ne_zero (hc _) (ih (fun i => hc i.succ))

theorem vpQ_finProd {n : Nat} (p : Nat) (hp : IsPrime p) {c : Fin n → RatQ}
    (hc : ∀ i, c i ≠ 0) :
    vpQ p hp (CommField.finProd c) = sumInt (fun i => vpQ p hp (c i)) := by
  induction n with
  | zero => exact vpQ_one hp
  | succ n ih =>
    change vpQ p hp (c ⟨0, Nat.zero_lt_succ n⟩ * CommField.finProd (fun i : Fin n => c i.succ))
      = vpQ p hp (c ⟨0, Nat.zero_lt_succ n⟩) + sumInt (fun i : Fin n => vpQ p hp (c i.succ))
    rw [vpQ_mul hp (hc _) (finProd_ne_zero (fun i => hc i.succ)), ih (fun i => hc i.succ)]

/-- Determinant of a rescaled evolution structure matrix: `det(rescaleMat c M) = (∏ c_i) * det M`. -/
theorem det_rescaleMat {n : Nat} {c : Fin n → RatQ} (hc : ∀ i, c i ≠ 0) (M : Fin n → Fin n → RatQ) :
    CommField.det (rescaleMat c M) = CommField.finProd c * CommField.det M := by
  have h1 : rescaleMat c M = fun i j => (c i * c i) * (M i j * RatQ.inv (c j)) := by
    funext i j; unfold rescaleMat
    rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv (c j)) (M i j)]
  rw [h1]
  have hrows := CommField.det_scale_rows (K := RatQ) (fun i => c i * c i) (fun i j => M i j * RatQ.inv (c j))
  have hcols := CommField.det_scale_cols (K := RatQ) (fun j => RatQ.inv (c j)) M
  change CommField.det (fun i j => CommField.mul (c i * c i) (M i j * RatQ.inv (c j))) = _
  rw [hrows]
  change CommField.finProd (fun i => c i * c i) * CommField.det (fun i j => CommField.mul (M i j) (RatQ.inv (c j))) = _
  rw [hcols]
  change (CommField.finProd (fun i => c i * c i)) * ((CommField.finProd (fun j => RatQ.inv (c j))) * CommField.det M) = _
  rw [← RatQ.mul_assoc]
  congr 1
  clear h1 hrows hcols M
  induction n with
  | zero => exact RatQ.one_mul 1
  | succ n ih =>
    change ((c ⟨0, Nat.zero_lt_succ n⟩ * c ⟨0, Nat.zero_lt_succ n⟩) * CommField.finProd (fun i : Fin n => c i.succ * c i.succ))
        * (RatQ.inv (c ⟨0, Nat.zero_lt_succ n⟩) * CommField.finProd (fun i : Fin n => RatQ.inv (c i.succ)))
      = c ⟨0, Nat.zero_lt_succ n⟩ * CommField.finProd (fun i : Fin n => c i.succ)
    have hstep := ih (fun i => hc i.succ)
    calc ((c ⟨0, Nat.zero_lt_succ n⟩ * c ⟨0, Nat.zero_lt_succ n⟩) * CommField.finProd (fun i : Fin n => c i.succ * c i.succ))
            * (RatQ.inv (c ⟨0, Nat.zero_lt_succ n⟩) * CommField.finProd (fun i : Fin n => RatQ.inv (c i.succ)))
        = ((c ⟨0, Nat.zero_lt_succ n⟩ * c ⟨0, Nat.zero_lt_succ n⟩) * RatQ.inv (c ⟨0, Nat.zero_lt_succ n⟩))
            * (CommField.finProd (fun i : Fin n => c i.succ * c i.succ) * CommField.finProd (fun i : Fin n => RatQ.inv (c i.succ))) := by
          let a := c ⟨0, Nat.zero_lt_succ n⟩ * c ⟨0, Nat.zero_lt_succ n⟩
          let b := CommField.finProd (fun i : Fin n => c i.succ * c i.succ)
          let d := RatQ.inv (c ⟨0, Nat.zero_lt_succ n⟩)
          let e := CommField.finProd (fun i : Fin n => RatQ.inv (c i.succ))
          change (a * b) * (d * e) = (a * d) * (b * e)
          rw [RatQ.mul_assoc a b, ← RatQ.mul_assoc b d, RatQ.mul_comm b d,
              RatQ.mul_assoc d b, ← RatQ.mul_assoc a d]
      _ = c ⟨0, Nat.zero_lt_succ n⟩ * CommField.finProd (fun i : Fin n => c i.succ) := by
          rw [RatQ.mul_assoc (c _), RatQ.mul_inv_cancel (hc _), RatQ.mul_one, hstep]

/-- Power of `p` in `RatQ` for an integer exponent `k : Int`. -/
def powP (p : Nat) (_hp : IsPrime p) (k : Int) : RatQ :=
  if k ≥ 0 then RatQ.ofInt ((p ^ k.toNat : Nat) : Int)
  else RatQ.inv (RatQ.ofInt ((p ^ (-k).toNat : Nat) : Int))

theorem powP_ne_zero {p : Nat} (hp : IsPrime p) (k : Int) : powP p hp k ≠ 0 := by
  unfold powP
  have hpos : 0 < p := isPrime_pos hp
  by_cases h : k ≥ 0
  · simp only [h, ite_true]
    intro hz
    have h0 : ((p ^ k.toNat : Nat) : Int) = 0 := RatQ.ofInt_inj hz
    have hp_pos : 0 < p ^ k.toNat := Nat.pow_pos hpos
    omega
  · simp only [h, ite_false]
    apply RatQ.inv_ne_zero
    intro hz
    have h0 : ((p ^ (-k).toNat : Nat) : Int) = 0 := RatQ.ofInt_inj hz
    have hp_pos : 0 < p ^ (-k).toNat := Nat.pow_pos hpos
    omega

theorem vpQ_powP {p : Nat} (hp : IsPrime p) (k : Int) : vpQ p hp (powP p hp k) = k := by
  unfold powP
  have hpos : 0 < p := isPrime_pos hp
  by_cases h : k ≥ 0
  · simp only [h, ite_true]
    have hne : ((p ^ k.toNat : Nat) : Int) ≠ 0 := by have := Nat.pow_pos hpos (n := k.toNat); omega
    rw [vpQ_ofInt hp hne]
    unfold vpInt
    have habs : (((p ^ k.toNat : Nat) : Int)).natAbs = p ^ k.toNat := by simp
    rw [habs, vpNat_pow_self hp]; omega
  · simp only [h, ite_false]
    have hne : ((p ^ (-k).toNat : Nat) : Int) ≠ 0 := by have := Nat.pow_pos hpos (n := (-k).toNat); omega
    have hneQ : RatQ.ofInt ((p ^ (-k).toNat : Nat) : Int) ≠ 0 := fun hz => hne (RatQ.ofInt_inj hz)
    rw [vpQ_inv hp hneQ, vpQ_ofInt hp hne]
    unfold vpInt
    have habs : (((p ^ (-k).toNat : Nat) : Int)).natAbs = p ^ (-k).toNat := by simp
    rw [habs, vpNat_pow_self hp]; omega

/-- A prime `p` is a good-reduction prime for a perfect evolution Q-algebra `M` iff there exists
    a natural-basis rescaling `c_i ∈ Q^*` such that `M' = rescaleMat c M` is a `Z_(p)`-model
    whose reduction modulo `p` is a perfect evolution `F_p`-algebra with the exact same graph. -/
def HasGoodReduction {n : Nat} (p : Nat) (hp : IsPrime p) (M : Fin n → Fin n → RatQ) : Prop :=
  ∃ c : Fin n → RatQ, (∀ i, c i ≠ 0) ∧
    let M' := rescaleMat c M
    isZpMat p hp M' ∧
    @CommField.IsInvertible (Fp p) (instCommFieldFp p hp) n (redMat p hp M') ∧
    (∀ i j : Fin n, redMat p hp M' i j ≠ Fp.zero p (isPrime_pos hp) ↔ M i j ≠ 0)

/-- **Theorem 1 (Exact Characterization of Good-Reduction Primes — Question 45, Part 1).**
    For any perfect evolution Q-algebra `M` and any prime `p`, `M` has a natural-basis `Z_(p)`-model
    reducing to a perfect evolution `F_p`-algebra with the same graph IF AND ONLY IF there exists
    `k : Fin n → Int` satisfying:
      (i)  `k j - 2 * k i = vpQ p (M i j)` for every edge `i → j` (`M i j ≠ 0`), and
      (ii) `vpQ p (det M) + ∑ k_i = 0`. -/
theorem good_reduction_iff {n : Nat} (p : Nat) (hp : IsPrime p)
    (M : Fin n → Fin n → RatQ) (hperf : CommField.IsInvertible M) :
    HasGoodReduction p hp M ↔
      ∃ k : Fin n → Int,
        (∀ i j : Fin n, M i j ≠ 0 → k j - 2 * k i = vpQ p hp (M i j)) ∧
        vpQ p hp (CommField.det M) + sumInt k = 0 := by
  have hdet_ne : CommField.det M ≠ 0 := (CommField.det_ne_zero_iff_invertible M).mpr hperf
  constructor
  · rintro ⟨c, hc, hzp, hinvFp, hgraph⟩
    refine ⟨fun i => vpQ p hp (c i), ?_, ?_⟩
    · intro i j hij
      have hred_ne : redMat p hp (rescaleMat c M) i j ≠ Fp.zero p (isPrime_pos hp) :=
        (hgraph i j).mpr hij
      have hunit : isZpUnit p hp (rescaleMat c M i j) :=
        (redMod_ne_zero_iff hp (hzp i j)).mp hred_ne
      have hv0 := hunit.2
      unfold rescaleMat at hv0
      have hci2 : c i * c i ≠ 0 := RatQ.mul_ne_zero (hc i) (hc i)
      have hcinv : RatQ.inv (c j) ≠ 0 := RatQ.inv_ne_zero (hc j)
      rw [vpQ_mul hp (RatQ.mul_ne_zero hci2 hcinv) hij,
          vpQ_mul hp hci2 hcinv, vpQ_mul hp (hc i) (hc i), vpQ_inv hp (hc j)] at hv0
      dsimp only
      omega
    · have hdetFp_ne : @CommField.det (Fp p) (instCommFieldFp p hp) n (redMat p hp (rescaleMat c M))
          ≠ Fp.zero p (isPrime_pos hp) :=
        (@CommField.det_ne_zero_iff_invertible (Fp p) (instCommFieldFp p hp) n _).mpr hinvFp
      rw [← det_redMod p hp hzp] at hdetFp_ne
      have hdet_unit : isZpUnit p hp (CommField.det (rescaleMat c M)) :=
        (redMod_ne_zero_iff hp (det_isZp p hp hzp)).mp hdetFp_ne
      have hv0 := hdet_unit.2
      rw [det_rescaleMat hc M, vpQ_mul hp (finProd_ne_zero hc) hdet_ne, vpQ_finProd p hp hc] at hv0
      omega
  · rintro ⟨k, hedge, hdetk⟩
    let c : Fin n → RatQ := fun i => powP p hp (k i)
    have hc : ∀ i, c i ≠ 0 := fun i => powP_ne_zero hp (k i)
    have hvc : ∀ i, vpQ p hp (c i) = k i := fun i => vpQ_powP hp (k i)
    have hzp : isZpMat p hp (rescaleMat c M) := by
      intro i j
      by_cases hij : M i j = 0
      · left; unfold rescaleMat; rw [hij, RatQ.mul_zero]
      · right
        unfold rescaleMat
        have hci2 : c i * c i ≠ 0 := RatQ.mul_ne_zero (hc i) (hc i)
        have hcinv : RatQ.inv (c j) ≠ 0 := RatQ.inv_ne_zero (hc j)
        rw [vpQ_mul hp (RatQ.mul_ne_zero hci2 hcinv) hij,
            vpQ_mul hp hci2 hcinv, vpQ_mul hp (hc i) (hc i), vpQ_inv hp (hc j), hvc i, hvc j]
        have := hedge i j hij; omega
    have hgraph : ∀ i j : Fin n,
        redMat p hp (rescaleMat c M) i j ≠ Fp.zero p (isPrime_pos hp) ↔ M i j ≠ 0 := by
      intro i j
      rw [show redMat p hp (rescaleMat c M) i j = redMod p hp (rescaleMat c M i j) from rfl,
          redMod_ne_zero_iff hp (hzp i j)]
      constructor
      · intro hu h0; apply hu.1; unfold rescaleMat; rw [h0, RatQ.mul_zero]
      · intro hij
        have hci2 : c i * c i ≠ 0 := RatQ.mul_ne_zero (hc i) (hc i)
        have hcinv : RatQ.inv (c j) ≠ 0 := RatQ.inv_ne_zero (hc j)
        refine ⟨RatQ.mul_ne_zero (RatQ.mul_ne_zero hci2 hcinv) hij, ?_⟩
        unfold rescaleMat
        rw [vpQ_mul hp (RatQ.mul_ne_zero hci2 hcinv) hij,
            vpQ_mul hp hci2 hcinv, vpQ_mul hp (hc i) (hc i), vpQ_inv hp (hc j), hvc i, hvc j]
        have := hedge i j hij; omega
    have hinvFp : @CommField.IsInvertible (Fp p) (instCommFieldFp p hp) n (redMat p hp (rescaleMat c M)) := by
      rw [← @CommField.det_ne_zero_iff_invertible (Fp p) (instCommFieldFp p hp) n _]
      rw [← det_redMod p hp hzp]
      change redMod p hp (CommField.det (rescaleMat c M)) ≠ Fp.zero p (isPrime_pos hp)
      rw [redMod_ne_zero_iff hp (det_isZp p hp hzp)]
      rw [det_rescaleMat hc M]
      refine ⟨RatQ.mul_ne_zero (finProd_ne_zero hc) hdet_ne, ?_⟩
      rw [vpQ_mul hp (finProd_ne_zero hc) hdet_ne, vpQ_finProd p hp hc]
      have hsum : sumInt (fun i => vpQ p hp (c i)) = sumInt k := by
        congr 1; funext i; exact hvc i
      rw [hsum]; omega
    exact ⟨c, hc, hzp, hinvFp, hgraph⟩

/-- Helper: maximum of a nonempty `Fin n → Nat` function. -/
theorem exists_fin_max {n : Nat} (hn : 0 < n) (f : Fin n → Nat) :
    ∃ i0 : Fin n, ∀ i : Fin n, f i ≤ f i0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨⟨0, by omega⟩, fun i => ?_⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
      rw [hi]; exact Nat.le_refl _
    | succ m' =>
      rcases ih (by omega) (fun i => f i.succ) with ⟨i1, hi1⟩
      by_cases h0 : f ⟨0, by omega⟩ ≥ f i1.succ
      · refine ⟨⟨0, by omega⟩, fun i => ?_⟩
        cases i using Fin.cases with
        | zero => exact Nat.le_refl _
        | succ i' => exact Nat.le_trans (hi1 i') h0
      · refine ⟨i1.succ, fun i => ?_⟩
        cases i using Fin.cases with
        | zero =>
          change f ⟨0, by omega⟩ ≤ f i1.succ
          omega
        | succ i' => exact hi1 i'

/-- **Theorem 1A (Uniqueness of the Good-Reduction Scaling & Z_(p)-Model).**
    For any perfect evolution Q-algebra `M`, the edge-valuation system `k j - 2 * k i = v_p(M_{ij})`
    has AT MOST ONE solution `k : Fin n → Int`. Consequently, whenever a good-reduction natural-basis
    `Z_(p)`-model exists, the scaling exponents `k_i = v_p(c_i)` (and hence the lattice `L`) are unique. -/
theorem edge_valuation_unique {n : Nat} (p : Nat) (hp : IsPrime p)
    (M : Fin n → Fin n → RatQ) (hperf : CommField.IsInvertible M)
    (k1 k2 : Fin n → Int)
    (hk1 : ∀ i j : Fin n, M i j ≠ 0 → k1 j - 2 * k1 i = vpQ p hp (M i j))
    (hk2 : ∀ i j : Fin n, M i j ≠ 0 → k2 j - 2 * k2 i = vpQ p hp (M i j)) :
    k1 = k2 := by
  cases n with
  | zero => funext i; exact Fin.elim0 i
  | succ m =>
    let diff : Fin (m + 1) → Int := fun i => k1 i - k2 i
    have hdouble : ∀ i j : Fin (m + 1), M i j ≠ 0 → diff j = 2 * diff i := by
      intro i j hij
      have h1 := hk1 i j hij
      have h2 := hk2 i j hij
      dsimp only [diff]; omega
    rcases exists_fin_max (Nat.zero_lt_succ m) (fun i => (diff i).natAbs) with ⟨i0, hi0⟩
    rcases CommField.row_nonzero_of_invertible hperf i0 with ⟨j0, hj0⟩
    have hd := hdouble i0 j0 hj0
    have hle := hi0 j0
    have h0 : (diff i0).natAbs = 0 := by omega
    funext i
    have hle_i := hi0 i
    have hi_abs : (diff i).natAbs = 0 := by omega
    dsimp only [diff] at hi_abs
    omega

/-- **Theorem 1B (Sufficient Condition & All-But-Finitely-Many Good Primes).**
    Any prime `p` for which all nonzero entries of `M` and `det M` are `Z_(p)`-units
    is a good-reduction prime (with `k = 0`). -/
theorem good_reduction_of_all_units {n : Nat} (p : Nat) (hp : IsPrime p)
    (M : Fin n → Fin n → RatQ) (hperf : CommField.IsInvertible M)
    (hent : ∀ i j : Fin n, M i j ≠ 0 → isZpUnit p hp (M i j))
    (hdet : isZpUnit p hp (CommField.det M)) :
    HasGoodReduction p hp M := by
  rw [good_reduction_iff p hp M hperf]
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro i j hij; dsimp only; rw [(hent i j hij).2]; rfl
  · have hsum0 : sumInt (fun _ : Fin n => (0 : Int)) = 0 := by
      clear M hperf hent hdet
      induction n with
      | zero => rfl
      | succ m ih => change 0 + sumInt (fun _ : Fin m => (0 : Int)) = 0; rw [ih]; rfl
    rw [hdet.2, hsum0]; rfl

/-! ### Section 8: Part 2 — Automorphism Groups Before and After Reduction -/

/-- Monomial automorphism of a perfect evolution algebra over any field `K`:
    `φ(e_i) = d_i * e_{σ(i)}` with `σ` a bijection on `Fin n`, `d_i ≠ 0`, and
    `d_i^2 * M_{σ(i), σ(j)} = d_j * M_{ij}` for all `i, j`. -/
structure EvoAut {K : Type} [F : CommField K] {n : Nat} (M : Fin n → Fin n → K) where
  perm : Fin n → Fin n
  perm_inv : Fin n → Fin n
  left_inv : ∀ i, perm_inv (perm i) = i
  right_inv : ∀ i, perm (perm_inv i) = i
  scale : Fin n → K
  scale_ne : ∀ i, scale i ≠ F.zero
  aut_eq : ∀ i j : Fin n,
    F.mul (F.mul (scale i) (scale i)) (M (perm i) (perm j)) = F.mul (scale j) (M i j)

theorem EvoAut.ext {K : Type} [F : CommField K] {n : Nat} {M : Fin n → Fin n → K}
    {φ ψ : EvoAut M} (hp : φ.perm = ψ.perm) (hs : φ.scale = ψ.scale) : φ = ψ := by
  rcases φ with ⟨p1, pi1, li1, ri1, s1, sn1, ae1⟩
  rcases ψ with ⟨p2, pi2, li2, ri2, s2, sn2, ae2⟩
  simp only at hp hs
  subst hp; subst hs
  have hpi : pi1 = pi2 := by
    funext j
    calc pi1 j = pi1 (p1 (pi2 j)) := by rw [ri2]
      _ = pi2 j := li1 _
  subst hpi
  rfl

def EvoAut.id {K : Type} [F : CommField K] {n : Nat} (M : Fin n → Fin n → K) : EvoAut M where
  perm := fun i => i
  perm_inv := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  scale := fun _ => F.one
  scale_ne := fun _ => (F.zero_ne_one).symm
  aut_eq := fun i j => by rw [F.one_mul, F.one_mul]

/-- Composition of monomial automorphisms `(ψ ∘ φ)(e_i) = (φ.scale i * ψ.scale (φ.perm i)) * e_{ψ.perm (φ.perm i)}`. -/
def EvoAut.comp {K : Type} [F : CommField K] {n : Nat} {M : Fin n → Fin n → K}
    (ψ φ : EvoAut M) : EvoAut M where
  perm := fun i => ψ.perm (φ.perm i)
  perm_inv := fun i => φ.perm_inv (ψ.perm_inv i)
  left_inv := fun i => by rw [ψ.left_inv, φ.left_inv]
  right_inv := fun i => by rw [φ.right_inv, ψ.right_inv]
  scale := fun i => F.mul (φ.scale i) (ψ.scale (φ.perm i))
  scale_ne := fun i h => by
    rcases CommField.mul_eq_zero h with h1 | h2
    · exact φ.scale_ne i h1
    · exact ψ.scale_ne (φ.perm i) h2
  aut_eq := fun i j => by
    have h4 : F.mul (F.mul (φ.scale i) (ψ.scale (φ.perm i))) (F.mul (φ.scale i) (ψ.scale (φ.perm i)))
        = F.mul (F.mul (φ.scale i) (φ.scale i)) (F.mul (ψ.scale (φ.perm i)) (ψ.scale (φ.perm i))) := by
      rw [F.mul_assoc (φ.scale i), ← F.mul_assoc (ψ.scale (φ.perm i)) (φ.scale i),
          F.mul_comm (ψ.scale (φ.perm i)) (φ.scale i), F.mul_assoc (φ.scale i), ← F.mul_assoc]
    calc F.mul (F.mul (F.mul (φ.scale i) (ψ.scale (φ.perm i))) (F.mul (φ.scale i) (ψ.scale (φ.perm i))))
            (M (ψ.perm (φ.perm i)) (ψ.perm (φ.perm j)))
        = F.mul (F.mul (φ.scale i) (φ.scale i))
            (F.mul (F.mul (ψ.scale (φ.perm i)) (ψ.scale (φ.perm i))) (M (ψ.perm (φ.perm i)) (ψ.perm (φ.perm j)))) := by
          rw [h4, F.mul_assoc]
      _ = F.mul (F.mul (φ.scale i) (φ.scale i)) (F.mul (ψ.scale (φ.perm j)) (M (φ.perm i) (φ.perm j))) := by
          rw [ψ.aut_eq]
      _ = F.mul (ψ.scale (φ.perm j)) (F.mul (F.mul (φ.scale i) (φ.scale i)) (M (φ.perm i) (φ.perm j))) := by
          rw [← F.mul_assoc, F.mul_comm _ (ψ.scale (φ.perm j)), F.mul_assoc]
      _ = F.mul (ψ.scale (φ.perm j)) (F.mul (φ.scale j) (M i j)) := by
          rw [φ.aut_eq]
      _ = F.mul (F.mul (φ.scale j) (ψ.scale (φ.perm j))) (M i j) := by
          rw [← F.mul_assoc, F.mul_comm (ψ.scale (φ.perm j)) (φ.scale j)]

/-- Helper: maximum and minimum of a nonempty `Fin n → RatQ` function. -/
theorem exists_fin_max_rat {n : Nat} (hn : 0 < n) (f : Fin n → RatQ) :
    ∃ i0 : Fin n, ∀ i : Fin n, f i ≤ f i0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨⟨0, by omega⟩, fun i => ?_⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
      rw [hi]; exact RatQ.le_refl _
    | succ m' =>
      rcases ih (by omega) (fun i => f i.succ) with ⟨i1, hi1⟩
      rcases RatQ.le_total (f i1.succ) (f ⟨0, by omega⟩) with h0 | h0
      · refine ⟨⟨0, by omega⟩, fun i => ?_⟩
        cases i using Fin.cases with
        | zero => exact RatQ.le_refl _
        | succ i' => exact RatQ.le_trans (hi1 i') h0
      · refine ⟨i1.succ, fun i => ?_⟩
        cases i using Fin.cases with
        | zero => exact h0
        | succ i' => exact hi1 i'

theorem exists_fin_min_rat {n : Nat} (hn : 0 < n) (f : Fin n → RatQ) :
    ∃ i0 : Fin n, ∀ i : Fin n, f i0 ≤ f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨⟨0, by omega⟩, fun i => ?_⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
      rw [hi]; exact RatQ.le_refl _
    | succ m' =>
      rcases ih (by omega) (fun i => f i.succ) with ⟨i1, hi1⟩
      rcases RatQ.le_total (f ⟨0, by omega⟩) (f i1.succ) with h0 | h0
      · refine ⟨⟨0, by omega⟩, fun i => ?_⟩
        cases i using Fin.cases with
        | zero => exact RatQ.le_refl _
        | succ i' => exact RatQ.le_trans h0 (hi1 i')
      · refine ⟨i1.succ, fun i => ?_⟩
        cases i using Fin.cases with
        | zero => exact h0
        | succ i' => exact hi1 i'

/-- **Theorem 2A (Triviality of the Diagonal Automorphism Group over Q).**
    For EVERY perfect evolution Q-algebra `M`, every diagonal automorphism (`φ.perm = id`)
    is the identity (`φ = EvoAut.id M`). Hence the permutation representation `ρ : Aut_Q(M) → S_n`
    is INJECTIVE. -/
theorem diag_aut_Q_trivial {n : Nat} {M : Fin n → Fin n → RatQ}
    (hperf : CommField.IsInvertible M) (φ : EvoAut M) (hdiag : φ.perm = fun i => i) :
    φ = EvoAut.id M := by
  apply EvoAut.ext hdiag
  funext k
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    have hsq : ∀ i j : Fin (m + 1), M i j ≠ 0 → φ.scale i * φ.scale i = φ.scale j := by
      intro i j hij
      have h := φ.aut_eq i j
      rw [hdiag] at h
      change (φ.scale i * φ.scale i) * M i j = φ.scale j * M i j at h
      calc φ.scale i * φ.scale i
          = ((φ.scale i * φ.scale i) * M i j) * RatQ.inv (M i j) := by
            rw [RatQ.mul_assoc, RatQ.mul_inv_cancel hij, RatQ.mul_one]
        _ = (φ.scale j * M i j) * RatQ.inv (M i j) := by rw [h]
        _ = φ.scale j := by rw [RatQ.mul_assoc, RatQ.mul_inv_cancel hij, RatQ.mul_one]
    -- Every `φ.scale j > 0` because column `j` is nonzero
    have hpos : ∀ j : Fin (m + 1), (0 : RatQ) < φ.scale j := by
      intro j
      rcases CommField.col_nonzero_of_invertible hperf j with ⟨i, hij⟩
      rw [← hsq i j hij]
      exact RatQ.sq_pos (φ.scale_ne i)
    -- Every `φ.scale i ≤ 1` (else max > 1 squares to strictly larger!)
    have hle1 : ∀ i : Fin (m + 1), φ.scale i ≤ 1 := by
      rcases exists_fin_max_rat (Nat.zero_lt_succ m) φ.scale with ⟨i0, hi0⟩
      have hmax : φ.scale i0 ≤ 1 := Classical.byContradiction fun hnot => by
        have hgt1 : (1 : RatQ) < φ.scale i0 := RatQ.lt_iff_not_le.mpr hnot
        rcases CommField.row_nonzero_of_invertible hperf i0 with ⟨j0, hj0⟩
        have hlt : φ.scale i0 < φ.scale j0 := by
          rw [← hsq i0 j0 hj0]; exact RatQ.lt_sq_of_one_lt hgt1
        exact (RatQ.lt_iff_not_le.mp hlt) (hi0 j0)
      intro i; exact RatQ.le_trans (hi0 i) hmax
    -- Every `1 ≤ φ.scale i` (else min ∈ (0, 1) squares to strictly smaller!)
    have hge1 : ∀ i : Fin (m + 1), (1 : RatQ) ≤ φ.scale i := by
      rcases exists_fin_min_rat (Nat.zero_lt_succ m) φ.scale with ⟨i0, hi0⟩
      have hmin : (1 : RatQ) ≤ φ.scale i0 := Classical.byContradiction fun hnot => by
        have hlt1 : φ.scale i0 < 1 := RatQ.lt_iff_not_le.mpr hnot
        rcases CommField.row_nonzero_of_invertible hperf i0 with ⟨j0, hj0⟩
        have hlt : φ.scale j0 < φ.scale i0 := by
          rw [← hsq i0 j0 hj0]; exact RatQ.sq_lt_of_pos_lt_one (hpos i0) hlt1
        exact (RatQ.lt_iff_not_le.mp hlt) (hi0 j0)
      intro i; exact RatQ.le_trans hmin (hi0 i)
    exact RatQ.le_antisymm (hle1 k) (hge1 k)

/-- A `Z_(p)`-model `M` is a good-reduction model at `p` when `M ∈ M_n(Z_(p))`, `redMat p M` is invertible,
    and `redMat p M` has the same graph as `M` (equivalently every nonzero `M_{ij}` is a `Z_(p)`-unit). -/
def IsGoodModel {n : Nat} (p : Nat) (hp : IsPrime p) (M : Fin n → Fin n → RatQ) : Prop :=
  isZpMat p hp M ∧
  @CommField.IsInvertible (Fp p) (instCommFieldFp p hp) n (redMat p hp M) ∧
  (∀ i j : Fin n, redMat p hp M i j ≠ Fp.zero p (isPrime_pos hp) ↔ M i j ≠ 0)

theorem IsGoodModel.entry_unit {n : Nat} {p : Nat} {hp : IsPrime p}
    {M : Fin n → Fin n → RatQ} (hg : IsGoodModel p hp M) {i j : Fin n} (hij : M i j ≠ 0) :
    isZpUnit p hp (M i j) :=
  (redMod_ne_zero_iff hp (hg.1 i j)).mp ((hg.2.2 i j).mpr hij)

theorem IsGoodModel.det_unit {n : Nat} {p : Nat} {hp : IsPrime p}
    {M : Fin n → Fin n → RatQ} (hg : IsGoodModel p hp M) :
    isZpUnit p hp (CommField.det M) := by
  have hdetFp : @CommField.det (Fp p) (instCommFieldFp p hp) n (redMat p hp M) ≠ Fp.zero p (isPrime_pos hp) :=
    (@CommField.det_ne_zero_iff_invertible (Fp p) (instCommFieldFp p hp) n _).mpr hg.2.1
  rw [← det_redMod p hp hg.1] at hdetFp
  exact (redMod_ne_zero_iff hp (det_isZp p hp hg.1)).mp hdetFp

theorem IsGoodModel.perfectQ {n : Nat} {p : Nat} {hp : IsPrime p}
    {M : Fin n → Fin n → RatQ} (hg : IsGoodModel p hp M) :
    CommField.IsInvertible M :=
  (CommField.det_ne_zero_iff_invertible M).mp hg.det_unit.1

/-- **Theorem 2B-i (Automatic Z_(p)^*-Integrality of Q-Automorphisms).**
    At any good-reduction model `M` at prime `p`, EVERY Q-automorphism `φ ∈ Aut_Q(M)`
    automatically satisfies `φ.scale i ∈ Z_(p)^*` (`vpQ p (φ.scale i) = 0`) for all `i`. -/
theorem aut_Q_auto_unit {n : Nat} (p : Nat) (hp : IsPrime p)
    {M : Fin n → Fin n → RatQ} (hg : IsGoodModel p hp M) (φ : EvoAut M) :
    ∀ i : Fin n, isZpUnit p hp (φ.scale i) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    have hdouble : ∀ i j : Fin (m + 1), M i j ≠ 0 →
        vpQ p hp (φ.scale j) = 2 * vpQ p hp (φ.scale i) := by
      intro i j hij
      have h := φ.aut_eq i j
      change (φ.scale i * φ.scale i) * M (φ.perm i) (φ.perm j) = φ.scale j * M i j at h
      have hM_perm_ne : M (φ.perm i) (φ.perm j) ≠ 0 := by
        intro hz; rw [hz, RatQ.mul_zero] at h
        exact RatQ.mul_ne_zero (φ.scale_ne j) hij h.symm
      have hv1 := (hg.entry_unit hij).2
      have hv2 := (hg.entry_unit hM_perm_ne).2
      have hv_eq : vpQ p hp ((φ.scale i * φ.scale i) * M (φ.perm i) (φ.perm j))
          = vpQ p hp (φ.scale j * M i j) := by rw [h]
      rw [vpQ_mul hp (RatQ.mul_ne_zero (φ.scale_ne i) (φ.scale_ne i)) hM_perm_ne,
          vpQ_mul hp (φ.scale_ne i) (φ.scale_ne i),
          vpQ_mul hp (φ.scale_ne j) hij, hv1, hv2] at hv_eq
      omega
    rcases exists_fin_max (Nat.zero_lt_succ m) (fun i => (vpQ p hp (φ.scale i)).natAbs) with ⟨i0, hi0⟩
    rcases CommField.row_nonzero_of_invertible hg.perfectQ i0 with ⟨j0, hj0⟩
    have hd := hdouble i0 j0 hj0
    have hle := hi0 j0
    have h0 : (vpQ p hp (φ.scale i0)).natAbs = 0 := by omega
    intro i
    have hle_i := hi0 i
    have hi_abs : (vpQ p hp (φ.scale i)).natAbs = 0 := by omega
    exact ⟨φ.scale_ne i, by omega⟩

/-- Canonical reduction homomorphism `redAut p : Aut_Q(M) → Aut_{F_p}(redMat p M)`. -/
noncomputable def redAut {n : Nat} (p : Nat) (hp : IsPrime p)
    {M : Fin n → Fin n → RatQ} (hg : IsGoodModel p hp M) (φ : EvoAut M) :
    @EvoAut (Fp p) (instCommFieldFp p hp) n (redMat p hp M) :=
  letI : CommField (Fp p) := instCommFieldFp p hp
  { perm := φ.perm
    perm_inv := φ.perm_inv
    left_inv := φ.left_inv
    right_inv := φ.right_inv
    scale := fun i => redMod p hp (φ.scale i)
    scale_ne := fun i =>
      (redMod_ne_zero_iff hp (isZp_of_unit hp (aut_Q_auto_unit p hp hg φ i))).mpr
        (aut_Q_auto_unit p hp hg φ i)
    aut_eq := fun i j => by
      have hsi := isZp_of_unit hp (aut_Q_auto_unit p hp hg φ i)
      have hsj := isZp_of_unit hp (aut_Q_auto_unit p hp hg φ j)
      have hM1 := hg.1 (φ.perm i) (φ.perm j)
      have hM2 := hg.1 i j
      change Fp.mul (isPrime_pos hp) (Fp.mul (isPrime_pos hp) (redMod p hp (φ.scale i)) (redMod p hp (φ.scale i)))
          (redMod p hp (M (φ.perm i) (φ.perm j)))
        = Fp.mul (isPrime_pos hp) (redMod p hp (φ.scale j)) (redMod p hp (M i j))
      rw [← redMod_mul hp hsi hsi, ← redMod_mul hp (isZp_mul hp hsi hsi) hM1,
          ← redMod_mul hp hsj hM2]
      exact congrArg (redMod p hp) (φ.aut_eq i j) }

/-- **Theorem 2B-ii (Homomorphism Property and Injectivity of `redAut p` for ALL Good Primes, Including `p = 2`).** -/
theorem redAut_id {n : Nat} (p : Nat) (hp : IsPrime p)
    {M : Fin n → Fin n → RatQ} (hg : IsGoodModel p hp M) :
    redAut p hp hg (EvoAut.id M) = @EvoAut.id (Fp p) (instCommFieldFp p hp) n (redMat p hp M) := by
  letI : CommField (Fp p) := instCommFieldFp p hp
  apply EvoAut.ext
  · rfl
  · funext i; exact redMod_one hp

theorem redAut_comp {n : Nat} (p : Nat) (hp : IsPrime p)
    {M : Fin n → Fin n → RatQ} (hg : IsGoodModel p hp M) (ψ φ : EvoAut M) :
    redAut p hp hg (EvoAut.comp ψ φ) =
      @EvoAut.comp (Fp p) (instCommFieldFp p hp) n (redMat p hp M)
        (redAut p hp hg ψ) (redAut p hp hg φ) := by
  letI : CommField (Fp p) := instCommFieldFp p hp
  apply EvoAut.ext
  · rfl
  · funext i
    exact redMod_mul hp (isZp_of_unit hp (aut_Q_auto_unit p hp hg φ i))
      (isZp_of_unit hp (aut_Q_auto_unit p hp hg ψ (φ.perm i)))

theorem redAut_injective {n : Nat} (p : Nat) (hp : IsPrime p)
    {M : Fin n → Fin n → RatQ} (hg : IsGoodModel p hp M) {φ ψ : EvoAut M}
    (heq : redAut p hp hg φ = redAut p hp hg ψ) : φ = ψ := by
  have hperm : φ.perm = ψ.perm := congrArg (@EvoAut.perm (Fp p) (instCommFieldFp p hp) n (redMat p hp M)) heq
  -- Form ψ⁻¹ ∘ φ, which is diagonal, hence id by Theorem 2A!
  let ψinv : EvoAut M :=
    { perm := ψ.perm_inv
      perm_inv := ψ.perm
      left_inv := ψ.right_inv
      right_inv := ψ.left_inv
      scale := fun i => RatQ.inv (ψ.scale (ψ.perm_inv i))
      scale_ne := fun i => RatQ.inv_ne_zero (ψ.scale_ne (ψ.perm_inv i))
      aut_eq := fun i j => by
        have h := ψ.aut_eq (ψ.perm_inv i) (ψ.perm_inv j)
        rw [ψ.right_inv i, ψ.right_inv j] at h
        change (ψ.scale (ψ.perm_inv i) * ψ.scale (ψ.perm_inv i)) * M i j
            = ψ.scale (ψ.perm_inv j) * M (ψ.perm_inv i) (ψ.perm_inv j) at h
        change (RatQ.inv (ψ.scale (ψ.perm_inv i)) * RatQ.inv (ψ.scale (ψ.perm_inv i)))
            * M (ψ.perm_inv i) (ψ.perm_inv j)
          = RatQ.inv (ψ.scale (ψ.perm_inv j)) * M i j
        have hi := ψ.scale_ne (ψ.perm_inv i)
        have hj := ψ.scale_ne (ψ.perm_inv j)
        have h1 : M (ψ.perm_inv i) (ψ.perm_inv j)
            = RatQ.inv (ψ.scale (ψ.perm_inv j)) * ((ψ.scale (ψ.perm_inv i) * ψ.scale (ψ.perm_inv i)) * M i j) := by
          rw [h, ← RatQ.mul_assoc, RatQ.inv_mul_cancel hj, RatQ.one_mul]
        rw [h1]
        calc (RatQ.inv (ψ.scale (ψ.perm_inv i)) * RatQ.inv (ψ.scale (ψ.perm_inv i)))
                * (RatQ.inv (ψ.scale (ψ.perm_inv j)) * ((ψ.scale (ψ.perm_inv i) * ψ.scale (ψ.perm_inv i)) * M i j))
            = RatQ.inv (ψ.scale (ψ.perm_inv j))
                * (((RatQ.inv (ψ.scale (ψ.perm_inv i)) * ψ.scale (ψ.perm_inv i))
                    * (RatQ.inv (ψ.scale (ψ.perm_inv i)) * ψ.scale (ψ.perm_inv i))) * M i j) := by
              let a := RatQ.inv (ψ.scale (ψ.perm_inv i))
              let b := ψ.scale (ψ.perm_inv i)
              let c := RatQ.inv (ψ.scale (ψ.perm_inv j))
              change (a * a) * (c * ((b * b) * M i j)) = c * (((a * b) * (a * b)) * M i j)
              have h4 : (a * a) * (b * b) = (a * b) * (a * b) := by
                rw [RatQ.mul_assoc a, ← RatQ.mul_assoc a b, RatQ.mul_comm a b, RatQ.mul_assoc b,
                    ← RatQ.mul_assoc a b, RatQ.mul_comm b a]
              rw [← RatQ.mul_assoc (a * a) c, RatQ.mul_comm (a * a) c, RatQ.mul_assoc c,
                  ← RatQ.mul_assoc (a * a) (b * b), h4]
          _ = RatQ.inv (ψ.scale (ψ.perm_inv j)) * M i j := by
              rw [RatQ.inv_mul_cancel hi, RatQ.one_mul, RatQ.one_mul] }
  have hdiag : (EvoAut.comp ψinv φ).perm = fun i => i := by
    funext i; change ψ.perm_inv (φ.perm i) = i; rw [hperm, ψ.left_inv]
  have hid := diag_aut_Q_trivial hg.perfectQ (EvoAut.comp ψinv φ) hdiag
  apply EvoAut.ext hperm
  funext i
  have hsc : (EvoAut.comp ψinv φ).scale i = 1 := congrFun (congrArg EvoAut.scale hid) i
  change φ.scale i * RatQ.inv (ψ.scale (ψ.perm_inv (φ.perm i))) = 1 at hsc
  rw [hperm, ψ.left_inv] at hsc
  calc φ.scale i = (φ.scale i * RatQ.inv (ψ.scale i)) * ψ.scale i := by
        rw [RatQ.mul_assoc, RatQ.inv_mul_cancel (ψ.scale_ne i), RatQ.mul_one]
    _ = ψ.scale i := by rw [hsc, RatQ.one_mul]

/-! ### Section 9: Part 3 — Idempotents Before and After Reduction -/

/-- An idempotent of the evolution algebra with structure matrix `M` over field `K`:
    `∑_i x_i^2 * M_{ij} = x_j` for all `j`. -/
def IsIdemp {K : Type} [F : CommField K] {n : Nat} (M : Fin n → Fin n → K) (x : Fin n → K) : Prop :=
  ∀ j : Fin n, CommField.finSum (fun i => F.mul (F.mul (x i) (x i)) (M i j)) = x j

/-- Equivalent inverse-matrix form of the idempotent equation: `x_i^2 = ∑_j x_j * N_{ji}` where `M * N = I`. -/
theorem idemp_inv_eq {K : Type} [F : CommField K] {n : Nat}
    {M N : Fin n → Fin n → K} (hMN : CommField.matMul M N = CommField.matId n)
    {x : Fin n → K} (hx : IsIdemp M x) (i : Fin n) :
    F.mul (x i) (x i) = CommField.finSum (fun j => F.mul (x j) (N j i)) := by
  symm
  calc CommField.finSum (fun j => F.mul (x j) (N j i))
      = CommField.finSum (fun j => F.mul (CommField.finSum (fun k => F.mul (F.mul (x k) (x k)) (M k j))) (N j i)) := by
        apply CommField.finSum_congr; intro j; rw [hx j]
    _ = CommField.finSum (fun j => CommField.finSum (fun k => F.mul (F.mul (F.mul (x k) (x k)) (M k j)) (N j i))) := by
        apply CommField.finSum_congr; intro j; rw [← CommField.finSum_mul_right]
    _ = CommField.finSum (fun k => CommField.finSum (fun j => F.mul (F.mul (F.mul (x k) (x k)) (M k j)) (N j i))) :=
        CommField.finSum_comm _
    _ = CommField.finSum (fun k => F.mul (F.mul (x k) (x k)) (CommField.matMul M N k i)) := by
        apply CommField.finSum_congr; intro k
        unfold CommField.matMul; rw [← CommField.finSum_mul_left]
        apply CommField.finSum_congr; intro j; exact F.mul_assoc _ _ _
    _ = F.mul (x i) (x i) := by
        rw [hMN]
        rw [CommField.finSum_single i _ (fun k hk => by unfold CommField.matId; simp [hk, CommField.mul_zero])]
        unfold CommField.matId; simp [CommField.mul_one]

/-- Valuation lower bound on a finite sum in `RatQ`: if every term `f j` satisfies
    `f j = 0 ∨ m ≤ vpQ p (f j)`, then so does `finSum f`. -/
theorem vpQ_finSum_ge {n : Nat} (p : Nat) (hp : IsPrime p) (m : Int) (f : Fin n → RatQ)
    (hf : ∀ j : Fin n, f j = 0 ∨ m ≤ vpQ p hp (f j)) :
    CommField.finSum f = 0 ∨ m ≤ vpQ p hp (CommField.finSum f) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have hstep : CommField.finSum f = f ⟨0, Nat.zero_lt_succ k⟩ + CommField.finSum (fun i : Fin k => f i.succ) := rfl
    rw [hstep]
    rcases hf ⟨0, Nat.zero_lt_succ k⟩ with h0 | h0
    · rw [h0, RatQ.zero_add]; exact ih (fun i => f i.succ) (fun i => hf i.succ)
    · rcases ih (fun i => f i.succ) (fun i => hf i.succ) with h1 | h1
      · rw [h1, RatQ.add_zero]; exact Or.inr h0
      · by_cases hsum0 : f ⟨0, Nat.zero_lt_succ k⟩ + CommField.finSum (fun i : Fin k => f i.succ) = 0
        · exact Or.inl hsum0
        · right
          by_cases hf0 : f ⟨0, Nat.zero_lt_succ k⟩ = 0
          · rw [hf0, RatQ.zero_add]; exact h1
          · by_cases hrest0 : CommField.finSum (fun i : Fin k => f i.succ) = 0
            · rw [hrest0, RatQ.add_zero]; exact h0
            · have hge := vpQ_add_ge hp hf0 hrest0 hsum0
              exact Int.le_trans (by omega) hge

/-- Helper: minimum of a nonempty `Fin n → Int` function. -/
theorem exists_fin_min_int {n : Nat} (hn : 0 < n) (f : Fin n → Int) :
    ∃ i0 : Fin n, ∀ i : Fin n, f i0 ≤ f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨⟨0, by omega⟩, fun i => ?_⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
      rw [hi]; exact Int.le_refl _
    | succ m' =>
      rcases ih (by omega) (fun i => f i.succ) with ⟨i1, hi1⟩
      by_cases h0 : f ⟨0, by omega⟩ ≤ f i1.succ
      · refine ⟨⟨0, by omega⟩, fun i => ?_⟩
        cases i using Fin.cases with
        | zero => exact Int.le_refl _
        | succ i' => exact Int.le_trans h0 (hi1 i')
      · refine ⟨i1.succ, fun i => ?_⟩
        cases i using Fin.cases with
        | zero =>
          change f i1.succ ≤ f ⟨0, by omega⟩
          omega
        | succ i' => exact hi1 i'

/-- **Theorem 3A (Automatic Z_(p)-Integrality of Q-Idempotents & Well-Defined Equivariant Reduction Map).**
    At any good-reduction model `M` at prime `p`, EVERY Q-idempotent `x` automatically lies in `Z_(p)^n`,
    and reducing modulo `p` yields an F_p-idempotent of `redMat p M`. -/
theorem idemp_Q_auto_integral {n : Nat} (p : Nat) (hp : IsPrime p)
    {M : Fin n → Fin n → RatQ} (hg : IsGoodModel p hp M)
    {x : Fin n → RatQ} (hx : IsIdemp M x) :
    ∀ i : Fin n, isZp p hp (x i) := by
  rcases hg.perfectQ with ⟨N, hMN, hNM⟩
  have hNzp : isZpMat p hp N := inv_isZp_of_unit_det p hp hg.1 hg.det_unit hMN hNM
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    open Classical in
    let v : Fin (m + 1) → Int := fun i => if x i = 0 then 0 else vpQ p hp (x i)
    rcases exists_fin_min_int (Nat.zero_lt_succ m) v with ⟨i0, hi0⟩
    have hv_nonneg : 0 ≤ v i0 := Classical.byContradiction fun hlt => by
      have hneg : v i0 < 0 := by omega
      have hxi0_ne : x i0 ≠ 0 := by
        intro hz; dsimp only [v] at hneg; simp [hz] at hneg
      have hv_eq : v i0 = vpQ p hp (x i0) := by dsimp only [v]; simp [hxi0_ne]
      have hsq : x i0 * x i0 = CommField.finSum (fun j => x j * N j i0) := idemp_inv_eq hMN hx i0
      have hsum_ge : CommField.finSum (fun j => x j * N j i0) = 0 ∨
          v i0 ≤ vpQ p hp (CommField.finSum (fun j => x j * N j i0)) := by
        apply vpQ_finSum_ge p hp (v i0)
        intro j
        by_cases hxj : x j = 0
        · left; rw [hxj, RatQ.zero_mul]
        · by_cases hNj : N j i0 = 0
          · left; rw [hNj, RatQ.mul_zero]
          · right
            rw [vpQ_mul hp hxj hNj]
            have hle := hi0 j
            dsimp only [v] at hle; simp [hxj] at hle
            rcases hNzp j i0 with h0 | hNge
            · exact absurd h0 hNj
            · omega
      rw [← hsq] at hsum_ge
      rcases hsum_ge with hsq0 | hsq_ge
      · exact RatQ.mul_ne_zero hxi0_ne hxi0_ne hsq0
      · rw [vpQ_mul hp hxi0_ne hxi0_ne] at hsq_ge
        omega
    intro i
    by_cases hxi : x i = 0
    · exact Or.inl hxi
    · right
      have hle : v i0 ≤ v i := hi0 i
      dsimp only [v] at hle; simp [hxi] at hle
      exact Int.le_trans hv_nonneg hle

/-- Reduction of a Q-idempotent modulo `p`. -/
noncomputable def redIdemp {n : Nat} (p : Nat) (hp : IsPrime p) (x : Fin n → RatQ) : Fin n → Fp p :=
  fun i => redMod p hp (x i)

theorem redIdemp_isIdemp {n : Nat} (p : Nat) (hp : IsPrime p)
    {M : Fin n → Fin n → RatQ} (hg : IsGoodModel p hp M)
    {x : Fin n → RatQ} (hx : IsIdemp M x) :
    @IsIdemp (Fp p) (instCommFieldFp p hp) n (redMat p hp M) (redIdemp p hp x) := by
  have hxzp := idemp_Q_auto_integral p hp hg hx
  intro j
  have hsum : redMod p hp (CommField.finSum (fun i => (x i * x i) * M i j)) = redMod p hp (x j) :=
    congrArg (redMod p hp) (hx j)
  rw [redMod_finSum p hp (fun i => isZp_mul hp (isZp_mul hp (hxzp i) (hxzp i)) (hg.1 i j))] at hsum
  unfold redIdemp
  rw [← hsum]
  apply @CommField.finSum_congr (Fp p) (instCommFieldFp p hp)
  intro i
  rw [redMod_mul hp (isZp_mul hp (hxzp i) (hxzp i)) (hg.1 i j), redMod_mul hp (hxzp i) (hxzp i)]
  rfl

/-- Action of `EvoAut M` on vectors: `(φ • x)_k = φ.scale (φ.perm_inv k) * x (φ.perm_inv k)`. -/
def autAct {K : Type} [F : CommField K] {n : Nat} {M : Fin n → Fin n → K}
    (φ : EvoAut M) (x : Fin n → K) : Fin n → K :=
  fun k => F.mul (φ.scale (φ.perm_inv k)) (x (φ.perm_inv k))

/-- `redIdemp p` is equivariant with respect to `redAut p`. -/
theorem redIdemp_equivariant {n : Nat} (p : Nat) (hp : IsPrime p)
    {M : Fin n → Fin n → RatQ} (hg : IsGoodModel p hp M)
    (φ : EvoAut M) {x : Fin n → RatQ} (hx : IsIdemp M x) :
    redIdemp p hp (autAct φ x) =
      @autAct (Fp p) (instCommFieldFp p hp) n (redMat p hp M) (redAut p hp hg φ) (redIdemp p hp x) := by
  funext k
  have hxzp := idemp_Q_auto_integral p hp hg hx (φ.perm_inv k)
  have hszp := isZp_of_unit hp (aut_Q_auto_unit p hp hg φ (φ.perm_inv k))
  change redMod p hp (φ.scale (φ.perm_inv k) * x (φ.perm_inv k))
    = Fp.mul (isPrime_pos hp) (redMod p hp (φ.scale (φ.perm_inv k))) (redMod p hp (x (φ.perm_inv k)))
  exact redMod_mul hp hszp hxzp

/-- **Theorem 3B (Jacobian Non-Collision Criterion for Idempotents).**
    If two distinct Q-idempotents `x ≠ y` collide modulo `p` (`redIdemp p x = redIdemp p y`),
    then there exists a NONZERO vector `v : Fin n → Fp p` in the kernel of the Jacobian
    `v ↦ v · (2 diag(redIdemp p x) (redMat p M) - I)`:
      `∀ j, ∑_i (2 * x̄_i * M̄_{ij}) * v_i = v_j`. -/
theorem idemp_collision_jacobian_singular {n : Nat} (p : Nat) (hp : IsPrime p)
    {M : Fin n → Fin n → RatQ} (hg : IsGoodModel p hp M)
    {x y : Fin n → RatQ} (hx : IsIdemp M x) (hy : IsIdemp M y)
    (hne : x ≠ y) (hcol : redIdemp p hp x = redIdemp p hp y) :
    ∃ v : Fin n → Fp p, (∃ i0 : Fin n, v i0 ≠ Fp.zero p (isPrime_pos hp)) ∧
      ∀ j : Fin n,
        @CommField.finSum (Fp p) (instCommFieldFp p hp) n
          (fun i => Fp.mul (isPrime_pos hp)
            (Fp.mul (isPrime_pos hp) (Fp.ofInt p (isPrime_pos hp) 2)
              (Fp.mul (isPrime_pos hp) (redIdemp p hp x i) (redMat p hp M i j)))
            (v i)) = v j := by
  have hxzp := idemp_Q_auto_integral p hp hg hx
  have hyzp := idemp_Q_auto_integral p hp hg hy
  -- Find an index where `y i - x i ≠ 0`
  have hex_ne : ∃ i : Fin n, y i - x i ≠ 0 := Classical.byContradiction fun h => by
    apply hne; funext i
    have h0 : y i - x i = 0 := Classical.byContradiction fun hne0 => h ⟨i, hne0⟩
    have hadd : x i + (y i - x i) = x i + 0 := by rw [h0]
    rw [RatQ.add_zero] at hadd
    calc x i = x i + (y i + (-x i)) := hadd.symm
      _ = y i + (x i + (-x i)) := by rw [← RatQ.add_assoc, RatQ.add_comm (x i) (y i), RatQ.add_assoc]
      _ = y i := by rw [RatQ.add_neg_cancel, RatQ.add_zero]
  cases n with
  | zero => rcases hex_ne with ⟨i, _⟩; exact Fin.elim0 i
  | succ m =>
    -- Every `y i - x i` has `redMod p (y i - x i) = 0`, so whenever `y i - x i ≠ 0`, `vpQ p (y i - x i) ≥ 1`.
    have hdiff_zp : ∀ i, isZp p hp (y i - x i) := fun i => isZp_add hp (hyzp i) (isZp_neg hp (hxzp i))
    have hdiff_vpos : ∀ i, y i - x i ≠ 0 → 1 ≤ vpQ p hp (y i - x i) := by
      intro i hi
      have hred0 : redMod p hp (y i - x i) = Fp.zero p (isPrime_pos hp) := by
        rw [show y i - x i = y i + (-x i) from rfl, redMod_add hp (hyzp i) (isZp_neg hp (hxzp i)),
            redMod_neg hp (hxzp i)]
        have hci : redMod p hp (x i) = redMod p hp (y i) := congrFun hcol i
        rw [hci]; exact Fp.add_neg_cancel (isPrime_pos hp) _
      have hnu : ¬ isZpUnit p hp (y i - x i) := by
        intro hu; exact ((redMod_ne_zero_iff hp (hdiff_zp i)).mpr hu) hred0
      rcases hdiff_zp i with h0 | hge
      · exact absurd h0 hi
      · have hne0 : vpQ p hp (y i - x i) ≠ 0 := fun hv0 => hnu ⟨hi, hv0⟩
        omega
    rcases hex_ne with ⟨i1, hi1⟩
    let Mval : Int := vpQ p hp (y i1 - x i1)
    open Classical in
    let w : Fin (m + 1) → Int := fun i => if y i - x i = 0 then Mval + 1 else vpQ p hp (y i - x i)
    rcases exists_fin_min_int (Nat.zero_lt_succ m) w with ⟨i0, hi0⟩
    have hi0_le : w i0 ≤ Mval := by
      have h := hi0 i1; dsimp only [w] at h; simp [hi1] at h; exact h
    have hi0_ne : y i0 - x i0 ≠ 0 := by
      intro hz; dsimp only [w] at hi0_le; simp [hz] at hi0_le; omega
    let r : Int := vpQ p hp (y i0 - x i0)
    have hr_pos : 1 ≤ r := hdiff_vpos i0 hi0_ne
    let scale := powP p hp (-r)
    have hscale_ne : scale ≠ 0 := powP_ne_zero hp (-r)
    have hscale_v : vpQ p hp scale = -r := vpQ_powP hp (-r)
    let u : Fin (m + 1) → RatQ := fun i => scale * (y i - x i)
    have huzp : ∀ i, isZp p hp (u i) := by
      intro i
      by_cases hi : y i - x i = 0
      · left; dsimp only [u]; rw [hi, RatQ.mul_zero]
      · right; dsimp only [u]
        rw [vpQ_mul hp hscale_ne hi, hscale_v]
        have hle := hi0 i
        dsimp only [w] at hle; simp [hi, hi0_ne] at hle
        omega
    have hu0_unit : isZpUnit p hp (u i0) := by
      refine ⟨RatQ.mul_ne_zero hscale_ne hi0_ne, ?_⟩
      dsimp only [u]; rw [vpQ_mul hp hscale_ne hi0_ne, hscale_v]; omega
    have hu_eq : ∀ j : Fin (m + 1),
        CommField.finSum (fun i => (u i * (y i + x i)) * M i j) = u j := by
      intro j
      have hterm : ∀ i : Fin (m + 1), (u i * (y i + x i)) * M i j = scale * ((y i * y i) * M i j + (-((x i * x i) * M i j))) := by
        intro i
        dsimp only [u]
        have hdiff_sq : (y i - x i) * (y i + x i) = y i * y i + -(x i * x i) := by
          change (y i + -x i) * (y i + x i) = y i * y i + -(x i * x i)
          rw [RatQ.right_distrib, RatQ.left_distrib, RatQ.left_distrib]
          have h1 : (-x i) * y i = -(y i * x i) := by
            rw [RatQ.mul_comm]; exact CommField.mul_neg (K := RatQ) (y i) (x i)
          have h2 : (-x i) * x i = -(x i * x i) := CommField.neg_mul (K := RatQ) (x i) (x i)
          rw [h1, h2]
          calc (y i * y i + y i * x i) + (-(y i * x i) + -(x i * x i))
              = y i * y i + ((y i * x i + -(y i * x i)) + -(x i * x i)) := by
                rw [RatQ.add_assoc, ← RatQ.add_assoc (y i * x i)]
            _ = y i * y i + -(x i * x i) := by rw [RatQ.add_neg_cancel, RatQ.zero_add]
        calc (scale * (y i - x i) * (y i + x i)) * M i j
            = scale * (((y i - x i) * (y i + x i)) * M i j) := by
              rw [RatQ.mul_assoc, RatQ.mul_assoc, ← RatQ.mul_assoc (y i - x i)]
          _ = scale * ((y i * y i + -(x i * x i)) * M i j) := by rw [hdiff_sq]
          _ = scale * ((y i * y i) * M i j + -((x i * x i) * M i j)) := by
              rw [RatQ.right_distrib]
              have hnm : (-(x i * x i)) * M i j = -((x i * x i) * M i j) := CommField.neg_mul (K := RatQ) (x i * x i) (M i j)
              rw [hnm]
      rw [CommField.finSum_congr hterm]
      have hpull : CommField.finSum (fun i => scale * ((y i * y i) * M i j + -((x i * x i) * M i j)))
          = scale * CommField.finSum (fun i => (y i * y i) * M i j + -((x i * x i) * M i j)) :=
        CommField.finSum_mul_left (K := RatQ) scale _
      rw [hpull]
      have hadd : CommField.finSum (fun i => (y i * y i) * M i j + -((x i * x i) * M i j))
          = CommField.finSum (fun i => (y i * y i) * M i j) + CommField.finSum (fun i => -((x i * x i) * M i j)) :=
        CommField.finSum_add (K := RatQ) _ _
      have hneg : CommField.finSum (fun i => -((x i * x i) * M i j))
          = -(CommField.finSum (fun i => (x i * x i) * M i j)) :=
        CommField.finSum_neg (K := RatQ) _
      have hyj : CommField.finSum (fun i => (y i * y i) * M i j) = y j := hy j
      have hxj : CommField.finSum (fun i => (x i * x i) * M i j) = x j := hx j
      rw [hadd, hneg, hyj, hxj]
      rfl
    refine ⟨fun i => redMod p hp (u i), ⟨i0, (redMod_ne_zero_iff hp (huzp i0)).mpr hu0_unit⟩, ?_⟩
    intro j
    have hred := congrArg (redMod p hp) (hu_eq j)
    rw [redMod_finSum p hp (fun i => isZp_mul hp (isZp_mul hp (huzp i) (isZp_add hp (hyzp i) (hxzp i))) (hg.1 i j))] at hred
    dsimp only
    rw [← hred]
    apply @CommField.finSum_congr (Fp p) (instCommFieldFp p hp)
    intro i
    rw [redMod_mul hp (isZp_mul hp (huzp i) (isZp_add hp (hyzp i) (hxzp i))) (hg.1 i j),
        redMod_mul hp (huzp i) (isZp_add hp (hyzp i) (hxzp i)),
        redMod_add hp (hyzp i) (hxzp i)]
    have hci : redMod p hp (y i) = redMod p hp (x i) := (congrFun hcol i).symm
    rw [hci]
    have htwo : Fp.mul (isPrime_pos hp) (Fp.ofInt p (isPrime_pos hp) 2) (redMod p hp (x i))
        = Fp.add (isPrime_pos hp) (redMod p hp (x i)) (redMod p hp (x i)) := by
      have h2eq : Fp.ofInt p (isPrime_pos hp) 2 = Fp.add (isPrime_pos hp) (Fp.one p hp) (Fp.one p hp) := by
        rw [← Fp.ofInt_one hp, ← Fp.ofInt_add]; rfl
      rw [h2eq, Fp.mul_comm, Fp.left_distrib, Fp.mul_comm _ (Fp.one p hp), Fp.one_mul]
    unfold redIdemp redMat
    rw [← Fp.mul_assoc (Fp.ofInt p (isPrime_pos hp) 2), htwo]
    rw [Fp.mul_assoc, Fp.mul_comm (redMod p hp (M i j)) (redMod p hp (u i)),
        ← Fp.mul_assoc (Fp.add _ _ _), Fp.mul_comm (Fp.add _ _ _) (redMod p hp (u i))]

/-! ### Section 10: Sharp Explicit Witnesses & Universal Local-Global Obstructions -/

/-- Helper: 2×2 matrix constructor over any type `α`. -/
def mat2 {α : Type} (a b c d : α) : Fin 2 → Fin 2 → α
  | ⟨0, _⟩, ⟨0, _⟩ => a
  | ⟨0, _⟩, ⟨1, _⟩ => b
  | ⟨1, _⟩, ⟨0, _⟩ => c
  | ⟨1, _⟩, ⟨1, _⟩ => d

theorem det_mat2 {K : Type} [F : CommField K] (a b c d : K) :
    CommField.det (mat2 a b c d) = F.add (F.mul a d) (F.neg (F.mul b c)) := by
  change F.add (F.mul F.one (F.mul a (F.add (F.mul F.one (F.mul d F.one)) F.zero)))
      (F.add (F.mul (F.neg F.one) (F.mul b (F.add (F.mul F.one (F.mul c F.one)) F.zero))) F.zero)
    = F.add (F.mul a d) (F.neg (F.mul b c))
  rw [F.one_mul, F.one_mul, F.one_mul, CommField.mul_one, CommField.mul_one,
      CommField.add_zero, CommField.add_zero, CommField.add_zero,
      CommField.neg_mul, F.one_mul]

theorem isPrime_2 : IsPrime 2 := by
  refine ⟨by omega, fun d ⟨k, hk⟩ => ?_⟩
  cases d with
  | zero => simp at hk
  | succ d =>
    cases d with
    | zero => exact Or.inl rfl
    | succ d =>
      cases d with
      | zero => exact Or.inr rfl
      | succ d =>
        cases k with
        | zero => simp at hk
        | succ k =>
          have h1 : d + 3 ≤ (d + 3) * (k + 1) := Nat.le_mul_of_pos_right (d + 3) (Nat.succ_pos k)
          rw [← hk] at h1; omega

theorem isPrime_5 : IsPrime 5 := by
  refine ⟨by omega, fun d ⟨k, hk⟩ => ?_⟩
  have hle : d ≤ 5 := by
    cases k with
    | zero => simp at hk
    | succ k => have h1 : d ≤ d * (k + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos k); omega
  match d with
  | 0 => simp at hk
  | 1 => exact Or.inl rfl
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact Or.inr rfl
  | _ + 6 => omega

theorem isPrime_7 : IsPrime 7 := by
  refine ⟨by omega, fun d ⟨k, hk⟩ => ?_⟩
  have hle : d ≤ 7 := by
    cases k with
    | zero => simp at hk
    | succ k => have h1 : d ≤ d * (k + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos k); omega
  match d with
  | 0 => simp at hk
  | 1 => exact Or.inl rfl
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact Or.inr rfl
  | _ + 8 => omega

theorem ofInt_ne_zero {a : Int} (ha : a ≠ 0) : RatQ.ofInt a ≠ 0 :=
  fun h => ha (RatQ.ofInt_inj h)

/-- **Witness 1A (Rescaled Good Reduction at an Apparent Bad Prime):**
    For ANY prime `p`, `M = [[0, p], [p, 0]]` has `v_p(M_{01}) = v_p(M_{10}) = 1` and `v_p(det M) = 2`,
    yet `k = (-1, -1)` yields a good-reduction `Z_(p)`-model at `p`. -/
theorem witness_rescaled_good (p : Nat) (hp : IsPrime p) :
    HasGoodReduction p hp (mat2 0 (RatQ.ofInt (p : Int)) (RatQ.ofInt (p : Int)) 0) := by
  let M := mat2 0 (RatQ.ofInt (p : Int)) (RatQ.ofInt (p : Int)) 0
  have hp_ne : (p : Int) ≠ 0 := by have := hp.1; omega
  have hdet : CommField.det M = RatQ.ofInt (-((p : Int) * (p : Int))) := by
    rw [det_mat2]
    change (0 : RatQ) * 0 + -(RatQ.ofInt (p : Int) * RatQ.ofInt (p : Int)) = RatQ.ofInt (-((p : Int) * (p : Int)))
    rw [RatQ.zero_mul, RatQ.zero_add, ← RatQ.ofInt_mul, ← RatQ.ofInt_neg]
  have hdet_ne : CommField.det M ≠ 0 := by
    rw [hdet]
    apply ofInt_ne_zero
    intro h
    have hp2 : (p : Int) * (p : Int) = 0 := by omega
    rcases Int.mul_eq_zero.mp hp2 with h1 | h1 <;> omega
  have hperf : CommField.IsInvertible M := (CommField.det_ne_zero_iff_invertible M).mp hdet_ne
  rw [good_reduction_iff p hp M hperf]
  refine ⟨fun _ => -1, ?_, ?_⟩
  · intro i j hij
    have hvp : vpQ p hp (RatQ.ofInt (p : Int)) = 1 := by
      rw [vpQ_ofInt hp hp_ne]; unfold vpInt
      have habs : ((p : Int)).natAbs = p := by simp
      rw [habs, vpNat_self hp.1]; rfl
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
    | ⟨0, _⟩, ⟨1, _⟩ =>
      change (-1 : Int) - 2 * (-1) = vpQ p hp (RatQ.ofInt (p : Int))
      rw [hvp]; rfl
    | ⟨1, _⟩, ⟨0, _⟩ =>
      change (-1 : Int) - 2 * (-1) = vpQ p hp (RatQ.ofInt (p : Int))
      rw [hvp]; rfl
  · have hneg_ne : -((p : Int) * (p : Int)) ≠ 0 := by
      intro h; have hp2 : (p : Int) * (p : Int) = 0 := by omega
      rcases Int.mul_eq_zero.mp hp2 with h1 | h1 <;> omega
    rw [hdet, vpQ_ofInt hp hneg_ne, vpInt_neg, vpInt_mul hp hp_ne hp_ne]
    have hvp : vpInt p (p : Int) = 1 := by
      unfold vpInt; have habs : ((p : Int)).natAbs = p := by simp
      rw [habs, vpNat_self hp.1]
    rw [hvp]
    rfl

/-- **Witness 1B (Combinatorial Valuation Obstruction vs Odd Good Reduction):**
    For `M = [[0, 1], [2, 0]]`, `p = 2` has NO good reduction (edge-valuation system forces `-3 * k 0 = 1`),
    whereas EVERY odd prime `p` (`IsPrime p`, `p ≠ 2`) has `IsGoodModel p hp M` (hence `HasGoodReduction`). -/
def matTwoCycle2 : Fin 2 → Fin 2 → RatQ := mat2 0 1 (RatQ.ofInt 2) 0

theorem det_matTwoCycle2 : CommField.det matTwoCycle2 = RatQ.ofInt (-2) := by
  unfold matTwoCycle2
  rw [det_mat2]
  change (0 : RatQ) * 0 + -(1 * RatQ.ofInt 2) = RatQ.ofInt (-2)
  rw [RatQ.zero_mul, RatQ.zero_add, RatQ.one_mul, ← RatQ.ofInt_neg]

theorem perfect_matTwoCycle2 : CommField.IsInvertible matTwoCycle2 := by
  rw [← CommField.det_ne_zero_iff_invertible, det_matTwoCycle2]
  exact ofInt_ne_zero (by omega)

theorem witness_valuation_obstruction_p2 : ¬ HasGoodReduction 2 isPrime_2 matTwoCycle2 := by
  rw [good_reduction_iff 2 isPrime_2 matTwoCycle2 perfect_matTwoCycle2]
  rintro ⟨k, hedge, _⟩
  have h01 : matTwoCycle2 ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := ofInt_ne_zero (a := 1) (by omega)
  have h10 : matTwoCycle2 ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := ofInt_ne_zero (a := 2) (by omega)
  have e01 := hedge ⟨0, by omega⟩ ⟨1, by omega⟩ h01
  have e10 := hedge ⟨1, by omega⟩ ⟨0, by omega⟩ h10
  change k ⟨1, by omega⟩ - 2 * k ⟨0, by omega⟩ = vpQ 2 isPrime_2 1 at e01
  change k ⟨0, by omega⟩ - 2 * k ⟨1, by omega⟩ = vpQ 2 isPrime_2 (RatQ.ofInt 2) at e10
  rw [vpQ_one isPrime_2] at e01
  rw [vpQ_ofInt isPrime_2 (a := 2) (by omega)] at e10
  have hv2 : vpInt 2 2 = 1 := by unfold vpInt; exact vpNat_self (by omega)
  rw [hv2] at e10
  omega

theorem isGoodModel_matTwoCycle2_odd {p : Nat} (hp : IsPrime p) (hodd : p ≠ 2) :
    IsGoodModel p hp matTwoCycle2 := by
  have hnd2 : ¬ p ∣ 2 := by
    intro ⟨k, hk⟩
    have hp2 := hp.1
    cases k with
    | zero => simp at hk
    | succ k =>
      cases k with
      | zero => simp at hk; exact hodd hk.symm
      | succ k =>
        have h1 : 2 * p ≤ p * (k + 2) := by
          rw [Nat.mul_comm 2 p]; exact Nat.mul_le_mul_left p (by omega)
        rw [← hk] at h1; omega
  have h2unit : isZpUnit p hp (RatQ.ofInt 2) := by
    refine ⟨ofInt_ne_zero (a := 2) (by omega), ?_⟩
    rw [vpQ_ofInt hp (a := 2) (by omega)]
    unfold vpInt
    have : vpNat p 2 = 0 := vpNat_eq_zero_of_not_dvd hnd2
    simp [this]
  have h1unit : isZpUnit p hp 1 := ⟨ofInt_ne_zero (a := 1) (by omega), vpQ_one hp⟩
  have hzp : isZpMat p hp matTwoCycle2 := by
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact isZp_zero hp
    | ⟨0, _⟩, ⟨1, _⟩ => exact isZp_one hp
    | ⟨1, _⟩, ⟨0, _⟩ => exact isZp_ofInt hp 2
    | ⟨1, _⟩, ⟨1, _⟩ => exact isZp_zero hp
  have hdet_unit : isZpUnit p hp (CommField.det matTwoCycle2) := by
    rw [det_matTwoCycle2]
    refine ⟨ofInt_ne_zero (a := -2) (by omega), ?_⟩
    rw [vpQ_ofInt hp (a := -2) (by omega), vpInt_neg]
    unfold vpInt
    have : vpNat p 2 = 0 := vpNat_eq_zero_of_not_dvd hnd2
    simp [this]
  refine ⟨hzp, ?_, ?_⟩
  · rw [← @CommField.det_ne_zero_iff_invertible (Fp p) (instCommFieldFp p hp) 2 _, ← det_redMod p hp hzp]
    exact (redMod_ne_zero_iff hp (det_isZp p hp hzp)).mpr hdet_unit
  · intro i j
    rw [show redMat p hp matTwoCycle2 i j = redMod p hp (matTwoCycle2 i j) from rfl,
        redMod_ne_zero_iff hp (hzp i j)]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h⟩
    | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨fun h => h.1, fun _ => h1unit⟩
    | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨fun h => h.1, fun _ => h2unit⟩
    | ⟨1, _⟩, ⟨1, _⟩ => exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h⟩

/-- **Witness 1C (Determinant Obstruction):**
    For ANY prime `p`, `M = [[1, 1], [1, 1 + p]]` has unique edge-valuation solution `k = (0, 0)`,
    yet `det M = p` has `v_p(det M) = 1 ≠ 0`, so `p` is NOT a good-reduction prime. -/
theorem witness_det_obstruction (p : Nat) (hp : IsPrime p) :
    ¬ HasGoodReduction p hp (mat2 1 1 1 (RatQ.ofInt (1 + (p : Int)))) := by
  let M := mat2 1 1 1 (RatQ.ofInt (1 + (p : Int)))
  have hdet : CommField.det M = RatQ.ofInt (p : Int) := by
    rw [det_mat2]
    change (1 : RatQ) * RatQ.ofInt (1 + (p : Int)) + -(1 * 1) = RatQ.ofInt (p : Int)
    rw [RatQ.one_mul, RatQ.one_mul, show -(1 : RatQ) = RatQ.ofInt (-1) from (RatQ.ofInt_neg 1).symm,
        ← RatQ.ofInt_add]
    congr 1; omega
  have hp_ne : (p : Int) ≠ 0 := by have := hp.1; omega
  have hperf : CommField.IsInvertible M := by
    rw [← CommField.det_ne_zero_iff_invertible, hdet]; exact ofInt_ne_zero hp_ne
  rw [good_reduction_iff p hp M hperf]
  rintro ⟨k, hedge, hdetk⟩
  have h00 : M ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := ofInt_ne_zero (a := 1) (by omega)
  have h01 : M ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := ofInt_ne_zero (a := 1) (by omega)
  have e00 := hedge ⟨0, by omega⟩ ⟨0, by omega⟩ h00
  have e01 := hedge ⟨0, by omega⟩ ⟨1, by omega⟩ h01
  change k ⟨0, by omega⟩ - 2 * k ⟨0, by omega⟩ = vpQ p hp 1 at e00
  change k ⟨1, by omega⟩ - 2 * k ⟨0, by omega⟩ = vpQ p hp 1 at e01
  rw [vpQ_one hp] at e00 e01
  have hk0 : k ⟨0, by omega⟩ = 0 := by omega
  have hk1 : k ⟨1, by omega⟩ = 0 := by omega
  have hsum : sumInt k = 0 := by
    change k ⟨0, by omega⟩ + (k ⟨1, by omega⟩ + 0) = 0
    rw [hk0, hk1]; rfl
  rw [hdet, vpQ_ofInt hp hp_ne, hsum] at hdetk
  have hvp : vpInt p (p : Int) = 1 := by
    unfold vpInt; have habs : ((p : Int)).natAbs = p := by simp
    rw [habs, vpNat_self hp.1]
  rw [hvp] at hdetk
  omega

/-- **Witness 2A (Everywhere-Strict Automorphism Growth / Local-Global Failure for `redAut`):**
    For `M = [[0, 1], [2, 0]]`:
      (i)  Over `Q`, `Aut_Q(M)` is TRIVIAL (only the identity!).
      (ii) Over `F_p` for EVERY ODD PRIME `p` (every good-reduction prime!), `Aut_{F_p}(redMat p M)`
           contains a NONTRIVIAL automorphism (so `redAut p` is NEVER surjective at ANY good prime!). -/
theorem matTwoCycle2_aut_Q_trivial (φ : EvoAut matTwoCycle2) : φ = EvoAut.id matTwoCycle2 := by
  -- Either `φ.perm 0 = 0` (then `φ.perm = id`, done by Theorem 2A!) or `φ.perm 0 = 1` (forces `d_0^3 = 1/2`, impossible in Q!).
  by_cases h0 : φ.perm ⟨0, by omega⟩ = ⟨0, by omega⟩
  · have hperm : φ.perm = fun i => i := by
      funext i
      match i with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ =>
        have hne : φ.perm ⟨1, by omega⟩ ≠ ⟨0, by omega⟩ := by
          intro h1
          have := congrArg φ.perm_inv (h1.trans h0.symm)
          rw [φ.left_inv, φ.left_inv] at this
          have := congrArg Fin.val this; simp at this
        match h : φ.perm ⟨1, by omega⟩ with
        | ⟨0, _⟩ => exact absurd h hne
        | ⟨1, _⟩ => rfl
    exact diag_aut_Q_trivial perfect_matTwoCycle2 φ hperm
  · exfalso
    have h01 : φ.perm ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      match h : φ.perm ⟨0, by omega⟩ with
      | ⟨0, _⟩ => exact absurd h h0
      | ⟨1, _⟩ => rfl
    have h10 : φ.perm ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
      have hne : φ.perm ⟨1, by omega⟩ ≠ ⟨1, by omega⟩ := by
        intro h1
        have := congrArg φ.perm_inv (h1.trans h01.symm)
        rw [φ.left_inv, φ.left_inv] at this
        have := congrArg Fin.val this; simp at this
      match h : φ.perm ⟨1, by omega⟩ with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact absurd h hne
    have e01 := φ.aut_eq ⟨0, by omega⟩ ⟨1, by omega⟩
    have e10 := φ.aut_eq ⟨1, by omega⟩ ⟨0, by omega⟩
    rw [h01, h10] at e01 e10
    -- e01: d0^2 * 2 = d1 * 1; e10: d1^2 * 1 = d0 * 2  =>  4 * d0^4 = 2 * d0  =>  2 * d0^3 = 1!
    let d0 := φ.scale ⟨0, by omega⟩
    let d1 := φ.scale ⟨1, by omega⟩
    have hd0 : d0 ≠ 0 := φ.scale_ne ⟨0, by omega⟩
    have h1 : (d0 * d0) * RatQ.ofInt 2 = d1 := by
      change (d0 * d0) * RatQ.ofInt 2 = d1 * 1 at e01; rw [RatQ.mul_one] at e01; exact e01
    have h2 : d1 * d1 = d0 * RatQ.ofInt 2 := by
      change (d1 * d1) * 1 = d0 * RatQ.ofInt 2 at e10; rw [RatQ.mul_one] at e10; exact e10
    have hcube : RatQ.ofInt 2 * (d0 * (d0 * d0)) = 1 := by
      have h4 : ((d0 * d0) * RatQ.ofInt 2) * ((d0 * d0) * RatQ.ofInt 2) = d0 * RatQ.ofInt 2 := by
        rw [h1, h2]
      -- Cancel `d0 * 2` from both sides:
      have hne20 : d0 * RatQ.ofInt 2 ≠ 0 := RatQ.mul_ne_zero hd0 (ofInt_ne_zero (by omega))
      have hfactor : (RatQ.ofInt 2 * (d0 * (d0 * d0))) * (d0 * RatQ.ofInt 2) = 1 * (d0 * RatQ.ofInt 2) := by
        let two := RatQ.ofInt 2
        calc (two * (d0 * (d0 * d0))) * (d0 * two)
            = ((d0 * (d0 * d0)) * d0) * (two * two) := by
              rw [RatQ.mul_comm two (d0 * (d0 * d0)), RatQ.mul_assoc (d0 * (d0 * d0)),
                  ← RatQ.mul_assoc two d0 two, RatQ.mul_comm two d0, RatQ.mul_assoc d0 two two,
                  ← RatQ.mul_assoc (d0 * (d0 * d0)) d0]
          _ = ((d0 * d0) * (d0 * d0)) * (two * two) := by
              congr 1
              rw [RatQ.mul_assoc d0 (d0 * d0) d0, RatQ.mul_comm (d0 * d0) d0, ← RatQ.mul_assoc d0 d0 (d0 * d0)]
          _ = ((d0 * d0) * two) * ((d0 * d0) * two) := by
              rw [RatQ.mul_assoc (d0 * d0) (d0 * d0), ← RatQ.mul_assoc (d0 * d0) two two,
                  RatQ.mul_comm (d0 * d0) two, RatQ.mul_assoc two (d0 * d0) two,
                  ← RatQ.mul_assoc (d0 * d0) two, RatQ.mul_comm (d0 * d0) two]
          _ = 1 * (d0 * two) := by rw [h4, RatQ.one_mul]
      calc RatQ.ofInt 2 * (d0 * (d0 * d0))
          = (RatQ.ofInt 2 * (d0 * (d0 * d0))) * ((d0 * RatQ.ofInt 2) * RatQ.inv (d0 * RatQ.ofInt 2)) := by
            rw [RatQ.mul_inv_cancel hne20, RatQ.mul_one]
        _ = ((RatQ.ofInt 2 * (d0 * (d0 * d0))) * (d0 * RatQ.ofInt 2)) * RatQ.inv (d0 * RatQ.ofInt 2) := by
            rw [← RatQ.mul_assoc]
        _ = (1 * (d0 * RatQ.ofInt 2)) * RatQ.inv (d0 * RatQ.ofInt 2) := by rw [hfactor]
        _ = 1 := by rw [RatQ.one_mul, RatQ.mul_inv_cancel hne20]
    -- Take `vpQ 2` of `2 * d0^3 = 1`: `1 + 3 * v_2(d0) = 0`, impossible in `Int`!
    have hv := congrArg (vpQ 2 isPrime_2) hcube
    rw [vpQ_one isPrime_2, vpQ_mul isPrime_2 (ofInt_ne_zero (by omega)) (RatQ.mul_ne_zero hd0 (RatQ.mul_ne_zero hd0 hd0)),
        vpQ_mul isPrime_2 hd0 (RatQ.mul_ne_zero hd0 hd0), vpQ_mul isPrime_2 hd0 hd0,
        vpQ_ofInt isPrime_2 (by omega)] at hv
    have hv2 : vpInt 2 2 = 1 := by unfold vpInt; exact vpNat_self (by omega)
    rw [hv2] at hv
    omega

/-- Finite pigeonhole helper: an injective function `Fin n → Fin n` is surjective. -/
theorem fin_surj_of_inj {n : Nat} {f : Fin n → Fin n} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  induction n with
  | zero => intro y; exact Fin.elim0 y
  | succ m ih =>
    intro y
    by_cases hy : y = f ⟨m, Nat.lt_succ_self m⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, hy.symm⟩
    · -- Swap `f ⟨m, _⟩` with `⟨m, _⟩` in the codomain so `g : Fin m → Fin m` is injective!
      let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      let swapCod : Fin (m + 1) → Fin (m + 1) := fun z =>
        if z = f last then last else if z = last then f last else z
      have hswap_invol : ∀ z, swapCod (swapCod z) = z := by
        intro z; unfold swapCod
        by_cases h1 : z = f last
        · subst h1; simp only [ite_true]
          by_cases h2 : last = f last
          · rw [← h2]; simp
          · simp [h2]
        · by_cases h2 : z = last
          · subst h2; simp only [h1, ite_false, ite_true]
          · simp only [h1, h2, ite_false]
      have hswap_last : swapCod last = f last := by
        unfold swapCod; by_cases hfl : last = f last
        · simp only [← hfl, ite_true]
        · simp only [hfl, ite_false, ite_true]
      have hg_lt : ∀ i : Fin m, (swapCod (f ⟨i.val, by omega⟩)).val < m := by
        intro i
        have hne_last : swapCod (f ⟨i.val, by omega⟩) ≠ last := by
          intro heq
          have hf_eq : f ⟨i.val, by omega⟩ = f last := by
            have := congrArg swapCod heq
            rw [hswap_invol, hswap_last] at this
            exact this
          have hi_eq := hinj ⟨i.val, by omega⟩ last hf_eq
          have := congrArg Fin.val hi_eq; simp [last] at this; omega
        have hlt := (swapCod (f ⟨i.val, by omega⟩)).isLt
        have hval_ne : (swapCod (f ⟨i.val, by omega⟩)).val ≠ m := fun h => hne_last (Fin.ext h)
        omega
      let g : Fin m → Fin m := fun i => ⟨(swapCod (f ⟨i.val, by omega⟩)).val, hg_lt i⟩
      have hg_inj : ∀ a b : Fin m, g a = g b → a = b := by
        intro a b hab
        have hval_nat : (g a).val = (g b).val := congrArg Fin.val hab
        have hval : swapCod (f ⟨a.val, by omega⟩) = swapCod (f ⟨b.val, by omega⟩) :=
          Fin.ext hval_nat
        have hfeq : f ⟨a.val, by omega⟩ = f ⟨b.val, by omega⟩ := by
          have := congrArg swapCod hval; rw [hswap_invol, hswap_invol] at this; exact this
        have := hinj _ _ hfeq
        exact Fin.ext (by have := congrArg Fin.val this; simp at this; exact this)
      have hy_lt : (swapCod y).val < m := by
        have hne_last : swapCod y ≠ last := by
          intro heq
          have hy_eq : y = f last := by
            have := congrArg swapCod heq; rw [hswap_invol, hswap_last] at this; exact this
          exact hy hy_eq
        have hlt := (swapCod y).isLt
        have hval_ne : (swapCod y).val ≠ m := fun h => hne_last (Fin.ext h)
        omega
      rcases ih hg_inj ⟨(swapCod y).val, hy_lt⟩ with ⟨x, hx⟩
      refine ⟨⟨x.val, by omega⟩, ?_⟩
      have hsc_nat : (g x).val = (⟨(swapCod y).val, hy_lt⟩ : Fin m).val := congrArg Fin.val hx
      have hsc : swapCod (f ⟨x.val, by omega⟩) = swapCod y := Fin.ext hsc_nat
      have := congrArg swapCod hsc
      rw [hswap_invol, hswap_invol] at this
      exact this

/-- **Theorem 2C (Universal Local-Global Failure of Surjectivity for `redAut`):**
    For `M = [[0, 1], [2, 0]]`, `Aut_Q(M) = {id}`, yet at EVERY odd prime `p`
    (every good-reduction prime!), `Aut_{F_p}(redMat p M)` contains a NONTRIVIAL automorphism! -/
theorem witness_everywhere_strict_aut_growth (p : Nat) (hp : IsPrime p) (hodd : p ≠ 2) :
    (∀ φ : EvoAut matTwoCycle2, φ = EvoAut.id matTwoCycle2) ∧
    ∃ ψ : @EvoAut (Fp p) (instCommFieldFp p hp) 2 (redMat p hp matTwoCycle2),
      ψ ≠ @EvoAut.id (Fp p) (instCommFieldFp p hp) 2 (redMat p hp matTwoCycle2) := by
  refine ⟨matTwoCycle2_aut_Q_trivial, ?_⟩
  letI : CommField (Fp p) := instCommFieldFp p hp
  let hpos := isPrime_pos hp
  -- Consider `cube : Fin (p - 1) → Fin (p - 1)` representing `x ↦ x^3` on `F_p^*` (`x = i + 1`).
  let toFp : Fin (p - 1) → Fp p := fun i => ⟨i.val + 1, by have := i.isLt; have := hp.1; omega⟩
  have htoFp_ne : ∀ i : Fin (p - 1), toFp i ≠ Fp.zero p hpos := by
    intro i hz; have := congrArg Fp.val hz; simp [toFp, Fp.zero] at this
  have htoFp_inj : ∀ a b : Fin (p - 1), toFp a = toFp b → a = b := by
    intro a b h; exact Fin.ext (by have := congrArg Fp.val h; simp [toFp] at this; exact this)
  let cubeFp : Fp p → Fp p := fun x => Fp.mul hpos x (Fp.mul hpos x x)
  have hcube_ne : ∀ i : Fin (p - 1), cubeFp (toFp i) ≠ Fp.zero p hpos := by
    intro i h0
    rcases (Fp.mul_eq_zero hp).mp h0 with h1 | h2
    · exact htoFp_ne i h1
    · rcases (Fp.mul_eq_zero hp).mp h2 with h3 | h3 <;> exact htoFp_ne i h3
  let cubeFin : Fin (p - 1) → Fin (p - 1) := fun i =>
    ⟨(cubeFp (toFp i)).val - 1, by
      have hlt := (cubeFp (toFp i)).lt
      have hne : (cubeFp (toFp i)).val ≠ 0 := fun hz => hcube_ne i (Fp.ext hz)
      omega⟩
  have htoFp_cube : ∀ i, toFp (cubeFin i) = cubeFp (toFp i) := by
    intro i; apply Fp.ext
    change (cubeFp (toFp i)).val - 1 + 1 = (cubeFp (toFp i)).val
    have hne : (cubeFp (toFp i)).val ≠ 0 := fun hz => hcube_ne i (Fp.ext hz)
    omega
  by_cases hinj : ∀ a b : Fin (p - 1), cubeFin a = cubeFin b → a = b
  · -- Case 1: `x ↦ x^3` is bijective on `F_p^*` => find `d0` with `d0^3 = 2^{-1}`, giving a nontrivial SWAP automorphism!
    have h2ne : Fp.ofInt p hpos 2 ≠ Fp.zero p hpos := by
      have hg := isGoodModel_matTwoCycle2_odd hp hodd
      have h2 := (hg.2.2 ⟨1, by omega⟩ ⟨0, by omega⟩).mpr (ofInt_ne_zero (a := 2) (by omega))
      change redMod p hp (RatQ.ofInt 2) ≠ Fp.zero p hpos at h2
      rw [redMod_ofInt hp 2] at h2; exact h2
    let inv2 := Fp.inv hp (Fp.ofInt p hpos 2)
    have hinv2_ne : inv2 ≠ Fp.zero p hpos := by
      intro hz
      have h1 := Fp.mul_inv_cancel hp h2ne
      change Fp.mul hpos (Fp.ofInt p hpos 2) inv2 = Fp.one p hp at h1
      rw [hz, (Fp.mul_eq_zero hp).mpr (Or.inr rfl)] at h1
      exact Fp.zero_ne_one hp h1
    let target : Fin (p - 1) := ⟨inv2.val - 1, by
      have hlt := inv2.lt; have hne : inv2.val ≠ 0 := fun hz => hinv2_ne (Fp.ext hz); omega⟩
    have htarget : toFp target = inv2 := by
      apply Fp.ext; change inv2.val - 1 + 1 = inv2.val
      have hne : inv2.val ≠ 0 := fun hz => hinv2_ne (Fp.ext hz); omega
    rcases fin_surj_of_inj hinj target with ⟨i0, hi0⟩
    let d0 := toFp i0
    have hd0_ne : d0 ≠ Fp.zero p hpos := htoFp_ne i0
    have hd0_cube : Fp.mul hpos d0 (Fp.mul hpos d0 d0) = inv2 := by
      rw [← htarget, ← hi0, htoFp_cube]
    let d1 := Fp.mul hpos (Fp.mul hpos d0 d0) (Fp.ofInt p hpos 2)
    have hd1_ne : d1 ≠ Fp.zero p hpos := by
      intro h0
      rcases (Fp.mul_eq_zero hp).mp h0 with h1 | h2
      · rcases (Fp.mul_eq_zero hp).mp h1 with h3 | h3 <;> exact hd0_ne h3
      · exact h2ne h2
    let swap : Fin 2 → Fin 2 := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let sc : Fin 2 → Fp p := fun i => if i.val = 0 then d0 else d1
    have hswap_inv : ∀ i : Fin 2, swap (swap i) = i := fun ⟨i, hi⟩ => by
      match i with | 0 => rfl | 1 => rfl | _ + 2 => omega
    have hsc_ne : ∀ i : Fin 2, sc i ≠ Fp.zero p hpos := fun ⟨i, hi⟩ => by
      match i with | 0 => exact hd0_ne | 1 => exact hd1_ne | _ + 2 => omega
    have haut_eq : ∀ i j : Fin 2,
        Fp.mul hpos (Fp.mul hpos (sc i) (sc i)) (redMat p hp matTwoCycle2 (swap i) (swap j))
        = Fp.mul hpos (sc j) (redMat p hp matTwoCycle2 i j) := by
      have h00 : redMat p hp matTwoCycle2 ⟨0, by omega⟩ ⟨0, by omega⟩ = Fp.zero p hpos := redMod_zero hp
      have h11 : redMat p hp matTwoCycle2 ⟨1, by omega⟩ ⟨1, by omega⟩ = Fp.zero p hpos := redMod_zero hp
      have h01 : redMat p hp matTwoCycle2 ⟨0, by omega⟩ ⟨1, by omega⟩ = Fp.one p hp := redMod_one hp
      have h10 : redMat p hp matTwoCycle2 ⟨1, by omega⟩ ⟨0, by omega⟩ = Fp.ofInt p hpos 2 := redMod_ofInt hp 2
      intro ⟨i, hi⟩ ⟨j, hj⟩
      match i, j with
      | 0, 0 =>
        change Fp.mul hpos (Fp.mul hpos d0 d0) (redMat p hp matTwoCycle2 ⟨1, by omega⟩ ⟨1, by omega⟩)
          = Fp.mul hpos d0 (redMat p hp matTwoCycle2 ⟨0, by omega⟩ ⟨0, by omega⟩)
        rw [h11, h00, (Fp.mul_eq_zero hp).mpr (Or.inr rfl), (Fp.mul_eq_zero hp).mpr (Or.inr rfl)]
      | 1, 1 =>
        change Fp.mul hpos (Fp.mul hpos d1 d1) (redMat p hp matTwoCycle2 ⟨0, by omega⟩ ⟨0, by omega⟩)
          = Fp.mul hpos d1 (redMat p hp matTwoCycle2 ⟨1, by omega⟩ ⟨1, by omega⟩)
        rw [h00, h11, (Fp.mul_eq_zero hp).mpr (Or.inr rfl), (Fp.mul_eq_zero hp).mpr (Or.inr rfl)]
      | 0, 1 =>
        change Fp.mul hpos (Fp.mul hpos d0 d0) (redMat p hp matTwoCycle2 ⟨1, by omega⟩ ⟨0, by omega⟩)
          = Fp.mul hpos d1 (redMat p hp matTwoCycle2 ⟨0, by omega⟩ ⟨1, by omega⟩)
        rw [h10, h01, Fp.mul_comm d1 (Fp.one p hp), Fp.one_mul]
      | 1, 0 =>
        change Fp.mul hpos (Fp.mul hpos d1 d1) (redMat p hp matTwoCycle2 ⟨0, by omega⟩ ⟨1, by omega⟩)
          = Fp.mul hpos d0 (redMat p hp matTwoCycle2 ⟨1, by omega⟩ ⟨0, by omega⟩)
        rw [h01, h10, Fp.mul_comm _ (Fp.one p hp), Fp.one_mul]
        have hd03_2 : Fp.mul hpos (Fp.mul hpos d0 (Fp.mul hpos d0 d0)) (Fp.ofInt p hpos 2) = Fp.one p hp := by
          rw [hd0_cube, Fp.mul_comm, Fp.mul_inv_cancel hp h2ne]
        let two := Fp.ofInt p hpos 2
        calc Fp.mul hpos d1 d1
            = Fp.mul hpos (Fp.mul hpos (Fp.mul hpos d0 (Fp.mul hpos d0 d0)) two) (Fp.mul hpos d0 two) := by
              change Fp.mul hpos (Fp.mul hpos (Fp.mul hpos d0 d0) two) (Fp.mul hpos (Fp.mul hpos d0 d0) two)
                = Fp.mul hpos (Fp.mul hpos (Fp.mul hpos d0 (Fp.mul hpos d0 d0)) two) (Fp.mul hpos d0 two)
              have hL : Fp.mul hpos (Fp.mul hpos (Fp.mul hpos d0 d0) two) (Fp.mul hpos (Fp.mul hpos d0 d0) two)
                  = Fp.mul hpos (Fp.mul hpos (Fp.mul hpos d0 d0) (Fp.mul hpos d0 d0)) (Fp.mul hpos two two) := by
                rw [Fp.mul_assoc (Fp.mul hpos d0 d0), ← Fp.mul_assoc two (Fp.mul hpos d0 d0),
                    Fp.mul_comm two (Fp.mul hpos d0 d0), Fp.mul_assoc (Fp.mul hpos d0 d0), ← Fp.mul_assoc]
              have hR : Fp.mul hpos (Fp.mul hpos (Fp.mul hpos d0 (Fp.mul hpos d0 d0)) two) (Fp.mul hpos d0 two)
                  = Fp.mul hpos (Fp.mul hpos (Fp.mul hpos d0 (Fp.mul hpos d0 d0)) d0) (Fp.mul hpos two two) := by
                rw [Fp.mul_assoc (Fp.mul hpos d0 (Fp.mul hpos d0 d0)), ← Fp.mul_assoc two d0,
                    Fp.mul_comm two d0, Fp.mul_assoc d0 two two, ← Fp.mul_assoc]
              rw [hL, hR]
              congr 1
              rw [Fp.mul_assoc d0 (Fp.mul hpos d0 d0) d0, Fp.mul_comm (Fp.mul hpos d0 d0) d0,
                  ← Fp.mul_assoc d0 d0 (Fp.mul hpos d0 d0)]
          _ = Fp.mul hpos d0 two := by rw [hd03_2, Fp.one_mul]
      | _ + 2, _ => omega
      | _, _ + 2 => omega
    let ψ : @EvoAut (Fp p) (instCommFieldFp p hp) 2 (redMat p hp matTwoCycle2) :=
      { perm := swap, perm_inv := swap, left_inv := hswap_inv, right_inv := hswap_inv,
        scale := sc, scale_ne := hsc_ne, aut_eq := haut_eq }
    refine ⟨ψ, ?_⟩
    intro heq
    have h0 := congrFun (congrArg EvoAut.perm heq) ⟨0, by omega⟩
    have := congrArg Fin.val h0; simp [ψ, swap, EvoAut.id] at this
  · -- Case 2: `x ↦ x^3` is NOT injective on `F_p^*` => `∃ ζ ≠ 1` with `ζ^3 = 1`, giving a nontrivial DIAGONAL automorphism!
    have hex : ∃ a b : Fin (p - 1), cubeFin a = cubeFin b ∧ a ≠ b := Classical.byContradiction fun h => by
      apply hinj; intro a b hab
      exact Classical.byContradiction fun hne => h ⟨a, b, hab, hne⟩
    rcases hex with ⟨a, b, hab, hne⟩
    have hcube_eq : cubeFp (toFp a) = cubeFp (toFp b) := by
      rw [← htoFp_cube a, ← htoFp_cube b, hab]
    let ζ := Fp.mul hpos (toFp a) (Fp.inv hp (toFp b))
    have hζ_ne0 : ζ ≠ Fp.zero p hpos := by
      intro h0
      rcases (Fp.mul_eq_zero hp).mp h0 with h1 | h2
      · exact htoFp_ne a h1
      · have h1 := Fp.mul_inv_cancel hp (htoFp_ne b)
        rw [h2, (Fp.mul_eq_zero hp).mpr (Or.inr rfl)] at h1
        exact Fp.zero_ne_one hp h1
    have hζ_ne1 : ζ ≠ Fp.one p hp := by
      intro h1
      apply hne; apply htoFp_inj
      calc toFp a = Fp.mul hpos (toFp a) (Fp.one p hp) := by rw [Fp.mul_comm, Fp.one_mul]
        _ = Fp.mul hpos (toFp a) (Fp.mul hpos (Fp.inv hp (toFp b)) (toFp b)) := by
            rw [Fp.mul_comm (Fp.inv hp (toFp b)), Fp.mul_inv_cancel hp (htoFp_ne b)]
        _ = Fp.mul hpos ζ (toFp b) := by rw [← Fp.mul_assoc]
        _ = toFp b := by rw [h1, Fp.one_mul]
    have hζ3 : Fp.mul hpos ζ (Fp.mul hpos ζ ζ) = Fp.one p hp := by
      have hmul_b3 : Fp.mul hpos (Fp.mul hpos ζ (Fp.mul hpos ζ ζ)) (cubeFp (toFp b)) = cubeFp (toFp a) := by
        dsimp only [ζ, cubeFp]
        let xa := toFp a
        let xb := toFp b
        let ib := Fp.inv hp xb
        have hbi : Fp.mul hpos ib xb = Fp.one p hp := by rw [Fp.mul_comm, Fp.mul_inv_cancel hp (htoFp_ne b)]
        have hstep : Fp.mul hpos (Fp.mul hpos xa ib) xb = xa := by
          rw [Fp.mul_assoc, hbi, Fp.mul_comm, Fp.one_mul]
        calc Fp.mul hpos (Fp.mul hpos (Fp.mul hpos xa ib) (Fp.mul hpos (Fp.mul hpos xa ib) (Fp.mul hpos xa ib)))
                (Fp.mul hpos xb (Fp.mul hpos xb xb))
            = Fp.mul hpos (Fp.mul hpos (Fp.mul hpos xa ib) xb)
                (Fp.mul hpos (Fp.mul hpos (Fp.mul hpos xa ib) xb) (Fp.mul hpos (Fp.mul hpos xa ib) xb)) := by
              let u := Fp.mul hpos xa ib
              change Fp.mul hpos (Fp.mul hpos u (Fp.mul hpos u u)) (Fp.mul hpos xb (Fp.mul hpos xb xb))
                = Fp.mul hpos (Fp.mul hpos u xb) (Fp.mul hpos (Fp.mul hpos u xb) (Fp.mul hpos u xb))
              rw [Fp.mul_assoc u (Fp.mul hpos u u), ← Fp.mul_assoc (Fp.mul hpos u u) xb,
                  Fp.mul_comm (Fp.mul hpos u u) xb, Fp.mul_assoc xb, ← Fp.mul_assoc u xb]
              congr 1
              rw [Fp.mul_assoc u u, ← Fp.mul_assoc u xb, Fp.mul_comm u xb, Fp.mul_assoc xb, ← Fp.mul_assoc u xb,
                  Fp.mul_comm u xb]
          _ = Fp.mul hpos xa (Fp.mul hpos xa xa) := by rw [hstep]
      rw [hcube_eq] at hmul_b3
      have hcb_ne : cubeFp (toFp b) ≠ Fp.zero p hpos := hcube_ne b
      calc Fp.mul hpos ζ (Fp.mul hpos ζ ζ)
          = Fp.mul hpos (Fp.mul hpos ζ (Fp.mul hpos ζ ζ)) (Fp.mul hpos (cubeFp (toFp b)) (Fp.inv hp (cubeFp (toFp b)))) := by
            rw [Fp.mul_inv_cancel hp hcb_ne, Fp.mul_comm _ (Fp.one p hp), Fp.one_mul]
        _ = Fp.mul hpos (Fp.mul hpos (Fp.mul hpos ζ (Fp.mul hpos ζ ζ)) (cubeFp (toFp b))) (Fp.inv hp (cubeFp (toFp b))) := by
            rw [← Fp.mul_assoc]
        _ = Fp.one p hp := by rw [hmul_b3, Fp.mul_inv_cancel hp hcb_ne]
    let ζ2 := Fp.mul hpos ζ ζ
    have hζ2_ne0 : ζ2 ≠ Fp.zero p hpos := fun h0 => by
      rcases (Fp.mul_eq_zero hp).mp h0 with h1 | h1 <;> exact hζ_ne0 h1
    have hζ2_sq : Fp.mul hpos ζ2 ζ2 = ζ := by
      calc Fp.mul hpos ζ2 ζ2 = Fp.mul hpos (Fp.mul hpos ζ (Fp.mul hpos ζ ζ)) ζ := by
            dsimp only [ζ2]
            rw [Fp.mul_assoc ζ ζ (Fp.mul hpos ζ ζ), Fp.mul_comm ζ (Fp.mul hpos ζ ζ),
                ← Fp.mul_assoc ζ (Fp.mul hpos ζ ζ) ζ, Fp.mul_comm (Fp.mul hpos ζ ζ) ζ]
        _ = ζ := by rw [hζ3, Fp.one_mul]
    let sc : Fin 2 → Fp p := fun i => if i.val = 0 then ζ else ζ2
    let ψ : @EvoAut (Fp p) (instCommFieldFp p hp) 2 (redMat p hp matTwoCycle2) :=
      { perm := fun i => i
        perm_inv := fun i => i
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        scale := sc
        scale_ne := fun i => by match i with | ⟨0, _⟩ => exact hζ_ne0 | ⟨1, _⟩ => exact hζ2_ne0
        aut_eq := fun i j => by
          have h00 : redMat p hp matTwoCycle2 ⟨0, by omega⟩ ⟨0, by omega⟩ = Fp.zero p hpos := redMod_zero hp
          have h11 : redMat p hp matTwoCycle2 ⟨1, by omega⟩ ⟨1, by omega⟩ = Fp.zero p hpos := redMod_zero hp
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ =>
            change Fp.mul hpos (Fp.mul hpos ζ ζ) (redMat p hp matTwoCycle2 ⟨0, by omega⟩ ⟨0, by omega⟩)
              = Fp.mul hpos ζ (redMat p hp matTwoCycle2 ⟨0, by omega⟩ ⟨0, by omega⟩)
            rw [h00, (Fp.mul_eq_zero hp).mpr (Or.inr rfl), (Fp.mul_eq_zero hp).mpr (Or.inr rfl)]
          | ⟨1, _⟩, ⟨1, _⟩ =>
            change Fp.mul hpos (Fp.mul hpos ζ2 ζ2) (redMat p hp matTwoCycle2 ⟨1, by omega⟩ ⟨1, by omega⟩)
              = Fp.mul hpos ζ2 (redMat p hp matTwoCycle2 ⟨1, by omega⟩ ⟨1, by omega⟩)
            rw [h11, (Fp.mul_eq_zero hp).mpr (Or.inr rfl), (Fp.mul_eq_zero hp).mpr (Or.inr rfl)]
          | ⟨0, _⟩, ⟨1, _⟩ => rfl
          | ⟨1, _⟩, ⟨0, _⟩ =>
            change Fp.mul hpos (Fp.mul hpos ζ2 ζ2) (redMat p hp matTwoCycle2 ⟨1, by omega⟩ ⟨0, by omega⟩)
              = Fp.mul hpos ζ (redMat p hp matTwoCycle2 ⟨1, by omega⟩ ⟨0, by omega⟩)
            rw [hζ2_sq] }
    refine ⟨ψ, ?_⟩
    intro heq
    have h0 := congrFun (congrArg EvoAut.scale heq) ⟨0, by omega⟩
    exact hζ_ne1 h0

/-- **Witness 3A & 3B (Idempotent Strict Increase & Exact Bijection at Good-Reduction Primes):**
    For `M = [[0, 1], [2, 0]]`:
      (i)   Over `Q`, the ONLY idempotent is `(0, 0)` (size 1).
      (ii)  At good-reduction prime `p = 7`, the ONLY idempotent of `redMat 7 M` is `(0, 0)` (bijection, size 1).
      (iii) At good-reduction prime `p = 5`, `(2, 4)` is a NONZERO idempotent of `redMat 5 M` (strict increase, size ≥ 2 > 1). -/
theorem witness_idemp_matTwoCycle2 :
    (∀ x : Fin 2 → RatQ, IsIdemp matTwoCycle2 x → x = fun _ => 0) ∧
    (∀ x : Fin 2 → Fp 7, @IsIdemp (Fp 7) (instCommFieldFp 7 isPrime_7) 2 (redMat 7 isPrime_7 matTwoCycle2) x →
      x = fun _ => Fp.zero 7 (isPrime_pos isPrime_7)) ∧
    (∃ x : Fin 2 → Fp 5, @IsIdemp (Fp 5) (instCommFieldFp 5 isPrime_5) 2 (redMat 5 isPrime_5 matTwoCycle2) x ∧
      x ≠ fun _ => Fp.zero 5 (isPrime_pos isPrime_5)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Over Q: `2 * x1^2 = x0` and `x0^2 = x1` => `4 * x1^4 = x1`; if `x1 ≠ 0`, `4 * x1^3 = 1`, impossible by `vpQ 2`!
    intro x hx
    have h0 : (x ⟨1, by omega⟩ * x ⟨1, by omega⟩) * RatQ.ofInt 2 = x ⟨0, by omega⟩ := by
      have := hx ⟨0, by omega⟩
      change (x ⟨0, by omega⟩ * x ⟨0, by omega⟩) * 0 + ((x ⟨1, by omega⟩ * x ⟨1, by omega⟩) * RatQ.ofInt 2 + 0) = x ⟨0, by omega⟩ at this
      rw [RatQ.mul_zero, RatQ.zero_add, RatQ.add_zero] at this; exact this
    have h1 : x ⟨0, by omega⟩ * x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := by
      have := hx ⟨1, by omega⟩
      change (x ⟨0, by omega⟩ * x ⟨0, by omega⟩) * 1 + ((x ⟨1, by omega⟩ * x ⟨1, by omega⟩) * 0 + 0) = x ⟨1, by omega⟩ at this
      rw [RatQ.mul_one, RatQ.mul_zero, RatQ.zero_add, RatQ.add_zero] at this; exact this
    have hx1_zero : x ⟨1, by omega⟩ = 0 := Classical.byContradiction fun hne => by
      let y := x ⟨1, by omega⟩
      have h4 : (y * y * RatQ.ofInt 2) * (y * y * RatQ.ofInt 2) = y := by rw [h0, h1]
      have hcube : RatQ.ofInt 4 * (y * (y * y)) = 1 := by
        have hfac : (RatQ.ofInt 4 * (y * (y * y))) * y = 1 * y := by
          have h22 : RatQ.ofInt 4 = RatQ.ofInt 2 * RatQ.ofInt 2 := (RatQ.ofInt_mul 2 2).symm
          rw [h22]
          let two := RatQ.ofInt 2
          calc ((two * two) * (y * (y * y))) * y
              = ((y * (y * y)) * y) * (two * two) := by
                rw [RatQ.mul_comm (two * two) (y * (y * y)), RatQ.mul_assoc (y * (y * y)),
                    RatQ.mul_comm (two * two) y, ← RatQ.mul_assoc (y * (y * y)) y]
            _ = ((y * y) * (y * y)) * (two * two) := by
                congr 1; rw [RatQ.mul_assoc y (y * y) y, RatQ.mul_comm (y * y) y, ← RatQ.mul_assoc y y (y * y)]
            _ = ((y * y) * two) * ((y * y) * two) := by
                rw [RatQ.mul_assoc (y * y) (y * y), ← RatQ.mul_assoc (y * y) two two,
                    RatQ.mul_comm (y * y) two, RatQ.mul_assoc two (y * y) two, ← RatQ.mul_assoc (y * y) two,
                    RatQ.mul_comm (y * y) two]
            _ = 1 * y := by rw [h4, RatQ.one_mul]
        calc RatQ.ofInt 4 * (y * (y * y))
            = (RatQ.ofInt 4 * (y * (y * y))) * (y * RatQ.inv y) := by rw [RatQ.mul_inv_cancel hne, RatQ.mul_one]
          _ = ((RatQ.ofInt 4 * (y * (y * y))) * y) * RatQ.inv y := by rw [← RatQ.mul_assoc]
          _ = (1 * y) * RatQ.inv y := by rw [hfac]
          _ = 1 := by rw [RatQ.one_mul, RatQ.mul_inv_cancel hne]
      have hv := congrArg (vpQ 2 isPrime_2) hcube
      rw [vpQ_one isPrime_2, vpQ_mul isPrime_2 (ofInt_ne_zero (a := 4) (by omega)) (RatQ.mul_ne_zero hne (RatQ.mul_ne_zero hne hne)),
          vpQ_mul isPrime_2 hne (RatQ.mul_ne_zero hne hne), vpQ_mul isPrime_2 hne hne,
          vpQ_ofInt isPrime_2 (a := 4) (by omega)] at hv
      have hv4 : vpInt 2 4 = 2 := by
        unfold vpInt; change vpNat 2 4 = 2
        rw [show (4 : Nat) = 2 * 2 from rfl, vpNat_mul_self (by omega) (by omega), vpNat_self (by omega)]
      rw [hv4] at hv
      omega
    have hx0_zero : x ⟨0, by omega⟩ = 0 := by rw [← h0, hx1_zero, RatQ.zero_mul, RatQ.zero_mul]
    funext i; match i with | ⟨0, _⟩ => exact hx0_zero | ⟨1, _⟩ => exact hx1_zero
  · -- Over F_7: check all 7 values of x1 (`4 * x1^4 ≡ x1 (mod 7)` has only `x1 = 0`!)
    intro x hx
    have h00 : redMat 7 isPrime_7 matTwoCycle2 ⟨0, by omega⟩ ⟨0, by omega⟩ = Fp.zero 7 (isPrime_pos isPrime_7) := redMod_zero isPrime_7
    have h11 : redMat 7 isPrime_7 matTwoCycle2 ⟨1, by omega⟩ ⟨1, by omega⟩ = Fp.zero 7 (isPrime_pos isPrime_7) := redMod_zero isPrime_7
    have h01 : redMat 7 isPrime_7 matTwoCycle2 ⟨0, by omega⟩ ⟨1, by omega⟩ = Fp.one 7 isPrime_7 := redMod_one isPrime_7
    have h10 : redMat 7 isPrime_7 matTwoCycle2 ⟨1, by omega⟩ ⟨0, by omega⟩ = Fp.ofInt 7 (isPrime_pos isPrime_7) 2 := redMod_ofInt isPrime_7 2
    have e0 := congrArg Fp.val (hx ⟨0, by omega⟩)
    have e1 := congrArg Fp.val (hx ⟨1, by omega⟩)
    change (((x ⟨0, by omega⟩).val * (x ⟨0, by omega⟩).val % 7 * (redMat 7 isPrime_7 matTwoCycle2 ⟨0, by omega⟩ ⟨0, by omega⟩).val % 7) +
        (((x ⟨1, by omega⟩).val * (x ⟨1, by omega⟩).val % 7 * (redMat 7 isPrime_7 matTwoCycle2 ⟨1, by omega⟩ ⟨0, by omega⟩).val % 7) + 0) % 7) % 7
      = (x ⟨0, by omega⟩).val at e0
    change (((x ⟨0, by omega⟩).val * (x ⟨0, by omega⟩).val % 7 * (redMat 7 isPrime_7 matTwoCycle2 ⟨0, by omega⟩ ⟨1, by omega⟩).val % 7) +
        (((x ⟨1, by omega⟩).val * (x ⟨1, by omega⟩).val % 7 * (redMat 7 isPrime_7 matTwoCycle2 ⟨1, by omega⟩ ⟨1, by omega⟩).val % 7) + 0) % 7) % 7
      = (x ⟨1, by omega⟩).val at e1
    rw [h00, h10] at e0
    rw [h01, h11] at e1
    have h7check : ∀ a b : Nat, a < 7 → b < 7 →
        (a * a % 7 * 0 % 7 + (b * b % 7 * 2 % 7 + 0) % 7) % 7 = a →
        (a * a % 7 * 1 % 7 + (b * b % 7 * 0 % 7 + 0) % 7) % 7 = b →
        a = 0 ∧ b = 0 := by
      intro a b ha hb h0 h1
      match b with
      | 0 => simp at h0; exact ⟨h0.symm, rfl⟩
      | 1 => simp at h0; subst h0; simp at h1
      | 2 => simp at h0; subst h0; simp at h1
      | 3 => simp at h0; subst h0; simp at h1
      | 4 => simp at h0; subst h0; simp at h1
      | 5 => simp at h0; subst h0; simp at h1
      | 6 => simp at h0; subst h0; simp at h1
      | _ + 7 => omega
    have hv00 : (Fp.zero 7 (isPrime_pos isPrime_7)).val = 0 := rfl
    have hv01 : (Fp.one 7 isPrime_7).val = 1 := rfl
    have hv10 : (Fp.ofInt 7 (isPrime_pos isPrime_7) 2).val = 2 := rfl
    rw [hv00, hv10] at e0
    rw [hv01, hv00] at e1
    rcases h7check (x ⟨0, by omega⟩).val (x ⟨1, by omega⟩).val (x ⟨0, by omega⟩).lt (x ⟨1, by omega⟩).lt e0 e1 with ⟨hx0_0, hx1_0⟩
    funext i; match i with
    | ⟨0, _⟩ => exact Fp.ext hx0_0
    | ⟨1, _⟩ => exact Fp.ext hx1_0
  · -- Over F_5: `x = (2, 4)` is a nonzero idempotent!
    let x5 : Fin 2 → Fp 5 := fun i => if i.val = 0 then ⟨2, by omega⟩ else ⟨4, by omega⟩
    refine ⟨x5, ?_, ?_⟩
    · intro j
      have h00 : redMat 5 isPrime_5 matTwoCycle2 ⟨0, by omega⟩ ⟨0, by omega⟩ = Fp.zero 5 (isPrime_pos isPrime_5) := redMod_zero isPrime_5
      have h11 : redMat 5 isPrime_5 matTwoCycle2 ⟨1, by omega⟩ ⟨1, by omega⟩ = Fp.zero 5 (isPrime_pos isPrime_5) := redMod_zero isPrime_5
      have h01 : redMat 5 isPrime_5 matTwoCycle2 ⟨0, by omega⟩ ⟨1, by omega⟩ = Fp.one 5 isPrime_5 := redMod_one isPrime_5
      have h10 : redMat 5 isPrime_5 matTwoCycle2 ⟨1, by omega⟩ ⟨0, by omega⟩ = Fp.ofInt 5 (isPrime_pos isPrime_5) 2 := redMod_ofInt isPrime_5 2
      match j with
      | ⟨0, _⟩ =>
        apply Fp.ext
        change (((2 * 2 % 5) * (redMat 5 isPrime_5 matTwoCycle2 ⟨0, by omega⟩ ⟨0, by omega⟩).val % 5) +
            (((4 * 4 % 5) * (redMat 5 isPrime_5 matTwoCycle2 ⟨1, by omega⟩ ⟨0, by omega⟩).val % 5) + 0) % 5) % 5 = 2
        rw [h00, h10]; rfl
      | ⟨1, _⟩ =>
        apply Fp.ext
        change (((2 * 2 % 5) * (redMat 5 isPrime_5 matTwoCycle2 ⟨0, by omega⟩ ⟨1, by omega⟩).val % 5) +
            (((4 * 4 % 5) * (redMat 5 isPrime_5 matTwoCycle2 ⟨1, by omega⟩ ⟨1, by omega⟩).val % 5) + 0) % 5) % 5 = 4
        rw [h01, h11]; rfl
    · intro h0
      have := congrArg Fp.val (congrFun h0 ⟨0, by omega⟩)
      simp [x5, Fp.zero] at this

/-- **Witness 3C (Strict Decrease of Idempotents via Collision at a Good-Reduction Prime):**
    For `M = [[13, 11], [-9, -7]]` (`det M = 8`), `p = 5` is a good-reduction prime (`IsGoodModel 5 _ M`):
      (i)   Over `Q`, `M` has THREE pairwise distinct idempotents: `(0, 0)`, `(1/4, 1/4)`, `(-9/4, 11/4)`.
      (ii)  Over `F_5`, EVERY idempotent of `redMat 5 M` is either `(0, 0)` or `(4, 4)` (EXACTLY 2 idempotents!),
            with `(1/4, 1/4)` and `(-9/4, 11/4)` colliding modulo 5 to `(4, 4)`. -/
def matCollision : Fin 2 → Fin 2 → RatQ :=
  mat2 (RatQ.ofInt 13) (RatQ.ofInt 11) (RatQ.ofInt (-9)) (RatQ.ofInt (-7))

theorem det_matCollision : CommField.det matCollision = RatQ.ofInt 8 := by
  unfold matCollision
  rw [det_mat2]
  change RatQ.ofInt 13 * RatQ.ofInt (-7) + -(RatQ.ofInt 11 * RatQ.ofInt (-9)) = RatQ.ofInt 8
  rw [← RatQ.ofInt_mul, ← RatQ.ofInt_mul, ← RatQ.ofInt_neg, ← RatQ.ofInt_add]
  rfl

theorem isGoodModel_matCollision_5 : IsGoodModel 5 isPrime_5 matCollision := by
  have hzp : isZpMat 5 isPrime_5 matCollision := by
    intro i j; match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact isZp_ofInt isPrime_5 13
    | ⟨0, _⟩, ⟨1, _⟩ => exact isZp_ofInt isPrime_5 11
    | ⟨1, _⟩, ⟨0, _⟩ => exact isZp_ofInt isPrime_5 (-9)
    | ⟨1, _⟩, ⟨1, _⟩ => exact isZp_ofInt isPrime_5 (-7)
  have hunitInt : ∀ a : Int, a ≠ 0 → ¬ 5 ∣ a.natAbs → isZpUnit 5 isPrime_5 (RatQ.ofInt a) := by
    intro a ha hnd; refine ⟨ofInt_ne_zero ha, ?_⟩
    rw [vpQ_ofInt isPrime_5 ha]; unfold vpInt; rw [vpNat_eq_zero_of_not_dvd hnd]; rfl
  have hdet_u : isZpUnit 5 isPrime_5 (CommField.det matCollision) := by
    rw [det_matCollision]; exact hunitInt 8 (by omega) (by omega)
  refine ⟨hzp, ?_, ?_⟩
  · rw [← @CommField.det_ne_zero_iff_invertible (Fp 5) (instCommFieldFp 5 isPrime_5) 2 _, ← det_redMod 5 isPrime_5 hzp]
    exact (redMod_ne_zero_iff isPrime_5 (det_isZp 5 isPrime_5 hzp)).mpr hdet_u
  · intro i j
    rw [show redMat 5 isPrime_5 matCollision i j = redMod 5 isPrime_5 (matCollision i j) from rfl,
        redMod_ne_zero_iff isPrime_5 (hzp i j)]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨fun h => h.1, fun _ => hunitInt 13 (by omega) (by omega)⟩
    | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨fun h => h.1, fun _ => hunitInt 11 (by omega) (by omega)⟩
    | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨fun h => h.1, fun _ => hunitInt (-9) (by omega) (by omega)⟩
    | ⟨1, _⟩, ⟨1, _⟩ => exact ⟨fun h => h.1, fun _ => hunitInt (-7) (by omega) (by omega)⟩

theorem witness_idemp_decrease_collision :
    (let x0 : Fin 2 → RatQ := fun _ => 0
     let x1 : Fin 2 → RatQ := fun _ => RatQ.mk 1 4 (by omega)
     let x2 : Fin 2 → RatQ := fun i => match i with | ⟨0, _⟩ => RatQ.mk (-9) 4 (by omega) | ⟨1, _⟩ => RatQ.mk 11 4 (by omega)
     IsIdemp matCollision x0 ∧ IsIdemp matCollision x1 ∧ IsIdemp matCollision x2 ∧
     x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2 ∧
     redIdemp 5 isPrime_5 x1 = redIdemp 5 isPrime_5 x2) ∧
    (∀ y : Fin 2 → Fp 5, @IsIdemp (Fp 5) (instCommFieldFp 5 isPrime_5) 2 (redMat 5 isPrime_5 matCollision) y →
      y = (fun _ => ⟨0, by omega⟩) ∨ y = (fun _ => ⟨4, by omega⟩)) := by
  constructor
  · dsimp only
    let x0 : Fin 2 → RatQ := fun _ => 0
    let x1 : Fin 2 → RatQ := fun _ => RatQ.mk 1 4 (by omega)
    let x2 : Fin 2 → RatQ := fun i => match i with | ⟨0, _⟩ => RatQ.mk (-9) 4 (by omega) | ⟨1, _⟩ => RatQ.mk 11 4 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; match j with
      | ⟨0, _⟩ =>
        change (0 : RatQ) * 0 * RatQ.ofInt 13 + (0 * 0 * RatQ.ofInt (-9) + 0) = 0
        rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_add, RatQ.add_zero]
      | ⟨1, _⟩ =>
        change (0 : RatQ) * 0 * RatQ.ofInt 11 + (0 * 0 * RatQ.ofInt (-7) + 0) = 0
        rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_add, RatQ.add_zero]
    · intro j; match j with
      | ⟨0, _⟩ =>
        change RatQ.mk 1 4 _ * RatQ.mk 1 4 _ * RatQ.ofInt 13 +
          (RatQ.mk 1 4 _ * RatQ.mk 1 4 _ * RatQ.ofInt (-9) + 0) = RatQ.mk 1 4 _
        apply RatQ.sound; unfold RatRel RatQ.addRaw RatQ.mulRaw; simp
      | ⟨1, _⟩ =>
        change RatQ.mk 1 4 _ * RatQ.mk 1 4 _ * RatQ.ofInt 11 +
          (RatQ.mk 1 4 _ * RatQ.mk 1 4 _ * RatQ.ofInt (-7) + 0) = RatQ.mk 1 4 _
        apply RatQ.sound; unfold RatRel RatQ.addRaw RatQ.mulRaw; simp
    · intro j; match j with
      | ⟨0, _⟩ =>
        change RatQ.mk (-9) 4 _ * RatQ.mk (-9) 4 _ * RatQ.ofInt 13 +
          (RatQ.mk 11 4 _ * RatQ.mk 11 4 _ * RatQ.ofInt (-9) + 0) = RatQ.mk (-9) 4 _
        apply RatQ.sound; unfold RatRel RatQ.addRaw RatQ.mulRaw; simp
      | ⟨1, _⟩ =>
        change RatQ.mk (-9) 4 _ * RatQ.mk (-9) 4 _ * RatQ.ofInt 11 +
          (RatQ.mk 11 4 _ * RatQ.mk 11 4 _ * RatQ.ofInt (-7) + 0) = RatQ.mk 11 4 _
        apply RatQ.sound; unfold RatRel RatQ.addRaw RatQ.mulRaw; simp
    · intro h; have := RatQ.exact (congrFun h ⟨0, by omega⟩); unfold RatRel at this; simp at this
    · intro h; have := RatQ.exact (congrFun h ⟨0, by omega⟩); unfold RatRel at this; simp at this
    · intro h; have := RatQ.exact (congrFun h ⟨0, by omega⟩); unfold RatRel at this; simp at this
    · funext i
      unfold redIdemp
      have hnd4 : ¬ 5 ∣ 4 := by omega
      match i with
      | ⟨0, _⟩ =>
        rw [redMod_eq_of_rep isPrime_5 (a := 1) (b := 4) (by omega) hnd4 rfl,
            redMod_eq_of_rep isPrime_5 (a := -9) (b := 4) (by omega) hnd4 rfl]
        congr 1
      | ⟨1, _⟩ =>
        rw [redMod_eq_of_rep isPrime_5 (a := 1) (b := 4) (by omega) hnd4 rfl,
            redMod_eq_of_rep isPrime_5 (a := 11) (b := 4) (by omega) hnd4 rfl]
        congr 1
  · -- Exhaustive check over F_5^2: only (0, 0) and (4, 4)!
    intro y hy
    have h00 : redMat 5 isPrime_5 matCollision ⟨0, by omega⟩ ⟨0, by omega⟩ = Fp.ofInt 5 (isPrime_pos isPrime_5) 13 := redMod_ofInt isPrime_5 13
    have h01 : redMat 5 isPrime_5 matCollision ⟨0, by omega⟩ ⟨1, by omega⟩ = Fp.ofInt 5 (isPrime_pos isPrime_5) 11 := redMod_ofInt isPrime_5 11
    have h10 : redMat 5 isPrime_5 matCollision ⟨1, by omega⟩ ⟨0, by omega⟩ = Fp.ofInt 5 (isPrime_pos isPrime_5) (-9) := redMod_ofInt isPrime_5 (-9)
    have h11 : redMat 5 isPrime_5 matCollision ⟨1, by omega⟩ ⟨1, by omega⟩ = Fp.ofInt 5 (isPrime_pos isPrime_5) (-7) := redMod_ofInt isPrime_5 (-7)
    have e0 := congrArg Fp.val (hy ⟨0, by omega⟩)
    have e1 := congrArg Fp.val (hy ⟨1, by omega⟩)
    change (((y ⟨0, by omega⟩).val * (y ⟨0, by omega⟩).val % 5 * (redMat 5 isPrime_5 matCollision ⟨0, by omega⟩ ⟨0, by omega⟩).val % 5) +
        (((y ⟨1, by omega⟩).val * (y ⟨1, by omega⟩).val % 5 * (redMat 5 isPrime_5 matCollision ⟨1, by omega⟩ ⟨0, by omega⟩).val % 5) + 0) % 5) % 5
      = (y ⟨0, by omega⟩).val at e0
    change (((y ⟨0, by omega⟩).val * (y ⟨0, by omega⟩).val % 5 * (redMat 5 isPrime_5 matCollision ⟨0, by omega⟩ ⟨1, by omega⟩).val % 5) +
        (((y ⟨1, by omega⟩).val * (y ⟨1, by omega⟩).val % 5 * (redMat 5 isPrime_5 matCollision ⟨1, by omega⟩ ⟨1, by omega⟩).val % 5) + 0) % 5) % 5
      = (y ⟨1, by omega⟩).val at e1
    rw [h00, h10] at e0
    rw [h01, h11] at e1
    have hv00 : (Fp.ofInt 5 (isPrime_pos isPrime_5) 13).val = 3 := rfl
    have hv01 : (Fp.ofInt 5 (isPrime_pos isPrime_5) 11).val = 1 := rfl
    have hv10 : (Fp.ofInt 5 (isPrime_pos isPrime_5) (-9)).val = 1 := rfl
    have hv11 : (Fp.ofInt 5 (isPrime_pos isPrime_5) (-7)).val = 3 := rfl
    rw [hv00, hv10] at e0
    rw [hv01, hv11] at e1
    have h5check : ∀ a b : Nat, a < 5 → b < 5 →
        (a * a % 5 * 3 % 5 + (b * b % 5 * 1 % 5 + 0) % 5) % 5 = a →
        (a * a % 5 * 1 % 5 + (b * b % 5 * 3 % 5 + 0) % 5) % 5 = b →
        (a = 0 ∧ b = 0) ∨ (a = 4 ∧ b = 4) := by
      intro a b ha hb h0 h1
      match a, b with
      | 0, 0 => exact Or.inl ⟨rfl, rfl⟩
      | 4, 4 => exact Or.inr ⟨rfl, rfl⟩
      | 0, 1 | 0, 2 | 0, 3 | 0, 4
      | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
      | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
      | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 => simp at h0 h1
      | _ + 5, _ => omega
      | _, _ + 5 => omega
    rcases h5check (y ⟨0, by omega⟩).val (y ⟨1, by omega⟩).val (y ⟨0, by omega⟩).lt (y ⟨1, by omega⟩).lt e0 e1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; funext i; match i with | ⟨0, _⟩ => exact Fp.ext h0 | ⟨1, _⟩ => exact Fp.ext h1
    · right; funext i; match i with | ⟨0, _⟩ => exact Fp.ext h0 | ⟨1, _⟩ => exact Fp.ext h1

end EvolutionReductionModP

#print axioms EvolutionReductionModP.good_reduction_iff
#print axioms EvolutionReductionModP.edge_valuation_unique
#print axioms EvolutionReductionModP.good_reduction_of_all_units
#print axioms EvolutionReductionModP.diag_aut_Q_trivial
#print axioms EvolutionReductionModP.aut_Q_auto_unit
#print axioms EvolutionReductionModP.redAut_injective
#print axioms EvolutionReductionModP.idemp_Q_auto_integral
#print axioms EvolutionReductionModP.redIdemp_isIdemp
#print axioms EvolutionReductionModP.redIdemp_equivariant
#print axioms EvolutionReductionModP.idemp_collision_jacobian_singular
#print axioms EvolutionReductionModP.witness_rescaled_good
#print axioms EvolutionReductionModP.witness_valuation_obstruction_p2
#print axioms EvolutionReductionModP.witness_det_obstruction
#print axioms EvolutionReductionModP.witness_everywhere_strict_aut_growth
#print axioms EvolutionReductionModP.witness_idemp_matTwoCycle2
#print axioms EvolutionReductionModP.witness_idemp_decrease_collision
