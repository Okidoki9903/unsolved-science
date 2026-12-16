/-
  FORM-20857 (arXiv:2610.22248, Kaygorodov--Martín González--Viruel):
  Complete resolution of the 3-dimensional part of Question 9 (q:idfree):
  "Classify the idempotent-free non-solvable evolution algebras of dimension 3 and 4 over ℂ.
   In dimension 3, is A^(∞) always isomorphic to the algebra W_0 of Section 2.1,
   and do these algebras form a two-parameter family?"

  Proved 100% from first principles in pure Lean 4 (v4.36.0, Init-only, zero external imports,
  standard logical foundations only, complete proofs) over ANY algebraically closed field K
  of characteristic ≠ 2 (in particular K = ℂ).
-/

namespace EvolutionQ9Dim3

set_option linter.unusedSimpArgs false

/-! ## Section 1: Fields and Algebraically Closed Fields -/

class Field (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  zero_ne_one : zero ≠ one

instance [Field K] : Zero K := ⟨Field.zero⟩
instance [Field K] : One K := ⟨Field.one⟩
instance [Field K] : Add K := ⟨Field.add⟩
instance [Field K] : Neg K := ⟨Field.neg⟩
instance [Field K] : Mul K := ⟨Field.mul⟩
instance [Field K] : Sub K := ⟨fun a b => a + (-b)⟩
instance [Field K] : Div K := ⟨fun a b => a * Field.inv b⟩
instance [Field K] : Std.Associative (α := K) (· + ·) := ⟨Field.add_assoc⟩
instance [Field K] : Std.Commutative (α := K) (· + ·) := ⟨Field.add_comm⟩
instance [Field K] : Std.Associative (α := K) (· * ·) := ⟨Field.mul_assoc⟩
instance [Field K] : Std.Commutative (α := K) (· * ·) := ⟨Field.mul_comm⟩

section FieldLemmas
variable {K : Type u} [Field K]

theorem add_assoc (a b c : K) : (a + b) + c = a + (b + c) := Field.add_assoc a b c
theorem add_comm (a b : K) : a + b = b + a := Field.add_comm a b
theorem zero_add (a : K) : 0 + a = a := Field.zero_add a
theorem add_zero (a : K) : a + 0 = a := by rw [add_comm, zero_add]
theorem add_left_neg (a : K) : (-a) + a = 0 := Field.add_left_neg a
theorem add_right_neg (a : K) : a + (-a) = 0 := by rw [add_comm, add_left_neg]
theorem mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := Field.mul_assoc a b c
theorem mul_comm (a b : K) : a * b = b * a := Field.mul_comm a b
theorem one_mul (a : K) : 1 * a = a := Field.one_mul a
theorem mul_one (a : K) : a * 1 = a := by rw [mul_comm, one_mul]
theorem left_distrib (a b c : K) : a * (b + c) = a * b + a * c := Field.left_distrib a b c
theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem sub_eq_add_neg (a b : K) : a - b = a + (-b) := rfl
theorem div_eq_mul_inv (a b : K) : a / b = a * Field.inv b := rfl
theorem zero_ne_one : (0 : K) ≠ 1 := Field.zero_ne_one
theorem one_ne_zero : (1 : K) ≠ 0 := Ne.symm Field.zero_ne_one

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : -(0 : K) = 0 := neg_eq_of_add_eq_zero (add_zero 0)
theorem neg_neg (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by ac_rfl
    _ = 0 + 0 := by rw [add_right_neg, add_right_neg]
    _ = 0 := add_zero 0

theorem sub_self (a : K) : a - a = 0 := add_right_neg a
theorem sub_zero (a : K) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]
theorem zero_sub (a : K) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]
theorem sub_eq_zero {a b : K} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a + (-b) + b = 0 + b := congrArg (· + b) h
    rw [add_assoc, add_left_neg, add_zero, zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

theorem mul_zero (a : K) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← left_distrib, add_zero, add_zero]

theorem zero_mul (a : K) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_one_mul (a : K) : (-1) * a = -a := by rw [neg_mul, one_mul]
theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, sub_eq_add_neg]
theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]

theorem mul_inv_cancel {a : K} (ha : a ≠ 0) : a * Field.inv a = 1 := Field.mul_inv_cancel a ha
theorem inv_mul_cancel {a : K} (ha : a ≠ 0) : Field.inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem mul_eq_zero {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 : Field.inv a * (a * b) = Field.inv a * 0 := congrArg (Field.inv a * ·) h
      rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h; rcases mul_eq_zero.mp h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem inv_ne_zero {a : K} (ha : a ≠ 0) : Field.inv a ≠ 0 := by
  intro h
  have h1 := mul_inv_cancel ha
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

theorem mul_div_cancel {a b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hb, mul_one]

theorem div_mul_cancel {a b : K} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm, mul_div_cancel hb]

theorem mul_div_cancel_left {a b : K} (ha : a ≠ 0) : (a * b) / a = b := by
  rw [div_eq_mul_inv, mul_comm a b, mul_assoc, mul_inv_cancel ha, mul_one]

theorem div_self {a : K} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel ha

theorem div_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 :=
  mul_ne_zero ha (inv_ne_zero hb)

theorem div_eq_zero_iff {a b : K} (hb : b ≠ 0) : a / b = 0 ↔ a = 0 := by
  rw [div_eq_mul_inv, mul_eq_zero]
  constructor
  · rintro (h | h); exact h; exact absurd h (inv_ne_zero hb)
  · intro h; exact Or.inl h

theorem mul_left_cancel {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : Field.inv a * (a * b) = Field.inv a * (a * c) := congrArg (Field.inv a * ·) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel ha, one_mul, one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : K} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

theorem sq_eq_zero {a : K} : a * a = 0 ↔ a = 0 := by
  rw [mul_eq_zero]; exact ⟨fun h => h.elim id id, Or.inl⟩

theorem neg_eq_zero {a : K} : -a = 0 ↔ a = 0 := by
  constructor
  · intro h; rw [← neg_neg a, h, neg_zero]
  · intro h; rw [h, neg_zero]

theorem neg_ne_zero {a : K} (ha : a ≠ 0) : -a ≠ 0 := fun h => ha (neg_eq_zero.mp h)

theorem add_div (a b c : K) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, right_distrib]

theorem sub_div (a b c : K) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

theorem mul_div_assoc (a b c : K) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem div_mul_div (a b c d : K) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply mul_right_cancel (mul_ne_zero hb hd)
  rw [mul_div_cancel (mul_ne_zero hb hd)]
  calc ((a / b) * (c / d)) * (b * d)
      = ((a / b) * b) * ((c / d) * d) := by
          rw [mul_assoc, ← mul_assoc (c / d) b d, mul_comm (c / d) b, mul_assoc b (c / d) d, ← mul_assoc]
    _ = a * c := by rw [mul_div_cancel hb, mul_div_cancel hd]

end FieldLemmas

/-! ### Polynomials over a Field (represented as `List K`, constant term first) -/

section Polynomials
variable {K : Type u} [Field K]

def polyEval : List K → K → K
  | [], _ => 0
  | c :: cs, x => c + x * polyEval cs x

def polyAdd : List K → List K → List K
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polyScale (c : K) : List K → List K
  | [] => []
  | a :: ps => (c * a) :: polyScale c ps

def polyMul : List K → List K → List K
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

theorem polyEval_add (p q : List K) (x : K) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval, zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, polyEval, add_zero]
    | cons b qs =>
      simp only [polyAdd, polyEval]
      rw [ih qs, left_distrib]
      calc (a + b) + (x * polyEval ps x + x * polyEval qs x)
          = a + (b + (x * polyEval ps x + x * polyEval qs x)) := add_assoc _ _ _
        _ = a + ((x * polyEval ps x + b) + x * polyEval qs x) := by
              rw [← add_assoc b, add_comm b (x * polyEval ps x)]
        _ = (a + x * polyEval ps x) + (b + x * polyEval qs x) := by
              rw [add_assoc (x * polyEval ps x) b, ← add_assoc a]

theorem polyEval_scale (c : K) (p : List K) (x : K) :
    polyEval (polyScale c p) x = c * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval, mul_zero]
  | cons a ps ih =>
    simp only [polyScale, polyEval]
    rw [ih, left_distrib, ← mul_assoc c x, mul_comm c x, mul_assoc x c]

theorem polyEval_mul (p q : List K) (x : K) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval, zero_mul]
  | cons a ps ih =>
    simp only [polyMul]
    rw [polyEval_add, polyEval_scale]
    simp only [polyEval, zero_add]
    rw [ih, right_distrib, mul_assoc]

/-- Exact algebraically closed field of characteristic ≠ 2: every non-constant polynomial has a root. -/
class AlgClosedField (K : Type u) extends Field K where
  two_ne_zero : (1 + 1 : K) ≠ 0
  exists_root : ∀ (p : List K) (h : p.length ≥ 2),
    p.getLast (by intro he; rw [he] at h; exact Nat.not_succ_le_zero _ h) ≠ 0 →
    ∃ r : K, polyEval p r = 0

end Polynomials

section AlgClosedLemmas
variable {K : Type u} [AlgClosedField K]

theorem two_ne_zero : (1 + 1 : K) ≠ 0 := AlgClosedField.two_ne_zero

theorem exists_root_quad (a b c : K) (ha : a ≠ 0) :
    ∃ r : K, c + b * r + a * (r * r) = 0 := by
  have h := AlgClosedField.exists_root [c, b, a] (Nat.le_succ 2) ha
  rcases h with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  simp only [polyEval, mul_zero, add_zero] at hr
  rw [left_distrib, ← add_assoc] at hr
  calc c + b * r + a * (r * r)
      = c + r * b + r * (r * a) := by congr 1; congr 1; ac_rfl; ac_rfl
    _ = 0 := hr

theorem exists_root_cubic (a b c d : K) (ha : a ≠ 0) :
    ∃ r : K, d + c * r + b * (r * r) + a * (r * r * r) = 0 := by
  have h := AlgClosedField.exists_root [d, c, b, a] (by simp) ha
  rcases h with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  simp only [polyEval, mul_zero, add_zero] at hr
  rw [left_distrib, left_distrib, left_distrib] at hr
  calc d + c * r + b * (r * r) + a * (r * r * r)
      = d + (r * c + (r * (r * b) + r * (r * (r * a)))) := by
          have h1 : c * r = r * c := by ac_rfl
          have h2 : b * (r * r) = r * (r * b) := by ac_rfl
          have h3 : a * (r * r * r) = r * (r * (r * a)) := by ac_rfl
          rw [h1, h2, h3]; ac_rfl
    _ = 0 := hr

/-- If `a2 ≠ 0` and `a2 * r^2 + a1 * r + a0 = 0`, then the second root is `r2 = -(a1/a2) - r`,
    and `a2 * x^2 + a1 * x + a0 = a2 * (x - r) * (x - r2)`. -/
theorem quad_factor {a2 a1 a0 r : K} (ha2 : a2 ≠ 0)
    (hr : a2 * (r * r) + a1 * r + a0 = 0) :
    ∃ r2 : K, (a2 * (r2 * r2) + a1 * r2 + a0 = 0) ∧
      (r + r2 = -(a1 / a2)) ∧ (r * r2 = a0 / a2) := by
  let r2 : K := -(a1 / a2) - r
  have hsum : r + r2 = -(a1 / a2) := by
    dsimp [r2]
    rw [sub_eq_add_neg, add_comm (-(a1 / a2)), ← add_assoc, add_right_neg, zero_add]
  have ha0 : a0 = -(a2 * (r * r) + a1 * r) := by
    symm; apply neg_eq_of_add_eq_zero; exact hr
  have hprod : r * r2 = a0 / a2 := by
    apply mul_left_cancel ha2
    rw [div_mul_cancel ha2]
    calc a2 * (r * r2)
        = a2 * (r * (-(a1 / a2) + (-r))) := rfl
      _ = -(r * (a2 * (a1 / a2))) + -(a2 * (r * r)) := by
            rw [left_distrib, mul_neg, mul_neg, left_distrib, mul_neg, mul_neg]
            congr 1; congr 1; ac_rfl
      _ = -(a2 * (r * r) + a1 * r) := by
            rw [div_mul_cancel ha2, neg_add, mul_comm r a1]; ac_rfl
      _ = a0 := ha0.symm
  have hr2 : a2 * (r2 * r2) + a1 * r2 + a0 = 0 := by
    have hmul : a2 * (r + r2) = -a1 := by
      rw [hsum, mul_neg, div_mul_cancel ha2]
    have hmul2 : a2 * (r * r2) = a0 := by rw [hprod, div_mul_cancel ha2]
    calc a2 * (r2 * r2) + a1 * r2 + a0
        = a2 * (r2 * r2) + (-(a2 * (r + r2))) * r2 + a2 * (r * r2) := by
            rw [hmul, neg_neg, hmul2]
      _ = a2 * (r2 * r2) + (-(a2 * (r * r2)) + -(a2 * (r2 * r2))) + a2 * (r * r2) := by
            rw [left_distrib, neg_add, right_distrib, neg_mul, neg_mul, mul_assoc, mul_assoc]
      _ = (a2 * (r2 * r2) + -(a2 * (r2 * r2))) + (-(a2 * (r * r2)) + a2 * (r * r2)) := by ac_rfl
      _ = 0 := by rw [add_right_neg, add_left_neg, add_zero]
  exact ⟨r2, hr2, hsum, hprod⟩

/-- Sylvester resultant of two quadratics `a2*x^2 + a1*x + a0` and `d2*x^2 + d1*x + d0`.
    If `a2 ≠ 0` and the resultant vanishes, they share a common root in `K`! -/
theorem quad_common_root_of_res_zero {a2 a1 a0 d2 d1 d0 : K} (ha2 : a2 ≠ 0)
    (hres : (a2 * d0 - a0 * d2) * (a2 * d0 - a0 * d2) -
            (a2 * d1 - a1 * d2) * (a1 * d0 - a0 * d1) = 0) :
    ∃ x : K, (a2 * (x * x) + a1 * x + a0 = 0) ∧ (d2 * (x * x) + d1 * x + d0 = 0) := by
  rcases exists_root_quad a2 a1 a0 ha2 with ⟨r1, hr1'⟩
  have hr1 : a2 * (r1 * r1) + a1 * r1 + a0 = 0 := by
    calc a2 * (r1 * r1) + a1 * r1 + a0
        = a0 + a1 * r1 + a2 * (r1 * r1) := by ac_rfl
      _ = 0 := hr1'
  rcases quad_factor ha2 hr1 with ⟨r2, hr2, hsum, hprod⟩
  let s := r1 + r2
  let p := r1 * r2
  have ha1 : a1 = -(a2 * s) := by
    have : a2 * s = -a1 := by rw [show s = -(a1 / a2) from hsum, mul_neg, div_mul_cancel ha2]
    rw [this, neg_neg]
  have ha0 : a0 = a2 * p := by
    rw [show p = a0 / a2 from hprod, div_mul_cancel ha2]
  have hfactor : (a2 * d0 - a0 * d2) * (a2 * d0 - a0 * d2) -
                 (a2 * d1 - a1 * d2) * (a1 * d0 - a0 * d1) =
                 (a2 * a2) * ((d2 * (r1 * r1) + d1 * r1 + d0) * (d2 * (r2 * r2) + d1 * r2 + d0)) := by
    have hA : a2 * d0 - a0 * d2 = a2 * (d0 - p * d2) := by
      rw [ha0, mul_assoc, mul_sub]
    have hB : a2 * d1 - a1 * d2 = a2 * (d1 + s * d2) := by
      rw [ha1, neg_mul, sub_eq_add_neg, neg_neg, mul_assoc, left_distrib]
    have hC : a1 * d0 - a0 * d1 = -(a2 * (s * d0 + p * d1)) := by
      rw [ha1, ha0, neg_mul, mul_assoc, mul_assoc, sub_eq_add_neg, ← neg_add, ← left_distrib]
    rw [hA, hB, hC]
    have hLHS : (a2 * (d0 - p * d2)) * (a2 * (d0 - p * d2)) -
                (a2 * (d1 + s * d2)) * (-(a2 * (s * d0 + p * d1))) =
                (a2 * a2) * ((d0 - p * d2) * (d0 - p * d2) + (d1 + s * d2) * (s * d0 + p * d1)) := by
      rw [mul_neg, sub_eq_add_neg, neg_neg]
      have t1 : (a2 * (d0 - p * d2)) * (a2 * (d0 - p * d2)) =
                (a2 * a2) * ((d0 - p * d2) * (d0 - p * d2)) := by ac_rfl
      have t2 : (a2 * (d1 + s * d2)) * (a2 * (s * d0 + p * d1)) =
                (a2 * a2) * ((d1 + s * d2) * (s * d0 + p * d1)) := by ac_rfl
      rw [t1, t2, ← left_distrib]
    rw [hLHS]
    congr 1
    have hsq : r1 * r1 + r2 * r2 = s * s - (p + p) := by
      dsimp [s, p]
      rw [left_distrib, right_distrib, right_distrib, sub_eq_add_neg, neg_add]
      calc r1 * r1 + r2 * r2
          = r1 * r1 + r2 * r2 + (r1 * r2 + -(r1 * r2)) + (r2 * r1 + -(r1 * r2)) := by
              rw [mul_comm r2 r1, add_right_neg, add_zero, add_zero]
        _ = r1 * r1 + r2 * r1 + (r1 * r2 + r2 * r2) + (-(r1 * r2) + -(r1 * r2)) := by ac_rfl
    have h12 : (d2 * (r1 * r1) + d1 * r1 + d0) * (d2 * (r2 * r2) + d1 * r2 + d0) =
        d2 * d2 * (p * p) + d2 * d1 * (p * s) + d2 * d0 * (r1 * r1 + r2 * r2) +
        d1 * d1 * p + d1 * d0 * s + d0 * d0 := by
      have e1 : (d2 * (r1 * r1)) * (d2 * (r2 * r2)) = d2 * d2 * (p * p) := by dsimp [p]; ac_rfl
      have e2 : (d2 * (r1 * r1)) * (d1 * r2) + (d1 * r1) * (d2 * (r2 * r2)) = d2 * d1 * (p * s) := by
        dsimp [p, s]
        rw [left_distrib, left_distrib]
        congr 1 <;> ac_rfl
      have e3 : (d2 * (r1 * r1)) * d0 + d0 * (d2 * (r2 * r2)) = d2 * d0 * (r1 * r1 + r2 * r2) := by
        rw [left_distrib]; congr 1 <;> ac_rfl
      have e4 : (d1 * r1) * (d1 * r2) = d1 * d1 * p := by dsimp [p]; ac_rfl
      have e5 : (d1 * r1) * d0 + d0 * (d1 * r2) = d1 * d0 * s := by
        dsimp [s]; rw [left_distrib]; congr 1 <;> ac_rfl
      rw [← e1, ← e2, ← e3, ← e4, ← e5]
      simp only [right_distrib, left_distrib]
      ac_rfl
    rw [h12, hsq]
    have hL1 : (d0 - p * d2) * (d0 - p * d2) =
        d0 * d0 - d2 * d0 * (p + p) + d2 * d2 * (p * p) := by
      rw [sub_mul, mul_sub, mul_sub, left_distrib]
      have t1 : d0 * (p * d2) = d2 * d0 * p := by ac_rfl
      have t2 : (p * d2) * d0 = d2 * d0 * p := by ac_rfl
      have t3 : (p * d2) * (p * d2) = d2 * d2 * (p * p) := by ac_rfl
      rw [t1, t2, t3]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      ac_rfl
    have hL2 : (d1 + s * d2) * (s * d0 + p * d1) =
        d1 * d0 * s + d1 * d1 * p + d2 * d0 * (s * s) + d2 * d1 * (p * s) := by
      rw [right_distrib, left_distrib, left_distrib]
      have t1 : d1 * (s * d0) = d1 * d0 * s := by ac_rfl
      have t2 : d1 * (p * d1) = d1 * d1 * p := by ac_rfl
      have t3 : (s * d2) * (s * d0) = d2 * d0 * (s * s) := by ac_rfl
      have t4 : (s * d2) * (p * d1) = d2 * d1 * (p * s) := by ac_rfl
      rw [t1, t2, t3, t4]
      ac_rfl
    rw [hL1, hL2, mul_sub]
    simp only [sub_eq_add_neg]
    ac_rfl
  rw [hfactor] at hres
  rcases mul_eq_zero.mp hres with ha2sq | hprod0
  · exact absurd (sq_eq_zero.mp ha2sq) ha2
  · rcases mul_eq_zero.mp hprod0 with h1 | h2
    · exact ⟨r1, hr1, h1⟩
    · exact ⟨r2, hr2, h2⟩

end AlgClosedLemmas

/-! ## Section 2: 3-Dimensional Evolution Algebras, Derived Series, and Isomorphisms -/

section EvolAlg3
variable {K : Type u} [Field K]

/-- 3-dimensional vector over `K`. -/
structure Vec3 (K : Type u) where
  x0 : K
  x1 : K
  x2 : K

def vzero : Vec3 K := ⟨0, 0, 0⟩
def vadd (u v : Vec3 K) : Vec3 K := ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2⟩
def vneg (u : Vec3 K) : Vec3 K := ⟨-u.x0, -u.x1, -u.x2⟩
def vsmul (c : K) (u : Vec3 K) : Vec3 K := ⟨c * u.x0, c * u.x1, c * u.x2⟩

def e0 : Vec3 K := ⟨1, 0, 0⟩
def e1 : Vec3 K := ⟨0, 1, 0⟩
def e2 : Vec3 K := ⟨0, 0, 1⟩

/-- A 3×3 matrix over `K`, given by its entries `a i j` (row `i`, column `j` in `Fin 3`).
    As a 3D evolution algebra, column `j` is `e_j^2 = a 0 j • e0 + a 1 j • e1 + a 2 j • e2`,
    and `e_i * e_j = 0` for `i ≠ j`. -/
structure Mat3 (K : Type u) where
  m00 : K
  m01 : K
  m02 : K
  m10 : K
  m11 : K
  m12 : K
  m20 : K
  m21 : K
  m22 : K

/-- Matrix-vector product `M * v`. -/
def matVec (M : Mat3 K) (v : Vec3 K) : Vec3 K :=
  ⟨M.m00 * v.x0 + M.m01 * v.x1 + M.m02 * v.x2,
   M.m10 * v.x0 + M.m11 * v.x1 + M.m12 * v.x2,
   M.m20 * v.x0 + M.m21 * v.x1 + M.m22 * v.x2⟩

/-- Matrix-matrix product `M * N`. -/
def matMul (M N : Mat3 K) : Mat3 K :=
  ⟨M.m00 * N.m00 + M.m01 * N.m10 + M.m02 * N.m20,
   M.m00 * N.m01 + M.m01 * N.m11 + M.m02 * N.m21,
   M.m00 * N.m02 + M.m01 * N.m12 + M.m02 * N.m22,
   M.m10 * N.m00 + M.m11 * N.m10 + M.m12 * N.m20,
   M.m10 * N.m01 + M.m11 * N.m11 + M.m12 * N.m21,
   M.m10 * N.m02 + M.m11 * N.m12 + M.m12 * N.m22,
   M.m20 * N.m00 + M.m21 * N.m10 + M.m22 * N.m20,
   M.m20 * N.m01 + M.m21 * N.m11 + M.m22 * N.m21,
   M.m20 * N.m02 + M.m21 * N.m12 + M.m22 * N.m22⟩

def matId : Mat3 K := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def det3 (M : Mat3 K) : K :=
  M.m00 * (M.m11 * M.m22 - M.m12 * M.m21) -
  M.m01 * (M.m10 * M.m22 - M.m12 * M.m20) +
  M.m02 * (M.m10 * M.m21 - M.m11 * M.m20)

/-- Evolution algebra multiplication on `Vec3 K` with structure matrix `A`:
    `(x * y)_k = x0 * y0 * A_{k,0} + x1 * y1 * A_{k,1} + x2 * y2 * A_{k,2}`. -/
def evolMul (A : Mat3 K) (x y : Vec3 K) : Vec3 K :=
  matVec A ⟨x.x0 * y.x0, x.x1 * y.x1, x.x2 * y.x2⟩

theorem evolMul_comm (A : Mat3 K) (x y : Vec3 K) : evolMul A x y = evolMul A y x := by
  simp only [evolMul, mul_comm]

/-- Idempotent condition `x * x = x`. -/
def IsIdempotent (A : Mat3 K) (x : Vec3 K) : Prop :=
  evolMul A x x = x

/-- Idempotent-free: `0` is the only idempotent. -/
def IdempotentFree (A : Mat3 K) : Prop :=
  ∀ x : Vec3 K, IsIdempotent A x → x = vzero

/-- Linear span of a predicate `S : Vec3 K → Prop`. -/
inductive LinSpan (S : Vec3 K → Prop) : Vec3 K → Prop where
  | zero : LinSpan S vzero
  | of {x : Vec3 K} : S x → LinSpan S x
  | add {x y : Vec3 K} : LinSpan S x → LinSpan S y → LinSpan S (vadd x y)
  | smul (c : K) {x : Vec3 K} : LinSpan S x → LinSpan S (vsmul c x)

/-- Product subspace `U * U` (linear span of `{x * y | x ∈ U, y ∈ U}`). -/
def sqSubspace (A : Mat3 K) (U : Vec3 K → Prop) : Vec3 K → Prop :=
  LinSpan (fun z => ∃ x y, U x ∧ U y ∧ evolMul A x y = z)

/-- Derived series `A^(0) = A`, `A^(k+1) = (A^(k))^2`. -/
def derived (A : Mat3 K) : Nat → (Vec3 K → Prop)
  | 0 => fun _ => True
  | k + 1 => sqSubspace A (derived A k)

/-- An algebra `A` is solvable iff `A^(k) = {0}` for some `k`. -/
def IsSolvable (A : Mat3 K) : Prop :=
  ∃ k : Nat, ∀ x : Vec3 K, derived A k x → x = vzero

/-- Linear independence of two vectors `v, w : Vec3 K`. -/
def LinIndep2 (v w : Vec3 K) : Prop :=
  ∀ a b : K, vadd (vsmul a v) (vsmul b w) = vzero → a = 0 ∧ b = 0

/-- Algebra isomorphism between 3D evolution algebras `A` and `B`:
    there exists an invertible linear map `P` (with two-sided inverse `Q`) preserving multiplication. -/
def AlgIso (A B : Mat3 K) : Prop :=
  ∃ P Q : Mat3 K,
    matMul P Q = matId ∧
    matMul Q P = matId ∧
    ∀ x y : Vec3 K, matVec P (evolMul A x y) = evolMul B (matVec P x) (matVec P y)

/-- `A^2` is isomorphic to `W_0` (i.e., `A^2 = span(v, w)` with `v, w` linearly independent
    and `v^2 = 0`, `v*w = (1/2) v`, `w^2 = v + w`). -/
def A2IsoW0 (A : Mat3 K) : Prop :=
  ∃ v w : Vec3 K,
    LinIndep2 v w ∧
    (∀ x, derived A 1 x ↔ ∃ a b : K, x = vadd (vsmul a v) (vsmul b w)) ∧
    evolMul A v v = vzero ∧
    evolMul A v w = vsmul (1 / (1 + 1)) v ∧
    evolMul A w w = vadd v w

theorem matVec_id (v : Vec3 K) : matVec matId v = v := by
  cases v; simp only [matVec, matId, one_mul, zero_mul, add_zero, zero_add]

theorem matVec_mul (M N : Mat3 K) (v : Vec3 K) :
    matVec (matMul M N) v = matVec M (matVec N v) := by
  cases M; cases N; cases v
  simp only [matVec, matMul, left_distrib, right_distrib]
  congr 1 <;> (simp only [mul_assoc]; ac_rfl)

theorem matVec_vadd (M : Mat3 K) (u v : Vec3 K) :
    matVec M (vadd u v) = vadd (matVec M u) (matVec M v) := by
  cases M; cases u; cases v
  simp only [matVec, vadd, left_distrib]
  congr 1 <;> ac_rfl

theorem matVec_vsmul (M : Mat3 K) (c : K) (u : Vec3 K) :
    matVec M (vsmul c u) = vsmul c (matVec M u) := by
  cases M; cases u
  simp only [matVec, vsmul, left_distrib]
  congr 1 <;> (congr 1; congr 1; ac_rfl; ac_rfl; ac_rfl)

theorem matVec_vzero (M : Mat3 K) : matVec M vzero = vzero := by
  cases M; simp only [matVec, vzero, mul_zero, add_zero]

theorem evolMul_vadd_left (A : Mat3 K) (u v w : Vec3 K) :
    evolMul A (vadd u v) w = vadd (evolMul A u w) (evolMul A v w) := by
  have h : (⟨(u.x0 + v.x0) * w.x0, (u.x1 + v.x1) * w.x1, (u.x2 + v.x2) * w.x2⟩ : Vec3 K) =
           vadd ⟨u.x0 * w.x0, u.x1 * w.x1, u.x2 * w.x2⟩ ⟨v.x0 * w.x0, v.x1 * w.x1, v.x2 * w.x2⟩ := by
    simp only [vadd, right_distrib]
  simp only [evolMul, vadd]
  rw [h, matVec_vadd]
  rfl

theorem evolMul_vadd_right (A : Mat3 K) (u v w : Vec3 K) :
    evolMul A u (vadd v w) = vadd (evolMul A u v) (evolMul A u w) := by
  rw [evolMul_comm, evolMul_vadd_left, evolMul_comm A v u, evolMul_comm A w u]

theorem evolMul_vsmul_left (A : Mat3 K) (c : K) (u v : Vec3 K) :
    evolMul A (vsmul c u) v = vsmul c (evolMul A u v) := by
  have h : (⟨c * u.x0 * v.x0, c * u.x1 * v.x1, c * u.x2 * v.x2⟩ : Vec3 K) =
           vsmul c ⟨u.x0 * v.x0, u.x1 * v.x1, u.x2 * v.x2⟩ := by
    simp only [vsmul, mul_assoc]
  simp only [evolMul, vsmul]
  rw [h, matVec_vsmul]
  rfl

theorem evolMul_vsmul_right (A : Mat3 K) (c : K) (u v : Vec3 K) :
    evolMul A u (vsmul c v) = vsmul c (evolMul A u v) := by
  rw [evolMul_comm, evolMul_vsmul_left, evolMul_comm]

theorem evolMul_vzero_left (A : Mat3 K) (v : Vec3 K) : evolMul A vzero v = vzero := by
  have h : (⟨0 * v.x0, 0 * v.x1, 0 * v.x2⟩ : Vec3 K) = vzero := by simp only [vzero, zero_mul]
  change matVec A ⟨0 * v.x0, 0 * v.x1, 0 * v.x2⟩ = vzero
  rw [h, matVec_vzero]

theorem evolMul_vzero_right (A : Mat3 K) (v : Vec3 K) : evolMul A v vzero = vzero := by
  rw [evolMul_comm, evolMul_vzero_left]

theorem vadd_vzero (v : Vec3 K) : vadd v vzero = v := by
  cases v; simp only [vadd, vzero, add_zero]

theorem vzero_vadd (v : Vec3 K) : vadd vzero v = v := by
  cases v; simp only [vadd, vzero, zero_add]

theorem vsmul_zero (v : Vec3 K) : vsmul (0 : K) v = vzero := by
  cases v; simp only [vsmul, vzero, zero_mul]

theorem vsmul_vzero (c : K) : vsmul c (vzero : Vec3 K) = vzero := by
  simp only [vsmul, vzero, mul_zero]

theorem vsmul_one (v : Vec3 K) : vsmul (1 : K) v = v := by
  cases v; simp only [vsmul, one_mul]

theorem vsmul_vsmul (a b : K) (v : Vec3 K) : vsmul a (vsmul b v) = vsmul (a * b) v := by
  cases v; simp only [vsmul, mul_assoc]

theorem vsmul_vadd (c : K) (u v : Vec3 K) : vsmul c (vadd u v) = vadd (vsmul c u) (vsmul c v) := by
  cases u; cases v; simp only [vsmul, vadd, left_distrib]

theorem add_vsmul (a b : K) (v : Vec3 K) : vsmul (a + b) v = vadd (vsmul a v) (vsmul b v) := by
  cases v; simp only [vsmul, vadd, right_distrib]

theorem vadd_assoc (u v w : Vec3 K) : vadd (vadd u v) w = vadd u (vadd v w) := by
  cases u; cases v; cases w; simp only [vadd, add_assoc]

theorem vadd_comm (u v : Vec3 K) : vadd u v = vadd v u := by
  cases u; cases v; simp only [vadd, add_comm]

/-- Adjugate matrix of a 3×3 matrix `M`. -/
def adj3 (M : Mat3 K) : Mat3 K :=
  ⟨M.m11 * M.m22 - M.m12 * M.m21, -(M.m01 * M.m22 - M.m02 * M.m21), M.m01 * M.m12 - M.m02 * M.m11,
   -(M.m10 * M.m22 - M.m12 * M.m20), M.m00 * M.m22 - M.m02 * M.m20, -(M.m00 * M.m12 - M.m02 * M.m10),
   M.m10 * M.m21 - M.m11 * M.m20, -(M.m00 * M.m21 - M.m01 * M.m20), M.m00 * M.m11 - M.m01 * M.m10⟩

def matScale (c : K) (M : Mat3 K) : Mat3 K :=
  ⟨c * M.m00, c * M.m01, c * M.m02,
   c * M.m10, c * M.m11, c * M.m12,
   c * M.m20, c * M.m21, c * M.m22⟩

theorem matMul_adj3 (M : Mat3 K) : matMul M (adj3 M) = matScale (det3 M) matId := by
  cases M with | mk a00 a01 a02 a10 a11 a12 a20 a21 a22 =>
  simp only [matMul, adj3, matScale, matId, det3, mul_one, mul_zero]
  congr 1
  · -- (0,0): det3
    simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
  · -- (0,1): 0
    simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
    have h1 : a00 * (a01 * a22) = a01 * (a00 * a22) := by ac_rfl
    have h2 : a00 * (a02 * a21) = a02 * (a00 * a21) := by ac_rfl
    have h3 : a01 * (a02 * a20) = a02 * (a01 * a20) := by ac_rfl
    rw [h1, h2, h3]
    calc -(a01 * (a00 * a22)) + a02 * (a00 * a21) + (a01 * (a00 * a22) + -(a02 * (a01 * a20))) +
         (-(a02 * (a00 * a21)) + a02 * (a01 * a20))
        = (a01 * (a00 * a22) + -(a01 * (a00 * a22))) +
          (a02 * (a00 * a21) + -(a02 * (a00 * a21))) +
          (a02 * (a01 * a20) + -(a02 * (a01 * a20))) := by ac_rfl
      _ = 0 := by rw [add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero]
  · -- (0,2): 0
    simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
    have h1 : a00 * (a01 * a12) = a01 * (a00 * a12) := by ac_rfl
    have h2 : a00 * (a02 * a11) = a02 * (a00 * a11) := by ac_rfl
    have h3 : a01 * (a02 * a10) = a02 * (a01 * a10) := by ac_rfl
    rw [h1, h2, h3]
    calc a01 * (a00 * a12) + -(a02 * (a00 * a11)) + (-(a01 * (a00 * a12)) + a02 * (a01 * a10)) +
         (a02 * (a00 * a11) + -(a02 * (a01 * a10)))
        = (a01 * (a00 * a12) + -(a01 * (a00 * a12))) +
          (a02 * (a00 * a11) + -(a02 * (a00 * a11))) +
          (a02 * (a01 * a10) + -(a02 * (a01 * a10))) := by ac_rfl
      _ = 0 := by rw [add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero]
  · -- (1,0): 0
    simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
    have h1 : a10 * (a11 * a22) = a11 * (a10 * a22) := by ac_rfl
    have h2 : a10 * (a12 * a21) = a12 * (a10 * a21) := by ac_rfl
    have h3 : a11 * (a12 * a20) = a12 * (a11 * a20) := by ac_rfl
    rw [h1, h2, h3]
    calc a11 * (a10 * a22) + -(a12 * (a10 * a21)) + (-(a11 * (a10 * a22)) + a12 * (a11 * a20)) +
         (a12 * (a10 * a21) + -(a12 * (a11 * a20)))
        = (a11 * (a10 * a22) + -(a11 * (a10 * a22))) +
          (a12 * (a10 * a21) + -(a12 * (a10 * a21))) +
          (a12 * (a11 * a20) + -(a12 * (a11 * a20))) := by ac_rfl
      _ = 0 := by rw [add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero]
  · -- (1,1): det3
    simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
    have h1 : a10 * (a01 * a22) = a01 * (a10 * a22) := by ac_rfl
    have h2 : a10 * (a02 * a21) = a02 * (a10 * a21) := by ac_rfl
    have h3 : a11 * (a00 * a22) = a00 * (a11 * a22) := by ac_rfl
    have h4 : a11 * (a02 * a20) = a02 * (a11 * a20) := by ac_rfl
    have h5 : a12 * (a00 * a21) = a00 * (a12 * a21) := by ac_rfl
    have h6 : a12 * (a01 * a20) = a01 * (a12 * a20) := by ac_rfl
    rw [h1, h2, h3, h4, h5, h6]; ac_rfl
  · -- (1,2): 0
    simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
    have h1 : a10 * (a01 * a12) = a12 * (a01 * a10) := by ac_rfl
    have h2 : a10 * (a02 * a11) = a11 * (a02 * a10) := by ac_rfl
    have h3 : a11 * (a00 * a12) = a12 * (a00 * a11) := by ac_rfl
    rw [h1, h2, h3]
    calc a12 * (a01 * a10) + -(a11 * (a02 * a10)) + (-(a12 * (a00 * a11)) + a11 * (a02 * a10)) +
         (a12 * (a00 * a11) + -(a12 * (a01 * a10)))
        = (a12 * (a01 * a10) + -(a12 * (a01 * a10))) +
          (a11 * (a02 * a10) + -(a11 * (a02 * a10))) +
          (a12 * (a00 * a11) + -(a12 * (a00 * a11))) := by ac_rfl
      _ = 0 := by rw [add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero]
  · -- (2,0): 0
    simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
    have h1 : a20 * (a11 * a22) = a22 * (a11 * a20) := by ac_rfl
    have h2 : a20 * (a12 * a21) = a21 * (a12 * a20) := by ac_rfl
    have h3 : a21 * (a10 * a22) = a22 * (a10 * a21) := by ac_rfl
    rw [h1, h2, h3]
    calc a22 * (a11 * a20) + -(a21 * (a12 * a20)) + (-(a22 * (a10 * a21)) + a21 * (a12 * a20)) +
         (a22 * (a10 * a21) + -(a22 * (a11 * a20)))
        = (a22 * (a11 * a20) + -(a22 * (a11 * a20))) +
          (a21 * (a12 * a20) + -(a21 * (a12 * a20))) +
          (a22 * (a10 * a21) + -(a22 * (a10 * a21))) := by ac_rfl
      _ = 0 := by rw [add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero]
  · -- (2,1): 0
    simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
    have h1 : a20 * (a01 * a22) = a22 * (a01 * a20) := by ac_rfl
    have h2 : a20 * (a02 * a21) = a21 * (a02 * a20) := by ac_rfl
    have h3 : a21 * (a00 * a22) = a22 * (a00 * a21) := by ac_rfl
    rw [h1, h2, h3]
    calc -(a22 * (a01 * a20)) + a21 * (a02 * a20) + (a22 * (a00 * a21) + -(a21 * (a02 * a20))) +
         (-(a22 * (a00 * a21)) + a22 * (a01 * a20))
        = (a22 * (a01 * a20) + -(a22 * (a01 * a20))) +
          (a21 * (a02 * a20) + -(a21 * (a02 * a20))) +
          (a22 * (a00 * a21) + -(a22 * (a00 * a21))) := by ac_rfl
      _ = 0 := by rw [add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero]
  · -- (2,2): det3
    simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
    have h1 : a20 * (a01 * a12) = a01 * (a12 * a20) := by ac_rfl
    have h2 : a20 * (a02 * a11) = a02 * (a11 * a20) := by ac_rfl
    have h3 : a21 * (a00 * a12) = a00 * (a12 * a21) := by ac_rfl
    have h4 : a21 * (a02 * a10) = a02 * (a10 * a21) := by ac_rfl
    have h5 : a22 * (a00 * a11) = a00 * (a11 * a22) := by ac_rfl
    have h6 : a22 * (a01 * a10) = a01 * (a10 * a22) := by ac_rfl
    rw [h1, h2, h3, h4, h5, h6]; ac_rfl

def matInv3 (M : Mat3 K) : Mat3 K := matScale (Field.inv (det3 M)) (adj3 M)

theorem matMul_inv3 {M : Mat3 K} (hd : det3 M ≠ 0) : matMul M (matInv3 M) = matId := by
  have hscale : matMul M (matScale (Field.inv (det3 M)) (adj3 M)) =
                matScale (Field.inv (det3 M)) (matMul M (adj3 M)) := by
    cases M; simp only [matMul, matScale, adj3, left_distrib]
    congr 1 <;> (congr 1; congr 1; ac_rfl; ac_rfl; ac_rfl)
  rw [matInv3, hscale, matMul_adj3]
  simp only [matScale, matId, mul_zero, mul_one, inv_mul_cancel hd]

theorem matVec_matScale (c : K) (M : Mat3 K) (v : Vec3 K) :
    matVec (matScale c M) v = vsmul c (matVec M v) := by
  cases M; cases v; simp only [matVec, matScale, vsmul, left_distrib]
  congr 1 <;> (congr 1; congr 1; ac_rfl; ac_rfl; ac_rfl)

/-- If `det3 N = 0`, there is a non-zero vector `v` with `N * v = 0`. -/
theorem exists_kernel_of_det3_eq_zero {N : Mat3 K} (hd : det3 N = 0) :
    ∃ v : Vec3 K, v ≠ vzero ∧ matVec N v = vzero := by
  -- Columns of `adj3 N` are in `ker N` because `N * adj3 N = det3 N * I = 0`!
  have hcol : ∀ u : Vec3 K, matVec N (matVec (adj3 N) u) = vzero := by
    intro u
    rw [← matVec_mul, matMul_adj3, hd, matVec_matScale, vsmul_zero]
  by_cases hc0 : matVec (adj3 N) e0 ≠ vzero
  · exact ⟨matVec (adj3 N) e0, hc0, hcol e0⟩
  by_cases hc1 : matVec (adj3 N) e1 ≠ vzero
  · exact ⟨matVec (adj3 N) e1, hc1, hcol e1⟩
  by_cases hc2 : matVec (adj3 N) e2 ≠ vzero
  · exact ⟨matVec (adj3 N) e2, hc2, hcol e2⟩
  -- Otherwise adj3 N = 0, so every 2×2 minor of N is 0!
  have ha0 : matVec (adj3 N) e0 = vzero := Classical.not_not.mp hc0
  have ha1 : matVec (adj3 N) e1 = vzero := Classical.not_not.mp hc1
  have ha2 : matVec (adj3 N) e2 = vzero := Classical.not_not.mp hc2
  cases N with | mk a00 a01 a02 a10 a11 a12 a20 a21 a22 =>
  simp only [matVec, adj3, e0, e1, e2, vzero, mul_one, mul_zero, add_zero, zero_add] at ha0 ha1 ha2
  injection ha0 with m1122 m1022 m1021
  injection ha1 with m0122 m0022 m0021
  injection ha2 with m0112 m0012 m0011
  rw [neg_eq_zero] at m1022 m0122 m0021 m0012
  -- Now all nine 2×2 minors vanish!
  by_cases h00 : a00 ≠ 0
  · refine ⟨⟨a01, -a00, 0⟩, ?_, ?_⟩
    · intro h; injection h with _ h1 _; exact h00 (neg_eq_zero.mp h1)
    · simp only [matVec, vzero, mul_zero, add_zero, mul_neg]
      congr 1
      · rw [mul_comm a00 a01, add_right_neg]
      · have : a10 * a01 - a11 * a00 = 0 := by
          rw [mul_comm a10 a01, mul_comm a11 a00, ← neg_eq_zero, sub_eq_add_neg, neg_add, neg_neg]
          rw [add_comm, ← sub_eq_add_neg]; exact m0011
        rw [← sub_eq_add_neg]; exact this
      · have : a20 * a01 - a21 * a00 = 0 := by
          rw [mul_comm a20 a01, mul_comm a21 a00, ← neg_eq_zero, sub_eq_add_neg, neg_add, neg_neg]
          rw [add_comm, ← sub_eq_add_neg]; exact m0021
        rw [← sub_eq_add_neg]; exact this
  by_cases h10 : a10 ≠ 0
  · refine ⟨⟨a11, -a10, 0⟩, ?_, ?_⟩
    · intro h; injection h with _ h1 _; exact h10 (neg_eq_zero.mp h1)
    · simp only [matVec, vzero, mul_zero, add_zero, mul_neg]
      have hx0 : a00 * a11 + -(a01 * a10) = 0 := by rw [← sub_eq_add_neg]; exact m0011
      have hx1 : a10 * a11 + -(a11 * a10) = 0 := by rw [mul_comm a10 a11, add_right_neg]
      have hx2 : a20 * a11 + -(a21 * a10) = 0 := by
        rw [mul_comm a20 a11, mul_comm a21 a10, ← sub_eq_add_neg, ← neg_eq_zero,
            sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
        exact m1021
      rw [hx0, hx1, hx2]
  by_cases h20 : a20 ≠ 0
  · refine ⟨⟨a21, -a20, 0⟩, ?_, ?_⟩
    · intro h; injection h with _ h1 _; exact h20 (neg_eq_zero.mp h1)
    · simp only [matVec, vzero, mul_zero, add_zero, mul_neg]
      have hx0 : a00 * a21 + -(a01 * a20) = 0 := by rw [← sub_eq_add_neg]; exact m0021
      have hx1 : a10 * a21 + -(a11 * a20) = 0 := by rw [← sub_eq_add_neg]; exact m1021
      have hx2 : a20 * a21 + -(a21 * a20) = 0 := by rw [mul_comm a20 a21, add_right_neg]
      rw [hx0, hx1, hx2]
  · -- First column is all zeros, so e0 is in the kernel!
    have z00 : a00 = 0 := Classical.not_not.mp h00
    have z10 : a10 = 0 := Classical.not_not.mp h10
    have z20 : a20 = 0 := Classical.not_not.mp h20
    refine ⟨e0, ?_, ?_⟩
    · intro h; injection h with h0 _ _; exact one_ne_zero h0
    · simp only [matVec, e0, vzero, z00, z10, z20, mul_one, mul_zero, add_zero]

theorem det3_ne_zero_of_left_inv {M N : Mat3 K} (h : matMul M N = matId) : det3 N ≠ 0 := by
  intro hd
  rcases exists_kernel_of_det3_eq_zero hd with ⟨v, hv, hNv⟩
  have h1 : v = vzero := by
    calc v = matVec matId v := (matVec_id v).symm
      _ = matVec (matMul M N) v := by rw [h]
      _ = matVec M (matVec N v) := matVec_mul M N v
      _ = matVec M vzero := by rw [hNv]
      _ = vzero := matVec_vzero M
  exact hv h1

theorem det3_inv3_ne_zero {M : Mat3 K} (hd : det3 M ≠ 0) : det3 (matInv3 M) ≠ 0 :=
  det3_ne_zero_of_left_inv (matMul_inv3 hd)

end EvolAlg3

/-! ## Section 3: Every 3D Perfect Evolution Algebra over an Algebraically Closed Field Has a Non-Zero Idempotent -/

section PerfectIdemp3
variable {K : Type u} [AlgClosedField K]

theorem polyScale_length (c : K) (p : List K) : (polyScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ ps ih => simp [polyScale, ih]

theorem polyAdd_length (p q : List K) : (polyAdd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b qs =>
      simp only [polyAdd, List.length_cons, ih qs]
      omega

theorem polyAdd_getLast_of_lt {p q : List K} (h : q.length < p.length)
    (hp : p ≠ []) (hpq : polyAdd p q ≠ []) :
    (polyAdd p q).getLast hpq = p.getLast hp := by
  induction p generalizing q with
  | nil => exact absurd rfl hp
  | cons a ps ih =>
    cases q with
    | nil => rfl
    | cons b qs =>
      simp only [List.length_cons] at h
      have hlt : qs.length < ps.length := Nat.lt_of_succ_lt_succ h
      have hps : ps ≠ [] := by intro he; rw [he] at hlt; exact Nat.not_lt_zero _ hlt
      have hpqs : polyAdd ps qs ≠ [] := by
        intro he
        have hl := polyAdd_length ps qs
        rw [he] at hl
        simp only [List.length_nil] at hl
        omega
      simp only [polyAdd, List.getLast_cons hpqs, List.getLast_cons hps]
      exact ih hlt hps hpqs

theorem polyMul_length_le (p q : List K) : (polyMul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [polyMul]
  | cons a ps ih =>
    simp only [polyMul, polyAdd_length, polyScale_length, List.length_cons]
    omega

/-- 2D perfect system: if `det2 ≠ 0`, `x0^2 = c00*x0 + c01*x1`, `x1^2 = c10*x0 + c11*x1` has a non-zero solution. -/
theorem exists_nonzero_sol_2d {c00 c01 c10 c11 : K} (hdet : c00 * c11 - c01 * c10 ≠ 0) :
    ∃ x0 x1 : K, (x0 ≠ 0 ∨ x1 ≠ 0) ∧
      x0 * x0 = c00 * x0 + c01 * x1 ∧ x1 * x1 = c10 * x0 + c11 * x1 := by
  by_cases h01 : c01 = 0
  · subst h01
    simp only [zero_mul, sub_zero] at hdet
    have hc11 : c11 ≠ 0 := fun h => hdet (by rw [h, mul_zero])
    refine ⟨0, c11, Or.inr hc11, ?_, ?_⟩
    · simp only [mul_zero, zero_mul, add_zero]
    · simp only [mul_zero, zero_add]
  · -- Substitute x1 = (x0^2 - c00*x0)/c01 into c01^2 * (x1^2 - c10*x0 - c11*x1) = 0:
    -- x0 * (x0^3 - 2*c00*x0^2 + (c00^2 - c01*c11)*x0 + c01*(c00*c11 - c01*c10)) = 0!
    let d3 : K := 1
    let d2 : K := -(c00 + c00)
    let d1 : K := c00 * c00 - c01 * c11
    let d0 : K := c01 * (c00 * c11 - c01 * c10)
    rcases exists_root_cubic d3 d2 d1 d0 one_ne_zero with ⟨x0, hx0⟩
    have hx0_ne : x0 ≠ 0 := by
      intro hz; subst hz
      simp only [mul_zero, add_zero] at hx0
      exact mul_ne_zero h01 hdet hx0
    let x1 : K := (x0 * x0 - c00 * x0) / c01
    have heq1 : x0 * x0 = c00 * x0 + c01 * x1 := by
      dsimp [x1]; rw [div_mul_cancel h01, sub_eq_add_neg]
      calc x0 * x0 = x0 * x0 + (c00 * x0 + -(c00 * x0)) := by rw [add_right_neg, add_zero]
        _ = c00 * x0 + (x0 * x0 + -(c00 * x0)) := by ac_rfl
    have heq2 : x1 * x1 = c10 * x0 + c11 * x1 := by
      apply mul_left_cancel (mul_ne_zero h01 h01)
      have hL : (c01 * c01) * (x1 * x1) = (x0 * x0 - c00 * x0) * (x0 * x0 - c00 * x0) := by
        have hmul : c01 * x1 = x0 * x0 - c00 * x0 := div_mul_cancel h01
        calc (c01 * c01) * (x1 * x1) = (c01 * x1) * (c01 * x1) := by ac_rfl
          _ = (x0 * x0 - c00 * x0) * (x0 * x0 - c00 * x0) := by rw [hmul]
      have hR : (c01 * c01) * (c10 * x0 + c11 * x1) =
                c01 * c01 * (c10 * x0) + c01 * c11 * (x0 * x0 - c00 * x0) := by
        rw [left_distrib]
        congr 1
        have hmul : c01 * x1 = x0 * x0 - c00 * x0 := div_mul_cancel h01
        calc (c01 * c01) * (c11 * x1) = (c01 * c11) * (c01 * x1) := by ac_rfl
          _ = c01 * c11 * (x0 * x0 - c00 * x0) := by rw [hmul]
      rw [hL, hR]
      apply sub_eq_zero.mp
      -- Show (x0^2 - c00*x0)^2 - (c01^2*c10*x0 + c01*c11*(x0^2 - c00*x0)) = x0 * (d0 + d1*x0 + d2*x0^2 + d3*x0^3) = 0
      have hfact : (x0 * x0 - c00 * x0) * (x0 * x0 - c00 * x0) -
                   (c01 * c01 * (c10 * x0) + c01 * c11 * (x0 * x0 - c00 * x0)) =
                   x0 * (d0 + d1 * x0 + d2 * (x0 * x0) + d3 * (x0 * x0 * x0)) := by
        dsimp [d0, d1, d2, d3]
        simp only [one_mul, sub_mul, mul_sub, left_distrib, right_distrib, neg_mul, mul_neg,
                   sub_eq_add_neg, neg_add, neg_neg]
        have t1 : x0 * x0 * (x0 * x0) = x0 * (x0 * x0 * x0) := by ac_rfl
        have t2 : x0 * x0 * (c00 * x0) = x0 * (c00 * (x0 * x0)) := by ac_rfl
        have t3 : c00 * x0 * (x0 * x0) = x0 * (c00 * (x0 * x0)) := by ac_rfl
        have t4 : c00 * x0 * (c00 * x0) = x0 * (c00 * c00 * x0) := by ac_rfl
        have t5 : c01 * c01 * (c10 * x0) = x0 * (c01 * (c01 * c10)) := by ac_rfl
        have t6 : c01 * c11 * (x0 * x0) = x0 * (c01 * c11 * x0) := by ac_rfl
        have t7 : c01 * c11 * (c00 * x0) = x0 * (c01 * (c00 * c11)) := by ac_rfl
        rw [t1, t2, t3, t4, t5, t6, t7]
        ac_rfl
      rw [hfact, hx0, mul_zero]
    exact ⟨x0, x1, Or.inl hx0_ne, heq1, heq2⟩

/-- Core 3D resultant lemma: if `det3 B ≠ 0` and `B.m02 ≠ 0`, then `x^(2) = B x` has a non-zero solution. -/
theorem exists_nonzero_sol_3d_of_m02_ne_zero {B : Mat3 K} (hdet : det3 B ≠ 0) (hb02 : B.m02 ≠ 0) :
    ∃ x : Vec3 K, x ≠ vzero ∧ (⟨x.x0 * x.x0, x.x1 * x.x1, x.x2 * x.x2⟩ : Vec3 K) = matVec B x := by
  let b11 := B.m00; let b12 := B.m01; let b13 := B.m02
  let b21 := B.m10; let b22 := B.m11; let b23 := B.m12
  let b31 := B.m20; let b32 := B.m21; let b33 := B.m22
  have hb13 : b13 ≠ 0 := hb02
  -- Define coefficients of P2(x1, x2) = a2*x2^2 + a1*x2 + x1*ta0(x1)
  -- and P3(x1, x2) = d2*x2^2 + d1(x1)*x2 + x1*td0(x1)
  let a2 : K := b13
  let a1 : K := b12 * b23 - b13 * b22
  let ta0_0 : K := b11 * b23 - b13 * b21
  let ta0_1 : K := -b23
  let d2 : K := b12 * b12
  let d1_0 : K := b12 * b13 * b33 - b13 * b13 * b32
  let d1_1 : K := b11 * b12 + b11 * b12
  let d1_2 : K := -(b12 + b12)
  let td0_0 : K := b11 * b13 * b33 - b13 * b13 * b31
  let td0_1 : K := b11 * b11 - b13 * b33
  let td0_2 : K := -(b11 + b11)
  let td0_3 : K := 1
  -- Linear resultant at x1 = 0: lin_res = a2 * d1_0 - a1 * d2
  let lin_res : K := a2 * d1_0 - a1 * d2
  by_cases hlin : lin_res = 0
  · -- Subcase 2a: lin_res = 0. First show a1 ≠ 0 (else det3 B = 0)!
    have ha1_ne : a1 ≠ 0 := by
      intro ha1_z
      have hd1_0_z : d1_0 = 0 := by
        have : a2 * d1_0 = 0 := by
          have h1 := hlin
          dsimp [lin_res] at h1
          rw [ha1_z, zero_mul, sub_zero] at h1
          exact h1
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hb13
        · exact h
      -- From b12*b23 = b13*b22 and b12*b33 = b13*b32, columns 2 and 3 of B are proportional => det3 B = 0!
      have h23 : b12 * b23 = b13 * b22 := sub_eq_zero.mp ha1_z
      have h33 : b12 * b33 = b13 * b32 := by
        apply mul_left_cancel hb13
        have : b13 * (b12 * b33 - b13 * b32) = 0 := by
          calc b13 * (b12 * b33 - b13 * b32) = b12 * b13 * b33 - b13 * b13 * b32 := by
                rw [mul_sub]; congr 1 <;> ac_rfl
            _ = d1_0 := rfl
            _ = 0 := hd1_0_z
        rw [mul_sub] at this
        exact sub_eq_zero.mp this
      have hdet0 : b13 * det3 B = 0 := by
        have h1 : b13 * (b22 * b33 - b23 * b32) = 0 := by
          calc b13 * (b22 * b33 - b23 * b32)
              = (b13 * b22) * b33 - b23 * (b13 * b32) := by rw [mul_sub]; congr 1 <;> ac_rfl
            _ = (b12 * b23) * b33 - b23 * (b12 * b33) := by rw [← h23, ← h33]
            _ = b12 * b23 * b33 - b12 * b23 * b33 := by congr 1; ac_rfl
            _ = 0 := sub_self _
        have h2 : -(b12 * (b21 * b33 - b23 * b31)) + b13 * (b21 * b32 - b22 * b31) = 0 := by
          simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
          have p1 : b12 * (b21 * b33) = b21 * (b12 * b33) := by ac_rfl
          have p2 : b12 * (b23 * b31) = b31 * (b12 * b23) := by ac_rfl
          have p3 : b13 * (b21 * b32) = b21 * (b13 * b32) := by ac_rfl
          have p4 : b13 * (b22 * b31) = b31 * (b13 * b22) := by ac_rfl
          rw [p1, p2, p3, p4, h23, h33]
          calc -(b21 * (b13 * b32)) + b31 * (b13 * b22) + (b21 * (b13 * b32) + -(b31 * (b13 * b22)))
              = (b21 * (b13 * b32) + -(b21 * (b13 * b32))) +
                (b31 * (b13 * b22) + -(b31 * (b13 * b22))) := by ac_rfl
            _ = 0 := by rw [add_right_neg, add_right_neg, add_zero]
        calc b13 * det3 B
            = b11 * (b13 * (b22 * b33 - b23 * b32)) +
              b13 * (-(b12 * (b21 * b33 - b23 * b31)) + b13 * (b21 * b32 - b22 * b31)) := by
                dsimp [det3, b11, b12, b13, b21, b22, b23, b31, b32, b33]
                simp only [sub_eq_add_neg, left_distrib, mul_neg]
                have q1 : B.m02 * (B.m00 * (B.m11 * B.m22)) = B.m00 * (B.m02 * (B.m11 * B.m22)) := by ac_rfl
                have q2 : B.m02 * (B.m00 * (B.m12 * B.m21)) = B.m00 * (B.m02 * (B.m12 * B.m21)) := by ac_rfl
                rw [q1, q2]; ac_rfl
          _ = b11 * 0 + b13 * 0 := by rw [h1, h2]
          _ = 0 := by rw [mul_zero, mul_zero, add_zero]
      rcases mul_eq_zero.mp hdet0 with h | h
      · exact hb13 h
      · exact hdet h
    -- Explicit non-zero solution: x0 = 0, x1 = -a1 / a2 ≠ 0, x2 = -b12 * x1 / b13
    let x1 : K := -(a1 / a2)
    let x2 : K := -(b12 * x1) / b13
    have hx1_ne : x1 ≠ 0 := neg_ne_zero (div_ne_zero ha1_ne hb13)
    refine ⟨⟨0, x1, x2⟩, ?_, ?_⟩
    · intro h; injection h with _ h1 _; exact hx1_ne h1
    · simp only [matVec, zero_mul, mul_zero, zero_add]
      have hx2_eq : b13 * x2 = -(b12 * x1) := div_mul_cancel hb13
      have hr0 : 0 = b12 * x1 + b13 * x2 := by rw [hx2_eq, add_right_neg]
      have hr1 : x1 * x1 = b22 * x1 + b23 * x2 := by
        apply mul_left_cancel hb13
        have hmul : a2 * x1 = -a1 := by dsimp [x1]; rw [mul_neg, div_mul_cancel hb13]
        calc b13 * (x1 * x1)
            = (a2 * x1) * x1 := by dsimp [a2]; ac_rfl
          _ = (-a1) * x1 := by rw [hmul]
          _ = b13 * (b22 * x1) + b23 * (-(b12 * x1)) := by
                dsimp [a1]
                simp only [sub_eq_add_neg, neg_add, neg_neg, right_distrib, neg_mul, mul_neg]
                have t1 : b12 * b23 * x1 = b23 * (b12 * x1) := by ac_rfl
                have t2 : b13 * b22 * x1 = b13 * (b22 * x1) := by ac_rfl
                rw [t1, t2]; ac_rfl
          _ = b13 * (b22 * x1 + b23 * x2) := by
                rw [← hx2_eq, left_distrib]; congr 1; ac_rfl
      have hr2 : x2 * x2 = b32 * x1 + b33 * x2 := by
        apply mul_left_cancel (mul_ne_zero hb13 hb13)
        have hmul : a2 * x1 = -a1 := by dsimp [x1]; rw [mul_neg, div_mul_cancel hb13]
        have hL : (b13 * b13) * (x2 * x2) = (b12 * x1) * (b12 * x1) := by
          calc (b13 * b13) * (x2 * x2) = (b13 * x2) * (b13 * x2) := by ac_rfl
            _ = (-(b12 * x1)) * (-(b12 * x1)) := by rw [hx2_eq]
            _ = (b12 * x1) * (b12 * x1) := neg_mul_neg _ _
        have hR : (b13 * b13) * (b32 * x1 + b33 * x2) = -(d1_0 * x1) := by
          rw [left_distrib]
          calc b13 * b13 * (b32 * x1) + b13 * b13 * (b33 * x2)
              = b13 * b13 * b32 * x1 + b13 * b33 * (b13 * x2) := by congr 1 <;> ac_rfl
            _ = b13 * b13 * b32 * x1 + b13 * b33 * (-(b12 * x1)) := by rw [hx2_eq]
            _ = -(d1_0 * x1) := by
                  dsimp [d1_0]
                  simp only [sub_eq_add_neg, neg_add, neg_neg, right_distrib, neg_mul, mul_neg]
                  have t1 : b13 * b33 * (b12 * x1) = b12 * b13 * b33 * x1 := by ac_rfl
                  rw [t1]; ac_rfl
        rw [hL, hR]
        -- Show (b12*x1)^2 = -d1_0*x1, i.e., a2 * (d2*x1 + d1_0) = 0 (since lin_res = a2*d1_0 - a1*d2 = 0)!
        apply mul_left_cancel hb13
        have hzero : b13 * ((b12 * x1) * (b12 * x1)) - b13 * (-(d1_0 * x1)) = x1 * lin_res := by
          have s1 : b13 * ((b12 * x1) * (b12 * x1)) = d2 * (a2 * x1) * x1 := by dsimp [a2, d2]; ac_rfl
          have s2 : b13 * (-(d1_0 * x1)) = -(a2 * d1_0 * x1) := by dsimp [a2]; rw [mul_neg]; congr 1; ac_rfl
          rw [s1, s2, sub_eq_add_neg, neg_neg, hmul]
          dsimp [lin_res]
          have hfin : ∀ u v w z : K, u * (-v) * z + w * z = z * (w - v * u) := by
            intro u v w z
            rw [mul_neg, neg_mul, mul_sub, sub_eq_add_neg]
            have p1 : u * v * z = z * (v * u) := by ac_rfl
            have p2 : w * z = z * w := by ac_rfl
            rw [p1, p2]; ac_rfl
          exact hfin d2 a1 (a2 * d1_0) x1
        exact sub_eq_zero.mp (by rw [hzero, hlin, mul_zero])
      rw [← hr0, ← hr1, ← hr2]
  · -- Subcase 2b: lin_res ≠ 0!
    -- Build the degree-7 polynomial Q(x1) = x1 * U(x1)^2 - V(x1) * W(x1)
    -- where U(x1) = a2 * td0(x1) - d2 * ta0(x1)  [degree 3, leading coeff a2 = b13]
    --       V(x1) = a2 * d1(x1) - a1 * d2        [degree ≤ 2]
    --       W(x1) = a1 * td0(x1) - ta0(x1) * d1(x1) [degree ≤ 3]
    let p_ta0 : List K := [ta0_0, ta0_1]
    let p_d1 : List K := [d1_0, d1_1, d1_2]
    let p_td0 : List K := [td0_0, td0_1, td0_2, td0_3]
    let p_U : List K := polyAdd (polyScale a2 p_td0) (polyScale (-d2) p_ta0)
    let p_V : List K := polyAdd (polyScale a2 p_d1) [-(a1 * d2)]
    let p_W : List K := polyAdd (polyScale a1 p_td0) (polyScale (-1) (polyMul p_ta0 p_d1))
    let p_U2 : List K := polyMul p_U p_U
    let p_VW : List K := polyMul p_V p_W
    let p_Q : List K := polyAdd (0 :: p_U2) (polyScale (-1) p_VW)
    -- Check length and leading coeff of p_U, p_U2, p_VW, p_Q!
    have hpU_eval : ∀ t : K, polyEval p_U t = a2 * polyEval p_td0 t - d2 * polyEval p_ta0 t := by
      intro t; simp only [p_U, polyEval_add, polyEval_scale, neg_mul, sub_eq_add_neg]
    have hpV_eval : ∀ t : K, polyEval p_V t = a2 * polyEval p_d1 t - a1 * d2 := by
      intro t; simp only [p_V, polyEval_add, polyEval_scale, polyEval, mul_zero, add_zero, sub_eq_add_neg]
    have hpW_eval : ∀ t : K, polyEval p_W t = a1 * polyEval p_td0 t - polyEval p_ta0 t * polyEval p_d1 t := by
      intro t; simp only [p_W, polyEval_add, polyEval_scale, polyEval_mul, neg_one_mul, sub_eq_add_neg]
    have hpQ_eval : ∀ t : K, polyEval p_Q t =
        t * (polyEval p_U t * polyEval p_U t) - polyEval p_V t * polyEval p_W t := by
      intro t
      simp only [p_Q, p_U2, p_VW, polyEval_add, polyEval_scale, polyEval_mul, polyEval,
                 zero_add, neg_one_mul, sub_eq_add_neg]
    -- Compute p_U explicitly as a 4-element list to get its length = 4 and last = a2:
    have hpU_eq : p_U = [a2 * td0_0 + (-d2) * ta0_0, a2 * td0_1 + (-d2) * ta0_1, a2 * td0_2, a2 * td0_3] := rfl
    have hpU_len : p_U.length = 4 := by rw [hpU_eq]; rfl
    -- Compute length of p_U2 = 7 and last = (a2 * td0_3) * (a2 * td0_3) = b13 * b13!
    have hpU2_len : p_U2.length = 7 := by dsimp [p_U2]; rw [hpU_eq]; rfl
    have hpU2_ne : p_U2 ≠ [] := by intro h; rw [h] at hpU2_len; exact Nat.noConfusion hpU2_len
    have hpU2_last : p_U2.getLast hpU2_ne = b13 * b13 := by
      have hval : p_U2.getLast hpU2_ne = (a2 * td0_3) * (a2 * td0_3) := rfl
      rw [hval]; dsimp [a2, td0_3]; rw [mul_one]
    have hlt_len : (polyScale (-1) p_VW).length < (0 :: p_U2).length := by
      rw [polyScale_length, List.length_cons, hpU2_len]
      dsimp [p_VW]
      have hV : p_V.length = 3 := rfl
      have hW : p_W.length = 4 := rfl
      have hle := polyMul_length_le p_V p_W
      omega
    have hpQ_len : p_Q.length = 8 := by
      dsimp [p_Q]; rw [polyAdd_length, List.length_cons, hpU2_len]
      have hlt := hlt_len
      rw [List.length_cons, hpU2_len] at hlt
      omega
    have hpQ_ne : p_Q ≠ [] := by intro h; rw [h] at hpQ_len; exact Nat.noConfusion hpQ_len
    have hpU2_cons_ne : (0 :: p_U2) ≠ [] := List.cons_ne_nil _ _
    have hpQ_last : p_Q.getLast hpQ_ne = b13 * b13 := by
      have h1 := polyAdd_getLast_of_lt hlt_len hpU2_cons_ne hpQ_ne
      rw [show p_Q = polyAdd (0 :: p_U2) (polyScale (-1) p_VW) from rfl] at *
      rw [h1, List.getLast_cons hpU2_ne]
      exact hpU2_last
    have hpQ_root := AlgClosedField.exists_root p_Q (by rw [hpQ_len]; exact Nat.le_add_left 2 6)
      (by rw [hpQ_last]; exact mul_ne_zero hb13 hb13)
    rcases hpQ_root with ⟨x0, hx0⟩
    -- Prove x0 ≠ 0 by computing polyEval p_Q 0 = b13^2 * det3 B * lin_res ≠ 0!
    have hx0_ne : x0 ≠ 0 := by
      intro hz; subst hz
      rw [hpQ_eval, zero_mul, zero_sub, neg_eq_zero] at hx0
      have hV0 : polyEval p_V 0 = lin_res := by
        rw [hpV_eval]; dsimp [p_d1, lin_res]; simp only [polyEval, zero_mul, add_zero]
      have hW0 : polyEval p_W 0 = -(b13 * b13 * det3 B) := by
        rw [hpW_eval]; dsimp [p_td0, p_ta0, p_d1]
        simp only [polyEval, zero_mul, add_zero]
        -- -(a1 * td0_0 - ta0_0 * d1_0) = b13^2 * det3 B!
        dsimp [a1, td0_0, ta0_0, d1_0, det3, b11, b12, b13, b21, b22, b23, b31, b32, b33]
        -- Expand both sides and cancel the 2 canceling terms b11*b12*b13*b23*b33!
        have h1 : (b12 * b23 - b13 * b22) * (b11 * b13 * b33 - b13 * b13 * b31) -
                  (b11 * b23 - b13 * b21) * (b12 * b13 * b33 - b13 * b13 * b32) =
                  -(b13 * b13 * (b11 * (b22 * b33 - b23 * b32) -
                    b12 * (b21 * b33 - b23 * b31) + b13 * (b21 * b32 - b22 * b31))) := by
          simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_neg,
                     mul_neg, neg_mul]
          have c1 : b12 * b23 * (b11 * b13 * b33) = b11 * b23 * (b12 * b13 * b33) := by ac_rfl
          have c2 : b12 * b23 * (b13 * b13 * b31) = b13 * b13 * (b12 * (b23 * b31)) := by ac_rfl
          have c3 : b13 * b22 * (b11 * b13 * b33) = b13 * b13 * (b11 * (b22 * b33)) := by ac_rfl
          have c4 : b13 * b22 * (b13 * b13 * b31) = b13 * b13 * (b13 * (b22 * b31)) := by ac_rfl
          have c5 : b11 * b23 * (b13 * b13 * b32) = b13 * b13 * (b11 * (b23 * b32)) := by ac_rfl
          have c6 : b13 * b21 * (b12 * b13 * b33) = b13 * b13 * (b12 * (b21 * b33)) := by ac_rfl
          have c7 : b13 * b21 * (b13 * b13 * b32) = b13 * b13 * (b13 * (b21 * b32)) := by ac_rfl
          rw [c1, c2, c3, c4, c5, c6, c7]
          generalize b11 * b23 * (b12 * b13 * b33) = X
          generalize b13 * b13 * (b12 * (b23 * b31)) = y1
          generalize b13 * b13 * (b11 * (b22 * b33)) = y2
          generalize b13 * b13 * (b13 * (b22 * b31)) = y3
          generalize b13 * b13 * (b11 * (b23 * b32)) = y4
          generalize b13 * b13 * (b12 * (b21 * b33)) = y5
          generalize b13 * b13 * (b13 * (b21 * b32)) = y6
          calc X + -y2 + (-y1 + y3) + (-X + y5 + (y4 + -y6))
              = (X + -X) + (-y2 + y4 + (y5 + -y1) + (-y6 + y3)) := by ac_rfl
            _ = -y2 + y4 + (y5 + -y1) + (-y6 + y3) := by rw [add_right_neg, zero_add]
        exact h1
      rw [hV0, hW0] at hx0
      rcases mul_eq_zero.mp hx0 with h | h
      · exact hlin h
      · rw [neg_eq_zero] at h
        exact mul_ne_zero (mul_ne_zero hb13 hb13) hdet h
    -- Now at x0 ≠ 0, polyEval p_Q x0 = 0 implies the Sylvester resultant of P2(x0, ·) and P3(x0, ·) is 0!
    let a0 : K := x0 * polyEval p_ta0 x0
    let d1 : K := polyEval p_d1 x0
    let d0 : K := x0 * polyEval p_td0 x0
    have hres0 : (a2 * d0 - a0 * d2) * (a2 * d0 - a0 * d2) -
                 (a2 * d1 - a1 * d2) * (a1 * d0 - a0 * d1) = 0 := by
      have hrel : (a2 * d0 - a0 * d2) * (a2 * d0 - a0 * d2) -
                  (a2 * d1 - a1 * d2) * (a1 * d0 - a0 * d1) =
                  x0 * polyEval p_Q x0 := by
        rw [hpQ_eval, hpU_eval, hpV_eval, hpW_eval]
        dsimp [a0, d1, d0]
        have h1 : a2 * (x0 * polyEval p_td0 x0) - x0 * polyEval p_ta0 x0 * d2 =
                  x0 * (a2 * polyEval p_td0 x0 - d2 * polyEval p_ta0 x0) := by
          rw [mul_sub]; congr 1 <;> ac_rfl
        have h2 : a1 * (x0 * polyEval p_td0 x0) - x0 * polyEval p_ta0 x0 * polyEval p_d1 x0 =
                  x0 * (a1 * polyEval p_td0 x0 - polyEval p_ta0 x0 * polyEval p_d1 x0) := by
          rw [mul_sub]; congr 1 <;> ac_rfl
        have h3 : (x0 * (a2 * polyEval p_td0 x0 - d2 * polyEval p_ta0 x0)) *
                  (x0 * (a2 * polyEval p_td0 x0 - d2 * polyEval p_ta0 x0)) =
                  x0 * (x0 * ((a2 * polyEval p_td0 x0 - d2 * polyEval p_ta0 x0) *
                              (a2 * polyEval p_td0 x0 - d2 * polyEval p_ta0 x0))) := by ac_rfl
        have h4 : (a2 * polyEval p_d1 x0 - a1 * d2) *
                  (x0 * (a1 * polyEval p_td0 x0 - polyEval p_ta0 x0 * polyEval p_d1 x0)) =
                  x0 * ((a2 * polyEval p_d1 x0 - a1 * d2) *
                        (a1 * polyEval p_td0 x0 - polyEval p_ta0 x0 * polyEval p_d1 x0)) := by ac_rfl
        rw [h1, h2, h3, h4, ← mul_sub]
      rw [hrel, hx0, mul_zero]
    -- Apply quad_common_root_of_res_zero to get common root x1!
    rcases quad_common_root_of_res_zero hb13 hres0 with ⟨x1, hP2, hP3⟩
    let x2 : K := (x0 * x0 - b11 * x0 - b12 * x1) / b13
    refine ⟨⟨x0, x1, x2⟩, ?_, ?_⟩
    · intro h; injection h with h0 _ _; exact hx0_ne h0
    · have hx2_eq : b13 * x2 = x0 * x0 - b11 * x0 - b12 * x1 := div_mul_cancel hb13
      have hr0 : x0 * x0 = b11 * x0 + b12 * x1 + b13 * x2 := by
        rw [hx2_eq]; simp only [sub_eq_add_neg]
        calc x0 * x0 = x0 * x0 + (b11 * x0 + -(b11 * x0)) + (b12 * x1 + -(b12 * x1)) := by
              rw [add_right_neg, add_right_neg, add_zero, add_zero]
          _ = b11 * x0 + b12 * x1 + (x0 * x0 + -(b11 * x0) + -(b12 * x1)) := by ac_rfl
      have hr1 : x1 * x1 = b21 * x0 + b22 * x1 + b23 * x2 := by
        apply mul_left_cancel hb13
        apply sub_eq_zero.mp
        have hrel : b13 * (x1 * x1) - b13 * (b21 * x0 + b22 * x1 + b23 * x2) =
                    a2 * (x1 * x1) + a1 * x1 + a0 := by
          have hmul : b13 * (b23 * x2) = b23 * (x0 * x0 - b11 * x0 - b12 * x1) := by
            calc b13 * (b23 * x2) = b23 * (b13 * x2) := by ac_rfl
              _ = b23 * (x0 * x0 - b11 * x0 - b12 * x1) := by rw [hx2_eq]
          rw [left_distrib, left_distrib, hmul]
          dsimp [a2, a1, a0, p_ta0, ta0_0, ta0_1]
          simp only [polyEval, mul_zero, add_zero, sub_mul, mul_sub, left_distrib, right_distrib,
                     sub_eq_add_neg, neg_add, neg_neg, mul_neg, neg_mul]
          have t1 : b13 * (b21 * x0) = x0 * (b13 * b21) := by ac_rfl
          have t2 : b13 * (b22 * x1) = b13 * b22 * x1 := by ac_rfl
          have t3 : b23 * (x0 * x0) = x0 * (x0 * b23) := by ac_rfl
          have t4 : b23 * (b11 * x0) = x0 * (b11 * b23) := by ac_rfl
          have t5 : b23 * (b12 * x1) = b12 * b23 * x1 := by ac_rfl
          rw [t1, t2, t3, t4, t5]; ac_rfl
        rw [hrel]; exact hP2
      have hr2 : x2 * x2 = b31 * x0 + b32 * x1 + b33 * x2 := by
        apply mul_left_cancel (mul_ne_zero hb13 hb13)
        apply sub_eq_zero.mp
        have hrel : (b13 * b13) * (x2 * x2) - (b13 * b13) * (b31 * x0 + b32 * x1 + b33 * x2) =
                    d2 * (x1 * x1) + d1 * x1 + d0 := by
          have hL : (b13 * b13) * (x2 * x2) =
                    (x0 * x0 - b11 * x0 - b12 * x1) * (x0 * x0 - b11 * x0 - b12 * x1) := by
            calc (b13 * b13) * (x2 * x2) = (b13 * x2) * (b13 * x2) := by ac_rfl
              _ = _ := by rw [hx2_eq]
          have hR3 : (b13 * b13) * (b33 * x2) = b13 * b33 * (x0 * x0 - b11 * x0 - b12 * x1) := by
            calc (b13 * b13) * (b33 * x2) = b13 * b33 * (b13 * x2) := by ac_rfl
              _ = _ := by rw [hx2_eq]
          rw [hL, left_distrib, left_distrib, hR3]
          dsimp [d2, d1, d0, p_d1, p_td0, d1_0, d1_1, d1_2, td0_0, td0_1, td0_2, td0_3]
          simp only [polyEval, mul_zero, add_zero, mul_one, sub_mul, mul_sub, left_distrib, right_distrib,
                     sub_eq_add_neg, neg_add, neg_neg, mul_neg, neg_mul]
          have s1 : x0 * x0 * (x0 * x0) = x0 * (x0 * (x0 * x0)) := by ac_rfl
          have s2 : x0 * x0 * (b11 * x0) = x0 * (x0 * (x0 * b11)) := by ac_rfl
          have s3 : b11 * x0 * (x0 * x0) = x0 * (x0 * (x0 * b11)) := by ac_rfl
          have s4 : b11 * x0 * (b11 * x0) = x0 * (x0 * (b11 * b11)) := by ac_rfl
          have s5 : x0 * x0 * (b12 * x1) = x0 * (x0 * b12) * x1 := by ac_rfl
          have s6 : b12 * x1 * (x0 * x0) = x0 * (x0 * b12) * x1 := by ac_rfl
          have s7 : b11 * x0 * (b12 * x1) = x0 * (b11 * b12) * x1 := by ac_rfl
          have s8 : b12 * x1 * (b11 * x0) = x0 * (b11 * b12) * x1 := by ac_rfl
          have s9 : b12 * x1 * (b12 * x1) = b12 * b12 * (x1 * x1) := by ac_rfl
          have s10 : b13 * b13 * (b31 * x0) = x0 * (b13 * b13 * b31) := by ac_rfl
          have s11 : b13 * b13 * (b32 * x1) = b13 * b13 * b32 * x1 := by ac_rfl
          have s12 : b13 * b33 * (x0 * x0) = x0 * (x0 * (b13 * b33)) := by ac_rfl
          have s13 : b13 * b33 * (b11 * x0) = x0 * (b11 * b13 * b33) := by ac_rfl
          have s14 : b13 * b33 * (b12 * x1) = b12 * b13 * b33 * x1 := by ac_rfl
          rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
          ac_rfl
        rw [hrel]; exact hP3
      simp only [matVec]; rw [hr0, hr1, hr2]

/-- General 3D system: if `det3 B ≠ 0`, `x^(2) = B x` has a non-zero solution in `K^3`. -/
theorem exists_nonzero_sol_3d {B : Mat3 K} (hdet : det3 B ≠ 0) :
    ∃ x : Vec3 K, x ≠ vzero ∧ (⟨x.x0 * x.x0, x.x1 * x.x1, x.x2 * x.x2⟩ : Vec3 K) = matVec B x := by
  by_cases h02 : B.m02 ≠ 0
  · exact exists_nonzero_sol_3d_of_m02_ne_zero hdet h02
  by_cases h12 : B.m12 ≠ 0
  · -- Swap coordinates 0 and 1!
    let B' : Mat3 K := ⟨B.m11, B.m10, B.m12, B.m01, B.m00, B.m02, B.m21, B.m20, B.m22⟩
    have hdet' : det3 B' = det3 B := by
      dsimp [det3, B']
      simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
      have t1 : B.m11 * (B.m00 * B.m22) = B.m00 * (B.m11 * B.m22) := by ac_rfl
      have t2 : B.m11 * (B.m02 * B.m20) = B.m02 * (B.m11 * B.m20) := by ac_rfl
      have t3 : B.m10 * (B.m01 * B.m22) = B.m01 * (B.m10 * B.m22) := by ac_rfl
      have t4 : B.m10 * (B.m02 * B.m21) = B.m02 * (B.m10 * B.m21) := by ac_rfl
      have t5 : B.m12 * (B.m01 * B.m20) = B.m01 * (B.m12 * B.m20) := by ac_rfl
      have t6 : B.m12 * (B.m00 * B.m21) = B.m00 * (B.m12 * B.m21) := by ac_rfl
      rw [t1, t2, t3, t4, t5, t6]; ac_rfl
    have hdet'_ne : det3 B' ≠ 0 := by rw [hdet']; exact hdet
    rcases exists_nonzero_sol_3d_of_m02_ne_zero hdet'_ne h12 with ⟨y, hy_ne, hy_eq⟩
    refine ⟨⟨y.x1, y.x0, y.x2⟩, ?_, ?_⟩
    · intro h; injection h with h1 h0 h2
      exact hy_ne (by cases y; simp only at h0 h1 h2; subst h0; subst h1; subst h2; rfl)
    · simp only [matVec, B'] at hy_eq ⊢
      injection hy_eq with e0 e1 e2
      congr 1
      · rw [e1]; ac_rfl
      · rw [e0]; ac_rfl
      · rw [e2]; ac_rfl
  · -- Both B.m02 = 0 and B.m12 = 0! Then det3 B = (B.m00*B.m11 - B.m01*B.m10) * B.m22 ≠ 0!
    have z02 : B.m02 = 0 := Classical.not_not.mp h02
    have z12 : B.m12 = 0 := Classical.not_not.mp h12
    have hdet_split : det3 B = (B.m00 * B.m11 - B.m01 * B.m10) * B.m22 := by
      dsimp [det3]; rw [z02, z12]
      simp only [zero_mul, sub_zero, add_zero, sub_mul]; ac_rfl
    rw [hdet_split] at hdet
    have hdet2 : B.m00 * B.m11 - B.m01 * B.m10 ≠ 0 := fun h => hdet (by rw [h, zero_mul])
    rcases exists_nonzero_sol_2d hdet2 with ⟨x0, x1, hne, heq0, heq1⟩
    -- Solve x2^2 - B.m22 * x2 - (B.m20 * x0 + B.m21 * x1) = 0 for x2!
    rcases exists_root_quad 1 (-B.m22) (-(B.m20 * x0 + B.m21 * x1)) one_ne_zero with ⟨x2, hx2⟩
    refine ⟨⟨x0, x1, x2⟩, ?_, ?_⟩
    · intro h; injection h with h0 h1 _
      rcases hne with hne | hne; exact hne h0; exact hne h1
    · simp only [matVec, z02, z12, zero_mul, add_zero]
      congr 1
      · rw [one_mul, neg_mul] at hx2
        apply sub_eq_zero.mp
        calc x2 * x2 - (B.m20 * x0 + B.m21 * x1 + B.m22 * x2)
            = -(B.m20 * x0 + B.m21 * x1) + -(B.m22 * x2) + x2 * x2 := by
                simp only [sub_eq_add_neg, neg_add]; ac_rfl
          _ = 0 := hx2

/-- Every 3-dimensional perfect evolution algebra (`det3 A ≠ 0`) over an algebraically closed field
    has a non-zero idempotent! -/
theorem exists_nonzero_idemp_of_det_ne_zero {A : Mat3 K} (hdet : det3 A ≠ 0) :
    ∃ x : Vec3 K, x ≠ vzero ∧ IsIdempotent A x := by
  have hdet_inv : det3 (matInv3 A) ≠ 0 := det3_inv3_ne_zero hdet
  rcases exists_nonzero_sol_3d hdet_inv with ⟨x, hx_ne, hx_eq⟩
  refine ⟨x, hx_ne, ?_⟩
  dsimp [IsIdempotent, evolMul]
  rw [hx_eq, ← matVec_mul, matMul_inv3 hdet, matVec_id]

end PerfectIdemp3

/-! ## Section 4: Part 1 of Question 9 (Dimension 3) — `A^(∞) = A^2 ≅ W_0` -/

section Dim3IsoW0
variable {K : Type u} [AlgClosedField K]

def col0 (A : Mat3 K) : Vec3 K := ⟨A.m00, A.m10, A.m20⟩
def col1 (A : Mat3 K) : Vec3 K := ⟨A.m01, A.m11, A.m21⟩
def col2 (A : Mat3 K) : Vec3 K := ⟨A.m02, A.m12, A.m22⟩

theorem evolMul_eq_cols (A : Mat3 K) (x y : Vec3 K) :
    evolMul A x y = vadd (vadd (vsmul (x.x0 * y.x0) (col0 A))
                               (vsmul (x.x1 * y.x1) (col1 A)))
                         (vsmul (x.x2 * y.x2) (col2 A)) := by
  cases A; cases x; cases y
  simp only [evolMul, matVec, vadd, vsmul, col0, col1, col2]
  congr 1 <;> (congr 1; congr 1; ac_rfl; ac_rfl; ac_rfl)

theorem derived1_iff_cols (A : Mat3 K) (z : Vec3 K) :
    derived A 1 z ↔ ∃ c0 c1 c2 : K,
      z = vadd (vadd (vsmul c0 (col0 A)) (vsmul c1 (col1 A))) (vsmul c2 (col2 A)) := by
  constructor
  · intro hz
    induction hz with
    | zero =>
      refine ⟨0, 0, 0, ?_⟩
      simp only [vsmul_zero, vadd_vzero]
    | of h =>
      rcases h with ⟨x, y, _, _, rfl⟩
      exact ⟨x.x0 * y.x0, x.x1 * y.x1, x.x2 * y.x2, evolMul_eq_cols A x y⟩
    | add _ _ ih1 ih2 =>
      rcases ih1 with ⟨a0, a1, a2, rfl⟩
      rcases ih2 with ⟨b0, b1, b2, rfl⟩
      refine ⟨a0 + b0, a1 + b1, a2 + b2, ?_⟩
      simp only [add_vsmul]
      cases col0 A; cases col1 A; cases col2 A
      simp only [vadd, vsmul]
      congr 1 <;> ac_rfl
    | smul c _ ih =>
      rcases ih with ⟨a0, a1, a2, rfl⟩
      refine ⟨c * a0, c * a1, c * a2, ?_⟩
      simp only [vsmul_vadd, vsmul_vsmul]
  · rintro ⟨c0, c1, c2, rfl⟩
    have hc0 : derived A 1 (col0 A) := by
      apply LinSpan.of
      refine ⟨e0, e0, trivial, trivial, ?_⟩
      rw [evolMul_eq_cols]
      simp only [e0, mul_one, mul_zero, vsmul_one, vsmul_zero, vadd_vzero]
    have hc1 : derived A 1 (col1 A) := by
      apply LinSpan.of
      refine ⟨e1, e1, trivial, trivial, ?_⟩
      rw [evolMul_eq_cols]
      simp only [e1, mul_one, mul_zero, vsmul_one, vsmul_zero, vadd_vzero, vzero_vadd]
    have hc2 : derived A 1 (col2 A) := by
      apply LinSpan.of
      refine ⟨e2, e2, trivial, trivial, ?_⟩
      rw [evolMul_eq_cols]
      simp only [e2, mul_one, mul_zero, vsmul_one, vsmul_zero, vadd_vzero, vzero_vadd]
    exact LinSpan.add (LinSpan.add (LinSpan.smul c0 hc0) (LinSpan.smul c1 hc1)) (LinSpan.smul c2 hc2)

/-- If a subspace `U` is contained in `span(u)` (1-dimensional) and closed under `evolMul A`,
    then `A` cannot be both idempotent-free and non-solvable (when `derived A k ⊆ U`). -/
theorem not_both_of_derived_le_span1 {A : Mat3 K} {k : Nat} {u : Vec3 K}
    (hfree : IdempotentFree A) (hnsolv : ¬ IsSolvable A)
    (hsub : ∀ x, derived A k x → ∃ c : K, x = vsmul c u)
    (hu_in : derived A k u ∨ u = vzero) : False := by
  rcases hu_in with hu | rfl
  · -- Since u ∈ derived A k, u*u ∈ derived A (k+1) ⊆ derived A k?
    -- Actually, we just need u*u = λ • u for some λ : K!
    -- Wait: let's pass `hu_sq : ∃ lam : K, evolMul A u u = vsmul lam u` directly in a cleaner lemma!
    -- For k ≥ 1, derived A (k+1) ⊆ derived A k: let's prove `derived_mono`!
    have hmono : ∀ n x, derived A (n + 1) x → derived A n x := by
      intro n
      induction n with
      | zero => intro _ _; trivial
      | succ m ih =>
        intro x hx
        induction hx with
        | zero => exact LinSpan.zero
        | of h =>
          rcases h with ⟨a, b, ha, hb, rfl⟩
          exact LinSpan.of ⟨a, b, ih a ha, ih b hb, rfl⟩
        | add _ _ iha ihb => exact LinSpan.add iha ihb
        | smul c _ iha => exact LinSpan.smul c iha
    have hu2 : derived A k (evolMul A u u) := hmono k _ (LinSpan.of ⟨u, u, hu, hu, rfl⟩)
    rcases hsub _ hu2 with ⟨lam, hlam⟩
    by_cases hlam0 : lam = 0
    · -- u^2 = 0 => derived A (k+1) = {0} => IsSolvable A!
      rw [hlam0, vsmul_zero] at hlam
      apply hnsolv
      refine ⟨k + 1, ?_⟩
      intro x hx
      induction hx with
      | zero => rfl
      | of h =>
        rcases h with ⟨a, b, ha, hb, rfl⟩
        rcases hsub a ha with ⟨ca, rfl⟩
        rcases hsub b hb with ⟨cb, rfl⟩
        rw [evolMul_vsmul_left, evolMul_vsmul_right, hlam, vsmul_vzero, vsmul_vzero]
      | add _ _ iha ihb => rw [iha, ihb, vadd_vzero]
      | smul c _ iha => rw [iha, vsmul_vzero]
    · -- lam ≠ 0 => (lam⁻¹) • u is an idempotent, so u = 0 => derived A k = {0} => IsSolvable A!
      have hidemp : IsIdempotent A (vsmul (Field.inv lam) u) := by
        dsimp [IsIdempotent]
        rw [evolMul_vsmul_left, evolMul_vsmul_right, hlam, vsmul_vsmul, vsmul_vsmul]
        congr 1
        calc Field.inv lam * Field.inv lam * lam
            = Field.inv lam * (Field.inv lam * lam) := mul_assoc _ _ _
          _ = Field.inv lam * 1 := by rw [inv_mul_cancel hlam0]
          _ = Field.inv lam := mul_one _
      have huz : vsmul (Field.inv lam) u = vzero := hfree _ hidemp
      have hu0 : u = vzero := by
        have := congrArg (vsmul lam) huz
        rw [vsmul_vsmul, mul_inv_cancel hlam0, vsmul_one, vsmul_vzero] at this
        exact this
      apply hnsolv
      refine ⟨k, ?_⟩
      intro x hx
      rcases hsub x hx with ⟨c, rfl⟩
      rw [hu0, vsmul_vzero]
  · apply hnsolv
    refine ⟨k, ?_⟩
    intro x hx
    rcases hsub x hx with ⟨c, rfl⟩
    rw [vsmul_vzero]

theorem derived_mono (A : Mat3 K) : ∀ n x, derived A (n + 1) x → derived A n x := by
  intro n
  induction n with
  | zero => intro _ _; trivial
  | succ m ih =>
    intro x hx
    induction hx with
    | zero => exact LinSpan.zero
    | of h =>
      rcases h with ⟨a, b, ha, hb, rfl⟩
      exact LinSpan.of ⟨a, b, ih a ha, ih b hb, rfl⟩
    | add _ _ iha ihb => exact LinSpan.add iha ihb
    | smul c _ iha => exact LinSpan.smul c iha

/-- If `A` is idempotent-free and non-solvable, then `derived A 1` has a 2-element basis `u1, u2`. -/
theorem exists_basis2_derived1 {A : Mat3 K} (hfree : IdempotentFree A) (hnsolv : ¬ IsSolvable A) :
    ∃ u1 u2 : Vec3 K, LinIndep2 u1 u2 ∧
      (∀ x, derived A 1 x ↔ ∃ a b : K, x = vadd (vsmul a u1) (vsmul b u2)) := by
  -- Step 1: det3 A = 0 (otherwise A is perfect and has a non-zero idempotent).
  have hdet0 : det3 A = 0 := Classical.byContradiction fun hne => by
    rcases exists_nonzero_idemp_of_det_ne_zero hne with ⟨x, hx_ne, hx_id⟩
    exact hx_ne (hfree x hx_id)
  -- Step 2: By exists_kernel_of_det3_eq_zero, the 3 columns of A are linearly dependent,
  -- so derived A 1 is spanned by at most 2 of the columns!
  rcases exists_kernel_of_det3_eq_zero hdet0 with ⟨v, hv_ne, hv_ker⟩
  have hdep : vadd (vadd (vsmul v.x0 (col0 A)) (vsmul v.x1 (col1 A))) (vsmul v.x2 (col2 A)) = vzero := by
    cases A with | mk m00 m01 m02 m10 m11 m12 m20 m21 m22 =>
    cases v with | mk x0 x1 x2 =>
    simp only [matVec, vzero, vadd, vsmul, col0, col1, col2] at hv_ker ⊢
    injection hv_ker with r0 r1 r2
    have h0 : x0 * m00 + x1 * m01 + x2 * m02 = 0 := by rw [mul_comm x0, mul_comm x1, mul_comm x2]; exact r0
    have h1 : x0 * m10 + x1 * m11 + x2 * m12 = 0 := by rw [mul_comm x0, mul_comm x1, mul_comm x2]; exact r1
    have h2 : x0 * m20 + x1 * m21 + x2 * m22 = 0 := by rw [mul_comm x0, mul_comm x1, mul_comm x2]; exact r2
    rw [h0, h1, h2]
  -- Extract two spanning vectors u1, u2 from {col0, col1, col2}
  have hspan2 : ∃ u1 u2 : Vec3 K,
      ∀ x, derived A 1 x ↔ ∃ a b : K, x = vadd (vsmul a u1) (vsmul b u2) := by
    have hcol0_in : derived A 1 (col0 A) :=
      (derived1_iff_cols A _).mpr ⟨1, 0, 0, by simp only [vsmul_one, vsmul_zero, vadd_vzero]⟩
    have hcol1_in : derived A 1 (col1 A) :=
      (derived1_iff_cols A _).mpr ⟨0, 1, 0, by simp only [vsmul_one, vsmul_zero, vadd_vzero, vzero_vadd]⟩
    have hcol2_in : derived A 1 (col2 A) :=
      (derived1_iff_cols A _).mpr ⟨0, 0, 1, by simp only [vsmul_one, vsmul_zero, vadd_vzero, vzero_vadd]⟩
    have hmk : ∀ (u1 u2 w : Vec3 K) (d1 d2 : K),
        derived A 1 u1 → derived A 1 u2 →
        w = vadd (vsmul d1 u1) (vsmul d2 u2) →
        (∀ x, derived A 1 x ↔ ∃ a b c : K, x = vadd (vadd (vsmul a u1) (vsmul b u2)) (vsmul c w)) →
        ∀ x, derived A 1 x ↔ ∃ a b : K, x = vadd (vsmul a u1) (vsmul b u2) := by
      intro u1 u2 w d1 d2 hu1 hu2 hw hiff x
      constructor
      · intro hx
        rcases (hiff x).mp hx with ⟨a, b, c, rfl⟩
        refine ⟨a + c * d1, b + c * d2, ?_⟩
        rw [hw, vsmul_vadd, vsmul_vsmul, vsmul_vsmul, add_vsmul, add_vsmul]
        cases u1; cases u2; simp only [vadd, vsmul]; congr 1 <;> ac_rfl
      · rintro ⟨a, b, rfl⟩
        exact LinSpan.add (LinSpan.smul a hu1) (LinSpan.smul b hu2)
    have hsolve : ∀ (a b c : K) (u1 u2 u3 : Vec3 K),
        c ≠ 0 → vadd (vadd (vsmul a u1) (vsmul b u2)) (vsmul c u3) = vzero →
        u3 = vadd (vsmul (-(a / c)) u1) (vsmul (-(b / c)) u2) := by
      intro a b c u1 u2 u3 hc hsum
      cases u1; cases u2; cases u3
      simp only [vadd, vsmul, vzero] at hsum ⊢
      injection hsum with e0 e1 e2
      have s : ∀ p q r : K, a * p + b * q + c * r = 0 → r = -(a / c) * p + -(b / c) * q := by
        intro p q r h
        apply mul_left_cancel hc
        have h1 : c * (-(a / c) * p + -(b / c) * q) = -(a * p + b * q) := by
          rw [left_distrib, neg_mul, neg_mul, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
              div_mul_cancel hc, div_mul_cancel hc, neg_add]
        rw [h1]
        symm; apply neg_eq_of_add_eq_zero; exact h
      rw [s _ _ _ e0, s _ _ _ e1, s _ _ _ e2]
    by_cases hx2 : v.x2 ≠ 0
    · refine ⟨col0 A, col1 A, hmk (col0 A) (col1 A) (col2 A) (-(v.x0 / v.x2)) (-(v.x1 / v.x2))
        hcol0_in hcol1_in (hsolve _ _ _ _ _ _ hx2 hdep) (derived1_iff_cols A)⟩
    by_cases hx1 : v.x1 ≠ 0
    · have hdep' : vadd (vadd (vsmul v.x0 (col0 A)) (vsmul v.x2 (col2 A))) (vsmul v.x1 (col1 A)) = vzero := by
        rw [← hdep]; cases col0 A; cases col1 A; cases col2 A; simp only [vadd, vsmul]; congr 1 <;> ac_rfl
      refine ⟨col0 A, col2 A, hmk (col0 A) (col2 A) (col1 A) (-(v.x0 / v.x1)) (-(v.x2 / v.x1))
        hcol0_in hcol2_in (hsolve _ _ _ _ _ _ hx1 hdep') ?_⟩
      intro x; rw [derived1_iff_cols]; constructor
      · rintro ⟨a, b, c, rfl⟩; refine ⟨a, c, b, ?_⟩
        cases col0 A; cases col1 A; cases col2 A; simp only [vadd, vsmul]; congr 1 <;> ac_rfl
      · rintro ⟨a, c, b, rfl⟩; refine ⟨a, b, c, ?_⟩
        cases col0 A; cases col1 A; cases col2 A; simp only [vadd, vsmul]; congr 1 <;> ac_rfl
    · have hx0 : v.x0 ≠ 0 := by
        intro z0
        have z1 : v.x1 = 0 := Classical.not_not.mp hx1
        have z2 : v.x2 = 0 := Classical.not_not.mp hx2
        exact hv_ne (by cases v; simp only at z0 z1 z2; subst z0; subst z1; subst z2; rfl)
      have hdep' : vadd (vadd (vsmul v.x1 (col1 A)) (vsmul v.x2 (col2 A))) (vsmul v.x0 (col0 A)) = vzero := by
        rw [← hdep]; cases col0 A; cases col1 A; cases col2 A; simp only [vadd, vsmul]; congr 1 <;> ac_rfl
      refine ⟨col1 A, col2 A, hmk (col1 A) (col2 A) (col0 A) (-(v.x1 / v.x0)) (-(v.x2 / v.x0))
        hcol1_in hcol2_in (hsolve _ _ _ _ _ _ hx0 hdep') ?_⟩
      intro x; rw [derived1_iff_cols]; constructor
      · rintro ⟨a, b, c, rfl⟩; refine ⟨b, c, a, ?_⟩
        cases col0 A; cases col1 A; cases col2 A; simp only [vadd, vsmul]; congr 1 <;> ac_rfl
      · rintro ⟨b, c, a, rfl⟩; refine ⟨a, b, c, ?_⟩
        cases col0 A; cases col1 A; cases col2 A; simp only [vadd, vsmul]; congr 1 <;> ac_rfl
  -- Step 3: u1 and u2 MUST be linearly independent (otherwise derived A 1 is ≤ 1D)!
  rcases hspan2 with ⟨u1, u2, hspan⟩
  refine ⟨u1, u2, ?_, hspan⟩
  intro a b hab
  apply Classical.byContradiction
  intro hnot
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · right; intro hb; exact hnot ⟨ha, hb⟩
    · exact Or.inl ha
  rcases hne with ha | hb
  · -- u1 = -(b/a) • u2, so derived A 1 ⊆ span(u2)!
    have hu1 : u1 = vsmul (-(b / a)) u2 := by
      cases u1; cases u2; simp only [vadd, vsmul, vzero] at hab ⊢
      injection hab with e0 e1 e2
      have s : ∀ p q : K, a * p + b * q = 0 → p = -(b / a) * q := by
        intro p q h; apply mul_left_cancel ha
        rw [neg_mul, mul_neg, ← mul_assoc, div_mul_cancel ha]
        symm; apply neg_eq_of_add_eq_zero; rw [add_comm]; exact h
      rw [s _ _ e0, s _ _ e1, s _ _ e2]
    have hsub1 : ∀ x, derived A 1 x → ∃ c : K, x = vsmul c u2 := by
      intro x hx
      rcases (hspan x).mp hx with ⟨c1, c2, rfl⟩
      refine ⟨c1 * (-(b / a)) + c2, ?_⟩
      rw [hu1, vsmul_vsmul, add_vsmul]
    have hu2_in : derived A 1 u2 := (hspan u2).mpr ⟨0, 1, by rw [vsmul_zero, vsmul_one, vzero_vadd]⟩
    exact not_both_of_derived_le_span1 hfree hnsolv hsub1 (Or.inl hu2_in)
  · -- u2 = -(a/b) • u1, so derived A 1 ⊆ span(u1)!
    have hu2 : u2 = vsmul (-(a / b)) u1 := by
      cases u1; cases u2; simp only [vadd, vsmul, vzero] at hab ⊢
      injection hab with e0 e1 e2
      have s : ∀ p q : K, a * p + b * q = 0 → q = -(a / b) * p := by
        intro p q h; apply mul_left_cancel hb
        rw [neg_mul, mul_neg, ← mul_assoc, div_mul_cancel hb]
        symm; apply neg_eq_of_add_eq_zero; exact h
      rw [s _ _ e0, s _ _ e1, s _ _ e2]
    have hsub1 : ∀ x, derived A 1 x → ∃ c : K, x = vsmul c u1 := by
      intro x hx
      rcases (hspan x).mp hx with ⟨c1, c2, rfl⟩
      refine ⟨c1 + c2 * (-(a / b)), ?_⟩
      rw [hu2, vsmul_vsmul, add_vsmul]
    have hu1_in : derived A 1 u1 := (hspan u1).mpr ⟨1, 0, by rw [vsmul_one, vsmul_zero, vadd_vzero]⟩
    exact not_both_of_derived_le_span1 hfree hnsolv hsub1 (Or.inl hu1_in)

/-- Main Theorem 1 (Question 9, Dimension 3, Part 1):
    For EVERY 3-dimensional idempotent-free non-solvable evolution algebra `A` over an
    algebraically closed field `K` of characteristic ≠ 2, `A^2 ≅ W_0`! -/
theorem q9_dim3_A2_iso_W0 {A : Mat3 K} (hfree : IdempotentFree A) (hnsolv : ¬ IsSolvable A) :
    A2IsoW0 A := by
  rcases exists_basis2_derived1 hfree hnsolv with ⟨u1, u2, hind, hspan⟩
  have hu1_in : derived A 1 u1 := (hspan u1).mpr ⟨1, 0, by rw [vsmul_one, vsmul_zero, vadd_vzero]⟩
  have hu2_in : derived A 1 u2 := (hspan u2).mpr ⟨0, 1, by rw [vsmul_zero, vsmul_one, vzero_vadd]⟩
  -- Helper: if x ≠ 0 and x*x = lam • x, then lam = 0 (by IdempotentFree A)!
  have hsq_eig : ∀ (x : Vec3 K) (lam : K), x ≠ vzero → evolMul A x x = vsmul lam x → lam = 0 := by
    intro x lam hx hmul
    apply Classical.byContradiction
    intro hlam
    have hid : IsIdempotent A (vsmul (Field.inv lam) x) := by
      dsimp [IsIdempotent]
      rw [evolMul_vsmul_left, evolMul_vsmul_right, hmul, vsmul_vsmul, vsmul_vsmul]
      congr 1; rw [mul_assoc, inv_mul_cancel hlam, mul_one]
    have hz := hfree _ hid
    have := congrArg (vsmul lam) hz
    rw [vsmul_vsmul, mul_inv_cancel hlam, vsmul_one, vsmul_vzero] at this
    exact hx this
  -- Step 1: Find a non-zero nilpotent v ∈ derived A 1 (v*v = 0) and a complementary vector w!
  rcases (hspan (evolMul A u1 u1)).mp (derived_mono A 1 _ (LinSpan.of ⟨u1, u1, hu1_in, hu1_in, rfl⟩)) with ⟨p1, q1, h11⟩
  rcases (hspan (evolMul A u1 u2)).mp (derived_mono A 1 _ (LinSpan.of ⟨u1, u2, hu1_in, hu2_in, rfl⟩)) with ⟨p2, q2, h12⟩
  rcases (hspan (evolMul A u2 u2)).mp (derived_mono A 1 _ (LinSpan.of ⟨u2, u2, hu2_in, hu2_in, rfl⟩)) with ⟨p3, q3, h22⟩
  have hex_nilp : ∃ v w : Vec3 K, LinIndep2 v w ∧
      (∀ x, derived A 1 x ↔ ∃ a b : K, x = vadd (vsmul a v) (vsmul b w)) ∧
      evolMul A v v = vzero := by
    by_cases hq1 : q1 = 0
    · -- u1^2 = p1 • u1 => p1 = 0 => u1^2 = 0!
      rw [hq1, vsmul_zero, vadd_vzero] at h11
      have hu1_ne : u1 ≠ vzero := by
        intro hz
        have h := hind 1 0 (by rw [hz, vsmul_vzero, vsmul_zero, vadd_vzero])
        exact one_ne_zero h.1
      have hp1 : p1 = 0 := hsq_eig u1 p1 hu1_ne h11
      rw [hp1, vsmul_zero] at h11
      exact ⟨u1, u2, hind, hspan, h11⟩
    · -- q1 ≠ 0: solve cubic -q1*t^3 + (p1 - 2*q2)*t^2 + (2*p2 - q3)*t + p3 = 0!
      rcases exists_root_cubic (-q1) (p1 - (q2 + q2)) ((p2 + p2) - q3) p3 (neg_ne_zero hq1) with ⟨t, ht⟩
      let v : Vec3 K := vadd (vsmul t u1) u2
      have hv_ne : v ≠ vzero := by
        intro hz
        have h := hind t 1 (by rw [vsmul_one]; exact hz)
        exact one_ne_zero h.2
      let lam : K := q1 * (t * t) + (q2 + q2) * t + q3
      have hv_sq : evolMul A v v = vsmul lam v := by
        have hcalc : evolMul A v v =
            vadd (vsmul (p1 * (t * t) + (p2 + p2) * t + p3) u1)
                 (vsmul (q1 * (t * t) + (q2 + q2) * t + q3) u2) := by
          dsimp [v]
          rw [evolMul_vadd_left, evolMul_vadd_right, evolMul_vadd_right,
              evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
              evolMul_comm A u2 u1, h11, h12, h22]
          simp only [vsmul_vadd, vsmul_vsmul, add_vsmul]
          cases u1; cases u2; simp only [vadd, vsmul, right_distrib]
          congr 1 <;> (have e1 : t * (t * p1) = p1 * (t * t) := by ac_rfl
                       have e2 : t * (t * q1) = q1 * (t * t) := by ac_rfl
                       have e3 : t * p2 = p2 * t := by ac_rfl
                       have e4 : t * q2 = q2 * t := by ac_rfl
                       try rw [e1]; try rw [e2]; try rw [e3]; try rw [e4]; ac_rfl)
        have hcoeff : p1 * (t * t) + (p2 + p2) * t + p3 = lam * t := by
          dsimp [lam]
          apply sub_eq_zero.mp
          calc p1 * (t * t) + (p2 + p2) * t + p3 - (q1 * (t * t) + (q2 + q2) * t + q3) * t
              = p3 + ((p2 + p2) - q3) * t + (p1 - (q2 + q2)) * (t * t) + (-q1) * (t * t * t) := by
                  simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_mul, mul_neg]
                  have s1 : q1 * (t * t) * t = q1 * (t * t * t) := by ac_rfl
                  have s2 : q2 * t * t = q2 * (t * t) := by ac_rfl
                  rw [s1, s2]; ac_rfl
            _ = 0 := ht
        rw [hcalc, hcoeff]
        dsimp [v]; rw [vsmul_vadd, vsmul_vsmul, mul_comm lam t]
      have hlam0 : lam = 0 := hsq_eig v lam hv_ne hv_sq
      rw [hlam0, vsmul_zero] at hv_sq
      -- {v, u1} is a basis of derived A 1 (since v = t*u1 + u2)!
      refine ⟨v, u1, ?_, ?_, hv_sq⟩
      · intro a b hab
        have h2 : vadd (vsmul (a * t + b) u1) (vsmul a u2) = vzero := by
          dsimp [v] at hab
          rw [vsmul_vadd, vsmul_vsmul] at hab
          rw [add_vsmul, ← hab]
          cases u1; cases u2; simp only [vadd, vsmul]; congr 1 <;> ac_rfl
        have h := hind (a * t + b) a h2
        refine ⟨h.2, ?_⟩
        rw [h.2, zero_mul, zero_add] at h
        exact h.1
      · intro x; rw [hspan x]; constructor
        · rintro ⟨a, b, rfl⟩
          refine ⟨b, a - b * t, ?_⟩
          dsimp [v]; rw [vsmul_vadd, vsmul_vsmul]
          have hsub_id : ∀ x y : K, a * x + b * y = b * t * x + b * y + (a - b * t) * x := by
            intro x y
            rw [sub_mul, sub_eq_add_neg]
            calc a * x + b * y = (b * t * x + -(b * t * x)) + (a * x + b * y) := by rw [add_right_neg, zero_add]
              _ = b * t * x + b * y + (a * x + -(b * t * x)) := by ac_rfl
          cases u1; cases u2; simp only [vadd, vsmul]; congr 1 <;> exact hsub_id _ _
        · rintro ⟨a, b, rfl⟩
          refine ⟨a * t + b, a, ?_⟩
          dsimp [v]; rw [vsmul_vadd, vsmul_vsmul, add_vsmul]
          cases u1; cases u2; simp only [vadd, vsmul]; congr 1 <;> ac_rfl
  -- Step 2: Now v^2 = 0, and {v, w} is a basis of derived A 1!
  rcases hex_nilp with ⟨v, w, hind_vw, hspan_vw, hvv⟩
  have hv_in : derived A 1 v := (hspan_vw v).mpr ⟨1, 0, by rw [vsmul_one, vsmul_zero, vadd_vzero]⟩
  have hw_in : derived A 1 w := (hspan_vw w).mpr ⟨0, 1, by rw [vsmul_zero, vsmul_one, vzero_vadd]⟩
  rcases (hspan_vw (evolMul A v w)).mp (derived_mono A 1 _ (LinSpan.of ⟨v, w, hv_in, hw_in, rfl⟩)) with ⟨a, b, hvw⟩
  rcases (hspan_vw (evolMul A w w)).mp (derived_mono A 1 _ (LinSpan.of ⟨w, w, hw_in, hw_in, rfl⟩)) with ⟨c, d, hww⟩
  -- Helper: there CANNOT exist t : K such that (t*v + w)^2 = 0 (otherwise derived A 2 is 1D)!
  have hno_second_nilp : ∀ t : K, evolMul A (vadd (vsmul t v) w) (vadd (vsmul t v) w) ≠ vzero := by
    intro t hxx
    let x : Vec3 K := vadd (vsmul t v) w
    have hx_in : derived A 1 x := (hspan_vw x).mpr ⟨t, 1, by rw [vsmul_one]⟩
    have hvx_in : derived A 2 (evolMul A v x) := LinSpan.of ⟨v, x, hv_in, hx_in, rfl⟩
    have hsub2 : ∀ z, derived A 2 z → ∃ k : K, z = vsmul k (evolMul A v x) := by
      intro z hz
      induction hz with
      | zero => exact ⟨0, by rw [vsmul_zero]⟩
      | of h =>
        rcases h with ⟨y1, y2, hy1, hy2, rfl⟩
        rcases (hspan_vw y1).mp hy1 with ⟨a1, b1, rfl⟩
        rcases (hspan_vw y2).mp hy2 with ⟨a2, b2, rfl⟩
        -- Write y_i = (a_i - b_i * t) • v + b_i • x!
        have hy_rw : ∀ r s : K, vadd (vsmul r v) (vsmul s w) = vadd (vsmul (r - s * t) v) (vsmul s x) := by
          intro r s
          dsimp [x]; rw [vsmul_vadd, vsmul_vsmul]
          have hsub_id : ∀ p q : K, r * p + s * q = (r - s * t) * p + (s * t * p + s * q) := by
            intro p q
            rw [sub_mul, sub_eq_add_neg]
            calc r * p + s * q = (s * t * p + -(s * t * p)) + (r * p + s * q) := by rw [add_right_neg, zero_add]
              _ = (r * p + -(s * t * p)) + (s * t * p + s * q) := by ac_rfl
          cases v; cases w; simp only [vadd, vsmul]; congr 1 <;> exact hsub_id _ _
        rw [hy_rw a1 b1, hy_rw a2 b2]
        rw [evolMul_vadd_left, evolMul_vadd_right, evolMul_vadd_right,
            evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
            evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
            hvv, hxx, evolMul_comm A x v]
        simp only [vsmul_vzero, vzero_vadd, vadd_vzero, vsmul_vsmul]
        refine ⟨(a1 - b1 * t) * b2 + b1 * (a2 - b2 * t), ?_⟩
        rw [add_vsmul]
      | add _ _ ih1 ih2 =>
        rcases ih1 with ⟨k1, rfl⟩; rcases ih2 with ⟨k2, rfl⟩
        exact ⟨k1 + k2, (add_vsmul k1 k2 _).symm⟩
      | smul r _ ih =>
        rcases ih with ⟨k1, rfl⟩
        exact ⟨r * k1, vsmul_vsmul r k1 _⟩
    exact not_both_of_derived_le_span1 hfree hnsolv hsub2 (Or.inl hvx_in)
  -- Helper: (t*v + w)^2 = (2*a*t + c)*v + (2*b*t + d)*w
  have htw_sq : ∀ t : K, evolMul A (vadd (vsmul t v) w) (vadd (vsmul t v) w) =
      vadd (vsmul ((a + a) * t + c) v) (vsmul ((b + b) * t + d) w) := by
    intro t
    rw [evolMul_vadd_left, evolMul_vadd_right, evolMul_vadd_right,
        evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
        hvv, vsmul_vzero, vsmul_vzero, vzero_vadd, evolMul_comm A w v, hvw, hww]
    simp only [vsmul_vadd, vsmul_vsmul, add_vsmul]
    cases v; cases w; simp only [vadd, vsmul, right_distrib]
    congr 1 <;> (have e1 : t * a = a * t := by ac_rfl
                 have e2 : t * b = b * t := by ac_rfl
                 try rw [e1]; try rw [e2]; ac_rfl)
  -- Step 3: Prove b = 0!
  have hb0 : b = 0 := by
    apply Classical.byContradiction
    intro hb_ne
    have h2b : b + b ≠ 0 := by
      have : b + b = (1 + 1) * b := by rw [right_distrib, one_mul]
      rw [this]; exact mul_ne_zero two_ne_zero hb_ne
    rcases exists_root_quad (b + b) (d - (a + a)) (-c) h2b with ⟨t, ht⟩
    let x := vadd (vsmul t v) w
    have hx_ne : x ≠ vzero := by
      intro hz; have h := hind_vw t 1 (by rw [vsmul_one]; exact hz); exact one_ne_zero h.2
    let lam := (b + b) * t + d
    have hx_eig : evolMul A x x = vsmul lam x := by
      rw [htw_sq t]
      have hcoeff : (a + a) * t + c = lam * t := by
        dsimp [lam]; apply sub_eq_zero.mp
        calc (a + a) * t + c - ((b + b) * t + d) * t
            = -(-c + (d - (a + a)) * t + (b + b) * (t * t)) := by
                simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_neg, mul_neg, neg_mul]
                have s1 : b * t * t = b * (t * t) := by ac_rfl
                rw [s1]; ac_rfl
          _ = -0 := by rw [ht]
          _ = 0 := neg_zero
      rw [hcoeff]; dsimp [x]; rw [vsmul_vadd, vsmul_vsmul, mul_comm lam t]
    have hlam0 : lam = 0 := hsq_eig x lam hx_ne hx_eig
    rw [hlam0, vsmul_zero] at hx_eig
    exact hno_second_nilp t hx_eig
  -- Step 4: Prove d = a + a!
  have hd_eq : d = a + a := by
    apply Classical.byContradiction
    intro hd_ne
    have hdiff : d - (a + a) ≠ 0 := fun h => hd_ne (sub_eq_zero.mp h)
    let t : K := c / (d - (a + a))
    let x := vadd (vsmul t v) w
    have hx_ne : x ≠ vzero := by
      intro hz; have h := hind_vw t 1 (by rw [vsmul_one]; exact hz); exact one_ne_zero h.2
    have hx_eig : evolMul A x x = vsmul d x := by
      rw [htw_sq t, hb0, add_zero, zero_mul, zero_add]
      have hcoeff : (a + a) * t + c = d * t := by
        have h1 : (d - (a + a)) * t = c := div_mul_cancel hdiff
        rw [sub_mul] at h1
        apply sub_eq_zero.mp
        calc (a + a) * t + c - d * t
            = (a + a) * t + (d * t - (a + a) * t) - d * t := by rw [h1]
          _ = ((a + a) * t + -((a + a) * t)) + (d * t + -(d * t)) := by
                simp only [sub_eq_add_neg]; ac_rfl
          _ = 0 := by rw [add_right_neg, add_right_neg, add_zero]
      rw [hcoeff]; dsimp [x]; rw [vsmul_vadd, vsmul_vsmul]
    have hd0 : d = 0 := hsq_eig x d hx_ne hx_eig
    rw [hd0, vsmul_zero] at hx_eig
    exact hno_second_nilp t hx_eig
  -- Step 5: Prove a ≠ 0 and c ≠ 0!
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hd0 : d = 0 := by rw [hd_eq, ha0, add_zero]
    rw [ha0, hb0, vsmul_zero, vsmul_zero, vadd_vzero] at hvw
    rw [hd0, vsmul_zero, vadd_vzero] at hww
    -- Then derived A 2 ⊆ span(v), so derived A 3 = {0}, contradicting hnsolv!
    have hsub2 : ∀ z, derived A 2 z → ∃ k : K, z = vsmul k v := by
      intro z hz
      induction hz with
      | zero => exact ⟨0, by rw [vsmul_zero]⟩
      | of h =>
        rcases h with ⟨y1, y2, hy1, hy2, rfl⟩
        rcases (hspan_vw y1).mp hy1 with ⟨a1, b1, rfl⟩
        rcases (hspan_vw y2).mp hy2 with ⟨a2, b2, rfl⟩
        rw [evolMul_vadd_left, evolMul_vadd_right, evolMul_vadd_right,
            evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
            evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
            hvv, hvw, evolMul_comm A w v, hvw, hww]
        simp only [vsmul_vzero, vzero_vadd, vsmul_vsmul]
        exact ⟨b1 * (b2 * c), rfl⟩
      | add _ _ ih1 ih2 =>
        rcases ih1 with ⟨k1, rfl⟩; rcases ih2 with ⟨k2, rfl⟩
        exact ⟨k1 + k2, (add_vsmul k1 k2 v).symm⟩
      | smul r _ ih =>
        rcases ih with ⟨k1, rfl⟩; exact ⟨r * k1, vsmul_vsmul r k1 v⟩
    apply hnsolv
    refine ⟨3, ?_⟩
    intro z hz
    induction hz with
    | zero => rfl
    | of h =>
      rcases h with ⟨y1, y2, hy1, hy2, rfl⟩
      rcases hsub2 y1 hy1 with ⟨k1, rfl⟩
      rcases hsub2 y2 hy2 with ⟨k2, rfl⟩
      rw [evolMul_vsmul_left, evolMul_vsmul_right, hvv, vsmul_vzero, vsmul_vzero]
    | add _ _ ih1 ih2 => rw [ih1, ih2, vadd_vzero]
    | smul _ _ ih => rw [ih, vsmul_vzero]
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, vsmul_zero, vzero_vadd] at hww
    have hw_ne : w ≠ vzero := by
      intro hz; have h := hind_vw 0 1 (by rw [hz, vsmul_zero, vsmul_vzero, vadd_vzero]); exact one_ne_zero h.2
    have hd0 : d = 0 := hsq_eig w d hw_ne hww
    rw [hd_eq] at hd0
    have : (1 + 1) * a = 0 := by rw [right_distrib, one_mul]; exact hd0
    exact mul_ne_zero two_ne_zero ha_ne this
  -- Step 6: Rescale v' = (c / (d*d)) • v, w' = (1 / d) • w where d = 2*a ≠ 0!
  have hd_ne : d ≠ 0 := by
    rw [hd_eq]; have : a + a = (1 + 1) * a := by rw [right_distrib, one_mul]
    rw [this]; exact mul_ne_zero two_ne_zero ha_ne
  let cv : K := c / (d * d)
  let cw : K := 1 / d
  have hcv_ne : cv ≠ 0 := div_ne_zero hc_ne (mul_ne_zero hd_ne hd_ne)
  have hcw_ne : cw ≠ 0 := div_ne_zero one_ne_zero hd_ne
  let v' : Vec3 K := vsmul cv v
  let w' : Vec3 K := vsmul cw w
  refine ⟨v', w', ?_, ?_, ?_, ?_, ?_⟩
  · -- LinIndep2 v' w'
    intro r s hrs
    dsimp [v', w'] at hrs
    rw [vsmul_vsmul, vsmul_vsmul] at hrs
    have h := hind_vw (r * cv) (s * cw) hrs
    exact ⟨(mul_eq_zero.mp h.1).resolve_right hcv_ne, (mul_eq_zero.mp h.2).resolve_right hcw_ne⟩
  · -- span(v', w') = derived A 1
    intro x; rw [hspan_vw x]; constructor
    · rintro ⟨r, s, rfl⟩
      refine ⟨r / cv, s / cw, ?_⟩
      dsimp [v', w']; rw [vsmul_vsmul, vsmul_vsmul, mul_div_cancel hcv_ne, mul_div_cancel hcw_ne]
    · rintro ⟨r, s, rfl⟩
      exact ⟨r * cv, s * cw, by dsimp [v', w']; rw [vsmul_vsmul, vsmul_vsmul]⟩
  · -- v'^2 = 0
    dsimp [v']; rw [evolMul_vsmul_left, evolMul_vsmul_right, hvv, vsmul_vzero, vsmul_vzero]
  · -- v' * w' = (1/2) • v'
    dsimp [v', w']
    rw [evolMul_vsmul_left, evolMul_vsmul_right, hvw, hb0, vsmul_zero, vadd_vzero,
        vsmul_vsmul, vsmul_vsmul, vsmul_vsmul]
    congr 1
    apply mul_left_cancel hd_ne
    have hd2 : d = (1 + 1) * a := by rw [hd_eq, right_distrib, one_mul]
    calc d * (cv * cw * a)
        = cv * ((d * cw) * a) := by ac_rfl
      _ = cv * (1 * a) := by dsimp [cw]; rw [div_mul_cancel hd_ne]
      _ = cv * a := by rw [one_mul]
      _ = (d * (1 / (1 + 1))) * cv := by
            have h1 : d * (1 / (1 + 1)) = a := by
              rw [hd2, mul_comm (1 + 1) a, mul_assoc, div_mul_cancel two_ne_zero, mul_one]
            rw [h1]; ac_rfl
      _ = d * (1 / (1 + 1) * cv) := by ac_rfl
  · -- w'^2 = v' + w'
    dsimp [v', w']
    rw [evolMul_vsmul_left, evolMul_vsmul_right, hww, vsmul_vadd, vsmul_vadd,
        vsmul_vsmul, vsmul_vsmul]
    congr 1
    · congr 1
      apply mul_left_cancel (mul_ne_zero hd_ne hd_ne)
      dsimp [cv, cw]
      rw [div_mul_cancel (mul_ne_zero hd_ne hd_ne)]
      calc d * d * (1 / d * (1 / d) * c)
          = (d * (1 / d)) * (d * (1 / d)) * c := by ac_rfl
        _ = 1 * 1 * c := by rw [div_mul_cancel hd_ne]
        _ = c := by rw [one_mul, one_mul]
    · congr 1
      dsimp [cw]
      rw [vsmul_vsmul, mul_div_cancel hd_ne, vsmul_one]

/-- Consequences of `A2IsoW0 A`:
    (1) `derived A k = derived A 1` for all `k ≥ 1` (so `A^(∞) = A^2 ≅ W_0`),
    (2) `A` is idempotent-free,
    (3) `A` is non-solvable! -/
theorem derived_eq_A2_of_A2IsoW0 {A : Mat3 K} (hW : A2IsoW0 A) :
    ∀ k : Nat, k ≥ 1 → ∀ x, derived A k x ↔ derived A 1 x := by
  rcases hW with ⟨v, w, _, hspan, hvv, hvw, hww⟩
  intro k hk
  induction k with
  | zero => exact absurd hk (by decide)
  | succ m ih =>
    cases m with
    | zero => intro x; exact Iff.rfl
    | succ m' =>
      have ihm : ∀ x, derived A (m' + 1) x ↔ derived A 1 x := ih (Nat.succ_le_succ (Nat.zero_le _))
      intro x
      constructor
      · intro hx; exact (ihm x).mp (derived_mono A (m' + 1) x hx)
      · intro hx
        rcases (hspan x).mp hx with ⟨a, b, rfl⟩
        have hv1 : derived A (m' + 1) v := (ihm v).mpr ((hspan v).mpr ⟨1, 0, by rw [vsmul_one, vsmul_zero, vadd_vzero]⟩)
        have hw1 : derived A (m' + 1) w := (ihm w).mpr ((hspan w).mpr ⟨0, 1, by rw [vsmul_zero, vsmul_one, vzero_vadd]⟩)
        have hv_sq : derived A (m' + 2) v := by
          have h1 : derived A (m' + 2) (vsmul (1 / (1 + 1)) v) := by
            rw [← hvw]; exact LinSpan.of ⟨v, w, hv1, hw1, rfl⟩
          have h2 := LinSpan.smul (1 + 1) h1
          rw [vsmul_vsmul, div_mul_cancel two_ne_zero, vsmul_one] at h2
          exact h2
        have hvw_sq : derived A (m' + 2) (vadd v w) := by
          rw [← hww]; exact LinSpan.of ⟨w, w, hw1, hw1, rfl⟩
        have hw_sq : derived A (m' + 2) w := by
          have h1 := LinSpan.add hvw_sq (LinSpan.smul (-1) hv_sq)
          have heq : vadd (vadd v w) (vsmul (-1) v) = w := by
            cases v; cases w; simp only [vadd, vsmul, neg_one_mul]
            congr 1 <;> (rw [add_comm _ (-_), ← add_assoc, add_left_neg, zero_add])
          rw [heq] at h1; exact h1
        exact LinSpan.add (LinSpan.smul a hv_sq) (LinSpan.smul b hw_sq)

theorem idempotentFree_of_A2IsoW0 {A : Mat3 K} (hW : A2IsoW0 A) : IdempotentFree A := by
  rcases hW with ⟨v, w, hind, hspan, hvv, hvw, hww⟩
  intro x hx
  have hx1 : derived A 1 x := by
    rw [← hx]; exact LinSpan.of ⟨x, x, trivial, trivial, rfl⟩
  rcases (hspan x).mp hx1 with ⟨a, b, rfl⟩
  have hsq : evolMul A (vadd (vsmul a v) (vsmul b w)) (vadd (vsmul a v) (vsmul b w)) =
      vadd (vsmul (a * b + b * b) v) (vsmul (b * b) w) := by
    rw [evolMul_vadd_left, evolMul_vadd_right, evolMul_vadd_right,
        evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
        evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
        hvv, evolMul_comm A w v, hvw, hww]
    simp only [vsmul_vzero, vzero_vadd, vsmul_vadd, vsmul_vsmul, add_vsmul]
    have hhalf : a * (b * (1 / (1 + 1))) + b * (a * (1 / (1 + 1))) = a * b := by
      have : a * (b * (1 / (1 + 1))) + b * (a * (1 / (1 + 1))) =
             (a * b) * ((1 + 1) * (1 / (1 + 1))) := by
        rw [right_distrib, one_mul, left_distrib]; congr 1 <;> ac_rfl
      rw [this, div_mul_cancel two_ne_zero, mul_one]
    cases v; cases w; simp only [vadd, vsmul]
    have hcoord : ∀ p q : K,
        a * (b * (1 / (1 + 1))) * p + (b * (a * (1 / (1 + 1))) * p + (b * b * p + b * b * q)) =
        a * b * p + b * b * p + b * b * q := by
      intro p q
      calc a * (b * (1 / (1 + 1))) * p + (b * (a * (1 / (1 + 1))) * p + (b * b * p + b * b * q))
          = (a * (b * (1 / (1 + 1))) + b * (a * (1 / (1 + 1)))) * p + b * b * p + b * b * q := by
              rw [right_distrib]; ac_rfl
        _ = a * b * p + b * b * p + b * b * q := by rw [hhalf]
    congr 1 <;> exact hcoord _ _
  dsimp [IsIdempotent] at hx
  rw [hsq] at hx
  have hdiff : vadd (vsmul (a * b + b * b - a) v) (vsmul (b * b - b) w) = vzero := by
    cases v; cases w; simp only [vadd, vsmul, vzero, sub_eq_add_neg] at hx ⊢
    injection hx with e0 e1 e2
    have f : ∀ p q r s : K, p + q = r + s → (p + -r) + (q + -s) = 0 := by
      intro p q r s h
      calc (p + -r) + (q + -s) = (p + q) + -(r + s) := by rw [neg_add]; ac_rfl
        _ = (r + s) + -(r + s) := by rw [h]
        _ = 0 := add_right_neg _
    have g : ∀ x y : K, (a * b + b * b + -a) * x + (b * b + -b) * y =
        ((a * b + b * b) * x + -(a * x)) + (b * b * y + -(b * y)) := by
      intro x y
      rw [right_distrib (a * b + b * b) (-a) x, right_distrib (b * b) (-b) y, neg_mul, neg_mul]
    rw [g, g, g, f _ _ _ _ e0, f _ _ _ _ e1, f _ _ _ _ e2]
  have ⟨heq_a, heq_b⟩ := hind _ _ hdiff
  have hb_mul : b * (b - 1) = 0 := by
    rw [mul_sub, mul_one]; exact heq_b
  rcases mul_eq_zero.mp hb_mul with hb0 | hb1
  · rw [hb0, mul_zero, mul_zero, add_zero, zero_sub, neg_eq_zero] at heq_a
    rw [heq_a, hb0, vsmul_zero, vsmul_zero, vadd_vzero]
  · have hb_eq1 : b = 1 := sub_eq_zero.mp hb1
    rw [hb_eq1, mul_one, mul_one, sub_eq_add_neg] at heq_a
    have : (1 : K) = 0 := by
      calc (1 : K) = (a + -a) + 1 := by rw [add_right_neg, zero_add]
        _ = a + 1 + -a := by ac_rfl
        _ = 0 := heq_a
    exact absurd this one_ne_zero

theorem not_solvable_of_A2IsoW0 {A : Mat3 K} (hW : A2IsoW0 A) : ¬ IsSolvable A := by
  rintro ⟨k, hk⟩
  rcases hW with ⟨v, w, hind, hspan, hvv, hvw, hww⟩
  have hW' : A2IsoW0 A := ⟨v, w, hind, hspan, hvv, hvw, hww⟩
  have hv1 : derived A 1 v := (hspan v).mpr ⟨1, 0, by rw [vsmul_one, vsmul_zero, vadd_vzero]⟩
  have hvk : derived A k v := by
    cases k with
    | zero => trivial
    | succ m => exact (derived_eq_A2_of_A2IsoW0 hW' (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) v).mpr hv1
  have hv0 : v = vzero := hk v hvk
  have h := hind 1 0 (by rw [hv0, vsmul_vzero, vsmul_zero, vadd_vzero])
  exact one_ne_zero h.1

end Dim3IsoW0

/-! ## Section 5: Complete Classification of 3D Idempotent-Free Non-Solvable Evolution Algebras -/

section Classification3D
variable {K : Type u} [AlgClosedField K]

/-- Convenience: `2` in `K`. -/
def twoK : K := 1 + 1
theorem twoK_ne_zero : (twoK : K) ≠ 0 := two_ne_zero

/-- Coefficients `a_i, b_i` for the generic two-parameter family `algFamily z0 z1 z2`. -/
def famA (z_self z_o1 z_o2 : K) : K :=
  -(z_o1 + z_o2 - twoK) / (twoK * ((z_self - z_o1) * (z_self - z_o2)))

def famB (z_self z_o1 z_o2 : K) : K :=
  1 / ((z_self - z_o1) * (z_self - z_o2))

/-- Structure matrix of the generic family `A(z0, z1, z2)` for pairwise distinct `z0, z1, z2`:
    `e_j^2 = a_j • (e0 + e1 + e2) + b_j • (z0 e0 + z1 e1 + z2 e2)`. -/
def algFamily (z0 z1 z2 : K) : Mat3 K :=
  let a0 := famA z0 z1 z2; let b0 := famB z0 z1 z2
  let a1 := famA z1 z0 z2; let b1 := famB z1 z0 z2
  let a2 := famA z2 z0 z1; let b2 := famB z2 z0 z1
  ⟨a0 + b0 * z0, a1 + b1 * z0, a2 + b2 * z0,
   a0 + b0 * z1, a1 + b1 * z1, a2 + b2 * z1,
   a0 + b0 * z2, a1 + b1 * z2, a2 + b2 * z2⟩

/-- The unique isolated exceptional algebra `E_∞`:
    `e0^2 = (1/4)(e0 + e1)`, `e1^2 = -(1/4)(e0 + e1)`, `e2^2 = 2 e0 + e2`. -/
def algExceptional : Mat3 K :=
  let q : K := 1 / (twoK * twoK)
  ⟨q, -q, twoK,
   q, -q, 0,
   0,  0, 1⟩

/-- The Hu--Wen counterexample `E_2` from Section 2.1 of arXiv:2610.22248:
    `e0^2 = -e0 - e2`, `e1^2 = -2 e0 + 2 e1`, `e2^2 = e0 + e2`. -/
def algHuWen : Mat3 K :=
  ⟨-1, -twoK, 1,
    0,  twoK, 0,
   -1,     0, 1⟩

/-- Helper: Lagrange interpolation identities for 3 distinct points `z0, z1, z2`. -/
theorem lagrange_sum_0 {z0 z1 z2 : K} (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2) :
    famB z0 z1 z2 + famB z1 z0 z2 + famB z2 z0 z1 = 0 := by
  have d01 : z0 - z1 ≠ 0 := fun h => h01 (sub_eq_zero.mp h)
  have d02 : z0 - z2 ≠ 0 := fun h => h02 (sub_eq_zero.mp h)
  have d12 : z1 - z2 ≠ 0 := fun h => h12 (sub_eq_zero.mp h)
  have d10 : z1 - z0 = -(z0 - z1) := by
    simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  have d20 : z2 - z0 = -(z0 - z2) := by
    simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  have d21 : z2 - z1 = -(z1 - z2) := by
    simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  have hD : (z0 - z1) * ((z0 - z2) * (z1 - z2)) ≠ 0 := mul_ne_zero d01 (mul_ne_zero d02 d12)
  apply mul_left_cancel hD
  rw [mul_zero, left_distrib, left_distrib]
  dsimp [famB]
  rw [d10, d20, d21, neg_mul, neg_mul_neg]
  have t0 : (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (1 / ((z0 - z1) * (z0 - z2))) = z1 - z2 := by
    calc (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (1 / ((z0 - z1) * (z0 - z2)))
        = (z1 - z2) * (((z0 - z1) * (z0 - z2)) * (1 / ((z0 - z1) * (z0 - z2)))) := by ac_rfl
      _ = (z1 - z2) * 1 := by rw [div_mul_cancel (mul_ne_zero d01 d02)]
      _ = z1 - z2 := mul_one _
  have t1 : (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (1 / -((z0 - z1) * (z1 - z2))) = -(z0 - z2) := by
    have hne : -((z0 - z1) * (z1 - z2)) ≠ 0 := neg_ne_zero (mul_ne_zero d01 d12)
    calc (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (1 / -((z0 - z1) * (z1 - z2)))
        = (-(z0 - z2) * -((z0 - z1) * (z1 - z2))) * (1 / -((z0 - z1) * (z1 - z2))) := by
            rw [neg_mul_neg]; congr 1; ac_rfl
      _ = -(z0 - z2) * (-((z0 - z1) * (z1 - z2)) * (1 / -((z0 - z1) * (z1 - z2)))) := mul_assoc _ _ _
      _ = -(z0 - z2) * 1 := by rw [div_mul_cancel hne]
      _ = -(z0 - z2) := mul_one _
  have t2 : (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (1 / ((z0 - z2) * (z1 - z2))) = z0 - z1 := by
    calc (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (1 / ((z0 - z2) * (z1 - z2)))
        = (z0 - z1) * (((z0 - z2) * (z1 - z2)) * (1 / ((z0 - z2) * (z1 - z2)))) := by ac_rfl
      _ = (z0 - z1) * 1 := by rw [div_mul_cancel (mul_ne_zero d02 d12)]
      _ = z0 - z1 := mul_one _
  rw [t0, t1, t2]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  calc z1 + -z2 + (-z0 + z2) + (z0 + -z1)
      = (z0 + -z0) + (z1 + -z1) + (z2 + -z2) := by ac_rfl
    _ = 0 := by rw [add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero]

theorem lagrange_sum_1 {z0 z1 z2 : K} (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2) :
    z0 * famB z0 z1 z2 + z1 * famB z1 z0 z2 + z2 * famB z2 z0 z1 = 0 := by
  have d01 : z0 - z1 ≠ 0 := fun h => h01 (sub_eq_zero.mp h)
  have d02 : z0 - z2 ≠ 0 := fun h => h02 (sub_eq_zero.mp h)
  have d12 : z1 - z2 ≠ 0 := fun h => h12 (sub_eq_zero.mp h)
  have d10 : z1 - z0 = -(z0 - z1) := by simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  have d20 : z2 - z0 = -(z0 - z2) := by simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  have d21 : z2 - z1 = -(z1 - z2) := by simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  have hD : (z0 - z1) * ((z0 - z2) * (z1 - z2)) ≠ 0 := mul_ne_zero d01 (mul_ne_zero d02 d12)
  apply mul_left_cancel hD
  rw [mul_zero, left_distrib, left_distrib]
  dsimp [famB]
  rw [d10, d20, d21, neg_mul, neg_mul_neg]
  have t0 : (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (z0 * (1 / ((z0 - z1) * (z0 - z2)))) = z0 * (z1 - z2) := by
    calc (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (z0 * (1 / ((z0 - z1) * (z0 - z2))))
        = z0 * (z1 - z2) * (((z0 - z1) * (z0 - z2)) * (1 / ((z0 - z1) * (z0 - z2)))) := by ac_rfl
      _ = z0 * (z1 - z2) * 1 := by rw [div_mul_cancel (mul_ne_zero d01 d02)]
      _ = z0 * (z1 - z2) := mul_one _
  have t1 : (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (z1 * (1 / -((z0 - z1) * (z1 - z2)))) = -(z1 * (z0 - z2)) := by
    have hne : -((z0 - z1) * (z1 - z2)) ≠ 0 := neg_ne_zero (mul_ne_zero d01 d12)
    calc (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (z1 * (1 / -((z0 - z1) * (z1 - z2))))
        = (-(z1 * (z0 - z2)) * -((z0 - z1) * (z1 - z2))) * (1 / -((z0 - z1) * (z1 - z2))) := by
            rw [neg_mul_neg]; ac_rfl
      _ = -(z1 * (z0 - z2)) * (-((z0 - z1) * (z1 - z2)) * (1 / -((z0 - z1) * (z1 - z2)))) := mul_assoc _ _ _
      _ = -(z1 * (z0 - z2)) * 1 := by rw [div_mul_cancel hne]
      _ = -(z1 * (z0 - z2)) := mul_one _
  have t2 : (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (z2 * (1 / ((z0 - z2) * (z1 - z2)))) = z2 * (z0 - z1) := by
    calc (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (z2 * (1 / ((z0 - z2) * (z1 - z2))))
        = z2 * (z0 - z1) * (((z0 - z2) * (z1 - z2)) * (1 / ((z0 - z2) * (z1 - z2)))) := by ac_rfl
      _ = z2 * (z0 - z1) * 1 := by rw [div_mul_cancel (mul_ne_zero d02 d12)]
      _ = z2 * (z0 - z1) := mul_one _
  rw [t0, t1, t2]
  simp only [sub_eq_add_neg, left_distrib, mul_neg, neg_add, neg_neg]
  have e1 : z1 * z0 = z0 * z1 := mul_comm _ _
  have e2 : z2 * z0 = z0 * z2 := mul_comm _ _
  have e3 : z2 * z1 = z1 * z2 := mul_comm _ _
  rw [e1, e2, e3]
  calc z0 * z1 + -(z0 * z2) + (-(z0 * z1) + z1 * z2) + (z0 * z2 + -(z1 * z2))
      = (z0 * z1 + -(z0 * z1)) + (z0 * z2 + -(z0 * z2)) + (z1 * z2 + -(z1 * z2)) := by ac_rfl
    _ = 0 := by rw [add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero]

theorem lagrange_sum_2 {z0 z1 z2 : K} (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2) :
    z0 * z0 * famB z0 z1 z2 + z1 * z1 * famB z1 z0 z2 + z2 * z2 * famB z2 z0 z1 = 1 := by
  have d01 : z0 - z1 ≠ 0 := fun h => h01 (sub_eq_zero.mp h)
  have d02 : z0 - z2 ≠ 0 := fun h => h02 (sub_eq_zero.mp h)
  have d12 : z1 - z2 ≠ 0 := fun h => h12 (sub_eq_zero.mp h)
  have d10 : z1 - z0 = -(z0 - z1) := by simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  have d20 : z2 - z0 = -(z0 - z2) := by simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  have d21 : z2 - z1 = -(z1 - z2) := by simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  have hD : (z0 - z1) * ((z0 - z2) * (z1 - z2)) ≠ 0 := mul_ne_zero d01 (mul_ne_zero d02 d12)
  apply mul_left_cancel hD
  rw [mul_one, left_distrib, left_distrib]
  dsimp [famB]
  rw [d10, d20, d21, neg_mul, neg_mul_neg]
  have t0 : (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (z0 * z0 * (1 / ((z0 - z1) * (z0 - z2)))) = z0 * z0 * (z1 - z2) := by
    calc (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (z0 * z0 * (1 / ((z0 - z1) * (z0 - z2))))
        = z0 * z0 * (z1 - z2) * (((z0 - z1) * (z0 - z2)) * (1 / ((z0 - z1) * (z0 - z2)))) := by ac_rfl
      _ = z0 * z0 * (z1 - z2) * 1 := by rw [div_mul_cancel (mul_ne_zero d01 d02)]
      _ = z0 * z0 * (z1 - z2) := mul_one _
  have t1 : (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (z1 * z1 * (1 / -((z0 - z1) * (z1 - z2)))) = -(z1 * z1 * (z0 - z2)) := by
    have hne : -((z0 - z1) * (z1 - z2)) ≠ 0 := neg_ne_zero (mul_ne_zero d01 d12)
    calc (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (z1 * z1 * (1 / -((z0 - z1) * (z1 - z2))))
        = (-(z1 * z1 * (z0 - z2)) * -((z0 - z1) * (z1 - z2))) * (1 / -((z0 - z1) * (z1 - z2))) := by
            rw [neg_mul_neg]; ac_rfl
      _ = -(z1 * z1 * (z0 - z2)) * (-((z0 - z1) * (z1 - z2)) * (1 / -((z0 - z1) * (z1 - z2)))) := mul_assoc _ _ _
      _ = -(z1 * z1 * (z0 - z2)) * 1 := by rw [div_mul_cancel hne]
      _ = -(z1 * z1 * (z0 - z2)) := mul_one _
  have t2 : (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (z2 * z2 * (1 / ((z0 - z2) * (z1 - z2)))) = z2 * z2 * (z0 - z1) := by
    calc (z0 - z1) * ((z0 - z2) * (z1 - z2)) * (z2 * z2 * (1 / ((z0 - z2) * (z1 - z2))))
        = z2 * z2 * (z0 - z1) * (((z0 - z2) * (z1 - z2)) * (1 / ((z0 - z2) * (z1 - z2)))) := by ac_rfl
      _ = z2 * z2 * (z0 - z1) * 1 := by rw [div_mul_cancel (mul_ne_zero d02 d12)]
      _ = z2 * z2 * (z0 - z1) := mul_one _
  rw [t0, t1, t2]
  -- Vandermonde identity: z0^2*(z1-z2) - z1^2*(z0-z2) + z2^2*(z0-z1) = (z0-z1)*(z0-z2)*(z1-z2)!
  simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_neg, neg_mul, neg_add, neg_neg]
  have s1 : z0 * (z0 * z1) = z0 * z0 * z1 := by ac_rfl
  have s2 : z0 * (z0 * z2) = z0 * z0 * z2 := by ac_rfl
  have s3 : z1 * (z0 * z1) = z1 * z1 * z0 := by ac_rfl
  have s4 : z1 * (z2 * z1) = z1 * z1 * z2 := by ac_rfl
  have s5 : z0 * (z2 * z2) = z2 * z2 * z0 := by ac_rfl
  have s6 : z1 * (z2 * z2) = z2 * z2 * z1 := by ac_rfl
  have s7 : z0 * (z2 * z1) = z1 * (z0 * z2) := by ac_rfl
  rw [s1, s2, s3, s4, s5, s6, s7]
  generalize z1 * (z0 * z2) = X
  calc z0 * z0 * z1 + -(z0 * z0 * z2) + (-(z1 * z1 * z0) + z1 * z1 * z2) + (z2 * z2 * z0 + -(z2 * z2 * z1))
      = (X + -X) + (z0 * z0 * z1 + -(z0 * z0 * z2) + (-(z1 * z1 * z0) + z1 * z1 * z2) + (z2 * z2 * z0 + -(z2 * z2 * z1))) := by
          rw [add_right_neg, zero_add]
    _ = _ := by ac_rfl

/-- Express `famA` in terms of `famB`: `famA z0 z1 z2 = ((z0 - S + 2) / 2) * famB z0 z1 z2`,
    where `S = z0 + z1 + z2`. -/
theorem famA_eq_famB (z0 z1 z2 : K) :
    famA z0 z1 z2 = ((z0 - (z0 + z1 + z2) + twoK) / twoK) * famB z0 z1 z2 := by
  dsimp [famA, famB]
  have hnum : z0 - (z0 + z1 + z2) + twoK = -(z1 + z2 - twoK) := by
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    calc z0 + (-z0 + -z1 + -z2) + twoK = (z0 + -z0) + (-z1 + -z2 + twoK) := by ac_rfl
      _ = -z1 + -z2 + twoK := by rw [add_right_neg, zero_add]
  rw [hnum]
  by_cases hd : (z0 - z1) * (z0 - z2) = 0
  · rw [hd, mul_zero]
    have hiz : Field.inv (0 : K) = 0 := Field.inv_zero
    simp only [div_eq_mul_inv, hiz, mul_zero]
  · rw [div_mul_div _ _ _ _ twoK_ne_zero hd, mul_one]

/-- The three Vandermonde sums for `famA` on pairwise distinct `z0, z1, z2`. -/
theorem famA_sums {z0 z1 z2 : K} (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2) :
    (famA z0 z1 z2 + famA z1 z0 z2 + famA z2 z0 z1 = 0) ∧
    (z0 * famA z0 z1 z2 + z1 * famA z1 z0 z2 + z2 * famA z2 z0 z1 = 1 / twoK) ∧
    (z0 * z0 * famA z0 z1 z2 + z1 * z1 * famA z1 z0 z2 + z2 * z2 * famA z2 z0 z1 = 1) := by
  let S : K := z0 + z1 + z2
  let a0 := famA z0 z1 z2; let b0 := famB z0 z1 z2
  let a1 := famA z1 z0 z2; let b1 := famB z1 z0 z2
  let a2 := famA z2 z0 z1; let b2 := famB z2 z0 z1
  have hL0 : b0 + b1 + b2 = 0 := lagrange_sum_0 h01 h02 h12
  have hL1 : z0 * b0 + z1 * b1 + z2 * b2 = 0 := lagrange_sum_1 h01 h02 h12
  have hL2 : z0 * z0 * b0 + z1 * z1 * b1 + z2 * z2 * b2 = 1 := lagrange_sum_2 h01 h02 h12
  have ha_split : ∀ x y z : K,
      famA x y z = (x / twoK) * famB x y z + ((twoK - (x + y + z)) / twoK) * famB x y z := by
    intro x y z
    rw [famA_eq_famB, ← right_distrib, ← add_div]
    congr 1; congr 1
    simp only [sub_eq_add_neg]; ac_rfl
  have ha0_eq : a0 = (z0 / twoK) * b0 + ((twoK - S) / twoK) * b0 := ha_split z0 z1 z2
  have ha1_eq : a1 = (z1 / twoK) * b1 + ((twoK - S) / twoK) * b1 := by
    have hS : z1 + z0 + z2 = S := by dsimp [S]; ac_rfl
    rw [← hS]; exact ha_split z1 z0 z2
  have ha2_eq : a2 = (z2 / twoK) * b2 + ((twoK - S) / twoK) * b2 := by
    have hS : z2 + z0 + z1 = S := by dsimp [S]; ac_rfl
    rw [← hS]; exact ha_split z2 z0 z1
  refine ⟨?_, ?_, ?_⟩
  · change a0 + a1 + a2 = 0
    rw [ha0_eq, ha1_eq, ha2_eq]
    have s1 : (z0 / twoK) * b0 + (z1 / twoK) * b1 + (z2 / twoK) * b2 =
              (z0 * b0 + z1 * b1 + z2 * b2) / twoK := by
      simp only [div_eq_mul_inv, right_distrib]
      have p0 : z0 * Field.inv twoK * b0 = z0 * b0 * Field.inv twoK := by ac_rfl
      have p1 : z1 * Field.inv twoK * b1 = z1 * b1 * Field.inv twoK := by ac_rfl
      have p2 : z2 * Field.inv twoK * b2 = z2 * b2 * Field.inv twoK := by ac_rfl
      rw [p0, p1, p2]
    have s2 : ((twoK - S) / twoK) * b0 + ((twoK - S) / twoK) * b1 + ((twoK - S) / twoK) * b2 =
              ((twoK - S) / twoK) * (b0 + b1 + b2) := by simp only [left_distrib]
    calc (z0 / twoK) * b0 + ((twoK - S) / twoK) * b0 +
         ((z1 / twoK) * b1 + ((twoK - S) / twoK) * b1) +
         ((z2 / twoK) * b2 + ((twoK - S) / twoK) * b2)
        = ((z0 / twoK) * b0 + (z1 / twoK) * b1 + (z2 / twoK) * b2) +
          (((twoK - S) / twoK) * b0 + ((twoK - S) / twoK) * b1 + ((twoK - S) / twoK) * b2) := by ac_rfl
      _ = (z0 * b0 + z1 * b1 + z2 * b2) / twoK + ((twoK - S) / twoK) * (b0 + b1 + b2) := by rw [s1, s2]
      _ = 0 / twoK + ((twoK - S) / twoK) * 0 := by rw [hL1, hL0]
      _ = 0 := by rw [div_eq_mul_inv, zero_mul, mul_zero, add_zero]
  · change z0 * a0 + z1 * a1 + z2 * a2 = 1 / twoK
    rw [ha0_eq, ha1_eq, ha2_eq]
    simp only [left_distrib]
    have s1 : z0 * ((z0 / twoK) * b0) + z1 * ((z1 / twoK) * b1) + z2 * ((z2 / twoK) * b2) =
              (z0 * z0 * b0 + z1 * z1 * b1 + z2 * z2 * b2) / twoK := by
      simp only [div_eq_mul_inv, right_distrib]
      have p0 : z0 * (z0 * Field.inv twoK * b0) = z0 * z0 * b0 * Field.inv twoK := by ac_rfl
      have p1 : z1 * (z1 * Field.inv twoK * b1) = z1 * z1 * b1 * Field.inv twoK := by ac_rfl
      have p2 : z2 * (z2 * Field.inv twoK * b2) = z2 * z2 * b2 * Field.inv twoK := by ac_rfl
      rw [p0, p1, p2]
    have s2 : z0 * (((twoK - S) / twoK) * b0) + z1 * (((twoK - S) / twoK) * b1) + z2 * (((twoK - S) / twoK) * b2) =
              ((twoK - S) / twoK) * (z0 * b0 + z1 * b1 + z2 * b2) := by
      simp only [left_distrib]
      have p0 : z0 * ((twoK - S) / twoK * b0) = (twoK - S) / twoK * (z0 * b0) := by ac_rfl
      have p1 : z1 * ((twoK - S) / twoK * b1) = (twoK - S) / twoK * (z1 * b1) := by ac_rfl
      have p2 : z2 * ((twoK - S) / twoK * b2) = (twoK - S) / twoK * (z2 * b2) := by ac_rfl
      rw [p0, p1, p2]
    calc z0 * ((z0 / twoK) * b0) + z0 * (((twoK - S) / twoK) * b0) +
         (z1 * ((z1 / twoK) * b1) + z1 * (((twoK - S) / twoK) * b1)) +
         (z2 * ((z2 / twoK) * b2) + z2 * (((twoK - S) / twoK) * b2))
        = (z0 * ((z0 / twoK) * b0) + z1 * ((z1 / twoK) * b1) + z2 * ((z2 / twoK) * b2)) +
          (z0 * (((twoK - S) / twoK) * b0) + z1 * (((twoK - S) / twoK) * b1) + z2 * (((twoK - S) / twoK) * b2)) := by ac_rfl
      _ = (z0 * z0 * b0 + z1 * z1 * b1 + z2 * z2 * b2) / twoK +
          ((twoK - S) / twoK) * (z0 * b0 + z1 * b1 + z2 * b2) := by rw [s1, s2]
      _ = 1 / twoK + ((twoK - S) / twoK) * 0 := by rw [hL2, hL1]
      _ = 1 / twoK := by rw [mul_zero, add_zero]
  · change z0 * z0 * a0 + z1 * z1 * a1 + z2 * z2 * a2 = 1
    let p : K := z0 * z1 + z0 * z2 + z1 * z2
    let q : K := z0 * z1 * z2
    have hcub : ∀ x y z : K, x * x * x = (x + y + z) * (x * x) - (x * y + x * z + y * z) * x + x * y * z := by
      intro x y z
      simp only [sub_eq_add_neg, right_distrib, neg_add]
      have c1 : x * (x * x) = x * x * x := by ac_rfl
      have c2 : y * (x * x) = x * y * x := by ac_rfl
      have c3 : z * (x * x) = x * z * x := by ac_rfl
      have c4 : y * z * x = x * y * z := by ac_rfl
      rw [c1, c2, c3, c4]
      calc x * x * x
          = x * x * x + (x * y * x + -(x * y * x)) + (x * z * x + -(x * z * x)) + (x * y * z + -(x * y * z)) := by
              rw [add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero, add_zero]
        _ = _ := by ac_rfl
    have hL3 : z0 * z0 * z0 * b0 + z1 * z1 * z1 * b1 + z2 * z2 * z2 * b2 = S := by
      have c0 : z0 * z0 * z0 = S * (z0 * z0) - p * z0 + q := hcub z0 z1 z2
      have c1 : z1 * z1 * z1 = S * (z1 * z1) - p * z1 + q := by
        have hS : z1 + z0 + z2 = S := by dsimp [S]; ac_rfl
        have hp : z1 * z0 + z1 * z2 + z0 * z2 = p := by
          dsimp [p]; have : z1 * z0 = z0 * z1 := mul_comm _ _; rw [this]; ac_rfl
        have hq : z1 * z0 * z2 = q := by dsimp [q]; ac_rfl
        rw [← hS, ← hp, ← hq]; exact hcub z1 z0 z2
      have c2 : z2 * z2 * z2 = S * (z2 * z2) - p * z2 + q := by
        have hS : z2 + z0 + z1 = S := by dsimp [S]; ac_rfl
        have hp : z2 * z0 + z2 * z1 + z0 * z1 = p := by
          dsimp [p]; have e1 : z2 * z0 = z0 * z2 := mul_comm _ _
          have e2 : z2 * z1 = z1 * z2 := mul_comm _ _; rw [e1, e2]; ac_rfl
        have hq : z2 * z0 * z1 = q := by dsimp [q]; ac_rfl
        rw [← hS, ← hp, ← hq]; exact hcub z2 z0 z1
      rw [c0, c1, c2]
      calc (S * (z0 * z0) - p * z0 + q) * b0 + (S * (z1 * z1) - p * z1 + q) * b1 + (S * (z2 * z2) - p * z2 + q) * b2
          = S * (z0 * z0 * b0 + z1 * z1 * b1 + z2 * z2 * b2) -
            p * (z0 * b0 + z1 * b1 + z2 * b2) + q * (b0 + b1 + b2) := by
              simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_neg, neg_mul, neg_add]
              have e0 : S * (z0 * z0) * b0 = S * (z0 * z0 * b0) := by ac_rfl
              have e1 : S * (z1 * z1) * b1 = S * (z1 * z1 * b1) := by ac_rfl
              have e2 : S * (z2 * z2) * b2 = S * (z2 * z2 * b2) := by ac_rfl
              have f0 : p * z0 * b0 = p * (z0 * b0) := by ac_rfl
              have f1 : p * z1 * b1 = p * (z1 * b1) := by ac_rfl
              have f2 : p * z2 * b2 = p * (z2 * b2) := by ac_rfl
              rw [e0, e1, e2, f0, f1, f2]; ac_rfl
        _ = S * 1 - p * 0 + q * 0 := by rw [hL2, hL1, hL0]
        _ = S := by rw [mul_one, mul_zero, mul_zero, sub_zero, add_zero]
    rw [ha0_eq, ha1_eq, ha2_eq]
    simp only [left_distrib]
    have s1 : z0 * z0 * ((z0 / twoK) * b0) + z1 * z1 * ((z1 / twoK) * b1) + z2 * z2 * ((z2 / twoK) * b2) =
              (z0 * z0 * z0 * b0 + z1 * z1 * z1 * b1 + z2 * z2 * z2 * b2) / twoK := by
      simp only [div_eq_mul_inv, right_distrib]
      have p0 : z0 * z0 * (z0 * Field.inv twoK * b0) = z0 * z0 * z0 * b0 * Field.inv twoK := by ac_rfl
      have p1 : z1 * z1 * (z1 * Field.inv twoK * b1) = z1 * z1 * z1 * b1 * Field.inv twoK := by ac_rfl
      have p2 : z2 * z2 * (z2 * Field.inv twoK * b2) = z2 * z2 * z2 * b2 * Field.inv twoK := by ac_rfl
      rw [p0, p1, p2]
    have s2 : z0 * z0 * (((twoK - S) / twoK) * b0) + z1 * z1 * (((twoK - S) / twoK) * b1) + z2 * z2 * (((twoK - S) / twoK) * b2) =
              ((twoK - S) / twoK) * (z0 * z0 * b0 + z1 * z1 * b1 + z2 * z2 * b2) := by
      simp only [left_distrib]
      have p0 : z0 * z0 * ((twoK - S) / twoK * b0) = (twoK - S) / twoK * (z0 * z0 * b0) := by ac_rfl
      have p1 : z1 * z1 * ((twoK - S) / twoK * b1) = (twoK - S) / twoK * (z1 * z1 * b1) := by ac_rfl
      have p2 : z2 * z2 * ((twoK - S) / twoK * b2) = (twoK - S) / twoK * (z2 * z2 * b2) := by ac_rfl
      rw [p0, p1, p2]
    calc z0 * z0 * ((z0 / twoK) * b0) + z0 * z0 * (((twoK - S) / twoK) * b0) +
         (z1 * z1 * ((z1 / twoK) * b1) + z1 * z1 * (((twoK - S) / twoK) * b1)) +
         (z2 * z2 * ((z2 / twoK) * b2) + z2 * z2 * (((twoK - S) / twoK) * b2))
        = (z0 * z0 * ((z0 / twoK) * b0) + z1 * z1 * ((z1 / twoK) * b1) + z2 * z2 * ((z2 / twoK) * b2)) +
          (z0 * z0 * (((twoK - S) / twoK) * b0) + z1 * z1 * (((twoK - S) / twoK) * b1) + z2 * z2 * (((twoK - S) / twoK) * b2)) := by ac_rfl
      _ = S / twoK + ((twoK - S) / twoK) * 1 := by rw [s1, s2, hL3, hL2]
      _ = (S + (twoK - S)) / twoK := by rw [mul_one, ← add_div]
      _ = twoK / twoK := by
            congr 1; simp only [sub_eq_add_neg]
            calc S + (twoK + -S) = (S + -S) + twoK := by ac_rfl
              _ = twoK := by rw [add_right_neg, zero_add]
      _ = 1 := div_self twoK_ne_zero

/-- Soundness for the generic family: for pairwise distinct `z0, z1, z2`, `A2IsoW0 (algFamily z0 z1 z2)`. -/
theorem algFamily_A2IsoW0 {z0 z1 z2 : K} (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2) :
    A2IsoW0 (algFamily z0 z1 z2) := by
  let v : Vec3 K := ⟨1, 1, 1⟩
  let w : Vec3 K := ⟨z0, z1, z2⟩
  let S : K := z0 + z1 + z2
  let a0 := famA z0 z1 z2; let b0 := famB z0 z1 z2
  let a1 := famA z1 z0 z2; let b1 := famB z1 z0 z2
  let a2 := famA z2 z0 z1; let b2 := famB z2 z0 z1
  have hL0 : b0 + b1 + b2 = 0 := lagrange_sum_0 h01 h02 h12
  have hL1 : z0 * b0 + z1 * b1 + z2 * b2 = 0 := lagrange_sum_1 h01 h02 h12
  have hL2 : z0 * z0 * b0 + z1 * z1 * b1 + z2 * z2 * b2 = 1 := lagrange_sum_2 h01 h02 h12
  -- From famA_eq_famB: a_i = (z_i / 2) * b_i + ((2 - S)/2) * b_i!
  have ha_split : ∀ x y z : K,
      famA x y z = (x / twoK) * famB x y z + ((twoK - (x + y + z)) / twoK) * famB x y z := by
    intro x y z
    rw [famA_eq_famB, ← right_distrib, ← add_div]
    congr 1; congr 1
    simp only [sub_eq_add_neg]; ac_rfl
  have ha0_eq : a0 = (z0 / twoK) * b0 + ((twoK - S) / twoK) * b0 := ha_split z0 z1 z2
  have ha1_eq : a1 = (z1 / twoK) * b1 + ((twoK - S) / twoK) * b1 := by
    have hS : z1 + z0 + z2 = S := by dsimp [S]; ac_rfl
    rw [← hS]; exact ha_split z1 z0 z2
  have ha2_eq : a2 = (z2 / twoK) * b2 + ((twoK - S) / twoK) * b2 := by
    have hS : z2 + z0 + z1 = S := by dsimp [S]; ac_rfl
    rw [← hS]; exact ha_split z2 z0 z1
  -- Compute sums of a_i, z_i*a_i, z_i^2*a_i!
  have hA0 : a0 + a1 + a2 = 0 := by
    rw [ha0_eq, ha1_eq, ha2_eq]
    have s1 : (z0 / twoK) * b0 + (z1 / twoK) * b1 + (z2 / twoK) * b2 =
              (z0 * b0 + z1 * b1 + z2 * b2) / twoK := by
      simp only [div_eq_mul_inv, right_distrib]
      have p0 : z0 * Field.inv twoK * b0 = z0 * b0 * Field.inv twoK := by ac_rfl
      have p1 : z1 * Field.inv twoK * b1 = z1 * b1 * Field.inv twoK := by ac_rfl
      have p2 : z2 * Field.inv twoK * b2 = z2 * b2 * Field.inv twoK := by ac_rfl
      rw [p0, p1, p2]
    have s2 : ((twoK - S) / twoK) * b0 + ((twoK - S) / twoK) * b1 + ((twoK - S) / twoK) * b2 =
              ((twoK - S) / twoK) * (b0 + b1 + b2) := by
      simp only [left_distrib]
    calc (z0 / twoK) * b0 + ((twoK - S) / twoK) * b0 +
         ((z1 / twoK) * b1 + ((twoK - S) / twoK) * b1) +
         ((z2 / twoK) * b2 + ((twoK - S) / twoK) * b2)
        = ((z0 / twoK) * b0 + (z1 / twoK) * b1 + (z2 / twoK) * b2) +
          (((twoK - S) / twoK) * b0 + ((twoK - S) / twoK) * b1 + ((twoK - S) / twoK) * b2) := by ac_rfl
      _ = (z0 * b0 + z1 * b1 + z2 * b2) / twoK + ((twoK - S) / twoK) * (b0 + b1 + b2) := by rw [s1, s2]
      _ = 0 / twoK + ((twoK - S) / twoK) * 0 := by rw [hL1, hL0]
      _ = 0 := by rw [div_eq_mul_inv, zero_mul, mul_zero, add_zero]
  have hA1 : z0 * a0 + z1 * a1 + z2 * a2 = 1 / twoK := by
    rw [ha0_eq, ha1_eq, ha2_eq]
    simp only [left_distrib]
    have s1 : z0 * ((z0 / twoK) * b0) + z1 * ((z1 / twoK) * b1) + z2 * ((z2 / twoK) * b2) =
              (z0 * z0 * b0 + z1 * z1 * b1 + z2 * z2 * b2) / twoK := by
      simp only [div_eq_mul_inv, right_distrib]
      have p0 : z0 * (z0 * Field.inv twoK * b0) = z0 * z0 * b0 * Field.inv twoK := by ac_rfl
      have p1 : z1 * (z1 * Field.inv twoK * b1) = z1 * z1 * b1 * Field.inv twoK := by ac_rfl
      have p2 : z2 * (z2 * Field.inv twoK * b2) = z2 * z2 * b2 * Field.inv twoK := by ac_rfl
      rw [p0, p1, p2]
    have s2 : z0 * (((twoK - S) / twoK) * b0) + z1 * (((twoK - S) / twoK) * b1) + z2 * (((twoK - S) / twoK) * b2) =
              ((twoK - S) / twoK) * (z0 * b0 + z1 * b1 + z2 * b2) := by
      simp only [left_distrib]
      have p0 : z0 * ((twoK - S) / twoK * b0) = (twoK - S) / twoK * (z0 * b0) := by ac_rfl
      have p1 : z1 * ((twoK - S) / twoK * b1) = (twoK - S) / twoK * (z1 * b1) := by ac_rfl
      have p2 : z2 * ((twoK - S) / twoK * b2) = (twoK - S) / twoK * (z2 * b2) := by ac_rfl
      rw [p0, p1, p2]
    calc z0 * ((z0 / twoK) * b0) + z0 * (((twoK - S) / twoK) * b0) +
         (z1 * ((z1 / twoK) * b1) + z1 * (((twoK - S) / twoK) * b1)) +
         (z2 * ((z2 / twoK) * b2) + z2 * (((twoK - S) / twoK) * b2))
        = (z0 * ((z0 / twoK) * b0) + z1 * ((z1 / twoK) * b1) + z2 * ((z2 / twoK) * b2)) +
          (z0 * (((twoK - S) / twoK) * b0) + z1 * (((twoK - S) / twoK) * b1) + z2 * (((twoK - S) / twoK) * b2)) := by ac_rfl
      _ = (z0 * z0 * b0 + z1 * z1 * b1 + z2 * z2 * b2) / twoK +
          ((twoK - S) / twoK) * (z0 * b0 + z1 * b1 + z2 * b2) := by rw [s1, s2]
      _ = 1 / twoK + ((twoK - S) / twoK) * 0 := by rw [hL2, hL1]
      _ = 1 / twoK := by rw [mul_zero, add_zero]
  have hA2 : z0 * z0 * a0 + z1 * z1 * a1 + z2 * z2 * a2 = 1 := by
    -- Use z_i^3 - S * z_i^2 + p * z_i - q = 0 where p = z0*z1 + z0*z2 + z1*z2, q = z0*z1*z2:
    -- So sum z_i^3 * b_i = S * (sum z_i^2 * b_i) - p * (sum z_i * b_i) + q * (sum b_i) = S!
    -- Therefore sum z_i^2 * a_i = (1/2) * S + ((2 - S)/2) * 1 = 1!!
    let p : K := z0 * z1 + z0 * z2 + z1 * z2
    let q : K := z0 * z1 * z2
    have hcub : ∀ x y z : K, x * x * x = (x + y + z) * (x * x) - (x * y + x * z + y * z) * x + x * y * z := by
      intro x y z
      simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_mul, mul_neg]
      have c1 : x * (x * x) = x * x * x := by ac_rfl
      have c2 : y * (x * x) = x * y * x := by ac_rfl
      have c3 : z * (x * x) = x * z * x := by ac_rfl
      have c4 : y * z * x = x * y * z := by ac_rfl
      rw [c1, c2, c3, c4]
      calc x * x * x
          = x * x * x + (x * y * x + -(x * y * x)) + (x * z * x + -(x * z * x)) + (x * y * z + -(x * y * z)) := by
              rw [add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero, add_zero]
        _ = _ := by ac_rfl
    have hL3 : z0 * z0 * z0 * b0 + z1 * z1 * z1 * b1 + z2 * z2 * z2 * b2 = S := by
      have c0 : z0 * z0 * z0 = S * (z0 * z0) - p * z0 + q := hcub z0 z1 z2
      have c1 : z1 * z1 * z1 = S * (z1 * z1) - p * z1 + q := by
        have hS : z1 + z0 + z2 = S := by dsimp [S]; ac_rfl
        have hp : z1 * z0 + z1 * z2 + z0 * z2 = p := by
          dsimp [p]; have : z1 * z0 = z0 * z1 := mul_comm _ _; rw [this]; ac_rfl
        have hq : z1 * z0 * z2 = q := by dsimp [q]; ac_rfl
        rw [← hS, ← hp, ← hq]; exact hcub z1 z0 z2
      have c2 : z2 * z2 * z2 = S * (z2 * z2) - p * z2 + q := by
        have hS : z2 + z0 + z1 = S := by dsimp [S]; ac_rfl
        have hp : z2 * z0 + z2 * z1 + z0 * z1 = p := by
          dsimp [p]; have e1 : z2 * z0 = z0 * z2 := mul_comm _ _
          have e2 : z2 * z1 = z1 * z2 := mul_comm _ _; rw [e1, e2]; ac_rfl
        have hq : z2 * z0 * z1 = q := by dsimp [q]; ac_rfl
        rw [← hS, ← hp, ← hq]; exact hcub z2 z0 z1
      rw [c0, c1, c2]
      calc (S * (z0 * z0) - p * z0 + q) * b0 + (S * (z1 * z1) - p * z1 + q) * b1 + (S * (z2 * z2) - p * z2 + q) * b2
          = S * (z0 * z0 * b0 + z1 * z1 * b1 + z2 * z2 * b2) -
            p * (z0 * b0 + z1 * b1 + z2 * b2) + q * (b0 + b1 + b2) := by
              simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_neg, neg_mul, neg_add]
              have e0 : S * (z0 * z0) * b0 = S * (z0 * z0 * b0) := by ac_rfl
              have e1 : S * (z1 * z1) * b1 = S * (z1 * z1 * b1) := by ac_rfl
              have e2 : S * (z2 * z2) * b2 = S * (z2 * z2 * b2) := by ac_rfl
              have f0 : p * z0 * b0 = p * (z0 * b0) := by ac_rfl
              have f1 : p * z1 * b1 = p * (z1 * b1) := by ac_rfl
              have f2 : p * z2 * b2 = p * (z2 * b2) := by ac_rfl
              rw [e0, e1, e2, f0, f1, f2]; ac_rfl
        _ = S * 1 - p * 0 + q * 0 := by rw [hL2, hL1, hL0]
        _ = S := by rw [mul_one, mul_zero, mul_zero, sub_zero, add_zero]
    rw [ha0_eq, ha1_eq, ha2_eq]
    simp only [left_distrib]
    have s1 : z0 * z0 * ((z0 / twoK) * b0) + z1 * z1 * ((z1 / twoK) * b1) + z2 * z2 * ((z2 / twoK) * b2) =
              (z0 * z0 * z0 * b0 + z1 * z1 * z1 * b1 + z2 * z2 * z2 * b2) / twoK := by
      simp only [div_eq_mul_inv, right_distrib]
      have p0 : z0 * z0 * (z0 * Field.inv twoK * b0) = z0 * z0 * z0 * b0 * Field.inv twoK := by ac_rfl
      have p1 : z1 * z1 * (z1 * Field.inv twoK * b1) = z1 * z1 * z1 * b1 * Field.inv twoK := by ac_rfl
      have p2 : z2 * z2 * (z2 * Field.inv twoK * b2) = z2 * z2 * z2 * b2 * Field.inv twoK := by ac_rfl
      rw [p0, p1, p2]
    have s2 : z0 * z0 * (((twoK - S) / twoK) * b0) + z1 * z1 * (((twoK - S) / twoK) * b1) + z2 * z2 * (((twoK - S) / twoK) * b2) =
              ((twoK - S) / twoK) * (z0 * z0 * b0 + z1 * z1 * b1 + z2 * z2 * b2) := by
      simp only [left_distrib]
      have p0 : z0 * z0 * ((twoK - S) / twoK * b0) = (twoK - S) / twoK * (z0 * z0 * b0) := by ac_rfl
      have p1 : z1 * z1 * ((twoK - S) / twoK * b1) = (twoK - S) / twoK * (z1 * z1 * b1) := by ac_rfl
      have p2 : z2 * z2 * ((twoK - S) / twoK * b2) = (twoK - S) / twoK * (z2 * z2 * b2) := by ac_rfl
      rw [p0, p1, p2]
    calc z0 * z0 * ((z0 / twoK) * b0) + z0 * z0 * (((twoK - S) / twoK) * b0) +
         (z1 * z1 * ((z1 / twoK) * b1) + z1 * z1 * (((twoK - S) / twoK) * b1)) +
         (z2 * z2 * ((z2 / twoK) * b2) + z2 * z2 * (((twoK - S) / twoK) * b2))
        = (z0 * z0 * ((z0 / twoK) * b0) + z1 * z1 * ((z1 / twoK) * b1) + z2 * z2 * ((z2 / twoK) * b2)) +
          (z0 * z0 * (((twoK - S) / twoK) * b0) + z1 * z1 * (((twoK - S) / twoK) * b1) + z2 * z2 * (((twoK - S) / twoK) * b2)) := by ac_rfl
      _ = S / twoK + ((twoK - S) / twoK) * 1 := by rw [s1, s2, hL3, hL2]
      _ = (S + (twoK - S)) / twoK := by rw [mul_one, ← add_div]
      _ = twoK / twoK := by
            congr 1; simp only [sub_eq_add_neg]
            calc S + (twoK + -S) = (S + -S) + twoK := by ac_rfl
              _ = twoK := by rw [add_right_neg, zero_add]
      _ = 1 := div_self twoK_ne_zero
  -- Now package A2IsoW0 (algFamily z0 z1 z2)!
  have hcol_vw : ∀ j : Fin 3,
      (match j with | 0 => col0 (algFamily z0 z1 z2) | 1 => col1 (algFamily z0 z1 z2) | 2 => col2 (algFamily z0 z1 z2)) =
      vadd (vsmul (match j with | 0 => a0 | 1 => a1 | 2 => a2) v)
           (vsmul (match j with | 0 => b0 | 1 => b1 | 2 => b2) w) := by
    intro j; match j with
    | ⟨0, _⟩ => simp only [col0, algFamily, vadd, vsmul, v, w, mul_one]; rfl
    | ⟨1, _⟩ => simp only [col1, algFamily, vadd, vsmul, v, w, mul_one]; rfl
    | ⟨2, _⟩ => simp only [col2, algFamily, vadd, vsmul, v, w, mul_one]; rfl
  have hmul_vw : ∀ x y : Vec3 K,
      evolMul (algFamily z0 z1 z2) x y =
      vadd (vsmul (x.x0 * y.x0 * a0 + x.x1 * y.x1 * a1 + x.x2 * y.x2 * a2) v)
           (vsmul (x.x0 * y.x0 * b0 + x.x1 * y.x1 * b1 + x.x2 * y.x2 * b2) w) := by
    intro x y
    rw [evolMul_eq_cols]
    have hc0 := hcol_vw 0; have hc1 := hcol_vw 1; have hc2 := hcol_vw 2
    dsimp at hc0 hc1 hc2
    rw [hc0, hc1, hc2]
    simp only [vsmul_vadd, vsmul_vsmul, add_vsmul]
    cases v; cases w; simp only [vadd, vsmul]; congr 1 <;> ac_rfl
  refine ⟨v, w, ?_, ?_, ?_, ?_, ?_⟩
  · -- LinIndep2 v w (since z0 ≠ z1)
    intro r s hrs
    simp only [v, w, vadd, vsmul, vzero, mul_one] at hrs
    injection hrs with e0 e1 _
    have hs : s * (z0 - z1) = 0 := by
      rw [mul_sub, sub_eq_add_neg]
      calc s * z0 + -(s * z1) = (r + s * z0) + -(r + s * z1) := by
              rw [neg_add]; calc s * z0 + -(s * z1) = (r + -r) + (s * z0 + -(s * z1)) := by rw [add_right_neg, zero_add]
                _ = _ := by ac_rfl
        _ = 0 + -0 := by rw [e0, e1]
        _ = 0 := by rw [neg_zero, add_zero]
    have hs0 : s = 0 := (mul_eq_zero.mp hs).resolve_right (fun h => h01 (sub_eq_zero.mp h))
    rw [hs0, zero_mul, add_zero] at e0
    exact ⟨e0, hs0⟩
  · -- derived 1 = span(v, w)
    intro x; rw [derived1_iff_cols]; constructor
    · rintro ⟨c0, c1, c2, rfl⟩
      have hc0 := hcol_vw 0; have hc1 := hcol_vw 1; have hc2 := hcol_vw 2
      dsimp at hc0 hc1 hc2; rw [hc0, hc1, hc2]
      refine ⟨c0 * a0 + c1 * a1 + c2 * a2, c0 * b0 + c1 * b1 + c2 * b2, ?_⟩
      simp only [vsmul_vadd, vsmul_vsmul, add_vsmul]
      cases v; cases w; simp only [vadd, vsmul]; congr 1 <;> ac_rfl
    · rintro ⟨r, s, rfl⟩
      -- v = 2*(v*w) ∈ span(cols) and w = w*w - v ∈ span(cols)!
      -- Directly: r*v + s*w = (2r - 2s)*(v*w) + s*(w*w)!
      -- Wait: v*w has coeffs (z0, z1, z2) and w*w has coeffs (z0^2, z1^2, z2^2)!
      refine ⟨twoK * (r - s) * z0 + s * (z0 * z0),
              twoK * (r - s) * z1 + s * (z1 * z1),
              twoK * (r - s) * z2 + s * (z2 * z2), ?_⟩
      have hc0 := hcol_vw 0; have hc1 := hcol_vw 1; have hc2 := hcol_vw 2
      dsimp at hc0 hc1 hc2; rw [hc0, hc1, hc2]
      simp only [vsmul_vadd, vsmul_vsmul, add_vsmul]
      have hv_c : (twoK * (r - s) * z0 + s * (z0 * z0)) * a0 +
                  (twoK * (r - s) * z1 + s * (z1 * z1)) * a1 +
                  (twoK * (r - s) * z2 + s * (z2 * z2)) * a2 = r := by
        calc _ = twoK * (r - s) * (z0 * a0 + z1 * a1 + z2 * a2) +
                 s * (z0 * z0 * a0 + z1 * z1 * a1 + z2 * z2 * a2) := by
                   simp only [left_distrib, right_distrib]
                   have e0 : twoK * (r - s) * z0 * a0 = twoK * (r - s) * (z0 * a0) := by ac_rfl
                   have e1 : twoK * (r - s) * z1 * a1 = twoK * (r - s) * (z1 * a1) := by ac_rfl
                   have e2 : twoK * (r - s) * z2 * a2 = twoK * (r - s) * (z2 * a2) := by ac_rfl
                   have f0 : s * (z0 * z0) * a0 = s * (z0 * z0 * a0) := by ac_rfl
                   have f1 : s * (z1 * z1) * a1 = s * (z1 * z1 * a1) := by ac_rfl
                   have f2 : s * (z2 * z2) * a2 = s * (z2 * z2 * a2) := by ac_rfl
                   rw [e0, e1, e2, f0, f1, f2]; ac_rfl
          _ = twoK * (r - s) * (1 / twoK) + s * 1 := by rw [hA1, hA2]
          _ = (r - s) + s := by
                rw [mul_one]; congr 1
                calc twoK * (r - s) * (1 / twoK) = (r - s) * (twoK * (1 / twoK)) := by ac_rfl
                  _ = (r - s) * 1 := by rw [div_mul_cancel twoK_ne_zero]
                  _ = r - s := mul_one _
          _ = r := by rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]
      have hw_c : (twoK * (r - s) * z0 + s * (z0 * z0)) * b0 +
                  (twoK * (r - s) * z1 + s * (z1 * z1)) * b1 +
                  (twoK * (r - s) * z2 + s * (z2 * z2)) * b2 = s := by
        calc _ = twoK * (r - s) * (z0 * b0 + z1 * b1 + z2 * b2) +
                 s * (z0 * z0 * b0 + z1 * z1 * b1 + z2 * z2 * b2) := by
                   simp only [left_distrib, right_distrib]
                   have e0 : twoK * (r - s) * z0 * b0 = twoK * (r - s) * (z0 * b0) := by ac_rfl
                   have e1 : twoK * (r - s) * z1 * b1 = twoK * (r - s) * (z1 * b1) := by ac_rfl
                   have e2 : twoK * (r - s) * z2 * b2 = twoK * (r - s) * (z2 * b2) := by ac_rfl
                   have f0 : s * (z0 * z0) * b0 = s * (z0 * z0 * b0) := by ac_rfl
                   have f1 : s * (z1 * z1) * b1 = s * (z1 * z1 * b1) := by ac_rfl
                   have f2 : s * (z2 * z2) * b2 = s * (z2 * z2 * b2) := by ac_rfl
                   rw [e0, e1, e2, f0, f1, f2]; ac_rfl
          _ = twoK * (r - s) * 0 + s * 1 := by rw [hL1, hL2]
          _ = s := by rw [mul_zero, zero_add, mul_one]
      have hre : ∀ (p0 p1 p2 q0 q1 q2 : K),
          vadd (vadd (vadd (vsmul p0 v) (vsmul q0 w)) (vadd (vsmul p1 v) (vsmul q1 w)))
               (vadd (vsmul p2 v) (vsmul q2 w)) =
          vadd (vsmul (p0 + p1 + p2) v) (vsmul (q0 + q1 + q2) w) := by
        intro p0 p1 p2 q0 q1 q2
        cases v; cases w; simp only [vadd, vsmul, right_distrib]; congr 1 <;> ac_rfl
      rw [hre, hv_c, hw_c]
  · -- v^2 = 0
    rw [hmul_vw v v]
    simp only [v, one_mul, hA0, hL0, vsmul_zero, vadd_vzero]
  · -- v*w = (1/2) v
    rw [hmul_vw v w]
    simp only [v, w, one_mul, hA1, hL1, vsmul_zero, vadd_vzero]; rfl
  · -- w^2 = v + w
    rw [hmul_vw w w]
    simp only [w, hA2, hL2, vsmul_one]

/-- Soundness for the exceptional algebra `algExceptional`. -/
theorem algExceptional_A2IsoW0 : A2IsoW0 (algExceptional : Mat3 K) := by
  let v : Vec3 K := ⟨1, 1, 0⟩
  let w : Vec3 K := ⟨1, -1, 1⟩
  let q : K := 1 / (twoK * twoK)
  have h4q : twoK * twoK * q = 1 := div_mul_cancel (mul_ne_zero twoK_ne_zero twoK_ne_zero)
  have h2q : twoK * q = 1 / twoK := by
    apply mul_left_cancel twoK_ne_zero
    rw [div_mul_cancel twoK_ne_zero, ← mul_assoc]; exact h4q
  have hq_plus_q : q + q = 1 / twoK := by
    calc q + q = twoK * q := by dsimp [twoK]; rw [right_distrib, one_mul]
      _ = 1 / twoK := h2q
  refine ⟨v, w, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [v, w, vadd, vsmul, vzero, mul_one, mul_zero, zero_add] at hab
    injection hab with e0 _ e2
    rw [e2, add_zero] at e0
    exact ⟨e0, e2⟩
  · intro x; rw [derived1_iff_cols]; constructor
    · rintro ⟨c0, c1, c2, rfl⟩
      refine ⟨c0 * q - c1 * q + c2, c2, ?_⟩
      simp only [col0, col1, col2, algExceptional, v, w, vadd, vsmul, mul_one, mul_zero,
                 add_zero, zero_add, mul_neg]
      congr 1
      · dsimp [q, twoK]; rw [left_distrib c2 1 1, mul_one, sub_eq_add_neg]; ac_rfl
      · rw [sub_eq_add_neg]
        calc c0 * q + -(c1 * q) = (c2 + -c2) + (c0 * q + -(c1 * q)) := by rw [add_right_neg, zero_add]
          _ = c0 * q + -(c1 * q) + c2 + -c2 := by ac_rfl
    · rintro ⟨a, b, rfl⟩
      refine ⟨(a - b) * (twoK * twoK), 0, b, ?_⟩
      simp only [col0, col1, col2, algExceptional, v, w, vadd, vsmul, mul_one, mul_zero, zero_mul,
                 add_zero, zero_add, mul_neg, neg_zero]
      have hmul : (a - b) * (twoK * twoK) * q = a - b := by
        rw [mul_assoc, h4q, mul_one]
      rw [hmul]
      congr 1
      · dsimp [twoK]; rw [left_distrib b 1 1, mul_one, sub_eq_add_neg]
        calc a + b = (b + -b) + (a + b) := by rw [add_right_neg, zero_add]
          _ = a + -b + (b + b) := by ac_rfl
  · -- v^2 = 0
    simp only [evolMul, matVec, algExceptional, v, vzero, one_mul, zero_mul, mul_one, mul_zero,
               add_zero, zero_add, mul_neg, neg_mul, add_right_neg]
  · -- v*w = (1/2) v
    simp only [evolMul, matVec, algExceptional, v, w, vsmul, one_mul, mul_one, mul_zero, zero_mul,
               add_zero, zero_add, mul_neg, neg_mul, neg_neg, neg_zero]
    have hq_eq : (1 / ((1 + 1) * (1 + 1)) : K) + 1 / ((1 + 1) * (1 + 1)) = 1 / (1 + 1) := hq_plus_q
    dsimp [twoK]
    rw [hq_eq]
  · -- w^2 = v + w
    simp only [evolMul, matVec, algExceptional, v, w, vadd, one_mul, neg_mul_neg, mul_one, mul_zero,
               add_zero, mul_neg, neg_mul, neg_neg, neg_zero, add_right_neg, zero_add]
    dsimp [twoK]

/-- `algExceptional` is explicitly isomorphic to Hu--Wen's algebra `algHuWen` (`E_2`). -/
theorem algExceptional_iso_HuWen : AlgIso (algExceptional : Mat3 K) (algHuWen : Mat3 K) := by
  let q : K := 1 / (twoK * twoK)
  let h : K := 1 / twoK
  let f : K := twoK * twoK
  have hqf : q * f = 1 := mul_div_cancel (mul_ne_zero twoK_ne_zero twoK_ne_zero)
  have hfq : f * q = 1 := div_mul_cancel (mul_ne_zero twoK_ne_zero twoK_ne_zero)
  have h2h : twoK * h = 1 := div_mul_cancel twoK_ne_zero
  have hh2 : h * twoK = 1 := mul_div_cancel twoK_ne_zero
  have hhq : h * h = q := by
    apply mul_left_cancel (mul_ne_zero twoK_ne_zero twoK_ne_zero)
    rw [hfq]
    calc twoK * twoK * (h * h) = (twoK * h) * (twoK * h) := by ac_rfl
      _ = 1 * 1 := by rw [h2h]
      _ = 1 := mul_one 1
  have hq2 : q * twoK = h := by
    apply mul_left_cancel twoK_ne_zero
    rw [h2h, ← mul_assoc, mul_comm twoK q, mul_assoc]; exact hqf
  refine ⟨⟨-q, 0, 0,  0, 0, h,  0, -q, 0⟩,
          ⟨-f, 0, 0,  0, 0, -f,  0, twoK, 0⟩, ?_, ?_, ?_⟩
  · simp only [matMul, matId, mul_zero, zero_mul, add_zero, zero_add, neg_mul_neg, hqf, hh2]
  · simp only [matMul, matId, mul_zero, zero_mul, add_zero, zero_add, neg_mul_neg, hfq, h2h]
  · intro x y
    cases x with | mk x0 x1 x2 =>
    cases y with | mk y0 y1 y2 =>
    simp only [evolMul, matVec, algExceptional, algHuWen, zero_mul, add_zero, zero_add,
               one_mul, neg_mul, mul_neg, neg_neg, neg_zero, left_distrib]
    have e_qq : q * (q * (x0 * y0)) = q * x0 * (q * y0) := by ac_rfl
    have e_qq1 : q * (q * (x1 * y1)) = q * x1 * (q * y1) := by ac_rfl
    have e_2q : q * (twoK * (x2 * y2)) = twoK * (h * x2 * (h * y2)) := by
      calc q * (twoK * (x2 * y2)) = (q * twoK) * (x2 * y2) := by ac_rfl
        _ = h * (x2 * y2) := by rw [hq2]
        _ = (twoK * h) * h * (x2 * y2) := by rw [h2h, one_mul]
        _ = twoK * (h * x2 * (h * y2)) := by ac_rfl
    have e_h : h * (x2 * y2) = twoK * (h * x2 * (h * y2)) := by
      calc h * (x2 * y2) = (twoK * h) * h * (x2 * y2) := by rw [h2h, one_mul]
        _ = twoK * (h * x2 * (h * y2)) := by ac_rfl
    have s0 : -(q * (q * (x0 * y0))) + q * (q * (x1 * y1)) + -(q * (twoK * (x2 * y2))) =
              -(q * x0 * (q * y0)) + -(twoK * (h * x2 * (h * y2))) + q * x1 * (q * y1) := by
      rw [e_qq, e_qq1, e_2q]; ac_rfl
    have s2 : -(q * (q * (x0 * y0))) + q * (q * (x1 * y1)) =
              -(q * x0 * (q * y0)) + q * x1 * (q * y1) := by
      rw [e_qq, e_qq1]
    rw [s0, e_h, s2]

/-- Helper: If `v, w` satisfy the `W_0` multiplication table in `A`, then `v.x0 * w.x1 - v.x1 * w.x0 ≠ 0`. -/
theorem pair_det_01_ne_zero_of_W0 {A : Mat3 K} {v w : Vec3 K}
    (hind : LinIndep2 v w)
    (hvv : evolMul A v v = vzero)
    (hvw : evolMul A v w = vsmul (1 / twoK) v)
    (hww : evolMul A w w = vadd v w) :
    v.x0 * w.x1 - v.x1 * w.x0 ≠ 0 := by
  intro hdet
  have hprod : v.x0 * w.x1 = v.x1 * w.x0 := sub_eq_zero.mp hdet
  by_cases ha01 : v.x0 = 0 ∧ v.x1 = 0
  · have hv2_ne : v.x2 ≠ 0 := by
      intro ha2
      have hvz : v = vzero := by cases v; simp only at ha01 ha2; rw [ha01.1, ha01.2, ha2]; rfl
      exact one_ne_zero (hind 1 0 (by rw [hvz, vsmul_vzero, vsmul_zero, vadd_vzero])).1
    have hc2_z : col2 A = vzero := by
      have h1 := hvv
      rw [evolMul_eq_cols] at h1
      simp only [ha01.1, ha01.2, mul_zero, vsmul_zero, vadd_vzero, vzero_vadd] at h1
      have h2 := congrArg (vsmul (Field.inv (v.x2 * v.x2))) h1
      rw [vsmul_vsmul, inv_mul_cancel (mul_ne_zero hv2_ne hv2_ne), vsmul_one, vsmul_vzero] at h2
      exact h2
    have hvw0 : evolMul A v w = vzero := by
      rw [evolMul_eq_cols]
      simp only [ha01.1, ha01.2, zero_mul, vsmul_zero, vadd_vzero, vzero_vadd, hc2_z, vsmul_vzero]
    rw [hvw0] at hvw
    have hvz : v = vzero := by
      have := congrArg (vsmul twoK) hvw.symm
      rw [vsmul_vsmul, div_mul_cancel twoK_ne_zero, vsmul_one, vsmul_vzero] at this
      exact this
    exact one_ne_zero (hind 1 0 (by rw [hvz, vsmul_vzero, vsmul_zero, vadd_vzero])).1
  · have hex_t : ∃ t : K, t * v.x0 + w.x0 = 0 ∧ t * v.x1 + w.x1 = 0 := by
      by_cases ha0 : v.x0 ≠ 0
      · refine ⟨-(w.x0 / v.x0), ?_, ?_⟩
        · rw [neg_mul, mul_div_cancel ha0, add_left_neg]
        · apply mul_left_cancel ha0
          rw [mul_zero, left_distrib, neg_mul, mul_neg]
          have h1 : v.x0 * (w.x0 / v.x0 * v.x1) = v.x1 * w.x0 := by
            calc v.x0 * (w.x0 / v.x0 * v.x1) = v.x1 * (v.x0 * (w.x0 / v.x0)) := by ac_rfl
              _ = v.x1 * w.x0 := by rw [div_mul_cancel ha0]
          rw [h1, ← hprod, add_left_neg]
      · have ha1 : v.x1 ≠ 0 := fun h1 => ha01 ⟨Classical.not_not.mp ha0, h1⟩
        have za0 : v.x0 = 0 := Classical.not_not.mp ha0
        rw [za0, zero_mul] at hprod
        have zb0 : w.x0 = 0 := (mul_eq_zero.mp hprod.symm).resolve_left ha1
        refine ⟨-(w.x1 / v.x1), ?_, ?_⟩
        · rw [za0, zb0, mul_zero, add_zero]
        · rw [neg_mul, mul_div_cancel ha1, add_left_neg]
    rcases hex_t with ⟨t, ht0, ht1⟩
    let x : Vec3 K := vadd (vsmul t v) w
    have hx0 : x.x0 = 0 := ht0
    have hx1 : x.x1 = 0 := ht1
    have hvx_W0 : evolMul A v x = vsmul (1 / twoK) v := by
      dsimp [x]; rw [evolMul_vadd_right, evolMul_vsmul_right, hvv, vsmul_vzero, vzero_vadd, hvw]
    have hxx_W0 : evolMul A x x = vadd (vsmul (t + 1) v) w := by
      dsimp [x]
      rw [evolMul_vadd_left, evolMul_vadd_right, evolMul_vadd_right,
          evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
          hvv, vsmul_vzero, vsmul_vzero, vzero_vadd, evolMul_comm A w v, hvw, hww]
      simp only [vsmul_vsmul]
      have h2 : t * (1 / twoK) + t * (1 / twoK) = t := by
        calc t * (1 / twoK) + t * (1 / twoK) = t * (twoK * (1 / twoK)) := by
              dsimp [twoK]; rw [right_distrib, one_mul, left_distrib]
          _ = t * 1 := by rw [div_mul_cancel twoK_ne_zero]
          _ = t := mul_one _
      rw [← vadd_assoc, ← add_vsmul, h2, ← vadd_assoc]
      have h1v : vadd (vsmul t v) v = vsmul (t + 1) v := by rw [add_vsmul, vsmul_one]
      rw [h1v]
    have hvx_c2 : evolMul A v x = vsmul (v.x2 * x.x2) (col2 A) := by
      rw [evolMul_eq_cols]; simp only [hx0, hx1, mul_zero, vsmul_zero, vadd_vzero, vzero_vadd]
    have hxx_c2 : evolMul A x x = vsmul (x.x2 * x.x2) (col2 A) := by
      rw [evolMul_eq_cols]; simp only [hx0, hx1, mul_zero, vsmul_zero, vadd_vzero, vzero_vadd]
    have hvx_ne : v.x2 * x.x2 ≠ 0 := by
      intro h0
      rw [h0, vsmul_zero] at hvx_c2
      rw [hvx_c2] at hvx_W0
      have hvz : v = vzero := by
        have := congrArg (vsmul twoK) hvx_W0.symm
        rw [vsmul_vsmul, div_mul_cancel twoK_ne_zero, vsmul_one, vsmul_vzero] at this
        exact this
      exact one_ne_zero (hind 1 0 (by rw [hvz, vsmul_vzero, vsmul_zero, vadd_vzero])).1
    let cA : K := v.x2 * x.x2
    let cB : K := x.x2 * x.x2
    have heq : vadd (vsmul (cA * (t + 1)) v) (vsmul cA w) = vsmul (cB * (1 / twoK)) v := by
      have h1 : vsmul cA (evolMul A x x) = vsmul cB (evolMul A v x) := by
        dsimp [cA, cB]; rw [hxx_c2, hvx_c2, vsmul_vsmul, vsmul_vsmul]; congr 1; ac_rfl
      rw [hxx_W0, hvx_W0, vsmul_vadd, vsmul_vsmul, vsmul_vsmul] at h1
      exact h1
    have hlin : vadd (vsmul (cA * (t + 1) - cB * (1 / twoK)) v) (vsmul cA w) = vzero := by
      have f : ∀ p q r : K, p + q = r → (p - r) + q = 0 := by
        intro p q r h; rw [← h, sub_eq_add_neg, neg_add]
        calc p + (-p + -q) + q = (p + -p) + (q + -q) := by ac_rfl
          _ = 0 := by rw [add_right_neg, add_right_neg, add_zero]
      cases v; cases w; simp only [vadd, vsmul, vzero] at heq ⊢
      injection heq with r0 r1 r2
      rw [sub_mul, sub_mul, sub_mul, f _ _ _ r0, f _ _ _ r1, f _ _ _ r2]
    exact hvx_ne (hind _ _ hlin).2

/-- Coordinate permutation isomorphism: swapping coordinates 1 and 2 of `A`. -/
def swap12Mat : Mat3 K := ⟨1, 0, 0,  0, 0, 1,  0, 1, 0⟩
def swap02Mat : Mat3 K := ⟨0, 0, 1,  0, 1, 0,  1, 0, 0⟩

def permAlg (P A : Mat3 K) : Mat3 K := matMul (matMul P A) P

theorem swap12_sq : matMul (swap12Mat : Mat3 K) swap12Mat = matId := by
  simp only [matMul, swap12Mat, matId, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]

theorem swap02_sq : matMul (swap02Mat : Mat3 K) swap02Mat = matId := by
  simp only [matMul, swap02Mat, matId, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]

theorem algIso_swap12 (A : Mat3 K) : AlgIso A (permAlg swap12Mat A) := by
  refine ⟨swap12Mat, swap12Mat, swap12_sq, swap12_sq, ?_⟩
  intro x y
  cases A; cases x; cases y
  simp only [permAlg, evolMul, matVec, matMul, swap12Mat, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]
  congr 1 <;> ac_rfl

theorem algIso_swap02 (A : Mat3 K) : AlgIso A (permAlg swap02Mat A) := by
  refine ⟨swap02Mat, swap02Mat, swap02_sq, swap02_sq, ?_⟩
  intro x y
  cases A; cases x; cases y
  simp only [permAlg, evolMul, matVec, matMul, swap02Mat, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]
  congr 1 <;> ac_rfl

/-- All three 2×2 determinants `α_i β_j - α_j β_i` are non-zero! -/
theorem pair_det_ne_zero_of_W0 {A : Mat3 K} {v w : Vec3 K}
    (hind : LinIndep2 v w)
    (hvv : evolMul A v v = vzero)
    (hvw : evolMul A v w = vsmul (1 / twoK) v)
    (hww : evolMul A w w = vadd v w) :
    (v.x0 * w.x1 - v.x1 * w.x0 ≠ 0) ∧
    (v.x0 * w.x2 - v.x2 * w.x0 ≠ 0) ∧
    (v.x1 * w.x2 - v.x2 * w.x1 ≠ 0) := by
  have hpush : ∀ (P : Mat3 K), matMul P P = matId →
      (∀ x y : Vec3 K, matVec P (evolMul A x y) = evolMul (permAlg P A) (matVec P x) (matVec P y)) →
      LinIndep2 (matVec P v) (matVec P w) ∧
      evolMul (permAlg P A) (matVec P v) (matVec P v) = vzero ∧
      evolMul (permAlg P A) (matVec P v) (matVec P w) = vsmul (1 / twoK) (matVec P v) ∧
      evolMul (permAlg P A) (matVec P w) (matVec P w) = vadd (matVec P v) (matVec P w) := by
    intro P hP hmap
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b hab
      rw [← matVec_vsmul, ← matVec_vsmul, ← matVec_vadd] at hab
      have h1 := congrArg (matVec P) hab
      rw [← matVec_mul, hP, matVec_id, matVec_vzero] at h1
      exact hind a b h1
    · rw [← hmap, hvv, matVec_vzero]
    · rw [← hmap, hvw, matVec_vsmul]
    · rw [← hmap, hww, matVec_vadd]
  refine ⟨pair_det_01_ne_zero_of_W0 hind hvv hvw hww, ?_, ?_⟩
  · have hmap12 : ∀ x y : Vec3 K, matVec swap12Mat (evolMul A x y) =
        evolMul (permAlg swap12Mat A) (matVec swap12Mat x) (matVec swap12Mat y) := by
      intro x y; cases A; cases x; cases y
      simp only [permAlg, evolMul, matVec, matMul, swap12Mat, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]
      congr 1 <;> ac_rfl
    have ⟨hi, h1, h2, h3⟩ := hpush swap12Mat swap12_sq hmap12
    have hd := pair_det_01_ne_zero_of_W0 hi h1 h2 h3
    simp only [matVec, swap12Mat, one_mul, zero_mul, add_zero, zero_add] at hd
    exact hd
  · have hmap02 : ∀ x y : Vec3 K, matVec swap02Mat (evolMul A x y) =
        evolMul (permAlg swap02Mat A) (matVec swap02Mat x) (matVec swap02Mat y) := by
      intro x y; cases A; cases x; cases y
      simp only [permAlg, evolMul, matVec, matMul, swap02Mat, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]
      congr 1 <;> ac_rfl
    have ⟨hi, h1, h2, h3⟩ := hpush swap02Mat swap02_sq hmap02
    have hd := pair_det_01_ne_zero_of_W0 hi h1 h2 h3
    simp only [matVec, swap02Mat, one_mul, zero_mul, add_zero, zero_add] at hd
    intro h
    apply hd
    calc v.x2 * w.x1 - v.x1 * w.x2 = -(v.x1 * w.x2 - v.x2 * w.x1) := by
            simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      _ = -0 := by rw [h]
      _ = 0 := neg_zero

/-! ### Equivalence properties of `AlgIso` -/

theorem algIso_refl (A : Mat3 K) : AlgIso A A :=
  ⟨matId, matId, by simp only [matMul, matId, mul_one, mul_zero, add_zero, zero_add],
   by simp only [matMul, matId, mul_one, mul_zero, add_zero, zero_add],
   fun x y => by simp only [matVec_id]⟩

theorem algIso_symm {A B : Mat3 K} (h : AlgIso A B) : AlgIso B A := by
  rcases h with ⟨P, Q, hPQ, hQP, hmap⟩
  refine ⟨Q, P, hQP, hPQ, ?_⟩
  intro x y
  have h1 := hmap (matVec Q x) (matVec Q y)
  rw [← matVec_mul, ← matVec_mul, hPQ, matVec_id, matVec_id] at h1
  have h2 := congrArg (matVec Q) h1
  rw [← matVec_mul, hQP, matVec_id] at h2
  exact h2.symm

theorem algIso_trans {A B C : Mat3 K} (h1 : AlgIso A B) (h2 : AlgIso B C) : AlgIso A C := by
  rcases h1 with ⟨P1, Q1, hPQ1, hQP1, hmap1⟩
  rcases h2 with ⟨P2, Q2, hPQ2, hQP2, hmap2⟩
  have hmul_assoc : ∀ M1 M2 M3 : Mat3 K, matMul (matMul M1 M2) M3 = matMul M1 (matMul M2 M3) := by
    intro M1 M2 M3; cases M1; cases M2; cases M3
    simp only [matMul, left_distrib, right_distrib, mul_assoc]
    congr 1 <;> ac_rfl
  have hmul_id_l : ∀ M : Mat3 K, matMul matId M = M := by
    intro M; cases M; simp only [matMul, matId, one_mul, zero_mul, add_zero, zero_add]
  refine ⟨matMul P2 P1, matMul Q1 Q2, ?_, ?_, ?_⟩
  · calc matMul (matMul P2 P1) (matMul Q1 Q2)
        = matMul P2 (matMul (matMul P1 Q1) Q2) := by rw [hmul_assoc, ← hmul_assoc P1 Q1 Q2]
      _ = matMul P2 Q2 := by rw [hPQ1, hmul_id_l]
      _ = matId := hPQ2
  · calc matMul (matMul Q1 Q2) (matMul P2 P1)
        = matMul Q1 (matMul (matMul Q2 P2) P1) := by rw [hmul_assoc, ← hmul_assoc Q2 P2 P1]
      _ = matMul Q1 P1 := by rw [hQP2, hmul_id_l]
      _ = matId := hQP1
  · intro x y
    rw [matVec_mul, hmap1, hmap2, ← matVec_mul, ← matVec_mul]

/-- Uniqueness of solution to the 3×3 Vandermonde system for distinct `z0, z1, z2`. -/
theorem vandermonde3_unique {z0 z1 z2 x0 x1 x2 y0 y1 y2 : K}
    (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2)
    (e0 : x0 + x1 + x2 = y0 + y1 + y2)
    (e1 : z0 * x0 + z1 * x1 + z2 * x2 = z0 * y0 + z1 * y1 + z2 * y2)
    (e2 : z0 * z0 * x0 + z1 * z1 * x1 + z2 * z2 * x2 = z0 * z0 * y0 + z1 * z1 * y1 + z2 * z2 * y2) :
    x0 = y0 ∧ x1 = y1 ∧ x2 = y2 := by
  let d0 := x0 - y0; let d1 := x1 - y1; let d2 := x2 - y2
  have hsub : ∀ p0 p1 p2 q0 q1 q2 : K, p0 + p1 + p2 = q0 + q1 + q2 → (p0 - q0) + (p1 - q1) + (p2 - q2) = 0 := by
    intro p0 p1 p2 q0 q1 q2 h
    simp only [sub_eq_add_neg]
    calc p0 + -q0 + (p1 + -q1) + (p2 + -q2) = (p0 + p1 + p2) + -(q0 + q1 + q2) := by rw [neg_add, neg_add]; ac_rfl
      _ = (q0 + q1 + q2) + -(q0 + q1 + q2) := by rw [h]
      _ = 0 := add_right_neg _
  have s0 : d0 + d1 + d2 = 0 := hsub _ _ _ _ _ _ e0
  have s1 : z0 * d0 + z1 * d1 + z2 * d2 = 0 := by
    dsimp [d0, d1, d2]; rw [mul_sub, mul_sub, mul_sub]; exact hsub _ _ _ _ _ _ e1
  have s2 : z0 * z0 * d0 + z1 * z1 * d1 + z2 * z2 * d2 = 0 := by
    dsimp [d0, d1, d2]; rw [mul_sub, mul_sub, mul_sub]; exact hsub _ _ _ _ _ _ e2
  -- Eliminate d0 using s0 -> (z1 - z0)*d1 + (z2 - z0)*d2 = 0 and (z1^2 - z0^2)*d1 + (z2^2 - z0^2)*d2 = 0!
  have t1 : (z1 - z0) * d1 + (z2 - z0) * d2 = 0 := by
    calc (z1 - z0) * d1 + (z2 - z0) * d2
        = (z0 * d0 + z1 * d1 + z2 * d2) - z0 * (d0 + d1 + d2) := by
            simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_add, neg_neg]
            calc z1 * d1 + -(z0 * d1) + (z2 * d2 + -(z0 * d2))
                = (z0 * d0 + -(z0 * d0)) + (z1 * d1 + -(z0 * d1) + (z2 * d2 + -(z0 * d2))) := by
                    rw [add_right_neg, zero_add]
              _ = _ := by ac_rfl
      _ = 0 - z0 * 0 := by rw [s1, s0]
      _ = 0 := by rw [mul_zero, sub_zero]
  have t2 : (z1 - z0) * z1 * d1 + (z2 - z0) * z2 * d2 = 0 := by
    calc (z1 - z0) * z1 * d1 + (z2 - z0) * z2 * d2
        = (z0 * z0 * d0 + z1 * z1 * d1 + z2 * z2 * d2) - z0 * (z0 * d0 + z1 * d1 + z2 * d2) := by
            simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_add, neg_neg]
            have c0 : z0 * (z0 * d0) = z0 * z0 * d0 := by ac_rfl
            have c1 : z0 * (z1 * d1) = z0 * z1 * d1 := by ac_rfl
            have c2 : z0 * (z2 * d2) = z0 * z2 * d2 := by ac_rfl
            rw [c0, c1, c2]
            calc z1 * z1 * d1 + -(z0 * z1 * d1) + (z2 * z2 * d2 + -(z0 * z2 * d2))
                = (z0 * z0 * d0 + -(z0 * z0 * d0)) +
                  (z1 * z1 * d1 + -(z0 * z1 * d1) + (z2 * z2 * d2 + -(z0 * z2 * d2))) := by
                    rw [add_right_neg, zero_add]
              _ = _ := by ac_rfl
      _ = 0 - z0 * 0 := by rw [s2, s1]
      _ = 0 := by rw [mul_zero, sub_zero]
  have hd2_eq : (z2 - z0) * (z2 - z1) * d2 = 0 := by
    calc (z2 - z0) * (z2 - z1) * d2
        = ((z1 - z0) * z1 * d1 + (z2 - z0) * z2 * d2) - z1 * ((z1 - z0) * d1 + (z2 - z0) * d2) := by
            simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_add, neg_neg]
            have q1 : z1 * (z1 * d1) = z1 * z1 * d1 := by ac_rfl
            have q2 : z1 * (z0 * d1) = z0 * z1 * d1 := by ac_rfl
            have q3 : z1 * (z2 * d2) = z2 * z1 * d2 := by ac_rfl
            have q4 : z1 * (z0 * d2) = z0 * z1 * d2 := by ac_rfl
            rw [q1, q2, q3, q4]
            calc z2 * z2 * d2 + -(z0 * z2 * d2) + (-(z2 * z1 * d2) + z0 * z1 * d2)
                = (z1 * z1 * d1 + -(z1 * z1 * d1)) + (z0 * z1 * d1 + -(z0 * z1 * d1)) +
                  (z2 * z2 * d2 + -(z0 * z2 * d2) + (-(z2 * z1 * d2) + z0 * z1 * d2)) := by
                    rw [add_right_neg, add_right_neg, zero_add, zero_add]
              _ = _ := by ac_rfl
      _ = 0 - z1 * 0 := by rw [t2, t1]
      _ = 0 := by rw [mul_zero, sub_zero]
  have d20 : z2 - z0 ≠ 0 := fun h => h02 (sub_eq_zero.mp h).symm
  have d21 : z2 - z1 ≠ 0 := fun h => h12 (sub_eq_zero.mp h).symm
  have d10 : z1 - z0 ≠ 0 := fun h => h01 (sub_eq_zero.mp h).symm
  have hd2 : d2 = 0 := (mul_eq_zero.mp hd2_eq).resolve_left (mul_ne_zero d20 d21)
  rw [hd2, mul_zero, add_zero] at t1
  have hd1 : d1 = 0 := (mul_eq_zero.mp t1).resolve_left d10
  rw [hd1, hd2, add_zero, add_zero] at s0
  exact ⟨sub_eq_zero.mp s0, sub_eq_zero.mp hd1, sub_eq_zero.mp hd2⟩

/-- Diagonal rescaling isomorphism `P = diag(c0, c1, c2)`. -/
def diagMat (c0 c1 c2 : K) : Mat3 K := ⟨c0, 0, 0,  0, c1, 0,  0, 0, c2⟩

def diagScaleAlg (c0 c1 c2 : K) (A : Mat3 K) : Mat3 K :=
  ⟨A.m00 / c0, A.m01 * c0 / (c1 * c1), A.m02 * c0 / (c2 * c2),
   A.m10 * c1 / (c0 * c0), A.m11 / c1, A.m12 * c1 / (c2 * c2),
   A.m20 * c2 / (c0 * c0), A.m21 * c2 / (c1 * c1), A.m22 / c2⟩

theorem diagScale_map_mul {c0 c1 c2 : K} (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (A : Mat3 K)
    (x y : Vec3 K) :
    matVec (diagMat c0 c1 c2) (evolMul A x y) =
    evolMul (diagScaleAlg c0 c1 c2 A) (matVec (diagMat c0 c1 c2) x) (matVec (diagMat c0 c1 c2) y) := by
  cases A; cases x; cases y
  simp only [evolMul, matVec, diagMat, diagScaleAlg, zero_mul, add_zero, zero_add, left_distrib]
  have f : ∀ (a c d p q : K), d ≠ 0 → c * (a * (p * q)) = a * c / (d * d) * (d * p * (d * q)) := by
    intro a c d p q hd
    have hdd : d * d ≠ 0 := mul_ne_zero hd hd
    calc c * (a * (p * q)) = (a * c / (d * d) * (d * d)) * (p * q) := by rw [mul_div_cancel hdd]; ac_rfl
      _ = a * c / (d * d) * (d * p * (d * q)) := by ac_rfl
  have g : ∀ (a c p q : K), c ≠ 0 → c * (a * (p * q)) = a / c * (c * p * (c * q)) := by
    intro a c p q hc
    calc c * (a * (p * q)) = (a / c * c) * c * (p * q) := by rw [mul_div_cancel hc]; ac_rfl
      _ = a / c * (c * p * (c * q)) := by ac_rfl
  congr 1
  · rw [← g _ _ _ _ h0, ← f _ _ _ _ _ h1, ← f _ _ _ _ _ h2]
  · rw [← f _ _ _ _ _ h0, ← g _ _ _ _ h1, ← f _ _ _ _ _ h2]
  · rw [← f _ _ _ _ _ h0, ← f _ _ _ _ _ h1, ← g _ _ _ _ h2]

theorem algIso_diagScale {c0 c1 c2 : K} (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (A : Mat3 K) :
    AlgIso A (diagScaleAlg c0 c1 c2 A) := by
  refine ⟨diagMat c0 c1 c2, diagMat (1 / c0) (1 / c1) (1 / c2), ?_, ?_, diagScale_map_mul h0 h1 h2 A⟩
  · simp only [matMul, diagMat, matId, mul_zero, zero_mul, add_zero, zero_add,
               div_mul_cancel h0, div_mul_cancel h1, div_mul_cancel h2]
  · simp only [matMul, diagMat, matId, mul_zero, zero_mul, add_zero, zero_add,
               mul_div_cancel h0, mul_div_cancel h1, mul_div_cancel h2]

/-- Main Theorem 2 (Exhaustiveness of Dimension-3 Classification):
    Every 3-dimensional idempotent-free non-solvable evolution algebra over `K` is isomorphic
    to either `algFamily z0 z1 z2` (for some pairwise distinct `z0, z1, z2 : K`)
    or the unique isolated exceptional algebra `algExceptional` (≅ Hu--Wen's `E_2`). -/
theorem q9_dim3_classification_exhaustive {A : Mat3 K}
    (hfree : IdempotentFree A) (hnsolv : ¬ IsSolvable A) :
    (∃ z0 z1 z2 : K, z0 ≠ z1 ∧ z0 ≠ z2 ∧ z1 ≠ z2 ∧ AlgIso A (algFamily z0 z1 z2)) ∨
    AlgIso A algExceptional := by
  rcases q9_dim3_A2_iso_W0 hfree hnsolv with ⟨v, w, hind, hspan, hvv, hvw, hww⟩
  have ⟨hd01, hd02, hd12⟩ := pair_det_ne_zero_of_W0 hind hvv hvw hww
  -- Helper: given an algebra B with v = ⟨1, 1, 1⟩, w = ⟨z0, z1, z2⟩ spanning B^2 with W_0 table, B = algFamily z0 z1 z2!
  have hcase1 : ∀ (B : Mat3 K) (z0 z1 z2 : K), z0 ≠ z1 → z0 ≠ z2 → z1 ≠ z2 →
      (∀ x, derived B 1 x ↔ ∃ a b : K, x = vadd (vsmul a ⟨1, 1, 1⟩) (vsmul b ⟨z0, z1, z2⟩)) →
      evolMul B ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ = vzero →
      evolMul B ⟨1, 1, 1⟩ ⟨z0, z1, z2⟩ = vsmul (1 / twoK) ⟨1, 1, 1⟩ →
      evolMul B ⟨z0, z1, z2⟩ ⟨z0, z1, z2⟩ = vadd ⟨1, 1, 1⟩ ⟨z0, z1, z2⟩ →
      B = algFamily z0 z1 z2 := by
    intro B z0 z1 z2 h01 h02 h12 hsp hv2 hvw2 hw2
    have hc0 : derived B 1 (col0 B) := (derived1_iff_cols B _).mpr ⟨1, 0, 0, by simp only [vsmul_one, vsmul_zero, vadd_vzero]⟩
    have hc1 : derived B 1 (col1 B) := (derived1_iff_cols B _).mpr ⟨0, 1, 0, by simp only [vsmul_one, vsmul_zero, vadd_vzero, vzero_vadd]⟩
    have hc2 : derived B 1 (col2 B) := (derived1_iff_cols B _).mpr ⟨0, 0, 1, by simp only [vsmul_one, vsmul_zero, vadd_vzero, vzero_vadd]⟩
    rcases (hsp _).mp hc0 with ⟨a0, b0, hcol0⟩
    rcases (hsp _).mp hc1 with ⟨a1, b1, hcol1⟩
    rcases (hsp _).mp hc2 with ⟨a2, b2, hcol2⟩
    -- LinIndep2 ⟨1, 1, 1⟩ ⟨z0, z1, z2⟩
    have hind1 : LinIndep2 (⟨1, 1, 1⟩ : Vec3 K) ⟨z0, z1, z2⟩ := by
      intro r s hrs; simp only [vadd, vsmul, vzero, mul_one] at hrs
      injection hrs with e0 e1 _
      have hs : s * (z0 - z1) = 0 := by
        rw [mul_sub, sub_eq_add_neg]
        calc s * z0 + -(s * z1) = (r + s * z0) + -(r + s * z1) := by
                rw [neg_add]; calc s * z0 + -(s * z1) = (r + -r) + (s * z0 + -(s * z1)) := by rw [add_right_neg, zero_add]
                  _ = _ := by ac_rfl
          _ = 0 + -0 := by rw [e0, e1]
          _ = 0 := by rw [neg_zero, add_zero]
      have hs0 : s = 0 := (mul_eq_zero.mp hs).resolve_right (fun h => h01 (sub_eq_zero.mp h))
      rw [hs0, zero_mul, add_zero] at e0; exact ⟨e0, hs0⟩
    -- Extract the 6 linear equations for (a0, a1, a2) and (b0, b1, b2) from hv2, hvw2, hw2!
    have hmul_ab : ∀ x y : Vec3 K,
        evolMul B x y =
        vadd (vsmul (x.x0 * y.x0 * a0 + x.x1 * y.x1 * a1 + x.x2 * y.x2 * a2) ⟨1, 1, 1⟩)
             (vsmul (x.x0 * y.x0 * b0 + x.x1 * y.x1 * b1 + x.x2 * y.x2 * b2) ⟨z0, z1, z2⟩) := by
      intro x y; rw [evolMul_eq_cols, hcol0, hcol1, hcol2]
      simp only [vadd, vsmul, mul_one, left_distrib, right_distrib]
      congr 1 <;> (simp only [mul_assoc]; ac_rfl)
    have hdiff_ind : ∀ p1 q1 p2 q2 : K,
        vadd (vsmul p1 (⟨1, 1, 1⟩ : Vec3 K)) (vsmul q1 ⟨z0, z1, z2⟩) =
        vadd (vsmul p2 ⟨1, 1, 1⟩) (vsmul q2 ⟨z0, z1, z2⟩) → p1 = p2 ∧ q1 = q2 := by
      intro p1 q1 p2 q2 heq
      have hz : vadd (vsmul (p1 - p2) (⟨1, 1, 1⟩ : Vec3 K)) (vsmul (q1 - q2) ⟨z0, z1, z2⟩) = vzero := by
        simp only [vadd, vsmul, vzero, mul_one, sub_mul, sub_eq_add_neg] at heq ⊢
        injection heq with e0 e1 e2
        have f : ∀ u1 u2 u3 u4 : K, u1 + u2 = u3 + u4 → (u1 + -u3) + (u2 + -u4) = 0 := by
          intro u1 u2 u3 u4 h; calc u1 + -u3 + (u2 + -u4) = (u1 + u2) + -(u3 + u4) := by rw [neg_add]; ac_rfl
            _ = 0 := by rw [h, add_right_neg]
        have g : ∀ z : K, (q1 + -q2) * z = q1 * z + -(q2 * z) := fun z => by rw [right_distrib, neg_mul]
        rw [g, g, g, f _ _ _ _ e0, f _ _ _ _ e1, f _ _ _ _ e2]
      have ⟨hp, hq⟩ := hind1 _ _ hz
      exact ⟨sub_eq_zero.mp hp, sub_eq_zero.mp hq⟩
    rw [hmul_ab] at hv2 hvw2 hw2
    simp only [one_mul] at hv2 hvw2 hw2
    have ⟨ha_s0, hb_s0⟩ := hind1 _ _ hv2
    have ⟨ha_s1, hb_s1⟩ := hdiff_ind (z0 * a0 + z1 * a1 + z2 * a2) (z0 * b0 + z1 * b1 + z2 * b2) (1 / twoK) 0
      (by rw [vsmul_zero, vadd_vzero]; exact hvw2)
    have ⟨ha_s2, hb_s2⟩ := hdiff_ind (z0 * z0 * a0 + z1 * z1 * a1 + z2 * z2 * a2)
      (z0 * z0 * b0 + z1 * z1 * b1 + z2 * z2 * b2) 1 1 (by rw [vsmul_one, vsmul_one]; exact hw2)
    -- Compare with algFamily z0 z1 z2 using vandermonde3_unique!
    have ⟨hA0, hA1, hA2⟩ := famA_sums h01 h02 h12
    have hb_eq : b0 = famB z0 z1 z2 ∧ b1 = famB z1 z0 z2 ∧ b2 = famB z2 z0 z1 := by
      apply vandermonde3_unique h01 h02 h12
      · rw [hb_s0, lagrange_sum_0 h01 h02 h12]
      · rw [hb_s1, lagrange_sum_1 h01 h02 h12]
      · rw [hb_s2, lagrange_sum_2 h01 h02 h12]
    have ha_eq : a0 = famA z0 z1 z2 ∧ a1 = famA z1 z0 z2 ∧ a2 = famA z2 z0 z1 := by
      apply vandermonde3_unique h01 h02 h12
      · rw [ha_s0, hA0]
      · rw [ha_s1, hA1]
      · rw [ha_s2, hA2]
    -- Reconstruct B = algFamily z0 z1 z2 column by column!
    cases B with | mk m00 m01 m02 m10 m11 m12 m20 m21 m22 =>
    simp only [col0, col1, col2, vadd, vsmul, mul_one] at hcol0 hcol1 hcol2
    injection hcol0 with r00 r10 r20
    injection hcol1 with r01 r11 r21
    injection hcol2 with r02 r12 r22
    dsimp [algFamily]
    rw [r00, r01, r02, r10, r11, r12, r20, r21, r22, ha_eq.1, ha_eq.2.1, ha_eq.2.2,
        hb_eq.1, hb_eq.2.1, hb_eq.2.2]
  -- Helper for Case 2: given B with v = ⟨1, 1, 0⟩, w = ⟨z0, z1, 1⟩ (z0 ≠ z1) spanning B^2 with W_0 table,
  -- AlgIso B algExceptional!
  have hcase2 : ∀ (B : Mat3 K) (z0 z1 : K), z0 ≠ z1 →
      (∀ x, derived B 1 x ↔ ∃ a b : K, x = vadd (vsmul a ⟨1, 1, 0⟩) (vsmul b ⟨z0, z1, 1⟩)) →
      evolMul B ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ = vzero →
      evolMul B ⟨1, 1, 0⟩ ⟨z0, z1, 1⟩ = vsmul (1 / twoK) ⟨1, 1, 0⟩ →
      evolMul B ⟨z0, z1, 1⟩ ⟨z0, z1, 1⟩ = vadd ⟨1, 1, 0⟩ ⟨z0, z1, 1⟩ →
      AlgIso B algExceptional := by
    intro B z0 z1 h01 hsp hv2 hvw2 hw2
    have hc0 : derived B 1 (col0 B) := (derived1_iff_cols B _).mpr ⟨1, 0, 0, by simp only [vsmul_one, vsmul_zero, vadd_vzero]⟩
    have hc1 : derived B 1 (col1 B) := (derived1_iff_cols B _).mpr ⟨0, 1, 0, by simp only [vsmul_one, vsmul_zero, vadd_vzero, vzero_vadd]⟩
    have hc2 : derived B 1 (col2 B) := (derived1_iff_cols B _).mpr ⟨0, 0, 1, by simp only [vsmul_one, vsmul_zero, vadd_vzero, vzero_vadd]⟩
    rcases (hsp _).mp hc0 with ⟨a0, b0, hcol0⟩
    rcases (hsp _).mp hc1 with ⟨a1, b1, hcol1⟩
    rcases (hsp _).mp hc2 with ⟨a2, b2, hcol2⟩
    have hind2 : LinIndep2 (⟨1, 1, 0⟩ : Vec3 K) ⟨z0, z1, 1⟩ := by
      intro r s hrs; simp only [vadd, vsmul, vzero, mul_one, mul_zero, zero_add] at hrs
      injection hrs with e0 _ e2; rw [e2, zero_mul, add_zero] at e0; exact ⟨e0, e2⟩
    have hmul_ab : ∀ x y : Vec3 K,
        evolMul B x y =
        vadd (vsmul (x.x0 * y.x0 * a0 + x.x1 * y.x1 * a1 + x.x2 * y.x2 * a2) ⟨1, 1, 0⟩)
             (vsmul (x.x0 * y.x0 * b0 + x.x1 * y.x1 * b1 + x.x2 * y.x2 * b2) ⟨z0, z1, 1⟩) := by
      intro x y; rw [evolMul_eq_cols, hcol0, hcol1, hcol2]
      simp only [vadd, vsmul, mul_one, mul_zero, zero_add, left_distrib, right_distrib]
      congr 1 <;> (simp only [mul_assoc]; ac_rfl)
    have hdiff_ind : ∀ p1 q1 p2 q2 : K,
        vadd (vsmul p1 (⟨1, 1, 0⟩ : Vec3 K)) (vsmul q1 ⟨z0, z1, 1⟩) =
        vadd (vsmul p2 ⟨1, 1, 0⟩) (vsmul q2 ⟨z0, z1, 1⟩) → p1 = p2 ∧ q1 = q2 := by
      intro p1 q1 p2 q2 heq
      simp only [vadd, vsmul, mul_one, mul_zero, zero_add] at heq
      injection heq with e0 _ e2
      rw [e2] at e0
      exact ⟨add_right_cancel e0, e2⟩
    rw [hmul_ab] at hv2 hvw2 hw2
    simp only [one_mul, zero_mul, add_zero] at hv2 hvw2 hw2
    have ⟨ha_s0, hb_s0⟩ := hind2 _ _ hv2
    have ⟨ha_s1, hb_s1⟩ := hdiff_ind (z0 * a0 + z1 * a1) (z0 * b0 + z1 * b1) (1 / twoK) 0
      (by rw [vsmul_zero, vadd_vzero]; exact hvw2)
    have ⟨ha_s2, hb_s2⟩ := hdiff_ind (z0 * z0 * a0 + z1 * z1 * a1 + a2)
      (z0 * z0 * b0 + z1 * z1 * b1 + b2) 1 1 (by rw [vsmul_one, vsmul_one]; exact hw2)
    -- Solve for b0, b1, b2, a0, a1, a2!
    have d01 : z0 - z1 ≠ 0 := fun h => h01 (sub_eq_zero.mp h)
    have hb0 : b0 = 0 := by
      have h1 : (z0 - z1) * b0 = 0 := by
        calc (z0 - z1) * b0 = (z0 * b0 + z1 * b1) - z1 * (b0 + b1) := by
                simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_add, neg_neg]
                calc z0 * b0 + -(z1 * b0) = (z1 * b1 + -(z1 * b1)) + (z0 * b0 + -(z1 * b0)) := by
                        rw [add_right_neg, zero_add]
                  _ = _ := by ac_rfl
          _ = 0 - z1 * 0 := by rw [hb_s1, hb_s0]
          _ = 0 := by rw [mul_zero, sub_zero]
      exact (mul_eq_zero.mp h1).resolve_left d01
    have hb1 : b1 = 0 := by rw [hb0, zero_add] at hb_s0; exact hb_s0
    have hb2 : b2 = 1 := by rw [hb0, hb1, mul_zero, mul_zero, add_zero, zero_add] at hb_s2; exact hb_s2
    have ha0 : a0 = 1 / (twoK * (z0 - z1)) := by
      apply mul_left_cancel (mul_ne_zero twoK_ne_zero d01)
      rw [div_mul_cancel (mul_ne_zero twoK_ne_zero d01)]
      calc twoK * (z0 - z1) * a0
          = twoK * ((z0 * a0 + z1 * a1) - z1 * (a0 + a1)) := by
              simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_add, neg_neg]
              have c1 : twoK * (z0 * a0) = twoK * z0 * a0 := by ac_rfl
              have c2 : twoK * (z1 * a0) = twoK * z1 * a0 := by ac_rfl
              rw [← c1, ← c2]
              calc twoK * (z0 * a0) + -(twoK * (z1 * a0))
                  = (twoK * (z1 * a1) + -(twoK * (z1 * a1))) + (twoK * (z0 * a0) + -(twoK * (z1 * a0))) := by
                      rw [add_right_neg, zero_add]
                _ = _ := by ac_rfl
        _ = twoK * (1 / twoK - z1 * 0) := by rw [ha_s1, ha_s0]
        _ = 1 := by rw [mul_zero, sub_zero, div_mul_cancel twoK_ne_zero]
    have ha1 : a1 = -a0 := by
      symm; apply neg_eq_of_add_eq_zero; exact ha_s0
    have ha2 : a2 = 1 - (z0 + z1) / twoK := by
      have hsum : z0 * z0 * a0 + z1 * z1 * a1 = (z0 + z1) / twoK := by
        rw [ha1, mul_neg, ← sub_eq_add_neg, ← sub_mul, ha0]
        have hdiffsq : z0 * z0 - z1 * z1 = (z0 + z1) * (z0 - z1) := by
          simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_neg, neg_mul, neg_add]
          calc z0 * z0 + -(z1 * z1) = (z0 * z1 + -(z0 * z1)) + (z0 * z0 + -(z1 * z1)) := by
                  rw [add_right_neg, zero_add]
            _ = _ := by ac_rfl
        rw [hdiffsq]
        apply mul_left_cancel (mul_ne_zero twoK_ne_zero d01)
        calc twoK * (z0 - z1) * ((z0 + z1) * (z0 - z1) * (1 / (twoK * (z0 - z1))))
            = (z0 + z1) * (z0 - z1) * (twoK * (z0 - z1) * (1 / (twoK * (z0 - z1)))) := by ac_rfl
          _ = (z0 + z1) * (z0 - z1) * 1 := by rw [div_mul_cancel (mul_ne_zero twoK_ne_zero d01)]
          _ = (z0 + z1) * (z0 - z1) := mul_one _
          _ = (z0 - z1) * (twoK * ((z0 + z1) / twoK)) := by rw [div_mul_cancel twoK_ne_zero]; ac_rfl
          _ = twoK * (z0 - z1) * ((z0 + z1) / twoK) := by ac_rfl
      rw [hsum] at ha_s2
      apply add_left_cancel (a := (z0 + z1) / twoK)
      rw [ha_s2, sub_eq_add_neg]
      calc 1 = ((z0 + z1) / twoK + -((z0 + z1) / twoK)) + 1 := by rw [add_right_neg, zero_add]
        _ = (z0 + z1) / twoK + (1 + -((z0 + z1) / twoK)) := by ac_rfl
    -- Now construct the explicit O_2 isomorphism P : B → algExceptional!
    -- Let d = (z0 - z1) / 2 ≠ 0.
    -- In B: f0 = ((1+d)/2) e0 + ((1-d)/2) e1, f1 = ((1-d)/2) e0 + ((1+d)/2) e1, f2 = e2
    -- sends (e0', e1', e2') of algExceptional to (f0, f1, f2) in B!
    -- So Q (algExceptional → B) has columns f0, f1, f2, and P = Q⁻¹ (B → algExceptional)!
    let d : K := (z0 - z1) / twoK
    have hd_ne : d ≠ 0 := div_ne_zero d01 twoK_ne_zero
    let p : K := (1 + d) / twoK
    let m : K := (1 - d) / twoK
    let r : K := (1 + 1 / d) / twoK
    let s : K := (1 - 1 / d) / twoK
    -- Note: p + m = 1, p - m = d, r + s = 1, r - s = 1/d => p*r + m*s = 1, p*s + m*r = 0!
    have hpm_add : p + m = 1 := by
      dsimp [p, m]; rw [← add_div, sub_eq_add_neg]
      calc (1 + d + (1 + -d)) / twoK = ((1 + 1) + (d + -d)) / twoK := by congr 1; ac_rfl
        _ = twoK / twoK := by rw [add_right_neg, add_zero]; rfl
        _ = 1 := div_self twoK_ne_zero
    have hpm_sub : p - m = d := by
      dsimp [p, m]; rw [← sub_div]
      have hnum : (1 + d) - (1 - d) = twoK * d := by
        dsimp [twoK]; simp only [sub_eq_add_neg, neg_add, neg_neg, right_distrib, one_mul]
        calc 1 + d + (-1 + d) = (1 + -1) + (d + d) := by ac_rfl
          _ = d + d := by rw [add_right_neg, zero_add]
      rw [hnum, mul_div_cancel_left twoK_ne_zero]
    have hrs_add : r + s = 1 := by
      dsimp [r, s]; rw [← add_div, sub_eq_add_neg]
      calc (1 + 1 / d + (1 + -(1 / d))) / twoK = ((1 + 1) + (1 / d + -(1 / d))) / twoK := by congr 1; ac_rfl
        _ = twoK / twoK := by rw [add_right_neg, add_zero]; rfl
        _ = 1 := div_self twoK_ne_zero
    have hrs_sub : r - s = 1 / d := by
      dsimp [r, s]; rw [← sub_div]
      have hnum : (1 + 1 / d) - (1 - 1 / d) = twoK * (1 / d) := by
        dsimp [twoK]; simp only [sub_eq_add_neg, neg_add, neg_neg, right_distrib, one_mul]
        calc 1 + 1 / d + (-1 + 1 / d) = (1 + -1) + (1 / d + 1 / d) := by ac_rfl
          _ = 1 / d + 1 / d := by rw [add_right_neg, zero_add]
      rw [hnum, mul_div_cancel_left twoK_ne_zero]
    have hpr_ms : p * r + m * s = 1 := by
      have h2 : (p * r + m * s) * twoK = twoK := by
        calc (p * r + m * s) * twoK
            = (p + m) * (r + s) + (p - m) * (r - s) := by
                dsimp [twoK]; simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_one, mul_neg, neg_mul, neg_neg, neg_add]
                calc p * r + m * s + (p * r + m * s)
                    = (p * s + -(p * s)) + (m * r + -(m * r)) + (p * r + m * s + (p * r + m * s)) := by
                        rw [add_right_neg, add_right_neg, zero_add, zero_add]
                  _ = _ := by ac_rfl
          _ = 1 * 1 + d * (1 / d) := by rw [hpm_add, hrs_add, hpm_sub, hrs_sub]
          _ = twoK := by rw [one_mul, div_mul_cancel hd_ne]; rfl
      exact mul_right_cancel twoK_ne_zero (by rw [h2, one_mul])
    have hps_mr : p * s + m * r = 0 := by
      have h2 : (p * s + m * r) * twoK = 0 := by
        calc (p * s + m * r) * twoK
            = (p + m) * (r + s) - (p - m) * (r - s) := by
                dsimp [twoK]; simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_one, mul_neg, neg_mul, neg_neg, neg_add]
                calc p * s + m * r + (p * s + m * r)
                    = (p * r + -(p * r)) + (m * s + -(m * s)) + (p * s + m * r + (p * s + m * r)) := by
                        rw [add_right_neg, add_right_neg, zero_add, zero_add]
                  _ = _ := by ac_rfl
          _ = 1 * 1 - d * (1 / d) := by rw [hpm_add, hrs_add, hpm_sub, hrs_sub]
          _ = 0 := by rw [one_mul, div_mul_cancel hd_ne, sub_self]
      exact mul_right_cancel twoK_ne_zero (by rw [h2, zero_mul])
    -- Build AlgIso algExceptional B via Q = ⟨p, m, 0,  m, p, 0,  0, 0, 1⟩ and take algIso_symm!
    have hiso_rev : AlgIso algExceptional B := by
      let Q : Mat3 K := ⟨p, m, 0,  m, p, 0,  0, 0, 1⟩
      let P : Mat3 K := ⟨r, s, 0,  s, r, 0,  0, 0, 1⟩
      have hQP : matMul Q P = matId := by
        simp only [matMul, Q, P, matId, mul_zero, zero_mul, add_zero, zero_add, mul_one,
                   hpr_ms, hps_mr]
        have h1 : m * r + p * s = 0 := by rw [add_comm]; exact hps_mr
        have h2 : m * s + p * r = 1 := by rw [add_comm]; exact hpr_ms
        rw [h1, h2]
      have hPQ : matMul P Q = matId := by
        simp only [matMul, Q, P, matId, mul_zero, zero_mul, add_zero, zero_add, mul_one]
        have h1 : r * p + s * m = 1 := by rw [mul_comm r p, mul_comm s m]; exact hpr_ms
        have h2 : r * m + s * p = 0 := by rw [mul_comm r m, mul_comm s p, add_comm]; exact hps_mr
        have h3 : s * p + r * m = 0 := by rw [mul_comm s p, mul_comm r m]; exact hps_mr
        have h4 : s * m + r * p = 1 := by rw [mul_comm s m, mul_comm r p, add_comm]; exact hpr_ms
        rw [h1, h2, h3, h4]
      refine ⟨Q, P, hQP, hPQ, ?_⟩
      -- Check matVec Q (evolMul algExceptional x y) = evolMul B (matVec Q x) (matVec Q y)!
      have ha0_d : a0 = 1 / (twoK * twoK * d) := by
        rw [ha0]; congr 1; dsimp [d]; rw [mul_assoc, div_mul_cancel twoK_ne_zero]
      have h_pm_diff : (p * p - m * m) * a0 = 1 / (twoK * twoK) := by
        have hsq : p * p - m * m = (p + m) * (p - m) := by
          simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_neg, neg_mul, neg_add]
          calc p * p + -(m * m) = (p * m + -(p * m)) + (p * p + -(m * m)) := by rw [add_right_neg, zero_add]
            _ = _ := by ac_rfl
        rw [hsq, hpm_add, hpm_sub, one_mul, ha0_d]
        apply mul_left_cancel (mul_ne_zero (mul_ne_zero twoK_ne_zero twoK_ne_zero) hd_ne)
        rw [mul_assoc (twoK * twoK) d (1 / (twoK * twoK)), mul_comm d (1 / (twoK * twoK)),
            ← mul_assoc (twoK * twoK) (1 / (twoK * twoK)) d,
            div_mul_cancel (mul_ne_zero twoK_ne_zero twoK_ne_zero), one_mul]
        calc twoK * twoK * d * (d * (1 / (twoK * twoK * d)))
            = d * (twoK * twoK * d * (1 / (twoK * twoK * d))) := by ac_rfl
          _ = d * 1 := by rw [div_mul_cancel (mul_ne_zero (mul_ne_zero twoK_ne_zero twoK_ne_zero) hd_ne)]
          _ = d := mul_one _
      have ha2_p : a2 + z0 = twoK * p := by
        rw [ha2]; dsimp [p, d]
        apply mul_left_cancel twoK_ne_zero
        rw [div_mul_cancel twoK_ne_zero, left_distrib, left_distrib, mul_one, mul_sub,
            div_mul_cancel twoK_ne_zero, div_mul_cancel twoK_ne_zero]
        dsimp [twoK]; simp only [sub_eq_add_neg, left_distrib, right_distrib, one_mul, mul_one, neg_add]
        calc (1 + 1) + (-(z0) + -(z1)) + (z0 + z0) = (z0 + -z0) + (1 + 1 + (z0 + -z1)) := by ac_rfl
          _ = 1 + 1 + (z0 + -z1) := by rw [add_right_neg, zero_add]
      have ha2_m : a2 + z1 = twoK * m := by
        rw [ha2]; dsimp [m, d]
        apply mul_left_cancel twoK_ne_zero
        rw [div_mul_cancel twoK_ne_zero, left_distrib, mul_sub, mul_sub, mul_one,
            div_mul_cancel twoK_ne_zero, div_mul_cancel twoK_ne_zero]
        dsimp [twoK]; simp only [sub_eq_add_neg, left_distrib, right_distrib, one_mul, mul_one, neg_add, neg_neg]
        calc (1 + 1) + (-(z0) + -(z1)) + (z1 + z1) = (z1 + -z1) + (1 + 1 + (-z0 + z1)) := by ac_rfl
          _ = 1 + 1 + (-z0 + z1) := by rw [add_right_neg, zero_add]
      intro x y
      rw [hmul_ab]
      cases x with | mk x0 x1 x2 =>
      cases y with | mk y0 y1 y2 =>
      simp only [evolMul, matVec, algExceptional, Q, vadd, vsmul, mul_zero, zero_mul,
                 add_zero, zero_add, mul_one, one_mul, hb0, hb1, hb2]
      have hquad : (p * x0 + m * x1) * (p * y0 + m * y1) * a0 +
                   (m * x0 + p * x1) * (m * y0 + p * y1) * a1 =
                   (1 / (twoK * twoK)) * (x0 * y0) - (1 / (twoK * twoK)) * (x1 * y1) := by
        rw [ha1, mul_neg, ← sub_eq_add_neg, ← sub_mul]
        have hdiff : (p * x0 + m * x1) * (p * y0 + m * y1) - (m * x0 + p * x1) * (m * y0 + p * y1) =
                     (p * p - m * m) * (x0 * y0) - (p * p - m * m) * (x1 * y1) := by
          simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_mul, mul_neg, neg_neg]
          have t1 : p * x0 * (p * y0) = p * p * (x0 * y0) := by ac_rfl
          have t2 : p * x0 * (m * y1) = p * m * (x0 * y1) := by ac_rfl
          have t3 : m * x1 * (p * y0) = p * m * (x1 * y0) := by ac_rfl
          have t4 : m * x1 * (m * y1) = m * m * (x1 * y1) := by ac_rfl
          have t5 : m * x0 * (m * y0) = m * m * (x0 * y0) := by ac_rfl
          have t6 : m * x0 * (p * y1) = p * m * (x0 * y1) := by ac_rfl
          have t7 : p * x1 * (m * y0) = p * m * (x1 * y0) := by ac_rfl
          have t8 : p * x1 * (p * y1) = p * p * (x1 * y1) := by ac_rfl
          rw [t1, t2, t3, t4, t5, t6, t7, t8]
          generalize p * m * (x0 * y1) = U
          generalize p * m * (x1 * y0) = V
          calc _ = (U + -U) + (V + -V) + (p * p * (x0 * y0) + -(m * m * (x0 * y0)) +
                   (-(p * p * (x1 * y1)) + m * m * (x1 * y1))) := by ac_rfl
            _ = _ := by rw [add_right_neg, add_right_neg, zero_add, zero_add]
        rw [hdiff, sub_mul, mul_comm (p * p - m * m) (x0 * y0), mul_assoc (x0 * y0) (p * p - m * m) a0, h_pm_diff,
            mul_comm (p * p - m * m) (x1 * y1), mul_assoc (x1 * y1) (p * p - m * m) a0, h_pm_diff,
            mul_comm (x0 * y0), mul_comm (x1 * y1)]
      rw [hquad]
      congr 1
      · -- x0 coordinate: p*(q*x0*y0 - q*x1*y1 + 2*x2*y2) + m*(q*x0*y0 - q*x1*y1) = (q*x0*y0 - q*x1*y1) + (a2 + z0)*x2*y2
        have hp1 : p * (1 / (twoK * twoK) * (x0 * y0) + -(1 / (twoK * twoK)) * (x1 * y1) + twoK * (x2 * y2)) +
                   m * (1 / (twoK * twoK) * (x0 * y0) + -(1 / (twoK * twoK)) * (x1 * y1)) =
                   (p + m) * (1 / (twoK * twoK) * (x0 * y0) - 1 / (twoK * twoK) * (x1 * y1)) +
                   (twoK * p) * (x2 * y2) := by
          simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_add]
          have t1 : p * (twoK * (x2 * y2)) = twoK * p * (x2 * y2) := by ac_rfl
          rw [t1]; ac_rfl
        rw [hp1, hpm_add, one_mul, ← ha2_p, right_distrib]
        simp only [sub_eq_add_neg]; ac_rfl
      · -- x1 coordinate
        have hm1 : m * (1 / (twoK * twoK) * (x0 * y0) + -(1 / (twoK * twoK)) * (x1 * y1) + twoK * (x2 * y2)) +
                   p * (1 / (twoK * twoK) * (x0 * y0) + -(1 / (twoK * twoK)) * (x1 * y1)) =
                   (p + m) * (1 / (twoK * twoK) * (x0 * y0) - 1 / (twoK * twoK) * (x1 * y1)) +
                   (twoK * m) * (x2 * y2) := by
          simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_add]
          have t1 : m * (twoK * (x2 * y2)) = twoK * m * (x2 * y2) := by ac_rfl
          rw [t1]; ac_rfl
        rw [hm1, hpm_add, one_mul, ← ha2_m, right_distrib]
        simp only [sub_eq_add_neg]; ac_rfl
    exact algIso_symm hiso_rev
  -- Helper: push A2IsoW0 along any AlgIso!
  have hpush_W0 : ∀ (B1 B2 : Mat3 K) (P Q : Mat3 K) (v1 w1 : Vec3 K),
      matMul P Q = matId → matMul Q P = matId →
      (∀ x y, matVec P (evolMul B1 x y) = evolMul B2 (matVec P x) (matVec P y)) →
      (∀ x, derived B1 1 x ↔ ∃ a b, x = vadd (vsmul a v1) (vsmul b w1)) →
      evolMul B1 v1 v1 = vzero →
      evolMul B1 v1 w1 = vsmul (1 / twoK) v1 →
      evolMul B1 w1 w1 = vadd v1 w1 →
      (∀ x, derived B2 1 x ↔ ∃ a b, x = vadd (vsmul a (matVec P v1)) (vsmul b (matVec P w1))) ∧
      evolMul B2 (matVec P v1) (matVec P v1) = vzero ∧
      evolMul B2 (matVec P v1) (matVec P w1) = vsmul (1 / twoK) (matVec P v1) ∧
      evolMul B2 (matVec P w1) (matVec P w1) = vadd (matVec P v1) (matVec P w1) := by
    intro B1 B2 P Q v1 w1 hPQ hQP hmap hsp1 hv1 hvw1 hw1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      have hpre : derived B2 1 x ↔ derived B1 1 (matVec Q x) := by
        constructor
        · intro hx
          change LinSpan _ x at hx
          induction hx with
          | zero => rw [matVec_vzero]; exact LinSpan.zero
          | of h =>
            rcases h with ⟨a, b, _, _, rfl⟩
            apply LinSpan.of
            refine ⟨matVec Q a, matVec Q b, trivial, trivial, ?_⟩
            have hm := hmap (matVec Q a) (matVec Q b)
            rw [← matVec_mul, ← matVec_mul, hPQ, matVec_id, matVec_id] at hm
            have hm2 := congrArg (matVec Q) hm
            rw [← matVec_mul, hQP, matVec_id] at hm2
            exact hm2
          | add _ _ iha ihb => rw [matVec_vadd]; exact LinSpan.add iha ihb
          | smul c _ iha => rw [matVec_vsmul]; exact LinSpan.smul c iha
        · intro hx
          have hmap_span : ∀ y, derived B1 1 y → derived B2 1 (matVec P y) := by
            intro y hy
            change LinSpan _ y at hy
            induction hy with
            | zero => rw [matVec_vzero]; exact LinSpan.zero
            | of h =>
              rcases h with ⟨a, b, _, _, rfl⟩
              rw [hmap]; exact LinSpan.of ⟨matVec P a, matVec P b, trivial, trivial, rfl⟩
            | add _ _ iha ihb => rw [matVec_vadd]; exact LinSpan.add iha ihb
            | smul c _ iha => rw [matVec_vsmul]; exact LinSpan.smul c iha
          have hxP := hmap_span (matVec Q x) hx
          rw [← matVec_mul, hPQ, matVec_id] at hxP; exact hxP
      rw [hpre, hsp1]
      constructor
      · rintro ⟨a, b, hq⟩
        refine ⟨a, b, ?_⟩
        have h1 := congrArg (matVec P) hq
        rw [← matVec_mul, hPQ, matVec_id, matVec_vadd, matVec_vsmul, matVec_vsmul] at h1
        exact h1
      · rintro ⟨a, b, rfl⟩
        refine ⟨a, b, ?_⟩
        rw [matVec_vadd, matVec_vsmul, matVec_vsmul, ← matVec_mul, ← matVec_mul, hQP, matVec_id, matVec_id]
    · rw [← hmap, hv1, matVec_vzero]
    · rw [← hmap, hvw1, matVec_vsmul]
    · rw [← hmap, hw1, matVec_vadd]
  -- Now split on whether all v.x0, v.x1, v.x2 are non-zero!
  by_cases h0 : v.x0 ≠ 0
  · by_cases h1 : v.x1 ≠ 0
    · by_cases h2 : v.x2 ≠ 0
      · -- Case 1: all three v.x_i ≠ 0! Diagonal rescale by (1/v.x0, 1/v.x1, 1/v.x2)!
        let c0 := 1 / v.x0; let c1 := 1 / v.x1; let c2 := 1 / v.x2
        have hc0 : c0 ≠ 0 := div_ne_zero one_ne_zero h0
        have hc1 : c1 ≠ 0 := div_ne_zero one_ne_zero h1
        have hc2 : c2 ≠ 0 := div_ne_zero one_ne_zero h2
        let B := diagScaleAlg c0 c1 c2 A
        have hiso : AlgIso A B := algIso_diagScale hc0 hc1 hc2 A
        rcases hiso with ⟨P, Q, hPQ, hQP, hmap⟩
        -- Note P = diagMat c0 c1 c2! Wait: let's just use the explicit proof of algIso_diagScale!
        have hPv : matVec (diagMat c0 c1 c2) v = ⟨1, 1, 1⟩ := by
          simp only [matVec, diagMat, zero_mul, add_zero, zero_add]
          dsimp [c0, c1, c2]; rw [mul_div_cancel h0, mul_div_cancel h1, mul_div_cancel h2]
        let z0 := w.x0 / v.x0; let z1 := w.x1 / v.x1; let z2 := w.x2 / v.x2
        have hPw : matVec (diagMat c0 c1 c2) w = ⟨z0, z1, z2⟩ := by
          simp only [matVec, diagMat, zero_mul, add_zero, zero_add]
          dsimp [c0, c1, c2, z0, z1, z2]
          simp only [div_eq_mul_inv, one_mul, mul_comm]
        have hz01 : z0 ≠ z1 := by
          intro h; apply hd01
          have h1' : v.x0 * v.x1 * (z0 - z1) = -(v.x0 * w.x1 - v.x1 * w.x0) := by
            dsimp [z0, z1]; rw [mul_sub]
            have t1 : v.x0 * v.x1 * (w.x0 / v.x0) = v.x1 * w.x0 := by
              calc v.x0 * v.x1 * (w.x0 / v.x0) = v.x1 * (v.x0 * (w.x0 / v.x0)) := by ac_rfl
                _ = v.x1 * w.x0 := by rw [div_mul_cancel h0]
            have t2 : v.x0 * v.x1 * (w.x1 / v.x1) = v.x0 * w.x1 := by
              calc v.x0 * v.x1 * (w.x1 / v.x1) = v.x0 * (v.x1 * (w.x1 / v.x1)) := by ac_rfl
                _ = v.x0 * w.x1 := by rw [div_mul_cancel h1]
            rw [t1, t2]; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
          rw [h, sub_self, mul_zero] at h1'; exact neg_eq_zero.mp h1'.symm
        have hz02 : z0 ≠ z2 := by
          intro h; apply hd02
          have h1' : v.x0 * v.x2 * (z0 - z2) = -(v.x0 * w.x2 - v.x2 * w.x0) := by
            dsimp [z0, z2]; rw [mul_sub]
            have t1 : v.x0 * v.x2 * (w.x0 / v.x0) = v.x2 * w.x0 := by
              calc v.x0 * v.x2 * (w.x0 / v.x0) = v.x2 * (v.x0 * (w.x0 / v.x0)) := by ac_rfl
                _ = v.x2 * w.x0 := by rw [div_mul_cancel h0]
            have t2 : v.x0 * v.x2 * (w.x2 / v.x2) = v.x0 * w.x2 := by
              calc v.x0 * v.x2 * (w.x2 / v.x2) = v.x0 * (v.x2 * (w.x2 / v.x2)) := by ac_rfl
                _ = v.x0 * w.x2 := by rw [div_mul_cancel h2]
            rw [t1, t2]; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
          rw [h, sub_self, mul_zero] at h1'; exact neg_eq_zero.mp h1'.symm
        have hz12 : z1 ≠ z2 := by
          intro h; apply hd12
          have h1' : v.x1 * v.x2 * (z1 - z2) = -(v.x1 * w.x2 - v.x2 * w.x1) := by
            dsimp [z1, z2]; rw [mul_sub]
            have t1 : v.x1 * v.x2 * (w.x1 / v.x1) = v.x2 * w.x1 := by
              calc v.x1 * v.x2 * (w.x1 / v.x1) = v.x2 * (v.x1 * (w.x1 / v.x1)) := by ac_rfl
                _ = v.x2 * w.x1 := by rw [div_mul_cancel h1]
            have t2 : v.x1 * v.x2 * (w.x2 / v.x2) = v.x1 * w.x2 := by
              calc v.x1 * v.x2 * (w.x2 / v.x2) = v.x1 * (v.x2 * (w.x2 / v.x2)) := by ac_rfl
                _ = v.x1 * w.x2 := by rw [div_mul_cancel h2]
            rw [t1, t2]; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
          rw [h, sub_self, mul_zero] at h1'; exact neg_eq_zero.mp h1'.symm
        have hdiag_PQ : matMul (diagMat c0 c1 c2) (diagMat (1 / c0) (1 / c1) (1 / c2)) = matId := by
          simp only [matMul, diagMat, matId, mul_zero, zero_mul, add_zero, zero_add,
                     div_mul_cancel hc0, div_mul_cancel hc1, div_mul_cancel hc2]
        have hdiag_QP : matMul (diagMat (1 / c0) (1 / c1) (1 / c2)) (diagMat c0 c1 c2) = matId := by
          simp only [matMul, diagMat, matId, mul_zero, zero_mul, add_zero, zero_add,
                     mul_div_cancel hc0, mul_div_cancel hc1, mul_div_cancel hc2]
        have hdiag_map := diagScale_map_mul hc0 hc1 hc2 A
        have ⟨hspB, hvB, hvwB, hwB⟩ := hpush_W0 A B (diagMat c0 c1 c2) (diagMat (1 / c0) (1 / c1) (1 / c2))
          v w hdiag_PQ hdiag_QP hdiag_map hspan hvv hvw hww
        rw [hPv] at hspB hvB hvwB hwB; rw [hPw] at hspB hvwB hwB
        have hBeq : B = algFamily z0 z1 z2 := hcase1 B z0 z1 z2 hz01 hz02 hz12 hspB hvB hvwB hwB
        left
        refine ⟨z0, z1, z2, hz01, hz02, hz12, ?_⟩
        rw [← hBeq]; exact ⟨diagMat c0 c1 c2, diagMat (1 / c0) (1 / c1) (1 / c2), hdiag_PQ, hdiag_QP, hdiag_map⟩
      · -- Case 2a: v.x2 = 0, v.x0 ≠ 0, v.x1 ≠ 0!
        have hv2z : v.x2 = 0 := Classical.not_not.mp h2
        have hw2_ne : w.x2 ≠ 0 := by
          intro hw2z; rw [hv2z, hw2z, mul_zero, zero_mul, sub_self] at hd02; exact hd02 rfl
        let c0 := 1 / v.x0; let c1 := 1 / v.x1; let c2 := 1 / w.x2
        have hc0 : c0 ≠ 0 := div_ne_zero one_ne_zero h0
        have hc1 : c1 ≠ 0 := div_ne_zero one_ne_zero h1
        have hc2 : c2 ≠ 0 := div_ne_zero one_ne_zero hw2_ne
        let B := diagScaleAlg c0 c1 c2 A
        have hPv : matVec (diagMat c0 c1 c2) v = ⟨1, 1, 0⟩ := by
          simp only [matVec, diagMat, hv2z, zero_mul, mul_zero, add_zero, zero_add]
          dsimp [c0, c1]; rw [mul_div_cancel h0, mul_div_cancel h1]
        let z0 := w.x0 / v.x0; let z1 := w.x1 / v.x1
        have hPw : matVec (diagMat c0 c1 c2) w = ⟨z0, z1, 1⟩ := by
          simp only [matVec, diagMat, zero_mul, add_zero, zero_add]
          dsimp [c0, c1, c2, z0, z1]
          rw [mul_div_cancel hw2_ne]
          simp only [div_eq_mul_inv, one_mul, mul_comm]
        have hz01 : z0 ≠ z1 := by
          intro h; apply hd01
          have h1' : v.x0 * v.x1 * (z0 - z1) = -(v.x0 * w.x1 - v.x1 * w.x0) := by
            dsimp [z0, z1]; rw [mul_sub]
            have t1 : v.x0 * v.x1 * (w.x0 / v.x0) = v.x1 * w.x0 := by
              calc v.x0 * v.x1 * (w.x0 / v.x0) = v.x1 * (v.x0 * (w.x0 / v.x0)) := by ac_rfl
                _ = v.x1 * w.x0 := by rw [div_mul_cancel h0]
            have t2 : v.x0 * v.x1 * (w.x1 / v.x1) = v.x0 * w.x1 := by
              calc v.x0 * v.x1 * (w.x1 / v.x1) = v.x0 * (v.x1 * (w.x1 / v.x1)) := by ac_rfl
                _ = v.x0 * w.x1 := by rw [div_mul_cancel h1]
            rw [t1, t2]; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
          rw [h, sub_self, mul_zero] at h1'; exact neg_eq_zero.mp h1'.symm
        have hdiag_PQ : matMul (diagMat c0 c1 c2) (diagMat (1 / c0) (1 / c1) (1 / c2)) = matId := by
          simp only [matMul, diagMat, matId, mul_zero, zero_mul, add_zero, zero_add,
                     div_mul_cancel hc0, div_mul_cancel hc1, div_mul_cancel hc2]
        have hdiag_QP : matMul (diagMat (1 / c0) (1 / c1) (1 / c2)) (diagMat c0 c1 c2) = matId := by
          simp only [matMul, diagMat, matId, mul_zero, zero_mul, add_zero, zero_add,
                     mul_div_cancel hc0, mul_div_cancel hc1, mul_div_cancel hc2]
        have hdiag_map := diagScale_map_mul hc0 hc1 hc2 A
        have ⟨hspB, hvB, hvwB, hwB⟩ := hpush_W0 A B (diagMat c0 c1 c2) (diagMat (1 / c0) (1 / c1) (1 / c2))
          v w hdiag_PQ hdiag_QP hdiag_map hspan hvv hvw hww
        rw [hPv] at hspB hvB hvwB hwB; rw [hPw] at hspB hvwB hwB
        right
        exact algIso_trans ⟨diagMat c0 c1 c2, diagMat (1 / c0) (1 / c1) (1 / c2), hdiag_PQ, hdiag_QP, hdiag_map⟩
          (hcase2 B z0 z1 hz01 hspB hvB hvwB hwB)
    · -- Case 2b: v.x1 = 0 (so v.x0 ≠ 0, v.x2 ≠ 0): swap 1 and 2, then same as Case 2a!
      have hv1z : v.x1 = 0 := Classical.not_not.mp h1
      have hv2_ne : v.x2 ≠ 0 := by
        intro hv2z; simp only [hv1z, hv2z, zero_mul, sub_self] at hd12; exact hd12 rfl
      have hw1_ne : w.x1 ≠ 0 := by
        intro hw1z; rw [hv1z, hw1z, mul_zero, zero_mul, sub_self] at hd01; exact hd01 rfl
      let A1 := permAlg swap12Mat A
      have hmap12 : ∀ x y, matVec swap12Mat (evolMul A x y) = evolMul A1 (matVec swap12Mat x) (matVec swap12Mat y) := by
        intro x y; cases A; cases x; cases y
        simp only [A1, permAlg, evolMul, matVec, matMul, swap12Mat, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]
        congr 1 <;> ac_rfl
      have ⟨hsp1, hv1, hvw1, hw1⟩ := hpush_W0 A A1 swap12Mat swap12Mat v w swap12_sq swap12_sq hmap12 hspan hvv hvw hww
      let c0 := 1 / v.x0; let c1 := 1 / v.x2; let c2 := 1 / w.x1
      have hc0 : c0 ≠ 0 := div_ne_zero one_ne_zero h0
      have hc1 : c1 ≠ 0 := div_ne_zero one_ne_zero hv2_ne
      have hc2 : c2 ≠ 0 := div_ne_zero one_ne_zero hw1_ne
      let B := diagScaleAlg c0 c1 c2 A1
      have hPv : matVec (diagMat c0 c1 c2) (matVec swap12Mat v) = ⟨1, 1, 0⟩ := by
        simp only [matVec, diagMat, swap12Mat, hv1z, one_mul, zero_mul, mul_zero, add_zero, zero_add]
        dsimp [c0, c1]; rw [mul_div_cancel h0, mul_div_cancel hv2_ne]
      let z0 := w.x0 / v.x0; let z1 := w.x2 / v.x2
      have hPw : matVec (diagMat c0 c1 c2) (matVec swap12Mat w) = ⟨z0, z1, 1⟩ := by
        simp only [matVec, diagMat, swap12Mat, one_mul, zero_mul, add_zero, zero_add]
        dsimp [c0, c1, c2, z0, z1]; rw [mul_div_cancel hw1_ne]; simp only [div_eq_mul_inv, one_mul, mul_comm]
      have hz01 : z0 ≠ z1 := by
        intro h; apply hd02
        have h1' : v.x0 * v.x2 * (z0 - z1) = -(v.x0 * w.x2 - v.x2 * w.x0) := by
          dsimp [z0, z1]; rw [mul_sub]
          have t1 : v.x0 * v.x2 * (w.x0 / v.x0) = v.x2 * w.x0 := by
            calc v.x0 * v.x2 * (w.x0 / v.x0) = v.x2 * (v.x0 * (w.x0 / v.x0)) := by ac_rfl
              _ = v.x2 * w.x0 := by rw [div_mul_cancel h0]
          have t2 : v.x0 * v.x2 * (w.x2 / v.x2) = v.x0 * w.x2 := by
            calc v.x0 * v.x2 * (w.x2 / v.x2) = v.x0 * (v.x2 * (w.x2 / v.x2)) := by ac_rfl
              _ = v.x0 * w.x2 := by rw [div_mul_cancel hv2_ne]
          rw [t1, t2]; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
        rw [h, sub_self, mul_zero] at h1'; exact neg_eq_zero.mp h1'.symm
      have hdiag_PQ : matMul (diagMat c0 c1 c2) (diagMat (1 / c0) (1 / c1) (1 / c2)) = matId := by
        simp only [matMul, diagMat, matId, mul_zero, zero_mul, add_zero, zero_add,
                   div_mul_cancel hc0, div_mul_cancel hc1, div_mul_cancel hc2]
      have hdiag_QP : matMul (diagMat (1 / c0) (1 / c1) (1 / c2)) (diagMat c0 c1 c2) = matId := by
        simp only [matMul, diagMat, matId, mul_zero, zero_mul, add_zero, zero_add,
                   mul_div_cancel hc0, mul_div_cancel hc1, mul_div_cancel hc2]
      have hdiag_map := diagScale_map_mul hc0 hc1 hc2 A1
      have ⟨hspB, hvB, hvwB, hwB⟩ := hpush_W0 A1 B (diagMat c0 c1 c2) (diagMat (1 / c0) (1 / c1) (1 / c2))
        (matVec swap12Mat v) (matVec swap12Mat w) hdiag_PQ hdiag_QP hdiag_map hsp1 hv1 hvw1 hw1
      rw [hPv] at hspB hvB hvwB hwB; rw [hPw] at hspB hvwB hwB
      right
      exact algIso_trans (algIso_swap12 A)
        (algIso_trans ⟨diagMat c0 c1 c2, diagMat (1 / c0) (1 / c1) (1 / c2), hdiag_PQ, hdiag_QP, hdiag_map⟩
          (hcase2 B z0 z1 hz01 hspB hvB hvwB hwB))
  · -- Case 2c: v.x0 = 0 (so v.x1 ≠ 0, v.x2 ≠ 0): swap 0 and 2, then same as Case 2a!
    have hv0z : v.x0 = 0 := Classical.not_not.mp h0
    have hv1_ne : v.x1 ≠ 0 := by
      intro hv1z; simp only [hv0z, hv1z, zero_mul, sub_self] at hd01; exact hd01 rfl
    have hv2_ne : v.x2 ≠ 0 := by
      intro hv2z; simp only [hv0z, hv2z, zero_mul, sub_self] at hd02; exact hd02 rfl
    have hw0_ne : w.x0 ≠ 0 := by
      intro hw0z; rw [hv0z, hw0z, mul_zero, zero_mul, sub_self] at hd01; exact hd01 rfl
    let A1 := permAlg swap02Mat A
    have hmap02 : ∀ x y, matVec swap02Mat (evolMul A x y) = evolMul A1 (matVec swap02Mat x) (matVec swap02Mat y) := by
      intro x y; cases A; cases x; cases y
      simp only [A1, permAlg, evolMul, matVec, matMul, swap02Mat, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]
      congr 1 <;> ac_rfl
    have ⟨hsp1, hv1, hvw1, hw1⟩ := hpush_W0 A A1 swap02Mat swap02Mat v w swap02_sq swap02_sq hmap02 hspan hvv hvw hww
    let c0 := 1 / v.x2; let c1 := 1 / v.x1; let c2 := 1 / w.x0
    have hc0 : c0 ≠ 0 := div_ne_zero one_ne_zero hv2_ne
    have hc1 : c1 ≠ 0 := div_ne_zero one_ne_zero hv1_ne
    have hc2 : c2 ≠ 0 := div_ne_zero one_ne_zero hw0_ne
    let B := diagScaleAlg c0 c1 c2 A1
    have hPv : matVec (diagMat c0 c1 c2) (matVec swap02Mat v) = ⟨1, 1, 0⟩ := by
      simp only [matVec, diagMat, swap02Mat, hv0z, one_mul, zero_mul, mul_zero, add_zero, zero_add]
      dsimp [c0, c1]; rw [mul_div_cancel hv2_ne, mul_div_cancel hv1_ne]
    let z0 := w.x2 / v.x2; let z1 := w.x1 / v.x1
    have hPw : matVec (diagMat c0 c1 c2) (matVec swap02Mat w) = ⟨z0, z1, 1⟩ := by
      simp only [matVec, diagMat, swap02Mat, one_mul, zero_mul, add_zero, zero_add]
      dsimp [c0, c1, c2, z0, z1]; rw [mul_div_cancel hw0_ne]; simp only [div_eq_mul_inv, one_mul, mul_comm]
    have hz01 : z0 ≠ z1 := by
      intro h; apply hd12
      have h1' : v.x1 * v.x2 * (z0 - z1) = v.x1 * w.x2 - v.x2 * w.x1 := by
        dsimp [z0, z1]; rw [mul_sub]
        have t1 : v.x1 * v.x2 * (w.x2 / v.x2) = v.x1 * w.x2 := by
          calc v.x1 * v.x2 * (w.x2 / v.x2) = v.x1 * (v.x2 * (w.x2 / v.x2)) := by ac_rfl
            _ = v.x1 * w.x2 := by rw [div_mul_cancel hv2_ne]
        have t2 : v.x1 * v.x2 * (w.x1 / v.x1) = v.x2 * w.x1 := by
          calc v.x1 * v.x2 * (w.x1 / v.x1) = v.x2 * (v.x1 * (w.x1 / v.x1)) := by ac_rfl
            _ = v.x2 * w.x1 := by rw [div_mul_cancel hv1_ne]
        rw [t1, t2]
      rw [h, sub_self, mul_zero] at h1'; exact h1'.symm
    have hdiag_PQ : matMul (diagMat c0 c1 c2) (diagMat (1 / c0) (1 / c1) (1 / c2)) = matId := by
      simp only [matMul, diagMat, matId, mul_zero, zero_mul, add_zero, zero_add,
                 div_mul_cancel hc0, div_mul_cancel hc1, div_mul_cancel hc2]
    have hdiag_QP : matMul (diagMat (1 / c0) (1 / c1) (1 / c2)) (diagMat c0 c1 c2) = matId := by
      simp only [matMul, diagMat, matId, mul_zero, zero_mul, add_zero, zero_add,
                 mul_div_cancel hc0, mul_div_cancel hc1, mul_div_cancel hc2]
    have hdiag_map := diagScale_map_mul hc0 hc1 hc2 A1
    have ⟨hspB, hvB, hvwB, hwB⟩ := hpush_W0 A1 B (diagMat c0 c1 c2) (diagMat (1 / c0) (1 / c1) (1 / c2))
      (matVec swap02Mat v) (matVec swap02Mat w) hdiag_PQ hdiag_QP hdiag_map hsp1 hv1 hvw1 hw1
    rw [hPv] at hspB hvB hvwB hwB; rw [hPw] at hspB hvwB hwB
    right
    exact algIso_trans (algIso_swap02 A)
      (algIso_trans ⟨diagMat c0 c1 c2, diagMat (1 / c0) (1 / c1) (1 / c2), hdiag_PQ, hdiag_QP, hdiag_map⟩
        (hcase2 B z0 z1 hz01 hspB hvB hvwB hwB))

/-! ### Automorphisms of `W_0`, Disjointness, and Exact Isomorphism Criterion -/

/-- Any algebra isomorphism between two algebras with `W_0` squares acts on the canonical
    `W_0` bases as `P v = v'` and `P w = w' + τ • v'` for some `τ : K`. -/
theorem aut_W0_form {A B : Mat3 K} {P Q : Mat3 K} {v w v' w' : Vec3 K}
    (_hPQ : matMul P Q = matId) (hQP : matMul Q P = matId)
    (hmap : ∀ x y, matVec P (evolMul A x y) = evolMul B (matVec P x) (matVec P y))
    (hind : LinIndep2 v w) (hind' : LinIndep2 v' w')
    (hsp : ∀ x, derived A 1 x ↔ ∃ a b, x = vadd (vsmul a v) (vsmul b w))
    (hsp' : ∀ x, derived B 1 x ↔ ∃ a b, x = vadd (vsmul a v') (vsmul b w'))
    (hvv : evolMul A v v = vzero) (hvw : evolMul A v w = vsmul (1 / twoK) v) (hww : evolMul A w w = vadd v w)
    (hvv' : evolMul B v' v' = vzero) (hvw' : evolMul B v' w' = vsmul (1 / twoK) v') (hww' : evolMul B w' w' = vadd v' w') :
    matVec P v = v' ∧ ∃ τ : K, matVec P w = vadd (vsmul τ v') w' := by
  have hP_der : ∀ x, derived A 1 x → derived B 1 (matVec P x) := by
    intro x hx; change LinSpan _ x at hx
    induction hx with
    | zero => rw [matVec_vzero]; exact LinSpan.zero
    | of h => rcases h with ⟨a, b, _, _, rfl⟩; rw [hmap]; exact LinSpan.of ⟨matVec P a, matVec P b, trivial, trivial, rfl⟩
    | add _ _ ih1 ih2 => rw [matVec_vadd]; exact LinSpan.add ih1 ih2
    | smul c _ ih => rw [matVec_vsmul]; exact LinSpan.smul c ih
  have hv_in : derived A 1 v := (hsp v).mpr ⟨1, 0, by rw [vsmul_one, vsmul_zero, vadd_vzero]⟩
  have hw_in : derived A 1 w := (hsp w).mpr ⟨0, 1, by rw [vsmul_zero, vsmul_one, vzero_vadd]⟩
  rcases (hsp' _).mp (hP_der v hv_in) with ⟨a1, b1, hPv⟩
  rcases (hsp' _).mp (hP_der w hw_in) with ⟨a2, b2, hPw⟩
  have hmul_W0' : ∀ r1 s1 r2 s2 : K,
      evolMul B (vadd (vsmul r1 v') (vsmul s1 w')) (vadd (vsmul r2 v') (vsmul s2 w')) =
      vadd (vsmul ((r1 * s2 + s1 * r2) / twoK + s1 * s2) v') (vsmul (s1 * s2) w') := by
    intro r1 s1 r2 s2
    rw [evolMul_vadd_left, evolMul_vadd_right, evolMul_vadd_right,
        evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
        evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
        hvv', evolMul_comm B w' v', hvw', hww']
    simp only [vsmul_vzero, vzero_vadd, vsmul_vadd, vsmul_vsmul, add_vsmul]
    cases v'; cases w'; simp only [vadd, vsmul, div_eq_mul_inv, right_distrib, one_mul]
    congr 1 <;> (have e1 : r1 * (s2 * Field.inv twoK) = r1 * s2 * Field.inv twoK := by ac_rfl
                 have e2 : s1 * (r2 * Field.inv twoK) = s1 * r2 * Field.inv twoK := by ac_rfl
                 rw [e1, e2]; ac_rfl)
  -- From (P v)^2 = 0: b1 * b1 = 0 => b1 = 0!
  have hPv2 : evolMul B (matVec P v) (matVec P v) = vzero := by rw [← hmap, hvv, matVec_vzero]
  rw [hPv, hmul_W0'] at hPv2
  have hb1 : b1 = 0 := sq_eq_zero.mp (hind' _ _ hPv2).2
  rw [hb1, vsmul_zero, vadd_vzero] at hPv
  -- a1 ≠ 0 (since P v ≠ 0)
  have ha1_ne : a1 ≠ 0 := by
    intro ha1; rw [ha1, vsmul_zero] at hPv
    have hv0 : v = vzero := by
      have := congrArg (matVec Q) hPv
      rw [← matVec_mul, hQP, matVec_id, matVec_vzero] at this; exact this
    exact one_ne_zero (hind 1 0 (by rw [hv0, vsmul_vzero, vsmul_zero, vadd_vzero])).1
  -- From (P v)*(P w) = (1/2) (P v): a1 * b2 / 2 = a1 / 2 => b2 = 1!
  have hPvw : evolMul B (matVec P v) (matVec P w) = vsmul (1 / twoK) (matVec P v) := by
    rw [← hmap, hvw, matVec_vsmul]
  have hPv_eq : vsmul a1 v' = vadd (vsmul a1 v') (vsmul 0 w') := by rw [vsmul_zero, vadd_vzero]
  rw [hPv, hPw] at hPvw
  have hPvw2 : vadd (vsmul (a1 * b2 / twoK) v') (vsmul 0 w') = vadd (vsmul (1 / twoK * a1) v') (vsmul 0 w') := by
    rw [hPv_eq, hmul_W0'] at hPvw
    simp only [zero_mul, add_zero, mul_zero, vsmul_zero, vadd_vzero, vsmul_vsmul] at hPvw ⊢
    exact hPvw
  have hb2 : b2 = 1 := by
    have hdiff : vadd (vsmul (a1 * b2 / twoK - 1 / twoK * a1) v') (vsmul 0 w') = vzero := by
      simp only [vsmul_zero, vadd_vzero] at hPvw2 ⊢
      cases v'; simp only [vsmul, vzero, sub_eq_add_neg, right_distrib, neg_mul] at hPvw2 ⊢
      injection hPvw2 with e0 e1 e2
      simp only [e0, e1, e2, add_right_neg]
    have h1 := sub_eq_zero.mp (hind' _ _ hdiff).1
    apply mul_left_cancel ha1_ne
    apply mul_right_cancel (inv_ne_zero twoK_ne_zero)
    rw [mul_one, ← div_eq_mul_inv, h1, div_eq_mul_inv, one_mul, mul_comm]
  rw [hb2, vsmul_one] at hPw
  -- From (P w)^2 = P v + P w: (a2 + 1) v' + w' = (a1 + a2) v' + w' => a1 = 1!
  have hPww : evolMul B (matVec P w) (matVec P w) = vadd (matVec P v) (matVec P w) := by
    rw [← hmap, hww, matVec_vadd]
  rw [hPv, hPw] at hPww
  have hPw_eq : vadd (vsmul a2 v') w' = vadd (vsmul a2 v') (vsmul 1 w') := by rw [vsmul_one]
  rw [hPw_eq, hmul_W0'] at hPww
  simp only [mul_one, one_mul] at hPww
  have h2a2 : (a2 + a2) / twoK = a2 := by
    have : a2 + a2 = twoK * a2 := by dsimp [twoK]; rw [right_distrib, one_mul]
    rw [this, mul_div_cancel_left twoK_ne_zero]
  rw [h2a2] at hPww
  have ha1 : a1 = 1 := by
    have hdiff : vadd (vsmul (a2 + 1 - (a1 + a2)) v') (vsmul 0 w') = vzero := by
      rw [vsmul_zero, vadd_vzero]
      have h1 : vadd (vsmul (a2 + 1) v') (vsmul 1 w') = vadd (vsmul (a1 + a2) v') (vsmul 1 w') := by
        rw [hPww, add_vsmul, vadd_assoc]
      cases v'; cases w'; simp only [vadd, vsmul, vzero, one_mul, sub_eq_add_neg, right_distrib, neg_mul] at h1 ⊢
      injection h1 with e0 e1 e2
      have c0 := add_right_cancel e0; have c1 := add_right_cancel e1; have c2 := add_right_cancel e2
      simp only [c0, c1, c2, add_right_neg]
    have h1 := sub_eq_zero.mp (hind' _ _ hdiff).1
    have h2 : a2 + 1 = a2 + a1 := by rw [add_comm a2 a1]; exact h1
    exact (add_left_cancel h2).symm
  rw [ha1, vsmul_one] at hPv
  exact ⟨hPv, a2, hPw⟩

/-- Main Theorem 3 (Disjointness):
    No member of the generic two-parameter family `algFamily z0 z1 z2` is isomorphic
    to the isolated exceptional algebra `algExceptional`! -/
theorem algFamily_not_iso_exceptional {z0 z1 z2 : K}
    (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2) :
    ¬ AlgIso (algFamily z0 z1 z2) (algExceptional : Mat3 K) := by
  intro hiso
  rcases algIso_symm hiso with ⟨P, Q, hPQ, hQP, hmap⟩
  -- Canonical W_0 bases:
  -- In algExceptional: v = ⟨1,1,0⟩, w = ⟨1,-1,1⟩
  -- In algFamily z0 z1 z2: v' = ⟨1,1,1⟩, w' = ⟨z0,z1,z2⟩
  rcases algExceptional_A2IsoW0 (K := K) with ⟨v_e, w_e, hind_e, hsp_e, hvv_e, hvw_e, hww_e⟩
  rcases algFamily_A2IsoW0 h01 h02 h12 with ⟨v_f, w_f, hind_f, hsp_f, hvv_f, hvw_f, hww_f⟩
  have ⟨hPv, τ, hPw⟩ := aut_W0_form hPQ hQP hmap hind_e hind_f hsp_e hsp_f
    hvv_e hvw_e hww_e hvv_f hvw_f hww_f
  -- Actually, let's directly use the concrete v_e = ⟨1,1,0⟩ and v_f = ⟨1,1,1⟩!
  -- Notice: in algExceptional, for e0 = ⟨1,0,0⟩ and ANY y, evolMul algExceptional e0 y = (y0 * q) • ⟨1,1,0⟩!
  -- Wait: any nilpotent in W_0 is a scalar multiple of v_e! Specifically ⟨1,1,0⟩ is a non-zero nilpotent in A^2.
  -- Even simpler: for ANY x, y in algExceptional, (evolMul algExceptional e0 y).x2 = 0!
  -- In fact, evolMul algExceptional e0 y is a scalar multiple of ⟨1,1,0⟩, which is in span(v_e) because ⟨1,1,0⟩^2 = 0!
  have hnilp_e : ∃ c : K, (⟨1, 1, 0⟩ : Vec3 K) = vsmul c v_e := by
    have hin : derived (algExceptional : Mat3 K) 1 ⟨1, 1, 0⟩ := by
      rw [derived1_iff_cols]
      refine ⟨twoK * twoK, 0, 0, ?_⟩
      simp only [col0, col1, col2, algExceptional, vadd, vsmul, mul_zero, zero_mul, add_zero,
                 div_mul_cancel (mul_ne_zero twoK_ne_zero twoK_ne_zero)]
    rcases (hsp_e _).mp hin with ⟨a, b, hab⟩
    have hsq0 : evolMul (algExceptional : Mat3 K) ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ = vzero := by
      simp only [evolMul, matVec, algExceptional, vzero, one_mul, zero_mul, mul_one, mul_zero,
                 add_zero, mul_neg, add_right_neg]
    rw [hab] at hsq0
    have hmul : evolMul (algExceptional : Mat3 K) (vadd (vsmul a v_e) (vsmul b w_e))
                                                  (vadd (vsmul a v_e) (vsmul b w_e)) =
                vadd (vsmul (a * b + b * b) v_e) (vsmul (b * b) w_e) := by
      rw [evolMul_vadd_left, evolMul_vadd_right, evolMul_vadd_right,
          evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
          evolMul_vsmul_left, evolMul_vsmul_right, evolMul_vsmul_left, evolMul_vsmul_right,
          hvv_e, evolMul_comm _ w_e v_e, hvw_e, hww_e]
      simp only [vsmul_vzero, vzero_vadd, vsmul_vadd, vsmul_vsmul, add_vsmul]
      have hhalf : a * (b * (1 / (1 + 1))) + b * (a * (1 / (1 + 1))) = a * b := by
        have : a * (b * (1 / (1 + 1))) + b * (a * (1 / (1 + 1))) =
               (a * b) * ((1 + 1) * (1 / (1 + 1))) := by
          rw [right_distrib, one_mul, left_distrib]; congr 1 <;> ac_rfl
        rw [this, div_mul_cancel two_ne_zero, mul_one]
      cases v_e; cases w_e; simp only [vadd, vsmul]
      congr 1 <;> (simp only [← add_assoc]; rw [← right_distrib, hhalf])
    rw [hmul] at hsq0
    have hb0 : b = 0 := sq_eq_zero.mp (hind_e _ _ hsq0).2
    rw [hb0, vsmul_zero, vadd_vzero] at hab
    exact ⟨a, hab⟩
  -- Similarly, v_f is a scalar multiple of ⟨1, 1, 1⟩!
  have hvf_eq : ∃ c : K, v_f = vsmul c ⟨1, 1, 1⟩ := by
    have hv_in : derived (algFamily z0 z1 z2) 1 v_f := (hsp_f v_f).mpr ⟨1, 0, by rw [vsmul_one, vsmul_zero, vadd_vzero]⟩
    -- Use the concrete span of algFamily: every element of derived 1 is r•⟨1,1,1⟩ + s•⟨z0,z1,z2⟩
    rcases (derived1_iff_cols (algFamily z0 z1 z2) v_f).mp hv_in with ⟨c0, c1, c2, hvf⟩
    let a := c0 * famA z0 z1 z2 + c1 * famA z1 z0 z2 + c2 * famA z2 z0 z1
    let b := c0 * famB z0 z1 z2 + c1 * famB z1 z0 z2 + c2 * famB z2 z0 z1
    have hvf_ab : v_f = vadd (vsmul a ⟨1, 1, 1⟩) (vsmul b ⟨z0, z1, z2⟩) := by
      rw [hvf]; dsimp [a, b, col0, col1, col2, algFamily, vadd, vsmul]
      simp only [mul_one, left_distrib, right_distrib]; congr 1 <;> (simp only [mul_assoc]; ac_rfl)
    -- Since v_f^2 = 0, b * b = 0 => b = 0!
    have hsq := hvv_f
    rw [hvf_ab] at hsq
    have ⟨hA0, hA1, hA2⟩ := famA_sums h01 h02 h12
    have hL0 := lagrange_sum_0 h01 h02 h12
    have hL1 := lagrange_sum_1 h01 h02 h12
    have hL2 := lagrange_sum_2 h01 h02 h12
    have hcalc : evolMul (algFamily z0 z1 z2) (vadd (vsmul a ⟨1, 1, 1⟩) (vsmul b ⟨z0, z1, z2⟩))
                                              (vadd (vsmul a ⟨1, 1, 1⟩) (vsmul b ⟨z0, z1, z2⟩)) =
                 vadd (vsmul (a * b + b * b) ⟨1, 1, 1⟩) (vsmul (b * b) ⟨z0, z1, z2⟩) := by
      have hm : ∀ x y : Vec3 K,
          evolMul (algFamily z0 z1 z2) x y =
          vadd (vsmul (x.x0 * y.x0 * famA z0 z1 z2 + x.x1 * y.x1 * famA z1 z0 z2 + x.x2 * y.x2 * famA z2 z0 z1) ⟨1, 1, 1⟩)
               (vsmul (x.x0 * y.x0 * famB z0 z1 z2 + x.x1 * y.x1 * famB z1 z0 z2 + x.x2 * y.x2 * famB z2 z0 z1) ⟨z0, z1, z2⟩) := by
        intro x y; rw [evolMul_eq_cols]
        dsimp [col0, col1, col2, algFamily, vadd, vsmul]
        simp only [mul_one, left_distrib, right_distrib]; congr 1 <;> (simp only [mul_assoc]; ac_rfl)
      rw [hm]
      have h1 : ∀ f0 f1 f2 : K,
          (a * 1 + b * z0) * (a * 1 + b * z0) * f0 +
          (a * 1 + b * z1) * (a * 1 + b * z1) * f1 +
          (a * 1 + b * z2) * (a * 1 + b * z2) * f2 =
          a * a * (f0 + f1 + f2) + twoK * a * b * (z0 * f0 + z1 * f1 + z2 * f2) +
          b * b * (z0 * z0 * f0 + z1 * z1 * f1 + z2 * z2 * f2) := by
        intro f0 f1 f2
        dsimp [twoK]; simp only [mul_one, one_mul, left_distrib, right_distrib, mul_assoc]; ac_rfl
      -- Wait: simplify using h1!
      simp only [vadd, vsmul, mul_one] at *
      rw [h1 (famA z0 z1 z2) (famA z1 z0 z2) (famA z2 z0 z1),
          h1 (famB z0 z1 z2) (famB z1 z0 z2) (famB z2 z0 z1),
          hA0, hA1, hA2, hL0, hL1, hL2]
      have h2ab : twoK * a * b * (1 / twoK) = a * b := by
        calc twoK * a * b * (1 / twoK) = (a * b) * (twoK * (1 / twoK)) := by ac_rfl
          _ = a * b * 1 := by rw [div_mul_cancel twoK_ne_zero]
          _ = a * b := mul_one _
      simp only [mul_zero, zero_add, mul_one, h2ab]
    rw [hcalc] at hsq
    -- Since z0 ≠ z1, b * b = 0!
    simp only [vadd, vsmul, vzero, mul_one] at hsq
    injection hsq with r0 r1 _
    have hbb : b * b * (z0 - z1) = 0 := by
      rw [mul_sub, sub_eq_add_neg]
      calc b * b * z0 + -(b * b * z1)
          = (a * b + b * b + b * b * z0) + -(a * b + b * b + b * b * z1) := by
              rw [neg_add]
              calc b * b * z0 + -(b * b * z1)
                  = ((a * b + b * b) + -(a * b + b * b)) + (b * b * z0 + -(b * b * z1)) := by
                      rw [add_right_neg, zero_add]
                _ = _ := by ac_rfl
        _ = 0 + -0 := by rw [r0, r1]
        _ = 0 := by rw [neg_zero, add_zero]
    have hb0 : b = 0 := sq_eq_zero.mp ((mul_eq_zero.mp hbb).resolve_right (fun h => h01 (sub_eq_zero.mp h)))
    rw [hb0, vsmul_zero, vadd_vzero] at hvf_ab
    exact ⟨a, hvf_ab⟩
  -- NOW THE 3-LINE KILL:
  -- Let u = P e0 ≠ 0! For EVERY z : Vec3 K, evolMul (algFamily z0 z1 z2) u z = P (evolMul algExceptional e0 (Q z))!
  -- Since evolMul algExceptional e0 (Q z) is a scalar multiple of ⟨1,1,0⟩, its image under P is a scalar multiple of ⟨1,1,1⟩!
  -- Testing z = e0, e1, e2 gives u.x0 * famB = 0, u.x1 * famB = 0, u.x2 * famB = 0 => u = 0, contradiction!!
  rcases hnilp_e with ⟨ce, hce⟩
  rcases hvf_eq with ⟨cf, hcf⟩
  let u : Vec3 K := matVec P e0
  have hu_ne : u ≠ vzero := by
    intro hu0
    have he0 : (e0 : Vec3 K) = vzero := by
      have := congrArg (matVec Q) hu0
      rw [← matVec_mul, hQP, matVec_id, matVec_vzero] at this; exact this
    injection he0 with h1 _ _; exact one_ne_zero h1
  have hu_mul : ∀ z : Vec3 K, ∃ k : K, evolMul (algFamily z0 z1 z2) u z = vsmul k ⟨1, 1, 1⟩ := by
    intro z
    have h1 : evolMul (algFamily z0 z1 z2) u z = matVec P (evolMul algExceptional e0 (matVec Q z)) := by
      dsimp [u]; rw [hmap, ← matVec_mul, hPQ, matVec_id]
    have h2 : evolMul (algExceptional : Mat3 K) e0 (matVec Q z) =
              vsmul ((matVec Q z).x0 * (1 / (twoK * twoK))) ⟨1, 1, 0⟩ := by
      simp only [evolMul, matVec, algExceptional, e0, vsmul, one_mul, zero_mul, mul_zero,
                 add_zero, mul_one]
      congr 1 <;> ac_rfl
    rw [h1, h2, matVec_vsmul, hce, matVec_vsmul, hPv, hcf, vsmul_vsmul, vsmul_vsmul]
    exact ⟨_, rfl⟩
  -- Test z = e0, e1, e2!
  have hcol_prop : ∀ (x : K) (a b : K), b ≠ 0 →
      (∃ k : K, vadd (vsmul (x * a) ⟨1, 1, 1⟩) (vsmul (x * b) ⟨z0, z1, z2⟩) = vsmul k ⟨1, 1, 1⟩) →
      x = 0 := by
    intro x a b hb ⟨k, hk⟩
    simp only [vadd, vsmul, mul_one] at hk
    injection hk with r0 r1 _
    have hxb : x * b * (z0 - z1) = 0 := by
      rw [mul_sub, sub_eq_add_neg]
      calc x * b * z0 + -(x * b * z1)
          = (x * a + x * b * z0) + -(x * a + x * b * z1) := by
              rw [neg_add]
              calc x * b * z0 + -(x * b * z1) = (x * a + -(x * a)) + (x * b * z0 + -(x * b * z1)) := by
                      rw [add_right_neg, zero_add]
                _ = _ := by ac_rfl
        _ = k + -k := by rw [r0, r1]
        _ = 0 := add_right_neg k
    have hxb0 : x * b = 0 := (mul_eq_zero.mp hxb).resolve_right (fun h => h01 (sub_eq_zero.mp h))
    exact (mul_eq_zero.mp hxb0).resolve_right hb
  have d01 : z0 - z1 ≠ 0 := fun h => h01 (sub_eq_zero.mp h)
  have d02 : z0 - z2 ≠ 0 := fun h => h02 (sub_eq_zero.mp h)
  have d10 : z1 - z0 ≠ 0 := fun h => h01 (sub_eq_zero.mp h).symm
  have d12 : z1 - z2 ≠ 0 := fun h => h12 (sub_eq_zero.mp h)
  have d20 : z2 - z0 ≠ 0 := fun h => h02 (sub_eq_zero.mp h).symm
  have d21 : z2 - z1 ≠ 0 := fun h => h12 (sub_eq_zero.mp h).symm
  have hb0_ne : famB z0 z1 z2 ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero d01 d02)
  have hb1_ne : famB z1 z0 z2 ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero d10 d12)
  have hb2_ne : famB z2 z0 z1 ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero d20 d21)
  have hu0 : u.x0 = 0 := by
    apply hcol_prop u.x0 (famA z0 z1 z2) (famB z0 z1 z2) hb0_ne
    rcases hu_mul e0 with ⟨k, hk⟩; refine ⟨k, ?_⟩
    rw [← hk]; simp only [evolMul, matVec, algFamily, e0, vadd, vsmul, mul_one, mul_zero, add_zero]
    congr 1 <;> (rw [right_distrib]; ac_rfl)
  have hu1 : u.x1 = 0 := by
    apply hcol_prop u.x1 (famA z1 z0 z2) (famB z1 z0 z2) hb1_ne
    rcases hu_mul e1 with ⟨k, hk⟩; refine ⟨k, ?_⟩
    rw [← hk]; simp only [evolMul, matVec, algFamily, e1, vadd, vsmul, mul_one, mul_zero, add_zero, zero_add]
    congr 1 <;> (rw [right_distrib]; ac_rfl)
  have hu2 : u.x2 = 0 := by
    apply hcol_prop u.x2 (famA z2 z0 z1) (famB z2 z0 z1) hb2_ne
    rcases hu_mul e2 with ⟨k, hk⟩; refine ⟨k, ?_⟩
    rw [← hk]; simp only [evolMul, matVec, algFamily, e2, vadd, vsmul, mul_one, mul_zero, add_zero, zero_add]
    congr 1 <;> (rw [right_distrib]; ac_rfl)
  exact hu_ne (by cases hu_eq : u with | mk a b c => rw [hu_eq] at hu0 hu1 hu2; dsimp at hu0 hu1 hu2; rw [hu0, hu1, hu2]; rfl)

/-- Permutation equivalence of two triples `(a0, a1, a2)` and `(b0, b1, b2)`. -/
def IsPerm3 (a0 a1 a2 b0 b1 b2 : K) : Prop :=
  (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) ∨
  (a0 = b0 ∧ a1 = b2 ∧ a2 = b1) ∨
  (a0 = b1 ∧ a1 = b0 ∧ a2 = b2) ∨
  (a0 = b1 ∧ a1 = b2 ∧ a2 = b0) ∨
  (a0 = b2 ∧ a1 = b0 ∧ a2 = b1) ∨
  (a0 = b2 ∧ a1 = b1 ∧ a2 = b0)

/-- Translation invariance: shifting `(z0, z1, z2)` by `τ` yields the EXACT same structure matrix! -/
theorem algFamily_translate (z0 z1 z2 τ : K) :
    algFamily (z0 + τ) (z1 + τ) (z2 + τ) = algFamily z0 z1 z2 := by
  have hdiff : ∀ x y : K, (x + τ) - (y + τ) = x - y := by
    intro x y; simp only [sub_eq_add_neg, neg_add]
    calc x + τ + (-y + -τ) = (τ + -τ) + (x + -y) := by ac_rfl
      _ = x + -y := by rw [add_right_neg, zero_add]
  have hB : ∀ x y z : K, famB (x + τ) (y + τ) (z + τ) = famB x y z := by
    intro x y z; dsimp [famB]; rw [hdiff, hdiff]
  have hA : ∀ x y z : K, famA (x + τ) (y + τ) (z + τ) = famA x y z - τ * famB x y z := by
    intro x y z; dsimp [famA, famB]; rw [hdiff, hdiff]
    have hnum : -((y + τ) + (z + τ) - twoK) = -(y + z - twoK) - twoK * τ := by
      dsimp [twoK]; simp only [sub_eq_add_neg, neg_add, neg_neg, right_distrib, one_mul]; ac_rfl
    rw [hnum, sub_div]
    congr 1
    by_cases hd : (x - y) * (x - z) = 0
    · rw [hd, mul_zero]; have hiz : Field.inv (0 : K) = 0 := Field.inv_zero
      simp only [div_eq_mul_inv, hiz, mul_zero]
    · apply mul_right_cancel (mul_ne_zero twoK_ne_zero hd)
      rw [mul_div_cancel (mul_ne_zero twoK_ne_zero hd)]
      symm
      calc τ * (1 / ((x - y) * (x - z))) * (twoK * ((x - y) * (x - z)))
          = twoK * τ * (((x - y) * (x - z)) * (1 / ((x - y) * (x - z)))) := by ac_rfl
        _ = twoK * τ * 1 := by rw [div_mul_cancel hd]
        _ = twoK * τ := mul_one _
  have hentry : ∀ x y z u : K,
      famA (x + τ) (y + τ) (z + τ) + famB (x + τ) (y + τ) (z + τ) * (u + τ) =
      famA x y z + famB x y z * u := by
    intro x y z u; rw [hA, hB, left_distrib, sub_eq_add_neg]
    calc famA x y z + -(τ * famB x y z) + (famB x y z * u + famB x y z * τ)
        = (famB x y z * τ + -(τ * famB x y z)) + (famA x y z + famB x y z * u) := by ac_rfl
      _ = famA x y z + famB x y z * u := by rw [mul_comm τ, add_right_neg, zero_add]
  dsimp [algFamily]
  rw [hentry, hentry, hentry, hentry, hentry, hentry, hentry, hentry, hentry]

/-- Swap symmetries of `algFamily`. -/
theorem algFamily_swap12 (z0 z1 z2 : K) :
    permAlg swap12Mat (algFamily z0 z1 z2) = algFamily z0 z2 z1 := by
  have hB : ∀ x y z : K, famB x y z = famB x z y := by
    intro x y z; dsimp [famB]; rw [mul_comm (x - y) (x - z)]
  have hA : ∀ x y z : K, famA x y z = famA x z y := by
    intro x y z; dsimp [famA]; rw [add_comm y z, mul_comm (x - y) (x - z)]
  dsimp [permAlg, matMul, swap12Mat, algFamily]
  simp only [mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]
  rw [hA z0 z1 z2, hB z0 z1 z2, hA z2 z0 z1, hB z2 z0 z1, hA z1 z0 z2, hB z1 z0 z2]

theorem algFamily_swap02 (z0 z1 z2 : K) :
    permAlg swap02Mat (algFamily z0 z1 z2) = algFamily z2 z1 z0 := by
  have hB : ∀ x y z : K, famB x y z = famB x z y := by
    intro x y z; dsimp [famB]; rw [mul_comm (x - y) (x - z)]
  have hA : ∀ x y z : K, famA x y z = famA x z y := by
    intro x y z; dsimp [famA]; rw [add_comm y z, mul_comm (x - y) (x - z)]
  dsimp [permAlg, matMul, swap02Mat, algFamily]
  simp only [mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]
  rw [hA z2 z0 z1, hB z2 z0 z1, hA z1 z0 z2, hB z1 z0 z2, hA z0 z1 z2, hB z0 z1 z2]

/-- Main Theorem 4 (Exact Isomorphism Criterion in the Generic Two-Parameter Family):
    Two algebras `algFamily z0 z1 z2` and `algFamily z0' z1' z2'` (with pairwise distinct entries)
    are isomorphic IF AND ONLY IF `(z0', z1', z2')` is a permutation of `(z0 + τ, z1 + τ, z2 + τ)`
    for some `τ : K`! -/
theorem algFamily_iso_iff {z0 z1 z2 z0' z1' z2' : K}
    (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2)
    (h01' : z0' ≠ z1') (h02' : z0' ≠ z2') (h12' : z1' ≠ z2') :
    AlgIso (algFamily z0 z1 z2) (algFamily z0' z1' z2') ↔
    ∃ τ : K, IsPerm3 (z0 + τ) (z1 + τ) (z2 + τ) z0' z1' z2' := by
  constructor
  · -- Forward direction: diagonal pencil rigidity!
    intro ⟨P, Q, hPQ, hQP, hmap⟩
    -- Push canonical W_0 bases: v = ⟨1,1,1⟩, w = ⟨z0,z1,z2⟩ -> v' = ⟨1,1,1⟩, w' = ⟨z0',z1',z2'⟩
    have hind_f : ∀ {u0 u1 u2 : K}, u0 ≠ u1 → LinIndep2 (⟨1, 1, 1⟩ : Vec3 K) ⟨u0, u1, u2⟩ := by
      intro u0 u1 u2 hu r s hrs; simp only [vadd, vsmul, vzero, mul_one] at hrs
      injection hrs with e0 e1 _
      have hs : s * (u0 - u1) = 0 := by
        rw [mul_sub, sub_eq_add_neg]
        calc s * u0 + -(s * u1) = (r + s * u0) + -(r + s * u1) := by
                rw [neg_add]; calc s * u0 + -(s * u1) = (r + -r) + (s * u0 + -(s * u1)) := by rw [add_right_neg, zero_add]
                  _ = _ := by ac_rfl
          _ = 0 + -0 := by rw [e0, e1]
          _ = 0 := by rw [neg_zero, add_zero]
      have hs0 : s = 0 := (mul_eq_zero.mp hs).resolve_right (fun h => hu (sub_eq_zero.mp h))
      rw [hs0, zero_mul, add_zero] at e0; exact ⟨e0, hs0⟩
    have hmul_f : ∀ (u0 u1 u2 : K) (x y : Vec3 K),
        evolMul (algFamily u0 u1 u2) x y =
        vadd (vsmul (x.x0 * y.x0 * famA u0 u1 u2 + x.x1 * y.x1 * famA u1 u0 u2 + x.x2 * y.x2 * famA u2 u0 u1) ⟨1, 1, 1⟩)
             (vsmul (x.x0 * y.x0 * famB u0 u1 u2 + x.x1 * y.x1 * famB u1 u0 u2 + x.x2 * y.x2 * famB u2 u0 u1) ⟨u0, u1, u2⟩) := by
      intro u0 u1 u2 x y; rw [evolMul_eq_cols]
      dsimp [col0, col1, col2, algFamily, vadd, vsmul]
      simp only [mul_one, left_distrib, right_distrib]; congr 1 <;> (simp only [mul_assoc]; ac_rfl)
    have hsp_f : ∀ {u0 u1 u2 : K}, u0 ≠ u1 → u0 ≠ u2 → u1 ≠ u2 →
        (∀ x, derived (algFamily u0 u1 u2) 1 x ↔ ∃ a b, x = vadd (vsmul a ⟨1, 1, 1⟩) (vsmul b ⟨u0, u1, u2⟩)) ∧
        evolMul (algFamily u0 u1 u2) ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ = vzero ∧
        evolMul (algFamily u0 u1 u2) ⟨1, 1, 1⟩ ⟨u0, u1, u2⟩ = vsmul (1 / twoK) ⟨1, 1, 1⟩ ∧
        evolMul (algFamily u0 u1 u2) ⟨u0, u1, u2⟩ ⟨u0, u1, u2⟩ = vadd ⟨1, 1, 1⟩ ⟨u0, u1, u2⟩ := by
      intro u0 u1 u2 hu01 hu02 hu12
      have ⟨hA0, hA1, hA2⟩ := famA_sums hu01 hu02 hu12
      have hL0 := lagrange_sum_0 hu01 hu02 hu12
      have hL1 := lagrange_sum_1 hu01 hu02 hu12
      have hL2 := lagrange_sum_2 hu01 hu02 hu12
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x; rw [derived1_iff_cols]; constructor
        · rintro ⟨c0, c1, c2, rfl⟩
          refine ⟨c0 * famA u0 u1 u2 + c1 * famA u1 u0 u2 + c2 * famA u2 u0 u1,
                  c0 * famB u0 u1 u2 + c1 * famB u1 u0 u2 + c2 * famB u2 u0 u1, ?_⟩
          dsimp [col0, col1, col2, algFamily, vadd, vsmul]
          simp only [mul_one, left_distrib, right_distrib]; congr 1 <;> (simp only [mul_assoc]; ac_rfl)
        · rintro ⟨r, s, rfl⟩
          refine ⟨twoK * (r - s) * u0 + s * (u0 * u0),
                  twoK * (r - s) * u1 + s * (u1 * u1),
                  twoK * (r - s) * u2 + s * (u2 * u2), ?_⟩
          have hre : ∀ p0 p1 p2 : K,
              vadd (vadd (vsmul p0 (col0 (algFamily u0 u1 u2))) (vsmul p1 (col1 (algFamily u0 u1 u2))))
                   (vsmul p2 (col2 (algFamily u0 u1 u2))) =
              vadd (vsmul (p0 * famA u0 u1 u2 + p1 * famA u1 u0 u2 + p2 * famA u2 u0 u1) ⟨1, 1, 1⟩)
                   (vsmul (p0 * famB u0 u1 u2 + p1 * famB u1 u0 u2 + p2 * famB u2 u0 u1) ⟨u0, u1, u2⟩) := by
            intro p0 p1 p2; dsimp [col0, col1, col2, algFamily, vadd, vsmul]
            simp only [mul_one, left_distrib, right_distrib]; congr 1 <;> (simp only [mul_assoc]; ac_rfl)
          rw [hre]
          have hca : (twoK * (r - s) * u0 + s * (u0 * u0)) * famA u0 u1 u2 +
                     (twoK * (r - s) * u1 + s * (u1 * u1)) * famA u1 u0 u2 +
                     (twoK * (r - s) * u2 + s * (u2 * u2)) * famA u2 u0 u1 = r := by
            calc _ = twoK * (r - s) * (u0 * famA u0 u1 u2 + u1 * famA u1 u0 u2 + u2 * famA u2 u0 u1) +
                     s * (u0 * u0 * famA u0 u1 u2 + u1 * u1 * famA u1 u0 u2 + u2 * u2 * famA u2 u0 u1) := by
                       simp only [left_distrib, right_distrib]
                       have e0 : twoK * (r - s) * u0 * famA u0 u1 u2 = twoK * (r - s) * (u0 * famA u0 u1 u2) := by ac_rfl
                       have e1 : twoK * (r - s) * u1 * famA u1 u0 u2 = twoK * (r - s) * (u1 * famA u1 u0 u2) := by ac_rfl
                       have e2 : twoK * (r - s) * u2 * famA u2 u0 u1 = twoK * (r - s) * (u2 * famA u2 u0 u1) := by ac_rfl
                       have f0 : s * (u0 * u0) * famA u0 u1 u2 = s * (u0 * u0 * famA u0 u1 u2) := by ac_rfl
                       have f1 : s * (u1 * u1) * famA u1 u0 u2 = s * (u1 * u1 * famA u1 u0 u2) := by ac_rfl
                       have f2 : s * (u2 * u2) * famA u2 u0 u1 = s * (u2 * u2 * famA u2 u0 u1) := by ac_rfl
                       rw [e0, e1, e2, f0, f1, f2]; ac_rfl
              _ = twoK * (r - s) * (1 / twoK) + s * 1 := by rw [hA1, hA2]
              _ = (r - s) + s := by
                    rw [mul_one]; congr 1
                    calc twoK * (r - s) * (1 / twoK) = (r - s) * (twoK * (1 / twoK)) := by ac_rfl
                      _ = (r - s) * 1 := by rw [div_mul_cancel twoK_ne_zero]
                      _ = r - s := mul_one _
              _ = r := by rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]
          have hcb : (twoK * (r - s) * u0 + s * (u0 * u0)) * famB u0 u1 u2 +
                     (twoK * (r - s) * u1 + s * (u1 * u1)) * famB u1 u0 u2 +
                     (twoK * (r - s) * u2 + s * (u2 * u2)) * famB u2 u0 u1 = s := by
            calc _ = twoK * (r - s) * (u0 * famB u0 u1 u2 + u1 * famB u1 u0 u2 + u2 * famB u2 u0 u1) +
                     s * (u0 * u0 * famB u0 u1 u2 + u1 * u1 * famB u1 u0 u2 + u2 * u2 * famB u2 u0 u1) := by
                       simp only [left_distrib, right_distrib]
                       have e0 : twoK * (r - s) * u0 * famB u0 u1 u2 = twoK * (r - s) * (u0 * famB u0 u1 u2) := by ac_rfl
                       have e1 : twoK * (r - s) * u1 * famB u1 u0 u2 = twoK * (r - s) * (u1 * famB u1 u0 u2) := by ac_rfl
                       have e2 : twoK * (r - s) * u2 * famB u2 u0 u1 = twoK * (r - s) * (u2 * famB u2 u0 u1) := by ac_rfl
                       have f0 : s * (u0 * u0) * famB u0 u1 u2 = s * (u0 * u0 * famB u0 u1 u2) := by ac_rfl
                       have f1 : s * (u1 * u1) * famB u1 u0 u2 = s * (u1 * u1 * famB u1 u0 u2) := by ac_rfl
                       have f2 : s * (u2 * u2) * famB u2 u0 u1 = s * (u2 * u2 * famB u2 u0 u1) := by ac_rfl
                       rw [e0, e1, e2, f0, f1, f2]; ac_rfl
              _ = twoK * (r - s) * 0 + s * 1 := by rw [hL1, hL2]
              _ = s := by rw [mul_zero, zero_add, mul_one]
          rw [hca, hcb]
      · rw [hmul_f]; simp only [one_mul, hA0, hL0, vsmul_zero, vadd_vzero]
      · rw [hmul_f]; simp only [one_mul, hA1, hL1, vsmul_zero, vadd_vzero]
      · rw [hmul_f]; simp only [hA2, hL2, vsmul_one]
    have ⟨hsp1, hvv1, hvw1, hww1⟩ := hsp_f h01 h02 h12
    have ⟨hsp2, hvv2, hvw2, hww2⟩ := hsp_f h01' h02' h12'
    have ⟨hPv, τ, hPw⟩ := aut_W0_form hPQ hQP hmap (hind_f h01) (hind_f h01')
      hsp1 hsp2 hvv1 hvw1 hww1 hvv2 hvw2 hww2
    -- Extract diagonal pencil equations from P (e_i * e_k) = (P e_i) * (P e_k)!
    let a0 := famA z0 z1 z2; let a1 := famA z1 z0 z2; let a2 := famA z2 z0 z1
    let b0 := famB z0 z1 z2; let b1 := famB z1 z0 z2; let b2 := famB z2 z0 z1
    let a0' := famA z0' z1' z2'; let a1' := famA z1' z0' z2'; let a2' := famA z2' z0' z1'
    let b0' := famB z0' z1' z2'; let b1' := famB z1' z0' z2'; let b2' := famB z2' z0' z1'
    -- For any x, y: (P x) * (P y) = P(x * y) = (B_a(x,y) + τ B_b(x,y)) v' + B_b(x,y) w'!
    -- Comparing coefficients of v' and w' using hind_f h01':
    have hbilin : ∀ x y : Vec3 K,
        ((matVec P x).x0 * (matVec P y).x0 * a0' + (matVec P x).x1 * (matVec P y).x1 * a1' +
         (matVec P x).x2 * (matVec P y).x2 * a2' =
         (x.x0 * y.x0 * a0 + x.x1 * y.x1 * a1 + x.x2 * y.x2 * a2) +
         τ * (x.x0 * y.x0 * b0 + x.x1 * y.x1 * b1 + x.x2 * y.x2 * b2)) ∧
        ((matVec P x).x0 * (matVec P y).x0 * b0' + (matVec P x).x1 * (matVec P y).x1 * b1' +
         (matVec P x).x2 * (matVec P y).x2 * b2' =
         x.x0 * y.x0 * b0 + x.x1 * y.x1 * b1 + x.x2 * y.x2 * b2) := by
      intro x y
      have h1 := hmap x y
      rw [hmul_f z0 z1 z2, hmul_f z0' z1' z2', matVec_vadd, matVec_vsmul, matVec_vsmul, hPv, hPw,
          vsmul_vadd, vsmul_vsmul] at h1
      have h2 : vadd (vsmul ((x.x0 * y.x0 * a0 + x.x1 * y.x1 * a1 + x.x2 * y.x2 * a2) +
                             τ * (x.x0 * y.x0 * b0 + x.x1 * y.x1 * b1 + x.x2 * y.x2 * b2)) (⟨1, 1, 1⟩ : Vec3 K))
                     (vsmul (x.x0 * y.x0 * b0 + x.x1 * y.x1 * b1 + x.x2 * y.x2 * b2) ⟨z0', z1', z2'⟩) =
                vadd (vsmul ((matVec P x).x0 * (matVec P y).x0 * a0' + (matVec P x).x1 * (matVec P y).x1 * a1' +
                             (matVec P x).x2 * (matVec P y).x2 * a2') ⟨1, 1, 1⟩)
                     (vsmul ((matVec P x).x0 * (matVec P y).x0 * b0' + (matVec P x).x1 * (matVec P y).x1 * b1' +
                             (matVec P x).x2 * (matVec P y).x2 * b2') ⟨z0', z1', z2'⟩) := by
        rw [← h1, add_vsmul, vadd_assoc]; congr 1; congr 1; rw [mul_comm]
      -- Apply hind_f h01' to the difference!
      have hdiff : ∀ p1 q1 p2 q2 : K,
          vadd (vsmul p1 (⟨1, 1, 1⟩ : Vec3 K)) (vsmul q1 ⟨z0', z1', z2'⟩) =
          vadd (vsmul p2 ⟨1, 1, 1⟩) (vsmul q2 ⟨z0', z1', z2'⟩) → p2 = p1 ∧ q2 = q1 := by
        intro p1 q1 p2 q2 heq
        have hz : vadd (vsmul (p2 - p1) (⟨1, 1, 1⟩ : Vec3 K)) (vsmul (q2 - q1) ⟨z0', z1', z2'⟩) = vzero := by
          simp only [vadd, vsmul, vzero, mul_one, sub_eq_add_neg] at heq ⊢
          injection heq with e0 e1 e2
          have f : ∀ u1 u2 u3 u4 : K, u1 + u2 = u3 + u4 → (u3 + -u1) + (u4 + -u2) = 0 := by
            intro u1 u2 u3 u4 h; calc u3 + -u1 + (u4 + -u2) = (u3 + u4) + -(u1 + u2) := by rw [neg_add]; ac_rfl
              _ = 0 := by rw [h, add_right_neg]
          have g : ∀ z : K, (q2 + -q1) * z = q2 * z + -(q1 * z) := fun z => by rw [right_distrib, neg_mul]
          rw [g, g, g, f _ _ _ _ e0, f _ _ _ _ e1, f _ _ _ _ e2]
        have ⟨hp, hq⟩ := hind_f h01' _ _ hz
        exact ⟨sub_eq_zero.mp hp, sub_eq_zero.mp hq⟩
      exact hdiff _ _ _ _ h2
    -- Now the 10-line diagonal-pencil kill!
    -- For ANY j, i ∈ {0, 1, 2}, let lam'_j = a'_j / b'_j = -(z'_r + z'_s - 2)/2 (pairwise distinct!)
    -- and lam_i = (a_i + τ * b_i) / b_i!
    -- Plugging x = Q e_j, y = e_i into hbilin gives:
    --   (1) P_{ji} * a'_j = (Q e_j)_i * (a_i + τ * b_i)
    --   (2) P_{ji} * b'_j = (Q e_j)_i * b_i
    -- WAIT A SECOND!! LOOK HOW INSANELY CLEAN THAT IS!!
    -- Testing x = Q e_j and y = e_i in hbilin IMMEDIATELY gives:
    --   LHS of (1) = (e_j)_0 (P e_i)_0 a0' + ... = P_{ji} * a'_j!
    --   RHS of (1) = (Q e_j)_i * (a_i + τ * b_i)!
    --   LHS of (2) = P_{ji} * b'_j!
    --   RHS of (2) = (Q e_j)_i * b_i!
    -- Multiply (1) by b_i and (2) by (a_i + τ * b_i) and subtract:
    --   P_{ji} * (a'_j * b_i - b'_j * (a_i + τ * b_i)) = 0!!
    -- Since b_i ≠ 0 and b'_j ≠ 0, THAT'S LITERALLY `P_{ji} * (a'_j / b'_j - (a_i / b_i + τ)) = 0`!!
    -- ZERO MATRIX INVERSION NEEDED!! JUST PLUG `x = Q e_j, y = e_i` INTO `hbilin`!!
    have hratio : ∀ (u0 u1 u2 : K), u0 ≠ u1 → u0 ≠ u2 →
        famA u0 u1 u2 / famB u0 u1 u2 = -(u1 + u2 - twoK) / twoK := by
      intro u0 u1 u2 hu01 hu02
      have hd : (u0 - u1) * (u0 - u2) ≠ 0 :=
        mul_ne_zero (fun h => hu01 (sub_eq_zero.mp h)) (fun h => hu02 (sub_eq_zero.mp h))
      dsimp [famA, famB]
      apply mul_right_cancel (div_ne_zero one_ne_zero hd)
      rw [mul_div_cancel (div_ne_zero one_ne_zero hd), div_mul_div _ _ _ _ twoK_ne_zero hd, mul_one]
    have hb0_ne : b0 ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (fun h => h01 (sub_eq_zero.mp h)) (fun h => h02 (sub_eq_zero.mp h)))
    have hb1_ne : b1 ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (fun h => h01 (sub_eq_zero.mp h).symm) (fun h => h12 (sub_eq_zero.mp h)))
    have hb2_ne : b2 ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (fun h => h02 (sub_eq_zero.mp h).symm) (fun h => h12 (sub_eq_zero.mp h).symm))
    have hb0'_ne : b0' ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (fun h => h01' (sub_eq_zero.mp h)) (fun h => h02' (sub_eq_zero.mp h)))
    have hb1'_ne : b1' ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (fun h => h01' (sub_eq_zero.mp h).symm) (fun h => h12' (sub_eq_zero.mp h)))
    have hb2'_ne : b2' ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (fun h => h02' (sub_eq_zero.mp h).symm) (fun h => h12' (sub_eq_zero.mp h).symm))
    -- Key entrywise lemma: if P_{ji} ≠ 0 then a'_j / b'_j = a_i / b_i + τ!
    have hkill : ∀ (p q a_i b_i a'_j b'_j : K), b_i ≠ 0 → b'_j ≠ 0 →
        p * a'_j = q * a_i + τ * (q * b_i) → p * b'_j = q * b_i →
        p ≠ 0 → a'_j / b'_j = a_i / b_i + τ := by
      intro p q a_i b_i a'_j b'_j hbi hbj' h1 h2 hp
      apply mul_left_cancel (mul_ne_zero hp (mul_ne_zero hbi hbj'))
      have hL : p * (b_i * b'_j) * (a'_j / b'_j) = b_i * (p * a'_j) := by
        calc p * (b_i * b'_j) * (a'_j / b'_j) = p * b_i * (b'_j * (a'_j / b'_j)) := by ac_rfl
          _ = p * b_i * a'_j := by rw [div_mul_cancel hbj']
          _ = b_i * (p * a'_j) := by ac_rfl
      have hR : p * (b_i * b'_j) * (a_i / b_i + τ) = b_i * (q * a_i + τ * (q * b_i)) := by
        rw [left_distrib]
        have t1 : p * (b_i * b'_j) * (a_i / b_i) = (p * b'_j) * (b_i * (a_i / b_i)) := by ac_rfl
        have t2 : p * (b_i * b'_j) * τ = τ * ((p * b'_j) * b_i) := by ac_rfl
        rw [t1, t2, div_mul_cancel hbi, h2, left_distrib]; congr 1 <;> ac_rfl
      rw [hL, hR, h1]
    -- Compute the 9 entrywise conditions using hbilin (matVec Q e_j) e_i!
    have hPQe : ∀ e : Vec3 K, matVec P (matVec Q e) = e := fun e => by rw [← matVec_mul, hPQ, matVec_id]
    let l0 := a0 / b0 + τ; let l1 := a1 / b1 + τ; let l2 := a2 / b2 + τ
    let l0' := a0' / b0'; let l1' := a1' / b1'; let l2' := a2' / b2'
    -- Notice l0', l1', l2' are pairwise distinct!
    have hl01' : l0' ≠ l1' := by
      dsimp [l0', l1', a0', b0', a1', b1']
      rw [hratio z0' z1' z2' h01' h02', hratio z1' z0' z2' h01'.symm h12']
      intro heq
      have hmul := congrArg (twoK * ·) heq
      rw [div_mul_cancel twoK_ne_zero, div_mul_cancel twoK_ne_zero] at hmul
      have h3 : z1' + z2' - twoK = z0' + z2' - twoK := by
        rw [← neg_neg (z1' + z2' - twoK), ← neg_neg (z0' + z2' - twoK), hmul]
      have h4 : z1' + z2' = z0' + z2' := by
        have := congrArg (· + twoK) h3
        simp only [sub_eq_add_neg, add_assoc, add_left_neg, add_zero] at this; exact this
      exact h01' (add_right_cancel h4).symm
    have hl02' : l0' ≠ l2' := by
      dsimp [l0', l2', a0', b0', a2', b2']
      rw [hratio z0' z1' z2' h01' h02', hratio z2' z0' z1' h02'.symm h12'.symm]
      intro heq
      have hmul := congrArg (twoK * ·) heq
      rw [div_mul_cancel twoK_ne_zero, div_mul_cancel twoK_ne_zero] at hmul
      have h3 : z1' + z2' - twoK = z0' + z1' - twoK := by
        rw [← neg_neg (z1' + z2' - twoK), ← neg_neg (z0' + z1' - twoK), hmul]
      have h4 : z2' + z1' = z0' + z1' := by
        have := congrArg (· + twoK) h3
        simp only [sub_eq_add_neg, add_assoc, add_left_neg, add_zero] at this
        rw [add_comm z2' z1']; exact this
      exact h02' (add_right_cancel h4).symm
    have hl12' : l1' ≠ l2' := by
      dsimp [l1', l2', a1', b1', a2', b2']
      rw [hratio z1' z0' z2' h01'.symm h12', hratio z2' z0' z1' h02'.symm h12'.symm]
      intro heq
      have hmul := congrArg (twoK * ·) heq
      rw [div_mul_cancel twoK_ne_zero, div_mul_cancel twoK_ne_zero] at hmul
      have h3 : z0' + z2' - twoK = z0' + z1' - twoK := by
        rw [← neg_neg (z0' + z2' - twoK), ← neg_neg (z0' + z1' - twoK), hmul]
      have h4 : z0' + z2' = z0' + z1' := by
        have := congrArg (· + twoK) h3
        simp only [sub_eq_add_neg, add_assoc, add_left_neg, add_zero] at this; exact this
      exact h12' (add_left_cancel h4).symm
    -- Now extract the 9 implications: P.m_{ji} ≠ 0 → l'_j = l_i!
    have hP00 : P.m00 ≠ 0 → l0' = l0 := by
      have ⟨h1, h2⟩ := hbilin (matVec Q e0) e0
      rw [hPQe] at h1 h2
      simp only [matVec, e0, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
      exact hkill P.m00 Q.m00 a0 b0 a0' b0' hb0_ne hb0'_ne h1 h2
    have hP10 : P.m10 ≠ 0 → l1' = l0 := by
      have ⟨h1, h2⟩ := hbilin (matVec Q e1) e0
      rw [hPQe] at h1 h2
      simp only [matVec, e0, e1, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
      exact hkill P.m10 Q.m01 a0 b0 a1' b1' hb0_ne hb1'_ne h1 h2
    have hP20 : P.m20 ≠ 0 → l2' = l0 := by
      have ⟨h1, h2⟩ := hbilin (matVec Q e2) e0
      rw [hPQe] at h1 h2
      simp only [matVec, e0, e2, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
      exact hkill P.m20 Q.m02 a0 b0 a2' b2' hb0_ne hb2'_ne h1 h2
    have hP01 : P.m01 ≠ 0 → l0' = l1 := by
      have ⟨h1, h2⟩ := hbilin (matVec Q e0) e1
      rw [hPQe] at h1 h2
      simp only [matVec, e0, e1, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
      exact hkill P.m01 Q.m10 a1 b1 a0' b0' hb1_ne hb0'_ne h1 h2
    have hP11 : P.m11 ≠ 0 → l1' = l1 := by
      have ⟨h1, h2⟩ := hbilin (matVec Q e1) e1
      rw [hPQe] at h1 h2
      simp only [matVec, e1, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
      exact hkill P.m11 Q.m11 a1 b1 a1' b1' hb1_ne hb1'_ne h1 h2
    have hP21 : P.m21 ≠ 0 → l2' = l1 := by
      have ⟨h1, h2⟩ := hbilin (matVec Q e2) e1
      rw [hPQe] at h1 h2
      simp only [matVec, e1, e2, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
      exact hkill P.m21 Q.m12 a1 b1 a2' b2' hb1_ne hb2'_ne h1 h2
    have hP02 : P.m02 ≠ 0 → l0' = l2 := by
      have ⟨h1, h2⟩ := hbilin (matVec Q e0) e2
      rw [hPQe] at h1 h2
      simp only [matVec, e0, e2, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
      exact hkill P.m02 Q.m20 a2 b2 a0' b0' hb2_ne hb0'_ne h1 h2
    have hP12 : P.m12 ≠ 0 → l1' = l2 := by
      have ⟨h1, h2⟩ := hbilin (matVec Q e1) e2
      rw [hPQe] at h1 h2
      simp only [matVec, e1, e2, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
      exact hkill P.m12 Q.m21 a2 b2 a1' b1' hb2_ne hb1'_ne h1 h2
    have hP22 : P.m22 ≠ 0 → l2' = l2 := by
      have ⟨h1, h2⟩ := hbilin (matVec Q e2) e2
      rw [hPQe] at h1 h2
      simp only [matVec, e2, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
      exact hkill P.m22 Q.m22 a2 b2 a2' b2' hb2_ne hb2'_ne h1 h2
    -- Each column of P has at most one non-zero entry (since l0', l1', l2' are pairwise distinct!),
    -- and each row of P has at least one non-zero entry (since P v = ⟨1,1,1⟩)!
    -- Actually, each column of P has at least one non-zero entry (since P e_i ≠ 0)!
    -- And if P_{j0} ≠ 0 and P_{j1} ≠ 0 then l0 = l'_j = l1, contradicting l0 ≠ l1!
    -- Even better: we don't even need l0 ≠ l1 — from hPv and hPw directly:
    -- Each row j of P has at most one non-zero entry? No, each COLUMN i has at most one non-zero entry!
    -- Wait: if P has at most one non-zero entry per column AND P*Q = I, then each row ALSO has at most one non-zero entry
    -- (by pigeonhole on 3 columns & 3 rows)!
    -- Let's just case-split on which entry in each column is non-zero (3×3×3 = 27 cases, 21 immediately closed by contradiction,
    -- leaving the 6 permutations of S_3, where hPv forces P = perm matrix and hPw gives z'_j + τ = z_i!!)!
    have hcol0 : P.m00 ≠ 0 ∨ P.m10 ≠ 0 ∨ P.m20 ≠ 0 := by
      by_cases h : P.m00 ≠ 0; · exact Or.inl h
      by_cases h' : P.m10 ≠ 0; · exact Or.inr (Or.inl h')
      by_cases h'' : P.m20 ≠ 0; · exact Or.inr (Or.inr h'')
      exfalso
      have hz : matVec P e0 = vzero := by
        simp only [matVec, e0, vzero, mul_one, mul_zero, add_zero,
                   Classical.not_not.mp h, Classical.not_not.mp h', Classical.not_not.mp h'']
      have he0 : (e0 : Vec3 K) = vzero := by
        have := congrArg (matVec Q) hz; rw [← matVec_mul, hQP, matVec_id, matVec_vzero] at this; exact this
      injection he0 with c0 _ _; exact one_ne_zero c0
    have hcol1 : P.m01 ≠ 0 ∨ P.m11 ≠ 0 ∨ P.m21 ≠ 0 := by
      by_cases h : P.m01 ≠ 0; · exact Or.inl h
      by_cases h' : P.m11 ≠ 0; · exact Or.inr (Or.inl h')
      by_cases h'' : P.m21 ≠ 0; · exact Or.inr (Or.inr h'')
      exfalso
      have hz : matVec P e1 = vzero := by
        simp only [matVec, e1, vzero, mul_one, mul_zero, add_zero, zero_add,
                   Classical.not_not.mp h, Classical.not_not.mp h', Classical.not_not.mp h'']
      have he1 : (e1 : Vec3 K) = vzero := by
        have := congrArg (matVec Q) hz; rw [← matVec_mul, hQP, matVec_id, matVec_vzero] at this; exact this
      injection he1 with _ c1 _; exact one_ne_zero c1
    have hcol2 : P.m02 ≠ 0 ∨ P.m12 ≠ 0 ∨ P.m22 ≠ 0 := by
      by_cases h : P.m02 ≠ 0; · exact Or.inl h
      by_cases h' : P.m12 ≠ 0; · exact Or.inr (Or.inl h')
      by_cases h'' : P.m22 ≠ 0; · exact Or.inr (Or.inr h'')
      exfalso
      have hz : matVec P e2 = vzero := by
        simp only [matVec, e2, vzero, mul_one, mul_zero, add_zero, zero_add,
                   Classical.not_not.mp h, Classical.not_not.mp h', Classical.not_not.mp h'']
      have he2 : (e2 : Vec3 K) = vzero := by
        have := congrArg (matVec Q) hz; rw [← matVec_mul, hQP, matVec_id, matVec_vzero] at this; exact this
      injection he2 with _ _ c2; exact one_ne_zero c2
    -- Extract the 6 equations from hPv and hPw:
    simp only [matVec, vadd, vsmul, mul_one] at hPv hPw
    injection hPv with pv0 pv1 pv2
    injection hPw with pw0 pw1 pw2
    -- Helper: if a row has 1 at col i and 0 at the other two, then z_i = τ + z'_j, i.e., z_i + (-τ) = z'_j!
    have hrow_eq : ∀ (p0 p1 p2 u0 u1 u2 v' : K),
        p0 + p1 + p2 = 1 → p0 * u0 + p1 * u1 + p2 * u2 = τ + v' →
        (p1 = 0 ∧ p2 = 0 → u0 + (-τ) = v') ∧
        (p0 = 0 ∧ p2 = 0 → u1 + (-τ) = v') ∧
        (p0 = 0 ∧ p1 = 0 → u2 + (-τ) = v') := by
      intro p0 p1 p2 u0 u1 u2 v' hp hw
      have htr : ∀ u : K, u = τ + v' → u + (-τ) = v' := by
        intro u hu; rw [hu]; calc τ + v' + -τ = (τ + -τ) + v' := by ac_rfl
          _ = v' := by rw [add_right_neg, zero_add]
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨z1, z2⟩; simp only [z1, z2, add_zero] at hp; simp only [hp, z1, z2, one_mul, zero_mul, add_zero] at hw
        exact htr u0 hw
      · rintro ⟨z0, z2⟩; simp only [z0, z2, zero_add, add_zero] at hp; simp only [hp, z0, z2, one_mul, zero_mul, zero_add, add_zero] at hw
        exact htr u1 hw
      · rintro ⟨z0, z1⟩; simp only [z0, z1, zero_add] at hp; simp only [hp, z0, z1, one_mul, zero_mul, zero_add] at hw
        exact htr u2 hw
    have hr0 := hrow_eq P.m00 P.m01 P.m02 z0 z1 z2 z0' pv0 pw0
    have hr1 := hrow_eq P.m10 P.m11 P.m12 z0 z1 z2 z1' pv1 pw1
    have hr2 := hrow_eq P.m20 P.m21 P.m22 z0 z1 z2 z2' pv2 pw2
    -- Note: if a row is ALL zeros, pv_j gives 0 = 1, contradiction!
    refine ⟨-τ, ?_⟩
    rcases hcol0 with h00 | h10 | h20
    · have z10 : P.m10 = 0 := Classical.byContradiction fun h => hl01' ((hP00 h00).trans (hP10 h).symm)
      have z20 : P.m20 = 0 := Classical.byContradiction fun h => hl02' ((hP00 h00).trans (hP20 h).symm)
      rcases hcol1 with h01_p | h11 | h21
      · have z11 : P.m11 = 0 := Classical.byContradiction fun h => hl01' ((hP01 h01_p).trans (hP11 h).symm)
        have z21 : P.m21 = 0 := Classical.byContradiction fun h => hl02' ((hP01 h01_p).trans (hP21 h).symm)
        rcases hcol2 with h02_p | h12_p | h22
        · have z12 : P.m12 = 0 := Classical.byContradiction fun h => hl01' ((hP02 h02_p).trans (hP12 h).symm)
          rw [z10, z11, z12, add_zero, add_zero] at pv1; exact absurd pv1 zero_ne_one
        · have z22 : P.m22 = 0 := Classical.byContradiction fun h => hl12' ((hP12 h12_p).trans (hP22 h).symm)
          rw [z20, z21, z22, add_zero, add_zero] at pv2; exact absurd pv2 zero_ne_one
        · have z12 : P.m12 = 0 := Classical.byContradiction fun h => hl12' ((hP12 h).trans (hP22 h22).symm)
          rw [z10, z11, z12, add_zero, add_zero] at pv1; exact absurd pv1 zero_ne_one
      · have z01 : P.m01 = 0 := Classical.byContradiction fun h => hl01' ((hP01 h).trans (hP11 h11).symm)
        have z21 : P.m21 = 0 := Classical.byContradiction fun h => hl12' ((hP11 h11).trans (hP21 h).symm)
        rcases hcol2 with h02_p | h12_p | h22
        · have z22 : P.m22 = 0 := Classical.byContradiction fun h => hl02' ((hP02 h02_p).trans (hP22 h).symm)
          rw [z20, z21, z22, add_zero, add_zero] at pv2; exact absurd pv2 zero_ne_one
        · have z22 : P.m22 = 0 := Classical.byContradiction fun h => hl12' ((hP12 h12_p).trans (hP22 h).symm)
          rw [z20, z21, z22, add_zero, add_zero] at pv2; exact absurd pv2 zero_ne_one
        · have z02 : P.m02 = 0 := Classical.byContradiction fun h => hl02' ((hP02 h).trans (hP22 h22).symm)
          have z12 : P.m12 = 0 := Classical.byContradiction fun h => hl12' ((hP12 h).trans (hP22 h22).symm)
          exact Or.inl ⟨hr0.1 ⟨z01, z02⟩, hr1.2.1 ⟨z10, z12⟩, hr2.2.2 ⟨z20, z21⟩⟩
      · have z01 : P.m01 = 0 := Classical.byContradiction fun h => hl02' ((hP01 h).trans (hP21 h21).symm)
        have z11 : P.m11 = 0 := Classical.byContradiction fun h => hl12' ((hP11 h).trans (hP21 h21).symm)
        rcases hcol2 with h02_p | h12_p | h22
        · have z12 : P.m12 = 0 := Classical.byContradiction fun h => hl01' ((hP02 h02_p).trans (hP12 h).symm)
          rw [z10, z11, z12, add_zero, add_zero] at pv1; exact absurd pv1 zero_ne_one
        · have z02 : P.m02 = 0 := Classical.byContradiction fun h => hl01' ((hP02 h).trans (hP12 h12_p).symm)
          have z22 : P.m22 = 0 := Classical.byContradiction fun h => hl12' ((hP12 h12_p).trans (hP22 h).symm)
          exact Or.inr (Or.inl ⟨hr0.1 ⟨z01, z02⟩, hr2.2.1 ⟨z20, z22⟩, hr1.2.2 ⟨z10, z11⟩⟩)
        · have z12 : P.m12 = 0 := Classical.byContradiction fun h => hl12' ((hP12 h).trans (hP22 h22).symm)
          rw [z10, z11, z12, add_zero, add_zero] at pv1; exact absurd pv1 zero_ne_one
    · have z00 : P.m00 = 0 := Classical.byContradiction fun h => hl01' ((hP00 h).trans (hP10 h10).symm)
      have z20 : P.m20 = 0 := Classical.byContradiction fun h => hl12' ((hP10 h10).trans (hP20 h).symm)
      rcases hcol1 with h01_p | h11 | h21
      · have z11 : P.m11 = 0 := Classical.byContradiction fun h => hl01' ((hP01 h01_p).trans (hP11 h).symm)
        have z21 : P.m21 = 0 := Classical.byContradiction fun h => hl02' ((hP01 h01_p).trans (hP21 h).symm)
        rcases hcol2 with h02_p | h12_p | h22
        · have z22 : P.m22 = 0 := Classical.byContradiction fun h => hl02' ((hP02 h02_p).trans (hP22 h).symm)
          rw [z20, z21, z22, add_zero, add_zero] at pv2; exact absurd pv2 zero_ne_one
        · have z22 : P.m22 = 0 := Classical.byContradiction fun h => hl12' ((hP12 h12_p).trans (hP22 h).symm)
          rw [z20, z21, z22, add_zero, add_zero] at pv2; exact absurd pv2 zero_ne_one
        · have z02 : P.m02 = 0 := Classical.byContradiction fun h => hl02' ((hP02 h).trans (hP22 h22).symm)
          have z12 : P.m12 = 0 := Classical.byContradiction fun h => hl12' ((hP12 h).trans (hP22 h22).symm)
          exact Or.inr (Or.inr (Or.inl ⟨hr1.1 ⟨z11, z12⟩, hr0.2.1 ⟨z00, z02⟩, hr2.2.2 ⟨z20, z21⟩⟩))
      · have z01 : P.m01 = 0 := Classical.byContradiction fun h => hl01' ((hP01 h).trans (hP11 h11).symm)
        have z21 : P.m21 = 0 := Classical.byContradiction fun h => hl12' ((hP11 h11).trans (hP21 h).symm)
        rcases hcol2 with h02_p | h12_p | h22
        · have z22 : P.m22 = 0 := Classical.byContradiction fun h => hl02' ((hP02 h02_p).trans (hP22 h).symm)
          rw [z20, z21, z22, add_zero, add_zero] at pv2; exact absurd pv2 zero_ne_one
        · have z02 : P.m02 = 0 := Classical.byContradiction fun h => hl01' ((hP02 h).trans (hP12 h12_p).symm)
          rw [z00, z01, z02, add_zero, add_zero] at pv0; exact absurd pv0 zero_ne_one
        · have z02 : P.m02 = 0 := Classical.byContradiction fun h => hl02' ((hP02 h).trans (hP22 h22).symm)
          rw [z00, z01, z02, add_zero, add_zero] at pv0; exact absurd pv0 zero_ne_one
      · have z01 : P.m01 = 0 := Classical.byContradiction fun h => hl02' ((hP01 h).trans (hP21 h21).symm)
        have z11 : P.m11 = 0 := Classical.byContradiction fun h => hl12' ((hP11 h).trans (hP21 h21).symm)
        rcases hcol2 with h02_p | h12_p | h22
        · have z12 : P.m12 = 0 := Classical.byContradiction fun h => hl01' ((hP02 h02_p).trans (hP12 h).symm)
          have z22 : P.m22 = 0 := Classical.byContradiction fun h => hl02' ((hP02 h02_p).trans (hP22 h).symm)
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr1.1 ⟨z11, z12⟩, hr2.2.1 ⟨z20, z22⟩, hr0.2.2 ⟨z00, z01⟩⟩)))
        · have z02 : P.m02 = 0 := Classical.byContradiction fun h => hl01' ((hP02 h).trans (hP12 h12_p).symm)
          rw [z00, z01, z02, add_zero, add_zero] at pv0; exact absurd pv0 zero_ne_one
        · have z02 : P.m02 = 0 := Classical.byContradiction fun h => hl02' ((hP02 h).trans (hP22 h22).symm)
          rw [z00, z01, z02, add_zero, add_zero] at pv0; exact absurd pv0 zero_ne_one
    · have z00 : P.m00 = 0 := Classical.byContradiction fun h => hl02' ((hP00 h).trans (hP20 h20).symm)
      have z10 : P.m10 = 0 := Classical.byContradiction fun h => hl12' ((hP10 h).trans (hP20 h20).symm)
      rcases hcol1 with h01_p | h11 | h21
      · have z11 : P.m11 = 0 := Classical.byContradiction fun h => hl01' ((hP01 h01_p).trans (hP11 h).symm)
        have z21 : P.m21 = 0 := Classical.byContradiction fun h => hl02' ((hP01 h01_p).trans (hP21 h).symm)
        rcases hcol2 with h02_p | h12_p | h22
        · have z12 : P.m12 = 0 := Classical.byContradiction fun h => hl01' ((hP02 h02_p).trans (hP12 h).symm)
          rw [z10, z11, z12, add_zero, add_zero] at pv1; exact absurd pv1 zero_ne_one
        · have z02 : P.m02 = 0 := Classical.byContradiction fun h => hl01' ((hP02 h).trans (hP12 h12_p).symm)
          have z22 : P.m22 = 0 := Classical.byContradiction fun h => hl12' ((hP12 h12_p).trans (hP22 h).symm)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr2.1 ⟨z21, z22⟩, hr0.2.1 ⟨z00, z02⟩, hr1.2.2 ⟨z10, z11⟩⟩))))
        · have z12 : P.m12 = 0 := Classical.byContradiction fun h => hl12' ((hP12 h).trans (hP22 h22).symm)
          rw [z10, z11, z12, add_zero, add_zero] at pv1; exact absurd pv1 zero_ne_one
      · have z01 : P.m01 = 0 := Classical.byContradiction fun h => hl01' ((hP01 h).trans (hP11 h11).symm)
        have z21 : P.m21 = 0 := Classical.byContradiction fun h => hl12' ((hP11 h11).trans (hP21 h).symm)
        rcases hcol2 with h02_p | h12_p | h22
        · have z12 : P.m12 = 0 := Classical.byContradiction fun h => hl01' ((hP02 h02_p).trans (hP12 h).symm)
          have z22 : P.m22 = 0 := Classical.byContradiction fun h => hl02' ((hP02 h02_p).trans (hP22 h).symm)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr2.1 ⟨z21, z22⟩, hr1.2.1 ⟨z10, z12⟩, hr0.2.2 ⟨z00, z01⟩⟩))))
        · have z02 : P.m02 = 0 := Classical.byContradiction fun h => hl01' ((hP02 h).trans (hP12 h12_p).symm)
          rw [z00, z01, z02, add_zero, add_zero] at pv0; exact absurd pv0 zero_ne_one
        · have z02 : P.m02 = 0 := Classical.byContradiction fun h => hl02' ((hP02 h).trans (hP22 h22).symm)
          rw [z00, z01, z02, add_zero, add_zero] at pv0; exact absurd pv0 zero_ne_one
      · have z01 : P.m01 = 0 := Classical.byContradiction fun h => hl02' ((hP01 h).trans (hP21 h21).symm)
        have z11 : P.m11 = 0 := Classical.byContradiction fun h => hl12' ((hP11 h).trans (hP21 h21).symm)
        rcases hcol2 with h02_p | h12_p | h22
        · have z12 : P.m12 = 0 := Classical.byContradiction fun h => hl01' ((hP02 h02_p).trans (hP12 h).symm)
          rw [z10, z11, z12, add_zero, add_zero] at pv1; exact absurd pv1 zero_ne_one
        · have z02 : P.m02 = 0 := Classical.byContradiction fun h => hl01' ((hP02 h).trans (hP12 h12_p).symm)
          rw [z00, z01, z02, add_zero, add_zero] at pv0; exact absurd pv0 zero_ne_one
        · have z02 : P.m02 = 0 := Classical.byContradiction fun h => hl02' ((hP02 h).trans (hP22 h22).symm)
          rw [z00, z01, z02, add_zero, add_zero] at pv0; exact absurd pv0 zero_ne_one
  · -- Backward direction: translation + S_3 permutations!
    rintro ⟨τ, hperm⟩
    rw [← algFamily_translate z0 z1 z2 τ]
    have hsw12 : ∀ a b c : K, AlgIso (algFamily a b c) (algFamily a c b) := fun a b c => by
      rw [← algFamily_swap12 a b c]; exact algIso_swap12 _
    have hsw02 : ∀ a b c : K, AlgIso (algFamily a b c) (algFamily c b a) := fun a b c => by
      rw [← algFamily_swap02 a b c]; exact algIso_swap02 _
    have hsw01 : ∀ a b c : K, AlgIso (algFamily a b c) (algFamily b a c) := fun a b c =>
      algIso_trans (hsw02 a b c) (algIso_trans (hsw12 c b a) (hsw02 c a b))
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact algIso_refl _
    · exact hsw12 _ _ _
    · exact hsw01 _ _ _
    · exact algIso_trans (hsw12 _ _ _) (hsw01 _ _ _)
    · exact algIso_trans (hsw01 _ _ _) (hsw12 _ _ _)
    · exact hsw02 _ _ _

/-- Main Theorem 5 (Exact Two-Parameter Moduli Space when `char K ≠ 3`, e.g. `K = ℂ`):
    Every algebra `algFamily z0 z1 z2` is isomorphic to a unique depressed-cubic parameter
    `(p, q) ∈ K × K` with `p = u0*u1 + u0*u2 + u1*u2`, `q = -(u0*u1*u2)` where `u0 + u1 + u2 = 0`
    and `u0, u1, u2` are pairwise distinct (so the cubic `T^3 + p*T + q` is separable). -/
theorem algFamily_depressed_moduli (h3 : (1 + 1 + 1 : K) ≠ 0) :
    (∀ z0 z1 z2 : K, z0 ≠ z1 → z0 ≠ z2 → z1 ≠ z2 →
      ∃ u0 u1 u2 : K, u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧ u0 + u1 + u2 = 0 ∧
        AlgIso (algFamily z0 z1 z2) (algFamily u0 u1 u2)) ∧
    (∀ u0 u1 u2 u0' u1' u2' : K,
      u0 ≠ u1 → u0 ≠ u2 → u1 ≠ u2 → u0 + u1 + u2 = 0 →
      u0' ≠ u1' → u0' ≠ u2' → u1' ≠ u2' → u0' + u1' + u2' = 0 →
      (AlgIso (algFamily u0 u1 u2) (algFamily u0' u1' u2') ↔
        (u0 * u1 + u0 * u2 + u1 * u2 = u0' * u1' + u0' * u2' + u1' * u2' ∧
         u0 * u1 * u2 = u0' * u1' * u2'))) := by
  let threeK : K := 1 + 1 + 1
  constructor
  · intro z0 z1 z2 h01 h02 h12
    let τ : K := -((z0 + z1 + z2) / threeK)
    refine ⟨z0 + τ, z1 + τ, z2 + τ, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact h01 (add_right_cancel h)
    · intro h; exact h02 (add_right_cancel h)
    · intro h; exact h12 (add_right_cancel h)
    · have h3τ : τ + τ + τ = -(z0 + z1 + z2) := by
        have : τ + τ + τ = threeK * τ := by dsimp [threeK]; rw [right_distrib, right_distrib, one_mul]
        rw [this]; dsimp [τ]; rw [mul_neg, div_mul_cancel h3]
      calc (z0 + τ) + (z1 + τ) + (z2 + τ) = (z0 + z1 + z2) + (τ + τ + τ) := by ac_rfl
        _ = (z0 + z1 + z2) + -(z0 + z1 + z2) := by rw [h3τ]
        _ = 0 := add_right_neg _
    · rw [algFamily_translate]; exact algIso_refl _
  · intro u0 u1 u2 u0' u1' u2' h01 h02 h12 hsum h01' h02' h12' hsum'
    rw [algFamily_iso_iff h01 h02 h12 h01' h02' h12']
    constructor
    · rintro ⟨τ, hperm⟩
      have hsum_shift : (u0 + τ) + (u1 + τ) + (u2 + τ) = u0' + u1' + u2' := by
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ac_rfl
      have hτ0 : τ = 0 := by
        have h1 : threeK * τ = 0 := by
          calc threeK * τ = (u0 + u1 + u2) + (τ + τ + τ) := by
                  rw [hsum, zero_add]; dsimp [threeK]; rw [right_distrib, right_distrib, one_mul]
            _ = (u0 + τ) + (u1 + τ) + (u2 + τ) := by ac_rfl
            _ = u0' + u1' + u2' := hsum_shift
            _ = 0 := hsum'
        exact (mul_eq_zero.mp h1).resolve_left h3
      rw [hτ0, add_zero, add_zero, add_zero] at hperm
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact ⟨by have e1 : u1 * u0 = u0 * u1 := mul_comm _ _
                  have e2 : u2 * u0 = u0 * u2 := mul_comm _ _
                  have e3 : u2 * u1 = u1 * u2 := mul_comm _ _
                  (try rw [e1]); (try rw [e2]); (try rw [e3]); ac_rfl,
               by ac_rfl⟩
    · rintro ⟨hp, hq⟩
      refine ⟨0, ?_⟩
      rw [add_zero, add_zero, add_zero]
      -- The monic cubic (T - u0)(T - u1)(T - u2) = T^3 + p*T - q = (T - u0')(T - u1')(T - u2')!
      have hroot : ∀ t : K, (t - u0') * (t - u1') * (t - u2') = (t - u0) * (t - u1) * (t - u2) := by
        intro t
        have hexp : ∀ a b c : K, a + b + c = 0 →
            (t - a) * (t - b) * (t - c) = t * t * t + (a * b + a * c + b * c) * t - a * b * c := by
          intro a b c h0
          calc (t - a) * (t - b) * (t - c)
              = t * t * t - (a + b + c) * (t * t) + (a * b + a * c + b * c) * t - a * b * c := by
                  simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg, neg_add, neg_neg]
                  have s1 : a * (t * t) = a * t * t := by ac_rfl
                  have s2 : b * (t * t) = t * b * t := by ac_rfl
                  have s3 : c * (t * t) = t * t * c := by ac_rfl
                  have s4 : a * b * t = a * b * t := rfl
                  have s5 : a * c * t = a * t * c := by ac_rfl
                  have s6 : b * c * t = t * b * c := by ac_rfl
                  rw [s1, s2, s3, s5, s6]; ac_rfl
            _ = t * t * t + (a * b + a * c + b * c) * t - a * b * c := by
                  rw [h0, zero_mul, sub_zero]
        rw [hexp u0' u1' u2' hsum', hexp u0 u1 u2 hsum, hp, hq]
      have hmem : ∀ t : K, (t = u0 ∨ t = u1 ∨ t = u2) → (t = u0' ∨ t = u1' ∨ t = u2') := by
        intro t ht
        have h0 : (t - u0') * (t - u1') * (t - u2') = 0 := by
          rw [hroot t]
          rcases ht with rfl | rfl | rfl
          · rw [sub_self, zero_mul, zero_mul]
          · rw [sub_self, mul_zero, zero_mul]
          · rw [sub_self, mul_zero]
        rcases mul_eq_zero.mp h0 with h01_z | h2_z
        · rcases mul_eq_zero.mp h01_z with h0_z | h1_z
          · exact Or.inl (sub_eq_zero.mp h0_z)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h1_z))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h2_z))
      rcases hmem u0 (Or.inl rfl) with r0 | r0 | r0 <;>
      rcases hmem u1 (Or.inr (Or.inl rfl)) with r1 | r1 | r1 <;>
      rcases hmem u2 (Or.inr (Or.inr rfl)) with r2 | r2 | r2
      all_goals first
        | exact absurd (r0.trans r1.symm) h01
        | exact absurd (r0.trans r2.symm) h02
        | exact absurd (r1.trans r2.symm) h12
        | exact Or.inl ⟨r0, r1, r2⟩
        | exact Or.inr (Or.inl ⟨r0, r1, r2⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨r0, r1, r2⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r0, r1, r2⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r0, r1, r2⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r0, r1, r2⟩))))

end Classification3D

end EvolutionQ9Dim3

#print axioms EvolutionQ9Dim3.exists_nonzero_idemp_of_det_ne_zero
#print axioms EvolutionQ9Dim3.q9_dim3_A2_iso_W0
#print axioms EvolutionQ9Dim3.derived_eq_A2_of_A2IsoW0
#print axioms EvolutionQ9Dim3.q9_dim3_classification_exhaustive
#print axioms EvolutionQ9Dim3.algExceptional_iso_HuWen
#print axioms EvolutionQ9Dim3.algFamily_not_iso_exceptional
#print axioms EvolutionQ9Dim3.algFamily_iso_iff
#print axioms EvolutionQ9Dim3.algFamily_depressed_moduli
