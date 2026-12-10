/-
  Complete Formalization of Yost's FFS3 Conjecture (VADU 2018 Open Problem 3):
  Every geometric realization of the 16-edge 3-polytope FFS3 is Minkowski indecomposable.

  Self-contained pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace FFS3

/-! ## Section 1: Ordered Field -/

class OrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_total : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

instance {K : Type} [F : OrderedField K] : OfNat K 0 := ⟨F.zero⟩
instance {K : Type} [F : OrderedField K] : OfNat K 1 := ⟨F.one⟩
instance {K : Type} [F : OrderedField K] : Add K := ⟨F.add⟩
instance {K : Type} [F : OrderedField K] : Neg K := ⟨F.neg⟩
instance {K : Type} [F : OrderedField K] : Sub K := ⟨fun a b => F.add a (F.neg b)⟩
instance {K : Type} [F : OrderedField K] : Mul K := ⟨F.mul⟩
instance {K : Type} [F : OrderedField K] : Div K := ⟨fun a b => F.mul a (F.inv b)⟩
instance {K : Type} [F : OrderedField K] : LT K := ⟨F.lt⟩
instance {K : Type} [F : OrderedField K] : LE K := ⟨fun a b => F.lt a b ∨ a = b⟩

section FieldLemmas
variable {K : Type} [F : OrderedField K]

theorem f_add_assoc (a b c : K) : (a + b) + c = a + (b + c) := F.add_assoc a b c
theorem f_add_comm (a b : K) : a + b = b + a := F.add_comm a b
theorem f_zero_add (a : K) : (0 : K) + a = a := F.zero_add a
theorem f_add_left_neg (a : K) : (-a) + a = (0 : K) := F.add_left_neg a
theorem f_mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := F.mul_assoc a b c
theorem f_mul_comm (a b : K) : a * b = b * a := F.mul_comm a b
theorem f_one_mul (a : K) : (1 : K) * a = a := F.one_mul a
theorem f_left_distrib (a b c : K) : a * (b + c) = a * b + a * c := F.left_distrib a b c
theorem f_zero_ne_one : (0 : K) ≠ 1 := F.zero_ne_one
theorem f_mul_inv_cancel {a : K} (ha : a ≠ 0) : a * F.inv a = 1 := F.mul_inv_cancel a ha
theorem f_lt_irrefl (a : K) : ¬ (a < a) := F.lt_irrefl a
theorem f_lt_trans {a b c : K} (h1 : a < b) (h2 : b < c) : a < c := F.lt_trans a b c h1 h2
theorem f_lt_total (a b : K) : a < b ∨ a = b ∨ b < a := F.lt_total a b
theorem f_add_lt_add_left {a b : K} (c : K) (h : a < b) : c + a < c + b := F.add_lt_add_left a b c h
theorem f_mul_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a * b := F.mul_pos a b ha hb
theorem f_sub_eq_add_neg (a b : K) : a - b = a + (-b) := rfl
theorem f_div_eq_mul_inv (a b : K) : a / b = a * F.inv b := rfl

theorem f_add_zero (a : K) : a + 0 = a := by
  rw [f_add_comm, f_zero_add]

theorem f_add_right_neg (a : K) : a + (-a) = 0 := by
  rw [f_add_comm, f_add_left_neg]

theorem f_mul_one (a : K) : a * 1 = a := by
  rw [f_mul_comm, f_one_mul]

theorem f_right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [f_mul_comm, f_left_distrib, f_mul_comm c a, f_mul_comm c b]

theorem f_add_left_cancel {a b c : K} (h : c + a = c + b) : a = b := by
  have h1 : (-c) + (c + a) = (-c) + (c + b) := congrArg (fun x => (-c) + x) h
  rw [← f_add_assoc, ← f_add_assoc, f_add_left_neg, f_zero_add, f_zero_add] at h1
  exact h1

theorem f_add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [f_add_comm a c, f_add_comm b c] at h
  exact f_add_left_cancel h

theorem f_mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← f_left_distrib, f_zero_add, f_add_zero]
  exact f_add_left_cancel h

theorem f_zero_mul (a : K) : (0 : K) * a = 0 := by
  rw [f_mul_comm, f_mul_zero]

theorem f_neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  have h1 : (-a) + (a + b) = (-a) + 0 := congrArg (fun x => (-a) + x) h
  rw [← f_add_assoc, f_add_left_neg, f_zero_add, f_add_zero] at h1
  exact h1.symm

theorem f_neg_zero : -(0 : K) = 0 :=
  f_neg_eq_of_add_eq_zero (f_zero_add 0)

theorem f_neg_neg (a : K) : -(-a) = a :=
  f_neg_eq_of_add_eq_zero (f_add_left_neg a)

theorem f_neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply f_neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = a + (b + ((-a) + (-b))) := f_add_assoc _ _ _
    _ = a + ((b + (-a)) + (-b)) := by rw [← f_add_assoc b]
    _ = a + (((-a) + b) + (-b)) := by rw [f_add_comm b (-a)]
    _ = a + ((-a) + (b + (-b))) := by rw [f_add_assoc (-a)]
    _ = a + ((-a) + 0) := by rw [f_add_right_neg]
    _ = a + (-a) := by rw [f_add_zero]
    _ = 0 := f_add_right_neg a

theorem f_mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm
  apply f_neg_eq_of_add_eq_zero
  rw [← f_left_distrib, f_add_right_neg, f_mul_zero]

theorem f_neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [f_mul_comm, f_mul_neg, f_mul_comm]

theorem f_neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [f_neg_mul, f_mul_neg, f_neg_neg]

theorem f_sub_self (a : K) : a - a = 0 := f_add_right_neg a

theorem f_sub_zero (a : K) : a - 0 = a := by
  rw [f_sub_eq_add_neg, f_neg_zero, f_add_zero]

theorem f_zero_sub (a : K) : (0 : K) - a = -a := by
  rw [f_sub_eq_add_neg, f_zero_add]

theorem f_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  have h1 : (a + (-b)) + b = 0 + b := congrArg (fun x => x + b) h
  rw [f_add_assoc, f_add_left_neg, f_add_zero, f_zero_add] at h1
  exact h1

theorem f_inv_mul_cancel {a : K} (ha : a ≠ 0) : F.inv a * a = 1 := by
  rw [f_mul_comm, f_mul_inv_cancel ha]

theorem f_mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases Classical.em (a = 0) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    have h1 : F.inv a * (a * b) = F.inv a * 0 := congrArg (fun x => F.inv a * x) h
    rw [← f_mul_assoc, f_inv_mul_cancel ha, f_one_mul, f_mul_zero] at h1
    exact h1

theorem f_ne_zero_of_pos {a : K} (h : (0 : K) < a) : a ≠ 0 := by
  intro ha; rw [ha] at h; exact f_lt_irrefl 0 h

theorem f_ne_zero_of_neg {a : K} (h : a < 0) : a ≠ 0 := by
  intro ha; rw [ha] at h; exact f_lt_irrefl 0 h

theorem f_add_lt_add_right {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [f_add_comm a c, f_add_comm b c]
  exact f_add_lt_add_left c h

theorem f_add_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  have h1 : (0 : K) + b < a + b := f_add_lt_add_right b ha
  rw [f_zero_add] at h1
  exact f_lt_trans hb h1

theorem f_add_le_add_left {a b : K} (c : K) (h : a ≤ b) : c + a ≤ c + b := by
  cases h with
  | inl hlt => exact Or.inl (f_add_lt_add_left c hlt)
  | inr heq => exact Or.inr (congrArg (fun x => c + x) heq)

theorem f_add_le_add_right {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [f_add_comm a c, f_add_comm b c]
  exact f_add_le_add_left c h

theorem f_le_refl (a : K) : a ≤ a := Or.inr rfl

theorem f_le_trans {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases h1 with
  | inl h1' =>
    cases h2 with
    | inl h2' => exact Or.inl (f_lt_trans h1' h2')
    | inr h2' => rw [← h2']; exact Or.inl h1'
  | inr h1' => rw [h1']; exact h2

theorem f_lt_of_lt_of_le {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  cases h2 with
  | inl h2' => exact f_lt_trans h1 h2'
  | inr h2' => rw [← h2']; exact h1

theorem f_lt_of_le_of_lt {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  cases h1 with
  | inl h1' => exact f_lt_trans h1' h2
  | inr h1' => rw [h1']; exact h2

theorem f_le_antisymm {a b : K} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases h1 with
  | inl h1' =>
    cases h2 with
    | inl h2' => exact False.elim (f_lt_irrefl a (f_lt_trans h1' h2'))
    | inr h2' => exact h2'.symm
  | inr h1' => exact h1'

theorem f_le_total (a b : K) : a ≤ b ∨ b ≤ a := by
  rcases f_lt_total a b with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem f_neg_pos_of_neg {a : K} (h : a < 0) : (0 : K) < -a := by
  have h1 := f_add_lt_add_left (-a) h
  rw [f_add_left_neg, f_add_zero] at h1
  exact h1

theorem f_neg_neg_of_pos {a : K} (h : (0 : K) < a) : -a < 0 := by
  have h1 := f_add_lt_add_left (-a) h
  rw [f_add_zero, f_add_left_neg] at h1
  exact h1

theorem f_neg_of_neg_pos {a : K} (h : (0 : K) < -a) : a < 0 := by
  have h1 := f_neg_neg_of_pos h
  rw [f_neg_neg] at h1
  exact h1

theorem f_one_pos : (0 : K) < 1 := by
  rcases f_lt_total (0 : K) 1 with h | h | h
  · exact h
  · exact False.elim (f_zero_ne_one h)
  · have hneg : (0 : K) < -(1 : K) := f_neg_pos_of_neg h
    have hmul : (0 : K) < (-(1 : K)) * (-(1 : K)) := f_mul_pos hneg hneg
    rw [f_neg_mul_neg, f_one_mul] at hmul
    exact hmul

theorem f_mul_neg_of_pos_of_neg {a b : K} (ha : (0 : K) < a) (hb : b < 0) : a * b < 0 := by
  have h1 : (0 : K) < a * (-b) := f_mul_pos ha (f_neg_pos_of_neg hb)
  rw [f_mul_neg] at h1
  exact f_neg_of_neg_pos h1

theorem f_mul_pos_of_neg_of_neg {a b : K} (ha : a < 0) (hb : b < 0) : (0 : K) < a * b := by
  have h1 : (0 : K) < (-a) * (-b) := f_mul_pos (f_neg_pos_of_neg ha) (f_neg_pos_of_neg hb)
  rw [f_neg_mul_neg] at h1
  exact h1

theorem f_inv_pos {a : K} (ha : (0 : K) < a) : (0 : K) < F.inv a := by
  rcases f_lt_total (0 : K) (F.inv a) with h | h | h
  · exact h
  · have h1 := f_mul_inv_cancel (f_ne_zero_of_pos ha)
    rw [← h, f_mul_zero] at h1
    exact False.elim (f_zero_ne_one h1)
  · have h1 := f_mul_neg_of_pos_of_neg ha h
    rw [f_mul_inv_cancel (f_ne_zero_of_pos ha)] at h1
    exact False.elim (f_lt_irrefl 0 (f_lt_trans f_one_pos h1))

theorem f_mul_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a * b := by
  cases ha with
  | inl ha' =>
    cases hb with
    | inl hb' => exact Or.inl (f_mul_pos ha' hb')
    | inr hb' => rw [← hb', f_mul_zero]; exact Or.inr rfl
  | inr ha' => rw [← ha', f_zero_mul]; exact Or.inr rfl

theorem f_nonneg_of_mul_nonpos_of_neg {a b : K} (hb : b < 0) (hab : a * b ≤ 0) : (0 : K) ≤ a := by
  rcases f_lt_total (0 : K) a with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have hp : (0 : K) < a * b := f_mul_pos_of_neg_of_neg h hb
    exact False.elim (f_lt_irrefl 0 (f_lt_of_lt_of_le hp hab))

theorem f_add_eq_of_le_of_le_of_add_eq {a b c d : K}
    (h1 : a ≤ c) (h2 : b ≤ d) (hsum : a + b = c + d) : a = c ∧ b = d := by
  cases h1 with
  | inl h1lt =>
    have hlt : a + b < c + d := f_lt_of_lt_of_le (f_add_lt_add_right b h1lt) (f_add_le_add_left c h2)
    rw [hsum] at hlt
    exact False.elim (f_lt_irrefl _ hlt)
  | inr h1eq =>
    rw [h1eq] at hsum
    exact ⟨h1eq, f_add_left_cancel hsum⟩

theorem f_zero_of_sum_two_pos_mul {a b x : K} (ha : (0 : K) < a) (hb : (0 : K) < b)
    (h : (a + b) * x = 0) : x = 0 := by
  have hab : (0 : K) < a + b := f_add_pos ha hb
  cases f_mul_eq_zero h with
  | inl h0 => exact False.elim (f_ne_zero_of_pos hab h0)
  | inr hx => exact hx

theorem f_add_comm_four (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d)
      = a + (b + (c + d)) := f_add_assoc _ _ _
    _ = a + ((b + c) + d) := by rw [← f_add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [f_add_comm b c]
    _ = a + (c + (b + d)) := by rw [f_add_assoc c b d]
    _ = (a + c) + (b + d) := by rw [← f_add_assoc a c]

theorem f_sub_distrib (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [f_sub_eq_add_neg, f_sub_eq_add_neg, f_left_distrib, f_mul_neg]

end FieldLemmas

/-! ## Section 2: 3D Vector Space and Cramer's 4-Vector Identity -/

structure Vec3 (K : Type) where
  x : K
  y : K
  z : K

section Vec3Lemmas
variable {K : Type} [F : OrderedField K]

def vzero : Vec3 K := ⟨0, 0, 0⟩
def vadd (a b : Vec3 K) : Vec3 K := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def vneg (a : Vec3 K) : Vec3 K := ⟨-a.x, -a.y, -a.z⟩
def vsub (a b : Vec3 K) : Vec3 K := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def smul (c : K) (a : Vec3 K) : Vec3 K := ⟨c * a.x, c * a.y, c * a.z⟩
def dot (a b : Vec3 K) : K := a.x * b.x + a.y * b.y + a.z * b.z

def det3 (a b c : Vec3 K) : K :=
  a.x * (b.y * c.z - b.z * c.y) -
  a.y * (b.x * c.z - b.z * c.x) +
  a.z * (b.x * c.y - b.y * c.x)

theorem dot_vzero_left (b : Vec3 K) : dot (vzero : Vec3 K) b = 0 := by
  unfold dot vzero
  rw [f_zero_mul, f_zero_mul, f_zero_mul, f_zero_add, f_zero_add]

theorem dot_vzero_right (a : Vec3 K) : dot a (vzero : Vec3 K) = 0 := by
  unfold dot vzero
  rw [f_mul_zero, f_mul_zero, f_mul_zero, f_zero_add, f_zero_add]

theorem dot_comm (a b : Vec3 K) : dot a b = dot b a := by
  unfold dot
  rw [f_mul_comm a.x b.x, f_mul_comm a.y b.y, f_mul_comm a.z b.z]

theorem dot_vadd_left (a b c : Vec3 K) : dot (vadd a b) c = dot a c + dot b c := by
  unfold dot vadd
  rw [f_right_distrib, f_right_distrib, f_right_distrib]
  rw [f_add_comm_four (a.x * c.x) (b.x * c.x) (a.y * c.y) (b.y * c.y)]
  rw [f_add_comm_four (a.x * c.x + a.y * c.y) (b.x * c.x + b.y * c.y) (a.z * c.z) (b.z * c.z)]

theorem dot_vadd_right (a b c : Vec3 K) : dot a (vadd b c) = dot a b + dot a c := by
  rw [dot_comm, dot_vadd_left, dot_comm b a, dot_comm c a]

theorem dot_smul_left (c : K) (a b : Vec3 K) : dot (smul c a) b = c * dot a b := by
  unfold dot smul
  rw [f_left_distrib, f_left_distrib, f_mul_assoc, f_mul_assoc, f_mul_assoc]

theorem dot_smul_right (c : K) (a b : Vec3 K) : dot a (smul c b) = c * dot a b := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_vneg_left (a b : Vec3 K) : dot (vneg a) b = -(dot a b) := by
  unfold dot vneg
  rw [f_neg_mul, f_neg_mul, f_neg_mul, f_neg_add, f_neg_add]

theorem dot_vneg_right (a b : Vec3 K) : dot a (vneg b) = -(dot a b) := by
  rw [dot_comm, dot_vneg_left, dot_comm]

theorem dot_vsub_right (a b c : Vec3 K) : dot a (vsub b c) = dot a b - dot a c := by
  have h : vsub b c = vadd b (vneg c) := rfl
  rw [h, dot_vadd_right, dot_vneg_right]
  rfl

private theorem cramer_coord_aux (x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : K) :
    let d1 := x2 * (y3 * z4 - z3 * y4) - y2 * (x3 * z4 - z3 * x4) + z2 * (x3 * y4 - y3 * x4)
    let d2 := x1 * (y3 * z4 - z3 * y4) - y1 * (x3 * z4 - z3 * x4) + z1 * (x3 * y4 - y3 * x4)
    let d3 := x1 * (y2 * z4 - z2 * y4) - y1 * (x2 * z4 - z2 * x4) + z1 * (x2 * y4 - y2 * x4)
    let d4 := x1 * (y2 * z3 - z2 * y3) - y1 * (x2 * z3 - z2 * x3) + z1 * (x2 * y3 - y2 * x3)
    (d1 * x1 - d2 * x2) + (d3 * x3 - d4 * x4) = 0 := by
  intro d1 d2 d3 d4
  have det_alt : ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : K,
      a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)
      = a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2) := by
    intro a1 a2 a3 b1 b2 b3 c1 c2 c3
    have hrest :
        (-(a2 * (b1 * c3 - b3 * c1))) + a3 * (b1 * c2 - b2 * c1)
        = (-(b1 * (a2 * c3 - a3 * c2))) + c1 * (a2 * b3 - a3 * b2) := by
      have e1 : -(a2 * (b1 * c3 - b3 * c1)) = (-(a2 * b1 * c3)) + a2 * b3 * c1 := by
        rw [f_sub_distrib, f_sub_eq_add_neg, f_neg_add, f_neg_neg, f_mul_assoc, f_mul_assoc]
      have e2 : a3 * (b1 * c2 - b2 * c1) = a3 * b1 * c2 + (-(a3 * b2 * c1)) := by
        rw [f_sub_distrib, f_sub_eq_add_neg, f_mul_assoc, f_mul_assoc]
      have e3 : -(b1 * (a2 * c3 - a3 * c2)) = (-(a2 * b1 * c3)) + a3 * b1 * c2 := by
        rw [f_sub_distrib, f_sub_eq_add_neg, f_neg_add, f_neg_neg, ← f_mul_assoc, ← f_mul_assoc,
            f_mul_comm b1 a2, f_mul_comm b1 a3]
      have e4 : c1 * (a2 * b3 - a3 * b2) = a2 * b3 * c1 + (-(a3 * b2 * c1)) := by
        rw [f_sub_distrib, f_sub_eq_add_neg, f_mul_comm c1 (a2 * b3), f_mul_comm c1 (a3 * b2)]
      rw [e1, e2, e3, e4]
      exact f_add_comm_four _ _ _ _
    change (a1 * (b2 * c3 - b3 * c2) + (-(a2 * (b1 * c3 - b3 * c1)))) + a3 * (b1 * c2 - b2 * c1) =
           (a1 * (b2 * c3 - b3 * c2) + (-(b1 * (a2 * c3 - a3 * c2)))) + c1 * (a2 * b3 - a3 * b2)
    rw [f_add_assoc, f_add_assoc, hrest]
  let m12 := y1 * z2 - z1 * y2
  let m13 := y1 * z3 - z1 * y3
  let m14 := y1 * z4 - z1 * y4
  let m23 := y2 * z3 - z2 * y3
  let m24 := y2 * z4 - z2 * y4
  let m34 := y3 * z4 - z3 * y4
  have hd1 : d1 = x2 * m34 - x3 * m24 + x4 * m23 := det_alt x2 y2 z2 x3 y3 z3 x4 y4 z4
  have hd2 : d2 = x1 * m34 - x3 * m14 + x4 * m13 := det_alt x1 y1 z1 x3 y3 z3 x4 y4 z4
  have hd3 : d3 = x1 * m24 - x2 * m14 + x4 * m12 := det_alt x1 y1 z1 x2 y2 z2 x4 y4 z4
  have hd4 : d4 = x1 * m23 - x2 * m13 + x3 * m12 := det_alt x1 y1 z1 x2 y2 z2 x3 y3 z3
  have exp : ∀ a b c x : K, (a - b + c) * x = (a * x + (-(b * x))) + c * x := by
    intro a b c x
    rw [f_sub_eq_add_neg, f_right_distrib, f_right_distrib, f_neg_mul]
  have exp_neg : ∀ a b c x : K, -((a - b + c) * x) = ((-(a * x)) + b * x) + (-(c * x)) := by
    intro a b c x
    rw [exp, f_neg_add, f_neg_add, f_neg_neg]
  change (d1 * x1 + (-(d2 * x2))) + (d3 * x3 + (-(d4 * x4))) = 0
  rw [hd1, hd2, hd3, hd4, exp, exp_neg, exp, exp_neg]
  have norm : ∀ a b c : K, (a * b) * c = (a * c) * b := by
    intro a b c; rw [f_mul_assoc, f_mul_comm b c, ← f_mul_assoc]
  rw [norm x2 m34 x1, norm x3 m24 x1, norm x4 m23 x1]
  rw [norm x1 m34 x2, norm x3 m14 x2, norm x4 m13 x2]
  rw [norm x1 m24 x3, norm x2 m14 x3, norm x4 m12 x3]
  rw [norm x1 m23 x4, norm x2 m13 x4, norm x3 m12 x4]
  rw [f_mul_comm x2 x1, f_mul_comm x3 x1, f_mul_comm x4 x1]
  rw [f_mul_comm x3 x2, f_mul_comm x4 x2, f_mul_comm x4 x3]
  have cancel6 : ∀ t1 t2 t3 t4 t5 t6 : K,
      (((t1 + (-t2)) + t3) + (((-t1) + t4) + (-t5))) +
      (((t2 + (-t4)) + t6) + (((-t3) + t5) + (-t6))) = 0 := by
    intro t1 t2 t3 t4 t5 t6
    have pair_cancel : ∀ a b c d e f : K,
        ((a + b) + c) + ((d + e) + f) = ((a + d) + (b + e)) + (c + f) := by
      intro a b c d e f
      rw [f_add_comm_four (a + b) c (d + e) f, f_add_comm_four a b d e]
    rw [pair_cancel t1 (-t2) t3 (-t1) t4 (-t5), f_add_right_neg t1, f_zero_add]
    rw [pair_cancel t2 (-t4) t6 (-t3) t5 (-t6), f_add_right_neg t6, f_add_zero]
    rw [f_add_comm_four ((-t2) + t4) (t3 + (-t5)) (t2 + (-t3)) ((-t4) + t5)]
    rw [f_add_comm_four (-t2) t4 t2 (-t3), f_add_left_neg t2, f_zero_add]
    rw [f_add_comm_four t3 (-t5) (-t4) t5, f_add_left_neg t5, f_add_zero]
    rw [f_add_comm t3 (-t4), f_add_comm_four t4 (-t3) (-t4) t3,
        f_add_right_neg t4, f_add_left_neg t3, f_zero_add]
  exact cancel6 _ _ _ _ _ _

theorem det3_cramer_zero (a b c d : Vec3 K) :
    vadd (vadd (smul (det3 b c d) a) (smul (-(det3 a c d)) b))
         (vadd (smul (det3 a b d) c) (smul (-(det3 a b c)) d)) = vzero := by
  have hx : ((det3 b c d * a.x) + ((-(det3 a c d)) * b.x)) +
            ((det3 a b d * c.x) + ((-(det3 a b c)) * d.x)) = 0 := by
    rw [f_neg_mul, f_neg_mul]
    exact cramer_coord_aux a.x a.y a.z b.x b.y b.z c.x c.y c.z d.x d.y d.z
  have hneg_sub : ∀ p q : K, -(p - q) = q - p := by
    intro p q; rw [f_sub_eq_add_neg, f_sub_eq_add_neg, f_neg_add, f_neg_neg, f_add_comm]
  have det_swap_xy : ∀ u v w : Vec3 K,
      det3 u v w = -(det3 ⟨u.y, u.x, u.z⟩ ⟨v.y, v.x, v.z⟩ ⟨w.y, w.x, w.z⟩) := by
    intro u v w
    unfold det3
    dsimp only
    change (u.x * (v.y * w.z - v.z * w.y) + (-(u.y * (v.x * w.z - v.z * w.x)))) + u.z * (v.x * w.y - v.y * w.x) =
           -((u.y * (v.x * w.z - v.z * w.x) + (-(u.x * (v.y * w.z - v.z * w.y)))) + u.z * (v.y * w.x - v.x * w.y))
    rw [f_neg_add, f_neg_add, f_neg_neg, ← f_mul_neg u.z]
    have hs : -(v.y * w.x - v.x * w.y) = v.x * w.y - v.y * w.x := hneg_sub _ _
    rw [hs, f_add_comm (-(u.y * _)) (u.x * _)]
  have det_swap_xz : ∀ u v w : Vec3 K,
      det3 u v w = -(det3 ⟨u.z, u.y, u.x⟩ ⟨v.z, v.y, v.x⟩ ⟨w.z, w.y, w.x⟩) := by
    intro u v w
    unfold det3
    dsimp only
    change (u.x * (v.y * w.z - v.z * w.y) + (-(u.y * (v.x * w.z - v.z * w.x)))) + u.z * (v.x * w.y - v.y * w.x) =
           -((u.z * (v.y * w.x - v.x * w.y) + (-(u.y * (v.z * w.x - v.x * w.z)))) + u.x * (v.z * w.y - v.y * w.z))
    rw [f_neg_add, f_neg_add, f_neg_neg, ← f_mul_neg u.z, ← f_mul_neg u.x]
    have s1 : -(v.y * w.x - v.x * w.y) = v.x * w.y - v.y * w.x := hneg_sub _ _
    have s2 : -(v.z * w.y - v.y * w.z) = v.y * w.z - v.z * w.y := hneg_sub _ _
    have s3 : u.y * (v.z * w.x - v.x * w.z) = -(u.y * (v.x * w.z - v.z * w.x)) := by
      rw [← f_mul_neg]; congr 1; exact (hneg_sub _ _).symm
    rw [s1, s2, s3]
    rw [f_add_comm (u.z * _ + _) (u.x * _), ← f_add_assoc, f_add_comm (u.x * _) (u.z * _)]
    rw [f_add_assoc, f_add_comm (-(u.y * _)) (u.z * _), ← f_add_assoc, f_add_comm (u.x * _) (u.z * _)]
  have hy : ((det3 b c d * a.y) + ((-(det3 a c d)) * b.y)) +
            ((det3 a b d * c.y) + ((-(det3 a b c)) * d.y)) = 0 := by
    rw [det_swap_xy b c d, det_swap_xy a c d, det_swap_xy a b d, det_swap_xy a b c]
    rw [f_neg_neg, f_neg_neg, f_neg_mul, f_neg_mul]
    have h0 := cramer_coord_aux a.y a.x a.z b.y b.x b.z c.y c.x c.z d.y d.x d.z
    have hneg0 : -(((det3 ⟨b.y, b.x, b.z⟩ ⟨c.y, c.x, c.z⟩ ⟨d.y, d.x, d.z⟩ * a.y -
                     det3 ⟨a.y, a.x, a.z⟩ ⟨c.y, c.x, c.z⟩ ⟨d.y, d.x, d.z⟩ * b.y) +
                    (det3 ⟨a.y, a.x, a.z⟩ ⟨b.y, b.x, b.z⟩ ⟨d.y, d.x, d.z⟩ * c.y -
                     det3 ⟨a.y, a.x, a.z⟩ ⟨b.y, b.x, b.z⟩ ⟨c.y, c.x, c.z⟩ * d.y))) = 0 := by
      unfold det3; dsimp only; rw [h0, f_neg_zero]
    rw [f_sub_eq_add_neg, f_sub_eq_add_neg, f_neg_add, f_neg_add, f_neg_add, f_neg_neg, f_neg_neg] at hneg0
    exact hneg0
  have hz : ((det3 b c d * a.z) + ((-(det3 a c d)) * b.z)) +
            ((det3 a b d * c.z) + ((-(det3 a b c)) * d.z)) = 0 := by
    rw [det_swap_xz b c d, det_swap_xz a c d, det_swap_xz a b d, det_swap_xz a b c]
    rw [f_neg_neg, f_neg_neg, f_neg_mul, f_neg_mul]
    have h0 := cramer_coord_aux a.z a.y a.x b.z b.y b.x c.z c.y c.x d.z d.y d.x
    have hneg0 : -(((det3 ⟨b.z, b.y, b.x⟩ ⟨c.z, c.y, c.x⟩ ⟨d.z, d.y, d.x⟩ * a.z -
                     det3 ⟨a.z, a.y, a.x⟩ ⟨c.z, c.y, c.x⟩ ⟨d.z, d.y, d.x⟩ * b.z) +
                    (det3 ⟨a.z, a.y, a.x⟩ ⟨b.z, b.y, b.x⟩ ⟨d.z, d.y, d.x⟩ * c.z -
                     det3 ⟨a.z, a.y, a.x⟩ ⟨b.z, b.y, b.x⟩ ⟨c.z, c.y, c.x⟩ * d.z))) = 0 := by
      unfold det3; dsimp only; rw [h0, f_neg_zero]
    rw [f_sub_eq_add_neg, f_sub_eq_add_neg, f_neg_add, f_neg_add, f_neg_add, f_neg_neg, f_neg_neg] at hneg0
    exact hneg0
  unfold vadd smul vzero
  have hmk : ∀ x1 y1 z1 : K, x1 = 0 → y1 = 0 → z1 = 0 → (⟨x1, y1, z1⟩ : Vec3 K) = ⟨0, 0, 0⟩ := by
    intro x1 y1 z1 h1 h2 h3; rw [h1, h2, h3]
  exact hmk _ _ _ hx hy hz

theorem vec3_basis_expand {a b c : Vec3 K} (hdet : det3 a b c ≠ 0) (u : Vec3 K) :
    ∃ ca cb cc : K, u = vadd (vadd (smul ca a) (smul cb b)) (smul cc c) := by
  let D := det3 a b c
  refine ⟨det3 b c u / D, (-(det3 a c u)) / D, det3 a b u / D, ?_⟩
  have hcr := det3_cramer_zero a b c u
  have solve_coord : ∀ c1 c2 c3 ux ax bx cx : K,
      ((c1 * ax) + (c2 * bx)) + ((c3 * cx) + ((-D) * ux)) = 0 →
      ux = (((c1 / D) * ax) + ((c2 / D) * bx)) + ((c3 / D) * cx) := by
    intro c1 c2 c3 ux ax bx cx h
    have h1 : (((c1 * ax) + (c2 * bx)) + (c3 * cx)) - (D * ux) = 0 := by
      rw [f_neg_mul] at h
      rw [f_sub_eq_add_neg, f_add_assoc ((c1 * ax) + (c2 * bx)) (c3 * cx) (-(D * ux))]
      exact h
    have h2 : ((c1 * ax) + (c2 * bx)) + (c3 * cx) = D * ux := f_sub_eq_zero h1
    have h3 : F.inv D * (D * ux) = F.inv D * (((c1 * ax) + (c2 * bx)) + (c3 * cx)) :=
      congrArg (fun x => F.inv D * x) h2.symm
    rw [← f_mul_assoc, f_inv_mul_cancel hdet, f_one_mul] at h3
    rw [h3, f_left_distrib, f_left_distrib, f_div_eq_mul_inv, f_div_eq_mul_inv, f_div_eq_mul_inv]
    rw [← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc]
    rw [f_mul_comm (F.inv D) c1, f_mul_comm (F.inv D) c2, f_mul_comm (F.inv D) c3]
  have hxs := congrArg Vec3.x hcr
  have hys := congrArg Vec3.y hcr
  have hzs := congrArg Vec3.z hcr
  unfold vadd smul vzero at hxs hys hzs
  unfold vadd smul
  cases u with | mk ux uy uz =>
    congr 1
    · exact solve_coord _ _ _ ux a.x b.x c.x hxs
    · exact solve_coord _ _ _ uy a.y b.y c.y hys
    · exact solve_coord _ _ _ uz a.z b.z c.z hzs

end Vec3Lemmas

/-! ## Section 3: Degree-3 and Degree-4 Vertex Lemmas -/

section VertexLemmas
variable {K : Type} [F : OrderedField K]

private theorem two_vec_nondep_contradiction {na nb ubc uda : Vec3 K}
    (hlin : ∀ d : Vec3 K, det3 na nb d = 0)
    (hbc_a : dot na ubc < 0)
    (hda_a : dot na uda = 0) (hda_b : dot nb uda < 0) : False := by
  have h1 := hlin ⟨1, 0, 0⟩
  have h2 := hlin ⟨0, 1, 0⟩
  have h3 := hlin ⟨0, 0, 1⟩
  unfold det3 at h1 h2 h3
  dsimp only at h1 h2 h3
  have m_yz : na.y * nb.z - na.z * nb.y = 0 := by
    simp only [f_mul_zero, f_mul_one, f_sub_zero, f_zero_sub, f_mul_neg] at h1
    rw [f_neg_neg] at h1
    exact h1
  have m_xz : na.x * nb.z - na.z * nb.x = 0 := by
    simp only [f_mul_zero, f_mul_one, f_sub_zero, f_zero_sub, f_mul_neg] at h2
    have h2' := congrArg (fun x => -x) h2
    rw [f_neg_add, f_neg_neg, f_neg_zero] at h2'
    exact h2'
  have m_xy : na.x * nb.y - na.y * nb.x = 0 := by
    simp only [f_mul_zero, f_mul_one, f_sub_zero, f_add_zero] at h3
    exact h3
  have exy := f_sub_eq_zero m_xy
  have exz := f_sub_eq_zero m_xz
  have eyz := f_sub_eq_zero m_yz
  have hnx : na.x * dot nb uda = nb.x * dot na uda := by
    unfold dot
    rw [f_left_distrib, f_left_distrib, f_left_distrib, f_left_distrib]
    rw [← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc]
    rw [f_mul_comm na.x nb.x, exy, exz, f_mul_comm na.y nb.x, f_mul_comm na.z nb.x]
  have hny : na.y * dot nb uda = nb.y * dot na uda := by
    unfold dot
    rw [f_left_distrib, f_left_distrib, f_left_distrib, f_left_distrib]
    rw [← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc]
    rw [← exy, f_mul_comm na.x nb.y, f_mul_comm na.y nb.y, eyz, f_mul_comm na.z nb.y]
  have hnz : na.z * dot nb uda = nb.z * dot na uda := by
    unfold dot
    rw [f_left_distrib, f_left_distrib, f_left_distrib, f_left_distrib]
    rw [← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc]
    rw [← exz, f_mul_comm na.x nb.z, ← eyz, f_mul_comm na.y nb.z, f_mul_comm na.z nb.z]
  rw [hda_a, f_mul_zero] at hnx hny hnz
  have hx0 : na.x = 0 := (f_mul_eq_zero hnx).resolve_right (f_ne_zero_of_neg hda_b)
  have hy0 : na.y = 0 := (f_mul_eq_zero hny).resolve_right (f_ne_zero_of_neg hda_b)
  have hz0 : na.z = 0 := (f_mul_eq_zero hnz).resolve_right (f_ne_zero_of_neg hda_b)
  have h0' : dot na ubc = 0 := by
    unfold dot; rw [hx0, hy0, hz0, f_zero_mul, f_zero_mul, f_zero_mul, f_zero_add, f_zero_add]
  exact f_ne_zero_of_neg hbc_a h0'

/-- At a degree-3 vertex, the three facet normals have nonzero determinant. -/
theorem deg3_det_ne_zero {na nb nc uab ubc uca : Vec3 K}
    (hab_a : dot na uab = 0) (hab_b : dot nb uab = 0) (hab_c : dot nc uab < 0)
    (hbc_a : dot na ubc < 0)
    (hca_a : dot na uca = 0) (hca_b : dot nb uca < 0) :
    det3 na nb nc ≠ 0 := by
  intro hdet
  have hlin : ∀ d : Vec3 K, det3 na nb d = 0 := by
    intro d
    have hcr := det3_cramer_zero na nb nc d
    rw [hdet, f_neg_zero] at hcr
    have hz : smul (0 : K) d = vzero := by
      unfold smul vzero; rw [f_zero_mul, f_zero_mul, f_zero_mul]
    rw [hz] at hcr
    have hvz : ∀ v : Vec3 K, vadd v vzero = v := by
      intro v; unfold vadd vzero; rw [f_add_zero, f_add_zero, f_add_zero]
    rw [hvz] at hcr
    have hd_ab := congrArg (fun v => dot v uab) hcr
    rw [dot_vzero_left, dot_vadd_left, dot_vadd_left, dot_smul_left, dot_smul_left, dot_smul_left,
        hab_a, hab_b, f_mul_zero, f_mul_zero, f_zero_add, f_zero_add] at hd_ab
    exact (f_mul_eq_zero hd_ab).resolve_right (f_ne_zero_of_neg hab_c)
  exact two_vec_nondep_contradiction hlin hbc_a hca_a hca_b

/-- At a degree-4 vertex, there exist strictly positive scalars pa, pb, pc, pd > 0
    such that pa*na - pb*nb + pc*nc - pd*nd = 0, AND det3 na nb nc != 0. -/
theorem deg4_alternating_relation {na nb nc nd uab ubc ucd uda : Vec3 K}
    (hab_a : dot na uab = 0) (hab_b : dot nb uab = 0) (hab_c : dot nc uab < 0) (hab_d : dot nd uab < 0)
    (hbc_b : dot nb ubc = 0) (hbc_c : dot nc ubc = 0) (hbc_d : dot nd ubc < 0) (hbc_a : dot na ubc < 0)
    (hcd_c : dot nc ucd = 0) (hcd_d : dot nd ucd = 0) (hcd_a : dot na ucd < 0) (hcd_b : dot nb ucd < 0)
    (hda_a : dot na uda = 0) (hda_b : dot nb uda < 0) :
    det3 na nb nc ≠ 0 ∧
    ∃ pa pb pc pd : K, (0 : K) < pa ∧ (0 : K) < pb ∧ (0 : K) < pc ∧ (0 : K) < pd ∧
      vadd (vadd (smul pa na) (smul (-pb) nb))
           (vadd (smul pc nc) (smul (-pd) nd)) = vzero := by
  have hdet : det3 na nb nc ≠ 0 :=
    deg3_det_ne_zero hab_a hab_b hab_c hbc_a hda_a hda_b
  refine ⟨hdet, ?_⟩
  let c1 := det3 nb nc nd
  let c2 := det3 na nc nd
  let c3 := det3 na nb nd
  let c4 := det3 na nb nc
  have hcr : vadd (vadd (smul c1 na) (smul (-c2) nb))
                  (vadd (smul c3 nc) (smul (-c4) nd)) = vzero :=
    det3_cramer_zero na nb nc nd
  have same_sign_pos : ∀ x y p q : K, p < 0 → q < 0 → x * p + (-y) * q = 0 → (0 : K) < y → (0 : K) < x := by
    intro x y p q hp hq heq hy
    have hyq : y * q < 0 := f_mul_neg_of_pos_of_neg hy hq
    rw [f_neg_mul] at heq
    have hxp : x * p = y * q := f_sub_eq_zero heq
    have hxp_neg : x * p < 0 := by rw [hxp]; exact hyq
    rcases f_lt_total (0 : K) x with h | h | h
    · exact h
    · rw [← h, f_zero_mul] at hxp_neg; exact False.elim (f_lt_irrefl 0 hxp_neg)
    · have hpos := f_mul_pos_of_neg_of_neg h hp
      exact False.elim (f_lt_irrefl 0 (f_lt_trans hpos hxp_neg))
  have same_sign_neg : ∀ x y p q : K, p < 0 → q < 0 → x * p + (-y) * q = 0 → y < 0 → x < 0 := by
    intro x y p q hp hq heq hy
    have h1 : (-x) * p + (-(-y)) * q = 0 := by
      have h0 := congrArg (fun z => -z) heq
      rw [f_neg_add, f_neg_zero, ← f_neg_mul, ← f_neg_mul] at h0
      exact h0
    exact f_neg_of_neg_pos (same_sign_pos (-x) (-y) p q hp hq h1 (f_neg_pos_of_neg hy))
  have e_ab : c3 * dot nc uab + (-c4) * dot nd uab = 0 := by
    have h := congrArg (fun v => dot v uab) hcr
    rw [dot_vzero_left, dot_vadd_left, dot_vadd_left, dot_vadd_left,
        dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left,
        hab_a, hab_b, f_mul_zero, f_mul_zero, f_zero_add, f_zero_add] at h
    exact h
  have e_bc : c1 * dot na ubc + (-c4) * dot nd ubc = 0 := by
    have h := congrArg (fun v => dot v ubc) hcr
    rw [dot_vzero_left, dot_vadd_left, dot_vadd_left, dot_vadd_left,
        dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left,
        hbc_b, hbc_c, f_mul_zero, f_mul_zero, f_add_zero, f_zero_add] at h
    exact h
  have e_cd : c1 * dot na ucd + (-c2) * dot nb ucd = 0 := by
    have h := congrArg (fun v => dot v ucd) hcr
    rw [dot_vzero_left, dot_vadd_left, dot_vadd_left, dot_vadd_left,
        dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left,
        hcd_c, hcd_d, f_mul_zero, f_mul_zero, f_zero_add, f_add_zero] at h
    exact h
  have e_cd' : c2 * dot nb ucd + (-c1) * dot na ucd = 0 := by
    have h := congrArg (fun z => -z) e_cd
    rw [f_neg_add, f_neg_zero, ← f_neg_mul, ← f_neg_mul, f_neg_neg, f_add_comm] at h
    exact h
  rcases f_lt_total (0 : K) c4 with hc4_pos | hc4_zero | hc4_neg
  · have hc3_pos : (0 : K) < c3 := same_sign_pos c3 c4 _ _ hab_c hab_d e_ab hc4_pos
    have hc1_pos : (0 : K) < c1 := same_sign_pos c1 c4 _ _ hbc_a hbc_d e_bc hc4_pos
    have hc2_pos : (0 : K) < c2 := same_sign_pos c2 c1 _ _ hcd_b hcd_a e_cd' hc1_pos
    exact ⟨c1, c2, c3, c4, hc1_pos, hc2_pos, hc3_pos, hc4_pos, hcr⟩
  · exact False.elim (hdet hc4_zero.symm)
  · have hc3_neg : c3 < 0 := same_sign_neg c3 c4 _ _ hab_c hab_d e_ab hc4_neg
    have hc1_neg : c1 < 0 := same_sign_neg c1 c4 _ _ hbc_a hbc_d e_bc hc4_neg
    have hc2_neg : c2 < 0 := same_sign_neg c2 c1 _ _ hcd_b hcd_a e_cd' hc1_neg
    refine ⟨-c1, -c2, -c3, -c4,
            f_neg_pos_of_neg hc1_neg, f_neg_pos_of_neg hc2_neg,
            f_neg_pos_of_neg hc3_neg, f_neg_pos_of_neg hc4_neg, ?_⟩
    have hneg_cr := congrArg vneg hcr
    have hvneg_add : ∀ u v : Vec3 K, vneg (vadd u v) = vadd (vneg u) (vneg v) := by
      intro u v; unfold vneg vadd; rw [f_neg_add, f_neg_add, f_neg_add]
    have hvneg_smul : ∀ c : K, ∀ v : Vec3 K, vneg (smul c v) = smul (-c) v := by
      intro c v; unfold vneg smul; rw [f_neg_mul, f_neg_mul, f_neg_mul]
    have hvneg_zero : vneg (vzero : Vec3 K) = vzero := by
      unfold vneg vzero; rw [f_neg_zero]
    rw [hvneg_add, hvneg_add, hvneg_add, hvneg_smul, hvneg_smul, hvneg_smul, hvneg_smul,
        hvneg_zero] at hneg_cr
    exact hneg_cr

/-- Conical hull decomposition at a degree-3 vertex. -/
theorem deg3_normal_cone {na nb nc uab ubc uca u : Vec3 K}
    (hab_a : dot na uab = 0) (hab_b : dot nb uab = 0) (hab_c : dot nc uab < 0)
    (hbc_b : dot nb ubc = 0) (hbc_c : dot nc ubc = 0) (hbc_a : dot na ubc < 0)
    (hca_c : dot nc uca = 0) (hca_a : dot na uca = 0) (hca_b : dot nb uca < 0)
    (hu_ab : dot u uab ≤ 0) (hu_bc : dot u ubc ≤ 0) (hu_ca : dot u uca ≤ 0) :
    ∃ ca cb cc : K, (0 : K) ≤ ca ∧ (0 : K) ≤ cb ∧ (0 : K) ≤ cc ∧
      u = vadd (vadd (smul ca na) (smul cb nb)) (smul cc nc) := by
  have hdet := deg3_det_ne_zero hab_a hab_b hab_c hbc_a hca_a hca_b
  rcases vec3_basis_expand hdet u with ⟨ca, cb, cc, hu⟩
  have hca : (0 : K) ≤ ca := by
    have h1 : dot u ubc = ca * dot na ubc := by
      rw [hu, dot_vadd_left, dot_vadd_left, dot_smul_left, dot_smul_left, dot_smul_left,
          hbc_b, hbc_c, f_mul_zero, f_mul_zero, f_add_zero, f_add_zero]
    rw [h1] at hu_bc
    exact f_nonneg_of_mul_nonpos_of_neg hbc_a hu_bc
  have hcb : (0 : K) ≤ cb := by
    have h1 : dot u uca = cb * dot nb uca := by
      rw [hu, dot_vadd_left, dot_vadd_left, dot_smul_left, dot_smul_left, dot_smul_left,
          hca_a, hca_c, f_mul_zero, f_mul_zero, f_zero_add, f_add_zero]
    rw [h1] at hu_ca
    exact f_nonneg_of_mul_nonpos_of_neg hca_b hu_ca
  have hcc : (0 : K) ≤ cc := by
    have h1 : dot u uab = cc * dot nc uab := by
      rw [hu, dot_vadd_left, dot_vadd_left, dot_smul_left, dot_smul_left, dot_smul_left,
          hab_a, hab_b, f_mul_zero, f_mul_zero, f_zero_add, f_zero_add]
    rw [h1] at hu_ab
    exact f_nonneg_of_mul_nonpos_of_neg hab_c hu_ab
  exact ⟨ca, cb, cc, hca, hcb, hcc, hu⟩

/-- Conical hull decomposition at a degree-4 vertex. -/
theorem deg4_normal_cone {na nb nc nd uab ubc ucd uda u : Vec3 K}
    (hab_a : dot na uab = 0) (hab_b : dot nb uab = 0) (hab_c : dot nc uab < 0) (hab_d : dot nd uab < 0)
    (hbc_b : dot nb ubc = 0) (hbc_c : dot nc ubc = 0) (hbc_d : dot nd ubc < 0) (hbc_a : dot na ubc < 0)
    (hcd_c : dot nc ucd = 0) (hcd_d : dot nd ucd = 0) (hcd_a : dot na ucd < 0) (hcd_b : dot nb ucd < 0)
    (hda_d : dot nd uda = 0) (hda_a : dot na uda = 0) (hda_b : dot nb uda < 0) (hda_c : dot nc uda < 0)
    (hu_ab : dot u uab ≤ 0) (hu_bc : dot u ubc ≤ 0) (hu_cd : dot u ucd ≤ 0) (hu_da : dot u uda ≤ 0) :
    ∃ ca cb cc cd : K, (0 : K) ≤ ca ∧ (0 : K) ≤ cb ∧ (0 : K) ≤ cc ∧ (0 : K) ≤ cd ∧
      u = vadd (vadd (smul ca na) (smul cb nb)) (vadd (smul cc nc) (smul cd nd)) := by
  rcases deg4_alternating_relation hab_a hab_b hab_c hab_d hbc_b hbc_c hbc_d hbc_a
    hcd_c hcd_d hcd_a hcd_b hda_a hda_b
    with ⟨hdet, pa, pb, pc, pd, hpa, hpb, hpc, hpd, hrel⟩
  rcases vec3_basis_expand hdet u with ⟨ca, cb, cc, hu⟩
  rcases f_le_total (0 : K) cb with hcb_ge | hcb_le
  · have hca : (0 : K) ≤ ca := by
      have h1 : dot u ubc = ca * dot na ubc := by
        rw [hu, dot_vadd_left, dot_vadd_left, dot_smul_left, dot_smul_left, dot_smul_left,
            hbc_b, hbc_c, f_mul_zero, f_mul_zero, f_add_zero, f_add_zero]
      rw [h1] at hu_bc
      exact f_nonneg_of_mul_nonpos_of_neg hbc_a hu_bc
    have hcc : (0 : K) ≤ cc := by
      have h1 : dot u uab = cc * dot nc uab := by
        rw [hu, dot_vadd_left, dot_vadd_left, dot_smul_left, dot_smul_left, dot_smul_left,
            hab_a, hab_b, f_mul_zero, f_mul_zero, f_zero_add, f_zero_add]
      rw [h1] at hu_ab
      exact f_nonneg_of_mul_nonpos_of_neg hab_c hu_ab
    refine ⟨ca, cb, cc, 0, hca, hcb_ge, hcc, f_le_refl 0, ?_⟩
    rw [hu]
    unfold vadd smul
    rw [f_zero_mul, f_zero_mul, f_zero_mul, f_add_zero, f_add_zero, f_add_zero]
  · let t := cb / pb
    let ca' := ca + t * pa
    let cc' := cc + t * pc
    let cd' := -(t * pd)
    have hcd' : (0 : K) ≤ cd' := by
      have h1 : (0 : K) ≤ -cb := by
        cases hcb_le with
        | inl hlt => exact Or.inl (f_neg_pos_of_neg hlt)
        | inr heq => rw [heq, f_neg_zero]; exact f_le_refl 0
      have h2 : cd' = ((-cb) * F.inv pb) * pd := by
        show -((cb * F.inv pb) * pd) = ((-cb) * F.inv pb) * pd
        rw [f_neg_mul, f_neg_mul]
      rw [h2]
      exact f_mul_nonneg (f_mul_nonneg h1 (Or.inl (f_inv_pos hpb))) (Or.inl hpd)
    have hu' : u = vadd (vadd (smul ca' na) (smul 0 nb)) (vadd (smul cc' nc) (smul cd' nd)) := by
      have hpb_ne : pb ≠ 0 := f_ne_zero_of_pos hpb
      have hcoord : ∀ ux ax bx cx dx : K,
          ux = ((ca * ax) + (cb * bx)) + (cc * cx) →
          ((pa * ax) + ((-pb) * bx)) + ((pc * cx) + ((-pd) * dx)) = 0 →
          ux = ((ca' * ax) + (0 * bx)) + ((cc' * cx) + (cd' * dx)) := by
        intro ux ax bx cx dx hux hzero
        have htz : t * (((pa * ax) + ((-pb) * bx)) + ((pc * cx) + ((-pd) * dx))) = 0 := by
          rw [hzero, f_mul_zero]
        have htpb : t * (-pb) = -cb := by
          show (cb * F.inv pb) * (-pb) = -cb
          rw [f_mul_neg, f_mul_assoc, f_inv_mul_cancel hpb_ne, f_mul_one]
        have hstep : (((t * pa) * ax) + ((-cb) * bx)) + (((t * pc) * cx) + (cd' * dx)) = 0 := by
          rw [f_left_distrib, f_left_distrib, f_left_distrib] at htz
          rw [← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc] at htz
          rw [htpb, f_mul_neg] at htz
          exact htz
        have hadd : ux + 0 = (((ca * ax) + (cb * bx)) + (cc * cx)) +
            ((((t * pa) * ax) + ((-cb) * bx)) + (((t * pc) * cx) + (cd' * dx))) := by
          rw [hux, hstep]
        rw [f_add_zero] at hadd
        rw [hadd]
        show (((ca * ax) + (cb * bx)) + (cc * cx)) +
             ((((t * pa) * ax) + ((-cb) * bx)) + (((t * pc) * cx) + (cd' * dx)))
           = (((ca + (t * pa)) * ax) + (0 * bx)) + (((cc + (t * pc)) * cx) + (cd' * dx))
        rw [f_right_distrib, f_right_distrib, f_zero_mul, f_add_zero]
        rw [f_add_comm_four ((ca * ax) + (cb * bx)) (cc * cx)
                            (((t * pa) * ax) + ((-cb) * bx)) (((t * pc) * cx) + (cd' * dx))]
        rw [f_add_comm_four (ca * ax) (cb * bx) ((t * pa) * ax) ((-cb) * bx)]
        rw [f_neg_mul, f_add_right_neg, f_add_zero, ← f_add_assoc (cc * cx)]
      have hux := congrArg Vec3.x hu
      have huy := congrArg Vec3.y hu
      have huz := congrArg Vec3.z hu
      have hrx := congrArg Vec3.x hrel
      have hry := congrArg Vec3.y hrel
      have hrz := congrArg Vec3.z hrel
      unfold vadd smul at hux huy huz
      unfold vadd smul vzero at hrx hry hrz
      unfold vadd smul
      cases u with | mk ux uy uz =>
        congr 1
        · exact hcoord ux na.x nb.x nc.x nd.x hux hrx
        · exact hcoord uy na.y nb.y nc.y nd.y huy hry
        · exact hcoord uz na.z nb.z nc.z nd.z huz hrz
    have hca' : (0 : K) ≤ ca' := by
      have h1 : dot u ucd = ca' * dot na ucd := by
        rw [hu', dot_vadd_left, dot_vadd_left, dot_vadd_left,
            dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left,
            f_zero_mul, hcd_c, hcd_d, f_mul_zero, f_mul_zero, f_add_zero, f_zero_add, f_add_zero]
      rw [h1] at hu_cd
      exact f_nonneg_of_mul_nonpos_of_neg hcd_a hu_cd
    have hcc' : (0 : K) ≤ cc' := by
      have h1 : dot u uda = cc' * dot nc uda := by
        rw [hu', dot_vadd_left, dot_vadd_left, dot_vadd_left,
            dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left,
            f_zero_mul, hda_a, hda_d, f_mul_zero, f_mul_zero, f_zero_add, f_zero_add, f_add_zero]
      rw [h1] at hu_da
      exact f_nonneg_of_mul_nonpos_of_neg hda_c hu_da
    exact ⟨ca', 0, cc', cd', hca', f_le_refl 0, hcc', hcd', hu'⟩

end VertexLemmas

/-! ## Section 4: Sign-Nonsingular 5x5 Core & Finite-Dimensional Spanning -/

section LinearAlgebra
variable {K : Type} [F : OrderedField K]

/-- Core Sign-Nonsingularity Theorem for FFS3:
    If h satisfies the 5 degree-4 vertex equations of FFS3 with strictly positive
    alternating coefficients, and vanishes on F3, F7, F8, F9, then h = 0 on F1, F2, F4, F5, F6. -/
theorem ffs3_height_kernel_injective
    {p31 p12 p14 p62 p66 p96 p95 p85 p84 : K}
    (hp31 : (0 : K) < p31) (hp12 : (0 : K) < p12) (hp14 : (0 : K) < p14)
    (hp62 : (0 : K) < p62) (hp66 : (0 : K) < p66) (hp96 : (0 : K) < p96)
    (hp95 : (0 : K) < p95) (hp85 : (0 : K) < p85) (hp84 : (0 : K) < p84)
    {h1 h2 h4 h5 h6 : K}
    (eq_v3 : p31 * h1 = 0)
    (eq_v1 : p12 * h2 + p14 * h4 = 0)
    (eq_v6 : p62 * h2 + p66 * h6 = 0)
    (eq_v9 : p96 * h6 + p95 * h5 = 0)
    (eq_v8 : p85 * h5 - p84 * h4 = 0) :
    h1 = 0 ∧ h2 = 0 ∧ h4 = 0 ∧ h5 = 0 ∧ h6 = 0 := by
  have hh1 : h1 = 0 := (f_mul_eq_zero eq_v3).resolve_left (f_ne_zero_of_pos hp31)
  have hh6 : h6 = (-(p62 / p66)) * h2 := by
    have h0 : p66 * h6 = -(p62 * h2) := (f_neg_eq_of_add_eq_zero eq_v6).symm
    have h1' := congrArg (fun x => F.inv p66 * x) h0
    rw [← f_mul_assoc, f_inv_mul_cancel (f_ne_zero_of_pos hp66), f_one_mul,
        f_mul_neg, ← f_mul_assoc, f_mul_comm (F.inv p66) p62, ← f_neg_mul] at h1'
    exact h1'
  have hh5 : h5 = ((p96 / p95) * (p62 / p66)) * h2 := by
    have h0 : p95 * h5 = -(p96 * h6) := (f_neg_eq_of_add_eq_zero eq_v9).symm
    rw [hh6, f_neg_mul, f_mul_neg, f_neg_neg] at h0
    have h1' := congrArg (fun x => F.inv p95 * x) h0
    rw [← f_mul_assoc, f_inv_mul_cancel (f_ne_zero_of_pos hp95), f_one_mul] at h1'
    rw [h1', ← f_mul_assoc, ← f_mul_assoc, f_mul_comm (F.inv p95) p96]
    rfl
  have hh4 : h4 = ((p85 / p84) * ((p96 / p95) * (p62 / p66))) * h2 := by
    have h0 : p84 * h4 = p85 * h5 := (f_sub_eq_zero eq_v8).symm
    rw [hh5] at h0
    have h1' := congrArg (fun x => F.inv p84 * x) h0
    rw [← f_mul_assoc, f_inv_mul_cancel (f_ne_zero_of_pos hp84), f_one_mul] at h1'
    rw [h1', ← f_mul_assoc, ← f_mul_assoc, f_mul_comm (F.inv p84) p85]
    rfl
  let coeff := p14 * ((p85 / p84) * ((p96 / p95) * (p62 / p66)))
  have hcoeff_pos : (0 : K) < coeff :=
    f_mul_pos hp14
      (f_mul_pos (f_mul_pos hp85 (f_inv_pos hp84))
        (f_mul_pos (f_mul_pos hp96 (f_inv_pos hp95))
                   (f_mul_pos hp62 (f_inv_pos hp66))))
  have heq2 : (p12 + coeff) * h2 = 0 := by
    rw [f_right_distrib]
    have htmp : coeff * h2 = p14 * h4 := by
      rw [hh4]; exact f_mul_assoc _ _ _
    rw [htmp]
    exact eq_v1
  have hh2 : h2 = 0 := f_zero_of_sum_two_pos_mul hp12 hcoeff_pos heq2
  rw [hh2, f_mul_zero] at hh6 hh5 hh4
  exact ⟨hh1, hh2, hh4, hh5, hh6⟩

def finSum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change finSum k (fun _ => (0 : K)) + (0 : K) = 0
    rw [ih, f_zero_add]

theorem finSum_add (n : Nat) (f g : Fin n → K) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero =>
    change (0 : K) = 0 + 0
    rw [f_zero_add]
  | succ k ih =>
    change finSum k (fun i => f i.castSucc + g i.castSucc) + (f (Fin.last k) + g (Fin.last k)) =
           (finSum k (fun i => f i.castSucc) + f (Fin.last k)) +
           (finSum k (fun i => g i.castSucc) + g (Fin.last k))
    rw [ih]
    exact f_add_comm_four _ _ _ _

theorem finSum_smul (n : Nat) (c : K) (f : Fin n → K) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero =>
    change (0 : K) = c * 0
    rw [f_mul_zero]
  | succ k ih =>
    change finSum k (fun i => c * f i.castSucc) + c * f (Fin.last k) =
           c * (finSum k (fun i => f i.castSucc) + f (Fin.last k))
    rw [ih, f_left_distrib]

theorem finSum_neg (n : Nat) (f : Fin n → K) :
    -(finSum n f) = finSum n (fun i => -(f i)) := by
  induction n with
  | zero => exact f_neg_zero
  | succ k ih =>
    change -(finSum k (fun i => f i.castSucc) + f (Fin.last k)) =
           finSum k (fun i => -(f i.castSucc)) + (-(f (Fin.last k)))
    rw [f_neg_add, ih]

theorem lin_indep_spans : ∀ (n : Nat) (v : Fin n → Fin n → K),
    (∀ c : Fin n → K, (∀ j : Fin n, finSum n (fun i => c i * v i j) = 0) → ∀ i, c i = 0) →
    ∀ target : Fin n → K, ∃ c : Fin n → K, ∀ j : Fin n, finSum n (fun i => c i * v i j) = target j
  | 0, _, _, _ => ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  | n + 1, v, hind, target => by
    have hex : ∃ k : Fin (n + 1), v k (Fin.last n) ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      have hall0 : ∀ i : Fin (n + 1), v i (Fin.last n) = 0 := by
        intro i
        apply Classical.byContradiction
        intro hne
        exact hno ⟨i, hne⟩
      let v' : Fin n → Fin n → K := fun i j => v i.castSucc j.castSucc
      cases Classical.em (∀ c : Fin n → K, (∀ j : Fin n, finSum n (fun i => c i * v' i j) = 0) → ∀ i, c i = 0) with
      | inr hdep =>
        have hex_c : ∃ c : Fin n → K, (∀ j : Fin n, finSum n (fun i => c i * v' i j) = 0) ∧ ∃ i, c i ≠ 0 := by
          apply Classical.byContradiction
          intro hnot
          apply hdep
          intro c hc i
          apply Classical.byContradiction
          intro hci
          exact hnot ⟨c, hc, i, hci⟩
        rcases hex_c with ⟨c, hc, i0, hi0⟩
        let cExt : Fin (n + 1) → K := Fin.lastCases 0 c
        have hcExt : ∀ j : Fin (n + 1), finSum (n + 1) (fun i => cExt i * v i j) = 0 := by
          intro j
          change finSum n (fun i => cExt i.castSucc * v i.castSucc j) + cExt (Fin.last n) * v (Fin.last n) j = 0
          have hlast : cExt (Fin.last n) = 0 := Fin.lastCases_last
          rw [hlast, f_zero_mul, f_add_zero]
          have hcast : ∀ i : Fin n, cExt i.castSucc = c i := fun i => Fin.lastCases_castSucc i
          refine Fin.lastCases ?_ ?_ j
          · have hfn : (fun i : Fin n => cExt i.castSucc * v i.castSucc (Fin.last n)) = (fun _ => 0) := by
              funext i; rw [hall0, f_mul_zero]
            rw [hfn, finSum_zero]
          · intro j'
            have hfn : (fun i : Fin n => cExt i.castSucc * v i.castSucc j'.castSucc) = (fun i => c i * v' i j') := by
              funext i; rw [hcast]
            rw [hfn]; exact hc j'
        have hall_c0 : cExt i0.castSucc = 0 := hind cExt hcExt i0.castSucc
        have hci0 : cExt i0.castSucc = c i0 := Fin.lastCases_castSucc i0
        rw [hci0] at hall_c0
        exact hi0 hall_c0
      | inl hind' =>
        rcases lin_indep_spans n v' hind' (fun j => v (Fin.last n) j.castSucc) with ⟨c, hc⟩
        let cExt : Fin (n + 1) → K := Fin.lastCases (-(1 : K)) c
        have hcExt : ∀ j : Fin (n + 1), finSum (n + 1) (fun i => cExt i * v i j) = 0 := by
          intro j
          change finSum n (fun i => cExt i.castSucc * v i.castSucc j) + cExt (Fin.last n) * v (Fin.last n) j = 0
          have hlast : cExt (Fin.last n) = -(1 : K) := Fin.lastCases_last
          have hcast : ∀ i : Fin n, cExt i.castSucc = c i := fun i => Fin.lastCases_castSucc i
          rw [hlast]
          refine Fin.lastCases ?_ ?_ j
          · rw [hall0, f_mul_zero, f_add_zero]
            have hfn : (fun i : Fin n => cExt i.castSucc * v i.castSucc (Fin.last n)) = (fun _ => 0) := by
              funext i; rw [hall0, f_mul_zero]
            rw [hfn, finSum_zero]
          · intro j'
            have hfn : (fun i : Fin n => cExt i.castSucc * v i.castSucc j'.castSucc) = (fun i => c i * v' i j') := by
              funext i; rw [hcast]
            rw [hfn, hc j', f_neg_mul, f_one_mul, f_add_right_neg]
        have hlast0 : cExt (Fin.last n) = 0 := hind cExt hcExt (Fin.last n)
        have hlast1 : cExt (Fin.last n) = -(1 : K) := Fin.lastCases_last
        rw [hlast1] at hlast0
        exact f_ne_zero_of_neg (f_neg_neg_of_pos f_one_pos) hlast0
    rcases hex with ⟨k, hk⟩
    let sw : Fin (n + 1) → Fin (n + 1) := fun i =>
      if i = k then Fin.last n else if i = Fin.last n then k else i
    have sw_inv : ∀ i, sw (sw i) = i := by
      intro i
      dsimp only [sw]
      cases Classical.em (i = k) with
      | inl h1 =>
        simp only [h1, ite_true]
        cases Classical.em (Fin.last n = k) with
        | inl h2 => simp only [h2, ite_true]
        | inr h2 => simp only [h2, ite_false]
      | inr h1 =>
        simp only [h1, ite_false]
        cases Classical.em (i = Fin.last n) with
        | inl h2 => simp only [h2, ite_true]
        | inr h2 => simp only [h1, h2, ite_false]
    have finSum_sw : ∀ f : Fin (n + 1) → K, finSum (n + 1) (fun i => f (sw i)) = finSum (n + 1) f := by
      intro f
      have hreplace : ∀ (m : Nat) (g : Fin m → K) (p : Fin m) (a b : K),
          finSum m (fun i => if i = p then a else g i) + b =
          finSum m (fun i => if i = p then b else g i) + a := by
        intro m g p a b
        induction m with
        | zero => exact Fin.elim0 p
        | succ m ih =>
          refine Fin.lastCases ?_ ?_ p
          · change (finSum m (fun i => if i.castSucc = Fin.last m then a else g i.castSucc) +
                    (if Fin.last m = Fin.last m then a else g (Fin.last m))) + b =
                   (finSum m (fun i => if i.castSucc = Fin.last m then b else g i.castSucc) +
                    (if Fin.last m = Fin.last m then b else g (Fin.last m))) + a
            have heq : ∀ c : K, (fun i : Fin m => if i.castSucc = Fin.last m then c else g i.castSucc) =
                (fun i => g i.castSucc) := by
              intro c; funext i
              have hne : i.castSucc ≠ Fin.last m := Fin.ne_of_lt i.isLt
              simp only [hne, ite_false]
            rw [heq a, heq b]
            simp only [ite_true]
            rw [f_add_assoc, f_add_comm a b, ← f_add_assoc]
          · intro p'
            change (finSum m (fun i => if i.castSucc = p'.castSucc then a else g i.castSucc) +
                    (if Fin.last m = p'.castSucc then a else g (Fin.last m))) + b =
                   (finSum m (fun i => if i.castSucc = p'.castSucc then b else g i.castSucc) +
                    (if Fin.last m = p'.castSucc then b else g (Fin.last m))) + a
            have hne_last : Fin.last m ≠ p'.castSucc := (Fin.ne_of_lt p'.isLt).symm
            simp only [hne_last, ite_false]
            have hcast : ∀ c : K, (fun i : Fin m => if i.castSucc = p'.castSucc then c else g i.castSucc) =
                (fun i => if i = p' then c else g i.castSucc) := by
              intro c; funext i
              cases Classical.em (i = p') with
              | inl h => simp only [h, ite_true]
              | inr h =>
                have h' : i.castSucc ≠ p'.castSucc := fun hc => h (Fin.castSucc_inj.mp hc)
                simp only [h, h', ite_false]
            rw [hcast a, hcast b]
            have hi := ih (fun i => g i.castSucc) p'
            calc (finSum m (fun i => if i = p' then a else g i.castSucc) + g (Fin.last m)) + b
                = (finSum m (fun i => if i = p' then a else g i.castSucc) + b) + g (Fin.last m) := by
                    rw [f_add_assoc, f_add_comm (g (Fin.last m)) b, ← f_add_assoc]
              _ = (finSum m (fun i => if i = p' then b else g i.castSucc) + a) + g (Fin.last m) := by rw [hi]
              _ = (finSum m (fun i => if i = p' then b else g i.castSucc) + g (Fin.last m)) + a := by
                    rw [f_add_assoc, f_add_comm a (g (Fin.last m)), ← f_add_assoc]
      cases Classical.em (k = Fin.last n) with
      | inl hkl =>
        have hsw_id : ∀ i, sw i = i := by
          intro i; dsimp only [sw]; rw [hkl]
          cases Classical.em (i = Fin.last n) with
          | inl h => simp only [h, ite_true]
          | inr h => simp only [h, ite_false]
        have hfn : (fun i => f (sw i)) = f := by funext i; rw [hsw_id]
        rw [hfn]
      | inr hkl =>
        have hklt : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun h => hkl (Fin.ext h))
        let k' : Fin n := ⟨k.val, hklt⟩
        have hkeq : k'.castSucc = k := Fin.ext rfl
        change finSum n (fun i => f (sw i.castSucc)) + f (sw (Fin.last n)) =
               finSum n (fun i => f i.castSucc) + f (Fin.last n)
        have hsw_last : sw (Fin.last n) = k := by
          dsimp only [sw]; simp only [Ne.symm hkl, ite_false, ite_true]
        rw [hsw_last]
        have h1 : (fun i : Fin n => f (sw i.castSucc)) =
                  (fun i : Fin n => if i = k' then f (Fin.last n) else f i.castSucc) := by
          funext i
          dsimp only [sw]
          have hne_last : i.castSucc ≠ Fin.last n := Fin.ne_of_lt i.isLt
          cases Classical.em (i = k') with
          | inl hik => simp only [hik, hkeq, ite_true]
          | inr hik =>
            have hik' : i.castSucc ≠ k := fun h => hik (Fin.castSucc_inj.mp (h.trans hkeq.symm))
            simp only [hik, hik', hne_last, ite_false]
        have h2 : (fun i : Fin n => f i.castSucc) =
                  (fun i : Fin n => if i = k' then f k else f i.castSucc) := by
          funext i
          cases Classical.em (i = k') with
          | inl hik => simp only [hik, ite_true, hkeq]
          | inr hik => simp only [hik, ite_false]
        rw [h1]
        have hr := hreplace n (fun i => f i.castSucc) k' (f (Fin.last n)) (f k)
        rw [← h2] at hr
        exact hr
    let w : Fin (n + 1) → Fin (n + 1) → K := fun i j => v (sw i) j
    have hw_last : w (Fin.last n) (Fin.last n) ≠ 0 := by
      dsimp only [w, sw]
      cases Classical.em (Fin.last n = k) with
      | inl h => simp only [h, ite_true]; rw [← h]; exact (by rw [← h] at hk; exact hk)
      | inr h => simp only [h, ite_false, ite_true]; exact hk
    have hwind : ∀ c : Fin (n + 1) → K,
        (∀ j, finSum (n + 1) (fun i => c i * w i j) = 0) → ∀ i, c i = 0 := by
      intro c hc i
      have hc' : ∀ j, finSum (n + 1) (fun l => c (sw l) * v l j) = 0 := by
        intro j
        have h0 := hc j
        rw [← finSum_sw (fun l => c (sw l) * v l j)]
        have hfn : (fun i => c (sw (sw i)) * v (sw i) j) = (fun i => c i * w i j) := by
          funext i; rw [sw_inv]
        rw [hfn]; exact h0
      have h0 := hind (fun l => c (sw l)) hc' (sw i)
      rw [sw_inv] at h0; exact h0
    let p := w (Fin.last n) (Fin.last n)
    let r : Fin n → K := fun i => w i.castSucc (Fin.last n) / p
    let w' : Fin n → Fin n → K := fun i j =>
      w i.castSucc j.castSucc - r i * w (Fin.last n) j.castSucc
    have hwind' : ∀ c : Fin n → K,
        (∀ j : Fin n, finSum n (fun i => c i * w' i j) = 0) → ∀ i, c i = 0 := by
      intro c hc
      let cLast := -(finSum n (fun i => c i * r i))
      let cFull : Fin (n + 1) → K := Fin.lastCases cLast c
      have hcFull : ∀ j : Fin (n + 1), finSum (n + 1) (fun i => cFull i * w i j) = 0 := by
        intro j
        change finSum n (fun i => cFull i.castSucc * w i.castSucc j) + cFull (Fin.last n) * w (Fin.last n) j = 0
        have hlast : cFull (Fin.last n) = cLast := Fin.lastCases_last
        have hcast : ∀ i : Fin n, cFull i.castSucc = c i := fun i => Fin.lastCases_castSucc i
        rw [hlast]
        refine Fin.lastCases ?_ ?_ j
        · have h1 : finSum n (fun i => cFull i.castSucc * w i.castSucc (Fin.last n)) =
                    finSum n (fun i => c i * r i) * p := by
            rw [f_mul_comm, ← finSum_smul]
            congr 1; funext i; rw [hcast]
            show c i * w i.castSucc (Fin.last n) = p * (c i * (w i.castSucc (Fin.last n) * F.inv p))
            rw [f_mul_comm p, f_mul_assoc, f_mul_assoc, f_inv_mul_cancel hw_last, f_mul_one]
          rw [h1]
          show finSum n (fun i => c i * r i) * p + (-(finSum n (fun i => c i * r i))) * p = 0
          rw [f_neg_mul, f_add_right_neg]
        · intro j'
          have h1 : finSum n (fun i => cFull i.castSucc * w i.castSucc j'.castSucc) +
                    cLast * w (Fin.last n) j'.castSucc =
                    finSum n (fun i => c i * w' i j') := by
            have h2 : cLast * w (Fin.last n) j'.castSucc =
                      finSum n (fun i => -(c i * (r i * w (Fin.last n) j'.castSucc))) := by
              show (-(finSum n (fun i => c i * r i))) * w (Fin.last n) j'.castSucc = _
              rw [f_neg_mul, f_mul_comm, ← finSum_smul, finSum_neg]
              congr 1; funext i
              rw [f_mul_comm (w (Fin.last n) j'.castSucc), f_mul_assoc]
            rw [h2, ← finSum_add]
            congr 1; funext i; rw [hcast]
            show c i * w i.castSucc j'.castSucc + (-(c i * (r i * w (Fin.last n) j'.castSucc))) =
                 c i * (w i.castSucc j'.castSucc - r i * w (Fin.last n) j'.castSucc)
            rw [f_sub_distrib, f_sub_eq_add_neg]
          rw [h1]; exact hc j'
      intro i
      have h0 : cFull i.castSucc = 0 := hwind cFull hcFull i.castSucc
      have hci : cFull i.castSucc = c i := Fin.lastCases_castSucc i
      rw [hci] at h0; exact h0
    let tLast := target (Fin.last n) / p
    let target' : Fin n → K := fun j => target j.castSucc - tLast * w (Fin.last n) j.castSucc
    rcases lin_indep_spans n w' hwind' target' with ⟨c, hc⟩
    let dLast := tLast - finSum n (fun i => c i * r i)
    let dFull : Fin (n + 1) → K := Fin.lastCases dLast c
    refine ⟨fun i => dFull (sw i), ?_⟩
    intro j
    rw [← finSum_sw (fun i => dFull (sw i) * v i j)]
    have hfn : (fun i => dFull (sw (sw i)) * v (sw i) j) = (fun i => dFull i * w i j) := by
      funext i; rw [sw_inv]
    rw [hfn]
    change finSum n (fun i => dFull i.castSucc * w i.castSucc j) + dFull (Fin.last n) * w (Fin.last n) j = target j
    have hlast : dFull (Fin.last n) = dLast := Fin.lastCases_last
    have hcast : ∀ i : Fin n, dFull i.castSucc = c i := fun i => Fin.lastCases_castSucc i
    rw [hlast]
    refine Fin.lastCases ?_ ?_ j
    · have h1 : finSum n (fun i => dFull i.castSucc * w i.castSucc (Fin.last n)) =
                finSum n (fun i => c i * r i) * p := by
        rw [f_mul_comm, ← finSum_smul]
        congr 1; funext i; rw [hcast]
        show c i * w i.castSucc (Fin.last n) = p * (c i * (w i.castSucc (Fin.last n) * F.inv p))
        rw [f_mul_comm p, f_mul_assoc, f_mul_assoc, f_inv_mul_cancel hw_last, f_mul_one]
      rw [h1]
      show finSum n (fun i => c i * r i) * p + (tLast - finSum n (fun i => c i * r i)) * p = target (Fin.last n)
      rw [f_sub_eq_add_neg, f_right_distrib, f_neg_mul, f_add_comm (tLast * p), ← f_add_assoc,
          f_add_right_neg, f_zero_add]
      show (target (Fin.last n) * F.inv p) * p = target (Fin.last n)
      rw [f_mul_assoc, f_inv_mul_cancel hw_last, f_mul_one]
    · intro j'
      have h1 : finSum n (fun i => dFull i.castSucc * w i.castSucc j'.castSucc) +
                (-(finSum n (fun i => c i * r i))) * w (Fin.last n) j'.castSucc =
                finSum n (fun i => c i * w' i j') := by
        have h2 : (-(finSum n (fun i => c i * r i))) * w (Fin.last n) j'.castSucc =
                  finSum n (fun i => -(c i * (r i * w (Fin.last n) j'.castSucc))) := by
          rw [f_neg_mul, f_mul_comm, ← finSum_smul, finSum_neg]
          congr 1; funext i
          rw [f_mul_comm (w (Fin.last n) j'.castSucc), f_mul_assoc]
        rw [h2, ← finSum_add]
        congr 1; funext i; rw [hcast]
        show c i * w i.castSucc j'.castSucc + (-(c i * (r i * w (Fin.last n) j'.castSucc))) =
             c i * (w i.castSucc j'.castSucc - r i * w (Fin.last n) j'.castSucc)
        rw [f_sub_distrib, f_sub_eq_add_neg]
      show finSum n (fun i => dFull i.castSucc * w i.castSucc j'.castSucc) +
           (tLast - finSum n (fun i => c i * r i)) * w (Fin.last n) j'.castSucc = target j'.castSucc
      rw [f_sub_eq_add_neg, f_right_distrib, f_add_comm (tLast * _), ← f_add_assoc, h1, hc j']
      show (target j'.castSucc + (-(tLast * w (Fin.last n) j'.castSucc))) +
           tLast * w (Fin.last n) j'.castSucc = target j'.castSucc
      rw [f_add_assoc, f_add_left_neg, f_add_zero]

end LinearAlgebra

/-! ## Section 5: Geometric Realizations of FFS3 and Minkowski Indecomposability -/

/-- Exact vertex-facet incidence table of the 16-edge 3-polytope FFS3
    (Figure 1 of Bui, Lindstrom, Roshchina, VADU 2018 Open Problem Session).
    Vertices (0-indexed): 0=v1, 1=v2, 2=v3, 3=v4, 4=v5, 5=v6, 6=v7, 7=v8, 8=v9.
    Facets   (0-indexed): 0=F1, 1=F2, 2=F3, 3=F4, 4=F5, 5=F6, 6=F7, 7=F8, 8=F9. -/
def ffs3Incident (f j : Fin 9) : Bool :=
  match f.val, j.val with
  -- F1 (outer quad): v1, v2, v3, v4
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 => true
  -- F2 (top-right triangle): v1, v2, v6
  | 1, 0 | 1, 1 | 1, 5 => true
  -- F3 (top-inner quad): v1, v6, v9, v5
  | 2, 0 | 2, 5 | 2, 8 | 2, 4 => true
  -- F4 (left quad): v1, v5, v8, v4
  | 3, 0 | 3, 4 | 3, 7 | 3, 3 => true
  -- F5 (inner-left triangle): v5, v9, v8
  | 4, 4 | 4, 8 | 4, 7 => true
  -- F6 (inner-right triangle): v6, v7, v9
  | 5, 5 | 5, 6 | 5, 8 => true
  -- F7 (right quad): v2, v3, v7, v6
  | 6, 1 | 6, 2 | 6, 6 | 6, 5 => true
  -- F8 (bottom-inner quad): v8, v9, v7, v3
  | 7, 7 | 7, 8 | 7, 6 | 7, 2 => true
  -- F9 (bottom-left triangle): v4, v8, v3
  | 8, 3 | 8, 7 | 8, 2 => true
  | _, _ => false

/-- A geometric realization of the combinatorial 3-polytope FFS3 over an ordered field K. -/
structure FFS3Realization (K : Type) [OrderedField K] where
  v : Fin 9 → Vec3 K
  n : Fin 9 → Vec3 K
  h : Fin 9 → K
  on_facet : ∀ f j : Fin 9, ffs3Incident f j = true → dot (n f) (v j) = h f
  off_facet : ∀ f j : Fin 9, ffs3Incident f j = false → dot (n f) (v j) < h f

section MainProof
variable {K : Type} [F : OrderedField K]

private theorem vec3_eq_zero_of_dot_basis {a b c x : Vec3 K}
    (hdet : det3 a b c ≠ 0)
    (ha : dot a x = 0) (hb : dot b x = 0) (hc : dot c x = 0) : x = vzero := by
  -- For any u : Vec3 K, expand u = ca*a + cb*b + cc*c, so dot u x = 0!
  have hall : ∀ u : Vec3 K, dot u x = 0 := by
    intro u
    rcases vec3_basis_expand hdet u with ⟨ca, cb, cc, hu⟩
    rw [hu, dot_vadd_left, dot_vadd_left, dot_smul_left, dot_smul_left, dot_smul_left,
        ha, hb, hc, f_mul_zero, f_mul_zero, f_mul_zero, f_zero_add, f_zero_add]
  have hx : x.x = 0 := by
    have h1 := hall ⟨1, 0, 0⟩
    unfold dot at h1
    rw [f_one_mul, f_zero_mul, f_zero_mul, f_add_zero, f_add_zero] at h1
    exact h1
  have hy : x.y = 0 := by
    have h1 := hall ⟨0, 1, 0⟩
    unfold dot at h1
    rw [f_zero_mul, f_one_mul, f_zero_mul, f_zero_add, f_add_zero] at h1
    exact h1
  have hz : x.z = 0 := by
    have h1 := hall ⟨0, 0, 1⟩
    unfold dot at h1
    rw [f_zero_mul, f_zero_mul, f_one_mul, f_zero_add, f_zero_add] at h1
    exact h1
  cases x with | mk xx xy xz =>
    dsimp only at hx hy hz
    rw [hx, hy, hz]; rfl

private theorem vec3_eq_of_vsub_zero {a b : Vec3 K} (h : vsub a b = vzero) : a = b := by
  have hx : a.x - b.x = 0 := congrArg Vec3.x h
  have hy : a.y - b.y = 0 := congrArg Vec3.y h
  have hz : a.z - b.z = 0 := congrArg Vec3.z h
  cases a; cases b
  dsimp only at hx hy hz
  rw [f_sub_eq_zero hx, f_sub_eq_zero hy, f_sub_eq_zero hz]

/-- Noncomputable maximum of two elements in an ordered field. -/
noncomputable def maxK (a b : K) : K :=
  match Classical.propDecidable (a ≤ b) with
  | isTrue _ => b
  | isFalse _ => a

private theorem le_maxK_left (a b : K) : a ≤ maxK a b := by
  unfold maxK
  cases Classical.propDecidable (a ≤ b) with
  | isTrue h => exact h
  | isFalse _ => exact f_le_refl a

private theorem le_maxK_right (a b : K) : b ≤ maxK a b := by
  unfold maxK
  cases Classical.propDecidable (a ≤ b) with
  | isTrue _ => exact f_le_refl b
  | isFalse hnot =>
    rcases f_le_total a b with hab | hba
    · exact False.elim (hnot hab)
    · exact hba

private theorem maxK_eq_left_or_right (a b : K) : maxK a b = a ∨ maxK a b = b := by
  unfold maxK
  cases Classical.propDecidable (a ≤ b) with
  | isTrue _ => exact Or.inr rfl
  | isFalse _ => exact Or.inl rfl

/-- Support function of a realization P: hP P u = max_{j : Fin 9} dot u (P.v j). -/
noncomputable def hP (P : FFS3Realization K) (u : Vec3 K) : K :=
  maxK (dot u (P.v 0))
    (maxK (dot u (P.v 1))
      (maxK (dot u (P.v 2))
        (maxK (dot u (P.v 3))
          (maxK (dot u (P.v 4))
            (maxK (dot u (P.v 5))
              (maxK (dot u (P.v 6))
                (maxK (dot u (P.v 7)) (dot u (P.v 8)))))))))

theorem dot_le_hP (P : FFS3Realization K) (u : Vec3 K) (j : Fin 9) :
    dot u (P.v j) ≤ hP P u := by
  unfold hP
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => exact le_maxK_left _ _
  | 1, _ => exact f_le_trans (le_maxK_left _ _) (le_maxK_right _ _)
  | 2, _ => exact f_le_trans (le_maxK_left _ _) (f_le_trans (le_maxK_right _ _) (le_maxK_right _ _))
  | 3, _ => exact f_le_trans (le_maxK_left _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (le_maxK_right _ _)))
  | 4, _ => exact f_le_trans (le_maxK_left _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (le_maxK_right _ _))))
  | 5, _ => exact f_le_trans (le_maxK_left _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (le_maxK_right _ _)))))
  | 6, _ => exact f_le_trans (le_maxK_left _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (le_maxK_right _ _))))))
  | 7, _ => exact f_le_trans (le_maxK_left _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (le_maxK_right _ _)))))))
  | 8, _ => exact f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (f_le_trans (le_maxK_right _ _) (le_maxK_right _ _)))))))

theorem exists_vertex_eq_hP (P : FFS3Realization K) (u : Vec3 K) :
    ∃ j : Fin 9, dot u (P.v j) = hP P u := by
  unfold hP
  rcases maxK_eq_left_or_right (dot u (P.v 0)) _ with h0 | h0
  · exact ⟨0, h0.symm⟩
  · rw [h0]; rcases maxK_eq_left_or_right (dot u (P.v 1)) _ with h1 | h1
    · exact ⟨1, h1.symm⟩
    · rw [h1]; rcases maxK_eq_left_or_right (dot u (P.v 2)) _ with h2 | h2
      · exact ⟨2, h2.symm⟩
      · rw [h2]; rcases maxK_eq_left_or_right (dot u (P.v 3)) _ with h3 | h3
        · exact ⟨3, h3.symm⟩
        · rw [h3]; rcases maxK_eq_left_or_right (dot u (P.v 4)) _ with h4 | h4
          · exact ⟨4, h4.symm⟩
          · rw [h4]; rcases maxK_eq_left_or_right (dot u (P.v 5)) _ with h5 | h5
            · exact ⟨5, h5.symm⟩
            · rw [h5]; rcases maxK_eq_left_or_right (dot u (P.v 6)) _ with h6 | h6
              · exact ⟨6, h6.symm⟩
              · rw [h6]; rcases maxK_eq_left_or_right (dot u (P.v 7)) (dot u (P.v 8)) with h7 | h7
                · exact ⟨7, h7.symm⟩
                · exact ⟨8, h7.symm⟩

theorem hP_normal_eq (P : FFS3Realization K) (f : Fin 9) : hP P (P.n f) = P.h f := by
  apply f_le_antisymm
  · rcases exists_vertex_eq_hP P (P.n f) with ⟨j, hj⟩
    rw [← hj]
    cases hinc : ffs3Incident f j with
    | true => exact Or.inr (P.on_facet f j hinc)
    | false => exact Or.inl (P.off_facet f j hinc)
  · -- Pick a vertex incident to f:
    have hex : ∃ j : Fin 9, ffs3Incident f j = true := by
      rcases f with ⟨fv, hf⟩
      match fv, hf with
      | 0, _ => exact ⟨0, rfl⟩
      | 1, _ => exact ⟨0, rfl⟩
      | 2, _ => exact ⟨0, rfl⟩
      | 3, _ => exact ⟨0, rfl⟩
      | 4, _ => exact ⟨4, rfl⟩
      | 5, _ => exact ⟨5, rfl⟩
      | 6, _ => exact ⟨1, rfl⟩
      | 7, _ => exact ⟨7, rfl⟩
      | 8, _ => exact ⟨3, rfl⟩
    rcases hex with ⟨j, hj⟩
    rw [← P.on_facet f j hj]
    exact dot_le_hP P (P.n f) j

/-- A Minkowski decomposition P = Q + R expressed via the support functions hQ, hR
    of two compact convex sets Q, R in K^3. -/
structure MinkowskiSummands (P : FFS3Realization K) where
  hQ : Vec3 K → K
  hR : Vec3 K → K
  h_sum : ∀ u, hQ u + hR u = hP P u
  hQ_subadd : ∀ u w, hQ (vadd u w) ≤ hQ u + hQ w
  hQ_poshom : ∀ c u, (0 : K) ≤ c → hQ (smul c u) = c * hQ u
  hR_subadd : ∀ u w, hR (vadd u w) ≤ hR u + hR w
  hR_poshom : ∀ c u, (0 : K) ≤ c → hR (smul c u) = c * hR u
  vertex_decomp : ∀ j : Fin 9, ∃ q r : Vec3 K,
    vadd q r = P.v j ∧ (∀ u, dot u q ≤ hQ u) ∧ (∀ u, dot u r ≤ hR u)

private theorem edge_dot_zero (P : FFS3Realization K) {f j k : Fin 9}
    (hj : ffs3Incident f j = true) (hk : ffs3Incident f k = true) :
    dot (P.n f) (vsub (P.v k) (P.v j)) = 0 := by
  rw [dot_vsub_right, P.on_facet f k hk, P.on_facet f j hj, f_sub_self]

private theorem edge_dot_neg (P : FFS3Realization K) {f j k : Fin 9}
    (hj : ffs3Incident f j = true) (hk : ffs3Incident f k = false) :
    dot (P.n f) (vsub (P.v k) (P.v j)) < 0 := by
  rw [dot_vsub_right, P.on_facet f j hj]
  have hlt := P.off_facet f k hk
  have h1 := f_add_lt_add_right (-(P.h f)) hlt
  rw [f_add_right_neg] at h1
  exact h1

private theorem hQ_eq_dot_on_facet (P : FFS3Realization K) (D : MinkowskiSummands P)
    {j f : Fin 9} {q r : Vec3 K}
    (hinc : ffs3Incident f j = true)
    (hqr : vadd q r = P.v j)
    (hq : ∀ u, dot u q ≤ D.hQ u)
    (hr : ∀ u, dot u r ≤ D.hR u) :
    D.hQ (P.n f) = dot (P.n f) q := by
  have hsum : dot (P.n f) q + dot (P.n f) r = D.hQ (P.n f) + D.hR (P.n f) := by
    rw [← dot_vadd_right, hqr, P.on_facet f j hinc, ← hP_normal_eq P f, D.h_sum]
  exact (f_add_eq_of_le_of_le_of_add_eq (hq (P.n f)) (hr (P.n f)) hsum).1.symm

/-- Helper: if u = c1*n1 + c2*n2 + c3*n3 with c_i >= 0 and all n_i incident to vertex j,
    and D.hQ (P.n f) = lam * P.h f + dot (P.n f) t on all facets, then
    D.hQ u = lam * hP P u + dot u t. -/
private theorem eval_hQ_cone3 (P : FFS3Realization K) (D : MinkowskiSummands P)
    {lam : K} {t : Vec3 K}
    (hfacet : ∀ f : Fin 9, D.hQ (P.n f) = lam * P.h f + dot (P.n f) t)
    {j f1 f2 f3 : Fin 9} {c1 c2 c3 : K} {u : Vec3 K}
    (hj : dot u (P.v j) = hP P u)
    (hi1 : ffs3Incident f1 j = true) (hi2 : ffs3Incident f2 j = true) (hi3 : ffs3Incident f3 j = true)
    (hc1 : (0 : K) ≤ c1) (hc2 : (0 : K) ≤ c2) (hc3 : (0 : K) ≤ c3)
    (hu : u = vadd (vadd (smul c1 (P.n f1)) (smul c2 (P.n f2))) (smul c3 (P.n f3))) :
    D.hQ u = lam * hP P u + dot u t := by
  rcases D.vertex_decomp j with ⟨q, r, hqr, hq, hr⟩
  have hq1 := hQ_eq_dot_on_facet P D hi1 hqr hq hr
  have hq2 := hQ_eq_dot_on_facet P D hi2 hqr hq hr
  have hq3 := hQ_eq_dot_on_facet P D hi3 hqr hq hr
  have hle : D.hQ u ≤ dot u q := by
    have h1 : D.hQ u ≤ D.hQ (vadd (smul c1 (P.n f1)) (smul c2 (P.n f2))) + D.hQ (smul c3 (P.n f3)) := by
      rw [hu]; exact D.hQ_subadd _ _
    have h2 : D.hQ (vadd (smul c1 (P.n f1)) (smul c2 (P.n f2))) ≤
              D.hQ (smul c1 (P.n f1)) + D.hQ (smul c2 (P.n f2)) := D.hQ_subadd _ _
    have h3 : D.hQ u ≤ (D.hQ (smul c1 (P.n f1)) + D.hQ (smul c2 (P.n f2))) + D.hQ (smul c3 (P.n f3)) :=
      f_le_trans h1 (f_add_le_add_right _ h2)
    rw [D.hQ_poshom c1 _ hc1, D.hQ_poshom c2 _ hc2, D.hQ_poshom c3 _ hc3, hq1, hq2, hq3] at h3
    have hd : dot u q = (c1 * dot (P.n f1) q + c2 * dot (P.n f2) q) + c3 * dot (P.n f3) q := by
      rw [hu, dot_vadd_left, dot_vadd_left, dot_smul_left, dot_smul_left, dot_smul_left]
    rw [← hd] at h3
    exact h3
  have heq : D.hQ u = dot u q := f_le_antisymm hle (hq u)
  rw [heq, ← hj, hu, dot_vadd_left, dot_vadd_left, dot_smul_left, dot_smul_left, dot_smul_left]
  rw [← hq1, ← hq2, ← hq3, hfacet f1, hfacet f2, hfacet f3]
  rw [dot_vadd_left, dot_vadd_left, dot_smul_left, dot_smul_left, dot_smul_left,
      dot_vadd_left, dot_vadd_left, dot_smul_left, dot_smul_left, dot_smul_left]
  rw [P.on_facet f1 j hi1, P.on_facet f2 j hi2, P.on_facet f3 j hi3]
  rw [f_left_distrib, f_left_distrib, f_left_distrib, f_left_distrib, f_left_distrib]
  rw [← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc]
  rw [f_mul_comm c1 lam, f_mul_comm c2 lam, f_mul_comm c3 lam]
  rw [f_mul_assoc, f_mul_assoc, f_mul_assoc]
  rw [f_add_comm_four (lam * (c1 * P.h f1)) (c1 * dot (P.n f1) t)
                      (lam * (c2 * P.h f2)) (c2 * dot (P.n f2) t)]
  rw [f_add_comm_four (lam * (c1 * P.h f1) + lam * (c2 * P.h f2))
                      (c1 * dot (P.n f1) t + c2 * dot (P.n f2) t)
                      (lam * (c3 * P.h f3)) (c3 * dot (P.n f3) t)]

private theorem eval_hQ_cone4 (P : FFS3Realization K) (D : MinkowskiSummands P)
    {lam : K} {t : Vec3 K}
    (hfacet : ∀ f : Fin 9, D.hQ (P.n f) = lam * P.h f + dot (P.n f) t)
    {j f1 f2 f3 f4 : Fin 9} {c1 c2 c3 c4 : K} {u : Vec3 K}
    (hj : dot u (P.v j) = hP P u)
    (hi1 : ffs3Incident f1 j = true) (hi2 : ffs3Incident f2 j = true)
    (hi3 : ffs3Incident f3 j = true) (hi4 : ffs3Incident f4 j = true)
    (hc1 : (0 : K) ≤ c1) (hc2 : (0 : K) ≤ c2) (hc3 : (0 : K) ≤ c3) (hc4 : (0 : K) ≤ c4)
    (hu : u = vadd (vadd (smul c1 (P.n f1)) (smul c2 (P.n f2)))
                   (vadd (smul c3 (P.n f3)) (smul c4 (P.n f4)))) :
    D.hQ u = lam * hP P u + dot u t := by
  rcases D.vertex_decomp j with ⟨q, r, hqr, hq, hr⟩
  have hq1 := hQ_eq_dot_on_facet P D hi1 hqr hq hr
  have hq2 := hQ_eq_dot_on_facet P D hi2 hqr hq hr
  have hq3 := hQ_eq_dot_on_facet P D hi3 hqr hq hr
  have hq4 := hQ_eq_dot_on_facet P D hi4 hqr hq hr
  have hle : D.hQ u ≤ dot u q := by
    have h1 : D.hQ u ≤ D.hQ (vadd (smul c1 (P.n f1)) (smul c2 (P.n f2))) +
                       D.hQ (vadd (smul c3 (P.n f3)) (smul c4 (P.n f4))) := by
      rw [hu]; exact D.hQ_subadd _ _
    have h2 : D.hQ (vadd (smul c1 (P.n f1)) (smul c2 (P.n f2))) ≤
              D.hQ (smul c1 (P.n f1)) + D.hQ (smul c2 (P.n f2)) := D.hQ_subadd _ _
    have h3 : D.hQ (vadd (smul c3 (P.n f3)) (smul c4 (P.n f4))) ≤
              D.hQ (smul c3 (P.n f3)) + D.hQ (smul c4 (P.n f4)) := D.hQ_subadd _ _
    have h4 : D.hQ u ≤ (D.hQ (smul c1 (P.n f1)) + D.hQ (smul c2 (P.n f2))) +
                       (D.hQ (smul c3 (P.n f3)) + D.hQ (smul c4 (P.n f4))) :=
      f_le_trans h1 (f_le_trans (f_add_le_add_right _ h2) (f_add_le_add_left _ h3))
    rw [D.hQ_poshom c1 _ hc1, D.hQ_poshom c2 _ hc2, D.hQ_poshom c3 _ hc3, D.hQ_poshom c4 _ hc4,
        hq1, hq2, hq3, hq4] at h4
    have hd : dot u q = (c1 * dot (P.n f1) q + c2 * dot (P.n f2) q) +
                        (c3 * dot (P.n f3) q + c4 * dot (P.n f4) q) := by
      rw [hu, dot_vadd_left, dot_vadd_left, dot_vadd_left,
          dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left]
    rw [← hd] at h4
    exact h4
  have heq : D.hQ u = dot u q := f_le_antisymm hle (hq u)
  rw [heq, ← hj, hu, dot_vadd_left, dot_vadd_left, dot_vadd_left,
      dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left]
  rw [← hq1, ← hq2, ← hq3, ← hq4, hfacet f1, hfacet f2, hfacet f3, hfacet f4]
  rw [dot_vadd_left, dot_vadd_left, dot_vadd_left,
      dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left,
      dot_vadd_left, dot_vadd_left, dot_vadd_left,
      dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left]
  rw [P.on_facet f1 j hi1, P.on_facet f2 j hi2, P.on_facet f3 j hi3, P.on_facet f4 j hi4]
  rw [f_left_distrib, f_left_distrib, f_left_distrib, f_left_distrib,
      f_left_distrib, f_left_distrib, f_left_distrib]
  rw [← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc, ← f_mul_assoc]
  rw [f_mul_comm c1 lam, f_mul_comm c2 lam, f_mul_comm c3 lam, f_mul_comm c4 lam]
  rw [f_mul_assoc, f_mul_assoc, f_mul_assoc, f_mul_assoc]
  rw [f_add_comm_four (lam * (c1 * P.h f1)) (c1 * dot (P.n f1) t)
                      (lam * (c2 * P.h f2)) (c2 * dot (P.n f2) t)]
  rw [f_add_comm_four (lam * (c3 * P.h f3)) (c3 * dot (P.n f3) t)
                      (lam * (c4 * P.h f4)) (c4 * dot (P.n f4) t)]
  rw [f_add_comm_four (lam * (c1 * P.h f1) + lam * (c2 * P.h f2))
                      (c1 * dot (P.n f1) t + c2 * dot (P.n f2) t)
                      (lam * (c3 * P.h f3) + lam * (c4 * P.h f4))
                      (c3 * dot (P.n f3) t + c4 * dot (P.n f4) t)]

/-- MAIN THEOREM (Complete Resolution of VADU 2018 Open Problem 3 / Yost's FFS3 Conjecture):
    Every geometric realization P of the 16-edge 3-polytope FFS3 over any ordered field K
    (in particular over R) is Minkowski indecomposable: every Minkowski decomposition
    P = Q + R satisfies Q = lam * P + t and R = (1 - lam) * P - t for some lam in [0, 1]
    and t in K^3. -/
theorem ffs3_every_realization_indecomposable (P : FFS3Realization K) (D : MinkowskiSummands P) :
    ∃ (lam : K) (t : Vec3 K),
      (0 : K) ≤ lam ∧ lam ≤ 1 ∧
      (∀ u : Vec3 K, D.hQ u = lam * hP P u + dot u t) ∧
      (∀ u : Vec3 K, D.hR u = (1 - lam) * hP P u - dot u t) := by
  -- Step 1: Extract the 5 alternating-sign relations at v1(0), v3(2), v6(5), v8(7), v9(8)!
  -- v1 (0): facets F1(0), F2(1), F3(2), F4(3); edges to v2(1), v6(5), v5(4), v4(3)
  rcases deg4_alternating_relation
    (edge_dot_zero P (f:=0) (j:=0) (k:=1) rfl rfl) (edge_dot_zero P (f:=1) (j:=0) (k:=1) rfl rfl)
    (edge_dot_neg P (f:=2) (j:=0) (k:=1) rfl rfl)  (edge_dot_neg P (f:=3) (j:=0) (k:=1) rfl rfl)
    (edge_dot_zero P (f:=1) (j:=0) (k:=5) rfl rfl) (edge_dot_zero P (f:=2) (j:=0) (k:=5) rfl rfl)
    (edge_dot_neg P (f:=3) (j:=0) (k:=5) rfl rfl)  (edge_dot_neg P (f:=0) (j:=0) (k:=5) rfl rfl)
    (edge_dot_zero P (f:=2) (j:=0) (k:=4) rfl rfl) (edge_dot_zero P (f:=3) (j:=0) (k:=4) rfl rfl)
    (edge_dot_neg P (f:=0) (j:=0) (k:=4) rfl rfl)  (edge_dot_neg P (f:=1) (j:=0) (k:=4) rfl rfl)
    (edge_dot_zero P (f:=0) (j:=0) (k:=3) rfl rfl) (edge_dot_neg P (f:=1) (j:=0) (k:=3) rfl rfl)
    with ⟨hdet_v1, p11, p12, p13, p14, hp11, hp12, hp13, hp14, hrel_v1⟩
  -- v3 (2): facets F1(0), F9(8), F8(7), F7(6); edges to v4(3), v8(7), v7(6), v2(1)
  rcases deg4_alternating_relation
    (edge_dot_zero P (f:=0) (j:=2) (k:=3) rfl rfl) (edge_dot_zero P (f:=8) (j:=2) (k:=3) rfl rfl)
    (edge_dot_neg P (f:=7) (j:=2) (k:=3) rfl rfl)  (edge_dot_neg P (f:=6) (j:=2) (k:=3) rfl rfl)
    (edge_dot_zero P (f:=8) (j:=2) (k:=7) rfl rfl) (edge_dot_zero P (f:=7) (j:=2) (k:=7) rfl rfl)
    (edge_dot_neg P (f:=6) (j:=2) (k:=7) rfl rfl)  (edge_dot_neg P (f:=0) (j:=2) (k:=7) rfl rfl)
    (edge_dot_zero P (f:=7) (j:=2) (k:=6) rfl rfl) (edge_dot_zero P (f:=6) (j:=2) (k:=6) rfl rfl)
    (edge_dot_neg P (f:=0) (j:=2) (k:=6) rfl rfl)  (edge_dot_neg P (f:=8) (j:=2) (k:=6) rfl rfl)
    (edge_dot_zero P (f:=0) (j:=2) (k:=1) rfl rfl) (edge_dot_neg P (f:=8) (j:=2) (k:=1) rfl rfl)
    with ⟨hdet_v3, p31, p39, p38, p37, hp31, hp39, hp38, hp37, hrel_v3⟩
  -- v6 (5): facets F2(1), F7(6), F6(5), F3(2); edges to v2(1), v7(6), v9(8), v1(0)
  rcases deg4_alternating_relation
    (edge_dot_zero P (f:=1) (j:=5) (k:=1) rfl rfl) (edge_dot_zero P (f:=6) (j:=5) (k:=1) rfl rfl)
    (edge_dot_neg P (f:=5) (j:=5) (k:=1) rfl rfl)  (edge_dot_neg P (f:=2) (j:=5) (k:=1) rfl rfl)
    (edge_dot_zero P (f:=6) (j:=5) (k:=6) rfl rfl) (edge_dot_zero P (f:=5) (j:=5) (k:=6) rfl rfl)
    (edge_dot_neg P (f:=2) (j:=5) (k:=6) rfl rfl)  (edge_dot_neg P (f:=1) (j:=5) (k:=6) rfl rfl)
    (edge_dot_zero P (f:=5) (j:=5) (k:=8) rfl rfl) (edge_dot_zero P (f:=2) (j:=5) (k:=8) rfl rfl)
    (edge_dot_neg P (f:=1) (j:=5) (k:=8) rfl rfl)  (edge_dot_neg P (f:=6) (j:=5) (k:=8) rfl rfl)
    (edge_dot_zero P (f:=1) (j:=5) (k:=0) rfl rfl) (edge_dot_neg P (f:=6) (j:=5) (k:=0) rfl rfl)
    with ⟨_, p62, p67, p66, p63, hp62, hp67, hp66, hp63, hrel_v6⟩
  -- v8 (7): facets F9(8), F4(3), F5(4), F8(7); edges to v4(3), v5(4), v9(8), v3(2)
  rcases deg4_alternating_relation
    (edge_dot_zero P (f:=8) (j:=7) (k:=3) rfl rfl) (edge_dot_zero P (f:=3) (j:=7) (k:=3) rfl rfl)
    (edge_dot_neg P (f:=4) (j:=7) (k:=3) rfl rfl)  (edge_dot_neg P (f:=7) (j:=7) (k:=3) rfl rfl)
    (edge_dot_zero P (f:=3) (j:=7) (k:=4) rfl rfl) (edge_dot_zero P (f:=4) (j:=7) (k:=4) rfl rfl)
    (edge_dot_neg P (f:=7) (j:=7) (k:=4) rfl rfl)  (edge_dot_neg P (f:=8) (j:=7) (k:=4) rfl rfl)
    (edge_dot_zero P (f:=4) (j:=7) (k:=8) rfl rfl) (edge_dot_zero P (f:=7) (j:=7) (k:=8) rfl rfl)
    (edge_dot_neg P (f:=8) (j:=7) (k:=8) rfl rfl)  (edge_dot_neg P (f:=3) (j:=7) (k:=8) rfl rfl)
    (edge_dot_zero P (f:=8) (j:=7) (k:=2) rfl rfl) (edge_dot_neg P (f:=3) (j:=7) (k:=2) rfl rfl)
    with ⟨_, p89, p84, p85, p88, hp89, hp84, hp85, hp88, hrel_v8⟩
  -- v9 (8): facets F5(4), F3(2), F6(5), F8(7); edges to v5(4), v6(5), v7(6), v8(7)
  rcases deg4_alternating_relation
    (edge_dot_zero P (f:=4) (j:=8) (k:=4) rfl rfl) (edge_dot_zero P (f:=2) (j:=8) (k:=4) rfl rfl)
    (edge_dot_neg P (f:=5) (j:=8) (k:=4) rfl rfl)  (edge_dot_neg P (f:=7) (j:=8) (k:=4) rfl rfl)
    (edge_dot_zero P (f:=2) (j:=8) (k:=5) rfl rfl) (edge_dot_zero P (f:=5) (j:=8) (k:=5) rfl rfl)
    (edge_dot_neg P (f:=7) (j:=8) (k:=5) rfl rfl)  (edge_dot_neg P (f:=4) (j:=8) (k:=5) rfl rfl)
    (edge_dot_zero P (f:=5) (j:=8) (k:=6) rfl rfl) (edge_dot_zero P (f:=7) (j:=8) (k:=6) rfl rfl)
    (edge_dot_neg P (f:=4) (j:=8) (k:=6) rfl rfl)  (edge_dot_neg P (f:=2) (j:=8) (k:=6) rfl rfl)
    (edge_dot_zero P (f:=4) (j:=8) (k:=7) rfl rfl) (edge_dot_neg P (f:=2) (j:=8) (k:=7) rfl rfl)
    with ⟨_, p95, p93, p96, p98, hp95, hp93, hp96, hp98, hrel_v9⟩
  -- Step 2: Kernel predicate and injectivity of restriction to facets {2, 6, 7, 8}!
  let InKer (w : Fin 9 → K) : Prop :=
    ((p11 * w 0 + (-p12) * w 1) + (p13 * w 2 + (-p14) * w 3) = 0) ∧
    ((p31 * w 0 + (-p39) * w 8) + (p38 * w 7 + (-p37) * w 6) = 0) ∧
    ((p62 * w 1 + (-p67) * w 6) + (p66 * w 5 + (-p63) * w 2) = 0) ∧
    ((p89 * w 8 + (-p84) * w 3) + (p85 * w 4 + (-p88) * w 7) = 0) ∧
    ((p95 * w 4 + (-p93) * w 2) + (p96 * w 5 + (-p98) * w 7) = 0)
  have ker_zero : ∀ w : Fin 9 → K, InKer w →
      w 2 = 0 → w 6 = 0 → w 7 = 0 → w 8 = 0 → ∀ f : Fin 9, w f = 0 := by
    intro w ⟨e1, e3, e6, e8, e9⟩ h2 h6 h7 h8
    simp only [h2, h6, h7, h8, f_mul_zero, f_add_zero, f_zero_add] at e1 e3 e6 e8 e9
    have e1' : p12 * w 1 + p14 * w 3 = 0 := by
      have hh0 : w 0 = 0 := (f_mul_eq_zero e3).resolve_left (f_ne_zero_of_pos hp31)
      rw [hh0, f_mul_zero, f_zero_add] at e1
      have hneg := congrArg (fun x => -x) e1
      rw [f_neg_add, f_neg_mul, f_neg_mul, f_neg_neg, f_neg_neg, f_neg_zero] at hneg
      exact hneg
    have e8' : p85 * w 4 - p84 * w 3 = 0 := by
      rw [f_neg_mul, f_add_comm] at e8
      exact e8
    have e9' : p96 * w 5 + p95 * w 4 = 0 := by
      rw [f_add_comm] at e9; exact e9
    rcases ffs3_height_kernel_injective hp31 hp12 hp14 hp62 hp66 hp96 hp95 hp85 hp84
      e3 e1' e6 e9' e8' with ⟨hw0, hw1, hw3, hw4, hw5⟩
    intro f
    rcases f with ⟨fv, hf⟩
    match fv, hf with
    | 0, _ => exact hw0
    | 1, _ => exact hw1
    | 2, _ => exact h2
    | 3, _ => exact hw3
    | 4, _ => exact hw4
    | 5, _ => exact hw5
    | 6, _ => exact h6
    | 7, _ => exact h7
    | 8, _ => exact h8
  -- Helper: any vector of dot products (fun f => dot (P.n f) z) is in InKer!
  have dot_inKer : ∀ z : Vec3 K, InKer (fun f => dot (P.n f) z) := by
    intro z
    have hdot_rel : ∀ (a b c d : K) (na nb nc nd : Vec3 K),
        vadd (vadd (smul a na) (smul b nb)) (vadd (smul c nc) (smul d nd)) = vzero →
        (a * dot na z + b * dot nb z) + (c * dot nc z + d * dot nd z) = 0 := by
      intro a b c d na nb nc nd hrel
      have h := congrArg (fun v => dot v z) hrel
      rw [dot_vzero_left, dot_vadd_left, dot_vadd_left, dot_vadd_left,
          dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left] at h
      exact h
    exact ⟨hdot_rel _ _ _ _ _ _ _ _ hrel_v1,
           hdot_rel _ _ _ _ _ _ _ _ hrel_v3,
           hdot_rel _ _ _ _ _ _ _ _ hrel_v6,
           hdot_rel _ _ _ _ _ _ _ _ hrel_v8,
           hdot_rel _ _ _ _ _ _ _ _ hrel_v9⟩
  -- P.h is in InKer!
  have hP_inKer : InKer P.h := by
    have hv_eq : ∀ (a b c d : K) (f1 f2 f3 f4 j : Fin 9),
        vadd (vadd (smul a (P.n f1)) (smul b (P.n f2)))
             (vadd (smul c (P.n f3)) (smul d (P.n f4))) = vzero →
        ffs3Incident f1 j = true → ffs3Incident f2 j = true →
        ffs3Incident f3 j = true → ffs3Incident f4 j = true →
        (a * P.h f1 + b * P.h f2) + (c * P.h f3 + d * P.h f4) = 0 := by
      intro a b c d f1 f2 f3 f4 j hrel i1 i2 i3 i4
      rw [← P.on_facet f1 j i1, ← P.on_facet f2 j i2, ← P.on_facet f3 j i3, ← P.on_facet f4 j i4]
      have h := congrArg (fun v => dot v (P.v j)) hrel
      rw [dot_vzero_left, dot_vadd_left, dot_vadd_left, dot_vadd_left,
          dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left] at h
      exact h
    exact ⟨hv_eq _ _ _ _ 0 1 2 3 0 hrel_v1 rfl rfl rfl rfl,
           hv_eq _ _ _ _ 0 8 7 6 2 hrel_v3 rfl rfl rfl rfl,
           hv_eq _ _ _ _ 1 6 5 2 5 hrel_v6 rfl rfl rfl rfl,
           hv_eq _ _ _ _ 8 3 4 7 7 hrel_v8 rfl rfl rfl rfl,
           hv_eq _ _ _ _ 4 2 5 7 8 hrel_v9 rfl rfl rfl rfl⟩
  -- D.hQ ∘ P.n is in InKer!
  have hQ_inKer : InKer (fun f => D.hQ (P.n f)) := by
    have hv_eq : ∀ (a b c d : K) (f1 f2 f3 f4 j : Fin 9),
        vadd (vadd (smul a (P.n f1)) (smul b (P.n f2)))
             (vadd (smul c (P.n f3)) (smul d (P.n f4))) = vzero →
        ffs3Incident f1 j = true → ffs3Incident f2 j = true →
        ffs3Incident f3 j = true → ffs3Incident f4 j = true →
        (a * D.hQ (P.n f1) + b * D.hQ (P.n f2)) + (c * D.hQ (P.n f3) + d * D.hQ (P.n f4)) = 0 := by
      intro a b c d f1 f2 f3 f4 j hrel i1 i2 i3 i4
      rcases D.vertex_decomp j with ⟨q, r, hqr, hq, hr⟩
      rw [hQ_eq_dot_on_facet P D i1 hqr hq hr, hQ_eq_dot_on_facet P D i2 hqr hq hr,
          hQ_eq_dot_on_facet P D i3 hqr hq hr, hQ_eq_dot_on_facet P D i4 hqr hq hr]
      have h := congrArg (fun v => dot v q) hrel
      rw [dot_vzero_left, dot_vadd_left, dot_vadd_left, dot_vadd_left,
          dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left] at h
      exact h
    exact ⟨hv_eq _ _ _ _ 0 1 2 3 0 hrel_v1 rfl rfl rfl rfl,
           hv_eq _ _ _ _ 0 8 7 6 2 hrel_v3 rfl rfl rfl rfl,
           hv_eq _ _ _ _ 1 6 5 2 5 hrel_v6 rfl rfl rfl rfl,
           hv_eq _ _ _ _ 8 3 4 7 7 hrel_v8 rfl rfl rfl rfl,
           hv_eq _ _ _ _ 4 2 5 7 8 hrel_v9 rfl rfl rfl rfl⟩
  -- Closure of InKer under linear combinations:
  have ker_comb : ∀ (w1 w2 : Fin 9 → K) (a b : K), InKer w1 → InKer w2 →
      InKer (fun f => a * w1 f + b * w2 f) := by
    intro w1 w2 a b ⟨e11, e13, e16, e18, e19⟩ ⟨e21, e23, e26, e28, e29⟩
    have comb_row : ∀ (c1 c2 c3 c4 x1 x2 x3 x4 y1 y2 y3 y4 : K),
        (c1 * x1 + c2 * x2) + (c3 * x3 + c4 * x4) = 0 →
        (c1 * y1 + c2 * y2) + (c3 * y3 + c4 * y4) = 0 →
        (c1 * (a * x1 + b * y1) + c2 * (a * x2 + b * y2)) +
        (c3 * (a * x3 + b * y3) + c4 * (a * x4 + b * y4)) = 0 := by
      intro c1 c2 c3 c4 x1 x2 x3 x4 y1 y2 y3 y4 hx hy
      have h1 : a * ((c1 * x1 + c2 * x2) + (c3 * x3 + c4 * x4)) +
                b * ((c1 * y1 + c2 * y2) + (c3 * y3 + c4 * y4)) = 0 := by
        rw [hx, hy, f_mul_zero, f_mul_zero, f_zero_add]
      rw [← h1]
      simp only [f_left_distrib]
      have sw : ∀ c u v : K, c * (u * v) = u * (c * v) := by
        intro c u v; rw [← f_mul_assoc, f_mul_comm c u, f_mul_assoc]
      rw [sw c1 a x1, sw c1 b y1, sw c2 a x2, sw c2 b y2,
          sw c3 a x3, sw c3 b y3, sw c4 a x4, sw c4 b y4]
      rw [f_add_comm_four (a * (c1 * x1)) (b * (c1 * y1)) (a * (c2 * x2)) (b * (c2 * y2))]
      rw [f_add_comm_four (a * (c3 * x3)) (b * (c3 * y3)) (a * (c4 * x4)) (b * (c4 * y4))]
      rw [f_add_comm_four (a * (c1 * x1) + a * (c2 * x2)) (b * (c1 * y1) + b * (c2 * y2))
                          (a * (c3 * x3) + a * (c4 * x4)) (b * (c3 * y3) + b * (c4 * y4))]
    exact ⟨comb_row _ _ _ _ _ _ _ _ _ _ _ _ e11 e21,
           comb_row _ _ _ _ _ _ _ _ _ _ _ _ e13 e23,
           comb_row _ _ _ _ _ _ _ _ _ _ _ _ e16 e26,
           comb_row _ _ _ _ _ _ _ _ _ _ _ _ e18 e28,
           comb_row _ _ _ _ _ _ _ _ _ _ _ _ e19 e29⟩
  -- Step 3: Build the 4x4 homothety matrix on facets idx = (2, 6, 7, 8) and prove linear independence!
  let idx : Fin 4 → Fin 9 := fun k =>
    match k.val with
    | 0 => 2
    | 1 => 6
    | 2 => 7
    | _ => 8
  let B : Fin 4 → Fin 4 → K := fun i k =>
    match i.val with
    | 0 => (P.n (idx k)).x
    | 1 => (P.n (idx k)).y
    | 2 => (P.n (idx k)).z
    | _ => P.h (idx k)
  have finSum4_eval : ∀ (c : Fin 4 → K) (g : Fin 4 → K),
      finSum 4 (fun i => c i * g i) = ((c 0 * g 0 + c 1 * g 1) + c 2 * g 2) + c 3 * g 3 := by
    intro c g
    change (((0 + c 0 * g 0) + c 1 * g 1) + c 2 * g 2) + c 3 * g 3 = _
    rw [f_zero_add]
  have hB_ind : ∀ c : Fin 4 → K, (∀ k : Fin 4, finSum 4 (fun i => c i * B i k) = 0) → ∀ i, c i = 0 := by
    intro c hc
    let t : Vec3 K := ⟨c 0, c 1, c 2⟩
    let lam : K := c 3
    have hcomb_eq : ∀ k : Fin 4, dot (P.n (idx k)) t + lam * P.h (idx k) = 0 := by
      intro k
      have hk := hc k
      rw [finSum4_eval] at hk
      change ((c 0 * (P.n (idx k)).x + c 1 * (P.n (idx k)).y) + c 2 * (P.n (idx k)).z) + c 3 * P.h (idx k) = 0 at hk
      unfold dot
      rw [f_mul_comm (P.n (idx k)).x, f_mul_comm (P.n (idx k)).y, f_mul_comm (P.n (idx k)).z]
      exact hk
    have hw_ker : InKer (fun f => (1 : K) * dot (P.n f) t + lam * P.h f) :=
      ker_comb (fun f => dot (P.n f) t) P.h 1 lam (dot_inKer t) hP_inKer
    have hw_zero : ∀ f : Fin 9, dot (P.n f) t + lam * P.h f = 0 := by
      have h0 := ker_zero (fun f => (1 : K) * dot (P.n f) t + lam * P.h f) hw_ker
        (by rw [f_one_mul]; exact hcomb_eq 0)
        (by rw [f_one_mul]; exact hcomb_eq 1)
        (by rw [f_one_mul]; exact hcomb_eq 2)
        (by rw [f_one_mul]; exact hcomb_eq 3)
      intro f; have hf := h0 f; rw [f_one_mul] at hf; exact hf
    -- First show lam = 0!
    have hlam0 : lam = 0 := by
      apply Classical.byContradiction
      intro hne
      let x0 : Vec3 K := smul (-(F.inv lam)) t
      have hx0 : ∀ f : Fin 9, dot (P.n f) x0 = P.h f := by
        intro f
        have hf := hw_zero f
        rw [dot_smul_right]
        have h1 : lam * P.h f = -(dot (P.n f) t) := (f_neg_eq_of_add_eq_zero hf).symm
        have h2 := congrArg (fun z => F.inv lam * z) h1
        rw [← f_mul_assoc, f_inv_mul_cancel hne, f_one_mul, f_mul_neg, ← f_neg_mul] at h2
        exact h2.symm
      -- At v1(0), incident facets 0, 1, 2 give P.v 0 = x0!
      have hv0 : P.v 0 = x0 := by
        apply vec3_eq_of_vsub_zero
        apply vec3_eq_zero_of_dot_basis hdet_v1
        · rw [dot_vsub_right, P.on_facet 0 0 rfl, hx0 0, f_sub_self]
        · rw [dot_vsub_right, P.on_facet 1 0 rfl, hx0 1, f_sub_self]
        · rw [dot_vsub_right, P.on_facet 2 0 rfl, hx0 2, f_sub_self]
      -- At v3(2), incident facets 0, 8, 7 give P.v 2 = x0!
      have hv2 : P.v 2 = x0 := by
        apply vec3_eq_of_vsub_zero
        apply vec3_eq_zero_of_dot_basis hdet_v3
        · rw [dot_vsub_right, P.on_facet 0 2 rfl, hx0 0, f_sub_self]
        · rw [dot_vsub_right, P.on_facet 8 2 rfl, hx0 8, f_sub_self]
        · rw [dot_vsub_right, P.on_facet 7 2 rfl, hx0 7, f_sub_self]
      -- Contradiction: v3(2) is OFF facet F2(1), yet P.v 2 = x0 has dot (P.n 1) x0 = P.h 1!
      have hlt : dot (P.n 1) (P.v 2) < P.h 1 := P.off_facet 1 2 rfl
      rw [hv2, hx0 1] at hlt
      exact f_lt_irrefl _ hlt
    -- Now lam = 0 => dot (P.n f) t = 0 for all f => t = vzero by hdet_v1!
    have ht0 : t = vzero := by
      apply vec3_eq_zero_of_dot_basis hdet_v1
      · have h := hw_zero 0; rw [hlam0, f_zero_mul, f_add_zero] at h; exact h
      · have h := hw_zero 1; rw [hlam0, f_zero_mul, f_add_zero] at h; exact h
      · have h := hw_zero 2; rw [hlam0, f_zero_mul, f_add_zero] at h; exact h
    intro i
    rcases i with ⟨iv, hi⟩
    match iv, hi with
    | 0, _ => exact congrArg Vec3.x ht0
    | 1, _ => exact congrArg Vec3.y ht0
    | 2, _ => exact congrArg Vec3.z ht0
    | 3, _ => exact hlam0
  -- Step 4: By lin_indep_spans, express D.hQ ∘ P.n on {2, 6, 7, 8} and hence on ALL 9 facets!
  rcases lin_indep_spans 4 B hB_ind (fun k => D.hQ (P.n (idx k))) with ⟨c, hc⟩
  let t : Vec3 K := ⟨c 0, c 1, c 2⟩
  let lam : K := c 3
  have hfacet : ∀ f : Fin 9, D.hQ (P.n f) = lam * P.h f + dot (P.n f) t := by
    let diff : Fin 9 → K := fun f => (1 : K) * D.hQ (P.n f) + (-(1 : K)) * ((1 : K) * dot (P.n f) t + lam * P.h f)
    have hdiff_ker : InKer diff :=
      ker_comb (fun f => D.hQ (P.n f)) (fun f => (1 : K) * dot (P.n f) t + lam * P.h f) 1 (-(1 : K))
        hQ_inKer (ker_comb (fun f => dot (P.n f) t) P.h 1 lam (dot_inKer t) hP_inKer)
    have hdiff_idx : ∀ k : Fin 4, diff (idx k) = 0 := by
      intro k
      have hk := hc k
      rw [finSum4_eval] at hk
      change ((c 0 * (P.n (idx k)).x + c 1 * (P.n (idx k)).y) + c 2 * (P.n (idx k)).z) + c 3 * P.h (idx k) =
             D.hQ (P.n (idx k)) at hk
      have hdt : dot (P.n (idx k)) t + lam * P.h (idx k) = D.hQ (P.n (idx k)) := by
        unfold dot
        rw [f_mul_comm (P.n (idx k)).x, f_mul_comm (P.n (idx k)).y, f_mul_comm (P.n (idx k)).z]
        exact hk
      dsimp only [diff]
      rw [f_one_mul, f_one_mul, hdt, f_neg_mul, f_one_mul, f_add_right_neg]
    have hdiff_all := ker_zero diff hdiff_ker (hdiff_idx 0) (hdiff_idx 1) (hdiff_idx 2) (hdiff_idx 3)
    intro f
    have hf := hdiff_all f
    dsimp only [diff] at hf
    rw [f_one_mul, f_one_mul, f_neg_mul, f_one_mul] at hf
    have heq := f_sub_eq_zero hf
    rw [heq, f_add_comm]
  -- Step 5: Extend D.hQ u = lam * hP P u + dot u t to EVERY direction u : Vec3 K!
  have hQ_all : ∀ u : Vec3 K, D.hQ u = lam * hP P u + dot u t := by
    intro u
    rcases exists_vertex_eq_hP P u with ⟨j, hj⟩
    have hue : ∀ k : Fin 9, dot u (vsub (P.v k) (P.v j)) ≤ 0 := by
      intro k
      rw [dot_vsub_right, hj]
      have hle := dot_le_hP P u k
      have h1 := f_add_le_add_right (-(hP P u)) hle
      rw [f_add_right_neg] at h1
      exact h1
    -- Case split on the 9 vertices of FFS3 (5 degree-4, 4 degree-3)!
    rcases j with ⟨jv, hjlt⟩
    match jv, hjlt with
    | 0, _ =>
      rcases deg4_normal_cone
        (edge_dot_zero P (f:=0) (j:=0) (k:=1) rfl rfl) (edge_dot_zero P (f:=1) (j:=0) (k:=1) rfl rfl)
        (edge_dot_neg P (f:=2) (j:=0) (k:=1) rfl rfl)  (edge_dot_neg P (f:=3) (j:=0) (k:=1) rfl rfl)
        (edge_dot_zero P (f:=1) (j:=0) (k:=5) rfl rfl) (edge_dot_zero P (f:=2) (j:=0) (k:=5) rfl rfl)
        (edge_dot_neg P (f:=3) (j:=0) (k:=5) rfl rfl)  (edge_dot_neg P (f:=0) (j:=0) (k:=5) rfl rfl)
        (edge_dot_zero P (f:=2) (j:=0) (k:=4) rfl rfl) (edge_dot_zero P (f:=3) (j:=0) (k:=4) rfl rfl)
        (edge_dot_neg P (f:=0) (j:=0) (k:=4) rfl rfl)  (edge_dot_neg P (f:=1) (j:=0) (k:=4) rfl rfl)
        (edge_dot_zero P (f:=3) (j:=0) (k:=3) rfl rfl) (edge_dot_zero P (f:=0) (j:=0) (k:=3) rfl rfl)
        (edge_dot_neg P (f:=1) (j:=0) (k:=3) rfl rfl)  (edge_dot_neg P (f:=2) (j:=0) (k:=3) rfl rfl)
        (hue 1) (hue 5) (hue 4) (hue 3)
        with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hu⟩
      exact eval_hQ_cone4 P D hfacet hj rfl rfl rfl rfl hc1 hc2 hc3 hc4 hu
    | 1, _ =>
      -- v2 (1): degree-3 vertex, facets F1(0), F2(1), F7(6); edges to v1(0), v6(5), v3(2)
      rcases deg3_normal_cone
        (edge_dot_zero P (f:=0) (j:=1) (k:=0) rfl rfl) (edge_dot_zero P (f:=1) (j:=1) (k:=0) rfl rfl)
        (edge_dot_neg P (f:=6) (j:=1) (k:=0) rfl rfl)
        (edge_dot_zero P (f:=1) (j:=1) (k:=5) rfl rfl) (edge_dot_zero P (f:=6) (j:=1) (k:=5) rfl rfl)
        (edge_dot_neg P (f:=0) (j:=1) (k:=5) rfl rfl)
        (edge_dot_zero P (f:=6) (j:=1) (k:=2) rfl rfl) (edge_dot_zero P (f:=0) (j:=1) (k:=2) rfl rfl)
        (edge_dot_neg P (f:=1) (j:=1) (k:=2) rfl rfl)
        (hue 0) (hue 5) (hue 2)
        with ⟨c1, c2, c3, hc1, hc2, hc3, hu⟩
      exact eval_hQ_cone3 P D hfacet hj rfl rfl rfl hc1 hc2 hc3 hu
    | 2, _ =>
      rcases deg4_normal_cone
        (edge_dot_zero P (f:=0) (j:=2) (k:=3) rfl rfl) (edge_dot_zero P (f:=8) (j:=2) (k:=3) rfl rfl)
        (edge_dot_neg P (f:=7) (j:=2) (k:=3) rfl rfl)  (edge_dot_neg P (f:=6) (j:=2) (k:=3) rfl rfl)
        (edge_dot_zero P (f:=8) (j:=2) (k:=7) rfl rfl) (edge_dot_zero P (f:=7) (j:=2) (k:=7) rfl rfl)
        (edge_dot_neg P (f:=6) (j:=2) (k:=7) rfl rfl)  (edge_dot_neg P (f:=0) (j:=2) (k:=7) rfl rfl)
        (edge_dot_zero P (f:=7) (j:=2) (k:=6) rfl rfl) (edge_dot_zero P (f:=6) (j:=2) (k:=6) rfl rfl)
        (edge_dot_neg P (f:=0) (j:=2) (k:=6) rfl rfl)  (edge_dot_neg P (f:=8) (j:=2) (k:=6) rfl rfl)
        (edge_dot_zero P (f:=6) (j:=2) (k:=1) rfl rfl) (edge_dot_zero P (f:=0) (j:=2) (k:=1) rfl rfl)
        (edge_dot_neg P (f:=8) (j:=2) (k:=1) rfl rfl)  (edge_dot_neg P (f:=7) (j:=2) (k:=1) rfl rfl)
        (hue 3) (hue 7) (hue 6) (hue 1)
        with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hu⟩
      exact eval_hQ_cone4 P D hfacet hj rfl rfl rfl rfl hc1 hc2 hc3 hc4 hu
    | 3, _ =>
      -- v4 (3): degree-3 vertex, facets F1(0), F4(3), F9(8); edges to v1(0), v8(7), v3(2)
      rcases deg3_normal_cone
        (edge_dot_zero P (f:=0) (j:=3) (k:=0) rfl rfl) (edge_dot_zero P (f:=3) (j:=3) (k:=0) rfl rfl)
        (edge_dot_neg P (f:=8) (j:=3) (k:=0) rfl rfl)
        (edge_dot_zero P (f:=3) (j:=3) (k:=7) rfl rfl) (edge_dot_zero P (f:=8) (j:=3) (k:=7) rfl rfl)
        (edge_dot_neg P (f:=0) (j:=3) (k:=7) rfl rfl)
        (edge_dot_zero P (f:=8) (j:=3) (k:=2) rfl rfl) (edge_dot_zero P (f:=0) (j:=3) (k:=2) rfl rfl)
        (edge_dot_neg P (f:=3) (j:=3) (k:=2) rfl rfl)
        (hue 0) (hue 7) (hue 2)
        with ⟨c1, c2, c3, hc1, hc2, hc3, hu⟩
      exact eval_hQ_cone3 P D hfacet hj rfl rfl rfl hc1 hc2 hc3 hu
    | 4, _ =>
      -- v5 (4): degree-3 vertex, facets F3(2), F4(3), F5(4); edges to v1(0), v8(7), v9(8)
      rcases deg3_normal_cone
        (edge_dot_zero P (f:=2) (j:=4) (k:=0) rfl rfl) (edge_dot_zero P (f:=3) (j:=4) (k:=0) rfl rfl)
        (edge_dot_neg P (f:=4) (j:=4) (k:=0) rfl rfl)
        (edge_dot_zero P (f:=3) (j:=4) (k:=7) rfl rfl) (edge_dot_zero P (f:=4) (j:=4) (k:=7) rfl rfl)
        (edge_dot_neg P (f:=2) (j:=4) (k:=7) rfl rfl)
        (edge_dot_zero P (f:=4) (j:=4) (k:=8) rfl rfl) (edge_dot_zero P (f:=2) (j:=4) (k:=8) rfl rfl)
        (edge_dot_neg P (f:=3) (j:=4) (k:=8) rfl rfl)
        (hue 0) (hue 7) (hue 8)
        with ⟨c1, c2, c3, hc1, hc2, hc3, hu⟩
      exact eval_hQ_cone3 P D hfacet hj rfl rfl rfl hc1 hc2 hc3 hu
    | 5, _ =>
      rcases deg4_normal_cone
        (edge_dot_zero P (f:=1) (j:=5) (k:=1) rfl rfl) (edge_dot_zero P (f:=6) (j:=5) (k:=1) rfl rfl)
        (edge_dot_neg P (f:=5) (j:=5) (k:=1) rfl rfl)  (edge_dot_neg P (f:=2) (j:=5) (k:=1) rfl rfl)
        (edge_dot_zero P (f:=6) (j:=5) (k:=6) rfl rfl) (edge_dot_zero P (f:=5) (j:=5) (k:=6) rfl rfl)
        (edge_dot_neg P (f:=2) (j:=5) (k:=6) rfl rfl)  (edge_dot_neg P (f:=1) (j:=5) (k:=6) rfl rfl)
        (edge_dot_zero P (f:=5) (j:=5) (k:=8) rfl rfl) (edge_dot_zero P (f:=2) (j:=5) (k:=8) rfl rfl)
        (edge_dot_neg P (f:=1) (j:=5) (k:=8) rfl rfl)  (edge_dot_neg P (f:=6) (j:=5) (k:=8) rfl rfl)
        (edge_dot_zero P (f:=2) (j:=5) (k:=0) rfl rfl) (edge_dot_zero P (f:=1) (j:=5) (k:=0) rfl rfl)
        (edge_dot_neg P (f:=6) (j:=5) (k:=0) rfl rfl)  (edge_dot_neg P (f:=5) (j:=5) (k:=0) rfl rfl)
        (hue 1) (hue 6) (hue 8) (hue 0)
        with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hu⟩
      exact eval_hQ_cone4 P D hfacet hj rfl rfl rfl rfl hc1 hc2 hc3 hc4 hu
    | 6, _ =>
      -- v7 (6): degree-3 vertex, facets F6(5), F7(6), F8(7); edges to v6(5), v3(2), v9(8)
      rcases deg3_normal_cone
        (edge_dot_zero P (f:=5) (j:=6) (k:=5) rfl rfl) (edge_dot_zero P (f:=6) (j:=6) (k:=5) rfl rfl)
        (edge_dot_neg P (f:=7) (j:=6) (k:=5) rfl rfl)
        (edge_dot_zero P (f:=6) (j:=6) (k:=2) rfl rfl) (edge_dot_zero P (f:=7) (j:=6) (k:=2) rfl rfl)
        (edge_dot_neg P (f:=5) (j:=6) (k:=2) rfl rfl)
        (edge_dot_zero P (f:=7) (j:=6) (k:=8) rfl rfl) (edge_dot_zero P (f:=5) (j:=6) (k:=8) rfl rfl)
        (edge_dot_neg P (f:=6) (j:=6) (k:=8) rfl rfl)
        (hue 5) (hue 2) (hue 8)
        with ⟨c1, c2, c3, hc1, hc2, hc3, hu⟩
      exact eval_hQ_cone3 P D hfacet hj rfl rfl rfl hc1 hc2 hc3 hu
    | 7, _ =>
      rcases deg4_normal_cone
        (edge_dot_zero P (f:=8) (j:=7) (k:=3) rfl rfl) (edge_dot_zero P (f:=3) (j:=7) (k:=3) rfl rfl)
        (edge_dot_neg P (f:=4) (j:=7) (k:=3) rfl rfl)  (edge_dot_neg P (f:=7) (j:=7) (k:=3) rfl rfl)
        (edge_dot_zero P (f:=3) (j:=7) (k:=4) rfl rfl) (edge_dot_zero P (f:=4) (j:=7) (k:=4) rfl rfl)
        (edge_dot_neg P (f:=7) (j:=7) (k:=4) rfl rfl)  (edge_dot_neg P (f:=8) (j:=7) (k:=4) rfl rfl)
        (edge_dot_zero P (f:=4) (j:=7) (k:=8) rfl rfl) (edge_dot_zero P (f:=7) (j:=7) (k:=8) rfl rfl)
        (edge_dot_neg P (f:=8) (j:=7) (k:=8) rfl rfl)  (edge_dot_neg P (f:=3) (j:=7) (k:=8) rfl rfl)
        (edge_dot_zero P (f:=7) (j:=7) (k:=2) rfl rfl) (edge_dot_zero P (f:=8) (j:=7) (k:=2) rfl rfl)
        (edge_dot_neg P (f:=3) (j:=7) (k:=2) rfl rfl)  (edge_dot_neg P (f:=4) (j:=7) (k:=2) rfl rfl)
        (hue 3) (hue 4) (hue 8) (hue 2)
        with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hu⟩
      exact eval_hQ_cone4 P D hfacet hj rfl rfl rfl rfl hc1 hc2 hc3 hc4 hu
    | 8, _ =>
      rcases deg4_normal_cone
        (edge_dot_zero P (f:=4) (j:=8) (k:=4) rfl rfl) (edge_dot_zero P (f:=2) (j:=8) (k:=4) rfl rfl)
        (edge_dot_neg P (f:=5) (j:=8) (k:=4) rfl rfl)  (edge_dot_neg P (f:=7) (j:=8) (k:=4) rfl rfl)
        (edge_dot_zero P (f:=2) (j:=8) (k:=5) rfl rfl) (edge_dot_zero P (f:=5) (j:=8) (k:=5) rfl rfl)
        (edge_dot_neg P (f:=7) (j:=8) (k:=5) rfl rfl)  (edge_dot_neg P (f:=4) (j:=8) (k:=5) rfl rfl)
        (edge_dot_zero P (f:=5) (j:=8) (k:=6) rfl rfl) (edge_dot_zero P (f:=7) (j:=8) (k:=6) rfl rfl)
        (edge_dot_neg P (f:=4) (j:=8) (k:=6) rfl rfl)  (edge_dot_neg P (f:=2) (j:=8) (k:=6) rfl rfl)
        (edge_dot_zero P (f:=7) (j:=8) (k:=7) rfl rfl) (edge_dot_zero P (f:=4) (j:=8) (k:=7) rfl rfl)
        (edge_dot_neg P (f:=2) (j:=8) (k:=7) rfl rfl)  (edge_dot_neg P (f:=5) (j:=8) (k:=7) rfl rfl)
        (hue 4) (hue 5) (hue 6) (hue 7)
        with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hu⟩
      exact eval_hQ_cone4 P D hfacet hj rfl rfl rfl rfl hc1 hc2 hc3 hc4 hu
  -- Step 6: Deduce hR_all and 0 <= lam <= 1!
  have hR_all : ∀ u : Vec3 K, D.hR u = (1 - lam) * hP P u - dot u t := by
    intro u
    have hs := D.h_sum u
    rw [hQ_all u] at hs
    have h1 : D.hR u = hP P u - (lam * hP P u + dot u t) := by
      have h0 := congrArg (fun x => x + (-(lam * hP P u + dot u t))) hs
      rw [f_add_comm (lam * hP P u + dot u t) (D.hR u), f_add_assoc, f_add_right_neg, f_add_zero] at h0
      exact h0
    rw [h1, f_sub_eq_add_neg, f_sub_eq_add_neg, f_sub_eq_add_neg,
        f_neg_add, f_right_distrib, f_one_mul, f_neg_mul, ← f_add_assoc]
  -- Show width in direction u0 = P.n 1 is strictly positive:
  let u0 := P.n 1
  have hwidth_pos : (0 : K) < hP P u0 + hP P (vneg u0) := by
    have h1 : dot u0 (P.v 2) < hP P u0 := by
      rw [hP_normal_eq P 1]; exact P.off_facet 1 2 rfl
    have h2 : -(dot u0 (P.v 2)) ≤ hP P (vneg u0) := by
      rw [← dot_vneg_left]; exact dot_le_hP P (vneg u0) 2
    have h3 : dot u0 (P.v 2) + (-(dot u0 (P.v 2))) < hP P u0 + hP P (vneg u0) :=
      f_lt_of_lt_of_le (f_add_lt_add_right _ h1) (f_add_le_add_left _ h2)
    rw [f_add_right_neg] at h3
    exact h3
  have hvadd_neg : vadd u0 (vneg u0) = vzero := by
    unfold vadd vneg vzero; rw [f_add_right_neg, f_add_right_neg, f_add_right_neg]
  have hQ0 : D.hQ vzero = 0 := by
    have h := D.hQ_poshom 0 vzero (f_le_refl 0)
    have hz : smul (0 : K) (vzero : Vec3 K) = vzero := by
      unfold smul vzero; rw [f_mul_zero]
    rw [hz, f_zero_mul] at h; exact h
  have hR0 : D.hR vzero = 0 := by
    have h := D.hR_poshom 0 vzero (f_le_refl 0)
    have hz : smul (0 : K) (vzero : Vec3 K) = vzero := by
      unfold smul vzero; rw [f_mul_zero]
    rw [hz, f_zero_mul] at h; exact h
  have hlam_nonneg : (0 : K) ≤ lam := by
    have h1 : (0 : K) ≤ D.hQ u0 + D.hQ (vneg u0) := by
      rw [← hQ0, ← hvadd_neg]; exact D.hQ_subadd u0 (vneg u0)
    rw [hQ_all u0, hQ_all (vneg u0), dot_vneg_left,
        f_add_comm_four (lam * hP P u0) (dot u0 t) (lam * hP P (vneg u0)) (-(dot u0 t)),
        f_add_right_neg, f_add_zero, ← f_left_distrib] at h1
    rcases f_lt_total (0 : K) lam with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have hneg := f_mul_neg_of_pos_of_neg hwidth_pos h
      rw [f_mul_comm] at hneg
      exact False.elim (f_lt_irrefl 0 (f_lt_of_le_of_lt h1 hneg))
  have hlam_le_one : lam ≤ 1 := by
    have h1 : (0 : K) ≤ D.hR u0 + D.hR (vneg u0) := by
      rw [← hR0, ← hvadd_neg]; exact D.hR_subadd u0 (vneg u0)
    rw [hR_all u0, hR_all (vneg u0), dot_vneg_left,
        f_sub_eq_add_neg ((1 - lam) * hP P u0), f_sub_eq_add_neg ((1 - lam) * hP P (vneg u0)),
        f_neg_neg,
        f_add_comm_four ((1 - lam) * hP P u0) (-(dot u0 t)) ((1 - lam) * hP P (vneg u0)) (dot u0 t),
        f_add_left_neg, f_add_zero, ← f_left_distrib] at h1
    rcases f_lt_total lam 1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have h1m_neg : (1 : K) - lam < 0 := by
        have h0 := f_add_lt_add_right (-lam) h
        rw [f_add_right_neg] at h0; exact h0
      have hneg := f_mul_neg_of_pos_of_neg hwidth_pos h1m_neg
      rw [f_mul_comm] at hneg
      exact False.elim (f_lt_irrefl 0 (f_lt_of_le_of_lt h1 hneg))
  exact ⟨lam, t, hlam_nonneg, hlam_le_one, hQ_all, hR_all⟩

end MainProof

/-! ## Section 6: Concrete Non-Vacuity Witness over Exact Rationals -/

section RationalWitness

structure QPair where
  num : Int
  den : Int
  den_pos : 0 < den

def QEquiv (a b : QPair) : Prop := a.num * b.den = b.num * a.den

private theorem qequiv_refl (a : QPair) : QEquiv a a := rfl
private theorem qequiv_symm {a b : QPair} (h : QEquiv a b) : QEquiv b a := h.symm
private theorem qequiv_trans {a b c : QPair} (h1 : QEquiv a b) (h2 : QEquiv b c) : QEquiv a c := by
  have hb : b.den ≠ 0 := Int.ne_of_gt b.den_pos
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

def QSetoid : Setoid QPair := ⟨QEquiv, ⟨qequiv_refl, qequiv_symm, qequiv_trans⟩⟩

def RatQ : Type := Quotient QSetoid

def mkQ (n d : Int) (hd : 0 < d) : RatQ := Quotient.mk QSetoid ⟨n, d, hd⟩
def ofIntQ (n : Int) : RatQ := mkQ n 1 (by decide)

private theorem qmul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

def qAdd : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => mkQ (a.num * b.den + b.num * a.den) (a.den * b.den) (qmul_pos a.den_pos b.den_pos))
    (by
      intro a1 b1 a2 b2 ha hb
      apply Quotient.sound
      change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
             (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
      have ha' : a1.num * a2.den = a2.num * a1.den := ha
      have hb' : b1.num * b2.den = b2.num * b1.den := hb
      rw [Int.add_mul, Int.add_mul]
      have t1 : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
        calc (a1.num * b1.den) * (a2.den * b2.den)
            = (a1.num * a2.den) * (b1.den * b2.den) := by
                rw [Int.mul_assoc, ← Int.mul_assoc b1.den a2.den b2.den,
                    Int.mul_comm b1.den a2.den, Int.mul_assoc a2.den b1.den b2.den, ← Int.mul_assoc]
          _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha']
          _ = (a2.num * b2.den) * (a1.den * b1.den) := by
                rw [Int.mul_assoc, ← Int.mul_assoc a1.den b1.den b2.den,
                    Int.mul_comm (a1.den * b1.den) b2.den, ← Int.mul_assoc]
      have t2 : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
        calc (b1.num * a1.den) * (a2.den * b2.den)
            = (b1.num * b2.den) * (a1.den * a2.den) := by
                rw [Int.mul_assoc, Int.mul_comm a2.den b2.den, ← Int.mul_assoc a1.den b2.den a2.den,
                    Int.mul_comm a1.den b2.den, Int.mul_assoc b2.den a1.den a2.den, ← Int.mul_assoc]
          _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb']
          _ = (b2.num * a2.den) * (a1.den * b1.den) := by
                rw [Int.mul_assoc, Int.mul_comm a1.den a2.den, ← Int.mul_assoc b1.den a2.den a1.den,
                    Int.mul_comm b1.den a2.den, Int.mul_assoc a2.den b1.den a1.den,
                    Int.mul_comm b1.den a1.den, ← Int.mul_assoc]
      rw [t1, t2])

def qNeg : RatQ → RatQ :=
  Quotient.lift
    (fun a => mkQ (-a.num) a.den a.den_pos)
    (by
      intro a b hab
      apply Quotient.sound
      change (-a.num) * b.den = (-b.num) * a.den
      rw [Int.neg_mul, Int.neg_mul, hab])

def qMul : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => mkQ (a.num * b.num) (a.den * b.den) (qmul_pos a.den_pos b.den_pos))
    (by
      intro a1 b1 a2 b2 ha hb
      apply Quotient.sound
      change (a1.num * b1.num) * (a2.den * b2.den) = (a2.num * b2.num) * (a1.den * b1.den)
      have ha' : a1.num * a2.den = a2.num * a1.den := ha
      have hb' : b1.num * b2.den = b2.num * b1.den := hb
      calc (a1.num * b1.num) * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.num * b2.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc b1.num a2.den b2.den,
                  Int.mul_comm b1.num a2.den, Int.mul_assoc a2.den b1.num b2.den, ← Int.mul_assoc]
        _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha', hb']
        _ = (a2.num * b2.num) * (a1.den * b1.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc a1.den b2.num b1.den,
                  Int.mul_comm a1.den b2.num, Int.mul_assoc b2.num a1.den b1.den, ← Int.mul_assoc])

def qInvPair (a : QPair) : QPair :=
  if h1 : 0 < a.num then ⟨a.den, a.num, h1⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, Int.neg_pos_of_neg h2⟩
  else ⟨0, 1, by decide⟩

def qInv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk QSetoid (qInvPair a))
    (by
      intro a b hab
      apply Quotient.sound
      have hab' : a.num * b.den = b.num * a.den := hab
      unfold qInvPair
      split
      · rename_i ha_pos
        have hb_pos : 0 < b.num := by
          have h1 : 0 * a.den < b.num * a.den := by
            rw [Int.zero_mul, ← hab']; exact Int.mul_pos ha_pos b.den_pos
          exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt a.den_pos)
        simp only [hb_pos, dite_true]
        change a.den * b.num = b.den * a.num
        rw [Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, hab']
      · rename_i ha_not_pos
        split
        · rename_i ha_neg
          have hb_neg : b.num < 0 := by
            have h1 : b.num * a.den < 0 * a.den := by
              rw [Int.zero_mul, ← hab']
              exact Int.mul_neg_of_neg_of_pos ha_neg b.den_pos
            exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt a.den_pos)
          have hb_not_pos : ¬ (0 < b.num) := by omega
          simp only [hb_not_pos, hb_neg, dite_false, dite_true]
          change (-a.den) * (-b.num) = (-b.den) * (-a.num)
          rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, hab']
        · rename_i ha_not_neg
          have ha0 : a.num = 0 := by omega
          have hb0 : b.num = 0 := by
            rw [ha0, Int.zero_mul] at hab'
            have h := Int.mul_eq_zero.mp hab'.symm
            exact h.resolve_right (Int.ne_of_gt a.den_pos)
          have hb1 : ¬ (0 < b.num) := by omega
          have hb2 : ¬ (b.num < 0) := by omega
          simp only [hb1, hb2, dite_false]
          rfl)

def qLt : RatQ → RatQ → Prop :=
  Quotient.lift₂ (fun a b => a.num * b.den < b.num * a.den)
    (by
      intro a1 b1 a2 b2 ha hb
      apply propext
      have ha' : a1.num * a2.den = a2.num * a1.den := ha
      have hb' : b1.num * b2.den = b2.num * b1.den := hb
      have hpos1 : 0 < a2.den * b2.den := Int.mul_pos a2.den_pos b2.den_pos
      have hpos2 : 0 < a1.den * b1.den := Int.mul_pos a1.den_pos b1.den_pos
      have hlhs : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
        calc (a1.num * b1.den) * (a2.den * b2.den)
            = (a1.num * a2.den) * (b1.den * b2.den) := by
                rw [Int.mul_assoc, ← Int.mul_assoc b1.den a2.den b2.den,
                    Int.mul_comm b1.den a2.den, Int.mul_assoc a2.den b1.den b2.den, ← Int.mul_assoc]
          _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha']
          _ = (a2.num * b2.den) * (a1.den * b1.den) := by
                rw [Int.mul_assoc, ← Int.mul_assoc a1.den b1.den b2.den,
                    Int.mul_comm (a1.den * b1.den) b2.den, ← Int.mul_assoc]
      have hrhs : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
        calc (b1.num * a1.den) * (a2.den * b2.den)
            = (b1.num * b2.den) * (a1.den * a2.den) := by
                rw [Int.mul_assoc, Int.mul_comm a2.den b2.den, ← Int.mul_assoc a1.den b2.den a2.den,
                    Int.mul_comm a1.den b2.den, Int.mul_assoc b2.den a1.den a2.den, ← Int.mul_assoc]
          _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb']
          _ = (b2.num * a2.den) * (a1.den * b1.den) := by
                rw [Int.mul_assoc, Int.mul_comm a1.den a2.den, ← Int.mul_assoc b1.den a2.den a1.den,
                    Int.mul_comm b1.den a2.den, Int.mul_assoc a2.den b1.den a1.den,
                    Int.mul_comm b1.den a1.den, ← Int.mul_assoc]
      constructor
      · intro hlt
        have h1 : (a1.num * b1.den) * (a2.den * b2.den) < (b1.num * a1.den) * (a2.den * b2.den) :=
          Int.mul_lt_mul_of_pos_right hlt hpos1
        rw [hlhs, hrhs] at h1
        exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hpos2)
      · intro hlt
        have h1 : (a2.num * b2.den) * (a1.den * b1.den) < (b2.num * a2.den) * (a1.den * b1.den) :=
          Int.mul_lt_mul_of_pos_right hlt hpos2
        rw [← hlhs, ← hrhs] at h1
        exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hpos1))

instance : OrderedField RatQ where
  zero := ofIntQ 0
  one := ofIntQ 1
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  lt := qLt
  add_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) * (x.den * (y.den * z.den)) =
           (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) * ((x.den * y.den) * z.den)
    rw [Int.mul_assoc x.den y.den z.den]
    congr 1
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    rw [Int.mul_assoc x.num y.den z.den, Int.mul_assoc y.num x.den z.den, Int.mul_comm x.den z.den,
        ← Int.mul_assoc y.num z.den x.den, Int.mul_comm x.den y.den,
        ← Int.mul_assoc z.num y.den x.den]
  add_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    change (x.num * y.den + y.num * x.den) * (y.den * x.den) =
           (y.num * x.den + x.num * y.den) * (x.den * y.den)
    rw [Int.add_comm (x.num * y.den), Int.mul_comm y.den x.den]
  zero_add := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den)
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_left_neg := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change ((-x.num) * x.den + x.num * x.den) * 1 = 0 * (x.den * x.den)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change ((x.num * y.num) * z.num) * (x.den * (y.den * z.den)) =
           (x.num * (y.num * z.num)) * ((x.den * y.den) * z.den)
    rw [Int.mul_assoc x.num y.num z.num, Int.mul_assoc x.den y.den z.den]
  mul_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    change (x.num * y.num) * (y.den * x.den) = (y.num * x.num) * (x.den * y.den)
    rw [Int.mul_comm x.num y.num, Int.mul_comm y.den x.den]
  one_mul := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change (1 * x.num) * x.den = x.num * (1 * x.den)
    rw [Int.one_mul, Int.one_mul]
  left_distrib := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
           ((x.num * y.num) * (x.den * z.den) + (x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have t1 : (x.num * (y.num * z.den)) * ((x.den * y.den) * (x.den * z.den)) =
              ((x.num * y.num) * (x.den * z.den)) * (x.den * (y.den * z.den)) := by
      have s1 : (x.num * (y.num * z.den)) * ((x.den * y.den) * (x.den * z.den)) =
                ((x.num * y.num) * (x.den * z.den)) * (z.den * (x.den * y.den)) := by
        rw [← Int.mul_assoc x.num y.num z.den, Int.mul_assoc (x.num * y.num) z.den,
            Int.mul_comm (x.den * y.den) (x.den * z.den),
            ← Int.mul_assoc z.den (x.den * z.den), Int.mul_comm z.den (x.den * z.den),
            Int.mul_assoc (x.den * z.den) z.den, ← Int.mul_assoc]
      rw [s1]; congr 1
      rw [Int.mul_comm z.den (x.den * y.den), Int.mul_assoc]
    have t2 : (x.num * (z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
              ((x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den)) := by
      have s2 : (x.num * (z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
                ((x.num * z.num) * (x.den * y.den)) * (y.den * (x.den * z.den)) := by
        rw [← Int.mul_assoc x.num z.num y.den, Int.mul_assoc (x.num * z.num) y.den,
            ← Int.mul_assoc y.den (x.den * y.den), Int.mul_comm y.den (x.den * y.den),
            Int.mul_assoc (x.den * y.den) y.den, ← Int.mul_assoc]
      rw [s2]; congr 1
      rw [← Int.mul_assoc y.den x.den z.den, Int.mul_comm y.den x.den, Int.mul_assoc]
    rw [t1, t2]
  zero_ne_one := by
    intro h
    have h' : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega
  mul_inv_cancel := by
    intro a ha
    refine Quotient.inductionOn a (fun x hx => ?_) ha
    have hx0 : x.num ≠ 0 := by
      intro h0
      apply hx
      apply Quotient.sound
      change x.num * 1 = 0 * x.den
      rw [h0, Int.zero_mul, Int.zero_mul]
    apply Quotient.sound
    change (x.num * (qInvPair x).num) * 1 = 1 * (x.den * (qInvPair x).den)
    unfold qInvPair
    split
    · change (x.num * x.den) * 1 = 1 * (x.den * x.num)
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · rename_i h1
      have h2 : x.num < 0 := by omega
      simp only [h2, dite_true]
      change (x.num * (-x.den)) * 1 = 1 * (x.den * (-x.num))
      rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]
  lt_irrefl := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    exact Int.lt_irrefl _
  lt_trans := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z hxy hyz => ?_)
    have h1 : (x.num * y.den) * z.den < (y.num * x.den) * z.den :=
      Int.mul_lt_mul_of_pos_right hxy z.den_pos
    have h2 : (y.num * z.den) * x.den < (z.num * y.den) * x.den :=
      Int.mul_lt_mul_of_pos_right hyz x.den_pos
    have hm : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by
      rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
    rw [hm] at h1
    have h3 : (x.num * y.den) * z.den < (z.num * y.den) * x.den := Int.lt_trans h1 h2
    have hl : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by
      rw [Int.mul_assoc, Int.mul_comm y.den z.den, ← Int.mul_assoc]
    have hr : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by
      rw [Int.mul_assoc, Int.mul_comm y.den x.den, ← Int.mul_assoc]
    rw [hl, hr] at h3
    exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt y.den_pos)
  lt_total := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    rcases Int.lt_trichotomy (x.num * y.den) (y.num * x.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  add_lt_add_left := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z hxy => ?_)
    change (z.num * x.den + x.num * z.den) * (z.den * y.den) <
           (z.num * y.den + y.num * z.den) * (z.den * x.den)
    rw [Int.add_mul, Int.add_mul]
    have hcommon : (z.num * x.den) * (z.den * y.den) = (z.num * y.den) * (z.den * x.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x.den z.den y.den, Int.mul_comm x.den z.den,
          Int.mul_assoc z.den x.den y.den, Int.mul_comm x.den y.den,
          ← Int.mul_assoc z.den y.den x.den, Int.mul_comm z.den y.den,
          Int.mul_assoc y.den z.den x.den, ← Int.mul_assoc]
    rw [hcommon]
    apply Int.add_lt_add_left
    have hpos : 0 < z.den * z.den := Int.mul_pos z.den_pos z.den_pos
    have h1 : (x.num * y.den) * (z.den * z.den) < (y.num * x.den) * (z.den * z.den) :=
      Int.mul_lt_mul_of_pos_right hxy hpos
    have hl : (x.num * z.den) * (z.den * y.den) = (x.num * y.den) * (z.den * z.den) := by
      rw [Int.mul_assoc, Int.mul_comm z.den y.den, ← Int.mul_assoc z.den y.den z.den,
          Int.mul_comm z.den y.den, Int.mul_assoc y.den z.den z.den, ← Int.mul_assoc]
    have hr : (y.num * z.den) * (z.den * x.den) = (y.num * x.den) * (z.den * z.den) := by
      rw [Int.mul_assoc, Int.mul_comm z.den x.den, ← Int.mul_assoc z.den x.den z.den,
          Int.mul_comm z.den x.den, Int.mul_assoc x.den z.den z.den, ← Int.mul_assoc]
    rw [hl, hr]
    exact h1
  mul_pos := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_)
    change 0 * (x.den * y.den) < (x.num * y.num) * 1
    have hx' : 0 < x.num := by
      change 0 * x.den < x.num * 1 at hx; omega
    have hy' : 0 < y.num := by
      change 0 * y.den < y.num * 1 at hy; omega
    rw [Int.zero_mul, Int.mul_one]
    exact Int.mul_pos hx' hy'

private def vQ (x y z : Int) : Vec3 RatQ := ⟨ofIntQ x, ofIntQ y, ofIntQ z⟩

private theorem ofIntQ_add (a b : Int) : ofIntQ a + ofIntQ b = ofIntQ (a + b) := by
  apply Quotient.sound
  change (a * 1 + b * 1) * 1 = (a + b) * (1 * 1)
  omega

private theorem ofIntQ_mul (a b : Int) : ofIntQ a * ofIntQ b = ofIntQ (a * b) := by
  apply Quotient.sound
  change (a * b) * 1 = (a * b) * (1 * 1)
  omega

private theorem ofIntQ_lt {a b : Int} (h : a < b) : ofIntQ a < ofIntQ b := by
  change a * 1 < b * 1
  omega

private theorem dot_vQ (ax ay az bx by_ bz : Int) :
    dot (vQ ax ay az) (vQ bx by_ bz) = ofIntQ (ax * bx + ay * by_ + az * bz) := by
  unfold dot vQ
  rw [ofIntQ_mul, ofIntQ_mul, ofIntQ_mul, ofIntQ_add, ofIntQ_add]

/-- Explicit integer-coordinate strictly convex realization of FFS3 over RatQ. -/
def ffs3WitnessVInt (j : Fin 9) : Int × Int × Int :=
  match j.val with
  | 0 => (-24,   24,   0)
  | 1 => ( 24,   24,   0)
  | 2 => ( 24,  -24,   0)
  | 3 => (-24,  -24,   0)
  | 4 => (-16,    8,   8)
  | 5 => ( 12,   16,  12)
  | 6 => ( 16,   -8,   8)
  | 7 => (-12,  -16,  12)
  | _ => (  0,    0,  15)

def ffs3WitnessNInt (f : Fin 9) : Int × Int × Int :=
  match f.val with
  | 0 => (  0,    0,  -1)
  | 1 => (  0,    3,   2)
  | 2 => ( -2,    3,   8)
  | 3 => ( -1,    0,   1)
  | 4 => (-34,    9,  88)
  | 5 => ( 34,   -9,  88)
  | 6 => (  1,    0,   1)
  | 7 => (  2,   -3,   8)
  | _ => (  0,   -3,   2)

def ffs3WitnessHInt (f : Fin 9) : Int :=
  match f.val with
  | 0 => 0
  | 1 => 72
  | 2 => 120
  | 3 => 24
  | 4 => 1320
  | 5 => 1320
  | 6 => 24
  | 7 => 120
  | _ => 72

def ffs3WitnessDotInt (f j : Fin 9) : Int :=
  let (nx, ny, nz) := ffs3WitnessNInt f
  let (vx, vy, vz) := ffs3WitnessVInt j
  nx * vx + ny * vy + nz * vz

def ffs3WitnessV (j : Fin 9) : Vec3 RatQ :=
  let (x, y, z) := ffs3WitnessVInt j; vQ x y z

def ffs3WitnessN (f : Fin 9) : Vec3 RatQ :=
  let (x, y, z) := ffs3WitnessNInt f; vQ x y z

def ffs3WitnessH (f : Fin 9) : RatQ := ofIntQ (ffs3WitnessHInt f)

private theorem ffs3Witness_dot_eq (f j : Fin 9) :
    dot (ffs3WitnessN f) (ffs3WitnessV j) = ofIntQ (ffs3WitnessDotInt f j) := by
  unfold ffs3WitnessN ffs3WitnessV ffs3WitnessDotInt
  exact dot_vQ _ _ _ _ _ _

private theorem ffs3Witness_on_int :
    ∀ f j : Fin 9, ffs3Incident f j = true → ffs3WitnessDotInt f j = ffs3WitnessHInt f := by
  decide

private theorem ffs3Witness_off_int :
    ∀ f j : Fin 9, ffs3Incident f j = false → ffs3WitnessDotInt f j < ffs3WitnessHInt f := by
  decide

def ffs3Witness : FFS3Realization RatQ where
  v := ffs3WitnessV
  n := ffs3WitnessN
  h := ffs3WitnessH
  on_facet := fun f j hinc => by
    rw [ffs3Witness_dot_eq, ffs3Witness_on_int f j hinc]; rfl
  off_facet := fun f j hinc => by
    rw [ffs3Witness_dot_eq]; exact ofIntQ_lt (ffs3Witness_off_int f j hinc)

/-- Non-vacuity corollary: our explicit rational FFS3 polytope is Minkowski indecomposable. -/
theorem ffs3Witness_indecomposable (D : MinkowskiSummands ffs3Witness) :
    ∃ (lam : RatQ) (t : Vec3 RatQ),
      (0 : RatQ) ≤ lam ∧ lam ≤ 1 ∧
      (∀ u : Vec3 RatQ, D.hQ u = lam * hP ffs3Witness u + dot u t) ∧
      (∀ u : Vec3 RatQ, D.hR u = (1 - lam) * hP ffs3Witness u - dot u t) :=
  ffs3_every_realization_indecomposable ffs3Witness D

end RationalWitness

end FFS3

#print axioms FFS3.ffs3_every_realization_indecomposable
#print axioms FFS3.ffs3Witness_indecomposable
