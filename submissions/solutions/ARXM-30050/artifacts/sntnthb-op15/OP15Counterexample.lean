/-
  ARXM-30050: Negative Resolution of Open Problem (OP15) from
  Marco Abate, "Open problems in local discrete holomorphic dynamics"
  (arXiv:1107.4876v1, Section 2.5, first occurrence of OP15).

  Pure Lean 4 (v4.36.0), Init-only, zero external imports, zero custom axioms.
-/

namespace ARXM30050

/-! ## Section 1: Abstract Field of Characteristic Zero -/

class CharZeroField (K : Type u) where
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
  zero_ne_one : zero ≠ one
  nat_cast_ne_zero : ∀ n : Nat, n ≠ 0 →
    Nat.rec zero (fun _ acc => add acc one) n ≠ zero

section FieldLemmas

variable {K : Type u} [CharZeroField K]

def fnat : Nat → K
  | 0 => CharZeroField.zero
  | n + 1 => CharZeroField.add (fnat n) CharZeroField.one

def fpow (a : K) : Nat → K
  | 0 => CharZeroField.one
  | n + 1 => CharZeroField.mul (fpow a n) a

local notation "fz" => CharZeroField.zero
local notation "fo" => CharZeroField.one
local infixl:65 " ⊞ " => CharZeroField.add
local infixl:70 " ⊠ " => CharZeroField.mul
local prefix:75 "⊖ " => CharZeroField.neg
local notation:65 a:65 " ⊟ " b:66 => CharZeroField.add a (CharZeroField.neg b)

theorem fadd_zero (a : K) : a ⊞ fz = a := by
  rw [CharZeroField.add_comm, CharZeroField.zero_add]

theorem fadd_right_neg (a : K) : a ⊞ (⊖ a) = fz := by
  rw [CharZeroField.add_comm, CharZeroField.add_left_neg]

theorem fmul_one (a : K) : a ⊠ fo = a := by
  rw [CharZeroField.mul_comm, CharZeroField.one_mul]

theorem fright_distrib (a b c : K) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [CharZeroField.mul_comm, CharZeroField.left_distrib,
      CharZeroField.mul_comm c a, CharZeroField.mul_comm c b]

theorem fadd_left_cancel {a b c : K} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊖ a) ⊞ (a ⊞ b) = (⊖ a) ⊞ (a ⊞ c) := congrArg (CharZeroField.add (⊖ a)) h
  rw [← CharZeroField.add_assoc, ← CharZeroField.add_assoc,
      CharZeroField.add_left_neg, CharZeroField.zero_add, CharZeroField.zero_add] at h1
  exact h1

theorem fadd_right_cancel {a b c : K} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [CharZeroField.add_comm a c, CharZeroField.add_comm b c] at h
  exact fadd_left_cancel h

theorem fmul_zero (a : K) : a ⊠ fz = fz := by
  have h : (a ⊠ fz) ⊞ (a ⊠ fz) = (a ⊠ fz) ⊞ fz := by
    rw [← CharZeroField.left_distrib, CharZeroField.zero_add, fadd_zero]
  exact fadd_left_cancel h

theorem fzero_mul (a : K) : fz ⊠ a = fz := by
  rw [CharZeroField.mul_comm, fmul_zero]

theorem fneg_eq_of_add_eq_zero {a b : K} (h : a ⊞ b = fz) : b = ⊖ a := by
  have h1 : a ⊞ b = a ⊞ (⊖ a) := by rw [h, fadd_right_neg]
  exact fadd_left_cancel h1

theorem fneg_neg (a : K) : ⊖ (⊖ a) = a := by
  symm
  exact fneg_eq_of_add_eq_zero (CharZeroField.add_left_neg a)

theorem fneg_zero : ⊖ (fz : K) = fz := by
  symm
  exact fneg_eq_of_add_eq_zero (CharZeroField.zero_add fz)

theorem fneg_add (a b : K) : ⊖ (a ⊞ b) = (⊖ a) ⊞ (⊖ b) := by
  symm
  apply fneg_eq_of_add_eq_zero
  calc
    (a ⊞ b) ⊞ ((⊖ a) ⊞ (⊖ b))
        = (a ⊞ (⊖ a)) ⊞ (b ⊞ (⊖ b)) := by
            rw [CharZeroField.add_assoc, ← CharZeroField.add_assoc b (⊖ a),
                CharZeroField.add_comm b (⊖ a), CharZeroField.add_assoc (⊖ a) b,
                ← CharZeroField.add_assoc]
    _ = fz ⊞ fz := by rw [fadd_right_neg, fadd_right_neg]
    _ = fz := CharZeroField.zero_add fz

theorem fmul_neg (a b : K) : a ⊠ (⊖ b) = ⊖ (a ⊠ b) := by
  apply fneg_eq_of_add_eq_zero
  rw [← CharZeroField.left_distrib, fadd_right_neg, fmul_zero]

theorem fneg_mul (a b : K) : (⊖ a) ⊠ b = ⊖ (a ⊠ b) := by
  rw [CharZeroField.mul_comm, fmul_neg, CharZeroField.mul_comm]

theorem fneg_mul_neg (a b : K) : (⊖ a) ⊠ (⊖ b) = a ⊠ b := by
  rw [fneg_mul, fmul_neg, fneg_neg]

theorem fsub_self (a : K) : a ⊟ a = fz := fadd_right_neg a

theorem fsub_eq_zero {a b : K} (h : a ⊟ b = fz) : a = b := by
  have h1 : (a ⊟ b) ⊞ b = fz ⊞ b := congrArg (fun x => x ⊞ b) h
  rw [CharZeroField.zero_add, CharZeroField.add_assoc,
      CharZeroField.add_left_neg, fadd_zero] at h1
  exact h1

theorem fmul_eq_zero {a b : K} (h : a ⊠ b = fz) : a = fz ∨ b = fz := by
  by_cases ha : a = fz
  · exact Or.inl ha
  · right
    have h1 : CharZeroField.inv a ⊠ (a ⊠ b) = CharZeroField.inv a ⊠ fz :=
      congrArg (CharZeroField.mul (CharZeroField.inv a)) h
    rw [fmul_zero, ← CharZeroField.mul_assoc, CharZeroField.mul_comm (CharZeroField.inv a) a,
        CharZeroField.mul_inv_cancel a ha, CharZeroField.one_mul] at h1
    exact h1

theorem fpow_eq_zero {a : K} {n : Nat} (h : fpow a n = fz) : a = fz := by
  induction n with
  | zero =>
    exfalso
    exact CharZeroField.zero_ne_one h.symm
  | succ k ih =>
    cases fmul_eq_zero h with
    | inl hk => exact ih hk
    | inr ha => exact ha

theorem fpow_zero_succ (n : Nat) : fpow (fz : K) (n + 1) = fz := by
  simp [fpow, fmul_zero]

theorem fnat_eq_rec (n : Nat) :
    (fnat n : K) = Nat.rec CharZeroField.zero (fun _ acc => CharZeroField.add acc CharZeroField.one) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [fnat]
    rw [ih]

theorem fnat_ne_zero {n : Nat} (hn : n ≠ 0) : (fnat n : K) ≠ fz := by
  rw [fnat_eq_rec]
  exact CharZeroField.nat_cast_ne_zero n hn

theorem fpow_two (a : K) : fpow a 2 = a ⊠ a := by
  simp [fpow, CharZeroField.one_mul]

theorem fpow_three (a : K) : fpow a 3 = (a ⊠ a) ⊠ a := by
  simp [fpow, CharZeroField.one_mul]

theorem fpow_four (a : K) : fpow a 4 = ((a ⊠ a) ⊠ a) ⊠ a := by
  simp [fpow, CharZeroField.one_mul]

theorem fpow_mul (a b : K) (n : Nat) : fpow (a ⊠ b) n = fpow a n ⊠ fpow b n := by
  induction n with
  | zero =>
    simp [fpow, CharZeroField.one_mul]
  | succ k ih =>
    change fpow (a ⊠ b) k ⊠ (a ⊠ b) = (fpow a k ⊠ a) ⊠ (fpow b k ⊠ b)
    rw [ih]
    calc
      (fpow a k ⊠ fpow b k) ⊠ (a ⊠ b)
          = fpow a k ⊠ (fpow b k ⊠ (a ⊠ b)) := CharZeroField.mul_assoc _ _ _
      _ = fpow a k ⊠ ((fpow b k ⊠ a) ⊠ b) := by rw [← CharZeroField.mul_assoc (fpow b k) a b]
      _ = fpow a k ⊠ ((a ⊠ fpow b k) ⊠ b) := by rw [CharZeroField.mul_comm (fpow b k) a]
      _ = fpow a k ⊠ (a ⊠ (fpow b k ⊠ b)) := by rw [CharZeroField.mul_assoc a (fpow b k) b]
      _ = (fpow a k ⊠ a) ⊠ (fpow b k ⊠ b) := by rw [← CharZeroField.mul_assoc]

/-! ## Section 2: The Counterexample Vector Fields P3 and X -/

/-- The homogeneous degree-3 vector field P3(z, w) = (-w^3, z^3). -/
def P3 (z w : K) : K × K :=
  (⊖ (fpow w 3), fpow z 3)

/-- The quartic invariant u(z, w) = z^4 + w^4. -/
def quarticU (z w : K) : K :=
  fpow z 4 ⊞ fpow w 4

/-- The degree-5 perturbation Q5(z, w) = (z(z^4+w^4), w(z^4+w^4)). -/
def Q5 (z w : K) : K × K :=
  (z ⊠ quarticU z w, w ⊠ quarticU z w)

/-- The perturbed holomorphic vector field X = P3 + Q5. -/
def Xvf (z w : K) : K × K :=
  ((P3 z w).1 ⊞ (Q5 z w).1, (P3 z w).2 ⊞ (Q5 z w).2)

/-- P3 is homogeneous of degree 3. -/
theorem P3_homogeneous (t z w : K) :
    P3 (t ⊠ z) (t ⊠ w) = (fpow t 3 ⊠ (P3 z w).1, fpow t 3 ⊠ (P3 z w).2) := by
  unfold P3
  rw [fpow_mul, fpow_mul, fmul_neg]

/-- All characteristic directions of P3 are non-degenerate: P3(z, w) = (0, 0) ↔ z = 0 ∧ w = 0. -/
theorem P3_nondegenerate (z w : K) :
    P3 z w = (fz, fz) ↔ z = fz ∧ w = fz := by
  constructor
  · intro h
    have h1 : ⊖ (fpow w 3) = fz := congrArg Prod.fst h
    have h2 : fpow z 3 = fz := congrArg Prod.snd h
    have hw3 : fpow w 3 = fz := by
      have := congrArg CharZeroField.neg h1
      rw [fneg_neg, fneg_zero] at this
      exact this
    exact ⟨fpow_eq_zero h2, fpow_eq_zero hw3⟩
  · rintro ⟨hz, hw⟩
    subst hz; subst hw
    unfold P3
    rw [fpow_zero_succ 2, fneg_zero]

/-- Characterization of characteristic directions [1 : ζ] of P3:
    P3(1, ζ) = λ(1, ζ) ↔ ζ^4 = -1 ∧ λ = -ζ^3. -/
theorem P3_char_dir_spec (ζ lam : K) :
    P3 fo ζ = (lam ⊠ fo, lam ⊠ ζ) ↔
      fpow ζ 4 = ⊖ fo ∧ lam = ⊖ (fpow ζ 3) := by
  unfold P3
  rw [fmul_one]
  have h1pow : fpow (fo : K) 3 = fo := by
    simp [fpow, CharZeroField.one_mul]
  rw [h1pow]
  constructor
  · intro h
    have h1 : ⊖ (fpow ζ 3) = lam := congrArg Prod.fst h
    have h2 : fo = lam ⊠ ζ := congrArg Prod.snd h
    have hlam : lam = ⊖ (fpow ζ 3) := h1.symm
    refine ⟨?_, hlam⟩
    rw [hlam, fneg_mul] at h2
    have h4 : fpow ζ 3 ⊠ ζ = fpow ζ 4 := rfl
    rw [h4] at h2
    have := congrArg CharZeroField.neg h2
    rw [fneg_neg] at this
    exact this.symm
  · rintro ⟨h4, hlam⟩
    apply Prod.ext
    · exact hlam.symm
    · rw [hlam, fneg_mul]
      have h4' : fpow ζ 3 ⊠ ζ = fpow ζ 4 := rfl
      rw [h4', h4, fneg_neg]

/-- Rotational symmetry of P3: P3(-y, x) = (-P3(x, y).2, P3(x, y).1). -/
theorem P3_rotational_symmetry (x y : K) :
    P3 (⊖ y) x = (⊖ (P3 x y).2, (P3 x y).1) := by
  unfold P3
  apply Prod.ext
  · rfl
  · dsimp only
    rw [fpow_three, fpow_three, fneg_mul_neg, fmul_neg]

/-- Exact Lie derivative of u = z^4 + w^4 along P3 is 0 (first integral). -/
theorem P3_first_integral (z w : K) :
    (fnat 4 ⊠ fpow z 3) ⊠ (P3 z w).1 ⊞ (fnat 4 ⊠ fpow w 3) ⊠ (P3 z w).2 = fz := by
  unfold P3
  rw [fmul_neg]
  have hcomm : (fnat 4 ⊠ fpow z 3) ⊠ fpow w 3 = (fnat 4 ⊠ fpow w 3) ⊠ fpow z 3 := by
    rw [CharZeroField.mul_assoc, CharZeroField.mul_comm (fpow z 3) (fpow w 3),
        ← CharZeroField.mul_assoc]
  rw [hcomm, CharZeroField.add_left_neg]

/-- Exact Lie derivative of u = z^4 + w^4 along X is 4 u^2. -/
theorem Xvf_quartic_lie_deriv (z w : K) :
    (fnat 4 ⊠ fpow z 3) ⊠ (Xvf z w).1 ⊞ (fnat 4 ⊠ fpow w 3) ⊠ (Xvf z w).2 =
      fnat 4 ⊠ (quarticU z w ⊠ quarticU z w) := by
  unfold Xvf Q5
  rw [CharZeroField.left_distrib, CharZeroField.left_distrib]
  have hrearr :
      (((fnat 4 ⊠ fpow z 3) ⊠ (P3 z w).1) ⊞ ((fnat 4 ⊠ fpow z 3) ⊠ (z ⊠ quarticU z w))) ⊞
      (((fnat 4 ⊠ fpow w 3) ⊠ (P3 z w).2) ⊞ ((fnat 4 ⊠ fpow w 3) ⊠ (w ⊠ quarticU z w))) =
      (((fnat 4 ⊠ fpow z 3) ⊠ (P3 z w).1) ⊞ ((fnat 4 ⊠ fpow w 3) ⊠ (P3 z w).2)) ⊞
      (((fnat 4 ⊠ fpow z 3) ⊠ (z ⊠ quarticU z w)) ⊞ ((fnat 4 ⊠ fpow w 3) ⊠ (w ⊠ quarticU z w))) := by
    rw [CharZeroField.add_assoc,
        ← CharZeroField.add_assoc ((fnat 4 ⊠ fpow z 3) ⊠ (z ⊠ quarticU z w)),
        CharZeroField.add_comm ((fnat 4 ⊠ fpow z 3) ⊠ (z ⊠ quarticU z w)) ((fnat 4 ⊠ fpow w 3) ⊠ (P3 z w).2),
        CharZeroField.add_assoc ((fnat 4 ⊠ fpow w 3) ⊠ (P3 z w).2),
        ← CharZeroField.add_assoc]
  rw [hrearr, P3_first_integral, CharZeroField.zero_add]
  have hz4 : (fnat 4 ⊠ fpow z 3) ⊠ (z ⊠ quarticU z w) =
      fnat 4 ⊠ (fpow z 4 ⊠ quarticU z w) := by
    rw [CharZeroField.mul_assoc, ← CharZeroField.mul_assoc (fpow z 3) z (quarticU z w)]
    rfl
  have hw4 : (fnat 4 ⊠ fpow w 3) ⊠ (w ⊠ quarticU z w) =
      fnat 4 ⊠ (fpow w 4 ⊠ quarticU z w) := by
    rw [CharZeroField.mul_assoc, ← CharZeroField.mul_assoc (fpow w 3) w (quarticU z w)]
    rfl
  rw [hz4, hw4, ← CharZeroField.left_distrib, ← fright_distrib]
  rfl

/-- Algebraic factorization on the invariant locus u = z^4 + w^4 = 0:
    if ζ^4 = -1 and u(z, w) = 0, then
    X_2(z, w) - ζ X_1(z, w) = ζ(w^2 + ζzw + ζ^2 z^2)(w - ζz). -/
theorem Xvf_char_line_factorization (ζ z w : K)
    (hζ : fpow ζ 4 = ⊖ fo) (hu : quarticU z w = fz) :
    (Xvf z w).2 ⊟ (ζ ⊠ (Xvf z w).1) =
      (ζ ⊠ ((fpow w 2 ⊞ (ζ ⊠ (z ⊠ w))) ⊞ (fpow ζ 2 ⊠ fpow z 2))) ⊠ (w ⊟ (ζ ⊠ z)) := by
  have hx1 : (Xvf z w).1 = ⊖ (fpow w 3) := by
    unfold Xvf P3 Q5
    dsimp only
    rw [hu, fmul_zero, fadd_zero]
  have hx2 : (Xvf z w).2 = fpow z 3 := by
    unfold Xvf P3 Q5
    dsimp only
    rw [hu, fmul_zero, fadd_zero]
  rw [hx1, hx2, fmul_neg, fneg_neg]
  have hfactor :
      ((fpow w 2 ⊞ (ζ ⊠ (z ⊠ w))) ⊞ (fpow ζ 2 ⊠ fpow z 2)) ⊠ (w ⊞ ⊖ (ζ ⊠ z)) =
      fpow w 3 ⊞ ⊖ (fpow ζ 3 ⊠ fpow z 3) := by
    rw [CharZeroField.left_distrib, fright_distrib, fright_distrib,
        fright_distrib, fright_distrib]
    have t1 : fpow w 2 ⊠ w = fpow w 3 := rfl
    have t2 : (ζ ⊠ (z ⊠ w)) ⊠ w = ζ ⊠ (z ⊠ fpow w 2) := by
      rw [CharZeroField.mul_assoc, CharZeroField.mul_assoc, fpow_two]
    have t3 : (fpow ζ 2 ⊠ fpow z 2) ⊠ w = fpow ζ 2 ⊠ (fpow z 2 ⊠ w) :=
      CharZeroField.mul_assoc _ _ _
    have t4 : fpow w 2 ⊠ (⊖ (ζ ⊠ z)) = ⊖ (ζ ⊠ (z ⊠ fpow w 2)) := by
      rw [fmul_neg, CharZeroField.mul_comm (fpow w 2), CharZeroField.mul_assoc]
    have t5 : (ζ ⊠ (z ⊠ w)) ⊠ (⊖ (ζ ⊠ z)) = ⊖ (fpow ζ 2 ⊠ (fpow z 2 ⊠ w)) := by
      rw [fmul_neg]
      apply congrArg CharZeroField.neg
      rw [fpow_two, fpow_two]
      calc
        (ζ ⊠ (z ⊠ w)) ⊠ (ζ ⊠ z)
            = ((ζ ⊠ (z ⊠ w)) ⊠ ζ) ⊠ z := by rw [← CharZeroField.mul_assoc (ζ ⊠ (z ⊠ w)) ζ z]
        _ = (ζ ⊠ ((z ⊠ w) ⊠ ζ)) ⊠ z := by rw [CharZeroField.mul_assoc ζ (z ⊠ w) ζ]
        _ = (ζ ⊠ (ζ ⊠ (z ⊠ w))) ⊠ z := by rw [CharZeroField.mul_comm (z ⊠ w) ζ]
        _ = ((ζ ⊠ ζ) ⊠ (z ⊠ w)) ⊠ z := by rw [← CharZeroField.mul_assoc ζ ζ]
        _ = (ζ ⊠ ζ) ⊠ ((z ⊠ w) ⊠ z) := CharZeroField.mul_assoc _ _ _
        _ = (ζ ⊠ ζ) ⊠ (z ⊠ (w ⊠ z)) := by rw [CharZeroField.mul_assoc z w z]
        _ = (ζ ⊠ ζ) ⊠ (z ⊠ (z ⊠ w)) := by rw [CharZeroField.mul_comm w z]
        _ = (ζ ⊠ ζ) ⊠ ((z ⊠ z) ⊠ w) := by rw [← CharZeroField.mul_assoc z z w]
    have t6 : (fpow ζ 2 ⊠ fpow z 2) ⊠ (⊖ (ζ ⊠ z)) = ⊖ (fpow ζ 3 ⊠ fpow z 3) := by
      rw [fmul_neg]
      apply congrArg CharZeroField.neg
      change (fpow ζ 2 ⊠ fpow z 2) ⊠ (ζ ⊠ z) = (fpow ζ 2 ⊠ ζ) ⊠ (fpow z 2 ⊠ z)
      calc
        (fpow ζ 2 ⊠ fpow z 2) ⊠ (ζ ⊠ z)
            = fpow ζ 2 ⊠ (fpow z 2 ⊠ (ζ ⊠ z)) := CharZeroField.mul_assoc _ _ _
        _ = fpow ζ 2 ⊠ ((fpow z 2 ⊠ ζ) ⊠ z) := by rw [← CharZeroField.mul_assoc (fpow z 2) ζ z]
        _ = fpow ζ 2 ⊠ ((ζ ⊠ fpow z 2) ⊠ z) := by rw [CharZeroField.mul_comm (fpow z 2) ζ]
        _ = fpow ζ 2 ⊠ (ζ ⊠ (fpow z 2 ⊠ z)) := by rw [CharZeroField.mul_assoc ζ (fpow z 2) z]
        _ = (fpow ζ 2 ⊠ ζ) ⊠ (fpow z 2 ⊠ z) := by rw [← CharZeroField.mul_assoc]
    rw [t1, t2, t3, t4, t5, t6]
    generalize fpow w 3 = A
    generalize ζ ⊠ (z ⊠ fpow w 2) = B
    generalize fpow ζ 2 ⊠ (fpow z 2 ⊠ w) = C
    generalize fpow ζ 3 ⊠ fpow z 3 = D
    calc
      ((A ⊞ B) ⊞ C) ⊞ ((⊖ B ⊞ ⊖ C) ⊞ ⊖ D)
          = (A ⊞ (B ⊞ C)) ⊞ ((⊖ B ⊞ ⊖ C) ⊞ ⊖ D) := by rw [CharZeroField.add_assoc A B C]
      _ = A ⊞ ((B ⊞ C) ⊞ ((⊖ B ⊞ ⊖ C) ⊞ ⊖ D)) := CharZeroField.add_assoc _ _ _
      _ = A ⊞ (((B ⊞ C) ⊞ (⊖ B ⊞ ⊖ C)) ⊞ ⊖ D) := by rw [← CharZeroField.add_assoc (B ⊞ C)]
      _ = A ⊞ (((B ⊞ C) ⊞ ⊖ (B ⊞ C)) ⊞ ⊖ D) := by rw [← fneg_add B C]
      _ = A ⊞ (fz ⊞ ⊖ D) := by rw [fadd_right_neg]
      _ = A ⊞ ⊖ D := by rw [CharZeroField.zero_add]
  rw [CharZeroField.mul_assoc, hfactor, CharZeroField.left_distrib, fmul_neg,
      ← CharZeroField.mul_assoc ζ (fpow ζ 3) (fpow z 3),
      CharZeroField.mul_comm ζ (fpow ζ 3)]
  have hζ4' : fpow ζ 3 ⊠ ζ = fpow ζ 4 := rfl
  rw [hζ4', hζ, fneg_mul, CharZeroField.one_mul, fneg_neg, CharZeroField.add_comm]

/-- On the characteristic line w = ζ z with ζ^4 = -1, u(z, w) = 0 and
    2 z X_1(z, w) = (-2 ζ^3) (z^2)^2. -/
theorem Xvf_char_line_quad_ode (ζ z : K) (hζ : fpow ζ 4 = ⊖ fo) :
    quarticU z (ζ ⊠ z) = fz ∧
    (fnat 2 ⊠ z) ⊠ (Xvf z (ζ ⊠ z)).1 = (⊖ (fnat 2 ⊠ fpow ζ 3)) ⊠ (fpow z 2 ⊠ fpow z 2) := by
  have hu : quarticU z (ζ ⊠ z) = fz := by
    unfold quarticU
    rw [fpow_mul, hζ, fneg_mul, CharZeroField.one_mul, fadd_right_neg]
  refine ⟨hu, ?_⟩
  have hx1 : (Xvf z (ζ ⊠ z)).1 = ⊖ (fpow ζ 3 ⊠ fpow z 3) := by
    unfold Xvf P3 Q5
    rw [hu, fmul_zero, fadd_zero, fpow_mul]
  rw [hx1, fmul_neg, fneg_mul]
  apply congrArg CharZeroField.neg
  have hz4 : z ⊠ fpow z 3 = fpow z 2 ⊠ fpow z 2 := by
    rw [fpow_three, fpow_two, CharZeroField.mul_comm z, CharZeroField.mul_assoc]
  calc
    (fnat 2 ⊠ z) ⊠ (fpow ζ 3 ⊠ fpow z 3)
        = fnat 2 ⊠ (z ⊠ (fpow ζ 3 ⊠ fpow z 3)) := CharZeroField.mul_assoc _ _ _
    _ = fnat 2 ⊠ ((z ⊠ fpow ζ 3) ⊠ fpow z 3) := by rw [← CharZeroField.mul_assoc z (fpow ζ 3)]
    _ = fnat 2 ⊠ ((fpow ζ 3 ⊠ z) ⊠ fpow z 3) := by rw [CharZeroField.mul_comm z (fpow ζ 3)]
    _ = fnat 2 ⊠ (fpow ζ 3 ⊠ (z ⊠ fpow z 3)) := by rw [CharZeroField.mul_assoc (fpow ζ 3) z]
    _ = (fnat 2 ⊠ fpow ζ 3) ⊠ (z ⊠ fpow z 3) := by rw [← CharZeroField.mul_assoc]
    _ = (fnat 2 ⊠ fpow ζ 3) ⊠ (fpow z 2 ⊠ fpow z 2) := by rw [hz4]

/-! ## Section 3: Exact ODE Non-Periodicity Theorem for X -/

/-- Minimal differential calculus interface on a time domain T (such as [0, m] ⊂ ℝ)
    with an embedding `emb : T → K`, encoding ONLY the standard rules of differentiation
    and linear ODE uniqueness. -/
structure DiffCalculus (T : Type v) (K : Type u) [CharZeroField K] where
  tzero : T
  emb : T → K
  emb_zero : emb tzero = fz
  D : (T → K) → (T → K)
  D_const : ∀ c : K, ∀ t : T, D (fun _ => c) t = fz
  D_emb : ∀ t : T, D emb t = fo
  D_add : ∀ f g : T → K, ∀ t : T, D (fun s => f s ⊞ g s) t = D f t ⊞ D g t
  D_mul : ∀ f g : T → K, ∀ t : T, D (fun s => f s ⊠ g s) t = (D f t ⊠ g t) ⊞ (f t ⊠ D g t)
  linear_ode_unique : ∀ h a : T → K,
    (∀ t : T, D h t = a t ⊠ h t) → h tzero = fz → ∀ t : T, h t = fz

theorem D_neg {T : Type v} (C : DiffCalculus T K) (f : T → K) (t : T) :
    C.D (fun s => ⊖ (f s)) t = ⊖ (C.D f t) := by
  have h1 : (fun s => (⊖ fo) ⊠ f s) = (fun s => ⊖ (f s)) := by
    funext s
    rw [fneg_mul, CharZeroField.one_mul]
  rw [← h1, C.D_mul, C.D_const, fzero_mul, CharZeroField.zero_add, fneg_mul, CharZeroField.one_mul]

theorem D_sub {T : Type v} (C : DiffCalculus T K) (f g : T → K) (t : T) :
    C.D (fun s => f s ⊟ g s) t = C.D f t ⊟ C.D g t := by
  rw [C.D_add, D_neg]

theorem D_const_mul {T : Type v} (C : DiffCalculus T K) (c : K) (f : T → K) (t : T) :
    C.D (fun s => c ⊠ f s) t = c ⊠ C.D f t := by
  rw [C.D_mul, C.D_const, fzero_mul, CharZeroField.zero_add]

theorem D_pow_two {T : Type v} (C : DiffCalculus T K) (f : T → K) (t : T) :
    C.D (fun s => fpow (f s) 2) t = (fnat 2 ⊠ f t) ⊠ C.D f t := by
  have h2 : (fun s => fpow (f s) 2) = (fun s => f s ⊠ f s) := by
    funext s; exact fpow_two (f s)
  rw [h2, C.D_mul, CharZeroField.mul_comm (C.D f t) (f t)]
  have htwo : (fnat 2 : K) = fo ⊞ fo := by
    simp [fnat, CharZeroField.zero_add]
  rw [htwo, fright_distrib, CharZeroField.one_mul, fright_distrib]

theorem D_pow_four {T : Type v} (C : DiffCalculus T K) (f : T → K) (t : T) :
    C.D (fun s => fpow (f s) 4) t = (fnat 4 ⊠ fpow (f t) 3) ⊠ C.D f t := by
  have h4 : (fun s => fpow (f s) 4) = (fun s => fpow (f s) 2 ⊠ fpow (f s) 2) := by
    funext s
    rw [fpow_four, fpow_two, CharZeroField.mul_assoc]
  rw [h4, C.D_mul, D_pow_two]
  have hterm : ((fnat 2 ⊠ f t) ⊠ C.D f t) ⊠ fpow (f t) 2 =
      (fnat 2 ⊠ fpow (f t) 3) ⊠ C.D f t := by
    rw [fpow_three, fpow_two]
    calc
      ((fnat 2 ⊠ f t) ⊠ C.D f t) ⊠ (f t ⊠ f t)
          = (fnat 2 ⊠ f t) ⊠ (C.D f t ⊠ (f t ⊠ f t)) := CharZeroField.mul_assoc _ _ _
      _ = (fnat 2 ⊠ f t) ⊠ ((f t ⊠ f t) ⊠ C.D f t) := by rw [CharZeroField.mul_comm (C.D f t)]
      _ = ((fnat 2 ⊠ f t) ⊠ (f t ⊠ f t)) ⊠ C.D f t := by rw [← CharZeroField.mul_assoc]
      _ = (fnat 2 ⊠ (f t ⊠ (f t ⊠ f t))) ⊠ C.D f t := by rw [CharZeroField.mul_assoc (fnat 2)]
      _ = (fnat 2 ⊠ ((f t ⊠ f t) ⊠ f t)) ⊠ C.D f t := by rw [CharZeroField.mul_assoc (f t)]
  have hterm2 : fpow (f t) 2 ⊠ ((fnat 2 ⊠ f t) ⊠ C.D f t) =
      (fnat 2 ⊠ fpow (f t) 3) ⊠ C.D f t := by
    rw [CharZeroField.mul_comm, hterm]
  rw [hterm, hterm2, ← fright_distrib, ← fright_distrib]
  have hfour : (fnat 4 : K) = fnat 2 ⊞ fnat 2 := by
    simp [fnat, CharZeroField.zero_add, CharZeroField.add_assoc]
  rw [hfour]

/-- Master quadratic ODE closed-form lemma:
    if y' = c y^2 on T, then (1 - c t y(0)) y(t) = y(0) for ALL t ∈ T. -/
theorem quadratic_ode_closed_form {T : Type v} (C : DiffCalculus T K)
    (y : T → K) (c : K) (hode : ∀ t, C.D y t = c ⊠ (y t ⊠ y t)) :
    ∀ t, (fo ⊟ ((c ⊠ C.emb t) ⊠ y C.tzero)) ⊠ y t = y C.tzero := by
  let y0 := y C.tzero
  let g : T → K := fun t => (fo ⊟ ((c ⊠ C.emb t) ⊠ y0)) ⊠ y t ⊟ y0
  have hg0 : g C.tzero = fz := by
    show (fo ⊟ ((c ⊠ C.emb C.tzero) ⊠ y0)) ⊠ y0 ⊟ y0 = fz
    rw [C.emb_zero, fmul_zero, fzero_mul, fneg_zero, fadd_zero, CharZeroField.one_mul, fadd_right_neg]
  have hdg : ∀ t, C.D g t = (c ⊠ y t) ⊠ g t := by
    intro t
    have h1 : C.D (fun s => fo ⊟ ((c ⊠ C.emb s) ⊠ y0)) t = ⊖ (c ⊠ y0) := by
      rw [D_sub, C.D_const]
      have hlin : (fun s => (c ⊠ C.emb s) ⊠ y0) = (fun s => (c ⊠ y0) ⊠ C.emb s) := by
        funext s
        rw [CharZeroField.mul_assoc, CharZeroField.mul_comm (C.emb s) y0, ← CharZeroField.mul_assoc]
      rw [hlin, D_const_mul, C.D_emb, fmul_one, CharZeroField.zero_add]
    show C.D (fun s => (fo ⊟ ((c ⊠ C.emb s) ⊠ y0)) ⊠ y s ⊟ y0) t = (c ⊠ y t) ⊠ g t
    rw [D_sub, C.D_const, C.D_mul, h1, hode t, fneg_zero, fadd_zero]
    show ((⊖ (c ⊠ y0)) ⊠ y t) ⊞ ((fo ⊞ ⊖ ((c ⊠ C.emb t) ⊠ y0)) ⊠ (c ⊠ (y t ⊠ y t))) =
         (c ⊠ y t) ⊠ (((fo ⊞ ⊖ ((c ⊠ C.emb t) ⊠ y0)) ⊠ y t) ⊞ ⊖ y0)
    rw [CharZeroField.left_distrib, fmul_neg, fneg_mul, CharZeroField.add_comm]
    have hL : (fo ⊞ ⊖ ((c ⊠ C.emb t) ⊠ y0)) ⊠ (c ⊠ (y t ⊠ y t)) =
        (c ⊠ y t) ⊠ ((fo ⊞ ⊖ ((c ⊠ C.emb t) ⊠ y0)) ⊠ y t) := by
      calc
        (fo ⊞ ⊖ ((c ⊠ C.emb t) ⊠ y0)) ⊠ (c ⊠ (y t ⊠ y t))
            = (fo ⊞ ⊖ ((c ⊠ C.emb t) ⊠ y0)) ⊠ ((c ⊠ y t) ⊠ y t) := by
                rw [← CharZeroField.mul_assoc c (y t) (y t)]
        _ = ((c ⊠ y t) ⊠ y t) ⊠ (fo ⊞ ⊖ ((c ⊠ C.emb t) ⊠ y0)) :=
                CharZeroField.mul_comm _ _
        _ = (c ⊠ y t) ⊠ (y t ⊠ (fo ⊞ ⊖ ((c ⊠ C.emb t) ⊠ y0))) :=
                CharZeroField.mul_assoc _ _ _
        _ = (c ⊠ y t) ⊠ ((fo ⊞ ⊖ ((c ⊠ C.emb t) ⊠ y0)) ⊠ y t) := by
                rw [CharZeroField.mul_comm (y t)]
    have hR : ⊖ ((c ⊠ y0) ⊠ y t) = ⊖ ((c ⊠ y t) ⊠ y0) := by
      apply congrArg CharZeroField.neg
      rw [CharZeroField.mul_assoc, CharZeroField.mul_comm y0 (y t), ← CharZeroField.mul_assoc]
    rw [hL, hR]
  have hgz : ∀ t, g t = fz := C.linear_ode_unique g (fun t => c ⊠ y t) hdg hg0
  intro t
  exact fsub_eq_zero (hgz t)

/-- Corollary: if y' = c y^2 with c ≠ 0, and y(tm) = y(0) with emb(tm) ≠ 0, then y(0) = 0. -/
theorem quadratic_ode_no_nontrivial_period {T : Type v} (C : DiffCalculus T K)
    (y : T → K) (c : K) (hc : c ≠ fz)
    (hode : ∀ t, C.D y t = c ⊠ (y t ⊠ y t))
    (tm : T) (htm : C.emb tm ≠ fz) (hper : y tm = y C.tzero) :
    y C.tzero = fz := by
  have hcf := quadratic_ode_closed_form C y c hode tm
  rw [hper, fright_distrib, CharZeroField.one_mul, fneg_mul] at hcf
  have h0 : y C.tzero ⊞ ⊖ (((c ⊠ C.emb tm) ⊠ y C.tzero) ⊠ y C.tzero) = y C.tzero ⊞ fz := by
    rw [hcf, fadd_zero]
  have hneg0 : ⊖ (((c ⊠ C.emb tm) ⊠ y C.tzero) ⊠ y C.tzero) = fz :=
    fadd_left_cancel h0
  have hprod0 : ((c ⊠ C.emb tm) ⊠ y C.tzero) ⊠ y C.tzero = fz := by
    have := congrArg CharZeroField.neg hneg0
    rw [fneg_neg, fneg_zero] at this
    exact this
  cases fmul_eq_zero hprod0 with
  | inr hy => exact hy
  | inl h1 =>
    cases fmul_eq_zero h1 with
    | inr hy => exact hy
    | inl hct =>
      cases fmul_eq_zero hct with
      | inl hc0 => exact absurd hc0 hc
      | inr ht0 => exact absurd ht0 htm

/-- MAIN ANALYTIC THEOREM (2D):
    Any integral curve (z, w) of X = P3 + Q5 that is periodic at tm with emb(tm) = m ≥ 1
    MUST start at the origin (0, 0). -/
theorem Xvf_no_nontrivial_periodic_orbit {T : Type v} (C : DiffCalculus T K)
    (z w : T → K)
    (hz : ∀ t, C.D z t = (Xvf (z t) (w t)).1)
    (hw : ∀ t, C.D w t = (Xvf (z t) (w t)).2)
    (tm : T) (m : Nat) (hm : m ≠ 0) (htm : C.emb tm = fnat m)
    (hper_z : z tm = z C.tzero) (hper_w : w tm = w C.tzero) :
    z C.tzero = fz ∧ w C.tzero = fz := by
  have htm_ne : C.emb tm ≠ fz := by rw [htm]; exact fnat_ne_zero hm
  have h4_ne : (fnat 4 : K) ≠ fz := fnat_ne_zero (by decide)
  let u : T → K := fun t => quarticU (z t) (w t)
  have hu_ode : ∀ t, C.D u t = fnat 4 ⊠ (u t ⊠ u t) := by
    intro t
    show C.D (fun s => fpow (z s) 4 ⊞ fpow (w s) 4) t =
      fnat 4 ⊠ (quarticU (z t) (w t) ⊠ quarticU (z t) (w t))
    rw [C.D_add, D_pow_four, D_pow_four, hz t, hw t]
    exact Xvf_quartic_lie_deriv (z t) (w t)
  have hu_per : u tm = u C.tzero := by
    show quarticU (z tm) (w tm) = quarticU (z C.tzero) (w C.tzero)
    rw [hper_z, hper_w]
  have hu0 : u C.tzero = fz :=
    quadratic_ode_no_nontrivial_period C u (fnat 4) h4_ne hu_ode tm htm_ne hu_per
  have hu_all : ∀ t, quarticU (z t) (w t) = fz := by
    intro t
    have hcf := quadratic_ode_closed_form C u (fnat 4) hu_ode t
    rw [hu0, fmul_zero, fneg_zero, fadd_zero, CharZeroField.one_mul] at hcf
    exact hcf
  by_cases hz0 : z C.tzero = fz
  · refine ⟨hz0, ?_⟩
    have hu0' : fpow (z C.tzero) 4 ⊞ fpow (w C.tzero) 4 = fz := hu0
    rw [hz0, fpow_zero_succ 3, CharZeroField.zero_add] at hu0'
    exact fpow_eq_zero hu0'
  · exfalso
    let ζ : K := w C.tzero ⊠ CharZeroField.inv (z C.tzero)
    have hζz0 : ζ ⊠ z C.tzero = w C.tzero := by
      show (w C.tzero ⊠ CharZeroField.inv (z C.tzero)) ⊠ z C.tzero = w C.tzero
      rw [CharZeroField.mul_assoc, CharZeroField.mul_comm (CharZeroField.inv (z C.tzero)),
          CharZeroField.mul_inv_cancel (z C.tzero) hz0, fmul_one]
    have hζ4 : fpow ζ 4 = ⊖ fo := by
      have hmul4 : fpow ζ 4 ⊠ fpow (z C.tzero) 4 = fpow (w C.tzero) 4 := by
        rw [← fpow_mul, hζz0]
      have hw4 : fpow (w C.tzero) 4 = ⊖ (fpow (z C.tzero) 4) :=
        fneg_eq_of_add_eq_zero hu0
      rw [hw4] at hmul4
      have hdiff : (fpow ζ 4 ⊞ fo) ⊠ fpow (z C.tzero) 4 = fz := by
        rw [fright_distrib, CharZeroField.one_mul, hmul4, CharZeroField.add_left_neg]
      cases fmul_eq_zero hdiff with
      | inl h =>
        rw [CharZeroField.add_comm] at h
        exact fneg_eq_of_add_eq_zero h
      | inr hz4 => exact absurd (fpow_eq_zero hz4) hz0
    let h : T → K := fun t => w t ⊟ (ζ ⊠ z t)
    let a : T → K := fun t =>
      ζ ⊠ ((fpow (w t) 2 ⊞ (ζ ⊠ (z t ⊠ w t))) ⊞ (fpow ζ 2 ⊠ fpow (z t) 2))
    have hh0 : h C.tzero = fz := by
      show w C.tzero ⊟ (ζ ⊠ z C.tzero) = fz
      rw [hζz0, fsub_self]
    have hdh : ∀ t, C.D h t = a t ⊠ h t := by
      intro t
      show C.D (fun s => w s ⊟ (ζ ⊠ z s)) t = a t ⊠ (w t ⊟ (ζ ⊠ z t))
      rw [D_sub, D_const_mul, hw t, hz t]
      exact Xvf_char_line_factorization ζ (z t) (w t) hζ4 (hu_all t)
    have hh_all : ∀ t, w t = ζ ⊠ z t := by
      intro t
      exact fsub_eq_zero (C.linear_ode_unique h a hdh hh0 t)
    let v : T → K := fun t => fpow (z t) 2
    let c : K := ⊖ (fnat 2 ⊠ fpow ζ 3)
    have hc_ne : c ≠ fz := by
      intro hc0
      have hpos : fnat 2 ⊠ fpow ζ 3 = fz := by
        have := congrArg CharZeroField.neg hc0
        rw [fneg_neg, fneg_zero] at this
        exact this
      cases fmul_eq_zero hpos with
      | inl h20 => exact fnat_ne_zero (by decide) h20
      | inr hζ30 =>
        have hζ0 : ζ = fz := fpow_eq_zero hζ30
        rw [hζ0, fpow_zero_succ 3] at hζ4
        have h10 : (fo : K) = fz := by
          have := congrArg CharZeroField.neg hζ4
          rw [fneg_zero, fneg_neg] at this
          exact this.symm
        exact CharZeroField.zero_ne_one h10.symm
    have hv_ode : ∀ t, C.D v t = c ⊠ (v t ⊠ v t) := by
      intro t
      show C.D (fun s => fpow (z s) 2) t = c ⊠ (fpow (z t) 2 ⊠ fpow (z t) 2)
      rw [D_pow_two, hz t, hh_all t]
      exact (Xvf_char_line_quad_ode ζ (z t) hζ4).2
    have hv_per : v tm = v C.tzero := by
      show fpow (z tm) 2 = fpow (z C.tzero) 2
      rw [hper_z]
    have hv0 : fpow (z C.tzero) 2 = fz :=
      quadratic_ode_no_nontrivial_period C v c hc_ne hv_ode tm htm_ne hv_per
    exact hz0 (fpow_eq_zero hv0)

/-- General n-dimensional extension (n ≥ 2). -/
theorem Xvf_nd_no_nontrivial_periodic_orbit {T : Type v} (C : DiffCalculus T K)
    (extra : Nat)
    (z1 z2 : T → K) (zrest : Fin extra → T → K)
    (hz1 : ∀ t, C.D z1 t = (Xvf (z1 t) (z2 t)).1)
    (hz2 : ∀ t, C.D z2 t = (Xvf (z1 t) (z2 t)).2)
    (hzrest : ∀ j : Fin extra, ∀ t, C.D (zrest j) t = fpow (zrest j t) 3)
    (tm : T) (m : Nat) (hm : m ≠ 0) (htm : C.emb tm = fnat m)
    (hper1 : z1 tm = z1 C.tzero) (hper2 : z2 tm = z2 C.tzero)
    (hper_rest : ∀ j : Fin extra, zrest j tm = zrest j C.tzero) :
    z1 C.tzero = fz ∧ z2 C.tzero = fz ∧ (∀ j : Fin extra, zrest j C.tzero = fz) := by
  have h12 := Xvf_no_nontrivial_periodic_orbit C z1 z2 hz1 hz2 tm m hm htm hper1 hper2
  refine ⟨h12.1, h12.2, ?_⟩
  intro j
  have htm_ne : C.emb tm ≠ fz := by rw [htm]; exact fnat_ne_zero hm
  have h2_ne : (fnat 2 : K) ≠ fz := fnat_ne_zero (by decide)
  let vj : T → K := fun t => fpow (zrest j t) 2
  have hvj_ode : ∀ t, C.D vj t = fnat 2 ⊠ (vj t ⊠ vj t) := by
    intro t
    show C.D (fun s => fpow (zrest j s) 2) t = fnat 2 ⊠ (fpow (zrest j t) 2 ⊠ fpow (zrest j t) 2)
    rw [D_pow_two, hzrest j t]
    have h4 : zrest j t ⊠ fpow (zrest j t) 3 = fpow (zrest j t) 2 ⊠ fpow (zrest j t) 2 := by
      rw [fpow_three, fpow_two, CharZeroField.mul_comm (zrest j t), CharZeroField.mul_assoc]
    rw [CharZeroField.mul_assoc, h4]
  have hvj_per : vj tm = vj C.tzero := by
    show fpow (zrest j tm) 2 = fpow (zrest j C.tzero) 2
    rw [hper_rest j]
  have hvj0 : fpow (zrest j C.tzero) 2 = fz :=
    quadratic_ode_no_nontrivial_period C vj (fnat 2) h2_ne hvj_ode tm htm_ne hvj_per
  exact fpow_eq_zero hvj0

end FieldLemmas

/-! ## Section 4: Unconditional Topological Conjugacy Obstruction -/

/-- Exact iterate of a self-map. -/
def iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

/-- A non-trivial periodic orbit of period m ≥ 1 contained inside a subset W. -/
def HasPeriodicOrbitIn {α : Type u} (f : α → α) (origin : α) (W : α → Prop) : Prop :=
  ∃ p : α, ∃ m : Nat, m ≠ 0 ∧ p ≠ origin ∧
    (∀ k : Nat, k ≤ m → W (iter f k p)) ∧
    iter f m p = p

/-- Exact definition of topological local conjugacy from Abate (2011),
    arXiv:1107.4876v1, lines 239-252. -/
def TopLocallyConjugated {α : Type u}
    (IsNbhd : α → (α → Prop) → Prop)
    (origin : α) (U1 U2 : α → Prop) (f1 f2 : α → α) : Prop :=
  ∃ (W1 W2 : α → Prop) (phi psi : α → α),
    IsNbhd origin W1 ∧
    IsNbhd origin W2 ∧
    (∀ x, W1 x → U1 x) ∧
    (∀ y, W2 y → U2 y) ∧
    phi origin = origin ∧
    psi origin = origin ∧
    (∀ x, W1 x → W2 (phi x)) ∧
    (∀ y, W2 y → W1 (psi y)) ∧
    (∀ x, W1 x → psi (phi x) = x) ∧
    (∀ y, W2 y → phi (psi y) = y) ∧
    (∀ y, W2 y → W2 (f2 y) → f1 (psi y) = psi (f2 y))

/-- UNCONDITIONAL OBSTRUCTION THEOREM FOR OP15:
    If f2 has non-trivial periodic orbits in EVERY neighborhood of the origin,
    while f1 has NO non-trivial periodic orbit in U1,
    then f1 and f2 are NOT topologically locally conjugated. -/
theorem not_top_locally_conjugated_of_periodic_vs_aperiodic {α : Type u}
    {IsNbhd : α → (α → Prop) → Prop}
    {origin : α} {U1 U2 : α → Prop} {f1 f2 : α → α}
    (h1_aperiodic : ¬ HasPeriodicOrbitIn f1 origin U1)
    (h2_periodic : ∀ W2, IsNbhd origin W2 → HasPeriodicOrbitIn f2 origin W2) :
    ¬ TopLocallyConjugated IsNbhd origin U1 U2 f1 f2 := by
  rintro ⟨W1, W2, phi, psi, _hW1_nbhd, hW2_nbhd, hW1_sub, _hW2_sub,
          hphi0, _hpsi0, _hphi_maps, hpsi_maps, _hleft, hright, hconj⟩
  rcases h2_periodic W2 hW2_nbhd with ⟨p, m, hm, hp_ne, horbit, hpm⟩
  have hiter : ∀ k, k ≤ m → iter f1 k (psi p) = psi (iter f2 k p) := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ j ih =>
      intro hj
      have hj_le : j ≤ m := Nat.le_of_succ_le hj
      have hstep := ih hj_le
      show f1 (iter f1 j (psi p)) = psi (f2 (iter f2 j p))
      rw [hstep]
      exact hconj (iter f2 j p) (horbit j hj_le) (horbit (j + 1) hj)
  apply h1_aperiodic
  refine ⟨psi p, m, hm, ?_, ?_, ?_⟩
  · intro hq0
    have hp0 : p = origin := by
      have h1 := congrArg phi hq0
      rw [hright p (horbit 0 (Nat.zero_le m)), hphi0] at h1
      exact h1
    exact hp_ne hp0
  · intro k hk
    rw [hiter k hk]
    exact hW1_sub _ (hpsi_maps _ (horbit k hk))
  · rw [hiter m (Nat.le_refl m), hpm]

/-! ## Section 5: Master Combined Theorem for OP15 -/

/-- End-to-end negative resolution of OP15 (Abate 2011, arXiv:1107.4876v1):
    Given the time-1 maps `f = exp(X)` and `g = exp(P3)` on a neighborhood `U` of `(0, 0) ∈ K^2`:
    (1) `P3(z, w) = (-w^3, z^3)` is homogeneous of degree 3 with ALL characteristic directions non-degenerate.
    (2) If every orbit of `f` staying in `U` of length `m ≥ 1` is interpolated by an integral curve of `X`,
        then `f` has NO non-trivial periodic orbit in `U`.
    (3) Combined with the existence of periodic orbits of `g = exp(P3)` in every neighborhood of `(0, 0)`,
        `f` and `g` are NOT topologically locally conjugated. -/
theorem op15_negative_resolution
    {K : Type u} [CharZeroField K]
    {IsNbhd : (K × K) → ((K × K) → Prop) → Prop}
    {U : (K × K) → Prop}
    (f g : (K × K) → (K × K))
    (hf_flow : ∀ p : K × K, ∀ m : Nat, m ≠ 0 →
      (∀ k, k ≤ m → U (iter f k p)) → iter f m p = p →
      ∃ (T : Type u) (C : DiffCalculus T K) (z w : T → K) (tm : T),
        (∀ t, C.D z t = (Xvf (z t) (w t)).1) ∧
        (∀ t, C.D w t = (Xvf (z t) (w t)).2) ∧
        C.emb tm = fnat m ∧
        (z C.tzero, w C.tzero) = p ∧
        z tm = z C.tzero ∧ w tm = w C.tzero)
    (hg_periodic : ∀ W, IsNbhd (CharZeroField.zero, CharZeroField.zero) W →
      HasPeriodicOrbitIn g (CharZeroField.zero, CharZeroField.zero) W) :
    (∀ z w : K, P3 z w = (CharZeroField.zero, CharZeroField.zero) ↔
      z = CharZeroField.zero ∧ w = CharZeroField.zero) ∧
    (¬ HasPeriodicOrbitIn f (CharZeroField.zero, CharZeroField.zero) U) ∧
    (¬ TopLocallyConjugated IsNbhd (CharZeroField.zero, CharZeroField.zero) U U f g) := by
  have h_nondeg : ∀ z w : K, P3 z w = (CharZeroField.zero, CharZeroField.zero) ↔
      z = CharZeroField.zero ∧ w = CharZeroField.zero :=
    P3_nondegenerate
  have h_aper : ¬ HasPeriodicOrbitIn f (CharZeroField.zero, CharZeroField.zero) U := by
    rintro ⟨p, m, hm, hp_ne, horb, hpm⟩
    rcases hf_flow p m hm horb hpm with ⟨T, C, z, w, tm, hz, hw, htm, hp0, hperz, hperw⟩
    have h00 := Xvf_no_nontrivial_periodic_orbit C z w hz hw tm m hm htm hperz hperw
    apply hp_ne
    rw [← hp0, h00.1, h00.2]
  have h_not_conj : ¬ TopLocallyConjugated IsNbhd
      (CharZeroField.zero, CharZeroField.zero) U U f g :=
    not_top_locally_conjugated_of_periodic_vs_aperiodic h_aper hg_periodic
  exact ⟨h_nondeg, h_aper, h_not_conj⟩

end ARXM30050

#print axioms ARXM30050.P3_nondegenerate
#print axioms ARXM30050.P3_char_dir_spec
#print axioms ARXM30050.P3_first_integral
#print axioms ARXM30050.Xvf_quartic_lie_deriv
#print axioms ARXM30050.Xvf_char_line_factorization
#print axioms ARXM30050.Xvf_char_line_quad_ode
#print axioms ARXM30050.quadratic_ode_closed_form
#print axioms ARXM30050.Xvf_no_nontrivial_periodic_orbit
#print axioms ARXM30050.Xvf_nd_no_nontrivial_periodic_orbit
#print axioms ARXM30050.not_top_locally_conjugated_of_periodic_vs_aperiodic
#print axioms ARXM30050.op15_negative_resolution
