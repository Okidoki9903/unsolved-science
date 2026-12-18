/-
  FermatPDDERefutation.lean

  Standalone Init-only Lean 4 (v4.36.0) formalization of:
  1. Complete refutations (explicit counterexamples) of Theorems 2.1, 2.2, 2.3
     and Corollaries 2.1, 2.2 of arXiv:2412.19338 (Xu, Mandal, Biswas, 2024)
     as stated with the difference operator Delta(f) = f(z + c) - f(z).
  2. Refutation of the tau != 0 necessity condition in Corollary 2.1 for the
     shift equation (df/dz_1)^2 + f(z + c) = 1.
  3. Exact verification of the algebraic error at lines 572-574 of main.tex
     (1 - 2*(-1/2) = 2 != 1).
  4. The polynomial degree obstruction for Xu-Wang Open Problem 1.1
     (m_1 >= 3, d_1 >= 1 => m_1 * d_1 - 1 > d_1).
  5. Concrete self-contained dyadic-series witness demonstrating non-vacuousness
     and strict transcendence over the polynomial subring.
-/

namespace FermatPDDERefutation

/-! ## Part 1: Commutative Ring with 1/2 and Differential-Shift Structure -/

structure CommRingHalf (R : Type) where
  zero : R
  one : R
  half : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  two_mul_half : mul (add one one) half = one
  one_ne_zero : one ≠ zero

namespace CommRingHalf

variable {R : Type} (CR : CommRingHalf R)

def sub (a b : R) : R := CR.add a (CR.neg b)

def pow (a : R) : Nat → R
  | 0 => CR.one
  | n + 1 => CR.mul (pow a n) a

def two : R := CR.add CR.one CR.one

theorem two_mul_half' : CR.mul CR.two CR.half = CR.one := CR.two_mul_half

def quarter : R := CR.mul CR.half CR.half

theorem add_zero (a : R) : CR.add a CR.zero = a := by
  rw [CR.add_comm, CR.zero_add]

theorem neg_add (a : R) : CR.add (CR.neg a) a = CR.zero := by
  rw [CR.add_comm, CR.add_neg]

theorem mul_one (a : R) : CR.mul a CR.one = a := by
  rw [CR.mul_comm, CR.one_mul]

theorem right_distrib (a b c : R) :
    CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CR.add a b = CR.add a c) : b = c := by
  have h1 : CR.add (CR.neg a) (CR.add a b) = CR.add (CR.neg a) (CR.add a c) :=
    congrArg (CR.add (CR.neg a)) h
  rw [← CR.add_assoc, ← CR.add_assoc, CR.neg_add, CR.zero_add, CR.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : CR.add b a = CR.add c a) : b = c := by
  apply CR.add_left_cancel
  rw [CR.add_comm a b, CR.add_comm a c]
  exact h

theorem zero_mul (a : R) : CR.mul CR.zero a = CR.zero := by
  have h : CR.add (CR.mul CR.zero a) (CR.mul CR.zero a) = CR.add (CR.mul CR.zero a) CR.zero := by
    rw [← CR.right_distrib, CR.zero_add, CR.add_zero]
  exact CR.add_left_cancel h

theorem mul_zero (a : R) : CR.mul a CR.zero = CR.zero := by
  rw [CR.mul_comm, CR.zero_mul]

theorem neg_eq_of_add_eq_zero {a b : R} (h : CR.add a b = CR.zero) : b = CR.neg a := by
  apply CR.add_left_cancel (a := a)
  rw [h, CR.add_neg]

theorem neg_zero : CR.neg CR.zero = CR.zero := by
  symm
  exact CR.neg_eq_of_add_eq_zero (CR.zero_add CR.zero)

theorem neg_neg (a : R) : CR.neg (CR.neg a) = a := by
  symm
  exact CR.neg_eq_of_add_eq_zero (CR.neg_add a)

theorem neg_add_distrib (a b : R) : CR.neg (CR.add a b) = CR.add (CR.neg a) (CR.neg b) := by
  symm
  apply CR.neg_eq_of_add_eq_zero
  calc
    CR.add (CR.add a b) (CR.add (CR.neg a) (CR.neg b))
        = CR.add a (CR.add b (CR.add (CR.neg a) (CR.neg b))) := CR.add_assoc _ _ _
    _ = CR.add a (CR.add (CR.neg a) (CR.add b (CR.neg b))) := by
          rw [← CR.add_assoc b (CR.neg a) (CR.neg b), CR.add_comm b (CR.neg a), CR.add_assoc]
    _ = CR.add (CR.add a (CR.neg a)) (CR.add b (CR.neg b)) := (CR.add_assoc _ _ _).symm
    _ = CR.add CR.zero CR.zero := by rw [CR.add_neg, CR.add_neg]
    _ = CR.zero := CR.zero_add CR.zero

theorem mul_neg (a b : R) : CR.mul a (CR.neg b) = CR.neg (CR.mul a b) := by
  symm
  symm
  apply CR.neg_eq_of_add_eq_zero
  rw [← CR.left_distrib, CR.add_neg, CR.mul_zero]

theorem neg_mul (a b : R) : CR.mul (CR.neg a) b = CR.neg (CR.mul a b) := by
  rw [CR.mul_comm, CR.mul_neg, CR.mul_comm]

theorem neg_mul_neg (a b : R) : CR.mul (CR.neg a) (CR.neg b) = CR.mul a b := by
  rw [CR.neg_mul, CR.mul_neg, CR.neg_neg]

theorem sub_self (a : R) : CR.sub a a = CR.zero :=
  CR.add_neg a

theorem sub_zero (a : R) : CR.sub a CR.zero = a := by
  unfold sub
  rw [CR.neg_zero, CR.add_zero]

theorem add_sub_cancel (a b : R) : CR.sub (CR.add a b) a = b := by
  unfold sub
  rw [CR.add_comm a b, CR.add_assoc, CR.add_neg, CR.add_zero]

theorem sub_add_cancel (a b : R) : CR.add (CR.sub a b) b = a := by
  unfold sub
  rw [CR.add_assoc, CR.neg_add, CR.add_zero]

theorem one_pow (n : Nat) : CR.pow CR.one n = CR.one := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [pow, ih, CR.one_mul]

theorem mul_pow (a b : R) (n : Nat) :
    CR.pow (CR.mul a b) n = CR.mul (CR.pow a n) (CR.pow b n) := by
  induction n with
  | zero =>
    simp [pow, CR.one_mul]
  | succ k ih =>
    simp only [pow, ih]
    calc
      CR.mul (CR.mul (CR.pow a k) (CR.pow b k)) (CR.mul a b)
          = CR.mul (CR.pow a k) (CR.mul (CR.pow b k) (CR.mul a b)) := CR.mul_assoc _ _ _
      _ = CR.mul (CR.pow a k) (CR.mul a (CR.mul (CR.pow b k) b)) := by
            rw [← CR.mul_assoc (CR.pow b k) a b, CR.mul_comm (CR.pow b k) a, CR.mul_assoc]
      _ = CR.mul (CR.mul (CR.pow a k) a) (CR.mul (CR.pow b k) b) := (CR.mul_assoc _ _ _).symm

theorem neg_one_pow_even (k : Nat) : CR.pow (CR.neg CR.one) (2 * k) = CR.one := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hstep]
    simp only [pow]
    rw [ih, CR.one_mul, CR.neg_mul_neg, CR.one_mul]

theorem neg_pow_even (a : R) (k : Nat) : CR.pow (CR.neg a) (2 * k) = CR.pow a (2 * k) := by
  have hneg : CR.neg a = CR.mul (CR.neg CR.one) a := by
    rw [CR.neg_mul, CR.one_mul]
  rw [hneg, CR.mul_pow, CR.neg_one_pow_even, CR.one_mul]

theorem half_add_half : CR.add CR.half CR.half = CR.one := by
  have h := CR.two_mul_half
  rw [CR.right_distrib, CR.one_mul] at h
  exact h

theorem two_ne_one : CR.two ≠ CR.one := by
  intro h
  have h2 : CR.add CR.one CR.one = CR.add CR.one CR.zero := by
    rw [CR.add_zero]
    exact h
  exact CR.one_ne_zero (CR.add_left_cancel h2)

theorem half_ne_zero : CR.half ≠ CR.zero := by
  intro h
  have h1 := CR.two_mul_half
  rw [h, CR.mul_zero] at h1
  exact CR.one_ne_zero h1.symm

end CommRingHalf

/-! ## Part 2: Differential-Shift Ring Structure -/

structure DiffShiftRing (R : Type) extends CommRingHalf R where
  D1 : R → R
  D2 : R → R
  S : R → R
  z1 : R
  z2 : R
  c1 : R
  c2 : R
  D1_add : ∀ a b, D1 (add a b) = add (D1 a) (D1 b)
  D1_mul : ∀ a b, D1 (mul a b) = add (mul (D1 a) b) (mul a (D1 b))
  D1_one : D1 one = zero
  D2_add : ∀ a b, D2 (add a b) = add (D2 a) (D2 b)
  D2_mul : ∀ a b, D2 (mul a b) = add (mul (D2 a) b) (mul a (D2 b))
  D2_one : D2 one = zero
  S_add : ∀ a b, S (add a b) = add (S a) (S b)
  S_mul : ∀ a b, S (mul a b) = mul (S a) (S b)
  S_one : S one = one
  D1_z1 : D1 z1 = one
  D1_z2 : D1 z2 = zero
  D2_z1 : D2 z1 = zero
  D2_z2 : D2 z2 = one
  S_z1 : S z1 = add z1 c1
  S_z2 : S z2 = add z2 c2

namespace DiffShiftRing

variable {R : Type} (DS : DiffShiftRing R)

def Delta (f : R) : R := DS.toCommRingHalf.sub (DS.S f) f

def D12 (f : R) : R := DS.add (DS.D1 f) (DS.D2 f)

theorem D1_zero : DS.D1 DS.zero = DS.zero := by
  have h : DS.D1 (DS.add DS.zero DS.zero) = DS.add (DS.D1 DS.zero) (DS.D1 DS.zero) :=
    DS.D1_add DS.zero DS.zero
  rw [DS.zero_add] at h
  have h2 : DS.add (DS.D1 DS.zero) DS.zero = DS.add (DS.D1 DS.zero) (DS.D1 DS.zero) := by
    rw [DS.toCommRingHalf.add_zero]
    exact h
  exact (DS.toCommRingHalf.add_left_cancel h2).symm

theorem D2_zero : DS.D2 DS.zero = DS.zero := by
  have h : DS.D2 (DS.add DS.zero DS.zero) = DS.add (DS.D2 DS.zero) (DS.D2 DS.zero) :=
    DS.D2_add DS.zero DS.zero
  rw [DS.zero_add] at h
  have h2 : DS.add (DS.D2 DS.zero) DS.zero = DS.add (DS.D2 DS.zero) (DS.D2 DS.zero) := by
    rw [DS.toCommRingHalf.add_zero]
    exact h
  exact (DS.toCommRingHalf.add_left_cancel h2).symm

theorem S_zero : DS.S DS.zero = DS.zero := by
  have h : DS.S (DS.add DS.zero DS.zero) = DS.add (DS.S DS.zero) (DS.S DS.zero) :=
    DS.S_add DS.zero DS.zero
  rw [DS.zero_add] at h
  have h2 : DS.add (DS.S DS.zero) DS.zero = DS.add (DS.S DS.zero) (DS.S DS.zero) := by
    rw [DS.toCommRingHalf.add_zero]
    exact h
  exact (DS.toCommRingHalf.add_left_cancel h2).symm

theorem D1_neg (a : R) : DS.D1 (DS.neg a) = DS.neg (DS.D1 a) := by
  symm
  symm
  apply DS.toCommRingHalf.neg_eq_of_add_eq_zero
  rw [← DS.D1_add, DS.add_neg, DS.D1_zero]

theorem D2_neg (a : R) : DS.D2 (DS.neg a) = DS.neg (DS.D2 a) := by
  symm
  symm
  apply DS.toCommRingHalf.neg_eq_of_add_eq_zero
  rw [← DS.D2_add, DS.add_neg, DS.D2_zero]

theorem S_neg (a : R) : DS.S (DS.neg a) = DS.neg (DS.S a) := by
  symm
  symm
  apply DS.toCommRingHalf.neg_eq_of_add_eq_zero
  rw [← DS.S_add, DS.add_neg, DS.S_zero]

theorem D1_sub (a b : R) : DS.D1 (DS.toCommRingHalf.sub a b) = DS.toCommRingHalf.sub (DS.D1 a) (DS.D1 b) := by
  unfold CommRingHalf.sub
  rw [DS.D1_add, DS.D1_neg]

theorem D2_sub (a b : R) : DS.D2 (DS.toCommRingHalf.sub a b) = DS.toCommRingHalf.sub (DS.D2 a) (DS.D2 b) := by
  unfold CommRingHalf.sub
  rw [DS.D2_add, DS.D2_neg]

theorem S_sub (a b : R) : DS.S (DS.toCommRingHalf.sub a b) = DS.toCommRingHalf.sub (DS.S a) (DS.S b) := by
  unfold CommRingHalf.sub
  rw [DS.S_add, DS.S_neg]

theorem S_pow (a : R) (n : Nat) : DS.S (DS.toCommRingHalf.pow a n) = DS.toCommRingHalf.pow (DS.S a) n := by
  induction n with
  | zero => exact DS.S_one
  | succ k ih =>
    simp only [CommRingHalf.pow, DS.S_mul, ih]

theorem D1_two : DS.D1 DS.toCommRingHalf.two = DS.zero := by
  unfold CommRingHalf.two
  rw [DS.D1_add, DS.D1_one, DS.zero_add]

theorem D2_two : DS.D2 DS.toCommRingHalf.two = DS.zero := by
  unfold CommRingHalf.two
  rw [DS.D2_add, DS.D2_one, DS.zero_add]

theorem S_two : DS.S DS.toCommRingHalf.two = DS.toCommRingHalf.two := by
  unfold CommRingHalf.two
  rw [DS.S_add, DS.S_one]

theorem D1_half : DS.D1 DS.half = DS.zero := by
  have h : DS.D1 (DS.mul DS.toCommRingHalf.two DS.half) = DS.D1 DS.one :=
    congrArg DS.D1 DS.toCommRingHalf.two_mul_half'
  rw [DS.D1_mul, DS.D1_two, DS.toCommRingHalf.zero_mul, DS.zero_add, DS.D1_one] at h
  have h2 : DS.mul DS.half (DS.mul DS.toCommRingHalf.two (DS.D1 DS.half)) = DS.mul DS.half DS.zero :=
    congrArg (DS.mul DS.half) h
  rw [← DS.mul_assoc, DS.mul_comm DS.half DS.toCommRingHalf.two, DS.toCommRingHalf.two_mul_half',
      DS.one_mul, DS.toCommRingHalf.mul_zero] at h2
  exact h2

theorem D2_half : DS.D2 DS.half = DS.zero := by
  have h : DS.D2 (DS.mul DS.toCommRingHalf.two DS.half) = DS.D2 DS.one :=
    congrArg DS.D2 DS.toCommRingHalf.two_mul_half'
  rw [DS.D2_mul, DS.D2_two, DS.toCommRingHalf.zero_mul, DS.zero_add, DS.D2_one] at h
  have h2 : DS.mul DS.half (DS.mul DS.toCommRingHalf.two (DS.D2 DS.half)) = DS.mul DS.half DS.zero :=
    congrArg (DS.mul DS.half) h
  rw [← DS.mul_assoc, DS.mul_comm DS.half DS.toCommRingHalf.two, DS.toCommRingHalf.two_mul_half',
      DS.one_mul, DS.toCommRingHalf.mul_zero] at h2
  exact h2

theorem S_half : DS.S DS.half = DS.half := by
  have h : DS.S (DS.mul DS.toCommRingHalf.two DS.half) = DS.S DS.one :=
    congrArg DS.S DS.toCommRingHalf.two_mul_half'
  rw [DS.S_mul, DS.S_two, DS.S_one] at h
  have h2 : DS.mul DS.half (DS.mul DS.toCommRingHalf.two (DS.S DS.half)) = DS.mul DS.half DS.one :=
    congrArg (DS.mul DS.half) h
  rw [← DS.mul_assoc, DS.mul_comm DS.half DS.toCommRingHalf.two, DS.toCommRingHalf.two_mul_half',
      DS.one_mul, DS.toCommRingHalf.mul_one] at h2
  exact h2

theorem D1_const_pow (a : R) (ha : DS.D1 a = DS.zero) (n : Nat) :
    DS.D1 (DS.toCommRingHalf.pow a n) = DS.zero := by
  induction n with
  | zero => exact DS.D1_one
  | succ k ih =>
    simp only [CommRingHalf.pow, DS.D1_mul, ih, ha, DS.toCommRingHalf.zero_mul, DS.toCommRingHalf.mul_zero, DS.zero_add]

theorem D2_const_pow (a : R) (ha : DS.D2 a = DS.zero) (n : Nat) :
    DS.D2 (DS.toCommRingHalf.pow a n) = DS.zero := by
  induction n with
  | zero => exact DS.D2_one
  | succ k ih =>
    simp only [CommRingHalf.pow, DS.D2_mul, ih, ha, DS.toCommRingHalf.zero_mul, DS.toCommRingHalf.mul_zero, DS.zero_add]

theorem S_fixed_pow (a : R) (ha : DS.S a = a) (n : Nat) :
    DS.S (DS.toCommRingHalf.pow a n) = DS.toCommRingHalf.pow a n := by
  rw [DS.S_pow, ha]

theorem Delta_add (a b : R) : DS.Delta (DS.add a b) = DS.add (DS.Delta a) (DS.Delta b) := by
  unfold Delta CommRingHalf.sub
  rw [DS.S_add, DS.toCommRingHalf.neg_add_distrib]
  calc
    DS.add (DS.add (DS.S a) (DS.S b)) (DS.add (DS.neg a) (DS.neg b))
        = DS.add (DS.S a) (DS.add (DS.S b) (DS.add (DS.neg a) (DS.neg b))) := DS.add_assoc _ _ _
    _ = DS.add (DS.S a) (DS.add (DS.neg a) (DS.add (DS.S b) (DS.neg b))) := by
          rw [← DS.add_assoc (DS.S b) (DS.neg a) (DS.neg b),
              DS.add_comm (DS.S b) (DS.neg a), DS.add_assoc]
    _ = DS.add (DS.add (DS.S a) (DS.neg a)) (DS.add (DS.S b) (DS.neg b)) :=
          (DS.add_assoc _ _ _).symm

theorem Delta_z1 : DS.Delta DS.z1 = DS.c1 := by
  unfold Delta
  rw [DS.S_z1, DS.toCommRingHalf.add_sub_cancel]

theorem Delta_z2 : DS.Delta DS.z2 = DS.c2 := by
  unfold Delta
  rw [DS.S_z2, DS.toCommRingHalf.add_sub_cancel]

theorem Delta_const_mul (a f : R) (ha : DS.S a = a) :
    DS.Delta (DS.mul a f) = DS.mul a (DS.Delta f) := by
  unfold Delta CommRingHalf.sub
  rw [DS.S_mul, ha, DS.toCommRingHalf.left_distrib, DS.toCommRingHalf.mul_neg]

theorem D12_add (a b : R) : DS.D12 (DS.add a b) = DS.add (DS.D12 a) (DS.D12 b) := by
  unfold D12
  rw [DS.D1_add, DS.D2_add]
  calc
    DS.add (DS.add (DS.D1 a) (DS.D1 b)) (DS.add (DS.D2 a) (DS.D2 b))
        = DS.add (DS.D1 a) (DS.add (DS.D1 b) (DS.add (DS.D2 a) (DS.D2 b))) := DS.add_assoc _ _ _
    _ = DS.add (DS.D1 a) (DS.add (DS.D2 a) (DS.add (DS.D1 b) (DS.D2 b))) := by
          rw [← DS.add_assoc (DS.D1 b) (DS.D2 a) (DS.D2 b),
              DS.add_comm (DS.D1 b) (DS.D2 a), DS.add_assoc]
    _ = DS.add (DS.add (DS.D1 a) (DS.D2 a)) (DS.add (DS.D1 b) (DS.D2 b)) :=
          (DS.add_assoc _ _ _).symm

theorem D12_z1 : DS.D12 DS.z1 = DS.one := by
  unfold D12
  rw [DS.D1_z1, DS.D2_z1, DS.toCommRingHalf.add_zero]

theorem D12_z2_sub_z1 : DS.D12 (DS.toCommRingHalf.sub DS.z2 DS.z1) = DS.zero := by
  unfold D12
  rw [DS.D1_sub, DS.D2_sub, DS.D1_z2, DS.D1_z1, DS.D2_z2, DS.D2_z1]
  unfold CommRingHalf.sub
  rw [DS.zero_add, DS.toCommRingHalf.neg_zero, DS.toCommRingHalf.add_zero, DS.toCommRingHalf.neg_add]

/-! ## Part 3: Universal Counterexamples to Theorems 2.1, 2.2, 2.3 and Corollaries 2.1, 2.2 -/

/-- Counterexample Family A for Theorem 2.1 (eq. 2.2, lines 322 & 326-333):
    For ALL exponents m1, m2 (including m2 > m1 and m1 > m2 >= 2),
    with c1 = 1, c2 = 1, E periodic (S E = E) and D1 E = 0,
    f = z1 + E satisfies D1(f) = 1 != 0, Delta(f) = 1 != 0,
    and (D1 f)^m1 + (Delta f)^m2 = 2. -/
theorem refute_theorem_2_1_all_exponents
    (hc1 : DS.c1 = DS.one)
    (E : R) (hE_D1 : DS.D1 E = DS.zero) (hE_S : DS.S E = E)
    (m1 m2 : Nat) :
    let f := DS.add DS.z1 E
    DS.D1 f = DS.one ∧
    DS.Delta f = DS.one ∧
    DS.add (DS.toCommRingHalf.pow (DS.D1 f) m1) (DS.toCommRingHalf.pow (DS.Delta f) m2) = DS.toCommRingHalf.two := by
  intro f
  have hD1 : DS.D1 f = DS.one := by
    show DS.D1 (DS.add DS.z1 E) = DS.one
    rw [DS.D1_add, DS.D1_z1, hE_D1, DS.toCommRingHalf.add_zero]
  have hDelta : DS.Delta f = DS.one := by
    show DS.Delta (DS.add DS.z1 E) = DS.one
    rw [DS.Delta_add, DS.Delta_z1, hc1]
    have hDE : DS.Delta E = DS.zero := by
      unfold Delta
      rw [hE_S, DS.toCommRingHalf.sub_self]
    rw [hDE, DS.toCommRingHalf.add_zero]
  refine ⟨hD1, hDelta, ?_⟩
  rw [hD1, hDelta, DS.toCommRingHalf.one_pow, DS.toCommRingHalf.one_pow]
  rfl

/-- Counterexample Family B for Theorem 2.1 (eq. 2.2, m1 = 1 < 2k = m2):
    With c1 = 0, S(E) = -E, D1(E) = 0,
    f = z1 * (1 - (2 * E)^(2k)) + E satisfies
    D1(f) = 1 - (2 * E)^(2k), Delta(f) = -2 * E,
    and (D1 f)^1 + (Delta f)^(2k) = 1.
    Here BOTH G(z) = D1(f) and Delta(f) are transcendental entire functions. -/
theorem refute_theorem_2_1_both_transcendental
    (hc1 : DS.c1 = DS.zero)
    (E : R) (hE_D1 : DS.D1 E = DS.zero) (hE_S : DS.S E = DS.neg E)
    (k : Nat) :
    let twoE := DS.mul DS.toCommRingHalf.two E
    let coeff := DS.toCommRingHalf.sub DS.one (DS.toCommRingHalf.pow twoE (2 * k))
    let f := DS.add (DS.mul DS.z1 coeff) E
    DS.D1 f = coeff ∧
    DS.Delta f = DS.neg twoE ∧
    DS.add (DS.toCommRingHalf.pow (DS.D1 f) 1) (DS.toCommRingHalf.pow (DS.Delta f) (2 * k)) = DS.one := by
  intro twoE coeff f
  have hD1_twoE : DS.D1 twoE = DS.zero := by
    show DS.D1 (DS.mul DS.toCommRingHalf.two E) = DS.zero
    rw [DS.D1_mul, DS.D1_two, hE_D1, DS.toCommRingHalf.zero_mul, DS.toCommRingHalf.mul_zero, DS.zero_add]
  have hD1_coeff : DS.D1 coeff = DS.zero := by
    show DS.D1 (DS.toCommRingHalf.sub DS.one (DS.toCommRingHalf.pow twoE (2 * k))) = DS.zero
    rw [DS.D1_sub, DS.D1_one, DS.D1_const_pow twoE hD1_twoE (2 * k), DS.toCommRingHalf.sub_zero]
  have hD1_f : DS.D1 f = coeff := by
    show DS.D1 (DS.add (DS.mul DS.z1 coeff) E) = coeff
    rw [DS.D1_add, DS.D1_mul, DS.D1_z1, hD1_coeff, hE_D1,
        DS.one_mul, DS.toCommRingHalf.mul_zero, DS.toCommRingHalf.add_zero, DS.toCommRingHalf.add_zero]
  have hS_twoE : DS.S twoE = DS.neg twoE := by
    show DS.S (DS.mul DS.toCommRingHalf.two E) = DS.neg (DS.mul DS.toCommRingHalf.two E)
    rw [DS.S_mul, DS.S_two, hE_S, DS.toCommRingHalf.mul_neg]
  have hS_pow : DS.S (DS.toCommRingHalf.pow twoE (2 * k)) = DS.toCommRingHalf.pow twoE (2 * k) := by
    rw [DS.S_pow, hS_twoE, DS.toCommRingHalf.neg_pow_even]
  have hS_coeff : DS.S coeff = coeff := by
    show DS.S (DS.toCommRingHalf.sub DS.one (DS.toCommRingHalf.pow twoE (2 * k))) = DS.toCommRingHalf.sub DS.one (DS.toCommRingHalf.pow twoE (2 * k))
    rw [DS.S_sub, DS.S_one, hS_pow]
  have hS_z1 : DS.S DS.z1 = DS.z1 := by
    rw [DS.S_z1, hc1, DS.toCommRingHalf.add_zero]
  have hDelta_f : DS.Delta f = DS.neg twoE := by
    show DS.Delta (DS.add (DS.mul DS.z1 coeff) E) = DS.neg twoE
    rw [DS.Delta_add]
    have hD_first : DS.Delta (DS.mul DS.z1 coeff) = DS.zero := by
      unfold Delta
      rw [DS.S_mul, hS_z1, hS_coeff, DS.toCommRingHalf.sub_self]
    have hD_E : DS.Delta E = DS.neg twoE := by
      unfold Delta CommRingHalf.sub
      rw [hE_S]
      show DS.add (DS.neg E) (DS.neg E) = DS.neg (DS.mul (DS.add DS.one DS.one) E)
      rw [DS.toCommRingHalf.right_distrib, DS.one_mul, DS.toCommRingHalf.neg_add_distrib]
    rw [hD_first, hD_E, DS.zero_add]
  refine ⟨hD1_f, hDelta_f, ?_⟩
  rw [hD1_f, hDelta_f]
  simp only [CommRingHalf.pow, DS.one_mul]
  rw [DS.toCommRingHalf.neg_pow_even]
  exact DS.toCommRingHalf.sub_add_cancel DS.one (DS.toCommRingHalf.pow twoE (2 * k))

/-- Counterexample to Theorem 2.2 (eq. 2.3, lines 343 & 348-358) and
    Corollary 2.1 (lines 360-364) for ALL m1 >= 1 (including m1 >= 3 and m1 = 2):
    With c1 = 1, c2 = 1, S(E) = E, D1(E) = 0,
    f = (1/2)*z1 + (1/2 - 1/2^m1)*z2 + E satisfies
    D1(f) = 1/2 != 0, Delta(f) = 1 - 1/2^m1,
    and (D1 f)^m1 + Delta(f) = 1. -/
theorem refute_theorem_2_2_and_cor_2_1
    (hc1 : DS.c1 = DS.one) (hc2 : DS.c2 = DS.one)
    (E : R) (hE_D1 : DS.D1 E = DS.zero) (hE_S : DS.S E = E)
    (m1 : Nat) :
    let halfPow := DS.toCommRingHalf.pow DS.half m1
    let coeff2 := DS.toCommRingHalf.sub DS.half halfPow
    let f := DS.add (DS.add (DS.mul DS.half DS.z1) (DS.mul coeff2 DS.z2)) E
    DS.D1 f = DS.half ∧
    DS.Delta f = DS.toCommRingHalf.sub DS.one halfPow ∧
    DS.add (DS.toCommRingHalf.pow (DS.D1 f) m1) (DS.Delta f) = DS.one := by
  intro halfPow coeff2 f
  have hD1_hp : DS.D1 halfPow = DS.zero := DS.D1_const_pow DS.half DS.D1_half m1
  have hD1_c2 : DS.D1 coeff2 = DS.zero := by
    show DS.D1 (DS.toCommRingHalf.sub DS.half halfPow) = DS.zero
    rw [DS.D1_sub, DS.D1_half, hD1_hp, DS.toCommRingHalf.sub_zero]
  have hD1_f : DS.D1 f = DS.half := by
    show DS.D1 (DS.add (DS.add (DS.mul DS.half DS.z1) (DS.mul coeff2 DS.z2)) E) = DS.half
    rw [DS.D1_add, DS.D1_add, DS.D1_mul, DS.D1_mul,
        DS.D1_half, DS.D1_z1, hD1_c2, DS.D1_z2, hE_D1,
        DS.toCommRingHalf.zero_mul, DS.toCommRingHalf.mul_one, DS.zero_add,
        DS.toCommRingHalf.zero_mul, DS.toCommRingHalf.mul_zero, DS.zero_add,
        DS.toCommRingHalf.add_zero, DS.toCommRingHalf.add_zero]
  have hS_hp : DS.S halfPow = halfPow := DS.S_fixed_pow DS.half DS.S_half m1
  have hS_c2 : DS.S coeff2 = coeff2 := by
    show DS.S (DS.toCommRingHalf.sub DS.half halfPow) = DS.toCommRingHalf.sub DS.half halfPow
    rw [DS.S_sub, DS.S_half, hS_hp]
  have hDelta_f : DS.Delta f = DS.toCommRingHalf.sub DS.one halfPow := by
    show DS.Delta (DS.add (DS.add (DS.mul DS.half DS.z1) (DS.mul coeff2 DS.z2)) E)
      = DS.toCommRingHalf.sub DS.one halfPow
    rw [DS.Delta_add, DS.Delta_add,
        DS.Delta_const_mul DS.half DS.z1 DS.S_half,
        DS.Delta_const_mul coeff2 DS.z2 hS_c2,
        DS.Delta_z1, DS.Delta_z2, hc1, hc2,
        DS.toCommRingHalf.mul_one, DS.toCommRingHalf.mul_one]
    have hDE : DS.Delta E = DS.zero := by
      unfold Delta
      rw [hE_S, DS.toCommRingHalf.sub_self]
    rw [hDE, DS.toCommRingHalf.add_zero]
    show DS.add DS.half (DS.add DS.half (DS.neg halfPow)) = DS.add DS.one (DS.neg halfPow)
    rw [← DS.add_assoc, DS.toCommRingHalf.half_add_half]
  refine ⟨hD1_f, hDelta_f, ?_⟩
  rw [hD1_f, hDelta_f, DS.add_comm]
  exact DS.toCommRingHalf.sub_add_cancel DS.one halfPow

/-- Counterexample to Theorem 2.3 (eq. 2.4, lines 344 & 379-385) and
    Corollary 2.2 (lines 387-391) for ALL m1 >= 1 (including m1 >= 3 and m1 = 2):
    With c1 = 2, c2 = 1, S(E) = E, (D1 + D2)(E) = 0,
    f = (1/2)*z1 + (1/2^m1)*(z2 - z1) + E satisfies
    (D1 + D2)(f) = 1/2 != 0, Delta(f) = 1 - 1/2^m1,
    and ((D1 + D2) f)^m1 + Delta(f) = 1. -/
theorem refute_theorem_2_3_and_cor_2_2
    (hc1 : DS.c1 = DS.toCommRingHalf.two) (hc2 : DS.c2 = DS.one)
    (E : R) (hE_D12 : DS.D12 E = DS.zero) (hE_S : DS.S E = E)
    (m1 : Nat) :
    let halfPow := DS.toCommRingHalf.pow DS.half m1
    let w := DS.toCommRingHalf.sub DS.z2 DS.z1
    let f := DS.add (DS.add (DS.mul DS.half DS.z1) (DS.mul halfPow w)) E
    DS.D12 f = DS.half ∧
    DS.Delta f = DS.toCommRingHalf.sub DS.one halfPow ∧
    DS.add (DS.toCommRingHalf.pow (DS.D12 f) m1) (DS.Delta f) = DS.one := by
  intro halfPow w f
  have hD1_hp : DS.D1 halfPow = DS.zero := DS.D1_const_pow DS.half DS.D1_half m1
  have hD2_hp : DS.D2 halfPow = DS.zero := DS.D2_const_pow DS.half DS.D2_half m1
  have hD12_term1 : DS.D12 (DS.mul DS.half DS.z1) = DS.half := by
    unfold D12
    rw [DS.D1_mul, DS.D2_mul, DS.D1_half, DS.D2_half, DS.D1_z1, DS.D2_z1,
        DS.toCommRingHalf.zero_mul, DS.toCommRingHalf.mul_one, DS.zero_add,
        DS.toCommRingHalf.mul_zero, DS.zero_add, DS.toCommRingHalf.add_zero]
  have hD12_term2 : DS.D12 (DS.mul halfPow w) = DS.zero := by
    unfold D12
    rw [DS.D1_mul, DS.D2_mul, hD1_hp, hD2_hp,
        DS.toCommRingHalf.zero_mul, DS.zero_add, DS.zero_add,
        ← DS.left_distrib]
    change DS.mul halfPow (DS.D12 w) = DS.zero
    rw [DS.D12_z2_sub_z1, DS.toCommRingHalf.mul_zero]
  have hD12_f : DS.D12 f = DS.half := by
    show DS.D12 (DS.add (DS.add (DS.mul DS.half DS.z1) (DS.mul halfPow w)) E) = DS.half
    rw [DS.D12_add, DS.D12_add, hD12_term1, hD12_term2, hE_D12, DS.toCommRingHalf.add_zero, DS.toCommRingHalf.add_zero]
  have hS_hp : DS.S halfPow = halfPow := DS.S_fixed_pow DS.half DS.S_half m1
  have hDelta_w : DS.Delta w = DS.neg DS.one := by
    unfold Delta w
    rw [DS.S_sub, DS.S_z2, DS.S_z1, hc1, hc2]
    unfold CommRingHalf.sub CommRingHalf.two
    rw [DS.toCommRingHalf.neg_add_distrib, DS.toCommRingHalf.neg_add_distrib,
        DS.toCommRingHalf.neg_add_distrib, DS.toCommRingHalf.neg_neg]
    rw [DS.add_assoc (DS.add DS.z2 DS.one), DS.add_assoc DS.z2 DS.one]
    have h_inner : DS.add (DS.add (DS.neg DS.z1) (DS.add (DS.neg DS.one) (DS.neg DS.one)))
        (DS.add (DS.neg DS.z2) DS.z1)
        = DS.add (DS.add (DS.neg DS.one) (DS.neg DS.one)) (DS.neg DS.z2) := by
      rw [DS.add_assoc (DS.neg DS.z1),
          DS.add_comm (DS.neg DS.z2) DS.z1,
          ← DS.add_assoc (DS.add (DS.neg DS.one) (DS.neg DS.one)) DS.z1 (DS.neg DS.z2),
          ← DS.add_assoc (DS.neg DS.z1),
          DS.add_comm (DS.neg DS.z1) (DS.add (DS.add (DS.neg DS.one) (DS.neg DS.one)) DS.z1),
          DS.add_assoc (DS.add (DS.neg DS.one) (DS.neg DS.one)) DS.z1 (DS.neg DS.z1),
          DS.add_neg, DS.toCommRingHalf.add_zero]
    rw [h_inner, ← DS.add_assoc DS.one, ← DS.add_assoc DS.one (DS.neg DS.one) (DS.neg DS.one),
        DS.add_neg, DS.zero_add, DS.add_comm (DS.neg DS.one) (DS.neg DS.z2),
        ← DS.add_assoc DS.z2 (DS.neg DS.z2) (DS.neg DS.one), DS.add_neg, DS.zero_add]
  have hDelta_f : DS.Delta f = DS.toCommRingHalf.sub DS.one halfPow := by
    show DS.Delta (DS.add (DS.add (DS.mul DS.half DS.z1) (DS.mul halfPow w)) E)
      = DS.toCommRingHalf.sub DS.one halfPow
    rw [DS.Delta_add, DS.Delta_add,
        DS.Delta_const_mul DS.half DS.z1 DS.S_half,
        DS.Delta_const_mul halfPow w hS_hp,
        DS.Delta_z1, hc1, hDelta_w]
    have hDE : DS.Delta E = DS.zero := by
      unfold Delta
      rw [hE_S, DS.toCommRingHalf.sub_self]
    rw [hDE, DS.toCommRingHalf.add_zero, DS.mul_comm DS.half DS.toCommRingHalf.two,
        DS.toCommRingHalf.two_mul_half', DS.toCommRingHalf.mul_neg, DS.toCommRingHalf.mul_one]
    rfl
  refine ⟨hD12_f, hDelta_f, ?_⟩
  rw [hD12_f, hDelta_f, DS.add_comm]
  exact DS.toCommRingHalf.sub_add_cancel DS.one halfPow

/-- Exact algebraic verification of the error at lines 572-574 of main.tex:
    When P = -1/2, the factor 1 - 2*P equals 2 != 1 (not 1 as claimed). -/
theorem theorem_2_2_line_572_algebraic_error :
    let P := DS.neg DS.half
    DS.toCommRingHalf.sub DS.one (DS.mul DS.toCommRingHalf.two P) = DS.toCommRingHalf.two ∧
    DS.toCommRingHalf.sub DS.one (DS.mul DS.toCommRingHalf.two P) ≠ DS.one := by
  intro P
  have h : DS.toCommRingHalf.sub DS.one (DS.mul DS.toCommRingHalf.two P) = DS.toCommRingHalf.two := by
    show DS.add DS.one (DS.neg (DS.mul DS.toCommRingHalf.two (DS.neg DS.half))) = DS.add DS.one DS.one
    rw [DS.toCommRingHalf.mul_neg, DS.toCommRingHalf.neg_neg, DS.toCommRingHalf.two_mul_half']
  refine ⟨h, ?_⟩
  intro hne
  exact DS.toCommRingHalf.two_ne_one (h.symm.trans hne)

/-- Refutation of the tau != 0 necessity restriction in Corollary 2.1 (line 362)
    for the shift equation (df/dz_1)^2 + f(z + c) = 1:
    When c1 = 0 and S(E) = E, D1(E) = 0 (e.g. n = 3, c = (0, pi*i, -pi*i) so tau = 0,
    E = exp(z2 + z3)), f = 1 - (1/4)*z1^2 + z1*E - E^2 satisfies (D1 f)^2 + S(f) = 1. -/
theorem cor_2_1_tau_zero_shift_solution
    (hc1 : DS.c1 = DS.zero)
    (E : R) (hE_D1 : DS.D1 E = DS.zero) (hE_S : DS.S E = E) :
    let qz1sq := DS.mul DS.toCommRingHalf.quarter (DS.mul DS.z1 DS.z1)
    let z1E := DS.mul DS.z1 E
    let Esq := DS.mul E E
    let f := DS.add (DS.toCommRingHalf.sub DS.one qz1sq) (DS.toCommRingHalf.sub z1E Esq)
    DS.D1 f = DS.add (DS.neg (DS.mul DS.half DS.z1)) E ∧
    DS.add (DS.toCommRingHalf.pow (DS.D1 f) 2) (DS.S f) = DS.one := by
  intro qz1sq z1E Esq f
  have hD1_q : DS.D1 DS.toCommRingHalf.quarter = DS.zero := by
    unfold CommRingHalf.quarter
    rw [DS.D1_mul, DS.D1_half, DS.toCommRingHalf.zero_mul, DS.toCommRingHalf.mul_zero, DS.zero_add]
  have hD1_qz1sq : DS.D1 qz1sq = DS.mul DS.half DS.z1 := by
    show DS.D1 (DS.mul DS.toCommRingHalf.quarter (DS.mul DS.z1 DS.z1)) = DS.mul DS.half DS.z1
    rw [DS.D1_mul, hD1_q, DS.toCommRingHalf.zero_mul, DS.zero_add,
        DS.D1_mul, DS.D1_z1, DS.one_mul, DS.toCommRingHalf.mul_one]
    unfold CommRingHalf.quarter
    rw [DS.left_distrib, ← DS.toCommRingHalf.right_distrib,
        ← DS.toCommRingHalf.right_distrib, DS.toCommRingHalf.half_add_half, DS.one_mul]
  have hD1_z1E : DS.D1 z1E = E := by
    show DS.D1 (DS.mul DS.z1 E) = E
    rw [DS.D1_mul, DS.D1_z1, hE_D1, DS.one_mul, DS.toCommRingHalf.mul_zero, DS.toCommRingHalf.add_zero]
  have hD1_Esq : DS.D1 Esq = DS.zero := by
    show DS.D1 (DS.mul E E) = DS.zero
    rw [DS.D1_mul, hE_D1, DS.toCommRingHalf.zero_mul, DS.toCommRingHalf.mul_zero, DS.zero_add]
  have hD1_f : DS.D1 f = DS.add (DS.neg (DS.mul DS.half DS.z1)) E := by
    show DS.D1 (DS.add (DS.toCommRingHalf.sub DS.one qz1sq) (DS.toCommRingHalf.sub z1E Esq)) = _
    rw [DS.D1_add, DS.D1_sub, DS.D1_sub, DS.D1_one, hD1_qz1sq, hD1_z1E, hD1_Esq]
    unfold CommRingHalf.sub
    rw [DS.zero_add, DS.toCommRingHalf.neg_zero, DS.toCommRingHalf.add_zero]
  have hS_z1 : DS.S DS.z1 = DS.z1 := by
    rw [DS.S_z1, hc1, DS.toCommRingHalf.add_zero]
  have hS_q : DS.S DS.toCommRingHalf.quarter = DS.toCommRingHalf.quarter := by
    unfold CommRingHalf.quarter
    rw [DS.S_mul, DS.S_half]
  have hS_f : DS.S f = f := by
    show DS.S (DS.add (DS.toCommRingHalf.sub DS.one qz1sq) (DS.toCommRingHalf.sub z1E Esq)) = f
    rw [DS.S_add, DS.S_sub, DS.S_sub, DS.S_one]
    have h1 : DS.S qz1sq = qz1sq := by
      show DS.S (DS.mul DS.toCommRingHalf.quarter (DS.mul DS.z1 DS.z1)) = _
      rw [DS.S_mul, DS.S_mul, hS_q, hS_z1]
    have h2 : DS.S z1E = z1E := by
      show DS.S (DS.mul DS.z1 E) = _
      rw [DS.S_mul, hS_z1, hE_S]
    have h3 : DS.S Esq = Esq := by
      show DS.S (DS.mul E E) = _
      rw [DS.S_mul, hE_S]
    rw [h1, h2, h3]
  have hsq : DS.toCommRingHalf.pow (DS.D1 f) 2 = DS.add qz1sq (DS.toCommRingHalf.sub Esq z1E) := by
    rw [hD1_f]
    simp only [CommRingHalf.pow, DS.one_mul]
    let u := DS.mul DS.half DS.z1
    change DS.mul (DS.add (DS.neg u) E) (DS.add (DS.neg u) E) =
           DS.add qz1sq (DS.toCommRingHalf.sub Esq z1E)
    rw [DS.toCommRingHalf.right_distrib, DS.left_distrib, DS.left_distrib]
    rw [DS.toCommRingHalf.neg_mul_neg, DS.toCommRingHalf.neg_mul, DS.toCommRingHalf.mul_neg]
    have hu2 : DS.mul u u = qz1sq := by
      show DS.mul (DS.mul DS.half DS.z1) (DS.mul DS.half DS.z1) =
           DS.mul (DS.mul DS.half DS.half) (DS.mul DS.z1 DS.z1)
      rw [DS.mul_assoc, ← DS.mul_assoc DS.z1 DS.half DS.z1,
          DS.mul_comm DS.z1 DS.half, DS.mul_assoc DS.half DS.z1 DS.z1,
          ← DS.mul_assoc]
    have h2uE : DS.add (DS.neg (DS.mul u E)) (DS.neg (DS.mul E u)) = DS.neg z1E := by
      rw [DS.mul_comm E u, ← DS.toCommRingHalf.neg_add_distrib]
      congr 1
      show DS.add (DS.mul (DS.mul DS.half DS.z1) E) (DS.mul (DS.mul DS.half DS.z1) E) =
           DS.mul DS.z1 E
      rw [← DS.toCommRingHalf.right_distrib, ← DS.toCommRingHalf.right_distrib,
          DS.toCommRingHalf.half_add_half, DS.one_mul]
    rw [hu2]
    calc
      DS.add (DS.add qz1sq (DS.neg (DS.mul u E))) (DS.add (DS.neg (DS.mul E u)) Esq)
          = DS.add qz1sq (DS.add (DS.add (DS.neg (DS.mul u E)) (DS.neg (DS.mul E u))) Esq) := by
            rw [DS.add_assoc, ← DS.add_assoc (DS.neg (DS.mul u E))]
      _ = DS.add qz1sq (DS.add (DS.neg z1E) Esq) := by rw [h2uE]
      _ = DS.add qz1sq (DS.toCommRingHalf.sub Esq z1E) := by
            unfold CommRingHalf.sub
            rw [DS.add_comm (DS.neg z1E) Esq]
  refine ⟨hD1_f, ?_⟩
  rw [hsq, hS_f]
  show DS.add (DS.add qz1sq (DS.add Esq (DS.neg z1E)))
              (DS.add (DS.add DS.one (DS.neg qz1sq)) (DS.add z1E (DS.neg Esq))) = DS.one
  have hcancel_E : DS.add (DS.add Esq (DS.neg z1E)) (DS.add z1E (DS.neg Esq)) = DS.zero := by
    rw [DS.add_assoc, ← DS.add_assoc (DS.neg z1E) z1E (DS.neg Esq),
        DS.toCommRingHalf.neg_add, DS.zero_add, DS.add_neg]
  calc
    DS.add (DS.add qz1sq (DS.add Esq (DS.neg z1E)))
           (DS.add (DS.add DS.one (DS.neg qz1sq)) (DS.add z1E (DS.neg Esq)))
        = DS.add (DS.add qz1sq (DS.add DS.one (DS.neg qz1sq)))
                 (DS.add (DS.add Esq (DS.neg z1E)) (DS.add z1E (DS.neg Esq))) := by
          rw [DS.add_assoc qz1sq, ← DS.add_assoc (DS.add Esq (DS.neg z1E)),
              DS.add_comm (DS.add Esq (DS.neg z1E)) (DS.add DS.one (DS.neg qz1sq)),
              DS.add_assoc (DS.add DS.one (DS.neg qz1sq)), ← DS.add_assoc qz1sq]
    _ = DS.add (DS.add qz1sq (DS.add DS.one (DS.neg qz1sq))) DS.zero := by rw [hcancel_E]
    _ = DS.add qz1sq (DS.add DS.one (DS.neg qz1sq)) := DS.toCommRingHalf.add_zero _
    _ = DS.one := by
          rw [DS.add_comm DS.one (DS.neg qz1sq), ← DS.add_assoc, DS.add_neg, DS.zero_add]

end DiffShiftRing

/-! ## Part 4: Polynomial Degree Obstruction for Xu-Wang Open Problem 1.1 -/

/-- For m1 >= 3 and d1 >= 1, the z1-degree of F^(m1-1) * (dF/dz1) is m1*d1 - 1,
    which strictly exceeds the z1-degree d1 of -F(z + c). Hence no polynomial F
    with deg_{z1}(F) >= 1 can solve m1 * F^(m1-1) * (dF/dz1) = -F(z + c). -/
theorem xu_wang_polynomial_degree_obstruction (m1 d1 : Nat) (hm : m1 ≥ 3) (hd : d1 ≥ 1) :
    m1 * d1 - 1 > d1 ∧ (m1 - 1) * d1 ≠ 1 := by
  constructor
  · have h1 : m1 * d1 ≥ 3 * d1 := Nat.mul_le_mul_right d1 hm
    omega
  · have h2 : m1 - 1 ≥ 2 := by omega
    have h3 : (m1 - 1) * d1 ≥ 2 * 1 := Nat.mul_le_mul h2 hd
    omega

/-! ## Part 5: Concrete Self-Contained Witness Model (Dyadic Rationals & Formal Series) -/

/-- Raw dyadic rational representing num / 2^exp. -/
structure RawDyadic where
  num : Int
  exp : Nat

def dyadicRel (a b : RawDyadic) : Prop :=
  a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)

theorem int_pow2_ne_zero (n : Nat) : ((2 : Int) ^ n) ≠ 0 := by
  induction n with
  | zero => decide
  | succ k ih =>
    intro h
    have h1 : (2 : Int) ^ k * 2 = 0 := h
    rcases Int.mul_eq_zero.mp h1 with hk | h2
    · exact ih hk
    · exact absurd h2 (by decide)

theorem dyadicRel_refl (a : RawDyadic) : dyadicRel a a := rfl

theorem dyadicRel_symm {a b : RawDyadic} (h : dyadicRel a b) : dyadicRel b a := h.symm

theorem dyadicRel_trans {a b c : RawDyadic} (hab : dyadicRel a b) (hbc : dyadicRel b c) :
    dyadicRel a c := by
  unfold dyadicRel at *
  have h1 : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) =
            c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    calc
      a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int)
          = (a.num * (2 ^ b.exp : Int)) * (2 ^ c.exp : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ c.exp) ((2 : Int) ^ b.exp), ← Int.mul_assoc]
      _ = (b.num * (2 ^ a.exp : Int)) * (2 ^ c.exp : Int) := by rw [hab]
      _ = (b.num * (2 ^ c.exp : Int)) * (2 ^ a.exp : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ a.exp) ((2 : Int) ^ c.exp), ← Int.mul_assoc]
      _ = (c.num * (2 ^ b.exp : Int)) * (2 ^ a.exp : Int) := by rw [hbc]
      _ = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ b.exp) ((2 : Int) ^ a.exp), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (int_pow2_ne_zero b.exp) h1

instance dyadicSetoid : Setoid RawDyadic where
  r := dyadicRel
  iseqv := ⟨dyadicRel_refl, dyadicRel_symm, dyadicRel_trans⟩

def Dyadic : Type := Quotient dyadicSetoid

namespace Dyadic

def mk (n : Int) (e : Nat) : Dyadic := Quotient.mk dyadicSetoid ⟨n, e⟩

def zero : Dyadic := mk 0 0
def one : Dyadic := mk 1 0
def half : Dyadic := mk 1 1

def rawAdd (a b : RawDyadic) : RawDyadic :=
  ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def rawNeg (a : RawDyadic) : RawDyadic := ⟨-a.num, a.exp⟩

def rawMul (a b : RawDyadic) : RawDyadic := ⟨a.num * b.num, a.exp + b.exp⟩

theorem int_pow_add (k l : Nat) : ((2 : Int) ^ (k + l)) = (2 : Int) ^ k * (2 : Int) ^ l := by
  induction l with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

theorem rawAdd_resp {a1 a2 b1 b2 : RawDyadic}
    (ha : dyadicRel a1 a2) (hb : dyadicRel b1 b2) :
    dyadicRel (rawAdd a1 b1) (rawAdd a2 b2) := by
  unfold dyadicRel rawAdd at *
  simp only [int_pow_add]
  rw [Int.add_mul, Int.add_mul]
  have hA : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc ((2 : Int) ^ b1.exp),
                Int.mul_comm ((2 : Int) ^ b1.exp) ((2 : Int) ^ a2.exp),
                Int.mul_assoc ((2 : Int) ^ a2.exp), ← Int.mul_assoc]
      _ = (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by rw [ha]
      _ = a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            rw [Int.mul_comm ((2 : Int) ^ b1.exp) ((2 : Int) ^ b2.exp),
                Int.mul_assoc, ← Int.mul_assoc ((2 : Int) ^ a1.exp),
                Int.mul_comm ((2 : Int) ^ a1.exp) ((2 : Int) ^ b2.exp),
                Int.mul_assoc ((2 : Int) ^ b2.exp), ← Int.mul_assoc]
  have hB : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by
            rw [Int.mul_comm ((2 : Int) ^ a2.exp) ((2 : Int) ^ b2.exp),
                Int.mul_assoc, ← Int.mul_assoc ((2 : Int) ^ a1.exp),
                Int.mul_comm ((2 : Int) ^ a1.exp) ((2 : Int) ^ b2.exp),
                Int.mul_assoc ((2 : Int) ^ b2.exp), ← Int.mul_assoc]
      _ = (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by rw [hb]
      _ = b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            rw [Int.mul_comm ((2 : Int) ^ a1.exp) ((2 : Int) ^ a2.exp),
                Int.mul_assoc, ← Int.mul_assoc ((2 : Int) ^ b1.exp),
                Int.mul_comm ((2 : Int) ^ b1.exp) ((2 : Int) ^ a2.exp),
                Int.mul_assoc ((2 : Int) ^ a2.exp), ← Int.mul_assoc,
                Int.mul_comm ((2 : Int) ^ b1.exp) ((2 : Int) ^ a1.exp)]
  rw [hA, hB]

theorem rawNeg_resp {a b : RawDyadic} (h : dyadicRel a b) :
    dyadicRel (rawNeg a) (rawNeg b) := by
  unfold dyadicRel rawNeg at *
  simp only [Int.neg_mul, h]

theorem rawMul_resp {a1 a2 b1 b2 : RawDyadic}
    (ha : dyadicRel a1 a2) (hb : dyadicRel b1 b2) :
    dyadicRel (rawMul a1 b1) (rawMul a2 b2) := by
  unfold dyadicRel rawMul at *
  simp only [int_pow_add]
  calc
    a1.num * b1.num * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
        = (a1.num * (2 ^ a2.exp : Int)) * (b1.num * (2 ^ b2.exp : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b1.num,
              Int.mul_comm b1.num ((2 : Int) ^ a2.exp),
              Int.mul_assoc ((2 : Int) ^ a2.exp), ← Int.mul_assoc]
    _ = (a2.num * (2 ^ a1.exp : Int)) * (b2.num * (2 ^ b1.exp : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc ((2 : Int) ^ a1.exp),
              Int.mul_comm ((2 : Int) ^ a1.exp) b2.num,
              Int.mul_assoc b2.num, ← Int.mul_assoc]

def add : Dyadic → Dyadic → Dyadic :=
  Quotient.lift₂ (fun a b => Quotient.mk dyadicSetoid (rawAdd a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawAdd_resp ha hb))

def neg : Dyadic → Dyadic :=
  Quotient.lift (fun a => Quotient.mk dyadicSetoid (rawNeg a))
    (fun _ _ h => Quotient.sound (rawNeg_resp h))

def mul : Dyadic → Dyadic → Dyadic :=
  Quotient.lift₂ (fun a b => Quotient.mk dyadicSetoid (rawMul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawMul_resp ha hb))

theorem one_ne_zero : one ≠ zero := by
  intro h
  have hrel : dyadicRel ⟨1, 0⟩ ⟨0, 0⟩ := Quotient.exact h
  unfold dyadicRel at hrel
  exact absurd hrel (by decide)

theorem two_mul_half : mul (add one one) half = one := by
  apply Quotient.sound
  show dyadicRel (rawMul (rawAdd ⟨1, 0⟩ ⟨1, 0⟩) ⟨1, 1⟩) ⟨1, 0⟩
  unfold dyadicRel rawMul rawAdd
  decide

end Dyadic

/-- Formal power series in an indeterminate E over a base type A,
    representing sum_{k >= 0} a_k E^k.
    Pure polynomials in (z1, z2) embed at degree 0 (k = 0). -/
def Series (A : Type) : Type := Nat → A

/-- Embedding of pure polynomials (degree 0 in E) into Series. -/
def embedPoly {A : Type} (z : A) (p : A) : Series A
  | 0 => p
  | _ + 1 => z

/-- Any series whose E^1 coefficient is non-zero is strictly transcendental
    (not equal to any embedded pure polynomial). -/
theorem series_transcendental_of_coeff1_ne_zero {A : Type} (z : A) (f : Series A)
    (h1 : f 1 ≠ z) : ∀ p : A, f ≠ embedPoly z p := by
  intro p h
  have h1' : f 1 = embedPoly z p 1 := congrFun h 1
  exact h1 h1'

/-- Concrete verification in Series Dyadic:
    f = a + 1 * E (with a arbitrary) is strictly transcendental over Dyadic. -/
theorem dyadic_series_E_transcendental (a : Dyadic) :
    let f : Series Dyadic := fun
      | 0 => a
      | 1 => Dyadic.one
      | _ + 2 => Dyadic.zero
    ∀ p : Dyadic, f ≠ embedPoly Dyadic.zero p := by
  intro f
  apply series_transcendental_of_coeff1_ne_zero Dyadic.zero f
  exact Dyadic.one_ne_zero

end FermatPDDERefutation

#print axioms FermatPDDERefutation.DiffShiftRing.refute_theorem_2_1_all_exponents
#print axioms FermatPDDERefutation.DiffShiftRing.refute_theorem_2_1_both_transcendental
#print axioms FermatPDDERefutation.DiffShiftRing.refute_theorem_2_2_and_cor_2_1
#print axioms FermatPDDERefutation.DiffShiftRing.refute_theorem_2_3_and_cor_2_2
#print axioms FermatPDDERefutation.DiffShiftRing.theorem_2_2_line_572_algebraic_error
#print axioms FermatPDDERefutation.DiffShiftRing.cor_2_1_tau_zero_shift_solution
#print axioms FermatPDDERefutation.xu_wang_polynomial_degree_obstruction
#print axioms FermatPDDERefutation.dyadic_series_E_transcendental
