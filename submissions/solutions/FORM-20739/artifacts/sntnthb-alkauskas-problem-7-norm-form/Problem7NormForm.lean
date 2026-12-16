/-
  Complete Resolution of Problem 7 from G. Alkauskas,
  "Algebraic functions with Fermat property, eigenvalues of transfer operator
   and Riemann zeros, and other open problems" (arXiv:1609.09842, Section 4).

  For the cubic norm form of K = Q(alpha), alpha^3 - 3*alpha + 1 = 0,
  in the integral basis {1, alpha, alpha^2 - 2}:
      T(a, b, c) = a^3 - b^3 - c^3 - 3*a*b^2 - 3*a*c^2 + 3*a*b*c + 6*b^2*c - 3*b*c^2,
  we prove that for any field R of characteristic 0 (in particular R = C),
  and more generally any commutative integral domain R of characteristic 0,
  a pair of functions f, h : Z -> R satisfies
      T(f(a), f(b), f(c)) = h(T(a, b, c))   for all a, b, c in Z
  if and only if either:
    (1) f is constant:  exists C in R, forall n, f(n) = C,
        and h(m) = -C^3 for all m in Im(T); or
    (2) f is linear:    exists lam in R, forall n, f(n) = lam * n,
        and h(m) = lam^3 * m for all m in Im(T).

  As an immediate corollary, when f = h and R contains i with i^2 = -1,
  we recover Alkauskas's 2005 classification of the five solutions:
  f(n) = 0, i, -i, n, -n.

  Standalone pure Lean 4 (v4.36.0), Init-only (zero external imports).
-/

namespace Problem7NormForm

open Lean.Grind

local instance {R : Type u} [CommRing R] : NatCast R := Semiring.natCast
local instance {R : Type u} [CommRing R] : IntCast R := Ring.intCast

/-- The cubic norm form T(a, b, c) = N(a + b*alpha + c*(alpha^2 - 2))
    for alpha^3 - 3*alpha + 1 = 0, defined over any commutative ring R. -/
def normT {R : Type u} [CommRing R] (a b c : R) : R :=
  a ^ 3 - b ^ 3 - c ^ 3 - 3 * a * b ^ 2 - 3 * a * c ^ 2
    + 3 * a * b * c + 6 * b ^ 2 * c - 3 * b * c ^ 2

/-- The image of the integer norm form T : Z^3 -> Z. -/
def inNormImage (m : Int) : Prop :=
  ∃ a b c : Int, normT a b c = m

/-- The functional equation of Problem 7:
    T(f(a), f(b), f(c)) = h(T(a, b, c)) for all a, b, c in Z. -/
def isNormPseudoAuto {R : Type u} [CommRing R] (f h : Int → R) : Prop :=
  ∀ a b c : Int, normT (f a) (f b) (f c) = h (normT a b c)

/-! ### Helper lemmas for characteristic-0 integral domains and fields -/

private theorem ofNat_ne_zero {R : Type u} [CommRing R] [IsCharP R 0]
    {n : Nat} (hn : n ≠ 0) : (OfNat.ofNat n : R) ≠ 0 := by
  intro h
  have h0 : (OfNat.ofNat n : R) = (OfNat.ofNat 0 : R) := h
  have heq : n % 0 = 0 % 0 := (IsCharP.ofNat_ext_iff (α := R) (p := 0)).mp h0
  simp at heq
  exact hn heq

private theorem natCast_eq_ofNat {R : Type u} [CommRing R] (n : Nat) :
    (NatCast.natCast n : R) = OfNat.ofNat n :=
  (Semiring.ofNat_eq_natCast n).symm

private theorem intCast_ofNat_eq_natCast {R : Type u} [CommRing R] (n : Nat) :
    (IntCast.intCast (n : Int) : R) = (NatCast.natCast n : R) := by
  have h1 : (IntCast.intCast (OfNat.ofNat n : Int) : R) = OfNat.ofNat n :=
    Ring.intCast_ofNat n
  have h2 : (n : Int) = (OfNat.ofNat n : Int) := rfl
  rw [h2, h1, Semiring.ofNat_eq_natCast]

private theorem intCast_neg_eq {R : Type u} [CommRing R] (i : Int) :
    (IntCast.intCast (-i) : R) = -(IntCast.intCast i : R) :=
  Ring.intCast_neg i

private theorem natCast_ne_zero {R : Type u} [CommRing R] [IsCharP R 0]
    {n : Nat} (hn : n ≠ 0) : (NatCast.natCast n : R) ≠ 0 := by
  rw [natCast_eq_ofNat]
  exact ofNat_ne_zero hn

private theorem field_mul_eq_zero {R : Type u} [Field R] {x y : R}
    (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have hinv : x * x⁻¹ = 1 := Field.mul_inv_cancel hx
    have : y = x⁻¹ * (x * y) := by grind
    rw [h] at this
    grind

private theorem pow_three_eq_zero {R : Type u} [CommRing R]
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) {x : R}
    (h : x ^ 3 = 0) : x = 0 := by
  have h1 : x * (x * x) = 0 := by grind
  rcases hdom x (x * x) h1 with hx | hxx
  · exact hx
  · rcases hdom x x hxx with hx | hx <;> exact hx

private theorem intCast_normT {R : Type u} [CommRing R] (a b c : Int) :
    (IntCast.intCast (normT a b c) : R) =
      normT (IntCast.intCast a : R) (IntCast.intCast b : R) (IntCast.intCast c : R) := by
  unfold normT
  grind

/-! ### Norm-preserving integer identities -/

private theorem normT_int_0_neg_n_0 (n : Int) : normT 0 (-n) 0 = normT n 0 0 := by
  unfold normT; grind

private theorem normT_int_0_0_neg_n (n : Int) : normT 0 0 (-n) = normT n 0 0 := by
  unfold normT; grind

private theorem normT_int_0_n_n (n : Int) : normT 0 n n = normT n 0 0 := by
  unfold normT; grind

private theorem normT_int_neg_n_neg_n_neg_n (n : Int) :
    normT (-n) (-n) (-n) = normT n 0 0 := by
  unfold normT; grind

private theorem normT_int_n_neg_n_n (n : Int) :
    normT n (-n) n = normT n 0 0 := by
  unfold normT; grind

private theorem normT_int_galois (a b c : Int) :
    normT a b c = normT a (-c) (b - c) := by
  unfold normT; grind

private theorem normT_int_unit_2 : normT (-2 : Int) 0 (-1) = normT 0 1 0 := by
  unfold normT; grind

private theorem normT_int_collision_2 :
    normT (-2 : Int) (-2) (-1) = normT 1 0 0 := by
  unfold normT; grind

/-! ### Algebraic factorization identities over any commutative ring R -/

private theorem id_step1_a {R : Type u} [CommRing R] (y z : R) :
    normT z y z - normT y y y = 3 * z * (y - z) * (y + z) := by
  unfold normT; grind

private theorem id_step1_b {R : Type u} [CommRing R] (y z : R) :
    normT z z y - normT y y y = -(3 * z * (y - z) * (2 * y - z)) := by
  unfold normT; grind

private theorem id_step1_c {R : Type u} [CommRing R] (x z : R) :
    normT x z z - normT z x x = 3 * x * z * (x - z) := by
  unfold normT; grind

private theorem id_step1_d {R : Type u} [CommRing R] (x y z : R) :
    normT x z z - normT y y y = x ^ 3 - 3 * x * z ^ 2 + y ^ 3 + z ^ 3 := by
  unfold normT; grind

private theorem id_step1_e {R : Type u} [CommRing R] (x y : R) :
    normT y y y - normT x y x = 3 * x * (x - y) * (x + y) := by
  unfold normT; grind

private theorem id_step2_a {R : Type u} [CommRing R] (c u : R) :
    normT 0 c 0 - normT (-u) 0 (-c) = (u - 2 * c) * (u + c) ^ 2 := by
  unfold normT; grind

private theorem id_step2_b {R : Type u} [CommRing R] (c : R) :
    normT c c (-c) - normT c 0 0 = -(18 * c ^ 3) := by
  unfold normT; grind

private theorem id_step3_1 {R : Type u} [CommRing R] (x c m : R) :
    normT 0 x c - normT 0 (-c) ((m - 1) * c) =
      -(x - m * c) * (x ^ 2 + (m - 6) * c * x + (m ^ 2 - 6 * m + 3) * c ^ 2) := by
  unfold normT; grind

private theorem id_step3_2 {R : Type u} [CommRing R] (x c m : R) :
    normT 0 x (2 * c) - normT 0 (-(2 * c)) ((m - 2) * c) =
      -(x - m * c) * (x ^ 2 + (m - 12) * c * x + (m ^ 2 - 12 * m + 12) * c ^ 2) := by
  unfold normT; grind

private theorem id_step3_diff {R : Type u} [CommRing R] (x c m : R) :
    (x ^ 2 + (m - 6) * c * x + (m ^ 2 - 6 * m + 3) * c ^ 2) -
      (x ^ 2 + (m - 12) * c * x + (m ^ 2 - 12 * m + 12) * c ^ 2) =
      3 * c * (2 * x + (2 * m - 3) * c) := by
  grind

private theorem id_step3_elim {R : Type u} [CommRing R] (x c m : R)
    (hlin : 2 * x + (2 * m - 3) * c = 0) :
    4 * (x ^ 2 + (m - 6) * c * x + (m ^ 2 - 6 * m + 3) * c ^ 2) =
      (4 * m ^ 2 - 6 * m - 15) * c ^ 2 := by
  grind

private theorem id_homog {R : Type u} [CommRing R] (lam a b c : R) :
    normT (lam * a) (lam * b) (lam * c) = lam ^ 3 * normT a b c := by
  unfold normT; grind

private theorem id_const {R : Type u} [CommRing R] (C : R) :
    normT C C C = -(C ^ 3) := by
  unfold normT; grind

/-! ### Step 1: Dichotomy at f(0) — either f is constant or f(0) = 0 and f is odd -/

private theorem eq_of_normT_eq {R : Type u} [CommRing R] {f h : Int → R}
    (hf : isNormPseudoAuto f h) {a1 b1 c1 a2 b2 c2 : Int}
    (heq : normT a1 b1 c1 = normT a2 b2 c2) :
    normT (f a1) (f b1) (f c1) = normT (f a2) (f b2) (f c2) := by
  rw [hf a1 b1 c1, hf a2 b2 c2, heq]

/-- If f(0) != 0, then f(n) = f(0) for every integer n. -/
theorem step1_const_of_f0_ne_zero {R : Type u} [CommRing R] [IsCharP R 0]
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0)
    {f h : Int → R} (hf : isNormPseudoAuto f h) (hz : f 0 ≠ 0) :
    ∀ n : Int, f n = f 0 := by
  intro n
  let x : R := f n
  let y : R := f (-n)
  let z : R := f 0
  have h1 : normT z y z = normT y y y :=
    eq_of_normT_eq hf (by rw [normT_int_0_neg_n_0, normT_int_neg_n_neg_n_neg_n])
  have h2 : normT z z y = normT y y y :=
    eq_of_normT_eq hf (by rw [normT_int_0_0_neg_n, normT_int_neg_n_neg_n_neg_n])
  have h3 : normT x z z = normT z x x :=
    eq_of_normT_eq hf (by rw [normT_int_0_n_n])
  have h4 : normT x z z = normT y y y :=
    eq_of_normT_eq hf (by rw [normT_int_neg_n_neg_n_neg_n])
  have h3_ne : (3 : R) ≠ 0 := ofNat_ne_zero (by decide)
  have h2_ne : (2 : R) ≠ 0 := ofNat_ne_zero (by decide)
  have hz' : z ≠ 0 := hz
  -- Show y = z using id_step1_a and id_step1_b
  have hyz : y = z := by
    by_cases hne : y = z
    · exact hne
    · have hsub : y - z ≠ 0 := by intro h0; apply hne; grind
      have ha : 3 * z * (y - z) * (y + z) = 0 := by
        rw [← id_step1_a, h1]; grind
      have hb : 3 * z * (y - z) * (2 * y - z) = 0 := by
        have : -(3 * z * (y - z) * (2 * y - z)) = 0 := by
          rw [← id_step1_b, h2]; grind
        grind
      have h3z_ne : 3 * z ≠ 0 := by
        intro h0
        rcases hdom 3 z h0 with h30 | hz0
        · exact h3_ne h30
        · exact hz' hz0
      have h3zyz_ne : 3 * z * (y - z) ≠ 0 := by
        intro h0
        rcases hdom (3 * z) (y - z) h0 with hA | hB
        · exact h3z_ne hA
        · exact hsub hB
      have hypz : y + z = 0 := by
        rcases hdom (3 * z * (y - z)) (y + z) ha with hA | hB
        · exact False.elim (h3zyz_ne hA)
        · exact hB
      have h2ymz : 2 * y - z = 0 := by
        rcases hdom (3 * z * (y - z)) (2 * y - z) hb with hA | hB
        · exact False.elim (h3zyz_ne hA)
        · exact hB
      have h3z0 : 3 * z = 0 := by grind
      exact False.elim (h3z_ne h3z0)
  -- Show x = z using id_step1_c and id_step1_d
  have hc : 3 * x * z * (x - z) = 0 := by
    rw [← id_step1_c, h3]; grind
  rcases hdom (3 * x * z) (x - z) hc with h3xz | hxz
  · rcases hdom (3 * x) z h3xz with h3x | hz0
    · rcases hdom 3 x h3x with h30 | hx0
      · exact False.elim (h3_ne h30)
      · have hd : x ^ 3 - 3 * x * z ^ 2 + y ^ 3 + z ^ 3 = 0 := by
          rw [← id_step1_d, h4]; grind
        rw [hx0, hyz] at hd
        have h2z3 : 2 * z ^ 3 = 0 := by grind
        rcases hdom 2 (z ^ 3) h2z3 with h20 | hz3
        · exact False.elim (h2_ne h20)
        · exact False.elim (hz' (pow_three_eq_zero hdom hz3))
    · exact False.elim (hz' hz0)
  · change x = z; grind

/-- If f(0) = 0, then f(-n) = -f(n) for every integer n. -/
theorem step1_odd_of_f0_eq_zero {R : Type u} [CommRing R] [IsCharP R 0]
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0)
    {f h : Int → R} (hf : isNormPseudoAuto f h) (hz : f 0 = 0) :
    ∀ n : Int, f (-n) = -f n := by
  intro n
  let x : R := f n
  let y : R := f (-n)
  have h4 : normT x 0 0 = normT y y y := by
    rw [← hz]
    exact eq_of_normT_eq hf (by rw [normT_int_neg_n_neg_n_neg_n])
  have h5 : normT y y y = normT x y x :=
    eq_of_normT_eq hf (by rw [normT_int_neg_n_neg_n_neg_n, normT_int_n_neg_n_n])
  have h3_ne : (3 : R) ≠ 0 := ofNat_ne_zero (by decide)
  have h2_ne : (2 : R) ≠ 0 := ofNat_ne_zero (by decide)
  have hd : x ^ 3 + y ^ 3 = 0 := by
    have : x ^ 3 - 3 * x * (0 : R) ^ 2 + y ^ 3 + (0 : R) ^ 3 = 0 := by
      rw [← id_step1_d, h4]; grind
    grind
  have he : 3 * x * (x - y) * (x + y) = 0 := by
    rw [← id_step1_e, h5]; grind
  rcases hdom (3 * x * (x - y)) (x + y) he with hleft | hxpy
  · rcases hdom (3 * x) (x - y) hleft with h3x | hxmy
    · rcases hdom 3 x h3x with h30 | hx0
      · exact False.elim (h3_ne h30)
      · rw [hx0] at hd
        have hy3 : y ^ 3 = 0 := by grind
        have hy0 : y = 0 := pow_three_eq_zero hdom hy3
        change y = -x; grind
    · have hxy : x = y := by grind
      rw [hxy] at hd
      have h2y3 : 2 * y ^ 3 = 0 := by grind
      rcases hdom 2 (y ^ 3) h2y3 with h20 | hy3
      · exact False.elim (h2_ne h20)
      · have hy0 : y = 0 := pow_three_eq_zero hdom hy3
        change y = -x; grind
  · change y = -x; grind

/-! ### Step 2: Determination of f(2) = 2 * f(1) when f(0) = 0 -/

/-- When f(0) = 0 and f is odd, f(2) = 2 * f(1). -/
theorem step2_f2 {R : Type u} [CommRing R] [IsCharP R 0]
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0)
    {f h : Int → R} (hf : isNormPseudoAuto f h)
    (hz : f 0 = 0) (hodd : ∀ n : Int, f (-n) = -f n) :
    f 2 = 2 * f 1 := by
  let c : R := f 1
  let u : R := f 2
  have h1 : normT 0 c 0 = normT (-u) 0 (-c) := by
    have heq := eq_of_normT_eq hf normT_int_unit_2.symm
    have hm2 : f (-2) = -u := hodd 2
    have hm1 : f (-1) = -c := hodd 1
    rw [hz, hm2, hm1] at heq
    exact heq
  have hfac : (u - 2 * c) * (u + c) ^ 2 = 0 := by
    rw [← id_step2_a, h1]; grind
  rcases hdom (u - 2 * c) ((u + c) ^ 2) hfac with hlin | hsq
  · change u = 2 * c; grind
  · have huc : u + c = 0 := by
      have : (u + c) * (u + c) = 0 := by grind
      rcases hdom (u + c) (u + c) this with h0 | h0 <;> exact h0
    have h2 : normT c c (-c) = normT c 0 0 := by
      have heq := eq_of_normT_eq hf normT_int_collision_2
      have hm2 : f (-2) = c := by rw [hodd 2]; change -u = c; grind
      have hm1 : f (-1) = -c := hodd 1
      rw [hm2, hm1, hz] at heq
      exact heq
    have h18c3 : 18 * c ^ 3 = 0 := by
      have : -(18 * c ^ 3) = 0 := by rw [← id_step2_b, h2]; grind
      grind
    have h18_ne : (18 : R) ≠ 0 := ofNat_ne_zero (by decide)
    rcases hdom 18 (c ^ 3) h18c3 with h180 | hc3
    · exact False.elim (h18_ne h180)
    · have hc0 : c = 0 := pow_three_eq_zero hdom hc3
      change u = 2 * c; grind

/-! ### Step 3: Strong induction for f(n) = n * f(1) on all integers -/

/-- Strong induction on Nat: when f(0) = 0, f is odd, and f(2) = 2 * f(1),
    we have f(n) = n * f(1) for every natural number n. -/
theorem step3_nat_linear {R : Type u} [CommRing R] [IsCharP R 0]
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0)
    {f h : Int → R} (hf : isNormPseudoAuto f h)
    (hz : f 0 = 0) (hodd : ∀ n : Int, f (-n) = -f n) (hf2 : f 2 = 2 * f 1) :
    ∀ n : Nat, f (n : Int) = (NatCast.natCast n : R) * f 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      change f 0 = (NatCast.natCast 0 : R) * f 1
      rw [hz, natCast_eq_ofNat]
      grind
    | 1 =>
      change f 1 = (NatCast.natCast 1 : R) * f 1
      rw [natCast_eq_ofNat]
      grind
    | 2 =>
      change f 2 = (NatCast.natCast 2 : R) * f 1
      rw [hf2, natCast_eq_ofNat]
    | m + 3 =>
      let M : Nat := m + 3
      let MR : R := NatCast.natCast M
      let c : R := f 1
      let x : R := f (M : Int)
      have hM1 : f ((M - 1 : Nat) : Int) = (NatCast.natCast (M - 1) : R) * c :=
        ih (M - 1) (by omega)
      have hM2 : f ((M - 2 : Nat) : Int) = (NatCast.natCast (M - 2) : R) * c :=
        ih (M - 2) (by omega)
      -- First Galois collision: T(0, M, 1) = T(0, -1, M - 1)
      have heq1 : normT 0 x c = normT 0 (-c) ((MR - 1) * c) := by
        have hcol := eq_of_normT_eq hf (normT_int_galois 0 (M : Int) 1)
        have hsub1 : (M : Int) - 1 = ((M - 1 : Nat) : Int) := by omega
        have hm1 : f (-1) = -c := hodd 1
        rw [hz, hm1, hsub1, hM1] at hcol
        have hcast1 : (NatCast.natCast (M - 1) : R) = MR - 1 := by
          have hadd : (M - 1) + 1 = M := by omega
          have : (NatCast.natCast ((M - 1) + 1) : R) = MR := congrArg NatCast.natCast hadd
          grind
        rw [hcast1] at hcol
        exact hcol
      -- Case c = 0 is immediate
      by_cases hc0 : c = 0
      · rw [hc0] at heq1
        have hx3 : x ^ 3 = 0 := by
          unfold normT at heq1
          grind
        have hx0 : x = 0 := pow_three_eq_zero hdom hx3
        change x = MR * c
        rw [hx0, hc0]
        grind
      · -- Case c != 0: also use second Galois collision T(0, M, 2) = T(0, -2, M - 2)
        have heq2 : normT 0 x (2 * c) = normT 0 (-(2 * c)) ((MR - 2) * c) := by
          have hcol := eq_of_normT_eq hf (normT_int_galois 0 (M : Int) 2)
          have hsub2 : (M : Int) - 2 = ((M - 2 : Nat) : Int) := by omega
          have hm2 : f (-2) = -(2 * c) := by rw [hodd 2, hf2]
          rw [hz, hf2, hm2, hsub2, hM2] at hcol
          have hcast2 : (NatCast.natCast (M - 2) : R) = MR - 2 := by
            have hadd : (M - 2) + 2 = M := by omega
            have : (NatCast.natCast ((M - 2) + 2) : R) = MR := congrArg NatCast.natCast hadd
            grind
          rw [hcast2] at hcol
          exact hcol
        -- Factor both collisions
        have hfac1 : -(x - MR * c) *
            (x ^ 2 + (MR - 6) * c * x + (MR ^ 2 - 6 * MR + 3) * c ^ 2) = 0 := by
          rw [← id_step3_1, heq1]; grind
        have hfac2 : -(x - MR * c) *
            (x ^ 2 + (MR - 12) * c * x + (MR ^ 2 - 12 * MR + 12) * c ^ 2) = 0 := by
          rw [← id_step3_2, heq2]; grind
        by_cases hdone : x = MR * c
        · exact hdone
        · have hne : -(x - MR * c) ≠ 0 := by intro h0; apply hdone; grind
          have hQ1 : x ^ 2 + (MR - 6) * c * x + (MR ^ 2 - 6 * MR + 3) * c ^ 2 = 0 := by
            rcases hdom (-(x - MR * c)) _ hfac1 with hA | hB
            · exact False.elim (hne hA)
            · exact hB
          have hQ2 : x ^ 2 + (MR - 12) * c * x + (MR ^ 2 - 12 * MR + 12) * c ^ 2 = 0 := by
            rcases hdom (-(x - MR * c)) _ hfac2 with hA | hB
            · exact False.elim (hne hA)
            · exact hB
          -- Subtract Q1 - Q2 = 3 * c * (2 * x + (2 * MR - 3) * c) = 0
          have h3c_lin : 3 * c * (2 * x + (2 * MR - 3) * c) = 0 := by
            rw [← id_step3_diff, hQ1, hQ2]; grind
          have h3_ne : (3 : R) ≠ 0 := ofNat_ne_zero (by decide)
          have hlin : 2 * x + (2 * MR - 3) * c = 0 := by
            rcases hdom (3 * c) (2 * x + (2 * MR - 3) * c) h3c_lin with h3c0 | hL
            · rcases hdom 3 c h3c0 with h30 | hc0'
              · exact False.elim (h3_ne h30)
              · exact False.elim (hc0 hc0')
            · exact hL
          -- Eliminate x from 4 * Q1 = (4 * MR^2 - 6 * MR - 15) * c^2 = 0
          have helim : (4 * MR ^ 2 - 6 * MR - 15) * c ^ 2 = 0 := by
            rw [← id_step3_elim x c MR hlin, hQ1]; grind
          have hc2_ne : c ^ 2 ≠ 0 := by
            intro h0
            have : c * c = 0 := by grind
            rcases hdom c c this with hc0' | hc0' <;> exact hc0 hc0'
          have hpoly0 : 4 * MR ^ 2 - 6 * MR - 15 = 0 := by
            rcases hdom (4 * MR ^ 2 - 6 * MR - 15) (c ^ 2) helim with hP | hC
            · exact hP
            · exact False.elim (hc2_ne hC)
          -- For M = m + 3 >= 3, k = 4*M^2 - 6*M - 15 >= 3 > 0 in Nat, contradicting Char 0
          let k : Nat := 4 * M ^ 2 - 6 * M - 15
          have hsq : M ^ 2 = M * M := by grind
          have h1 : M * M ≥ 3 * M := Nat.mul_le_mul_right M (by omega)
          have hk_pos : k ≠ 0 := by omega
          have heq_nat : k + (6 * M + 15) = 4 * M ^ 2 := by omega
          have heq_R : (NatCast.natCast (k + (6 * M + 15)) : R) =
              (NatCast.natCast (4 * M ^ 2) : R) :=
            congrArg NatCast.natCast heq_nat
          have hk_cast : (NatCast.natCast k : R) = 4 * MR ^ 2 - 6 * MR - 15 := by
            grind
          rw [← hk_cast] at hpoly0
          exact False.elim (natCast_ne_zero hk_pos hpoly0)

/-- Extension from Nat to all of Int using oddness. -/
theorem step3_int_linear {R : Type u} [CommRing R] [IsCharP R 0]
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0)
    {f h : Int → R} (hf : isNormPseudoAuto f h) (hz : f 0 = 0) :
    ∀ n : Int, f n = (IntCast.intCast n : R) * f 1 := by
  have hodd := step1_odd_of_f0_eq_zero hdom hf hz
  have hf2 := step2_f2 hdom hf hz hodd
  have hnat := step3_nat_linear hdom hf hz hodd hf2
  intro n
  cases n with
  | ofNat k =>
    change f (k : Int) = (IntCast.intCast (k : Int) : R) * f 1
    rw [intCast_ofNat_eq_natCast]
    exact hnat k
  | negSucc k =>
    have hneg : Int.negSucc k = -((k + 1 : Nat) : Int) := by omega
    rw [hneg, hodd ((k + 1 : Nat) : Int), hnat (k + 1), intCast_neg_eq,
        intCast_ofNat_eq_natCast]
    grind

/-! ### Main Theorems: Complete Classification for Problem 7 (arXiv:1609.09842) -/

/-- Complete necessary-and-sufficient classification of all pairs (f, h) : Z -> R
    satisfying T(f(a), f(b), f(c)) = h(T(a, b, c)) over any commutative integral
    domain R of characteristic 0. -/
theorem problem7_domain_classification {R : Type u} [CommRing R] [IsCharP R 0]
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0)
    (f h : Int → R) :
    isNormPseudoAuto f h ↔
      (∃ C : R, (∀ n : Int, f n = C) ∧ (∀ m : Int, inNormImage m → h m = -(C ^ 3))) ∨
      (∃ lam : R, (∀ n : Int, f n = lam * (IntCast.intCast n : R)) ∧
        (∀ m : Int, inNormImage m → h m = lam ^ 3 * (IntCast.intCast m : R))) := by
  constructor
  · intro hf
    by_cases hz : f 0 = 0
    · right
      refine ⟨f 1, ?_, ?_⟩
      · intro n
        have := step3_int_linear hdom hf hz n
        grind
      · intro m ⟨a, b, c, habc⟩
        rw [← habc, ← hf a b c]
        rw [step3_int_linear hdom hf hz a,
            step3_int_linear hdom hf hz b,
            step3_int_linear hdom hf hz c]
        have h1 : normT ((IntCast.intCast a : R) * f 1)
            ((IntCast.intCast b : R) * f 1) ((IntCast.intCast c : R) * f 1) =
            normT (f 1 * (IntCast.intCast a : R))
              (f 1 * (IntCast.intCast b : R)) (f 1 * (IntCast.intCast c : R)) := by
          unfold normT; grind
        rw [h1, id_homog, ← intCast_normT]
    · left
      have hconst := step1_const_of_f0_ne_zero hdom hf hz
      refine ⟨f 0, hconst, ?_⟩
      intro m ⟨a, b, c, habc⟩
      rw [← habc, ← hf a b c, hconst a, hconst b, hconst c, id_const]
  · intro hdisj a b c
    rcases hdisj with ⟨C, hfC, hhC⟩ | ⟨lam, hflam, hhlam⟩
    · rw [hfC a, hfC b, hfC c, id_const, hhC (normT a b c) ⟨a, b, c, rfl⟩]
    · rw [hflam a, hflam b, hflam c, id_homog,
          hhlam (normT a b c) ⟨a, b, c, rfl⟩, intCast_normT]

/-- Complete classification for Problem 7 over any field R of characteristic 0
    (in particular R = C, as posed in arXiv:1609.09842 Section 4). -/
theorem problem7_field_classification {R : Type u} [Field R] [IsCharP R 0]
    (f h : Int → R) :
    isNormPseudoAuto f h ↔
      (∃ C : R, (∀ n : Int, f n = C) ∧ (∀ m : Int, inNormImage m → h m = -(C ^ 3))) ∨
      (∃ lam : R, (∀ n : Int, f n = lam * (IntCast.intCast n : R)) ∧
        (∀ m : Int, inNormImage m → h m = lam ^ 3 * (IntCast.intCast m : R))) :=
  problem7_domain_classification (fun _ _ hxy => field_mul_eq_zero hxy) f h

/-- Concrete specialization to integer-valued functions f, h : Z -> Z
    (zero typeclass hypotheses). -/
theorem problem7_int_classification (f h : Int → Int) :
    isNormPseudoAuto f h ↔
      (∃ C : Int, (∀ n : Int, f n = C) ∧ (∀ m : Int, inNormImage m → h m = -(C ^ 3))) ∨
      (∃ lam : Int, (∀ n : Int, f n = lam * n) ∧
        (∀ m : Int, inNormImage m → h m = lam ^ 3 * m)) := by
  have hchar : IsCharP Int 0 := ⟨by intro x y; change (x : Int) = (y : Int) ↔ x % 0 = y % 0; omega⟩
  have hdom : ∀ x y : Int, x * y = 0 → x = 0 ∨ y = 0 := fun _ _ => Int.mul_eq_zero.mp
  have hmain := @problem7_domain_classification Int _ hchar hdom f h
  simpa using hmain

/-- Corollary (recovering Alkauskas 2005): when f = h in any field R of
    characteristic 0 containing an element i with i^2 = -1 (such as R = C),
    the exact solutions are the five functions f(n) = 0, i, -i, n, -n. -/
theorem corollary_alkauskas_2005_f_eq_h {R : Type u} [Field R] [IsCharP R 0]
    (i : R) (hi : i ^ 2 = -1) (f : Int → R) :
    isNormPseudoAuto f f ↔
      (∀ n : Int, f n = 0) ∨
      (∀ n : Int, f n = i) ∨
      (∀ n : Int, f n = -i) ∨
      (∀ n : Int, f n = (IntCast.intCast n : R)) ∨
      (∀ n : Int, f n = -(IntCast.intCast n : R)) := by
  have h1_img : inNormImage 1 := ⟨1, 0, 0, by unfold normT; grind⟩
  constructor
  · intro hf
    rcases (problem7_field_classification f f).mp hf with ⟨C, hfC, hhC⟩ | ⟨lam, hflam, hhlam⟩
    · have hC : C = -(C ^ 3) := by
        have h1 := hhC 1 h1_img
        rw [hfC 1] at h1
        exact h1
      have hfac : C * ((C - i) * (C + i)) = 0 := by grind
      rcases field_mul_eq_zero hfac with hC0 | hCi
      · left; intro n; rw [hfC n, hC0]
      · rcases field_mul_eq_zero hCi with hCmi | hCpi
        · right; left; intro n; rw [hfC n]; grind
        · right; right; left; intro n; rw [hfC n]; grind
    · have hlam : lam = lam ^ 3 := by
        have h1 := hhlam 1 h1_img
        rw [hflam 1] at h1
        grind
      have hfac : lam * ((lam - 1) * (lam + 1)) = 0 := by grind
      rcases field_mul_eq_zero hfac with hl0 | hlpm
      · left; intro n; rw [hflam n, hl0]; grind
      · rcases field_mul_eq_zero hlpm with hlm1 | hlp1
        · right; right; right; left; intro n; rw [hflam n]; grind
        · right; right; right; right; intro n; rw [hflam n]; grind
  · intro hcases
    rw [problem7_field_classification f f]
    rcases hcases with h0 | hi_pos | hi_neg | hid | hneg
    · left; refine ⟨0, h0, ?_⟩; intro m _; rw [h0 m]; grind
    · left; refine ⟨i, hi_pos, ?_⟩; intro m _; rw [hi_pos m]; grind
    · left; refine ⟨-i, hi_neg, ?_⟩; intro m _; rw [hi_neg m]; grind
    · right; refine ⟨1, ?_, ?_⟩
      · intro n; rw [hid n]; grind
      · intro m _; rw [hid m]; grind
    · right; refine ⟨-1, ?_, ?_⟩
      · intro n; rw [hneg n]; grind
      · intro m _; rw [hneg m]; grind

end Problem7NormForm

#print axioms Problem7NormForm.problem7_domain_classification
#print axioms Problem7NormForm.problem7_field_classification
#print axioms Problem7NormForm.problem7_int_classification
#print axioms Problem7NormForm.corollary_alkauskas_2005_f_eq_h
