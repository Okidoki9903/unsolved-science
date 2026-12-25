/-
  FermatTwoShiftClassification.lean

  Self-contained pure Lean 4 (Init-only, zero external imports) formalization of:
    1. Universal 3-step anti-periodicity of squares for the symmetric two-shift
       Fermat-type difference equation f(z + c)^2 + f(z - c)^2 = f(z)^2.
    2. Exact eigenspace decomposition and algebraic characterization of all
       solutions satisfying f(z + 3c) = -i * f(z) over any commutative ring
       with a primitive 12th root of unity zeta (zeta^4 + 1 = zeta^2) and
       invertible 3:
         f(z + c)^2 + f(z - c)^2 = f(z)^2  <->  B1(z)^2 + 2 * A0(z) * B2(z) = 0.
    3. Complete refutation of Theorem 3.2(I) (Theorem `th5`) of Mandal, Biswas,
       and Guin (arXiv:2502.02940) via the explicit transcendental entire
       counterexample
         f(z) = exp(-i*pi*z/6) + 2*exp(i*pi*z/2) - 2*exp(7*i*pi*z/6)
       (and its full 2-parameter family a*q^(-1) + b*q^3 + d*q^7 with
       b^2 + 2*a*d = 0), together with the concrete witness ring Z[zeta_12]
       and the exact algebraic non-constancy identity
         zeta^2 * (zeta^4 - zeta^8 + 2) * (f(1)^2 - f(0) * f(2)) = -42.
-/

namespace FermatTwoShift

/-! ## Section 1: Minimal Commutative Ring and Additive Abelian Group -/

class CRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

class AddAb (G : Type u) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_neg : ∀ a : G, add a (neg a) = zero

section RingLemmas
variable {R : Type u} [CRing R]

abbrev rzero : R := CRing.zero
abbrev rone : R := CRing.one
abbrev radd (a b : R) : R := CRing.add a b
abbrev rneg (a : R) : R := CRing.neg a
abbrev rmul (a b : R) : R := CRing.mul a b
abbrev rsub (a b : R) : R := radd a (rneg b)
abbrev rsq (a : R) : R := rmul a a

def rnat : Nat → R
  | 0 => rzero
  | n + 1 => radd (rnat n) rone

def rpow (a : R) : Nat → R
  | 0 => rone
  | n + 1 => rmul (rpow a n) a

theorem radd_assoc (a b c : R) : radd (radd a b) c = radd a (radd b c) := CRing.add_assoc a b c
theorem radd_comm (a b : R) : radd a b = radd b a := CRing.add_comm a b
theorem rzero_add (a : R) : radd rzero a = a := CRing.zero_add a
theorem radd_neg (a : R) : radd a (rneg a) = rzero := CRing.add_neg a
theorem rmul_assoc (a b c : R) : rmul (rmul a b) c = rmul a (rmul b c) := CRing.mul_assoc a b c
theorem rmul_comm (a b : R) : rmul a b = rmul b a := CRing.mul_comm a b
theorem rone_mul (a : R) : rmul rone a = a := CRing.one_mul a
theorem left_distrib (a b c : R) : rmul a (radd b c) = radd (rmul a b) (rmul a c) := CRing.left_distrib a b c

theorem radd_zero (a : R) : radd a rzero = a := by
  rw [radd_comm, rzero_add]

theorem rneg_add (a : R) : radd (rneg a) a = rzero := by
  rw [radd_comm, radd_neg]

theorem rmul_one (a : R) : rmul a rone = a := by
  rw [rmul_comm, rone_mul]

theorem right_distrib (a b c : R) : rmul (radd a b) c = radd (rmul a c) (rmul b c) := by
  rw [rmul_comm, left_distrib, rmul_comm c a, rmul_comm c b]

theorem radd_left_cancel {a b c : R} (h : radd a b = radd a c) : b = c := by
  have h1 : radd (rneg a) (radd a b) = radd (rneg a) (radd a c) := congrArg (radd (rneg a)) h
  rw [← radd_assoc, ← radd_assoc, rneg_add, rzero_add, rzero_add] at h1
  exact h1

theorem radd_right_cancel {a b c : R} (h : radd b a = radd c a) : b = c := by
  rw [radd_comm b a, radd_comm c a] at h
  exact radd_left_cancel h

theorem rneg_unique {a b : R} (h : radd a b = rzero) : b = rneg a := by
  apply radd_left_cancel (a := a)
  rw [h, radd_neg]

theorem rneg_zero : rneg (rzero : R) = rzero := by
  symm
  exact rneg_unique (radd_zero rzero)

theorem rneg_neg (a : R) : rneg (rneg a) = a := by
  symm
  exact rneg_unique (rneg_add a)

theorem rneg_add_distrib (a b : R) : rneg (radd a b) = radd (rneg a) (rneg b) := by
  symm
  apply rneg_unique
  calc
    radd (radd a b) (radd (rneg a) (rneg b))
      = radd a (radd b (radd (rneg a) (rneg b))) := radd_assoc _ _ _
    _ = radd a (radd (rneg a) (radd b (rneg b))) := by
        rw [← radd_assoc b (rneg a), radd_comm b (rneg a), radd_assoc]
    _ = radd a (radd (rneg a) rzero) := by rw [radd_neg]
    _ = radd a (rneg a) := by rw [radd_zero]
    _ = rzero := radd_neg a

theorem rmul_zero (a : R) : rmul a rzero = rzero := by
  apply radd_left_cancel (a := rmul a rzero)
  rw [← left_distrib, radd_zero, radd_zero]

theorem rzero_mul (a : R) : rmul rzero a = rzero := by
  rw [rmul_comm, rmul_zero]

theorem rmul_neg (a b : R) : rmul a (rneg b) = rneg (rmul a b) := by
  apply rneg_unique
  rw [← left_distrib, radd_neg, rmul_zero]

theorem rneg_mul (a b : R) : rmul (rneg a) b = rneg (rmul a b) := by
  rw [rmul_comm, rmul_neg, rmul_comm]

theorem rneg_mul_neg (a b : R) : rmul (rneg a) (rneg b) = rmul a b := by
  rw [rmul_neg, rneg_mul, rneg_neg]

theorem rsub_self (a : R) : rsub a a = rzero := radd_neg a

theorem rsub_eq_zero_iff (a b : R) : rsub a b = rzero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => radd x b) h
    simp only [rsub, radd_assoc, rneg_add, radd_zero, rzero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact rsub_self b

theorem rsub_zero (a : R) : rsub a rzero = a := by
  simp only [rsub, rneg_zero, radd_zero]

theorem rsq_mul (a b : R) : rsq (rmul a b) = rmul (rsq a) (rsq b) := by
  simp only [rsq]
  calc
    rmul (rmul a b) (rmul a b)
      = rmul a (rmul b (rmul a b)) := rmul_assoc _ _ _
    _ = rmul a (rmul (rmul b a) b) := by rw [rmul_assoc]
    _ = rmul a (rmul (rmul a b) b) := by rw [rmul_comm b a]
    _ = rmul a (rmul a (rmul b b)) := by rw [rmul_assoc]
    _ = rmul (rmul a a) (rmul b b) := (rmul_assoc _ _ _).symm

theorem rsq_neg (a : R) : rsq (rneg a) = rsq a := rneg_mul_neg a a

theorem rnat_zero : rnat 0 = (rzero : R) := rfl
theorem rnat_one : rnat 1 = (rone : R) := rzero_add rone
theorem rnat_two : rnat 2 = radd (rone : R) rone := by
  simp only [rnat, rzero_add]
theorem rnat_three : rnat 3 = radd (radd (rone : R) rone) rone := by
  simp only [rnat, rzero_add]

theorem rtwo_mul (a : R) : rmul (rnat 2) a = radd a a := by
  rw [rnat_two, right_distrib, rone_mul]

theorem rthree_mul (a : R) : rmul (rnat 3) a = radd (radd a a) a := by
  rw [rnat_three, right_distrib, right_distrib, rone_mul]

theorem rsq_add (a b : R) :
    rsq (radd a b) = radd (radd (rsq a) (rmul (rnat 2) (rmul a b))) (rsq b) := by
  simp only [rsq]
  rw [left_distrib_aux, right_distrib, right_distrib]
  · rw [rtwo_mul, rmul_comm b a]
    calc
      radd (radd (rmul a a) (rmul a b)) (radd (rmul a b) (rmul b b))
        = radd (radd (radd (rmul a a) (rmul a b)) (rmul a b)) (rmul b b) :=
          (radd_assoc _ _ _).symm
      _ = radd (radd (rmul a a) (radd (rmul a b) (rmul a b))) (rmul b b) := by
          rw [radd_assoc (rmul a a)]
where
  left_distrib_aux (x y : R) : rmul (radd x y) (radd x y) = radd (rmul (radd x y) x) (rmul (radd x y) y) :=
    left_distrib _ _ _

theorem rpow_add (a : R) (m n : Nat) : rpow a (m + n) = rmul (rpow a m) (rpow a n) := by
  induction n with
  | zero => simp only [Nat.add_zero, rpow, rmul_one]
  | succ n ih =>
    rw [Nat.add_succ, rpow, ih, rpow, rmul_assoc]

end RingLemmas

section AddAbLemmas
variable {G : Type u} [AddAb G]

abbrev gzero : G := AddAb.zero
abbrev gadd (a b : G) : G := AddAb.add a b
abbrev gneg (a : G) : G := AddAb.neg a
abbrev gsub (a b : G) : G := gadd a (gneg b)

theorem gadd_assoc (a b c : G) : gadd (gadd a b) c = gadd a (gadd b c) := AddAb.add_assoc a b c
theorem gadd_comm (a b : G) : gadd a b = gadd b a := AddAb.add_comm a b
theorem gzero_add (a : G) : gadd gzero a = a := AddAb.zero_add a
theorem gadd_neg (a : G) : gadd a (gneg a) = gzero := AddAb.add_neg a

theorem gadd_zero (a : G) : gadd a gzero = a := by
  rw [gadd_comm, gzero_add]

theorem gneg_add (a : G) : gadd (gneg a) a = gzero := by
  rw [gadd_comm, gadd_neg]

theorem gsub_add_cancel (a b : G) : gadd (gsub a b) b = a := by
  rw [gsub, gadd_assoc, gneg_add, gadd_zero]

theorem gadd_sub_cancel (a b : G) : gsub (gadd a b) b = a := by
  rw [gsub, gadd_assoc, gadd_neg, gadd_zero]

end AddAbLemmas

/-! ## Section 2: Universal 3-Step Anti-Periodicity of Squares -/

/-- For any commutative ring R, additive abelian group G, shift c in G,
    and function f : G -> R solving f(z + c)^2 + f(z - c)^2 = f(z)^2,
    we have f(z + 3c)^2 = -f(z)^2 for all z in G. -/
theorem fermat_two_shift_period3_sq
    {R : Type u} [CRing R] {G : Type v} [AddAb G]
    (c : G) (f : G → R)
    (hf : ∀ z : G, radd (rsq (f (gadd z c))) (rsq (f (gsub z c))) = rsq (f z)) :
    ∀ z : G, rsq (f (gadd (gadd (gadd z c) c) c)) = rneg (rsq (f z)) := by
  intro z
  have h1 := hf (gadd z c)
  have h2 := hf (gadd (gadd z c) c)
  rw [gadd_sub_cancel] at h1
  rw [gadd_sub_cancel] at h2
  -- h1 : f(z+2c)^2 + f(z)^2 = f(z+c)^2
  -- h2 : f(z+3c)^2 + f(z+c)^2 = f(z+2c)^2
  have hsum : radd (rsq (f (gadd (gadd (gadd z c) c) c))) (rsq (f z)) = rzero := by
    apply radd_right_cancel (a := rsq (f (gadd z c)))
    rw [rzero_add]
    calc
      radd (radd (rsq (f (gadd (gadd (gadd z c) c) c))) (rsq (f z))) (rsq (f (gadd z c)))
        = radd (radd (rsq (f (gadd (gadd (gadd z c) c) c))) (rsq (f (gadd z c)))) (rsq (f z)) := by
          rw [radd_assoc, radd_comm (rsq (f z)), ← radd_assoc]
      _ = radd (rsq (f (gadd (gadd z c) c))) (rsq (f z)) := by rw [h2]
      _ = rsq (f (gadd z c)) := h1
  rw [radd_comm] at hsum
  exact rneg_unique hsum

/-- Corollary: f(z + 6c)^2 = f(z)^2 for all z in G. -/
theorem fermat_two_shift_period6_sq
    {R : Type u} [CRing R] {G : Type v} [AddAb G]
    (c : G) (f : G → R)
    (hf : ∀ z : G, radd (rsq (f (gadd z c))) (rsq (f (gsub z c))) = rsq (f z)) :
    ∀ z : G,
      rsq (f (gadd (gadd (gadd (gadd (gadd (gadd z c) c) c) c) c) c)) = rsq (f z) := by
  intro z
  have h3 := fermat_two_shift_period3_sq c f hf
  rw [h3 (gadd (gadd (gadd z c) c) c), h3 z, rneg_neg]

/-! ## Section 3: Primitive 12th Root of Unity and Exact Eigenspace Classification -/

section Root12
variable {R : Type u} [CRing R]

/-- Algebraic identities generated by a single relation zeta^4 + 1 = zeta^2. -/
structure Root12Data (R : Type u) [CRing R] where
  zeta : R
  spec : radd (rpow zeta 4) rone = rpow zeta 2

def Root12Data.zinv (d : Root12Data R) : R := rneg (rpow d.zeta 5)
def Root12Data.omega (d : Root12Data R) : R := rpow d.zeta 4
def Root12Data.imag (d : Root12Data R) : R := rpow d.zeta 3

theorem Root12Data.zeta_pow6 (d : Root12Data R) : rpow d.zeta 6 = rneg rone := by
  have h := congrArg (fun x => rmul x (rpow d.zeta 2)) d.spec
  rw [right_distrib, rone_mul, ← rpow_add, ← rpow_add] at h
  -- h : zeta^6 + zeta^2 = zeta^4
  have h2 : radd (rpow d.zeta 6) (rpow d.zeta 4) = radd (rneg rone) (rpow d.zeta 4) := by
    have h3 := congrArg (fun x => radd x (rneg rone)) h
    -- Better: add 1 to both sides of h and rewrite zeta^4 + 1 = zeta^2
    have h4 : radd (rpow d.zeta 6) (radd (rpow d.zeta 2) rone) = rpow d.zeta 2 := by
      rw [← radd_assoc, h, d.spec]
    have h5 : radd (rpow d.zeta 6) rone = rzero := by
      apply radd_right_cancel (a := rpow d.zeta 2)
      rw [rzero_add]
      calc
        radd (radd (rpow d.zeta 6) rone) (rpow d.zeta 2)
          = radd (rpow d.zeta 6) (radd (rpow d.zeta 2) rone) := by
            rw [radd_assoc, radd_comm rone (rpow d.zeta 2)]
        _ = rpow d.zeta 2 := h4
    rw [radd_comm] at h5
    have h6 := rneg_unique h5
    rw [h6]
  exact radd_right_cancel h2

theorem Root12Data.zeta_mul_zinv (d : Root12Data R) : rmul d.zeta d.zinv = rone := by
  simp only [Root12Data.zinv]
  rw [rmul_neg, rmul_comm]
  have h51 : rmul (rpow d.zeta 5) d.zeta = rpow d.zeta 6 := rfl
  rw [h51, d.zeta_pow6, rneg_neg]

theorem Root12Data.zinv_mul_zeta (d : Root12Data R) : rmul d.zinv d.zeta = rone := by
  rw [rmul_comm, d.zeta_mul_zinv]

theorem Root12Data.zeta_pow2_eq (d : Root12Data R) :
    rpow d.zeta 2 = rsq d.zeta := by
  simp only [rpow, rone_mul, rsq]

theorem Root12Data.zinv_sq_eq (d : Root12Data R) :
    rsq d.zinv = rneg (rpow d.zeta 4) := by
  simp only [Root12Data.zinv, rsq, rneg_mul_neg]
  rw [← rpow_add]
  have h10 : (5 + 5 : Nat) = 6 + 4 := rfl
  rw [h10, rpow_add, d.zeta_pow6, rneg_mul, rone_mul]

theorem Root12Data.zeta_sq_add_zinv_sq (d : Root12Data R) :
    radd (rsq d.zeta) (rsq d.zinv) = rone := by
  rw [← d.zeta_pow2_eq, d.zinv_sq_eq]
  apply radd_right_cancel (a := rpow d.zeta 4)
  rw [radd_assoc, rneg_add, radd_zero, radd_comm, d.spec]

theorem Root12Data.omega_sq_eq (d : Root12Data R) :
    rsq d.omega = rneg (rpow d.zeta 2) := by
  simp only [Root12Data.omega, rsq]
  rw [← rpow_add]
  have h8 : (4 + 4 : Nat) = 6 + 2 := rfl
  rw [h8, rpow_add, d.zeta_pow6, rneg_mul, rone_mul]

theorem Root12Data.omega_quad (d : Root12Data R) :
    radd (radd rone d.omega) (rsq d.omega) = rzero := by
  rw [d.omega_sq_eq]
  simp only [Root12Data.omega]
  rw [radd_comm rone (rpow d.zeta 4), d.spec, radd_neg]

theorem Root12Data.omega_cube (d : Root12Data R) :
    rmul (rsq d.omega) d.omega = rone := by
  simp only [Root12Data.omega, rsq]
  rw [← rpow_add, ← rpow_add]
  have h12 : (4 + 4 + 4 : Nat) = 6 + 6 := rfl
  rw [h12, rpow_add, d.zeta_pow6, rneg_mul_neg, rone_mul]

theorem Root12Data.omega_mul_omega_sq (d : Root12Data R) :
    rmul d.omega (rsq d.omega) = rone := by
  rw [rmul_comm, d.omega_cube]

theorem Root12Data.imag_sq (d : Root12Data R) :
    rsq d.imag = rneg rone := by
  simp only [Root12Data.imag, rsq]
  rw [← rpow_add]
  exact d.zeta_pow6

theorem Root12Data.zinv_cube (d : Root12Data R) :
    rmul (rmul d.zinv d.zinv) d.zinv = rneg d.imag := by
  have h : rmul (rsq d.zinv) d.zinv = rneg d.imag := by
    rw [d.zinv_sq_eq]
    simp only [Root12Data.zinv, Root12Data.imag]
    rw [rneg_mul_neg, ← rpow_add]
    have h9 : (4 + 5 : Nat) = 6 + 3 := rfl
    rw [h9, rpow_add, d.zeta_pow6, rneg_mul, rone_mul]
  exact h

theorem Root12Data.zeta_sq_eq_neg_omega_sq (d : Root12Data R) :
    rsq d.zeta = rneg (rsq d.omega) := by
  rw [d.omega_sq_eq, rneg_neg, d.zeta_pow2_eq]

theorem Root12Data.zinv_sq_eq_neg_omega (d : Root12Data R) :
    rsq d.zinv = rneg d.omega := d.zinv_sq_eq

/-- Exact algebraic core identity:
    (a + b + c)^2 + omega * (a + omega*b + omega^2*c)^2 + omega^2 * (a + omega^2*b + omega*c)^2
      = 3 * (b^2 + 2*a*c). -/
theorem eigenspace_sum_identity (d : Root12Data R) (a b c : R) :
    radd (radd (rsq (radd (radd a b) c))
               (rmul d.omega (rsq (radd (radd a (rmul d.omega b)) (rmul (rsq d.omega) c)))))
         (rmul (rsq d.omega) (rsq (radd (radd a (rmul (rsq d.omega) b)) (rmul d.omega c))))
    = rmul (rnat 3) (radd (rsq b) (rmul (rnat 2) (rmul a c))) := by
  let w := d.omega
  let w2 := rsq d.omega
  have hw_quad : radd (radd rone w) w2 = rzero := d.omega_quad
  have hw3 : rmul w2 w = rone := d.omega_cube
  have hw3' : rmul w w2 = rone := d.omega_mul_omega_sq
  have hw4 : rmul w2 w2 = w := by
    calc
      rmul w2 w2 = rmul w2 (rmul w w) := rfl
      _ = rmul (rmul w2 w) w := (rmul_assoc _ _ _).symm
      _ = rmul rone w := by rw [hw3]
      _ = w := rone_mul w
  -- Helper: expand (x + y + z)^2 into 6 terms
  have expand3 : ∀ x y z : R,
      rsq (radd (radd x y) z) =
        radd (radd (radd (rsq x) (rsq y)) (rsq z))
             (radd (radd (rmul (rnat 2) (rmul x y)) (rmul (rnat 2) (rmul x z)))
                   (rmul (rnat 2) (rmul y z))) := by
    intro x y z
    rw [rsq_add, rsq_add, right_distrib, left_distrib]
    -- Reassociate the 6 terms
    have h_assoc : ∀ p q r s t u : R,
        radd (radd (radd (radd p s) q) (radd t u)) r =
        radd (radd (radd p q) r) (radd (radd s t) u) := by
      intro p q r s t u
      calc
        radd (radd (radd (radd p s) q) (radd t u)) r
          = radd (radd (radd p (radd s q)) (radd t u)) r := by rw [radd_assoc p s q]
        _ = radd (radd (radd p (radd q s)) (radd t u)) r := by rw [radd_comm s q]
        _ = radd (radd (radd (radd p q) s) (radd t u)) r := by rw [radd_assoc p q s]
        _ = radd (radd (radd p q) (radd s (radd t u))) r := by rw [radd_assoc (radd p q) s]
        _ = radd (radd p q) (radd (radd s (radd t u)) r) := radd_assoc _ _ _
        _ = radd (radd p q) (radd r (radd s (radd t u))) := by rw [radd_comm (radd s (radd t u)) r]
        _ = radd (radd (radd p q) r) (radd s (radd t u)) := (radd_assoc _ _ _).symm
        _ = radd (radd (radd p q) r) (radd (radd s t) u) := by rw [radd_assoc s t u]
    exact h_assoc (rsq x) (rsq y) (rsq z) (rmul (rnat 2) (rmul x y)) (rmul (rnat 2) (rmul x z)) (rmul (rnat 2) (rmul y z))
  -- Helper: combine 6-tuples termwise
  have combine6 : ∀ a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 : R,
      radd (radd (radd (radd (radd a1 a2) a3) (radd (radd a4 a5) a6))
                 (radd (radd (radd b1 b2) b3) (radd (radd b4 b5) b6)))
           (radd (radd (radd c1 c2) c3) (radd (radd c4 c5) c6))
      = radd (radd (radd (radd (radd a1 b1) c1) (radd (radd a2 b2) c2)) (radd (radd a3 b3) c3))
             (radd (radd (radd (radd a4 b4) c4) (radd (radd a5 b5) c5)) (radd (radd a6 b6) c6)) := by
    intro a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6
    have t2 : ∀ x1 x2 y1 y2 z1 z2 : R,
        radd (radd (radd x1 x2) (radd y1 y2)) (radd z1 z2) =
        radd (radd (radd x1 y1) z1) (radd (radd x2 y2) z2) := by
      intro x1 x2 y1 y2 z1 z2
      have p2 : ∀ u1 u2 v1 v2 : R,
          radd (radd u1 u2) (radd v1 v2) = radd (radd u1 v1) (radd u2 v2) := by
        intro u1 u2 v1 v2
        calc
          radd (radd u1 u2) (radd v1 v2)
            = radd u1 (radd u2 (radd v1 v2)) := radd_assoc _ _ _
          _ = radd u1 (radd (radd u2 v1) v2) := by rw [radd_assoc]
          _ = radd u1 (radd (radd v1 u2) v2) := by rw [radd_comm u2 v1]
          _ = radd u1 (radd v1 (radd u2 v2)) := by rw [radd_assoc]
          _ = radd (radd u1 v1) (radd u2 v2) := (radd_assoc _ _ _).symm
      rw [p2 x1 x2 y1 y2, p2 (radd x1 y1) (radd x2 y2) z1 z2]
    rw [t2 (radd (radd a1 a2) a3) (radd (radd a4 a5) a6), t2 (radd a1 a2) a3, t2 a1 a2, t2 (radd a4 a5) a6, t2 a4 a5]
  -- Helper: distribute scalar over 6-tuple
  have dist6 : ∀ k x1 x2 x3 x4 x5 x6 : R,
      rmul k (radd (radd (radd x1 x2) x3) (radd (radd x4 x5) x6)) =
      radd (radd (radd (rmul k x1) (rmul k x2)) (rmul k x3))
           (radd (radd (rmul k x4) (rmul k x5)) (rmul k x6)) := by
    intro k x1 x2 x3 x4 x5 x6
    rw [left_distrib, left_distrib, left_distrib,
        left_distrib, left_distrib]
  -- Apply expand3, dist6, combine6
  rw [expand3 a b c,
      expand3 a (rmul w b) (rmul w2 c),
      expand3 a (rmul w2 b) (rmul w c),
      dist6 w, dist6 w2, combine6]
  -- Now simplify each of the 6 grouped coefficients!
  -- Group 1 (a^2): (1 + w + w^2) * a^2 = 0
  have g1 : radd (radd (rsq a) (rmul w (rsq a))) (rmul w2 (rsq a)) = rzero := by
    calc
      radd (radd (rsq a) (rmul w (rsq a))) (rmul w2 (rsq a))
        = radd (radd (rmul rone (rsq a)) (rmul w (rsq a))) (rmul w2 (rsq a)) := by rw [rone_mul]
      _ = rmul (radd (radd rone w) w2) (rsq a) := by rw [← right_distrib, ← right_distrib]
      _ = rmul rzero (rsq a) := by rw [hw_quad]
      _ = rzero := rzero_mul _
  -- Group 2 (b^2): b^2 + w*(w*b)^2 + w^2*(w^2*b)^2 = 3 * b^2
  have g2 : radd (radd (rsq b) (rmul w (rsq (rmul w b)))) (rmul w2 (rsq (rmul w2 b))) =
      rmul (rnat 3) (rsq b) := by
    have h2a : rmul w (rsq (rmul w b)) = rsq b := by
      rw [rsq_mul, ← rmul_assoc, hw3', rone_mul]
    have h2b : rmul w2 (rsq (rmul w2 b)) = rsq b := by
      rw [rsq_mul, ← rmul_assoc]
      have hw6 : rmul w2 (rsq w2) = rone := by
        calc
          rmul w2 (rmul w2 w2) = rmul w2 w := by rw [hw4]
          _ = rone := hw3
      rw [hw6, rone_mul]
    rw [h2a, h2b, rthree_mul]
  -- Group 3 (c^2): c^2 + w*(w^2*c)^2 + w^2*(w*c)^2 = (1 + w^2 + w) * c^2 = 0
  have g3 : radd (radd (rsq c) (rmul w (rsq (rmul w2 c)))) (rmul w2 (rsq (rmul w c))) = rzero := by
    have h3a : rmul w (rsq (rmul w2 c)) = rmul w2 (rsq c) := by
      rw [rsq_mul, ← rmul_assoc]
      have hw5 : rmul w (rsq w2) = w2 := by
        calc
          rmul w (rmul w2 w2) = rmul w w := by rw [hw4]
          _ = w2 := rfl
      rw [hw5]
    have h3b : rmul w2 (rsq (rmul w c)) = rmul w (rsq c) := by
      rw [rsq_mul, ← rmul_assoc]
      have hw4' : rmul w2 (rsq w) = w := hw4
      rw [hw4']
    rw [h3a, h3b]
    calc
      radd (radd (rsq c) (rmul w2 (rsq c))) (rmul w (rsq c))
        = radd (radd (rmul rone (rsq c)) (rmul w (rsq c))) (rmul w2 (rsq c)) := by
          rw [rone_mul, radd_assoc, radd_comm (rmul w2 (rsq c)), ← radd_assoc]
      _ = rmul (radd (radd rone w) w2) (rsq c) := by rw [← right_distrib, ← right_distrib]
      _ = rmul rzero (rsq c) := by rw [hw_quad]
      _ = rzero := rzero_mul _
  -- Group 4 (2*a*b): (1 + w^2 + w) * 2ab = 0
  have g4 : radd (radd (rmul (rnat 2) (rmul a b))
                       (rmul w (rmul (rnat 2) (rmul a (rmul w b)))))
                 (rmul w2 (rmul (rnat 2) (rmul a (rmul w2 b)))) = rzero := by
    have h4a : rmul w (rmul (rnat 2) (rmul a (rmul w b))) = rmul w2 (rmul (rnat 2) (rmul a b)) := by
      calc
        rmul w (rmul (rnat 2) (rmul a (rmul w b)))
          = rmul w (rmul w (rmul (rnat 2) (rmul a b))) := by
            rw [rmul_comm a (rmul w b), rmul_assoc w b a, rmul_comm b a,
                ← rmul_assoc (rnat 2) w, rmul_comm (rnat 2) w, rmul_assoc w (rnat 2)]
        _ = rmul (rmul w w) (rmul (rnat 2) (rmul a b)) := (rmul_assoc _ _ _).symm
        _ = rmul w2 (rmul (rnat 2) (rmul a b)) := rfl
    have h4b : rmul w2 (rmul (rnat 2) (rmul a (rmul w2 b))) = rmul w (rmul (rnat 2) (rmul a b)) := by
      calc
        rmul w2 (rmul (rnat 2) (rmul a (rmul w2 b)))
          = rmul w2 (rmul w2 (rmul (rnat 2) (rmul a b))) := by
            rw [rmul_comm a (rmul w2 b), rmul_assoc w2 b a, rmul_comm b a,
                ← rmul_assoc (rnat 2) w2, rmul_comm (rnat 2) w2, rmul_assoc w2 (rnat 2)]
        _ = rmul (rmul w2 w2) (rmul (rnat 2) (rmul a b)) := (rmul_assoc _ _ _).symm
        _ = rmul w (rmul (rnat 2) (rmul a b)) := by rw [hw4]
    rw [h4a, h4b]
    let t := rmul (rnat 2) (rmul a b)
    calc
      radd (radd t (rmul w2 t)) (rmul w t)
        = radd (radd (rmul rone t) (rmul w t)) (rmul w2 t) := by
          rw [rone_mul, radd_assoc, radd_comm (rmul w2 t), ← radd_assoc]
      _ = rmul (radd (radd rone w) w2) t := by rw [← right_distrib, ← right_distrib]
      _ = rmul rzero t := by rw [hw_quad]
      _ = rzero := rzero_mul _
  -- Group 5 (2*a*c): (1 + w^3 + w^3) * 2ac = 3 * 2ac
  have g5 : radd (radd (rmul (rnat 2) (rmul a c))
                       (rmul w (rmul (rnat 2) (rmul a (rmul w2 c)))))
                 (rmul w2 (rmul (rnat 2) (rmul a (rmul w c)))) =
      rmul (rnat 3) (rmul (rnat 2) (rmul a c)) := by
    have h5a : rmul w (rmul (rnat 2) (rmul a (rmul w2 c))) = rmul (rnat 2) (rmul a c) := by
      calc
        rmul w (rmul (rnat 2) (rmul a (rmul w2 c)))
          = rmul w (rmul w2 (rmul (rnat 2) (rmul a c))) := by
            rw [rmul_comm a (rmul w2 c), rmul_assoc w2 c a, rmul_comm c a,
                ← rmul_assoc (rnat 2) w2, rmul_comm (rnat 2) w2, rmul_assoc w2 (rnat 2)]
        _ = rmul (rmul w w2) (rmul (rnat 2) (rmul a c)) := (rmul_assoc _ _ _).symm
        _ = rmul (rnat 2) (rmul a c) := by rw [hw3', rone_mul]
    have h5b : rmul w2 (rmul (rnat 2) (rmul a (rmul w c))) = rmul (rnat 2) (rmul a c) := by
      calc
        rmul w2 (rmul (rnat 2) (rmul a (rmul w c)))
          = rmul w2 (rmul w (rmul (rnat 2) (rmul a c))) := by
            rw [rmul_comm a (rmul w c), rmul_assoc w c a, rmul_comm c a,
                ← rmul_assoc (rnat 2) w, rmul_comm (rnat 2) w, rmul_assoc w (rnat 2)]
        _ = rmul (rmul w2 w) (rmul (rnat 2) (rmul a c)) := (rmul_assoc _ _ _).symm
        _ = rmul (rnat 2) (rmul a c) := by rw [hw3, rone_mul]
    rw [h5a, h5b, rthree_mul]
  -- Group 6 (2*b*c): (1 + w + w^2) * 2bc = 0
  have g6 : radd (radd (rmul (rnat 2) (rmul b c))
                       (rmul w (rmul (rnat 2) (rmul (rmul w b) (rmul w2 c)))))
                 (rmul w2 (rmul (rnat 2) (rmul (rmul w2 b) (rmul w c)))) = rzero := by
    have h6_inner1 : rmul (rmul w b) (rmul w2 c) = rmul b c := by
      calc
        rmul (rmul w b) (rmul w2 c)
          = rmul (rmul w w2) (rmul b c) := by
            rw [rmul_assoc w b (rmul w2 c), ← rmul_assoc b w2 c,
                rmul_comm b w2, rmul_assoc w2 b c, ← rmul_assoc w w2]
        _ = rmul b c := by rw [hw3', rone_mul]
    have h6_inner2 : rmul (rmul w2 b) (rmul w c) = rmul b c := by
      calc
        rmul (rmul w2 b) (rmul w c)
          = rmul (rmul w2 w) (rmul b c) := by
            rw [rmul_assoc w2 b (rmul w c), ← rmul_assoc b w c,
                rmul_comm b w, rmul_assoc w b c, ← rmul_assoc w2 w]
        _ = rmul b c := by rw [hw3, rone_mul]
    rw [h6_inner1, h6_inner2]
    let t := rmul (rnat 2) (rmul b c)
    calc
      radd (radd t (rmul w t)) (rmul w2 t)
        = radd (radd (rmul rone t) (rmul w t)) (rmul w2 t) := by rw [rone_mul]
      _ = rmul (radd (radd rone w) w2) t := by rw [← right_distrib, ← right_distrib]
      _ = rmul rzero t := by rw [hw_quad]
      _ = rzero := rzero_mul _
  -- Assemble all 6 groups
  rw [g1, g2, g3, g4, g5, g6, rzero_add, radd_zero, rzero_add, radd_zero,
      ← left_distrib]

/-- Exact functional identity for any eigenspace-decomposed function
    f(z) = e(z) * (A0(z) + B1(z) + B2(z)). -/
theorem fermat_eigenspace_identity
    {G : Type v} [AddAb G] (d : Root12Data R) (c : G)
    (e A0 B1 B2 : G → R)
    (he_p : ∀ z, e (gadd z c) = rmul d.zinv (e z))
    (he_m : ∀ z, e (gsub z c) = rmul d.zeta (e z))
    (hA_p : ∀ z, A0 (gadd z c) = A0 z)
    (hA_m : ∀ z, A0 (gsub z c) = A0 z)
    (hB1_p : ∀ z, B1 (gadd z c) = rmul d.omega (B1 z))
    (hB1_m : ∀ z, B1 (gsub z c) = rmul (rsq d.omega) (B1 z))
    (hB2_p : ∀ z, B2 (gadd z c) = rmul (rsq d.omega) (B2 z))
    (hB2_m : ∀ z, B2 (gsub z c) = rmul d.omega (B2 z)) :
    let f := fun z => rmul (e z) (radd (radd (A0 z) (B1 z)) (B2 z))
    ∀ z : G,
      rsub (rsq (f z)) (radd (rsq (f (gadd z c))) (rsq (f (gsub z c)))) =
      rmul (rnat 3) (rmul (rsq (e z)) (radd (rsq (B1 z)) (rmul (rnat 2) (rmul (A0 z) (B2 z))))) := by
  intro f z
  simp only [f]
  rw [he_p z, he_m z, hA_p z, hA_m z, hB1_p z, hB1_m z, hB2_p z, hB2_m z]
  rw [rsq_mul, rsq_mul, rsq_mul, rsq_mul, rsq_mul]
  rw [d.zinv_sq_eq_neg_omega, d.zeta_sq_eq_neg_omega_sq]
  let E := rsq (e z)
  let S0 := rsq (radd (radd (A0 z) (B1 z)) (B2 z))
  let S1 := rsq (radd (radd (A0 z) (rmul d.omega (B1 z))) (rmul (rsq d.omega) (B2 z)))
  let S2 := rsq (radd (radd (A0 z) (rmul (rsq d.omega) (B1 z))) (rmul d.omega (B2 z)))
  have h_core := eigenspace_sum_identity d (A0 z) (B1 z) (B2 z)
  calc
    rsub (rmul E S0) (radd (rmul (rmul (rneg d.omega) E) S1) (rmul (rmul (rneg (rsq d.omega)) E) S2))
      = radd (rmul E S0) (rneg (radd (rneg (rmul E (rmul d.omega S1)))
                                     (rneg (rmul E (rmul (rsq d.omega) S2))))) := by
        simp only [rsub]
        rw [rneg_mul, rneg_mul, rneg_mul, rneg_mul]
        rw [rmul_comm d.omega E, rmul_assoc E d.omega S1, rmul_comm (rsq d.omega) E, rmul_assoc E (rsq d.omega) S2]
    _ = radd (rmul E S0) (radd (rmul E (rmul d.omega S1)) (rmul E (rmul (rsq d.omega) S2))) := by
        rw [rneg_add_distrib, rneg_neg, rneg_neg]
    _ = rmul E (radd (radd S0 (rmul d.omega S1)) (rmul (rsq d.omega) S2)) := by
        rw [← radd_assoc, ← left_distrib, ← left_distrib]
    _ = rmul E (rmul (rnat 3) (radd (rsq (B1 z)) (rmul (rnat 2) (rmul (A0 z) (B2 z))))) := by
        rw [h_core]
    _ = rmul (rnat 3) (rmul E (radd (rsq (B1 z)) (rmul (rnat 2) (rmul (A0 z) (B2 z))))) := by
        rw [← rmul_assoc, rmul_comm E (rnat 3), rmul_assoc]

/-- Sufficiency: whenever B1(z)^2 + 2*A0(z)*B2(z) = 0 identically,
    f(z) = e(z) * (A0(z) + B1(z) + B2(z)) solves f(z+c)^2 + f(z-c)^2 = f(z)^2. -/
theorem fermat_eigenspace_solution
    {G : Type v} [AddAb G] (d : Root12Data R) (c : G)
    (e A0 B1 B2 : G → R)
    (he_p : ∀ z, e (gadd z c) = rmul d.zinv (e z))
    (he_m : ∀ z, e (gsub z c) = rmul d.zeta (e z))
    (hA_p : ∀ z, A0 (gadd z c) = A0 z)
    (hA_m : ∀ z, A0 (gsub z c) = A0 z)
    (hB1_p : ∀ z, B1 (gadd z c) = rmul d.omega (B1 z))
    (hB1_m : ∀ z, B1 (gsub z c) = rmul (rsq d.omega) (B1 z))
    (hB2_p : ∀ z, B2 (gadd z c) = rmul (rsq d.omega) (B2 z))
    (hB2_m : ∀ z, B2 (gsub z c) = rmul d.omega (B2 z))
    (hquad : ∀ z, radd (rsq (B1 z)) (rmul (rnat 2) (rmul (A0 z) (B2 z))) = rzero) :
    let f := fun z => rmul (e z) (radd (radd (A0 z) (B1 z)) (B2 z))
    ∀ z : G, radd (rsq (f (gadd z c))) (rsq (f (gsub z c))) = rsq (f z) := by
  intro f z
  have h := fermat_eigenspace_identity d c e A0 B1 B2
    he_p he_m hA_p hA_m hB1_p hB1_m hB2_p hB2_m z
  rw [hquad z, rmul_zero, rmul_zero] at h
  exact ((rsub_eq_zero_iff _ _).mp h).symm

/-- Complete bidirectional classification of all solutions f : G -> R
    satisfying f(z + 3c) = -i * f(z), assuming 3 is invertible in R
    and e : G -> R is a nowhere-vanishing character with e(z + c) = zeta^(-1) * e(z). -/
theorem fermat_eigenspace_classification
    {G : Type v} [AddAb G] (d : Root12Data R) (c : G)
    (inv3 : R) (hinv3 : rmul (rnat 3) inv3 = rone)
    (e einv : G → R)
    (he_inv : ∀ z, rmul (e z) (einv z) = rone)
    (he_p : ∀ z, e (gadd z c) = rmul d.zinv (e z))
    (he_m : ∀ z, e (gsub z c) = rmul d.zeta (e z))
    (f : G → R)
    (hf3 : ∀ z, f (gadd (gadd (gadd z c) c) c) = rmul (rneg d.imag) (f z)) :
    let Phi := fun z => rmul (einv z) (f z)
    let A0 := fun z => rmul inv3 (radd (radd (Phi z) (Phi (gadd z c))) (Phi (gadd (gadd z c) c)))
    let B1 := fun z => rmul inv3 (radd (radd (Phi z) (rmul (rsq d.omega) (Phi (gadd z c))))
                                       (rmul d.omega (Phi (gadd (gadd z c) c))))
    let B2 := fun z => rmul inv3 (radd (radd (Phi z) (rmul d.omega (Phi (gadd z c))))
                                       (rmul (rsq d.omega) (Phi (gadd (gadd z c) c))))
    (∀ z, f z = rmul (e z) (radd (radd (A0 z) (B1 z)) (B2 z))) ∧
    ((∀ z, radd (rsq (f (gadd z c))) (rsq (f (gsub z c))) = rsq (f z)) ↔
     (∀ z, radd (rsq (B1 z)) (rmul (rnat 2) (rmul (A0 z) (B2 z))) = rzero)) := by
  intro Phi A0 B1 B2
  -- First prove einv(z + c) = zeta * einv(z)
  have heinv_p : ∀ z, einv (gadd z c) = rmul d.zeta (einv z) := by
    intro z
    have h1 : rmul (e (gadd z c)) (einv (gadd z c)) = rone := he_inv (gadd z c)
    rw [he_p z] at h1
    have h2 : rmul (e (gadd z c)) (rmul d.zeta (einv z)) = rone := by
      rw [he_p z]
      calc
        rmul (rmul d.zinv (e z)) (rmul d.zeta (einv z))
          = rmul (rmul d.zinv d.zeta) (rmul (e z) (einv z)) := by
            rw [rmul_assoc d.zinv (e z), ← rmul_assoc (e z) d.zeta,
                rmul_comm (e z) d.zeta, rmul_assoc d.zeta (e z),
                ← rmul_assoc d.zinv d.zeta]
        _ = rone := by rw [d.zinv_mul_zeta, he_inv z, rone_mul]
    calc
      einv (gadd z c)
        = rmul rone (einv (gadd z c)) := (rone_mul _).symm
      _ = rmul (rmul (rmul d.zeta (einv z)) (e (gadd z c))) (einv (gadd z c)) := by
          rw [rmul_comm (rmul d.zeta (einv z)) (e (gadd z c)), h2]
      _ = rmul (rmul d.zeta (einv z)) (rmul (e (gadd z c)) (einv (gadd z c))) := rmul_assoc _ _ _
      _ = rmul d.zeta (einv z) := by rw [he_inv (gadd z c), rmul_one]
  -- Prove Phi(z + 3c) = Phi(z)
  have hPhi3 : ∀ z, Phi (gadd (gadd (gadd z c) c) c) = Phi z := by
    intro z
    simp only [Phi]
    rw [heinv_p, heinv_p, heinv_p, hf3 z]
    have hz3 : rmul d.zeta (rmul d.zeta (rmul d.zeta (einv z))) = rmul d.imag (einv z) := by
      simp only [Root12Data.imag, rpow, rone_mul]
      rw [rmul_assoc, rmul_assoc]
    rw [hz3]
    calc
      rmul (rmul d.imag (einv z)) (rmul (rneg d.imag) (f z))
        = rmul (rmul d.imag (rneg d.imag)) (rmul (einv z) (f z)) := by
          rw [rmul_assoc d.imag (einv z), ← rmul_assoc (einv z) (rneg d.imag),
              rmul_comm (einv z) (rneg d.imag), rmul_assoc (rneg d.imag) (einv z),
              ← rmul_assoc d.imag (rneg d.imag)]
      _ = rmul rone (rmul (einv z) (f z)) := by rw [rmul_neg]; change rmul (rneg (rsq d.imag)) _ = _; rw [d.imag_sq, rneg_neg]
      _ = rmul (einv z) (f z) := rone_mul _
  -- Shift identities for A0, B1, B2
  have hA_p : ∀ z, A0 (gadd z c) = A0 z := by
    intro z
    simp only [A0]
    rw [hPhi3 z]
    congr 1
    calc
      radd (radd (Phi (gadd z c)) (Phi (gadd (gadd z c) c))) (Phi z)
        = radd (Phi z) (radd (Phi (gadd z c)) (Phi (gadd (gadd z c) c))) := radd_comm _ _
      _ = radd (radd (Phi z) (Phi (gadd z c))) (Phi (gadd (gadd z c) c)) := (radd_assoc _ _ _).symm
  have hA_m : ∀ z, A0 (gsub z c) = A0 z := by
    intro z
    have h := hA_p (gsub z c)
    rw [gsub_add_cancel] at h
    exact h.symm
  have hB1_p : ∀ z, B1 (gadd z c) = rmul d.omega (B1 z) := by
    intro z
    simp only [B1]
    rw [hPhi3 z]
    rw [← rmul_assoc d.omega inv3, rmul_comm d.omega inv3, rmul_assoc inv3 d.omega]
    congr 1
    rw [left_distrib, left_distrib, ← rmul_assoc d.omega (rsq d.omega) (Phi (gadd z c)),
        ← rmul_assoc d.omega d.omega (Phi (gadd (gadd z c) c)), d.omega_mul_omega_sq, rone_mul]
    change radd (radd (Phi (gadd z c)) (rmul (rsq d.omega) (Phi (gadd (gadd z c) c))))
                (rmul d.omega (Phi z)) =
           radd (radd (rmul d.omega (Phi z)) (Phi (gadd z c)))
                (rmul (rsq d.omega) (Phi (gadd (gadd z c) c)))
    calc
      radd (radd (Phi (gadd z c)) (rmul (rsq d.omega) (Phi (gadd (gadd z c) c))))
           (rmul d.omega (Phi z))
        = radd (rmul d.omega (Phi z))
               (radd (Phi (gadd z c)) (rmul (rsq d.omega) (Phi (gadd (gadd z c) c)))) :=
          radd_comm _ _
      _ = radd (radd (rmul d.omega (Phi z)) (Phi (gadd z c)))
               (rmul (rsq d.omega) (Phi (gadd (gadd z c) c))) := (radd_assoc _ _ _).symm
  have hB1_m : ∀ z, B1 (gsub z c) = rmul (rsq d.omega) (B1 z) := by
    intro z
    have h := congrArg (rmul (rsq d.omega)) (hB1_p (gsub z c))
    rw [gsub_add_cancel, ← rmul_assoc (rsq d.omega) d.omega, d.omega_cube, rone_mul] at h
    exact h.symm
  have hB2_p : ∀ z, B2 (gadd z c) = rmul (rsq d.omega) (B2 z) := by
    intro z
    simp only [B2]
    rw [hPhi3 z]
    rw [← rmul_assoc (rsq d.omega) inv3, rmul_comm (rsq d.omega) inv3, rmul_assoc inv3 (rsq d.omega)]
    congr 1
    rw [left_distrib, left_distrib, ← rmul_assoc (rsq d.omega) d.omega, ← rmul_assoc (rsq d.omega) (rsq d.omega),
        d.omega_cube, rone_mul]
    have hw4 : rmul (rsq d.omega) (rsq d.omega) = d.omega := by
      calc
        rmul (rsq d.omega) (rsq d.omega) = rmul (rsq d.omega) (rmul d.omega d.omega) := rfl
        _ = rmul (rmul (rsq d.omega) d.omega) d.omega := (rmul_assoc _ _ _).symm
        _ = d.omega := by rw [d.omega_cube, rone_mul]
    rw [hw4]
    calc
      radd (radd (Phi (gadd z c)) (rmul d.omega (Phi (gadd (gadd z c) c))))
           (rmul (rsq d.omega) (Phi z))
        = radd (rmul (rsq d.omega) (Phi z))
               (radd (Phi (gadd z c)) (rmul d.omega (Phi (gadd (gadd z c) c)))) :=
          radd_comm _ _
      _ = radd (radd (rmul (rsq d.omega) (Phi z)) (Phi (gadd z c)))
               (rmul d.omega (Phi (gadd (gadd z c) c))) := (radd_assoc _ _ _).symm
  have hB2_m : ∀ z, B2 (gsub z c) = rmul d.omega (B2 z) := by
    intro z
    have h := congrArg (rmul d.omega) (hB2_p (gsub z c))
    rw [gsub_add_cancel, ← rmul_assoc d.omega (rsq d.omega), d.omega_mul_omega_sq, rone_mul] at h
    exact h.symm
  -- Reconstruction: A0(z) + B1(z) + B2(z) = Phi(z), hence e(z)*(A0+B1+B2) = f(z)
  have hdecomp : ∀ z, f z = rmul (e z) (radd (radd (A0 z) (B1 z)) (B2 z)) := by
    intro z
    have hsum : radd (radd (A0 z) (B1 z)) (B2 z) = Phi z := by
      simp only [A0, B1, B2]
      rw [← left_distrib, ← left_distrib]
      let p0 := Phi z
      let p1 := Phi (gadd z c)
      let p2 := Phi (gadd (gadd z c) c)
      let w := d.omega
      let w2 := rsq d.omega
      have t3 : ∀ x1 x2 x3 y1 y2 y3 z1 z2 z3 : R,
          radd (radd (radd (radd x1 x2) x3) (radd (radd y1 y2) y3)) (radd (radd z1 z2) z3) =
          radd (radd (radd (radd x1 y1) z1) (radd (radd x2 y2) z2)) (radd (radd x3 y3) z3) := by
        intro x1 x2 x3 y1 y2 y3 z1 z2 z3
        have p2l : ∀ u1 u2 v1 v2 : R,
            radd (radd u1 u2) (radd v1 v2) = radd (radd u1 v1) (radd u2 v2) := by
          intro u1 u2 v1 v2
          calc
            radd (radd u1 u2) (radd v1 v2)
              = radd u1 (radd u2 (radd v1 v2)) := radd_assoc _ _ _
            _ = radd u1 (radd (radd u2 v1) v2) := by rw [radd_assoc]
            _ = radd u1 (radd (radd v1 u2) v2) := by rw [radd_comm u2 v1]
            _ = radd u1 (radd v1 (radd u2 v2)) := by rw [radd_assoc]
            _ = radd (radd u1 v1) (radd u2 v2) := (radd_assoc _ _ _).symm
        rw [p2l (radd x1 x2) x3 (radd y1 y2) y3,
            p2l (radd (radd x1 x2) (radd y1 y2)) (radd x3 y3) (radd z1 z2) z3,
            p2l x1 x2 y1 y2, p2l (radd x1 y1) (radd x2 y2) z1 z2]
      rw [t3]
      have c0 : radd (radd p0 p0) p0 = rmul (rnat 3) p0 := (rthree_mul p0).symm
      have c1 : radd (radd p1 (rmul w2 p1)) (rmul w p1) = rzero := by
        calc
          radd (radd p1 (rmul w2 p1)) (rmul w p1)
            = radd (radd (rmul rone p1) (rmul w p1)) (rmul w2 p1) := by
              rw [rone_mul, radd_assoc, radd_comm (rmul w2 p1), ← radd_assoc]
          _ = rmul (radd (radd rone w) w2) p1 := by rw [← right_distrib, ← right_distrib]
          _ = rmul rzero p1 := by rw [d.omega_quad]
          _ = rzero := rzero_mul _
      have c2 : radd (radd p2 (rmul w p2)) (rmul w2 p2) = rzero := by
        calc
          radd (radd p2 (rmul w p2)) (rmul w2 p2)
            = radd (radd (rmul rone p2) (rmul w p2)) (rmul w2 p2) := by rw [rone_mul]
          _ = rmul (radd (radd rone w) w2) p2 := by rw [← right_distrib, ← right_distrib]
          _ = rmul rzero p2 := by rw [d.omega_quad]
          _ = rzero := rzero_mul _
      rw [c0, c1, c2, radd_zero, radd_zero, ← rmul_assoc, rmul_comm inv3 (rnat 3),
          hinv3, rone_mul]
    rw [hsum]
    simp only [Phi]
    rw [← rmul_assoc, he_inv z, rone_mul]
  refine ⟨hdecomp, ?_⟩
  constructor
  · intro hferm z
    have hid := fermat_eigenspace_identity d c e A0 B1 B2
      he_p he_m hA_p hA_m hB1_p hB1_m hB2_p hB2_m z
    have hfz : rmul (e z) (radd (radd (A0 z) (B1 z)) (B2 z)) = f z := (hdecomp z).symm
    have hfzp : rmul (e (gadd z c)) (radd (radd (A0 (gadd z c)) (B1 (gadd z c))) (B2 (gadd z c))) =
        f (gadd z c) := (hdecomp (gadd z c)).symm
    have hfzm : rmul (e (gsub z c)) (radd (radd (A0 (gsub z c)) (B1 (gsub z c))) (B2 (gsub z c))) =
        f (gsub z c) := (hdecomp (gsub z c)).symm
    simp only [] at hid
    rw [hfz, hfzp, hfzm, hferm z, rsub_self] at hid
    -- 0 = 3 * e(z)^2 * (B1(z)^2 + 2*A0(z)*B2(z))
    have hmul := congrArg (fun x => rmul (rmul inv3 (rsq (einv z))) x) hid.symm
    rw [rmul_zero] at hmul
    have hcancel : rmul (rmul inv3 (rsq (einv z))) (rmul (rnat 3) (rsq (e z))) = rone := by
      calc
        rmul (rmul inv3 (rsq (einv z))) (rmul (rnat 3) (rsq (e z)))
          = rmul (rmul (rnat 3) inv3) (rsq (rmul (e z) (einv z))) := by
            rw [rsq_mul, rmul_comm (rsq (e z)) (rsq (einv z)),
                rmul_assoc inv3 (rsq (einv z)), ← rmul_assoc (rsq (einv z)) (rnat 3),
                rmul_comm (rsq (einv z)) (rnat 3), rmul_assoc (rnat 3) (rsq (einv z)),
                ← rmul_assoc inv3 (rnat 3), rmul_comm inv3 (rnat 3)]
        _ = rone := by rw [hinv3, he_inv z, rone_mul, rsq, rone_mul]
    rw [← rmul_assoc (rnat 3) (rsq (e z)),
        ← rmul_assoc (rmul inv3 (rsq (einv z))) (rmul (rnat 3) (rsq (e z))),
        hcancel, rone_mul] at hmul
    exact hmul
  · intro hquad z
    have hsol := fermat_eigenspace_solution d c e A0 B1 B2
      he_p he_m hA_p hA_m hB1_p hB1_m hB2_p hB2_m hquad z
    simp only [] at hsol
    rw [← hdecomp (gadd z c), ← hdecomp (gsub z c), ← hdecomp z] at hsol
    exact hsol

/-! ## Section 4: Explicit Counterexample Family to Theorem 3.2(I) of arXiv:2502.02940 -/

/-- General 2-parameter family of exponential polynomials
    F_{a,b,d}(q, q^{-1}) = a * q^{-1} + b * q^3 + d * q^7
    evaluated at q = exp(i*pi*z/6). -/
def counterexampleFamily (a b c : R) (q qinv : R) : R :=
  radd (radd (rmul a qinv) (rmul b (rpow q 3))) (rmul c (rpow q 7))

/-- The explicit counterexample
    f(z) = exp(-i*pi*z/6) + 2*exp(i*pi*z/2) - 2*exp(7*i*pi*z/6)
    represented algebraically as F(q, q^{-1}) = q^{-1} + 2*q^3 - 2*q^7. -/
def counterexampleF (q qinv : R) : R :=
  counterexampleFamily rone (rnat 2) (rneg (rnat 2)) q qinv

/-- Every member of the family with b^2 + 2*a*c = 0 satisfies the exact
    Fermat two-shift functional equation F(zeta*q)^2 + F(zeta^(-1)*q)^2 = F(q)^2
    for ALL q, qinv in R with q * qinv = 1 (hence identically on C). -/
theorem counterexample_family_satisfies_fermat
    (d : Root12Data R) (a b c : R)
    (hquad : radd (rsq b) (rmul (rnat 2) (rmul a c)) = rzero)
    (q qinv : R) (hq : rmul q qinv = rone) :
    radd (rsq (counterexampleFamily a b c (rmul d.zeta q) (rmul d.zinv qinv)))
         (rsq (counterexampleFamily a b c (rmul d.zinv q) (rmul d.zeta qinv)))
    = rsq (counterexampleFamily a b c q qinv) := by
  -- Express via the eigenspace identity at the single point q!
  have hpow_mul : ∀ (x y : R) (n : Nat), rpow (rmul x y) n = rmul (rpow x n) (rpow y n) := by
    intro x y n
    induction n with
    | zero => simp only [rpow, rone_mul]
    | succ n ih =>
      simp only [rpow]
      rw [ih]
      calc
        rmul (rmul (rpow x n) (rpow y n)) (rmul x y)
          = rmul (rpow x n) (rmul (rpow y n) (rmul x y)) := rmul_assoc _ _ _
        _ = rmul (rpow x n) (rmul (rmul (rpow y n) x) y) := by rw [rmul_assoc]
        _ = rmul (rpow x n) (rmul (rmul x (rpow y n)) y) := by rw [rmul_comm (rpow y n) x]
        _ = rmul (rpow x n) (rmul x (rmul (rpow y n) y)) := by rw [rmul_assoc]
        _ = rmul (rmul (rpow x n) x) (rmul (rpow y n) y) := (rmul_assoc _ _ _).symm
  -- Factor out qinv from each term: q^3 = qinv * q^4, q^7 = qinv * q^8
  have hq3 : rpow q 3 = rmul qinv (rpow q 4) := by
    have h4 : rpow q 4 = rmul q (rpow q 3) := by
      have h13 : (4 : Nat) = 1 + 3 := rfl
      rw [h13, rpow_add]
      simp only [rpow, rone_mul]
    rw [h4, ← rmul_assoc, rmul_comm qinv q, hq, rone_mul]
  have hq7 : rpow q 7 = rmul qinv (rpow q 8) := by
    have h8 : rpow q 8 = rmul q (rpow q 7) := by
      have h17 : (8 : Nat) = 1 + 7 := rfl
      rw [h17, rpow_add]
      simp only [rpow, rone_mul]
    rw [h8, ← rmul_assoc, rmul_comm qinv q, hq, rone_mul]
  -- Useful zeta/zinv powers
  have hz4 : rpow d.zeta 4 = d.omega := rfl
  have hz8 : rpow d.zeta 8 = rsq d.omega := by
    have h44 : (8 : Nat) = 4 + 4 := rfl
    rw [h44, rpow_add]
    rfl
  have hz3_eq : rpow d.zeta 3 = rmul d.zinv d.omega := by
    have h : rmul d.zeta (rmul d.zinv d.omega) = d.omega := by
      rw [← rmul_assoc, d.zeta_mul_zinv, rone_mul]
    have h' : rmul d.zeta (rpow d.zeta 3) = d.omega := by
      have h13 : (4 : Nat) = 1 + 3 := rfl
      change rmul d.zeta (rpow d.zeta 3) = rpow d.zeta 4
      rw [h13, rpow_add]
      simp only [rpow, rone_mul]
    calc
      rpow d.zeta 3 = rmul rone (rpow d.zeta 3) := (rone_mul _).symm
      _ = rmul (rmul d.zinv d.zeta) (rpow d.zeta 3) := by rw [d.zinv_mul_zeta]
      _ = rmul d.zinv (rmul d.zeta (rpow d.zeta 3)) := rmul_assoc _ _ _
      _ = rmul d.zinv d.omega := by rw [h']
  have hz7_eq : rpow d.zeta 7 = rmul d.zinv (rsq d.omega) := by
    have h' : rmul d.zeta (rpow d.zeta 7) = rsq d.omega := by
      rw [← hz8]
      have h17 : (8 : Nat) = 1 + 7 := rfl
      rw [h17, rpow_add]
      simp only [rpow, rone_mul]
    calc
      rpow d.zeta 7 = rmul rone (rpow d.zeta 7) := (rone_mul _).symm
      _ = rmul (rmul d.zinv d.zeta) (rpow d.zeta 7) := by rw [d.zinv_mul_zeta]
      _ = rmul d.zinv (rmul d.zeta (rpow d.zeta 7)) := rmul_assoc _ _ _
      _ = rmul d.zinv (rsq d.omega) := by rw [h']
  have hzi3_eq : rpow d.zinv 3 = rmul d.zeta (rsq d.omega) := by
    have h3 : rpow d.zinv 3 = rneg d.imag := by
      simp only [rpow, rone_mul]
      exact d.zinv_cube
    rw [h3]
    have h9 : rmul d.zeta (rsq d.omega) = rneg d.imag := by
      rw [d.omega_sq_eq, rmul_neg]
      simp only [Root12Data.imag, rpow, rone_mul]
      rw [rmul_comm d.zeta (rmul d.zeta d.zeta)]
    exact h9.symm
  have hzi7_eq : rpow d.zinv 7 = rmul d.zeta d.omega := by
    have h4 : rpow d.zinv 4 = rsq d.omega := by
      have h22 : (4 : Nat) = 2 + 2 := rfl
      rw [h22, rpow_add]
      have h2 : rpow d.zinv 2 = rsq d.zinv := by simp only [rpow, rone_mul, rsq]
      rw [h2, d.zinv_sq_eq_neg_omega, rneg_mul_neg]
    have h7 : rpow d.zinv 7 = rmul (rpow d.zinv 4) (rpow d.zinv 3) := by
      have h43 : (7 : Nat) = 4 + 3 := rfl
      rw [h43, rpow_add]
    rw [h7, h4, hzi3_eq, rmul_comm d.zeta (rsq d.omega), ← rmul_assoc]
    have hw4 : rmul (rsq d.omega) (rsq d.omega) = d.omega := by
      calc
        rmul (rsq d.omega) (rsq d.omega) = rmul (rsq d.omega) (rmul d.omega d.omega) := rfl
        _ = rmul (rmul (rsq d.omega) d.omega) d.omega := (rmul_assoc _ _ _).symm
        _ = d.omega := by rw [d.omega_cube, rone_mul]
    rw [hw4, rmul_comm]
  -- Set A0 = a, B1 = b * q^4, B2 = c * q^8
  let A0 := a
  let B1 := rmul b (rpow q 4)
  let B2 := rmul c (rpow q 8)
  -- Express F(q), F(zeta*q), F(zinv*q) in factored form
  have hF0 : counterexampleFamily a b c q qinv = rmul qinv (radd (radd A0 B1) B2) := by
    simp only [counterexampleFamily, A0, B1, B2]
    rw [hq3, hq7, left_distrib, left_distrib]
    rw [rmul_comm a qinv]
    rw [← rmul_assoc b qinv, rmul_comm b qinv, rmul_assoc qinv b]
    rw [← rmul_assoc c qinv, rmul_comm c qinv, rmul_assoc qinv c]
  have hFp : counterexampleFamily a b c (rmul d.zeta q) (rmul d.zinv qinv) =
      rmul (rmul d.zinv qinv) (radd (radd A0 (rmul d.omega B1)) (rmul (rsq d.omega) B2)) := by
    simp only [counterexampleFamily, A0, B1, B2]
    rw [hpow_mul, hpow_mul, hz3_eq, hz7_eq, hq3, hq7]
    rw [left_distrib, left_distrib]
    congr 1
    · congr 1
      · exact rmul_comm _ _
      · rw [rmul_assoc d.zinv d.omega, ← rmul_assoc d.omega qinv,
            rmul_comm d.omega qinv, rmul_assoc qinv d.omega,
            ← rmul_assoc d.zinv qinv, ← rmul_assoc b (rmul d.zinv qinv),
            rmul_comm b (rmul d.zinv qinv), rmul_assoc (rmul d.zinv qinv) b,
            ← rmul_assoc b d.omega, rmul_comm b d.omega, rmul_assoc d.omega b]
    · rw [rmul_assoc d.zinv (rsq d.omega), ← rmul_assoc (rsq d.omega) qinv,
          rmul_comm (rsq d.omega) qinv, rmul_assoc qinv (rsq d.omega),
          ← rmul_assoc d.zinv qinv, ← rmul_assoc c (rmul d.zinv qinv),
          rmul_comm c (rmul d.zinv qinv), rmul_assoc (rmul d.zinv qinv) c,
          ← rmul_assoc c (rsq d.omega), rmul_comm c (rsq d.omega),
          rmul_assoc (rsq d.omega) c]
  have hFm : counterexampleFamily a b c (rmul d.zinv q) (rmul d.zeta qinv) =
      rmul (rmul d.zeta qinv) (radd (radd A0 (rmul (rsq d.omega) B1)) (rmul d.omega B2)) := by
    simp only [counterexampleFamily, A0, B1, B2]
    rw [hpow_mul, hpow_mul, hzi3_eq, hzi7_eq, hq3, hq7]
    rw [left_distrib, left_distrib]
    congr 1
    · congr 1
      · exact rmul_comm _ _
      · rw [rmul_assoc d.zeta (rsq d.omega), ← rmul_assoc (rsq d.omega) qinv,
            rmul_comm (rsq d.omega) qinv, rmul_assoc qinv (rsq d.omega),
            ← rmul_assoc d.zeta qinv, ← rmul_assoc b (rmul d.zeta qinv),
            rmul_comm b (rmul d.zeta qinv), rmul_assoc (rmul d.zeta qinv) b,
            ← rmul_assoc b (rsq d.omega), rmul_comm b (rsq d.omega),
            rmul_assoc (rsq d.omega) b]
    · rw [rmul_assoc d.zeta d.omega, ← rmul_assoc d.omega qinv,
          rmul_comm d.omega qinv, rmul_assoc qinv d.omega,
          ← rmul_assoc d.zeta qinv, ← rmul_assoc c (rmul d.zeta qinv),
          rmul_comm c (rmul d.zeta qinv), rmul_assoc (rmul d.zeta qinv) c,
          ← rmul_assoc c d.omega, rmul_comm c d.omega, rmul_assoc d.omega c]
  -- Now apply eigenspace_sum_identity
  rw [hF0, hFp, hFm, rsq_mul, rsq_mul, rsq_mul, rsq_mul, rsq_mul,
      d.zinv_sq_eq_neg_omega, d.zeta_sq_eq_neg_omega_sq]
  have hBquad : radd (rsq B1) (rmul (rnat 2) (rmul A0 B2)) = rzero := by
    simp only [A0, B1, B2]
    rw [rsq_mul]
    have h44 : rsq (rpow q 4) = rpow q 8 := by
      simp only [rsq]
      rw [← rpow_add]
    rw [h44]
    calc
      radd (rmul (rsq b) (rpow q 8)) (rmul (rnat 2) (rmul a (rmul c (rpow q 8))))
        = rmul (radd (rsq b) (rmul (rnat 2) (rmul a c))) (rpow q 8) := by
          rw [right_distrib, ← rmul_assoc a c, rmul_assoc (rnat 2) (rmul a c)]
      _ = rzero := by rw [hquad, rzero_mul]
  have hcore := eigenspace_sum_identity d A0 B1 B2
  rw [hBquad, rmul_zero] at hcore
  let E := rsq qinv
  let S0 := rsq (radd (radd A0 B1) B2)
  let S1 := rsq (radd (radd A0 (rmul d.omega B1)) (rmul (rsq d.omega) B2))
  let S2 := rsq (radd (radd A0 (rmul (rsq d.omega) B1)) (rmul d.omega B2))
  have hdiff : rsub (rmul E S0) (radd (rmul (rmul (rneg d.omega) E) S1) (rmul (rmul (rneg (rsq d.omega)) E) S2)) = rzero := by
    calc
      rsub (rmul E S0) (radd (rmul (rmul (rneg d.omega) E) S1) (rmul (rmul (rneg (rsq d.omega)) E) S2))
        = radd (rmul E S0) (rneg (radd (rneg (rmul E (rmul d.omega S1)))
                                       (rneg (rmul E (rmul (rsq d.omega) S2))))) := by
          simp only [rsub]
          rw [rneg_mul, rneg_mul, rneg_mul, rneg_mul]
          rw [rmul_comm d.omega E, rmul_assoc E d.omega S1, rmul_comm (rsq d.omega) E, rmul_assoc E (rsq d.omega) S2]
      _ = rmul E (radd (radd S0 (rmul d.omega S1)) (rmul (rsq d.omega) S2)) := by
          rw [rneg_add_distrib, rneg_neg, rneg_neg, ← radd_assoc,
              ← left_distrib, ← left_distrib]
      _ = rzero := by rw [hcore, rmul_zero]
  exact ((rsub_eq_zero_iff _ _).mp hdiff).symm

/-- Specialized theorem for our explicit counterexample F(q) = q^(-1) + 2*q^3 - 2*q^7. -/
theorem counterexample_satisfies_fermat
    (d : Root12Data R) (q qinv : R) (hq : rmul q qinv = rone) :
    radd (rsq (counterexampleF (rmul d.zeta q) (rmul d.zinv qinv)))
         (rsq (counterexampleF (rmul d.zinv q) (rmul d.zeta qinv)))
    = rsq (counterexampleF q qinv) := by
  apply counterexample_family_satisfies_fermat d rone (rnat 2) (rneg (rnat 2))
  · rw [rone_mul, rmul_neg, rsq, radd_neg]
  · exact hq

/-- Exact algebraic witness for the non-constancy of f(z+1)/f(z):
    zeta^2 * (zeta^4 - zeta^8 + 2) * (f(1)^2 - f(0) * f(2)) = -42. -/
theorem counterexample_nonconstant_ratio_witness (d : Root12Data R) :
    let f0 := counterexampleF rone rone
    let f1 := counterexampleF d.zeta d.zinv
    let f2 := counterexampleF (rsq d.zeta) (rsq d.zinv)
    let delta := rsub d.omega (rsq d.omega)
    rmul (rmul (rsq d.zeta) (radd delta (rnat 2))) (rsub (rsq f1) (rmul f0 f2)) =
    rneg (rnat 42) := by
  intro f0 f1 f2 delta
  -- Step 1: f0 = 1
  have hf0 : f0 = rone := by
    simp only [f0, counterexampleF, counterexampleFamily]
    have hp1 : ∀ n : Nat, rpow (rone : R) n = rone := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp only [rpow, ih, rone_mul]
    rw [hp1 3, hp1 7, rone_mul, rmul_one, rmul_one, radd_assoc, radd_neg, radd_zero]
  -- Step 2: f1 = zinv * (1 + 2 * delta)
  have hf1 : f1 = rmul d.zinv (radd rone (rmul (rnat 2) delta)) := by
    simp only [f1, counterexampleF, counterexampleFamily, delta]
    have hz3 : rpow d.zeta 3 = rmul d.zinv d.omega := by
      have h' : rmul d.zeta (rpow d.zeta 3) = d.omega := by
        have h13 : (4 : Nat) = 1 + 3 := rfl
        change rmul d.zeta (rpow d.zeta 3) = rpow d.zeta 4
        rw [h13, rpow_add]
        simp only [rpow, rone_mul]
      calc
        rpow d.zeta 3 = rmul rone (rpow d.zeta 3) := (rone_mul _).symm
        _ = rmul (rmul d.zinv d.zeta) (rpow d.zeta 3) := by rw [d.zinv_mul_zeta]
        _ = rmul d.zinv (rmul d.zeta (rpow d.zeta 3)) := rmul_assoc _ _ _
        _ = rmul d.zinv d.omega := by rw [h']
    have hz7 : rpow d.zeta 7 = rmul d.zinv (rsq d.omega) := by
      have hz8 : rpow d.zeta 8 = rsq d.omega := by
        have h44 : (8 : Nat) = 4 + 4 := rfl
        rw [h44, rpow_add]
        rfl
      have h' : rmul d.zeta (rpow d.zeta 7) = rsq d.omega := by
        rw [← hz8]
        have h17 : (8 : Nat) = 1 + 7 := rfl
        rw [h17, rpow_add]
        simp only [rpow, rone_mul]
      calc
        rpow d.zeta 7 = rmul rone (rpow d.zeta 7) := (rone_mul _).symm
        _ = rmul (rmul d.zinv d.zeta) (rpow d.zeta 7) := by rw [d.zinv_mul_zeta]
        _ = rmul d.zinv (rmul d.zeta (rpow d.zeta 7)) := rmul_assoc _ _ _
        _ = rmul d.zinv (rsq d.omega) := by rw [h']
    rw [hz3, hz7, rone_mul]
    simp only [rsub]
    rw [left_distrib, rmul_one, left_distrib, rmul_neg, left_distrib, rmul_neg,
        rneg_mul, radd_assoc]
    congr 1
    rw [← rmul_assoc (rnat 2) d.zinv, rmul_comm (rnat 2) d.zinv, rmul_assoc d.zinv (rnat 2)]
    rw [← rmul_assoc (rnat 2) d.zinv, rmul_comm (rnat 2) d.zinv, rmul_assoc d.zinv (rnat 2)]
  -- Step 3: f2 = zinv^2 * (1 - 2 * delta)
  have hf2 : f2 = rmul (rsq d.zinv) (rsub rone (rmul (rnat 2) delta)) := by
    simp only [f2, counterexampleF, counterexampleFamily, delta]
    have h_pow2 : ∀ n : Nat, rpow (rsq d.zeta) n = rpow d.zeta (n + n) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [rpow, ih, Nat.succ_add, Nat.add_succ, rpow, rpow, rmul_assoc]
    have hz6 : rpow (rsq d.zeta) 3 = rmul (rsq d.zinv) (rsq d.omega) := by
      have h23 : rpow (rsq d.zeta) 3 = rpow d.zeta 6 := h_pow2 3
      rw [h23, d.zeta_pow6, d.zinv_sq_eq_neg_omega, rneg_mul, d.omega_mul_omega_sq]
    have hz14 : rpow (rsq d.zeta) 7 = rmul (rsq d.zinv) d.omega := by
      have h27 : rpow (rsq d.zeta) 7 = rpow d.zeta 14 := by
        have h_pow2 : ∀ n : Nat, rpow (rsq d.zeta) n = rpow d.zeta (n + n) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [rpow, ih, Nat.succ_add, Nat.add_succ, rpow, rpow, rmul_assoc]
        exact h_pow2 7
      rw [h27]
      have h14 : (14 : Nat) = (6 + 6) + 2 := rfl
      rw [h14, rpow_add, rpow_add, d.zeta_pow6, rneg_mul_neg, rone_mul, rone_mul,
          d.zinv_sq_eq_neg_omega, rneg_mul]
      change rpow d.zeta 2 = rneg (rsq d.omega)
      rw [d.omega_sq_eq, rneg_neg]
    rw [hz6, hz14, rone_mul]
    simp only [rsub]
    rw [left_distrib, rmul_one, rmul_neg, left_distrib, rmul_neg, left_distrib,
        rmul_neg, rneg_add_distrib, rneg_neg, rneg_mul, radd_assoc]
    congr 1
    rw [radd_comm (rmul (rnat 2) (rmul (rsq d.zinv) (rsq d.omega)))]
    congr 1
    · rw [← rmul_assoc (rnat 2) (rsq d.zinv), rmul_comm (rnat 2) (rsq d.zinv),
          rmul_assoc (rsq d.zinv) (rnat 2)]
    · rw [← rmul_assoc (rnat 2) (rsq d.zinv), rmul_comm (rnat 2) (rsq d.zinv),
          rmul_assoc (rsq d.zinv) (rnat 2)]
  -- Step 4: delta^2 = -3
  have hdelta_sq : rsq delta = rneg (rnat 3) := by
    simp only [delta, rsub]
    rw [rsq_add, rsq_neg, rmul_neg, d.omega_mul_omega_sq, rmul_neg, rmul_one]
    have hw4 : rsq (rsq d.omega) = d.omega := by
      change rmul (rsq d.omega) (rmul d.omega d.omega) = d.omega
      rw [← rmul_assoc, d.omega_cube, rone_mul]
    rw [hw4]
    -- w^2 - 2 + w = (w^2 + w + 1) - 3 = -3
    have h1 : radd (rsq d.omega) d.omega = rneg rone := by
      apply rneg_unique
      rw [radd_comm (rsq d.omega) d.omega, ← radd_assoc, d.omega_quad]
    calc
      radd (radd (rsq d.omega) (rneg (rnat 2))) d.omega
        = radd (radd (rsq d.omega) d.omega) (rneg (rnat 2)) := by
          rw [radd_assoc, radd_comm (rneg (rnat 2)) d.omega, ← radd_assoc]
      _ = radd (rneg rone) (rneg (rnat 2)) := by rw [h1]
      _ = rneg (radd rone (rnat 2)) := (rneg_add_distrib _ _).symm
      _ = rneg (rnat 3) := by
          rw [rnat_three, rnat_two, radd_comm rone (radd rone rone)]
  -- Step 5: Compute zeta^2 * (f1^2 - f0 * f2) = 6 * (delta - 2)
  have hzz : rmul (rsq d.zeta) (rsq d.zinv) = rone := by
    rw [← rsq_mul, d.zeta_mul_zinv, rsq, rone_mul]
  have hstep5 : rmul (rsq d.zeta) (rsub (rsq f1) (rmul f0 f2)) =
      rmul (rnat 6) (rsub delta (rnat 2)) := by
    rw [hf0, rone_mul, hf1, hf2, rsq_mul]
    rw [rsub, left_distrib, rmul_neg,
        ← rmul_assoc (rsq d.zeta) (rsq d.zinv),
        ← rmul_assoc (rsq d.zeta) (rsq d.zinv),
        hzz, rone_mul, rone_mul]
    -- Now LHS = (1 + 2*delta)^2 - (1 - 2*delta)
    rw [rsq_add, rsq, rone_mul, rone_mul, rsq_mul, hdelta_sq]
    rw [rsub, rneg_add_distrib, rneg_neg, rmul_neg]
    -- (1 + 2*(2*delta) + (- (2^2 * 3))) + (-1 + 2*delta) = 6*delta - 12 = 6*(delta - 2)
    have h4x3 : rmul (rsq (rnat 2 : R)) (rnat 3) = rnat 12 := by
      simp only [rsq, rnat, rzero_add, right_distrib, left_distrib,
                 rone_mul, radd_assoc]
    have h6 : radd (rmul (rnat 2) (rmul (rnat 2) delta)) (rmul (rnat 2) delta) =
        rmul (rnat 6) delta := by
      rw [← rmul_assoc (rnat 2) (rnat 2) delta, ← right_distrib]
      have h222 : radd (rmul (rnat 2 : R) (rnat 2)) (rnat 2) = rnat 6 := by
        simp only [rnat, rzero_add, right_distrib, left_distrib,
                   rone_mul, radd_assoc]
      rw [h222]
    have h6x2 : rmul (rnat 6 : R) (rnat 2) = rnat 12 := by
      simp only [rnat, rzero_add, right_distrib, left_distrib,
                 rone_mul, radd_assoc]
    rw [h4x3]
    change _ = rmul (rnat 6) (radd delta (rneg (rnat 2)))
    rw [left_distrib (rnat 6) delta (rneg (rnat 2)), rmul_neg, h6x2]
    calc
      radd (radd (radd rone (rmul (rnat 2) (rmul (rnat 2) delta))) (rneg (rnat 12)))
           (radd (rneg rone) (rmul (rnat 2) delta))
        = radd (radd (radd rone (rneg rone))
                     (radd (rmul (rnat 2) (rmul (rnat 2) delta)) (rmul (rnat 2) delta)))
               (rneg (rnat 12)) := by
          -- pure AC rearrangement
          have ac : ∀ p q r s t : R,
              radd (radd (radd p q) r) (radd s t) = radd (radd (radd p s) (radd q t)) r := by
            intro p q r s t
            calc
              radd (radd (radd p q) r) (radd s t)
                = radd (radd p q) (radd r (radd s t)) := radd_assoc _ _ _
              _ = radd (radd p q) (radd (radd s t) r) := by rw [radd_comm r (radd s t)]
              _ = radd (radd (radd p q) (radd s t)) r := (radd_assoc _ _ _).symm
              _ = radd (radd (radd p s) (radd q t)) r := by
                congr 1
                calc
                  radd (radd p q) (radd s t)
                    = radd p (radd q (radd s t)) := radd_assoc _ _ _
                  _ = radd p (radd (radd q s) t) := by rw [radd_assoc]
                  _ = radd p (radd (radd s q) t) := by rw [radd_comm q s]
                  _ = radd p (radd s (radd q t)) := by rw [radd_assoc]
                  _ = radd (radd p s) (radd q t) := (radd_assoc _ _ _).symm
          exact ac _ _ _ _ _
      _ = radd (rmul (rnat 6) delta) (rneg (rnat 12)) := by
          rw [radd_neg, rzero_add, h6]
  -- Step 6: Multiply by (delta + 2): 6 * (delta + 2) * (delta - 2) = 6 * (-3 - 4) = -42
  calc
    rmul (rmul (rsq d.zeta) (radd delta (rnat 2))) (rsub (rsq f1) (rmul f0 f2))
      = rmul (radd delta (rnat 2)) (rmul (rsq d.zeta) (rsub (rsq f1) (rmul f0 f2))) := by
        rw [rmul_comm (rsq d.zeta) (radd delta (rnat 2)), rmul_assoc]
    _ = rmul (radd delta (rnat 2)) (rmul (rnat 6) (rsub delta (rnat 2))) := by rw [hstep5]
    _ = rmul (rnat 6) (rmul (radd delta (rnat 2)) (rsub delta (rnat 2))) := by
        rw [← rmul_assoc, rmul_comm (radd delta (rnat 2)) (rnat 6), rmul_assoc]
    _ = rmul (rnat 6) (rsub (rsq delta) (rsq (rnat 2))) := by
        congr 1
        have hdiffsq : ∀ x y : R, rmul (radd x y) (rsub x y) = rsub (rsq x) (rsq y) := by
          intro x y
          simp only [rsub, rsq]
          rw [left_distrib, rmul_neg, right_distrib, right_distrib, rneg_add_distrib,
              rmul_comm y x, radd_assoc (rmul x x),
              ← radd_assoc (rmul x y) (rneg (rmul x y)), radd_neg, rzero_add]
        exact hdiffsq delta (rnat 2)
    _ = rmul (rnat 6) (rneg (rnat 7)) := by
        congr 1
        rw [hdelta_sq]
        simp only [rsub]
        have h4 : rsq (rnat 2 : R) = rnat 4 := by
          simp only [rsq, rnat, rzero_add, right_distrib, left_distrib,
                     rone_mul, radd_assoc]
        have h34 : radd (rnat 3 : R) (rnat 4) = rnat 7 := by
          simp only [rnat, rzero_add, radd_assoc]
        rw [h4, ← rneg_add_distrib, h34]
    _ = rneg (rnat 42) := by
        rw [rmul_neg]
        congr 1
        simp only [rnat, rzero_add, right_distrib, left_distrib,
                   rone_mul, radd_assoc]

/-- Direct refutation of Theorem 3.2(I) of Mandal-Biswas-Guin (arXiv:2502.02940):
    In ANY commutative ring R with zeta^4 + 1 = zeta^2 and 42 != 0 (in particular C),
    there is NO constant M in R such that f(z + 1) = M * f(z) at z = 0, 1.
    Hence f cannot be written in the form k1 * M^z * F(z) with 1-periodic F. -/
theorem counterexample_refutes_theorem_3_2_I
    (d : Root12Data R) (h42 : (rnat 42 : R) ≠ rzero) :
    let f0 := counterexampleF rone rone
    let f1 := counterexampleF d.zeta d.zinv
    let f2 := counterexampleF (rsq d.zeta) (rsq d.zinv)
    ¬ ∃ M : R, f1 = rmul M f0 ∧ f2 = rmul M f1 := by
  intro f0 f1 f2 ⟨M, h1, h2⟩
  have hsq : rsq f1 = rmul f0 f2 := by
    rw [h2, h1]
    simp only [rsq]
    rw [rmul_comm M f0, rmul_assoc]
  have hsub : rsub (rsq f1) (rmul f0 f2) = rzero := (rsub_eq_zero_iff _ _).mpr hsq
  have hw := counterexample_nonconstant_ratio_witness d
  simp only [] at hw
  rw [hsub, rmul_zero] at hw
  have h42z : (rnat 42 : R) = rzero := by
    have h := congrArg rneg hw.symm
    rw [rneg_neg, rneg_zero] at h
    exact h
  exact h42 h42z

end Root12

/-! ## Section 5: Concrete Instantiation in Z[zeta_12] = Z[x]/(x^4 - x^2 + 1) -/

/-- Exact cyclotomic integer ring Z[zeta_12] with basis {1, zeta, zeta^2, zeta^3}
    where zeta^4 = zeta^2 - 1 (embedding into C via zeta |-> exp(i*pi/6)). -/
structure Z12 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq

namespace Z12

def zero : Z12 := ⟨0, 0, 0, 0⟩
def one : Z12 := ⟨1, 0, 0, 0⟩
def zeta : Z12 := ⟨0, 1, 0, 0⟩

def add (x y : Z12) : Z12 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def neg (x : Z12) : Z12 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

/-- Multiplication modulo zeta^4 = zeta^2 - 1, zeta^5 = zeta^3 - zeta, zeta^6 = -1. -/
def mul (x y : Z12) : Z12 :=
  let d0 := x.c0 * y.c0
  let d1 := x.c0 * y.c1 + x.c1 * y.c0
  let d2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let d3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let d4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let d5 := x.c2 * y.c3 + x.c3 * y.c2
  let d6 := x.c3 * y.c3
  ⟨d0 - d4 - d6, d1 - d5, d2 + d4, d3 + d5⟩

@[ext]
theorem ext {x y : Z12}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) :
    x = y := by
  cases x; cases y; simp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl

theorem mul_comm (x y : Z12) : mul x y = mul y x := by
  cases x with | mk x0 x1 x2 x3 =>
  cases y with | mk y0 y1 y2 y3 =>
  apply ext <;> simp only [mul] <;> simp only [Int.mul_comm x0, Int.mul_comm x1, Int.mul_comm x2, Int.mul_comm x3] <;> omega

theorem add_assoc (x y z : Z12) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; apply ext <;> simp only [add] <;> omega

theorem add_comm (x y : Z12) : add x y = add y x := by
  cases x; cases y; apply ext <;> simp only [add] <;> omega

theorem zero_add (x : Z12) : add zero x = x := by
  cases x; apply ext <;> simp only [add, zero] <;> omega

theorem add_neg (x : Z12) : add x (neg x) = zero := by
  cases x; apply ext <;> simp only [add, neg, zero] <;> omega

theorem one_mul (x : Z12) : mul one x = x := by
  cases x; apply ext <;> simp only [mul, one] <;> omega

theorem left_distrib (x y z : Z12) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with | mk x0 x1 x2 x3 =>
  cases y with | mk y0 y1 y2 y3 =>
  cases z with | mk z0 z1 z2 z3 =>
  apply ext <;> simp only [mul, add, Int.mul_add] <;> omega

theorem mul_assoc (x y z : Z12) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk x0 x1 x2 x3 =>
  cases y with | mk y0 y1 y2 y3 =>
  cases z with | mk z0 z1 z2 z3 =>
  apply ext <;>
    simp only [mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
               Int.mul_assoc] <;>
    omega

instance : CRing Z12 where
  zero := Z12.zero
  one := Z12.one
  add := Z12.add
  neg := Z12.neg
  mul := Z12.mul
  add_assoc := Z12.add_assoc
  add_comm := Z12.add_comm
  zero_add := Z12.zero_add
  add_neg := Z12.add_neg
  mul_assoc := Z12.mul_assoc
  mul_comm := Z12.mul_comm
  one_mul := Z12.one_mul
  left_distrib := Z12.left_distrib

def root12 : Root12Data Z12 where
  zeta := Z12.zeta
  spec := by decide

theorem forty_two_ne_zero : (rnat 42 : Z12) ≠ rzero := by decide

/-- Concrete instantiation of the refutation of Theorem 3.2(I) in Z[zeta_12] (subset of C):
    For every unit q in Z[zeta_12] (and more generally in C), F(zeta*q)^2 + F(zeta^(-1)*q)^2 = F(q)^2,
    yet no constant M in Z[zeta_12] satisfies F(1) = M * F(0) and F(2) = M * F(1). -/
theorem theorem_3_2_I_refuted_in_Z12 :
    (∀ q qinv : Z12, rmul q qinv = rone →
      radd (rsq (counterexampleF (rmul root12.zeta q) (rmul root12.zinv qinv)))
           (rsq (counterexampleF (rmul root12.zinv q) (rmul root12.zeta qinv)))
      = rsq (counterexampleF q qinv)) ∧
    (¬ ∃ M : Z12,
      counterexampleF root12.zeta root12.zinv = rmul M (counterexampleF rone rone) ∧
      counterexampleF (rsq root12.zeta) (rsq root12.zinv) =
        rmul M (counterexampleF root12.zeta root12.zinv)) :=
  ⟨fun q qinv hq => counterexample_satisfies_fermat root12 q qinv hq,
   counterexample_refutes_theorem_3_2_I root12 forty_two_ne_zero⟩

end Z12

end FermatTwoShift
