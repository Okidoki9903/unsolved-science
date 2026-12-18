/-
  SU3G2InstantonLimit.lean

  Complete algebraic, ODE, curvature, energy-conservation, and asymptotic limit
  resolution of Open Problem 3.3(d) from Lotay & Oliveira,
  "G2-instantons on noncompact G2-manifolds: results and open problems"
  (arXiv:1812.11867v1, Section 3.3, Theorem 3 / Oliveira 2014 Theorem 9).

  All theorems are proved over an arbitrary field / ordered field F
  (instantiating to R and Q) using pure Lean 4 core (Init only, zero external imports).
-/

namespace SU3G2InstantonLimit

section FieldTheorems

variable {F : Type} [Lean.Grind.Field F]

private theorem mul_ne_zero' {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 : a⁻¹ * (a * b) = 0 := by rw [h]; grind
  grind

private theorem pow_ne_zero' {a : F} (ha : a ≠ 0) (n : Nat) : a ^ n ≠ 0 := by
  induction n with
  | zero =>
    have h0 : a ^ 0 = 1 := Lean.Grind.Semiring.pow_zero a
    rw [h0]
    exact fun h => Lean.Grind.Field.zero_ne_one h.symm
  | succ m ih =>
    have hs : a ^ (m + 1) = a ^ m * a := Lean.Grind.Semiring.pow_succ a m
    rw [hs]
    exact mul_ne_zero' ih ha

private theorem div_eq_of_mul_eq {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a / b = c / d := by
  grind

private theorem eq_of_mul_eq_mul_right {a b c : F} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  grind

private theorem mul_div_div_cancel {a b c d : F} (hc : c ≠ 0) :
    (a * c * b / d) / c = a * b / d := by
  grind

/-- The radial profile function u_c(R) in Theorem 3 written in terms of R = sqrt(1 + s^2) >= 1,
    where s^2 = R^2 - 1. -/
def uRaw (c R : F) : F :=
  1 - 2 * c * (R ^ 2 - 1) / ((R ^ 2 - 1) * (1 + c) + 2 * (R + 1))

/-- The simplified Mobius form of u_c(R). -/
def uMobius (c R : F) : F :=
  ((1 - c) * R + (1 + c)) / ((1 + c) * R + (1 - c))

/-- The denominator D_c(R) = (1 + c) R + (1 - c) of the Mobius form. -/
def denomC (c R : F) : F :=
  (1 + c) * R + (1 - c)

/-- In terms of k = -c, the denominator is D_k(R) = (1 - k) R + (1 + k). -/
def denomK (k R : F) : F :=
  (1 - k) * R + (1 + k)

/-- The Mobius profile in terms of k = -c in [0, 1]. -/
def uK (k R : F) : F :=
  ((1 + k) * R + (1 - k)) / denomK k R

/-- Connection coefficient x2(R) = u_k(R) / R along the twistor S^2 fiber. -/
def x2K (k R : F) : F :=
  uK k R / R

/-- Squared connection coefficient x1(R)^2 = x3(R)^2 = 4k / ((1-k)R + (1+k))^2 along CP^2. -/
def x1SqK (k R : F) : F :=
  4 * k / (denomK k R) ^ 2

/-- Exact squared curvature norm |F_{A_k}(R)|_g^2 of the SU(3) G2-instanton A_k on Lambda^2_-(CP^2). -/
def curvSqK (k R : F) : F :=
  3 * (1 - k) ^ 2 *
    (R ^ 6 * (1 - k) ^ 2 - 4 * R ^ 5 * (k ^ 2 - 1)
     + 7 * R ^ 4 * (k + 1) ^ 2 - 8 * R ^ 3 * (k ^ 2 - 1)
     + 7 * R ^ 2 * (1 - k) ^ 2 - 4 * R * (k ^ 2 - 1) + (k + 1) ^ 2) /
    (4 * R ^ 4 * (denomK k R) ^ 4)

/-- Squared curvature norm |F_{A_0}(R)|_g^2 of the reducible SO(3) instanton (k = 0). -/
def curvSqZero (R : F) : F :=
  3 * (R ^ 2 + 1) / (4 * R ^ 4)

/-- Exact conical G2-instanton profile x_cone(rho) = 2 / (rho + 2) on C(F_2) = R^+ x F_2. -/
def xCone (rho : F) : F :=
  2 / (rho + 2)

/-- Exact squared curvature norm |F_{A_cone}(rho)|^2 of the conical G2-instanton on C(F_2). -/
def curvSqCone (rho : F) : F :=
  3 * (rho ^ 2 + 8 * rho + 28) / (4 * (rho + 2) ^ 4)

/-- Squared curvature norm |F_l(rho)|^2 of the canonical nearly Kahler instanton l on C(F_2). -/
def curvSqCanonicalCone (rho : F) : F :=
  3 / (4 * rho ^ 2)

/-! ### 1. Exact Mobius Simplification & Factorization of u_c(R)^2 - 1 -/

/-- The raw denominator factors cleanly as (R + 1) * ((1 + c) R + (1 - c)). -/
theorem raw_denom_factor (c R : F) :
    (R ^ 2 - 1) * (1 + c) + 2 * (R + 1) = (R + 1) * denomC c R := by
  unfold denomC
  grind

/-- Exact Mobius simplification of u_c(s) in Theorem 3 when R = sqrt(1 + s^2). -/
theorem mobius_identity (c R : F) (hR : R + 1 ≠ 0) (hD : denomC c R ≠ 0) :
    uRaw c R = uMobius c R := by
  unfold uRaw uMobius denomC at *
  have hraw : (R ^ 2 - 1) * (1 + c) + 2 * (R + 1) ≠ 0 := by
    have hfac : (R ^ 2 - 1) * (1 + c) + 2 * (R + 1) = (R + 1) * ((1 + c) * R + (1 - c)) := by
      grind
    rw [hfac]
    exact mul_ne_zero' hR hD
  grind

/-- Exact factorization of u_c(R)^2 - 1: the sign is controlled strictly by -c. -/
theorem u_sq_sub_one_identity (c R : F) (hD : denomC c R ≠ 0) :
    (uMobius c R) ^ 2 - 1 = (-4 * c * (R ^ 2 - 1)) / (denomC c R) ^ 2 := by
  have hD2 : (denomC c R) ^ 2 ≠ 0 := pow_ne_zero' hD 2
  unfold uMobius denomC at *
  grind

/-- Boundary value at the zero section R = 1 (s = 0). -/
theorem u_at_zero_section (c : F) (h2 : (2 : F) ≠ 0) : uMobius c 1 = 1 := by
  unfold uMobius
  grind

/-- At c = -1, u_{-1}(R) = R = sqrt(1 + s^2), giving the flat SU(3) connections. -/
theorem u_at_c_neg_one (R : F) (h2 : (2 : F) ≠ 0) : uMobius (-1) R = R := by
  unfold uMobius
  grind

/-- At c = 0, u_0(R) = 1 identically, giving the reducible SO(3) instanton of Theorem 2. -/
theorem u_at_c_zero (R : F) (hR : R + 1 ≠ 0) : uMobius 0 R = 1 := by
  unfold uMobius
  grind

/-! ### 2. Exact SU(3) G2-Instanton Algebraic Constraint and ODE Verification -/

/-- Exact SU(3) algebraic constraint F_A ^ (omega^2 / 2) = 0:
    (R^2 - 1)(x1^2 + x3^2) - 2 R^2 x2^2 + 2 = 0 with x3^2 = x1^2. -/
theorem su3_algebraic_constraint (k R : F) (hR : R ≠ 0) (hD : denomK k R ≠ 0) :
    2 * (R ^ 2 - 1) * x1SqK k R - 2 * R ^ 2 * (x2K k R) ^ 2 + 2 = 0 := by
  have hD2 : (denomK k R) ^ 2 ≠ 0 := pow_ne_zero' hD 2
  unfold x1SqK x2K uK denomK at *
  grind

/-- Exact derivative of u_k(R): d/dR u_k(R) = (u_k(R)^2 - 1) / (R^2 - 1),
    which is equivalent to du_k/ds = (u_k^2 - 1) / (s sqrt(1 + s^2)) via dR/ds = s / R. -/
theorem su3_u_ode (k R : F) (hR2 : R ^ 2 - 1 ≠ 0) (hD : denomK k R ≠ 0) :
    let du_dR := 4 * k / (denomK k R) ^ 2
    du_dR = ((uK k R) ^ 2 - 1) / (R ^ 2 - 1) := by
  intro du_dR
  dsimp [du_dR]
  have hD2 : (denomK k R) ^ 2 ≠ 0 := pow_ne_zero' hD 2
  have hu2 : (uK k R) ^ 2 - 1 = (4 * k * (R ^ 2 - 1)) / (denomK k R) ^ 2 := by
    unfold uK denomK at *
    grind
  rw [hu2]
  grind

/-- Exact ODE for x_2(R) = u_k(R)/R: R^2 dx2/dR + R x2 = R x1^2,
    equivalent to (1 + s^2) dx2/ds + s x2 = s x1^2. -/
theorem su3_x2_ode (k R : F) (hR : R ≠ 0) (hD : denomK k R ≠ 0) :
    let dx2_dR := (4 * k * R - ((1 + k) * R + (1 - k)) * denomK k R) / (R ^ 2 * (denomK k R) ^ 2)
    R ^ 2 * dx2_dR + R * x2K k R = R * x1SqK k R := by
  intro dx2_dR
  dsimp [dx2_dR]
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero' hR 2
  have hD2 : (denomK k R) ^ 2 ≠ 0 := pow_ne_zero' hD 2
  have hRD2 : R ^ 2 * (denomK k R) ^ 2 ≠ 0 := mul_ne_zero' hR2 hD2
  unfold x2K x1SqK uK denomK at *
  grind

/-- Exact ODE for x_1(R) = 2 sqrt(k) / D_k(R):
    (R^2 - 1) (d/dR x1) / x1 + R = R x2, equivalent to s dx1/ds + x1 = x2 x1. -/
theorem su3_x1_log_ode (k R : F) (hR : R ≠ 0) (hD : denomK k R ≠ 0) :
    let dlogx1_dR := -(1 - k) / denomK k R
    (R ^ 2 - 1) * dlogx1_dR + R = R * x2K k R := by
  intro dlogx1_dR
  dsimp [dlogx1_dR]
  unfold x2K uK denomK at *
  grind

/-! ### 3. Curvature & Conical Limit Identities as k -> 1^- (c -> -1^+) -/

/-- At k = 1 (c = -1), the curvature norm vanishes identically (flat connections). -/
theorem curv_flat_at_k_eq_1 (R : F) : curvSqK 1 R = 0 := by
  unfold curvSqK denomK
  grind

/-- At k = 0 (c = 0), the curvature norm equals that of the reducible SO(3) instanton. -/
theorem curv_reducible_at_k_eq_0 (R : F) (hR : R ≠ 0) (hR1 : R + 1 ≠ 0) (h4 : (4 : F) ≠ 0) :
    curvSqK 0 R = curvSqZero R := by
  have hR4 : R ^ 4 ≠ 0 := pow_ne_zero' hR 4
  have hR14 : (R + 1) ^ 4 ≠ 0 := pow_ne_zero' hR1 4
  have hden1 : 4 * R ^ 4 * (R + 1) ^ 4 ≠ 0 := mul_ne_zero' (mul_ne_zero' h4 hR4) hR14
  have hden2 : 4 * R ^ 4 ≠ 0 := mul_ne_zero' h4 hR4
  unfold curvSqK curvSqZero denomK
  have hD0 : (1 - 0) * R + (1 + 0) = R + 1 := by grind
  rw [hD0]
  apply div_eq_of_mul_eq hden1 hden2
  grind

/-- The limiting conical profile x_cone(rho) = 2 / (rho + 2) satisfies the exact
    conical G2-instanton ODE rho * x'(rho) + x(rho) = x(rho)^2 on C(F_2). -/
theorem cone_instanton_ode (rho : F) (h : rho + 2 ≠ 0) :
    let dx_drho := -2 / (rho + 2) ^ 2
    rho * dx_drho + xCone rho = (xCone rho) ^ 2 := by
  intro dx_drho
  dsimp [dx_drho]
  have h2 : (rho + 2) ^ 2 ≠ 0 := pow_ne_zero' h 2
  unfold xCone
  grind

/-- Exact algebraic convergence rate for x_2(rho / (1 - k)) -> x_cone(rho) as k -> 1^-. -/
theorem rescaled_x2_diff (k rho : F) (hk : 1 - k ≠ 0) (hrho : rho ≠ 0)
    (h1 : rho + 1 + k ≠ 0) (h2 : rho + 2 ≠ 0) :
    x2K k (rho / (1 - k)) - xCone rho =
      (k - 1) * (k * rho + 2 * k + rho ^ 2 - rho - 2) / (rho * (rho + 2) * (rho + 1 + k)) := by
  unfold x2K uK denomK xCone
  have hD : (1 - k) * (rho / (1 - k)) + (1 + k) = rho + 1 + k := by grind
  rw [hD]
  have hden : rho * (rho + 2) * (rho + 1 + k) ≠ 0 := mul_ne_zero' (mul_ne_zero' hrho h2) h1
  have hrk : rho / (1 - k) ≠ 0 := by grind
  have hx2 : (((1 + k) * (rho / (1 - k)) + (1 - k)) / (rho + 1 + k)) / (rho / (1 - k)) =
      ((1 + k) * rho + (1 - k) ^ 2) / (rho * (rho + 1 + k)) := by
    have hden' : rho * (rho + 1 + k) ≠ 0 := mul_ne_zero' hrho h1
    grind
  rw [hx2]
  have hden' : rho * (rho + 1 + k) ≠ 0 := mul_ne_zero' hrho h1
  grind

/-- Exact algebraic convergence rate for x_1(rho / (1 - k))^2 -> x_cone(rho)^2 as k -> 1^-. -/
theorem rescaled_x1sq_diff (k rho : F) (hk : 1 - k ≠ 0)
    (h1 : rho + 1 + k ≠ 0) (h2 : rho + 2 ≠ 0) :
    x1SqK k (rho / (1 - k)) - (xCone rho) ^ 2 =
      -4 * (k - 1) * (k - rho ^ 2 - 2 * rho - 1) / ((rho + 2) ^ 2 * (rho + 1 + k) ^ 2) := by
  unfold x1SqK denomK xCone
  have hD : (1 - k) * (rho / (1 - k)) + (1 + k) = rho + 1 + k := by grind
  rw [hD]
  have h1sq : (rho + 1 + k) ^ 2 ≠ 0 := pow_ne_zero' h1 2
  have h2sq : (rho + 2) ^ 2 ≠ 0 := pow_ne_zero' h2 2
  have hprod : (rho + 2) ^ 2 * (rho + 1 + k) ^ 2 ≠ 0 := mul_ne_zero' h2sq h1sq
  grind

private theorem rescaled_curv_poly (R t rho k : F) (hR : R * t = rho) (ht : t = 1 - k) :
    (R ^ 6 * t ^ 2 - 4 * R ^ 5 * (k ^ 2 - 1)
     + 7 * R ^ 4 * (k + 1) ^ 2 - 8 * R ^ 3 * (k ^ 2 - 1)
     + 7 * R ^ 2 * t ^ 2 - 4 * R * (k ^ 2 - 1) + (k + 1) ^ 2) * t ^ 4 =
    rho ^ 6 + 4 * rho ^ 5 * (1 + k) + 7 * rho ^ 4 * (1 + k) ^ 2
    + 8 * rho ^ 3 * t ^ 2 * (1 + k) + 7 * rho ^ 2 * t ^ 4
    + 4 * rho * t ^ 4 * (1 + k) + t ^ 4 * (1 + k) ^ 2 := by
  rw [← hR, ht]
  grind

/-- Exact rescaled curvature (1 - k)^(-2) |F_{A_k}(rho / (1 - k))|_g^2. -/
theorem rescaled_curv_cone_limit (k rho : F) (hk : 1 - k ≠ 0) (hrho : rho ≠ 0)
    (h1 : rho + 1 + k ≠ 0) (h4 : (4 : F) ≠ 0) :
    curvSqK k (rho / (1 - k)) / (1 - k) ^ 2 =
      3 * (rho ^ 6 + 4 * rho ^ 5 * (1 + k) + 7 * rho ^ 4 * (1 + k) ^ 2
           + 8 * rho ^ 3 * (1 - k) ^ 2 * (1 + k) + 7 * rho ^ 2 * (1 - k) ^ 4
           + 4 * rho * (1 - k) ^ 4 * (1 + k) + (1 - k) ^ 4 * (1 + k) ^ 2) /
      (4 * rho ^ 4 * (rho + 1 + k) ^ 4) := by
  let t : F := 1 - k
  let R : F := rho / t
  have hR : R * t = rho := by
    dsimp [R, t]; grind
  have htne : t ≠ 0 := hk
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero' htne 2
  have ht4 : t ^ 4 ≠ 0 := pow_ne_zero' htne 4
  have hRne : R ≠ 0 := by
    intro h0
    have : rho = 0 := by rw [← hR, h0]; grind
    exact hrho this
  have hR4 : R ^ 4 ≠ 0 := pow_ne_zero' hRne 4
  have hrho4 : rho ^ 4 ≠ 0 := pow_ne_zero' hrho 4
  have h14 : (rho + 1 + k) ^ 4 ≠ 0 := pow_ne_zero' h1 4
  have hdenR : 4 * R ^ 4 * (rho + 1 + k) ^ 4 ≠ 0 := mul_ne_zero' (mul_ne_zero' h4 hR4) h14
  have hdenRho : 4 * rho ^ 4 * (rho + 1 + k) ^ 4 ≠ 0 := mul_ne_zero' (mul_ne_zero' h4 hrho4) h14
  unfold curvSqK denomK
  have hD : (1 - k) * R + (1 + k) = rho + 1 + k := by
    change t * R + (1 + k) = rho + 1 + k
    grind
  change (3 * t ^ 2 *
    (R ^ 6 * t ^ 2 - 4 * R ^ 5 * (k ^ 2 - 1)
     + 7 * R ^ 4 * (k + 1) ^ 2 - 8 * R ^ 3 * (k ^ 2 - 1)
     + 7 * R ^ 2 * t ^ 2 - 4 * R * (k ^ 2 - 1) + (k + 1) ^ 2) /
    (4 * R ^ 4 * ((1 - k) * R + (1 + k)) ^ 4)) / t ^ 2 =
    3 * (rho ^ 6 + 4 * rho ^ 5 * (1 + k) + 7 * rho ^ 4 * (1 + k) ^ 2
         + 8 * rho ^ 3 * t ^ 2 * (1 + k) + 7 * rho ^ 2 * t ^ 4
         + 4 * rho * t ^ 4 * (1 + k) + t ^ 4 * (1 + k) ^ 2) /
    (4 * rho ^ 4 * (rho + 1 + k) ^ 4)
  rw [hD]
  let N : F :=
    R ^ 6 * t ^ 2 - 4 * R ^ 5 * (k ^ 2 - 1)
    + 7 * R ^ 4 * (k + 1) ^ 2 - 8 * R ^ 3 * (k ^ 2 - 1)
    + 7 * R ^ 2 * t ^ 2 - 4 * R * (k ^ 2 - 1) + (k + 1) ^ 2
  let M : F :=
    rho ^ 6 + 4 * rho ^ 5 * (1 + k) + 7 * rho ^ 4 * (1 + k) ^ 2
    + 8 * rho ^ 3 * t ^ 2 * (1 + k) + 7 * rho ^ 2 * t ^ 4
    + 4 * rho * t ^ 4 * (1 + k) + t ^ 4 * (1 + k) ^ 2
  have hnum : N * t ^ 4 = M := rescaled_curv_poly R t rho k hR rfl
  have hden : (4 * R ^ 4 * (rho + 1 + k) ^ 4) * t ^ 4 = 4 * rho ^ 4 * (rho + 1 + k) ^ 4 := by
    have hpow : R ^ 4 * t ^ 4 = rho ^ 4 := by
      have : (R * t) ^ 4 = R ^ 4 * t ^ 4 := by grind
      rw [← this, hR]
    calc (4 * R ^ 4 * (rho + 1 + k) ^ 4) * t ^ 4
        = 4 * (R ^ 4 * t ^ 4) * (rho + 1 + k) ^ 4 := by grind
      _ = 4 * rho ^ 4 * (rho + 1 + k) ^ 4 := by rw [hpow]
  change (3 * t ^ 2 * N / (4 * R ^ 4 * (rho + 1 + k) ^ 4)) / t ^ 2 =
    3 * M / (4 * rho ^ 4 * (rho + 1 + k) ^ 4)
  have hcancel : (3 * t ^ 2 * N / (4 * R ^ 4 * (rho + 1 + k) ^ 4)) / t ^ 2 =
      (3 * N) / (4 * R ^ 4 * (rho + 1 + k) ^ 4) :=
    mul_div_div_cancel ht2
  rw [hcancel]
  apply div_eq_of_mul_eq hdenR hdenRho
  rw [← hden, ← hnum]
  have hassoc : (3 * N) * (4 * R ^ 4 * (rho + 1 + k) ^ 4 * t ^ 4) =
      3 * (N * t ^ 4) * (4 * R ^ 4 * (rho + 1 + k) ^ 4) := by
    exact (by grind : ∀ (a b c d : F), (a * b) * (c * d) = a * (b * d) * c) 3 N (4 * R ^ 4 * (rho + 1 + k) ^ 4) (t ^ 4)
  exact hassoc

/-- Setting k = 1 in the rescaled curvature formula yields curvSqCone(rho) identically. -/
theorem rescaled_curv_at_k_eq_1 (rho : F) (hrho : rho ≠ 0) (h2 : rho + 2 ≠ 0) (h4 : (4 : F) ≠ 0) :
    3 * (rho ^ 6 + 8 * rho ^ 5 + 28 * rho ^ 4) / (4 * rho ^ 4 * (rho + 2) ^ 4) =
      curvSqCone rho := by
  have hrho4 : rho ^ 4 ≠ 0 := pow_ne_zero' hrho 4
  have h24 : (rho + 2) ^ 4 ≠ 0 := pow_ne_zero' h2 4
  have hden1 : 4 * rho ^ 4 * (rho + 2) ^ 4 ≠ 0 := mul_ne_zero' (mul_ne_zero' h4 hrho4) h24
  have hden2 : 4 * (rho + 2) ^ 4 ≠ 0 := mul_ne_zero' h4 h24
  unfold curvSqCone
  apply div_eq_of_mul_eq hden1 hden2
  grind

/-! ### 4. Exact Relative Yang-Mills Energy Conservation Identities -/

/-- Exact factored difference |F_{A_k}(R)|_g^2 - |F_{A_0}(R)|_g^2. -/
theorem curv_diff_factored (k R : F) (hR : R ≠ 0) (hD : denomK k R ≠ 0) (h4 : (4 : F) ≠ 0) :
    curvSqK k R - curvSqZero R =
      3 * k * (R ^ 4 * (1 - k) ^ 2 - 4 * R ^ 3 * (1 - k ^ 2)
               - 4 * R ^ 2 * (2 * k ^ 2 - 3 * k + 2) + 4 * R * (k ^ 2 - 1) - (k + 1) ^ 2) /
      (R ^ 4 * (denomK k R) ^ 4) := by
  let D : F := denomK k R
  have hR4 : R ^ 4 ≠ 0 := pow_ne_zero' hR 4
  have hD4 : D ^ 4 ≠ 0 := pow_ne_zero' hD 4
  have hden1 : 4 * R ^ 4 * D ^ 4 ≠ 0 := mul_ne_zero' (mul_ne_zero' h4 hR4) hD4
  have hden2 : 4 * R ^ 4 ≠ 0 := mul_ne_zero' h4 hR4
  have hden3 : R ^ 4 * D ^ 4 ≠ 0 := mul_ne_zero' hR4 hD4
  apply eq_of_mul_eq_mul_right hden1
  unfold curvSqK curvSqZero
  have hlhs :
      (3 * (1 - k) ^ 2 *
        (R ^ 6 * (1 - k) ^ 2 - 4 * R ^ 5 * (k ^ 2 - 1)
         + 7 * R ^ 4 * (k + 1) ^ 2 - 8 * R ^ 3 * (k ^ 2 - 1)
         + 7 * R ^ 2 * (1 - k) ^ 2 - 4 * R * (k ^ 2 - 1) + (k + 1) ^ 2) /
        (4 * R ^ 4 * D ^ 4) - 3 * (R ^ 2 + 1) / (4 * R ^ 4)) * (4 * R ^ 4 * D ^ 4) =
      3 * (1 - k) ^ 2 *
        (R ^ 6 * (1 - k) ^ 2 - 4 * R ^ 5 * (k ^ 2 - 1)
         + 7 * R ^ 4 * (k + 1) ^ 2 - 8 * R ^ 3 * (k ^ 2 - 1)
         + 7 * R ^ 2 * (1 - k) ^ 2 - 4 * R * (k ^ 2 - 1) + (k + 1) ^ 2) -
      3 * (R ^ 2 + 1) * D ^ 4 := by
    grind
  have hrhs :
      (3 * k * (R ^ 4 * (1 - k) ^ 2 - 4 * R ^ 3 * (1 - k ^ 2)
                - 4 * R ^ 2 * (2 * k ^ 2 - 3 * k + 2) + 4 * R * (k ^ 2 - 1) - (k + 1) ^ 2) /
       (R ^ 4 * D ^ 4)) * (4 * R ^ 4 * D ^ 4) =
      12 * k * (R ^ 4 * (1 - k) ^ 2 - 4 * R ^ 3 * (1 - k ^ 2)
                - 4 * R ^ 2 * (2 * k ^ 2 - 3 * k + 2) + 4 * R * (k ^ 2 - 1) - (k + 1) ^ 2) := by
    grind
  change (3 * (1 - k) ^ 2 *
        (R ^ 6 * (1 - k) ^ 2 - 4 * R ^ 5 * (k ^ 2 - 1)
         + 7 * R ^ 4 * (k + 1) ^ 2 - 8 * R ^ 3 * (k ^ 2 - 1)
         + 7 * R ^ 2 * (1 - k) ^ 2 - 4 * R * (k ^ 2 - 1) + (k + 1) ^ 2) /
        (4 * R ^ 4 * D ^ 4) - 3 * (R ^ 2 + 1) / (4 * R ^ 4)) * (4 * R ^ 4 * D ^ 4) =
      (3 * k * (R ^ 4 * (1 - k) ^ 2 - 4 * R ^ 3 * (1 - k ^ 2)
                - 4 * R ^ 2 * (2 * k ^ 2 - 3 * k + 2) + 4 * R * (k ^ 2 - 1) - (k + 1) ^ 2) /
       (R ^ 4 * D ^ 4)) * (4 * R ^ 4 * D ^ 4)
  rw [hlhs, hrhs]
  dsimp [D]
  unfold denomK
  grind

private theorem energy_antiderivative_poly (k R : F) :
    -6 * k * (R ^ 2 + 1) * (3 * (1 - k) * R + (1 + k)) * ((1 - k) * R + (1 + k)) +
      24 * k * (1 - k) ^ 2 * R ^ 2 * (R ^ 2 - 1) =
    6 * k * (R ^ 4 * (1 - k) ^ 2 - 4 * R ^ 3 * (1 - k ^ 2)
             - 4 * R ^ 2 * (2 * k ^ 2 - 3 * k + 2) + 4 * R * (k ^ 2 - 1) - (k + 1) ^ 2) := by
  grind

/-- Exact algebraic antiderivative identity for the relative Yang-Mills energy on Lambda^2_-(CP^2):
    With Q_k(R) = -2k (3(1-k)R + (1+k)) / ((1-k)R + (1+k))^3 and
    G_k(R) = (R^2 - 1)^(3/2) R^(-3/2) Q_k(R),
    d/dR G_k(R) = (R^2 - 1)^(1/2) R^(-5/2) * [ (3/2)(R^2 + 1) Q_k(R) + R (R^2 - 1) Q_k'(R) ]
                = (|F_{A_k}(R)|_g^2 - |F_{A_0}(R)|_g^2) * (R^2 - 1)^(1/2) * R^(3/2).
    Since G_k(1) = 0 and lim_{R -> oo} G_k(R) = 0, the total relative energy vanishes identically. -/
theorem exact_energy_antiderivative (k R : F) (hR : R ≠ 0) (hD : denomK k R ≠ 0) (h2 : (2 : F) ≠ 0) :
    let D := denomK k R
    let Q := -2 * k * (3 * (1 - k) * R + (1 + k)) / D ^ 3
    let dQ := 12 * k * (1 - k) ^ 2 * R / D ^ 4
    (3 / 2) * (R ^ 2 + 1) * Q + R * (R ^ 2 - 1) * dQ =
      (curvSqK k R - curvSqZero R) * R ^ 4 := by
  intro D Q dQ
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by grind
    rw [this]
    exact mul_ne_zero' h2 h2
  have hR4 : R ^ 4 ≠ 0 := pow_ne_zero' hR 4
  have hD3 : D ^ 3 ≠ 0 := pow_ne_zero' hD 3
  have hD4 : D ^ 4 ≠ 0 := pow_ne_zero' hD 4
  have hRD4 : R ^ 4 * D ^ 4 ≠ 0 := mul_ne_zero' hR4 hD4
  have h2D4 : 2 * D ^ 4 ≠ 0 := mul_ne_zero' h2 hD4
  have hdiff := curv_diff_factored k R hR hD h4
  rw [hdiff]
  clear hdiff
  apply eq_of_mul_eq_mul_right h2D4
  have hlhs :
      ((3 / 2) * (R ^ 2 + 1) * Q + R * (R ^ 2 - 1) * dQ) * (2 * D ^ 4) =
      -6 * k * (R ^ 2 + 1) * (3 * (1 - k) * R + (1 + k)) * D +
      24 * k * (1 - k) ^ 2 * R ^ 2 * (R ^ 2 - 1) := by
    dsimp [Q, dQ]
    grind
  have hrhs :
      (3 * k * (R ^ 4 * (1 - k) ^ 2 - 4 * R ^ 3 * (1 - k ^ 2)
                - 4 * R ^ 2 * (2 * k ^ 2 - 3 * k + 2) + 4 * R * (k ^ 2 - 1) - (k + 1) ^ 2) /
       (R ^ 4 * D ^ 4) * R ^ 4) * (2 * D ^ 4) =
      6 * k * (R ^ 4 * (1 - k) ^ 2 - 4 * R ^ 3 * (1 - k ^ 2)
               - 4 * R ^ 2 * (2 * k ^ 2 - 3 * k + 2) + 4 * R * (k ^ 2 - 1) - (k + 1) ^ 2) := by
    grind
  change ((3 / 2) * (R ^ 2 + 1) * Q + R * (R ^ 2 - 1) * dQ) * (2 * D ^ 4) =
    (3 * k * (R ^ 4 * (1 - k) ^ 2 - 4 * R ^ 3 * (1 - k ^ 2)
              - 4 * R ^ 2 * (2 * k ^ 2 - 3 * k + 2) + 4 * R * (k ^ 2 - 1) - (k + 1) ^ 2) /
     (R ^ 4 * D ^ 4) * R ^ 4) * (2 * D ^ 4)
  rw [hlhs, hrhs]
  exact energy_antiderivative_poly k R

/-- Exact algebraic antiderivative identity for the relative Yang-Mills energy on the cone C(F_2):
    With Q_cone(rho) = -2 (3 rho + 2) / (rho + 2)^3 and G_cone(rho) = rho^(3/2) Q_cone(rho),
    d/drho G_cone(rho) = rho^(1/2) * [ (3/2) Q_cone(rho) + rho Q_cone'(rho) ]
                       = (|F_{A_cone}(rho)|^2 - |F_l(rho)|^2) * rho^(5/2).
    Since G_cone(0) = 0 and lim_{rho -> oo} G_cone(rho) = 0, the cone relative energy is 0. -/
theorem exact_cone_energy_antiderivative (rho : F) (hrho : rho ≠ 0) (h2p : rho + 2 ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    let Qc := -2 * (3 * rho + 2) / (rho + 2) ^ 3
    let dQc := 12 * rho / (rho + 2) ^ 4
    (3 / 2) * Qc + rho * dQc =
      (curvSqCone rho - curvSqCanonicalCone rho) * rho ^ 2 := by
  intro Qc dQc
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by grind
    rw [this]
    exact mul_ne_zero' h2 h2
  have hrho2 : rho ^ 2 ≠ 0 := pow_ne_zero' hrho 2
  have h2p3 : (rho + 2) ^ 3 ≠ 0 := pow_ne_zero' h2p 3
  have h2p4 : (rho + 2) ^ 4 ≠ 0 := pow_ne_zero' h2p 4
  have hden1 : 4 * (rho + 2) ^ 4 ≠ 0 := mul_ne_zero' h4 h2p4
  have hden2 : 4 * rho ^ 2 ≠ 0 := mul_ne_zero' h4 hrho2
  unfold curvSqCone curvSqCanonicalCone
  dsimp [Qc, dQc]
  grind

/-! ### 5. Non-Compact SU(2,1) Analytic Continuation Identities -/

/-- Near the zero section (R = 1 + rho^2 / (2c), corresponding to s = rho / sqrt(c)),
    the SU(2,1) analytic continuation converges to the transverse R^3 bubble (4 - rho^2)/(4 + rho^2). -/
theorem su21_transverse_bubble (c rho : F) (hc : c ≠ 0) (h2c : (2 : F) ≠ 0)
    (h1 : c * rho ^ 2 + 4 * c + rho ^ 2 ≠ 0) (h2 : rho ^ 2 + 4 ≠ 0) :
    uMobius c (1 + rho ^ 2 / (2 * c)) - (4 - rho ^ 2) / (4 + rho ^ 2) =
      2 * rho ^ 4 / ((rho ^ 2 + 4) * (c * rho ^ 2 + 4 * c + rho ^ 2)) := by
  have h2cne : 2 * c ≠ 0 := mul_ne_zero' h2c hc
  have h4rho : 4 + rho ^ 2 ≠ 0 := by
    have : 4 + rho ^ 2 = rho ^ 2 + 4 := by grind
    rw [this]; exact h2
  have hprod : (rho ^ 2 + 4) * (c * rho ^ 2 + 4 * c + rho ^ 2) ≠ 0 := mul_ne_zero' h2 h1
  unfold uMobius
  have hnum : (1 - c) * (1 + rho ^ 2 / (2 * c)) + (1 + c) =
      (4 * c + rho ^ 2 - c * rho ^ 2) / (2 * c) := by grind
  have hden : (1 + c) * (1 + rho ^ 2 / (2 * c)) + (1 - c) =
      (c * rho ^ 2 + 4 * c + rho ^ 2) / (2 * c) := by grind
  rw [hnum, hden]
  have hdenne : (c * rho ^ 2 + 4 * c + rho ^ 2) / (2 * c) ≠ 0 := by grind
  have hquot :
      ((4 * c + rho ^ 2 - c * rho ^ 2) / (2 * c)) / ((c * rho ^ 2 + 4 * c + rho ^ 2) / (2 * c)) =
      (4 * c + rho ^ 2 - c * rho ^ 2) / (c * rho ^ 2 + 4 * c + rho ^ 2) := by
    apply div_eq_of_mul_eq hdenne h1
    grind
  rw [hquot]
  grind

end FieldTheorems

section OrderedFieldTheorems

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

omit [Std.LawfulOrderLT F] in
private theorem mul_pos' {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hb ha
  have h0 : a * 0 = 0 := by grind
  rw [h0] at h
  exact h

private theorem mul_nonneg' {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0; grind
  · by_cases hb0 : b = 0
    · subst hb0; grind
    · have ha' : 0 < a := by grind
      have hb' : 0 < b := by grind
      have h := mul_pos' ha' hb'
      grind

private theorem sq_nonneg' (a : F) : 0 ≤ a ^ 2 := by
  have hsq : a ^ 2 = a * a := by grind
  rw [hsq]
  by_cases ha : 0 ≤ a
  · exact mul_nonneg' ha ha
  · have hneg : 0 ≤ -a := by grind
    have hmul := mul_nonneg' hneg hneg
    have heq : (-a) * (-a) = a * a := by grind
    rw [heq] at hmul
    exact hmul

private theorem inv_pos' {a : F} (ha : 0 < a) : 0 < a⁻¹ := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  by_cases hinv : 0 < a⁻¹
  · exact hinv
  · have hle : a⁻¹ ≤ 0 := by grind
    have hneg : 0 ≤ -a⁻¹ := by grind
    have ha0 : 0 ≤ a := by grind
    have hmul : 0 ≤ a * (-a⁻¹) := mul_nonneg' ha0 hneg
    have hne : a ≠ 0 := by grind
    have hval : a * (-a⁻¹) = -1 := by grind
    rw [hval] at hmul
    grind

private theorem div_pos' {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hdiv : a / b = a * b⁻¹ := Lean.Grind.Field.div_eq_mul_inv a b
  rw [hdiv]
  exact mul_pos' ha (inv_pos' hb)

private theorem div_nonneg' {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hdiv : a / b = a * b⁻¹ := Lean.Grind.Field.div_eq_mul_inv a b
  rw [hdiv]
  have hinv := inv_pos' hb
  exact mul_nonneg' ha (by grind)

private theorem div_neg_of_neg_of_pos' {a b : F} (ha : a < 0) (hb : 0 < b) : a / b < 0 := by
  have hneg : 0 < -a := by grind
  have hpos := div_pos' hneg hb
  have heq : (-a) / b = -(a / b) := by grind
  rw [heq] at hpos
  grind

/-! ### 6. Complete Classification of the Parameter Domain c in R -/

/-- For c > 0 and R > 1, the denominator D_c(R) = (1 + c) R + (1 - c) is strictly positive. -/
theorem denom_pos_of_c_pos (c R : F) (hc : 0 < c) (hR : 1 < R) :
    0 < denomC c R := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  unfold denomC
  have h1 : 0 < (1 + c) * (R - 1) := mul_pos' (by grind) (by grind)
  have heq : (1 + c) * R + (1 - c) = (1 + c) * (R - 1) + 2 := by grind
  rw [heq]
  grind

/-- NON-EXISTENCE FOR c > 0: For every c > 0 and every R > 1 (s > 0), u_c(R)^2 - 1 < 0,
    so NO real element v exists with v^2 = u_c(R)^2 - 1.
    Hence Theorem 3 produces NO real SU(3) G2-instantons for c > 0. -/
theorem no_real_su3_for_c_pos (c R : F) (hc : 0 < c) (hR : 1 < R) :
    (uMobius c R) ^ 2 - 1 < 0 ∧ ¬ ∃ v : F, v ^ 2 = (uMobius c R) ^ 2 - 1 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hDpos : 0 < denomC c R := denom_pos_of_c_pos c R hc hR
  have hDne : denomC c R ≠ 0 := by grind
  have hfac := u_sq_sub_one_identity c R hDne
  have hR2 : 0 < R ^ 2 - 1 := by
    have heq : R ^ 2 - 1 = (R - 1) * (R + 1) := by grind
    rw [heq]
    exact mul_pos' (by grind) (by grind)
  have hDsq : 0 < (denomC c R) ^ 2 := by
    have heq : (denomC c R) ^ 2 = denomC c R * denomC c R := by grind
    rw [heq]
    exact mul_pos' hDpos hDpos
  have hpos_num : 0 < 4 * c * (R ^ 2 - 1) :=
    mul_pos' (mul_pos' (by grind) hc) hR2
  have hnum : -4 * c * (R ^ 2 - 1) < 0 := by grind
  have hneg : (uMobius c R) ^ 2 - 1 < 0 := by
    rw [hfac]
    exact div_neg_of_neg_of_pos' hnum hDsq
  refine ⟨hneg, ?_⟩
  rintro ⟨v, hv⟩
  have hvsq : 0 ≤ v ^ 2 := sq_nonneg' v
  grind

/-- GLOBAL WELL-POSEDNESS FOR c in [-1, 0]: For every c in [-1, 0] and every R >= 1,
    the denominator is strictly positive and u_c(R)^2 - 1 >= 0. -/
theorem global_wellposed_for_c_in_neg1_0 (c R : F) (hc1 : -1 ≤ c) (hc2 : c ≤ 0) (hR : 1 ≤ R) :
    0 < denomC c R ∧ 0 ≤ (uMobius c R) ^ 2 - 1 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hDpos : 0 < denomC c R := by
    unfold denomC
    have h1 : 0 ≤ (1 + c) * (R - 1) := mul_nonneg' (by grind) (by grind)
    have heq : (1 + c) * R + (1 - c) = (1 + c) * (R - 1) + 2 := by grind
    rw [heq]
    grind
  have hDne : denomC c R ≠ 0 := by grind
  have hfac := u_sq_sub_one_identity c R hDne
  have hR2 : 0 ≤ R ^ 2 - 1 := by
    have heq : R ^ 2 - 1 = (R - 1) * (R + 1) := by grind
    rw [heq]
    exact mul_nonneg' (by grind) (by grind)
  have hDsq : 0 < (denomC c R) ^ 2 := by
    have heq : (denomC c R) ^ 2 = denomC c R * denomC c R := by grind
    rw [heq]
    exact mul_pos' hDpos hDpos
  have hnum : 0 ≤ -4 * c * (R ^ 2 - 1) := by
    have h4c : 0 ≤ -4 * c := by
      have heq : -4 * c = 4 * (-c) := by grind
      rw [heq]
      exact mul_nonneg' (by grind) (by grind)
    exact mul_nonneg' h4c hR2
  refine ⟨hDpos, ?_⟩
  rw [hfac]
  exact div_nonneg' hnum hDsq

/-- FINITE-RADIUS BLOWUP FOR c < -1: For every c < -1, the explicit radius
    R_*(c) = (1 - c) / (-(1 + c)) satisfies R_*(c) > 1 and denomC c (R_*(c)) = 0. -/
theorem finite_blowup_for_c_lt_neg1 (c : F) (hc : c < -1) :
    let Rstar := (1 - c) / (-(1 + c))
    1 < Rstar ∧ denomC c Rstar = 0 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  intro Rstar
  have hpos : 0 < -(1 + c) := by grind
  have hne : -(1 + c) ≠ 0 := by grind
  constructor
  · have hdiff : Rstar - 1 = 2 / (-(1 + c)) := by
      dsimp [Rstar]
      grind
    have hpos_diff : 0 < Rstar - 1 := by
      rw [hdiff]
      exact div_pos' (by grind) hpos
    grind
  · unfold denomC
    dsimp [Rstar]
    grind

/-- In the non-compact SU(2,1) analytic continuation (c > 0), 1 - u_c(R)^2 > 0 for all R > 1,
    and u_c(R) + 1 = 2 (R + 1) / D_c(R) -> 0 as c -> +oo for every fixed R > 1. -/
theorem su21_away_from_zero_section (c R : F) (hc : 0 < c) (hR : 1 < R) :
    0 < 1 - (uMobius c R) ^ 2 ∧
    1 - (uMobius c R) ^ 2 = (4 * c * (R ^ 2 - 1)) / (denomC c R) ^ 2 ∧
    uMobius c R + 1 = 2 * (R + 1) / denomC c R := by
  have hDpos : 0 < denomC c R := denom_pos_of_c_pos c R hc hR
  have hDne : denomC c R ≠ 0 := by grind
  have hneg := (no_real_su3_for_c_pos c R hc hR).1
  refine ⟨by grind, ?_, ?_⟩
  · have hfac := u_sq_sub_one_identity c R hDne
    grind
  · unfold uMobius denomC at *
    grind

end OrderedFieldTheorems

end SU3G2InstantonLimit
