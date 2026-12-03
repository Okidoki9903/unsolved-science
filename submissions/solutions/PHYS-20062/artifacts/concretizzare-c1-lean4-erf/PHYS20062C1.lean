import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exact C1 obstruction for a single PH segment with a rotation-minimizing ERF. -/

namespace PHYS20062

open Polynomial
open scoped Interval Matrix

private abbrev Poly := Polynomial ℝ

/-- The cubic with these four Bernstein coefficients, in the power basis. -/
private noncomputable def cubic (p q r s : ℝ) : Poly :=
  C p + C (3 * (q - p)) * X + C (3 * (p - 2 * q + r)) * X ^ 2 +
    C (s - p + 3 * q - 3 * r) * X ^ 3

private theorem cubic_bernstein (p q r s : ℝ) :
    cubic p q r s = C p * (1 - X) ^ 3 + C q * (3 * X * (1 - X) ^ 2) +
      C r * (3 * X ^ 2 * (1 - X)) + C s * X ^ 3 := by
  simp only [cubic, map_add, map_sub, map_mul, map_ofNat]
  ring

private theorem cubic_form (f : Poly) (degree : f.natDegree ≤ 3) :
    ∃ p q r s, f = cubic p q r s := by
  let a := f.coeff 0
  let b := f.coeff 1
  let c := f.coeff 2
  let d := f.coeff 3
  refine ⟨a, a + b / 3, a + 2 * b / 3 + c / 3, a + b + c + d, ?_⟩
  have he : f = C a + C b * X + C c * X ^ 2 + C d * X ^ 3 := by
    calc
      f = ∑ n ∈ Finset.range 4, C (f.coeff n) * X ^ n :=
        f.as_sum_range_C_mul_X_pow' (by omega)
      _ = _ := by simp [Finset.sum_range_succ, a, b, c, d]
  have hb : 3 * (a + b / 3 - a) = b := by ring
  have hc : 3 * (a - 2 * (a + b / 3) + (a + 2 * b / 3 + c / 3)) = c := by ring
  have hd : a + b + c + d - a + 3 * (a + b / 3) - 3 * (a + 2 * b / 3 + c / 3) = d := by ring
  rw [he, cubic, hb, hc, hd]

@[simp] private theorem cubic_eval_zero (p q r s : ℝ) : (cubic p q r s).eval 0 = p := by
  simp [cubic]

@[simp] private theorem cubic_eval_one (p q r s : ℝ) : (cubic p q r s).eval 1 = s := by
  simp [cubic]
  ring

private theorem cubic_derivative (p q r s : ℝ) :
    (cubic p q r s).derivative = C (3 * (q - p)) + C (6 * (p - 2 * q + r)) * X +
      C (3 * (s - p + 3 * q - 3 * r)) * X ^ 2 := by
  simp [cubic, derivative_mul, derivative_pow, map_mul, map_ofNat]
  ring

@[simp] private theorem cubic_deriv_zero (p q r s : ℝ) :
    (cubic p q r s).derivative.eval 0 = 3 * (q - p) := by
  simp [cubic_derivative]

@[simp] private theorem cubic_deriv_one (p q r s : ℝ) :
    (cubic p q r s).derivative.eval 1 = 3 * (s - r) := by
  simp [cubic_derivative]
  ring

private theorem cubic_second (p q r s : ℝ) :
    (cubic p q r s).derivative.derivative = C (6 * (p - 2 * q + r)) +
      C (6 * (s - p + 3 * q - 3 * r)) * X := by
  simp [cubic_derivative, derivative_mul, derivative_pow, map_mul, map_ofNat]
  ring

@[simp] private theorem cubic_second_zero (p q r s : ℝ) :
    (cubic p q r s).derivative.derivative.eval 0 = 6 * (p - 2 * q + r) := by
  simp [cubic_second]

@[simp] private theorem cubic_second_one (p q r s : ℝ) :
    (cubic p q r s).derivative.derivative.eval 1 = 6 * (q - 2 * r + s) := by
  simp [cubic_second]
  ring

/-- The i component of the Hamilton product A* A'. -/
noncomputable def spin (a b c d : Polynomial ℝ) : Polynomial ℝ :=
  a * b.derivative - b * a.derivative - c * d.derivative + d * c.derivative

private theorem spin_derivative (a b c d : Poly) :
    (spin a b c d).derivative = a * b.derivative.derivative - b * a.derivative.derivative -
      c * d.derivative.derivative + d * c.derivative.derivative := by
  simp only [spin, derivative_add, derivative_sub, derivative_mul]
  ring

private theorem inner_components (s r a₁ a₂ b₁ b₂ u x v y : ℝ) (hs : s ≠ 0) (hr : r ≠ 0)
    (h : spin (cubic s a₁ a₂ 0) (cubic 0 b₁ b₂ r) (cubic 0 u x 0) (cubic 0 v y 0) = 0) :
    a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 0 := by
  have h0 := congrArg (fun p : Poly => p.eval 0) h
  have h1 := congrArg (fun p : Poly => p.eval 1) h
  have hd0 := congrArg (fun p : Poly => p.derivative.eval 0) h
  have hd1 := congrArg (fun p : Poly => p.derivative.eval 1) h
  change (spin _ _ _ _).eval 0 = _ at h0
  change (spin _ _ _ _).eval 1 = _ at h1
  change (spin _ _ _ _).derivative.eval 0 = _ at hd0
  change (spin _ _ _ _).derivative.eval 1 = _ at hd1
  simp only [spin, eval_add, eval_sub, eval_mul, eval_zero, cubic_eval_zero, cubic_eval_one,
    cubic_deriv_zero, cubic_deriv_one] at h0 h1
  simp only [spin_derivative, derivative_zero, eval_add, eval_sub, eval_mul, eval_zero,
    cubic_eval_zero, cubic_eval_one, cubic_second_zero, cubic_second_one] at hd0 hd1
  have hb₁ : b₁ = 0 := (mul_eq_zero.mp (show s * b₁ = 0 by linarith)).resolve_left hs
  have ha₂ : a₂ = 0 := (mul_eq_zero.mp (show r * a₂ = 0 by linarith)).resolve_left hr
  rw [hb₁] at hd0
  rw [ha₂] at hd1
  have hb₂ : b₂ = 0 := (mul_eq_zero.mp (show s * b₂ = 0 by linarith)).resolve_left hs
  have ha₁ : a₁ = 0 := (mul_eq_zero.mp (show r * a₁ = 0 by linarith)).resolve_left hr
  exact ⟨ha₁, ha₂, hb₁, hb₂⟩

private theorem inner_wedge (s r u v x y : ℝ)
    (h : spin (cubic s 0 0 0) (cubic 0 0 0 r) (cubic 0 u x 0) (cubic 0 v y 0) = 0) :
    3 * (u * y - v * x) - s * r = 0 := by
  have hh := congrArg (fun p : Poly => p.eval (1/2)) h
  change (spin _ _ _ _).eval (1/2) = _ at hh
  simp only [spin, cubic_derivative] at hh
  simp only [cubic, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_zero] at hh
  linear_combination - (16 / 3 : ℝ) * hh

/-- The polynomial certificate on the reduced C1 equations. -/
private theorem reduced_impossible (s r u v x y : ℝ) (hs : s ≠ 0) (hr : r ≠ 0)
    (h : 3 * (u * y - v * x) - s * r = 0)
    (p : 5 * s * u - 2 * r * v + 2 * s * x - 5 * r * y = 0)
    (q : 2 * r * u + 5 * s * v + 5 * r * x + 2 * s * y = 0)
    (e : 10 * (s ^ 2 + r ^ 2) - 6 * (u ^ 2 + v ^ 2 + x ^ 2 + y ^ 2) -
      9 * (u * x + v * y) + 70 = 0) : False := by
  have hz : (s * r) * (105 + 13 * (s ^ 2 + r ^ 2)) = 0 := by
    linear_combination (3 / 2 : ℝ) * s * r * e + 2 * (s ^ 2 + r ^ 2) * h -
      (3 / 10 : ℝ) * (-4 * r * u + 5 * s * v + 6 * s * y) * p +
      (3 / 10 : ℝ) * (4 * r * v + 5 * s * u + 6 * s * x) * q
  have hpos : 0 < 105 + 13 * (s ^ 2 + r ^ 2) := by positivity
  exact (mul_ne_zero (mul_ne_zero hs hr) (ne_of_gt hpos)) hz

/-- The non-normalized tangent numerator A i A* in real coordinates. -/
noncomputable def hodograph (a b c d : Polynomial ℝ) :
    Polynomial ℝ × Polynomial ℝ × Polynomial ℝ :=
  (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (a * d + b * c), 2 * (b * d - a * c))

private noncomputable def area (p : Poly) : ℝ := ∫ t in (0 : ℝ)..1, p.eval t

private theorem area_add (p q : Poly) : area (p + q) = area p + area q := by
  simp only [area, eval_add]
  exact intervalIntegral.integral_add (p.continuous.intervalIntegrable 0 1) (q.continuous.intervalIntegrable 0 1)

private theorem area_sub (p q : Poly) : area (p - q) = area p - area q := by
  simp only [area, eval_sub]
  exact intervalIntegral.integral_sub (p.continuous.intervalIntegrable 0 1) (q.continuous.intervalIntegrable 0 1)

private theorem area_const_mul (a : ℝ) (p : Poly) : area (C a * p) = a * area p := by
  simp only [area, eval_mul, eval_C, intervalIntegral.integral_const_mul]

private theorem area_term (a : ℝ) (n : ℕ) : area (C a * X ^ n) = a / (↑n + 1) := by
  rw [area_const_mul]
  simp [area, integral_pow, div_eq_mul_inv]

private noncomputable def w0 : Poly := (1-X)^3
private noncomputable def w1 : Poly := 3*X*(1-X)^2
private noncomputable def w2 : Poly := 3*X^2*(1-X)
private noncomputable def w3 : Poly := X^3

private theorem cubic_weights (p q r s : ℝ) :
    cubic p q r s = C p * w0 + C q * w1 + C r * w2 + C s * w3 :=
  cubic_bernstein p q r s

private theorem area_w00 : area (w0 * w0) = 1/7 := by
  have h : w0 * w0 = C (1) * X ^ 0 + C (-6) * X ^ 1 + C (15) * X ^ 2 + C (-20) * X ^ 3 + C (15) * X ^ 4 + C (-6) * X ^ 5 + C (1) * X ^ 6 := by
    simp only [w0, map_neg, map_ofNat, map_one]
    ring
  rw [h]
  simp only [area_add, area_term]
  norm_num

private theorem area_w01 : area (w0 * w1) = 1/14 := by
  have h : w0 * w1 = C (3) * X ^ 1 + C (-15) * X ^ 2 + C (30) * X ^ 3 + C (-30) * X ^ 4 + C (15) * X ^ 5 + C (-3) * X ^ 6 := by
    simp only [w0, w1, map_neg, map_ofNat]
    ring
  rw [h]
  simp only [area_add, area_term]
  norm_num

private theorem area_w02 : area (w0 * w2) = 1/35 := by
  have h : w0 * w2 = C (3) * X ^ 2 + C (-12) * X ^ 3 + C (18) * X ^ 4 + C (-12) * X ^ 5 + C (3) * X ^ 6 := by
    simp only [w0, w2, map_neg, map_ofNat]
    ring
  rw [h]
  simp only [area_add, area_term]
  norm_num

private theorem area_w11 : area (w1 * w1) = 3/35 := by
  have h : w1 * w1 = C (9) * X ^ 2 + C (-36) * X ^ 3 + C (54) * X ^ 4 + C (-36) * X ^ 5 + C (9) * X ^ 6 := by
    simp only [w1, map_neg, map_ofNat]
    ring
  rw [h]
  simp only [area_add, area_term]
  norm_num

private theorem area_w12 : area (w1 * w2) = 9/140 := by
  have h : w1 * w2 = C (9) * X ^ 3 + C (-27) * X ^ 4 + C (27) * X ^ 5 + C (-9) * X ^ 6 := by
    simp only [w1, w2, map_neg, map_ofNat]
    ring
  rw [h]
  simp only [area_add, area_term]
  norm_num

private theorem area_w22 : area (w2 * w2) = 3/35 := by
  have h : w2 * w2 = C (9) * X ^ 4 + C (-18) * X ^ 5 + C (9) * X ^ 6 := by
    simp only [w2, map_neg, map_ofNat]
    ring
  rw [h]
  simp only [area_add, area_term]
  norm_num

private theorem area_w31 : area (w3 * w1) = 1/35 := by
  have h : w3 * w1 = C (3) * X ^ 4 + C (-6) * X ^ 5 + C (3) * X ^ 6 := by
    simp only [w3, w1, map_neg, map_ofNat]
    ring
  rw [h]
  simp only [area_add, area_term]
  norm_num

private theorem area_w32 : area (w3 * w2) = 1/14 := by
  have h : w3 * w2 = C (3) * X ^ 5 + C (-3) * X ^ 6 := by
    simp only [w3, w2, map_neg, map_ofNat]
    ring
  rw [h]
  simp only [area_add, area_term]
  norm_num

private theorem area_w33 : area (w3 * w3) = 1/7 := by
  have h : w3 * w3 = C (1) * X ^ 6 := by
    simp only [w3, map_one]
    ring
  rw [h, area_term]
  norm_num

/-- Coordinatewise integral of the hodograph on the unit interval. -/
noncomputable def displacement (a b c d : Polynomial ℝ) : ℝ × ℝ × ℝ :=
  let velocity := hodograph a b c d
  (area velocity.1, area velocity.2.1, area velocity.2.2)

private theorem displacement_eq (s r u v x y : ℝ) :
    displacement (cubic s 0 0 0) (cubic 0 0 0 r) (cubic 0 u x 0) (cubic 0 v y 0) =
      ((10 * (s ^ 2 + r ^ 2) - 6 * (u ^ 2 + v ^ 2 + x ^ 2 + y ^ 2) -
          9 * (u * x + v * y)) / 70,
       (2 * r * u + 5 * s * v + 5 * r * x + 2 * s * y) / 35,
       -(5 * s * u - 2 * r * v + 2 * s * x - 5 * r * y) / 35) := by
  let a := cubic s 0 0 0
  let b := cubic 0 0 0 r
  let c := cubic 0 u x 0
  let d := cubic 0 v y 0
  have hX : a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 = C (s ^ 2) * (w0 * w0) + C (r ^ 2) * (w3 * w3) -
      C (u ^ 2 + v ^ 2) * (w1 * w1) - C (x ^ 2 + y ^ 2) * (w2 * w2) -
      C (2 * (u * x + v * y)) * (w1 * w2) := by
    simp [a, b, c, d, cubic_weights, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hY : 2 * (a * d + b * c) = C (2 * s * v) * (w0 * w1) + C (2 * s * y) * (w0 * w2) +
      C (2 * r * u) * (w3 * w1) + C (2 * r * x) * (w3 * w2) := by
    simp [a, b, c, d, cubic_weights, map_mul, map_ofNat]
    ring
  have hZ : 2 * (b * d - a * c) = C (2 * r * v) * (w3 * w1) + C (2 * r * y) * (w3 * w2) -
      C (2 * s * u) * (w0 * w1) - C (2 * s * x) * (w0 * w2) := by
    simp [a, b, c, d, cubic_weights, map_mul, map_ofNat]
    ring
  change (area (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2), area (2 * (a * d + b * c)),
    area (2 * (b * d - a * c))) = _
  rw [hX, hY, hZ]
  simp only [area_add, area_sub, area_const_mul, area_w00, area_w01, area_w02, area_w11,
    area_w12, area_w22, area_w31, area_w32, area_w33, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

/-- The squared quaternion norm, hence the parametric speed of the PH curve. -/
noncomputable def speed (a b c d : ℝ) : ℝ := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

/-- The Euler–Rodrigues frame as a matrix with columns A e A*/|A|² for e=i,j,k. -/
noncomputable def eulerRodrigues (a b c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (speed a b c d)⁻¹ •
    !![a^2+b^2-c^2-d^2, 2*(b*c-a*d), 2*(b*d+a*c);
       2*(b*c+a*d), a^2-b^2+c^2-d^2, 2*(c*d-a*b);
       2*(b*d-a*c), 2*(c*d+a*b), a^2-b^2-c^2+d^2]

private theorem er_diagonal₀ (a b c d : ℝ) :
    eulerRodrigues a b c d 0 0 = (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / speed a b c d := by
  simp [eulerRodrigues, div_eq_mul_inv, mul_comm]

private theorem er_diagonal₁ (a b c d : ℝ) :
    eulerRodrigues a b c d 1 1 = (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / speed a b c d := by
  simp [eulerRodrigues, div_eq_mul_inv, mul_comm]

private theorem lift_tangent (a b c d : ℝ) (hs : 0 < speed a b c d)
    (h : eulerRodrigues a b c d 0 0 = 1) : c = 0 ∧ d = 0 := by
  rw [er_diagonal₀, div_eq_iff (ne_of_gt hs), one_mul] at h
  dsimp [speed] at h
  constructor
  · by_contra hc
    nlinarith [sq_pos_of_ne_zero hc, sq_nonneg d]
  · by_contra hd
    nlinarith [sq_nonneg c, sq_pos_of_ne_zero hd]

private theorem lift_initial (a b c d : ℝ) (hs : 0 < speed a b c d)
    (h : eulerRodrigues a b c d = 1) : a ≠ 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨hc, hd⟩ := lift_tangent a b c d hs (by rw [h]; simp)
  have h₁ : eulerRodrigues a b c d 1 1 = 1 := by rw [h]; simp
  rw [er_diagonal₁, div_eq_iff (ne_of_gt hs), one_mul] at h₁
  have hb : b = 0 := by
    dsimp [speed] at h₁
    by_contra hb
    nlinarith [sq_pos_of_ne_zero hb, sq_nonneg d]
  have ha : a ≠ 0 := by
    intro ha
    simp [speed, ha, hb, hc, hd] at hs
  exact ⟨ha, hb, hc, hd⟩

private theorem lift_final (a b c d : ℝ) (hs : 0 < speed a b c d)
    (h : eulerRodrigues a b c d = Matrix.diagonal ![1, -1, -1]) :
    a = 0 ∧ b ≠ 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨hc, hd⟩ := lift_tangent a b c d hs (by rw [h]; simp)
  have h₁ : eulerRodrigues a b c d 1 1 = -1 := by rw [h]; simp
  rw [er_diagonal₁, div_eq_iff (ne_of_gt hs), neg_one_mul] at h₁
  have ha : a = 0 := by
    dsimp [speed] at h₁
    by_contra ha
    nlinarith [sq_pos_of_ne_zero ha, sq_nonneg c]
  have hb : b ≠ 0 := by
    intro hb
    simp [speed, ha, hb, hc, hd] at hs
  exact ⟨ha, hb, hc, hd⟩

/-- C1: no regular cubic quaternion generator interpolates the prescribed two frames
and displacement (-1,0,0) with an Euler–Rodrigues frame of zero tangential spin. -/
theorem c1_no_interpolant (a b c d : Polynomial ℝ)
    (ha : a.natDegree ≤ 3) (hb : b.natDegree ≤ 3)
    (hc : c.natDegree ≤ 3) (hd : d.natDegree ≤ 3)
    (regular : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < speed (a.eval t) (b.eval t) (c.eval t) (d.eval t))
    (initial : eulerRodrigues (a.eval 0) (b.eval 0) (c.eval 0) (d.eval 0) = 1)
    (final : eulerRodrigues (a.eval 1) (b.eval 1) (c.eval 1) (d.eval 1) =
      Matrix.diagonal ![1, -1, -1])
    (rotationMinimizing : ∀ t ∈ Set.Icc (0 : ℝ) 1, (spin a b c d).eval t = 0)
    (displaced : displacement a b c d = (-1, 0, 0)) : False := by
  have spinZero : spin a b c d = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).mono
    intro t ht
    exact rotationMinimizing t ht
  obtain ⟨s,a₁,a₂,a₃,rfl⟩ := cubic_form a ha
  obtain ⟨b₀,b₁,b₂,r,rfl⟩ := cubic_form b hb
  obtain ⟨c₀,u,x,c₃,rfl⟩ := cubic_form c hc
  obtain ⟨d₀,v,y,d₃,rfl⟩ := cubic_form d hd
  have reg₀ := regular 0 (by norm_num)
  have reg₁ := regular 1 (by norm_num)
  simp only [cubic_eval_zero, cubic_eval_one] at initial final reg₀ reg₁
  obtain ⟨hs,rfl,rfl,rfl⟩ := lift_initial s b₀ c₀ d₀ reg₀ initial
  obtain ⟨rfl,hr,rfl,rfl⟩ := lift_final a₃ r c₃ d₃ reg₁ final
  obtain ⟨rfl,rfl,rfl,rfl⟩ := inner_components s r a₁ a₂ b₁ b₂ u x v y hs hr spinZero
  have h := inner_wedge s r u v x y spinZero
  rw [displacement_eq] at displaced
  simp only [Prod.mk.injEq] at displaced
  obtain ⟨ex,ey,ez⟩ := displaced
  exact reduced_impossible s r u v x y hs hr h (by linarith) (by linarith) (by linarith)

end PHYS20062
