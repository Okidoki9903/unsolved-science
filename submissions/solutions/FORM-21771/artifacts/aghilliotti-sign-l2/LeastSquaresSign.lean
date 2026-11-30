import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic

open Set MeasureTheory Polynomial
open scoped BigOperators

noncomputable section
namespace LeastSquaresSign

structure Quartic where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ

def Quartic.eval (q : Quartic) (x : ℝ) : ℝ :=
  q.c0 + q.c1*x + q.c2*x^2 + q.c3*x^3 + q.c4*x^4

def Quartic.even (q : Quartic) (x : ℝ) : ℝ := q.c0+q.c2*x^2+q.c4*x^4
def Quartic.odd (q : Quartic) (x : ℝ) : ℝ := q.c1*x+q.c3*x^3

/-- All quartics have the evaluation form supplied by the two products. -/
theorem Quartic.two_multiplications (p : Quartic) (x : ℝ) :
    let u := x*x
    let v := u*(p.c3*x+p.c4*u)
    p.eval x = p.c0+p.c1*x+p.c2*u+v := by
  dsimp [Quartic.eval]
  ring

def Quartic.polynomial (p : Quartic) : ℝ[X] :=
  C p.c0 + C p.c1 * X + C p.c2 * X^2 + C p.c3 * X^3 + C p.c4 * X^4

theorem Quartic.polynomial_eval (q : Quartic) (x : ℝ) :
    Polynomial.eval x q.polynomial = q.eval x := by
  simp [Quartic.polynomial, Quartic.eval]

def affine (ab : ℝ × ℝ) : ℝ[X] := C ab.1 + C ab.2 * X

theorem affine_degree (ab : ℝ × ℝ) : (affine ab).natDegree ≤ 1 := by
  unfold affine
  rw [natDegree_C_add]
  exact (natDegree_C_mul_le _ _).trans_eq natDegree_X

structure TwoCircuit where
  firstLeft : ℝ × ℝ
  firstRight : ℝ × ℝ
  secondLeft : ℝ × ℝ
  secondRight : ℝ × ℝ
  output : ℝ × ℝ
  secondLeftFirst : ℝ
  secondRightFirst : ℝ
  outputFirst : ℝ
  outputSecond : ℝ

def TwoCircuit.toPolynomial (g : TwoCircuit) : ℝ[X] :=
  let u := affine g.firstLeft * affine g.firstRight
  let v := (affine g.secondLeft + C g.secondLeftFirst*u) *
    (affine g.secondRight + C g.secondRightFirst*u)
  affine g.output + C g.outputFirst*u + C g.outputSecond*v

theorem TwoCircuit.degree_bound (g : TwoCircuit) : g.toPolynomial.natDegree ≤ 4 := by
  let u := affine g.firstLeft * affine g.firstRight
  have hu : u.natDegree ≤ 2 := by
    apply natDegree_mul_le.trans
    have h₁ := affine_degree g.firstLeft
    have h₂ := affine_degree g.firstRight
    omega
  have hcomb (a : ℝ × ℝ) (c : ℝ) : (affine a + C c*u).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le ((affine_degree a).trans (by decide))
      ((natDegree_C_mul_le c u).trans hu)
  have hv : ((affine g.secondLeft + C g.secondLeftFirst*u) *
      (affine g.secondRight + C g.secondRightFirst*u)).natDegree ≤ 4 := by
    apply natDegree_mul_le.trans
    have h₁ := hcomb g.secondLeft g.secondLeftFirst
    have h₂ := hcomb g.secondRight g.secondRightFirst
    omega
  exact natDegree_add_le_of_degree_le
    ((hcomb g.output g.outputFirst).trans (by decide)) ((natDegree_C_mul_le _ _).trans hv)

theorem TwoCircuit.quartic_representation (g : TwoCircuit) :
    ∃ q : Quartic, g.toPolynomial = q.polynomial := by
  let p := g.toPolynomial
  refine ⟨⟨p.coeff 0,p.coeff 1,p.coeff 2,p.coeff 3,p.coeff 4⟩, ?_⟩
  change p = _
  have hp : p.natDegree < 5 := Nat.lt_succ_of_le g.degree_bound
  have he := p.as_sum_range_C_mul_X_pow' hp
  simpa [Quartic.polynomial, Finset.sum_range_succ] using he

theorem Quartic.circuit_representation (q : Quartic) :
    ∃ g : TwoCircuit, g.toPolynomial = q.polynomial := by
  refine ⟨⟨(0,1),(0,1),(0,0),(0,q.c3),(q.c0,q.c1),1,q.c4,q.c2,1⟩, ?_⟩
  simp [TwoCircuit.toPolynomial, Quartic.polynomial, affine]
  ring

theorem two_gate_class (p : ℝ[X]) :
    (∃ g : TwoCircuit, g.toPolynomial = p) ↔ ∃ q : Quartic, q.polynomial = p := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨q,h⟩ := g.quartic_representation
    exact ⟨q,h.symm⟩
  · rintro ⟨q,rfl⟩
    exact q.circuit_representation

def target (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

def area (f : ℝ → ℝ) : ℝ := ∫ x in (1/2 : ℝ)..1, f x

theorem area_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    area (fun x => f x + g x) = area f + area g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem area_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    area (fun x => f x - g x) = area f - area g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem area_mul (c : ℝ) (f : ℝ → ℝ) : area (fun x => c * f x) = c * area f :=
  intervalIntegral.integral_const_mul c f

theorem area_of_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ area f :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) hf

def ContFit : Quartic := ⟨0,8325/4088,0,-165/146,0⟩
def GridFit : Quartic := ⟨0,1006/477,0,-544/477,0⟩

def err (a b x : ℝ) : ℝ := a*x+b*x^3-1
def errCont (x : ℝ) : ℝ := err (8325/4088) (-165/146) x
def errGrid (x : ℝ) : ℝ := err (1006/477) (-544/477) x

def pairedError (q : Quartic) (x : ℝ) : ℝ :=
  (q.eval x-1)^2 + (q.eval (-x)+1)^2

def contCost (q : Quartic) : ℝ := area (pairedError q)

theorem written_continuous_cost (q : Quartic) :
    contCost q = (∫ x in (1/2 : ℝ)..1, (q.eval x-1)^2) +
      ∫ x in (-1 : ℝ)..(-(1/2)), (q.eval x+1)^2 := by
  unfold contCost pairedError area
  rw [intervalIntegral.integral_add ((by
    unfold Quartic.eval
    fun_prop : Continuous (fun x => (q.eval x-1)^2)).intervalIntegrable _ _) ((by
    unfold Quartic.eval
    fun_prop : Continuous (fun x => (q.eval (-x)+1)^2)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_comp_neg (fun x => (q.eval x+1)^2)]

theorem cont_moment_one : area (fun x => errCont x * x) = 0 := by
  have h : (fun x => errCont x * x) =
      (fun x => (8325/4088 : ℝ)*x^2 + (-165/146 : ℝ)*x^4 - x^1) := by
    funext x
    unfold errCont err
    ring
  rw [h, area_sub (by fun_prop) (by fun_prop), area_add (by fun_prop) (by fun_prop),
    area_mul, area_mul]
  norm_num [area, integral_pow]

theorem cont_moment_three : area (fun x => errCont x * x^3) = 0 := by
  have h : (fun x => errCont x * x^3) =
      (fun x => (8325/4088 : ℝ)*x^4 + (-165/146 : ℝ)*x^6 - x^3) := by
    funext x
    unfold errCont err
    ring
  rw [h, area_sub (by fun_prop) (by fun_prop), area_add (by fun_prop) (by fun_prop),
    area_mul, area_mul]
  norm_num [area, integral_pow]

theorem paired_expansion (q : Quartic) (a b x : ℝ) :
    pairedError q x =
      pairedError ⟨0,a,0,b,0⟩ x +
      2*((q.even x)^2 + (((q.c1-a)*x+(q.c3-b)*x^3))^2) +
      4*(err a b x * ((q.c1-a)*x+(q.c3-b)*x^3)) := by
  unfold pairedError Quartic.eval Quartic.even err
  ring

theorem cont_least_squares (q : Quartic) : contCost ContFit ≤ contCost q := by
  let a : ℝ := 8325/4088
  let b : ℝ := -165/146
  let pos := fun x => 2*((q.even x)^2+((q.c1-a)*x+(q.c3-b)*x^3)^2)
  let cross := fun x => errCont x * ((q.c1-a)*x+(q.c3-b)*x^3)
  have hp : Continuous pos := by
    unfold pos Quartic.even
    fun_prop
  have hc : Continuous cross := by
    unfold cross errCont err
    fun_prop
  have hq : Continuous (pairedError ContFit) := by
    unfold pairedError Quartic.eval
    fun_prop
  have hcross : area cross = 0 := by
    have he : cross = fun x =>
        (q.c1-a)*(errCont x*x) + (q.c3-b)*(errCont x*x^3) := by
      funext x
      dsimp [cross]
      ring
    rw [he, area_add (by unfold errCont err; fun_prop) (by unfold errCont err; fun_prop),
      area_mul, area_mul, cont_moment_one, cont_moment_three]
    ring
  have hpos : 0 ≤ area pos := area_of_nonneg (fun x => by unfold pos; positivity)
  have hEq : pairedError q = fun x => pairedError ContFit x + pos x + 4*cross x := by
    funext x
    exact paired_expansion q a b x
  unfold contCost
  have hqpos : Continuous (fun x => pairedError ContFit x + pos x) := hq.add hp
  have hcmul : Continuous (fun x => 4*cross x) := continuous_const.mul hc
  rw [hEq, area_add hqpos hcmul, area_add hq hp,
    area_mul 4 cross, hcross, mul_zero, add_zero]
  linarith

def positiveGrid : Fin 3 → ℝ := ![1/2,3/4,1]
def sampledNode (negative : Bool) (i : Fin 3) : ℝ :=
  if negative then -positiveGrid i else positiveGrid i
def gridCost (q : Quartic) : ℝ := ∑ i, pairedError q (positiveGrid i)

theorem grid_points_positive (i : Fin 3) : 0 < positiveGrid i := by
  fin_cases i <;> norm_num [positiveGrid]

theorem written_sampled_cost (q : Quartic) :
    gridCost q = ∑ i : Fin 3, ∑ negative : Bool,
      (q.eval (sampledNode negative i)-target (sampledNode negative i))^2 := by
  unfold gridCost
  apply Finset.sum_congr rfl
  intro i _
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
  have h := grid_points_positive i
  simp [pairedError, sampledNode, target, h.le, not_le.mpr (neg_neg_of_pos h), sub_neg_eq_add]

theorem grid_moment_one :
    ∑ i, errGrid (positiveGrid i) * positiveGrid i = 0 := by
  norm_num [Fin.sum_univ_three, positiveGrid, errGrid, err]

theorem grid_moment_three :
    ∑ i, errGrid (positiveGrid i) * (positiveGrid i)^3 = 0 := by
  norm_num [Fin.sum_univ_three, positiveGrid, errGrid, err]

theorem grid_least_squares (q : Quartic) : gridCost GridFit ≤ gridCost q := by
  let a : ℝ := 1006/477
  let b : ℝ := -544/477
  let pos := fun x => 2*((q.even x)^2+((q.c1-a)*x+(q.c3-b)*x^3)^2)
  let cross := fun x => errGrid x * ((q.c1-a)*x+(q.c3-b)*x^3)
  have hcross : ∑ i, cross (positiveGrid i) = 0 := by
    have he : ∀ x, cross x =
        (q.c1-a)*(errGrid x*x) + (q.c3-b)*(errGrid x*x^3) := by
      intro x
      dsimp [cross]
      ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, grid_moment_one,
      grid_moment_three, mul_zero, add_zero]
  have hpos : 0 ≤ ∑ i, pos (positiveGrid i) :=
    Finset.sum_nonneg fun _ _ => by unfold pos; positivity
  have hEq : ∀ x, pairedError q x = pairedError GridFit x + pos x + 4*cross x :=
    paired_expansion q a b
  simp only [gridCost, hEq, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  linarith

theorem endpoint_lower (a b x : ℝ) (hb : b ≤ 0) (ha : 0 < a+7/4*b)
    (hx : (1/2:ℝ) ≤ x) (hy : x ≤ 1) :
    err a b (1/2) ≤ err a b x ∧ (err a b x = err a b (1/2) ↔ x = 1/2) := by
  have hxx : x^2+x/2+1/4 ≤ (7/4:ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ x+1 by linarith)]
  have hp : 0 < a+b*(x^2+x/2+1/4) := by
    linarith [mul_le_mul_of_nonpos_left hxx hb]
  have he : err a b x - err a b (1/2) = (x-1/2)*(a+b*(x^2+x/2+1/4)) := by
    unfold err
    ring
  have hn := mul_nonneg (sub_nonneg.mpr hx) hp.le
  constructor
  · linarith
  · constructor
    · intro h
      by_contra hh
      have hs : 0 < x-1/2 := sub_pos.mpr (lt_of_le_of_ne hx (Ne.symm hh))
      linarith [mul_pos hs hp]
    · intro h
      simp [h]

theorem positive_cont_max {x : ℝ} (hx : (1/2:ℝ) ≤ x) (hy : x ≤ 1) :
    |errCont x| ≤ (503/4088:ℝ) ∧ (|errCont x| = (503/4088:ℝ) ↔ x = 1/2) := by
  have hlow := endpoint_lower (8325/4088) (-165/146) x (by norm_num) (by norm_num) hx hy
  change errCont (1/2) ≤ errCont x ∧ (errCont x = errCont (1/2) ↔ x=1/2) at hlow
  have hl : errCont (1/2) = -(503/4088:ℝ) := by norm_num [errCont, err]
  have ht : errCont x = (2711/32704:ℝ) + (2115/16352)*(x-1) -
      (165/146)*(x-3/4)^2*(x+3/2) := by unfold errCont err; ring
  have hup : errCont x < (503/4088:ℝ) := by
    have h := mul_nonneg (show (0:ℝ) ≤ (165/146)*(x-3/4)^2 by positivity)
      (show 0 ≤ x+3/2 by linarith)
    linarith
  constructor
  · exact abs_le.mpr ⟨hl ▸ hlow.1,hup.le⟩
  · constructor
    · intro he
      by_cases hs : 0 ≤ errCont x
      · rw [abs_of_nonneg hs] at he
        linarith
      · rw [abs_of_neg (lt_of_not_ge hs)] at he
        exact hlow.2.mp (by linarith)
    · intro he
      rw [he, hl, abs_neg, abs_of_nonneg (by norm_num)]

theorem cont_reflected_max {x : ℝ} (hx : (1/2:ℝ) ≤ |x|) (hy : |x| ≤ 1) :
    |ContFit.eval x - target x| ≤ (503/4088:ℝ) ∧
      (|ContFit.eval x - target x| = (503/4088:ℝ) ↔ |x| = 1/2) := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hx hy ⊢
    simpa [ContFit, Quartic.eval, target, h, errCont, err] using positive_cont_max hx hy
  · rw [abs_of_neg (lt_of_not_ge h)] at hx hy ⊢
    have he : ContFit.eval x - target x = -errCont (-x) := by
      simp [ContFit, Quartic.eval, target, h, errCont, err]
      ring
    rw [he, abs_neg]
    exact positive_cont_max hx hy

theorem positive_grid_max (i : Fin 3) :
    |errGrid (positiveGrid i)| ≤ (16/159:ℝ) ∧
      (|errGrid (positiveGrid i)| = (16/159:ℝ) ↔ i = 1) := by
  fin_cases i <;> norm_num [positiveGrid, errGrid, err, abs_of_nonneg, abs_of_neg]

theorem sampled_node_max (negative : Bool) (i : Fin 3) :
    |GridFit.eval (sampledNode negative i) - target (sampledNode negative i)| ≤ (16/159:ℝ) ∧
      (|GridFit.eval (sampledNode negative i) - target (sampledNode negative i)| =
        (16/159:ℝ) ↔ i = 1) := by
  have hi := grid_points_positive i
  cases negative
  · simpa [sampledNode, GridFit, Quartic.eval, target, hi.le, errGrid, err] using positive_grid_max i
  · have he : GridFit.eval (-positiveGrid i) - target (-positiveGrid i) = -errGrid (positiveGrid i) := by
      simp [GridFit, Quartic.eval, target, not_le.mpr (neg_neg_of_pos hi), errGrid, err]
      ring
    simpa [sampledNode, he, abs_neg] using positive_grid_max i

def gridPeak : ℝ := Real.sqrt (503/816)

theorem grid_peak_interval : gridPeak ∈ Icc (1/2:ℝ) 1 := by
  have hs : gridPeak^2 = (503/816:ℝ) := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ gridPeak := Real.sqrt_nonneg _
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 1/2+gridPeak by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 1+gridPeak by linarith)]

theorem grid_peak_difference (x : ℝ) :
    errGrid gridPeak - errGrid x = (544/477:ℝ)*(x-gridPeak)^2*(x+2*gridPeak) := by
  have hs : gridPeak^2 = (503/816:ℝ) := Real.sq_sqrt (by norm_num)
  have h : (1006/477:ℝ) = 3*(544/477)*gridPeak^2 := by rw [hs]; norm_num
  unfold errGrid err
  rw [h]
  ring

theorem positive_grid_ambient_max {x : ℝ} (hx : (1/2:ℝ) ≤ x) (hy : x ≤ 1) :
    |errGrid x| ≤ errGrid gridPeak ∧
      (|errGrid x| = errGrid gridPeak ↔ x = gridPeak) := by
  have hlow := (endpoint_lower (1006/477) (-544/477) x (by norm_num) (by norm_num) hx hy).1
  have heval : errGrid (1/2) = -(14/159:ℝ) := by norm_num [errGrid, err]
  have hpos (y : ℝ) (hy' : (1/2:ℝ) ≤ y) : 0 < y+2*gridPeak := by
    linarith [grid_peak_interval.1]
  have hbound (y : ℝ) (hy' : (1/2:ℝ) ≤ y) : errGrid y ≤ errGrid gridPeak := by
    have h := grid_peak_difference y
    have hh := mul_nonneg (show (0:ℝ) ≤ 544/477*(y-gridPeak)^2 by positivity) (hpos y hy').le
    linarith
  have hthree : errGrid (3/4) = (16/159:ℝ) := by norm_num [errGrid, err]
  have hmax := hbound (3/4) (by norm_num)
  rw [hthree] at hmax
  change errGrid (1/2) ≤ errGrid x at hlow
  rw [heval] at hlow
  have hnegative : -errGrid gridPeak < errGrid x := by linarith
  constructor
  · exact abs_le.mpr ⟨hnegative.le,hbound x hx⟩
  · constructor
    · intro h
      by_cases hs : 0 ≤ errGrid x
      · rw [abs_of_nonneg hs] at h
        by_contra hn
        have hh := mul_pos (mul_pos (by norm_num : (0:ℝ) < 544/477)
          (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))) (hpos x hx)
        linarith [grid_peak_difference x]
      · rw [abs_of_neg (lt_of_not_ge hs)] at h
        linarith
    · intro he
      rw [he, abs_of_nonneg (by linarith)]

theorem grid_ambient_max {x : ℝ} (hx : (1/2:ℝ) ≤ |x|) (hy : |x| ≤ 1) :
    |GridFit.eval x - target x| ≤ errGrid gridPeak ∧
      (|GridFit.eval x - target x| = errGrid gridPeak ↔ |x| = gridPeak) := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hx hy ⊢
    simpa [GridFit, Quartic.eval, target, h, errGrid, err] using positive_grid_ambient_max hx hy
  · rw [abs_of_neg (lt_of_not_ge h)] at hx hy ⊢
    have he : GridFit.eval x - target x = -errGrid (-x) := by
      simp [GridFit, Quartic.eval, target, h, errGrid, err]
      ring
    rw [he, abs_neg]
    exact positive_grid_ambient_max hx hy

/-- The continuous least-squares minimizer has exactly the two opposite
endpoints of magnitude 1/2 as absolute-residual maximizers. -/
theorem continuous_counterexample :
    (∀ q : Quartic, contCost ContFit ≤ contCost q) ∧
    ∀ x : ℝ, (1/2:ℝ) ≤ |x| → |x| ≤ 1 →
      |ContFit.eval x-target x| ≤ (503/4088:ℝ) ∧
      (|ContFit.eval x-target x| = (503/4088:ℝ) ↔ |x| = 1/2) :=
  ⟨cont_least_squares, fun _ h₁ h₂ => cont_reflected_max h₁ h₂⟩

/-- The sampled least-squares minimizer has only two absolute-residual
maximizers both on the sampled grid and on the ambient approximation set. -/
theorem sampled_counterexample :
    (∀ q : Quartic, gridCost GridFit ≤ gridCost q) ∧
    (∀ (negative : Bool) (i : Fin 3),
      |GridFit.eval (sampledNode negative i) - target (sampledNode negative i)| ≤ (16/159:ℝ) ∧
      (|GridFit.eval (sampledNode negative i) - target (sampledNode negative i)| =
        (16/159:ℝ) ↔ i = 1)) ∧
    ∀ x : ℝ, (1/2:ℝ) ≤ |x| → |x| ≤ 1 →
      |GridFit.eval x-target x| ≤ errGrid gridPeak ∧
      (|GridFit.eval x-target x| = errGrid gridPeak ↔ |x| = gridPeak) :=
  ⟨grid_least_squares, sampled_node_max, fun _ h₁ h₂ => grid_ambient_max h₁ h₂⟩

end LeastSquaresSign
