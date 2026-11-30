/-
ARXP-30076, Problem 3.17 (a) and (b) of arXiv:2607.07851v1 ("Symplectic Schur-Horn problem for
within-DOF uncertainties"):

  Fix the symplectic spectrum nu_1 >= ... >= nu_n > 0 and let Sigma range over the Sp(2n,R)-orbit
  of D = diag(nu_1,nu_1,...,nu_n,nu_n), u_j(Sigma) = sqrt(det Sigma_jj).
  (a) Is min_j u_j >= nu_n on the whole orbit?
  (b) In the equipartitioned case nu_j = nu for all j, is u_j >= nu for every j?

Answer: yes to both, and the bound is attained.  Part (c) of the problem (describing the whole
attainable set by majorization-type inequalities) is NOT addressed here.

Formalization.  Coordinates are indexed by (j, k) in Fin n x Fin 2 (k = 0 is q_j, k = 1 is p_j),
Omega = J (+) ... (+) J with J = [[0,1],[-1,0]], and S is symplectic iff S Omega S^T = Omega.  The
orbit of D is {S D S^T : S symplectic} (a point Sigma with S' Sigma S'^T = D has Sigma = S D S^T
for S = S'^{-1}, symplectic).  `PosDef` is the paper's Sigma > 0 (automatic here, kept as a
hypothesis).  Main results: `det_blk_ge` (det Sigma_jj >= nu_n^2), `u_ge_nu_min` (a),
`u_ge_nu_equipartitioned` (b), `sharp` (u_j = nu_j at Sigma = D).
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt

open Matrix

namespace PerDOF

/-- Coordinates are indexed by `(j, k)`, `j` the degree of freedom, `k = 0` for `q_j`, `k = 1`
for `p_j`.  `Om n` is the standard symplectic form `Ω = J ⊕ ⋯ ⊕ J`, `J = [[0,1],[-1,0]]`. -/
def Om (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun i k => if i.1 = k.1 then
    (if i.2 = 0 ∧ k.2 = 1 then 1 else if i.2 = 1 ∧ k.2 = 0 then -1 else 0) else 0

/-- `D = diag(ν₁, ν₁, …, νₙ, νₙ)`. -/
def Dm {n : ℕ} (ν : Fin n → ℝ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun i k => if i = k then ν i.1 else 0

/-- `S ∈ Sp(2n, ℝ)`:  `S Ω Sᵀ = Ω`. -/
def IsSymp {n : ℕ} (S : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) : Prop :=
  S * Om n * Sᵀ = Om n

/-- The within-DOF `2 × 2` block `Σ_jj`. -/
def blk {n : ℕ} (Sg : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (j : Fin n) :
    Matrix (Fin 2) (Fin 2) ℝ := fun a b => Sg (j, a) (j, b)


theorem bil {n : ℕ} (S M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (x y : Fin n × Fin 2 → ℝ) :
    x ⬝ᵥ (S * M * Sᵀ) *ᵥ y = (Sᵀ *ᵥ x) ⬝ᵥ M *ᵥ (Sᵀ *ᵥ y) := by
  simp [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

theorem bil2 {n : ℕ} (S : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (hS : IsSymp S)
    (x y : Fin n × Fin 2 → ℝ) :
    (Sᵀ *ᵥ x) ⬝ᵥ Om n *ᵥ (Sᵀ *ᵥ y) = x ⬝ᵥ Om n *ᵥ y := by
  have := bil S (Om n) x y
  rw [hS] at this
  exact this.symm

theorem formDm {n : ℕ} (ν : Fin n → ℝ) (a : Fin n × Fin 2 → ℝ) :
    a ⬝ᵥ Dm ν *ᵥ a = ∑ j, ν j * (a (j, 0) ^ 2 + a (j, 1) ^ 2) := by
  simp [dotProduct, Matrix.mulVec, Dm, Fintype.sum_prod_type, Fin.sum_univ_two]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem formOm {n : ℕ} (a b : Fin n × Fin 2 → ℝ) :
    a ⬝ᵥ Om n *ᵥ b = ∑ j, (a (j, 0) * b (j, 1) - a (j, 1) * b (j, 0)) := by
  simp [dotProduct, Matrix.mulVec, Om, Fintype.sum_prod_type, Fin.sum_univ_two,
    sub_eq_add_neg, Finset.sum_add_distrib]


/-- Key quadratic-form inequality: if `m ≤ ν_j` for all `j`, then
`x·Σx + y·Σy - 2m x·Ωy ≥ 0` for `Σ = S D Sᵀ`. -/
theorem key {n : ℕ} (ν : Fin n → ℝ) (m : ℝ) (hm : 0 ≤ m) (hν : ∀ j, m ≤ ν j)
    (S : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (hS : IsSymp S)
    (x y : Fin n × Fin 2 → ℝ) :
    0 ≤ x ⬝ᵥ (S * Dm ν * Sᵀ) *ᵥ x + y ⬝ᵥ (S * Dm ν * Sᵀ) *ᵥ y - 2 * m * (x ⬝ᵥ Om n *ᵥ y) := by
  rw [bil, bil, ← bil2 S hS x y, formDm, formDm, formOm, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ => ?_
  have h := hν j
  set a0 := (Sᵀ *ᵥ x) (j, 0)
  set a1 := (Sᵀ *ᵥ x) (j, 1)
  set b0 := (Sᵀ *ᵥ y) (j, 0)
  set b1 := (Sᵀ *ᵥ y) (j, 1)
  nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg (add_nonneg (sq_nonneg a0) (sq_nonneg a1))
    (add_nonneg (sq_nonneg b0) (sq_nonneg b1))), mul_nonneg hm (sq_nonneg (a0 - b1)),
    mul_nonneg hm (sq_nonneg (a1 + b0))]

theorem quad2 {n : ℕ} (Sg : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (P Q : Fin n × Fin 2)
    (u v u' v' : ℝ) :
    (u • Pi.single P (1:ℝ) + v • Pi.single Q (1:ℝ)) ⬝ᵥ Sg *ᵥ (u' • Pi.single P (1:ℝ) + v' • Pi.single Q (1:ℝ))
      = u * u' * Sg P P + u * v' * Sg P Q + v * u' * Sg Q P + v * v' * Sg Q Q := by
  simp [dotProduct_add, add_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, Matrix.mulVec_single, single_dotProduct]
  ring


/-- (a): no degree of freedom can be squeezed below the smallest symplectic eigenvalue.
Here `ν` is the symplectic spectrum in decreasing order (so `ν (Fin.last n)` is the smallest),
`Sg = S D Sᵀ` with `S` symplectic is the generic point of the `Sp(2n,ℝ)`-orbit with that
spectrum, and `blk Sg j` is the within-DOF block `Σ_jj`. -/
theorem det_blk_ge {n : ℕ} (ν : Fin (n + 1) → ℝ) (hanti : Antitone ν) (hpos : ∀ j, 0 < ν j)
    (S : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℝ) (hS : IsSymp S)
    (Sg : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℝ) (hSg : Sg = S * Dm ν * Sᵀ)
    (hpd : Sg.PosDef) (j : Fin (n + 1)) :
    ν (Fin.last n) ^ 2 ≤ (blk Sg j).det := by
  set m := ν (Fin.last n) with hmdef
  have hm : 0 < m := hpos _
  have hν : ∀ i, m ≤ ν i := fun i => hanti (Fin.le_last i)
  set P : Fin (n + 1) × Fin 2 := (j, 0) with hP
  set Q : Fin (n + 1) × Fin 2 := (j, 1) with hQ
  have hsym : Sg Q P = Sg P Q := by
    have := hpd.isHermitian.apply P Q
    simpa using this
  have hc : 0 < Sg Q Q := hpd.diag_pos
  set a := Sg P P with ha
  set b := Sg P Q with hb
  set c := Sg Q Q with hcdef
  have hk := key ν m hm.le hν S hS
    ((Sg Q Q) • Pi.single P (1:ℝ) + (-(Sg P Q)) • Pi.single Q (1:ℝ))
    ((0:ℝ) • Pi.single P (1:ℝ) + m • Pi.single Q (1:ℝ))
  rw [← hSg, quad2, quad2, quad2 (Om (n + 1))] at hk
  have hO1 : Om (n + 1) P Q = 1 := by simp [Om, hP, hQ]
  have hO2 : Om (n + 1) Q Q = 0 := by simp [Om, hQ]
  have hO3 : Om (n + 1) P P = 0 := by simp [Om, hP]
  have hO4 : Om (n + 1) Q P = -1 := by simp [Om, hP, hQ]
  rw [hO1, hO2, hO3, hO4, hsym] at hk
  have h2 : 0 ≤ c * (a * c - b * b - m ^ 2) := by nlinarith [hk]
  have h3 : m ^ 2 ≤ a * c - b * b := by
    have := (mul_nonneg_iff_of_pos_left hc).1 h2
    linarith
  have hdet : (blk Sg j).det = a * c - b * b := by
    rw [Matrix.det_fin_two]
    show Sg (j, 0) (j, 0) * Sg (j, 1) (j, 1) - Sg (j, 0) (j, 1) * Sg (j, 1) (j, 0) = a * c - b * b
    rw [show Sg (j, 1) (j, 0) = b from hsym]
  rw [hdet]; exact h3


/-- (a) in the paper's `u_j = √(det Σ_jj)` form: `min_j u_j ≥ ν_n`, i.e. every `u_j ≥ ν_n`. -/
theorem u_ge_nu_min {n : ℕ} (ν : Fin (n + 1) → ℝ) (hanti : Antitone ν) (hpos : ∀ j, 0 < ν j)
    (S : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℝ) (hS : IsSymp S)
    (Sg : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℝ) (hSg : Sg = S * Dm ν * Sᵀ)
    (hpd : Sg.PosDef) (j : Fin (n + 1)) :
    ν (Fin.last n) ≤ Real.sqrt (blk Sg j).det :=
  Real.le_sqrt_of_sq_le (det_blk_ge ν hanti hpos S hS Sg hSg hpd j)

/-- (b) the equipartitioned case `ν_j = ν` for all `j`: `u_j ≥ ν` for every `j`. -/
theorem u_ge_nu_equipartitioned {n : ℕ} (ν₀ : ℝ) (hpos : 0 < ν₀)
    (S : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℝ) (hS : IsSymp S)
    (Sg : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℝ)
    (hSg : Sg = S * Dm (fun _ : Fin (n + 1) => ν₀) * Sᵀ)
    (hpd : Sg.PosDef) (j : Fin (n + 1)) :
    ν₀ ≤ Real.sqrt (blk Sg j).det :=
  u_ge_nu_min (fun _ => ν₀) (fun _ _ _ => le_rfl) (fun _ => hpos) S hS Sg hSg hpd j

/-- The bound is sharp: at the block-diagonal point `Σ = D` (`S = 1`), `u_j = ν_j`. -/
theorem sharp {n : ℕ} (ν : Fin n → ℝ) (hpos : ∀ j, 0 < ν j) (j : Fin n) :
    Real.sqrt (blk (Dm ν) j).det = ν j := by
  have : (blk (Dm ν) j).det = ν j ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [blk, Dm]
    ring
  rw [this]
  exact Real.sqrt_sq (hpos j).le

end PerDOF

