import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.LinearAlgebra.Center
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Tactic

open Filter Topology

namespace SeddikComparison

section OrderedOrbit

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [PartialOrder A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [OrderClosedTopology A]

/-- A lower-bounded concave sequence cannot start by decreasing. -/
lemma first_le_second_of_concave (a : ℕ → A) (lower : A)
    (hlower : ∀ n, lower ≤ a n)
    (hconc : ∀ n, a (n + 2) + a n ≤ a (n + 1) + a (n + 1)) :
    a 0 ≤ a 1 := by
  let d := a 1 - a 0
  have hd : ∀ n : ℕ, a (n + 1) - a n ≤ d := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      apply le_trans _ ih
      have h := hconc n
      rw [show n + 1 + 1 = n + 2 by omega]
      apply (add_le_add_iff_right (a (n + 1) + a n)).mp
      convert h using 1 <;> abel
  have hsum : ∀ n : ℕ, a n ≤ a 0 + (n : ℝ) • d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        a (n + 1) ≤ a n + d := sub_le_iff_le_add'.mp (hd n)
        _ ≤ (a 0 + (n : ℝ) • d) + d := add_le_add_left ih _
        _ = a 0 + ((n + 1 : ℕ) : ℝ) • d := by
          rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
  have hscaled : ∀ n : ℕ, (1 / (n + 1 : ℝ)) • (lower - a 0) ≤ d := by
    intro n
    have h := sub_le_iff_le_add'.mpr ((hlower (n + 1)).trans (hsum (n + 1)))
    have hp : 0 < (n + 1 : ℝ) := by positivity
    convert smul_le_smul_of_nonneg_left h (by positivity : 0 ≤ 1 / (n + 1 : ℝ)) using 1
    simp only [Nat.cast_succ, smul_smul, one_div, inv_mul_cancel₀ hp.ne', one_smul]
  have hscalar : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [Nat.cast_succ] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)) • (lower - a 0)) atTop (𝓝 0) := by
    simpa only [zero_smul] using hscalar.smul_const (lower - a 0)
  exact sub_nonneg.mp (le_of_tendsto hlim (Eventually.of_forall hscaled))

/-- The two-sided lower bound forces equality of all successive orbit points. -/
lemma bilateral_concavity (a : ℤ → A) (lower : A)
    (hlower : ∀ n, lower ≤ a n)
    (hconc : ∀ n, a (n - 1) + a (n + 1) ≤ a n + a n) (k : ℤ) :
    a k = a (k + 1) := by
  apply le_antisymm
  · have h := first_le_second_of_concave (fun n : ℕ => a (k + n)) lower
      (fun n => hlower _) (by
        intro n
        rw [add_comm (a (k + ((n + 2 : ℕ) : ℤ)))]
        convert hconc (k + (n : ℤ) + 1) using 2 <;> congr 1 <;> omega)
    simpa using h
  · have h := first_le_second_of_concave (fun n : ℕ => a (k + 1 - n)) lower
      (fun n => hlower _) (by
        intro n
        convert hconc (k - (n : ℤ)) using 2 <;> congr 1 <;> omega)
    simpa using h

end OrderedOrbit

section CStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The Cayley conjugation criterion implies positivity by geometric convergence. -/
lemma nonneg_of_conjugate_le (Q Z : A) (hQ : IsSelfAdjoint Q) (hn : ‖Q‖ < 1)
    (h : Q * Z * Q ≤ Z) : 0 ≤ Z := by
  have hpow : ∀ n : ℕ, Q ^ n * Z * Q ^ n ≤ Z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        Q ^ (n + 1) * Z * Q ^ (n + 1) = Q * (Q ^ n * Z * Q ^ n) * Q := by
          nth_rw 1 [pow_succ' Q]
          rw [pow_succ Q]
          simp only [mul_assoc]
        _ ≤ Q * Z * Q := by
          simpa only [hQ.star_eq] using star_right_conjugate_le_conjugate ih Q
        _ ≤ Z := h
  have ht : Tendsto (fun n : ℕ => Q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn
  have ht' : Tendsto (fun n : ℕ => Q ^ n * Z * Q ^ n) atTop (𝓝 0) := by
    simpa only [zero_mul] using (ht.mul tendsto_const_nhds).mul ht
  exact le_of_tendsto ht' (Eventually.of_forall hpow)

/-- A Cayley transform converts a Lyapunov inequality to ordered conjugation. -/
lemma lyapunov_nonneg_of_cayley (H Z R : A) (hH : IsSelfAdjoint H)
    (hR : IsSelfAdjoint R) (hRplus : R * (H + 1) = 1) (hplusR : (H + 1) * R = 1)
    (hn : ‖(H - 1) * R‖ < 1) (h : 0 ≤ H * Z + Z * H) : 0 ≤ Z := by
  let Q := (H - 1) * R
  have hcomm : Commute H R := by
    show H * R = R * H
    simp only [add_mul, mul_add, one_mul, mul_one] at hplusR hRplus
    exact add_right_cancel (hplusR.trans hRplus.symm)
  have hQ : IsSelfAdjoint Q := by
    show star ((H - 1) * R) = (H - 1) * R
    rw [star_mul, hR.star_eq, star_sub, hH.star_eq, star_one, sub_mul, mul_sub, one_mul, mul_one,
      hcomm.eq]
  apply nonneg_of_conjugate_le Q Z hQ hn
  have hd : (H - 1) * Z * (H - 1) ≤ (H + 1) * Z * (H + 1) := by
    apply sub_nonneg.mp
    convert add_nonneg h h using 1
    noncomm_ring
  have hc := star_right_conjugate_le_conjugate hd R
  rw [hR.star_eq] at hc
  have hQR : R * (H - 1) = Q := by
    dsimp [Q]
    rw [sub_mul, mul_sub, one_mul, mul_one, hcomm.eq]
  convert hc using 1
  · show Q * Z * Q = R * ((H - 1) * Z * (H - 1)) * R
    nth_rw 1 [← hQR]
    dsimp [Q]
    simp only [mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, hRplus, one_mul, mul_assoc, hplusR, mul_one]

/-- A bounded operator orbit cannot be strictly concave under both shifts. -/
lemma unitary_commutes_of_average_le [Nontrivial A] (U : unitary A) (a : A)
    (ha : IsSelfAdjoint a)
    (h : (U : A) * a * star (U : A) + star (U : A) * a * (U : A) ≤ a + a) :
    (U : A) * a * star (U : A) = a := by
  let b (n : ℤ) : A := ((U ^ n : unitary A) : A) * a * star ((U ^ n : unitary A) : A)
  have hlow (n : ℤ) : -(algebraMap ℝ A ‖a‖) ≤ b n := by
    have hb : IsSelfAdjoint (b n) := by
      show star (b n) = b n
      simp [b, ha.star_eq, mul_assoc]
    simpa only [b, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
      using hb.neg_algebraMap_norm_le_self
  have hb (n : ℤ) : b (n - 1) + b (n + 1) ≤ b n + b n := by
    have hc := star_right_conjugate_le_conjugate h ((U ^ n : unitary A) : A)
    have hprev : b (n - 1) =
        ((U ^ n : unitary A) : A) * (star (U : A) * a * (U : A)) *
          star ((U ^ n : unitary A) : A) := by
      simp only [b, zpow_sub, zpow_one, Submonoid.coe_mul, star_mul, mul_assoc]
      rw [← Unitary.star_eq_inv, Unitary.coe_star, star_star]
    have hnext : b (n + 1) =
        ((U ^ n : unitary A) : A) * ((U : A) * a * star (U : A)) *
          star ((U ^ n : unitary A) : A) := by
      simp [b, zpow_add, mul_assoc]
    rw [hprev, hnext, add_comm]
    simpa [b, mul_add, add_mul] using hc
  exact (by simpa [b] using (bilateral_concavity b _ hlow hb 0).symm)

/-- Positivity of the inverse Lyapunov operator for an invertible positive multiplier. -/
lemma lyapunov_nonneg [Nontrivial A] (H Z : A) (hH : 0 ≤ H) (hunit : IsUnit H)
    (h : 0 ≤ H * Z + Z * H) : 0 ≤ Z := by
  have hsa : IsSelfAdjoint H := IsSelfAdjoint.of_nonneg hH
  have hspec (x : ℝ) (hx : x ∈ spectrum ℝ H) : 0 < x := by
    have hx₀ : 0 ≤ x := (algebraMap_le_iff_le_spectrum (R := ℝ) (r := 0) hsa).mp
      (by simpa using hH) x hx
    exact lt_of_le_of_ne hx₀ (fun hx0 => spectrum.zero_notMem ℝ hunit (hx0 ▸ hx))
  let f : ℝ → ℝ := fun x => (x + 1)⁻¹
  let R := cfc f H
  have hf : ContinuousOn f (spectrum ℝ H) := by
    exact (continuous_id.add continuous_const).continuousOn.inv₀
      (fun x hx => ne_of_gt (add_pos (hspec x hx) zero_lt_one))
  have hR : IsSelfAdjoint R := cfc_predicate f H
  have hplus : cfc (fun x : ℝ => x + 1) H = H + 1 := by
    rw [cfc_add H (fun x : ℝ => x) (fun _ => 1), cfc_id' ℝ H hsa, cfc_const_one ℝ H hsa]
  have hminus : cfc (fun x : ℝ => x - 1) H = H - 1 := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ => 1) H, cfc_id' ℝ H hsa, cfc_const_one ℝ H hsa]
  have hplusR : (H + 1) * R = 1 := by
    rw [← hplus, ← cfc_mul _ f H (by fun_prop) hf, ← cfc_const_one ℝ H hsa]
    apply cfc_congr
    intro x hx
    exact mul_inv_cancel₀ (ne_of_gt (add_pos (hspec x hx) zero_lt_one))
  have hRplus : R * (H + 1) = 1 := by
    simpa [star_mul, star_add, hsa.star_eq, hR.star_eq] using congrArg star hplusR
  have hn : ‖(H - 1) * R‖ < 1 := by
    rw [← hminus, ← cfc_mul _ f H (by fun_prop) hf]
    apply norm_cfc_lt zero_lt_one
    intro x hx
    have hp := hspec x hx
    change |(x - 1) / (x + 1)| < 1
    rw [abs_div, abs_of_pos (by positivity : 0 < x + 1)]
    apply (div_lt_one (by positivity : 0 < x + 1)).mpr
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact lyapunov_nonneg_of_cayley H Z R hsa hR hRplus hplusR hn h

/-- The norm comparison at the single polar-unitary input already forces normality. -/
theorem polar_test_commutes [Nontrivial A] (U : unitary A) (H : A)
    (hpos : 0 ≤ H) (hunit : IsUnit H)
    (test :
      ‖((U : A) * H) * (U : A) * (Ring.inverse H * star (U : A)) +
        (Ring.inverse H * star (U : A)) * (U : A) * ((U : A) * H)‖ ≤
      ‖star ((U : A) * H) * (U : A) * (Ring.inverse H * star (U : A)) +
        (Ring.inverse H * star (U : A)) * (U : A) * star ((U : A) * H)‖) :
    Commute (U : A) H := by
  let u : A := U
  let v : A := star u
  let J := Ring.inverse H
  have hua : u * v = 1 := Unitary.coe_mul_star_self U
  have hub : v * u = 1 := Unitary.coe_star_mul_self U
  have hHJ : H * J = 1 := Ring.mul_inverse_cancel H hunit
  have hJH : J * H = 1 := Ring.inverse_mul_cancel H hunit
  have hH : IsSelfAdjoint H := IsSelfAdjoint.of_nonneg hpos
  have hJ : IsSelfAdjoint J := hH.ringInverse
  have hstar : star (u * H) = H * v := by rw [star_mul, hH.star_eq]
  change ‖(u * H) * u * (J * v) + (J * v) * u * (u * H)‖ ≤
    ‖star (u * H) * u * (J * v) + (J * v) * u * star (u * H)‖ at test
  rw [hstar] at test
  have hright₁ : (H * v) * u * (J * v) = v := by
    calc
      _ = H * (v * u) * J * v := by simp only [mul_assoc]
      _ = _ := by rw [hub, mul_one, hHJ, one_mul]
  have hright₂ : (J * v) * u * (H * v) = v := by
    calc
      _ = J * (v * u) * H * v := by simp only [mul_assoc]
      _ = _ := by rw [hub, mul_one, hJH, one_mul]
  rw [hright₁, hright₂] at test
  let T := H * u * J * v + v * J * u * H
  have ht : v * ((u * H) * u * (J * v) + (J * v) * u * (u * H)) = T := by
    rw [mul_add]
    congr 1
    · calc
        _ = (v * u) * (H * u * J * v) := by simp only [mul_assoc]
        _ = _ := by rw [hub, one_mul]
    · calc
        _ = v * J * (v * u) * u * H := by simp only [mul_assoc]
        _ = _ := by rw [hub, mul_one]
  have hnormv : ‖v‖ = 1 := by
    change ‖star ((U : A))‖ = 1
    rw [norm_star, CStarRing.norm_coe_unitary]
  have hnorm : ‖T‖ ≤ 2 := by
    rw [← ht]
    calc
      _ ≤ ‖v‖ * ‖(u * H) * u * (J * v) + (J * v) * u * (u * H)‖ := norm_mul_le _ _
      _ ≤ ‖v‖ * ‖v + v‖ := mul_le_mul_of_nonneg_left test (norm_nonneg _)
      _ ≤ 2 := by
        rw [hnormv, one_mul]
        have hadd := norm_add_le v v
        rw [hnormv] at hadd
        linarith
  let K := u * J * v + v * J * u
  have hstarT : IsSelfAdjoint (T + star T) := by
    change star (T + star T) = T + star T
    rw [star_add, star_star, add_comm]
  have hnormT : ‖T + star T‖ ≤ 4 :=
    (norm_add_le _ _).trans (by rw [norm_star]; linarith)
  have hle : T + star T ≤ (4 : A) := by
    have hm : algebraMap ℝ A ‖T + star T‖ ≤ algebraMap ℝ A (4 : ℝ) :=
      (algebraMap_mono A) hnormT
    rw [show algebraMap ℝ A (4 : ℝ) = (4 : A) from map_ofNat _ _] at hm
    exact hstarT.le_algebraMap_norm_self.trans hm
  have htk : T + star T = H * K + K * H := by
    dsimp [T, K]
    simp only [star_add, star_mul, hH.star_eq, hJ.star_eq, v, star_star]
    noncomm_ring
  have hlyap : 0 ≤ H * (J + J - K) + (J + J - K) * H := by
    apply (sub_nonneg.mpr (by rwa [htk] at hle : H * K + K * H ≤ (4 : A)))
    |> fun hdiff => ?_
    convert hdiff using 1
    rw [mul_sub, sub_mul, mul_add, add_mul, hHJ, hJH]
    rw [show (4 : A) = 1 + 1 + 1 + 1 by norm_num]
    abel
  have hK : K ≤ J + J := sub_nonneg.mp (lyapunov_nonneg H _ hpos hunit hlyap)
  have hj := unitary_commutes_of_average_le U J hJ hK
  change u * J * v = J at hj
  have hcommJ : u * J = J * u := by
    simpa [mul_assoc, hub] using congrArg (fun x => x * u) hj
  show u * H = H * u
  calc
    _ = H * (J * u) * H := by rw [← mul_assoc, hHJ, one_mul]
    _ = H * (u * J) * H := by rw [hcommJ]
    _ = _ := by simp [mul_assoc, hJH]

/-- Seddik's comparison from Problem 3, equation (20), in a unital C*-algebra. -/
def Eq20 (S : A) : Prop :=
  ∀ X : A, ‖S * X * Ring.inverse S + Ring.inverse S * X * S‖ ≤
    ‖star S * X * Ring.inverse S + Ring.inverse S * X * star S‖

/-- Construct the positive polar modulus and unitary factor of an invertible element. -/
lemma polar_factors (S : A) (hs : IsUnit S) :
    ∃ (U : unitary A) (H : A), 0 ≤ H ∧ IsUnit H ∧
      S = (U : A) * H ∧ Ring.inverse S = Ring.inverse H * star (U : A) := by
  let H := CFC.abs S
  let J := Ring.inverse H
  have hH : 0 ≤ H := CFC.abs_nonneg S
  have hHs : IsSelfAdjoint H := hH.isSelfAdjoint
  have hJs : IsSelfAdjoint J := hHs.ringInverse
  have hHH : H * H = star S * S := CFC.abs_mul_abs S
  have hHu : IsUnit H := by
    apply (CFC.isUnit_sqrt_iff (star S * S) (star_mul_self_nonneg S)).mpr
    exact hs.star.mul hs
  have hHJ : H * J = 1 := Ring.mul_inverse_cancel H hHu
  have hJH : J * H = 1 := Ring.inverse_mul_cancel H hHu
  let u := S * J
  have hstaru : star u = J * star S := by simp [u, star_mul, hJs.star_eq]
  have hul : star u * u = 1 := by
    rw [hstaru]
    change J * star S * (S * J) = 1
    calc
      _ = (J * (H * H)) * J := by rw [hHH]; simp only [mul_assoc]
      _ = 1 := by rw [← mul_assoc J H H, hJH, one_mul, hHJ]
  have hJu : IsUnit J := ⟨⟨J, H, hJH, hHJ⟩, rfl⟩
  have huur : IsUnit u := hs.mul hJu
  have hur : u * star u = 1 := by
    have h := Ring.mul_inverse_cancel u huur
    have h' : Ring.inverse u = star u := by
      calc
        Ring.inverse u = (star u * u) * Ring.inverse u := by rw [hul, one_mul]
        _ = star u := by rw [mul_assoc, h, mul_one]
    rwa [h'] at h
  let U : unitary A := ⟨u, hul, hur⟩
  have hsU : S = (U : A) * H := by
    change S = (S * J) * H
    rw [mul_assoc, hJH, mul_one]
  have hv : S * (J * star (U : A)) = 1 := by
    rw [hsU, mul_assoc, ← mul_assoc H J, hHJ, one_mul]
    exact Unitary.coe_mul_star_self U
  refine ⟨U, H, hH, hHu, hsU, ?_⟩
  change Ring.inverse S = J * star (U : A)
  calc
    _ = Ring.inverse S * (S * (J * star (U : A))) := by rw [hv, mul_one]
    _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel S hs, one_mul]

/-- The exact hypothesis of (20) implies normality, in every unital C*-algebra. -/
theorem normal_of_eq20 [Nontrivial A] (S : A) (hs : IsUnit S) (h : Eq20 S) :
    Commute S (star S) := by
  obtain ⟨U, H, hpos, hunit, hS, hinv⟩ := polar_factors S hs
  have test := h (U : A)
  rw [hinv, hS] at test
  have hc := polar_test_commutes U H hpos hunit test
  have hsa := hpos.isSelfAdjoint
  have hU₁ : (U : A) * star (U : A) = 1 := Unitary.coe_mul_star_self U
  have hU₂ : star (U : A) * (U : A) = 1 := Unitary.coe_star_mul_self U
  show S * star S = star S * S
  have hSstar : star S = H * star (U : A) := by rw [hS, star_mul, hsa.star_eq]
  calc
    _ = (U : A) * (H * H) * star (U : A) := by
      nth_rw 1 [hS]
      rw [hSstar]
      simp only [mul_assoc]
    _ = H * H := by
      rw [(hc.mul_right hc).eq, mul_assoc, hU₁, mul_one]
    _ = _ := by
      rw [hSstar, hS, mul_assoc, ← mul_assoc (star (U : A)) (U : A) H, hU₂, one_mul]

end CStar

section AdjointNorm

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

omit [Nontrivial A] in
lemma star_add_le_zero_of_norm_sq (w : A) (c : ℝ)
    (h : ∀ t : ℝ, 0 < t → ‖1 + t • w‖ ^ 2 ≤ 1 + t ^ 2 * c) :
    star w + w ≤ 0 := by
  have hstep (t : ℝ) (ht : 0 < t) :
      star w + w ≤ t • algebraMap ℝ A c := by
    have hbound := CStarAlgebra.star_mul_le_algebraMap_norm_sq (1 + t • w)
    have hnorm := h t ht
    have hord := hbound.trans (algebraMap_mono A hnorm)
    have hexpand : star (1 + t • w) * (1 + t • w) =
        1 + t • (star w + w) + (t ^ 2) • (star w * w) := by
      simp only [star_add, star_one, star_smul, star_trivial, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul, sq]
      abel
    rw [hexpand, map_add, map_one] at hord
    have hlin : 1 + t • (star w + w) ≤ 1 + algebraMap ℝ A (t ^ 2 * c) :=
      (le_add_of_nonneg_right (smul_nonneg (sq_nonneg t) (star_mul_self_nonneg w))).trans hord
    have hlin' := (add_le_add_iff_left 1).mp hlin
    have hmap : algebraMap ℝ A (t ^ 2 * c) = t • (t • algebraMap ℝ A c) := by
      rw [smul_smul, Algebra.smul_def, ← map_mul, sq]
    rw [hmap] at hlin'
    exact (smul_le_smul_iff_of_pos_left ht).mp hlin'
  have hscalar : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [Nat.cast_succ] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)) • algebraMap ℝ A c) atTop (𝓝 0) := by
    simpa only [zero_smul] using hscalar.smul_const (algebraMap ℝ A c)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
  intro n
  exact hstep (1 / ((n : ℝ) + 1)) (one_div_pos.mpr (by positivity))

omit [Nontrivial A] in
lemma star_add_eq_zero_of_norm_sq (w : A) (c : ℝ)
    (h : ∀ t : ℝ, ‖1 + t • w‖ ^ 2 ≤ 1 + t ^ 2 * c) :
    star w + w = 0 := by
  refine le_antisymm (star_add_le_zero_of_norm_sq w c (fun t _ => h t)) ?_
  have hneg := star_add_le_zero_of_norm_sq (-w) c (fun t _ => by
    simpa [smul_neg, neg_smul] using h (-t))
  rw [star_neg, ← neg_add] at hneg
  exact neg_nonpos.mp hneg

omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_sq_near_one_selfAdjoint (x : A) (hx : IsSelfAdjoint x) (t : ℝ) :
    ‖1 + t • (Complex.I • x)‖ ^ 2 ≤ 1 + t ^ 2 * ‖x‖ ^ 2 := by
  let w : A := Complex.I • x
  have hw : star w = -w := by
    simp [w, star_smul, hx.star_eq, Complex.conj_I, neg_smul]
  have hexpand : star (1 + t • w) * (1 + t • w) =
      1 + (t ^ 2) • (star w * w) := by
    simp only [star_add, star_one, star_smul, star_trivial, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sq]
    rw [show t • star w = -(t • w) by simp [hw]]
    simp only [smul_add, smul_smul]
    abel
  have hnorm : ‖w‖ = ‖x‖ := by simp [w, norm_smul]
  change ‖1 + t • w‖ ^ 2 ≤ 1 + t ^ 2 * ‖x‖ ^ 2
  rw [sq, ← CStarRing.norm_star_mul_self, hexpand]
  calc
    _ ≤ ‖(1 : A)‖ + ‖(t ^ 2) • (star w * w)‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t),
        CStarRing.norm_star_mul_self, hnorm, sq]
      ring

/-- An imaginary first-order norm comparison at the unit detects self-adjointness. -/
theorem selfAdjoint_of_norm_near_one (x y : A) (hy : IsSelfAdjoint y)
    (h : ∀ t : ℝ, ‖1 + t • (Complex.I • x)‖ ≤ ‖1 + t • (Complex.I • y)‖) :
    IsSelfAdjoint x := by
  have hw := star_add_eq_zero_of_norm_sq (Complex.I • x) (‖y‖ ^ 2) (fun t =>
    (pow_le_pow_left₀ (norm_nonneg _) (h t) _).trans (norm_sq_near_one_selfAdjoint y hy t))
  have hs : Complex.I • (x - star x) = 0 := by
    simpa [star_smul, Complex.star_def, Complex.conj_I, sub_eq_add_neg, smul_add,
      neg_smul, smul_neg, add_comm] using hw
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_left Complex.I_ne_zero)).symm

/-- Norm dominance relative to a selfadjoint-preserving map with the same unit value. -/
theorem map_selfAdjoint_of_norm_le (F H : A →ₗ[ℂ] A)
    (hF : F 1 = (2 : A)) (hH : H 1 = (2 : A))
    (hsa : ∀ x, IsSelfAdjoint x → IsSelfAdjoint (H x))
    (hn : ∀ x, ‖F x‖ ≤ ‖H x‖)
    (x : A) (hx : IsSelfAdjoint x) : IsSelfAdjoint (F x) := by
  apply selfAdjoint_of_norm_near_one (F x) (H x) (hsa x hx)
  intro t
  have ht := hn (((1 / 2 : ℂ) • (1 : A)) + t • (Complex.I • x))
  have hFhalf : F ((1 / 2 : ℂ) • (1 : A)) = 1 := by
    rw [map_smul, hF]
    rw [show (2 : A) = (1 : A) + 1 by norm_num, smul_add, ← add_smul]
    norm_num
  have hHhalf : H ((1 / 2 : ℂ) • (1 : A)) = 1 := by
    rw [map_smul, hH]
    rw [show (2 : A) = (1 : A) + 1 by norm_num, smul_add, ← add_smul]
    norm_num
  simpa only [map_add, hFhalf, hHhalf, LinearMap.map_smul_of_tower, map_smul] using ht

omit [PartialOrder A] [StarOrderedRing A] [Nontrivial A] in
theorem map_star_of_preserves_selfAdjoint (F : A →ₗ[ℂ] A)
    (hs : ∀ x, IsSelfAdjoint x → IsSelfAdjoint (F x)) (x : A) :
    F (star x) = star (F x) := by
  obtain ⟨a, b, hab⟩ :
      ∃ a b : selfAdjoint A, (a : A) + Complex.I • (b : A) = x :=
    ⟨realPart x, imaginaryPart x, realPart_add_I_smul_imaginaryPart x⟩
  rw [← hab]
  simp only [star_add, star_smul, a.property.star_eq, b.property.star_eq,
    map_add, map_smul, (hs _ a.property).star_eq, (hs _ b.property).star_eq]

end AdjointNorm


section CompareAdjoint

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

private def sandwich (L R : A) : A →ₗ[ℂ] A where
  toFun X := L * X * R
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' r X := by simp

/-- Equation (20) forces the polar modulus and squared phase to have vanishing
composed inner derivations. -/
theorem double_commutator_of_eq20_polar (S H : A) (U : unitary A)
    (hs : S = (U : A) * H)
    (hinv : Ring.inverse S = Ring.inverse H * star (U : A))
    (hHpos : 0 ≤ H) (hHu : IsUnit H) (h : Eq20 S) :
    ∀ W : A,
      ((U : A) * (U : A)) * ((H * H) * W - W * (H * H)) -
      ((H * H) * W - W * (H * H)) * ((U : A) * (U : A)) = 0 := by
  let u : A := U
  let v : A := star u
  let J := Ring.inverse H
  have hsv : star v = u := star_star u
  have huv : u * v = 1 := Unitary.coe_mul_star_self U
  have hvu : v * u = 1 := Unitary.coe_star_mul_self U
  have hJH : J * H = 1 := Ring.inverse_mul_cancel H hHu
  have hHJ : H * J = 1 := Ring.mul_inverse_cancel H hHu
  have hH : IsSelfAdjoint H := hHpos.isSelfAdjoint
  have hJ : IsSelfAdjoint J := hH.ringInverse
  change S = u * H at hs
  change Ring.inverse S = J * v at hinv
  have huc : Commute u H := polar_test_commutes U H hHpos hHu (by
    have ht := h (U : A)
    rwa [hinv, hs] at ht)
  have hvc : v * H = H * v := by simpa only [hH.star_eq] using huc.star_star.eq
  have hvJ : v * J = J * v := by
    calc
      _ = J * (H * v) * J := by rw [← mul_assoc, hJH, one_mul]
      _ = J * (v * H) * J := by rw [hvc]
      _ = _ := by simp only [mul_assoc, hHJ, mul_one]
  let F := (sandwich u v).comp (sandwich H J) + (sandwich v u).comp (sandwich J H)
  let B := sandwich H J + sandwich J H
  have hF (X : A) : F X = u * (H * X * J) * v + v * (J * X * H) * u := rfl
  have hB (X : A) : B X = H * X * J + J * X * H := rfl
  have hF1 : F 1 = (2 : A) := by
    rw [hF, mul_one H, mul_one J, hHJ, hJH, mul_one, mul_one, huv, hvu]
    norm_num
  have hB1 : B 1 = (2 : A) := by
    rw [hB, mul_one H, mul_one J, hHJ, hJH]
    norm_num
  have hBstar (X : A) (hX : IsSelfAdjoint X) : IsSelfAdjoint (B X) := by
    show star (B X) = B X
    rw [hB, star_add]
    simp only [star_mul, hH.star_eq, hJ.star_eq, hX.star_eq, mul_assoc]
    rw [add_comm]
  have hdom (X : A) : ‖F X‖ ≤ ‖B X‖ := by
    have ht := h X
    rw [hinv, hs, star_mul, hH.star_eq] at ht
    change ‖(u * H) * X * (J * v) + (J * v) * X * (u * H)‖ ≤
      ‖(H * v) * X * (J * v) + (J * v) * X * (H * v)‖ at ht
    have hl : (u * H) * X * (J * v) + (J * v) * X * (u * H) = F X := by
      rw [hF]
      nth_rw 2 [← hvJ]
      nth_rw 2 [huc.eq]
      simp only [mul_assoc]
    have hr : (H * v) * X * (J * v) + (J * v) * X * (H * v) = v * B X * v := by
      rw [hB, mul_add, add_mul]
      nth_rw 1 [← hvc]
      nth_rw 2 [← hvJ]
      simp only [mul_assoc]
    rw [hl, hr] at ht
    change ‖F X‖ ≤ ‖((star U : unitary A) : A) * B X * ((star U : unitary A) : A)‖ at ht
    simpa only [CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary] using ht
  have hFstar (X : A) : F (star X) = star (F X) :=
    map_star_of_preserves_selfAdjoint F (map_selfAdjoint_of_norm_le F B hF1 hB1 hBstar hdom) X
  intro W
  let Z := (H * H) * W - W * (H * H)
  have hz₁ : H * (H * W * H) * J = (H * H) * W := by
    simp only [mul_assoc, hHJ, mul_one]
  have hz₂ : J * (H * W * H) * H = W * (H * H) := by
    simp only [← mul_assoc, hJH, one_mul]
  have hFZ := hFstar (star (H * W * H))
  simp only [star_star, hF, star_add, star_mul, hsv, hH.star_eq, hJ.star_eq] at hFZ
  have he : u * Z * v = v * Z * u := by
    apply sub_eq_zero.mp
    have heq : (u * ((H * H) * W) * v + v * (W * (H * H)) * u) -
      (u * (W * (H * H)) * v + v * ((H * H) * W) * u) = 0 := by
      apply sub_eq_zero.mpr
      rw [← hz₁, ← hz₂]
      simpa only [mul_assoc] using hFZ
    convert heq using 1
    dsimp [Z]
    noncomm_ring
  change (u * u) * Z - Z * (u * u) = 0
  apply sub_eq_zero.mpr
  have he' := congrArg (fun B => u * B * u) he
  calc
    _ = u * (u * Z * v) * u := by simp only [mul_assoc, hvu, mul_one]
    _ = u * (v * Z * u) * u := he'
    _ = _ := by simp only [← mul_assoc, huv, one_mul]

end CompareAdjoint

section HilbertRank

open InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Orthogonal matrix coefficients detect scalar multiples of the identity. -/
lemma scalar_of_orthogonal_coeff (V : E →L[ℂ] E)
    (h : ∀ x y : E, ⟪x, y⟫ = 0 → ⟪x, V y⟫ = 0) : ∃ c : ℂ, V = c • 1 := by
  have hspan (y : E) : ∃ c : ℂ, V y = c • y := by
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy]⟩
    let c := ⟪y, V y⟫ / ⟪y, y⟫
    let x := V y - c • y
    have hyx : ⟪y, x⟫ = 0 := by
      dsimp [x, c]
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (inner_self_eq_zero.not.mpr hy),
        sub_self]
    have hxy := inner_eq_zero_symm.mp hyx
    have hxv := h x y hxy
    have hxx : ⟪x, x⟫ = 0 := by
      change ⟪x, V y - c • y⟫ = 0
      rw [inner_sub_right, inner_smul_right, hxv, hxy, mul_zero, sub_zero]
    exact ⟨c, sub_eq_zero.mp (inner_self_eq_zero.mp hxx : V y - c • y = 0)⟩
  have hlin (y : E) : ¬ LinearIndependent ℂ ![y, V.toLinearMap y] := by
    intro hi
    obtain ⟨c, hc⟩ := hspan y
    exact (show (-1 : ℂ) ≠ 0 by norm_num) ((LinearIndependent.pair_iff.mp hi) c (-1) (by
      change c • y + (-1 : ℂ) • V y = 0
      rw [hc, neg_one_smul, add_neg_cancel])).2
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hlin
  refine ⟨c, ?_⟩
  ext y
  exact LinearMap.congr_fun hc y

/-- Vanishing iterated inner derivations on all bounded operators force a scalar factor. -/
theorem scalar_of_double_commutator (P V : E →L[ℂ] E)
    (h : ∀ W : E →L[ℂ] E, V * (P * W - W * P) - (P * W - W * P) * V = 0) :
    (∃ c : ℂ, P = c • 1) ∨ (∃ c : ℂ, V = c • 1) := by
  classical
  by_cases hP : ∀ x y : E, ⟪x, y⟫ = 0 → ⟪x, P y⟫ = 0
  · exact Or.inl (scalar_of_orthogonal_coeff P hP)
  · right
    push Not at hP
    obtain ⟨x, y, hxy, hp⟩ := hP
    have coeff (a b c d : E) (hab : ⟪a, b⟫ = 0) (hcd : ⟪c, d⟫ = 0) :
        ⟪a, V b⟫ * ⟪c, P d⟫ + ⟪a, P b⟫ * ⟪c, V d⟫ = 0 := by
      have ht := congrArg (fun T : E →L[ℂ] E => ⟪a, T d⟫) (h (rankOne ℂ b c))
      simp only [sub_apply, mul_apply_eq_comp,
        zero_apply, rankOne_apply, inner_sub_right, map_sub, map_smul,
        inner_smul_right, inner_zero_right, hab, hcd, zero_mul, mul_zero, zero_sub, sub_zero] at ht
      linear_combination -ht
    have hv : ⟪x, V y⟫ = 0 := by
      have ht := coeff x y x y hxy hxy
      rw [mul_comm ⟪x, P y⟫, ← two_mul, mul_eq_zero, mul_eq_zero] at ht
      exact ht.resolve_left (by norm_num) |>.resolve_right hp
    apply scalar_of_orthogonal_coeff V
    intro c d hcd
    have ht := coeff x y c d hxy hcd
    rw [hv, zero_mul, zero_add, mul_eq_zero] at ht
    exact ht.resolve_left hp


end HilbertRank

section HilbertClosure

open InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]

local notation "B(" E ")" => (E →L[ℂ] E)

/-- On a complex Hilbert space, (20) forces either the modulus squared or the
unitary polar phase squared to be scalar. -/
theorem polar_scalar_alternative_of_eq20 (S : B(E)) (hs : IsUnit S) (h : Eq20 S) :
    ∃ (U : unitary B(E)) (H : B(E)), 0 ≤ H ∧ IsUnit H ∧
      S = (U : B(E)) * H ∧ Ring.inverse S = Ring.inverse H * star (U : B(E)) ∧
      Commute (U : B(E)) H ∧
      ((∃ c : ℂ, H * H = c • 1) ∨ (∃ c : ℂ, (U : B(E)) * (U : B(E)) = c • 1)) := by
  obtain ⟨U, H, hp, hu, he, hi⟩ := polar_factors S hs
  have htest := h (U : B(E))
  rw [hi, he] at htest
  refine ⟨U, H, hp, hu, he, hi, polar_test_commutes U H hp hu htest, ?_⟩
  exact scalar_of_double_commutator (H * H) ((U : B(E)) * (U : B(E)))
    (double_commutator_of_eq20_polar S H U he hi hp hu h)


/-- A suitable nonzero scalar rescaling is unitary or self-adjoint. -/
theorem scaled_class_of_eq20 (S : B(E)) (hs : IsUnit S) (h : Eq20 S) :
    ∃ c : ℂ, c ≠ 0 ∧ (c • S ∈ unitary B(E) ∨ IsSelfAdjoint (c • S)) := by
  obtain ⟨U, H, hHpos, hHu, hS, _, hcomm, hclass⟩ :=
    polar_scalar_alternative_of_eq20 S hs h
  have hH := hHpos.isSelfAdjoint
  let u : B(E) := U
  have hstarH : star H = H := hH.star_eq
  have hstarS : star S = H * star u := by rw [hS, star_mul, hstarH]
  have hprod : star S * S = H * H := by
    rw [hstarS, hS, mul_assoc, ← mul_assoc (star u), Unitary.coe_star_mul_self U, one_mul]
  rcases hclass with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hHx : H x ≠ 0 := by
      intro hz
      have hm := congrArg (fun T : B(E) => T x) (Ring.inverse_mul_cancel H hHu)
      simp only [mul_apply_eq_comp, hz, map_zero, one_apply_eq_self] at hm
      exact hx hm.symm
    have hval := congrArg (fun T : B(E) => ⟪x, T x⟫) hc
    have hsquare_inner : ⟪x, (H * H) x⟫ = ⟪H x, H x⟫ := by
      rw [mul_apply_eq_comp]
      nth_rw 1 [← hstarH]
      exact ContinuousLinearMap.adjoint_inner_right H x (H x)
    simp only [hsquare_inner, smul_apply, one_apply_eq_self, inner_smul_right,
      inner_self_eq_norm_sq_to_K] at hval
    let r : ℝ := ‖H x‖ / ‖x‖
    have hr : 0 < r := div_pos (norm_pos_iff.mpr hHx) (norm_pos_iff.mpr hx)
    have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hcx : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    have hr2 : c = (r : ℂ) ^ 2 := by
      change c = ((‖H x‖ / ‖x‖ : ℝ) : ℂ) ^ 2
      rw [Complex.ofReal_div]
      field_simp
      linear_combination -hval
    refine ⟨(r : ℂ)⁻¹, inv_ne_zero hr₀, Or.inl ?_⟩
    let V := (r : ℂ)⁻¹ • S
    have hleft : star V * V = 1 := by
      dsimp [V]
      rw [star_smul, smul_mul_smul_comm, hprod, hc, hr2, smul_smul]
      simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr₀), one_smul]
    have hright : V * star V = 1 := by
      have hn := (normal_of_eq20 S hs h).eq
      calc
        V * star V = star V * V := by
          dsimp [V]
          rw [star_smul, smul_mul_smul_comm, smul_mul_smul_comm, hn, mul_comm (star ((r : ℂ)⁻¹))]
        _ = 1 := hleft
    exact ⟨hleft, hright⟩
  · have hEq : S = c • star S := by
      have hUeq : u = c • star u := by
        calc
          u = (u * u) * star u := by
            rw [mul_assoc, show u * star u = 1 from Unitary.coe_mul_star_self U, mul_one]
          _ = c • star u := by change u * u = c • 1 at hc; rw [hc, smul_mul_assoc, one_mul]
      rw [hstarS, hS]
      change u * H = c • (H * star u)
      have hvc : Commute (star u) H := by
        simpa only [hstarH] using hcomm.star_star
      rw [← hvc.eq, ← smul_mul_assoc, ← hUeq]
    by_cases hc0 : c + 1 = 0
    · have hcneg : c = -1 := eq_neg_of_add_eq_zero_left hc0
      have hneg : star S = -S := by
        rw [hcneg, neg_one_smul] at hEq
        simpa only [neg_neg] using (congrArg Neg.neg hEq).symm
      refine ⟨Complex.I, Complex.I_ne_zero, Or.inr ?_⟩
      show star (Complex.I • S) = Complex.I • S
      simp [star_smul, Complex.conj_I, hneg]
    · have hcnz : c ≠ 0 := by
        intro hz
        exact hs.ne_zero (by simpa [hz] using hEq)
      let k := (c + 1) / c
      have hk : k ≠ 0 := div_ne_zero hc0 hcnz
      have hks : k • S = S + star S := by
        calc
          _ = k • (c • star S) := congrArg (fun T : B(E) => k • T) hEq
          _ = (c + 1) • star S := by rw [smul_smul, div_mul_cancel₀ _ hcnz]
          _ = _ := by rw [add_smul, one_smul, ← hEq]
      refine ⟨k, hk, Or.inr ?_⟩
      rw [hks]
      show star (S + star S) = S + star S
      rw [star_add, star_star, add_comm]

end HilbertClosure

section Converse

variable {A : Type*} [CStarAlgebra A]

private lemma inverse_eq_of_right_inverse (a b : A) (ha : IsUnit a) (hb : a * b = 1) :
    Ring.inverse a = b := by
  calc
    _ = Ring.inverse a * (a * b) := by rw [hb, mul_one]
    _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel a ha, one_mul]

lemma eq20_selfAdjoint (S : A) (hs : IsSelfAdjoint S) : Eq20 S := by
  intro X
  rw [hs.star_eq]

lemma eq20_unitary (S : A) (hS : S ∈ unitary A) : Eq20 S := by
  let u : unitary A := ⟨S, hS⟩
  have hs : IsUnit S := ⟨Unitary.toUnits u, rfl⟩
  have hi : Ring.inverse S = star S := by
    exact inverse_eq_of_right_inverse S (star S) hs (Unitary.coe_mul_star_self u)
  intro X
  rw [hi]
  have hl₁ : ‖S * X * star S‖ = ‖X‖ := by
    change ‖(u : A) * X * ((star u : unitary A) : A)‖ = ‖X‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hl₂ : ‖star S * X * S‖ = ‖X‖ := by
    change ‖((star u : unitary A) : A) * X * (u : A)‖ = ‖X‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hr : ‖star S * X * star S + star S * X * star S‖ = 2 * ‖X‖ := by
    rw [← two_smul ℂ, norm_smul]
    change ‖(2 : ℂ)‖ * ‖((star u : unitary A) : A) * X * ((star u : unitary A) : A)‖ = _
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    norm_num
  rw [hr]
  exact (norm_add_le _ _).trans_eq (by rw [hl₁, hl₂, two_mul])

lemma eq20_smul_iff (S : A) (hS : IsUnit S) (c : ℂ) (hc : c ≠ 0) :
    Eq20 (c • S) ↔ Eq20 S := by
  have hi : Ring.inverse (c • S) = c⁻¹ • Ring.inverse S := by
    apply inverse_eq_of_right_inverse
    · rw [Algebra.smul_def]
      exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ A)).mul hS
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Ring.mul_inverse_cancel S hS]
  have hnorm : ‖star c * c⁻¹‖ = 1 := by
    rw [norm_mul, norm_star, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc)]
  have hl (X : A) : (c • S) * X * Ring.inverse (c • S) +
      Ring.inverse (c • S) * X * (c • S) = S * X * Ring.inverse S + Ring.inverse S * X * S := by
    rw [hi, smul_mul_assoc, smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul,
      smul_mul_assoc, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul]
  have hr (X : A) : star (c • S) * X * Ring.inverse (c • S) +
      Ring.inverse (c • S) * X * star (c • S) = (star c * c⁻¹) •
        (star S * X * Ring.inverse S + Ring.inverse S * X * star S) := by
    rw [hi, star_smul, smul_mul_assoc, smul_mul_smul_comm, smul_mul_assoc,
      smul_mul_smul_comm, mul_comm c⁻¹, smul_add]
  unfold Eq20
  simp only [hl, hr, norm_smul, hnorm, one_mul]

end Converse

/-- The exact closure of Problem 3, equation (20), on arbitrary complex Hilbert spaces. -/
theorem eq20_iff_scaled_unitary_or_selfAdjoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : E →L[ℂ] E) (hS : IsUnit S) :
    Eq20 S ↔ ∃ c : ℂ, c ≠ 0 ∧ (c • S ∈ unitary (E →L[ℂ] E) ∨ IsSelfAdjoint (c • S)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hSub : Subsingleton (E →L[ℂ] E) := inferInstance
    constructor
    · intro _
      exact ⟨1, one_ne_zero, Or.inr (Subsingleton.elim _ _)⟩
    · intro _ X
      exact le_of_eq (congrArg norm (Subsingleton.elim _ _))
  · constructor
    · exact scaled_class_of_eq20 S hS
    · rintro ⟨c, hc, hU | hA⟩
      · exact (eq20_smul_iff S hS c hc).mp (eq20_unitary _ hU)
      · exact (eq20_smul_iff S hS c hc).mp (eq20_selfAdjoint _ hA)

end SeddikComparison
