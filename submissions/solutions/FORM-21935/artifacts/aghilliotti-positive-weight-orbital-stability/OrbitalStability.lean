import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

open Filter

namespace OrbitalStability

section Metric

variable {E : Type*} [MetricSpace E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma closed_graph_limit (T : E → E) (hT : IsClosed T.graph)
    {u : ℕ → E} {p x : E} (hu : Tendsto u atTop (nhds p))
    (hx : Tendsto (fun n => T (u n)) atTop (nhds x)) : T p = x := by
  exact hT.mem_of_tendsto (hu.prodMk_nhds hx) (Eventually.of_forall fun _ => rfl)

/-- The two constituent orbits identify the averaged limit without assuming that
 the averaged map has a closed graph. -/
theorem orbit_limit (T S : E → E) (hT : IsClosed T.graph)
    (q c₁ c₂ : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (hstep : ∀ x, dist (S x) (S (S x)) ≤ q * dist x (S x))
    (hstep₁ : ∀ x, dist (T x) (T (S x)) ≤ c₁ * dist x (S x))
    (hstep₂ : ∀ x, dist (T (T x)) (T (T (S x))) ≤ c₂ * dist x (S x))
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hcombine : ∀ {u : ℕ → E} {p : E}, Tendsto u atTop (nhds p) →
      Tendsto (fun n => T (u n)) atTop (nhds (T p)) →
      Tendsto (fun n => T (T (u n))) atTop (nhds (T (T p))) →
      Tendsto (fun n => S (u n)) atTop (nhds (S p)))
    (x : E) : ∃ p, S p = p ∧ Tendsto (fun n => S^[n] x) atTop (nhds p) ∧
      dist x p ≤ dist x (S x) / (1 - q) := by
  let u : ℕ → E := fun n => S^[n] x
  let R : ℝ := dist x (S x)
  have huS (n : ℕ) : u (n + 1) = S (u n) := by
    simp [u, Function.iterate_succ_apply']
  have hu_bound (n : ℕ) : dist (u n) (u (n + 1)) ≤ R * q ^ n := by
    induction n with
    | zero => simp [u, R]
    | succ n ih =>
      calc
        dist (u (n + 1)) (u (n + 1 + 1)) ≤ q * dist (u n) (u (n + 1)) := by
          rw [huS (n+1), huS n]
          exact hstep (u n)
        _ ≤ q * (R * q ^ n) := mul_le_mul_of_nonneg_left ih hq₀
        _ = R * q ^ (n + 1) := by rw [pow_succ]; ring
  have hv_bound (n : ℕ) : dist (T (u n)) (T (u (n + 1))) ≤ (c₁ * R) * q ^ n := by
    calc
      dist (T (u n)) (T (u (n + 1))) ≤ c₁ * dist (u n) (u (n + 1)) := by
        rw [huS n]
        exact hstep₁ (u n)
      _ ≤ c₁ * (R * q ^ n) := mul_le_mul_of_nonneg_left (hu_bound n) hc₁
      _ = (c₁ * R) * q ^ n := by ring
  have hw_bound (n : ℕ) : dist (T (T (u n))) (T (T (u (n + 1)))) ≤ (c₂ * R) * q ^ n := by
    calc
      dist (T (T (u n))) (T (T (u (n + 1)))) ≤ c₂ * dist (u n) (u (n + 1)) := by
        rw [huS n]
        exact hstep₂ (u n)
      _ ≤ c₂ * (R * q ^ n) := mul_le_mul_of_nonneg_left (hu_bound n) hc₂
      _ = (c₂ * R) * q ^ n := by ring
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q R hq hu_bound)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (c₁*R) hq hv_bound)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (c₂*R) hq hw_bound)
  have hpv := closed_graph_limit T hT hp hv
  have hvw := closed_graph_limit T hT hv hw
  have hs := hcombine hp (hpv ▸ hv) ((hpv.trans rfl) ▸ (hvw ▸ hw))
  have hshift : Tendsto (fun n => S (u n)) atTop (nhds p) := by
    convert hp.comp (tendsto_add_atTop_nat 1) using 1
    ext n
    exact (huS n).symm
  exact ⟨p, tendsto_nhds_unique hs hshift, hp,
    dist_le_of_le_geometric_of_tendsto₀ q R hq hu_bound hp⟩

end Metric

/-- A global residual estimate at a fixed point gives the approximate-sequence
part of well-posedness. -/
theorem residual_convergence {E : Type*} [MetricSpace E] (T : E → E)
    (p : E) (K : ℝ) (hbound : ∀ x, dist x p ≤ K * dist x (T x))
    (u : ℕ → E) (hres : Tendsto (fun n => dist (u n) (T (u n))) atTop (nhds 0)) :
    Tendsto u atTop (nhds p) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => hbound (u n))
  simpa using hres.const_mul K

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C : Set X} [CompleteSpace C]

/-- Quantitative stability for the source's weighted orbital inequality and (W1).
The map `S` is the indicated double average, which preserves a convex set. -/
theorem weak_convex_stability (T S : C → C) (hT : IsClosed T.graph)
    {lam γ β k : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (hsum : lam + γ ≤ 1)
    (hβ₀ : 0 ≤ β) (hβ : β < 1) (hk : k < 1)
    (hformula : ∀ x, (S x : X) = (1 - lam - γ) • (x : X) + lam • (T x : X) + γ • (T (T x) : X))
    (hweighted : ∀ x, lam * dist (T x) (T (S x)) + γ * dist (T (T x)) (T (T (S x))) ≤
      (lam + γ) * β * dist x (S x))
    (hW : ∀ x, dist (S x) (T x) ≤ k * dist x (T x))
    (x : C) : ∃ p, T p = p ∧ Tendsto (fun n => S^[n] x) atTop (nhds p) ∧
      dist x p ≤ ((1 + k) * dist x (T x)) / ((lam + γ) * (1 - β)) := by
  let q := 1 - lam - γ + (lam + γ) * β
  have hδ : 0 < (lam + γ) * (1 - β) := mul_pos (by linarith) (by linarith)
  have hden : 1 - q = (lam + γ) * (1 - β) := by unfold q; ring
  have hq₀ : 0 ≤ q := by
    unfold q
    exact add_nonneg (by linarith) (mul_nonneg (by linarith) hβ₀)
  have hq : q < 1 := by linarith
  have hstep (y : C) : dist (S y) (S (S y)) ≤ q * dist y (S y) := by
    let v₀ := (1 - lam - γ) • ((y : X) - (S y : X))
    let v₁ := lam • ((T y : X) - (T (S y) : X))
    let v₂ := γ • ((T (T y) : X) - (T (T (S y)) : X))
    have heq : (S y : X) - (S (S y) : X) = v₀ + v₁ + v₂ := by
      refine (congrArg₂ (· - ·) (hformula y) (hformula (S y))).trans ?_
      dsimp [v₀, v₁, v₂]
      simp only [smul_sub]
      abel
    rw [Subtype.dist_eq, dist_eq_norm]
    rw [heq]
    calc
      ‖v₀ + v₁ + v₂‖ ≤ ‖v₀‖ + ‖v₁‖ + ‖v₂‖ :=
        (norm_add_le (v₀ + v₁) v₂).trans (add_le_add_left (norm_add_le v₀ v₁) _)
      _ = (1 - lam - γ) * dist y (S y) + lam * dist (T y) (T (S y)) +
          γ * dist (T (T y)) (T (T (S y))) := by
        simp only [v₀, v₁, v₂, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ 1 - lam - γ by linarith), abs_of_pos hlam, abs_of_pos hγ]
        simp only [Subtype.dist_eq, dist_eq_norm]
      _ ≤ q * dist y (S y) := by
        unfold q
        rw [add_mul]
        linarith [hweighted y]
  let c₁ := (lam + γ) * β / lam
  let c₂ := (lam + γ) * β / γ
  have hc₁ : 0 ≤ c₁ := div_nonneg (mul_nonneg (by linarith) hβ₀) hlam.le
  have hc₂ : 0 ≤ c₂ := div_nonneg (mul_nonneg (by linarith) hβ₀) hγ.le
  have hstep₁ (y : C) : dist (T y) (T (S y)) ≤ c₁ * dist y (S y) := by
    unfold c₁
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hlam).mpr (by
      linarith [hweighted y, mul_nonneg hγ.le (dist_nonneg (x := T (T y)) (y := T (T (S y))))])
  have hstep₂ (y : C) : dist (T (T y)) (T (T (S y))) ≤ c₂ * dist y (S y) := by
    unfold c₂
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hγ).mpr (by
      linarith [hweighted y, mul_nonneg hlam.le (dist_nonneg (x := T y) (y := T (S y)))])
  have hcombine {u : ℕ → C} {p : C} (hu : Tendsto u atTop (nhds p))
      (hv : Tendsto (fun n => T (u n)) atTop (nhds (T p)))
      (hw : Tendsto (fun n => T (T (u n))) atTop (nhds (T (T p)))) :
      Tendsto (fun n => S (u n)) atTop (nhds (S p)) := by
    apply tendsto_subtype_rng.mpr
    have ha := (tendsto_subtype_rng.mp hu).const_smul (1 - lam - γ)
    have hb := (tendsto_subtype_rng.mp hv).const_smul lam
    have hc := (tendsto_subtype_rng.mp hw).const_smul γ
    simpa only [hformula] using (ha.add hb).add hc
  obtain ⟨p, hp, hconv, hdist⟩ := orbit_limit T S hT q c₁ c₂ hq₀ hq hstep hstep₁ hstep₂ hc₁ hc₂ hcombine x
  have hfix : T p = p := by
    have hh := hW p
    rw [hp] at hh
    exact (dist_eq_zero.mp (by nlinarith [dist_nonneg (x := p) (y := T p)])).symm
  have hres : dist x (S x) ≤ (1 + k) * dist x (T x) := calc
    dist x (S x) ≤ dist x (T x) + dist (T x) (S x) := dist_triangle _ _ _
    _ ≤ (1 + k) * dist x (T x) := by rw [dist_comm (T x) (S x)]; linarith [hW x]
  refine ⟨p, hfix, hconv, ?_⟩
  rw [← hden]
  exact hdist.trans (div_le_div_of_nonneg_right hres (by linarith))

end Banach

/-- A nonnegative second term cannot survive the strong decreasing condition
at arbitrarily small first weights. -/
lemma small_weights (A B : ℝ) (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → t * B + (1 - t) * A ≤ 0) : A = 0 := by
  by_contra! hne
  have ha : 0 < A := lt_of_le_of_ne hA (Ne.symm hne)
  have hd : 0 < 2 * (A + |B|) := by linarith [abs_nonneg B]
  let t := A / (2 * (A + |B|))
  have ht₀ : 0 < t := div_pos ha hd
  have ht₁ : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith [abs_nonneg B])
  have hmul : t * (A + |B|) = A / 2 := by
    unfold t
    field_simp
  have hb := mul_le_mul_of_nonneg_left (neg_abs_le B) ht₀.le
  nlinarith [h t ht₀ ht₁]

section Hilbert

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {C : Set E}

/-- The source's exact strong decreasing condition yields unique solvability
and a global residual bound of one without a graph-closedness assumption. -/
theorem strong_decreasing_stability (T : C → C) (x₀ : C)
    (hstrong : ∀ x y : C, ∀ t : ℝ, 0 < t → t ≤ 1 →
      t * RCLike.re (inner 𝕜 ((x : E) - y) ((T x : E) - T y)) +
        (1 - t) * (‖(x : E) - y‖ * ‖(T (T x) : E) - T (T y)‖) ≤ 0) :
    ∃ p : C, T p = p ∧ (∀ y, T y = y → y = p) ∧
      (∀ x : C, dist x p ≤ dist x (T x)) := by
  have htwo (x y : C) : T (T x) = T (T y) := by
    by_cases hxy : x = y
    · rw [hxy]
    have hx : 0 < ‖(x : E) - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.val_injective.ne hxy))
    have hm := small_weights _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hstrong x y)
    have hzero : ‖(T (T x) : E) - T (T y)‖ = 0 :=
      (mul_eq_zero.mp hm).resolve_left hx.ne'
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hzero))
  let p := T (T x₀)
  have hp : T p = p := htwo (T x₀) x₀
  refine ⟨p, hp, ?_, ?_⟩
  · intro y hy
    simpa [hy, p] using htwo y x₀
  · intro x
    have hdec : RCLike.re (inner 𝕜 ((x : E) - p) ((T x : E) - p)) ≤ 0 := by
      simpa [hp] using hstrong x p 1 (by norm_num) le_rfl
    have hsq := norm_sub_sq (𝕜 := 𝕜) ((x : E) - p) ((T x : E) - p)
    rw [show ((x : E) - p) - ((T x : E) - p) = (x : E) - T x by abel] at hsq
    simp only [Subtype.dist_eq, dist_eq_norm]
    by_contra! hlt
    have hplus : 0 < ‖(x : E) - p‖ + ‖(x : E) - T x‖ := by
      linarith [norm_nonneg ((x : E) - T x)]
    nlinarith [mul_pos (sub_pos.mpr hlt) hplus, sq_nonneg ‖(T x : E) - p‖]

end Hilbert



/-- Well-posedness of the original equation, including its uniqueness
requirement and all sequences of vanishing original residuals. -/
def WellPosedEquation {E : Type*} [MetricSpace E] (T : E → E) : Prop :=
  ∃ p, T p = p ∧ (∀ q, T q = q → q = p) ∧
    ∀ u : ℕ → E, Tendsto (fun n => dist (u n) (T (u n))) atTop (nhds 0) →
      Tendsto u atTop (nhds p)

theorem wellposed_iff_unique {E : Type*} [MetricSpace E] (T : E → E) (K : ℝ)
    (stable : ∀ x, ∃ q, T q = q ∧ dist x q ≤ K * dist x (T x)) :
    WellPosedEquation T ↔ ∃! p, T p = p := by
  constructor
  · rintro ⟨p, hp, unique, _⟩
    exact ⟨p, hp, unique⟩
  · rintro ⟨p, hp, unique⟩
    refine ⟨p, hp, unique, ?_⟩
    refine residual_convergence T p K (fun x => ?_)
    obtain ⟨q, hq, bound⟩ := stable x
    simpa only [unique q hq] using bound

section ExactSharpness

noncomputable def scalarMap (t x : ℝ) : ℝ := t * x

noncomputable def scalarAverage (t l g x : ℝ) : ℝ :=
  (1-l-g)*x + l*scalarMap t x + g*scalarMap t (scalarMap t x)

noncomputable def scalarBeta (t g : ℝ) : ℝ := (1-g)*t+g*t^2

theorem scalar_beta_range {t g : ℝ} (ht : 0 < t) (hti : t < 1)
    (hg : 0 < g) (hgi : g < 1) : 0 < scalarBeta t g ∧ scalarBeta t g < 1 := by
  unfold scalarBeta
  have hpos : 0 < (1-g)*t := mul_pos (sub_pos.mpr hgi) ht
  have hnonneg : 0 ≤ g*t^2 := mul_nonneg hg.le (sq_nonneg t)
  have hdiff : 0 < g*t*(1-t) := mul_pos (mul_pos hg ht) (sub_pos.mpr hti)
  constructor <;> nlinarith

theorem scalar_k_range {t g : ℝ} (ht : 0 < t) (hti : t < 1)
    (hg : 0 < g) (hgi : g < 1) : 0 ≤ g*t ∧ g*t < 1 := by
  refine ⟨(mul_pos hg ht).le, ?_⟩
  calc
    g*t ≤ g*1 := mul_le_mul_of_nonneg_left hti.le hg.le
    _ < 1 := by simpa using hgi

private theorem scalar_dist {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    dist (scalarMap t x) (scalarMap t y) = t*dist x y := by
  rw [Real.dist_eq, Real.dist_eq]
  unfold scalarMap
  rw [← mul_sub, abs_mul, abs_of_nonneg ht]

/-- The source's weighted orbital inequality holds for every admissible
first weight with the same fixed second weight and beta. -/
theorem scalar_weighted_bound {t g : ℝ} (ht : 0 < t) (hti : t < 1)
    (hg : 0 < g) {l : ℝ} (_hl : 0 < l) (hside : l+g ≤ 1) (x : ℝ) :
    l * dist (scalarMap t x) (scalarMap t (scalarAverage t l g x)) +
      g * dist (scalarMap t (scalarMap t x))
          (scalarMap t (scalarMap t (scalarAverage t l g x))) ≤
      (l+g)*scalarBeta t g*dist x (scalarAverage t l g x) := by
  rw [scalar_dist ht.le, scalar_dist ht.le, scalar_dist ht.le]
  have hpos : 0 ≤ g*t*(1-t)*(1-l-g) :=
    mul_nonneg (mul_nonneg (mul_nonneg hg.le ht.le) (sub_nonneg.mpr hti.le)) (by linarith)
  have hcoef : l*t+g*t^2 ≤ (l+g)*scalarBeta t g := by
    unfold scalarBeta
    nlinarith
  calc
    _ = (l*t+g*t^2)*dist x (scalarAverage t l g x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef dist_nonneg

theorem scalar_w1_eq {t g : ℝ} (ht : 0 < t) (hti : t < 1) (hg : 0 < g) (x : ℝ) :
    dist (scalarAverage t (1-g) g x) (scalarMap t x) =
      (g*t)*dist x (scalarMap t x) := by
  simp only [Real.dist_eq, scalarAverage, scalarMap]
  rw [show (1-(1-g)-g)*x + (1-g)*(t*x) + g*(t*(t*x)) - t*x =
      (-(g*t*(1-t)))*x by ring]
  rw [show x-t*x = (1-t)*x by ring, abs_mul, abs_mul, abs_neg]
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hg.le ht.le) (sub_nonneg.mpr hti.le)),
      abs_of_nonneg (sub_nonneg.mpr hti.le)]
  ring

theorem scalar_residual_eq {t g : ℝ} (ht : 0 < t) (hti : t < 1) (hg : 0 < g)
    (hgi : g < 1) (x : ℝ) :
    dist x 0 = ((1+g*t)/(((1-g)+g)*(1-scalarBeta t g)))*dist x (scalarMap t x) := by
  simp only [Real.dist_eq, sub_zero, scalarMap]
  rw [show x-t*x = (1-t)*x by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hti.le)]
  have hb := (scalar_beta_range ht hti hg hgi).2
  have hd : ((1-g)+g)*(1-scalarBeta t g) ≠ 0 := by
    have h : (1-g)+g = 1 := by ring
    rw [h, one_mul]
    exact (sub_pos.mpr hb).ne'
  field_simp [hd]
  unfold scalarBeta
  ring

theorem scalar_fixed_unique {t : ℝ} (hti : t < 1) (x : ℝ) :
    scalarMap t x = x ↔ x = 0 := by
  unfold scalarMap
  constructor
  · intro h
    have hz : (1-t)*x = 0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr hti).ne'
  · intro h
    rw [h, mul_zero]

theorem scalar_closed_graph (t : ℝ) : IsClosed (scalarMap t).graph :=
  (show Continuous (scalarMap t) by unfold scalarMap; fun_prop).isClosed_graph

private def zeroMap (_ : ℝ) : ℝ := 0

theorem zero_strong_decreasing (x y t : ℝ) :
    t * inner ℝ (x-y) (zeroMap x-zeroMap y) +
      (1-t) * (‖x-y‖ * ‖zeroMap (zeroMap x)-zeroMap (zeroMap y)‖) ≤ 0 := by
  simp [zeroMap]

theorem zero_constituent_differences (x sx : ℝ) :
    dist (zeroMap x) (zeroMap sx) = 0 ∧
      dist (zeroMap (zeroMap x)) (zeroMap (zeroMap sx)) = 0 := by
  simp [zeroMap]

/-- Equation (7) at the admissible witnesses beta = 1 and gamma = 1/2. -/
theorem zero_quadratic_at_positive_weight (l x : ℝ)
    (_hl : 0 < l) (_hside : l+(1/2 : ℝ) ≤ 1) :
    0 < (1/2 : ℝ) ∧ (1/2 : ℝ) ≤ (1+1^2 : ℝ)⁻¹ ∧
    l^2 * dist (zeroMap x) (zeroMap ((1-l-1/2)*x))^2 +
      (1/2 : ℝ)^2 * dist (zeroMap (zeroMap x))
        (zeroMap (zeroMap ((1-l-1/2)*x)))^2 ≤
      (l+(1/2 : ℝ))^2 * 1^2 * dist x ((1-l-1/2)*x)^2 := by
  norm_num [zeroMap]
  positivity

theorem zero_closed_graph : IsClosed zeroMap.graph :=
  (show Continuous zeroMap by unfold zeroMap; fun_prop).isClosed_graph

theorem zero_residual_eq (x : ℝ) : dist x 0 = dist x (zeroMap x) := rfl

end ExactSharpness
end OrbitalStability
