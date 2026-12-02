import Mathlib

/-!
# Conjecture 26 of Vempala's algorithmic convex geometry survey is false

Source: S. S. Vempala, *Recent progress and open problems in algorithmic convex geometry*,
FSTTCS 2010, LIPIcs 8, 42-64 (catalog id FORM-20128), Section 3.4, Conjecture 26:

> Let f be a logconcave density function and P be any partition of ℝⁿ such that each part is convex.
> Then there exists a constant C such that `∑_P σ_f(P)² π_f(P) ≤ C σ_f²`, where σ_f² is the largest
> variance of f along any direction and σ_f(P)² is the largest variance of f restricted to the set P.

The constant has to be universal: the source says that the conjecture implies the KLS conjecture and
that it holds with `C = 1` for Gaussians.

Main results of this file.

* `conjecture26_false` : no universal constant works, already for finite partitions.
* `conjecture26Cuts_false` : the same for isotropic densities and partitions made by finitely many
  successive hyperplane cuts (the partitions that localization produces).
* `weightedVar_lower` : in every dimension `n ≥ 2` the best constant is at least `(log ⌊n/2⌋)² / 12`.
* `leeVempalaQuestion_false` : negative answer to the question that closes Section 3.3 of Lee and
  Vempala, *The Kannan-Lovász-Simonovits conjecture* (2018): almost all of the mass can be carried by
  parts whose variance is as large as we want.

The density is the product of `n` centred exponential densities. The partition compares the sums
`x₀ + x₁`, `x₂ + x₃`, ... one after the other with a threshold `T - 2 ≈ log n`. On the piece where
`x_a + x_b ≥ T - 2`, the difference `x_a - x_b` is uniform on an interval of length `≥ 2T` given the
sum, so its variance is of order `T²`; with `m ≫ e^T` pairs almost every point lies in such a piece.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace AlgConvexGeom

/-! ### The one- and two-dimensional estimates -/

/-- One-dimensional density: the exponential law with rate 1, shifted so that its mean is `0`. -/
noncomputable def g (t : ℝ) : ℝ := if -1 ≤ t then Real.exp (-(t + 1)) else 0

lemma g_nonneg (t : ℝ) : 0 ≤ g t := by
  unfold g; split_ifs <;> positivity

@[fun_prop]
lemma measurable_g : Measurable g := by
  unfold g
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

/-- The law with density `g`. -/
noncomputable def ν : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (g t)

lemma lintegral_ν (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ t, h t ∂ν = ∫⁻ t, ENNReal.ofReal (g t) * h t := by
  unfold ν
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hh]
  rfl

/-- pushing `ν` back to `gammaMeasure`/`expMeasure`: `ν` is the image of the rate-1 exponential law under `t ↦ t - 1`. -/
lemma ν_eq_map : ν = (expMeasure 1).map (fun t => t - 1) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  unfold ν expMeasure gammaMeasure
  rw [withDensity_apply _ hs, withDensity_apply _ (by measurability)]
  rw [← lintegral_indicator hs, ← lintegral_indicator (by measurability)]
  rw [← lintegral_sub_right_eq_self _ (1:ℝ)]
  refine lintegral_congr fun t => ?_
  have : gammaPDF 1 1 t = ENNReal.ofReal (g (t - 1)) := by
    have := exponentialPDF_eq 1 t
    unfold exponentialPDF exponentialPDFReal at this
    unfold gammaPDF
    rw [this]
    unfold g
    simp
  simp only [indicator, mem_preimage, this]
  rfl

instance : IsProbabilityMeasure ν := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [ν_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

lemma integral_ν (h : ℝ → ℝ) :
    ∫ t, h t ∂ν = ∫ t in Ioi (0:ℝ), Real.exp (-t) * h (t - 1) := by
  unfold ν
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  rw [← integral_sub_right_eq_self _ (1:ℝ), ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [indicator, mem_Ici, g, smul_eq_mul]
  by_cases h : 0 ≤ t
  · simp [h, ENNReal.toReal_ofReal (Real.exp_pos (-t)).le]
  · simp [h]

lemma integrable_ν_iff (h : ℝ → ℝ) :
    Integrable h ν ↔ IntegrableOn (fun t => Real.exp (-t) * h (t - 1)) (Ioi 0) := by
  unfold ν
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  rw [← integrableOn_Ici_iff_integrableOn_Ioi, ← integrable_indicator_iff measurableSet_Ici]
  rw [← (measurePreserving_sub_right (volume : Measure ℝ) 1).integrable_comp_emb (MeasurableEquiv.subRight (1:ℝ)).measurableEmbedding]
  refine integrable_congr (ae_of_all _ fun t => ?_)
  simp only [Function.comp, ENNReal.toReal_ofReal (g_nonneg _), indicator, mem_Ici, smul_eq_mul]
  by_cases h : 0 ≤ t <;> simp [g, h]

lemma intOn (k : ℕ) : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ k) (Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := (k:ℝ) + 1) (by positivity)
  simpa using this

lemma intVal (k : ℕ) : ∫ t in Ioi (0:ℝ), Real.exp (-t) * t ^ k = k.factorial := by
  have := Real.Gamma_eq_integral (s := (k:ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at this
  rw [this]
  simp

lemma memLp_id_ν : MemLp (id : ℝ → ℝ) 2 ν := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  rw [integrable_ν_iff]
  have h := ((intOn 2).sub ((intOn 1).const_mul 2)).add (intOn 0)
  refine h.congr (ae_of_all _ fun t => ?_)
  simp; ring

lemma mean_ν : ∫ t, t ∂ν = 0 := by
  rw [integral_ν]
  have : ∀ t : ℝ, Real.exp (-t) * (t - 1) = Real.exp (-t) * t ^ 1 - Real.exp (-t) * t ^ 0 := by
    intro t; ring
  simp_rw [this]
  rw [integral_sub (intOn 1) (intOn 0), intVal, intVal]
  simp

lemma variance_ν : Var[id; ν] = 1 := by
  rw [variance_of_integral_eq_zero (by fun_prop) (by simpa using mean_ν)]
  simp only [id]
  rw [integral_ν]
  have : ∀ t : ℝ, Real.exp (-t) * (t - 1) ^ 2
      = (Real.exp (-t) * t ^ 2 - 2 * (Real.exp (-t) * t ^ 1)) + Real.exp (-t) * t ^ 0 := by
    intro t; ring
  simp_rw [this]
  have h21 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ 2 - 2 * (Real.exp (-t) * t ^ 1)) (Ioi 0) :=
    (intOn 2).sub ((intOn 1).const_mul 2)
  rw [integral_add h21 (intOn 0),
    integral_sub (intOn 2) ((intOn 1).const_mul 2), integral_const_mul, intVal, intVal, intVal]
  norm_num [Nat.factorial]

/-- inner one-dimensional integral -/
lemma inner_bound (T s m : ℝ) (hT : 0 ≤ T) (hs : T ≤ s) :
    ENNReal.ofReal (T ^ 2 / 3) * ENNReal.ofReal s
      ≤ ∫⁻ u in Icc (-1) (s - 1), ENNReal.ofReal ((2 * u + 2 - s - m) ^ 2) := by
  have hs0 : 0 ≤ s := hT.trans hs
  rw [← ofReal_integral_eq_lintegral_ofReal, ← ENNReal.ofReal_mul (by positivity)]
  · apply ENNReal.ofReal_le_ofReal
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hd : ∀ u ∈ uIcc (-1) (s - 1), HasDerivAt (fun u : ℝ => (2 * u + 2 - s - m) ^ 3 / 6)
        ((2 * u + 2 - s - m) ^ 2) u := by
      intro u _
      have h1 : HasDerivAt (fun u : ℝ => 2 * u + 2 - s - m) 2 u := by
        simpa using (((hasDerivAt_id u).const_mul 2).add_const (2:ℝ)).sub_const s |>.sub_const m
      have h2 := (h1.pow 3).div_const 6
      convert h2 using 1
      norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      apply Continuous.intervalIntegrable; fun_prop)]
    have : T ^ 2 ≤ s ^ 2 := by gcongr
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 this), mul_nonneg hs0 (sq_nonneg m)]
  · exact (Continuous.integrableOn_Icc (by fun_prop))
  · exact ae_of_all _ fun u => by positivity

/-- The key two-dimensional estimate. -/
lemma pair_bound (T m : ℝ) (hT : 0 ≤ T) :
    ENNReal.ofReal (T ^ 2 / 3) * ∫⁻ u, ∫⁻ v, (if T - 2 ≤ u + v then 1 else 0) ∂ν ∂ν
      ≤ ∫⁻ u, ∫⁻ v, (if T - 2 ≤ u + v then ENNReal.ofReal ((u - v - m) ^ 2) else 0) ∂ν ∂ν := by
  have key : ∀ F : ℝ → ℝ → ℝ≥0∞, Measurable (fun p : ℝ × ℝ => F p.1 p.2) →
      ∫⁻ u, ∫⁻ v, (if T - 2 ≤ u + v then F u v else 0) ∂ν ∂ν
        = ∫⁻ s in Ici T, ENNReal.ofReal (Real.exp (-s)) *
            ∫⁻ u in Icc (-1) (s - 1), F u (s - 2 - u) := by
    intro F hF
    have hset : MeasurableSet {p : ℝ × ℝ | T - 2 ≤ p.1 + p.2} :=
      measurableSet_le measurable_const (by fun_prop)
    have hm : Measurable (fun p : ℝ × ℝ => if T - 2 ≤ p.1 + p.2 then F p.1 p.2 else 0) :=
      Measurable.ite hset hF measurable_const
    rw [lintegral_ν _ (by exact hm.lintegral_prod_right')]
    have e1 : ∀ u : ℝ, ENNReal.ofReal (g u) * ∫⁻ v, (if T - 2 ≤ u + v then F u v else 0) ∂ν
        = ∫⁻ s, ENNReal.ofReal (g u) * (ENNReal.ofReal (g (s - 2 - u)) *
            (if T ≤ s then F u (s - 2 - u) else 0)) := by
      intro u
      have hmu : Measurable (fun v : ℝ => if T - 2 ≤ u + v then F u v else 0) :=
        hm.comp (by fun_prop : Measurable fun v : ℝ => (u, v))
      rw [lintegral_ν _ hmu, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_sub_right_eq_self _ (2 + u)]
      refine lintegral_congr fun s => ?_
      have h1 : s - (2 + u) = s - 2 - u := by ring
      have h2 : (T - 2 ≤ u + (s - 2 - u)) ↔ T ≤ s := by constructor <;> intro h <;> linarith
      simp only [h1, h2]
    simp_rw [e1]
    have hm2 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (g p.1) *
        (ENNReal.ofReal (g (p.2 - 2 - p.1)) * (if T ≤ p.2 then F p.1 (p.2 - 2 - p.1) else 0))) := by
      refine (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (g p.1)).mul
        ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (g (p.2 - 2 - p.1))).mul ?_)
      refine Measurable.ite (measurableSet_le measurable_const measurable_snd) ?_ measurable_const
      exact hF.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, p.2 - 2 - p.1))
    rw [lintegral_lintegral_swap hm2.aemeasurable, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun s => ?_
    by_cases hs : T ≤ s
    · rw [indicator_of_mem (by exact hs), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ Icc (-1) (s - 1)
      · rw [indicator_of_mem hu]
        obtain ⟨h1, h2⟩ := hu
        have h3 : -1 ≤ s - 2 - u := by linarith
        simp only [g, h1, h3, hs, ite_true]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
        congr 3; ring
      · rw [indicator_of_notMem hu]
        simp only [mem_Icc, not_and_or, not_le] at hu
        rcases hu with hu | hu
        · simp [g, not_le.2 hu]
        · have : ¬ (-1 ≤ s - 2 - u) := by linarith
          simp [g, this]
    · rw [indicator_of_notMem (by exact hs)]
      simp [hs]
  rw [key (fun _ _ => 1) (by fun_prop), key (fun u v => ENNReal.ofReal ((u - v - m) ^ 2)) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ici fun s hs => ?_
  rw [mul_left_comm]
  gcongr
  have hb := inner_bound T s m hT hs
  simp only [setLIntegral_const, Real.volume_Icc, one_mul]
  have e : (s - 1 - -1 : ℝ) = s := by ring
  rw [e]
  refine hb.trans (le_of_eq (lintegral_congr fun u => ?_))
  congr 2; ring

/-! ### Definitions -/

/-- `ℝⁿ` with its Euclidean norm and Lebesgue measure. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `f` is a logconcave probability density on `ℝⁿ`. -/
structure IsLogConcaveDensity {n : ℕ} (f : E n → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  logconcave : ∀ (x y : E n) (t : ℝ), 0 < t → t < 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)
  total : ∫⁻ x, ENNReal.ofReal (f x) = 1

/-- The probability measure `π_f` with density `f`. -/
noncomputable def law {n : ℕ} (f : E n → ℝ) : Measure (E n) :=
  volume.withDensity fun x => ENNReal.ofReal (f x)

/-- The largest variance of `μ` along any direction. -/
noncomputable def maxVar {n : ℕ} (μ : Measure (E n)) : ℝ≥0∞ :=
  ⨆ θ : Metric.sphere (0 : E n) 1, evariance (fun x => inner ℝ (θ : E n) x) μ

/-- Mean zero, identity covariance. -/
def IsIsotropic {n : ℕ} (μ : Measure (E n)) : Prop :=
  ∀ θ : E n, MemLp (fun x => inner ℝ θ x) 2 μ ∧ ∫ x, inner ℝ θ x ∂μ = 0 ∧
    variance (fun x => inner ℝ θ x) μ = ‖θ‖ ^ 2

/-- A partition of `ℝⁿ` into finitely many (measurable) convex parts. -/
structure IsConvexPartition {n k : ℕ} (P : Fin k → Set (E n)) : Prop where
  measurable : ∀ i, MeasurableSet (P i)
  convex : ∀ i, Convex ℝ (P i)
  disjoint : Pairwise fun i j => Disjoint (P i) (P j)
  cover : ⋃ i, P i = univ

/-- A finite sequence of hyperplane bisections, organised as a binary tree: at a node the current
piece is cut by the hyperplane `⟪θ, x⟫ = c` and the two pieces are cut further. -/
inductive CutTree (n : ℕ) where
  | leaf : CutTree n
  | node (θ : E n) (c : ℝ) (below above : CutTree n) : CutTree n

/-- The pieces of `K` produced by the bisections of a tree. -/
def CutTree.cells {n : ℕ} : CutTree n → Set (E n) → List (Set (E n))
  | .leaf, K => [K]
  | .node θ c l r, K => l.cells (K ∩ {x | inner ℝ θ x < c}) ++ r.cells (K ∩ {x | c ≤ inner ℝ θ x})

/-! ### The extremal density -/

/-- The product of `n` copies of the centred exponential density. -/
noncomputable def f₀ (n : ℕ) (x : E n) : ℝ := ∏ i, g (x i)

noncomputable def ρ (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => ν

instance (n : ℕ) : IsProbabilityMeasure (ρ n) := by unfold ρ; infer_instance

lemma lmarginal_prod {n : ℕ} (h : Fin n → ℝ → ℝ≥0∞) (hh : ∀ i, Measurable (h i))
    (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)] (s : Finset (Fin n)) (x : Fin n → ℝ) :
    (∫⋯∫⁻_s, (fun x => ∏ i, h i (x i)) ∂μ) x = (∏ i ∈ s, ∫⁻ t, h i t ∂μ i) * ∏ i ∈ sᶜ, h i (x i) := by
  classical
  have hm : Measurable fun x : Fin n → ℝ => ∏ i, h i (x i) :=
    Finset.measurable_prod _ fun i _ => (hh i).comp (measurable_pi_apply i)
  induction s using Finset.induction generalizing x with
  | empty => simp
  | insert i s hi ih =>
    rw [lmarginal_insert _ hm hi]
    simp_rw [ih]
    have hc : sᶜ = insert i (insert i s)ᶜ := by
      ext j; simp only [Finset.mem_compl, Finset.mem_insert]; by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    have hn : i ∉ (insert i s)ᶜ := by simp
    have : ∀ t : ℝ, ∏ j ∈ sᶜ, h j (Function.update x i t j)
        = h i t * ∏ j ∈ (insert i s)ᶜ, h j (x j) := by
      intro t
      rw [hc, Finset.prod_insert hn]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne]
      rintro rfl; exact hn hj
    simp_rw [this]
    rw [lintegral_const_mul _ ((hh i).mul_const _), lintegral_mul_const _ (hh i),
      Finset.prod_insert hi]
    ring

lemma lintegral_prod' {n : ℕ} (h : Fin n → ℝ → ℝ≥0∞) (hh : ∀ i, Measurable (h i))
    (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)] :
    ∫⁻ x, ∏ i, h i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ t, h i t ∂μ i := by
  rw [lintegral_eq_lmarginal_univ (0 : Fin n → ℝ), lmarginal_prod h hh]
  simp

lemma ρ_eq (n : ℕ) : ρ n = (volume : Measure (Fin n → ℝ)).withDensity
    fun x => ∏ i, ENNReal.ofReal (g (x i)) := by
  unfold ρ
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have : ∀ x : Fin n → ℝ, (univ.pi s).indicator (fun x => ∏ i, ENNReal.ofReal (g (x i))) x
      = ∏ i, (s i).indicator (fun t => ENNReal.ofReal (g t)) (x i) := by
    intro x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [indicator_of_mem (hx i (mem_univ i))]
    · rw [indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [this]
  rw [volume_pi, lintegral_prod' _ fun i => (by fun_prop : Measurable fun t => ENNReal.ofReal (g t)).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i)]
  rfl

lemma measurable_f₀ (n : ℕ) : Measurable (f₀ n) := by
  unfold f₀
  exact Finset.measurable_prod _ fun i _ => measurable_g.comp (by fun_prop)

lemma law_f₀ (n : ℕ) : law (f₀ n) = (ρ n).map (WithLp.toLp 2) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  ext s hs
  have hT : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → E n) := by fun_prop
  rw [Measure.map_apply hT hs, ρ_eq, withDensity_apply _ (hT hs)]
  unfold law
  rw [withDensity_apply _ hs]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).setLIntegral_comp_preimage hs
    (measurable_f₀ n).ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  simp only [f₀]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => g_nonneg _]

instance (n : ℕ) : IsProbabilityMeasure (law (f₀ n)) := by
  rw [law_f₀]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

lemma f₀_eq (n : ℕ) (x : E n) (hx : ∀ i, -1 ≤ x i) : f₀ n x = Real.exp (-∑ i, (x i + 1)) := by
  unfold f₀
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by simp [g, hx i]

lemma f₀_eq_zero (n : ℕ) (x : E n) (hx : ¬ ∀ i, -1 ≤ x i) : f₀ n x = 0 := by
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi])

theorem isLogConcaveDensity_f₀ (n : ℕ) : IsLogConcaveDensity (f₀ n) where
  measurable := measurable_f₀ n
  nonneg x := Finset.prod_nonneg fun i _ => g_nonneg _
  logconcave x y t h0 h1 := by
    have hnn : 0 ≤ f₀ n ((1 - t) • x + t • y) := Finset.prod_nonneg fun i _ => g_nonneg _
    by_cases hx : ∀ i, -1 ≤ x i
    · by_cases hy : ∀ i, -1 ≤ y i
      · rw [f₀_eq n x hx, f₀_eq n y hy, f₀_eq, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        · apply le_of_eq
          congr 1
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, ← neg_add, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
        · intro i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          nlinarith [hx i, hy i]
      · rw [f₀_eq_zero n y hy, Real.zero_rpow h0.ne', mul_zero]; exact hnn
    · rw [f₀_eq_zero n x hx, Real.zero_rpow (by linarith), zero_mul]; exact hnn
  total := by
    have : law (f₀ n) univ = 1 := measure_univ
    unfold law at this
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this

lemma inner_eq_sum {n : ℕ} (θ : E n) (x : Fin n → ℝ) :
    inner ℝ θ (WithLp.toLp 2 x : E n) = ∑ i, θ i * x i := by
  simp [PiLp.inner_apply, mul_comm]

theorem isIsotropic_f₀ (n : ℕ) : IsIsotropic (law (f₀ n)) := by
  intro θ
  have hT : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → E n) := by fun_prop
  have hin : Measurable (fun x : E n => inner ℝ θ x) := by fun_prop
  have hL : ∀ i, MemLp (fun t : ℝ => θ i * t) 2 ν := fun i => memLp_id_ν.const_mul (θ i)
  have hLi : ∀ i, MemLp (fun x : Fin n → ℝ => θ i * x i) 2 (ρ n) := fun i =>
    (hL i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => ν) i)
  have hsum : MemLp (fun x : Fin n → ℝ => ∑ i, θ i * x i) 2 (ρ n) :=
    memLp_finsetSum _ fun i _ => hLi i
  rw [law_f₀]
  refine ⟨?_, ?_, ?_⟩
  · rw [memLp_map_measure_iff hin.aestronglyMeasurable hT.aemeasurable]
    exact hsum.ae_eq (ae_of_all _ fun x => (inner_eq_sum θ x).symm)
  · rw [integral_map hT.aemeasurable hin.aestronglyMeasurable]
    simp_rw [inner_eq_sum]
    rw [integral_finsetSum _ fun i _ => (hLi i).integrable (by norm_num)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := (measurePreserving_eval (fun _ : Fin n => ν) i)
    have h2 : ∫ x, θ i * x i ∂(ρ n) = ∫ t, θ i * t ∂ν := by
      rw [← this.map_eq, integral_map this.measurable.aemeasurable (by fun_prop)]
      rfl
    rw [h2, integral_const_mul, mean_ν, mul_zero]
  · rw [variance_map hin.aemeasurable hT.aemeasurable]
    have : (fun x : E n => inner ℝ θ x) ∘ (WithLp.toLp 2 : (Fin n → ℝ) → E n)
        = ∑ i, fun x : Fin n → ℝ => (fun t : ℝ => θ i * t) (x i) := by
      ext x
      simp only [Function.comp, inner_eq_sum, Finset.sum_apply]
    rw [this]
    unfold ρ
    rw [variance_sum_pi hL, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Var[fun t : ℝ => θ i * t; ν] = θ i ^ 2 * Var[id; ν] := variance_const_mul (θ i) id ν
    rw [this, variance_ν]; simp

lemma maxVar_of_isotropic {n : ℕ} (μ : Measure (E n)) [IsFiniteMeasure μ] (h : IsIsotropic μ) :
    maxVar μ ≤ 1 := by
  refine iSup_le fun θ => ?_
  obtain ⟨h1, -, h3⟩ := h θ
  rw [← ofReal_variance h1, h3]
  simp

/-! ### General facts about trees of bisections -/

lemma halfspace_lt_meas {n : ℕ} (θ : E n) (c : ℝ) : MeasurableSet {x : E n | inner ℝ θ x < c} :=
  measurableSet_lt (by fun_prop) measurable_const

lemma halfspace_ge_meas {n : ℕ} (θ : E n) (c : ℝ) : MeasurableSet {x : E n | c ≤ inner ℝ θ x} :=
  measurableSet_le measurable_const (by fun_prop)

lemma cells_measurable {n : ℕ} (t : CutTree n) : ∀ K : Set (E n), MeasurableSet K →
    ∀ P ∈ t.cells K, MeasurableSet P := by
  induction t with
  | leaf => intro K hK P hP; simp [CutTree.cells] at hP; exact hP ▸ hK
  | node θ c l r hl hr =>
    intro K hK P hP
    simp only [CutTree.cells, List.mem_append] at hP
    rcases hP with hP | hP
    · exact hl _ (hK.inter (halfspace_lt_meas θ c)) P hP
    · exact hr _ (hK.inter (halfspace_ge_meas θ c)) P hP

lemma cells_convex {n : ℕ} (t : CutTree n) : ∀ K : Set (E n), Convex ℝ K →
    ∀ P ∈ t.cells K, Convex ℝ P := by
  induction t with
  | leaf => intro K hK P hP; simp [CutTree.cells] at hP; exact hP ▸ hK
  | node θ c l r hl hr =>
    intro K hK P hP
    simp only [CutTree.cells, List.mem_append] at hP
    have hlin : IsLinearMap ℝ fun x : E n => inner ℝ θ x :=
      ⟨fun x y => inner_add_right θ x y, fun a x => by simp [inner_smul_right]⟩
    rcases hP with hP | hP
    · exact hl _ (hK.inter (convex_halfSpace_lt hlin c)) P hP
    · exact hr _ (hK.inter (convex_halfSpace_ge hlin c)) P hP

lemma cells_subset {n : ℕ} (t : CutTree n) : ∀ K : Set (E n), ∀ P ∈ t.cells K, P ⊆ K := by
  induction t with
  | leaf => intro K P hP; simp [CutTree.cells] at hP; exact hP ▸ subset_rfl
  | node θ c l r hl hr =>
    intro K P hP
    simp only [CutTree.cells, List.mem_append] at hP
    rcases hP with hP | hP
    · exact (hl _ P hP).trans inter_subset_left
    · exact (hr _ P hP).trans inter_subset_left

lemma cells_disjoint {n : ℕ} (t : CutTree n) : ∀ K : Set (E n),
    (t.cells K).Pairwise fun P Q => Disjoint P Q := by
  induction t with
  | leaf => intro K; simp [CutTree.cells]
  | node θ c l r hl hr =>
    intro K
    simp only [CutTree.cells]
    rw [List.pairwise_append]
    refine ⟨hl _, hr _, fun P hP Q hQ => ?_⟩
    refine Disjoint.mono ((cells_subset l _ P hP).trans inter_subset_right)
      ((cells_subset r _ Q hQ).trans inter_subset_right) ?_
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd (show inner ℝ θ x < c from hx) (not_lt.2 (show c ≤ inner ℝ θ x from hx'))

lemma cells_cover {n : ℕ} (t : CutTree n) : ∀ K : Set (E n), ∀ x ∈ K, ∃ P ∈ t.cells K, x ∈ P := by
  induction t with
  | leaf => intro K x hx; exact ⟨K, by simp [CutTree.cells], hx⟩
  | node θ c l r hl hr =>
    intro K x hx
    simp only [CutTree.cells, List.mem_append]
    rcases lt_or_ge (inner ℝ θ x) c with h | h
    · obtain ⟨P, hP, hxP⟩ := hl (K ∩ {x | inner ℝ θ x < c}) x ⟨hx, h⟩
      exact ⟨P, Or.inl hP, hxP⟩
    · obtain ⟨P, hP, hxP⟩ := hr (K ∩ {x | c ≤ inner ℝ θ x}) x ⟨hx, h⟩
      exact ⟨P, Or.inr hP, hxP⟩

lemma cells_sum {n : ℕ} (μ : Measure (E n)) (t : CutTree n) : ∀ K : Set (E n),
    ((t.cells K).map fun P => μ P).sum = μ K := by
  induction t with
  | leaf => intro K; simp [CutTree.cells]
  | node θ c l r hl hr =>
    intro K
    simp only [CutTree.cells, List.map_append, List.sum_append, hl, hr]
    have : {x : E n | c ≤ inner ℝ θ x} = {x : E n | inner ℝ θ x < c}ᶜ := by
      ext x; simp
    rw [this, ← sdiff_eq]
    exact measure_inter_add_sdiff K (halfspace_lt_meas θ c)

/-- The cells of a tree of bisections of the whole space form a partition into convex parts. -/
theorem isConvexPartition_cells {n : ℕ} (t : CutTree n) :
    IsConvexPartition fun i : Fin (t.cells univ).length => (t.cells univ)[i] where
  measurable i := cells_measurable t univ MeasurableSet.univ _ (List.getElem_mem _)
  convex i := cells_convex t univ convex_univ _ (List.getElem_mem _)
  disjoint := by
    have h := List.pairwise_iff_getElem.1 (cells_disjoint t univ)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact h i j i.2 j.2 hlt
    · exact (h j i j.2 i.2 hlt).symm
  cover := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨P, hP, hx⟩ := cells_cover t univ x (mem_univ x)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩

/-! ### One piece -/

/-- Normal of the cutting hyperplane `x_a + x_b = c`. -/
noncomputable def cutDir {n : ℕ} (a b : Fin n) : E n :=
  EuclideanSpace.single a 1 + EuclideanSpace.single b 1

/-- The direction in which the piece is long. -/
noncomputable def longDir {n : ℕ} (a b : Fin n) : E n :=
  (√2)⁻¹ • (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)

lemma inner_cutDir {n : ℕ} (a b : Fin n) (x : E n) : inner ℝ (cutDir a b) x = x a + x b := by
  simp [cutDir, inner_add_left, EuclideanSpace.inner_single_left]

lemma inner_longDir {n : ℕ} (a b : Fin n) (x : E n) :
    inner ℝ (longDir a b) x = (√2)⁻¹ * (x a - x b) := by
  simp [longDir, inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]

lemma norm_longDir {n : ℕ} (a b : Fin n) (hab : a ≠ b) : ‖longDir a b‖ = 1 := by
  have h : ‖longDir a b‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_longDir]
    have h1 : longDir a b a = (√2)⁻¹ := by simp [longDir, hab]
    have h2 : longDir a b b = -(√2)⁻¹ := by simp [longDir, hab.symm]
    rw [h1, h2]
    have : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    linear_combination 2 * this
  nlinarith [norm_nonneg (longDir a b)]

/-- `A` does not depend on the coordinates `a` and `b`. -/
def Indep {n : ℕ} (A : Set (E n)) (a b : Fin n) : Prop :=
  ∀ (x : Fin n → ℝ) (s t : ℝ),
    (WithLp.toLp 2 (Function.update (Function.update x a s) b t) : E n) ∈ A ↔ (WithLp.toLp 2 x : E n) ∈ A

lemma piece_bound {n : ℕ} (A : Set (E n)) (hA : MeasurableSet A) (a b : Fin n) (hab : a ≠ b)
    (hind : Indep A a b) (T : ℝ) (hT : 0 ≤ T) (m : ℝ) :
    ENNReal.ofReal (T ^ 2 / 6) * law (f₀ n) (A ∩ {x | T - 2 ≤ inner ℝ (cutDir a b) x})
      ≤ ∫⁻ x in A ∩ {x | T - 2 ≤ inner ℝ (cutDir a b) x},
          ENNReal.ofReal ((inner ℝ (longDir a b) x - m) ^ 2) ∂(law (f₀ n)) := by
  classical
  set P : Set (E n) := A ∩ {x | T - 2 ≤ inner ℝ (cutDir a b) x} with hP
  have hPm : MeasurableSet P := hA.inter (halfspace_ge_meas _ _)
  have hTm : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → E n) := by fun_prop
  have hF : Measurable (fun x : E n => ENNReal.ofReal ((inner ℝ (longDir a b) x - m) ^ 2)) := by
    fun_prop
  rw [← lintegral_indicator_one hPm, ← lintegral_indicator hPm,
    ← lintegral_const_mul _ (measurable_one.indicator hPm), law_f₀,
    lintegral_map ((measurable_one.indicator hPm).const_mul _) hTm,
    lintegral_map (hF.indicator hPm) hTm]
  unfold ρ
  refine lintegral_le_of_lmarginal_le {a, b}
    (((measurable_one.indicator hPm).const_mul _).comp hTm) ((hF.indicator hPm).comp hTm) ?_
  intro x
  have hna : a ∉ ({b} : Finset (Fin n)) := by simpa using hab
  have hM1 : Measurable fun y : Fin n → ℝ => ENNReal.ofReal (T ^ 2 / 6) *
      P.indicator (1 : E n → ℝ≥0∞) (WithLp.toLp 2 y) :=
    ((measurable_one.indicator hPm).const_mul _).comp hTm
  have hM2 : Measurable fun y : Fin n → ℝ =>
      P.indicator (fun x : E n => ENNReal.ofReal ((inner ℝ (longDir a b) x - m) ^ 2)) (WithLp.toLp 2 y) :=
    (hF.indicator hPm).comp hTm
  rw [lmarginal_insert _ hM1 hna, lmarginal_insert _ hM2 hna]
  simp_rw [lmarginal_singleton]
  have hva : ∀ s t : ℝ, Function.update (Function.update x a s) b t a = s := by
    intro s t; rw [Function.update_of_ne hab, Function.update_self]
  have hvb : ∀ s t : ℝ, Function.update (Function.update x a s) b t b = t := by
    intro s t; rw [Function.update_self]
  by_cases hx : (WithLp.toLp 2 x : E n) ∈ A
  · have hmem : ∀ s t : ℝ, (WithLp.toLp 2 (Function.update (Function.update x a s) b t) : E n) ∈ P
        ↔ T - 2 ≤ s + t := by
      intro s t
      have hh : ∀ y : E n, y ∈ {x : E n | T - 2 ≤ inner ℝ (cutDir a b) x} ↔ T - 2 ≤ y a + y b :=
        fun y => by rw [← inner_cutDir]; rfl
      rw [hP, mem_inter_iff, hind x s t, hh]
      simp only [hva, hvb, hx, true_and]
    have h1 : ∀ s t : ℝ, ENNReal.ofReal (T ^ 2 / 6) * P.indicator (1 : E n → ℝ≥0∞)
        (WithLp.toLp 2 (Function.update (Function.update x a s) b t))
        = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (T ^ 2 / 3) *
          (if T - 2 ≤ s + t then 1 else 0) := by
      intro s t
      rw [← ENNReal.ofReal_mul (by norm_num)]
      have : T ^ 2 / 6 = 1 / 2 * (T ^ 2 / 3) := by ring
      rw [this]
      simp only [indicator, hmem, Pi.one_apply]
    have h2 : ∀ s t : ℝ, P.indicator (fun x : E n => ENNReal.ofReal ((inner ℝ (longDir a b) x - m) ^ 2))
        (WithLp.toLp 2 (Function.update (Function.update x a s) b t))
        = ENNReal.ofReal (1 / 2) *
          (if T - 2 ≤ s + t then ENNReal.ofReal ((s - t - √2 * m) ^ 2) else 0) := by
      intro s t
      simp only [indicator, hmem, inner_longDir, hva, hvb]
      split_ifs
      · rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h0 : (√2 : ℝ) ≠ 0 := by positivity
        field_simp
        rw [h2]
        ring
      · simp
    simp only [h1, h2]
    have hm1 : ∀ s : ℝ, Measurable fun t : ℝ => (if T - 2 ≤ s + t then (1 : ℝ≥0∞) else 0) := fun s =>
      Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_const
    have hc : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (T ^ 2 / 3) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    simp_rw [lintegral_const_mul' _ _ hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [mul_assoc]
    gcongr
    exact pair_bound T (√2 * m) hT
  · have hmem : ∀ s t : ℝ, (WithLp.toLp 2 (Function.update (Function.update x a s) b t) : E n) ∉ P := by
      intro s t h
      exact hx ((hind x s t).1 h.1)
    simp [hmem]

/-- A piece of positive mass cut off by `x_a + x_b ≥ T - 2` has variance at least `T²/6` in some
direction. -/
lemma maxVar_piece {n : ℕ} (A : Set (E n)) (hA : MeasurableSet A) (a b : Fin n) (hab : a ≠ b)
    (hind : Indep A a b) (T : ℝ) (hT : 0 ≤ T)
    (h0 : law (f₀ n) (A ∩ {x | T - 2 ≤ inner ℝ (cutDir a b) x}) ≠ 0) :
    ENNReal.ofReal (T ^ 2 / 6)
      ≤ maxVar ((law (f₀ n))[|A ∩ {x | T - 2 ≤ inner ℝ (cutDir a b) x}]) := by
  have hmem : longDir a b ∈ Metric.sphere (0 : E n) 1 := by simp [norm_longDir a b hab]
  refine le_iSup_of_le ⟨longDir a b, hmem⟩ ?_
  rw [evariance_eq_lintegral_ofReal]
  set m := ∫ x, inner ℝ (longDir a b) x ∂((law (f₀ n))[|A ∩ {x | T - 2 ≤ inner ℝ (cutDir a b) x}])
  have hb := piece_bound A hA a b hab hind T hT m
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (measure_ne_top _ _))).2 hb

/-! ### The comb -/

/-- Cut off `x_{a j} + x_{b j} ≥ T - 2` for one `j` after the other. -/
noncomputable def comb {n m : ℕ} (a b : Fin m → Fin n) (T : ℝ) : List (Fin m) → CutTree n
  | [] => .leaf
  | j :: js => .node (cutDir (a j) (b j)) (T - 2) (comb a b T js) .leaf

/-- Total mass of the pieces whose maximal variance is below `v`. -/
noncomputable def thinMass {n : ℕ} (μ : Measure (E n)) (v : ℝ≥0∞) (L : List (Set (E n))) : ℝ≥0∞ :=
  open Classical in (L.map fun P => if v ≤ maxVar (μ[|P]) then 0 else μ P).sum

lemma thinMass_append {n : ℕ} (μ : Measure (E n)) (v : ℝ≥0∞) (L M : List (Set (E n))) :
    thinMass μ v (L ++ M) = thinMass μ v L + thinMass μ v M := by
  simp [thinMass]

lemma thinMass_comb {n m : ℕ} (a b : Fin m → Fin n) (hab : ∀ j, a j ≠ b j)
    (hd : ∀ j k, j ≠ k → a j ≠ a k ∧ a j ≠ b k ∧ b j ≠ a k ∧ b j ≠ b k) (T : ℝ) (hT : 0 ≤ T)
    (js : List (Fin m)) : js.Nodup → ∀ K : Set (E n), MeasurableSet K →
      (∀ j ∈ js, Indep K (a j) (b j)) →
      thinMass (law (f₀ n)) (ENNReal.ofReal (T ^ 2 / 6)) ((comb a b T js).cells K)
        ≤ law (f₀ n) (K ∩ {x | ∀ j ∈ js, x (a j) + x (b j) < T - 2}) := by
  induction js with
  | nil =>
    intro _ K _ _
    simp only [comb, CutTree.cells, thinMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.not_mem_nil, false_imp_iff, implies_true, ofPred_true, inter_univ, add_zero]
    split_ifs <;> simp
  | cons j js ih =>
    intro hnd K hK hind
    rw [List.nodup_cons] at hnd
    simp only [comb, CutTree.cells]
    rw [thinMass_append]
    have h2 : thinMass (law (f₀ n)) (ENNReal.ofReal (T ^ 2 / 6))
        [K ∩ {x | T - 2 ≤ inner ℝ (cutDir (a j) (b j)) x}] = 0 := by
      simp only [thinMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ite_eq_left_iff]
      intro h
      by_contra h0
      exact h (maxVar_piece K hK _ _ (hab j) (hind j (by simp)) T hT h0)
    rw [h2, add_zero]
    refine (ih hnd.2 _ (hK.inter (halfspace_lt_meas _ _)) fun k hk => ?_).trans ?_
    · have hjk : j ≠ k := by rintro rfl; exact hnd.1 hk
      obtain ⟨h1, h2, h3, h4⟩ := hd j k hjk
      intro x s t
      have hh : ∀ y : E n, y ∈ {x : E n | inner ℝ (cutDir (a j) (b j)) x < T - 2}
          ↔ y (a j) + y (b j) < T - 2 := fun y => by rw [← inner_cutDir]; rfl
      rw [mem_inter_iff, mem_inter_iff, hind k (List.mem_cons_of_mem _ hk) x s t, hh, hh]
      simp [Function.update_of_ne, h1, h2, h3, h4]
    · refine measure_mono fun x hx => ⟨hx.1.1, ?_⟩
      intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · have := hx.1.2
        rwa [mem_ofPred_eq, inner_cutDir] at this
      · exact hx.2 k hk

lemma ν_Iio (T : ℝ) (hT : 0 ≤ T) : ν (Iio (T - 1)) = ENNReal.ofReal (1 - Real.exp (-T)) := by
  have h1 : ν (Iic (T - 1)) = ENNReal.ofReal (1 - Real.exp (-T)) := by
    rw [ν_eq_map, Measure.map_apply (by fun_prop) measurableSet_Iic]
    have hs : (fun t : ℝ => t - 1) ⁻¹' Iic (T - 1) = Iic T := by ext t; simp
    have hp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [hs, ← ofReal_cdf, cdf_expMeasure_eq one_pos]
    simp [hT]
  rw [← h1]
  have : ν ≪ volume := withDensity_absolutelyContinuous _ _
  exact measure_congr (Iio_ae_eq_Iic' (this (by simp)))

lemma ν_Iio_neg : ν (Iio (-1)) = 0 := by
  have := ν_Iio 0 le_rfl
  simpa using this

lemma mass_remainder {n m : ℕ} (a b : Fin m → Fin n) (ha : Function.Injective a) (T : ℝ) (hT : 0 ≤ T) :
    law (f₀ n) {x | ∀ j, x (a j) + x (b j) < T - 2} ≤ ENNReal.ofReal (Real.exp (-(m * Real.exp (-T)))) := by
  classical
  have hTm : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → E n) := by fun_prop
  have hms : MeasurableSet {x : E n | ∀ j, x (a j) + x (b j) < T - 2} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) measurable_const
  rw [law_f₀, Measure.map_apply hTm hms]
  set B : Set (Fin n → ℝ) := univ.pi fun i => if i ∈ range a then Iio (T - 1) else univ with hB
  have hae : ∀ᵐ x ∂(ρ n), ∀ i, -1 ≤ x i := by
    rw [ae_all_iff]
    intro i
    have hq := (measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving
    have : ∀ᵐ t ∂ν, -1 ≤ t := by
      rw [ae_iff]; simpa [← Iio_def] using ν_Iio_neg
    exact hq.ae this
  have hle : ρ n ((WithLp.toLp 2 : (Fin n → ℝ) → E n) ⁻¹' {x | ∀ j, x (a j) + x (b j) < T - 2}) ≤ ρ n B := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with x hx hmem
    intro i _
    by_cases hi : i ∈ range a
    · simp only [hi, ite_true]
      obtain ⟨j, rfl⟩ := hi
      have h1 : x (a j) + x (b j) < T - 2 := hmem j
      have h2 := hx (b j)
      exact mem_Iio.2 (by linarith)
    · simp [hi]
  refine hle.trans ?_
  rw [hB]
  unfold ρ
  rw [Measure.pi_pi]
  have : ∀ i : Fin n, ν (if i ∈ range a then Iio (T - 1) else univ)
      = if i ∈ Finset.univ.image a then ENNReal.ofReal (1 - Real.exp (-T)) else 1 := by
    intro i
    by_cases hi : i ∈ range a
    · have hi' : i ∈ Finset.univ.image a := by simpa using hi
      rw [ite_eq_left hi, ite_eq_left hi', ν_Iio T hT]
    · have hi' : i ∉ Finset.univ.image a := by simpa using hi
      rw [ite_eq_right hi, ite_eq_right hi', measure_univ]
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_image_of_injective _ ha,
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow]
  · apply ENNReal.ofReal_le_ofReal
    have h1 : 1 - Real.exp (-T) ≤ Real.exp (-Real.exp (-T)) := Real.one_sub_le_exp_neg _
    calc (1 - Real.exp (-T)) ^ m ≤ (Real.exp (-Real.exp (-T))) ^ m := by
          gcongr
          have : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          linarith
      _ = Real.exp (-(m * Real.exp (-T))) := by rw [← Real.exp_nat_mul]; congr 1; ring
  · have : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith

/-- **Main construction.** If `2m ≤ n`, then `m` successive hyperplane cuts of `ℝⁿ` leave at most
mass `exp(-m e^{-T})` in pieces all of whose directional variances are below `T²/6`. -/
theorem main_construction (n m : ℕ) (h : 2 * m ≤ n) (T : ℝ) (hT : 0 ≤ T) :
    ∃ t : CutTree n, thinMass (law (f₀ n)) (ENNReal.ofReal (T ^ 2 / 6)) (t.cells univ)
      ≤ ENNReal.ofReal (Real.exp (-(m * Real.exp (-T)))) := by
  set a : Fin m → Fin n := fun j => ⟨2 * j, by omega⟩ with ha
  set b : Fin m → Fin n := fun j => ⟨2 * j + 1, by omega⟩ with hb
  refine ⟨comb a b T (List.finRange m), ?_⟩
  refine (thinMass_comb a b ?_ ?_ T hT _ (List.nodup_finRange m) univ MeasurableSet.univ ?_).trans ?_
  · intro j hj; simp only [ha, hb, Fin.mk.injEq] at hj; omega
  · intro j k hjk
    have : (j : ℕ) ≠ k := fun hh => hjk (Fin.ext hh)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ha, hb, ne_eq, Fin.mk.injEq] <;> omega
  · intro j _ x s t; simp
  · refine le_trans (le_of_eq ?_) (mass_remainder a b ?_ T hT)
    · simp
    · intro j k hjk; simp only [ha, Fin.mk.injEq] at hjk; exact Fin.ext (by omega)

/-- Weighted sum of the maximal variances of the pieces. -/
noncomputable def weightedVar {n : ℕ} (μ : Measure (E n)) (L : List (Set (E n))) : ℝ≥0∞ :=
  (L.map fun P => maxVar (μ[|P]) * μ P).sum

lemma weightedVar_add {n : ℕ} (μ : Measure (E n)) (v : ℝ≥0∞) (L : List (Set (E n))) :
    v * (L.map fun P => μ P).sum ≤ weightedVar μ L + v * thinMass μ v L := by
  classical
  induction L with
  | nil => simp
  | cons P L ih =>
    simp only [weightedVar, thinMass, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    have : v * μ P ≤ maxVar (μ[|P]) * μ P + v * (if v ≤ maxVar (μ[|P]) then 0 else μ P) := by
      split_ifs with hv
      · exact le_add_right (by gcongr)
      · exact le_add_left le_rfl
    calc _ ≤ _ := add_le_add this ih
      _ = _ := by ring

/-- **Quantitative lower bound.** In every dimension `n ≥ 2` there are an isotropic logconcave
density and a partition of `ℝⁿ` by successive hyperplane cuts whose weighted variance is at least
`(log ⌊n/2⌋)² / 12`, although `σ_f² ≤ 1`. -/
theorem weightedVar_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ t : CutTree n, ENNReal.ofReal (Real.log (n / 2 : ℕ) ^ 2 / 12)
      ≤ weightedVar (law (f₀ n)) (t.cells univ) := by
  set m := n / 2 with hm
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hT : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  obtain ⟨t, ht⟩ := main_construction n m (by omega) (Real.log m) hT
  refine ⟨t, ?_⟩
  set v := ENNReal.ofReal (Real.log m ^ 2 / 6) with hv
  have h1 := weightedVar_add (law (f₀ n)) v (t.cells univ)
  rw [cells_sum, measure_univ, mul_one] at h1
  have he : (m : ℝ) * Real.exp (-Real.log m) = 1 := by
    rw [Real.exp_neg, Real.exp_log hm0]; exact mul_inv_cancel₀ hm0.ne'
  rw [he] at ht
  have h2 : thinMass (law (f₀ n)) v (t.cells univ) ≤ ENNReal.ofReal (1 / 2) := by
    refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.exp_neg]
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [one_div]
    gcongr
  have h3 : v * thinMass (law (f₀ n)) v (t.cells univ) ≤ ENNReal.ofReal (Real.log m ^ 2 / 12) := by
    calc _ ≤ v * ENNReal.ofReal (1 / 2) := by gcongr
      _ = _ := by rw [hv, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have h4 : v = ENNReal.ofReal (Real.log m ^ 2 / 12) + ENNReal.ofReal (Real.log m ^ 2 / 12) := by
    rw [hv, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have h5 : ENNReal.ofReal (Real.log m ^ 2 / 12) + ENNReal.ofReal (Real.log m ^ 2 / 12)
      ≤ weightedVar (law (f₀ n)) (t.cells univ) + ENNReal.ofReal (Real.log m ^ 2 / 12) := by
    rw [← h4]; exact h1.trans (by gcongr)
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h5

/-! ### The published statements -/

/-- **Conjecture 26** of S. Vempala, *Recent progress and open problems in algorithmic convex
geometry* (FSTTCS 2010): there is a universal `C` such that for every logconcave density `f` and
every partition of `ℝⁿ` into convex parts, `∑_P σ_f(P)² π_f(P) ≤ C σ_f²`. -/
def Conjecture26 : Prop :=
  ∃ C : ℝ≥0, ∀ (n : ℕ) (f : E n → ℝ), IsLogConcaveDensity f →
    ∀ (k : ℕ) (P : Fin k → Set (E n)), IsConvexPartition P →
      ∑ i, maxVar ((law f)[|P i]) * law f (P i) ≤ C * maxVar (law f)

/-- The same conjecture for partitions produced by localization (successive hyperplane cuts) of
isotropic densities only. -/
def Conjecture26Cuts : Prop :=
  ∃ C : ℝ≥0, ∀ (n : ℕ) (f : E n → ℝ), IsLogConcaveDensity f → IsIsotropic (law f) →
    ∀ t : CutTree n, weightedVar (law f) (t.cells univ) ≤ C * maxVar (law f)

/-- The question closing Section 3.3 of Lee and Vempala, *The Kannan–Lovász–Simonovits conjecture*
(2018): for a partition of an isotropic logconcave density by hyperplanes, is there always a subset
`Q` of the parts with `p(Q) ≥ c` and `Var(P) ≤ C` for every `P ∈ Q`? -/
def LeeVempalaQuestion : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ≥0, ∀ (n : ℕ) (f : E n → ℝ), IsLogConcaveDensity f → IsIsotropic (law f) →
    ∀ t : CutTree n, ∃ Q : Finset (Fin (t.cells univ).length),
      ENNReal.ofReal c ≤ ∑ i ∈ Q, law f (t.cells univ)[i] ∧
        ∀ i ∈ Q, maxVar ((law f)[|(t.cells univ)[i]]) ≤ C

theorem conjecture26Cuts_false : ¬ Conjecture26Cuts := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (√(12 * (C + 1))))
  have hm0 : (0 : ℝ) < m := (Real.exp_pos _).trans hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  obtain ⟨t, ht⟩ := weightedVar_lower (2 * m) (by omega)
  have h1 := hC (2 * m) (f₀ (2 * m)) (isLogConcaveDensity_f₀ _) (isIsotropic_f₀ _) t
  have h2 : (C : ℝ≥0∞) * maxVar (law (f₀ (2 * m))) ≤ C := by
    calc _ ≤ (C : ℝ≥0∞) * 1 := by gcongr; exact maxVar_of_isotropic _ (isIsotropic_f₀ _)
      _ = C := mul_one _
  have h3 := ht.trans (h1.trans h2)
  rw [Nat.mul_div_cancel_left m (by norm_num)] at h3
  have h4 : √(12 * (C + 1)) < Real.log m := (Real.lt_log_iff_exp_lt hm0).2 hm
  have h5 : (12 * (C + 1) : ℝ) < Real.log m ^ 2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 12 * (C + 1) by positivity)
    nlinarith [Real.sqrt_nonneg (12 * ((C : ℝ) + 1))]
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg C)] at h3
  linarith

/-- **Conjecture 26 is false.** -/
theorem conjecture26_false : ¬ Conjecture26 := by
  rintro ⟨C, hC⟩
  refine conjecture26Cuts_false ⟨C, fun n f hf _ t => ?_⟩
  have h := hC n f hf _ _ (isConvexPartition_cells t)
  refine le_trans (le_of_eq ?_) h
  unfold weightedVar
  rw [← Fin.sum_univ_fun_getElem]
  rfl

/-- **The Lee–Vempala question has a negative answer.** -/
theorem leeVempalaQuestion_false : ¬ LeeVempalaQuestion := by
  classical
  rintro ⟨c, hc, C, hC⟩
  set T := √(6 * (C + 1)) with hTdef
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hT2 : T ^ 2 = 6 * (C + 1) := Real.sq_sqrt (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp T * (-Real.log c))
  obtain ⟨t, ht⟩ := main_construction (2 * m) m le_rfl T hT
  obtain ⟨Q, hQ1, hQ2⟩ := hC (2 * m) (f₀ (2 * m)) (isLogConcaveDensity_f₀ _) (isIsotropic_f₀ _) t
  have h1 : ∑ i ∈ Q, law (f₀ (2 * m)) (t.cells univ)[i]
      ≤ thinMass (law (f₀ (2 * m))) (ENNReal.ofReal (T ^ 2 / 6)) (t.cells univ) := by
    unfold thinMass
    rw [← Fin.sum_univ_fun_getElem]
    calc _ ≤ ∑ i ∈ Q, (if ENNReal.ofReal (T ^ 2 / 6) ≤ maxVar ((law (f₀ (2 * m)))[|(t.cells univ)[i]])
            then 0 else law (f₀ (2 * m)) (t.cells univ)[i]) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [ite_eq_right]
          intro hle
          have h := hle.trans (hQ2 i hi)
          rw [hT2, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg C)] at h
          linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ Q)
  have h2 := hQ1.trans (h1.trans ht)
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, ← Real.log_le_iff_le_exp hc] at h2
  have h3 : -Real.log c < m * Real.exp (-T) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    linarith
  linarith

end AlgConvexGeom
