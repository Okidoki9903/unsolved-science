import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# UFOS attains HGI performance in heavy traffic on every linear network (SOC-20023)

Source: J. M. Harrison, C. Mandayam, D. Shah, Y. Yang, *Resource sharing networks: overview and an
open problem*, Stochastic Systems 4 (2014) 524-555, DOI 10.1214/13-SSY130.

Section 12 (p. 547) conjectures that for the two-link and three-link linear networks the UFOS
allocation "will approach HGI performance asymptotically in the heavy traffic limit, by which we
mean that the percentage difference between HGI performance and E(Tot) under UFOS will vanish as
rho -> 1". This file proves it (`conjecture_2LLN_3LLN`) with an explicit bound, for any number of
links (`ufos_symmetric`), and for arbitrary arrival rates and partially critical networks
(`ufos_gap`, `ufos_relGap`, `ufos_HGI_heavy_traffic`).

Model: links `ι`; job types `Option ι`, where `none` uses every link and `some i` is local to link
`i`; unit capacities and mean-one exponential job sizes, as in Section 3 of the paper.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section
namespace UFOS

section PartA

/-! ### Exponential and Erlang laws -/

/-- Sum of `m` independent mean-one exponential job sizes. -/
def erl : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | m + 1 => Measure.conv (erl m) (expMeasure 1)

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

instance erl_prob (m : ℕ) : IsProbabilityMeasure (erl m) := by
  induction m with
  | zero => unfold erl; infer_instance
  | succ m ih => unfold erl; infer_instance

lemma integral_exp {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ t, g t ∂(expMeasure r) = ∫ t in Ioi (0:ℝ), r * Real.exp (-(r * t)) * g t := by
  have h1 : ∫ t, g t ∂(expMeasure r) = ∫ t, (exponentialPDF r t).toReal • g t := by
    unfold expMeasure gammaMeasure
    rw [integral_withDensity_eq_integral_toReal_smul]
    · rfl
    · exact (measurable_gammaPDFReal 1 r).ennreal_ofReal
    · exact Eventually.of_forall fun x => by simp [gammaPDF]
  rw [h1, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by
    simp [ae_iff]
  filter_upwards [h0] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · simp [exponentialPDF_of_neg h, not_lt.2 h.le]
  · rw [exponentialPDF_of_nonneg h.le, indicator_of_mem (show t ∈ Ioi (0:ℝ) from h),
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma exp_int {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ}
    (hB : ∀ x, |g x| ≤ B) :
    IntegrableOn (fun t => r * Real.exp (-(r * t)) * g t) (Ioi 0) := by
  have h := (exp_neg_integrableOn_Ioi 0 hr).const_mul r
  have h2 := Integrable.mul_bdd (μ := volume.restrict (Ioi (0:ℝ))) (c := B) h
    (hg.aestronglyMeasurable) (Eventually.of_forall fun x => by simpa using hB x)
  refine h2.congr (Eventually.of_forall fun x => by simp [neg_mul])

/-- Resolvent identity: if `F' = K - k F` on `(0, ∞)` then
`(r + k) E F(T) = r F(0) + E K(T)` for `T` exponential with rate `r`. -/
lemma resolvent {r k : ℝ} (hr : 0 < r) {F K : ℝ → ℝ} (hF : Continuous F)
    (hK : Continuous K) {B : ℝ} (hFB : ∀ x, |F x| ≤ B) (hKB : ∀ x, |K x| ≤ B)
    (hd : ∀ t, 0 < t → HasDerivAt F (K t - k * F t) t) :
    (r + k) * ∫ t, F t ∂(expMeasure r) = r * F 0 + ∫ t, K t ∂(expMeasure r) := by
  rw [integral_exp hr, integral_exp hr]
  have iF := exp_int hr hF hFB
  have iK := exp_int hr hK hKB
  have key : ∫ t in Ioi (0:ℝ), (r * Real.exp (-(r * t)) * K t
      - (r + k) * (r * Real.exp (-(r * t)) * F t)) = 0 - r * Real.exp (-(r * 0)) * F 0 := by
    refine integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun t => r * Real.exp (-(r * t)) * F t) ?_ ?_ ?_ ?_
    · fun_prop
    · intro t ht
      have h1 : HasDerivAt (fun t => r * Real.exp (-(r * t))) (r * (Real.exp (-(r * t)) * -r)) t := by
        have : HasDerivAt (fun t : ℝ => -(r * t)) (-r) t := by
          have h := ((hasDerivAt_id t).const_mul (-r))
          simp only [id, mul_one, neg_mul] at h
          exact h
        exact this.exp.const_mul r
      convert h1.mul (hd t ht) using 1
      ring
    · exact iK.sub (iF.const_mul _)
    · have h1 : Tendsto (fun t : ℝ => r * Real.exp (-(r * t)) * B) atTop (𝓝 0) := by
        have : Tendsto (fun t : ℝ => Real.exp (-(r * t))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr))
        simpa using (this.const_mul r).mul_const B
      refine squeeze_zero_norm (fun t => ?_) h1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r * Real.exp (-(r * t)))]
      exact mul_le_mul_of_nonneg_left (hFB t) (by positivity)
  rw [integral_sub iK (iF.const_mul _), integral_const_mul] at key
  simp at key
  linarith

/-- average of `h(v + Y)` for `Y` with law `μ` -/
def avg (μ : Measure ℝ) (h : ℝ → ℝ) (v : ℝ) : ℝ := ∫ y, h (v + y) ∂μ

lemma avg_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hc : Continuous h) {B : ℝ}
    (hB : ∀ x, |h x| ≤ B) : Continuous (avg μ h) := by
  refine continuous_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B) ?_
  · exact fun v => (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · exact fun v => Eventually.of_forall fun y => hB _
  · exact Eventually.of_forall fun y => hc.comp (continuous_id.add continuous_const)

lemma avg_bdd (μ : Measure ℝ) [IsProbabilityMeasure μ] {h : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x, |h x| ≤ B) (v : ℝ) : |avg μ h v| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => h (v + y)) (C := B)
    (Eventually.of_forall fun y => hB _)
  simpa [avg] using this

lemma integrable_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {h : α → ℝ} (hm : AEStronglyMeasurable h μ) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    Integrable h μ := Integrable.of_bound hm B (Eventually.of_forall hB)

lemma avg_succ (m : ℕ) {h : ℝ → ℝ} (hc : Continuous h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) (v : ℝ) :
    avg (erl (m + 1)) h v = avg (expMeasure 1) (avg (erl m) h) v := by
  have hi : Integrable (fun y => h (v + y)) (Measure.conv (erl m) (expMeasure 1)) :=
    integrable_bdd _ (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (fun x => hB _)
  have e : avg (erl (m + 1)) h v = ∫ y, h (v + y) ∂(Measure.conv (erl m) (expMeasure 1)) := rfl
  rw [e, integral_conv hi, integral_integral_swap]
  · unfold avg
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only; congr 1; ring
  · refine integrable_bdd _ ?_ (fun x => hB _)
    exact (hc.comp (by fun_prop)).aestronglyMeasurable

lemma avg_exp_deriv {g : ℝ → ℝ} (hc : Continuous g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) (v : ℝ) :
    HasDerivAt (avg (expMeasure 1) g) (avg (expMeasure 1) g v - g v) v := by
  have ii : ∀ a, IntegrableOn (fun u => Real.exp (-u) * g u) (Ioi a) := by
    intro a
    have h := (exp_neg_integrableOn_Ioi a one_pos)
    have h2 := Integrable.mul_bdd (μ := volume.restrict (Ioi a)) (c := B) h
      (hc.aestronglyMeasurable) (Eventually.of_forall fun x => by simpa using hB x)
    exact h2.congr (Eventually.of_forall fun x => by simp)
  have e : avg (expMeasure 1) g = fun v => Real.exp v * ∫ u in Ioi v, Real.exp (-u) * g u := by
    funext v
    unfold avg
    rw [integral_exp one_pos, ← integral_const_mul]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (μ := (volume : Measure ℝ))
        ((Ioi v).indicator fun u => Real.exp v * (Real.exp (-u) * g u)) v]
    congr 1
    funext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht),
        indicator_of_mem (show v + t ∈ Ioi v from by simpa using ht), ← mul_assoc, ← Real.exp_add]
      congr 1
      rw [one_mul, one_mul]; congr 1; ring
    · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht),
        indicator_of_notMem (show v + t ∉ Ioi v from by simpa using ht)]
  have hI : HasDerivAt (fun v => ∫ u in Ioi v, Real.exp (-u) * g u) (-(Real.exp (-v) * g v)) v := by
    have hcf : Continuous fun u => Real.exp (-u) * g u := by fun_prop
    have e2 : (fun v => ∫ u in Ioi v, Real.exp (-u) * g u)
        = fun v => (∫ u in Ioi 0, Real.exp (-u) * g u) - ∫ u in (0:ℝ)..v, Real.exp (-u) * g u := by
      funext v
      rw [← intervalIntegral.integral_Ioi_sub_Ioi' (ii 0) (ii v)]; ring
    rw [e2]
    have := (intervalIntegral.integral_hasDerivAt_right (hcf.intervalIntegrable 0 v)
      (hcf.stronglyMeasurableAtFilter _ _) hcf.continuousAt).const_sub
        (∫ u in Ioi 0, Real.exp (-u) * g u)
    simpa using this
  rw [e]
  have := (Real.hasDerivAt_exp v).mul hI
  convert this using 1
  simp only
  rw [mul_neg, ← mul_assoc, ← Real.exp_add]; simp; ring

end PartA

section PartB

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### States and the UFOS allocation -/

/-- Job counts: `n none` all-link jobs, `n (some i)` local jobs at link `i`. -/
abbrev State (ι : Type) := Option ι → ℕ

/-- One more job of type `j`. -/
def add (j : Option ι) (n : State ι) : State ι := Function.update n j (n j + 1)

/-- One job of type `j` fewer. -/
def sub (j : Option ι) (n : State ι) : State ι := Function.update n j (n j - 1)

/-- The UFOS flow rates of Section 12 for the linear network with unit capacities. -/
def ufos (n : State ι) : Option ι → ℝ≥0
  | none => if ∀ i, 0 < n (some i) then 0 else if 0 < n none then 1 else 0
  | some i => if ∀ i, 0 < n (some i) then 1 else if 0 < n none then 0 else
      if 0 < n (some i) then 1 else 0

/-! ### Test functions -/

/-- A bound for `φ i`. -/
def nb (φ : ι → ℝ →ᵇ ℝ≥0) (i : ι) : ℝ := (nndist (φ i) 0 : ℝ≥0)

/-- `φ i` at the positive part. -/
def q (φ : ι → ℝ →ᵇ ℝ≥0) (i : ι) (x : ℝ) : ℝ := (φ i (max x 0) : ℝ)

omit [Fintype ι] [DecidableEq ι] in
lemma q_cont (φ : ι → ℝ →ᵇ ℝ≥0) (i : ι) : Continuous (q φ i) :=
  NNReal.continuous_coe.comp ((φ i).continuous.comp (continuous_id.max continuous_const))

omit [Fintype ι] [DecidableEq ι] in
lemma q_bdd (φ : ι → ℝ →ᵇ ℝ≥0) (i : ι) (x : ℝ) : |q φ i x| ≤ nb φ i := by
  have := BoundedContinuousFunction.NNReal.upper_bound (φ i) (max x 0)
  rw [q, abs_of_nonneg (NNReal.coe_nonneg _)]
  exact_mod_cast this

omit [Fintype ι] [DecidableEq ι] in
lemma q_nonneg (φ : ι → ℝ →ᵇ ℝ≥0) (i : ι) (x : ℝ) : 0 ≤ q φ i x := NNReal.coe_nonneg _

/-- `E φ_i((v + S_m)^+)` with `S_m` Erlang. -/
def rr (φ : ι → ℝ →ᵇ ℝ≥0) (i : ι) (m : ℕ) : ℝ → ℝ := avg (erl m) (q φ i)

omit [Fintype ι] [DecidableEq ι] in
lemma rr_cont (φ : ι → ℝ →ᵇ ℝ≥0) (i : ι) (m : ℕ) : Continuous (rr φ i m) :=
  avg_cont _ (q_cont φ i) (q_bdd φ i)

omit [Fintype ι] [DecidableEq ι] in
lemma rr_bdd (φ : ι → ℝ →ᵇ ℝ≥0) (i : ι) (m : ℕ) (v : ℝ) : |rr φ i m v| ≤ nb φ i :=
  avg_bdd _ (q_bdd φ i) v

omit [Fintype ι] [DecidableEq ι] in
lemma rr_nonneg (φ : ι → ℝ →ᵇ ℝ≥0) (i : ι) (m : ℕ) (v : ℝ) : 0 ≤ rr φ i m v :=
  integral_nonneg fun _ => q_nonneg φ i _

omit [Fintype ι] [DecidableEq ι] in
lemma rr_succ (φ : ι → ℝ →ᵇ ℝ≥0) (i : ι) (m : ℕ) :
    rr φ i (m + 1) = avg (expMeasure 1) (rr φ i m) :=
  funext fun v => avg_succ m (q_cont φ i) (q_bdd φ i) v

/-- product of the link factors with common shift -/
def pp (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) (v : ι → ℝ) : ℝ := ∏ i, rr φ i (n (some i)) (v i)

/-- common bound -/
def bd (φ : ι → ℝ →ᵇ ℝ≥0) : ℝ := ∏ i, nb φ i

omit [DecidableEq ι] in
lemma pp_bdd (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) (v : ι → ℝ) : |pp φ n v| ≤ bd φ := by
  unfold pp bd
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => rr_bdd φ i _ _)

omit [DecidableEq ι] in
lemma pp_nonneg (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) (v : ι → ℝ) : 0 ≤ pp φ n v :=
  Finset.prod_nonneg fun i _ => rr_nonneg φ i _ _

omit [DecidableEq ι] in
lemma pp_cont (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) : Continuous (pp φ n) :=
  continuous_finsetProd _ fun i _ => (rr_cont φ i _).comp (continuous_apply i)

/-- `E ∏ φ_i((w_i + v_i)^+)` when `w` is the workload vector of a state with job counts `n`. -/
def Phi (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) (v : ι → ℝ) : ℝ :=
  ∫ c, pp φ n (fun i => c + v i) ∂erl (n none)

omit [DecidableEq ι] in
lemma Phi_cont (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) : Continuous (Phi φ n) := by
  refine continuous_of_dominated (bound := fun _ => bd φ) ?_ ?_ (integrable_const _) ?_
  · intro v
    exact ((pp_cont φ n).comp (by fun_prop)).aestronglyMeasurable
  · exact fun v => Eventually.of_forall fun c => pp_bdd φ n _
  · exact Eventually.of_forall fun c => (pp_cont φ n).comp (by fun_prop)

omit [DecidableEq ι] in
lemma Phi_bdd (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) (v : ι → ℝ) : |Phi φ n v| ≤ bd φ := by
  have := norm_integral_le_of_norm_le_const (μ := erl (n none))
    (f := fun c => pp φ n (fun i => c + v i)) (C := bd φ)
    (Eventually.of_forall fun c => pp_bdd φ n _)
  simpa [Phi] using this

omit [DecidableEq ι] in
lemma Phi_nonneg (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) (v : ι → ℝ) : 0 ≤ Phi φ n v :=
  integral_nonneg fun _ => pp_nonneg φ n _

/-- `E ∏ φ_i((w_i - T)^+)`, `T` exponential with rate `L`. -/
def GG (L : ℝ) (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) : ℝ :=
  ∫ t, Phi φ n (fun _ => -t) ∂expMeasure L

lemma pp_deriv (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) (c : ℝ) (hc : ∀ i, n (some i) = 0 → c ≤ 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => pp φ n (fun _ => c - t))
      ((∑ i, (if 0 < n (some i) then 1 else 0) * pp φ (sub (some i) n) (fun _ => c - t))
        - (∑ i, (if 0 < n (some i) then (1:ℝ) else 0)) * pp φ n (fun _ => c - t)) t := by
  have hf : ∀ i ∈ (Finset.univ : Finset ι), HasDerivAt (fun t => rr φ i (n (some i)) (c - t))
      ((if 0 < n (some i) then (1:ℝ) else 0) *
        (rr φ i (n (some i) - 1) (c - t) - rr φ i (n (some i)) (c - t))) t := by
    intro i _
    rcases Nat.eq_zero_or_pos (n (some i)) with h0 | hpos
    · rw [h0]
      simp only [lt_self_iff_false, ite_false, zero_mul]
      refine (hasDerivAt_const t (q φ i 0)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht] with s hs
      have := hc i h0
      simp only [rr, avg, erl, integral_dirac, add_zero, q]
      rw [max_eq_right (by linarith), max_self]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hm]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.succ_pos, ite_true, one_mul]
      have h1 := avg_exp_deriv (rr_cont φ i m) (rr_bdd φ i m) (c - t)
      have h2 : HasDerivAt (fun t : ℝ => c - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub c
      have h3 := h1.comp t h2
      rw [rr_succ]
      exact h3.congr_deriv (by ring)
  have := HasDerivAt.fun_finsetProd hf
  unfold pp
  convert this using 1
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : ∏ l, rr φ l (n (some l)) (c - t)
      = (∏ l ∈ Finset.univ.erase i, rr φ l (n (some l)) (c - t)) * rr φ i (n (some i)) (c - t) :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  have e2 : ∏ l, rr φ l (sub (some i) n (some l)) (c - t)
      = (∏ l ∈ Finset.univ.erase i, rr φ l (n (some l)) (c - t))
        * rr φ i (n (some i) - 1) (c - t) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · refine Finset.prod_congr rfl fun l hl => ?_
      have : (some l) ≠ (some i) := by simpa using Finset.ne_of_mem_erase hl
      simp [sub, Function.update_of_ne this]
    · simp [sub]
  rw [e1, e2, smul_eq_mul]
  ring

lemma pp_resolvent {L : ℝ} (hL : 0 < L) (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) (c : ℝ)
    (hc : ∀ i, n (some i) = 0 → c ≤ 0) :
    (L + ∑ i, (if 0 < n (some i) then (1:ℝ) else 0)) * ∫ t, pp φ n (fun _ => c - t) ∂expMeasure L
      = L * pp φ n (fun _ => c)
        + ∑ i, (if 0 < n (some i) then 1 else 0)
          * ∫ t, pp φ (sub (some i) n) (fun _ => c - t) ∂expMeasure L := by
  have hprob : IsProbabilityMeasure (expMeasure L) := isProbabilityMeasure_expMeasure hL
  have hcP : ∀ m : State ι, Continuous fun t => pp φ m (fun _ : ι => c - t) := fun m =>
    (pp_cont φ m).comp (by fun_prop)
  have hk : (0:ℝ) ≤ ∑ i, (if 0 < n (some i) then (1:ℝ) else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hb : 0 ≤ bd φ := Finset.prod_nonneg fun i _ => NNReal.coe_nonneg _
  have h := resolvent (r := L) (k := ∑ i, (if 0 < n (some i) then (1:ℝ) else 0)) hL
    (F := fun t => pp φ n (fun _ => c - t))
    (K := fun t => ∑ i, (if 0 < n (some i) then 1 else 0) * pp φ (sub (some i) n) (fun _ => c - t))
    (hcP n) (continuous_finsetSum _ fun i _ => continuous_const.mul (hcP _))
    (B := (Fintype.card ι + 1) * bd φ) ?_ ?_ ?_
  · simp only [sub_zero] at h
    rw [h, integral_finsetSum]
    · simp only [integral_const_mul]
    · intro i _
      exact (integrable_bdd _ (hcP _).aestronglyMeasurable (fun t => pp_bdd φ _ _)).const_mul _
  · intro t
    refine (pp_bdd φ n _).trans ?_
    nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ Fintype.card ι)]
  · intro t
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (bd φ) fun i _ => ?_).trans ?_
    · rw [abs_mul]
      have := pp_bdd φ (sub (some i) n) (fun _ => c - t)
      split_ifs
      · simpa using this
      · simpa using hb
    · simp only [nsmul_eq_mul, Finset.card_univ]; nlinarith
  · intro t ht
    exact pp_deriv φ n c hc ht

/-- Intertwining identity behind the workload representation. -/
lemma star {L : ℝ} (hL : 0 < L) (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) :
    (L + ∑ j, (ufos n j : ℝ)) * GG L φ n
      = L * Phi φ n 0 + ∑ j, (ufos n j : ℝ) * GG L φ (sub j n) := by
  have hprob : IsProbabilityMeasure (expMeasure L) := isProbabilityMeasure_expMeasure hL
  have swap : ∀ m : State ι, GG L φ m
      = ∫ c, ∫ t, pp φ m (fun _ => c - t) ∂expMeasure L ∂erl (m none) := by
    intro m
    unfold GG Phi
    rw [integral_integral_swap]
    · rfl
    · refine integrable_bdd _ ?_ (fun x => pp_bdd φ m _)
      exact ((pp_cont φ m).comp (by fun_prop)).aestronglyMeasurable
  have intc : ∀ (m : State ι) (k : ℕ), Integrable
      (fun c => ∫ t, pp φ m (fun _ => c - t) ∂expMeasure L) (erl k) := by
    intro m k
    refine integrable_bdd (B := bd φ) _ ?_ ?_
    · refine (continuous_of_dominated (bound := fun _ => bd φ) ?_ ?_
        (integrable_const _) ?_).aestronglyMeasurable
      · exact fun v => ((pp_cont φ m).comp (by fun_prop)).aestronglyMeasurable
      · exact fun v => Eventually.of_forall fun c => pp_bdd φ m _
      · exact Eventually.of_forall fun c => (pp_cont φ m).comp (by fun_prop)
    · intro c
      have := norm_integral_le_of_norm_le_const (μ := expMeasure L)
        (f := fun t => pp φ m (fun _ => c - t)) (C := bd φ)
        (Eventually.of_forall fun c => pp_bdd φ m _)
      simpa using this
  by_cases hno : (∀ i, 0 < n (some i)) ∨ n none = 0
  · -- local types are served
    have hu0 : ufos n none = 0 := by
      rcases hno with h | h
      · simp [ufos, h]
      · simp [ufos, h]
    have hui : ∀ i, (ufos n (some i) : ℝ) = if 0 < n (some i) then 1 else 0 := by
      intro i
      rcases hno with h | h
      · simp [ufos, h]
      · by_cases hall : ∀ i, 0 < n (some i)
        · simp [ufos, hall]
        · by_cases hi : 0 < n (some i) <;> simp [ufos, hall, h, hi]
    have hae : ∀ᵐ c ∂erl (n none), ∀ i, n (some i) = 0 → c ≤ 0 := by
      rcases hno with h | h
      · exact Eventually.of_forall fun c i hi => absurd hi (h i).ne'
      · rw [h]
        have : ∀ᵐ c ∂(Measure.dirac (0:ℝ)), ∀ i, n (some i) = 0 → c ≤ 0 := by
          rw [ae_dirac_eq]; exact fun i _ => le_rfl
        exact this
    rw [Fintype.sum_option, Fintype.sum_option, hu0]
    simp only [hui, NNReal.coe_zero, zero_mul, zero_add]
    rw [swap n, ← integral_const_mul]
    have e : ∫ c, (L + ∑ i, (if 0 < n (some i) then (1:ℝ) else 0))
          * ∫ t, pp φ n (fun _ => c - t) ∂expMeasure L ∂erl (n none)
        = ∫ c, (L * pp φ n (fun _ => c)
        + ∑ i, (if 0 < n (some i) then 1 else 0)
          * ∫ t, pp φ (sub (some i) n) (fun _ => c - t) ∂expMeasure L) ∂erl (n none) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with c hc
      exact pp_resolvent hL φ n c hc
    rw [e, integral_add, integral_const_mul, integral_finsetSum]
    · congr 1
      · simp [Phi]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, swap (sub (some i) n)]
        simp [sub]
    · intro i _
      exact (intc _ _).const_mul _
    · refine (integrable_bdd _ ?_ (fun x => pp_bdd φ n _)).const_mul _
      exact ((pp_cont φ n).comp (by fun_prop)).aestronglyMeasurable
    · exact integrable_finsetSum _ fun i _ => (intc _ _).const_mul _
  · -- the all-link type is served
    push Not at hno
    obtain ⟨⟨i0, hi0⟩, hn0⟩ := hno
    have hall : ¬ ∀ i, 0 < n (some i) := fun h => absurd (h i0) (by omega)
    have hpos : 0 < n none := Nat.pos_of_ne_zero hn0
    have hu0 : ufos n none = 1 := by simp only [ufos, ite_eq_right hall, ite_eq_left hpos]
    have hui : ∀ i, ufos n (some i) = 0 := fun i => by
      simp only [ufos, ite_eq_right hall, ite_eq_left hpos]
    rw [Fintype.sum_option, Fintype.sum_option, hu0]
    simp only [hui, NNReal.coe_zero, zero_mul, Finset.sum_const_zero, add_zero, NNReal.coe_one,
      one_mul]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    let H : ℝ → ℝ := fun v => pp φ n (fun _ => v)
    have hH : Continuous H := (pp_cont φ n).comp (by fun_prop)
    have hHb : ∀ x, |H x| ≤ bd φ := fun x => pp_bdd φ n _
    have e1 : ∀ t : ℝ, Phi φ n (fun _ => -t) = avg (expMeasure 1) (avg (erl m) H) (-t) := by
      intro t
      rw [← avg_succ m hH hHb]
      unfold Phi avg
      rw [hm]
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      simp only [H, Nat.succ_eq_add_one, add_comm]
    have e2 : ∀ t : ℝ, Phi φ (sub none n) (fun _ => -t) = avg (erl m) H (-t) := by
      intro t
      unfold Phi avg
      simp only [sub, hm, Function.update_self, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      simp only [H, pp]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Function.update_of_ne (by simp), add_comm]
    have hc1 := avg_cont (erl m) hH hHb
    have hb1 := avg_bdd (erl m) hHb
    have hc2 := avg_cont (expMeasure 1) hc1 hb1
    have hb2 := avg_bdd (expMeasure 1) hb1
    have h := resolvent (r := L) (k := 1) hL
      (F := fun t => avg (expMeasure 1) (avg (erl m) H) (-t))
      (K := fun t => avg (erl m) H (-t)) (hc2.comp continuous_neg) (hc1.comp continuous_neg)
      (B := bd φ) (fun t => hb2 _) (fun t => hb1 _) ?_
    · unfold GG
      simp only [e1, e2]
      rw [h]
      congr 2
      have := e1 0
      simp only [neg_zero] at this ⊢
      exact this.symm
    · intro t _
      have h1 := avg_exp_deriv hc1 hb1 (-t)
      have h2 : HasDerivAt (fun t : ℝ => -t) (-1) t := by
        have := (hasDerivAt_id t).const_mul (-1)
        simpa using this
      have h3 := h1.comp t h2
      exact h3.congr_deriv (by ring)

end PartB

section PartC

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Stationary distributions of the job count chain -/

/-- `π` is a stationary distribution of the continuous-time chain of job counts under the
allocation `x`: arrivals of type `j` at rate `lam j`, departures of type `j` at rate `x n j`
(mean job sizes are one). These are the global balance equations. -/
structure IsStationary (x : State ι → Option ι → ℝ≥0) (lam : Option ι → ℝ≥0)
    (π : State ι → ℝ≥0∞) : Prop where
  total : ∑' n, π n = 1
  balance : ∀ n, π n * (∑ j, (lam j : ℝ≥0∞) + ∑ j, (x n j : ℝ≥0∞))
    = ∑ j, (if 0 < n j then (lam j : ℝ≥0∞) * π (sub j n) else 0)
      + ∑ j, (x (add j n) j : ℝ≥0∞) * π (add j n)

/-- Steady-state expected total job count. -/
def ETot (π : State ι → ℝ≥0∞) : ℝ≥0∞ := ∑' n, π n * ∑ j, (n j : ℝ≥0∞)

omit [Fintype ι] in
lemma sub_add (j : Option ι) (n : State ι) : sub j (add j n) = n := by
  funext l
  by_cases h : l = j
  · subst h; simp [sub, add]
  · simp [sub, add, Function.update_of_ne h]

omit [Fintype ι] in
lemma add_sub {j : Option ι} {n : State ι} (h : 0 < n j) : add j (sub j n) = n := by
  funext l
  by_cases hl : l = j
  · subst hl; simp [sub, add]; omega
  · simp [sub, add, Function.update_of_ne hl]

omit [Fintype ι] in
lemma add_inj (j : Option ι) : Function.Injective (add j : State ι → State ι) :=
  fun a b h => by rw [← sub_add j a, h, sub_add]

omit [Fintype ι] in
lemma tsum_add_shift (j : Option ι) (g : State ι → ℝ≥0∞) (hg : ∀ n, n j = 0 → g n = 0) :
    ∑' n, g (add j n) = ∑' n, g n := by
  refine (add_inj j).tsum_eq fun n hn => ?_
  have : n j ≠ 0 := fun h => hn (hg n h)
  exact ⟨sub j n, add_sub (Nat.pos_of_ne_zero this)⟩

omit [DecidableEq ι] in
lemma ufos_adm (n : State ι) (j : Option ι) (h : n j = 0) : ufos n j = 0 := by
  cases j with
  | none => simp [ufos, h]
  | some i =>
    have : ¬ ∀ i, 0 < n (some i) := fun hh => absurd (hh i) (by omega)
    simp [ufos, h, this]

omit [DecidableEq ι] in
lemma ufos_le_one (n : State ι) (j : Option ι) : ufos n j ≤ 1 := by
  cases j <;> simp only [ufos] <;> split_ifs <;> simp

/-- Summation by parts for the transition rates. -/
lemma flow {x : State ι → Option ι → ℝ≥0} (hx : ∀ n j, n j = 0 → x n j = 0)
    (lam : Option ι → ℝ≥0) (π G : State ι → ℝ≥0∞) :
    ∑' n, (∑ j, (if 0 < n j then (lam j : ℝ≥0∞) * π (sub j n) else 0)
        + ∑ j, (x (add j n) j : ℝ≥0∞) * π (add j n)) * G n
      = ∑' n, π n * ∑ j, (lam j : ℝ≥0∞) * G (add j n)
        + ∑' n, π n * ∑ j, (x n j : ℝ≥0∞) * G (sub j n) := by
  simp only [add_mul, Finset.sum_mul]
  rw [tsum_add, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  congr 1
  · simp only [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← tsum_add_shift j (fun n => (if 0 < n j then (lam j : ℝ≥0∞) * π (sub j n) else 0) * G n)
      (fun n hn => by simp [hn])]
    refine tsum_congr fun n => ?_
    simp only [sub_add]
    rw [ite_eq_left (by simp [add])]
    ring
  · simp only [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← tsum_add_shift j (fun n => π n * ((x n j : ℝ≥0∞) * G (sub j n)))
      (fun n hn => by simp [hx n j hn])]
    refine tsum_congr fun n => ?_
    rw [sub_add]; ring

/-- Weak form of the balance equations. -/
lemma weak {x : State ι → Option ι → ℝ≥0} (hx : ∀ n j, n j = 0 → x n j = 0)
    {lam : Option ι → ℝ≥0} {π : State ι → ℝ≥0∞} (h : IsStationary x lam π) (G : State ι → ℝ≥0∞) :
    ∑' n, π n * ((∑ j, (lam j : ℝ≥0∞) + ∑ j, (x n j : ℝ≥0∞)) * G n)
      = ∑' n, π n * ∑ j, (lam j : ℝ≥0∞) * G (add j n)
        + ∑' n, π n * ∑ j, (x n j : ℝ≥0∞) * G (sub j n) := by
  rw [← flow hx lam π G]
  refine tsum_congr fun n => ?_
  rw [← mul_assoc, h.balance n]

/-- Pointwise accounting of the transitions across a level. -/
lemma cutpt (lam : Option ι → ℝ≥0) (l : State ι → ℕ) (h1 : ∀ j n, l n ≤ l (add j n))
    (h2 : ∀ j n, l (add j n) ≤ l n + 1) (h3 : ∀ j n, l (sub j n) ≤ l n)
    (h4 : ∀ j n, l n ≤ l (sub j n) + 1) (k : ℕ) (n : State ι) :
    (∑ j, (lam j : ℝ≥0∞) + ∑ j, (ufos n j : ℝ≥0∞)) * (if k + 1 ≤ l n then 1 else 0)
      + (if l n = k then ∑ j, (lam j : ℝ≥0∞) * (if l (add j n) = k + 1 then 1 else 0) else 0)
      = ∑ j, (lam j : ℝ≥0∞) * (if k + 1 ≤ l (add j n) then 1 else 0)
        + ∑ j, (ufos n j : ℝ≥0∞) * (if k + 1 ≤ l (sub j n) then 1 else 0)
        + (if l n = k + 1 then
          ∑ j, (ufos n j : ℝ≥0∞) * (if l (sub j n) = k then 1 else 0) else 0) := by
  have e1 : (∑ j, (lam j : ℝ≥0∞)) * (if k + 1 ≤ l n then 1 else 0)
      + (if l n = k then ∑ j, (lam j : ℝ≥0∞) * (if l (add j n) = k + 1 then 1 else 0) else 0)
      = ∑ j, (lam j : ℝ≥0∞) * (if k + 1 ≤ l (add j n) then 1 else 0) := by
    rcases lt_trichotomy (l n) k with hl | hl | hl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [ite_eq_right (by have := h2 j n; omega), mul_zero]
    · rw [ite_eq_right (by omega), ite_eq_left hl, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := h2 j n
      congr 1
      by_cases hh : l (add j n) = k + 1
      · rw [ite_eq_left hh, ite_eq_left (by omega)]
      · rw [ite_eq_right hh, ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), mul_one, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ite_eq_left (by have := h1 j n; omega), mul_one]
  have e2 : (∑ j, (ufos n j : ℝ≥0∞)) * (if k + 1 ≤ l n then 1 else 0)
      = ∑ j, (ufos n j : ℝ≥0∞) * (if k + 1 ≤ l (sub j n) then 1 else 0)
      + (if l n = k + 1 then
        ∑ j, (ufos n j : ℝ≥0∞) * (if l (sub j n) = k then 1 else 0) else 0) := by
    rcases lt_trichotomy (l n) (k + 1) with hl | hl | hl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [ite_eq_right (by have := h3 j n; omega), mul_zero]
    · rw [ite_eq_left (by omega), ite_eq_left hl, mul_one, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have a := h3 j n
      have b := h4 j n
      by_cases hh : l (sub j n) = k
      · rw [ite_eq_right (by omega), ite_eq_left hh]; simp
      · rw [ite_eq_left (by omega), ite_eq_right hh]; simp
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), mul_one, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ite_eq_left (by have := h4 j n; omega), mul_one]
  rw [add_mul, add_right_comm, e1, e2]; ring

/-- Flow across a level of an integer-valued function of the state. -/
lemma cut {lam : Option ι → ℝ≥0} {π : State ι → ℝ≥0∞} (h : IsStationary ufos lam π)
    (l : State ι → ℕ) (h1 : ∀ j n, l n ≤ l (add j n)) (h2 : ∀ j n, l (add j n) ≤ l n + 1)
    (h3 : ∀ j n, l (sub j n) ≤ l n) (h4 : ∀ j n, l n ≤ l (sub j n) + 1) (k : ℕ) :
    ∑' n, π n * (if l n = k then ∑ j, (lam j : ℝ≥0∞) * (if l (add j n) = k + 1 then 1 else 0) else 0)
      = ∑' n, π n * (if l n = k + 1 then
          ∑ j, (ufos n j : ℝ≥0∞) * (if l (sub j n) = k then 1 else 0) else 0) := by
  have hw := weak ufos_adm h (fun n => if k + 1 ≤ l n then 1 else 0)
  have key := cutpt lam l h1 h2 h3 h4 k
  have hs : (∑' n, π n * ((∑ j, (lam j : ℝ≥0∞) + ∑ j, (ufos n j : ℝ≥0∞))
        * (if k + 1 ≤ l n then 1 else 0)))
      + ∑' n, π n * (if l n = k then
          ∑ j, (lam j : ℝ≥0∞) * (if l (add j n) = k + 1 then 1 else 0) else 0)
      = (∑' n, π n * ∑ j, (lam j : ℝ≥0∞) * (if k + 1 ≤ l (add j n) then 1 else 0)
          + ∑' n, π n * ∑ j, (ufos n j : ℝ≥0∞) * (if k + 1 ≤ l (sub j n) then 1 else 0))
        + ∑' n, π n * (if l n = k + 1 then
          ∑ j, (ufos n j : ℝ≥0∞) * (if l (sub j n) = k then 1 else 0) else 0) := by
    rw [← tsum_add, ← tsum_add, ← tsum_add]
    refine tsum_congr fun n => ?_
    rw [← mul_add, key n, mul_add, mul_add]
  rw [← hw] at hs
  refine (ENNReal.add_right_inj ?_).1 hs
  refine ne_top_of_le_ne_top (b := ∑' n, π n * (∑ j, (lam j : ℝ≥0∞) + Fintype.card (Option ι)))
    ?_ (ENNReal.tsum_le_tsum fun n => mul_le_mul_right ?_ _)
  · rw [ENNReal.tsum_mul_right, h.total, one_mul]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ => ENNReal.coe_ne_top,
      ENNReal.natCast_ne_top _⟩
  · refine (mul_le_of_le_one_right' (by split_ifs <;> simp)).trans (add_le_add le_rfl ?_)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
    exact_mod_cast ufos_le_one n j

/-! ### Geometric tails -/

lemma geo_top {p : ℕ → ℝ≥0∞} {a : ℝ≥0} (ha : a < 1) (hp : ∑' k, p k = 1)
    (h : ∀ k, p (k + 1) ≤ a * p k) : ∑' k : ℕ, (k : ℝ≥0∞) * p k ≠ ⊤ := by
  have h0 : ∀ k, p k ≤ (a : ℝ≥0∞) ^ k := by
    intro k
    induction k with
    | zero => simpa [hp] using ENNReal.le_tsum (f := p) 0
    | succ k ih =>
      calc p (k + 1) ≤ a * p k := h k
        _ ≤ a * a ^ k := mul_le_mul_right ih _
        _ = a ^ (k + 1) := by ring
  have hs : Summable fun k : ℕ => ((k : ℝ≥0) * a ^ k) := by
    rw [← NNReal.summable_coe]
    have := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (a : ℝ))
      (by simpa using ha)).summable
    simpa using this
  refine ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.2 hs)
    (ENNReal.tsum_le_tsum fun k => ?_)
  push_cast
  exact mul_le_mul_right (h0 k) _

lemma geo_le {p : ℕ → ℝ≥0∞} {a : ℝ≥0} (ha : a < 1) (hp : ∑' k, p k = 1)
    (h : ∀ k, p (k + 1) ≤ a * p k) :
    (∑' k : ℕ, (k : ℝ≥0∞) * p k).toReal ≤ a / (1 - a) := by
  have ht := geo_top ha hp h
  have e : ∑' k : ℕ, (k : ℝ≥0∞) * p k ≤ a * (∑' k : ℕ, (k : ℝ≥0∞) * p k + 1) := by
    conv_lhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
    rw [← hp, ← tsum_add, ← ENNReal.tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine ENNReal.tsum_le_tsum fun k => ?_
    calc ((k + 1 : ℕ) : ℝ≥0∞) * p (k + 1) ≤ ((k + 1 : ℕ) : ℝ≥0∞) * (a * p k) :=
          mul_le_mul_right (h k) _
      _ = _ := by push_cast; ring
  have e2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨ht, ENNReal.one_ne_top⟩)) e
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ht ENNReal.one_ne_top] at e2
  simp only [ENNReal.coe_toReal, ENNReal.toReal_one] at e2
  have ha' : (a : ℝ) < 1 := by exact_mod_cast ha
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma geo_eq {p : ℕ → ℝ≥0∞} {a : ℝ≥0} (ha : a < 1) (hp : ∑' k, p k = 1)
    (h : ∀ k, p (k + 1) = a * p k) :
    (∑' k : ℕ, (k : ℝ≥0∞) * p k).toReal = a / (1 - a) := by
  have ht := geo_top ha hp (fun k => (h k).le)
  have e : ∑' k : ℕ, (k : ℝ≥0∞) * p k = a * (∑' k : ℕ, (k : ℝ≥0∞) * p k + 1) := by
    conv_lhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
    rw [← hp, ← tsum_add, ← ENNReal.tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine tsum_congr fun k => ?_
    rw [h k]; push_cast; ring
  have e2 := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ht ENNReal.one_ne_top] at e2
  simp only [ENNReal.coe_toReal, ENNReal.toReal_one] at e2
  have ha' : (a : ℝ) < 1 := by exact_mod_cast ha
  rw [eq_div_iff (by linarith)]
  linarith

/-- probability that the integer statistic `l` equals `k` -/
def lev (π : State ι → ℝ≥0∞) (l : State ι → ℕ) (k : ℕ) : ℝ≥0∞ :=
  ∑' n, π n * (if l n = k then 1 else 0)

omit [Fintype ι] [DecidableEq ι] in
lemma lev_total (π : State ι → ℝ≥0∞) (l : State ι → ℕ) : ∑' k, lev π l k = ∑' n, π n := by
  unfold lev
  rw [tsum_comm]
  refine tsum_congr fun n => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (l n) (fun k hk => ite_eq_right (Ne.symm hk))]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma lev_mean (π : State ι → ℝ≥0∞) (l : State ι → ℕ) :
    ∑' k : ℕ, (k : ℝ≥0∞) * lev π l k = ∑' n, π n * (l n : ℝ≥0∞) := by
  unfold lev
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun n => ?_
  rw [tsum_eq_single (l n) (fun k hk => by rw [ite_eq_right (Ne.symm hk)]; simp)]
  simp [mul_comm]

/-! ### Link workload and the number of complete local batches -/

/-- number of jobs using link `i` -/
def lk (i : ι) (n : State ι) : ℕ := n none + n (some i)

/-- load factor of link `i` -/
def rho (lam : Option ι → ℝ≥0) (i : ι) : ℝ≥0 := lam none + lam (some i)

lemma lk_add_none (i : ι) (n : State ι) : lk i (add none n) = lk i n + 1 := by
  simp [lk, add, Function.update_of_ne]; omega

lemma lk_add_some (i l : ι) (n : State ι) :
    lk i (add (some l) n) = lk i n + if l = i then 1 else 0 := by
  by_cases h : l = i
  · subst h; simp [lk, add]; omega
  · have : (some i) ≠ (some l) := by simpa using Ne.symm h
    simp [lk, add, Function.update_of_ne this, h]

lemma lk_sub_none (i : ι) (n : State ι) : lk i (sub none n) = n none - 1 + n (some i) := by
  simp [lk, sub, Function.update_of_ne]

lemma lk_sub_some (i l : ι) (n : State ι) :
    lk i (sub (some l) n) = if l = i then n none + (n (some i) - 1) else lk i n := by
  by_cases h : l = i
  · subst h; simp [lk, sub]
  · have : (some i) ≠ (some l) := by simpa using Ne.symm h
    simp [lk, sub, Function.update_of_ne this, h]

/-- Every link with work runs at full rate under UFOS. -/
lemma ufos_work (n : State ι) (i : ι) (h : 0 < lk i n) : ufos n none + ufos n (some i) = 1 := by
  unfold lk at h
  by_cases h1 : ∀ i, 0 < n (some i)
  · simp [ufos, h1]
  · by_cases h2 : 0 < n none
    · simp [ufos, h1, h2]
    · have h3 : 0 < n (some i) := by omega
      simp [ufos, h1, h2, h3]

lemma lk_mono (i : ι) : (∀ (j : Option ι) (n : State ι), lk i n ≤ lk i (add j n)) ∧
    (∀ (j : Option ι) (n : State ι), lk i (add j n) ≤ lk i n + 1) ∧
    (∀ (j : Option ι) (n : State ι), lk i (sub j n) ≤ lk i n) ∧
    (∀ (j : Option ι) (n : State ι), lk i n ≤ lk i (sub j n) + 1) := by
  refine ⟨fun j n => ?_, fun j n => ?_, fun j n => ?_, fun j n => ?_⟩
  · cases j with
    | none => rw [lk_add_none]; omega
    | some l => rw [lk_add_some]; omega
  · cases j with
    | none => rw [lk_add_none]
    | some l => rw [lk_add_some]; split_ifs <;> omega
  · cases j with
    | none => rw [lk_sub_none]; unfold lk; omega
    | some l => rw [lk_sub_some]; split_ifs <;> (unfold lk; omega)
  · cases j with
    | none => rw [lk_sub_none]; unfold lk; omega
    | some l => rw [lk_sub_some]; split_ifs <;> (unfold lk; omega)

lemma arr_link (lam : Option ι → ℝ≥0) (i : ι) (k : ℕ) (n : State ι) :
    (if lk i n = k then ∑ j, (lam j : ℝ≥0∞) * (if lk i (add j n) = k + 1 then 1 else 0) else 0)
      = (rho lam i : ℝ≥0∞) * (if lk i n = k then 1 else 0) := by
  by_cases hk : lk i n = k
  · rw [ite_eq_left hk, ite_eq_left hk, Fintype.sum_option, lk_add_none,
      ite_eq_left (by omega), Finset.sum_eq_single i]
    · rw [lk_add_some, ite_eq_left (rfl : i = i), ite_eq_left (by omega)]
      simp only [rho, ENNReal.coe_add]; ring
    · intro l _ hl
      rw [lk_add_some, ite_eq_right hl, ite_eq_right (by omega), mul_zero]
    · simp
  · rw [ite_eq_right hk, ite_eq_right hk]; simp

lemma dep_link (i : ι) (k : ℕ) (n : State ι) :
    (if lk i n = k + 1 then
      ∑ j, (ufos n j : ℝ≥0∞) * (if lk i (sub j n) = k then 1 else 0) else 0)
      = if lk i n = k + 1 then 1 else 0 := by
  by_cases hk : lk i n = k + 1
  · rw [ite_eq_left hk, ite_eq_left hk]
    have hw := ufos_work n i (by omega)
    rw [Fintype.sum_option, Finset.sum_eq_single i]
    · have a1 : (ufos n none : ℝ≥0∞) * (if lk i (sub none n) = k then 1 else 0) = ufos n none := by
        by_cases h0 : n none = 0
        · simp [ufos_adm n none h0]
        · rw [lk_sub_none, ite_eq_left (by unfold lk at hk; omega), mul_one]
      have a2 : (ufos n (some i) : ℝ≥0∞) * (if lk i (sub (some i) n) = k then 1 else 0)
          = ufos n (some i) := by
        by_cases h0 : n (some i) = 0
        · simp [ufos_adm n (some i) h0]
        · rw [lk_sub_some, ite_eq_left (rfl : i = i),
            ite_eq_left (by unfold lk at hk; omega), mul_one]
      rw [a1, a2]
      exact_mod_cast hw
    · intro l _ hl
      rw [lk_sub_some, ite_eq_right hl, ite_eq_right (by omega), mul_zero]
    · simp
  · rw [ite_eq_right hk, ite_eq_right hk]

/-- The number of jobs at link `i` has the stationary law of an M/M/1 queue. -/
lemma lev_link {lam : Option ι → ℝ≥0} {π : State ι → ℝ≥0∞} (h : IsStationary ufos lam π)
    (i : ι) (k : ℕ) : lev π (lk i) (k + 1) = rho lam i * lev π (lk i) k := by
  obtain ⟨m1, m2, m3, m4⟩ := lk_mono i
  have hc := cut h (lk i) m1 m2 m3 m4 k
  simp only [arr_link, dep_link] at hc
  unfold lev
  rw [← ENNReal.tsum_mul_left, ← hc]
  exact tsum_congr fun n => mul_left_comm _ _ _

variable [Nonempty ι]

/-- smallest local job count -/
def mn (n : State ι) : ℕ := Finset.univ.inf' Finset.univ_nonempty fun i => n (some i)

omit [DecidableEq ι] in
lemma mn_le (n : State ι) (i : ι) : mn n ≤ n (some i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

omit [DecidableEq ι] in
lemma mn_arg (n : State ι) : ∃ i, mn n = n (some i) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
    (fun i => n (some i))
  exact ⟨i, hi⟩

omit [Fintype ι] [Nonempty ι] in
lemma add_apply_le (j : Option ι) (n : State ι) (l : Option ι) :
    n l ≤ add j n l ∧ add j n l ≤ n l + 1 ∧ (l ≠ j → add j n l = n l) := by
  by_cases h : l = j
  · subst h; simp [add]
  · simp [add, Function.update_of_ne h]

omit [Fintype ι] [Nonempty ι] in
lemma sub_apply_le (j : Option ι) (n : State ι) (l : Option ι) :
    sub j n l ≤ n l ∧ n l ≤ sub j n l + 1 := by
  by_cases h : l = j
  · subst h; simp [sub]; omega
  · simp [sub, Function.update_of_ne h]

lemma lev_min {lam : Option ι → ℝ≥0} {π : State ι → ℝ≥0∞} (h : IsStationary ufos lam π)
    {a : ℝ≥0} (ha : ∀ i, lam (some i) ≤ a) (k : ℕ) : lev π mn (k + 1) ≤ a * lev π mn k := by
  have m2 : ∀ (j : Option ι) (n : State ι), mn (add j n) ≤ mn n + 1 := fun j n => by
    obtain ⟨i, hi⟩ := mn_arg n
    exact (mn_le _ i).trans (by rw [hi]; exact (add_apply_le j n _).2.1)
  have m4 : ∀ (j : Option ι) (n : State ι), mn n ≤ mn (sub j n) + 1 := fun j n => by
    obtain ⟨i, hi⟩ := mn_arg (sub j n)
    rw [hi]
    exact (mn_le n i).trans (sub_apply_le j n _).2
  have hc := cut h mn
    (fun j n => by
      obtain ⟨i, hi⟩ := mn_arg (add j n)
      rw [hi]; exact (mn_le n i).trans (add_apply_le j n _).1)
    m2
    (fun j n => by
      obtain ⟨i, hi⟩ := mn_arg n
      rw [hi]; exact (mn_le _ i).trans (sub_apply_le j n _).1)
    m4 k
  unfold lev
  rw [← ENNReal.tsum_mul_left]
  calc ∑' n, π n * (if mn n = k + 1 then 1 else 0)
      ≤ ∑' n, π n * (if mn n = k + 1 then
          ∑ j, (ufos n j : ℝ≥0∞) * (if mn (sub j n) = k then 1 else 0) else 0) := by
        refine ENNReal.tsum_le_tsum fun n => mul_le_mul_right ?_ _
        by_cases hk : mn n = k + 1
        · rw [ite_eq_left hk, ite_eq_left hk]
          obtain ⟨i, hi⟩ := mn_arg n
          refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
            (ufos n j : ℝ≥0∞) * (if mn (sub j n) = k then 1 else 0)) (fun _ _ => zero_le)
            (Finset.mem_univ (some i)))
          have hall : ∀ l, 0 < n (some l) := fun l => by have := mn_le n l; omega
          have e1 : ufos n (some i) = 1 := by simp [ufos, hall]
          have e2 : mn (sub (some i) n) = k := by
            have a1 := mn_le (sub (some i) n) i
            have a2 := m4 (some i) n
            have a3 : sub (some i) n (some i) = n (some i) - 1 := by simp [sub]
            omega
          simp [e1, e2]
        · rw [ite_eq_right hk, ite_eq_right hk]
    _ = ∑' n, π n * (if mn n = k then
          ∑ j, (lam j : ℝ≥0∞) * (if mn (add j n) = k + 1 then 1 else 0) else 0) := hc.symm
    _ ≤ ∑' n, (a : ℝ≥0∞) * (π n * if mn n = k then 1 else 0) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        by_cases hk : mn n = k
        · rw [ite_eq_left hk, ite_eq_left hk, mul_one, mul_comm (a : ℝ≥0∞)]
          refine mul_le_mul_right ?_ _
          obtain ⟨i, hi⟩ := mn_arg n
          rw [Finset.sum_eq_single (some i)]
          · refine (mul_le_of_le_one_right' (by split_ifs <;> simp)).trans ?_
            exact_mod_cast ha i
          · intro j _ hj
            have a1 := mn_le (add j n) i
            rw [(add_apply_le j n (some i)).2.2 (Ne.symm hj)] at a1
            rw [ite_eq_right (by omega), mul_zero]
          · simp
        · rw [ite_eq_right hk, ite_eq_right hk]; simp

/-- `E (number of jobs at link i) = ρ_i / (1 - ρ_i)`. -/
lemma mean_link {lam : Option ι → ℝ≥0} {π : State ι → ℝ≥0∞} (h : IsStationary ufos lam π)
    (i : ι) (hr : rho lam i < 1) :
    ∑' n, π n * (lk i n : ℝ≥0∞) ≠ ⊤ ∧
    (∑' n, π n * (lk i n : ℝ≥0∞)).toReal = rho lam i / (1 - rho lam i) := by
  have hp : ∑' k, lev π (lk i) k = 1 := by rw [lev_total, h.total]
  rw [← lev_mean]
  exact ⟨geo_top hr hp fun k => (lev_link h i k).le, geo_eq hr hp (lev_link h i)⟩

/-- `E min_i n_i ≤ a / (1 - a)` where `a` bounds the local arrival rates. -/
lemma mean_min {lam : Option ι → ℝ≥0} {π : State ι → ℝ≥0∞} (h : IsStationary ufos lam π)
    {a : ℝ≥0} (ha : ∀ i, lam (some i) ≤ a) (ha1 : a < 1) :
    ∑' n, π n * (mn n : ℝ≥0∞) ≠ ⊤ ∧
    (∑' n, π n * (mn n : ℝ≥0∞)).toReal ≤ a / (1 - a) := by
  have hp : ∑' k, lev π mn k = 1 := by rw [lev_total, h.total]
  rw [← lev_mean]
  exact ⟨geo_top ha1 hp (lev_min h ha), geo_le ha1 hp (lev_min h ha)⟩

end PartC

section PartD

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The workload law attached to a job count vector -/

/-- Law of the workload vector `w_i = S_none + S_i` when the state is `n`: every job present has
an independent mean-one exponential remaining size. -/
def Law (n : State ι) : Measure (ι → ℝ) :=
  ((erl (n none)).prod (Measure.pi fun i => erl (n (some i)))).map (fun p i => p.1 + p.2 i)

/-- Law of the workload vector when the job counts have distribution `π`. -/
def nu (π : State ι → ℝ≥0∞) : Measure (ι → ℝ) := Measure.sum fun n => π n • Law n

omit [Fintype ι] [DecidableEq ι] in
lemma meas_addmap : Measurable (fun (p : ℝ × (ι → ℝ)) (i : ι) => p.1 + p.2 i) := by fun_prop

omit [DecidableEq ι] in
instance Law_prob (n : State ι) : IsProbabilityMeasure (Law n) :=
  (Measure.isProbabilityMeasure_map_iff meas_addmap.aemeasurable).2 inferInstance

omit [DecidableEq ι] in
lemma integral_Law (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) (v : ι → ℝ) :
    ∫ w, ∏ i, q φ i (w i + v i) ∂Law n = Phi φ n v := by
  have hc : Continuous fun w : ι → ℝ => ∏ i, q φ i (w i + v i) :=
    continuous_finsetProd _ fun i _ => (q_cont φ i).comp (by fun_prop)
  have hb : ∀ w : ι → ℝ, |∏ i, q φ i (w i + v i)| ≤ bd φ := fun w => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => q_bdd φ i _)
  unfold Law
  rw [integral_map meas_addmap.aemeasurable hc.aestronglyMeasurable, integral_prod]
  · unfold Phi pp
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    simp only
    rw [integral_fintype_prod_eq_prod (fun (i : ι) (y : ℝ) => q φ i (c + y + v i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold rr avg
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only; congr 1; ring
  · exact integrable_bdd _ ((hc.comp (by fun_prop)).aestronglyMeasurable) (fun p => hb _)

/-- the test function `∏ φ_i(w_i)` -/
def tf (φ : ι → ℝ →ᵇ ℝ≥0) (w : ι → ℝ) : ℝ≥0∞ := ∏ i, (φ i (w i) : ℝ≥0∞)

omit [DecidableEq ι] in
lemma tf_meas (φ : ι → ℝ →ᵇ ℝ≥0) : Measurable (tf φ) := by
  unfold tf
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  exact ((φ i).continuous.measurable.comp (measurable_pi_apply i)).coe_nnreal_ennreal

omit [DecidableEq ι] in
lemma tf_pos (φ : ι → ℝ →ᵇ ℝ≥0) (w : ι → ℝ) :
    tf φ (fun i => max (w i) 0) = ENNReal.ofReal (∏ i, q φ i (w i)) := by
  unfold tf q
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => NNReal.coe_nonneg _)]
  simp

omit [DecidableEq ι] in
lemma lintegral_Law (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) (v : ι → ℝ) :
    ∫⁻ w, tf φ (fun i => max (w i + v i) 0) ∂Law n = ENNReal.ofReal (Phi φ n v) := by
  have hc : Continuous fun w : ι → ℝ => ∏ i, q φ i (w i + v i) :=
    continuous_finsetProd _ fun i _ => (q_cont φ i).comp (by fun_prop)
  have hb : ∀ w : ι → ℝ, |∏ i, q φ i (w i + v i)| ≤ bd φ := fun w => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => q_bdd φ i _)
  rw [← integral_Law, ofReal_integral_eq_lintegral_ofReal]
  · exact lintegral_congr fun w => tf_pos φ (fun i => w i + v i)
  · exact integrable_bdd _ hc.aestronglyMeasurable hb
  · exact Eventually.of_forall fun w => Finset.prod_nonneg fun i _ => q_nonneg φ i _

lemma exp_ae_nonneg {r : ℝ} : ∀ᵐ s ∂expMeasure r, 0 ≤ s := by
  have : expMeasure r (Iio 0) = 0 := by
    have : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
    rw [this, withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  rw [ae_iff]
  simp only [not_le]
  exact this

lemma erl_ae_nonneg (m : ℕ) : ∀ᵐ s ∂erl m, 0 ≤ s := by
  induction m with
  | zero =>
    have : ∀ᵐ s ∂(Measure.dirac (0:ℝ)), 0 ≤ s := by rw [ae_dirac_eq]; exact le_rfl (a := (0:ℝ))
    exact this
  | succ m ih =>
    have : ∀ᵐ s ∂(Measure.conv (erl m) (expMeasure 1)), 0 ≤ s := by
      unfold Measure.conv
      rw [ae_map_iff (by fun_prop) measurableSet_Ici]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ih,
        Measure.quasiMeasurePreserving_snd.ae (exp_ae_nonneg (r := 1))] with p h1 h2
      exact add_nonneg h1 h2
    exact this

omit [DecidableEq ι] in
lemma Law_ae_nonneg (n : State ι) : ∀ᵐ w ∂Law n, ∀ i, 0 ≤ w i := by
  unfold Law
  rw [ae_map_iff meas_addmap.aemeasurable]
  · have h2 : ∀ᵐ y ∂(Measure.pi fun i => erl (n (some i))), ∀ i, 0 ≤ y i := by
      rw [ae_all_iff]
      intro i
      exact (Measure.tendsto_eval_ae_ae (μ := fun i => erl (n (some i))) (i := i)).eventually
        (erl_ae_nonneg (n (some i)))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (erl_ae_nonneg (n none)),
      Measure.quasiMeasurePreserving_snd.ae h2] with p h1 h2 i
    exact add_nonneg h1 (h2 i)
  · exact measurableSet_setOf.2 (by fun_prop)

omit [DecidableEq ι] in
lemma lintegral_nu (π : State ι → ℝ≥0∞) {f : (ι → ℝ) → ℝ≥0∞} :
    ∫⁻ w, f w ∂nu π = ∑' n, π n * ∫⁻ w, f w ∂Law n := by
  unfold nu
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]

omit [DecidableEq ι] in
lemma nu_tf (π : State ι → ℝ≥0∞) (φ : ι → ℝ →ᵇ ℝ≥0) :
    ∫⁻ w, tf φ w ∂nu π = ∑' n, π n * ENNReal.ofReal (Phi φ n 0) := by
  rw [lintegral_nu]
  refine tsum_congr fun n => ?_
  congr 1
  rw [← lintegral_Law]
  refine lintegral_congr_ae ?_
  filter_upwards [Law_ae_nonneg n] with w hw
  congr 1
  funext i
  simp [max_eq_left (hw i)]

omit [DecidableEq ι] in
lemma nu_ae_nonneg (π : State ι → ℝ≥0∞) : ∀ᵐ w ∂nu π, ∀ i, 0 ≤ w i := by
  unfold nu
  rw [Measure.ae_sum_iff]
  intro n
  exact Measure.ae_smul_measure (Law_ae_nonneg n) _

/-! ### The marked arrival process -/

/-- Job types carry the discrete σ-algebra. -/
instance instMeasOpt : MeasurableSpace (Option ι) := ⊤

instance : DiscreteMeasurableSpace (Option ι) := ⟨fun _ => trivial⟩

/-- Capacity consumption of type `j` at link `i` (the matrix `A` of the paper). -/
def A (i : ι) (j : Option ι) : ℝ := if j = none ∨ j = some i then 1 else 0

/-- total arrival rate -/
def Lam (lam : Option ι → ℝ≥0) : ℝ≥0 := ∑ j, lam j

/-- Law of the type of an arriving job. -/
def typ (lam : Option ι → ℝ≥0) : Measure (Option ι) :=
  ∑ j, ((lam j / Lam lam : ℝ≥0) : ℝ≥0∞) • Measure.dirac j

/-- A mark: interarrival time, type, size. -/
abbrev Mark (ι : Type) := ℝ × Option ι × ℝ

/-- Law of one mark. The superposition of the Poisson arrival streams has exponential gaps with
rate `Lam`, and types are independent with probabilities `lam j / Lam`; sizes are mean-one
exponentials. -/
def markLaw (lam : Option ι → ℝ≥0) : Measure (Mark ι) :=
  (expMeasure (Lam lam)).prod ((typ lam).prod (expMeasure 1))

/-- Change of the netflow at link `i` over one gap followed by one arrival. -/
def incr (m : Mark ι) (i : ι) : ℝ := A i m.2.1 * m.2.2 - m.1

/-- One step of the workload recursion. -/
def T (m : Mark ι) (w : ι → ℝ) (i : ι) : ℝ := max (w i + incr m i) 0

omit [DecidableEq ι] in
lemma typ_prob {lam : Option ι → ℝ≥0} (h : Lam lam ≠ 0) : IsProbabilityMeasure (typ lam) := by
  constructor
  unfold typ
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofNNReal_finsetSum, ← Finset.sum_div]
  have : (∑ j, lam j) / Lam lam = 1 := div_self h
  rw [this]; rfl

omit [Fintype ι] in
lemma meas_A (i : ι) : Measurable (A i) := .of_discrete

omit [Fintype ι] in
lemma meas_incr (i : ι) : Measurable fun m : Mark ι => incr m i := by
  unfold incr
  exact (((meas_A i).comp (measurable_fst.comp measurable_snd)).mul
    (measurable_snd.comp measurable_snd)).sub measurable_fst

lemma meas_T : Measurable fun p : Mark ι × (ι → ℝ) => T p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold T
  exact (((measurable_pi_apply i).comp measurable_snd).add
    ((meas_incr i).comp measurable_fst)).max measurable_const

lemma Phi_add (φ : ι → ℝ →ᵇ ℝ≥0) (n : State ι) (j : Option ι) (v : ι → ℝ) :
    ∫ s, Phi φ n (fun i => A i j * s + v i) ∂expMeasure 1 = Phi φ (add j n) v := by
  cases j with
  | none =>
    let h : ℝ → ℝ := fun c => pp φ n (fun i => c + v i)
    have hc : Continuous h := (pp_cont φ n).comp (by fun_prop)
    have hb : ∀ x, |h x| ≤ bd φ := fun x => pp_bdd φ n _
    have e : Phi φ (add none n) v = avg (erl (n none + 1)) h 0 := by
      unfold Phi avg pp
      simp only [add, Function.update_self, zero_add]
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      simp only [h, pp]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Function.update_of_ne (by simp)]
    rw [e, avg_succ _ hc hb]
    unfold Phi avg
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    simp only [h, A, true_or, ite_true, one_mul, zero_add]
    congr 1; funext i; ring
  | some i =>
    unfold Phi
    rw [integral_integral_swap]
    · simp only [add]
      rw [Function.update_of_ne (by simp)]
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      simp only
      have e1 : ∀ s : ℝ, pp φ n (fun l => c + (A l (some i) * s + v l))
          = (∏ l ∈ Finset.univ.erase i, rr φ l (n (some l)) (c + v l))
            * rr φ i (n (some i)) (c + v i + s) := by
        intro s
        unfold pp
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        congr 1
        · refine Finset.prod_congr rfl fun l hl => ?_
          have : i ≠ l := (Finset.ne_of_mem_erase hl).symm
          congr 1; simp [A, this]
        · congr 1; simp [A]; ring
      have e2 : pp φ (Function.update n (some i) (n (some i) + 1)) (fun l => c + v l)
          = (∏ l ∈ Finset.univ.erase i, rr φ l (n (some l)) (c + v l))
            * rr φ i (n (some i) + 1) (c + v i) := by
        unfold pp
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        congr 1
        · refine Finset.prod_congr rfl fun l hl => ?_
          have : (some l) ≠ (some i) := by simpa using Finset.ne_of_mem_erase hl
          rw [Function.update_of_ne this]
        · rw [Function.update_self]
      simp only [e1]
      rw [e2, integral_const_mul, rr_succ]
      rfl
    · refine integrable_bdd _ ?_ (fun x => pp_bdd φ n _)
      exact ((pp_cont φ n).comp (by fun_prop)).aestronglyMeasurable

lemma step_tf {lam : Option ι → ℝ≥0} (hL : Lam lam ≠ 0) (π : State ι → ℝ≥0∞)
    (φ : ι → ℝ →ᵇ ℝ≥0) :
    ∫⁻ p, tf φ (T p.1 p.2) ∂((markLaw lam).prod (nu π))
      = ∑' n, π n * ∑ j, ((lam j / Lam lam : ℝ≥0) : ℝ≥0∞)
          * ENNReal.ofReal (GG (Lam lam) φ (add j n)) := by
  have hLpos : (0:ℝ) < Lam lam := by exact_mod_cast pos_iff_ne_zero.2 hL
  have hprob : IsProbabilityMeasure (expMeasure (Lam lam)) := isProbabilityMeasure_expMeasure hLpos
  have hprob2 : IsProbabilityMeasure (typ lam) := typ_prob hL
  have hsf : SFinite (nu π) := by unfold nu; infer_instance
  rw [lintegral_prod (fun p : Mark ι × (ι → ℝ) => tf φ (T p.1 p.2))
    ((tf_meas φ).comp meas_T).aemeasurable]
  have e1 : ∀ m : Mark ι, ∫⁻ w, tf φ (T m w) ∂nu π
      = ∑' n, π n * ENNReal.ofReal (Phi φ n (incr m)) := by
    intro m
    rw [lintegral_nu]
    refine tsum_congr fun n => ?_
    rw [← lintegral_Law]; rfl
  simp only [e1]
  have hmm : ∀ n, Measurable fun m : Mark ι => ENNReal.ofReal (Phi φ n (incr m)) := fun n =>
    ((Phi_cont φ n).measurable.comp (measurable_pi_iff.2 fun i => meas_incr i)).ennreal_ofReal
  rw [lintegral_tsum (fun n => ((hmm n).const_mul _).aemeasurable)]
  refine tsum_congr fun n => ?_
  rw [lintegral_const_mul _ (hmm n)]
  congr 1
  unfold markLaw
  rw [lintegral_prod _ (hmm n).aemeasurable]
  have e2 : ∀ t : ℝ, ∫⁻ y, ENNReal.ofReal (Phi φ n (incr (t, y))) ∂(typ lam).prod (expMeasure 1)
      = ∑ j, ((lam j / Lam lam : ℝ≥0) : ℝ≥0∞)
          * ENNReal.ofReal (Phi φ (add j n) (fun _ => -t)) := by
    intro t
    rw [lintegral_prod (fun y : Option ι × ℝ => ENNReal.ofReal (Phi φ n (incr (t, y))))
      ((hmm n).comp (measurable_const.prodMk measurable_id)).aemeasurable]
    unfold typ
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    congr 1
    rw [← Phi_add, ofReal_integral_eq_lintegral_ofReal]
    · rfl
    · refine integrable_bdd _ ?_ (fun s => Phi_bdd φ n _)
      exact ((Phi_cont φ n).comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun s => Phi_nonneg φ n _
  simp only [e2]
  have hm3 : ∀ j, Measurable fun t : ℝ => ENNReal.ofReal (Phi φ (add j n) (fun _ => -t)) := fun j =>
    ((Phi_cont φ _).comp (by fun_prop)).measurable.ennreal_ofReal
  rw [lintegral_finsetSum _ (fun j _ => (hm3 j).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_const_mul _ (hm3 j)]
  congr 1
  unfold GG
  rw [ofReal_integral_eq_lintegral_ofReal]
  · refine integrable_bdd _ ?_ (fun s => Phi_bdd φ _ _)
    exact ((Phi_cont φ _).comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => Phi_nonneg φ _ _

omit [DecidableEq ι] in
lemma ext_tf {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    (h : ∀ φ : ι → ℝ →ᵇ ℝ≥0, ∫⁻ w, tf φ w ∂μ = ∫⁻ w, tf φ w ∂ν) : μ = ν := by
  let f : (ι → ℝ) → (ι → ℝ) × (Empty → ℝ) := fun w => (w, fun e => e.elim)
  have hf : Measurable f := by fun_prop
  have hm : μ.map f = ν.map f := by
    refine Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction
      (X := fun _ : ι => ℝ) (Y := fun _ : Empty => ℝ) fun φ g => ?_
    have hmeas : Measurable fun p : (ι → ℝ) × (Empty → ℝ) =>
        (((∏ i, φ i (p.1 i)) * ∏ j, g j (p.2 j) : ℝ≥0) : ℝ≥0∞) := by
      refine Measurable.coe_nnreal_ennreal ?_
      refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ =>
        (φ i).continuous.measurable.comp (by fun_prop))
        (Finset.measurable_fun_prod _ fun i _ => (g i).continuous.measurable.comp (by fun_prop))
    have := h φ
    simp only [← ENNReal.coe_mul, ← ENNReal.ofNNReal_finsetProd] at hmeas ⊢
    rw [lintegral_map hmeas hf, lintegral_map hmeas hf]
    simpa [f, tf] using this
  have hb : ∀ μ : Measure (ι → ℝ), (μ.map f).map Prod.fst = μ := fun μ => by
    rw [Measure.map_map measurable_fst hf]
    exact Measure.map_id
  rw [← hb μ, hm, hb ν]

omit [DecidableEq ι] in
lemma nu_prob {π : State ι → ℝ≥0∞} (h : ∑' n, π n = 1) : IsProbabilityMeasure (nu π) := by
  constructor
  have := lintegral_nu π (f := fun _ => 1)
  simpa [h] using this

/-- The workload law of a stationary UFOS state is invariant under the workload recursion. -/
lemma nu_inv {lam : Option ι → ℝ≥0} (hL : Lam lam ≠ 0) {π : State ι → ℝ≥0∞}
    (h : IsStationary ufos lam π) :
    ((markLaw lam).prod (nu π)).map (fun p => T p.1 p.2) = nu π := by
  have hLpos : (0:ℝ) < Lam lam := by exact_mod_cast pos_iff_ne_zero.2 hL
  have hprob : IsProbabilityMeasure (nu π) := nu_prob h.total
  symm
  refine ext_tf fun φ => ?_
  rw [lintegral_map (tf_meas φ) meas_T, step_tf hL, nu_tf]
  have hGn : ∀ n, 0 ≤ GG (Lam lam) φ n := fun n => integral_nonneg fun _ => Phi_nonneg φ n _
  let G : State ι → ℝ≥0∞ := fun n => ENNReal.ofReal (GG (Lam lam) φ n)
  have hst : ∀ n, (∑ j, (lam j : ℝ≥0∞) + ∑ j, (ufos n j : ℝ≥0∞)) * G n
      = (Lam lam : ℝ≥0∞) * ENNReal.ofReal (Phi φ n 0) + ∑ j, (ufos n j : ℝ≥0∞) * G (sub j n) := by
    intro n
    have hs := congrArg ENNReal.ofReal (star hLpos φ n)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (mul_nonneg hLpos.le (Phi_nonneg φ n 0))
        (Finset.sum_nonneg fun j _ => mul_nonneg (NNReal.coe_nonneg _) (hGn _)),
      ENNReal.ofReal_mul hLpos.le,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => NNReal.coe_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (NNReal.coe_nonneg _) (hGn _))] at hs
    simp only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hs
    have hl : (∑ j, (lam j : ℝ≥0∞)) = (Lam lam : ℝ≥0∞) := by
      unfold Lam; rw [ENNReal.ofNNReal_finsetSum]
    rw [hl]
    exact hs
  have hw := weak ufos_adm h G
  simp only [hst, mul_add] at hw
  rw [tsum_add] at hw
  have hfin : ∑' n, π n * ∑ j, (ufos n j : ℝ≥0∞) * G (sub j n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' n, π n * (Fintype.card (Option ι) • ENNReal.ofReal (bd φ)))
      ?_ (ENNReal.tsum_le_tsum fun n => mul_le_mul_right ?_ (π n))
    · rw [ENNReal.tsum_mul_right, h.total, one_mul, nsmul_eq_mul]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    · refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (bd φ)) fun j _ => ?_).trans (by simp)
      have h1 : (ufos n j : ℝ≥0∞) ≤ 1 := by exact_mod_cast ufos_le_one n j
      refine (mul_le_of_le_one_left' h1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hp2 : IsProbabilityMeasure (expMeasure (Lam lam)) := isProbabilityMeasure_expMeasure hLpos
      have := norm_integral_le_of_norm_le_const (μ := expMeasure (Lam lam))
        (f := fun t => Phi φ (sub j n) (fun _ => -t)) (C := bd φ)
        (Eventually.of_forall fun c => Phi_bdd φ _ _)
      refine (le_abs_self _).trans ?_
      simpa [GG] using this
  have hw2 := (ENNReal.add_left_inj hfin).1 hw
  have hL0 : (Lam lam : ℝ≥0∞) ≠ 0 := by exact_mod_cast hL
  refine (ENNReal.mul_right_inj hL0 ENNReal.coe_ne_top).1 ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  calc ∑' n, (Lam lam : ℝ≥0∞) * (π n * ENNReal.ofReal (Phi φ n 0))
      = ∑' n, π n * ((Lam lam : ℝ≥0∞) * ENNReal.ofReal (Phi φ n 0)) :=
        tsum_congr fun n => by ring
    _ = ∑' n, π n * ∑ j, (lam j : ℝ≥0∞) * G (add j n) := hw2
    _ = ∑' n, (Lam lam : ℝ≥0∞) * (π n * ∑ j, ((lam j / Lam lam : ℝ≥0) : ℝ≥0∞)
          * ENNReal.ofReal (GG (Lam lam) φ (add j n))) := by
        refine tsum_congr fun n => ?_
        have e : ∑ j, (lam j : ℝ≥0∞) * G (add j n) = (Lam lam : ℝ≥0∞)
            * ∑ j, ((lam j / Lam lam : ℝ≥0) : ℝ≥0∞) * G (add j n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ hL]
        rw [e, mul_left_comm]

end PartD

section PartE

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Means -/

lemma exp_integrable {r : ℝ} (hr : 0 < r) : Integrable (fun t : ℝ => t) (expMeasure r) := by
  have e : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  rw [e, integrable_withDensity_iff (f := exponentialPDF r)
    (show Measurable (exponentialPDF r) from (measurable_exponentialPDFReal r).ennreal_ofReal)
    (Eventually.of_forall fun x => by simp [exponentialPDF])]
  have h : IntegrableOn (fun x : ℝ => x ^ ((2:ℝ) - 1) * Real.exp (-(r * x))) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
    have := Real.Gamma_pos_of_pos (s := 2) (by norm_num)
    positivity
  have h2 : Integrable ((Ioi (0:ℝ)).indicator
      fun x => r * (x ^ ((2:ℝ) - 1) * Real.exp (-(r * x)))) :=
    (integrable_indicator_iff measurableSet_Ioi).2 (h.const_mul r)
  refine h2.congr (Eventually.of_forall fun x => ?_)
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [indicator_of_notMem (by simpa using hx.le)]
    simp [exponentialPDF_of_neg hx]
  · subst hx; simp
  · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx)]
    norm_num
    rw [exponentialPDF_of_nonneg hx.le, ENNReal.toReal_ofReal (by positivity)]
    ring_nf

lemma exp_mean {r : ℝ} (hr : 0 < r) : ∫ t, t ∂expMeasure r = 1 / r := by
  rw [integral_exp hr]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) (by norm_num) hr
  have hG : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have e : ∀ t : ℝ, r * Real.exp (-(r * t)) * t
      = r * (t ^ ((2:ℝ) - 1) * Real.exp (-(r * t))) := fun t => by
    norm_num; ring
  simp only [e]
  rw [integral_const_mul, h, hG]
  have : ((1:ℝ) / r) ^ (2:ℝ) = (1 / r) ^ 2 := by
    exact_mod_cast Real.rpow_natCast (1 / r) 2
  rw [this]; field_simp

lemma exp_lmean {r : ℝ} (hr : 0 < r) : ∫⁻ t, ENNReal.ofReal t ∂expMeasure r = ENNReal.ofReal (1 / r) := by
  rw [← exp_mean hr, ofReal_integral_eq_lintegral_ofReal (exp_integrable hr) exp_ae_nonneg]

lemma erl_lmean (m : ℕ) : ∫⁻ y, ENNReal.ofReal y ∂erl m = m := by
  induction m with
  | zero =>
    have : ∫⁻ y, ENNReal.ofReal y ∂(Measure.dirac (0:ℝ)) = ((0:ℕ) : ℝ≥0∞) := by simp
    exact this
  | succ m ih =>
    have : ∫⁻ y, ENNReal.ofReal y ∂(Measure.conv (erl m) (expMeasure 1)) = ((m + 1 : ℕ) : ℝ≥0∞) := by
      unfold Measure.conv
      rw [lintegral_map ENNReal.measurable_ofReal (by fun_prop),
        lintegral_prod _ (by fun_prop)]
      have e : ∀ᵐ x ∂erl m, ∫⁻ y, ENNReal.ofReal (x + y) ∂expMeasure 1
          = ENNReal.ofReal x + 1 := by
        filter_upwards [erl_ae_nonneg m] with x hx
        have e2 : ∫⁻ y, ENNReal.ofReal (x + y) ∂expMeasure 1
            = ∫⁻ y, (ENNReal.ofReal x + ENNReal.ofReal y) ∂expMeasure 1 := by
          refine lintegral_congr_ae ?_
          filter_upwards [exp_ae_nonneg (r := 1)] with y hy
          exact ENNReal.ofReal_add hx hy
        rw [e2, lintegral_add_left measurable_const, exp_lmean one_pos]
        simp
      simp only
      rw [lintegral_congr_ae e, lintegral_add_right _ measurable_const, ih]
      simp
    exact this

/-! ### The netflow random walk -/

instance (lam : Option ι → ℝ≥0) : SFinite (typ lam) := by unfold typ; infer_instance

/-- Sequences of marks. -/
abbrev Om (ι : Type) := ℕ → Mark ι

/-- The canonical law of the marked arrival process. -/
def Pr (lam : Option ι → ℝ≥0) : Measure (Om ι) := Measure.infinitePi fun _ => markLaw lam

omit [DecidableEq ι] in
lemma markLaw_prob {lam : Option ι → ℝ≥0} (hL : Lam lam ≠ 0) :
    IsProbabilityMeasure (markLaw lam) := by
  have hLpos : (0:ℝ) < Lam lam := by exact_mod_cast pos_iff_ne_zero.2 hL
  have hprob : IsProbabilityMeasure (expMeasure (Lam lam)) := isProbabilityMeasure_expMeasure hLpos
  have hprob2 : IsProbabilityMeasure (typ lam) := typ_prob hL
  unfold markLaw; infer_instance

/-- Netflow at link `i` after `k` arrivals. -/
def S (k : ℕ) (ω : Om ι) (i : ι) : ℝ := ∑ l ∈ Finset.range k, incr (ω l) i

lemma incr_int {lam : Option ι → ℝ≥0} (hL : Lam lam ≠ 0) (i : ι) :
    Integrable (fun m : Mark ι => incr m i) (markLaw lam)
      ∧ ∫ m, incr m i ∂markLaw lam = (rho lam i - 1) / Lam lam := by
  have hLpos : (0:ℝ) < Lam lam := by exact_mod_cast pos_iff_ne_zero.2 hL
  have hprob : IsProbabilityMeasure (expMeasure (Lam lam)) := isProbabilityMeasure_expMeasure hLpos
  have hprob2 : IsProbabilityMeasure (typ lam) := typ_prob hL
  have hA : Integrable (A i) (typ lam) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Eventually.of_forall fun j => by unfold A; split_ifs <;> simp)
  have hAm : ∫ j, A i j ∂typ lam = rho lam i / Lam lam := by
    unfold typ
    rw [integral_finsetSum_measure]
    · simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]
      rw [Fintype.sum_option, Finset.sum_eq_single i]
      · simp [A, rho]; ring
      · intro l _ hl
        have : ¬ (some l = some i) := by simpa using hl
        simp [A, hl]
      · simp
    · intro j _
      refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
      exact integrable_dirac (by simp)
  have h1 : Integrable (fun m : Mark ι => m.1) (markLaw lam) :=
    (exp_integrable hLpos).comp_fst _
  have h2 : Integrable (fun y : Option ι × ℝ => A i y.1 * y.2) ((typ lam).prod (expMeasure 1)) :=
    hA.mul_prod (exp_integrable one_pos)
  have h3 : Integrable (fun m : Mark ι => A i m.2.1 * m.2.2) (markLaw lam) := h2.comp_snd _
  refine ⟨h3.sub h1, ?_⟩
  unfold incr
  rw [integral_sub h3 h1]
  have e1 : ∫ m : Mark ι, m.1 ∂markLaw lam = 1 / Lam lam := by
    unfold markLaw
    rw [integral_fun_fst (fun t : ℝ => t), exp_mean hLpos]; simp
  have e2 : ∫ m : Mark ι, A i m.2.1 * m.2.2 ∂markLaw lam = rho lam i / Lam lam := by
    unfold markLaw
    rw [integral_fun_snd (fun y : Option ι × ℝ => A i y.1 * y.2),
      integral_prod_mul (fun j => A i j) (fun s : ℝ => s), hAm, exp_mean one_pos]
    simp
  rw [e1, e2]; ring

lemma S_tendsto {lam : Option ι → ℝ≥0} (hL : Lam lam ≠ 0) (i : ι) (hr : rho lam i < 1) :
    ∀ᵐ ω ∂Pr lam, Tendsto (fun k => S k ω i) atTop atBot := by
  have hp := markLaw_prob hL
  have hLpos : (0:ℝ) < Lam lam := by exact_mod_cast pos_iff_ne_zero.2 hL
  obtain ⟨hi, hm⟩ := incr_int hL i
  have hmp : ∀ l, MeasurePreserving (fun ω : Om ι => ω l) (Pr lam) (markLaw lam) := fun l =>
    measurePreserving_eval_infinitePi (fun _ => markLaw lam) l
  have hid : ∀ l, IdentDistrib (fun ω : Om ι => incr (ω l) i) (fun m : Mark ι => incr m i)
      (Pr lam) (markLaw lam) := fun l =>
    ⟨((meas_incr i).comp (measurable_pi_apply l)).aemeasurable, (meas_incr i).aemeasurable, by
      have : (fun ω : Om ι => incr (ω l) i) = (fun m : Mark ι => incr m i) ∘ fun ω => ω l := rfl
      rw [this, ← Measure.map_map (meas_incr i) (measurable_pi_apply l), (hmp l).map_eq]⟩
  have hs := strong_law_ae_real (μ := Pr lam) (fun l ω => incr (ω l) i)
    ((hid 0).symm.integrable_snd hi)
    (fun a b hab => (iIndepFun_infinitePi (P := fun _ : ℕ => markLaw lam)
      (X := fun _ m => incr m i) (fun _ => meas_incr i)).indepFun hab)
    (fun l => (hid l).trans (hid 0).symm)
  have hmean : ∫ ω, incr (ω 0) i ∂Pr lam = (rho lam i - 1) / Lam lam := by
    rw [← hm, (hid 0).integral_eq]
  filter_upwards [hs] with ω hω
  rw [hmean] at hω
  have hneg : ((rho lam i : ℝ) - 1) / Lam lam < 0 := by
    refine div_neg_of_neg_of_pos ?_ hLpos
    have : (rho lam i : ℝ) < 1 := by exact_mod_cast hr
    linarith
  have h2 := hω.neg_mul_atTop hneg tendsto_natCast_atTop_atTop
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have : (k:ℝ) ≠ 0 := by positivity
  simp only [S]
  field_simp

/-- Backward workload recursion started from `w`. -/
def B : ℕ → Om ι → (ι → ℝ) → (ι → ℝ)
  | 0, _, w => w
  | k + 1, ω, w => B k ω (T (ω k) w)

/-- Running maximum of the netflow. -/
def R : ℕ → Om ι → ι → ℝ
  | 0, _, _ => 0
  | k + 1, ω, i => max (R k ω i) (S k ω i)

omit [Fintype ι] in
lemma B_eq (k : ℕ) (ω : Om ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (i : ι) :
    B k ω w i = max (R k ω i) (S k ω i + w i) := by
  induction k generalizing w with
  | zero => simp [B, R, S, hw i]
  | succ k ih =>
    rw [B, ih (T (ω k) w) (fun i => le_max_right _ _)]
    simp only [R, T, S, Finset.sum_range_succ]
    rw [max_assoc, ← max_add_add_left, add_zero, max_comm (_ + (w i + _))]
    congr 2
    ring

omit [Fintype ι] in
lemma meas_S (k : ℕ) (i : ι) : Measurable fun ω : Om ι => S k ω i := by
  unfold S
  exact Finset.measurable_fun_sum _ fun l _ => (meas_incr i).comp (measurable_pi_apply l)

lemma meas_B (k : ℕ) : Measurable fun p : Om ι × (ι → ℝ) => B k p.1 p.2 := by
  induction k with
  | zero => exact measurable_snd
  | succ k ih =>
    have h0 : Measurable fun p : Om ι × (ι → ℝ) => p.1 k :=
      (measurable_pi_apply k).comp measurable_fst
    have h1 : Measurable fun p : Om ι × (ι → ℝ) => (p.1 k, p.2) := h0.prodMk measurable_snd
    have h2 : Measurable ((fun q : Mark ι × (ι → ℝ) => T q.1 q.2) ∘
        fun p : Om ι × (ι → ℝ) => (p.1 k, p.2)) := Measurable.comp meas_T h1
    have h3 : Measurable fun p : Om ι × (ι → ℝ) => (p.1, T (p.1 k) p.2) :=
      measurable_fst.prodMk h2
    exact Measurable.comp ih h3

/-- extension of finitely many marks by a default mark -/
def ext (k : ℕ) (x : (Finset.range k) → Mark ι) : Om ι := fun l =>
  if h : l ∈ Finset.range k then x ⟨l, h⟩ else (0, none, 0)

omit [Fintype ι] in
lemma meas_ext (k : ℕ) : Measurable (ext k : ((Finset.range k) → Mark ι) → Om ι) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold ext
  by_cases h : l ∈ Finset.range k
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

omit [Fintype ι] in
lemma B_congr (k : ℕ) (ω ω' : Om ι) (h : ∀ l, l < k → ω l = ω' l) (w : ι → ℝ) :
    B k ω w = B k ω' w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [B, B, h k (by omega), ih (fun l hl => h l (by omega))]

/-- The invariant law is preserved by the backward recursion. -/
lemma B_law {lam : Option ι → ℝ≥0} (hL : Lam lam ≠ 0) {π : State ι → ℝ≥0∞}
    (hπ : IsStationary ufos lam π) (k : ℕ) {h : (ι → ℝ) → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ ω, ∫⁻ w, h (B k ω w) ∂nu π ∂Pr lam = ∫⁻ w, h w ∂nu π := by
  have hp := markLaw_prob hL
  have hPr : IsProbabilityMeasure (Pr lam) := by unfold Pr; infer_instance
  have hnu : IsProbabilityMeasure (nu π) := nu_prob hπ.total
  induction k with
  | zero => simp [B]
  | succ k ih =>
    rw [← ih]
    let X : Om ι → ((Finset.range k) → Mark ι) := fun ω l => ω l
    have hX : Measurable X := by fun_prop
    let H : ((Finset.range k) → Mark ι) × Mark ι → ℝ≥0∞ := fun p =>
      ∫⁻ w, h (B k (ext k p.1) (T p.2 w)) ∂nu π
    have hH : Measurable H := by
      refine Measurable.lintegral_prod_right'
        (f := fun q : (((Finset.range k) → Mark ι) × Mark ι) × (ι → ℝ) =>
          h (B k (ext k q.1.1) (T q.1.2 q.2))) ?_
      refine hm.comp ((meas_B k).comp (Measurable.prodMk ?_ ?_))
      · exact (meas_ext k).comp (measurable_fst.comp measurable_fst)
      · exact meas_T.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hBX : ∀ (ω : Om ι) w, B k (ext k (X ω)) w = B k ω w := fun ω w =>
      B_congr k _ _ (fun l hl => by simp [ext, X, hl]) w
    have hind : IndepFun X (fun ω : Om ι => ω k) (Pr lam) := by
      have h1 := (iIndepFun_infinitePi (P := fun _ : ℕ => markLaw lam)
        (X := fun _ m => m) (fun _ => measurable_id)).indepFun_finset
          (Finset.range k) {k} (by simp) (fun l => measurable_pi_apply l)
      exact h1.comp (φ := fun x => x)
        (ψ := fun x : ((({k} : Finset ℕ)) → Mark ι) => x ⟨k, Finset.mem_singleton_self k⟩)
        measurable_id (measurable_pi_apply _)
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable
      (measurable_pi_apply k).aemeasurable).1 hind
    have hev : (Pr lam).map (fun ω : Om ι => ω k) = markLaw lam :=
      (measurePreserving_eval_infinitePi (fun _ => markLaw lam) k).map_eq
    rw [hev] at hmap
    have step : ∀ x : (Finset.range k) → Mark ι, ∫⁻ m, H (x, m) ∂markLaw lam
        = ∫⁻ w, h (B k (ext k x) w) ∂nu π := by
      intro x
      have hm2 : Measurable fun w => h (B k (ext k x) w) :=
        hm.comp ((meas_B k).comp (measurable_const.prodMk measurable_id))
      conv_rhs => rw [← nu_inv hL hπ]
      rw [lintegral_map hm2 meas_T, lintegral_prod
        (fun a : Mark ι × (ι → ℝ) => h (B k (ext k x) (T a.1 a.2))) (hm2.comp meas_T).aemeasurable]
    calc ∫⁻ ω, ∫⁻ w, h (B (k + 1) ω w) ∂nu π ∂Pr lam
        = ∫⁻ ω, H (X ω, ω k) ∂Pr lam := by
          refine lintegral_congr fun ω => lintegral_congr fun w => ?_
          rw [B, hBX]
      _ = ∫⁻ p, H p ∂((Pr lam).map fun ω => (X ω, ω k)) :=
          (lintegral_map hH (hX.prodMk (measurable_pi_apply k))).symm
      _ = ∫⁻ x, ∫⁻ m, H (x, m) ∂markLaw lam ∂(Pr lam).map X := by
          have hpX : IsProbabilityMeasure ((Pr lam).map X) :=
            (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hPr
          rw [hmap, lintegral_prod _ hH.aemeasurable]
      _ = ∫⁻ x, ∫⁻ w, h (B k (ext k x) w) ∂nu π ∂(Pr lam).map X := by simp only [step]
      _ = ∫⁻ ω, ∫⁻ w, h (B k (ext k (X ω)) w) ∂nu π ∂Pr lam := by
          rw [lintegral_map _ hX]
          refine Measurable.lintegral_prod_right'
            (f := fun q : ((Finset.range k) → Mark ι) × (ι → ℝ) => h (B k (ext k q.1) q.2)) ?_
          exact hm.comp ((meas_B k).comp (((meas_ext k).comp measurable_fst).prodMk measurable_snd))
      _ = _ := by simp only [hBX]

/-- Supremum of the netflow over the arrival epochs. -/
def Msup (ω : Om ι) (i : ι) : ℝ := ⨆ k, S k ω i

omit [Fintype ι] in
lemma R_tendsto {ω : Om ι} {i : ι} (h : Tendsto (fun k => S k ω i) atTop atBot) :
    Tendsto (fun k => R k ω i) atTop (𝓝 (Msup ω i)) := by
  have hb : BddAbove (range fun k => S k ω i) := bddAbove_range_of_tendsto_atTop_atBot h
  have hS0 : S 0 ω i = 0 := by simp [S]
  have hmono : Monotone fun k => R k ω i := monotone_nat_of_le_succ fun k => le_max_left _ _
  have hle : ∀ k, R k ω i ≤ Msup ω i := by
    intro k
    induction k with
    | zero =>
      have := le_ciSup hb 0
      simp only [hS0] at this
      exact this
    | succ k ih => exact max_le ih (le_ciSup hb k)
  have hb2 : BddAbove (range fun k => R k ω i) := ⟨Msup ω i, by rintro _ ⟨k, rfl⟩; exact hle k⟩
  have e : Msup ω i = ⨆ k, R k ω i := by
    refine le_antisymm (ciSup_le fun k => ?_) (ciSup_le hle)
    exact (le_max_right _ _).trans (le_ciSup hb2 (k + 1))
  rw [e]
  exact tendsto_atTop_ciSup hmono hb2

omit [Fintype ι] in
lemma B_tendsto {ω : Om ι} (h : ∀ i, Tendsto (fun k => S k ω i) atTop atBot) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) : Tendsto (fun k => B k ω w) atTop (𝓝 (Msup ω)) := by
  rw [tendsto_pi_nhds]
  intro i
  refine (R_tendsto (h i)).congr' ?_
  filter_upwards [(h i).eventually (eventually_le_atBot (-w i))] with k hk
  rw [B_eq k ω w hw i, max_eq_left]
  have h0 : ∀ k, 0 ≤ R k ω i := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (le_max_left _ _)
  linarith [h0 k]

/-- The stationary UFOS workload has the law of the supremum of the netflow. -/
lemma nu_eq {lam : Option ι → ℝ≥0} (hL : Lam lam ≠ 0) (hr : ∀ i, rho lam i < 1)
    {π : State ι → ℝ≥0∞} (hπ : IsStationary ufos lam π) :
    AEMeasurable (Msup : Om ι → ι → ℝ) (Pr lam) ∧ nu π = (Pr lam).map Msup := by
  have hp := markLaw_prob hL
  have hPr : IsProbabilityMeasure (Pr lam) := by unfold Pr; infer_instance
  have hnu : IsProbabilityMeasure (nu π) := nu_prob hπ.total
  have hS : ∀ᵐ ω ∂Pr lam, ∀ i, Tendsto (fun k => S k ω i) atTop atBot :=
    ae_all_iff.2 fun i => S_tendsto hL i (hr i)
  have hmeas : AEMeasurable (Msup : Om ι → ι → ℝ) (Pr lam) := by
    refine aemeasurable_of_tendsto_metrizable_ae (u := atTop)
      (f := fun k ω => B k ω (0 : ι → ℝ)) (fun k => ?_) ?_
    · exact ((meas_B k).comp (measurable_id.prodMk measurable_const)).aemeasurable
    · filter_upwards [hS] with ω hω
      exact B_tendsto hω fun i => le_rfl
  refine ⟨hmeas, ext_tf fun φ => ?_⟩
  rw [lintegral_map' (tf_meas φ).aemeasurable hmeas]
  have hcont : Continuous (tf φ) := by
    unfold tf
    simp only [← ENNReal.ofNNReal_finsetProd]
    exact ENNReal.continuous_coe.comp (continuous_finsetProd _ fun i _ =>
      (φ i).continuous.comp (continuous_apply i))
  have hbd : ∀ w, tf φ w ≤ ENNReal.ofReal (bd φ) := by
    intro w
    unfold tf bd nb
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => NNReal.coe_nonneg _)]
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [ENNReal.ofReal_coe_nnreal]
    exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound (φ i) (w i)
  have hlim : Tendsto (fun k => ∫⁻ p, tf φ (B k p.1 p.2) ∂((Pr lam).prod (nu π))) atTop
      (𝓝 (∫⁻ p, tf φ (Msup p.1) ∂((Pr lam).prod (nu π)))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (bd φ))
      (fun k => (tf_meas φ).comp (meas_B k)) (fun k => Eventually.of_forall fun p => hbd _) ?_ ?_
    · simp
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS,
        Measure.quasiMeasurePreserving_snd.ae (nu_ae_nonneg π)] with p h1 h2
      exact (hcont.tendsto _).comp (B_tendsto h1 h2)
  have hconst : ∀ k, ∫⁻ p, tf φ (B k p.1 p.2) ∂((Pr lam).prod (nu π)) = ∫⁻ w, tf φ w ∂nu π := by
    intro k
    rw [lintegral_prod (fun p : Om ι × (ι → ℝ) => tf φ (B k p.1 p.2))
      ((tf_meas φ).comp (meas_B k)).aemeasurable]
    exact B_law hL hπ k (tf_meas φ)
  simp only [hconst] at hlim
  have h1 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [h1, lintegral_prod _ ?_]
  · simp
  · exact ((tf_meas φ).comp_aemeasurable
      (hmeas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))

end PartE

section PartF

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The netflow process in continuous time and the HGI performance goal -/

/-- Arrival time of job `l`. -/
def arr (ω : Om ι) (l : ℕ) : ℝ := ∑ m ∈ Finset.range (l + 1), (ω m).1

/-- The netflow `ζ_i(t)` of (7.3): capacity of link `i` needed by the jobs that arrive in `[0, t]`,
minus the capacity `t` available in `[0, t]`. -/
def netflow (ω : Om ι) (i : ι) (t : ℝ) : ℝ :=
  (∑' l, if arr ω l ≤ t then A i (ω l).2.1 * (ω l).2.2 else 0) - t

/-- The steady-state minimum workload vector `w*(∞)`: by (7.6) it has the law of the supremum of
the netflow over all times `t ≥ 0`. -/
def wstar (ω : Om ι) (i : ι) : ℝ := ⨆ t : ℝ≥0, netflow ω i t

/-- The minimum cost rate (8.1): smallest total job count consistent with the workload `w`. -/
def fcost (w : ι → ℝ) : ℝ :=
  sInf {c | ∃ z : Option ι → ℝ, (∀ j, 0 ≤ z j) ∧ (∀ i, ∑ j, A i j * z j = w i) ∧ c = ∑ j, z j}

/-- The HGI performance goal (11.1), `E f(w*(∞))`. -/
def HGI (lam : Option ι → ℝ≥0) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (fcost (wstar ω)) ∂Pr lam

omit [Fintype ι] in
lemma S_eq (k : ℕ) (ω : Om ι) (i : ι) :
    S (k + 1) ω i = (∑ l ∈ Finset.range (k + 1), A i (ω l).2.1 * (ω l).2.2) - arr ω k := by
  simp only [S, arr, incr, Finset.sum_sub_distrib]

omit [Fintype ι] in
lemma A_nonneg (i : ι) (j : Option ι) : 0 ≤ A i j := by unfold A; split_ifs <;> simp

omit [Fintype ι] in
lemma wstar_eq {ω : Om ι} {i : ι} (h1 : ∀ l, 0 ≤ (ω l).1) (h2 : ∀ l, 0 ≤ (ω l).2.2)
    (h3 : Tendsto (arr ω) atTop atTop) (h4 : Tendsto (fun k => S k ω i) atTop atBot) :
    wstar ω i = Msup ω i := by
  have hb : BddAbove (range fun k => S k ω i) := bddAbove_range_of_tendsto_atTop_atBot h4
  have hmono : Monotone (arr ω) := monotone_nat_of_le_succ fun k => by
    unfold arr; rw [Finset.sum_range_succ _ (k + 1)]; linarith [h1 (k + 1)]
  have hfin : ∀ t : ℝ, ∃ N : ℕ, (∀ l, arr ω l ≤ t ↔ l < N) := by
    intro t
    have hex : ∃ l, t < arr ω l := (h3.eventually (eventually_gt_atTop t)).exists
    classical
    refine ⟨Nat.find hex, fun l => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra hc
      have := hmono (not_lt.1 hc)
      linarith [Nat.find_spec hex]
    · exact not_lt.1 (Nat.find_min hex h)
  have hsum : ∀ (t : ℝ) (N : ℕ), (∀ l, arr ω l ≤ t ↔ l < N) →
      netflow ω i t = (∑ l ∈ Finset.range N, A i (ω l).2.1 * (ω l).2.2) - t := by
    intro t N hN
    unfold netflow
    rw [tsum_eq_sum (s := Finset.range N)]
    · congr 1
      refine Finset.sum_congr rfl fun l hl => ite_eq_left ((hN l).2 (Finset.mem_range.1 hl))
    · intro l hl
      exact ite_eq_right (fun h => hl (Finset.mem_range.2 ((hN l).1 h)))
  have hnn : ∀ l, 0 ≤ A i (ω l).2.1 * (ω l).2.2 := fun l => mul_nonneg (A_nonneg _ _) (h2 l)
  have hup : ∀ t : ℝ≥0, netflow ω i t ≤ Msup ω i := by
    intro t
    obtain ⟨N, hN⟩ := hfin t
    rw [hsum t N hN]
    rcases N with _ | k
    · have := le_ciSup hb 0
      simp only [S, Finset.range_zero, Finset.sum_empty] at this
      simp only [Finset.range_zero, Finset.sum_empty]
      have ht : (0:ℝ) ≤ t := t.2
      refine le_trans ?_ this
      linarith
    · refine le_trans ?_ (le_ciSup hb (k + 1))
      show _ ≤ S (k + 1) ω i
      rw [S_eq]
      have := (hN k).2 (Nat.lt_succ_self k)
      linarith
  have hb2 : BddAbove (range fun t : ℝ≥0 => netflow ω i t) :=
    ⟨Msup ω i, by rintro _ ⟨t, rfl⟩; exact hup t⟩
  refine le_antisymm (ciSup_le hup) (ciSup_le fun k => ?_)
  rcases k with _ | k
  · refine le_trans ?_ (le_ciSup hb2 0)
    obtain ⟨N, hN⟩ := hfin 0
    simp only [S, Finset.range_zero, Finset.sum_empty, NNReal.coe_zero]
    rw [hsum 0 N hN, sub_zero]
    exact Finset.sum_nonneg fun l _ => hnn l
  · have hpos : 0 ≤ arr ω k := Finset.sum_nonneg fun m _ => h1 m
    have e : ((arr ω k).toNNReal : ℝ) = arr ω k := Real.coe_toNNReal _ hpos
    refine le_trans ?_ (le_ciSup hb2 (arr ω k).toNNReal)
    obtain ⟨N, hN⟩ := hfin (arr ω k)
    rw [e]
    rw [hsum (arr ω k) N hN, S_eq]
    have hk : k + 1 ≤ N := (hN k).1 le_rfl
    have := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 hk) (fun l _ _ => hnn l)
      (f := fun l => A i (ω l).2.1 * (ω l).2.2)
    linarith

omit [DecidableEq ι] in
lemma mark_ae (lam : Option ι → ℝ≥0) : ∀ᵐ m ∂markLaw lam, 0 ≤ m.1 ∧ 0 ≤ m.2.2 := by
  unfold markLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (exp_ae_nonneg (r := Lam lam)),
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (exp_ae_nonneg (r := 1)))] with m h1 h2
  exact ⟨h1, h2⟩

omit [DecidableEq ι] in
lemma om_ae {lam : Option ι → ℝ≥0} (hL : Lam lam ≠ 0) :
    ∀ᵐ ω ∂Pr lam, ∀ l, 0 ≤ (ω l).1 ∧ 0 ≤ (ω l).2.2 := by
  have hp := markLaw_prob hL
  rw [ae_all_iff]
  intro l
  exact (measurePreserving_eval_infinitePi (fun _ => markLaw lam) l).quasiMeasurePreserving.ae
    (mark_ae lam)

omit [DecidableEq ι] in
lemma arr_tendsto {lam : Option ι → ℝ≥0} (hL : Lam lam ≠ 0) :
    ∀ᵐ ω ∂Pr lam, Tendsto (arr ω) atTop atTop := by
  have hp := markLaw_prob hL
  have hLpos : (0:ℝ) < Lam lam := by exact_mod_cast pos_iff_ne_zero.2 hL
  have hprob : IsProbabilityMeasure (expMeasure (Lam lam)) := isProbabilityMeasure_expMeasure hLpos
  have hprob2 : IsProbabilityMeasure (typ lam) := typ_prob hL
  have hi : Integrable (fun m : Mark ι => m.1) (markLaw lam) := (exp_integrable hLpos).comp_fst _
  have hm : ∫ m : Mark ι, m.1 ∂markLaw lam = 1 / Lam lam := by
    unfold markLaw
    rw [integral_fun_fst (fun t : ℝ => t), exp_mean hLpos]; simp
  have hid : ∀ l, IdentDistrib (fun ω : Om ι => (ω l).1) (fun m : Mark ι => m.1)
      (Pr lam) (markLaw lam) := fun l =>
    ⟨(measurable_fst.comp (measurable_pi_apply l)).aemeasurable, measurable_fst.aemeasurable, by
      have : (fun ω : Om ι => (ω l).1) = (fun m : Mark ι => m.1) ∘ fun ω => ω l := rfl
      have hev : (Pr lam).map (fun ω : Om ι => ω l) = markLaw lam :=
        (measurePreserving_eval_infinitePi (fun _ => markLaw lam) l).map_eq
      rw [this, ← Measure.map_map measurable_fst (measurable_pi_apply l), hev]⟩
  have hs := strong_law_ae_real (μ := Pr lam) (fun l ω => (ω l).1)
    ((hid 0).symm.integrable_snd hi)
    (fun a b hab => (iIndepFun_infinitePi (P := fun _ : ℕ => markLaw lam)
      (X := fun _ (m : Mark ι) => m.1) (fun _ => measurable_fst)).indepFun hab)
    (fun l => (hid l).trans (hid 0).symm)
  have hmean : ∫ ω, (ω 0).1 ∂Pr lam = 1 / Lam lam := by rw [← hm, (hid 0).integral_eq]
  filter_upwards [hs] with ω hω
  rw [hmean] at hω
  have h2 := hω.pos_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun k : ℕ => ∑ m ∈ Finset.range k, (ω m).1) atTop atTop := by
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k:ℝ) ≠ 0 := by positivity
    field_simp
  exact h3.comp (tendsto_add_atTop_nat 1)

variable [Nonempty ι]

/-- smallest coordinate -/
def lo (w : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty w

/-- Closed form of the linear program (8.1) for the linear network. -/
lemma fcost_eq {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    fcost w = ∑ i, w i - (Fintype.card ι - 1) * lo w := by
  have hz : ∀ (z : Option ι → ℝ) i, ∑ j, A i j * z j = z none + z (some i) := by
    intro z i
    rw [Fintype.sum_option, Finset.sum_eq_single i]
    · simp [A]
    · intro l _ hl; simp [A, hl]
    · simp
  have hcard : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine ⟨fun j => j.elim (lo w) (fun i => w i - lo w), ?_, ?_, ?_⟩
    · intro j
      cases j with
      | none =>
        show 0 ≤ lo w
        exact Finset.le_inf' Finset.univ_nonempty w fun i _ => hw i
      | some i => exact sub_nonneg.2 (Finset.inf'_le _ (Finset.mem_univ i))
    · intro i; rw [hz]; simp
    · rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
  · rintro c ⟨z, hz0, hz1, rfl⟩
    have h1 : ∀ i, z (some i) = w i - z none := fun i => by
      have := hz1 i; rw [hz] at this; linarith
    have h2 : z none ≤ lo w := Finset.le_inf' _ _ fun i _ => by
      have := hz0 (some i); rw [h1] at this; linarith
    rw [Fintype.sum_option]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith

omit [DecidableEq ι] in
lemma lo_meas : Measurable (lo : (ι → ℝ) → ℝ) := by
  have e : (lo : (ι → ℝ) → ℝ) = fun w => ⨅ i, w i := funext fun w => Finset.inf'_univ_eq_ciInf w
  rw [e]
  exact Measurable.iInf fun i => measurable_pi_apply i

/-- nonnegative version of the closed form, as an extended nonnegative function -/
def fp (w : ι → ℝ) : ℝ≥0∞ := ENNReal.ofReal (∑ i, w i - (Fintype.card ι - 1) * lo w)

omit [DecidableEq ι] in
lemma fp_meas : Measurable (fp : (ι → ℝ) → ℝ≥0∞) := by
  unfold fp
  exact ((Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i).sub
    (lo_meas.const_mul _)).ennreal_ofReal

lemma HGI_eq {lam : Option ι → ℝ≥0} (hL : Lam lam ≠ 0) (hr : ∀ i, rho lam i < 1)
    {π : State ι → ℝ≥0∞} (hπ : IsStationary ufos lam π) : HGI lam = ∫⁻ w, fp w ∂nu π := by
  obtain ⟨hm, he⟩ := nu_eq hL hr hπ
  rw [he, lintegral_map' fp_meas.aemeasurable hm]
  unfold HGI
  refine lintegral_congr_ae ?_
  have hS : ∀ᵐ ω ∂Pr lam, ∀ i, Tendsto (fun k => S k ω i) atTop atBot :=
    ae_all_iff.2 fun i => S_tendsto hL i (hr i)
  filter_upwards [hS, om_ae hL, arr_tendsto hL] with ω h1 h2 h3
  have e : wstar ω = Msup ω := funext fun i =>
    wstar_eq (fun l => (h2 l).1) (fun l => (h2 l).2) h3 (h1 i)
  rw [e]
  unfold fp
  rw [fcost_eq]
  intro i
  have h := le_ciSup (bddAbove_range_of_tendsto_atTop_atBot (h1 i)) 0
  have h0 : S 0 ω i = 0 := by simp [S]
  simp only [h0] at h
  exact h

omit [DecidableEq ι] in
/-- For one state: the job count equals `E f(w)` plus `(I - 1)` times the mean of the smallest
local workload, which is at most the smallest local job count. -/
lemma state_gap (n : State ι) :
    ∃ x : ℝ≥0∞, x ≤ mn n ∧
      ∑ j, (n j : ℝ≥0∞) = ∫⁻ w, fp w ∂Law n + ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * x := by
  let μ := (erl (n none)).prod (Measure.pi fun i => erl (n (some i)))
  have hy : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ ∀ i, 0 ≤ p.2 i := by
    have h2 : ∀ᵐ y ∂(Measure.pi fun i => erl (n (some i))), ∀ i, 0 ≤ y i := by
      rw [ae_all_iff]
      intro i
      exact (Measure.tendsto_eval_ae_ae (μ := fun i => erl (n (some i))) (i := i)).eventually
        (erl_ae_nonneg (n (some i)))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (erl_ae_nonneg (n none)),
      Measure.quasiMeasurePreserving_snd.ae h2] with p h1 h2
    exact ⟨h1, h2⟩
  have hm2 : ∀ i, ∫⁻ p, ENNReal.ofReal (p.2 i) ∂μ = n (some i) := by
    intro i
    have h1 : ∫⁻ p, ENNReal.ofReal (p.2 i) ∂μ
        = ∫⁻ y, ENNReal.ofReal (y i) ∂(Measure.pi fun i => erl (n (some i))) := by
      have hf : Measurable fun y : ι → ℝ => ENNReal.ofReal (y i) := by fun_prop
      rw [← (measurePreserving_snd (μ := erl (n none))
        (ν := Measure.pi fun i => erl (n (some i)))).lintegral_comp hf]
    rw [h1, ← erl_lmean (n (some i))]
    exact (measurePreserving_eval (fun i => erl (n (some i))) i).lintegral_comp
      ENNReal.measurable_ofReal
  have hm1 : ∫⁻ p, ENNReal.ofReal p.1 ∂μ = n none := by
    rw [← erl_lmean (n none)]
    exact (measurePreserving_fst (μ := erl (n none))
        (ν := Measure.pi fun i => erl (n (some i)))).lintegral_comp ENNReal.measurable_ofReal
  have hlo : Measurable fun p : ℝ × (ι → ℝ) => ENNReal.ofReal (lo p.2) :=
    (lo_meas.comp measurable_snd).ennreal_ofReal
  refine ⟨∫⁻ p, ENNReal.ofReal (lo p.2) ∂μ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mn_arg n
    rw [hi, ← hm2 i]
    refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_
    exact Finset.inf'_le _ (Finset.mem_univ i)
  · have e1 : ∑ j, (n j : ℝ≥0∞)
        = ∫⁻ p, (ENNReal.ofReal p.1 + ∑ i, ENNReal.ofReal (p.2 i)) ∂μ := by
      rw [lintegral_add_left (by fun_prop), hm1, lintegral_finsetSum _ (fun i _ => by fun_prop),
        Fintype.sum_option]
      simp only [hm2]
    have e2 : ∫⁻ w, fp w ∂Law n + ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞)
          * ∫⁻ p, ENNReal.ofReal (lo p.2) ∂μ
        = ∫⁻ p, (fp (fun i => p.1 + p.2 i)
            + ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (lo p.2)) ∂μ := by
      unfold Law
      have hfp : Measurable fun p : ℝ × (ι → ℝ) => fp (fun i => p.1 + p.2 i) :=
        fp_meas.comp meas_addmap
      rw [lintegral_map fp_meas meas_addmap, lintegral_add_left hfp,
        lintegral_const_mul _ hlo]
    rw [e1, e2]
    refine lintegral_congr_ae ?_
    filter_upwards [hy] with p hp
    obtain ⟨h1, h2⟩ := hp
    have hc : 1 ≤ Fintype.card ι := Fintype.card_pos
    have hcr : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast hc
    have hlo0 : 0 ≤ lo p.2 := Finset.le_inf' _ _ fun i _ => h2 i
    have hadd : lo (fun i => p.1 + p.2 i) = p.1 + lo p.2 := by
      unfold lo
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ =>
        add_le_add_right (Finset.inf'_le _ (Finset.mem_univ i)) _)
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι)) p.2
      rw [hi]
      exact Finset.inf'_le _ (Finset.mem_univ i)
    have hsum : (Fintype.card ι : ℝ) * lo p.2 ≤ ∑ i, p.2 i := by
      have := Finset.card_nsmul_le_sum Finset.univ p.2 (lo p.2)
        (fun i _ => Finset.inf'_le _ (Finset.mem_univ i))
      simpa using this
    unfold fp
    rw [hadd, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => h2 i),
      ← ENNReal.ofReal_add h1 (Finset.sum_nonneg fun i _ => h2 i), ← ENNReal.ofReal_add]
    · congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hc]
      push_cast; ring
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith
    · positivity

/-- `E f(w) ≥ E w_i`. -/
lemma fp_ge (n : State ι) (i : ι) : (lk i n : ℝ≥0∞) ≤ ∫⁻ w, fp w ∂Law n := by
  obtain ⟨x, hx, he⟩ := state_gap n
  have hc : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hfin : ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * x ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hx)
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  rw [← he, Fintype.sum_option]
  unfold lk
  rw [Nat.cast_add, add_assoc]
  refine add_le_add le_rfl ?_
  have h1 : ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * x
      ≤ ∑ l ∈ Finset.univ.erase i, (n (some l) : ℝ≥0∞) := by
    have hcard : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have := Finset.card_nsmul_le_sum (Finset.univ.erase i) (fun l => (n (some l) : ℝ≥0∞)) x
      (fun l _ => hx.trans (by exact_mod_cast mn_le n l))
    rw [hcard, nsmul_eq_mul] at this
    exact this
  refine (add_le_add le_rfl h1).trans ?_
  rw [Finset.add_sum_erase _ (fun l => (n (some l) : ℝ≥0∞)) (Finset.mem_univ i)]

/-- **Main estimate.** For every stationary distribution of the job counts under UFOS,
`HGI ≤ E(Tot) ≤ HGI + (I - 1) a / (1 - a)`, where `a < 1` bounds the local arrival rates; moreover
`HGI ≥ ρ_i / (1 - ρ_i)` for every link, and both quantities are finite. -/
theorem ufos_gap {lam : Option ι → ℝ≥0} (hL : Lam lam ≠ 0) (hr : ∀ i, rho lam i < 1) {a : ℝ≥0}
    (ha : ∀ i, lam (some i) ≤ a) (ha1 : a < 1) {π : State ι → ℝ≥0∞}
    (hπ : IsStationary ufos lam π) :
    ETot π ≠ ⊤ ∧ HGI lam ≤ ETot π ∧
    (ETot π).toReal ≤ (HGI lam).toReal + (Fintype.card ι - 1) * (a / (1 - a)) ∧
    ∀ i, (rho lam i : ℝ) / (1 - rho lam i) ≤ (HGI lam).toReal := by
  choose x hx he using fun n : State ι => state_gap n
  have hc : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hH : HGI lam = ∑' n, π n * ∫⁻ w, fp w ∂Law n := by rw [HGI_eq hL hr hπ, lintegral_nu]
  have hE : ETot π = HGI lam + ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * ∑' n, π n * x n := by
    rw [hH, ← ENNReal.tsum_mul_left, ← tsum_add]
    unfold ETot
    refine tsum_congr fun n => ?_
    rw [he n, mul_add, mul_left_comm]
  obtain ⟨hmt, hml⟩ := mean_min hπ ha ha1
  have hxle : ∑' n, π n * x n ≤ ∑' n, π n * (mn n : ℝ≥0∞) :=
    ENNReal.tsum_le_tsum fun n => mul_le_mul_right (hx n) _
  have hxt : ∑' n, π n * x n ≠ ⊤ := ne_top_of_le_ne_top hmt hxle
  have hEt : ETot π ≠ ⊤ := by
    have h1 : ETot π ≤ ∑ i, ∑' n, π n * (lk i n : ℝ≥0∞) := by
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_right ?_ _
      rw [Fintype.sum_option]
      unfold lk
      push_cast
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ le_rfl
      obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
      exact Finset.single_le_sum (f := fun _ : ι => (n none : ℝ≥0∞)) (fun _ _ => zero_le)
        (Finset.mem_univ i0)
    exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ => (mean_link hπ i (hr i)).1) h1
  have hHle : HGI lam ≤ ETot π := hE ▸ le_self_add
  have hHt : HGI lam ≠ ⊤ := ne_top_of_le_ne_top hEt hHle
  refine ⟨hEt, hHle, ?_, fun i => ?_⟩
  · rw [hE, ENNReal.toReal_add hHt (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hxt),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_sub hc, Nat.cast_one]
    have h1 := (ENNReal.toReal_mono hmt hxle).trans hml
    have hcr : (0:ℝ) ≤ Fintype.card ι - 1 := by
      have : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast hc
      linarith
    have := mul_le_mul_of_nonneg_left h1 hcr
    linarith
  · obtain ⟨_, h2⟩ := mean_link hπ i (hr i)
    rw [← h2]
    refine ENNReal.toReal_mono hHt ?_
    rw [hH]
    exact ENNReal.tsum_le_tsum fun n => mul_le_mul_right (fp_ge n i) _

end PartF

section PartH

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Sanity checks on the model -/

/-- UFOS is an admissible control: `A x ≤ C` with unit capacities, and `x_j = 0` when `n_j = 0`
(the latter is `ufos_adm`). -/
lemma ufos_capacity (n : State ι) (i : ι) : ∑ j, A i j * (ufos n j : ℝ) ≤ 1 := by
  rw [Fintype.sum_option, Finset.sum_eq_single i]
  · simp only [A, true_or, or_true, ite_true, one_mul]
    rcases Nat.eq_zero_or_pos (lk i n) with h | h
    · unfold lk at h
      rw [ufos_adm n none (by omega), ufos_adm n (some i) (by omega)]
      simp
    · have := ufos_work n i h
      exact_mod_cast this.le
  · intro l _ hl; simp [A, hl]
  · simp

/-! ### Existence of a stationary distribution -/

/-- uniformization constant -/
def U (lam : Option ι → ℝ≥0) : ℝ≥0 := Lam lam + Fintype.card (Option ι)

/-- rate of fictitious transitions -/
def slack (n : State ι) : ℝ≥0 := Fintype.card (Option ι) - ∑ j, ufos n j

omit [DecidableEq ι] in
lemma slack_add (n : State ι) : ∑ j, ufos n j + slack n = Fintype.card (Option ι) := by
  unfold slack
  refine add_tsub_cancel_of_le ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ufos_le_one n j).trans (by simp)

/-- one step of the uniformized chain, acting on distributions -/
def step (lam : Option ι → ℝ≥0) (p : State ι → ℝ≥0∞) (n : State ι) : ℝ≥0∞ :=
  ((U lam)⁻¹ : ℝ≥0) * ((∑ j, (if 0 < n j then (lam j : ℝ≥0∞) * p (sub j n) else 0)
    + ∑ j, (ufos (add j n) j : ℝ≥0∞) * p (add j n)) + slack n * p n)

omit [DecidableEq ι] in
lemma U_ne (lam : Option ι → ℝ≥0) : U lam ≠ 0 := by
  unfold U
  have : (0:ℝ≥0) < Fintype.card (Option ι) := by exact_mod_cast Fintype.card_pos
  exact (add_pos_of_nonneg_of_pos zero_le this).ne'

lemma step_sum (lam : Option ι → ℝ≥0) (p G : State ι → ℝ≥0∞) :
    (U lam : ℝ≥0∞) * ∑' n, step lam p n * G n
      = ∑' n, p n * (∑ j, (lam j : ℝ≥0∞) * G (add j n) + ∑ j, (ufos n j : ℝ≥0∞) * G (sub j n)
        + slack n * G n) := by
  have hU : (U lam : ℝ≥0∞) * ((U lam)⁻¹ : ℝ≥0) = 1 := by
    rw [← ENNReal.coe_mul, mul_inv_cancel₀ (U_ne lam)]; simp
  rw [← ENNReal.tsum_mul_left]
  have e : ∀ n, (U lam : ℝ≥0∞) * (step lam p n * G n)
      = (∑ j, (if 0 < n j then (lam j : ℝ≥0∞) * p (sub j n) else 0)
        + ∑ j, (ufos (add j n) j : ℝ≥0∞) * p (add j n)) * G n + p n * (slack n * G n) := by
    intro n
    unfold step
    rw [← mul_assoc, ← mul_assoc, hU, one_mul, add_mul]
    ring
  rw [tsum_congr e, tsum_add, flow ufos_adm lam p G, ← tsum_add, ← tsum_add]
  exact tsum_congr fun n => by ring

/-- iterates of the uniformized chain started from the empty system -/
def it (lam : Option ι → ℝ≥0) : ℕ → State ι → ℝ≥0∞
  | 0 => fun n => if n = 0 then 1 else 0
  | t + 1 => step lam (it lam t)

lemma it_total (lam : Option ι → ℝ≥0) (t : ℕ) : ∑' n, it lam t n = 1 := by
  induction t with
  | zero => simp [it]
  | succ t ih =>
    have h := step_sum lam (it lam t) (fun _ => 1)
    have e : ∀ n : State ι, it lam t n * (∑ j, (lam j : ℝ≥0∞) * 1 + ∑ j, (ufos n j : ℝ≥0∞) * 1
        + slack n * 1) = it lam t n * (U lam : ℝ≥0∞) := by
      intro n
      congr 1
      simp only [mul_one]
      rw [add_assoc, ← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofNNReal_finsetSum,
        ← ENNReal.coe_add, ← ENNReal.coe_add, slack_add]
      rfl
    have h2 : ∑' n, it lam t n * (U lam : ℝ≥0∞) = U lam := by
      rw [ENNReal.tsum_mul_right, ih, one_mul]
    rw [tsum_congr e, h2] at h
    simp only [mul_one] at h
    have hU0 : (U lam : ℝ≥0∞) ≠ 0 := by exact_mod_cast U_ne lam
    have : (U lam : ℝ≥0∞) * ∑' n, it lam (t + 1) n = U lam * 1 := by rw [mul_one]; exact h
    exact (ENNReal.mul_right_inj hU0 ENNReal.coe_ne_top).1 this

/-- tail probabilities of the number of jobs at a link -/
def tl (p : State ι → ℝ≥0∞) (i : ι) (k : ℕ) : ℝ≥0∞ := ∑' n, p n * (if k ≤ lk i n then 1 else 0)

omit [Fintype ι] [DecidableEq ι] in
lemma tl_succ (p : State ι → ℝ≥0∞) (i : ι) (k : ℕ) :
    tl p i k = tl p i (k + 1) + lev p (lk i) k := by
  unfold tl lev
  rw [← tsum_add]
  refine tsum_congr fun n => ?_
  rw [← mul_add]
  congr 1
  rcases lt_trichotomy (lk i n) k with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h, zero_add]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), add_zero]

lemma it_tail (lam : Option ι → ℝ≥0) (i : ι) (t k : ℕ) :
    tl (it lam t) i k ≤ (rho lam i : ℝ≥0∞) ^ k := by
  induction t generalizing k with
  | zero =>
    cases k with
    | zero => simp [tl, it]
    | succ k =>
      have : tl (it lam 0) i (k + 1) = 0 := by
        unfold tl
        refine ENNReal.tsum_eq_zero.2 fun n => ?_
        by_cases hn : n = 0
        · subst hn; simp [lk]
        · simp [it, hn]
      rw [this]; exact zero_le
  | succ t ih =>
    cases k with
    | zero => simp [tl, it_total]
    | succ k =>
      let p := it lam t
      obtain ⟨m1, m2, m3, m4⟩ := lk_mono i
      have hstep := step_sum lam p (fun n => if k + 1 ≤ lk i n then 1 else 0)
      have key : ∀ n : State ι, (∑ j, (lam j : ℝ≥0∞) * (if k + 1 ≤ lk i (add j n) then 1 else 0)
          + ∑ j, (ufos n j : ℝ≥0∞) * (if k + 1 ≤ lk i (sub j n) then 1 else 0)
          + slack n * (if k + 1 ≤ lk i n then 1 else 0)) + (if lk i n = k + 1 then 1 else 0)
          = (U lam : ℝ≥0∞) * (if k + 1 ≤ lk i n then 1 else 0)
            + (rho lam i : ℝ≥0∞) * (if lk i n = k then 1 else 0) := by
        intro n
        have h := cutpt lam (lk i) m1 m2 m3 m4 k n
        rw [arr_link, dep_link] at h
        have hUn : (U lam : ℝ≥0∞) = (∑ j, (lam j : ℝ≥0∞) + ∑ j, (ufos n j : ℝ≥0∞)) + slack n := by
          rw [add_assoc, ← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofNNReal_finsetSum,
            ← ENNReal.coe_add, ← ENNReal.coe_add, slack_add]
          rfl
        rw [hUn, add_mul, add_right_comm _ _ (_ * (if lk i n = k then 1 else 0)), h]
        ring
      have hsum : (U lam : ℝ≥0∞) * tl (step lam p) i (k + 1) + lev p (lk i) (k + 1)
          = U lam * tl p i (k + 1) + rho lam i * lev p (lk i) k := by
        unfold tl lev
        rw [hstep, ← tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
        refine tsum_congr fun n => ?_
        rw [← mul_add, key n, mul_add]
        ring
      have hcard : (1:ℝ≥0) ≤ Fintype.card (Option ι) := by exact_mod_cast Fintype.card_pos
      have hrl : rho lam i ≤ Lam lam := by
        unfold rho Lam
        rw [Fintype.sum_option]
        exact add_le_add le_rfl (Finset.single_le_sum (f := fun i => lam (some i))
          (fun _ _ => zero_le) (Finset.mem_univ i))
      obtain ⟨c, hc⟩ : ∃ c, U lam = rho lam i + 1 + c := by
        refine ⟨U lam - (rho lam i + 1), (add_tsub_cancel_of_le ?_).symm⟩
        exact add_le_add hrl hcard
      have hlevt : lev p (lk i) (k + 1) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        rw [← it_total lam t]
        exact ENNReal.tsum_le_tsum fun n => mul_le_of_le_one_right' (by split_ifs <;> simp)
      have hfin : (U lam : ℝ≥0∞) * tl (step lam p) i (k + 1)
          = c * tl p i (k + 1) + rho lam i * tl p i k + tl p i (k + 2) := by
        refine (ENNReal.add_left_inj hlevt).1 ?_
        rw [hsum, hc, tl_succ p i k, tl_succ p i (k + 1)]
        push_cast
        ring
      have hU0 : (U lam : ℝ≥0∞) ≠ 0 := by exact_mod_cast U_ne lam
      refine (ENNReal.mul_le_mul_iff_right hU0 ENNReal.coe_ne_top).1 ?_
      show (U lam : ℝ≥0∞) * tl (step lam p) i (k + 1) ≤ _
      rw [hfin]
      calc (c : ℝ≥0∞) * tl p i (k + 1) + rho lam i * tl p i k + tl p i (k + 2)
          ≤ c * (rho lam i : ℝ≥0∞) ^ (k + 1) + rho lam i * (rho lam i : ℝ≥0∞) ^ k
            + (rho lam i : ℝ≥0∞) ^ (k + 2) :=
            add_le_add (add_le_add (mul_le_mul_right (ih _) _) (mul_le_mul_right (ih _) _)) (ih _)
        _ = (U lam : ℝ≥0∞) * (rho lam i : ℝ≥0∞) ^ (k + 1) := by
            rw [hc]; push_cast; ring

/-- Cesàro averages -/
def ces (lam : Option ι → ℝ≥0) (N : ℕ) (n : State ι) : ℝ≥0∞ :=
  ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range (N + 1), it lam t n

lemma ces_total (lam : Option ι → ℝ≥0) (N : ℕ) : ∑' n, ces lam N n = 1 := by
  unfold ces
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp only [it_total, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

lemma step_linear (lam : Option ι → ℝ≥0) (c : ℝ≥0∞) (p : ℕ → State ι → ℝ≥0∞) (N : ℕ)
    (n : State ι) : step lam (fun m => c * ∑ t ∈ Finset.range N, p t m) n
      = c * ∑ t ∈ Finset.range N, step lam (p t) n := by
  have a1 : ∀ j, (if 0 < n j then (lam j : ℝ≥0∞) * (c * ∑ t ∈ Finset.range N, p t (sub j n)) else 0)
      = c * ∑ t ∈ Finset.range N, (if 0 < n j then (lam j : ℝ≥0∞) * p t (sub j n) else 0) := by
    intro j
    by_cases h : 0 < n j
    · simp only [h, ite_true]; rw [← Finset.mul_sum]; ring
    · simp [h]
  have a2 : ∀ j, (ufos (add j n) j : ℝ≥0∞) * (c * ∑ t ∈ Finset.range N, p t (add j n))
      = c * ∑ t ∈ Finset.range N, (ufos (add j n) j : ℝ≥0∞) * p t (add j n) := by
    intro j
    rw [← Finset.mul_sum]; ring
  have a3 : (slack n : ℝ≥0∞) * (c * ∑ t ∈ Finset.range N, p t n)
      = c * ∑ t ∈ Finset.range N, (slack n : ℝ≥0∞) * p t n := by
    rw [← Finset.mul_sum]; ring
  simp only [step, a1, a2, a3]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add,
    Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.range N)
      (f := fun j t => (ufos (add j n) j : ℝ≥0∞) * p t (add j n)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]

lemma step_ces (lam : Option ι → ℝ≥0) (N : ℕ) (n : State ι) :
    step lam (ces lam N) n + ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * it lam 0 n
      = ces lam N n + ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * it lam (N + 1) n := by
  have e : step lam (ces lam N) n
      = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range (N + 1), it lam (t + 1) n :=
    step_linear lam _ (it lam) (N + 1) n
  rw [e, ces, ← mul_add, ← mul_add]
  exact congrArg _ ((Finset.sum_range_succ' (fun t => it lam t n) (N + 1)).symm.trans
    (Finset.sum_range_succ (fun t => it lam t n) (N + 1)))

omit [DecidableEq ι] in
lemma box_finite (k : ℕ) : {n : State ι | ∀ j, n j < k}.Finite := by
  have : {n : State ι | ∀ j, n j < k} = Set.pi univ fun _ : Option ι => Set.Iio k := by
    ext n; simp
  rw [this]
  exact Set.Finite.pi fun _ => Set.finite_Iio k

/-- A stationary distribution exists whenever every load factor is below one. -/
theorem exists_stationary [Nonempty ι] {lam : Option ι → ℝ≥0} (hr : ∀ i, rho lam i < 1) :
    ∃ π : State ι → ℝ≥0∞, IsStationary ufos lam π := by
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hlim : ∀ n, ∃ y, Tendsto (fun N => ces lam N n) F (𝓝 y) := fun n => by
    obtain ⟨y, _, hy⟩ := isCompact_univ.ultrafilter_le_nhds (F.map fun N => ces lam N n)
      (by simp)
    exact ⟨y, hy⟩
  choose π hπ using hlim
  have hinv : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ≥0∞)⁻¹) F (𝓝 0) :=
    (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).mono_left hF
  have hit1 : ∀ t n, it lam t n ≤ 1 := fun t n => by
    rw [← it_total lam t]; exact ENNReal.le_tsum n
  have hsmall : ∀ (g : ℕ → ℝ≥0∞), (∀ N, g N ≤ 1) →
      Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * g N) F (𝓝 0) := fun g hg =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ => zero_le)
      (fun N => mul_le_of_le_one_right' (hg N))
  have hfix : ∀ n, step lam π n = π n := by
    intro n
    have hs : Tendsto (fun N => step lam (ces lam N) n) F (𝓝 (step lam π n)) := by
      unfold step
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
      refine Tendsto.add (Tendsto.add (tendsto_finsetSum _ fun j _ => ?_)
        (tendsto_finsetSum _ fun j _ => ?_)) ?_
      · split_ifs
        · exact ENNReal.Tendsto.const_mul (hπ _) (Or.inr ENNReal.coe_ne_top)
        · exact tendsto_const_nhds
      · exact ENNReal.Tendsto.const_mul (hπ _) (Or.inr ENNReal.coe_ne_top)
      · exact ENNReal.Tendsto.const_mul (hπ _) (Or.inr ENNReal.coe_ne_top)
    have h1 := hs.add (hsmall (fun _ => it lam 0 n) fun _ => hit1 0 n)
    have h2 := (hπ n).add (hsmall (fun N => it lam (N + 1) n) fun N => hit1 (N + 1) n)
    simp only [step_ces, add_zero] at h1 h2
    exact tendsto_nhds_unique h1 h2
  have htot : ∑' n, π n = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      refine le_of_tendsto (tendsto_finsetSum s fun n _ => hπ n) (Eventually.of_forall fun N => ?_)
      rw [← ces_total lam N]
      exact ENNReal.sum_le_tsum s
    · have hk : ∀ k : ℕ, 1 ≤ ∑' n, π n + ∑ i, (rho lam i : ℝ≥0∞) ^ k := by
        intro k
        let s := (box_finite (ι := ι) k).toFinset
        have hN : ∀ N, 1 ≤ ∑ n ∈ s, ces lam N n + ∑ i, (rho lam i : ℝ≥0∞) ^ k := by
          intro N
          have hct : ∀ i, tl (ces lam N) i k ≤ (rho lam i : ℝ≥0∞) ^ k := by
            intro i
            have e : tl (ces lam N) i k
                = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range (N + 1), tl (it lam t) i k := by
              unfold tl ces
              rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
                ← ENNReal.tsum_mul_left]
              refine tsum_congr fun n => ?_
              rw [mul_assoc, Finset.sum_mul]
            rw [e]
            calc ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range (N + 1), tl (it lam t) i k
                ≤ ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((N + 1 : ℕ) * (rho lam i : ℝ≥0∞) ^ k) := by
                  refine mul_le_mul_right ?_ _
                  refine (Finset.sum_le_card_nsmul _ _ _ fun t _ => it_tail lam i t k).trans ?_
                  rw [Finset.card_range, nsmul_eq_mul]
              _ = _ := by
                  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _),
                    one_mul]
          calc (1:ℝ≥0∞) = ∑' n, ces lam N n := (ces_total lam N).symm
            _ ≤ ∑' n, (ces lam N n * (if n ∈ s then 1 else 0)
                + ∑ i, ces lam N n * (if k ≤ lk i n then 1 else 0)) := by
                refine ENNReal.tsum_le_tsum fun n => ?_
                by_cases hn : n ∈ s
                · simp [hn]
                · have : ∃ j, k ≤ n j := by
                    by_contra hc
                    push Not at hc
                    exact hn ((box_finite k).mem_toFinset.2 hc)
                  obtain ⟨j, hj⟩ := this
                  obtain ⟨i, hi⟩ : ∃ i, k ≤ lk i n := by
                    cases j with
                    | none => exact ⟨Classical.arbitrary ι, by unfold lk; omega⟩
                    | some i => exact ⟨i, by unfold lk; omega⟩
                  refine le_trans ?_ (le_add_left (Finset.single_le_sum
                    (f := fun i => ces lam N n * (if k ≤ lk i n then 1 else 0))
                    (fun _ _ => zero_le) (Finset.mem_univ i)))
                  simp [hi]
            _ = ∑ n ∈ s, ces lam N n + ∑ i, tl (ces lam N) i k := by
                rw [tsum_add, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
                congr 1
                rw [tsum_eq_sum (s := s) (fun n hn => by simp [hn])]
                exact Finset.sum_congr rfl fun n hn => by simp [hn]
            _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun i _ => hct i)
        have hl : Tendsto (fun N => ∑ n ∈ s, ces lam N n + ∑ i, (rho lam i : ℝ≥0∞) ^ k) F
            (𝓝 (∑ n ∈ s, π n + ∑ i, (rho lam i : ℝ≥0∞) ^ k)) :=
          (tendsto_finsetSum s fun n _ => hπ n).add tendsto_const_nhds
        refine (ge_of_tendsto hl (Eventually.of_forall hN)).trans ?_
        exact add_le_add (ENNReal.sum_le_tsum s) le_rfl
      have hz : Tendsto (fun k : ℕ => ∑' n, π n + ∑ i, (rho lam i : ℝ≥0∞) ^ k) atTop
          (𝓝 (∑' n, π n + ∑ _i : ι, 0)) := by
        refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => ?_)
        exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by exact_mod_cast hr i)
      have := ge_of_tendsto hz (Eventually.of_forall hk)
      simpa using this
  refine ⟨π, htot, fun n => ?_⟩
  have hU : (U lam : ℝ≥0∞) * ((U lam)⁻¹ : ℝ≥0) = 1 := by
    rw [← ENNReal.coe_mul, mul_inv_cancel₀ (U_ne lam)]; simp
  have h := congrArg (fun y => (U lam : ℝ≥0∞) * y) (hfix n)
  simp only [step] at h
  rw [← mul_assoc, hU, one_mul] at h
  have hUn : (U lam : ℝ≥0∞) = (∑ j, (lam j : ℝ≥0∞) + ∑ j, (ufos n j : ℝ≥0∞)) + slack n := by
    rw [add_assoc, ← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofNNReal_finsetSum,
      ← ENNReal.coe_add, ← ENNReal.coe_add, slack_add]
    rfl
  rw [hUn, add_mul] at h
  have hpt : π n ≤ 1 := htot ▸ ENNReal.le_tsum n
  have hft : (slack n : ℝ≥0∞) * π n ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hpt)
  rw [mul_comm]
  exact ((ENNReal.add_left_inj hft).1 h).symm

end PartH

section PartV

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Uniqueness of the stationary distribution -/

lemma step_total (lam : Option ι → ℝ≥0) (p : State ι → ℝ≥0∞) :
    ∑' n, step lam p n = ∑' n, p n := by
  have h := step_sum lam p (fun _ => 1)
  have e : ∀ n : State ι, p n * (∑ j, (lam j : ℝ≥0∞) * 1 + ∑ j, (ufos n j : ℝ≥0∞) * 1
      + slack n * 1) = p n * (U lam : ℝ≥0∞) := by
    intro n
    congr 1
    simp only [mul_one]
    rw [add_assoc, ← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofNNReal_finsetSum,
      ← ENNReal.coe_add, ← ENNReal.coe_add, slack_add]
    rfl
  have h2 : ∑' n, p n * (U lam : ℝ≥0∞) = U lam * ∑' n, p n := by
    rw [ENNReal.tsum_mul_right, mul_comm]
  rw [tsum_congr e, h2] at h
  simp only [mul_one] at h
  have hU0 : (U lam : ℝ≥0∞) ≠ 0 := by exact_mod_cast U_ne lam
  exact (ENNReal.mul_right_inj hU0 ENNReal.coe_ne_top).1 h

lemma step_of_stationary {lam : Option ι → ℝ≥0} {π : State ι → ℝ≥0∞}
    (h : IsStationary ufos lam π) : step lam π = π := by
  funext n
  unfold step
  rw [← h.balance n]
  have hUn : (U lam : ℝ≥0∞) = (∑ j, (lam j : ℝ≥0∞) + ∑ j, (ufos n j : ℝ≥0∞)) + slack n := by
    rw [add_assoc, ← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofNNReal_finsetSum,
      ← ENNReal.coe_add, ← ENNReal.coe_add, slack_add]
    rfl
  rw [mul_comm (π n), ← add_mul, ← hUn, ← mul_assoc, ← ENNReal.coe_mul,
    inv_mul_cancel₀ (U_ne lam)]
  simp

lemma step_add (lam : Option ι → ℝ≥0) (p r : State ι → ℝ≥0∞) (n : State ι) :
    step lam (fun m => p m + r m) n = step lam p n + step lam r n := by
  have a1 : ∀ j, (if 0 < n j then (lam j : ℝ≥0∞) * (p (sub j n) + r (sub j n)) else 0)
      = (if 0 < n j then (lam j : ℝ≥0∞) * p (sub j n) else 0)
        + (if 0 < n j then (lam j : ℝ≥0∞) * r (sub j n) else 0) := by
    intro j
    by_cases h : 0 < n j
    · simp only [h, ite_true, mul_add]
    · simp [h]
  have a2 : ∑ j, (if 0 < n j then (lam j : ℝ≥0∞) * (p (sub j n) + r (sub j n)) else 0)
      = ∑ j, (if 0 < n j then (lam j : ℝ≥0∞) * p (sub j n) else 0)
        + ∑ j, (if 0 < n j then (lam j : ℝ≥0∞) * r (sub j n) else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => a1 j
  have a3 : ∑ j, (ufos (add j n) j : ℝ≥0∞) * (p (add j n) + r (add j n))
      = ∑ j, (ufos (add j n) j : ℝ≥0∞) * p (add j n)
        + ∑ j, (ufos (add j n) j : ℝ≥0∞) * r (add j n) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
  unfold step
  rw [a2, a3]
  ring

lemma step_mono (lam : Option ι → ℝ≥0) {p r : State ι → ℝ≥0∞} (h : ∀ n, p n ≤ r n) (n : State ι) :
    step lam p n ≤ step lam r n := by
  unfold step
  refine mul_le_mul_right (add_le_add (add_le_add (Finset.sum_le_sum fun j _ => ?_)
    (Finset.sum_le_sum fun j _ => mul_le_mul_right (h _) _)) (mul_le_mul_right (h _) _)) _
  split_ifs
  · exact mul_le_mul_right (h _) _
  · exact le_rfl

lemma step_pos_dep (lam : Option ι → ℝ≥0) {p : State ι → ℝ≥0∞} (hp : step lam p = p)
    (j : Option ι) (n : State ι) (hj : ufos n j ≠ 0) (hn : p n ≠ 0) : p (sub j n) ≠ 0 := by
  intro h0
  have hnj : 0 < n j := Nat.pos_of_ne_zero fun h => hj (ufos_adm n j h)
  rw [← hp] at h0
  unfold step at h0
  simp only [mul_eq_zero, ENNReal.coe_eq_zero, inv_eq_zero, U_ne lam, false_or, add_eq_zero,
    Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies] at h0
  have := h0.1.2 j
  rw [add_sub hnj] at this
  rcases this with h | h
  · exact hj h
  · exact hn h

lemma step_pos_arr (lam : Option ι → ℝ≥0) {p : State ι → ℝ≥0∞} (hp : step lam p = p)
    (j : Option ι) (n : State ι) (hj : lam j ≠ 0) (hnj : 0 < n j) (hn : p (sub j n) ≠ 0) :
    p n ≠ 0 := by
  intro h0
  rw [← hp] at h0
  unfold step at h0
  simp only [mul_eq_zero, ENNReal.coe_eq_zero, inv_eq_zero, U_ne lam, false_or, add_eq_zero,
    Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies] at h0
  have := h0.1.1 j
  rw [ite_eq_left hnj] at this
  rcases mul_eq_zero.1 this with h | h
  · exact hj (by exact_mod_cast h)
  · exact hn h

variable [Nonempty ι]

omit [DecidableEq ι] in
lemma exists_served {n : State ι} (hn : n ≠ 0) : ∃ j, ufos n j ≠ 0 := by
  by_cases h1 : ∀ i, 0 < n (some i)
  · exact ⟨some (Classical.arbitrary ι), by simp [ufos, h1]⟩
  · by_cases h2 : 0 < n none
    · exact ⟨none, by simp [ufos, h1, h2]⟩
    · have : ∃ i, 0 < n (some i) := by
        by_contra hc
        push Not at hc
        refine hn (funext fun j => ?_)
        cases j with
        | none => simp only [Pi.zero_apply]; omega
        | some i => have := hc i; simp only [Pi.zero_apply]; omega
      obtain ⟨i, hi⟩ := this
      exact ⟨some i, by simp [ufos, h1, h2, hi]⟩

omit [Nonempty ι] in
lemma sum_sub_lt {n : State ι} {j : Option ι} (h : 0 < n j) : ∑ k, sub j n k < ∑ k, n k := by
  refine Finset.sum_lt_sum (fun k _ => (sub_apply_le j n k).1) ⟨j, Finset.mem_univ j, ?_⟩
  simp only [sub, Function.update_self]; omega

/-- The chain is irreducible: a nonzero invariant vector charges every state. -/
lemma step_pos {lam : Option ι → ℝ≥0} (hlam : ∀ j, lam j ≠ 0) {p : State ι → ℝ≥0∞}
    (hp : step lam p = p) {m : State ι} (hm : p m ≠ 0) (n : State ι) : p n ≠ 0 := by
  have h0 : ∀ (k : ℕ) (m : State ι), ∑ j, m j = k → p m ≠ 0 → p 0 ≠ 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro m hk hm
      by_cases hz : m = 0
      · rwa [hz] at hm
      · obtain ⟨j, hj⟩ := exists_served hz
        have hmj : 0 < m j := Nat.pos_of_ne_zero fun h => hj (ufos_adm m j h)
        exact ih _ (hk ▸ sum_sub_lt hmj) _ rfl (step_pos_dep lam hp j m hj hm)
  have hz := h0 _ m rfl hm
  have hup : ∀ (k : ℕ) (n : State ι), ∑ j, n j = k → p n ≠ 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n hk
      by_cases hn : n = 0
      · rwa [hn]
      · obtain ⟨j, hj⟩ : ∃ j, 0 < n j := by
          by_contra hc
          push Not at hc
          exact hn (funext fun j => by have := hc j; simp only [Pi.zero_apply]; omega)
        exact step_pos_arr lam hp j n (hlam j) hj (ih _ (hk ▸ sum_sub_lt hj) _ rfl)
  exact hup _ n rfl

/-- The stationary distribution is unique when every type arrives at a positive rate. -/
theorem stationary_unique {lam : Option ι → ℝ≥0} (hlam : ∀ j, lam j ≠ 0)
    {π π' : State ι → ℝ≥0∞} (h : IsStationary ufos lam π) (h' : IsStationary ufos lam π') :
    π = π' := by
  have hs := step_of_stationary h
  have hs' := step_of_stationary h'
  let m : State ι → ℝ≥0∞ := fun n => min (π n) (π' n)
  have hmt : ∑' n, m n ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← h.total]
    exact ENNReal.tsum_le_tsum fun n => min_le_left _ _
  have hle : ∀ n, step lam m n ≤ m n := fun n => le_min
    ((step_mono lam (fun n => min_le_left _ _) n).trans (le_of_eq (congrFun hs n)))
    ((step_mono lam (fun n => min_le_right _ _) n).trans (le_of_eq (congrFun hs' n)))
  have hm : step lam m = m := by
    funext n
    by_contra hne
    have hlt : step lam m n < m n := lt_of_le_of_ne (hle n) hne
    have := ENNReal.tsum_lt_tsum (f := step lam m) (g := m)
      (by rw [step_total]; exact hmt) hle hlt
    rw [step_total] at this
    exact lt_irrefl _ this
  have hmn : ∀ n, m n ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hmt
  have key : ∀ ρ : State ι → ℝ≥0∞, step lam ρ = ρ → (∀ n, m n ≤ ρ n) →
      step lam (fun n => ρ n - m n) = fun n => ρ n - m n := by
    intro ρ hρ hmρ
    funext n
    have e : (fun n => m n + (ρ n - m n)) = ρ := funext fun n => add_tsub_cancel_of_le (hmρ n)
    have h1 := step_add lam m (fun n => ρ n - m n) n
    rw [e, hρ, hm] at h1
    have h2 : m n + (ρ n - m n) = m n + step lam (fun n => ρ n - m n) n := by
      rw [← h1]; exact add_tsub_cancel_of_le (hmρ n)
    exact ((ENNReal.add_right_inj (hmn n)).1 h2).symm
  have ka := key π hs fun n => min_le_left _ _
  have kb := key π' hs' fun n => min_le_right _ _
  have hzero : (∀ n, π n ≤ π' n) ∨ (∀ n, π' n ≤ π n) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hc
    have pa : π a - m a ≠ 0 := by
      rw [Ne, tsub_eq_zero_iff_le, not_le]
      exact lt_of_le_of_lt (min_le_right _ _) ha
    have pb : π' b - m b ≠ 0 := by
      rw [Ne, tsub_eq_zero_iff_le, not_le]
      exact lt_of_le_of_lt (min_le_left _ _) hb
    have qa := step_pos hlam ka pa 0
    have qb := step_pos hlam kb pb 0
    simp only [Ne, tsub_eq_zero_iff_le, not_le] at qa qb
    rcases le_total (π 0) (π' 0) with hh | hh
    · exact absurd qa (by simp only [m, min_eq_left hh]; exact lt_irrefl _)
    · exact absurd qb (by simp only [m, min_eq_right hh]; exact lt_irrefl _)
  have fin : ∀ p r : State ι → ℝ≥0∞, ∑' n, p n = 1 → ∑' n, r n = 1 → (∀ n, p n ≤ r n) → p = r := by
    intro p r hp hr hpr
    funext n
    by_contra hne
    have := ENNReal.tsum_lt_tsum (f := p) (g := r) (by rw [hp]; exact ENNReal.one_ne_top) hpr
      (lt_of_le_of_ne (hpr n) hne)
    rw [hp, hr] at this
    exact lt_irrefl _ this
  rcases hzero with hh | hh
  · exact fin π π' h.total h'.total hh
  · exact (fin π' π h'.total h.total hh).symm

end PartV

section PartZ

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-! ### The heavy-traffic statements -/

/-- Relative difference between the achieved steady-state job count and the HGI goal. -/
def relGap (lam : Option ι → ℝ≥0) (π : State ι → ℝ≥0∞) : ℝ :=
  ((ETot π).toReal - (HGI lam).toReal) / (HGI lam).toReal

/-- Explicit relative bound in terms of the load factor of any one link. -/
theorem ufos_relGap {lam : Option ι → ℝ≥0} (hr : ∀ i, rho lam i < 1) {a : ℝ≥0}
    (ha : ∀ i, lam (some i) ≤ a) (ha1 : a < 1) {π : State ι → ℝ≥0∞}
    (hπ : IsStationary ufos lam π) (i : ι) (hi : 0 < rho lam i) :
    0 ≤ relGap lam π ∧
    relGap lam π ≤ (Fintype.card ι - 1) * (a / (1 - a)) * ((1 - rho lam i) / rho lam i) := by
  have hL : Lam lam ≠ 0 := by
    intro h0
    have hz : ∀ j, lam j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff (s := (Finset.univ : Finset (Option ι))) (f := lam)).1 h0
      exact this j (Finset.mem_univ j)
    simp [rho, hz] at hi
  obtain ⟨h1, h2, h3, h4⟩ := ufos_gap hL hr ha ha1 hπ
  have hir : (0:ℝ) < rho lam i := by exact_mod_cast hi
  have hr1 : (rho lam i : ℝ) < 1 := by exact_mod_cast hr i
  have ha' : (a : ℝ) < 1 := by exact_mod_cast ha1
  have hH := h4 i
  have hpos : 0 < (rho lam i : ℝ) / (1 - rho lam i) := div_pos hir (by linarith)
  have hHpos : 0 < (HGI lam).toReal := lt_of_lt_of_le hpos hH
  have hle := ENNReal.toReal_mono h1 h2
  have hc : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hg : 0 ≤ ((Fintype.card ι : ℝ) - 1) * (a / (1 - a)) :=
    mul_nonneg (by linarith) (div_nonneg (NNReal.coe_nonneg _) (by linarith))
  refine ⟨div_nonneg (by linarith) hHpos.le, ?_⟩
  unfold relGap
  calc ((ETot π).toReal - (HGI lam).toReal) / (HGI lam).toReal
      ≤ (((Fintype.card ι : ℝ) - 1) * (a / (1 - a))) / (HGI lam).toReal :=
        div_le_div_of_nonneg_right (by linarith) hHpos.le
    _ ≤ (((Fintype.card ι : ℝ) - 1) * (a / (1 - a))) / (rho lam i / (1 - rho lam i)) :=
        div_le_div_of_nonneg_left hg hpos hH
    _ = _ := by rw [div_eq_mul_inv _ ((rho lam i : ℝ) / _), inv_div]

/-- **UFOS attains HGI performance in heavy traffic on every linear network.** The allocation does
not depend on the arrival rates. Along any family of arrival-rate vectors whose load factors are
below one, whose local arrival rates stay bounded away from one, and for which the load factor of
some link tends to one, the relative difference between `E(Tot)` under UFOS and the HGI goal
tends to zero. The other links may be critical at any speed, or not critical at all. -/
theorem ufos_HGI_heavy_traffic {α : Type*} {l : Filter α} (lam : α → Option ι → ℝ≥0)
    (hr : ∀ N i, rho (lam N) i < 1) {a : ℝ≥0} (ha : ∀ N i, lam N (some i) ≤ a) (ha1 : a < 1)
    (π : α → State ι → ℝ≥0∞) (hπ : ∀ N, IsStationary ufos (lam N) (π N))
    (i : α → ι) (hlim : Tendsto (fun N => (rho (lam N) (i N) : ℝ)) l (𝓝 1)) :
    Tendsto (fun N => relGap (lam N) (π N)) l (𝓝 0) := by
  have hpos : ∀ᶠ N in l, (0:ℝ) < rho (lam N) (i N) :=
    hlim.eventually (lt_mem_nhds one_pos)
  have hup : Tendsto (fun N => ((Fintype.card ι : ℝ) - 1) * (a / (1 - a))
      * ((1 - rho (lam N) (i N)) / rho (lam N) (i N))) l (𝓝 0) := by
    have h1 : Tendsto (fun N => (1 - (rho (lam N) (i N) : ℝ)) / rho (lam N) (i N)) l
        (𝓝 ((1 - 1) / 1)) := (tendsto_const_nhds.sub hlim).div hlim one_ne_zero
    have := h1.const_mul (((Fintype.card ι : ℝ) - 1) * (a / (1 - a)))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hpos] with N hN
    exact (ufos_relGap (hr N) (ha N) ha1 (hπ N) (i N) (by exact_mod_cast hN)).1
  · filter_upwards [hpos] with N hN
    exact (ufos_relGap (hr N) (ha N) ha1 (hπ N) (i N) (by exact_mod_cast hN)).2

/-- The arrival rates of the examples of Section 3: every type arrives at rate `ρ / 2`. -/
def sym (ρ : ℝ≥0) : Option ι → ℝ≥0 := fun _ => ρ / 2

/-- The symmetric `I`-link linear network: the stationary distribution exists, is unique, and
satisfies `0 ≤ (E(Tot) - HGI) / HGI ≤ (I - 1) (1 - ρ) / (2 - ρ)`. -/
theorem ufos_symmetric {ρ : ℝ≥0} (h0 : 0 < ρ) (h1 : ρ < 1) :
    (∃! π : State ι → ℝ≥0∞, IsStationary ufos (sym ρ) π) ∧
    ∀ π : State ι → ℝ≥0∞, IsStationary ufos (sym ρ) π →
      0 ≤ relGap (sym ρ) π ∧
      relGap (sym ρ) π ≤ (Fintype.card ι - 1) * ((1 - ρ) / (2 - ρ)) := by
  have hrho : ∀ i : ι, rho (sym ρ) i = ρ := fun i => by unfold rho sym; exact add_halves ρ
  have hne : ∀ j : Option ι, sym ρ j ≠ 0 := fun _ => (half_pos h0).ne'
  obtain ⟨π₀, hπ₀⟩ := exists_stationary (ι := ι) (lam := sym ρ) fun i => by rw [hrho]; exact h1
  refine ⟨⟨π₀, hπ₀, fun π hπ => stationary_unique hne hπ hπ₀⟩, fun π hπ => ?_⟩
  have ha1 : ρ / 2 < 1 := lt_of_le_of_lt (half_le_self zero_le) h1
  obtain ⟨p, q⟩ := ufos_relGap (a := ρ / 2) (fun i => by rw [hrho]; exact h1)
    (fun _ => le_rfl) ha1 hπ (Classical.arbitrary ι) (by rw [hrho]; exact h0)
  refine ⟨p, q.trans (le_of_eq ?_)⟩
  rw [hrho]
  have hp : (0:ℝ) < ρ := by exact_mod_cast h0
  have hp1 : (ρ:ℝ) < 1 := by exact_mod_cast h1
  have : (2:ℝ) - ρ ≠ 0 := by linarith
  have h3 : (1:ℝ) - ρ / 2 ≠ 0 := by linarith
  push_cast
  rw [mul_assoc]
  congr 1
  field_simp

/-- **The conjecture of Section 12**, for the two-link (`I = 2`) and three-link (`I = 3`) linear
networks: the relative difference between HGI performance and `E(Tot)` under UFOS vanishes as
`ρ → 1`. -/
theorem conjecture_2LLN_3LLN (I : ℕ) (hI : I = 2 ∨ I = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ₀ : ℝ≥0, ρ₀ < 1 ∧ ∀ ρ : ℝ≥0, ρ₀ < ρ → ρ < 1 →
      (∃! π : State (Fin I) → ℝ≥0∞, IsStationary ufos (sym ρ) π) ∧
      ∀ π : State (Fin I) → ℝ≥0∞, IsStationary ufos (sym ρ) π → |relGap (sym ρ) π| ≤ ε := by
  have hN : Nonempty (Fin I) := ⟨⟨0, by omega⟩⟩
  refine ⟨(1 - ε / 2).toNNReal, ?_, fun ρ hρ0 hρ1 => ?_⟩
  · rw [Real.toNNReal_lt_one]; linarith
  · have hpos : 0 < ρ := lt_of_le_of_lt zero_le hρ0
    obtain ⟨he, hb⟩ := ufos_symmetric (ι := Fin I) hpos hρ1
    refine ⟨he, fun π hπ => ?_⟩
    obtain ⟨p, q⟩ := hb π hπ
    rw [abs_of_nonneg p]
    refine q.trans ?_
    have hr : 1 - ε / 2 < (ρ:ℝ) := (Real.le_coe_toNNReal _).trans_lt (by exact_mod_cast hρ0)
    have hp1 : (ρ:ℝ) < 1 := by exact_mod_cast hρ1
    have hc : ((Fintype.card (Fin I) : ℝ) - 1) ≤ 2 := by
      rw [Fintype.card_fin]
      rcases hI with h | h <;> subst h <;> norm_num
    have hq : 0 ≤ (1 - (ρ:ℝ)) / (2 - ρ) := div_nonneg (by linarith) (by linarith)
    have hq2 : (1 - (ρ:ℝ)) / (2 - ρ) ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith

/-- The hypotheses of `ufos_HGI_heavy_traffic` are satisfiable, also when only one of the two
links becomes critical and the other keeps load `1/2`. -/
theorem heavy_traffic_nonvacuous : ∃ (lam : ℕ → Option (Fin 2) → ℝ≥0)
    (π : ℕ → State (Fin 2) → ℝ≥0∞), (∀ N i, rho (lam N) i < 1) ∧
      (∀ N i, lam N (some i) ≤ 3 / 4) ∧ (∀ N, IsStationary ufos (lam N) (π N)) ∧
      Tendsto (fun N => (rho (lam N) 0 : ℝ)) atTop (𝓝 1) ∧ ∀ N, rho (lam N) 1 = 1 / 2 := by
  let c : ℕ → ℝ≥0 := fun N => 1 / (4 * ((N : ℝ≥0) + 1))
  have hc0 : ∀ N, 0 < c N := fun N => by positivity
  have hc : ∀ N, c N ≤ 3 / 4 := fun N => by
    have h1 : (1:ℝ≥0) ≤ (N : ℝ≥0) + 1 := le_add_of_nonneg_left zero_le
    have h2 : c N ≤ 1 / 4 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      calc (4:ℝ≥0) = 4 * 1 := (mul_one _).symm
        _ ≤ 4 * ((N : ℝ≥0) + 1) := mul_le_mul_right h1 _
    refine h2.trans ?_
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  let lam : ℕ → Option (Fin 2) → ℝ≥0 := fun N j =>
    match j with
    | none => 1 / 4
    | some i => if i = 0 then 3 / 4 - c N else 1 / 4
  have e0 : ∀ N, (rho (lam N) 0 : ℝ) = 1 - c N := fun N => by
    simp only [rho, lam, ite_true, NNReal.coe_add, NNReal.coe_sub (hc N)]
    push_cast; ring
  have e1 : ∀ N, rho (lam N) 1 = 1 / 2 := fun N => by
    rw [← NNReal.coe_inj]
    simp only [rho, lam, NNReal.coe_add]
    norm_num
  have hr : ∀ N i, rho (lam N) i < 1 := fun N i => by
    rw [← NNReal.coe_lt_coe]
    fin_cases i
    · have h := e0 N
      have hp : (0:ℝ) < c N := by exact_mod_cast hc0 N
      simp only [Fin.zero_eta, NNReal.coe_one]
      linarith
    · have h := e1 N
      simp only [Fin.mk_one, h]
      push_cast; norm_num
  choose π hπ using fun N => exists_stationary (hr N)
  refine ⟨lam, π, hr, fun N i => ?_, hπ, ?_, e1⟩
  · show (if i = 0 then 3 / 4 - c N else 1 / 4) ≤ (3 / 4 : ℝ≥0)
    split_ifs
    · exact tsub_le_self
    · rw [← NNReal.coe_le_coe]; push_cast; norm_num
  · simp only [e0]
    have hlim : Tendsto (fun N => (c N : ℝ)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4 : ℝ)
      rw [mul_zero] at h1
      refine h1.congr fun N => ?_
      simp only [c]
      push_cast
      have : (N:ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have := hlim.const_sub 1
    simpa using this

end PartZ

end UFOS
