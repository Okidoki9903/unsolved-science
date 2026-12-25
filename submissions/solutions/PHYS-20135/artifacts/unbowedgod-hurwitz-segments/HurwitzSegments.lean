import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Segments of Hurwitz polynomials: Open Problems 2 and 6

Source: B. Aguirre-Hernández, F. R. García-Sosa, C. A. Loredo-Villalobos, R. Villafuerte-Segura,
E. Campos-Cantón, *Open Problems Related to the Hurwitz Stability of Polynomials Segments*,
Math. Probl. Eng. 2018, Article ID 2075903.

* `segment_lemma` : the criterion of the Segment Lemma holds for Hurwitz polynomials of arbitrary,
  possibly different, degrees (Open Problem 2).
* `open_problem_6` : a Hurwitz segment for which all four of Rantzer's conditions hold while the
  matrix inequalities (11) and (17) fail, in both orders of the end points (Open Problem 6).
-/

namespace HurwitzSegments

open Polynomial

/-! ## Definitions -/

/-- Definition 1 of the source: all roots have negative real part. -/
def Hurwitz (p : ℝ[X]) : Prop := ∀ z : ℂ, aeval z p = 0 → z.re < 0

/-- The polynomial `t p₀ + (1 - t) p₁`. -/
noncomputable def seg (p₀ p₁ : ℝ[X]) (t : ℝ) : ℝ[X] := C t * p₀ + C (1 - t) * p₁

/-- The segment `[p₀, p₁]` is Hurwitz. -/
def SegmentHurwitz (p₀ p₁ : ℝ[X]) : Prop := ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Hurwitz (seg p₀ p₁ t)

/-- `p^e(ω) = a₀ - a₂ ω² + a₄ ω⁴ - …`, formula (5). -/
noncomputable def pe (p : ℝ[X]) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), (-1) ^ k * p.coeff (2 * k) * w ^ (2 * k)

/-- `p^o(ω) = a₁ - a₃ ω² + a₅ ω⁴ - …`, formula (5). -/
noncomputable def po (p : ℝ[X]) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), (-1) ^ k * p.coeff (2 * k + 1) * w ^ (2 * k)

/-- The three conditions of the Segment Lemma at the frequency `ω`. -/
def Crossing (p₀ p₁ : ℝ[X]) (w : ℝ) : Prop :=
  pe p₀ w * po p₁ w - pe p₁ w * po p₀ w = 0 ∧ pe p₀ w * pe p₁ w ≤ 0 ∧ po p₀ w * po p₁ w ≤ 0

/-! ## Even and odd parts -/

lemma sum_range_two_mul (f : ℕ → ℂ) (m : ℕ) :
    ∑ n ∈ Finset.range (2 * m), f n = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- `p(iω) = p^e(ω) + iω p^o(ω)`. -/
lemma aeval_I (p : ℝ[X]) (w : ℝ) :
    aeval (Complex.I * w) p = (pe p w : ℂ) + Complex.I * (w * po p w : ℝ) := by
  rw [aeval_eq_sum_range' (n := 2 * (p.natDegree + 1)) (by omega), sum_range_two_mul, pe, po]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hI : Complex.I ^ (2 * k) = (-1) ^ k := by rw [pow_mul, Complex.I_sq]
  rw [Algebra.smul_def, Algebra.smul_def, mul_pow, mul_pow, pow_succ Complex.I, pow_succ (w : ℂ), hI]
  simp only [Complex.coe_algebraMap]
  ring

lemma aeval_seg (p₀ p₁ : ℝ[X]) (t : ℝ) (z : ℂ) :
    aeval z (seg p₀ p₁ t) = t * aeval z p₀ + (1 - t) * aeval z p₁ := by
  simp [seg]

lemma pe_neg (p : ℝ[X]) (w : ℝ) : pe p (-w) = pe p w := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_mul, pow_mul, neg_sq]

lemma po_neg (p : ℝ[X]) (w : ℝ) : po p (-w) = po p w := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_mul, pow_mul, neg_sq]

/-! ## Elementary facts on Hurwitz polynomials -/

lemma Hurwitz.ne_zero {p : ℝ[X]} (h : Hurwitz p) : p ≠ 0 := by
  rintro rfl
  have := h 1 (by simp)
  norm_num at this

lemma Hurwitz.neg {p : ℝ[X]} (h : Hurwitz p) : Hurwitz (-p) := fun z hz => h z (by simpa using hz)

/-- A Hurwitz polynomial with positive leading coefficient is positive at `0`. -/
lemma Hurwitz.coeff_zero_pos {p : ℝ[X]} (h : Hurwitz p) (hl : 0 < p.leadingCoeff) :
    0 < p.eval 0 := by
  refine zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun r hr => ?_) hl.le
  have : aeval (r : ℂ) p = 0 := by
    rw [show (r : ℂ) = algebraMap ℝ ℂ r from rfl, aeval_algebraMap_apply, coe_aeval_eq_eval,
      hr.eq_zero, map_zero]
  have := h _ this
  rwa [Complex.ofReal_re] at this

lemma Hurwitz.same_sign {p₀ p₁ : ℝ[X]} (h₀ : Hurwitz p₀) (h₁ : Hurwitz p₁)
    (hl : 0 < p₀.leadingCoeff * p₁.leadingCoeff) : 0 < p₀.eval 0 * p₁.eval 0 := by
  rcases lt_trichotomy p₀.leadingCoeff 0 with h | h | h
  · have h' : p₁.leadingCoeff < 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    have e₀ := h₀.neg.coeff_zero_pos (by rw [leadingCoeff_neg]; linarith)
    have e₁ := h₁.neg.coeff_zero_pos (by rw [leadingCoeff_neg]; linarith)
    rw [eval_neg] at e₀ e₁
    nlinarith
  · rw [h] at hl; simp at hl
  · have h' : 0 < p₁.leadingCoeff := by
      by_contra hc
      push Not at hc
      nlinarith
    exact mul_pos (h₀.coeff_zero_pos h) (h₁.coeff_zero_pos h')

/-- Product formula over the complex roots. -/
lemma aeval_eq_prod (p : ℝ[X]) (z : ℂ) :
    aeval z p = p.leadingCoeff * ((p.map (algebraMap ℝ ℂ)).roots.map fun r => z - r).prod ∧
      Multiset.card (p.map (algebraMap ℝ ℂ)).roots = p.natDegree := by
  have hs : (p.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  constructor
  · have := hs.eval_eq_prod_roots z
    rw [eval_map_algebraMap, leadingCoeff_map] at this
    exact this
  · rw [← hs.natDegree_eq_card_roots, natDegree_map]

lemma root_re {p : ℝ[X]} (h : Hurwitz p) {r : ℂ} (hr : r ∈ (p.map (algebraMap ℝ ℂ)).roots) :
    r.re < 0 := by
  have := (mem_roots'.1 hr).2
  rw [IsRoot.def, eval_map_algebraMap] at this
  exact h r this

/-- `|lc| (Re z)^n ≤ |p(z)|` in the right half plane. -/
lemma Hurwitz.lower {p : ℝ[X]} (h : Hurwitz p) {z : ℂ} (hz : 0 ≤ z.re) :
    |p.leadingCoeff| * z.re ^ p.natDegree ≤ ‖aeval z p‖ := by
  obtain ⟨h1, h2⟩ := aeval_eq_prod p z
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← h2]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have key : ∀ s : Multiset ℂ, (∀ r ∈ s, r.re < 0) →
      z.re ^ Multiset.card s ≤ ‖(s.map fun r => z - r).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ, mul_comm]
      have ha : z.re ≤ ‖z - a‖ := by
        have h1 : (z - a).re ≤ ‖z - a‖ := Complex.re_le_norm _
        have h2 := hs a (Multiset.mem_cons_self a s)
        rw [Complex.sub_re] at h1
        linarith
      exact mul_le_mul ha (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)) (by positivity)
        (norm_nonneg _)
  exact key _ fun r hr => root_re h hr

/-- `κ (1 + |z|)^n ≤ |p(z)|` in the closed right half plane, for some `κ > 0`. -/
lemma Hurwitz.lower' {p : ℝ[X]} (h : Hurwitz p) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z : ℂ, 0 ≤ z.re → κ * (1 + ‖z‖) ^ p.natDegree ≤ ‖aeval z p‖ := by
  have key : ∀ s : Multiset ℂ, (∀ r ∈ s, r.re < 0) → ∃ κ : ℝ, 0 < κ ∧ ∀ z : ℂ, 0 ≤ z.re →
      κ * (1 + ‖z‖) ^ Multiset.card s ≤ ‖(s.map fun r => z - r).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, fun z _ => by simp⟩
    | cons a s ih =>
      intro hs
      obtain ⟨κ, hκ, hb⟩ := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      have ha := hs a (Multiset.mem_cons_self a s)
      have hden : 0 < 1 + ‖a‖ - a.re := by have := norm_nonneg a; linarith
      refine ⟨(-a.re) / (1 + ‖a‖ - a.re) * κ, mul_pos (div_pos (by linarith) hden) hκ,
        fun z hz => ?_⟩
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ]
      have h1 : -a.re ≤ ‖z - a‖ := by
        have := Complex.re_le_norm (z - a)
        rw [Complex.sub_re] at this
        linarith
      have h2 : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
      have h3 : (-a.re) / (1 + ‖a‖ - a.re) * (1 + ‖z‖) ≤ ‖z - a‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        have hn := norm_nonneg a
        nlinarith
      calc (-a.re) / (1 + ‖a‖ - a.re) * κ * ((1 + ‖z‖) ^ Multiset.card s * (1 + ‖z‖))
          = ((-a.re) / (1 + ‖a‖ - a.re) * (1 + ‖z‖)) * (κ * (1 + ‖z‖) ^ Multiset.card s) := by ring
        _ ≤ ‖z - a‖ * ‖(s.map fun r => z - r).prod‖ :=
          mul_le_mul h3 (hb z hz) (by positivity) (norm_nonneg _)
  obtain ⟨κ, hκ, hb⟩ := key _ fun r hr => root_re h hr
  refine ⟨|p.leadingCoeff| * κ, mul_pos (abs_pos.2 (leadingCoeff_ne_zero.2 h.ne_zero)) hκ,
    fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := aeval_eq_prod p z
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb z hz) (abs_nonneg _)

/-- Polynomial growth. -/
lemma upper (p : ℝ[X]) {n : ℕ} (hn : p.natDegree ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖aeval z p‖ ≤ B * (1 + ‖z‖) ^ n := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hz := norm_nonneg z
  calc ‖z‖ ^ k ≤ (1 + ‖z‖) ^ k := pow_le_pow_left₀ hz (by linarith) k
    _ ≤ (1 + ‖z‖) ^ n := pow_le_pow_right₀ (by linarith)
        (by have := Finset.mem_range.1 hk; omega)

/-! ## The boundary crossing argument -/

lemma seg_coeff (p₀ p₁ : ℝ[X]) (t : ℝ) (n : ℕ) :
    (seg p₀ p₁ t).coeff n = t * p₀.coeff n + (1 - t) * p₁.coeff n := by
  rw [seg, coeff_add, coeff_C_mul, coeff_C_mul]

lemma seg_natDegree_le {p₀ p₁ : ℝ[X]} (hd : p₁.natDegree ≤ p₀.natDegree) (t : ℝ) :
    (seg p₀ p₁ t).natDegree ≤ p₀.natDegree := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _)
  · exact (natDegree_C_mul_le _ _).trans hd

/-- No root of the segment lies on the imaginary axis, for `0 < t ≤ 1`. -/
lemma no_axis_root {p₀ p₁ : ℝ[X]} (h₀ : Hurwitz p₀) (h₁ : Hurwitz p₁)
    (hl : 0 < p₀.leadingCoeff * p₁.leadingCoeff) (hc : ¬ ∃ w : ℝ, 0 < w ∧ Crossing p₀ p₁ w)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (w : ℝ) : aeval (Complex.I * w) (seg p₀ p₁ t) ≠ 0 := by
  intro h
  rw [aeval_seg, aeval_I, aeval_I] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.zero_re, Complex.zero_im] at hre him
  have he : t * pe p₀ w + (1 - t) * pe p₁ w = 0 := by linarith
  have ho' : w * (t * po p₀ w + (1 - t) * po p₁ w) = 0 := by linarith
  rcases eq_or_ne w 0 with rfl | hw
  · have hs := h₀.same_sign h₁ hl
    have e : ∀ p : ℝ[X], pe p 0 = p.eval 0 := by
      intro p
      rw [pe, Finset.sum_range_succ', Finset.sum_eq_zero]
      · simp [coeff_zero_eq_eval_zero]
      · intro k _; simp
    rw [e, e] at he
    have hp : p₀.eval 0 ≠ 0 := fun h0 => by rw [h0] at hs; simp at hs
    have h2 : 0 < t * p₀.eval 0 ^ 2 := by positivity
    have h3 : 0 ≤ (1 - t) * (p₀.eval 0 * p₁.eval 0) := mul_nonneg (by linarith) hs.le
    have h4 : t * p₀.eval 0 ^ 2 + (1 - t) * (p₀.eval 0 * p₁.eval 0) = 0 := by
      linear_combination p₀.eval 0 * he
    linarith
  · have ho : t * po p₀ w + (1 - t) * po p₁ w = 0 := by
      rcases mul_eq_zero.1 ho' with h | h
      · exact absurd h hw
      · exact h
    have cross : Crossing p₀ p₁ w := by
      refine ⟨?_, ?_, ?_⟩
      · have : t * (pe p₀ w * po p₁ w - pe p₁ w * po p₀ w) = 0 := by
          linear_combination po p₁ w * he - pe p₁ w * ho
        exact (mul_eq_zero.1 this).resolve_left ht0.ne'
      · by_contra hpos
        push Not at hpos
        have : t * (pe p₀ w * pe p₁ w) = -((1 - t) * pe p₁ w ^ 2) := by
          linear_combination pe p₁ w * he
        have h1 := mul_pos ht0 hpos
        have h2 : 0 ≤ (1 - t) * pe p₁ w ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        linarith
      · by_contra hpos
        push Not at hpos
        have : t * (po p₀ w * po p₁ w) = -((1 - t) * po p₁ w ^ 2) := by
          linear_combination po p₁ w * ho
        have h1 := mul_pos ht0 hpos
        have h2 : 0 ≤ (1 - t) * po p₁ w ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        linarith
    rcases lt_or_gt_of_ne hw with hneg | hpos
    · refine hc ⟨-w, by linarith, ?_⟩
      unfold Crossing at cross ⊢
      rw [pe_neg, pe_neg, po_neg, po_neg]; exact cross
    · exact hc ⟨w, hpos, cross⟩

lemma seg_add (p₀ p₁ : ℝ[X]) (s t : ℝ) (z : ℂ) :
    aeval z (seg p₀ p₁ s) = aeval z (seg p₀ p₁ t) + ((s - t : ℝ) : ℂ) * aeval z (p₀ - p₁) := by
  rw [aeval_seg, aeval_seg, map_sub]
  push_cast
  ring

/-- The criterion, when `p₀` has the larger degree. -/
lemma segment_of_no_crossing {p₀ p₁ : ℝ[X]} (h₀ : Hurwitz p₀) (h₁ : Hurwitz p₁)
    (hl : 0 < p₀.leadingCoeff * p₁.leadingCoeff) (hd : p₁.natDegree ≤ p₀.natDegree)
    (hc : ¬ ∃ w : ℝ, 0 < w ∧ Crossing p₀ p₁ w) : SegmentHurwitz p₀ p₁ := by
  set N := p₀.natDegree with hN
  -- the top coefficient does not vanish for 0 < t ≤ 1
  have htop : ∀ t : ℝ, 0 < t → t ≤ 1 → (seg p₀ p₁ t).coeff N ≠ 0 := by
    intro t ht0 ht1 h
    rw [seg_coeff] at h
    have e0 : p₀.coeff N = p₀.leadingCoeff := rfl
    have hp0 : p₀.leadingCoeff ≠ 0 := fun h0 => by rw [h0] at hl; simp at hl
    have hsq : 0 < t * p₀.leadingCoeff ^ 2 := by positivity
    rcases eq_or_lt_of_le hd with hdeg | hdeg
    · have e1 : p₁.coeff N = p₁.leadingCoeff := by rw [leadingCoeff, hdeg]
      rw [e0, e1] at h
      have h3 : 0 ≤ (1 - t) * (p₀.leadingCoeff * p₁.leadingCoeff) := mul_nonneg (by linarith) hl.le
      have h4 : t * p₀.leadingCoeff ^ 2 + (1 - t) * (p₀.leadingCoeff * p₁.leadingCoeff) = 0 := by
        linear_combination p₀.leadingCoeff * h
      linarith
    · rw [e0, coeff_eq_zero_of_natDegree_lt hdeg] at h
      nlinarith
  have hdegt : ∀ t : ℝ, (seg p₀ p₁ t).coeff N ≠ 0 → (seg p₀ p₁ t).natDegree = N := fun t ht =>
    natDegree_eq_of_le_of_coeff_ne_zero (seg_natDegree_le hd t) ht
  let u : Set ℝ := {t | Hurwitz (seg p₀ p₁ t) ∧ (seg p₀ p₁ t).coeff N ≠ 0}
  have hu : IsOpen u := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ht, htc⟩
    obtain ⟨κ, hκ, hb⟩ := ht.lower'
    rw [hdegt t htc] at hb
    obtain ⟨B, hB, hB'⟩ := upper (p₀ - p₁) (n := N)
      ((natDegree_sub_le _ _).trans (max_le le_rfl hd))
    have hcont : Continuous fun s => (seg p₀ p₁ s).coeff N := by
      simp only [seg_coeff]; fun_prop
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (isOpen_ne.preimage hcont : IsOpen {s | (seg p₀ p₁ s).coeff N ≠ 0}) t htc
    refine ⟨min ε (κ / (B + 1)), lt_min hε (by positivity), fun s hs => ⟨fun z hz => ?_, hball ?_⟩⟩
    · by_contra hre
      push Not at hre
      have hst : |s - t| < κ / (B + 1) := by
        have := Metric.mem_ball.1 hs
        rw [Real.dist_eq] at this
        exact this.trans_le (min_le_right _ _)
      rw [seg_add p₀ p₁ s t] at hz
      have e : ‖aeval z (seg p₀ p₁ t)‖ = |s - t| * ‖aeval z (p₀ - p₁)‖ := by
        rw [eq_neg_of_add_eq_zero_left hz, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hb z hre
      have h2 := hB' z
      have hpow : 0 < (1 + ‖z‖) ^ N := by have := norm_nonneg z; positivity
      have h3 : |s - t| * ‖aeval z (p₀ - p₁)‖ ≤ |s - t| * (B * (1 + ‖z‖) ^ N) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h4 : |s - t| * (B + 1) < κ := by
        rwa [lt_div_iff₀ (by positivity)] at hst
      have h5 : |s - t| * B < κ := by
        have := abs_nonneg (s - t); nlinarith
      have h6 : |s - t| * (B * (1 + ‖z‖) ^ N) < κ * (1 + ‖z‖) ^ N := by
        rw [← mul_assoc]; exact mul_lt_mul_of_pos_right h5 hpow
      linarith
    · exact Metric.ball_subset_ball (min_le_left _ _) hs
  have hclosed : closure u ∩ Set.Ioc (0 : ℝ) 1 ⊆ u := by
    rintro t ⟨htu, ht0, ht1⟩
    refine ⟨fun z hz => ?_, htop t ht0 ht1⟩
    by_contra hre
    push Not at hre
    rcases eq_or_lt_of_le hre with h0 | hpos
    · have : z = Complex.I * (z.im : ℝ) := by
        apply Complex.ext <;> simp [← h0]
      rw [this] at hz
      exact no_axis_root h₀ h₁ hl hc ht0 ht1 _ hz
    · obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 htu
      have hc1 : Continuous fun x : ℝ => ‖aeval z (seg p₀ p₁ x)‖ := by
        simp only [aeval_seg]; fun_prop
      have hc2 : Continuous fun x : ℝ => |(seg p₀ p₁ x).coeff N| * z.re ^ N := by
        simp only [seg_coeff]; fun_prop
      have hle : |(seg p₀ p₁ t).coeff N| * z.re ^ N ≤ ‖aeval z (seg p₀ p₁ t)‖ := by
        refine le_of_tendsto_of_tendsto' ((hc2.tendsto t).comp hlim) ((hc1.tendsto t).comp hlim) ?_
        intro k
        have := (hs k).1.lower hre
        rw [leadingCoeff, hdegt _ (hs k).2] at this
        exact this
      rw [hz, norm_zero] at hle
      have : 0 < |(seg p₀ p₁ t).coeff N| * z.re ^ N :=
        mul_pos (abs_pos.2 (htop t ht0 ht1)) (pow_pos hpos N)
      linarith
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ u := by
    refine isPreconnected_Ioc.subset_of_closure_inter_subset hu
      ⟨1, ⟨one_pos, le_rfl⟩, ?_, htop 1 one_pos le_rfl⟩ hclosed
    intro z hz
    rw [aeval_seg] at hz
    exact h₀ z (by simpa using hz)
  intro t ht0 ht1
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · intro z hz
    rw [aeval_seg] at hz
    exact h₁ z (by simpa using hz)
  · exact (hsub ⟨hpos, ht1⟩).1

lemma seg_symm (p₀ p₁ : ℝ[X]) (t : ℝ) : seg p₀ p₁ t = seg p₁ p₀ (1 - t) := by
  rw [seg, seg, sub_sub_cancel, add_comm]

lemma SegmentHurwitz.symm {p₀ p₁ : ℝ[X]} (h : SegmentHurwitz p₀ p₁) : SegmentHurwitz p₁ p₀ := by
  intro t ht0 ht1
  rw [seg_symm]
  exact h _ (by linarith) (by linarith)

lemma convex_zero {S D x y : ℝ} (h : 0 < S + D) (k : S * x + D * y = 0) :
    S / (S + D) * x + (1 - S / (S + D)) * y = 0 := by
  have hne := h.ne'
  have : S / (S + D) * x + (1 - S / (S + D)) * y = (S * x + D * y) / (S + D) := by
    field_simp; ring
  rw [this, k, zero_div]

/-- **Open Problem 2.**  The Segment Lemma holds without any hypothesis on the degrees: for Hurwitz
polynomials with leading coefficients of the same sign, the segment is Hurwitz if and only if no
`ω > 0` satisfies the three conditions of the lemma. -/
theorem segment_lemma (p₀ p₁ : ℝ[X]) (h₀ : Hurwitz p₀) (h₁ : Hurwitz p₁)
    (hl : 0 < p₀.leadingCoeff * p₁.leadingCoeff) :
    SegmentHurwitz p₀ p₁ ↔ ¬ ∃ w : ℝ, 0 < w ∧ pe p₀ w * po p₁ w - pe p₁ w * po p₀ w = 0 ∧
      pe p₀ w * pe p₁ w ≤ 0 ∧ po p₀ w * po p₁ w ≤ 0 := by
  constructor
  · rintro hs ⟨w, hw, c1, c2, c3⟩
    -- the two values on the imaginary axis are negatively proportional
    have n0 : aeval (Complex.I * w) p₀ ≠ 0 := fun h => by
      have := h₀ _ h; simp at this
    have n1 : aeval (Complex.I * w) p₁ ≠ 0 := fun h => by
      have := h₁ _ h; simp at this
    have nz : ∀ p : ℝ[X], aeval (Complex.I * w) p ≠ 0 → 0 < pe p w ^ 2 + po p w ^ 2 := by
      intro p hp
      by_contra hcon
      push Not at hcon
      have a1 : pe p w = 0 := by nlinarith [sq_nonneg (pe p w), sq_nonneg (po p w)]
      have a2 : po p w = 0 := by nlinarith [sq_nonneg (pe p w), sq_nonneg (po p w)]
      apply hp
      rw [aeval_I, a1, a2]; simp
    obtain ⟨t, ht0, ht1, te, to'⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * pe p₀ w + (1 - t) * pe p₁ w = 0 ∧
        t * po p₀ w + (1 - t) * po p₁ w = 0 := by
      have q0 := nz p₀ n0
      have q1 := nz p₁ n1
      set a := pe p₀ w
      set b := po p₀ w
      set c := pe p₁ w
      set d := po p₁ w
      -- with S = c² + d² and D = -(a c + b d) ≥ 0, the parameter is S / (S + D)
      have hD : 0 ≤ -(a * c + b * d) := by linarith
      have hS : 0 < (c ^ 2 + d ^ 2) + -(a * c + b * d) := by linarith
      refine ⟨(c ^ 2 + d ^ 2) / ((c ^ 2 + d ^ 2) + -(a * c + b * d)), div_nonneg q1.le hS.le,
        (div_le_one hS).2 (by linarith), ?_, ?_⟩
      · exact convex_zero hS (by linear_combination d * c1)
      · exact convex_zero hS (by linear_combination -c * c1)
    have hz : aeval (Complex.I * w) (seg p₀ p₁ t) = 0 := by
      rw [aeval_seg, aeval_I, aeval_I]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
          Complex.add_im, Complex.mul_im, Complex.zero_re]
        linear_combination te
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
          Complex.add_im, Complex.mul_im, Complex.zero_im]
        linear_combination w * to'
    have := hs t ht0 ht1 _ hz
    simp at this
  · intro hc
    rcases le_total p₁.natDegree p₀.natDegree with hd | hd
    · exact segment_of_no_crossing h₀ h₁ hl hd hc
    · refine (segment_of_no_crossing h₁ h₀ (by rwa [mul_comm]) hd ?_).symm
      rintro ⟨w, hw, c1, c2, c3⟩
      refine hc ⟨w, hw, by linear_combination -c1, by rwa [mul_comm], by rwa [mul_comm]⟩

/-- The case asked for in the source: different degrees. -/
theorem segment_lemma_of_natDegree_lt (p₀ p₁ : ℝ[X]) (h₀ : Hurwitz p₀) (h₁ : Hurwitz p₁)
    (hl : 0 < p₀.leadingCoeff * p₁.leadingCoeff) (_hd : p₁.natDegree < p₀.natDegree) :
    SegmentHurwitz p₀ p₁ ↔ ¬ ∃ w : ℝ, 0 < w ∧ pe p₀ w * po p₁ w - pe p₁ w * po p₀ w = 0 ∧
      pe p₀ w * pe p₁ w ≤ 0 ∧ po p₀ w * po p₁ w ≤ 0 :=
  segment_lemma p₀ p₁ h₀ h₁ hl

/-! ## Open Problem 6 -/

/-- `∂ arg δ(iω) / ∂ω`, with the principal argument. -/
noncomputable def argD (d : ℝ[X]) (w : ℝ) : ℝ :=
  deriv (fun x : ℝ => (aeval (Complex.I * x) d).arg) w

/-- The bound `|sin(2 arg δ(iω)) / (2ω)|` in (7) and (9). -/
noncomputable def sinB (d : ℝ[X]) (w : ℝ) : ℝ :=
  |Real.sin (2 * (aeval (Complex.I * w) d).arg) / (2 * w)|

/-- The number of roots in the open left half plane, with multiplicity. -/
noncomputable def leftRoots (p : ℝ[X]) : ℕ := by
  classical
  exact Multiset.card ((p.map (algebraMap ℝ ℂ)).roots.filter fun r => r.re < 0)

/-- Rantzer's condition (i), formula (6). -/
def Rantzer1 (p₀ p₁ : ℝ[X]) : Prop :=
  ∀ w : ℝ, 0 < w → aeval (Complex.I * w) (p₁ - p₀) ≠ 0 → argD (p₁ - p₀) w < 0

/-- Rantzer's condition (ii), formula (7). -/
def Rantzer2 (p₀ p₁ : ℝ[X]) : Prop := 1 ≤ leftRoots p₀ ∧ 1 ≤ leftRoots p₁ ∧
  ∀ w : ℝ, 0 < w → aeval (Complex.I * w) (p₁ - p₀) ≠ 0 → argD (p₁ - p₀) w < sinB (p₁ - p₀) w

/-- Rantzer's condition (iii), formula (8). -/
def Rantzer3 (p₀ p₁ : ℝ[X]) : Prop := 1 ≤ leftRoots p₀ ∧ 1 ≤ leftRoots p₁ ∧
  ∀ w : ℝ, 0 < w → aeval (Complex.I * w) (p₁ - p₀) ≠ 0 → argD (p₁ - p₀) w ≤ 0

/-- Rantzer's condition (iv), formula (9). -/
def Rantzer4 (p₀ p₁ : ℝ[X]) : Prop := 2 ≤ leftRoots p₀ ∧ 2 ≤ leftRoots p₁ ∧
  ∀ w : ℝ, 0 < w → aeval (Complex.I * w) (p₁ - p₀) ≠ 0 → argD (p₁ - p₀) w ≤ sinB (p₁ - p₀) w

/-- The monic cubic `s³ + a s² + b s + c`. -/
noncomputable def cubic (a b c : ℝ) : ℝ[X] := X ^ 3 + C a * X ^ 2 + C b * X + C c

/-- The matrix `E(3,3)` of (10) for `s³ + a₁ s² + a₂ s + a₃`. -/
def E3 (a₁ a₂ a₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; -a₂, a₁, -1, 0; 0, -a₃, a₂, -a₁; 0, 0, 0, a₃]

/-- The matrix `D(3,3)` of (14) for `s³ + a₁ s² + a₂ s + a₃`. -/
def D3 (a₁ a₂ a₃ : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  !![a₁, -1, 0, 0; -a₃, a₂, -a₁, 1; 0, 0, a₃, -a₂]

/-- All components are nonnegative and one is positive, the relation used in (11) and (17). -/
def Semipos {n : ℕ} (v : Fin n → ℝ) : Prop := (∀ i, 0 ≤ v i) ∧ ∃ i, 0 < v i

/-- The matrices reproduce the vectors printed in Example 8 of the source. -/
theorem example_8 :
    (E3 (1 / 2) 5 (1 / 2)).mulVec ![1, 37, 11 / 2, 1] = ![1, 8, 17 / 2, 1 / 2] ∧
      (D3 (1 / 2) 5 (1 / 2)).mulVec ![1, 37, 11 / 2, 1] = ![-73 / 2, 731 / 4, -9 / 4] := by
  constructor
  · ext i; fin_cases i <;> simp [E3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  · ext i; fin_cases i <;> simp [D3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

/-- Routh-Hurwitz for cubics, the direction needed here. -/
lemma cubic_hurwitz {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : c < a * b) :
    Hurwitz (cubic a b c) := by
  intro z hz
  simp only [cubic, map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] at hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at hre him
  set x := z.re
  set y := z.im
  by_contra hcon
  push Not at hcon
  have h1 : y * (3 * x ^ 2 - y ^ 2 + 2 * a * x + b) = 0 := by linear_combination him
  rcases mul_eq_zero.1 h1 with hy | hy
  · rw [hy] at hre
    have : 0 < x ^ 3 + a * x ^ 2 + b * x + c := by positivity
    have e : x ^ 3 + a * x ^ 2 + b * x + c = 0 := by linear_combination hre
    linarith
  · have e : -(8 * x ^ 3) - 8 * a * x ^ 2 - (2 * b + 2 * a ^ 2) * x + c - a * b = 0 := by
      linear_combination hre - (3 * x + a) * hy
    have p1 : 0 ≤ 8 * x ^ 3 := by positivity
    have p2 : 0 ≤ 8 * a * x ^ 2 := by positivity
    have p3 : 0 ≤ (2 * b + 2 * a ^ 2) * x := by positivity
    linarith

lemma cubic_natDegree (a b c : ℝ) : (cubic a b c).natDegree = 3 := by
  unfold cubic; compute_degree!

lemma cubic_leftRoots {a b c : ℝ} (h : Hurwitz (cubic a b c)) : leftRoots (cubic a b c) = 3 := by
  classical
  unfold leftRoots
  have e : ((cubic a b c).map (algebraMap ℝ ℂ)).roots.filter (fun r => r.re < 0)
      = ((cubic a b c).map (algebraMap ℝ ℂ)).roots :=
    Multiset.filter_eq_self.2 fun r hr => root_re h hr
  have hc := (aeval_eq_prod (cubic a b c) 0).2
  rw [cubic_natDegree] at hc
  rw [← hc]
  convert congrArg Multiset.card e

lemma argD_one_sub_X (w : ℝ) : argD (1 - X) w = -1 / (1 + w ^ 2) := by
  have hf : HasDerivAt (fun x : ℝ => (1 : ℂ) - Complex.I * x) (-Complex.I) w := by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 w := Complex.ofRealCLM.hasDerivAt
    have h2 := (h1.const_mul Complex.I).const_sub 1
    simpa using h2
  have hs : (1 : ℂ) - Complex.I * w ∈ Complex.slitPlane := by
    left; simp
  have h3 := hf.clog_real hs
  have h4 : HasDerivAt (fun x : ℝ => (Complex.log ((1 : ℂ) - Complex.I * x)).im)
      ((-Complex.I) / (1 - Complex.I * w)).im w := by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt w h3
  have e : (fun x : ℝ => (aeval (Complex.I * x) (1 - X : ℝ[X])).arg)
      = fun x : ℝ => (Complex.log ((1 : ℂ) - Complex.I * x)).im := by
    funext x
    rw [Complex.log_im]; simp
  have hn : Complex.normSq (1 - Complex.I * w) = 1 + w ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [argD, e, h4.deriv, Complex.div_im, hn]
  simp

/-- **Open Problem 6: yes.**  The end points `s³ + s² + 5s + 1` and `s³ + s² + 4s + 2` span a Hurwitz
segment, all four of Rantzer's conditions hold, and both matrix inequalities (11) and (17) fail, also
after exchanging the end points. -/
theorem open_problem_6 :
    Hurwitz (cubic 1 5 1) ∧ Hurwitz (cubic 1 4 2) ∧ SegmentHurwitz (cubic 1 5 1) (cubic 1 4 2) ∧
      Rantzer1 (cubic 1 5 1) (cubic 1 4 2) ∧ Rantzer2 (cubic 1 5 1) (cubic 1 4 2) ∧
      Rantzer3 (cubic 1 5 1) (cubic 1 4 2) ∧ Rantzer4 (cubic 1 5 1) (cubic 1 4 2) ∧
      ¬ Semipos ((E3 1 5 1).mulVec ![1, 1, 4, 2]) ∧ ¬ Semipos ((D3 1 5 1).mulVec ![1, 1, 4, 2]) ∧
      ¬ Semipos ((E3 1 4 2).mulVec ![1, 1, 5, 1]) ∧ ¬ Semipos ((D3 1 4 2).mulVec ![1, 1, 5, 1]) := by
  have h0 : Hurwitz (cubic 1 5 1) :=
    cubic_hurwitz (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : Hurwitz (cubic 1 4 2) :=
    cubic_hurwitz (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : cubic 1 4 2 - cubic 1 5 1 = 1 - X := by
    unfold cubic
    have e1 : (C 5 : ℝ[X]) = C 4 + 1 := by rw [← C_1, ← C_add]; norm_num
    have e2 : (C 2 : ℝ[X]) = 1 + 1 := by rw [← C_1, ← C_add]; norm_num
    rw [e1, e2, C_1]; ring
  have r0 := cubic_leftRoots h0
  have r1 := cubic_leftRoots h1
  have neg : ∀ w : ℝ, argD (cubic 1 4 2 - cubic 1 5 1) w < 0 := by
    intro w
    rw [hd, argD_one_sub_X]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have nn : ∀ w : ℝ, 0 ≤ sinB (cubic 1 4 2 - cubic 1 5 1) w := fun w => abs_nonneg _
  refine ⟨h0, h1, ?_, fun w _ _ => neg w, ⟨by omega, by omega, fun w _ _ => (neg w).trans_le (nn w)⟩,
    ⟨by omega, by omega, fun w _ _ => (neg w).le⟩,
    ⟨by omega, by omega, fun w _ _ => (neg w).le.trans (nn w)⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht0 ht1
    have e : seg (cubic 1 5 1) (cubic 1 4 2) t = cubic 1 (4 + t) (2 - t) := by
      unfold seg cubic
      have e1 : (C (4 + t) : ℝ[X]) = C t * C 5 + C (1 - t) * C 4 := by
        rw [← C_mul, ← C_mul, ← C_add]; congr 1; ring
      have e2 : (C (2 - t) : ℝ[X]) = C t * C 1 + C (1 - t) * C 2 := by
        rw [← C_mul, ← C_mul, ← C_add]; congr 1; ring
      have e3 : (C (1 - t) : ℝ[X]) = 1 - C t := by rw [C_sub, C_1]
      rw [e1, e2, e3]; ring
    rw [e]
    exact cubic_hurwitz (by norm_num) (by linarith) (by linarith) (by linarith)
  · rintro ⟨h, _⟩
    have := h 1
    simp [E3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this
    norm_num at this
  · rintro ⟨h, _⟩
    have := h 2
    simp [D3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this
    norm_num at this
  · rintro ⟨h, _⟩
    have := h 1
    simp [E3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this
    norm_num at this
  · rintro ⟨h, _⟩
    have := h 1
    simp [D3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this
    norm_num at this

end HurwitzSegments
