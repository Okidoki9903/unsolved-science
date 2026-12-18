import Mathlib

/-!
# FORM-20826: negative answer to Bouafia's open problem for negative-type metric spaces

Source: H. Ma, W. Zhang, "Negative answers to Bouafia's Open problem (arXiv:2605.03681v1, Section 4.1,
p. 18): a five-point example and an exponential-similarity extension of Huntsman (2026)", Zenodo note v2
(doi 10.5281/zenodo.24212421), Theorem 1, Proposition 2 and Corollary 3.  Bouafia's Algorithm 1
(`DiversityMaximizingMeasure`) is formalized as the inductive relation `DelOut` (deletion procedure).

Only the five-point negative-type example (Theorem 1 with Corollary 3) is formalized; the Euclidean
eight-point example (Theorem 4 of the note) is not.
-/

open Finset

namespace Form20826

/-! ### The five-point metric space `({b0,..,b4}, c * Hamming)` -/

/-- The five binary vectors `b0, ..., b4` of `{0,1}^5` (the note, Section 2). -/
def bv : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 0
  | 0, 4 => 0
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 0
  | 1, 3 => 0
  | 1, 4 => 1
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 1
  | 2, 3 => 0
  | 2, 4 => 1
  | 3, 0 => 0
  | 3, 1 => 1
  | 3, 2 => 0
  | 3, 3 => 1
  | 3, 4 => 1
  | 4, 0 => 0
  | 4, 1 => 0
  | 4, 2 => 1
  | 4, 3 => 1
  | 4, 4 => 1

/-- Hamming distance between `b i` and `b j`. -/
def Ham (i j : Fin 5) : ℕ := ∑ k : Fin 5, (if bv i k = bv j k then 0 else 1)

/-- The Hamming distance matrix (1) of the note, as an explicit table. -/
def Hm : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 0
  | 0, 1 => 3
  | 0, 2 => 2
  | 0, 3 => 3
  | 0, 4 => 3
  | 1, 0 => 3
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 1, 4 => 4
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 3
  | 2, 4 => 1
  | 3, 0 => 3
  | 3, 1 => 2
  | 3, 2 => 3
  | 3, 3 => 0
  | 3, 4 => 2
  | 4, 0 => 3
  | 4, 1 => 4
  | 4, 2 => 1
  | 4, 3 => 2
  | 4, 4 => 0

lemma Ham_eq_Hm : ∀ i j, Ham i j = Hm i j := by decide

/-- `c = log (20/19) > 0`. -/
noncomputable def c : ℝ := Real.log (20 / 19)

lemma c_pos : 0 < c := Real.log_pos (by norm_num)

/-- The metric `d (i, j) = c * Ham (i, j)`. -/
noncomputable def dd (i j : Fin 5) : ℝ := c * (Ham i j : ℝ)

/-- The similarity matrix `Z i j = exp (- d i j) = (19/20)^(Hamming)`. -/
noncomputable def Zr (i j : Fin 5) : ℝ := (19 / 20 : ℝ) ^ (Hm i j)

lemma exp_neg_dd (i j : Fin 5) : Real.exp (-(dd i j)) = Zr i j := by
  unfold dd Zr
  rw [Ham_eq_Hm i j]
  have h1 : Real.exp (c * (Hm i j : ℝ)) = (20 / 19 : ℝ) ^ (Hm i j) := by
    rw [mul_comm, Real.exp_nat_mul, c, Real.exp_log (by norm_num)]
  rw [Real.exp_neg, h1, ← inv_pow]
  norm_num

/-- `d` is a metric on the five points. -/
theorem dd_metric :
    (∀ i j, dd i j = 0 ↔ i = j) ∧ (∀ i j, dd i j = dd j i) ∧
      (∀ i j k, dd i k ≤ dd i j + dd j k) := by
  have h0 : ∀ i j : Fin 5, (Ham i j = 0 ↔ i = j) := by decide
  have hs : ∀ i j : Fin 5, Ham i j = Ham j i := by decide
  have ht : ∀ i j k : Fin 5, Ham i k ≤ Ham i j + Ham j k := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold dd
    rw [← h0 i j]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h c_pos.ne'
      · exact_mod_cast h
    · intro h
      rw [h]
      simp
  · intro i j
    unfold dd
    rw [hs i j]
  · intro i j k
    unfold dd
    have := ht i j k
    have h2 : (Ham i k : ℝ) ≤ (Ham i j : ℝ) + (Ham j k : ℝ) := by exact_mod_cast this
    nlinarith [c_pos]

lemma bv_01 : ∀ i k, bv i k = 0 ∨ bv i k = 1 := by decide

/-- `d` is of negative type: `d i j` is the squared Euclidean distance of the points `f i` of `R^5`
(i.e. `(X, sqrt d)` embeds isometrically into the Hilbert space `R^5`). -/
theorem dd_negative_type :
    ∃ f : Fin 5 → Fin 5 → ℝ, ∀ i j, dd i j = ∑ k : Fin 5, (f i k - f j k) ^ 2 := by
  refine ⟨fun i k => Real.sqrt c * (bv i k : ℝ), ?_⟩
  intro i j
  have hc : Real.sqrt c ^ 2 = c := Real.sq_sqrt c_pos.le
  have h1 : ∀ k : Fin 5, (Real.sqrt c * (bv i k : ℝ) - Real.sqrt c * (bv j k : ℝ)) ^ 2
      = c * (if bv i k = bv j k then (0 : ℝ) else 1) := by
    intro k
    have e : (Real.sqrt c * (bv i k : ℝ) - Real.sqrt c * (bv j k : ℝ)) ^ 2
        = Real.sqrt c ^ 2 * ((bv i k : ℝ) - (bv j k : ℝ)) ^ 2 := by ring
    rw [e, hc]
    rcases bv_01 i k with h | h <;> rcases bv_01 j k with h' | h' <;> simp [h, h']
  simp only [h1]
  unfold dd Ham
  rw [← mul_sum]
  congr 1
  push_cast
  rfl

/-! ### Positive definiteness of the similarity matrix -/

/-- The quadratic form `w ↦ wᵀ Z w`; also the energy `E (p) = pᵀ Z p`. -/
noncomputable def quad (w : Fin 5 → ℝ) : ℝ := ∑ i, ∑ j, w i * Zr i j * w j

lemma quad_ldl (w : Fin 5 → ℝ) : quad w =
    (w 0 + 6859/8000 * w 1 + 361/400 * w 2 + 6859/8000 * w 3 + 6859/8000 * w 4) ^ 2
    + 16954119/64000000 * (w 1 + 137180/434721 * w 2 + 274721/434721 * w 3
        + 130321/434721 * w 4) ^ 2
    + 4611373/28981400 * (w 2 + 68590/354721 * w 3 + 19/20 * w 4) ^ 2
    + 10866219/70944200 * (w 3 + 128054281/222896800 * w 4) ^ 2
    + 1674313857801/35663488000000 * (w 4) ^ 2 := by
  simp only [quad, Fin.sum_univ_five, Zr, Hm]
  ring

/-- `Z` is positive semidefinite. -/
theorem quad_nonneg (w : Fin 5 → ℝ) : 0 ≤ quad w := by
  rw [quad_ldl]
  positivity

/-- `Z` is positive definite: `wᵀ Z w > 0` for `w ≠ 0`. -/
theorem quad_pos (w : Fin 5 → ℝ) (hw : w ≠ 0) : 0 < quad w := by
  rw [quad_ldl]
  by_contra hneg
  replace hneg := not_lt.1 hneg
  have a0 := sq_nonneg (w 0 + 6859/8000 * w 1 + 361/400 * w 2 + 6859/8000 * w 3 + 6859/8000 * w 4)
  have a1 := sq_nonneg (w 1 + 137180/434721 * w 2 + 274721/434721 * w 3 + 130321/434721 * w 4)
  have a2 := sq_nonneg (w 2 + 68590/354721 * w 3 + 19/20 * w 4)
  have a3 := sq_nonneg (w 3 + 128054281/222896800 * w 4)
  have a4 := sq_nonneg (w 4)
  have e4 : w 4 ^ 2 = 0 := by nlinarith
  have e3 : (w 3 + 128054281/222896800 * w 4) ^ 2 = 0 := by nlinarith
  have e2 : (w 2 + 68590/354721 * w 3 + 19/20 * w 4) ^ 2 = 0 := by nlinarith
  have e1 : (w 1 + 137180/434721 * w 2 + 274721/434721 * w 3 + 130321/434721 * w 4) ^ 2 = 0 := by
    nlinarith
  have e0 : (w 0 + 6859/8000 * w 1 + 361/400 * w 2 + 6859/8000 * w 3 + 6859/8000 * w 4) ^ 2 = 0 := by
    nlinarith
  have f4 : w 4 = 0 := pow_eq_zero_iff (by norm_num) |>.1 e4
  have f3 := pow_eq_zero_iff (by norm_num) |>.1 e3
  have f2 := pow_eq_zero_iff (by norm_num) |>.1 e2
  have f1 := pow_eq_zero_iff (by norm_num) |>.1 e1
  have f0 := pow_eq_zero_iff (by norm_num) |>.1 e0
  apply hw
  funext i
  fin_cases i
  · show w 0 = 0
    linarith
  · show w 1 = 0
    linarith
  · show w 2 = 0
    linarith
  · show w 3 = 0
    linarith
  · exact f4

/-- Every nonempty principal submatrix `Z_A` is positive definite (restrict `w` to vectors supported
on `A`). -/
theorem principal_submatrix_posdef (A : Finset (Fin 5)) (w : Fin 5 → ℝ) (hsupp : ∀ i, i ∉ A → w i = 0)
    (hw : w ≠ 0) : 0 < ∑ i ∈ A, ∑ j ∈ A, w i * Zr i j * w j := by
  have h : ∑ i ∈ A, ∑ j ∈ A, w i * Zr i j * w j = quad w := by
    unfold quad
    have h1 : ∀ i, ∑ j ∈ A, w i * Zr i j * w j = ∑ j, w i * Zr i j * w j := by
      intro i
      apply Finset.sum_subset (Finset.subset_univ A)
      intro j _ hj
      rw [hsupp j hj]
      ring
    have h2 : ∑ i ∈ A, ∑ j, w i * Zr i j * w j = ∑ i, ∑ j, w i * Zr i j * w j := by
      apply Finset.sum_subset (Finset.subset_univ A)
      intro i _ hi
      simp [hsupp i hi]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), h2]
  rw [h]
  exact quad_pos w hw

lemma forall5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-! ### Bouafia's Algorithm 1 (deletion procedure) -/

/-- `w` solves `Z_A w = 1_A`, extended by zero outside `A`. -/
def Solves (A : Finset (Fin 5)) (w : Fin 5 → ℝ) : Prop :=
  (∀ i, i ∉ A → w i = 0) ∧ ∀ i ∈ A, ∑ j, Zr i j * w j = 1

/-- Output relation of `DiversityMaximizingMeasure`: starting from the set `A`, solve `Z_A w = 1_A`;
if `w ≥ 0` stop and return `w / ∑ w`, else restrict to `{i | w i > 0}` and repeat. (The printed
stopping line `until w ≱ 0` of Algorithm 1 is read as `w ≥ 0`, as in the proof of Bouafia's Theorem 4.) -/
inductive DelOut : Finset (Fin 5) → (Fin 5 → ℝ) → Prop
  | stop {A : Finset (Fin 5)} {w : Fin 5 → ℝ} (hs : Solves A w) (hnn : ∀ i, 0 ≤ w i) :
      DelOut A (fun i => w i / ∑ j, w j)
  | step {A : Finset (Fin 5)} {w p : Fin 5 → ℝ} (hs : Solves A w) (hneg : ∃ i, w i < 0)
      (h : DelOut (univ.filter fun i => 0 < w i) p) : DelOut A p

/-- The solution of `Z_A w = 1_A` is unique (positive definiteness), so the procedure is deterministic. -/
theorem solves_unique {A : Finset (Fin 5)} {w w' : Fin 5 → ℝ} (h : Solves A w) (h' : Solves A w') :
    w = w' := by
  by_contra hne
  have hv : (fun i => w i - w' i) ≠ 0 := by
    intro hv
    apply hne
    funext i
    have := congrFun hv i
    simp only [Pi.zero_apply] at this
    linarith
  have hpos := quad_pos (fun i => w i - w' i) hv
  have hzero : quad (fun i => w i - w' i) = 0 := by
    unfold quad
    have hrow : ∀ i, ∑ j, (fun i => w i - w' i) i * Zr i j * (fun i => w i - w' i) j = 0 := by
      intro i
      by_cases hi : i ∈ A
      · have e1 := h.2 i hi
        have e2 := h'.2 i hi
        have : ∑ j, (fun i => w i - w' i) i * Zr i j * (fun i => w i - w' i) j
            = (w i - w' i) * (∑ j, Zr i j * w j - ∑ j, Zr i j * w' j) := by
          simp only [mul_sum, ← sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [this, e1, e2]
        ring
      · have e1 := h.1 i hi
        have e2 := h'.1 i hi
        simp [e1, e2]
    exact Finset.sum_eq_zero (fun i _ => hrow i)
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

/-! ### Explicit data of the example (note, Theorem 1) -/

/-- First solve: `w(0)` (equation (5) of the note), signs `(+, +, -, -, +)`. -/
noncomputable def w0 : Fin 5 → ℝ
  | 0 => 188194292000 / 558104619267
  | 1 => 254397360000 / 558104619267
  | 2 => -101751788000 / 558104619267
  | 3 => -21051416000 / 558104619267
  | 4 => 305206400000 / 558104619267

/-- Second solve: `w(1)` (equation (6)), supported on `{0,1,4}`. -/
noncomputable def w1 : Fin 5 → ℝ
  | 0 => 3192200 / 11018319
  | 1 => 4564000 / 11018319
  | 2 => 0
  | 3 => 0
  | 4 => 4564000 / 11018319

/-- The returned probability vector `p`, equation (2): `(15961, 22820, 0, 0, 22820)/61601`. -/
noncomputable def p0 : Fin 5 → ℝ
  | 0 => 15961 / 61601
  | 1 => 22820 / 61601
  | 2 => 0
  | 3 => 0
  | 4 => 22820 / 61601

/-- The retained set after the first solve. -/
def A1 : Finset (Fin 5) := {0, 1, 4}

lemma w0_solves : Solves Finset.univ w0 := by
  refine ⟨fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩
  intro i _
  revert i
  apply forall5 <;> simp only [Fin.sum_univ_five, Zr, Hm, w0] <;> norm_num

lemma w0_neg : ∃ i, w0 i < 0 := ⟨2, by norm_num [w0]⟩

lemma filter_w0 : (univ.filter fun i => 0 < w0 i) = A1 := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, A1, Finset.mem_insert,
    Finset.mem_singleton]
  revert i
  apply forall5
  all_goals norm_num [w0]
  all_goals decide

lemma w1_solves : Solves A1 w1 := by
  constructor
  · apply forall5
    · intro h; exact absurd (by simp [A1]) h
    · intro h; exact absurd (by simp [A1]) h
    · intro _; rfl
    · intro _; rfl
    · intro h; exact absurd (by simp [A1]) h
  · intro i
    revert i
    apply forall5
    · intro _
      simp only [Fin.sum_univ_five, Zr, Hm, w1]
      norm_num
    · intro _
      simp only [Fin.sum_univ_five, Zr, Hm, w1]
      norm_num
    · intro hi
      exfalso
      simp [A1] at hi
    · intro hi
      exfalso
      simp [A1] at hi
    · intro _
      simp only [Fin.sum_univ_five, Zr, Hm, w1]
      norm_num

lemma w1_nonneg : ∀ i, 0 ≤ w1 i := by
  apply forall5 <;> norm_num [w1]

lemma w1_normalize : (fun i => w1 i / ∑ j, w1 j) = p0 := by
  funext i
  revert i
  apply forall5 <;> simp only [Fin.sum_univ_five, w1, p0] <;> norm_num

/-- The deletion procedure started at `X` returns exactly `p0` (and nothing else), after two solves. -/
theorem deletion_output (p : Fin 5 → ℝ) : DelOut Finset.univ p ↔ p = p0 := by
  constructor
  · intro h
    cases h with
    | stop hs hnn =>
      have := solves_unique hs w0_solves
      subst this
      obtain ⟨i, hi⟩ := w0_neg
      exact absurd (hnn i) (not_le.2 hi)
    | step hs hneg h' =>
      have hw := solves_unique hs w0_solves
      subst hw
      rw [filter_w0] at h'
      cases h' with
      | stop hs' hnn' =>
        have := solves_unique hs' w1_solves
        subst this
        exact w1_normalize
      | step hs' hneg' h'' =>
        have := solves_unique hs' w1_solves
        subst this
        obtain ⟨i, hi⟩ := hneg'
        exact absurd (w1_nonneg i) (not_le.2 hi)
  · intro h
    subst h
    refine DelOut.step w0_solves w0_neg ?_
    rw [filter_w0]
    rw [← w1_normalize]
    exact DelOut.stop w1_solves w1_nonneg

/-! ### The returned measure is not diversity-maximizing -/

/-- Probability vectors. -/
def Simplex (p : Fin 5 → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- `p` minimizes the energy `E (p) = pᵀ Z p` on the simplex (diversity-maximizing). -/
def IsDivMax (p : Fin 5 → ℝ) : Prop := Simplex p ∧ ∀ r, Simplex r → quad p ≤ quad r

/-- The competitor `p' = (999/1000) p + (1/1000) e_3` of the note, equation (3). -/
noncomputable def pp : Fin 5 → ℝ
  | 0 => 999 / 1000 * p0 0
  | 1 => 999 / 1000 * p0 1
  | 2 => 999 / 1000 * p0 2
  | 3 => 999 / 1000 * p0 3 + 1 / 1000
  | 4 => 999 / 1000 * p0 4

lemma simplex_p0 : Simplex p0 := by
  refine ⟨?_, ?_⟩
  · apply forall5 <;> norm_num [p0]
  · simp only [Fin.sum_univ_five, p0]
    norm_num

lemma simplex_pp : Simplex pp := by
  refine ⟨?_, ?_⟩
  · apply forall5 <;> norm_num [pp, p0]
  · simp only [Fin.sum_univ_five, pp, p0]
    norm_num

/-- Equation (4): `E (p) - E (p') = 1707687919 / 246404000000000 > 0`. -/
theorem energy_gap : quad p0 - quad pp = 1707687919 / 246404000000000 := by
  simp only [quad, Fin.sum_univ_five, Zr, Hm, pp, p0]
  norm_num

/-- The output `p0` of the deletion procedure is not diversity-maximizing. -/
theorem p0_not_divmax : ¬ IsDivMax p0 := by
  intro h
  have h1 := h.2 pp simplex_pp
  have h2 := energy_gap
  linarith

/-- **Negative answer to the second question of Bouafia's open problem.** The five-point space
`({b0,..,b4}, c * Hamming)` is a finite metric space of negative type, all its similarity submatrices
`Z_A` are positive definite (so every solve is unique), and the deletion procedure
`DiversityMaximizingMeasure` returns the unique vector `p0`, which is not diversity-maximizing. Hence
the algorithm does not compute the maximizing-diversity measure of all finite negative-type spaces. -/
theorem bouafia_negative_type_answer :
    ((∀ i j, dd i j = 0 ↔ i = j) ∧ (∀ i j, dd i j = dd j i) ∧
        (∀ i j k, dd i k ≤ dd i j + dd j k)) ∧
      (∃ f : Fin 5 → Fin 5 → ℝ, ∀ i j, dd i j = ∑ k : Fin 5, (f i k - f j k) ^ 2) ∧
      (∀ w : Fin 5 → ℝ, w ≠ 0 → 0 < quad w) ∧
      DelOut Finset.univ p0 ∧ (∀ p, DelOut Finset.univ p → p = p0) ∧ ¬ IsDivMax p0 :=
  ⟨dd_metric, dd_negative_type, quad_pos, (deletion_output p0).2 rfl,
    fun p hp => (deletion_output p).1 hp, p0_not_divmax⟩

/-- Checked instances: the similarity entries are the exact rationals of the note, e.g.
`Z 0 1 = exp (-d 0 1) = (19/20)^3` and `Z i i = 1`. -/
example : Real.exp (-(dd 0 1)) = (19 / 20 : ℝ) ^ 3 := by
  rw [exp_neg_dd]
  simp only [Zr, Hm]

example : ∀ i, Zr i i = 1 := by
  apply forall5 <;> simp only [Zr, Hm] <;> norm_num

/-! ### Corollary 3: the unique diversity-maximizing measure -/

/-- `p* = (333299, 456400, 0, 44499, 456400) / 1290598`. -/
noncomputable def pstar : Fin 5 → ℝ
  | 0 => 333299 / 1290598
  | 1 => 456400 / 1290598
  | 2 => 0
  | 3 => 44499 / 1290598
  | 4 => 456400 / 1290598

lemma simplex_pstar : Simplex pstar := by
  refine ⟨?_, ?_⟩
  · apply forall5 <;> norm_num [pstar]
  · simp only [Fin.sum_univ_five, pstar]
    norm_num

lemma quad_expand (p r : Fin 5 → ℝ) :
    quad r = quad p + 2 * ∑ i, (r i - p i) * ∑ j, Zr i j * p j + quad (fun i => r i - p i) := by
  simp only [quad, Fin.sum_univ_five, Zr, Hm]
  ring

/-- `Z p*` equals `E (p*)` except at index 2 where it is larger by `3910959 / 516239200`. -/
noncomputable def Zps : Fin 5 → ℝ
  | 0 => 9232505841 / 10324784000
  | 1 => 9232505841 / 10324784000
  | 2 => 9232505841 / 10324784000 + 3910959 / 516239200
  | 3 => 9232505841 / 10324784000
  | 4 => 9232505841 / 10324784000

lemma Zp_star : ∀ i, ∑ j, Zr i j * pstar j = Zps i := by
  apply forall5 <;> simp only [Fin.sum_univ_five, Zr, Hm, pstar, Zps] <;> norm_num

lemma quad_pstar : quad pstar = 9232505841 / 10324784000 := by
  simp only [quad, Fin.sum_univ_five, Zr, Hm, pstar]
  norm_num

/-- Corollary 3: `p*` is the unique diversity-maximizing probability, `E (p*) = 9232505841/10324784000`,
and index 3 (whose weight in the first solve is negative) has strictly positive mass in it. -/
theorem corollary3 :
    IsDivMax pstar ∧ (∀ r, Simplex r → quad r = quad pstar → r = pstar) ∧
      quad pstar = 9232505841 / 10324784000 ∧ 0 < pstar 3 ∧ w0 3 < 0 := by
  have hE := quad_pstar
  have key : ∀ r, Simplex r → quad pstar + quad (fun i => r i - pstar i) ≤ quad r := by
    intro r hr
    have e := quad_expand pstar r
    have hsum : ∑ i, (r i - pstar i) * ∑ j, Zr i j * pstar j
        = 3910959 / 516239200 * r 2 := by
      have h1 : ∀ i, (r i - pstar i) * ∑ j, Zr i j * pstar j = (r i - pstar i) * Zps i := by
        intro i
        rw [Zp_star i]
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      have hr5 := hr.2
      simp only [Fin.sum_univ_five] at hr5
      simp only [Fin.sum_univ_five, Zps, pstar]
      linarith
    have hr2 : 0 ≤ r 2 := hr.1 2
    have : 0 ≤ 3910959 / 516239200 * r 2 := by positivity
    rw [hsum] at e
    linarith
  refine ⟨⟨simplex_pstar, ?_⟩, ?_, hE, ?_, ?_⟩
  · intro r hr
    have h1 := key r hr
    have h2 := quad_nonneg (fun i => r i - pstar i)
    linarith
  · intro r hr heq
    have h1 := key r hr
    by_contra hne
    have hv : (fun i => r i - pstar i) ≠ 0 := by
      intro hv
      apply hne
      funext i
      have := congrFun hv i
      simp only [Pi.zero_apply] at this
      linarith
    have := quad_pos _ hv
    linarith
  · norm_num [pstar]
  · norm_num [w0]

end Form20826
