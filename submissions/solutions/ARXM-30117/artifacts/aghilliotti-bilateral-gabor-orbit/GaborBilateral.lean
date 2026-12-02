import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic

namespace GaborBilateral

abbrev Grid := ℤ × ℤ

def det (u v : Grid) : ℤ := u.1 * v.2 - u.2 * v.1

theorem det_add_right (u v w : Grid) : det u (v + w) = det u v + det u w := by
  simp only [det, Prod.fst_add, Prod.snd_add]
  ring

theorem det_sub_right (u v w : Grid) : det u (v - w) = det u v - det u w := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]
  ring

theorem det_zsmul_right (u v : Grid) (m : ℤ) : det u (m • v) = m * det u v := by
  change u.1 * (m • v.2) - u.2 * (m • v.1) = m * (u.1 * v.2 - u.2 * v.1)
  simp only [zsmul_eq_mul, Int.cast_id]
  ring

theorem det_swap (u v : Grid) : det u v = -det v u := by
  dsimp [det]
  ring

@[simp] theorem det_same (u : Grid) : det u u = 0 := by simp [det, mul_comm]

/-- Translation invariance of both lattice addresses and consecutive enumeration labels. -/
def ShiftInvariant (W : Grid → ℝ) (e : ℤ ≃ Grid) : Prop :=
  ∀ n m : ℤ, W (e (n + 1) - e (m + 1)) = W (e n - e m)

theorem same_offset {W : Grid → ℝ} {e : ℤ ≃ Grid} (h : ShiftInvariant W e)
    (n m : ℤ) : W (e n - e m) = W (e (n - m) - e 0) := by
  let F : ℤ → ℝ := fun j ↦ W (e (n - m + j) - e j)
  have hF : Function.Periodic F 1 := by
    intro j
    dsimp [F]
    simpa only [← add_assoc] using h (n - m + j) j
  have hh := hF.int_mul_eq m
  simpa [F, sub_add_cancel] using hh

/-- The rank-two obstruction: threshold edges in the grid cannot have two independent
displacements and also have finitely many allowed differences in a consecutive enumeration. -/
theorem no_rank_two {W : Grid → ℝ} {e : ℤ ≃ Grid}
    (h : ShiftInvariant W e)
    (hfinite : ∀ c > 0, {u : Grid | c ≤ W u}.Finite)
    {a b : Grid} (ha : 0 < W a) (hb : 0 < W b) :
    det a b = 0 := by
  by_contra hdet
  let c := min (W a) (W b)
  let D : Set ℤ := {d | c ≤ W (e d - e 0)}
  have hinj : Function.Injective (fun d : ℤ ↦ e d - e 0) :=
    fun p q hq ↦ e.injective (sub_left_injective hq)
  have hfD : D.Finite := (hfinite c (lt_min ha hb)).preimage hinj.injOn
  obtain ⟨J, hJ⟩ := (hfD.image (fun d : ℤ ↦ |d|)).bddAbove
  let M := max 0 J
  have hM : 0 ≤ M := le_max_left _ _
  have hstep (u v : Grid) (hv : c ≤ W v) : |e.symm (u + v) - e.symm u| ≤ M := by
    have hmem : e.symm (u + v) - e.symm u ∈ D := by
      change c ≤ W (e (e.symm (u+v) - e.symm u) - e 0)
      rw [← same_offset h, Equiv.apply_symm_apply, Equiv.apply_symm_apply, add_sub_cancel_left]
      exact hv
    exact (hJ ⟨_, hmem, rfl⟩).trans (le_max_right _ _)
  have iter (v : Grid) (hv : c ≤ W v) (u : Grid) (i : ℕ) :
      |e.symm (u + (i : ℤ) • v) - e.symm u| ≤ (i : ℤ) * M := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hnext := hstep (u + (i : ℤ) • v) v hv
      have heq : u + ((i + 1 : ℕ) : ℤ) • v = (u + (i : ℤ) • v) + v := by
        simp only [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, add_assoc]
      rw [heq]
      have ht := abs_add_le (e.symm ((u + (i : ℤ) • v) + v) - e.symm (u + (i : ℤ) • v))
        (e.symm (u + (i : ℤ) • v) - e.symm u)
      rw [sub_add_sub_cancel] at ht
      push_cast
      linarith
  let N := 4 * M.toNat + 1
  let origin := e.symm 0
  let low := origin - 2 * (N : ℤ) * M
  let high := origin + 2 * (N : ℤ) * M
  have hmN : (N : ℤ) = 4 * M + 1 := by
    dsimp [N]
    rw [Int.toNat_of_nonneg hM]
  let label : Fin (N+1) × Fin (N+1) → ↥(Finset.Icc low high) := fun ij ↦
    ⟨e.symm ((ij.1.val : ℤ) • a + (ij.2.val : ℤ) • b), by
      have h₁ := iter a (min_le_left _ _) 0 ij.1.val
      rw [zero_add] at h₁
      have h₂ := iter b (min_le_right _ _) ((ij.1.val : ℤ) • a) ij.2.val
      have h₃ := abs_add_le
        (e.symm ((ij.1.val : ℤ) • a + (ij.2.val : ℤ) • b) - e.symm ((ij.1.val : ℤ) • a))
        (e.symm ((ij.1.val : ℤ) • a) - e.symm 0)
      rw [sub_add_sub_cancel] at h₃
      have hi : (ij.1.val : ℤ) ≤ (N : ℤ) := by exact_mod_cast (Nat.le_of_lt_succ ij.1.isLt)
      have hj : (ij.2.val : ℤ) ≤ (N : ℤ) := by exact_mod_cast (Nat.le_of_lt_succ ij.2.isLt)
      rw [Finset.mem_Icc]
      have hs := abs_le.mp (h₃.trans (add_le_add h₂ h₁))
      have hi' := mul_le_mul_of_nonneg_right hi hM
      have hj' := mul_le_mul_of_nonneg_right hj hM
      dsimp [low, high, origin]
      constructor <;> linarith⟩
  have hlabel : Function.Injective label := by
    intro ij kl hEq
    have haEq := e.symm.injective (congrArg Subtype.val hEq)
    have hi := congrArg (det b) haEq
    have hj := congrArg (det a) haEq
    have hdet' : det b a ≠ 0 := by rw [det_swap b a]; exact neg_ne_zero.mpr hdet
    simp only [det_add_right, det_zsmul_right, det_same, mul_zero, add_zero] at hi
    simp only [det_add_right, det_zsmul_right, det_same, mul_zero, zero_add] at hj
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · exact_mod_cast (mul_right_cancel₀ hdet' hi)
    · exact_mod_cast (mul_right_cancel₀ hdet hj)
  have card_le := Fintype.card_le_of_injective label hlabel
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at card_le
  have hi : low ≤ high + 1 := by
    dsimp [low, high]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ N from Int.natCast_nonneg N) hM]
  have hcast : ((N+1 : ℕ) : ℤ) * ((N+1 : ℕ) : ℤ) ≤ ((Finset.Icc low high).card : ℤ) := by
    exact_mod_cast card_le
  rw [Int.card_Icc_of_le low high hi] at hcast
  push_cast at hcast
  dsimp only [low, high] at hcast
  rw [hmN] at hcast
  nlinarith [sq_nonneg M]

theorem periodic_bddAbove (f : ℤ → ℤ) {d : ℤ} (hd : d ≠ 0)
    (h : Function.Periodic f d) : BddAbove (Set.range f) := by
  let D := |d|
  have hD : 0 < D := abs_pos.mpr hd
  have hp : Function.Periodic f D := by
    by_cases ht : 0 ≤ d
    · simpa [D, abs_of_nonneg ht] using h
    · simpa [D, abs_of_neg (lt_of_not_ge ht)] using h.neg
  have hfin : (Set.Icc (0 : ℤ) (D-1)).Finite := Set.finite_Icc ..
  obtain ⟨r, hr⟩ := (hfin.image f).bddAbove
  refine ⟨r, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hmod := hp.int_mul (m / D) (m % D)
  change f (m % D + (m / D) * D) = f (m % D) at hmod
  rw [Int.emod_add_ediv_mul] at hmod
  rw [hmod]
  refine hr ⟨m % D, ?_, rfl⟩
  exact ⟨Int.emod_nonneg _ (ne_of_gt hD), by have hh := Int.emod_lt_of_pos m hD; omega⟩

/-- Every positive off-diagonal correlation is incompatible with the two simultaneous
translation symmetries. -/
theorem lattice_gram_obstruction (W : Grid → ℝ) (e : ℤ ≃ Grid)
    (h : ShiftInvariant W e) (hfinite : ∀ c > 0, {u : Grid | c ≤ W u}.Finite)
    (a : Grid) (ha : a ≠ 0) (hpos : 0 < W a) : False := by
  let d := e.symm (a + e 0)
  have hdisp : e d - e 0 = a := by simp [d]
  have hd : d ≠ 0 := by
    intro he
    rw [he, sub_self] at hdisp
    exact ha hdisp.symm
  let f : ℤ → ℤ := fun j ↦ det a (e j)
  have hper : Function.Periodic f d := by
    intro j
    have hw := same_offset h (j + d) j
    have hdj : j + d - j = d := by omega
    rw [hdj, hdisp] at hw
    have hh := no_rank_two h hfinite hpos (hw ▸ hpos)
    rw [det_sub_right, sub_eq_zero] at hh
    exact hh
  obtain ⟨upper, hupper⟩ := periodic_bddAbove f hd hper
  have hnot : ¬∀ v : Grid, det a v ≤ upper := by
    intro hv
    have hnonzero : ∃ b : Grid, det a b ≠ 0 := by
      obtain ⟨p, q⟩ := a
      by_cases hp : p = 0
      · exact ⟨(1,0), by simp [det, hp]; intro hq; exact ha (by simp [hp,hq])⟩
      · exact ⟨(0,1), by simp [det, hp]⟩
    obtain ⟨b, hb⟩ := hnonzero
    let s := det a b
    have hs : s ≠ 0 := hb
    specialize hv (((|upper| + 1) * s) • b)
    rw [det_zsmul_right] at hv
    change (|upper|+1) * s * s ≤ upper at hv
    have hsq : 1 ≤ s*s := by
      have hpos' : 0 < s*s := mul_self_pos.mpr hs
      omega
    have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ |upper|+1 by positivity)
    rw [mul_one] at hm
    have hu := le_abs_self upper
    nlinarith
  apply hnot
  intro v
  exact hupper ⟨e.symm v, by simp [f]⟩

#print axioms lattice_gram_obstruction


noncomputable section Frame

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

universe u ι
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type ι}

abbrev L2 (I : Type ι) := lp (fun _ : I ↦ ℂ) 2

/-- The usual upper and strictly positive lower frame inequalities, with explicit summability. -/
structure FrameData (f : I → H) where
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  squareSummable : ∀ x : H, Summable (fun i ↦ ‖inner ℂ (f i) x‖ ^ 2)
  bound : ∀ x : H, lower * ‖x‖ ^ 2 ≤ ∑' i, ‖inner ℂ (f i) x‖ ^ 2
  upperBound : ∀ x : H, (∑' i, ‖inner ℂ (f i) x‖ ^ 2) ≤ upper * ‖x‖ ^ 2

theorem l2_norm_sq (y : L2 I) : ‖y‖ ^ 2 = ∑' i, ‖y i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) y

noncomputable def analysisLinear {f : I → H} (h : FrameData f) : H →ₗ[ℂ] L2 I where
  toFun x := ⟨fun z ↦ inner ℂ (f z) x, memℓp_gen (by simpa using h.squareSummable x)⟩
  map_add' x y := lp.ext (funext fun z ↦ by
    change inner ℂ (f z) (x+y) = inner ℂ (f z) x + inner ℂ (f z) y
    exact inner_add_right ..)
  map_smul' a x := lp.ext (funext fun z ↦ by
    change inner ℂ (f z) (a • x) = a * inner ℂ (f z) x
    exact inner_smul_right ..)

noncomputable def analysis {f : I → H} (h : FrameData f) : H →L[ℂ] L2 I :=
  (analysisLinear h).mkContinuous (Real.sqrt (max 0 h.upper)) (by
    intro x
    have hB : 0 ≤ max 0 h.upper := le_max_left _ _
    have hs : ‖analysisLinear h x‖ ^ 2 ≤
        (Real.sqrt (max 0 h.upper) * ‖x‖) ^ 2 := by
      rw [l2_norm_sq, mul_pow, Real.sq_sqrt hB]
      exact (h.upperBound x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    exact le_of_sq_le_sq hs (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

theorem analysis_apply {f : I → H} (h : FrameData f) (x : H) (i : I) :
    analysis h x i = inner ℂ (f i) x := rfl

theorem analysis_anti {f : I → H} (h : FrameData f) :
    AntilipschitzWith ⟨(Real.sqrt h.lower)⁻¹, by positivity⟩ (analysis h) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simp only [dist_eq_norm, ← map_sub]
  change ‖x-y‖ ≤ (Real.sqrt h.lower)⁻¹ * ‖analysis h (x-y)‖
  rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.mpr h.lower_pos)]
  apply le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt h.lower_pos.le, l2_norm_sq, mul_comm]
  exact h.bound (x-y)

theorem analysis_inj {f : I → H} (h : FrameData f) : Function.Injective (analysis h) :=
  (analysis_anti h).injective

theorem analysis_closed {f : I → H} (h : FrameData f) :
    IsClosed (Set.range (analysis h)) :=
  (analysis_anti h).isClosed_range (analysis h).uniformContinuous

abbrev AnalysisRange {f : I → H} (h : FrameData f) := (analysis h).range

noncomputable def analysisEquiv {f : I → H} (h : FrameData f) : H ≃L[ℂ] AnalysisRange h :=
  (analysis h).equivRange (analysis_inj h) (analysis_closed h)

instance analysisRangeComplete {f : I → H} (h : FrameData f) :
    CompleteSpace (AnalysisRange h) := (analysis_closed h).completeSpace_coe

noncomputable def tight {f : I → H} (h : FrameData f) (i : I) : AnalysisRange h := by
  classical
  exact (analysis h).range.orthogonalProjectionOnto (lp.single 2 i (1 : ℂ))

theorem tight_inner {f : I → H} (h : FrameData f) (i : I) (y : AnalysisRange h) :
    inner ℂ (tight h i) y = y.val i := by
  classical
  rw [tight, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, lp.inner_single_left]
  simp

theorem tight_nonzero {f : I → H} (h : FrameData f) (i : I) (hi : f i ≠ 0) :
    tight h i ≠ 0 := by
  intro hz
  have hinner := tight_inner h i (analysisEquiv h (f i))
  rw [hz, inner_zero_left] at hinner
  exact hi (inner_self_eq_zero.mp hinner.symm)

/-- Conjugate an adjoint to the closed analysis range. -/
noncomputable def transferred {f : I → H} (h : FrameData f) (T : H →L[ℂ] H) :
    AnalysisRange h →L[ℂ] AnalysisRange h :=
  (analysisEquiv h).toContinuousLinearMap.comp
    (T.adjoint.comp (analysisEquiv h).symm.toContinuousLinearMap)

theorem transferred_coord {f : I → H} (h : FrameData f) (T : H →L[ℂ] H)
    (i : I) (y : AnalysisRange h) :
    (transferred h T y).val i = inner ℂ (T (f i)) ((analysisEquiv h).symm y) := by
  change inner ℂ (f i) (T.adjoint ((analysisEquiv h).symm y)) = _
  exact T.adjoint_inner_right ..

theorem transferred_phase_isometry {f : I → H} (h : FrameData f) (T : H →L[ℂ] H)
    (p : I ≃ I) (c : I → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (hphase : ∀ i, T (f i) = c i • f (p i)) :
    ∀ y, ‖transferred h T y‖ = ‖y‖ := by
  intro y
  have hz : ∀ i, (transferred h T y).val i = star (c i) * y.val (p i) := by
    intro i
    rw [transferred_coord, hphase, inner_smul_left]
    have hy := congrArg (fun s : AnalysisRange h ↦ s.val (p i))
      ((analysisEquiv h).apply_symm_apply y)
    exact congrArg (fun z : ℂ ↦ star (c i) * z) hy
  have hs : ‖transferred h T y‖ ^ 2 = ‖y‖ ^ 2 := by
    change ‖(transferred h T y).val‖ ^ 2 = ‖y.val‖ ^ 2
    rw [l2_norm_sq, l2_norm_sq]
    simp_rw [hz, norm_mul, norm_star, hc, one_mul]
    exact p.tsum_eq (fun i ↦ ‖y.val i‖ ^ 2)
  exact le_antisymm (le_of_sq_le_sq hs.le (norm_nonneg _))
    (le_of_sq_le_sq hs.ge (norm_nonneg _))

theorem transferred_adjoint_tight {f : I → H} (h : FrameData f) (T : H →L[ℂ] H)
    (p : I ≃ I) (c : I → ℂ) (hphase : ∀ i, T (f i) = c i • f (p i))
    (i : I) : (transferred h T).adjoint (tight h i) = c i • tight h (p i) := by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, tight_inner, transferred_coord, hphase]
  have hs := inner_smul_left (𝕜 := ℂ) (tight h (p i)) y (c i)
  rw [tight_inner h (p i) y] at hs
  rw [hs, inner_smul_left]
  have hy := congrArg (fun s : AnalysisRange h ↦ s.val (p i))
      ((analysisEquiv h).apply_symm_apply y)
  exact congrArg (fun z : ℂ ↦ star (c i) * z) hy

/-- An isometry behaves as a unitary on any adjoint input of preserved norm. -/
theorem isometry_adjoint_cancel_at (V : H →L[ℂ] H)
    (hV : ∀ y, ‖V y‖ = ‖y‖) {x y : H} (h : V.adjoint x = y)
    (hn : ‖x‖ = ‖y‖) : V y = x := by
  have hp : V.adjoint (V y) = y := by
    exact congrArg (fun f : H →L[ℂ] H ↦ f y) ((V.norm_map_iff_adjoint_comp_self).mp hV)
  have hortho : inner ℂ (V y) (x - V y) = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, map_sub, h, hp, sub_self, inner_zero_right]
  have hs : ‖x‖ ^ 2 = ‖V y‖ ^ 2 + ‖x - V y‖ ^ 2 := by
    simpa [add_comm, pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (𝕜 := ℂ) (x := V y) (y := x - V y) hortho)
  rw [hV, hn] at hs
  have hz : ‖x - V y‖ = 0 := by nlinarith [sq_nonneg ‖x-V y‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem phase_gram {f : I → H} (h : FrameData f) (T : H →L[ℂ] H)
    (p : I ≃ I) (c : I → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (hphase : ∀ i, T (f i) = c i • f (p i))
    (hsurj : Function.Surjective (transferred h T)) (i j : I) :
    ‖inner ℂ (tight h (p i)) (tight h (p j))‖ =
      ‖inner ℂ (tight h i) (tight h j)‖ := by
  let V := transferred h T
  have hV : ∀ y, ‖V y‖ = ‖y‖ := transferred_phase_isometry h T p c hc hphase
  have he (k : I) : V (c k • tight h (p k)) = tight h k := by
    obtain ⟨y, hy⟩ := hsurj (tight h k)
    have hV' : V.adjoint (V y) = y := by
      exact congrArg (fun f : AnalysisRange h →L[ℂ] AnalysisRange h ↦ f y)
        ((V.norm_map_iff_adjoint_comp_self).mp hV)
    rw [hy, transferred_adjoint_tight h T p c hphase] at hV'
    rwa [hV']
  have hg := (V.inner_map_map_iff_adjoint_comp_self.mpr
    (V.norm_map_iff_adjoint_comp_self.mp hV)) (c i • tight h (p i)) (c j • tight h (p j))
  rw [he i, he j] at hg
  have hh := congrArg (fun z : ℂ ↦ ‖z‖) hg
  change _ = ‖inner ℂ (c i • tight h (p i)) (c j • tight h (p j))‖ at hh
  have hnorm (x y : AnalysisRange h) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      ‖inner ℂ (a • x) (b • y)‖ = ‖inner ℂ x y‖ := by
    have hl := inner_smul_left (𝕜 := ℂ) x (b • y) a
    have hr := inner_smul_right (𝕜 := ℂ) x y b
    rw [hl, hr]
    simp [ha, hb]
  exact (hnorm _ _ _ _ (hc i) (hc j)).symm.trans hh.symm


/-- A Parseval analysis range with pairwise orthogonal nonzero projected coordinates is full. -/
theorem analysis_surj_of_tight_orthogonal {f : I → H} (h : FrameData f)
    (hneq : ∀ i, f i ≠ 0)
    (hortho : ∀ i j, i ≠ j → inner ℂ (tight h i) (tight h j) = 0) :
    Function.Surjective (analysis h) := by
  classical
  let K := (analysis h).range
  have hsingle (i : I) : lp.single 2 i (1 : ℂ) ∈ K := by
    let v := inner ℂ (tight h i) (tight h i)
    have hv : v ≠ 0 := fun hv ↦ tight_nonzero h i (hneq i) (inner_self_eq_zero.mp hv)
    have heq : (tight h i).val = lp.single 2 i v := by
      apply lp.ext
      funext j
      rw [← tight_inner h j (tight h i), lp.single_apply]
      by_cases hj : j = i
      · subst j; simp [v]
      · simp [hj, hortho j i hj]
    have hmem := K.smul_mem v⁻¹ (tight h i).property
    rw [heq, ← lp.single_smul, smul_eq_mul, inv_mul_cancel₀ hv] at hmem
    exact hmem
  have hP : K.starProjection = ContinuousLinearMap.id ℂ (L2 I) := by
    apply lp.ext_continuousLinearMap (by norm_num)
    intro i
    apply ContinuousLinearMap.ext
    intro a
    change K.starProjection (lp.single 2 i a) = lp.single 2 i a
    have hm := K.smul_mem a (hsingle i)
    rw [← lp.single_smul, smul_eq_mul, mul_one] at hm
    exact K.starProjection_mem_subspace_eq_self ⟨_, hm⟩
  intro x
  have hh := K.starProjection_apply_mem x
  rwa [hP] at hh

def translate (s : Grid) : Grid ≃ Grid where
  toFun x := x + s
  invFun x := x - s
  left_inv _ := add_sub_cancel_right ..
  right_inv _ := sub_add_cancel ..

/-- Abstract time-frequency covariance, with a projective phase of modulus one.
For ordinary rectangular Gabor frames this follows from the multiplication rule for
modulations and translations. -/
def LatticeCovariant (f : Grid → H) : Prop :=
  ∀ s : Grid, ∃ (U : H ≃ₗᵢ[ℂ] H) (c : Grid → ℂ),
    (∀ i, ‖c i‖ = 1) ∧ ∀ i, U (f i) = c i • f (i+s)

theorem phase_gram_lattice {f : Grid → H} (h : FrameData f)
    (hcov : LatticeCovariant f) (s i j : Grid) :
    ‖inner ℂ (tight h (i+s)) (tight h (j+s))‖ =
      ‖inner ℂ (tight h i) (tight h j)‖ := by
  obtain ⟨U, c, hc, hU⟩ := hcov s
  let T : H →L[ℂ] H := U.toLinearIsometry.toContinuousLinearMap
  have hsurj : Function.Surjective (transferred h T) := by
    intro y
    refine ⟨analysisEquiv h (U ((analysisEquiv h).symm y)), ?_⟩
    change analysisEquiv h
      (T.adjoint ((analysisEquiv h).symm (analysisEquiv h (U ((analysisEquiv h).symm y))))) = y
    rw [ContinuousLinearEquiv.symm_apply_apply]
    have hTa : T.adjoint = U.symm.toLinearIsometry.toContinuousLinearMap :=
      LinearIsometryEquiv.adjoint_eq_symm U
    rw [hTa]
    change analysisEquiv h (U.symm (U ((analysisEquiv h).symm y))) = y
    simp
  exact phase_gram h T (translate s) c hc hU hsurj i j

def successorOf (e : ℤ ≃ Grid) : Grid ≃ Grid where
  toFun x := e (e.symm x + 1)
  invFun x := e (e.symm x - 1)
  left_inv _ := by simp
  right_inv _ := by simp

/-- An overcomplete, projectively lattice-covariant frame cannot be a bilateral
consecutive orbit for any bounded operator. No invertibility of the operator is assumed. -/
theorem no_bilateral_frame_orbit {f : Grid → H} (h : FrameData f)
    (hneq : ∀ i, f i ≠ 0) (hcov : LatticeCovariant f)
    (hover : ¬Function.Surjective (analysis h)) (e : ℤ ≃ Grid) (T : H →L[ℂ] H)
    (horbit : ∀ n, T (f (e n)) = f (e (n+1))) : False := by
  let W : Grid → ℝ := fun d ↦ ‖inner ℂ (tight h d) (tight h 0)‖
  have W_eq (i j : Grid) : ‖inner ℂ (tight h i) (tight h j)‖ = W (i-j) := by
    have hp := phase_gram_lattice h hcov (-j) i j
    simpa only [add_neg_cancel, ← sub_eq_add_neg, W] using hp.symm
  have hfinite : ∀ c > 0, {u : Grid | c ≤ W u}.Finite := by
    intro c hc
    have hs : Summable (fun d : Grid ↦ W d ^ 2) := by
      simpa only [W, tight_inner, ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp ((tight h (0 : Grid)).val)).summable (p := (2 : ℝ≥0∞)) (by norm_num)
    have he := hs.tendsto_cofinite_zero.eventually_lt_const (sq_pos_of_pos hc)
    refine (Filter.eventually_cofinite.mp he).subset ?_
    intro d hW hsmall
    exact not_lt_of_ge (pow_le_pow_left₀ hc.le hW 2) hsmall
  have hnorm (i j : Grid) : ‖tight h i‖ = ‖tight h j‖ := by
    have hh := W_eq i i
    have hj := W_eq j j
    rw [sub_self] at hh hj
    have he := hh.trans hj.symm
    have hid (x : AnalysisRange h) : ‖inner ℂ x x‖ = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      rw [norm_pow]
      have hr : ‖((‖x‖ : ℝ) : ℂ)‖ = ‖x‖ :=
        (Complex.norm_real (‖x‖ : ℝ)).trans (Real.norm_of_nonneg (norm_nonneg x))
      exact congrArg (fun r : ℝ ↦ r ^ 2) hr
    rw [hid, hid] at he
    exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _))
      (le_of_sq_le_sq he.ge (norm_nonneg _))
  let p := successorOf e
  let c : Grid → ℂ := fun _ ↦ 1
  have hc : ∀ i, ‖c i‖ = 1 := by simp [c]
  have hphase : ∀ i, T (f i) = c i • f (p i) := by
    intro i
    simpa [p, c, successorOf] using horbit (e.symm i)
  let V := transferred h T
  have hV : ∀ y, ‖V y‖ = ‖y‖ := transferred_phase_isometry h T p c hc hphase
  have hstep (n : ℤ) : V (tight h (e (n+1))) = tight h (e n) := by
    have ha := transferred_adjoint_tight h T p c hphase (e n)
    have ha' : V.adjoint (tight h (e n)) = tight h (e (n+1)) := by
      simpa [V, c, p, successorOf] using ha
    exact isometry_adjoint_cancel_at V hV ha' (hnorm _ _)
  have hShift : ShiftInvariant W e := by
    intro n m
    rw [← W_eq, ← W_eq]
    rw [← (V.inner_map_map_iff_adjoint_comp_self.mpr (V.norm_map_iff_adjoint_comp_self.mp hV))
      (tight h (e (n+1))) (tight h (e (m+1))), hstep n, hstep m]
  apply hover
  apply analysis_surj_of_tight_orthogonal h hneq
  intro i j hij
  apply norm_eq_zero.mp
  rw [W_eq]
  by_contra hW
  exact lattice_gram_obstruction W e hShift hfinite (i-j) (sub_ne_zero.mpr hij)
    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hW))

#print axioms no_bilateral_frame_orbit

end Frame


noncomputable section TimeFrequency

open scoped ENNReal InnerProductSpace
open MeasureTheory

abbrev RealL2 := Lp ℂ (2 : ℝ≥0∞) (volume : Measure ℝ)

def phase (s : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * s) : ℂ) * Complex.I)

theorem phase_norm (s : ℝ) : ‖phase s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem shiftMeasure (a : ℝ) : MeasurePreserving (fun s : ℝ ↦ s-a)
    (volume : Measure ℝ) volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-a)

def tfFn (a b : ℝ) (g : RealL2) (s : ℝ) : ℂ := phase (b*s) * g (s-a)

theorem tf_memLp (a b : ℝ) (g : RealL2) :
    MemLp (tfFn a b g) 2 (volume : Measure ℝ) := by
  have hg : MemLp (fun s : ℝ ↦ g (s-a)) 2 (volume : Measure ℝ) :=
    (Lp.memLp g).comp_measurePreserving (shiftMeasure a)
  refine hg.congr_norm ?_ (.of_forall fun s ↦ by simp [tfFn, phase_norm])
  apply AEStronglyMeasurable.mul _ hg.aestronglyMeasurable
  apply Continuous.aestronglyMeasurable
  unfold phase
  fun_prop

def tf (a b : ℝ) (g : RealL2) : RealL2 := (tf_memLp a b g).toLp (tfFn a b g)

theorem tf_ae (a b : ℝ) (g : RealL2) :
    (tf a b g : ℝ → ℂ) =ᵐ[(volume : Measure ℝ)] tfFn a b g :=
  (tf_memLp a b g).coeFn_toLp

theorem tf_norm (a b : ℝ) (g : RealL2) : ‖tf a b g‖ = ‖g‖ := by
  rw [tf, Lp.norm_toLp, Lp.norm_def]
  have hshift : MemLp (fun s : ℝ ↦ g (s-a)) 2 (volume : Measure ℝ) :=
    (Lp.memLp g).comp_measurePreserving (shiftMeasure a)
  rw [eLpNorm_congr_norm_ae (tf_memLp a b g).aestronglyMeasurable hshift.aestronglyMeasurable
    (.of_forall fun s ↦ by simp [tfFn, phase_norm])]
  congr 1
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g) (shiftMeasure a)

@[simp] theorem tf_zero_zero (g : RealL2) : tf 0 0 g = g := by
  apply Lp.ext
  filter_upwards [tf_ae 0 0 g] with s hs
  simpa only [tfFn, zero_mul, phase_zero, one_mul, sub_zero] using hs

def tfLinear (a b : ℝ) : RealL2 →ₗᵢ[ℂ] RealL2 where
  toFun := tf a b
  map_add' g k := by
    apply Lp.ext
    have hshift := (shiftMeasure a).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add g k)
    filter_upwards [tf_ae a b (g+k), tf_ae a b g, tf_ae a b k,
      Lp.coeFn_add (tf a b g) (tf a b k), hshift] with s h₁ h₂ h₃ h₄ h₅
    change (g+k) (s-a) = g (s-a) + k (s-a) at h₅
    change (tf a b g + tf a b k) s = tf a b g s + tf a b k s at h₄
    change tf a b (g+k) s = (tf a b g + tf a b k) s
    rw [h₁]
    simp only [tfFn] at h₂ h₃ ⊢
    rw [h₅, mul_add, ← h₂, ← h₃]
    exact h₄.symm
  map_smul' c g := by
    apply Lp.ext
    have hshift := (shiftMeasure a).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g)
    filter_upwards [tf_ae a b (c • g), tf_ae a b g, Lp.coeFn_smul c (tf a b g), hshift]
      with s h₁ h₂ h₃ h₄
    change (c • g) (s-a) = c * g (s-a) at h₄
    change (c • tf a b g) s = c * tf a b g s at h₃
    change tf a b (c • g) s = (c • tf a b g) s
    rw [h₁, h₃, h₂]
    simp only [tfFn, h₄]
    ring
  norm_map' := tf_norm a b

theorem tf_product (a b c d : ℝ) (g : RealL2) :
    tf a b (tf c d g) = phase (-d*a) • tf (a+c) (b+d) g := by
  apply Lp.ext
  have hshift := (shiftMeasure a).quasiMeasurePreserving.ae_eq_comp (tf_ae c d g)
  filter_upwards [tf_ae a b (tf c d g), hshift, tf_ae (a+c) (b+d) g,
    Lp.coeFn_smul (phase (-d*a)) (tf (a+c) (b+d) g)] with s h₁ h₂ h₃ h₄
  change tf c d g (s-a) = tfFn c d g (s-a) at h₂
  change (phase (-d*a) • tf (a+c) (b+d) g) s =
    phase (-d*a) * tf (a+c) (b+d) g s at h₄
  rw [h₁,h₄,h₃]
  unfold tfFn
  rw [h₂]
  unfold tfFn
  rw [← mul_assoc, ← phase_add, ← mul_assoc, ← phase_add]
  rw [show b*s+d*(s-a) = -d*a+(b+d)*s by ring, show s-a-c = s-(a+c) by ring]

def tfEquiv (a b : ℝ) : RealL2 ≃ₗᵢ[ℂ] RealL2 :=
  LinearIsometryEquiv.ofSurjective (tfLinear a b) (by
    intro g
    refine ⟨tf (-a) (-b) (phase (-(b*a)) • g), ?_⟩
    change tf a b (tf (-a) (-b) (phase (-(b*a)) • g)) = g
    rw [tf_product]
    simp only [add_neg_cancel, tf_zero_zero, neg_neg, smul_smul, ← phase_add]
    rw [phase_zero, one_smul])

/-- The usual Gabor vector E_(m b) T_(n a) g, using the grid order (m,n). -/
def gabor (a b : ℝ) (g : RealL2) (i : Grid) : RealL2 :=
  tf ((i.2 : ℝ) * a) ((i.1 : ℝ) * b) g

theorem gabor_covariant (a b : ℝ) (g : RealL2) : LatticeCovariant (gabor a b g) := by
  intro s
  refine ⟨tfEquiv ((s.2 : ℝ)*a) ((s.1 : ℝ)*b),
    fun i ↦ phase (-((i.1 : ℝ)*b)*((s.2 : ℝ)*a)), fun i ↦ phase_norm _, ?_⟩
  intro i
  change tf ((s.2 : ℝ)*a) ((s.1 : ℝ)*b)
      (tf ((i.2 : ℝ)*a) ((i.1 : ℝ)*b) g) = _ • gabor a b g (i+s)
  rw [tf_product]
  have ha : (s.2 : ℝ) * a + (i.2 : ℝ) * a = ((i+s).2 : ℝ) * a := by
    change _ = ((↑(i.2+s.2) : ℝ) * a)
    push_cast
    ring
  have hb : (s.1 : ℝ) * b + (i.1 : ℝ) * b = ((i+s).1 : ℝ) * b := by
    change _ = ((↑(i.1+s.1) : ℝ) * b)
    push_cast
    ring
  rw [ha, hb, gabor]

/-- Christensen–Hasannasab Problem 1 for the bilateral index set, equivalently their later
Problem 3. An overcomplete rectangular Gabor frame on L²(ℝ) admits no reordering as a
consecutive bilateral orbit of a bounded linear operator. Overcompleteness is expressed as
non-surjectivity of the analysis operator of the frame. -/
theorem christensen_hasannasab_bilateral (a b : ℝ) (g : RealL2) (hg : g ≠ 0)
    (hf : FrameData (gabor a b g))
    (hover : ¬ Function.Surjective (analysis hf))
    (e : ℤ ≃ Grid) (T : RealL2 →L[ℂ] RealL2) :
    ¬ ∀ n, T (gabor a b g (e n)) = gabor a b g (e (n+1)) := by
  intro horbit
  refine no_bilateral_frame_orbit hf ?_ (gabor_covariant a b g) hover e T horbit
  intro i hi
  have hn := tf_norm ((i.2 : ℝ)*a) ((i.1 : ℝ)*b) g
  change tf ((i.2 : ℝ)*a) ((i.1 : ℝ)*b) g = 0 at hi
  rw [hi, norm_zero] at hn
  exact hg (norm_eq_zero.mp hn.symm)

#print axioms christensen_hasannasab_bilateral

end TimeFrequency

end GaborBilateral
