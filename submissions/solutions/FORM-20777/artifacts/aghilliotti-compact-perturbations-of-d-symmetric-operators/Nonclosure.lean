import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Tactic

noncomputable section
open scoped Topology ENNReal
open Set Filter ContinuousLinearMap

namespace DerivationClosure

abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

def derivation {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (T X : Op H) : Op H :=
  T * X - X * T

def dSymmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : Op H) : Prop :=
  closure (range (derivation T)) = closure (range (derivation T.adjoint))

lemma compact_mul_right {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {C : Op H} (hc : IsCompactOperator C) (X : Op H) : IsCompactOperator (C*X : Op H) :=
  hc.comp_clm X

lemma compact_mul_left {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {C : Op H} (hc : IsCompactOperator C) (X : Op H) : IsCompactOperator (X*C : Op H) :=
  hc.clm_comp X

lemma compact_derivation {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {C : Op H} (hc : IsCompactOperator C) (X : Op H) : IsCompactOperator (derivation C X) :=
  (compact_mul_right hc X).sub (compact_mul_left hc X)

lemma closure_compression_compact {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T C P Q : Op H} (hP : P*T = 0) (hQ : T*Q = 0) (hc : IsCompactOperator C)
    {Y : Op H} (hY : Y ∈ closure (range (derivation (T+C)))) :
    IsCompactOperator (P * Y * Q : Op H) := by
  let f := fun Z : Op H => P * Z * Q
  have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have hcl : IsClosed {Z : Op H | IsCompactOperator (f Z)} :=
    (isClosed_setOfPred_isCompactOperator (σ₁₂ := RingHom.id ℂ)).preimage hf
  refine closure_minimal ?_ hcl hY
  rintro _ ⟨X, rfl⟩
  change IsCompactOperator (P * derivation (T+C) X * Q : Op H)
  have heq : P * derivation (T+C) X * Q = P * derivation C X * Q := by
    unfold derivation
    simp only [add_mul, mul_add, mul_sub, sub_mul]
    have h₁ : P * (T*X) * Q = 0 := by simp [← mul_assoc, hP]
    have h₂ : P * (X*T) * Q = 0 := by simp [mul_assoc, hQ]
    simp only [h₁, h₂, zero_add]
  rw [heq]
  exact compact_mul_right (compact_mul_left (compact_derivation hc X) P) Q

lemma compression_obstruction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {T C P Q X : Op H} (hP : P*T = 0) (hQ : T*Q = 0)
    (hc : IsCompactOperator C) (hcstar : IsCompactOperator C.adjoint)
    (hW : ¬ IsCompactOperator (P * derivation T.adjoint X * Q : Op H)) :
    ¬ dSymmetric (T+C) := by
  intro h
  have hmem : derivation (T+C).adjoint X ∈ closure (range (derivation (T+C))) := by
    rw [h]
    exact subset_closure (mem_range_self X)
  have hcomp := closure_compression_compact hP hQ hc hmem
  have hex : P * derivation (T+C).adjoint X * Q =
      (P * derivation T.adjoint X * Q) + P * derivation C.adjoint X * Q := by
    simp [derivation, add_mul, mul_add, sub_mul, mul_sub]
    abel
  rw [hex] at hcomp
  have hh := hcomp.sub (compact_mul_right (compact_mul_left (compact_derivation hcstar X) P) Q)
  apply hW
  change IsCompactOperator (⇑((P*derivation T.adjoint X*Q + P*derivation C.adjoint X*Q) -
      P*derivation C.adjoint X*Q)) at hh
  simpa only [add_sub_cancel_right] using hh

section Levels

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev H := lp (fun _ : ℕ => E) (2 : ℝ≥0∞)

def insert (j : ℕ) : E →L[ℂ] H E := lp.singleContinuousLinearMap ℂ (fun _ : ℕ => E) 2 j
def project (j : ℕ) : H E →L[ℂ] E := lp.evalCLM ℂ _ 2 j
def block (i j : ℕ) : Op (H E) := (insert E i).comp (project E j)
def level (i : ℕ) : Op (H E) := block E i i

omit [CompleteSpace E] in
lemma project_insert_same (j : ℕ) : (project E j).comp (insert E j) = 1 := by
  ext x
  exact lp.single_apply_self (E := fun _ : ℕ => E) 2 j x

omit [CompleteSpace E] in
lemma project_insert_other {i j : ℕ} (h : i ≠ j) :
    (project E i).comp (insert E j) = 0 := by
  ext x
  exact lp.single_apply_ne (E := fun _ : ℕ => E) 2 j x h

omit [CompleteSpace E] in
lemma not_compact_block (hi : ¬ FiniteDimensional ℂ E) (i j : ℕ) :
    ¬ IsCompactOperator (block E i j) := by
  intro hc
  have h := (hc.comp_clm (insert E j)).clm_comp (project E i)
  have he : (project E i).comp ((block E i j).comp (insert E j)) = 1 := by
    simp only [block, comp_assoc, project_insert_same]
    exact project_insert_same E i
  change IsCompactOperator ((project E i).comp ((block E i j).comp (insert E j))) at h
  rw [he] at h
  exact hi (isCompactOperator_id_iff_finiteDimensional.mp h)

def rightFun (f : H E) : ℕ → E
  | 0 => 0
  | n+1 => f n

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
lemma rightFun_mem (f : H E) : Memℓp (rightFun E f) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
  apply (summable_nat_add_iff (f := fun i => ‖rightFun E f i‖ ^ (2:ℝ≥0∞).toReal) 1).mp
  simpa [rightFun] using (lp.memℓp f).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)

def right (f : H E) : H E := ⟨rightFun E f, rightFun_mem E f⟩

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
lemma right_norm (f : H E) : ‖right E f‖ = ‖f‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let g : ℕ → ℝ := fun i => ‖rightFun E f i‖ ^ (2 : ℝ≥0∞).toReal
  have hg : Summable g := (rightFun_mem E f).summable hp
  have heq : (∑' i, g i) = (∑' i : ℕ, ‖f i‖ ^ (2 : ℝ≥0∞).toReal) := by
    rw [hg.tsum_eq_zero_add]
    have hzero : g 0 = 0 := by
      change (‖(0 : E)‖ : ℝ) ^ (2 : ℝ≥0∞).toReal = 0
      rw [norm_zero, Real.zero_rpow (ne_of_gt hp)]
    rw [hzero, zero_add]
    rfl
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  exact congrArg (fun a : ℝ => a ^ (1 / (2 : ℝ≥0∞).toReal)) heq

def rightLinear : H E →ₗᵢ[ℂ] H E where
  toFun := right E
  map_add' f g := by
    ext i
    change rightFun E (f + g) i = rightFun E f i + rightFun E g i
    cases i <;> simp [rightFun]
  map_smul' c f := by
    ext i
    cases i <;> simp [right, rightFun]
  norm_map' := right_norm E

def shift : Op (H E) := (rightLinear E).toContinuousLinearMap

omit [CompleteSpace E] in
lemma shift_apply_zero (f : H E) : shift E f 0 = 0 := rfl
omit [CompleteSpace E] in
lemma shift_apply_succ (f : H E) (i : ℕ) : shift E f (i+1) = f i := rfl

lemma shift_insert (i : ℕ) : (shift E).comp (insert E i) = insert E (i+1) := by
  ext x j
  change shift E (insert E i x) j = insert E (i+1) x j
  cases j with
  | zero => exact (lp.single_apply_ne (E := fun _ : ℕ => E) 2 (i+1) x (j := 0) (by omega)).symm
  | succ j =>
    rw [shift_apply_succ]
    by_cases h : j = i
    · subst j
      change lp.single (E := fun _ : ℕ => E) 2 i x i = lp.single (E := fun _ : ℕ => E) 2 (i+1) x (i+1)
      rw [lp.single_apply_self, lp.single_apply_self]
    · change lp.single (E := fun _ : ℕ => E) 2 i x j = lp.single (E := fun _ : ℕ => E) 2 (i+1) x (j+1)
      exact (lp.single_apply_ne (E := fun _ : ℕ => E) 2 i x h).trans
        (lp.single_apply_ne (E := fun _ : ℕ => E) 2 (i+1) x (j := j+1) (by omega)).symm

lemma adjoint_block (i j : ℕ) : (block E i j).adjoint = block E j i := by
  symm
  apply (eq_adjoint_iff _ _).mpr
  intro x y
  change inner ℂ (lp.single 2 j (x i)) y = inner ℂ x (lp.single 2 i (y j))
  rw [lp.inner_single_left, lp.inner_single_right]

lemma shift_adjoint_mul_shift : (shift E).adjoint * shift E = 1 := by
  exact (rightLinear E).adjoint_comp_self

def family (a : ℝ) : Op (H E) := shift E + (a-1 : ℂ) • block E 1 0

omit [CompleteSpace E] in
lemma family_zero_eq : family E 0 = shift E - block E 1 0 := by
  simp [family, sub_eq_add_neg]

omit [CompleteSpace E] in
lemma block_mul (i j k : ℕ) : block E i j * block E j k = block E i k := by
  change ((insert E i).comp (project E j)).comp ((insert E j).comp (project E k)) = _
  rw [comp_assoc, ← comp_assoc (project E j), project_insert_same, one_def, id_comp]
  rfl

omit [CompleteSpace E] in
lemma block_mul_other {i j k l : ℕ} (h : j ≠ k) :
    block E i j * block E k l = 0 := by
  change ((insert E i).comp (project E j)).comp ((insert E k).comp (project E l)) = _
  rw [comp_assoc, ← comp_assoc (project E j), project_insert_other E h, zero_comp, comp_zero]

lemma shift_mul_block (i j : ℕ) : shift E * block E i j = block E (i+1) j := by
  change (shift E).comp ((insert E i).comp (project E j)) = _
  rw [← comp_assoc, shift_insert]
  rfl

lemma level_one_mul_shift : level E 1 * shift E = block E 1 0 := by
  ext f i
  change insert E 1 (shift E f 1) i = insert E 1 (f 0) i
  rw [show (1 : ℕ) = 0 + 1 by rfl, shift_apply_succ]

lemma level_zero_mul_shift : level E 0 * shift E = 0 := by
  ext f i
  change insert E 0 (shift E f 0) i = 0
  rw [shift_apply_zero, map_zero]
  rfl

lemma limit_padding_left : level E 1 * family E 0 = 0 := by
  rw [family_zero_eq, mul_sub, level_one_mul_shift, level, block_mul, sub_self]

lemma limit_padding_right : family E 0 * level E 0 = 0 := by
  rw [family_zero_eq, sub_mul, level, shift_mul_block, block_mul, sub_self]

lemma limit_zero_left : level E 0 * family E 0 = 0 := by
  rw [family_zero_eq, mul_sub, level_zero_mul_shift, level, block_mul_other E (by decide), sub_zero]

lemma limit_adjoint_compression :
    level E 1 * derivation (family E 0).adjoint (block E 2 0) * level E 0 = block E 1 0 := by
  have hzero : (family E 0).adjoint * level E 0 = 0 := by
    have h := congrArg (fun T : Op (H E) => star T) (limit_zero_left E)
    rw [star_mul, star_zero, star_eq_adjoint, star_eq_adjoint, level, adjoint_block] at h
    exact h
  have hfirst : (family E 0).adjoint * block E 2 0 = block E 1 0 := by
    rw [family_zero_eq]
    have heq : (shift E - block E 1 0).adjoint = (shift E).adjoint - (block E 1 0).adjoint := by
      exact map_sub (adjoint (𝕜 := ℂ) (E := H E) (F := H E)) _ _
    rw [heq, adjoint_block, sub_mul, block_mul_other E (by decide), sub_zero,
      ← shift_mul_block E 1 0, ← mul_assoc, shift_adjoint_mul_shift, one_mul]
  unfold derivation
  rw [mul_sub, sub_mul, hfirst]
  have hs : level E 1 * (block E 2 0 * (family E 0).adjoint) * level E 0 = 0 := by
    rw [mul_assoc, mul_assoc (block E 2 0), hzero, mul_zero, mul_zero]
  rw [hs, sub_zero, level, level, block_mul, block_mul]

def repairSet : Set (Op (H E)) :=
  {T | ∃ C : Op (H E), IsCompactOperator C ∧ dSymmetric (T + C)}

lemma limit_not_repairable (hi : ¬ FiniteDimensional ℂ E)
    (hstar : ∀ C : Op (H E), IsCompactOperator C → IsCompactOperator C.adjoint) :
    family E 0 ∉ repairSet E := by
  rintro ⟨C, hc, hs⟩
  apply compression_obstruction (limit_padding_left E) (limit_padding_right E) hc (hstar C hc) (X := block E 2 0) _ hs
  simpa only [limit_adjoint_compression] using (not_compact_block E hi 1 0)

omit [CompleteSpace E] in
lemma family_continuous : Continuous (family E) := by
  unfold family
  fun_prop

/-- The two premises that involve operator theory outside this file are Schauder's theorem
for Hilbert space adjoints and Stampfli's D-symmetry theorem for the weighted shifts.
All compact perturbations, the concrete witness and its convergence are checked here. -/
theorem compact_perturbations_not_norm_closed
    (hi : ¬ FiniteDimensional ℂ E)
    (hstar : ∀ C : Op (H E), IsCompactOperator C → IsCompactOperator C.adjoint)
    (hstampfli : ∀ a : ℝ, 0 < a → dSymmetric (family E a)) :
    ¬ IsClosed (repairSet E) := by
  intro hclosed
  have hsub : Set.Ioi (0 : ℝ) ⊆ family E ⁻¹' repairSet E := by
    intro a ha
    exact ⟨0, isCompactOperator_zero, by simpa using hstampfli a ha⟩
  have hcl := closure_minimal hsub (hclosed.preimage (family_continuous E))
  have h0 : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp only [closure_Ioi, Set.mem_Ici, le_refl]
  exact limit_not_repairable E hi hstar (hcl h0)

end Levels
end DerivationClosure

#print axioms DerivationClosure.compact_perturbations_not_norm_closed
