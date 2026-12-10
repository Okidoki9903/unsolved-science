import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Quaternion
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

open Polynomial TrivSqZeroExt MulOpposite

namespace DualFactor

/-! ## Lifting a factorization of the primal part

`R` is the algebra of primal parts (for the source, `Cl(p,q,0)`), `M` the bimodule of dual parts and
`TrivSqZeroExt R M` is `R ⊕ εM` with `ε² = 0` (for the source, `Cl(p,q,1)`). Polynomials have
coefficients on the left of an indeterminate that commutes with them, as in Mathlib. -/

section
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M]

/-- The linear factor `t - a - εb`. -/
noncomputable def lin (a : R) (b : M) : (TrivSqZeroExt R M)[X] := X - C (inl a + inr b)

/-- The product `(t - a₁ - εb₁) ⋯ (t - aₙ - εbₙ)`. -/
noncomputable def P : (n : ℕ) → (Fin n → R) → (Fin n → M) → (TrivSqZeroExt R M)[X]
  | 0, _, _ => 1
  | n + 1, a, b => P n (fun i => a i.castSucc) (fun i => b i.castSucc) *
      lin (a (Fin.last n)) (b (Fin.last n))

/-- `P` is the ordered product of the linear factors. -/
theorem P_eq_prod (n : ℕ) (a : Fin n → R) (b : Fin n → M) :
    P n a b = (List.ofFn fun i => lin (a i) (b i)).prod := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [P, ih, List.ofFn_succ', List.prod_concat]

/-- A polynomial with vanishing primal part. -/
def IsDual (B : (TrivSqZeroExt R M)[X]) : Prop := ∀ k, (B.coeff k).fst = 0

/-- Projection to the primal part. -/
def pr : TrivSqZeroExt R M →+* R where
  toFun := fst
  map_one' := fst_one
  map_mul' := fst_mul
  map_zero' := fst_zero
  map_add' := fst_add

theorem isDual_iff (B : (TrivSqZeroExt R M)[X]) : IsDual B ↔ B.map pr = 0 := by
  constructor
  · intro h; ext k; rw [coeff_map, coeff_zero]; exact h k
  · intro h k
    have h1 : (B.map pr).coeff k = 0 := by rw [h, coeff_zero]
    rw [coeff_map] at h1
    exact h1

theorem isDual_mul_zero {A B : (TrivSqZeroExt R M)[X]} (hA : IsDual A) (hB : IsDual B) :
    A * B = 0 := by
  have key : ∀ k, (A * B).coeff k = 0 := fun k => by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x _ => ?_
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_mul, hA, zero_mul, fst_zero]
    · rw [snd_mul, hA, hB, op_zero, zero_smul, zero_smul, add_zero, snd_zero]
  ext k
  all_goals rw [key, coeff_zero]

theorem map_P (n : ℕ) (a : Fin n → R) (b : Fin n → M) :
    (P n a b).map pr = (P n a (0 : Fin n → M)).map pr := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [P, P, Polynomial.map_mul, Polynomial.map_mul, ih (fun i => a i.castSucc)
      (fun i => b i.castSucc)]
    congr 1
    simp [lin, pr]

theorem isDual_sub (n : ℕ) (a : Fin n → R) (b : Fin n → M) : IsDual (P n a b - P n a 0) := by
  rw [isDual_iff, Polynomial.map_sub, map_P, sub_self]

theorem isDual_C (m : M) : IsDual (C (inr m) : (TrivSqZeroExt R M)[X]) := by
  rw [isDual_iff, map_C]
  simp [pr]

theorem P_mul_C (n : ℕ) (a : Fin n → R) (b : Fin n → M) (m : M) :
    P n a b * C (inr m) = P n a 0 * C (inr m) := by
  have := isDual_mul_zero (isDual_sub n a b) (isDual_C (R := R) m)
  rwa [sub_mul, sub_eq_zero] at this

theorem lin_eq (c : R) (m : M) : lin c m = (X - C (inl c)) - C (inr m) := by
  rw [lin, C_add, sub_sub]

/-- Splitting off the last factor. -/
theorem P_succ (n : ℕ) (a : Fin (n + 1) → R) (b : Fin (n + 1) → M) :
    P (n + 1) a b = P n (fun i => a i.castSucc) (fun i => b i.castSucc) *
        (X - C (inl (a (Fin.last n)))) -
      P n (fun i => a i.castSucc) 0 * C (inr (b (Fin.last n))) := by
  rw [P, lin_eq, mul_sub, P_mul_C]

theorem P_succ_zero (n : ℕ) (a : Fin (n + 1) → R) :
    P (n + 1) a (0 : Fin (n + 1) → M) =
      P n (fun i => a i.castSucc) 0 * (X - C (inl (a (Fin.last n)))) := by
  rw [P_succ]
  simp only [Pi.zero_apply, inr_zero, C_0, mul_zero, sub_zero]
  rfl

/-- `x ↦ x c - a x`. -/
def S (a c : R) : M →+ M where
  toFun x := op c • x - a • x
  map_zero' := by simp
  map_add' x y := by rw [smul_add, smul_add]; abel

omit [SMulCommClass R Rᵐᵒᵖ M] in
theorem S_apply (a c : R) (x : M) : S a c x = op c • x - a • x := rfl

theorem S_comm (a c : R) (x : M) : S a c (op c • x) = op c • S a c x := by
  rw [S_apply, S_apply, smul_sub, smul_comm a]

/-- The composition of the maps `x ↦ x c - a_i x`. -/
def W : (n : ℕ) → (Fin n → R) → R → (M →+ M)
  | 0, _, _ => AddMonoidHom.id M
  | n + 1, a, c => (W n (fun i => a i.castSucc) c).comp (S (a (Fin.last n)) c)

theorem W_comm (n : ℕ) (a : Fin n → R) (c : R) (x : M) : W n a c (op c • x) = op c • W n a c x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change W n _ c (S _ c (op c • x)) = op c • W n _ c (S _ c x)
    rw [S_comm, ih]

/-- The right value at `c` of `(t - a₁) ⋯ (t - aₙ) ε m`. -/
theorem eval_P_mul_C (n : ℕ) (a : Fin n → R) (c : R) (m : M) :
    (P n a 0 * C (inr m)).eval (inl c) = inr (W n a c m) := by
  induction n generalizing m with
  | zero => simp [P, W]
  | succ n ih =>
    rw [P_succ_zero, mul_assoc, sub_mul, X_mul_C, ← C_mul, inl_mul_inr, mul_sub, eval_sub,
      ← mul_assoc, eval_mul_X, ih, ih, inr_mul_inl, ← inr_sub]
    congr 1
    change _ = W n _ c (S _ c m)
    rw [S_apply, map_sub, W_comm]

/-- Right division by `t - c`. -/
theorem exists_quotient {A : Type*} [Ring A] (p : A[X]) (c : A) :
    ∃ q : A[X], p = q * (X - C c) + C (p.eval c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    refine ⟨u + v, ?_⟩
    rw [eval_add, C_add, add_mul]
    nth_rewrite 1 [hu, hv]
    abel
  | monomial n a =>
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q * X + C ((monomial n a).eval c), ?_⟩
      have e1 : (monomial (n + 1) a : A[X]) = monomial n a * X := (monomial_mul_X n a).symm
      rw [e1, eval_mul_X]
      nth_rewrite 1 [hq]
      rw [add_mul, add_mul, mul_assoc q X, mul_sub X, X_mul_C, ← sub_mul, mul_assoc q,
        mul_sub (C _) X, ← C_mul]
      abel

theorem exists_dual_quotient {D : (TrivSqZeroExt R M)[X]} (hD : IsDual D) (c : R) {n : ℕ}
    (hdeg : D.degree < (n + 1 : ℕ)) (h0 : D.eval (inl c) = 0) :
    ∃ D', IsDual D' ∧ D'.degree < n ∧ D = D' * (X - C (inl c)) := by
  obtain ⟨q, hq⟩ := exists_quotient D (inl c)
  rw [h0, C_0, add_zero] at hq
  refine ⟨q, ?_, ?_, hq⟩
  · rw [isDual_iff] at hD ⊢
    rw [hq, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C] at hD
    exact (monic_X_sub_C _).mul_left_eq_zero_iff.1 hD
  · rcases subsingleton_or_nontrivial R with hR | hR
    · have : Subsingleton M := Module.subsingleton R M
      have : Subsingleton (TrivSqZeroExt R M) := inferInstanceAs (Subsingleton (R × M))
      rw [Subsingleton.elim q 0, degree_zero]
      exact WithBot.bot_lt_coe n
    · have : Nontrivial (TrivSqZeroExt R M) :=
        ⟨⟨0, 1, fun h => zero_ne_one (congrArg fst h : (0 : R) = 1)⟩⟩
      rw [hq, (monic_X_sub_C _).degree_mul, degree_X_sub_C] at hdeg
      rcases eq_or_ne q 0 with rfl | hq0
      · rw [degree_zero]; exact WithBot.bot_lt_coe n
      · rw [degree_eq_natDegree hq0] at hdeg ⊢
        have : q.natDegree + 1 < n + 1 := by exact_mod_cast hdeg
        exact_mod_cast (by omega : q.natDegree < n)

theorem degree_P_le (n : ℕ) (a : Fin n → R) (b : Fin n → M) : (P n a b).degree ≤ n := by
  induction n with
  | zero => exact degree_one_le
  | succ n ih =>
    rw [P]
    refine (degree_mul_le _ _).trans ?_
    have := add_le_add (ih (fun i => a i.castSucc) (fun i => b i.castSucc))
      (degree_X_sub_C_le (inl (a (Fin.last n)) + inr (b (Fin.last n)) : TrivSqZeroExt R M))
    exact this

omit [SMulCommClass R Rᵐᵒᵖ M] in
theorem W_surjective (n : ℕ) (a : Fin n → R) (c : R)
    (h : ∀ i, Function.Surjective (S (M := M) (a i) c)) : Function.Surjective (W (M := M) n a c) := by
  induction n with
  | zero => exact Function.surjective_id
  | succ n ih => exact (ih _ fun i => h i.castSucc).comp (h (Fin.last n))

omit [SMulCommClass R Rᵐᵒᵖ M] in
theorem W_injective (n : ℕ) (a : Fin n → R) (c : R)
    (h : ∀ i, Function.Injective (S (M := M) (a i) c)) : Function.Injective (W (M := M) n a c) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact (ih _ fun i => h i.castSucc).comp (h (Fin.last n))

/-- **Existence.** If all maps `x ↦ x a_j - a_i x` with `i < j` are surjective, every dual part of
degree less than `n` is reached. -/
theorem exists_lift (n : ℕ) (a : Fin n → R)
    (h : ∀ i j, i < j → Function.Surjective (S (M := M) (a i) (a j)))
    (B : (TrivSqZeroExt R M)[X]) (hB : IsDual B) (hdeg : B.degree < n) :
    ∃ b : Fin n → M, P n a b = P n a 0 + B := by
  induction n generalizing B with
  | zero =>
    refine ⟨0, ?_⟩
    have : B = 0 := by
      rw [← degree_eq_bot]
      exact Nat.WithBot.lt_zero_iff.1 (by simpa using hdeg)
    rw [this, add_zero]
  | succ n ih =>
    set a' : Fin n → R := fun i => a i.castSucc
    set c := a (Fin.last n)
    have hW : Function.Surjective (W (M := M) n a' c) :=
      W_surjective n a' c fun i => h i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)
    obtain ⟨m, hm⟩ := hW (-(B.eval (inl c)).snd)
    have hBc : (B.eval (inl c)).fst = 0 := by
      have h1 : pr (B.eval (inl c)) = (B.map pr).eval (pr (inl c : TrivSqZeroExt R M)) :=
        (eval_map_apply (f := pr) (p := B) (inl c)).symm
      rw [(isDual_iff B).1 hB, eval_zero] at h1
      exact h1
    set D := B + P n a' 0 * C (inr m)
    have hDdual : IsDual D := by
      rw [isDual_iff, Polynomial.map_add, (isDual_iff B).1 hB, zero_add, Polynomial.map_mul,
        (isDual_iff _).1 (isDual_C m), mul_zero]
    have hDdeg : D.degree < (n + 1 : ℕ) := by
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt hdeg ?_)
      refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      refine lt_of_le_of_lt (add_le_add (degree_P_le n a' 0) degree_C_le) ?_
      rw [add_zero]
      exact_mod_cast Nat.lt_succ_self n
    have hD0 : D.eval (inl c) = 0 := by
      rw [eval_add, eval_P_mul_C, hm]
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [fst_add, hBc, fst_inr, add_zero, fst_zero]
      · rw [snd_add, snd_inr, add_neg_cancel, snd_zero]
    obtain ⟨D', hD'1, hD'2, hD'3⟩ := exists_dual_quotient hDdual c hDdeg hD0
    obtain ⟨b, hb⟩ := ih a' (fun i j hij => h i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij))
      D' hD'1 hD'2
    refine ⟨Fin.snoc b m, ?_⟩
    rw [P_succ, P_succ_zero]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    change P n a' b * (X - C (inl c)) - P n a' 0 * C (inr m) = P n a' 0 * (X - C (inl c)) + B
    rw [hb, add_mul, ← hD'3]
    simp only [D]
    abel

/-- **Uniqueness.** If all maps `x ↦ x a_j - a_i x` with `i < j` are injective, the `b_i` are
determined by the product. -/
theorem unique_lift (n : ℕ) (a : Fin n → R)
    (h : ∀ i j, i < j → Function.Injective (S (M := M) (a i) (a j))) (b b' : Fin n → M)
    (hbb : P n a b = P n a b') : b = b' := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    set a' : Fin n → R := fun i => a i.castSucc
    set c := a (Fin.last n)
    have hW : Function.Injective (W (M := M) n a' c) :=
      W_injective n a' c fun i => h i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)
    rw [P_succ, P_succ] at hbb
    have h1 := congrArg (fun p => p.eval (inl c)) hbb
    simp only [eval_sub] at h1
    rw [eval_mul_X_sub_C, eval_mul_X_sub_C, zero_sub, zero_sub, neg_inj, eval_P_mul_C,
      eval_P_mul_C] at h1
    have hlast : b (Fin.last n) = b' (Fin.last n) := hW (inr_injective h1)
    rw [hlast, sub_left_inj, ← sub_eq_zero, ← sub_mul,
      (monic_X_sub_C _).mul_left_eq_zero_iff, sub_eq_zero] at hbb
    have hinit := ih a' (fun i j hij => h i.castSucc j.castSucc
      (Fin.castSucc_lt_castSucc_iff.2 hij)) _ _ hbb
    funext i
    refine Fin.lastCases hlast (fun i => ?_) i
    exact congrFun hinit i

omit [SMulCommClass R Rᵐᵒᵖ M] in
theorem neg_S (a c : R) : (fun x : M => a • x - op c • x) = fun x => - S a c x := by
  funext x; rw [S_apply, neg_sub]

omit [SMulCommClass R Rᵐᵒᵖ M] in
theorem bij_iff (a c : R) : Function.Bijective (fun x : M => a • x - op c • x) ↔
    Function.Bijective (S (M := M) a c) := by
  rw [neg_S]
  have : (fun x => - S (M := M) a c x) = (Equiv.neg M) ∘ S a c := rfl
  rw [this, Equiv.comp_bijective]

/-- **Sufficient criterion** (no finiteness assumption). If `x ↦ a_i x - x a_j` is bijective on
the dual parts for all `i < j`, every polynomial with primal part `(t - a₁) ⋯ (t - aₙ)` has exactly
one factorization of the form (11). -/
theorem existsUnique_lift (n : ℕ) (a : Fin n → R)
    (h : ∀ i j, i < j → Function.Bijective fun x : M => a i • x - op (a j) • x)
    (B : (TrivSqZeroExt R M)[X]) (hB : IsDual B) (hdeg : B.degree < n) :
    ∃! b : Fin n → M, (List.ofFn fun i => lin (a i) (b i)).prod =
      (List.ofFn fun i => lin (a i) (0 : M)).prod + B := by
  have h0 : (List.ofFn fun i => lin (a i) (0 : M)).prod = P n a 0 := (P_eq_prod n a 0).symm
  simp only [h0, ← P_eq_prod]
  obtain ⟨b, hb⟩ := exists_lift n a (fun i j hij => ((bij_iff _ _).1 (h i j hij)).2) B hB hdeg
  exact ⟨b, hb, fun b' hb' => unique_lift n a (fun i j hij => ((bij_iff _ _).1 (h i j hij)).1)
    _ _ (hb'.trans hb.symm)⟩

end

/-! ## Necessity for finite-dimensional dual parts -/

section
variable {k R M : Type*} [Field k] [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M] [Module k M] [SMulCommClass R k M] [SMulCommClass Rᵐᵒᵖ k M]
  [FiniteDimensional k M]

/-- `S a c` as a `k`-linear map. -/
def Sk (k : Type*) {R M : Type*} [Field k] [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [Module k M] [SMulCommClass R k M] [SMulCommClass Rᵐᵒᵖ k M] (a c : R) : M →ₗ[k] M where
  toFun := S a c
  map_add' := map_add _
  map_smul' r x := by
    rw [S_apply, S_apply, smul_comm (op c) r, smul_comm a r, smul_sub, RingHom.id_apply]

omit [SMulCommClass R Rᵐᵒᵖ M] in
include k in
theorem S_surj_of_inj (a c : R) (h : Function.Injective (S (M := M) a c)) :
    Function.Surjective (S (M := M) a c) :=
  (LinearMap.injective_iff_surjective (f := Sk k (M := M) a c)).1 h

omit [SMulCommClass R Rᵐᵒᵖ M] in
include k in
theorem S_inj_of_surj (a c : R) (h : Function.Surjective (S (M := M) a c)) :
    Function.Injective (S (M := M) a c) :=
  (LinearMap.injective_iff_surjective (f := Sk k (M := M) a c)).2 h

omit [SMulCommClass R Rᵐᵒᵖ M] [FiniteDimensional k M] in
/-- `W` is `k`-linear. -/
theorem W_smul (n : ℕ) (a : Fin n → R) (c : R) (r : k) (x : M) :
    W n a c (r • x) = r • W n a c x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change W n _ c (S _ c (r • x)) = r • W n _ c (S _ c x)
    rw [show S (a (Fin.last n)) c (r • x) = r • S (a (Fin.last n)) c x from
      (Sk k (a (Fin.last n)) c).map_smul r x, ih]

omit [SMulCommClass R Rᵐᵒᵖ M] in
include k in
theorem W_inj_of_surj (n : ℕ) (a : Fin n → R) (c : R)
    (h : Function.Surjective (W (M := M) n a c)) : Function.Injective (W (M := M) n a c) :=
  (LinearMap.injective_iff_surjective (f := (⟨⟨W n a c, map_add _⟩, W_smul n a c⟩ : M →ₗ[k] M))).2 h

omit [SMulCommClass R Rᵐᵒᵖ M] in
include k in
/-- If the composition is surjective, every factor is bijective. -/
theorem S_bij_of_W (n : ℕ) (a : Fin n → R) (c : R)
    (h : Function.Surjective (W (M := M) n a c)) :
    ∀ i, Function.Bijective (S (M := M) (a i) c) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    have hinj := W_inj_of_surj (k := k) (n + 1) a c h
    have hlast : Function.Injective (S (M := M) (a (Fin.last n)) c) := fun x y hxy =>
      hinj (congrArg (W n (fun i => a i.castSucc) c) hxy)
    have hlast' := S_surj_of_inj (k := k) _ _ hlast
    have hrest : Function.Surjective (W (M := M) n (fun i => a i.castSucc) c) := fun z => by
      obtain ⟨x, hx⟩ := h z
      exact ⟨_, hx⟩
    intro i
    refine Fin.lastCases ⟨hlast, hlast'⟩ (fun i => ?_) i
    exact ih (fun i => a i.castSucc) hrest i

include k in
theorem bij_of_solvable (n : ℕ) (a : Fin n → R)
    (h : ∀ B : (TrivSqZeroExt R M)[X], IsDual B → B.degree < n →
      ∃ b : Fin n → M, P n a b = P n a 0 + B) :
    ∀ i j, i < j → Function.Bijective (S (M := M) (a i) (a j)) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    set a' : Fin n → R := fun i => a i.castSucc
    set c := a (Fin.last n)
    -- the value at `c` of a solution
    have hval : ∀ (B : (TrivSqZeroExt R M)[X]) (b : Fin (n + 1) → M),
        P (n + 1) a b = P (n + 1) a 0 + B → inr (W n a' c (-b (Fin.last n))) = B.eval (inl c) := by
      intro B b hb
      rw [P_succ, P_succ_zero] at hb
      have h1 := congrArg (fun p => p.eval (inl c)) hb
      simp only [eval_sub, eval_add] at h1
      rw [eval_mul_X_sub_C, eval_mul_X_sub_C, zero_sub, zero_add, eval_P_mul_C] at h1
      rw [map_neg, inr_neg]
      exact h1
    have hWs : Function.Surjective (W (M := M) n a' c) := fun v => by
      obtain ⟨b, hb⟩ := h (C (inr v)) (isDual_C v)
        (lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos n))
      have := hval _ b hb
      rw [eval_C] at this
      exact ⟨_, inr_injective this⟩
    have hWi := W_inj_of_surj (k := k) n a' c hWs
    have hlast := S_bij_of_W (k := k) n a' c hWs
    have hrest := ih a' fun B' hB' hdeg' => by
      obtain ⟨b, hb⟩ := h (B' * (X - C (inl c)))
        (by rw [isDual_iff] at hB' ⊢; rw [Polynomial.map_mul, hB', zero_mul])
        (by
          refine lt_of_le_of_lt (degree_mul_le _ _) ?_
          rcases eq_or_ne B' 0 with rfl | h0
          · rw [degree_zero, WithBot.bot_add]; exact WithBot.bot_lt_coe _
          · refine lt_of_le_of_lt (add_le_add le_rfl (degree_X_sub_C_le _)) ?_
            rw [degree_eq_natDegree h0] at hdeg' ⊢
            have : B'.natDegree < n := by exact_mod_cast hdeg'
            exact_mod_cast (by omega : B'.natDegree + 1 < n + 1))
      have hv := hval _ b hb
      rw [eval_mul_X_sub_C] at hv
      have hm : b (Fin.last n) = 0 := by
        have h1 : W n a' c (-b (Fin.last n)) = W n a' c 0 := by
          rw [map_zero]; exact inr_injective (hv.trans (by rw [inr_zero]))
        exact neg_eq_zero.1 (hWi h1)
      refine ⟨fun i => b i.castSucc, ?_⟩
      rw [P_succ, P_succ_zero, hm, inr_zero, C_0, mul_zero, sub_zero, ← add_mul, ← sub_eq_zero,
        ← sub_mul, (monic_X_sub_C _).mul_left_eq_zero_iff, sub_eq_zero] at hb
      exact hb
    intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.lastCases (fun hij => absurd hij (lt_irrefl _)) (fun i _ => ?_) i
      exact hlast i
    · refine Fin.lastCases (fun hij => ?_) (fun i hij => ?_) i
      · exact absurd hij (not_lt.2 (Fin.le_last _))
      · exact hrest i j (Fin.castSucc_lt_castSucc_iff.1 hij)

include k in
/-- **Criterion.** For finite-dimensional dual parts, the linear system arising from (11) is
(uniquely) solvable for every right hand side if and only if `x ↦ a_i x - x a_j` is bijective for
all `i < j`. -/
theorem solvable_iff (n : ℕ) (a : Fin n → R) :
    (∀ B : (TrivSqZeroExt R M)[X], IsDual B → B.degree < n →
      ∃ b : Fin n → M, (List.ofFn fun i => lin (a i) (b i)).prod =
        (List.ofFn fun i => lin (a i) (0 : M)).prod + B) ↔
    ∀ i j, i < j → Function.Bijective fun x : M => a i • x - op (a j) • x := by
  constructor
  · intro h i j hij
    rw [bij_iff]
    refine bij_of_solvable (k := k) n a (fun B hB hd => ?_) i j hij
    obtain ⟨b, hb⟩ := h B hB hd
    exact ⟨b, by rw [P_eq_prod, P_eq_prod]; exact hb⟩
  · intro h B hB hd
    exact (existsUnique_lift n a h B hB hd).exists

end

/-! ## Dual quaternions -/

section
open Quaternion

/-- For quaternions, `x ↦ a x - x b` is bijective exactly when `a` and `b` differ in real part or
in norm (that is, when they are not conjugate). -/
theorem quaternion_bij_iff (a b : ℍ[ℝ]) :
    Function.Bijective (fun x : ℍ[ℝ] => a * x - x * b) ↔ ¬ (a.re = b.re ∧ normSq a = normSq b) := by
  let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := LinearMap.mulLeft ℝ a - LinearMap.mulRight ℝ b
  have hL : ∀ x, L x = a * x - x * b := fun x => rfl
  have hbij : Function.Bijective (fun x : ℍ[ℝ] => a * x - x * b) ↔ Function.Injective L :=
    ⟨fun h => h.1, fun h => ⟨h, LinearMap.injective_iff_surjective.1 h⟩⟩
  rw [hbij, injective_iff_map_eq_zero]
  constructor
  · rintro hinj ⟨hre, hN⟩
    -- `a y - y (star b)` lies in the kernel
    have hker : ∀ y, a * y - y * star b = 0 := fun y => by
      refine hinj _ ?_
      rw [hL]
      have e1 : star b * b = ((normSq b : ℝ) : ℍ[ℝ]) := star_mul_self b
      have e2 : b + star b = ((2 * b.re : ℝ) : ℍ[ℝ]) := self_add_star' b
      have e3 : a + star a = ((2 * a.re : ℝ) : ℍ[ℝ]) := self_add_star' a
      have e4 : a * star a = ((normSq a : ℝ) : ℍ[ℝ]) := self_mul_star a
      have c1 : y * ((2 * b.re : ℝ) : ℍ[ℝ]) = ((2 * b.re : ℝ) : ℍ[ℝ]) * y :=
        (coe_commutes _ _).symm
      have c2 : y * ((normSq b : ℝ) : ℍ[ℝ]) = ((normSq b : ℝ) : ℍ[ℝ]) * y :=
        (coe_commutes _ _).symm
      calc a * (a * y - y * star b) - (a * y - y * star b) * b
          = a * a * y - a * (y * (b + star b)) + y * (star b * b) := by noncomm_ring
        _ = a * a * y - a * ((a + star a) * y) + (a * star a) * y := by
          rw [e1, e2, e3, e4, c1, c2, hre, hN]
        _ = 0 := by noncomm_ring
    have h1 := hker 1
    rw [mul_one, one_mul, sub_eq_zero] at h1
    -- then `a` is central, hence real, and `b = a`
    have hz : ∀ y, L y = 0 := by
      have hc : ∀ y, a * y = y * a := fun y => by
        have := hker y
        rwa [sub_eq_zero, ← h1] at this
      have hi := congrArg (fun q : ℍ[ℝ] => q.imK) (hc ⟨0, 1, 0, 0⟩)
      have hi' := congrArg (fun q : ℍ[ℝ] => q.imJ) (hc ⟨0, 1, 0, 0⟩)
      have hj := congrArg (fun q : ℍ[ℝ] => q.imK) (hc ⟨0, 0, 1, 0⟩)
      simp at hi hi' hj
      have a2 : a.imJ = 0 := by linarith
      have a3 : a.imK = 0 := by linarith
      have a1 : a.imI = 0 := by linarith
      have ha : star a = a := by
        ext <;> simp [a1, a2, a3]
      have hb : b = a := by rw [← ha, h1, star_star]
      intro y
      rw [hL, hb, hc, sub_self]
    have := hinj 1 (hz 1)
    exact one_ne_zero this
  · intro h x hx
    by_contra hx0
    rw [hL, sub_eq_zero] at hx
    refine h ?_
    have hbx : b = x⁻¹ * a * x := by
      rw [mul_assoc, hx, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
    constructor
    · have hr : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q => by
        simp only [re_mul]; ring
      rw [hbx, hr, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
    · rw [hbx, map_mul, map_mul, map_inv₀, mul_comm, ← mul_assoc,
        mul_inv_cancel₀ (normSq_ne_zero.2 hx0), one_mul]

/-- **Dual quaternion polynomials.** Let `A = (t - a₁) ⋯ (t - aₙ)` with quaternions `a_i`. Every
dual quaternion polynomial with primal part `A` lifts this factorization (and then uniquely) if and
only if no two of the `a_i` agree in real part and norm. -/
theorem dual_quaternion_iff (n : ℕ) (a : Fin n → ℍ[ℝ]) :
    (∀ B : (DualNumber ℍ[ℝ])[X], IsDual B → B.degree < n →
      ∃ b : Fin n → ℍ[ℝ], (List.ofFn fun i => lin (a i) (b i)).prod =
        (List.ofFn fun i => lin (a i) (0 : ℍ[ℝ])).prod + B) ↔
    ∀ i j, i < j → ¬ ((a i).re = (a j).re ∧ normSq (a i) = normSq (a j)) := by
  have h := solvable_iff (k := ℝ) (R := ℍ[ℝ]) (M := ℍ[ℝ]) n a
  refine h.trans (forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_)
  exact quaternion_bij_iff (a i) (a j)

end

/-! ## Clifford algebras with one null generator

In `Cl(p,q,1) = Cl(p,q,0) ⊕ ε Cl(p,q,0)` the null generator `ε` anticommutes with the other
generators, so `a ε = ε â` with `â` the grade involution, and
`(a + εb)(c + εd) = ac + ε(bc + âd)`. The bimodule of dual parts is `Cl(p,q,0)` with left action
`a • x = â x` and right action `x • c = x c`. -/

section
variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

/-- `R` as a bimodule with the left action twisted by `σ`. -/
def Tw (_σ : R →ₐ[k] R) : Type _ := R

instance (σ : R →ₐ[k] R) : AddCommGroup (Tw σ) := inferInstanceAs (AddCommGroup R)

instance (σ : R →ₐ[k] R) : Module k (Tw σ) := inferInstanceAs (Module k R)

instance (σ : R →ₐ[k] R) : Module R (Tw σ) := Module.compHom R (σ : R →+* R)

instance (σ : R →ₐ[k] R) : Module Rᵐᵒᵖ (Tw σ) := inferInstanceAs (Module Rᵐᵒᵖ R)

/-- The underlying element of `R`. -/
def Tw.val {σ : R →ₐ[k] R} (x : Tw σ) : R := x

theorem tw_smul (σ : R →ₐ[k] R) (a : R) (x : Tw σ) : (a • x).val = σ a * x.val := rfl

theorem tw_op_smul (σ : R →ₐ[k] R) (a : R) (x : Tw σ) : (op a • x).val = x.val * a := rfl

instance (σ : R →ₐ[k] R) : SMulCommClass R Rᵐᵒᵖ (Tw σ) where
  smul_comm a b x := (mul_assoc (σ a) x.val b.unop).symm

instance (σ : R →ₐ[k] R) : SMulCommClass R k (Tw σ) where
  smul_comm a r x := mul_smul_comm r (σ a) x.val

instance (σ : R →ₐ[k] R) : SMulCommClass Rᵐᵒᵖ k (Tw σ) where
  smul_comm a r x := smul_mul_assoc r x.val a.unop

instance (σ : R →ₐ[k] R) [FiniteDimensional k R] : FiniteDimensional k (Tw σ) :=
  inferInstanceAs (FiniteDimensional k R)

/-- The criterion for `(a + εb)(c + εd) = ac + ε(bc + σ(a)d)`. -/
theorem twisted_iff [FiniteDimensional k R] (σ : R →ₐ[k] R) (n : ℕ) (a : Fin n → R) :
    (∀ B : (TrivSqZeroExt R (Tw σ))[X], IsDual B → B.degree < n →
      ∃ b : Fin n → Tw σ, (List.ofFn fun i => lin (a i) (b i)).prod =
        (List.ofFn fun i => lin (a i) (0 : Tw σ)).prod + B) ↔
    ∀ i j, i < j → Function.Bijective fun x : R => σ (a i) * x - x * a j :=
  solvable_iff (k := k) (M := Tw σ) n a

/-- The criterion for Clifford algebras: `x ↦ â_i x - x a_j` must be bijective on `Cl(Q)` for all
`i < j`, where `â` is the grade involution. -/
theorem clifford_iff {V : Type*} [AddCommGroup V] [Module k V] (Q : QuadraticForm k V)
    [FiniteDimensional k (CliffordAlgebra Q)] (n : ℕ) (a : Fin n → CliffordAlgebra Q) :
    (∀ B : (TrivSqZeroExt (CliffordAlgebra Q) (Tw (CliffordAlgebra.involute (Q := Q))))[X],
      IsDual B → B.degree < n →
      ∃ b : Fin n → Tw (CliffordAlgebra.involute (Q := Q)),
        (List.ofFn fun i => lin (a i) (b i)).prod =
          (List.ofFn fun i => lin (a i) (0 : Tw (CliffordAlgebra.involute (Q := Q)))).prod + B) ↔
    ∀ i j, i < j → Function.Bijective fun x : CliffordAlgebra Q =>
      CliffordAlgebra.involute (a i) * x - x * a j :=
  twisted_iff CliffordAlgebra.involute n a

end

end DualFactor

#print axioms DualFactor.existsUnique_lift
#print axioms DualFactor.solvable_iff
#print axioms DualFactor.dual_quaternion_iff
#print axioms DualFactor.clifford_iff
