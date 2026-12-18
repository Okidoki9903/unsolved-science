import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace BoostingHadamard

section PartA
open Finset Polynomial


/-! ### Part A: character sums of `x ↦ Tr(u₀ x + ∑ uᵢ x^(2^i+1))` -/

/-- `(-1)^z` for `z : ZMod 2`, as a real number. -/
def sgn (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma sgn_one : sgn 1 = -1 := by simp [sgn]

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [sgn, h2]

lemma abs_sgn (x : ZMod 2) : |sgn x| = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp [sgn]

lemma sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgn_add, ih]

lemma sum_sgn_addHom {V : Type*} [AddCommGroup V] [Fintype V] (L : V →+ ZMod 2)
    (hL : ∃ a, L a ≠ 0) : ∑ x, sgn (L x) = 0 := by
  obtain ⟨a, ha⟩ := hL
  have ha1 : L a = 1 := (zmod2_cases _).resolve_left ha
  have h3 : ∑ x, sgn (L (x + a)) = ∑ x, sgn (L x) :=
    Equiv.sum_comp (Equiv.addRight a) fun x => sgn (L x)
  have h2 : ∑ x, sgn (L (x + a)) = -∑ x, sgn (L x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [map_add, sgn_add, ha1, sgn_one]; ring
  linarith

section Field

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]

/-- The trace to the prime field. -/
noncomputable def tr : F →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) F

omit [CharP F 2] in
lemma tr_frob (x : F) : tr (x ^ 2) = tr x := by
  have := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F) x
  simpa [tr, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using this

omit [CharP F 2] in
lemma tr_frob_pow (x : F) (j : ℕ) : tr (x ^ 2 ^ j) = tr x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, tr_frob, ih]

omit [CharP F 2] in
lemma tr_nondeg {a : F} (ha : a ≠ 0) : ∃ b, tr (a * b) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact ha ((traceForm_nondegenerate (ZMod 2) F).1 a fun b => hcon b)

variable {l : ℕ}

/-- The quadratic Boolean function `Tr(u₀ x + ∑ uᵢ x^(2^i+1))`. -/
noncomputable def Q (u : Fin (l + 1) → F) (x : F) : ZMod 2 :=
  tr (u 0 * x + ∑ i : Fin l, u i.succ * x ^ (2 ^ (i.val + 1) + 1))

/-- Its polarization, additive in `x`. -/
noncomputable def polar (u : Fin (l + 1) → F) (h : F) : F →+ ZMod 2 :=
  AddMonoidHom.mk'
    (fun x => tr (∑ i : Fin l, u i.succ * (x ^ 2 ^ (i.val + 1) * h + x * h ^ 2 ^ (i.val + 1))))
    (fun x y => by
      rw [← map_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_pow_char_pow]; ring)

omit [Fintype F] in
lemma Q_add (u : Fin (l + 1) → F) (x h : F) : Q u (x + h) = Q u x + Q u h + polar u h x := by
  simp only [Q, polar, AddMonoidHom.mk'_apply, ← map_add]
  congr 1
  have : ∀ i : Fin l, u i.succ * (x + h) ^ (2 ^ (i.val + 1) + 1)
      = u i.succ * x ^ (2 ^ (i.val + 1) + 1) + u i.succ * h ^ (2 ^ (i.val + 1) + 1)
        + u i.succ * (x ^ 2 ^ (i.val + 1) * h + x * h ^ 2 ^ (i.val + 1)) := by
    intro i
    rw [pow_succ, add_pow_char_pow]; ring
  simp only [this, Finset.sum_add_distrib]
  ring

/-- If the polarization at `h` vanishes, `h` is a root of this polynomial. -/
noncomputable def P (u : Fin (l + 1) → F) : F[X] :=
  ∑ i : Fin l, (C (u i.succ ^ 2 ^ (l - (i.val + 1))) * X ^ 2 ^ (l - (i.val + 1))
    + C (u i.succ ^ 2 ^ l) * X ^ 2 ^ (l + (i.val + 1)))

lemma polar_eq (u : Fin (l + 1) → F) (h x : F) :
    polar u h x = tr ((P u).eval h * x ^ 2 ^ l) := by
  simp only [polar, P, AddMonoidHom.mk'_apply, ← coe_evalRingHom, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [mul_add, map_add, ← tr_frob_pow (u i.succ * (x ^ 2 ^ (i.val + 1) * h)) (l - (i.val + 1)),
    ← tr_frob_pow (u i.succ * (x * h ^ 2 ^ (i.val + 1))) l, ← map_add]
  congr 1
  simp only [coe_evalRingHom, eval_add, eval_mul, eval_C, eval_pow, eval_X, mul_pow, ← pow_mul, ← pow_add]
  rw [show i.val + 1 + (l - (i.val + 1)) = l by omega, show i.val + 1 + l = l + (i.val + 1) by omega]
  ring

omit [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] in
lemma P_ne_zero (u : Fin (l + 1) → F) (i : Fin l) (hi : u i.succ ≠ 0) : P u ≠ 0 := by
  intro h0
  have hc : (P u).coeff (2 ^ (l + (i.val + 1))) = u i.succ ^ 2 ^ l := by
    rw [P, ← lcoeff_apply, map_sum, Finset.sum_eq_single i]
    · have h1 : (2:ℕ) ^ (l + (i.val + 1)) ≠ 2 ^ (l - (i.val + 1)) := fun h => by
        have := Nat.pow_right_injective (le_refl 2) h; omega
      rw [lcoeff_apply, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
      simp [h1]
    · intro j _ hj
      have h1 : (2:ℕ) ^ (l + (i.val + 1)) ≠ 2 ^ (l - (j.val + 1)) := fun h => by
        have := Nat.pow_right_injective (le_refl 2) h; omega
      have h2 : (2:ℕ) ^ (l + (i.val + 1)) ≠ 2 ^ (l + (j.val + 1)) := fun h => by
        have := Nat.pow_right_injective (le_refl 2) h
        exact hj (Fin.ext (by omega))
      rw [lcoeff_apply, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
      simp [h1, h2]
    · simp
  rw [h0, coeff_zero] at hc
  exact pow_ne_zero _ hi hc.symm

omit [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] in
lemma P_natDegree (u : Fin (l + 1) → F) : (P u).natDegree ≤ 2 ^ (2 * l) := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  have hi := i.isLt
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **Character sum bound** (elementary, no Weil bound needed). -/
theorem sum_sgn_Q_sq_le (u : Fin (l + 1) → F) (hu : u ≠ 0) :
    (∑ x, sgn (Q u x)) ^ 2 ≤ (Fintype.card F : ℝ) * 2 ^ (2 * l) := by
  classical
  by_cases hall : ∀ i : Fin l, u i.succ = 0
  · have hu0 : u 0 ≠ 0 := by
      intro h0
      exact hu (funext fun i => by refine Fin.cases h0 (fun j => hall j) i)
    have : ∑ x, sgn (Q u x) = 0 := by
      have hL := sum_sgn_addHom (V := F)
        ((tr (F := F)).toAddMonoidHom.comp (AddMonoidHom.mulLeft (u 0))) (tr_nondeg hu0)
      rw [← hL]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Q, hall]
    rw [this, sq, zero_mul]; positivity
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have h1 : (∑ x, sgn (Q u x)) ^ 2 = ∑ h, sgn (Q u h) * ∑ x, sgn (polar u h x) := by
      have e1 : (∑ x, sgn (Q u x)) ^ 2 = ∑ x, ∑ h, sgn (Q u x) * sgn (Q u (x + h)) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact (Equiv.sum_comp (Equiv.addLeft x) fun y => sgn (Q u x) * sgn (Q u y)).symm
      rw [e1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Q_add, sgn_add, sgn_add]
      have : sgn (Q u x) * sgn (Q u x) = 1 := by
        rw [← sgn_add, CharTwo.add_self_eq_zero, sgn_zero]
      linear_combination (sgn (Q u h) * sgn (polar u h x)) * this
    rw [h1]
    have h2 : ∀ h : F, sgn (Q u h) * ∑ x, sgn (polar u h x)
        ≤ if h ∈ (P u).roots.toFinset then (Fintype.card F : ℝ) else 0 := by
      intro h
      split_ifs with hm
      · refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_sgn, one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp [abs_sgn]
      · have hne : (P u).eval h ≠ 0 := by
          intro h0
          exact hm (Multiset.mem_toFinset.2 ((mem_roots (P_ne_zero u i hi)).2 h0))
        obtain ⟨b, hb⟩ := tr_nondeg hne
        have hsurj : Function.Surjective fun x : F => x ^ 2 ^ l :=
          (Finite.injective_iff_surjective).1 (iterateFrobenius F 2 l).injective
        obtain ⟨a, ha⟩ := hsurj b
        have ha' : a ^ 2 ^ l = b := ha
        rw [sum_sgn_addHom (polar u h) ⟨a, by rw [polar_eq, ha']; exact hb⟩, mul_zero]
    refine (Finset.sum_le_sum fun h _ => h2 h).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    have hc : #(P u).roots.toFinset ≤ 2 ^ (2 * l) :=
      ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans (P_natDegree u)
    exact_mod_cast hc

end Field


end PartA

open Finset


/-! ### Part B: a random sign matrix beats the bound `3/√t` on every sparse signed vector -/

/-- The sign of a bit. -/
def sb (e : Bool) : ℝ := if e then 1 else -1

lemma sb_not (e : Bool) : sb (!e) = -sb e := by cases e <;> simp [sb]

lemma abs_sb (e : Bool) : |sb e| = 1 := by cases e <;> simp [sb]

/-- Sum over `Fin (s+1) → Bool` split off the first bit. -/
lemma sum_cons {s : ℕ} (f : (Fin (s + 1) → Bool) → ℝ) :
    ∑ e, f e = ∑ e' : Fin s → Bool, (f (Fin.cons true e') + f (Fin.cons false e')) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (s + 1) => Bool) f, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  rfl

lemma lin_cons {s : ℕ} (b : Fin (s + 1) → ℝ) (x : Bool) (e : Fin s → Bool) :
    ∑ i, b i * sb ((Fin.cons x e : Fin (s + 1) → Bool) i)
      = b 0 * sb x + ∑ i : Fin s, b i.succ * sb (e i) := by
  rw [Fin.sum_univ_succ]; simp

lemma moment2 (s : ℕ) (b : Fin s → ℝ) :
    ∑ e : Fin s → Bool, (∑ i, b i * sb (e i)) ^ 2 = 2 ^ s * ∑ i, b i ^ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_cons]
    simp only [lin_cons]
    have : ∀ e : Fin s → Bool,
        (b 0 * sb true + ∑ i : Fin s, b i.succ * sb (e i)) ^ 2
          + (b 0 * sb false + ∑ i : Fin s, b i.succ * sb (e i)) ^ 2
        = 2 * (∑ i : Fin s, b i.succ * sb (e i)) ^ 2 + 2 * b 0 ^ 2 := by
      intro e; simp only [sb]; norm_num; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, ih fun i => b i.succ]
    rw [Fin.sum_univ_succ]
    simp
    ring

lemma moment4 (s : ℕ) (b : Fin s → ℝ) :
    ∑ e : Fin s → Bool, (∑ i, b i * sb (e i)) ^ 4 ≤ 2 ^ s * (3 * (∑ i, b i ^ 2) ^ 2) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_cons]
    simp only [lin_cons]
    have : ∀ e : Fin s → Bool,
        (b 0 * sb true + ∑ i : Fin s, b i.succ * sb (e i)) ^ 4
          + (b 0 * sb false + ∑ i : Fin s, b i.succ * sb (e i)) ^ 4
        = 2 * (∑ i : Fin s, b i.succ * sb (e i)) ^ 4
          + 12 * b 0 ^ 2 * (∑ i : Fin s, b i.succ * sb (e i)) ^ 2 + 2 * b 0 ^ 4 := by
      intro e; simp only [sb]; norm_num; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, moment2 s fun i => b i.succ]
    have h4 := ih fun i => b i.succ
    rw [Fin.sum_univ_succ]
    have hcard : #(univ : Finset (Fin s → Bool)) = 2 ^ s := by simp
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    push_cast
    have hb : (0:ℝ) ≤ 2 ^ s * b 0 ^ 4 := by positivity
    have e1 : (2:ℝ) ^ (s + 1) = 2 * 2 ^ s := by ring
    rw [e1]
    nlinarith [h4, hb]

/-- One block: with probability at least `1/10` a signed sum reaches half its ℓ₂ norm. -/
lemma block (s : ℕ) (b : Fin s → ℝ) :
    (2:ℝ) ^ s ≤ 10 * (#{e : Fin s → Bool | Real.sqrt (∑ i, b i ^ 2) / 2 ≤ ∑ i, b i * sb (e i)} : ℝ) := by
  set σ2 : ℝ := ∑ i, b i ^ 2 with hσ2
  have hσ0 : 0 ≤ σ2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  set Y : (Fin s → Bool) → ℝ := fun e => ∑ i, b i * sb (e i) with hY
  set A := #{e : Fin s → Bool | Real.sqrt σ2 / 2 ≤ Y e} with hA
  have hneg : ∀ e : Fin s → Bool, Y (fun i => !(e i)) = -Y e := by
    intro e; simp [hY, sb_not, Finset.sum_neg_distrib]
  have hsymm : #{e : Fin s → Bool | Real.sqrt σ2 / 2 ≤ -Y e} = A := by
    rw [hA]
    refine Finset.card_bij (fun e _ => fun i => !(e i)) ?_ ?_ ?_
    · intro e he
      simpa [hneg] using he
    · intro e _ e' _ h
      funext i
      have := congrFun h i
      simpa using this
    · intro e he
      refine ⟨fun i => !(e i), ?_, by funext i; simp⟩
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      rw [hneg, neg_neg]; exact he
  have habs : (#{e : Fin s → Bool | σ2 / 4 ≤ Y e ^ 2} : ℝ) ≤ 2 * A := by
    have hsub : ({e : Fin s → Bool | σ2 / 4 ≤ Y e ^ 2} : Finset _)
        ⊆ ({e : Fin s → Bool | Real.sqrt σ2 / 2 ≤ Y e} : Finset _)
          ∪ ({e : Fin s → Bool | Real.sqrt σ2 / 2 ≤ -Y e} : Finset _) := by
      intro e he
      simp only [mem_filter, mem_univ, true_and, mem_union] at he ⊢
      have h1 : Real.sqrt σ2 / 2 ≤ |Y e| := by
        rw [show Real.sqrt σ2 / 2 = Real.sqrt (σ2 / 4) by
          rw [Real.sqrt_div hσ0, show (4:ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)], ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt he
      exact le_abs.1 h1
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hsymm, ← hA] at this
    have h2 : (#{e : Fin s → Bool | σ2 / 4 ≤ Y e ^ 2} : ℝ) ≤ (A + A : ℕ) := by exact_mod_cast this
    push_cast at h2; linarith
  rcases hσ0.eq_or_lt with h0 | hpos
  · have hall : #{e : Fin s → Bool | σ2 / 4 ≤ Y e ^ 2} = 2 ^ s := by
      rw [Finset.filter_true_of_mem]
      · simp
      · intro e _; rw [← h0]; simpa using sq_nonneg (Y e)
    rw [hall] at habs
    push_cast at habs
    have : (0:ℝ) ≤ A := Nat.cast_nonneg _
    linarith
  · have hpt : ∀ e : Fin s → Bool,
        (1/2) * (Y e ^ 2 - σ2 / 4) * σ2 - (1/16) * (Y e ^ 2 - σ2 / 4) ^ 2
          ≤ if σ2 / 4 ≤ Y e ^ 2 then σ2 ^ 2 else 0 := by
      intro e
      split_ifs with h
      · nlinarith [sq_nonneg ((1/4) * (Y e ^ 2 - σ2 / 4) - σ2)]
      · have h' : Y e ^ 2 - σ2 / 4 ≤ 0 := by linarith
        nlinarith [sq_nonneg (Y e ^ 2 - σ2 / 4), mul_nonneg hσ0 (neg_nonneg.2 h')]
    have hsum := Finset.sum_le_sum fun e (_ : e ∈ (univ : Finset (Fin s → Bool))) => hpt e
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
    have hexp : ∑ e : Fin s → Bool, ((1/2) * (Y e ^ 2 - σ2 / 4) * σ2
          - (1/16) * (Y e ^ 2 - σ2 / 4) ^ 2)
        = (1/2 * σ2 + 1/32 * σ2) * ∑ e : Fin s → Bool, Y e ^ 2
          - (1/16) * ∑ e : Fin s → Bool, Y e ^ 4 - 2 ^ s * (σ2 ^ 2 / 8 + σ2 ^ 2 / 256) := by
      rw [Finset.mul_sum univ (fun e : Fin s → Bool => Y e ^ 2),
        Finset.mul_sum univ (fun e : Fin s → Bool => Y e ^ 4), ← Finset.sum_sub_distrib]
      have hc : (2:ℝ) ^ s * (σ2 ^ 2 / 8 + σ2 ^ 2 / 256)
          = ∑ _e : Fin s → Bool, (σ2 ^ 2 / 8 + σ2 ^ 2 / 256) := by
        simp [mul_add]
      rw [hc, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    have m2 : ∑ e : Fin s → Bool, Y e ^ 2 = 2 ^ s * σ2 := moment2 s b
    have m4 : ∑ e : Fin s → Bool, Y e ^ 4 ≤ 2 ^ s * (3 * σ2 ^ 2) := moment4 s b
    rw [hexp, m2] at hsum
    have hp : (0:ℝ) < 2 ^ s := by positivity
    have hs2 : 0 < σ2 ^ 2 := by positivity
    have key : (2:ℝ) ^ s * σ2 ^ 2 ≤ 5 * (#{e : Fin s → Bool | σ2 / 4 ≤ Y e ^ 2} : ℝ) * σ2 ^ 2 := by
      nlinarith [mul_pos hp hs2]
    have := le_of_mul_le_mul_right key hs2
    linarith

/-- Independent blocks. -/
lemma blocks (B s : ℕ) (a : Fin B × Fin s → ℝ) :
    (2:ℝ) ^ (B * s) ≤ 10 ^ B * (#{e : Fin B × Fin s → Bool |
      (∑ j, |a j|) / (2 * Real.sqrt s) ≤ ∑ j, a j * sb (e j)} : ℝ) := by
  set S : Fin B → Finset (Fin s → Bool) := fun β =>
    {e : Fin s → Bool | Real.sqrt (∑ i, a (β, i) ^ 2) / 2 ≤ ∑ i, a (β, i) * sb (e i)} with hS
  have hprod : (2:ℝ) ^ (B * s) ≤ 10 ^ B * ∏ β, (#(S β) : ℝ) := by
    have h1 : ∏ _β : Fin B, (2:ℝ) ^ s ≤ ∏ β, (10 * (#(S β) : ℝ)) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun β _ => block s fun i => a (β, i)
    rw [Finset.prod_mul_distrib] at h1
    simpa [← pow_mul, mul_comm B s] using h1
  refine hprod.trans ?_
  gcongr
  have hcard : (∏ β, (#(S β) : ℝ)) = (#(Fintype.piFinset S) : ℝ) := by
    rw [Fintype.card_piFinset]; push_cast; rfl
  rw [hcard]
  have hle : #(Fintype.piFinset S) ≤ #{e : Fin B × Fin s → Bool |
      (∑ j, |a j|) / (2 * Real.sqrt s) ≤ ∑ j, a j * sb (e j)} := by
    refine Finset.card_le_card_of_injOn (fun f j => f j.1 j.2) ?_ ?_
    · intro f hf
      have hf' : ∀ β, f β ∈ S β := by simpa using hf
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_div]
      refine Finset.sum_le_sum fun β _ => ?_
      have hβ : Real.sqrt (∑ i, a (β, i) ^ 2) / 2 ≤ ∑ i, a (β, i) * sb (f β i) := by
        have := hf' β
        simpa [hS] using this
      refine le_trans ?_ hβ
      have hcs : (∑ i, |a (β, i)|) ^ 2 ≤ (s:ℝ) * ∑ i, a (β, i) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin s))) (f := fun i => |a (β, i)|)
        simpa using this
      have h2 : ∑ i, |a (β, i)| ≤ Real.sqrt s * Real.sqrt (∑ i, a (β, i) ^ 2) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg s)]
        exact Real.le_sqrt_of_sq_le hcs
      rcases Nat.eq_zero_or_pos s with h0 | hp
      · subst h0; simp
      · have hsp : 0 < Real.sqrt s := Real.sqrt_pos.2 (by exact_mod_cast hp)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    · intro f _ g _ h
      funext β i
      exact congrFun h (β, i)
  exact_mod_cast hle

/-- Restricting a uniformly random bit string to distinct coordinates gives a uniform string. -/
lemma card_restrict {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : α → β) (hT : Function.Injective T) (p : (α → Bool) → Prop) [DecidablePred p] :
    (#{f : β → Bool | p (fun a => f (T a))} : ℝ) * 2 ^ Fintype.card α
      = #{g : α → Bool | p g} * 2 ^ Fintype.card β := by
  classical
  let γ := {b : β // b ∉ Set.range T}
  let e : α ⊕ γ ≃ β := (Equiv.sumCongr (Equiv.ofInjective T hT) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range T))
  have he : ∀ a, e (Sum.inl a) = T a := fun a => rfl
  let E : (β → Bool) ≃ (α → Bool) × (γ → Bool) :=
    (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow α γ Bool)
  have hE : ∀ f, (E f).1 = fun a => f (T a) := fun f => rfl
  have h1 : #{f : β → Bool | p (fun a => f (T a))}
      = #(({g : α → Bool | p g} : Finset _) ×ˢ (univ : Finset (γ → Bool))) := by
    refine Finset.card_equiv E fun f => ?_
    simp [hE]
  have hcard : Fintype.card β = Fintype.card α + Fintype.card γ := by
    rw [← Fintype.card_sum]; exact (Fintype.card_congr e).symm
  rw [h1, Finset.card_product, hcard, pow_add]
  simp
  ring

/-- Union bound: some `N × n` bit matrix is good for all injective `T` and all integer vectors. -/
lemma exists_good (B s n N K : ℕ) (θ : ℝ)
    (hcount : ((n ^ (B * s) * (2 * K + 1) ^ (B * s) : ℕ) : ℝ) * (1 - (1/10 : ℝ) ^ B) ^ N < 1) :
    ∃ V : Fin N → Fin n → Bool, ∀ T : Fin B × Fin s → Fin n, Function.Injective T →
      ∀ c : Fin B × Fin s → Fin (2 * K + 1),
        θ ≤ (∑ j, |((c j : ℕ) : ℝ) - K|) / (2 * Real.sqrt s) →
        ∃ r, θ ≤ ∑ j, (((c j : ℕ) : ℝ) - K) * sb (V r (T j)) := by
  classical
  let J := (Fin B × Fin s → Fin n) × (Fin B × Fin s → Fin (2 * K + 1))
  let ok : J → Prop := fun j => Function.Injective j.1 ∧
    θ ≤ (∑ i, |((j.2 i : ℕ) : ℝ) - K|) / (2 * Real.sqrt s)
  let badrow : J → Finset (Fin n → Bool) := fun j =>
    {f | ¬ θ ≤ ∑ i, (((j.2 i : ℕ) : ℝ) - K) * sb (f (j.1 i))}
  let bad : J → Finset (Fin N → Fin n → Bool) := fun j => Fintype.piFinset fun _ => badrow j
  have hq : (0:ℝ) ≤ 1 - (1/10 : ℝ) ^ B := by
    have : (1/10 : ℝ) ^ B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hbadrow : ∀ j, ok j → (#(badrow j) : ℝ) ≤ (1 - (1/10 : ℝ) ^ B) * 2 ^ n := by
    intro j hj
    have hb := blocks B s fun i => ((j.2 i : ℕ) : ℝ) - K
    have hr := card_restrict j.1 hj.1 fun g : Fin B × Fin s → Bool =>
      (∑ i, |((j.2 i : ℕ) : ℝ) - K|) / (2 * Real.sqrt s)
        ≤ ∑ i, (((j.2 i : ℕ) : ℝ) - K) * sb (g i)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hr
    set G : ℝ := (#{f : Fin n → Bool | (∑ i, |((j.2 i : ℕ) : ℝ) - K|) / (2 * Real.sqrt s)
        ≤ ∑ i, (((j.2 i : ℕ) : ℝ) - K) * sb (f (j.1 i))} : ℝ) with hG
    have hp : (0:ℝ) < 2 ^ (B * s) := by positivity
    have hG1 : (2:ℝ) ^ n ≤ 10 ^ B * G := by
      have h3 : (2:ℝ) ^ (B * s) * 2 ^ n ≤ (10 ^ B * G) * 2 ^ (B * s) := by
        have := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 2 ^ n)
        calc (2:ℝ) ^ (B * s) * 2 ^ n ≤ _ := this
          _ = 10 ^ B * (G * 2 ^ (B * s)) := by rw [hr]; ring
          _ = _ := by ring
      rw [mul_comm] at h3
      exact le_of_mul_le_mul_right h3 hp
    have hsplit : (#(badrow j) : ℝ) + G ≤ 2 ^ n := by
      have h4 : #(badrow j) + #{f : Fin n → Bool |
          (∑ i, |((j.2 i : ℕ) : ℝ) - K|) / (2 * Real.sqrt s)
            ≤ ∑ i, (((j.2 i : ℕ) : ℝ) - K) * sb (f (j.1 i))} ≤ 2 ^ n := by
        have hdisj : Disjoint (badrow j) ({f : Fin n → Bool |
          (∑ i, |((j.2 i : ℕ) : ℝ) - K|) / (2 * Real.sqrt s)
            ≤ ∑ i, (((j.2 i : ℕ) : ℝ) - K) * sb (f (j.1 i))} : Finset _) := by
          rw [Finset.disjoint_left]
          intro f hf hf'
          simp only [badrow, mem_filter, mem_univ, true_and] at hf hf'
          exact hf (hj.2.trans hf')
        rw [← Finset.card_union_of_disjoint hdisj]
        refine (Finset.card_le_univ _).trans ?_
        simp
      calc (#(badrow j) : ℝ) + G = ((#(badrow j) + #{f : Fin n → Bool |
          (∑ i, |((j.2 i : ℕ) : ℝ) - K|) / (2 * Real.sqrt s)
            ≤ ∑ i, (((j.2 i : ℕ) : ℝ) - K) * sb (f (j.1 i))} : ℕ) : ℝ) := by rw [Nat.cast_add]
        _ ≤ ((2 ^ n : ℕ) : ℝ) := Nat.cast_le.2 h4
        _ = 2 ^ n := by rw [Nat.cast_pow, Nat.cast_ofNat]
    have h10 : (1/10 : ℝ) ^ B * 2 ^ n ≤ G := by
      have h5 : (0:ℝ) < 10 ^ B := by positivity
      rw [one_div, inv_pow, inv_mul_le_iff₀ h5]
      exact hG1
    linarith
  have hunion : (#((univ.filter ok).biUnion bad) : ℝ) < 2 ^ (n * N) := by
    have h1 : #((univ.filter ok).biUnion bad) ≤ ∑ j ∈ univ.filter ok, #(bad j) :=
      Finset.card_biUnion_le
    have h2 : ((∑ j ∈ univ.filter ok, #(bad j) : ℕ) : ℝ)
        ≤ ∑ _j ∈ univ.filter ok, ((1 - (1/10 : ℝ) ^ B) * 2 ^ n) ^ N := by
      push_cast
      refine Finset.sum_le_sum fun j hj => ?_
      have : #(bad j) = #(badrow j) ^ N := by simp [bad, Fintype.card_piFinset]
      rw [this]; push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hbadrow j (by simpa using hj)) N
    have h3 : (#(univ.filter ok) : ℝ) ≤ ((n ^ (B * s) * (2 * K + 1) ^ (B * s) : ℕ) : ℝ) := by
      have : #(univ.filter ok) ≤ Fintype.card J := Finset.card_le_univ _
      have hJ : Fintype.card J = n ^ (B * s) * (2 * K + 1) ^ (B * s) := by simp [J]
      rw [hJ] at this
      exact_mod_cast this
    have hp : (0:ℝ) < 2 ^ (n * N) := by positivity
    calc (#((univ.filter ok).biUnion bad) : ℝ)
        ≤ ((∑ j ∈ univ.filter ok, #(bad j) : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2
      _ = #(univ.filter ok) * ((1 - (1/10 : ℝ) ^ B) ^ N * 2 ^ (n * N)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_pow, ← pow_mul]
      _ ≤ ((n ^ (B * s) * (2 * K + 1) ^ (B * s) : ℕ) : ℝ)
            * ((1 - (1/10 : ℝ) ^ B) ^ N * 2 ^ (n * N)) := by
          gcongr
      _ = (((n ^ (B * s) * (2 * K + 1) ^ (B * s) : ℕ) : ℝ) * (1 - (1/10 : ℝ) ^ B) ^ N)
            * 2 ^ (n * N) := by ring
      _ < 1 * 2 ^ (n * N) := mul_lt_mul_of_pos_right hcount hp
      _ = 2 ^ (n * N) := one_mul _
  have hex : ∃ V : Fin N → Fin n → Bool, V ∉ (univ.filter ok).biUnion bad := by
    by_contra hcon
    push Not at hcon
    have : (univ.filter ok).biUnion bad = univ := Finset.eq_univ_iff_forall.2 hcon
    rw [this] at hunion
    simp [← pow_mul] at hunion
  obtain ⟨V, hV⟩ := hex
  refine ⟨V, fun T hT c hc => ?_⟩
  by_contra hcon
  push Not at hcon
  refine hV (Finset.mem_biUnion.2 ⟨(T, c), ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and]
    exact ⟨hT, hc⟩
  · simp only [bad, Fintype.mem_piFinset, badrow, mem_filter, mem_univ, true_and]
    intro r
    exact not_le.2 (hcon r)

/-! ### Definitions of the source -/

/-- Number of bit positions `i < k` where both `r` and `c` have a `1`. -/
def commonOnes (k r c : ℕ) : ℕ := #{i : Fin k | r.testBit i = true ∧ c.testBit i = true}

/-- The Sylvester Hadamard matrix of order `n = 2 ^ k`. -/
def sylvester (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ :=
  fun r c => (-1) ^ commonOnes k r c

/-- `Ĥ`: the Sylvester matrix "with first row removed". -/
def hhat (k : ℕ) : Matrix (Fin (2 ^ k - 1)) (Fin (2 ^ k)) ℝ :=
  fun i c => sylvester k ⟨i.val + 1, by have := i.isLt; omega⟩ c

/-- The probability simplex. -/
def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- Equation (1): `val(G) = max_{w ∈ S} min_r [G w]_r`. -/
noncomputable def val {ρ ι : Type*} [Fintype ι] (G : Matrix ρ ι ℝ) : ℝ :=
  ⨆ w : simplex ι, ⨅ r, G.mulVec w.1 r

/-- `val_D(U)`: the value of `U` stacked on `-U`. -/
noncomputable def valD {ρ ι : Type*} [Fintype ι] (U : Matrix ρ ι ℝ) : ℝ :=
  val (Matrix.fromRows U (-U))

/-- `max_{U_t} val_D(U_t)` over all sub-matrices of `t` (distinct) columns. -/
noncomputable def maxValD {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) : ℝ :=
  ⨆ S : {S : Finset (Fin n) // #S = t}, valD (U.submatrix id fun c : S.1 => c.1)

/-- Conjecture 1 of the source, for the Sylvester matrices. -/
def Conjecture1 : Prop :=
  ∃ c c' : ℝ, 0 < c ∧ c < 1 ∧ 0 < c' ∧ c' < 1 ∧ ∃ n₀ : ℕ, ∀ k : ℕ, n₀ ≤ 2 ^ k →
    ∀ t : ℕ, Real.log (2 ^ k) ≤ t → (t : ℝ) ≤ c * 2 ^ k →
      c' * √(Real.log (2 ^ k) / t) ≤ valD (hhat k) - maxValD (hhat k) t

/-- Conjecture 2 of the source at order `n = 2 ^ k`, for the Sylvester matrix. -/
def Conjecture2 (k : ℕ) : Prop :=
  ∀ U : Matrix (Fin (2 ^ k - 1)) (Fin (2 ^ k)) ℝ, (∀ i j, U i j = 1 ∨ U i j = -1) →
    valD U = 0 → ∀ t : ℕ, 1 ≤ t → t ≤ 2 ^ k → maxValD (hhat k) t ≤ maxValD U t

/-! ### Game values -/

section Values

variable {m ι : Type*} [Fintype ι] [Finite m] [Nonempty m]

omit [Nonempty m] in
lemma inf_le_neg_abs (U : Matrix m ι ℝ) (w : ι → ℝ) (r : m) :
    ⨅ ρ, (Matrix.fromRows U (-U)).mulVec w ρ ≤ -|U.mulVec w r| := by
  have hb : BddBelow (Set.range fun ρ => (Matrix.fromRows U (-U)).mulVec w ρ) :=
    (Set.finite_range _).bddBelow
  have h1 := ciInf_le hb (Sum.inl r)
  have h2 := ciInf_le hb (Sum.inr r)
  simp only [Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr, Matrix.neg_mulVec,
    Pi.neg_apply] at h1 h2
  simp only [Matrix.fromRows_mulVec, Matrix.neg_mulVec]
  rcases abs_cases (U.mulVec w r) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

lemma valD_bdd (U : Matrix m ι ℝ) :
    BddAbove (Set.range fun w : simplex ι =>
      ⨅ ρ, (Matrix.fromRows U (-U)).mulVec w.1 ρ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨r⟩ := (inferInstance : Nonempty m)
  exact (inf_le_neg_abs U w.1 r).trans (neg_nonpos.2 (abs_nonneg _))

lemma valD_ge (U : Matrix m ι ℝ) {w : ι → ℝ} (hw : w ∈ simplex ι) {ε : ℝ}
    (h : ∀ r, |U.mulVec w r| ≤ ε) : -ε ≤ valD U := by
  refine le_ciSup_of_le (valD_bdd U) ⟨w, hw⟩ (le_ciInf fun ρ => ?_)
  rcases ρ with r | r
  · simpa using (abs_le.1 (h r)).1
  · simpa [Matrix.neg_mulVec] using (abs_le.1 (h r)).2

omit [Nonempty m] in
lemma valD_le [Nonempty (simplex ι)] (U : Matrix m ι ℝ) {ε : ℝ}
    (h : ∀ w ∈ simplex ι, ∃ r, ε ≤ |U.mulVec w r|) : valD U ≤ -ε := by
  refine ciSup_le fun w => ?_
  obtain ⟨r, hr⟩ := h w.1 w.2
  exact (inf_le_neg_abs U w.1 r).trans (neg_le_neg hr)

lemma valD_nonpos [Nonempty (simplex ι)] (U : Matrix m ι ℝ) : valD U ≤ 0 := by
  have := valD_le U (ε := 0) fun w _ => by
    obtain ⟨r⟩ := (inferInstance : Nonempty m)
    exact ⟨r, abs_nonneg _⟩
  simpa using this

end Values

lemma nonempty_simplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Nonempty (simplex ι) := 
  ⟨⟨Pi.single i 1, fun j => by by_cases h : j = i <;> simp [h], by simp⟩⟩

lemma exists_sup {n t : ℕ} {s : Finset (Fin n)} (hs : #s ≤ t) (ht : t ≤ n) :
    ∃ S : Finset (Fin n), s ⊆ S ∧ #S = t := by
  obtain ⟨S, h1, -, h3⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
    (by simpa using ht)
  exact ⟨S, h1, h3⟩

lemma sum_ext_zero {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) (hf : ∀ c, c ∉ S → f c = 0) :
    ∑ c, f c = ∑ x : S, f x.1 := by
  rw [Finset.sum_coe_sort S f]
  exact (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => hf c hc).symm

/-- A weight vector with at most `t` nonzero entries bounds the best `t`-column value below. -/
lemma maxValD_ge {m n : ℕ} (hm : 0 < m) (U : Matrix (Fin m) (Fin n) ℝ) {t : ℕ} (ht : t ≤ n)
    {w : Fin n → ℝ} (hw : w ∈ simplex (Fin n)) (hs : #{c | w c ≠ 0} ≤ t) {ε : ℝ}
    (h : ∀ r, |∑ c, U r c * w c| ≤ ε) : -ε ≤ maxValD U t := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨S, hS, hSt⟩ := exists_sup hs ht
  have hout : ∀ c, c ∉ S → w c = 0 := by
    intro c hc
    by_contra h0
    exact hc (hS (by simpa using h0))
  refine le_ciSup_of_le (Set.finite_range _).bddAbove ⟨S, hSt⟩ ?_
  refine valD_ge _ (w := fun x : S => w x.1) ⟨fun x => hw.1 x.1, ?_⟩ fun r => ?_
  · rw [← sum_ext_zero S w hout]; exact hw.2
  · have : (U.submatrix id fun c : S => c.1).mulVec (fun x : S => w x.1) r = ∑ c, U r c * w c := by
      rw [sum_ext_zero S (fun c => U r c * w c) fun c hc => by rw [hout c hc, mul_zero]]
      rfl
    rw [this]; exact h r

/-- If every weight vector with at most `t` nonzero entries leaves a large entry, the best
`t`-column value is small. -/
lemma maxValD_le {m n : ℕ} (hm : 0 < m) (U : Matrix (Fin m) (Fin n) ℝ) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ n) {ε : ℝ}
    (h : ∀ w ∈ simplex (Fin n), #{c | w c ≠ 0} ≤ t → ∃ r, ε ≤ |∑ c, U r c * w c|) :
    maxValD U t ≤ -ε := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨S₀, -, hS₀⟩ := exists_sup
    (s := (∅ : Finset (Fin n))) (t := t) (by simp) ht
  have : Nonempty {S : Finset (Fin n) // #S = t} := ⟨⟨S₀, hS₀⟩⟩
  refine ciSup_le fun S => ?_
  obtain ⟨S, hS⟩ := S
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x₀, hx₀⟩ := hne
  have := nonempty_simplex (⟨x₀, hx₀⟩ : S)
  refine valD_le _ fun w hw => ?_
  let w' : Fin n → ℝ := fun c => if hc : c ∈ S then w ⟨c, hc⟩ else 0
  have hin : ∀ x : S, w' x.1 = w x := fun x => by simp [w']
  have hout : ∀ c, c ∉ S → w' c = 0 := fun c hc => by simp [w', hc]
  have hw' : w' ∈ simplex (Fin n) := by
    refine ⟨fun c => ?_, ?_⟩
    · by_cases hc : c ∈ S
      · simpa [w', hc] using hw.1 ⟨c, hc⟩
      · exact (hout c hc).ge
    · rw [sum_ext_zero S w' hout]
      simp only [hin]; exact hw.2
  have hs' : #{c | w' c ≠ 0} ≤ t := by
    rw [← hS]
    refine Finset.card_le_card fun c hc => ?_
    by_contra hcS
    exact (by simpa using hc : w' c ≠ 0) (hout c hcS)
  obtain ⟨r, hr⟩ := h w' hw' hs'
  refine ⟨r, hr.trans (le_of_eq ?_)⟩
  rw [sum_ext_zero S (fun c => U r c * w' c) fun c hc => by rw [hout c hc, mul_zero]]
  simp only [hin]
  rfl

/-! ### The Sylvester matrix in terms of bit vectors -/

/-- The bits of an index, as a vector over `ZMod 2`. -/
def bits (k : ℕ) (r : Fin (2 ^ k)) : Fin k → ZMod 2 := fun i => if r.val.testBit i then 1 else 0

lemma bits_injective (k : ℕ) : Function.Injective (bits k) := by
  intro r r' h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have := congrFun h ⟨i, hi⟩
    simp only [bits] at this
    by_cases h1 : r.val.testBit i <;> by_cases h2 : r'.val.testBit i <;> simp_all
  · have hle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (r.isLt.trans_le hle), Nat.testBit_lt_two_pow (r'.isLt.trans_le hle)]

lemma bits_bijective (k : ℕ) : Function.Bijective (bits k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨bits_injective k, by simp [ZMod.card]⟩

lemma bits_zero (k : ℕ) (r : Fin (2 ^ k)) (hr : r.val ≠ 0) : bits k r ≠ 0 := by
  intro h
  have h0 : bits k ⟨0, by positivity⟩ = 0 := by funext i; simp [bits]
  have := bits_injective k (h.trans h0.symm)
  exact hr (congrArg Fin.val this)

lemma sylvester_eq (k : ℕ) (r c : Fin (2 ^ k)) :
    sylvester k r c = sgn (∑ i, bits k r i * bits k c i) := by
  rw [sgn_sum, sylvester, commonOnes, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : r.val.testBit i <;> by_cases h2 : c.val.testBit i <;> simp [bits, h1, h2, sgn_one]

/-- Sanity check: rows of the Sylvester matrix are orthogonal, so it is a Hadamard matrix. -/
theorem sylvester_hadamard (k : ℕ) (r r' : Fin (2 ^ k)) :
    ∑ c, sylvester k r c * sylvester k r' c = if r = r' then 2 ^ k else 0 := by
  have h1 : ∀ c, sylvester k r c * sylvester k r' c
      = sgn (∑ i, (bits k r i + bits k r' i) * bits k c i) := by
    intro c
    rw [sylvester_eq, sylvester_eq, ← sgn_add, ← Finset.sum_add_distrib]
    simp only [add_mul]
  simp only [h1]
  have h2 : ∑ c, sgn (∑ i, (bits k r i + bits k r' i) * bits k c i)
      = ∑ v : Fin k → ZMod 2, sgn (∑ i, (bits k r i + bits k r' i) * v i) :=
    (bits_bijective k).sum_comp fun v : Fin k → ZMod 2 =>
      sgn (∑ i, (bits k r i + bits k r' i) * v i)
  rw [h2]
  by_cases h : r = r'
  · subst h
    simp [CharTwo.add_self_eq_zero, ZMod.card]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, bits k r i + bits k r' i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h (bits_injective k (funext fun i => CharTwo.add_eq_zero.1 (hcon i)))
    exact sum_sgn_addHom (AddMonoidHom.mk' (fun v : Fin k → ZMod 2 =>
        ∑ i, (bits k r i + bits k r' i) * v i)
      (fun v v' => by simp [mul_add, Finset.sum_add_distrib]))
      ⟨Pi.single i 1, by simpa [Pi.single_apply] using hi⟩

/-- Sanity check: the first row of the Sylvester matrix is all ones. -/
theorem sylvester_first_row (k : ℕ) (c : Fin (2 ^ k)) : sylvester k ⟨0, by positivity⟩ c = 1 := by
  simp [sylvester, commonOnes]

lemma two_pow_sub_one_pos {k : ℕ} (hk : 1 ≤ k) : 0 < 2 ^ k - 1 := by
  have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-- Sanity check (the source's `val_D(Ĥ) = 0`). -/
theorem valD_hhat (k : ℕ) (hk : 1 ≤ k) : valD (hhat k) = 0 := by
  have : Nonempty (Fin (2 ^ k - 1)) := ⟨⟨0, two_pow_sub_one_pos hk⟩⟩
  have := nonempty_simplex (⟨0, by positivity⟩ : Fin (2 ^ k))
  refine le_antisymm (valD_nonpos _) ?_
  have hp : (0:ℝ) < 2 ^ k := by positivity
  have := valD_ge (hhat k) (w := fun _ => 1 / 2 ^ k) (ε := 0)
    ⟨fun _ => by positivity, by simp⟩ fun r => by
      have h0 := sylvester_hadamard k ⟨r.val + 1, by have := r.isLt; omega⟩ ⟨0, by positivity⟩
      simp only [sylvester_first_row, mul_one] at h0
      rw [ite_eq_right (by simp [Fin.ext_iff])] at h0
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hhat, h0]
      simp
  simpa using this

/-! ### Sparse weights on the Sylvester matrix with small bias -/

/-- **Upper bound on the gap of the Sylvester matrix at `t = 2^M`**, for every `n = 2^k` with
`M ≤ k ≤ (l+1) M`: the best `t` columns reach value at least `-2^l/√t`. -/
theorem maxValD_hhat_ge (k M l : ℕ) (hM : 1 ≤ M) (hMk : M ≤ k) (hk : k ≤ (l + 1) * M) :
    -((2:ℝ) ^ l / √((2:ℝ) ^ M)) ≤ maxValD (hhat k) (2 ^ M) := by
  classical
  let F := GaloisField 2 M
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ M := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 M (by omega)
  have hrank : (k : Cardinal) ≤ Module.rank (ZMod 2) (Fin (l + 1) → F) := by
    rw [← Module.finrank_eq_rank]
    have : Module.finrank (ZMod 2) (Fin (l + 1) → F) = (l + 1) * M := by
      rw [Module.finrank_pi_fintype]
      simp [F, GaloisField.finrank 2 (show M ≠ 0 by omega)]
    rw [this]; exact_mod_cast hk
  obtain ⟨L, hL⟩ : ∃ L : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (l + 1) → F), Function.Injective L :=
    Module.le_rank_iff_exists_linearMap.1 hrank
  let q : F → (Fin (l + 1) → F) →ₗ[ZMod 2] ZMod 2 := fun x =>
    AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' (fun u => Q u x) (fun u v => by
      simp only [Q, ← map_add]
      congr 1
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring))
  let e := Equiv.ofBijective _ (bits_bijective k)
  let φ : F → Fin (2 ^ k) := fun x => e.symm fun i => q x (L fun j => if i = j then 1 else 0)
  have hφ : ∀ x r, sylvester k r (φ x) = sgn (Q (L (bits k r)) x) := by
    intro x r
    have h1 : bits k (φ x) = fun i => q x (L fun j => if i = j then 1 else 0) := e.apply_symm_apply _
    have h2 := LinearMap.pi_apply_eq_sum_univ ((q x).comp L) (bits k r)
    rw [sylvester_eq, h1]
    have h3 : ((q x).comp L) (bits k r) = Q (L (bits k r)) x := rfl
    rw [← h3, h2]
    simp
  let w : Fin (2 ^ k) → ℝ := fun c => (#{x : F | φ x = c} : ℝ) / 2 ^ M
  have hsumw : ∀ g : Fin (2 ^ k) → ℝ, ∑ c, g c * w c = (∑ x : F, g (φ x)) / 2 ^ M := by
    intro g
    rw [← Finset.sum_fiberwise univ φ fun x => g (φ x), Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : ∑ x : F with φ x = c, g (φ x) = ∑ _x : F with φ _x = c, g c :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
    rw [this, Finset.sum_const, nsmul_eq_mul]
    simp only [w]; ring
  have hp : (0:ℝ) < 2 ^ M := by positivity
  refine maxValD_ge (two_pow_sub_one_pos (hM.trans hMk)) (hhat k)
    (Nat.pow_le_pow_right (by norm_num) hMk) (w := w) ⟨fun c => by positivity, ?_⟩ ?_ fun r => ?_
  · have := hsumw fun _ => 1
    simp only [one_mul] at this
    rw [this, Finset.sum_const, card_univ, hcard]
    simp [hp.ne']
  · have hsub : ({c | w c ≠ 0} : Finset (Fin (2 ^ k))) ⊆ univ.image φ := by
      intro c hc
      simp only [mem_filter, mem_univ, true_and, w] at hc
      have : #{x : F | φ x = c} ≠ 0 := fun h0 => hc (by simp [h0])
      obtain ⟨x, hx⟩ := Finset.card_ne_zero.1 this
      exact Finset.mem_image.2 ⟨x, mem_univ _, (Finset.mem_filter.1 hx).2⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [card_univ, hcard]
  · set R : Fin (2 ^ k) := ⟨r.val + 1, by have := r.isLt; omega⟩ with hR
    have hu : L (bits k R) ≠ 0 := fun h0 =>
      bits_zero k R (by simp [hR]) (hL (h0.trans (map_zero L).symm))
    have h1 : ∑ c, hhat k r c * w c = (∑ x : F, sgn (Q (L (bits k R)) x)) / 2 ^ M := by
      rw [hsumw fun c => hhat k r c]
      congr 1
      exact Finset.sum_congr rfl fun x _ => hφ x R
    have h2 := sum_sgn_Q_sq_le (L (bits k R)) hu
    rw [hcard] at h2
    push_cast at h2
    rw [h1, abs_div, abs_of_pos hp, div_le_div_iff₀ hp (Real.sqrt_pos.2 hp)]
    have hs := Real.sq_sqrt hp.le
    set y := √((2:ℝ) ^ M) with hy
    have hy0 : 0 < y := Real.sqrt_pos.2 hp
    have h3 : |∑ x : F, sgn (Q (L (bits k R)) x)| ≤ 2 ^ l * y := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
      rw [mul_pow, hs, ← pow_mul, mul_comm l 2]
      linarith
    calc |∑ x : F, sgn (Q (L (bits k R)) x)| * y ≤ (2 ^ l * y) * y := by gcongr
      _ = 2 ^ l * 2 ^ M := by rw [mul_assoc, ← sq, hs]

/-! ### Conjecture 1 -/

/-- **Conjecture 1 fails for the Sylvester matrices at every polynomial scale**
`t = n^(1/(l+1))`, `l ≥ 1`, whatever the constants. -/
theorem conjecture1_fails_at_scale (l : ℕ) (hl : 1 ≤ l) (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c')
    (n₀ : ℕ) : ∃ k t : ℕ, n₀ ≤ 2 ^ k ∧ t ^ (l + 1) = 2 ^ k ∧ Real.log (2 ^ k) ≤ t ∧
      (t : ℝ) ≤ c * 2 ^ k ∧
      valD (hhat k) - maxValD (hhat k) t < c' * √(Real.log (2 ^ k) / t) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (1 / c)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((2:ℝ) ^ (2 * l) / (c' ^ 2 * Real.log 2))
  let M := n₀ + M₁ + M₂ + l + 5
  have hM : M = n₀ + M₁ + M₂ + l + 5 := rfl
  clear_value M
  have hMlt : M < 2 ^ M := Nat.lt_two_pow_self
  have hMk : M ≤ (l + 1) * M := Nat.le_mul_of_pos_left M (by omega)
  refine ⟨(l + 1) * M, 2 ^ M, ?_, ?_, ?_, ?_, ?_⟩
  · have : 2 ^ M ≤ 2 ^ ((l + 1) * M) := Nat.pow_le_pow_right (by norm_num) hMk
    omega
  · rw [← pow_mul, mul_comm]
  · rw [Real.log_pow]
    have h1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    have h2 : (l + 1) * M ≤ 2 ^ M := by
      have hsq : ∀ m : ℕ, m * m ≤ 2 ^ (m + 2) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have : m < 2 ^ m := Nat.lt_two_pow_self
          have e : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
          have e2 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
          nlinarith
      have h3 : (l + 1) * M ≤ 2 ^ M := by
        obtain ⟨d, hd⟩ : ∃ d, M = d + 4 ∧ l + 1 ≤ d := ⟨M - 4, by omega, by omega⟩
        have h4 := hsq d
        have e : 2 ^ M = 4 * 2 ^ (d + 2) := by rw [hd.1]; ring
        have e2 : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
        have h5 : d < 2 ^ d := Nat.lt_two_pow_self
        rw [e, hd.1]
        nlinarith [hd.2]
      exact h3
    have h3 : ((((l + 1) * M : ℕ) : ℝ)) ≤ ((2 ^ M : ℕ) : ℝ) := by exact_mod_cast h2
    have h4 : (0:ℝ) ≤ (((l + 1) * M : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 : (1:ℝ) / c < 2 ^ M := by
      have : (M₁ : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by exact_mod_cast (by omega : M₁ ≤ 2 ^ M)
      push_cast at this; linarith
    have h2 : (1:ℝ) ≤ c * 2 ^ M := by
      rw [div_lt_iff₀ hc] at h1; linarith
    have h3 : (2:ℝ) ^ M ≤ 2 ^ (l * M) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left M (by omega))
    have e : (2:ℝ) ^ ((l + 1) * M) = 2 ^ (l * M) * 2 ^ M := by rw [← pow_add]; ring_nf
    push_cast
    rw [e]
    have hp : (0:ℝ) < 2 ^ M := by positivity
    have h4 : (1:ℝ) ≤ c * 2 ^ (l * M) := h2.trans (by gcongr)
    nlinarith
  · have hp : (0:ℝ) < 2 ^ M := by positivity
    have hge := maxValD_hhat_ge ((l + 1) * M) M l (by omega) hMk le_rfl
    rw [valD_hhat _ (by omega)]
    push_cast
    have hlt : (2:ℝ) ^ l / √((2:ℝ) ^ M)
        < c' * √(Real.log ((2:ℝ) ^ ((l + 1) * M)) / 2 ^ M) := by
      rw [Real.sqrt_div' _ hp.le, ← mul_div_assoc]
      refine div_lt_div_of_pos_right ?_ (Real.sqrt_pos.2 hp)
      rw [← Real.sqrt_sq hc'.le, ← Real.sqrt_mul (sq_nonneg c')]
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [Real.log_pow, ← pow_mul, mul_comm l 2]
      rw [div_lt_iff₀ (by positivity)] at hM₂
      have h1 : (M₂ : ℝ) ≤ (((l + 1) * M : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M₂ ≤ (l + 1) * M)
      have h2 : (0:ℝ) < c' ^ 2 * Real.log 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h1 h2.le]
    linarith

theorem not_conjecture1 : ¬ Conjecture1 := by
  rintro ⟨c, c', hc, _, hc', _, n₀, h⟩
  obtain ⟨k, t, hn, _, hlog, ht, hlt⟩ := conjecture1_fails_at_scale 1 le_rfl c c' hc hc' n₀
  exact absurd (h k hn t hlog ht) (not_le.2 hlt)

/-! ### Conjecture 2 -/

/-- A good bit matrix is bad for the boosting player on every sparse signed weight vector. -/
lemma good_sparse {B s n N : ℕ} (V : Fin N → Fin n → Bool) (K : ℕ) (hK : 0 < K) (θ : ℝ)
    (hθ : θ = ((K : ℝ) - (B * s : ℕ)) / (2 * √(s : ℝ)))
    (hV : ∀ T : Fin B × Fin s → Fin n, Function.Injective T →
      ∀ c : Fin B × Fin s → Fin (2 * K + 1),
        θ ≤ (∑ j, |((c j : ℕ) : ℝ) - K|) / (2 * √(s : ℝ)) →
        ∃ r, θ ≤ ∑ j, (((c j : ℕ) : ℝ) - K) * sb (V r (T j)))
    (z : Fin n → ℝ) (hz : ∑ c, |z c| = 1) (hsupp : #{c | z c ≠ 0} ≤ B * s) (hn : B * s ≤ n) :
    ∃ r, (θ - (B * s : ℕ)) / K ≤ |∑ c, sb (V r c) * z c| := by
  classical
  obtain ⟨S, hS, hSt⟩ := exists_sup hsupp hn
  have hout : ∀ c, c ∉ S → z c = 0 := by
    intro c hc
    by_contra h0
    exact hc (hS (by simpa using h0))
  let e : Fin B × Fin s ≃ S := Fintype.equivOfCardEq (by simp [hSt])
  let T : Fin B × Fin s → Fin n := fun j => (e j).1
  have hT : Function.Injective T := fun i j h => e.injective (Subtype.ext h)
  have hsum : ∀ f : Fin n → ℝ, (∀ c, c ∉ S → f c = 0) → ∑ c, f c = ∑ j, f (T j) := by
    intro f hf
    rw [sum_ext_zero S f hf]
    exact (Equiv.sum_comp e fun x : S => f x.1).symm
  have hzT : ∑ j, |z (T j)| = 1 := by
    rw [← hsum (fun c => |z c|) fun c hc => by rw [hout c hc, abs_zero]]; exact hz
  have hz1 : ∀ j, |z (T j)| ≤ 1 := fun j => by
    rw [← hzT]
    exact Finset.single_le_sum (f := fun j => |z (T j)|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  let a : Fin B × Fin s → ℤ := fun j => ⌊(K : ℝ) * z (T j)⌋
  have ha1 : ∀ j, |(a j : ℝ) - K * z (T j)| ≤ 1 := by
    intro j
    have h1 := Int.floor_le ((K : ℝ) * z (T j))
    have h2 := Int.lt_floor_add_one ((K : ℝ) * z (T j))
    rw [abs_le]; constructor <;> simp only [a] <;> linarith
  have hlo : ∀ j, -(K : ℤ) ≤ a j := by
    intro j
    refine Int.le_floor.2 ?_
    push_cast
    have := (abs_le.1 (hz1 j)).1
    nlinarith
  have hhi : ∀ j, a j ≤ K := by
    intro j
    have h1 := Int.floor_le ((K : ℝ) * z (T j))
    have h2 := (abs_le.1 (hz1 j)).2
    have h3 : (a j : ℝ) ≤ K := by simp only [a]; nlinarith
    exact_mod_cast h3
  let c : Fin B × Fin s → Fin (2 * K + 1) := fun j =>
    ⟨(a j + K).toNat, by have := hlo j; have := hhi j; omega⟩
  have hc : ∀ j, ((c j : ℕ) : ℝ) - K = a j := by
    intro j
    have h1 : (((a j + K).toNat : ℤ)) = a j + K := Int.toNat_of_nonneg (by have := hlo j; omega)
    have h2 : (((a j + K).toNat : ℕ) : ℝ) = (a j : ℝ) + K := by
      have := congrArg (fun m : ℤ => (m : ℝ)) h1
      push_cast at this
      exact_mod_cast this
    simp only [c, h2]; ring
  have hcardsum : ∑ _j : Fin B × Fin s, (1:ℝ) = (B * s : ℕ) := by simp
  have hnorm : θ ≤ (∑ j, |((c j : ℕ) : ℝ) - K|) / (2 * √(s : ℝ)) := by
    rw [hθ]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [hc]
    have h1 : ∀ j, (K : ℝ) * |z (T j)| - 1 ≤ |(a j : ℝ)| := by
      intro j
      have h2 := abs_sub_abs_le_abs_sub ((K : ℝ) * z (T j)) (a j : ℝ)
      rw [abs_mul, abs_of_pos hKr, abs_sub_comm] at h2
      have h3 := ha1 j
      linarith
    calc (K : ℝ) - (B * s : ℕ) = ∑ j, ((K : ℝ) * |z (T j)| - 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzT, hcardsum, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => h1 j
  obtain ⟨r, hr⟩ := hV T hT c hnorm
  refine ⟨r, ?_⟩
  rw [div_le_iff₀ hKr]
  have h1 : ∑ x, sb (V r x) * z x = ∑ j, sb (V r (T j)) * z (T j) :=
    hsum (fun x => sb (V r x) * z x) fun x hx => by rw [hout x hx, mul_zero]
  rw [h1]
  simp only [hc] at hr
  have h2 : ∑ j, (a j : ℝ) * sb (V r (T j)) - (∑ j, sb (V r (T j)) * z (T j)) * K
      ≤ (B * s : ℕ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← hcardsum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 : (a j : ℝ) * sb (V r (T j)) - sb (V r (T j)) * z (T j) * K
        = ((a j : ℝ) - K * z (T j)) * sb (V r (T j)) := by ring
    rw [h3]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sb, mul_one]
    exact ha1 j
  have h4 := le_abs_self (∑ j, sb (V r (T j)) * z (T j))
  nlinarith

set_option linter.constructorNameAsVariable false in
/-- The counting condition of `exists_good` for `n = 2^k`, `t = 2^M`, `M = ⌈k/2⌉ ≥ 225`. -/
lemma count_ok (k M : ℕ) (hM : 225 ≤ M) (h1 : 2 * M ≤ k + 1) (h2 : k ≤ 2 * M) :
    ((((2 ^ k) ^ (64 * 2 ^ (M - 6)) * (2 * 4 ^ M + 1) ^ (64 * 2 ^ (M - 6)) : ℕ)) : ℝ)
      * (1 - (1/10 : ℝ) ^ 64) ^ (2 ^ k - 1) < 1 := by
  have ht : 64 * 2 ^ (M - 6) = 2 ^ M := by
    rw [show (64:ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
  rw [ht]
  have hnat : 10 ^ 64 * ((4 * M + 2) * 2 ^ M) < 2 ^ k - 1 := by
    have h3 : 4 * M + 2 ≤ 2 ^ (M - 215) := by
      obtain ⟨d, rfl⟩ : ∃ d, M = 225 + d := ⟨M - 225, by omega⟩
      rw [show 225 + d - 215 = 10 + d by omega]
      clear h1 h2 ht hM
      induction d with
      | zero => norm_num
      | succ d ih =>
        have e : 2 ^ (10 + (d + 1)) = 2 * 2 ^ (10 + d) := by ring
        omega
    have h4 : (10:ℕ) ^ 64 ≤ 2 ^ 213 := by norm_num
    have h5 : 10 ^ 64 * ((4 * M + 2) * 2 ^ M) ≤ 2 ^ 213 * (2 ^ (M - 215) * 2 ^ M) :=
      Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ h3)
    have h6 : 2 ^ 213 * (2 ^ (M - 215) * 2 ^ M) = 2 ^ (2 * M - 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h7 : 2 * 2 ^ (2 * M - 2) ≤ 2 ^ k := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h8 : 2 ^ 1 ≤ 2 ^ (2 * M - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h6] at h5
    omega
  have hA : (2 ^ k) ^ 2 ^ M * (2 * 4 ^ M + 1) ^ 2 ^ M ≤ 2 ^ ((4 * M + 2) * 2 ^ M) := by
    rw [← mul_pow, pow_mul 2 (4 * M + 2)]
    refine Nat.pow_le_pow_left ?_ _
    have h9 : 2 * 4 ^ M + 1 ≤ 2 ^ (2 * M + 2) := by
      have e : (4:ℕ) ^ M = 2 ^ (2 * M) := by rw [pow_mul]; norm_num
      have e2 : 2 ^ (2 * M + 2) = 4 * 2 ^ (2 * M) := by ring
      have : 1 ≤ 2 ^ (2 * M) := Nat.one_le_two_pow
      omega
    calc 2 ^ k * (2 * 4 ^ M + 1) ≤ 2 ^ (2 * M) * 2 ^ (2 * M + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h2) h9
      _ = 2 ^ (4 * M + 2) := by rw [← pow_add]; congr 1; ring
  generalize (4 * M + 2) * 2 ^ M = E at *
  generalize 2 ^ k - 1 = N at *
  generalize hX : (2 ^ k) ^ 2 ^ M * (2 * 4 ^ M + 1) ^ 2 ^ M = X at *
  have hδ10 : (1/10 : ℝ) ^ 64 * ((10 ^ 64 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_pow, ← mul_pow]
    have : (1/10 : ℝ) * ((10 : ℕ) : ℝ) = 1 := by norm_num
    rw [this, one_pow]
  have hδ1 : (1/10 : ℝ) ^ 64 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hδ0 : (0:ℝ) < (1/10 : ℝ) ^ 64 := by positivity
  generalize (1/10 : ℝ) ^ 64 = δ at *
  generalize 10 ^ 64 = D at *
  have hAr : (X : ℝ) ≤ Real.exp E := by
    have h10 : (X : ℝ) ≤ ((2 ^ E : ℕ) : ℝ) := Nat.cast_le.2 hA
    refine h10.trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_one (E : ℝ), Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    have := Real.add_one_le_exp (1:ℝ); linarith
  have hBr : (1 - δ) ^ N ≤ Real.exp (-(δ * N)) := by
    rw [show -(δ * N) = N * (-δ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
  have hlt : (E : ℝ) < δ * N := by
    have h11 : ((D * E : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.2 hnat
    rw [Nat.cast_mul] at h11
    calc (E : ℝ) = δ * (D * E) := by rw [← mul_assoc, hδ10, one_mul]
      _ < δ * N := mul_lt_mul_of_pos_left h11 hδ0
  have hnn : (0:ℝ) ≤ (1 - δ) ^ N := pow_nonneg (by linarith) _
  calc (X : ℝ) * (1 - δ) ^ N ≤ Real.exp E * Real.exp (-(δ * N)) :=
        mul_le_mul hAr hBr hnn (Real.exp_pos _).le
    _ = Real.exp (E - δ * N) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ < 1 := Real.exp_lt_one_iff.2 (by linarith)

/-- Flipping column signs turns any `(n-1) × n` matrix into one of value `0`. -/
lemma exists_flip {N n : ℕ} (hN : 0 < N) (hNn : N < n) (A : Matrix (Fin N) (Fin n) ℝ) :
    ∃ σ : Fin n → ℝ, (∀ c, σ c = 1 ∨ σ c = -1) ∧ valD (fun r c => A r c * σ c) = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have := nonempty_simplex (⟨0, by omega⟩ : Fin n)
  have hker : LinearMap.ker A.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hNn)
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hAz : ∀ r, ∑ c, A r c * z c = 0 := fun r => congrFun (LinearMap.mem_ker.1 hz) r
  have hpos : 0 < ∑ c, |z c| := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hz0
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨c, mem_univ _, abs_pos.2 hc⟩
  refine ⟨fun c => if z c < 0 then -1 else 1, fun c => ?_, le_antisymm (valD_nonpos _) ?_⟩
  · by_cases h : z c < 0 <;> simp [h]
  · have := valD_ge (fun r c => A r c * (if z c < 0 then -1 else 1 : ℝ))
      (w := fun c => |z c| / ∑ c, |z c|) (ε := 0)
      ⟨fun c => by positivity, by rw [← Finset.sum_div]; exact div_self hpos.ne'⟩ fun r => by
        have : Matrix.mulVec (fun r c => A r c * (if z c < 0 then -1 else 1 : ℝ))
            (fun c => |z c| / ∑ c, |z c|) r = (∑ c, A r c * z c) / ∑ c, |z c| := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases h : z c < 0
          · simp only [h, ite_true, abs_of_neg h]; ring
          · simp only [h, ite_false, abs_of_nonneg (not_lt.1 h)]; ring
        rw [this, hAz]; simp
    simpa using this

/-- **Quantitative failure of Conjecture 2**: for every `n = 2^k` with `k ≥ 449`, at
`t = 2^⌈k/2⌉`, some `(n-1) × n` sign matrix of value `0` has gap at least `3/√t`, while the
Sylvester matrix has gap at most `2/√t`. -/
theorem conjecture2_gap (k : ℕ) (hk : 449 ≤ k) :
    ∃ U : Matrix (Fin (2 ^ k - 1)) (Fin (2 ^ k)) ℝ, (∀ i j, U i j = 1 ∨ U i j = -1) ∧
      valD U = 0 ∧
      maxValD U (2 ^ ((k + 1) / 2)) ≤ -(3 / √((2:ℝ) ^ ((k + 1) / 2))) ∧
      -(2 / √((2:ℝ) ^ ((k + 1) / 2))) ≤ maxValD (hhat k) (2 ^ ((k + 1) / 2)) := by
  obtain ⟨M, hMdef⟩ : ∃ M, M = (k + 1) / 2 := ⟨_, rfl⟩
  rw [← hMdef]
  have hM : 225 ≤ M := by omega
  have h1 : 2 * M ≤ k + 1 := by omega
  have h2 : k ≤ 2 * M := by omega
  have hMk : M ≤ k := by omega
  have hN : 0 < 2 ^ k - 1 := two_pow_sub_one_pos (by omega)
  have ht : 64 * 2 ^ (M - 6) = 2 ^ M := by
    rw [show (64:ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
  obtain ⟨V, hV⟩ := exists_good 64 (2 ^ (M - 6)) (2 ^ k) (2 ^ k - 1) (4 ^ M)
    (((4 ^ M : ℕ) - (64 * 2 ^ (M - 6) : ℕ)) / (2 * √((2 ^ (M - 6) : ℕ) : ℝ)))
    (count_ok k M hM h1 h2)
  obtain ⟨σ, hσ, hval⟩ := exists_flip hN (by omega) (fun r c => sb (V r c))
  refine ⟨fun r c => sb (V r c) * σ c, fun i j => ?_, hval, ?_, ?_⟩
  · change sb (V i j) * σ j = 1 ∨ sb (V i j) * σ j = -1
    rcases hσ j with h | h <;> rw [h] <;> cases V i j <;> simp [sb]
  · refine maxValD_le hN _ Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) hMk) ?_
    intro w hw hs
    have habs : ∀ c, |σ c * w c| = w c := fun c => by
      rcases hσ c with h | h <;> rw [h] <;> simp [abs_of_nonneg (hw.1 c)]
    obtain ⟨r, hr⟩ := good_sparse V (4 ^ M) (by positivity) _ rfl hV (fun c => σ c * w c)
      (by simp only [habs]; exact hw.2)
      (by
        rw [ht]
        refine le_trans (Finset.card_le_card fun c hc => ?_) hs
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        exact right_ne_zero_of_mul hc)
      (by rw [ht]; exact Nat.pow_le_pow_right (by norm_num) hMk)
    refine ⟨r, le_trans ?_ (hr.trans (le_of_eq ?_))⟩
    · rw [ht]
      have hp : (0:ℝ) < 2 ^ M := by positivity
      set y := √((2:ℝ) ^ M) with hy
      have hy0 : 0 < y := Real.sqrt_pos.2 hp
      have hy2 : y ^ 2 = 2 ^ M := Real.sq_sqrt hp.le
      have hy8 : 8 ≤ y := by
        refine Real.le_sqrt_of_sq_le ?_
        have : (2:ℝ) ^ 6 ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hs' : √((2 ^ (M - 6) : ℕ) : ℝ) = y / 8 := by
        rw [hy, show (8:ℝ) = √(64:ℝ) by
          rw [show (64:ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_div hp.le]
        congr 1
        rw [eq_div_iff (by norm_num)]
        have := congrArg (fun m : ℕ => (m : ℝ)) ht
        push_cast at this ⊢
        linarith
      have hK : ((4 ^ M : ℕ) : ℝ) = y ^ 4 := by
        rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2, ← pow_mul, mul_comm, pow_mul]
        norm_num
      have hT : ((2 ^ M : ℕ) : ℝ) = y ^ 2 := by rw [hy2]; push_cast; rfl
      rw [hs', hK, hT]
      have e : ((y ^ 4 - y ^ 2) / (2 * (y / 8)) - y ^ 2) / y ^ 4 = (4 * y ^ 2 - 4 - y) / y ^ 3 := by
        field_simp
        ring
      rw [e, div_le_div_iff₀ hy0 (by positivity)]
      nlinarith [mul_pos hy0 hy0, pow_pos hy0 3]
    · congr 1
      exact Finset.sum_congr rfl fun c _ => by ring
  · have := maxValD_hhat_ge k M 1 (by omega) hMk (by omega)
    simpa using this

/-- **Conjecture 2 fails for the Sylvester matrix of every order `n = 2^k`, `k ≥ 449`.** -/
theorem not_conjecture2 (k : ℕ) (hk : 449 ≤ k) : ¬ Conjecture2 k := by
  intro h
  obtain ⟨U, hU, hv, hle, hge⟩ := conjecture2_gap k hk
  have h1 := h U hU hv (2 ^ ((k + 1) / 2)) Nat.one_le_two_pow
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hp : (0:ℝ) < 1 / √((2:ℝ) ^ ((k + 1) / 2)) := by positivity
  have e3 : 3 / √((2:ℝ) ^ ((k + 1) / 2)) = 3 * (1 / √((2:ℝ) ^ ((k + 1) / 2))) := by ring
  have e2 : 2 / √((2:ℝ) ^ ((k + 1) / 2)) = 2 * (1 / √((2:ℝ) ^ ((k + 1) / 2))) := by ring
  rw [e3] at hle
  rw [e2] at hge
  linarith

end BoostingHadamard
