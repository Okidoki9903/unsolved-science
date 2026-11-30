import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

namespace VariancePartition

open Finset Set MeasureTheory

def pairSum {n : ℕ} (x : Fin n → ℝ × ℝ) (i : Fin n) : ℝ :=
  (x i).1 + (x i).2

def cell {n : ℕ} (i : Fin n) : Set (Fin n → ℝ × ℝ) :=
  {x | (∀ j < i, pairSum x j < pairSum x i) ∧ (∀ j, i ≤ j → pairSum x j ≤ pairSum x i)}

theorem convex_cell {n : ℕ} (i : Fin n) : Convex ℝ (cell i) := by
  intro x hx y hy a b ha hb hab
  change (∀ j < i, _) ∧ (∀ j, i ≤ j → _) at hx hy ⊢
  have combo (j : Fin n) : pairSum (a • x + b • y) j =
      a * pairSum x j + b * pairSum y j := by
    change (a * (x j).1 + b * (y j).1) + (a * (x j).2 + b * (y j).2) = _
    unfold pairSum
    ring
  constructor
  · intro j hj
    have h₁ := hx.1 j hj
    have h₂ := hy.1 j hj
    rw [combo j, combo i]
    rcases lt_or_eq_of_le ha with ha' | ha'
    · nlinarith [mul_pos ha' (sub_pos.mpr h₁), mul_nonneg hb (sub_nonneg.mpr h₂.le)]
    · nlinarith [mul_pos (show 0 < b by linarith) (sub_pos.mpr h₂)]
  · intro j hj
    have h₁ := hx.2 j hj
    have h₂ := hy.2 j hj
    rw [combo j, combo i]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr h₁), mul_nonneg hb (sub_nonneg.mpr h₂)]

theorem unique_cell {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ × ℝ) :
    ∃! i, x ∈ cell i := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (pairSum x)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let maxSet := (Finset.univ : Finset (Fin n)).filter fun j => pairSum x j = pairSum x k
  have hnonempty : maxSet.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let i := maxSet.min' hnonempty
  have hi : pairSum x i = pairSum x k := (Finset.mem_filter.mp (maxSet.min'_mem hnonempty)).2
  have hmax (j : Fin n) : pairSum x j ≤ pairSum x i := by
    rw [hi]
    exact hk j (Finset.mem_univ _)
  have hx : x ∈ cell i := by
    refine ⟨fun j hj => (hmax j).lt_of_ne ?_, fun j _ => hmax j⟩
    intro he
    have hmem : j ∈ maxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.trans hi⟩
    exact (not_le_of_gt hj) (maxSet.min'_le j hmem)
  refine ⟨i, hx, ?_⟩
  intro j hj
  rcases lt_trichotomy j i with hlt | heq | hgt
  · exact False.elim ((not_lt_of_ge (hj.2 i hlt.le)) (hx.1 j hlt))
  · exact heq
  · exact False.elim ((not_lt_of_ge (hx.2 j hgt.le)) (hj.1 i hgt))

theorem split_moment (t : ℝ) :
    (∫ u : ℝ in 0..t, (2*u-t)^2) = t^3/3 := by
  have hder (u : ℝ) : HasDerivAt (fun x : ℝ => (2*x-t)^3/6) ((2*u-t)^2) u := by
    have base : HasDerivAt (fun x : ℝ => 2*x-t) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul 2).sub_const t
    convert (base.pow 3).div_const 6 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u)
    (by exact (by fun_prop : Continuous (fun u : ℝ => (2*u-t)^2)).intervalIntegrable _ _)]
  ring

theorem exp_power_moment (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, t^k * Real.exp (-(r*t))) = (k.factorial : ℝ) / r^(k+1) := by
  have hm := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ)+1) (by positivity) hr
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast] at hm
  simp only [Real.rpow_natCast, one_div, inv_pow] at hm
  simpa [div_eq_mul_inv, mul_comm] using hm

theorem binomial_tail_half {n : ℕ} (hn : 2 ≤ n) :
    (1 - 1/(n : ℝ))^n ≤ 1/2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have heq : 1 + 1/((n : ℝ)-1) = (1 - 1/(n : ℝ))⁻¹ := by
    have hpos : (0 : ℝ) < n := by linarith
    have h1 : (n : ℝ) ≠ 0 := ne_of_gt hpos
    have h2 : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1
    field_simp <;> ring
  have hrecip : 0 ≤ 1 / ((n : ℝ)-1) := by positivity
  have hbin := one_add_mul_le_pow (a := 1/((n : ℝ)-1)) (by linarith) n
  have htwo : (2 : ℝ) ≤ 1 + (n : ℝ) * (1/((n : ℝ)-1)) := by
    have hdiv : 1 ≤ (n : ℝ) / ((n : ℝ)-1) := (le_div_iff₀ hn1).2 (by linarith)
    rw [mul_one_div]
    linarith
  have h := htwo.trans hbin
  rw [heq, inv_pow] at h
  have hs : 0 < (1 - 1/(n : ℝ))^n := by
    apply pow_pos
    have : 1/(n : ℝ) < 1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < n)).2 (by linarith)
    linarith
  exact (le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hs).1 h |>.trans_eq (one_div 2).symm

theorem unbounded_log_ratio (C : ℝ) : ∃ n : ℕ, 2 ≤ n ∧ C < (Real.log n)^2/12 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (12*(max C 0+1)) + 2)
  have hpos := Real.exp_pos (12*(max C 0+1))
  have hnn : (2 : ℝ) ≤ n := by linarith
  refine ⟨n, by exact_mod_cast hnn, ?_⟩
  have hl := Real.log_lt_log hpos (show Real.exp (12*(max C 0+1)) < (n : ℝ) by linarith)
  rw [Real.log_exp] at hl
  have hm := le_max_left C (0 : ℝ)
  have hm0 := le_max_right C (0 : ℝ)
  have hl0 : 0 < Real.log n := by linarith
  have hl1 : 1 < Real.log n := by linarith
  nlinarith [mul_pos hl0 (sub_pos.mpr hl1)]

end VariancePartition
