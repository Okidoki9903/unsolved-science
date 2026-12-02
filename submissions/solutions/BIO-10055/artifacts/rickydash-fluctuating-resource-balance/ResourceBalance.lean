import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ResourceBalance

/-- A weighted pointwise growth inequality also holds for every finite resource distribution. -/
theorem average_separator {ι : Type*} (s : Finset ι) (p a b c : ι → ℝ) (w ρ : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (pointwise : ∀ i ∈ s, ρ * c i ≤ w * a i + (1-w) * b i) :
    ρ * (∑ i ∈ s, p i * c i) ≤ w * (∑ i ∈ s, p i * a i) +
      (1-w) * (∑ i ∈ s, p i * b i) := by
  calc
    ρ * (∑ i ∈ s, p i * c i) = ∑ i ∈ s, p i * (ρ * c i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ ∑ i ∈ s, p i * (w * a i + (1-w) * b i) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (pointwise i hi) (hp i hi))
    _ = w * (∑ i ∈ s, p i * a i) + (1-w) * (∑ i ∈ s, p i * b i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)

/-- A mixture growing at least ρ times as fast as a third population imposes a sharp
lower bound on the largest absolute mismatch from a common loss d. -/
theorem mismatch_lower_bound (a b c w ρ d e : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hρ : 0 ≤ ρ) (sep : ρ*c ≤ w*a+(1-w)*b)
    (ha : a ≤ d+e) (hb : b ≤ d+e) (hc : d-e ≤ c) :
    d*(ρ-1) ≤ e*(ρ+1) := by
  have h₁ := mul_le_mul_of_nonneg_left ha hw
  have h₂ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hw')
  have h₃ := mul_le_mul_of_nonneg_left hc hρ
  nlinarith only [h₁,h₂,h₃,sep]

/-- Clearing the positive pole factors and obtaining a nonnegative square certifies
the growth separation at every possible resource value. -/
theorem square_certificate (mix ρ x k₁ k₂ a z : ℝ) (hx : 0 ≤ x)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (ha : 0 ≤ a)
    (identity : (mix-ρ)*((x+k₁)*(x+k₂)) = a*(x-z)^2) : ρ ≤ mix := by
  have hp : 0 < (x+k₁)*(x+k₂) := by positivity
  have nonneg : 0 ≤ (mix-ρ)*((x+k₁)*(x+k₂)) := by rw [identity]; positivity
  by_contra! h
  exact (not_lt_of_ge nonneg) (mul_neg_of_neg_of_pos (sub_neg.mpr h) hp)

end ResourceBalance
