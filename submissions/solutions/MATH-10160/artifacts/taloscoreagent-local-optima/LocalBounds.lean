import Mathlib

/-!
# Local certificates for the Heilbronn triangle problem
These lemmas give the quadratic error and the nonnegative weighted linear bound
used in the two finite rational certificates.
-/
namespace HeilbronnLocal

/-- Signed double area. -/
def area2 (x y u v z w : ℝ) : ℝ := x*(v-w) + u*(w-y) + z*(y-v)

theorem area2_expansion (x y u v z w a b c d e f : ℝ) :
    area2 (x+a) (y+b) (u+c) (v+d) (z+e) (w+f) =
      area2 x y u v z w +
      (a*(v-w) + b*(z-u) + c*(w-y) + d*(x-z) + e*(y-v) + f*(u-x)) +
      area2 a b c d e f := by
  unfold area2
  ring

private theorem variation (b d f r : ℝ)
    (hb : |b| ≤ r) (hd : |d| ≤ r) (hf : |f| ≤ r) :
    |d-f| + |f-b| + |b-d| ≤ 4*r := by
  rw [abs_le] at hb hd hf
  simp only [abs, max_def]
  split_ifs <;> linarith

theorem remainder_bound (a b c d e f r : ℝ)
    (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r)
    (hd : |d| ≤ r) (he : |e| ≤ r) (hf : |f| ≤ r) :
    |area2 a b c d e f| ≤ 4*r^2 := by
  have hr : 0 ≤ r := (abs_nonneg a).trans ha
  calc
    |area2 a b c d e f| ≤ |a*(d-f) + c*(f-b)| + |e*(b-d)| := abs_add_le _ _
    _ ≤ (|a*(d-f)| + |c*(f-b)|) + |e*(b-d)| := by gcongr; exact abs_add_le _ _
    _ ≤ r * |d-f| + r * |f-b| + r * |b-d| := by
      simp only [abs_mul]
      gcongr
    _ = r * (|d-f| + |f-b| + |b-d|) := by ring
    _ ≤ r * (4*r) := mul_le_mul_of_nonneg_left (variation b d f r hb hd hf) hr
    _ = 4*r^2 := by ring

/-- The three absolute differences of unit-interval coordinates sum to at most two. -/
theorem unit_variation (b d f : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) (hf : f ∈ Set.Icc (0:ℝ) 1) :
    |d-f| + |f-b| + |b-d| ≤ 2 := by
  obtain ⟨b0, b1⟩ := hb
  obtain ⟨d0, d1⟩ := hd
  obtain ⟨f0, f1⟩ := hf
  simp only [abs, max_def]
  split_ifs <;> linarith

/-- After dotting one coordinate certificate with the displacement, its
    outward boundary terms are nonpositive. The remaining weights force a
    linear loss of at least r/C on one of the active triangles. -/
theorem dual_bound {ι : Type} [Fintype ι] (weight loss : ι → ℝ) (r C M : ℝ)
    (hr : 0 < r) (hC : 0 < C) (hw : ∀ i, 0 ≤ weight i)
    (cost : ∑ i, weight i ≤ C) (maximum : ∀ i, loss i ≤ M)
    (certificate : r ≤ ∑ i, weight i * loss i) : r/C ≤ M := by
  have bound : ∑ i, weight i * loss i ≤ (∑ i, weight i)*M := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (maximum i) (hw i)
  have sign : 0 ≤ M := by
    by_contra! h
    have total : 0 ≤ ∑ i, weight i := Finset.sum_nonneg fun i _ => hw i
    have := mul_nonpos_of_nonneg_of_nonpos total h.le
    linarith
  rw [div_le_iff₀ hC, mul_comm]
  exact (certificate.trans bound).trans (mul_le_mul_of_nonneg_right cost sign)

theorem strict_loss (A r C : ℝ) (hr : 0 < r) (hC : 0 < C)
    (radius : r < 1/(4*C)) : A-r/C+4*r^2 < A := by
  have hc4 : 0 < 4*C := by positivity
  have radius' := (lt_div_iff₀ hc4).mp radius
  have scaled : 4*r < 1/C := (lt_div_iff₀ hC).mpr (by linarith)
  have h := mul_lt_mul_of_pos_left scaled hr
  rw [div_eq_mul_inv] at *
  nlinarith

end HeilbronnLocal
