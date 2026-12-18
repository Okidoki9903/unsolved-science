import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace LargeLoop

theorem uniform_mixture_gap {A : Type*} (f g : A → ℝ) (s b c e : ℝ)
    (hpeak : ∀ x, f x ≤ s) (hunit : ∀ x, g x ≤ 1)
    (hbad : ∀ x, b ≤ f x → g x - f x ≤ -c)
    (hc : 0 < c) (he : 0 < e) (he' : e ≤ 1)
    (hcut : b + e * (1 - b) < s) :
    ∃ δ > 0, ∀ x, (1 - e) * f x + e * g x ≤ s - δ := by
  refine ⟨min (e*c) (s - (b + e*(1-b))), lt_min (mul_pos he hc) (sub_pos.mpr hcut), ?_⟩
  intro x
  by_cases h : b ≤ f x
  · have hh := hbad x h
    have heh := mul_le_mul_of_nonneg_left hh he.le
    have hδ := min_le_left (e*c) (s - (b + e*(1-b)))
    nlinarith [hpeak x]
  · have hfb := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.mpr he')
    have hgu := mul_le_mul_of_nonneg_left (hunit x) he.le
    have hδ := min_le_right (e*c) (s - (b + e*(1-b)))
    nlinarith

theorem explicit_mixture {A : Type*} (f g : A → ℝ) (s : ℝ)
    (hpeak : ∀ x, f x ≤ s) (hs : 63912754089522875 / 10^17 ≤ s)
    (hunit : ∀ x, g x ≤ 1)
    (hbad : ∀ x, 6391275408952287 / 10^16 ≤ f x → g x - f x ≤ -(1/400)) :
    ∃ δ > 0, ∀ x,
      (1 - (81 / (81 + 1089 * 10^15))) * f x +
      (81 / (81 + 1089 * 10^15)) * g x ≤ s - δ := by
  apply uniform_mixture_gap f g s (6391275408952287 / 10^16) (1/400)
    (81 / (81 + 1089 * 10^15)) hpeak hunit hbad
  · norm_num
  · norm_num
  · norm_num
  · apply lt_of_lt_of_le _ hs
    norm_num

abbrev Vertex := ZMod 11 × ZMod 11

def through (p l : Vertex) : Prop :=
  p.2 = l.1*p.1+l.2

noncomputable def lineFor (p : Vertex) (s : Fin 9) : Vertex :=
  let a := p.1 + (s.val : ZMod 11)
  (a, p.2 - a*p.1)

noncomputable def pointFor (l : Vertex) (s : Fin 9) : Vertex :=
  let x := l.1 - (s.val : ZMod 11)
  (x, l.1*x+l.2)

theorem through_lineFor (p : Vertex) (s : Fin 9) : through p (lineFor p s) := by
  change p.2 = (p.1 + (s.val : ZMod 11))*p.1 +
    (p.2 - (p.1 + (s.val : ZMod 11))*p.1)
  ring

theorem through_pointFor (l : Vertex) (s : Fin 9) : through (pointFor l s) l := rfl

theorem line_point_inverse (l : Vertex) (s : Fin 9) : lineFor (pointFor l s) s = l := by
  unfold lineFor pointFor
  have h : l.1 - (s.val : ZMod 11) + (s.val : ZMod 11) = l.1 := by ring
  apply Prod.ext
  · exact h
  · change l.1 * (l.1 - (s.val : ZMod 11)) + l.2 -
        (l.1 - (s.val : ZMod 11) + (s.val : ZMod 11)) *
            (l.1 - (s.val : ZMod 11)) = l.2
    rw [h]
    ring

theorem unique_line {p q a b : Vertex} (hpq : p ≠ q)
    (pa : through p a) (qa : through q a) (pb : through p b) (qb : through q b) :
    a = b := by
  unfold through at pa qa pb qb
  have hx : p.1 ≠ q.1 := by
    intro hx
    exact hpq (Prod.ext hx (by rw [pa, qa, hx]))
  have hm : a.1 = b.1 := by
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have hf : (a.1 - b.1)*(p.1-q.1) = 0 := by linear_combination -pa + qa + pb - qb
    rcases mul_eq_zero.mp hf with he | he
    · exact sub_eq_zero.mp he
    · exact False.elim (hx (sub_eq_zero.mp he))
  exact Prod.ext hm (by rw [hm] at pa; linear_combination pb - pa)

end LargeLoop
