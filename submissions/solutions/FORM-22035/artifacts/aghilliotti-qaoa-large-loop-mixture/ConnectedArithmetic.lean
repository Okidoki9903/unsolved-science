import Mathlib.Tactic

namespace ConnectedQAOA

private noncomputable def cutoff : ℝ := 6391275408952287 / 10^16
private noncomputable def witness : ℝ := 63912754089522875 / 10^17
private def badEdges : ℝ := 81 * 10^6
private def treeEdges : ℝ := 1089 * 10^22
private def total : ℝ := badEdges + treeEdges

/-- The single rewiring budget cannot remove the certified strict gap. -/
theorem connected_mixture_gap {A : Type*} (f g h : A → ℝ) (s : ℝ)
    (hpeak : ∀ x, f x ≤ s)
    (hs : witness < s)
    (hunit : ∀ x, g x ≤ 1)
    (hsafe : ∀ x, cutoff ≤ f x → g x ≤ 639/1000)
    (hrewire : ∀ x, total * h x ≤ treeEdges * f x + badEdges * g x + 1000) :
    ∃ δ > 0, ∀ x, h x ≤ s - δ := by
  have htotal : 0 < total := by norm_num [total, badEdges, treeEdges]
  have hsep : (639/1000 : ℝ) ≤ cutoff - 1/10000 := by norm_num [cutoff]
  have hbd : cutoff + (badEdges + 1000) / total < witness := by
    norm_num [cutoff, witness, total, badEdges, treeEdges]
  have hsmall : (0 : ℝ) < 7100 / total := div_pos (by norm_num) htotal
  refine ⟨min (7100 / total) (s - (cutoff + (badEdges + 1000) / total)),
    lt_min hsmall (sub_pos.mpr (hbd.trans hs)), ?_⟩
  intro x
  by_cases hcutoff : cutoff ≤ f x
  · have hg : g x ≤ f x - 1/10000 := by linarith [hsafe x hcutoff]
    have hbad : 0 ≤ badEdges := by norm_num [badEdges]
    have hscaled : total * h x ≤ total * s - 7100 := by
      have m₁ := mul_le_mul_of_nonneg_left hg hbad
      have m₂ := mul_le_mul_of_nonneg_left (hpeak x) htotal.le
      unfold total at *
      linarith [hrewire x, show badEdges * (1/10000 : ℝ) = 8100 by norm_num [badEdges]]
    have hnormalized : h x ≤ s - 7100 / total := by
      have hh : h x ≤ (total * s - 7100) / total :=
        (le_div_iff₀ htotal).2 (by simpa [mul_comm] using hscaled)
      convert hh using 1
      field_simp [htotal.ne']
    exact hnormalized.trans (sub_le_sub_left (min_le_left _ _) _)
  · have hfb : f x ≤ cutoff := le_of_not_ge hcutoff
    have hgood : 0 ≤ treeEdges := by norm_num [treeEdges]
    have hbad : 0 ≤ badEdges := by norm_num [badEdges]
    have hcut : 0 ≤ cutoff := by norm_num [cutoff]
    have hscaled : total * h x ≤ total * cutoff + (badEdges + 1000) := by
      have m₁ := mul_le_mul_of_nonneg_left hfb hgood
      have m₂ := mul_le_mul_of_nonneg_left (hunit x) hbad
      have m₃ := mul_nonneg hbad hcut
      unfold total at *
      linarith [hrewire x]
    have hnormalized : h x ≤ cutoff + (badEdges + 1000) / total := by
      have hh : h x ≤ (total * cutoff + (badEdges + 1000)) / total :=
        (le_div_iff₀ htotal).2 (by simpa [mul_comm] using hscaled)
      convert hh using 1
      field_simp [htotal.ne']
    exact hnormalized.trans (by
      have hmin := min_le_right (7100 / total) (s - (cutoff + (badEdges + 1000) / total))
      linarith)

end ConnectedQAOA
