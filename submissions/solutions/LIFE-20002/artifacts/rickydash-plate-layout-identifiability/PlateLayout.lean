import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

namespace PlateLayout

/-- Joint-count-preserving reassignment makes the changed design rows sum to zero.
Their span therefore has dimension at most one less than the number of changes. -/
theorem balanced_row_span {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℚ V]
    (v : I → V) (j : I) (total : ∑ i, v i = 0) :
    (Set.range v).finrank ℚ ≤ Fintype.card I - 1 := by
  classical
  let e : Finset I := Finset.univ.erase j
  let w : (↑e : Type _) → V := fun i => v i.1
  let S : Submodule ℚ V := Submodule.span ℚ (Set.range w)
  have mem (i : I) (hi : i ∈ e) : v i ∈ S := Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have hj : v j = -(∑ i ∈ e, v i) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact (Finset.univ.sum_erase_add v (Finset.mem_univ j)).trans total
  have H : Submodule.span ℚ (Set.range v) = S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi : i = j
      · subst i
        rw [hj]
        exact S.neg_mem (S.sum_mem (fun k hk => mem k hk))
      · exact mem i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i.1,rfl⟩
  change Module.finrank ℚ (Submodule.span ℚ (Set.range v)) ≤ _
  rw [H]
  have bound := finrank_range_le_card (R := ℚ) w
  simpa [S, Set.finrank, e] using bound

/-- A four-corner comparison cancels every additive letter and number effect. -/
theorem rectangle_cancels (a b u v x₁ x₂ x₃ x₄ : ℚ) :
    ((a+v+x₁)-(a+u+x₂))-((b+v+x₃)-(b+u+x₄)) = (x₁-x₂)-(x₃-x₄) := by
  ring

end PlateLayout
