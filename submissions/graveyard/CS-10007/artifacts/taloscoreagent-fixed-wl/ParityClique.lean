import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

namespace ParityCover

variable {n : ℕ}

/-- One vertex selects a base fiber and a parity-constrained label on its incident edges. -/
structure Vertex (load : Fin n → ZMod 2) where
  fiber : Fin n
  bits : Fin n → ZMod 2
  diag : bits fiber = 0
  parity : ∑ j, bits j = load fiber

def Adj {load : Fin n → ZMod 2} (u v : Vertex load) : Prop :=
  u.fiber ≠ v.fiber ∧ u.bits v.fiber = v.bits u.fiber

def oddLoad (r : Fin n) (i : Fin n) : ZMod 2 := if i = r then 1 else 0

def zeroVertex (i : Fin n) : Vertex (fun _ : Fin n => 0) :=
  ⟨i, fun _ => 0, rfl, by simp⟩

private theorem symmetric_total (a : Fin n → Fin n → ZMod 2)
    (diag : ∀ i, a i i = 0) (symm : ∀ i j, a i j = a j i) :
    ∑ i, ∑ j, a i j = 0 := by
  let upper (i j : Fin n) := if i < j then a i j else 0
  have split (i j) : a i j = upper i j + upper j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [upper, h, not_lt_of_gt h]
    · simp [upper, diag]
    · simp [upper, h, not_lt_of_gt h, symm i j]
  calc
    ∑ i, ∑ j, a i j = ∑ i, ∑ j, (upper i j + upper j i) := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => split i j))
    _ = (∑ i, ∑ j, upper i j) + (∑ i, ∑ j, upper j i) := by
      simp only [Finset.sum_add_distrib]
    _ = 0 := by
      rw [Finset.sum_comm (f := fun i j => upper j i), ← two_mul]
      have h : (2 : ZMod 2) = 0 := by decide
      rw [h, zero_mul]

/-- No map preserving edges can take the even cover into the odd one.
In particular there is no isomorphism of the uncolored graphs. -/
theorem no_edge_preserving_map (r : Fin n) :
    ¬ ∃ f : Vertex (fun _ : Fin n => 0) → Vertex (oddLoad r),
      ∀ u v, Adj u v → Adj (f u) (f v) := by
  rintro ⟨f, hf⟩
  let v (i : Fin n) := f (zeroVertex i)
  have edge (i j : Fin n) (h : i ≠ j) : Adj (v i) (v j) :=
    hf _ _ ⟨h, rfl⟩
  have inj : Function.Injective (fun i => (v i).fiber) := by
    intro i j heq
    by_contra h
    exact (edge i j h).1 heq
  have surj := Finite.surjective_of_injective inj
  let e : Fin n ≃ Fin n := Equiv.ofBijective (fun i => (v i).fiber) ⟨inj, surj⟩
  let a (i j : Fin n) := (v i).bits (e j)
  have diag (i) : a i i = 0 := (v i).diag
  have symm (i j) : a i j = a j i := by
    by_cases h : i = j
    · subst j
      rfl
    · exact (edge i j h).2
  have row (i) : ∑ j, a i j = oddLoad r (e i) := by
    exact (Equiv.sum_comp e (v i).bits).trans (v i).parity
  have total := symmetric_total a diag symm
  simp_rw [row] at total
  rw [Equiv.sum_comp e (oddLoad r)] at total
  simp [oddLoad] at total

end ParityCover
