import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

namespace ConwayQuotient

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def incidence (f : V → I) : Matrix V I ℤ :=
  Matrix.of fun x i => if f x = i then 1 else 0

def ones (α β : Type*) : Matrix α β ℤ := Matrix.of fun _ _ => 1

omit [Fintype V] [DecidableEq V] in
private theorem selectRow (f : V → I) (D : Matrix I I ℤ) (x : V) (j : I) :
    (incidence f * D) x j = D (f x) j := by
  classical
  simp [Matrix.mul_apply, incidence, ite_mul]

/-- An equitable partition of a (99,14,1,2) graph into cells of size 11
forces the same quadratic identity for its quotient, with 22 on the all-ones matrix. -/
theorem equitable_quotient (f : V → I) (onto : Function.Surjective f)
    (sizes : ∀ j, (Finset.univ.filter fun x => f x = j).card = 11)
    (A : Matrix V V ℤ) (B : Matrix I I ℤ)
    (srg : A * A + A = 12 • (1 : Matrix V V ℤ) + 2 • ones V V)
    (equitable : A * incidence f = incidence f * B) :
    B * B + B = 12 • (1 : Matrix I I ℤ) + 22 • ones I I := by
  classical
  have count (x : V) (j : I) : (ones V V * incidence f) x j = 11 := by
    simpa [Matrix.mul_apply, incidence, ones, Finset.sum_ite_irrel, Finset.sum_boole]
      using congrArg (fun k : ℕ => (k : ℤ)) (sizes j)
  have h : incidence f * (B * B + B) = (12 • (1 : Matrix V V ℤ) + 2 • ones V V) * incidence f := by
    calc
      _ = (incidence f * B) * B + incidence f * B := by
        rw [Matrix.mul_add, Matrix.mul_assoc]
      _ = (A * incidence f) * B + A * incidence f := by rw [equitable]
      _ = (A * A + A) * incidence f := by
        rw [Matrix.mul_assoc, ← equitable, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [srg]
  ext i j
  obtain ⟨x, rfl⟩ := onto i
  have entry := congrArg (fun M : Matrix V I ℤ => M x j) h
  rw [selectRow, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul] at entry
  simp only [Matrix.add_apply, Matrix.smul_apply, count] at entry ⊢
  have scalar : (2 : ℕ) • (11 : ℤ) = (22 : ℕ) • (1 : ℤ) := by decide
  simpa only [incidence, ones, Matrix.of_apply, Matrix.one_apply, scalar] using entry

/-- Seven rows of the nine-column relaxation, with both free columns equal to two. -/
def sevenRows (i : Fin 7) (j : Fin 9) : ℕ :=
  if i.val = j.val then 4 else if j.val < 7 then 1 else 2

private def active (i : Fin 7) : Fin 9 := ⟨i.val, by omega⟩

/-- The seven-row lower bound satisfies every required mutual row equation. -/
theorem seven_rows_compatible :
    (∀ i j, sevenRows i j ≤ 11) ∧
    (∀ i, ∑ j, sevenRows i j = 14) ∧
    (∀ i, sevenRows i (active i) % 2 = 0) ∧
    (∀ i j, sevenRows i (active j) = sevenRows j (active i)) ∧
    (∀ i j, (∑ t, sevenRows i t * sevenRows j t) + sevenRows i (active j) =
      22 + if i = j then 12 else 0) := by
  decide

end ConwayQuotient
