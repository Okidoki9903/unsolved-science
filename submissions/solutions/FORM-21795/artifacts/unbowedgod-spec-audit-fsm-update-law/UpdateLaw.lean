/-
FORM-21795. Evidence for a spec audit, not a claim of a new result.

Yue, Yan, Chen, Deng, "State space optimization of finite state machines from the viewpoint of control
theory", FITEE 22(12) (2021) 1598-1609, Section 4, p. 1606. `T` and `Tnew` are the dynamical matrices of
an FSM before and after merging all states with identical blocks:
"An open question: does the relation Tnew=g(T) between Tnew and T exist? If yes, what is it?"

The catalog source (Yue and Yan, IEEE TCAS-II, doi 10.1109/TCSII.2021.3095144) says it answers this.
Below is a short machine-checked answer: `Tnew = P * T * (S ⊗ I)`, where `P` merges states with identical
blocks and `S` picks one representative of each class; both depend on `T` alone.
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

open Matrix Kronecker

namespace FSM

variable {X U : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]

/-- Structure (dynamical) matrix: column `(x, u)` is the unit vector of the next state `f x u`, as in
`x(t+1) = T ⋉ x(t) ⋉ u(t)`. Block `x` consists of the columns `(x, u)`. -/
def T (f : X → U → X) : Matrix X (X × U) ℕ := fun y q => if f q.1 q.2 = y then 1 else 0

/-- Block `x` of a matrix with columns indexed by `X × U`. -/
def Blk (M : Matrix X (X × U) ℕ) (x : X) : Matrix X U ℕ := fun y u => M y (x, u)

/-- States with identical blocks. -/
def same (M : Matrix X (X × U) ℕ) : Setoid X := Setoid.ker (Blk M)

/-- The merged state set. -/
abbrev Merged (M : Matrix X (X × U) ℕ) := Quotient (same M)

noncomputable instance (M : Matrix X (X × U) ℕ) : DecidableEq (Merged M) := Classical.decEq _

noncomputable instance (M : Matrix X (X × U) ℕ) : Fintype (Merged M) :=
  Fintype.ofFinite _

/-- Merging matrix. -/
noncomputable def P (M : Matrix X (X × U) ℕ) : Matrix (Merged M) X ℕ :=
  fun y x => if Quotient.mk (same M) x = y then 1 else 0

/-- Representative matrix. -/
noncomputable def S (M : Matrix X (X × U) ℕ) : Matrix X (Merged M) ℕ :=
  fun x y => if y.out = x then 1 else 0

/-- The update law. It is a function of the dynamical matrix alone. -/
noncomputable def g (M : Matrix X (X × U) ℕ) : Matrix (Merged M) (Merged M × U) ℕ :=
  P M * M * (S M ⊗ₖ (1 : Matrix U U ℕ))

theorem eq_of_blk {f : X → U → X} {x x' : X} (h : Blk (T f) x = Blk (T f) x') : f x = f x' := by
  funext u
  have h1 := congrFun (congrFun h (f x u)) u
  simp only [Blk, T, ite_true] at h1
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- Transition function of the machine obtained by merging states with identical blocks. -/
def merged (f : X → U → X) (y : Merged (T f)) (u : U) : Merged (T f) :=
  Quotient.lift (fun x => Quotient.mk (same (T f)) (f x u))
    (fun x x' (h : Blk (T f) x = Blk (T f) x') => by
      show Quotient.mk (same (T f)) (f x u) = Quotient.mk (same (T f)) (f x' u)
      rw [eq_of_blk h]) y

/-- The merged machine simulates the original one. -/
theorem merged_mk (f : X → U → X) (x : X) (u : U) :
    merged f (Quotient.mk (same (T f)) x) u = Quotient.mk (same (T f)) (f x u) := rfl

/-- **Update law.** The dynamical matrix of the merged machine is `g (T f)`. -/
theorem update_law (f : X → U → X) : T (merged f) = g (T f) := by
  ext y ⟨z, u⟩
  simp only [g, Matrix.mul_apply, P, S, T, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul]
  have hz : merged f z u = Quotient.mk (same (T f)) (f z.out u) := by
    conv_lhs => rw [← Quotient.out_eq z]
    rfl
  rw [hz]
  simp [T]

end FSM
