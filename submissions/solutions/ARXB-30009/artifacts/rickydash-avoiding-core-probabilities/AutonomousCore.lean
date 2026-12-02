import Mathlib.Data.Set.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace AutonomousCore

def Closed {X : Type*} (R : X → X → Prop) (s : Set X) :=
  ∀ ⦃x z⦄, x ∈ s → R x z → z ∈ s

/-- Intersect a closed rectangular trap with a cylinder over a closed
subsystem trap. Effective autonomy is expressed by the projection of steps. -/
theorem refine_rectangle {X Y : Type*} (R : X × Y → X × Y → Prop) (C : X → X → Prop)
    (projects : ∀ v w, R v w → C v.1 w.1) (s s' : Set X) (t : Set Y)
    (orig : Closed R (s ×ˢ t)) (inner : Closed C s') (sub : s' ⊆ s) :
    Closed R (s' ×ˢ t) := by
  intro v w hv hstep
  have hbase : v ∈ s ×ˢ t := ⟨sub hv.1,hv.2⟩
  exact ⟨inner hv.1 (projects v w hstep), (orig hbase hstep).2⟩

def first (a x y : Bool) := (xor (xor x y) a,y)
def second (b x y : Bool) := (x,xor (xor x y) b)

theorem unique_fixed : ∀ a b x y : Bool,
    (first a x y = (x,y) ∧ second b x y = (x,y)) ↔ (x,y) = (b,a) := by decide

theorem complement_closed : ∀ a b x y : Bool, (x,y) ≠ (b,a) →
    first a x y ≠ (b,a) ∧ second b x y ≠ (b,a) := by decide

/-- Two-term Bonferroni at N=40 already exceeds 0.002 percent. -/
theorem floor_at_forty :
    (100 : ℚ) * (1/(32*40*39) - (1/(32*40*39))^2/2) > 1/500 := by norm_num

end AutonomousCore
