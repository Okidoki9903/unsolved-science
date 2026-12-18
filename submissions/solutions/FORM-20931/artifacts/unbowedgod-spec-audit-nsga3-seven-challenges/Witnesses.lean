/-!
Exact witnesses for the FORM-20931 specification audit (Lean core only, no Mathlib).
Objective vectors are triples of naturals (makespan, cost, energy), all to be minimized.
-/
namespace FORM20931

abbrev Obj := Nat × Nat × Nat

/-- Pareto dominance for minimization. -/
def Dom (a b : Obj) : Prop :=
  a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2 ∧ a ≠ b

instance (a b : Obj) : Decidable (Dom a b) := by unfold Dom; infer_instance

/-! ### W1. The paper's Section 1 claim "No single schedule simultaneously minimizes all three"
is not a theorem of its Section 3 model.  One task, two VMs (fast-cheap-efficient versus slow):
`schedule v` runs the task on VM `v`. -/

/-- VM `true`: 1 s, 1 cost unit, 1 energy unit. VM `false`: 2 s, 3 cost units, 5 energy units. -/
def schedule : Bool → Obj
  | true => (1, 1, 1)
  | false => (2, 3, 5)

theorem ideal_schedule_exists :
    ∃ v, ∀ w, (schedule v).1 ≤ (schedule w).1 ∧ (schedule v).2.1 ≤ (schedule w).2.1 ∧
      (schedule v).2.2 ≤ (schedule w).2.2 := ⟨true, by decide⟩

theorem front_is_singleton : ∀ v, (∀ w, ¬ Dom (schedule w) (schedule v)) ↔ v = true := by
  decide

/-! ### W2. Section 3.3: "each reference point acts as an attractor for at least one population
member" is not implied by nearest-reference association.  Two reference directions on the
bi-objective simplex, (1,0) and (0,1); a population of mutually non-dominated points. -/

/-- Association to the nearest of the rays (1,0), (0,1): squared perpendicular distances are
`y²` and `x²`; ties go to the first ray. -/
def assoc (p : Nat × Nat) : Bool := p.2 * p.2 ≤ p.1 * p.1

def population : List (Nat × Nat) := [(10, 1), (9, 2), (8, 3), (7, 4)]

theorem mutually_nondominated :
    ∀ p ∈ population, ∀ q ∈ population, p ≠ q → ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2) := by decide

/-- The second reference direction attracts nobody. -/
theorem empty_niche : (population.filter fun p => !assoc p) = [] := by decide

/-! ### W3. Section 7.2 offers "worst-case or expected" values as interchangeable robustness goals.
They can select opposite schedules: two equally likely duration scenarios. -/

/-- Makespans of schedules A and B in the two scenarios. -/
def mk : Bool → Nat × Nat
  | true => (1, 10)
  | false => (7, 7)

theorem expected_prefers_A : (mk true).1 + (mk true).2 < (mk false).1 + (mk false).2 := by decide
theorem worst_case_prefers_B :
    max (mk false).1 (mk false).2 < max (mk true).1 (mk true).2 := by decide

/-! ### W4. Section 7.1 asks whether warm starting "converges ... faster than cold-start".  With
unit-step local improvement on `{0,...,n}` and a target that moves when a job arrives, either start
can win, so the question has no answer without an instance distribution and a metric. -/

/-- Steps needed by unit-step search from `s` to the optimum `t`. -/
def steps (s t : Nat) : Nat := (s - t) + (t - s)

theorem warm_can_win : ∃ old new cold, steps old new < steps cold new := ⟨5, 6, 0, by decide⟩
theorem cold_can_win : ∃ old new cold, steps cold new < steps old new := ⟨9, 1, 0, by decide⟩

/-! ### W5. Reporting loophole: a "front" that omits trade-offs can still be mutually
non-dominated, so non-domination alone certifies nothing. -/

def trueFront : List Obj := [(1, 9, 5), (5, 5, 5), (9, 1, 5)]

theorem full_front_ok : ∀ a ∈ trueFront, ∀ b ∈ trueFront, ¬ Dom a b := by decide
theorem one_point_report_passes : ∀ a ∈ [(5, 5, 5)], ∀ b ∈ trueFront, ¬ Dom b a := by decide
theorem one_point_report_incomplete : ∃ b ∈ trueFront, b ∉ [((5, 5, 5) : Obj)] :=
  ⟨(1, 9, 5), by decide, by decide⟩

end FORM20931
