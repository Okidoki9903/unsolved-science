import Mathlib

/-!
# SOC-20608 audit witness: a three-agent capacity network with empty Stand Alone core

Agents share one source node reached through parallel links. Each link costs 1 and carries at most
two agents. The stand-alone cost of a coalition is the least number of links serving it. This is a
genuine (feasible-set, minimum-cost) combinatorial optimization problem, its cost is subadditive,
and yet no efficient cost allocation passes the Stand Alone test. The witness is elementary: it
shows that "exhibit a network problem whose core is empty" cannot count as a result for SOC-20608.
-/

namespace SOC20608

/-- `k` parallel capacity-2 links serve coalition `S` when its members can be assigned to links
with at most two agents per link. -/
def Serves (S : Finset (Fin 3)) (k : ℕ) : Prop :=
  ∃ f : Fin 3 → Fin 3, (∀ i ∈ S, (f i).val < k) ∧
    ∀ l : Fin 3, (S.filter fun i => f i = l).card ≤ 2

/-- The stand-alone (minimum) cost of a coalition. -/
def cost (S : Finset (Fin 3)) : ℕ := (S.card + 1) / 2

lemma cost_le_two : ∀ S : Finset (Fin 3), cost S ≤ 2 := by unfold cost; decide

set_option maxRecDepth 4000 in
/-- `cost S` really is the optimal value of the network problem. -/
theorem cost_isLeast : ∀ S : Finset (Fin 3), IsLeast {k | Serves S k} (cost S) := by
  intro S
  constructor
  · show Serves S (cost S)
    unfold Serves cost
    revert S; decide
  · intro k hk
    have hlow : ∀ S : Finset (Fin 3), ∀ m : Fin 3, m.val < cost S → ¬ Serves S m.val := by
      unfold Serves cost; decide
    by_contra hlt
    push Not at hlt
    have h3 : cost S ≤ 2 := cost_le_two S
    exact hlow S ⟨k, by omega⟩ hlt hk

/-- The cost is subadditive, so cooperation is always (weakly) efficient. -/
theorem cost_subadditive : ∀ S T : Finset (Fin 3), Disjoint S T → cost (S ∪ T) ≤ cost S + cost T := by
  unfold cost; decide

/-- An efficient allocation passing every Stand Alone test. -/
def InCore (x : Fin 3 → ℝ) : Prop :=
  ∑ i, x i = cost Finset.univ ∧ ∀ S : Finset (Fin 3), ∑ i ∈ S, x i ≤ cost S

/-- The Stand Alone core is empty. -/
theorem core_empty : ¬ ∃ x, InCore x := by
  rintro ⟨x, he, hS⟩
  have h01 := hS {0, 1}
  have h02 := hS {0, 2}
  have h12 := hS {1, 2}
  have c1 : cost {0, 1} = 1 := by decide
  have c2 : cost {0, 2} = 1 := by decide
  have c3 : cost {1, 2} = 1 := by decide
  have c4 : cost Finset.univ = 2 := by decide
  rw [c1, Finset.sum_pair (by decide)] at h01
  rw [c2, Finset.sum_pair (by decide)] at h02
  rw [c3, Finset.sum_pair (by decide)] at h12
  rw [c4, Fin.sum_univ_three] at he
  push_cast at *
  linarith

end SOC20608
