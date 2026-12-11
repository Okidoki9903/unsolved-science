import Std

/-! Arithmetic reduction for orders 2k and 2k+1. The predicate is on k.
The design construction itself is an explicit hypothesis. -/

namespace DiamondOrders

def seeds (s : Nat) : List Nat :=
  List.range' s (20 - s) ++
    if s = 3 then [21, 22] else [21, 22, 23, 24, 26, 27, 29, 31]

def admissible (t : Nat) : Prop :=
  5 ≤ t ∧ (t = 8 ∨ t = 9 ∨ t % 6 = 1 ∨ t % 6 = 5)

def closed (s : Nat) (P : Nat → Prop) : Prop :=
  ∀ t m r : Nat, admissible t → m ≤ t → r ≤ t → P t →
    (m = 0 ∨ (s ≤ m ∧ P m)) → (r = 0 ∨ (s ≤ r ∧ P r)) →
    P (4 * t + m + r)

/-- The three alternatives use zero, one, or two nonempty extra groups. -/
private def fits (s k t : Nat) : Prop :=
  k = 4*t ∨ (4*t+s ≤ k ∧ k ≤ 5*t) ∨ (4*t+2*s ≤ k ∧ k ≤ 6*t)

private theorem cover (s k : Nat) (hs : s = 3 ∨ s = 5) (hk : s ≤ k)
    (outside : k ∉ seeds s) : ∃ t, admissible t ∧ fits s k t := by
  by_cases big : 54 ≤ k
  · -- Choose the least t coprime to six with k ≤ 6t.
    by_cases a : k % 36 ≤ 6
    · exact ⟨6*(k/36)+1, by unfold admissible; omega, Or.inr (Or.inr (by omega))⟩
    by_cases b : k % 36 ≤ 30
    · exact ⟨6*(k/36)+5, by unfold admissible; omega, Or.inr (Or.inr (by omega))⟩
    exact ⟨6*(k/36)+7, by unfold admissible; omega, Or.inr (Or.inr (by omega))⟩
  have lo : 20 ≤ k := by
    by_cases h : 20 ≤ k
    · exact h
    exfalso
    apply outside
    exact List.mem_append.mpr (Or.inl (List.mem_range'.mpr ⟨k-s, by omega, by omega⟩))
  have choices : fits s k 5 ∨ fits s k 7 ∨ fits s k 8 ∨ fits s k 9 := by
    rcases hs with rfl | rfl <;> simp [seeds] at outside <;> unfold fits <;> omega
  rcases choices with h | h | h | h
  · exact ⟨5, by unfold admissible; omega, h⟩
  · exact ⟨7, by unfold admissible; omega, h⟩
  · exact ⟨8, by unfold admissible; omega, h⟩
  · exact ⟨9, by unfold admissible; omega, h⟩

theorem reduction (s : Nat) (hs : s = 3 ∨ s = 5) (P : Nat → Prop)
    (base : ∀ k ∈ seeds s, P k) (step : closed s P) :
    ∀ k, s ≤ k → P k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h : k ∈ seeds s
    · exact base k h
    obtain ⟨t, ht, hf⟩ := cover s k hs hk h
    have bounds : s ≤ t ∧ t < k := by
      have := ht.1
      unfold fits at hf
      omega
    have useGroups (m r : Nat) (sum : k = 4*t + m + r)
        (hm : m ≤ t) (hr : r ≤ t) (ms : m = 0 ∨ s ≤ m) (rs : r = 0 ∨ s ≤ r) : P k := by
      rw [sum]
      exact step t m r ht hm hr (ih t bounds.2 bounds.1)
        (ms.imp_right fun x => ⟨x, ih m (by omega) x⟩)
        (rs.imp_right fun x => ⟨x, ih r (by omega) x⟩)
    rcases hf with h | h | h
    · apply useGroups 0 0 <;> omega
    · apply useGroups (k-4*t) 0 <;> omega
    · apply useGroups ((k-4*t)/2) ((k-4*t+1)/2) <;> omega

theorem even (P : Nat → Prop) (base : ∀ k ∈ seeds 5, P k) (step : closed 5 P) :
    ∀ k, 5 ≤ k → P k := reduction 5 (Or.inr rfl) P base step

theorem odd (P : Nat → Prop) (base : ∀ k ∈ seeds 3, P k) (step : closed 3 P) :
    ∀ k, 3 ≤ k → P k := reduction 3 (Or.inl rfl) P base step

end DiamondOrders
