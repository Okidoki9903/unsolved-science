import Std

namespace ThresholdAntichain

inductive Tree where
  | leaf
  | node (left right : Tree)

def leaves : Tree → Nat
  | .leaf => 1
  | .node l r => leaves l + leaves r

inductive Inside (x : Tree) : Tree → Prop where
  | here : Inside x x
  | left {l r} : Inside x l → Inside x (.node l r)
  | right {l r} : Inside x r → Inside x (.node l r)

theorem Inside.trans {x a b} (h : Inside x a) (g : Inside a b) : Inside x b := by
  induction g with
  | here => exact h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Inside.size_le {x t} (h : Inside x t) : leaves x ≤ leaves t := by
  induction h with
  | here => exact Nat.le_refl _
  | left _ ih => simp only [leaves]; omega
  | right _ ih => simp only [leaves]; omega

def childrenBelow (m : Nat) : Tree → Prop
  | .leaf => True
  | .node l r => leaves l < m ∧ leaves r < m

def Minimal (m : Nat) (t : Tree) := m ≤ leaves t ∧ childrenBelow m t

theorem exists_minimal (m : Nat) (t : Tree) (h : m ≤ leaves t) :
    ∃ x, Inside x t ∧ Minimal m x := by
  induction t with
  | leaf => exact ⟨.leaf, .here, h, True.intro⟩
  | node l r il ir =>
    by_cases hl : m ≤ leaves l
    · obtain ⟨x, hx, hm⟩ := il hl
      exact ⟨x, .left hx, hm⟩
    by_cases hr : m ≤ leaves r
    · obtain ⟨x, hx, hm⟩ := ir hr
      exact ⟨x, .right hx, hm⟩
    exact ⟨_, .here, h, Nat.lt_of_not_ge hl, Nat.lt_of_not_ge hr⟩

theorem antichain {m x t} (hx : Inside x t) (hm : Minimal m t)
    (hs : m ≤ leaves x) : x = t := by
  cases hx with
  | here => rfl
  | left g =>
    have ht := hm.2.1
    have hg := g.size_le
    omega
  | right g =>
    have ht := hm.2.2
    have hg := g.size_le
    omega

/-- False retains the order of both children. True also permits a swap at every node. -/
inductive Matches (swaps : Bool) : Tree → Tree → Prop where
  | leaf : Matches swaps .leaf .leaf
  | straight {a b c d} : Matches swaps a c → Matches swaps b d →
      Matches swaps (.node a b) (.node c d)
  | reversed {a b c d} : swaps = true → Matches swaps a d → Matches swaps b c →
      Matches swaps (.node a b) (.node c d)

theorem Matches.size_eq {s a b} (h : Matches s a b) : leaves a = leaves b := by
  induction h with
  | leaf => rfl
  | straight _ _ il ir => simp only [leaves]; omega
  | reversed _ _ _ il ir => simp only [leaves]; omega

theorem Matches.minimal {s a b m} (h : Matches s a b) (ha : Minimal m a) :
    Minimal m b := by
  refine ⟨h.size_eq ▸ ha.1, ?_⟩
  cases h with
  | leaf => trivial
  | straight hl hr =>
    exact ⟨hl.size_eq ▸ ha.2.1, hr.size_eq ▸ ha.2.2⟩
  | reversed _ hl hr =>
    exact ⟨hr.size_eq ▸ ha.2.2, hl.size_eq ▸ ha.2.1⟩

theorem Matches.descendant {s a b x} (h : Matches s a b) (hx : Inside x a) :
    ∃ y, Inside y b ∧ Matches s x y := by
  induction h generalizing x with
  | leaf =>
    cases hx with
    | here => exact ⟨_, .here, .leaf⟩
  | straight hl hr il ir =>
    cases hx with
    | here => exact ⟨_, .here, .straight hl hr⟩
    | left g =>
      obtain ⟨y, hy, hxy⟩ := il g
      exact ⟨y, .left hy, hxy⟩
    | right g =>
      obtain ⟨y, hy, hxy⟩ := ir g
      exact ⟨y, .right hy, hxy⟩
  | reversed hs hl hr il ir =>
    cases hx with
    | here => exact ⟨_, .here, .reversed hs hl hr⟩
    | left g =>
      obtain ⟨y, hy, hxy⟩ := il g
      exact ⟨y, .right hy, hxy⟩
    | right g =>
      obtain ⟨y, hy, hxy⟩ := ir g
      exact ⟨y, .left hy, hxy⟩

/-- Two occurrences separated at their lowest common ancestor. -/
inductive Apart (a b : Tree) : Tree → Prop where
  | fork {l r} : Inside a l → Inside b r → Apart a b (.node l r)
  | left {l r} : Apart a b l → Apart a b (.node l r)
  | right {l r} : Apart a b r → Apart a b (.node l r)

theorem Apart.descendants {a b x y t} (h : Apart a b t)
    (hx : Inside x a) (hy : Inside y b) : Apart x y t := by
  induction h with
  | fork hl hr => exact .fork (hx.trans hl) (hy.trans hr)
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem threshold_iff (swaps : Bool) (m : Nat) (t : Tree) :
    (∃ a b, Apart a b t ∧ Matches swaps a b ∧ m ≤ leaves a) ↔
    (∃ x y, Apart x y t ∧ Matches swaps x y ∧ Minimal m x ∧ Minimal m y) := by
  constructor
  · rintro ⟨a, b, hab, hmatch, hm⟩
    obtain ⟨x, hx, hmin⟩ := exists_minimal m a hm
    obtain ⟨y, hy, hxy⟩ := hmatch.descendant hx
    exact ⟨x, y, hab.descendants hx hy, hxy, hmin, hxy.minimal hmin⟩
  · rintro ⟨x, y, hap, hxy, hmin, _⟩
    exact ⟨x, y, hap, hxy, hmin.1⟩

end ThresholdAntichain
