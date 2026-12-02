import Std

namespace TerminalPairRate

inductive Tree where
  | leaf
  | branch (left right : Tree)
  deriving DecidableEq

def leaves : Tree → Nat
  | .leaf => 1
  | .branch l r => leaves l + leaves r

/-- Terminal occurrences in their left-to-right order. Multiple copies are retained. -/
def terminals (m : Nat) : Tree → List Tree
  | .leaf => if m ≤ 1 then [.leaf] else []
  | .branch l r =>
    if m ≤ leaves l ∨ m ≤ leaves r then terminals m l ++ terminals m r
    else if m ≤ leaves (.branch l r) then [.branch l r] else []

def selectTerminal (m : Nat) : Tree → Tree
  | .leaf => .leaf
  | .branch l r =>
    if m ≤ leaves l then selectTerminal m l
    else if m ≤ leaves r then selectTerminal m r else .branch l r

theorem select_mem (m : Nat) (t : Tree) (h : m ≤ leaves t) :
    selectTerminal m t ∈ terminals m t := by
  induction t with
  | leaf => simpa [terminals, selectTerminal, leaves] using h
  | branch l r il ir =>
    by_cases hl : m ≤ leaves l
    · have hsome : m ≤ leaves l ∨ m ≤ leaves r := Or.inl hl
      simpa [terminals, selectTerminal, hl, hsome] using
        List.mem_append_left (terminals m r) (il hl)
    by_cases hr : m ≤ leaves r
    · have hsome : m ≤ leaves l ∨ m ≤ leaves r := Or.inr hr
      simpa [terminals, selectTerminal, hl, hr, hsome] using
        List.mem_append_right (terminals m l) (ir hr)
    simp [terminals, selectTerminal, hl, hr, h]

/-- Choosing a terminal in each higher-threshold occurrence gives a sublist of actual lower-threshold occurrences. -/
theorem selected_sublist {m k : Nat} (hmk : m ≤ k) (t : Tree) :
    ((terminals k t).map (selectTerminal m)).Sublist (terminals m t) := by
  induction t with
  | leaf =>
    by_cases hk : k ≤ 1
    · have hm := Nat.le_trans hmk hk
      simp [terminals, selectTerminal, hk, hm]
    · simp [terminals, hk]
  | branch l r il ir =>
    by_cases hk : k ≤ leaves l ∨ k ≤ leaves r
    · have hm : m ≤ leaves l ∨ m ≤ leaves r := hk.imp (Nat.le_trans hmk) (Nat.le_trans hmk)
      simpa [terminals, hk, hm, List.map_append] using il.append ir
    by_cases hs : k ≤ leaves (.branch l r)
    · have he : terminals k (.branch l r) = [.branch l r] := by simp [terminals, hk, hs]
      rw [he, List.map_singleton, List.singleton_sublist]
      exact select_mem m _ (Nat.le_trans hmk hs)
    · have he : terminals k (.branch l r) = [] := by simp [terminals, hk, hs]
      rw [he, List.map_nil]
      exact List.nil_sublist _

def pairs {α : Type} [DecidableEq α] : List α → Nat
  | [] => 0
  | x :: xs => xs.count x + pairs xs

theorem count_map_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (x : α) (xs : List α) :
    xs.count x ≤ (xs.map f).count (f x) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    by_cases hy : y = x
    · subst y
      simp [List.count_cons_self, ih]
    by_cases hf : f y = f x
    · simp only [List.map_cons, List.count_cons_of_ne hy, hf, List.count_cons_self]
      omega
    · simpa only [List.map_cons, List.count_cons_of_ne hy, List.count_cons_of_ne hf] using ih

theorem pairs_map_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (xs : List α) : pairs xs ≤ pairs (xs.map f) := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    exact Nat.add_le_add (count_map_le f x xs) ih

theorem pairs_sublist_le {α : Type} [DecidableEq α] {xs ys : List α}
    (h : xs.Sublist ys) : pairs xs ≤ pairs ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [pairs]; omega
  | cons_cons a h ih => exact Nat.add_le_add (List.Sublist.count_le a h) ih

/-- The actual number of equal terminal pairs decreases as the threshold increases. -/
theorem terminal_pairs_antitone {m k : Nat} (h : m ≤ k) (t : Tree) :
    pairs (terminals k t) ≤ pairs (terminals m t) :=
  Nat.le_trans (pairs_map_le (selectTerminal m) _) (pairs_sublist_le (selected_sublist h t))

-- These integer inequalities certify log(rho / theta^2) / log(1/rho) > 7/10.
theorem ordered_rate_margin :
    1075^10 * 100000^17 < 27467^17 * 10000^10 := by decide

theorem unordered_rate_margin :
    48610^20 * 100000^17 < 43175^17 * 100000^20 := by decide

#print axioms terminal_pairs_antitone
#print axioms ordered_rate_margin
#print axioms unordered_rate_margin

end TerminalPairRate
