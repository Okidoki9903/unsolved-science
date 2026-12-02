import Std

namespace DrawnWidth

inductive Tree where
  | tip
  | fork (left right : Tree)
deriving DecidableEq

def height : Tree → Nat
  | .tip => 0
  | .fork a b => max (height a) (height b) + 1

def leaves : Tree → Nat
  | .tip => 1
  | .fork a b => leaves a + leaves b

def above (h x : Nat) : Nat := if h < x then 1 else 0

def cross (h parent child : Nat) : Nat :=
  if child ≤ h ∧ h < parent then 1 else 0

def width (h : Nat) : Tree → Nat
  | .tip => 0
  | .fork a b => width h a + width h b +
      cross h (height (.fork a b)) (height a) + cross h (height (.fork a b)) (height b)

def tall (h : Nat) : Tree → Nat
  | .tip => 0
  | .fork a b => tall h a + tall h b + above h (height (.fork a b))

def shortCount (h : Nat) : Tree → Nat
  | .tip => 0
  | .fork a b => shortCount h a + shortCount h b +
      (if height (.fork a b) ≤ h then 1 else 0)

private theorem edge_cut (h p c : Nat) (hc : c < p) :
    above h c + cross h p c = above h p := by
  unfold above cross
  split <;> split <;> split <;> omega

theorem width_identity (h : Nat) (t : Tree) :
    width h t = tall h t + above h (height t) := by
  induction t with
  | tip => simp [width, tall, height, above]
  | fork a b ia ib =>
    have la : height a < height (.fork a b) :=
      Nat.lt_succ_of_le (Nat.le_max_left _ _)
    have lb : height b < height (.fork a b) :=
      Nat.lt_succ_of_le (Nat.le_max_right _ _)
    have pa := edge_cut h _ _ la
    have pb := edge_cut h _ _ lb
    simp only [width, tall, ia, ib]
    omega

theorem partition (h : Nat) (t : Tree) :
    tall h t + shortCount h t + 1 = leaves t := by
  induction t with
  | tip => rfl
  | fork a b ia ib =>
    simp only [tall, shortCount, leaves, above]
    split <;> split <;> omega

theorem cut_complement (h : Nat) (t : Tree) (ht : h < height t) :
    width h t + shortCount h t = leaves t := by
  have a := width_identity h t
  have b := partition h t
  simp [above, ht] at a
  omega

end DrawnWidth
