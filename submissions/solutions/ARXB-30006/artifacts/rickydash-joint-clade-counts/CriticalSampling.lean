import Std

namespace CriticalSampling

/-- A rooted binary tree with one leaf at each terminal vertex. -/
inductive Tree where
  | leaf
  | join (left right : Tree)

def leaves : Tree → Nat
  | .leaf => 1
  | .join a b => leaves a + leaves b

/-- Reward summed along the path to each individual leaf. -/
def leafRewards (g : Nat → Rat) : Tree → List Rat
  | .leaf => [0]
  | .join a b =>
      (leafRewards g a ++ leafRewards g b).map (fun s => g (leaves a + leaves b) + s)

/-- Reward summed once at each internal vertex. -/
def internalTotal (f : Nat → Rat) : Tree → Rat
  | .leaf => 0
  | .join a b => f (leaves a + leaves b) + internalTotal f a + internalTotal f b

theorem length_leafRewards (g : Nat → Rat) (t : Tree) :
    (leafRewards g t).length = leaves t := by
  induction t with
  | leaf => rfl
  | join a b ha hb => simp [leafRewards, leaves, ha, hb]

private theorem sum_shift (xs : List Rat) (a : Rat) :
    (xs.map (fun x => a + x)).sum = (xs.length : Rat) * a + xs.sum := by
  induction xs with
  | nil => simp <;> grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    grind

private theorem sum_join (xs ys : List Rat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp <;> grind
  | cons x xs ih =>
    simp only [List.cons_append, List.sum_cons, ih]
    grind

/-- Averaging over a tagged leaf charges each internal vertex once per descendant leaf. -/
theorem leaf_vertex_identity (g : Nat → Rat) (t : Tree) :
    (leafRewards g t).sum = internalTotal (fun j => (j : Rat) * g j) t := by
  induction t with
  | leaf => simp [leafRewards, internalTotal] <;> grind
  | join a b ha hb =>
    simp only [leafRewards, internalTotal, sum_shift, List.length_append, length_leafRewards,
      sum_join, ha, hb]
    grind

/-- We may restrict the path reward to vertices above a finite size cutoff. -/
theorem stopped_leaf_identity (g : Nat → Rat) (m : Nat) (t : Tree) :
    (leafRewards (fun j => if m < j then g j else 0) t).sum =
      internalTotal (fun j => (j : Rat) * (if m < j then g j else 0)) t :=
  leaf_vertex_identity _ _

#print axioms leaf_vertex_identity
#print axioms stopped_leaf_identity

end CriticalSampling
