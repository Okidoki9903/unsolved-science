import Std

/-! A row is (star centre, hub, hub, tip, tip). Both graphs use the same
four leaves. The diamond omits just the edge between the two tips. -/

namespace SmallDiamond

abbrev Row := Nat × Nat × Nat × Nat × Nat
abbrev Edge := Nat × Nat

def vertices : Row → List Nat
  | (x,a,b,c,d) => [x,a,b,c,d]

def edge (x y : Nat) : Edge := (min x y, max x y)

def stars : Row → List Edge
  | (x,a,b,c,d) => [edge x a, edge x b, edge x c, edge x d]

def diamonds : Row → List Edge
  | (_,a,b,c,d) => [edge a b, edge a c, edge a d, edge b c, edge b d]

def pairs (n : Nat) : List Edge :=
  (List.range n).flatMap fun y => (List.range y).map fun x => (x,y)

abbrev Covers (n h : Nat) (rows : List Row) : Prop :=
  (∀ r ∈ rows, (vertices r).Nodup ∧ ∀ x ∈ vertices r, x < n) ∧
  (∀ e ∈ pairs n, (rows.flatMap stars).count e = 4*h ∧
                 (rows.flatMap diamonds).count e = 5*h)

def eight : List Row :=
  [(0,6,7,4,5), (0,2,3,4,5), (0,2,3,5,6), (0,2,3,1,7),
   (1,5,7,4,6), (1,0,2,4,7), (1,0,3,4,6), (1,2,3,0,6),
   (2,4,6,5,7), (2,5,6,4,7), (2,0,1,3,5), (2,1,3,6,7),
   (3,4,5,6,7), (3,4,7,5,6), (3,0,1,2,5), (3,1,2,4,7),
   (4,0,2,5,7), (4,0,3,6,7), (4,1,2,5,6), (5,0,1,6,7),
   (5,1,2,4,6), (5,1,3,4,7), (6,0,1,4,7), (6,0,3,4,5),
   (6,2,3,5,7), (7,0,1,5,6), (7,0,2,4,6), (7,1,3,4,5)]

/-- Reading the present edges in a fixed order forgets all row labels. -/
def projections (layer : Row → List Edge) : List (List Edge) :=
  eight.map fun r => (pairs 8).filter fun e => (layer r).contains e

theorem order8 : eight.length = 28 ∧ Covers 8 1 eight := by decide +kernel

theorem order8_projections :
    (projections stars).eraseDups.length = 26 ∧
    (projections diamonds).eraseDups.length = 28 := by decide +kernel

def six : List Row :=
  [(0,1,3,2,4), (0,2,4,1,3), (0,1,5,2,3), (0,2,3,1,5),
   (0,1,5,2,4), (0,3,4,2,5), (0,4,5,2,3), (3,2,4,0,1),
   (3,0,5,1,2), (3,1,5,0,2), (3,2,5,0,1), (3,4,5,0,1),
   (3,4,5,0,2), (3,1,4,2,5), (3,2,5,1,4)]

/-- Translate independently labelled triples by the same residue. -/
def shift (i x : Nat) : Nat := 3*(x/3) + (x+i)%3

def sixRows : List Row :=
  six.flatMap fun (x,a,b,c,d) => (List.range 3).map fun i =>
    (shift i x, shift i a, shift i b, shift i c, shift i d)

theorem order6 : six.length = 15 ∧ sixRows.length = 45 ∧ Covers 6 3 sixRows := by
  decide +kernel

end SmallDiamond
