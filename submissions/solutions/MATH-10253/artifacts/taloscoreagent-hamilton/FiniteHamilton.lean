import Std

/-!
# Tight Hamilton decompositions of complete uniform hypergraphs

For MATH-10253, the listed cycles partition all hyperedges in seven finite
instances: ranks 4 and 6 on ten vertices, ranks 4 and 7 on eleven,
and ranks 5, 6 and 7 on twelve vertices.
The spanning theorems check every cycle visits each vertex precisely once.
The seven coverage theorems check the multiset of consecutive hyperedges.
-/

namespace FiniteHamilton

/-- All k-subsets of the vertices 0,...,n-1, encoded in binary. At vertex n
    the two cases are omitting it or adjoining it to a k-subset. -/
def subsetMasks : Nat → Nat → List Nat
  | _, 0 => [0]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
    subsetMasks n (k + 1) ++ (subsetMasks n k).map (fun m => m + 2^n)

/-- All consecutive windows of a prescribed length in a circular ordering.
    On an ordering of distinct vertices, the sum of these powers of two is the
    characteristic mask of the unordered window. -/
def windows (k : Nat) (order : List Nat) : List Nat :=
  (List.range order.length).map fun i =>
    ((List.range k).map (fun j => 2^(order[(i+j)%order.length]!))).sum

/-- Rotate the first m vertex labels and fix the other labels. -/
def develop (m count : Nat) (starter : List Nat) : List (List Nat) :=
  (List.range count).map fun t => starter.map fun v => if v < m then (v+t)%m else v

def ten : List (List Nat) :=
  [[0,1,3,8,2,7,5,6,4,9], [0,1,9,7,6,3,5,2,4,8], [0,1,2,4,7,6,8,9,3,5]].flatMap
    (develop 7 7)

def eleven : List (List Nat) :=
  develop 10 5 [10,0,9,8,7,1,6,2,3,4,5] ++
  develop 10 5 [10,0,8,1,2,9,4,7,6,3,5] ++
  develop 10 10 [10,0,4,8,7,2,6,5,9,1,3] ++
  develop 10 10 [10,0,6,7,4,1,9,3,8,2,5]

def twelveFive : List (List Nat) :=
  develop 12 12 [0,1,10,4,9,7,3,11,2,6,8,5] ++
  develop 12 12 [0,2,4,10,5,7,11,9,6,1,3,8] ++
  develop 12 12 [0,1,2,7,3,8,4,11,5,6,9,10] ++
  develop 12 12 [0,1,10,2,5,8,4,6,9,11,7,3] ++
  develop 12 12 [0,1,3,10,11,6,5,8,7,4,2,9] ++
  develop 12 6 [0,1,5,9,10,8,2,4,3,11,7,6]

def twelveSix : List (List Nat) :=
  [[11,0,3,9,1,5,7,2,4,10,6,8],
   [11,0,4,5,8,1,3,6,2,7,9,10],
   [11,0,4,6,8,5,7,2,9,1,10,3],
   [11,0,6,2,10,1,7,8,4,3,5,9],
   [11,0,1,6,4,5,9,7,10,8,3,2],
   [11,0,1,7,9,6,2,5,3,8,4,10],
   [11,0,7,5,4,9,6,8,1,3,10,2]].flatMap (develop 11 11)

private def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private def sorted (xs : List Nat) : List Nat := xs.foldr insertNat []

/-- Sorted list equality counts every edge with multiplicity. -/
def covers (n k : Nat) (orders : List (List Nat)) : Bool :=
  sorted (orders.flatMap (windows k)) == sorted (subsetMasks n k)

def isSpanning (n : Nat) (orders : List (List Nat)) : Bool :=
  orders.all fun order => sorted order == List.range n

theorem ten_spanning : ten.length = 21 ∧ isSpanning 10 ten = true := by decide +kernel
theorem eleven_spanning : eleven.length = 30 ∧ isSpanning 11 eleven = true := by decide +kernel
theorem ten_four : covers 10 4 ten = true := by decide +kernel
theorem ten_six : covers 10 6 ten = true := by decide +kernel
theorem eleven_four : covers 11 4 eleven = true := by decide +kernel
theorem eleven_seven : covers 11 7 eleven = true := by decide +kernel

theorem twelve_five_spanning : twelveFive.length = 66 ∧ isSpanning 12 twelveFive = true := by decide +kernel
theorem twelve_six_spanning : twelveSix.length = 77 ∧ isSpanning 12 twelveSix = true := by decide +kernel
theorem twelve_five : covers 12 5 twelveFive = true := by decide +kernel
theorem twelve_six : covers 12 6 twelveSix = true := by decide +kernel
theorem twelve_seven : covers 12 7 twelveFive = true := by decide +kernel

end FiniteHamilton
