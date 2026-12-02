import Std

namespace RulerLayers

abbrev Position := Fin 4

structure Quad where
  a : Position
  b : Position
  c : Position
  d : Position
deriving DecidableEq

def Quad.at (p : Quad) (i : Position) : Position :=
  match i.val with
  | 0 => p.a
  | 1 => p.b
  | 2 => p.c
  | _ => p.d

def Quad.entries (p : Quad) : List Position := [p.a,p.b,p.c,p.d]

theorem entries_eq_values (p : Quad) : p.entries = List.ofFn p.at := by
  rfl

def positions : List Position := List.finRange 4

def allPairs : List (Position × Position) :=
  positions.flatMap fun a => positions.map fun b => (a,b)

def orderedPairs : List (Position × Position) :=
  allPairs.filter fun ab => ab.1 != ab.2

theorem mem_orderedPairs (a b : Position) : (a,b) ∈ orderedPairs ↔ a ≠ b := by
  simp [orderedPairs, allPairs, positions, List.mem_flatMap]

theorem orderedPairs_nodup : orderedPairs.Nodup := by decide

theorem orderedPairs_length : orderedPairs.length = 12 := by decide

def allQuads : List Quad :=
  positions.flatMap fun a =>
    positions.flatMap fun b =>
      positions.flatMap fun c =>
        positions.map fun d => ⟨a,b,c,d⟩

theorem mem_allQuads (p : Quad) : p ∈ allQuads := by
  obtain ⟨a,b,c,d⟩ := p
  simp [allQuads, positions, List.mem_flatMap]

def Quad.inversions (p : Quad) : Nat :=
  (allPairs.filter fun (a,b) => a < b && p.at b < p.at a).length

def Quad.evenPermutation (p : Quad) : Prop :=
  p.entries.Nodup ∧ p.inversions % 2 = 0

instance (p : Quad) : Decidable p.evenPermutation := by
  unfold Quad.evenPermutation
  infer_instance

def evenPermutations : List Quad := allQuads.filter fun p => decide p.evenPermutation

theorem mem_evenPermutations (p : Quad) : p ∈ evenPermutations ↔ p.evenPermutation := by
  simp [evenPermutations, mem_allQuads]

set_option maxRecDepth 10000 in
theorem evenPermutations_inventory :
    evenPermutations.length = 12 ∧ evenPermutations.Nodup := by decide

def pairColumns (a b : Position) : List (Position × Position) :=
  evenPermutations.map fun p => (p.at a,p.at b)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The twelve even permutations act sharply transitively on the ordered
pairs of distinct positions. The permutation conclusion retains multiplicity. -/
theorem pair_columns_perm :
    ∀ a b : Position, a ≠ b → (pairColumns a b).Perm orderedPairs := by decide

theorem pair_columns_nodup (a b : Position) (h : a ≠ b) :
    (pairColumns a b).Nodup :=
  (pair_columns_perm a b h).symm.nodup orderedPairs_nodup

def expressedDifference (marks : Position → Int) (ab : Position × Position) : Int :=
  marks ab.2 - marks ab.1

def directedDifferences (marks : Position → Int) : List Int :=
  orderedPairs.map (expressedDifference marks)

def digit (marks : Position → Int) (p : Quad) (j : Position) : Int :=
  marks (p.at j) - marks (p.at 0)

theorem digit_zero (marks : Position → Int) (p : Quad) : digit marks p 0 = 0 := by
  simp [digit]

def rowDifferences (marks : Position → Int) (a b : Position) : List Int :=
  evenPermutations.map fun p => digit marks p b - digit marks p a

theorem rowDifferences_perm (marks : Position → Int) (a b : Position) (h : a ≠ b) :
    (rowDifferences marks a b).Perm (directedDifferences marks) := by
  have hp := (pair_columns_perm a b h).map (expressedDifference marks)
  have hcancel :
      (fun p => digit marks p b - digit marks p a) =
      (fun p => expressedDifference marks (p.at a,p.at b)) := by
    funext p
    simp only [digit, expressedDifference]
    omega
  simpa only [rowDifferences, directedDifferences, hcancel, pairColumns, List.map_map,
    Function.comp_def] using hp

def digitRow (marks : Position → Int) (b : Position) : List Int :=
  evenPermutations.map fun p => digit marks p b

theorem digitRow_perm (marks : Position → Int) (b : Position) (h : b ≠ 0) :
    (digitRow marks b).Perm (directedDifferences marks) := by
  simpa only [digitRow, rowDifferences, digit_zero, Int.sub_zero] using
    rowDifferences_perm marks 0 b h.symm

def permutationAt (i : Fin evenPermutations.length) : Quad :=
  evenPermutations[i.val]'i.isLt

/-- The indexed columns can be supplied directly to the exact-enumeration
adapter in either of the two graph constructions. -/
theorem indexed_rowDifferences_perm (marks : Position → Int) (a b : Position) (h : a ≠ b) :
    (List.ofFn (fun i => digit marks (permutationAt i) b - digit marks (permutationAt i) a)).Perm
      (directedDifferences marks) := by
  unfold permutationAt
  change (List.ofFn ((fun p => digit marks p b - digit marks p a) ∘
    fun i : Fin evenPermutations.length => evenPermutations[i.val]'i.isLt)).Perm _
  rw [← List.map_ofFn, List.ofFn_getElem]
  exact rowDifferences_perm marks a b h

def ruler (a b c d : Int) (i : Position) : Int :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def ordinaryFour : List (Position → Int) :=
  [ruler 0 1 7 23, ruler 0 2 14 19, ruler 0 3 13 21, ruler 0 4 15 24]

def ordinaryEight : List (Position → Int) :=
  [ruler 0 3 23 37, ruler 0 4 30 40, ruler 0 5 21 43, ruler 0 6 31 39,
   ruler 0 7 18 42, ruler 0 9 28 41, ruler 0 15 27 44, ruler 0 1 46 48]

def hookedOne : List (Position → Int) := [ruler 0 2 3 7]

def hookedFive : List (Position → Int) :=
  [ruler 0 2 11 31, ruler 0 1 13 27, ruler 0 5 15 23, ruler 0 3 19 25, ruler 0 4 21 28]

def combinedSupport (rulers : List (Position → Int)) : List Int :=
  0 :: rulers.flatMap directedDifferences

theorem local_support_nodup {rulers : List (Position → Int)} {marks : Position → Int}
    (hm : marks ∈ rulers) (hnd : (combinedSupport rulers).Nodup) :
    (directedDifferences marks).Nodup := by
  induction rulers with
  | nil => simp at hm
  | cons head tail ih =>
    have ha := List.nodup_cons.mp hnd
    have hb := List.nodup_append.mp (show
      (directedDifferences head ++ tail.flatMap directedDifferences).Nodup from ha.2)
    rcases List.mem_cons.mp hm with h | ht
    · simpa [h] using hb.1
    · refine ih ht (List.nodup_cons.mpr ⟨?_, hb.2.1⟩)
      exact fun hz => ha.1 (List.mem_append_right _ hz)

def balancedSupport (r : Nat) : List Int :=
  (List.range (2*r+1)).map fun (i : Nat) => (i : Int) - r

def swappedSupport (r : Nat) : List Int :=
  (balancedSupport r).filter (fun z => z != -(r : Int) && z != (r : Int)) ++
    [-(r : Int)-1, (r : Int)+1]

theorem mem_balancedSupport (r : Nat) (z : Int) :
    z ∈ balancedSupport r ↔ -(r : Int) ≤ z ∧ z ≤ r := by
  unfold balancedSupport
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    omega
  · intro hz
    exact ⟨(z + (r : Int)).toNat, by omega, by omega⟩

theorem mem_swappedSupport (r : Nat) (hr : 1 ≤ r) (z : Int) :
    z ∈ swappedSupport r ↔
      -(r : Int)-1 ≤ z ∧ z ≤ (r : Int)+1 ∧ z ≠ -(r : Int) ∧ z ≠ (r : Int) := by
  simp only [swappedSupport, List.mem_append, List.mem_filter, mem_balancedSupport,
    Bool.and_eq_true, bne_iff_ne, List.mem_cons, List.mem_nil_iff, or_false]
  omega

set_option maxRecDepth 10000 in
theorem ordinary_four_digits :
    (combinedSupport ordinaryFour).Perm (balancedSupport 24) ∧
      (combinedSupport ordinaryFour).Nodup := by decide

set_option maxRecDepth 10000 in
theorem ordinary_eight_digits :
    (combinedSupport ordinaryEight).Perm (balancedSupport 48) ∧
      (combinedSupport ordinaryEight).Nodup := by decide

set_option maxRecDepth 10000 in
theorem hooked_one_digits :
    (combinedSupport hookedOne).Perm (swappedSupport 6) ∧
      (combinedSupport hookedOne).Nodup := by decide

set_option maxRecDepth 10000 in
theorem hooked_five_digits :
    (combinedSupport hookedFive).Perm (swappedSupport 30) ∧
      (combinedSupport hookedFive).Nodup := by decide

#print axioms evenPermutations_inventory
#print axioms pair_columns_perm
#print axioms rowDifferences_perm
#print axioms digitRow_perm
#print axioms indexed_rowDifferences_perm
#print axioms mem_swappedSupport
#print axioms local_support_nodup
#print axioms ordinary_four_digits
#print axioms ordinary_eight_digits
#print axioms hooked_one_digits
#print axioms hooked_five_digits

end RulerLayers
