import Std

/-! Combining paired rows on a partition of unordered pairs. -/

namespace DiamondLift

variable {V I : Type} [DecidableEq V]

structure Row (V : Type) where
  x : V
  a : V
  b : V
  c : V
  d : V

def proper (r : Row V) : Prop := [r.x,r.a,r.b,r.c,r.d].Nodup

/-- True selects the diamond, false selects the star. -/
def edges (inner : Bool) (r : Row V) : List (V × V) :=
  if inner then [(r.a,r.b),(r.a,r.c),(r.a,r.d),(r.b,r.c),(r.b,r.d)]
  else [(r.x,r.a),(r.x,r.b),(r.x,r.c),(r.x,r.d)]

def hits (inner : Bool) (u v : V) (r : Row V) : Bool :=
  decide ((u,v) ∈ edges inner r ∨ (v,u) ∈ edges inner r)

def apart (r s : Row V) : Prop :=
  ∀ inner, ∃ u v, hits inner u v r = true ∧ hits inner u v s = false

/-- Pairs outside the host, including loops, must have count zero. -/
structure Simple (host : V → V → Bool) (rows : List (Row V)) : Prop where
  valid : ∀ r ∈ rows, proper r
  counts : ∀ inner u v, rows.countP (hits inner u v) =
    if host u v then (if inner then 5 else 4) else 0
  separate : rows.Pairwise apart

theorem used {host : V → V → Bool} {rows : List (Row V)}
    (h : Simple host rows) {r : Row V} (hr : r ∈ rows)
    {inner : Bool} {u v : V} (he : hits inner u v r = true) : host u v = true := by
  have hp : 0 < rows.countP (hits inner u v) := List.countP_pos_iff.mpr ⟨r,hr,he⟩
  rw [h.counts] at hp
  cases hv : host u v <;> simp_all

theorem oneEdge (inner : Bool) (r : Row V) : ∃ u v, hits inner u v r = true := by
  cases inner
  · exact ⟨r.x, r.a, by simp [hits, edges]⟩
  · exact ⟨r.a, r.b, by simp [hits, edges]⟩

variable (owns : I → V → V → Bool) (place : I → List (Row V))

theorem sumCounts (pieces : List I)
    (loc : ∀ i ∈ pieces, Simple (owns i) (place i)) (inner : Bool) (u v : V) :
    (pieces.flatMap place).countP (hits inner u v) =
      pieces.countP (fun i => owns i u v) * (if inner then 5 else 4) := by
  induction pieces with
  | nil => simp
  | cons i ps ih =>
    rw [List.flatMap_cons, List.countP_append, (loc i (by simp)).counts,
      ih (fun j hj => loc j (List.mem_cons_of_mem _ hj)), List.countP_cons, Nat.add_mul]
    cases owns i u v <;> simp [Nat.add_comm]

theorem separatePieces (pieces : List I)
    (loc : ∀ i ∈ pieces, Simple (owns i) (place i))
    (bound : ∀ u v, pieces.countP (fun i => owns i u v) ≤ 1) :
    (pieces.flatMap place).Pairwise apart := by
  induction pieces with
  | nil => simp
  | cons i ps ih =>
    have hi := loc i (by simp)
    have tail : ∀ j ∈ ps, Simple (owns j) (place j) :=
      fun j hj => loc j (List.mem_cons_of_mem _ hj)
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hi.separate, ih tail ?_, ?_⟩
    · intro u v
      specialize bound u v
      rw [List.countP_cons] at bound
      omega
    · intro r hr s hs inner
      obtain ⟨j,hj,hsj⟩ := List.mem_flatMap.mp hs
      obtain ⟨u,v,hu⟩ := oneEdge inner r
      refine ⟨u,v,hu,?_⟩
      have hu' := used hi hr hu
      specialize bound u v
      rw [List.countP_cons, ite_eq_left hu'] at bound
      have hz : ps.countP (fun k => owns k u v) = 0 := by omega
      cases hv : hits inner u v s with
      | false => rfl
      | true => exact False.elim ((List.countP_eq_zero.mp hz j hj) (used (tail j hj) hsj hv))

theorem assemble (host : V → V → Bool) (pieces : List I)
    (loc : ∀ i ∈ pieces, Simple (owns i) (place i))
    (cover : ∀ u v, pieces.countP (fun i => owns i u v) = if host u v then 1 else 0) :
    Simple host (pieces.flatMap place) where
  valid := by
    intro r hr
    obtain ⟨i,hi,hri⟩ := List.mem_flatMap.mp hr
    exact (loc i hi).valid r hri
  counts := by
    intro inner u v
    rw [sumCounts owns place pieces loc, cover]
    cases host u v <;> simp
  separate := separatePieces owns place pieces loc (by
    intro u v
    rw [cover]
    split <;> decide)

/- Two copies of each point. Only odd orders use the shared extra point none. -/

variable {A G : Type} [DecidableEq A] [DecidableEq G]
abbrev Vertex (A : Type) := Option (A × Bool)
abbrev Part (A G : Type) := G ⊕ List A

def completeAt (odd : Bool) (u v : Vertex A) : Bool :=
  decide (u ≠ v) && (odd || (u.isSome && v.isSome))

def pieceAt (group : A → G) (odd : Bool) (part : Part A G) (u v : Vertex A) : Bool :=
  completeAt odd u v &&
    match u, v, part with
    | none, some (a,_), .inl g => g == group a
    | some (a,_), none, .inl g => g == group a
    | some (a,_), some (b,_), .inl g => (group a == group b) && (g == group a)
    | some (a,_), some (b,_), .inr block =>
        (group a != group b) && decide (a ∈ block ∧ b ∈ block)
    | _, _, _ => false

def allParts (groups : List G) (blocks : List (List A)) : List (Part A G) :=
  groups.map Sum.inl ++ blocks.map Sum.inr

/-- Pairs of points of different groups occur together in exactly one block.
The list of nonempty groups has one copy of each group label. -/
structure Frame (group : A → G) (groups : List G) (blocks : List (List A)) : Prop where
  unique : groups.Nodup
  labels : ∀ a, group a ∈ groups
  cross : ∀ a b, group a ≠ group b →
    blocks.countP (fun B => decide (a ∈ B ∧ b ∈ B)) = 1

theorem partition {group : A → G} {groups : List G} {blocks : List (List A)}
    (f : Frame group groups blocks) (odd : Bool) (u v : Vertex A) :
    (allParts groups blocks).countP (fun i => pieceAt group odd i u v) =
      if completeAt odd u v then 1 else 0 := by
  have lab (a : A) : groups.countP (fun g => g == group a) = 1 := by
    rw [← List.count_eq_countP, f.unique.count]
    simp [f.labels a]
  rw [allParts, List.countP_append, List.countP_map, List.countP_map]
  cases h : completeAt odd u v with
  | false => simp [Function.comp_def, pieceAt, h]
  | true =>
    cases u with
    | none =>
      cases v with
      | none => simp [completeAt] at h
      | some a => simp [Function.comp_def, pieceAt, h, lab]
    | some a =>
      cases v with
      | none => simp [Function.comp_def, pieceAt, h, lab]
      | some b =>
        by_cases hab : group a.1 = group b.1
        · simp [Function.comp_def, pieceAt, h, hab, lab]
        · have cross := f.cross _ _ hab
          have different : (group a.1 == group b.1) = false := by simp [hab]
          simp [Function.comp_def, pieceAt, h, different, bne] at cross ⊢
          exact cross

/-- Each group carries a complete filling. Each transversal block carries
a filling avoiding the pair of copies of any one point. -/
theorem doubleFrame {group : A → G} {groups : List G} {blocks : List (List A)}
    (f : Frame group groups blocks) (odd : Bool)
    (fill : Part A G → List (Row (Vertex A)))
    (inside : ∀ g ∈ groups, Simple (pieceAt group odd (.inl g)) (fill (.inl g)))
    (between : ∀ B ∈ blocks, Simple (pieceAt group odd (.inr B)) (fill (.inr B))) :
    Simple (completeAt odd) ((allParts groups blocks).flatMap fill) := by
  apply assemble (pieceAt group odd) fill _ _ _ (partition f odd)
  intro i hi
  simp only [allParts, List.mem_append, List.mem_map] at hi
  rcases hi with ⟨g,hg,rfl⟩ | ⟨B,hB,rfl⟩
  · exact inside g hg
  · exact between B hB


end DiamondLift
