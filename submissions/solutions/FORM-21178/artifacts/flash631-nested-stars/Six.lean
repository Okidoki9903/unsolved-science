import Std

/-! Six points, 30 matched pairs of stars. Edges are unordered and represented
by their smaller endpoint first. No ordering of the edges distinguishes blocks. -/

namespace Six

abbrev Point := Fin 6
abbrev Row := Point × Point
abbrev Edge := Point × Point

def points := List.finRange 6

def rows : List Row :=
  points.flatMap fun x => (points.filter (· != x)).map fun y => (x, y)

def Q (x y : Point) : Point :=
  let square : List (List Point) :=
    [[0,5,3,2,1,4], [2,1,5,4,3,0], [4,3,2,5,0,1],
     [1,0,4,3,5,2], [5,2,1,0,4,3], [3,4,0,1,2,5]]
  square[x.val]![y.val]!

def edge (a b : Point) : Edge := (min a b, max a b)

def leaves (r : Row) : List Point :=
  points.filter fun v => v != r.1 && v != r.2 && v != Q r.1 r.2

def inner (r : Row) : List Edge := (leaves r).map (edge r.2)
def outer (r : Row) : List Edge := (r.2 :: leaves r).map (edge r.1)
def combined (r : Row) : List Edge := inner r ++ outer r

theorem rows_iff (x y : Point) : (x,y) ∈ rows ↔ x ≠ y := by
  simp [rows, points, List.mem_finRange, ne_comm]

theorem leaves_iff (r : Row) (v : Point) :
    v ∈ leaves r ↔ v ≠ r.1 ∧ v ≠ r.2 ∧ v ≠ Q r.1 r.2 := by
  simp [leaves, points, List.mem_finRange, and_assoc]

set_option maxHeartbeats 2000000

theorem edge_eq_iff : ∀ a b c d : Point, edge a b = edge c d ↔
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by decide +kernel

theorem edge_symm (a b : Point) : edge a b = edge b a :=
  (edge_eq_iff a b b a).mpr (.inr ⟨rfl, rfl⟩)

theorem enumeration : rows.length = 30 ∧ rows.Nodup := by decide +kernel

theorem latin : ∀ x : Point, Q x x = x ∧ (points.map (Q x)).Nodup ∧
    (points.map (fun y => Q y x)).Nodup := by decide +kernel

theorem valid : ∀ r ∈ rows, r.1 ≠ r.2 ∧ (leaves r).length = 3 ∧
    (leaves r).Nodup ∧ r.1 ∉ leaves r ∧ r.2 ∉ leaves r ∧
    (inner r).length = 3 ∧ (outer r).length = 4 ∧ (combined r).Nodup := by
  decide +kernel

theorem coverage : ∀ a b : Point, a ≠ b →
    (rows.flatMap inner).count (edge a b) = 6 ∧
    (rows.flatMap outer).count (edge a b) = 8 := by
  decide +kernel

/-- Two rows with the same edge set must coincide. -/
def Simple (f : Row → List Edge) : Prop :=
  ∀ r ∈ rows, ∀ s ∈ rows, (∀ e, e ∈ f r ↔ e ∈ f s) → r = s

/-- Compare edge sets on a fixed list of candidate edges. -/
private def tag (g : List Edge) := rows.filter fun e => g.contains e

private theorem simple_of_tags (f : Row → List Edge)
    (h : (rows.map fun r => tag (f r)).Nodup) : Simple f := by
  have hp : rows.Pairwise (fun r s => tag (f r) ≠ tag (f s)) := List.pairwise_map.mp h
  have sep (r s : Row) (he : ∀ e, e ∈ f r ↔ e ∈ f s) : tag (f r) = tag (f s) := by
    unfold tag
    apply List.filter_congr
    intro e _
    simp [he e]
  intro r hr s hs
  exact List.Pairwise.forall_of_forall_of_flip
    (R := fun a b => (∀ e, e ∈ f a ↔ e ∈ f b) → a = b)
    (fun _ _ _ => rfl)
    (hp.imp fun hne he => (hne (sep _ _ he)).elim)
    (hp.imp fun hne he => (hne (sep _ _ he).symm).elim) hr hs

theorem inner_simple : Simple inner := simple_of_tags inner (by decide +kernel)
theorem outer_simple : Simple outer := simple_of_tags outer (by decide +kernel)
theorem combined_simple : Simple combined := simple_of_tags combined (by decide +kernel)

/-- Matching through a common row gives exactly one partner for every block. -/
def UniquePartners (f g : Row → List Edge) : Prop :=
  ∀ A ∈ rows.map f, ∃ B ∈ rows.map g,
    (∃ r ∈ rows, f r = A ∧ g r = B) ∧ ∀ s ∈ rows, f s = A → g s = B

private theorem partners (f g : Row → List Edge) (hf : Simple f) : UniquePartners f g := by
  intro A hA
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA
  refine ⟨g r, List.mem_map.mpr ⟨r, hr, rfl⟩, ⟨r, hr, rfl, rfl⟩, ?_⟩
  intro s hs he
  exact congrArg g (hf s hs r hr fun _ => by rw [he])

theorem bijection : UniquePartners inner outer ∧ UniquePartners outer inner :=
  ⟨partners _ _ inner_simple, partners _ _ outer_simple⟩

end Six
