import Std

/-! Graceful and strict near-graceful labelings of fully decorated triangular windmills.
Theorem: Decorated.all_even_orders. External premise: defect-three four-mark ruler existence. -/


/-! ## Decorated -/

/-! Two triangles on each arm have vertices (root,h,j) and (j,x,y).
All differences and labels are integers. Membership in the stated intervals
implies that every label is nonnegative. -/

namespace Decorated

abbrev Position := Fin 4
abbrev Side := Fin 6
abbrev Symbol := Fin 6

inductive Mark where
  | low (value : Int)
  | band (symbol : Symbol) (offset : Int)
deriving DecidableEq, Repr

structure Gaps where
  a : Int
  b : Int
  c : Int

def Gaps.center (g : Gaps) (s : Symbol) : Int :=
  #[g.a, g.b, g.c, g.a+g.b, g.b+g.c, g.a+g.b+g.c][s.val]!

def value (g : Gaps) : Mark → Int
  | .low k => k
  | .band s k => 6 * g.center s + k

/-- Each mark is an affine expression in three successive ruler gaps. -/
structure Form where
  a : Int
  b : Int
  c : Int
  k : Int
deriving DecidableEq

def form : Mark → Form
  | .low k => ⟨0,0,0,k⟩
  | .band s k =>
    match s.val with
    | 0 => ⟨6,0,0,k⟩
    | 1 => ⟨0,6,0,k⟩
    | 2 => ⟨0,0,6,k⟩
    | 3 => ⟨6,6,0,k⟩
    | 4 => ⟨0,6,6,k⟩
    | _ => ⟨6,6,6,k⟩

def Form.eval (g : Gaps) (f : Form) : Int := f.a*g.a + f.b*g.b + f.c*g.c + f.k

def Form.sub (f h : Form) : Form := ⟨f.a-h.a,f.b-h.b,f.c-h.c,f.k-h.k⟩

theorem eval_sub (g : Gaps) (f h : Form) :
    (f.sub h).eval g = f.eval g - h.eval g := by
  simp only [Form.sub, Form.eval, Int.sub_mul]
  omega

theorem form_eval (g : Gaps) (m : Mark) : (form m).eval g = value g m := by
  cases m with
  | low k => simp [form, Form.eval, value]
  | band s k =>
    obtain ⟨s,hs⟩ := s
    have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases h with h|h|h|h|h|h <;> subst s <;>
      simp +decide [form, Form.eval, value, Gaps.center, Int.mul_add]

/-- Coordinates are ordered h,j,x,y. The root has no arm coordinate. -/
def tips (s : Side) : Option Position × Option Position :=
  (#v[(none,some 0),(none,some 1),(some 0,some 1),
       (some 1,some 2),(some 1,some 3),(some 2,some 3)] :
    Vector (Option Position × Option Position) 6).get s

abbrev Row := Vector Mark 4

def tip (row : Row) : Option Position → Mark
  | none => .low 0
  | some p => row.get p

def distance (x y : Int) := if x ≤ y then y-x else x-y

structure Chart (n : Nat) where
  rows : Vector Row n
  codes : Vector (Vector Mark 6) n

def Chart.mark (t : Chart n) (i : Fin n) (p : Position) := (t.rows.get i).get p
def Chart.code (t : Chart n) (i : Fin n) (s : Side) := (t.codes.get i).get s

def orientation (row : Row) (s : Side) (m : Mark) : Prop :=
  let f := form (tip row (tips s).1)
  let h := form (tip row (tips s).2)
  f.sub h = form m ∨ h.sub f = form m

instance (row : Row) (s : Side) (m : Mark) : Decidable (orientation row s m) := by
  unfold orientation
  infer_instance

theorem orientation_sound (row : Row) (s : Side) (m : Mark) (g : Gaps)
    (h : orientation row s m) (hp : 0 < value g m) :
    distance (value g (tip row (tips s).1)) (value g (tip row (tips s).2)) =
      value g m := by
  rcases h with h|h <;> replace h := congrArg (Form.eval g) h <;>
    simp only [eval_sub, form_eval] at h <;> unfold distance <;> split <;> omega

def interval (lo hi : Int) := (List.range (hi-lo+1).toNat).map fun (i : Nat) => lo+(i:Int)

theorem mem_interval (v lo hi : Int) : v ∈ interval lo hi ↔ lo ≤ v ∧ v ≤ hi := by
  simp only [interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,hi',eq⟩; omega
  · intro h; exact ⟨(v-lo).toNat, by omega, by omega⟩

/-- F is symbol 5. Only its upper offsets change on the largest ruler.
A strict near-graceful labeling omits the penultimate length and label. -/
structure Pattern where
  cap : Bool
  last : Int
  strict : Bool

def Pattern.allowed (p : Pattern) (k : Int) :=
  -3 ≤ k ∧ k ≤ p.last ∧ (p.strict = false ∨ k ≠ p.last-1)

def Pattern.slots (p : Pattern) : List Mark :=
  (if p.cap then (interval 1 14).map Mark.low else []) ++
  (List.finRange 6).flatMap fun s =>
    let offsets := if s = 5 then (interval (-3) p.last).filter
      (fun k => !p.strict || k != p.last-1) else interval (-3) 2
    offsets.map (Mark.band s)

theorem low_slot (p : Pattern) (k : Int) :
    Mark.low k ∈ p.slots ↔ p.cap = true ∧ 1 ≤ k ∧ k ≤ 14 := by
  cases p with
  | mk cap last strict =>
    cases cap <;> simp [Pattern.slots, List.mem_flatMap, mem_interval, List.mem_map]

theorem band_slot (p : Pattern) (s : Symbol) (k : Int) :
    Mark.band s k ∈ p.slots ↔
      (if s = 5 then p.allowed k else -3 ≤ k ∧ k ≤ 2) := by
  cases p with
  | mk cap last strict =>
    cases cap <;> by_cases hs : s = 5 <;>
      simp [Pattern.slots, Pattern.allowed, List.mem_flatMap, List.mem_map, hs,
        mem_interval, Bool.or_eq_true, and_assoc, and_left_comm, and_comm]

/-- Finite table facts are checked before any ruler parameters are substituted. -/
def Chart.Certified (t : Chart n) (p : Pattern) : Prop :=
  (∀ i u j v, t.mark i u = t.mark j v → i = j ∧ u = v) ∧
  (∀ i u, t.mark i u ∈ p.slots) ∧
  (∀ i s j z, t.code i s = t.code j z → i = j ∧ s = z) ∧
  (∀ i s, t.code i s ∈ p.slots) ∧
  (∀ m ∈ p.slots, ∃ i s, t.code i s = m) ∧
  (∀ i s, orientation (t.rows.get i) s (t.code i s))

instance (t : Chart n) (p : Pattern) : Decidable (t.Certified p) := by
  unfold Chart.Certified
  infer_instance

end Decorated


namespace Decorated

set_option maxRecDepth 30000

set_option maxHeartbeats 1200000

def six : Chart 6 where
  rows := #v[#v[.band 0 1, .band 5 (-1), .band 2 2, .band 4 0],
    #v[.band 2 (-1), .band 5 1, .band 0 0, .band 3 (-1)],
    #v[.band 2 (-2), .band 5 (-2), .band 2 0, .band 4 1],
    #v[.band 3 1, .band 5 2, .band 0 2, .band 3 2],
    #v[.band 4 2, .band 5 0, .band 2 1, .band 4 (-2)],
    #v[.band 4 (-3), .band 5 (-3), .band 0 (-2), .band 3 0]]
  codes := #v[#v[.band 0 1, .band 5 (-1), .band 4 (-2), .band 3 (-3), .band 0 (-1), .band 1 (-2)],
    #v[.band 2 (-1), .band 5 1, .band 3 2, .band 4 1, .band 2 2, .band 1 (-1)],
    #v[.band 2 (-2), .band 5 (-2), .band 3 0, .band 3 (-2), .band 0 (-3), .band 1 1],
    #v[.band 3 1, .band 5 2, .band 2 1, .band 4 0, .band 2 0, .band 1 0],
    #v[.band 4 2, .band 5 0, .band 0 (-2), .band 3 (-1), .band 0 2, .band 1 (-3)],
    #v[.band 4 (-3), .band 5 (-3), .band 0 0, .band 4 (-1), .band 2 (-3), .band 1 2]]

theorem six_certified : six.Certified ⟨false, 2, false⟩ := by decide


def eight : Chart 8 where
  rows := #v[#v[.low 9, .low 10, .low 2, .low 13],
    #v[.low 12, .low 14, .low 1, .low 8],
    #v[.band 4 1, .band 1 0, .band 3 (-3), .band 3 1],
    #v[.band 4 0, .band 1 2, .low 4, .band 4 2],
    #v[.band 0 (-2), .band 5 (-3), .band 2 0, .band 4 (-3)],
    #v[.band 3 (-1), .band 5 (-2), .band 2 (-2), .band 4 (-1)],
    #v[.band 3 2, .band 5 (-1), .band 0 (-3), .band 0 2],
    #v[.band 2 2, .band 5 0, .band 2 (-1), .band 4 (-2)]]
  codes := #v[#v[.low 9, .low 10, .low 1, .low 8, .low 3, .low 11],
    #v[.low 12, .low 14, .low 2, .low 13, .low 6, .low 7],
    #v[.band 4 1, .band 1 0, .band 2 1, .band 0 (-3), .band 0 1, .low 4],
    #v[.band 4 0, .band 1 2, .band 2 (-2), .band 1 (-2), .band 2 0, .band 4 (-2)],
    #v[.band 0 (-2), .band 5 (-3), .band 4 (-1), .band 3 (-3), .band 0 0, .band 1 (-3)],
    #v[.band 3 (-1), .band 5 (-2), .band 2 (-1), .band 3 0, .band 0 (-1), .band 1 1],
    #v[.band 3 2, .band 5 (-1), .band 2 (-3), .band 4 2, .band 4 (-3), .low 5],
    #v[.band 2 2, .band 5 0, .band 3 (-2), .band 3 1, .band 0 2, .band 1 (-1)]]

theorem eight_certified : eight.Certified ⟨true, 0, false⟩ := by decide


def ten : Chart 10 where
  rows := #v[#v[.low 8, .low 14, .low 2, .low 11],
    #v[.band 3 (-1), .band 1 1, .low 4, .band 4 1],
    #v[.band 5 1, .band 2 1, .band 4 0, .band 5 2],
    #v[.band 5 4, .band 2 2, .band 4 2, .band 5 (-1)],
    #v[.band 4 (-2), .band 4 (-1), .band 1 0, .band 1 2],
    #v[.band 5 8, .band 5 (-3), .band 2 (-1), .band 4 (-3)],
    #v[.band 5 11, .band 5 (-2), .band 0 (-2), .band 3 0],
    #v[.band 0 1, .band 5 3, .low 3, .band 0 2],
    #v[.band 5 6, .band 5 10, .low 1, .band 5 0],
    #v[.low 7, .band 5 12, .low 5, .band 5 7]]
  codes := #v[#v[.low 8, .low 14, .low 6, .low 12, .low 3, .low 9],
    #v[.band 3 (-1), .band 1 1, .band 0 (-2), .band 1 (-3), .band 2 0, .band 4 (-3)],
    #v[.band 5 1, .band 2 1, .band 3 0, .band 1 (-1), .band 3 1, .band 0 2],
    #v[.band 5 4, .band 2 2, .band 3 2, .band 1 0, .band 3 (-3), .band 0 (-3)],
    #v[.band 4 (-2), .band 4 (-1), .low 1, .band 2 (-1), .band 2 (-3), .low 2],
    #v[.band 5 8, .band 5 (-3), .low 11, .band 3 (-2), .band 0 0, .band 1 (-2)],
    #v[.band 5 11, .band 5 (-2), .low 13, .band 4 0, .band 2 (-2), .band 1 2],
    #v[.band 0 1, .band 5 3, .band 4 2, .band 5 0, .band 4 1, .band 0 (-1)],
    #v[.band 5 6, .band 5 10, .low 4, .band 5 9, .low 10, .band 5 (-1)],
    #v[.low 7, .band 5 12, .band 5 5, .band 5 7, .low 5, .band 5 2]]

theorem ten_certified : ten.Certified ⟨true, 12, false⟩ := by decide


def cap3 : Chart 9 where
  rows := #v[#v[.band 0 1, .band 5 (-1), .band 2 2, .band 4 0],
    #v[.band 2 (-1), .band 5 1, .band 0 0, .band 3 (-1)],
    #v[.band 2 (-2), .band 5 (-2), .band 2 0, .band 4 1],
    #v[.band 3 1, .band 5 2, .band 0 2, .band 3 2],
    #v[.band 4 2, .band 5 0, .band 2 1, .band 4 (-2)],
    #v[.band 4 (-3), .band 5 (-3), .band 0 (-2), .band 3 0],
    #v[.low 7, .low 13, .low 1, .low 5],
    #v[.low 9, .low 14, .low 3, .low 4],
    #v[.band 5 4, .band 5 7, .low 2, .band 5 5]]
  codes := #v[#v[.band 0 1, .band 5 (-1), .band 4 (-2), .band 3 (-3), .band 0 (-1), .band 1 (-2)],
    #v[.band 2 (-1), .band 5 1, .band 3 2, .band 4 1, .band 2 2, .band 1 (-1)],
    #v[.band 2 (-2), .band 5 (-2), .band 3 0, .band 3 (-2), .band 0 (-3), .band 1 1],
    #v[.band 3 1, .band 5 2, .band 2 1, .band 4 0, .band 2 0, .band 1 0],
    #v[.band 4 2, .band 5 0, .band 0 (-2), .band 3 (-1), .band 0 2, .band 1 (-3)],
    #v[.band 4 (-3), .band 5 (-3), .band 0 0, .band 4 (-1), .band 2 (-3), .band 1 2],
    #v[.low 7, .low 13, .low 6, .low 12, .low 8, .low 4],
    #v[.low 9, .low 14, .low 5, .low 11, .low 10, .low 1],
    #v[.band 5 4, .band 5 7, .low 3, .band 5 5, .low 2, .band 5 3]]

theorem cap3_certified : cap3.Certified ⟨true, 7, true⟩ := by decide


def cap5 : Chart 11 where
  rows := #v[#v[.band 0 1, .band 5 (-1), .band 2 2, .band 4 0],
    #v[.band 2 (-1), .band 5 1, .band 0 0, .band 3 (-1)],
    #v[.band 2 (-2), .band 5 (-2), .band 2 0, .band 4 1],
    #v[.band 3 1, .band 5 2, .band 0 2, .band 3 2],
    #v[.band 4 2, .band 5 0, .band 2 1, .band 4 (-2)],
    #v[.band 4 (-3), .band 5 (-3), .band 0 (-2), .band 3 0],
    #v[.band 5 8, .low 5, .low 6, .band 5 16],
    #v[.low 10, .low 13, .low 2, .low 9],
    #v[.band 5 6, .band 5 15, .low 1, .band 5 13],
    #v[.low 8, .band 5 17, .low 4, .band 5 11],
    #v[.low 14, .band 5 19, .low 3, .band 5 7]]
  codes := #v[#v[.band 0 1, .band 5 (-1), .band 4 (-2), .band 3 (-3), .band 0 (-1), .band 1 (-2)],
    #v[.band 2 (-1), .band 5 1, .band 3 2, .band 4 1, .band 2 2, .band 1 (-1)],
    #v[.band 2 (-2), .band 5 (-2), .band 3 0, .band 3 (-2), .band 0 (-3), .band 1 1],
    #v[.band 3 1, .band 5 2, .band 2 1, .band 4 0, .band 2 0, .band 1 0],
    #v[.band 4 2, .band 5 0, .band 0 (-2), .band 3 (-1), .band 0 2, .band 1 (-3)],
    #v[.band 4 (-3), .band 5 (-3), .band 0 0, .band 4 (-1), .band 2 (-3), .band 1 2],
    #v[.band 5 8, .low 5, .band 5 3, .low 1, .band 5 11, .band 5 10],
    #v[.low 10, .low 13, .low 3, .low 11, .low 4, .low 7],
    #v[.band 5 6, .band 5 15, .low 9, .band 5 14, .low 2, .band 5 12],
    #v[.low 8, .band 5 17, .band 5 9, .band 5 13, .low 6, .band 5 7],
    #v[.low 14, .band 5 19, .band 5 5, .band 5 16, .low 12, .band 5 4]]

theorem cap5_certified : cap5.Certified ⟨true, 19, true⟩ := by decide


def cap6 : Chart 12 where
  rows := #v[#v[.band 0 1, .band 5 (-1), .band 2 2, .band 4 0],
    #v[.band 2 (-1), .band 5 1, .band 0 0, .band 3 (-1)],
    #v[.band 2 (-2), .band 5 (-2), .band 2 0, .band 4 1],
    #v[.band 3 1, .band 5 2, .band 0 2, .band 3 2],
    #v[.band 4 2, .band 5 0, .band 2 1, .band 4 (-2)],
    #v[.band 4 (-3), .band 5 (-3), .band 0 (-2), .band 3 0],
    #v[.band 5 21, .low 14, .low 2, .band 5 19],
    #v[.band 5 15, .band 5 8, .low 4, .band 5 10],
    #v[.band 5 3, .band 5 16, .band 5 7, .band 5 13],
    #v[.band 5 24, .band 5 20, .low 9, .low 10],
    #v[.band 5 14, .band 5 22, .low 3, .band 5 12],
    #v[.low 11, .band 5 23, .low 5, .band 5 18]]
  codes := #v[#v[.band 0 1, .band 5 (-1), .band 4 (-2), .band 3 (-3), .band 0 (-1), .band 1 (-2)],
    #v[.band 2 (-1), .band 5 1, .band 3 2, .band 4 1, .band 2 2, .band 1 (-1)],
    #v[.band 2 (-2), .band 5 (-2), .band 3 0, .band 3 (-2), .band 0 (-3), .band 1 1],
    #v[.band 3 1, .band 5 2, .band 2 1, .band 4 0, .band 2 0, .band 1 0],
    #v[.band 4 2, .band 5 0, .band 0 (-2), .band 3 (-1), .band 0 2, .band 1 (-3)],
    #v[.band 4 (-3), .band 5 (-3), .band 0 0, .band 4 (-1), .band 2 (-3), .band 1 2],
    #v[.band 5 21, .low 14, .band 5 7, .low 12, .band 5 5, .band 5 17],
    #v[.band 5 15, .band 5 8, .low 7, .band 5 4, .low 2, .band 5 6],
    #v[.band 5 3, .band 5 16, .low 13, .low 9, .low 3, .low 6],
    #v[.band 5 24, .band 5 20, .low 4, .band 5 11, .band 5 10, .low 1],
    #v[.band 5 14, .band 5 22, .low 8, .band 5 19, .low 10, .band 5 9],
    #v[.low 11, .band 5 23, .band 5 12, .band 5 18, .low 5, .band 5 13]]

theorem cap6_certified : cap6.Certified ⟨true, 24, false⟩ := by decide


def cap7 : Chart 13 where
  rows := #v[#v[.band 0 1, .band 5 (-1), .band 2 2, .band 4 0],
    #v[.band 2 (-1), .band 5 1, .band 0 0, .band 3 (-1)],
    #v[.band 2 (-2), .band 5 (-2), .band 2 0, .band 4 1],
    #v[.band 3 1, .band 5 2, .band 0 2, .band 3 2],
    #v[.band 4 2, .band 5 0, .band 2 1, .band 4 (-2)],
    #v[.band 4 (-3), .band 5 (-3), .band 0 (-2), .band 3 0],
    #v[.band 5 17, .low 1, .band 5 10, .band 5 24],
    #v[.band 5 22, .low 9, .low 2, .band 5 12],
    #v[.low 11, .band 5 15, .low 10, .band 5 28],
    #v[.low 12, .band 5 19, .low 5, .band 5 13],
    #v[.band 5 27, .band 5 25, .low 14, .band 5 20],
    #v[.band 5 29, .band 5 26, .low 6, .band 5 18],
    #v[.band 5 21, .band 5 31, .low 3, .low 7]]
  codes := #v[#v[.band 0 1, .band 5 (-1), .band 4 (-2), .band 3 (-3), .band 0 (-1), .band 1 (-2)],
    #v[.band 2 (-1), .band 5 1, .band 3 2, .band 4 1, .band 2 2, .band 1 (-1)],
    #v[.band 2 (-2), .band 5 (-2), .band 3 0, .band 3 (-2), .band 0 (-3), .band 1 1],
    #v[.band 3 1, .band 5 2, .band 2 1, .band 4 0, .band 2 0, .band 1 0],
    #v[.band 4 2, .band 5 0, .band 0 (-2), .band 3 (-1), .band 0 2, .band 1 (-3)],
    #v[.band 4 (-3), .band 5 (-3), .band 0 0, .band 4 (-1), .band 2 (-3), .band 1 2],
    #v[.band 5 17, .low 1, .band 5 16, .band 5 9, .band 5 23, .low 14],
    #v[.band 5 22, .low 9, .band 5 13, .low 7, .band 5 3, .band 5 10],
    #v[.low 11, .band 5 15, .band 5 4, .band 5 5, .low 13, .band 5 18],
    #v[.low 12, .band 5 19, .band 5 7, .band 5 14, .low 6, .band 5 8],
    #v[.band 5 27, .band 5 25, .low 2, .band 5 11, .low 5, .band 5 6],
    #v[.band 5 29, .band 5 26, .low 3, .band 5 20, .low 8, .band 5 12],
    #v[.band 5 21, .band 5 31, .low 10, .band 5 28, .band 5 24, .low 4]]

theorem cap7_certified : cap7.Certified ⟨true, 31, true⟩ := by decide


end Decorated


/-! ## Assembly -/

namespace Decorated

/-- A perfect difference system on four-mark rulers. Each of the six distances
of each ruler has one index. Together they enumerate the integers [3,6L+2]. -/
structure Rulers (L : Nat) where
  gaps : Fin L → Gaps
  bounds : ∀ r s, 3 ≤ (gaps r).center s ∧ (gaps r).center s ≤ 6*(L:Int)+2
  unique : ∀ r s t u, (gaps r).center s = (gaps t).center u → r = t ∧ s = u
  covers : ∀ d : Int, 3 ≤ d → d ≤ 6*(L:Int)+2 → ∃ r s, (gaps r).center s = d

theorem Rulers.has_top (R : Rulers L) (hL : 1 ≤ L) :
    ∃ r, (R.gaps r).center 5 = 6*(L:Int)+2 := by
  obtain ⟨r,s,he⟩ := R.covers (6*(L:Int)+2) (by omega) (by omega)
  have ha := (R.bounds r 0).1
  have hb := (R.bounds r 1).1
  have hc := (R.bounds r 2).1
  have hf := (R.bounds r 5).2
  refine ⟨r, ?_⟩
  change 3 ≤ (R.gaps r).a at ha
  change 3 ≤ (R.gaps r).b at hb
  change 3 ≤ (R.gaps r).c at hc
  change (R.gaps r).a + (R.gaps r).b + (R.gaps r).c ≤ _ at hf
  change (R.gaps r).a + (R.gaps r).b + (R.gaps r).c = _
  obtain ⟨s,hs⟩ := s
  have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases h with h|h|h|h|h|h <;> subst s <;>
    simp [Gaps.center] at he <;> omega

def regular : Pattern := ⟨false,2,false⟩
def localPattern (top r : Fin L) (p : Pattern) := if r = top then p else regular

def permitted (p : Pattern) (maxCenter z : Int) :=
  1 ≤ z ∧ z ≤ 6*maxCenter+p.last ∧ (p.strict = false ∨ z ≠ 6*maxCenter+p.last-1)

section Partition

variable {L : Nat} (R : Rulers L) (top : Fin L) (p : Pattern)
variable (htop : (R.gaps top).center 5 = 6*(L:Int)+2)
variable (hcap : p.cap = true) (hlast : 0 ≤ p.last)

include hcap in
theorem low_at (r : Fin L) (k : Int) :
    Mark.low k ∈ (localPattern top r p).slots ↔ r = top ∧ 1 ≤ k ∧ k ≤ 14 := by
  by_cases h : r = top <;> simp [localPattern, h, low_slot, regular, hcap]

theorem band_at (r : Fin L) (s : Symbol) (k : Int) :
    Mark.band s k ∈ (localPattern top r p).slots ↔
      if r = top ∧ s = 5 then p.allowed k else -3 ≤ k ∧ k ≤ 2 := by
  by_cases h : r = top <;> by_cases hs : s = 5 <;>
    simp [localPattern, h, hs, band_slot, Pattern.allowed, regular]

include htop in
private theorem band_bounds (r : Fin L) (s : Symbol) (k : Int)
    (h : Mark.band s k ∈ (localPattern top r p).slots) :
    -3 ≤ k ∧ ((R.gaps r).center s = 6*(L:Int)+2 ∨ k ≤ 2) := by
  rw [band_at] at h
  split at h
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨h.1, Or.inl htop⟩
  · exact ⟨h.1,Or.inr h.2⟩

include htop hcap in
theorem slots_injective (r t : Fin L) (m v : Mark)
    (hm : m ∈ (localPattern top r p).slots) (hv : v ∈ (localPattern top t p).slots)
    (he : value (R.gaps r) m = value (R.gaps t) v) : r = t ∧ m = v := by
  cases m with
  | low k =>
    obtain ⟨hr,hlo,hhi⟩ := (low_at top p hcap r k).mp hm
    cases v with
    | low j =>
      obtain ⟨ht,_,_⟩ := (low_at top p hcap t j).mp hv
      exact ⟨hr.trans ht.symm, congrArg Mark.low he⟩
    | band s j =>
      have h := band_bounds R top p htop t s j hv
      have hb := R.bounds t s
      simp [value] at he
      omega
  | band s k =>
    have h := band_bounds R top p htop r s k hm
    have hb := R.bounds r s
    cases v with
    | low j =>
      obtain ⟨_,_,hj⟩ := (low_at top p hcap t j).mp hv
      simp [value] at he
      omega
    | band u j =>
      have h' := band_bounds R top p htop t u j hv
      have hb' := R.bounds t u
      simp [value] at he
      have hc : (R.gaps r).center s = (R.gaps t).center u := by omega
      obtain ⟨rfl,rfl⟩ := R.unique r s t u hc
      exact ⟨rfl, congrArg (Mark.band s) (by omega)⟩

include htop hcap hlast in
theorem slots_permitted (r : Fin L) (m : Mark) (hm : m ∈ (localPattern top r p).slots) :
    permitted p (6*(L:Int)+2) (value (R.gaps r) m) := by
  have largest := R.bounds top 5
  cases m with
  | low k =>
    obtain ⟨_,hlo,hhi⟩ := (low_at top p hcap r k).mp hm
    simp only [permitted, value]
    omega
  | band s k =>
    have hb := R.bounds r s
    rw [band_at] at hm
    split at hm
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      unfold Pattern.allowed at hm
      simp only [permitted, value, htop]
      refine ⟨by omega, by omega, hm.2.2.imp_right (fun hn he => hn (by omega))⟩
    · rename_i ne
      have hlt : (R.gaps r).center s < 6*(L:Int)+2 := by
        have hdiff : (R.gaps r).center s ≠ (R.gaps top).center 5 :=
          fun he => ne (R.unique r s top 5 he)
        omega
      simp only [permitted, value]
      omega

include htop hcap in
theorem slots_cover (z : Int) (hz : permitted p (6*(L:Int)+2) z) :
    ∃ r m, m ∈ (localPattern top r p).slots ∧ value (R.gaps r) m = z := by
  unfold permitted at hz
  by_cases lo : z ≤ 14
  · exact ⟨top, .low z, (low_at top p hcap _ _).mpr ⟨rfl, hz.1,lo⟩, rfl⟩
  by_cases high : 6*(6*(L:Int)+2)-3 ≤ z
  · let k := z-6*(6*(L:Int)+2)
    refine ⟨top, .band 5 k, ?_, ?_⟩
    · simp only [band_at, and_self, ↓reduceIte]
      change -3 ≤ k ∧ k ≤ p.last ∧ (p.strict = false ∨ k ≠ p.last-1)
      dsimp [k]
      exact ⟨by omega, by omega, hz.2.2.imp_right (fun hn he => hn (by omega))⟩
    · simp only [value, htop, k]; omega
  · let d := (z+3)/6
    have hd : 3 ≤ d ∧ d < 6*(L:Int)+2 := by dsimp [d]; omega
    obtain ⟨r,s,he⟩ := R.covers d hd.1 (by omega)
    have hne : ¬(r = top ∧ s = 5) := by
      rintro ⟨rfl,rfl⟩; omega
    refine ⟨r, .band s (z-6*d), ?_, ?_⟩
    · simp only [band_at, hne, ↓reduceIte]
      dsimp [d]; omega
    · simp only [value, he]; omega

end Partition

end Decorated


/-! ## Orders -/

namespace Decorated

inductive Variant where
  | two | three | four | five | sixMore | seven
deriving DecidableEq

def Variant.extra : Variant → Nat
  | .two => 2 | .three => 3 | .four => 4 | .five => 5 | .sixMore => 6 | .seven => 7

def Variant.strict (v : Variant) := v.extra % 2 == 1

def Variant.pattern (v : Variant) : Pattern :=
  ⟨true, 6*(v.extra:Int)-12+(if v.strict then 1 else 0), v.strict⟩

theorem Variant.last_nonnegative (v : Variant) : 0 ≤ v.pattern.last := by
  cases v <;> decide

structure Block (p : Pattern) where
  count : Nat
  chart : Chart count
  certified : chart.Certified p

def Variant.special (v : Variant) : Block v.pattern :=
  match v with
  | .two => ⟨8, eight, eight_certified⟩
  | .three => ⟨9, cap3, cap3_certified⟩
  | .four => ⟨10, ten, ten_certified⟩
  | .five => ⟨11, cap5, cap5_certified⟩
  | .sixMore => ⟨12, cap6, cap6_certified⟩
  | .seven => ⟨13, cap7, cap7_certified⟩

theorem Variant.special_count (v : Variant) : v.special.count = 6+v.extra := by
  cases v <;> rfl

def blocks (top r : Fin L) (v : Variant) : Block (localPattern top r v.pattern) :=
  if he : r = top then
    ⟨v.special.count, v.special.chart, by simpa [localPattern, he] using v.special.certified⟩
  else
    ⟨6, six, by simpa [localPattern, he, regular] using six_certified⟩

theorem blocks_count (top r : Fin L) (v : Variant) :
    (blocks top r v).count = if r = top then 6+v.extra else 6 := by
  unfold blocks
  split <;> simp_all [Variant.special_count]

private theorem sum_counts (xs : List (Fin L)) (top : Fin L) (v : Variant)
    (hd : xs.Nodup) :
    (xs.map (fun r => (blocks top r v).count)).sum =
      6*xs.length + (if top ∈ xs then v.extra else 0) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp hd
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.mem_cons]
    rw [ih hd, blocks_count]
    by_cases he : a = top
    · subst a; simp [ha]; omega
    · by_cases hh : top ∈ xs <;> simp [he, Ne.symm he, hh] <;> omega

/-- The sum counts the elements of the dependent arm type, one index for
each row of each block. -/
theorem arm_count (top : Fin L) (v : Variant) :
    ((List.finRange L).map (fun r => (blocks top r v).count)).sum = 6*L+v.extra := by
  rw [sum_counts _ _ _ (List.nodup_finRange _)]
  simp

abbrev Arm (top : Fin L) (v : Variant) := (r : Fin L) × Fin (blocks top r v).count
abbrev Vertex (α : Type) := Option (α × Position)
abbrev Edge (α : Type) := α × Side

def endpoint (arm : α) (p : Option Position) : Vertex α := p.map (arm, ·)

def endpoints (e : Edge α) : Vertex α × Vertex α :=
  (endpoint e.1 (tips e.2).1, endpoint e.1 (tips e.2).2)

def difference (label : Vertex α → Int) (e : Edge α) :=
  distance (label (endpoints e).1) (label (endpoints e).2)

def labeling (R : Rulers L) (top : Fin L) (v : Variant) : Vertex (Arm top v) → Int
  | none => 0
  | some (⟨r,i⟩,u) => value (R.gaps r) ((blocks top r v).chart.mark i u)

theorem labeled_endpoint (R : Rulers L) (top : Fin L) (v : Variant) (a : Arm top v)
    (p : Option Position) :
    labeling R top v (endpoint a p) =
      value (R.gaps a.1) (tip ((blocks top a.1 v).chart.rows.get a.2) p) := by
  cases a; cases p <;> rfl

def spectrum (triangleCount : Nat) (strict : Bool) (z : Int) :=
  1 ≤ z ∧ z ≤ 3*(triangleCount:Int)+(if strict then 1 else 0) ∧
  (strict = false ∨ z ≠ 3*(triangleCount:Int))

theorem permitted_iff (v : Variant) (L : Nat) (z : Int) :
    permitted v.pattern (6*(L:Int)+2) z ↔ spectrum (12*L+2*v.extra) v.strict z := by
  unfold permitted spectrum Variant.pattern
  cases v <;> simp [Variant.extra, Variant.strict] <;> omega

/-- A strict labeling also avoids the missing difference as a vertex label.
The edge map is explicitly the distance between the two labeled endpoints. -/
structure ExactLabel (α : Type) (n : Nat) (strict : Bool) (f : Vertex α → Int) : Prop where
  root : f none = 0
  vertexRange : ∀ u, f u = 0 ∨ spectrum n strict (f u)
  vertexInjective : ∀ u w, f u = f w → u = w
  edgeRange : ∀ e, spectrum n strict (difference f e)
  edgeInjective : ∀ e d, difference f e = difference f d → e = d
  edgeSurjective : ∀ z, spectrum n strict z → ∃ e, difference f e = z

section Labeling

variable {L : Nat} (R : Rulers L) (top : Fin L) (v : Variant)
variable (htop : (R.gaps top).center 5 = 6*(L:Int)+2)

include htop in
theorem edge_formula (a : Arm top v) (s : Side) :
    difference (labeling R top v) (a,s) =
      value (R.gaps a.1) ((blocks top a.1 v).chart.code a.2 s) := by
  unfold difference endpoints
  simp only [labeled_endpoint]
  let b := blocks top a.1 v
  apply orientation_sound _ _ _ _ (b.certified.2.2.2.2.2 a.2 s)
  have hr := slots_permitted R top v.pattern htop rfl v.last_nonnegative _ _
    (b.certified.2.2.2.1 a.2 s)
  exact hr.1

include htop in
theorem assembled : ExactLabel (Arm top v) (12*L+2*v.extra) v.strict (labeling R top v) := by
  let p := v.pattern
  have rangeMark (r : Fin L) (i : Fin (blocks top r v).count) (u : Position) :=
    slots_permitted R top p htop rfl v.last_nonnegative r _ ((blocks top r v).certified.2.1 i u)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | ⟨⟨r,i⟩,u⟩)
    · exact Or.inl rfl
    · exact Or.inr ((permitted_iff v L _).mp (rangeMark r i u))
  · rintro (_ | ⟨⟨r,i⟩,u⟩) (_ | ⟨⟨t,j⟩,w⟩) he
    · rfl
    · have hp := (rangeMark t j w).1
      change 0 = value _ _ at he
      omega
    · have hp := (rangeMark r i u).1
      change value _ _ = 0 at he
      omega
    · obtain ⟨eq, hm⟩ := slots_injective R top p htop rfl r t _ _
        ((blocks top r v).certified.2.1 i u) ((blocks top t v).certified.2.1 j w) he
      subst t
      obtain ⟨rfl,rfl⟩ := (blocks top r v).certified.1 i u j w hm
      rfl
  · rintro ⟨⟨r,i⟩,s⟩
    rw [edge_formula R top v htop]
    exact (permitted_iff v L _).mp (slots_permitted R top p htop rfl v.last_nonnegative r _
      ((blocks top r v).certified.2.2.2.1 i s))
  · rintro ⟨⟨r,i⟩,s⟩ ⟨⟨t,j⟩,u⟩ he
    rw [edge_formula R top v htop, edge_formula R top v htop] at he
    obtain ⟨eq,hm⟩ := slots_injective R top p htop rfl r t _ _
      ((blocks top r v).certified.2.2.2.1 i s) ((blocks top t v).certified.2.2.2.1 j u) he
    subst t
    obtain ⟨rfl,rfl⟩ := (blocks top r v).certified.2.2.1 i s j u hm
    rfl
  · intro z hz
    obtain ⟨r,m,hm,he⟩ := slots_cover R top p htop rfl z ((permitted_iff v L z).mpr hz)
    obtain ⟨i,s,hi⟩ := (blocks top r v).certified.2.2.2.2.1 m hm
    refine ⟨(⟨r,i⟩,s), ?_⟩
    rw [edge_formula R top v htop]
    exact (congrArg (value (R.gaps r)) hi).trans he

end Labeling

/-- All six constructions for every count L admitting a defect-three PSDS. -/
theorem all_variants (R : Rulers L) (hL : 1 ≤ L) :
    ∃ top : Fin L, ∀ v : Variant,
      ((List.finRange L).map (fun r => (blocks top r v).count)).sum = 6*L+v.extra ∧
      ExactLabel (Arm top v) (12*L+2*v.extra) v.strict (labeling R top v) := by
  obtain ⟨top,htop⟩ := R.has_top hL
  exact ⟨top, fun v => ⟨arm_count top v, assembled R top v htop⟩⟩

#print axioms all_variants

end Decorated


/-! ## Canonical -/

namespace Decorated

/-- Rows 0 through 5 have serial index 6r+i. Extra rows of the largest
ruler are appended after all ordinary rows. -/
def armSerial (top : Fin L) (v : Variant) (a : Arm top v) : Fin (6*L+v.extra) :=
  ⟨if a.2.val < 6 then 6*a.1.val+a.2.val else 6*L+(a.2.val-6), by
    have hi := a.2.isLt
    have hc := blocks_count top a.1 v
    have hr := a.1.isLt
    split <;> split at hc <;> omega⟩

def rowAt (top : Fin L) (v : Variant) (q : Fin (6*L+v.extra)) : Arm top v :=
  if h : q.val < 6*L then
    let r : Fin L := ⟨q.val/6, by omega⟩
    ⟨r, ⟨q.val%6, by rw [blocks_count]; split <;> omega⟩⟩
  else
    ⟨top, ⟨6+(q.val-6*L), by rw [blocks_count]; simp; omega⟩⟩

theorem serial_row (top : Fin L) (v : Variant) (q : Fin (6*L+v.extra)) :
    armSerial top v (rowAt top v q) = q := by
  apply Fin.ext
  by_cases h : q.val < 6*L
  · have hmod : q.val % 6 < 6 := by omega
    rw [rowAt, dite_eq_left h]
    simp only [armSerial, hmod, ↓reduceIte]
    omega
  · have hnot : ¬6+(q.val-6*L)<6 := by omega
    rw [rowAt, dite_eq_right h]
    simp only [armSerial, hnot, ↓reduceIte]
    omega

private theorem arm_ext (x y : Arm top v) (hr : x.1 = y.1) (hi : x.2.val = y.2.val) :
    x = y := by
  obtain ⟨r,i⟩ := x
  obtain ⟨t,j⟩ := y
  change r = t at hr
  subst t
  have he : i = j := Fin.ext hi
  subst j
  rfl

theorem row_serial (top : Fin L) (v : Variant) (a : Arm top v) :
    rowAt top v (armSerial top v a) = a := by
  obtain ⟨r,i⟩ := a
  have hi := i.isLt
  have hc := blocks_count top r v
  have hr := r.isLt
  by_cases h : i.val < 6
  · have hlt : 6*r.val+i.val < 6*L := by omega
    simp only [armSerial, h, ↓reduceIte, rowAt, hlt, ↓reduceDIte]
    apply arm_ext
    · apply Fin.ext
      change (if i.val < 6 then 6*r.val+i.val else 6*L+(i.val-6))/6 = r.val
      rw [ite_eq_left h]
      omega
    · change (6*r.val+i.val)%6 = i.val
      omega
  · have ht : r = top := by split at hc <;> first | assumption | omega
    subst r
    have hnot : ¬6*L+(i.val-6) < 6*L := by omega
    simp only [armSerial, h, ↓reduceIte, rowAt, hnot, ↓reduceDIte]
    apply arm_ext
    · rfl
    · change 6+(6*L+(i.val-6)-6*L) = i.val
      omega

def moveVertex (g : α → β) : Vertex α → Vertex β
  | none => none
  | some (a,p) => some (g a,p)

theorem move_endpoint (g : α → β) (a : α) (p : Option Position) :
    moveVertex g (endpoint a p) = endpoint (g a) p := by cases p <;> rfl

theorem moved_difference (g : α → β) (f : Vertex β → Int) (a : α) (s : Side) :
    difference (fun u => f (moveVertex g u)) (a,s) = difference f (g a,s) := by
  simp [difference, endpoints, move_endpoint]

theorem move_exact {α β : Type} {f : Vertex β → Int} (g : α → β) (j : β → α)
    (hjg : ∀ a, j (g a) = a) (hgj : ∀ b, g (j b) = b) (hf : ExactLabel β n strict f) :
    ExactLabel α n strict (fun u => f (moveVertex g u)) := by
  have aux (u : Vertex α) : moveVertex j (moveVertex g u) = u := by
    rcases u with _ | ⟨a,p⟩ <;> simp [moveVertex, hjg]
  refine ⟨hf.root, fun u => hf.vertexRange _, ?_, ?_, ?_, ?_⟩
  · intro u w he
    exact (aux u).symm.trans ((congrArg (moveVertex j) (hf.vertexInjective _ _ he)).trans (aux w))
  · rintro ⟨a,s⟩
    rw [moved_difference]
    exact hf.edgeRange _
  · rintro ⟨a,s⟩ ⟨b,t⟩ he
    rw [moved_difference, moved_difference] at he
    obtain ⟨h1,h2⟩ := Prod.mk.inj (hf.edgeInjective _ _ he)
    have hab := congrArg j h1
    simp [hjg] at hab
    simp [hab,h2]
  · intro z hz
    obtain ⟨⟨b,s⟩,he⟩ := hf.edgeSurjective z hz
    exact ⟨(j b,s), by rw [moved_difference, hgj]; exact he⟩

theorem canonical_variant (R : Rulers L) (hL : 1 ≤ L) (v : Variant) :
    ∃ f, ExactLabel (Fin (6*L+v.extra)) (2*(6*L+v.extra)) v.strict f := by
  obtain ⟨top,htop⟩ := R.has_top hL
  have hf := move_exact (rowAt top v) (armSerial top v) (serial_row top v) (row_serial top v)
    (assembled R top v htop)
  have he : 12*L+2*v.extra = 2*(6*L+v.extra) := by omega
  exact ⟨_, he ▸ hf⟩

#print axioms canonical_variant

end Decorated


/-! ## Literal -/

namespace Decorated

/-- A finite certificate gives the four vertex labels on every arm. The
inverse lists are only search hints, and Lean checks both directions. -/
structure Literal (a : Nat) where
  rows : Vector (Vector Nat 4) a
  vertexInverse : Vector Nat (6*a+2)
  edgeInverse : Vector (Fin a × Side) (6*a+2)

def Literal.label (t : Literal a) : Vertex (Fin a) → Int
  | none => 0
  | some (i,p) => ((t.rows.get i).get p : Nat)

def Literal.strict (a : Nat) := a % 2 == 1

instance (n : Nat) (b : Bool) (z : Int) : Decidable (spectrum n b z) := by
  unfold spectrum; infer_instance

def Literal.Check (t : Literal a) : Prop :=
  (∀ i p, spectrum (2*a) (Literal.strict a) (t.label (some (i,p))) ∧
    t.vertexInverse.toArray[(t.rows.get i).get p]? = some (4*i.val+p.val+1)) ∧
  (∀ i s, spectrum (2*a) (Literal.strict a) (difference t.label (i,s)) ∧
    t.edgeInverse.toArray[(difference t.label (i,s)).toNat]? = some (i,s)) ∧
  (∀ d : Fin (6*a+2), spectrum (2*a) (Literal.strict a) (d.val : Int) →
    difference t.label (t.edgeInverse.get d) = (d.val : Int))

instance (t : Literal a) : Decidable t.Check := by
  unfold Literal.Check; infer_instance

theorem Literal.sound (t : Literal a) (hc : t.Check) :
    ExactLabel (Fin a) (2*a) (Literal.strict a) t.label := by
  refine ⟨rfl, ?_, ?_, fun (i,s) => (hc.2.1 i s).1, ?_, ?_⟩
  · rintro (_ | ⟨i,p⟩)
    · exact Or.inl rfl
    · exact Or.inr (hc.1 i p).1
  · rintro (_ | ⟨i,p⟩) (_ | ⟨j,q⟩) h
    · rfl
    · have hp := (hc.1 j q).1.1
      change 0 = t.label (some (j,q)) at h
      omega
    · have hp := (hc.1 i p).1.1
      change t.label (some (i,p)) = 0 at h
      omega
    · have he : (t.rows.get i).get p = (t.rows.get j).get q := by
        change (((t.rows.get i).get p : Nat) : Int) = ((t.rows.get j).get q : Nat) at h
        omega
      have hi := (hc.1 i p).2
      have hj := (hc.1 j q).2
      rw [he, hj] at hi
      injection hi with hnum
      have hp := p.isLt
      have hq := q.isLt
      have h1 : i = j := Fin.ext (by omega)
      have h2 : p = q := Fin.ext (by omega)
      simp [h1,h2]
  · rintro ⟨i,s⟩ ⟨j,u⟩ h
    have hi := (hc.2.1 i s).2
    have hj := (hc.2.1 j u).2
    rw [h,hj] at hi
    exact (Option.some.inj hi).symm
  · intro z hz
    have hbounds : 0 ≤ z ∧ z.toNat < 6*a+2 := by
      unfold spectrum at hz
      cases Literal.strict a <;> (split at hz <;> omega)
    let d : Fin (6*a+2) := ⟨z.toNat, hbounds.2⟩
    have he : (d.val : Int) = z := by dsimp [d]; omega
    refine ⟨t.edgeInverse.get d, ?_⟩
    rw [← he] at hz ⊢
    exact hc.2.2 d hz

end Decorated


/-! ## Small -/

namespace Decorated

set_option maxRecDepth 30000

set_option maxHeartbeats 4000000

-- ordinary-small.json SHA-256 257d0c1b96670d5e36a6afba5dbe3df4a9c693fe12274c5597ad36a2093d3766

-- strict-small.json SHA-256 88881ddc93293b9948c69ca4e3f061cf0c79b68ebdb14fe100d11472919ac771

private def literal1 : Literal 1 where
  rows := #v[#v[7,2,1,5]]
  vertexInverse := #v[0,3,2,0,0,4,0,1]
  edgeInverse := #v[(0,0),(0,3),(0,1),(0,4),(0,5),(0,2),(0,0),(0,0)]

private theorem small1 : ∃ f, ExactLabel (Fin 1) (2*1) (Literal.strict 1) f :=
  ⟨literal1.label, literal1.sound (by decide)⟩


private def literal2 : Literal 2 where
  rows := #v[#v[12,1,3,9],
    #v[10,7,2,11]]
  vertexInverse := #v[0,2,7,3,0,0,0,6,0,4,5,8,1,0]
  edgeInverse := #v[(0,0),(0,1),(0,3),(1,2),(1,4),(1,3),(0,5),(1,1),(0,4),(1,5),(1,0),(0,2),(0,0),(0,0)]

private theorem small2 : ∃ f, ExactLabel (Fin 2) (2*2) (Literal.strict 2) f :=
  ⟨literal2.label, literal2.sound (by decide)⟩


private def literal3 : Literal 3 where
  rows := #v[#v[16,2,5,15],
    #v[19,4,3,12],
    #v[17,6,1,13]]
  vertexInverse := #v[0,11,2,7,6,3,10,0,0,0,0,0,8,12,0,4,1,9,0,5]
  edgeInverse := #v[(0,0),(1,3),(0,1),(0,3),(1,1),(2,3),(2,1),(2,4),(1,4),(1,5),(0,5),(2,2),(2,5),(0,4),(0,2),(1,2),(0,0),(2,0),(0,0),(1,0)]

private theorem small3 : ∃ f, ExactLabel (Fin 3) (2*3) (Literal.strict 3) f :=
  ⟨literal3.label, literal3.sound (by decide)⟩


private def literal4 : Literal 4 where
  rows := #v[#v[24,2,7,22],
    #v[23,4,5,15],
    #v[18,6,3,20],
    #v[21,8,1,17]]
  vertexInverse := #v[0,15,2,11,6,7,10,3,14,0,0,0,0,0,0,8,0,16,9,0,12,13,4,5,1,0]
  edgeInverse := #v[(0,0),(1,3),(0,1),(2,3),(1,1),(0,3),(2,1),(3,3),(3,1),(3,4),(1,5),(1,4),(2,2),(3,2),(2,4),(0,5),(3,5),(2,5),(2,0),(1,2),(0,4),(3,0),(0,2),(1,0),(0,0),(0,0)]

private theorem small4 : ∃ f, ExactLabel (Fin 4) (2*4) (Literal.strict 4) f :=
  ⟨literal4.label, literal4.sound (by decide)⟩


private def literal5 : Literal 5 where
  rows := #v[#v[31,2,9,25],
    #v[28,4,7,29],
    #v[26,6,5,20],
    #v[19,8,3,21],
    #v[27,10,1,22]]
  vertexInverse := #v[0,19,2,15,6,11,10,7,14,3,18,0,0,0,0,0,0,0,0,13,12,16,20,0,0,4,9,17,5,8,0,1]
  edgeInverse := #v[(0,0),(2,3),(0,1),(1,3),(1,1),(3,3),(2,1),(0,3),(3,1),(4,3),(4,1),(3,2),(4,4),(3,4),(2,4),(2,5),(0,5),(4,2),(3,5),(3,0),(2,2),(4,5),(1,5),(0,4),(1,2),(1,4),(2,0),(4,0),(1,0),(0,2),(0,0),(0,0)]

private theorem small5 : ∃ f, ExactLabel (Fin 5) (2*5) (Literal.strict 5) f :=
  ⟨literal5.label, literal5.sound (by decide)⟩


private def literal6 : Literal 6 where
  rows := #v[#v[36,2,11,31],
    #v[35,4,9,28],
    #v[23,6,7,34],
    #v[33,8,5,21],
    #v[32,10,3,24],
    #v[30,12,1,27]]
  vertexInverse := #v[0,23,2,19,6,15,10,11,14,7,18,3,22,0,0,0,0,0,0,0,0,16,0,9,20,0,0,24,8,0,21,4,17,13,12,5,1,0]
  edgeInverse := #v[(0,0),(2,3),(0,1),(3,3),(1,1),(1,3),(2,1),(4,3),(3,1),(0,3),(4,1),(5,3),(5,1),(3,4),(4,4),(5,4),(3,5),(2,2),(5,2),(1,5),(0,5),(4,5),(4,2),(2,0),(1,4),(3,2),(5,5),(2,5),(2,4),(0,4),(5,0),(1,2),(4,0),(3,0),(0,2),(1,0),(0,0),(0,0)]

private theorem small6 : ∃ f, ExactLabel (Fin 6) (2*6) (Literal.strict 6) f :=
  ⟨literal6.label, literal6.sound (by decide)⟩


private def literal7 : Literal 7 where
  rows := #v[#v[43,2,13,33],
    #v[40,4,11,36],
    #v[39,6,9,32],
    #v[37,8,7,23],
    #v[38,10,5,29],
    #v[34,12,3,30],
    #v[35,14,1,31]]
  vertexInverse := #v[0,27,2,23,6,19,10,15,14,11,18,7,22,3,26,0,0,0,0,0,0,0,0,16,0,0,0,0,0,20,24,28,12,4,21,25,8,13,17,9,5,0,0,1]
  edgeInverse := #v[(0,0),(3,3),(0,1),(2,3),(1,1),(4,3),(2,1),(1,3),(3,1),(5,3),(4,1),(0,3),(5,1),(6,3),(6,1),(3,4),(3,5),(6,4),(5,4),(4,4),(0,5),(6,2),(5,2),(2,5),(4,5),(1,5),(2,4),(5,5),(4,2),(3,2),(6,5),(0,4),(1,4),(2,2),(5,0),(6,0),(1,2),(3,0),(4,0),(2,0),(1,0),(0,2),(0,0),(0,0)]

private theorem small7 : ∃ f, ExactLabel (Fin 7) (2*7) (Literal.strict 7) f :=
  ⟨literal7.label, literal7.sound (by decide)⟩


private def literal8 : Literal 8 where
  rows := #v[#v[48,2,15,35],
    #v[47,4,13,34],
    #v[45,6,11,28],
    #v[44,8,9,43],
    #v[42,10,7,38],
    #v[37,12,5,31],
    #v[41,14,3,32],
    #v[40,16,1,39]]
  vertexInverse := #v[0,31,2,27,6,23,10,19,14,15,18,11,22,7,26,3,30,0,0,0,0,0,0,0,0,0,0,0,12,0,0,24,28,0,8,4,0,21,20,32,29,25,17,16,13,9,0,5,1,0]
  edgeInverse := #v[(0,0),(3,3),(0,1),(4,3),(1,1),(2,3),(2,1),(5,3),(3,1),(1,3),(4,1),(6,3),(5,1),(0,3),(6,1),(7,3),(7,1),(2,5),(6,4),(5,4),(0,5),(1,5),(2,4),(7,4),(7,2),(5,2),(5,5),(6,2),(4,4),(6,5),(1,4),(4,5),(4,2),(0,4),(3,5),(3,4),(3,2),(5,0),(7,5),(2,2),(7,0),(6,0),(4,0),(1,2),(3,0),(2,0),(0,2),(1,0),(0,0),(0,0)]

private theorem small8 : ∃ f, ExactLabel (Fin 8) (2*8) (Literal.strict 8) f :=
  ⟨literal8.label, literal8.sound (by decide)⟩


private def literal9 : Literal 9 where
  rows := #v[#v[55,2,17,46],
    #v[52,4,15,38],
    #v[51,6,13,33],
    #v[50,8,11,39],
    #v[49,10,9,42],
    #v[47,12,7,53],
    #v[36,14,5,35],
    #v[40,16,3,41],
    #v[37,18,1,44]]
  vertexInverse := #v[0,35,2,31,6,27,10,23,14,19,18,15,22,11,26,7,30,3,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,28,25,33,8,16,29,32,20,0,36,0,4,21,0,17,13,9,5,24,0,1]
  edgeInverse := #v[(0,0),(4,3),(0,1),(3,3),(1,1),(5,3),(2,1),(2,3),(3,1),(6,3),(4,1),(1,3),(5,1),(7,3),(6,1),(0,3),(7,1),(8,3),(8,1),(8,2),(2,5),(6,4),(6,2),(1,5),(7,2),(7,4),(8,4),(2,4),(3,5),(0,5),(6,5),(3,4),(4,4),(4,5),(1,4),(5,2),(6,0),(8,0),(7,5),(4,2),(7,0),(5,4),(3,2),(8,5),(0,4),(2,2),(5,5),(5,0),(1,2),(4,0),(3,0),(2,0),(1,0),(0,2),(0,0),(0,0)]

private theorem small9 : ∃ f, ExactLabel (Fin 9) (2*9) (Literal.strict 9) f :=
  ⟨literal9.label, literal9.sound (by decide)⟩


private def literal10 : Literal 10 where
  rows := #v[#v[60,2,19,42],
    #v[59,4,17,43],
    #v[57,6,15,36],
    #v[56,8,13,37],
    #v[54,10,11,46],
    #v[53,12,9,55],
    #v[52,14,7,41],
    #v[49,16,5,47],
    #v[50,18,3,40],
    #v[45,20,1,48]]
  vertexInverse := #v[0,39,2,35,6,31,10,27,14,23,18,19,22,15,26,11,30,7,34,3,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,16,0,0,36,28,4,8,0,37,20,32,40,29,33,0,25,21,17,24,13,9,0,5,1,0]
  edgeInverse := #v[(0,0),(4,3),(0,1),(5,3),(1,1),(3,3),(2,1),(6,3),(3,1),(2,3),(4,1),(7,3),(5,1),(1,3),(6,1),(8,3),(7,1),(0,3),(8,1),(9,3),(9,1),(2,5),(8,4),(0,5),(3,5),(9,2),(1,5),(6,4),(9,4),(3,4),(2,4),(7,4),(8,2),(7,2),(6,5),(4,5),(4,4),(8,5),(6,2),(1,4),(0,4),(5,2),(7,5),(5,4),(4,2),(9,0),(5,5),(9,5),(3,2),(7,0),(8,0),(2,2),(6,0),(5,0),(4,0),(1,2),(3,0),(2,0),(0,2),(1,0),(0,0),(0,0)]

private theorem small10 : ∃ f, ExactLabel (Fin 10) (2*10) (Literal.strict 10) f :=
  ⟨literal10.label, literal10.sound (by decide)⟩


private def literal11 : Literal 11 where
  rows := #v[#v[67,2,21,51],
    #v[64,4,19,46],
    #v[63,6,17,40],
    #v[62,8,15,39],
    #v[61,10,13,65],
    #v[47,12,11,57],
    #v[58,14,9,50],
    #v[56,16,7,45],
    #v[43,18,5,44],
    #v[48,20,3,53],
    #v[59,22,1,54]]
  vertexInverse := #v[0,43,2,39,6,35,10,31,14,27,18,23,22,19,26,15,30,11,34,7,38,3,42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,12,0,0,33,36,32,8,21,37,0,28,4,0,40,44,0,29,24,25,41,0,17,13,9,5,20,0,1]
  edgeInverse := #v[(0,0),(5,3),(0,1),(4,3),(1,1),(6,3),(2,1),(3,3),(3,1),(7,3),(4,1),(2,3),(5,1),(8,3),(6,1),(1,3),(7,1),(9,3),(8,1),(0,3),(9,1),(10,3),(10,1),(2,5),(3,5),(8,2),(8,4),(1,5),(9,2),(7,4),(0,5),(3,4),(10,4),(9,4),(2,4),(5,2),(6,4),(10,2),(7,5),(8,5),(7,2),(6,5),(1,4),(8,0),(6,2),(5,4),(5,5),(5,0),(9,0),(0,4),(9,5),(4,2),(4,5),(10,5),(3,2),(4,4),(7,0),(2,2),(6,0),(10,0),(1,2),(4,0),(3,0),(2,0),(1,0),(0,2),(0,0),(0,0)]

private theorem small11 : ∃ f, ExactLabel (Fin 11) (2*11) (Literal.strict 11) f :=
  ⟨literal11.label, literal11.sound (by decide)⟩


private def literal12 : Literal 12 where
  rows := #v[#v[72,2,23,51],
    #v[71,4,21,48],
    #v[69,6,19,56],
    #v[68,8,17,53],
    #v[66,10,15,40],
    #v[65,12,13,60],
    #v[52,14,11,43],
    #v[62,16,9,67],
    #v[61,18,7,49],
    #v[59,20,5,46],
    #v[55,22,3,57],
    #v[64,24,1,58]]
  vertexInverse := #v[0,47,2,43,6,39,10,35,14,31,18,27,22,23,26,19,30,15,34,11,38,7,42,3,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,28,0,0,40,0,8,36,0,4,25,16,0,41,12,44,48,37,24,33,29,0,45,21,17,32,13,9,0,5,1,0]
  edgeInverse := #v[(0,0),(5,3),(0,1),(6,3),(1,1),(4,3),(2,1),(7,3),(3,1),(3,3),(4,1),(8,3),(5,1),(2,3),(6,1),(9,3),(7,1),(1,3),(8,1),(10,3),(9,1),(0,3),(10,1),(11,3),(11,1),(4,5),(9,4),(1,5),(0,5),(6,4),(4,4),(8,4),(6,5),(10,2),(11,4),(10,4),(3,5),(2,5),(6,2),(9,2),(11,2),(9,5),(8,5),(8,2),(1,4),(3,4),(7,2),(5,5),(5,4),(0,4),(2,4),(7,4),(6,0),(5,2),(10,5),(10,0),(4,2),(11,5),(7,5),(9,0),(3,2),(8,0),(7,0),(2,2),(11,0),(5,0),(4,0),(1,2),(3,0),(2,0),(0,2),(1,0),(0,0),(0,0)]

private theorem small12 : ∃ f, ExactLabel (Fin 12) (2*12) (Literal.strict 12) f :=
  ⟨literal12.label, literal12.sound (by decide)⟩


private def literal13 : Literal 13 where
  rows := #v[#v[79,2,25,63],
    #v[76,4,23,54],
    #v[75,6,21,53],
    #v[74,8,19,52],
    #v[73,10,17,56],
    #v[71,12,15,55],
    #v[70,14,13,43],
    #v[68,16,11,69],
    #v[67,18,9,66],
    #v[65,20,7,48],
    #v[64,22,5,59],
    #v[51,24,3,58],
    #v[62,26,1,61]]
  vertexInverse := #v[0,51,2,47,6,43,10,39,14,35,18,31,22,27,26,23,30,19,34,15,38,11,42,7,46,3,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,0,0,0,0,40,0,0,45,16,12,8,24,20,0,48,44,0,52,49,4,41,37,36,33,29,32,25,21,0,17,13,9,5,0,0,1]
  edgeInverse := #v[(0,0),(6,3),(0,1),(5,3),(1,1),(7,3),(2,1),(4,3),(3,1),(8,3),(4,1),(3,3),(5,1),(9,3),(6,1),(2,3),(7,1),(10,3),(8,1),(1,3),(9,1),(11,3),(10,1),(0,3),(11,1),(12,3),(12,1),(11,2),(9,4),(6,4),(6,5),(1,5),(2,5),(3,5),(11,4),(12,4),(12,2),(10,4),(0,5),(4,5),(5,5),(9,5),(10,2),(5,4),(3,4),(9,2),(4,4),(2,4),(8,4),(8,2),(1,4),(11,0),(7,2),(7,4),(10,5),(11,5),(6,2),(8,5),(7,5),(5,2),(12,5),(0,4),(12,0),(4,2),(10,0),(9,0),(3,2),(8,0),(7,0),(2,2),(6,0),(5,0),(1,2),(4,0),(3,0),(2,0),(1,0),(0,2),(0,0),(0,0)]

private theorem small13 : ∃ f, ExactLabel (Fin 13) (2*13) (Literal.strict 13) f :=
  ⟨literal13.label, literal13.sound (by decide)⟩


private def literal14 : Literal 14 where
  rows := #v[#v[82,2,27,61],
    #v[83,4,25,68],
    #v[81,6,23,56],
    #v[40,8,21,75],
    #v[78,10,19,63],
    #v[77,12,17,48],
    #v[76,14,15,44],
    #v[74,16,13,62],
    #v[55,18,11,53],
    #v[71,20,9,72],
    #v[70,22,7,79],
    #v[69,24,5,65],
    #v[73,26,3,64],
    #v[84,28,1,67]]
  vertexInverse := #v[0,55,2,51,6,47,10,43,14,39,18,35,22,31,26,27,30,23,34,19,38,15,42,11,46,7,50,3,54,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,28,0,0,0,24,0,0,0,0,36,0,33,12,0,0,0,0,4,32,20,52,48,0,56,8,45,41,37,40,49,29,16,25,21,17,44,0,9,1,5,53,0]
  edgeInverse := #v[(0,0),(6,3),(0,1),(7,3),(1,1),(5,3),(2,1),(8,3),(3,1),(4,3),(4,1),(9,3),(5,1),(3,3),(6,1),(10,3),(7,1),(2,3),(8,1),(11,3),(9,1),(1,3),(10,1),(12,3),(11,1),(0,3),(12,1),(13,3),(13,1),(6,5),(6,4),(5,5),(3,2),(2,5),(0,5),(8,4),(5,4),(8,2),(12,4),(13,4),(3,0),(11,4),(8,5),(1,5),(4,5),(11,2),(7,4),(12,2),(10,2),(7,5),(2,4),(9,2),(9,4),(4,4),(3,5),(8,0),(13,2),(10,4),(7,2),(0,4),(11,5),(12,5),(6,2),(9,5),(1,4),(5,2),(13,5),(3,4),(4,2),(11,0),(10,0),(9,0),(10,5),(12,0),(7,0),(2,2),(6,0),(5,0),(4,0),(1,2),(0,2),(2,0),(0,0),(1,0),(13,0),(0,0)]

private theorem small14 : ∃ f, ExactLabel (Fin 14) (2*14) (Literal.strict 14) f :=
  ⟨literal14.label, literal14.sound (by decide)⟩


private def literal15 : Literal 15 where
  rows := #v[#v[43,2,29,71],
    #v[88,4,27,78],
    #v[87,6,25,56],
    #v[86,8,23,60],
    #v[85,10,21,57],
    #v[83,12,19,75],
    #v[82,14,17,84],
    #v[80,16,15,55],
    #v[79,18,13,51],
    #v[77,20,11,66],
    #v[76,22,9,67],
    #v[72,24,7,73],
    #v[91,26,5,58],
    #v[62,28,3,63],
    #v[89,30,1,74]]
  vertexInverse := #v[0,59,2,55,6,51,10,47,14,43,18,39,22,35,26,31,30,27,34,23,38,19,42,15,46,11,50,7,54,3,58,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,36,0,0,0,32,12,20,52,0,16,0,53,56,0,0,40,44,0,0,0,4,45,48,60,24,41,37,8,33,29,0,25,21,28,17,13,9,5,57,0,49]
  edgeInverse := #v[(0,0),(7,3),(0,1),(6,3),(1,1),(8,3),(2,1),(5,3),(3,1),(9,3),(4,1),(4,3),(5,1),(10,3),(6,1),(3,3),(7,1),(11,3),(8,1),(2,3),(9,1),(12,3),(10,1),(1,3),(11,1),(13,3),(12,1),(0,3),(13,1),(14,3),(14,1),(2,5),(12,4),(8,4),(13,2),(13,4),(4,5),(3,5),(8,5),(7,4),(7,5),(0,2),(0,5),(0,0),(14,4),(10,4),(9,4),(4,4),(11,2),(11,4),(2,4),(1,5),(3,4),(12,5),(10,2),(9,5),(5,5),(9,2),(10,5),(14,2),(13,5),(8,2),(13,0),(5,4),(7,2),(12,2),(11,5),(6,5),(6,2),(0,4),(6,4),(5,2),(11,0),(14,5),(1,4),(4,2),(10,0),(9,0),(3,2),(8,0),(7,0),(2,2),(6,0),(5,0),(1,2),(4,0),(3,0),(2,0),(1,0),(14,0),(0,0),(12,0)]

private theorem small15 : ∃ f, ExactLabel (Fin 15) (2*15) (Literal.strict 15) f :=
  ⟨literal15.label, literal15.sound (by decide)⟩


private def literal16 : Literal 16 where
  rows := #v[#v[96,2,31,64],
    #v[95,4,29,75],
    #v[93,6,27,67],
    #v[92,8,25,72],
    #v[90,10,23,66],
    #v[89,12,21,87],
    #v[88,14,19,73],
    #v[86,16,17,51],
    #v[85,18,15,68],
    #v[83,20,13,58],
    #v[82,22,11,80],
    #v[81,24,9,61],
    #v[65,26,7,62],
    #v[79,28,5,77],
    #v[78,30,3,71],
    #v[76,32,1,74]]
  vertexInverse := #v[0,63,2,59,6,55,10,51,14,47,18,43,22,39,26,35,30,31,34,27,38,23,42,19,46,15,50,11,54,7,58,3,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0,0,40,0,0,48,52,0,4,49,20,12,36,0,0,60,16,28,64,8,61,56,57,53,44,45,41,37,0,33,29,24,25,21,17,0,13,9,0,5,1,0]
  edgeInverse := #v[(0,0),(7,3),(0,1),(8,3),(1,1),(6,3),(2,1),(9,3),(3,1),(5,3),(4,1),(10,3),(5,1),(4,3),(6,1),(11,3),(7,1),(3,3),(8,1),(12,3),(9,1),(2,3),(10,1),(13,3),(11,1),(1,3),(12,1),(14,3),(13,1),(0,3),(14,1),(15,3),(15,1),(0,5),(7,5),(7,4),(12,4),(11,4),(9,4),(12,2),(2,5),(14,4),(15,4),(4,5),(15,2),(9,5),(1,5),(3,5),(14,2),(13,4),(8,4),(13,2),(11,5),(8,5),(6,5),(12,5),(4,4),(11,2),(10,4),(6,4),(10,2),(2,4),(0,4),(9,2),(3,4),(12,0),(5,5),(8,2),(14,5),(10,5),(7,2),(1,4),(13,5),(15,5),(6,2),(5,4),(15,0),(5,2),(14,0),(13,0),(4,2),(11,0),(10,0),(9,0),(3,2),(8,0),(7,0),(2,2),(6,0),(5,0),(4,0),(1,2),(3,0),(2,0),(0,2),(1,0),(0,0),(0,0)]

private theorem small16 : ∃ f, ExactLabel (Fin 16) (2*16) (Literal.strict 16) f :=
  ⟨literal16.label, literal16.sound (by decide)⟩


private def literal17 : Literal 17 where
  rows := #v[#v[103,2,33,77],
    #v[100,4,31,74],
    #v[99,6,29,67],
    #v[98,8,27,66],
    #v[97,10,25,60],
    #v[95,12,23,76],
    #v[94,14,21,68],
    #v[92,16,19,61],
    #v[91,18,17,96],
    #v[89,20,15,87],
    #v[88,22,13,73],
    #v[86,24,11,79],
    #v[85,26,9,72],
    #v[84,28,7,64],
    #v[82,30,5,70],
    #v[81,32,3,80],
    #v[71,34,1,75]]
  vertexInverse := #v[0,67,2,63,6,59,10,55,14,51,18,47,22,43,26,39,30,35,34,31,38,27,42,23,46,19,50,15,54,11,58,7,62,3,66,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,32,0,0,56,0,16,12,28,0,60,65,52,44,8,68,24,4,0,48,64,61,57,0,53,49,45,40,41,37,0,33,29,0,25,21,36,17,13,9,5,0,0,1]
  edgeInverse := #v[(0,0),(8,3),(0,1),(7,3),(1,1),(9,3),(2,1),(6,3),(3,1),(10,3),(4,1),(5,3),(5,1),(11,3),(6,1),(4,3),(7,1),(12,3),(8,1),(3,3),(9,1),(13,3),(10,1),(2,3),(11,1),(14,3),(12,1),(1,3),(13,1),(15,3),(14,1),(0,3),(15,1),(16,3),(16,1),(4,5),(13,4),(16,2),(2,5),(3,5),(14,4),(16,4),(7,5),(1,5),(0,5),(7,4),(12,4),(6,5),(15,4),(15,2),(4,4),(10,4),(14,2),(5,5),(6,4),(11,4),(13,2),(13,5),(3,4),(12,2),(10,5),(2,4),(11,2),(12,5),(5,4),(14,5),(10,2),(9,4),(11,5),(9,2),(1,4),(16,0),(9,5),(8,2),(16,5),(0,4),(7,2),(15,5),(8,4),(8,5),(6,2),(15,0),(14,0),(5,2),(13,0),(12,0),(11,0),(4,2),(10,0),(9,0),(3,2),(8,0),(7,0),(2,2),(6,0),(5,0),(1,2),(4,0),(3,0),(2,0),(1,0),(0,2),(0,0),(0,0)]

private theorem small17 : ∃ f, ExactLabel (Fin 17) (2*17) (Literal.strict 17) f :=
  ⟨literal17.label, literal17.sound (by decide)⟩


private def literal18 : Literal 18 where
  rows := #v[#v[108,2,35,82],
    #v[107,4,33,74],
    #v[105,6,31,79],
    #v[104,8,29,67],
    #v[102,10,27,64],
    #v[101,12,25,80],
    #v[100,14,23,75],
    #v[98,16,21,87],
    #v[97,18,19,103],
    #v[95,20,17,84],
    #v[94,22,15,71],
    #v[93,24,13,63],
    #v[91,26,11,68],
    #v[90,28,9,86],
    #v[76,30,7,70],
    #v[83,32,5,92],
    #v[78,34,3,77],
    #v[81,36,1,89]]
  vertexInverse := #v[0,71,2,67,6,63,10,59,14,55,18,51,22,47,26,43,30,39,34,35,38,31,42,27,46,23,50,19,54,15,58,11,62,7,66,3,70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,20,0,0,16,52,0,60,44,0,0,8,28,57,68,65,12,24,69,4,61,40,0,56,32,0,72,53,49,64,45,41,37,0,33,29,0,25,21,17,36,13,9,0,5,1,0]
  edgeInverse := #v[(0,0),(8,3),(0,1),(9,3),(1,1),(7,3),(2,1),(10,3),(3,1),(6,3),(4,1),(11,3),(5,1),(5,3),(6,1),(12,3),(7,1),(4,3),(8,1),(13,3),(9,1),(3,3),(10,1),(14,3),(11,1),(2,3),(12,1),(15,3),(13,1),(1,3),(14,1),(16,3),(15,1),(0,3),(16,1),(17,3),(17,1),(4,5),(3,5),(11,4),(14,4),(1,5),(12,4),(16,4),(16,2),(17,2),(14,2),(0,5),(2,5),(10,4),(11,5),(15,2),(6,5),(17,4),(4,4),(5,5),(10,5),(12,5),(13,4),(3,4),(15,4),(6,4),(13,2),(14,5),(9,4),(12,2),(7,5),(9,5),(5,4),(11,2),(1,4),(7,4),(10,2),(2,4),(16,5),(9,2),(14,0),(13,5),(16,0),(8,2),(0,4),(17,0),(7,2),(15,0),(8,5),(8,4),(6,2),(15,5),(17,5),(5,2),(13,0),(12,0),(4,2),(11,0),(10,0),(9,0),(3,2),(8,0),(7,0),(2,2),(6,0),(5,0),(4,0),(1,2),(3,0),(2,0),(0,2),(1,0),(0,0),(0,0)]

private theorem small18 : ∃ f, ExactLabel (Fin 18) (2*18) (Literal.strict 18) f :=
  ⟨literal18.label, literal18.sound (by decide)⟩


private def literal19 : Literal 19 where
  rows := #v[#v[115,2,37,88],
    #v[112,4,35,84],
    #v[111,6,33,81],
    #v[110,8,31,75],
    #v[109,10,29,70],
    #v[107,12,27,67],
    #v[106,14,25,83],
    #v[104,16,23,93],
    #v[103,18,21,94],
    #v[101,20,19,113],
    #v[100,22,17,76],
    #v[98,24,15,80],
    #v[97,26,13,92],
    #v[96,28,11,73],
    #v[91,30,9,72],
    #v[89,32,7,71],
    #v[87,34,5,77],
    #v[82,36,3,86],
    #v[90,38,1,85]]
  vertexInverse := #v[0,75,2,71,6,67,10,63,14,59,18,55,22,51,26,47,30,43,34,39,38,35,42,31,46,27,50,23,54,19,58,15,62,11,66,7,70,3,74,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,0,0,20,64,60,56,0,16,44,68,0,0,48,12,69,28,8,76,72,65,4,61,73,57,52,32,36,0,53,49,45,0,41,37,0,33,29,0,25,21,0,17,13,9,5,40,0,1]
  edgeInverse := #v[(0,0),(9,3),(0,1),(8,3),(1,1),(10,3),(2,1),(7,3),(3,1),(11,3),(4,1),(6,3),(5,1),(12,3),(6,1),(5,3),(7,1),(13,3),(8,1),(4,3),(9,1),(14,3),(10,1),(3,3),(11,1),(15,3),(12,1),(2,3),(13,1),(16,3),(14,1),(1,3),(15,1),(17,3),(16,1),(0,3),(17,1),(18,3),(18,1),(15,4),(5,5),(4,5),(14,4),(16,4),(3,5),(13,4),(17,2),(18,4),(2,5),(1,5),(17,4),(0,5),(18,2),(16,2),(10,4),(5,4),(11,4),(15,2),(6,5),(10,5),(4,4),(14,2),(13,5),(14,5),(15,5),(11,5),(12,4),(3,4),(13,2),(6,4),(7,5),(12,2),(16,5),(8,5),(11,2),(2,4),(8,4),(7,4),(10,2),(12,5),(1,4),(9,2),(17,0),(17,5),(18,5),(8,2),(0,4),(16,0),(7,2),(15,0),(18,0),(14,0),(6,2),(9,4),(9,5),(5,2),(13,0),(12,0),(11,0),(4,2),(10,0),(9,0),(3,2),(8,0),(7,0),(2,2),(6,0),(5,0),(1,2),(4,0),(3,0),(2,0),(1,0),(0,2),(0,0),(0,0)]

private theorem small19 : ∃ f, ExactLabel (Fin 19) (2*19) (Literal.strict 19) f :=
  ⟨literal19.label, literal19.sound (by decide)⟩


private def literal20 : Literal 20 where
  rows := #v[#v[120,2,39,80],
    #v[119,4,37,97],
    #v[117,6,35,86],
    #v[116,8,33,90],
    #v[114,10,31,76],
    #v[113,12,29,75],
    #v[112,14,27,70],
    #v[110,16,25,104],
    #v[109,18,23,87],
    #v[107,20,21,73],
    #v[106,22,19,108],
    #v[105,24,17,85],
    #v[103,26,15,91],
    #v[102,28,13,72],
    #v[100,30,11,101],
    #v[99,32,9,81],
    #v[96,34,7,82],
    #v[83,36,5,78],
    #v[92,38,3,88],
    #v[95,40,1,98]]
  vertexInverse := #v[0,79,2,75,6,71,10,67,14,63,18,59,22,55,26,51,30,47,34,43,38,39,42,35,46,31,50,27,54,23,58,19,62,15,66,11,70,7,74,3,78,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,0,56,40,0,24,20,0,72,0,4,64,68,69,0,48,12,36,76,0,16,52,73,0,0,77,65,8,80,61,57,60,53,49,32,45,41,37,44,33,29,0,25,21,17,0,13,9,0,5,1,0]
  edgeInverse := #v[(0,0),(9,3),(0,1),(10,3),(1,1),(8,3),(2,1),(11,3),(3,1),(7,3),(4,1),(12,3),(5,1),(6,3),(6,1),(13,3),(7,1),(5,3),(8,1),(14,3),(9,1),(4,3),(10,1),(15,3),(11,1),(3,3),(12,1),(16,3),(13,1),(2,3),(14,1),(17,3),(15,1),(1,3),(16,1),(18,3),(17,1),(0,3),(18,1),(19,3),(19,1),(0,5),(17,4),(6,5),(13,4),(4,5),(5,5),(17,2),(16,4),(15,4),(18,4),(2,5),(9,5),(9,4),(18,2),(19,2),(6,4),(3,5),(19,4),(13,5),(1,5),(11,4),(16,2),(5,4),(8,5),(12,4),(4,4),(15,2),(11,5),(8,4),(14,2),(14,4),(15,5),(17,5),(13,2),(16,5),(12,5),(12,2),(0,4),(7,5),(2,4),(11,2),(3,4),(17,0),(10,2),(18,5),(10,4),(9,2),(7,4),(10,5),(14,5),(8,2),(18,0),(1,4),(7,2),(19,0),(16,0),(19,5),(6,2),(15,0),(14,0),(5,2),(13,0),(12,0),(4,2),(11,0),(10,0),(9,0),(3,2),(8,0),(7,0),(2,2),(6,0),(5,0),(4,0),(1,2),(3,0),(2,0),(0,2),(1,0),(0,0),(0,0)]

private theorem small20 : ∃ f, ExactLabel (Fin 20) (2*20) (Literal.strict 20) f :=
  ⟨literal20.label, literal20.sound (by decide)⟩


private def literal21 : Literal 21 where
  rows := #v[#v[127,2,41,89],
    #v[124,4,39,98],
    #v[123,6,37,88],
    #v[122,8,35,107],
    #v[121,10,33,77],
    #v[119,12,31,83],
    #v[118,14,29,79],
    #v[116,16,27,80],
    #v[96,18,25,72],
    #v[113,20,23,97],
    #v[112,22,21,82],
    #v[110,24,19,81],
    #v[109,26,17,114],
    #v[108,28,15,73],
    #v[106,30,13,111],
    #v[105,32,11,100],
    #v[103,34,9,104],
    #v[102,36,7,92],
    #v[101,38,5,84],
    #v[115,40,3,95],
    #v[91,42,1,85]]
  vertexInverse := #v[0,83,2,79,6,75,10,71,14,67,18,63,22,59,26,55,30,51,34,47,38,43,42,39,46,35,50,31,54,27,58,23,62,19,66,15,70,11,74,7,78,3,82,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,56,0,0,0,20,0,28,32,48,44,24,76,84,0,0,12,4,0,81,72,0,0,80,33,40,8,0,64,73,69,65,68,61,57,16,53,49,45,60,41,37,52,77,29,0,25,21,0,17,13,9,5,0,0,1]
  edgeInverse := #v[(0,0),(10,3),(0,1),(9,3),(1,1),(11,3),(2,1),(8,3),(3,1),(12,3),(4,1),(7,3),(5,1),(13,3),(6,1),(6,3),(7,1),(14,3),(8,1),(5,3),(9,1),(15,3),(10,1),(4,3),(11,1),(16,3),(12,1),(3,3),(13,1),(17,3),(14,1),(2,3),(15,1),(18,3),(16,1),(1,3),(17,1),(19,3),(18,1),(0,3),(19,1),(20,3),(20,1),(20,4),(4,5),(13,4),(18,4),(8,5),(0,5),(20,2),(6,5),(2,5),(5,5),(7,5),(8,4),(19,4),(17,4),(11,4),(13,5),(1,5),(10,4),(10,5),(11,5),(18,2),(7,4),(6,4),(17,2),(4,4),(15,4),(16,2),(16,4),(5,4),(3,5),(15,2),(9,5),(19,2),(14,2),(9,4),(8,2),(18,5),(13,2),(14,4),(2,4),(12,2),(20,5),(17,5),(11,2),(0,4),(12,4),(15,5),(10,2),(20,0),(19,5),(9,2),(1,4),(16,5),(8,0),(12,5),(14,5),(3,4),(7,2),(18,0),(17,0),(16,0),(6,2),(15,0),(14,0),(5,2),(13,0),(12,0),(11,0),(4,2),(10,0),(9,0),(3,2),(19,0),(7,0),(2,2),(6,0),(5,0),(1,2),(4,0),(3,0),(2,0),(1,0),(0,2),(0,0),(0,0)]

private theorem small21 : ∃ f, ExactLabel (Fin 21) (2*21) (Literal.strict 21) f :=
  ⟨literal21.label, literal21.sound (by decide)⟩


private def literal22 : Literal 22 where
  rows := #v[#v[132,2,43,110],
    #v[49,4,41,106],
    #v[85,6,39,87],
    #v[131,8,37,98],
    #v[126,10,35,94],
    #v[125,12,33,113],
    #v[124,14,31,101],
    #v[122,16,29,79],
    #v[121,18,27,89],
    #v[119,20,25,97],
    #v[129,22,23,69],
    #v[117,24,21,81],
    #v[115,26,19,77],
    #v[114,28,17,111],
    #v[112,30,15,83],
    #v[128,32,13,86],
    #v[109,34,11,108],
    #v[105,36,9,127],
    #v[104,38,7,102],
    #v[92,40,5,116],
    #v[120,42,3,130],
    #v[100,44,1,99]]
  vertexInverse := #v[0,87,2,83,6,79,10,75,14,71,18,67,22,63,26,59,30,55,34,51,38,47,42,43,46,39,50,35,54,31,58,27,62,23,66,19,70,15,74,11,78,7,82,3,86,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,0,0,0,0,0,0,0,52,0,32,0,48,0,60,0,9,64,12,0,36,0,0,77,0,20,0,0,40,16,88,85,28,76,0,73,69,8,0,68,65,4,56,57,24,53,49,80,45,0,37,81,33,29,0,25,21,17,72,61,41,84,13,1,0]
  edgeInverse := #v[(0,0),(10,3),(0,1),(11,3),(1,1),(9,3),(2,1),(12,3),(3,1),(8,3),(4,1),(13,3),(5,1),(7,3),(6,1),(14,3),(7,1),(6,3),(8,1),(15,3),(9,1),(5,3),(10,1),(16,3),(11,1),(4,3),(12,1),(17,3),(13,1),(3,3),(14,1),(18,3),(15,1),(2,3),(16,1),(19,3),(17,1),(1,3),(18,1),(20,3),(19,1),(0,3),(20,1),(21,3),(21,1),(1,2),(10,5),(10,4),(2,5),(1,0),(7,5),(12,4),(19,2),(14,4),(15,4),(21,4),(21,2),(11,4),(12,5),(4,5),(11,5),(3,5),(8,5),(7,4),(18,4),(1,5),(18,2),(0,5),(14,5),(17,2),(6,5),(8,4),(9,5),(15,5),(16,4),(16,2),(19,4),(9,4),(20,2),(2,2),(5,5),(2,4),(14,2),(13,4),(4,4),(2,0),(13,2),(6,4),(20,4),(12,2),(3,4),(17,4),(19,0),(11,2),(13,5),(18,5),(15,2),(16,5),(21,5),(9,2),(21,0),(5,4),(1,4),(8,2),(18,0),(17,0),(7,2),(10,2),(0,4),(16,0),(6,2),(19,5),(14,0),(5,2),(13,0),(12,0),(4,2),(11,0),(17,5),(9,0),(20,0),(8,0),(7,0),(3,2),(6,0),(5,0),(4,0),(20,5),(15,0),(10,0),(0,2),(3,0),(0,0),(0,0)]

private theorem small22 : ∃ f, ExactLabel (Fin 22) (2*22) (Literal.strict 22) f :=
  ⟨literal22.label, literal22.sound (by decide)⟩


private def literal23 : Literal 23 where
  rows := #v[#v[132,2,45,125],
    #v[128,4,43,94],
    #v[62,6,41,95],
    #v[121,8,39,108],
    #v[126,10,37,98],
    #v[137,12,35,116],
    #v[129,14,33,107],
    #v[133,16,31,79],
    #v[136,18,29,105],
    #v[122,20,27,80],
    #v[131,22,25,89],
    #v[92,24,23,102],
    #v[75,26,21,73],
    #v[134,28,19,124],
    #v[127,30,17,103],
    #v[139,32,15,97],
    #v[91,34,13,111],
    #v[120,36,11,130],
    #v[110,38,9,123],
    #v[135,40,7,90],
    #v[101,42,5,113],
    #v[99,44,3,114],
    #v[112,46,1,104]]
  vertexInverse := #v[0,91,2,87,6,83,10,79,14,75,18,71,22,67,26,63,30,59,34,55,38,51,42,47,46,43,50,39,54,35,58,31,62,27,66,23,70,19,74,15,78,11,82,7,86,3,90,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,52,0,49,0,0,0,32,40,0,0,0,0,0,0,0,0,44,80,65,45,0,8,12,0,64,20,85,0,81,48,60,92,36,0,28,16,0,73,68,89,84,88,0,24,0,0,0,69,13,37,76,56,4,17,57,5,25,72,41,1,29,53,77,33,21,0,61]
  edgeInverse := #v[(0,0),(11,3),(0,1),(10,3),(1,1),(12,3),(2,1),(9,3),(3,1),(13,3),(4,1),(8,3),(5,1),(14,3),(6,1),(7,3),(7,1),(15,3),(8,1),(6,3),(9,1),(16,3),(10,1),(5,3),(11,1),(17,3),(12,1),(4,3),(13,1),(18,3),(14,1),(3,3),(15,1),(19,3),(16,1),(2,3),(17,1),(20,3),(18,1),(1,3),(19,1),(21,3),(20,1),(0,3),(21,1),(22,3),(22,1),(12,4),(7,5),(12,2),(19,4),(1,5),(12,5),(9,5),(2,5),(21,2),(2,2),(16,2),(22,4),(20,2),(9,4),(4,5),(2,0),(7,4),(10,5),(15,4),(22,2),(10,4),(11,2),(3,5),(21,4),(20,4),(18,2),(14,4),(6,5),(12,0),(8,5),(16,4),(11,4),(11,5),(0,5),(5,5),(15,5),(19,5),(17,2),(18,4),(14,5),(8,4),(4,4),(2,4),(1,4),(16,0),(11,0),(6,4),(17,4),(19,2),(13,4),(14,2),(16,5),(21,0),(3,4),(20,0),(9,2),(22,5),(5,4),(13,5),(13,2),(15,2),(20,5),(10,2),(18,0),(21,5),(22,0),(3,2),(18,5),(6,2),(4,2),(7,2),(8,2),(17,5),(17,0),(3,0),(9,0),(0,4),(1,2),(5,2),(4,0),(14,0),(1,0),(6,0),(0,2),(10,0),(0,0),(7,0),(13,0),(19,0),(8,0),(5,0),(0,0),(15,0)]

private theorem small23 : ∃ f, ExactLabel (Fin 23) (2*23) (Literal.strict 23) f :=
  ⟨literal23.label, literal23.sound (by decide)⟩


private def literal24 : Literal 24 where
  rows := #v[#v[143,2,47,114],
    #v[128,4,45,101],
    #v[140,6,43,98],
    #v[73,8,41,90],
    #v[132,10,39,124],
    #v[88,12,37,103],
    #v[139,14,35,119],
    #v[137,16,33,94],
    #v[133,18,31,93],
    #v[131,20,29,80],
    #v[142,22,27,81],
    #v[118,24,25,105],
    #v[127,26,23,130],
    #v[126,28,21,134],
    #v[129,30,19,87],
    #v[95,32,17,96],
    #v[136,34,15,84],
    #v[123,36,13,122],
    #v[108,38,11,141],
    #v[117,40,9,92],
    #v[116,42,7,100],
    #v[144,44,5,115],
    #v[135,46,3,99],
    #v[138,48,1,120]]
  vertexInverse := #v[0,95,2,91,6,87,10,83,14,79,18,75,22,71,26,67,30,63,34,59,38,55,42,51,46,47,50,43,54,39,58,35,62,31,66,27,70,23,74,19,78,15,82,11,86,7,90,3,94,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,40,44,0,0,68,0,0,60,21,0,16,0,80,36,32,61,64,0,12,92,84,8,0,24,0,48,0,0,73,0,0,0,0,0,4,88,81,77,45,28,96,0,72,69,20,0,53,49,5,57,52,37,17,33,56,89,65,29,93,25,9,76,41,1,85,0]
  edgeInverse := #v[(0,0),(11,3),(0,1),(12,3),(1,1),(10,3),(2,1),(13,3),(3,1),(9,3),(4,1),(14,3),(5,1),(8,3),(6,1),(15,3),(7,1),(7,3),(8,1),(16,3),(9,1),(6,3),(10,1),(17,3),(11,1),(5,3),(12,1),(18,3),(13,1),(4,3),(14,1),(19,3),(15,1),(3,3),(16,1),(20,3),(17,1),(2,3),(18,1),(21,3),(19,1),(1,3),(20,1),(22,3),(21,1),(0,3),(22,1),(23,3),(23,1),(3,5),(16,4),(9,5),(19,4),(22,4),(10,5),(2,5),(1,5),(14,4),(20,4),(10,4),(9,4),(7,5),(8,5),(15,2),(15,4),(3,2),(5,5),(0,5),(14,5),(16,5),(18,2),(21,4),(23,4),(3,0),(20,2),(8,4),(5,2),(19,2),(7,4),(15,5),(11,5),(11,4),(3,4),(19,5),(6,5),(4,5),(17,4),(17,2),(5,0),(22,2),(23,2),(5,4),(2,4),(20,5),(11,2),(15,0),(22,5),(1,4),(13,2),(14,2),(21,2),(12,2),(16,2),(18,4),(12,4),(6,4),(13,4),(12,5),(18,0),(17,5),(21,5),(9,2),(0,4),(13,5),(4,4),(8,2),(20,0),(19,0),(11,0),(23,5),(10,2),(7,2),(4,2),(17,0),(1,2),(6,2),(13,0),(12,0),(1,0),(14,0),(18,5),(9,0),(4,0),(8,0),(2,2),(22,0),(16,0),(7,0),(23,0),(6,0),(2,0),(0,2),(10,0),(0,0),(21,0),(0,0)]

private theorem small24 : ∃ f, ExactLabel (Fin 24) (2*24) (Literal.strict 24) f :=
  ⟨literal24.label, literal24.sound (by decide)⟩


private def literal25 : Literal 25 where
  rows := #v[#v[151,2,49,121],
    #v[148,4,47,117],
    #v[147,6,45,105],
    #v[146,8,43,124],
    #v[145,10,41,98],
    #v[143,12,39,118],
    #v[142,14,37,119],
    #v[140,16,35,112],
    #v[139,18,33,92],
    #v[137,20,31,109],
    #v[136,22,29,131],
    #v[134,24,27,88],
    #v[133,26,25,81],
    #v[132,28,23,96],
    #v[130,30,21,116],
    #v[129,32,19,103],
    #v[127,34,17,135],
    #v[126,36,15,90],
    #v[125,38,13,107],
    #v[123,40,11,102],
    #v[122,42,9,94],
    #v[120,44,7,110],
    #v[111,46,5,97],
    #v[115,48,3,101],
    #v[108,50,1,113]]
  vertexInverse := #v[0,99,2,95,6,91,10,87,14,83,18,79,22,75,26,71,30,67,34,63,38,59,42,55,46,51,50,47,54,43,58,39,62,35,66,31,70,27,74,23,78,19,82,15,86,11,90,7,94,3,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,0,0,0,48,0,72,0,36,0,84,0,56,92,20,0,0,96,80,64,0,12,0,76,97,40,88,89,32,100,0,93,60,8,24,28,85,4,81,77,16,73,69,65,0,61,57,44,53,49,45,68,41,37,0,33,29,0,25,21,0,17,13,9,5,0,0,1]
  edgeInverse := #v[(0,0),(12,3),(0,1),(11,3),(1,1),(13,3),(2,1),(10,3),(3,1),(14,3),(4,1),(9,3),(5,1),(15,3),(6,1),(8,3),(7,1),(16,3),(8,1),(7,3),(9,1),(17,3),(10,1),(6,3),(11,1),(18,3),(12,1),(5,3),(13,1),(19,3),(14,1),(4,3),(15,1),(20,3),(16,1),(3,3),(17,1),(21,3),(18,1),(2,3),(19,1),(22,3),(20,1),(1,3),(21,1),(23,3),(22,1),(0,3),(23,1),(24,3),(24,1),(22,4),(20,4),(23,4),(17,4),(12,4),(12,5),(4,5),(24,2),(8,5),(2,5),(11,5),(19,4),(24,4),(11,4),(22,2),(21,4),(23,2),(13,4),(18,4),(1,5),(15,4),(0,5),(13,5),(8,4),(17,5),(21,2),(7,5),(9,5),(5,5),(20,2),(3,5),(6,5),(19,2),(15,5),(20,5),(14,4),(18,2),(4,4),(9,4),(17,2),(19,5),(22,5),(16,2),(18,5),(14,5),(7,4),(15,2),(23,5),(2,4),(14,2),(16,4),(10,5),(21,5),(13,2),(6,4),(5,4),(12,2),(24,0),(10,4),(11,2),(22,0),(24,5),(1,4),(10,2),(23,0),(3,4),(9,2),(16,5),(0,4),(21,0),(8,2),(20,0),(19,0),(7,2),(18,0),(17,0),(16,0),(6,2),(15,0),(14,0),(5,2),(13,0),(12,0),(11,0),(4,2),(10,0),(9,0),(3,2),(8,0),(7,0),(2,2),(6,0),(5,0),(1,2),(4,0),(3,0),(2,0),(1,0),(0,2),(0,0),(0,0)]

private theorem small25 : ∃ f, ExactLabel (Fin 25) (2*25) (Literal.strict 25) f :=
  ⟨literal25.label, literal25.sound (by decide)⟩


private def literal26 : Literal 26 where
  rows := #v[#v[123,2,51,111],
    #v[155,4,49,147],
    #v[153,6,47,122],
    #v[152,8,45,100],
    #v[150,10,43,104],
    #v[149,12,41,97],
    #v[148,14,39,96],
    #v[146,16,37,99],
    #v[145,18,35,88],
    #v[78,20,33,92],
    #v[142,22,31,112],
    #v[141,24,29,98],
    #v[139,26,27,91],
    #v[138,28,25,116],
    #v[136,30,23,134],
    #v[135,32,21,108],
    #v[133,34,19,114],
    #v[132,36,17,143],
    #v[131,38,15,115],
    #v[129,40,13,137],
    #v[128,42,11,126],
    #v[156,44,9,110],
    #v[154,46,7,109],
    #v[119,48,5,127],
    #v[118,50,3,117],
    #v[125,52,1,106]]
  vertexInverse := #v[0,103,2,99,6,95,10,91,14,87,18,83,22,79,26,75,30,71,34,67,38,63,42,59,46,55,50,51,54,47,58,43,62,39,66,35,70,31,74,27,78,23,82,19,86,15,90,11,94,7,98,3,102,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,36,0,0,52,40,0,0,0,28,24,48,32,16,0,0,0,20,0,104,0,64,92,88,4,44,0,68,76,56,100,97,93,0,0,12,1,0,101,84,96,81,77,0,73,69,65,60,61,57,80,53,49,0,45,41,72,0,33,29,8,25,21,17,0,13,9,89,5,85,0]
  edgeInverse := #v[(0,0),(12,3),(0,1),(13,3),(1,1),(11,3),(2,1),(14,3),(3,1),(10,3),(4,1),(15,3),(5,1),(9,3),(6,1),(16,3),(7,1),(8,3),(8,1),(17,3),(9,1),(7,3),(10,1),(18,3),(11,1),(6,3),(12,1),(19,3),(13,1),(5,3),(14,1),(20,3),(15,1),(4,3),(16,1),(21,3),(17,1),(3,3),(18,1),(22,3),(19,1),(2,3),(20,1),(23,3),(21,1),(1,3),(22,1),(24,3),(23,1),(0,3),(24,1),(25,3),(25,1),(8,5),(25,4),(3,5),(5,5),(6,5),(9,2),(9,5),(0,5),(4,5),(7,5),(22,4),(12,5),(12,4),(21,4),(24,4),(24,2),(11,5),(8,4),(23,2),(9,4),(25,2),(11,4),(2,5),(15,4),(18,4),(9,0),(23,4),(16,4),(10,5),(6,4),(7,4),(20,4),(5,4),(20,2),(15,5),(13,4),(19,2),(10,4),(13,5),(3,4),(18,2),(4,4),(16,5),(17,2),(19,4),(1,5),(16,2),(18,5),(21,5),(22,5),(15,2),(14,4),(25,5),(14,2),(17,4),(22,2),(0,4),(13,2),(14,5),(21,2),(12,2),(24,5),(20,5),(2,4),(11,2),(24,0),(23,0),(10,2),(0,2),(23,5),(0,0),(19,5),(25,0),(17,5),(8,2),(20,0),(19,0),(7,2),(18,0),(17,0),(16,0),(6,2),(15,0),(14,0),(5,2),(13,0),(12,0),(4,2),(11,0),(10,0),(1,4),(3,2),(8,0),(7,0),(2,2),(6,0),(5,0),(4,0),(1,2),(3,0),(2,0),(22,0),(1,0),(21,0),(0,0)]

private theorem small26 : ∃ f, ExactLabel (Fin 26) (2*26) (Literal.strict 26) f :=
  ⟨literal26.label, literal26.sound (by decide)⟩


private def literal27 : Literal 27 where
  rows := #v[#v[155,2,53,110],
    #v[163,4,51,117],
    #v[145,6,49,147],
    #v[158,8,47,126],
    #v[157,10,45,140],
    #v[143,12,43,132],
    #v[146,14,41,101],
    #v[135,16,39,97],
    #v[151,18,37,98],
    #v[156,20,35,108],
    #v[148,22,33,123],
    #v[152,24,31,153],
    #v[82,26,29,120],
    #v[144,28,27,104],
    #v[142,30,25,93],
    #v[102,32,23,106],
    #v[96,34,21,131],
    #v[160,36,19,159],
    #v[137,38,17,122],
    #v[109,40,15,118],
    #v[149,42,13,128],
    #v[161,44,11,103],
    #v[111,46,9,113],
    #v[154,48,7,141],
    #v[114,50,5,105],
    #v[127,52,3,124],
    #v[125,54,1,139]]
  vertexInverse := #v[0,107,2,103,6,99,10,95,14,91,18,87,22,83,26,79,30,75,34,71,38,67,42,63,46,59,50,55,54,51,58,47,62,43,66,39,70,35,74,31,78,27,82,23,86,19,90,15,94,11,98,7,102,3,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49,0,0,0,0,0,0,0,0,0,0,60,0,0,65,32,36,0,0,28,61,88,56,100,64,0,40,77,4,89,0,92,97,0,0,8,80,0,52,0,76,44,104,105,16,101,84,0,0,68,24,0,0,29,0,73,0,108,20,96,57,21,53,9,25,12,41,81,0,33,45,48,93,1,37,17,13,72,69,85,0,5]
  edgeInverse := #v[(0,0),(13,3),(0,1),(12,3),(1,1),(14,3),(2,1),(11,3),(3,1),(15,3),(4,1),(10,3),(5,1),(16,3),(6,1),(9,3),(7,1),(17,3),(8,1),(8,3),(9,1),(18,3),(10,1),(7,3),(11,1),(19,3),(12,1),(6,3),(13,1),(20,3),(14,1),(5,3),(15,1),(21,3),(16,1),(4,3),(17,1),(22,3),(18,1),(3,3),(19,1),(23,3),(20,1),(2,3),(21,1),(24,3),(22,1),(1,3),(23,1),(25,3),(24,1),(0,3),(25,1),(26,3),(26,1),(24,4),(12,2),(0,5),(7,5),(21,4),(6,5),(8,5),(16,2),(14,4),(24,2),(22,2),(1,5),(22,4),(14,5),(19,2),(15,2),(26,2),(25,4),(9,5),(15,4),(25,2),(13,4),(13,5),(19,4),(3,5),(8,4),(7,4),(12,0),(15,5),(18,4),(26,4),(20,4),(6,4),(9,4),(5,5),(10,5),(12,5),(21,5),(23,4),(12,4),(4,5),(16,0),(16,4),(2,5),(18,2),(24,5),(10,4),(15,0),(19,5),(22,5),(18,5),(23,2),(20,2),(0,4),(19,0),(16,5),(22,0),(14,2),(1,4),(24,0),(20,5),(13,2),(21,2),(3,4),(7,2),(5,4),(25,5),(11,5),(17,4),(17,2),(26,0),(10,2),(25,0),(11,2),(11,4),(4,4),(5,2),(6,2),(8,2),(23,5),(7,0),(9,2),(18,0),(26,5),(2,2),(17,5),(2,4),(14,0),(5,0),(13,0),(2,0),(6,0),(4,2),(10,0),(20,0),(3,2),(8,0),(11,0),(0,2),(23,0),(0,0),(9,0),(4,0),(3,0),(1,2),(17,0),(21,0),(0,0),(1,0)]

private theorem small27 : ∃ f, ExactLabel (Fin 27) (2*27) (Literal.strict 27) f :=
  ⟨literal27.label, literal27.sound (by decide)⟩


private def literal28 : Literal 28 where
  rows := #v[#v[168,2,55,151],
    #v[167,4,53,117],
    #v[165,6,51,127],
    #v[164,8,49,110],
    #v[162,10,47,107],
    #v[154,12,45,138],
    #v[153,14,43,100],
    #v[147,16,41,115],
    #v[150,18,39,97],
    #v[158,20,37,132],
    #v[157,22,35,149],
    #v[87,24,33,102],
    #v[155,26,31,93],
    #v[103,28,29,135],
    #v[89,30,27,146],
    #v[122,32,25,109],
    #v[145,34,23,105],
    #v[144,36,21,104],
    #v[143,38,19,156],
    #v[141,40,17,121],
    #v[140,42,15,166],
    #v[136,44,13,159],
    #v[134,46,11,111],
    #v[133,48,9,139],
    #v[160,50,7,130],
    #v[161,52,5,125],
    #v[148,54,3,120],
    #v[128,56,1,126]]
  vertexInverse := #v[0,111,2,107,6,103,10,99,14,95,18,91,22,87,26,83,30,79,34,75,38,71,42,67,46,63,50,59,54,55,58,51,62,47,66,43,70,39,74,35,78,31,82,27,86,23,90,19,94,15,98,11,102,7,106,3,110,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,45,0,57,0,0,0,52,0,0,0,36,0,0,28,0,48,53,72,68,0,20,0,64,16,92,0,0,0,32,0,8,0,0,108,80,61,0,0,104,112,12,109,0,100,0,40,93,89,56,85,0,24,96,81,77,0,73,69,65,60,29,105,44,33,4,0,25,21,49,76,41,37,88,97,101,17,0,13,9,84,5,1,0]
  edgeInverse := #v[(0,0),(13,3),(0,1),(14,3),(1,1),(12,3),(2,1),(15,3),(3,1),(11,3),(4,1),(16,3),(5,1),(10,3),(6,1),(17,3),(7,1),(9,3),(8,1),(18,3),(9,1),(8,3),(10,1),(19,3),(11,1),(7,3),(12,1),(20,3),(13,1),(6,3),(14,1),(21,3),(15,1),(5,3),(16,1),(22,3),(17,1),(4,3),(18,1),(23,3),(19,1),(3,3),(20,1),(24,3),(21,1),(2,3),(22,1),(25,3),(23,1),(1,3),(24,1),(26,3),(25,1),(0,3),(26,1),(27,3),(27,1),(6,5),(8,5),(14,2),(4,5),(3,5),(12,5),(11,2),(1,5),(22,4),(26,4),(12,4),(17,4),(11,5),(27,4),(16,4),(27,2),(25,4),(7,5),(13,2),(2,5),(15,4),(11,4),(8,4),(24,4),(19,4),(16,5),(17,5),(15,5),(23,2),(6,4),(11,0),(22,2),(14,0),(15,2),(23,4),(21,2),(5,5),(26,2),(9,5),(0,5),(4,4),(20,2),(7,4),(22,5),(19,2),(3,4),(13,0),(19,5),(18,2),(13,5),(13,4),(17,2),(25,2),(24,2),(16,2),(9,4),(1,4),(10,5),(21,4),(14,4),(26,5),(18,4),(14,5),(25,5),(2,4),(15,0),(24,5),(20,4),(27,5),(5,4),(10,4),(27,0),(12,2),(23,5),(7,2),(8,2),(23,0),(22,0),(10,2),(21,0),(18,5),(9,2),(6,2),(20,0),(19,0),(5,2),(18,0),(17,0),(16,0),(21,5),(7,0),(26,0),(0,4),(8,0),(20,5),(4,2),(6,0),(5,0),(12,0),(3,2),(10,0),(9,0),(2,2),(24,0),(25,0),(4,0),(1,2),(3,0),(2,0),(0,2),(1,0),(0,0),(0,0)]

private theorem small28 : ∃ f, ExactLabel (Fin 28) (2*28) (Literal.strict 28) f :=
  ⟨literal28.label, literal28.sound (by decide)⟩


private def literal29 : Literal 29 where
  rows := #v[#v[135,2,57,145],
    #v[127,4,55,134],
    #v[170,6,53,126],
    #v[173,8,51,152],
    #v[169,10,49,115],
    #v[167,12,47,109],
    #v[91,14,45,123],
    #v[132,16,43,110],
    #v[163,18,41,117],
    #v[161,20,39,128],
    #v[160,22,37,106],
    #v[158,24,35,98],
    #v[157,26,33,148],
    #v[156,28,31,103],
    #v[154,30,29,89],
    #v[153,32,27,97],
    #v[151,34,25,120],
    #v[150,36,23,104],
    #v[149,38,21,121],
    #v[147,40,19,125],
    #v[146,42,17,113],
    #v[142,44,15,108],
    #v[172,46,13,165],
    #v[166,48,11,140],
    #v[175,50,9,111],
    #v[162,52,7,155],
    #v[136,54,5,144],
    #v[168,56,3,143],
    #v[171,58,1,138]]
  vertexInverse := #v[0,115,2,111,6,107,10,103,14,99,18,95,22,91,26,87,30,83,34,79,38,75,42,71,46,67,50,63,54,59,58,55,62,51,66,47,70,43,74,39,78,35,82,31,86,27,90,23,94,19,98,15,102,11,106,7,110,3,114,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,25,0,0,0,0,0,64,48,0,0,0,0,56,72,0,44,0,88,24,32,100,0,84,0,20,0,36,0,0,68,76,0,28,0,80,12,5,40,0,0,0,29,0,8,1,105,0,116,0,96,0,85,112,108,4,81,77,52,73,69,65,16,61,57,104,53,49,45,0,41,37,101,33,0,92,93,21,109,17,9,113,89,13,0,97]
  edgeInverse := #v[(0,0),(14,3),(0,1),(13,3),(1,1),(15,3),(2,1),(12,3),(3,1),(16,3),(4,1),(11,3),(5,1),(17,3),(6,1),(10,3),(7,1),(18,3),(8,1),(9,3),(9,1),(19,3),(10,1),(8,3),(11,1),(20,3),(12,1),(7,3),(13,1),(21,3),(14,1),(6,3),(15,1),(22,3),(16,1),(5,3),(17,1),(23,3),(18,1),(4,3),(19,1),(24,3),(20,1),(3,3),(21,1),(25,3),(22,1),(2,3),(23,1),(26,3),(24,1),(1,3),(25,1),(27,3),(26,1),(0,3),(27,1),(28,3),(28,1),(14,4),(14,5),(24,4),(5,5),(11,5),(21,4),(15,4),(4,5),(7,5),(17,4),(10,5),(15,5),(20,4),(13,5),(2,5),(11,4),(13,4),(8,5),(6,2),(6,5),(1,5),(28,4),(17,5),(26,2),(18,4),(10,4),(19,4),(16,4),(27,4),(0,5),(9,5),(26,4),(6,0),(23,4),(21,5),(7,4),(16,5),(20,5),(5,4),(21,2),(8,4),(18,5),(3,5),(24,5),(25,4),(20,2),(4,4),(19,5),(19,2),(9,4),(6,4),(25,2),(18,2),(27,2),(28,2),(17,2),(12,5),(7,2),(16,2),(23,2),(22,4),(2,4),(15,2),(12,4),(1,2),(14,2),(24,2),(22,2),(1,0),(13,2),(23,5),(1,4),(12,2),(7,0),(0,2),(11,2),(0,0),(26,0),(28,5),(10,2),(26,5),(27,5),(9,2),(21,0),(0,4),(3,4),(8,2),(20,0),(19,0),(25,5),(18,0),(17,0),(16,0),(22,5),(15,0),(14,0),(5,2),(13,0),(12,0),(11,0),(4,2),(10,0),(9,0),(25,0),(8,0),(2,2),(3,2),(23,0),(5,0),(27,0),(4,0),(2,0),(28,0),(22,0),(3,0),(0,0),(24,0)]

private theorem small29 : ∃ f, ExactLabel (Fin 29) (2*29) (Literal.strict 29) f :=
  ⟨literal29.label, literal29.sound (by decide)⟩


private def literal30 : Literal 30 where
  rows := #v[#v[180,2,59,138],
    #v[179,4,57,137],
    #v[177,6,55,124],
    #v[176,8,53,116],
    #v[174,10,51,122],
    #v[173,12,49,134],
    #v[172,14,47,135],
    #v[170,16,45,131],
    #v[169,18,43,115],
    #v[167,20,41,107],
    #v[166,22,39,133],
    #v[165,24,37,129],
    #v[163,26,35,154],
    #v[162,28,33,123],
    #v[160,30,31,98],
    #v[159,32,29,102],
    #v[157,34,27,158],
    #v[156,36,25,127],
    #v[155,38,23,100],
    #v[153,40,21,147],
    #v[152,42,19,151],
    #v[150,44,17,118],
    #v[149,46,15,144],
    #v[148,48,13,112],
    #v[146,50,11,125],
    #v[145,52,9,113],
    #v[143,54,7,132],
    #v[140,56,5,121],
    #v[139,58,3,141],
    #v[142,60,1,136]]
  vertexInverse := #v[0,119,2,115,6,111,10,107,14,103,18,99,22,95,26,91,30,87,34,83,38,79,42,75,46,71,50,67,54,63,58,59,62,55,66,51,70,47,74,43,78,39,82,35,86,31,90,27,94,23,98,19,102,15,106,11,110,7,114,3,118,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,76,0,64,0,0,0,0,40,0,0,0,0,96,104,0,36,16,0,88,0,0,112,20,56,12,100,0,72,0,48,0,32,108,44,24,28,120,8,4,113,109,116,117,105,92,101,97,80,93,89,85,84,81,77,52,73,69,65,68,61,57,0,53,49,0,45,41,37,0,33,29,0,25,21,17,0,13,9,0,5,1,0]
  edgeInverse := #v[(0,0),(14,3),(0,1),(15,3),(1,1),(13,3),(2,1),(16,3),(3,1),(12,3),(4,1),(17,3),(5,1),(11,3),(6,1),(18,3),(7,1),(10,3),(8,1),(19,3),(9,1),(9,3),(10,1),(20,3),(11,1),(8,3),(12,1),(21,3),(13,1),(7,3),(14,1),(22,3),(15,1),(6,3),(16,1),(23,3),(17,1),(5,3),(18,1),(24,3),(19,1),(4,3),(20,1),(25,3),(21,1),(3,3),(22,1),(26,3),(23,1),(2,3),(24,1),(27,3),(25,1),(1,3),(26,1),(28,3),(27,1),(0,3),(28,1),(29,3),(29,1),(25,4),(18,4),(3,5),(23,4),(27,4),(9,5),(14,5),(14,4),(2,5),(15,4),(4,5),(8,5),(15,5),(21,4),(24,4),(29,4),(18,5),(26,4),(0,5),(1,5),(28,2),(29,2),(28,4),(27,2),(5,5),(7,5),(9,4),(6,5),(26,2),(13,5),(17,4),(11,5),(25,2),(10,5),(13,4),(24,2),(8,4),(22,4),(23,5),(23,2),(21,5),(17,5),(22,2),(25,5),(11,4),(21,2),(19,4),(3,4),(20,4),(20,2),(10,4),(4,4),(19,2),(24,5),(7,4),(27,5),(18,2),(2,4),(12,5),(17,2),(6,4),(5,4),(16,2),(16,4),(26,5),(19,5),(15,2),(12,4),(22,5),(14,2),(16,5),(20,5),(1,4),(13,2),(29,5),(0,4),(12,2),(28,5),(28,0),(27,0),(11,2),(29,0),(26,0),(10,2),(25,0),(24,0),(9,2),(23,0),(22,0),(21,0),(8,2),(20,0),(19,0),(7,2),(18,0),(17,0),(16,0),(6,2),(15,0),(14,0),(5,2),(13,0),(12,0),(4,2),(11,0),(10,0),(9,0),(3,2),(8,0),(7,0),(2,2),(6,0),(5,0),(4,0),(1,2),(3,0),(2,0),(0,2),(1,0),(0,0),(0,0)]

private theorem small30 : ∃ f, ExactLabel (Fin 30) (2*30) (Literal.strict 30) f :=
  ⟨literal30.label, literal30.sound (by decide)⟩


private def literal31 : Literal 31 where
  rows := #v[#v[187,2,61,140],
    #v[184,4,59,126],
    #v[183,6,57,143],
    #v[182,8,55,138],
    #v[181,10,53,131],
    #v[179,12,51,120],
    #v[178,14,49,121],
    #v[176,16,47,117],
    #v[175,18,45,149],
    #v[173,20,43,114],
    #v[172,22,41,133],
    #v[170,24,39,129],
    #v[169,26,37,171],
    #v[168,28,35,148],
    #v[166,30,33,115],
    #v[165,32,31,180],
    #v[163,34,29,132],
    #v[162,36,27,127],
    #v[161,38,25,153],
    #v[159,40,23,150],
    #v[158,42,21,118],
    #v[156,44,19,108],
    #v[155,46,17,112],
    #v[154,48,15,111],
    #v[152,50,13,137],
    #v[151,52,11,125],
    #v[147,54,9,134],
    #v[144,56,7,124],
    #v[142,58,5,123],
    #v[141,60,3,135],
    #v[139,62,1,136]]
  vertexInverse := #v[0,123,2,119,6,115,10,111,14,107,18,103,22,99,26,95,30,91,34,87,38,83,42,79,46,75,50,71,54,67,58,63,62,59,66,55,70,51,74,47,78,43,82,39,86,35,90,31,94,27,98,23,102,19,106,15,110,11,114,7,118,3,122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,88,0,0,96,92,0,40,60,0,32,84,0,24,28,0,116,112,104,8,72,0,48,0,20,68,44,108,120,124,100,16,121,4,117,113,12,109,0,0,105,56,36,80,101,97,76,93,89,85,0,81,77,0,73,69,65,0,61,57,0,53,49,45,52,41,37,0,33,29,0,25,21,64,17,13,9,5,0,0,1]
  edgeInverse := #v[(0,0),(15,3),(0,1),(14,3),(1,1),(16,3),(2,1),(13,3),(3,1),(17,3),(4,1),(12,3),(5,1),(18,3),(6,1),(11,3),(7,1),(19,3),(8,1),(10,3),(9,1),(20,3),(10,1),(9,3),(11,1),(21,3),(12,1),(8,3),(13,1),(22,3),(14,1),(7,3),(15,1),(23,3),(16,1),(6,3),(17,1),(24,3),(18,1),(5,3),(19,1),(25,3),(20,1),(4,3),(21,1),(26,3),(22,1),(3,3),(23,1),(27,3),(24,1),(2,3),(25,1),(28,3),(26,1),(1,3),(27,1),(29,3),(28,1),(0,3),(29,1),(30,3),(30,1),(23,4),(21,4),(28,4),(22,4),(1,5),(27,4),(5,5),(7,5),(9,5),(6,5),(25,4),(30,4),(29,4),(20,4),(30,2),(4,5),(0,5),(26,4),(29,2),(14,5),(3,5),(28,2),(14,4),(2,5),(24,4),(27,2),(21,5),(11,5),(17,4),(10,5),(26,2),(9,4),(22,5),(23,5),(20,5),(16,4),(25,2),(17,5),(7,4),(24,2),(16,5),(8,5),(11,4),(23,2),(6,4),(5,4),(22,2),(19,4),(10,4),(21,2),(13,5),(25,5),(18,4),(20,2),(27,5),(28,5),(19,2),(13,4),(4,4),(1,4),(18,2),(24,5),(26,5),(17,2),(19,5),(18,5),(16,2),(3,4),(8,4),(29,5),(15,2),(12,5),(30,5),(14,2),(2,4),(0,4),(30,0),(13,2),(29,0),(28,0),(12,2),(27,0),(12,4),(11,2),(26,0),(15,4),(15,5),(10,2),(25,0),(24,0),(9,2),(23,0),(22,0),(21,0),(8,2),(20,0),(19,0),(7,2),(18,0),(17,0),(16,0),(6,2),(15,0),(14,0),(5,2),(13,0),(12,0),(11,0),(4,2),(10,0),(9,0),(3,2),(8,0),(7,0),(2,2),(6,0),(5,0),(1,2),(4,0),(3,0),(2,0),(1,0),(0,2),(0,0),(0,0)]

private theorem small31 : ∃ f, ExactLabel (Fin 31) (2*31) (Literal.strict 31) f :=
  ⟨literal31.label, literal31.sound (by decide)⟩


theorem finite_orders (a : Nat) (ha : 1 ≤ a) (hb : a ≤ 31) :
    ∃ f, ExactLabel (Fin a) (2*a) (Literal.strict a) f := by

  by_cases h : a = 1
  · subst a; exact small1

  by_cases h : a = 2
  · subst a; exact small2

  by_cases h : a = 3
  · subst a; exact small3

  by_cases h : a = 4
  · subst a; exact small4

  by_cases h : a = 5
  · subst a; exact small5

  by_cases h : a = 6
  · subst a; exact small6

  by_cases h : a = 7
  · subst a; exact small7

  by_cases h : a = 8
  · subst a; exact small8

  by_cases h : a = 9
  · subst a; exact small9

  by_cases h : a = 10
  · subst a; exact small10

  by_cases h : a = 11
  · subst a; exact small11

  by_cases h : a = 12
  · subst a; exact small12

  by_cases h : a = 13
  · subst a; exact small13

  by_cases h : a = 14
  · subst a; exact small14

  by_cases h : a = 15
  · subst a; exact small15

  by_cases h : a = 16
  · subst a; exact small16

  by_cases h : a = 17
  · subst a; exact small17

  by_cases h : a = 18
  · subst a; exact small18

  by_cases h : a = 19
  · subst a; exact small19

  by_cases h : a = 20
  · subst a; exact small20

  by_cases h : a = 21
  · subst a; exact small21

  by_cases h : a = 22
  · subst a; exact small22

  by_cases h : a = 23
  · subst a; exact small23

  by_cases h : a = 24
  · subst a; exact small24

  by_cases h : a = 25
  · subst a; exact small25

  by_cases h : a = 26
  · subst a; exact small26

  by_cases h : a = 27
  · subst a; exact small27

  by_cases h : a = 28
  · subst a; exact small28

  by_cases h : a = 29
  · subst a; exact small29

  by_cases h : a = 30
  · subst a; exact small30

  by_cases h : a = 31
  · subst a; exact small31

  omega

#print axioms finite_orders

end Decorated


/-! ## AllOrders -/

namespace Decorated

/-- A family-level existence input. Liu, Feng, Wang and Zhang, Theorem 1.6,
supply such systems for each L ≥ 5. This declaration defines the premise. -/
def DefectThreeExistence := ∀ L : Nat, 5 ≤ L → Nonempty (Rulers L)

theorem large_index (a : Nat) (ha : 32 ≤ a) :
    ∃ L : Nat, ∃ v : Variant, 5 ≤ L ∧ a = 6*L+v.extra := by
  let L := (a-2)/6
  have hL : 5 ≤ L := by dsimp [L]; omega
  have hr : (a-2)%6 = 0 ∨ (a-2)%6 = 1 ∨ (a-2)%6 = 2 ∨
      (a-2)%6 = 3 ∨ (a-2)%6 = 4 ∨ (a-2)%6 = 5 := by omega
  rcases hr with h|h|h|h|h|h
  · exact ⟨L,.two,hL, by change a = 6*((a-2)/6)+2; omega⟩
  · exact ⟨L,.three,hL, by change a = 6*((a-2)/6)+3; omega⟩
  · exact ⟨L,.four,hL, by change a = 6*((a-2)/6)+4; omega⟩
  · exact ⟨L,.five,hL, by change a = 6*((a-2)/6)+5; omega⟩
  · exact ⟨L,.sixMore,hL, by change a = 6*((a-2)/6)+6; omega⟩
  · exact ⟨L,.seven,hL, by change a = 6*((a-2)/6)+7; omega⟩

/-- The graph has one root and four private vertices per arm, with two
triangles per arm. With a arms its edge lengths are 1 through 6a for even a.
For odd a the upper endpoint is 6a+1, and labels and differences omit 6a. -/
theorem all_arm_counts (systems : DefectThreeExistence) (a : Nat) (ha : 1 ≤ a) :
    ∃ label, ExactLabel (Fin a) (2*a) (Literal.strict a) label := by
  by_cases small : a ≤ 31
  · exact finite_orders a ha small
  obtain ⟨L,v,hL,rfl⟩ := large_index a (by omega)
  obtain ⟨R⟩ := systems L hL
  obtain ⟨f,hf⟩ := canonical_variant R (by omega) v
  have h : Literal.strict (6*L+v.extra) = v.strict := by
    unfold Literal.strict Variant.strict
    have he : (6*L+v.extra)%2 = v.extra%2 := by omega
    rw [he]
  exact ⟨f,h ▸ hf⟩

/-- Triangle-count statement on the fixed graph with n/2 arms. -/
theorem all_even_orders (systems : DefectThreeExistence) (n : Nat)
    (hn : 2 ≤ n) (heven : n % 2 = 0) :
    ∃ label, ExactLabel (Fin (n/2)) n (n % 4 == 2) label := by
  obtain ⟨f,hf⟩ := all_arm_counts systems (n/2) (by omega)
  have h1 : 2*(n/2) = n := by omega
  have h2 : Literal.strict (n/2) = (n % 4 == 2) := by
    unfold Literal.strict
    by_cases h : n%4 = 2
    · have hh : n/2%2 = 1 := by omega
      simp [h,hh]
    · have hh : n/2%2 = 0 := by omega
      replace h : n%4 = 0 := by omega
      simp [h,hh]
  exact ⟨f, by rwa [h1,h2] at hf⟩

theorem ExactLabel.loop_free {α : Type} {f : Vertex α → Int}
    (h : ExactLabel α n b f) (e : Edge α) : (endpoints e).1 ≠ (endpoints e).2 := by
  intro he
  have hp := (h.edgeRange e).1
  unfold difference distance at hp
  rw [he] at hp
  simp at hp

theorem ExactLabel.unordered_edge_unique {α : Type} {f : Vertex α → Int}
    (h : ExactLabel α n b f) (e d : Edge α)
    (he : endpoints e = endpoints d ∨ endpoints e = (endpoints d).swap) : e = d := by
  apply h.edgeInjective
  unfold difference
  rcases he with he|he
  · rw [he]
  · rw [he]
    simp only [Prod.fst_swap, Prod.snd_swap, distance]
    split <;> split <;> omega

#print axioms all_even_orders
#print axioms ExactLabel.unordered_edge_unique

end Decorated
