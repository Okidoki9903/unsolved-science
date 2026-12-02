import Std

namespace ThreeArm

/-- The pair records the pair number and whether the row is second in the pair. -/
abbrev Index := Nat × Bool

def next : Index → Index
  | (u, false) => (u, true)
  | (u, true) => (u+1, false)

def offset (phase : Int) : Index → Int
  | (u, false) => 12*(u : Int)+phase
  | (u, true) => 12*(u : Int)+phase+3

/-- Successive shared labels of the donated chain, before any hook reflection. -/
def joint (positive : Bool) (base gap phase : Int) : Index → Int
  | (u, false) => if positive then base-6*(u : Int) else base+6*(u : Int)
  | (u, true) => if positive then base+18*(u : Int)+gap+2*phase
                 else base-18*(u : Int)-gap-2*phase

def tip (positive : Bool) (base width gap phase : Int) : Index → Int
  | (u, odd) => if positive then base+width+phase+6*(u : Int)-(if odd then 3 else 0)
                else base+width-gap-phase-6*(u : Int)+(if odd then 3 else 0)

def dist (x y : Int) : Int := if x ≤ y then y-x else x-y

theorem distinct_donor_rows (phase : Int) (i j : Index)
    (h : offset phase i = offset phase j) : i = j := by
  obtain ⟨u, p⟩ := i
  obtain ⟨v, q⟩ := j
  cases p <;> cases q <;> simp_all [offset] <;> omega

theorem distinct_joints (positive : Bool) (base gap phase : Int)
    (hg : 0 < gap) (hp : 0 ≤ phase) (i j : Index)
    (h : joint positive base gap phase i = joint positive base gap phase j) : i = j := by
  obtain ⟨u, p⟩ := i
  obtain ⟨v, q⟩ := j
  cases positive <;> cases p <;> cases q <;> simp_all [joint] <;> omega

theorem distinct_tips (positive : Bool) (base width gap phase : Int) (i j : Index)
    (h : tip positive base width gap phase i = tip positive base width gap phase j) : i = j := by
  obtain ⟨u, p⟩ := i
  obtain ⟨v, q⟩ := j
  cases positive <;> cases p <;> cases q <;> simp_all [tip] <;> omega

theorem tips_share_residue (positive : Bool) (base width gap phase : Int) (i : Index) :
    tip positive base width gap phase i % 3 = tip positive base width gap phase (0,false) % 3 := by
  obtain ⟨u, p⟩ := i
  cases positive <;> cases p <;> simp [tip] <;> omega

/-- The unordered three lengths of the donor row are g, W and W-g. The last two
are indexed here by the smaller and larger joint of the short edge. -/
theorem donated_edge_lengths (positive : Bool) (base width gap phase : Int)
    (hg : 0 < gap) (hp : 0 ≤ phase) (i : Index)
    (hw : gap+offset phase i ≤ width) :
    let x := joint positive base gap phase i
    let y := joint positive base gap phase (next i)
    let z := tip positive base width gap phase i
    let d := offset phase i
    dist x y = gap+2*d ∧ dist (min x y) z = width+d ∧
        dist (max x y) z = width-gap-d := by
  obtain ⟨u,p⟩ := i
  cases positive <;> cases p <;>
    simp only [next, joint, tip, offset, dist, Int.natCast_succ,
      Bool.false_eq_true, ite_false, ite_true] at * <;>
    simp only [Int.min_def, Int.max_def] <;> (repeat' split) <;> omega

/-- Reflecting a hooked labeling moves a hole at 1 to top-1 and preserves
all edge differences. -/
theorem reflect_hook (top x y : Int) (hx : x ≠ 1) :
    dist (top-x) (top-y) = dist x y ∧ top-x ≠ top-1 := by
  unfold dist
  split <;> split <;> omega

/-- A mark in the upper interval has physical label u+C. The two expressions
below are the normalized coordinates of the new near and far vertices. -/
def near (up : Bool) (u g d : Int) : Int :=
  if up then u+g+2*d else u-g-2*d

def far (up upper : Bool) (u g d : Int) : Int :=
  if up then (if upper then u+g+d else u+d)
  else (if upper then u-d else u-g-d)

def physical (upper : Bool) (c u : Int) : Int := if upper then u+c else u

/-- Attaching a row to either interval preserves its bank lengths, even when
many rows have the same old vertex. The near mark is in the same interval. -/
theorem graft_edge_lengths (up upper : Bool) (u c g d : Int)
    (hg : 0 < g) (hd : 0 ≤ d) (hc : g+d ≤ c) :
    let x := physical upper c u
    let y := physical upper c (near up u g d)
    let z := physical (!upper) c (far up upper u g d)
    dist x y = g+2*d ∧
      ((dist x z = c+d ∧ dist y z = c-g-d) ∨
       (dist y z = c+d ∧ dist x z = c-g-d)) := by
  cases up <;> cases upper <;>
    simp only [physical, near, far, dist, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_true, ite_false] <;> (repeat' split) <;> omega

/-- Choosing the sign toward the middle keeps both normalized marks in the
same interval. This estimate is independent of depth in the attached cactus. -/
theorem inward_graft (upper : Bool) (u mid radius g d : Int)
    (hg : 0 < g) (hd : 0 ≤ d) (hr : g+2*d ≤ radius)
    (hu : mid-radius ≤ u ∧ u ≤ mid+radius) :
    let up := decide (u ≤ mid)
    mid-radius ≤ near up u g d ∧ near up u g d ≤ mid+radius ∧
    mid-radius ≤ far up upper u g d ∧ far up upper u g d ≤ mid+radius := by
  by_cases h : u ≤ mid <;> cases upper <;> simp [h, near, far] <;> omega

/-- A previously occupied coordinate excludes at most one possible distance
in either stream. Each row can therefore be placed by finite exclusion. -/
theorem graft_injective (up upper : Bool) (u g d e : Int)
    (eqv : near up u g d = near up u g e ∨ far up upper u g d = far up upper u g e) :
    d = e := by
  cases up <;> cases upper <;> simp_all [near, far] <;> omega

end ThreeArm
