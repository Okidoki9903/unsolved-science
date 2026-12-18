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

/-- Integer left inverses recover the distance that could cause a collision.
On coordinates off the correct parity the candidate can simply be discarded. -/
def undoNear (up : Bool) (u g x : Int) : Int :=
  if up then (x-u-g)/2 else (u-g-x)/2

def undoFar (up upper : Bool) (u g x : Int) : Int :=
  if up then (if upper then x-u-g else x-u)
  else (if upper then u-x else u-g-x)

private theorem undo_near (up : Bool) (u g d : Int) :
    undoNear up u g (near up u g d) = d := by
  cases up <;> simp [undoNear, near] <;> omega

private theorem undo_far (up upper : Bool) (u g d : Int) :
    undoFar up upper u g (far up upper u g d) = d := by
  cases up <;> cases upper <;> simp [undoFar, far] <;> omega

/-- One residue class of the permitted distances, with spacing six. -/
def choices (start : Int) (count : Nat) : List Int :=
  (List.range count).map (fun (t : Nat) => start+6*(t : Int))

private theorem choices_nodup (start : Int) (count : Nat) : (choices start count).Nodup := by
  unfold choices List.Nodup
  apply List.Pairwise.map _ _ List.nodup_range
  intro a b hab heq
  apply hab
  omega

/-- A constructive placement exists for any lists of forbidden coordinates.
The near list is the low-label list when the anchor is low and the upper-label
list when the anchor is high. The far list supplies the other exclusions. -/
theorem fresh_distance (up upper : Bool) (u g start : Int) (count : Nat)
    (used bannedNear bannedFar : List Int)
    (budget : used.length+bannedNear.length+bannedFar.length < count) :
    ∃ d ∈ choices start count, d ∉ used ∧ near up u g d ∉ bannedNear ∧
      far up upper u g d ∉ bannedFar := by
  let blocked := used ++ bannedNear.map (undoNear up u g) ++
                         bannedFar.map (undoFar up upper u g)
  have outside : ∃ d ∈ choices start count, d ∉ blocked := by
    apply Classical.byContradiction
    intro none
    have sub : choices start count ⊆ blocked := by
      intro d hd
      apply Classical.byContradiction
      intro h
      exact none ⟨d,hd,h⟩
    have bound := (choices_nodup start count).length_le_of_subset sub
    simp [choices,blocked] at bound
    omega
  obtain ⟨d,hd,hclean⟩ := outside
  refine ⟨d,hd,?_,?_,?_⟩
  · intro h
    exact hclean (by simp [blocked,h])
  · intro h
    have h' := List.mem_map_of_mem (f := undoNear up u g) h
    rw [undo_near] at h'
    exact hclean (by simp [blocked,h'])
  · intro h
    have h' := List.mem_map_of_mem (f := undoFar up upper u g) h
    rw [undo_far] at h'
    exact hclean (by simp [blocked,h'])

/-- At step i of the two-root construction there are i used distances, at
most three exclusions per low mark, one per upper mark and two unit-row
reserves. This is sufficient at every step before all K blocks are placed. -/
theorem two_root_choice (up upper : Bool) (u g start : Int) (i k : Nat)
    (hi : i < k) (used nearBlocks farBlocks : List Int)
    (hu : used.length ≤ i)
    (hb : nearBlocks.length+farBlocks.length ≤ 3*(i+2)+i+2) :
    ∃ d ∈ choices start (5*(k+2)), d ∉ used ∧ near up u g d ∉ nearBlocks ∧
      far up upper u g d ∉ farBlocks := by
  apply fresh_distance
  omega

/-- The surviving choice is an actual even tail distance in the required
residue class, within the bank's uniform bound for K rooted blocks. -/
theorem eligible_two_root_row (up upper : Bool) (u g start : Int) (i k : Nat)
    (hs : start = 2 ∨ start = 4 ∨ start = 6) (hi : i < k)
    (used nearBlocks farBlocks : List Int) (hu : used.length ≤ i)
    (hb : nearBlocks.length+farBlocks.length ≤ 3*(i+2)+i+2) :
    ∃ d : Int, 2 ≤ d ∧ d ≤ 30*((k : Int)+2) ∧ d%2 = 0 ∧ d%3 = start%3 ∧
      d ∉ used ∧ near up u g d ∉ nearBlocks ∧ far up upper u g d ∉ farBlocks := by
  obtain ⟨d,hd,unused,hn,hf⟩ :=
    two_root_choice up upper u g start i k hi used nearBlocks farBlocks hu hb
  obtain ⟨j,hj,hkey⟩ := List.mem_map.mp hd
  have hjlt := List.mem_range.mp hj
  refine ⟨d,?_,?_,?_,?_,unused,hn,hf⟩ <;> omega

/-- Normalized coordinates of the new marks, in order of their physical intervals. -/
def lowMark (up upper : Bool) (u g d : Int) : Int :=
  if upper then far up upper u g d else near up u g d

def highMark (up upper : Bool) (u g d : Int) : Int :=
  if upper then near up u g d else far up upper u g d

/-- Each old low mark rules out its two neighbours as well as itself.
The reserved low coordinates and the old upper marks exclude exact matches. -/
def legal (up upper : Bool) (u g start : Int) (a : Nat)
    (used low high reserves : List Int) : List Int :=
  (choices start a).filter fun d =>
    let x := lowMark up upper u g d
    decide (d ∉ used ∧ (¬ ∃ v ∈ low, v-1 ≤ x ∧ x ≤ v+1) ∧
      highMark up upper u g d ∉ high ∧ x ∉ reserves)

/-- Along the menu, low marks advance by six or twelve, with either sign.
Rounding recovers the unique possible distance from any of the three
integers excluded by a low mark. -/
private def lowKey (up upper : Bool) (u g start v : Int) : Int :=
  let z := lowMark up upper u g start
  let delta := if up then v-z else z-v
  start+6*((delta+1)/(if upper then 6 else 12))

private theorem lowKey_of_close (up upper : Bool) (u g start v d : Int) (a : Nat)
    (hd : d ∈ choices start a) (hl : v-1 ≤ lowMark up upper u g d)
    (hr : lowMark up upper u g d ≤ v+1) :
    lowKey up upper u g start v = d := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
  cases up <;> cases upper <;> simp [lowKey, lowMark, near, far] at * <;> omega

private def highKey (up upper : Bool) (u g v : Int) : Int :=
  if upper then undoNear up u g v else undoFar up upper u g v

private theorem highKey_of_mark (up upper : Bool) (u g d : Int) :
    highKey up upper u g (highMark up upper u g d) = d := by
  cases upper <;> simp [highKey, highMark, undo_near, undo_far]

/-- Every prohibited menu entry is accounted for by one entry in the four
input lists. The lists may contain duplicates or overlapping exclusions. -/
theorem legal_length (up upper : Bool) (u g start : Int) (a : Nat)
    (used low high reserves : List Int) :
    a ≤ (legal up upper u g start a used low high reserves).length +
      used.length + low.length + high.length + reserves.length := by
  let menu := legal up upper u g start a used low high reserves
  let lk := lowKey up upper u g start
  let hk := highKey up upper u g
  have cover : choices start a ⊆
      menu ++ (used ++ (low.map lk ++ (high.map hk ++ reserves.map lk))) := by
    intro d hd
    simp only [List.mem_append]
    by_cases hu : d ∈ used
    · exact Or.inr (Or.inl hu)
    by_cases hl : ∃ v ∈ low, v-1 ≤ lowMark up upper u g d ∧ lowMark up upper u g d ≤ v+1
    · obtain ⟨v, hv, hleft, hright⟩ := hl
      exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr
        ⟨v, hv, lowKey_of_close up upper u g start v d a hd hleft hright⟩)))
    by_cases hh : highMark up upper u g d ∈ high
    · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_map.mpr
        ⟨_, hh, highKey_of_mark up upper u g d⟩))))
    by_cases hr : lowMark up upper u g d ∈ reserves
    · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map.mpr
        ⟨_, hr, lowKey_of_close up upper u g start _ d a hd (by omega) (by omega)⟩))))
    exact Or.inl (List.mem_filter.mpr ⟨hd, decide_eq_true ⟨hu, hl, hh, hr⟩⟩)
  have h := (choices_nodup start a).length_le_of_subset cover
  simp only [choices, List.length_map, List.length_range, List.length_append] at h
  simpa only [menu, Nat.add_assoc] using h

/-- At step i with s interior roots, at least A - (3i+s+4) distances survive. -/
theorem mixed_menu_length (up upper : Bool) (u g start : Int) (a i s : Nat)
    (used low high reserves : List Int) (hu : used.length ≤ i)
    (hl : low.length ≤ i+s+2) (hh : high.length ≤ i) (hr : reserves.length ≤ 2) :
    a-(3*i+s+4) ≤ (legal up upper u g start a used low high reserves).length := by
  have := legal_length up upper u g start a used low high reserves
  omega

/-- The stated bridge length gives a nonempty menu at every step i < k. -/
theorem mixed_menu_exists (up upper : Bool) (u g start : Int) (m i k s : Nat)
    (hm : 72*(k+2)+24*s ≤ m) (hi : i < k)
    (used low high reserves : List Int) (hu : used.length ≤ i)
    (hl : low.length ≤ i+s+2) (hh : high.length ≤ i) (hr : reserves.length ≤ 2) :
    ∃ d, d ∈ legal up upper u g start ((m-38)/24) used low high reserves := by
  have h := mixed_menu_length up upper u g start ((m-38)/24) i s used low high reserves hu hl hh hr
  apply List.exists_mem_of_ne_nil
  intro he
  rw [he, List.length_nil] at h
  omega

end ThreeArm
