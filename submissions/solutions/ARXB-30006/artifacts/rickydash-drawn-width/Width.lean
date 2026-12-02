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

/-- Count internal clades with between k+1 and 2k leaves, inclusive. -/
def bandCount (k : Nat) : Tree → Nat
  | .tip => 0
  | .fork a b => bandCount k a + bandCount k b +
      (if k < leaves (.fork a b) ∧ leaves (.fork a b) ≤ 2*k then 1 else 0)

theorem band_empty (k : Nat) (t : Tree) (ht : leaves t ≤ k) :
    bandCount k t = 0 := by
  induction t with
  | tip => rfl
  | fork a b ia ib =>
    simp only [leaves] at ht
    have ha : leaves a ≤ k := by omega
    have hb : leaves b ≤ k := by omega
    simp [bandCount, leaves, ia ha, ib hb, Nat.not_lt_of_ge ht]

/-- Within a block of at most 2k leaves, the counted clades lie along one path. -/
theorem band_count_le_height (k : Nat) (t : Tree) (ht : leaves t ≤ 2*k) :
    bandCount k t ≤ height t := by
  induction t with
  | tip => simp [bandCount, height]
  | fork a b ia ib =>
    simp only [leaves] at ht
    have ha := ia (show leaves a ≤ 2*k by omega)
    have hb := ib (show leaves b ≤ 2*k by omega)
    have ma := Nat.le_max_left (height a) (height b)
    have mb := Nat.le_max_right (height a) (height b)
    simp only [bandCount, height, leaves]
    by_cases small : leaves a ≤ k
    · rw [band_empty k a small]
      by_cases rootLarge : k < leaves a + leaves b <;> simp [rootLarge, ht] <;> omega
    · have smallB : leaves b ≤ k := by omega
      rw [band_empty k b smallB]
      by_cases rootLarge : k < leaves a + leaves b <;> simp [rootLarge, ht] <;> omega


/-- Add one leaf by subdividing an edge (including the edge above the root). -/
inductive AddLeaf : Tree → Tree → Prop where
  | besideLeft (t : Tree) : AddLeaf t (.fork .tip t)
  | besideRight (t : Tree) : AddLeaf t (.fork t .tip)
  | inLeft {a a' : Tree} (b : Tree) (p : AddLeaf a a') :
      AddLeaf (.fork a b) (.fork a' b)
  | inRight {b b' : Tree} (a : Tree) (p : AddLeaf b b') :
      AddLeaf (.fork a b) (.fork a b')

private theorem above_mono (h : Nat) {a b : Nat} (hab : a ≤ b) :
    above h a ≤ above h b := by
  unfold above
  split <;> split <;> omega

private theorem fork_mono (h : Nat) {a a' b b' : Tree}
    (ha : height a ≤ height a') (hb : height b ≤ height b')
    (ta : tall h a ≤ tall h a') (tb : tall h b ≤ tall h b') :
    height (.fork a b) ≤ height (.fork a' b') ∧
    tall h (.fork a b) ≤ tall h (.fork a' b') := by
  have hg : height (.fork a b) ≤ height (.fork a' b') := by
    simp only [height]
    omega
  have mark := above_mono h hg
  exact ⟨hg, Nat.add_le_add (Nat.add_le_add ta tb) mark⟩

theorem addLeaf_height_tall (h : Nat) {t u : Tree} (p : AddLeaf t u) :
    height t ≤ height u ∧ tall h t ≤ tall h u := by
  induction p with
  | besideLeft t =>
      simp only [height, tall]
      constructor <;> omega
  | besideRight t =>
      simp only [height, tall]
      constructor <;> omega
  | inLeft b _ ih => exact fork_mono h ih.1 (Nat.le_refl _) ih.2 (Nat.le_refl _)
  | inRight a _ ih => exact fork_mono h (Nat.le_refl _) ih.1 (Nat.le_refl _) ih.2

/-- Under the sampling-consistent insertion coupling the entire profile grows. -/
theorem addLeaf_width (h : Nat) {t u : Tree} (p : AddLeaf t u) :
    width h t ≤ width h u := by
  have both := addLeaf_height_tall h p
  rw [width_identity, width_identity]
  exact Nat.add_le_add both.2 (above_mono h both.1)


/-- Sum of descendant leaf counts over the internal clades. -/
def internalMass : Tree → Nat
  | .tip => 0
  | .fork a b => internalMass a + internalMass b + leaves (.fork a b)

def largeCount (k : Nat) : Tree → Nat
  | .tip => 0
  | .fork a b => largeCount k a + largeCount k b +
      (if k < leaves (.fork a b) then 1 else 0)

theorem large_count_mass (k : Nat) (t : Tree) :
    k * largeCount k t ≤ internalMass t := by
  induction t with
  | tip => simp [largeCount, internalMass]
  | fork a b ia ib =>
      simp only [largeCount, internalMass, Nat.mul_add]
      split <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega

theorem internal_mass_le (t : Tree) : internalMass t ≤ leaves t * height t := by
  induction t with
  | tip => simp [internalMass, height, leaves]
  | fork a b ia ib =>
      have ma := Nat.mul_le_mul_left (leaves a) (Nat.le_max_left (height a) (height b))
      have mb := Nat.mul_le_mul_left (leaves b) (Nat.le_max_right (height a) (height b))
      simp only [internalMass, height, leaves, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega

/-- A block with j leaves and height d contains at most jd/k clades larger than k. -/
theorem count_large_clades (k : Nat) (t : Tree) :
    k * largeCount k t ≤ leaves t * height t :=
  Nat.le_trans (large_count_mass k t) (internal_mass_le t)

/-- An exposed binary skeleton with a label on every boundary block. -/
inductive CutTree where
  | block (label : Nat)
  | fork (left right : CutTree)

def cutHeight (x : Nat → Nat) : CutTree → Nat
  | .block i => x i
  | .fork a b => max (cutHeight x a) (cutHeight x b) + 1

/-- Choose a boundary block on a longest completed path, breaking ties to the left. -/
def highestBlock (x : Nat → Nat) : CutTree → Nat
  | .block i => i
  | .fork a b => if cutHeight x b ≤ cutHeight x a then highestBlock x a else highestBlock x b

theorem preserve_highest (t : CutTree) (x y : Nat → Nat)
    (keep : x (highestBlock x t) ≤ y (highestBlock x t)) :
    cutHeight x t ≤ cutHeight y t := by
  induction t with
  | block i => exact keep
  | fork a b ia ib =>
    by_cases left : cutHeight x b ≤ cutHeight x a
    · simp [highestBlock, left] at keep
      have child := ia keep
      simp only [cutHeight]
      omega
    · simp [highestBlock, left] at keep
      have child := ib keep
      simp only [cutHeight]
      omega

/-- Every single-block replacement that destroys tallness must hit the same witness. -/
theorem downward_pivot_is_highest (t : CutTree) (x : Nat → Nat) (i newHeight h : Nat)
    (tallBefore : h < cutHeight x t)
    (shortAfter : cutHeight (fun j => if j = i then newHeight else x j) t ≤ h) :
    highestBlock x t = i := by
  by_cases hit : highestBlock x t = i
  · exact hit
  · have keep : x (highestBlock x t) ≤
        (fun j => if j = i then newHeight else x j) (highestBlock x t) := by simp [hit]
    have monotone := preserve_highest t x (fun j => if j = i then newHeight else x j) keep
    omega

end DrawnWidth
