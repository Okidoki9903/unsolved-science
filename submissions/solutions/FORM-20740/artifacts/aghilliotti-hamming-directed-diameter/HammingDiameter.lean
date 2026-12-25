import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace HammingDiameter

open Function Finset

abbrev Vertex (m n : ℕ) := Fin m → Fin n

/-- One graph edge on the prescribed axis of the Cartesian product. -/
def Axis {m n : ℕ} (i : Fin m) (x y : Vertex m n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def Edge {m n : ℕ} (x y : Vertex m n) : Prop := ∃ i, Axis i x y

lemma axis_symm {m n : ℕ} {i : Fin m} {x y : Vertex m n} (h : Axis i x y) : Axis i y x :=
  ⟨h.1.symm, fun j hj => (h.2 j hj).symm⟩

/-- A directed edge relation selects exactly one orientation of each graph edge. -/
def Orientation {m n : ℕ} (R : Vertex m n → Vertex m n → Prop) : Prop :=
  (∀ x y, R x y → Edge x y) ∧ (∀ x y, Edge x y → (R x y ∨ R y x)) ∧
    (∀ x y, R x y → ¬ R y x)

variable {m n : ℕ} {R : Vertex m n → Vertex m n → Prop}

noncomputable def next (R : Vertex m n → Vertex m n → Prop)
    (i : Fin m) (S : Finset (Vertex m n)) : Finset (Vertex m n) := by
  classical
  exact univ.filter fun y => ∃ x ∈ S, Axis i x y ∧ R x y

lemma mem_next {i : Fin m} {S : Finset (Vertex m n)} {y : Vertex m n} :
    y ∈ next R i S ↔ ∃ x ∈ S, Axis i x y ∧ R x y := by
  classical
  simp [next]

/-- The points lost at a step occupy different axis fibres. Replacing the
lost point's axis coordinate by each alphabet letter gives an injection. -/
theorem lost_bound (hR : Orientation R) (i : Fin m) (S : Finset (Vertex m n)) :
    n * (S \ next R i S).card ≤ Fintype.card (Vertex m n) := by
  classical
  let L := S \ next R i S
  let f : (↑L : Type) × Fin n → Vertex m n := fun p => update p.1.val i p.2
  have hf : Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ heq
    have hab : a = b := by simpa [f] using congrFun heq i
    have hxy : ∀ j, j ≠ i → x.val j = y.val j := by
      intro j hj
      simpa [f, hj] using congrFun heq j
    have hxi : x.val i = y.val i := by
      by_contra hneq
      have hA : Axis i x.val y.val := ⟨hneq, hxy⟩
      rcases hR.2.1 _ _ ⟨i, hA⟩ with h | h
      · have hmem : y.val ∈ next R i S := mem_next.mpr ⟨x.val, (mem_sdiff.mp x.property).1, hA, h⟩
        exact (mem_sdiff.mp y.property).2 hmem
      · have hmem : x.val ∈ next R i S := mem_next.mpr ⟨y.val, (mem_sdiff.mp y.property).1, axis_symm hA, h⟩
        exact (mem_sdiff.mp x.property).2 hmem
    have hv : x = y := Subtype.ext (funext fun j => by
      by_cases h : j = i
      · simpa [h] using hxi
      · exact hxy j h)
    exact Prod.ext hv hab
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm] at hc
  exact hc

private lemma next_weight (hR : Orientation R) (i : Fin m) (S : Finset (Vertex m n)) :
    n * S.card ≤ n * (next R i S).card + Fintype.card (Vertex m n) := by
  classical
  have h₁ := lost_bound hR i S
  have h₂ : (S ∩ next R i S).card ≤ (next R i S).card := card_le_card inter_subset_right
  have hs : (S \ next R i S).card + (S ∩ next R i S).card = S.card :=
    card_sdiff_add_card_inter _ _
  rw [← hs, Nat.mul_add]
  exact (Nat.add_le_add h₁ (Nat.mul_le_mul_left n h₂)).trans (le_of_eq (Nat.add_comm ..))

/-- Walks using a given sequence of axes. The `cons` step is at the start. -/
inductive AxisWalk (R : Vertex m n → Vertex m n → Prop) :
    List (Fin m) → Vertex m n → Vertex m n → Prop
  | nil (x) : AxisWalk R [] x x
  | cons {i axes x y z} : Axis i x y → R x y → AxisWalk R axes y z → AxisWalk R (i :: axes) x z

noncomputable def reach (R : Vertex m n → Vertex m n → Prop) :
    List (Fin m) → Finset (Vertex m n)
  | [] => univ
  | i :: axes => next (fun x y => R y x) i (reach R axes)

lemma mem_reach {axes : List (Fin m)} {x : Vertex m n} :
    x ∈ reach R axes ↔ ∃ y, AxisWalk R axes x y := by
  induction axes generalizing x with
  | nil =>
    simp only [reach, mem_univ, true_iff]
    exact ⟨x, AxisWalk.nil x⟩
  | cons i axes ih =>
    rw [reach, mem_next]
    constructor
    · rintro ⟨z, hz, ha, he⟩
      obtain ⟨y, hy⟩ := ih.mp hz
      exact ⟨y, AxisWalk.cons (axis_symm ha) he hy⟩
    · rintro ⟨y, h⟩
      cases h with
      | cons ha he hw => exact ⟨_, ih.mpr ⟨y, hw⟩, axis_symm ha, he⟩

lemma reverse_orientation (hR : Orientation R) : Orientation (fun x y => R y x) :=
  ⟨fun _ _ h => let ⟨i, hi⟩ := hR.1 _ _ h; ⟨i, axis_symm hi⟩,
    fun x y h => (hR.2.1 x y h).symm, fun x y h => hR.2.2 y x h⟩

theorem reach_weight (hR : Orientation R) (axes : List (Fin m)) :
    n * Fintype.card (Vertex m n) ≤
      n * (reach R axes).card + axes.length * Fintype.card (Vertex m n) := by
  induction axes with
  | nil => simp [reach]
  | cons i axes ih =>
    have hh := next_weight (reverse_orientation hR) i (reach R axes)
    simp only [reach, List.length_cons, Nat.add_mul, one_mul]
    omega

theorem any_axes (hn : 0 < n) (hR : Orientation R) {axes : List (Fin m)} (h : axes.length < n) :
    ∃ x y, AxisWalk R axes x y := by
  let a : Fin n := ⟨0, hn⟩
  let : Nonempty (Vertex m n) := ⟨fun _ => a⟩
  have hp : 0 < Fintype.card (Vertex m n) := Fintype.card_pos
  by_contra! hnone
  have he : reach R axes = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun x hx => let ⟨y, hy⟩ := mem_reach.mp hx; hnone x y hy)
  have hh := reach_weight hR axes
  simp only [he, Finset.card_empty, Nat.mul_zero, Nat.zero_add] at hh
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right h hp)) hh

/-- The set of coordinates where the endpoints disagree. -/
def changed (x y : Vertex m n) : Finset (Fin m) := univ.filter fun i => x i ≠ y i

@[simp] lemma mem_changed {x y : Vertex m n} {i : Fin m} : i ∈ changed x y ↔ x i ≠ y i := by
  simp [changed]

lemma walk_preserves {axes : List (Fin m)} {x y : Vertex m n} (h : AxisWalk R axes x y)
    {j : Fin m} (hj : j ∉ axes) : x j = y j := by
  induction h with
  | nil => rfl
  | @cons i axes x y z hA _ _ ih =>
    rw [List.mem_cons, not_or] at hj
    exact (hA.2 j hj.1).trans (ih hj.2)

lemma changed_subset {axes : List (Fin m)} {x y : Vertex m n} (h : AxisWalk R axes x y) :
    changed x y ⊆ axes.toFinset := by
  intro j hj
  rw [List.mem_toFinset]
  by_contra hnot
  exact (mem_changed.mp hj) (walk_preserves h hnot)

lemma changed_eq {axes : List (Fin m)} {x y : Vertex m n} (h : AxisWalk R axes x y)
    (hd : axes.Nodup) : changed x y = axes.toFinset := by
  refine Subset.antisymm (changed_subset h) ?_
  induction h with
  | nil => simp
  | @cons i axes x y z hA _ hw ih =>
    rw [List.nodup_cons] at hd
    intro j hj
    rw [List.mem_toFinset, List.mem_cons] at hj
    apply mem_changed.mpr
    rcases hj with rfl | hj
    · rw [← walk_preserves hw hd.1]
      exact hA.1
    · have hji : j ≠ i := fun h => hd.1 (h ▸ hj)
      rw [hA.2 j hji]
      exact mem_changed.mp (ih hd.2 (List.mem_toFinset.mpr hj))

lemma hamming_le_length {axes : List (Fin m)} {x y : Vertex m n} (h : AxisWalk R axes x y) :
    (changed x y).card ≤ axes.length :=
  (card_le_card (changed_subset h)).trans (List.toFinset_card_le axes)

/-- A walk along each differing coordinate is an actual Hamming shortest path. -/
lemma walk_of_changed (x y : Vertex m n) (axes : List (Fin m))
    (hd : axes.Nodup) (ha : changed x y = axes.toFinset) :
    AxisWalk (fun _ _ => True) axes x y := by
  induction axes generalizing x with
  | nil =>
    have hxy : x = y := by
      funext i
      by_contra hne
      have hh : i ∈ changed x y := mem_changed.mpr hne
      simp [ha] at hh
    subst y
    exact .nil _
  | cons i axes ih =>
    rw [List.nodup_cons] at hd
    let z := update x i (y i)
    have hxi : x i ≠ y i := by
      apply mem_changed.mp
      simp [ha]
    have hA : Axis i x z := by
      refine ⟨by simpa [z], fun j hj => ?_⟩
      simp [z, hj]
    have hrest : changed z y = axes.toFinset := by
      ext j
      rw [mem_changed, List.mem_toFinset]
      by_cases hji : j = i
      · subst j
        simp [z, hd.1]
      · rw [show z j = x j by simp [z, hji], ← mem_changed, ha]
        simp [hji]
    exact .cons hA trivial (ih z hd.2 hrest)

/-- Graph geodesicity means that no undirected walk with those endpoints is shorter. -/
def DirectedGeodesic (R : Vertex m n → Vertex m n → Prop) (d : ℕ) : Prop :=
  ∃ axes : List (Fin m), ∃ x y, axes.length = d ∧ AxisWalk R axes x y ∧
    ∀ other : List (Fin m), AxisWalk (fun _ _ => True) other x y → d ≤ other.length

lemma geodesic_of_distinct {axes : List (Fin m)} {x y : Vertex m n}
    (h : AxisWalk R axes x y) (hd : axes.Nodup) : DirectedGeodesic R axes.length := by
  refine ⟨axes, x, y, rfl, h, fun other hw => ?_⟩
  have hlen : (changed x y).card = axes.length := by
    rw [changed_eq h hd, List.toFinset_card_of_nodup hd]
  rw [← hlen]
  exact hamming_le_length hw

lemma geodesic_le_dimension {d : ℕ} (h : DirectedGeodesic R d) : d ≤ m := by
  obtain ⟨_, x, y, _, _, hmin⟩ := h
  let S := changed x y
  have hh := hmin S.toList (walk_of_changed x y S.toList S.nodup_toList (by simp [S]))
  simpa only [length_toList] using hh.trans (show S.toList.length ≤ m by
    simpa only [length_toList] using card_finset_fin_le S)

noncomputable def color [NeZero n] (x : Vertex m n) : ℕ :=
  (∑ i, ((x i).val : ZMod n)).val

lemma color_lt [NeZero n] (x : Vertex m n) : color x < n := ZMod.val_lt _

lemma color_ne [NeZero n] {x y : Vertex m n} (h : Edge x y) : color x ≠ color y := by
  classical
  obtain ⟨i, hi⟩ := h
  intro hc
  have hsum : (∑ j, ((x j).val : ZMod n)) = ∑ j, ((y j).val : ZMod n) :=
    ZMod.val_injective n hc
  have hrest : (∑ j ∈ (univ : Finset (Fin m)).erase i, ((x j).val : ZMod n)) =
      ∑ j ∈ (univ : Finset (Fin m)).erase i, ((y j).val : ZMod n) := by
    apply sum_congr rfl
    intro j hj
    rw [hi.2 j (mem_erase.mp hj).1]
  have hx := sum_erase_add (univ : Finset (Fin m)) (fun j => ((x j).val : ZMod n)) (mem_univ i)
  have hy := sum_erase_add (univ : Finset (Fin m)) (fun j => ((y j).val : ZMod n)) (mem_univ i)
  have hci : ((x i).val : ZMod n) = ((y i).val : ZMod n) := by
    rw [← hx, ← hy, hrest] at hsum
    exact add_left_cancel hsum
  apply hi.1
  apply Fin.ext
  simpa [Nat.mod_eq_of_lt (x i).isLt, Nat.mod_eq_of_lt (y i).isLt] using
    (ZMod.natCast_eq_natCast_iff' _ _ n).mp hci

noncomputable def byColor [NeZero n] (x y : Vertex m n) : Prop := Edge x y ∧ color x < color y

lemma byColor_orientation [NeZero n] : Orientation (byColor (m := m) (n := n)) := by
  refine ⟨fun _ _ h => h.1, ?_, fun _ _ h h' => Nat.lt_asymm h.2 h'.2⟩
  intro x y h
  rcases lt_or_gt_of_ne (color_ne h) with hh | hh
  · exact Or.inl ⟨h, hh⟩
  · obtain ⟨i, hi⟩ := h
    exact Or.inr ⟨⟨i, axis_symm hi⟩, hh⟩

lemma byColor_walk_bound [NeZero n] {axes : List (Fin m)} {x y : Vertex m n}
    (h : AxisWalk byColor axes x y) : color x + axes.length ≤ color y := by
  induction h with
  | nil => simp
  | cons _ hC _ ih =>
    have hc := hC.2
    simp only [List.length_cons]
    omega

/-- Exact answer to Protasov Problem 7, treating geodesicity in the undirected
Cartesian graph and direction with an arbitrary orientation. -/
theorem problem_seven (m n : ℕ) (hn : 0 < n) :
    (∀ R : Vertex m n → Vertex m n → Prop,
      Orientation R → DirectedGeodesic R (min m (n - 1))) ∧
    ∃ R : Vertex m n → Vertex m n → Prop, Orientation R ∧
      ∀ d, DirectedGeodesic R d → d ≤ min m (n - 1) := by
  constructor
  · intro R hR
    let d := min m (n - 1)
    let axis : Fin d → Fin m := fun i => Fin.castLE (min_le_left _ _) i
    let axes := List.ofFn axis
    have hlen : axes.length = d := List.length_ofFn
    have hinj : Injective axis := fun x y h => Fin.ext (congrArg (fun i : Fin m => i.val) h)
    have hnd : axes.Nodup := List.nodup_ofFn.mpr hinj
    have hsmall : axes.length < n := hlen.trans_lt ((min_le_right _ _).trans_lt (by omega))
    obtain ⟨x, y, hwalk⟩ := any_axes hn hR hsmall
    change DirectedGeodesic R d
    rw [← hlen]
    exact geodesic_of_distinct hwalk hnd
  · let : NeZero n := ⟨hn.ne'⟩
    refine ⟨byColor, byColor_orientation, fun d hg => le_min (geodesic_le_dimension hg) ?_⟩
    obtain ⟨axes, x, y, hlen, hw, _⟩ := hg
    have h := byColor_walk_bound hw
    have hb := color_lt y
    omega

end HammingDiameter
