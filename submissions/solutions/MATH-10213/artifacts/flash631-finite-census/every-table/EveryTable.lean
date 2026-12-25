import Std

namespace EveryTable

/-- The last slot is moved one step in a hooked table. -/
def inventory (top : Int) (hook : Bool) (x : Int) : Prop :=
  (1 ≤ x ∧ x < top) ∨ x = top + (if hook then 1 else 0)

structure Exact {α : Type} (f : α → Int) (region : Int → Prop) : Prop where
  inside : ∀ a, region (f a)
  covers : ∀ x, region x → ∃ a, f a = x
  injects : ∀ a b, f a = f b → a = b

def endpoint {ι : Type} (p q : ι → Int) (i : ι × Bool) : Int :=
  if i.2 then q i.1 else p i.1

structure Table (ι : Type) (n : Int) (hook : Bool) where
  p : ι → Int
  q : ι → Int
  gaps : Exact (fun i => q i - p i) (fun g => 1 ≤ g ∧ g ≤ n)
  slots : Exact (endpoint p q) (inventory (2*n) hook)

def dist (x y : Int) : Int := if x ≤ y then y-x else x-y

structure Triangle where
  a : Int
  b : Int
  c : Int

/-- The designated short edge is `ac`; the remaining edges are `ab` and `bc`. -/
def Triangle.spectrum (t : Triangle) : Int × Int × Int :=
  (dist t.a t.c, dist t.a t.b, dist t.b t.c)

def Triangle.contains (t : Triangle) (x : Int) : Prop :=
  x = t.a ∨ x = t.b ∨ x = t.c

def original (n p q : Int) : Triangle := ⟨n+p, 0, n+q⟩

def reflected (n p q s : Int) : Triangle := ⟨s-p, n+s, s-q⟩

def reoriented (n p q : Int) : Triangle := ⟨q-p, n+q, 0⟩

def Eligible (n p q s : Int) : Prop := q < s ∧ s-p ≤ n

/-- A row is preserved as three literal vertex distances in each orientation. -/
theorem row_spectra {n p q s : Int} (hn : 1 ≤ n) (hp : 1 ≤ p) (hpq : p < q) :
    (original n p q).spectrum = (q-p, n+p, n+q) ∧
    (reflected n p q s).spectrum = (q-p, n+p, n+q) ∧
    (reoriented n p q).spectrum = (q-p, n+p, n+q) := by
  have h₁ : n+p ≤ n+q := by omega
  have h₂ : ¬ n+p ≤ 0 := by omega
  have h₃ : 0 ≤ n+q := by omega
  have h₄ : ¬ s-p ≤ s-q := by omega
  have h₅ : s-p ≤ n+s := by omega
  have h₆ : ¬ n+s ≤ s-q := by omega
  have h₇ : ¬ q-p ≤ 0 := by omega
  have h₈ : q-p ≤ n+q := by omega
  have h₉ : ¬ n+q ≤ 0 := by omega
  simp [Triangle.spectrum, original, reflected, reoriented, dist,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉] <;> omega

/-- The reflection gives two positive, distinct lows and one high. -/
theorem reflected_ranges {n p q s : Int} (hp : 1 ≤ p) (hpq : p < q)
    (eligible : Eligible n p q s) :
    1 ≤ (reflected n p q s).c ∧ (reflected n p q s).c < (reflected n p q s).a ∧
    (reflected n p q s).a ≤ n ∧ n < (reflected n p q s).b := by
  rcases eligible with ⟨_, _⟩
  simp only [reflected]
  omega

/-- The positive shift leaves zero and the right high in place, replacing the left
high with exactly the original row gap. -/
theorem reorientation_marks {n p q : Int} (hp : 1 ≤ p)
    (hg : 1 ≤ q-p ∧ q-p ≤ n) (x : Int) :
    (reoriented n p q).contains x ↔
    ((original n p q).contains x ∧ x ≠ n+p) ∨ x = q-p := by
  unfold Triangle.contains original reoriented
  simp only
  omega

section Table

variable {ι : Type} {n : Int} {hook : Bool} (T : Table ι n hook)

theorem endpoint_positive (hn : 1 ≤ n) (j : ι × Bool) :
    1 ≤ endpoint T.p T.q j := by
  have h := T.slots.inside j
  unfold inventory at h
  split at h <;> omega

/-- A reflected candidate is indexed by its donor and the owner of its high mark. -/
def candidate (donor owner : ι) : Triangle :=
  reflected n (T.p donor) (T.q donor) (T.p owner)

def Allowed (donor owner : ι) : Prop :=
  Eligible n (T.p donor) (T.q donor) (T.p owner) ∧
  ¬ (candidate T donor owner).contains (T.q owner - T.p owner)

/-- Two matching low marks recover both rows, since their difference determines
the donor and their smaller mark determines the physical anchor. -/
theorem two_lows_recover_rows {donor₁ donor₂ owner₁ owner₂ : ι}
    (lo : (candidate T donor₁ owner₁).c = (candidate T donor₂ owner₂).c)
    (hi : (candidate T donor₁ owner₁).a = (candidate T donor₂ owner₂).a) :
    donor₁ = donor₂ ∧ owner₁ = owner₂ := by
  simp only [candidate, reflected] at lo hi
  have hd : donor₁ = donor₂ := T.gaps.injects _ _ (by omega)
  subst donor₂
  have hslots : endpoint T.p T.q (owner₁, false) = endpoint T.p T.q (owner₂, false) := by
    change T.p owner₁ = T.p owner₂
    omega
  exact ⟨rfl, congrArg Prod.fst (T.slots.injects _ _ hslots)⟩

def donorLow (donor owner : ι) (b : Bool) : Int :=
  T.p owner - endpoint T.p T.q (donor, b)

/-- A high and one low identify the owner, donor and donor endpoint. In particular
an occupied low at a fixed anchor excludes at most one donor. -/
theorem high_low_recover_rows {donor₁ donor₂ owner₁ owner₂ : ι} {a b : Bool}
    (hhi : (candidate T donor₁ owner₁).b = (candidate T donor₂ owner₂).b)
    (hlo : donorLow T donor₁ owner₁ a = donorLow T donor₂ owner₂ b) :
    owner₁ = owner₂ ∧ donor₁ = donor₂ ∧ a = b := by
  simp only [candidate, reflected] at hhi
  have hp : T.p owner₁ = T.p owner₂ := by omega
  have hslots : endpoint T.p T.q (owner₁, false) = endpoint T.p T.q (owner₂, false) := hp
  have heq : endpoint T.p T.q (donor₁, a) = endpoint T.p T.q (donor₂, b) := by
    simp only [donorLow] at hlo
    omega
  have hd := T.slots.injects _ _ heq
  exact ⟨congrArg Prod.fst (T.slots.injects _ _ hslots),
    congrArg Prod.fst hd, congrArg Prod.snd hd⟩

/-- For a fixed donor, low mark and endpoint orientation, the owner is unique.
There are two possible endpoint orientations. -/
theorem donor_low_recovers_owner {donor owner₁ owner₂ : ι} (b : Bool)
    (hlo : donorLow T donor owner₁ b = donorLow T donor owner₂ b) : owner₁ = owner₂ := by
  simp only [donorLow] at hlo
  have h : endpoint T.p T.q (owner₁, false) = endpoint T.p T.q (owner₂, false) := by
    change T.p owner₁ = T.p owner₂
    omega
  exact congrArg Prod.fst (T.slots.injects _ _ h)

theorem owner_is_not_donor {donor owner : ι} (h : Allowed T donor owner) : donor ≠ owner := by
  intro eq
  subst owner
  have hp := (T.gaps.inside donor).1
  have hq := h.1.1
  omega

/-- An allowed owner gap is a low mark outside the new triangle. The owner's
reorientation frees the candidate high while keeping the hub and the right tip. -/
theorem allowed_owner_reorientation (hn : 1 ≤ n) {donor owner : ι}
    (h : Allowed T donor owner) :
    ¬ (candidate T donor owner).contains (T.q owner - T.p owner) ∧
    ¬ (reoriented n (T.p owner) (T.q owner)).contains (candidate T donor owner).b ∧
    (reoriented n (T.p owner) (T.q owner)).contains 0 ∧
    (reoriented n (T.p owner) (T.q owner)).contains (n + T.q owner) := by
  have hp := endpoint_positive T hn (owner, false)
  have hg := T.gaps.inside owner
  refine ⟨h.2, ?_, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  change 1 ≤ T.p owner at hp
  change ¬ (reoriented n (T.p owner) (T.q owner)).contains (n + T.p owner)
  rw [reorientation_marks hp hg]
  omega

/-- Two distinct marks determine an allowed candidate. The argument covers an
unordered pair of lows and either possible low in a high–low pair. -/
theorem candidate_codegree_one (hn : 1 ≤ n) {d₁ d₂ o₁ o₂ : ι}
    (h₁ : Allowed T d₁ o₁) (h₂ : Allowed T d₂ o₂) {x y : Int} (hxy : x ≠ y)
    (hx₁ : (candidate T d₁ o₁).contains x) (hx₂ : (candidate T d₂ o₂).contains x)
    (hy₁ : (candidate T d₁ o₁).contains y) (hy₂ : (candidate T d₂ o₂).contains y) :
    d₁ = d₂ ∧ o₁ = o₂ := by
  have bounds (d o : ι) (h : Allowed T d o) :=
    reflected_ranges (endpoint_positive T hn (d, false))
      (show T.p d < T.q d from by have hg := (T.gaps.inside d).1; omega) h.1
  have b₁ := bounds d₁ o₁ h₁
  have b₂ := bounds d₂ o₂ h₂
  have first {d₁ d₂ o₁ o₂ : ι} (a b : Bool)
      (hhi : (candidate T d₁ o₁).b = (candidate T d₂ o₂).b)
      (hlo : donorLow T d₁ o₁ a = donorLow T d₂ o₂ b) :
      d₁ = d₂ ∧ o₁ = o₂ := by
    obtain ⟨ho, hd, _⟩ := high_low_recover_rows T hhi hlo
    exact ⟨hd, ho⟩
  change 1 ≤ (candidate T d₁ o₁).c ∧ (candidate T d₁ o₁).c < (candidate T d₁ o₁).a ∧
    (candidate T d₁ o₁).a ≤ n ∧ n < (candidate T d₁ o₁).b at b₁
  change 1 ≤ (candidate T d₂ o₂).c ∧ (candidate T d₂ o₂).c < (candidate T d₂ o₂).a ∧
    (candidate T d₂ o₂).a ≤ n ∧ n < (candidate T d₂ o₂).b at b₂
  simp only [Triangle.contains] at hx₁ hx₂ hy₁ hy₂
  rcases hx₁ with hx₁ | hx₁ | hx₁ <;>
    rcases hx₂ with hx₂ | hx₂ | hx₂ <;>
    rcases hy₁ with hy₁ | hy₁ | hy₁ <;>
    rcases hy₂ with hy₂ | hy₂ | hy₂ <;>
    try (exfalso; omega)
  all_goals first
    | exact two_lows_recover_rows T (by omega) (by omega)
    | exact first false false (by omega) (show _ = _ from by
        change (candidate T d₁ o₁).a = (candidate T d₂ o₂).a; omega)
    | exact first false true (by omega) (show _ = _ from by
        change (candidate T d₁ o₁).a = (candidate T d₂ o₂).c; omega)
    | exact first true false (by omega) (show _ = _ from by
        change (candidate T d₁ o₁).c = (candidate T d₂ o₂).a; omega)
    | exact first true true (by omega) (show _ = _ from by
        change (candidate T d₁ o₁).c = (candidate T d₂ o₂).c; omega)

end Table

section PlacedRows

variable {ι : Type} {n : Int} {hook : Bool} (T : Table ι n hook)

inductive Placement (ι : Type) where
  | unchanged
  | flipped
  | moved (anchor : ι × Bool)

def placed (i : ι) : Placement ι → Triangle
  | .unchanged => original n (T.p i) (T.q i)
  | .flipped => reoriented n (T.p i) (T.q i)
  | .moved j => reflected n (T.p i) (T.q i) (endpoint T.p T.q j)

def edgeIndexLength (placement : ι → Placement ι) : Sum ι (ι × Bool) → Int
  | .inl i => (placed T i (placement i)).spectrum.1
  | .inr (i, false) => (placed T i (placement i)).spectrum.2.1
  | .inr (i, true) => (placed T i (placement i)).spectrum.2.2

private def inputLength : Sum ι (ι × Bool) → Int
  | .inl i => T.q i - T.p i
  | .inr j => n + endpoint T.p T.q j

private theorem placed_row_distances (hn : 1 ≤ n) (i : ι) (placement : Placement ι) :
    (placed T i placement).spectrum = (T.q i-T.p i, n+T.p i, n+T.q i) := by
  have hp : 1 ≤ T.p i := endpoint_positive T hn (i, false)
  have hpq : T.p i < T.q i := by have hg := (T.gaps.inside i).1; omega
  cases placement with
  | unchanged => exact (row_spectra (s := 0) hn hp hpq).1
  | flipped => exact (row_spectra (s := 0) hn hp hpq).2.2
  | moved j => exact (row_spectra (s := endpoint T.p T.q j) hn hp hpq).2.1

/-- An exact ordinary or hooked Skolem input gives the corresponding complete
edge-length inventory for every row-wise placement. Vertex collisions are a
separate condition from the edge inventory. -/
theorem placed_spectrum_exact (hn : 1 ≤ n) (placement : ι → Placement ι) :
    Exact (edgeIndexLength T placement) (inventory (3*n) hook) := by
  have hlength : edgeIndexLength T placement = inputLength T := by
    funext e
    cases e with
    | inl i => simp [edgeIndexLength, inputLength, placed_row_distances T hn i]
    | inr j =>
      rcases j with ⟨i, b⟩
      cases b <;> simp [edgeIndexLength, inputLength, endpoint, placed_row_distances T hn i]
  rw [hlength]
  constructor
  · intro e
    cases e with
    | inl i =>
      have hg := T.gaps.inside i
      exact Or.inl ⟨hg.1, by change T.q i-T.p i < 3*n; omega⟩
    | inr j =>
      have hj := T.slots.inside j
      change inventory (3*n) hook (n+endpoint T.p T.q j)
      unfold inventory at hj ⊢
      rcases hj with hj | hj
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (by omega)
  · intro x hx
    by_cases small : x ≤ n
    · have positive : 1 ≤ x := by
        unfold inventory at hx
        split at hx <;> omega
      obtain ⟨i, hi⟩ := T.gaps.covers x ⟨positive, small⟩
      exact ⟨.inl i, hi⟩
    · have inSlots : inventory (2*n) hook (x-n) := by
        unfold inventory at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (by omega)
      obtain ⟨j, hj⟩ := T.slots.covers (x-n) inSlots
      exact ⟨.inr j, by change n+endpoint T.p T.q j = x; omega⟩
  · intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (T.gaps.injects i j hab)
      | inr j =>
        have hi := (T.gaps.inside i).2
        have hj := endpoint_positive T hn j
        change T.q i-T.p i = n+endpoint T.p T.q j at hab
        omega
    | inr i =>
      cases b with
      | inl j =>
        have hi := endpoint_positive T hn i
        have hj := (T.gaps.inside j).2
        change n+endpoint T.p T.q i = T.q j-T.p j at hab
        omega
      | inr j =>
        change n+endpoint T.p T.q i = n+endpoint T.p T.q j at hab
        exact congrArg Sum.inr (T.slots.injects i j (by omega))

def validAnchors (placement : ι → Placement ι) : Prop :=
  ∀ i j, placement i = .moved j → Eligible n (T.p i) (T.q i) (endpoint T.p T.q j)

/-- Hooked placements have no vertex at `3n`, including after moving or
flipping rows. -/
theorem hooked_mark_missing {T : Table ι n true} (hn : 1 ≤ n)
    (placement : ι → Placement ι) (legal : validAnchors T placement) (i : ι) :
    ¬ (placed T i (placement i)).contains (3*n) := by
  have missing (j : ι × Bool) : n+endpoint T.p T.q j ≠ 3*n := by
    have hj := T.slots.inside j
    simp only [inventory, ↓reduceIte] at hj
    omega
  have hp := missing (i, false)
  have hq := missing (i, true)
  change n+T.p i ≠ 3*n at hp
  change n+T.q i ≠ 3*n at hq
  have hg := (T.gaps.inside i).2
  cases hplace : placement i with
  | unchanged => simp only [placed, original, Triangle.contains]; omega
  | flipped => simp only [placed, reoriented, Triangle.contains]; omega
  | moved j =>
    have hmiss := missing j
    have hr := reflected_ranges (endpoint_positive T hn (i, false))
      (show T.p i < T.q i from by have h := (T.gaps.inside i).1; omega) (legal i j hplace)
    simp only [placed, reflected, Triangle.contains] at hr ⊢
    omega

def retained : Placement ι → Prop
  | .unchanged | .flipped => True
  | .moved _ => False

/-- When all new highs are left endpoints, the visible right high corresponding
to a row identifies whether that row remains a vane, even after optional flips. -/
theorem forest_right_mark_visible (hn : 1 ≤ n) (placement : ι → Placement ι)
    (legal : validAnchors T placement)
    (leftAnchors : ∀ i j, placement i = .moved j → j.2 = false) (row : ι) :
    (∃ i, (placed T i (placement i)).contains (n+T.q row)) ↔ retained (placement row) := by
  have hq : 1 ≤ T.q row := endpoint_positive T hn (row, true)
  have fromSlot {j : ι × Bool} (eq : n+T.q row = n+endpoint T.p T.q j) :
      (row, true) = j := by
    apply T.slots.injects
    change T.q row = endpoint T.p T.q j
    omega
  constructor
  · rintro ⟨i, hi⟩
    cases hplace : placement i with
    | unchanged =>
      simp only [hplace, placed, original, Triangle.contains] at hi
      rcases hi with hlo | hz | hhi
      · have heq : (row, true) = (i, false) := fromSlot hlo
        cases heq
      · omega
      · have heq : (row, true) = (i, true) := fromSlot hhi
        have hrow : row = i := congrArg Prod.fst heq
        simp [hrow, hplace, retained]
    | flipped =>
      have hg := (T.gaps.inside i).2
      simp only [hplace, placed, reoriented, Triangle.contains] at hi
      rcases hi with hg' | hhi | hz
      · omega
      · have heq : (row, true) = (i, true) := fromSlot hhi
        have hrow : row = i := congrArg Prod.fst heq
        simp [hrow, hplace, retained]
      · omega
    | moved j =>
      have hleft := leftAnchors i j hplace
      have hpi : 1 ≤ T.p i := endpoint_positive T hn (i, false)
      have hr := reflected_ranges hpi
        (show T.p i < T.q i from by have h := (T.gaps.inside i).1; omega) (legal i j hplace)
      simp only [hplace, placed, reflected, Triangle.contains] at hi
      simp only [reflected] at hr
      rcases hi with hlo | hhi | hlo
      · omega
      · have heq := congrArg Prod.snd (fromSlot hhi)
        simp [hleft] at heq
      · omega
  · intro h
    refine ⟨row, ?_⟩
    cases hplace : placement row with
    | unchanged => exact Or.inr (Or.inr rfl)
    | flipped => exact Or.inr (Or.inl rfl)
    | moved j => simp [hplace, retained] at h

end PlacedRows

section FiniteChoices

private theorem filter_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

/-- Iterative removal of marks of degree less than `d` leaves a nonempty incidence
family when there are at least `d` times as many edges as marks. Surviving edges
retain all their marks. With distinct input lists the lengths are cardinalities. -/
theorem incidence_core {V E : Type} [BEq V] [LawfulBEq V]
    (incident : V → E → Bool) (d : Nat) (marks : List V) (edges : List E)
    (closed : ∀ e ∈ edges, ∀ v, incident v e → v ∈ marks)
    (positive : 0 < edges.length) (dense : d * marks.length ≤ edges.length) :
    ∃ (remainingMarks : List V) (remainingEdges : List E),
      remainingMarks.Sublist marks ∧ remainingEdges.Sublist edges ∧
      0 < remainingEdges.length ∧
      (∀ e ∈ remainingEdges, ∀ v, incident v e → v ∈ remainingMarks) ∧
      (∀ v ∈ remainingMarks, d ≤ (remainingEdges.filter (incident v)).length) := by
  classical
  by_cases done : ∀ v ∈ marks, d ≤ (edges.filter (incident v)).length
  · exact ⟨marks, edges, List.Sublist.refl _, List.Sublist.refl _, positive, closed, done⟩
  · obtain ⟨v, hv, hsmall⟩ : ∃ v ∈ marks, (edges.filter (incident v)).length < d := by
      apply Classical.byContradiction
      intro hnone
      apply done
      intro v hv
      exact Nat.le_of_not_gt (fun hbad => hnone ⟨v, hv, hbad⟩)
    let rest := edges.filter (fun e => !(incident v e))
    have hpart : (edges.filter (incident v)).length + rest.length = edges.length :=
      filter_partition _ _
    have hvlen : (marks.erase v).length + 1 = marks.length := by
      have hpos := List.length_pos_of_mem hv
      rw [List.length_erase_of_mem hv]
      omega
    have hdense : d * (marks.erase v).length ≤ rest.length := by
      rw [← hvlen, Nat.mul_add, Nat.mul_one] at dense
      omega
    have hpositive : 0 < rest.length := by
      rw [← hvlen, Nat.mul_add, Nat.mul_one] at dense
      omega
    have hclosed : ∀ e ∈ rest, ∀ w, incident w e → w ∈ marks.erase v := by
      intro e he w hw
      obtain ⟨he, ha⟩ := List.mem_filter.mp he
      have hne : w ≠ v := by
        intro hwv
        subst w
        simp [hw] at ha
      exact (List.mem_erase_of_ne hne).2 (closed e he w hw)
    obtain ⟨vs, es, hvsub, hesub, hepos, hesclosed, hdeg⟩ :=
      incidence_core incident d (marks.erase v) rest hclosed hpositive hdense
    exact ⟨vs, es, hvsub.trans List.erase_sublist, hesub.trans List.filter_sublist,
      hepos, hesclosed, hdeg⟩
termination_by marks.length
decreasing_by omega

private theorem filter_or_le {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter (fun x => p x || q x)).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

private theorem filter_any_le {α : Type} (rules : List (α → Bool)) (xs : List α) :
    (xs.filter (fun x => rules.any (fun p => p x))).length ≤
      (rules.map (fun p => (xs.filter p).length)).sum := by
  induction rules with
  | nil => simp
  | cons r rules ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact Nat.le_trans (filter_or_le _ _ _) (Nat.add_le_add_left ih _)

/-- A finite menu retains at least its size minus the sum of the individual
exclusion counts, including when exclusion rules overlap. -/
theorem choices_after_exclusions {α : Type} (rules : List (α → Bool)) (xs : List α)
    (wanted : Nat) (budget : wanted + (rules.map (fun p => (xs.filter p).length)).sum ≤ xs.length) :
    wanted ≤ (xs.filter (fun x => !(rules.any (fun p => p x)))).length := by
  have partition := filter_partition (fun x => rules.any (fun p => p x)) xs
  have excluded := filter_any_le rules xs
  omega

end FiniteChoices

section Bounds

/-- The cut inequality follows by cancellation after bounding the sum of lengths
of crossing pairs from above and below. -/
theorem cut_crossings {n c total : Int} (hn : 0 ≤ n) (hc : 0 ≤ c)
    (lower : c*c ≤ total) (upper : 2*total ≤ c*(2*n-c+1)) : 3*c ≤ 2*n+1 := by
  by_cases h : c = 0
  · omega
  have hfactor : 2*c*c ≤ (2*n-c+1)*c := by
    rw [Int.mul_assoc, Int.mul_comm (2*n-c+1)]
    omega
  have bound := Int.le_of_mul_le_mul_right hfactor (by omega : 0 < c)
  omega

/-- The lower threshold for the number of complete pairs in either rank half. -/
theorem half_pair_count {n a c : Int} (hbal : 2*a+c = n)
    (hcut : 3*c ≤ 2*n+1) : (n+4)/6 ≤ a := by omega

/-- The arithmetic of the two late windows, once their endpoint charges and
the lower and upper deficit sums have been established. -/
theorem late_window_separation {d r k₁ k₂ sum : Int} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (charge : d-r ≤ k₁+k₂) (lower : r*(r-1) ≤ 2*sum)
    (upper : sum ≤ r*(d-r)) : d ≤ 3*(k₁+k₂)+1 := by
  by_cases h : r = 0
  · omega
  have hfactor : (r-1)*r ≤ (2*(d-r))*r := calc
    (r-1)*r = r*(r-1) := Int.mul_comm _ _
    _ ≤ 2*(r*(d-r)) := by omega
    _ = (2*(d-r))*r := by ac_rfl
  have bound := Int.le_of_mul_le_mul_right hfactor (by omega : 0 < r)
  omega

/-- The simple `86K` order bound implies both sharper mixed-windmill conditions. -/
theorem mixed_windmill_threshold {n K u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (load : u+2*v ≤ K) (size : 86*K ≤ n) :
    72*K+27*v+3*u-5 ≤ n ∧ u+v+3*K ≤ (n+4)/6 := by omega

/-- Floor rounding in the rooted-forest argument gives a degree strictly greater
than `16K` at the stated order. The candidate-count hypothesis has denominator 288 cleared. -/
theorem forest_degree_threshold {n K E : Int} (hK : 0 ≤ K)
    (hsize : 10000*(K+1) ≤ n) (hcount : n*n-336*n ≤ 288*E) :
    n-912 ≤ 576*(E/(2*n)) ∧ 16*K < E/(2*n) := by
  let d := E/(2*n)
  have hn : 0 < n := by omega
  have hround : E < (d+1)*(2*n) :=
    (Int.ediv_lt_iff_lt_mul (by omega : 0 < 2*n)).mp (by change d < d+1; omega)
  have hupper := Int.mul_lt_mul_of_pos_left hround (by decide : 0 < (288 : Int))
  have hnorm : 288*((d+1)*(2*n)) = (576*(d+1))*n := calc
    288*((d+1)*(2*n)) = ((288*2)*(d+1))*n := by ac_rfl
    _ = (576*(d+1))*n := rfl
  rw [hnorm] at hupper
  have hrearranged : n*n ≤ (576*(d+1)+336)*n := by
    rw [Int.add_mul]
    omega
  have bound := Int.le_of_mul_le_mul_right hrearranged hn
  change n-912 ≤ 576*d ∧ 16*K < d
  omega

/-- With `r` roots and `j` previous placements, the four exclusion budgets in
the forest argument still leave at least `12(K-j)` choices. -/
theorem forest_greedy_budget {d K r j : Int} (hr : r ≤ K) (h : 16*K < d) :
    12*(K-j) ≤ d - (2*(r+2*j) + (r+3*j) + (r+2*j) + 3*j) := by omega

end Bounds

end EveryTable
