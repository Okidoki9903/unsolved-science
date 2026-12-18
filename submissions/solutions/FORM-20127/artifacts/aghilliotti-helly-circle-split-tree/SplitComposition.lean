import Mathlib.Tactic

namespace HellyCircleSplit

variable {A B : Type}

def total (a b c d e f : Bool) : Nat :=
  a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat

def fourDistinct {V : Type} (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def diamondFree {V : Type} (r : V → V → Bool) : Prop :=
  ∀ a b c d, fourDistinct a b c d →
    total (r a b) (r a c) (r a d) (r b c) (r b d) (r c d) ≠ 5

def splitAdj (r : Option A → Option A → Bool) (s : Option B → Option B → Bool) :
    A ⊕ B → A ⊕ B → Bool
  | .inl a, .inl b => r (some a) (some b)
  | .inl a, .inr b => r (some a) none && s (some b) none
  | .inr b, .inl a => r (some a) none && s (some b) none
  | .inr a, .inr b => s (some a) (some b)

def compatible (r : Option A → Option A → Bool) (s : Option B → Option B → Bool) : Prop :=
  ∀ a a' b b', a ≠ a' → b ≠ b' →
    r (some a) none = true → r (some a') none = true →
    s (some b) none = true → s (some b') none = true →
    r (some a) (some a') = s (some b) (some b')

private theorem twoTwo (a a' b b' p q : Bool) :
    total p q (a && b) (a && b') (a' && b) (a' && b') = 5 ↔
      a = true ∧ a' = true ∧ b = true ∧ b' = true ∧ p ≠ q := by
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    cases p <;> cases q <;> decide

private theorem atLeastOne (a b c m : Bool)
    (h : total p q r (a && m) (b && m) (c && m) = 5) : m = true := by
  cases m
  · cases p <;> cases q <;> cases r <;> simp [total] at h
  · rfl

private theorem noThreeOne {X Y : Type} (r : Option X → Option X → Bool)
    (s : Option Y → Option Y → Bool) (h : diamondFree r)
    {a b c : X} {d : Y} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    total (r (some a) (some b)) (r (some a) (some c)) (r (some b) (some c))
      (r (some a) none && s (some d) none)
      (r (some b) none && s (some d) none)
      (r (some c) none && s (some d) none) ≠ 5 := by
  intro he
  have hmarker := atLeastOne _ _ _ _ he
  apply h (some a) (some b) (some c) none
  · simp [fourDistinct, hab, hac, hbc]
  unfold total at he ⊢
  simp only [hmarker, Bool.and_true] at he
  omega

private theorem noTwoTwo (r : Option A → Option A → Bool)
    (s : Option B → Option B → Bool) (hp : compatible r s)
    {a a' : A} {b b' : B} (ha : a ≠ a') (hb : b ≠ b') :
    total (r (some a) (some a')) (s (some b) (some b'))
      (r (some a) none && s (some b) none)
      (r (some a) none && s (some b') none)
      (r (some a') none && s (some b) none)
      (r (some a') none && s (some b') none) ≠ 5 := by
  intro he
  obtain ⟨a₀, a₁, b₀, b₁, h⟩ := (twoTwo _ _ _ _ _ _).1 he
  exact h (hp _ _ _ _ ha hb a₀ a₁ b₀ b₁)

private theorem allIn {X : Type} (r : Option X → Option X → Bool) (h : diamondFree r)
    {a b c d : X} (hd : fourDistinct a b c d) :
    total (r (some a) (some b)) (r (some a) (some c)) (r (some a) (some d))
      (r (some b) (some c)) (r (some b) (some d)) (r (some c) (some d)) ≠ 5 :=
  h (some a) (some b) (some c) (some d) (by simpa [fourDistinct] using hd)


/-- The marker test rules out every possible distribution of four vertices. -/
theorem split_diamond_free (r : Option A → Option A → Bool)
    (s : Option B → Option B → Bool) (hr : diamondFree r) (hs : diamondFree s)
    (hp : compatible r s) : diamondFree (splitAdj r s) := by
  intro a b c d hd he
  rcases a with a | a <;> rcases b with b | b <;>
    rcases c with c | c <;> rcases d with d | d <;>
    simp [fourDistinct, splitAdj] at hd he
  · exact allIn r hr (by simpa [fourDistinct] using hd) he
  · have h := noThreeOne r s hr (a := a) (b := b) (c := c) (d := d) (by tauto) (by tauto) (by tauto)
    unfold total at he h
    omega
  · have h := noThreeOne r s hr (a := a) (b := b) (c := d) (d := c) (by tauto) (by tauto) (by tauto)
    unfold total at he h
    omega
  · have h := noTwoTwo r s hp (a := a) (a' := b) (b := c) (b' := d) (by tauto) (by tauto)
    unfold total at he h
    omega
  · have h := noThreeOne r s hr (a := a) (b := c) (c := d) (d := b) (by tauto) (by tauto) (by tauto)
    unfold total at he h
    omega
  · have h := noTwoTwo r s hp (a := a) (a' := c) (b := b) (b' := d) (by tauto) (by tauto)
    unfold total at he h
    omega
  · have h := noTwoTwo r s hp (a := a) (a' := d) (b := b) (b' := c) (by tauto) (by tauto)
    unfold total at he h
    omega
  · have h := noThreeOne s r hs (a := b) (b := c) (c := d) (d := a) (by tauto) (by tauto) (by tauto)
    unfold total at he h
    simp only [Bool.and_comm] at he h
    omega
  · have h := noThreeOne r s hr (a := b) (b := c) (c := d) (d := a) (by tauto) (by tauto) (by tauto)
    unfold total at he h
    omega
  · have h := noTwoTwo r s hp (a := b) (a' := c) (b := a) (b' := d) (by tauto) (by tauto)
    unfold total at he h
    omega
  · have h := noTwoTwo r s hp (a := b) (a' := d) (b := a) (b' := c) (by tauto) (by tauto)
    unfold total at he h
    omega
  · have h := noThreeOne s r hs (a := a) (b := c) (c := d) (d := b) (by tauto) (by tauto) (by tauto)
    unfold total at he h
    simp only [Bool.and_comm] at he h
    omega
  · have h := noTwoTwo r s hp (a := c) (a' := d) (b := a) (b' := b) (by tauto) (by tauto)
    unfold total at he h
    omega
  · have h := noThreeOne s r hs (a := a) (b := b) (c := d) (d := c) (by tauto) (by tauto) (by tauto)
    unfold total at he h
    simp only [Bool.and_comm] at he h
    omega
  · have h := noThreeOne s r hs (a := a) (b := b) (c := c) (d := d) (by tauto) (by tauto) (by tauto)
    unfold total at he h
    simp only [Bool.and_comm] at he h
    omega
  · exact allIn s hs (by simpa [fourDistinct] using hd) he

private theorem induced_diamond_free {X Y : Type} {r : X → X → Bool} {s : Y → Y → Bool}
    (f : X → Y) (fi : Function.Injective f) (fh : ∀ x y, s (f x) (f y) = r x y)
    (h : diamondFree s) : diamondFree r := by
  intro a b c d hd
  have lifted : fourDistinct (f a) (f b) (f c) (f d) := by
    simpa [fourDistinct, fi.eq_iff] using hd
  simpa only [fh] using h (f a) (f b) (f c) (f d) lifted

private theorem left_factor (r : Option A → Option A → Bool)
    (s : Option B → Option B → Bool) (symmetric : ∀ x y, r x y = r y x)
    {b : B} (hb : s (some b) none = true) (h : diamondFree (splitAdj r s)) :
    diamondFree r := by
  let f : Option A → A ⊕ B := fun x => x.elim (.inr b) .inl
  -- An induced diamond uses four distinct inputs, so the marker's
  -- diagonal entry may be set to match the chosen replacement.
  let r' := fun x y => (splitAdj r s) (f x) (f y)
  have hi : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [f]
  have h' := induced_diamond_free f hi (by intro x y; rfl : ∀ x y, _ = r' x y) h
  have eq_off (x y : Option A) (hne : x ≠ y) : r' x y = r x y := by
    cases x <;> cases y
    · exact False.elim (hne rfl)
    · simpa [r', f, splitAdj, hb] using symmetric (some _) none
    · simp [r', f, splitAdj, hb]
    · rfl
  intro a b c d hn
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hn
  simpa only [eq_off _ _ hab, eq_off _ _ hac, eq_off _ _ had,
    eq_off _ _ hbc, eq_off _ _ hbd, eq_off _ _ hcd] using
    h' a b c d ⟨hab,hac,had,hbc,hbd,hcd⟩

private theorem right_factor (r : Option A → Option A → Bool)
    (s : Option B → Option B → Bool) (symmetric : ∀ x y, s x y = s y x)
    {a : A} (ha : r (some a) none = true) (h : diamondFree (splitAdj r s)) :
    diamondFree s := by
  let f : Option B → A ⊕ B := fun x => x.elim (.inl a) .inr
  let s' := fun x y => (splitAdj r s) (f x) (f y)
  have hi : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [f]
  have h' := induced_diamond_free f hi (by intro x y; rfl : ∀ x y, _ = s' x y) h
  have eq_off (x y : Option B) (hne : x ≠ y) : s' x y = s x y := by
    cases x <;> cases y
    · exact False.elim (hne rfl)
    · simpa [s', f, splitAdj, ha] using symmetric (some _) none
    · simp [s', f, splitAdj, ha]
    · rfl
  intro a b c d hn
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hn
  simpa only [eq_off _ _ hab, eq_off _ _ hac, eq_off _ _ had,
    eq_off _ _ hbc, eq_off _ _ hbd, eq_off _ _ hcd] using
    h' a b c d ⟨hab,hac,had,hbc,hbd,hcd⟩

/-- Exact split decomposition on arbitrary vertex types. The marker is
`none` in each factor. A nonempty neighborhood is required at each marker. -/
theorem split_iff (r : Option A → Option A → Bool) (s : Option B → Option B → Bool)
    (hr : ∀ x y, r x y = r y x) (hs : ∀ x y, s x y = s y x)
    (ha : ∃ a, r (some a) none = true) (hb : ∃ b, s (some b) none = true) :
    diamondFree (splitAdj r s) ↔ diamondFree r ∧ diamondFree s ∧ compatible r s := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    refine ⟨left_factor r s hr hb h, right_factor r s hs ha h, ?_⟩
    intro x x' y y' hx hy hxa hxb hya hyb
    by_contra hne
    have hd : fourDistinct (.inl x : A ⊕ B) (.inl x') (.inr y) (.inr y') := by
      simp [fourDistinct, hx, hy]
    apply h _ _ _ _ hd
    have hh := (twoTwo _ _ _ _ _ _).2 ⟨hxa,hxb,hya,hyb,hne⟩
    simp only [splitAdj]
    unfold total at hh ⊢
    omega
  · rintro ⟨a,b,c⟩
    exact split_diamond_free r s a b c

/-- Apply Bouchet's split theorem for circle graphs and the
Daligault–Gonçalves–Rao characterization of Helly circle graphs. Their
published circle-graph equivalence enters as `circleSplit`. -/
theorem helly_circle_split_iff (r : Option A → Option A → Bool)
    (s : Option B → Option B → Bool) (circleR circleS circleSplitGraph : Prop)
    (circleSplit : circleSplitGraph ↔ circleR ∧ circleS)
    (hr : ∀ x y, r x y = r y x) (hs : ∀ x y, s x y = s y x)
    (ha : ∃ a, r (some a) none = true) (hb : ∃ b, s (some b) none = true) :
    (circleSplitGraph ∧ diamondFree (splitAdj r s)) ↔
    (circleR ∧ diamondFree r) ∧ (circleS ∧ diamondFree s) ∧ compatible r s := by
  rw [circleSplit, split_iff r s hr hs ha hb]
  tauto

end HellyCircleSplit
