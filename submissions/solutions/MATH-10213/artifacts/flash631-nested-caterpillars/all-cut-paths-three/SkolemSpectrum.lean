import Std

namespace CactusSkolem

/-- A list of indexed values hits each element of the prescribed set exactly once. -/
structure Exact {α : Type} (f : α → Int) (region : Int → Prop) : Prop where
  inside : ∀ a, region (f a)
  covers : ∀ x, region x → ∃ a, f a = x
  injects : ∀ a b, f a = f b → a = b

/-- The ordinary and hooked targets share a consecutive initial segment. -/
def target (top : Int) (hook : Bool) (x : Int) : Prop :=
  (1 ≤ x ∧ x < top) ∨ x = top + (if hook then 1 else 0)

def slot {ι : Type} (p q : ι → Int) (j : ι × Bool) : Int :=
  if j.2 then q j.1 else p j.1

def dist (x y : Int) : Int := if x ≤ y then y-x else x-y

/-- Labels of the three vertices in a triangle, up to translation and reflection. -/
structure Triangle where
  a : Int
  b : Int
  c : Int

def triangle (origin p q n : Int) (reflect : Bool) : Triangle :=
  if reflect then ⟨origin, origin-(q-p), origin-(n+q)⟩
  else ⟨origin, origin+(q-p), origin+(n+q)⟩

/-- One short edge per triangle and two long edges indexed by its two slots. -/
def edgeLength {ι : Type} (labels : ι → Triangle) : Sum ι (ι × Bool) → Int
  | .inl i => dist (labels i).a (labels i).b
  | .inr (i,false) => dist (labels i).b (labels i).c
  | .inr (i,true) => dist (labels i).a (labels i).c

private def bankLength {ι : Type} (n : Int) (p q : ι → Int) :
    Sum ι (ι × Bool) → Int
  | .inl i => q i-p i
  | .inr j => n+slot p q j

private theorem slot_positive {ι : Type} {n : Int} {hook : Bool} {p q : ι → Int}
    (hn : 1 ≤ n) (slots : Exact (slot p q) (target (2*n) hook)) (j : ι × Bool) :
    1 ≤ slot p q j := by
  have h := slots.inside j
  unfold target at h
  split at h <;> omega

/-- The spectrum of a complete bank of Skolem pairs, using actual vertex
distances. Works for ordinary and hooked orders and for independent shifts
and reflections of all triangles. Shared endpoints may have the same label. -/
theorem skolem_triangle_edge_spectrum {ι : Type} (n : Int) (hn : 1 ≤ n)
    (hook : Bool) (p q offset : ι → Int) (reflect : ι → Bool)
    (gaps : Exact (fun i => q i-p i) (fun x => 1 ≤ x ∧ x ≤ n))
    (slots : Exact (slot p q) (target (2*n) hook)) :
    Exact (edgeLength (fun i => triangle (offset i) (p i) (q i) n (reflect i)))
          (target (3*n) hook) := by
  have coords : edgeLength (fun i => triangle (offset i) (p i) (q i) n (reflect i)) =
      bankLength n p q := by
    funext e
    cases e with
    | inl i =>
      have h := gaps.inside i
      cases hr : reflect i <;>
        simp [edgeLength,triangle,hr,bankLength,dist] <;> split <;> omega
    | inr j =>
      rcases j with ⟨i,b⟩
      have h := gaps.inside i
      have hp := slot_positive hn slots (i,false)
      have hq := slot_positive hn slots (i,true)
      simp [slot] at hp hq
      cases b <;> cases hr : reflect i <;>
        simp [edgeLength,triangle,hr,bankLength,dist,slot] <;> split <;> omega
  rw [coords]
  constructor
  · intro e
    cases e with
    | inl i =>
      have h := gaps.inside i
      exact Or.inl ⟨h.1,by change q i-p i < 3*n; omega⟩
    | inr j =>
      have h := slots.inside j
      change target (3*n) hook (n+slot p q j)
      unfold target at h ⊢
      rcases h with h | h
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr (by omega)
  · intro x hx
    by_cases small : x ≤ n
    · have pos : 1 ≤ x := by
        unfold target at hx
        split at hx <;> omega
      obtain ⟨i,hi⟩ := gaps.covers x ⟨pos,small⟩
      exact ⟨.inl i,hi⟩
    · have inSlots : target (2*n) hook (x-n) := by
        unfold target at hx ⊢
        rcases hx with h | h
        · exact Or.inl ⟨by omega,by omega⟩
        · exact Or.inr (by omega)
      obtain ⟨j,hj⟩ := slots.covers (x-n) inSlots
      exact ⟨.inr j,by change n+slot p q j=x; omega⟩
  · intro a b eq
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (gaps.injects i j eq)
      | inr j =>
        have hi := gaps.inside i
        have hj := slot_positive hn slots j
        change q i-p i=n+slot p q j at eq
        omega
    | inr i =>
      cases b with
      | inl j =>
        have hi := slot_positive hn slots i
        have hj := gaps.inside j
        change n+slot p q i=q j-p j at eq
        omega
      | inr j =>
        change n+slot p q i=n+slot p q j at eq
        exact congrArg Sum.inr (slots.injects i j (by omega))

end CactusSkolem
