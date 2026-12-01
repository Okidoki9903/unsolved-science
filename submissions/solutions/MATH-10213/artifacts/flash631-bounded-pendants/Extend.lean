import Std

namespace TriangleCactus

def OneOne {A B : Type} (f : A → B) : Prop := ∀ a b, f a = f b → a = b

/-- The ordinary interval 1..t, or the hooked interval 1..t-1 together with t+1. -/
def Slot (t : Nat) (hook : Bool) (k : Nat) : Prop :=
  0 < k ∧ (k < t ∨ k = t + (if hook then 1 else 0))

def dist (x y : Nat) : Nat := (x-y)+(y-x)

abbrev Vertex (V J : Type) := Sum V (J × Bool)
abbrev Edge (E J : Type) := Sum E (Sum (J × Bool) J)

def label {V J : Type} (n r : Nat) (f : V → Nat) (pos : J × Bool → Nat) :
    Vertex V J → Nat
  | .inl v => f v
  | .inr p => n+2*r+pos p

/-- The two edges to zero and the edge joining the two endpoints of each new triangle. -/
def endpoints {V E J : Type} (o : V) (ends : E → V × V) : Edge E J → Vertex V J × Vertex V J
  | .inl e => (.inl (ends e).1, .inl (ends e).2)
  | .inr (.inl p) => (.inl o, .inr p)
  | .inr (.inr j) => (.inr (j,false), .inr (j,true))

def edgeValue {V E : Type} (f : V → Nat) (ends : E → V × V) (e : E) : Nat :=
  dist (f (ends e).1) (f (ends e).2)

def weights {E J : Type} (n r : Nat) (old : E → Nat) (pos : J × Bool → Nat)
    (delta : J → Nat) : Edge E J → Nat
  | .inl e => old e
  | .inr (.inl p) => n+2*r+pos p
  | .inr (.inr j) => delta j

def SeedRange (n r k : Nat) : Prop :=
  (0 < k ∧ k ≤ r) ∨ (n < k ∧ k ≤ n+2*r)

/-- A low label is constant. A high label denotes the argument n plus its offset. -/
inductive Mark where
  | low (k : Nat)
  | high (k : Nat)

def value (n : Nat) : Mark → Nat
  | .low k => k
  | .high k => n+k

def bounded (r : Nat) : Mark → Prop
  | .low k => k ≤ r
  | .high k => 0 < k ∧ k ≤ 2*r

def admissibleEdge (r : Nat) : Mark → Prop
  | .low k => 0 < k ∧ k ≤ r
  | .high k => 0 < k ∧ k ≤ 2*r

def difference : Mark → Mark → Mark
  | .low a, .low b => .low (dist a b)
  | .high a, .high b => .low (dist a b)
  | .low a, .high b => .high (b-a)
  | .high b, .low a => .high (b-a)

theorem sameMark {r n : Nat} {a b : Mark} (hr : r ≤ n)
    (ha : bounded r a) (hb : bounded r b) (h : value n a = value n b) : a = b := by
  cases a <;> cases b <;> simp_all [bounded, value] <;> omega

theorem concreteDifference {n r : Nat} (a b : Mark) (h : admissibleEdge r (difference a b)) :
    dist (value n a) (value n b) = value n (difference a b) := by
  cases a <;> cases b <;> simp_all [admissibleEdge, dist, value, difference] <;> omega

/-- Symbolically checked labels supply the old-graph hypotheses at every n >= r. -/
theorem affineSeed {V E : Type} (r n : Nat) (hr : r ≤ n) (tag : V → Mark)
    (ends : E → V × V) (tagInj : OneOne tag) (bounds : ∀ v, bounded r (tag v))
    (edgeInj : OneOne (fun e => difference (tag (ends e).1) (tag (ends e).2)))
    (edgeSpectrum : ∀ c, (∃ e, difference (tag (ends e).1) (tag (ends e).2) = c) ↔
        admissibleEdge r c) :
    let f := fun v => value n (tag v)
    OneOne f ∧ (∀ v, f v ≤ n+2*r) ∧ OneOne (edgeValue f ends) ∧
      (∀ k, (∃ e, edgeValue f ends e = k) ↔ SeedRange n r k) := by
  dsimp only
  let wt := fun e => difference (tag (ends e).1) (tag (ends e).2)
  have A (e) : admissibleEdge r (wt e) := (edgeSpectrum _).mp ⟨e,rfl⟩
  have B (e) : bounded r (wt e) := by
    have h := A e
    cases ht : wt e <;> simp_all [admissibleEdge, bounded]
  have Eq (e) : edgeValue (fun v => value n (tag v)) ends e = value n (wt e) :=
    concreteDifference _ _ (A e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact tagInj _ _ (sameMark hr (bounds a) (bounds b) hab)
  · intro v
    have h := bounds v
    cases he : tag v <;> simp_all [bounded, value] <;> omega
  · intro a b hab
    rw [Eq,Eq] at hab
    exact edgeInj _ _ (sameMark hr (B a) (B b) hab)
  · intro k
    constructor
    · rintro ⟨e,he⟩
      have h := A e
      rw [Eq] at he
      cases ht : wt e <;> simp_all [admissibleEdge, value, SeedRange] <;> omega
    · intro h
      rcases h with h | h
      · obtain ⟨e,he⟩ := (edgeSpectrum (.low k)).mpr h
        exact ⟨e,(Eq e).trans (congrArg (value n) he)⟩
      · have pos : admissibleEdge r (.high (k-n)) := by
          change 0 < k-n ∧ k-n ≤ 2*r
          omega
        obtain ⟨e,he⟩ := (edgeSpectrum _).mpr pos
        refine ⟨e,(Eq e).trans ((congrArg (value n) he).trans ?_)⟩
        change n+(k-n)=k
        omega

theorem faceEdgeValues {V E J : Type} (n r : Nat) (f : V → Nat) (o : V)
    (ends : E → V × V) (pos : J × Bool → Nat) (delta : J → Nat)
    (root : f o = 0) (diff : ∀ j, pos (j,true) = pos (j,false) + delta j)
    (e : Edge E J) :
    edgeValue (label n r f pos) (endpoints o ends) e =
      weights n r (edgeValue f ends) pos delta e := by
  rcases e with e | p | j
  · rfl
  · simp [edgeValue, endpoints, label, weights, dist, root]
  · simp only [edgeValue, endpoints, label, weights, dist, diff j]
    omega

theorem extension {V E J : Type} (r m : Nat) (hook : Bool)
    (f : V → Nat) (o : V) (ends : E → V × V)
    (pos : J × Bool → Nat) (delta : J → Nat)
    (hm : 0 < m) (root : f o = 0)
    (fv : OneOne f) (fb : ∀ v, f v ≤ (r+m)+2*r)
    (oldInj : OneOne (edgeValue f ends))
    (oldRange : ∀ k, (∃ e, edgeValue f ends e = k) ↔ SeedRange (r+m) r k)
    (posInj : OneOne pos)
    (posRange : ∀ k, (∃ p, pos p = k) ↔ Slot (2*m) hook k)
    (difInj : OneOne delta)
    (difRange : ∀ k, (∃ j, delta j = k) ↔ (r < k ∧ k ≤ r+m))
    (diff : ∀ j, pos (j,true) = pos (j,false) + delta j) :
    let n := r+m
    let F := label n r f pos
    let W := edgeValue F (endpoints o ends)
    OneOne F ∧ (∀ v, F v ≤ 3*n+(if hook then 1 else 0)) ∧
    OneOne W ∧ (∀ k, (∃ e, W e = k) ↔ Slot (3*n) hook k) := by
  dsimp only
  have P (p) := (posRange (pos p)).mp ⟨p,rfl⟩
  have D (j) := (difRange (delta j)).mp ⟨j,rfl⟩
  have O (e) := (oldRange (edgeValue f ends e)).mp ⟨e,rfl⟩
  have PH (p) : 0 < pos p ∧ pos p ≤ 2*m+(if hook then 1 else 0) := by
    have h := P p
    unfold Slot at h
    cases hook <;> simp_all <;> omega
  have Eq := faceEdgeValues (r+m) r f o ends pos delta root diff
  refine ⟨?_,?_,?_,?_⟩
  · intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (fv a b h)
      | inr b => change f a = r+m+2*r+pos b at h; have := fb a; have := PH b; omega
    | inr a =>
      cases b with
      | inl b => change r+m+2*r+pos a = f b at h; have := fb b; have := PH a; omega
      | inr b =>
        change r+m+2*r+pos a = r+m+2*r+pos b at h
        exact congrArg Sum.inr (posInj a b (by omega))
  · intro v
    rcases v with v | p
    · change f v ≤ _; have := fb v; omega
    · change r+m+2*r+pos p ≤ _; have := PH p; omega
  · intro x y h
    rw [Eq, Eq] at h
    rcases x with a | a | a <;> rcases y with b | b | b <;> simp only [weights] at h
    · exact congrArg Sum.inl (oldInj a b h)
    · have := O a; have := PH b; unfold SeedRange at *; omega
    · have := O a; have := D b; unfold SeedRange at *; omega
    · have := PH a; have := O b; unfold SeedRange at *; omega
    · exact congrArg (fun p => Sum.inr (Sum.inl p)) (posInj a b (by omega))
    · have := PH a; have := D b; omega
    · have := D a; have := O b; unfold SeedRange at *; omega
    · have := D a; have := PH b; omega
    · exact congrArg (fun j => Sum.inr (Sum.inr j)) (difInj a b h)
  · intro k
    constructor
    · rintro ⟨e,he⟩
      rw [Eq] at he
      rcases e with e | p | j <;> simp only [weights] at he
      · have := O e; unfold SeedRange at *; unfold Slot; omega
      · have := P p; unfold Slot at *; omega
      · have := D j; unfold Slot; omega
    · intro h
      by_cases h1 : SeedRange (r+m) r k
      · obtain ⟨e,he⟩ := (oldRange k).mpr h1
        exact ⟨.inl e, (Eq _).trans he⟩
      by_cases h2 : r < k ∧ k ≤ r+m
      · obtain ⟨j,hj⟩ := (difRange k).mpr h2
        exact ⟨.inr (.inr j), (Eq _).trans hj⟩
      have h3 : Slot (2*m) hook (k-(r+m+2*r)) := by
        unfold SeedRange at h1
        unfold Slot at *
        omega
      obtain ⟨p,hp⟩ := (posRange _).mpr h3
      refine ⟨.inr (.inl p), (Eq _).trans ?_⟩
      change r+m+2*r+pos p = k
      unfold Slot at h3
      omega

end TriangleCactus
