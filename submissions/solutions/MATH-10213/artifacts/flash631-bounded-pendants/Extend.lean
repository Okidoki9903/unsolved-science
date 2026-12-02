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

namespace CactusLinear

theorem widthOfFour (a b c d h : Int)
    (ac : a+h ≤ c) (ad : a+h ≤ d) (bc : b+h ≤ c) (bd : b+h ≤ d) :
    max a b+h ≤ min c d := by
  by_cases ab : a ≤ b <;> by_cases cd : c ≤ d <;>
    simp only [Int.max_def, Int.min_def, ab, cd, ↓reduceIte] <;> omega

/-- With a fixed nonzero A mark, vary the C mark. -/
theorem aWindow (D x : Int) (hD : 1 ≤ D) (hx : D+1 ≤ x ∧ x ≤ 4*D) :
    max 1 (x-3*D)+(D-1) ≤ min (2*D) (x-1) := by
  apply widthOfFour <;> omega

/-- With a fixed B mark, vary the C mark. -/
theorem bWindow (D v : Int) (hD : 1 ≤ D) (hv : 1 ≤ v ∧ v ≤ 3*D) :
    max 1 (D+1-v)+(D-1) ≤ min (2*D) (4*D-v) := by
  apply widthOfFour <;> omega

/-- With a fixed C mark, vary B. This also covers a negative mark created at the hub. -/
theorem cWindow (D t : Int) (hD : 1 ≤ D) (ht : -D ≤ t ∧ t ≤ 2*D) :
    max 1 (D+1-t)+(D-1) ≤ min (3*D) (4*D-t) := by
  apply widthOfFour <;> omega

theorem rootWindow (D : Int) : 1+(D-1) = D := by
  omega

/-- Each prior child mark or triangle sum rules out at most one parameter
    in its affine expression. -/
theorem oneForbidden (m c x y : Int) (hm : m = -1 ∨ m = 1 ∨ m = 2)
    (h : m*x+c = m*y+c) : x = y := by
  rcases hm with rfl | rfl | rfl <;> omega

theorem existsOutside (n : Nat) (bad : List (Fin n)) (h : bad.length < n) :
    ∃ j, j ∉ bad := by
  by_cases success : ∃ j, j ∉ bad
  · exact success
  · exfalso
    have sub : List.finRange n ⊆ bad := by
      intro j _
      by_cases hj : j ∈ bad
      · exact hj
      · exact False.elim (success ⟨j,hj⟩)
    have len := (List.nodup_finRange n).length_le_of_subset sub
    simp only [List.length_finRange] at len
    omega

/-- A D-choice window with D=3e has room after i<e triangle insertions.
    The two child lists count previously assigned non-hub vertices. -/
theorem nextChoice (e i : Nat) (hi : i < e)
    (child₁ child₂ sums : List (Fin (3*e)))
    (hc : child₁.length+child₂.length ≤ 2*i) (hs : sums.length ≤ i) :
    ∃ j, j ∉ child₁ ∧ j ∉ child₂ ∧ j ∉ sums := by
  have len : ((child₁++child₂)++sums).length < 3*e := by
    simp only [List.length_append]
    omega
  obtain ⟨j,hj⟩ := existsOutside _ _ len
  simp only [List.mem_append, not_or] at hj
  exact ⟨j,hj.1.1,hj.1.2,hj.2⟩

/-- Signs, slot bounds and the preserved three lengths of the changed core triangle.
    N is the final labeling parameter. -/
theorem coreTriangle (D r x v N : Int) (hD : 1 ≤ D) (hr : 7*D < r) (hN : 0 ≤ N)
    (hx : x = 0 ∨ (D+1 ≤ x ∧ x ≤ 4*D)) (hv : 1 ≤ v ∧ v ≤ 3*D) :
    let B := 4*r+2
    let s := x+v
    let t := x-v
    let j := 3*r-2*s
    let Q := B-s
    let P := r+2+s
    1 ≤ s+1 ∧ s+1 ≤ r ∧
      0 < j ∧ r+2 ≤ P ∧ P ≤ 2*r+1 ∧ 3*r+3 ≤ Q ∧ Q ≤ B ∧
      r < 3*r-2*v ∧ 0 ≤ 2*x ∧ 2*x < 3*r-2*v ∧ 3*r-2*v < N+B+t ∧
      Q-P = j ∧
      (3*r-2*v)-2*x = j ∧
      (N+B+t)-2*x = N+Q ∧
      (N+B+t)-(3*r-2*v) = N+P := by
  dsimp only
  omega

theorem rootReleasedSlot (r v : Int) :
    (4*r+2)+(-v) = (4*r+2)-v := by
  omega

theorem helperTriangle (D p t N : Int) (hp : 2*D ≤ p) (h₄ : p % 4 = 0)
    (hN : 0 ≤ N)
    (ht : 1 ≤ t ∧ t ≤ 2*D) :
    let r := 3*p+1
    let B := 4*r+2
    let k := 3*p+3-2*t
    let q := B+3*p+3-t
    1 ≤ t ∧ t ≤ p+1 ∧ 1 ≤ k ∧ k ≤ r ∧ k%2 = 1 ∧
      B < B+t ∧ B+t < q ∧ q ≤ B+4*p+2 ∧ k < N+q ∧
      q-(B+t) = k ∧ (N+q)-k = N+B+t := by
  dsimp only
  omega

def initialOrder (e : Nat) : Nat := 4*((7*e+3)/4)

theorem threshold (e : Nat) :
    7*e ≤ initialOrder e ∧ initialOrder e ≤ 7*e+3 ∧ initialOrder e % 4 = 0 ∧
    3*(9*initialOrder e+4)+1 ≤ 189*e+94 := by
  unfold initialOrder
  omega

theorem thresholdByOffHub (e d : Nat) (he : e ≤ 2*d) :
    3*(9*initialOrder e+4)+1 ≤ 378*d+94 := by
  have h := (threshold e).2.2.2
  omega

end CactusLinear

namespace CactusTwo

/-- The C label in the linear seed has offset strictly above the low labels. -/
theorem cOffset (p r S D B t : Int)
    (hw : D ≤ 3*p) (hr : r = 3*p+1) (hs : S = 3*r+1)
    (hb : B = 4*r+2) (ht : -D ≤ t ∧ t ≤ 2*D) :
    S < B+t ∧ B+t ≤ 2*S := by omega

/-- Moving to the second hub keeps both outer labels strictly between the seed bands. -/
theorem reflectedRange (S R n U x : Int) (hu : S < U ∧ U < R)
    (hx : 1 ≤ x ∧ x ≤ 2*(n-R)) :
    S < (3*n-2*R+U)-(n+x) ∧ (3*n-2*R+U)-(n+x) < 3*n-2*R := by omega

theorem possibleCollision (R n U x y : Int) :
    (3*n-2*R+U)-(n+x) = n+y ↔ x+y = n-2*R+U := by omega

theorem sparse (R n U E : Int) (hu : U < R) (he : 2*E ≤ n-2*R+U) :
    2*E < n-R := by omega

/-- The larger original fan can absorb every fixed padding triangle. -/
theorem largeFan (n R e a b : Int) (he : 1 ≤ e) (hn : 3*R+1 ≤ n)
    (h : n = e+a+b) (hle : b ≤ a) (hr : 0 ≤ R) : R-e ≤ a ∧ b ≤ n-R := by omega

theorem residues (S n : Int) (hs : S % 4 = 0) :
    ((n%4=0 ∨ n%4=1) →
      (3*S+1)%4=1 ∧ ((n-(3*S+1))%4=3 ∨ (n-(3*S+1))%4=0)) ∧
    ((n%4=2 ∨ n%4=3) →
      (3*S+2)%4=2 ∧ ((n-(3*S+2))%4=0 ∨ (n-(3*S+2))%4=1)) := by omega

theorem threshold (e p S R n : Int) (hp : p ≤ 7*e+3) (hs : S=9*p+4)
    (hr : R ≤ 3*S+2) (hn : 567*e+286 ≤ n) : 3*R+1 ≤ n := by omega

theorem prunedThreshold (e d n : Int) (he : e ≤ 2*d+2)
    (hn : 1134*d+1420 ≤ n) : 567*e+286 ≤ n := by omega

end CactusTwo

namespace CactusThree

/-- A single residue class modulo 36 gives a usable hole length. -/
theorem chooseHole (R n : Int) :
    ∃ s : Int, 4*R+12 ≤ s ∧ s ≤ 4*R+47 ∧ s%4 = 0 ∧ (n-4-5*s)%9 = 0 := by
  refine ⟨4*R+12+4*((5*(n-4)-R-3)%9), ?_⟩
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

theorem integralParameters (R n s : Int) (hs : (n-4-5*s)%9 = 0) :
    (n-1-2*s)%3 = 0 ∧ (n-4-5*s-9*R)%9 = 0 := by
  constructor <;> omega

theorem headParameters (n R s r K D j : Int)
    (hn : 119*R+1094 ≤ n) (hR : 0 ≤ R) (hRn : R%4 = n%4)
    (hs : s ≤ 4*R+47) (hs4 : s%4 = 0) (hr : 3*r = n-1-2*s)
    (hK : K = r+s-R) (hD : D = R+s+1) (hj : 9*j = n-4-5*s-9*R) :
    K = 3*j+2*D-1 ∧ 2*s+4 ≤ r ∧ 2*D-1 ≤ j ∧ j%4 = 0 := by
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

theorem suffixSlack (S R s n r K e c : Int)
    (hR : 3*S+1 ≤ R) (hs : 4*R+12 ≤ s)
    (hr : 3*r = n-1-2*s) (hK : K = r+s-R) (he : 1 ≤ e)
    (hc : 3*c ≤ n-e) : S+4 ≤ K-c := by omega

theorem lowLaneCapacity (D j K W c h : Int)
    (hW : 1 ≤ W) (hD : 2*W+1 ≤ D) (hj : 2*D-1 ≤ j)
    (hK : K = 3*j+2*D-1) (hc : c+h ≤ 8*W+1) :
    6*W ≤ D+j ∧ c+h < K := by
  constructor <;> omega

theorem translateRange (n R H x W : Int)
    (hH : H = 3*n-2*R) (hx : 1 ≤ x ∧ x ≤ 2*(n-R)-W)
    (hW : 1 ≤ W) : n < n+x+W ∧ n+x+W ≤ H := by omega

theorem translateAvoidsReflection (n R U x y W : Int)
    (hR : 0 ≤ R) (hU : U < R) (hx : n < x) (hy : 1 ≤ y) (hW : 1 ≤ W) :
    n+x+W ≠ (3*n-2*R+U)-(n+y) := by omega

theorem thresholds (e d S R n : Int)
    (he : e ≤ 2*d+4) (hS : S ≤ 63*e+31) (hR : R ≤ 3*S+4)
    (hn : 44982*d+102601 ≤ n) :
    22491*e+12637 ≤ n ∧ 119*R+1094 ≤ n := by
  constructor <;> omega

end CactusThree
