import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-! # Necessity of Frasser's three conditions for geodetic subdivisions of the Petersen graph
(arXiv:2202.10663, section 3.A, first statement.) Main theorem: `GeodeticPetersen.necessity`. Single-file version of
https://github.com/mrigankswork/geodetic-petersen-necessity (MIT licence). -/

/-! The Petersen graph, its subdivisions, and geodetic graphs (narrow imports keep memory low). -/

namespace GeodeticPetersen
open SimpleGraph

/-- The 15 edges of the Petersen graph. `petersen_eq_kneser` (in `NecMain.lean`) checks that this is the Kneser graph `K(5,2)`. -/
def ends : Fin 15 → Fin 10 × Fin 10 :=
  ![(0,7),(0,8),(0,9),(1,5),(1,6),(1,9),(2,4),(2,6),(2,8),(3,4),(3,5),(3,7),(4,9),(5,8),(6,7)]

/-- Vertices of the subdivision in which edge `e` receives `x e` new vertices (so it has length `x e + 1`). -/
abbrev SV (x : Fin 15 → ℕ) := Fin 10 ⊕ (Σ e : Fin 15, Fin (x e))

/-- The point at position `i` on the path replacing the edge `e`; positions `0` and `x e + 1` are the two ends. -/
def pt (x : Fin 15 → ℕ) (e : Fin 15) (i : ℕ) : SV x :=
  if i = 0 then .inl (ends e).1 else if h : i - 1 < x e then .inr ⟨e, ⟨i - 1, h⟩⟩ else .inl (ends e).2

/-- The graph obtained from the Petersen graph by replacing each edge `e` by a path with `x e + 1` edges. -/
def Sub (x : Fin 15 → ℕ) : SimpleGraph (SV x) :=
  SimpleGraph.fromRel fun u v => ∃ e, ∃ i ≤ x e, u = pt x e i ∧ v = pt x e (i + 1)

/-- Every two vertices are joined by exactly one shortest walk (in particular the graph is connected). -/
def Geodetic {V : Type*} (G : SimpleGraph V) : Prop := ∀ u v, ∃! p : G.Walk u v, p.length = G.dist u v

/-! ## Adjacency as neighbour lists -/

variable {x : Fin 15 → ℕ}

def nbrs (x : Fin 15 → ℕ) : SV x → List (SV x)
  | .inl v => (List.finRange 15).flatMap fun e =>
      (if (ends e).1 = v then [pt x e 1] else []) ++ (if (ends e).2 = v then [pt x e (x e)] else [])
  | .inr ⟨e, i⟩ => [pt x e i, pt x e (i + 2)]

lemma pt_zero (e) : pt x e 0 = .inl (ends e).1 := rfl
lemma pt_last (e) : pt x e (x e + 1) = .inl (ends e).2 := by simp [pt]
lemma pt_mid (e) (i : Fin (x e)) : pt x e (i + 1) = .inr ⟨e, i⟩ := by simp [pt]

lemma pt_ne (e) (i : ℕ) (hi : i ≤ x e) : pt x e i ≠ pt x e (i + 1) := by
  have hne : ∀ e, (ends e).1 ≠ (ends e).2 := by decide
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [pt_zero]
    rcases Nat.eq_zero_or_pos (x e) with h0 | h0
    · have := pt_last (x := x) e
      rw [h0] at this; rw [this]; simpa using hne e
    · rw [pt_mid e ⟨0, h0⟩]; simp
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [pt_mid e ⟨j, by omega⟩]
    by_cases h2 : j + 1 < x e
    · rw [pt_mid e ⟨j + 1, h2⟩]; simp
    · have : j + 1 = x e := by omega
      rw [this, pt_last]; simp

lemma adj_iff (u w : SV x) : (Sub x).Adj u w ↔ w ∈ nbrs x u := by
  rw [Sub, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨e, i, hi, rfl, rfl⟩ | ⟨e, i, hi, rfl, rfl⟩⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h
      · rw [pt_zero]; simp only [nbrs, List.mem_flatMap]
        exact ⟨e, List.mem_finRange e, by simp⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [pt_mid e ⟨j, by omega⟩]; simp [nbrs]
    · rcases Nat.lt_or_ge i (x e) with h | h
      · rw [pt_mid e ⟨i, h⟩]; simp [nbrs]
      · obtain rfl : i = x e := by omega
        rw [pt_last]; simp only [nbrs, List.mem_flatMap]
        exact ⟨e, List.mem_finRange e, by simp⟩
  · rcases u with v | ⟨e, i⟩
    · simp only [nbrs, List.mem_flatMap, List.mem_append]
      rintro ⟨e, -, h | h⟩
      · split_ifs at h with hv
        · simp only [List.mem_singleton] at h
          subst hv h
          exact ⟨pt_ne e 0 (by omega), Or.inl ⟨e, 0, by omega, rfl, rfl⟩⟩
        · simp at h
      · split_ifs at h with hv
        · simp only [List.mem_singleton] at h
          subst hv h
          rw [← pt_last e]
          exact ⟨(pt_ne e _ le_rfl).symm, Or.inr ⟨e, x e, le_rfl, rfl, rfl⟩⟩
        · simp at h
    · simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false]
      have hi := i.2
      rw [← pt_mid e i]
      rintro (rfl | rfl)
      · exact ⟨(pt_ne e _ (by omega)).symm, Or.inr ⟨e, i, by omega, rfl, rfl⟩⟩
      · exact ⟨pt_ne e _ (by omega), Or.inl ⟨e, i + 1, by omega, rfl, rfl⟩⟩

end GeodeticPetersen

/-! Necessity of the three conditions of Frasser (arXiv:2202.10663, section 3.A) for subdivisions of the Petersen graph. -/

namespace GeodeticPetersen
open SimpleGraph

/-! ## Statement -/

/-- Adjacency in the Petersen graph. -/
def PA (u v : Fin 10) : Prop := ∃ e, ends e = (u, v) ∨ ends e = (v, u)

/-- Bit table of the adjacency, used only to decide `PA` cheaply. -/
def paTab (u v : Fin 10) : Bool := Nat.testBit 0x4c251248642a0c2c15098380 (10 * u.val + v.val)

lemma paTab_iff : ∀ u v, paTab u v = true ↔ ∃ e, ends e = (u, v) ∨ ends e = (v, u) := by decide +kernel

instance : DecidableRel PA := fun u v => decidable_of_iff (paTab u v = true) (paTab_iff u v)

/-- Number of edges of the segment joining the nodes `u` and `v` (0 if there is none). -/
def seg (x : Fin 15 → ℕ) (u v : Fin 10) : ℕ := ∑ e, if ends e = (u, v) ∨ ends e = (v, u) then x e + 1 else 0

/-- `c 0, c 1, …, c (n-1)` are the nodes of a cycle with `n` segments. -/
def IsCyc {n : ℕ} [NeZero n] (c : Fin n → Fin 10) : Prop := Function.Injective c ∧ ∀ i, PA (c i) (c (i + 1))

/-- The length of that cycle. -/
def cycLen (x : Fin 15 → ℕ) {n : ℕ} [NeZero n] (c : Fin n → Fin 10) : ℕ := ∑ i, seg x (c i) (c (i + 1))

/-- (1) Each path composed of two successive segments is a geodesic. -/
def Cond1 (x : Fin 15 → ℕ) : Prop := ∀ u v w, PA u v → PA v w → u ≠ w →
  (Sub x).dist (.inl u) (.inl w) = seg x u v + seg x v w

/-- (2) Each cycle containing five segments has odd length. -/
def Cond2 (x : Fin 15 → ℕ) : Prop := ∀ c : Fin 5 → Fin 10, IsCyc c → Odd (cycLen x c)

/-- (3) All cycles containing six segments have equal length. -/
def Cond3 (x : Fin 15 → ℕ) : Prop := ∀ c c' : Fin 6 → Fin 10, IsCyc c → IsCyc c' → cycLen x c = cycLen x c'

/-- The necessity conjecture for the Petersen graph. -/
def Necessity : Prop := ∀ x : Fin 15 → ℕ, Geodetic (Sub x) → Cond1 x ∧ Cond2 x ∧ Cond3 x

/-! ## Segments -/

variable {x : Fin 15 → ℕ}

lemma edge_unique : ∀ e e' : Fin 15, (ends e = ends e' ∨ ends e = (ends e').swap) → e = e' := by decide

lemma seg_eq {e : Fin 15} {u v : Fin 10} (h : ends e = (u, v) ∨ ends e = (v, u)) : seg x u v = x e + 1 := by
  unfold seg
  rw [Finset.sum_eq_single e]
  · rw [if_pos h]
  · intro b _ hb
    rw [if_neg]
    intro hb'
    apply hb
    apply edge_unique
    rcases h with h | h <;> rcases hb' with h' | h' <;> rw [h, h'] <;> simp
  · simp

lemma seg_comm (u v : Fin 10) : seg x u v = seg x v u := by
  unfold seg; exact Finset.sum_congr rfl fun e _ => by simp only [or_comm]

/-! ## Distances along a segment -/

lemma step_adj (e) {i : ℕ} (hi : i ≤ x e) : (Sub x).Adj (pt x e i) (pt x e (i + 1)) := by
  rw [Sub, SimpleGraph.fromRel_adj]
  exact ⟨pt_ne e i hi, Or.inl ⟨e, i, hi, rfl, rfl⟩⟩

lemma adj_le {V : Type*} {G : SimpleGraph V} (hG : Geodetic G) {a b : V} (h : G.Adj a b) (y : V) :
    G.dist a y ≤ G.dist b y + 1 := by
  obtain ⟨p, hp, -⟩ := hG b y
  have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h p)
  simpa [hp] using this

lemma closer_exists {V : Type*} {G : SimpleGraph V} (hG : Geodetic G) {p y : V} (h : p ≠ y) :
    ∃ w, G.Adj p w ∧ G.dist w y + 1 = G.dist p y := by
  obtain ⟨q, hq, -⟩ := hG p y
  cases q with
  | nil => exact absurd rfl h
  | @cons _ w _ ha q =>
    refine ⟨w, ha, ?_⟩
    have h1 := SimpleGraph.dist_le q
    have h2 := adj_le hG ha y
    simp only [SimpleGraph.Walk.length_cons] at hq
    omega

lemma closer_unique {V : Type*} {G : SimpleGraph V} (hG : Geodetic G) {p y a b : V} (ha : G.Adj p a) (hb : G.Adj p b)
    (h1 : G.dist a y + 1 = G.dist p y) (h2 : G.dist b y + 1 = G.dist p y) : a = b := by
  obtain ⟨qa, hqa, -⟩ := hG a y
  obtain ⟨qb, hqb, -⟩ := hG b y
  have := (hG p y).unique (y₁ := .cons ha qa) (y₂ := .cons hb qb) (by simp [hqa, h1]) (by simp [hqb, h2])
  simpa using congrArg (fun w => w.getVert 1) this

/-- The shape of a distance function along a path of length `L` all of whose inner points have one closer neighbour. -/
lemma shape (g : ℕ → ℕ) (L : ℕ) (hL : 1 ≤ L) (h1 : ∀ i < L, g (i + 1) ≤ g i + 1 ∧ g i ≤ g (i + 1) + 1)
    (h2 : ∀ i, i + 1 < L → (g i + 1 = g (i + 1) ∨ g (i + 2) + 1 = g (i + 1)) ∧
      ¬ (g i + 1 = g (i + 1) ∧ g (i + 2) + 1 = g (i + 1))) :
    (∀ i ≤ L, g i = g 0 + i) ∨ (∀ i ≤ L, g i + i = g 0) ∨
    ∃ a < L, (∀ i ≤ a, g i = g 0 + i) ∧ ∀ i, a < i → i ≤ L → g i + i = g 0 + 2 * a + 1 := by
  have down : ∀ a < L, g (a + 1) ≤ g a → ∀ i, a < i → i ≤ L → g i + i = g (a + 1) + (a + 1) := by
    intro a ha hle i hai hiL
    obtain ⟨k, rfl⟩ : ∃ k, i = a + 1 + k := ⟨i - (a + 1), by omega⟩
    have key : ∀ k, a + 1 + k ≤ L → g (a + 1 + k) + (a + 1 + k) = g (a + 1) + (a + 1) ∧ g (a + 1 + k) ≤ g (a + k) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨rfl, hle⟩
      | succ k ih =>
        intro hk
        obtain ⟨e1, e2⟩ := ih (by omega)
        have := (h2 (a + k) (by omega)).1
        rw [show a + k + 1 = a + 1 + k by ring, show a + k + 2 = a + 1 + (k + 1) by ring] at this
        rw [show a + (k + 1) = a + 1 + k by ring]
        constructor <;> omega
    exact (key k (by omega)).1
  by_cases hall : ∀ i ≤ L, g i = g 0 + i
  · exact Or.inl hall
  right
  push Not at hall
  classical
  obtain ⟨hbL, hb⟩ := Nat.find_spec hall
  set b := Nat.find hall with hbdef
  have hmin : ∀ i < b, g i = g 0 + i := fun i hi => by
    by_contra hne
    exact Nat.find_min hall hi ⟨by omega, hne⟩
  have hb0 : b ≠ 0 := fun h => by rw [h] at hb; simp at hb
  obtain ⟨a, hab⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  rw [hab] at hb hbL hmin
  have hga := hmin a (by omega)
  have hs := h1 a (by omega)
  have hd := down a (by omega) (by omega)
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · rcases Nat.lt_or_ge (g 1) (g 0) with hlt | hge
    · left
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rfl
      · have := hd i hi0 hi; simp only [zero_add] at this hs; omega
    · right
      refine ⟨0, by omega, fun i hi => by rw [Nat.le_zero.1 hi]; rfl, fun i hi hiL => ?_⟩
      have := hd i hi hiL; simp only [zero_add] at this hs hb; omega
  · right
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have h3 := (h2 c (by omega)).2
    have hgc := hmin c (by omega)
    refine ⟨c + 1, by omega, fun i hi => hmin i (by omega), fun i hi hiL => ?_⟩
    have := hd i hi hiL
    rw [show c + 1 + 1 = c + 2 by ring] at *
    omega

end GeodeticPetersen

/-! From unique geodesics in the subdivided graph to facts about the ten nodes: lemma (P), lemma (*), next hops. -/

namespace GeodeticPetersen
open SimpleGraph

variable {x : Fin 15 → ℕ}

/-- `y` is not an inner point of the segment `e`. -/
def Out (x : Fin 15 → ℕ) (e : Fin 15) (y : SV x) : Prop := ∀ k : Fin (x e), y ≠ .inr ⟨e, k⟩

lemma out_inl (e) (s : Fin 10) : Out x e (.inl s) := fun k => by simp

lemma ends_ne : ∀ e, (ends e).1 ≠ (ends e).2 := by decide

lemma pt_cases (e) (i : ℕ) : (∃ s, pt x e i = .inl s) ∨ ∃ k, pt x e i = .inr ⟨e, k⟩ := by
  unfold pt
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

lemma out_pt {e f : Fin 15} (h : e ≠ f) (i : ℕ) : Out x f (pt x e i) := by
  intro k hk
  rcases pt_cases (x := x) e i with ⟨s, hs⟩ | ⟨k', hk'⟩
  · rw [hs] at hk; simp at hk
  · rw [hk'] at hk
    simp only [Sum.inr.injEq, Sigma.mk.injEq] at hk
    exact h hk.1

lemma pt_ne2 (e) (i : ℕ) (hi : i + 1 ≤ x e) : pt x e i ≠ pt x e (i + 2) := by
  have h2 : pt x e (i + 2) = .inl (ends e).2 ∨ ∃ h : i + 1 < x e, pt x e (i + 2) = .inr ⟨e, ⟨i + 1, h⟩⟩ := by
    rcases Nat.lt_or_ge (i + 1) (x e) with h | h
    · exact Or.inr ⟨h, pt_mid e ⟨i + 1, h⟩⟩
    · left; rw [show i + 2 = x e + 1 by omega]; exact pt_last e
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [pt_zero]
    rcases h2 with h2 | ⟨_, h2⟩ <;> rw [h2]
    · simpa using ends_ne e
    · simp
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [pt_mid e ⟨j, by omega⟩]
    rcases h2 with h2 | ⟨_, h2⟩ <;> rw [h2]
    · simp
    · simp; omega

lemma seg_shape (hG : Geodetic (Sub x)) (e : Fin 15) (y : SV x) (hy : Out x e y) :
    (∀ i ≤ x e + 1, (Sub x).dist (pt x e i) y = (Sub x).dist (pt x e 0) y + i) ∨
    (∀ i ≤ x e + 1, (Sub x).dist (pt x e i) y + i = (Sub x).dist (pt x e 0) y) ∨
    ∃ a < x e + 1, (∀ i ≤ a, (Sub x).dist (pt x e i) y = (Sub x).dist (pt x e 0) y + i) ∧
      ∀ i, a < i → i ≤ x e + 1 → (Sub x).dist (pt x e i) y + i = (Sub x).dist (pt x e 0) y + 2 * a + 1 := by
  refine shape (fun i => (Sub x).dist (pt x e i) y) (x e + 1) (by omega) ?_ ?_
  · intro i hi
    have ha := step_adj (x := x) e (i := i) (by omega)
    exact ⟨adj_le hG ha.symm y, adj_le hG ha y⟩
  · intro i hi
    have hp : pt x e (i + 1) = .inr ⟨e, ⟨i, by omega⟩⟩ := pt_mid e ⟨i, by omega⟩
    have hne : pt x e (i + 1) ≠ y := fun h => hy ⟨i, by omega⟩ (by rw [← h, hp])
    have h1 := step_adj (x := x) e (i := i) (by omega)
    have h2 := step_adj (x := x) e (i := i + 1) (by omega)
    constructor
    · obtain ⟨w, hw, hd⟩ := closer_exists hG hne
      rw [adj_iff, hp] at hw
      simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Or.inl hd
      · exact Or.inr hd
    · rintro ⟨e1, e2⟩
      exact pt_ne2 e i (by omega) (closer_unique hG h1.symm h2 e1 e2)

/-- Lemma (P), for an arbitrary point `y` that is not inside the segment. -/
lemma tri_out (hG : Geodetic (Sub x)) (e : Fin 15) (y : SV x) (hy : Out x e y) {a b : Fin 10}
    (h : ends e = (a, b) ∨ ends e = (b, a)) :
    (Sub x).dist (.inl b) y = (Sub x).dist (.inl a) y + (x e + 1) ∨
    (Sub x).dist (.inl a) y = (Sub x).dist (.inl b) y + (x e + 1) ∨
    ((x e + 1 + (Sub x).dist (.inl a) y + (Sub x).dist (.inl b) y) % 2 = 1 ∧
      (Sub x).dist (.inl b) y < (Sub x).dist (.inl a) y + (x e + 1) ∧
      (Sub x).dist (.inl a) y < (Sub x).dist (.inl b) y + (x e + 1)) := by
  have key : ∀ A B : ℕ, A = (Sub x).dist (pt x e 0) y → B = (Sub x).dist (pt x e (x e + 1)) y →
      (B = A + (x e + 1) ∨ A = B + (x e + 1) ∨
        ((x e + 1 + A + B) % 2 = 1 ∧ B < A + (x e + 1) ∧ A < B + (x e + 1))) := by
    rintro A B rfl rfl
    rcases seg_shape hG e y hy with h | h | ⟨a, ha, -, h⟩
    · exact Or.inl (h _ le_rfl)
    · exact Or.inr (Or.inl (h _ le_rfl).symm)
    · have := h (x e + 1) ha le_rfl; omega
  rw [pt_zero, pt_last] at key
  rcases h with h | h
  · have := key _ _ rfl rfl; rw [h] at this; exact this
  · have := key _ _ rfl rfl; rw [h] at this
    rcases this with h | h | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨by simp only at h1; omega, h3, h2⟩)

/-- The distance between two nodes. -/
noncomputable def D (x : Fin 15 → ℕ) (s t : Fin 10) : ℕ := (Sub x).dist (.inl s) (.inl t)

/-- The neighbour of `s` on the segment towards `w` is closer to `t` if the segment starts a geodesic. -/
lemma first_step (hG : Geodetic (Sub x)) {e : Fin 15} {s w t : Fin 10} (h : ends e = (s, w) ∨ ends e = (w, s))
    (hd : D x s t = x e + 1 + D x w t) :
    ∃ p, (Sub x).Adj (.inl s) p ∧ (Sub x).dist p (.inl t) + 1 = (Sub x).dist (.inl s) (.inl t) ∧
      (p = .inl w ∨ ∃ k, p = .inr ⟨e, k⟩) := by
  have hs := seg_shape hG e (.inl t) (out_inl e t)
  have e0 : pt x e 0 = .inl (ends e).1 := pt_zero e
  have e1 : pt x e (x e + 1) = .inl (ends e).2 := pt_last e
  unfold D at hd
  rcases h with h | h <;> rw [h] at e0 e1 <;> simp only at e0 e1
  · refine ⟨pt x e 1, ?_, ?_, ?_⟩
    · have := step_adj (x := x) e (i := 0) (by omega); rwa [e0] at this
    · rcases hs with hs | hs | ⟨a, ha, -, hs⟩
      · have := hs _ le_rfl; rw [e0, e1] at this; omega
      · have := hs 1 (by omega); rwa [e0] at this
      · have := hs _ ha le_rfl; rw [e0, e1] at this; omega
    · rcases Nat.eq_zero_or_pos (x e) with h0 | h0
      · left; rw [h0] at e1; exact e1
      · exact Or.inr ⟨⟨0, h0⟩, pt_mid e ⟨0, h0⟩⟩
  · refine ⟨pt x e (x e), ?_, ?_, ?_⟩
    · have := step_adj (x := x) e (i := x e) le_rfl; rw [e1] at this; exact this.symm
    · rcases hs with hs | hs | ⟨a, ha, -, hs⟩
      · have h1 := hs _ le_rfl; have h2 := hs (x e) (by omega); rw [e1] at h1; rw [e0] at h1 h2; omega
      · have h1 := hs _ le_rfl; rw [e1, e0] at h1; omega
      · have h1 := hs _ ha le_rfl; rw [e0, e1] at h1; omega
    · rcases Nat.eq_zero_or_pos (x e) with h0 | h0
      · left; rw [h0]; exact e0
      · right
        obtain ⟨j, hj⟩ : ∃ j, x e = j + 1 := ⟨x e - 1, by omega⟩
        refine ⟨⟨j, by omega⟩, ?_⟩
        have := pt_mid (x := x) e ⟨j, by omega⟩
        simp only at this
        rw [← this, ← hj]

lemma D_uniq (hG : Geodetic (Sub x)) {s t w w' : Fin 10} (h : PA s w) (h' : PA s w')
    (hd : D x s t = seg x s w + D x w t) (hd' : D x s t = seg x s w' + D x w' t) : w = w' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  rw [seg_eq he] at hd
  rw [seg_eq he'] at hd'
  obtain ⟨p, p1, p2, p3⟩ := first_step hG he hd
  obtain ⟨q, q1, q2, q3⟩ := first_step hG he' hd'
  have hpq := closer_unique hG p1 q1 p2 q2
  have hne := ends_ne e
  rcases p3 with rfl | ⟨k, rfl⟩ <;> rcases q3 with rfl | ⟨k', rfl⟩
  · simpa using hpq
  · simp at hpq
  · simp at hpq
  · simp only [Sum.inr.injEq, Sigma.mk.injEq] at hpq
    obtain ⟨rfl, -⟩ := hpq
    rcases he with he | he <;> rcases he' with he' | he' <;> rw [he] at he' hne <;>
      simp only [Prod.mk.injEq] at he' hne
    · exact he'.2
    · exact absurd he'.2.symm hne
    · exact absurd he'.1 hne
    · exact he'.1

lemma D_hop (hG : Geodetic (Sub x)) {s t : Fin 10} (h : s ≠ t) : ∃ w, PA s w ∧ D x s t = seg x s w + D x w t := by
  obtain ⟨p, hp, hd⟩ := closer_exists hG (p := (.inl s : SV x)) (y := .inl t) (by simpa using h)
  rw [adj_iff] at hp
  simp only [nbrs, List.mem_flatMap, List.mem_append] at hp
  obtain ⟨e, -, hp | hp⟩ := hp
  · split_ifs at hp with hs
    · simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨(ends e).2, ⟨e, Or.inl (by rw [← hs])⟩, ?_⟩
      rw [seg_eq (e := e) (Or.inl (by rw [← hs]))]
      have e0 : pt x e 0 = .inl s := by rw [pt_zero, hs]
      have e1 := pt_last (x := x) e
      rcases seg_shape hG e (.inl t) (out_inl e t) with h | h | ⟨a, ha, ha1, ha2⟩
      · have := h 1 (by omega); rw [e0] at this; omega
      · have := h _ le_rfl; rw [e0, e1] at this; unfold D; omega
      · rcases Nat.eq_zero_or_pos a with rfl | h0
        · have := ha2 1 (by omega) (by omega); rw [e0] at this; omega
        · have := ha1 1 h0; rw [e0] at this; omega
    · simp at hp
  · split_ifs at hp with hs
    · simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨(ends e).1, ⟨e, Or.inr (by rw [← hs])⟩, ?_⟩
      rw [seg_eq (e := e) (Or.inr (by rw [← hs]))]
      have e0 := pt_zero (x := x) e
      have e1 : pt x e (x e + 1) = .inl s := by rw [pt_last, hs]
      rcases seg_shape hG e (.inl t) (out_inl e t) with h | h | ⟨a, ha, ha1, ha2⟩
      · have := h _ le_rfl; rw [e0, e1] at this; unfold D; omega
      · have h1 := h _ le_rfl; have h2 := h (x e) (by omega); rw [e1] at h1; omega
      · have h1 := ha2 _ ha le_rfl; rw [e1] at h1
        rcases Nat.lt_or_ge a (x e) with h0 | h0
        · have := ha2 (x e) h0 (by omega); omega
        · obtain rfl : a = x e := by omega
          have := ha1 _ le_rfl; omega
    · simp at hp

/-- The contradiction behind lemma (*): a point of `e` leaving towards opposite ends for the two ends of `f`. -/
lemma star_core (hG : Geodetic (Sub x)) {e f : Fin 15} (hef : e ≠ f) {i : ℕ} (hi : i + 1 ≤ x e) {α β : Fin 10}
    (hf : ends f = (α, β) ∨ ends f = (β, α))
    (h1 : (Sub x).dist (pt x e i) (.inl α) + 1 = (Sub x).dist (pt x e (i + 1)) (.inl α))
    (h2 : (Sub x).dist (pt x e (i + 2)) (.inl β) + 1 = (Sub x).dist (pt x e (i + 1)) (.inl β))
    (hpar : (x f + 1 + (Sub x).dist (pt x e (i + 1)) (.inl α) + (Sub x).dist (pt x e (i + 1)) (.inl β)) % 2 = 0) :
    False := by
  have a1 := step_adj (x := x) e (i := i) (by omega)
  have a2 : (Sub x).Adj (pt x e (i + 1)) (pt x e (i + 2)) := step_adj (x := x) e (i := i + 1) (by omega)
  have t0 := tri_out hG f _ (out_pt (x := x) hef (i + 1)) hf
  have t1 := tri_out hG f _ (out_pt (x := x) hef i) hf
  have t2 := tri_out hG f _ (out_pt (x := x) hef (i + 2)) hf
  simp only [SimpleGraph.dist_comm (u := (Sum.inl _ : SV x))] at t0 t1 t2
  have b1 := adj_le hG a1.symm (.inl β)
  have b2 := adj_le hG a2 (.inl α)
  apply pt_ne2 (x := x) e i hi
  rcases t0 with t0 | t0 | t0
  · exact closer_unique hG a1.symm a2 (y := .inl β) (by omega) h2
  · exact closer_unique hG a1.symm a2 (y := .inl α) h1 (by omega)
  · omega

lemma star_e (hG : Geodetic (Sub x)) {e f : Fin 15} (hef : e ≠ f) {u v w z : Fin 10}
    (he : ends e = (u, v)) (hf : ends f = (w, z) ∨ ends f = (z, w))
    (hw : ¬ (D x w v = D x w u + (x e + 1) ∨ D x w u = D x w v + (x e + 1)))
    (hz : ¬ (D x z v = D x z u + (x e + 1) ∨ D x z u = D x z v + (x e + 1)))
    (hu : ¬ (D x u z = D x u w + (x f + 1) ∨ D x u w = D x u z + (x f + 1))) :
    D x u w + D x v z = D x u z + D x v w := by
  have e0 : pt x e 0 = .inl u := by rw [pt_zero, he]
  have e1 : pt x e (x e + 1) = .inl v := by rw [pt_last, he]
  have tu := tri_out hG f (.inl u) (out_inl f u) hf
  unfold D at *
  simp only [SimpleGraph.dist_comm (u := (Sum.inl w : SV x)), SimpleGraph.dist_comm (u := (Sum.inl z : SV x))] at *
  have sw := seg_shape hG e (.inl w) (out_inl e w)
  have sz := seg_shape hG e (.inl z) (out_inl e z)
  rw [e0] at sw sz
  rcases sw with sw | sw | ⟨a, ha, a1, a2⟩
  · have := sw _ le_rfl; rw [e1] at this; exact absurd (Or.inl this) hw
  · have := sw _ le_rfl; rw [e1] at this; exact absurd (Or.inr this.symm) hw
  rcases sz with sz | sz | ⟨b, hb, b1, b2⟩
  · have := sz _ le_rfl; rw [e1] at this; exact absurd (Or.inl this) hz
  · have := sz _ le_rfl; rw [e1] at this; exact absurd (Or.inr this.symm) hz
  have aL := a2 _ ha le_rfl
  have bL := b2 _ hb le_rfl
  rw [e1] at aL bL
  have htu : (x f + 1 + (Sub x).dist (.inl u) (.inl w) + (Sub x).dist (.inl u) (.inl z)) % 2 = 1 := by
    rcases tu with h | h | h
    · exact absurd (Or.inl h) hu
    · exact absurd (Or.inr h) hu
    · exact h.1
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exfalso
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have p1 := b1 c (by omega); have p2 := b1 (c + 1) le_rfl
    have q1 := a2 (c + 1) hab (by omega); have q2 := a2 (c + 2) (by omega) (by omega)
    exact star_core hG hef (i := c) (by omega) (hf.symm) (by omega) (by omega) (by omega)
  · subst hab; omega
  · exfalso
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have p1 := a1 c (by omega); have p2 := a1 (c + 1) le_rfl
    have q1 := b2 (c + 1) hab (by omega); have q2 := b2 (c + 2) (by omega) (by omega)
    exact star_core hG hef (i := c) (by omega) hf (by omega) (by omega) (by omega)

end GeodeticPetersen

/-! The facts about the ten nodes as a structure. -/

namespace GeodeticPetersen

/-- `uv` lies on a geodesic from `s` to one of `u`, `v`. -/
def T (l D : Fin 10 → Fin 10 → ℕ) (s u v : Fin 10) : Prop := D s v = D s u + l u v ∨ D s u = D s v + l u v
instance (l D s u v) : Decidable (T l D s u v) := by unfold T; infer_instance

structure Sys (l D : Fin 10 → Fin 10 → ℕ) : Prop where
  lsymm : ∀ u v, l u v = l v u
  lpos : ∀ u v, PA u v → 1 ≤ l u v
  dsymm : ∀ u v, D u v = D v u
  d0 : ∀ u, D u u = 0
  dpos : ∀ u v, D u v = 0 → u = v
  tr : ∀ u v w, D u w ≤ D u v + D v w
  tri : ∀ s u v, PA u v → D s v = D s u + l u v ∨ D s u = D s v + l u v ∨
    ((l u v + D s u + D s v) % 2 = 1 ∧ D s v < D s u + l u v ∧ D s u < D s v + l u v)
  hop : ∀ s t, s ≠ t → ∃ w, PA s w ∧ D s t = l s w + D w t
  uniq : ∀ s t w w', PA s w → PA s w' → D s t = l s w + D w t → D s t = l s w' + D w' t → w = w'
  star : ∀ u v w z, PA u v → PA w z → ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w)) → ¬ T l D w u v → ¬ T l D z u v →
    ¬ T l D u w z → D u w + D v z = D u z + D v w

lemma PA_symm {u v : Fin 10} (h : PA u v) : PA v u := by
  obtain ⟨e, h⟩ := h; exact ⟨e, h.symm⟩

lemma PA_irrefl : ∀ u, ¬ PA u u := by decide
lemma PA_ne {u v : Fin 10} (h : PA u v) : u ≠ v := fun e => PA_irrefl v (e ▸ h)

theorem sys {x : Fin 15 → ℕ} (hG : Geodetic (Sub x)) : Sys (seg x) (D x) where
  lsymm := seg_comm
  lpos := fun u v ⟨e, h⟩ => by rw [seg_eq h]; omega
  dsymm := fun u v => SimpleGraph.dist_comm
  d0 := fun u => SimpleGraph.dist_self
  dpos := fun u v h => by
    by_contra hne
    obtain ⟨w, hw, hd⟩ := D_hop hG hne
    obtain ⟨e, he⟩ := hw
    rw [seg_eq he] at hd; omega
  tr := fun u v w => by
    obtain ⟨p, hp, -⟩ := hG (.inl u) (.inl v)
    obtain ⟨q, hq, -⟩ := hG (.inl v) (.inl w)
    have := SimpleGraph.dist_le (p.append q)
    simpa [D, hp, hq] using this
  tri := fun s u v ⟨e, h⟩ => by
    have := tri_out hG e (.inl s) (out_inl e s) h
    simp only [SimpleGraph.dist_comm (v := (Sum.inl s : SV x))] at this
    rw [seg_eq h]; exact this
  hop := fun s t h => D_hop hG h
  uniq := fun s t w w' h h' => D_uniq hG h h'
  star := fun u v w z ⟨e, he⟩ ⟨f, hf⟩ hne hw hz hu => by
    have hef : e ≠ f := by
      rintro rfl
      apply hne
      rcases he with he | he <;> rcases hf with hf | hf <;> rw [he] at hf <;> simp only [Prod.mk.injEq] at hf
      · exact Or.inl hf
      · exact Or.inr hf
      · exact Or.inr ⟨hf.2, hf.1⟩
      · exact Or.inl ⟨hf.2, hf.1⟩
    unfold T at hw hz hu
    rw [seg_eq he] at hw hz
    rw [seg_eq hf] at hu
    rcases he with he | he
    · exact star_e hG hef he hf hw hz hu
    · have hu' : ¬ (D x v z = D x v w + (x f + 1) ∨ D x v w = D x v z + (x f + 1)) := by
        have c1 := tri_out hG e (.inl w) (out_inl e w) (Or.inr he)
        have c2 := tri_out hG e (.inl z) (out_inl e z) (Or.inr he)
        have c3 := tri_out hG f (.inl u) (out_inl f u) hf
        simp only [SimpleGraph.dist_comm (u := (Sum.inl u : SV x)), SimpleGraph.dist_comm (u := (Sum.inl v : SV x)),
          D] at *
        omega
      have := star_e hG hef he hf (fun h => hw h.symm) (fun h => hz h.symm) hu'
      omega

end GeodeticPetersen

/-! Lemma (A): every segment is a geodesic. -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ}

lemma exists_third : ∀ u v p : Fin 10, ∃ y, PA u y ∧ y ≠ v ∧ y ≠ p := by decide +kernel

lemma path_avoid : ∀ u v y : Fin 10, PA u v → PA u y → y ≠ v →
    ∃ a b, PA y a ∧ PA a b ∧ PA b v ∧ a ≠ u ∧ b ≠ u := by decide +kernel

/-- Points on the geodesic from `u` to `v` are determined by their distance from `u`. -/
lemma Sys.on_path (S : Sys l D) (v : Fin 10) : ∀ n u c c', D u c = n → D u c' = n → D u c + D c v = D u v →
    D u c' + D c' v = D u v → c = c' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u c c' h1 h2 h3 h4
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [← S.dpos _ _ h1, ← S.dpos _ _ h2]
    · have hc : u ≠ c := fun h => by rw [h, S.d0] at h1; omega
      have hc' : u ≠ c' := fun h => by rw [h, S.d0] at h2; omega
      obtain ⟨w, hw, e1⟩ := S.hop u c hc
      obtain ⟨w', hw', e2⟩ := S.hop u c' hc'
      have t1 := S.tr w c v
      have t2 := S.tr w' c' v
      have t3 := S.tr u w v
      have t4 := S.tr u w' v
      have t5 := S.tri u u w hw
      have t6 := S.tri u u w' hw'
      rw [S.d0] at t5 t6
      have p1 := S.lpos _ _ hw
      have hww : w = w' := S.uniq u v w w' hw hw' (by omega) (by omega)
      subst hww
      exact ih (n - l u w) (by omega) w c c' (by omega) (by omega) (by omega) (by omega)

/-- Lemma (A): every segment is a geodesic. -/
lemma Sys.edge (S : Sys l D) {u v : Fin 10} (h : PA u v) : D u v = l u v := by
  have t := S.tri u u v h
  have p := S.lpos u v h
  rw [S.d0] at t
  rcases t with t | t | ⟨-, t, -⟩
  · omega
  · omega
  exfalso
  have hlt : D u v < l u v := by omega
  -- `uv` lies on no geodesic
  have hT : ∀ s, ¬ T l D s u v := by
    intro s hs
    have a := S.tr s u v; have b := S.tr s v u; have c := S.dsymm u v
    unfold T at hs; omega
  have hpar : ∀ s, (l u v + D s u + D s v) % 2 = 1 := by
    intro s
    have := S.tri s u v h; have := hT s; unfold T at this; omega
  -- an edge is seen alike from `u` and from `v`
  have hTT : ∀ w z, PA w z → (T l D u w z ↔ T l D v w z) := by
    intro w z hwz
    have a := S.tri u w z hwz; have b := S.tri v w z hwz
    have c := hpar w; have d := hpar z
    rw [S.dsymm w u, S.dsymm w v] at c
    rw [S.dsymm z u, S.dsymm z v] at d
    unfold T
    constructor <;> intro hh <;> omega
  have hstar : ∀ w z, PA w z → ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w)) → ¬ T l D u w z →
      D u w + D v z = D u z + D v w := fun w z hwz hne hn => S.star u v w z h hwz hne (hT w) (hT z) hn
  -- edges seen in opposite directions lie on the geodesic from `u` to `v`
  have hopp : ∀ n w z, D u w = n → PA w z → D u z = D u w + l w z → D v w = D v z + l w z → D u w + D w v = D u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w z hn hwz e1 e2
      rcases eq_or_ne w u with rfl | hwu
      · rw [S.d0]; omega
      obtain ⟨w', hw', e3⟩ := S.hop w u hwu
      have p1 := S.lpos _ _ hw'
      have s1 := S.dsymm u w; have s2 := S.dsymm u w'; have s3 := S.dsymm v w; have s4 := S.dsymm v w'
      have s5 := S.dsymm v z; have s6 := S.lsymm w w'
      have hTv : T l D v w' w := (hTT w' w (PA_symm hw')).1 (Or.inl (by omega))
      rcases hTv with hTv | hTv
      · have := S.uniq w v w' z hw' hwz (by omega) (by omega)
        subst this; have := S.lpos _ _ hwz; omega
      · have := ih (D u w') (by omega) w' w rfl (PA_symm hw') (by omega) (by omega)
        omega
  -- `h` is constant from `u` along everything that avoids the geodesic
  have hne : u ≠ v := PA_ne h
  have hD0 : D u v ≠ 0 := fun hh => hne (S.dpos _ _ hh)
  obtain ⟨p1, hp1, ep⟩ := S.hop u v hne
  obtain ⟨y, hy, hyv, hyp⟩ := exists_third u v p1
  have duv := S.dsymm u v
  have hyh : D v y = D v u + D u y := by
    by_cases hTu : T l D u u y
    · have hTv := (hTT u y hy).1 hTu
      have := S.lpos _ _ hy
      rcases hTu with hTu | hTu <;> rw [S.d0] at hTu
      · rcases hTv with hTv | hTv
        · omega
        · exact absurd (S.uniq u v y p1 hy hp1 (by rw [S.dsymm y v]; omega) ep) hyp
      · omega
    · have := hstar u y hy (by rintro (⟨-, hh⟩ | ⟨hh, -⟩); exacts [hyv hh.symm, PA_ne hy hh]) hTu
      rw [S.d0] at this; omega
  have hprop : ∀ c c', c ≠ u → PA c c' → D v c = D v u + D u c → D v c' = D v u + D u c' := by
    intro c c' hcu hcc hc
    have hc0 : D u c ≠ 0 := fun hh => hcu (S.dpos _ _ hh).symm
    have hcv : c ≠ v := fun hh => by rw [hh, S.d0] at hc; omega
    have hnot : D u c + D c v ≠ D u v := fun hh => by have := S.dsymm c v; omega
    by_cases hTu : T l D u c c'
    · have hTv := (hTT c c' hcc).1 hTu
      rcases hTu with hTu | hTu <;> rcases hTv with hTv | hTv
      · omega
      · exact absurd (hopp _ c c' rfl hcc hTu hTv) hnot
      · have := hopp _ c' c rfl (PA_symm hcc) (by rw [S.lsymm c' c]; exact hTu) (by rw [S.lsymm c' c]; exact hTv)
        have := S.dsymm c v; have := S.dsymm c' v
        omega
      · omega
    · have := hstar c c' hcc (by rintro (⟨hh, -⟩ | ⟨-, hh⟩); exacts [hcu hh.symm, hcv hh.symm]) hTu
      omega
  obtain ⟨a, b, ha, hb, hbv, hau, hbu⟩ := path_avoid u v y h hy hyv
  have hyu : y ≠ u := (PA_ne hy).symm
  have := hprop b v hbu hbv (hprop a b hau hb (hprop y a hyu ha hyh))
  rw [S.d0] at this
  omega

end GeodeticPetersen

/-! Good turns, the parity rule (R) on 5-cycles, and the labelled Petersen graph around a path with four segments. -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ}

lemma Sys.T_comm (S : Sys l D) {s u v} : T l D s u v ↔ T l D s v u := by
  unfold T; rw [S.lsymm v u]; exact or_comm

/-- Two different neighbours cannot both start the geodesic from `s` to `t`. -/
lemma Sys.no2 (S : Sys l D) {s t w w'} (h : PA s w) (h' : PA s w') (hne : w ≠ w') (e : D s t = l s w + D w t)
    (e' : D s t = l s w' + D w' t) : False := hne (S.uniq s t w w' h h' e e')

lemma Sys.good (S : Sys l D) {a b c} (h1 : PA a b) (h2 : PA b c) (hne : a ≠ c) :
    T l D a b c ↔ D a c = l a b + l b c := by
  have e := S.edge h1
  unfold T
  constructor
  · rintro (h | h)
    · omega
    · exfalso
      refine S.no2 (s := b) (t := a) h2 (PA_symm h1) (Ne.symm hne) ?_ ?_
      · rw [S.dsymm b a, S.dsymm c a, h]; omega
      · rw [S.dsymm b a, S.d0, S.lsymm b a]; omega
  · intro h; left; omega

lemma Sys.good_symm (S : Sys l D) {a b c} (h1 : PA a b) (h2 : PA b c) (hne : a ≠ c) :
    T l D a b c ↔ T l D c b a := by
  rw [S.good h1 h2 hne, S.good (PA_symm h2) (PA_symm h1) hne.symm, S.dsymm c a, S.lsymm c b, S.lsymm b a]
  constructor <;> intro h <;> omega

lemma girth : ∀ s a, PA s a → ∀ b, PA a b → ∀ c, PA b c → ∀ d, PA c d → PA d s →
    s ≠ b ∧ s ≠ c ∧ a ≠ c ∧ a ≠ d ∧ b ≠ d := by decide +kernel

/-- Rule (R): an even 5-cycle has exactly one, an odd 5-cycle zero or two of its three far edges in `T s`. -/
lemma Sys.R5 (S : Sys l D) {s a b c d} (h1 : PA s a) (h2 : PA a b) (h3 : PA b c) (h4 : PA c d) (h5 : PA d s) :
    ((l s a + l a b + l b c + l c d + l d s) % 2 = 0 →
      (T l D s a b ∧ ¬ T l D s b c ∧ ¬ T l D s c d) ∨ (¬ T l D s a b ∧ T l D s b c ∧ ¬ T l D s c d) ∨
      (¬ T l D s a b ∧ ¬ T l D s b c ∧ T l D s c d)) ∧
    ((l s a + l a b + l b c + l c d + l d s) % 2 = 1 →
      (¬ T l D s a b ∧ ¬ T l D s b c ∧ ¬ T l D s c d) ∨ (T l D s a b ∧ T l D s b c ∧ ¬ T l D s c d) ∨
      (T l D s a b ∧ ¬ T l D s b c ∧ T l D s c d) ∨ (¬ T l D s a b ∧ T l D s b c ∧ T l D s c d)) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := girth s a h1 b h2 c h3 d h4 h5
  have ea := S.edge h1
  have ed := S.edge (PA_symm h5)
  have sd := S.lsymm d s
  have par : ∀ u v, PA u v → (T l D s u v ∧ (l u v + D s u + D s v) % 2 = 0) ∨
      (¬ T l D s u v ∧ (l u v + D s u + D s v) % 2 = 1) := by
    intro u v h
    have := S.tri s u v h
    unfold T; omega
  have notall : ¬ (T l D s a b ∧ T l D s b c ∧ T l D s c d) := by
    rintro ⟨q1, q2, q3⟩
    have g1 := (S.good h1 h2 n1).1 q1
    have g3 := (S.good (PA_symm h5) (PA_symm h4) n2).1 (S.T_comm.1 q3)
    have s1 := S.lsymm b c; have s2 := S.lsymm c d; have s3 := S.lsymm a b
    rcases q2 with q2 | q2
    · refine S.no2 (s := c) (t := s) (PA_symm h3) h4 n5 ?_ ?_
      · rw [S.dsymm c s, S.dsymm b s]; omega
      · rw [S.dsymm c s, S.dsymm d s]; omega
    · refine S.no2 (s := b) (t := s) (PA_symm h2) h3 n3 ?_ ?_
      · rw [S.dsymm b s, S.dsymm a s]; omega
      · rw [S.dsymm b s, S.dsymm c s]; omega
  have p1 := par a b h2
  have p2 := par b c h3
  have p3 := par c d h4
  generalize T l D s a b = A at *
  generalize T l D s b c = B at *
  generalize T l D s c d = C at *
  rcases p1 with ⟨t1, p1⟩ | ⟨t1, p1⟩ <;> rcases p2 with ⟨t2, p2⟩ | ⟨t2, p2⟩ <;> rcases p3 with ⟨t3, p3⟩ | ⟨t3, p3⟩ <;>
    simp only [t1, t2, t3, not_true_eq_false, not_false_eq_true, and_true, and_false, or_true, or_false,
      true_and, implies_true, imp_false, and_self] at notall ⊢ <;> omega

/-- Exactly one of three. -/
structure Ex1 (A B C : Prop) : Prop where
  a : A → ¬ B ∧ ¬ C
  b : B → ¬ A ∧ ¬ C
  c : C → ¬ A ∧ ¬ B
  na : ¬ B → ¬ C → A
  nb : ¬ A → ¬ C → B
  nc : ¬ A → ¬ B → C

/-- Zero or two of three. -/
structure Ex02 (A B C : Prop) : Prop where
  ab : A → ¬ B → C
  ac : A → ¬ C → B
  ba : B → ¬ A → C
  bc : B → ¬ C → A
  ca : C → ¬ A → B
  cb : C → ¬ B → A
  nall : A → B → ¬ C

/-- The inequalities between the vertices of a 5-cycle, packed so that `omega` does not split on them. -/
structure Gir (s a b c d : Fin 10) : Prop where
  sb : s ≠ b
  sc : s ≠ c
  ac : a ≠ c
  ad : a ≠ d
  bd : b ≠ d

lemma gir {s a b c d : Fin 10} (h1 : PA s a) (h2 : PA a b) (h3 : PA b c) (h4 : PA c d) (h5 : PA d s) : Gir s a b c d := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := girth s a h1 b h2 c h3 d h4 h5
  exact ⟨n1, n2, n3, n4, n5⟩

lemma Sys.even (S : Sys l D) {s a b c d} (h1 : PA s a) (h2 : PA a b) (h3 : PA b c) (h4 : PA c d) (h5 : PA d s)
    (hp : (l s a + l a b + l b c + l c d + l d s) % 2 = 0) : Ex1 (T l D s a b) (T l D s b c) (T l D s c d) := by
  have := (S.R5 h1 h2 h3 h4 h5).1 hp
  constructor <;> tauto

lemma Sys.odd (S : Sys l D) {s a b c d} (h1 : PA s a) (h2 : PA a b) (h3 : PA b c) (h4 : PA c d) (h5 : PA d s)
    (hp : (l s a + l a b + l b c + l c d + l d s) % 2 = 1) : Ex02 (T l D s a b) (T l D s b c) (T l D s c d) := by
  have := (S.R5 h1 h2 h3 h4 h5).2 hp
  constructor <;> tauto

/-- Two far edges in `T s`: the cycle is odd. -/
lemma Sys.odd_of (S : Sys l D) {s a b c d} (h1 : PA s a) (h2 : PA a b) (h3 : PA b c) (h4 : PA c d) (h5 : PA d s)
    (ha : T l D s a b) (hb : T l D s b c) : (l s a + l a b + l b c + l c d + l d s) % 2 = 1 := by
  by_contra hne
  exact ((S.even h1 h2 h3 h4 h5 (by omega)).a ha).1 hb

/-- If the geodesic from `a` to `c` starts with `b`, the turn `a m c` through another vertex is bad. -/
lemma Sys.bad_of (S : Sys l D) {a b m c : Fin 10} (hab : PA a b) (hb : D a c = l a b + D b c) (ham : PA a m)
    (hmc : PA m c) (hne : b ≠ m) (hac : a ≠ c) : ¬ T l D a m c := fun h => by
  have e := (S.good ham hmc hac).1 h
  have e2 := S.edge hmc
  exact S.no2 hab ham hne hb (by omega)

lemma nbr3 : ∀ r a, PA r a → ∀ b, PA r b → a ≠ b → ∀ c, PA r c → a ≠ c → b ≠ c → ∀ w, PA r w →
    w = a ∨ w = b ∨ w = c := by decide +kernel

/-- The Petersen graph labelled by a hexagon `v p0 p1 p2 p3 p4` and the opposite claw with centre `c`. -/
structure Lab (v p0 p1 p2 p3 p4 q r t c : Fin 10) : Prop where
  v0 : PA v p0
  e01 : PA p0 p1
  e12 : PA p1 p2
  e23 : PA p2 p3
  e34 : PA p3 p4
  v4 : PA v p4
  q0 : PA q p0
  q3 : PA q p3
  r1 : PA r p1
  r4 : PA r p4
  tv : PA t v
  t2 : PA t p2
  cq : PA c q
  cr : PA c r
  ct : PA c t

variable {v p0 p1 p2 p3 p4 q r t c : Fin 10}

lemma Lab.rev (L : Lab v p0 p1 p2 p3 p4 q r t c) : Lab v p4 p3 p2 p1 p0 r q t c :=
  ⟨L.v4, PA_symm L.e34, PA_symm L.e23, PA_symm L.e12, PA_symm L.e01, L.v0, L.r4, L.r1, L.q3, L.q0, L.tv, L.t2, L.cr,
    L.cq, L.ct⟩

lemma Lab.caseI (L : Lab v p0 p1 p2 p3 p4 q r t c) : Lab v t c q p3 p4 p2 r p0 p1 :=
  ⟨PA_symm L.tv, PA_symm L.ct, L.cq, L.q3, L.e34, L.v4, PA_symm L.t2, L.e23, PA_symm L.cr, L.r4, PA_symm L.v0,
    PA_symm L.q0, L.e12, PA_symm L.r1, PA_symm L.e01⟩

lemma Lab.caseII (L : Lab v p0 p1 p2 p3 p4 q r t c) : Lab p2 t c r p4 p3 v q p1 p0 :=
  ⟨PA_symm L.t2, PA_symm L.ct, L.cr, L.r4, PA_symm L.e34, L.e23, PA_symm L.tv, L.v4, PA_symm L.cq, L.q3, L.e12,
    PA_symm L.r1, PA_symm L.v0, PA_symm L.q0, L.e01⟩

lemma notri : ∀ a b, PA a b → ∀ c, PA b c → ¬ PA c a := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
lemma exists_lab : ∀ p0 p1, PA p0 p1 → ∀ p2, PA p1 p2 → p0 ≠ p2 → ∀ p3, PA p2 p3 → p1 ≠ p3 → ∀ p4, PA p3 p4 →
    p2 ≠ p4 → ¬ PA p0 p4 → ∃ v, PA v p0 ∧ PA v p4 ∧ ∃ q, PA q p0 ∧ PA q p3 ∧ ∃ r, PA r p1 ∧ PA r p4 ∧
      ∃ t, PA t v ∧ PA t p2 ∧ ∃ c, PA c q ∧ PA c r ∧ PA c t := by decide +kernel

end GeodeticPetersen

/-! Step B1, first part: consequences (a)-(d) of a geodesic with four segments. -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ} {v p0 p1 p2 p3 p4 q r t c : Fin 10}

/-- The distances along a geodesic `p0 p1 p2 p3 p4`. -/
structure Geo (l D : Fin 10 → Fin 10 → ℕ) (p0 p1 p2 p3 p4 : Fin 10) : Prop where
  d02 : D p0 p2 = l p0 p1 + l p1 p2
  d03 : D p0 p3 = l p0 p1 + l p1 p2 + l p2 p3
  d04 : D p0 p4 = l p0 p1 + l p1 p2 + l p2 p3 + l p3 p4
  d13 : D p1 p3 = l p1 p2 + l p2 p3
  d14 : D p1 p4 = l p1 p2 + l p2 p3 + l p3 p4
  d24 : D p2 p4 = l p2 p3 + l p3 p4

lemma Sys.geo (S : Sys l D) (h01 : PA p0 p1) (h12 : PA p1 p2) (h23 : PA p2 p3) (h34 : PA p3 p4)
    (H : D p0 p4 = l p0 p1 + l p1 p2 + l p2 p3 + l p3 p4) : Geo l D p0 p1 p2 p3 p4 := by
  have e01 := S.edge h01; have e12 := S.edge h12; have e23 := S.edge h23; have e34 := S.edge h34
  have t1 := S.tr p0 p1 p2; have t2 := S.tr p0 p2 p3; have t3 := S.tr p0 p3 p4; have t4 := S.tr p1 p2 p3
  have t6 := S.tr p0 p1 p4; have t7 := S.tr p1 p3 p4
  have t9 := S.tr p2 p3 p4; have t10 := S.tr p0 p2 p4
  have t11 := S.tr p1 p2 p4
  have d02 : D p0 p2 = l p0 p1 + l p1 p2 := by omega
  have d03 : D p0 p3 = l p0 p1 + l p1 p2 + l p2 p3 := by omega
  have d14 : D p1 p4 = l p1 p2 + l p2 p3 + l p3 p4 := by omega
  have d24 : D p2 p4 = l p2 p3 + l p3 p4 := by omega
  exact ⟨d02, d03, H, by omega, d14, d24⟩

lemma Geo.rev (G : Geo l D p0 p1 p2 p3 p4) (S : Sys l D) : Geo l D p4 p3 p2 p1 p0 := by
  have s01 := S.lsymm p0 p1; have s12 := S.lsymm p1 p2; have s23 := S.lsymm p2 p3; have s34 := S.lsymm p3 p4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S.dsymm, G.d24]; omega
  · rw [S.dsymm, G.d14]; omega
  · rw [S.dsymm, G.d04]; omega
  · rw [S.dsymm, G.d13]; omega
  · rw [S.dsymm, G.d03]; omega
  · rw [S.dsymm, G.d02]; omega

section
variable (S : Sys l D) (L : Lab v p0 p1 p2 p3 p4 q r t c) (G : Geo l D p0 p1 p2 p3 p4)
include S L G

lemma a_q : ¬ T l D p3 p0 q := fun h => by
  have g := gir L.q0 L.e01 L.e12 L.e23 (PA_symm L.q3)
  refine S.bad_of (PA_symm L.e23) ?_ (PA_symm L.q3) L.q0 g.sc.symm g.ad.symm (S.T_comm.1 h)
  rw [S.dsymm p3 p0, S.dsymm p2 p0, G.d03, G.d02, S.lsymm p3 p2]; omega

lemma a_v : ¬ T l D p4 p0 v := fun h => by
  have g := gir L.v0 (PA_symm L.q0) L.q3 L.e34 (PA_symm L.v4)
  refine S.bad_of (PA_symm L.e34) ?_ (PA_symm L.v4) L.v0 g.sc.symm g.ad.symm (S.T_comm.1 h)
  rw [S.dsymm p4 p0, S.dsymm p3 p0, G.d03, G.d04, S.lsymm p4 p3]; omega

/-- The segment `p3 q` is strictly shorter than the way round through `p0`. -/
lemma lt3 : l p3 q < D p3 p0 + l p0 q := by
  have g := gir L.q0 L.e01 L.e12 L.e23 (PA_symm L.q3)
  have e := S.edge (PA_symm L.q3); have e0 := S.edge (PA_symm L.q0)
  by_contra hn
  have u2 := S.tr p3 p2 q; have u3 := S.tr p2 p0 q; have u4 := S.tr p3 p0 q
  have h1 := G.d03; have h2 := G.d02; have h3 := S.dsymm p3 p0; have h4 := S.dsymm p2 p0; have h5 := S.lsymm p3 p2
  have h6 := S.edge L.e23; have h7 := S.dsymm p3 p2
  refine S.no2 (s := p3) (t := q) (PA_symm L.q3) (PA_symm L.e23) g.sc ?_ ?_
  · rw [S.d0]; omega
  · omega

lemma lt0 : l p0 q < D p0 p3 + l p3 q := by
  have g := gir L.q0 L.e01 L.e12 L.e23 (PA_symm L.q3)
  have e := S.edge (PA_symm L.q3); have e0 := S.edge (PA_symm L.q0)
  by_contra hn
  have u2 := S.tr p0 p1 q; have u3 := S.tr p1 p3 q; have u4 := S.tr p0 p3 q
  have h1 := G.d03; have h2 := G.d13; have h6 := S.edge L.e01
  refine S.no2 (s := p0) (t := q) (PA_symm L.q0) L.e01 g.sb ?_ ?_
  · rw [S.d0]; omega
  · omega

lemma b_aux : ¬ T l D p4 p0 q := by
  have g := gir L.q0 L.e01 L.e12 L.e23 (PA_symm L.q3)
  have lt := lt3 S L G
  rintro (h | h)
  · have u1 := S.tr p4 p3 q
    have e := S.edge (PA_symm L.q3); have e4 := S.edge (PA_symm L.e34)
    have h1 := G.d04; have h2 := G.d03; have h3 := S.dsymm p4 p0; have h4 := S.dsymm p3 p0; have h5 := S.lsymm p4 p3
    omega
  · have h1 := G.d04; have h2 := G.d14; have h3 := S.dsymm p4 p0; have h4 := S.dsymm p4 q
    exact S.no2 (s := p0) (t := p4) (PA_symm L.q0) L.e01 g.sb (by omega) (by omega)

lemma b_q : T l D q p3 p4 := by
  have na := a_q S L G; have nb := b_aux S L G
  have tr1 := S.tri p3 p0 q (PA_symm L.q0)
  have tr2 := S.tri p4 p0 q (PA_symm L.q0)
  have tr3 := S.tri q p3 p4 L.e34
  have h1 := G.d04; have h2 := G.d03; have h3 := S.dsymm p4 p0; have h4 := S.dsymm p3 p0
  have h5 := S.dsymm p4 q; have h6 := S.dsymm p3 q
  unfold T at na nb ⊢
  omega

lemma c_odd : (l p3 p2 + l p2 p1 + l p1 p0 + l p0 q + l q p3) % 2 = 1 := by
  refine S.odd_of (PA_symm L.e23) (PA_symm L.e12) (PA_symm L.e01) (PA_symm L.q0) L.q3 (Or.inl ?_) (Or.inl ?_)
  · rw [S.dsymm p3 p1, G.d13, S.edge (PA_symm L.e23), S.lsymm p3 p2, S.lsymm p2 p1]; omega
  · rw [S.dsymm p3 p0, S.dsymm p3 p1, G.d03, G.d13, S.lsymm p1 p0]; omega

lemma c_hex : (l v p0 + l p0 p1 + l p1 p2 + l p2 p3 + l p3 p4 + l p4 v) % 2 = 1 := by
  have nv := a_v S L G
  have tr4 := S.tri p4 p0 v (PA_symm L.v0)
  have h1 := G.d04; have h3 := S.dsymm p4 p0; have h4 := S.edge (PA_symm L.v4); have h5 := S.lsymm p0 v
  unfold T at nv; omega

lemma c_even : (l v p0 + l p0 q + l q p3 + l p3 p4 + l p4 v) % 2 = 0 := by
  have h1 := c_odd S L G; have h2 := c_hex S L G
  have s01 := S.lsymm p0 p1; have s12 := S.lsymm p1 p2; have s23 := S.lsymm p2 p3
  omega

lemma ex_q : Ex1 (T l D q p3 p4) (T l D q p4 v) (T l D q v p0) := by
  refine S.even L.q3 L.e34 (PA_symm L.v4) L.v0 (PA_symm L.q0) ?_
  have := c_even S L G; omega

lemma d_v4 : T l D v p4 p3 := by
  by_contra hd
  have g := gir L.q0 L.e01 L.e12 L.e23 (PA_symm L.q3)
  have k := gir L.v0 (PA_symm L.q0) L.q3 L.e34 (PA_symm L.v4)
  have nq0 := ((ex_q S L G).a (b_q S L G)).2
  have hev := c_even S L G
  have r3 := S.even L.v0 (PA_symm L.q0) L.q3 L.e34 (PA_symm L.v4) (by omega)
  have x1 : ¬ T l D v p0 q := fun h => nq0 (S.T_comm.1 ((S.good_symm L.v0 (PA_symm L.q0) k.sb).1 h))
  have x3 : T l D v q p3 := r3.nb x1 (fun h => hd (S.T_comm.1 h))
  have r4 := S.even L.e34 (PA_symm L.v4) L.v0 (PA_symm L.q0) L.q3 (by omega)
  have x4 : ¬ T l D p3 p4 v := fun h => hd ((S.good_symm L.e34 (PA_symm L.v4) k.sc.symm).1 h)
  have x5 : T l D p3 v p0 := r4.nb x4 (a_q S L G)
  have m1 : v ≠ p1 := (gir L.v0 L.e01 (PA_symm L.r1) L.r4 (PA_symm L.v4)).sb
  have d1 := G.d03; have d2 := G.d13; have d3 := S.dsymm p3 p0; have dv3 := S.dsymm v p3; have sv := S.lsymm p0 v
  rcases x5 with x5 | x5
  · exact S.no2 (s := p0) (t := p3) (PA_symm L.v0) L.e01 m1 (by omega) (by omega)
  · have lt := lt0 S L G
    have ev0 := S.edge L.v0; have e0q := S.edge (PA_symm L.q0); have e23 := S.edge L.e23
    rcases x3 with x3 | x3
    · have u1 := S.tr v p0 p2; have u2 := S.tr v p2 p3; have d2v := S.dsymm p2 v; have d4 := G.d02
      have s32 := S.lsymm p3 p2; have sq3 := S.lsymm p3 q; have dqv := S.dsymm q v
      exact S.no2 (s := p3) (t := v) (PA_symm L.q3) (PA_symm L.e23) g.sc (by omega) (by omega)
    · have u1 := S.tr v p0 q; have sq3 := S.lsymm p3 q
      omega

end

end GeodeticPetersen

/-! Step B1: no geodesic between nodes has four (or more) segments. -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ} {v p0 p1 p2 p3 p4 q r t c : Fin 10}

/-- A hop away from `s` towards `t` seen from `t`. -/
lemma Sys.hopT (S : Sys l D) {s t w : Fin 10} (hd : D s t = l s w + D w t) : T l D t w s := by
  left; rw [S.dsymm t s, S.dsymm t w, S.lsymm w s]; omega

section
variable (S : Sys l D) (L : Lab v p0 p1 p2 p3 p4 q r t c) (G : Geo l D p0 p1 p2 p3 p4)
include S L G

lemma even4 : (l v p4 + l p4 r + l r p1 + l p1 p0 + l p0 v) % 2 = 0 := c_even S L.rev (G.rev S)
lemma d_v0 : T l D v p0 p1 := d_v4 S L.rev (G.rev S)

/-- Exactly one of `p1 p2`, `p2 p3` lies in `T v`. -/
lemma e_one : T l D v p1 p2 ∨ T l D v p2 p3 := by
  have h := c_hex S L G
  have k := gir L.v0 (PA_symm L.q0) L.q3 L.e34 (PA_symm L.v4)
  have m := gir L.v0 L.e01 (PA_symm L.r1) L.r4 (PA_symm L.v4)
  have d1 := (S.good L.v0 L.e01 m.sb).1 (d_v0 S L G)
  have d2 := (S.good L.v4 (PA_symm L.e34) k.sc).1 (d_v4 S L G)
  have t1 := S.tri v p1 p2 L.e12
  have t2 := S.tri v p2 p3 L.e23
  have s1 := S.lsymm p3 p4; have s2 := S.lsymm p4 v
  unfold T; omega

variable (h12 : T l D v p1 p2)
include h12

/-- (f): the only way from `v` to `r` is through `c`. -/
lemma f_vcr : T l D v c r := by
  have hev := even4 S L G
  have s1 := S.lsymm p4 r; have s2 := S.lsymm r p1; have s3 := S.lsymm p1 p0; have s4 := S.lsymm p0 v; have s5 := S.lsymm v p4
  have rf := (S.even L.v0 L.e01 (PA_symm L.r1) L.r4 (PA_symm L.v4) (by omega)).a (d_v0 S L G)
  have m := gir L.v0 L.e01 (PA_symm L.r1) L.r4 (PA_symm L.v4)
  have j := gir L.cq L.q0 L.e01 (PA_symm L.r1) (PA_symm L.cr)
  have i := gir L.cq L.q3 L.e34 (PA_symm L.r4) (PA_symm L.cr)
  obtain ⟨w, hw, hd⟩ := S.hop r v m.sc.symm
  have hTw := S.hopT hd
  rcases nbr3 r p1 L.r1 p4 L.r4 m.bd c (PA_symm L.cr) j.sc.symm i.sc.symm w hw with rfl | rfl | rfl
  · exact absurd hTw rf.1
  · exact absurd (S.T_comm.1 hTw) rf.2
  · exact hTw

lemma odd5 : (l v p0 + l p0 p1 + l p1 p2 + l p2 t + l t v) % 2 = 1 :=
  S.odd_of L.v0 L.e01 L.e12 (PA_symm L.t2) L.tv (d_v0 S L G) h12

lemma even5 : (l t v + l v p4 + l p4 p3 + l p3 p2 + l p2 t) % 2 = 0 := by
  have h1 := odd5 S L G h12; have h2 := c_hex S L G
  have s1 := S.lsymm p4 p3; have s2 := S.lsymm p3 p2; have s3 := S.lsymm p4 v
  omega

lemma n_tv4 : ¬ T l D t v p4 := fun h => by
  have he := even5 S L G h12
  have n := gir L.tv L.v4 (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.t2)
  have g := S.even (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.t2) L.tv L.v4 (by omega)
  have h432 : T l D p4 p3 p2 := by
    rw [S.good (PA_symm L.e34) (PA_symm L.e23) n.bd, S.dsymm p4 p2, G.d24, S.lsymm p4 p3, S.lsymm p3 p2]; omega
  exact (g.a h432).2 (S.T_comm.1 ((S.good_symm L.tv L.v4 n.sb).1 h))

lemma n_t32 : ¬ T l D t p3 p2 := fun h => by
  have he := even5 S L G h12
  have n := gir L.tv L.v4 (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.t2)
  have g := S.even L.e34 (PA_symm L.v4) (PA_symm L.tv) L.t2 L.e23 (by
    have s1 := S.lsymm p3 p4; have s2 := S.lsymm p4 v; have s3 := S.lsymm v t; have s4 := S.lsymm t p2
    have s5 := S.lsymm p2 p3; omega)
  have h34v : T l D p3 p4 v := (S.good_symm L.v4 (PA_symm L.e34) n.ac).1 (d_v4 S L G)
  exact (g.a h34v).2 (S.T_comm.1 ((S.good_symm L.t2 L.e23 n.sc).1 (S.T_comm.1 h)))

lemma t_43 : T l D t p4 p3 := by
  have he := even5 S L G h12
  exact (S.even L.tv L.v4 (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.t2) he).nb (n_tv4 S L G h12) (n_t32 S L G h12)

/-- Case I: the geodesic from `t` to `p4` passes `p3` last. -/
lemma caseI (ht : D t p4 = D t p3 + l p3 p4) : False := by
  have n := gir L.tv L.v4 (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.t2)
  have g := gir L.q0 L.e01 L.e12 L.e23 (PA_symm L.q3)
  have k := gir L.v0 (PA_symm L.q0) L.q3 L.e34 (PA_symm L.v4)
  have j := gir L.cq L.q0 L.e01 (PA_symm L.r1) (PA_symm L.cr)
  have i := gir L.cq L.q3 L.e34 (PA_symm L.r4) (PA_symm L.cr)
  have hf := f_vcr S L G h12
  obtain ⟨w, hw, hd⟩ := S.hop p3 t n.sc.symm
  have hTw := S.hopT hd
  have hwq : w = q := by
    rcases nbr3 p3 p2 (PA_symm L.e23) p4 L.e34 n.bd.symm q (PA_symm L.q3) g.sc.symm k.bd.symm w hw with rfl | rfl | rfl
    · exact absurd (S.T_comm.1 hTw) (n_t32 S L G h12)
    · exfalso; have := S.dsymm p3 t; have := S.dsymm w t; have := S.lpos _ _ L.e34; omega
    · rfl
  subst hwq
  have hqt : w ≠ t := fun h => notri w p3 L.q3 p2 (PA_symm L.e23) (by rw [h]; exact PA_symm L.t2)
  obtain ⟨z, hz, hd2⟩ := S.hop w t hqt
  have hzc : z = c := by
    rcases nbr3 w p0 L.q0 p3 L.q3 g.ad c (PA_symm L.cq) j.sb.symm i.sb.symm z hz with rfl | rfl | rfl
    · exfalso
      refine S.bad_of (PA_symm L.e23) ?_ (PA_symm L.q3) L.q0 g.sc.symm g.ad.symm ?_
      · rw [S.dsymm p3 z, S.dsymm p2 z, G.d03, G.d02, S.lsymm p3 p2]; omega
      · rw [S.good (PA_symm L.q3) L.q0 g.ad.symm]
        have u1 := S.tr p3 z t; have u2 := S.tr p3 w z; have e1 := S.edge (PA_symm L.q3); have e2 := S.edge hz
        omega
    · exfalso; have := S.lpos _ _ hz; have := S.lsymm w z; omega
    · rfl
  subst hzc
  have ec := S.edge L.ct
  have G2 : Geo l D t z w p3 p4 := S.geo (PA_symm L.ct) L.cq L.q3 L.e34 (by
    have s1 := S.lsymm t z; have s2 := S.lsymm z w; have s3 := S.lsymm w p3; have s4 := S.dsymm t p3; omega)
  have hev := even4 S L.caseI G2
  have hvt := d_v0 S L.caseI G2
  have hfin := S.even (PA_symm L.tv) (PA_symm L.ct) L.cr L.r4 (PA_symm L.v4) (by
    have s1 := S.lsymm p4 r; have s2 := S.lsymm r z; have s3 := S.lsymm z t; have s4 := S.lsymm t v
    have s5 := S.lsymm v p4; omega)
  exact (hfin.a hvt).1 hf

/-- Case II: the geodesic from `t` to `p3` passes `p4` last. -/
lemma caseII (ht : D t p3 = D t p4 + l p4 p3) : False := by
  have n := gir L.tv L.v4 (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.t2)
  have g' := gir L.r4 (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.e12) (PA_symm L.r1)
  have k := gir L.v0 (PA_symm L.q0) L.q3 L.e34 (PA_symm L.v4)
  have m := gir L.v0 L.e01 (PA_symm L.r1) L.r4 (PA_symm L.v4)
  have o := gir L.tv L.v0 L.e01 L.e12 (PA_symm L.t2)
  have j := gir L.cq L.q0 L.e01 (PA_symm L.r1) (PA_symm L.cr)
  have i := gir L.cq L.q3 L.e34 (PA_symm L.r4) (PA_symm L.cr)
  obtain ⟨w, hw, hd⟩ := S.hop p4 t n.sb.symm
  have hTw := S.hopT hd
  have hwr : w = r := by
    rcases nbr3 p4 v (PA_symm L.v4) p3 (PA_symm L.e34) k.sc r (PA_symm L.r4) m.sc g'.sb.symm w hw with rfl | rfl | rfl
    · exact absurd hTw (n_tv4 S L G h12)
    · exfalso; have := S.dsymm p4 t; have := S.dsymm w t; have := S.lpos _ _ L.e34; have := S.lsymm p4 w; omega
    · rfl
  subst hwr
  have hrt : w ≠ t := fun h => notri w p4 L.r4 v (PA_symm L.v4) (by rw [h]; exact PA_symm L.tv)
  obtain ⟨z, hz, hd2⟩ := S.hop w t hrt
  have hzc : z = c := by
    rcases nbr3 w p1 L.r1 p4 L.r4 m.bd c (PA_symm L.cr) j.sc.symm i.sc.symm z hz with rfl | rfl | rfl
    · exfalso
      refine S.bad_of (PA_symm L.e34) ?_ (PA_symm L.r4) L.r1 g'.sb.symm g'.ad ?_
      · rw [S.dsymm p4 z, S.dsymm p3 z, G.d14, G.d13, S.lsymm p4 p3]; omega
      · rw [S.good (PA_symm L.r4) L.r1 g'.ad]
        have u1 := S.tr p4 z t; have u2 := S.tr p4 w z; have e1 := S.edge (PA_symm L.r4); have e2 := S.edge hz
        omega
    · exfalso; have := S.lpos _ _ hz; have := S.lsymm w z; omega
    · rfl
  subst hzc
  have ec := S.edge L.ct
  have G2 : Geo l D t z w p4 p3 := S.geo (PA_symm L.ct) L.cr L.r4 (PA_symm L.e34) (by
    have s1 := S.lsymm t z; have s2 := S.lsymm z w; have s3 := S.lsymm w p4; have s4 := S.dsymm t p4; omega)
  have hqct : T l D q z t := b_q S L.caseII.rev (G2.rev S)
  have o1 := c_odd S L.caseII G2
  have o2 := c_odd S L.caseII.rev (G2.rev S)
  have e3 := c_even S L G
  have hfin := S.even (PA_symm L.cq) L.ct L.tv L.v0 (PA_symm L.q0) (by
    have s1 := S.lsymm p4 w; have s2 := S.lsymm w z; have s3 := S.lsymm z t; have s4 := S.lsymm t v
    have s5 := S.lsymm v p4; have s6 := S.lsymm p4 p3; have s7 := S.lsymm z q; have s8 := S.lsymm q p3
    have s9 := S.lsymm v p0; have s10 := S.lsymm p0 q; omega)
  have hno := hfin.a hqct
  have hq4 := ((ex_q S L G).a (b_q S L G)).1
  obtain ⟨y, hy, hyd⟩ := S.hop v q k.sb
  have hTy := S.hopT hyd
  rcases nbr3 v p0 L.v0 p4 L.v4 k.ad t (PA_symm L.tv) o.sb.symm n.sb.symm y hy with rfl | rfl | rfl
  · exact hno.2 (S.T_comm.1 hTy)
  · exact hq4 hTy
  · exact hno.1 hTy

lemma no4_half : False := by
  rcases t_43 S L G h12 with ht | ht
  · exact caseII S L G h12 ht
  · exact caseI S L G h12 (by rw [ht, S.lsymm p4 p3])

end

/-- B1: no geodesic with four segments. -/
lemma Sys.no4 (S : Sys l D) (h01 : PA p0 p1) (h12 : PA p1 p2) (h23 : PA p2 p3) (h34 : PA p3 p4)
    (H : D p0 p4 = l p0 p1 + l p1 p2 + l p2 p3 + l p3 p4) : False := by
  have G := S.geo h01 h12 h23 h34 H
  have q1 := S.lpos _ _ h01; have q2 := S.lpos _ _ h12; have q3 := S.lpos _ _ h23; have q4 := S.lpos _ _ h34
  have n02 : p0 ≠ p2 := fun h => by have := G.d02; rw [h, S.d0] at this; rw [h] at q1; omega
  have n13 : p1 ≠ p3 := fun h => by have := G.d13; rw [h, S.d0] at this; rw [h] at q2; omega
  have n24 : p2 ≠ p4 := fun h => by have := G.d24; rw [h, S.d0] at this; rw [h] at q3; omega
  have na : ¬ PA p0 p4 := fun h => by
    have e := S.edge h
    refine S.no2 (s := p0) (t := p4) h h01 ?_ (by rw [S.d0]; omega) (by rw [G.d14]; omega)
    intro h'; have := G.d14; rw [h', S.d0] at this; omega
  obtain ⟨v, v0, v4, q, hq0, hq3, r, r1, r4, t, tv, t2, c, cq, cr, ct⟩ :=
    exists_lab p0 p1 h01 p2 h12 n02 p3 h23 n13 p4 h34 n24 na
  have L : Lab v p0 p1 p2 p3 p4 q r t c := ⟨v0, h01, h12, h23, h34, v4, hq0, hq3, r1, r4, tv, t2, cq, cr, ct⟩
  rcases e_one S L G with h | h
  · exact no4_half S L G h
  · exact no4_half S L.rev (G.rev S) (S.T_comm.1 h)

end GeodeticPetersen

/-! Steps B2 (every 5-cycle is odd) and B3 (a bad turn forces an all-bad 5-cycle). -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ}

lemma no4cyc : ∀ s a, PA s a → ∀ b, PA a b → s ≠ b → ∀ w, PA s w → PA w b → a = w := by decide +kernel

/-- The geodesic replacing a bad turn has exactly three segments. -/
lemma Sys.three (S : Sys l D) {s a b : Fin 10} (hsa : PA s a) (hab : PA a b) (hsb : s ≠ b) (hbad : ¬ T l D s a b) :
    ∃ p q, PA s p ∧ PA p q ∧ PA q b ∧ p ≠ a ∧ D s b = l s p + l p q + l q b := by
  have hna : ¬ PA s b := fun h => notri s a hsa b hab (PA_symm h)
  obtain ⟨p, hp, e1⟩ := S.hop s b hsb
  have hpb : p ≠ b := fun h => hna (h ▸ hp)
  have hpa : p ≠ a := fun h => by
    subst h
    exact hbad ((S.good hsa hab hsb).2 (by rw [e1, S.edge hab]))
  obtain ⟨q, hq, e2⟩ := S.hop p b hpb
  have hqb : q ≠ b := fun h => by
    subst h
    exact hpa (no4cyc s a hsa q hab hsb p hp hq).symm
  obtain ⟨r, hr, e3⟩ := S.hop q b hqb
  refine ⟨p, q, hp, hq, ?_⟩
  rcases eq_or_ne r b with rfl | hrb
  · exact ⟨hr, hpa, by rw [S.d0] at e3; omega⟩
  · exfalso
    obtain ⟨z, hz, e4⟩ := S.hop r b hrb
    have t1 := S.tr s z b; have t2 := S.tr s p z; have t3 := S.tr p q z; have t4 := S.tr q r z
    have k1 := S.edge hp; have k2 := S.edge hq; have k3 := S.edge hr; have k4 := S.edge hz
    exact S.no4 hp hq hr hz (by omega)

/-- A bad turn cannot be prolonged by one more segment. -/
lemma Sys.no_ext (S : Sys l D) {s a b b' : Fin 10} (hsa : PA s a) (hab : PA a b) (hsb : s ≠ b) (hbad : ¬ T l D s a b)
    (hbb : PA b b') (he : D s b' = D s b + l b b') : False := by
  obtain ⟨p, q, hp, hq, hqb, -, hd⟩ := S.three hsa hab hsb hbad
  exact S.no4 hp hq hqb hbb (by omega)

/-- In an even 5-cycle the middle far edge is not in `T s`. -/
lemma Sys.no_mid (S : Sys l D) {s a b c d : Fin 10} (h1 : PA s a) (h2 : PA a b) (h3 : PA b c) (h4 : PA c d) (h5 : PA d s)
    (hp : (l s a + l a b + l b c + l c d + l d s) % 2 = 0) :
    (T l D s a b ∨ T l D s d c) ∧ ¬ (T l D s a b ∧ T l D s d c) := by
  have E := S.even h1 h2 h3 h4 h5 hp
  have g := gir h1 h2 h3 h4 h5
  have hm : ¬ T l D s b c := by
    intro h
    have n1 := (E.b h).1
    have n2 : ¬ T l D s d c := fun h' => (E.b h).2 (S.T_comm.1 h')
    rcases h with h | h
    · exact S.no_ext h1 h2 g.sb n1 h3 h
    · exact S.no_ext (PA_symm h5) (PA_symm h4) g.sc n2 (PA_symm h3) (by rw [h, S.lsymm c b])
  constructor
  · by_cases ha : T l D s a b
    · exact Or.inl ha
    · exact Or.inr (S.T_comm.1 (E.nc ha hm))
  · rintro ⟨x, y⟩
    exact (E.a x).2 (S.T_comm.1 y)

/-- B2: every 5-cycle is odd. -/
lemma Sys.odd5 (S : Sys l D) {v0 v1 v2 v3 v4 : Fin 10} (h0 : PA v0 v1) (h1 : PA v1 v2) (h2 : PA v2 v3) (h3 : PA v3 v4)
    (h4 : PA v4 v0) : (l v0 v1 + l v1 v2 + l v2 v3 + l v3 v4 + l v4 v0) % 2 = 1 := by
  by_contra hne
  have g := gir h0 h1 h2 h3 h4
  have m0 := S.no_mid h0 h1 h2 h3 h4 (by omega)
  have m1 := S.no_mid h1 h2 h3 h4 h0 (by omega)
  have m2 := S.no_mid h2 h3 h4 h0 h1 (by omega)
  have m3 := S.no_mid h3 h4 h0 h1 h2 (by omega)
  have m4 := S.no_mid h4 h0 h1 h2 h3 (by omega)
  rw [S.good_symm h0 h1 g.sb] at m0
  rw [S.good_symm h1 h2 g.ac] at m1
  rw [S.good_symm h2 h3 g.bd] at m2
  rw [S.good_symm h3 h4 g.sc.symm] at m3
  rw [S.good_symm h4 h0 g.ad.symm] at m4
  tauto

/-- B3: the other 5-cycle through a bad turn is bad next to it. -/
lemma Sys.allbad1 (S : Sys l D) {u v w p q p' q' : Fin 10} (huv : PA u v) (hvw : PA v w) (huw : u ≠ w)
    (hbad : ¬ T l D u v w) (hup : PA u p) (hpq : PA p q) (hqw : PA q w) (hd : D u w = l u p + l p q + l q w)
    (hup' : PA u p') (hpq' : PA p' q') (hqw' : PA q' w) (hne : p' ≠ p) : ¬ T l D u p' q' := by
  intro h
  have g := gir huv hvw (PA_symm hqw') (PA_symm hpq') (PA_symm hup')
  have hodd := S.odd huv hvw (PA_symm hqw') (PA_symm hpq') (PA_symm hup')
    (S.odd5 huv hvw (PA_symm hqw') (PA_symm hpq') (PA_symm hup'))
  have hB := hodd.ca (S.T_comm.1 h) hbad
  have e1 := (S.good hup' hpq' g.sc).1 h
  have k1 := S.edge hup; have k2 := S.edge hpq; have k3 := S.edge hqw; have k4 := S.edge hqw'; have k5 := S.edge hpq'
  have s1 := S.lsymm w q'
  have k6 := S.edge (PA_symm hqw')
  rcases hB with hB | hB
  · have t1 := S.tr p q q'; have t2 := S.tr q w q'; have t3 := S.tr u p q'
    exact S.no2 hup' hup hne (t := q') (by omega) (by omega)
  · have t1 := S.tr p' q' w; have t2 := S.tr u p' w; have t3 := S.tr p q w; have t4 := S.tr u p w
    have k7 := S.edge hup'
    exact S.no2 hup' hup hne (t := w) (by omega) (by omega)

lemma Sys.allbad2 (S : Sys l D) {u v w p' q' : Fin 10} (huv : PA u v) (hvw : PA v w) (huw : u ≠ w)
    (hbad : ¬ T l D u v w) (hup' : PA u p') (hpq' : PA p' q') (hqw' : PA q' w) (hb1 : ¬ T l D u p' q') :
    ¬ T l D q' w v := by
  intro h
  have g := gir (PA_symm hpq') (PA_symm hup') huv hvw (PA_symm hqw')
  have hodd := S.odd (PA_symm hpq') (PA_symm hup') huv hvw (PA_symm hqw')
    (S.odd5 (PA_symm hpq') (PA_symm hup') huv hvw (PA_symm hqw'))
  have hA : ¬ T l D q' p' u := fun h' => hb1 ((S.good_symm (PA_symm hpq') (PA_symm hup') g.sb).1 h')
  have hB := hodd.ca (S.T_comm.1 h) hA
  have e1 := (S.good hqw' (PA_symm hvw) g.sc).1 h
  have k1 := S.edge hvw; have k2 := S.edge huv; have s1 := S.lsymm w v; have s2 := S.lsymm q' w
  have d1 := S.dsymm v q'; have d2 := S.dsymm u q'; have d3 := S.dsymm w q'; have k3 := S.edge hqw'
  have s3 := S.lsymm u v
  rcases hB with hB | hB
  · exact S.no2 (s := v) (t := q') (PA_symm huv) hvw huw (by omega) (by omega)
  · have t1 := S.tr q' w u; have d4 := S.dsymm w u
    have t2 := S.tr u v w
    exact hbad ((S.good huv hvw huw).2 (by omega))

/-- Data of a bad turn: its geodesic and, for any other 5-cycle through it, four more bad turns. -/
lemma Sys.allbad (S : Sys l D) {u v w p q p' q' : Fin 10} (huv : PA u v) (hvw : PA v w) (huw : u ≠ w)
    (hbad : ¬ T l D u v w) (hup : PA u p) (hpq : PA p q) (hqw : PA q w) (hd : D u w = l u p + l p q + l q w)
    (hup' : PA u p') (hpq' : PA p' q') (hqw' : PA q' w) (hne : p' ≠ p) :
    ¬ T l D u p' q' ∧ ¬ T l D w q' p' ∧ ¬ T l D q' w v ∧ ¬ T l D p' u v := by
  have hbad' : ¬ T l D w v u := fun h => hbad ((S.good_symm huv hvw huw).2 h)
  have hneq : q' ≠ q := fun h => by
    subst h
    have huq : u ≠ q' := fun h' => notri u v huv w hvw (by rw [h']; exact PA_symm hqw')
    exact hne (no4cyc u p' hup' q' hpq' huq p hup hpq)
  have b1 := S.allbad1 huv hvw huw hbad hup hpq hqw hd hup' hpq' hqw' hne
  have b2 := S.allbad1 (PA_symm hvw) (PA_symm huv) huw.symm hbad' (PA_symm hqw) (PA_symm hpq) (PA_symm hup)
    (by rw [S.dsymm w u, hd, S.lsymm w q, S.lsymm q p, S.lsymm p u]; omega) (PA_symm hqw') (PA_symm hpq') (PA_symm hup') hneq
  exact ⟨b1, b2, S.allbad2 huv hvw huw hbad hup' hpq' hqw' b1,
    S.allbad2 (PA_symm hvw) (PA_symm huv) huw.symm hbad' (PA_symm hqw') (PA_symm hpq') (PA_symm hup') b2⟩

end GeodeticPetersen

/-! Step B4: there is no bad turn. -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ} {v0 v1 v2 v3 v4 w0 w1 w2 w3 w4 : Fin 10}

/-- A pentagon `v`, its spokes, and the complementary pentagram `w`. -/
structure P5 (v0 v1 v2 v3 v4 w0 w1 w2 w3 w4 : Fin 10) : Prop where
  a0 : PA v0 v1
  a1 : PA v1 v2
  a2 : PA v2 v3
  a3 : PA v3 v4
  a4 : PA v4 v0
  s0 : PA v0 w0
  s1 : PA v1 w1
  s2 : PA v2 w2
  s3 : PA v3 w3
  s4 : PA v4 w4
  b0 : PA w0 w2
  b1 : PA w1 w3
  b2 : PA w2 w4
  b3 : PA w3 w0
  b4 : PA w4 w1

lemma P5.rot (P : P5 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4) : P5 v1 v2 v3 v4 v0 w1 w2 w3 w4 w0 :=
  ⟨P.a1, P.a2, P.a3, P.a4, P.a0, P.s1, P.s2, P.s3, P.s4, P.s0, P.b1, P.b2, P.b3, P.b4, P.b0⟩

lemma P5.refl (P : P5 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4) : P5 v0 v4 v3 v2 v1 w0 w4 w3 w2 w1 :=
  ⟨PA_symm P.a4, PA_symm P.a3, PA_symm P.a2, PA_symm P.a1, PA_symm P.a0, P.s0, P.s4, P.s3, P.s2, P.s1, PA_symm P.b3,
    PA_symm P.b2, PA_symm P.b1, PA_symm P.b0, PA_symm P.b4⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
lemma exists_P5 : ∀ v0 v1, PA v0 v1 → ∀ v2, PA v1 v2 → ∀ v3, PA v2 v3 → ∀ v4, PA v3 v4 → PA v4 v0 →
    ∃ w0, PA v0 w0 ∧ ∃ w2, PA v2 w2 ∧ PA w0 w2 ∧ ∃ w4, PA v4 w4 ∧ PA w2 w4 ∧ ∃ w1, PA v1 w1 ∧ PA w4 w1 ∧
      ∃ w3, PA v3 w3 ∧ PA w1 w3 ∧ PA w3 w0 := by decide +kernel

/-- All five turns of the pentagon are bad. -/
structure Bad5 (l D : Fin 10 → Fin 10 → ℕ) (v0 v1 v2 v3 v4 : Fin 10) : Prop where
  t1 : ¬ T l D v0 v1 v2
  t2 : ¬ T l D v1 v2 v3
  t3 : ¬ T l D v2 v3 v4
  t4 : ¬ T l D v3 v4 v0
  t0 : ¬ T l D v4 v0 v1

lemma Bad5.rot (B : Bad5 l D v0 v1 v2 v3 v4) : Bad5 l D v1 v2 v3 v4 v0 := ⟨B.t2, B.t3, B.t4, B.t0, B.t1⟩

lemma Bad5.refl (S : Sys l D) (P : P5 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4) (B : Bad5 l D v0 v1 v2 v3 v4) :
    Bad5 l D v0 v4 v3 v2 v1 := by
  have g := gir P.a0 P.a1 P.a2 P.a3 P.a4
  exact ⟨fun h => B.t4 ((S.good_symm P.a3 P.a4 g.sc.symm).2 h), fun h => B.t3 ((S.good_symm P.a2 P.a3 g.bd).2 h),
    fun h => B.t2 ((S.good_symm P.a1 P.a2 g.ac).2 h), fun h => B.t1 ((S.good_symm P.a0 P.a1 g.sb).2 h),
    fun h => B.t0 ((S.good_symm P.a4 P.a0 g.ad.symm).2 h)⟩

section
variable (S : Sys l D) (P : P5 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4) (B : Bad5 l D v0 v1 v2 v3 v4)
include S P B

/-- (i) -/
lemma stepi : D v0 v2 = l v0 w0 + l w0 w2 + l w2 v2 := by
  have g := gir P.a0 P.a1 P.a2 P.a3 P.a4
  obtain ⟨p, q, hp, hq, hqb, hne, hd⟩ := S.three P.a0 P.a1 g.sb B.t1
  have n1 : v1 ≠ w0 := fun h => by subst h; exact notri v1 v2 P.a1 w2 P.s2 (PA_symm P.b0)
  have n4 : v4 ≠ w0 := fun h => by subst h; exact notri v4 v3 (PA_symm P.a3) w3 P.s3 P.b3
  rcases nbr3 v0 v1 P.a0 v4 (PA_symm P.a4) g.ad w0 P.s0 n1 n4 p hp with rfl | rfl | rfl
  · exact absurd rfl hne
  · exfalso
    have hq3 : q = v3 := (no4cyc p q hq v2 hqb (fun h => g.bd h.symm) v3 (PA_symm P.a3) (PA_symm P.a2))
    subst hq3
    have t := S.tr v0 q v2; have e := S.edge hqb; have t2 := S.tr v0 p q; have e1 := S.edge hp; have e2 := S.edge hq
    exact (B.refl S P).t1 ((S.good hp hq g.sc).2 (by omega))
  · have hw : p ≠ v2 := fun h => notri v0 v1 P.a0 v2 P.a1 (by rw [← h]; exact PA_symm hp)
    have hq2 : q = w2 := no4cyc p q hq v2 hqb hw w2 P.b0 (PA_symm P.s2)
    subst hq2
    exact hd

/-- (i), as good turns. -/
lemma goodw : T l D v0 w0 w2 := by
  have h := stepi S P B
  have t := S.tr v0 w2 v2; have e := S.edge (PA_symm P.s2); have t2 := S.tr v0 w0 w2
  have e1 := S.edge P.s0; have e2 := S.edge P.b0
  left; omega

lemma goodw' : T l D v0 w0 w3 := goodw S P.refl (B.refl S P)

/-- (ii) -/
lemma stepii : T l D v0 v1 w1 := by
  by_contra hb
  have g := gir P.a0 P.a1 P.a2 P.a3 P.a4
  have h01 : v0 ≠ w1 := fun h => by subst h; exact notri v0 v4 (PA_symm P.a4) w4 P.s4 P.b4
  have n1 : v1 ≠ w0 := fun h => by subst h; exact notri v1 v2 P.a1 w2 P.s2 (PA_symm P.b0)
  have n4 : v4 ≠ w0 := fun h => by subst h; exact notri v4 v3 (PA_symm P.a3) w3 P.s3 P.b3
  obtain ⟨p, q, hp, hq, hqb, hne, hd⟩ := S.three P.a0 P.s1 h01 hb
  rcases nbr3 v0 v1 P.a0 v4 (PA_symm P.a4) g.ad w0 P.s0 n1 n4 p hp with rfl | rfl | rfl
  · exact absurd rfl hne
  · have := (S.allbad P.a0 P.s1 h01 hb hp hq hqb hd P.s0 (PA_symm P.b3) (PA_symm P.b1) (Ne.symm n4)).1
    exact this (goodw' S P B)
  · have := (S.allbad P.a0 P.s1 h01 hb hp hq hqb hd (PA_symm P.a4) P.s4 P.b4 n4).2.1
    have hv : v4 ≠ w1 := fun h => notri v4 v0 P.a4 v1 P.a0 (by rw [h]; exact P.s1)
    have hg : T l D v4 w4 w1 := goodw S P.rot.rot.rot.rot B.rot.rot.rot.rot
    exact this ((S.good_symm P.s4 P.b4 hv).1 hg)

lemma stepii' : T l D v0 v4 w4 := stepii S P.refl (B.refl S P)

/-- (iii) -/
lemma stepiii : D v0 v2 + D v1 v3 = D v0 v3 + D v1 v2 := by
  have g := gir P.a0 P.a1 P.a2 P.a3 P.a4
  have B' := B.refl S P
  have o3 := S.odd P.a3 P.a4 P.a0 P.a1 P.a2 (S.odd5 P.a3 P.a4 P.a0 P.a1 P.a2)
  have o0 := S.odd P.a0 P.a1 P.a2 P.a3 P.a4 (S.odd5 P.a0 P.a1 P.a2 P.a3 P.a4)
  refine S.star v0 v1 v2 v3 P.a0 P.a2 ?_ ?_ ?_ ?_
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact g.sb h
    · exact g.sc h
  · intro h; exact B'.t4 (S.T_comm.1 h)
  · intro h
    exact B'.t3 (S.T_comm.1 (o3.ba h B.t4))
  · intro h
    exact B'.t1 (S.T_comm.1 (o0.ba h B.t1))

/-- (iv) -/
lemma stepiv : l v0 v1 + l v1 w1 + (l v4 v3 + l v3 w3) = l v0 w0 + l w0 w3 + (l v4 w4 + l w4 w1) := by
  have P4 := P.rot.rot.rot.rot; have B4 := B.rot.rot.rot.rot
  have P3 := P.rot.rot.rot; have B3 := B.rot.rot.rot
  have P1 := P.rot; have B1 := B.rot
  have h1 : T l D v0 v1 w1 := stepii S P B
  have h2 : T l D v0 w0 w3 := goodw' S P B
  have h3 : T l D v4 v3 w3 := stepii' S P4 B4
  have h4 : T l D v4 w4 w1 := goodw S P4 B4
  have k1 : T l D v1 v0 w0 := stepii' S P1 B1
  have k3 : T l D v3 v4 w4 := stepii S P3 B3
  have g0 := gir P.a0 P.s1 P.b1 P.b3 (PA_symm P.s0)
  have g4 := gir (PA_symm P.a3) P.s3 (PA_symm P.b1) (PA_symm P.b4) (PA_symm P.s4)
  have e1 := (S.good P.a0 P.s1 g0.sb).1 h1
  have e2 := (S.good P.s0 (PA_symm P.b3) g0.sc).1 h2
  have e3 := (S.good (PA_symm P.a3) P.s3 g4.sb).1 h3
  have e4 := (S.good P.s4 P.b4 g4.sc).1 h4
  -- the hypotheses of (*)
  have o0 := S.odd P.a0 P.s1 P.b1 P.b3 (PA_symm P.s0) (S.odd5 P.a0 P.s1 P.b1 P.b3 (PA_symm P.s0))
  have f0 : ¬ T l D v0 w1 w3 := fun h => o0.nall h1 h (S.T_comm.1 h2)
  have o1 := S.odd (PA_symm P.s1) (PA_symm P.a0) (PA_symm P.a4) P.s4 P.b4
    (S.odd5 (PA_symm P.s1) (PA_symm P.a0) (PA_symm P.a4) P.s4 P.b4)
  have f1 : ¬ T l D w1 v0 v4 := fun h => o1.nall ((S.good_symm P.a0 P.s1 g0.sb).1 h1) h
    (S.T_comm.1 ((S.good_symm P.s4 P.b4 g4.sc).1 h4))
  have o3 := S.odd P.b3 (PA_symm P.s0) (PA_symm P.a4) (PA_symm P.a3) P.s3
    (S.odd5 P.b3 (PA_symm P.s0) (PA_symm P.a4) (PA_symm P.a3) P.s3)
  have f3 : ¬ T l D w3 v0 v4 := fun h => o3.nall ((S.good_symm P.s0 (PA_symm P.b3) g0.sc).1 h2) h
    (S.T_comm.1 ((S.good_symm (PA_symm P.a3) P.s3 g4.sb).1 h3))
  have hst := S.star v0 v4 w1 w3 (PA_symm P.a4) P.b1 (by
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact g0.sb h
    · exact g0.sc h) f1 f3 f0
  omega

lemma no_bad5 : False := by
  have P1 := P.rot; have P2 := P1.rot; have P3 := P2.rot; have P4 := P3.rot
  have B1 := B.rot; have B2 := B1.rot; have B3 := B2.rot; have B4 := B3.rot
  have i0 := stepi S P B; have i1 := stepi S P1 B1; have i2 := stepi S P2 B2
  have i3 := stepi S P3 B3; have i4 := stepi S P4 B4
  have t0 := stepiii S P B; have t1 := stepiii S P1 B1; have t2 := stepiii S P2 B2
  have t3 := stepiii S P3 B3; have t4 := stepiii S P4 B4
  have q0 := stepiv S P B; have q1 := stepiv S P1 B1; have q2 := stepiv S P2 B2
  have q3 := stepiv S P3 B3; have q4 := stepiv S P4 B4
  have e0 := S.edge P.a0; have e1 := S.edge P.a1; have e2 := S.edge P.a2; have e3 := S.edge P.a3; have e4 := S.edge P.a4
  have p0 := S.lpos _ _ P.s0
  simp only [S.dsymm v3 v0, S.dsymm v4 v1, S.dsymm v2 v0, S.dsymm v3 v1, S.dsymm v4 v2, S.lsymm w0 v0, S.lsymm w1 v1,
    S.lsymm w2 v2, S.lsymm w3 v3, S.lsymm w4 v4, S.lsymm v1 v0, S.lsymm v2 v1, S.lsymm v3 v2, S.lsymm v4 v3, S.lsymm v0 v4,
    S.lsymm w2 w0, S.lsymm w3 w1, S.lsymm w4 w2, S.lsymm w0 w3, S.lsymm w1 w4] at *
  omega

end

lemma other_cycle : ∀ u v, PA u v → ∀ w, PA v w → u ≠ w → ∀ p, PA u p → p ≠ v → ∃ q, PA p q ∧ PA q w := by decide +kernel

/-- Every turn is good: condition (1). -/
theorem Sys.turn (S : Sys l D) {u v w : Fin 10} (huv : PA u v) (hvw : PA v w) (huw : u ≠ w) : D u w = l u v + l v w := by
  by_contra hne
  have hbad : ¬ T l D u v w := fun h => hne ((S.good huv hvw huw).1 h)
  obtain ⟨p, q, hp, hq, hqb, hpv, hd⟩ := S.three huv hvw huw hbad
  obtain ⟨p', hp', hp'v, hp'p⟩ := exists_third u v p
  obtain ⟨q', hq', hq'w⟩ := other_cycle u v huv w hvw huw p' hp' hp'v
  obtain ⟨b1, b2, b3, b4⟩ := S.allbad huv hvw huw hbad hp hq hqb hd hp' hq' hq'w hp'p
  obtain ⟨w0, s0, w2, s2, b02, w4, s4, b24, w1, s1, b41, w3, s3, b13, b30⟩ :=
    exists_P5 u v huv w hvw q' (PA_symm hq'w) p' (PA_symm hq') (PA_symm hp')
  have P : P5 u v w q' p' w0 w1 w2 w3 w4 :=
    ⟨huv, hvw, PA_symm hq'w, PA_symm hq', PA_symm hp', s0, s1, s2, s3, s4, b02, b13, b24, b30, b41⟩
  have g := gir P.a0 P.a1 P.a2 P.a3 P.a4
  exact no_bad5 S P ⟨hbad, fun h => b3 ((S.good_symm hvw (PA_symm hq'w) g.ac).1 h), b2,
    fun h => b1 ((S.good_symm (PA_symm hq') (PA_symm hp') g.sc.symm).1 h), b4⟩

end GeodeticPetersen

/-! The three conditions, and the main theorem. -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ} {x : Fin 15 → ℕ}

/-- 1 if `e` joins `u` and `v`, else 0. -/
def joins (e : Fin 15) (u v : Fin 10) : ℕ := if ends e = (u, v) ∨ ends e = (v, u) then 1 else 0

/-- 1 if both ends of `e` avoid `y` and its neighbours, else 0. -/
def far (y : Fin 10) (e : Fin 15) : ℕ :=
  if y ≠ (ends e).1 ∧ ¬ PA y (ends e).1 ∧ y ≠ (ends e).2 ∧ ¬ PA y (ends e).2 then 1 else 0

/-- Total length of the 6-cycle avoiding `y` and its neighbours. -/
def S6 (x : Fin 15 → ℕ) (y : Fin 10) : ℕ := ∑ e, far y e * (x e + 1)

lemma seg_joins (u v : Fin 10) : seg x u v = ∑ e, joins e u v * (x e + 1) := by
  unfold seg joins
  exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

lemma sum_S6 {c0 c1 c2 c3 c4 c5 y : Fin 10} (h : ∀ e, joins e c0 c1 + joins e c1 c2 + joins e c2 c3 + joins e c3 c4 +
    joins e c4 c5 + joins e c5 c0 = far y e) :
    seg x c0 c1 + seg x c1 c2 + seg x c2 c3 + seg x c3 c4 + seg x c4 c5 + seg x c5 c0 = S6 x y := by
  simp only [seg_joins, S6, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← h e]; ring

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- Every 6-cycle is the one avoiding some node and its neighbours. -/
lemma six_center : ∀ c0 c1, PA c0 c1 → ∀ c2, PA c1 c2 → c0 ≠ c2 → ∀ c3, PA c2 c3 → c1 ≠ c3 → ∀ c4, PA c3 c4 →
    c2 ≠ c4 → ∀ c5, PA c4 c5 → PA c5 c0 → c3 ≠ c5 → c4 ≠ c0 → c5 ≠ c1 → ∃ y, ∀ e, joins e c0 c1 + joins e c1 c2 +
      joins e c2 c3 + joins e c3 c4 + joins e c4 c5 + joins e c5 c0 = far y e := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- Adjacent centres have 6-cycles sharing a pair of opposite segments. -/
lemma six_link : ∀ y y', PA y y' → ∃ c2, PA y' c2 ∧ c2 ≠ y ∧ ∃ c5, PA y' c5 ∧ c5 ≠ y ∧ c5 ≠ c2 ∧
    ∃ c0, PA c5 c0 ∧ c0 ≠ y' ∧ ∃ c1, PA c0 c1 ∧ PA c1 c2 ∧ ∃ c3, PA c2 c3 ∧ c3 ≠ y' ∧ c3 ≠ c1 ∧
    ∃ c4, PA c3 c4 ∧ PA c4 c5 ∧ ∃ m, PA c0 m ∧ PA m c3 ∧ ∃ n, PA c1 n ∧ PA n c4 ∧
    (c0 ≠ c2 ∧ c1 ≠ m ∧ c5 ≠ c1 ∧ c0 ≠ n ∧ c0 ≠ c3 ∧ c1 ≠ c4 ∧ c0 ≠ c4 ∧ c5 ≠ c3 ∧ m ≠ c4) ∧
    (∀ e, joins e c0 c1 + joins e c1 c2 + joins e c2 c3 + joins e c3 c4 + joins e c4 c5 + joins e c5 c0 = far y e) ∧
    (∀ e, joins e c0 c1 + joins e c1 n + joins e n c4 + joins e c4 c3 + joins e c3 m + joins e m c0 = far y' e) := by
  decide +kernel

lemma S6_adj (hS : Sys (seg x) D) {y y' : Fin 10} (h : PA y y') : S6 x y = S6 x y' := by
  obtain ⟨c2, -, -, c5, -, -, -, c0, h50, -, c1, h01, h12, c3, h23, -, n31, c4, h34, h45, m, h0m, hm3, n, h1n, hn4,
    ⟨n02, n1m, n51, n0n, n03, n14, n04, n53, nm4⟩, e1, e2⟩ := six_link y y' h
  rw [← sum_S6 e1, ← sum_S6 e2]
  have d1 := hS.turn h0m hm3 n03
  have d2 := hS.turn h1n hn4 n14
  have d3 := hS.turn (PA_symm h50) (PA_symm h45) n04
  have d4 := hS.turn h12 h23 n31.symm
  have f : ∀ a b p r, PA a p → PA a b → p ≠ b → PA p r → D a r = seg x a p + seg x p r → D a r = seg x a b + D b r → False := by
    intro a b p r hap hab hne hpr h1 h2
    exact hS.no2 hap hab hne (t := r) (by rw [hS.edge hpr]; exact h1) h2
  have s := hS.star c0 c1 c3 c4 h01 h34 (by
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact n03 h
    · exact n04 h) (by
    rintro (h | h)
    · exact f c1 c0 c2 c3 h12 (PA_symm h01) n02.symm h23 d4 (by
        rw [hS.dsymm c1 c3, h, hS.dsymm c3 c0, hS.lsymm c1 c0]; omega)
    · exact f c0 c1 m c3 h0m h01 n1m.symm hm3 d1 (by rw [hS.dsymm c0 c3, h, hS.dsymm c3 c1]; omega)) (by
    rintro (h | h)
    · exact f c1 c0 n c4 h1n (PA_symm h01) n0n.symm hn4 d2 (by
        rw [hS.dsymm c1 c4, h, hS.dsymm c4 c0, hS.lsymm c1 c0]; omega)
    · exact f c0 c1 c5 c4 (PA_symm h50) h01 n51 (PA_symm h45) d3 (by
        rw [hS.dsymm c0 c4, h, hS.dsymm c4 c1]; omega)) (by
    rintro (h | h)
    · exact f c4 c3 c5 c0 h45 (PA_symm h34) n53 h50
        (by rw [hS.dsymm c4 c0, d3, hS.lsymm c4 c5, hS.lsymm c5 c0]; omega)
        (by rw [hS.dsymm c4 c0, h, hS.dsymm c3 c0, hS.lsymm c4 c3]; omega)
    · exact f c3 c4 m c0 (PA_symm hm3) h34 nm4 (PA_symm h0m)
        (by rw [hS.dsymm c3 c0, d1, hS.lsymm c3 m, hS.lsymm m c0]; omega)
        (by rw [hS.dsymm c3 c0, h, hS.dsymm c4 c0]; omega))
  have t1 := hS.lsymm c4 c3; have t2 := hS.lsymm c3 m; have t3 := hS.lsymm m c0; have t4 := hS.lsymm c5 c0
  have t5 := hS.lsymm c4 c5
  omega

lemma diam2 : ∀ y y', y ≠ y' → ¬ PA y y' → ∃ z, PA y z ∧ PA z y' := by decide +kernel

lemma S6_all (hS : Sys (seg x) D) (y y' : Fin 10) : S6 x y = S6 x y' := by
  rcases eq_or_ne y y' with rfl | h
  · rfl
  by_cases hp : PA y y'
  · exact S6_adj hS hp
  · obtain ⟨z, h1, h2⟩ := diam2 y y' h hp
    rw [S6_adj hS h1, S6_adj hS h2]

lemma cyc6 {c : Fin 6 → Fin 10} (hc : IsCyc c) : ∃ y, cycLen x c = S6 x y := by
  obtain ⟨hi, ha⟩ := hc
  have hne : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j h h' => h (hi h')
  obtain ⟨y, hy⟩ := six_center (c 0) (c 1) (ha 0) (c 2) (ha 1) (hne _ _ (by decide)) (c 3) (ha 2) (hne _ _ (by decide))
    (c 4) (ha 3) (hne _ _ (by decide)) (c 5) (ha 4) (ha 5) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
  refine ⟨y, ?_⟩
  rw [← sum_S6 hy, cycLen, Fin.sum_univ_six]
  rfl

/-- **The necessity conjecture holds for the Petersen graph**: if a graph homeomorphic to the Petersen graph is geodetic,
then (1) every path of two successive segments is a geodesic, (2) every cycle with five segments is odd, and
(3) all cycles with six segments have equal length. -/
theorem necessity : Necessity := by
  intro x hG
  have hS := sys hG
  refine ⟨fun u v w h1 h2 h3 => hS.turn h1 h2 h3, fun c hc => ?_, fun c c' hc hc' => ?_⟩
  · rw [Nat.odd_iff, cycLen, Fin.sum_univ_five]
    exact hS.odd5 (hc.2 0) (hc.2 1) (hc.2 2) (hc.2 3) (hc.2 4)
  · obtain ⟨y, hy⟩ := cyc6 (x := x) hc
    obtain ⟨y', hy'⟩ := cyc6 (x := x) hc'
    rw [hy, hy', S6_all hS y y']

/-- The edge list `ends` is the Petersen graph: the Kneser graph on the 2-subsets of a 5-set. -/
theorem petersen_eq_kneser : ∃ s : Fin 10 → Finset (Fin 5), Function.Injective s ∧ (∀ v, (s v).card = 2) ∧
    ∀ u v, PA u v ↔ Disjoint (s u) (s v) :=
  ⟨![{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}], by decide +kernel, by decide +kernel, by decide +kernel⟩

end GeodeticPetersen

