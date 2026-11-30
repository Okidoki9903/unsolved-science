import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.Rotate

/-!
# Bipartiteness of rotation-quotiented Tantrix graphs

For each number of named colors, use every word with two occurrences of each
color. Vertices are rotation classes. An edge exchanges two distinct colors at
neighboring positions around the circle. This is one of the conventions in
Burgiel and El-Hashash, "Open questions on Tantrix graphs", §§4–5.
-/

namespace Tantrix

section Inversions

variable {α : Type*} [LinearOrder α]

/-- Count strict inversions, so equal colors make no contribution. -/
def inversions : List α → ℕ
  | [] => 0
  | a :: tail => tail.countP (fun b => decide (b < a)) + inversions tail

private theorem inversions_snoc (w : List α) (a : α) :
    inversions (w ++ [a]) = inversions w + w.countP (fun b => decide (a < b)) := by
  induction w with
  | nil => simp [inversions]
  | cons b w ih =>
    simp only [List.cons_append, inversions, ih, List.countP_append, List.countP_cons,
      List.countP_nil]
    omega

private theorem count_trichotomy (w : List α) (a : α) :
    w.countP (fun b => decide (b < a)) +
      w.countP (fun b => decide (a < b)) + w.count a = w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rcases lt_trichotomy b a with h | rfl | h
    · have hn : ¬a < b := not_lt_of_ge h.le
      simp only [List.countP_cons, h, hn, decide_true, decide_false, Bool.false_eq_true,
        if_false, if_true, Nat.add_zero, List.count_cons_of_ne h.ne, List.length_cons]
      omega
    · simp only [List.countP_cons, lt_irrefl, decide_false, Bool.false_eq_true,
        if_false, Nat.add_zero, List.count_cons_self, List.length_cons]
      omega
    · have hn : ¬b < a := not_lt_of_ge h.le
      simp only [List.countP_cons, h, hn, decide_true, decide_false, Bool.false_eq_true,
        if_false, if_true, Nat.add_zero, List.count_cons_of_ne h.ne', List.length_cons]
      omega

/-- Swapping consecutive colors in increasing order creates exactly one
inversion, independently of the surrounding word. -/
theorem inversions_swap_of_lt (p q : List α) {a b : α} (h : a < b) :
    inversions (p ++ b :: a :: q) = inversions (p ++ a :: b :: q) + 1 := by
  induction p with
  | nil =>
    have hn : ¬ b < a := not_lt_of_ge h.le
    simp only [List.nil_append, inversions, List.countP_cons, h, hn, decide_true,
      decide_false, Bool.false_eq_true, if_false, if_true, Nat.add_zero]
    omega
  | cons x p ih =>
    simp only [List.cons_append, inversions, ih, List.countP_append, List.countP_cons]
    omega

theorem inversionParity_swap_ne (p q : List α) {a b : α} (h : a ≠ b) :
    inversions (p ++ a :: b :: q) % 2 ≠ inversions (p ++ b :: a :: q) % 2 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hs := inversions_swap_of_lt p q hlt
    omega
  · have hs := inversions_swap_of_lt p q hgt
    omega

end Inversions

/-- A linear representative of a tile with two occurrences of each named color. -/
def Word (n : ℕ) := {w : List (Fin n) // w.length = 2 * n ∧ ∀ a, w.count a = 2}

private theorem parity_move_head {n : ℕ} (a : Fin n) (tail : List (Fin n))
    (hlen : (a :: tail).length = 2 * n) (hcount : (a :: tail).count a = 2) :
    inversions (a :: tail) % 2 = inversions (tail ++ [a]) % 2 := by
  have ht := count_trichotomy tail a
  rw [List.length_cons] at hlen
  rw [List.count_cons_self] at hcount
  rw [inversions_snoc]
  simp only [inversions]
  omega

def rotatedWord {n : ℕ} (w : Word n) (k : ℕ) : Word n :=
  ⟨w.val.rotate k, by
    refine ⟨(List.length_rotate _ _).trans w.property.1, ?_⟩
    intro a
    exact ((List.rotate_perm _ _).count_eq a).trans (w.property.2 a)⟩

private theorem parity_rotate_one {n : ℕ} (w : Word n) :
    inversions (w.val.rotate 1) % 2 = inversions w.val % 2 := by
  obtain ⟨w, hlen, hc⟩ := w
  cases w with
  | nil => simp
  | cons a tail =>
    change inversions ((a :: tail).rotate 1) % 2 = inversions (a :: tail) % 2
    have hr : (a :: tail).rotate 1 = tail ++ [a] := by simp
    rw [hr]
    exact (parity_move_head a tail hlen (hc a)).symm

/-- Changing the cut of a cyclic word preserves the inversion parity. -/
theorem parity_rotate {n : ℕ} (w : Word n) (k : ℕ) :
    inversions (w.val.rotate k) % 2 = inversions w.val % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    change inversions (w.val.rotate (k + 1)) % 2 = inversions w.val % 2
    rw [← List.rotate_rotate]
    exact (parity_rotate_one (rotatedWord w k)).trans ih

def rotationSetoid (n : ℕ) : Setoid (Word n) where
  r w u := w.val.IsRotated u.val
  iseqv :=
    ⟨fun w => List.IsRotated.refl w.val,
     fun h => List.IsRotated.symm h,
     fun h k => List.IsRotated.trans h k⟩

/-- The rotation classes of words, with reflections left distinct. -/
abbrev Tile (n : ℕ) := Quotient (rotationSetoid n)

def tile {n : ℕ} (w : Word n) : Tile n := Quotient.mk (rotationSetoid n) w

/-- Inversion parity, descended to the actual graph vertices. -/
def color {n : ℕ} : Tile n → Fin 2 :=
  Quotient.lift
    (fun w : Word n => ⟨inversions w.val % 2, Nat.mod_lt _ (by decide)⟩)
    (fun w u h => by
      change w.val.IsRotated u.val at h
      obtain ⟨k, hk⟩ := h
      apply Fin.ext
      change inversions w.val % 2 = inversions u.val % 2
      rw [← hk]
      exact (parity_rotate w k).symm)

private def exchange {n : ℕ} (x y : Tile n) : Prop :=
  ∃ (w u : Word n) (p q : List (Fin n)) (a b : Fin n),
    tile w = x ∧ tile u = y ∧ a ≠ b ∧
      w.val = p ++ a :: b :: q ∧ u.val = p ++ b :: a :: q

private theorem exchange_color_ne {n : ℕ} {x y : Tile n} (h : exchange x y) :
    color x ≠ color y := by
  obtain ⟨w, u, p, q, a, b, rfl, rfl, hne, hw, hu⟩ := h
  intro hcolor
  have hv := congrArg Fin.val hcolor
  change inversions w.val % 2 = inversions u.val % 2 at hv
  rw [hw, hu] at hv
  exact inversionParity_swap_ne p q hne hv

/-- The simple undirected graph of adjacent swaps on rotation classes. An
exchange can be witnessed at any cut, including across the original cut. -/
def tantrixGraph (n : ℕ) : SimpleGraph (Tile n) where
  Adj := exchange
  symm := ⟨by
    intro x y h
    obtain ⟨w, u, p, q, a, b, hw, hu, hne, hl, hr⟩ := h
    exact ⟨u, w, p, q, b, a, hu, hw, hne.symm, hr, hl⟩⟩
  loopless := ⟨fun _ h => exchange_color_ne h rfl⟩

theorem adj_of_internal_swap {n : ℕ} (w u : Word n)
    (p q : List (Fin n)) {a b : Fin n} (hne : a ≠ b)
    (hw : w.val = p ++ a :: b :: q) (hu : u.val = p ++ b :: a :: q) :
    (tantrixGraph n).Adj (tile w) (tile u) :=
  ⟨w, u, p, q, a, b, rfl, rfl, hne, hw, hu⟩

/-- The exchange across the first/last boundary is included: cut one side
later so that the swapped entries become the final two positions. -/
theorem adj_of_boundary_swap {n : ℕ} (w u : Word n)
    (middle : List (Fin n)) {a b : Fin n} (hne : a ≠ b)
    (hw : w.val = a :: (middle ++ [b])) (hu : u.val = b :: (middle ++ [a])) :
    (tantrixGraph n).Adj (tile w) (tile u) := by
  have h₁ : tile (rotatedWord w 1) = tile w :=
    (Quotient.sound (show (rotationSetoid n).r w (rotatedWord w 1) from ⟨1, rfl⟩)).symm
  have h₂ : tile (rotatedWord u 1) = tile u :=
    (Quotient.sound (show (rotationSetoid n).r u (rotatedWord u 1) from ⟨1, rfl⟩)).symm
  rw [← h₁, ← h₂]
  apply adj_of_internal_swap _ _ middle [] hne.symm
  · change w.val.rotate 1 = middle ++ [b, a]
    simp [hw, List.append_assoc]
  · change u.val.rotate 1 = middle ++ [a, b]
    simp [hu, List.append_assoc]

/-- For every number of colors, the Tantrix graph is bipartite. -/
theorem tantrixGraph_isBipartite (n : ℕ) : (tantrixGraph n).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk color (fun h => exchange_color_ne h)⟩

end Tantrix
