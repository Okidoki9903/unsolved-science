import Mathlib

/-!
# Earth–Moon problem (MATH-10210)
Source: https://en.wikipedia.org/wiki/Earth%E2%80%93Moon_problem
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- Fáry's theorem justifies straight-line drawings for planar graphs. -/
def EarthMoonPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
    (∀ u v w, G.Adj u v → w ≠ u → w ≠ v → p w ∉ segment ℝ (p u) (p v)) ∧
    (∀ u v x y, G.Adj u v → G.Adj x y → ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) →
      segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆ p '' (({u, v} : Set (Fin n)) ∩ {x, y}))

/-- EarthMoonBiplanar graphs are the union of two planar graphs. Layers need not be edge-disjoint. -/
def EarthMoonBiplanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ H K : SimpleGraph (Fin n), EarthMoonPlanar H ∧ EarthMoonPlanar K ∧ G = H ⊔ K

/-- The Earth-Moon problem asks for the chromatic number of biplanar graphs. -/
noncomputable def EarthMoonProblem (c : ℕ) : Prop :=
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)), EarthMoonBiplanar G → G.Colorable c) ∧
  (∀ d : ℕ, d < c → ∃ (n : ℕ) (G : SimpleGraph (Fin n)), EarthMoonBiplanar G ∧ ¬ G.Colorable d)

/-- Every planar graph is biplanar. -/
theorem earthMoonBiplanar_of_planar {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : EarthMoonPlanar G) : EarthMoonBiplanar G :=
  ⟨G, G, h, h, (sup_idem G).symm⟩

/-- A subgraph of a planar graph is planar. -/
theorem earthMoonPlanar_mono {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hHG : H ≤ G) (hG : EarthMoonPlanar G) : EarthMoonPlanar H := by
  obtain ⟨p, hp, h1, h2⟩ := hG
  exact ⟨p, hp, fun u v w huv hw1 hw2 => h1 u v w (hHG huv) hw1 hw2,
    fun u v x y huv hxy hne => h2 u v x y (hHG huv) (hHG hxy) hne⟩
