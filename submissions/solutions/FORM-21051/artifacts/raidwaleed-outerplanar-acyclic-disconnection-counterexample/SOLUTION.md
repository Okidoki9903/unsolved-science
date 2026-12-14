# FORM-21051: Lean 4 formalization of Vargas Koch–Vogl (2024), Theorem 17

## The problem (verbatim)

Figueroa, Hernández-Cruz and Olsen (2017) relate τ₁ and →ω. For a graph, τ₁ is the maximum over
orientations of the minimum feedback arc set size. →ω is the minimum over orientations of the
acyclic disconnection.

- Their **Theorem 15**: "If G is an outerplanar graph, then →ω(G) + τ₁(G) = |V(G)|."
- Their **Problem 1**: "Characterize the graphs G such that, →ω(G) + τ₁(G) = |V(G)|."
- After Problem 1 they ask whether the equality holds for every planar graph.

## The answer (published)

The answer is from L. Vargas Koch and L. Vogl, *The connection of the acyclic disconnection and
feedback arc sets – On an open problem of Figueroa et al.*, Discrete Mathematics 347(6) (2024)
113958, https://doi.org/10.1016/j.disc.2024.113958 (open access, CC BY 4.0).

- **Theorem 17**: "There exists an outerplanar graph G on 9 vertices such that τ₁(G) > 9 − →ω(G)."
- This disproves Theorem 15 of Figueroa et al. (2017), and the equality also fails for planar
  graphs.
- The authors remark that the same example breaks the per-orientation identity
  τ₁(D) + →ω(D) = |V(G)|, called (DC).
- All credit for the result and the example goes to Vargas Koch and Vogl. This package only
  checks their Theorem 17 in Lean. It claims no novelty.

The refuted paper is A. P. Figueroa, C. Hernández-Cruz, M. Olsen, Discrete Math. 340(7) (2017)
1514–1521, https://doi.org/10.1016/j.disc.2017.02.012.

## What the Lean file proves

The file is `AcyclicDisconnectionOuterplanar.lean`, in namespace `FORM21051`.

**Definitions.** They hold for any simple graph and follow Definitions 1–2 of the paper:

- `IsAcyclic`: no directed closed walk.
- `IsOrientation`: every edge gets exactly one direction.
- `IsFeedbackArcSet` and `tau1`: the minimum size of a feedback arc set.
- `IsExtAcyclicColoring`: a surjection onto `Fin ω` with `ω > 0` whose non-monochromatic arcs
  are acyclic.
- `acycDisc`: the largest number of colours of such a colouring.
- `tau1G`: the maximum of `tau1` over orientations.
- `acycDiscG`: the minimum of `acycDisc` over orientations.
- `IsOuterplanar`: a non-crossing circle drawing.

**The graph.** `G9` is the graph of Fig. 4: the outer cycle 0-1-…-8-0 plus the chords {0,2},
{2,4}, {4,6}, {6,8}, {0,4}, {4,8}. The red vertices of Fig. 4 are the even ones. STATEMENT.md
maps the figure's vertices to these indices.

**Theorems.**

- `G9_isOuterplanar`: in the order 0,…,8 no two edges cross (`decide`).
- `Dw_isOrientation`: `Dw` (the whirlpool orientation, every face a directed triangle) is an
  orientation of `G9`.
- `five_le_card_of_isFeedbackArcSet_Dw`: every feedback arc set of `Dw` has at least 5 arcs.
- `five_le_tau1_Dw` and `tau1G_G9_ge`: τ₁(Dw) ≥ 5 and τ₁(G9) ≥ 5.
- `phi_isExtAcyclicColoring`: for every orientation D of `G9`, the colouring `phi` of Fig. 4 is
  externally acyclic with 5 colours. `phi` gives all red vertices one colour and each white
  vertex its own colour.
- `five_le_acycDisc` and `acycDiscG_G9_ge`: →ω(D) ≥ 5 for every orientation, so →ω(G9) ≥ 5.
- `theorem17`: `IsOuterplanar G9`, `|Fin 9| = 9`, `9 < τ₁(G9) + →ω(G9)`, and `9 − →ω(G9) < τ₁(G9)`.
- `theorem17_exists`: the paper's statement, as an existential over finite types.
- `dc_fails`: `Dw` is an orientation with τ₁(Dw) + →ω(Dw) > 9.
- `figueroa_theorem15_false`:
  `¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsOuterplanar G → tau1G G + acycDiscG G = Fintype.card V`.

**Side lemmas.** These show the ℕ-valued `sSup`/`sInf` are real maxima and minima here, not
junk values:

- `isFeedbackArcSet_univ`: the set of all arcs is a feedback arc set, so the infimum is over a
  nonempty set.
- `tau1_le_card`: τ₁ is bounded over orientations.
- `le_card_of_isExtAcyclicColoring`: a colouring uses at most |V| colours.
- `Dw` witnesses that the set of orientations is nonempty.

## Exactly which bounds are proved, and how

Theorem 17 needs only τ₁(G9) + →ω(G9) ≥ 10. Both lower bounds are proved for **all** objects,
not from one witness.

- **τ₁(G9) ≥ 5.** Take any feedback arc set F of `Dw`.
  - F must contain an arc of each of the five directed triangles {0,1,2}, {2,3,4}, {4,5,6},
    {6,7,8}, {0,4,8}. If it missed one, the triangle would survive as a directed cycle.
  - These triangles are pairwise arc-disjoint, so tagging each arc by its triangle gives
    |F| ≥ 5.
  - τ₁(G9) is a maximum over orientations, so it is at least τ₁(Dw) ≥ 5.
  - This argument is direct. It does not use Lemma 14 of the 2024 paper (= Lemma 13 of Figueroa
    et al. (2017)), which the paper cites for τ₁(G) = 5.
- **→ω(G9) ≥ 5.** Take any orientation D; all 2¹⁵ are covered by one symbolic argument, not by
  enumeration.
  - `phi` is surjective onto 5 colours.
  - Every arc that `phi` does not delete joins consecutive vertices i, i+1 (`decide` over the
    81 vertex pairs).
  - The lemma `isAcyclic_of_path` shows that an antisymmetric relation along a path is acyclic.
  - So →ω(D) ≥ 5 for every D, and the minimum over orientations is ≥ 5.

**Not proved in Lean:** the upper bounds τ₁(G9) ≤ 5 and →ω(G9) ≤ 5. The disproof does not need
them, and the paper itself proves only →ω(G) ≥ 5. An exhaustive C program (in the package folder
as `check/bruteforce.c`, output in `check/bruteforce_output.txt`) runs over all 32768
orientations. It finds max τ₁(D) = 5 and min →ω(D) = 5, so both values are exactly 5. This is a
cross-check only.

## Reading choices

- A digraph is an arc relation. "Acyclic" means no `Relation.TransGen` loop, i.e. no directed
  cycle.
- The paper's colour set [ω] = {1,…,ω} becomes `Fin ω`.
- The paper's max and min become ℕ `sSup`/`sInf`. The side lemmas above show these are attained
  values for finite graphs.
- The paper's inequality τ₁(G) > 9 − →ω(G) uses ℕ subtraction in Lean, which truncates at 0.
  `theorem17_exists` states it in that form. `theorem17` also proves the additive form
  `9 < τ₁(G9) + →ω(G9)`, which does not depend on truncation.
- **Outerplanarity is encoded combinatorially.** A graph counts as outerplanar when some vertex
  order exists in which no edges {a,c}, {b,d} interleave as a < b < c < d. That is a drawing
  with all vertices on a circle and non-crossing straight chords (a one-page book embedding).
  - Bernhart and Kainen showed that book thickness one is equivalent to outerplanarity (J.
    Combin. Theory Ser. B 27 (1979) 320–331). That equivalence is not formalized.
  - The counterexample needs only the easy direction: a non-crossing chord drawing is a planar
    drawing with every vertex on the outer face.
  - Planarity is not defined in Lean, so the answer for planar graphs follows from
    "outerplanar ⇒ planar" outside the formal statement.
- The graph's edges were read from Fig. 4. They form a triangulated 9-gon, which matches the
  interior dual drawn on the right of Fig. 4.

## Not formalized

- Theorem 7, the characterization of (DC) that answers Figueroa et al.'s Problem 2, which is the
  "open problem" of the title.
- Theorems 11 and 16 and Corollary 15 (almost trees and wheels).
- Lemmas 13 and 14 of Figueroa et al. (2017), the interior dual and β′(T).
- Planarity in general.

## Limits

- Compiled with Lean 4.33.1 and Mathlib v4.33.1, through `bash .oma/scratch/lean_slot.sh`:
  exit 0, no errors, no warnings.
- `#print axioms` (on a temporary copy, since removed) for `theorem17`, `theorem17_exists`,
  `dc_fails`, `figueroa_theorem15_false`, `tau1G_G9_ge` and `acycDiscG_G9_ge` gives
  `[propext, Classical.choice, Quot.sound]`.
- Not tested on the site's Lean/Mathlib v4.36.0. The proofs use `decide` only on finite
  statements about the 9 vertices (the largest is the crossing check in `G9_isOuterplanar`, at
  most 9⁴ cases), plus `omega`, `interval_cases` and long-stable lemma names (`le_csSup`,
  `le_csInf`, `Nat.sInf_le`, `Finset.card_le_card`, `Finset.card_image_le`,
  `Fintype.card_le_of_surjective`).
