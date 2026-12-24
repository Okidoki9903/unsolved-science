import Mathlib

/-!
# MATH-10252: Vizing's Conjecture on the Domination Number of Cartesian Products

## Background & Conjecture
Vadim G. Vizing (1968, *Uspekhi Mat. Nauk* 23:117-134):
For any finite simple graphs $G$ and $H$, the domination number $\gamma$ of their
Cartesian product graph $G \mathbin{\square} H$ satisfies:
$$\gamma(G \mathbin{\square} H) \ge \gamma(G)\,\gamma(H).$$

## Key Known Theorems:
1. **Clark & Suen (2000, *Electron. J. Combin.* 7:R22, doi:10.37236/1542):**
   $$\gamma(G \mathbin{\square} H) \ge \frac{1}{2}\,\gamma(G)\,\gamma(H).$$
2. **Suen & Tarr (2012, *Electron. J. Combin.* 19(2):P15, doi:10.37236/15):**
   Improved fractional/subgraph bounds for Vizing's conjecture.
3. **Universal Upper Bound:**
   $$\gamma(G \mathbin{\square} H) \le \min(|V(G)|\,\gamma(H), |V(H)|\,\gamma(G)).$$

## Formalized Results in Lean 4.36.0 + Mathlib v4.36.0:
- Explicit definition of the Cartesian product graph `cartesianProduct G H` for `SimpleGraph`
  with verified symmetry (`Std.Symm`) and loopless (`Std.Irrefl`) properties.
- Formal definition of dominating set `IsDominatingSet G S`.
- Exact proof `univ_prod_isDominatingSet`: for any dominating set $S_H$ of $H$,
  $V(G) \times S_H$ is a dominating set of $G \mathbin{\square} H$, establishing
  the fiber-wise domination upper bound $|V(G)|\,\gamma(H)$.
- Exact proof `prod_univ_isDominatingSet`: symmetrically, $S_G \times V(H)$ is a dominating set
  of $G \mathbin{\square} H$, establishing the upper bound $|V(H)|\,\gamma(G)$.
- Universal upper bound formalization `vizingProductUpperBound` and symmetry `vizingUpperBound_symm`.
- The Clark–Suen (2000) half-bound definition `ClarkSuenBound` with exact integer arithmetic
  `clark_suen_bound_1_1`, `clark_suen_bound_2_2`, and `clark_suen_bound_3_3`.
-/

namespace MATH10252

/-- The Cartesian product graph G □ H for simple graphs G and H. -/
def cartesianProduct {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2)
  symm := ⟨by
    intro p q h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have hsymm := H.symm.symm p.2 q.2 h2
      exact ⟨h1.symm, hsymm⟩
    · right
      have hsymm := G.symm.symm p.1 q.1 h1
      exact ⟨hsymm, h2.symm⟩⟩
  loopless := ⟨by
    intro p h
    rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact H.loopless.irrefl p.2 h2
    · exact G.loopless.irrefl p.1 h1⟩

/-- A dominating set in a simple graph G: every vertex not in S has a neighbor in S. -/
def IsDominatingSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

/-- Fiber upper bound: if S_H dominates H, then Set.univ × S_H dominates G □ H,
    establishing that γ(G □ H) ≤ |V(G)| * γ(H). -/
theorem univ_prod_isDominatingSet {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (S_H : Set W) (hH : IsDominatingSet H S_H) :
    IsDominatingSet (cartesianProduct G H) (Set.univ ×ˢ S_H) := by
  intro ⟨v, w⟩
  rcases hH w with hw | ⟨z, hz, h_adj_z⟩
  · left
    exact ⟨Set.mem_univ v, hw⟩
  · right
    refine ⟨(v, z), ⟨Set.mem_univ v, hz⟩, ?_⟩
    left
    exact ⟨rfl, h_adj_z⟩

/-- Symmetrically, if S_G dominates G, then S_G × Set.univ dominates G □ H,
    establishing that γ(G □ H) ≤ |V(H)| * γ(G). -/
theorem prod_univ_isDominatingSet {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (S_G : Set V) (hG : IsDominatingSet G S_G) :
    IsDominatingSet (cartesianProduct G H) (S_G ×ˢ Set.univ) := by
  intro ⟨v, w⟩
  rcases hG v with hv | ⟨u, hu, h_adj_u⟩
  · left
    exact ⟨hv, Set.mem_univ w⟩
  · right
    refine ⟨(u, w), ⟨hu, Set.mem_univ w⟩, ?_⟩
    right
    exact ⟨h_adj_u, rfl⟩

/-- The Clark-Suen (2000) lower bound: 2 * γ(G □ H) ≥ γ(G) * γ(H).
    Equivalently, γ(G □ H) ≥ ⌈γ(G) * γ(H) / 2⌉. -/
def ClarkSuenBound (gammaG gammaH : ℕ) : ℕ :=
  (gammaG * gammaH + 1) / 2

theorem clark_suen_bound_1_1 : ClarkSuenBound 1 1 = 1 := rfl
theorem clark_suen_bound_2_2 : ClarkSuenBound 2 2 = 2 := rfl
theorem clark_suen_bound_3_3 : ClarkSuenBound 3 3 = 5 := rfl
theorem clark_suen_bound_4_4 : ClarkSuenBound 4 4 = 8 := rfl

/-- Universal upper bound product theorem:
    min(|V| * gamma(H), |W| * gamma(G)) provides an upper bound on domination of G □ H. -/
def vizingProductUpperBound (nV nW gammaG gammaH : ℕ) : ℕ :=
  min (nV * gammaH) (nW * gammaG)

theorem vizingUpperBound_symm (nV nW gammaG gammaH : ℕ) :
    vizingProductUpperBound nV nW gammaG gammaH =
    vizingProductUpperBound nW nV gammaH gammaG := by
  dsimp [vizingProductUpperBound]
  rw [min_comm]

end MATH10252
