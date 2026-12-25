# The QAOA large loop conjecture is false

## Target

Wurtz and Lykov (Phys. Rev. A 104, 052419; arXiv:2107.00677), the source of FORM-22035, state two
conjectures, both going back to Wurtz and Love (arXiv:2010.11209):

> **Large Loop conjecture:** The worst-case graphs for fixed p are bipartite and have no cycles less
> than 2p+2.
>
> **Fixed Angle conjecture:** Any graph evaluated at fixed angles optimal to the tree subgraph will
> have an approximation ratio larger than the guarantee.

Here C_p(G) is the best depth-p QAOA approximation ratio for MaxCut, the expected cut maximised over
all 2p angles and divided by the MaxCut value. The comparison is among regular graphs of one degree.

## Prior art

Binkowski, *Refuting the QAOA fixed-angle conjecture* (arXiv:2609.27703, September 2026), refutes the
**second** conjecture with K_{9,9} at p = 2, d = 9 (interval arithmetic). It proves that K_{9,9} is not
a counterexample to the **first** (Corollary 11) and says the first is not refuted. The same paper
proves the fixed-angle conjecture, and so the large loop inequality, for p = 1 and for d ≤ 2. Wurtz
and Love proved both for d = 3, p ≤ 2. None of these cases overlaps with the result below, which needs
p = 2 and large d. We found no earlier refutation of the large loop conjecture (search, November 2026).

## Result

Let p = 2 and d = (2τ)^4, with τ large. There is a **connected** bipartite d-regular graph G with

    C_2(G) < C_2(H)   for every d-regular bipartite H with girth at least 6,

and such H exist. So no large-loop graph is a worst-case graph, and the conjecture is false. Both
maximisations are over all angles; nothing is fixed in advance. `no_fixed_angles` states the
consequence that no choice of depth-2 angles reaches the guarantee on G. This reproves the failure of
the second conjecture for these degrees, which is Binkowski's result in kind, not in degree.

## Proof idea

1. *Values in closed form.* At an edge whose neighbourhood has no 4-cycles, the two-layer correlation
   is c₂²T₁ + 2c₂s₂T₂ + s₂²T₄ with explicit T₁, T₂, T₄ (`corr_tree`). Here cᵢ, sᵢ are the cosine and
   sine of 2βᵢ, and T₁ is the one-layer value.
2. *Twins kill everything but one layer.* Replace every vertex of a girth-six graph by t twins, with
   d = t^4. The second phase layer then sees group sums whose fluctuations are √t times larger. Each
   group contributes a factor of modulus at most 1 - c/t², and there are t³ - 1 groups. So T₂ and T₄
   are exponentially small in t and only c₂²T₁ survives (`gain`, `corr_blow`). This holds unless the
   angles are degenerate: s₁ ≈ 0, |sin γᵢ|√d near 0, or |sin γᵢ|√d large.
3. *Degenerate angles.* There the girth-six value is at most 1.15 times its one-layer bound (`nd`).
   Explicit angles give strictly more than that (`tree_lower`: 0.75/√(d-1), against 1.15·0.607/√(d-1)).
4. *Mixture.* Take a graph that is mostly girth six, with a smaller twin region. Degenerate angles lose
   on the girth-six part. Non-degenerate angles cannot beat the optimum there, and they lose on the
   twin part. Every choice of angles therefore falls below the girth-six optimum.
5. *Connectedness.* Levels arranged in a cycle use consecutive blocks of slopes and abscissae of the
   incidence relation y = mx + c over a prime field. Every level carries the same weight d/2, so the
   two regions join with all degrees equal to d. Only 12 pairs of levels are affected by the seams.

## Scope

- Refuted: the large loop conjecture for general regular graphs, through p = 2 and large d = (2τ)^4.
  The threshold is explicit in principle but astronomically large (τ ≥ 10^7 is assumed, for
  convenience).
- Not addressed: d = 3 at p ≥ 3 (the case behind the paper's comparison with Goemans–Williamson),
  small degrees, and p ≥ 3 in general. The paper's numerical claims on 3-regular graphs with at most
  16 vertices are unaffected.
- Numerical sanity check, not part of the proof: at the optimal girth-six angles, with
  Γ = (value - 1/2)·√d, the girth-six graph has Γ ≈ 0.4076, and the t-twin blow-up has Γ ≈ 0.382,
  0.338, 0.302 for t = 4, 5, 6. The connected counterexample itself is too large to simulate.
- The mixer exp(-iβΣX) is defined in Lean as the tensor power of exp(-iβX), given by its entries cos β
  and -i sin β. That identification is standard and is not itself a Lean theorem.

## Lean

`LargeLoop.lean` (Lean 4.36.0, Mathlib v4.36.0). Main statements, at the end of the file:
`LargeLoopConjecture`, `not_largeLoopConjecture`, `no_largeLoop_is_worst`, `no_fixed_angles`.
`LargeLoopConjecture` quantifies only over connected G, which makes the refutation stronger.

    python tools/lean_check.py <path>/LargeLoop.lean
