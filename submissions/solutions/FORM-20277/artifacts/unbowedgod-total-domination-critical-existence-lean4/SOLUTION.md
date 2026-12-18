# The existence problem for k-γt-critical graphs of order Δ + k

Lean file: `TotalDominationCritical.lean` (Lean 4.36.0, Mathlib; 672 declarations, only `propext`,
`Classical.choice`, `Quot.sound`; no `native_decide`).

## Question

A graph without isolated vertices is *k-γt-critical* if its total domination number is k and deleting
any vertex not adjacent to a leaf lowers it. Such a graph has order at least Δ + k. Goddard, Haynes,
Henning and van der Merwe (Discrete Math. 286 (2004), open question 5) ask for the graphs attaining
this bound. FORM-20277 is the paper of Mojdeh and Jafari Rad on that question. The question studied
since then is: **for which (k, Δ) is there a k-γt-critical graph of order Δ + k with δ ≥ 2?**

## Answer (theorem `TDC.existence_problem`)

Such a graph exists if and only if

* k = 4, Δ ≥ 2 and Δ ∉ {3, 5, 7}; or
* k ≥ 3 is odd, Δ ≥ k − 1 and (k, Δ) ∉ {(3,3), (3,5), (3,7), (5,5), (7,7)}.

## What is new and what was known

| cases | status before | source |
|---|---|---|
| k = 3 | settled | Mojdeh–Jafari Rad 2007; Chen–Sohn 2008 |
| k = 4; odd k ≥ 9; even Δ; odd Δ ≥ k + 6 | settled | Sohn–Kim–Kwon–Lee 2011 (arXiv:1001.0797) |
| (5,5) no, (5,7) yes; (7,7), (7,9) | settled | Wang–Wang, Graphs Combin. 32 (2016) |
| **(5,9) and (7,11)** | listed open in 2011 and again in the 2016 abstract; not among the cases that abstract covers | **this submission: both exist** |

* (5,9) does not come from the known gluing construction: gluing (3,a) and (3,b) gives (5,a+b), and
  a + b = 9 needs an odd a ≤ 7, for which no 3-γt-critical graph exists. It needs a new graph.
* (7,11) follows by gluing a 5-cycle to the (5,9) graph. It would also follow from Wang–Wang's (5,7)
  and the known (3,4).
* The full classification, and the nonexistence proofs in particular, are machine checked here for
  the first time as far as I know. No earlier classification theorem is assumed.

I could read only the first two pages of Wang–Wang, and not the bodies of Mojdeh–Jafari Rad or
Chen–Sohn. OpenAlex lists no paper citing Wang–Wang, and I found no later paper on the two cases.

## The new graph, (k, Δ) = (5, 9), order 14, 31 edges

    0: 5 6 7 8 9 10 11 12 13        7: 0 2 9 10
    1: 2 5                          8: 0 3 5 10 13
    2: 1 6 7                        9: 0 3 5 7
    3: 4 8 9                       10: 0 4 7 8 11
    4: 3 10 11 12 13               11: 0 4 5 10
    5: 0 1 8 9 11 12               12: 0 4 5 6
    6: 0 2 12 13                   13: 0 4 6 8

## Proof outline

1. *Structure* (`Ext.dichotomy`, `Ext.unique_nbr`). Let v have degree Δ, N = N(v), and S the other
   k − 1 vertices. Criticality forces S to be the minimum total dominating set of G − v. Replacing
   part T of S by v and a nonempty X ⊆ N gives |T| ≤ |X| whenever the result dominates. Counting the
   vertices of S that support a leaf of G[S] then shows that G[S] is a path on three vertices (so
   k = 4) or a perfect matching (so k is odd), and in the second case every vertex of N has exactly
   one neighbour in S. This gives the parity condition and Δ ≥ k − 1.
2. *Nonexistence.* For the eight sporadic pairs the structure leaves 14 block-size patterns. For each
   one a decision tree on the remaining edges (at most 4537 leaves) ends in a total dominating set
   that is too small or in a vertex whose deletion cannot lower γt. `Tree.check_sound` proves the
   checker correct and the Lean kernel evaluates it.
3. *Existence.* For k = 3 and k = 4, "cores" on N with Δ = 2 and Δ = 9 and a step Δ → Δ + 2
   (`Core3.join`, `Core4.join`). For larger odd k, gluing a 5-cycle at v takes (k, Δ) to
   (k + 2, Δ + 2) (`Good.attach`). Three explicit graphs, (5,7), (5,9) and (9,9), start the odd
   families.

## The hypothesis δ ≥ 2

`TDC.corona_critical`: for every k ≥ 3, even or odd, the corona of K_k is k-γt-critical with Δ = k and
order Δ + k. It has leaves. So Theorem 2 of arXiv:1001.0797 ("m = 4 or m ≥ 3 is odd") needs δ ≥ 2 in
its statement; its proof assumes it.

## Scope

This decides for which (k, Δ) such graphs exist. It does not describe all of them, which is the
literal wording of open question 5 of Goddard et al.; `Ext.dichotomy` and `Ext.unique_nbr` only give
their coarse structure.

## Reproduce

    python tools/lean_check.py submissions/solutions/FORM-20277/artifacts/unbowedgod-total-domination-critical-existence-lean4/TotalDominationCritical.lean
