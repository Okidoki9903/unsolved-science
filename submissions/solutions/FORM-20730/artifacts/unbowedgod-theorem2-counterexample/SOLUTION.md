# FORM-20730: Theorem 2 of the source paper is false

Source: F. Miao, W. Fan, M. Chellali, R. Khoeilar, S. M. Sheikholeslami, M. Soroudi, *On Two Open Problems on Double Vertex-Edge Domination in Graphs*, Mathematics 2019, 7(11), 1010, doi:10.3390/math7111010 (open access, full text read).

## What the paper asks and claims

Page 2, verbatim:

> Moreover, the authors [11] posed these two problems.
> Problem 1. Characterize all connected graphs G with γ_dve(G) = γ_2(G).
> Problem 2. Characterize all nontrivial trees T with γ_dve(T) = γ_t(T).
>
> In this paper, we settle the above open problems for trees by providing a constructive characterization of all trees T with γ_dve(T) = γ_2(T) or γ_dve(T) = γ_t(T).

Page 6, verbatim:

> Theorem 2. Let T be a tree of order n ≥ 2. Then γ_2(T) = γ_dve(T) if and only if T ∈ F.

Here F is the family of Section 3: all trees obtained from P_2 or P_3 by Operations T_1, …, T_6. The catalog entry names the paper's title and no question. The paper itself reports both problems as settled for trees, Problem 1 for general connected graphs is left open.

## The finding

**Theorem 2 is false.** Let Tc be the tree of order 18 that consists of two adjacent vertices, each of which carries one pendant path with three vertices and one pendant path with five vertices:

edges 01; 12, 23, 34, 45, 56; 17, 78, 89; 0-10, 10-11, 11-12, 12-13, 13-14; 0-15, 15-16, 16-17.

Then γ_2(Tc) = γ_dve(Tc) = 10, but Tc is not in F. So Problem 1 is not settled for trees by this paper.

Lean statements (`DveTrees.lean`, namespace `DveTrees`):

* `theorem2_false : Tc.IsTree ∧ twoNum Tc = 10 ∧ dveNum Tc = 10 ∧ ∀ (V : Type) (G : SimpleGraph V), Fam V G → IsEmpty (G ≃g Tc)`
* `not_paperTheorem2 : ¬ PaperTheorem2`, where `PaperTheorem2` is the quoted theorem for all trees on `Fin n`, n ≥ 2.
* `subcase_1_9_gap` pins down the wrong step of the published proof.

## Where the published proof fails

Subcase 1.9 (i), page 8: T' = T − T_{v4}, "let S be a γ_dve(T')-set containing no leaf. Clearly, S ∩ N_{T'}[v5] ≠ ∅". If deg_T(v5) = 2, then v5 is a leaf of T', and the edge at v5 can be ve-dominated twice by vertices at distance two from v5. In Tc the diametral path is 14, 13, 12, 11, 10, 0, 1, 2, …, 6, so v5 = 10. The set {1, 4, 5, 7, 8, 15, 16} is a dve-dominating set of T' without leaves, and it avoids N[10] = {10, 0}. Here γ_dve(T') = 7 and γ_2(T') = 8 (brute force), so T' is not in the class and the induction breaks.

## Proof that Tc is not in F

γ_dve(Tc) ≥ 10: the edges 56, 89, 13-14, 16-17 force two vertices each from four disjoint triples, the edges 23 and 10-11 force one more vertex each from {1,2,3} and {0,10,11}. The set {2,4,6,7,9,10,12,14,15,17} is 2-dominating, and every 2-dominating set is a dve-dominating set.

If Tc were in F, look at the last operation. Only T_5 fits the structure, and it leaves Tc without one of the two P_4 ends. For that tree of order 14 only T_5 fits again (leaving the tree of order 10 in which 0 and 1 carry a leaf and a P_3 each) or T_4 (leaving P_9 with u its fourth vertex). For the tree of order 10 only T_4 fits, leaving P_5 with u its second vertex. Operation T_4 needs u ∈ W^4, so no minimum dve-dominating set may contain u. Both times one does: {0, 12, 13, 15, 16} in P_9 and {0, 15, 16} in P_5. `key` proves this by induction over the family, for embeddings into Tc.

## Definitions, compared with the paper

| Lean | Paper |
|---|---|
| `VeDom` | v ve-dominates every edge incident to a vertex of N[v] (p. 2) |
| `IsDve`, `dveNum` | every edge ve-dominated by at least two vertices of S; minimum size |
| `IsTwoDom`, `twoNum` | every vertex outside S has two neighbours in S; minimum size |
| `IsAlmost`, `almostNum`, `W1` | Definition 1 and W^1_G |
| `W3` | some γ_2-set contains u |
| `W4` | no γ_dve-set contains u. Definition 2 prints "no dve-dominating set S", without minimality. That set is empty for every graph, since V is dve-dominating, so it cannot be meant, and the proofs use the minimum version. `W4printed.w4` shows that the printed version only makes the family smaller, so the counterexample covers both readings |
| `attach G u K w` | adding K and the edge uw |
| `Pend2`, `Pend3` | the pendant paths u x1 x2 and u x1 x2 x3 |
| `Hk` | the star K_{1,k} with every edge subdivided twice |
| `Fam` | the family F, one constructor for P_2, P_3 and each operation. Trees are unlabeled in the paper, so membership is stated up to isomorphism |

`fam_example` shows that the operations can be applied.

## Independent checks and limits

* `check_tree.py` computes γ_2 = γ_dve = 10 for Tc by brute force over all vertex sets.
* `scan_trees.js` (Node, argument: maximal order) runs over all trees and tests Theorems 2 and 3 through inverse operations. Up to order 20 (823065 trees of that order) the only violation found is Tc. No violation of the sufficiency part (Theorem 1) and none of Theorem 3, the γ_t characterization, was found up to order 20. This scan is a computation and not a Lean proof. The printed proof of Theorem 3 treats only deg(v6) = 3 in its case (d).
* Not claimed: a corrected characterization. Problem 1 stays open, for general graphs and, as far as this paper goes, for trees.

## Prior art and searches (30 November 2026)

Crossref lists no update, correction or relation for the DOI. OpenAlex and Semantic Scholar list one citing paper (*Total vertex-edge domination in trees*, 2021). Chen and Sohn, *Double vertex-edge domination in trees* (Bull. Korean Math. Soc. 2022), was searched in full text and does not mention this paper. Web search for "double vertex-edge domination trees characterization corrigendum counterexample" found nothing. An earlier spec audit of this ID by another contributor in pull request 2747 was withdrawn by its filer. It concerned the missing question in the abstract and not this error.
