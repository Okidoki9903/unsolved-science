# A 5-γt-critical graph of order Δ(G)+5 with Δ(G) = 9 and δ(G) ≥ 2, and the remaining cases k = 5, 7

Problem id: FORM-20277.

## 0. Summary

**Update 2: (7, 7) is now a theorem, so all six open cases are settled here.**
* **New result.** A short hand proof shows that no 7-γt-critical graph of order 14 = Δ+7 with Δ = 7 and δ ≥ 2 exists. Full proof and checks are in `case77/solution77.md` (Theorem 1) and `case77/verify77.py` (stdlib, about 25 s, ALL CHECKS PASSED).
* **How the proof works.**
  * It uses the structure lemma of Sohn et al. (re-proved there) and criticality at the two vertices x_1, x_2 of the size-2 class.
  * A minimum total dominating set of G − x_i that avoids N(x_i) has a trace A_i ⊆ N(v). A_i is "closed" at every vertex except x_i, and closedness is preserved under unions.
  * This forces an explicit "good" set, and a good set is a 6-element total dominating set of G, which is a contradiction.
  * The same argument re-proves k = 3 (Mojdeh–Rad) and k = 5 (preprint Theorem 5.3). Step 4 is where it uses k ≤ 7.
* **Status of the six cases.** Together with §3–§5 and the (5, 5) proof, all six cases that Sohn et al. left open are now settled by proofs or explicit graphs.
  * Graphs exist for (5, 7), (5, 9), (7, 9) and (7, 11).
  * No graph exists for (5, 5) and (7, 7).
  * So for k ∈ {5, 7} and δ ≥ 2, a k-γt-critical graph of order Δ+k exists **if and only if Δ ≥ k−1 and Δ ≠ k**. This was conditional in §7 below and is now unconditional.
* **Odd k ≥ 9.** For every odd k ≥ 9 a graph with Δ = k exists (Sohn et al., arXiv v1 Theorem 14 and Corollary 15). So non-existence for Δ = k holds exactly for k ≤ 7. This is known; `case77/solution77.md` §5 also writes out the verification that Sohn et al. only sketch.
* **Priority caveats.**
  * The abstract of Wang–Wang (Graphs Combin. 32 (2016)) says it treats (7, 7), so non-existence for (7, 7) is probably known. What is new here is the short hand proof.
  * A later PR (#3128, opened after this one) gives a Lean classification. It agrees with every case above and uses a different (5, 9) graph, which is not isomorphic to G14.

**Update (after an internal referee pass).**
* **(5, 5) is now a theorem.** A short hand proof shows that no 5-γt-critical graph of order Δ+5 with Δ = 5 and δ ≥ 2 exists (`preprint/main.pdf`, Theorem 5.3). The proof uses criticality at the two vertices of the size-2 class and three explicit total dominating sets of size 4. With this, k = 5 is settled completely: such a graph exists if and only if Δ ≥ 4 and Δ ≠ 5. Only (7, 7) remains an uncertified computer result.
* **Correction on provenance.** G14 came from a SAT search (`preprint/anc/sat_search.py`, arguments `5 9`), not from the structured search. Its verification does not depend on either search.
* **Pinpoint references.** Pinpoint references to Sohn et al. refer to arXiv:1001.0797v1. The published DAM version could not be consulted.


**The literal question is already answered.** Mojdeh and Rad (Expo. Math. 25 (2007) 175–179) asked whether there is a 3-γt-critical graph of order Δ(G)+3 with Δ(G) odd. The answer is known:

* Mojdeh–Rad: none for Δ = 3, 5 (with δ ≥ 2).
* X. Chen and M. Y. Sohn (Ars Combin. 88 (2008) 289–294): none for Δ = 7 (with δ ≥ 2), and a family with δ ≥ 2 for every odd Δ ≥ 9.
* H. Wang, X. Xu, Y. Yang, L. Wang (arXiv:1103.2415): an explicit family for every odd Δ ≥ 9.

Nothing in this note is new for k = 3.

**The open generalisation.** Sohn, Kim, Kwon and Lee (Discrete Appl. Math. 2010, doi:10.1016/j.dam.2010.09.004; arXiv:1001.0797) settle the existence of k-γt-critical graphs of order Δ(G)+k with δ(G) ≥ 2 for all (k, Δ) except six cases. Their closing Remark reads:

> "The only remaining open cases are Δ = 5, 7, 9 for m = 5 and Δ = 7, 9, 11 for m = 7."

**What this note contributes.**

* **Theorem 1 (the substantive new result).** There is a connected 5-γt-critical graph G14 of order Δ(G)+5 with Δ(G) = 9 and δ(G) = 2. The graph is explicit (14 vertices, 31 edges) and the proof can be checked by hand.
* **Corollary 2 (immediate).** There is a connected 7-γt-critical graph of order Δ(G)+7 with Δ(G) = 11 and δ(G) = 2. It is G14 amalgamated with C5 by Lemma 4 of Sohn et al. This is arguably implicit in the literature already, if Wang–Wang (below) prove existence for (k, Δ) = (5, 7): any such graph amalgamated with Sohn et al.'s 3-critical graph H4 (Δ = 4) gives (7, 11).
* **Supporting results** for the other four cases, which Y. Wang and C. Wang (Graphs Combin. 32 (2016) 377–402) appear to treat:
  * (5, 7): exists, by an explicit graph G12 with a hand proof.
  * (7, 9): exists, by G12 ∘ C5 and by a second graph G16.
  * (5, 5): none, by a hand proof (see the Update above). (7, 7): an exhaustive computer search under a reduction from Sohn et al. finds none. This is an uncertified computer result, not a theorem.

All results are stated under the hypothesis δ(G) ≥ 2. §1 explains why that hypothesis is essential.

## 1. Definitions, and why δ(G) ≥ 2 is essential

Definitions follow Goddard, Haynes, Henning and van der Merwe (Discrete Math. 286 (2004) 255–261), as quoted by Sohn et al.

* G is a finite simple graph with no isolated vertex.
* A set D ⊆ V(G) is a total dominating set (TDS) if every vertex of G, including every vertex of D, has a neighbour in D. γt(G) is the least size of a TDS.
* G is **k-γt-critical** if γt(G) = k and γt(G−v) < k for every vertex v that is not adjacent to a leaf (a vertex of degree 1).
* Every k-γt-critical graph has order at least Δ(G)+k.

**The hypothesis.** Section 3 of Sohn et al. assumes δ(G) ≥ 2 throughout. Their Corollaries 13 and 15 state it explicitly, and their Lemma 8 shows that δ ≥ 2 (together with order Δ+k) forces G to be connected. The open cases in their Remark are therefore:

> Does a k-γt-critical graph G of order Δ(G)+k with δ(G) ≥ 2 exist?

**Why the hypothesis is essential.** Without δ(G) ≥ 2 the problem changes, and the target cases become trivial.

* Adding a disjoint K2 to a k-γt-critical graph H of order Δ+k (with Δ ≥ 1) gives a (k+2)-γt-critical graph of order Δ+(k+2) with the same Δ.
  * γt rises by exactly 2 and the order by exactly 2.
  * Both new vertices are adjacent to a leaf (each other), so they are exempt from the criticality condition.
  * For every other vertex v that is not adjacent to a leaf, γt((H+K2)−v) = γt(H−v)+2 < k+2.
* Consequences, all checked by `final_checks/trivial.py`:
  * The Wang–Xu–Yang–Wang 3-γt-critical graph G_12 (their Definition 2.2 with m = 3, Δ = 9), plus K2, is 5-γt-critical of order Δ+5 with Δ = 9. So (5, 9) would be trivial.
  * Their graph G_14 (Definition 2.1, m = 3, Δ = 11), plus 2K2, is 7-γt-critical of order Δ+7 with Δ = 11. So (7, 11) would be trivial.
  * C5 + K2 is 5-γt-critical of order Δ+5 with Δ = 2. This contradicts Theorem 2(1) of Sohn et al., which forbids Δ < 4 for k = 5, unless δ ≥ 2 is assumed.
* Connectivity alone is not a substitute for δ ≥ 2. The corona cor(K5) (K5 with a pendant leaf at each vertex) is connected and 5-γt-critical of order 10 = Δ+5 with Δ = 5. Likewise cor(K7) is connected and 7-γt-critical of order Δ+7 with Δ = 7. These would refute the non-existence results of §6 if leaves were allowed.

So **δ(G) ≥ 2 is part of every statement below.** Under δ ≥ 2 no vertex is exempt, and the condition is γt(G−v) < k for every vertex v. By Lemma 5 of Sohn et al. this means γt(G−v) = k−1; every witness below has size exactly k−1, so the graphs also satisfy the stricter Mojdeh–Rad form "γt(G−v) = k−1". No G−v has an isolated vertex, since such a vertex would be a leaf of G.

## 2. Literature status

* **Sohn et al.** was read in full (arXiv:1001.0797). For odd k their Theorem 2 gives, under δ ≥ 2:
  * none for Δ < k−1;
  * existence for every even Δ ≥ k−1;
  * existence for every odd Δ ≥ k+6.

  For k = 5 and k = 7 this leaves exactly the six cases in the Remark.
* **Y. Wang and C. Wang, "The existence problem of k-γt-critical graphs", Graphs Combin. 32 (2016) 377–402** (doi:10.1007/s00373-015-1554-1). **I could not read the full text.** link.springer.com, Crossref, Semantic Scholar, zbMATH, dblp and ResearchGate were all unreachable from the sandbox. Here is what is known:
  * The OpenAlex record (W2293167353) has no abstract and 0 citing works.
  * Search-engine extracts of the abstract, not checked against the published text, recall the open list of Sohn et al. and then state: *"the existence of Δ(G)=5,7 for k=5 are presented and the existence of Δ(G)=7,9 for k=7 are presented."* Taken at face value, the paper covers (5, 5), (5, 7), (7, 7) and (7, 9), and not (5, 9) or (7, 11).
  * Another extract mentions *"... 5-γt-critical graph G of order Δ(G)+5 with Δ(G)=7 and with δ(G)≥2 and with Type 4"*. It is unclear whether that passage is an existence argument, a characterisation or a non-existence argument.
* The other works that OpenAlex lists as citing Sohn et al. are DAM 2011, DAM 2013, a 2016 DMGT/TOC paper and a 2015 UVic thesis. None of them treats these cases. No later work found via OpenAlex, arXiv or web search settles (5, 9) or (7, 11).

**Assessment, assuming the abstract extract is accurate.**

* **(5, 9) appears new.** It also cannot come from Lemma 4 of Sohn et al. applied to known pieces:
  * For k = 5 the only split is 3 + 3, with Δ1 + Δ2 = 9.
  * A 3-γt-critical graph of order Δ+3 with δ ≥ 2 exists only for even Δ ≥ 2 or odd Δ ≥ 9.
  * An odd sum needs one odd part. That part is at least 9, the other is at least 2, so the sum is at least 11.
* **(7, 11) is an immediate corollary** of (5, 9) by Lemma 4 with C5. It is arguably implicit in Wang–Wang if they prove existence for (5, 7), via any (5, 7) graph ∘ H4. Without (5, 7) or (5, 9) it does not follow from known pieces: a 3+3+3 split needs Δ1+Δ2+Δ3 = 11 with every part even ≥ 2 or odd ≥ 9, which is impossible.
* **(5, 5), (5, 7), (7, 7), (7, 9).** Our results are: none (computer), exists, none (computer), exists. They presumably agree with Wang–Wang, but I could not confirm which way their results go.
  * If Wang–Wang claim non-existence for (5, 7) or (7, 9), then G12 and G16 below are counterexamples to that claim.
  * If they claim existence for (5, 5) or (7, 7), that conflicts with the computer searches of §6.
* Side remark. arXiv:1103.2415 quotes, as its "Theorem 1.3" attributed to Mojdeh–Rad (with Δ ≥ 3): "There is no k-γt-critical graph of order Δ(G)+k for k ≥ 4." As quoted, this is false. Sohn et al.'s 4-γt-critical graphs and every graph in this note contradict it.

## 3. Theorem 1: the graph G14 (k = 5, Δ = 9, δ = 2)

**Theorem 1.** The graph G14 below is a connected 5-γt-critical graph of order 14 = Δ(G14)+5, with Δ(G14) = 9 and δ(G14) = 2. Hence a 5-γt-critical graph of order Δ(G)+5 with Δ(G) = 9 and δ(G) ≥ 2 exists, which settles the case (m = 5, Δ = 9) of Sohn et al. positively.

Edge list (31 edges, vertices 0..13):

```
(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(1,3),(1,4),(1,10),(2,6),(2,8),(2,10),
(3,9),(3,13),(4,5),(4,11),(5,6),(5,7),(5,11),(6,13),(7,9),(7,12),(8,9),(8,10),(9,10),(10,11),(12,13)
```

Neighbourhoods:

```
N(0)={1,...,9}      N(1)={0,2,3,4,10}   N(2)={0,1,6,8,10}  N(3)={0,1,9,13}    N(4)={0,1,5,11}
N(5)={0,4,6,7,11}   N(6)={0,2,5,13}     N(7)={0,5,9,12}    N(8)={0,2,9,10}    N(9)={0,3,7,8,10}
N(10)={1,2,8,9,11}  N(11)={4,5,10}      N(12)={7,13}       N(13)={3,6,12}
```

**Basic facts.**

* The degrees are 9,5,5,4,4,5,4,4,4,5,5,3,2,3. So Δ = 9 (attained only at vertex 0), δ = 2, and n = 14 = Δ+5.
* The graph is connected.
* It has the structure forced by Lemma 9 of Sohn et al. at v = 0. V − N[0] = {10,11,12,13} induces the matching 10–11, 12–13, and each vertex of N(0) has exactly one neighbour in it. The private classes are {1,2,8,9} (of 10), {4,5} (of 11), {7} (of 12) and {3,6} (of 13).

**γt(G14) ≤ 5.** For any x ∈ N(0), the set {10,11,12,13,x} is a TDS.

**γt(G14) ≥ 5.** The four sets N(10) = {1,2,8,9,11}, N(11) = {4,5,10}, N(12) = {7,13} and N(13) = {3,6,12} are pairwise disjoint. A TDS must meet each of them, so |D| ≥ 4.

Suppose |D| = 4. Then D = {a,b,c,d} with a ∈ {7,13}, b ∈ {3,6,12}, c ∈ {4,5,10} and d ∈ {1,2,8,9,11}. In particular 0 ∉ D. So each x ∈ {1,…,9} must have a neighbour in D other than 0:

```
1:{2,3,4,10}  2:{1,6,8,10}  3:{1,9,13}  4:{1,5,11}  5:{4,6,7,11}
6:{2,5,13}    7:{5,9,12}    8:{2,9,10}  9:{3,7,8,10}
```

Split on d:

* d = 11: Vertex 8 forces c = 10, vertex 3 forces a = 13, and vertex 7 forces b = 12. Then D = {10,11,12,13}, and vertex 0 has no neighbour in D.
* d = 1: Vertex 8 forces c = 10 and vertex 7 forces b = 12. Vertex 5 then forces a = 7. Vertex 6 (needs 2, 5 or 13) is undominated.
* d = 2: Vertex 4 forces c = 5 and vertex 3 forces a = 13. Vertex 5 then forces b = 6. Vertex 9 (needs 3, 7, 8 or 10) is undominated.
* d = 8: Vertex 8 forces c = 10. Vertex 4 (needs 1, 5 or 11) is undominated.
* d = 9: Vertex 4 forces c = 5 and vertex 2 forces b = 6. Vertex 1 (needs 2, 3, 4 or 10) is undominated.

Every case fails, so γt(G14) = 5.

**Criticality.** Each row gives a TDS of G14 − v of size 4. So γt(G14 − v) = 4 < 5 for every v, and no vertex is exempt because δ = 2.

| v | TDS of G14 − v | v | TDS of G14 − v |
|---|---|---|---|
| 0 | {10,11,12,13} | 7 | {1,6,10,13} |
| 1 | {5,6,7,9} | 8 | {1,3,5,7} |
| 2 | {3,5,7,9} | 9 | {2,5,6,13} |
| 3 | {2,5,6,7} | 10 | {0,3,4,7} |
| 4 | {6,9,10,13} | 11 | {0,1,3,7} |
| 5 | {1,10,12,13} | 12 | {0,1,3,4} |
| 6 | {1,7,10,12} | 13 | {0,1,4,7} |

Each row can be checked by hand against the neighbourhood list. This proves Theorem 1. ∎

## 4. Corollary 2: k = 7, Δ = 11, via amalgamation

**Lemma A** (Lemma 4 of Sohn et al.; a self-contained proof is given here). For i = 1, 2, let Gi be a ki-γt-critical graph of order Δ(Gi)+ki with δ(Gi) ≥ 2. Let vi be a vertex of degree Δ(Gi), and let Si = V(Gi) − N[vi]. Assume:

* (H) Gi[Si] is a perfect matching, and every vertex of N(vi) has exactly one neighbour in Si.

For odd ki, (H) always holds by Lemma 9 of Sohn et al.; for the graphs used here it is also checked directly.

Let G be obtained by identifying v1 and v2 into a single vertex v. Then G is a (k1+k2−1)-γt-critical graph of order Δ(G)+k1+k2−1, with Δ(G) = Δ(G1)+Δ(G2) and δ(G) ≥ 2.

*Proof.*

* **Order and degrees.** n(G) = n1+n2−1 = (Δ1+Δ2)+(k1+k2−1). deg(v) = Δ1+Δ2, and every other degree is unchanged, so Δ(G) = Δ1+Δ2 and δ(G) ≥ 2.
* **Upper bound.** For any x ∈ N(v), S1 ∪ S2 ∪ {x} is a TDS of size k1+k2−1.
* **Lower bound.**
  * By (H), the sets N(s), s ∈ S1 ∪ S2, are pairwise disjoint and do not contain v. So every TDS D has at least k1+k2−2 vertices.
  * If |D| = k1+k2−2, then D has exactly one vertex in each N(s) and v ∉ D.
  * Vertex v has a neighbour in D. Without loss of generality that neighbour lies in N(v1).
  * Let D1 = D ∩ V(G1). Then |D1| = k1−1, and D1 is a TDS of G1. Indeed, every vertex of G1 − v1 has the same neighbourhood in G as in G1 (with v1 renamed v), v ∉ D, and v1 is dominated through N(v1).
  * This contradicts γt(G1) = k1.
* **Criticality.** Since δ(G) ≥ 2, no vertex is exempt.
  * G − v is totally dominated by S1 ∪ S2, which has k1+k2−2 vertices.
  * Take u ∈ V(G1) − v1. Let T1 be a TDS of G1 − u of size k1−1, with v1 renamed v. Then T1 ∪ S2 is a TDS of G − u of size k1+k2−2.
  * The case u ∈ V(G2) − v2 is symmetric. ∎

C5 satisfies (H) at any vertex: it is 3-γt-critical of order Δ+3 with Δ = 2, and V − N[v] is a single edge. G14 satisfies (H) at vertex 0 (§3).

**Corollary 2.** G18 = G14 ∘ C5, obtained by identifying vertex 0 of G14 with a vertex of a 5-cycle, is a connected 7-γt-critical graph of order 18 = Δ(G18)+7, with Δ(G18) = 11 and δ(G18) = 2. Hence a 7-γt-critical graph of order Δ(G)+7 with Δ(G) = 11 and δ(G) ≥ 2 exists.

Edge list: the 31 edges of G14, plus

```
(0,14),(14,15),(15,16),(16,17),(0,17)
```

The degrees are 11,5,5,4,4,5,4,4,4,5,5,3,2,3,2,2,2,2. Witnesses of size 6 for G18 − v, as printed by verify.py:

```
 0:{10,11,12,13,15,16}   1:{5,6,7,9,15,16}     2:{3,5,7,9,15,16}     3:{2,5,6,7,15,16}
 4:{6,9,10,13,15,16}     5:{1,10,12,13,15,16}  6:{1,7,10,12,15,16}   7:{1,6,10,13,15,16}
 8:{1,3,5,7,15,16}       9:{2,5,6,13,15,16}   10:{0,3,4,7,14,15}    11:{0,1,3,7,14,15}
12:{0,1,3,4,14,15}      13:{0,1,4,7,14,15}    14:{10,11,12,13,16,17} 15:{0,1,3,4,7,17}
16:{0,1,3,4,7,14}       17:{10,11,12,13,14,15}
```

**Remark (the result is arguably implicit).** Let H4 be the 3-γt-critical graph of order 7 with Δ = 4 from the proof of Theorem 2(2) of Sohn et al. Its edges are 0–3, 0–4, 0–5, 0–6, 1–3, 1–4, 1–2, 2–5, 2–6, 3–6 and 4–5, with v = 0. Lemma A gives (7, 11) from any (5, 7) graph ∘ H4. For example, G12 ∘ H4, with H4's vertices 1..6 relabelled 12..17, has the edges of G12 (§5) plus

```
(0,14),(0,15),(0,16),(0,17),(12,14),(12,15),(13,16),(13,17),(12,13),(14,17),(15,16)
```

This graph is also verified. So if Wang–Wang prove existence for (5, 7), the case (7, 11) already follows from published results by Lemma 4. The new content of this note is therefore Theorem 1; Corollary 2 is recorded because the Remark of Sohn et al. lists (7, 11) as open.

## 5. The cases (5, 7) and (7, 9) (supporting results)

**Proposition 3 (k = 5, Δ = 7).** The graph G12 below is a connected 5-γt-critical graph of order 12 = Δ+5, with Δ = 7 and δ = 2.

```
(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,7),(1,11),(2,6),(2,8),(3,5),(3,6),(3,9),(4,5),
(4,8),(5,10),(6,11),(7,9),(8,9),(10,11)
```

**Basic facts.** The neighbourhoods are:

* N(1)={0,4,7,11}, N(2)={0,6,8}, N(3)={0,5,6,9}, N(4)={0,1,5,8}
* N(5)={0,3,4,10}, N(6)={0,2,3,11}, N(7)={0,1,9}, N(8)={2,4,9}
* N(9)={3,7,8}, N(10)={5,11}, N(11)={1,6,10}

The degrees are 7,4,3,4,4,4,4,3,3,3,2,3. The graph is connected.

**γt(G12) = 5.**

* Upper bound: {8,9,10,11,x} with x ∈ N(0).
* Lower bound: N(8) = {2,4,9}, N(9) = {3,7,8}, N(10) = {5,11} and N(11) = {1,6,10} are disjoint. So a TDS of size 4 is D = {p,q,r,t}, with p ∈ N(8), q ∈ N(9), r ∈ N(10), t ∈ N(11), and 0 ∉ D.
* The requirements for vertices 1..7 (excluding 0) are:

  ```
  1:{4,7,11}  2:{6,8}  3:{5,6,9}  4:{1,5,8}  5:{3,4,10}  6:{2,3,11}  7:{1,9}
  ```
* r = 11:
  * t = 1: Vertex 2 forces q = 8 and vertex 3 forces p = 9. Vertex 5 is undominated.
  * t = 6: Vertex 7 forces p = 9 and vertex 4 forces q = 8. Vertex 5 is undominated.
  * t = 10: Vertices 2 and 7 force q = 8 and p = 9. Then D = {8,9,10,11}, and vertex 0 is undominated.
* r = 5:
  * p = 2: Vertex 1 forces q = 7 and vertex 2 forces t = 6. Vertex 7 is undominated.
  * p = 4: Vertex 6 forces q = 3 and vertex 2 forces t = 6. Vertex 7 is undominated.
  * p = 9: Vertex 1 forces q = 7. Vertex 6 is undominated.

**Criticality.** TDS of G12 − v of size 4:

* 0:{8,9,10,11}, 1:{3,5,6,9}, 2:{1,3,4,5}, 3:{1,4,8,11}
* 4:{3,6,9,11}, 5:{1,8,9,11}, 6:{1,4,5,8}, 7:{3,4,5,6}
* 8:{0,1,3,5}, 9:{0,1,2,5}, 10:{0,1,2,3}, 11:{0,2,3,5}

**Uniqueness (computer result).** Up to isomorphism, G12 is the only 5-γt-critical graph of order Δ+5 with Δ = 7 and δ ≥ 2. The two searches of §6 agree on this:

* structsearch.py finds 8 labelled solutions, all in one isomorphism class, which contains G12.
* The independent C search finds 32 labelled solutions (it uses no symmetry reduction). `final_checks/iso57.py` confirms all 32 are isomorphic to G12.

**Proposition 4 (k = 7, Δ = 9).** Each of the following is a connected 7-γt-critical graph of order 16 = Δ+7, with Δ = 9 and δ = 2:

* G12 ∘ C5: G12 plus (0,12),(12,13),(13,14),(14,15),(15,0). This follows from Lemma A.
* G16, found by a SAT search and not of amalgamation type (verified directly):

  ```
  (0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(1,3),(1,4),(1,11),(2,5),(2,12),(3,13),
  (4,6),(4,15),(5,10),(6,9),(6,14),(7,8),(7,11),(8,9),(8,12),(9,10),(10,11),(12,14),(13,15)
  ```

## 6. The cases (5, 5) and (7, 7): uncertified computer searches

These are **computer results, not theorems**. No proof certificate (for example DRAT/LRAT) was produced. Both cases are now also proved by hand (Update 2 in §0), so the searches below only corroborate.

**Reduction** (Lemmas 5 and 9 of Sohn et al.; I re-checked their short proofs). Let G be k-γt-critical of order Δ+k with δ ≥ 2 and k odd, and let v have degree Δ.

* Lemma 5: γt(G−v) = k−1, and a γt(G−v)-set contains no neighbour of v. So S = V − N[v], with |S| = k−1, is the unique γt(G−v)-set.
* Lemma 9:
  * G[S] is a perfect matching.
  * Every x ∈ N(v) has exactly one neighbour in S.
  * Every s ∈ S has a neighbour in N(v), by δ ≥ 2.

Up to isomorphism, G is therefore determined by two things: the class sizes |N(s) ∩ N(v)| (positive, summing to Δ) and an arbitrary set of edges inside N(v).

**Search 1: `structsearch.py`** (Python, stdlib only).

* Enumerates the class-size vectors up to the symmetries of the matching.
* For each vector, treats all 2^C(Δ,2) edge sets inside N(v) at once, encoded as bitsets.
* Imposes three conditions exactly: maximum degree ≤ Δ; no (k−1)-subset totally dominates G; and for every u, some (k−1)-subset totally dominates G − u.
* Every surviving graph is decoded and re-checked with `verify2.check_critical`.

**Search 2: `mycheck/ss.c`** (C, written independently by the reviewer, sharing no code).

* Enumerates every composition of Δ into k−1 class sizes and every one of the 2^C(Δ,2) edge sets inside N(v), with no symmetry reduction.
* Keeps the graphs with all degrees in [2, Δ].
* Tests γt ≥ k and the criticality of every G − u by brute force.

**Controls.** Search 1 reproduces the known results:

* (3,3), (3,5), (3,7): none (Mojdeh–Rad; Chen–Sohn).
* (3,4), (5,4), (5,6), (7,6): exist.
* (5,7): exists, with one isomorphism class (G12).

Search 2, re-run for this note, finds none for (3,3), (3,5), (3,7), and finds solutions for (3,4) (6 labelled) and (5,4) (9 labelled). These labelled counts match Search 1's.

**Results (re-run for this note).**

| case | structsearch.py | ss.c | earlier SAT runs |
|---|---|---|---|
| (5,5) | NONE (0 labelled solutions; 1 size vector) | 0 of 3,072 degree-feasible graphs (4 compositions) | UNSAT (unstructured encoding with δ ≥ 2) |
| (5,7) | EXISTS: 8 labelled, 1 isomorphism class | 32 of 37,745,680 graphs; all ≅ G12 | – |
| (7,7) | NONE (0 labelled solutions; 1 size vector) | 0 of 11,323,704 graphs (6 compositions), 62 s | UNSAT (structured encoding, 582 s) |

**Statement.** *Computer result:* there is no 5-γt-critical graph of order Δ+5 with Δ = 5 and δ ≥ 2, and no 7-γt-critical graph of order Δ+7 with Δ = 7 and δ ≥ 2. This rests on the correctness of Lemmas 5 and 9 of Sohn et al. and of the code. Two independent programs, and earlier SAT runs, agree.

## 7. Status of the six cases

All statements assume δ(G) ≥ 2.

| (k, Δ) | order | status | basis |
|---|---|---|---|
| (5, 5) | 10 | **none** | hand proof (preprint Theorem 5.3; also `case77/solution77.md` Theorem 1); searches of §6 agree |
| (5, 7) | 12 | exists; unique up to isomorphism (computer) | G12, hand proof (§5) |
| **(5, 9)** | **14** | **exists** | **G14, hand proof (Theorem 1)** |
| (7, 7) | 14 | **none** | hand proof (`case77/solution77.md` Theorem 1, Update 2); searches of §6 agree |
| (7, 9) | 16 | exists | G12 ∘ C5 (Lemma A); G16 (direct check) |
| (7, 11) | 18 | exists | G14 ∘ C5 (Corollary 2); also G12 ∘ H4 |

**Unconditional consequence.** Combine this with Theorem 2 of Sohn et al. (read under δ ≥ 2, as in their Section 3). For k ∈ {5, 7}, a k-γt-critical graph of order Δ(G)+k with δ(G) ≥ 2:

* exists for every Δ ≥ k−1 with Δ ≠ k;
* does not exist for Δ < k−1.

**Complete answer (Update 2).** With the hand proofs for (5, 5) and (7, 7), the following holds for k ∈ {5, 7} without relying on any computer search: such a graph exists if and only if Δ(G) ≥ k−1 and Δ(G) ≠ k. (Earlier versions of this note stated this only conditionally on the searches of §6.)

## 8. Verification and how to reproduce

All files are in this artifacts folder. Everything uses the Python standard library only, except the optional C search.

**Main checker: `gtcrit/verify.py`.** Run with `python3 -I gtcrit/verify.py`; output is in `gtcrit/verify_output.txt`.

* It computes γt by two independent exact methods: exhaustive enumeration of all subsets of size < k, and a branch-and-bound search. The two must agree.
* For each witness it checks:
  * order = Δ+k, γt = k exactly, and connectivity;
  * δ ≥ 2;
  * γt(G−v) < k for every vertex not adjacent to a leaf, with an explicit TDS printed (always of size k−1);
  * no isolated vertex in any G−v;
  * the Lemma 9 structure at vertex 0.
* Controls:
  * C5, C6 and Sohn et al.'s 3-critical graphs with Δ = 4, 6, 8 pass.
  * C7, C8, cor(K3) (rejected for δ = 1) and four edge-edited copies of G14 fail, as they should.
* It confirms that the edge lists match `gtcrit/found_graphs.txt`, and that G18 equals the amalgamation G14 ∘ C5 computed by the code.

Run once more for this note (about 0.35 s wall time):

```
SUMMARY
  G14 (k=5, Delta=9)                               PASS
  G12 (k=5, Delta=7)                               PASS
  G16 (k=7, Delta=9)                               PASS
  G18 = G14 o_0 C5 (k=7, Delta=11)                 PASS
  G12 o C5 (k=7, Delta=9)                          PASS
  G12 o Sohn3crit(Delta=4) (k=7, Delta=11)         PASS
ALL CHECKS PASSED
```

**Independent second checker: `mycheck/chk.py`.** Written by the reviewer, sharing no code with verify.py. Run with `python3 -I mycheck/chk.py`; it takes about 0.8 s. It brute-forces γt of G and of every G − v over all subsets, and rejects any G − v with an isolated vertex. Output:

```
G14 n 14 |E| 31 Delta 9 delta 2 conn True gt 5 n==D+k True crit-vals [4] OK
G12 n 12 |E| 22 Delta 7 delta 2 conn True gt 5 n==D+k True crit-vals [4] OK
G16 n 16 |E| 29 Delta 9 delta 2 conn True gt 7 n==D+k True crit-vals [6] OK
G18 n 18 |E| 36 Delta 11 delta 2 conn True gt 7 n==D+k True crit-vals [6] OK
G12H4 n 18 |E| 33 Delta 11 delta 2 conn True gt 7 n==D+k True crit-vals [6] OK
G12C5 n 16 |E| 27 Delta 9 delta 2 conn True gt 7 n==D+k True crit-vals [6] OK
```

**Why δ ≥ 2 matters: `final_checks/trivial.py`.** Run with `python3 -I final_checks/trivial.py`; output is in `final_checks/trivial.out`. It builds the Wang–Xu–Yang–Wang graphs G_12 (Δ = 9) and G_14 (Δ = 11) and checks that they are 3-γt-critical with δ ≥ 2. It then confirms, with leaves allowed, that cor(K5), cor(K7), G_12 + K2, G_14 + 2K2 and C5 + K2 are critical of order Δ+k for (k, Δ) = (5,5), (7,7), (5,9), (7,11) and (5,2) respectively. It ends with `ALL TRIVIAL-CASE CHECKS PASSED`.

**Searches.**

* `python3 -I gtcrit/structsearch.py 5 5`, `... 5 7` and `... 7 7` each take about 2 s. The earlier output, including the controls, is in `gtcrit/structsearch.out`.
* `cc -O2 -o ss mycheck/ss.c` (a compiled binary `mycheck/ss` is already present). Then run `./ss 5 5`, `./ss 5 7` (about 31 s) and `./ss 7 7` (about 62 s). Setting `ALL=1` prints every labelled solution. `final_checks/iso57.py mycheck/sols57.txt` checks that the 32 solutions for (5, 7) are all isomorphic to G12.
