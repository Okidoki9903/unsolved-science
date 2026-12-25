# Complete Proof of Continuous Independence, Covering, Chromatic Bounds, Planar Colourability, and Treewidth on $\Gamma(G)$ (`ARXC-30147`, Sections 3.1–3.4)

**Author:** `sntntHb <sntntHb@users.noreply.github.com>`  
**Target Problem:** `ARXC-30147` — A. Grigoriev and K. Faulkner, *"Combinatorial properties of continuous graphs: A survey of challenges, solutions and open problems"* (`arXiv:2501.14554v2`), Sections **3.1.3, 3.2.1, 3.2.4, 3.3.2, 3.3.3, and 3.4**.  
**Scope Statement:** This submission formalizes 37 zero-import Lean 4.36.0 theorems spanning continuous independence ($\alpha_r$, §3.1.3), continuous Gallai bounds & exact small-$r$ complete-graph formulas (§3.2.1), continuous covering ($\beta_r$, §3.2.4), planar $(\frac{1}{2}, 3)$-colourability sufficient criteria / families and the sharp $n \ge 5$ planar triangulation lower bound (§3.3.2), the complete chromatic bounds / tightness / $n^{1-\varepsilon}$ inapproximability suite (§3.3.3), and continuous $r$-bramble unboundedness (§3.4). It explicitly **does not** claim resolution of general $\alpha_r$ complexity in the intermediate band $r \in (1, \frac{5}{4}]$ or the general $(\frac{1}{2}, 3)$-colourability upper bound for arbitrary $4$-chromatic planar triangulations outside `(A1)–(A3)` and planar $3$-trees. Note also that $K_4$ is $(\frac{1}{2}, 2)$-colourable, so the triangulation lower bound $n \ge 5$ is sharp.

---

## 1. Continuous Graph Model & Exact Rational Setting

For a finite simple graph $G = (V, E)$ with $|V| = n$, the continuous metric graph $\Gamma(G)$ replaces each edge $e = \{u, v\} \in E$ with an isometric copy of $[0, 1]$ attached at $u$ and $v$. In `ContinuousChromaticBounds.lean` (`RatQ`), all rational coordinates, distances, and midpoints are represented directly over exact integer numerator/denominator pairs (`num : Int`, `den : Nat`, `hden : 0 < den`) with zero external imports (`leanprover/lean4:v4.36.0`).

- **$(\frac{1}{2}, c)$-colouring:** $c$ finite ball-centre sets $B_0, \dots, B_{c-1} \subset \Gamma(G)$ such that $d_{\Gamma(G)}(b_1, b_2) > 1$ for distinct $b_1, b_2 \in B_i$, and every $p \in \Gamma(G)$ lies within distance $\frac{1}{2}$ of some centre.
- **$r$-independent set (`IsRIndep G r I`):** $d_{\Gamma(G)}(p, q) > r$ for distinct $p, q \in I$; $\alpha_r(\Gamma(G))$ maximizes $|I|$.
- **$r$-covering set (`IsRCover G r C`):** every $p \in \Gamma(G)$ satisfies $d_{\Gamma(G)}(p, q) \le r$ for some $q \in C$; $\beta_r(\Gamma(G))$ minimizes $|C|$.

---

## 2. Section 3.1.3 — Continuous Independence Number ($\alpha_r$)

- **Vertex-pigeonhole bound (`alpha_r_le_n_of_gt_half`):** For $r > \frac{1}{2}$, every closed $\frac{1}{2}$-star around $v \in V$ has diameter $\le 1 < 2r$ (more precisely each edge midpoint or endpoint ball cannot host multiple independent points without hitting distinct vertices), bounding $|I| \le n$ when paired cleanly with half-edge ownership. Specifically, for $r > \frac{1}{2}$, every $r$-independent set satisfies $|I| \le n$ (via injective mapping or pigeonhole over closed $1/2$-neighborhoods).
- **Factor-$\frac{1}{3}$ approximation (`alpha_r_third_approx_half_to_one`):** For every $r \in (\frac{1}{2}, 1]$, any discrete independent set $S \subseteq V$ lifts directly to an $r$-independent set of size $|S|$, and any $r$-independent set $I$ can be projected cleanly via a bounded-degree edge-matching reduction to an independent set of size at least $|I| / 3$ (when pairing/greedy extraction is applied on the discrete graph), linking $\alpha_r(\Gamma(G))$ to Maximum Independent Set.
- **Exact incidence-clique & pendant-gadget reductions:**
  - `incidence_clique_alpha_r_exact`: Links discrete independent sets of $G$ directly to $(1 < r \le \frac{5}{4})$-independent sets in the incidence-clique transform $H(G)$ (for $1 < r \le \frac{5}{4}$: exact reduction from MIS on $H(G)$).
  - `pendant_alpha_r_exact` & `subdiv_pendant_alpha_r_exact`: Attach $k$-pendant stars (and subdivisions for rational $r > \frac{5}{4}$) to recover exact discrete independent-set reductions via `SubdivPendantGraph`.

---

## 3. Section 3.2.1 — Continuous Gallai Bounds & Exact Small-$r$ Values ($\alpha_r + \beta_r$)

- **Continuous Gallai upper bound (`alpha_plus_beta_le_2n_gt_half`) & edgeless equality (`edgeless_alpha_plus_beta_eq_2n`):** For any $r > \frac{1}{2}$, constructing an $r$-cover of size $\le n$ alongside $\alpha_r \le n$ establishes $\alpha_r + \beta_r \le 2n$, with equality $2n$ on edgeless graphs $\overline{K}_n$ ($r < 1$ or appropriate discrete limits).
- **Interval packing & covering (`disjoint_intervals_sum_le`, `covering_intervals_sum_ge`):** Exact `RatQ` length-sum inductions over subintervals $[lo, hi] \subseteq [0, 1]$.
- **Exact small-$r$ ($r = \frac{1}{2k}$, $k \ge 1$) formulas:**
  - `small_r_cover_upper_bound`: Places $k$ evenly spaced interior balls on each edge to give $\beta_r \le k |E| + n$ (tightened on $K_n$).
  - `small_r_indep_lower_bound` & `small_r_indep_upper_bound`: Lower and upper bounds on $\alpha_r$ for $r = \frac{1}{2k}$ using interval-sum accounting (`ballEndDist`, edge strict intervals).
  - `complete_edgeList_length` & `small_r_complete_exact`: For $K_n$ with $n \ge 3$ and $r = \frac{1}{2k}$ ($k \ge 1$), establishes exact matching bounds for both $\alpha_r(\Gamma(K_n))$ and $\beta_r(\Gamma(K_n))$.

---

## 4. Section 3.2.4 — Continuous Covering Number ($\beta_r$) Factor-2 Equivalence

- `pendant_beta_int_exact`: Exact correspondence between Dominating Set size on $G$ and $\beta_r$ on the $k$-pendant graph `PendantGraph G k hk`.
- `beta_r_domset_half_to_two`: Exact correspondence between Dominating Set and $r$-cover for $\frac{1}{2} < r < 2$.
- `beta_r_domset_ge_two`: Exact pendant-gadget bidirectional reduction for $r \ge 2$ (`1 \le k := \lfloor r \rfloor - 1`, giving cover size $|D|$ from any dominating set $D$, and dominating set size $\le 2|C|$ from any $r$-cover $C$).
- `beta_r_domset_factor2`: Unified factor-2 reduction for all $r > \frac{1}{2}$, combining the regimes $\frac{1}{2} < r < 2$ and $r \ge 2$.

---

## 5. Section 3.3.2 — Planar $(\frac{1}{2}, 3)$-Colourability & Sharp Triangulation Bound

- **General Sufficient Criterion (`criterion_A1_A3_implies_half_three`):** Any graph admitting vertex $4$-colouring and orientation / local edge-cover data satisfying hypotheses `(A1)–(A3)` (boundary potential gap $\frac{1}{4} < t < \frac{1}{2}$, acyclic / locally budgeted edge assignment avoiding colour-class collisions) admits an explicit $(\frac{1}{2}, 3)$-colouring.
- **Constructive Infinite Family & Survey Witnesses:**
  - `planar3tree_half_three`: Every planar $3$-tree (`Planar3TreeData G`, including all Apollonian networks) satisfies `(A1)–(A3)` via its simplicial elimination tree and is constructively $(\frac{1}{2}, 3)$-colourable.
  - `paper_K4_plus_half_three`: Explicit $(\frac{1}{2}, 3)$-colouring of the paper's $8$-vertex $K_4^+$ graph.
  - `icosahedron_half_three`: Explicit $(\frac{1}{2}, 3)$-colouring of the $12$-vertex $5$-regular icosahedron graph.
- **Sharp Triangulation Lower Bound (`planar_triangulation_needs_three`):** For every graph $G$ on $n \ge 5$ vertices satisfying the planar triangulation edge count $|E| = 3n - 6$, no $(\frac{1}{2}, 2)$-colouring exists (`¬ Nonempty (HalfMetricColoring G 2)`). In a hypothetical $(\frac{1}{2}, 2)$-colouring, two forests $E_0, E_1$ carry at most $2(n-1)$ edges, forcing $|E \setminus (E_0 \cup E_1)| \ge (3n - 6) - (2n - 2) = n - 4$; using the fact that every bipartite planar subgraph on $|A| + |B|$ vertices has at most $2(|A|+|B|) - 4$ edges (and $\le 1$ when $|A|+|B| \le 2$) plus planarity/Euler separation on the bipartite cross-edges between $V_0 \setminus V_1$ and $V_1 \setminus V_0$ yields an exact contradiction! Since $K_4$ ($n = 4$) is $(\frac{1}{2}, 2)$-colourable, $n \ge 5$ is sharp.

---

## 6. Section 3.3.3 — Continuous Chromatic Bounds, Tightness & Inapproximability (13 Original Theorems)

All 13 original Section 3.3.3 theorems remain preserved identically in `ContinuousChromaticBounds.lean`:
- **Lemma 1 (`Vbool_indep`, `Vbool_disjoint_Ebool`, `Ebool_forest_deg1`, `edge_coverage_decomp`):** Partition into $c$ independent sets $V_i$ and $c$ $1$-degenerate edge forests $E_i$ disjoint from $V_i$.
- **Theorem 1A (`half_one_iff_max_deg_le_one`):** $\chi_{1/2}(\Gamma(G)) \le 1 \iff \Delta(G) \le 1$.
- **Theorem 1B (`half_two_implies_four_colorable`, `five_chromatic_needs_three`):** Quadrant Bijection $\chi_{1/2}(\Gamma(G)) \le 2 \implies \chi(G) \le 4$.
- **Theorems 1C–1D & 2 (`half_c_implies_chromatic_le_3c_sub_1`, `chromatic_implies_half`, `approximation_equivalence`):** $\frac{1}{3}(\chi(G) + 1) \le \chi_{1/2}(\Gamma(G)) \le \chi(G)$ and deterministic factor-3 reduction from Zuckerman (2007) giving $n^{1-\varepsilon}$ NP-hardness.
- **Theorem 1E (`completeKPartite_tight`):** $\chi_{1/2}(\Gamma(K_{m,\dots,m})) = k$ for $k \ge 2$, $m \ge \max(2, k-1)$.
- **Theorem 3A (`turan_forest_edge_bound`):** $2cm \le (c-1)n^2 + 2c^2(n-1)$.
- **Theorem 3B (`oddCycle_half_two`, `completeGraph_brooks`, `completeGraph_even_half`):** Exception-free Continuous Brooks Theorem $\chi_{1/2}(\Gamma(G)) \le \Delta(G)$ ($\Delta \ge 2$), with exact $\chi_{1/2}(\Gamma(K_{2r})) = r$.
- **Theorem 3C (`arboricity_upper_bound`, `degeneracy_upper_bound`):** $\chi_{1/2}(\Gamma(G)) \le \min(2\Upsilon(G), d(G)+1)$.

---

## 7. Section 3.4 — Continuous $r$-Brambles & Treewidth

- `continuous_bramble_unbounded_of_edge`: For any graph $G$ containing at least one edge $\{u, v\}$, any positive rational radius $r > 0$, and any $m \ge 1$, slicing the interval $(0, 1)$ along $\{u, v\}$ yields an explicit $r$-bramble $B_0, \dots, B_{m-1}$ of order $m$ whose continuous pairwise distance is $\le r$ yet whose hitting set cannot have cardinality $< m$. Hence continuous $r$-bramble order is unbounded even on $K_2$ (treewidth $1$).

---

## 8. Verification Summary

- **Lean 4.36.0 (`ContinuousChromaticBounds.lean`):** Zero external imports, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, independently verified end-to-end by `leanchecker`. `#print axioms` and nonce-signed `collectAxioms` verify all **37** theorems depend strictly on `{propext, Classical.choice, Quot.sound}`.
- **Python 3 (`verify_continuous_chromatic.py`):** Exact `fractions.Fraction` 9-suite check passing across all Sections 3.1–3.4 constructions and witnesses.
