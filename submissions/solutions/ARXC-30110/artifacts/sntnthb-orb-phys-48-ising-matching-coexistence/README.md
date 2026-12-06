# Coexistence of Infinite $`+`$ and $`-`$ Clusters in the Ising Model on $`\mathbb{Z}_*^2`$ (`ORB-PHYS-48`)

This submission resolves **ORB-PHYS-48** inside **OpenProblemBench** (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)), settling the conjecture in Remark 4 of Jiang and Lang ([`arXiv:2503.21147`](https://arxiv.org/abs/2503.21147)) affirmatively for all subcritical temperatures $`\beta \in [0, \beta_c(\mathbb{Z}_*^2))`$: there exists $`h_c(\beta) > 0`$ such that whenever $`|h| < h_c(\beta)`$, the unique infinite-volume Gibbs state $`P_{\beta, h}`$ contains $`P_{\beta, h}`$-a.s. a unique infinite $`+`$ cluster and a unique infinite $`-`$ cluster.

> **Relationship to `ARXC-30110/sntnthb-orb-phys-69-sklyanin`:** The `supersedes` field is required because `sntnthb-orb-phys-69-sklyanin.json` is already merged under `ARXC-30110`. Scientifically, **ORB-PHYS-48** (Ising spin-cluster coexistence on $`\mathbb{Z}_*^2`$) is completely independent of **ORB-PHYS-69** (Sklyanin algebras) and does not replace it.

---

## Proof Overview

1. **Edge-Selection Decomposition $`\mathbb{Z}_*^2 = \mathbb{T} \sqcup E_-`$:**
   Keep all nearest-neighbor and slope-$`+1`$ diagonal bonds ($`E_{\mathbb{T}}`$, isomorphic to the triangular lattice $`\mathbb{T}`$) active and introduce i.i.d. Bernoulli($`p`$) variables $`\omega \in \{0,1\}^{E_-(\Lambda)}`$ selecting slope-$`-1`$ diagonals ($`E_-`$) for the left-right $`+`$ crossing event $`\mathcal{H}(\omega)`$ in $`B_n`$. Because $`\omega`$ is edge-indexed while field derivatives are vertex-indexed, the $`\omega`$-summation is independent of $`x`$, avoiding vertex-reindexing mismatches.
2. **Stochastic Comparison & Covariance Stability without Ratio Mixing:**
   Applying Ding–Song–Sun ([`arXiv:2107.09243`](https://arxiv.org/abs/2107.09243), Thm. 1.1) with GKS and zero-field exponential decay ([ABF87; DCRT19]) yields the exponential boundary-conditioning comparison (Proposition 1); FKG (`lem:betaandh`) + Grönwall gives covariance stability (Proposition 2).
3. **Deterministic Local Pivotal Conversion (Lemma 3) & Differential Inequality:**
   From any pivotal box $`B_m(x)`$ we extract a single pivotal vertex $`v \in B_m(x) \cap B_n`$ and inspect $`D := B_4(v) \cap B_n`$ ($`n \ge 2m+20`$):
   - *Subcase 2a/2b ($`A_L^{\mathbb{T}} = \emptyset`$ or $`A_R^{\mathbb{T}} = \emptyset`$):* Connect $`A_L^{\mathrm{all}}`$ directly across a single touching $`E_-`$ edge and a $`\mathbb{T}`$-path in $`D`$ (`u_L` to `A_R^T` or `u_R`).
   - *Subcase 2c ($`A_L^{\mathbb{T}}, A_R^{\mathbb{T}} \neq \emptyset`$):* Classify contacts by $`k := |A_L^{\mathbb{T}} \setminus A_R^{\mathbb{T}}| + |A_R^{\mathbb{T}} \setminus A_L^{\mathbb{T}}|`$ together with any acute-corner diagonal jump: when non-$`\mathbb{T}`$-adjacent $`u_L \in A_L^{\mathbb{T}} \setminus A_R^{\mathbb{T}}`$ and $`u_R \in A_R^{\mathbb{T}} \setminus A_L^{\mathbb{T}}`$ exist ($`k \ge 2`$ non-adjacent), route vertex-disjoint $`\mathbb{T}`$-paths through the $`3\times 3`$ interior $`D^\circ`$ across an edge $`e \in E_-(D)`$; when $`k = 1`$ or $`k = 0`$ (possible only at a local side or acute-corner contact because $`\mathrm{dist}_\infty(C_L^{\mathrm{ext}}, C_R^{\mathrm{ext}}) \ge 2`$), the local corner-bridge gadget (`corner_bridge_pivotality`) constructs a $+$-pivotal $`e \in E_-(B_{m+5}(x) \cap B_n)`$.
   Combined with finite energy and absorption (`diff_absorption_bound`), this gives $`\partial_h \mu_{\Lambda, p, h}(\mathcal{H}) \le \gamma(p,h)\,\partial_p \mu_{\Lambda, p, h}(\mathcal{H})`$ uniformly on compact subsets of $`(0,1) \times \mathbb{R}`$.
4. **Integrating, Sharpness in $`h`$, and Uniqueness:**
   At $`(p,h)=(0,0)`$, self-matching triangulation duality + reflection/spin-flip symmetry (`crossing_prob_half`) gives $`\mu_{\mathbb{Z}^2,0,0}(\mathcal{H}) = 1/2`$, so integrating along a negative-$`h`$ characteristic yields $`P_{\beta, -\delta\sin\theta}(\text{LR } +\text{-crossing in } B_n) \ge 1/2`$. OSSS/DCRT sharpness in $`h`$ (`arXiv:1705.03104`) proves $`h_c^-(\beta) < 0`$, and spin-flip symmetry + Burton–Keane uniqueness yields a.s. coexistence and uniqueness of both infinite $`+`$ and $`-`$ clusters for $`|h| < h_c(\beta)`$.

---

## Verification

- **Lean 4.36.0 Core Formalization:** [`IsingMatchingCoexistence.lean`](IsingMatchingCoexistence.lean) — 591 lines, 153 declarations audited (`[PASS]`, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Independent Python Stdlib Verifier:** [`verify_all.py`](verify_all.py) — exits `0`, verifying exact $`B_1`$ Gibbs measure/duality/derivatives/`lem:betaandh`/DSS23, local pivotal conversion across 116 pivotal-vertex instances on $`B_5`$, and $`\beta = 0`$ small-field coexistence checks.
