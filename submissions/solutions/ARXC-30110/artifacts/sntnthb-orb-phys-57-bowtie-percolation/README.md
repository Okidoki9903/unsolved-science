# Full-Domain Critical Manifold of the Five-Probability Inhomogeneous Bow-Tie Lattice (`ORB-PHYS-57`)

This submission resolves **ORB-PHYS-57** inside **OpenProblemBench** (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)), settling the Ziff–Scullard–Wierman–Sedlock (2012, [`arXiv:1210.6609`](https://arxiv.org/abs/1210.6609)) critical-manifold conjecture on the full physical cube $`[0,1]^5`$, giving a rigorous algebraic and combinatorial foundation to the negative-parameter balancing step, and characterizing admissible periodic 3-hypergraph arrangements.

> **Relationship to `ARXC-30110/sntnthb-orb-phys-69-sklyanin`:** The `supersedes` field is required because `sntnthb-orb-phys-69-sklyanin.json` is already merged under `ARXC-30110`. Scientifically, **ORB-PHYS-57** (inhomogeneous bow-tie percolation) is completely independent of **ORB-PHYS-69** (Sklyanin algebras) and does not replace it.

---

## Main Results

1. **Part (1) — Full-Domain Criticality on $`[0,1]^5`$:**
   For every $`\mathbf{p} = (p,r,s,t,u) \in [0,1]^5`$, bond percolation on the five-probability inhomogeneous bow-tie lattice $`G`$ is subcritical ($`\theta_G(\mathbf{p}) = 0`$ with exponential decay) for $`B(\mathbf{p}) > 0`$, supercritical ($`\theta_G(\mathbf{p}) > 0`$) for $`B(\mathbf{p}) < 0`$, and critical on $`B(\mathbf{p}) = 0`$, where
   $$B(p,r,s,t,u) = (1-pr)(1-st)(1-u) - (p+r-pr)(s+t-st).$$
   All five partials are $`\le 0`$ on $`[0,1]^5`$ and strictly $`< 0`$ on $`(0,1)^5`$; when both triangles are supercritical ($`p+r > 1`$ and $`s+t > 1`$), $`B < 0`$ strictly for every $`u \in [0,1]`$. Combining the exact finite-torus duality identity on $`G_{L,L}`$ with sharpness of Bernoulli percolation on quasi-transitive graphs (Menshikov; Antunović–Veselić; Duminil-Copin–Tassion) and non-coexistence of primal/dual infinite clusters on $`\mathbb{Z}^2`$-periodic planar graphs (Sheffield 2005, Cor. 9.4.6), together with boundary reductions across all 32 coordinate-zero faces and $`p_i = 1`$ contractions, establishes $`B = 0`$ globally on $`[0,1]^5`$.

2. **Part (2) — Rigorous Foundation of Negative-Parameter Balancing:**
   In the multilinear 5-partition algebra on $`\Pi_3 = \{\text{all}, e_{12}, e_{13}, e_{23}, \text{none}\}`$ over any commutative ring $`R`$ (with no positivity constraint on $`u_1 = (1-p-r)/(1-pr) < 0`$), triangle-to-star replacement inside a contractible disk preserves all external connectivity weights if and only if $`abc - a - b - c + 1 = 0`$. Splitting $`u = u_1 + u_2 - u_1 u_2`$, replacing every triangle by its dual star, and series-reducing the resulting degree-2 vertices via $`(1-u_1)(1-u_2) = 1-u`$ cancels all out-of-$`[0,1]`$ weights and yields an exact identity between two genuine probability measures on every $`L \times L`$ torus ($`L \ge 1`$):
   $$\mathbb{P}_{G_{L,L},\,\mathbf{p}}(E_2) = \mathbb{P}_{G^*_{L,L},\,1-\mathbf{p}}(E_2) = \mathbb{P}_{G_{L,L},\,\mathbf{p}}(E_0).$$

3. **Part (3) — Admissible Periodic 3-Hypergraph Criterion:**
   A periodic 3-hypergraph assignment admits the per-hyperedge $`\mathrm{Prob}(\text{all}) = \mathrm{Prob}(\text{none})`$ manifold iff (i) split-edge reduction + local dual star replacement is topologically isomorphic to the planar dual $`G^*`$ (excluding the kagome lattice), and (ii) the induced dual series weights match $`1 - p_e`$ orbit-compatibly (confirming checkerboard, bow-tie, row-rotated, asymmetric, and row-varying bow-ties give $`P_{2,2} = 0`$, while column-varying and scrambled assignments give $`P_{2,2} \neq 0`$).

---

## Verification

- **Lean 4.36.0 Core Formalization:** [`BowtiePercolation.lean`](BowtiePercolation.lean) — 1,444 lines, 466 declarations audited with zero external imports, zero `sorry`, zero `admit`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Independent Python Stdlib Verifier:** [`verify_all.py`](verify_all.py) — exits `0` with all 116 exact algebraic, negative star-triangle, exact torus polynomial, arrangement, and Monte Carlo checks passing.
