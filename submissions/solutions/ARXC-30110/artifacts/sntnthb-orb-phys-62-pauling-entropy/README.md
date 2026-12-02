# Unconditional Validity of Pauling's Residual Entropy Estimate for Regular Simple Graphs (`ORB-PHYS-62`)

This submission resolves **ORB-PHYS-62** inside **OpenProblemBench** (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)), proving Conjecture 1.1 of Hasheminezhad, Isaev, McKay, and Zhang ([`arXiv:2509.20671`](https://arxiv.org/abs/2509.20671)) **unconditionally**: for every sequence $`G = G(n)`$ of finite simple $`d`$-regular graphs with even $`d(n) \to \infty`$,

$$0 \le \rho(G) - \widehat{\rho}(G) = O\!\left(\frac{\log d}{d^{1/14}}\right) = o(1).$$

> **Relationship to `ARXC-30110/sntnthb-orb-phys-69-sklyanin`:** The `supersedes` field is required because `sntnthb-orb-phys-69-sklyanin.json` is already merged under `ARXC-30110`. Scientifically, **ORB-PHYS-62** (Pauling residual entropy) is completely independent of **ORB-PHYS-69** (Sklyanin algebras) and does not replace it.

---

## Proof Overview

1. **Exact Eulerian-Partition Representation & Hölder Splitting ($`k = \lfloor d^{1/14}\rfloor`$, $`L = \binom{k}{2}`$):**
   Writing $`\mathrm{EO}(G)((d/2)!)^n = \sum_{P \in \mathcal{P}(G)} 2^{|\mathcal{T}(P)|}`$ splits $`|\mathcal{T}(\mathbf{P})| = L_k(\mathbf{P}) + S_k(\mathbf{P})`$ via Hölder's inequality ($`\frac{2}{7} + \frac{5}{7} = 1`$). Since every $`\mathbf{P}`$ admits a hitting set $`U \subseteq V(G)`$ of size $`\lfloor n/k \rfloor`$ with $`L_k(\mathbf{P}) \le 2 Y(U)`$, choosing $`\lambda = 7\log 2`$ (`2^(7/2 L_k) <= 2^(7 Y(U)) = exp(lambda Y(U))`) yields $`\mathbb{E}[2^{\frac{7}{2} L_k(\mathbf{P})}] = \exp(O(n d^{-1/14}\log d))`$.
2. **Stratified Potential-Drop Switching Bound on $`S_k(\mathbf{P})`$:**
   Inverse $`\ell`$-switchings $`P \to P'`$ are stratified by the realized drop $`r = S_k(P) - S_k(P')`$:
   - **Range 1 ($`r \le 20`$):** The universal simple-graph count $`n d^{\ell - 1}`$ gives $`\hat{\alpha}(e) \le 4^{-20}`$ above $`M_0 = \lceil 2^{45} n L^3 / d \rceil = O(n d^{-4/7})`$.
   - **Range 2 ($`r \ge 21`$):** Destroying $`r`$ short trails destroys $`T`$ plus $`s \ge r - 1`$ edge-disjoint short trails $`R_j`$ occupying disjoint proper non-empty visit subsets $`I_j \subsetneq \mathbb{Z}/\ell\mathbb{Z}`$. Their intact $`P'`$-segments induce a non-self-loop multigraph $`H_{\mathrm{rem}}`$ on the $`\ell`$ edge-nodes of $`T`$ with max degree $`\le 2`$ and a deleted-edge-node forest $`F^*`$ of size $`F \ge \lceil s/2\rceil - 2 \ge (r-5)/2 \ge 8`$. Because every root has $`k(r_a) \in \{1,2\}`$ and every non-root has $`k(u) \in \{0,1\}`$, there are at most $`2^t \cdot 2^F \le 4^F`$ BFS child-count sequences, yielding lossless reconstruction of $`T`$ from $`P'`$ with $`\hat{\alpha}(e) \le 4^{-r}`$ for $`128 L^6 \le d`$.
   - **Tail & Moment:** Applying `switching_potential_theorem` gives $`\Pr(S_k(\mathbf{P}) > M) \le 2 \cdot 4^{-(M - M_0)}`$, and $`27^5 > 2^7 \cdot 10^5`$ yields $`\mathbb{E}[2^{\frac{7}{5} S_k(\mathbf{P})}] \le 23 (27/10)^{M_0} = \exp(O(n d^{-4/7}))`$.

---

## Verification

- **Lean 4.36.0 Core Formalization:** [`PaulingEntropy.lean`](PaulingEntropy.lean) — 1,724 lines, 292 declarations audited with zero external imports, zero `sorry`, zero `admit`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Independent Python Stdlib Verifier:** [`verify_all.py`](verify_all.py) — exits `0` with all 126 checks passing across exact double counting, excursion distribution, 99 lossless BFS trail reconstructions on $`4 \times K_{19}`$-linked / $`K_{33}`$ / $`K_{20,20}`$, exact `Fraction` ratio checks up to $`d = 10^{30}`$, adversarial irregular/multigraph counterexamples, and exact switching LP checks.
