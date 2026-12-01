# ORB-PHYS-77: Complete Parameterized Approximation Complexity (FPTRAS) of $`T^k_G(x, y)`$

**Status:** `SOLVED_COMPLETE` (OpenProblemBench `ORB-PHYS-77` in `ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1))

## 1. Problem Statement & Main Theorem

Let $`G = (V, E)`$ be a simple, irreflexive undirected graph (following Roth–Schmitt–Wellnitz, ICALP 2021) with $`|V| = n`$, $`|E| = m`$, and $`k(A)`$ denoting the number of connected components of $`(V, A)`$. For $`(x, y) \in \mathbb{Q}^2`$ and parameter $`k \in \mathbb{N}`$, the parameterized Tutte polynomial is
$$T^k_G(x, y) = \sum_{A \in \binom{E(G)}{k}} (x-1)^{k(A)-k(E(G))} (y-1)^{k(A)+k-|V(G)|}.$$

Roth, Schmitt, and Wellnitz (ICALP 2021) established an FPTRAS whenever $`q := (x-1)(y-1) \in [0, 1]`$ and left all rational points outside $`[0, 1]`$ ($`q > 1`$ or $`q < 0`$) open in the sign-plus-magnitude approximation model.

### Main Result (Complete FPTRAS Classification)

- **Theorem 1 (Unconditional FPTRAS for $`q \notin [0, 1]`$):**
  For every rational pair $`(x, y) \in \mathbb{Q}^2`$ with $`q = (x-1)(y-1) \notin [0, 1]`$ (both $`q > 1`$ and $`q < 0`$), there exists a randomized algorithm that on input $`(G, k, \varepsilon, \delta)`$ outputs $`(\widehat{M}, \hat{s}) \in \mathbb{Q}_{\ge 0} \times \{-1, 0, +1\}`$ in time $`f(k, x, y) \cdot \mathrm{poly}(|G|, 1/\varepsilon, \log(1/\delta))`$ such that with probability at least $`1 - \delta`$, $`\hat{s} = \mathrm{sgn}(T^k_G(x, y))`$ (exact sign) and $`(1 - \varepsilon)|T^k_G(x, y)| \le \widehat{M} \le (1 + \varepsilon)|T^k_G(x, y)|`$. Thus **every rational point $`(x, y) \in \mathbb{Q}^2`$ admits an unconditional FPTRAS** on simple graphs.
- **Theorem 2 (Auxiliary Non-Parameterized FPRAS Hardness for $`q > 2`$):**
  For every $`(x, y) \in \mathbb{Q}^2`$ with $`q = (x-1)(y-1) > 2`$, $`T^k_G(x, y)`$ admits no (non-parameterized) FPRAS unless $`\mathsf{\#BIS}`$ admits an FPRAS (by reduction from Goldberg–Jerrum 2012 on $`T_G(2, 1+q) = \sum_{k=0}^m T^k_G(2, 1+q)`$). Existence of a non-parameterized FPRAS for $`1 < q \le 2`$ and $`q < 0`$ remains open.

---

## 2. Mathematical Proofs

### 2.1 Hyperbola Factorization & Same-Hyperbola Scaling (`tutte_hyperbola_factorization`, `tutte_same_hyperbola_scaling`)

For $`q = (x-1)(y-1) \notin [0, 1]`$, we have $`x \neq 1`$ and $`y \neq 1`$. Setting the cyclomatic number (nullity) $`\nu(A) := k(A) + k - n \in \{0, \dots, k\}`$, every $`A \in \binom{E}{k}`$ satisfies $`k(A) - n = \nu(A) - k`$, yielding
$$T^k_G(x, y) = (x - 1)^{n - k(E) - k}\, P_{G, k}(q), \qquad P_{G, k}(q) := \sum_{A \in \binom{E}{k}} q^{\nu(A)} = \sum_{j=0}^k c_j(G, k) q^j.$$
Hence any two points on the same hyperbola satisfy $`T^k_G(x_2, y_2) = ((x_2 - 1)/(x_1 - 1))^{n - k(E) - k} T^k_G(x_1, y_1)`$, reducing sign-plus-magnitude approximation of $`T^k_G(x, y)`$ cleanly to $`P_{G, k}(q)`$.

### 2.2 Positive Region $`q > 1`$ (`pos_region_polyPk_lower`, `pos_region_exact_sign`, `pos_region_second_moment_bound`)

For $`k \le m`$ and $`q > 1`$, $`1 \le q^{\nu(A)} \le q^k`$ for all $`A \in \binom{E}{k}`$:
1. **Exact sign:** $`P_{G, k}(q) \ge \binom{m}{k} > 0`$, so $`\mathrm{sgn}(T^k_G(x, y)) = \mathrm{sgn}((x - 1)^{n - k(E) - k})`$.
2. **Bounded relative variance:** For $`A \sim \mathrm{Unif}(\binom{E}{k})`$ and $`X = q^{\nu(A)}`$, $`\mathbb{E}[X^2]/\mathbb{E}[X]^2 \le q^k`$. Median-of-means with $`\lceil 4 q^k / \varepsilon^2 \rceil`$ samples per block over $`2\lceil 2\ln(2/\delta) \rceil + 1`$ blocks gives an unconditional **FPTRAS** in $`O(q^k \varepsilon^{-2}\log(1/\delta)\,\mathrm{poly}(|G|))`$ time.

### 2.3 Mixed-Sign Region $`q < 0`$ (`simple_graph_cycle_injection_bound`, `neg_region_domination_bound`, `neg_region_exact_sign`, `neg_region_second_moment_bound`)

Although small graphs exhibit sign cancellations (e.g. $`T^3_{K_3}(2, 0) = -1 < 0`$), acyclic subsets dominate once $`m \ge m_0(q, k)`$:
1. **Simple-Graph Cycle Injection Bound (`simple_graph_cycle_injection_bound`):** Constructive leaf-stripping proves that for every simple graph $`G`$ with $`m`$ edges and every $`k \ge 1`$, picking a canonical redundant edge $`e^*`$ from the 2-core of any cyclic subset $`A \in \binom{E}{k}`$ gives an injective map $`A \mapsto (A \setminus \{e^*\}, e^*)`$, forcing
   $$c_{\ge 1}(G, k) := |\{A \in \binom{E}{k} : \nu(A) > 0\}| \le \binom{m}{k-1}\binom{2k-2}{2}.$$
2. **Domination Threshold (`domThreshold`, `neg_region_domination_bound`):** For $`U(q, k) := 1 + |q|^k`$ and $`m \ge m_0(q, k) := k + 2(1 + U(q, k)) k \binom{2k-2}{2}`$, we have $`(1 + U(q, k)) c_{\ge 1}(G, k) \le \frac{1}{2}\binom{m}{k}`$, hence
   $$P_{G, k}(q) \ge \frac{1}{2}\binom{m}{k} > 0.$$
3. **Complete FPTRAS for $`q < 0`$:**
   - If $`k = 0`$ or $`k > m`$: deterministic exact output.
   - If $`1 \le k \le m < m_0(q, k)`$: enumerate all $`\binom{m}{k} \le \binom{m_0(q, k)}{k} = f(k, q)`$ subsets in FPT time (exact sign and magnitude).
   - If $`m \ge m_0(q, k)`$: exact sign $`\mathrm{sgn}(T^k_G(x, y)) = \mathrm{sgn}((x - 1)^{n - k(E) - k})`$ and $`\mathbb{E}[X^2]/\mathbb{E}[X]^2 \le 4 U(q, k)^2`$ yield an unconditional median-of-means **FPTRAS**.

---

## 3. Formal & Adversarial Verification Summary

- **Pure Lean 4 (`v4.36.0` core):** `ParamTutteDichotomy.lean` (2,842 lines, zero external imports, zero `sorry`, zero `native_decide`, audited across 592 declarations to `[propext, Classical.choice, Quot.sound]` only).
- **Pure-Stdlib Python Adversarial Suite:** `verify_all.py` (289 lines) verifying exact hyperbola factorization, scaling, Ising $`q=2`$ identity, cycle injection bounds across 14 graphs & 10 rational points, $`K_{11}` domination ($`c_{\ge 1} = 165 \le 8910`$, $`P_{K_{11}, 3}(-1/4)/\binom{55}{3} = 0.992138 \ge 0.5`$), and end-to-end FPTRAS runs across $`q > 1`$ and $`q < 0`$ below/above threshold.

### Reproduction

```bash
python tools/lean_check.py submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-77-tutte/ParamTutteDichotomy.lean
python submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-77-tutte/verify_all.py
```
