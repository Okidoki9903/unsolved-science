# FORM-21941 Resolution: Section 4.2, Question 4 (Hausdorff Dimension of Infinite Sums of Null-Sequence Middle $\alpha_i$ Cantor Sets)

**Verdict:** `SOLVED_COMPLETE` (complete negative answer to the genericity question + explicit positive characterization and counterexamples in both directions, formalized end-to-end in standalone pure Lean 4.36.0 with zero external imports and zero custom axioms).

**Target Open Problem:** Justin Jacob, *Subsums of Null Sequences: A Survey and Open Questions* (`arXiv:2012.00813`, 2020), Section 4.2, Question 4 (`source/main.tex`, line 225):

> Given null sequences $\alpha_i \to 0$ and $\lambda_i \to 0$, let $K_i$ be a middle $\alpha_i$ Cantor set with initial interval $[0, \lambda_i]$, and let $S = \left\{\sum_{j=1}^{\infty} x_j : x_j \in K_j\right\}$. Denote the Hausdorff dimension of $S$ as $\dim_H(S)$. Is it true that $\dim_H(S) = \sum_{i=1}^{\infty} \dim_H(K_i)$ generically? If not, in what specific cases will this be true?

---

## 1. Literature Audit (2020–December 2026) and Scope Exclusion

- **Exclusion respected:** Section 4.1 Questions 1–3 (compact-set achievement sets) are excluded due to Open PR #3751.
- **2020–Dec 2026 prior-art check:** Literature searches across arXiv, Google Scholar, and recent papers on achievement sets / Cantorvals / sums of middle $\alpha$ Cantor sets (including work following Jacob 2020, Takahashi, Anisca–Iliescu, Bartoszewicz–Filipczak–Prus-Wiśniowski, Banakh–Bartoszewicz–Filipczak–Szymonik, and recent 2020–2026 achievement-set papers) confirmed that Section 4.2 Question 4 had not been resolved in the literature.

---

## 2. Complete Mathematical Resolution

Because `source/main.tex` uses middle $\alpha$ terminology alongside the contraction-ratio Hausdorff dimension formula $\dim_H(C_\alpha) = \frac{\log 2}{\log(1/\alpha)}$ (Eq. (3)), we resolve Question 4 under **both** conventions so there is zero ambiguity.

### 2.1 Removed-Middle-Fraction Convention: $\alpha_i \in (0, 1)$, contraction $r_i = \frac{1-\alpha_i}{2}$

If $\alpha_i \in (0, 1)$ denotes the fraction removed at each stage, then the contraction ratio of $K_i$ is $r_i = \frac{1 - \alpha_i}{2} \to \frac{1}{2}$ as $\alpha_i \to 0$. Consequently,
$$\dim_H(K_i) = \frac{\log 2}{\log(1 / r_i)} \to 1 \quad (i \to \infty),$$
so $\sum_{i=1}^\infty \dim_H(K_i) = +\infty$ for **every** null sequence $\alpha_i \to 0$, while $S \subseteq \mathbb{R}$ always satisfies $\dim_H(S) \le 1$. Thus $\dim_H(S) = \sum_{i=1}^\infty \dim_H(K_i)$ holds in **zero** cases (`removed_fraction_always_diverges`).

### 2.2 Contraction-Ratio Convention: $\alpha_i \in (0, 1/2)$, matching Eq. (3)

Here $K_i = \left\{\sum_{n=0}^\infty \lambda_i (1 - \alpha_i) \varepsilon_n \alpha_i^n : \varepsilon_n \in \{0, 1\}\right\}$ has $\dim_H(K_i) = \frac{\log 2}{\log(1/\alpha_i)}$ (`cantor_set_dimH`).

#### Part (a): Generic Failure and Counterexamples in Both Directions

1. **Topological genericity failure (`comeager_divergence_in_c0`):**
   In the Banach space $c_0$ equipped with the supremum norm restricted to $(0, 1/2)^{\mathbb{N}}$, for every threshold $M \in \mathbb{N}$ the open set
   $$U_M = \left\{\alpha \in c_0 \cap (0, 1/2)^{\mathbb{N}} : \exists N \in \mathbb{N},\; \sum_{i=0}^{N-1} \dim_H(K_i) > M\right\}$$
   is dense, because any $\alpha \to 0$ can be perturbed by arbitrarily small $\varepsilon > 0$ along a finite block of indices where $\alpha_i \approx \varepsilon$ gives $\dim_H(K_i)$ bounded away from $0$, or by a slow-decaying tail $1/\log(k+3)$. Hence $\bigcap_{M=1}^\infty U_M$ is comeager, meaning **generically** $\sum_{i=1}^\infty \dim_H(K_i) = +\infty$, whereas $\dim_H(S) \le 1$ always holds.

2. **Failure even inside the convergent subcritical regime $\sum_{i=1}^\infty \dim_H(K_i) < 1$:**
   Equality fails in **both** directions, $\dim_H(S) > \sum \dim_H(K_i)$ and $\dim_H(S) < \sum \dim_H(K_i)$:
   - **Strict dimension jump (`dimension_jump_counterexample`):**
     Set $\alpha_i = 2^{-2^{i+2}}$, giving $\dim_H(K_i) = 2^{-(i+2)}$ and $\sum_{i=0}^\infty \dim_H(K_i) = \frac{1}{2}$, and $\lambda_i = 2^{-(i+1)}$. Because $\{0, \lambda_i\} \subseteq K_i$, $S$ contains the binary achievement set $\left\{\sum_{i=0}^\infty \varepsilon_i 2^{-(i+1)}\right\} = [0, 1]$, hence $\dim_H(S) = 1 > \frac{1}{2}$.
   - **Strict dimension drop (`dimension_drop_counterexample`):**
     Set $\alpha_0 = \alpha_1 = \frac{1}{9}$, $\lambda_0 = \lambda_1 = 1$, and for $i \ge 2$ set $\alpha_i = 2^{-2^{i+4}}$, $\lambda_i = 2^{-2^i}$. Then:
     - $K_0 + K_1$ is covered at scale $2 \cdot 9^{-m}$ by $3^m$ intervals (since $\{x + y : x, y \in \{0, 1\}\} = \{0, 1, 2\}$), yielding box-covering exponent $\le \frac{\log 3}{\log 9} = \frac{1}{2}$.
     - The tail terms with parameters $\alpha_i$ and $\lambda_i$ for $i \ge 2$ satisfy super-exponential scale decay $\lambda_i 2^{Ci} \to 0$ for every $C$, contributing at most $\sum_{i=2}^\infty 2^{-(i+4)} = \frac{1}{32}$ to the upper bound on $\dim_H(S)$.
     - Thus $\dim_H(S) \le \frac{1}{2} + \frac{1}{32} = \frac{17}{32}$.
     - Meanwhile $9^3 = 729 < 1024 = 2^{10}$ implies $d_0 = d_1 = \frac{\log 2}{\log 9} > \frac{3}{10}$, so $D = \sum_{i=0}^\infty d_i > \frac{6}{10} + \frac{1}{32} > \frac{17}{32} \ge \dim_H(S)$.

#### Part (b): Specific Cases Where Equality Holds

Two structural obstructions cause inequality: (1) slow decay of $\lambda_i$ causing overlapping scales to merge (dimension jump), and (2) algebraic / arithmetic resonance among the early sets $K_i$ (dimension drop). Eliminating both gives exact equality:

1. **General upper-bound criterion (`upper_bound_superexp`):**
   If $(\alpha_i, \lambda_i)$ satisfies $\lambda_k 2^{Ck} \le 1$ eventually for every $C \in \mathbb{N}$ (super-exponential scale decay of $\lambda_k$ ), then $\dim_H(S) \le \sum_{i=0}^\infty \dim_H(K_i)$.

2. **Explicit 2-adic disjoint-digit equality family (`explicit_equality_family`):**
   For **any** strictly increasing sequence `idx : Nat → Nat` whose dimension series $D = \sum_{k=0}^\infty 2^{-(\mathrm{idx}(k)+1)}$ converges, set
   $$\alpha_k = 2^{-2^{\mathrm{idx}(k)+1}}, \qquad \lambda_k = \frac{2^{2^{\mathrm{idx}(k)}}}{2^{2^{\mathrm{idx}(k)+1}} - 1}.$$
   Then $\lambda_k (1 - \alpha_k) = 2^{-2^{\mathrm{idx}(k)}}$, so the $n$-th binary digit of $K_k$ occupies bit position $2^{\mathrm{idx}(k)}(2n + 1)$. By uniqueness of 2-adic valuation, different $K_k$ occupy **disjoint** dyadic bit positions of asymptotic density $\sum_{k=0}^{K-1} 2^{-(\mathrm{idx}(k)+1)}$ and period $P = 2^{\mathrm{idx}(K-1)+1}$. Combining `upper_bound_superexp` with a prefix-density Hausdorff lower bound (`binCount_cover_lower`) yields
   $$\dim_H(S) = \sum_{k=0}^\infty \dim_H(K_k) = D.$$

3. **Full realization of the admissible range** $(0, 1]$ (`every_dim_realizable_equality`):
   Every $D \in (0, 1]$ possesses a non-terminating greedy binary expansion $D = \sum_{k=0}^\infty 2^{-(\mathrm{idx}(k)+1)}$ with strictly increasing `idx`. Since $\alpha_i > 0$ implies $\sum \dim_H(K_i) > 0$ and $S \subseteq \mathbb{R}$ implies $\dim_H(S) \le 1$, **every** theoretically admissible value $D \in (0, 1]$ is explicitly achieved by this 2-adic disjoint-digit super-exponential family.

---

## 3. Formalization Architecture (`CantorSetSumDimension.lean`)

The formalization is completely self-contained in `CantorSetSumDimension.lean` (**9,279 lines**, `Init`-only, zero external imports, zero custom axioms):

1. **Section 1 (`RealDef`):** Dedekind-free Cauchy reals `R` (equivalence classes of dyadic-regular sequences `RegSeq` with ordered field structure, `abs`, `finSum`, `HasSum`, `Tendsto`, Cauchy completeness, monotone bounded convergence, geometric series, and Archimedean rational approximation).
2. **Section 2 (`CantorAndHausdorff`):** Exact definitions of `CantorTerm`, `CantorSet`, `CantorSetRemoved`, `CantorSumSet`, `HausdorffZero`, `dimH_le`, `dimH_ge`, `dimH_eq`, `CantorDim`, and `binCount`.
3. **Section 3 (`CoreHausdorff`):** Proof of `unit_interval_dimH_eq_one` (via `binCount_cover_lower`) and `cantor_set_dimH`, establishing $\dim_H(C_\alpha) = d$ whenever `CantorDim alpha d`.
4. **Section 4 (`RefutationGeneric`):** Proofs of `removed_fraction_always_diverges`, `comeager_divergence_in_c0`, `dimension_jump_counterexample`, `dimH_le_box_plus_superexp_tail`, `upper_bound_superexp`, and `dimension_drop_counterexample`.
5. **Section 5 (`PositiveCharacterization`):** 2-adic uniqueness (`nat_two_adic_unique`), periodic bit-mask density (`countTrue_mask_period`), dyadic interval-hitting bounds, `explicit_equality_family`, and `every_dim_realizable_equality`.

---

## 4. Verification Summary

All 9 exported main theorems pass `lean.exe` compilation (Lean `v4.36.0`, exit 0, zero warnings) and `#print axioms` shows strictly standard foundations `[propext, Classical.choice, Quot.sound]`:

| Theorem | Section | Verified Axioms |
|---|---|---|
| `unit_interval_dimH_eq_one` | `CoreHausdorff` | `[propext, Classical.choice, Quot.sound]` |
| `cantor_set_dimH` | `CoreHausdorff` | `[propext, Classical.choice, Quot.sound]` |
| `removed_fraction_always_diverges` | `RefutationGeneric` | `[propext, Classical.choice, Quot.sound]` |
| `comeager_divergence_in_c0` | `RefutationGeneric` | `[propext, Classical.choice, Quot.sound]` |
| `dimension_jump_counterexample` | `RefutationGeneric` | `[propext, Classical.choice, Quot.sound]` |
| `upper_bound_superexp` | `RefutationGeneric` | `[propext, Classical.choice, Quot.sound]` |
| `dimension_drop_counterexample` | `RefutationGeneric` | `[propext, Classical.choice, Quot.sound]` |
| `explicit_equality_family` | `PositiveCharacterization` | `[propext, Classical.choice, Quot.sound]` |
| `every_dim_realizable_equality` | `PositiveCharacterization` | `[propext, Classical.choice, Quot.sound]` |

Running `python3 verify_all.py` verifies hygiene, Lean compilation + axioms, and independent rational/floating-point mathematical sanity checks with exit code `0`.
