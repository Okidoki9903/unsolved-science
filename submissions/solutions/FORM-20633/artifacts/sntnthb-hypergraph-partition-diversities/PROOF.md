# FORM-20633: Minimal Distortion Embeddings of Diversities in $\ell_1$

**Reference:** David Bryant and Paul Tupper, "Open Problem Statement: Minimal Distortion Embeddings of Diversities in $\ell_1$", `arXiv:1712.01960` (2017).

**Status:** `SOLVED_PART` — Complete first-principles proofs and standalone Lean 4 (`v4.36.0`, `Init`-only) formalizations of two genuinely still-open subproblems from `arXiv:1712.01960`, strictly disjoint from open PR `#2760` and all 2018–2026 published literature.

---

## 1. Literature & PR Exclusion Audit (through December 2026)

| Problem / Section in `arXiv:1712.01960` | Published Status (through Dec 2026) | PR `#2760` Status | Targeted Here? |
|---|---|---|---|
| Sec. 1 (Main Problem): worst-case $\ell_1$ distortion $f(n)$ for general $n$-point diversities | Published gap $\Omega(\log n)$ to $O(n)$ remains open. | PR `#2760` targets $\sqrt{n}$ two-sided distortion bound. | Excluded directly (Result A targets $k$-uniform hypergraph Steiner diversities in Sec. 2.3 & Sec. 4 Item 2). |
| Sec. 2.1 (Diameter diversities) & Sec. 2.4 (Ball diversities) | **Solved** by Jozefiak & Shepherd (`arXiv:2303.04199`, 2023): improved $O(\log^2 n)$ to tight $O(\log n)$. | Disjoint. | Excluded (already solved). |
| Sec. 2.2 (Steiner diversities) & Sec. 2.5 (TSP diversities) | Tight $O(\log n)$ already in 2017 paper. | Disjoint. | Excluded (already solved). |
| Sec. 2.3 (Theorem 3, Hypergraph Steiner diversities) & Sec. 4 Item 2 | Paper proves $O(k \log n)$ upper bound for max hyperedge size $k$; **no lower bound in $k$** beyond $\Omega(\log n)$ was known. | Disjoint. | **SOLVED (Theorems A1 & A2):** Sharp $\Omega(k)$ lower bound $(p+1)/4$ for $p$-uniform hypergraph Steiner diversities on $n \ge p^2$ points. |
| Sec. 2.6 (Partition diversities & non-negative linear combinations) | Paper gives $O(\log^2 n)$ (improved to $O(\log n)$ via Jozefiak–Shepherd 2023 as diameter diversities). | Disjoint. | **SOLVED (Theorems B1 & B2a):** Uniform constant 2 upper bound for all non-negative linear combinations of partition diversities, plus exact sharp lower bound $2(n-1)/n$ (even $n$) / $2n/(n+1)$ (odd $n$) on discrete diversities. |
| Sec. 4 Item 3 (Induced-metric $O(\sqrt{n})$ conjecture) | Conditionally refuted (under $P \neq NP$, polytime small-set queries) by Jozefiak & Shepherd (2023). | **Excluded:** PR `#2760` targets unconditional refutation. | Excluded. |

---

## 2. Main Results Proved and Formalized from First Principles

All definitions — exact rationals `Q`, diversity axioms `IsDiversity`, coordinate $\ell_1$ diversities `l1Diversity`, distortion `HasDistortion`, hypergraph connectivity `EdgeReachable` / `IsConnectedCover`, and hypergraph Steiner diversities `hypergraphSteinerDiv` — are built from first principles in `Form20633.lean` with zero external imports.

### Core Structural Engine

- **`Form20633.l1Diversity_as_cut_sum`**: For any finite coordinate embedding $\phi : \mathrm{Fin}\, n \to \mathrm{Fin}\, d \to \mathbb{Q}$, there exists an integer $D > 0$ and a finite list of cuts `cuts` such that for every subset $A \subseteq \mathrm{Fin}\, n$:

$$
D \cdot \hat{\delta}_\phi(A) = |\{S \in \mathrm{cuts} : S \text{ cuts } A\}|.
$$

- **`Form20633.hypergraphSteinerDiv_isDiversity`**: For any finite hypergraph on $\mathrm{Fin}\, n$ having a connected global cover, `hypergraphSteinerDiv` satisfies all three diversity axioms (non-negativity, vanishing iff $|A| \le 1$, and the multi-way triangle inequality).

### Main Result A — Sharp $\Omega(k)$ Lower Bound for $k$-Uniform Hypergraph Steiner Diversities (Sec. 2.3 & Sec. 4 Item 2)

- **`Form20633.affine_plane_steiner_diversity_distortion_lb`**: For every odd prime $p \ge 3$, consider the $p$-uniform affine-plane hypergraph $\mathcal H_p$ on $\mathbb F_p^2$ ($p^2$ vertices, $p(p+1)$ lines of size $p$). Every line $L$ has $\delta_{\mathcal H_p}(L) = 1$, while every parabola $P_{a,b,c} = \{(x, ax^2+bx+c) : x \in \mathbb F_p\}$ ($a \in \mathbb F_p^\times$) intersects every line in at most $2$ points and hence has $\delta_{\mathcal H_p}(P_{a,b,c}) \ge (p+1)/2$. By Cauchy–Schwarz on line incidences and an exact algebraic concavity identity, every cut $(S, \bar{S})$ of $\mathbb F_p^2$ satisfies

$$
\frac{|\{P \text{ cut by } S\}|}{(p-1)p^2} \le 2 \cdot \frac{|\{L \text{ cut by } S\}|}{p(p+1)}.
$$

  Therefore every $\ell_1$ embedding $\phi : \mathrm{Fin}\, p^2 \to \mathrm{Fin}\, d \to \mathbb{Q}$ with distortion $c_1 c_2$ satisfies

$$
c_1 c_2 \ge \frac{p + 1}{4}.
$$

- **`Form20633.hypergraph_steiner_k_uniform_lb`**: For every odd prime $p \ge 3$ and every $n \ge p^2$, attaching each extra vertex $u \ge p^2$ via a $p$-edge $\{u\} \cup \{(0,0), \dots, (0, p-2)\}$ yields a connected $p$-uniform hypergraph on $\mathrm{Fin}\, n$ whose hypergraph Steiner diversity satisfies `IsDiversity` and requires $\ell_1$ distortion at least $(p+1)/4$. This proves that the linear $k$-dependence of Theorem 3, namely $O(k \log n)$, in `arXiv:1712.01960` is sharp up to the $\log n$ factor for all $k = p \le \sqrt{n}$.

### Main Result B — Exact Constant-2 Bound for Partition Diversity Combinations & Sharpness (Sec. 2.6)

- **`Form20633.partition_combo_l1_distortion_le_two`**: Every finite non-negative linear combination $\delta = \sum_j \alpha_j \delta_{\pi_j}$ ($\alpha_j \ge 0$) of partition diversities on $\mathrm{Fin}\, n$ has an explicit $\ell_1$ embedding $\phi : \mathrm{Fin}\, n \to \mathrm{Fin}\, d \to \mathbb{Q}$ satisfying

$$
\frac{1}{2}\,\delta(A) \le \hat{\delta}_\phi(A) \le \delta(A) \quad \forall A \subseteq \mathrm{Fin}\, n,
$$

  i.e., distortion at most $2$ uniformly in $n$, block counts, and number of partitions (improving $O(\log^2 n)$ in Section 2.6 of `arXiv:1712.01960` and $O(\log n)$ via Jozefiak–Shepherd 2023).

- **`Form20633.discrete_diversity_distortion_lb`**: For every $n \ge 2$, every $\ell_1$ embedding of the discrete diversity $\delta_\rho$ on $\mathrm{Fin}\, n$ (the partition diversity of the singleton partition) has distortion

$$
c_1 c_2 \ge
\begin{cases}
\dfrac{2(n-1)}{n} & \text{if } n \text{ is even}, \\[6pt]
\dfrac{2n}{n+1} & \text{if } n \text{ is odd},
\end{cases}
$$

  which converges to $2$ as $n \to \infty$, proving that the constant $2$ in `partition_combo_l1_distortion_le_two` is sharp.

---

## 3. Verification & Axiom Audit

- **Lean 4 compiler:** Lean `v4.36.0` (`Init`-only, zero external imports, 4,558 lines, exit code `0`, zero warnings).
- **`#print axioms` output (all main theorems):**
  - `Form20633.l1Diversity_as_cut_sum`: `[propext, Classical.choice, Quot.sound]`
  - `Form20633.hypergraphSteinerDiv_isDiversity`: `[propext, Classical.choice, Quot.sound]`
  - `Form20633.affine_plane_steiner_diversity_distortion_lb`: `[propext, Classical.choice, Quot.sound]`
  - `Form20633.hypergraph_steiner_k_uniform_lb`: `[propext, Classical.choice, Quot.sound]`
  - `Form20633.partition_combo_l1_distortion_le_two`: `[propext, Classical.choice, Quot.sound]`
  - `Form20633.discrete_diversity_distortion_lb`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python verification:** `verify_all.py` (stdlib-only) passed all 4 verification suites (affine-plane incidence geometry & exhaustive $\mathbb F_3^2$ cut-ratio check, constant 2 partition-combination embedding, exact discrete-diversity distortion for $n = 2..10$, and static purity audit).

---

## 4. Files

- `Form20633.lean` — Complete standalone `Init`-only Lean 4 (`v4.36.0`) formalization (4,558 lines).
- `verify_all.py` — Portable stdlib-only independent verification script.
- `REPORT.md` — This summary report.
