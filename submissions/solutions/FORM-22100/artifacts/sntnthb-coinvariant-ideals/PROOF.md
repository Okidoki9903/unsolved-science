# FORM-22100: Resolution of Section 7 Open Problems on the Homogeneous and Power-Sum Generalized Coinvariant Ideals $I^h_{n,k}$ and $I^p_{n,k}$

- **Source Paper:** James Haglund, Brendon Rhoades, and Mark Shimozono, *Ordered set partitions, generalized coinvariant algebras, and the Delta Conjecture*, `arXiv:1609.07575` [math.CO], *Advances in Mathematics* **329** (2018), 851–915.
- **Status:** `SOLVED_PART` (Exact resolution of the Section 7 open problems on the homogeneous and power-sum ideals $I^h_{n,k}$ and $I^p_{n,k}$ across three infinite families — $I^h_{n,2}$, the half-triangle $I^p_{n,k}$ for $2k \le n + 1$, and the single-power-sum family $I^p_{2k-2, k}$ and $\langle x_0^k, \dots, x_{n-1}^k, p_{k-1} \rangle$ — together with the complete coincidence/separation classification correcting a blanket remark in Section 7; the general $I^h_{n,k}$ for $3 \le k \le n - 1$, multi-generator $I^p_{n,k}$ for $2k \ge n + 3$, and the full Valley Delta Conjecture remain open).

---

## 1. Literature Audit Through December 2026

From the exact source (`OSPcoinvariant.tex`, Section 2 and Section 7), we audited every open conjecture and problem in `arXiv:1609.07575`:

| Problem in `arXiv:1609.07575` | Status as of Dec 2026 |
|---|---|
| Conjecture 2.1 (Delta Conjecture, **Rise** version) | **Solved** (D'Adderio–Mellit 2022; Blasiak–Haiman–Morse–Pun–Seelinger 2023) |
| Conjecture 2.1 (Delta Conjecture, **Valley** version) | **Open** in full generality (partial results for $q=0$, $t=0$, and low $t$ slices) |
| **Section 7 unnumbered problem (lines 4063–4080):** Coincidence/separation, Hilbert series, and Frobenius character of $\mathbb Q[\mathbf x_n]/I^h_{n,k}$ and $\mathbb Q[\mathbf x_n]/I^p_{n,k}$ | **Open** (no prior resolution found in literature through Dec 2026) — **Targeted & Resolved here for infinite families** |
| Problem 7.1 (Tanisaki filtration of $R_{n,k}$) | Active / partially addressed (Griffin rank varieties; Swanson 2024 Tanisaki witness relations) |
| Problem 7.2 (Schubert basis & $F_{n,k}$) | **Solved** (Pawlowski–Rhoades 2019, noted in paper footnote) |
| Problem 7.3 ($W$-analog $I_{W,k}$ for Coxeter complexes) | **Solved** for $G(r,1,n)$ (Chan–Rhoades); open for general $W$ |
| Problem 7.4: $\mathrm{Frob}(R_{n,k,\mu})$ | **Solved** (Meyer, noted in paper footnote) |
| Problem 7.5 ($H_n(q)$-analog of $R_{n,k}$) | **Solved** (Huang–Rhoades–Scrimshaw, noted in paper footnote) |
| Problem 7.6 (Bigraded module for Delta Conjecture) | **Open** (conjectural superspace model by Zabrocki 2019) |
| Problems 7.7 & 7.8 (Singly graded modules at $t=1$ and $t=1/q$) | **Open** for general $k < n$ |

---

## 2. Main Theorems Proved from First Principles

For $1 \le k \le n$, let $M_{n,k} = \langle x_0^k, \dots, x_{n-1}^k \rangle \subseteq \mathbb Q[x_0, \dots, x_{n-1}]$, and define:

$$
I_{n,k} = M_{n,k} + \langle e_{n-k+1}, \dots, e_n \rangle, \quad I^h_{n,k} = M_{n,k} + \langle h_{n-k+1}, \dots, h_n \rangle, \quad I^p_{n,k} = M_{n,k} + \langle p_{n-k+1}, \dots, p_n \rangle.
$$

### Theorem 1 (Complete Coincidence & Separation Classification — Sharpening HRS18 Section 7)
In Section 7 (`OSPcoinvariant.tex`, line 4075), Haglund–Rhoades–Shimozono remark that for $k < n$, "none of the ideals $I_{n,k}, I^h_{n,k},$ or $I^p_{n,k}$ coincide." We prove the exact classification over $\mathbb Q$ for all $1 \le k \le n$:
1. **`ideals_eq_k1`**: For $k = 1$ (and classically $k = n$), $I_{n,1} = I^h_{n,1} = I^p_{n,1} = M_{n,1}$.
2. **`Ih_eq_Ie_k2`** (refuting the blanket claim for $k = 2$): For **all** $n \ge 2$, $I^h_{n,2} = I_{n,2}$, because $h_d(\mathbf x_n) - e_d(\mathbf x_n) \in M_{n,2}$ for every $d \ge 0$. Consequently,

$$
\mathrm{Hilb}(R^h_{n,2}; q) = \mathrm{Hilb}(R_{n,2}; q) = (1+q)^n - q^{n-1} - q^n, \qquad \dim_{\mathbb Q} R^h_{n,2} = 2^n - 2,
$$

   and $\mathrm{grFrob}(R^h_{n,2}; q) = \sum_{d=0}^{n-2} q^d h_d h_{n-d} + q^{n-1} s_{(n-1, 1)}$.
3. **`Ip_ne_Ie_k2`**: For all $n \ge 3$, $I^p_{n,2} = M_{n,2} \ne I_{n,2} = I^h_{n,2}$.
4. **`ideals_pairwise_distinct`**: For **all** $3 \le k \le n - 1$, the three ideals $I_{n,k}, I^h_{n,k}, I^p_{n,k}$ are **pairwise distinct** (proved via a lowest-degree proportionality lemma modulo $M_{n,k}$ evaluated on the test monomials $x_0 x_1 \cdots x_{d-1}$ and $x_0^2 x_1 \cdots x_{d-2}$ at $d = n - k + 1$).

### Theorem 2 (Exact Generator Reduction & Half-Triangle Collapse of $I^p_{n,k}$)
1. **`Ip_eq_IpRed`**: For all $1 \le k \le n$, every $p_d$ with $d \ge k$ lies in $M_{n,k}$, so

$$
I^p_{n,k} = \langle x_0^k, \dots, x_{n-1}^k, p_{n-k+1}, \dots, p_{k-1} \rangle.
$$

2. **`Ip_eq_M_half_triangle`**: Whenever $2k \le n + 1$ (the entire lower half-triangle of parameters), the power-sum generator list is empty, so $I^p_{n,k} = M_{n,k}$, giving:

$$
\mathrm{Hilb}(R^p_{n,k}; q) = (1 + q + \dots + q^{k-1})^n, \qquad \dim_{\mathbb Q} R^p_{n,k} = k^n, \qquad \mathrm{grFrob}(R^p_{n,k}; q) = h_n[\mathbf x(1 + q + \dots + q^{k-1})].
$$

### Theorem 3 (Boolean-Lattice $\mathfrak sl_2$ Hard Lefschetz & Exact Resolution of $R^p_{2k-2, k}$)
On the boundary diagonal $n = 2k - 2$ ($k \ge 2$), Theorem 2 gives $I^p_{2k-2, k} = \langle x_0^k, \dots, x_{n-1}^k, p_{k-1} \rangle$. More generally, for **all** $n \ge 1$ and $k \ge 2$, we resolve $Q_{n,k} := \mathbb Q[\mathbf x_n] / \langle x_0^k, \dots, x_{n-1}^k, p_{k-1} \rangle$:
1. **Block Decomposition (`mul_p_pred_coeff`)**: For every bounded monomial $\gamma \in \{0, \dots, k-1\}^n$,

$$
(f \cdot p_{k-1})_{\gamma} = \sum_{i : \gamma_i = k - 1} f_{\gamma - (k-1)e_i}.
$$

   Coordinates taking values in $\{1, \dots, k-2\}$ are invariant; on the remaining $m$ coordinates (taking values in $\{0, k-1\}$), multiplication by $p_{k-1}$ acts identically as the Boolean-lattice up-operator $U$ on $B_m$.
2. **$\mathfrak sl_2$ Hard Lefschetz on $B_m$ (`ip_U_eq_ip_D`, `sl2_commutator`, `U_injective_of_two_mul_lt`, `D_injective_of_lt_two_mul`, `U_surjective_of_lt_two_mul`)**:
   Using the exact adjointness $\langle Uf, g \rangle = \langle f, Dg \rangle$, the commutator identity

$$
(DU - UD)(f)(S) = (m - 2|S|) f(S),
$$

   and Gram–Schmidt orthogonal projection over $\mathbb Q$, we prove from first principles that $U_j$ is injective for $2j < m$ and surjective for $2(j+1) > m$.
3. **Exact Hilbert Series, Dimension, and Graded Frobenius Series (`count_masks_popcount`, `sum_cokerDimB`)**:
   Each $B_m$ block contributes $\binom{m}{j} - \binom{m}{j-1}$ at level $j \le \lfloor m/2 \rfloor$ (and $0$ above), telescoping to $\binom{m}{\lfloor m/2 \rfloor}$. Summing over all blocks gives:

$$
\mathrm{Hilb}(Q_{n,k}; q) = \sum_{m=0}^n \binom{n}{m} (q + q^2 + \dots + q^{k-2})^{n-m} \sum_{j=0}^{\lfloor m/2 \rfloor} \left(\binom{m}{j} - \binom{m}{j-1}\right) q^{(k-1)j},
$$

$$
\dim_{\mathbb Q} Q_{n,k} = \sum_{m=0}^n \binom{n}{m} (k - 2)^{n - m} \binom{m}{\lfloor m/2 \rfloor},
$$

$$
\mathrm{grFrob}(Q_{n,k}; q) = \sum_{m=0}^n \left(\sum_{j=0}^{\lfloor m/2 \rfloor} q^{(k-1)j} s_{(m-j, j)}\right) h_{n-m}[\mathbf x(q + \dots + q^{k-2})].
$$

   In particular, for $n = 2k - 2$: $\dim R^p_{4,3} = 35$ (`[1, 4, 9, 12, 9]`) and $\dim R^p_{6,4} = 1716$ (`[1, 6, 21, 55, 114, 195, 280, 336, 330, 245, 111, 21, 1]`).

---

## 3. Verification Summary

- **Standalone Lean 4 (`v4.36.0`, `Init`-only):** `Form22100.lean` (2,708 lines, zero external imports, zero warnings, zero custom axioms).
- **Axioms verified via `#print axioms`:** Every main theorem depends only on `[propext, Classical.choice, Quot.sound]` (or a subset / none):
  - `inIdeal_M_iff`, `ideals_eq_k1`, `Ih_eq_Ie_k2`, `Ip_eq_IpRed`, `Ip_eq_M_half_triangle`, `Ip_ne_Ie_k2`, `ideals_pairwise_distinct`
  - `ip_U_eq_ip_D`, `sl2_commutator`, `U_injective_of_two_mul_lt`, `D_injective_of_lt_two_mul`, `U_surjective_of_lt_two_mul`, `mul_p_pred_coeff`, `count_masks_popcount`, `sum_cokerDimB`
  - `check_dim_Rp_4_3`, `check_dim_Rp_6_4` (zero axioms)
- **Independent Python verification:** `verify_all.py` (stdlib-only) independently verifies the classification, half-triangle collapse, $R^h_{n,2}$, Boolean-lattice ranks for $1 \le m \le 6$, and exact Hilbert series of $Q_{n,k}$ and $R^p_{2k-2, k}$, including $(4,3)$ and $(6,4)$. All checks pass.
