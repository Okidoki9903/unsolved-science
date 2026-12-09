# FORM-22050: Complete Negative Resolution of Question 3.3.5 in Fan Qin's Quantum Cluster Algebras (`arXiv:1501.04085`)

## 1. Target Paper & Literature Audit Through December 2026

- **Paper:** Fan Qin, *Triangular bases in quantum cluster algebras and monoidal categorification conjectures*, `arXiv:1501.04085` [math.QA], *Duke Mathematical Journal* 166(12), 2017, pp. 2337–2442.
- **Complete inventory of conjectures and open questions extracted verbatim from `arXiv:1501.04085` (`paper.tex`):**
  1. **Conjecture 3.2.8 (`conj:FG_conj`, Fock–Goncharov basis conjecture):** Already noted as failing in full generality by Gross–Hacking–Keel–Kontsevich (`arXiv:1411.1394`) in Remark `rem:progress_FG_conj`.
  2. **Conjecture 8.2.3 (`conj:canonical_basis`, Fomin–Zelevinsky / GLS dual canonical basis conjecture for type (i)):** Proved in full generality by Kang–Kashiwara–Kim–Oh (`arXiv:1412.8106`, *Duke Math. J.* 2018) and for adaptable words by Qin (`arXiv:1501.04085`).
  3. **Conjecture 8.2.4 (`conj:integral_quantum_group`, GLS integral form conjecture):** Proved in `arXiv:1501.04085`, Theorem `thm:isom_integral`.
  4. **Conjecture 8.3.4 (`conj:simple_module`, Hernandez–Leclerc monoidal categorification conjecture for adaptable words / type (ii)):** Proved in `arXiv:1501.04085`, Section 9.
  5. **Conjecture 9.2.2 (`conj:desired_module`):** Proved for type (ii) and adaptable type (i) in `arXiv:1501.04085`, and for all type (i) via Kang–Kashiwara–Kim–Oh (`arXiv:1412.8106`).
  6. **Question 3.3.5 (Section 3.3, line 2301 of `paper.tex`, the sole `Quest` environment in the paper) — STILL OPEN THROUGH DECEMBER 2026:**
     > "The following question arises naturally. While a positive answer would be a strong and useful property, the question remains open."
     > **Question 3.3.5.** If $(\prec_{t_0}, \mathrm D^\dagger(t_0))$ is bounded from below, is it true that $(\prec_t, \mathrm D^\dagger(t))$ is bounded from below for all $t$?

- **Zero prior proof audit (2015–December 2026):** Web and literature search across Qin's subsequent works (`arXiv:1902.09507`, `arXiv:2003.13674`, `arXiv:2108.09279`, `arXiv:2307.08455`, `arXiv:2606.02164`) and cluster-algebra literature confirms that **Question 3.3.5** had not been resolved prior to this work.

---

## 2. Main Mathematical Results (Complete Negative Resolution)

We **disprove Question 3.3.5 decisively**, not only via minimal counterexamples but via **general structural obstruction theorems** and **three complete infinite/connected first-principles counterexample families**, including **Qin's own type (ii) quantum cluster algebras** (the level $N$ Hernandez–Leclerc categories $\mathcal C_N$ for $U_q(\widehat{\mathfrak{sl}}_2)$, which are injective-reachable and possess common triangular bases).

Furthermore, every disproof holds **simultaneously** under both formulations of the dominant degree cone appearing in Section 3.3 of `arXiv:1501.04085`:
- $\mathrm D^\dagger(t) := \mathbb{N}\text{-cone}\{\deg^t(X_i(t')) \mid 1 \le i \le m,\ t' \text{ reachable}\}$ (`DomDegCone`), and
- $\mathrm D^\dagger_\phi(t) := \phi_{t,t_0}(\mathrm D^\dagger(t_0))$ (`DomDegConePhi`, line 2278 of `paper.tex`).

### 2.1 General Structural Theorems (Arbitrary $m \ge n \ge 1$)

1. **Universal Sink-Column Obstruction (`QinQ335.sink_column_unbounded`):**
   For any $m \ge n \ge 1$, any full-rank $m \times n$ integer matrix $\tilde B$, and any $\mathbb{N}$-cone $C \subseteq \mathbb{Z}^m$ containing all standard basis vectors $e_1, \dots, e_m$: if there exists $k \in \{1, \dots, n\}$ such that $b_{ik} \ge 0$ for all $i$, then the $k$-th column $\tilde B e_k$ is nonzero and lies in $\mathbb{N}^m \subseteq C$. Hence $(r+1)\tilde B e_k \in C$ satisfies $(r+1)\tilde B e_k \prec_{\tilde B} 0$ for every $r \in \mathbb{N}$, so $(\prec_{\tilde B}, C)$ is **not bounded from below**.

2. **Universal Source-Column Mutation Obstruction (`QinQ335.source_mutation_unbounded_cone`, `QinQ335.source_mutation_unbounded_phi`):**
   If at seed $t_0$ there exists a mutable vertex $k$ with $b_{ik}(t_0) \le 0$ for all $1 \le i \le m$, i.e., a source in the ice quiver $\tilde Q(t_0)$, and $b_{kk}(t_0) = 0$ with $\mu_k(\tilde B(t_0))$ full rank, then at $t_1 = \mu_k(t_0)$:
   - $(\prec_{t_1}, \mathrm D^\dagger(t_1))$ is **not bounded from below**, AND
   - $(\prec_{t_1}, \phi_{t_1,t_0}(\mathrm D^\dagger(t_0)))$ is **not bounded from below** (since $b_{kk}(t_1) = 0$ implies $\phi_{t_1,t_0}(r \tilde B(t_1) e_k) = r \tilde B(t_1) e_k$).

3. **Dual-Cone Linear Functional Criterion (`QinQ335.linear_functional_bounded_from_below`):**
   For any $m \ge n \ge 1$, $\tilde B$, and $C \subseteq \mathbb{Z}^m$: if there exists $w \in \mathbb{Z}^m$ such that $w \cdot u \ge 0$ for all $u \in C$ and $\sum_{i=1}^m w_i b_{ij} \le -1$ for all $1 \le j \le n$, then $(\prec_{\tilde B}, C)$ **is bounded from below** (with explicit finite enumeration of all $v \in \mathbb{N}^n$ satisfying $\sum_j v_j \le w \cdot \tilde g$).

4. **General Quantization Compatibility (`QinQ335.negPrin_compatible`, `QinQ335.typeII_A1_compatible`):**
   - For every $n \ge 1$ and every skew-symmetrizable $n \times n$ integer matrix $B$ with symmetrizer $D = \mathrm{diag}(d_1, \dots, d_n)$ ($d_j > 0$), the negative-principal-coefficients matrix $\tilde B_0$ with upper block $B$ and lower block $-I_n$ has full rank $n$ and forms a compatible pair with the skew-symmetric block matrix

$$
\tilde B_0 = \begin{pmatrix} B \\ -I_n \end{pmatrix}, \qquad \Lambda_0 = \begin{pmatrix} 0 & D \\ -D & -DB \end{pmatrix}.
$$

   - For every $N \ge 1$, the canonical $(N+1) \times N$ ice quiver matrix $\tilde B^{(N)}$ of Qin's type (ii) level $N$ category $\mathcal C_N$ for $U_q(\widehat{\mathfrak{sl}}_2)$ has full rank $N$, Dynkin type $A_N$ skew-symmetric principal part, explicit compatible quantization matrix $\Lambda^{(N)}$ with entries $+1$ ($i < j$, $i$ even, $j$ odd in 0-indexed coordinates), $-1$ ($j < i$, $i$ odd, $j$ even), $0$ otherwise, and vertex $0$ is a source.

### 2.2 Complete First-Principles Disproof Families (Closed Over All Finite Mutation Sequences)

1. **Infinite Multiplicity Family $c \ge 1$, including Type (ii) $A_1$ Level $N = 1$ at $c = 1$ (`QinQ335.disproof_q335_A1_multiplicity`):**
   For every integer $c \ge 1$, $m = 2$, $n = 1$, with

$$
\tilde B_0 = \begin{pmatrix} 0 \\ -c \end{pmatrix}, \qquad \Lambda_0 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \quad (D = (c)):
$$

   - Full rank, compatible quantum seed pair.
   - Over all finite mutation sequences of arbitrary length, every extended $g$-vector in $t_0$ satisfies $g_1 \ge 0$, so $w = (0, 1)$ proves $(\prec_{t_0}, \mathrm D^\dagger(t_0))$ **is bounded from below**.
   - At $t_1 = \mu_0(t_0)$, **both** $(\prec_{t_1}, \mathrm D^\dagger(t_1))$ and $(\prec_{t_1}, \phi_{t_1,t_0}(\mathrm D^\dagger(t_0)))$ are **not bounded from below**.

2. **Connected Non-Zero Principal Part (Dynkin Type $A_2$), Type (ii) $A_1$ Level $N = 2$ (`QinQ335.disproof_q335_A1_type_ii_N2`):**
   With $m = 3$, $n = 2$, connected quiver $1 \to 2 \to 3$, injective-reachable type (ii) category $\mathcal C_2$ for $U_q(\widehat{\mathfrak{sl}}_2)$, and

$$
\tilde B_0 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \\ 0 & -1 \end{pmatrix}, \qquad \Lambda_0 = \begin{pmatrix} 0 & 1 & 0 \\ -1 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix} \quad (D = I_2):
$$

   - Full rank, compatible quantum seed pair.
   - By exact closure of the 10-seed graph under all 120 transitions (induction over all finite mutation sequences of arbitrary length), every extended $g$-vector in $t_0$ lies in $\{(-1,0,1), (-1,1,0), (0,-1,1), (0,0,1), (0,1,0), (1,0,0)\}$.
   - The linear functional $w = (1, 2, 3)$ satisfies $w \cdot g \ge 1 > 0$ on all generators and $w^T \tilde B_0 = (-2, -2) \le (-1, -1)$, proving $(\prec_{t_0}, \mathrm D^\dagger(t_0))$ **is bounded from below**.
   - At $t_1 = \mu_0(t_0)$, **both** $(\prec_{t_1}, \mathrm D^\dagger(t_1))$ and $(\prec_{t_1}, \phi_{t_1,t_0}(\mathrm D^\dagger(t_0)))$ are **not bounded from below**. (Exact rational Farkas LP further confirms 2 bounded seeds and 8 unbounded seeds among the 10 seeds.)

3. **Infinite Arbitrary-Rank $n$ Family for All $n \ge 1$ (`QinQ335.disproof_q335_rank_n_product`):**
   For every $n \ge 1$, $m = 2n$, with

$$
\tilde B_0 = \begin{pmatrix} 0 \\ -I_n \end{pmatrix}, \qquad \Lambda_0 = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}:
$$

   - Full rank, compatible quantum seed pair.
   - By induction over all finite mutation sequences of arbitrary length on the $2^n$-seed graph, every extended $g$-vector in $t_0$ has all frozen coordinates $\ge 0$, so $w = (0, \dots, 0, 1, \dots, 1)$ proves $(\prec_{t_0}, \mathrm D^\dagger(t_0))$ **is bounded from below**.
   - For **every** mutable direction $k \in \{0, \dots, n-1\}$, at $t_1 = \mu_k(t_0)$, **both** $(\prec_{t_1}, \mathrm D^\dagger(t_1))$ and $(\prec_{t_1}, \phi_{t_1,t_0}(\mathrm D^\dagger(t_0)))$ are **not bounded from below**.

### 2.3 Structural Explanation: Why Type (i) Differs from Type (ii)

Exact rational Phase-I simplex checks across all reachable seeds reveal a clean structural explanation:
- In type (i), $\mathbb C_q[N(w)]$, because $\mathbf{i}$ is a **reduced** word, every mutable vertex $k$ in $\Gamma_{\mathbf i}$ has at least one incoming ordinary arrow $t \to k$ in addition to its outgoing horizontal arrow $k \to k^+$, so no mutable vertex is a source at $t_0$. For $\mathfrak{sl}_3$ ($2/2$ seeds) and $\mathfrak{sl}_4$ ($84/84$ seeds), every seed is bounded from below.
- In type (ii) ($\mathbf{i} = c^{N+1}$, non-reduced) and in acyclic negative-principal-coefficient seeds, the initial ice quiver has a source vertex (or reaches one after mutation, e.g., $A_2$ type (ii) $N = 1$ at $\mu_2 \mu_1 t_0$), causing boundedness from below to fail immediately upon mutating that source.

---

## 3. Standalone Lean 4 Formalization & Independent Verification

- **Lean 4 file:** `QinQ335Disproof.lean` (1,625 lines, pure `Init`-only Lean 4 `v4.36.0`, zero external imports, zero warnings, zero errors).
- **Exact `#print axioms` output:**

```text
'QinQ335.sink_column_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'QinQ335.source_mutation_unbounded_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'QinQ335.source_mutation_unbounded_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
'QinQ335.linear_functional_bounded_from_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'QinQ335.negPrin_compatible' depends on axioms: [propext, Quot.sound]
'QinQ335.typeII_A1_compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
'QinQ335.disproof_q335_A1_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound]
'QinQ335.disproof_q335_A1_type_ii_N2' depends on axioms: [propext, Classical.choice, Quot.sound]
'QinQ335.disproof_q335_rank_n_product' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Independent Python verifier:** `verify_all.py` (stdlib-only, exits 0, passes all compatibility and exact rational Farkas LP checks across all 11 test families).
