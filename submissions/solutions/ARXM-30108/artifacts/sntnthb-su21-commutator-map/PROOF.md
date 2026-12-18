# Resolution of Question 9 from ARXM-30108 (Hofmann & Morris, 2015)

## 1. Problem Statement and Source Audit

- **Problem ID:** `ARXM-30108`
- **Source:** Karl H. Hofmann and Sidney A. Morris, *Pro-Lie Groups: A Survey with Open Problems*, *Axioms* **4**(3) (2015), 294–312 (`arXiv:1506.06852v2`, TeX in `source/Hofmann_Morris_pro-Lie_groups_survey_revised.tex`).
- **Target Question:** **Question 9** (verbatim from `source/Hofmann_Morris_pro-Lie_groups_survey_revised.tex`, lines 1509–1511):

  > **Question 9.** Is every element in an arbitrary real semisimple Lie algebra a bracket?

- **Verdict:** **NO.** There exists an 8-dimensional real simple (hence semisimple) Lie algebra, namely $\mathfrak{su}(2, 1)$, containing an explicit element $Z_0 = \mathrm{diag}(i, i, -2i)$—and indeed an entire nonempty open cone of elements—that cannot be written as a single Lie bracket $[X, Y]$ for any $X, Y \in \mathfrak{su}(2, 1)$.

### Mandatory Exclusions
- **Question 5** (line 864): excluded (already resolved in *Added in Proof*, line 878, by Gabriyelyan and Morris).
- **Questions 7 and 8** (lines 1478, 1489): excluded (claimed by open PR `#2623`). Neither Question 5, Question 7, nor Question 8 was touched.

### Step 0 Prior-Art Audit (2015 – December 2026)
A systematic literature audit through December 2026 across all numbered questions in Hofmann & Morris (2015) established the following status:

1. **Question 6(ii)** (weakly complete universal enveloping algebras): **settled** by Hofmann & Kramer (2020/2022), *On Weakly Complete Universal Enveloping Algebras of Pro-Lie Algebras* / *A Poincaré–Birkhoff–Witt Theorem*. Skipped.
2. **Question 2** (completeness of $G/G_0$): partial progress by Dahmen & Hofmann (2019), "On the Component Factor Group $G/G_0$ of a Pro-Lie Group $G$", *J. Lie Theory* **29**(1), 221–225 (settled when all Lie quotients $G/N$ have finitely many components; general case remains open).
3. **Question 9** (surjectivity of the commutator map for arbitrary real semisimple Lie algebras):
   - **Gordon Brown (1963)** proved surjectivity for complex semisimple Lie algebras and split semisimple Lie algebras over infinite fields.
   - **Karl-Hermann Neeb / Hofmann & Morris (2007)** (and **Linus Kramer (2023)**, *A note on commutators in compact semisimple Lie algebras*) proved surjectivity for all **compact** real semisimple Lie algebras (infinitesimal Gotô theorem).
   - **Dmitri Akhiezer (2015)**, *On the commutator map for real semisimple Lie algebras*, *Moscow Math. J.* **15**(4), 609–613 (`arXiv:1501.02934`), proved surjectivity for all real simple Lie algebras **except** four families: $\mathfrak{su}(p, q)$ ($p$ or $q > 1$), $\mathfrak{so}(p, p+2)$ ($p$ odd or $p = 2$), $\mathfrak{u}^{\ast}(2m+1, \mathbb{H})$ ($m \ge 1$), and $E\mathrm{III}$, leaving those cases open.
   - **Dragomir Ž. Đoković (1986)** proved non-surjectivity of the *group* commutator map in $\mathrm{SU}(p, q)$ ($p > q \ge 1$), not the Lie algebra bracket map.
   - No prior proof or counterexample for the Lie algebra commutator map in $\mathfrak{su}(2, 1)$ (or any of Akhiezer's four remaining families) appears in the literature through December 2026.

---

## 2. Complete Mathematical Proof

Let $J = \mathrm{diag}(1, 1, -1) \in M_3(\mathbb{C})$, and define the 8-dimensional real Lie algebra

$$
\mathfrak{su}(2, 1) = \{ X \in M_3(\mathbb{C}) \mid X^* J + J X = 0 \text{ and } \mathrm{tr}(X) = 0 \}
$$

with Lie bracket $[X, Y] = XY - YX$. Every $X \in \mathfrak{su}(2, 1)$ has the unique 8-real-parameter form

$$
X = \begin{pmatrix}
i a & b + i c & u_1 + i u_2 \\
-b + i c & i d & v_1 + i v_2 \\
u_1 - i u_2 & v_1 - i v_2 & -i(a + d)
\end{pmatrix}, \qquad a, b, c, d, u_1, u_2, v_1, v_2 \in \mathbb{R}.
$$

### Proposition 1: Semisimplicity of $\mathfrak{su}(2, 1)$
In the standard 8-element real basis $\{e_1, \dots, e_8\}$ corresponding to $(a, b, c, d, u_1, u_2, v_1, v_2)$, the Killing form $K(X, Y) = \mathrm{tr}(\mathrm{ad}_X \circ \mathrm{ad}_Y)$ satisfies

$$
K(X, Y) = 6\,\mathrm{tr}(X Y) \in \mathbb{R} \quad \text{for all } X, Y \in \mathfrak{su}(2, 1).
$$

In particular, its Gram matrix has determinant $\det(K) = 108 \cdot (-12)^2 \cdot 12^4 = 322{,}486{,}272 \neq 0$, so $K$ is nondegenerate and $\mathfrak{su}(2, 1)$ is a real semisimple (in fact simple) Lie algebra.

### Theorem 2: Open-Cone Obstruction in $\mathfrak{su}(2, 1)$
Let $Z \in \mathfrak{su}(2, 1)$ be any element such that the Hermitian matrix $H_Z = -i J Z$ is strictly positive definite (i.e., $w^* (-i J Z) w > 0$ for all $w \in \mathbb{C}^3 \setminus \{0\}$). Then there do not exist $X, Y \in \mathfrak{su}(2, 1)$ such that $[X, Y] = Z$.

#### Proof
Suppose for contradiction that $X, Y \in \mathfrak{su}(2, 1)$ satisfy $XY - YX = Z$.

1. **Real eigenvalue of $A = i X$.** Set $A = i X \in M_3(\mathbb{C})$. Since $X^* J + J X = 0$, we have $A^* J = -i X^* J = i J X = J A$. Expanding $p(s) = \det(s I_3 - A)$ in the real coordinates $(a, b, c, d, u_1, u_2, v_1, v_2)$ of $X$ gives a monic real cubic polynomial

   $$
   \det(s I_3 - i X) = s^3 + p_1 s + p_0 \in \mathbb{R}[s],
   $$

   where
   $$
   p_1 = -(a^2 + ad + d^2) - (b^2 + c^2) + (u_1^2 + u_2^2 + v_1^2 + v_2^2),
   $$
   $$
   p_0 = -ad(a+d) + (a+d)(b^2+c^2) + d(u_1^2+u_2^2) + a(v_1^2+v_2^2) + 2\bigl(b(u_2 v_1 - u_1 v_2) - c(u_1 v_1 + u_2 v_2)\bigr).
   $$

   By the Intermediate Value Theorem for monic real cubics, there exists $s \in \mathbb{R}$ with $\det(s I_3 - A) = 0$.

2. **Nonzero eigenvector.** Since $\det(s I_3 - A) = 0$, there exists $w \in \mathbb{C}^3 \setminus \{0\}$ such that $A w = s w$, hence $X w = -i s w$.

3. **Rank-1 centralizer witness.** Let $c = w^* J w = |w_1|^2 + |w_2|^2 - |w_3|^2 \in \mathbb{R}$, and define

   $$
   W = i c I_3 - 3 i\, w w^* J \in M_3(\mathbb{C}).
   $$

   Then:
   - $W^* J + J W = (-i c J + 3 i J w w^* J) + (i c J - 3 i J w w^* J) = 0$.
   - $\mathrm{tr}(W) = 3 i c - 3 i (w^* J w) = 0$, so $W \in \mathfrak{su}(2, 1)$.
   - Using $J X = -X^* J$ and $X w = -i s w$ ($s \in \mathbb{R}$):

     $$
     X (w w^* J) - (w w^* J) X = (X w) w^* J + w (X w)^* J = (-i s + i s)\, w w^* J = 0,
     $$

     so $[X, W] = 0$.

4. **Trace contradiction.** Since $[X, W] = 0$ and $\mathrm{tr}(A B) = \mathrm{tr}(B A)$,

   $$
   \mathrm{tr}(Z W) = \mathrm{tr}((XY - YX) W) = \mathrm{tr}(Y(WX - XW)) = 0.
   $$

   On the other hand, since $\mathrm{tr}(Z) = 0$,

   $$
   \mathrm{tr}(Z W) = i c\,\mathrm{tr}(Z) - 3 i\,\mathrm{tr}(Z w w^* J) = 3\, w^* (-i J Z) w > 0,
   $$

   a contradiction. $\square$

### Corollary 3 (Negative Resolution of Question 9)
Take $Z_0 = \mathrm{diag}(i, i, -2i) \in \mathfrak{su}(2, 1)$. Then $-i J Z_0 = \mathrm{diag}(1, 1, 2)$, so for every $w = (w_1, w_2, w_3)^T \in \mathbb{C}^3 \setminus \{0\}$,

$$
w^* (-i J Z_0) w = |w_1|^2 + |w_2|^2 + 2|w_3|^2 > 0.
$$

By Theorem 2, $Z_0$ is **not** a single Lie bracket $[X, Y]$ in $\mathfrak{su}(2, 1)$. (In contrast, $Z_0 = [e_6, \frac{1}{2} e_5] + [e_8, \frac{1}{2} e_7]$ is a sum of two brackets, consistent with the general upper bound of two brackets for real semisimple Lie algebras noted in Hofmann & Morris 2015, lines 1502–1504.)

*Remark:* The same five-line argument extends immediately to $\mathfrak{su}(p, q)$ for all $p, q \ge 1$ with $p + q$ odd (using $Z = i\,\mathrm{diag}(q, \dots, q, -p, \dots, -p)$ and $W = i c I_{p+q} - (p+q)i\, w w^* J$), and via signature counting to all $p \neq q$ with $p, q \ge 1$.

---

## 3. Lean 4 Formalization and Verification Summary

- **Lean file:** `ProLieQ9.lean` (standalone pure Lean `4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero incomplete proofs).
- **Axiomatic foundation of $\mathbb{R}$:** Parameterized over any `CompleteOrderedField R` (a Dedekind-complete ordered field, which is categorically unique up to unique isomorphism as $\mathbb{R}$). The Intermediate Value Theorem for monic real cubics (`cubic_has_root`) is proved directly from Dedekind completeness.
- **Exported Theorems & Axiom Audit:**
  - `ProLieQ9.cubic_has_root`: `[propext, Classical.choice, Quot.sound]`
  - `ProLieQ9.det_zero_exists_nonzero_kernel`: `[propext, Classical.choice, Quot.sound]`
  - `ProLieQ9.su21_comm`: `[propext, Classical.choice, Quot.sound]`
  - `ProLieQ9.mComm_jacobi`: `[propext, Classical.choice, Quot.sound]`
  - `ProLieQ9.killingForm_eq_six_tr`: `[propext, Classical.choice, Quot.sound]`
  - `ProLieQ9.killingForm_nondegenerate`: `[propext, Classical.choice, Quot.sound]`
  - `ProLieQ9.su21_posDef_not_bracket`: `[propext, Classical.choice, Quot.sound]`
  - `ProLieQ9.su21_Z0_not_bracket`: `[propext, Classical.choice, Quot.sound]`
- **Independent Verification Script:** `verify_all.py` (portable stdlib-only Python 3) audits hygiene, compiles `ProLieQ9.lean` with Lean `4.36.0` (exit 0, zero warnings), checks all `#print axioms` outputs, and independently verifies the Killing form matrix, the 2-bracket decomposition of $Z_0$, and the centralizer witness $W$ across 100 random elements of $\mathfrak{su}(2, 1)$.
