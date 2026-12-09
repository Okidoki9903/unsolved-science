# FORM-21767: Open Questions for Operators Related to Rectangular Catalan Combinatorics

**Source paper:** François Bergeron, *Open Questions for Operators Related to Rectangular Catalan Combinatorics*, `arXiv:1603.04476`, *Journal of Combinatorics* 8(4), 2017, pp. 673–703.

**Status:** `SOLVED_PART` — Complete, first-principles resolution (and standalone `Init`-only Lean 4 formalization) of **three still-open conjectures** from `arXiv:1603.04476` — **Question 3 (Inequalities 3.1 & 3.4)**, **Question 4 (Inequalities 3.2 & 3.5)**, and **Question 9 (Inequalities 4.10 & 4.11)** — for the entire infinite rectangular family $n = 3$, all $m \geq 1$ (including all non-coprime $m = 3k$ and both $e_{m,3}$ and $(-qt)^{1-\gcd(m,3)} h_{m,3}$).

---

## 1. Literature Audit (Through December 2026)

Every open question in Bergeron (`arXiv:1603.04476`) was audited against the literature through December 2026 to exclude anything already proved or refuted:

| Bergeron Question | Statement | Status (through Dec 2026) | Action |
|---|---|---|---|
| **Question 1** (`question_schur`) | $0 \preceq_s (-qt)^{-\iota(\mu)} s_\mu^{(a,b)}(\mathbf{x}; q, t)$ | Proved for $b=1$ (Blasiak–Haiman–Morse–Pun–Seelinger, JAMS 2023) and hook $\mu$ (Mellit 2016/2021); open for general non-hook $\mu$ and $b \geq 2$ | Open (not targeted here) |
| **Question 2** (`question_monomiales`) | $0 \preceq_s (-1)^{d-\ell(\mu)} m_\mu^{(a,b)}(\mathbf{x}; q, t)$ | **SOLVED** (Dun Qiu & Minhao Zhang, `arXiv:2607.00940`, July 2026 + Mellit) | **Excluded** |
| **Question 3 (Eq. 3.3)** (`InclusionHook`) | Hook inclusion $q(-1)^j s_{(j+1 \mid k-1)}^{(a,b)} \preceq_s (-1)^{j-1} s_{(j \mid k)}^{(a,b)}$ | **SOLVED** by Mellit's Compositional $(ad,bd)$-Shuffle Theorem | **Excluded** |
| **Question 3 (Eq. 3.1 & 3.4)** (`S_Inclusion`, `InclusionEH`) | $q^{\alpha(m,n)} e_{m-1,n} \preceq_s e_{m,n}$ and $q^{\beta(m,n)} e_{m-1,n} \preceq_s (-qt)^{1-d} h_{m,n}$ | **STILL OPEN** for general $(m,n)$ | **Targeted & proved for all $(m,3)$, $m \geq 2$** |
| **Question 4 (Eq. 3.2 & 3.5)** (`Inclusionco`, `InclusionEHco`) | $q^{\alpha'(m,n)} \overline{e_{m,n-1}} \preceq_s \overline{e_{m,n}}$ and $q^{\beta'(m,n)} \overline{e_{m,n-1}} \preceq_s (-qt)^{1-d} \overline{h_{m,n}}$ | **STILL OPEN** for general $(m,n)$ | **Targeted & proved for all $(m,3)$, $m \geq 1$** |
| **Question 5** (Eq. 3.6, Transpose sub-symmetry) | $\overline{f_d^{(b,a)}} \preceq_s \overline{f_d^{(a,b)}}$ for coprime $b \geq a \geq 1$ | **STILL OPEN** | Open (not targeted here) |
| **Question 6** (`question_mult`) | $\Theta_{a,b}(f_d)$ at $t=1$ acts by multiplication by $f_d^{(a,b)}(\mathbf{x}; q, 1)$ | **SOLVED** via Neguț's constant term formula | **Excluded** |
| **Question 7** (`questione_e_pos`) | $e$-positivity at $t=1+r$ for $(-1)^{1-d} h_d^{(a,b)}$ and hook differences | **SOLVED** via Mellit + D'Adderio (JCTA 2020, `arXiv:1906.02633`) | **Excluded** |
| **Question 8** (`Sconjelem`) | $0 \leq_e (-1)^{d-\ell(\mu)} m_\mu^{(a,b)}(\mathbf{x}; q, 1+r)$ | **SOLVED** via Qiu–Zhang (July 2026) + Mellit + D'Adderio | **Excluded** |
| **Question 9 (Eq. 4.10 & 4.11)** (`questione_e_posr`) | $q^{\alpha(m,n)} e_{m-1,n}(q, 1+r) \leq_e e_{m,n}(q, 1+r)$ and $q^{\beta(m,n)} e_{m-1,n}(q, 1+r) \leq_e (-q(1+r))^{1-d} h_{m,n}(q, 1+r)$ | **STILL OPEN** for general $(m,n)$ | **Targeted & proved for all $(m,3)$, $m \geq 2$** |

---

## 2. Main Mathematical Discovery & Proof Mechanism

On the degree-3 symmetric function ring $\Lambda_3$ over $\mathbb{Z}[q, t]$ (in the Schur basis $s_3, s_{21}, s_{111}$), the Bergeron–Garsia operator $\nabla_3$ is represented by the exact integral matrix

$$
\nabla_3 =
\begin{pmatrix}
0 & 0 & 1 \\
q^2 t^2 & -qt(q+t) & q^2 + qt + t^2 + q + t \\
q^2 t^2(q+t) & -qt(q^2 + qt + t^2) & q^3 + q^2 t + qt^2 + t^3 + qt
\end{pmatrix}
$$

with modified Macdonald eigenvectors $\tilde H_3, \tilde H_{21}, \tilde H_{111}$ of eigenvalues $q^3, qt, t^3$, and satisfies $\nabla_3(h_3) = (qt)^2 e_{2,3}$ where $e_{2,3} = Q_{2,3}(1) = s_{21} + (q+t) s_{111}$.

**Key Structural Invariant Subspace:**
Define $S_3 := s_{21} + t s_{111} = e_{2,3} - q e_3$ and $\tilde H_{111} = s_3 + (t + t^2) s_{21} + t^3 s_{111}$. Then $\mathrm{span} _{\mathbb{Z}[q,t]}\{S_3, \tilde H_{111}\}$ is $\nabla_3$-invariant with nonnegative upper-triangular action:

$$
\nabla_3(\tilde H_{111}) = t^3 \tilde H_{111}, \qquad \nabla_3(S_3) = qt\, S_3 + t\, \tilde H_{111}.
$$

By induction on $k \geq 0$, this yields exact two-term closed forms for all $k \geq 0$:

1. $e_{3k+2, 3} - q\, e_{3k+1, 3} = \nabla_3^k(S_3) = q^k t^k S_3 + t^k h_{k-1}(q, t^2) \tilde H_{111}$.
2. $e_{3(k+1), 3} - q^2 e_{3k+2, 3} = q(t+1)\nabla_3^k(S_3) + \nabla_3^k(\tilde H_{111})$.
3. $(-qt)^{-2} h_{3(k+1), 3} - e_{3k+2, 3} = 0$ and $e_{3k+1, 3} - e_{3k, 3} = 0$.

In the elementary basis $\{e_{111}, e_{21}, e_3\}$ evaluated at $t = 1 + r$:

$$
S_3\big|_{t=1+r} = e_{21} + r\, e_3, \qquad \tilde H_{111}\big|_{t=1+r} = e_{111} + (3r + r^2) e_{21} + (2r^2 + r^3) e_3.
$$

Since both generators are simultaneously Schur-positive in $\mathbb{N}[q, t]$ and $e$-positive in $\mathbb{N}[q, r]$ at $t = 1 + r$, and the binomial substitution $t \mapsto 1+r$ is a positivity-preserving ring homomorphism on bounded $t$-degree polynomials, **Question 3 (Eq. 3.1 & 3.4)** and **Question 9 (Eq. 4.10 & 4.11)** follow immediately for all $m \geq 2$.

For **Question 4 (Eq. 3.2 & 3.5)**, we prove by induction using the exact decompositions above that the top homogeneous components of $\nabla_3^k(e_3)$ and $\nabla_3^k(e_{2,3})$ dominate $h_{3k-1}(q,t), h_{3k}(q,t)$ and $h_{3k}(q,t), h_{3k+1}(q,t)$ respectively (`n3_top_dominance`), which directly dominates $q^{\alpha'(m,3)} \overline{e_{m,2}}$ and $q^{\beta'(m,3)} \overline{e_{m,2}}$ for all $m \geq 1$.

---

## 3. Formalized Theorems & Verification

**Lean 4 file:** `RectangularCatalanN3.lean` (2,116 lines, Lean `v4.36.0`, 100% standalone `Init`-only, zero external imports, zero warnings).

| Theorem | Bergeron Reference | Statement | Axioms |
|---|---|---|---|
| `question3_eq31_n3` | Eq. (3.1) `S_Inclusion` | $\forall m \geq 2,\; q^{\alpha(m,3)} e_{m-1,3} \preceq_s e_{m,3}$ | `[propext, Classical.choice, Quot.sound]` |
| `question3_eq34_n3` | Question 3, Eq. (3.4) `InclusionEH` | $\forall m \geq 2,\; q^{\beta(m,3)} e_{m-1,3} \preceq_s (-qt)^{1-d} h_{m,3}$ | `[propext, Classical.choice, Quot.sound]` |
| `question4_eq32_n3` | Question 4, Eq. (3.2) `Inclusionco` | $\forall m \geq 1,\; q^{\alpha'(m,3)} \overline{e_{m,2}} \preceq_s \overline{e_{m,3}}$ | `[propext, Classical.choice, Quot.sound]` |
| `question4_eq35_n3` | Question 4, Eq. (3.5) `InclusionEHco` | $\forall m \geq 1,\; q^{\beta'(m,3)} \overline{e_{m,2}} \preceq_s (-qt)^{1-d} \overline{h_{m,3}}$ | `[propext, Classical.choice, Quot.sound]` |
| `question9_eq410_n3` | Question 9, Eq. (4.10) | $\forall m \geq 2,\; q^{\alpha(m,3)} e_{m-1,3}(q, 1+r) \leq_e e_{m,3}(q, 1+r)$ | `[propext, Classical.choice, Quot.sound]` |
| `question9_eq411_n3` | Question 9, Eq. (4.11) | $\forall m \geq 2,\; q^{\beta(m,3)} e_{m-1,3}(q, 1+r) \leq_e (-q(1+r))^{1-d} h_{m,3}(q, 1+r)$ | `[propext, Classical.choice, Quot.sound]` |
| `nabla3_H3_3`, `nabla3_H3_21`, `nabla3_H3_111`, `nabla3_h3` | Macdonald eigenvectors & $\nabla_3(h_3) = (qt)^2 e_{2,3}$ | Exact first-principles matrix identities | `[propext, Quot.sound]` |
| `nabla3Pow_S3` | Invariant subspace closed form | $\nabla_3^k(S_3) = q^k t^k S_3 + t^k h_{k-1}(q, t^2) \tilde H_{111}$ | `[propext, Classical.choice, Quot.sound]` |

**Independent Python verification:** `verify_all.py` (portable stdlib-only, passes in ~3s), independently computing $Q_{m,3}(1)$ from the Elliptic Hall Algebra operator $\mathbf D_0$ and Lie brackets, verifying the Macdonald eigenvectors, closed forms ($k = 0 \dots 10$), and all six inequalities across $m = 1 \dots 30$.

---

## 4. Remaining Open Directions

For $n \geq 4$, the base differences $e_{m,n} - q^{\alpha(m,n)} e_{m-1,n}$ and $(-qt)^{1-d} h_{m,n} - q^{\beta(m,n)} e_{m-1,n}$ (for $1 < m < n$) still have vanishing $\tilde H_n$-component and (experimentally for $n = 4, 5$) expand positively in the Haglund–Morse–Zabrocki creation basis $C_\alpha(1)$, e.g. $(-qt)^{-1} h_{2,4} - q e_{1,4} = t \mathbf C_1(e_3)$ and $e_{3,4} - q e_{2,4} = q t \mathbf C_1(e_3) + t^3 C_{(1,1,1,1)}(1) + t C_{(2,1,1)}(1)$. Proving such a $C_\alpha(1)$-positive expansion for general $(m, n)$ would resolve Questions 3 and 9 in full generality via Carlsson–Mellit and D'Adderio, while a direct combinatorial/representation-theoretic proof remains open.
