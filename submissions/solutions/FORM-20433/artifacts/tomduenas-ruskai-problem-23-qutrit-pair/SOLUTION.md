# Independent Audit & Formal Verification: FORM-20433 (Ruskai 2007, Problem 23)

## 1. Executive Summary & Problem Assessment

We performed an independent mathematical derivation, analytical impossibility proof, Lean 4 formalization, reproducible Python verification, and primary-source literature audit of the proposed qutrit Stinespring isometry $V : \mathbb{C}^3 \to \mathbb{C}^3 \otimes \mathbb{C}^3$ with $a = 3/4$ and $b = 1/3$:
\[
V|0\rangle = |00\rangle, \qquad
V|1\rangle = \frac{1}{2}|10\rangle + \frac{\sqrt{3}}{2}|01\rangle, \qquad
V|2\rangle = \sqrt{\frac{2}{3}}|20\rangle + \frac{1}{\sqrt{3}}|02\rangle.
\]

**Verdict:**
1. **Construction validity:** The construction is **mathematically valid** in every respect: $V$ is an isometry, $\mathcal{M}(\rho) = \operatorname{Tr}_B(V\rho V^\dagger)$ and $\mathcal{N}(\rho) = \operatorname{Tr}_A(V\rho V^\dagger)$ are distinct CPTP qutrit channels, $\mathcal{M}^C = \mathcal{N}$ and $\mathcal{N}^C = \mathcal{M}$, both have Choi rank **exactly 3**, and **neither channel is individually degradable** (in fact, no positive linear map—even dropping complete positivity and trace preservation—can degrade $\mathcal{M}$ to $\mathcal{N}$ or $\mathcal{N}$ to $\mathcal{M}$).
2. **Original Problem 23 vs. stronger variant:**
   - **Original Problem 23 (Ruskai 2007, `arXiv:0708.1902`, pp. 16–17, eq. (32)):** Asks for channels $\mathcal{M}, \mathcal{N}$ and CPTP maps $\mathcal{X}, \mathcal{Y}$ such that $\mathcal{X} \circ \mathcal{M} = \mathcal{N}^C$ and $\mathcal{Y} \circ \mathcal{N} = \mathcal{M}^C$, specifically noting: *"It would be particularly interesting to find pairs in which both have Choi-rank $d$, but are not individually degradable."* Neither Ruskai (2007) nor Cubitt–Ruskai–Smith (2008, `arXiv:0802.1360`, p. 11, eqs. (24)–(25)) excludes complementary pairs ($\mathcal{N} = \mathcal{M}^C$) or $\mathcal{X} = \mathcal{Y} = \mathcal{I}$. Therefore, this construction **strictly solves Ruskai's original Problem 23** (and CRS's co-degradability condition $\Phi = \mathcal{M} \oplus \mathcal{N}$ degradable while neither summand is degradable).
   - **Stronger non-complementary variant:** If one imposes an *additional* requirement not present in Ruskai (2007) or CRS (2008)—such as requiring $\mathcal{N} \not\simeq \mathcal{M}^C$ or $\mathcal{X}, \mathcal{Y} \ne \mathcal{I}$—then this complementary pair does **not** solve that stronger variant.

---

## 2. Complete Mathematical Proof (Tasks 1–6)

### Task 1: Channel and Kraus Representations
Using the computational basis $\{|0\rangle, |1\rangle, |2\rangle\}$ of $\mathbb{C}^3$:
- $\mathcal{M}(\rho) = \operatorname{Tr}_B(V\rho V^\dagger) = \sum_{j=0}^2 M_j \rho M_j^\dagger$ where $(M_j)_{ik} = \langle i, j | V | k \rangle$:
  \[
  M_0 = \operatorname{diag}\!\left(1, \frac{1}{2}, \sqrt{\frac{2}{3}}\right), \qquad
  M_1 = \frac{\sqrt{3}}{2}|0\rangle\langle 1|, \qquad
  M_2 = \frac{1}{\sqrt{3}}|0\rangle\langle 2|.
  \]
- $\mathcal{N}(\rho) = \operatorname{Tr}_A(V\rho V^\dagger) = \sum_{i=0}^2 N_i \rho N_i^\dagger$ where $(N_i)_{jk} = \langle i, j | V | k \rangle$:
  \[
  N_0 = \operatorname{diag}\!\left(1, \frac{\sqrt{3}}{2}, \frac{1}{\sqrt{3}}\right), \qquad
  N_1 = \frac{1}{2}|0\rangle\langle 1|, \qquad
  N_2 = \sqrt{\frac{2}{3}}|0\rangle\langle 2|.
  \]

### Task 2: Complete Positivity and Trace Preservation (CPTP)
Both $\mathcal{M}$ and $\mathcal{N}$ are in Kraus form, hence completely positive for all ancilla dimensions $k \in \mathbb{N}$ (`kraus_CP`). Completeness holds exactly:
\[
\sum_{j=0}^2 M_j^\dagger M_j = \operatorname{diag}\!\left(1,\, \frac{1}{4} + \frac{3}{4},\, \frac{2}{3} + \frac{1}{3}\right) = I_3, \qquad
\sum_{i=0}^2 N_i^\dagger N_i = \operatorname{diag}\!\left(1,\, \frac{3}{4} + \frac{1}{4},\, \frac{1}{3} + \frac{2}{3}\right) = I_3,
\]
so both maps are trace-preserving (`M_TP`, `N_TP`), equivalently $V^\dagger V = I_3$ (`V_isometry`).

### Task 3: Complementary-Channel Identities & Mutual Degradability
For any Kraus representation $\{K_r\}$, the complementary channel is $\mathcal{K}^C(\rho)_{rs} = \operatorname{Tr}(K_r \rho K_s^\dagger)$. Since $(M_j)_{ik} = (N_i)_{jk} = \langle i,j | V | k \rangle$:
\[
\mathcal{M}^C(\rho)_{rs} = \sum_{a,b,c} (M_r)_{ab}\,\rho_{bc}\,\overline{(M_s)_{ac}} = \sum_{a,b,c} (N_a)_{rb}\,\rho_{bc}\,\overline{(N_a)_{sc}} = \mathcal{N}(\rho)_{rs},
\]
and symmetrically $\mathcal{N}^C(\rho) = \mathcal{M}(\rho)$. With $\mathcal{X} = \mathcal{Y} = \mathcal{I}$ (the identity CPTP channel),
\[
\mathcal{X} \circ \mathcal{M} = \mathcal{M} = \mathcal{N}^C, \qquad \mathcal{Y} \circ \mathcal{N} = \mathcal{N} = \mathcal{M}^C.
\]

### Task 4: Exact Choi Rank 3
Let $m_j = \operatorname{vec}(M_j) \in \mathbb{C}^9$ and $n_i = \operatorname{vec}(N_i) \in \mathbb{C}^9$. Their supports on the $3\times 3$ matrix entries are pairwise disjoint, so $\langle m_j, m_{j'} \rangle = 0$ for $j \ne j'$ and $\langle n_i, n_{i'} \rangle = 0$ for $i \ne i'$. Their squared norms are:
\[
\|m_0\|^2 = 1 + \frac{1}{4} + \frac{2}{3} = \frac{23}{12}, \quad \|m_1\|^2 = \frac{3}{4}, \quad \|m_2\|^2 = \frac{1}{3},
\]
\[
\|n_0\|^2 = 1 + \frac{3}{4} + \frac{1}{3} = \frac{25}{12}, \quad \|n_1\|^2 = \frac{1}{4}, \quad \|n_2\|^2 = \frac{2}{3}.
\]
Because all three vectors in each set are nonzero and pairwise orthogonal, applying `ortho3_linear_independent` establishes linear independence of $\{m_0, m_1, m_2\}$ (`choiVecM_linear_independent`) and $\{n_0, n_1, n_2\}$ (`choiVecN_linear_independent`). Furthermore, identifying the canonical Choi–Jamiołkowski matrix $C_{\Phi} = (\Phi \otimes \mathcal{I})(\sum_{r,s} |r\rangle\langle s| \otimes |r\rangle\langle s|)$ (`choiMatrix`) with $\sum_{t=0}^2 |\operatorname{vec}(K_t)\rangle\langle \operatorname{vec}(K_t)|$ (`choiFromKraus_M_eq_choiMatrix`, `choiFromKraus_N_eq_choiMatrix`), we prove both lower bound (rank $\ge 3$: $m_0, m_1, m_2$ and $n_0, n_1, n_2$ are 3 linearly independent eigenvectors in the column spaces of $C_{\mathcal{M}}$ and $C_{\mathcal{N}}$ with nonzero spectra $\{23/12, 3/4, 1/3\}$ and $\{25/12, 1/4, 2/3\}$, respectively) and upper bound (rank $\le 3$: any 4 vectors in a 3-vector span are linearly dependent, `span3_no_four_linIndep`), establishing `HasExactRank3` (`choiM_rank_eq_three`, `choiN_rank_eq_three`).

### Task 5: Distinctness
Evaluating on $E_{11} = |1\rangle\langle 1|$ gives:
\[
\mathcal{M}(E_{11}) = \frac{3}{4}E_{00} + \frac{1}{4}E_{11}, \qquad
\mathcal{N}(E_{11}) = \frac{1}{4}E_{00} + \frac{3}{4}E_{11},
\]
so $\mathcal{M}(E_{11})_{11} = 1/4 \ne 3/4 = \mathcal{N}(E_{11})_{11}$, hence $\mathcal{M} \ne \mathcal{N}$. (Moreover, the distinct Choi spectra $\{23/12, 3/4, 1/3\} \ne \{25/12, 1/4, 2/3\}$ prove $\mathcal{M}$ and $\mathcal{N}$ are not unitarily equivalent.)

### Task 6: Analytical Impossibility of Individual Degradability
Because $\mathcal{M}^C = \mathcal{N}$ and $\mathcal{N}^C = \mathcal{M}$, degradability of $\mathcal{M}$ means existence of a CPTP map $\mathcal{D}$ with $\mathcal{D} \circ \mathcal{M} = \mathcal{N}$, and degradability of $\mathcal{N}$ means existence of a CPTP map $\mathcal{D}'$ with $\mathcal{D}' \circ \mathcal{N} = \mathcal{M}$. We prove the **stronger** statement that no *positive linear map* (even without CP or TP) satisfies either equation:

1. **$\mathcal{M}$ is not degradable:** Suppose $\mathcal{D} : M_3(\mathbb{C}) \to M_3(\mathbb{C})$ is positive linear with $\mathcal{D} \circ \mathcal{M} = \mathcal{N}$.
   - On $E_{00} \succeq 0$: $\mathcal{M}(E_{00}) = E_{00}$ and $\mathcal{N}(E_{00}) = E_{00}$, so $\mathcal{D}(E_{00}) = E_{00}$.
   - On $E_{11} \succeq 0$: by linearity,
     \[
     \frac{3}{4}\mathcal{D}(E_{00}) + \frac{1}{4}\mathcal{D}(E_{11}) = \mathcal{D}(\mathcal{M}(E_{11})) = \mathcal{N}(E_{11}) = \frac{1}{4}E_{00} + \frac{3}{4}E_{11}.
     \]
     Substituting $\mathcal{D}(E_{00}) = E_{00}$ gives $\frac{1}{4}\mathcal{D}(E_{11}) = -\frac{1}{2}E_{00} + \frac{3}{4}E_{11}$, so
     \[
     \mathcal{D}(E_{11}) = 3 E_{11} - 2 E_{00}, \qquad \text{with } \mathcal{D}(E_{11})_{0,0} = -2 < 0.
     \]
     This contradicts $\mathcal{D}(E_{11}) \succeq 0$.

2. **$\mathcal{N}$ is not degradable:** Suppose $\mathcal{D}' : M_3(\mathbb{C}) \to M_3(\mathbb{C})$ is positive linear with $\mathcal{D}' \circ \mathcal{N} = \mathcal{M}$.
   - On $E_{00} \succeq 0$: $\mathcal{D}'(E_{00}) = E_{00}$.
   - On $E_{22} \succeq 0$: by linearity,
     \[
     \frac{2}{3}\mathcal{D}'(E_{00}) + \frac{1}{3}\mathcal{D}'(E_{22}) = \mathcal{D}'(\mathcal{N}(E_{22})) = \mathcal{M}(E_{22}) = \frac{1}{3}E_{00} + \frac{2}{3}E_{22}.
     \]
     Substituting $\mathcal{D}'(E_{00}) = E_{00}$ gives $\frac{1}{3}\mathcal{D}'(E_{22}) = -\frac{1}{3}E_{00} + \frac{2}{3}E_{22}$, so
     \[
     \mathcal{D}'(E_{22}) = 2 E_{22} - E_{00}, \qquad \text{with } \mathcal{D}'(E_{22})_{0,0} = -1 < 0.
     \]
     This contradicts $\mathcal{D}'(E_{22}) \succeq 0$.

---

## 3. Lean 4 Formalization, Ordered-Field Model & Reproducible Verification (Task 7)

- **Lean 4 source file:** `FORM20433_Problem23.lean` (pure Lean 4.36.0 core `Init` with `Init.Data.Rat.Lemmas`, no Mathlib, no `sorry`; all existing theorems and proof bodies in Parts 1–7 are preserved intact without changing their mathematical content).
- **Abstract ordered-field assumption & explicit real-subfield instantiation:**
  - *Abstract layer (Parts 1–8):* All channel constructions, CPTP proofs, complementary identities, exact Choi rank 3 proofs, distinctness, and non-degradability impossibility proofs are formalized parametrically over any ordered field `[OrdField R]` containing elements `(p : Sqrt23 R)` satisfying `p.r2 * p.r2 = ofN 2` and `p.r3 * p.r3 = ofN 3` (avoiding reliance on Mathlib's Cauchy/Dedekind `Real`).
  - *Explicit concrete subfield instantiation (Part 9):* Using `ratOrdField : OrdField Rat` and an iterated quadratic extension `QuadExt` (`quadOrdField`), we explicitly construct `QSqrt2 ≅ ℚ(√2)` (`instOrdFieldQSqrt2`) and `QSqrt2Sqrt3 ≅ ℚ(√2, √3) ⊂ ℝ` (`instOrdFieldQSqrt2Sqrt3`), prove irrationality / non-squareness (`rat_no_sqrt2`, `rat_no_sqrt3`, `rat_no_sqrt6`, `qsqrt2_no_sqrt3`), prove positivity `qSqrt2_pos : 0 < qSqrt2` and `qSqrt3_pos : 0 < qSqrt3`, exhibit `qSqrt23 : Sqrt23 QSqrt2Sqrt3`, and prove the hypothesis-free concrete theorem `concrete_real_subfield_solution` discharging `[OrdField R]` and `Sqrt23 R` non-vacuously inside $\mathbb{Q}(\sqrt{2}, \sqrt{3}) \subset \mathbb{R}$.
- **Key formalized theorems:**
  - `M_CP`, `N_CP` (complete positivity for all ancilla dimensions $k$), `M_TP`, `N_TP` (trace preservation), `V_isometry` ($V^\dagger V = I_3$).
  - `channelM_eq_partialTraceB`, `channelN_eq_partialTraceA`.
  - `comp_M_eq_N`, `comp_N_eq_M`, `mutual_degradable`.
  - `choiVecM_orthogonal`, `choiVecN_orthogonal`, `choiVecM_normSq_0..2`, `choiVecN_normSq_0..2`, `choiVecM_nonzero`, `choiVecN_nonzero`, `choiVecM_linear_independent`, `choiVecN_linear_independent`.
  - `choiMatrix`, `choiFromKraus_eq_choiMatrix`, `choiFromKraus_M_eq_choiMatrix`, `choiFromKraus_N_eq_choiMatrix`, `HasExactRank3`, `choiFromKraus_rank_eq_three`, `choiM_eigenvectors`, `choiN_eigenvectors`, `choiM_rank_eq_three`, `choiN_rank_eq_three`.
  - `channels_distinct`.
  - `M_not_degradable`, `N_not_degradable` (analytical impossibility for arbitrary positive linear maps).
  - `concrete_real_subfield_solution` (unconditional instantiation of the entire theorem suite over `QSqrt2Sqrt3 ≅ ℚ(√2, √3) ⊂ ℝ`).
- **Lean verification result:**
  `python tools/lean_check.py --require-compile submissions/solutions/FORM-20433/artifacts/tomduenas-ruskai-problem-23-qutrit-pair/FORM20433_Problem23.lean`
  Output: `[PASS] ... axiom audit passed on 578 declarations: only propext, Classical.choice, Quot.sound` (`1/1 Lean file(s) passed.`).
- **Python verification script:** `verify_problem23.py` (standard library only).
  `python submissions/solutions/FORM-20433/artifacts/tomduenas-ruskai-problem-23-qutrit-pair/verify_problem23.py`
  Output: `ALL VERIFICATION CHECKS PASSED.` (isometry error `1.110e-16`, completeness error `1.110e-16`, partial-trace and complementary-channel max diffs `0.000e+00`, exact Choi eigenvalues `['23/12', '3/4', '1/3']` and `['25/12', '1/4', '2/3']`, exact witnesses `-2` and `-1`).

---

## 4. Literature Review & Attribution (Tasks 8–10)

- **Primary source 1:** M. B. Ruskai, *Open Problems in Quantum Information Theory*, `arXiv:0708.1902v1` (2007), pp. 16–17, Problem 23 (eq. (32)).
- **Primary source 2:** T. S. Cubitt, M. B. Ruskai, and G. Smith, *The structure of degradable quantum channels*, `arXiv:0802.1360v2` / *J. Math. Phys.* **49**, 102104 (2008), p. 11 (eqs. (24)–(25), introducing the term *co-degradable*) and p. 22 (Corollary 16, giving a *single* rank-3 qutrit Pauli-diagonal channel that is neither degradable nor anti-degradable, not a mutually degradable pair).
- **Prior constructions:** Literature search across arXiv and web sources found no earlier published construction of this qutrit $(a=3/4, b=1/3)$ mutually degradable pair or any prior non-trivial Choi-rank-$d$ mutually degradable pair. As requested, we do not claim discovery of the underlying construction; our contribution is independent mathematical and formal verification.
