# Disproof of Question 6.2 (Newstead 2022) / Conjecture 3.7 (Newstead–Teixidor i Bigas 2021)

## 1. Problem Identification & Verbatim Statement

- **Target Problem ID**: FORM-21773
- **Primary Source**: P. E. Newstead, *"Higher rank Brill–Noether theory and coherent systems open questions"*, *Proyecciones Journal of Mathematics*, Vol. 41, No. 2, pp. 449–480 (April 2022); open-access PDF archived locally at `paper.pdf` (also arXiv:2108.08169).
- **Origin of Conjecture**: P. E. Newstead and M. Teixidor i Bigas, "Coherent systems on $\mathbf P^1$", *Quarterly Journal of Mathematics* 72 (2021), 1373–1396 (`arXiv:2001.07114`, reference [88] in Newstead 2022).

### Verbatim Statement — Question 6.2 (Newstead 2022, p. 466)

> **Question 6.2.** Suppose that $d = an - t$ with $a \ge 2$, $1 \le t \le n - 1$ and $k \ge n$. If $G(\alpha; n, d, k)$ is non-empty for some $\alpha$, is it true that $\alpha_M = \infty$?

This is verbatim **Conjecture 3.7** of Newstead–Teixidor i Bigas (2021):
> **Conjecture 3.7.** Suppose that $d = an - t$ with $a \ge 2$, $1 \le t \le n - 1$ and $k \ge n$. If $G(\alpha; n, d, k)$ is non-empty for some $\alpha$, then $\alpha_M = \infty$.

Here $G(\alpha; n, d, k)$ denotes the moduli space of $\alpha$-stable coherent systems $(E, V)$ of rank $n$, degree $d$, and $\dim V = k$ on $\mathbf{P}^1$, and $\alpha_M = \sup\{\alpha > 0 : G(\alpha; n, d, k) \neq \emptyset\}$ is the upper bound of the non-empty $\alpha$-interval.

## 2. Literature Audit (through December 2026)

A systematic literature audit of papers citing Newstead–Teixidor i Bigas (2021) and Newstead (2022) through December 2026 confirmed:
- Known positive cases of Question 6.2 / Conjecture 3.7 were limited to $k = n$ and small-rank/small-codimension cases established in [88].
- **ZERO prior proof or disproof** of Question 6.2 / Conjecture 3.7 exists in the literature through December 2026.
- **ZERO merged solutions and ZERO solution PRs** exist for FORM-21773.

## 3. Verdict & Main Result

**Verdict**: **DISPROVED (FALSE)** — Question 6.2 of Newstead (2022) (= Conjecture 3.7 of Newstead–Teixidor i Bigas 2021) is **false** over **every field $K$** (including $\mathbb{C}$).

### Counterexample

Take $(n, a, t, d, k) = (15, 2, 10, 20, 22)$ on $\mathbf{P}^1_K$:
1. **All hypotheses hold**: $d = 2 \cdot 15 - 10 = 20$, $a = 2 \ge 2$, $1 \le t = 10 \le 14 = n - 1$, $k = 22 \ge 15 = n$.
2. **Half A (Emptiness for large $\alpha$)**: For every rational $\alpha \ge 10$,
   $$G(\alpha; 15, 20, 22) = \emptyset \qquad (\text{hence } \alpha_M \le 10 < \infty).$$
3. **Half B (Non-emptiness for small $\alpha$)**: At $\alpha = \frac{63}{100} > 0$,
   $$G\!\left(\tfrac{63}{100}; 15, 20, 22\right) \neq \emptyset.$$

### Additional Counterexamples

The same mechanism produces additional counterexamples (all verified numerically in `verify_all.py`):
- $(n, a, t, d, k) = (17, 2, 11, 23, 25)$ ($\alpha_M \le 12$),
- $(n, a, t, d, k) = (21, 2, 14, 28, 31)$ ($\alpha_M \le 14$),
- $(n, a, t, d, k) = (24, 2, 16, 32, 35)$ ($\alpha_M \le 8$),
- $(n, a, t, d, k) = (25, 2, 17, 33, 37)$ ($\alpha_M \le 16$).

## 4. Complete Mathematical Proof for $(15, 20, 22)$

By Grothendieck's theorem, every vector bundle of rank $n$ on $\mathbf{P}^1_K$ splits as $E = \bigoplus_{i=1}^n \mathcal{O}(e_i)$ with $\deg E = \sum e_i$.

### Half A: $G(\alpha; 15, 20, 22) = \emptyset$ for all $\alpha \ge 10$

Let $(E, V)$ be any coherent system of type $(15, 20, 22)$ on $\mathbf{P}^1_K$, and let $\alpha \ge 10$.

- **Case 0 (Some summand $e_i \le 0$)**: Deleting the summand $\mathcal O(e_i)$ yields a rank-14 subbundle $F \subset E$ with $\deg F = 20 - e_i \ge 20$. Since $h^0(\mathcal O(e_i)) \le 1$, the kernel $V_1 = V \cap H^0(F)$ has $\dim V_1 \ge 21$. Then

$$
\mu_\alpha(F, V_1) \ge \frac{20 + 21\alpha}{14} > \frac{20 + 22\alpha}{15} = \mu_\alpha(E, V) \quad \text{for all } \alpha > 0.
$$

- **Case 1 & 2 (All summands $e_i \ge 1$)**: Then $h^0(E) = \sum (e_i + 1) = 20 + 15 = 35$, and $\dim \mathrm{Hom}(\mathcal O(1), E) = \sum e_i = 20$. Since $\dim V = 22$, there exists a $13 \times 35$ annihilator matrix $\Psi : H^0(E) \to K^{13}$ with $\ker \Psi = V$. Define the linear map

$$
\tilde{T} : \mathrm{Hom}(\mathcal O(1), E) \cong K^{20} \longrightarrow K^{26}, \qquad f \longmapsto \big(\Psi(f \cdot x),\, \Psi(f \cdot y)\big).
$$

  - **Subcase 1 ($\ker \tilde{T} \ne 0$)**: Pick $0 \ne f \in \ker \tilde{T}$. Then $f : \mathcal O(1) \to E$ is injective and maps both $x, y \in H^0(\mathcal O(1))$ into $V$, giving a subsystem of type $(1, 1, 2)$ with $\mu_\alpha(1, 1, 2) = 1 + 2\alpha \ge \frac{20 + 22\alpha}{15}$ for all $\alpha \ge \frac{5}{8}$ (in particular $\alpha \ge 10$).
  - **Subcase 2 ($\ker \tilde{T} = 0$)**: Then $\mathrm{im}(\tilde{T}) \subset K^{26}$ has dimension $20$, so its annihilator $\mathrm{im}(\tilde{T})^\perp \subset (K^{26})^*$ has dimension $6$. Requiring both $(w, 0)$ and $(0, w)$ to lie in $\mathrm{im}(\tilde{T})$ imposes $2 \cdot 6 = 12 < 13$ homogeneous linear equations on $w \in K^{13}$. Hence there exists $w \ne 0$ and $f_1, f_2 \in \mathrm{Hom}(\mathcal O(1), E)$ such that

$$
\tilde{T}(f_1) = (w, 0), \qquad \tilde{T}(f_2) = (0, w).
$$

  Let $\Phi = (f_1, f_2) : \mathcal O(1)^2 \to E$. The three linearly independent sections

$$
s_1 = (y, 0), \qquad s_2 = (0, x), \qquad s_3 = (x, -y) \in H^0(\mathcal O(1)^2)
$$

  all satisfy $\Psi(\Phi(s_j)) = 0$, hence $\Phi(s_j) \in V$.
  - **Subcase 2a ($\Phi$ is injective)**: $(\mathcal O(1)^2, \mathrm{span}(s_1, s_2, s_3))$ is a subsystem of type $(2, 2, 3)$ with

$$
\mu_\alpha(2, 2, 3) = \frac{2 + 3\alpha}{2} \ge \frac{20 + 22\alpha}{15} \iff \alpha \ge 10.
$$

  - **Subcase 2b ($\Phi$ is not injective)**: There exist homogeneous polynomials $(p_1, p_2) \ne (0, 0)$ with $p_1 f_1 + p_2 f_2 = 0$. Dividing by $\gcd(p_1, p_2)$ via Bézout's identity yields a rank-1 subbundle $\mathcal O(m) \hookrightarrow E$ ($m \ge 1$) containing $\mathrm{im}(\Phi)$ and at least $2$ linearly independent sections from $\Phi(\mathrm{span}(s_1, s_2, s_3)) \subset V$, giving a destabilizer of type $(1, m, 2)$ with $\mu_\alpha(1, m, 2) \ge 1 + 2\alpha > \mu_\alpha(E, V)$ for all $\alpha \ge 10$.

### Half B: $G(\frac{63}{100}; 15, 20, 22) \ne \emptyset$

Take $E_0 = \mathcal O(2)^5 \oplus \mathcal O(1)^{10}$ (rank $15$, degree $20$). In $H^0(\mathcal O(2)^5) \cong K^{15}$ (indexed by $(i, k) \in \{0,\dots,4\} \times \{0,1,2\}$ for $x^{2-k}y^k$ in summand $i$), define the 2-dimensional subspace $W = \mathrm{span}(s_1, s_2)$ where

$$
s_1 = (x^2, xy, y^2, 0, 0), \qquad s_2 = (0, 0, x^2, xy, y^2).
$$

Let $e_{j+1}$ ($j = 0, \dots, 9$) be the standard basis vectors of $H^0(\mathcal O(2)^5)$ at flattened coordinates $3i + k = j + 1 \in \{1, \dots, 10\}$ — explicitly avoiding the two corners $(0,0)$ and $(4,2)$. Define $V_0 \subset H^0(E_0)$ of dimension $22$ by the basis:

$$
s_1,\quad s_2,\quad (0,\, e_j x),\quad (e_{j+1},\, e_j y) \qquad (j = 0, \dots, 9).
$$

The space $V_0$ has four elementary properties over any field $K$:
1. **(`W_no_rank2_factor`)**: Every nonzero $\alpha s_1 + \beta s_2 \in W$ has rank $3$ as a $5 \times 3$ matrix, so it cannot lie in the column space of a $5 \times n_2$ constant matrix with $n_2 \le 2$.
2. **(`W_no_rank4_contain`)**: The $5 \times 6$ matrix $[M(s_1) \mid M(s_2)]$ has rank $5$, so $W$ cannot lie inside the column space of a $5 \times n_2$ constant matrix with $n_2 \le 4$.
3. **(`s1_not_rank1_product`)**: $s_1$ cannot be written as $u \cdot \ell$ with $u \in H^0(\mathcal{O}(1))^5$ and $\ell \in H^0(\mathcal{O}(1))$ (since $u \cdot \ell$ has rank $\le 2$).
4. **(`no_O1_in_V0`)**: No morphism $f = (u, c) : \mathcal{O}(1) \to E_0$ with $c \neq 0 \in K^{10}$ maps both $x$ and $y$ into $V_0$. (Proof: $f(x) \in V_0$ forces the $y$-coordinates on $\mathcal{O}(1)^{10}$ to vanish, so $u \cdot x \in W$; comparing $y^2$-coefficients forces $u = 0$; then $f(y) = (0, cy) \in V_0$ forces $\sum c_j e_{j+1} \in W$ with corners $(0,0),(4,2)$ zero, hence $\sum c_j e_{j+1} = 0$, so $c = 0$, contradiction.)

Now let $(F, \phi, V_1)$ be any proper nonzero subsystem of $(E_0, V_0)$ of rank $r \in [1, 15]$ and $\dim V_1 = k_1$.
- Injectivity of $\phi : F \hookrightarrow E_0$ forces every summand $F_j \le 2$. Partition the summands into $J_2 = \{F_j = 2\}$ (size $n_2$), $J_1 = \{F_j = 1\}$ (size $n_1$), and $J_0 = \{F_j \le 0\}$ (size $n_0$), with $n_2 + n_1 + n_0 = r$ and $\deg F \le 2n_2 + n_1$.
- Injectivity of $\phi$ on $J_2 \to \mathcal{O}(2)^5$ gives $n_2 \le 5$; injectivity on $V_1 \hookrightarrow V_0$ gives $k_1 \le 22$. This immediately settles $r = 15$.
- For $1 \le r \le 14$, let $C : K^{n_1} \to K^{10}$ be the constant $\mathcal{O}(1)^{10}$-block of $\phi|_{J_1}$, and split $K^{n_1} = \ker C \oplus U$ with $\dim \ker C = m$ and $\dim U = s$ ($m + s = n_1$).
- Projecting $V_1$ onto $H^0(J_0) \oplus (U \cdot x) \oplus (U \cdot y) \cong K^{n_0 + 2s}$ has kernel mapping into $W$ (dimension $2$), so $k_1 \le n_0 + 2s + 2$.
- If $8 \deg F + 5 k_1 \le 18 r - 1$, then at $\alpha = \frac{63}{100}$:
  $$4\big(15(100\deg F + 63 k_1) - 3386 r\big) = 750(8\deg F + 5 k_1 - 18 r) + 30 k_1 - 44 r \le -750 + 660 - 44 < 0.$$
- Otherwise $5 k_1 \ge 2 n_2 + 10 m + 10 s + 18 n_0$, leaving only:
  - $k_1 \le n_0 + 2s \implies n_0 = m = n_2 = 0, k_1 = 2s$ ($s \ge 1$): impossible by `no_O1_in_V0`.
  - $k_1 = n_0 + 2s + 1 \implies n_0 = m = 0, n_2 \le 2$: impossible by `W_no_rank2_factor`.
  - $k_1 = n_0 + 2s + 2$: forces $n_0 = 0$, and either $(m = 1, n_2 = 0)$ (impossible by `s1_not_rank1_product`), or $(m = 0, n_2 \le 4)$ (impossible by `W_no_rank4_contain`), or $(m = 0, n_2 = 5)$, where $r = 5 + s \le 14$, $s \le 9$, $\deg F \le 10 + s$, $k_1 = 2s + 2$, and $15(100(10+s) + 63(2s+2)) = 16890 + 3390 s < 16930 + 3386 s = 3386(5+s)$.

Thus $(E_0, V_0)$ is $\frac{63}{100}$-stable, so $G(\frac{63}{100}; 15, 20, 22) \neq \emptyset$. $\blacksquare$

## 5. Formal Verification in Pure Lean 4 (`v4.36.0`)

- **File**: `Question62Counterexample.lean` (4,698 lines)
- **Dependencies**: ZERO external imports (`Init`-only pure Lean 4).
- **Hygiene audit**: zero placeholders, zero custom axioms, zero metaprogramming, zero imports.
- **Main Theorem**:
  ```lean
  theorem Question62.disproof_question_6_2 (K : Type) [Field K] :
      ∃ (n a t d k : Nat),
        d = a * n - t ∧
        a ≥ 2 ∧
        1 ≤ t ∧ t ≤ n - 1 ∧
        k ≥ n ∧
        (∃ (p : Int) (q : Nat), q > 0 ∧ p > 0 ∧ ModuliNonEmpty K n d k p q) ∧
        (∃ (M : Int), M > 0 ∧ ∀ (p : Int) (q : Nat), q > 0 → p ≥ M * (q : Int) → ¬ ModuliNonEmpty K n d k p q)
  ```
- **Compilation**: Exit code `0`, zero warnings, under both direct `lean.exe` (`v4.36.0`) and `elan run leanprover/lean4:v4.36.0 lean`.
- **Axiom check (`#print axioms Question62.disproof_question_6_2`)**:
  ```text
  'Question62.disproof_question_6_2' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## 6. Independent Python Verification

- **File**: `verify_all.py` (portable Python 3 standard library only — `fractions.Fraction`, zero third-party packages).
- **Verification**: Ran `python3 verify_all.py` (exit code `0`), independently checking:
  - Question 6.2 hypotheses and Half A dimension bounds for $(15, 20, 22)$ and all 4 additional counterexamples.
  - Exact rational construction of $(E_0, V_0)$: $\dim V_0 = 22$, $\mathrm{rank} \Psi = 13$, $\mathrm{rank} \tilde{T} = 20$, $\dim \mathrm{im}(\tilde{T})^\perp = 6$, $\dim \{w\} = 7$, and explicit construction of the rank-2 destabilizer $\Phi = (f_1, f_2) : \mathcal{O}(1)^2 \to E_0$ with 3 linearly independent sections in $V_0$.
  - Half A slope inequalities for $\alpha \ge 10$ and Half B structural/arithmetic inequalities at $\alpha = \frac{63}{100}$.

## 7. Scope Note

Newstead (2022) is a survey listing multiple open questions on higher-rank Brill–Noether theory and coherent systems. This work provides a **complete, machine-checked disproof of Question 6.2** (which is also **Conjecture 3.7** of Newstead–Teixidor i Bigas 2021). Other open questions in the survey remain open.
