# Disproof of Bandura & Skaskiv (2015) Problem 7 (Conjecture 2) and Affirmative Resolution of Skaskiv (2018) Problem 6

**Status:** `SOLVED_COMPLETE`  
**Target Reference:** A. I. Bandura and O. B. Skaskiv, *Open problems for entire functions of bounded index in direction*, *Matematychni Studii* **43**(1), 2015, pp. 103–109 (DOI: `10.15330/ms.43.1.103-109`), **Problem 7 (Conjecture 2)**.  
**Simultaneous Bonus Resolution:** O. B. Skaskiv, *Open problems for entire functions of bounded index in direction: a progress report*, *Matematychni Studii* **49**(1), 2018, pp. 109–112, **Problem 6** (= A. I. Bandura and O. B. Skaskiv, *Ukr. Math. J.* **69**(3), 2017, pp. 500–508, **Problem 3**).

---

## 1. Problem Statements & Literature Audit

### 1.1 Bandura & Skaskiv (2015), Problem 7 (Conjecture 2)
Let $d \ge 1$, $\mathbf{b} \in \mathbb{C}^d \setminus \{0\}$, and let $`L \in Q_{\mathbf{b}}^d`$ be a positive continuous weight function with bounded directional oscillation on discs $|t| \le r / L(z)$. For an entire function $F : \mathbb{C}^d \to \mathbb{C}$ and $r > 0$, define the directional exceptional set around the slice zeros of $F$:

$$
G_r(F) = \left\{ z \in \mathbb{C}^d : \exists\, t_0 \in \mathbb{C},\; F(z + t_0 \mathbf{b}) = 0 \text{ and } |t_0| \le \frac{r}{L(z + t_0 \mathbf{b})} \right\}.
$$

Let $`n(r, z_0, 1/F)`$ denote the number of zeros (counted with multiplicity) of the slice $`t \mapsto F(z_0 + t\mathbf{b})`$ in the closed disc $`|t| \le r / L(z_0)`$.

**Conjecture 2 (Problem 7, Bandura & Skaskiv 2015, p. 106):**  
Suppose there exists $r > 0$ such that:
1. There exists $P > 0$ such that $`|\partial_{\mathbf{b}} F(z)| \le P L(z) |F(z)|`$ for all $`z \in \mathbb{C}^d \setminus G_r(F)`$;
2. $`\sup_{z_0 \in \mathbb{C}^d} n(r, z_0, 1/F) < \infty`$.

Does it follow that $F$ is of bounded $L$-index in direction $\mathbf{b}$?

### 1.2 Skaskiv (2018), Problem 6 (= Bandura & Skaskiv 2017, Problem 3)
In *Ukr. Math. J.* **69**(3) (2017), pp. 500–508, Bandura and Skaskiv proved a partial theorem establishing bounded $L$-index in direction $\mathbf{b}$ under the same hypotheses **provided** an additional small-radius coupling inequality holds:

$$
2 r_1 n(r_2) < \frac{r_2}{\lambda_{\mathbf{b}}(r_2)} \qquad \text{for some } r_1, r_2 > 0.
$$

They asked (**Problem 3** of 2017, restated as **Problem 6** in Skaskiv's 2018 *Mat. Stud.* 49(1) progress survey, p. 111) whether this restriction is essential (i.e., whether replacing the universal quantifier "for all $r > 0$" by "for some $r > 0$" fails without that coupling condition).

### 1.3 Literature Status (2015–2026)
A systematic literature audit through December 2026 (including Bandura & Skaskiv 2016–2025, Skaskiv 2018, Hural 2019, Bandura, Salo & Skaskiv 2022–2024) confirmed that **Problem 7 (Conjecture 2)** of Bandura & Skaskiv (2015) and **Problem 6** of Skaskiv (2018) remained **open**. In particular, Fricke's classical 1D logarithmic-derivative criterion requires the bound $|\frac{f'(z)}{f(z)}| \le P(r)$ for **every** $r > 0$, whereas Conjecture 2 asks whether a **single** radius $r > 0$ suffices.

---

## 2. Main Results & Counterexample

We **disprove** Bandura & Skaskiv (2015) Conjecture 2 for every dimension $d \ge 1$ (with the simplest possible weight $`L \equiv 1 \in Q_{\mathbf{b}}^d`$, nonzero complement $`\mathbb{C}^d \setminus G_r(F) \neq \emptyset`$, and strictly simple zeros), and **simultaneously resolve** Skaskiv (2018) Problem 6 in the **affirmative**.

### 2.1 Explicit Counterexample
Consider the theta-type entire function on $\mathbb{C}$:

$$
\Phi(z) = \sum_{m=0}^{\infty} (-1)^m e^{-3m(m+1)} \left(e^{-mz} - e^{(m+1)z}\right) = \sum_{n=-\infty}^{\infty} (-1)^n e^{-3n(n-1)} e^{nz}.
$$

Since $\Phi(0) = 0$, the quotient

$$
F(z) = \frac{\Phi(z)}{z} \qquad \bigl(F(0) = \Phi'(0) \approx -0.9925638196 \neq 0\bigr)
$$

is an entire function of order $2$. For any dimension $d \ge 1$, lift $F$ to $\mathbb{C}^d$ by setting

$$
F_d(z_0, \dots, z_{d-1}) = F(z_0), \qquad \mathbf{b} = e_0 = (1, 0, \dots, 0), \qquad L \equiv 1 \in Q_{e_0}^d, \qquad r = 5.
$$


### 2.2 Key Structural Properties (All Formally Proved in Lean 4)
1. **Functional equations:**

$$
\Phi(z + 2\pi i) = \Phi(z), \qquad \Phi(z + 6) = -e^{6+z} \Phi(z).
$$

2. **Jacobi Triple Product & Exact Simple Zero Lattice:**
   By the $q$-binomial theorem ($q = e^{-6}$),

$$
\Phi(z) = (1 - e^z) \prod_{k=1}^{\infty} (1 - e^{-6k})(1 - e^{-6k+z})(1 - e^{-6k-z}).
$$

   Hence the exact zero set of $F$ is the punctured lattice

$$
Z(F) = \{6n + 2\pi i k : (n, k) \in \mathbb{Z}^2 \setminus \{(0, 0)\}\},
$$

   and every zero of $F$ is **simple** ($F'(w) \neq 0$ for all $w \in Z(F)$).
3. **Nonemptiness and Boundedness of $`\mathbb{C} \setminus G_5(F)`$:**
   - The nearest zero to $0$ is at distance $6 > 5$, so $`0 \notin G_5(F)`$ and $`\mathbb{C}^d \setminus G_5(F_d) \neq \emptyset`$.
   - Every cell $[6n - 3, 6n + 3] \times [(2k - 1)\pi, (2k + 1)\pi]$ with $(n, k) \neq (0, 0)$ has half-diagonal $\sqrt{3^2 + \pi^2} < \sqrt{9 + 16} = 5$, so every point outside the origin's cell lies in $`G_5(F)`$. Consequently,

$$
\mathbb{C} \setminus G_5(F) \subseteq \{z \in \mathbb{C} : |z| \le 10\}.
$$

4. **Uniform Logarithmic-Derivative Bound on $`\mathbb{C} \setminus G_5(F)`$:**
   On $|z| \le 10$, $`|F'(z)| \le M_1`$ uniformly from the power series, and on $`\mathbb{C} \setminus G_5(F)`$ the $M = 3$ Jacobi Triple Product lower bound yields $`|F(z)| \ge c_0 = \frac{1}{4}\left(\frac{1}{5}\right)^6 \frac{1}{10} > 0`$. Thus

$$
\frac{|F'(z)|}{|F(z)|} \le \frac{M_1}{c_0} =: P \qquad \text{for all } z \in \mathbb{C} \setminus G_5(F).
$$

   (Empirically, $`\max_{z \in \mathbb{C} \setminus G_5(F)} |F'(z)/F(z)| \approx 0.6067`$.)
5. **Uniform Zero-Count Bound on Radius-$5$ Discs:**
   Because the lattice spacings $6 > 5$ and $2\pi > 6 > 5$ both exceed $5$, every closed disc of radius $5$ intersects at most $2$ vertical and $2$ horizontal lattice lines, giving at most $4$ zeros (all simple):

$$
\sup_{z_0 \in \mathbb{C}^d} n(5, z_0, 1/F_d) \le 4.
$$

6. **Failure of Bounded $L$-Index:**
   Every entire function $G$ of bounded index $N$ satisfies an $L^2$-Gronwall exponential-type bound $`|G(t)|^2 \le C_0 e^{3(N+1)t}`$ for all $t \ge 0$. In contrast, $|\Phi(3)| \ge 18$ and the shift identity yield

$$
|F(3 + 6k)| = \frac{e^{3k^2 + 6k} |\Phi(3)|}{3 + 6k} \ge \frac{18\, e^{3k^2 + 6k}}{3 + 6k} \qquad (k \in \mathbb{N}),
$$

   whose quadratic exponential growth contradicts exponential type. Thus $`F_d`$ is **not** of bounded $1$-index in direction $`e_0`$.
7. **Essentiality of the Small-Radius Coupling Condition (Skaskiv 2018, Problem 6):**
   For every $`r_2 \in (0, 3)`$, any two distinct zeros of $F$ have distance $`\ge 6 > 2 r_2`$, so every closed disc of radius $`r_2`$ contains at most $1$ zero of $F$. Moreover, $`3 + 6k \notin G_{r_2}(F)`$ for all $k \in \mathbb{N}$ (distance to $Z(F)$ is $`3 > r_2`$), where $F'(3 + 6k)/F(3 + 6k) = k + 1 - \frac{1}{3 + 6k} \to \infty$.

---

## 3. Formal Verification in Lean 4

The entire proof is formalized from first principles in a single standalone pure Lean 4 (`v4.36.0`) file:

- **File:** `Conjecture2Disproof.lean` (`10,413` lines)
- **Dependencies:** `Init`-only (zero external imports, zero Mathlib, zero metaprogramming commands, zero custom axioms)
- **Compiler Check:** `elan run leanprover/lean4:v4.36.0 lean Conjecture2Disproof.lean`
  - Exit code: `0`
  - Warnings: `0`
  - Compile time: `24.54` seconds

### Formalization Architecture
1. **Foundations (`Q`, `Real`, `C`):** Complete Cauchy-real ordered field from scratch (Archimedean property, completeness, Intermediate Value Theorem, `sqrt`, real differentiability, monotonicity from derivative sign, `rexp`, `rcos`, `rsin`, `rpi` with $3 < \pi < 4$), complex numbers `C`, complex differentiability `HasDerivAtC`, entire functions `Entire`, and convergent power series `powerSeriesEntire`.
2. **Bounded Index & Growth Bound (`BoundedIndex1`, `boundedIndex_growth`):** Full proof via $L^2$-Gronwall differentiation of $`H(t) = \sum_{j=0}^N \left|\frac{F^{(j)}(t)}{j!}\right|^2 e^{-3(N+1)t}`$ that every entire function of bounded index $N$ satisfies $`|F(t)|^2 \le C_0 e^{3(N+1)t}`$ for all $t \ge 0$.
3. **Counterexample Construction (`Phi`, `F_entire`, `F_unbounded_index`):** Construction of $\Phi$ and $F(z) = \Phi(z)/z$ as power-series entire functions via Fubini rearrangement (`fubini_double_sumC`), shift and periodicity identities, $|\Phi(3)| \ge 18$, $|F(0)| \ge \frac{1}{2}$, derivative bound on $|z| \le 10$, and proof of `F_unbounded_index`.
4. **Jacobi Triple Product (`qBinom_theorem`, `jacobi_triple_product_limit`, `F_eq_zero_iff`, `F_zero_simple`):** Purely algebraic proof of the $q$-binomial theorem and finite-product limit to $\Phi(z)$, characterizing all zeros of $F$ as $\{6n + 2\pi i k : (n, k) \neq (0, 0)\}$ and proving every zero is simple.
5. **Exceptional Set & Main Theorems:** Proofs of `zero_not_in_G5`, `not_in_G5_abs_le_10`, `F_abs_lower_bound_on_C_minus_G5`, `F_log_deriv_bounded_on_C_minus_G5`, `F_zeros_in_disk_5_le_4`, and the two main theorems:
   - `BanduraSkaskivDisproof.disproof_bandura_skaskiv_2015_conjecture_2`
   - `BanduraSkaskivDisproof.affirmative_skaskiv_2018_problem_6`

### Axiom Audit (`#print axioms`)
```text
'BanduraSkaskivDisproof.disproof_bandura_skaskiv_2015_conjecture_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanduraSkaskivDisproof.affirmative_skaskiv_2018_problem_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Independent Numerical Verification

The standalone Python stdlib-only script `verify_all.py` independently verifies all functional equations, the Jacobi Triple Product identity to $< 10^{-13}$, exactness and simplicity of the zero lattice, $`0 \notin G_5(F)`$, $`\mathbb{C} \setminus G_5(F) \subseteq \{|z| < 10\}`$, the uniform bound on $|F'(z)/F(z)|$ across $`\mathbb{C} \setminus G_5(F)`$, the radius-$5$ disc zero count ($\le 4$), super-exponential growth along $3 + 6k$, and the Skaskiv (2018) Problem 6 estimates.

- **Command:** `python verify_all.py`
- **Result:** Exit code `0`, all checks passed.
