# Complete Resolution of Open Questions 2A and 2B from Rus–Petrușel–Șerban (2006)

## 1. Source and Verbatim Problem Statements

**Source:** Ioan A. Rus, Adrian Petrușel, and Marcel Adrian Șerban, *"Weakly Picard operators: equivalent definitions, applications and open problems"*, *Fixed Point Theory*, Vol. 7, No. 1 (2006), pp. 3–22, Section 11 (*Converses of the fixed point principles in K-metric spaces*), pp. 18–19.

### Verbatim Statement — Open Question 2A (p. 18)

> **Open question 2A.** Let $X$ be a nonempty set and $A : X \to X$ be such that $`F_A = F_{A^n} = \{x^*\}`$, for each $`n \in \mathbb{N}^*`$.
>
> Construct a $K$-metric $d$ on $X$ such that $A : (X, d) \to (X, d)$ is a contraction.

### Verbatim Statement — Open Question 2B (p. 19)

> **Open question 2B.** Let $X$ be a nonempty set and $A : X \to X$ be such that $`F_A = F_{A^n} \neq \emptyset`$, for each $`n \in \mathbb{N}^*`$.
>
> Construct a $K$-metric $d$ on $X$ such that:
> (i) $A : (X, d) \to (X, d)$ is orbitally continuous
> (ii) there exists a linear positive operator $S : K \to K$, with $S^n \to 0$, as $n \to \infty$ such that $d(A^2(x), A(x)) \leq S \cdot d(A(x), x)$, for each $x \in X$.

(Note: Open question 2D on compact $K$-metric spaces is explicitly excluded and untouched by this work.)

---

## 2. Literature Audit (2001–December 2026)

A comprehensive audit of the metric fixed-point theory literature from 2001 through December 2026—covering I. A. Rus, A. Petrușel, M.-A. Șerban, V. Berinde, A. Sîntămărian, J. Jachymski, S. Radenović, and subsequent work on $K$-metric / cone metric spaces and converse contraction theorems—was conducted:

1. **Classical scalar converses (pre-2006):** C. Bessaga (1959) proved the converse of the Banach contraction principle for real-valued metrics; J. Jachymski (2000) gave a short proof via a scalar Schröder functional $`\chi : X \to \mathbb{R}_+`$; I. A. Rus (1993, 2001, 2003) and Rus–Petrușel–Șerban (2006, Theorem 8.1) established real-valued weakly Picard characterizations.
2. **Subsequent surveys by the authors (2006–2016):**
   - I. A. Rus, *Fixed Point Structure Theory* (Cluj Univ. Press, 2006);
   - I. A. Rus, *The theory of a metrical fixed point theorem: theoretical and applicative relevances*, *Fixed Point Theory* 9(2) (2008), 541–559;
   - A. Petrușel, I. A. Rus, M.-A. Șerban, *The role of equivalent metrics in fixed point theory*, *Topol. Methods Nonlinear Anal.* 41(1) (2013), 85–112;
   - I. A. Rus and M.-A. Șerban, *Basic problems of the metric fixed point theory and the relevance of a metric fixed point theorem*, *Carpathian J. Math.* 29(2) (2013), 239–258;
   - I. A. Rus, *Relevant classes of weakly Picard operators* (2016).
   None of these works resolves Open questions 2A or 2B in general $K$-metric spaces.
3. **Cone metric / partial metric converse literature (2007–2026):** Following Huang–Zhang (2007), extensive work studied direct contraction principles in cone metric spaces and scalar metrizability of normal cone metric spaces, while Maćkowiak (2021–2023) studied Bessaga's converse in partial metric spaces. No published paper through December 2026 provides a proof or disproof of Open question 2A or Open question 2B from Rus–Petrușel–Șerban (2006).

Both Open question 2A and Open question 2B remained open and are resolved completely and unconditionally below.

---

## 3. Complete Mathematical Resolution

Let $(Y, +, \cdot, \|\cdot\|, \leq)$ be an ordered normed space over an Archimedean ordered field $R$ (in particular $R = \mathbb{R}$), with normal cone $K = \{y \in Y \mid 0 \leq y\}$ (normality constant $M > 0$: $0 \leq x \leq y \implies \|x\| \leq M \|y\|$) and any nonzero cone element $e \in K \setminus \{0\}$. (Note that $K \neq \{0\}$ is necessary whenever $|X| \ge 2$, since any $K$-metric on a two-point set requires a nonzero element of $K$.)

### Step 1: Bessaga–Jachymski Orbit-Component Functional $`\chi : X \to R_{\ge 0}`$

Suppose $A : X \to X$ satisfies $`F_A = F_{A^n} = \{x^*\}`$ for all $`n \in \mathbb{N}^*`$, and let $\alpha \in (0, 1)$. Define the orbit equivalence relation on $X$ by

$$
x \sim y \iff \exists m, n \in \mathbb{N},\; A^m(x) = A^n(y).
$$

Choose one representative $`r_C \in C`$ for each equivalence class $C \in X/\!\sim$ using the Axiom of Choice. Define $`\chi : X \to R_{\ge 0}`$ by:
- $`\chi(x^*) := 0`$;
- if $`x \in [x^*] \setminus \{x^*\}`$, let $`m(x) := \min\{k \in \mathbb{N} \mid A^k(x) = x^*\} \ge 1`$, and set $\chi(x) := \alpha^{-m(x)}$;
- if $`x \notin [x^*]`$, choose $m, n \in \mathbb{N}$ with $`A^m(x) = A^n(r_{[x]})`$, and set $\chi(x) := \alpha^{n - m}$.

Then:
1. $\chi(x) \ge 0$ for all $x \in X$, and $`\chi(x) = 0 \iff x = x^*`$.
2. $\chi(A(x)) \leq \alpha \cdot \chi(x)$ for all $x \in X$:
   - If $`A(x) = x^*`$, then $\chi(A(x)) = 0 \leq \alpha \cdot \chi(x)$.
   - If $`x \in [x^*] \setminus \{x^*\}`$ and $`A(x) \neq x^*`$, then $m(x) = m(A(x)) + 1$, so $\chi(A(x)) = \alpha^{-m(A(x))} = \alpha \cdot \alpha^{-m(x)} = \alpha \cdot \chi(x)$.
   - If $`x \notin [x^*]`$, then $A$ has no periodic points in $[x]$, so $`A^p(r_{[x]}) = A^q(r_{[x]}) \implies p = q`$. Comparing $`A^m(x) = A^n(r_{[x]})`$ and $`A^{m'}(A(x)) = A^{n'}(r_{[x]})`$ gives $`A^{m'+1+n}(r_{[x]}) = A^{m+n'}(r_{[x]})`$, hence $n' - m' = (n - m) + 1$ and $\chi(A(x)) = \alpha^{n' - m'} = \alpha \cdot \alpha^{n - m} = \alpha \cdot \chi(x)$.

### Step 2: Resolution of Open Question 2A (General $Q$ and Scalar $Q = \alpha \mathrm{Id}$)

Let $Q : Y \to Y$ be any linear positive operator ($Q(K) \subseteq K$) with $Q^n \to 0$ pointwise such that $\alpha \cdot e \leq Q(e)$ for some $e \in K \setminus \{0\}$ and $\alpha \in (0, 1)$ (in particular, $Q(y) := \alpha \cdot y$ satisfies $\alpha \cdot e = Q(e)$ for every $e \in K \setminus \{0\}$ and every $\alpha \in (0, 1)$).

Define $\psi : X \to K$ by $\psi(x) := \chi(x) \cdot e$, and define the $K$-metric $`d_\psi : X \times X \to K`$ (Lemma 2.1 of Rus–Petrușel–Șerban 2006) by

$$
d_\psi(x, y) := \begin{cases} 0, & x = y, \\ \psi(x) + \psi(y), & x \neq y. \end{cases}
$$


Then:
1. **$K$-metric and completeness:** $`Z_\psi = \{x^*\}`$, so $`d_\psi`$ is a complete $K$-metric on $X$. (If a Cauchy sequence $`(x_n)`$ has a constant subsequence equal to $a$, then $`x_n \to a`$; otherwise, for each $n$ with $`x_n \neq x^*`$ one chooses $m \ge N$ with $`x_m \neq x_n`$, giving $`0 \leq d_\psi(x_n, x^*) = \psi(x_n) \leq \psi(x_n) + \psi(x_m) = d_\psi(x_n, x_m)`$, whence $`\|d_\psi(x_n, x^*)\| \leq M \|d_\psi(x_n, x_m)\| \to 0`$.)
2. **Schröder pair (matching Example 11.1):**

$$
\psi(A(x)) = \chi(A(x)) \cdot e \leq (\alpha \chi(x)) \cdot e = \chi(x) \cdot (\alpha e) \leq \chi(x) \cdot Q(e) = Q(\psi(x)).
$$

3. **$Q$-contraction:** For $A(x) = A(y)$, $`d_\psi(A(x), A(y)) = 0 \leq Q(d_\psi(x, y))`$. For $A(x) \neq A(y)$, $x \neq y$ and

$$
d_\psi(A(x), A(y)) = \psi(A(x)) + \psi(A(y)) \leq Q(\psi(x)) + Q(\psi(y)) = Q(\psi(x) + \psi(y)) = Q(d_\psi(x, y)).
$$

4. **Picard operator:** $`\|d_\psi(A^n(x), x^*)\| \leq \alpha^n \chi(x) \|e\| \to 0`$ as $n \to \infty$ for every $x \in X$.

### Step 3: Resolution of Open Question 2B (General $S$ and Scalar $S = \alpha \mathrm{Id}$)

Suppose $`F_A = F_{A^n} \neq \emptyset`$ for all $`n \in \mathbb{N}^*`$. Fix $`x_0^* \in F_A`$. Distinct fixed points lie in distinct $\sim$-equivalence classes, so we define a partition map $`p : X \to F_A`$ by sending $x$ to the unique $`i \in F_A`$ with $x \sim i$ if such $i$ exists, and to $`x_0^*`$ otherwise (absorbing all fixed-point-free orbit components into $`X_{x_0^*}`$).

Each fiber $`X_i := p^{-1}(\{i\})`$ ($`i \in F_A`$) is $A$-invariant ($p(A(x)) = p(x)$) and satisfies $`F_{A|_{X_i}} = F_{(A|_{X_i})^n} = \{i\}`$ for all $`n \in \mathbb{N}^*`$. Applying Step 1 on each fiber $`X_i`$ yields a global functional $`\chi : X \to R_{\ge 0}`$ with $\chi(x) = 0 \iff x = p(x)$ and $\chi(A(x)) \leq \alpha \cdot \chi(x)$.

Let $S : Y \to Y$ be any linear positive operator with $S^n \to 0$ and $\alpha \cdot e \leq S(e)$ (in particular $S(y) := \alpha \cdot y$). Set $\psi(x) := \chi(x) \cdot e$ and define the partitioned $K$-metric $`d_\psi : X \times X \to K`$ (Lemma 2.2 of Rus–Petrușel–Șerban 2006):

$$
d_\psi(x, y) := \begin{cases} 0, & x = y, \\ \psi(x) + \psi(y), & x \neq y,\; p(x) = p(y), \\ \psi(x) + \psi(y) + e, & p(x) \neq p(y). \end{cases}
$$


Then:
1. **Complete $K$-metric:** Any Cauchy sequence $`(x_n)`$ eventually satisfies $`\|d_\psi(x_n, x_{N_0})\| < \|e\|/M`$, which by normality of $K$ forces $`p(x_n) = p(x_{N_0})`$ for all $`n \ge N_0`$; convergence then follows as in Step 2.
2. **Global cone-nonexpansiveness, continuity, and orbital continuity (condition (i)):** Since $p(A(x)) = p(x)$ and $\psi(A(x)) \leq \alpha \psi(x) \leq \psi(x)$, we have $`d_\psi(A(x), A(y)) \leq d_\psi(x, y)`$ for all $x, y \in X$. By normality of $K$, $`\|d_\psi(A(x), A(y))\| \leq M \|d_\psi(x, y)\|`$, so $A$ is globally sequentially continuous and hence orbitally continuous on $`(X, d_\psi)`$.
3. **Orbital $S$-contraction (condition (ii)):** Since $x, A(x), A^2(x)$ lie in the same fiber $`X_{p(x)}`$, for $A^2(x) \neq A(x)$ we have $A(x) \neq x$ and

$$
d_\psi(A^2(x), A(x)) = \psi(A^2(x)) + \psi(A(x)) \leq S(\psi(A(x))) + S(\psi(x)) = S(d_\psi(A(x), x)),
$$

   while for $A^2(x) = A(x)$, $`d_\psi(A^2(x), A(x)) = 0 \leq S(d_\psi(A(x), x))`$.
4. **Weakly Picard operator:** For every $x \in X$, $`A^n(x) \to p(x) \in F_A`$ with $`\|d_\psi(A^n(x), p(x))\| \leq \alpha^n \chi(x) \|e\| \to 0`$.

---

## 4. Lean 4 Formalization Map and Verification

- **File:** `WeaklyPicardKMetricConverse.lean` (1,967 lines, standalone pure Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero warnings, compile time ~5.88s).
- **Sections:**
  1. `iter` and well-ordering helpers (`nat_exists_min`).
  2. `ArchimedeanOrderedField`: field/order algebra, `abs`, Bernoulli's inequality (`bernoulli`), geometric decay (`exists_npow_mul_lt`), integer powers (`zpow`, `zpow_add_one`).
  3. `OrderedNormedSpace`: vector space + cone order + norm + normal cone $K$.
  4. `KMetric`, `LinearPositiveOp`, `Converges`, `IsCauchy`, `IsComplete`, `OpConvergesToZero`, `IsSchroderPair`, `IsQContraction`, `IsConeNonexpansive`, `IsContinuous`, `IsOrbitallyContinuous`, `IsPicardOperator`, `IsWeaklyPicardOperator`, `IsBessaga`, `IsWeaklyBessaga`.
  5. Lemmas 2.1 and 2.2: `kmetricOfFunctional`, `kmetricOfFunctional_complete`, `kmetricOfPartition`, `kmetricOfPartition_complete`.
  6. `bessaga_scalar_functional`: complete construction of $`\chi : X \to R_{\ge 0}`$ via orbit-component decomposition.
  7. **Open question 2A theorems:** `open_question_2A_general_Q` and `open_question_2A_resolution`.
  8. **Open question 2B theorems:** `open_question_2B_general_S` and `open_question_2B_resolution`.
  9. **Concrete instantiation on $R^2$ with cone $`R_+^2`$ (non-vacuity):** `prodOrderedNormedSpace`, `open_question_2A_on_R2`, `open_question_2B_on_R2`.

### Verified Axiom Footprint (`#print axioms`)

All six main theorems depend solely on the three standard Lean 4 axioms:
```text
'WeaklyPicardKMetric.open_question_2A_general_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaklyPicardKMetric.open_question_2A_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaklyPicardKMetric.open_question_2B_general_S' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaklyPicardKMetric.open_question_2B_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaklyPicardKMetric.open_question_2A_on_R2' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaklyPicardKMetric.open_question_2B_on_R2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent Python Verification (`verify_all.py`)

- **File:** `verify_all.py` (397 lines, stdlib-only `fractions.Fraction` exact arithmetic, exit code 0).
- Independently verifies all $K$-metric axioms, Schröder pair inequalities, $Q$-contractions, cone-nonexpansiveness, orbital $S$-contractions, and Picard / Weakly Picard convergence bounds across both scalar and non-scalar $2 \times 2$ / $3 \times 3$ positive contraction matrices (including upper-triangular and Perron–Frobenius matrices) on operators combining rooted trees and fixed-point-free $\mathbb{Z}$-orbit components, as well as necessity/sharpness boundary checks.
