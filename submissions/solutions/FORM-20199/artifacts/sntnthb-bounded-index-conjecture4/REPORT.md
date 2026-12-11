# Disproof of Problem 16 (Conjecture 4) from Bandura & Skaskiv (2015)

## 1. Source Problem & Strict Disjointness

- **Source Paper:** A. I. Bandura and O. B. Skaskiv, *Open problems for entire functions of bounded index in direction*, *Matematychni Studii* **43**(1), 2015, pp. 103–109, DOI: `10.15330/ms.43.1.103-109` (`FORM-20199`).
- **Target Problem:** **Problem 16 (Conjecture 4)** (p. 108).
- **Strict Disjointness:** This resolution targets **Problem 16 (Conjecture 4)** exclusively and is strictly disjoint from Problems 8, 9, 10, 11 (Conjecture 3), and 12.

### Verbatim Statement (Bandura & Skaskiv 2015, p. 108)

> Denote $`\mathbf{e}_j = (0, \ldots, \underbrace{1}_{j\text{-th place}}, \ldots, 0)`$, $`l_j = l(z_j)`$.
>
> **Problem 16.** Prove the following Conjecture 4.
>
> **Conjecture 4.** Let $`l : \mathbb{C} \to \mathbb{R}_+`$ be a continuous function and for every $j \in \{1, \ldots, n-1\}$ an entire function $F$ is of bounded $`l_j`$-index in the direction $`\mathbf{e}_j`$, and for every $`(z_1, \ldots, z_{n-1}) \in \mathbb{C}^{n-1}`$, $F$ is of bounded $`l_n`$-index as a function of the variable $`z_n`$. Then $F$ is of bounded $`l_n`$-index in the direction $`\mathbf{e}_n`$.

Recall the definition of bounded $L$-index in direction $`\mathbf{b} \in \mathbb{C}^n \setminus \{0\}`$ (Bandura & Skaskiv 2015, p. 103, inequality (1)): an entire function $F : \mathbb{C}^n \to \mathbb{C}$ has bounded $L$-index in direction $`\mathbf{b}`$ (for a positive continuous function $`L : \mathbb{C}^n \to \mathbb{R}_+`$) if there exists $`m_0 \in \mathbb{Z}_+`$ such that for all $`m \in \mathbb{Z}_+`$ and all $z \in \mathbb{C}^n$,

$$
\frac{1}{m!\, L^m(z)} \left|\frac{\partial^m F(z)}{\partial \mathbf{b}^m}\right|
\;\le\;
\max_{0 \le k \le m_0} \frac{1}{k!\, L^k(z)} \left|\frac{\partial^k F(z)}{\partial \mathbf{b}^k}\right|.
$$

### Literature Audit (2015 through December 2026)

- Audited O. B. Skaskiv's progress survey (*Progress in the open problems in theory of functions of bounded index*, *Matematychni Studii* **49**(1), 2018, pp. 109–112, DOI: `10.15330/ms.49.1.109-112`) as well as subsequent papers by Bandura, Skaskiv, and coauthors (2016–2026) on bounded $L$-index in direction and in joint variables.
- Skaskiv (2018) records resolutions of Problem 4 (ODE $w' = f(z,w)$) and Problem 6 (Conjecture 1), partial progress on Problem 7 (Conjecture 2) and Problem 17, and remarks on initial conditions for Problems 1–3, while **Problem 16 (Conjecture 4) remained completely open** with zero prior proof or disproof through December 2026.

---

## 2. Main Result: Complete Disproof in Every Dimension $n \ge 2$

**Answer to Problem 16:** **NO — Conjecture 4 is FALSE in every dimension $n \ge 2$** (even for the constant weight $l(w) \equiv 1$, which is positive, continuous, and belongs to the class $Q$).

### Explicit Counterexample in $\mathbb{C}^n$ ($n \ge 2$)

Take the constant weight $l(w) \equiv 1$ (so $`l_j(z) = l(z_j) \equiv 1`$ for all $j \in \{1, \ldots, n\}$) and the entire function

$$
F(z_1, \ldots, z_n) \;=\; e^{z_1}\,\psi(z_n) + h(z_n),
$$

where:

1. $\psi(z) = e^{z} - e^{-z} + i e^{iz} - i e^{-iz}$ (the derivative of $\phi(z) = e^{z} + e^{-z} + e^{iz} + e^{-iz}$), satisfying $\psi^{(4)}(z) = \psi(z)$ for all $z \in \mathbb{C}$.
2. $h(z)$ is the entire canonical product of genus $0$ (order $0$)

$$
h(z) \;=\; \frac{1}{25} \prod_{k=1}^{\infty} \left(1 - \frac{z}{16^k}\right)^k.
$$

---

## 3. Mathematical Proof

### Step 1: Entirety and Bounded $`l_j`$-Index in Every Direction $`\mathbf{e}_j`$ ($1 \le j \le n - 1$)

Since $`e^{z_1}`$, $`\psi(z_n)`$, and $`h(z_n)`$ are entire functions of one complex variable, $`F(z_1, \ldots, z_n) = e^{z_1}\psi(z_n) + h(z_n)`$ is an entire function on $\mathbb{C}^n$.

For any $j \in \{1, \ldots, n - 1\}$ and any $m \ge 1$:
- If $j = 1$, then $`\frac{\partial^m F}{\partial \mathbf{e}_1^m}(z) = e^{z_1}\psi(z_n) = \frac{\partial F}{\partial \mathbf{e}_1}(z)`$, so

$$
\frac{1}{m!}\left|\frac{\partial^m F}{\partial \mathbf{e}_1^m}(z)\right|
\;=\; \frac{1}{m!}\left|\frac{\partial F}{\partial \mathbf{e}_1}(z)\right|
\;\le\; \frac{1}{1!}\left|\frac{\partial F}{\partial \mathbf{e}_1}(z)\right|
\;\le\; \max_{0 \le k \le 1} \frac{1}{k!}\left|\frac{\partial^k F}{\partial \mathbf{e}_1^k}(z)\right|.
$$

- If $2 \le j \le n - 1$, then $F$ does not depend on $`z_j`$, so $`\frac{\partial^m F}{\partial \mathbf{e}_j^m}(z) = 0`$ for all $m \ge 1$.

Thus $F$ has bounded $`l_j`$-index ($\le 1$) in every direction $`\mathbf{e}_j`$ for $j \in \{1, \ldots, n - 1\}$.

### Step 2: Slice-Wise Bounded $`l_n`$-Index as a Function of $`z_n`$

Fix any $`(z_1, \ldots, z_{n-1}) \in \mathbb{C}^{n-1}`$ and set $`c := e^{z_1} \neq 0`$. The slice function in $`z_n`$ is

$$
g_c(w) \;=\; c\,\psi(w) + h(w).
$$

Let $M(w) := \max(|\operatorname{Re} w|,\, |\operatorname{Im} w|)$ and $`M_\psi(w) := \max_{0 \le k \le 3} \frac{|\psi^{(k)}(w)|}{k!}`$.

1. **Dominating lower bound and tail bound for $\psi$:**
   From the exact linear combinations expressing $4e^{w}, 4e^{-w}, 4e^{iw}, 4e^{-iw}$ in terms of $\psi, \psi', \psi'', \psi'''$, we have for all $w \in \mathbb{C}$:

$$
M_\psi(w) \;\ge\; \frac{2}{5}\, e^{M(w)},
\qquad
\frac{|\psi^{(m)}(w)|}{m!} \;\le\; \frac{1}{4}\, M_\psi(w) \quad (\forall m \ge 4).
$$

2. **Uniform derivative bound for $h$:**
   The Taylor coefficients $`a_n`$ of $`h(w) = \sum_{n=0}^{\infty} a_n w^n`$ satisfy $`|a_n| \le \frac{1}{25} b_n`$ where $`\sum_{n=0}^{\infty} b_n r^n \le e^{r/7}`$. Using $\binom{n+m}{m} r^n 2^m \le (r+2)^{n+m}$ and $|w| \le 2 M(w)$, for all $m \ge 0$ and all $w \in \mathbb{C}$:

$$
\frac{|h^{(m)}(w)|}{m!}
\;\le\; \frac{1}{25 \cdot 2^m}\, e^{(|w| + 2)/7}
\;\le\; \frac{1}{25}\, e^{(2 M(w) + 2)/7}.
$$

3. **Exterior region $`M(w) \ge R_0 := \max(2,\; 2/|c|)`$:**
   When $`M(w) \ge R_0`$, we have $M(w) \ge 2$ and $M(w) \ge 2/|c|$, whence

$$
M(w) - \frac{2 M(w) + 2}{7} \;=\; \frac{5 M(w) - 2}{7} \;\ge\; \frac{1}{2} M(w) \;\ge\; \frac{1}{|c|}.
$$

   By $e^x \ge 1 + x \ge x$ ($x \ge 0$), $e^{M(w) - (2 M(w) + 2)/7} \ge 1/|c|$, so $e^{(2 M(w) + 2)/7} \le |c|\, e^{M(w)}$. Consequently, for all $m \ge 0$:

$$
\frac{|h^{(m)}(w)|}{m!}
\;\le\; \frac{1}{25}\, |c|\, e^{M(w)}
\;=\; \frac{1}{10} \cdot \frac{2}{5}\, |c|\, e^{M(w)}
\;\le\; \frac{1}{10}\, |c|\, M_\psi(w).
$$

   Therefore, for every $m \ge 4$ and $`k_0 \in \{0, 1, 2, 3\}`$ attaining $`M_\psi(w)`$:

$$
\frac{|g_c^{(m)}(w)|}{m!}
\;\le\; \left(\frac{1}{4} + \frac{1}{10}\right) |c|\, M_\psi(w)
\;\le\; \left(1 - \frac{1}{10}\right) |c|\, M_\psi(w)
\;\le\; \frac{|g_c^{(k_0)}(w)|}{k_0!}.
$$

   In particular, $`g_c`$ is not identically zero (evaluating at $`w = R_0`$ gives $`\frac{|g_c^{(k_0)}(R_0)|}{k_0!} \ge \frac{9}{10} |c| M_\psi(R_0) > 0`$).

4. **Compact square $`S_{R_0} = \{w \in \mathbb{C} : |\operatorname{Re} w| \le R_0,\; |\operatorname{Im} w| \le R_0\}`$:**
   We claim there exist $`K \in \mathbb{Z}_+`$ and $\delta > 0$ such that $`\max_{0 \le k \le K} \frac{|g_c^{(k)}(w)|}{k!} \ge \delta`$ for all $`w \in S_{R_0}`$.
   Indeed, if not, 2D nested square bisection produces a decreasing sequence of subsquares $`B_n \subset S_{R_0}`$ of side length $`2 R_0 / 2^n`$ on each of which no finite $(K, \delta)$ works. By Cauchy completeness, $`\bigcap_n B_n = \{w^\}`$ for some $`w^ \in S_{R_0}`$. By continuity of each $`g_c^{(k)}`$ at $w^$, we obtain $`g_c^{(k)}(w^) = 0`$ for all $k \ge 0$. Since $`g_c`$ is given by a globally convergent power series, the power-series identity theorem implies $`g_c \equiv 0`$, contradicting Step 2.3.

   Finally, on $`S_{R_0}`$, for every $m \ge 1$ we have $m \le m!$ and $m \le 2^m$, hence

$$
\frac{|g_c^{(m)}(w)|}{m!}
\;\le\; \frac{B}{m},
\qquad
B := 4 |c|\, e^{R_0} + \frac{1}{25}\, e^{(2 R_0 + 2)/7}.
$$

   Choosing $`M_1 \in \mathbb{N}`$ with $`M_1 > B/\delta`$ and setting $`m_0 := \max(3, K, M_1 + 1)`$, the bounded $1$-index inequality holds for all $w \in \mathbb{C}$ and all $m \ge 0$.

### Step 3: Unbounded $`l_n`$-Index in Direction $`\mathbf{e}_n`$

Suppose for contradiction that $F$ has bounded $1$-index $`m_0`$ in direction $`\mathbf{e}_n`$. Set $`d := m_0 + 1 \ge 1`$ and $a := 16^d \in \mathbb{C}$. By construction of $h(z)$, $a$ is a zero of $h$ of exact multiplicity $d$:

$$
h^{(k)}(a) = 0 \quad (0 \le k \le m_0),
\qquad
\gamma := \frac{|h^{(d)}(a)|}{d!} > 0.
$$

Choose $N \in \mathbb{N}$ such that $N + 1 > \frac{8 e^{M(a)}}{\gamma}$, and evaluate at $z^{(0)} = (-(N+1), 0, \ldots, 0, a) \in \mathbb{C}^n$, where $c := e^{-(N+1)} \le \frac{1}{N+1} < \frac{\gamma}{8 e^{M(a)}}$.
Then:
- For every $`0 \le k \le m_0`$, $`\frac{|g_c^{(k)}(a)|}{k!} = |c| \frac{|\psi^{(k)}(a)|}{k!} \le 4 |c|\, e^{M(a)}`$.
- For $m = d$, $`\frac{|g_c^{(d)}(a)|}{d!} \ge \gamma - 4 |c|\, e^{M(a)} > 4 |c|\, e^{M(a)}`$.

Hence $`\frac{|g_c^{(d)}(a)|}{d!} > \max_{0 \le k \le m_0} \frac{|g_c^{(k)}(a)|}{k!}`$, contradicting bounded $1$-index $`m_0`$ in direction $`\mathbf{e}_n`$. $\blacksquare$

---

## 4. Lean 4 Formalization & Verification Summary

- **File:** `BanduraSkaskiv2015Problem16.lean` (9,241 lines, pure standalone Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero warnings).
- **Independent Verification Script:** `verify_all.py` (portable Python 3 stdlib-only).

### Main Formalized Theorems

| Lean 4 Theorem | Mathematical Statement |
|---|---|
| `EntireSeries.eq_zero_of_all_deriv_zero` | Power-series identity theorem: if all iterated derivatives of an entire series vanish at $`w_0`$, the series vanishes identically on $\mathbb{C}$. |
| `h_deriv_bound_all` | $\frac{\|h^{(m)}(z)\|}{m!} \le \frac{1}{25 \cdot 2^m} e^{(\|z\| + 2)/7}$ for all $m \in \mathbb{N}$ and $z \in \mathbb{C}$. |
| `gc_exterior_bound` | For $c \neq 0$ and $M(w) \ge \max(2, 2/\|c\|)$, $`\frac{\|g_c^{(m)}(w)\|}{m!} \le \max_{0 \le k \le 3} \frac{\|g_c^{(k)}(w)\|}{k!}`$. |
| `gc_compact_lower_bound` | 2D nested bisection + identity theorem: uniform positive lower bound on $`\max_{0 \le k \le K} \frac{\|g_c^{(k)}(w)\|}{k!}`$ on $`[-R_0, R_0]^2`$. |
| `gc_bounded_index` | For every $c \neq 0$, $`g_c(w) = c\psi(w) + h(w)`$ has bounded $1$-index. |
| `F16_isEntire` | $`F(z_1, \ldots, z_n) = e^{z_1}\psi(z_n) + h(z_n)`$ is entire on $\mathbb{C}^n$ for every $n \ge 2$. |
| `F16_bounded_ej` | For every $j \in \{0, \ldots, n-2\}$, $F$ has bounded $`l_j`$-index ($\le 1$) in direction $`\mathbf{e}_j`$. |
| `F16_slice_bounded_en` | For every fixed $`(z_1, \ldots, z_{n-1}) \in \mathbb{C}^{n-1}`$, $`z_n \mapsto F(z_1, \ldots, z_n)`$ has bounded $`l_n`$-index. |
| `F16_unbounded_en` | $F$ has unbounded $`l_n`$-index in direction $`\mathbf{e}_n`$. |
| `problem16_conjecture4_disproved` | Complete disproof of Problem 16 (Conjecture 4) for every dimension $n \ge 2$. |

### Kernel Axiom Output

All five exported theorems (`problem16_conjecture4_disproved`, `F16_isEntire`, `F16_bounded_ej`, `F16_slice_bounded_en`, `F16_unbounded_en`) depend exclusively on the three standard Lean 4 axioms:

```text
[propext, Classical.choice, Quot.sound]
```
