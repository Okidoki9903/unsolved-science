# Disproof of Problem 11 (Conjecture 3) from Bandura & Skaskiv (2015)

## 1. Source Problem & Strict Disjointness

- **Source Paper:** A. I. Bandura and O. B. Skaskiv, *Open problems for entire functions of bounded index in direction*, *Matematychni Studii* **43**(1), 2015, pp. 103–109, DOI: `10.15330/ms.43.1.103-109` (`FORM-20199`).
- **Target Problem:** **Problem 11 (Conjecture 3)** (p. 107).
- **Strict Disjointness:** This resolution targets **Problem 11** exclusively and is strictly disjoint from Problems 8, 9, 10, and 12.

### Verbatim Statement (Bandura & Skaskiv 2015, p. 107)

> **Problem 11 ([1]).** Is Conjecture 3 true?
>
> **Conjecture 3.** Let $`\{\mathbf{b}_1, \ldots, \mathbf{b}_n\}`$ be a basis in $`\mathbb{C}^n`$ and let $F(z)$, $`z \in \mathbb{C}^n`$, be an entire function of bounded $L$-index in every direction $`\mathbf{b}_i \in \mathbb{C}^n`$, $`L \in Q^n_{\mathbf{b}_i}`$, $i \in \{1, 2, \ldots, n\}$. Then the function $F(z)$ is of bounded $L$-index in any direction $`\mathbf{b} = \lambda_1 \mathbf{b}_1 + \ldots + \lambda_n \mathbf{b}_n`$, where $`\lambda_i \in \mathbb{C}`$ (at least one $`\lambda_i \neq 0`$).

Recall the definition of bounded $L$-index in direction $`\mathbf{b} \in \mathbb{C}^n \setminus \{0\}`$ (p. 103, inequality (1)): an entire function $`F : \mathbb{C}^n \to \mathbb{C}`$ has bounded $L$-index in direction $`\mathbf{b}`$ (for a positive continuous function $`L : \mathbb{C}^n \to \mathbb{R}_+`$) if there exists $`m_0 \in \mathbb{Z}_+`$ such that for all $`m \in \mathbb{Z}_+`$ and all $`z \in \mathbb{C}^n`$,
$$
\frac{1}{m!\, L^m(z)} \left|\frac{\partial^m F(z)}{\partial \mathbf{b}^m}\right|
\;\le\;
\max_{0 \le k \le m_0} \frac{1}{k!\, L^k(z)} \left|\frac{\partial^k F(z)}{\partial \mathbf{b}^k}\right|,
$$
where $`\frac{\partial^m F(z)}{\partial \mathbf{b}^m} = \left.\frac{d^m}{dt^m} F(z + t\mathbf{b})\right|_{t=0}`$. The class $`Q^n_{\mathbf{b}}`$ consists of positive continuous functions $L$ satisfying $`\lambda_{1,\mathbf{b}}(\eta) = \inf_{z \in \mathbb{C}^n} \inf_{|t| \le \eta/L(z)} \frac{L(z+t\mathbf{b})}{L(z)} > 0`$ and $`\lambda_{2,\mathbf{b}}(\eta) = \sup_{z \in \mathbb{C}^n} \sup_{|t| \le \eta/L(z)} \frac{L(z+t\mathbf{b})}{L(z)} < \infty`$ for all $\eta \ge 0$; in particular, the constant function $L \equiv 1$ belongs to $`Q^n_{\mathbf{b}}`$ for every direction $`\mathbf{b}`$.

### Literature Audit (through December 2026)

- Checked O. B. Skaskiv's progress survey (*Mat. Stud.* **49**(1), 2018, pp. 109–112), A. I. Bandura (*Mat. Stud.* **45**(2), 2016, pp. 149–158), and subsequent literature through December 2026.
- Problem 11 (Conjecture 3) was **not** resolved in the 2018 survey or in subsequent papers. In particular, it remained open whether bounded $L$-index in all basis directions $`\{\mathbf{b}_1, \dots, \mathbf{b}_n\}`$ implies bounded $L$-index in every nonzero linear combination $`\mathbf{b} = \sum \lambda_i \mathbf{b}_i`$.

---

## 2. Main Result: Complete Disproof

**Answer to Problem 11:** **NO — Conjecture 3 is FALSE** (already in $`\mathbb{C}^2`$ with the standard basis and constant weight $L \equiv 1$, and trivially in every $`\mathbb{C}^n`$ for $n \ge 2$ by taking $`F(z_1, z_2, \dots, z_n) = F(z_1, z_2)`$).

### Explicit Counterexample in $`\mathbb{C}^2`$

Take the standard basis $`\mathbf{e}_1 = (1, 0)`$, $`\mathbf{e}_2 = (0, 1)`$ of $`\mathbb{C}^2`$, the constant weight $`L(z_1, z_2) \equiv 1 \in Q^2_{\mathbf{e}_1} \cap Q^2_{\mathbf{e}_2}`$, and the entire function
$$
F(z_1, z_2) \;=\; \phi(z_1) + h(z_1) - \phi(z_2),
$$
where:
1. $`\phi(z) = e^{z} + e^{-z} + e^{iz} + e^{-iz}`$, whose derivative is
   $$
   \psi(z) := \phi'(z) = e^{z} - e^{-z} + i e^{iz} - i e^{-iz},
   $$
   satisfying $`\psi^{(4)}(z) = \psi(z)`$ for all $z \in \mathbb{C}$.
2. $h(z)$ is the entire canonical product of genus $0$ (order $0$)
   $$
   h(z) \;=\; \frac{1}{25} \prod_{k=1}^{\infty} \left(1 - \frac{z}{16^k}\right)^k.
   $$

### Proof Outline

1. **Key Estimates for $\psi$:**
   From the exact linear identities
   $$
   \begin{aligned}
   \psi + \psi' + \psi'' + \psi''' &= 4 e^{z}, &
   -\psi + \psi' - \psi'' + \psi''' &= 4 e^{-z}, \\
   -i\psi - \psi' + i\psi'' + \psi''' &= 4 e^{iz}, &
   i\psi - \psi' - i\psi'' + \psi''' &= 4 e^{-iz},
   \end{aligned}
   $$
   and $1 + 1 + 2 + 6 = 10$, letting $`M_\psi(z) := \max_{0 \le k \le 3} \frac{|\psi^{(k)}(z)|}{k!}`$, we obtain for every $z \in \mathbb{C}$:
   $$
   4 e^{\max(|\operatorname{Re} z|,\, |\operatorname{Im} z|)} \;\le\; 10\, M_\psi(z)
   \quad\Longrightarrow\quad
   M_\psi(z) \;\ge\; \frac{2}{5}\, e^{\max(|\operatorname{Re} z|,\, |\operatorname{Im} z|)}.
   $$
   Moreover, since $`\psi^{(4)} = \psi`$, for every $m \ge 4$ writing $m = 4q + r$ ($q \ge 1$, $0 \le r \le 3$) gives $m! \ge 4 \cdot r!$, hence
   $$
   \frac{|\psi^{(m)}(z)|}{m!} \;\le\; \frac{1}{4}\, M_\psi(z) \qquad (\forall m \ge 4,\; z \in \mathbb{C}).
   $$

2. **Key Derivative Estimate for $h$:**
   The Taylor coefficients $`a_n`$ of $`h(z) = \sum_{n=0}^{\infty} a_n z^n`$ are dominated term-by-term by those of
   $$
   Q(r) = \prod_{k=1}^{\infty} \left(1 + \frac{r}{16^k}\right)^k \;\le\; \exp\!\left(r \sum_{k=1}^{\infty} \frac{k}{16^k}\right) = e^{(16/225) r} \;\le\; e^{r/7}.
   $$
   Explicitly, $`|a_n| \le \frac{1}{25} \frac{(1/7)^n}{n!}`$ for all $n \ge 0$. Consequently, for all $m \ge 0$ and $z \in \mathbb{C}$, using $|z| \le \sqrt{2}\max(|\operatorname{Re} z|, |\operatorname{Im} z|) \le 2 M(z)$ and $`(m+1)/2^{m+1} \le 1/2`$:
   $$
   \frac{|h^{(m+1)}(z)|}{m!}
   \;\le\; \frac{1}{25} \sum_{j=0}^{\infty} \frac{(m+1+j)!}{m!\, j!}\, \frac{(1/7)^{m+1+j}}{(m+1+j)!}\, |z|^j
   \;\le\; \frac{1}{25} \cdot \frac{m+1}{7^{m+1}}\, e^{|z|/7}
   \;\le\; \frac{1}{25}\, e^{\max(|\operatorname{Re} z|,\, |\operatorname{Im} z|)}
   \;\le\; \frac{1}{10}\, M_\psi(z).
   $$

3. **Bounded $1$-Index in Direction $`\mathbf{e}_1 = (1, 0)`$ (index $\le 4$):**
   For $m \ge 1$, $`\frac{\partial^m F}{\partial \mathbf{e}_1^m}(z_1, z_2) = \psi^{(m-1)}(z_1) + h^{(m)}(z_1)`$.
   Let $`k_0 \in \{0, 1, 2, 3\}`$ attain $`M_\psi(z_1) = \frac{|\psi^{(k_0)}(z_1)|}{k_0!}`$. For any $m = j + 1 \ge 5$ ($j \ge 4$):
   $$
   \frac{|\psi^{(j)}(z_1) + h^{(j+1)}(z_1)|}{(j+1)!}
   \;\le\; \frac{1}{j+1}\left(\frac{1}{4} + \frac{1}{10}\right) M_\psi(z_1)
   \;=\; \frac{7}{20(j+1)}\, M_\psi(z_1)
   \;\le\; \frac{9}{10(k_0+1)}\, M_\psi(z_1)
   \;\le\; \frac{|\psi^{(k_0)}(z_1) + h^{(k_0+1)}(z_1)|}{(k_0+1)!},
   $$
   since $`j + 1 \ge 5 > 4 \ge k_0 + 1`$ and $`k_0 + 1 \in \{1, 2, 3, 4\}`$. Hence $F$ has bounded $1$-index $\le 4$ in direction $`\mathbf{e}_1`$.

4. **Bounded $1$-Index in Direction $`\mathbf{e}_2 = (0, 1)`$ (index $\le 4$):**
   For $m \ge 1$, $`\frac{\partial^m F}{\partial \mathbf{e}_2^m}(z_1, z_2) = -\psi^{(m-1)}(z_2)`$. For $m = j + 1 \ge 5$ ($j \ge 4$) and $`k_0 \in \{0, 1, 2, 3\}`$ attaining $`M_\psi(z_2)`$:
   $$
   \frac{|\psi^{(j)}(z_2)|}{(j+1)!}
   \;\le\; \frac{1}{4(j+1)}\, M_\psi(z_2)
   \;\le\; \frac{1}{k_0+1}\, M_\psi(z_2)
   \;=\; \frac{|\psi^{(k_0)}(z_2)|}{(k_0+1)!}.
   $$
   Hence $F$ has bounded $1$-index $\le 4$ in direction $`\mathbf{e}_2`$.

5. **Unbounded $1$-Index in Direction $`\mathbf{b} = (1, 1) = \mathbf{e}_1 + \mathbf{e}_2`$:**
   Along the diagonal line $t \mapsto (t, t)$, the two $\phi$ terms cancel identically:
   $$
   F(t, t) \;=\; \phi(t) + h(t) - \phi(t) \;=\; h(t).
   $$
   For every integer $d \ge 1$, we factor out the $d$-th term of the infinite product:
   $$
   h(t) \;=\; \frac{1}{25} \left(-\frac{1}{16^d}\right)^d (t - 16^d)^d \, R_d(t),
   \qquad R_d(t) := \prod_{\substack{k \ge 1 \\ k \neq d}} \left(1 - \frac{t}{16^k}\right)^k.
   $$
   At $`t = 16^d`$, each factor with $k < d$ satisfies $`|1 - 16^{d-k}| \ge 15 \ge 1`$, while for $k > d$, $`|1 - 16^{d-k}| = 1 - 16^{-(k-d)} \ge \exp(-2 \cdot 16^{-(k-d)})`$, giving the explicit nonzero lower bound
   $$
   |R_d(16^d)| \;\ge\; \exp\!\left(-2 \sum_{j=1}^{\infty} \frac{d + j}{16^j}\right) \;\ge\; e^{-2(d+1)} \;>\; 0.
   $$
   Therefore $h$ has a zero of exact multiplicity $d$ at $`t = 16^d`$:
   $$
   \frac{\partial^k F}{\partial \mathbf{b}^k}(16^d, 16^d) = h^{(k)}(16^d) = 0 \quad (0 \le k < d),
   \qquad
   \frac{\partial^d F}{\partial \mathbf{b}^d}(16^d, 16^d) = h^{(d)}(16^d) \neq 0.
   $$
   For any candidate index bound $`m_0 \in \mathbb{Z}_+`$, taking $`d = m_0 + 1`$, $`z = (16^{m_0+1}, 16^{m_0+1})`$, and $`m = m_0 + 1`$ makes the right-hand side of inequality (1) equal to $0$ while the left-hand side is strictly positive, a contradiction. Thus $F$ does **not** have bounded $1$-index in direction $`\mathbf{b} = \mathbf{e}_1 + \mathbf{e}_2`$.

---

## 3. Lean 4 Formalization (`BanduraSkaskiv2015Problem11.lean`)

The entire disproof is formalized from first principles in standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, **7,510 lines**):

- **Foundations built from scratch:**
  - Combinatorics (`fact`, `binom`, `binom_fact`, `nat_le_two_pow`).
  - Exact rational field `Q` (`Quotient PreQ.setoid`).
  - Cauchy-complete ordered real field `R` (`Quotient CauSeq.setoid`), monotone bounded convergence, and `R.sqrt` via bisection.
  - Complex numbers `C` with Euclidean modulus `C.cabs z = R.sqrt (normSq z)`, triangle inequality, multiplicativity, and completeness.
  - Complex differentiation (`HasCDerivAt`), iterated derivatives (`HasIterCDeriv`), global entire power series differentiation (`EntireSeries`), `cexp`/`rexp`, `phi`/`psi` bounds, and the canonical product `hFunc` with exact zero-multiplicity factorization.
- **Exact formalization of Problem 11 (Conjecture 3):**
  - `IsEntireC2`, `IsBasisC2`, `InClassQ`, `HasBoundedLIndexInDir`.
  - `isBasisC2_e1_e2`, `inClassQ_Lconst`.
  - `Fcounter_isEntire`
  - `Fcounter_bounded_e1`
  - `Fcounter_bounded_e2`
  - `Fcounter_unbounded_diag`
  - `problem11_conjecture3_disproved`
- **Verification Output (`lean BanduraSkaskiv2015Problem11.lean`):**
  - Exit code: `0` (zero errors, zero warnings).
  - `#print axioms` output:
    - `'BanduraSkaskiv2015P11.problem11_conjecture3_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]`
    - `'BanduraSkaskiv2015P11.Fcounter_isEntire' depends on axioms: [propext, Classical.choice, Quot.sound]`
    - `'BanduraSkaskiv2015P11.Fcounter_bounded_e1' depends on axioms: [propext, Classical.choice, Quot.sound]`
    - `'BanduraSkaskiv2015P11.Fcounter_bounded_e2' depends on axioms: [propext, Classical.choice, Quot.sound]`
    - `'BanduraSkaskiv2015P11.Fcounter_unbounded_diag' depends on axioms: [propext, Classical.choice, Quot.sound]`

---

## 4. Independent Python Verification (`verify_all.py`)

A portable stdlib-only verification script (`verify_all.py`) independently validates:
1. Exact rational inequalities (`fractions.Fraction`) used throughout the proof.
2. Exact recovery identities for $`4e^{wz}`$ and the lower/tail bounds for $\psi$ on 81 grid points in $\mathbb{C}$.
3. Exact `Fraction` coefficient domination $`|a_n| \le \frac{1}{25}\frac{(1/7)^n}{n!}`$ for the truncated product $`h_K(z)`$ up to degree 21.
4. Bounded $1$-index $\le 4$ of $F$ along $`\mathbf{e}_1`$ and $`\mathbf{e}_2`$ on 72 grid points in $`\mathbb{C}^2`$.
5. Exact zero multiplicities $d = 1, \dots, 5$ of $`h_K(t) = F(t, t)`$ at $`t = 16^d`$ and the lower bound $`|R_d(16^d)| \ge e^{-2(d+1)}`$.
6. Static hygiene audit of `BanduraSkaskiv2015Problem11.lean` (0 external imports, 0 custom axioms, 0 banned tokens).

Running `python verify_all.py` exits with code `0` (`ALL CHECKS PASSED.`).
