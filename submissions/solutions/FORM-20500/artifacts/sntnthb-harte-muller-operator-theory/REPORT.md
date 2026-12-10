# FORM-20500 Technical Report: Resolution of Questions 7, 8, and 11 from *Several Open Problems in Operator Theory* (2013)

## 1. Source Specification

- **Catalog ID**: `FORM-20500`
- **Paper**: T. Bermúdez, M. González, and J. Pello, *"Several Open Problems in Operator Theory"*, *Extracta Mathematicae*, Vol. 28, No. 2 (2013), pp. 149–156.
- **OpenAlex**: `https://openalex.org/W2403455819` (Diamond Open Access, CC-BY-NC).
- **Direct Open-Access PDF**: `https://dehesa.unex.es/bitstream/10662/10273/4/2605-5686_28_2_149.pdf` (archived locally as `source_paper.pdf`).

The paper records 13 open questions posed during the Open Problems Session of the conference *Operators on Banach Spaces* (Castro Urdiales, June 2013), organized in six sections by José Bonet, Kazimierz Goebel, Robin Harte, Martin Mathieu, Vladimír Müller, and Amir-Bahman Nasseri.

---

## 2. Literature Audit of All 13 Questions (Through December 2026)

A systematic audit was conducted via OpenAlex (including all 4 citing works of `W2403455819` and targeted title/author queries), Crossref, arXiv, and web search through December 2026.

| Question | Author | Topic | Status (Dec 2026) | Our Result |
| :--- | :--- | :--- | :--- | :--- |
| **Q1** | J. Bonet | Non-normable separable Fréchet space $E$: $\exists T \in L(E)$ with $\lambda T$ hypercyclic for all $\lambda \ne 0$? | Open (partial results by Frerick–Peris when $E$ has no continuous norm) | Remains open |
| **Q2** | J. Bonet | Infinite-dimensional subspace $\mathcal{A} \subset L(E)$ of hypercyclic operators | Partial progress (Aloyce–Kumar–Mpimbo, EJMAA 2020) | Remains open in full generality |
| **Q3** | J. Bonet | Which Fréchet spaces possess a chaotic operator? | Open classification problem | Remains open |
| **Q4–Q6** | K. Goebel | Most rotund 2D Banach space $E\sb a \in \mathcal{E}\sb a$ with $\varepsilon\sb 0(E) = a$ (posed 1989) | Open | Remains open |
| **Q7** | **R. Harte** | Equality of $\pi(T)$, $\pi(T\sb Y)$, and $\pi'(T\sb Y)$ for $Y = E\sb X(T)$ | **No prior published resolution found** | **COMPLETELY RESOLVED (NO)** |
| **Q8** | **R. Harte** | Is $\pi(T'\sb Y) = \emptyset$? | **No prior published resolution found** | **COMPLETELY RESOLVED (YES)** |
| **Q9** | R. Harte | Behavior of $\pi(T)$ and $\pi'(T)$ when $Y$ is dense | Open-ended exploratory question | Not a yes/no conjecture |
| **Q10** | M. Mathieu | Spectrally bounded operators on type $\mathrm{II}\sb 1$ von Neumann factors (Mathieu's Conjecture) | Open | Remains open |
| **Q11** | **V. Müller** | Existence of a universal operator for all $m$-isometries | **No prior published resolution found** | **COMPLETELY RESOLVED (NO for $m \ge 2$ on any $K$; NO for $m = 1$ on any separable $K$)** |
| **Q12–Q13** | A.-B. Nasseri | Bounded operator on $\ell^\infty(\mathbb{N})$ with dense range: is it surjective? (MathOverflow 101253) | Previously resolved negatively in the literature via Tauberian operators on $L^1(0,1)$ | Already resolved |

The 2014 follow-up report (*Several Open Problems on Banach Spaces (Castro Urdiales 2014)*, *Extracta Mathematicae* 29(1–2), pp. 53–63) covers the subsequent meeting on interpolation and Banach space constructions and does not resolve Questions 7, 8, or 11.

---

## 3. Verbatim Problem Statements & Complete Mathematical Proofs

### 3.1 Questions 7 and 8 (Robin Harte, Section 3, p. 153)

**Verbatim Statement**:
> Let $X$ be a complex Banach space and let $T \in L(X)$ be a bounded operator. We consider the point spectrum and the surjective spectrum of $T$ which are defined as follows:
> $$\pi(T) = \{\lambda \in \mathbb{C} : \lambda - T \text{ is not injective}\},$$
> $$\pi'(T) = \{\lambda \in \mathbb{C} : \lambda - T \text{ is not surjective}\},$$
> and the subspace
> $$Y := E_X(T) := \sum_{\lambda \in \mathbb{C}} (\lambda - T)^{-\infty}(0) = \bigcup_{0 \ne p \in \mathcal{P}} p(T)^{-1}(0),$$
> where $\mathcal{P}$ is the set of all polynomials.
> The set $Y$ is a linear subspace not necessarily closed but could be dense. Let us denote by $T\sb Y : Y \to Y$ and $T'\sb Y : X/Y \to X/Y$ the restriction and the quotient operator associated to $T$ and $Y$.
>
> **Question 7.** Are the sets $\pi(T)$, $\pi(T\sb Y)$ and $\pi'(T\sb Y)$ equal?
>
> **Question 8.** Is $\pi(T'\sb Y) = \emptyset$?

#### Complete Resolution of Question 7 (Answer: **NO**)

**Theorem 7A (Universal Relations)**. For every linear operator $T : X \to X$ on a vector space $X$ over any field $K$ (and in particular for every $T \in L(X)$ on any complex Banach space $X$):
$$\pi'(T_Y) \subseteq \pi(T_Y) = \pi(T).$$

*Proof*:
1. **$\pi(T) = \pi(T\sb Y)$**: If $\lambda \in \pi(T\sb Y)$, there exists $0 \ne y \in Y \subseteq X$ with $(\lambda - T)y = 0$, so $\lambda \in \pi(T)$. Conversely, if $\lambda \in \pi(T)$, there exists $0 \ne x \in X$ with $(\lambda - T)x = 0$; then $x \in (\lambda - T)^{-1}(0) \subseteq Y$ (using the nonzero polynomial $p(z) = \lambda - z$), so $(\lambda - T\sb Y)x = 0$ and hence $\lambda \in \pi(T\sb Y)$.
2. **$\pi'(T\sb Y) \subseteq \pi(T)$**: Suppose $\lambda \notin \pi(T)$, so $\lambda - T : X \to X$ is injective. Let $y \in Y$, so $p(T)y = 0$ for some nonzero polynomial $p \in \mathcal{P}$. Factoring out all powers of $(\lambda - z)$ via synthetic division yields $k \ge 0$, nonzero $q \in \mathcal{P}$, $s \in \mathcal{P}$, and $r \in K \setminus \{0\}$ such that
   $$p(T) = (\lambda - T)^k q(T), \qquad q(T) = r I + (\lambda - T) s(T).$$
   Since $(\lambda - T)^k$ is injective on $X$ and $(\lambda - T)^k(q(T)y) = p(T)y = 0$, we have $q(T)y = 0$. Hence $r y + (\lambda - T)(s(T)y) = 0$. Setting $w := -r^{-1} s(T)y$, we have $q(T)w = -r^{-1} s(T)(q(T)y) = 0$ (so $w \in Y$) and $(\lambda - T\sb Y)w = y$. Thus $\lambda - T\sb Y$ is surjective, i.e., $\lambda \notin \pi'(T\sb Y)$. $\square$

**Theorem 7B (Counterexample to Equality)**. Let $X = \ell^\infty(\mathbb{N}, \mathbb{C})$ with the supremum norm (a complex Banach space), and let $B \in L(X)$ be the unilateral backward shift $(Bx)\sb n = x\sb {n+1}$ (bounded with $\|B\| = 1$). Then:
- $0 \in \pi(B) = \pi(B\sb Y)$, witnessed by $e\sb 0 = (1, 0, 0, \dots) \ne 0$ with $B e\sb 0 = 0$.
- $0 \notin \pi'(B\sb Y)$: for every $y \in Y = E\sb X(B)$, there is a nonzero polynomial $p \in \mathcal{P}$ with $p(B)y = 0$. Define $z := -S y \in \ell^\infty(\mathbb{N}, \mathbb{C})$ where $(Sy)\sb 0 = 0$ and $(Sy)\sb {n+1} = y\sb n$. Then $(0 - B)z = -B(-Sy) = B S y = y$, and the nonzero polynomial $q(t) := t \cdot p(t)$ satisfies $q(B)z = p(B)(Bz) = p(B)(-y) = -p(B)y = 0$, so $z \in Y$. Hence $0 - B\sb Y : Y \to Y$ is surjective.

Therefore $\pi(B) = \pi(B\sb Y) \ne \pi'(B\sb Y)$, answering Question 7 in the **negative**. (The same proof works verbatim on $\ell^p(\mathbb{N}, \mathbb{C})$ for any $1 \le p \le \infty$ and on $c\sb 0(\mathbb{N}, \mathbb{C})$.) $\square$

#### Complete Resolution of Question 8 (Answer: **YES**)

**Theorem 8**. For every linear operator $T : X \to X$ on a vector space $X$ over any field $K$ (and in particular for every $T \in L(X)$ on any complex Banach space $X$), $\pi(T'\sb Y) = \emptyset$.

Proof: Suppose $\lambda \in \pi(T'\sb Y)$. Then there exists $x + Y \ne 0 + Y$ in $X/Y$ (i.e., $x \notin Y$) such that $(\lambda - T'\sb Y)(x + Y) = 0 + Y$, meaning $(\lambda - T)x \in Y$. By definition of $Y$, there exists a nonzero polynomial $p \in \mathcal{P}$ such that $p(T)((\lambda - T)x) = 0$. Let $q(z) := p(z)(\lambda - z) \in \mathcal{P}$. Since $K[z]$ is an integral domain and both $p$ and $\lambda - z$ are nonzero, $q$ is nonzero, and $q(T)x = p(T)((\lambda - T)x) = 0$. Thus $x \in q(T)^{-1}(0) \subseteq Y$, contradicting $x \notin Y$. Hence $\pi(T'\sb Y) = \emptyset$. $\square$

---

### 3.2 Question 11 (Vladimír Müller, Section 5, pp. 154–155)

**Verbatim Statement**:
> A bounded linear operator $T$ acting on a Hilbert space $X$ is called an $m$-isometry if it satisfies the following identity:
> $$\sum_{k=0}^m (-1)^{m-k} \binom{m}{k} T^{k} T^k = 0,$$
> where $T^\ast $ denotes the adjoint operator of $T$.
>
> **Question 11.** Is there a universal operator for all $m$-isometries? Equivalently, is there an $m$-isometry $A \in L(K)$ such that for any $m$-isometry $T$ on a separable Hilbert space $H$ there exist a subspace $M \subset K$ invariant for $A$ such that $T$ is unitarily equivalent to $A|M$?

#### Complete Resolution of Question 11

Let $\beta\sb m(T) := \sum\sb {k=0}^m (-1)^{m-k} \binom{m}{k} T^{\ast k} T^k$. By Pascal's identity,
$$\beta_{m+1}(T) = T^ \beta_m(T) T - \beta_m(T),$$
so every $m$-isometry is also an $m'$-isometry for all $m' \ge m$. Furthermore, if $T \in L(H)$ is unitarily equivalent to $A|\sb M$ for an $A$-invariant subspace $M \subset K$ (via a linear isometry $U : H \to K$ intertwining $T$ and $A$), then any norm bound $\|Av\|^2 \le M \|v\|^2$ for $A \in L(K)$ transfers to $\|Tx\|^2 \le M \|x\|^2$ for all $x \in H$.

1. **Case $m \ge 3$ (Answer: NO, on ANY Hilbert space $K$, separable or non-separable)**:
   For any $c \in \mathbb{N}$, consider $T\sb c = \begin{pmatrix} 1 & c \\ 0 & 1 \end{pmatrix} \in L(\mathbb{C}^2)$ on the 2-dimensional (hence separable) Hilbert space $\mathbb{C}^2$. Direct calculation gives $T\sb c^k = \begin{pmatrix} 1 & kc \\ 0 & 1 \end{pmatrix}$ and $T\sb c^{\ast k} T\sb c^k = \begin{pmatrix} 1 & kc \\ kc & 1 + k^2 c^2 \end{pmatrix}$, whose entries are quadratic in $k$; hence $\beta\sb 3(T\sb c) = 0$, and by the Pascal recurrence $\beta\sb m(T\sb c) = 0$ for all $m \ge 3$. Yet $\|T\sb c e\sb 2\|^2 = c^2 + 1$ with $\|e\sb 2\|^2 = 1$. Choosing $c > M$ yields $c^2 + 1 > c > M$, contradicting $\|T\sb c e\sb 2\|^2 \le M \|e\sb 2\|^2$.

2. **Case $m \ge 2$, including $m = 2$ (Answer: NO, on ANY Hilbert space $K$, separable or non-separable)**:
   For any $c \in \mathbb{N}$, let $H\sb c = \ell^2\sb {1+cn}(\mathbb{N}, \mathbb{C})$ be the separable weighted Hilbert space with weight $w\sb c(n) = 1 + cn$ and squared norm $\|x\|\sb {H\sb c}^2 = \sum\sb {n=0}^\infty (1 + cn) |x\sb n|^2$ (unitarily equivalent to standard $\ell^2(\mathbb{N})$ via $(Vx)\sb n = \sqrt{1+cn}\, x\sb n$). The unweighted forward shift $(Sx)\sb 0 = 0$, $(Sx)\sb {n+1} = x\sb n$ is bounded on $H\sb c$ with exact adjoint $(S^\ast  y)\sb n = \frac{1 + c(n+1)}{1 + cn} y\sb {n+1}$ and satisfies
   $$(S^{k} S^k x)_n = \frac{1 + c(n+k)}{1 + cn} x_n.$$
   Since $k \mapsto 1 + c(n+k)$ is linear in $k$, $(S^{\ast 2} S^2 - 2 S^\ast  S + I) x = 0$, so $S$ is a $2$-isometry (and hence an $m$-isometry for every $m \ge 2$). At $e\sb 0 = (1, 0, 0, \dots)$, $\|e\sb 0\|\sb {H\sb c}^2 = 1$ and $\|S e\sb 0\|\sb {H\sb c}^2 = 1 + c$. Choosing $c > M$ yields $1 + c > c > M$, contradicting any operator norm bound $M$ of $A \in L(K)$.

3. **Case $m = 1$ (Answer: NO on any separable Hilbert space $K$; YES on a non-separable $K$)**:
   Suppose $A \in L(K)$ is a $1$-isometry ($A^\ast  A = I$) on a **separable** Hilbert space $K$ with countable dense sequence $\{d\sb n\}\sb {n \in \mathbb{N}}$. For each $b \in \{0, 1\}^{\mathbb{N}}$, define the ternary encoding $t(b) = \sum\sb {n=0}^\infty b\sb n 3^{-(n+1)} \in [0, 1/2]$ and the rational Cayley point $\lambda(b) = \frac{1 - t(b)^2}{1 + t(b)^2} + i \frac{2 t(b)}{1 + t(b)^2} \in \mathbb{T}$. Both $b \mapsto t(b)$ and $t \mapsto \lambda(t)$ are injective, and multiplication $T\sb {\lambda(b)}(z) = \lambda(b) z$ on $\mathbb{C}$ is a $1$-isometry. Universality of $A$ yields unit vectors $v\sb b \in K$ with $A v\sb b = \lambda(b) v\sb b$. Since $A$ is an isometry, $\langle v\sb b, v\sb {b'} \rangle = \langle A v\sb b, A v\sb {b'} \rangle = \lambda(b)\overline{\lambda(b')} \langle v\sb b, v\sb {b'} \rangle$, forcing $\langle v\sb b, v\sb {b'} \rangle = 0$ and hence $\|v\sb b - v\sb {b'}\|^2 = 2$ for $b \ne b'$. Choosing $f(b) \in \mathbb{N}$ with $\|v\sb b - d\sb {f(b)}\|^2 < 1/2$, the parallelogram law yields $\|v\sb b - v\sb {b'}\|^2 \le 2(\|v\sb b - d\sb n\|^2 + \|d\sb n - v\sb {b'}\|^2) < 2$ if $f(b) = f(b') = n$, so $f : \{0, 1\}^{\mathbb{N}} \to \mathbb{N}$ is injective, contradicting Cantor's diagonal theorem. (Conversely, if $K$ is allowed to be non-separable, taking the Hilbert direct sum of a set of representatives of all unitary equivalence classes of isometries on separable Hilbert spaces yields a bounded universal $1$-isometry on $K$ because all $1$-isometries have norm $\le 1$.) $\square$

---

## 4. Machine-Checked Lean 4 Formalization & Axiom Audit

Both standalone Lean 4 files compile cleanly under `elan run leanprover/lean4:v4.36.0 lean <File>.lean` with **exit code 0**, **zero external imports (`Init`-only)**, **zero warnings**, and **only standard axioms**:

### `HarteSpectralProblems.lean` (1,587 lines)
```text
'HarteSpectralProblems.harte_q7_pi_eq_pi_restriction' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarteSpectralProblems.harte_q7_pi'_restriction_subset_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarteSpectralProblems.LInf.harte_q7_answer_no' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarteSpectralProblems.harte_q8_pi_quotient_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `MullerUniversalMIsometry.lean` (2,616 lines)
```text
'MullerUniversalMIsometry.muller_q11_no_universal_ge_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'MullerUniversalMIsometry.WeightedL2.shift_two_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'MullerUniversalMIsometry.WeightedL2.muller_q11_no_universal_ge_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MullerUniversalMIsometry.muller_q11_no_separable_universal_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent Python Verification (`verify_all.py`, 237 lines, stdlib-only)
Executed via `python verify_all.py`: exit code 0, `[ALL CHECKS PASSED]`.
