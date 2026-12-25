# FORM-20646 Technical Report: Noncompletability of $\mathbf{CFM}$ and Density of Finite Fuzzy Metric Spaces

## 1. Source Specification & Verbatim Problem Statements

- **Source:** A. Savchenko and M. Zarichnyi, *Open problems in the theory of fuzzy metric spaces*, **Matematychni Studii** **43**(1) (2015), 110–112, DOI: `10.15330/ms.43.1.110-112` (Open Access PDF: `http://matstud.org.ua/texts/2015/43_1/110-112.pdf`).
- **Setting (Definitions 1 & 2, pp. 110–111):** George–Veeramani fuzzy metric spaces $(X, M, \ast )$, where $\ast $ is a continuous $t$-norm on $[0, 1]$, $M : X^2 \times (0, \infty) \to (0, 1]$ satisfies $M(x, y, t) > 0$, $M(x, y, t) = 1 \iff x = y$, symmetry, $M(x, y, t) \ast  M(y, z, s) \le M(x, z, t + s)$, and continuity of $M(x, y, -) : (0, \infty) \to [0, 1]$. Given the Hausdorff fuzzy metric $M\sb H$ of Rodríguez-López & Romaguera (2004), the fuzzy Gromov–Hausdorff distance on the set $\mathbf{CFM}$ of isometry classes of compact fuzzy metric spaces is
  

$$
M\sb {GH}((X\sb 1, M\sb 1, *), (X\sb 2, M\sb 2, *), t) = \sup\{ M\sb H(F\sb 1(X\sb 1), F\sb 2(X\sb 2), t) \mid F\sb i : X\sb i \to Z \text{ isometric embedding into } Z \}.
$$

### Verbatim Targeted Problems (p. 111)

1. **Completability Conjecture (p. 111, immediately following Question 1):**
   > "One can also conjecture that the fuzzy metric space $\mathbf{CFM}$ is completable (note that there are noncompletable fuzzy metric spaces [3]) and the elements of its completion can be naturally described as complete separable fuzzy metric spaces."
2. **Question 2 (p. 111):**
   > "Question 2. Is the space of finite fuzzy metric spaces dense in $\mathbf{CFM}$?"
   > "Similar questions can be formulated for some classes of fuzzy metric spaces, e.g., for stationary fuzzy metric spaces. Recall that a fuzzy metric space is called stationary if its fuzzy metric does not depend on $t$."

### Explicit Disjointness from PR #2364

- **Question 1** ("Is the space $\mathbf{CFM}$ separable?") is already addressed by PR `#2364` ("Nonseparability of fuzzy Gromov–Hausdorff spaces") and is **strictly excluded** from this work.
- Both problems resolved here—(i) **noncompletability** of $\mathbf{CFM}$ and (ii) **density of finite fuzzy metric spaces** in $\mathbf{CFM}$ (and its stationary subclass)—are mathematically independent of separability: indeed, $\mathbf{CFM}$ is nonseparable even though finite fuzzy metric spaces are dense in $\mathbf{CFM}$, because the subspace of finite (even two-point) fuzzy metric spaces is itself nonseparable.
- **Remaining open problems in the paper:** Question 3 (separability and completability of compact fuzzy mm-spaces under the fuzzy Gromov–Prokhorov distance $M\sb {GP}$) and the open modeling question on fuzzy analogues of the Kantorovich and Gromov $\square\sb \lambda$-metrics.

## 2. Literature Audit (through December 2026)

- **OpenAlex citation check (`W2472528716`, `10.15330/ms.43.1.110-112`):** Only 2 citing works exist through December 2026: *Compact ultrapseudometrics and inverse systems* (2022, `10.31471/2304-7399-2022-17(64)-65-74`) and a 60th-birthday survey for M. Zarichnyi (2019, `10.30970/vmm.2018.86.005-038`). Neither resolves the Completability Conjecture or Question 2.
- **Web & OpenAlex search for fuzzy Gromov–Hausdorff completeness/density:** Macario & Sanchis (Fuzzy Sets and Systems 2014, `10.1016/j.fss.2014.06.016`; and 2025, `10.1016/j.fss.2025.109630`) study **non-Archimedean Kramosil–Michálek** fuzzy metric spaces (left-continuous with $M(x,y,t) \ast  M(y,z,t) \le M(x,z,t)$), not George–Veeramani fuzzy metric spaces where continuity of $M(x, y, -)$ on $(0, \infty)$ is mandatory and creates the exact noncompletability obstruction proved here.
- **Conclusion:** Zero prior proof or disproof of either the Completability Conjecture or Question 2 exists in the literature through December 2026.

## 3. Mathematical Proofs

### Theorem 1 (Disproof of the Completability Conjecture for $\mathbf{CFM}$)

**Statement (`FuzzyGH.CFM_not_completable`):** For every continuous $t$-norm $\ast $, there does **not** exist any complete George–Veeramani fuzzy metric space $(Y, M\sb Y, \ast )$ and any map $\Phi : \mathbf{CFM} \to Y$ such that $M\sb Y(\Phi(X\sb 1), \Phi(X\sb 2), t) = M\sb {GH}(X\sb 1, X\sb 2, t)$ for all $X\sb 1, X\sb 2 \in \mathbf{CFM}$ and $t > 0$. In particular, $(\mathbf{CFM}, M\sb {GH}, \ast )$ is **not completable**.

**Proof:**
1. **Rational level separation:** Since $1 \ast  1 = 1$ and $\ast $ is continuous at $(1, 1)$, there exists $\delta > 0$ such that $x \ast  x > 1/2$ for all $x \in (1 - \delta, 1] \cap [0, 1]$. By density of $\mathbb{Q}$ in $\mathbb{R}$, pick rationals $0 < \alpha < \gamma < \beta < 1$ with $\gamma > \max(0, 1 - \delta)$ and $\alpha < \min(\gamma, 1/2)$. Then $\alpha < 1/2 < \gamma \ast  \gamma$.
2. **Two-point sequence $(X\sb n)$ and one-point space $P$:** Choose $N\sb 0 \ge 4$ with $1/N\sb 0 < 1 - \beta$ (so $\beta < 1 - 1/n$ and $2/n \le 1 - 1/n$ for all $n \ge N\sb 0$). For $n \ge N\sb 0$, let $f\sb n : (0, \infty) \to [\alpha, \beta]$ be the continuous piecewise-linear ramp equal to $\alpha$ on $(0, 1 - 1/n]$, linear on $[1 - 1/n, 1]$, and equal to $\beta$ on $[1, \infty)$. Let $X\sb n = (\{a\sb n, b\sb n\}, M\sb n, \ast )$ with $M\sb n(a\sb n, b\sb n, t) = f\sb n(t)$, and let $P = (\{p\}, 1, \ast )$ be the one-point space.
3. **$(X\sb n)$ is $M\sb {GH}$-Cauchy:** For $N\sb 0 \le n \le m$, define the continuous ramp $g\sb n$ transitioning from $\alpha$ on $(0, 1/n]$ to $1 - 1/n$ on $[2/n, \infty)$. Observe that $f\sb m(s) \le f\sb n(s)$ and $f\sb n(s) \le f\sb m(s + 1/n)$ for all $s > 0$. Define a 4-point space $Z\sb {n, m} = \{a\sb n, b\sb n, a\sb m, b\sb m\}$ with
   - $M(a\sb n, b\sb n, s) = f\sb n(s)$, $M(a\sb m, b\sb m, s) = f\sb m(s)$,
   - $M(a\sb n, a\sb m, s) = M(b\sb n, b\sb m, s) = g\sb n(s)$,
   - $M(a\sb n, b\sb m, s) = M(b\sb n, a\sb m, s) = f\sb n(s)$.
   Since $x \ast  y \le \min(x, y)$ for every $t$-norm $\ast $, all 64 triangle inequalities reduce to monotonicity of $f\sb n, f\sb m, g\sb n$ plus:
   - $\min(f\sb n(u), g\sb n(v)) \le f\sb m(u + v)$ (if $v \le 1/n$, $g\sb n(v) = \alpha \le f\sb m$; if $v \ge 1/n$, $f\sb n(u) \le f\sb m(u + 1/n) \le f\sb m(u + v)$),
   - $\min(f\sb n(u), f\sb n(v)) \le g\sb n(u + v)$ (if $u + v \le 2/n$, then $u < 2/n \le 1 - 1/n$ so $f\sb n(u) = \alpha \le g\sb n$; if $u + v \ge 2/n$, $g\sb n(u + v) = 1 - 1/n > \beta \ge f\sb n(u)$).
   Hence $M\sb {GH}(X\sb n, X\sb m, t) \ge M\sb H(X\sb n, X\sb m, t) \ge g\sb n(t) = 1 - 1/n$ whenever $t \ge 2/n$. Thus $(X\sb n)$ is $M\sb {GH}$-Cauchy.
4. **Jump separation of $M\sb {GH}(X\sb n, P, t)$ across $t = 1/2$:**
   - Lower bound at $t = 1/2$: Define a 3-point space $Z'\sb n = \{a\sb n, b\sb n, p\}$ with $M(a\sb n, b\sb n, s) = f\sb n(s)$ and $M(a\sb n, p, s) = M(b\sb n, p, s) = f\sb n(2s)$. Since $\min(2u, 2v) \le u + v$, $Z'\sb n$ is a valid George–Veeramani fuzzy metric space for every continuous $t$-norm $\ast $, giving $M\sb {GH}(X\sb n, P, t) \ge f\sb n(2t)$. At $t = 1/2$, $M\sb {GH}(X\sb n, P, 1/2) \ge f\sb n(1) = \beta$ for all $n \ge N\sb 0$.
   - Upper bound for $t < 1/2$: For any ambient space $Z$ with isometric embeddings $F\sb 1 : X\sb n \to Z$, $F\sb 2 : P \to Z$, let $c = M\sb H(F\sb 1(X\sb n), F\sb 2(P), t)$. Then $c \le M\sb Z(F\sb 1(a\sb n), F\sb 2(p), t)$ and $c \le M\sb Z(F\sb 2(p), F\sb 1(b\sb n), t)$, so
     

$$
c * c \le M\sb Z(F\sb 1(a\sb n), F\sb 2(p), t) * M\sb Z(F\sb 2(p), F\sb 1(b\sb n), t) \le M\sb Z(F\sb 1(a\sb n), F\sb 1(b\sb n), 2t) = f\sb n(2t).
$$

     For any fixed $t \in (0, 1/2)$ and all $n$ with $2t \le 1 - 1/n$, we have $f\sb n(2t) = \alpha < \gamma \ast  \gamma$, which by monotonicity of $\ast $ forces $c \le \gamma$. Taking the supremum over $Z$ yields $M\sb {GH}(X\sb n, P, t) \le \gamma$.
5. **Contradiction:** If $\Phi : \mathbf{CFM} \to Y$ is an $M\sb {GH}$-preserving embedding into a complete George–Veeramani space $(Y, M\sb Y, \ast )$, then $(\Phi(X\sb n))$ is Cauchy in $Y$, hence converges to some $y\sb \infty \in Y$. By continuity of $M\sb Y(\cdot, \Phi(P), t)$ along convergent sequences (proved via triangle inequality + continuity of $M\sb Y(y\sb \infty, \Phi(P), -)$ and $\ast $), we obtain $M\sb Y(y\sb \infty, \Phi(P), 1/2) \ge \beta$ and $M\sb Y(y\sb \infty, \Phi(P), t') \le \gamma$ for all $t' \in (0, 1/2)$. This contradicts continuity of $M\sb Y(y\sb \infty, \Phi(P), -)$ at $t = 1/2$ with $\varepsilon = \beta - \gamma > 0$. $\square$

### Theorem 2 (Affirmative Resolution of Question 2)

**Statement (`FuzzyGH.finite_fms_dense_in_CFM`, `FuzzyGH.finite_fms_seq_dense_in_CFM`):** For every continuous $t$-norm $\ast $, the subspace of finite fuzzy metric spaces is dense in $\mathbf{CFM}$ (both topologically and sequentially), and the subspace of finite stationary fuzzy metric spaces is dense in the space of compact stationary fuzzy metric spaces.

**Proof:**
Given any nonempty compact $(X, M, \ast ) \in \mathbf{CFM}$, any $r \in (0, 1)$, and any $t > 0$, set $r' = r / 2 \in (0, 1)$. By George & Veeramani (1994), Theorem 3.1 (proved formally as `FuzzyMetricSpace.openBall_isOpen`), every open ball $B(x, r', t) = \{y \in X \mid M(x, y, t) > 1 - r'\}$ is open in $\tau\sb M$. Since $\{B(x, r', t)\}\sb {x \in X}$ covers the compact space $X$, it possesses a finite subcover $\{B(c, r', t)\}\sb {c \in L}$ for a nonempty finite list $L \subseteq X$. Equipping $F = L$ with the restricted fuzzy metric $M|\sb F$ yields a finite compact fuzzy metric space (which is stationary whenever $X$ is stationary). Embedding $X$ and $F$ isometrically into $Z = X$ via $\mathrm{id}\sb X$ and the inclusion $\iota : F \hookrightarrow X$ gives

$$
M\sb {GH}(X, F, t) \ge M\sb H(X, F, t) = \min\Big(\inf\sb {x \in X} \sup\sb {c \in F} M(x, c, t), \; 1\Big) \ge 1 - r' > 1 - r.
$$

Taking $r\sb n = 1/(n+2)$ and $t\sb n = 1/(n+1)$ and using monotonicity of $M$ in $t$ yields a single sequence $(F\sb n)$ of finite subspaces with $\lim\sb {n \to \infty} M\sb {GH}(X, F\sb n, t) = 1$ for all $t > 0$. $\square$

## 4. Formal Verification & Axiom Audit

- **Lean file:** `FuzzyGromovHausdorff.lean` (2,897 lines, `Init`-only, zero external imports, zero warnings).
- **Compiler:** Lean `v4.36.0` (`elan run leanprover/lean4:v4.36.0 lean FuzzyGromovHausdorff.lean` — exit code 0).
- **Axiom record (`#print axioms`):**
  ```text
  'FuzzyGH.finite_fms_dense_in_CFM' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FuzzyGH.finite_fms_seq_dense_in_CFM' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FuzzyGH.CFM_not_completable' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Independent Python verifier:** `verify_all.py` (Python 3 stdlib `fractions.Fraction`, exit code 0).
