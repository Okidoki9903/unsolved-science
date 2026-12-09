# FORM-20735: Complete Resolution of Conjecture 3.3.13.2 (Levé & Richomme, WORDS 2013)

## Status

**`SOLVED_PART`** — Complete, unconditional proof and standalone Lean 4 (`v4.36.0`, `Init`-only) formalization of **Conjecture 3.3.13.2** (Levé & Richomme, WORDS 2013) from Jean Néraud, *Ten Conferences WORDS: Open Problems and Conjectures* (`arXiv:1705.04055`, Section 3.3), completely disjoint from Question 3.6.17.2 (PR `#2831`).

---

## 1. Problem Statement & Literature Audit (through December 2026)

### Source Statement
In Jean Néraud, *Ten Conferences WORDS: Open Problems and Conjectures* (`arXiv:1705.04055v1`, Section 3.3 *Quasiperiodicity*), quoting Florence Levé and Gwénaël Richomme, *On Quasiperiodic Morphisms* (WORDS 2013, LNCS 8079, pp. 181–192; `arXiv:1304.6280`, Section 6):

> **Conjecture 3.3.13.2 (Levé & Richomme, WORDS 2013):**
> Let $f$ be a non-erasing morphism prolongable on a letter $a$ (so $f(a) = a s$ with $s \ne \varepsilon$) generating a quasiperiodic infinite word $f^\omega(a)$. If $f(a)$ is not a power of $a$, then $f$ is **weakly quasiperiodic on infinite words** (i.e., there exists a non-quasiperiodic infinite word $\mathbf{w}$ such that $f(\mathbf{w})$ is quasiperiodic).

### Literature Audit
- **Excluded (already resolved in literature or targeted by open PRs):**
  - **Question 3.6.17.2** (Saarela, WORDS 2017): excluded (targeted by open PR `#2831`).
  - **Conjecture 1.3.05.1** (Fraenkel–Simpson Square Conjecture) and **Question 1.3.15.1**: resolved by Brlek & Li (2023).
  - **Conjecture 1.4.09.1** (Kolpakov–Kucherov Runs Conjecture): resolved by Bannai, I, Inenaga, Nakashima, Takeda & Tsuruta (2015/2017).
  - **Question 1.2.05.1** & **Conjecture 1.2.11.1**: already marked solved in `arXiv:1705.04055`.
  - **Question 1.1.13.6** (self-shuffling infinite square-free words): resolved by Charlier–Harju–Karhumäki and Currie–Saari (2014–2015).
  - **Question 1.6.13.10** (additive-cube-free words on $\{0,1,2,3\}$): resolved by Jamet–Rosenfeld / Rao.
- **Status of Conjecture 3.3.13.2:**
  - In `arXiv:1304.6280` (Proposition 6.1), Levé & Richomme proved the result only under two additional restrictions: (1) $f^\omega(a)$ is **not periodic**, and (2) **all letters are growing** ($\lim_{n\to\infty} |f^n(x)| = \infty$ for every letter $x$). They explicitly stated (Section 6): *"It is an open problem to state Proposition 6.1 for arbitrary morphisms generating a quasiperiodic infinite word."*
  - Literature audit through December 2026 confirms that the general conjecture (removing both the all-letters-growing assumption and the aperiodicity assumption) remained open.

---

## 2. Proof Overview

Let $f : \alpha \to \alpha^+$ be a non-erasing morphism prolongable on $a \in \alpha$ ($f(a) = a s$, $s \ne \varepsilon$), with $f(a)$ not a power of $a$, and let $\mathbf{w} = f^\omega(a)$ be quasiperiodic. Because $f$ is non-erasing and prolongable on $a$, we always have $|f^k(a)| \ge k + 1 \to \infty$, **without requiring any other letter to be growing**.

We prove the **strengthened** statement: there exist non-empty finite words $u, v$ such that $u v^\omega$ is **not** quasiperiodic while $f(u v^\omega)$ **is** quasiperiodic (confirming Levé & Richomme's Section 5 observation for all such morphisms).

By Levé–Richomme's Reduction Lemma (`iter_reduction`), if $z = u v^\omega$ is non-quasiperiodic and $f^k(z)$ is quasiperiodic for some $k \ge 1$, then letting $i < k$ be the largest index with $f^i(z)$ non-quasiperiodic gives an ultimately periodic witness $f^i(u) f^i(v)^\omega$ for $f$ itself.

We split into two exhaustive cases:

### Case 1: $\mathbf{w} = f^\omega(a)$ is aperiodic (`case_aperiodic`)
1. Let $q \ne \varepsilon$ be a quasiperiod of $\mathbf{w}$. Since $q$ covers position $0$, $q$ is a prefix of $\mathbf{w}$ and starts with $a$; hence $a$ occurs infinitely often in $\mathbf{w}$ with bounded gaps.
2. Decompose $\mathbf{w}$ into return words to the single letter $a$: $r_t = \mathbf{w}[p_t .. p_{t+1}-1]$, where $0 = p_0 < p_1 < \dots$ are all occurrences of $a$ in $\mathbf{w}$. Since $\mathbf{w}$ is aperiodic, not all $r_t$ are equal (`periodic_of_all_retWord_eq`), so there exists $t$ with $r_2 := r_t \ne r_0 =: r_1$.
3. **Non-quasiperiodicity of $r_1 r_2^\omega$ (`not_qp_ultPer_returns`):** Since $r_1 = a u_1$ and $r_2 = a u_2$ with $a \notin u_1, u_2$ and $r_1 \ne r_2$, any purported quasiperiod $p$ of $r_1 r_2^\omega$ must be a prefix of both $r_1 r_2^\omega$ and $r_2^\omega$, and covering positions $|r_1|-1$ and $|r_1|+|r_2|-1$ forces $|p| \ge \max(|r_1|, |r_2|)$, yielding a contradiction in all three cases $|r_1| = |r_2|$, $|r_1| < |r_2|$, $|r_2| < |r_1|$.
4. **Quasiperiodicity of $f^k(r_1 r_2^\omega)$ (`block_cover`):** Set $k = |q|$ and $g = f^k$. Since $|g(a)| \ge k + 1 > |q|$, $q$ is a prefix of $g(a)$. For every $r \in \{r_1, r_2\}$, $r a$ occurs in $\mathbf{w}$, so $g(r) g(a)$ occurs in $g(\mathbf{w}) = \mathbf{w}$. Every offset $d < |g(r)|$ is covered by an occurrence of $q$ inside $g(r) g(a)$ (at offset $0$ if $d < |q|$, and inherited from $\mathbf{w}$ if $d \ge |q|$). Because every block $g(r_1)$ or $g(r_2)$ in $g(r_1 r_2^\omega) = g(r_1) g(r_2)^\omega$ is followed by $g(r_2)$, which starts with $g(a)$, every position of $g(r_1 r_2^\omega)$ is covered by $q$.

### Case 2: $\mathbf{w} = f^\omega(a)$ is purely periodic (`case_periodic`)
1. Let $m \ge 1$ be the **minimal** positive period of $\mathbf{w}$ (`exists_min_nat`), and let $u = \mathbf{w}[0 .. m-1]$. Since $f(a)$ is a prefix of $\mathbf{w}$ and not a power of $a$, $u$ contains some letter $b \ne a$.
2. **Non-quasiperiodicity of $u a^\omega$ (`not_qp_ultPer_letter`):** Any quasiperiod of $u a^\omega$ must occur inside the tail $a^\omega$ and hence consist solely of $a$'s, so it cannot cover the occurrence of $b \ne a$ in $u$.
3. **Quasiperiodicity of $f^m(u a^\omega)$:** Set $g = f^m$ and $q = g(a)$, so $|q| \ge m + 1 > m$. Since $g(\mathbf{w}) = \mathbf{w}$, we have $g(u)^\omega = \mathbf{w}$, so $|g(u)|$ is a positive period of $\mathbf{w}$. By minimality of $m$ (`minimal_period_dvd`), $|g(u)| = r m$ for some $r \ge 1$. In $g(u a^\omega) = g(u) q^\omega$, every position $n < r m$ is covered by the occurrence of $q$ at offset $\lfloor n/m \rfloor \cdot m$ (since $|q| > m$ and $g(u) q$ agrees with $\mathbf{w}$ shifted by multiples of $m$), and every position $n \ge r m$ is covered by $q^\omega$.

---

## 3. Lean 4 Formalization & Verification

- **File:** `Form20735WordsOpen.lean` (1,340 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports).
- **Main Theorems:**
  - `Form20735.conjecture_3_3_13_2`: Exact statement of Conjecture 3.3.13.2.
  - `Form20735.conjecture_3_3_13_2_ultPer`: Strengthened version producing an explicit non-quasiperiodic ultimately periodic witness $u v^\omega$ ($u, v \ne \varepsilon$).
- **Axiom Audit (`#print axioms`):**
  ```
  'Form20735.conjecture_3_3_13_2' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Form20735.conjecture_3_3_13_2_ultPer' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Independent Python Verification:** `verify_all.py` (stdlib-only) verifies the constructive proof across 9 test cases (periodic/aperiodic, growing/non-growing, binary/ternary, injective/primitive-preserving) and passes all hygiene checks.
