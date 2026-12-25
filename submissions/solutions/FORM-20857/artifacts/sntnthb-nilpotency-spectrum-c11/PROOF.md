# Technical Report: Refutation of Conjecture 11 (`c:nilindex`) of arXiv:2610.22248

## 1. Problem Specification

We consider **Conjecture 11 (Spectrum of nilpotency indices, `\label{c:nilindex}`)** from:

> I. Kaygorodov, C. Martín González, and A. Viruel,
> *"Evolution algebras: a survey of results and a list of open problems"*,
> `arXiv:2610.22248` (October 2026; numbered Conjecture 9 in v1 and Conjecture 11 in v2).

**Conjecture 11 (`c:nilindex`).**
Let $K$ be an infinite field. An $n$-dimensional nilpotent evolution $K$-algebra of nilpotency index $k + 1$ exists if and only if either $k = 2^a$ with $0 \le a \le n - 1$, or $k$ has at least two non-zero binary digits and $\lfloor \log_2 k \rfloor + s_2(k) \le n - 1$, where $s_2(k)$ is the number of non-zero binary digits of $k$.

Recall that for a commutative algebra $A$, the lower powers are defined by
$$A^1 = A, \qquad A^m = \sum_{i + j = m} A^i A^j \quad (m \ge 2),$$
and $A$ is nilpotent of nilpotency index $k + 1$ if $A^k \neq 0$ and $A^{k+1} = 0$.

## 2. Resolution Summary

**Status:** **REFUTED COMPLETELY** (disproved in every dimension $n \ge 11$ over every field $K$ of arbitrary characteristic, including every infinite field and every finite field).

The "only if" direction of Conjecture 11 is **false**:
- At $n = 11$, there exists a strictly upper triangular evolution algebra $E_{11}(K)$ with structure constants in $\{-1, 0, 1\}$ whose nilpotency index is $64 = 63 + 1$ over every field $K$.
- Here $k = 63 = (111111)_2$ is not a power of $2$, $\lfloor \log_2 63 \rfloor = 5$, and $s_2(63) = 6$, so
  $$\lfloor \log_2 63 \rfloor + s_2(63) = 5 + 6 = 11 > 10 = 11 - 1.$$
- Iterated doubling produces counterexamples $E_n(K)$ of nilpotency index $63 \cdot 2^{n - 11} + 1$ in **every dimension $n \ge 11$**, where $\lfloor \log_2 k \rfloor + s_2(k) = n > n - 1$.

## 3. Mathematical Mechanism: The Binary-Disjoint Tripling Gadget

Why does Conjecture 11 fail?

Consider the candidate dimension cost function predicted by Conjecture 11:
$$g(k) = \begin{cases} a + 1 & \text{if } k = 2^a, \\ \lfloor \log_2 k \rfloor + s_2(k) + 1 & \text{if } s_2(k) \ge 2. \end{cases}$$
Suppose an $n$-dimensional nilpotent evolution algebra $A$ achieves nilpotency index $m + 1$ via a cancellation pair $(u, v)$ producing a final basis vector $x$ at degree $m$ (so $u^2 = x$, $v^2 = -x$, $u \cdot (u + v) = x \in A^m$, and $(u + v)^2 = 0$).

We can apply a **tripling gadget** $m \mapsto 3m$ at a cost of only **3 additional dimensions** ($y_1, y_2, y_3$):
- Modify the final pair to $u^2 = x + y_1$, $v^2 = -x - y_1$ (preserving $(u + v)^2 = 0$, while injecting $x + y_1$ into $A^m$).
- Set $x^2 = y_1 + y_2$, $y_1^2 = y_3$, $y_2^2 = -y_3$, $y_3^2 = 0$.
- Then $(x + y_1)^2 = (y_1 + y_2) + y_3 \in A^{2m}$, and $(x + y_1) \cdot (y_1 + y_2 + y_3) = y_1^2 = y_3 \in A^{3m}$, while $(y_1 + y_2 + y_3)^2 = y_3 - y_3 = 0$ kills $A^{3m + 1}$.

Now compare the cost $+3$ of $m \mapsto 3m$ with the jump $g(3m) - g(m)$:
- If $m$ has no adjacent $1$-bits in binary, then $m$ and $2m$ have **disjoint binary supports**, so $s_2(3m) = s_2(m + 2m) = 2 s_2(m)$ and $\lfloor \log_2(3m) \rfloor = \lfloor \log_2 m \rfloor + 1$.
- Hence $g(3m) - g(m) = 1 + s_2(m)$.
- For $m = 5 = (101)_2$ ($s_2 = 2$), $g(15) - g(5) = 3$, tying the gadget cost ($n = 8, k = 15$).
- For $m = 21 = (10101)_2$ ($s_2 = 3$, realized in $g(21) = 8$ dimensions), $g(63) - g(21) = 4 > 3$, yielding $k = 63 = 3 \cdot 21$ in $8 + 3 = 11 < 12 = g(63)$ dimensions!

Remarkably, the same mechanism yields an **unbounded gap** between $g(k)$ and the true minimal dimension: for $m_r = (4^r - 1)/3 = (1010\dots 101)_2$ ($s_2(m_r) = r$, $g(m_r) = 3r - 1$), applying $m \mapsto 3m$ gives $k = 4^r - 1$ with $g(4^r - 1) = 4r$ in dimension $3r + 2$, a gap of $r - 2 \to \infty$ as $r \to \infty$.

## 4. Explicit Construction and Proof for $E_{11}(K)$

Let $K$ be any commutative ring with $1 \neq 0$ (in particular, any field of any characteristic). Let $E_{11}(K) = K^{11}$ with standard natural basis $e_0, \dots, e_{10}$ ($e_i e_j = 0$ for $i \neq j$) and structure equations:

| Basis vector | Square $e_i^2$ |
| :--- | :--- |
| $e_0$ | $e_1$ |
| $e_1$ | $e_2 + e_3$ |
| $e_2$ | $e_4 + e_5$ |
| $e_3$ | $-e_5$ |
| $e_4$ | $e_5 + e_6$ |
| $e_5$ | $e_7 + e_8$ |
| $e_6$ | $-e_7 - e_8$ |
| $e_7$ | $e_8 + e_9$ |
| $e_8$ | $e_{10}$ |
| $e_9$ | $-e_{10}$ |
| $e_{10}$ | $0$ |

Equivalently, for $u, v \in K^{11}$, the product $w = u \cdot v$ has coordinates:
- $w_0 = 0$, $w_1 = u_0 v_0$, $w_2 = w_3 = u_1 v_1$, $w_4 = u_2 v_2$,
- $w_5 = u_2 v_2 - u_3 v_3 + u_4 v_4$, $w_6 = u_4 v_4$,
- $w_7 = u_5 v_5 - u_6 v_6$, $w_8 = u_5 v_5 - u_6 v_6 + u_7 v_7$, $w_9 = u_7 v_7$,
- $w_{10} = u_8 v_8 - u_9 v_9$.

### 4.1 Proof of $A^{63} \neq 0$ (8-Step Explicit Witness)

We directly exhibit $-e_{10} \in A^{63}$:
1. $w_2 := e_0 \cdot e_0 = e_1 \in A^2$.
2. $w_4 := w_2 \cdot w_2 = e_2 + e_3 \in A^4$.
3. $w_5 := e_3 \cdot w_4 = -e_5 \in A^5$.
4. $w_8 := w_4 \cdot w_4 = e_4 \in A^8$.
5. $w_{16} := w_8 \cdot w_8 = e_5 + e_6 \in A^{16}$.
6. $w_{21} := w_5 \cdot w_{16} = -(e_7 + e_8) \in A^{21}$.
7. $w_{42} := w_{21} \cdot w_{21} = e_8 + e_9 + e_{10} \in A^{42}$.
8. $w_{63} := w_{21} \cdot w_{42} = -e_{10} \in A^{63}$.

Since $-1 \neq 0$ in any field $K$ (including $\operatorname{char}(K) = 2$, where $-1 = 1 \neq 0$), we have $-e_{10} \neq 0$, hence $A^{63} \neq 0$.

### 4.2 Proof of $A^{64} = 0$ (9-Condition Linear Invariant)

Define the family of $K$-subspaces $\operatorname{Inv}_{11}(m) \subseteq K^{11}$ by the linear conditions:
- $m \ge 2 \implies v_0 = 0 \text{ and } v_2 = v_3$,
- $m \ge 3 \implies v_1 = 0$,
- $m \ge 5 \implies v_2 = v_3 = 0$,
- $m \ge 6 \implies v_5 = v_6$,
- $m \ge 9 \implies v_4 = 0$,
- $m \ge 17 \implies v_5 = v_6 = 0$,
- $m \ge 22 \implies v_7 = 0 \text{ and } v_8 = v_9$,
- $m \ge 43 \implies v_8 = v_9 = 0$,
- $m \ge 64 \implies v_{10} = 0$.

Each condition is homogeneous linear, so $`\operatorname{Inv}_{11}(m)`$ is a $K$-subspace for every $m$, and $`\operatorname{Inv}_{11}(1) = K^{11}`$. By direct case analysis on $i + j \ge t$ for each threshold $t \in \{2, 3, 5, 6, 9, 17, 22, 43, 64\}$, if $`u \in \operatorname{Inv}_{11}(i)`$ and $`v \in \operatorname{Inv}_{11}(j)`$ ($i, j \ge 1$), then $`u \cdot v \in \operatorname{Inv}_{11}(i + j)`$. For example, at $t = 64$: either $i \ge 43$ or $j \ge 43$ (making $u_8 = u_9 = 0$ or $v_8 = v_9 = 0$), or $i, j \le 42$ which forces $i \ge 22$ and $j \ge 22$, hence $u_8 = u_9$ and $v_8 = v_9$, giving $`w_{10} = u_8 v_8 - u_9 v_9 = 0`$.

By induction on the definition of lower powers, $A^m \subseteq \operatorname{Inv}_{11}(m)$ for all $m \ge 1$. At $m = 64$, every coordinate vanishes, so $A^{64} = 0$.

### 4.3 General Doubling Lemma and All Dimensions $n \ge 11$

Given any $(n+1)$-dimensional evolution algebra $A$ over a field $K$ with $A^{k+1} = 0$ ($k \ge 1$) and $c e_n \in A^k$ ($c \neq 0$, $e_n^2 = 0$), extending $A$ to dimension $n + 2$ by setting $e_n^2 = e_{n+1}$ and $e_{n+1}^2 = 0$ yields an evolution algebra $B$ with:
- $c^2 e_{n+1} \in B^{2k}$ (and $c^2 \neq 0$ since $K$ is a field),
- $B^{2k + 1} = 0$ (verified via the invariant: $\pi(v) \in A^m$ for $m \le k$, $\pi(v) = 0$ for $m \ge k + 1$, and $v = 0$ for $m \ge 2k + 1$, where $\pi : K^{n+2} \to K^{n+1}$ drops the last coordinate).

Iterating $d = n - 11$ times on $E_{11}(K)$ yields $E_n(K)$ of nilpotency index $63 \cdot 2^{n - 11} + 1$ for every $n \ge 11$.

## 5. Lean 4 Formalization Audit

- **File:** `NilpotencySpectrumCounterexample.lean` (1262 lines)
- **Toolchain:** `leanprover/lean4:v4.36.0` (`Init`-only, zero external imports)
- **Main Verified Theorems:**
  - `EvolutionNilpotencySpectrum.conjecture11_false_dim11`
  - `EvolutionNilpotencySpectrum.conjecture11_false_all_dim_ge_11`
  - `EvolutionNilpotencySpectrum.conjecture11_refuted`
- **Axioms (`#print axioms`):** `[propext, Classical.choice, Quot.sound]` only (zero custom axioms).
- **Independent Python Verification (`verify_all.py`):** Exact computation of $A^1, \dots, A^{64}$ over $\mathbb{Q}$ and $\mathbb{F}_p$ ($p \in \{2, 3, 5, 7, 11, 1000000007\}$), explicit witness check, doubling family $n = 11, 12, 13, 14$, and full static deliverable audit — `ALL CHECKS PASSED`.
