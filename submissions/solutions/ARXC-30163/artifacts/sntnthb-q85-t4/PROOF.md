# Resolution of Section 8, Question 8.5 ($t = 4$) of arXiv:1603.00329v2 (`ARXC-30163`)

## Problem Statement & Literature Context

**Source:** Josep Freixas, Marc Freixas, and Sascha Kurz, *"Characterization of threshold functions: state of the art, some new contributions and open problems"*, arXiv:1603.00329v2 (published as *"On the characterization of weighted simple games"*, *Theory and Decision* 83(4): 469–498, 2017).

**Open Problem Resolved (Section 8, Question 8.5 for $t = 4$):**
> For which values of $t$ does a sequence $G_k$ of complete simple games with $t$ types of voters exist such that $G_k$ is $k$-trade robust but not $(k+1)$-trade robust for all $k \ge 2$?

**Prior Status:**
- For $t = 1$: every simple game is symmetric and hence weighted.
- For $t = 2$: Theorem 5.8 (Section 5.2 of arXiv:1603.00329v2) proves that every $2$-trade robust (even $2$-invariant trade robust) complete simple game is weighted; no such sequence exists.
- For $t \ge 5$: resolved affirmatively in open PR #2641 (excluded from this work).
- For $t = 4$: **genuinely open** in the published/arXiv literature through December 2026 and not covered by any excluded PR (#2162, #2641, #2663, #3972). Moreover, in Table 3 of Section 8, the column $t = 4$ had `?` entries for $r \ge 3$ regarding whether any finite $m$ suffices for $m$-trade robustness to imply weightedness.
- For $t = 3$: remains open (equivalent to Question 8.1 / Question 8.5 for $t = 3$).

---

## Main Theorem

> **Theorem (`ThresholdFunctionsQ85T4.question_8_5_t4_resolved`).**
> For every integer $k \ge 2$, there exists a concrete complete simple game $G_k = (N_k, \mathcal{W}_k)$ with **exactly $t = 4$ equivalence classes of voters** ($N_0 \succ N_1 \succ N_2 \succ N_3$ under Isbell's desirability preorder) such that:
> 1. $G_k$ is **$k$-trade robust** (no coalition-level trading transform of length $1 \le j \le k$ converts $j$ winning coalitions into $j$ losing coalitions);
> 2. $G_k$ is **not $(k+1)$-trade robust** (there exists an explicit coalition-level trading transform of length $k+1$ converting $k+1$ winning coalitions into $k+1$ losing coalitions);
> 3. Consequently, $G_k$ is **not weighted**.

In particular, Question 8.5 has an **affirmative answer for $t = 4$**, and no finite $m$ suffices for $m$-trade robustness to imply weightedness for complete simple games with $t = 4$ types of voters (resolving the asymptotic trade-robustness behavior of column $t = 4$ in Table 3).

---

## Construction & Proof Overview

### Hyperplane-Perturbation Architecture

For any four positive class sizes $\overline{n} = (n_1, n_2, n_3, n_4)$, strictly decreasing positive weights $w_1 > w_2 > w_3 > w_4 > 0$, quota $q > 0$, and boundary winning subset $W_0 \subseteq H \cap \Lambda(\overline{n})$ where

$$
H = \{ x \in \mathbb{Z}_{\ge 0}^4 : w \cdot x = q \}, \qquad \Lambda(\overline{n}) = \{ x \in \mathbb{Z}_{\ge 0}^4 : x \le \overline{n} \},
$$

define the game $G$ on $N = N_0 \sqcup N_1 \sqcup N_2 \sqcup N_3$ ($\lvert N_r \rvert = n_{r+1}$) by declaring a coalition $S \subseteq N$ with type vector $x(S) \in \Lambda(\overline{n})$ winning iff
$$w \cdot x(S) > q \quad \text{or} \quad x(S) \in W_0.$$

Three structural properties hold automatically:
1. **Completeness & Monotonicity:** Because $w_1 > w_2 > w_3 > w_4 > 0$, adding a player or swapping a player from class $r+1$ to class $r$ strictly increases $w \cdot x(S)$, sending any coalition with $w \cdot x \ge q$ to $w \cdot x > q$ (winning).
2. **Hyperplane Localization of Trades:** If $\langle X_1, \dots, X_j \mid Y_1, \dots, Y_j \rangle$ is any coalition-level $j$-trade with $X_i \in \mathcal{W}$ and $Y_i \notin \mathcal{W}$, double-counting yields $\sum_{i=1}^j w \cdot x(X_i) = \sum_{i=1}^j w \cdot x(Y_i)$. Since $w \cdot x(X_i) \ge q$ and $w \cdot x(Y_i) \le q$ for every $i$, we must have $w \cdot x(X_i) = w \cdot x(Y_i) = q$ for all $i$, so every $x(X_i) \in W_0$ and every $x(Y_i) \in (H \cap \Lambda(\overline{n})) \setminus W_0$.
3. **Exact 4 Voter Types:** Any three boundary-winning shift witnesses $x^{(r)} \in W_0$ ($r \in \{0, 1, 2\}$) with $x_r^{(r)} \ge 1$ and $x_{r+1}^{(r)} < n_{r+1}$ immediately refute desirability of class $r+1$ over class $r$ (since shifting a player from $r$ to $r+1$ lowers weight to $q - (w_r - w_{r+1}) < q$). By transitivity of desirability, $N_0 \succ N_1 \succ N_2 \succ N_3$ strictly.

### 1. The Infinite Closed-Form Family for $k \ge 3$ ($m = k + 1 \ge 4$)

For any integer $m \ge 4$, define:

$$
s(m) = \begin{cases} 1 & \text{if } 3 \nmid m, \\ m - 4 & \text{if } 3 \mid m, \end{cases} \qquad M(m) = m + s(m) - 1.
$$

Set the class sizes, weights, and quota to:
$$\overline{n} = (m - 2,\; m - 1,\; m - 1,\; M), \qquad q = (m - 2)(m - 1) M,$$
$$w_1 = (m - 1) M, \quad w_2 = (m - 2) M, \quad w_3 = (m - 2) M - s(m - 3), \quad w_4 = (m - 1)(m - 3).$$

Notice that $w_1 > w_2 > w_3 > w_4 > 0$ for every $m \ge 4$, since $w_1 - w_2 = M$, $w_2 - w_3 = s(m-3)$, $w_3 - w_4 = M$, and $w_4 = (m-1)(m-3)$; moreover, $s(m)$ is chosen so that
$$\gcd(s, M) = 1 \qquad \text{and} \qquad \gcd(m - 3, M) = 1$$
for every $m \ge 4$.

**Exact 5-Point Hyperplane Characterization (`hyperplane_eq_five`):**
Reducing $w \cdot x = q$ modulo $M$ and using $m - 1 = M - s$ yields $M \mid s(m - 3)(x_3 + x_4)$. By Gauss's lemma, $M \mid (x_3 + x_4)$. Since $0 \le x_3 + x_4 \le (m - 1) + M < 2M$, either $x_3 + x_4 = 0$ or $x_3 + x_4 = M$. Solving both linear equations after dividing by $M$ proves that $H \cap \Lambda(\overline{n})$ consists of **exact 5 points** (an embedded 3D lattice bipyramid):

$$
W_0 = \{ v_1 = (1, 0, 0, M),\; v_2 = (0, m - 1, 0, 0),\; v_3 = (0, 0, m - 1, s) \},
$$

$$
L_0 = \{ u_1 = (0, 1, 1, M - 1),\; u_2 = (m - 2, 0, 0, 0) \}.
$$

- **$(m - 1)$-Trade Robustness (`paramsGe4_kTradeRobust`):** Any $j$-trade ($j \ge 1$) must satisfy $a_1 v_1 + a_2 v_2 + a_3 v_3 = b_1 u_1 + b_2 u_2$ with $a_1 + a_2 + a_3 = b_1 + b_2 = j$. Coordinates 1, 2, 3 give $a_1 = (m - 2) b_2$, $(m - 1) a_2 = b_1$, $(m - 1) a_3 = b_1$, whence $a_2 = a_3$, $(m - 3) b_2 = (m - 3) a_2 \implies b_2 = a_2$, and $j = m a_2 \ge m$.
- **Explicit Coalition-Level $m$-Trade (`paramsGe4_not_mTradeRobust`):** The relation $(m - 2) v_1 + v_2 + v_3 = (m - 1) u_1 + u_2$ is realized explicitly on $N = N_0 \sqcup N_1 \sqcup N_2 \sqcup N_3$ (without invoking Lemma 4.1):
  - $X_i = \{i\} \cup N_3$ for $0 \le i < m - 2$ (type $v_1$), $X_{m-2} = N_1$ (type $v_2$), $X_{m-1} = N_2 \cup \{0, \dots, s - 1\} \subseteq N_2 \cup N_3$ (type $v_3$);
  - $Y_i = \{n_1 + i,\; n_1 + n_2 + i\} \cup (N_3 \setminus \{s + i\})$ for $0 \le i < m - 1$ (type $u_1$, valid since $M - s = m - 1$), $Y_{m-1} = N_0$ (type $u_2$).
- **Smallest new $3$-trade robust non-weighted example ($k = 3, m = 4$):** $\overline{n} = (2, 3, 3, 4)$ ($N = 12$ voters), $w = (12, 8, 7, 3)$, $q = 24$.

### 2. Base Case $k = 2$ ($m = 3$)

For $k = 2$, we use $\overline{n} = (2, 3, 3, 3)$ ($N = 11$ voters), $w = (15, 11, 6, 1)$, $q = 33$, where $H \cap \Lambda(\overline{n})$ consists of **exact 4 points**:
$$W_0 = \{ (0, 3, 0, 0),\; (1, 0, 3, 0),\; (2, 0, 0, 3) \}, \qquad L_0 = \{ (1, 1, 1, 1) \}.$$
Every $j$-trade ($j \ge 1$) satisfies $3 a_1 = j$, forcing $j \ge 3$ (hence $2$-trade robust), while $(0, 3, 0, 0) + (1, 0, 3, 0) + (2, 0, 0, 3) = 3 \cdot (1, 1, 1, 1)$ is realized by an explicit coalition-level $3$-trade on all $11$ players.

---

## Formalization & Verification Summary

### Lean 4 Formalization (`Question8_5_T4.lean`)
- **Compiler:** Lean `v4.36.0` (`Init`-only, zero external imports, zero custom axioms, zero metaprogramming, zero warnings, exit code `0`).
- **Line count:** 2,253 lines.
- **Main Theorems & Verified Axiom Footprints:**

| Theorem | Role | Axiom Footprint |
| --- | --- | --- |
| `ThresholdFunctionsQ85T4.question_8_5_t4_resolved` | Full resolution of Question 8.5 for $t = 4$ ($\forall k \ge 2$) | `[propext, Classical.choice, Quot.sound]` |
| `ThresholdFunctionsQ85T4.paramsGe4_kTradeRobust` | $(m-1)$-trade robustness for all $m \ge 4$ | `[propext, Classical.choice, Quot.sound]` |
| `ThresholdFunctionsQ85T4.paramsGe4_not_mTradeRobust` | Explicit coalition-level $m$-trade for all $m \ge 4$ | `[propext, Classical.choice, Quot.sound]` |
| `ThresholdFunctionsQ85T4.paramsGe4_exactVoterTypes` | Exact $t = 4$ strict desirability classes for all $m \ge 4$ | `[propext, Classical.choice, Quot.sound]` |
| `ThresholdFunctionsQ85T4.paramsK2_2TradeRobust` | $2$-trade robustness for $k = 2$ ($N = 11, t = 4$) | `[propext, Classical.choice, Quot.sound]` |
| `ThresholdFunctionsQ85T4.paramsK2_not_3TradeRobust` | Explicit coalition-level $3$-trade for $k = 2$ | `[propext, Classical.choice, Quot.sound]` |

### Independent Python Verification (`verify_all.py`)
- Pure stdlib-only script verifying static Lean audit (0 imports, 0 custom axioms, 0 banned tokens), the base case $k = 2$ (including exhaustive 2-trade check over all winning/losing type pairs), and all instances $k = 3, \dots, 35$ ($m = 4, \dots, 36$) of the infinite family.

---

## Files in Workspace

- [Question8_5_T4.lean](Question8_5_T4.lean) — Standalone pure Lean 4 (`v4.36.0`) formalization.
- [verify_all.py](verify_all.py) — Portable stdlib-only independent verification script.
- [REPORT.md](REPORT.md) — This report.
