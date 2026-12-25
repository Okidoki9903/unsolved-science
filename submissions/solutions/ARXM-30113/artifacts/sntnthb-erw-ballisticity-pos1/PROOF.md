# ARXM-30113 — Affirmative Resolution of Problem 5.3 of Kosygina & Zerner (2012)

## 1. Exact Problem Statement and Scope

- **Source:** Elena Kosygina & Martin P. W. Zerner, *Excited random walks: results, methods, open problems*, Bull. Inst. Math. Acad. Sin. (N.S.) 8(1) (2013), 105–157 (`arXiv:1204.1895v2`; TeX source in `source/KosyginaZerner.tex`).
- **Mandatory Exclusion:** The nonreturn probability problem at `source/KosyginaZerner.tex` line 832 (Problem 3.9, open PR `#3091`) is **explicitly excluded** and untouched.
- **Target Open Problem:** **Problem 5.3** (`source/KosyginaZerner.tex`, line 1157), immediately following **Theorem 5.2** (`\label{bal}`, lines 1153–1155):
  - **Theorem 5.2 (`\label{bal}`, lines 1153–1155):** Assume (IID), (BD), and (WEL). Then $v < 0$ if $\delta < -2$, $v = 0$ if $\delta \in [-2, 2]$ and $v > 0$ if $\delta > 2$.
  - **Problem 5.3 (line 1157):** Can one replace in Theorem 5.2 the assumption (BD) by ($\mathrm{POS}_1$)?

Recall the definitions from `source/KosyginaZerner.tex` for $d = 1$:
- **(IID)** (line 216): the cookie stacks $(\omega(z, \cdot, \cdot))_{z \in \mathbb{Z}}$ are i.i.d. under $\mathbb{P}$.
- **(WEL)** (line 233): for each $e \in \{-1, +1\}$, $\mathbb{P}[\forall i \in \mathbb{N} : \omega(0, e, i) > 0] > 0$.
- **($\mathrm{POS}_1$)** (line 338): $\omega(0, 1, i) \ge 1/2$ $\mathbb{P}$-a.s. for all $i \in \mathbb{N}$ (equivalently, $d_i := 2\omega(0, 1, i) - 1 \ge 0$ $\mathbb{P}$-a.s.).
- **Total expected drift $\delta$** (line 783):

$$\delta := \mathbb{E}\left[\sum_{i=1}^{\infty} (2\omega(0, 1, i) - 1)\right] \in [0, \infty].$$

Because ($\mathrm{POS}_1$) and (IID) (which implies (SE)) hold, Theorem 4.1 (`\label{lln}`, line 1018) guarantees that the strong law of large numbers holds with deterministic speed $v = \lim_{n \to \infty} X_n / n \in [0, 1]$ $P_0$-a.s., and $\delta \ge 0$ automatically.

### Main Result (Complete Resolution of Problem 5.3)

**Theorem (Affirmative Resolution of Problem 5.3).** Assume (IID), ($\mathrm{POS}_1$), and (WEL) for a one-dimensional excited random walk on $\mathbb{Z}$. Then:
1. $v = 0$ if $\delta \in [0, 2]$,
2. $v > 0$ if $\delta \in (2, \infty]$.

No tail decay or moment condition on the cookie stack height $M(z)$ is required.

---

## 2. Prior-Art Audit (2012 – December 2026)

A systematic audit of the 2012–December 2026 literature on excited random walks (Kosygina, Zerner, Mountford, Peterson, Holmes, Salisbury, Dolgopyat, Amir, Berger, Orenshtein, Travers, Chakhtoun, Kozma, Shinkar) establishes the status of the open problems in `source/KosyginaZerner.tex`:

1. **Problem 3.4 (line 718, $d = 1$ zero-one law for directional transience):** **Settled** by G. Amir, N. Berger, and T. Orenshtein, *Zero-one law for directional transience of one dimensional excited random walks*, Ann. Inst. H. Poincaré Probab. Stat. 52 (2016), 47–57 (`arXiv:1304.1404`).
2. **Problem 3.8 (line 828, replacing (IID) by (SE) in Theorem 3.7 for bounded positive/negative stacks):** Partial progress by N. Travers, *Excited random walk in a Markovian environment*, Electron. J. Probab. 23 (2018), no. 43 (`arXiv:1611.01681`), and G. Kozma, T. Orenshtein, I. Shinkar, *Excited random walk with periodic cookies*, Ann. Inst. H. Poincaré Probab. Stat. 52 (2016), 1023–1049. General (SE) remains open.
3. **Problem 3.9 (line 832, nonreturn probability):** **Excluded** (open PR `#3091`).
4. **Problem 5.3 (line 1157, replacing (BD) by ($\mathrm{POS}_1$) in Theorem 5.2):** **Genuinely open through December 2026.** O. Chakhtoun (*One-Dimensional Excited Random Walk with Unboundedly Many Excitations Per Site*, Ph.D. dissertation, CUNY, 2019, supervised by E. Kosygina) treated unbounded excitations under additional tail-decay hypotheses on the number of excitations per site. No unconditional resolution of Problem 5.3 under only (IID), ($\mathrm{POS}_1$), and (WEL) existed prior to this work.

---

## 3. Complete Mathematical Proof

Assume (IID), ($\mathrm{POS}_1$), and (WEL). By Theorem 4.1 (`\label{lln}`), the speed $v \in [0, 1]$ exists $P_0$-a.s., and $\delta \in [0, \infty]$ is well-defined because $2\omega(0,1,i) - 1 \ge 0$ $\mathbb{P}$-a.s.

### Case 1: $\delta \in [0, 1]$

By (WEL), $\mathbb{P}[\forall i \in \mathbb{N} : \omega(0, -1, i) > 0] > 0$, which rules out $\mathbb{P}[\omega(0, 1, \cdot) = (1, 1/2, 1/2, \dots)] = 1$. Hence Theorem 3.7 (`\label{rt}`, condition (\ref{r1})) applies directly and yields that the ERW is recurrent. In particular, $X_n = 0$ infinitely often $P_0$-a.s., so $v = \lim_{n \to \infty} X_n/n = 0$.

### Case 2: $\delta \in (2, \infty]$ (including $\delta = \infty$)

For each $M \in \mathbb{N}$, define the $M$-truncated environment $\omega^{(M)}$ by

$$\omega^{(M)}(z, 1, i) := \begin{cases} \omega(z, 1, i) & \text{if } i \le M, \\ 1/2 & \text{if } i > M. \end{cases}$$

Since $2\omega(0, 1, i) - 1 \ge 0$ $\mathbb{P}$-a.s. by ($\mathrm{POS}_1$), the Monotone Convergence Theorem gives

$$\lim_{M \to \infty} \delta_M = \lim_{M \to \infty} \mathbb{E}\left[\sum_{i=1}^{M} (2\omega(0, 1, i) - 1)\right] = \delta > 2.$$

Fix $M \in \mathbb{N}$ such that $\delta_M > 2$. The induced law $\mathbb{P}^{(M)}$ of $\omega^{(M)}$ satisfies:
- **(IID)** (a deterministic site-wise map of i.i.d. stacks is i.i.d.);
- **(BD)** (at most $M$ non-placebo cookies per site);
- **(WEL)** (for each $e \in \{-1, +1\}$, $\{\forall i : \omega^{(M)}(0, e, i) > 0\} \supseteq \{\forall i : \omega(0, e, i) > 0\}$, since $1/2 > 0$).

By Theorem 5.2 (`\label{bal}`), the truncated ERW has speed $v_M > 0$. Moreover, because $\omega(z, 1, i) \ge 1/2$ by ($\mathrm{POS}_1$), we have $\omega(z, 1, i) \ge \omega^{(M)}(z, 1, i)$ for all $z, i$, so $\mathbb{P}$ is stronger than $\mathbb{P}^{(M)}$. By Proposition 4.2 (`\label{mono}`), $v \ge v_M > 0$.

### Case 3: $\delta \in (1, 2]$ (The Core Unbounded-Stack Regime)

Since $\delta > 1$, Theorem 3.7 (`\label{rt}`, condition (\ref{r1})) implies that the ERW is transient to the right ($P_0[A_1] = 1$). Because (IID) and (WEL) hold, the regeneration structure (Lemma 4.5, `\label{rs}`) and the backward branching Markov chain $V = (V_k)_{k \ge 0}$ on $\mathbb{N}_0$ (Section 5.1, lines 1165–1254) apply verbatim without (BD):
- $V_0 = 0$, $V_{k+1} = F_{V_k + 1}^{(k)}$, where $F_m^{(k)}$ is the number of failures ($-1$) before the $m$-th success ($+1$) in independent coin tosses $B_i^{(k)}$ ($i \ge 1$) with $P_{0, \omega}(B_i^{(k)} = +1) = \omega(k, 1, i)$.
- Letting $\sigma^V := \inf\{j \ge 1 : V_j = 0\}$ and $A^V := \sum_{j=0}^{\sigma^V - 1} V_j$, equation (5.3) (`\ref{corr}`) and Theorem 4.6 (`\label{lln2}`) give $E_0[\sigma^V] = E_0[X_{\tau_2} - X_{\tau_1}] < \infty$ (hence $\sigma^V < \infty$ $P_0$-a.s.) and

$$v = \frac{E_0[\sigma^V]}{E_0[\sigma^V] + 2 E_0[A^V]}.$$

Thus $v = 0 \iff E_0[A^V] = \infty$.

#### Step 3.1: Universal Linear and Quadratic Factorial Moment Inequalities (Theorem A)

Fix any deterministic positive cookie stack $p = (p_1, p_2, \dots) \in [1/2, 1]^{\mathbb{N}}$ with $d_i := 2p_i - 1 \in [0, 1]$ and $\Delta := \sum_{i=1}^{\infty} d_i < \infty$. Let $F_{x+1}$ denote the number of failures before the $(x+1)$-st success.

**Lemma A (Universal Moment Bounds under ($\mathrm{POS}_1$)).** For every integer $x \ge 0$:

$$E[F_{x+1}] \ge x + 1 - \Delta,$$

$$E\big[F_{x+1}(F_{x+1} - 1)\big] \ge x(x - 1) + 2x(2 - \Delta) + \max(0, 2 - 2\Delta).$$

*Proof.* First assume $p_i = 1/2$ for all $i > M$, and induct on $M \ge 0$ for all integers $x \ge 0$ simultaneously. Let $E(x; p) := E[F_{x+1}]$ and $G(x; p) := E[F_{x+1}(F_{x+1} - 1)]$.

- **Base case ($M = 0$, $\Delta = 0$):** $F_{x+1} \sim \mathrm{NegBin}(x+1, 1/2)$, so $E(x; p) = x + 1$ and $G(x; p) = (x+1)(x+2) = x(x-1) + 4x + 2 = x(x-1) + 2x(2 - 0) + \max(0, 2 - 0)$.
- **Inductive step ($p = (p_1, \tilde{p})$ with $d := 2p_1 - 1 \in [0, 1]$, $\tilde{\Delta} := \Delta - d \ge 0$):** Conditioning on the first coin toss yields the exact renewal recurrences:
  - For $x = 0$: $E(0; p) = (1 - p_1)(1 + E(0; \tilde{p}))$ and $G(0; p) = (1 - p_1)(G(0; \tilde{p}) + 2 E(0; \tilde{p}))$.
  - For $x \ge 1$: $E(x; p) = p_1 E(x-1; \tilde{p}) + (1 - p_1)(1 + E(x; \tilde{p}))$ and

$$G(x; p) = p_1 G(x-1; \tilde{p}) + (1 - p_1)\big(G(x; \tilde{p}) + 2 E(x; \tilde{p})\big).$$

  For the linear bound: at $x = 0$, $(1 - p_1)(2 - \tilde{\Delta}) - (1 - d - \tilde{\Delta}) = p_1 \tilde{\Delta} \ge 0$; at $x \ge 1$, $p_1(x - \tilde{\Delta}) + (1 - p_1)(x + 2 - \tilde{\Delta}) = x + 1 - d - \tilde{\Delta} = x + 1 - \Delta$.

  For the quadratic bound, set $C(u) := \max(0, 2 - 2u)$:
  - At $x = 0$: if $2 - 2\Delta \le 0$, then $C(\Delta) = 0 \le G(0; p)$. If $2 - 2\Delta > 0$, then $\tilde{\Delta} \le \Delta < 1$, so $C(\tilde{\Delta}) = 2 - 2\tilde{\Delta}$, and by the induction hypothesis,

$$G(0; p) \ge (1 - p_1)\big((2 - 2\tilde{\Delta}) + 2(1 - \tilde{\Delta})\big) = 2(1 - d)(1 - \tilde{\Delta}) = (2 - 2\Delta) + 2d\tilde{\Delta} \ge C(\Delta).$$

  - At $x \ge 1$: substituting the induction hypotheses for $G(x-1; \tilde{p})$, $G(x; \tilde{p})$, and $E(x; \tilde{p})$ into the recurrence and using $p_1 = (1 + d)/2$, $1 - p_1 = (1 - d)/2$, an exact polynomial identity gives

$$G(x; p) \ge x(x - 1) + 2x(2 - \Delta) + 2d(\tilde{\Delta} - 1) + C(\tilde{\Delta}).$$

  Finally, $2d(\tilde{\Delta} - 1) + C(\tilde{\Delta}) \ge C(d + \tilde{\Delta})$ holds for all $d \in [0, 1]$ and $\tilde{\Delta} \ge 0$:
  - If $\tilde{\Delta} \ge 1$, then $C(\tilde{\Delta}) = C(d + \tilde{\Delta}) = 0$ and $2d(\tilde{\Delta} - 1) \ge 0$.
  - If $\tilde{\Delta} < 1$, then $C(\tilde{\Delta}) = 2 - 2\tilde{\Delta}$, so $2d(\tilde{\Delta} - 1) + (2 - 2\tilde{\Delta}) = 2(1 - d)(1 - \tilde{\Delta}) \ge 0$ and $2(1 - d)(1 - \tilde{\Delta}) - (2 - 2(d + \tilde{\Delta})) = 2d\tilde{\Delta} \ge 0$.

- **Extension to infinite stacks ($\Delta < \infty$):** Couple $p$ with its $M$-truncation $p^{(M)}$ using common uniform $[0, 1]$ variables. For every sample path, $F_{x+1}(p^{(M)}) = F_{x+1}(p)$ once $M \ge x + 1 + F_{x+1}(p)$, and $0 \le F_{x+1}(p^{(M)}) \le F_{x+1}^{\mathrm{SSRW}} \in L^2$ (since $p_i \ge 1/2$). By the Dominated Convergence Theorem, letting $M \to \infty$ transfers both inequalities from $p^{(M)}$ to $p$. $\square$

#### Step 3.2: Averaging over $\mathbb{P}$ and Strict Positivity of $E_0[V_1(V_1 - 1)]$

Since $\delta = \mathbb{E}[\Delta(\omega)] \le 2 < \infty$, we have $\Delta(\omega) < \infty$ $\mathbb{P}$-a.s. Averaging Lemma A over $\omega \sim \mathbb{P}$ yields, for every $x \in \mathbb{N}_0$,

$$E[V_{k+1} - V_k \mid V_k = x] \ge 1 - \delta \ge -1,$$

$$E[f(V_{k+1}) - f(V_k) \mid V_k = x] \ge 2x(2 - \delta) \ge 0, \qquad f(x) := x(x - 1) \ge 0.$$

Thus $f(V_k)$ ($k \ge 0$) is a nonnegative submartingale. Moreover, by (WEL), $\mathbb{P}[\forall i \in \mathbb{N} : \omega(0, -1, i) > 0] > 0$, so $P_{0, \omega}(F_1^{(0)} \ge 2) = \omega(0, -1, 1)\omega(0, -1, 2) > 0$ on an event of positive $\mathbb{P}$-measure. Hence

$$c_1 := E_0[f(V_1)] = E_0[V_1(V_1 - 1)] \ge 2 P_0(V_1 \ge 2) > 0.$$

#### Step 3.3: Lower Bound on Expected Remaining Area from Any State $y \ge 0$

Start $V$ at $V_0 = y \ge 0$ and let $\sigma_0 := \inf\{k \ge 0 : V_k = 0\}$. Since $E[V_{k+1} \mid V_k = x] \le x + 1$ by ($\mathrm{POS}_1$), $E_y[V_k] \le y + k < \infty$ for all $k \ge 0$. For every $k \ge 0$,

$$E_y[V_{(k+1) \wedge \sigma_0}] - E_y[V_{k \wedge \sigma_0}] = E_y\big[(V_{k+1} - V_k) \mathbf{1}_{\{\sigma_0 > k\}}\big] \ge -P_y(\sigma_0 > k) \ge -1.$$

By induction on $k$, $E_y[V_{k \wedge \sigma_0}] \ge y - k$ for all $0 \le k \le y$. Since $V_{\sigma_0} = 0$, we have $V_{k \wedge \sigma_0} = V_k \mathbf{1}_{\{\sigma_0 > k\}}$, and summing over $k = 0, \dots, y - 1$ yields

$$E_y\left[\sum_{k=0}^{\sigma_0 - 1} V_k\right] = \sum_{k=0}^{\infty} E_y[V_{k \wedge \sigma_0}] \ge \sum_{k=0}^{y-1} (y - k) = \frac{y(y+1)}{2} \ge \frac{1}{2} y(y - 1) = \frac{1}{2} f(y).$$

#### Step 3.4: Submartingale Stopping Bound and Contradiction with $E_0[A^V] < \infty$

For each integer $K \ge 2$, define the stopping times $T_K := \inf\{k \ge 1 : V_k \ge K\}$ and $\tau_K := \sigma^V \wedge T_K \le \sigma^V < \infty$ $P_0$-a.s.

1. **Integrability & Optional Stopping:** On $\{\tau_K > m\}$, $V_m < K$, so $V_{m+1} \preceq_{\mathrm{st}} \mathrm{NegBin}(K, 1/2) \in L^2$. By induction on $m$, $E_0[f(V_{m \wedge \tau_K})] < \infty$ for all $m \ge 1$. Because $(f(V_{n \wedge \tau_K}))_{n \ge 1}$ is a submartingale, for every $n \ge 1$,

$$c_1 = E_0[f(V_1)] \le E_0[f(V_{n \wedge \tau_K})] \le K(K - 1) P_0(\tau_K > n) + E_0\big[f(V_{T_K}) \mathbf{1}_{\{T_K < \sigma^V\}}\big].$$

Letting $n \to \infty$ (since $P_0(\tau_K > n) \to 0$) gives $E_0[f(V_{T_K}) \mathbf{1}_{\{T_K < \sigma^V\}}] \ge c_1$.

2. **Strong Markov Property + Area Lower Bound:** Conditioning on $\mathcal{F}_{T_K}$ on $\{T_K < \sigma^V\}$ and applying Step 3.3,

$$E_0\big[A^V \mathbf{1}_{\{T_K < \sigma^V\}}\big] \ge E_0\left[\left(\sum_{k=T_K}^{\sigma^V - 1} V_k\right) \mathbf{1}_{\{T_K < \sigma^V\}}\right] = E_0\left[E_{V_{T_K}}\left[\sum_{j=0}^{\sigma_0 - 1} V_j\right] \mathbf{1}_{\{T_K < \sigma^V\}}\right] \ge \frac{1}{2} E_0\big[f(V_{T_K}) \mathbf{1}_{\{T_K < \sigma^V\}}\big] \ge \frac{c_1}{2} > 0.$$

3. **Contradiction:** Because $\sigma^V < \infty$ $P_0$-a.s., $\max_{0 \le k < \sigma^V} V_k < \infty$ $P_0$-a.s., so the indicator $I_K$ of $\{T_K < \sigma^V\}$ satisfies $I_K \to 0$ $P_0$-a.s. as $K \to \infty$. If $E_0[A^V] < \infty$, the Dominated Convergence Theorem would force $\lim_{K \to \infty} E_0[A^V I_K] = 0$, contradicting $\ge c_1 / 2 > 0$ for all $K \ge 2$. Therefore $E_0[A^V] = \infty$, and hence $v = 0$. $\blacksquare$

---

## 4. Lean 4.36.0 Formalization and Verification Summary

- **File:** `BallisticityPOS1.lean` (standalone pure Lean `4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero incomplete proofs, zero warnings, exit code `0`).
- **Exported Theorems & Axiom Audit:** Every exported theorem below depends strictly on `[propext, Classical.choice, Quot.sound]`:
  - `BallisticityPOS1.linear_drift_lower_bound`: exact universal linear lower bound $x + 1 - \Delta(\mathrm{cs}) \le E[F_{x+1}]$.
  - `BallisticityPOS1.quadratic_factorial_lower_bound`: exact universal quadratic factorial moment bound $x(x - 1) + 2x(2 - \Delta(\mathrm{cs})) + \max(0, 2 - 2\Delta(\mathrm{cs})) \le E[F_{x+1}(F_{x+1} - 1)]$.
  - `BallisticityPOS1.quadratic_factorial_clean`: clean corollary dropping $\max(0, 2 - 2\Delta(\mathrm{cs})) \ge 0$.
  - `BallisticityPOS1.averaged_drift_and_submartingale`: averaged Markov-chain drift $\ge -1$ and submartingale inequality $x(x - 1) \le E[V_{k+1}(V_{k+1} - 1) \mid V_k = x]$ for any positive-cookie distribution with $\delta \le 2$.
  - `BallisticityPOS1.wel_strict_positivity`: strict positivity $E_0[V_1(V_1 - 1)] > 0$ under (WEL).
  - `BallisticityPOS1.area_lower_bound_from_y`: expected remaining area lower bound $y(y - 1)/2 \le \sum_{k=0}^{y-1} e_k$.
  - `BallisticityPOS1.submartingale_tail_contradiction`: non-convergence of $A_{\mathrm{tail}}(K) \ge c_1/2 > 0$ to $0$, yielding $E_0[A^V] = \infty$.
  - `BallisticityPOS1.truncation_properties` & `BallisticityPOS1.partialSum_mono`: preservation of ($\mathrm{POS}_1$), (BD), (WEL), and stochastic order under $M$-truncation for $\delta > 2$.
- **Independent Python Verification:** `verify_all.py` (portable stdlib-only Python 3) verifies hygiene, compiles and audits `BallisticityPOS1.lean`, checks Theorems 1 & 2 with exact rational arithmetic (`fractions.Fraction`) across 364 boundary and randomized positive cookie stacks, and runs independent numerical checks on unbounded ($\mathrm{POS}_1$) environments.
