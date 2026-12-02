# Sharp Resolution of Galántai's (2024) Quasiconvexity Open Question for the Nelder–Mead Simplex Method (`FORM-21801`)

**Author:** `albertojrigail`  
**Source paper:** Aurél Galántai, *"The Nelder–Mead Simplex Algorithm Is Sixty Years Old: New Convergence Results and Open Questions"*, *Algorithms* **17**(11), 523 (2024), [`https://doi.org/10.3390/a17110523`](https://doi.org/10.3390/a17110523).  
**Formal verification:** Complete, zero-sorry Lean 4.36.0 / Mathlib v4.36.0 proof in `NelderMeadQuasiconvex.lean` (218 declarations; axiom audit passes with only `propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Exact Open Questions & Explicit Scope

In Section 7 (*Computational Results and Conclusions*, pp. 18–19) of Galántai (2024), the author poses two explicit theoretical open questions concerning the convergence of vertex function values $f_i^{(k)} \to f_i^*$ for Algorithm 1 (original Nelder–Mead) and Algorithm 2 (ordered Nelder–Mead of Lagarias–Reeds–Wright–Wright), plus an empirical conjecture on convergence-set matrix-product ratios:

1. **Open Question 1 (Higher Dimensions $n > 2$):** *"The extension of Theorems 2, 3 or 4 for $n > 2$ is an open question. For $n = 2$, all proofs exploit (implicitly or explicitly) an involuntory [sic] property, which does not hold for $n \ge 3$."*
2. **Open Question 2 (Relaxing Convexity):** *"How the convexity assumptions can be relaxed further is also an open question. If $f$ is quasiconvex on $\mathbb{R}^2$ and bounded from below, then $f_2^* = f_3^*$. However, the other parts of the proof do not work."*
3. **Convergence-Set Ratio Conjecture (p. 19):** *"Although the ratios cannot achieve $1$, it is conjectured that they might be quite close to $1$ for a large $\ell$."*

### Transparent Scope Summary

| Question / Claim in Galántai (2024) | Status in This Submission | Lean 4 Theorem(s) |
|---|---|---|
| **Open Question 2** (Relaxing convexity to quasiconvexity on $\mathbb{R}^2$ for both Algorithm 1 & Algorithm 2) | **Completely resolved (sharp characterization):** Upper semicontinuity is both sufficient (yielding $f_1^* = f_2^* = f_3^*$ for all bounded-below upper-semicontinuous quasiconvex functions, in particular all continuous quasiconvex functions, without convexity, bounded level sets, or simplex non-degeneracy) and necessary (even strictly quasiconvex, lower semicontinuous, coercive functions fail). | `alg2_converges_R2`, `alg2_converges_R2_continuous`, `alg2_converges_R2_tendsto`, `alg1_converges_R2`, `alg1_converges_R2_continuous`, `alg1_converges_R2_tendsto`, `counterexample_strictly_quasiconvex` |
| **Galántai's unqualified claim** *"If $f$ is quasiconvex on $\mathbb{R}^2$ and bounded from below, then $f_2^* = f_3^*$"* | **Refuted & corrected:** False without upper semicontinuity (explicit coercive, lower-semicontinuous quasiconvex counterexample whose **unique** trajectory under both algorithms gives $f_1^* = 0 < f_2^* = 1 < f_3^* = 2$). True in **every dimension $n \ge 1$** ($f_n^* = f_{n+1}^*$) once upper semicontinuity is added. | `counterexample_three_distinct_limits`, `alg2_last_two_eq`, `alg2_last_two_tendsto`, `alg1_top_two_eq`, `alg1_top_two_tendsto` |
| **Open Question 1** (Full convergence $f_1^* = \dots = f_{n+1}^*$ for convex / continuous quasiconvex functions in dimensions $n \ge 3$) | **Open (not claimed resolved).** Our general-dimension Theorem A establishes the top-two equality $f_n^* = f_{n+1}^*$ for all $n \ge 1$ under upper-semicontinuous quasiconvexity, but full equality of all $n+1$ limits for $n \ge 3$ remains open. | `alg2_last_two_eq`, `alg1_top_two_eq` (partial progress for $n \ge 3$) |
| **Section 7 Ratio Conjecture** (Convergence-set ratios $r(n,\ell), \tilde{r}(n,\ell), r_w(n,\ell), \tilde{r}_w(n,\ell)$ approaching $1$ for large $\ell$) | **Open (not claimed resolved).** | — |

---

## 2. Main Results

Let $E$ be any real Banach space (in particular $E = \mathbb{R}^n$ with `Fin n → ℝ`), and consider both:
- **Algorithm 2 (Ordered Nelder–Mead)** (`IsAlg2Seq`), maintaining $f(x_1^{(k)}) \le \dots \le f(x_{n+1}^{(k)})$ via Galántai's exact decision boundaries, highest-index insertion rule (Eq. (2)–(3)), and shrink tie-breaking rule; and
- **Algorithm 1 (Original Nelder–Mead)** (`IsAlg1Seq`), operating on unordered simplices with arbitrary valid index choices $(\ell_k, m_k, h_k)$ satisfying Galántai's exact Section 2 (p. 2) conditions (only $m_k \ne h_k$; $\ell_k$ may coincide with $m_k$ or $h_k$ on ties).

For any quasiconvex $f : E \to \mathbb{R}$ bounded below, each vertex value sequence $k \mapsto f(x_i^{(k)})$ is antitone and converges to $f_i^* := \inf_k f(x_i^{(k)})$ (`alg2_tendsto_limits`, `alg1_tendsto_limits`, formalizing Lemmas 3 and 7 of Galántai 2024).

### Theorem A (General Dimension $n \ge 1$: Equality of the Top Two Limits)
Let $n = d + 1 \ge 1$ and let $f : E \to \mathbb{R}$ be **quasiconvex**, **upper semicontinuous**, and **bounded below**. Then:
- (**Algorithm 2**, `alg2_last_two_eq`): $f_n^* = f_{n+1}^*$.
- (**Algorithm 1**, `alg1_top_two_eq`): If $h \in \{1, \dots, n+1\}$ maximizes $f_i^*$, then there exists $j \ne h$ with $f_j^* = f_h^*$ (i.e. $f_{i_n}^* = f_{i_{n+1}}^*$ in sorted limit order).

*Proof outline (`no_gap_worst_vertex`):* Suppose $f_n^* < f_{n+1}^*$. Choose $K$ such that all $n$ non-worst vertices at step $K$ satisfy $f(x_i^{(K)}) \le M < L := f_{n+1}^*$. For all $k \ge K$, reflection and expansion cannot occur, so every step is either a contraction ($\alpha = \pm 1/2$) on the worst vertex $w_k$ (fixing the $n$ good vertices $g_k$) or a shrink around one of the good vertices (halving pairwise distances among $g_k$ and preserving the unordered good face inside $C := \operatorname{conv}\{g_0(1), \dots, g_0(n)\}$). At **every** step (both contraction and shrink), the distance $\|w_k - c_k\|$ from the worst vertex to the good-face centroid $c_k$ halves: $\|w_k - c_k\| = 2^{-k} \|w_0 - c_0\| \to 0$. Tracking the shrink count $s_k$ gives the telescoping bound
$$\|c_m - c_k\| \le \bigl(2^{-s_k} - 2^{-s_m}\bigr) D_0 \qquad (k \le m),$$
which implies $(c_k)$ is Cauchy in $E$ regardless of whether finitely or infinitely many shrinks occur. Its limit $x^* \in C$ (closed because $C$ is the convex hull of a finite set) satisfies $f(x^*) \le M < L$ by quasiconvexity. Since $w_k \to x^*$ and $f$ is upper semicontinuous at $x^*$, eventually $f(w_k) < L$, contradicting $f(w_k) \ge L$. $\square$

### Theorem B (Dimension $n = 2$: Complete Convergence Under Upper Semicontinuous Quasiconvexity)
Let $f : E \to \mathbb{R}$ (in particular $f : \mathbb{R}^2 \to \mathbb{R}$) be **quasiconvex**, **upper semicontinuous** (in particular, **continuous**), and **bounded below**. Then for **every** initial 2-simplex $S^{(0)}$ (no non-degeneracy or bounded-level-set assumption required):
- (**Algorithm 2**, `alg2_converges_R2`, `alg2_converges_R2_continuous`): $f_1^* = f_2^* = f_3^*$.
- (**Algorithm 1**, `alg1_converges_R2`, `alg1_converges_R2_continuous`): $f_1^* = f_2^* = f_3^*$.

This strictly generalizes Theorem 2 (Lagarias et al. 1998) and Theorems 3 and 4 (Galántai 2024) from convex (or strictly convex with bounded level sets) functions to all upper-semicontinuous (hence all continuous) quasiconvex functions bounded below.

*Proof outline (`no_gap_two_simplex`):* By Theorem A, the top two limits agree: $f_2^* = f_3^* =: L$. Suppose for contradiction that $f_1^* < L$. Pick $K$ with $f(x_1^{(K)}) < L$; then for all $k \ge K$, the best vertex $x_0 := x_1^{(K)}$ never changes. Translating $x_0$ to $0$, upper semicontinuity at $0$ gives $r > 0$ such that $\|x\| < r \implies f(x) < L$. Let $(u_k, w_k)$ denote the shifted second-worst and worst vertices at step $K + k$. Then $\|u_k\| \ge r$ and $L \le f(u_k) \le f(w_k)$ with $f(u_k) \to L$.

Define the **hexagonal Lyapunov seminorm**
$$\Phi(u, w) := \max\bigl(\|u\|,\; \|w\|,\; \|u - w\|\bigr).$$
Direct norm estimates verify that $\Phi$ is **monotone nonincreasing** under every tail transition:
- Reflection $R(u, w) = (u - w, u)$ preserves $\Phi$ identically.
- Outside contraction ($O_2, O_3$) and inside contraction ($I_2, I_3$) satisfy $\max(\|\frac{1}{4}u + \frac{1}{2}w\|, \|\frac{3}{4}u - \frac{1}{2}w\|) \le \frac{3}{4}\Phi(u, w)$, so $\Phi(u', w') \le \Phi(u, w)$.
- Shrink multiplies $\Phi$ by $\frac{1}{2}$.

Hence $\Phi_k := \Phi(u_k, w_k) \downarrow \Phi^* \ge r > 0$. Choose $K_1$ with $\Phi_k < \frac{8}{7}\Phi^*$ for all $k \ge K_1$. Then:
1. **No shrink** can occur for $k \ge K_1$ (else $\Phi_{k+1} = \frac{1}{2}\Phi_k < \frac{4}{7}\Phi^* < \Phi^*$).
2. **No tie at $L$** ($f(u_k) = f(w_k) = L$) can occur for $k \ge K_1$, since all five non-shrink branches require strict improvement below $f(u_k)$ or $f(w_k)$, forcing a shrink.
3. **No six consecutive reflections** can occur for $k \ge K_1$, since $R^6 = I$ returns $(u_{k+6}, w_{k+6}) = (u_k, w_k)$ while each reflection strictly decreases $f(u) + f(w)$. Thus contractions occur infinitely often.
4. **Three-state $v$-dominated automaton:** At the first contraction $k_0 \ge K_1$, set $v := u_{k_0}$ (so $\|v\| < \frac{8}{7}\Phi^*$). Immediately after step $k_0$, the state $(u_{k_0+1}, w_{k_0+1})$ satisfies the invariant `Dominated v Φ*`: one of $\{u, w, u - w\}$ equals $\pm v$, and the other two have norm $< \frac{3}{4} \cdot \frac{8}{7}\Phi^* = \frac{6}{7}\Phi^*$.
   - In **Type B** ($w = \pm v$) and **Type C** ($u - w = \pm v$), any contraction yields $\Phi' \le \max(\frac{6}{7}, \frac{11}{14}, \frac{9}{14})\Phi^* < \Phi^*$, which is impossible; thus only $R$ can occur (transitioning $\text{B} \to \text{C} \to \text{A}$).
   - In **Type A** ($u = \pm v$), both $R$ and contractions preserve `Dominated v Φ*`.
5. **Lock-in & final contradiction:** Since contractions occur infinitely often and only in Type A, one of $v_* \in \{v, -v\}$ satisfies $u_k = v_*$ infinitely often. Because $f(u_k) \to L$, we obtain $f(v_*) = L$. At any step $k_1 \ge K_1$ with $u_{k_1} = v_*$, reflection ($R$) is impossible since $f(u_k - w_k) \ge L = f(u_k)$, and $O_2 / I_2$ are impossible since they would set $f(u_{k+1}) = f(w_{k+1}) = L$. Thus for all $m \ge 0$, step $k_1 + m$ is locked into $O_3$ or $I_3$, keeping $u_{k_1+m} = v_*$ and halving $\|w_{k_1+m} - \frac{1}{2}v_*\| = 2^{-m}\|w_{k_1} - \frac{1}{2}v_*\|$. Picking $m$ so that $\|w_{k_1+m} - \frac{1}{2}v_*\| < r/2$ and setting $y := 2 w_{k_1+m} - v_*$ gives $\|y\| < r$, hence $f(y) < L$. Since $w_{k_1+m} = \frac{1}{2} y + \frac{1}{2} v_*$, quasiconvexity yields
$$f(w_{k_1+m}) \le \max(f(y), f(v_*)) = L,$$
forcing $f(u_{k_1+m}) = f(w_{k_1+m}) = L$, contradicting (2). $\square$

### Counterexample 1: Refutation of Unqualified $f_2^* = f_3^*$ (`counterexample_three_distinct_limits`)
Define $f_{\text{three}} : \mathbb{R}^2 \to \mathbb{R}$ by
$$f_{\text{three}}(x_1, x_2) = \max\!\left(\begin{cases} 0 & \text{if } (x_1, x_2) = (0, 0), \\ 1 & \text{if } x_2 = 0 \text{ and } x_1 \ne 0, \\ 2 & \text{if } x_2 \ne 0, \end{cases}\;\; |x_1| + |x_2|\right).$$
- $f_{\text{three}}$ is **quasiconvex**, **lower semicontinuous**, **bounded below by $0$**, and has **compact convex sublevel sets** for every $c \in \mathbb{R}$.
- Starting from the non-degenerate initial simplex $S^{(0)} = ((0, 0), (\frac{1}{2}, 0), (0, \frac{1}{2}))$ ($\det = \frac{1}{4} \ne 0$), every iteration of **both Algorithm 2 and Algorithm 1** evaluates $f_{\text{three}}(x_r^{(k)}) = f_{\text{three}}(x_{ic}^{(k)}) = 2 = f_3^{(k)}$ and is forced to perform a **shrink**, so the **unique** trajectory of both algorithms is
$$S^{(k)} = \bigl((0, 0),\; (2^{-(k+1)}, 0),\; (0, 2^{-(k+1)})\bigr), \qquad \bigl(f_1^{(k)}, f_2^{(k)}, f_3^{(k)}\bigr) = (0, 1, 2) \quad \forall k \ge 0.$$
- Hence $f_1^* = 0 < f_2^* = 1 < f_3^* = 2$ for every valid trajectory from $S^{(0)}$, directly refuting Galántai's unqualified assertion that $f_2^* = f_3^*$ holds for all bounded-below quasiconvex functions on $\mathbb{R}^2$.

### Counterexample 2: Strict Quasiconvexity + Lower Semicontinuity Still Fails (`counterexample_strictly_quasiconvex`)
Define $f_{\text{strict}} : \mathbb{R}^2 \to \mathbb{R}$ by
$$f_{\text{strict}}(x_1, x_2) = \begin{cases} 0 & \text{if } (x_1, x_2) = (0, 0), \\ 1 + x_1^2 + x_2^2 & \text{if } (x_1, x_2) \ne (0, 0). \end{cases}$$
- $f_{\text{strict}}$ is **strictly quasiconvex** on $\mathbb{R}^2$, **lower semicontinuous**, **bounded below by $0$**, has **compact strictly convex sublevel sets**, and has a **unique global minimizer** at $(0, 0)$.
- Starting from the non-degenerate simplex $S^{(0)} = ((0, 0), (1, 0), (0, 1))$ ($\det = 1 \ne 0$):
  1. Valid infinite trajectories of both Algorithm 2 and Algorithm 1 exist (`alg2_seq_exists`, `alg1_seq_exists`).
  2. For **every** Algorithm 2 or Algorithm 1 trajectory starting at $S^{(0)}$, induction shows $x_1^{(k)} = (0, 0)$ and $\det(x_2^{(k)}, x_3^{(k)}) \ne 0$ for all $k \ge 0$ (so $x_2^{(k)}, x_3^{(k)} \ne 0$).
  3. Because $f_{\text{strict}}(x) \le f_{\text{strict}}(y) \iff g(x) \le g(y)$ everywhere on $\mathbb{R}^2$ for the smooth strictly convex quadratic $g(x_1, x_2) = x_1^2 + x_2^2$, every trajectory for $f_{\text{strict}}$ is identically a trajectory for $g$. Applying Theorem B to $g$ yields $g(x_2^{(k)}), g(x_3^{(k)}) \to 0$, and therefore
$$f_1^* = 0 < 1 = f_2^* = f_3^*.$$

---

## 3. Lean 4.36.0 Verification Summary

All results above are formally verified with zero `sorry`, zero `admit`, zero custom `axiom`, and zero warnings against pinned Lean 4.36.0 / Mathlib v4.36.0 (`formal/`):

- `NelderMeadQuasiconvex.alg2_last_two_eq` & `alg2_last_two_tendsto` (Theorem A1, Algorithm 2, all $n \ge 1$)
- `NelderMeadQuasiconvex.alg1_top_two_eq` & `alg1_top_two_tendsto` (Theorem A2, Algorithm 1, all $n \ge 1$)
- `NelderMeadQuasiconvex.alg2_converges_R2`, `alg2_converges_R2_continuous`, & `alg2_converges_R2_tendsto` (Theorem B1, Algorithm 2, $n = 2$)
- `NelderMeadQuasiconvex.alg1_converges_R2`, `alg1_converges_R2_continuous`, & `alg1_converges_R2_tendsto` (Theorem B2, Algorithm 1, $n = 2$)
- `NelderMeadQuasiconvex.counterexample_three_distinct_limits` (Counterexample 1, both algorithms, unique trajectory + `Tendsto`)
- `NelderMeadQuasiconvex.counterexample_strictly_quasiconvex` (Counterexample 2, both algorithms, universal over all trajectories + existence + `Tendsto`)

Verified via:
- `env -C formal lake env lean <path>/NelderMeadQuasiconvex.lean` (exit 0, zero warnings)
- `python3 tools/lean_check.py --require-compile <path>/NelderMeadQuasiconvex.lean` (exit 0; 218 declarations audited; only standard axioms `propext`, `Classical.choice`, `Quot.sound`)
- `python3 tools/unsolved.py check <submission>.json` and `python3 scripts/verify_submissions.py`
