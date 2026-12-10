# Negative Resolution of Problem 29 (Dijkstra 2010; Hrušák–van Mill 2018)

## Problem Statement

From M. Hrušák and J. van Mill, *"Open problems on countable dense homogeneity"*, *Topology and its Applications* 241 (2018), 185–196 (Section 3.7, p. 193; originally posed by J. J. Dijkstra, *Rocky Mountain J. Math.* 40(5), 2010, 1505–1525):

> A metric space $(X, d)$ is called **Lipschitz countable dense homogeneous (Lipschitz-CDH)** if for every $\varepsilon > 0$ and any two countable dense subsets $A, B \subseteq X$, there exists a bijection $h : X \to X$ satisfying
> $$1 - \varepsilon < \frac{d(h(x), h(y))}{d(x, y)} < 1 + \varepsilon \qquad (\forall x \neq y \in X)$$
> such that $h[A] = B$.
>
> **Problem 29 (Dijkstra).** *Is the Hilbert cube with its standard metric Lipschitz-CDH?*

## Resolution

**Answer: NO.**

We prove that the Hilbert cube $Q = \prod_{n=0}^{\infty} [0, a_n]$ (for any positive weights $a_n > 0$ making the metric converge, and in particular $a_n = 2^{-(n+1)}$, isometric to $[0,1]^\omega$ with standard weighted product metrics, as well as $a_n = 1/(n+1)$) is **not Lipschitz-CDH** with respect to **any** standard $\ell_p$ metric ($1 \le p \le \infty$), including $\ell_1$, $\ell_2$, and $\ell_\infty$.

### Core Geometric Mechanism

1. **Corner preservation under small-distortion almost-isometries:**
   - **$\ell_2$ metric** ($d_2(x, y) = \sqrt{\sum_n (x_n - y_n)^2}$): Every corner $p \in \prod_n \{0, a_n\}$ satisfies $d_2(x, y)^2 \le d_2(x, p)^2 + d_2(y, p)^2$ for all $x, y \in Q$, whereas every non-corner $q$ possesses an antipodal pair $u, v \in Q$ with $d_2(u, q) = d_2(v, q) = r > 0$ and $d_2(u, v) = 2r$. Consequently, every $\varepsilon$-almost isometry with $\varepsilon < 3 - 2\sqrt{2} \approx 0.17157$ maps corners to corners.
   - **$\ell_\infty$ metric** ($d_\infty(x, y) = \sup_n |x_n - y_n|$): Every corner $p$ satisfies $d_\infty(x, y) \le \max(d_\infty(x, p), d_\infty(y, p))$, while every non-corner $q$ has an antipodal pair at distance $2r$. Thus every $\varepsilon$-almost isometry with $\varepsilon < 1/3$ maps corners to corners.
   - **$\ell_1$ metric** ($d_1(x, y) = \sum_n |x_n - y_n|$): Although $\ell_1$ balls around corners can have diameter $2r$, a **fourth-point metric-betweenness invariant** separates corners from non-corners. For any corner $p$ and any $x, y \in Q$, the coordinatewise join $w \in Q$ defined by $w_n = \max(x_n, y_n)$ if $p_n = 0$ and $w_n = \min(x_n, y_n)$ if $p_n = a_n$ satisfies the exact identities
     $$d_1(w, x) + d_1(w, y) = d_1(x, y), \qquad 2\, d_1(w, p) = d_1(x, p) + d_1(y, p) + d_1(x, y).$$
     In contrast, at any non-corner $q$ with antipodal pair $u, v = q \pm r e_k$, every $z \in Q$ obeys $2\, d_1(z, q) \le d_1(z, u) + d_1(z, v)$. Combining these bounds forces $(1 + \varepsilon)^2 \ge 2(1 - \varepsilon)^2$, so every $\varepsilon$-almost isometry with $\varepsilon < 3 - 2\sqrt{2}$ maps corners to corners.
   - **General $\ell_p$ metric** ($1 < p < \infty$): At a corner $p$, $d_p(x, y)^p \le d_p(x, p)^p + d_p(y, p)^p$, giving corner preservation for all $\varepsilon < (2^{1 - 1/p} - 1)/(2^{1 - 1/p} + 1)$.

2. **Explicit counterexample pair $(A, B)$:**
   Let $B \subset Q$ be the countable dense set of points whose coordinates are rational multiples of $a_n$ in $(0, a_n)$ for $n < N$ and $a_n / 2$ for $n \ge N$. Every point of $B$ lies in the pseudo-interior $\prod_n (0, a_n)$, so $B$ contains no corners. Let $A = B \cup \{(0, 0, \dots)\}$. Then $A$ and $B$ are countable dense subsets of $Q$, yet for $\varepsilon = 1/6$ no $\varepsilon$-almost isometry maps $A$ onto $B$.

## Verification

### Lean 4 Formalization (Pure `Init`, Lean v4.36.0)

`HilbertCubeNotLipschitzCDH.lean` (4,611 lines, zero external imports) constructs the rationals `Q`, Cauchy reals `R` (with limits `R.lim` and bisection square roots `R.sqrt`), the Hilbert cube `HilbertCube`, all three standard metrics `d1`, `d2`, and `dInf`, the explicit countable dense subsets `withOriginSet` and `pseudoIntSet`, and formally proves:

- `HilbertCubeLipschitzCDH.hilbertCube_not_lipschitzCDH_l1 : ¬ IsLipschitzCDH HilbertCube.d1`
- `HilbertCubeLipschitzCDH.hilbertCube_not_lipschitzCDH_l2 : ¬ IsLipschitzCDH HilbertCube.d2`
- `HilbertCubeLipschitzCDH.hilbertCube_not_lipschitzCDH_lInf : ¬ IsLipschitzCDH HilbertCube.dInf`

Run:
```bash
lean HilbertCubeNotLipschitzCDH.lean
```
Expected output (exit code 0, zero warnings):
```text
'HilbertCubeLipschitzCDH.hilbertCube_not_lipschitzCDH_l1' depends on axioms: [propext, Classical.choice, Quot.sound]
'HilbertCubeLipschitzCDH.hilbertCube_not_lipschitzCDH_l2' depends on axioms: [propext, Classical.choice, Quot.sound]
'HilbertCubeLipschitzCDH.hilbertCube_not_lipschitzCDH_lInf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent Python Verification

`verify_all.py` (stdlib-only, 189 lines) independently verifies all rational thresholds, exact corner/non-corner identities on dyadic and harmonic weight families, general $\ell_p$ bounds, and density approximation errors for $B$:

```bash
python3 verify_all.py
```

## Files

- `HilbertCubeNotLipschitzCDH.lean` — Complete pure Lean 4 formalization of the disproof for $\ell_1$, $\ell_2$, and $\ell_\infty$.
- `verify_all.py` — Portable stdlib-only Python verification script.
- `REPORT.md` — Full technical report, literature audit through December 2026, proofs, and axiom checks.
- `HrusakMill_1-2018.pdf` — Verbatim source paper (Hrušák & van Mill, *Topol. Appl.* 241, 2018, 185–196).
