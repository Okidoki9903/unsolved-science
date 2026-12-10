# Technical Report: Resolution of Problem 8 in FORM-20394 (Akiyama 2009)

## 1. Source Specification and Verbatim Problem Statement

- **Benchmark ID:** `FORM-20394`
- **Source Paper:** Shigeki Akiyama, *"Finiteness and periodicity of beta expansions – number theoretical and dynamical open problems"*, *Actes des rencontres du C.I.R.M.*, Vol. 1, no. 1 (2009), pp. 3–9.
- **DOI:** `10.5802/acirm.2` (Numdam / CEDRAM Diamond Open Access, `https://www.numdam.org/item/10.5802/acirm.2.pdf`).

### Verbatim Definitions and Problem 8 (pp. 5–6)

> "The vector $(r\sb 0, r\sb 1, \dots, r\sb {d-1}) \in \mathbb{R}^d$ gives a **shift radix system, SRS**, if the integer sequence defined by
> $$0 \le r\sb 0 a\sb n + r\sb 1 a\sb {n+1} + \dots + r\sb {d-1} a\sb {n+d-1} + a\sb {n+d} < 1$$

> always falls into a trivial cycle $0^d \to 0^d$."

> **Problem 8.** "Prove (or disprove) that $\{(x, y) \mid 0 < 2x < y < x + 1\}$ is a SRS region."

> "This seems rather tough and a brand new idea is expected for this possible SRS region in $d = 2$. Figure (b) reads one can substitute $0$ by $0.8$. The essential difficulty of this problem exists around $(1, 2)$."

### Disjointness from PR `#2386`

PR `#2386` addresses **Problem 13** (Dynamical Norm Conjecture, p. 8 of Akiyama 2009), which concerns the algebraic norm $N(\beta) = |a\sb m - a\sb {m+\ell}|$ of a Parry number $\beta$. Our work strictly excludes Problem 13 and resolves **Problem 8** (p. 5), a completely disjoint open problem on the finiteness region $\mathcal{D}\sb 2^0$ of two-dimensional shift radix systems.

---

## 2. Literature Audit of All 13 Problems (Through December 2026)

| Problem | Summary | Status (Dec 2026) | Notes |
| :--- | :--- | :--- | :--- |
| Problem 1 | Find a good $f$-expansion | Open-ended survey question | Not a sharp formalizable conjecture |
| Problem 2 | Salem Periodicity Problem 1 (non-Parry Salem number?) | Open | Major open problem (Boyd degree-6 candidate) |
| Problem 3 | Algebraic Delone number that is not Parry? ($3/2$, $\sqrt{2}$) | Open | Major open problem |
| Problem 4 | Salem Periodicity Problem 2 ($d\sb \beta(x)$ periodic for all $x \in \mathbb{Q}(\beta) \cap [0,1)$?) | Open | Major open problem |
| Problem 5 | Method to prove $d\sb \beta(x)$ non-periodic for fixed $x$, Salem $\beta$ | Open-ended | Major open problem |
| Problem 6 | Must SRS polynomials be contractive? | Open for $d \ge 4$ | Proved for $d \le 2$ (Akiyama et al. 2005) and $d = 3$ (Brunotte–Kirschenhofer–Thuswaldner, J. Diff. Equ. Appl. 2012) |
| Problem 7 | Is SRS region connected? | **Already resolved** | Disproved for $d = 2$ by Mario Weitzer (Characterization algorithms for shift radix systems with finiteness property, arXiv:1401.5259, 2014) |
| **Problem 8** | **Prove (or disprove) $\{(x, y) \mid 0 < 2x < y < x + 1\}$ is an SRS region** | **Open prior to this work; RESOLVED HERE** | Prior witness-set methods (Akiyama–Brunotte–Pethő–Thuswaldner 2006; Surer 2007; Weitzer 2014) only handle compact subsets strictly inside $\operatorname{int}(\mathcal{D}\sb 2)$ (such as $x \le 0.8$) or cutout polygons; the open triangle touching $(1, 2)$ and $y = x + 1$ had no prior proof or disproof |
| Problem 9 | For $|\gamma| < 2$, is every integer sequence $0 \le a\sb n + \gamma a\sb {n+1} + a\sb {n+2} < 1$ eventually periodic? | Open | Discretized rotation periodicity conjecture; known only for finitely many quadratic $\gamma$ |
| Problem 10 | Coincidence pattern in fixed point of irreducible Pisot substitution | Open ($d \ge 3$) | Equivalent to Pisot substitution conjecture |
| Problem 11 | Height reducing problem: $\mathbb{Z}[1/\beta] \cap [0,1) = \mathcal{B}[1/\beta] \cap [0,1)$ for Pisot $\beta$ | Open | Weaker than Weak Finiteness (W) |
| Problem 12 | Easy proof of $\mathbb{Z}[\alpha] = \mathcal{B}[\alpha]$ for expanding algebraic integer $\alpha$ | Known true (Lagarias–Wang 1996–97) | Asks for an "easy proof" |
| Problem 13 | Dynamical Norm Conjecture | **Excluded (PR `#2386`)** | Strictly excluded |

---

## 3. Complete Mathematical Proof of Problem 8

Let $(x, y) \in R := \{(x, y) \in \mathbb{R}^2 \mid 0 < 2x < y < x + 1\}$. Set

$$\alpha := x + 1 - y > 0, \qquad \beta := y - 2x > 0.$$

Then $x > 0$, $\alpha > 0$, $\beta > 0$, and $x + \alpha + \beta = 1$; in particular, $x + \alpha < 1$, $x < 1$, and $\alpha < 1$.

Let $\{a\sb n\}\sb {n \ge 0} \subset \mathbb{Z}$ satisfy

$$0 \le x a\sb n + y a\sb {n+1} + a\sb {n+2} < 1 \qquad (\forall n \ge 0).$$

Write $\varepsilon\sb n := x a\sb n + y a\sb {n+1} + a\sb {n+2} \in [0, 1)$.

### Step 1: Alternating-Sign Velocity Coordinates and Exact Shift Symmetry

Define

$$b\sb n := (-1)^n a\sb n, \qquad w\sb n := b\sb n - b\sb {n+1}.$$

A direct algebraic identity yields, for every $n \ge 0$:

$$w\sb {n+1} = x w\sb n + \alpha b\sb {n+1} - (-1)^n \varepsilon\sb n.$$

Equivalently:
- For **even** $n$: $x w\sb n + \alpha b\sb {n+1} - 1 < w\sb {n+1} \le x w\sb n + \alpha b\sb {n+1}$.
- For **odd** $n$: $x w\sb n + \alpha b\sb {n+1} \le w\sb {n+1} < x w\sb n + \alpha b\sb {n+1} + 1$.

Moreover, shifting the orbit by $1$ step ($\tilde{a}\sb n := a\sb {n+1}$) preserves the SRS recurrence and negates both coordinates: $\tilde{b}\sb n = -b\sb {n+1}$ and $\tilde{w}\sb n = -w\sb {n+1}$. Thus every ascent from a negative trough to a positive peak is identically a descent of the 1-shifted orbit.

### Step 2: Sign-Monotonicity and Finite Time to Zero-Crossings / Troughs / Peaks

1. **No turnaround before zero (`velW_nonneg_of_pos`):** If $b\sb {n+1} \ge 0$, $w\sb n \ge 0$, and $(b\sb {n+1}, w\sb n) \ne (0, 0)$, then $x w\sb n + \alpha b\sb {n+1} > 0$, so $w\sb {n+1} > -1$ (since $-(-1)^n \varepsilon\sb n > -1$). Because $w\sb {n+1} \in \mathbb{Z}$, we have $w\sb {n+1} \ge 0$.
2. **Descent terminates or crosses zero (`descent_hits_zero_or_crosses`):** While $b\sb n \ge 0$ and $w\sb n \ge 0$, $b\sb n$ is non-increasing. If $w\sb n = 0$ and $b\sb {n+1} > 0$, then on an odd step $w\sb {n+1} \ge \alpha b\sb {n+1} > 0$, so $w\sb {n+1} \ge 1$. Hence $b\sb n$ drops by at least $1$ every $2$ steps, so it either hits $(0, 0)$ or crosses zero at some $m$ with $b\sb m \ge 0 > b\sb {m+1}$.
3. **Negative-side deceleration (`velW_decr_neg_even`, `velW_decr_neg_odd`, `neg_side_hits_trough`):** If $b\sb {n+1} < 0$ and $w\sb n \ge 1$, then $x w\sb n + \alpha b\sb {n+1} < w\sb n$. Thus $w\sb {n+1} \le w\sb n - 1$ for even $n$ and $w\sb {n+1} \le w\sb n$ for odd $n$. Consequently, after crossing zero at $m$, $w\sb {m+1+k}$ drops by at least $1$ every $2$ steps and reaches $\le 0$ at a first trough $m + 1 + K$ ($K \ge 0$), where $w\sb {m+1+k} \ge 1$ for all $0 \le k < K$ and $w\sb {m+1+K} \le 0$.
4. **Rising while positive hits a peak (`rising_hits_peak`):** If $b\sb n > 0$ and $w\sb n < 0$, then while $w$ remains negative, $b$ grows by at least $1$ per step. By the Archimedean property, there exists $B\sb 0 \in \mathbb{N}$ with $B\sb 0 \alpha > 2$. Once $b\sb {t+1} \ge B\sb 0$ and $w\sb t < 0$, since $x < 1$ gives $x w\sb t > w\sb t$, we get $w\sb {t+1} > w\sb t + 2 - 1 = w\sb t + 1$, so $w$ increases by at least $1$ per step and reaches $\ge 0$ in finitely many steps.

### Step 3: Strict Peak Decay via Outward Comparison from the Zero-Crossing (`peak_strict_decay`)

Suppose the orbit has a positive peak at $i\sb 0 \ge 1$ ($b\sb {i\sb 0} = M > 0$, $w\sb {i\sb 0 - 1} \le 0$), descends ($w\sb n \ge 0$ for $i\sb 0 \le n \le m$) to a zero-crossing at $m \ge i\sb 0$ ($b\sb m \ge 0 > b\sb {m+1}$, $W := w\sb m = b\sb m - b\sb {m+1} \ge 1$), and continues on the negative side to a trough $m + 1 + K$ with $w\sb {m+1+k} \ge 1$ for $0 \le k < K$ and $M' := -b\sb {m+1+K} > 0$. We prove $M' < M$.

Index outward from $m$ in both directions:
- Backward (positive side): $p\sb j := b\sb {m-j}$, $q\sb j := w\sb {m-1-j}$ (so $p\sb {j+1} = p\sb j + q\sb j$ and $q\sb {-1} = W$).
- Forward (negative side): $u\sb k := -b\sb {m+1+k}$, $v\sb k := w\sb {m+1+k}$ (so $u\sb {k+1} = u\sb k + v\sb k$ and $v\sb {-1} = W$).

Note that if $q\sb 0, q\sb 1, \dots, q\sb {j-1} \ge 1$, then since $w\sb {i\sb 0 - 1} \le 0$, we automatically have $m - j \ge i\sb 0$ and therefore $p\sb j \le b\sb {i\sb 0} = M$.

Define the integer sequence $B\sb k$ and 1-bit parity indicator $\delta(j, k)$:

$$B\sb k := \begin{cases} v\sb {k-1} & \text{if } m + k \text{ is even,} \\ v\sb {k-1} + 1 & \text{if } m + k \text{ is odd,} \end{cases} \qquad \delta(j, k) := \begin{cases} 1 & \text{if } (m - 1 - j) \text{ is odd and } (m + k + 1) \text{ is odd,} \\ 0 & \text{otherwise.} \end{cases}$$

Three key properties hold using $x + \alpha < 1$ (which is equivalent to $y > 2x$):
1. **Forward bound (`fwd_bound_even`, `fwd_bound_odd`):** For every $0 \le k < K$,

   $$v\sb k + \alpha u\sb {k+1} = (v\sb k + \alpha u\sb k) + \alpha v\sb k < B\sb k.$$

   (For even $m+k$: $v\sb k + \alpha u\sb k \le x v\sb {k-1}$ and $v\sb k \le v\sb {k-1}$, so $v\sb k + \alpha u\sb {k+1} \le (x + \alpha) v\sb {k-1} < v\sb {k-1} = B\sb k$. For odd $m+k$: $v\sb k + \alpha u\sb k < x v\sb {k-1} + 1$, so $v\sb k + \alpha u\sb {k+1} < (x + \alpha) v\sb {k-1} + 1 < v\sb {k-1} + 1 = B\sb k$.)
2. **Monotonicity of $B\sb k$ (`boundB_step`):** $B\sb {k+1} \le B\sb k$, and when $m + k$ is odd, $B\sb {k+1} \le B\sb k - 1$.
3. **Base case at $k = 0, j = 1$ (`base_case_crossing`):**
   - If $m$ is even ($m - 1$ odd): $x q\sb 0 > W - \alpha p\sb 0 - 1 \ge (1 - \alpha)(W - 1) \ge x(W - 1)$, hence $q\sb 0 \ge W = B\sb 0$.
   - If $m$ is odd ($m - 1$ even): $x q\sb 0 \ge W - \alpha p\sb 0 > (1 - \alpha) W > x W$, hence $q\sb 0 \ge W + 1 = B\sb 0$.
   In both cases, $q\sb 0 \ge 1$, $p\sb 1 = p\sb 0 + q\sb 0 \ge p\sb 0 + W = 2p\sb 0 + u\sb 0 \ge u\sb 0$ (strictly unless $p\sb 0 = 0$ and $m$ is even), and $\delta(1, 0) = 0$.

**Case $K = 0$:** If $p\sb 1 > u\sb 0 = M'$, then $M \ge p\sb 1 > M'$. Otherwise $p\sb 1 = u\sb 0 = W$, forcing $p\sb 0 = 0$, $m$ even, and $q\sb 0 = W$. Then $m - 2$ is even, so $x q\sb 1 \ge q\sb 0 - \alpha p\sb 1 = (1 - \alpha) W > x W$, giving $q\sb 1 \ge W + 1 \ge 2$, hence $m - 2 \ge i\sb 0$ and $M \ge p\sb 2 = p\sb 1 + q\sb 1 > M'$.

**Case $K \ge 1$ (Master Induction on $k = 0, 1, \dots, K$):** We prove by induction on $k \le K$ that there exists $j \ge 1$ such that:
1. $q\sb 0, \dots, q\sb {j-1} \ge 1$,
2. $p\sb j \ge u\sb k$, and strictly $p\sb j > u\sb k$ whenever $k \ge 1$,
3. $q\sb {j-1} \ge B\sb k + \delta(j, k)$.

- **Base $k = 0$:** Holds with $j = 1$ by the base case above.
- **Step $k \to k + 1$ ($k < K$):**
  - Subcase 1 ($p\sb j > u\sb {k+1}$): Keep $j$. If $\delta(j, k + 1) = 0$, then $q\sb {j-1} \ge B\sb k \ge B\sb {k+1}$. If $\delta(j, k + 1) = 1$, then $m + k + 2$ is odd, so $m + k$ is odd, hence $B\sb {k+1} + 1 \le B\sb k \le q\sb {j-1}$.
  - Subcase 2 ($p\sb j \le u\sb {k+1}$): Set $j' := j + 1$. Since $p\sb j \le u\sb {k+1}$ and $v\sb k + \alpha u\sb {k+1} < B\sb k$, we have $B\sb k - \alpha p\sb j > v\sb k$. Checking the four parities of $(m - 1 - j, m + k + 1)$ (`master_step_advance`):
    - `(even, even)`: $\delta(j, k) = 0$, $\delta(j+1, k+1) = 1$, $x q\sb j \ge B\sb k - \alpha p\sb j > v\sb k \implies q\sb j \ge v\sb k + 1 = B\sb {k+1} + 1$.
    - `(even, odd)`: $\delta(j, k) = 0$, $\delta(j+1, k+1) = 0$, $q\sb j \ge v\sb k + 1 = B\sb {k+1}$.
    - `(odd, even)`: $\delta(j, k) = 0$, $\delta(j+1, k+1) = 0$, $x q\sb j > B\sb k - \alpha p\sb j - 1 > v\sb k - 1 \implies q\sb j \ge v\sb k = B\sb {k+1}$.
    - `(odd, odd)`: $\delta(j, k) = 1$, $\delta(j+1, k+1) = 0$, $x q\sb j > (B\sb k + 1) - \alpha p\sb j - 1 = B\sb k - \alpha p\sb j > v\sb k \implies q\sb j \ge v\sb k + 1 = B\sb {k+1}$.
    Moreover $p\sb {j+1} = p\sb j + q\sb j > u\sb k + v\sb k = u\sb {k+1}$ strictly (the only case where $p\sb j = u\sb k$ is $k = 0, j = 1, m$ even, where $m - 1 - j = m - 2$ is even, giving $q\sb j \ge v\sb 0 + 1$).

At $k = K$, we obtain $j \ge 1$ with $m - j \ge i\sb 0$ and $M \ge p\sb j > u\sb K = M'$.

### Step 4: Well-Founded Descent (`peak_reaches_zero`, `akiyama_problem8_srs`)

By strong induction on the peak height $M \in \mathbb{N}$ (using the 1-step shift symmetry to turn each negative trough into a positive peak of strictly smaller height $M' < M$), every orbit reaching any turning point must reach $(0, 0)$. Finally, every orbit from an arbitrary $(a\sb 0, a\sb 1) \in \mathbb{Z}^2$ reaches $(0, 0)$ or a turning point in finitely many steps, and once $a\sb N = a\sb {N+1} = 0$, $0 \le a\sb {N+2} < 1$ forces $a\sb n = 0$ for all $n \ge N$. $\blacksquare$

---

## 4. Formal Verification and Independent Audit

### Lean 4 Formalization (`AkiyamaProblem8.lean`)

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Line count:** 2,974 lines
- **Imports:** Zero external imports (`Init`-only)
- **Banned-token audit:** 0 occurrences of forbidden tokens or custom axioms
- **Verification command:**
  ```bash
  elan run leanprover/lean4:v4.36.0 lean AkiyamaProblem8.lean
  ```
- **Exit code:** `0` (zero errors, zero warnings)
- **`#print axioms` output:**
  ```text
  'AkiyamaProblem8.akiyama_problem8_srs' depends on axioms: [propext, Classical.choice, Quot.sound]
  'AkiyamaProblem8.akiyama_problem8_srs_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
  'AkiyamaProblem8.akiyama_problem8_srs_real' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

### Independent Python Verification (`verify_all.py`)

- **Line count:** 181 lines (Python standard library only)
- **Verification command:**
  ```bash
  python verify_all.py
  ```
- **Output (exit code `0`):**
  ```text
  PASS: Verified 3014 SRS orbits and 1926 descent zero-crossings
  PASS: All master induction invariants (boundB + parityDelta) and strict peak decay verified.
  PASS: Boundary sharpness verified (7-cycle below y=2x; 2-cycle on y=x+1).
  ```
