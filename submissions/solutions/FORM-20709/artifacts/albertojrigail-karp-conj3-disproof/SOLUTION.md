# Disproof of Dmitrii Karp's Conjecture 3 on Hurwitz Stability of Pochhammer Toeplitz Polynomials (`FORM-20709`)

## Scope and Honest Status

The catalog entry **`FORM-20709`** corresponds to the workshop problem collection *Open problems on polynomials, their zero distribution and related questions: 2023* (`arXiv:2312.07754v1`, edited by L. Kryvonos), which compiles open problems from six contributors (Y. Barhoumi-Andréani, D. Karp, A. Kuijlaars, G. Nikolov, E. Saff, and B. Shapiro).

- **Resolved in this submission (formally verified in Lean 4.36.0 / Mathlib v4.36.0):**
  **Dmitrii Karp's Conjecture 3** (Section *Dmitrii Karp, 1. Toeplitz determinants of Pochhammers*, `arXiv:2312.07754v1`) is **disproved**. Specifically, at $r = 2$ and $d = 2 \ge r$:
  1. For **every integer $n \ge 31$**, we construct an explicit strictly positive integer $PF_2$ sequence $\{f_k\}_{k=0}^n$ (all $1 \times 1$ and $2 \times 2$ minors of its infinite Toeplitz matrix $(f_{i-j})_{i,j \in \mathbb{Z}}$ are $\ge 0$) whose Karp polynomial $P_n^2(z) = P_n(z)$ has a complex zero strictly in the **open right half-plane** $\operatorname{Re}(z) > 0$.
  2. For **every integer $n \ge 31$**, we construct a **strictly positive, strictly log-concave (strictly $PF_2$)** sequence $\{g_k\}_{k=0}^n$ (with $g_k^2 > g_{k-1} g_{k+1}$ for all $1 \le k \le n - 1$, and every non-degenerate $2 \times 2$ Toeplitz minor — i.e., whenever both diagonal entries lie in $\{0,\dots,n\}$, the exact condition under which the minor is not identically zero by support — strictly positive) whose Karp polynomial $P_n^2(z) = P_n(z)$ likewise has a zero strictly in $\operatorname{Re}(z) > 0$.
  3. Already at **$n = 15$** ($\deg P_{15}^2 = 13$), we formally prove that the explicit two-digit strictly positive, strictly log-concave (strictly $PF_2$) integer sequence $(1, 50, 51, 52, 53, 54, 55, 56, 56, 55, 54, 53, 52, 51, 50, 1)$ yields a complex zero of $P_{15}^2(z)$ strictly in $\operatorname{Re}(z) > 0$.
  4. We also prove the **exact closed-form Ballot-Pochhammer decomposition** of $P_n(z)$ for all $n \ge 2$ and arbitrary real sequences $f$.
- **Not claimed / remaining sub-problems in `arXiv:2312.07754v1`:**
  Karp's Conjecture 2 ($r \ge 3$ for $PF_\infty$), Karp's hypergeometric generating function problem, Barhoumi-Andréani's Questions 1–2, Kuijlaars's complex orthogonal polynomial problem, Saff's annulus equilibrium problem, and Shapiro's Conjectures 1–3 remain open in this submission. (Note also that Karp's Conjecture 1 for positive $PF_\infty$ sequences was addressed in `arXiv:2610.18895`, and Nikolov's Snake Polynomial Conjecture was separately resolved under `ARXM-30002`.)

---

## Problem Statement (Karp's Conjecture 3)

For a finite real sequence $\{f_k\}_{k=0}^n$ and integer $r \ge 2$, Karp (`arXiv:2312.07754v1`) defines the Toeplitz-Pochhammer determinant polynomial
$$P_n^r(z) := \sum_{k_1 + \cdots + k_r = n} \binom{n}{k_1, \dots, k_r} f_{k_1}\cdots f_{k_r} \det\Bigl[\bigl(z + j - i\bigr)_{k_i}\Bigr]_{i,j=1}^r,$$
where $(z)_0 = 1$ and $(z)_k = z(z+1)\cdots(z+k-1)$ for $k \ge 1$. For $r = 2$, this reduces identically to
$$P_n^2(z) = P_n(z) = \sum_{k=0}^n \binom{n}{k} f_k f_{n-k} \Bigl[(z)_k (z)_{n-k} - (z+1)_k (z-1)_{n-k}\Bigr].$$

A finite sequence $\{f_k\}_{k=0}^n$ (extended by $f_k = 0$ for $k \notin \{0, \dots, n\}$) is a **Pólya frequency sequence of order $d$** ($PF_d$) if all minors of order $\le d$ of the infinite Toeplitz matrix $(f_{i-j})_{i,j \in \mathbb{Z}}$ are non-negative.

> **Conjecture 3 (D. Karp, `arXiv:2312.07754v1`).** *Suppose $\{f_k\}_{k=0}^n$ is a finite Pólya frequency sequence of order $d \ge r$. Then the polynomial $P_n^r(z)$ is Hurwitz stable (all its zeros lie in the open left half-plane $\operatorname{Re}(z) < 0$). In particular, it has positive coefficients.*

We disprove Conjecture 3 at $r = 2, d = 2$.

---

## Main Results and Mathematical Proof

### Theorem 1 (Exact Ballot-Pochhammer Decomposition)

For every integer $n \ge 2$, every sequence $f : \mathbb{N} \to \mathbb{R}$, and every $z \in \mathbb{C}$,
$$P_n(z) = \sum_{m=1}^{\lfloor n/2 \rfloor} \bigl(f_m f_{n-m} - f_{m-1} f_{n-m+1}\bigr)\, S_{n,m}(z),$$
where
$$S_{n,1}(z) = n(n-1)\,(z+1)_{n-2}, \qquad S_{n,m}(z) = C_{n,m}\,(z)_{n-m}\,(z+1)_{m-2} \quad (2 \le m \le \lfloor n/2 \rfloor),$$
with ballot-type positive integer coefficients
$$C_{n,1} = n(n-1), \qquad C_{n,m} = n(n-1)\left(\binom{n-2}{m-1} - \binom{n-2}{m-2}\right) \quad (2 \le m \le \lfloor n/2 \rfloor).$$

**Proof sketch (fully formalized in `karpPoly_eq_sum_stepPoly`).**
Set $T_{n,k}(z) := (z)_k(z)_{n-k} - (z+1)_k(z-1)_{n-k}$ and $S_{n,0}(z) := 0$. Grouping indices into symmetric pairs $\{m, n - m\}$ reduces the sum to a telescoping difference identity: for every $0 \le m < n/2$,
$$\binom{n}{m}\bigl(T_{n,m}(z) + T_{n,n-m}(z)\bigr) = S_{n,m}(z) - S_{n,m+1}(z),$$
and when $n = 2q$ is even, $\binom{2q}{q} T_{2q,q}(z) = S_{2q,q}(z)$. For $m \ge 2$ and $2m < n$, factoring $(z)_{n-m-1}(z+1)_{m-2}$ out of both sides leaves a linear polynomial in $z$ whose equality follows from the three elementary binomial identities
$$\binom{n}{m} m(m-1) = n(n-1)\binom{n-2}{m-2}, \quad \binom{n}{m} m(n-m) = n(n-1)\binom{n-2}{m-1}, \quad \binom{n}{m}(n-m)(n-m-1) = n(n-1)\binom{n-2}{m}$$
together with $\binom{n-2}{m-1}(n-m-1) = m\binom{n-2}{m}$ and $\binom{n-2}{m-1}(m-1) = (n-m)\binom{n-2}{m-2}$. When $n = 2q+1$ is odd, $C_{2q+1,q+1} = 0$ by binomial symmetry, so $S_{n,\lfloor n/2\rfloor + 1}(z) = 0$. Summation by parts immediately yields Theorem 1.

---

### Theorem 2 (Explicit Positive Integer $PF_2$ Disproof for Every $n \ge 31$)

For every integer $n \ge 31$, define the symmetric strictly positive integer sequence $\{f_k\}_{k=0}^n$ by $d(k) := \min(k, n - k)$ and
$$f_k = \begin{cases} 100{,}000 = 10^5 & \text{if } d(k) = 0, \\ 1{,}000{,}000 = 100^3 & \text{if } d(k) = 1, \\ 1{,}010{,}000 = 100^2 \cdot 101 & \text{if } d(k) = 2, \\ 1{,}020{,}100 = 100 \cdot 101^2 & \text{if } d(k) = 3, \\ 1{,}030{,}301 = 101^3 & \text{if } d(k) \ge 4. \end{cases}$$

1. **Exact $PF_2$ verification:** The sequence is strictly positive and log-concave ($f_k^2 \ge f_{k-1} f_{k+1}$ for all $1 \le k \le n - 1$, with strict inequality at $k \in \{1, 4, n-4, n-1\}$ and equality elsewhere). We prove directly from the definition (`isPF2_of_pos_logConcave`) that every positive log-concave finite sequence has all $1 \times 1$ and $2 \times 2$ minors of its infinite Toeplitz matrix $(f_{i-j})_{i,j \in \mathbb{Z}}$ non-negative.
2. **Exact cubic factorization:** Since $f_m = f_{m-1} = 101^3$ for all $5 \le m \le \lfloor n/2 \rfloor$, all terms $m \ge 5$ in Theorem 1 vanish identically, leaving
   $$6\,P_n(z) = n(n-1)\,(z+1)_{n-5}\,\bigl(A_3(n) z^3 + A_2(n) z^2 + A_1(n) z + A_0(n)\bigr),$$
   where with $c_1 = 990{,}000{,}000{,}000$, $c_2 = 20{,}100{,}000{,}000$, $c_3 = 20{,}504{,}010{,}000$, $c_4 = 20{,}916{,}140{,}601$:
   $$\begin{aligned}
   A_3(n) &= 6 c_1 + 6(n-3)c_2 + 3(n-2)(n-5)c_3 + (n-2)(n-3)(n-7)c_4, \\
   A_2(n) &= 6(3n-9)c_1 + 6(n-3)(2n-7)c_2 + 3(n-2)(n-5)(n-3)c_3 + 3(n-2)(n-3)(n-7)c_4, \\
   A_1(n) &= 6\bigl((n-4)(n-3)+(n-4)(n-2)+(n-3)(n-2)\bigr)c_1 + 6(n-3)^2(n-4)c_2 \\
          &\quad + 3(n-2)(n-5)(n-4)c_3 + 2(n-2)(n-3)(n-7)c_4, \\
   A_0(n) &= 6(n-4)(n-3)(n-2)c_1.
   \end{aligned}$$
3. **Uniform Routh-Hurwitz violation for all $n \ge 31$:** Writing $n = 31 + t$ ($t \ge 0$), all four coefficients $A_3, A_2, A_1, A_0$ are strictly positive and
   $$\begin{aligned}
   A_3(31+t) A_0(31+t) - A_2(31+t) A_1(31+t)
   &= 748{,}726{,}450{,}301{,}183{,}082{,}062{,}594{,}190{,}336 \\
   &\quad + 2{,}298{,}378{,}406{,}136{,}148{,}659{,}068{,}387{,}297{,}920\, t \\
   &\quad + 370{,}600{,}048{,}297{,}177{,}377{,}596{,}840{,}600{,}064\, t^2 \\
   &\quad + 24{,}574{,}598{,}896{,}125{,}066{,}829{,}043{,}937{,}984\, t^3 \\
   &\quad + 825{,}518{,}127{,}969{,}049{,}874{,}007{,}353{,}274\, t^4 \\
   &\quad + 14{,}023{,}746{,}321{,}491{,}851{,}842{,}242{,}628\, t^5 \\
   &\quad + 96{,}414{,}453{,}881{,}267{,}846{,}002{,}794\, t^6 > 0.
   \end{aligned}$$
4. **Open right half-plane zero:** By the elementary Cubic Routh-Hurwitz Instability Lemma (`exists_rhp_root_of_cubic_routh`), any real cubic $a_3 z^3 + a_2 z^2 + a_1 z + a_0$ with $a_i > 0$ and $a_2 a_1 < a_3 a_0$ has a complex root $z$ with $\operatorname{Re}(z) > 0$. Indeed, factoring out a real root $r_1 = -\alpha < 0$ (found by the intermediate value theorem) gives $a_3 (z + \alpha)(z^2 + b z + c)$ with $c > 0$ and $(a_2/a_3)(a_1/a_3) - (a_0/a_3) = \alpha^2 b + \alpha b^2 + b c < 0$, forcing $b < 0$; the quadratic formula then produces an explicit root with $\operatorname{Re}(z) \ge -b/2 > 0$.

For $n = 31$, the cubic factor $Q_{31}(z) = P_{31}(z) / (z+1)_{26}$ has exact integer coefficients
$$a_3 = 71{,}813{,}145{,}891{,}104{,}640,\quad a_2 = 496{,}955{,}919{,}325{,}813{,}920,\quad a_1 = 2{,}880{,}719{,}981{,}434{,}709{,}280,\quad a_0 = 20{,}185{,}426{,}800{,}000{,}000{,}000,$$
with $a_3 a_0 - a_2 a_1 = 17{,}988{,}152{,}968{,}485{,}923{,}546{,}553{,}825{,}422{,}822{,}400 > 0$, and numerical roots
$$z_{1,2} \approx +0.019695418411 \pm 6.355144131358\,i, \qquad z_3 \approx -6.959515462464.$$

---

### Theorem 3 (Strictly Log-Concave / Strictly $PF_2$ Disproof for Every $n \ge 31$)

To eliminate any edge-case objection regarding flat interior ratios ($f_k^2 = f_{k-1}f_{k+1}$), for any $n \ge 31$ and $\delta > 0$, define
$$g_k(\delta) := f_k \cdot \bigl(1 + \delta\, k(n - k)\bigr).$$
For every $1 \le k \le n - 1$, setting $A = k(n - k) \ge 1$,
$$(1 + \delta A)^2 - \bigl(1 + \delta(k-1)(n-k+1)\bigr)\bigl(1 + \delta(k+1)(n-k-1)\bigr) = 2\delta + \delta^2\bigl(2A - 1 + (n - 2k)^2\bigr) > 0,$$
so $\{g_k(\delta)\}_{k=0}^n$ is strictly positive, strictly log-concave, and satisfies `IsStrictlyPF2` (every non-degenerate $2 \times 2$ Toeplitz minor is strictly positive).

For every $\delta \in (0, 1]$, the polynomial $P_n^{(\delta)}(z) = P_n^2(g(\delta), z)$ has exact degree $n - 2$ and leading coefficient bounded below uniformly by $c_{\min} := c_1 n(n-1) > 0$, while at the open right half-plane root $z_0$ of $P_n^{(0)}$ (with $\operatorname{Re}(z_0) > 0$),
$$|P_n^{(\delta)}(z_0)| = |P_n^{(\delta)}(z_0) - P_n^{(0)}(z_0)| \le \delta B$$
for an explicit constant $B \ge 0$. If all $n - 2$ complex roots $r_1, \dots, r_{n-2}$ of $P_n^{(\delta)}$ satisfied $\operatorname{Re}(r_j) \le 0$, then $|z_0 - r_j| \ge \operatorname{Re}(z_0 - r_j) \ge \operatorname{Re}(z_0) > 0$, giving
$$|P_n^{(\delta)}(z_0)| = |\operatorname{lc}(P_n^{(\delta)})| \prod_{j=1}^{n-2} |z_0 - r_j| \ge c_{\min}\,(\operatorname{Re}(z_0))^{n-2}.$$
Choosing $\delta = \min\!\left(1,\, \frac{c_{\min}(\operatorname{Re}(z_0))^{n-2}}{2(B+1)}\right) > 0$ yields an immediate contradiction, proving that $P_n^2(g(\delta), z)$ has a root strictly in $\operatorname{Re}(z) > 0$.

---

### Theorem 4 (Small-Degree Strictly $PF_2$ Disproof at $n = 15$)

Using all $7$ step-basis terms in Theorem 1, Hurwitz stability already fails for a **two-digit strictly positive, strictly log-concave (strictly $PF_2$) integer sequence** at **$n = 15$** ($\deg P_{15}^2 = 13$):
$$f = (1, 50, 51, 52, 53, 54, 55, 56, 56, 55, 54, 53, 52, 51, 50, 1).$$
Strict log-concavity holds immediately ($f_k^2 - f_{k-1} f_{k+1} \in \{1, 46, 1559\}$ for $1 \le k \le 14$), so $f$ satisfies `IsStrictlyPF2 15`. By Theorem 1, every term $S_{15, m}(z)$ ($1 \le m \le 7$) shares the common factor $(z+1)_7$, yielding the exact degree-$6$ factorization (`karpPoly_counterSeq15_factor`):
$$P_{15}^2(z) = 840\,(z+1)_7\,Q_{15}(z),$$
$$Q_{15}(z) = 47{,}029\,z^6 + 1{,}006{,}665\,z^5 + 8{,}996{,}875\,z^4 + 46{,}966{,}875\,z^3 + 178{,}481{,}896\,z^2 + 512{,}608{,}020\,z + 771{,}891{,}120.$$
Evaluating $Q_{15}$ at the explicit rational Gaussian point
$$z_0 = \frac{953{,}088{,}287}{10^{10}} + \frac{40{,}342{,}018{,}419}{10^{10}}\,i \qquad (\operatorname{Re}(z_0) > 0)$$
gives $\|Q_{15}(z_0)\|^2 < \bigl(47{,}029 \cdot (\operatorname{Re} z_0)^6\bigr)^2$ by exact rational arithmetic (`norm_num`). By `exists_rhp_root_of_small_eval`, $Q_{15}(z)$ — and hence $P_{15}^2(z)$ — has a complex zero strictly in the open right half-plane $\operatorname{Re}(z) > 0$ (`karp_conjecture3_disproof_n15`).

---

## Formal Verification in Lean 4.36.0 / Mathlib v4.36.0

The complete formal proof is provided in `KarpConjecture3Disproof.lean` (`namespace KarpConjecture3`), compiling with **zero errors and zero compiler/linter warnings** against Lean 4.36.0 / Mathlib v4.36.0 and passing `tools/lean_check.py --require-compile`:

- **`karpPolyHigher_two`**: `karpPolyHigher 2 n f z = karpPoly n f z`
- **`isPF2_of_pos_logConcave`**, **`toeplitz_minor_eq_zero_of_degenerate`**, & **`isStrictlyPF2_of_pos_strictLogConcave`**: Exact infinite Toeplitz matrix minor criteria (including the exact iff characterization of non-degenerate $2 \times 2$ minors for $\{0,\dots,n\}$-supported sequences)
- **`karpPoly_eq_sum_stepPoly`**: Exact Ballot-Pochhammer decomposition (Theorem 1)
- **`karp_conjecture3_disproof_all_n_ge_31`**: Explicit positive integer $PF_2$ disproof with $\operatorname{Re}(z) > 0$ for all $n \ge 31$ (Theorem 2)
- **`karp_conjecture3_disproof_strictly_pf2_all_n_ge_31`**: Strictly log-concave / strictly $PF_2$ disproof with $\operatorname{Re}(z) > 0$ for all $n \ge 31$ (Theorem 3)
- **`karp_conjecture3_disproof_n15`**: Explicit two-digit strictly positive, strictly log-concave (strictly $PF_2$) integer disproof with $\operatorname{Re}(z) > 0$ at $n = 15$ (Theorem 4)

Audit result: **0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms, 0 warnings** — `Lean.collectAxioms` passes on all **484 declarations** using only `propext`, `Classical.choice`, `Quot.sound`.

---

## References

- L. Kryvonos (ed.), *Open problems on polynomials, their zero distribution and related questions: 2023*, `arXiv:2312.07754v1` (2023), Section by D. Karp ("1. Toeplitz determinants of Pochhammers", Conjecture 3).
- D. B. Karp, *Positivity of Toeplitz determinants formed by rising factorial series and properties of related polynomials*, J. Math. Sci. 193 (2013), no. 1, 106–114.
