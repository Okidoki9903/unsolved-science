# Complete Unconditional Resolution of Swisher's Supercongruence Conjecture `(C.3)` Modulo $p^{4r}$ (`FORM-22044`)

## 1. Catalog Identification and Verbatim Primary Source

- **Catalog ID:** `FORM-22044` (`formal-sciences.json`, Number Theory)
- **Primary Source:** Holly Swisher, *"On the supercongruence conjectures of van Hamme"*, *Research in the Mathematical Sciences* **2** (2015), Article 18 (`doi:10.1186/s40687-015-0037-6`, preprint `arXiv:1504.01028v1`).
- **Target Problem:** **Conjecture `(C.3)`** in Section 7 (*Conjectures*) of Swisher (2015), together with its full-truncation companion conjecture `(CC)` posed by Victor J. W. Guo and Su-Dan Wang (2019, `doi:10.1017/prm.2018.96`; also eq. (1.5) of Guo, `arXiv:1910.07551v2`).

### Verbatim Quotes from `arXiv:1504.01028v1`
From **Section 1, Table 1** (*The van Hamme Conjectures*), where $S(m)$ denotes the partial sum truncated at $k = m$ and $(a)_k = a(a+1)\cdots(a+k-1)$ denotes the Pochhammer symbol with $(a)_0 = 1$:

> `(C.1)` $\displaystyle \sum_{k=0}^{\infty}(4k+1)\frac{\left( \frac{1}{2} \right)^4_k}{k!^4}=\infty$
>
> `(C.2)` $\displaystyle S\Big(\frac{p-1}{2}\Big)\equiv p \pmod{p^3}, \ \  p\neq 2$

From **Section 7** (*Conjectures*):

> `(C.3)`
> $$S\left(\frac{p^r-1}{2}\right) \equiv p S\left(\frac{p^{r-1}-1}{2}\right) \pmod{p^{4r}}$$

### Standing Conventions and Prime Restriction
- For any integer $m \ge 0$,
  $$S(m) := \sum_{k=0}^{m} (4k+1)\frac{\left(\frac{1}{2}\right)_k^4}{(k!)^4} = \sum_{k=0}^{m} \frac{4k+1}{256^k}\binom{2k}{k}^4 \in \mathbb{Z}_{(p)} \quad \text{for every odd prime } p.$$
- For $r = 1$, $S(\frac{p^{0}-1}{2}) = S(0) = 1$, so `(C.3)` reduces to Long's (2011) strengthening of van Hamme's `(C.2)` modulo $p^4$, which holds for all primes $p \ge 5$ and fails modulo $3^4$ at $p = 3$ since $S(1) - 3S(0) = \frac{21}{16} - 3 = -\frac{27}{16}$ has $v_3 = 3 < 4$. Long (2011, *Pacific J. Math.* 249, 405–418) and Guo (`arXiv:1910.07551v2`, eq. (1.3)) state the condition $p > 3$ explicitly.
- We resolve **both** regimes completely and unconditionally:
  - **Every prime $p \ge 5$ and every integer $r \ge 1$:** full congruence modulo $p^{4r}$ for both the half-truncation $S(\frac{p^r-1}{2})$ and the full-truncation companion $S(p^r - 1)$.
  - **$p = 3$ and every integer $r \ge 1$:** congruence modulo $3^{4r - 1}$, identifying $v_3(24) = 1$ as the exact obstruction costing one power of $3$ (with exact valuation $v_3 = 4r - 1$ verified directly for $r = 1, 2, 3, 4, 5$).

---

## 2. Prior-Art Summary (as of December 2026)

- Van Hamme (1997) proved `(C.2)` ($r = 1$) modulo $p^3$.
- Long (2011) proved `(C.2)` ($r = 1$) modulo $p^4$ for $p \ge 5$ (reproved in Swisher 2015, Theorem 1.2).
- Guo & Wang (2019, *Proc. Roy. Soc. Edinburgh Sect. A*, `doi:10.1017/prm.2018.96`) proved the $r = 1$ $q$-analogue modulo $[n]\Phi_n(q)^3$ for every odd $n \ge 1$ (giving $S(\frac{p^r-1}{2}) \equiv p^r \pmod{p^{r+3}}$ at $n = p^r$) and formulated the full-truncation companion conjecture `(CC)`.
- Guo (`arXiv:1910.07551v2`, Theorem 1.1) proved $q$-analogues of `(C.3)` and `(CC)` modulo $[n^r]\prod_{j=1}^r \Phi_{n^j}(q)^2$, yielding `(C.3)` and `(CC)` modulo $p^{3r}$, and noted in Section 4 that the conjectured modulus $p^{4r}$ remained open. Guo & Zudilin (*J. Combin. Theory Ser. A* 178, 2021, `arXiv:2001.02311v4`) and Guo (`arXiv:2310.15207`) likewise record only the modulo $p^{3r}$ result.
- Searches across `Okidoki9903/unsolved-science`, arXiv (through late 2026, including recent preprints `2501.09626`, `2602.13001`, `2604.06238`, `2606.15462`, `2608.13818` on other series such as `(E.2)`/`(F.2)`, level-3 $\mathrm{Sym}^3$ towers, and cubic $(6k-1)$ series), Zenodo, and MathOverflow found no earlier proof of `(C.3)` modulo $p^{4r}$.

---

## 3. Main Theorems

For an indeterminate $q$, let $(u; q)_k := \prod_{j=0}^{k-1}(1 - u q^j)$ (with $(u; q)_0 = 1$), $[n]_q := \frac{1 - q^n}{1 - q}$, and let $\Phi_m(q) \in \mathbb{Z}[q]$ denote the $m$-th cyclotomic polynomial. Write
$$P_k(q) := \frac{(q; q^2)_k}{(q^2; q^2)_k} = \begin{bmatrix} 2k \\ k \end{bmatrix}_q \frac{1}{(-q; q)_k^2}, \qquad L_d(N; q) := \sum_{k=0}^{(N-1)/d} [4k+1]_q \, P_k(q)^4 \quad (d \in \{1, 2\}).$$
For any odd integer $m \ge 1$, let $\mathcal{R}_m := \{A(q)/B(q) \in \mathbb{Q}(q) : \gcd(B(q), \Phi_m(q)) = 1\}$ be the localization of $\mathbb{Q}[q]$ at the prime ideal $(\Phi_m(q))$, and write $A(q) \equiv B(q) \pmod{\Phi_m(q)^s}$ to mean $A(q) - B(q) \in \Phi_m(q)^s \mathcal{R}_m$.

### Theorem 1 (All-$m$, All-$a$ Block $q$-Supercongruence Modulo $\Phi_m(q)^4$)
Let $m \ge 1$ be any odd integer, set $M := \frac{m-1}{2}$, and let $a \ge 0$ be any integer. Then, modulo $\Phi_m(q)^4$,
$$\sum_{b=0}^{M} [4(am+b)+1]_q \, P_{am+b}(q)^4 \;\equiv\; q^{(1-m)/2} [m]_q [4a+1]_{q^m} P_a(q^m)^4 \;+\; \frac{(m^2 - 1)(1 - q)^2}{24} \, q^{(1-m)/2} [m]_q^3 \, (4a+1)(8a^2 + 4a + 1)\left(\frac{\left(\frac{1}{2}\right)_a}{a!}\right)^4.$$

### Theorem 2 (All-$m$, All-$N$ Telescoping $q$-Supercongruences Modulo $\Phi_m(q)^4$)
Let $m \ge 1$ and $N \ge 1$ be any odd integers. Then, modulo $\Phi_m(q)^4$,
$$L_2(mN; q) \;\equiv\; q^{(1-m)/2} [m]_q \, L_2(N; q^m) \;+\; \frac{(m^2 - 1)(1 - q)^2}{24}\, q^{(1-m)/2} [m]_q^3 \cdot N^4 \left(\frac{\left(\frac{1}{2}\right)_{(N-1)/2}}{\left(\frac{N-1}{2}\right)!}\right)^4,$$
and
$$L_1(mN; q) \;\equiv\; q^{(1-m)/2} [m]_q \, L_1(N; q^m) \;+\; \frac{(m^2 - 1)(1 - q)^2}{24}\, q^{(1-m)/2} [m]_q^3 \cdot (2N)^4 \left(\frac{\left(\frac{1}{2}\right)_N}{N!}\right)^4.$$

### Theorem 3 (Unconditional Proof of Swisher's Conjecture `(C.3)`)
For every prime $p \ge 5$ and every integer $r \ge 1$,
$$\sum_{k=0}^{(p^r-1)/2} (4k+1)\frac{\left(\frac{1}{2}\right)_k^4}{(k!)^4} \;\equiv\; p \sum_{k=0}^{(p^{r-1}-1)/2} (4k+1)\frac{\left(\frac{1}{2}\right)_k^4}{(k!)^4} \pmod{p^{4r}}.$$

### Theorem 4 (Unconditional Proof of Guo & Wang's Companion Conjecture `(CC)`)
For every prime $p \ge 5$ and every integer $r \ge 1$,
$$\sum_{k=0}^{p^r - 1} (4k+1)\frac{\left(\frac{1}{2}\right)_k^4}{(k!)^4} \;\equiv\; p \sum_{k=0}^{p^{r-1} - 1} (4k+1)\frac{\left(\frac{1}{2}\right)_k^4}{(k!)^4} \pmod{p^{4r}}.$$

### Theorem 5 ($p = 3$ Resolution Modulo $3^{4r-1}$)
For $p = 3$ and every integer $r \ge 1$,
$$\sum_{k=0}^{(3^r-1)/2} (4k+1)\frac{\left(\frac{1}{2}\right)_k^4}{(k!)^4} \;\equiv\; 3 \sum_{k=0}^{(3^{r-1}-1)/2} (4k+1)\frac{\left(\frac{1}{2}\right)_k^4}{(k!)^4} \pmod{3^{4r-1}},$$
and identically with upper limits $3^r - 1$ and $3^{r-1} - 1$. The exponent $4r$ fails already at $r = 1$, and exact 3-adic valuation $v_3 = 4r - 1$ is verified directly for $r = 1, 2, 3, 4, 5$ in both truncations.

---

## 4. Complete Self-Contained Proof

Throughout, fix an odd integer $m \ge 3$ and set $M := \frac{m-1}{2} \ge 1$, $y := q^m$, and $\delta := q^m - 1$. (When $m = 1$, $M = 0$ and Theorem 1 is an identity.) Since $q^m - 1 = \prod_{d \mid m} \Phi_d(q)$ has simple roots, $\delta$ is a uniformizer of the discrete valuation ring $\mathcal{R}_m$, so $\Phi_m(q)^s \mathcal{R}_m = \delta^s \mathcal{R}_m$ for every $s \ge 1$. Moreover, for any integer $k \ge 0$, $(-q; q)_k$ has no root of odd order, so $P_k(q) \in \mathcal{R}_m$.

### Step 1: The $x$-Shifted $q$-WZ Pair and Jackson's $_6\phi_5$ Identity

#### Lemma 1 (Exact $x$-Shifted $q$-WZ Pair)
Let $x$ be an indeterminate. For integers $n, b \ge 0$, define $F_x(n, b) := 0$ for $b < n$, $G_x(n, b) := 0$ for $b \le n$, and otherwise
$$F_x(n, b) := \frac{1 - x^2 q^{4b+1}}{1 - q} \, \frac{(xq; q^2)_b^2 \, (x^2 q; q^2)_{b+n} \, (q; q^2)_{b-n}}{(xq^2; q^2)_b^2 \, (x^2 q^2; q^2)_{b+n} \, (q^2; q^2)_{b-n}},$$
$$G_x(n, b) := -\frac{1 + x q^{2n+1}}{(1 - q)(1 - x q^{2n+1})} (1 - x q^{2b})^2 \, \frac{(xq; q^2)_b^2 \, (x^2 q; q^2)_{b+n} \, (q; q^2)_{b-n-1}}{(xq^2; q^2)_b^2 \, (x^2 q^2; q^2)_{b+n} \, (q^2; q^2)_{b-n-1}}.$$
Then for all integers $n, b \ge 0$,
$$F_x(n+1, b) - F_x(n, b) = G_x(n, b+1) - G_x(n, b). \tag{1}$$
Consequently, for every integer $M \ge 0$,
$$\mathcal{K}_0(x; q) := \sum_{b=0}^{M} F_x(0, b) = F_x(M, M) - \sum_{n=0}^{M-1} G_x(n, M+1). \tag{2}$$

*Proof.*
- If $b < n$, all four terms in (1) vanish.
- If $b = n$, then $F_x(n+1, n) = 0$ and $G_x(n, n) = 0$. Comparing $G_x(n, n+1)$ with $-F_x(n, n)$:
  $$\frac{G_x(n, n+1)}{-F_x(n, n)} = \frac{1 + x q^{2n+1}}{1 - x q^{2n+1}} \cdot \frac{(1 - x q^{2n+2})^2}{1 - x^2 q^{4n+1}} \cdot \frac{(1 - x q^{2n+1})^2}{(1 - x q^{2n+2})^2} \cdot \frac{1 - x^2 q^{4n+1}}{1 - x^2 q^{4n+2}} = \frac{(1 + x q^{2n+1})(1 - x q^{2n+1})}{1 - x^2 q^{4n+2}} = 1.$$
- If $b > n$, set $B := q^{2b}$ and $N := q^{2n}$, and divide (1) by $F_x(n, b)$. Defining $R_x(n, b) := G_x(n, b)/F_x(n, b)$, we have
  $$\frac{F_x(n+1, b)}{F_x(n, b)} = \frac{(1 - x^2 q B N)(1 - B/N)}{(1 - x^2 q^2 B N)(1 - B/(qN))},$$
  $$\frac{F_x(n, b+1)}{F_x(n, b)} = \frac{1 - x^2 q^5 B^2}{1 - x^2 q B^2} \left(\frac{1 - x q B}{1 - x q^2 B}\right)^2 \frac{(1 - x^2 q B N)(1 - q B/N)}{(1 - x^2 q^2 B N)(1 - q^2 B/N)},$$
  $$R_x(n, b) = -\frac{1 + x q N}{1 - x q N} \cdot \frac{(1 - x B)^2 (1 - B/N)}{(1 - x^2 q B^2)(1 - B/(qN))}.$$
  In $R_x(n, b+1) \frac{F_x(n, b+1)}{F_x(n, b)}$, substituting $B \mapsto q^2 B$ into $R_x(n, b)$ cancels $(1 - x q^2 B)^2$, $(1 - q^2 B/N)$, $(1 - q B/N)$, and $(1 - x^2 q^5 B^2)$ directly, leaving
  $$R_x(n, b+1)\frac{F_x(n, b+1)}{F_x(n, b)} = -\frac{1 + x q N}{1 - x q N} \cdot \frac{(1 - x q B)^2 (1 - x^2 q B N)}{(1 - x^2 q B^2)(1 - x^2 q^2 B N)}.$$
  On the other hand, expanding the numerator of $\frac{F_x(n+1, b)}{F_x(n, b)} - 1$ directly cancels $x^2 q B^2$:
  $$\frac{F_x(n+1, b)}{F_x(n, b)} - 1 = \frac{(1 - x^2 q B N)(1 - B/N) - (1 - x^2 q^2 B N)(1 - B/(qN))}{(1 - x^2 q^2 B N)(1 - B/(qN))} = \frac{(1 - q) B (1 - x^2 q^2 N^2)}{q N (1 - x^2 q^2 B N)(1 - B/(qN))}.$$
  Similarly, combining $R_x(n, b) - R_x(n, b+1)\frac{F_x(n, b+1)}{F_x(n, b)}$ over the common denominator $(1 - x q N)(1 - x^2 q B^2)(1 - x^2 q^2 B N)(1 - B/(qN))$ pulls out $-\frac{1 + x q N}{1 - x q N}$ times the numerator difference
  $$(1 - x B)^2 (1 - B/N)(1 - x^2 q^2 B N) - (1 - x q B)^2 (1 - x^2 q B N)(1 - B/(qN)).$$
  Comparing coefficients of $B^0, B^1, B^2, B^3, B^4$:
  - $B^0$: $1 - 1 = 0$,
  - $B^1$: $\big(-2x - \frac{1}{N} - x^2 q^2 N\big) - \big(-2xq - \frac{1}{qN} - x^2 q N\big) = \frac{1 - q}{q N}(1 - x q N)^2$,
  - $B^2$: $\big(x^2 + \frac{2x}{N} + 2 x^3 q^2 N + x^2 q^2\big) - \big(x^2 q^2 + \frac{2x}{N} + 2 x^3 q^2 N + x^2\big) = 0$,
  - $B^3$: $\big(-\frac{x^2}{N} - x^4 q^2 N - 2 x^3 q^2\big) - \big(-\frac{x^2 q}{N} - x^4 q^3 N - 2 x^3 q^2\big) = -\frac{1 - q}{q N} x^2 q (1 - x q N)^2$,
  - $B^4$: $x^4 q^2 - x^4 q^2 = 0$.
  Hence this difference equals $\frac{(1 - q) B}{q N} (1 - x q N)^2 (1 - x^2 q B^2)$. Multiplying by $-\frac{1 + x q N}{1 - x q N}$ gives $-\frac{(1 - q) B}{q N}(1 - x^2 q^2 N^2)(1 - x^2 q B^2)$, so $\big(\frac{F_x(n+1, b)}{F_x(n, b)} - 1\big) + R_x(n, b) - R_x(n, b+1)\frac{F_x(n, b+1)}{F_x(n, b)} = 0$ identically.
- Finally, summing (1) over $0 \le b \le M$ and $0 \le n \le M - 1$ gives
  $$\sum_{b=0}^{M} F_x(M, b) - \sum_{b=0}^{M} F_x(0, b) = \sum_{n=0}^{M-1} G_x(n, M+1) - \sum_{n=0}^{M-1} G_x(n, 0).$$
  Since $F_x(M, b) = 0$ for $0 \le b < M$ and $G_x(n, 0) = 0$ for all $n \ge 0$, this yields (2). $\square$

Note that specializing $x = q^{2am}$ in $F_x$ and $G_x$ recovers the unshifted $q$-WZ pair $F(n, k) := F_1(n, k)$, $G(n, k) := G_1(n, k)$ shifted by $am$ (no pole is encountered because every denominator factor has exponent not divisible by $m$ when $0 \le b \le M$, $0 \le n \le M-1$):
$$F(am + n, am + b) = P_{am}(q)^2 P_{2am}(q) \, F_{q^{2am}}(n, b), \qquad G(am + n, am + b) = P_{am}(q)^2 P_{2am}(q) \, G_{q^{2am}}(n, b). \tag{3}$$
In particular, setting $C_a(q) := \frac{P_{am}(q)^2}{P_{2am}(q)}$, equation (2) at $x = q^{2am}$ gives the exact decomposition of the block-$a$ sum $S_{m, a}(q) := \sum_{b=0}^{M} F(0, am + b)$ into three pieces:
$$S_{m, a}(q) = \underbrace{C_a(q) F(am + M, am + M)}_{\text{Piece A}} \;-\; \underbrace{C_a(q) \sum_{n=am}^{am+M-1} G(n, am + M + 1)}_{\text{Piece B}} \;+\; \underbrace{\sum_{b=0}^{M} \big(F(0, am + b) - C_a(q) F(am, am + b)\big)}_{\text{Piece C}}. \tag{4}$$

#### Lemma 2 (Symmetric $x$-Deformation via Jackson's $_6\phi_5$ Summation)
For an indeterminate $x$ and odd $m = 2M + 1 \ge 1$, define
$$\mathcal{M}(x; q) := \sum_{b=0}^{M} \frac{1 - x^2 q^{4b+1}}{1 - q} \, \frac{(x^2 q; q^2)_b (q; q^2)_b}{(x^2 q^2; q^2)_b (q^2; q^2)_b} \, \frac{(x^2 q^{1+m}; q^2)_b (q^{1-m}; q^2)_b}{(x^2 q^{2+m}; q^2)_b (q^{2-m}; q^2)_b}.$$
Then, identically in $x$ and $q$,
$$\mathcal{M}(x; q) = \frac{1 - x^2 q^m}{1 - q} \, \frac{(x^2 q; q^2)_M (q^{1-m}; q^2)_M}{(x^2 q^2; q^2)_M (q^{2-m}; q^2)_M}. \tag{5}$$

*Proof.* Recall Jackson's terminating very-well-poised $_6\phi_5$ summation formula (Gasper & Rahman, *Basic Hypergeometric Series*, 2nd ed., 2004, Appendix `(II.21)`):
$$\sum_{b=0}^{M} \frac{(1 - A \hat{q}^{2b})(A; \hat{q})_b (B; \hat{q})_b (C; \hat{q})_b (\hat{q}^{-M}; \hat{q})_b}{(1 - A)(\hat{q}; \hat{q})_b (A\hat{q}/B; \hat{q})_b (A\hat{q}/C; \hat{q})_b (A\hat{q}^{M+1}; \hat{q})_b} \left(\frac{A \hat{q}^{M+1}}{BC}\right)^b = \frac{(A\hat{q}; \hat{q})_M (A\hat{q}/BC; \hat{q})_M}{(A\hat{q}/B; \hat{q})_M (A\hat{q}/C; \hat{q})_M}.$$
Substitute $\hat{q} = q^2$, $A = x^2 q$, $B = q$, $C = x^2 q^{1+m}$, noting $\hat{q}^{-M} = q^{1-m}$, $A\hat{q}^{M+1}/(BC) = x^2 q^{m+2}/(x^2 q^{m+2}) = 1$, $A\hat{q}/B = x^2 q^2$, $A\hat{q}/C = q^{2-m}$, $A\hat{q}^{M+1} = x^2 q^{2+m}$, and $A\hat{q}/(BC) = q^{1-m}$. Multiplying both sides by $\frac{1 - x^2 q}{1 - q}$ and using $(1 - x^2 q)(x^2 q^3; q^2)_M = (x^2 q; q^2)_{M+1} = (1 - x^2 q^m)(x^2 q; q^2)_M$ yields (5). $\square$

---

### Step 2: Evaluation of Piece A Modulo $\Phi_m(q)^4$

#### Lemma 3 (Piece A Congruence)
For every odd $m = 2M + 1 \ge 3$ and every integer $a \ge 0$,
$$C_a(q) F(am + M, am + M) \;\equiv\; q^{(1-m)/2} [m]_q [4a+1]_{q^m} P_a(q^m)^4 \pmod{\Phi_m(q)^4}. \tag{6}$$

*Proof.* First observe a purely algebraic unit-product lemma in $\mathcal{R}_m$: for any $u \in \mathcal{R}_m$ with $1 - u \in \mathcal{R}_m^\times$ and any finite multisets of integers $(c_r, e_r)$ satisfying $\sum_r c_r = \sum_r c_r e_r = \sum_r c_r e_r^2 = 0$,
$$\prod_r \big(1 - (1 + \delta)^{e_r} u\big)^{c_r} \equiv 1 \pmod{\delta^3}. \tag{7}$$
Indeed, setting $\alpha := \frac{u}{1 - u} \in \mathcal{R}_m$, we have $\frac{1 - (1+\delta)^e u}{1 - u} = 1 - \alpha e \delta - \alpha \binom{e}{2}\delta^2 + O(\delta^3)$. On the multiplicative group $1 + \delta \mathcal{R}_m / (\delta^3)$, the truncated logarithm $L(1 + A\delta + B\delta^2) := A\delta + (B - \frac{1}{2}A^2)\delta^2$ is an injective group homomorphism into $(\delta \mathcal{R}_m / (\delta^3), +)$, and
$$L\!\left(\frac{1 - (1+\delta)^e u}{1 - u}\right) = \left(-\alpha \delta + \frac{\alpha}{2}\delta^2\right) e - \frac{\alpha(\alpha+1)}{2} \delta^2 e^2 \pmod{\delta^3}.$$
Summing with weights $c_r$ yields $0 \pmod{\delta^3}$, and $\sum c_r = 0$ cancels $(1 - u)^{\sum c_r} = 1$, proving (7).

Now rewrite Piece A using $P_k(q) = (q; q^2)_k / (q^2; q^2)_k$ and $2M = m - 1$:
$$C_a(q) F(am + M, am + M) = [4am + 2m - 1]_q \, P_{am}(q)^4 \cdot \left(\frac{(q^{2am+1}; q^2)_M}{(q^{2am+2}; q^2)_M}\right)^2 \cdot \frac{(q^{4am+1}; q^2)_{m-1}}{(q^{4am+2}; q^2)_{m-1}}.$$
Multiply $[4am + 2m - 1]_q = \frac{1 - q^{4am+2m-1}}{1 - q}$ into $(q^{4am+1}; q^2)_{m-1}$ to complete the full $m$-block $(q^{4am+1}; q^2)_m$, whose unique factor vanishing at $q^m = 1$ is $1 - q^{(4a+1)m} = (1 - q)[m]_q [4a+1]_{q^m}$. Extracting this factor and writing $U_a(q) := P_{am}(q)/P_a(q^m)$ yields
$$C_a(q) F(am + M, am + M) = [m]_q [4a+1]_{q^m} P_a(q^m)^4 \cdot Q_a(q),$$
where
$$Q_a(q) := U_a(q)^4 \cdot \left(\frac{(q^{2am+1}; q^2)_M}{(q^{2am+2}; q^2)_M}\right)^2 \cdot \frac{\prod_{\substack{r=0 \\ r \ne M}}^{m-1} (1 - q^{4am + 2r + 1})}{\prod_{r=0}^{m-2} (1 - q^{4am + 2r + 2})}.$$
Since $[m]_q [4a+1]_{q^m} \in \Phi_m(q)\mathcal{R}_m$ and $P_a(q^m) \in \mathcal{R}_m$, it suffices to prove $Q_a(q) \equiv q^{(1-m)/2} \pmod{\delta^3}$.

In each factor of $Q_a(q)$, separate the residue classes $s \in \{1, \dots, m-1\}$ by parity and pair each even residue $s$ with the odd residue $t := m - s \in \{1, 3, \dots, m-2\}$ using the identity
$$1 - y^k q^{m-t} = 1 - y^{k+1} q^{-t} = -y^{k+1} q^{-t} (1 - y^{-(k+1)} q^t) \qquad (y = q^m = 1 + \delta).$$
Explicitly:
1. For each block $i \in \{0, \dots, a-1\}$ in $U_a(q) = \prod_{i=0}^{a-1} \frac{\prod_{r \ne M}(1 - q^{2im+2r+1})}{\prod_{r=0}^{m-2}(1 - q^{2im+2r+2})}$, the odd residues $t \in [1, m-2]$ appear as $1 - y^{2i} q^t$ in the numerator ($r < M$) and $1 - y^{2i+1} q^t$ in the denominator ($r \ge M$), while the even residues $m - t$ appear as $1 - y^{2i+1} q^{m-t}$ in the numerator ($r > M$) and $1 - y^{2i} q^{m-t}$ in the denominator ($r < M$). Hence
   $$U_a(q)^4 = \prod_{\substack{t=1 \\ t \text{ odd}}}^{m-2} y^{4a} \prod_{i=0}^{a-1} \left(\frac{(1 - y^{2i} q^t)(1 - y^{-(2i+2)} q^t)}{(1 - y^{2i+1} q^t)(1 - y^{-(2i+1)} q^t)}\right)^4.$$
   (All minus signs cancel in the 4th power.)
2. In the second factor, $2r + 1$ runs over odd $t \in [1, m-2]$ and $2r + 2$ runs over even $m - t$:
   $$\left(\frac{(q^{2am+1}; q^2)_M}{(q^{2am+2}; q^2)_M}\right)^2 = \prod_{\substack{t=1 \\ t \text{ odd}}}^{m-2} y^{-4a-2} q^{2t} \frac{(1 - y^{2a} q^t)^2}{(1 - y^{-(2a+1)} q^t)^2}.$$
   (Minus signs cancel in the square.)
3. In the third factor, the exact same split as a single block of $U_a(q)$ with $2i$ replaced by $4a$ gives
   $$\frac{\prod_{r \ne M}(1 - q^{4am+2r+1})}{\prod_{r=0}^{m-2}(1 - q^{4am+2r+2})} = \prod_{\substack{t=1 \\ t \text{ odd}}}^{m-2} y \frac{(1 - y^{4a} q^t)(1 - y^{-(4a+2)} q^t)}{(1 - y^{4a+1} q^t)(1 - y^{-(4a+1)} q^t)}.$$
   (One minus sign in numerator cancels one in denominator.)

Multiplying all three gives $Q_a(q) = \left(\prod_{t \text{ odd}} y^{-1} q^{2t}\right) \prod_{t \text{ odd}} H_{a, t}(y)$, where
$$H_{a, t}(y) := \left(\prod_{i=0}^{a-1} \frac{(1 - y^{2i} q^t)(1 - y^{-(2i+2)} q^t)}{(1 - y^{2i+1} q^t)(1 - y^{-(2i+1)} q^t)}\right)^4 \frac{(1 - y^{2a} q^t)^2}{(1 - y^{-(2a+1)} q^t)^2} \frac{(1 - y^{4a} q^t)(1 - y^{-(4a+2)} q^t)}{(1 - y^{4a+1} q^t)(1 - y^{-(4a+1)} q^t)}.$$
For each odd $t \in [1, m-2]$, the weights $(c_r, e_r)$ of $H_{a, t}(y)$ satisfy:
- $\sum c_r = 0 + (2 - 2) + 0 = 0$;
- $\sum c_r e_r = 4 \sum_{i=0}^{a-1} \big(2i - (2i+2) - (2i+1) + (2i+1)\big) + \big(2(2a) + 2(2a+1)\big) + \big(4a - (4a+2) - (4a+1) + (4a+1)\big) = -8a + (8a + 2) - 2 = 0$;
- $\sum c_r e_r^2 = 4 \sum_{i=0}^{a-1} \big((2i)^2 + (2i+2)^2 - 2(2i+1)^2\big) + \big(2(2a)^2 - 2(2a+1)^2\big) + \big((4a)^2 + (4a+2)^2 - 2(4a+1)^2\big) = 8a + (-8a - 2) + 2 = 0$.

By (7), $H_{a, t}(q^m) \equiv 1 \pmod{\delta^3}$ for every odd $t$. Finally, the prefactor exponent is
$$\sum_{j=0}^{M-1} \big(2(2j+1) - m\big) = 2 M^2 - m M = M(2M - m) = -M = \frac{1 - m}{2},$$
so $\prod_{t \text{ odd}} y^{-1} q^{2t} = q^{(1-m)/2}$. Hence $Q_a(q) \equiv q^{(1-m)/2} \pmod{\Phi_m(q)^3}$, proving (6). $\square$

Moreover, in each block $i \in \{0, \dots, a-1\}$ of $U_a(q) = \prod_{i=0}^{a-1} \frac{\prod_{r \ne M}(1 - q^{2im+2r+1})}{\prod_{r=0}^{m-2}(1 - q^{2im+2r+2})}$, because $m$ is odd, both $(2r+1) \bmod m$ ($r \in \{0,\dots,m-1\}\setminus\{M\}$) and $(2r+2) \bmod m$ ($r \in \{0,\dots,m-2\}$) run bijectively over $\{1, 2, \dots, m-1\}$. Hence every factor $1 - q^s$ ($1 \le s \le m-1$) appears once in the numerator and once in the denominator modulo $\Phi_m(q)$, giving $U_a(q) \equiv 1 \pmod{\Phi_m(q)}$. Since $P_a(q^m) \equiv \frac{(\frac{1}{2})_a}{a!} \pmod{\Phi_m(q)}$ (as $\frac{1 - q^{(2i+1)m}}{1 - q^{(2i+2)m}} = \frac{[2i+1]_{q^m}}{[2i+2]_{q^m}} \equiv \frac{2i+1}{2i+2} \pmod{\Phi_m(q)}$), we obtain
$$P_{am}(q) \equiv \frac{\left(\frac{1}{2}\right)_a}{a!} \pmod{\Phi_m(q)}. \tag{8}$$

---

### Step 3: Evaluation of Piece B Modulo $\Phi_m(q)^4$

#### Lemma 4 (Elementary Cyclotomic Sum)
For any odd integer $m = 2M + 1 \ge 3$ and any primitive $m$-th root of unity $\zeta$,
$$\sum_{j=0}^{M-1} \frac{\zeta^{j+1}(1 + \zeta^{2j+1})}{(1 - \zeta^{2j+1})^2} = \frac{m^2 - 1}{24} \, \zeta^{-M}. \tag{9}$$

*Proof.* Set $\omega := \zeta^{M+1} = \zeta^{-M}$. Since $\gcd(M+1, 2M+1) = 1$, $\omega$ is also a primitive $m$-th root of unity, with $\omega^2 = \zeta$ and $\zeta^{j+1} = \omega \cdot \omega^{2j+1}$. Dividing (9) by $\omega = \zeta^{-M}$, we must show
$$\sum_{j=0}^{M-1} \frac{\omega^{2j+1}(1 + \omega^{4j+2})}{(1 - \omega^{4j+2})^2} = \frac{m^2 - 1}{24}.$$
By the partial fraction identity $\frac{u(1+u^2)}{(1-u^2)^2} = \frac{1}{2}\left(\frac{u}{(1-u)^2} + \frac{u}{(1+u)^2}\right)$ and the inversion symmetry $u \mapsto u^{-1}$ (which maps $\{\omega^{2j+1} : 0 \le j \le M-1\}$ bijectively to $\{\omega^{2j+2} : 0 \le j \le M-1\}$ while preserving both $\frac{u}{(1-u)^2}$ and $\frac{u}{(1+u)^2}$), the left-hand side equals
$$\frac{1}{4} \sum_{r=1}^{m-1} \frac{\omega^r}{(1 - \omega^r)^2} - \frac{1}{4} \sum_{r=1}^{m-1} \frac{-\omega^r}{(1 - (-\omega^r))^2}.$$
For any polynomial $P(z) = \prod_{i=1}^d (z - \alpha_i)$ with $P(1) \ne 0$, logarithmic differentiation gives
$$\sum_{i=1}^d \frac{\alpha_i}{(1 - \alpha_i)^2} = -\left.\frac{d}{dz}\!\left(z \frac{P'(z)}{P(z)}\right)\right|_{z=1}.$$
- For $P_1(z) = \frac{z^m - 1}{z - 1} = \sum_{k=0}^{m-1} z^k$ (roots $\omega^r$, $1 \le r \le m-1$): $P_1(1) = m$, $P_1'(1) = \frac{m(m-1)}{2}$, $P_1''(1) = \frac{m(m-1)(m-2)}{3}$, whence
  $$\sum_{r=1}^{m-1} \frac{\omega^r}{(1 - \omega^r)^2} = -\left(\frac{m-1}{2} + \frac{(m-1)(m-2)}{3} - \frac{(m-1)^2}{4}\right) = -\frac{m^2 - 1}{12}.$$
- For $P_2(z) = \frac{z^m + 1}{z + 1}$ (roots $-\omega^r$, $1 \le r \le m-1$): $z \frac{P_2'(z)}{P_2(z)} = \frac{m z^m}{z^m + 1} - \frac{z}{z + 1}$, so differentiating at $z = 1$ gives
  $$\sum_{r=1}^{m-1} \frac{-\omega^r}{(1 - (-\omega^r))^2} = -\left(\frac{m^2}{4} - \frac{1}{4}\right) = -\frac{m^2 - 1}{4}.$$
Combining both yields $\frac{1}{4}\left(-\frac{m^2-1}{12}\right) - \frac{1}{4}\left(-\frac{m^2-1}{4}\right) = \frac{m^2-1}{24}$. $\square$

#### Lemma 5 (Piece B Congruence)
For every odd $m = 2M + 1 \ge 3$ and every integer $a \ge 0$,
$$-C_a(q) \sum_{n=am}^{am+M-1} G(n, am + M + 1) \;\equiv\; \frac{(m^2 - 1)(1 - q)^2}{24} \, q^{(1-m)/2} [m]_q^3 \, (4a+1)(2a+1)^2 \left(\frac{\left(\frac{1}{2}\right)_a}{a!}\right)^4 \pmod{\Phi_m(q)^4}. \tag{10}$$

*Proof.* Write $n = am + j$ with $0 \le j \le M - 1$. By definition,
$$-C_a(q) G(am+j, am+M+1) = \frac{1 + q^{2am+2j+1}}{(1-q)(1-q^{2am+2j+1})} (1 - q^{2am+m+1})^2 \, P_{am}(q)^2 \, P_{am+M+1}(q)^2 \, \frac{P_{2am+M+1+j}(q)}{P_{2am}(q)} \, P_{M-j}(q).$$
We extract the three factors divisible by $\Phi_m(q)$:
1. $P_{am+M+1}(q) = P_{am}(q) \frac{(q^{2am+1}; q^2)_M (1 - q^{(2a+1)m})}{(q^{2am+2}; q^2)_{M+1}}$. Since $1 - q^{(2a+1)m} \equiv (2a+1)(1 - q^m) \pmod{\Phi_m(q)^2}$, squaring gives
   $$P_{am+M+1}(q)^2 \equiv (2a+1)^2 (1 - q^m)^2 \, P_{am}(q)^2 \, \frac{(q; q^2)_M^2}{(q^2; q^2)_{M+1}^2} \pmod{\Phi_m(q)^3}.$$
2. $\frac{P_{2am+M+1+j}(q)}{P_{2am}(q)} = \frac{(q^{4am+1}; q^2)_M (1 - q^{(4a+1)m}) (q^{4am+m+2}; q^2)_j}{(q^{4am+2}; q^2)_{M+1+j}}$. Since $1 - q^{(4a+1)m} \equiv (4a+1)(1 - q^m) \pmod{\Phi_m(q)^2}$ and $q^{4am+m+2} \equiv q^2 \pmod{\Phi_m(q)}$,
   $$\frac{P_{2am+M+1+j}(q)}{P_{2am}(q)} \equiv (4a+1)(1 - q^m) \, \frac{(q; q^2)_M (q^2; q^2)_j}{(q^2; q^2)_{M+1+j}} \pmod{\Phi_m(q)^2}.$$
3. All remaining factors are units in $\mathcal{R}_m$ whose residues modulo $\Phi_m(q)$ are independent of $a$ except for $P_{am}(q)^4 \equiv \left(\frac{(\frac{1}{2})_a}{a!}\right)^4 \pmod{\Phi_m(q)}$ by (8).

Multiplying these factors together yields
$$-C_a(q) \sum_{j=0}^{M-1} G(am+j, am+M+1) \equiv (4a+1)(2a+1)^2 \left(\frac{\left(\frac{1}{2}\right)_a}{a!}\right)^4 \left(-\sum_{j=0}^{M-1} G(j, M+1)\right) \pmod{\Phi_m(q)^4}.$$
It remains to evaluate $-\sum_{j=0}^{M-1} G(j, M+1)$ modulo $\Phi_m(q)^4$. Pulling out $\frac{(1 - q^m)^3}{1 - q} = (1 - q)^2 [m]_q^3$ and canceling $(1 - q^{2M+2})^2$ against $(q^2; q^2)_{M+1}^2 = (1 - q^{2M+2})^2 (q^2; q^2)_M^2$, the remaining coefficient modulo $\Phi_m(q)$ for each $j$ is
$$T_j := \frac{1 + q^{2j+1}}{1 - q^{2j+1}} \cdot P_M(q)^3 \cdot \frac{(q^2; q^2)_j}{(q^{m+1}; q^2)_{j+1}} \cdot P_{M-j}(q) \pmod{\Phi_m(q)}.$$
At $q = \zeta$ (any primitive $m$-th root of unity, so $\zeta^m = 1$):
- Reversing $r \mapsto M - 1 - r$ in $(\zeta^2; \zeta^2)_M$ gives $1 - \zeta^{2(M-1-r)+2} = 1 - \zeta^{m - (2r+1)} = -\zeta^{-(2r+1)}(1 - \zeta^{2r+1})$, so $(\zeta^2; \zeta^2)_M = (-1)^M \zeta^{-M^2}(\zeta; \zeta^2)_M$, hence $P_M(\zeta) = (-1)^M \zeta^{M^2}$ and $P_M(\zeta)^4 = \zeta^{4M^2} = \zeta^{(m-1)^2} = \zeta$.
- Next, $(\zeta^{m+1}; \zeta^2)_{j+1} = (\zeta; \zeta^2)_{j+1}$, and
  $$\frac{P_{M-j}(\zeta)}{P_M(\zeta)} = \frac{(\zeta^{2M-2j+2}; \zeta^2)_j}{(\zeta^{2M-2j+1}; \zeta^2)_j} = \frac{(\zeta^{1-2j}; \zeta^2)_j}{(\zeta^{-2j}; \zeta^2)_j} = \frac{(-1)^j \zeta^{-j^2} (\zeta; \zeta^2)_j}{(-1)^j \zeta^{-j(j+1)} (\zeta^2; \zeta^2)_j} = \zeta^j \frac{(\zeta; \zeta^2)_j}{(\zeta^2; \zeta^2)_j}.$$
Substituting both into $T_j$ cancels every $q$-Pochhammer product completely:
$$T_j(\zeta) = \frac{1 + \zeta^{2j+1}}{1 - \zeta^{2j+1}} \cdot P_M(\zeta)^4 \cdot \frac{\zeta^j}{1 - \zeta^{2j+1}} = \frac{\zeta^{j+1}(1 + \zeta^{2j+1})}{(1 - \zeta^{2j+1})^2}.$$
Summing over $j = 0, \dots, M-1$ via Lemma 4 gives $\sum_{j=0}^{M-1} T_j(\zeta) = \frac{m^2 - 1}{24} \zeta^{-M} = \frac{m^2 - 1}{24} \zeta^{(1-m)/2}$. Since $\zeta$ is an arbitrary root of the irreducible polynomial $\Phi_m(q)$, this proves (10). $\square$

*(Remark: Setting $a = 0$ in (4), Lemma 3, and Lemma 5 yields $S_{m, 0}(q) \equiv q^{(1-m)/2}[m]_q + \frac{(m^2-1)(1-q)^2}{24} q^{(1-m)/2}[m]_q^3 \pmod{\Phi_m(q)^4}$, recovering the $\Phi_m(q)^4$ part of Guo & Wang's (2019) $r = 1$ congruence, which they proved modulo the stronger modulus $[m]_q\Phi_m(q)^3$.)*

---

### Step 4: Evaluation of Piece C Modulo $\Phi_m(q)^4$

Define the harmonic-weighted sum
$$H(x, b) := \sum_{r=0}^{b-1} \left(\frac{q^{2r+1}}{(1 - x q^{2r+1})^2} - \frac{q^{2r+2}}{(1 - x q^{2r+2})^2}\right), \qquad J(x; q) := \sum_{b=0}^{M} \frac{1 - x^2 q^{4b+1}}{1 - q} \, \frac{(xq; q^2)_b^4}{(xq^2; q^2)_b^4} \, H(x, b).$$
For every $b \in \{0, \dots, M\}$, every exponent $2r+1, 2r+2$ ($0 \le r \le b-1$) lies in $\{1, \dots, m-1\}$, so all denominators of $H(x, b)$ and $J(x; q)$ are units in $\mathcal{R}_m$ both at $x = 1$ and at $x = q^{2am}$ (since $q^{2am} \equiv 1 \pmod{\Phi_m(q)}$).

#### Lemma 6 (Derivative Bridge and Piece C Congruence)
For every odd $m = 2M + 1 \ge 3$:
1. $J(1; q) \equiv \frac{m^2 - 1}{24} \, q^{(1-m)/2} [m]_q \pmod{\Phi_m(q)^2}$.
2. $J'(1; q) := \left.\frac{\partial}{\partial x} J(x; q)\right|_{x=1} \equiv -\frac{m^2 - 1}{12} \cdot \frac{q^{(1-m)/2}}{1 - q} \pmod{\Phi_m(q)}$.
3. For every integer $a \ge 0$, Piece C satisfies
   $$\sum_{b=0}^{M} \big(F(0, am+b) - C_a(q) F(am, am+b)\big) \;\equiv\; \frac{(m^2 - 1)(1 - q)^2}{24} \, q^{(1-m)/2} [m]_q^3 \, \cdot 4a^2(4a+1)\left(\frac{\left(\frac{1}{2}\right)_a}{a!}\right)^4 \pmod{\Phi_m(q)^4}. \tag{11}$$

*Proof.* Define the unshifted companion of $\mathcal{M}(x; q)$ from Lemma 2 by
$$\mathcal{M}_0(x; q) := \sum_{b=0}^{M} T_b(x; q), \qquad T_b(x; q) := \frac{1 - x^2 q^{4b+1}}{1 - q} \, \frac{(x^2 q; q^2)_b^2 (q; q^2)_b^2}{(x^2 q^2; q^2)_b^2 (q^2; q^2)_b^2}.$$
Set $x = 1 + \varepsilon$ and $q^m = 1 + \delta$. For any $u \in \mathcal{R}_m$ with $1 - u \in \mathcal{R}_m^\times$, define
$$f(u; \varepsilon, \delta) := \frac{(1 - (1+\varepsilon)^2 u(1+\delta))(1 - u/(1+\delta))}{(1 - (1+\varepsilon)^2 u)(1 - u)}.$$
Using $1 - \frac{u}{1+\delta} = (1-u)\left(1 + \frac{u}{1-u}(\delta - \delta^2) + O(\delta^3)\right)$ and $\frac{(1+\varepsilon)^2 u}{1 - (1+\varepsilon)^2 u} = \frac{u}{1-u} + \frac{2u}{(1-u)^2}\varepsilon + O(\varepsilon^2)$, direct multiplication modulo the ideal $(\varepsilon^2, \delta^3)$ gives
$$f(u; \varepsilon, \delta) \equiv 1 - \frac{2u}{(1-u)^2}\varepsilon\delta - \frac{u}{(1-u)^2}\delta^2 - \frac{2u^2}{(1-u)^3}\varepsilon\delta^2 \pmod{(\varepsilon^2, \delta^3)}.$$
Since all pairwise products among $\{\varepsilon\delta, \delta^2, \varepsilon\delta^2\}$ lie in $(\varepsilon^2, \delta^3)$, the ratio of products is purely additive modulo $(\varepsilon^2, \delta^3)$:
$$\prod_{r=0}^{b-1} \frac{f(q^{2r+1}; \varepsilon, \delta)}{f(q^{2r+2}; \varepsilon, \delta)} \equiv 1 - 2\varepsilon\delta H(1, b) - \delta^2 H(1, b) - \varepsilon\delta^2 H'(1, b) \pmod{(\varepsilon^2, \delta^3)},$$
where $H'(1, b) = \left.\frac{\partial}{\partial x} H(x, b)\right|_{x=1} = \sum_{r=0}^{b-1}\left(\frac{2 q^{4r+2}}{(1-q^{2r+1})^3} - \frac{2 q^{4r+4}}{(1-q^{2r+2})^3}\right)$.

Moreover, since $(1 - x^2 u)(1 - u) - (1 - x u)^2 = -u(x - 1)^2 = O(\varepsilon^2)$, we have $T_b(x; q) \equiv F_x(0, b) \equiv \frac{1 - x^2 q^{4b+1}}{1-q} \frac{(xq;q^2)_b^4}{(xq^2;q^2)_b^4} \pmod{\varepsilon^2}$. In particular,
$$\mathcal{M}_0(1; q) = \mathcal{K}_0(1; q) = S_{m, 0}(q), \qquad \mathcal{M}_0'(1; q) = \mathcal{K}_0'(1; q), \qquad \sum_{b=0}^{M} \left.\frac{\partial}{\partial x}\!\big(T_b(x; q) H(x, b)\big)\right|_{x=1} = J'(1; q).$$
Multiplying the product expansion by $T_b(x; q) = T_b(1; q) + \varepsilon T_b'(1; q) + O(\varepsilon^2)$ and summing over $b = 0, \dots, M$ gives
$$\mathcal{M}(x; q) - \mathcal{M}_0(x; q) \equiv -\delta^2 J(1; q) + \varepsilon \big(-2\delta J(1; q) - \delta^2 J'(1; q)\big) \pmod{(\varepsilon^2, \delta^3)}. \tag{12}$$

**Proof of (1):** Evaluating $\mathcal{M}(1; q)$ from Lemma 2 uses $(q^{1-m};q^2)_M = (-1)^M q^{-M(M+1)}(q^2;q^2)_M$ and $(q^{2-m};q^2)_M = (-1)^M q^{-M^2}(q;q^2)_M$, so their ratio cancels $(q;q^2)_M/(q^2;q^2)_M$ and leaves
$$\mathcal{M}(1; q) = \frac{1-q^m}{1-q}\cdot q^{-M} = q^{(1-m)/2}[m]_q.$$
At $\varepsilon = 0$, the factor $f(u; 0, \delta)$ simplifies exactly to
$$f(u; 0, \delta) = \frac{(1-u(1+\delta))(1-u/(1+\delta))}{(1-u)^2} = 1 - \frac{u}{(1-u)^2}\frac{\delta^2}{1+\delta} = 1 - \frac{u}{(1-u)^2} q^{-m}\delta^2.$$
Multiplying over $r = 0, \dots, b-1$ and working modulo $\delta^4$ (since all cross-terms carry $\delta^4$) gives
$$\prod_{r=0}^{b-1} \frac{f(q^{2r+1}; 0, \delta)}{f(q^{2r+2}; 0, \delta)} \equiv 1 - q^{-m}\delta^2 H(1, b) \pmod{\delta^4},$$
and hence
$$q^{(1-m)/2}[m]_q - S_{m, 0}(q) = \mathcal{M}(1; q) - \mathcal{M}_0(1; q) \equiv -q^{-m}\delta^2 J(1; q) \pmod{\delta^4}.$$
Comparing with $S_{m, 0}(q) - q^{(1-m)/2}[m]_q \equiv \frac{(m^2-1)(1-q)^2}{24} q^{(1-m)/2}[m]_q^3 \pmod{\delta^4}$ (the $a=0$ case of (4) + Lemmas 3 and 5) and dividing by $q^{-m}\delta^2 = q^{-m}(1-q)^2[m]_q^2 \equiv (1-q)^2[m]_q^2 \pmod{\delta^3}$ gives
$$J(1; q) \equiv \frac{m^2 - 1}{24} \, q^{(1-m)/2}[m]_q \pmod{\Phi_m(q)^2}.$$

**Proof of (2):** Take the $\varepsilon^1$ coefficient of (12) modulo $\delta^3$:
$$\mathcal{M}'(1; q) - \mathcal{K}_0'(1; q) \equiv -2\delta J(1; q) - \delta^2 J'(1; q) \pmod{\delta^3}. \tag{13}$$
By Lemma 1 eq. (2), $\mathcal{K}_0'(1; q) = F_x'(M, M)\big|_{x=1} - \sum_{n=0}^{M-1} G_x'(n, M+1)\big|_{x=1}$. We evaluate the two pieces modulo $\delta^3$:
- *Comparison of $\mathcal{M}'(1; q)$ and $F_x'(M, M)\big|_{x=1}$:* Using (5) and $(1 - x^2 q^{2m-1})(x^2 q; q^2)_{2M} = (1 - x^2 q^m)(x^2 q; q^2)_M (x^2 q^{m+2}; q^2)_M$, we have the exact ratio
  $$\frac{F_x(M, M)}{\mathcal{M}(x; q)} = \prod_{r=0}^{M-1} \frac{(1 - x q^{2r+1})^2}{(1 - x^2 y q^{2r+1})(1 - y^{-1} q^{2r+1})} \cdot \frac{(1 - x^2 y q^{2r+2})(1 - y^{-1} q^{2r+2})}{(1 - x q^{2r+2})^2}.$$
  For each factor $h_u(x, y) := \frac{(1 - xu)^2}{(1 - x^2 y u)(1 - y^{-1} u)}$, we have $h_u(1, y) = 1 + \frac{u}{(1-u)^2}\delta^2 + O(\delta^3)$ and $\left.\frac{\partial}{\partial x} \log h_u(x, y)\right|_{x=1} = \frac{-2u}{1-u} + \frac{2yu}{1-yu} = \frac{2u\delta}{(1-u)^2} + O(\delta^2)$. Therefore
  $$\frac{F_x(M, M)}{\mathcal{M}(x; q)} = 1 + \delta^2 H(1, M) + \varepsilon \big(2\delta H(1, M) + O(\delta^2)\big) + O(\varepsilon^2, \delta^3).$$
  At $q = \zeta$ (any primitive $m$-th root of unity), pairing $r$ with $M - 1 - r$ gives $\zeta^{2(M-1-r)+2} = \zeta^{m-(2r+1)} = \zeta^{-(2r+1)}$, so $\frac{\zeta^{2(M-1-r)+2}}{(1 - \zeta^{2(M-1-r)+2})^2} = \frac{\zeta^{2r+1}}{(1 - \zeta^{2r+1})^2}$, and hence $H(1, M) \equiv 0 \pmod{\Phi_m(q)}$.
  Consequently, $\frac{F_x(M, M)}{\mathcal{M}(x; q)} - 1 \equiv 0 \pmod{(\varepsilon^2, \delta^3, \varepsilon\delta^2)}$, i.e., writing $\frac{F_x(M, M)}{\mathcal{M}(x; q)} = 1 + A(q) + \varepsilon B(q) + O(\varepsilon^2)$ we have $A(q) \in \delta^3 \mathcal{R}_m$ and $B(q) \in \delta^2 \mathcal{R}_m$. Since $\mathcal{M}(1; q) = q^{(1-m)/2}[m]_q \in \delta \mathcal{R}_m$ and $\mathcal{M}'(1; q) \in \mathcal{R}_m$, we obtain
  $$F_x'(M, M)\big|_{x=1} - \mathcal{M}'(1; q) = \mathcal{M}'(1; q) A(q) + \mathcal{M}(1; q) B(q) \in \delta^3 \mathcal{R}_m.$$
- *Derivative of $-\sum_{n=0}^{M-1} G_x(n, M+1)$:* In $-G_x(n, M+1)$, the product $(xq; q^2)_{M+1}^2$ supplies the factor $(1 - x q^m)^2$ (at index $r = M$) and $(x^2 q; q^2)_{M+1+n}$ supplies $(1 - x^2 q^m)$ (at index $r = M$), while the explicit prefactor $(1 - x q^{2b})^2$ at $b = M+1$ is $(1 - x q^{m+1})^2$, which is a unit in $\mathcal{R}_m$ at $x = 1$. Thus every term $-G_x(n, M+1)$ carries $(1 - x q^m)^2(1 - x^2 q^m)$, which vanishes to order $3$ in $\delta$ at $x = 1$ with $x$-derivative $-4 q^m(1 - q^m)^2 \equiv -4(1 - q^m)^2 \pmod{\delta^3}$, while all other factors are units in $\mathcal{R}_m$ whose $x$-derivatives multiply $(1 - q^m)^3 = O(\delta^3)$. Hence, using Lemma 5 at $a = 0$,
  $$\left.\frac{\partial}{\partial x}\!\left(-\sum_{n=0}^{M-1} G_x(n, M+1)\right)\right|_{x=1} \equiv \frac{-4}{1 - q^m} \left(-\sum_{n=0}^{M-1} G(n, M+1)\right) \equiv -\frac{m^2 - 1}{6} (1 - q) q^{(1-m)/2}[m]_q^2 \pmod{\delta^3}.$$

Substituting both evaluations into the left-hand side of (13) gives
$$\mathcal{M}'(1; q) - \mathcal{K}_0'(1; q) \equiv \frac{m^2 - 1}{6} (1 - q) q^{(1-m)/2}[m]_q^2 \pmod{\delta^3}.$$
On the right-hand side of (13), part (1) gives $-2\delta J(1; q) = 2(1-q)[m]_q J(1; q) \equiv \frac{m^2 - 1}{12} (1 - q) q^{(1-m)/2}[m]_q^2 \pmod{\delta^3}$. Subtracting yields
$$-\delta^2 J'(1; q) \equiv \frac{m^2 - 1}{12} (1 - q) q^{(1-m)/2}[m]_q^2 \pmod{\delta^3}.$$
Dividing by $-\delta^2 = -(1 - q)^2[m]_q^2$ gives part (2):
$$J'(1; q) \equiv -\frac{m^2 - 1}{12} \cdot \frac{q^{(1-m)/2}}{1 - q} \pmod{\Phi_m(q)}.$$

**Proof of (3):** Write $x := q^{2am} = (1 + \delta)^{2a}$, so $x - 1 \equiv 2a\delta \pmod{\delta^2}$ and $(x - 1)^2 \equiv 4a^2 \delta^2 = 4a^2(1-q)^2[m]_q^2 \pmod{\delta^3}$. Using (3) and $C_a(q) = P_{am}(q)^2 / P_{2am}(q)$, Piece C equals
$$T_C = P_{am}(q)^4 \sum_{b=0}^{M} \frac{1 - x^2 q^{4b+1}}{1 - q} \, \frac{(xq; q^2)_b^4}{(xq^2; q^2)_b^4} \left(1 - \prod_{r=0}^{b-1} \frac{(1 - x^2 q^{2r+1})(1 - q^{2r+1})}{(1 - x q^{2r+1})^2} \cdot \frac{(1 - x q^{2r+2})^2}{(1 - x^2 q^{2r+2})(1 - q^{2r+2})}\right).$$
By the exact identity $\frac{(1 - x^2 u)(1 - u)}{(1 - x u)^2} = 1 - \frac{u(x-1)^2}{(1 - xu)^2}$ and the fact that all denominators $(1 - x q^{2r+1})$ and $(1 - x q^{2r+2})$ ($0 \le r \le b-1$) are units in $\mathcal{R}_m$ at $x = q^{2am}$, the parenthesis equals $(x - 1)^2 H(x, b) + O((x - 1)^4)$ with the $O((x-1)^4)$ remainder lying in $\delta^4 \mathcal{R}_m$. Hence
$$T_C \equiv P_{am}(q)^4 \, (x - 1)^2 \, J(x; q) \pmod{\delta^4}.$$
Expanding $J(x; q) = J(1; q) + 2a\delta J'(1; q) + O(\delta^2)$ (again valid in $\mathcal{R}_m$ because all denominators of $J(x; q)$ are units at both $x = 1$ and $x = q^{2am}$) and applying parts (1) and (2):
$$J(x; q) \equiv \frac{m^2 - 1}{24} q^{(1-m)/2}[m]_q + 2a\big(-(1-q)[m]_q\big)\left(-\frac{m^2 - 1}{12}\frac{q^{(1-m)/2}}{1 - q}\right) = (4a + 1)\frac{m^2 - 1}{24} q^{(1-m)/2}[m]_q \pmod{\delta^2}.$$
Because $J(x; q) \in \delta \mathcal{R}_m$ and $(x - 1)^2 \in \delta^2 \mathcal{R}_m$, we only need $P_{am}(q)^4 \equiv \left(\frac{(\frac{1}{2})_a}{a!}\right)^4 \pmod{\delta}$ (by (8)) and $(x - 1)^2 \equiv 4a^2(1-q)^2[m]_q^2 \pmod{\delta^3}$. Multiplying gives (11). $\square$

---

### Step 5: Proofs of Theorems 1, 2, 3, 4, and 5

*Proof of Theorem 1.* Substitute Lemmas 3, 5, and 6(3) into the exact decomposition (4) and add the polynomial coefficients of Pieces B and C:
$$(4a + 1)(2a + 1)^2 + 4a^2(4a + 1) = (4a + 1)(8a^2 + 4a + 1). \qquad \square$$

*Proof of Theorem 2.* Let $m, N \ge 1$ be odd integers, and decompose $k = am + b$ with $0 \le b \le m - 1$. For any $b \in \{\frac{m+1}{2}, \dots, m - 1\}$, the numerator $(q; q^2)_{am+b}$ contains the factor $1 - q^{(2a+1)m} \in \Phi_m(q)\mathcal{R}_m$, while the denominator $(q^2; q^2)_{am+b}$ has the same $\Phi_m(q)$-valuation as $(q^2; q^2)_{am}$ (since $m$ is odd and $1 \le b < m$). Because $P_{am}(q) \in \mathcal{R}_m$, it follows that $P_{am+b}(q) \in \Phi_m(q)\mathcal{R}_m$, and therefore $P_{am+b}(q)^4 \equiv 0 \pmod{\Phi_m(q)^4}$ for every $\frac{m+1}{2} \le b \le m - 1$.

Thus modulo $\Phi_m(q)^4$, the sum $L_d(mN; q)$ ($d \in \{1, 2\}$) equals the sum of the block-$a$ sums from Theorem 1 over $0 \le a \le K_d$, where $K_2 := \frac{N-1}{2}$ and $K_1 := N - 1$. Observe the exact telescoping identity for $t_a := \left(\frac{(\frac{1}{2})_a}{a!}\right)^4$: since $(2a + 1)\frac{(\frac{1}{2})_a}{a!} = 2(a + 1)\frac{(\frac{1}{2})_{a+1}}{(a+1)!}$, we have $(2a+1)^4 t_a = (2a+2)^4 t_{a+1}$, and hence
$$(4a + 1)(8a^2 + 4a + 1) t_a = \big((2a+1)^4 - (2a)^4\big) t_a = (2a+2)^4 t_{a+1} - (2a)^4 t_a.$$
Summing from $a = 0$ to $K$ yields
$$\sum_{a=0}^{K} (4a + 1)(8a^2 + 4a + 1) t_a = (2K + 2)^4 t_{K+1} = (2K + 1)^4 t_K.$$
- For $d = 2$ ($K = \frac{N-1}{2}$), $(2K + 1)^4 t_K = N^4 \left(\frac{(\frac{1}{2})_{(N-1)/2}}{(\frac{N-1}{2})!}\right)^4$.
- For $d = 1$ ($K = N - 1$), $(2K + 2)^4 t_{K+1} = (2N)^4 \left(\frac{(\frac{1}{2})_N}{N!}\right)^4$.

Substituting these closed forms into the sum of Theorem 1 over $0 \le a \le K_d$ proves Theorem 2. $\square$

*Proof of Theorems 3, 4, and 5.* Fix an odd prime $p$, an integer $r \ge 1$, and $d \in \{1, 2\}$. Define
$$D_{r, d}(q) := L_d(p^r; q) - q^{(1-p)/2} [p]_q \, L_d(p^{r-1}; q^p).$$
We first determine $D_{r, d}(q)$ modulo $\Phi_{p^j}(q)^4$ for every $j \in \{1, \dots, r\}$:
- Apply Theorem 2 to $L_d(p^r; q)$ with $m = p^j$ and $N = p^{r-j}$:
  $$L_d(p^r; q) \equiv q^{(1-p^j)/2}[p^j]_q L_d(p^{r-j}; q^{p^j}) + \frac{p^{2j} - 1}{24}(1-q)^2 q^{(1-p^j)/2}[p^j]_q^3 \, \tau_{r-j, d} \pmod{\Phi_{p^j}(q)^4},$$
  where $\tau_{s, 2} := p^{4s} \left(\frac{(\frac{1}{2})_{(p^s-1)/2}}{(\frac{p^s-1}{2})!}\right)^4$ and $\tau_{s, 1} := (2p^s)^4 \left(\frac{(\frac{1}{2})_{p^s}}{(p^s)!}\right)^4$.
- For $j = 1$, $q^{(1-p)/2}[p]_q L_d(p^{r-1}; q^p)$ already matches the main term above.
- For $j \ge 2$, apply Theorem 2 to $L_d(p^{r-1}; q^p)$ with base $q^p$, $m = p^{j-1}$, and $N = p^{r-j}$. Since $\Phi_{p^{j-1}}(q^p) = \Phi_{p^j}(q)$, $q^{(1-p)/2} q^{p(1-p^{j-1})/2} = q^{(1-p^j)/2}$, $[p]_q [p^{j-1}]_{q^p} = [p^j]_q$, and $(1 - q^p)^2 [p]_q [p^{j-1}]_{q^p}^3 = (1 - q)^2 [p^j]_q^3$, multiplying by $q^{(1-p)/2}[p]_q$ gives
  $$q^{(1-p)/2}[p]_q L_d(p^{r-1}; q^p) \equiv q^{(1-p^j)/2}[p^j]_q L_d(p^{r-j}; q^{p^j}) + \frac{p^{2j-2} - 1}{24}(1-q)^2 q^{(1-p^j)/2}[p^j]_q^3 \, \tau_{r-j, d} \pmod{\Phi_{p^j}(q)^4}.$$
Subtracting yields, for **every** $j \in \{1, 2, \dots, r\}$,
$$D_{r, d}(q) \equiv \alpha_j \, (1 - q)^2 q^{(1-p^j)/2} [p^j]_q^3 \pmod{\Phi_{p^j}(q)^4}, \qquad \alpha_j := \frac{p^{2j} - p^{2j-2}}{24} \, \tau_{r-j, d}. \tag{14}$$

Now construct a single compensating Laurent polynomial
$$R_{r, d}(q) := \sum_{k=1}^{r} c_k \, E_k(q), \qquad E_k(q) := (1 - q)^2 q^{(1-p^k)/2} [p^k]_q^3 \prod_{i=k+1}^{r} \Phi_{p^i}(q)^4,$$
with rational coefficients $c_r, c_{r-1}, \dots, c_1 \in \mathbb{Q}$ chosen so that $R_{r, d}(q) \equiv D_{r, d}(q) \pmod{\Phi_{p^j}(q)^4}$ for every $j \in \{1, \dots, r\}$.
To evaluate $E_k(q) \pmod{\Phi_{p^j}(q)^4}$:
- If $k < j$, then $\Phi_{p^j}(q)^4$ explicitly divides $E_k(q)$, so $E_k(q) \equiv 0 \pmod{\Phi_{p^j}(q)^4}$.
- If $k \ge j$, then since $q^{p^j} \equiv 1 \pmod{\Phi_{p^j}(q)}$, every higher cyclotomic polynomial satisfies $\Phi_{p^i}(q) = [p]_{q^{p^{i-1}}} \equiv p \pmod{\Phi_{p^j}(q)}$ for all $i > j$. Hence:
  - $q^{(1-p^k)/2} = q^{(1-p^j)/2} (q^{p^j})^{-(p^{k-j}-1)/2} \equiv q^{(1-p^j)/2} \pmod{\Phi_{p^j}(q)}$;
  - $[p^k]_q = [p^j]_q \prod_{i=j+1}^{k} \Phi_{p^i}(q) \equiv p^{k-j} [p^j]_q \pmod{\Phi_{p^j}(q)^2}$, so $[p^k]_q^3 \equiv p^{3(k-j)} [p^j]_q^3 \pmod{\Phi_{p^j}(q)^4}$;
  - $\prod_{i=k+1}^{r} \Phi_{p^i}(q)^4 \equiv p^{4(r-k)} \pmod{\Phi_{p^j}(q)}$.
  Because $[p^j]_q^3$ is already divisible by $\Phi_{p^j}(q)^3$, multiplying these congruences gives
  $$E_k(q) \equiv p^{3(k-j) + 4(r-k)} (1 - q)^2 q^{(1-p^j)/2}[p^j]_q^3 = p^{4(r-j) - (k-j)} (1 - q)^2 q^{(1-p^j)/2}[p^j]_q^3 \pmod{\Phi_{p^j}(q)^4}.$$

Therefore $R_{r, d}(q) \equiv D_{r, d}(q) \pmod{\Phi_{p^j}(q)^4}$ for all $j = 1, \dots, r$ if and only if $(c_k)_{k=1}^r$ satisfies the upper-triangular recursion
$$c_j = \frac{\alpha_j}{p^{4(r-j)}} - \sum_{k=j+1}^{r} \frac{c_k}{p^{k-j}} \qquad (j = r, r-1, \dots, 1). \tag{15}$$

**$p$-Integrality bound (backward induction):**
For every $s \ge 0$, since $\frac{(\frac{1}{2})_K}{K!} = \frac{1}{4^K}\binom{2K}{K} \in \mathbb{Z}_{(p)}$ for odd $p$, we have $v_p(\tau_{s, d} / p^{4s}) \ge 0$ for both $d = 1, 2$. Let $\delta_{p, 3} := 1$ if $p = 3$ and $0$ if $p \ge 5$, so $v_p(24) = \delta_{p, 3}$. Then for every $j \ge 1$,
$$v_p\!\left(\frac{\alpha_j}{p^{4(r-j)}}\right) \ge v_p\!\left(\frac{p^{2j} - p^{2j-2}}{24}\right) = (2j - 2) - \delta_{p, 3} \ge (j - 1) - \delta_{p, 3}.$$
By backward induction on $j = r, r-1, \dots, 1$, we obtain
$$v_p(c_j) \ge (j - 1) - \delta_{p, 3}. \tag{16}$$
For $j = r$, (15) gives $v_p(c_r) = v_p(\alpha_r) \ge (2r - 2) - \delta_{p, 3} \ge (r - 1) - \delta_{p, 3}$. For $j < r$, assuming (16) for all $k > j$, every term in the sum of (15) satisfies
$$v_p\!\left(\frac{c_k}{p^{k-j}}\right) = v_p(c_k) - (k - j) \ge (k - 1 - \delta_{p, 3}) - (k - j) = (j - 1) - \delta_{p, 3}.$$
Hence $v_p(c_j) \ge (j - 1) - \delta_{p, 3}$ for all $j = 1, \dots, r$. In particular, $p^{\delta_{p, 3}} c_j \in \mathbb{Z}_{(p)}$ for every $j = 1, \dots, r$.

**Final specialization $q \to 1$ via monic polynomial division over $\mathbb{Z}_{(p)}[q]$:**
Set $N_r := (p^r - 1)/d$, $N_{r-1} := (p^{r-1} - 1)/d$, and define the clearing polynomial
$$M_r(q) := q^{(p^r - 1)/2} (-q; q)_{N_r}^8 (-q^p; q^p)_{N_{r-1}}^8 \in \mathbb{Z}[q].$$
Because $P_k(q) = \begin{bmatrix} 2k \\ k \end{bmatrix}_q (-q; q)_k^{-2}$ with $\begin{bmatrix} 2k \\ k \end{bmatrix}_q \in \mathbb{Z}[q]$, the product
$$F(q) := p^{\delta_{p, 3}} M_r(q) \big(D_{r, d}(q) - R_{r, d}(q)\big)$$
is a genuine polynomial in $\mathbb{Z}_{(p)}[q]$. By construction, $D_{r, d}(q) - R_{r, d}(q)$ is divisible by $\Phi_{p^j}(q)^4$ in $\mathcal{R}_{p^j}$ for each $j = 1, \dots, r$. Since $\Phi_p(q), \Phi_{p^2}(q), \dots, \Phi_{p^r}(q)$ are pairwise coprime monic irreducible polynomials in $\mathbb{Z}[q]$, their product $P(q) := \prod_{j=1}^r \Phi_{p^j}(q)^4 \in \mathbb{Z}[q]$ is **monic** and divides $F(q)$ in $\mathbb{Q}[q]$. By Euclidean division by a monic polynomial over $\mathbb{Z}_{(p)}$, the quotient $Q(q) := F(q)/P(q)$ lies in $\mathbb{Z}_{(p)}[q]$:
$$p^{\delta_{p, 3}} M_r(q) \big(D_{r, d}(q) - R_{r, d}(q)\big) = Q(q) \prod_{j=1}^r \Phi_{p^j}(q)^4, \qquad Q(q) \in \mathbb{Z}_{(p)}[q].$$
Evaluating at $q = 1$:
- $R_{r, d}(1) = 0$ because every $E_k(q)$ contains the factor $(1 - q)^2$;
- $\Phi_{p^j}(1) = p$ for every $j = 1, \dots, r$, so $\prod_{j=1}^r \Phi_{p^j}(1)^4 = p^{4r}$;
- $M_r(1) = 2^{8(N_r + N_{r-1})} \in \mathbb{Z}_{(p)}^\times$ (since $p$ is odd).

Hence $p^{\delta_{p, 3}} D_{r, d}(1) \in p^{4r} \mathbb{Z}_{(p)}$, giving
$$D_{r, d}(1) = S\!\left(\frac{p^r - 1}{d}\right) - p S\!\left(\frac{p^{r-1} - 1}{d}\right) \equiv 0 \pmod{p^{4r - \delta_{p, 3}}}.$$
For $p \ge 5$, $\delta_{p, 3} = 0$, proving Theorems 3 ($d = 2$) and 4 ($d = 1$). For $p = 3$, $\delta_{3, 3} = 1$, proving Theorem 5. $\square$

---

## 5. Computational Verification Summary

The standalone, stdlib-only script `verify.py` passes under `python -O -W error` (with zero `assert` statements):
1. **Check 1 (Lemma 1):** Exact `Fraction` check of the $x$-shifted $q$-WZ identity and finite telescoping identity for $m \in \{3, 5, 7, 9, 11\}$.
2. **Check 2 (Lemma 2):** Exact `Fraction` check of Jackson's $_6\phi_5$ evaluation of $\mathcal{M}(x; q)$ for $m \in \{3, 5, 7, 9, 11\}$.
3. **Checks 3–6 (Lemmas 3–6, Theorems 1–2):** Large-prime finite-field Laurent-series ($\mathbb{F}_P[[t]]/(t^6)$) verification of Lemma 4, $H_{a,t}(q^m) \equiv 1 \pmod{\Phi_m(q)^3}$, $\mathcal{M}'(1) \equiv F_x'(M, M)|_{x=1} \pmod{\Phi_m(q)^3}$, $(-\sum G_x)'$, Theorem 1 for $m \in \{3, 5, 7, 9, 11, 15\}$, $a \in \{0, 1, 2, 3\}$, and Theorem 2 ($d \in \{1, 2\}$).
4. **Check 7 (Polynomial Divisibility and Peeling Integrality):** Exact $\mathbb{Q}[q]$ Euclidean division confirming $M_r(q)(D_{r,d}(q) - R_{r,d}(q)) / \prod_{j=1}^r \Phi_{p^j}(q)^4 \in \mathbb{Z}_{(p)}[q]$ (and $\frac{1}{3}\mathbb{Z}_{(3)}[q]$ for $p = 3$) with zero remainder for $(p, r, d) \in \{(3, 1, 2), (3, 1, 1), (3, 2, 2), (5, 1, 2), (5, 1, 1)\}$, plus exact rational check of $v_p(c_j) \ge (j - 1) - \delta_{p, 3}$ for all pairs with $p^{r-j} \le 200$.
5. **Check 8 (Theorems 3, 4, 5):** Exact `Fraction` and $\mathbb{Z}/p^{4r+2}\mathbb{Z}$ verification of `(C.3)` and `(CC)` up to $p = 5, r = 4$ (mod $5^{16}$), $p = 7, r = 3$ (mod $7^{12}$), and $p \in \{11, 13, 17, 19, 23, 29, 31\}$, $r = 1, 2$, plus exact $p = 3$ valuation $v_3 = 4r - 1$ for $r = 1, 2, 3, 4, 5$.

---

## 6. Scope and Limitations

- **Resolved completely and unconditionally:** Swisher's Conjecture `(C.3)` (`FORM-22044`, Section 7 of Swisher 2015) for all primes $p \ge 5$ and all $r \ge 1$ modulo $p^{4r}$; Guo & Wang's full-truncation companion `(CC)` for all $p \ge 5$ and all $r \ge 1$ modulo $p^{4r}$; and the $p = 3$ congruence modulo $3^{4r-1}$ for all $r \ge 1$.
- **Not claimed:** Section 7 of Swisher (2015) lists 12 conjecture families `(A.3)`–`(L.3)`. This submission resolves `(C.3)` and `(CC)` only and does not claim resolutions of the other open families.

---

## 7. References

1. H. Swisher, *On the supercongruence conjectures of van Hamme*, Research in the Mathematical Sciences **2** (2015), Article 18, `doi:10.1186/s40687-015-0037-6` (`arXiv:1504.01028v1`).
2. L. Van Hamme, *Some conjectures concerning partial sums of generalized hypergeometric series*, in: *p-Adic Functional Analysis (Nijmegen, 1996)*, Lecture Notes in Pure and Appl. Math. **192**, Dekker, New York, 1997, pp. 223–236.
3. L. Long, *Hypergeometric evaluation identities and supercongruences*, Pacific J. Math. **249** (2011), 405–418.
4. V. J. W. Guo and S.-D. Wang, *Some congruences involving fourth powers of central $q$-binomial coefficients*, Proc. Roy. Soc. Edinburgh Sect. A (2019), `doi:10.1017/prm.2018.96`.
5. V. J. W. Guo, *$q$-Analogues of Dwork-type supercongruences*, `arXiv:1910.07551v2` (2019).
6. V. J. W. Guo and W. Zudilin, *A $q$-microscope for supercongruences*, Adv. Math. **346** (2019), 329–358.
7. V. J. W. Guo and W. Zudilin, *Dwork-type supercongruences through a creative $q$-microscope*, J. Combin. Theory Ser. A **178** (2021), Article 105362, `doi:10.1016/j.jcta.2020.105362` (`arXiv:2001.02311v4`).
8. G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and Its Applications **96**, Cambridge University Press, Cambridge, 2004, Appendix `(II.21)`.
