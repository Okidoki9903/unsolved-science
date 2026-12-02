# Signs in the partition power product

Write
\[
\prod_{k\ge1}(1-x^k)^{-1}
  =\prod_{k\ge1}(1+n_kx^k).
\]
The coefficients \(n_k\) are defined uniquely over the integers by comparing the first term that contains the next unknown coefficient. Alkauskas’s Problem 3 asks in particular whether \(n_{8k}>0\) and \(n_{8k+2},n_{8k+4},n_{8k+6}<0\) for every \(k\ge1\). All four inequalities hold. The proof below supplies uniform estimates for every index and uses exact computation for a finite table of rational bounds and 18 small sign cases. [Alkauskas, Problem 3, p. 3](https://arxiv.org/pdf/1609.09842#page=3).

## The recurrence

Comparing coefficients of \(x\) times the logarithmic derivative gives
\[
\sigma(N)=\sum_{d\mid N}d(-1)^{N/d+1}n_d^{N/d},
\tag{1}
\]
where \(\sigma\) sums the positive divisors. This is the divisor recurrence from Alkauskas’s earlier work. For odd \(N\), induction in (1) gives \(n_N=1\), since the contribution of all smaller divisors is \(\sigma(N)-N\). [Alkauskas, *A Curious Proof of Fermat’s Little Theorem*, Eq. (1)](https://arxiv.org/pdf/0801.0805).

For \(s\ge1\) put \(B_s=2^{2^{s-1}}\), and for odd \(m\ge1\) put \(y_{s,m}=n_{2^s m}/B_s^m\) and \(q_s=y_{s,1}\). Group the divisors of \(2^s m\) according to their power of two. The odd divisors contribute \(-\sigma(m)\), the divisors with two-adic valuation \(t\in[1,s-1]\) contribute negative even powers, and those at level \(s\) contribute positive odd powers. As \(\sigma(2^s m)=(2^{s+1}-1)\sigma(m)\) and \(B_t^{2^{s-t}}=B_s\), (1) becomes
\[
m y_{s,m}
 =\frac{2\sigma(m)}{B_s^m}
 +\sum_{t=1}^{s-1}2^{t-s}
       \sum_{d\mid m}d\,y_{t,d}^{2^{s-t}m/d}
 -\sum_{\substack{d\mid m\\d<m}}d\,y_{s,d}^{m/d}.
\tag{2}
\]
In particular \(q_1=q_2=1\), and all the \(q_s\) are positive.

## A divisor estimate

If \(|y_{t,d}|\le V/d\) for odd \(d\ge3\), then for any positive integer \(j\), the terms over \(d\mid m\), \(d\ge3\), satisfy
\[
\sum_{\substack{d\mid m\\ d\ge3}}
 d\,|y_{t,d}|^{j m/d}
 \le E_j(V),\qquad
E_j(V)=\frac{3(V/3)^j}{1-(V/3)^{2j}}
\quad(0\le V<3).
\tag{3}
\]
Indeed \(r=m/d\) ranges over distinct positive odd integers and each term is at most \(3(V/3)^{jr}\). If the term \(d=m\) is omitted, the corresponding bound is \(3(V/3)^{3j}/[1-(V/3)^{2j}]\), since then \(r\ge3\). In particular for \(j=1\), define the following bound on the sum over proper divisors \(d\ge3\)
\[
H(V)=\frac{3(V/3)^3}{1-(V/3)^2}.
\tag{4}
\]
For \(V\le1\) it satisfies \(H(V)\le V^3/8\). In the estimates below, \(E_j\) always uses (3), and proper divisors with \(j=1\) always use (4).

## The first two levels

At \(s=1\), \(y_{1,3}=0\) and \(y_{1,5}=-1/8\) follow directly from (2). For all odd \(m\ge5\), we prove \(-1\le m y_{1,m}<0\). By induction, the terms in (2) from \(d\ge3\) have nonpositive \(y_{1,d}\) and appear with a minus sign and odd powers. The \(d=1\) term is \(-1\). Applying (4) with \(V=1\),
\[
-1\le m y_{1,m}\le -1+\frac{2\sigma(m)}{2^m}+\frac18.
\]
For \(m\ge7\), the second term is at most \(m(m+1)/2^m\le7/16\). Together with \(m=5\) this proves the assertion.

At \(s=2\), the \(d=1\) terms in (2) contribute \(1/2-1=-1/2\). For odd \(m\ge3\), the remaining same-level terms are nonnegative corrections once all smaller \(y_{2,d}\) are negative. Inductively suppose \(d|y_{2,d}|\le1/2\) for smaller odd \(d\ge3\). The \(t=1,d=m\) contribution is at most \(1/(2m)\). The \(t=1\) proper-divisor contributions with \(d\ge3\) are at most \(1/480\), by summing the upper bounds \(3^{1-2r}/2\) over odd \(r\ge3\). Formula (4) bounds the same-level proper-divisor corrections by \(H(1/2)=1/70\). We get
\[
-\tfrac12\le m y_{2,m}
 \le -\tfrac12+\frac{m(m+1)}{4^m}+\frac1{2m}+\frac1{480}+\frac1{70}<0 .
\]
The two decreasing terms are maximized over \(m\ge3\) at \(m=3\), where the displayed inequality is strict. This supplies the induction bound \(m|y_{2,m}|\le1/2\).

## All higher levels

Use the following upper bounds \(Q_s\) for \(q_s\) and \(V_s\) for \(m y_{s,m}\) at odd \(m\ge3\).

| \(s\) | \(Q_s\) | \(V_s\) |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 1 | \(1/2\) |
| 3 | \(7/8\) | \(82/100\) |
| 4 | \(49/64\) | \(72/100\) |
| 5 | \(63/100\) | \(44/100\) |
| 6 | \(43/100\) | \(18/100\) |
| 7 | \(21/100\) | \(6/100\) |
| 8 | \(7/100\) | \(26/1000\) |
| \(s\ge9\) | \(16/2^s\) | \(16/2^s\) |

At levels \(1,2\) the table bounds \(m|y_{s,m}|\). At higher levels we prove positivity and the cap jointly, by induction in \(s\) and then odd \(m\). First, (2) with \(m=1\) bounds \(q_s\) by
\[
\frac2{B_s}+\sum_{t<s}2^{t-s}Q_t^{2^{s-t}}.
\tag{5}
\]
For \(m\ge3\), the terms subtracted from (2) are nonnegative by the same-level induction. Also \(2\sigma(m)/B_s^m\le m(m+1)/B_s^m\le18/B_s^3\) for \(s\ge3\) and \(m\ge3\), because \(B_s\ge16\) makes \(m(m+1)/B_s^m\) decreasing. Thus, by (3), an upper bound on \(m y_{s,m}\) is
\[
\frac{18}{B_s^3}+
 \sum_{t<s} 2^{t-s}
 \bigl[Q_t^{3\cdot2^{s-t}}+E_{2^{s-t}}(V_t)\bigr].
\tag{6}
\]
For \(3\le s\le8\), the certificate checks (5) and (6) against the table. For \(s\ge9\), multiply (5) and (6) by \(2^s\). The items with \(t<9\), including the first fractions, are bounded by their values at \(s=9\), because all table entries for these levels are at most 1, each exponent increases and \(2^s/B_s\) and \(2^s/B_s^3\) decrease. The certificate bounds each such initial sum by 8. For \(9\le t<s\), write \(u_t=16/2^t\le1/32\) and \(j=2^{s-t}\ge2\). Their additional contributions are at most \(2^t u_t^2\) in (5) and \(2^t(3u_t^2/2)\) in (6), since \(E_j(u_t)\le u_t^2/2\). The full sum over \(t\ge9\) of \(2^t u_t^2\) is 1. Both bounds are below 16, proving the caps.

For the lower bound in (2), retain the two \(d=1\) contributions from levels 1 and 2. Their sum is \(w_s=6/2^s\), since \(q_1=q_2=1\). All the other previous-level contributions are nonnegative. For \(3\le s\le8\) and \(m\ge9\), (4) therefore yields
\[
m y_{s,m}\ge w_s-Q_s^9-H(V_s)>0,
\]
where the last inequality is checked exactly in the certificate. For \(m=3,5,7\), the same certificate evaluates (1) directly at those 18 pairs \((s,m)\). For \(s\ge9\) and all odd \(m\ge3\), using \(Q_s=V_s=16/2^s\) gives
\[
m y_{s,m}\ge \frac6{2^s}-Q_s^3-H(V_s)
 \ge \frac6{2^s}-\frac98(16/2^s)^3>0.
\]
This proves the induction.

Every positive multiple of 8 is at level \(s\ge3\). The integers \(8k+2\) and \(8k+6\), \(k\ge1\), are at level 1 with odd part at least 5, and \(8k+4\) is at level 2 with odd part at least 3. This gives all four signs.

## Reproduction

The Lean theorem `PartitionSigns.problem_three` proves the four inequalities under the normalized recurrence (2) for the stated scaling of the integer coefficients. It checks the all-index induction, its divisor estimates, and the finite inequalities inside the proof. The derivation from the defining power product through (1) to (2) is given above.

Lean uses \(\sigma(m)\le m^2\) for the two low levels. At level 2 its earlier-level correction is bounded in one step by \(E_2(1)/2=27/160\), and \(2m^2/4^m\le9/32\), still giving a strict upper bound below zero. In the 18 small positive cases the Lean estimates retain only the two terms supplying \(w_s\), except at \((s,m)=(4,3),(5,3)\), where they also retain the positive first-entry terms from levels 3 and (when available) 4. The individual inequalities needed for those choices are exact rational comparisons. The caps at levels 3 through 8 and the scaled initial sums at level 9 are also bounded by exact rational comparisons, with exponents shortened only in terms where this increases the bound.

As a separate check, run the bundled `verify.py` with Python 3. It checks the finite bounds in (5)–(6), the small positive cases and the explicit small negative-level seeds using exact integer and rational arithmetic. The divisor bounds and induction above prove the infinitely many remaining cases. [OEIS A220420, recurrence and statement of the conjecture](https://oeis.org/A220420).
