# Sparse critical laws in the binary Derrida–Retaux recursion

Consider the binary specialization of the recurrence in Chen–Derrida–Hu–Lifshits–Shi, *A max-type recursive model: some properties and open questions* (Springer, 2019), §1, equation (4) and Conjecture 1, [arXiv:1705.04787v2](https://arxiv.org/pdf/1705.04787v2), [published chapter](https://doi.org/10.1007/978-981-15-0302-3_6). Given a nonconstant nonnegative integer-valued \(X_0\), set
\[
X_{n+1}\stackrel d=(X_n^{(1)}+X_n^{(2)}-1)_+,
\]
with independent copies on the right. The printed criticality condition is \(\mathbb E[X_0 2^{X_0}]=\mathbb E[2^{X_0}]<\infty\). Conjecture 1 asserts \(\mathbb P(X_n>0)\sim 4/n^2\). The authors discuss possible extra integrability immediately after the conjectures, and later formulations explicitly add weighted third-moment or exponential-moment assumptions. We address the statement with the printed condition (4).

**Theorem.** There is a nonconstant binary critical initial law under (4) and an increasing unbounded sequence of integers \(n_j\) such that
\[
n_j^j\big(\mathbb E[2^{X_{n_j}}]-1\big)\leq 2^{1-j}\qquad(j\geq1).
\]
In particular \(\liminf_{n\to\infty} n^r\mathbb P(X_n>0)=0\) for every fixed \(r\geq0\).

## Exponential decay of a bounded strictly subcritical law

Write \(G_n(t)=\mathbb E[t^{X_n}]\) and \(q_n=\mathbb P(X_n=0)\). The independent sum and the correction for the pair \((0,0)\) give
\[
tG_{n+1}(t)=G_n(t)^2+(t-1)q_n^2.
\]
If \(X_0\) has finite support then so does each \(X_n\). For \(\Delta_n(t)=t(t-1)G_n'(t)-G_n(t)\), differentiate to obtain
\[
\Delta_{n+1}(t)=\frac{2}{t}G_n(t)\Delta_n(t)
+\left(\frac{2}{t}-1\right)G_n(t)^2.
\]
Assume \(\Delta_0(2)<0\). The exact relation at 2 gives \(\Delta_n(2)=\Delta_0(2)\prod_{i<n}G_i(2)\). Also \(\Delta_n(2)=\mathbb E[(X_n-1)2^{X_n}]\geq-1\). The partial products are therefore bounded, while all factors are at least 1. Consequently \(G_n(2)\to1\), and \(\mathbb P(X_n>0)\to0\).

By continuity choose \(t>2\) with \(\Delta_0(t)<0\). The displayed recurrence preserves negativity at this \(t\). Since \(tG'_n(t)\geq G_n(t)-q_n\), we obtain \((t-2)G_n(t)\leq (t-1)q_n\leq t-1\). Fix any \(u\in(2,t)\). Splitting the expectation at an integer \(K\geq1\) yields
\[
0\leq G_n(u)-1\leq (u^K-1)\mathbb P(X_n>0)+(u/t)^{K+1}(t-1)/(t-2).
\]
First take \(n\to\infty\), then \(K\to\infty\), to get \(G_n(u)\to1\). Finally
\[
0\leq G_{n+1}(u)-1\leq \frac{G_n(u)+1}{u}(G_n(u)-1).
\]
The multiplier is eventually bounded by a fixed \(\rho<1\), since it tends to \(2/u\). This proves exponential decay of \(G_n(u)-1\) and therefore of \(G_n(2)-1\).

## Finite-depth stability for a monotone coupling

Suppose \(Y_0\leq X_0\) in a coupling, with \(G_0(2)\leq2\), and write \(H_n(t)=\mathbb E[t^{Y_n}]\). Take independent copies of both coordinates of the coupling in the two subtrees at every step. Monotonicity gives \(Y_n\leq X_n\) and \(\mathbb P(X_n=0)\leq\mathbb P(Y_n=0)\). Since \(1\leq H_n(2)\leq G_n(2)\leq 2^{2^n}\), the recurrence at 2 yields
\[
0\leq G_{n+1}(2)-H_{n+1}(2)
\leq 2^{2^n}(G_n(2)-H_n(2)).
\]
Here the bound on \(G_n(2)\) follows inductively from the root being at most the sum of its child values. Thus
\[
G_n(2)-H_n(2)\leq 2^{2^n-1}(G_0(2)-H_0(2)).
\]

## Critical law and inductive choices

Choose strictly increasing integers \(k_j\geq2\), to be specified, put \(b_j=2^{-j}\) for \(j\geq1\), and define
\[
p_j=\frac{b_j}{1+(k_j-1)2^{k_j}},\qquad
\mathbb P(X_0=k_j)=p_j,\qquad \mathbb P(X_0=0)=1-\sum_{j\geq1}p_j.
\]
This is a nonconstant probability law since \(0<p_j\leq b_j/5\) and \(\sum_jb_j=1\). The weighted first moment is finite since \(k_j2^{k_j}p_j\leq 2b_j\). Moreover
\[
\mathbb E[(X_0-1)2^{X_0}]
=-1+\sum_jp_j\big(1+(k_j-1)2^{k_j}\big)=0.
\]
Also \(G_0(2)\leq1+\sum_j b_j=2\). The prefix law \(X_0^{[j]}\) has its original masses at \(k_1,\ldots,k_j\), and all other mass at 0. Its \(\Delta_0(2)\) is \(-2^{-j}\), so its generating function \(G_n^{[j]}(2)-1\) decays exponentially. After choosing \(k_1,\ldots,k_j\), choose \(n_j\geq2\), larger than any preceding \(n_i\), such that
\[
n_j^j(G_{n_j}^{[j]}(2)-1)\leq 2^{-j}.
\]
Then choose \(k_{j+1}>k_j\) so large that \(n_j^j2^{2^{n_j}-1}/(k_{j+1}-1)\leq2^{-j}\). These are choices between finite quantities, and the law of the prefix at stage \(j\) is independent of all later choices.

The coupling for stability maps the future atoms in the original leaf to 0. It has initial generating-function difference
\[
G_0(2)-G^{[j]}_0(2)=\sum_{i>j}p_i(2^{k_i}-1)\leq 1/(k_{j+1}-1).
\]
The two estimates for \(n_j^j(G_{n_j}(2)-1)\) add to \(2^{1-j}\). The survival bound follows from \(\mathbf 1_{\{k>0\}}\leq 2^k-1\) for all integers \(k\geq0\).

For each fixed \(a>0\), the ratio \(k^a/(2^k-1)\) is bounded on \(k\geq1\), so the same subsequence contradicts the positive \(n^{-2}\) ordinary-moment asymptotics of Conjecture 3 under (4). For fixed \(s\in(0,2)\), the inequality \(\lvert s^k-1\rvert\leq2^k-1\) for \(k\geq1\) gives the corresponding contradiction for Conjecture 4(a) when \(s\neq1\). The theorem already contradicts Conjecture 4(b). The construction can require \(k_j\geq 2^j\) at every stage, which gives infinite \(\mathbb E[X_0^2 2^{X_0}]\) and thus also infinite weighted third moment. For example \(k^2 2^k/[1+(k-1)2^k]\geq k\) for \(k\geq2\), so its contribution is at least \(2^{-j}k_j\) at each atom.

## Related results and scope

- The original paper supplies the generating-function identity and criticality relation, and explicitly raises the possible need for additional integrability after Conjecture 4. Michel Pain's June 2019 slides explicitly add the weighted third moment to the survival conjecture. The construction gives no counterexample under that additional condition. [Pain, *Derrida–Retaux model: from discrete to continuous time*](https://www.math.univ-toulouse.fr/~mpain/pdf/Beamer_19-06-25_DR.pdf)
- Chen–Hu–Shi, §1 after (1.4), explicitly say that the original expectation left integrability unspecified. They formulate the refined version with a finite weighted third moment, state a different conjectured constant for regularly varying initial laws, and prove \(n^{-2+o(1)}\) survival under a strictly stronger exponential moment in Theorem 1.2. Their dual paper’s Theorem 1.1 obtains the near-critical subcritical decay scale, with the pertinent generating-function upper bound in Proposition 2.1. Here each subcritical law is an intermediate bounded truncation, while the final law is critical and the fast decay holds along a subsequence. [Sustainability](https://arxiv.org/abs/2108.05610) · [The dual conjecture](https://arxiv.org/abs/2306.12717)
- The stable, regularly varying regime already shows that heavy initial tails can affect generating-function asymptotics: its product exponent is \(\alpha-2\) for \(2<\alpha<4\). In particular it does not allow a universal \(2/n\) asymptotic for the generating function at 2 under mere criticality. The result here is a different sparse-tail phenomenon and directly contradicts the printed survival asymptotic. [Stable Derrida–Retaux systems, Theorem 1.1](https://arxiv.org/pdf/2006.06140)

## Lean verification

`Sparse.lean` encodes the binary recurrence by nested `PMF.bind` and `PMF.map`. It encodes the initial law as a geometric mixture of two-point probability measures. Each component puts \(1/[1+(k-1)2^k]\) at \(k\) and the remainder at 0. The checker verifies the printed critical moment equality and its finiteness, two distinct atoms with positive mass, bounded support and strict subcriticality of the truncations, exact one-step and \(n\)-step comparison for bounded observables, and the diagonal schedule giving \(n^2\mathbb P(X_n>0)\leq1\) at arbitrarily large \(n\). The final theorem, `printed_conjecture_one_is_false`, unconditionally excludes convergence to 4 for the source's binary survival expression. The proof of the formally needed subcritical estimate works directly at base 2 and proves \(\sum_n n\,\mathbb P(X_n>0)<\infty\) for bounded strictly subcritical initial laws. The written generating-function argument above proves exponential decay and gives the stronger superpolynomial weighted subsequence conclusion.

For the formal argument, put \(d_n=G_n(2)-\mathbb E[X_n2^{X_n}]\), \(g_n=G_n(2)-1\), and \(s_n=\mathbb P(X_n>0)\). The one-step identities proved in Lean give \(d_{n+1}=(1+g_n)d_n\) and \(2g_{n+1}=2g_n+g_n^2-2s_n+s_n^2\). As \(d_0>0\), \(d_n\leq1\) and \(g_n\geq0\), telescoping \(d_{n+1}-d_n=d_ng_n\) bounds \(\sum_n g_n\leq1/d_0\). Also \(g_{n+1}\leq(1+g_n)g_n\), so \(g_n/d_n\) is nonincreasing. This gives \(g_n d_0\le g_i\) for \(i<n\), and consequently \(n g_n\le 1/d_0^2\). From the second recurrence, \(s_n\leq2(g_n-g_{n+1})+g_n^2\). Weighted telescoping bounds \(\sum_{n<N}n(g_n-g_{n+1})\leq\sum_{n<N}g_n\), and \(\sum_n n g_n^2\leq d_0^{-2}\sum_n g_n\). Thus \(\sum_n n s_n<\infty\). If \(n^2s_n>1/2\) eventually, comparison with the harmonic series contradicts this bound, providing the arbitrarily large truncation times. This auxiliary argument is fully checked in Lean.

The subcritical estimate also follows from Chen–Hu–Shi, *The dual Derrida–Retaux conjecture*, equations (1.2), (1.7), Theorem 1.1(i) and Proposition 2.1. For a finite law \(P\) with positive mass at some \(k\geq2\), write \(p=P(X_0>0)\) and let \(X_0^*\) be \(X_0\) conditional on positivity. The denominator in their \(p_c\) is \(1+\mathbb E[(X_0^*-1)2^{X_0^*}]\), so \(p/p_c=\mathbb E[\mathbf 1_{\{X_0>0\}}+(X_0-1)_+2^{X_0}]\). Hence the formal strict inequality on the gain is precisely \(p<p_c\), and bounded support gives their hypothesis (1.7). Theorem 1.1(i) bounds \(\mathbb E[X_n]\) exponentially for each fixed \(p<p_c\), hence bounds survival. Proposition 2.1 bounds \(G_n(s_0)-1\) at some \(s_0>2\) for sufficiently near-critical \(p\). Monotone coupling in \(p\) extends the resulting bound on \(G_n(2)-1\) to all \(0<p<p_c\). All the truncations have \(p>0\) and positive mass at \(k_1\geq2\). For the remaining finite laws covered by the formal estimate, the support is contained in \(\{0,1\}\), and survival is exactly \(p^{2^n}\) with \(0\leq p<1\). [The dual conjecture](https://arxiv.org/pdf/2306.12717v1)
