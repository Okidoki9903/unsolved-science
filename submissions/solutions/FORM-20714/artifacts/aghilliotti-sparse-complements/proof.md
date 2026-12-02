# Additive complements for every highly sparse set

Let \(B\) be a nonempty finite set of natural numbers or the range of a strictly increasing sequence of positive integers \(b_j\) with \(b_{j+1}/b_j\to\infty\). For every \(\alpha\in[0,1]\), there is a set \(A\) of natural numbers such that the asymptotic density of \(A+B\) is \(\alpha\). This answers the revised Question 2.1, the highly sparse case of the density problem. [Chu's correction](https://doi.org/10.1007/s00009-022-02113-3) · [Revised arXiv manuscript, Question 2.1, p. 3](https://arxiv.org/pdf/2106.07808v2#page=3)

## An irrational rotation in which the translates accumulate at zero

For infinite \(B\), write \(R_j=b_{j+1}/b_j\). After discarding finitely many indices, set \(\varepsilon_j=1/\sqrt{R_j}\), with \(R_j\ge100\). Thus \(\varepsilon_j\to0\) and \(\varepsilon_j R_j\ge10\). Consider the closed intervals
\[
I_{j,m}=\left[\frac{m-\varepsilon_j}{b_j},\frac{m+\varepsilon_j}{b_j}\right]
\qquad(m\in\mathbb Z).
\]
Each \(I_{j,m}\) contains at least two disjoint intervals \(I_{j+1,m'}\). Indeed, in units of \(1/b_{j+1}\), the set of possible child centers is an interval of length
\[
2\varepsilon_j R_j-2\varepsilon_{j+1}>2,
\]
so it contains at least two integers. Distinct child intervals are disjoint because \(\varepsilon_{j+1}<1/2\). Enumerate the rationals and choose one child at each stage to exclude the next rational. The nested closed intervals have a common point \(\theta\) by compactness. This point is irrational and satisfies \(\|b_j\theta\|_{\mathbb R/\mathbb Z}\le\varepsilon_j\) on the chosen tail. In particular \(b_j\theta\to0\) in \(\mathbb T=\mathbb R/\mathbb Z\). For finite \(B\), choose any irrational \(\theta\).

Put \(D=\{b\theta:b\in B\}\subseteq\mathbb T\) and \(K=\overline D\). In the infinite case \(K=D\cup\{0\}\), and in the finite case \(K=D\). In either case \(K\) is nonempty, compact and countable.

## Varying the arc realizes every density

Write \(C_t=K+[0,t]\) for the circle sum, with \(0\le t\le1\). Every component of \(\mathbb T\setminus K\) is an open oriented arc with both endpoints in \(K\). The endpoints coincide when \(K\) is a singleton. Let \(g_i\) be the lengths of these components. The gaps are countably many and \(\sum_i g_i=1\) because \(K\) has Haar measure zero. Starting at any point of a gap and moving in the negative direction, the first point of \(K\) is the initial endpoint of the gap. Hence \(C_t\) fills the gap from that endpoint up to length \(\min(g_i,t)\), and normalized Haar measure \(\lambda\) gives
\[
F(t)=\lambda(C_t)=\sum_i\min(g_i,t).
\]
The summands are dominated by the summable \(g_i\), so \(F\) is continuous, with \(F(0)=0\) and \(F(1)=1\). When \(t>0\), only finitely many gaps have \(g_i>t\), so \(C_t\) is the complement of finitely many open arcs.

For \(0<\alpha<1\), choose \(0<t<1\) with \(F(t)=\alpha\) and define
\[
A=\{a\in\mathbb N:a\theta\bmod1\in[0,t]\}.
\]
The orbit of an irrational rotation has asymptotic visiting frequency equal to the Haar measure of any finite union of arcs. Consequently, the upper density of \(A+B\) is at most \(\lambda(C_t)=\alpha\), since \((a+b)\theta\in C_t\) for all \(a\in A,\ b\in B\).

For any nonempty finite \(E\subseteq B\), the set \(A+E\), above \(\max E\), is precisely the orbit hits of \(\bigcup_{b\in E}(b\theta+[0,t])\). Its density is the measure of that finite union. These measures increase to \(\lambda(D+[0,t])\) along an increasing finite exhaustion of \(B\). In the infinite case the additional arc for the only possible point \(0\in K\setminus D\) contributes at most its two endpoints. Indeed, every point of \((0,t)\) belongs to \(b_j\theta+[0,t]\) for all sufficiently large \(j\) by \(b_j\theta\to0\). It follows that \(\lambda(D+[0,t])=\lambda(C_t)\). The lower density of \(A+B\) is therefore at least \(\alpha\). For \(\alpha=0\) take \(A=\varnothing\), and for \(\alpha=1\) take \(A=\mathbb N\).

This proof applies to either convention for the start of \(\mathbb N\). The source's finite-complement setting assumes \(B\ne\varnothing\). If the empty set is allowed, its sumset with every \(A\) is empty and it realizes exactly density zero.

## Earlier results and scope

The original proposed proof of the infinite highly sparse case was withdrawn because its estimate on multiple representations can fail when two translates use the same element of \(B\). The rotation argument uses only the growth of the denominators \(b_j\). The finite case already follows from Faisant, Grekos, Pandey and Somu, and Leonetti and Tringali's Theorem 1.1(ii) proves it simultaneously for every quasidensity. Leonetti and Tringali's later Theorem 1.1 covers a different hypothesis on the residues of \(B\) modulo \(n!\) and also concludes density for all arithmetic quasidensities. Their discussion of Question 7.5 specifically identifies the highly sparse situation as open. The present conclusion concerns ordinary asymptotic density, and the proof allows every highly sparse \(B\). [Original finite-case result](https://arxiv.org/abs/1809.07584) · [Chu, withdrawn v1 and revised v2](https://arxiv.org/abs/2106.07808) · [Leonetti–Tringali, 2022](https://doi.org/10.1007/s00605-022-01694-1) · [Leonetti–Tringali, 2024](https://doi.org/10.1017/S000497272300062X)

## Reproduction

Check `HighlySparseComplements.lean` with the repository's pinned Lean toolchain. The final theorem `SparseComplements.chu_question_2_1` has the source's finite-or-highly-sparse premise and proves convergence of the exact counting fractions for \(A+B\).

The formal proof obtains equidistribution by showing every weak cluster point of the empirical measures is invariant under the irrational rotation. The integer multiples of the rotation angle are dense, so invariance extends to every translation. Uniqueness of the Haar probability measure gives convergence. The Portmanteau theorem then applies to the sets of arc translates, whose boundaries lie in the two translates of the null set of arc endpoints. To verify continuity of \(F\), Lean uses the distribution of the least backwards distance to \(K\). Each level set at distance \(t\) is contained in \(K+t\), hence has measure zero; the cumulative distribution is continuous. These arguments establish the same arc parameter and density comparison as the proof above.
