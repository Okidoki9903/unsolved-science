# A symmetric generating kernel with nonintegral bandwidth-to-shift ratio

In Problem 7.1 of Mesiar and Stupňanová's FSTA 2014 problem collection, Holčapek, Perfilieva, Novák and Kreinovich ask whether their integral symmetry condition (5) on a normal generating function \(K\) forces the scaled translates to give a generalized uniform fuzzy partition exactly when \(h/r\) is a natural number. The implication from a partition to an integral ratio fails even for continuous, piecewise-linear kernels. Take \(h=1\), \(r=2/3\), and center \(x_0=0\). [Problem 7.1, Fuzzy Sets and Systems 261 (2015), p. 118](https://library.utia.cas.cz/separaty/2019/E/mesiar-0506948.pdf#page=7)

Write \(u=|x|\), and define
\[
K(x)=\frac34\left(\max(1-u,0)+\min\!\left(\frac13,\max\!\left(\frac23-u,0\right)\right)\right).
\]
This function is even and continuous, nonincreasing on \([0,\infty)\), equals one at zero, and takes values in \([0,1]\). It is positive exactly when \(|x|<1\). The three affine pieces on \([0,1]\) are
\[
K(u)=
\begin{cases}
1-\frac34u,&0\le u\le\frac13,\\
\frac54-\frac32u,&\frac13\le u\le\frac23,\\
\frac34(1-u),&\frac23\le u\le1.
\end{cases}
\]
The adjacent formulas agree at both breakpoints.

## Integral symmetry

For \(0\le u\le1\), the pieces give \(K(u)+K(1-u)=1\). For \(0\le y\le1/2\), reflection \(u\mapsto1-u\) fixes the interval \([1/2-y,1/2+y]\) as a set and preserves the integral. Integrating the pointwise identity therefore gives
\[
2\int_{1/2-y}^{1/2+y}K(u)\,du=2y.
\]
Thus \(K\) satisfies the printed equation (5).

## Partition identity

For any \(x\in\mathbb R\), choose \(m=\lfloor3x/2+1/2\rfloor\) and \(t=x-2m/3\). Then \(|t|\le1/3\), and all translated terms except those at indices \(m-1,m,m+1\) vanish. Indeed, an index with \(|i-m|\ge2\) has \(|x-2i/3|\ge4/3-|t|\ge1\). The three remaining terms, before scaling, are \(K(t+2/3)+K(t)+K(t-2/3)\). This expression is even in \(t\). For \(0\le t\le1/3\), it is
\[
\left(\frac14-\frac34t\right)+\left(1-\frac34t\right)
+\left(\frac14+\frac32t\right)=\frac32.
\]
Consequently
\[
\sum_{i\in\mathbb Z}\frac23K\!\left(x-\frac{2i}{3}\right)=1
\qquad\text{for every }x\in\mathbb R.
\]
The scaling \(2/3=r/h\) is the source's \(K^{r/h}\). The quadruple is a generalized uniform fuzzy partition and has \(h/r=3/2\).

The same authors' companion paper gives a general integral test and proves the integer-ratio equivalence for the triangular and raised-cosine kernels. Our kernel supplies an explicit different behavior within the broader symmetric class in Problem 7.1. [Holčapek et al., Necessary and sufficient conditions for generalized uniform fuzzy partitions](https://www.cs.utep.edu/vladik/2013/tr13-26.pdf)

Strauss's 2015 Propositions 13 and 15 give the related convolution principle for preserving Ruspini summation and translation invariance. The partition calculation above is direct, and the separate reflection identity verifies the extra constraint in Problem 7.1. [Strauss, Non-additive interval-valued F-transform, §4.1](https://www.lirmm.fr/~strauss/Publications/StraussFSS2015.pdf#page=11)

Simultaneous tiling by two arithmetic progressions also has standard examples from box convolution. The example here uses the normalization and precise support required for the generating kernel, in addition to the two tiling identities. [Etkind and Lev, Functions tiling simultaneously with two arithmetic progressions, §1](https://doi.org/10.1112/plms.12570)

## An additional condition that restores the equivalence

The paragraph after Problem 7.1 asks for a simple additional condition restoring the integer-ratio criterion if the proposed equivalence fails. Let \(K\) be a continuous normal generating function satisfying (5). Suppose \(K\) is differentiable at every \(u\in(0,1)\), and its finite right derivative at zero is nonzero. Then the scaled translates give a generalized uniform fuzzy partition exactly when \(1/\alpha\in\mathbb N\), where \(\alpha=r/h>0\).

First (5) implies \(K(u)+K(1-u)=1\) on \([0,1]\). Differentiate the equation at \(0<y<1/2\) since \(K\) is continuous, and extend to endpoints by continuity. Consequently the ordinary unit-shift periodization is one, since at each \(u\in[0,1]\) its only possibly nonzero contributions are \(K(u)\) and \(K(u-1)=K(1-u)\). If \(\alpha=1/m\), decompose the indices into \(m\) congruence classes. Each class is one copy of the unit-shift partition translated by a multiple of \(1/m\), and the factor \(\alpha\) gives value one.

For the converse, if \(1/\alpha\) is not an integer, none of the shifted kernels at indices \(i\ne0\) is evaluated at a support endpoint at \(x=0\). Each is therefore differentiable at zero, either by interior differentiability and evenness or by vanishing locally. Only finitely many terms can contribute near zero. The central translate has unequal one-sided derivatives there because \(K\) is even and its right derivative is nonzero. It follows that the full scaled periodization is nondifferentiable at zero, so it cannot be constant. This criterion includes the triangular kernel. The raised cosine follows from a different argument because its derivative at zero vanishes.

## Reproduction

`Counterexample.lean` proves the full counterexample in `FuzzyPartition.problem_seven_one`. It verifies the range, evenness, monotonicity, normality, support, actual real interval-integral condition, full translated sum over \(\mathbb Z\) for every real \(x\), and nonintegral ratio. The argument above for the additional differentiability condition is an analytic proof. Run `python tools/lean_check.py --require-compile path/to/Counterexample.lean` in the contribution repository.
