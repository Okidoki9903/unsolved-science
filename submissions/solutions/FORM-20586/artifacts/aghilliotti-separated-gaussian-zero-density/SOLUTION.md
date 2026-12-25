# Separated zeros refute the upper-density inequality in Problem 4.12

Karlheinz Gröchenig, *Infinite totally positive matrices: some open problems* (2026), Problem 4.12 asks whether both Beurling densities of the zero set of a function in \(V^\infty(g)\) are bounded by the corresponding density of sign changes of its bounded coefficients. The problem uses Pólya frequency generators and Definition 2.5 lists the Gaussian as an example. We give a nonzero Gaussian-series counterexample with a uniformly separated zero set. Its upper zero density is \(2\) and its upper coefficient sign-change density is \(1\). [Published source](https://doi.org/10.1007/s44146-026-00264-3)

## The function and its coefficients

Use \(g(x)=2^{-x^2}\), the Gaussian of Definition 2.5 with \(\gamma=(\log 2)/\pi\). For each \(m\geq1\), let \(n\) be the integer with \(2^n\leq m<2^{n+1}\). Prescribe the real zero
\[
x_m=(m+2^{n+1})/2
\]
and set \(R_m=4^{x_m}=2^{m+2^{n+1}}\) and \(a_m=R_m^{-1}\). Since \(x_m>m\), we have \(0<a_m\leq 4^{-m}\).

For \(k\geq1\) define \(E_k=\sum_{1\leq i_1<\cdots<i_k} a_{i_1}\cdots a_{i_k}\), and set \(E_0=1\). The bound \(i_l\geq l\) gives
\[
0<E_k\leq\prod_{l=1}^k\sum_{i\geq l}4^{-i}
 = (4/3)^k\,2^{-k(k+1)}.
\]
Put \(c_k=(-1)^k2^{k^2}E_k\) for \(k\geq0\) and \(c_k=0\) for \(k<0\). Then \(|c_k|\leq(2/3)^k\) for \(k\geq0\). These coefficients lie in \(\ell^1(\mathbb Z)\), hence in \(\ell^\infty(\mathbb Z)\).

Define \(F(t)=\prod_{m\geq1}(1-a_m t)\). Since \(\sum a_m\leq1/3\), the finite products converge uniformly on each compact complex disk. For \(|t|\leq T\),
\[
\left|\prod_{m=p}^q(1-a_m t)-1\right|
\leq \exp\!\left(T\sum_{m=p}^q a_m\right)-1.
\]
The prefix products are bounded by \(\exp(T/3)\), so the uniform Cauchy criterion applies. Thus \(F\) is entire. For each finite product the coefficient of \(t^k\) is the truncated version of \((-1)^kE_k\). The bound on \(E_k\) makes \(\sum_k E_kT^k\) finite for every \(T\). Passing to the limit in these finite expansions gives \(F(t)=\sum_{k\geq0}(-1)^k E_k t^k\).

The function in the source's shift-invariant space is
\[
f(x)=\sum_{k\in\mathbb Z}c_k g(x-k)
    =2^{-x^2}F(4^x).
\]
For the identity, expand \(-(x-k)^2=-x^2+2kx-k^2\) term by term. The coefficient bound and \(|g|\leq 1\) show that the translates converge uniformly on \(\mathbb R\) to a bounded function. Also \(F(0)=1\), so \(F(4^x)\) tends to \(1\) as \(x\) tends to \(-\infty\), and \(f\) is nonzero.

## Exact zero and sign-change densities

The complex product vanishes precisely at the distinct \(R_m\). Fix \(t\) outside that list. Its finite leading factors are nonzero. In the tail, \(|a_m t|\leq 1/2\) eventually, and the series of logarithms \(\sum_m \log(1-a_m t)\) converges absolutely there by the usual power series for \(\log(1-z)\). Its exponential is the tail product and is nonzero. The same argument with one factor omitted gives a simple zero at each \(R_m\). Thus the real zeros of \(f\) are exactly the \(x_m\), and all are simple because \(4^x\) has nonzero derivative.

Within the \(n\)-th cluster, the \(2^n\) zeros begin at \(3\cdot 2^{n-1}\) and are spaced \(1/2\) apart. The gap from the last zero of that cluster to the first zero of cluster \(n+1\) is \(2^n+1/2\). Thus a real interval of length \(L\) contains at most \(2L+1\) zeros. For any positive integer \(L\), a cluster with \(n\geq1\) and \(2^n\geq 2L+1\) contains \(2L+1\) consecutive zeros spanning a length-\(L\) interval with integer endpoints. The upper Beurling density of the zero set is exactly \(2\). The lower density is \(0\), because all negative intervals are free of zeros.

By the strict positivity of every \(E_k\), the nonzero coefficients alternate at every consecutive index \(k\geq0\). There is no sign change before index \(0\). In the source's notation \(M(c)=\{0,1,2,\ldots\}\). The upper Beurling density of \(M(c)\) is \(1\), and its lower density is \(0\).

The upper inequality of Problem 4.12 therefore fails under its printed Gaussian-admissible hypotheses, for a nonzero function with isolated and uniformly separated zeros. The counterexample concerns the upper sign, and its own lower densities coincide.

## Earlier results

Gröchenig, Romero and Stöckler (2018), Theorem 4.4(a), bounds the **lower** density of a zero set for a nonzero function with a Gaussian generator. The separated set here still has lower density zero. Their Theorem 4.4(c) gives an interpolation criterion under an upper-density condition. [Sampling theorems for shift-invariant spaces, Gabor frames, and totally positive functions](https://doi.org/10.1007/s00222-017-0760-2)

Upstream PR #1809 includes a catalog specification audit for the source's distinct Problem 2.4 on invertibility and explicitly identifies the zero-count question as separate. [Upstream scope](https://github.com/Okidoki9903/unsolved-science/pull/1809)

## Lean certificate

The main theorem GaussianDensity.problem_4_12_counterexample states the existence of bounded bilateral coefficients and a bounded nonzero function given by their Gaussian shift series. It proves the strict upper-density reversal directly. The formal lower bound on upper zero density is \(2\), and the sufficient upper bound on the competing density is \(3/2\). The exact densities \(2\) and \(1\), simple zeros and separation follow from the written proof above. The Lean counting definition permits all real window locations and uses integer lengths. Taking arbitrarily large integer lengths is equivalent for the upper density, since any real-length window is contained in a window with length rounded up to the next integer. The lower bound in the proof occurs in windows with integer endpoints.
