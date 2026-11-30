# Nonmonotonicity of the Nielsen beta derivative ratio at every order

In Problem 2.1 of *Some Open Problems on Nielsen's Beta Function* (2023), Kwara Nantomah asks whether
\[
F_n(x)=x\,\frac{\beta^{(n+1)}(x)}{\beta^{(n)}(x)},\qquad x>0,
\]
is increasing or decreasing. Jyothi, Ravi and Venkata Lakshmi restate the question in §2, equation (9) of their 2026 paper. Their Theorem 3 treats \(n=1\) by comparing numerical expressions at \(1,2,3\). We prove that \(F_n\) is neither increasing nor decreasing for every integer \(n\ge0\).

## Laplace moments

Set \(w(t)=(1+e^{-t})^{-1}\), \(f(t)=t/(1+e^t)\), and
\[
M_n(x)=\int_0^\infty t^n e^{-xt} w(t)\,dt,\quad
N_n(x)=\int_0^\infty t^n e^{-xt} w(t)f(t)\,dt.
\]
Differentiating the source's integral representation on \(x>0\) gives \(\beta^{(n)}(x)=(-1)^n M_n(x)\). The needed derivatives in the argument follow from domination by a fixed polynomial times \(e^{-xt/2}\) near each \(x>0\).

Integrate the derivative of \(t^{n+1}e^{-xt}w(t)\). Its boundary terms vanish, and \(tw'(t)=w(t)f(t)\). Thus
\[
xM_{n+1}(x)=(n+1)M_n(x)+N_n(x),\qquad
F_n(x)=-(n+1)-R_n(x),\qquad R_n(x)=N_n(x)/M_n(x).
\]
The function \(R_n\) is positive and tends to zero at both ends. In fact, \(w\in[1/2,1]\) and \(0<f(t)\le\min(t,te^{-t})\) for \(t>0\). The exponential moments \(\int_0^\infty t^n e^{-xt}\,dt=n!/x^{n+1}\) give
\[
0<R_n(x)\le 2(n+1)\min\left(\frac1x,
\frac{x^{n+1}}{(x+1)^{n+2}}\right)
\le 2(n+1)\min(1/x,x).
\]
Since \(R_n(1)>0\), take a positive \(a<1\) and \(b>1\) for which the explicit bound is below \(R_n(1)\). Then \(F_n(a)>F_n(1)<F_n(b)\), disproving both monotonicity directions.

## Verification and prior work

`Nielsen.open_problem_one` in `Nielsen.lean` proves the complete monotonicity answer for the source's integral definition of \(\beta\). Lean proves the formula for its iterated derivatives, the integration-by-parts identity, strict positivity, both quantitative bounds and an exact choice of comparison points.

Yang and Tian's 2019 and Karp, Vishnyakova and Zhang's 2025 general Laplace-transform ratio rules are relevant after the integral identity. The endpoint bounds and positivity here give the all-order nonmonotonicity directly. The cited 2026 source applies its separate expressions only to order 1.

- [K. Nantomah, Some Open Problems on Nielsen's Beta Function (2023)](https://doi.org/10.13140/RG.2.2.22499.94241)
- [K. Jyothi, B. Ravi and A. Venkata Lakshmi, Some remarks on open problems for Nielsen's beta function, J. Classical Analysis 27 (2026), 119–127, DOI 10.7153/jca-2026-27-09](https://files.ele-math.com/articles/jca-27-09.pdf)
- [Z.-H. Yang and J.-F. Tian, Monotonicity rules for the ratio of two Laplace transforms with applications, J. Math. Anal. Appl. 470, 821–845 (2019)](https://doi.org/10.1016/j.jmaa.2018.10.034)
- [D. Karp, A. Vishnyakova and Y. Zhang, Unimodality Preservation by Ratios of Functional Series and Integral Transforms (2025)](https://doi.org/10.1007/s00025-025-02431-4)
