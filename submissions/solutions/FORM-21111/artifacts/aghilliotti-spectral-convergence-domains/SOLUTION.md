# FORM-21111 · Problem 2.4

Berinde, Mărușter and Rus define the set $C_k=\{z\in\Omega:\rho(D(f^k)(z))<1\}$ in §2. Problem 2.4 asks whether these sets are eventually ascending when a fixed point $p$ has strictly decreasing $\rho(D(f^k)(p))$. Here $f^k$ is the $k$-fold iterate and $\rho$ is spectral radius. [Original paper, pp. 35 and 38](https://doi.org/10.37193/CMI.2019.01.05)

Take $\Omega=\mathbb R^2$ and the polynomial

$$
 f(x,y)=\left(\frac{x}{2}-\frac{7x^3}{2}+2x^5+(x+1)y,
                  \frac{x^2(x+1)(x-1)^2}{4}\right).
$$

It fixes $p=(0,0)$ and exchanges $u=(-1,0)$ and $v=(1,0)$. It is smooth on the entire plane. Differentiation gives

$$
 Df(p)=\begin{pmatrix}1/2&1\\0&0\end{pmatrix},\quad
 A=Df(u)=\begin{pmatrix}0&0\\1&0\end{pmatrix},\quad
 B=Df(v)=\begin{pmatrix}0&2\\0&0\end{pmatrix}.
$$

In the first coordinate, the polynomial in $x$ has derivative $1/2-(21/2)x^2+10x^4$, which vanishes at both $x=\pm1$. In the second coordinate the factors $x^2$ and $(x-1)^2$ give zero first derivatives at $0$ and $1$, and the coefficient of $x+1$ at $-1$ equals $1$.

At the fixed point the chain rule gives $D(f^k)(p)=Df(p)^k$. Its eigenvalues are $2^{-k}$ and $0$, so its spectral radius strictly decreases for all positive $k$.

At $u$ the chain rule puts $B$ to the left of $A$ in each two-step block. For every $m\ge1$ it gives

$$
 \begin{aligned}
 D(f^{2m})(u)&=(BA)^m=\begin{pmatrix}2^m&0\\0&0\end{pmatrix},\\
 D(f^{2m-1})(u)&=A(BA)^{m-1}=\begin{pmatrix}0&0\\2^{m-1}&0\end{pmatrix}.
 \end{aligned}
$$

The even spectral radius is $2^m>1$, and the odd spectral radius is $0$. Thus $u\in C_{2m-1}\setminus C_{2m}$ for every $m\ge1$. Every proposed starting index has a later failure of inclusion. This answers Problem 2.4 negatively.

## Reproducing the result

Run **python3 verify.py** to evaluate the polynomial and differentiate 16 consecutive odd-even pairs with exact rational dual numbers. **Counterexample.lean** states the all-iterate result over the real plane, using the complex roots of the planar characteristic polynomial to define spectral radius.
