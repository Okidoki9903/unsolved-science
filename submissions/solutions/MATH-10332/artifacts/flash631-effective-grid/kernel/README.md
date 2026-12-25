# A uniform error smaller than one grid cell

Write $u$ for signed displacement on the circle of circumference four, $t=u/4\in[-1/2,1/2]$, and use $dt$ as the probability measure. A nonnegative trigonometric polynomial $K$ of integral one and degree at most $2n-1$ defines a probability density on this circle. The [finite approximation theorem](../theorem/README.md) incurs the following error in replacing an arbitrary continuum profile by a step profile on $2n$ cells.

$$
\delta_n(K)=\int_{-1/2}^{1/2}v_n(t)K(t)\,dt,\qquad
v_n(t)=\frac{\lfloor4n|t|+1/2\rfloor}{n}.
$$

For every integer $n\ge1$ there is an explicit admissible kernel with $\delta_n(K)<1/n$. Consequently, if $F_n$ is the optimal peak among the balanced fractional profiles on this grid and $\mu$ is the continuum optimum, then

$$0\le F_n-\mu<1/n.$$

This bound is uniform over all measurable input profiles.

## Proof of the uniform bound

The coefficient convention below is $\widehat f(k)=\int f(t)e^{-2\pi ikt}\,dt$. The mean of $v_n$ is one. Its even nonzero Fourier coefficients vanish. For odd $k$ with $1\le k<2n$,

$$\widehat v_n(k)=-\frac{1}{\pi n k\sin(\pi k/(4n))}.$$

Indeed, integration by parts against the jumps at the positive points $(r+1/2)/(4n)$ and their negatives gives $-1/(\pi n k)$ times the sum of $\sin(\pi k(r+1/2)/(2n))$ for $0\le r<2n$. The sum is $\sin^2(\pi k/2)/\sin(\pi k/(4n))$. Integrating $4|t|$ gives the same mean and zero even coefficients, with odd coefficients $-4/(\pi^2 k^2)$. Since $\sin x\le x$, every odd coefficient of $v_n$ in the relevant bandwidth is at most the corresponding coefficient of $4|t|$.

Put $m=2n$, $\theta=\pi/(m+1)$ and $a_j=\sin((j+1)\theta)$ for $0\le j<m$. Use the kernel

$$K(t)=\frac{|\sum_{j=0}^{m-1}a_j e^{2\pi ijt}|^2}{\sum_j a_j^2}.$$

All its Fourier coefficients are real and nonnegative, being normalized sums of products of positive $a_j$. Multiplying the coefficient comparison by them and summing gives $\delta_n(K)\le\mathbb E_K[4|t|]$. The sine recurrence, with $a_{-1}=a_m=0$, gives $\widehat K(1)=\cos\theta$. Thus for $s=|\sin(\pi t)|$ one has $\mathbb E_K[s^2]=(1-\cos\theta)/2=\sin^2(\theta/2)$.

For $0\le s\le1$, the nonnegative power series of $\arcsin(s)-s$ gives $\arcsin(s)\le s+(\pi/2-1)s^2$, including both endpoints by continuity. On the signed circle $4|t|=(4/\pi)\arcsin(s)$. Cauchy–Schwarz and $\sin x\le x$ now give

$$
\delta_n(K)\le\frac4\pi\bigl(\sin(\theta/2)+(\pi/2-1)\sin^2(\theta/2)\bigr)
\le\frac{2}{2n+1}+\frac{\pi(\pi/2-1)}{(2n+1)^2}<\frac1n.
$$

The last inequality follows from $\pi(\pi/2-1)<2$ and $2n<2n+1$. No computational assumption enters this argument.

## Least possible loss for this sampling rule

Let $C$ be the real symmetric $2n$ by $2n$ matrix with $C_{ij}=0$ on even $|i-j|$ (including the diagonal). For odd $d=|i-j|$ put $C_{ij}=1/(\pi n d\sin(\pi d/(4n)))$. The minimum of $\delta_n(K)$ over all nonnegative kernels of degree at most $2n-1$ and mean one is exactly

$$\delta_n^*=1-\lambda_{\max}(C).$$

By the scalar Fejér–Riesz theorem, every such kernel is the squared modulus of a polynomial with $2n$ coefficients, after normalization. Integrating the square against $v_n$ gives the Rayleigh quotient of $I-C$. Minimizing that quotient gives the displayed eigenvalue. A maximizing eigenvector for $C$ can be chosen real and positive because its entries are nonnegative and the neighbor edges connect every index. This characterizes the best error in the midpoint restoration estimate. The actual difference $F_n-\mu$ can be smaller. [Fejér–Riesz factorization, Dritschel and Rovnyak](https://arxiv.org/abs/0903.3639)

For a strictly positive vector $a$, the smallest and largest row ratios $(Ca)_i/a_i$ enclose $\lambda_{\max}(C)$. To see this, sum the componentwise bounds on $Ca$ against a positive eigenvector of $C$. The supplied vectors have positive integer entries. The verifier encloses every ratio by real interval arithmetic. For each row it proves a bracket of width $10^{-12}$ for the optimal loss, and its explicit integer vector gives a kernel with loss below the upper endpoint. For example, the interval at $n=63$ is $(0.011051806828,0.011051806829)$ and that at $n=256$ is $(0.002726785187,0.002726785188)$. These are approximation errors, rather than estimates of the overlap constant.

Run `python -B verify_kernel.py` here with Python and `python-flint` 0.9.0. The full table covers $n=1,2,4,8,16,34,42,63,128,256$. The optional proposal script uses NumPy and SciPy to find integer vectors. Every quoted bracket is determined from the stored integers by the independent verifier. [Certificate data](kernel_vectors.json) · [Interval verifier](verify_kernel.py)
