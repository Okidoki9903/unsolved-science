# Least-squares matrix-sign approximation does not equioscillate

Problem 6.4 asks whether the residual of a least-squares sign polynomial equioscillates under a matrix-multiplication budget. With two multiplications and the gap parameter $\delta=1/2$, it attains its maximum absolute value at exactly two points. This holds for continuous unweighted least squares, and also for unweighted least squares on three equally spaced points in each interval. [Amsel et al., §6.3, Problem 6.4](https://arxiv.org/html/2602.05394v3#S6.SS3).

## The exact two-multiplication class

The source allows matrix additions and scalar multiplications freely. The underlying circuit model starts with the identity and the input matrix. Before the first matrix multiplication all registers are affine in the matrix variable. After the first they have degree at most two. After the second they have degree at most four. Conversely any polynomial $a_0+a_1x+a_2x^2+a_3x^3+a_4x^4$ is evaluated with the two products $u=x^2$ and $v=u(a_3x+a_4u)$, and the affine combination $a_0+a_1x+a_2u+v$. Thus the exact class at budget two consists of the polynomials of degree at most four. The $m^2$ dimension formula cited by the workshop report is proved for $m>2$ in the underlying paper. [Jarlebring and Lorentzon, circuit (3) and Theorem 10](https://arxiv.org/html/2504.01500).

## Continuous least squares

Let $J=[1/2,1]$ and $I=(-J)\cup J$. Equip $I$ with Lebesgue measure. Symmetry separates any fitting polynomial into its odd part $ax+bx^3$ and its even part. The squared objective of the even part adds a nonnegative term to the odd-part residual. The minimizing odd coefficients solve
\[
\int_{1/2}^1 (ax+bx^3-1)x\,dx
=\int_{1/2}^1 (ax+bx^3-1)x^3\,dx=0 .
\]
Direct integration gives $a=8325/4088$ and $b=-165/146$. Orthogonality and expansion of the squared error show these coefficients minimize the full objective. The minimizer is unique because a nonzero polynomial cannot vanish almost everywhere on $J$. If complex coefficients are admitted, the imaginary part contributes an additional nonnegative squared norm.

Write $e(x)=ax+bx^3-1$ on $J$. The left endpoint gives $e(1/2)=-503/4088$. For $x>1/2$ the difference
\[
e(x)-e(1/2)=(x-1/2)\bigl(a+b(x^2+x/2+1/4)\bigr)
\]
is positive, since the second factor is at least $a+7b/4=30/511$. At $t=3/4$ the linear approximation to $e$ is an upper bound, because its remainder is $b(x-t)^2(x+2t)\le0$. The linear bound at the two endpoints is $149/8176$ and $2711/32704$, both strictly smaller than $503/4088$. Hence $|e|$ attains its maximum on $J$ only at $1/2$. Odd reflection of the residual gives exactly the two maximizers $-1/2,1/2$ on $I$.

## Sampled least squares

The paper uses $\ell^2$ without prescribing a sample set or weights. Sample uniformly on the six-point set $\{\pm1/2,\pm3/4,\pm1\}$. This is also the squared Frobenius objective on the real diagonal matrix with these eigenvalues. The same parity decomposition and the exact two-variable normal equations give
\[
p_d(x)=\frac{1006}{477}x-\frac{544}{477}x^3 .
\]
The positive-node residuals, in order, are $-14/159,16/159,-5/159$. Their squares are distinct. Reflection gives only the two maximal absolute errors at $\pm3/4$. Orthogonality minimizes the squared objective on the full quartic class. Uniqueness follows because a polynomial of degree at most four that vanishes at all six nodes is zero.

The sampled minimizer also fails equioscillation when its error is inspected on the whole of $I$. It has a unique maximum on $J$ at $r=\sqrt{503/816}$, as is seen from
\[
p_d(r)-p_d(x)=\frac{544}{477}(x-r)^2(x+2r).
\]
The minimum on $J$ occurs uniquely at $1/2$ by the same endpoint factorization, now with $a+7b/4=54/477>0$. The positive residual at $r$ is at least its value $16/159$ at $3/4$, and so exceeds the magnitude $14/159$ at the minimum. The absolute residual consequently has precisely the two maximizers $\pm r$ on $I$.

The failure also persists for all sufficiently fine uniformly spaced symmetric grids, with both endpoints in each half-interval. The normalized sampled moments converge to the continuous moments by Riemann sums. Their Gram matrix has a nonsingular limit because $x$ and $x^3$ are linearly independent on $J$. Thus the cubic coefficients converge to the continuous values. The strict inequalities $b<0$, $a+7b/4>0$, the positive slope of the upper tangent at $3/4$, and the gap between that tangent at $1$ and $-e(1/2)$ persist near those values. The same two comparisons giving the continuous maximum then show that the sampled fit has only the endpoint maxima $\pm1/2$, on its grid and in the ambient intervals.

## Alternation and scope

Both fits are cubics. Two global maxima of the absolute residual cannot supply the six alternating extrema in the source's surrounding description, the usual five required for uniform approximation in the cubic space, or the three on the positive half required in the two-dimensional odd space. The classical alternation theorem and Polar Express results concern uniform minimax approximation. The specific least-squares counterexamples here use the exact polynomial circuit class from Problem 6.4. [Trefethen, Approximation Theory and Approximation Practice, Theorem 10.1](https://people.maths.ox.ac.uk/trefethen/ATAP/), [Amsel et al., Polar Express](https://arxiv.org/abs/2505.16932).

`LeastSquaresSign.lean` verifies the real circuit class in `two_gate_class`, gives the interval and sample objectives in `written_continuous_cost` and `written_sampled_cost`, and checks optimality and the exact maximizing locations in `continuous_counterexample` and `sampled_counterexample`. The manuscript supplies uniqueness, the diagonal-matrix identification, and dense-grid persistence.
