# Gradient-type affine fibrations with singular locus of any codimension at least two

Ruzhansky asks whether the essential singular locus must have complex dimension $n-2$ for gradient-type affine fibrations satisfying (A1) and (A2). The question immediately follows the conjecture about unions of affine spaces in §2. The examples here have singular locus of every complex codimension $m\ge2$. In particular, $m=3$ disproves the dimension assertion. Their singular loci are affine. [Source, §2, pp. 5–6](https://arxiv.org/pdf/0711.0605v1#page=5).

Let $Y=\mathbb C^m$, let $X=\mathbb C^{m^2+m}$ have coordinates $x_{ij}$ and $z_i$, and take $\Omega=X\times Y=\mathbb C^{m^2+2m}$. Set
\[
F(y)=((y_i y_j)_{i,j=1}^m,(y_i^3)_{i=1}^m),\qquad
\Psi(x,z,y)=\sum_{i,j}x_{ij}y_i y_j+\sum_i z_i y_i^3 .
\]
All bilinear pairings and transposes below are complex-linear. Write $D_y=DF(y)$. Then
\[
D_y h=((y_i h_j+h_i y_j)_{i,j},(3y_i^2h_i)_i),\qquad
\Gamma(x,z,y)=\nabla\Psi(x,z,y)=(F(y),D_y^T(x,z)).
\]
The diagonal quadratic and coordinate cubic values recover every $y_i$. A zero square gives zero. Otherwise the ratio of the cube to the square gives $y_i$. Hence $F$ is globally injective. If $y\ne0$, choose $i$ with $y_i\ne0$. The $(i,i)$ coefficient in $D_y h=0$ gives $h_i=0$. Then the $(i,j)$ coefficients give $h_j=0$ for all $j$. Thus $D_y$ has rank $m$ and its transpose is onto.

At $y\ne0$, the Hessian has block form
\[
D\Gamma=\begin{pmatrix}0&D_y\\D_y^T&H(x,z,y)\end{pmatrix}.
\]
Any vector in its kernel has $Y$-component zero by injectivity of $D_y$. Its $X$-component is then in $\ker D_y^T$, which has dimension $m^2$. The Hessian therefore has rank $2m$. At $y=0$, $D_y=0$ and the Hessian has rank at most $m$. This proves (A1) and identifies the maximal-rank locus as $X\times(Y\setminus\{0\})$. On this locus, equality of the $F$ components of $\Gamma$ forces equality of $y$. Equality of the remaining components gives exactly one translate of $\ker D_y^T\times\{0\}$. This describes the entire fiber in $\Omega$ and proves (A2).

For $y\ne0$, these kernels vary continuously. For instance, $D_y^T$ is a full row rank matrix there, and the orthogonal projection onto its kernel is $I-(D_y^T)^*(D_y^T(D_y^T)^*)^{-1}D_y^T$. To test extension over any $((x,z),0)$, consider the vector $e_{22}$ of the $X$-space. At $y=t e_1$ with $t\ne0$ it is in the kernel of the Hessian, since $D_{t e_1}^T e_{22}=0$. At $y=t e_2$, every $v\in\ker D_{t e_2}^T$ satisfies
\[
2t v_{22}+3t^2 v_{z_2}=0.
\]
If the kernel map extended continuously, its orthogonal projection applied to $e_{22}$ would tend to $e_{22}$ along both paths. This uses the standard graph chart for the Grassmannian. For the graph of $B:U\to U^\perp$, the projector is $\binom{I}{B}(I+B^*B)^{-1}(I,B^*)$, which varies continuously with $B$. Along the second path, divide the last identity by $t$ and take the limit. The alleged limit would satisfy $2=0$. Thus every point with $y=0$ is an essential singularity, independently of the fixed $X$-component.

It follows that $\Omega_{\rm sing}=X\times\{0\}$ has dimension $m^2+m=n-m$. For $m=3$, the ambient dimension is $15$, the maximum Hessian rank is $6$, and the singular dimension is $12$. The construction answers the dimension question for gradient-type fibrations. It is compatible with the separate conjecture that their singular loci are unions of affine spaces.

Theorem 2.3 of the source gives dimension sharpness for general holomorphic maps and does not require the map to be a gradient. Ruzhansky's earlier survey, §4.4, already isolates the gradient-type dimension question. The linear dependence of $\Psi$ on the $X$ coordinates is also familiar from homogeneous Perazzo polynomials with degenerate Hessian. Retaining only the quadratic monomials in this construction would make $F(y)=F(-y)$ and would permit a second affine component of a generic gradient fiber, because both transposed derivatives are onto. The coordinate cubes separate the two parameters while preserving the two limiting kernel tests. [Ruzhansky's earlier survey, pp. 145–146](https://www.mathnet.ru/links/6dfcbe0786c874bd80c22020ead2a7af/rm250_eng.pdf), [Perazzo 3-folds and the weak Lefschetz property](https://doi.org/10.1016/j.jalgebra.2023.03.008).

## Verification

The accompanying Lean file checks the actual complex Fréchet derivative of the polynomial and its gradient, the exact Hessian rank at every nonzero parameter, the rank bound at zero, and the global fiber as one affine translate. It also checks the codimension count and the contradiction for a continuous choice of the projected vector through the two axes. The written Grassmannian chart identifies that contradiction with failure of continuous extension of the kernel map. The displayed full-rank kernel projector shows continuity at all remaining points.
