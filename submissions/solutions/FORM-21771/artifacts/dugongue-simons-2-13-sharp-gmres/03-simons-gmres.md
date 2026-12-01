# Sharp GMRES iteration counts for coupled upwind channels

Simons Workshop Problem 2.13 asks for a nonsymmetric model whose preconditioned eigenvalue distribution accurately predicts GMRES iteration counts, together with the mechanism behind that correspondence. The model below has $m$ separated, nontrivial eigenvalue clusters on every grid. Exact-arithmetic GMRES reduces every left-preconditioned residual by a factor of one half in $m$ steps, and some residuals need all $m$ steps. The preconditioned matrix is defective on every grid. [Workshop Problem 2.13](https://arxiv.org/html/2602.05394v3#S2.Thmproblem13)

## The transport model and its preconditioner

Fix $m\geq 1$ and a grid with $N\geq 3$ nodes $x_n=n/N$, $1\leq n\leq N$, of spacing $h=1/N$. Put
$$
\lambda_i=1+\frac{i}{m+1}\quad(1\leq i\leq m),\qquad
g(x)=x,\qquad d(x)=\max(0,\tfrac12-x)^2.
$$
The parameter $\delta>0$ will depend on $m$ and the requested tolerance, independently of $N$. On $0<x<1$ consider the one-way coupled transport system
$$
\frac{\mathrm d}{\mathrm dx}
  \big((\lambda_i+\delta(d(x)+g(x)))u_i(x)-4u_{i+1}(x)\big)
=f_i(x),\qquad 1\le i\le m ,
$$
with $u_{m+1}=0$ and homogeneous inflow $u_i(0)=0$. The flux matrix is upper triangular with strictly positive diagonal, and the inflow condition is consistent with the transport direction. Integrating the flux from zero and using pointwise invertibility determines the solution.

Use the discrete flux
$$
q_{i,n}=(\lambda_i+\delta d(x_n))u_{i,n}-4u_{i+1,n}
        +\delta g(x_n)u_{i,n-1},
\qquad q_{i,0}=0,\qquad u_{i,0}=0.
$$
The discrete equation balances the flux on each cell,
$$
(Au)_{i,n}=\frac{q_{i,n}-q_{i,n-1}}{h},
\qquad f_{i,n}=\frac{1}{h}\int_{x_{n-1}}^{x_n}f_i(x)\,\mathrm dx.
$$
For smooth $u_i$ this scheme is first-order consistent. The only flux change from its exact value is $\delta g(x_n)(u_i(x_n-h)-u_i(x_n))$. Away from the inflow its adjacent differences are $O(h^2)$ because $g$ is Lipschitz, $u_i$ has bounded first and second derivatives, and the backward difference of $u_i$ across two adjacent cells differs by $O(h^2)$. On the first cell the flux perturbation is $O(h^2)$ since $g(h)=h$ and the perturbation at zero vanishes. Dividing by $h$ gives the consistency estimate on every cell.

Let $S$ be the spatial shift with $(Sv)_1=0$ and $(Sv)_n=v_{n-1}$ for $n\ge 2$. Write $D=\operatorname{diag}(d(x_n))$ and $G=\operatorname{diag}(g(x_n))$. The block diagonal preconditioner
$$
M=I_m\otimes h^{-1}(I_N-S)
$$
can be applied inversely by $m$ forward sweeps, using $O(mN)$ operations. In the channel ordering the preconditioned matrix is exactly
$$
B=M^{-1}A=B_0+E,\qquad
B_0=\begin{pmatrix}
\lambda_1 I_N & -4I_N & &\\
&\lambda_2 I_N&\ddots&\\
&&\ddots&-4I_N\\
&&&\lambda_m I_N
\end{pmatrix},
\qquad E=I_m\otimes\delta(D+GS).
$$
In particular, $\|E\|_2\le 2\delta$. This preconditioner removes the common derivative while leaving all spatial flux corrections and the one-way channel coupling in the GMRES matrix.

## The eigenvalue clusters and defect

Assume $0<\delta\le 1/(4(m+1))$. Block triangularity reduces the spectrum to the spectra of the $m$ diagonal blocks. Each is lower bidiagonal in the spatial index, with exact eigenvalues
$$
\lambda_i+\delta d(x_n),\qquad 1\le n\le N .
$$
The intervals $[\lambda_i,\lambda_i+\delta/4]$ are disjoint, and each contains exactly $N$ eigenvalues counted with algebraic multiplicity. Each cluster has positive width because $d(x_1)>0=d(x_N)$. The matrix $B$ is invertible since its eigenvalues are positive.

The eigenvalue $\lambda_i$ has algebraic multiplicity $\lfloor N/2\rfloor+1$. In its own diagonal block, every subdiagonal entry $\delta g(x_n)$ with $n\ge 2$ is nonzero. For a fixed eigenvalue, the last row of its eigenvector equation determines the penultimate coordinate from the last coordinate, and successively higher rows determine all earlier coordinates. Therefore its eigenspace has dimension at most one, and it has dimension one because $\lambda_i$ is an eigenvalue. In the full matrix $B$, the blocks with channel index greater than $i$ give zero components by backward substitution. For smaller indices their diagonal blocks minus $\lambda_i I_N$ are invertible, so those components are uniquely recovered from the $i$-th one. Thus $\lambda_i$ also has a one-dimensional eigenspace in $B$. Its Jordan block has length $\lfloor N/2\rfloor+1$.

## A uniform $m$-step residual bound

Let $0<\theta<1$ be the desired residual contraction. In addition to the preceding separation condition choose
$$
0<\delta\le
\min\left\{\frac1{4(m+1)},\frac{\theta}{2m\,8^{m-1}}\right\}.
$$
The first $i$ channel blocks span a $B_0$-invariant space $V_i$, with $V_0=0$. On $V_i/V_{i-1}$, the operator $B_0$ acts by the scalar $\lambda_i$. Consequently $B_0-\lambda_i I$ maps $V_i$ into $V_{i-1}$. Applying these factors from $i=m$ down to $1$ annihilates every vector. In particular
$$
p(z)=\prod_{i=1}^{m}(1-z/\lambda_i)
\quad\text{satisfies}\quad p(0)=1,\qquad p(B_0)=0.
$$

The norms of $B_0$ and $B$ are at most $6$ and $6+2\delta$, respectively. Each factor $I-B_0/\lambda_i$ or $I-B/\lambda_i$ has norm at most $8$. The difference of the two factors has norm at most $2\delta$. Replace the factors of $p(B_0)$ by the corresponding factors of $p(B)$, one at a time. Each of the $m$ differences is a product with one changed factor and at most $m-1$ other factors. Hence
$$
\|p(B)\|_2=\|p(B)-p(B_0)\|_2\le 2\delta m\,8^{m-1}\le\theta .
$$

Consider GMRES applied to $Bx=M^{-1}b$ starting at any $x_0$. Write $r_k=M^{-1}(b-Ax_k)$. From an initial residual $r_0$, every vector $q(B)r_0$ with $\deg q\le k$ and $q(0)=1$ is achievable as a residual at step $k$. Indeed, $q(z)=1-zs(z)$ with $\deg s\le k-1$ gives the Krylov correction $s(B)r_0$, and every Krylov correction has this form. GMRES minimizes the Euclidean norm over the achievable residuals. Taking $q=p$ yields
$$
\|r_m\|_2\le \theta\|r_0\|_2 .
$$
The same reasoning applies to each restarted cycle of $m$ steps. For unrestarted GMRES, the polynomial $p^\ell$ gives $\|r_{\ell m}\|_2\le \theta^\ell\|r_0\|_2$ for $\ell m$ within the system dimension, and exact convergence holds after the dimension is reached. These estimates are uniform in $N$.

For a prescribed relative forward error $\varepsilon\in(0,1)$, let
$$
K_m=14\sum_{j=0}^{m-1}8^j .
$$
To see $\kappa_2(B)\le K_m$, split $B=L+U$ into its block diagonal and strictly upper block parts. The inverse of each diagonal block has norm at most $2$ by the geometric series for the perturbation of $\lambda_i I_N$. The matrix $L^{-1}U$ is strictly upper block triangular, with norm at most $8$ and $m$-th power zero. The finite geometric series gives $\|B^{-1}\|_2\le 2\sum_{j=0}^{m-1}8^j$, and $\|B\|_2<7$. Choose the above parameter $\theta=\varepsilon/K_m$. Then $\|x_m-x_\ast\|_2\le\varepsilon\|x_0-x_\ast\|_2$ for the exact discrete solution $x_\ast$, by applying $B^{-1}$ to $r_m$ and bounding $\|r_0\|_2$ by $\|B\|_2\|x_0-x_\ast\|_2$.

## Some right-hand sides require $m$ steps

Use the last spatial unit vector $v=e_N$. We have $Sv=0$ and $Dv=0$, so the subspace in which every channel is proportional to $v$ is invariant under $B$. On this subspace $B$ acts as the $m\times m$ upper bidiagonal matrix $H$ with diagonal $\lambda_i$ and superdiagonal $-4$. Choose $r_0=e_m\otimes v$, which is obtained from $x_0=0$ and $b=Mr_0$. GMRES stays in this subspace and is isometric to GMRES for $H$ with initial residual $e_m$.

For $0\le k<m$, the $k$-dimensional Krylov space for $H$ is spanned by $e_{m-k+1},\ldots,e_m$ and is zero if $k=0$. In fact, $H^j e_m$ has lowest nonzero coordinate $m-j$, with coefficient $(-4)^j$, for $0\le j<m$. The images of these $k$ coordinate basis vectors lie in the $(k+1)$-dimensional span of $e_{m-k},\ldots,e_m$, and are independent since $H$ is invertible. Their orthogonal complement there is the line spanned by $w$ defined by
$$
w_m=1,\qquad w_{i-1}=\frac{\lambda_i}{4}\,w_i
\quad(m-k+1\le i\le m).
$$
Thus the GMRES residual is the orthogonal projection of $e_m$ onto that line. Because $\lambda_i<2$, it satisfies
$$
\frac{\|r_k\|_2}{\|r_0\|_2}
=\left(\sum_{j=0}^{k}|w_{m-j}|^2\right)^{-1/2}
\ge \left(\sum_{j=0}^{k}4^{-j}\right)^{-1/2}
\ge\frac{\sqrt3}{2}.
$$
For $\theta=1/2$, the worst-case number of iterations to meet the tolerance is therefore exactly $m$, for every $m$ and every $N\ge 3$. The same right-hand side gives the lower bound for any fixed $\theta<\sqrt3/2$ if $\delta$ is chosen for that tolerance.

## What makes the correspondence hold

The upwind sweep exposes a one-way coupling of $m$ channels. In the zero-width reference matrix the same scalars that locate the clusters give the scalar actions on the successive channel quotients. Their $m$ factors therefore annihilate the reference matrix. The controlled within-channel correction preserves the separated clusters and keeps the same polynomial small in matrix norm, even while Jordan blocks grow with the grid. The coupling can also change the iteration count while leaving every eigenvalue fixed. Setting the superdiagonal channel blocks to zero preserves the cluster spectra. In this decoupled matrix $\widetilde B$, each diagonal block is within $2\delta$ of $\lambda_i I_N$, and $1<\lambda_i<2$. Consequently
$$
\|I-\tfrac23\widetilde B\|_2\le \tfrac13+\tfrac43\delta\le \tfrac12 .
$$
The polynomial $1-2z/3$ thus halves every residual in one GMRES step on the decoupled matrix, whereas the coupled family needs $m$ steps in the worst case.

The cluster-width condition depends on $m$ and the tolerance. The result applies to this exact-arithmetic preconditioned transport model. The SUPG transient-acceleration question is separately posed as Workshop Problem 2.14. The reference-matrix annihilation method builds on the earlier MathProofs note. [Workshop Problem 2.14](https://arxiv.org/html/2602.05394v3#S2.Thmproblem14) · [MathProofs upwind model](https://github.com/Dugongue/MathProofs/blob/main/GrochowEightSixth/upwind-gmres.md)
