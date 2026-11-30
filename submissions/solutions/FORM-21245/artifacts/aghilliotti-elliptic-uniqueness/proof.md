# Smooth positive variable couplings can destroy Dirichlet uniqueness

Problem 2 in A. G. Ramm's *Some open problems in analysis*, p. 2, asks whether a coupled homogeneous Dirichlet system
\[
Lu+a v=0,\qquad Mv-bu=0
\]
has only the zero solution when \(L,M\) are second-order, strictly positive self-adjoint elliptic Dirichlet operators with real coefficients, the bounded domain has smooth connected boundary, and \(a,b\) are strictly positive smooth functions on its closure. The answer is no. The construction below yields an exact counterexample on a solid torus in \(\mathbb R^3\). The 2025 follow-up proves uniqueness for constant \(a,b>0\) in Theorem 1 and explicitly poses the variable-coefficient question on p. 72. The same smooth counterexample answers that question. [2009 published Problem 2, p. 2](https://ajmaa.org/searchroot/files/pdf/v6n1/v6i1p15.pdf#page=2) · [Ramm 2025](https://doi.org/10.17352/amp.000148)

## Two exact periodic identities

Write \(x=\cos\theta\), \(y=\sin\theta\), \(w=y+\tfrac18\cos3\theta\), and set
\[
 (z_1,g_1)=(x,w),\qquad (z_2,g_2)=(-w,x).
\]
Primes denote differentiation with respect to \(\theta\). Define trigonometric polynomials \(H_i,C_i\) by
\[
 H_1=16-8xy,\quad C_1=16,\qquad
 H_2=\tfrac{16}{3},\quad C_2=\tfrac{49}{12}+5y^2-8xy .
\]
For both \(i\), the identity \(z_i-z_i''=z_i'H_i+g_iC_i\) follows by differentiation and \(\cos3\theta=x(1-4y^2)\), \(\sin3\theta=y(3-4y^2)\). The coefficients are positive since \(C_1=16\) and
\[
 C_2=\tfrac1{12}+5y^2+4(x-y)^2.
\]

Let \(\langle P\rangle\) be the constant Fourier coefficient of a trigonometric polynomial \(P\), and define
\[
 P_i=z_i'g_i,\qquad
 F_i=(1+d_i\cos2\theta+e_i\sin2\theta)^{N_i},
\]
where
\[
 (d_1,e_1,N_1)=\left(\tfrac{255}{257},-\tfrac{32}{257},256\right),
 \qquad
 (d_2,e_2,N_2)=\left(-\tfrac{35}{37},-\tfrac{12}{37},128\right).
\]
Both pairs \((d_i,e_i)\) have norm 1 and \(d_i>-1\). The base of each power is the square
\[
 1+d\cos2\theta+e\sin2\theta
 =\frac{((1+d)x+ey)^2}{1+d},
\]
so \(F_i\ge0\). The exact moment ratios are
\[
 \frac{\langle P_1F_1\rangle}{\langle F_1\rangle}
 =\frac{2380757}{1459814998},\qquad
 \frac{\langle P_2F_2\rangle}{\langle F_2\rangle}
 =\frac{94075}{4591626}.
\]
For direct verification, put \(T=e^{2i\theta}\), \(D_0=d-ie\). Then
\[
 1+d\cos2\theta+e\sin2\theta=\tfrac12(1+D_0T)(1+\overline D_0 T^{-1}),
 \qquad |D_0|=1 .
\]
Thus the coefficient of \(T^k\) in the \(N\)-th power is
\(2^{-N}\binom{2N}{N+k}D_0^k\) for \(-N\le k\le N\), with the negative powers interpreted by \(\overline D_0=D_0^{-1}\). The two moment evaluations only use \(|k|\le2\) because
\[
\begin{aligned}
 P_1&=-\tfrac12+\tfrac12\cos2\theta+\tfrac1{16}\sin2\theta-\tfrac1{16}\sin4\theta,\\
 P_2&=-\tfrac12-\tfrac12\cos2\theta+\tfrac3{16}\sin2\theta+\tfrac3{16}\sin4\theta .
\end{aligned}
\]
In particular, all quantities in each moment evaluation are rational.

Set
\[
 t_i=\frac{\langle H_i\rangle}{\langle P_iF_i\rangle}>0,\qquad
 \widetilde H_i=H_i-t_iP_iF_i,\qquad
 \widetilde C_i=C_i+t_i(z_i')^2F_i .
\]
These modifications leave \(z_i'\widetilde H_i+g_i\widetilde C_i=z_i-z_i''\), make \(\langle\widetilde H_i\rangle=0\), and preserve strict positivity of \(\widetilde C_i\). Define a real trigonometric polynomial \(J_i\) by taking each nonconstant Fourier coefficient of \(\widetilde H_i\) at frequency \(k\) and dividing it by \(ik\), with zero constant coefficient. Conjugate symmetry of those coefficients makes \(J_i\) real. Its derivative is \(\widetilde H_i\). The functions \(q_i=\exp(J_i)\) and \(A_i=q_i\widetilde C_i\) are smooth, positive, and \(2\pi\)-periodic. The product rule gives the exact identities
\[
 -(q_i z_i')'+q_i z_i=A_i g_i\qquad(i=1,2).
\]

## Dirichlet operators on a solid torus

Let \(D\) be the bounded Euclidean domain
\[
 D=\{(X,Y,Z):(\sqrt{X^2+Y^2}-3)^2+Z^2<1\}.
\]
Its closure stays away from the axis \(\{X=Y=0\}\). Its boundary is smooth and connected, with coordinates \((\theta,s,t)\) given by
\[
 (X,Y,Z)=((3+s)\cos\theta,(3+s)\sin\theta,t),\qquad
 \theta\in\mathbb R/(2\pi\mathbb Z),\qquad s^2+t^2<1 .
\]
For the boundary use \(s^2+t^2=1\). Put \(\rho=3+s\), \(r^2=s^2+t^2\), and \(\phi=1-r^2\). The Euclidean volume element is \(\rho\,d\theta\,ds\,dt\). Define the transverse differential expression
\[
 B=-\frac{1}{8\rho}\operatorname{div}_{s,t}\big((2-r^2)\nabla_{s,t}\big)
       +(1-\rho^{-1}).
\]
The divergence here acts on the product of \(2-r^2\) with the gradient of the input. Since
\(\operatorname{div}_{s,t}((2-r^2)\nabla_{s,t}\phi)=-8\phi\),
we have \(B\phi=\phi\).

For any of the two positive angular \(q\)'s, define
\[
 {\cal L}_q f=-\partial_\theta(q\,\partial_\theta f)+q Bf .
\]
Take its self-adjoint Dirichlet realization on \(L^2(D)\). In the displayed coordinates, its principal form on real cotangent vectors \((\xi_\theta,\xi_s,\xi_t)\) is
\[
 q\,\xi_\theta^2+\frac{q(2-r^2)}{8\rho}(\xi_s^2+\xi_t^2).
\]
The coefficients are real and smooth up to the boundary, and the form is uniformly elliptic. Indeed, \(q\) has a strictly positive minimum on the circle, \(2-r^2\ge1\), and \(2\le\rho\le4\) on the closure. In the Euclidean orthonormal cylindrical frame, the angular term has coefficient \(q\rho^2\), and each transverse coefficient is at least \(q/32\). The periodic angular and transverse coefficients therefore give a smooth Euclidean principal form with lower bound \((\min q)/32\).

Integration by parts on the circle and disk gives the Dirichlet quadratic form
\[
 \langle {\cal L}_q f,f\rangle
 =\int \left(q|\partial_\theta f|^2\rho
     +\frac{q(2-r^2)}8\big(|\partial_s f|^2+|\partial_t f|^2\big)
     +q(\rho-1)|f|^2\right)\,d\theta\,ds\,dt
 \ge \tfrac{\min q}{2}\|f\|_{L^2(D)}^2 .
\]
This smooth symmetric uniformly elliptic expression has the strictly positive self-adjoint Dirichlet realization given by its closed form on \(H^1_0(D)\). Smooth Dirichlet functions belong to its domain and it acts on them by the displayed differential expression.

Finally take
\[
 L={\cal L}_{q_1},\quad M={\cal L}_{q_2},\qquad
 u=z_1\phi,\quad v=z_2\phi,\qquad a=A_1,\quad b=A_2 .
\]
The functions \(u,v\) are real, smooth and nonzero and vanish on the entire boundary. Since \(B\phi=\phi\),
\[
 Lu=A_1g_1\phi=-av,\qquad Mv=A_2g_2\phi=bu .
\]
The couplings are smooth and strictly positive on the closure. The two operators satisfy the strict positivity, self-adjointness, regularity and ellipticity assumptions.

## Reproduction

Run `python3 check_certificate.py` from this artifact directory. The script expands the two Fourier kernels by exact integer convolution, then checks the unmodified and modified angular equations, the positive sum-of-squares decompositions, the two positive rational moment ratios, the zero constant terms, and the real periodic antiderivatives over \(\mathbb Q(i)\). It also verifies the transverse divergence identity coefficientwise. The written proof transports the angular identities to the smooth Euclidean domain and verifies the elliptic Dirichlet operator hypotheses by the explicit transverse calculation and quadratic forms. The checker uses exact arithmetic throughout.
