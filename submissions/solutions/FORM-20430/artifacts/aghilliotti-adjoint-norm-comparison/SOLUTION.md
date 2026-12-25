# The closure of Seddik's comparison with the adjoint

In Problem 3 of *Closed operator inequalities and open problems*, Seddik asks for the closures of (19) and (20). The closure of (20) is precisely the invertible operators that are nonzero complex scalar multiples of a self-adjoint operator or of a unitary operator. The source defines the closure as the full class of first operators for which the comparison holds for every bounded second operator. [Seddik, §§1 and 6, pp. 147–148 and 154](https://files.ele-math.com/articles/mia-14-12.pdf)

Let \(\mathcal B(\mathscr H)\) denote the bounded operators on a complex Hilbert space and let \(S\) be invertible. The zero Hilbert space has only its identity operator and the classification holds there. On a nonzero space write \(S=UH\) for the unitary polar factor \(U\) and the positive invertible modulus \(H=(S^*S)^{1/2}\). The comparison in (20) is
\[
 \|SXS^{-1}+S^{-1}XS\|\le
 \|S^*XS^{-1}+S^{-1}XS^*\| \qquad(X\in\mathcal B(\mathscr H)).
\]
Substitute \(X=SYS\), which ranges over all bounded operators as \(Y\) does. This gives
\[
 \|S^2Y+YS^2\|\le\|H^2Y+YUH^2U^*\|.
 \tag{1}
\]

## The comparison forces normality

Take \(X=U\) in (20), which corresponds to \(Y=H^{-2}U^*\) in (1). The right-hand operator is \(2U^*\). Multiplying the left-hand operator by \(U^*\) on the left preserves its norm and gives
\[
 T=H U H^{-1}U^*+U^*H^{-1}U H.
\]
Thus \(\|T\|\le2\). The order inequality \(T+T^*\le4I\) follows by Cauchy–Schwarz. Set \(K=U H^{-1}U^*+U^*H^{-1}U\). We obtain
\[
 HK+KH\le4I,\qquad H(2H^{-1}-K)+(2H^{-1}-K)H\ge0.
\]
For positive invertible \(H\), the implication \(HZ+ZH\ge0\Longrightarrow Z\ge0\) follows by the Cayley transform \(Q=(H-I)(H+I)^{-1}\). Indeed,
\[
 (H+I)Z(H+I)-(H-I)Z(H-I)=2(HZ+ZH)\ge0.
\]
Conjugating by \((H+I)^{-1}\) gives \(Z\ge QZQ\). The functional calculus for \(H\) gives \(Q=Q^*\) and \(\|Q\|<1\), since \(|(\lambda-1)/(\lambda+1)|<1\) on the compact positive spectrum of \(H\). Iterated conjugation gives \(Z\ge Q^nZQ^n\) for each \(n\), and the right side tends to zero in norm. Consequently \(K\le2H^{-1}\).

For fixed \(x\), set \(a_n=\langle U^n H^{-1}U^{-n}x,x\rangle\) for all \(n\in\mathbb Z\). Conjugating the inequality for \(K\) gives \(a_{n-1}+a_{n+1}\le2a_n\). The sequence is real and bounded by \(\|H^{-1}\|\|x\|^2\) in absolute value. Its successive differences decrease. Any strictly positive difference makes the sequence unbounded toward negative indices, and any strictly negative difference makes it unbounded toward positive indices. Thus \(a_1=a_0\) for every \(x\). Polarization gives \(UH^{-1}U^*=H^{-1}\), so \(UH=HU\).

## Classification after normality

Write \(J=H^{-1}\) and \(v=U^*\). Since \(U\) commutes with \(H\), the left-hand operator in (20) equals \(\mathcal A(X)\) and the right-hand one equals \(v\mathcal B(X)v\), where
\[
 \mathcal A(X)=U(HXJ)v+v(JXH)U,\qquad
 \mathcal B(X)=HXJ+JXH.
\]
Thus \(\|\mathcal A(X)\|\le\|\mathcal B(X)\|\), and both maps take \(I/2\) to \(I\). For self-adjoint \(X\), let \(B=\mathcal B(X)=B^*\) and \(A=\mathcal A(X)\). The comparison at \(I/2+itX\) and the C*-identity give
\[
 \|I+itA\|^2\le \|I+itB\|^2=\|I+t^2B^2\|\le 1+t^2\|B\|^2
 \quad(t\in\mathbb R).
\]
For any unit vector \(x\), the squared norm of \(x+itAx\) has constant term \(1\) and linear term \(2\operatorname{Re}\langle itAx,x\rangle\), with the inner product taken linear in its first argument. Taking both signs of \(t\) and letting its absolute value tend to zero shows that \(\langle Ax,x\rangle\) is real. Polarization gives \(A=A^*\). Decomposition into self-adjoint parts and complex linearity give \(\mathcal A(X^*)=\mathcal A(X)^*\) for every \(X\). Expanding at \(X^*\) gives
\[
 U(HXJ-JXH)v=v(HXJ-JXH)U .
\]
Multiply on both sides by \(U\) on the left and on the right, and take \(X=HWH\). Writing \([A,B]=AB-BA\), we obtain
\[
 [V,[P,W]]=0\quad \text{for every }W,\qquad V=U^2,\quad P=H^2.
\]

To see that \(P\) or \(V\) is scalar, for two orthogonal pairs \(a,b\) and \(c,d\) let \(\ell(L)=\langle Lb,a\rangle\) and \(m(L)=\langle Ld,c\rangle\). Test the double commutator with the rank-one map \(W=bc^*\) and take its coefficient between \(d\) and \(a\). The terms with an identity factor vanish since the pairs are orthogonal. The remaining terms give
\[
 \ell(V)m(P)+\ell(P)m(V)=0.
\]
If \(P\) is nonscalar there is such an \(\ell\) with \(\ell(P)\ne0\). Otherwise \(Pb\) would lie in the span of \(b\) for every \(b\), forcing \(P\) scalar by applying \(P\) to sums of independent vectors. Set \(m=\ell\) to obtain \(\ell(V)=0\), then take arbitrary \(m\) to obtain \(m(V)=0\). Thus \(Vb\) belongs to the span of \(b\) for every \(b\), so \(V\) is scalar.

If \(P\) is scalar, the positive square root \(H\) is a positive scalar and \(S\) is a scalar multiple of \(U\). If \(U^2=\zeta I\), unitarity gives \(|\zeta|=1\). Pick \(\eta\) with \(\eta^2=\zeta\) and \(|\eta|=1\). The operator \(\eta^{-1}U\) is unitary and equals its own inverse, so it is self-adjoint. It commutes with \(H\), which shows that \(\eta^{-1}S\) is self-adjoint.

Conversely, if \(S=\lambda A\) with \(A\) invertible self-adjoint and \(\lambda\ne0\), the operator on the right of (20) is \((\bar\lambda/\lambda)\) times the one on the left. Their norms agree. If \(S=\lambda U\) with \(U\) unitary, the left-hand norm is at most \(2\|X\|\) by the triangle inequality. The right-hand operator equals \(2(\bar\lambda/\lambda)U^*XU^*\), with norm \(2\|X\|\).

## Prior results

Seddik's 2019 Theorems 1 and 2 already classify the operators in (17) and (18), the separate Problems 1 and 2. Seddik's 2011 characterization of scalar multiples of unitary operators already gives the closure of (19), the first part of Problem 3. Conde, Moslehian and Seddik restated (20) as their (1.16) in 2012 and recorded the classifications of neighboring comparisons. Seddik’s 2023 Proposition 5.13 compares separate sums of norms and characterizes normality. In (20) both expressions depend on \(S\), and the right-hand norm is \(2\|X\|\) once \(S\) is a scalar multiple of a unitary. For a scalar multiple of an invertible self-adjoint both sides can exceed \(2\|X\|\). For example, \(\operatorname{diag}(1,2i)\) is normal and fails (20) at \(X=I+\tfrac i2\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\), with norms \(11/4\) and \(\sqrt{89}/4\). [Seddik, *Selfadjoint operators, normal operators, and characterizations*](https://staff.univ-batna2.dz/sites/default/files/seddik_ameur/files/oper.matr_2019.pdf) · [Seddik, *Characterization of the class of unitary operators by operator inequalities*](https://doi.org/10.1080/03081087.2011.558504) · [Conde–Moslehian–Seddik, Eq. (1.16)](https://staff.univ-batna2.dz/sites/default/files/seddik_ameur/files/operator_inequalities_related_to_cpr_ineq.pdf) · [Seddik, 2023, Proposition 5.13](https://staff.univ-batna2.dz/sites/default/files/seddik_ameur/files/aot.pdf#page=26)


## Reproduction

The accompanying Lean 4 file proves `SeddikComparison.eq20_iff_scaled_unitary_or_selfAdjoint` with `Eq20` quantifying over all bounded complex-linear operators. It covers the zero-dimensional Hilbert space separately. It uses the repository's pinned Lean and Mathlib. From the repository root, run `python3 tools/lean_check.py --require-compile` followed by the path to `SeddikComparison.lean`.
