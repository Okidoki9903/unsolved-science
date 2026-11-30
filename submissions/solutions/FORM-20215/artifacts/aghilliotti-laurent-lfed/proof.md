# Two locally finite maps with a non-Mathieu image

The characteristic-zero statements in Zhao's Conjectures 1.5 and 4.4 both fail with the coefficient algebra \(B=M_2(\mathbb Q)\), a central indeterminate \(z\), and \(A=B[z,z^{-1}]\). Write \(\operatorname{CT}\) for the **matrix-valued** coefficient of \(z^0\). The image of each of the following maps is exactly \(M=\ker(\operatorname{CT})\):
\[
D\!\left(\sum_j C_jz^j\right)=\sum_j jC_jz^j,\qquad
E\!\left(\sum_j C_jz^j\right)=\sum_j(1-2^j)C_jz^j.
\]
The first is the ordinary \(\mathbb Q\)-derivation \(z\,d/dz\). Its Leibniz rule follows from \(i+j\) as the degree of a product of homogeneous terms. The second is the \(\mathbb Q\)-\(\mathcal E\)-derivation \(1-\phi\), where \(\phi(C_jz^j)=2^j C_jz^j\) is the algebra automorphism given by \(z\mapsto2z\). For either map, all iterates of a given Laurent polynomial lie in the finite-dimensional span of its finitely many individual matrix-monomial terms. Both maps are therefore locally finite. In both cases the multiplier vanishes at \(j=0\) and is invertible over \(\mathbb Q\) at every other integer \(j\), proving the image assertion. The hypotheses permit a noncommutative algebra \(A\). [Zhao, Conjectures 1.5 and 4.4, pp. 4 and 17](https://www.academia.edu/86926465/Some_open_problems_on_locally_finite_or_locally_nilpotent_derivations_and_E_derivations)

Take
\[
F=\begin{pmatrix}z^{2}&z\\0&z^{-2}\end{pmatrix},
\qquad G=z^{-1}I_2.
\]
For every positive integer \(n\), multiplication of upper triangular matrices yields
\[
F^n=\begin{pmatrix}
z^{2n}&\displaystyle\sum_{j=0}^{n-1}z^{\,4j-2n+3}\\[3pt]
0&z^{-2n}
\end{pmatrix}.
\]
The diagonal exponents are nonzero and the upper-right exponents odd, so every positive power lies in \(M\). When \(n=2m+1\), the upper-right coefficient at exponent \(1\) is \(1\), contributed exactly by \(j=m\). Thus \(\operatorname{CT}(GF^{2m+1})\) is the matrix unit \(E_{12}\) for every integer \(m\ge0\). The multiplier \(G\) is central, so the same identity holds for \(F^{2m+1}G\). This violates all three versions of the Mathieu property, and in particular the two-sided condition in Conjecture 1.5. It also disproves the published Grading-Extension conjecture 4.1, in the additive grading by the integers and the multiplicative grading by \(2^{\mathbb Z}\), and the published Conjecture 4.4 with one commutative free Laurent variable and a noncommutative coefficient algebra. In both extension statements take \(V=0\) in the neutral component; it is a Mathieu subspace because if every positive power lies in \(0\), then the element itself is zero. In the preprint formulation of Conjecture 4.4 this is already exactly the stated constant-term kernel.

The underlying triangular construction is closely related to Liu's February 2026 obstruction for a scalar **tracial** constant-term kernel. His matrix has diagonal exponents \(-1,1\) and upper-right exponent \(-1\). Its even powers have nonzero matrix-valued constant coefficient, which the trace misses. Liu's construction already gives a route to our fixture: substitute \(z^2\) for \(z\) and conjugate by \(\operatorname{diag}(z^3,1)\). This gives diagonal exponents \(-2,2\) and upper-right exponent \(1\). Interchanging the two diagonal monomials leaves every upper-right power entry unchanged by reversing the sum index. The parity change makes the entire constant matrix vanish in each pure power, and \(z^{-1}I_2\) then selects a recurring nonzero entry. The resulting matrix-valued kernel obstruction is what is required for the images in Zhao's LFED conjecture. [Liu, Galois rigidity of Laurent periods and tracial Mathieu kernels over locally cyclic groups, Theorem 3.1, p. 4](https://zenodo.org/records/21710997)

Duistermaat–van der Kallen's scalar Laurent result is Theorem 4.5 of the source. Van den Essen and Zhao also analyze a failure of the constant-term kernel in formal Laurent series; that example involves infinitely many Laurent terms and a setting with no nonzero locally finite derivations. Graham's recent separate \(\mathcal E\)-derivation counterexample concerns Conjecture 1.6 and ideal images under a locally nilpotent operator. The present maps concern the image of the entire algebra under locally finite operators as in Conjecture 1.5. [Zhao, Theorem 4.5](https://arxiv.org/pdf/1701.05992v2#page=17) · [Van den Essen–Zhao, §3](https://arxiv.org/abs/1708.05813) · [Graham, LNED](https://hexagonmath.org/2611.00838v1)


## Reproduction

`LaurentImage.lean` works in the integer-indexed monoid algebra with coefficients in \(M_2(\mathbb Q)\), which is the central Laurent-polynomial algebra. `LaurentImage.ordinary_lfed_disproof` verifies the ordinary Leibniz rule, local finiteness, and failure of the Mathieu condition for the image. `LaurentImage.epsilon_lfed_disproof` verifies the same conclusion for identity minus the algebra endomorphism. `LaurentImage.matrix_laurent_constant_term` gives the coefficientwise kernel failure used for Conjectures 4.1 and 4.4. Run `python tools/lean_check.py --require-compile path/to/LaurentImage.lean`.
