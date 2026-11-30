# ARXP-30076 spec audit: Problem 3.17 (a) and (b) are already answered by a 2015 theorem

## Finding

Parts (a) and (b) of Problem 3.17, posed in the paper as open, are settled (yes, sharp) by a known theorem:
the interlacing theorem for symplectic eigenvalues of R. Bhatia and T. Jain, "On symplectic eigenvalues of
positive definite matrices", J. Math. Phys. 56, 112201 (2015), arXiv:1803.04647. In their notation
(symplectic eigenvalues in increasing order d_1(A) <= ... <= d_n(A), coordinates (q_1..q_n, p_1..p_n)):
if B is obtained from A by deleting, for some i, the i-th and (n+i)-th rows and columns, then
d_j(A) <= d_j(B) <= d_{j+2}(A) for 1 <= j <= n-1 (with d_{n+1}(A) = infinity).

Deleting one mode at a time until only mode j is left gives d_1(Sigma) <= d_1(Sigma_jj) = sqrt(det Sigma_jj)
(a 2x2 positive matrix [[a,b],[b,c]] has the single symplectic eigenvalue sqrt(ac - b^2)). In the paper's
decreasing order d_1(Sigma) is nu_n, so u_j >= nu_n for every j on the whole orbit: (a). The equipartitioned
case nu_j = nu is (b). Equality holds at Sigma = diag(nu_1, nu_1, ..., nu_n, nu_n), so the bound is sharp.
Only part (c), the description of the attainable set U(nu), remains open.

Bhatia and Jain give the interlacing theorem with an outline proof. For a self-contained check, the rest of
this file gives a four-step proof of (a) and (b) from the uncertainty relation Sigma + i nu_n Omega >= 0
(Simon, Mukunda and Dutta, Phys. Rev. A 49, 1567 (1994)), and verify_perdof.py checks every finite claim
it uses on 20,591 exact rational instances. None of this is claimed as new.

Source: arXiv:2607.07851v1, "Kime-Representation Formulations of Three Open Problems in the
Foundations of Classical Mechanics", Problem "Symplectic Schur--Horn problem for within-DOF
uncertainties" (label prob:schurhorn, Problem 3.17).

## Question, quoted from the TeX source

> Characterize, for fixed symplectic spectrum nu_1 >= ... >= nu_n > 0, the attainable set
> U(nu) = {(u_1(Sigma),...,u_n(Sigma)) : Sigma in the Sp(2n,R)-orbit with spectrum nu} in R_{>0}^n,
> where u_j(Sigma) = sqrt(det Sigma_jj). In particular, we need to explore
> (a) is min_j u_j >= nu_n on the whole orbit (so that no DOF can be squeezed below the
> smallest symplectic eigenvalue)?
> (b) in the equipartitioned case nu_j == nu, is u_j >= nu for every j (the per-DOF form of the
> conjecture in [CarcassiAidalaBook])?
> And (c) describe U(nu) by majorization-type inequalities ...

The proof below re-derives (a) and (b) (yes to both, sharp) from the uncertainty relation; it does not address (c).

## Conventions (the paper's)

z = (q^1,p_1,...,q^n,p_n); Sigma > 0 is 2n x 2n, split into 2x2 blocks Sigma_jk; Sigma_jj is the
within-DOF block of DOF j; Omega = direct sum of J = [[0,1],[-1,0]]; Sp(2n,R) = {S : S Omega S^T = Omega}.
Williamson (the paper's Theorem): for Sigma > 0 there are S in Sp(2n,R) and nu_1 >= ... >= nu_n > 0
with S Sigma S^T = D := diag(nu_1,nu_1,...,nu_n,nu_n). u_j = sqrt(det Sigma_jj).
Calibration: for n = 1, det Sigma = nu^2 (the paper's remark that U(nu) = {nu}).

## Theorem

For every Sigma > 0 with symplectic eigenvalues nu_1 >= ... >= nu_n > 0 and every j,
det Sigma_jj >= nu_n^2, i.e. u_j >= nu_n. Hence min_j u_j >= nu_n (a), and if all nu_j = nu
then u_j >= nu for every j (b). The bound is attained: min_j u_j = nu_n on the block-diagonal
Sigma = D (u_j = nu_j there), and for equipartition u_j = nu for every j.

## Proof

Let T = S^{-1}. Since S Omega S^T = Omega, we get T Omega T^T = Omega (conjugate by T on the left
and T^T on the right), and T is real, so T^* = T^T. Then Sigma = T D T^T.

Step 1 (Hermitian PSD certificate). Put m = nu_n. The matrix H := D + i m Omega is Hermitian
(Omega real antisymmetric, so i Omega is Hermitian) and block diagonal with 2x2 blocks
[[nu_j, i m],[-i m, nu_j]]. Each block has trace 2 nu_j > 0 and determinant nu_j^2 - m^2 >= 0
(because nu_j >= nu_n = m), so is PSD. Hence H >= 0.

Step 2 (transport). For any complex vector v, v^* T H T^T v = (T^T v)^* H (T^T v) >= 0, so
T H T^T >= 0. But T H T^T = T D T^T + i m T Omega T^T = Sigma + i m Omega. Hence
Sigma + i m Omega >= 0 (the uncertainty relation with the smallest symplectic eigenvalue).

Step 3 (compress). A principal submatrix of a PSD matrix is PSD. Take rows and columns
(q^j, p_j). Writing a = Sigma_{q^j q^j}, b = Sigma_{q^j p_j}, c = Sigma_{p_j p_j}, the compression is
[[a, b + i m],[b - i m, c]] >= 0, so its determinant is >= 0: a c - (b^2 + m^2) >= 0.
Thus det Sigma_jj = a c - b^2 >= m^2 = nu_n^2, and u_j >= nu_n. QED

Sharpness: Sigma = D is in the orbit with spectrum nu (S = I), Sigma_jj = nu_j I_2, so u_j = nu_j and
min_j u_j = nu_n. In the equipartitioned case u_j = nu for all j, so the per-DOF bound u_j >= nu
cannot be improved and is attained by every orbit point that is block diagonal.

Remark (answering the paper's cue (ii)): the compression argument shows that every 2x2 symplectic
compression (the (q^j,p_j) block) has symplectic eigenvalue sqrt(det Sigma_jj) >= nu_n, which is the
interlacing-type statement the authors say would imply (a). It is the n=1 case of the standard
compression property of Williamson's theory (Bhatia-Jain 2015 treat symplectic eigenvalue
inequalities); the proof here is self-contained.

## Prior work credited

The uncertainty relation Sigma + i nu_n Omega >= 0 for a covariance matrix with smallest symplectic
eigenvalue nu_n is the standard Robertson-Schrodinger/Simon-Mukunda-Dutta form (Simon, Mukunda, Dutta
1994; Williamson 1936). Parts (a) and (b) follow from the Bhatia-Jain interlacing theorem (J. Math. Phys. 56, 112201, 2015;
arXiv:1803.04647), see Finding; the authors list them as open and name their truth as a consequence of an
interlacing-type bound (cue (ii)), which is that theorem.
Another statement of the same paper (Conjecture 3.22(ii)) was refuted publicly in
the-omega-institute/trureturing#13139; that is a different statement and is not claimed here.
Part (c) of Problem 3.17 is not addressed.

## What was machine-checked

verify_perdof.py (Python standard library, exact Fraction arithmetic) checks on 20591 exact
instances (random symplectic matrices in Sp(2n,Q), n = 1..4, including equipartitioned spectra): the
symplectic identities used, det Sigma = prod nu_j^2, the block PSD data, the conclusion
det Sigma_jj >= nu_n^2 (minimum slack observed 0, as sharpness predicts), sharpness, and the n = 1
calibration. These are instance checks of the finite claims; the proof above covers all Sigma and
was not formalized in Lean (the Lean environment was not ready).
