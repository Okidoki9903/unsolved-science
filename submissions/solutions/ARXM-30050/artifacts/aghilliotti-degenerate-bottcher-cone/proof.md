# A negative answer to Abate’s Open Problem 7

Marco Abate asks whether a superattracting germ \(f\) with a degenerate lowest nonzero homogeneous term \(H\) is holomorphically locally conjugate to \(H\) whenever the postcritical set of \(f\) is an analytic cone. His definition of degeneracy is that \(H(v)=0\) for some nonzero \(v\). The question appears in §3.2, OP7, p. 272 (PDF p. 14) of [*Open problems in local discrete holomorphic dynamics*](https://people.dm.unipi.it/abate/articoli/artric/files/10.1007_s13324-011-0017-y.pdf#page=14), and on p. 13 of [arXiv:1107.4876v1](https://arxiv.org/pdf/1107.4876v1#page=13).

## Counterexample

On \(\mathbb C^2\) take
\[
F(z,w)=(z^2,w^3),\qquad H(z,w)=(z^2,0).
\]
The derivative of \(F\) at the origin vanishes, so its germ is superattracting. The first nonzero homogeneous term is the quadratic \(H\), which sends the entire \(w\)-axis to zero. The map \(F\) itself is finite and dominant, since its coordinate polynomials are independent powers.

The Jacobian of \(F\) is \(\operatorname{diag}(2z,3w^2)\). Thus the critical locus is \(C=\{(z,w):zw=0\}\). Both axes are preserved by \(F\), and \(F(C)=C\) since each complex number has square and cube roots. Accordingly \(\bigcup_{k\geq 0}F^k(C)=C\), as in Definition 12 of the source. The set \(C\) is already an analytic cone in the given coordinates.

Suppose a conjugacy germ \(u\) fixing zero satisfies \(u\circ H=F\circ u\). For every sufficiently small \(w\), one has
\[
F(u(0,w))=u(H(0,w))=u(0)=0.
\]
But \(F^{-1}(0)=\{0\}\), so \(u(0,w)=0\), contradicting local injectivity for any sufficiently small nonzero \(w\). A local topological conjugacy would also have to preserve the distinction between the isolated zero fiber of \(F\) and the positive-dimensional zero fiber of \(H\). In particular, there is no local holomorphic conjugacy. This answers OP7 in the negative.

## Relation to earlier results

Abate’s Theorem 11, credited to Buff, Epstein and Koch, assumes the lowest homogeneous term has isolated zero fiber. Their more general adapted theorem allows a direct-sum decomposition with different degrees in the summands. For the present example its quasihomogeneous model retains both coordinate powers, so that model is \(F\) itself. OP7 asks about the single lowest ordinary homogeneous term \(H\). See Definition 1 and Theorem 1 of [Buff, Epstein and Koch, *Böttcher coordinates*](https://arxiv.org/abs/1104.2981).

Abate and Raissy’s Proposition 1.2(iii) supplies a second-order formal normal form for a quadratic term linearly equivalent to \(H\) and allows two higher-order series. That scope permits the cubic tail of the example. The cone and the local zero-fiber obstruction here give the answer to the analytic conjugacy question. See [*Formal Poincaré–Dulac renormalization for holomorphic germs*](https://doi.org/10.3934/dcds.2013.33.1773).

Abate’s preceding Hubbard–Papadopol example \((z^2+w^3,w^2)\) has a nondegenerate quadratic part \((z^2,w^2)\). Its critical value set contains a cusp and is distinct from the two invariant axes in the present counterexample. See §3.2 of the [published problem source](https://people.dm.unipi.it/abate/articoli/artric/files/10.1007_s13324-011-0017-y.pdf#page=14).

## Verification

`AbateCone.lean` proves `AbateCone.abate_op7` over the actual normed complex space \(\mathbb C\times\mathbb C\). It verifies analyticity, the vanishing derivative, the lowest-term decomposition with degrees two and three, degeneracy of the quadratic term, equality of the full forward critical union to the homogeneous zero set, and the incompatibility of local injectivity with the germ conjugacy equation. The theorem uses the source’s union starting at \(k=0\); the observation about square and cube roots above also gives the same cone for the union starting at \(k=1\).
