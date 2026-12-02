# Bilateral Gabor frame orbits

**ARXM-30117.** Christensen and Hasannasab, *An open problem concerning operator representations of frames*, §3, Problem 1, ask if the vectors of an overcomplete Gabor frame for $L^2(\mathbb R)$ can be ordered to make an orbit of a bounded operator. We answer **no** for the bilateral index set $\mathbb Z$, including the case of rational lattice density. Their later *Frames, operator representations, and open problems*, Problem 3, isolates exactly the bilateral case. [Original Problem 1, PDF p. 6](https://arxiv.org/pdf/1705.00480v1#page=6) · [Later Problem 3, PDF p. 11](https://backend.orbit.dtu.dk/ws/portalfiles/portal/197987573/Frame_representations.pdf#page=11)

The theorem assumes only the consecutive relations $T f_{e(k)}=f_{e(k+1)}$ for all $k\in\mathbb Z$. A representation $f_{e(k)}=T^k f_{e(0)}$ by a bounded invertible operator would satisfy these relations. The corresponding one-sided obstruction is due to Christensen, Hasannasab and Philipp. Corso proves the bilateral obstruction for irrational $ab$ and in the case of infinitely many orthogonal components. His conclusion leaves the general rational case open. The proof below is uniform in $a,b$. [Christensen–Hasannasab–Philipp](https://arxiv.org/abs/1804.03438) · [Corso, Theorems 4–5 and conclusion](https://arxiv.org/abs/2004.02152)

## Translation-invariant Gram matrices

Let $e:\mathbb Z\to\mathbb Z^2$ be a bijection. Suppose a weight $W:\mathbb Z^2\to[0,\infty)$ has finite positive superlevel sets and satisfies
$$
W(e(k+1)-e(l+1))=W(e(k)-e(l))\qquad(k,l\in\mathbb Z).
$$
We show $W(d)=0$ for every $d\ne0$.

By iterating the identity both forward and backward, the weight of the pair in labels $k,l$ is $W(e(k-l)-e(0))$. For a threshold $\delta>0$, the label differences of pairs of weight at least $\delta$ therefore lie in a finite set. Choose a nonnegative integer $M$ bounding the absolute values of these differences.

If the positive-weight displacements contain independent vectors $a,b$, use $\delta=\min(W(a),W(b))$. For each $0\le i,j\le N$, the displacement $ia+jb$ is reachable from $0$ in at most $2N$ steps of weights at least $\delta$. Its label lies within $2NM$ of the label of $0$. The $(N+1)^2$ displacements are distinct, whereas the label interval contains only $4NM+1$ integers. Taking $N=4M+1$ is impossible.

If some nonzero $a$ has positive weight, all positive-weight displacements are consequently parallel to $a$. Put $d=e^{-1}(a+e(0))$, so $d\ne0$. For each $k$,
$$
W(e(k+d)-e(k))=W(a)>0.
$$
It follows that $k\mapsto \det(a,e(k))$ is $d$-periodic and bounded. Surjectivity of $e$ makes its range unbounded: the multiples of either standard coordinate vector with nonzero determinant against $a$ already have unbounded determinants. This rules out the remaining nonzero displacements.

## From the frame to the lattice weights

Use a complex inner product conjugate-linear in its first entry. A frame $f_i$ has analysis operator $Ax=(\langle f_i,x\rangle)_i$. Its range $R$ is closed by the positive lower bound, and $\Phi=A:H\to R$ is a continuous linear isomorphism. With $P_R$ the orthogonal projection and $u_i$ the coordinate unit vector of $\ell^2(\mathbb Z^2)$, let $p_i=P_Ru_i$ as an element of $R$. Then
$$
\langle p_i,y\rangle=y_i,\qquad
\sum_i|\langle p_i,y\rangle|^2=\|y\|^2\qquad(y\in R).
$$
Also $p_i\ne0$ whenever $f_i\ne0$, by evaluating the first identity at $\Phi f_i$. These projected coordinate vectors are the canonical Parseval frame in the analysis range.

For a bounded operator $B$ such that $Bf_i=c_i f_{\pi(i)}$, with $\pi$ a permutation and $|c_i|=1$, set $V=\Phi B^*\Phi^{-1}$. Its coordinates satisfy $(Vy)_i=\overline{c_i}y_{\pi(i)}$. Thus $V$ is an isometry on $R$, and $V^*p_i=c_i p_{\pi(i)}$. If $B$ is unitary, $V$ is onto and this last identity preserves absolute Gram entries.

Write the rectangular Gabor vectors as $f_{m,n}=U(na,mb)g$, where
$$
U(t,\omega)g(x)=e^{2\pi i\omega x}g(x-t).
$$
Translation preserves Lebesgue measure, and the multiplier has modulus one. Each $U(t,\omega)$ is unitary, and composition satisfies
$$
U(t,\omega)U(t',\omega')=e^{-2\pi i\omega't}U(t+t',\omega+\omega').
$$
Applying this with a lattice parameter as the first pair proves covariance under each lattice translation. For positive $a,b$, the vectors also have distinct values at distinct lattice positions. If two equal vectors gave a nontrivial time–frequency shift of $g$ equal to a phase times $g$, a nonzero translation would make the integrable function $|g|^2$ periodic and force $g=0$. With zero translation and nonzero modulation, the eigenvalue equation would force the support of $g$ into a countable set, again giving $g=0$. Thus the bijection of lattice positions also covers an ordering of the set of vectors.

Covariance now gives $|\langle p_i,p_j\rangle|=W(i-j)$ where $W(w)=|\langle p_w,p_0\rangle|$, and all $\|p_i\|$ agree. The coordinate formula for $y=p_0$ gives finite positive superlevel sets for $W$.

If the consecutive orbit relations were true, apply the construction of $V$ to $B=T$, $c_i=1$ and the successor permutation in the ordering $e$. Then $V^*p_{e(k)}=p_{e(k+1)}$. An isometry has $VV^*$ equal to the orthogonal projection onto its range. The equality $\|V^*p_{e(k)}\|=\|p_{e(k)}\|$ forces $p_{e(k)}$ into this range, so $Vp_{e(k+1)}=p_{e(k)}$. Preservation of inner products by $V$ now yields the label-shift identity used above.

The weight result makes the $p_i$ pairwise orthogonal. Their Parseval formula and nonvanishing imply $\|p_i\|^4=\|p_i\|^2$ and hence $\|p_i\|=1$. Because the ambient coordinate vectors also have norm one, equality of norms under orthogonal projection forces every $u_i$ into $R$. Its closure is all of $\ell^2$, giving $R=\ell^2$. For a frame, surjectivity of the bounded-below analysis map is equivalent to being a Riesz basis, since its adjoint is then a bounded linear isomorphism sending the coordinate basis to $f_i$. This contradicts overcompleteness.

## Formal verification

The accompanying Lean file proves the lattice obstruction, the closed-analysis-range frame argument, and the time–frequency operator identities on complex $L^2(\mathbb R)$ with Lebesgue measure. Its final theorem is `christensen_hasannasab_bilateral`. It represents overcompleteness by non-surjectivity of the analysis operator, as justified above. The source's existing unilateral result is cited separately.
