# Which slices determine the directional index?

Problem 12 of Bandura and Skaskiv concerns the exact index of an entire function in a fixed nonzero direction \(b\in\mathbb C^n\). A set \(A\subseteq\mathbb C^n\) determines that index for **every** entire function \(F\) and every positive continuous weight \(L\) if and only if
\[
\overline{A+\mathbb C b}=\mathbb C^n.
\tag{1}
\]
This is density after projecting along \(b\) onto any transverse hyperplane, including when \(A\) itself lies in no transverse hyperplane. When a finite index exists, the maximum of the tested slice indices equals the global index as printed. For indices in \(\mathbb N\cup\{\infty\}\), the general statement uses a supremum, since unbounded finite slice indices need not attain a maximum. The same criterion determines boundedness from uniformly bounded slice indices, and necessity holds even if \(L\) is restricted to the source's class \(Q_b^n\). [Problem 12, p. 107](https://matstud.org.ua/texts/2015/43_1/103-109.pdf#page=5)

## Sufficiency

For each nonnegative integer \(m\), put
\[
 u_m(z)=\frac{|\partial_b^m F(z)|}{m!L(z)^m}.
\]
Analyticity of \(F\) and positive continuity of \(L\) make \(u_m\) continuous. The statement that all slices based at \(a\in A\) have index at most \(N\) says that
\[
u_m(z)\le\max_{0\le k\le N}u_k(z)
\qquad(m\ge0,\ z\in A+\mathbb C b).
\]
The ordinary derivative of the slice \(t\mapsto F(a+tb)\) agrees with the directional derivative at \(a+tb\), and the equality iterates to every order. Each indicated inequality is closed in \(z\), so (1) extends it to every \(z\). Conversely, a global bound \(N\) bounds every slice. The admissible bounds \(N\) therefore coincide, giving the exact index statement. In the finite case and with nonempty \(A\), any finite supremum of integer slice indices is attained.

Sufficiency also follows by reanchoring the tested lines on a transverse hyperplane and applying Bandura and Skaskiv's 2008 Lemmas 2–3, recalled in the source's Proposition 2. Related later results give sufficient transverse dense sets for the unit ball and a failure at a specific tangential hyperplane. [2008, Lemmas 2–3](https://matstud.org.ua/texts/2008/30_2/177-182.pdf) · [Unit-ball extension](https://bmj.chnu.edu.ua/media/xxujyknv/13-20-bandura-skaskiv.pdf)

For fixed \(F,L\), let \(E_N\) consist of points where the displayed inequality fails for at least one \(m\). These are open, decrease with \(N\), and may be empty. The exact index is preserved precisely when \(A+\mathbb C b\) meets every nonempty \(E_N\). In particular, with a fixed positive finite global index \(J\), it is enough to meet \(E_{J-1}\). The density criterion (1) selects the sets that work uniformly for the class in Problem 12.

## Necessity

Choose a complex linear functional \(\ell\) with \(\ell(b)=1\) and write \(\pi(z)=z-\ell(z)b\). Then \(\pi(z+tb)=\pi(z)\). If (1) fails, there is \(z_0\) and \(r>0\) such that the ball of radius \(r\) about \(z_0\) misses \(A+\mathbb C b\). For every \(a\in A\), the point \(a+(\ell(z_0)-\ell(a))b\) is in the saturation and differs from \(z_0\) by \(\pi(a)-\pi(z_0)\). Thus \(\|\pi(a)-\pi(z_0)\|\ge r\).

Define
\[
 h(z)=1-\min\left\{1,\frac{\|\pi(z)-\pi(z_0)\|}{r}\right\},\qquad
 F(z)=e^{\ell(z)},\qquad L(z)=1-\frac{h(z)}3.
\]
The function \(h\) is continuous, lies in \([0,1]\), vanishes on the tested lines, and equals one at \(z_0\). The weight \(L\) is positive and constant along every direction line. In particular its relative variation along those lines is one, so \(L\in Q_b^n\). Since every directional derivative of \(F\) equals \(F\), the sequence \((u_m(z))\), after an overall positive factor, is \(1/(m!L(z)^m)\). With \(L(z)=1\), its maximum is attained at order zero. At \(z_0\), the value at order one is \(3/2\), exceeding the value one at order zero. For every \(z\), the ratio of order \(m+1\) to order \(m\) is \(1/((m+1)L(z))\), at most \(3/4\) for \(m\ge1\). The global index is therefore exactly one, while all sampled indices are zero.

For the boundedness-only version, use the same \(F,h\) with \(L_*(z)=(1+h(z)|\ell(z)|)^{-1/2}\). It equals one on the tested lines and tends to zero along \(z_0+tb\) as \(|t|\to\infty\). For each \(N\), choosing \(L_*(z)<1/(N+1)\) makes the normalized terms strictly increasing through order \(N+1\), so no global finite bound exists. This weight also lies in \(Q_b^n\). For a direction shift \(|t|\le\eta/L_*(z)\), put \(D=1/L_*(z)\) and \(D'=1/L_*(z+tb)\). Then \(D,D'\ge1\) and
\[
 |D'^2-D^2|\le h(z)|t|\le\eta D,
 \qquad |D'-D|\le\eta.
\]
It follows that \(D'/D\) and its reciprocal both lie between \((1+\eta)^{-1}\) and \(1+\eta\), the required direction-wise variation bounds.

## Reproduction

`DirectionalIndex.lean` uses actual iterated directional Fréchet derivatives. `slice_derivative` proves the link to the ordinary iterated derivative of a tested slice. `problem_twelve` characterizes the universal equality of finite index bounds, and `missing_region_has_index_gap` proves that outside the dense case all tested indices can be zero while the global index is one, with a weight constant along direction lines. The written argument also gives the boundedness-only variant. Run `python tools/lean_check.py --require-compile path/to/DirectionalIndex.lean` in the contribution repository.
