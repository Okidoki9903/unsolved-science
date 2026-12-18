# A missing tangent-bundle resolvent in a glued Euclidean CAT(0) space

Question 1 of Chaipunya's *On an open question about the equivalence of monotone maximality and surjectivity condition in CAT(0) spaces* remains open in the paper for Approach C. We construct a compact CAT(0) space and a three-point monotone tangent graph such that **every maximal monotone extension has empty resolvent at the origin for \(\lambda=1\)**. We use the tangent vectors and Alexandrov-angle inner products of (1.3). [Chaipunya, arXiv:2610.25080v1, Question 1 and (1.3)](https://arxiv.org/pdf/2610.25080v1).

## Space and three tangent vectors

Use the unit vectors
\[
e_1=(1,0),\qquad e_2=(-1/2,\sqrt3/2),\qquad e_3=(-1/2,-\sqrt3/2)
\]
in a Euclidean plane \(P\) with origin \(o\). For each \(i\), attach a separate Euclidean quadrant \(Q_i=\{(u,v):u,v\ge0\}\) by identifying \((u,0)\) with \(u e_i\). Equip the union \(X\) with the gluing length metric. Each attaching ray is complete and convex. The Reshetnyak gluing theorem, applied three times, gives a complete CAT(0) space. The plane and each quadrant remain isometrically and convexly embedded. The same is true of \(P\cup Q_j\) in \(X\) by taking \(Q_j\) as the first attachment. [Bridson–Haefliger, *Metric Spaces of Non-Positive Curvature*, II.11.1](https://doi.org/10.1007/978-3-662-12494-9).

Set \(y_i=e_i\in P\). At \(y_i=(1,0)\) in \(Q_i\), let \(v_i\) be the unit tangent vector with Euclidean coordinates
\[
v_i=(-a,b),\qquad a=1/2,\quad b=\sqrt3/2.
\]
A short segment in that direction lies in \(Q_i\), so it defines a tangent vector of \(X\). The local geometry at \(y_i\) consists of three Euclidean half-planes sharing their boundary line, the two sides of \(P\) and the attached quadrant near \(y_i\). No other attachment meets a sufficiently small ball about \(y_i\). The tangent inner product between \(v_i\) and a vector in \(P\) with radial coordinate \(\xi\) along \(e_i\) and transverse coordinate \(\eta\) in either half-plane is
\[
-a\xi-b|\eta|.
\]
Indeed, unfold the two half-planes in opposite sides of a Euclidean line, so that the transverse coordinates of the two vectors have opposite signs. The unfolding preserves distances between close points in these two half-planes: their straight segment crosses the local attaching line, and the triangle inequality for the unfolded segment supplies the matching lower bound. This identifies their Alexandrov angle and hence the tangent product. Radial vectors along the line are covered by \(\eta=0\).

For \(i\ne j\), the planar vector \(y_j-y_i\) has \(\xi=-3/2\) and \(|\eta|=\sqrt3/2\). Therefore
\(\langle v_i,\log_{y_i}y_j\rangle=3a/2-b\sqrt3/2=0\).
Both terms in (1.3) vanish, and \(G=\{(y_i,v_i):1\le i\le3\}\) is monotone.

## No point can supply a resolvent at the origin

Fix the target \(o\) and \(\lambda=1\). A resolvent point \(z\) would require \((z,\log_z o)\) in the enlarged graph, and thus for every \(i\)
\[
F_i(z):=\langle\log_z o,\log_z y_i\rangle+
\langle v_i,\log_{y_i}z\rangle\le0.
\tag{1}
\]
We show that for every \(z\), at least one \(F_i(z)>0\).

First consider \(z\in P\). Write \(r=\|z\|\), \(p_i=z\cdot e_i\), and let \(m_i\) be the magnitude of its transverse coordinate along the line perpendicular to \(e_i\). Convexity of \(P\) makes the first product Euclidean even when \(z\) lies on a seam, since the two geodesics from \(z\) lie in \(P\). The local product formula at \(y_i\) gives
\[
F_i(z)=r^2+a-(1+a)p_i-bm_i.
\tag{2}
\]
For some \(i\), \(p_i\le-r/2\). To see this, use \(\sum_i p_i=0\) and \(\sum_i p_i^2=3r^2/2\), which follow from the three displayed coordinates. If all \(p_i>-r/2\), the three numbers \(p_i+r/2\) are positive and the sum of their squares equals the square of their sum, impossible. For this index, \(m_i^2=r^2-p_i^2\le3r^2/4\), so \(m_i\le br\). Consequently \((1+a)p_i+bm_i\le0\), and \(F_i(z)\ge r^2+a>0\). This also applies to \(z=o\).

Now suppose \(z=(u,v)\in Q_j\) with \(v>0\), and choose any \(i\ne j\). Use coordinates in \(P\) with first axis \(e_j\), oriented so \(y_i=(-1/2,b)\). Unfold \(Q_j\) to its opposite side, taking \(z'=(u,-v)\). The geodesic from \(y_i\) to \(z\) must cross the attaching ray \(\{(t,0):t\ge0\}\) in \(P\cup Q_j\), so its length is the minimum of
\[
|y_i-(t,0)|+|(t,0)-z'|,\qquad t\ge0.
\]
The expression is strictly convex in \(t\) because \(b>0\) and \(v>0\). Its unconstrained minimum is the straight-line crossing of the horizontal axis, at
\[
t=\frac{bu-v/2}{b+v}.
\]
If \(t\ge0\), the geodesic is straight in the unfolding. Use (2) with \(r^2=u^2+v^2\), \(p_i=z'\cdot y_i=-u/2-bv\), and \(m_i=|bu-v/2|=bu-v/2\). This gives the exact value
\[
F_i(z)=u^2+v^2+\tfrac12+2bv>0.
\]
Formula (2) uses the Euclidean angle at \(z\) within the unfolded quadrant and the local angle at \(y_i\) computed above. The angle computation at a point on the outer boundary \(u=0\) is also Euclidean for these geodesic germs, since their initial segments lie in the convex quadrant.

If the straight-line crossing has \(t<0\), convexity gives the constrained minimum at \(t=0\). The geodesic then passes through \(o\). At \(z\) the vectors \(\log_z o\) and \(\log_z y_i\) point along the same germ and have lengths \(r\) and \(r+1\). At \(y_i\), the vector \(\log_{y_i}z\) is radial inward with length \(r+1\). Thus \(F_i(z)=r(r+1)+a(r+1)>0\). This exhausts \(X\), proving the incompatibility at every candidate point.

For a compact example, restrict the space to the closed unit ball \(B\) about \(o\). This ball is convex by CAT(0), so it keeps the same geodesics and local angles between its geodesic germs. It is compact, being the union of the closed planar unit disk and three closed quarter-disks. Each \(v_i\) is still a tangent vector on \(B\). A point at time \(t\) on its realizing segment has squared distance \((1-t/2)^2+(bt)^2=1-t+t^2\le1\) for \(0\le t\le1\). Inequality (1) thus fails for some \(i\) at every point of \(B\) as well.

Finally, the set of monotone graphs containing \(G\) is ordered by inclusion. The union of an inclusion chain is monotone, since any two elements in the union belong together to one graph in that chain. Zorn's lemma therefore gives a maximal monotone graph containing \(G\). It remains maximal among all monotone graphs, and (1) prevents any of its pairs from supplying a resolvent point at \(o\). This answers Question 1 negatively for Approach C. The construction uses no full-domain hypothesis, in accordance with the question.

## Verification and prior work

The algebraic certificate checks the equality between each pair of anchors, the radial coordinate bound for every main-plane point, the exact unfolded formula for each attached quadrant, and strict violation in both possible geodesic cases. It also verifies the unit-ball inequality and the maximal-extension argument. The geometric identification with the gluing metric and the tangent-angle inner products is proved above. The source's dual-space examples use a different monotonicity relation, and its affirmative tangent-bundle result concerns a tripod. The ambient space here has Euclidean pages and non-Hilbert tangent cones at the seams. [Chaipunya, §3 and §4](https://arxiv.org/pdf/2610.25080v1).
