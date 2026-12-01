# An explicit isolation radius for one-vacancy triangular packings

Let \(m\ge 2\) be an integer and take all unit triangular-lattice sites in the closed equilateral triangle of side \(m\). Delete any one site, leaving positions \(p_i\). Suppose each point is moved to \(q_i\) in the same triangle and every pair of new positions is at distance at least one. Set \(\delta=\max_i\|q_i-p_i\|\). Then

\[
\delta=0\qquad\text{or}\qquad \delta\ge \frac{1}{12m^2(2m+3)}.
\]

The bound holds for an interior, edge, or corner vacancy. It excludes a neighborhood of each triangular-lattice candidate from the strict packings sought in the Erdős–Oler problem. The conjecture still requires excluding packings elsewhere in the configuration space. [Oler's finite packing formulation](https://doi.org/10.4153/cmb-1961-018-7) · [Graham and Lubachevsky on the one-vacancy candidates](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v2i1a1/pdf/)

## Balanced contact weights

Start with the unit triangular mesh and remove the faces incident to the deleted site. At an interior vacancy the cavity is a regular hexagon. At a noncorner edge vacancy it is the half-hexagon with four vertices on a semicircle. Triangulate each cavity by a fan from one of its remaining vertices. With a corner vacancy the remaining convex hull is the original triangle with one unit equilateral corner cut off, so keep the remaining mesh unchanged.

For each edge \(ij\) of the mesh use the weight \(w_{ij}=\tfrac12\sum\cot\theta\), summing over its opposite angles in incident triangles. A diagonal strictly inside a cavity has supplementary opposite angles, so its weight vanishes. The diameter on the wall of a half-hexagon also has weight zero. Every other edge has length one. For every such edge each opposite angle is \(60^\circ\) in an original triangle or \(30^\circ\) across a cavity side, so \(w_{ij}\ge 1/(2\sqrt3)\). This accounts for all unit contacts. Indeed, a unit edge incident to the cavity and surviving the deletion is one of the edges between consecutive neighbors of the vacancy.

The cotangent equilibrium at a mesh vertex is

\[
\sum_j w_{ij}(p_i-p_j)=\sum_{e\ni i,\ e\subset\partial\mathrm{hull}}\frac{|e|}{2}n_e,
\]

where \(n_e\) is the unit outward normal. To see this identity, let \(\phi_i\) be the piecewise affine hat function for vertex \(i\). On each face the contribution on the left is its area times \(\nabla\phi_i\). This follows by expanding the gradient using the two edge vectors from \(i\), or by taking its scalar products with the two vectors. Integration of the gradient over the hull reduces to the boundary integral of \(\phi_i n\), and the integral of \(\phi_i\) on an incident boundary segment is half its length. [Cotangent construction](https://doi.org/10.1080/10586458.1993.10504266)

For a corner vacancy, add \(\sqrt3/2\) to the weight of the unit cut edge. In coordinates with the removed corner at the origin its endpoints can be placed at \((1,0)\) and \((1/2,\sqrt3/2)\). At the first endpoint the cut edge contributes \((-\sqrt3/4,-1/4)\) on the right. The added edge weight contributes \((\sqrt3/4,-3/4)\) on the left, so the new right-hand contribution is \((0,-1)\). This is the outward unit normal of the original wall there. Reflection gives the other endpoint. Every retained wall incidence now has a positive normal coefficient \(r_{i,s}\ge 1/2\). Each such incidence has at least one hull side segment of length at least one on its original wall, with the cut-edge correction adding an outward normal coefficient at the two cut endpoints.

Write \(W=\sum_{ij}w_{ij}\), counting each unordered edge once with the correction included. Taking the scalar products of the uncorrected equilibrium with \(p_i\) and summing gives \(\sum_{ij}w_{ij}\|p_i-p_j\|^2=2\operatorname{area}(\mathrm{hull})\). On the right, each boundary contribution is the integral of \(p\cdot n\) on that edge. Because the nonunit edges carry zero weight, the left side is the uncorrected total weight. In the corner case the area decreases by \(\sqrt3/4\) and the added edge weight restores the corresponding \(\sqrt3/2\). Thus in every case

\[
W=\sqrt3 m^2/2.
\]

## Bounding the displacement

Set \(u_i=q_i-p_i\). For contacts put \(a_{ij}=(p_i-p_j)\cdot(u_i-u_j)\). On the original walls put \(b_{i,s}=-n_s\cdot u_i\). The distance condition gives \(a_{ij}\ge-2\delta^2\) by expanding the squared perturbed distance, and the container gives \(b_{i,s}\ge0\). The equilibrium just proved gives

\[
\sum_{ij}w_{ij}a_{ij}+\sum_{i,s}r_{i,s}b_{i,s}=0.
\]

Every positive term on the left is at most \(2W\delta^2\), the bound on the total magnitude of the negative contact terms. The weight and wall-coefficient bounds therefore give \(|a_{ij}|\le B\) and \(b_{i,s}\le B\), where \(B=6m^2\delta^2\).

At a retained corner the two wall projections bound its displacement norm by \(2B\). For two unit projection directions at angle \(60^\circ\) or \(120^\circ\), the smaller eigenvalue of the sum of the two projection matrices is \(1/2\), which gives the factor 2. Any retained boundary site is joined by an intact chain along its side to a retained corner. When an interior point of the side is deleted, the two remaining chains reach their respective corners, and when a corner is deleted the remaining chain reaches the other corner. Tangential displacement changes by at most \(B\) across each contact. Hence each boundary point has tangential component bounded by \((m+2)B\) and normal component bounded by \(B\), giving norm at most \((m+3)B\).

Each interior site has three coordinate lines in barycentric integer coordinates. At most one can pass through the vacancy, because agreeing on two of the three coordinates would give the same site. For each of the two intact lines, an endpoint on the boundary gives a projection bound at the interior site of at most \((m+3)B + mB=(2m+3)B\). The two-direction inequality gives \(\delta\le2(2m+3)B\), which implies the claimed isolation radius when \(\delta>0\).

## Exact replay

Run `python3 verify.py` to replay the certificate through side 28 for one representative of every vacancy orbit under the triangle's symmetry. The script uses rational cotangents scaled by \(2\sqrt3\), checks contact support and positivity, verifies each vector equilibrium with integer wall normals in oblique coordinates, and checks the boundary and intact-line anchors. Run `python3 verify.py --max-side 8 --all-orientations` to check the construction in all orientations through side 8. These finite checks supplement the argument for arbitrary \(m\).
