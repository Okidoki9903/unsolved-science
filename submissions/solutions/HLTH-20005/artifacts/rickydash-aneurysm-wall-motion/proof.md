# What two surface observations determine

## Normal motion and its exact error floor

Let the wall’s reference unit normal at a material location be $n$, and let its true finite displacement be $u$. An estimator constrained to return a vector $an$ has squared error

$$
\lVert u-an\rVert^2=\lVert u-(u\cdot n)n\rVert^2+(a-u\cdot n)^2 .
$$

The minimum occurs at $a=u\cdot n$. Its value is the squared tangential component. The equality holds pointwise and survives integration over the reference surface. The simulation estimates the right-hand side using the actual reference geometry and material correspondence. Estimators that track image texture or enforce a physical model can also predict tangential movement.

## Identical outlines and area change can hide arbitrarily large stretch

Suppose a material map $F:S_0\to S_1$ is a differentiable orientation-preserving bijection between two smooth wall patches, with nonsingular derivative. The observed data are the two surface images, finitely many matched landmarks, boundary positions, and even the pointwise local area ratio of $F$. Assume there is an open patch away from those landmarks and boundaries. These observations impose no finite universal upper bound on the largest principal stretch in that patch.

First work in a flat disk. Write a twist in polar coordinates as

$$
\psi(r,\theta)=(r,\theta+\alpha(r)).
$$

Choose the angle to vanish near the perimeter and to be constant or zero near the center. The inverse subtracts the angle. The area form $r\,dr\,d\theta$ is preserved. In moving orthonormal radial and tangential frames, the derivative is

$$
D\psi=\begin{pmatrix}1&0\\k&1\end{pmatrix},\qquad k=r\alpha'(r).
$$

Its two principal stretches are reciprocals. The greater one is $(\sqrt{4+k^2}+|k|)/2$, obtained from the squared singular-value equation $z^2-(2+k^2)z+1=0$. Multiplying any smooth annular angle with nonzero derivative by an arbitrary constant gives arbitrarily large stretch while preserving area and fixing the perimeter. The displacement of every point stays below the disk diameter.

On a smooth target surface, use a local area coordinate chart. Starting with coordinates $(u,v)$ whose area element is $j(u,v)\,du\,dv$ with $j>0$, the coordinates $(u,\int_{v_0}^v j(u,s)\,ds)$ have ordinary Euclidean area element. Apply the compactly supported twist in a disk inside this chart, and extend by the identity. The chart and its inverse have bounded nonsingular derivatives on the chosen compact patch, so unbounded stretch in the coordinates remains unbounded in the surface metric.

Replace $F$ with $\psi\circ F$. Its image and recorded landmarks are identical, and the chain rule preserves its area ratio *at each original material point*, because the target twist has unit area ratio everywhere. The largest singular value of the composition can grow arbitrarily large, since the smallest singular value of $DF$ is bounded below on the compact patch. Choosing a smaller patch makes the displacements that distinguish the two maps uniformly small. Additional constitutive equations, tracked texture, motion regularity bounds or densely tracked material markers can restrict the admissible maps.

## A finite example at millimetre scale

On a flat disk of radius $R=5$ mm, set $\alpha(r)=a(1-r^2/R^2)^3$ with $a=1/4$ radian and use zero angle outside. This profile and its first two derivatives agree at the outer boundary. It is smooth at the origin in Cartesian coordinates. Writing $t=r^2/R^2$, the shear magnitude is $6a t(1-t)^2$, maximal at $t=1/3$. Its maximum is $2/9$, so the maximum principal stretch is $(1+\sqrt{82})/9=1.117265\ldots$.

Each point moves by $2r|\sin(\alpha/2)|\le r|\alpha|$. Maximizing $r|\alpha|$ at $t=1/7$ gives an upper bound of $aR(6/7)^3/\sqrt7<0.297524$ mm. The pointwise area ratio is one, and the 11.73% local extension occurs with the same disk outline. This explicit geometric construction is independent of the aneurysm simulation.

The Lean file checks area preservation for all planar shear vectors, unbounded unit-vector stretch, the singular-value polynomial, and the exact least-squares error floor. The disk construction, extension to a smooth surface, and finite-element benchmark are separate written and numerical arguments. [Formal algebra](SurfaceMotion.lean)
