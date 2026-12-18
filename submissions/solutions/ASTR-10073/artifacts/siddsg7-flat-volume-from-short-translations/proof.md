# What a complete list of short cosmic translations determines

For a flat three-torus, an exact census of translations shorter than a distance cutoff gives a sharp range for its total comoving volume. Three independent detected translations determine the lattice when the whole short-vector list is available. With fewer independent translations, every volume above a computable minimum is compatible with the list. The key information is the dimension spanned by the detected vectors and, in the two-dimensional case, the geometry of their planar lattice. [Planck matched-circle search](https://doi.org/10.1051/0004-6361/201525829) · [COMPACT analysis of orientable Euclidean topologies](https://arxiv.org/abs/2211.02603)

## Observations and volume bounds

Let `L` be the full-rank translation lattice of a compact flat spatial slice `R^3/L`. Suppose the measured input is the complete signed set `S={v in L : 0<|v|<D}`, for a known comoving length `D`. In an ideal matched-circle census with last-scattering radius `chi` and circles strictly larger than an angular radius `alpha_min`, the cutoff is `D=2 chi cos(alpha_min)`. Two equal-radius spheres centered at the observer and its translate intersect in a plane halfway between the centers. The circle direction and radius therefore determine the translation vector up to its paired sign. This is a geometric idealization of a catalogue of detections, with completeness assumed inside the cutoff. [Planck, §4](https://doi.org/10.1051/0004-6361/201525829)

Write `V=span_R S` and `L_0=span_Z S`. The covering radius `rho` of a planar lattice means the maximum, over the plane, of the distance to the nearest lattice point.

| Dimension of V | Compatible compact volume |
| --- | --- |
| 0 | Every volume at least `D^3/sqrt(2)` |
| 1 | Every volume at least `(d D/2) sqrt(3 D^2 - d^2)`, where `d` is the length of a primitive generator of `L_0` |
| 2 | Every volume at least `area(R^2/L_0) sqrt(D^2-rho^2)` |
| 3 | Exactly `vol(R^3/L_0)` |

Volumes in the table are attained at the lower endpoint because the catalogue uses a strict length cutoff. When unbounded flat quotients are also admitted, a rank smaller than three is compatible with `R^3/L_0` itself and its infinite volume. The input here is richer than an observable-horizon diameter. [Earlier observable-diameter audit](https://github.com/Okidoki9903/unsolved-science/pull/2685)

## The observed directions generate their lattice

Choose `r=dim(V)` independent vectors `b_i` from `S`. For any `z in L intersect V`, express it as `sum_i a_i b_i`. Independently round each real coefficient `a_i` to its neighboring integers with probabilities giving mean `a_i`. The resulting lattice vector differs from `z` by a zero-mean random residual whose expected squared length is at most `sum_i |b_i|^2/4 < D^2` when `1 <= r <= 3`. Cross terms vanish by independence, and each rounding variance is at most 1/4. Some residual therefore lies in `S` or equals zero. This writes `z` as an integer combination of observed vectors and proves `L intersect V = L_0`. In rank three it gives the entire lattice.

## Two observed directions

Extend the recovered planar lattice by a vector whose perpendicular height is `h>0` and whose parallel offset is `t`. Such an extension describes any compatible full-rank lattice, since the quotient by its saturated planar subgroup is infinite cyclic. The closest vector in the adjacent layer has squared norm `h^2 + dist(t,L_0)^2`. It lies outside the census, so `h^2 >= D^2-rho^2`. The same rounding argument on two short independent planar vectors gives `rho^2 < D^2/2`. Choose `t` at a point realizing the covering radius and take the smallest allowed `h=sqrt(D^2-rho^2)`. Vectors in layers two or more steps away already have perpendicular length at least `2h>D`. Both adjacent layers have minimum norm exactly `D`. The planar list stays fixed. Increasing `h` realizes each larger volume.

For example, a square with side `4D/5` gives `rho^2=8 D^2/25` and minimum squared volume `(4352/15625) D^6`. Its catalogue has only the four signed axis translations in that plane.

## One observed direction

Let `v` be the visible primitive generator, with length `d<D). Project the full lattice orthogonally to `v`, giving a planar lattice. Each projected vector has a longitudinal phase modulo `d`. Any nonzero projected vector with phase distance `d u` to zero, `0<=u<=1/2`, has squared length at least `D^2-d^2 u^2`. Its shortest lift would otherwise add a translation to the census.

Take a Gauss-reduced basis `x,y` of the projected lattice. After choosing signs and order it satisfies `|x|<=|y|` and `0<=2 x dot y<=|x|^2`. Hence the triangle with sides of lengths `|x|, |y|, |y-x|` is nonobtuse. Its doubled area is the planar lattice's area `A`. Let `u,v_1,w` be the three phase distances for those sides, divided by `d`. These are the distances of a triangle of points on a unit circle of circumference one, measured along the shorter arcs. They satisfy the triangle inequalities and `u^2+v_1^2+w^2<=1/2`. If the three points fit in a semicircle, the largest distance is the sum of the other two and is at most 1/2. Otherwise the three distances sum to one and each is at most 1/2, which gives the same square bound.

The squared side lengths `X,Y,Z` are bounded below by `D^2-d^2 u^2`, `D^2-d^2 v_1^2`, `D^2-d^2 w^2`, respectively. These three lower squared lengths form an acute triangle because they lie between `3D^2/4` and `D^2`. In the segment from those lower lengths squared to the actual triple, the nonobtuse inequalities hold by linearity. On that segment the expression

```text
4 A^2 = 2(XY+XZ+YZ) - (X^2+Y^2+Z^2)
```

is nondecreasing in each coordinate. Its value at the lower triple, upon expansion, is

```text
3 D^4 - 2 D^2 d^2 (u^2+v_1^2+w^2)
      + d^4 [2(u^2 v_1^2+u^2 w^2+v_1^2 w^2) - (u^4+v_1^4+w^4)].
```

The bracket is nonnegative by the triangle inequalities on the phase distances. This proves `4 A^2 >= 3 D^4 - D^2 d^2`.

For equality, take projected vectors `(D,0)` and `(D/2,h)` with `h=sqrt(3D^2-d^2)/2` and longitudinal phases 0 and `d/2`. Together with `v`, their lifts generate a three-dimensional lattice of volume `d D h`. For a projected vector with coefficient of the second basis vector zero, a nonzero horizontal multiple has length at least `D`. With that coefficient equal to ±1, the closest lifts have horizontal magnitude `D/2`, height `h`, and longitudinal magnitude `d/2`, giving length `D`. With coefficient of magnitude at least two, the height alone exceeds `D`. Thus this lattice has exactly the required one-dimensional short-vector list. Increasing `h` realizes every larger volume.

The same lower-bound proof applies with `d=D` to a shortest vector of a lattice whose shortest length is `D`, since it uses only the lower bound for vectors off that line. With no detections, rescale a shortest length greater than `D` down to `D` to obtain the lower bound `D^3/sqrt(2)`. The equality construction at `d=D` attains the usual three-dimensional lattice packing bound and scaling it gives all larger volumes. [Related matched-circle volume calculation for a screw-motion quotient](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ASTR-10074/artifacts/davegoldblatt-the-matched-circle-bound-gives-a-volume-infimum-of-0-6758/audit.md)

## Replay

Run `python3 check.py` and compare with `results.json`. Exact rational Gram matrices check the short-vector sets and their squared volumes at the asserted minima and under extensions. For a Gram matrix `G`, a vector of length below one has its i-th integer coefficient bounded in magnitude by `sqrt((G^-1)_ii)`, by Cauchy–Schwarz. This makes the example enumeration exhaustive. The replay also checks 9,216 rational phase cases used in the rank-one area inequality. The volume bounds concern translation-only quotients and a complete idealized census. The COMPACT paper describes the additional role of observer position for topologies with screw motions and the limits of actual circle searches.
