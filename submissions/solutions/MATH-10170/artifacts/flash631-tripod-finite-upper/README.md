# Three finite upper bounds for tripod packings

At most **210**, **408**, and **488** pairwise disjoint tripods can have their centers in cubes of side **22**, **31**, and **34**, respectively. Each tripod consists of three positive coordinate arms of length $n$, including the center on each arm. Only the integer centers are restricted to $[0,n)^3$. These estimates leave the exact maxima open.

Hamaker and Stein studied the three-dimensional tripod under the name *Stein corner*. The argument here uses the cube formulation of Östergård and Pöllänen, in which the positions of the centers specify the packing. [Hamaker and Stein](https://doi.org/10.1109/TIT.1984.1056868) · [Östergård and Pöllänen, Section 2](https://doi.org/10.1007/s00454-018-0012-2)

## Count two kinds of common neighbors

Project a center $(x,y,z)$ to the filled cell $(x,y)$ of color $z$. Two centers sharing a coordinate must increase together or decrease together in the other two coordinates. Otherwise the tripods meet at the coordinatewise maximum of the centers. In particular, the row and column of a filled cell share exactly its own color. The same property holds after permuting the coordinates. This induced-matching interpretation is due to prior work. [Aronov and coauthors, Section 4.3](https://doi.org/10.37236/7224)

Write $r_x$ for the number of centers in row $x$. Fix distinct rows $x,u$. Let $c$ be their number of shared columns and $d$ their number of shared colors. Among the centers in row $x$, the $c$ centers using shared columns and the $d$ using shared colors are disjoint. A center of color $z$ in a shared column $j$ cannot also use a shared color, since row $u$ and column $j$ would then share $z$ as well as their own entry there. Thus $c+d\le r_x$.

For a common column $j$, let $b_j$ be its number of entries. The union of the colors of the two rows has size $r_x+r_u-d$. Column $j$ contains only two colors from this union, its own entries in the two rows. Consequently $r_x+r_u+b_j-(n+2)\le d$. Let $F$ be the sum of $b_j-(n+2)$ over the common columns. Then

$$c(r_x+r_u)+F\le cd.$$

Interchanging columns and colors gives $d(r_x+r_u)+G\le cd$ for the analogous sum $G$. Also, $4cd\le(c+d)^2\le(c+d)r_x$. Adding twice the two inequalities and applying this last bound yields

$$
(c+d)(r_x+2r_u)+2(F+G)\le0.
$$

Sum over ordered pairs of distinct rows. For each filled cell $(x,j)$, there are $b_j-1$ choices for the second row $u$. Swapping the two rows in the sum makes the terms containing $r_x$ and $r_u$ equal. Therefore the column contribution of a center with row degree $a$ and column degree $b$ is

$$A(a,b)=(3a+2(b-n-2))(b-1).$$

The color contribution has the same form. Repeat with each coordinate as the row coordinate. Each center with degrees $x,y,z$ now contributes six terms, one $A(i,j)$ for each ordered pair of distinct coordinate positions. The sum over all centers of these six terms is at most zero.

## Reduce to integer inequalities

For a center with degrees $x,y,z$, put $S=x+y+z$ and $Q=x^2+y^2+z^2$. Expanding its six terms gives

$$3S^2+Q-(4n+18)S+12(n+2).$$

For any integers $t,w$, the product $(w-t)(w-t-1)$ is nonnegative. Thus $w^2\ge (2t+1)w-t(t+1)$. Apply this bound to $S^2$ at $u$, and to each square in $Q$ at $v$. If $D$ denotes the sum of $S$ over all $m$ centers, the result is $LD\le Rm$, where

$$L=3(2u+1)+(2v+1)-(4n+18),\qquad R=3u(u+1)+3v(v+1)-12(n+2).$$

Every coordinate value of degree $j$ occurs in exactly $j$ centers, so $D$ is also the sum of the degree squares over all three coordinate classes. Applying the same integer inequality to those squares at $a$ gives $D\ge 3((2a+1)m-na(a+1))$. For each row below $L>0$, so substituting this bound gives the stated integer certificate.

| $n$ | $(a,u,v)$ | Necessary inequality | Upper bound on $m$ |
|---:|---:|---:|---:|
| 22 | $(9,28,9)$ | $2370m\le498960$ | 210 |
| 31 | $(13,39,13)$ | $5052m\le2064972$ | 408 |
| 34 | $(14,43,14)$ | $5958m\le2913120$ | 488 |

Östergård and Pöllänen determined the exact maxima at orders 10 and 11. Their Table 1 gives a construction of size 110 for order 22 and constructive bounds through order 26. Tiskin proved that $f(n)/n^2$ tends to zero. The three certificates above give explicit upper bounds at the specified orders. [Östergård and Pöllänen, Table 1](https://doi.org/10.1007/s00454-018-0012-2) · [Tiskin, *Packing tripods: Narrowing the density gap*](https://wrap.warwick.ac.uk/id/eprint/31862/)

## Verify

`TripodUpper.lean` imports only `Std`. Its theorems `TripodUpper.improved22`, `TripodUpper.improved31`, and `TripodUpper.improved34` start from the occupied cells of the finite arms. From the repository root, run the pinned checker.

```sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10170/artifacts/flash631-tripod-finite-upper/TripodUpper.lean
```
