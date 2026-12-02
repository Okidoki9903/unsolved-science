# Exponentially many degree-six triangular cacti at every order

Let $n=4m+r\ge1$, with $0\le r\le3$. There are at least $2^{\max(0,\,\lfloor(m-1)/2\rfloor-1)}$ pairwise nonisomorphic $n$-triangle cacti with maximum degree at most six and at least $\lceil(n-1)/2\rceil$ cut vertices. When there are cut vertices they induce a path. The graphs have graceful labelings when $r=0,1$ and almost-graceful labelings when $r=2,3$. In the latter case the labels lie in $[0,3n+1]\setminus\{3n\}$, and the edge differences are exactly $[1,3n-1]\cup\{3n+1\}$.

Write $A=\lfloor m/2\rfloor$ and $B=\max(0,\lfloor(m-1)/2\rfloor)$. The constructions give the following separate bounds. The linked proofs include the small-order witnesses. For $n=2$, use the triangles $(0,1,4)$ and $(0,2,7)$. [Small certificates](small.json)

| Order | At most degree six | At most degree eight | Construction |
|---|---:|---:|---|
| $4m$ | $2^B$ | $2^A$ | [Skolem’s pairing and nested intervals](ZERO-THREE.md#graceful-order-4m) |
| $4m+1$ | $2^B$ | $2^A$ | [Bang’s pairing and nested intervals](ONE.md) |
| $4m+2$ | $2^B$ | $2^B$ | [O’Keefe’s pairing and nested intervals](NEAR2.md) |
| $4m+3$ | $2^{\max(0,B-1)}$ | $2^B$ | [Hilton’s pairing and nested intervals](ZERO-THREE.md#almost-graceful-order-4m3) |

## Why the choices give different graphs

A Skolem pair $(p,q)$ prescribes the three edge differences $q-p,n+p,n+q$. Order the pairs by decreasing $q$. Realize each as a triangle on an interval of width $n+q$, with its third label placed $q-p$ from an endpoint. At each stage move one endpoint inward. The other one is the only vertex shared with the preceding graph. The proofs choose left and right moves and third labels so that every new vertex label is fresh.

For each run of $\ell$ moves in the same direction, the retained endpoint belongs to exactly $\ell+1$ triangles. These endpoints are all the cut vertices. Consecutive runs meet in one transition triangle, which gives the path on the cut vertices. Reading its degrees recovers the run lengths up to reversal. The fixed beginning or end of each word, or a distinctive pattern of short and long runs, rules out two different words representing the same graph. Runs of length at most two give degree at most six and at least $\lceil(n-1)/2\rceil$ cut vertices.

At interior vertices of the cut path an optional extra triangle attaches at that vertex alone. Either end can also carry an extra triangle beside the usual end triangle. Thus the degree-six family consists of triangular snakes with selected pendant triangles. The move words specify the available pendant patterns.

## Relation to prior work

Moulton proved Rosa’s assertion for triangular snakes. Alkasasbeh’s thesis asks for Skolem-type constructions for both bare snakes and snakes with pendant triangles. This gives a direct Skolem construction for exponentially many decorated snakes at each large order. Rosa’s conjecture for arbitrary triangular cacti remains open. [Moulton, 1989](https://combinatorialpress.com/ars/vol28/) · [Alkasasbeh, 2021, §2.4, p. 56](https://files01.core.ac.uk/download/491343147.pdf#page=69) · [Alkasasbeh, Dyer and Shalaby, 2025, p. 263](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=22)

Each triangle here comes directly from one Skolem pair at the target order. The related fan-inflation proposal uses products with smaller labeled cacti and additive caps. [Fan inflation proposal](https://github.com/Okidoki9903/unsolved-science/pull/3783)

## Replay

Run `python -I -B check.py` from this directory. The Python standard-library checkers reconstruct the exact edge spectra and graph incidences, verify the degree bounds, and compare the type signatures on finite controls. The proofs in the residue notes supply the infinite coverage. The Lean file checks the gap and interval inequalities for the label placements and the bound on the number of moves in terms of the number of runs. The graph and isomorphism arguments are in the written proof. [Checker](check.py) · [Verification record](verification.json) · [Lean arithmetic](NestedBounds.lean)
