# Nesting diamonds into four-leaf stars

## Question and result

[Problems 46 and 47, p. 6130](https://www.m-hikari.com/ams/ams-2014/ams-121-124-2014/gionfriddoAMS121-124-2014-1.pdf#page=18) ask which even and nonprime orders support an L-nesting of $K_4-e$. Call this graph a diamond. Use [Definition 1, p. 6114](https://www.m-hikari.com/ams/ams-2014/ams-121-124-2014/gionfriddoAMS121-124-2014-1.pdf#page=2). Write a row as $(x,a,b,c,d)$ with five different points. Its star joins $x$ to all four other points. Its diamond has edges $ab,ac,ad,bc,bd$. The *hubs* are $a,b$ and the *tips* are $c,d$. The union is always $K_5$ missing $cd$. Pairing the two blocks at each row gives the required bijection on occurrences.

The indices $\lambda,\mu$ count the diamond and star occurrences through each unordered pair, respectively. A layer is simple if its edge sets are all different.

**Theorem.** With positive indices and repeated block occurrences allowed, the exact conditions are

$$
v\ge5,\qquad (\lambda,\mu)=(5h,4h),\quad h\in\mathbb Z_{>0},\qquad (v,h)\ne(6,1).
$$

At $h=1$ both layers can be simple for $v=7$ and every $v\ge9$. At $v=8$ the maximum number of distinct stars is 26 among 28 rows, attainable with all 28 diamonds distinct. At $v=5$ there are only five possible stars for ten rows. At $v=6,h=2$ both layers can be simple.

The main reduction takes the unbounded simple case to 42 complete designs and three designs on groups of size two. It uses a six-column array and a common extra point at odd orders. The certificates and the recursive generator are included here.

## Local counts and the small orders

Counting all edges in each layer shows that the row count is $\lambda\binom v2/5=\mu\binom v2/4$. Thus the indices have the stated form and there are $h\binom v2$ rows. At a point let $B,H,T$ count occurrences as centre, hub and tip. Put $w=h(v-1)$. Then

$$
4B+H+T=4w,\quad 3H+2T=5w,\qquad H=8B-3w,\quad T=7w-12B.
$$

**Six points.** For $h=1$, nonnegativity forces $B=2$ everywhere. This gives 12 centres for 15 rows, the obstruction of [Lucia Gionfriddo, Theorem 4.2.4](https://ajc.maths.uq.edu.au/pdf/24/ocr-ajc-v24-p59.pdf#page=13).

For $h=2$ partition the pairs on $\mathbb Z_5\cup\{5\}$ into five triples of disjoint pairs. For each $i\in\mathbb Z_5$ use the cyclically ordered triple

$$
(\{5,i\},\{i+1,i-1\},\{i+2,i-2\}).
$$

Every finite pair has a unique midpoint, so it belongs to exactly one triple. Take each ordered pair $(x,y)$ of different points once, with $x$ the centre and $y$ absent from the row. In the triple containing $\{x,y\}$ let the next pair be the tips if $x<y$ and the preceding pair if $x>y$. The remaining pair gives the hubs.

Each star edge occurs eight times, four at each possible centre. A pair occurs twelve times in the complete graphs on the four leaves, once for each ordered excluded pair chosen from the other four points. Each pair is chosen twice as tips, once from each neighbour in its triple. This gives ten diamond edges per pair. The centre and the absent point determine each star. The leaf set determines the excluded pair and its two orientations delete different edges, so the diamonds too are distinct.

For $h=3$ use the 15 rows in [Small.lean](Small.lean) named `six`. Develop them by the same cyclic shift on $0,1,2$ and $3,4,5$ to obtain 45 rows. The file checks the counts 15 and 12. Every integer $h\ge2$ is a sum of twos and threes. Combine the corresponding row lists.

**Five points.** At centre $x\in\mathbb Z_5$ take each of the pairs $\{x-1,x+1\}$ and $\{x-2,x+2\}$ in turn as tips. The other pair gives the hubs. Each edge occurs four times in the stars. Of its six occurrences on the complete leaf sets exactly one is removed, at its midpoint.

**Eight points and the forced repetition.** Set $h=1$. The role equations give $B=3$ or $4$. Their sum over points is 28, so four points have each value. Let $L$ be the four with $B=3$. Each has three hub occurrences. The six pairs in $L$ require 30 diamond edges counted with multiplicity.

Charge each such edge to its hub in $L$, splitting the charge equally if both ends are hubs. A hub occurrence in $L$ receives at most $1+1+1/2$, from the two tips and the other hub. The total capacity of the 12 occurrences is exactly 30. Equality forces every diamond with a hub in $L$ to have all four vertices in $L$. There are six such diamonds since each uses two hub occurrences. The six matched stars all have leaf set $L$ and only four possible centres. At least two occurrences repeat a previous star. The list `eight` in [Small.lean](Small.lean) attains the bound.

For the remaining orders it suffices to construct $h=1$. Repeat the matched rows $h$ times, retaining a separate occurrence number for each copy.

## Construction by six groups

Write $v=2k+\delta$, where $\delta=0$ or $1$. Use minimum group size $s=5$ for even orders and $s=3$ for odd orders. Let $P(k)$ mean that there is a paired design with both layers simple at order $2k+\delta$ and indices $(5,4)$.

The second ingredient is a paired design on $2b$ points, with the $b$ disjoint pairs $\{i,i+b\}$ for $0\le i<b$ removed from the host. Each remaining edge must occur five times in diamonds and four times in stars. A removed edge occurs in neither layer. We use $b=4,5,6$.

**Construction rule.** Suppose $t\ge5$ is coprime to 6 or is 8 or 9. For $0\le m,r\le t$, each zero or at least $s$, we claim $P(4t+m+r)$ from $P(t)$ and $P(j)$ for each nonzero $j$ among $m,r$.

For $t$ coprime to 6 form the $t^2$ rows

$$
(x,y,x+y,x+2y,x+3y,x+4y),\qquad x,y\in\mathbb Z_t .
$$

Each pair of columns lists every ordered pair exactly once. For the column $y$ this follows by subtraction. For two columns $x+ay,x+by$ with $0\le a<b\le4$ subtract and divide by $b-a$, a unit modulo $t$. For $t=8,9$ use the fields $\mathbb F_2[z]/(z^3+z+1)$ and $\mathbb F_3[z]/(z^2+1)$ respectively. Both polynomials have no root in their ground field, hence are irreducible. Use four distinct nonzero field coefficients in place of $1,2,3,4$. In the code these are labels 1 through 4 with the digits giving coefficients in ascending powers of $z$, least significant digit first.

A point is a column together with a symbol in it. Retain all points in columns one through four and just $m,r$ symbols in columns five and six. Delete the other points from every array row. What remains of a row is a block of size 4, 5 or 6. Any two retained points in different columns lie together in exactly one block.

Give each point two copies. If $\delta=1$ add one more point $\infty$. Fill the following parts.

* In a nonempty column of size $j$, place the complete design $P(j)$ on its $2j$ copies and, in the odd case, $\infty$. All columns use the same $\infty$.
* For each block of size $b$, place the design with $b$ removed pairs on its $2b$ copies. Map the removed pairs onto the pairs of copies of individual points.

Two vertices in one column are covered there, including two copies of the same point. An edge at infinity occurs only in the column of its other endpoint. Two vertices in different columns are covered only in the unique block containing both underlying points. Thus every edge has just one part responsible for it. In particular, two different parts cannot share an entire star or an entire diamond. Simplicity within the parts gives simplicity globally. The row pairing is unchanged by the placements.

### Why these sizes suffice

| Parity | $s$ | Starting values of $k$ | Orders in the complete table |
|---|---:|---|---:|
| Odd | 3 | $3,\ldots,19$ and $21,22$ | 19 |
| Even | 5 | $5,\ldots,19$ and $21,22,23,24,26,27,29,31$ | 23 |

Induct strongly on $k$. For a fixed $t$ the rule covers $4t$ and the integer intervals

$$
[4t+s,5t],\qquad [4t+2s,6t].
$$

In the first interval set $m=k-4t$ and $r=0$. In the second split $k-4t$ as evenly as possible. For $20\le k<54$, taking the union for $t=5,7,8,9$ leaves exactly the entries of the table in that range. For $k\ge54$ take the least $t$ coprime to 6 with $6t\ge k$. Then $t\ge11$. The previous such integer is at least $t-4$, so $k\ge6t-23$. For $t\ge17$ this gives $k\ge4t+10$. For $t=11$ use $k\ge54$, and for $t=13$ use $k>66$. The second interval now applies in either parity. All nonzero group sizes are smaller than $k$. This proves the induction.

## Finite data and verification

For the odd starting orders, [Cyclic.lean](Cyclic.lean) lists base rows with centre zero. Translate each row by every residue modulo its order. For the multipartite ingredients use the lists named $b8,b10,b12$ with the same translation rule. For an edge $(u,v)$ count both differences $\pm(v-u)$. Each directed difference contributes exactly one translated occurrence at any prescribed ordered pair of that difference. This counts an undirected edge by fixing one orientation of the target, including when the two residues coincide. The signed counts are 5 for diamonds and 4 for stars off the forbidden residues, and zero on those residues. For the multipartite rows the forbidden residues are $0,b$ modulo $2b$.

For the even starting orders, each line of [even.txt](even.txt) has seven integers $v,q,x,a,b,c,d$. Develop its five labels by the same shift $i=0,\ldots,q-1$ on each successive group of $q$ labels. In symbols, change a label $j$ to

$$
q\lfloor j/q\rfloor+((j+i)\bmod q)
$$

when $j<q\lfloor v/q\rfloor$, and leave the remaining labels fixed. In particular order 16 has a fixed point, and order 32 lists its rows in full.

The finite checks require only the rows. One way we found larger even tables was to swap leaves between rows with the same centre. This preserves the star counts. Raise each pair's count among complete leaf sets to at least five, then assign one deleted pair to each row. A pair appearing $c$ times needs $c-5$ deletions. A bipartite matching assigns these deletions to rows that contain the pair. The certificates allow direct checking without reproducing the search.

[verify.py](verify.py) forms unordered edge sets from the expanded rows, deletes precisely the tip edge from each complete leaf graph, and compares both frequency tables to the required host. It counts distinct edge sets in each layer. The 19 odd and 23 even starting orders gave 7,010 and 14,971 rows respectively. The three multipartite designs gave 24, 40 and 60 rows. All passed, including simplicity.

A second check runs [nest.py](nest.py) on every order 7 through 130 and on 183, 195, 209 and 264, totalling 458,130 rows. This includes the nine odd orders left open by Theorem 4.2.3. The check also tests the small cases and several multiples. Changing one hub to a tip and one tip to a hub in one row leaves its star unchanged. The checker rejects the resulting diamond counts.

## Formal scope and reproduction

| File | What the kernel checks | Declarations replayed |
|---|---|---:|
| [Lift.lean](Lift.lean) | `DiamondLift.doubleFrame` proves pair ownership, row validity, both multiplicities and both simplicity claims when local designs are placed on the indicated parts of a frame. | 83 |
| [Orders.lean](Orders.lean) | `DiamondOrders.odd` and `DiamondOrders.even` prove the size induction for any predicate satisfying the finite table and construction rule. | 37 |
| [Cyclic.lean](Cyclic.lean) | Valid base rows and signed differences for all 22 cyclic lists. | 76 |
| [Small.lean](Small.lean) | Counts and valid rows at six points for $h=3$ and eight points for $h=1$, plus both projection sizes at eight. | 20 |

The array construction, relabelling of the ingredients, finite even tables, scaling and counting obstructions are justified above or by the finite checks. There is no single Lean proof of the unconditional spectrum. The general simplicity conclusion concerns the two layers at $h=1$ only. No classification of simple designs at higher indices or of distinct union graphs is claimed.

From the repository root with Lean 4.36.0 and Python 3.12 run

```text
python -I -X utf8 -B tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/FORM-21178/artifacts/flash631-diamonds/Lift.lean
python -I -X utf8 -B tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/FORM-21178/artifacts/flash631-diamonds/Orders.lean
python -I -X utf8 -B tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/FORM-21178/artifacts/flash631-diamonds/Cyclic.lean
python -I -X utf8 -B tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/FORM-21178/artifacts/flash631-diamonds/Small.lean
python -I -X utf8 -B tools/unsolved.py check submissions/solutions/FORM-21178/flash631-diamonds.json
python -B submissions/solutions/FORM-21178/artifacts/flash631-diamonds/verify.py
```

The construction and replay need only the Python standard library. Use `nesting(v, h)` from [nest.py](nest.py) to generate individual rows.

## Prior work and references

* [Lucia Gionfriddo (2001), Result 2, p. 61](https://ajc.maths.uq.edu.au/pdf/24/ocr-ajc-v24-p59.pdf#page=3) permits repeated blocks for scaling. [Section 4.2, pp. 69–71](https://ajc.maths.uq.edu.au/pdf/24/ocr-ajc-v24-p59.pdf#page=11) treats primes and order nine, proves the obstruction at six, and obtains odd orders apart from 15, 27, 33, 39, 75, 87, 93, 183 and 195. The remark on p. 71 leaves even orders from eight open at the minimum indices. The earlier paper also uses pairwise balanced designs. Here the cross-column ingredients avoid all pairs of copies and leave complete groups for recursive filling.
* [Milici and Quattrocchi (2002)](https://www.iris.unict.it/handle/20.500.11769/46883) also study graphs on at most four nonisolated vertices. [Mario Gionfriddo (2014), p. 6114](https://www.m-hikari.com/ams/ams-2014/ams-121-124-2014/gionfriddoAMS121-124-2014-1.pdf#page=2) distinguishes their nesting condition, which requires at least as many vertices as edges. A diamond has four vertices and five edges.
* [PR 1246](https://github.com/Okidoki9903/unsolved-science/pull/1246) treats paths in Problem 48. [PR 4924](https://github.com/Okidoki9903/unsolved-science/pull/4924) treats stars in Problems 49 and 50. Neither is a diamond construction. The proposed advance here is the reduction and its finite witnesses for the even and composite cases, with the sharp count at order eight. A literature search cannot establish priority.
