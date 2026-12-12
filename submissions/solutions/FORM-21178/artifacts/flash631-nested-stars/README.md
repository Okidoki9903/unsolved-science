# Nesting three-leaf stars inside four-leaf stars

## Question and theorem

[Problems 49 and 50 of Mario Gionfriddo’s survey, p. 6130](https://www.m-hikari.com/ams/ams-2014/ams-121-124-2014/gionfriddoAMS121-124-2014-1.pdf#page=18) list possible exceptions for nesting stars. Use the convention in Definition 1, p. 6114. A row $(s,b,L)$ consists of two distinct centres and a three-element set $L$ avoiding them. It specifies an inner star from $s$ to $L$ and an outer star from $b$ to $\{s\}\cup L$. The two stars share no edge. Their union is always two adjacent centres joined to three common leaves.

The index of a layer is the number of times each unordered pair of points occurs as an edge in that layer. Rows match block occurrences bijectively. A layer is simple if no two of its stars are identical as edge sets.

**Theorem.** With positive indices and repeated block occurrences allowed, a nesting on $v$ points exists exactly when

$$
v\ge5,\qquad (\lambda,\mu)=(3h,4h),\qquad
h\in\mathbb Z_{>0},\qquad h(v-1)\equiv0\pmod 2 .
$$

For every odd $v\ge7$ both layers can be simple at $(3,4)$ and at $(6,8)$. For every even $v\ge6$ both can be simple at $(6,8)$. In particular the two lists have no exceptions. At $v=5$ the minimum ten rows already exceed the five possible outer stars, so repetition matters. At $v=6$ the construction below contradicts the nonexistence assertion in [Lucia Gionfriddo, Theorem 4.6.5(i), pp. 75–76](https://ajc.maths.uq.edu.au/pdf/24/ocr-ajc-v24-p59.pdf#page=17).

**Necessity.** A row needs five points. Counting all edges gives $4\lambda=3\mu$, so write the indices as above. At one point let $I,B,T$ count occurrences as inner centre, outer centre and common leaf. Then

$$
3I+T=3h(v-1),\qquad 4B+I+T=4h(v-1).
$$

Subtracting gives $4B-2I=h(v-1)$. This argument is also in the proof of Theorem 4.6.1 of the 2001 paper. It suffices to construct the two indicated index pairs. Repeating rows scales both indices, with the occurrence number retained in the matching. No simplicity assertion is made for these repetitions or for the unions of the paired stars in general.

## Method for odd orders

Work over $\mathbb Z_q$ with $q=v$ odd. Write $[a]=\{a,-a\}$ for a nonzero difference class, and let $D=\{1,\ldots,(q-1)/2\}$. For each $d\in D$ choose a pair $x_d,y_d$ with sum $d$. Put

$$
T_d=\{x_d,y_d,d/2\},\qquad (s,b,L)=(0,d,T_d).
$$

Division by two is in the group. Use every translate of each row. We require that the five sites are distinct, and that in the combined list of $[x_d],[y_d]$ each class occurs twice. The classes $[d]$ and $[d/2]$ each run through every class once. Thus the inner layer gives three occurrences per class. The four outer differences are

$$
-d,\quad x_d-d=-y_d,\quad y_d-d=-x_d,\quad d/2-d=-d/2,
$$

giving four. A base edge of class $[a]$ contributes exactly once to each unordered edge of that class under translation. In fact, orient it to have difference $a$ and match its first endpoint by the unique translation. Since $q$ is odd, the opposite orientation has a different difference.

For indices $(6,8)$ also use the negative of every base row. Thus $d$ ranges over all nonzero residues, with $T_{-d}=-T_d$. The undirected counts double. Equivalently, include both orientations of each edge and count the signed differences. This is the version used in the formal calculation.

### A short construction if repetitions are allowed

Start with $(x_d,y_d)=(-d,2d)$. Both columns cover all classes since doubling permutes them. The sites $0,d,-d,2d,d/2$ are distinct unless $3d=0$. Thus this already works at $q=5$. If $3\mid q$ write $q=3t$ with odd $t\ge3$. Use this replacement, called table A below.

| $d$ | $x_d$ | $y_d$ |
|---|---|---|
| $1$ | $-t$ | $t+1$ |
| $t$ | $2$ | $t-2$ |
| $t+1$ | $t$ | $1$ |

It removes the obstruction at $d=t$. The six old and new classes both have representatives $1,2,t,t,t+1,t-2$ in some order, since $[2t+2]=[t-2]$. In each row the two entries are nonzero, distinct and sum to $d$. This also ensures that neither is $d$ or $d/2$. Thus the odd-order count problem reduces to just one three-row identity. The even-order construction below only needs these counts and valid rows.

### Keeping both layers simple

For simplicity we make slightly different choices. Here are the complete rules for $q\ge7$. We check distinctness even when both signs of all rows are used.

First define table B for $q=5t$, $t\ge5$ odd.

| $d$ | $x_d$ | $y_d$ |
|---|---|---|
| $1$ | $t$ | $1-t$ |
| $t-1$ | $2t$ | $-t-1$ |
| $2t+1$ | $2t$ | $1$ |
| $t+1$ | $-t$ | $2t+1$ |
| $2t$ | $-2$ | $2t+2$ |
| $t$ | $2t-2$ | $2-t$ |

The six indices are distinct and lie in $D$. Each pair consists of distinct nonzero entries summing to $d$. The twelve old and new classes are the same. To check, put the six displayed indices together with their doubles up to sign, namely $2,2t-2,t-2,2t+2,t,2t$.

For a divisor $r$ of $q$, a table on the subgroup of order $r$ means use a construction at modulus $r$, then multiply every coordinate by $q/r$. This replaces precisely the rows indexed by that subgroup. Halving commutes with the embedding. Use the first applicable line below and leave all other rows at $(-d,2d)$.

| Condition | Choice |
|---|---|
| $45\mid q$ | On the subgroup of order 45 apply table B at 45 and table A on its subgroup of order 9. Their changed indices are disjoint. |
| $15\mid q$ | On the subgroup of order 15 use the seven pairs specified below. |
| $9\mid q$ | On the subgroup of order 9 use table A at 9. |
| $3\mid q$ | Use table A at $q$. |
| $5\mid q$ | Use table B at $q$. |
| Otherwise | No replacement. |

The pairs for $r=15$ in order $d=1,\ldots,7$ are

$$
(-1,2),\quad(-1,3),\quad(-4,7),\quad(-6,-5),\quad
(-4,-6),\quad(-2,-7),\quad(-3,-5).
$$

Their sums are $d$ modulo 15. Counting the magnitudes of the fourteen entries gives two of each from 1 to 7. As with the other tables, every pair has unequal nonzero entries.

### Why both star layers are simple

Every star has a unique centre. Translate that centre to zero before comparing its terminal sets. For the inner layer the sets are $T_d$. For the outer layer they are $-U_d$ with $U_d=\{d\}\cup T_d$. It suffices to separate these sets over all $d\ne0$. The sums of their elements, using the positive sign for $U_d$, are $3d/2$ and $5d/2$, respectively.

**Inner layer.** The triple $T_d$ has midpoint $d/2$ because the other two sites sum to $d$. A three-element set can have a second midpoint only if it is a coset of the subgroup of order three. Indeed its sum is three times either midpoint, so their difference has order three and the third point completes the coset. For the unchanged triple the step is $3d/2$. A coset would require $9d=0$. Outside the designated subgroups every element of order 3 or 9 has been dealt with, and the unchanged rows cannot cause such a collision there.

For table A used directly with $9\nmid q$ and $5\nmid q$ the factor $t$ is at least 7. The differences between the two entries in the three rows, reduced up to sign, are represented by $t-1,t-4,t-1$. None has order three, so these rows have unique midpoints as well. In the direct table B case $3\nmid q$, so there is no ambiguity.

**Outer layer.** A collision with $e\ne d$ requires
$5(e-d)=0$, $e\in T_d$ and $d\in T_e$. For an unchanged row, $e-d$ would be one of $-2d,d,-d/2$. This requires $5d=0$. Every nonzero element of order five is inside a designated subgroup or changed by table B. For table B used directly at $q=5t$, it remains to inspect the six rows and their negatives. For each $d$ the possible $e\in T_d$ with $e\equiv d\bmod t$ form the following directed cycles, meaning that a candidate must be the next entry cyclically.

$$
(1,1-t,t+1,2t+1),\qquad
(-1,t-1,-t-1,-2t-1),\qquad
(t,-2t,-t,2t).
$$

These follow by reducing the table modulo $t$. For instance at $d=1$ only $1-t$ qualifies. At $d=t$ only the midpoint $-2t$ qualifies. There is no reciprocal pair.

**Subgroup checks.** In each subgroup case the subgroup contains all elements killed by 3 or 5 and all elements of order 9 that exist in the full group. There is no collision across its boundary. Equality of inner sets forces $3(d-e)=0$ and equality of outer sets forces $5(d-e)=0$. Thus if one index is inside, the other is also inside.

The remaining checks are at the three fixed moduli. The number of distinct triples $T_d$ and distinct sets $U_d$ as $d$ runs through all nonzero residues is as follows.

| Modulus | Inner triples | Outer sets |
|---|---|---|
| 9 | 8 | 8 |
| 15 | 14 | 14 |
| 45 | 44 | 44 |

One can check the table by forming $T_d$ for each listed pair and its negative and sorting the residues in each set. The literal tests below also check all translated blocks at these three orders. This finishes the simplicity argument for odd orders.

## Passing from odd to even order

Let $v=q+1$ with odd $q\ge7$. Start from the full list at indices $(6,8)$, before translation. Adjoin one point $\infty$, fixed by translations. For each of the three rows indexed by $d=1,2,4$, replace its midpoint $d/2$ by $\infty$. Write $H=\{1,2,4\}/2$. Add two rows

$$
(0,\infty,H),\qquad (\infty,0,-H).
$$

Translate all rows by the $q$ group elements. The new rows are valid since $H$ consists of three different nonzero sites. In the inner layer the first new row restores precisely the removed finite differences $d/2$. In the outer layer the second new row restores the differences $-d/2$. The three replacements each give one new edge at infinity in each layer. The two extra rows together give three further inner edges and five further outer edges at infinity. Each such base edge covers every pair through infinity once under translation. The new indices are therefore 6 and 8.

For simplicity, the three changed inner stars with finite centre have remaining finite terminal pairs with sums $d$. Their outer counterparts have remaining finite triples with sums $-2d$ after moving the centre to zero. Thus each group of three is distinct. The new inner star with finite centre has terminal set $H$. It differs from all old finite triples since $H$ has no midpoint. Indeed twice one member minus the other two in $2H$ takes values $-4,-1,5$, all nonzero modulo $q$. The new outer star with finite centre has remaining finite triple $-H$. It cannot equal a changed triple $-\{d,x_d,y_d\}$, since in $2H$ the sum of two entries minus the third is one of $-1,3,5$.

There is one row in each layer with centre at infinity. Its translates are distinct. For the outer layer, $\{0\}\cup H$ has size four, so its translation stabilizer has order dividing both four and odd $q$. For the inner layer, $-H$ has size three. A nontrivial stabilizer would make it a coset of a subgroup of order three and hence a progression. This was just excluded. The stabilizer divisibility in both arguments follows because translation by a subgroup partitions the set into cosets.

## The six-point correction

On the points $0,\ldots,5$, use the following array with row and column numbers starting at zero.

```text
0 5 3 2 1 4
2 1 5 4 3 0
4 3 2 5 0 1
1 0 4 3 5 2
5 2 1 0 4 3
3 4 0 1 2 5
```

Write its entries as $Q(x,y)$. Each row and column contains all six points once, and $Q(x,x)=x$. For all $x\ne y$ take inner centre $y$, outer centre $x$ and common leaves the three points other than $x,y,Q(x,y)$.

At fixed inner centre $y$, each other point is excluded from the leaves once as $x$ and once as $Q(x,y)$, at different rows of the array. It occurs three times. At fixed outer centre $x$ each other point occurs four times among the outer terminals, missing only when it is $Q(x,y)$. Adding the opposite orientations gives 6 and 8. The outer stars are distinct by their missing points. For a repeated inner star at fixed $y$ the same two points would have to exchange the roles of $x$ and $Q(x,y)$. No column of the displayed array has a two-cycle. The formal calculation below also checks distinctness by comparing edge sets.

The last line of the nonexistence argument on p. 76 of the 2001 paper uses 20 blocks. The number forced by either layer is $6\binom62/3=8\binom62/4=30$. The array supplies exactly these 30 rows. At each point $(I,B,T)=(5,5,15)$, satisfying both incidence equations.

## Formal scope and limitations

[Stars.lean](Stars.lean) proves `Gion49.spectrum`. For odd $q\ge5$ choose the point list to be the $q$ finite residues, optionally together with a fixed extra point. This represents each order $v\ge5$ by taking either $q=v$ or $q=v-1$. For arbitrary natural indices $m,n$ the theorem proves both directions of

$$
\text{HasNesting}\ \Longleftrightarrow\
\exists h,\quad m=3h,\quad n=4h,\quad 2\mid h(v-1).
$$

The extra case $h=0$ in the file uses the empty list. For positive indices the definition requires the same list of matched rows for both layers. Each row has five distinct vertices in the point list, and every distinct ordered pair has the required multiplicity. Both orientations of each undirected edge are included. Thus a count for one orientation is the undirected multiplicity. The common row index is the bijection on occurrences. The isomorphism of all unions follows by mapping corresponding slots.

The formal existence proof uses just the short construction with table A. For the even step, **any** three distinct nonzero indices work for the count and validity argument. The formal proof uses $1,2,-1$ to include $q=5$. The stronger simplicity argument uses $1,2,4$ and $q\ge7$. The theorem `five_count` checks the signed identity for table B separately. The general assertion about distinct layers uses the written proof and the literal checks. [Six.lean](Six.lean) independently checks the array, validity, coverage, both simple layers, simple unions and the bijection for the six-point construction.

## Reproduction

From the repository root, with Lean 4.36.0 and Python 3.12, run

```text
python -I -X utf8 -B tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/FORM-21178/artifacts/flash631-nested-stars/Stars.lean
python -I -X utf8 -B tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/FORM-21178/artifacts/flash631-nested-stars/Six.lean
python -I -X utf8 -B tools/unsolved.py check submissions/solutions/FORM-21178/flash631-nested-stars.json
cd submissions/solutions/FORM-21178/artifacts/flash631-nested-stars
python -B verify.py
```

The kernel replay checked 403 declarations in the general proof and 44 in the six-point file. [nest.py](nest.py) constructs the rows by formulas using only integers. [verify.py](verify.py) expands the actual blocks and counts every undirected edge in each layer directly, without relying on difference classes. It also tests all five sites and uniqueness of each projected star at the stated simple indices.

| Survey question | Number of listed orders | Indices | Paired blocks checked |
|---|---:|---|---:|
| 49 | 8 | $(3,4)$ | 52,326 |
| 50 | 47 | $(6,8)$ | 539,712 |

Additional checks cover the small orders, the subgroups in the proof and several scaled examples.

## Earlier work and references

- [Lucia Gionfriddo (2001), Result 2, p. 61](https://ajc.maths.uq.edu.au/pdf/24/ocr-ajc-v24-p59.pdf#page=3) explicitly allows repetition when scaling. [Section 4.6, pp. 74–76](https://ajc.maths.uq.edu.au/pdf/24/ocr-ajc-v24-p59.pdf#page=16) gives earlier constructions, including orders 9 and 15. The proof of Theorem 4.6.4 also lists 75, 135, 183 and 195 as obtained, although the longer exception list reappears in the corollary and the 2014 survey. We make no priority claim for those individual orders.
- The connection with [strong starters](https://arxiv.org/abs/2611.35827) gives another route for many odd orders. If pairs $\{a,b\}$ partition the nonzero residues with differences covering the nonzero classes and no zero sum, put $d=a-b$, $x=a$, $y=-b$. This gives the required two occurrences per class. The small tables above use no existence theorem for starters.
- [Gupta et al., Theorem 3.5](https://www.sfu.ca/~lstacho/Ladislav_Stachos_site/Publications_files/design06.pdf#page=5) give another shortcut at $(6,8)$ outside order six. Use three disjoint idempotent Latin squares. At each ordered pair of different centres take the three entries in that cell as leaves. The row and column permutations give three inner and four outer incidences in each direction. This argument by itself gives no simplicity guarantee.
- [The earlier catalog contribution](https://github.com/Okidoki9903/unsolved-science/pull/1246) treats Problem 48 for paths. This reduction is for stars. Its proposed contributions are the uniform explicit construction, the extension preserving finite differences, the formal equivalence of parameters and existence, the simple layers, and the correction at order six. The literature search cannot establish priority.
