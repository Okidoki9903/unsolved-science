# Two arbitrary prescribed joints at order $4m+1$

At every final order $4m+1$, a pure triangular snake with any two prescribed joints decorated by independently chosen numbers of extra triangles is graceful. There is no upper bound on either load, and the joints need not lie at the ends. For both prescribed joints of one parity, use the earlier [alternating-joint theorem](../alternating/ALTERNATING-JOINTS.md). An empty load or coincident joints use its single-joint case. The new part is two distinct joints of opposite parity.

Normalize the first decorated joint's run to L. Write $p,q,r$ for the numbers of singleton runs before, between and after the two fans, and $a,b$ for the run lengths of the fans themselves. The middle length $q$ is even. The word consists of $p$ alternating letters ending R, the run $\mathrm L^a$, the pair RL repeated $q/2$ times, the run $\mathrm R^b$, and $r$ alternating letters beginning L. Reversing and complementing interchanges $p,r$ and $a,b$. Thus $p\le r$ is sufficient. The case $r=0$ is exactly the [two-end theorem](README.md). The total length is $p+a+q+b+r=4m$.

For an integer $x$, let $[x]_d=\max(0,\min(x,d))$. The prefix L count is
$$
 P_i=\left\lfloor\frac{[i]_p+1-[p\text{ odd}]}2\right\rfloor
     +[i-p]_a
     +\left\lfloor\frac{[i-p-a]_q}2\right\rfloor
     +\left\lfloor\frac{[i-p-a-q-b]_r+1}2\right\rfloor.
$$
These terms count the initial alternation, first fan, middle alternation and final alternation. The all-R fan contributes zero. In the reversed Bang pairing normalize the macro to L. If this requires a complement, use $i-P_i$. The geometric separation from the two-end proof only uses its row families and the normalized macro move, so it applies to these words as well. For each orientation and each of the two unit forms, a failure needs a regular early row $i$ whose low exceeds the cutoff and whose required high reaches the final right rail. Substitute the above prefix count into the two inequalities in the [order-$4m+1$ proof](README.md#all-orders-4m1).

Split by the two parities of $p,r$. The four quantifier-free integer queries ask for an obstruction in all four recipes when $m\ge3$. Each is UNSAT. At order five every opposite-parity case with two distinct nonzero loads must put its loads at both ends. At order nine, 19 additional shapes are directly labeled by the named tables, and one needs a different Skolem pairing. The latter has four cut vertices, with two added triangles at each of its two internal joints. The exact labels are saved. [Integer checker](arbitrary_one_symbolic.py) · [Unbounded replay](verified.json) · [Order-nine witness](arbitrary-nine.json)

Run `python -I -B -O arbitrary_one_literal.py` for the independent prefix calculation and literal edge/shape checks. The scope is the final-order class `4m+1`.
