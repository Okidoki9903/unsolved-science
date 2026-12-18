# Reversed Bang repair when the two central moves differ

Let $n=4m+1$. A word of $4m$ endpoint moves prescribes the ordered cut degrees of a triangular cactus whose cut vertices induce a path. This note gives a graceful labeling whenever the two middle letters differ. The degrees in this class are unrestricted. The construction uses the reversed Bang pairing and, in its remaining cases, moves one or two triangles to the same final joint. [Bang's pairing in Skolem, Thm. 2](https://www.mscand.dk/article/viewFile/10490/8511#page=2) · [Shared pairing and frame code](../support.py)

## Reducing the opposite-center words

For $m\ge2$, normalize the middle move at index $c=2m$ to L. Use the ordinary reversed Bang frame and the two ways to place its gap-one unit row. The original unit has its two-unit width decrease on the outgoing move. The turned form shortens the interval by one and shifts that decrease to the incoming move. In either case use the skipped private label. The regular rows before the large left move have zero-based index $i\ne m$, width $12m+3-i-[i>m]$ and gap $4m-1-2i$.

Write $P(i)$ for the number of L's before move $i$ and $\beta\in\{0,1\}$ for the extra unit of left displacement at the unit. Let $u=P(c)+\beta$ be the final left endpoint before the large move. For a regular early row use its low private when it is at most $u+2m-2$, and use its high otherwise. The low stream is strictly descending and ends above $u$. Indeed its final gap is three with at most two units of left displacement still to come when $m\ge3$. At $m=2$ the last regular row has gap five with at most four units still to come. The right stream is strictly increasing, including across the unit row. The macro moves the left endpoint to $u+2m$, so the selected lows fit between the two early left rails.

The large exceptional private is $u+6m+2-\theta$ with $\theta\in\{0,1\}$, and the middle exceptional private is $u+2m-1$. Use late lows, descending from $u+6m$ to two above the last left endpoint. The right endpoint at the end is $P(4m)+\beta+8m+2\ge u+8m+2$. Every regular early high is at least $8m+4$, above the fixed early and late privates since $u\le2m+1$. The skipped unit lies inside the one omitted rail position. On the left it is below or at $u$. On the right it is above the last early right endpoint and above all selected early highs, since those come from $i\le m-1$ as shown below and have gaps at least $2m+1$. The late right rail advances by unit steps. Thus a regular early high above or equal to the final right endpoint hits an existing right endpoint, and this is the only possible obstruction.

To be selected high, a row must have $2i+(u-L_i)\le2m$. Since $L_i\le u$ and $i=m$ is the unit, this implies $i\le m-1$. For these rows its high is $P(i)+8m+4+i$. Failure requires
$$
P(4m)-P(i)+\beta\le i+2.
$$
When the two central moves differ, the large left move in the reversed reading requires complementing the reversed word. Write $P'$ and $\beta'$ for the corresponding counts, and $j\le m-1$ for another failing row. Since $P(4m)+P'(4m)=4m$, adding the two failure inequalities gives
$$
4m-P(i)-P'(j)+\beta+\beta'\le i+j+4.
$$
As $P(i)\le i$ and $P'(j)\le j$, equality throughout is necessary. In particular $i=j=m-1$, both outer runs are monochromatic, both bonuses vanish, and both full words have exactly $2m$ L's. The two zero bonuses in the forward reading force $X$ to start RR. The two zero bonuses in the reversed and complemented reading force $Y$ to end LL. Equivalently the original word is
$$
L^{m-1}XYR^{m-1},
$$
where $X,Y$ have length $m+1$, $X$ starts RR and ends R, and $Y$ starts L and ends LL. The selection inequality at $i=m-1$ implies that the number $r$ of L's in $X$ is at most two. Since the total is $2m$, $Y$ has exactly $r$ R's. The construction below covers every word with these properties.

## The one- or two-triangle repair

Use the unturned reversed Bang table. Index its late rows by $z=0,\ldots,2m-1$, so the width and gap are
$$
W_z=8m+2-z,\qquad g_z=4m-2z.
$$
Delete $d=1$ or $2$ terminal R moves, keeping at least one R in that run, and omit $d$ distinct interior late rows $z_1<\cdots<z_d$ with $z_s\equiv d\pmod2$. These indices cannot be consecutive. Their skipped width decreases occur at $Y$ positions $z_s-(s-1)$. Require those moves to be L, with positions in $Y$ numbered from zero. Now the final left and right endpoints are
$$
H=4m-1+d,\qquad 10m+2+d.
$$
Indeed the shortened word still contains exactly $2m$ L's. The large move adds $2m-1$ to their unit displacements and each omitted row adds one more. The unit makes a right move because $X$ starts RR. The last width is $6m+3$. Put each omitted triangle at the retained final joint $H$ with other labels
$$
H-g_z=d-1+2z,\qquad H+W_z-g_z=8m+1+d+z.
$$
Its three differences are exactly $g_z,W_z-g_z,W_z$.

Here $u=m-1+r$. All first $m$ early regular tips use their highs, namely the even values $8m+4,8m+6,\ldots,10m+2$. These are below the new final right endpoint. All continuation tips use their lows, of the form $5m-2-2i+A_i$ where $A_i$ counts the L's of $X$ before row $i$. The low cutoff is $u+2m-2$. The final early low lies above $u$ and the final late low is $H+2$. The early unit point and the two exceptional privates keep their previous separation. In particular the largest exceptional private is $u+6m+2$ and the first late private is $u+6m$.

Require $u<d-1+2z<u+2m-1$. A graft's low then lies inside the macro gap, disjoint from all endpoints and all selected privates except possibly the early continuation lows. Its high is odd and above the fixed central privates and late lows. It is below the final right endpoint. These statements hold whenever $1\le z\le2m-2$ and $z\le m+d-1$. If two rows are omitted, their two lows and their two highs are separately distinct, with disjoint low and high bands. The repaired graph restores the terminal run length because the old final R run and every graft share the left endpoint $H$.

## Finding donors at all large orders

Use the candidate interval of consecutive integers
$$
\lfloor(m+1)/2\rfloor+1\le z\le m.
$$
For $m\ge32$, every index here meets the rail and graft-band bounds for both $d=1,2$. There are $L=\lfloor m/2\rfloor\ge16$ indices. An early low can equal $d-1+2z$ only at one of the two indices
$$
j_z-1,\ j_z,\qquad j_z=\lfloor5m/2\rfloor-z.
$$
This follows by substituting $0\le A_i\le r\le2$ and $d\in\{1,2\}$ in the equality. Extend the count $A_i$ by constants outside $X$ so that it remains defined on both indices. At most $r$ donor indices have different counts in those two places. Drop them. The remaining indices split into at most $r+1$ consecutive intervals of constant count $a$. On each interval choose $d=1$ if $m+a$ is odd and $d=2$ if it is even. The resulting graft low has the opposite parity from any possible colliding early low. At least half the interval minus one half has $z\equiv d\pmod2$.

The two pools therefore contain at least $(L-2r-1)/2>2r+1$ indices in total. Either the $d=1$ pool has at least $r+1$ indices or the $d=2$ pool has at least $r+2$. In the first pool at most $r$ indices have $Y[z]=R$. In the second pool forbid both $z=y$ and $z=y+1$ for each R position $y$ of $Y$. Only one of those two possibilities is even, so at most $r$ even indices are removed. Any two surviving indices in increasing order have $Y[z_1]=Y[z_2-1]=L$ as required. This proves existence at every $m\ge32$ without asymptotic estimates.

## Finite closure and replay

For $1\le m<32$ encode the $r$ L positions of $X$ and the $r$ R positions of $Y$ as sorted integers, with $r=0,1,2$ as allowed by the length. For each $X$, the [default checker](check.py) computes the full early-low stream. It lists the allowed donor sets as masks of the required L positions in $Y$, then exhausts the minority-position sets of $Y$. A word survives precisely when neither reading has a donor set. The checker keeps one representative per mirror pair and compares the answer with the frozen results of a separate [exact integer solver](finite.py). There are 47 residual representatives, all at $m\le10$. Every one has a [literal graceful labeling](witnesses.json). For $m=1$, the standard large frame is unnecessary. The [three opposite-center order-five representatives](tiny-opposite.json) have direct labels.

The default replay uses the Python standard library and the [shared pairing and literal scorer](../support.py). It enumerates 1,032,112 finite minority profiles before mirror reduction, and independently compares the donor constructor against the enumeration on 970 small representatives. It verifies every frozen graph, scores 4,352 original frames at orders 9 and 13, and scores 1,260 repaired graphs in the analytic range. Both donor sizes occur. At $m=32$ with $r=0$ the same donor rule cannot use one row, but the two-row choice works. The replay also rejects a corrupted graph. The [verification record](../verified.json) contains hashes and counts. The optional integer solver uses Z3 4.13.3.

~~~text
python -I -B -O check.py
~~~
