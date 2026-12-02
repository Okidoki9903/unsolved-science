# Modular seeds with free initial high slots

An affine seed has fixed low vertex labels and high labels of the form $H+P$ for positive integral offsets $P$. Its high *edge differences* can include $H+P$ even when $H+P$ itself is not a vertex. This distinction lets us leave a strip of vacant vertex labels above $H$ without losing any differences.

## Opening the strip

Start with the ordinary modular seed before the final Langford padding. Write $A_0$ for its largest low difference, $q$ for its shim size, $W_{max}$ for the largest marked low label, and $U_{max}$ for the largest marked high offset. All marked low labels and high offsets are multiples of the odd modulus $g$. The starting seed has $A_0-2q$ triangles, differences $[1,A_0]$ and $H+[1,2(A_0-3q)]$, and all its low vertex labels are at most $A_0$. We have $4\mid A_0$, $W_{max}\le A_0$, and $U_{max}\le2A_0-g$. Indeed, in the modular construction $A_0=3r+1$ and $U_{max}\le4r+2+2gD$, with $2r-2gD\ge g$. The same argument below accepts a larger ordinary starting seed $A\ge A_0$ obtained by appending ordinary root petals. Use $A=A_0$ to save a padding stage. [Modular seed construction](../SEED.md)

Let $h$ be the smallest multiple of $4g$ at least $2A+1$. Take an ordinary Langford pairing of order $h$ and defect $A+1$. Its slots are $1,\ldots,2h$, and its gaps are $A+1,\ldots,A+h$. The order is divisible by four and meets the length condition for this defect. Shift every old high vertex offset and every old high difference offset by $2h$, keeping the low vertices and low differences in place. In the new slots, a pair $(P,Q)$ with $P<Q$ normally contributes the triangle $(0,H+P,H+Q)$. [Simpson's pairing existence theorem](https://doi.org/10.1016/0012-365X(83)90008-0)

Every slot $P\le W_{\max}$ must be a left endpoint, since a right endpoint is at least $A+2$. For each such pair, put $j=Q-P$ and use $(0,j,H+Q)$ instead. Both triangles have differences $j,H+P,H+Q$. The distinct new low labels $j$ lie in $[A+1,A+h]$. Old high slots now exceed $2h$. The seed therefore has no vertex in $H+[1,W_{\max}]$. Its low labels are at most $T=A+h$, and all its marked high offsets $U'=U+2h$ exceed $T$ since $h>A$. Marked labels retain their required congruences. These changes add bare triangles only at the root.

## Padding and bounds

Put $\ell=(g-1)/2$ and $z=n+2q$. The shim was chosen so that $z\equiv\ell\pmod g$. Choose the least integer $A_f\ge3T+1$ with $A_f\equiv n\pmod4$ and $A_f\equiv\ell\pmod g$. Append a Langford pairing of order $A_f-T$, defect $T+1$ after all occupied and vacant slots of the previous high regions. It is ordinary for $n\equiv0,1\pmod4$ and hooked for $n\equiv2,3\pmod4$. Indeed $T$ is a multiple of four and $A_f-T\ge2T+1$. In the hooked pad, slot twice the order is vacant and the last slot is one greater. This pad leaves the free strip intact and its root triangles use high vertex labels only. The new seed has $R=A_f-2q$ triangles, its low differences end at $A_f$, and its high differences are $H+[1,2(A_f-3q)]$ with the last offset replaced by one greater in the hooked case.

Since $h\le2A+4g$ and $A_f\le3T+4g$, one has $A_f\le9A+16g$. The required upper-offset margin holds with room:

$$A_f-U'_{\max}\ge3A+h+1-U_{\max}\ge g.$$

For the unpadded starting seed, $D=\max(3e,12)$ and $A_0\le(27D+279)g+31$ give

$$R\le A_f\le(243D+2527)g+279\le5722ge,\qquad W_{\max}\le A_0\le634ge.$$

The physical seed order is $R$ even when $q$ is nonzero. The remaining number of triangles is $m=n-R=z-A_f$. The residues give $4g\mid m$. Take $H=z+2m$. Then $H+2(A_f-3q)=3n$, giving exactly the graceful and near-graceful terminal differences. When $n\ge17167ge$, $M=m/g$ is at least $2d-1$ for $d=(A_f-\ell)/g+1$, since $d\le5723e$. An ordinary Langford pairing of this order $M$ and defect $d$ is available by Simpson's theorem. This bound supplies the seed and the pairing. Rules for distributing many prescribed loads require a separate allocation argument.

## Full use of each pair of residue classes

Inflate that pairing as in the modular lift. The ordinary bulk pairs use slots $1,\ldots,2m$, and the standard labels at the root are $(0,z+p,z+t)$ for a bulk pair $(p,t)$. A translation to a low label $W$ gives outer vertices between $z+1+W$ and $H+W$. They exceed all seed low labels. Their maximum is at or below $H+W_{\max}$, strictly below all seed high vertices. A reflection from a high mark $H+U'$ gives outer vertices between $U'$ and $H+U'-z-1$. They exceed $T$ and are at most $H-1$ since $U'\le A_f-g<z$. Both ranges are within the final label bounds. Every bulk pair is safe from the seed at every marked vertex.

For a fixed low and high hub, the only possible cross-type collision is when their two slots sum to $K=z-2A_f+U'-W$. Such collisions stay within a residue orbit of the inflation involution. For an orbit of size $u\in\{1,2\}$, consider the graph on its $uM$ bulk pairs joining different pair owners of any colliding slots. The inequality $K\le m-g=g(M-1)$ bounds the number of eligible slots by $u(M-1)$. Each edge consumes two slots and each slot has at most one partner in this sum condition. Thus there are fewer than $uM/2$ edges. A graph with $N$ vertices and $2E<N$ has component unions of every size from zero to $N$. To see this, if there are $s$ singleton components and the larger component sizes are $b_i$, then $E\ge\sum_i(b_i-1)$ implies $\sum_i(b_i-2)<s$. Each $b_i$ is at most $s+1$, so adjoining each component extends the interval of available sums starting from the singleton interval $[0,s]$. Put any chosen union at the low hub and the remaining components at the high hub. Distinct orbits cannot collide under these moves. [Pairing inflation and residue orbits](../LIFT.md)

No terminal bulk block is needed for these splits. In particular, the owner of slot $2m$ may be assigned to a positive low hub and produce the label $H+W$ inside the free strip.

## Literal replay

Run `python -I -B check_guard.py` here. The program checks every vertex label and edge difference in two graceful examples of order 37,049 with $g=61,q=4$, and a near-graceful example of order 454 with $g=1,q=0$. The five-mark graceful example uses a three-triangle core, the tree allocation and all 31 orbits, and places 14 labels in the vacant strip. The program exercises the last bulk slot at a positive low mark in all three examples. It checks the full component-size interval by subset sums and rejects two constructions that skip the pivot needed at the final translated label. The example pairings have their complete slot and gap multisets checked. The large-order claims use pairing existence and the proofs above.
