# A seed with prescribed residue classes

Let $G$ be a triangular cactus on $e\ge1$ triangle blocks, rooted at one of its marked vertices. Use a proper A, B, C coloring with the root A. A designated second vertex may be required to have color C: along the unique block path to that vertex, color the internal path vertices alternately A and B, finish with C, give the third vertex of each path block its remaining color, and extend outwards. All other marks may have any of the three colors.

The construction below labels this entire core and adds bare triangles only at the root. It works for each sufficiently large final order $n$, and for each fixed positive modulus $g\equiv1\pmod{60}$. Put $\ell=(g-1)/2$. For each low core label $v$, $v\equiv0\pmod g$. Every high core label is $H+U$ with $U\equiv0\pmod g$. These statements apply to all original core vertices, whether marked or unmarked.

## The first $3q$ differences and the core marks

Choose $q\in\{0,4,\ldots,4g-4\}$ with $z=n+2q\equiv\ell\pmod g$. This choice is unique since $8$ is invertible modulo $g$. Use an ordinary order-$q$ Skolem pairing for $q$ triangles $(0,q+u,q+v)$. Their outside labels lie in $[q+1,3q]$ and their differences exhaust $[1,3q]$. For $q=0$ the collection is empty. [Skolem (1957)](https://doi.org/10.7146/math.scand.a-10490)

Set $D=\max(3e,12)$. Assign marks $x_0,v_0,t_0$ to colors A, B, C as in the linear seed, with $t_0=x_0-v_0$ on each triangle, the root mark zero, and $s_0=x_0+v_0$ distinct across triangles. To recall the finite choice argument: a root triangle chooses $v_0\in[1,D]$. At a positive A parent choose $t_0\in[\max(1,x_0-3D),\min(2D,x_0-1)]$; at a B parent choose $t_0\in[\max(1,D+1-v_0),\min(2D,4D-v_0)]$; at a C parent choose $v_0\in[\max(1,D+1-t_0),\min(3D,4D-t_0)]$. Each interval has at least $D$ integers. Both fresh marks and the sum vary injectively with the choice. After $i<e$ blocks, at most $2i+i<D$ choices repeat a mark in one of the fresh colors or repeat a sum. The resulting bounds are $D+1\le x_0\le4D$ off the root, $1\le v_0\le3D$, and $-D\le t_0\le2D$. A negative C mark is created only on a root triangle, and can be shared by later triangles at that vertex. The order of the two fresh colors follows the prescribed coloring.

Choose the smallest multiple of four $p\ge3g(D+1)+3q+4$ such that, with $a=p+3q$ and $r=3a+1$, one has $5r+4\equiv0\pmod g$. Consecutive multiples of four increase $5r+4$ by 60, a unit modulo $g$. Thus the chosen $p$ is less than the displayed lower bound plus $4g$. In particular $p\ge6q+1$.

Let $0\le\delta<g$ satisfy $2\delta\equiv3r\pmod g$. Replace the marks by

$$
x=gx_0,\qquad v=gv_0+\delta,\qquad t=gt_0-\delta.
$$

Now $t=x-v$, marks remain distinct within each color, and triangle sums $s=x+v=gs_0+\delta$ remain distinct. A formerly positive C mark stays positive.

## The three pairing regions

Put $B=4r+2$ and $A_0=3r+1=9a+4$. The following regions start at position one and are concatenated in the stated order. Each pair $(u,w)$ initially supplies the root triangle $(0,H+u,H+w)$.

| Region | Number of pairs | Differences |
|---|---:|---|
| Extremal, with parameter $r$ | $2r+1$ | $r+1,\ldots,A_0$ |
| Extremal, with parameter $a$ | $2a+1$ | $a+1,\ldots,r$ |
| Ordinary Langford, defect $3q+1$ | $p$ | $3q+1,\ldots,a$ |

For extremal parameter $b$, pair start $u=1,\ldots,2b+1$ with $3b+3-u$ for $u\le b+1$, and with $5b+4-u$ otherwise. These pairings use every slot and attain the stated consecutive differences. The final Langford region exists because its defect is odd, its size is divisible by four and $p\ge6q+1$. Altogether the regions contain $A_0-3q$ triangles with $2(A_0-3q)$ consecutive positions. [Simpson (1983)](https://doi.org/10.1016/0012-365X(83)90008-0) · [Extremal pairing pattern, Bubear and Hall, Theorem 3.6](https://bica.the-ica.org/Volumes/84/Reprints/BICA2018-24-Main-Reprint.pdf#page=10)

On a core triangle with sum $s$, remove the row with start $r+2+s$ in the first region. Its end is $Q=B-s$, its gap $j=3r-2s$, and its index is valid since $s\le7gD+\delta<r$. Install the identically shared core labels

$$
L_A=2x,\qquad L_B=3r-2v,\qquad L_C=H+B+t.
$$

The B–A difference is $j$; the C–A and C–B differences are $H+Q$ and $H+r+2+s$, respectively. For every **distinct positive C mark** $t$, change the row in the second region that begins at $B+t$. If its end is $B+y$, use the triangle $(0,k,H+B+y)$ where $k=y-t=3a+3-2t$. Its differences are unchanged and its original starting position becomes available. This row exists since $t\le2gD<a+1$. A negative mark gives $B+t=B-v$ on its root triangle, exactly that triangle's released end. A shared C vertex uses its released position only once.

The low-only petals avoid all nonroot low marks of the core: a nonroot A label is at least $2g(D+1)>3q$, and the B labels exceed both $r$ and $8gD$, the maximum possible A label. The helper labels are distinct odd integers at most $r$ and greater than $3q$, since $a$ is divisible by four and $t\le2gD$. They therefore also avoid even A labels. Every low label is at most $A_0$. Each C offset $U=B+t$ is greater than $A_0$, since $r>gD+\delta$. The position argument above places it within the high region. Finally $2x\equiv3r-2v\equiv0\pmod g$, and

$$
2U\equiv 8r+4-2\delta\equiv5r+4\equiv0\pmod g .
$$

The seed now has $R_0=A_0-2q$ triangles: $q$ low-only ones and $A_0-3q$ others. Its differences are $[1,A_0]$ and $H+[1,2(A_0-3q)]$. The construction is affine in $H$ wherever $H\ge A_0$; high labels then exceed every low label.

## Choosing the physical seed order and the bulk

Choose the least $A\ge3A_0+1$ satisfying $A\equiv n\pmod4$ and $A\equiv\ell\pmod g$. Since $g$ is odd, $A\le3A_0+4g$. The order $A-A_0$ meets the Langford condition for defect $A_0+1$, which is odd because $A_0$ is a multiple of four. Use an ordinary pairing at $n\bmod4=0,1$, and a hooked one at $n\bmod4=2,3$. Its positions follow the previous $2(A_0-3q)$. Only new root petals are added, so each original low label and C offset retains its value.

The physical seed order is $R=A-2q$. Its high offsets fill $[1,2(A-3q)]$, replacing the last offset by one greater in the hooked cases, in the **edge differences**. Some corresponding vertex positions were repurposed in the switched rows. The low edge differences fill $[1,A]$. Put $m=z-A=n-R$, assume $n$ large enough that $m\ge0$, and set $H=z+2m$. Then

$$
4g\mid m,\qquad M=m/g\equiv0\pmod4,\qquad
H+2(R-q)=3n .
$$

Indeed $z\equiv A\pmod{g}$ and $z\equiv n\equiv A\pmod4$. The last equality follows from $z=n+2q$ and $R=A-2q$. The high differences therefore end at $3n$, or end at $3n+1$ with $3n$ omitted in the hooked cases. Only the bulk differences $[A+1,H]$ remain. The choices have the uniform bounds $A_0\le(27D+279)g+31$ and $A\le(81D+841)g+93$.

The lift uses $v=\lceil W_{\max}/g\rceil$, where $W_{\max}$ is the largest marked low label. Since each marked low label is a multiple of $g$, $gv=W_{\max}\le A_0$. The largest marked high offset satisfies $U_{\max}\le4r+2+2gD$. Hence

$$
A-U_{\max}-W_{\max}\ge 2A_0+1-(4r+2+2gD)=2r+1-2gD\ge g .
$$

This proves the lift's required inequality $A-U_{\max}\ge g(v+1)$.

## Literal checks

Run **python -I -B check_seed.py**. The checker builds a three-block branched core with parents in colors A, B and C; its controls include positive and negative C marks. For $g=61,q=200,p=4804$ it counts all vertices and differences in the physical seed of order 48,240. A second example, $g=61,q=4,p=1000$, uses the actual bounds of its chosen marks in place of the conservative uniform $p$ bound. Its initial seed has order 9,104. The checker supplies a literal ordinary padding to effective order 37,057 and physical order 37,049. It also checks a small hooked padding with the last high position replaced, a no-shim control at $g=1$, every residue modulo $4g$ for five moduli (2,420 cases), and rejects four damaged inputs for their expected reasons. The replay uses Köhler's ordinary Skolem pairing for the low petals. The general existence of the ordinary and hooked Langford blocks is supplied by Simpson's theorem. [Dyer et al., Table 8](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=16) · [Seed checker](check_seed.py)
