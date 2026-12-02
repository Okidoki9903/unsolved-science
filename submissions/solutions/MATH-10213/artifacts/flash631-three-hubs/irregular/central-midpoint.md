# Every load triple on a central triangle

Let $n=1+a+b+c$, where $a\ge b\ge c\ge0$ are the numbers of bare triangles at the three vertices of one central triangle. This graph has the graceful or near-graceful labeling prescribed by Rosa for every $n$. The construction here treats orders outside $1\bmod 3$ above explicit cutoffs. The remaining cases follow from the terminal-pair construction for $n\equiv1\bmod 3$ and the finite certificate inventory. [Orders $1\bmod 3$](central-all.md) · [Finite labels](../central-finite/README.md)

## Pairing with middle slots reserved

Set $n=3r+1+2s$, with $s$ chosen by the order and required spectrum. Each lower bound is on the integer $r$.

| $n\bmod 3$ | Spectrum | $s$ | Lower bound on $r$ |
|---:|---|---:|---:|
| 0 | Graceful | 4 | 12 |
| 2 | Graceful | 8 | 20 |
| 0 | Near-graceful | 1 | 5 |
| 2 | Near-graceful | 2 | 6 |

Write $\epsilon=0$ in the graceful case and $\epsilon=1$ in the near-graceful case. Let $A=2r+1$. Start with the reversed extremal Langford pairing on $[1,2A]$ whose smaller slots are $x=1,\ldots,A$. The larger slot is $3r+2-x$ for $x\le r$ and $5r+3-x$ for $x>r$. These larger slots partition $[A+1,2A]$ and the two rows give the gaps $r+1,\ldots,3r+1$ in opposite parities. Add $2s$ to all the larger slots, leaving the $2s$ middle slots $A+1,\ldots,A+2s$ vacant. The gaps increase to $r+2s+1,\ldots,n$. [Bubear and Hall, Theorem 3.6](https://bica.the-ica.org/Volumes/84/Reprints/BICA2018-24-Main-Reprint.pdf#page=10)

In the graceful case, fill the middle slots by a Langford pairing of defect 2 and length $s$, supplying gaps $2,\ldots,s+1$. Both $s=4$ and $s=8$ satisfy Simpson's conditions. In the near-graceful case, the local middle pairs are $(1,2)$ if $s=1$ and $(1,4),(2,3)$ if $s=2$. They supply the gaps in $[1,s+1]$ other than 2. Call the $B=2r+s+1$ triangles from the first two sets of pairs the front triangles.

Next use an ordinary Langford pairing of order $L=r+s-1$ and defect $s+2$ on the $2L$ slots following the front, from $4r+3+2s$ through $2n-2$. It supplies the gaps $s+2,\ldots,r+2s$. Call these the tail triangles. The condition $r\ge s+4$ gives $L\ge2(s+2)-1$. For the graceful case $s=4,8$, we have $r\equiv0,1\pmod4$, so $L\equiv3,0\pmod4$ and the defect is even. For the near-graceful case $s=1$, $r\equiv0,1\pmod4$, so $L\equiv0,1\pmod4$ and the defect is odd. For $s=2$, $r\equiv2,3\pmod4$, so $L\equiv3,0\pmod4$ and the defect is even. These are exactly the ordinary Langford congruences. [Simpson (1983)](https://www.sciencedirect.com/science/article/pii/0012365X83900080)

The terminal pair is $(2n-1,2n+\epsilon)$ of gap $1+\epsilon$. The slots therefore form an ordinary Skolem pairing if $\epsilon=0$ or a hooked Skolem pairing if $\epsilon=1$. In both cases the gaps together are $[1,n]$. Place every pair $(p,q)$ initially on the triangle $(0,n+p,n+q)$. The resulting edge differences are $[1,3n]$ or $[1,3n-1]\cup\{3n+1\}$, as required. Keep the terminal triangle as the central triangle. Its nonzero hubs are $S=3n-1$ and $T=3n+\epsilon$.

## Moving tail and front triangles

To place a triangle at a hub of label $H$, replace every label $v$ by $H-v$. Choose $c$ tail triangles to reflect to $S$. Their moved outer labels lie in $[1,2r+2s-2]$. Reflected outer labels of front triangles moved to $T$ are at least $2r+2s+\epsilon$ and at most $2n+\epsilon-1$. Stationary tail outer labels are at least $n+4r+3+2s$, which exceeds this upper endpoint. Stationary front outer labels exceed $n$ and hence exceed the reflected tail labels. These intervals prevent collisions between the different groups. Within one group of reflected triangles the original slots are distinct. The hub labels occur only at the designated incidences.

A stationary front outer label from slot $p$ can meet a front outer label from slot $q$ moved to $T$ only if $p+q=n+\epsilon$. Join the front triangles owning complementary slots. Move a union of components to avoid all mixed collisions. The component sizes follow from the slot formulas, as follows.

- For $x=1,\ldots,r$, the larger slot is $n+1-x$ and its complement is $x-1+\epsilon$. Thus these triangles form a chain when $\epsilon=0$, and only self-pairs occur when $\epsilon=1$. All other larger slots are at least $n+1$ and have no positive complement here.
- The middle slots $A+t$ for $1\le t\le2s$ have complementary smaller slots $r+2s+\epsilon-t$. These cover exactly $[r+\epsilon,r+2s+\epsilon-1]$. Each middle triangle joins the two bulk triangles owning its complementary slots. When $\epsilon=0$ exactly one such triple extends the chain at $x=r$, leaving a component of size $r+2$ and $s-1$ separate triples. When $\epsilon=1$ all $s$ triples are separate and the first $r$ triangles are singletons.
- The remaining smaller slots $r+2s+\epsilon,\ldots,A$ have complements within that interval, so they form components of size two and possibly one singleton.

For $\epsilon=1$ the first $r$ singletons realize $[0,r]$. Each additional component has size at most three. Adding the components one at a time preserves an interval of attainable sizes, so all $[0,B]$ occur.

For $\epsilon=0$ let $G=r+2$ be the large component size. The other components together have $L=r+s-1$ triangles. Since $r\ge2s+4$, these include at least two size-two components and at least one size-three component. Those three components give sizes $\{0,2,3,4,5,7\}$. If the current total is $U\ge7$ and the sizes contain $\{0\}\cup[2,U-2]\cup\{U\}$, adjoining size 2 or 3 preserves this property for the new total. This follows by taking the union with its translate by the new size. Including a singleton, if present, gives every size through the new total. Thus the small components give at least $\{0\}\cup[2,L-2]\cup\{L\}$. Adjoining $G$ gives at least $\{0\}\cup[2,B-2]\cup\{B\}$, where $B=G+L$. For $s=4$ we have $L=G+1$, and the endpoints $G$ and $L$ fill the gap between the two intervals. For $s=8$ the intervals overlap because $L=G+5$.

The sorted load constraints imply $c\le\lfloor(n-1)/3\rfloor\le L$ and $b\le\lfloor(n-1)/2\rfloor\le B-2$. Thus the selection can always place $c$ tail triangles at $S$ and $b$ front triangles at $T$, except possibly if $\epsilon=0$ and $b=1$. In that case $c\le1$. Place one tail triangle at $T$ and keep all front triangles at zero. If a moved tail with slot $q$ at $T$ could collide with a tail at $S$, the latter must have slot $q-1$. Exclude that first tail and the at most two owners of its predecessor slots from the choice of the $c$ small-hub triangles. Since $L\ge3+c$, enough choices remain. The one tail moved to $T$ has positive outer labels below $n$, hence it stays disjoint from all stationary outer labels, as well as from the other hub labels. Its predecessor exclusions remove the only possible remaining mixed collision. In all cases the remaining $a$ triangles stay at zero. Reflection preserves the differences and the construction has exactly the requested incidences.

## Covering every order

For $n\equiv1\pmod3$ the ordinary and hooked terminal-pair proofs and the equal-load results apply. For the other two residues, the cutoffs in the table give the construction. It applies in every remaining congruence class modulo 12 by order 77. The parameter $r$ increases by four when $n$ increases by twelve, so checking one full period from 77 suffices for the subsequent coverage. Below this point the following 24 orders need the finite certificates.

$$
2,3,5,6,8,9,11,12,14,15,17,20,21,24,29,32,33,36,41,44,53,56,65,68 .
$$

The finite inventory contains all 24, plus six orders also covered by the analytic construction. It checks every unordered load triple at each recorded order. The midpoint replay independently checks the cutoff inventory and the component formulas, constructs every unordered load triple at nine boundary or control orders, and checks each literal labeling. [Finite replay](../central-finite/README.md) · [Midpoint replay](central_midpoint.py)
