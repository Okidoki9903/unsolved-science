# Unequal fan loads at three hubs

Write $d=0,1,2,1$ according as the final number $n$ of triangles is $0,1,2,3$ modulo four. The two constructions below handle a path of three hubs and three hubs on a central triangle. All three cut vertices can have unbounded degrees in both families. The [main note](../README.md) defines the edge spectra.

## The general extension

Take a triangular cactus of $r\ge1$ triangles with root zero and a labelling having the following properties at order $n$. The remaining vertex labels are either low labels in $[1,L]$ or high labels $n+u$ with $u$ in a set $U\subseteq[1,2r]$. All vertex labels are distinct, and all edge differences occur once in $[1,r]\cup(n+[1,2r])$. Allow $L=0$ if the root is the only low label. Suppose $r\equiv0,1\pmod4$, $0\le L\le2r$, $n\ge4r+4$ and $L+|U|\le3r$.

Add $n-r$ new triangles. One becomes a bridge from the root to a new hub, $b$ are plain triangles at the new hub and the rest are plain triangles at the root. This graph has the full Rosa labelling at order $n$ whenever

$$
0\le b\le (n-d)/2+r-L-|U|.
$$

For $b=0$ all new triangles can stay at the root, including the triangle carrying the designated label for the new hub. The affine seeds of the padding construction, with $L\le r$ and $|U|\le2r$, satisfy the assumptions. This gives a split of two growing fans on an arbitrary fixed rooted cactus once such a seed has been built. The proof below also gives an explicit smaller seed for a path of three hubs. [Companion affine padding construction, #3754](https://github.com/Okidoki9903/unsolved-science/pull/3754)

**Proof.** Append a Langford pairing of defect $r+1$ and order $n-r$, ordinary for $n\equiv0,1$ and hooked for $n\equiv2,3\pmod4$. The ordinary case uses slots $[1,2(n-r)]$ and the hooked case omits $2(n-r)$ and includes $2(n-r)+1$. Simpson's size condition is met by $n-r\ge2r+1$. If $r\equiv0\pmod4$, the defect is odd and $n-r\equiv n\pmod4$. If $r\equiv1\pmod4$, the defect is even and $n-r\equiv n-1\pmod4$, giving the required residues $3,0$ for ordinary and $1,2$ for hooked. Translate the positions by $2r$. The resulting outer positions are $p\in[2r+1,2n-1]\cup\{2n+\epsilon\}$, with $\epsilon=0,1$ in the ordinary and hooked cases. On each pair $p,q$ put a new triangle $(0,n+p,n+q)$. The new opposite edges give $[r+1,n]$ and the new radial edges supply exactly the omitted high differences. [Simpson (1983)](https://www.sciencedirect.com/science/article/pii/0012365X83900080) · [Dyer et al., Theorem 2.2](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=7)

Put $s=2n-d$, $k=n-d$, and $H=n+s$. The position $s$ occurs in precisely one new triangle, which will stay at the old hub and be the bridge. Keep fixed every new triangle having some position at least $s-L$. There are at most $d+L+1$ such triangles. Every free position $q$ reflects to $H-(n+q)=s-q>L$. Every position of a fixed triangle is at least $s-L-n=k-L$. Because new positions begin at $2r+1>L$, a fixed new triangle cannot collide with any reflected endpoint by the mixed collision rule $p+q=k$.

Build the conflict graph on the $N$ remaining new triangles by joining distinct triangles with positions that sum to $k$. There are $N\ge k-r-L-1$ vertices and at most $E\le k/2-2r-1$ edges, because the smaller member of an unequal complementary pair is in $[2r+1,k/2-1]$. The size assumption ensures the stated upper bound is nonnegative.

A reflected endpoint can meet a high core label $n+u$ only at $q=k-u$. Mark its triangle if it is free. Thus at most $|U|$ components must stay fixed. On deleting a marked component of $t$ vertices we remove at least $t-1$ edges, so $N-2E$ decreases by at most one. Initially $N-2E\ge3r-L+1$, so the remaining graph has strictly fewer edges than half its vertex count. Also, the total size of the removed components is at most $E+|U|$. The surviving vertex count is at least

$$
N-E-|U|\ \ge\ k/2+r-L-|U|.
$$

To see why a graph with fewer than half as many edges as vertices has a union of components of each possible size, let $s_0$ be its number of isolated vertices and let $t_i\ge2$ be its other component sizes. Each such component has at least $t_i-1$ edges. Twice the edge count is less than the vertex count, so $\sum_i(t_i-2)<s_0$. In particular the isolated vertices realize all sizes from 0 to $s_0$, and each additional component has size at most $s_0+1$. Adjoining the components one at a time preserves a full interval of attainable sizes. [Companion two-hub proof, #3756](https://github.com/Okidoki9903/unsolved-science/pull/3756)

Choose a surviving union with exactly $b$ triangles and replace each of its labels $x$ by $H-x$. The reflected outer labels are distinct, greater than $L$ and less than $H$. Our fixed and marked triangle rules and the component choice keep them disjoint from all unmoved labels. The original label $H$ occurs only on the retained bridge. Reflection preserves every edge difference. This proves the extension.

## Three cut vertices, all with growing loads

Consider a path of three cut vertices $C,O,H$. Use two distinct triangles for its two links. Add $c$ bare triangles at $C$, $a$ at $O$ and $b$ at $H$, with $b,c\ge1$. Then $n=a+b+c+2$. Let $r$ be the least integer at least $c+1$ congruent to 0 or 1 modulo four and set $h=r-c-1\in\{0,1,2\}$. Provided $n\ge4r+4$, the Rosa labelling exists whenever

$$
b\le (n-d)/2-r-2h.
$$

To make the core take an ordinary Skolem pairing of order $r$ with outer labels $n+1,\ldots,n+2r$. Choose $c+1$ of its triangles including the one containing $n+2r$ and reflect these around $(n+2r)/2$. The shared vertex of the reflected triangles has label $n+2r$ and is $C$. One of these triangles contains zero and links $C$ to $O$. The other $c$ are bare at $C$. Each of the remaining $h$ core triangles is bare at $O=0$. For $h=0$ one may still use the label zero as the root. The reflected outer labels are distinct and lie in $[0,2r-1]$, while the untouched outer labels and $C$ are high. Thus $L=2r-1$ and $|U|=1+2h$. The bound $L+|U|=2r+2h\le3r$ holds because $r\ge2h$ (for $c\ge1$ the only small case with $h=2$ has $r=4$). The core supplies the required difference sets by reflection. The general extension now gives the two link triangles, $b$ petals at $H$ and $h+(n-r-1-b)=a$ at $O$.

In particular the whole family $(a,b,c)=(2t+14,t,t)$, $t\ge1$, satisfies both inequalities. Indeed $n=4t+16$, $r=t+1+h\le t+3$ and $d=0$. More generally $a\ge b+c+6h+d$ is exactly the displayed inequality for $b$. This gives regions with three growing loads and regions where the two larger loads differ by a bounded amount for fixed $c$. The replay checks 58 literal label lists across 13 choices of $(c,n)$, covering all four order residues. [Path replay](check.py)

## Three hubs on the same triangle

Let $r\equiv0,1\pmod4$ be positive and $n=3r+1$. On one central triangle, attach $3r-b-c$ bare triangles at the first vertex, $b$ at the second and $c$ at the third. If $0\le c\le r$ and $0\le b\le r-\lfloor c^2/r\rfloor$, this graph is graceful. For example all three loads in $(2r,r/2,r/2)$ grow without bound with $r=4,8,12,\ldots$.

Take an ordinary Skolem pairing on the positions $[1,2r]$, and append these $2r+1$ pairs on $[2r+1,2n]$:

$$
(n,2n),\qquad A_j=(n+j,2n-j),\qquad B_j=(n-j,n+r+j),\qquad 1\le j\le r.
$$

Their positions are distinct. In order, the five groups of positions are the lower ends of $B_j$, the single position $n$, the lower ends of $A_j$, the upper ends of $B_j$ and the upper ends of $A_j$ followed by $2n$. They partition the required interval. The differences from $A_j$ are $n-2j$, those from $B_j$ are $r+2j$, and the bridge difference is $n$. They give each integer in $[r+1,n]$ precisely once. Consequently all prefix and suffix blocks $(0,n+p,n+q)$ together have the windmill spectrum $[1,3n]$.

Use the triangle from $(n,2n)$ as the central block, with labels $0,2n,3n$. Choose $c$ prefix triangles to move to $2n$ by reflection. Their outer vertex labels $n-u$ lie in $[n-2r,n-1]$, while the other prefix labels are $n+u$, with $1\le u\le 2r$. Mark the two positions $u$ of each moved prefix triangle. If a suffix block at positions $(p,q)$ moves to $3n$, its outer labels become $2n-p,2n-q$. Since each suffix position exceeds $2r$, no two new suffix positions sum to $n=3r+1$. Moved outer suffix labels therefore cannot collide with stationary outer suffix labels. The only possible obstacles are the prefix labels.

For $A_j$ the proposed outside labels are $n-j$ and $j$. The latter is below the smallest prefix label. Thus $A_j$ can move exactly when $j$ is unmarked. For $B_j$ the proposed outside labels are $n+j$ and $n-r-j$. Thus $B_j$ can move exactly when $j$ is marked and $r+j$ is unmarked. Across the two blocks indexed by $j$, exactly one is eligible unless both $j$ and $r+j$ are marked, in which case neither is eligible. All eligible blocks may be moved independently. The three hub labels occur only where specified, since every proposed outside vertex label is positive and smaller than $2n$.

Let $X$ count the pairs $(j,r+j)$ with both positions marked. If $c$ prefix triangles are chosen uniformly from the $r$ triangles, exactly one of these pairs belongs to one triangle: it is the pair with Skolem difference $r$. The other $r-1$ pairs each have two distinct owners. For $r>1$ this gives

$$
\mathbb E X=\frac{c}{r}+(r-1)\frac{c(c-1)}{r(r-1)}=\frac{c^2}{r}.
$$

For $r=1$ the same identity follows directly for $c=0,1$. Some choice has $X\le\lfloor c^2/r\rfloor$. Its $r-X$ eligible suffix triangles allow every stated value of $b$. With any chosen prefix, the weaker bound $X\le c$ follows at once from the $2c$ marked slots, and is sufficient for the displayed infinite family.

**Exact choice for a given prefix.** On the $r$ prefix triangles put an edge between the owners of $j$ and $r+j$ for each $1\le j\le r$. This multigraph is 2-regular, counting a loop twice, because each triangle owns two slots. There is exactly one loop, from the triangle of difference $r$. The components are cycles with lengths one, two or greater. If there are $o$ odd cycles, write $A=(r-o)/2$. The smallest possible number of edges internal to a set of $c$ chosen vertices is

$$
X_{\min}=\max(0,c-A,2c-r).
$$

Indeed a cycle of length $l$ allows $\lfloor l/2\rfloor$ independent vertices by alternating around it. Adding one more on each odd cycle introduces one internal edge there, including a loop for $l=1$. Every further addition may be made with marginal cost two, since outside vertices are then mutually nonadjacent. This realizes the formula. Conversely independence number $A$ bounds $c-X$, since deleting one endpoint of each internal edge gives an independent subset. The degree sum gives $X\ge2c-r$. The formula also covers a pair of parallel edges. In particular $o\le 1+\lfloor(r-1)/3\rfloor$ because every other odd cycle has length at least three. For the chosen prefix the precise bound for this restricted reflection construction is $b\le r-X_{\min}$.

**Padding at all residues.** The same construction is a seed that can be used for every final order $N\ge3n+1$. Replace each original $n+p$ by $N+p$, move the chosen prefixes to $N+n$ and the chosen suffixes to $N+2n$. The labels of moved outer vertices, $n-u$ and $2n-p$, are unchanged, and their mutual disjointness was already verified. All unchanged high vertex indices are distinct, and all low labels are at most $2n<N$. The old edge differences are now $[1,n]\cup(N+[1,2n])$. Complete the spectrum by appending the ordinary or hooked Langford pairing at root zero on the $N-n$ new vanes. The size and congruence conditions are the same as in the extension above, with $n$ in place of the ordinary core order $r$. This keeps the fan loads $b,c$ and raises the first load to $N-b-c-1$. In particular for any positive $b,c$, choose the least ordinary $r\ge b+c$, which is at most $b+c+2$. Since $\lfloor c^2/r\rfloor\le c$, the seed is available, and $N\ge9r+4$ suffices.

The replay checks 618 literal label lists at prefix orders 1, 4, 5, 8, 9 and 12, both before padding and at the first permitted padding order. It also checks 54 further lists at prefix order 4 for the other three final residues, including hooked padding. Each check reconstructs vertex counts, the three hub multiplicities, the central triangle and the complete integer edge spectrum. [Central replay](central.py)
