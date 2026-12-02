# All central fan loads at orders congruent to one modulo three

Let $n=3r+1$. On the three vertices of one triangle put $a,b,c$ bare triangles, where $a+b+c=3r$ and $a\ge b\ge c\ge0$. Every such graph has the labeling prescribed by Rosa. If $c=r$, the three loads are equal and the equal-load proofs apply, including the single triangle at $r=0$. In the following let $c<r$. [Equal graceful](../equal/README.md) · [Equal near-graceful](../equal/NEAR.md)

## Ordinary orders

Take $r\equiv0,1\pmod4$. The resulting order satisfies $n\equiv1,4\pmod{12}$.

Use the positions $1,\ldots,4r+2$ for a Langford pairing of differences $r+1,\ldots,3r+1$. On the remaining $2r$ positions place an order-$r$ Skolem pairing ending in its pair of difference 1. For $r\ge4$, use the ordinary Langford theorem with defect 2 and order $r-1\equiv0,3\pmod4$, then append the pair of difference 1. The defect-2 threshold is $r-1\ge3$. At $r=1$ use the pair of difference 1 alone. The two blocks concatenate to an ordinary order-$n$ Skolem pairing. Give each pair its usual triangle $(0,n+p,n+q)$. The final pair supplies the central triangle $(0,3n-1,3n)$. [Simpson (1983)](https://www.sciencedirect.com/science/article/pii/0012365X83900080)

Choose $c$ of the other $r-1$ suffix triangles and reflect them around $(3n-1)/2$, centering them at $3n-1$. The $2r+1$ triangles of the initial Langford block may stay at 0 or reflect around $3n/2$ to move to $3n$. A collision between a stationary and a moved bulk endpoint can occur exactly at complementary positions $p+q=n$. Thus a union of components in the graph joining owners of complementary positions may be moved freely. Between bulk and suffix no mixed collision is possible. A stationary suffix endpoint lies at $n+q$ with $q\ge4r+3>n$. A moved suffix endpoint is positive and at most $2n-1-(4r+3)=2r-2$. A moved bulk endpoint is at least $2n-(4r+2)=2r$, and a stationary bulk endpoint exceeds $n$. These bounds also prove that suffix reflections do not meet either hub except at the prescribed center.

Index the bulk triangles by their smaller slot $x=1,\ldots,2r+1$. In both versions of the extremal pairing, all edges coming from two smaller slots join $x$ and $n-x$ on $r\le x\le2r+1$. Two larger slots never sum to $n$.

* For the reversed pairing the larger slot is $n+1-x$ for $1\le x\le r$, and $5r+3-x$ otherwise. The first group contributes edges $x\sim x-1$ for $x=2,\ldots,r$. Thus $1,\ldots,r,2r+1$ form one component. The remaining $r$ smaller slots, $r+1,\ldots,2r$, form pairs under $x\mapsto n-x$, with one singleton if $r$ is odd. When $r$ is odd the singleton and $(r-1)/2$ components of size two realize $[0,r]$. The component of size $r+1$ then supplies $[r+1,2r+1]$ as well.
* For the forward pairing the larger slot is $n+2-x$ for $1\le x\le r+1$, and $5r+4-x$ otherwise. This gives edges $x\sim x-2$ for $3\le x\le r+1$. Assume $r$ is even. The two chains on alternating smaller slots terminate at $r,r+1$, and their respective partners $2r+1,2r$ extend each by one. The component sizes are therefore $r/2+1$, $r/2+2$, and $r/2-1$ copies of 2 from the remaining smaller slots. If $4\mid r$, the second long component has even size; the size-two components alone cover all even integers from zero to $r-2$. Including this even component covers every even size through $3r/2$, because $r/2+2\le r$ for $r\ge4$. Adding the odd component of size $r/2+1$ also gives every odd size from $r/2+1$ through $3r/2$.

In each formula the larger slots fill $[2r+2,4r+2]$ once and their differences with $x$ fill $[r+1,3r+1]$ once. The forward first group gives $3r+3-2x$ and its second group gives $5r+4-2x$ in the two opposite parities. Reversing all slot positions gives the other pairing. The paired rows are the extremal Langford pattern used by Bubear and Hall. [Bubear and Hall, Theorem 3.6](https://bica.the-ica.org/Volumes/84/Reprints/BICA2018-24-Main-Reprint.pdf#page=10)

Since $b\le3r/2$, these intervals suffice unless $4\mid r$ and $b$ is odd and less than $r/2+1$. In that case move one noncentral suffix triangle to $3n$. An outer slot $q$ of this chosen triangle could collide with a suffix triangle moved to $3n-1$ only if the latter contains slot $q-1$. Thus exclude from the smaller-hub choices this triangle and the at most two owners of its preceding slots, as well as the bridge. There remain at least $r-4$ suffix triangles to choose from. This suffices for $r\ge8$, since $c\le b\le r/2$. The single large-hub suffix triangle also cannot meet the bulk: both sums with a stationary endpoint and equal positions of two large-hub moved endpoints are excluded by the disjoint slot ranges. All other suffix endpoints at the original hub are too large to cause a mixed collision. Move $b-1$ bulk triangles, which is an available even size.

At $r=4$ the exceptional small odd value is $b=1$, so $c=0$ or $1$. On the suffix's local eight positions take $(1,5),(3,6),(2,4),(7,8)$. Move $(1,5)$ to the larger hub. When $c=1$ move $(3,6)$ to the smaller hub, since neither of its slots is the predecessor of a slot in $(1,5)$. At $r=1$, the reversed bulk components have sizes 1 and 2, which cover both possible values $b=0,1$ when $c=0$. This completes the construction.

## Hooked orders

Take $r\equiv2,3\pmod4$, so $n\equiv7,10\pmod{12}$. Use the same reversed bulk and append an order-$r$ hooked suffix with terminal pair $(2r-1,2r+1)$ in local coordinates. Its difference is 2. For $r\ge7$ use $(1,2)$ and an ordinary Langford pairing of defect 3 and order $r-2$ on local positions $3,\ldots,2r-2$ alongside this pair. The Langford order satisfies $r-2\equiv0,1\pmod4$ and $r-2\ge5$. At the smaller hooked orders, retain the same terminal pair and use the following other pairs. [Simpson (1983)](https://www.sciencedirect.com/science/article/pii/0012365X83900080)

| $r$ | Other pairs |
|---:|---|
| 2 | $(1,2)$ |
| 3 | $(1,4),(2,3)$ |
| 6 | $(1,7),(4,9),(5,8),(2,3),(6,10)$ |

The resulting order-$n$ Skolem pairing omits position $2n$ and includes $2n+1$. Thus the windmill edge spectrum, which every reflection preserves, is $[1,3n-1]\cup\{3n+1\}$. The terminal triangle has labels $0,3n-1,3n+1$. Move $c\le r-1$ nonterminal suffix triangles to the hub $3n-1$. Their moved outer labels lie in $[1,2r-2]$. Bulk triangles moved to $3n+1$ have outer labels at least $2n+1-(4r+2)=2r+1$ and at most $2n$. The stationary bulk and suffix intervals are disjoint, the stationary bulk labels exceed the moved suffix labels, and the stationary suffix labels exceed the moved bulk labels. As in the ordinary case, the two additional hub labels occur only at their prescribed incidences.

For a moved bulk endpoint to meet a stationary bulk endpoint, their positions must sum to $n+1=3r+2$. In the reversed row indexed by $1\le x\le r$, the larger position $n+1-x$ has its own smaller position as complement. All the other larger positions are at least $n+1$. Hence the first $r$ bulk triangles are singletons, and the other component sizes are at most two, from the smaller-position pairs $x,n+1-x$ in $[r+1,2r+1]$. These components and singletons have unions realizing every size from 0 through $2r+1$. Move one such union of size $b$. This proves the hooked construction for every $c<r$, including zero loads.

## Replay

The literal replay checks 2,465 positive unequal profiles and 362 profiles with a zero load at all $r=1,\ldots,21$. It constructs each labeled graph, checks its prescribed fan loads and tests the full integer edge spectrum. [Replay](central_all.py)
