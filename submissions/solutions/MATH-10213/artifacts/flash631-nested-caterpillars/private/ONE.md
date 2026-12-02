# Private-vertex pendants at every order 4m+1

Take a pure triangular snake on $4m$ blocks and attach one new triangle at a vertex private to any prescribed block, with $m\ge1$. The resulting graph admits a graceful labeling and has maximum degree four. Interior attachment creates one triangle with three cut vertices.

The construction uses reversed Bang pairs. It differs from the [proof for order $4m$](ZERO.md) in its choice of endpoint direction and in how it selects the withheld row. The large-order proof uses a finite schedule of affine formulas and exact integer arithmetic to rule out label collisions. Small orders use a finite search whose positive witnesses are verified directly. [Skolem, 1957, Theorem 2](https://doi.org/10.7146/math.scand.a-10490)

## The core and pendant

Use the ordinary Skolem pairing of order $4m+1$, reversing the positions in Bang's construction. In increasing order of the original smaller position $p$, a row has width $12m+4-p$ and gap $g$ as follows.

| Original position $p$ | Gap $g$ |
|---|---:|
| $1\le p\le m$ | $4m+1-2p$ |
| $p=m+1$ | $1$ |
| $m+3\le p\le2m$ | $4m+3-2p$ |
| $p=2m+1$ | $4m+1$ |
| $p=2m+2$ | $2m-1$ |
| $4m+2\le p\le6m+1$ | $12m+4-2p$ |

Hold back the row numbered $d$ from the bottom, with $0\le d\le4$. Its width and gap are $w=6m+3+d$ and $g=2+2d$. On the other rows start with $[0,12m+3]$ and move inward alternately starting on the right, choosing the new interval width as prescribed. The shortened sequence is the old snake, and each of its triangles uses a private label $p'=L+g$ or $q'=R-g$.

The rows other than the early regular rows get fixed private sides. For the unit row, choose the label one unit inward on the side of the next double drop. That is $L+g$ for odd $m$ and $R-g$ for even $m$. At gap $4m+1$ use $L+g$. At gap $2m-1$ normally use $L+g$ for even $m$ and $R-g$ for odd $m$. The schedule may invert this last choice. Every late row normally uses $R-g$. A special schedule row with $m\equiv2\pmod6$ and attachment distance $m$ changes the late row numbered $j=2(m-2)/6$ within the late run to its left option.

At the host row, use either private option as the pendant anchor. Take one of the triples $(0,g,w)$ or $(0,w-g,w)$ for the held-back shape and translate it so a selected vertex coincides with the anchor. This determines the other two pendant labels. All regular early rows other than the host then take their left option if available among the remaining labels, and their right option otherwise.

## Exact schedule and collision tests

For each $m_0=120,\ldots,125$, write $m=m_0+6t$ with $t\ge0$. The attachment site is the smaller distance from either end, an integer in $[0,2m-1]$. The 77 schedule rows partition these distances separately by parity, using affine interval bounds in $t$. A row gives $d$, whether to invert the fixed side at gap $2m-1$, which end to count from, and the anchor/translation choice. The slopes and intercepts can be checked directly for consecutive endpoints, the correct parity, and coverage up to $2m-1$. [Affine schedule](odd-schedule.json)

Here are the closed endpoint formulas verified by the arithmetic checker. Let $i$ denote the row index in the list before withholding a row, and $e=m\bmod2$. Up to the middle row at $i=2m$, let $b=\mathbf{1}_{i>m}$. Then

$$L=\lfloor i/2\rfloor+eb,\qquad R=12m+3-\lceil i/2\rceil-(1-e)b.$$

In the late run let $j=i-2m-1$ and $J=2m-1-d$ be the omitted index. Before $J$ the endpoints are

$$L=m+e+\lceil j/2\rceil,\qquad R=9m+2+e-\lfloor j/2\rfloor.$$

After $J$ they are

$$L=m+e+\lfloor j/2\rfloor+c,\qquad R=9m+2+e-\lceil j/2\rceil+c,$$

where $c=1$ for even $d$ and $c=0$ for odd $d$. The index in the shortened list is $i$ before the omitted row and $i-1$ after it. These formulas account for the extra unit of endpoint movement on the consecutive width following each omission or explicit gap.

For each used layout, the checker asks for a counterexample to the exact prescribed widths and bounds, alternating endpoint directions, injectivity of the fixed private labels, or mutual disjointness of the two-option sets of different regular early rows. For each schedule row it asks for a counterexample to either of the following.

1. The pendant's three labels are in range and avoid all endpoints and all other fixed privates.
2. Every regular early row other than the host has an available option after reserving the endpoints, fixed privates and three pendant labels.

To encode the second counterexample, introduce one row index witnessing a reservation for each of the two candidate labels. All variables and constraints lie in integer linear arithmetic with constant division. There is no enumeration limit on $t$ in these queries. The finite constraints comprise 250 counterexample queries, all unsatisfiable in the exact Z3 replay. Since the regular early candidate sets are pairwise disjoint, availability gives injectivity simply by choosing one available value from each set. [Arithmetic checker](odd-proof.py) · [Query results](../verification.json)

Strict alternating nesting gives a pure block path on the core. The pendant touches its chosen private label only. The withheld differences and all core differences are $g,w-g,w$ per pair and they exhaust $[1,3(4m+1)]$. This proves the all-site theorem for every $m\ge120$.

## Finite closure and replay

For $1\le m<120$, the literal search takes the same reversed pairing when $m\ge2$, or a direct order-five pairing when $m=1$. It varies the withheld row, the first endpoint direction and a permissible translation of the initial frame. Each test reduces the private choices to a bipartite matching after reserving the pendant's two new labels and its host label. Every successful match is checked against the exact edge spectrum, the pendant site and all block incidences. The literal replay also tests the affine constructions at larger orders. [Literal checker](odd-verify.py) · [Literal record](../verification.json)

Run `python -I -B odd-verify.py` with the Python standard library. Run `python -I -B odd-proof.py` with z3-solver 4.13.3 to check the all-order arithmetic claims.
