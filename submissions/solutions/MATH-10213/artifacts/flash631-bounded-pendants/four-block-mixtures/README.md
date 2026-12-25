# Bouquets of one-, two- and four-triangle paths

A branch starts at the common hub, a private vertex of its first triangle before the branches are joined. Its successive triangles form a path. Consecutive triangles meet at one vertex, nonconsecutive triangles are disjoint, and the two joints in an interior triangle are distinct. Different branches meet only at the hub.

**Theorem.** Take $a$ one-triangle branches, $s$ two-triangle branches and $q$ four-triangle branches, with $n=a+2s+4q>0$. If $2q≤a+2s$, the graph has a Rosa labeling with the hub at zero. At each fixed $n$, all these graphs use one partition of the edge differences into triangle triples.

When $n$ is 0 or 1 modulo 4, the vertex labels lie in $[0,3n]$ and each difference $1,…,3n$ occurs exactly once. At the other two residues the strict near-graceful spectrum is $1,…,3n-1,3n+1$, and the vertex labels also omit $3n$. All positive vertex labels belong to the corresponding edge spectrum. Ordinary gracefulness is impossible at the latter two residues. Every vertex has even degree, so the sum of edge differences must be even, whereas the sum of $1,…,3n$ is odd.

For example, for every $j≥1$ one can take $j$ two-triangle paths and $j$ four-triangle paths. The $6j$ triangles give ordinary gracefulness when $j$ is even and strict near-gracefulness when $j$ is odd. Both the number of four-triangle paths and the number of triangles away from the common hub grow with $j$.

## Ruler groups

For $n≥68$, write $n=12L+T$ using the following cap size $T$ in its residue modulo 12. Then $L≥5$. Set $m=6L$ and $K=2m+4+g$.

| $n$ mod 12 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $T$ | 12 | 13 | 14 | 15 | 16 | 5 | 18 | 19 | 8 | 9 | 10 | 11 |
| $g$ | 7 | 9 | 9 | 11 | 11 | 1 | 13 | 13 | 5 | 5 | 5 | 7 |

Use $L$ four-mark rulers whose positive differences partition $[3,6L+2]$. Such rulers exist for every $L≥5$. If the successive gaps in one ruler are $A,B,C$, its six differences are $A,B,C,A+B,B+C,A+B+C$. For each difference $x$ take the six marks $x,K-x,K+x,2K-x,2K+x,3K-x$. Since $K>2(m+2)$, their layer intervals are disjoint. Within a layer each mark specifies its ruler difference and hence its ruler. The cap consists of the $3T$ remaining members of the required spectrum. Every group also admits the hub mark zero. [Liu, Feng, Wang and Zhang, Theorem 1.6](https://arxiv.org/pdf/2510.20446#page=4) · [Earlier six-band construction](../mixed-windmills/README.md)

A profile is specified by its number $s$ of two-block branches and $q$ of four-block branches. The rest are bare. On the fixed partition for a regular twelve-triangle group, the certificates give the following choices.

| Four-block branches $q$ | Possible counts $s$ of two-block branches |
|---:|---|
| 0 | 0 through 6 |
| 1 | 0 through 4 |
| 2 | 0 or 2 |

Each cap of size $T$ supports **every** pair $s,q≥0$ with $2s+4q≤T$, on one fixed partition. The certificate gives the three vertex indices of each triangle. For a regular ruler the verifier subtracts coefficients of $(K,A,B,C)$ on each edge. For a cap it subtracts coefficients of $(m,1)$. In each subtraction exactly one sign equals a prescribed positive mark. This verifies the local edge identities for all permissible parameters. The cap formulas, their ordering, and every partition are recorded in the portable replay. [Checker](check.py) · [Certificates](certificates.json.gz)

## Allocating the branches

Write $Q=2L+⌊T/4⌋$. The large-order construction proves the stronger range **$q≤Q$ for every feasible count $s$**.


Give the cap $c=\max(0,q-2L)$ four-block branches. Distribute the remaining $q-c$ among the regular groups, assigning up to two to each. A group with two has short-branch counts $0,2$. A group with fewer has an entire integer interval of available short-branch counts starting at zero. The cap also has an entire interval, from zero through $⌊(T-4c)/2⌋$. The sum of all upper endpoints is $⌊(n-4q)/2⌋$ because every regular group has even capacity.

If $q<Q$, the cap interval contains 0 and 1. Adding this interval to any number of choices $0,2$ fills every integer through their combined upper endpoint. The same argument works at $q=Q$ if $T$ is 2 or 3 modulo 4. For the other two residues at $q=Q$, choosing 0 or 2 in each regular group reaches each even total. For an odd total $s$ at this last boundary, use the joint certificate on one ruler and the cap. For each affected $T=5,8,9,12,13,16$, this group gives $2+⌊T/4⌋$ long branches and one two-block branch, using exactly the same difference triples as the separate groups. Give two short branches to $(s-1)/2$ of the remaining $L-1$ saturated regular groups and zero short branches to the others. This is feasible since $1≤s≤2L-1$ here. All these groups share only zero, so their union gives exactly the requested graph. Their fixed difference partitions give one global partition for this order throughout the stated range.

Finally, $2q≤a+2s$ is equivalent to $q≤⌊n/6⌋$. For every cap in the table, $⌊T/4⌋-⌊T/6⌋≥1$, hence $⌊n/6⌋<Q$. This proves the large-order part of the theorem.

## Density limit for the formal alphabet

The coefficient $1/6$ has a matching upper bound for this particular formal alphabet. To test a proposed guarantee for every feasible short-branch count at fixed $n,q$, choose $a=n\bmod 2$ and $s=(n-4q-a)/2$. Exactly $H=a+s+q=\lceil n/2\rceil-q$ triangles meet the hub. Every other vertex lies in at most two triangles. The formal two-vertex bound forces at least $4L$ triangles to meet one of two distinguished vertices. For $L\ge5$ at least one of these vertices must be the hub, so $4L\le H+2$. Hence $q\le\lceil n/2\rceil-4L+2=n/6+O(1)$, since $n=12L+T$ and $T\le19$. Its proof uses identities between formal coefficients. Other alphabets and additional equalities for specific numerical rulers lie outside this bound. [Proof of the formal bound](../small-branches/two-vertex-bound/README.md)

## Finite proof and replay

For $1≤n≤67$, the archive records literal labelings. There is one fixed Skolem or hooked Skolem partition at each order. For an increasing difference triple $(d,e,d+e)$, an unsigned 16-bit code $2x+f$ gives vertex labels $(x,x+d,x+d+e)$ for $f=0$, or $(x,x+e,x+d+e)$ for $f=1$. The verifier recovers every graph directly from those labels and checks the vertex range, the individual difference triples, and the full spectrum. At all 67 finite orders this proves the stronger statement for **every** feasible $(a,s,q)$, even when the four-triangle arms make up the entire graph.

Run `python -I -B check.py` in this directory with the standard Python library. In addition to the finite proof and the coefficient checks, the replay assembles every profile claimed at the smallest ruler count $L=5$ for each cap. There are twelve boundary orders, from 65 through 79 with the cap sizes in the displayed table. The general theorem uses the published ruler-existence theorem, the symbolic group identities, and the allocation proof. [Expected output](replay.json)

For one or two four-block paths, Moulton's triangular-snake theorem already gives gracefulness after the hub is forgotten. Dyer, Payne, Shalaby and Wicks prove the corresponding results for Dutch windmills with two pendant triangles. Alkasasbeh, Dyer and Shalaby cover three pendants and some four-pendant configurations at large orders. These published windmill results do not supply the equal two- and four-block family at arbitrary $j$. The previous construction with at most three triangles per hub branch covers $q=0$. No priority claim is made here. [Moulton (1989)](https://combinatorialpress.com/ars/vol28/) · [Dyer et al. (2012)](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf) · [Alkasasbeh et al. (2025)](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf)
