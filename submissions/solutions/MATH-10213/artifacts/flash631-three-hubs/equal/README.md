# Graceful and near-graceful labelings for three equally loaded vertices of a triangle

Let $G_t$ consist of a central triangle with $t$ additional triangles at each of its three vertices. Each additional triangle has two private vertices. In corona notation this is $C_3\odot(tK_2)$. It has $9t+3$ edges and $6t+3$ vertices.

**Theorem.** $G_t$ is graceful if and only if $t\equiv0,1\pmod4$. For these parameters its central triangle can have labels $0,1,9t+3$. For $t\equiv2,3\pmod4$ it has a near-graceful labeling with every edge difference from $1$ through $9t+2$ and the final difference $9t+4$. Together the two constructions prove Rosa's conjectured labels for this entire family. [Near-graceful construction](NEAR.md)

Indeed, the sum of the three absolute differences in any triangle is even. The triangles partition the edges, so a graceful labeling requires the sum of $1,\ldots,9t+3$ to be even. This gives the indicated residues. The construction below proves sufficiency. At $t=0$ the graph itself is the triangle labeled $0,1,3$.

## Tripling the edge differences

Start with pairs $(p,q)$ whose positions partition $1,\ldots,2t$ and whose positive gaps $q-p$ run through $1,\ldots,t$. Write $M=9t+3$. For every pair prescribe two permutations $a,b$ of $(-1,0,1)$ such that their three coordinatewise differences $b_j-a_j$ are another permutation of these numbers. Choose three bits $h_j$. At the respective hubs $c_j=0,1,M$ take signs $\sigma_j=+1,+1,-1$ and define

$$X_j=3(t+p)+a_j,\qquad Y_j=3(t+q)+b_j.$$

Attach a vane whose two private labels are $c_j+\sigma_jY_j$ and $c_j+\sigma_j X_j$ when $h_j=0$. When $h_j=1$ use $c_j+\sigma_j(Y_j-X_j)$ as the second label. Both choices give the same three differences $X_j,Y_j,Y_j-X_j$. Over all pairs and hubs, the small differences fill $2,\ldots,3t+1$, and the position differences fill $3t+2,\ldots,9t+1$. The central triangle supplies $1,9t+2,9t+3$. It remains to arrange distinct vertex labels.

## The row assignments

In the following table a minus, a zero and a plus denote $-1,0,1$, respectively. The positions of a triple are in hub order $0,1,M$. Each bit selects the second private label as above.

| Rule | $a$ | $b$ | $h$ |
|---:|:---:|:---:|:---:|
| 5 | $-\;0\;+$ | $-\;+\;0$ | 101 |
| 27 | $-\;+\;0$ | $0\;+\;-$ | 011 |
| 28 | $-\;+\;0$ | $0\;+\;-$ | 100 |
| 29 | $-\;+\;0$ | $0\;+\;-$ | 101 |
| 44 | $0\;-\;+$ | $+\;-\;0$ | 100 |
| 49 | $0\;+\;-$ | $-\;+\;0$ | 001 |
| 50 | $0\;+\;-$ | $-\;+\;0$ | 010 |
| 86 | $+\;0\;-$ | $0\;+\;-$ | 110 |
| 93 | $+\;0\;-$ | $+\;-\;0$ | 101 |

For $m\ge2$ use the following rows. The index $i$ always starts at zero. A negative upper endpoint gives an empty row. The position pairs are from Skolem's construction as displayed in Dyer et al. We grouped one pair with an indexed row in the first class and split out one pair in the second class. The placement rule in each row controls collisions between different fans. [Skolem 1957](https://doi.org/10.7146/math.scand.a-10490) · [Dyer, Payne, Shalaby and Wicks, Tables 1–2](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=8)

| $t$ | $p$ | $q$ | Last $i$ | Rule |
|---|---|---|---:|---:|
| $4m$ | $4m+i$ | $8m-i$ | $2m-1$ | 44 |
| | $2m+1$ | $6m$ | 0 | 5 |
| | $2m$ | $4m-1$ | 0 | 28 |
| | $i+1$ | $4m-2-i$ | $m-2$ | 29 |
| | $m$ | $m+1$ | 0 | 86 |
| | $m+i+2$ | $3m-1-i$ | $m-3$ | 86 |
| $4m+1$ | $4m+i+2$ | $8m-i+2$ | $2m-1$ | 44 |
| | $2m+1$ | $6m+2$ | 0 | 50 |
| | $2m+2$ | $4m+1$ | 0 | 49 |
| | $i+1$ | $4m-i$ | $m-2$ | 93 |
| | $m$ | $3m+1$ | 0 | 27 |
| | $m+1$ | $m+2$ | 0 | 86 |
| | $m+i+3$ | $3m-i$ | $m-3$ | 86 |

The remaining cases $t=1,4,5$ use the explicit lists in the verifier's `small()` function. It forms each labeled graph and checks the vertices and all edges.

## Checking every order

Each position, gap and vertex label in a row is $Am+Bi+C$ for $0\le i\le Um+V$. The verifier first checks the number of pairs. It then proves that the positions are distinct and lie in $[1,2t]$, the gaps are distinct and lie in $[1,t]$, and all vertex labels, including the three hubs, are distinct and lie in $[0,M]$. Thus the edge argument applies to the claimed graph.

To see why the computation covers all $m\ge2$, write $m=b+12k$, with $2\le b\le13$ and $k\ge0$. Every nonzero absolute coefficient $|B|$ here divides 12. Split the index $i$ by its residue modulo $12/|B|$. Each piece is an arithmetic progression of step 12, or a singleton when $B=0$. Its least and greatest elements, and the condition that it is nonempty, are affine in $k$. Two pieces with equal residue intersect precisely when both are nonempty and their endpoint intervals meet. Each of these conditions is one linear inequality in the single nonnegative integer $k$. Taking exact ceilings and floors decides the intersection. Within a piece the nonconstant affine progression has no repetitions. For a constant index coefficient the checker requires a singleton row.

Run `python -I -O -B proof.py` for standard-library verification. Lean checks the bounds and pairwise noncollision directly in the original integer indices $m,i,j$ using `omega`. Run `lean -j1 Arithmetic.lean` to check the committed arithmetic bundle for both spectra. The graph construction and the proof that the rows produce the prescribed edge spectrum are given above. [Verifier](proof.py) · [Lean arithmetic](Arithmetic.lean) · [Independent literal audit](audit.py)

To regenerate the Lean source, run `python -I -O -B proof.py Grace.generated.lean` and `python -I -O -B near.py Near.generated.lean`. The bundle concatenates those files, dropping the second file's first line, `import Std`.

The published Dutch windmill results include all arrangements with at most three pendant triangles and some four-pendant families. From any hub of $G_t$, exactly $2t$ triangles miss that hub. The variable-windmill paper studies one common vertex with several cycle lengths. Neither cited family provides these labelings for unbounded $t$. This comparison is confined to the cited sources. [Alkasasbeh, Dyer and Shalaby, §4](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=22) · [Variable windmills](https://combinatorialpress.com/ars-articles/volume-159/graceful-labellings-of-variable-windmills-using-skolem-type-sequences/)
