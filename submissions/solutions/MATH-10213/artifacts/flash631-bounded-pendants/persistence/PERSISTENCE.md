# Adding triangles at prescribed vertices while keeping every old label

Let a triangular cactus with $n\ge 1$ triangles and $q=3n$ edges be given with a Rosa labeling. Write $o$ for the vertex labeled zero. An ordinary labeling has edge differences $[1,q]$. A strict near-graceful labeling has edge differences $[1,q-1]\cup \{q+1\}$ and uses labels in $[0,q+1]$ except $q$. In each case the vertex labels are distinct. Intervals below contain integers.

**One prescribed attachment.** At any chosen vertex of positive label $b$, attach one new triangle. Attach $K-1$ further triangles at $o$. The resulting graph has a Rosa labeling keeping the given value at **every old vertex** in each of the following cases.

| Input | Explicit value of $K$ | Every larger $K$ from this threshold |
| --- | ---: | ---: |
| Ordinary | $8q+4$ | $26q+13$ |
| Strict near-graceful | $26q+13$ | $80q+40$ |

**Simultaneous attachments.** Prescribe any multiset of positive old labels, with one triangle for each occurrence. Partition it into $J$ groups whose successive labels differ by at least three. Empty groups are allowed.

Set $c=0$ for an ordinary input and $c=2q+1$ for a near input. Define

$$
L=2(q+c)+1,\qquad K_0=c+L(1+3+\cdots+3^J).
$$

With $K=K_0$, or with any $K\ge 3K_0+2q+1$, add the prescribed triangles and place the remaining triangles at $o$, for $K$ new triangles in all. All old labels are retained. At fixed $J,K$, the cases share the same partition of edge differences among the individual triangles. Any set of distinct labels requires at most three groups, by residue modulo three. With maximum multiplicity $M$, the same argument uses at most $3M$ groups. The one-attachment bounds take $J=1$.

The root-only preservation problem predates this construction: see [Alkasasbeh, Dyer and Shalaby, preprint, Theorem 4.3 and its proof](https://arxiv.org/pdf/2006.16396#page=26). Their published paper also uses the two row forms with identical differences; see [the Type (k) construction](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=19). This result addresses prescribed positive sites of an arbitrary supplied seed; it does not claim an exhaustive priority search.

## Pairings for the new edges

Write $H=q+K$. A pair of slots $p<w$ supplies the triangle $(0,H+p,H+w)$ with differences $w-p,H+p,H+w$. We first build a set of $K$ pairs. With ordinary input their gaps must be $[q+1,H]$. With near input the old graph already uses $q+1$ and lacks $q$, so their gaps must be $\{q\}\cup [q+2,H]$.

For a segment with parameter $s$, put $l=2s+1$. Its pairs in local slots are

$$
 (i+1, l+1+(2i\bmod l)),\qquad 0\le i<l .
$$

The left and right slots each form an interval of length $l$. The gap is $l+i$ for $0\le i\le s$ and $i$ for $s<i<l$. Thus the gaps cover $[s+1,3s+1]$. Place $J+1$ such segments consecutively, starting with $s=q+c$ and replacing $s$ by $3s+1$ each time. Their lengths are $L,3L,\ldots,3^JL$. Their gaps cover $[q+c+1,q+K_0]$. Their global slot numbers start at 1.

For near input use one more segment, of length $c=2q+1$. Start with

$$
(i+1, c+1+((2i+1)\bmod c)),\qquad 0\le i<c .
$$

The initial gaps are $[q+1,3q+1]$, by evaluating $i<q$ and $i\ge q$. Replace $(q+1,c+1)$ by $(q+1,c)$, and $(c,2c)$ by $(c+1,2c+1)$. The first gap decreases from $q+1$ to $q$. The second stays $c$. This gives exactly the required gaps $\{q\}\cup [q+2,q+c]$. Its slots are $[1,2c-1]\cup \{2c+1\}$. Put this correction last when $K=K_0$.

For $K>K_0$, write $r=K-K_0$. When $r\ge 2(q+K_0)+1$, Simpson's theorem gives an ordinary or hooked Langford pairing of order $r$ and defect $q+K_0+1$, according to parity. Its gaps are $[q+K_0+1,H]$. Ordinary slots are $[1,2r]$. Hooked slots are $[1,2r-1]\cup \{2r+1\}$. Place this pairing after the regular segments. [Simpson, *Langford sequences: perfect and hooked*, Discrete Mathematics 44 (1983)](https://doi.org/10.1016/0012-365X(83)90008-0)

For near input followed by ordinary padding, append the forward correction after the padding. If both the padding and correction are hooked, reverse the correction in its local interval of width $2c+1$, by $x\mapsto 2c+2-x$, then shift it by $2r-1$ relative to the start of the padding. Its slots become $\{2r\}\cup [2r+2,2r+2c]$, exactly filling the complement of the padding slots in $[1,2(r+c)]$. This also proves that the high edge differences end at $q+3K$ for an ordinary slot set, or skip $q+3K$ and end at $q+3K+1$ for a hooked one. The sum of the three edge differences of any triangle is even. Hence the ordinary output occurs exactly for $n+K\equiv 0,1\bmod 4$, and the near output for $n+K\equiv 2,3\bmod 4$.

## Moving triangles to the prescribed vertices

Assign one group to each boundary between consecutive regular segments. Suppose the left segment has parameter $s$. The right segment has parameter $s'=3s+1$. Let $V$ be the last **global slot** of the left segment. Write the group's labels in increasing order as $b_0,b_1,\ldots$.

For $b_i$ take the left segment row with local left index $s-i$. Its global upper slot is $W=V-2i$, and its gap is $g=3s+1-i$. In the right segment choose the row with local left index $p=b_i-2i-1$. Its global lower slot is $V+1+p=W+b_i$. Its gap is $g'=2s'+1+p$, since $0\le p<s'$. These rows exist because $b_i\ge 1+3i$, the indices $p$ increase strictly, and $b_i\le q+1$. For ordinary input $b_i\le q$. In all cases $i\le s$.

Replace the first row's triangle by

$$
             (b_i, b_i+g, b_i+H+W).
$$

Replace the right segment row's triangle by $(0,g',H+W')$, where $W'$ is its own upper slot. The replacements keep all three edge differences of each individual row. The right segment row frees the **exact** high mark $H+W+b_i$ needed by the first.

The newly used small marks at this boundary are in two separate ranges. The marks $s'+b_i-i$ are strictly increasing in $[s'+1,s'+q+1]$. The marks $2s'+1+p$ are strictly increasing in $[2s'+1,2s'+q+1]$. Both ranges end at or below $3s'+1$, the highest gap of the right segment. The newly used small marks at the next boundary start above $3s'+1$. All these marks exceed the labels of the old graph and are at most $H$. A regular segment serving both boundaries uses left indices $p\le q$ at the incoming one. At the outgoing one its indices are $s'-i>q$, since $s'\ge 3q+1$ and $i\le q/3$. Thus no row is changed twice. The unchanged or retained high marks all have distinct slots above $H$, and the omitted top slot in the hooked case is unused by every vertex.

Each added triangle shares just its parent with the old graph. Its two other vertices are new and used by no further triangle. This proves the claimed shape and the labeling. Different site choices only exchange two realizations of a row's **same** three differences, giving the shared partition.

## A necessary amount of growth

Suppose a Rosa labeling is extended while retaining every old label, and exactly $K>0$ new triangles are added. Put $e=1$ for a near input and $e=0$ otherwise, and define $e'$ for the output in the same way. Relative to the interval $[q+1,q+3K]$, the sum of all new differences changes by $e'-e$. The sum of its $K$ largest differences changes by $e'$, since the change caused by the old hook is below that upper interval. In each triangle its largest difference is the sum of the other two. The sum of the $K$ triangle maxima is therefore half the sum of all new differences, and cannot exceed the sum of the $K$ largest available differences. Substitution gives

$$
             K(K-2q-1)+2(e+e')\ \ge\ 0 .
$$

For $1\le K\le2q$, the quantity $K(2q+1-K)$ is at least $2q\ge6$, whereas $2(e+e')\le4$. Thus **every** such extension needs $K\ge2q+1$, independently of where the new triangles attach.

At $K=2q+1$ an ordinary input gives an ordinary output by the residue of $n+K=7n+1$. Equality in the sum bound forces the largest differences of the new triangles to occupy the top $K$ integers. If each triangle is pendant at an old label $b$, its other two labels exceed $b$, since every new difference exceeds $q\ge b$. Its largest vertex label is therefore its largest difference plus $b$. These $K$ distinct maxima all lie in the same top $K$ integers, so their sum forces every $b=0$. The extremal pairing above with $s=q$ gives an extension attaining $2q+1$ at zero. Consequently, if every new triangle is pendant at an old vertex and at least one attaches at a positive old label, an ordinary input requires at least $2q+2$ new triangles. In particular, adjoining the single requested pendant to the original unpadded shape requires a construction that changes some old label.

## Consequences for prescribed branches

Take any supplied Rosa labeling of a cut-path cactus with arbitrary fan sizes. If zero is a path joint and $b$ is the private tip of any chosen path triangle whose other vertices are joints, the new cut-vertex graph has one triangle with a path at each of its two older joints. The third path has length zero. The example below uses the original joints $0,20,4$ and adds a triangle at label 2 in $(0,20,2)$. It leaves the original fan at 4 untouched. The theorem also permits a private tip on a bare triangle at an interior joint. That move gives a three-way junction in the cut-vertex tree.

More generally, any finite prescribed sequence of triangle attachments to a labeled cactus can be realized with sufficiently many extra bare triangles at its original zero. Process the attachments in their prescribed order. At a nonzero parent use the one-site construction, retaining both new children so later steps can identify them. At zero use the construction with no off-root requests and designate one of its new triangles. At the last step any sufficiently large final root load is possible because every sufficiently large $K$ is allowed. This gives, for example, a third path of arbitrary finite length and any fan loads along it, when enough extra bare triangles at zero are permitted. The quantitative simultaneous theorem is stronger when many attachments are to vertices already present.

The long-spine theorem prescribes a substantial connecting snake, confines interior attachments to its specified interval, and bounds the size of the attached pieces against that snake. Its high-degree version places the groups of extra incident triangles inside the same interval. A bounded spine with a growing fan, such as the example below, does not acquire an arbitrarily long connecting snake. The earlier large-hub theorem already covers the **existence** of labelings for arbitrary fixed cores once $N\ge 378d+94$, where $d$ counts the triangles away from the hub. Its construction chooses new core labels. Here the labels at every old vertex are input data, and for one attachment the explicit ordinary order has just $24n+4$ added triangles. These results leave the case of a prescribed small root load open. [Long spines, MIXED.md](https://github.com/flash631/unsolved-science/blob/1a1357db2bbb67514150dba6678907243a5e1919/submissions/solutions/MATH-10213/artifacts/flash631-three-growing-arms/two-terminal/MIXED.md) · [High-degree joints](https://github.com/flash631/unsolved-science/blob/1a1357db2bbb67514150dba6678907243a5e1919/submissions/solutions/MATH-10213/artifacts/flash631-three-growing-arms/two-terminal/HIGH-DEGREE.md) · [Large-hub theorem](../linear/README.md)

## Literal replay

Run `python -I -B replay.py`. The checks rebuild each edge difference, compare all original labeled rows, and count the added triangles at each old label. The saved example starts with eight triangles and three joints, and finishes at 204 triangles. Its only triangle with three cut vertices is $(0,20,2)$. The replay uses 101 unpadded examples, eight padded examples covering both types of input and padding, 20 subsets checked against common partitions, 100 hook corrections, direct sums for the growth bound at twelve input orders, and three deliberately corrupted inputs or claims. The printed record gives the counts and the literal seed. The hooked padding used in the finite checks has even $s$, pairs the two halves by the inverse of doubling modulo $2s+1$, and inserts one final pair. Simpson's theorem supplies the other large padding orders. [Constructor](persist.py) · [Independent replay](replay.py) · [Record](replay.json) · [Referee report](REFEREE.md) · [Counterexample check](counterexample.py)
