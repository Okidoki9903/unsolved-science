# Nested cacti at orders 4m and 4m+3

There are at least $2^{\lfloor m/2\rfloor}$ distinct graceful triangular cacti at order $4m$ for every $m\ge1$, and at least $2^{\max(0,\lfloor(m-1)/2\rfloor)}$ distinct almost-graceful ones at order $4m+3$ for every $m\ge0$. Every graph has maximum degree at most eight and at least $\lceil(n-1)/3\rceil$ cut vertices at order $n$. The cut vertices induce a path if there are at least two. Order counts triangle blocks. The separate [order 4m+1 proof](ONE.md) uses the same nesting principle.

## The nesting principle

Let $n$ be the order. An ordinary Skolem pairing covers positions $[1,2n]$, and a hooked pairing covers $[1,2n-1]\cup\{2n+1\}$. In both cases the $n$ pairs $(p,q)$ have gaps $g=q-p$ running through $[1,n]$. In decreasing order of $q$, form a triangle on each nested interval of width $w=n+q$. Its three vertex labels are the left and right endpoints $L,R$ and either $L+g$ or $R-g$. The triangle contributes $g,w-g,w$, so the edge spectrum is precisely $[1,3n]$ in the ordinary case and $[1,3n-1]\cup\{3n+1\}$ in the hooked case.

Each new interval shrinks on the left or right, denoted by a letter $L$ or $R$. To obtain a triangular cactus, it suffices that the third labels be pairwise distinct and avoid every endpoint, and that the ranges of the two endpoint sequences be disjoint. Every new triangle then meets the existing union at its retained endpoint and adds two vertices. For a hooked labeling we also check that vertex label $3n$ is omitted.

A maximal run of $\ell$ equal letters retains one endpoint in exactly $\ell+1$ triangles. These endpoints are the cut vertices. Two of them occur in one triangle exactly when the triangle lies between consecutive runs. The path of cut vertices has graph degree sequence $2(\ell+1)$ in run order. When all runs have length at most three, the degree is at most eight and the $n-1$ letters give at least $\lceil(n-1)/3\rceil$ runs. Distinct sequences of run lengths up to reversal give nonisomorphic cacti. The checker also independently canonicalizes the unrooted block–vertex incidence trees.

## Graceful order \(4m\)

For $m\ge2$, use Skolem's original ordinary pairing in decreasing order of the second position. The width and gap table is as follows. [Skolem, 1957, Theorem 2, p. 58](https://www.mscand.dk/article/viewFile/10490/8511#page=2) · [Publisher record](https://doi.org/10.7146/math.scand.a-10490)

| Rows | Width | Gap | Index |
|---|---:|---:|---|
| Initial | $12m-j$ | $4m-2j$ | $j=0,\ldots,2m-1$ |
| First exception | $10m$ | $4m-1$ | |
| Second exception | $8m-1$ | $2m-1$ | |
| Middle, first part | $8m-1-a$ | $4m-1-2a$ | $a=1,\ldots,m-1$ |
| Middle, second part | $7m-1-b$ | $2m-3-2b$ | $b=0,\ldots,m-3$ |
| Final | $5m+1$ | $1$ | |

Start with $[0,12m]$. Choose independently $RLRL$ or $RRLL$ in $\lfloor m/2\rfloor$ groups and append $RL$ for odd $m$. These $2m$ unit steps end at $[m,11m]$ on the first exception. Take one left jump of size $2m+1$, then use $(RL)^{m-2}R$ for the $2m-3$ middle unit steps. This reaches $[4m-1,10m+1]$. The final right jump of size $m+1$ reaches $[4m-1,9m]$.

For an initial row $j$, let $L_j$ count the preceding left steps. Then $L_j\le j/2$ and $L_j+4m-2j$ decreases strictly to $m+1$. Use this third label when it is at most $3m$. Otherwise use $8m+j+L_j$, the right placement. In the latter case $j+L_j\le2j-L_j<m$, so the right placements increase within $[8m,9m-1]$. Use the right placements $7m+1$ and $9m+1$ for the two exceptions. In the middle use $L+g$. The gaps decrease by at least two, the left endpoint increases by at most one per step, and the third labels lie in $[4m+2,7m-2]$. For $m=2$ the middle is a single row with third label $12$. The final third label is $4m$.

These third labels are pairwise distinct. The left endpoints are in $[0,m]\cup[3m+1,4m-1]$, and the right endpoints are at least $10m+1$ before the final right endpoint $9m$. Thus the nesting principle applies. The join of the final initial group to the left jump creates a run of at most three. In every other part of the complete word, including the final $RR$, all runs have length at most two.

For $m\ge3$, the run-length prefix is $(1,1)$ if the first choice is $RLRL$ and $(2,2)$ if it is $RRLL$. The word ends in $LRR$, giving reversed run-length prefix $(2,1)$. So no two allowed words become equal under reversal of their run lengths. For $m=2$ the two run-length sequences are $(1,1,1,2,2)$ and $(2,3,2)$. There are exactly $2^{\lfloor m/2\rfloor}$ inequivalent choices. For $m=1$ the literal order-four graph in the data supplies one graceful example.

For maximum degree six, keep every choice when $m$ is odd, so the final initial group is followed by the fixed $RL$. When $m$ is even, fix the final group at $RLRL$. Then the left jump extends a singleton run and there are $2^{\lfloor m/2\rfloor-1}$ choices for even $m\ge2$.

## Almost-graceful order \(4m+3\)

Use the hooked pairing in Table 15 of Alkasasbeh, Dyer and Howell, again sorted by decreasing second position. The table credits this pairing to Hilton. The two parts of the first run below together form a single sequence of consecutive widths. [Alkasasbeh, Dyer and Howell, 2024, Table 15, p. 128](https://combinatorialpress.com/article/ars/graceful-labellings-of-variable-windmills-using-skolem-type-sequences.pdf#page=20) · [Publisher record](https://doi.org/10.61091/ars159-11) · [Hilton, 1969](https://doi.org/10.7146/math.scand.a-10931)

| Rows | Width | Gap | Index |
|---|---:|---:|---|
| Top | $12m+10$ | $2m+1$ | |
| First run, first part | $12m+8-j$ | $4m+1-2j$ | $0\le j<m$ |
| First run, second part | $12m+8-j$ | $4m-1-2j$ | $m\le j\le2m-2$ |
| First exception | $10m+8$ | $4m+3$ | |
| Second exception | $9m+8$ | $1$ | |
| Final run | $8m+6-j$ | $4m+2-2j$ | $j=0,\ldots,2m$ |

For $m\ge9$, start at $[0,12m+10]$ and take a right step of size two. The $2m-2$ unit steps within the first run use $\lfloor(m-1)/2\rfloor$ independent $RLRL$ or $RRLL$ groups, then one $RL$ if $m-1$ is odd. They end at $[m-1,11m+9]$. Shrink the right endpoint by two to reach the first exception. Shrink the left endpoint by $m$ and then by $m+2$ to start the final run at $[3m+1,11m+7]$. The final $2m$ unit steps are the first $2m$ letters of the repeated word $RLL$.

Use third label $2m+1$ at the top. In the first run use $L+g$ when it is at most $2m-2$, and otherwise use $R-g$. For the former choices $L+g$ decreases and ends at $m+2$, which exceeds all left endpoints of this run. For the latter choices $R-g=8m+7+j+L$ or $8m+9+j+L$, according to the part of the run, so it increases. The bound $L\le j/2$ gives $L+R\le12m+8$. Hence $R-g=(L+R)-(L+g)\le10m+9$ for those right placements. They lie in $[8m+7,10m+9]$.

Use $7m+4$ and $2m$ for the two exceptional rows. In the final run use $L+g$. These labels decrease strictly from $7m+3$ to two more than the final left endpoint, which is the largest of all left endpoints. The first distinct left endpoint after $[0,m-1]$ is $2m-1$, and the next is $3m+1$. The smallest right endpoint is $11m+7-\lceil2m/3\rceil>10m+9$ for $m\ge9$. Thus all third labels avoid every endpoint and one another. The top right endpoint is $12m+10$, and the next is $12m+8$, so the construction skips the required hole $12m+9$.

The only place where a binary group extends a preceding run is the first group, where the opening right step can make a run of length three. The remaining fixed sections and group boundaries have runs of length at most two. For $m\ge3$ the forward run lengths start with $(2,1,1)$ or with $3$. If $3$ does not divide $m$, the last run in the suffix has length one. If $3$ divides $m$, reading its run lengths backward starts with $(2,1,2)$. In either case the reversed sequence cannot equal any permitted forward sequence. The binary choices therefore give $2^{\lfloor(m-1)/2\rfloor}$ different graphs.

For $m\ge7$ one can fix the first group to $RLRL$, so the opening right step creates only a run of length two. This leaves $2^{\lfloor(m-1)/2\rfloor-1}$ graphs of maximum degree at most six.

The replay checks all binary choices at $m=7,8$ with the same formulas, where the coarse endpoint inequality used above can be an equality. The case $m=1$ also works directly and has degree six. For $m=2,\ldots,6$ the data give $1,2,2,4,4$ different graphs of degree at most eight and $1,1,1,2,2$ of degree at most six. Both sets use the same widths with suitable alternative moves and third labels. Each data row lists the endpoint word and the zero-based triangle indices using $R-g$. Every other triangle uses $L+g$. The case $m=0$ is the literal order-three graph in the data.

## Replay

Run `python -I -B check_zero_three.py` from this directory. The checker compares the pairing positions, every literal edge difference, the vertex range and hooked hole, connectivity of the incidence tree, maximum degree, and the unlabelled type counts. The finite small-order evidence is replayed directly. The general formulas are tested on every binary choice through $m=14$ and on fixed-seed choices through $m=257$. [Checker](check_zero_three.py) · [Small-order witnesses](small.json) · [Recorded replay](verification.json)
