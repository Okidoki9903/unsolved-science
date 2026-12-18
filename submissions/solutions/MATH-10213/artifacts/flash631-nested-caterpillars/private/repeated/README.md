# Two triangles attached at the same private vertex

Let $n=4m$ or $4m+1$, with $m\ge1$. Start with a triangular snake on $n-2$ triangles. Choose any vertex of the old snake belonging to just one of its triangles, and attach two triangles at that vertex. The result is graceful. The chosen vertex belongs to three triangles and has degree six. Reflection reduces the prescribed block index to $0\le i\le\lfloor(n-3)/2\rfloor$. The two private vertices of an end block are interchangeable.

Use the Skolem width table of order $n$, keeping all but two rows as the old snake. The withheld rows become the two attached triangles. A row of width $w=n+q$ and gap $g=q-p$ supplies $g,w-g,w$. Either triangle on $\{0,g,w\}$ or $\{0,w-g,w\}$ can be translated so one of its vertices is the common anchor. The other four labels must be fresh. This keeps every edge length from the two omitted rows. [Ordinary width table](../ZERO.md) · [Reversed Bang table](../ONE.md)

## The nested intervals and their tips

Keep the rows in decreasing width and start on $[0,3n]$, moving the right endpoint first and alternating sides. The omitted row indices $a<b$ are at F or later, with the special rows named as in the two tables. Retained row $j$ has original index $j+\mathbf1_{j\ge a}+\mathbf1_{j\ge b-1}$. Its left endpoint starts at $\lfloor j/2\rfloor$. An omission adds an extra unit at step $a$ or $b-1$, charged to the left endpoint only when its move index is even. Other extra units come from the large drop after H and the terminal row at order $4m$, or from the unit-row gap and the large drop at order $4m+1$. In the latter case omitting F moves the large drop from right to left. The retained width determines the right endpoint. Between events the two endpoint sets are contiguous integer intervals, giving a finite rail membership test.

Every regular row admits the private tips $L+g,R-g$. In each of the early and late families the left tips strictly decrease and the right tips strictly increase. Across a width decrease $d$ between successive late rows the short gap falls by at least $2d$. Across the fixed unit row at order $4m+1$ the early gap falls by four while the width falls by three. The first left tip is strictly below the first right tip in each family, so its two streams are disjoint.

For $4m$, the early left tips are at most $4m$, the early right tips at least $8m$, and the late right tips lie in $[5m+1,8m-1]$. For $4m+1$, the analogous early bounds are $4m-1$ and $8m+4$. If F is retained the late right tips lie in $[5m+1,8m+3]$. In these cases a late endpoint shifts by at most one from the same original row without omissions. After $k$ omissions the alternating count changes by $\lfloor(j-k)/2\rfloor-\lfloor j/2\rfloor$, and omitted units add between zero and $k$, where $k\le2$. When F is omitted at order $4m+1$, the late left tips instead lie in $[4m+1,7m+1]$. The first is at most $7m+1$ and the last left endpoint is at least $4m-1$, with gap at least two.

When the large move is right, a right tip in either family avoids both tips of the other. When the large move is left, a left tip has this property. Reserve the common private anchor, four new labels and the fixed special tips. Use a safe-side tip whenever it is available. Failure occurs if reserved labels conflict, some row has both options blocked, or an early and a late row forced to the unsafe side need the same label. The literal checker builds the actual triangles and checks the old path, the common private anchor and all edge lengths. [Integer layout](layout.py) · [Literal construction](literal.py)

## Order and site coverage

For $m\ge64$ the following regular ranges use uniform placements of the two withheld rows. The late range in the first column is reflected back to the canonical site interval. The middle range in the second column excludes the unit row $i=m$.

| Range | Final order $4m$ | Final order $4m+1$ |
|---|---|---|
| Early left anchor | $5\le i\le\lfloor(2m-10)/3\rfloor$ | $5\le i\le\lfloor(2m-12)/3\rfloor$ |
| Early right anchor | $\lceil(2m+4)/3\rceil\le i\le\lfloor(4m-56)/3\rfloor$ | $\lceil(2m+12)/3\rceil\le i\le\lfloor(4m-60)/3\rfloor,\ i\ne m$ |
| Third regular range | $i=2m+1+j,\ 20\le j\le\lfloor(2m-4)/3\rfloor$ | $\lceil(4m+4)/3\rceil\le i\le2m-3$ |

At order $4m$, the central range $2m-23\le i\le2m-2$ has a layout using the terminal row and its predecessor. The verifier confirms ten failures of that layout and checks a replacement for each. For sites outside these ranges the gap tables give an initial order parameter $m_0$, initial site $i_0$, site increment $h$, period $p$ and layout. The layout works at site $i_0+ht$ at order parameter $m_0+pt$ for every integer $t\ge0$. The period is six or twelve. A separate query checks complete coverage up to reflection for each order class. [Order $4m$ gaps](zero-gaps.json) · [Central replacements](zero-middle.json) · [Order $4m+1$ gaps](one-gaps.json)

Run the following from this directory. The unbounded verifier uses Z3 4.13.3. It checks 169 queries at order $4m$ and 263 at order $4m+1$, including respective coverage queries, and checks the ten central replacements. The standard-library finite verifier checks all 3,969 sites up to reflection at the 63 orders divisible by four through 252 and all 4,032 sites at the 63 orders one more than a multiple of four through 253.

    python -I -B verify.py
    python -I -B finite.py

[Verification record](../../verification.json)
