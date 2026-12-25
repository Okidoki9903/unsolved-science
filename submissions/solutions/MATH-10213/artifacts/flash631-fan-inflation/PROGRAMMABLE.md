# Independent fan counts on a specified graceful center

Let a gracefully labeled triangular cactus $G_0$ have $n$ blocks and label set $V_0$. Choose a positive multiple of four $r$ with $9r+4\le n$. In particular one may take $r=4\lfloor(n-4)/36\rfloor$ whenever $n\ge40$. For each $k\ge1$, the cyclewise fan product admits a collection of at least

$$ d=\left\lceil\frac{r+2}{5}\right\rceil $$

distinct nonzero vertices of this **given** $G_0$. Independently at each site one may add any number $6j$ of bare petals, $0\le j\le k$. The root receives all other new petals. With a regular windmill cap their number at the root is $6kn-6\sum j+k$. The total order is $(6k+1)n+k$. The ordinary product gives a graceful labeling for $k\equiv0,1\pmod4$; the standard hooked windmill cap gives the almost-graceful product for $k\equiv2,3\pmod4$.

**Two templates.** Concatenate an ordinary Skolem pairing of order $r$, an extremal ordinary Langford pairing of defect $r+1$ and size $2r+1$, and an ordinary Langford pairing of defect $3r+2$ and size $n-3r-1$. The first two regions may appear in either order without changing the gaps. The third exists because its size is at least $6r+3$; its defect is even and its size is $3$ or $0\bmod4$, as $n\equiv0,1\bmod4$. Every resulting pair $(u,v)$ initially gives a bare root triangle $(0,n+u,n+v)$. These $n$ triangles form a graceful windmill. [Skolem (1957)](https://doi.org/10.7146/math.scand.a-10490) · [Simpson (1983)](https://doi.org/10.1016/0012-365X(83)90008-0)

In either template the $r$ pairs of the Skolem region have positions $(a+P,a+Q)$ with $1\le P<Q\le2r$, where $a=0$ or $4r+2$. For

$$ h\in I_a=[n+a+2r+1,\,2n+a+1] $$

reflect this row to $(h,h-n-a-P,h-n-a-Q)$. The new outside labels are in $[1,n]$. All three differences are unchanged. The label $h$ belongs to an original high slot **outside the entire Skolem region**. Its own root triangle therefore survives whichever subset of these $r$ rows is moved. Every new triangle consequently attaches to the original root windmill at $h$. Its two low labels avoid the root and every original high label.

The intervals $I_0,I_{4r+2}$ overlap and lie in $[0,3n]$. Their union contains $n+2r+3$ integers. The label set $V_0$ misses exactly $n$ integers in that range, since the center has $2n+1$ vertices. At least $2r+3$ central labels lie in the union. One of its two windows therefore offers at least $r+2$ possible sites.

For each small row in turn, select an unused site in that window while keeping all new private labels distinct. One earlier move forbids at most five choices: the old site and at most four equalities between the two current and two earlier private labels. After $j$ moves with $5j<r+2$, a choice remains. Since $r\ge4$, enough distinct rows are available to attain $d$. Any subset of the selected rows now gives a graceful template with parents only at zero and at the corresponding central sites.

In the product, each six-cycle can use a different whole template with the same edge spectrum. Give it the selected moves at exactly those sites that request this cycle. A moved row contributes six petals at its site, and an unmoved row contributes six at zero. For example a site requesting $6j$ petals may be included in the first $j$ cycles, independently of all other sites. The standard hooked cap uses high positions with $2k$ missing, and hence omits vertex label $3k$, as required even if a reflected row introduces label 1.

## Counting decorated snakes as unlabelled graphs

Use an ordinary $n$-block triangular snake as the center, which admits a graceful labeling for $n\equiv0,1\bmod4$. Exclude all vertices of the first two and last two old blocks **before choosing the window**. This costs at most ten vertices in the union of windows. One window thus still contains at least $r-3$ permitted sites, yielding

$$ d_*=\left\lceil\frac{r-3}{5}\right\rceil=d-1 $$

independently programmable sites. The resulting graphs have the same order and include at least

$$ \left\lceil\frac{(k+1)^{d_*}}{2}\right\rceil $$

distinct isomorphism types. [Moulton, *Graceful labelings of triangular snakes*, Ars Combinatoria 28 (1989), 3–13](https://combinatorialpress.com/ars/vol28/) · [Barrientos, statement of Moulton's theorem](https://combinatorialpress.com/article/ars/Volume%20060/volume-60-paper-6.pdf#page=3)

To see this, delete once, simultaneously, all triangles with two private vertices from the completed cactus. All added petals disappear. Every old internal triangle survives since it has two original cut vertices. An old end triangle is removed unless the original zero root is one of its two private vertices, in which case the root has acquired petals and that end survives. Thus the remaining graph is the same fixed snake in every program: it has $n-2$ or $n-1$ blocks depending on the location of the root. Its path of blocks admits only identity and reversal. Its two endpoint triangles may interchange their private vertices; all selected sites were excluded from those triangles. At any selected site the number of deleted incident triangles is precisely its requested $6j$, because no selected site touches a deleted old end. Under either orientation of the retained path this number is intrinsic. Hence at most two profiles in the indicated family can produce the same unlabelled graph. All $n-1$ old cut vertices of the full snake remain cut vertices after the additions, and only the root has a number of attached petals comparable to $n$ when $k$ is fixed.

## Exact replay

Run `python -I -B check_program.py` from this directory. The checker constructs both template windows, reflects selected rows and checks every vertex label and edge difference for each exercised fan profile. The finite controls include a four-triangle snake with two explicit sites, below the size required by the general guarantee. A separate incidence-tree check counts unlabelled forms and checks the effect of deleting bare triangles on a 12-triangle snake. [Verification record](verification.json)
