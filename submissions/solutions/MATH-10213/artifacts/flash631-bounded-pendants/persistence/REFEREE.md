# Review of the literal-label extension

The construction works for a supplied ordinary or strict near-graceful labeling of a triangular cactus. It permits prescribed positive old vertices, including repeated sites, while retaining the entire original labeling. The universal bound is $K\ge 2q+1$. The stronger necessity $K\ge 2q+2$ for an ordinary input with a positive site requires every new triangle to be pendant at an old vertex.

## Why the equality condition matters

Take the original triangle $(0,1,3)$. Add the following seven triangles in the order shown. Each row introduces two fresh vertices and meets the preceding graph only at the parent listed.

| Parent | Triangle | Edge differences |
| ---: | --- | --- |
| 0 | $(0,8,20)$ | $8,12,20$ |
| 0 | $(0,10,21)$ | $10,11,21$ |
| 0 | $(0,17,22)$ | $5,17,22$ |
| 0 | $(0,7,23)$ | $7,16,23$ |
| 0 | $(0,9,24)$ | $9,15,24$ |
| 1 | $(1,5,19)$ | $4,14,18$ |
| 21 | $(2,15,21)$ | $6,13,19$ |

The original differences are $1,2,3$. The eight rows together use every difference in $[1,24]$ once and have 17 distinct vertex labels in $[0,24]$. The triangle at old label 1 is a pendant because its two new vertices occur nowhere else. The last triangle attaches at a new vertex, 21. That vertex is the maximum of two triangles. Here $K=7=2q+1$, so a single pendant at a positive old vertex can coexist with equality if the remaining attachments are unrestricted.

For ordinary input and $K=2q+1$, the sum argument forces the new triangle maximum differences to be the $K$ largest allowed differences. When every new triangle is pendant at an old vertex, its maximum vertex is private and its minimum vertex is its old parent. Thus the sum of the $K$ distinct maximum vertex labels equals the sum of the top $K$ differences plus the sum of all parent labels. The only possible parent-label sum is zero. The example shows exactly where distinctness is needed.

## Pairings and thresholds

Write $s'=3s+1$ at a segment boundary. The donor in row $s-i$ ends at global slot $V-2i$. The receiving row $b_i-2i-1$ starts at $V+b_i-2i$. Their displacement is exactly $b_i$, and the receiving row frees the translated endpoint. The spacing $b_{i+1}-b_i\ge3$ makes receiving indices distinct. The two lists of new low labels lie respectively in $[s'+1,s'+q+1]$ and $[2s'+1,2s'+q+1]$. Both finish below the first low label used at the following boundary. At an interior segment the incoming row indices are at most $q$ and the outgoing indices exceed $q$. Repetition is permitted in different groups. Splitting occurrences by their index among copies of the same label and then by residue modulo three uses at most $3M$ groups for maximum multiplicity $M$.

For one site the base values are $4(2q+1)=8q+4$ and $(2q+1)+4(6q+3)=26q+13$. Set $d=q+K_0+1$ for the padding defect. At $r=K-K_0\ge 2d-1$ both order inequalities in Simpson's theorem hold. For odd $d$ the ordinary residues of $r$ are 0 and 1 modulo four. For even $d$ they are 0 and 3. The other residues use hooked padding. This gives every $K\ge3K_0+2q+1$, including the endpoint, or $26q+13$ and $80q+40$ for one site. Reversing the final hooked correction and shifting it by $2r-1$ fills precisely the unused slots when the padding is also hooked. At fixed seed, $J$, and $K$, make one padding choice for all site requests. [Simpson, 1983](https://www.sciencedirect.com/science/article/pii/0012365X83900080) · [Alkasasbeh, Dyer and Shalaby, Theorem 2.4](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=4)

As a separate check on the growth calculation, let $T$ be the sum of the $K$ largest new differences, $A$ the sum of all new differences, and $e,e'$ the old and new hook indicators. Direct summation gives $4T-2A=K(K-2q-1)+2(e+e')$. Since each triangle has one difference equal to the sum of the other two, $2T\ge A$. Equality in the resulting *order bound* $K=2q+1$ is attained at zero for each input. Use the ordinary extremal segment alone for ordinary input and the forward correction alone for strict near input, with $H=q+K$.

## Finite checks performed

The saved replay reproduced its JSON data exactly. A separate single-thread Python check enumerated all labelings through order two, treating each triangle as an unordered triple and each seed as an unordered collection. For each seed it tested every multiset of up to three positive sites. It also tested every single site at the start of its universal range, with ordinary padding supplied by a separate construction using pairs $(i,3s+3-i)$ for $1\le i\le s+1$ and $(i,5s+4-i)$ for $s+2\le i\le2s+1$, where $s=q+K_0$.

| Input order | Distinct labeled seeds | Base extensions | Extensions at universal threshold |
| ---: | ---: | ---: | ---: |
| 1 | 2 | 20 | 4 |
| 2 | 9 | 315 | 36 |

All 375 cases passed direct checks on every edge difference, the original rows, the vertex-label range and count, and the parent of every added triangle. A separate calculation verified all rows and incidences in the counterexample above; run `python -I -B counterexample.py` to repeat that check. For larger orders and other padding sizes, the general claims rest on the displayed construction and Simpson's theorem. The constructor requires the caller to supply the padding pairs for a chosen padded order.

## Earlier constructions

Alkasasbeh, Dyer and Shalaby already described adjoining triangles at zero while keeping the original graph labeling. Theorem 4.3 of their 2020 preprint treats the four input/output types with suitable Langford-type sequences. Alkasasbeh's 2021 doctoral thesis also gives this result as Theorem 2.4.3. Cite the preprint or thesis for this specific theorem. [Preprint, Theorem 4.3 and proof](https://arxiv.org/pdf/2006.16396#page=26) · [Doctoral thesis, Theorem 2.4.3](https://files01.core.ac.uk/download/491343147.pdf#page=67)

The journal article uses translations of triangle labels, both standard realizations of a row's three differences, and extension of designated pivot configurations in windmills. The positive-site theorem here coordinates two neighboring segments for each group so the construction can use any named positive labels of an arbitrary supplied seed. The proof also handles simultaneous requests and provides explicit sufficient orders. This comparison concerns the identified precedents. An exhaustive priority search remains open. [Journal article, Type (k) construction and two row forms](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=19)
