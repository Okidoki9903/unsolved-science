# The three-table Oberwolfach problem at orders 101 and 103

For **every** triple $3\le a\le b\le c$ with $a+b+c\in\{101,103\}$, the complete graph on $a+b+c$ vertices has a decomposition into spanning copies of $C_a\sqcup C_b\sqcup C_c$. In seating terms, each night uses the same three table sizes and each pair of participants sits next to one another exactly once.

| Guests | Table-size triples | Nights per schedule | Distinct adjacent pairs per schedule |
| ---: | ---: | ---: | ---: |
| 101 | 752 | 50 | 5,050 |
| 103 | 784 | 51 | 5,253 |

Meszka's 2024 constructive census includes every table configuration through order 100, subject to its four known exceptions. These results cover the complete three-table slice at the next two odd orders. Traetta solved the two-table problem. Existing results also settle several three-table families, including some with repeated sizes and some with a sufficiently large cycle. The general asymptotic theorem of Glock, Joos, Kim, Kühn and Osthus concerns sufficiently large orders. [Meszka's paper and construction](https://ajc.maths.uq.edu.au/pdf/89/ajc_v89_p243.pdf) · [Meszka's data](https://home.agh.edu.pl/~meszka/op.html) · [Traetta's two-table result](https://doi.org/10.1016/j.jcta.2013.01.003) · [Ollis on repeated sizes](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r58) · [Large-cycle results](https://doi.org/10.1016/j.disc.2024.113947) · [Asymptotic theorem](https://doi.org/10.4171/JEMS/1060)

## Construct a schedule

In each JSON file every entry is a starter consisting of three circular vertex orderings. Entries are sorted lexicographically by their three lengths. Consecutive labels and the last and first labels give the neighbors at each table.

For $n\in\{101,103\}$ set $m=(n-1)/2$. The two layers are labeled $0,\ldots,m-1$ and $m,\ldots,2m-1$. Vertex $2m$ is fixed. Let $T_t$ add $t$ modulo $m$ independently within each layer. For $n=103$, apply $T_t$ to every starter label to get night $t$, for $0\le t<51$.

For $n=101$, let $S$ exchange vertices 25 and 75 and fix all other vertices. On nights $0\le t<25$ use $T_t$. On nights $25\le t<50$ apply $S$ followed by $T_t$. Every night has the same table sizes because each relabeling is a permutation. This is Meszka's construction for a cycle with at least five vertices, with the four-vertex path used in his switch placed in one of the tables. [Meszka, Sections 2.1 and 2.4](https://ajc.maths.uq.edu.au/pdf/89/ajc_v89_p243.pdf#page=3)

## Why the starter certificates suffice

A within-layer edge has an unordered modular difference $d\in\{1,\ldots,\lfloor m/2\rfloor\}$. A between-layer edge $\{x,m+y\}$ has oriented difference $y-x\pmod m$. Edges at the fixed vertex are classified by the other endpoint's layer. For $m=51$ all these translation classes have size 51, and each starter uses exactly one edge of each class.

For $m=50$, the class of antipodal within-layer edges has size 25 in each layer. Each starter contains the path $0,25,75,50$. The two antipodal edges on this path are the only representatives for the respective antipodal classes. The middle edge represents mixed difference zero. The starter omits mixed difference 25. Each other class, including both fixed-vertex classes, is represented once. Since 25 and 75 already have their two cycle neighbors on the path, $S$ changes only the two antipodal edges as unordered pairs. Their first 25 translates supply every antipodal edge once. Their switched versions are $\{0,75\}$ and $\{25,50\}$. The last 25 translates supply every edge of mixed difference 25 once since the two edges have first-layer endpoints offset by 25. The middle edge and every other edge are unchanged by the switch, so their full translates supply their respective classes once. This proves coverage of the complete graph.

## Verification

Run `python3 verify.py` (Python 3.10 or later) in this directory. The verifier enumerates all admissible triples independently of the files, confirms that each has one starter, and checks every unordered neighboring pair after expanding every night. It uses only the seating permutations given above. It checked **7,915,952** pair incidences across **77,584** nights.

The starters were found by exchanging the ends of two disjoint edges in a 2-regular graph. The search maintained counts of the modular difference classes, preferentially rewired edges in repeated classes, and recorded each new cycle-size triple once it reached exact coverage. In the even-layer search the three edges of the required path were held fixed. Verification depends only on the witnesses.

The Lean theorems `Oberwolfach.all_101` and `Oberwolfach.all_103` quantify over every admissible ordered size triple. For each they prove existence of a concrete starter with the three prescribed cycle lengths, every vertex present, and every required difference class represented. There are exactly $n$ vertices and $n$ cycle edges, so full coverage of the $n$ vertex labels and $n$ classes gives uniqueness in each case. The development argument above converts these formal starter certificates into complete-graph decompositions. The independent Python checker also compares the JSON witnesses with the packed Lean witnesses before checking the resulting full schedules.
