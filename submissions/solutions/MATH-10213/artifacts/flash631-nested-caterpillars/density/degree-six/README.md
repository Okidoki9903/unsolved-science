# Every degree-six cut path at orders $4s-1$

Every triangular cactus of order $4s-1$ whose cuts induce a path and whose maximum vertex degree is at most six admits an almost-graceful labeling from a hooked Skolem pairing. Order counts triangles. The [direct inequalities](../LINEAR-AND-DEGREE.md) cover $s\ge27$.

## Up to 39 triangles

Use an interval for each triangle and advance one endpoint at every step. Its unchanged endpoint represents the joint. A move run of length $r$ gives a joint of degree $2(r+1)$. Thus the eligible run lists are precisely the compositions of $4s-2$ with parts 1 and 2, up to reversal. Equivalently, enumerate binary words with no three consecutive equal letters, up to complementation and reversal.

[The finite table](small_pairs.json) lists base width-gap pairs $(W,g)$. Its sources are the hooked Hilton and O'Keefe tables, the two O'Keefe tables described below, and the [Bang trade](../DENSITY-ONE-THREE.md). The three-row table at $s=1$ is given directly. Every inventory is checked from its integers. A row can be turned to $(W-g,-g)$, with the same three edge differences. Try the given rows unchanged, with one row turned, or with the unit row and a second row turned. Reorder by decreasing width. Use only strictly decreasing widths starting at $3n+1$.

With endpoints $l,r$ and signed gap $g$, choose the private vertex from $l+g,r-g$. Delete out-of-range values, every endpoint and the hook (either 1 or $3n$, according to first move). A bipartite matching covering every row gives distinct privates, preserves the requested incidence among the nested intervals and realizes every row's three differences. Reflect the final labels when the hook is 1. The edge inventory is $1,\ldots,3n-1,3n+1$, with one short edge from $1,\ldots,n$ per triangle.

Run **python -B check_small.py**. [The replay](check_small.py) compiles the [single-thread matcher](Small.cs) in a temporary directory using the .NET Framework compiler on Windows or Mono on Linux. It fixes the first letter, compares each word with its normalized reverse and tries both reading directions. The expected orbit count is $(F_n+F_{(n-1)/2+2})/2$, with $F_0=0,F_1=1$. A palindrome composition of even $n-1$ is determined by one half, with either no central part or central part two.

| $n$ | 3 | 7 | 11 | 15 | 19 | 23 | 27 | 31 | 35 | 39 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Shapes with matching | 2 | 9 | 51 | 322 | 2,135 | 14,445 | 98,514 | 673,933 | 4,615,823 | 31,628,466 |
| Unmatched | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

## From 43 through 103 triangles

Use the [Bang and first O'Keefe pairings](../DENSITY-ONE-THREE.md) and the second O'Keefe table below. Either O'Keefe table may turn its unit row from width $W$ to $W-1$ and use the mark just outside the shorter interval on the side of its incoming width-two step. This keeps its three edge differences and moves its extra unit of displacement to the preceding step. Write $M=4s-2,\ c=2s-1$. A word in the current normalization has left-count prefixes $p_i$ and left indicators $b_i=p_{i+1}-p_i$. The no-three rule is precisely $1\le p_{i+3}-p_i\le2$. Every length-$l$ interval has between $\lfloor l/3\rfloor$ and $\lceil 2l/3\rceil$ moves of each kind.

### Bang

Normalize $b_c=1$. Put $f=b_0,\gamma=1-b_s,\ e=1-b_{2s},z=1-b_{M-1}$. The first high is $B=8s-1+3f$, the terminal private is $C=8s+p_M-(2s-1)+2f-\gamma-e-2z$, and the final right endpoint is $C+2s-3$. A forced early high satisfies $2i+(p_c-p_i)+1-\gamma\le2s+1$, hence $2\le i<s$, and its value is $H_i=8s-1+i+p_i+2f$. Failure requires at least one of

* $C=B$ and $z=1$;
* a forced $H_i$ satisfies $H_i\ge C+2s-3$ or $H_i=C$.

For the separation, set $v=p_c+2f+1-\gamma$. The successive early low choices decrease strictly in the gap above $v$; the early highs increase above $B$. The four central privates and the late low stream have the ordering given in the Bang table, with maximum $v+6s+1<B$ since $p_c\le\lceil2c/3\rceil$. The terminal private exceeds that maximum because the suffix after the main jump has at least $\lfloor(2s-2)/3\rfloor>3$ left moves and the excess right displacement there is at most three. The first high lies below the final right endpoint since both halves have at least $\lfloor(2s-2)/3\rfloor$ left moves, while the total extra right displacement is at most six. An early high below this endpoint misses every right rail and the unit hole on that rail. The left unit hole is at most $v$. The opening private is a separate skipped mark. When $C=B,z=0$, switch $B$ to $L_{\rm final}-1$ in the last width-three step. It exceeds every early low and is below the late and central privates. These bounds hold for $s\ge11$.

### First O'Keefe trade

Normalize $b_c=0$. Put $f=b_0$ and use $\gamma=b_s$ for the original unit row or $b_{s-1}$ for the turned row. Write $u=p_c+f+\gamma+b_{c-1},\ U=p_M+f+\gamma+b_{c-1}$. The exceptional private uses $K=2s-1+2f$ when $K>U$ and $K'=10s-3+2f$ otherwise. For $2\le i\le2s-2,\ i\ne s$, put $a=[i>s]$ and $l=p_i+f+a\gamma$. Its low and high are
$$
 A_i=l+4s-1-2i,\qquad H_i=l+8s-2+i-a .
$$
Failure requires a row with $A_i\le U$ or $A_i=K$, together with $H_i\le u+8s-2$ or $(K\le U,\ H_i=K')$.

The early lows decrease and the highs increase. The largest early low is at most $4s-2$, below A's private $4s-1$; $U\le\lceil 2M/3\rceil+3<4s-1$. The central and late privates exceed the early low band and are below the final right endpoint. The late privates start at least at $u+4s+1$, strictly above the two central values. A regular high above $u+8s-2$ lies above the largest late right endpoint and below the smallest early right endpoint $u+10s-4$, by $l\le u$ and $i\le2s-2$. The high $K'$ lies in that same open gap because $1+2f<u<2s-1+2f$ by the no-three bounds for $s\ge11$. The unit hole is in the early rails, the low $K$ is chosen outside the left rail, and any regular high exceeds the low $K$.

### Second O'Keefe table

In decreasing order the rows have width and gap

| Indices | Width | Gap |
|---|---:|---:|
| 0, 1 | $12s-2,12s-5$ | $2,4s-2$ |
| $2\le i<s$ | $12s-4-i$ | $4s-1-2i$ |
| $i=s$ | $11s-4$ | 1 |
| $s<i\le2s-2$ | $12s-5-i$ | $4s-1-2i$ |
| H, F, K | $10s-4,10s-5,8s-2$ | $4s-1,4s-3,2s-1$ |
| $1\le j\le2s-3$ in the late group | $8s-3-j$ | $4s-2-2j$ |

Its first row uses the skipped opening label on the side of the first move, leaving the hook as in Bang's table. Row 1 and H, F, K take their right private labels. All late rows take left private labels. Use the unit-row hole and the threshold on the remaining early rows given below. The integer checker verifies the full edge inventory for each parameter it uses.

Normalize $b_h=1,\ h=2s$. Use the same two choices of $\gamma$ and put $v=p_h+2f+\gamma,\ K=v+8s-4$. The final right endpoint is $R=v+10s-5-b-(1-b_{h+1})$, where $b=M-h-1-(p_M-p_{h+1})$ counts right moves after the main jump. On the same regular index set put $l=p_i+2f+a\gamma$. Failure requires a row with
$$
 l+4s-1-2i>v+2s-4,\qquad H_i=l+8s-3+i-a
 \quad\text{such that } H_i\ge R\ \text{or}\ H_i=K .
$$
The selected early lows are in the skipped interval above $v$ and below the next left endpoint $v+2s-3$. The late privates decrease between the central stream and the final left endpoint. The largest central private is $v+6s-2<8s-3+3f$, the first high private, since $p_h\le\lceil 2h/3\rceil$ and $s\ge11$. The first high is below $K$ since $v>1+3f$; $K<R$ follows from the no-three upper bound on $b$. The regular highs increase strictly above the first high. Whenever below $R$, they avoid both right rails and the right unit hole. A left unit hole lies at or below $v$. Only the two listed possible collisions remain.

### Exact check

[The integer checker](critical.py) imposes these five necessary conditions in each reading direction. In the Bang orientation $b_c=1$. If the central pair agrees then reversal uses prefixes $p_M-p_{M-i}$; if it differs, complement the reversal to obtain prefixes $i-p_M+p_{M-i}$. These are the only two cases. The first O'Keefe trade complements the Bang word, and the second chooses its own normalization at $h$.

Run **python -B critical.py** with the Python package z3-solver. At $s=10$ both cases are satisfiable, providing positive controls for the failure conditions. For each $s=11,\ldots,26$ both are unsatisfiable. Thus at least one actual construction succeeds for every word in this interval. The order-39 matching census resolves the positive controls. The larger orders use the direct proof independently of the finite solver.
