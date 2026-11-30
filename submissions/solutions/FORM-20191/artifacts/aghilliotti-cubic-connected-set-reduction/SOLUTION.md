# A configuration-model lower bound for connected sets in cubic graphs

Let $N(G)$ be the number of nonempty sets of vertices inducing a connected subgraph. For connected simple cubic graphs, an infinite family satisfies
$$
 \limsup_{|V(G)|\to\infty}N(G)^{1/|V(G)|}>1.811.
$$
Thus the normalized constant in Vince's Question 5 is greater than $1811/2000$. The bound improves the previously reported unnormalized value $1.792$, obtained by a construction with copies of finite regular graphs. The new lower bound is based on the number of connected induced subgraphs with a prescribed 2-core in a random cubic pairing. [Vince, §8 Question 5](https://people.clas.ufl.edu/avince/files/JGTfinal2.pdf) [Cambie, Goedgebeur and Jooken, Table 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i1p20/pdf/)

## Reusable lower-bound reduction

Fix an even positive integer $n_0$ and positive integers $b_0,d_0,t_0,a_0$, with $b_0$ even. Put
$$
 s_0=b_0+d_0+t_0,\quad e_0=3b_0/2,\quad
 H_0=3(n_0-s_0),\quad U_0=s_0-b_0.
$$
The feasibility conditions are $s_0<n_0$, $a_0\le\min(d_0,t_0)$, and $H_0>U_0$. For positive integers $m$, use the same symbols without subscripts for these parameters multiplied by $m$. Define
$$
 Q_m =
 \frac{n!}{(n-s)!b!d!t!}\,
 P(3b)6^d d!\binom{d+e-1}{e-1}\,
 \binom da\frac at\binom{2t}{t-a}3^t t!\,
 \frac{H!}{(H-U)!}\frac{P(H-U)}{P(3n)}.
$$
Every factor is defined. Evenness of $n_0,b_0$ makes $H-U=3n-4s+b$ even.

Replace the shifted binomial by $e_0/(d_0+e_0)$ times the unshifted binomial, and expand each $P$ and binomial using factorials. Let $C$ be the factor raised to power $m$ from the explicit powers of 2, 3 and 6. If $r_1,\ldots,r_\ell$ are the resulting factorial arguments divided by $m$ and $\epsilon_i\in\{1,-1\}$ their numerator or denominator signs, the signed sum $\sum_i \epsilon_i r_i$ is zero. Thus the exact rational number
$$
 B(n_0,b_0,d_0,t_0,a_0)=C\prod_{i=1}^{\ell} r_i^{\epsilon_i r_i}
$$
is $\lim_{m\to\infty}Q_m^{1/m}$. A zero argument denotes the factorial $0!=1$ and contributes factor 1. The argument below gives
$$
 c_3\ \ge\ \tfrac12 B(n_0,b_0,d_0,t_0,a_0)^{1/n_0}
 \qquad\text{whenever }B(n_0,b_0,d_0,t_0,a_0)>1.
$$
Consequently a strict target $q>1/2$ is reduced to finding one feasible integer tuple and checking the rational inequality $B>(2q)^{n_0}$. This supplies a parameterized lower-bound method for the exact extremum question. The restriction to one core and a forest prescribes the subsets counted and produces no upper bound on the extremum.

## Count of configurations

The uniform cubic pairing model on $n$ labeled vertices assigns three distinct labeled stubs to each vertex and chooses a perfect matching of the $3n$ stubs. For even $h$, write
$$
 P(h)=\frac{h!}{2^{h/2}(h/2)!}.
$$
There are $P(3n)$ outcomes. A matched stub pair is an edge. A graph arising from a pairing is simple if it has neither loops nor repeated edges.

The proof applies to every feasible choice of integer proportions above. To display the factors in the numerical example, set $n=200m$. Count pairs consisting of a configuration and a selected set $S$ of $s=125m$ vertices. Inside $S$, choose $b=10m$ vertices for a cubic kernel, $d=46m$ additional vertices of degree two in the 2-core, and $t=69m$ remaining vertices forming attached trees. This assignment has
$$
 \frac{(200m)!}{(75m)!(10m)!(46m)!(69m)!}
$$
choices. The 2-core is the graph remaining after recursively deleting vertices of degree at most one.

On the $b$ kernel vertices start with a connected simple cubic pairing. Up to a factor bounded below by a reciprocal polynomial in $m$, there are $P(3b)$ choices, as shown below. It has $e=3b/2=15m$ edges. Use all $d$ degree-two core vertices to subdivide kernel edges, allowing zero or more vertices on each edge. Fix an ordering of kernel edges and an orientation on each, for example from the order of their labeled stubs. Concatenated lists of distinct degree-two vertices on the ordered edges are specified by a permutation and a weak composition. There are
$$
 d!\binom{d+e-1}{e-1}
$$
choices. Each degree-two vertex has six choices of its ordered incoming and outgoing stubs.

Of the $d$ unused core stubs, choose $a=17m$ as attachment slots. Put one rooted tree in each chosen slot and use all $t$ remaining selected vertices. Each such vertex has three choices of the stub to its parent, leaving two distinguishable potential child slots in stub order. If $T(z)=z(1+T(z))^2$ is the generating function for one nonempty ordered binary tree with optional child slots, Lagrange inversion gives
$$
 [z^t]T(z)^a=\frac at\binom{2t}{t-a}.
$$
The factor for the attached forest is therefore
$$
 \binom da\frac at\binom{2t}{t-a}\,t!\,3^t.
$$
The placement of the $t$ labels is a bijection between the chosen shape slots and the forest vertices. The shape keeps left and right child slots distinct even when just one is occupied.

The selected vertices have exactly $s-b=115m$ unused stubs. Indeed the core contributes $d-a$ and the trees contribute $3t-2(t-a)-a=t+a$. Their mates must be distinct stubs outside $S$ so that the selected induced graph is the one constructed. The outside has $3(n-s)=225m$ stubs. Inject the unused selected stubs into the outside stubs and match the remaining $110m$ outside stubs among themselves. Up to a reciprocal-polynomial factor, the number of such choices resulting in a simple graph is
$$
 \frac{(225m)!}{(110m)!}P(110m).
$$

Given the labeled pairing and $S$, discard the crossing edges. Leaf deletion recovers the exact 2-core, and its degree-three vertices recover the kernel. Collapse maximal paths whose internal vertices have degree two in the 2-core, using the fixed orientation convention. The edges of the forest have unique parent directions toward the core. This reconstructs the choices, so the count has no overcounting by the order in which edges were inserted or trees were attached.

## Simplicity and connectivity costs

In a uniform matching of $H$ stubs with at most three stubs per vertex, the expected number of loops is at most $H/(H-1)$. The expected number of unordered pairs of parallel edges is at most $H^2/((H-1)(H-3))$. To see this, choose two stubs at each vertex for a potential pair of parallel edges. There are two pairings of the four stubs making those two edges, each of probability $1/((H-1)(H-3))$, and $\sum_v\binom{d_v}{2}\le H$. For a bipartite matching with $H$ stubs on each side and at most three per vertex, the corresponding expected number of parallel pairs is at most $2H^2/(H(H-1))$. These bounds give an absolute upper bound on the expected number of defects when $H$ grows.

In each model, at least three quarters of the pairings have at most a fixed number of defects, by Markov's inequality with a sufficiently large fixed threshold. Repair a loop or an extra parallel edge $xy$ of an ordinary pairing by selecting another simple edge $uv$ with endpoints outside the closed neighborhoods of $x,y$ and replacing $xy,uv$ by $xu,yv$. If $x=y$, the same move creates two different edges at $x$. There are only constantly many forbidden choices and a linear number of edges. In the bipartite pairing, exchange the two mates instead to keep each edge between the two vertex parts. Each operation reduces the defect count and introduces no new defect. All moves are on labeled stubs. The number of possible inverse moves at each step is polynomial in the number of stubs, so this repair maps the constant fraction with bounded defects to simple pairings with at most polynomial multiplicity.

For the external pairing, first condition on the set of outside stubs used in crossing edges. Each bijection onto that set and each ordinary matching of the remaining outside stubs is then independent and uniform. The degree bound and the linear sizes are uniform over the conditioning, so both of the restrictions to simplicity have only reciprocal-polynomial cost. Outside edges and crossing edges cannot duplicate each other. The induced subgraph on the selected vertices is already simple by construction.

A uniform cubic kernel pairing is connected with probability tending to one. For completeness, disconnection requires a closed set of even size $k$ with $2\le k\le b/2$. The union bound is
$$
 \sum_{\substack{2\le k\le b/2\\ k\ {\rm even}}}
 \binom bk\frac{P(3k)P(3(b-k))}{P(3b)}
 =
 \sum_{\substack{2\le k\le b/2\\ k\ {\rm even}}}
 \frac{\binom bk\binom{3b/2}{3k/2}}{\binom{3b}{3k}} .
$$
For each fixed small $\varepsilon>0$, the summands with $k\le\varepsilon b$ are bounded by $(2^{3/2}e\sqrt{k/b})^k$: build the $3k/2$ internal pairs in the chosen cut successively and each conditional probability is at most $2k/b$. Choosing $\varepsilon$ sufficiently small gives a summable geometric majorant while each fixed-$k$ term tends to zero. On $\varepsilon b\le k\le b/2$, Stirling's formula gives the uniform rate $\exp(-\tfrac12 b H(k/b)+O(\log b))$, where $H(x)=-x\log x-(1-x)\log(1-x)$ is positive on this compact range. Both parts tend to zero.

Among cubic kernel pairings, a constant fraction are both connected and have boundedly many defects. The ordinary pairing repair above preserves connectedness. After deleting the bad edge $xy$ the graph remains connected. If deleting $uv$ in addition disconnects the graph, the endpoints $x,y$ lie on the same side because $xy$ was a loop or has a parallel edge still present. At least one of the new edges joins the two sides. Consequently connected simple kernel pairings number at least $P(3b)$ times a reciprocal polynomial.

## Extracting the growth bound

Define
$$
 R_m=
 \frac{(200m)!}{(75m)!(10m)!(46m)!(69m)!}
 \frac{6^{46m} P(30m)(46m)!\binom{61m-1}{15m-1}
 \binom{46m}{17m}\tfrac{17}{69}\binom{138m}{52m}(69m)!3^{69m}
 (225m)!P(110m)}{(110m)! P(600m)}.
$$
The average count of selected sets over all pairings, taking zero for a nonsimple pairing, is at least $R_m$ divided by a polynomial in $m$. Hence some simple cubic graph has at least that many connected sets. On a disconnected graph $N(G)$ is the sum of the component counts. A component has at least a $1/n$ fraction of the connected sets. It has at most $n$ vertices, and its order tends to infinity along these graphs because $R_m$ grows exponentially.

To evaluate $R_m$ exactly, the shifted binomial may be replaced by $(15/61)\binom{61m}{15m}$. Expand all remaining binomial and matching factors into powers and factorials. For factorial factors $(r m)!^{\,\epsilon_r}$, the signed sum of the $r$ is zero with multiplicity. Therefore all exponential $m$ and $e$ factors in Stirling's formula cancel. Write $D^m$ for the elementary explicit power factor left after expanding the powers of two, three and six. The limit of $R_m^{1/m}$ is the rational number
$$
 B = D \prod_r r^{\epsilon_r r}.
$$
The accompanying Python program uses exact rational arithmetic to verify $(1811/1000)^{200}<B<(1812/1000)^{200}$. Reciprocal-polynomial factors vanish after taking the $200m$-th root. Accordingly the unnormalized connected-simple-cubic growth rate is at least $B^{1/200}>1811/1000$.
