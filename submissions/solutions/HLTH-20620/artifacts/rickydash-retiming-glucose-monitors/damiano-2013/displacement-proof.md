# Certificates for time-constrained glucose reassignment

Fix one visit and two devices. The initial chronological matching supplies lists $(s_i,a_i)$ and $(t_j,b_j)$ of the same length $n$, where each pair consists of a figure time and its glucose value. The lists stay fixed throughout the optimization. For a horizon $h$ define

$$C(h)=\min_\pi\sum_i |a_i-b_{\pi(i)}|,\qquad |s_i-t_{\pi(i)}|\le h\quad\text{for every }i.$$

The minimum ranges over permutations. The original pairing is feasible for every horizon at least as large as the initial matching tolerance. The unrestricted minimum $C(\infty)$ pairs sorted glucose lists. The finite-horizon minimum decreases monotonically as more edges become admissible.

## A certificate for each finite cost

Write $c_{ij}=|a_i-b_j|$. A feasible permutation gives an upper bound. Any real vectors $u,v$ satisfying $u_i+v_j\le c_{ij}$ on **all allowed edges** give the lower bound $\sum_i u_i+\sum_j v_j$, by summing along any feasible permutation. Equal upper and lower bounds certify the exact optimum.

For the computed permutation $\pi$, set $u_i=c_{i,\pi(i)}-v_{\pi(i)}$. The remaining constraints are $v_j\le v_{\pi(i)}+c_{ij}-c_{i,\pi(i)}$. These are integer difference constraints on the right-hand vertices. The code starts all potentials at zero, relaxes the inequalities, then checks each of them with integer arithmetic. Equality on every selected edge gives the reported lower bound. A separate program solves a dense assignment with one forbidden-edge penalty exceeding the total cost of any feasible permutation.

## When the unrestricted minimum first becomes possible

For each integer glucose cut $k$, put $D(k)=\#\{i:a_i\le k\}-\#\{j:b_j\le k\}$. Let $f(0)=0$ and $f(k+1)-f(k)=-\operatorname{sign}D(k)$. The function is 1-Lipschitz. Summation by parts gives

$$\sum_i f(a_i)-\sum_j f(b_j)=\sum_k |D(k)|=C(\infty).$$

The last equality follows by sorting. At each cut the sorted assignment transports exactly the absolute count imbalance across it. For any permutation, each edge contributes nonnegative excess $c_{ij}-f(a_i)+f(b_j)$. Its total cost equals $C(\infty)$ exactly when every edge has zero excess. Thus the critical radius is the smallest $h$ at which the bipartite graph of zero-excess, time-admissible edges has a perfect matching.

The figure times are integers in the recovered horizontal grid. Binary search therefore gives an exact grid radius $r$. The program verifies a perfect matching at $r$ whose actual cost equals $C(\infty)$. At $r-1$ it publishes a set of left vertices $S$, encoded as inclusive index ranges, for which $|N(S)|<|S|$. Any one-to-one assignment would need at least $|S|$ neighbors for that set. This obstruction certifies minimality, including when many glucose-optimal assignments exist. To obtain the set, start from unmatched left vertices in a maximum matching and follow all allowed edges to the right and matched edges back to the left. With no augmenting path, every reached right vertex is matched to a reached left vertex, leaving the starting unmatched vertices in surplus.

A separate implementation checks each neighborhood from the sorted cost with an edge forced. If $a_i<b_j$, force the pair, remove its endpoints and sort the residual lists. Each cut $a_i\le k<b_j$ adds $1+|D(k)-1|-|D(k)|$ to the original optimum. This equals zero for $D(k)>0$ and two otherwise. For $b_j<a_i$, the corresponding obstruction is $D(k)\ge0$ on any crossed cut. Equality of the values crosses no cut. This characterizes edges that can occur in some unrestricted optimum and lets the verifier reconstruct $N(S)$ independently. It also solves the original constrained cost problem at both $r$ and $r-1$ directly.

These are finite statements about the selected figure-derived records. If the selected records and glucose values stay fixed and every underlying clock coordinate differs from its plotted value by at most $\epsilon$, every permutation's maximum separation changes by at most $2\epsilon$. Minimizing over the same glucose-optimal permutations preserves that bound for the critical radius. This conditional calculation does not recover the devices' original acquisition clocks, and changing initial time matches can change the support itself.
