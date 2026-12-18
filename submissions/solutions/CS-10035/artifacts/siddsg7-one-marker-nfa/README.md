# Exact nondeterministic separation asymmetry for words with one marker

Let $d(u,v)$ be the minimum number of states of a one-start, epsilon-free nondeterministic finite automaton that accepts $u$ and rejects $v$. Consider distinct binary words of equal length, each with exactly one `1`. For every integer $q\ge2$, the largest possible $d(u,v)$ subject to $d(v,u)\le q$ in this class is exactly

$$(q-1)^2+2.$$

At prescribed common length $L$, the maximum ratio $d(u,v)/d(v,u)$ over this class is $\Theta(\sqrt{\log L})$ as $L$ grows. This settles the one-marker restriction of the directional question raised in Section 4.1 of Nicol's preprint. Nicol's Theorem 6 gives a quadratic lower bound for this construction with the reverse direction requiring at least $(q-1)^2+1$ states. The proof below adds one state to that lower bound, gives a matching upper bound for all one-marker pairs, and constructs witnesses at every sufficiently large prescribed length. [Nicol, Further Remarks on Separating Words, Section 4.1](https://arxiv.org/html/2608.30928v1#S4.SS1) · [Demaine et al., Remarks on Separating Words](https://erikdemaine.org/papers/WordSep_DFCS2011/)

## Unary reachability

Write $P(n)=\mathrm{lcm}(1,\ldots,n)$ and $T(n)=(n-1)^2+1$ for $n\ge2$. For any zero-transition digraph on at most $n$ states, its Boolean adjacency powers agree at lengths $t$ and $t+P(n)$ whenever $t\ge T(n)$.

Here is the specialization of the Boolean matrix transient bound that also covers reducible transition graphs. Add isolated states to reach size $n$ if needed. In the max-plus representation of the same graph, every edge has weight zero and absent edges have weight minus infinity. If the graph has a cycle, every cycle is critical. The Nachtigall case of Theorem 4.1 gives the weak CSR expansion for all $t\ge T(n)$. Its residual term deletes the vertices on cycles and vanishes at $t\ge n$, which is at most $T(n)$. Theorem 6.1 expresses the remaining term through walk lengths modulo any common multiple of the cyclicities of the critical components. Every such cyclicity divides the length of a simple cycle of length at most $n$, so $P(n)$ is a permitted period. For an acyclic graph the Boolean powers are zero at $t\ge n$. [Merlet, Nowak and Sergeev, Theorems 4.1 and 6.1](https://arxiv.org/pdf/1310.2475)

## Upper bound

Suppose $d(v,u)\le q$ and write $u=0^a1,0^b$ and $v=0^c1,0^e$, with $a+b=c+e$ and $a\ne c$.

If the smaller leading zero count $h=\min(a,c)$ is less than $T(q)$, there is a separator in either orientation with $h+2$ states. To accept the shorter prefix, count exactly $h$ initial zeros, require a `1` on the next step, and then loop on zeros at the sole accepting state. To accept the longer prefix, use a chain of $h+1$ zero transitions with no `1` transitions before the last state. The last state is accepting and loops on both symbols. A short trailing count gives the same bound by reversing the transitions and swapping the start and sole accepting states. In these cases $d(u,v)\le T(q)+1$.

Otherwise all four zero blocks are at least $T(q)$. The two words have the same action on the state sets of every $q$-state NFA if $P(q)$ divides $a-c$. The prefix and suffix reachability relations then agree by unary periodicity, and the `1` transition is common. The assumed separator implies there is an integer $j\le q$ that does not divide $a-c$. A $j$-state zero cycle followed by a single accepting state can accept the marker only from the desired prefix residue, then consume the trailing zeros. This gives $d(u,v)\le q+1\le T(q)+1$.

## Matching construction

Let $s=q-1$, $m=s^2$, $P=P(m+1)$ and $B\ge T(m+1)$. Take

$$u=0^m1,0^{B+P},\qquad v=0^{m+P}1,0^{B}.$$

**Accepting $v$ requires exactly $q$ states.** For the upper bound use Nicol's construction on states $0,1,\ldots,s$. The zero edges form a cycle through all states with an additional edge from $s$ to $1$. The start and sole accepting state is $0$, which also has the only `1` edge, a loop. A positive zero walk can return to $0$ exactly at lengths $as+b(s+1)$, $a\ge0$, $b\ge1$. The largest missing positive length is $s^2$. Indeed, in the residue represented by $j\in\{1,\ldots,s\}$ modulo $s$, the least positive return is $j(s+1)$ and each subsequent length in that residue is a return. Thus $m$ is missing, and $m+P$ and $B$ are returns. This automaton accepts $v$ and rejects $u$. For $q\ge3$, all four blocks are at least $T(q-1)$ and $P$ is a multiple of $P(q-1)$, so an automaton with at most $q-1$ states cannot distinguish these words by unary periodicity. At $q=2$ both words contain both letters, which a one-state NFA can distinguish only by a difference in their letter sets.

**Accepting $u$ requires exactly $m+2$ states.** The exact-prefix construction gives the upper bound. For the lower bound, take an accepting run of any automaton on at most $m+1$ states on $u$. If the $m$-edge prefix walk repeats a state, it visits a directed simple cycle in the zero graph. Otherwise its $m+1$ vertices are distinct and exhaust the state set. The existence of the long zero suffix in the accepting run then implies a directed cycle in that graph, which must meet the prefix walk. In either case, choose a simple cycle through a visited vertex. Its length divides $P$, so insert enough repetitions at that vertex to add exactly $P$ zeros to the prefix walk. Keep the same `1` edge. The suffix can be shortened by $P$ while keeping its endpoints because $B\ge T(m+1)$. This gives an accepting run on $v$, proving the lower bound.

The smallest length provided by this construction is $1+m+T(m+1)+P(m+1)$. For $q=2$ it is 6 and the directional state counts are 3 and 2. For $q=3$ it is 82 and the counts are 6 and 3. These lengths concern this construction.

## Dependence on common length

The prime number theorem gives $\log P(n)\sim n$ with natural logarithms, since $\log P(n)$ equals Chebyshev's second function. The construction therefore fits every sufficiently large prescribed $L$ with $q$ of order $\sqrt{\log L}$, choosing $B=L-1-m-P$. Its exact ratio is $((q-1)^2+2)/q$.

In the other direction, two one-marker positions differ by a nonzero integer of magnitude less than $L$. Some modulus $j=O(\log L)$ does not divide that difference, since $P(j)$ grows exponentially. The residue construction bounds $d(u,v)=O(\log L)$ in both orientations. With $q=d(v,u)$, the state bound above also gives $d(u,v)=O(q^2)$. The ratio is thus $O(\min(q,\log L/q))=O(\sqrt{\log L})$. [Farhi and Kane, lcm asymptotic](https://cseweb.ucsd.edu/~dakane/lcm.pdf)

## Verification

Run `c++ -std=c++20 -O3 verify.cpp -o /tmp/verify-one-marker` and `/tmp/verify-one-marker` to reproduce `exact-census.tsv`. The census covers all 33,620,498 labeled zero-transition relations on one to five states by evaluating one representative of each relabeling orbit that fixes the start state. For each relevant zero graph, it checks every possible single `1` edge and every possible sole accepting state at once by comparing sets of reachable endpoints. This suffices for arbitrary `1` graphs and accepting sets because any accepting run on a one-marker word uses one `1` edge and ends in one accepting state. The census checks the six-letter witness on one to three states and the 82-letter witness on one to five. It also checks the periodicity threshold by exact Boolean powers.

Run `python3 witnesses.py` to reproduce `witnesses.json`, which independently simulates the explicit automata up to $q=12$ using compressed zero runs. The proofs establish the minima and asymptotic rate over the full one-marker class. The catalog's general deterministic separating-words question remains open.
