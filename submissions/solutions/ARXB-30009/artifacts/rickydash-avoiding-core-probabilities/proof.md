# Probability of motif avoidance in small autonomous regulatory circuits

## Model and structural certificate

We use the independent critical $N$–$K$ ensemble defined by Pastva and colleagues. Each of $N$ labeled nodes independently chooses $K$ distinct inputs uniformly from all $N$ nodes, including itself. Each output-table entry is independently 1 with probability $p$, where $2Kp(1-p)=1$. A general asynchronous step updates one coordinate at a time. An attractor is a terminal strongly connected component of the finite transition graph. A trap space is a nonempty coordinate face closed under every update. A motif-avoidant attractor is disjoint from all inclusion-minimal trap spaces. The authors previously identified the unique two-variable example up to coordinate changes. [Primary paper](https://doi.org/10.1007/s00285-025-02235-8)

A subsystem $S$ is autonomous when the update functions on $S$ depend only on variables in $S$. If it has a motif-avoidant attractor $A$, then the full network has one. Indeed the cylinder over $A$ is closed and contains a full-network terminal component. Its projection is all of $A$ because every allowed update in the autonomous subsystem is available from every full state above its source, and $A$ is strongly connected. If this terminal component lay in a minimal full trap, its projection $B$ would be a subsystem trap face containing $A$. Choose a minimal subsystem trap within $B$. It is properly smaller than $B$ since it avoids $A$. Restricting the full trap to that smaller face leaves a nonempty closed rectangle, contradicting minimality. This argument works within the closed face obtained by fixing globally constant rules. Any full minimal trap meeting a terminal component on this face must be contained in it, since the intersection is again a nonempty trap face. The proof in Lean verifies the closure step for general relations. [Formal lemmas](AutonomousCore.lean)

Call a set of size two or three a qualifying set when it is autonomous, its effective interaction graph is strongly connected and its own asynchronous dynamics has a motif-avoidant attractor. Distinct qualifying sets cannot overlap. If two such sets overlapped, every ancestor of their shared node in either strongly connected set would lie in both by autonomy. This forces the sets to coincide. For disjoint sets the events depend on different nodes’ independent choices of inputs and rules.

## Exact core census

If the two nodes use either XOR or its complement on their two inputs, in any of the four labeled sign choices, the network qualifies. For signs $a,b$, the unique fixed state is $(b,a)$. Each coordinate update is an involution. The other three corners form a connected closed path under those updates. Their smallest containing face is the whole square, which contains the smaller fixed-point trap. This proves avoidance. Exhausting all 256 two-node networks verifies there are precisely these four. [Original example 2](https://arxiv.org/abs/2410.03976)

For three nodes we enumerated all $256^3$ labeled rule triples. For each one we computed reachable states and terminal components, found all closed coordinate faces, tested containment in their minimal elements, and found the effective interaction graph directly from the truth table. Of 16,777,216 networks, 817,092 have motif avoidance. The last total independently reproduces an earlier catalog census. The subset qualifying as a strongly connected autonomous three-node circuit has 800,784 members. We group them by the number of essential inputs and essential truth-table ones for each of the three nodes. The counts by sorted effective indegrees are below. By direct inspection of each rule, a dependency is essential if switching that input changes the output somewhere. [Earlier delay census](https://github.com/Okidoki9903/unsolved-science/pull/2123) · [Complete signature counts](results/census-3.csv)

| Indegrees | Labeled circuits |
|---|---:|
| 1, 2, 3 | 1,056 |
| 1, 3, 3 | 5,040 |
| 2, 2, 2 | 16 |
| 2, 2, 3 | 9,324 |
| 2, 3, 3 | 146,520 |
| 3, 3, 3 | 638,828 |

As an independent verification, a Python program generated all 54,872 three-node networks with effective indegree at most two. It tested whether every state can reach a minimal trap by backward search. It found 472 positive networks and the same 16 strongly connected examples. Only the latter 16 contribute as three-node terms for $K=2$. [Independent census](results/independent-sparse-census.json)

## Finite-size probability

For an individual prescribed rule with $s$ essential inputs and $t$ ones in its essential table, the probability that a target has exactly that function is

$$b_{s,t}=\frac{\binom{N-s}{K-s}}{\binom{N}{K}}
p^{t2^{K-s}}(1-p)^{(2^s-t)2^{K-s}}.$$

For $K<s$ the probability is zero. The wiring must include all named inputs, and every additional input must replicate the prescribed entries. For $u=2,3$, let $q_u$ be the sum over qualifying labeled functions on one particular $u$-set of the product of the $b_{s,t}$ values for its nodes. The census supplies this sum. In particular $q_2=4b_{2,2}^2$. For $K=2$, writing $C=\binom N2$ gives $q_2=1/(64 C^2)$ and $q_3=1/(256 C^3)$.

Let $L_j$ be the probability that no qualifying set is wholly contained in $j$ designated nodes. Use the original $N$ when computing $q_2,q_3$ for every $j$. Inclusion–exclusion has nonzero terms only for matchings of disjoint pairs and triples. Decomposing by the last node gives

$$L_0=L_1=1,\qquad L_j=L_{j-1}-(j-1)q_2 L_{j-2}-\binom{j-1}{2}q_3 L_{j-3}.$$

Omit a term if its coefficient is zero. The pair and triple counts are the choices of partners of the last node. Its selected set contributes one negative sign. Equivalently the full sum over $a$ pairs and $b$ triples uses coefficient $j!/[(j-2a-3b)!2^a a!6^b b!]$ times $(-q_2)^a(-q_3)^b$. Thus $1-L_N$ is an exact event probability and a lower bound for the unrestricted incidence of motif avoidance.

## Clamping globally constant functions

Fix every globally constant output table at its value. This produces a closed face of the full network. With $c=p^{2^K}+(1-p)^{2^K}$, its number of fixed nodes $M$ has the binomial law with parameters $(N,c)$. Conditional on their identities and values, the remaining nodes retain independent input sets and independent tables conditioned to be nonconstant. For a prescribed nonconstant rule on the restricted face, the probability becomes

$$b_{s,t}(m)=
\frac{1}{(1-c)\binom NK}
\sum_{j=0}^{K-s}\binom mj\binom{N-m-s}{K-s-j}
p^{t2^{K-s-j}}(1-p)^{(2^s-t)2^{K-s-j}}.$$

The $j$ selected globally constant inputs restrict the table to one slice. Only entries of that slice are constrained. Agreement with a nonconstant restricted rule already guarantees that the complete rule is nonconstant, accounting for the conditional divisor. The expression is independent of the actual fixed values. Compute the same pair/triple matching recurrence on $N-m$ labels using these conditional weights, then average $1-L_{N-m}$ over $M$. This is the exact probability of a qualifying pair or triple after this one simultaneous round of clamping. Setting more nodes using later propagation rounds could expose additional cases.

The implementation uses rational arithmetic in the basis $(1,p)$ with $p^2=p-1/(2K)$. The total weights are rational because simultaneous Boolean complementation conjugates $p$ to $1-p$ without changing the dynamical event. For $K=2$, $p=1/2$ and the result agrees with the unclamped calculation. At $N=K=3$ we also weight the complete three-node census by the total number of table ones and directly recognize the pair condition before and after clamping. This gives the same exact probability as the conditional formula. [Finite-size results](results/constant-clamping.json)

## The asymptotic floor

For each fixed $K\ge2$ set $u=p(1-p)=1/(2K)$ and

$$A_K=\sum_{j=0}^{K-2}\binom{K-2}{j}c^j(1-c)^{K-2-j}\,u^{2^{K-1-j}}.$$

The leading coefficient for the restricted event is $C_K=2[K(K-1)]^2 A_K^2>0$. In particular $C_2=1/32$. To see this, conditional on $m$ constants and the two required inputs being chosen, the number of other constant inputs has the hypergeometric distribution with population $N-2$, $m$ successes and sample size $K-2$. For $M/N\to c$ this tends to $\mathrm{Binomial}(K-2,c)$. Multiplying the resulting pair rate by $\binom{N-M}{2}$ and averaging gives $N^2\mathbb E[\#\text{ qualifying pairs}]\to C_K$. The fixed-$K$ bounds on the tagged pair probability are $O(N^{-4})$, uniformly in $m$, since two essential inputs are required twice and $1-c$ is fixed. These bounds justify dominated convergence. Pairs of distinct pair events either have zero intersection or involve four distinct nodes, giving total double-overlap $O(N^{-4})$. Each qualifying three-node circuit has at least six essential input edges by the census. Its total contribution is $O(N^{-3})$. Therefore the probability of this sufficient pair-or-triple event is $(C_K+o(1))/N^2$. The **unrestricted** probability has $\liminf_{N\to\infty}N^2\Pr(\text{motif avoidance})\ge C_K$. This excludes a fixed-$K$ exponential asymptotic decay. An upper bound for unrestricted incidence, and the leading contribution of larger or conditionally coupled circuits, remain open.

For a short independent bound at $K=2$, the expected number of qualifying pairs is $x=1/[32N(N-1)]$. The two-term Bonferroni inequality gives $\Pr(\text{at least one pair})\ge x-x^2/2$, since overlapping pairs are incompatible and disjoint pairs are independent. Even this elementary estimate exceeds 0.002% at $N=40$. The exact pair-or-triple event at that size is 0.00201132%. [Formal numeric bound](AutonomousCore.lean) · [Exact finite probabilities](results/ensemble-bounds.json)
