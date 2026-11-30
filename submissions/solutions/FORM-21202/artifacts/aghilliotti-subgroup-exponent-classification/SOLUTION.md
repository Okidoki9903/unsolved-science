# Finite groups satisfying Tărnăuceanu’s subgroup-exponent inequality

Problems 1 and 2 ask whether the finite groups satisfying
$$
\sum_{H\le G}\exp(H)\le 2\exp(G)
$$
are exactly the cyclic groups of deficient or perfect order, and whether the resulting class is closed under subgroups and quotients. Both answers are affirmative. [Tărnăuceanu, *Some Open Problems On a Class of Finite Groups*, §3, Problems 1 and 2](https://www.math.uaic.ro/~martar/pdf/articole/articol%2054.pdf)

Every element of $G$ belongs to the cyclic subgroup it generates. Thus the cyclic subgroups cover $G$. If $G$ is noncyclic, it is nontrivial, and the trivial subgroup and any one nontrivial cyclic subgroup both contribute the identity to the sum of sizes. It follows that
$$
\sum_{C\le G,\ C\text{ cyclic}} |C| > |G|.
$$
Equivalently, the map $g\mapsto(\langle g\rangle,g)$ from $G$ into the disjoint union of its cyclic subgroups is injective and misses $(\langle x\rangle,1)$ for every $x\ne 1$.

Every cyclic subgroup $C$ has exponent $|C|$. In a noncyclic group the full subgroup $G$ is not counted among the cyclic ones, so its own exponent supplies a separate term. Also $\exp(G)$ divides $|G|$, because every element order divides $|G|$. Therefore
$$
\sum_{H\le G}\exp(H)\ge \exp(G)+\sum_{C\le G,\ C\text{ cyclic}}|C|
>\exp(G)+|G|\ge 2\exp(G).
$$
The strict inequality excludes every noncyclic group. The source already uses a comparison with the cyclic subgroup sum for Theorem 1. Counting the full subgroup separately, with strictness from the repeated identity, gives the stronger conclusion needed for Problem 1.

If $G$ is cyclic of order $n$, it has one subgroup of each order $d$ dividing $n$, and that subgroup has exponent $d$. The condition is exactly $\sigma(n)=\sum_{d\mid n}d\le 2n$. This includes the trivial group when $n=1$ and identifies the class with $\mathcal C_1$ in the source.

Finally, if $m$ divides $n$, every divisor of $m$ divides $n$, and grouping the ratios by complementary divisors gives
$$
\frac{\sigma(m)}m=\sum_{d\mid m}\frac1d \le \sum_{d\mid n}\frac1d=\frac{\sigma(n)}n.
$$
The subgroups and homomorphic images of a cyclic group are cyclic of orders dividing its order. Hence when $\sigma(n)\le2n$, each such order $m$ satisfies $\sigma(m)\le2m$. This proves both closure assertions in Problem 2.

In `ExponentCount.lean`, `inClass_iff` checks the full classification. The theorems `closed_subgroups`, `closed_images`, and `closed_quotients` apply the divisor-sum bound to group orders and prove both closure claims directly.
