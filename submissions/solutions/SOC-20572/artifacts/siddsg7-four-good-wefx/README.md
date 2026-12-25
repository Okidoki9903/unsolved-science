# Sharp weighted EFX for two agents and four goods

For two agents with positive entitlements in ratio $r\ge 1$ and four indivisible goods with nonnegative additive values, the largest guaranteed weighted EFX approximation factor is

$$F(r)=\min\{1,\max\{1/r,r/\varphi\}\},\qquad \varphi=(1+\sqrt{5})/2.$$

The worst ratio is $r=\sqrt{\varphi}$, where the guarantee is $1/\sqrt{\varphi}\approx0.786151$. Exact weighted EFX is guaranteed for four goods precisely when $r=1$ or $r\ge\varphi$. The same sharp guarantee holds if both agents have the same strict ordering of the goods and positive integer values. With at most three goods, an exact allocation always exists.

The earlier paper by Hajiaghayi, Springer and Yami gave a four-good upper-bound example for a particular entitlement ratio. The upper-bound family below is their example with arbitrary entitlement ratio. The new lower bound matches it for every ratio. The unrestricted two-agent problem allows arbitrarily many goods, and Neoh and Teh give a general $1/4$ guarantee. [Amanatidis et al. survey, Section 8.3](https://doi.org/10.1016/j.artint.2023.103965) · [Hajiaghayi, Springer and Yami, arXiv v2, Theorem 8](https://arxiv.org/html/2305.16081v2#S3.SS2) · [Neoh and Teh, Theorem 4.8](https://arxiv.org/abs/2504.03951)

## Model

Normalize the agents' weights to $w_A=1$ and $w_B=r$. Write $v_i(S)$ for the sum of agent $i$'s item values in bundle $S$. A complete allocation is $\alpha$-WEFX if, for each ordered pair of distinct agents $i,j$ and each $g\in S_j$,

$$\frac{v_i(S_i)}{w_i}\ge \alpha\frac{v_i(S_j\setminus\{g\})}{w_j}.$$

The score of an allocation is the largest such $\alpha\in[0,1]$. Each condition with zero residual is vacuous. All goods are accounted for, and the deletion test includes goods valued at zero. [Hajiaghayi, Springer and Yami, Definitions 3–4](https://arxiv.org/html/2305.16081v2#S2)

## Lower bound

**The $1/r$ guarantee.** Agent A sorts the goods by decreasing value and places each into a bundle whose current value is lower, breaking ties arbitrarily. Before the last good enters either nonempty bundle, its value is at most that of the other bundle. Its last good is a cheapest good in that bundle. This shows that removing any good from either bundle leaves a value no greater than the other bundle's final value, in A's valuation. B chooses a bundle with the higher value to B. The resulting allocation satisfies the usual equal-weight EFX inequalities. Adding unequal entitlements weakens A's comparisons, and multiplies B's requirements by at most $r$. Thus the same allocation attains at least $1/r$.

**The $\min(1,r/\varphi)$ guarantee.** If A values every good at zero, give all goods to B. Otherwise scale A's values to $(1,b,c,d)$ in decreasing order. When $r\ge2$, give A its favorite good. B compares with an empty bundle after deleting that good, and A compares with a residual of value at most 2. This gives exact WEFX.

For $1\le r<2$, if $b+c\le\varphi$, the same singleton allocation reaches the claimed factor because removing any good from B's bundle leaves value at most $b+c$. If $b+c>\varphi$, then $c>\varphi-1=1/\varphi$. Give B the two goods B values most. The two goods left for A include at least one of A's three favorites, so A has value at least $c$, and B's residual after any deletion is worth at most 1 to A. B's bundle has value at least twice the value of any single good held by A, which is enough for B's comparison because $r<2$. Choosing the better allocation from these two guarantees proves $F(r)$.

For one to three goods with at least one positive value for A, giving A its favorite good works exactly. After deletion, B's residual contains at most one good, and B compares with an empty bundle. The all-zero case for A is handled by giving all goods to B.

## Matching upper bound

Write the four goods in descending order under both agents' valuations. Take A's values $(\varphi,\varphi,1,0)$ and B's values $(1,1,0,0)$. These are the rows in Theorem 8 with the goods reordered. [Hajiaghayi, Springer and Yami, arXiv v2, Theorem 8](https://arxiv.org/html/2305.16081v2#S3.SS2)

- If B gets neither of the first two goods, B has zero utility and can compare with a positive residual.
- If B gets exactly one such good and A gets two or more goods, B can compare with a residual of value 1 by deleting a zero-value good from A's bundle. This bounds the score by $1/r$. If A gets just one good, A has value $\varphi$ and compares with a residual of value $\varphi+1$. This bounds the score by $r\varphi/(\varphi+1)=r/\varphi$.
- If B gets both of the first two goods, A's value is at most 1. B's residual after some deletion has value at least $\varphi$ to A. This bounds the score by $r/\varphi$.

Taking the maximum of these bounds and capping at 1 proves sharpness. For positive integer valuations with a shared strict ranking, take $(g+1,g,f,1)$ and $(f+1,f,2,1)$ for successive large Fibonacci numbers $f,g$. Normalizing by $f$ makes the rows converge to the displayed example. At any fixed $r\in(1,\varphi)$, this implies the same upper bound as an infimum. To see this, any allocation and deletion which gave an upper bound below 1 in the example has a positive residual, so its bound is continuous at the example. There are only 16 allocations. For ratios outside this interval the score cap of 1 supplies the upper bound.

## Strictly ranked counterexample to the arXiv v2 claim

Theorem 6 of arXiv:2305.16081v2 claims that a common ordering of goods suffices for a complete WEFX allocation. Take weights $(4,5)$ and rows $(162,161,100,1)$ and $(101,100,2,1)$. Both agents strictly prefer $a$ to $b$ to $c$ to $d$, with all values positive. Among all 16 allocations the best score is exactly $103/125$, attained when A gets $b,d$ and B gets $a,c$. B values its own bundle at 103 and the residual after removing $d$ from A's at 100, giving $(103/5)/(100/4)=103/125$. [Hajiaghayi, Springer and Yami, arXiv v2, Theorem 6](https://arxiv.org/html/2305.16081v2#S3.SS1)

The same instance displays the problem with swapping bundles on a weighted envy cycle. At the partial allocation $S_A=\{a\}$ and $S_B=\{b,c\}$, A sees $162/4<261/5$ and B sees $102/5<101/4$. A swap lowers B's actual utility from 102 to 101. It also fails WEFX for B, since B sees the singleton it receives as worth $101/5$, and it can still compare with $100/4$ after a deletion from A's new bundle. Common item order leaves the entitlement denominators in the cycle rotation argument.

## Verification

Run `python3 verify.py` to regenerate `results.json`. The replay directly checks every removed item for the strict counterexample. An independent calculation uses bundle sums and exact integer cross-products to check all allocations of 104,160 profile and entitlement combinations over 1–4 goods. For four goods, the comparison to $r/\varphi$ uses $x^2+x\ge1$ for $x=$ score divided by $r$. The script also checks a strict integer profile at ten entitlement ratios, approaching the sharp bound, to within $10^{-5}$ in score. The arguments above establish the results for arbitrarily valued additive rows and positive weights.
