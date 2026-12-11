# When does a long first row disappear from a shifted diagram?

## Question and result

[Worley’s Problem 5](https://arxiv.org/pdf/2509.25446v3#page=1) asks what shape a random shifted diagram approaches under six choices of probability. Its row lengths form a strict partition of $n$. Let $g$ be its number of standard shifted tableaux, $\ell$ its number of rows and $c=2^{n-\ell}$. Scale both axes by $m=\sqrt n$.

The six choices give **three curves**. The two length weights $1,c$ give different curves, each extending indefinitely to the right. The other four weights $g,gc,g^2,g^2c$ give one curve that ends at offset $\sqrt 8$ from the diagonal. The [profile proof](transition.md) gives the curves explicitly in (2) and translates them to the coordinates of a shifted diagram.

A single long row changes the scaled height by only $1/m$. It can be invisible in the limiting curve. To see when this happens, give a diagram weight $a^\ell g^{\beta_n}$ with fixed $a>0$, $\beta_n\ge0$, and write $t_n=m\beta_n$ and $H=\log m$.

| Choice of $t_n$ | Limiting height | Longest row divided by $m$ |
|---|---|---|
| $0$ | Length-weighted curve | Asymptotic to $H/\gamma_a$ |
| Fixed $t>0$ | A different curve for every $t$ | Asymptotic to $H/(t\log H)$ |
| $\sqrt H$ | Shifted Plancherel curve | Diverges |
| $c_0 H$ for fixed $c_0>0$ | Shifted Plancherel curve | Tends to the root $z>\sqrt8$ of $V(z)=1/c_0$ |
| $t_n/H\to\infty$ | Shifted Plancherel curve | Tends to $\sqrt8$ |

Here $\gamma_a$ is defined just before (2) and $V$ just before (13). The [longest-row proof](edge.md) gives one relative estimate valid even when the power oscillates. In particular the third and fourth rows show why knowing the limiting curve need not locate the first row.

## Method

1. Reduce the height law to a maximization over densities between zero and one. The two terms in the objective measure how many configurations look like a given density and how many tableaux each supports. The energy kernel is strictly negative as a quadratic form. A construction with one extra part enforces size exactly $n$. These steps give the profile large deviation bounds (11) and (12), including the cost of losing area at infinity.
2. Reduce the longest row to the cost of moving between two tail thresholds. Split a large row into two, or merge it with a shorter row. When counting merges, divide the source weight by one plus the number of rows already in the upper tail. This cancels the multiplicity of inverse choices at the destination. The ratios for successive thresholds telescope in (19) on each individual diagram.
3. Estimate the cost of one move from the shifted dimension formula. When the limiting curve has bounded support, the linear part of the potential cancels because the move preserves size. The remaining cost is a difference of $V$. For a diverging first row the large-distance estimate (15) suffices, retaining the frequency of occupied short rows when $t_n\to0$.

## Verification and limitations

[Transport.lean](Transport.lean) proves the two finite weighted estimates behind (17) and (18). In the direction of a merge, take the source list to be the good configurations and the target list to be all configurations. For (18), use the constants $Bm,Cm,D$ from the text as the Lean parameters $B,C,K$. Use integer ceilings of the scaled thresholds multiplied by $m$. The theorem `merge_average` uses the change in the count above a threshold. For (17) take all configurations on the source side and the good configurations on the target side in `reverse_moment`, retaining the same edge orientation from two parts to one. The complement of the good event is bounded separately in the text.

Lean uses exact rational weights. The same finite inequalities for positive real weights follow by continuity. At fixed size, approximate the finitely many positive weights by positive rationals, take the largest needed edge ratio or a rational upper bound converging to it, and round positive degree lower bounds down and upper bounds up. Pass to the limit. Empty edge lists give the inequalities directly. The list lemmas also prove preservation of strictness and size, recovery up to order, and the tail increment in a merge.

The degree estimates for these specific intervals, real-weight passage, continuous variational problem, probability bounds and asymptotic conclusions are written proofs. They need mathematical review. The Lean file verifies the finite reduction. The numerical checks cannot establish a limit or a fluctuation law. This contribution addresses one question in a notebook.

## Reproduction

From the repository root run

```text
python -I -X utf8 -B tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXM-30092/artifacts/flash631-shifted-shapes/Transport.lean
python -I -X utf8 -B tools/unsolved.py check submissions/solutions/ARXM-30092/flash631-shifted-shapes.json
cd submissions/solutions/ARXM-30092/artifacts/flash631-shifted-shapes
python -B audit.py
python -B switches.py
```

The scripts need only the Python standard library. The local Lean check replayed 57 declarations on Lean 4.36.0. The first script compares shifted corner removal with the product for all 31,582 strict partitions of sizes 1 through 50. It also checks the two length generating functions, the shifted Plancherel mass, and 1,325 binomial bounds. Its printed mean heights are numerical diagnostics. The second script checks the exact ratio before approximation in (14), the tail increment at both extremes of its interval, and the inverse split enumeration for 294,505 merges in the same size range.

## Earlier work and references

The endpoints have substantial prior literature. [Dembo, Vershik and Zeitouni](https://cims.nyu.edu/~zeitouni/pdf/vershikcor0907.pdf#page=3) treat uniform strict partitions and [Bogachev](https://arxiv.org/pdf/1111.3311#page=36) gives the length-only profiles used here. [De Stavola](https://arxiv.org/pdf/1805.04065#page=113) and [Matsumoto and Śniady](https://link.springer.com/article/10.1007/s00029-020-0535-2) treat shifted Plancherel profiles. For the shifted Plancherel law itself, [Matsumoto, Theorem 4.1](https://arxiv.org/pdf/math/0312373#page=10) gives the much finer scale of the fluctuations of the largest rows. The [profile note](transition.md) discusses the comparison with ordinary diagrams.

The contribution proposed for review concerns varying the power with size, the intermediate equilibrium profiles and the separation between the profile and longest-row transitions. The literature search was incomplete and priority is open to correction.
