# Finite predictions for a complete descendant subtree

Write Hⱼ for the jth harmonic number, m for the size of an unordered rooted binary shape χ, and n for the size of the entire tree. In the critical model a node of size n chooses an ordered split (i,n−i) with probability qₙ(i) = n/[2Hₙ₋₁ i(n−i)]. Under Yule splitting each i has probability 1/(n−1). Left/right orientation is discarded when comparing shapes. [Aldous and Janson, sections 2 and 4](https://arxiv.org/abs/2303.02529v3)

Conditional on a clade of size m, let p(χ) denote the chance it has shape χ. If its child shapes are A and B, multiply their probabilities by qₘ(|A|) and by two when A and B are different. This counts both orientations exactly once each. The general beta model uses ordered split weights proportional to Γ(i+β+1)Γ(m−i+β+1)/[Γ(i+1)Γ(m−i+1)].

A uniform tip visits clade size m with probability a(n,m). For critical splitting this probability is zero below m, one at m and obeys Hₙ₋₁ a(n,m) = Σᵢ₌₁ⁿ⁻¹ a(i,m)/(n−i) above m. The finite expected leaf share for χ is a(n,m)p(χ). The limiting visit probability is Hₘ₋₁/[(m−1)ζ(2)]. Under Yule the finite visit probability is 2/(m+1) for n>m. The largest absolute discrepancy between critical finite and limiting expectations for any of the observed tree sizes was below 0.000066 percentage points. [Occupation theorem](https://arxiv.org/abs/2412.09655)

For the post hoc variance calculation let Nₙ count copies, c be the limiting expected count per leaf, Uₙ = E[Nₙ−cn]/n and Vₙ = E[(Nₙ−cn)²]/n. For n>m the count is the sum from the two conditionally independent child trees. Expanding the square and inserting q shows

```text
H_(n−1) V_n = sum_{i=1}^{n−1} V_i/(n−i) + sum_{i=1}^{n−1} U_i U_(n−i).
Var(N_n) = n V_n − n² U_n².
```

For n<m the count is zero and at n=m it is Bernoulli with probability p(χ). The online convolution in shapes.py evaluates the recurrence at every tree size through 79,881. The numerical solver uses floating point and the verification uses a separate exact rational recursion for raw moments through size 42. The variance describes a single critical-model topology at a fixed number of tips.

For multifurcations, a new m-tip clade formed strictly inside an unresolved split can use only whole child subtrees smaller than m. Such new clades of the same size are disjoint, so their number is at most the total eligible child-tip mass divided by m, rounded down. We also allow one possible match for each already-present unresolved m-tip subtree. Summing these allowances gives a conservative bound for any one shape across all binary resolutions.
