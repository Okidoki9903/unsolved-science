# Six-vertex correlations on distinct cuts

Korepin and Patu's [§V.C](https://arxiv.org/pdf/cond-mat/0701491v2#page=9) asks for bulk and boundary correlations on a finite square with domain-wall boundary conditions (DWBC). The catalog includes the abstract and a generic exact-numeric criterion. An evaluator could accept a known boundary formula, a known same-cut bulk formula, or full enumeration for a single size under that criterion. To make the branch reviewable, choose an observable, weight regime, and uniformity or efficiency requirement.

Colomo and Pronko introduced the row configuration probability. Colomo, Di Giulio and Pronko give three integral representations for its component partition functions. Their §2.2 equations (2.9)–(2.12) give the probability of a complete vertical cut (and the boundary one-point special case), the vertical edge polarization, and emptiness formation probabilities. Summing the complete-cut distribution gives any event involving only arrows on that cut. These results supply existing same-cut baselines. [Colomo and Pronko](https://arxiv.org/abs/1111.4353) · [Colomo, Di Giulio and Pronko](https://arxiv.org/pdf/2107.13358) Formulas for a different ensemble also need to be scoped. Theorem 1.1 of [arXiv:2512.10199v3](https://arxiv.org/html/2512.10199v3) gives arbitrary local vertex-type correlations for a free-fermion infinite-volume measure obtained from the torus, whereas §V.C asks about a finite square with DWBC.

The catalog could state a concrete target for §V.C as follows. For homogeneous DWBC weights $a,b,c>0$ in the interacting disordered regime $0<|\Delta|<1$, with $\Delta=(a^2+b^2-c^2)/(2ab)$, seek a uniform analytic representation of the probability of up arrows on two marked vertical edges $(s,i),(t,j)$ at distinct interior cuts $2\le s<t\le N-2$ and columns $2\le i,j\le N-1$. A maintainer should specify what compactness qualifies before awarding a general result. For example, ask for a polynomial bound in $N$ on the number of algebraic operations and determinant entries if the representation is algebraic, or an explicit bound on integration dimension and summation size if the representation uses contour integrals. Treat finite exact computations as regression cases for the resulting formula.

The survey's abstract mentions four problems, while [§V.D](https://arxiv.org/pdf/cond-mat/0701491v2#page=9) explicitly asks a further question about DWBC determinant generalizations. If the board intends to index the full text, give it a family-specific target. The fused spin-$k/2$ setting is an existing example cited by the survey. [Caradoc, Foda and Kitanine, arXiv:math-ph/0601061](https://arxiv.org/abs/math-ph/0601061).

## Exact regression

Number rows from the top and columns from the right. A bit 1 means an up or right arrow. The four external boundaries fix top and left to 0 and bottom and right to 1. At each vertex, with cardinal directions as subscripts, the ice rule reads $v_N+h_E=v_S+h_W$. A vertex has weight $a$ when the two input bits are equal, $b$ when distinct input bits stay on their own axes, and $c$ when they swap.

The row-cut method fixes consecutive vertical bitmasks $u,v$, then computes every horizontal bit by $h_W=v_N+h_E-v_S$ from the fixed right edge. It assigns weight zero if a computed bit lies outside $\{0,1\}$ or the left boundary disagrees. Thus a compatible pair has a unique row and an exactly known row weight $T_r(u,v)$. Each row adds one up arrow by summing the ice rule, so the cut after row $s$ has popcount $s$. The numerator of the joint event is the corresponding entry of the product of these row matrices with diagonal up-arrow indicators inserted at cuts $s,t$. The denominator is the same product with identity insertions. The formula follows by a unique decomposition of each vertex configuration into its row masks. It can be exponential in the lattice width and is used here as a baseline.

The oracle visits vertices one at a time, using an independently encoded local table and pruning only when a far boundary conflicts. Its uniform-weight partition counts match the survey's alternating-sign-matrix product (23) at sizes 1 through 6. On a $5\times5$ lattice, the two methods agree on all 6,272 single-cut and two-cut up-arrow inclusion checks per weight setting. Inclusion-exclusion determines any prescribed up/down assignment on those cuts. The second setting has independently chosen positive local weights and exercises the weight and orientation conventions.

With homogeneous $(a,b,c)=(2,3,4)$, $\Delta=-1/4$. Let $A,B$ denote an up arrow in the center column on cuts 2 and 3 respectively. The partition function is $191245508199424$ and
$$
P(A)=\frac{86067879588}{186763191601},\quad
P(B)=\frac{100695312013}{186763191601},\quad
P(A\cap B)=\frac{42928994916}{186763191601}.
$$
The covariance is nonzero. In fact, the script constructs two couplings of the full cut marginals on the allowed support with different values for this joint event. It moves one unit of weight around a four-cell cycle with positive weights. The modified coupling demonstrates information loss from recording only full-cut marginals. It is used as a test of marginal-only inference and carries no claim of realizability by homogeneous six-vertex weights.

Replay from the repository root with Python 3.12 and its standard library.

```bash
python3.12 submissions/solutions/ARXP-30033/artifacts/shunyaekam-six-vertex-correlations/check_cut_correlations.py
```

This audit proposes a sharper target and supplies an exact regression. The general analytic question remains open here. The new content concerns §V.C and §V.D. [PR #2079](https://github.com/Okidoki9903/unsolved-science/pull/2079) concerns the gapped XXZ entropy in §III, and [PR #446](https://github.com/Okidoki9903/unsolved-science/pull/446) concerns finite-size convergence in the XXX chain in §II.
