# The smallest missing ordered clade has a two-point law

Let \(D_n\) be the least number of leaves in an ordered rooted binary tree shape that does not occur as a fringe clade of one critical beta-splitting tree with \(n\) leaves. Shapes retain the order of the two children and omit leaf labels and edge lengths. Brandenberger, Chin and Mossel proved that \(D_n\sim\log n/\log\log\log n\) in probability. We determine two adjacent sizes containing \(D_n\) with probability tending to one, and the probability of each size. At the transition, the missing shapes are oriented caterpillars with probability tending to one. [Aldous and Janson, open problem 7](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Brandenberger, Chin and Mossel, Theorem 1.1 and Lemmas 2.2 and 3.1](https://arxiv.org/html/2609.24973v1)

Write \(H_j=\sum_{i=1}^j1/i\), use natural logarithms, and put for \(k\ge 2\)
\[
 h_k=2^{k-2},\qquad
 d_k=\frac{1}{\zeta(2)(k-1)\,2^{k-1}\prod_{j=1}^{k-2}H_j},\qquad
 \frac{d_{k+1}}{d_k}=\frac{k-1}{2k H_{k-1}}.
\]
Take the product over an empty set as one. Let \(k=k(n)\) be the first integer \(k\ge3\) with \(n d_k\le 2\log h_k\), and write \(x_n=n d_k-\log h_k\). Then
\[
\boxed{\quad
 {\mathbb P}(D_n=k+1)=\exp[-\exp(-x_n)]+o(1),\qquad
 {\mathbb P}(D_n=k)=1-\exp[-\exp(-x_n)]+o(1).
 \quad} \tag{1}
\]
The error tends to zero along the full integer sequence of tree sizes. Equivalently the total variation distance to this explicit two-point distribution tends to zero. Every transition value occurs. Given any real \(x\), take \(n=\lfloor(\log h_k+x)/d_k\rfloor\) and let \(k\) increase. The probability of \(D_n=k+1\) tends to \(\exp(-e^{-x})\). The factor 2 in the index selection merely picks which of two neighboring thresholds to evaluate.

## Which shapes matter at the transition

A plane caterpillar has a leaf child at every split until its last cherry. There are \(h_k\) distinct orientations. Each has probability
\[
 p_k=\frac{k}{2^{k-1}\prod_{j=1}^{k-1}H_j}, \qquad p_1=1.
\]
Indeed an ordered split \(i+j=m\) has probability \(q_m(i)=m/(2H_{m-1}ij)\). Following one specified orientation down the spine telescopes to the displayed product. Consider the ratio
\[
 F(m,i)=q_m(i)p_i p_{m-i}/p_m \qquad (i\le m/2).
\]
It equals one at \(i=1\). For successive admissible \(i,i+1\) with \(i+1\le m/2\),
\[
 F(m,i+1)/F(m,i)=H_{m-i-1}/H_i\ge1.
\]
For any shape \(T\), the quotient \(\mathbb P(T)/p_k\) is the product of \(F\) over its internal vertices, using the smaller child size there. Thus every factor is at least one. A split with both child sizes at least two contributes at least \(H_{m-2}\), since \(F(m,2)=H_{m-2}\).

Every noncaterpillar therefore has mass at least \(3p_k/2\). If any split has both children nonleaves and parent size \(m\ge6\), the mass is at least \(25p_k/12\). All remaining shapes at \(k\ge6\) have a caterpillar spine down to a five-leaf tree. There are \(14\cdot2^{k-5}\) shapes with this property, counting the caterpillars. This second gap, exceeding two, is needed because the total number of shapes can be as large as \(4^{k+o(k)}\). The classification uses the harmonic split probabilities and ordered shapes.

## Independent samples of one size

Consider \(b\) independent \(k\)-leaf shapes, and let \(Z\) count absent oriented caterpillars. With \((y)_j=y(y-1)\cdots(y-j+1)\),
\[
 \mathbb E (Z)_j=(h_k)_j(1-jp_k)^b.
\]
For \(bp_k=\log h_k+x+o(1)\) and \(x\) finite, this tends to \(e^{-jx}\) for each fixed \(j\). Here \(p_k\log h_k\to0\), so the quadratic error in \(b\log(1-jp_k)\) vanishes. The factorial-moment criterion yields \(Z\Rightarrow{\rm Poisson}(e^{-x})\). The chance that any noncaterpillar is missing is at most
\[
 14\,2^{k-5} e^{-(3/2)bp_k}
   +4^k e^{-(25/12)bp_k}. \tag{2}
\]
Both terms go to zero, including when \(x=0\), since \(\log h_k=(k-2)\log2\). Consequently all missing shapes at the transition are caterpillars with probability tending to one. This is the step that allows the usual equal-coupon limit to apply to the full set of unequally likely shapes. Coupon methods for fringe trees also occur in other tree models. [Cai and Devroye, §4.3](https://luc.devroye.org/Cai%2BDevroye--Finge%2BNonFringeSubtreesGaltonWatson-2017.pdf)

If \(bp_k-\log h_k\to+\infty\), a union bound \(h_k e^{-bp_k}\) for caterpillars together with (2) gives complete coverage with probability tending to one. If \(bp_k-\log h_k\to-\infty\), then \(\mathbb E Z=h_k(1-p_k)^b\to\infty\). The absence indicators have nonpositive pairwise covariance because \(1-2p_k\le(1-p_k)^2\). Hence \(\operatorname{Var}Z\le\mathbb E Z\), and complete coverage has probability tending to zero. These two extremes and the finite transition establish the additive probability approximation along arbitrary moving \(bp_k\), by taking subsequences in the extended real line.

## Returning to one \(n\)-leaf tree

Write \(N_{n,k}\) for its number of \(k\)-leaf clades. Explore only nodes with more than \(k\) leaves. The locations of the \(k\)-leaf clades are then known, and their shapes are conditionally independent copies of the \(k\)-leaf tree. For \(k=n^{o(1)}\) the published clade-count estimates give
\[
 \mathbb E N_{n,k}=n\mu_k+O(1),\qquad
 \operatorname{Var}(N_{n,k})\le Cn,\qquad
 \mu_k=\frac{H_{k-1}}{\zeta(2)k(k-1)}.
\]
For the normalization, a uniform leaf is in a size-\(k\) clade with probability \(k\mathbb E N_{n,k}/n\), whose limit is \(H_{k-1}/[\zeta(2)(k-1)]\). This yields \(\mu_k\) as written. The mean error is uniform in the stated range by Lemma 4.1 of the clade-count paper or by the finite occupation estimate. The variance and conditional branching statements are precisely those used in the earlier coverage theorem. [Clade counts, Lemmas 4.1–4.2](https://arxiv.org/html/2505.24821v3#S4) · [Critical occupation law](https://arxiv.org/abs/2412.12319) · [Finite occupation bound, PR #3952](https://github.com/Okidoki9903/unsolved-science/pull/3952) · [Extremal-tree paper, Lemma 3.1](https://arxiv.org/html/2609.24973v1#S3)

In particular \(\mu_kp_k=d_k\) exactly. The selected index tends to infinity and is \(O(\log n)\) by the formula for \(d_k\). At each \(j=k-1,k,k+1\) we have \(n d_j=O(k\log k)\), using the exact adjacent ratio. Thus \(p_j=O(k^3/\!n)\) at these three sizes, by the formula for \(\mu_j\). The uniform mean and variance estimates give
\[
 N_{n,j}p_j-n d_j \ \longrightarrow\ 0 \quad\text{in probability}.
\]
Indeed the bias is \(O(p_j)\) and the variance is \(O(np_j^2)=o(1)\). Conditional coverage is nondecreasing in the sample count. On an event of probability tending to one, that count lies between deterministic integers with products by \(p_j\) equal to \(n d_j+o(1)\). Such endpoints follow from convergence in probability, with integer rounding costing at most \(p_j\). Applying the independent-sample calculation to both endpoints gives the same probability limit. At a finite transition the same sandwich applies to the distribution functions of the number of missing shapes and to the event that some noncaterpillar is missing.

At \(j=k-1\), the definition of \(k\) gives \(n d_j>2\log h_j\) eventually. At \(j=k+1\), the exact ratio gives \(n d_j=O(k/\log k)=o(\log h_j)\). Thus all shapes of size \(k-1\) occur and at least one of size \(k+1\) is absent with probability tending to one. Coverage at size \(j\) implies coverage at every smaller size. Any smaller shape extends to size \(j\) by repeatedly adding a leaf at the root. Its occurrence as a fringe clade follows from the occurrence of its extension. No independence between different sizes is used. Coverage at \(k\) now gives (1).

For fixed real \(x\) and the integer \(n\) specified after (1), \(n d_k=\log h_k+x+o(1)\), since \(d_k\to0\). The ratio \(d_{k-1}/d_k\to\infty\) puts the previous size above \(2\log h_{k-1}\), and all earlier sizes are above their cutoffs by monotonicity. Thus \(k(n)=k\). In particular, a deterministic single-size approximation cannot give a vanishing error along every subsequence. The expected number of absent caterpillars in the **independent fixed-sample model** has the stated factorial moments. The proof in the random tree transfers distributions by concentration and does not assume convergence of its unbounded moments.

## Scope and reproduction

This refines Open Problem 7 for the first missing **ordered** shape under the critical split law. In the unordered convention all oriented caterpillars collapse to a single shape and the least likely shape itself changes. The separate unordered proof gives its transition by a product over shape probabilities. Direct tree recurrences now enclose the finite error for both conventions at 256, 512 and 1,000 leaves. The largest repeated clade concerns a different statistic. [Unordered law](./unordered.md) · [Finite error certificates](./finite.md) · [Earlier repeated-clade result](https://github.com/Okidoki9903/unsolved-science/pull/3951)

Run the exact checks and calculate the index and transition probabilities with the following commands from this directory. The prediction is asymptotic. The finite comparisons use exact rational tree probabilities.

~~~sh
python check.py
python transition.py 9493109
~~~


Exact enumeration checked 23,713 ordered shapes from two through eleven leaves, including the counts in each gap class. A separate occupancy recursion reproduced 602 factorial moments. Two calculations of finite coverage probabilities agreed in all 72 tests for target sizes two through four and host sizes one through 24. One keeps the bit mask of shapes seen in each host subtree and the other uses inclusion–exclusion with the size-count generating function. At 24 leaves the exact probabilities of seeing every three- and four-leaf ordered shape are 0.788483617381 and 0.000247818181, respectively, rounded to 12 decimals. An additional 2,970 exact root comparisons checked the successive harmonic gains. At 9,493,109 leaves the **asymptotic** law gives mass about 0.63212 at ten and 0.36788 at eleven. [Exact checks](./check.py) · [Output](./checks.json) · [Transition calculator](./transition.py)

Lean 4.36.0 proves fringe transitivity, extension and monotonicity of coverage, injectivity of the oriented-caterpillar encoding, and the harmonic gap inequalities for every admissible split. The probability limit and the transfer from independent samples to a single tree have written proofs above. The independent kernel recheck and axiom audit passed on 147 declarations in the combined file, including generated declarations for the inductive types. Run the following from the repository root. [Lean source](./Missing.lean)

~~~sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXB-30006/artifacts/rickydash-first-missing/Missing.lean
~~~
