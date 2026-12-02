# The smallest missing unordered clade also has a two-point law

Let \(U_n\) be the smallest number of leaves in an **unordered** shape absent as a fringe clade of one critical beta-splitting tree with \(n\) leaves. Two explicitly computable adjacent integers contain \(U_n\) with probability tending to one. The probabilities assigned to them require only the distribution of a single split tree at the candidate size. Every nondegenerate two-point probability is attained along a subsequence. The ordered companion proof has a simpler transition formula coming from the many orientations of one rare shape. [Aldous and Janson, open problem 7](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Prior first-order theorem and extremal unordered shapes](https://arxiv.org/html/2609.24973v1) · [Ordered case](./proof.md)

Write \(\mathcal U_k\) for the unordered shapes of size \(k\), \(p(T)\) for their probabilities, and \(\mu_k=H_{k-1}/[\zeta(2)k(k-1)]\) for the limiting clade count per leaf. Set
\[
 F_k(t)=\prod_{T\in\mathcal U_k}(1-e^{-t p(T)}),\qquad
 \ell_k=2+2\log_2 H_{k-1}.
\]
Let \(k=k(n)\) be the first \(k\ge3\) with \(F_k(n\mu_k/\ell_k)\le1/2\). The approximating law puts mass \(F_k(n\mu_k)\) at \(k+1\) and the rest at \(k\). Its total variation distance from the law of \(U_n\) is
\[
 O\!\left(\frac{1+\log H_{k-1}}{H_{k-1}}\right)
     + n^{-1/3+o(1)}. \tag{1}
\]
This is an asymptotic order bound with unspecified constants. At a single size in the transition range there is a stronger absolute error bound \(n^{-1/3+o(1)}\) for \(\mathbb P(U_n>k)-F_k(n\mu_k)\). The number of factors in the product at the selected size is \(n^{o(1)}\). These statements apply to the critical split law with the order forgotten consistently.

## Replacing the random number of clades

Set \(B=N_{n,j}\), the number of clades of size \(j\), and \(t=n\mu_j\). Conditional on their locations the clades have independent unordered \(j\)-shape labels. Coverage of every shape of size \(j\) implies coverage of all smaller shapes, since adjoining a leaf at a new root extends every smaller shape. Thus \(\mathbb P(U_n>j)\) is the probability of collecting every label in \(B\) independent draws. For this one-size calculation we may generate \(B\) first and then use an independent infinite list of labels. A Poisson count \(P\) of mean \(t\) using the same list has full-coverage probability \(F_j(t)\), by independent Poisson splitting. [Size counts and conditional branching](https://arxiv.org/html/2609.24973v1#S3) · [Mean and variance estimates](https://arxiv.org/html/2505.24821v3#S4) · [Normalization from a uniform leaf](./proof.md)

Uniformly for \(3\le j\le C\log n/\log\log\log n\), with fixed \(C\), we have \(|\mathbb E B-t|=O(1)\), \(\operatorname{Var}B=O(n)\), \(t=n^{1-o(1)}\), and \(K_j=|\mathcal U_j|\le4^j=n^{o(1)}\). Let \(b_-=\lfloor t-n^{2/3}\rfloor\) and \(b_+=\lceil t+n^{2/3}\rceil\). They are positive eventually. Chebyshev's inequality for both counts puts them in \([b_-,b_+]\) except with probability \(O(n^{-1/3})\). Coverage can change between these sample counts only if a label is absent at \(b_-\) but appears by \(b_+\). A union bound gives
\[
 \sum_T (1-p(T))^{b_-}\{1-(1-p(T))^{b_+-b_-}\}
 \le (b_+-b_-)\sum_T p(T)e^{-b_-p(T)}
 \le \frac{(b_+-b_-)K_j}{e b_-}.
\]
The last step maximizes \(u e^{-b_-u}\) for \(u\ge0\). Consequently
\[
 |\mathbb P(U_n>j)-F_j(n\mu_j)|\le n^{-1/3+o(1)}. \tag{2}
\]
The argument uses the earlier uniform clade-count estimates. It does not replace the counts for different sizes by independent random variables.

## Why neighboring thresholds separate

There is a unique \(b_j>0\) with \(F_j(b_j)=1/2\). Write \(L_j=b_j/\mu_j\). When a new root has a leaf and a \(j\)-leaf child of shape \(T\), the resulting unordered shape has probability \(g_jp(T)\), where \(g_j=(j+1)/(j H_j)\) for \(j\ge2\). The two child sizes are unequal and their two possible orders add. The extensions of distinct \(T\)'s are distinct. Taking just their factors in the product for size \(j+1\) gives \(F_{j+1}(t)\le F_j(g_jt)\). Evaluating at \(t=b_j/g_j\) yields the essential separation
\[
 \frac{L_{j+1}}{L_j}\ge\frac{\mu_j}{g_j\mu_{j+1}}
             =\frac{j H_{j-1}}{j-1}. \tag{3}
\]
This uses all possible shapes at one size. It does not depend on how many distinct nearly least-likely unordered shapes there are.

For fixed \(j\), dividing a Poisson process into \(r\) independent intervals of equal intensity \(s\) gives
\[
 1-F_j(rs)\le (1-F_j(s))^r. \tag{4}
\]
If any one interval contains all shapes, their union does also. At intensity \(z b_j\) with \(z\ge1\), the probability of incomplete coverage is at most \(2^{-\lfloor z\rfloor}\). When \(0<z<1\), put \(r=\lfloor1/z\rfloor\). Then \(F_j(r z b_j)\le1/2\), so (4) gives \(F_j(z b_j)\le1-2^{-1/r}\le(\log 2)/r\).

For completeness, let \(p^*_j\) denote the minimum unordered atom. Using that single shape and then a union bound on all shapes gives
\[
 \frac{\log2}{p^*_j}\le b_j\le\frac{\log(2K_j)}{p^*_j}.
\]
The published least-shape theorem gives \(-\log p^*_j\sim j\log\log j\). This also follows here by bounding \(p^*_j\) between the ordered minimum \(p_j\) and the total mass \(2^{j-2}p_j\) of the unordered caterpillar. Every unordered shape has at least one ordered representative. The ordered product in the companion proof has \(-\log p_j\sim j\log\log j\), since \(\sum_{i<j}\log H_i\sim j\log\log j\). Thus \(\log L_j\sim j\log\log j\). The index in the statement is equivalently the first \(k\) with \(n\le\ell_k L_k\). The thresholds are increasing by (3), and the two adjacent threshold asymptotics give \(k\sim\log n/\log\log\log n\). In particular (2) applies to \(k-1,k,k+1\). [Least likely unordered shape, Lemma 2.4](https://arxiv.org/html/2609.24973v1#S2.SS2)

For the preceding size \(n/L_{k-1}>\ell_{k-1}\) eventually. By (4) the product fails to cover with probability \(O(H_{k-2}^{-2})\). For the next size, (3) gives \(n/L_{k+1}\le\ell_k(k-1)/(kH_{k-1})\). The small-\(z\) bound therefore gives coverage probability \(O(\ell_k/H_{k-1})\). Applying (2) shows that the mass outside the candidate pair is bounded by these same errors and \(n^{-1/3+o(1)}\). At the middle size, (2) estimates the exact tail. Moving all lower outside mass to \(k\) and all upper outside mass to \(k+1\) costs at most that outside mass in total variation. The resulting mass at \(k+1\) is exactly the tail \(\mathbb P(U_n>k)\). Replacing it by \(F_k(n\mu_k)\) proves (1).

## Every split of the two masses can occur

Fix \(0<p<1\). Let \(t_k\) be the unique solution \(F_k(t_k)=p\) and take \(n=\lfloor t_k/\mu_k\rfloor\). The two bounds derived from (4) show that \(t_k/b_k\) is bounded above and away from zero by constants depending only on \(p\). By (3), all earlier sizes exceed their selection thresholds (it suffices to check \(k-1\), since \(\ell_j L_j\) is increasing), and \(k\) satisfies its own threshold. Here \(n/L_{k-1}\) grows at least as a constant times \(H_{k-2}\), which dominates \(\ell_{k-1}\). Thus \(k(n)=k\) for large \(k\). Rounding the sample parameter changes \(F_k\) by at most \(1-e^{-\mu_k}\), using a common Poisson process and bounding the probability of any extra draw. Since \(\mu_k\to0\), (1) gives \(\mathbb P(U_n=k+1)\to p\). No single integer can approximate \(U_n\) with probability tending to one over every \(n\).

## Computational scope

The unordered split recursion constructs the shape probabilities without leaf labels. Equal-child splits have an additional factor of two only when the two child shapes differ. The calculator groups exactly equal rational probabilities and records their multiplicities before evaluating the product numerically. A product over all distinct shapes can grow large, even though its size is subpolynomial in the host leaf count at the asymptotic transition. The proof gives no elementary limiting expression for these products after normalizing by a single rare shape. Direct finite-tree recurrences enclose the actual probability error at 256, 512 and 1,000 leaves. The asymptotic two-point theorem is a written argument for mathematical review. [Finite-tree verification](./finite.md)

## Exact checks and calculator

The checker independently forgot the orientations of 23,713 ordered trees and recovered all 398 unordered shape probabilities through eleven leaves. It checked the extension multiplicities of 8,861 shapes through fifteen leaves, 390 finite first-arrival bounds, 36 independent-batch inequalities, and 120 exact whole-tree coverage probabilities by both root-mask recursion and inclusion–exclusion. At 24 leaves the exact probabilities of seeing every unordered four- and five-leaf shape are 0.399736691562 and 0.025155888346, respectively, rounded to twelve decimal places. At 10,000 leaves the asymptotic approximation uses sizes eight and nine, with masses 0.14869 and 0.85131. These last numbers are model predictions without a certified finite error bar. [Exact output](./unordered-checks.json) · [Independent checks](./check_unordered.py) · [Calculator](./unordered.py)

~~~sh
python check_unordered.py
python unordered.py 10000
~~~

The Lean file includes the finite first-arrival witness, the obstruction from independent batches at the level of events, and the product-subset bound. The probabilistic use of independence, concentration, and the asymptotic estimates are in the written proof. [Lean source](./Missing.lean)
