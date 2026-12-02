# A six-point multivalued quasi-contraction with no fixed point

The fixed-point question in §2 of Khojasteh, Roldán-López-de-Hierro and Moradi has a negative answer. There is a complete six-point metric space and a map with two-element values that satisfies the five-term Hausdorff quasi-contraction condition with coefficient (4/5) and has no fixed point. This also answers the original Question 2.3 of Amini-Harandi. [Khojasteh et al., §2 after Theorem 2.3](https://doi.org/10.1002/mma.4729) · [Amini-Harandi, Definition 2.1 and Question 2.3](https://doi.org/10.1016/j.aml.2011.04.033)

The question concerns maps (T:X\to\mathcal{CB}(X)), where (\mathcal{CB}(X)) is the family of nonempty closed bounded subsets of a complete metric space. Write (d(x,A)=\inf_{a\in A}d(x,a)) and let (H) be the symmetric Hausdorff distance. The condition for every (x,y\in X) is

$$
H(Tx,Ty)\le q M(x,y),\qquad
M(x,y)=\max\{d(x,y),d(x,Tx),d(y,Ty),d(x,Ty),d(y,Tx)\}.
$$

The open question asks whether a fixed point (x\in Tx) exists for every coefficient (q\in[1/2,1)).

## Exact counterexample

On (X=\{0,1,2,3,4,5\}), take the distance matrix and the values of (T) in this order:

$$
d=\begin{pmatrix}
0&14&30&15&23&30\\
14&0&16&29&29&24\\
30&16&0&19&18&30\\
15&29&19&0&30&18\\
23&29&18&30&0&12\\
30&24&30&18&12&0
\end{pmatrix},\qquad
(T0,T1,T2,T3,T4,T5)=(\{1,5\},\{2,4\},\{3,5\},\{0,4\},\{0,3\},\{1,2\}).
$$

The distance matrix is symmetric, with positive off-diagonal entries. For any two distinct endpoints, the smallest sum through a distinct intermediate point is at least the entry for those endpoints. In pair order (01,02,03,04,05,12,13,14,15,23,24,25,34,35,45), those smallest sums are

$$
(44,30,43,42,33,44,29,34,41,45,42,30,30,42,48).
$$

This checks every triangle inequality. The metric is complete because the space is finite. Each set (Ti) is nonempty, closed and bounded, and excludes (i).

The Hausdorff distance is computed by taking the maximum of the point-to-set distances in both directions. These point-to-set distances are minima of exactly two matrix entries. The resulting pair values are:

| Pair | $H$ | $M$ | Pair | $H$ | $M$ | Pair | $H$ | $M$ |
|---|---:|---:|---|---:|---:|---|---:|---:|
| 01 | 16 | 23 | 12 | 19 | 24 | 24 | 18 | 23 |
| 02 | 24 | 30 | 13 | 23 | 29 | 25 | 24 | 30 |
| 03 | 14 | 18 | 14 | 23 | 29 | 34 | 23 | 30 |
| 04 | 18 | 23 | 15 | 18 | 24 | 35 | 18 | 24 |
| 05 | 24 | 30 | 23 | 15 | 19 | 45 | 19 | 24 |

Each pair satisfies (5H\le4M), and (H=0) on the diagonal. In particular (4/5) is the least coefficient for this example, attained on pair (02). This example also gives a counterexample for every (q\in[4/5,1)).

## Prior results and verification

Amini-Harandi's Theorem 2.2 proves existence when (q<1/2). Lu, He and Li's Theorem 3.3 extends the positive result to (q<1/\sqrt[3]{3}). Their Example 4.2 is cyclic and imposes the contraction only between different blocks. For two points (a_1,a_2) in the same block of that example, the image singletons are at distance two, so (H=M=2). It therefore fails the condition of the unrestricted question at every (q<1). The six-point example above provides a negative answer to the universal question and bounds any universal threshold from above by (4/5). The exact universal threshold between the positive range and this bound remains undetermined here. [Lu et al., Theorem 3.3, Definition 4.1 and Example 4.2](https://doi.org/10.2298/FIL2219777L)

The Lean theorem `published_question_negative` proves the negation of the universal result with Mathlib's `MetricSpace`, `CompleteSpace`, `infDist` and `hausdorffDist`. It constructs the metric and the actual set-valued counterexample, checks its hypotheses, and proves the absence of a fixed point. Run `python3 verify.py` from this directory to reproduce the finite arithmetic independently using integers and rational numbers.
