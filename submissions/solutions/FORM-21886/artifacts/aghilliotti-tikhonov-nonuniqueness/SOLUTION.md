# Nonuniqueness at every sufficiently small Tikhonov parameter

The uniqueness part of Hao's open question has a negative answer. One compact scalar variational inequality has a continuous pseudomonotone operator and a unique solution, while its Tikhonov regularization has at least two distinct solutions for every \(0<\varepsilon<1/1296\). For every integer \(J\ge1\), the same example has at least \(J\) distinct regularized solutions whenever \(0<\varepsilon<(10J+10)^{-4}\). [Nguyen Thanh Hao, §3, pp. 288–289](https://math.ac.vn/uploads/files/0603283.pdf#page=7) · [Pham Duy Khanh, §2](https://doi.org/10.1080/00036811.2011.577743)

Let \(K=[-1,-1/2]\). Put
\[
 h(u)=u^4\bigl(2-\cos(2\pi/u)\bigr) \quad (u\ne0),\qquad h(0)=0,
 \quad F(x)=-x\,h(x+1).
\]
Continuity at \(u=0\) follows from \(0\le h(u)\le3u^4\). On \(K\), \(F(-1)=0\) and \(F(x)>0\) for \(x>-1\). If \(y\ge x\), then \(F(y)(y-x)\ge0\). If \(y<x\) with both points in \(K\), then \(x>-1\), and \(F(x)(y-x)<0\), so the antecedent in the pseudomonotonicity implication is false. Therefore \(F\) is pseudomonotone on \(K\) in the sense used in the source. The point \(-1\) solves \(\operatorname{VI}(K,F)\); it is its unique solution, since any \(x>-1\) fails the inequality with \(y=-1\).

Write \(e_n=n^{-4}\) for positive integers \(n\). At \(v_n=1/n\) one has \(h(v_n)=e_n\), and at \(w_n=1/(n+1/2)\) one has
\[
 h(w_n)=\frac{3}{(n+1/2)^4}>e_{n-1}\qquad(n\ge6).
\]
For the inequality, \(n+1/2\le(13/10)(n-1)\) at \(n\ge6\), and \((13/10)^4<3\).

Fix any \(0<\varepsilon<e_6=1/1296\) and choose the smallest \(n\ge6\) with \(e_n\le\varepsilon\). Such an \(n\) exists because \(e_n\to0\). It is at least 7, and
\[
 h(v_{n+1})=e_{n+1}\le e_n\le\varepsilon<e_{n-1}<h(w_n),
 \qquad h(v_n)=e_n\le\varepsilon .
\]
The intermediate value theorem supplies one point \(u_1\in[v_{n+1},w_n)\) and another \(u_2\in(w_n,v_n]\) with \(h(u_1)=h(u_2)=\varepsilon\). Both lie in \((0,1/2)\). As
\[
 F(x)+\varepsilon x=-x\bigl(h(x+1)-\varepsilon\bigr),
\]
the distinct points \(u_1-1,u_2-1\) lie in \(K\) and have regularized operator value zero, hence solve \(\operatorname{VI}(K,F+\varepsilon I)\).

To prove the multiplicity bound, fix \(J\ge1\) and \(0<\varepsilon<(10J+10)^{-4}\). The same minimal \(n\) now satisfies \(n>10J+10\). For each \(m=n,\ldots,n+J-1\),
\[
 m+1/2\le n+J-1/2 < \tfrac{13}{10}(n-1).
\]
Consequently, \(h(w_m)>e_{n-1}>\varepsilon\), while \(h(v_m)=e_m\le e_n\le\varepsilon\). The intermediate value theorem gives a root on each \([w_m,v_m]\). Those intervals are pairwise disjoint because \(v_{m+1}<w_m\). The corresponding points in \(K\) are distinct regularized solutions.

## Relation to earlier results

Hao's Examples 3.1–3.2 exhibit nonuniqueness at a parameter chosen for each example. His revision note credits Tam–Yao–Yen with refuting the separate pseudomonotonicity part. Khanh's Theorems 3.2 and 3.5 prove uniqueness on \(\mathbb R^n\) for a positive smooth factor times a nonsingular affine operator with specified matrix properties. Our compact domain and operator have a different form. In particular, at its unique zero, \(F(-1+u)/u\to0\), whereas in one dimension a positive continuous factor times a nonsingular affine map has a nonzero limit of this quotient. Khanh's later Theorem 5.1 and Remark 5.8 give uniqueness for feasible pseudomonotone linear complementarity problems. [Tam–Yao–Yen (2008)](https://doi.org/10.1007/s10957-008-9376-4) · [Khanh (2012), §3](https://doi.org/10.1080/00036811.2011.577743) · [Khanh (2014), §5](https://doi.org/10.1007/s11590-013-0659-9)

The solution sets still converge to the sole original solution as \(\varepsilon\) decreases to zero. For the parameters above, the regularized operator is strictly negative at the left endpoint and strictly positive at the right endpoint, so every regularized solution is an interior zero. Each such zero satisfies \(0<x+1\le\varepsilon^{1/4}\), because \(h(u)\ge u^4\). Hung–Muu's abstracts and their subsequent papers describe selection of a unique limit of Tikhonov trajectories for pseudomonotone equilibrium bifunctions. [Hung–Muu (2011)](https://doi.org/10.1016/j.na.2011.05.091) · [Hung–Muu (2012)](https://tckh.dlu.edu.vn/index.php/tckhdhdl/article/view/196) · [Dinh–Muu (2011), §4](https://doi.org/10.1155/2011/646452) · [Hung–Long–Muu, introduction](https://doi.org/10.1080/01630563.2013.813857)

## Verification

The accompanying Lean file proves continuity, pseudomonotonicity, the closed convex domain, and the unique original solution. Its theorem `Tikhonov.problem_uniqueness` proves two distinct regularized solutions for every \(0<\varepsilon<1/1296\). The theorem `Tikhonov.eventually_many_solutions` produces an injective family indexed by `Fin J` with the stated bound. Both use the real intermediate value theorem.
