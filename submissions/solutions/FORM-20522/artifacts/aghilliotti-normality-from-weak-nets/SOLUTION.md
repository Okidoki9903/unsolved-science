# A norm-one weak-null increasing net for every nonnormal closed cone

Glück's Open Problem 6.2 asks whether a closed cone is normal if weak convergence of an increasing net always implies norm convergence. The answer is yes, even with the assumption restricted to norm-bounded nets. Every nonnormal cone in an ordered real Banach space admits a weakly null increasing net whose norm is identically one. [Source](https://arxiv.org/abs/2409.19768)

## A finite-codimensional slice lemma

Suppose \(X\) is a real Banach space ordered by a closed, convex, pointed cone \(C\), and \(u\in C\) has norm-unbounded order interval \([-u,u]\). Let
\[
E=\{x:\ -tu\le x\le tu\text{ for some }t\ge0\},
\qquad p(x)=\inf\{t\ge0:\ -tu\le x\le tu\}.
\]
Closedness of \(C\) ensures that the infimum is attained in each nonempty admissible set. The cone axioms imply that \(E\) is a vector space and the symmetry, homogeneity and triangle properties of \(p\). Pointedness yields definite positivity of \(p\). Thus \(p\) is a norm on \(E\), with unit ball \([-u,u]\). Completeness of \((E,p)\) is unnecessary.

Let \(V\) be any linear subspace of \(E\) on which the \(p\)-unit ball is norm unbounded in \(X\). We show that cutting \(V\) by the kernel of one \(\phi\in X'\) preserves this unboundedness. Suppose instead that
\[
\|x\|_X\leq Kp(x) \qquad(x\in V\cap\ker\phi).
\]
If \(\phi\) vanishes on \(V\), this already contradicts unboundedness. Otherwise, choose \(v\in V\) with \(\phi(v)=1\).

If \(|\phi|\) is bounded by \(M\) on the \(p\)-unit ball of \(V\), then for \(p(x)\leq1\) we have
\[
\|x\|_X\leq
Kp(x-\phi(x)v)+|\phi(x)|\|v\|_X
\leq K(1+Mp(v))+M\|v\|_X.
\]
This again contradicts unboundedness.

If \(|\phi|\) is unbounded there, choose \(x_n\in V\) with \(p(x_n)\leq1\) and \(|\phi(x_n)|\geq n+1\). Put \(w_n=x_n/\phi(x_n)\). Then \(\phi(w_n)=1\) and \(p(w_n)\leq 1/(n+1)\). As \(w_n-w_m\) lies in the kernel, its original norm is at most \(K((n+1)^{-1}+(m+1)^{-1})\). The sequence converges in \(X\) by completeness. The shrinking symmetric order bounds on \(w_n\) and closedness of \(C\) force the limit to be zero. Continuity of \(\phi\) forces its value on the limit to be one, a contradiction.

Starting from \(V=E\) and applying this argument once per member of a finite set \(F\subset X'\) proves that \([-u,u]\cap\bigcap_{\phi\in F}\ker\phi\) is norm unbounded.

## The net

Suppose \(C\) is nonnormal. Some \([0,u]\) is norm unbounded. Indeed, failure of normality gives \(0\le b_n\le v_n\) with \(\|b_n\|\ge n\) and \(\|v_n\|\le 2^{-n}\) after rescaling. Then \(u=\sum_n v_n\) exists in \(X\), and order closedness gives \(u-v_n\in C\) for every \(n\), so \(b_n\in[0,u]\). In particular \([-u,u]\) is norm unbounded.

Given a finite set \(F\subset X'\), an \(\epsilon>0\) and any \(\eta>0\), there is \(y\in X\) with
\[
\|y\|_X=1,\qquad \delta u\le y\le\eta u\text{ for some }\delta>0,
\qquad |\phi(y)|\le\epsilon\quad(\phi\in F).
\]
To construct it, choose \(s>0\) with \(2s\le\eta\) and \(s|\phi(u)|\le\epsilon\) for every \(\phi\in F\). The slice lemma gives \(z\in\bigcap_{\phi\in F}\ker\phi\) with \(p(z)\le s/2\) and \(\|z\|_X>1+s\|u\|_X\). Then \(w=su+z\) lies between \((s/2)u\) and \((3s/2)u\), and \(\|w\|_X>1\). Set \(y=w/\|w\|_X\). The stated bounds follow with \(\delta=s/(2\|w\|_X)\).

Let the directed index set \(I\) consist of triples \((F,\epsilon,y)\) with finite \(F\subset X'\), \(\epsilon>0\), \(\|y\|_X=1\), \(\delta u\le y\le u\) for some \(\delta>0\), and \(|\phi(y)|\le\epsilon\) for \(\phi\in F\). Order the triples by
\[
(F,\epsilon,y)\preceq (F',\epsilon',y')
\quad\Longleftrightarrow\quad
F\subseteq F',\quad \epsilon'\le\epsilon,\quad y'\le y .
\]
The construction above gives nonemptiness. For two given indices, take the union of their finite sets, the minimum tolerance, and \(\eta=\min(1,\delta_1,\delta_2)>0\), where \(y_i\ge\delta_i u\). The new triple is an upper bound for both. Hence \(I\) is directed.

The net \(-y_{(F,\epsilon,y)}=-y\) is increasing and has norm one throughout. For each fixed \(\phi\in X'\) and each tolerance, there is an index with \(F\ni\phi\) and with a smaller tolerance. Every subsequent index keeps \(\phi\) and the bound on its value, so this net converges weakly to zero. It cannot converge in norm to any point. Norm convergence implies weak convergence to the same limit, and continuous linear functionals separate points. This proves the contrapositive of the claimed implication and covers the bounded-net variant posed by the source.

## Prior scope

Glück's Theorem 6.3 proves the implication under the additional hypothesis that the bidual wedge is pointed. The construction above permits all closed pointed cones on \(X\), including the cones for which the positive dual functionals do not have norm-dense linear span. Cobzaş and Rus use principal order ideals and their order-unit norm to characterize normality via Thompson completeness. Their Theorems 4.7 and 4.20 already imply the affirmative answer to Glück's separate Problem 3.2 via upper self-completeness in the Thompson metric. Their result concerns order metric completeness. The weak-null net above answers Problem 6.2. [Thompson metric](https://arxiv.org/abs/1309.5195)


## Lean certificate

The main theorem WeakNets.problem_6_2 specifies a nonempty directed index, an increasing norm-one net for every nonnormal space, convergence to zero in Mathlib's weak topology, and absence of a norm limit. The order-closed topology assumption in Lean is precisely closedness of the order relation. In the source model this follows from closedness of the cone and continuity of subtraction. The formal proof uses the rank-one kernel argument above without introducing an order-unit topology.
