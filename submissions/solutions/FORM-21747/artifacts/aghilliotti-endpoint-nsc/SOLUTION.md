# A closed non-sequentially-cancelable subspace at the endpoint

Question 5.6 of Enflo, Gurariy and Seoane-Sepúlveda has an affirmative answer. Every infinite-dimensional subspace of class $A_D$ in $C[0,1]$ contains a closed infinite-dimensional subspace $Y$ that is non-sequentially-cancelable at 1. In fact $Y$ is complemented in the given subspace and isomorphic to $c_0$. We work over the reals, and subspace means closed as stipulated on p. 612 of the paper. In the sense of Definition 2.10, we exhibit a strictly increasing sequence converging to 1 on which every nonzero member of $Y$ has only finitely many zeros. [Enflo–Gurariy–Seoane-Sepúlveda, pp. 612, 615 and 623](https://doi.org/10.1090/S0002-9947-2013-05747-9) · [Author-uploaded full text](https://www.researchgate.net/publication/265496236_Some_results_and_open_questions_on_spaceability_in_function_spaces)

## Interpolation inside the given subspace

We use a consequence of the oscillating-spectrum statement in the authors' Theorem 5.5(2). On each $[0,a]$ with $a<1$, the restrictions of the unit ball of $X$ are uniformly equicontinuous. Indeed, every point there is outside the oscillating spectrum, and a finite subcover makes its local equicontinuity uniform. Equivalently, this follows directly from analytic continuation: the map assigning the unique holomorphic extension to $f\in X$ is a linear closed graph map from the Banach space $X$ to the Fréchet space of holomorphic functions on $D$ with the compact-open topology. It is therefore continuous. Uniform bounds on compact disks and Cauchy's formula give equicontinuity on $[0,a]$.

Let $X_0=\{f\in X:f(1)=0\}$, an infinite-dimensional closed subspace. Set $\epsilon_n=2^{-(n+3)}$, with sum $\epsilon=1/4$. Starting with $a_0=0$, we construct normalized $f_n\in X_0$ and real numbers $a_n<t_n<a_{n+1}<1$ with $a_{n+1}>1-2^{-(n+1)}$ and
\[
f_n(t_n)=1,\quad
|f_n(t)|\le\epsilon_n\quad(t\in[0,a_n]\cup[a_{n+1},1]).
\]

For the step at $a_n$, choose finitely many points of $[0,a_n]$ such that every element of the unit ball has value within $\epsilon_n$ of its value at one of these points, uniformly for all $t\in[0,a_n]$. This is possible by equicontinuity and compactness. The common kernel of evaluation at these finitely many points has finite codimension in $X_0$, so we can take a norm-one function in it. Its absolute value is at most $\epsilon_n$ on $[0,a_n]$, and it vanishes at 1. It attains its norm at some $t_n\in(a_n,1)$ by compactness. Replacing the function by its negative if necessary gives value 1 there. Its continuity at 1 permits the choice of $a_{n+1}$ as above.

For each $t$ at most one function can be evaluated inside its interval $(a_n,a_{n+1})$. Consequently
\[
\left\|\sum_{j=m}^n b_jf_j\right\|_\infty
\le (1+\epsilon)\max_{m\le j\le n}|b_j|.
\]
The series defines a bounded synthesis map $S_0:c_0\to X_0$. The evaluation map $E:X_0\to c_0$ is $Ef=(f(t_n))_n$, with norm at most 1. It takes values in $c_0$ since $t_n\to1$ and $f(1)=0$. At row $n$ of $ES_0$, the diagonal entry is 1, and each off-diagonal column $j\ne n$ has absolute value at most $\epsilon_j$, because $t_n$ lies outside the $j$th interval. Therefore $\|ES_0-I\|\le\epsilon<1$. The Neumann series in $\mathcal B(c_0)$ gives the bounded inverse, and
\[
S=S_0(ES_0)^{-1}:c_0\longrightarrow X_0,\qquad ES=I.
\]

## Selecting the subspace

For $b=(b_j)_{j\ge0}\in c_0$ let
\[
(Jb)_{2k}=b_k,\qquad (Jb)_{2k+1}=\sum_{j\ge0}b_jr_k^{j+1},\qquad
r_k=2^{-(k+1)}.
\]
This defines a linear isometry into $c_0$. The odd terms tend to zero by the bound $\|b\|_\infty r_k/(1-r_k)$. They have absolute values at most $\|b\|_\infty$ because $r_k\le1/2$. The even coordinates attain the same supremum as the original sequence. In particular, extraction $A$ of the even coordinates satisfies $AJ=I$.

If $b\ne0$, let $j_0$ be the first index with $b_{j_0}\ne0$. After dividing the odd coordinate by $r_k^{j_0+1}$ its leading term is $b_{j_0}$ and the remainder has absolute value at most $\|b\|_\infty r_k/(1-r_k)\to0$. Thus $(Jb)_{2k+1}\ne0$ for all sufficiently large $k$.

Set $Y=SJ(c_0)$. The map $SJ$ has continuous left inverse $AE$ on $X_0$, so $Y$ is closed and isomorphic to $c_0$. The map $SJAE$ is a bounded projection onto $Y$ in $X_0$. Since $X_0$ is a closed subspace of codimension at most one in $X$, it is complemented in $X$ as well. Finally a nonzero $y=SJb$ satisfies $y(t_{2k+1})=(Jb)_{2k+1}$ and is nonzero eventually. The sequence $(t_{2k+1})$ witnesses the required property.

## Relation to earlier work

The starting uniform equicontinuity and singleton oscillation spectrum are in Enflo–Gurariy–Seoane-Sepúlveda, Theorem 5.5(2). Their Theorem 2.11 constructs a standalone example in $C[0,1]$ by prescribing sample values and their Theorem 2.12 gives a sufficient criterion with a dominant coefficient. The use of a power series with zeros accumulating in its disk is classical in the study of overcomplete sequences, going back to Klee. Here the bounded right inverse for evaluations realizes such sample values inside each prescribed $A_D$ subspace. [Original paper](https://doi.org/10.1090/S0002-9947-2013-05747-9) · [Russo–Somaglia, introduction](https://arxiv.org/abs/1912.08690)

Fonf–Zanco's Theorem 3.1 obtains a common annihilator when the evaluation functionals fail to be relatively norm compact. As a consequence, their theorem settles the separate Question 5.7 negatively. For a Müntz space, the normalized monomials with exponents tending to infinity give $\|\delta_t-\delta_1\|\ge1$ for each $t<1$. Along a sequence $t_n<1$ converging to 1, these evaluations converge pointwise to $\delta_1$, which precludes relative norm compactness. Their theorem supplies a subsequence with a nonzero common annihilator. If the original sequence contains infinitely many terms equal to 1, the kernel of $\delta_1$ already gives the conclusion. This implication uses only the monomials and their exponents. In particular, their result is compatible with the proper NSC subspaces constructed here. [Fonf–Zanco, Theorem 3.1](https://arxiv.org/abs/1402.6247)

The recent results of Xie, Ribeiro and the Hexagon preprint concern different oscillating-spectrum questions in §4. [Xie 2023](https://www.sciencedirect.com/science/article/abs/pii/S0022123623000071) · [Ribeiro 2025](https://arxiv.org/abs/2509.26066) · [Prescribed oscillating spectra and isomorphism types in C[0,1], 2026](https://hexagonmath.org/2611.01020v1)

## Formal verification

The pinned Lean file `NSC.lean` formalizes the construction in the actual real space of continuous functions on the unit interval with the supremum norm. The final theorem `NSC.source_question_5_6` assumes the local equicontinuity away from 1 supplied by the source's Theorem 5.5(2). It derives finite sampling, constructs the peak functions, checks the sampled operator norm defect and the Neumann right inverse, proves nonvanishing of the power series codes, and verifies the literal negation of sequential cancelability for a closed infinite-dimensional subspace. The intermediate theorem `NSC.endpoint_zero_question` also verifies a bounded projection on the endpoint-zero hyperplane. The manuscript identifies Theorem 5.5(2)'s equicontinuity consequence and gives the elementary projection from the original subspace to that hyperplane.
