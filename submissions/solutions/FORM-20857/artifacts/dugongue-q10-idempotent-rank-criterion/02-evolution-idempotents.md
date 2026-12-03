# A rank criterion for idempotents in complex evolution algebras

This answers [Unsolved Science FORM-20857](https://unsolvedscience.org/problems/#FORM-20857), Question 10 of the survey by Kaygorodov, Martín González, and Viruel. The question asks for an existence criterion in terms of the structure matrix or graph. The test below applies to every finite-dimensional complex evolution algebra, including those with singular structure matrix. See [the survey, §2.2.2, Question 10](https://arxiv.org/html/2610.22248v1#Thmquestion10).

## The coefficient rank criterion

Let $A$ have natural basis $e_1,\ldots,e_n$. Thus $e_i e_j=0$ when $i\ne j$. Use the column convention $e_i^2=\sum_j c_{ji}e_j$, and let $C=(c_{ji})$ and $r=\operatorname{rank} C$. For a vector $w$, let $w^{[2]}$ denote the vector of coordinate squares. If $r=0$, then $A$ has zero multiplication and its only idempotent is zero. This includes $n=0$.

Suppose $r\ge1$. Choose a rank factorization $C=UV$, with $U$ an $n$-by-$r$ matrix of full column rank and $V$ an $r$-by-$n$ matrix. For example, take independent columns of $C$ for $U$ and use their coordinates for the columns of $V$. Write $z=(y_1,\ldots,y_r,s)$ and define

$$
f_i(z)=\sum_{a=1}^n V_{ia}\left(\sum_{k=1}^r U_{ak}y_k\right)^2-y_i
\quad (1\le i\le r),\qquad
h_j(z)=s y_j-1\quad(1\le j\le r).
$$

Put $B=2^{r+2}$. For each $j$, form a coefficient matrix $M_j(C)$ with rows indexed by monomials $z^\alpha$ of total degree at most $B$. Its columns are the coefficient vectors of

$$
z^\beta p(z),\qquad
p\in\{f_1,\ldots,f_r,h_j\},\qquad |\beta|+\deg p\le B.
$$

In particular the entry in row $z^\alpha$ and column $(p,\beta)$ is the coefficient of $z^{\alpha-\beta}$ in $p$, interpreted as zero if any exponent is negative. Write $b$ for the coefficient vector of the constant polynomial $1$ in the same row order.

**Theorem.** A nonzero idempotent exists if and only if at least one $j$ satisfies

$$
\operatorname{rank}[\,M_j(C)\mid b\,]>\operatorname{rank} M_j(C).
$$

The ranks are taken over $\mathbb C$. The outcome is independent of the chosen rank factorization and natural basis.

**Proof.** The coordinate vector $x$ of an idempotent in the natural basis obeys $x=Cx^{[2]}$. Therefore $x\in\operatorname{im}U$, and there is a unique $y$ with $x=Uy$. Substituting and using injectivity of $U$ gives $y=V(Uy)^{[2]}$. Conversely this equation implies $Uy=C(Uy)^{[2]}$. Also $Uy=0$ holds exactly when $y=0$. The equations $f_1=\cdots=f_r=0$, together with $h_j=0$, therefore specify the idempotents with $y_j\ne0$, using $s=1/y_j$. The union over $j$ covers all nonzero idempotents.

For the degree bound, use the following consequence of Sombra's effective Nullstellensatz. If polynomials of degree at most two in $N\ge2$ variables over $\mathbb C$ have no common zero, then there is an identity $1=\sum_p g_p p$ with $\deg(g_p p)\le2^{N+1}$ for each nonzero summand. To obtain the bound, discard any identically zero polynomial and handle a nonzero constant directly. Homogenize the remaining polynomials to their individual degrees. Every common homogeneous zero has homogenizing coordinate zero, so that coordinate belongs to the radical of the homogeneous ideal by the ordinary Nullstellensatz. Sombra's Theorem 3.19 puts a power of it of degree at most $2^{N+1}$ in the ideal. Take the homogeneous component in that degree and set the homogenizing variable equal to one. This yields the asserted degree bound, including systems with both linear and quadratic equations. See [Sombra, *A Sparse Effective Nullstellensatz*, Theorem 3.19 and the following paragraph](https://www.maia.ub.edu/~sombra/publications/sparse-nss/sparse4.pdf#page=17).

Apply this result to $f_1,\ldots,f_r,h_j$ in $N=r+1$ variables. Each $f_i$ has linear term $-y_i$, so it is nonzero even if its quadratic part vanishes. If the equations have no common zero, the bound gives $1=\sum_p g_p p$ with each summand of degree at most $B$. For nonzero $g_p$, the degree of $g_p p$ is $\deg g_p+\deg p$, so expanding the multipliers into monomials shows that $b$ lies in the column space of $M_j(C)$. Conversely, such column membership gives a polynomial identity for $1$. Evaluation at a common zero would give $1=0$. Thus a chart has a zero exactly when adjoining $b$ increases the rank. The preceding bijection proves the equivalence for every factorization and basis. $\square$

## The role of the coefficients

The unweighted support graph alone cannot decide the question, even when paired with dimension and rank. In the same column convention, let

$$
C_+=\begin{pmatrix}1&1\\1&1\end{pmatrix},\qquad
C_-=\begin{pmatrix}1&-1\\1&-1\end{pmatrix}.
$$

Both have every entry nonzero, rank one and image $\mathbb C(1,1)$. All idempotents therefore have the form $x=(a,a)$. For $C_+$ the equation is $a=2a^2$ and $a=1/2$ gives a nonzero idempotent. For $C_-$ the equation is $a=0$, so no nonzero idempotent exists.

## Polynomial feasibility and its converse

The decision problem is polynomial-time many-one equivalent to feasibility of a finite polynomial system over $\mathbb C$. This holds for exact arithmetic inputs over $\mathbb C$ and for binary rational inputs with solutions still sought over $\mathbb C$. For the forward reduction, use the $n$ polynomials $(Cx^{[2]})_i-x_i$ and one further polynomial $\sum_i s_i x_i-1$. Given a nonzero solution $x$ of the idempotent equations, choose a nonzero coordinate and use its inverse for the corresponding $s_i$, with all other $s_i$ zero. This verifies the extra equation. Conversely that equation forces $x\ne0$. This reduction has polynomial size. The coefficient rank test is a separate decision procedure with a degree cutoff exponential in $r$.

For the reverse reduction, first replace each arithmetic gate of the input by a variable and its defining equation, and add equations setting the designated outputs to zero. Addition and multiplication gates give equations of degree at most two. For sparse inputs with binary exponents, use repeated squaring to obtain the circuits in polynomial size. Denote the resulting equations by $q_j(y)=0$, with $1\le j\le m$. Homogenize to degree two, writing $q_j^{h}(t,y)=t^2q_j(y/t)$ as a polynomial.

On the vector space $W$ with coordinates $(t,y,s_1,\ldots,s_m)$, define a commutative bilinear product by polarizing the homogeneous quadratic map

$$
Q(t,y,s)=\bigl(t^2,\,ty,\,(t s_j+q_j^h(t,y))_{j=1}^m\bigr).
$$

The square of a vector is $Q$ of that vector. At an idempotent, $t=t^2$ gives $t=0$ or $t=1$. If $t=0$, the equations on $y$ first give $y=0$. Homogeneity then gives $s=0$. If $t=1$, the equation on $y$ is automatic and the equations on $s$ are exactly $q_j(y)=0$. Every solution thus yields the nonzero idempotent $(1,y,0)$, and every nonzero idempotent yields a solution.

To obtain an evolution algebra, let $L$ be the injective map whose coordinates are all coordinate forms on $W$ and all pairwise sums of distinct coordinate forms. The identity $2ab=(a+b)^2-a^2-b^2$ gives a linear map $D$ such that $Q(w)=D(L(w)^{[2]})$. Give the ambient space $E$ of the values of $L$ the product

$$
u*v=L D(u\odot v),
$$

where $\odot$ multiplies coordinates. Distinct standard basis vectors have product zero, so this basis is natural. The square equation and polarization show that $L$ is an injective algebra homomorphism. Every ambient product lies in $L(W)$. In particular any idempotent of $E$ equals its square and belongs to $L(W)$, so its preimage is an idempotent of $W$. This is the required equivalence. The output dimension is quadratic in $\dim W$, and its structure matrix can be written in polynomial size. For rationals, forming $L$ and $D$ uses fixed rational scalars and polynomially many sums. The coefficient bit lengths remain polynomial in the input length. The use of natural coordinates follows the evolution-envelope construction of [Costoya, Fernández Ouaridi, and Viruel, §2](https://arxiv.org/html/2609.32784v1#S2).

The earlier [MathProofs argument, §1](https://github.com/Dugongue/MathProofs/blob/main/EvolutionEmbeddingAndFunctoriality/Results.md) uses one auxiliary variable per coordinate and a general effective Nullstellensatz bound. The test here works in the image of the structure matrix and uses the bound for quadratic equations. Related prior work proves existence for regular complex evolution algebras and gives explicit singular counterexamples to the separate solvability criterion. See [García-Martínez and Pérez-Rodríguez, Theorem 3.5](https://doi.org/10.1007/s00013-026-02251-0) and [Hu and Wen](https://arxiv.org/abs/2609.25023).
