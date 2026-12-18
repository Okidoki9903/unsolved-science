# Set-theoretic equations for two-slice triangle tensor networks

This proves the equal-outer-bond case of Gesmundo’s Problem 19, with a two-dimensional local factor at the vertex incident to the two equal bonds. The input is a pair of complex matrices. The proof gives both a divisibility test and a finite matrix of explicit polynomial coefficients whose maximal minors cut out the network variety. [Original problem](https://arxiv.org/html/2304.10570v1#Thmproblem19)

## Statement

Let $a,b,u,v\geq 1$ and put $m=ab$. Take a triangle with edge dimensions $a,a,b$, and local dimensions $2,u,v$, respectively, with the dimension-two vertex incident to the two edges of dimension $a$. Write its tensor network variety as $\mathcal T\subseteq\mathbb C^2\otimes\mathbb C^u\otimes\mathbb C^v$. It is the Zariski closure of the tensors obtained by applying arbitrary local linear maps to the graph tensor.

Identify a tensor with the homogeneous pencil $P(x,y)=xP_0+yP_1$ of size $u\times v$. For $1\leq s\leq b$, write $j_s=m-b+s$. Then $P\in\mathcal T$ if and only if both of the following conditions hold.

- The horizontal flattening $[P_0\;P_1]$ and the vertical flattening $[P_0^{\mathsf T}\;P_1^{\mathsf T}]^{\mathsf T}$ each have rank at most $m$.
- There is a nonzero binary form $Q$ of degree $a$ such that $Q^s$ divides every $j_s$-minor for each $s$.

$$
 Q^s\mid F\qquad(F\text{ a }j_s\text{-minor of }P,\quad 1\leq s\leq b). \tag{1}
$$

Every polynomial divides the zero polynomial. If $j_s>\min(u,v)$, there are no minors of that size. If $u,v\leq m$, the flattening bounds hold automatically and (1) is the entire test. The two conditions include singular pencils and the zero pencil in every size.

## The critical case is a matrix-pencil closure

First let $u=v=m$ and use the two other local spaces $\mathbb C^a\otimes\mathbb C^b$. Label the indices on the two equal bonds by $i,k$, and the remaining bond index by $j$. Expanding the graph tensor gives
$$
 \sum_{i,k=1}^a\sum_{j=1}^b
 (e_i\otimes e_k)\otimes(e_i\otimes f_j)\otimes(e_k\otimes f_j).
$$
The linear map at the dimension-two vertex replaces $e_i\otimes e_k$ by a pair of coefficients. Therefore the resulting pencil, before applying the other two local maps, is $K(x,y)\otimes I_b$, with $K$ an arbitrary $a\times a$ pencil. The other local maps act by arbitrary constant matrices on its left and right.

On a dense open set of parameters, those two maps are invertible and $K$ has an invertible coefficient and a simple generalized spectrum. This open set is nonempty, as seen by taking one coefficient equal to $I_a$ and the other diagonal with distinct entries. After reducing the invertible coefficient to the identity and diagonalizing the other one, the pencil $K\otimes I_b$ becomes
$$
 \operatorname{diag}(\ell_1 I_b,\ldots,\ell_a I_b),
 \tag{2}
$$
where the nonzero linear forms $\ell_i$ have distinct roots in $\mathbb P^1$. Each such diagonal pencil and each of its invertible left-right transforms is itself obtained from the network. The generic image is dense in the entire image closure because the network parametrization is polynomial and its parameter space is irreducible. Hence the critical network variety is the closure of the invertible left-right transforms of (2).

## Necessity and explicit equations

For (2), every nonzero $j_s$-minor is a product of $j_s$ of the diagonal entries. The entries outside the $i$-th group number $m-b$. Thus at least $s$ selected entries come from each group, and each minor is divisible by $(\prod_i\ell_i)^s$. The Cauchy–Binet formula preserves these divisibilities under constant left-right multiplication.

Here are explicit polynomial equations for the existence of the single form $Q$ in (1). They also prove that the existence condition is closed. The construction works in any size.

Write $H_j=\mathbb C[x,y]_j$, put $d_s=j_s-as=(a-1)(b-s)$, and write $Q=\sum_{i=0}^a q_i x^{a-i}y^i$. For each $j_s$-minor $F$, adjoin the coefficient column of $F$ to the monomial-basis matrix of the multiplication map $H_{d_s}\to H_{j_s}$, $B\mapsto Q^sB$. The unaugmented matrix has rank $d_s+1$ whenever $Q\ne0$, by the absence of zero divisors in $\mathbb C[x,y]$. Thus $Q^s\mid F$ holds exactly when all $(d_s+2)$-minors of the augmented matrix vanish. Denote these augmented minors, for all $s$ and $F$, by $R_i(q;P)$. Each is homogeneous in $q$, of degree $e_i=s(d_s+1)$, and has coefficients polynomial in $P_0,P_1$.

For an explicit finite elimination, set $e=\max_{1\leq s\leq b}s(d_s+1)$ and $D=(a+1)(e-1)+1$. In the ring $S=\mathbb C[q_0,\ldots,q_a]$, take the matrix in monomial bases of
$$
 \bigoplus_i S_{D-e_i}\ \longrightarrow\ S_D,\qquad
 (B_i)_i\longmapsto \sum_i B_i R_i(q;P).
 \tag{3}
$$
The equations in the entries of $P$ are all minors of this matrix of size $\dim S_D=\binom{D+a}{a}$. When there are fewer columns than this size, there are no equations.

To verify the elimination, fix $P$. If there is a common projective zero of the $R_i$, evaluation at any nonzero representative of that zero is a nonzero linear functional on $S_D$ which kills the image of (3). Conversely, suppose there is no common projective zero. The degree-$e$ monomial multiples of the $R_i$ are then also without a common projective zero. One can choose $a+1$ linear combinations $G_0,\ldots,G_a$ of those multiples with no common projective zero. Indeed, at each stage choose a combination that does not vanish identically on any irreducible component of the current projective common zero set. Each component excludes a proper linear subspace of the available coefficients, and finitely many proper subspaces cannot fill a complex vector space. Each step lowers the dimension by at least one, starting at dimension $a$.

The $G_j$ are a homogeneous system of parameters in the polynomial ring on $a+1$ variables. Such a system is a regular sequence because the polynomial ring is Cohen–Macaulay. Its quotient has Hilbert series $(1+t+\cdots+t^{e-1})^{a+1}$, by successively multiplying the Hilbert series by $1-t^e$ along the regular sequence. In particular the degree-$D$ quotient vanishes. Since each $G_j$ is in the ideal of the $R_i$, the degree-$D$ part of that ideal is all of $S_D$, and (3) is surjective. Thus (3) has deficient rank precisely when a nonzero $Q$ works. Its minors give coefficient-only equations, with no existential parameters. This closedness extends the necessity from (2) to the whole critical network.

## Sufficiency including singular pencils

Let a critical $m\times m$ pencil $P$ satisfy (1). Let $r$ be its normal rank, meaning its rank over the rational function field of the parameter, and put $h=m-r$. At a projective point $p$, use an affine coordinate vanishing there and take local Smith form. Write $0\leq e_1\leq\cdots\leq e_r$ for the valuations of its nonzero Smith factors. For $j\leq r$, the smallest valuation among the $j$-minors is $e_1+\cdots+e_j$. This follows by reducing to Smith form over the local discrete valuation ring. Invertible local row and column operations preserve the ideal generated by the $j$-minors. For $j>r$, all the $j$-minors vanish identically.

Let $W_i(p,P)$ be the $i$-th Weyr entry at $p$, the number of regular Kronecker blocks at $p$ of length at least $i$. Then
$$
 W_i(p,P)=\#\{\nu\leq r:e_\nu\geq i\}.
 \tag{4}
$$
Indeed, a length-$d$ regular block at $p$ contributes one positive exponent $d$ and $d-1$ zero exponents. Its determinant has order $d$, and its superdiagonal gives a unit minor of size $d-1$. A regular block at another point is a unit block locally. Left and right singular Kronecker blocks have a full-normal-rank unit minor at every projective point and contribute only zero valuations among the nonzero Smith factors. The same argument at infinity uses the other affine chart.

Factor $Q$ into linear forms. Write $k_p$ for the multiplicity of a root $p$. For each root, (1) says that the $j_s$-minors have valuations at least $k_p s$. Set $c=b-h$. If $c\leq 0$, then all $j_s$ exceed $r$ and these conditions are automatic. If $c>0$, the conditions at a fixed root of multiplicity $k=k_p$ are
$$
 \sum_{\nu=1}^{r-t} e_\nu+kt\ \geq\ kc
 \qquad(0\leq t<c).
 \tag{5}
$$
In fact $t=r-j_s=c-s$ ranges over these indices precisely when $j_s\leq r$. The same inequality holds automatically for $c\leq t\leq r$. Moreover
$$
 \min_{0\leq t\leq r}\left(\sum_{\nu=1}^{r-t}e_\nu+kt\right)
 =\sum_{\nu=1}^r\min(e_\nu,k)
 =\sum_{i=1}^{k}W_i(p,P).
$$
The minimum comes from paying $k$ for exponents greater than $k$ and paying the actual exponent for the others. Thus for either sign of $c$ the conditions at $p$ are equivalent to
$$
 \sum_{i=1}^{k_p}W_i(p,P)\ \geq\ k_p(b-h).
 \tag{6}
$$

Construct a regular pencil $L_Q$ with $b$ Jordan blocks of length $k_p$ at each $p$, for a total size $b\sum_p k_p=m$. This pencil is in the closure of the generic network pencils. To see this explicitly, choose coordinates in which all roots of $Q$ are finite. At each root $p=[\lambda:1]$, use $b$ copies of the pencil $xI_{k_p}-yC_\varepsilon$, where $C_\varepsilon$ is the companion matrix of
$$
 \prod_{\nu=1}^{k_p}(z-\lambda-\varepsilon c_\nu)
$$
for distinct complex numbers $c_\nu$. For sufficiently small nonzero $\varepsilon$, the roots across all groups are distinct before repeating each group $b$ times. The resulting pencil is strictly equivalent to (2). At $\varepsilon=0$, the companion matrix is cyclic with characteristic polynomial $(z-\lambda)^{k_p}$, so it has a single Jordan block of size $k_p$. The limit is strictly equivalent to $L_Q$. The vertex of local dimension two allows the coordinate change on $x,y$, and all invertible row and column changes preserve the network variety.

Now apply Pokrzywa’s characterization of the closure of the orbit of a matrix pencil under constant invertible left and right multiplication. The left and right minimal-index conditions hold because the source $L_Q$ is regular. In the square target of normal rank $r$ there are $h$ left and $h$ right minimal indices. Each entry of either minimal-index Weyr sequence counts indices above a threshold and is therefore at most $h$. The condition at $p$ for the regular Weyr sequences is
$$
 b\min(j,k_p)\ \leq\ hj+\sum_{i=1}^j W_i(p,P)
 \qquad(j\geq1),
 \tag{7}
$$
where $k_p=0$ if $p$ is not a root. This is the regular-Weyr majorization in Pokrzywa’s theorem, since $W_i(p,L_Q)$ equals $b$ for $i\leq k_p$ and zero thereafter. For $j=k_p>0$, (7) is exactly (6). For $j<k_p$, the average of the first $j$ terms in the nonincreasing target Weyr sequence is at least the average of its first $k_p$ terms, giving (7). For $j>k_p$, the right-hand side of (7) is nondecreasing and the left-hand side is constant. For $k_p=0$, (7) is automatic. All conditions of the orbit-closure theorem hold, so $P$ is in the orbit closure of $L_Q$, hence in the critical network variety. [Pokrzywa’s orbit-closure theorem](https://doi.org/10.1016/0024-3795(86)90144-8) · [Modern statement, Theorem 5](https://arxiv.org/html/2402.16702#Thmtheorem5)

## Smaller local dimensions

Let $i$ pad a $u\times v$ pencil with zero rows and columns to size $m\times m$, and let $\pi$ project back to the original rows and columns. Padding is composition of the corresponding local maps with coordinate inclusions, so it sends exact network tensors into exact critical network tensors. Conversely, projection of a critical network tensor is composition with coordinate projections and produces an exact $2\times u\times v$ network tensor. Polynomial maps send a point in the closure of a set into the closure of its image. As $\pi i$ is the identity, a pencil is in the smaller network variety exactly when its padding is in the critical one. Every minor of the padded pencil is either a corresponding smaller minor or zero. This proves (1) whenever $u,v\leq m$.

## Larger local dimensions

For any exact network tensor the two other local maps have domain dimension $m$. The columns of both slices therefore span a single subspace of dimension at most $m$, as do the rows of both slices. These are the two flattening bounds. Their $(m+1)$-minors vanish throughout the closure.

Conversely, assume those bounds. Put $u'=\min(u,m)$ and $v'=\min(v,m)$. Choose constant row and column bases in which the common column space lies in the first $u'$ coordinates and the common row space lies in the first $v'$ coordinates. Both transformed slices are zero outside their upper-left $u'\times v'$ blocks. The divisibility conditions survive invertible left and right changes by Cauchy–Binet, applied in both directions. They hold on the reduced pencil exactly when they hold on its padded version, since the extra minors are zero. The smaller-dimension result puts the reduced pencil in its network variety. Composing the local maps with the chosen inclusions and basis changes puts the original pencil in its network variety. Thus the maximal minors in (3) together with the flattening minors give equations for arbitrary local dimensions.

## Two boundary checks and prior work

For $a=b=2$, a critical pencil of normal rank at most two automatically satisfies (1). At normal rank three, the determinant alone can miss the obstruction. The homogeneous pencil
$$
 \begin{pmatrix}
 x&y&0&0\\
 0&x&y&0\\
 0&0&0&x\\
 0&0&0&y
 \end{pmatrix}
$$
has determinant zero, but its $3$-minors include $x^3$ and $y^3$, which have no common factor of degree two. Thus it is outside the network variety. At normal rank four the pencil $(xI_3+yJ_3(0))\oplus[x]$ has square determinant $x^4$, but a $3$-minor is $xy^2$, so the only candidate $Q$, proportional to $x^2$, fails. Both examples explain why lower minors are needed.

Bernardi and Gesmundo establish generic normal forms, dimensions, and families of equations for triangle networks. Their Theorem 5.2 already identifies the same equal-bond family geometrically as the closure of pencils meeting a determinantal variety at the prescribed number of distinct points. They also give a pullback equation description when the two equal bonds have dimension two. The result here gives a uniform, coefficient-only system of equations and a direct divisibility test at each individual pencil, including singular pencils and collisions of the distinguished parameters. The equations describe the zero set. [Bernardi and Gesmundo, Theorems 1.1, 3.3, 5.1, and 5.2](https://arxiv.org/html/2602.15114v1) · [Earlier MathProofs pencil argument](https://github.com/Dugongue/MathProofs/blob/main/MatrixMultiplicationFrontier/Pencils.md)
