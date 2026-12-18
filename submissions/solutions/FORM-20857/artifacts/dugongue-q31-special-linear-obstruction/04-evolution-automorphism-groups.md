# Special linear groups as abstract automorphism groups of evolution algebras

**Theorem.** Let $A$ be a finite-dimensional complex evolution algebra. For every integer $r\ge 2$, the abstract group of complex-linear algebra automorphisms of $A$ is not isomorphic to $\mathrm{SL}_r(\mathbb C)$. In particular, $\mathrm{SL}_3$ gives a negative answer to the abstract-group clause of Question 31 in Kaygorodov, Martín González and Viruel's survey. [Question 31](https://arxiv.org/html/2610.22248v1#Thmquestion31)

The proof shows that whenever the derivation Lie algebra is nonzero and semisimple, the full automorphism group contains a reflection of determinant $-1$. The argument uses the bilinear forms attached to the proportionality classes of the natural basis squares.

## Derivations and the annihilator

Let $e_1,\ldots,e_d$ be a natural basis of $A$, so that $e_ie_j=0$ for $i\ne j$. Put $w_i=e_i^2$, $A^2=\operatorname{span}\{xy:x,y\in A\}$, and $Z=\operatorname{Ann}(A)$. Multiplication by $e_i$ shows that $Z$ has basis those $e_i$ for which $w_i=0$. Also $A^2$ is spanned by the $w_i$. In particular, $Z\ne0$ implies $\dim A^2\le d-\dim Z<d$.

Write $\mathfrak g=\operatorname{Der}(A)$. Every derivation preserves $A^2$ by the product rule. It preserves $Z$ because $0=D(zx)=(Dz)x+z(Dx)=(Dz)x$ for $z\in Z$ and $x\in A$. Every linear map $A\to Z$ that kills $A^2$ is a derivation, since both sides of the product rule vanish.

Suppose $\mathfrak g$ is semisimple. If $Z\cap A^2\ne0$, the maps $A/A^2\to Z\cap A^2$, viewed as endomorphisms of $A$, form a nonzero abelian ideal of $\mathfrak g$. The ideal property follows from preservation of the two subspaces, and compositions of any two such maps vanish. If instead $Z\cap A^2=0$ and $Z\ne0$, restriction to $Z$ maps $\mathfrak g$ onto $\mathfrak{gl}(Z)$. Indeed, a projection $A\to Z$ that kills $A^2$ extends any endomorphism of $Z$ to a derivation after composition with it. A quotient of a semisimple Lie algebra is semisimple, whereas $\mathfrak{gl}(Z)$ has a nonzero scalar center. Both cases are impossible, so $Z=0$.

## Orthogonal decomposition of the natural basis

All $w_i$ are now nonzero. Partition the indices into classes $I_a$ by proportionality of $w_i$. For each class choose a nonzero $v_a$ and nonzero scalars $c_i$ with $w_i=c_i v_a$ for $i\in I_a$. Write $V_a=\operatorname{span}\{e_i:i\in I_a\}$, and define a nondegenerate symmetric bilinear form on $V_a$ by

$$
b_a(x,y)=\sum_{i\in I_a}c_i x_i y_i.
$$

For $D\in\mathfrak g$, write $D(e_j)=\sum_i d_{ij}e_i$. Applying $D$ to $e_ie_j=0$ for $i\ne j$ yields $d_{ji}w_j+d_{ij}w_i=0$. For indices in different classes the two squares are linearly independent, so both entries vanish. Thus every $D$ preserves each $V_a$. Inside one class this equation reads $c_jd_{ji}+c_i d_{ij}=0$.

Applying $D$ to $e_i^2$ gives $D(v_a)=2d_{ii}v_a$ for $i\in I_a$. Since $v_a\ne0$, all diagonal entries on $V_a$ agree. Their common value is $\operatorname{tr}(D|_{V_a})/\dim V_a$. This linear function vanishes on commutators. Semisimplicity gives $[\mathfrak g,\mathfrak g]=\mathfrak g$, so the common value is zero. It follows that $D(v_a)=0$ for every $a$ and that $D|_{V_a}$ is skew for $b_a$.

Let $F_a=V_a^{\mathfrak g}$ be the fixed subspace. Every projection of every $v_b$ to $V_a$ belongs to $F_a$, because $\mathfrak g$ preserves the decomposition and kills each $v_b$. By Weyl's complete reducibility theorem, choose a $\mathfrak g$-invariant complement $W_a$ of $F_a$ in $V_a$. This complement has no trivial irreducible summand. The map $W_a\to F_a^*$ given by $w\mapsto b_a(w,\cdot)|_{F_a}$ is $\mathfrak g$-equivariant, since $b_a$ is invariant and $F_a$ is fixed. Its target is trivial, so it vanishes. Thus $W_a=F_a^\perp$ and each summand carries a nondegenerate restriction of $b_a$.

## A determinant minus one automorphism

Assume also that $\mathfrak g\ne0$. Some $W_a$ is then nonzero, since otherwise $\mathfrak g$ would act trivially on $A$. Choose $u\in W_a$ with $b_a(u,u)\ne0$. Such a vector exists by nondegeneracy and polarization in characteristic zero. On $V_a$ set

$$
S_a(x)=x-2\frac{b_a(x,u)}{b_a(u,u)}u.
$$

This reflection preserves $b_a$, sends $u$ to $-u$, and is the identity on $u^\perp$, which contains $F_a$. Extend it to $S$ on $A$ by the identity on the other $V_b$. Since every projection of every $v_b$ to its block lies in the corresponding fixed subspace, $S$ fixes each $v_b$. For $x=\sum_a x_a$ and $y=\sum_a y_a$ with $x_a,y_a\in V_a$, multiplication is

$$
xy=\sum_a b_a(x_a,y_a)v_a.
$$

Consequently $(Sx)(Sy)=xy=S(xy)$. This makes $S$ an algebra automorphism, and its determinant is $-1$.

## The abstract group obstruction

The algebra automorphisms form a closed algebraic subgroup $H$ of $\mathrm{GL}(A)$, defined by the equations $T(xy)=(Tx)(Ty)$ on basis pairs. Its Lie algebra is $\mathfrak g$, since substituting $T=1+\varepsilon D$ with $\varepsilon^2=0$ gives the derivation identity. Suppose an abstract isomorphism $H(\mathbb C)\simeq\mathrm{SL}_r(\mathbb C)$ exists.

The elementary unipotent subgroups of $\mathrm{SL}_r(\mathbb C)$ generate it and are isomorphic to $(\mathbb C,+)$. Each has trivial image under a homomorphism to a finite group, since every element of $(\mathbb C,+)$ is a multiple of the order of the finite group. Thus $\mathrm{SL}_r(\mathbb C)$ has no nontrivial finite quotient. Applying this to the component group shows that $H$ is connected.

The complex points of the connected solvable radical of $H$ map to a solvable normal subgroup of $\mathrm{SL}_r(\mathbb C)$. Their image in the simple nonabelian group $\mathrm{PSL}_r(\mathbb C)$ is trivial, so they lie in the finite center of $\mathrm{SL}_r(\mathbb C)$. A connected complex algebraic group with finitely many points is trivial. The radical of $H$ is therefore trivial, and its Lie algebra is semisimple by the characteristic-zero correspondence. It is nonzero because $H$ is infinite and a zero-dimensional complex algebraic group has finitely many points. [Simplicity of the projective special linear group](https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf) · [Milne, Proposition 6.1](https://jmilne.org/math/articles/2007a.pdf#page=22)

The determinant on $H$ has differential $D\mapsto\operatorname{tr}(D)$, which vanishes on $[\mathfrak g,\mathfrak g]=\mathfrak g$. Its image is a connected algebraic subgroup of $\mathbb C^\times$ with zero Lie algebra, hence is trivial. This contradicts the automorphism $S$ of determinant $-1$ constructed above. The argument also shows that a connected complex semisimple group can occur as the full algebraic automorphism group of an evolution algebra only if it is trivial.

## Relation to earlier proofs

The natural-basis equations and orthogonal blocks also occur in the earlier derivation classification. That work gives a group-scheme obstruction for $\mathrm{SL}_3$. The earlier MathProofs argument obtains the abstract obstruction for $\mathrm{SL}_3(\mathbb C)$ from the centers of the corresponding spin covers. The determinant argument here constructs an automorphism directly and applies to every $r\ge 2$. [Earlier derivation classification and realization obstruction](https://www.trureturing.org/research/kmvq31/) · [MathProofs center argument, Section 5](https://github.com/Dugongue/MathProofs/blob/main/DeterminantAndEvolutionOpenQuestions/Results.md)
