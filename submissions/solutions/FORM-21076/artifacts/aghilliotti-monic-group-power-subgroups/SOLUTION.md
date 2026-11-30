# Power subgroups do not determine a finite monic group

Shtawzen calls a finite group monic with respect to relatively prime divisors \(m,n\) of its order when its sets of \(m\)-th and \(n\)-th powers are subgroups. Write these as \(G_m\) and \(G_n\). Conjecture 1 asks whether the isomorphism types of \(G_m,G_n\) determine \(G\). Conjecture 2 asks whether metabelian power subgroups force \(G\) to be metabelian. Both assertions are false, already for \(m=2,n=3\). [Shtawzen, 2022, pp. 48–51](https://doi.org/10.54216/GJMSA.010105)

## Shared construction

Let \(K\) be a group of order a power of seven, and suppose the commuting automorphisms \(\alpha,\beta\) satisfy \(\alpha^2=\beta^3=1\). Form \(P=K\rtimes(C_2\times C_3)\) using these two actions. The projection to \(C_2\times C_3\) sends squares into \(\{1\}\times C_3\). Conversely every \(p\in K\rtimes C_3\) has odd order and therefore has a square root in its own cyclic subgroup. Thus \(P_2=K\rtimes C_3\). Likewise projection sends cubes into \(C_2\times\{1\}\), and each element of \(K\rtimes C_2\) has order coprime to three and is a cube in its own cyclic subgroup. Thus \(P_3=K\rtimes C_2\). Both divisors divide the order of \(P\), and \(P_2,P_3\) are proper.

## Conjecture 1

Take \(K=(\mathbb F_7^2,+)\). In both groups let \(\alpha(x,y)=(-x,y)\). For \(G\) use \(\beta(x,y)=(2x,y)\), and for \(H\) use \(\beta(x,y)=(x,2y)\). The scalar 2 has order three in \(\mathbb F_7^\times\). The cube subgroups are identical as semidirect products, and their square subgroups are isomorphic by swapping the two coordinates in the normal factor while fixing the \(C_3\) coordinate.

In both groups the action of the complement on \(K\) is faithful. In \(G\), the scalar on the first coordinate is \((-1)^i2^j\), which is 1 only if both exponents are zero in \(C_2\) and \(C_3\), since the two scalars have coprime orders. In \(H\), the two coordinates show the same implication separately. Consequently any central element projects trivially to the complement, as can be seen by commuting with every element of \(K\). Within \(K\), central elements are exactly those fixed by the complement. In \(G\) this is the seven-element second coordinate axis. In \(H\) the only common fixed point is zero. The group centers have different orders, so the two groups of order \(294\) are nonisomorphic.

## Conjecture 2

Take \(K\) to be the Heisenberg group over \(\mathbb F_7\), whose elements are triples with multiplication
\[
(x,y,z)(x',y',z')=(x+x',y+y',z+z'+xy').
\]
The scaling \((x,y,z)\mapsto (a x,b y,ab z)\) is an automorphism for nonzero \(a,b\). For \(\alpha\) use \((a,b)=(-1,1)\), and for \(\beta\) use \((a,b)=(1,2)\).

In the square subgroup \(P_2\), mapping \(((x,y,z),j)\mapsto(x,j)\) is a surjective homomorphism to \((\mathbb F_7,+)\times C_3\). Its kernel is \(\{((0,y,z),1)\}\), an abelian subgroup. Therefore \(P_2\) is metabelian. In the cube subgroup \(P_3\), use \(((x,y,z),i)\mapsto(y,i)\) with abelian kernel \(\{((x,0,z),1)\}\). Thus \(P_3\) is metabelian.

Write \([u,v]=uvu^{-1}v^{-1}\). For complement generators \(a\) of order 2 and \(b\) of order 3, the derived subgroup of \(P\) contains
\[
[a,(1,0,0)]=(-2,0,0),\qquad [b,(0,1,0)]=(0,1,0).
\]
These two elements of \(K\) do not commute. Their commutator is \((0,0,-2)\ne(0,0,0)\). Hence \(P\), of order \(2058\), is not metabelian.

## Conjecture 3 and the standard Fitting class

With the usual meaning of metanilpotent, a group has a nilpotent normal subgroup with nilpotent quotient. Under that definition Conjecture 3 follows from the classical Fitting theorem. For completeness, \(A=G_m\) and \(B=G_n\) are characteristic and \(G=AB\) by applying Bézout to the powers of each element. A subgroup \(A\) of a metanilpotent group is metanilpotent, by intersecting with the nilpotent normal subgroup and embedding the resulting quotient in the original nilpotent quotient. Conversely, if \(A\) and \(B\) are metanilpotent, their Fitting subgroups are characteristic in \(A\) and \(B\), so they are normal nilpotent subgroups of \(G\) contained in \(F(G)\). The images of \(A\) and \(B\) in \(G/F(G)\) are therefore both nilpotent and normal. Their product is all of \(G/F(G)\), which is nilpotent by Fitting's theorem. This is the standard closure under normal products for the class of metanilpotent groups. [Metanilpotent Fitting classes](https://doi.org/10.1017/S1446788700017067)

If the phrase is taken to mean that the derived subgroup is nilpotent, the conclusion also holds. The derived groups \(A'\) and \(B'\) are normal. In \(G/(A'B')\) the two factors \(A,B\) have abelian images, whose intersection is central since together the images generate the quotient. The quotient has nilpotence class at most two, with commutators in that intersection. Its \(m\)-th and \(n\)-th powers each form abelian subgroups. In a class-two group,
\([x^m,y^m]=[x,y]^{m^2}\) and \([x^n,y^n]=[x,y]^{n^2}\).
Both are trivial, so Bézout for the coprime exponents gives \([x,y]=1\). Thus \(G'=A'B'\), and the same Fitting theorem applies if \(A'\) and \(B'\) are nilpotent. The converse follows because each subgroup's derived group is contained in \(G'\).

## Reproduction

Run `python verify.py` in this directory. It enumerates the power sets, checks the two isomorphisms and the centers, and computes the three derived subgroups by normal closure of generator commutators.

`Model.lean` defines the actual finite group structures over `ZMod 7`, proves their orders and their power-set identities, and verifies the subgroup isomorphisms, whole-group nonisomorphism, and metabelianity claims. The intrinsic commutator-subgroup formulation is identified with the ambient one via the subtype embedding. It uses Lean 4.36.0 and Mathlib v4.36.0. The discussion of Conjecture 3 uses the classical theorem in the written proof.
