# ARXM-30122 · §3.1(a): the chain condition cannot be dropped

**Contributor** `unbowedgod`

## The question

Neher, *Steinberg groups for Jordan pairs - an introduction with open problems* (arXiv:1901.01313), §3.1(a). Loos (J. Algebra 186, 1996) proved, for a nondegenerate Jordan pair \(V\) with dcc on principal inner ideals: \(PE(V)\) is perfect if and only if \(V\) has no simple factor among three small finite pairs, and \(PE(V)\) is simple if and only if \(V\) is simple and not one of those three. "Thus, the problem is to find out if these two theorems of [Lo5] hold for more general Jordan pairs."

## Result

**Neither theorem survives without a chain condition, even for simple nondegenerate pairs over \(\mathbb Q\).** Let \(W=\mathbb Q\langle x,\partial\rangle\) be the first Weyl algebra and \(V=(W\partial,\,W)\) with \(\{x\,y\,z\}=xyz+zyx\). Then \(V\) is simple, nondegenerate and infinite, and
\[
PE(V)\;\cong\;V^+ * V^-
\]
is the free product of the two additive groups. So \(PE(V)\) is not perfect (it maps onto \(V^+\)) and not simple (the kernel of that map is proper and nontrivial).

## Proof

*Order.* \(W\) is a domain with the order filtration, \(\mathrm{ord}(ab)=\mathrm{ord}\,a+\mathrm{ord}\,b\). Nonzero elements of \(V^+=W\partial\) have order at least 1.

*Free product.* On the Tits–Kantor–Koecher algebra \(V^+\oplus L_0\oplus V^-\) let \(P\) be the set of \((z,\Delta,w)\) whose \(V^+\)-part strictly dominates in order, and \(M\) the set where \(w\ne0\) weakly dominates. Since \(Q_uw=uwu\) has order \(2\,\mathrm{ord}\,u+\mathrm{ord}\,w\), every \(\exp_+(u)\), \(u\ne0\), maps \(M\) into \(P\), and every \(\exp_-(v)\), \(v\ne0\), maps \(P\) into \(M\). The sets are disjoint, and the ping-pong lemma gives the free product.

*Simplicity.* Let \((I^+,I^-)\) be an ideal. For \(b\in I^-\), \(\{w\,z\,b\}-\{1\,wz\,b\}=b[z,w]\in I^-\). With \(z=\partial\) and \(w=x^2,\,x\partial\) this gives \(bx,b\partial\in I^-\), so \(I^-\) is a right ideal of \(W\), then closed under left multiplication by \(W\partial\). Simplicity of \(W\) gives \(I^-=0\) or \(W\). If \(I^-=W\), then \(\partial w\partial\in I^+\) for all \(w\), hence \(W\partial W\partial=W\partial\subset I^+\). If \(I^-=0\), then \(2u=\{1\,u\,1\}\in I^-\) for \(u\in I^+\), so \(I^+=0\).

## What the problem reduces to

Any extension of Loos's theorems must keep some finiteness or unit hypothesis that excludes \((W\partial,W)\): simplicity, nondegeneracy, being special, and even a base field of characteristic 0 are not enough together. What remains of §3.1(a) is to find which hypotheses weaker than dcc suffice.

## Scope, attribution and an erratum

* This is filed as a `reduction`, not a `solution`. It answers the unrestricted yes/no reading of §3.1(a) in the negative, but does not describe for which pairs the theorems hold. §3.1(b), 3.2 (including conjecture (C) and question (Q)) and 3.3 are not addressed.
* Loos's 1996 paper was not accessible to us in full, so we could not check whether it already remarks on the necessity of dcc. That \(E_2(R)\) of rings with few units need not be perfect goes back to Cohn (Publ. IHES 30, 1966), and a free-product structure of this kind is in that spirit.
* Erratum to the source: §2.10 prints \(\zeta=(\mathrm{Id}_{V^+},\mathrm{Id}_{V^-})\). With that choice \([\zeta,[x,y]]=0\) while \([[\zeta,x],y]+[x,[\zeta,y]]=-2\delta(x,y)\), so \(L(V)\) is not a Lie algebra in general. The standard \(\zeta=(\mathrm{Id},-\mathrm{Id})\) is meant, and is used in the Lean file.

## Lean file (`Reduction.lean`)

`JordanPair`, `IsSimple`, `Nondegenerate`, `TKK`, `expP`, `expM`, `PE` follow §2.10. The linear identities suffice in characteristic 0. `WeylData.special_isSimple`, `WeylData.special_nondegenerate`, `lift_injective` (ping-pong), `peEquiv`, and the final statement `counterexample`.
