# ARXM-30050 · Negative answers to OP6, OP7 and OP9

**Contributor** `unbowedgod`

Source: M. Abate, *Open problems in local discrete holomorphic dynamics* (arXiv:1107.4876). All three questions are stated there for \(f\in\mathrm{End}(\mathbb C^n,O)\) with \(n\) arbitrary.

## OP6: the orders \(c(f^k)\) need not satisfy a linear recursion

> Let \(f\) be non-invertible and dominant. Is it true that the sequence \(\{c(f^k)\}\) satisfies, at least for \(k\) large enough, a linear recursion formula with integer coefficients?

**No**, for \(n=3\). Take \(f(x,y,z)=(y^3z^2,\;yz^3,\;x^3y^3z^4)\). It is superattracting, with Jacobian determinant \(21\) at \((1,1,1)\), so it is dominant. The components of \(f^k\) are monomials of degrees \((a_k,b_k,e_k)\) with \((a_0,b_0,e_0)=(1,1,1)\) and
\[
a_{k+1}=3b_k+2e_k,\qquad b_{k+1}=b_k+3e_k,\qquad e_{k+1}=3a_k+3b_k+4e_k .
\]
Then \(e_k\ge a_k,b_k\), so \(c(f^k)=\min(a_k,b_k)\): \(1,4,32,235,1633,11453,80218,\dots\) Two facts finish the proof.

* For \(k\ge1\), \(a_k\equiv2\) and \(b_k\equiv1\pmod 3\). So \(c(f^k)\bmod3\) tells which of the two is smaller.
* \(d_k=a_k-b_k\) satisfies \(d_{k+2}=-2d_{k+1}-3d_k\), so \(d_k=\mathrm{Im}(\mu^k)/\sqrt2\) with \(\mu=-1+\sqrt{-2}\), and \(d_k\equiv1\pmod3\) for \(k\ge1\), so no power of \(\mu\) is real.

An integer linear recursion makes \(c(f^k)\bmod 3\) eventually periodic, with some period \(P\). Then the sign of \(d_k\) is constant along a progression \(K+Pj\). But \(\mathrm{Im}(\alpha\omega^j)\) cannot have constant sign when \(\omega=\mu^P\) is not real, a contradiction.

## OP7: an analytic cone does not force conjugacy to a degenerate \(H\)

> Let \(f\) be superattracting with first term \(H\) degenerate. Is it still true that if the postcritical set of \(f\) is an analytic cone then \(f\) is holomorphically locally conjugated to \(H\)?

**No**, for \(n=3\), even with \(H\) dominant. Take \(f=(x^2,\;y^2,\;xz+y^3)\), so \(H=(x^2,y^2,xz)\) and \(H(0,0,1)=0\). The critical set \(\{xy=0\}\) is forward invariant, so the postcritical set is this cone. Suppose \(\varphi\circ f=H\circ\varphi\) with \(\varphi\) a local biholomorphism. Since \(f(0,y,z)=(0,y^2,y^3)\) does not depend on \(z\), if \(\varphi_1(0,y,z_0)\ne0\) then \(\varphi(0,y,z)\) takes at most eight values as \(z\) varies, contradicting injectivity. So \(\varphi_1=0\) on \(x=0\), and then \(\varphi_3(0,y^2,y^3)=\varphi_1(0,y,0)\varphi_3(0,y,0)=0\). Comparing \(y\) with \(-y\) gives \(\partial_z\varphi_3(0)=0\). Evaluating on \((0,0,z)\) gives \(\partial_z\varphi_1(0)=\partial_z\varphi_2(0)=0\). So \(d\varphi_0\) is singular, a contradiction.

## OP9: the postcritical set does not determine the conjugacy class

> Let \(f,g\) be superattracting with \(c(f)=c(g)\). Is it true that \(f\) and \(g\) are topologically (respectively, holomorphically) locally conjugated if and only if their postcritical sets are?

**No** to both versions, for \(n=2\), even for homogeneous non-degenerate germs. Take \(f=(z^2,w^2)\) and \(g=(w^2,z^2)\). Both have order 2 and the same postcritical set \(\{zw=0\}\), so the identity is a biholomorphism carrying one set to the other. A topological conjugacy would send the punctured \(z\)-axis, which is connected, into one of the two axes. But \(f\) preserves the \(z\)-axis and \(g\) exchanges the axes.

## Lean file (`Solution.lean`)

`op6` (with `F6_superattracting`, `F6_dominant`), `op7`, `op9`. Germs are polynomial maps. `toFun_iter` identifies the formal iterates with the iterates of the map. Order, first term, Jacobian, critical and postcritical sets follow Definitions 11 and 12. Conjugacies are local homeomorphisms at the origin, required to conjugate only on some neighbourhood of it. `verify.py` is an independent exact-integer check of the OP6 sequence. It is not part of the proof.

## Scope and prior art

* The other problems of the list (OP1–OP5, OP8, OP10–OP17) are not addressed. The reverse implications in OP9 are not in question: conjugate germs do have conjugate postcritical sets. OP7 and OP9 may have better-behaved variants with stronger hypotheses, and nothing is claimed about those.
* In dimension two OP6 has a positive answer: Gignac and Ruggiero, arXiv:1209.3450. So \(n=3\) is the smallest possible dimension for a counterexample. The failure of linear recursion for *degrees* of monomial maps is due to Hasselblatt and Propp (Ergodic Theory Dynam. Systems 27, 2007). The example here is a local analogue of that phenomenon for orders. Gignac and Ruggiero, arXiv:1704.04726, show failure of recursion at cusp singularities of surfaces, a different setting.
* Buff, Epstein and Koch proved the statement of OP7 for non-degenerate \(H\).
* Checked on 2026-11-30: arXiv titles and abstracts, web search, the titles of the papers Semantic Scholar lists as citing the source, the full text of arXiv:1209.3450 and 1704.04726 and of Buff–Epstein–Koch, and the slugs of the TrueTuring index. No published answer to OP6, OP7 or OP9 was found. arXiv full text in general was not searchable this way.
