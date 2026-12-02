# Additive maps linked by opposite powers over characteristic-zero fields

Bruce Ebanks asks in Problem 3.7 for the general additive solutions of equation (23) when \(j-1>-k>1\). Conjecture 3.8 proposes formula (24) whenever \(j,k,j+k\) are all nonzero. We prove the remaining unequal opposite-power case over every characteristic-zero field. The equal-power case follows from the Halter-Koch result already cited in the source. [Ebanks, *Characterizing ring derivations of all orders via functional equations*, §3.](https://doi.org/10.1007/s00010-014-0256-8)

## Classification

Put \(a=j+k\) and \(b=-k\), so \(a,b\ge2\). The problem asks for additive \(A,B:K\to K\), where \(K\) is a field of characteristic zero, such that
\[
 A(x^a)+x^{a+b} B(x^{-b})=0 \qquad(x\in K^\times).
\]
The solutions are precisely
\[
 A(x)=cx-bD(x),\qquad B(x)=-cx-aD(x),
\]
where \(c\in K\) and \(D\) is a derivation of \(K\).

If \(a=b\), replace \(x\) by \(x^{-1}\) in equation (23). Its resulting indices \((j',k')=(-2a,a)\) satisfy the divisibility condition in the Halter-Koch theorem quoted following Corollary 3.9, giving the displayed classification. [Halter-Koch, *Characterization of field homomorphisms and derivations by functional equations*.](https://doi.org/10.1007/s000100050129) Below we assume \(a\ne b\).

Setting \(x=1\) gives \(A(1)+B(1)=0\). Subtract the linear solutions \(A(1)x\) and \(-A(1)x\), respectively. After this normalization we still have the same equation and \(A(1)=B(1)=0\). Both maps are \(\mathbb Q\)-linear by additivity and characteristic zero.

### Comparing two rational shifts

Fix \(u\in K\) and let \(S=\{q\in\mathbb Q:q\ne u\}\) inside \(K\). For \(c,d\in S\) with \(c\ne d\) put \(r=u-d\), \(s=u-c\), \(t=c-d\), and \(m=a+b\). Substitute \(x=s/r=1-t/r\), so \(x^{-1}=1+t/s\). Multiplying by \(r^m\), expanding by additivity and rational linearity, and cancelling \(t\) gives \(P_d(c)=Q_c(d)\), where
\[
 P_d(T)=r^m\sum_{i=1}^{a}\binom ai A((-1/r)^i)(T-d)^{i-1},
 \qquad
 Q_c(T)=s^m\sum_{i=1}^{b}\binom bi B((-1/s)^i)(T-c)^{i-1}.
\]
In particular \(\deg P_d<a\) for every \(d\in S\).

The equality also holds at \(d=c=e\) for every \(e\in S\). To see this, select \(a\) distinct nodes \(c_i\) in \(S\setminus\{e\}\) with Lagrange basis \(\ell_i(T)\). For \(d\in S\) outside these nodes, the degree bound and values at the nodes give
\[
 P_d(T)=\sum_i \ell_i(T)Q_{c_i}(d).
\]
At \(T=e\), the right side is polynomial in \(d\). It agrees with \(Q_e(d)\) on the infinite set \(S\setminus\{e,c_1,\ldots,c_a\}\), so it agrees at \(d=e\) too. Since \(e\) is outside the nodes, this proves \(P_e(e)=Q_e(e)\). Their diagonal evaluations are just the terms \(i=1\). Cancelling the nonzero factor \((u-e)^m\) and using \(A(-y)=-A(y)\), \(B(-y)=-B(y)\) now yields
\[
 aA((u-e)^{-1})=bB((u-e)^{-1}).
\]
Taking \(e=0\), \(u=y^{-1}\) gives \(aA(y)=bB(y)\) for every \(y\ne0\). The equality at zero follows from additivity.

### Positive powers and the derivation law

Define \(F(x)=A(x)/x\) on \(K^\times\). The source equation and proportionality give
\[
 bF(x^a)+aF(x^{-b})=0.
\]
Apply this at \(x^a\) and \(x^{-b}\), then eliminate \(F(x^{-ab})\). This gives
\[
 \frac{F(x^{a^2})}{a^2}=\frac{F(x^{b^2})}{b^2}.
\]
For any fixed \(y\in K\) substitute \(x=1+ty\) at rational \(t\) excluding any zero of \(1+ty\). If \(n=a^2\) or \(n=b^2\), the rational identity permits us to compare the degree-two Taylor coefficients at \(t=0\) algebraically:
\[
 \frac{F((1+ty)^n)}{n}
 = t A(y)+t^2\!\left(\frac{n-1}{2}A(y^2)-n yA(y)\right)+O(t^3).
\]
Here \(O(t^3)\) means a formal series divisible by \(t^3\), since the numerator is a polynomial on rational \(t\) and the denominator has nonzero constant term. From \(a^2\ne b^2\), these coefficients imply \(A(y^2)=2yA(y)\). Apply the square identity to \(y+z\) and subtract its applications to \(y\) and \(z\). Additivity and division by two give \(A(yz)=yA(z)+zA(y)\).

For the normalized pair take \(D=-A/b\) and use proportionality. Restoring the linear solutions gives the claimed formula. Conversely \(D(x^n)=n x^{n-1}D(x)\) for integer \(n\) and \(x\ne0\), by Leibniz, induction, and the identity \(D(x^{-1})=-x^{-2}D(x)\). Substitution verifies every displayed solution.

Propositions 3.3–3.5 and Remark 3.6 in Ebanks treat the remaining sign patterns and the cases with an opposite exponent of absolute value one. The substitution \(x\mapsto x^{-1}\) interchanges signs of the two powers. Thus the classification completes Problem 3.7 and confirms Conjecture 3.8 using the cases already resolved in the article. [Primary source.](https://doi.org/10.1007/s00010-014-0256-8)

## Related results

Kannappan and Kurepa treat the real-field equation in work discussed at the beginning of Ebanks §3; Ebanks explicitly notes their use of real roots, which does not cover general characteristic-zero fields. Ebanks's later *Linked pairs of additive functions* treats inverse Laurent monomials in Lemma 5.1 using the previously solved exponent-one case of this problem. The underlying hypotheses there differ from the two unrestricted opposite-sign powers here. [Linked pairs of additive functions.](https://doi.org/10.1007/s00010-017-0514-7)

## Lean verification

`Derivations.lean` proves `Ebanks.problem_3_7_unequal`, the exact equivalence (23)–(24) in the original integer parameters for unequal opposite powers. Its field and additive-map hypotheses are the source ones. It checks both directions, including the rational-grid interpolation, removal of the diagonal restriction, positive-power comparison and polarization. The equal-power case and the already resolved sign cases cited above complete the written answer.
