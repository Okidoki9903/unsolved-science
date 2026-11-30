# A Counterexample to the Dynamical Norm Conjecture

Akiyama’s Problem 13 equates the absolute algebraic norm of a Parry number with the absolute difference between the last digit of its minimal preperiod and the last digit of the subsequent minimal period. The following non-simple Parry number has algebraic norm \(236\) and digit difference \(472\). The 1999 Japanese statement phrases the same conjecture using the moduli of the roots of the Parry polynomial. Verger-Gaugry’s 2014 formulation explicitly names non-simple Parry numbers. [Akiyama 2009, Problem 13, printed p. 8](https://www.numdam.org/item/10.5802/acirm.2.pdf#page=7), [Akiyama 1999, Conjecture 1, printed p. 245](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1091-28.pdf#page=5), [Verger-Gaugry 2014, printed p. 242](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/bessatsu/open/B46/pdf/B46_012.pdf#page=2).

## The expansion

Take the prefix and repeating block
\[
u=(473,224,472),\qquad
v=(0,0,472,472,0,0,470,0,0,472,472,467,329,0,0).
\]
For a word \(w=(w_1,\ldots,w_s)\), write
\[
R_w(x)=x^s-\sum_{j=1}^s w_j x^{s-j}.
\]
The certificate constructs \(P=R_{uv}-R_u\). It verifies \(P(473)<0<P(474)\) and refines this sign-changing bracket by 200 steps of exact rational bisection. Let \(\beta\) be a real zero of \(P\) in the resulting bracket, which exists by the intermediate value theorem.

Starting from \(r_0=1\), the certificate bounds each of the 18 remainders \(r_j=\beta r_{j-1}-w_j\) for \(w=uv\) using rational endpoints of that bracket. Given a positive interval containing \(r_{j-1}\), multiply its lower endpoint by the lower bound for \(\beta\), and its upper endpoint by the upper bound for \(\beta\), then subtract \(w_j\) from both. Every resulting interval is strictly inside \((0,1)\). Thus every \(w_j\) is exactly \(\lfloor\beta r_{j-1}\rfloor\), and every \(r_j\) is the next greedy remainder. Unfolding the recurrence gives \(r_j=R_{(w_1,\ldots,w_j)}(\beta)\). As \(P(\beta)=0\), \(r_{18}=r_3\), so the block repeats indefinitely.

Every remainder after the first step is strictly between zero and one. For any fixed finite prefix of the orbit, multiplication by \(\beta\) avoids each integer threshold, so the same digits occur for all initial points sufficiently close to \(1\) from below. This proves that the greedy expansion of \(1\) agrees with the source’s \(d_\beta(1^-)\).

The block contains \(329\) exactly once, so its repetitions admit only positive periods divisible by \(15\). The digit immediately preceding the repeating block is \(472\); the last block digit is \(0\). A period divisible by \(15\) cannot extend the repeating portion back one more digit. The minimal preperiod and period are therefore \(3\) and \(15\).

## The two norms

Integer polynomial multiplication gives
\[
P(x)=(x^4-x^3+2x^2-2x+2)\,Q(x),
\]
where \(Q\) is monic of degree \(14\) with coefficients, in descending order,
\[
(1,-472,-698,-224,226,222,246,230,-270,-682,-644,-280,184,348,236).
\]
The quartic equals \(x^3(x-1)+2x(x-1)+2>0\) for \(x>1\), so \(Q(\beta)=0\). The certificate checks that the reduction \(\overline Q\) in \(\mathbb F_5[x]\) satisfies
\[
x^{5^{14}}\equiv x\pmod{\overline Q},\qquad
\gcd(x^{5^2}-x,\overline Q)=\gcd(x^{5^7}-x,\overline Q)=1.
\]
The first congruence says \(\overline Q\) divides the squarefree product of monic irreducibles whose degrees divide \(14\). The other two exclude degrees \(1,2,7\). Thus \(\overline Q\) is irreducible of degree \(14\), and Gauss’s lemma makes the monic \(Q\) the minimal polynomial of \(\beta\). The absolute field norm is \(|Q(0)|=236\), whereas the proposed digit difference is \(|u_3-v_{15}|=472\).

Verger-Gaugry’s Theorem 3.7 supplies conditional bounds for a nonunit beta-conjugate. Its four examples in §4 have complementary factors of absolute constant term one. The present factorization gives a complementary factor of constant term two for an actual non-simple Parry expansion. [Verger-Gaugry, *Uniform distribution of Galois conjugates and beta-conjugates*, Theorem 3.7 and §4](https://arxiv.org/pdf/0811.4288).

## Reproduction

Run the bundled standard-library verifier with Python 3.8 or later. It checks the displayed factorization, the sign-changing root bracket, the greedy branch at every step, primitive periodicity and preperiod mismatch, and irreducibility modulo five. The proof above explains how those exact checks give the counterexample. The verifier uses integer, rational, and finite-field arithmetic.
