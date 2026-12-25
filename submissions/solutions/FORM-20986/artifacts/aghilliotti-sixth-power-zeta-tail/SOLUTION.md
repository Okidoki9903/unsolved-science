# The sixth-power reciprocal zeta-tail formula for every positive index

Define \(Z_n=\sum_{k=n}^{\infty}k^{-6}\), and put
\[
 P(x)=5x^5-\frac{25}{2}x^4+\frac{75}{4}x^3-\frac{125}{8}x^2
      +\frac{185}{48}x+\frac{25}{96}.
\]
Xu, Zhang and Chen gave the following formula without proof in [Remark 4.2, equation (4.19), p. 14](https://files.ele-math.com/articles/jmi-20-01.pdf#page=14). We prove it for all positive integers \(n\):
\[
 \left\lfloor Z_n^{-1}\right\rfloor
 =\begin{cases}
   0 & n=1,\\
   57 & n=2,\\
   \left\lfloor P(n)+1625/(192n)\right\rfloor & n\ge3 .
 \end{cases}
\tag{1}
\]
The least threshold above which the correction can be omitted at every index is \(782\).

[Hwang–Song, Theorem 2.1](https://future-in-tech.net/17.2/R-KyunghwanSong.pdf#page=3) gives a modulo-48 formula for \(n\ge829\). [Knyszewski, Corollary 10](https://web.math.princeton.edu/~fk4805/revised_manuscript.pdf) gives the simpler polynomial floor in the stable residue ranges and in particular for all \(n\ge830\). The difference \(P(n+48)-P(n)\) is always an integer, since every nonconstant coefficient of \(96P\) is even. On all 48 residue classes, the Hwang–Song formula equals \(\lfloor P(n)\rfloor\), as checked exactly by [check.py](check.py). Those earlier results already establish the large-index portion of (1). The proof below checks the printed formula at every smaller index and identifies the least stabilization threshold. Its large-index argument is self-contained.

## Rational tail bounds

For positive real \(x\), define
\[
 U(x)=\frac{1}{5x^5}+\frac{1}{2x^6}+\frac{1}{2x^7}
 -\frac{7}{15x^9}+\frac{1}{x^{11}},\qquad
 L(x)=U(x)-\frac{33}{10x^{13}} .
\]
Write \([c_0,\ldots,c_m]_x=\sum_{j=0}^m c_jx^j\). Direct expansion gives
\[
 \frac{1}{x^6}-L(x)+L(x+1)
 =\frac{[99,1287,7692,27924,68459,119015,149511,135098,84962,34125,6825]_x}
       {30x^{13}(x+1)^{13}},
\]
\[
 U(x)-U(x+1)-\frac{1}{x^6}
 =\frac{[30,330,1636,4796,9145,11700,9906,5148,1287]_x}
       {30x^{11}(x+1)^{11}}.
\]
Both right sides are positive. Sum these successive differences starting at the integer \(n\), and use \(L(x),U(x)\to0\) as \(x\to\infty\). This gives \(L(n)\le Z_n\le U(n)\).

## All \(n\ge813\)

After clearing positive denominators the comparisons needed to invert the enclosure reduce to three further polynomial identities:
\[
 30x^{13}L(x)=[82143,202059,216516,132105,50206,12177,1842,159,6]_{x-3},
\]
\[
 576x^{11}\bigl(1-P(x)U(x)\bigr)=[285042,499347,342394,113086,17550,975]_{x-3},
\]
\[
\begin{aligned}
1440x^{13}\bigl((P(x)+1/96)L(x)-1\bigr)
={}&[3712035549828144384,\ 706921709198030167437,\ 6083309317604871333,\\
   &22435669877616360,\ 45969249847753,\ 56512908686,\ 41684961,\ 17082,\ 3]_{x-813}.
\end{aligned}
\]
Their coefficients are positive. Thus \(L(n)>0\) and \(P(n)<1/U(n)\le1/Z_n\le1/L(n)<P(n)+1/96\). Also \(0<1625/(192n)<1/96\). Since \(96P(n)\) is an integer, the distance from \(P(n)\) to the next strictly larger integer is at least \(1/96\). Both \(Z_n^{-1}\) and the expression inside the floor in (1) have floor \(\lfloor P(n)\rfloor\).

## The finite range and the least threshold

For \(1\le n\le812\), put \(S=\sum_{j=0}^3(n+j)^{-6}\) and let \(m_n\) be the integer on the right of (1). Using the enclosure at \(n+4\) gives
\[
 0<S+L(n+4)\le Z_n\le S+U(n+4).
\]
In [check.py](check.py), each of the 812 claims is checked by the two rational inequalities
\[
 m_n\bigl(S+U(n+4)\bigr)\le1
 \quad\text{and}\quad
 1<(m_n+1)\bigl(S+L(n+4)\bigr).
\]
They imply \(m_n\le Z_n^{-1}<m_n+1\). The same finite check gives equality with \(\lfloor P(n)\rfloor\) for \(782\le n\le812\), and gives \(\lfloor Z_{781}^{-1}\rfloor=1448222973359256\) and \(\lfloor P(781)\rfloor=1448222973359255\). Together with the large-index comparison this proves the stated minimality.

The pinned [Lean proof](ZetaSix.lean) proves the exact real-series statement, including the successive-difference identities, the finite rational comparisons, the floor bridge and the two theorems certifying minimality. Run it with the catalog's pinned checker. The independent finite replay is \(\texttt{python check.py}\).
