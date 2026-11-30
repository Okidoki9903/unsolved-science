# ARXM-30155 spec audit: Problem 3 of arXiv:1201.5156 was answered, in both directions, in 1991

## Finding

Problem 3 of Niculescu and Prajitura, "Some open problems concerning the convergence of positive series"
(arXiv:1201.5156), quoted below, is answered by a 1991 paper. We found no citation of it in the arXiv v1 source of the problem paper (its bibliography has no Powell or Salat entry) or in the merged solution (the 2014 journal version was not read):
Barry J. Powell and Tibor Salat, "Convergence of subseries of the harmonic series and asymptotic densities of sets of
positive integers", Publications de l'Institut Mathematique (Beograd), Nouvelle serie 50(64) (1991), 60-70,
http://elib.mi.sanu.ac.rs/files/journals/publ/70/n064p060.pdf . In their notation M(x) = |M cap [1, x]|.

* The "no" under the problem's stated limsup is their Theorem 1: if g(x) -> +infinity, arbitrarily slowly, there is
  an infinite M with sum over M of 1/m < +infinity and limsup M(x) g(x)/x = +infinity. With g = log x, or
  g = log x log_2 x ... log_k x, this is a convergent harmonic subseries whose upper density of weight n/ln n, or of
  the k-fold iterated-log weight, is infinite, hence positive. Their construction is a sparse union of blocks, the
  same idea as below.
* The "yes" under a liminf reading is their Theorems 3, 4 and 5. Theorem 3 (g = log x; the paper introduces it as a result "Professor A. Schinzel remarked" and omits its proof as an easy consequence of Theorem 4), Theorem 4 (g(x) = O(log x log_2 x)) and Theorem 5 (g(x) = O(log x log_2 x ... log_k x)) each say: if the sum over M of 1/m converges, then liminf M(x) g(x)/x = 0. The k-fold iterated-log weight is covered by Theorem 5.

So the item's question is closed, by a 1991 result. The solution merged on this item (ARXM-30155/unbowedgod-problem3-weighted-density-counterexample) formalizes the "no" direction in Lean; its files contain no citation of Powell and Salat, and it does not address the liminf reading. This audit adds the attribution and that direction. Nothing here is claimed as new. The rest of this file is our own
self-contained proof of both directions and an exact check of its finite arithmetic, kept as supporting material.

## The question (verbatim from the TeX source)

> Given an increasing function $\varphi:\mathbb{N}\to(0,\infty)$ with $\lim_{n\to\infty}\varphi(n)=\infty$, we define the upper density of weight $\varphi$ by the formula
> $$\bar d_{\varphi}(A)=\limsup_{n\to\infty}\frac{|A\cap[1,n]|}{\varphi(n)}.$$
> Does every subset $A\subset\mathbb{N}$ with $\bar d_{n/\ln n}(A)>0$ generate a divergent subseries $\sum_{n\in A}\frac1n$ of the harmonic series?
> What about the case of other weights $n/[(\ln n)(\ln\ln n)\cdots(\underbrace{\ln\ln\cdots\ln n}_{k\text{ times}})]$?

## Answer

**No, for the weight $n/\ln n$ and for every $k\ge1$**, read literally with the $\limsup$ the problem itself states. For every $k$ there is $A\subset\mathbb N$ with $\bar d_{\varphi_k}(A)\ge 1>0$ and $\sum_{n\in A}1/n<\infty$ (here $\varphi_k(n)=n/(L_1(n)\cdots L_k(n))$, $L_j$ the $j$-fold iterated natural logarithm; $\varphi_1=n/\ln n$). Every part of the question is settled, under that literal reading.

Context and scope, stated plainly:

* The paper's own displayed definition of "positive upper density" for the ordinary density $\bar d(A)$ writes $\liminf$ (a typo; it is identical to the lower density line above it). Problem 3, however, defines $\bar d_\varphi$ with $\limsup$ explicitly, and we answer that.
* The result is elementary. It shows the $\limsup$ analogue of the paper's lemma on positive lower density (which forces divergence for non-increasing terms) fails. The paper's lemma for sets of positive upper density proves the positive-upper-density case for the plain density (weight $n$) is divergent; by Theorem 1 of Powell and Salat (1991), credited above, the weight $n/g(n)$ fails to force divergence for every $g\to\infty$, however slowly, so $n/\ln n$ is one such weight and not a threshold.
* For the $\liminf$ reading ($\liminf |A\cap[1,n]|/\varphi_k(n)>0$) the answer is **yes**, so the question is settled under either reading. That direction is Theorems 3-5 of Powell and Salat (1991) (Theorem 3 per a remark of A. Schinzel); neither direction is claimed as new. Proof, for completeness: write $a(n)=|A\cap[1,n]|$ and suppose $a(n)\ge c\,\varphi_k(n)$ for all $n\ge n_0$, with $c>0$. Abel summation gives, for $N>n_0$,
  $$\sum_{n\in A,\,n\le N}\frac1n=\frac{a(N)}{N}+\sum_{n<N}\frac{a(n)}{n(n+1)}\ \ge\ c\sum_{n_0\le n<N}\frac{\varphi_k(n)}{n(n+1)}\ \ge\ \frac c2\sum_{n_0\le n<N}\frac{1}{n\,L_1(n)\cdots L_k(n)},$$
  and the right side diverges as $N\to\infty$ by the integral test, since $\int^{X}\frac{dx}{x\,L_1(x)\cdots L_k(x)}=L_{k+1}(X)+O(1)\to\infty$.
* Which reading the authors meant, from the TeX source: the paper's display of "positive upper density" for the plain density (`main.tex` lines 292-295, liminf at line 294) writes $\liminf$, which makes it identical to the "positive lower density" display above it (lines 287-290, liminf at line 289), so that line is a typo. Its lemma that a set of positive upper density gives a divergent subseries is the genuine $\limsup$ statement. Problem 3 (lines 688-697, limsup at line 693) defines $\bar d_\varphi$ with $\limsup$ explicitly.

## Construction and proof

Fix $k\ge1$. Write $P(x)=L_1(x)L_2(x)\cdots L_k(x)$, defined and positive for $x$ large (all $L_j(x)>0$), and $P(x)\to\infty$. Choose integers $N_1<N_2<\dots$ such that for every $m\ge1$:

1. $L_k(N_m)>0$ (so $P(N_m)$ is defined) and $P(N_m)\ge \max(4,\,2^m)$;
2. $N_m\ge 2N_{m-1}$ (with $N_0=0$) and $N_m\ge\max(4,2^m)$.

This is possible because $P(x)\to\infty$. Let $s_m=\lceil N_m/P(N_m)\rceil$ and $B_m=\{N_m-s_m+1,\dots,N_m\}$ (the last $s_m$ integers up to $N_m$). Put $A=\bigcup_m B_m$.

**Block lies in $(N_m/2,N_m]$.** $s_m\le N_m/P(N_m)+1\le N_m/4+1\le N_m/2$ because $N_m\ge4$ (condition 2). So every element of $B_m$ is $\ge N_m-s_m+1> N_m/2$.

**Disjoint.** Min $B_m>N_m/2\ge N_{m-1}\ge\max B_{m-1}$.

**Upper density is positive.** $A\cap[1,N_m]\supseteq B_m$, so $|A\cap[1,N_m]|\ge s_m\ge N_m/P(N_m)=\varphi_k(N_m)$. Hence the ratio at $n=N_m$ is $\ge1$ for infinitely many $n$, and $\bar d_{\varphi_k}(A)\ge1>0$.

**Subseries converges.** Each $n\in B_m$ exceeds $N_m/2$, so
$$\sum_{n\in B_m}\frac1n\le \frac{2s_m}{N_m}\le \frac2{P(N_m)}+\frac2{N_m}\le \frac{2}{2^m}+\frac{2}{2^m}=4\cdot2^{-m}.$$
Thus $\sum_{n\in A}1/n\le\sum_m4\cdot2^{-m}=4<\infty$. $\blacksquare$

(Weight $\varphi$ in the problem is required to be increasing and defined on all of $\mathbb N$; $n/\ln n$ is not even defined at $n=1$ and iterated-log weights need $n$ large. The $\limsup$ only sees large $n$, so this is immaterial; one may replace $\varphi_k$ by any increasing function agreeing with it for large $n$.)

## Explicit instance and mechanical check

`verify_blocks.py` (standard library, exact `int`/`Fraction`, `python3 -I`) takes $N_m=2^{2^m}$ and checks, for $k=1$ ($m=2..8$) and $k=2$ ($m=3..8$), with the rational lower bounds
$P(N_m)\ge P_m:=\tfrac23 2^m$ (k=1) and $\tfrac23 2^m\cdot\tfrac m3$ (k=2):
$\ s_m=\lceil N_m/P_m\rceil\ge N_m/P(N_m)$; $s_m\le N_m/2$; disjointness; block sum $\le 2/P_m+2/N_m$; geometric decay of these bounds; and that the lower-density ratio $|A\cap[1,N/2]|/\varphi_k(N/2)$ is tiny (so the $\liminf$ version fails for this $A$, which is why $\limsup$ is the point).

The constants rely on $\ln2>2/3$ ($\Leftrightarrow e^2<8$, checked from $e<\sum_{i\le20}1/i!+1/(20!\cdot20)<2.72$) and $\ln(3/2)<1$ ($3/2<2.7<e$), used as $L_1(N_m)=2^m\ln2$ and $L_2(N_m)=m\ln2+\ln\ln2\ge\tfrac23m-1\ge m/3$ for $m\ge3$.

**What is and is not machine-checked.** The script checks the finite arithmetic for $k=1,2$ over the listed $m$ and the constants. The general-$k$ statement and the infinite tail ($m>8$) rest on the written proof above (existence of $N_m$ from $P(x)\to\infty$; tail bound $4\cdot2^{-m}$). No Lean proof was attempted.

## Prior work

Powell and Salat (1991), Theorems 1 and 3-5 (Theorem 3 per a remark of A. Schinzel), answer both readings (see Finding). The paper arXiv:1201.5156 itself: its lemma on subseries over sets of positive lower density and its lemma on sets of positive upper density (the plain-density case, weight $n$); Erdos' conjecture on divergent reciprocal sums (the stated motivation) is untouched here.
