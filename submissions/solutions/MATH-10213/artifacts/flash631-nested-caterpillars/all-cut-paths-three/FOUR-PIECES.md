# Reduction to four almost constant pieces

Let \(n=4s-1\), \(s\ge12\), and suppose the two middle moves differ. We either find a direct labeling or reduce the word to four pieces with at most fourteen deviations from prescribed letters. The [extreme-count branch](EXTREME.md) handles the small exceptional halves discussed in the reduction.

Choose the first orientation with \(w_{c-1}w_c=RL\). For the other orientation reverse the word and interchange its two letters. Both then have the same central RL. If the first has \(T=c+\Delta\) left moves, the other has \(c-\Delta\). Let \(P(i)\) count left letters strictly before \(i\), \(a=P(c)\), \(b=T-a\), and define \(f=[w_0=L], g=[w_s=L], e=[w_{c+1}=R], z=[w_{2c-1}=R]\).

First consider shifted O’Keefe with its central move R. Its final left endpoint is \(U=T_O+f_O+g_O+1\), and its low K candidate is \(c+2f_O\), with the subscripts denoting the O’Keefe letter names. If \(T_O\le c-3\) then \(U<K_0\). The low-K comparison applies regardless of the order of the letters. The central left coordinate is at least two, since the previous move is L. At equality two, that move is the only L in the entire early part, both bonus bits vanish and the high-K exception for incoming L applies. Thus we may assume \(|\Delta|\le2\). [Low-K comparison and central exception](IMBALANCE.md)

Suppose first that \(a\ge2s-3\) in either Bang orientation. Its first half has at most two R's and its second half at most four L's. Alternatively if \(b\le4\), its first half has at most six R's, because \(a\ge 2s-7\). A string with at most \(j\) exceptional letters has at most \(2j+1\) runs. Thus in both cases at most 22 runs suffice.

We may now use \(a\le2s-4, b\ge5\) in each orientation. In its complementary O’Keefe frame the central left coordinate is at least \(c-a\ge3\). If low K is available it settles that orientation. Otherwise the shifted Bang rules can only fail when a selected regular early high reaches the final right rail. For completeness the center has left coordinate \(v=a+2f+g\), all central and late ordinary tips are at most \(v+6s+1\), and the excesses of B's high and the terminal high above this bound are respectively \(2s-2-a+f-g>0\) and \(b-1-e-2z>0\). The final right endpoint \(R=8s-2+T+2f-(1-g)-e-2z\) exceeds B's high \(8s-1+3f\). When complementary low K is unavailable, the terminal high exceeds B's high by at most one, below every other early high. Equality with B forces the last step left. The alternative low at B is in the terminal skipped interval and exceeds the early low cutoff \(v+2s-5\). All other fixed and ordinary separations are the original row comparisons. [Literal rows and terminal tip switch](LAYOUTS.md#the-shifted-bang-frame) · [Final right rail comparison](EQUAL-17.md)

The two exact conditions for this remaining failure at an early row \(p\) imply

\[
2p+a-P(p)+g\le 2s+1,\qquad T-P(p)\le p+2-g+e+2z.
\]

Indeed, selection high first gives \(2p+a-P(p)\le2s+1\) even past the skipped unit. Thus \(p<s\), since \(p=s\) is the unit. In that first stream the low is \(P(p)+2f+4s-3-2p\) and has to exceed \(v+2s-5\). The selected high \(P(p)+2f+8s-1+p\) has to reach \(R\).

Put \(d=s-p\), \(X=p-P(p)\), \(A=a-P(p)\). The first half consists of a prefix with \(X\) right letters and a suffix with \(A\) left letters. The inequalities give

\[
 A\le 2d+1-g,\qquad X\le3-g+e+2z-\Delta-2d,
 \qquad X+A\le4-2g+e+2z-\Delta.
\]


At this point the \(p\) and \(c-p\) letters of the first half have respective designated letters L and R. Respectively \(X\) and \(A\) letters disagree. Since \(X\ge0\), the second inequality gives \(1\le d\le4\). Reverse and complement to get the analogous pair of pieces on the second half. The normalized word has four pieces of lengths \(s-d_1,c-s+d_1,c-s+d_2,s-d_2\) with designated letters \(L,R,L,R\). In the second reading the imbalance changes from \(\Delta\) to \(-\Delta\). Therefore the total number \(E\) of deviations is at most
\[
  8-2(g_1+g_2)+e_1+e_2+2(z_1+z_2)\le12+e_1+e_2\le14.
\]
The variables \(e_i,g_i,z_i\) are the bonus bits in the two readings. The endpoint exception paragraph used \(a\ge2s-3\) or \(b\le4\); in that branch the lesser of the two minority counts \(c-a,b\) is at most four and their absolute difference is \(\lvert\Delta\rvert\). Thus the [extreme-count check](EXTREME.md) covers that branch at every \(s\ge12\). All remaining graphs either have labels from the sufficient rules or have the stated four-piece form. This is the projection used by [the direct construction](DIRECT.md) and by the finite opposite-center censuses from \(s=13\) through 16. The [two-pivot bridge](bridge/PIVOTS.md) uses the same reduction.
