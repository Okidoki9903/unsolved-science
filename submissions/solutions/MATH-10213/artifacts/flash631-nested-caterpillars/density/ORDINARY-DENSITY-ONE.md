# Almost every unrestricted cut-path cactus at orders divisible by four

Let \(F_n\) be the fraction of different unlabelled \(n\)-triangle cacti whose cut vertices induce a path and which admit Rosa's prescribed labeling. There is no bound on the degrees or on the number or placement of extra triangles. Then
\[
 \lim_{m\to\infty}F_{4m}=1,\qquad
 \limsup_{m\to\infty}m(1-F_{4m})\le\frac{3}{2\pi}.
\]
Together with the order-\(4m+1\) theorem, this gives limiting fraction one in both graceful order classes. The estimates concern this entire cut-path class. Individual exceptional shapes may also be graceful. [Counting measure and earlier construction](README.md)

## Comparing two pairings when the center is isolated

A word of \(N=4m-1\) left/right moves gives the sequence of cut vertices by its run lengths. Reversing or exchanging the two letters preserves the graph. Number from zero and write \(c=2m-1\) for the center. The Table 12 construction gives a labeling whenever the center has an equal neighbor and the early high privates lie below the last right endpoint: read the word in the direction where the preceding neighbor agrees. This endpoint condition holds off the exponentially small deviation event proved below. [Table 12 and its endpoint bounds](README.md)

For the remaining words name the letters so that the middle three are LRL. Put \(a=\#R[0,c)\) and \(x_i=\#R[0,i)\). We apply Table 12 to the *complement* and the [Davies pairing](../alternating/ALTERNATING-DAVIES.md) to the word as written. All intervals used below have unit steps except at the exceptional drops identified in those tables.

In Table 12 let \(\beta=[w_{m-1}=\mathrm R]\). The left endpoint at B is \(a+\beta\). The middle C goes right to B and uses the private \(a+\beta+8m+2\). The regular rows use a low private when it is at most \(a+\beta+2m-2\), as in the [two-joint placement](../joints/two_joint_zero.py). For an early index \(h<m-1\) its high candidate is \(8m+3+h+x_h\). If the other separations hold, failure therefore requires
\[
 h+x_h=a+\beta-1,\qquad 3h\le 2m-3. \tag{1}
\]
Indeed, taking high requires \(2h+a+\beta-x_h\le2m-2\). The unit row uses the hole in its outgoing width-two move.

In Davies's pairing put \(\alpha=[w_0=\mathrm L]\). The first step has width two. Use private 1 at A when \(\alpha=1\), or \(12m-1\) when \(\alpha=0\), in the hole of that first step. At the last early row B let \(u=2m-1-a+\alpha\). Use the early low private when at most \(u+2m-2\), and take \(7m+L_H,\ u+6m-1,\ u+8m-1\) respectively on H, B and F. All late choices are low. For \(1\le i<m\), the early low and high candidates are \(4m-1-i-x_i+\alpha\) and \(8m+2i-x_i+\alpha\). Collision with F's high private therefore requires
\[
 i+x_i\le a+1,\qquad 2i-x_i=2m-2-a. \tag{2}
\]

For completeness call a word regular if the number of R's on *every* interval of length \(l\) differs from \(l/2\) by at most \(m/40\). This definition is invariant under reversal and complement. For \(m\ge400\) the following bounds suffice on a regular word. In Table 12 each forced early high satisfies \(2h+a-x_h\le2m\) in the isolated case, including the stream after the unit; the two width constants change the inequality by at most two if the center has an equal neighbor. Here \(a\) counts the normalized left letters before the central move and \(x_h\) counts the same letters before \(h\). Consequently \(h<0.72m\), so it is before the unit. Its high is at most \(8m+3+h+x_h<9.2m\). The least right endpoint exceeds \(9.8m\), using the before- and after-center interval bounds. The exceptional middle high, when used, is also below \(9.2m\). The Table 12 separation of early lows, unit hole, B and late privates uses only the listed widths and gaps. With its middle low the cutoff reserves that label explicitly; with its middle high the only remaining failure is (1).

In the Davies layout a forced early high requires \(i+x_i\le a+2\) in either regular stream. Thus \(i<0.72m\), and its high is below \(9.2m\). The least right endpoint \(u+10m-1-b-\delta\) exceeds \(9.8m\), where \(b\) counts the \(2m-2\) right moves after F (that is, right letters among those moves) and \(\delta\in\{0,1\}\) is the possible extra right unit. Regular low candidates decrease strictly, ending above \(u\), and early high candidates increase strictly. H's high exceeds B's since \(u-L_H\le m\). It is below all early high candidates: when \(\alpha=1\), H is at most \(8m+1\) and the first early high is at least \(8m+3\); when \(\alpha=0\), H is at most \(8m-1\) and the first early high is at least \(8m+1\). F exceeds H and B. The late left privates decrease strictly from at most \(u+6m-2\) to three above the last left endpoint. They are below B and above all left endpoints. These bounds also protect A's skipped label. The only remaining Davies failure is (2).

## Only two suffix lengths can obstruct both constructions

Suppose both (1) and (2) hold in one orientation. From the first relation in each, \(i+x_i\le h+x_h+2\), hence \(i\le h+2\). Since \(2i-x_i\) increases by one or two per step, \(2i-x_i\le2h-x_h+4\). Substitute (1) into the equality of (2) to obtain
\[
 2m-7\le 3h\le 2m-3.
\]
Thus \(h\) is one of at most two integers fixed before the word is seen. For each such \(h\), the suffix of length \(l=c-h\) before the center must satisfy \(\#R[h,c)+\beta=h+1\).

Choose a uniform random word and condition on its normalized isolated center. The last letter of this suffix is L. The letter giving \(\beta\) lies inside the suffix and differs in position from that last letter. The other \(l-2\) letters are independent fair bits. The probability of the required equality is exactly
\[
 q_h=\frac{\binom{l-2}{h+1}+\binom{l-2}{h-1}}{2^{l-1}} .
\]
Use zero for out-of-range binomial coefficients. The candidate suffixes on the *other* orientation lie wholly on the other side of the center. Consequently failure on both sides, outside the deviation event, has probability at most \((\sum_h q_h)^2\) conditional on the normalized middle being isolated. This uses the independent necessary suffix events; it does not assume independence after conditioning on regularity.

## From words to graph shapes

For a uniform word, a union bound and the fair-binomial Hoeffding inequality give probability at most \(16m^2 e^{-m/3200}\) of any nonregular interval. The center is isolated with probability \(1/4\). Each \(q_h\) is at most the maximum mass of \(\mathrm{Binomial}(l-2,1/2)\). Stirling's formula bounds it by \((1+o(1))\sqrt{3/(2\pi m)}\) because \(l=4m/3+O(1)\). Multiplying the square of the two-term bound by \(1/4\) gives \(3/(2\pi m)\) asymptotically. Passing from words to unlabelled graphs adds at most \(2^{-(2m-1)}\) to the failure bound by the [reversal count](README.md). In particular for \(m\ge400\) an explicit bound is
\[
 1-F_{4m}\ \le\ 16m^2 e^{-m/3200}
      +\tfrac14\bigl(\sum_h q_h\bigr)^2+2^{-(2m-1)}.
\]
The deviation term is deliberately loose at moderate orders. Existence for every individual graph remains open.

The [literal replay](ordinary_density_one.py) checks the two layouts independently for all 4,352 words with normalized isolated center at \(m=3,4\) and a further 512 trials, including 128 balanced controls at \(m=400,663\). Small-order failures are retained. A separate enumeration verifies the conditional binomial probabilities at \(m=8,9,10\). The limiting statement follows from the inequalities and counting argument rather than extrapolation from these runs.
