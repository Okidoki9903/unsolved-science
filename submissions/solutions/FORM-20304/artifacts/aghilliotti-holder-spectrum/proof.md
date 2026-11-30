# A gap in both Hölder extension spectra

Lancien and Randrianantoanina's Problem 5.5 asks whether the extension exponent sets \(B_C(X,Y)\) and \(\widetilde B_C(X,Y)\) must be intervals. In \(B_C\), every \(K\)-Hölder map of the given exponent from any subset of \(X\) to \(Y\) must extend to \(X\) with constant \(CK\). The second set is the intersection of \(B_{C+\varepsilon}\) over all \(\varepsilon>0\). Section 5 explicitly includes a metric-space version and a Banach-space version. This result gives a negative answer for both spectra in the metric-space version. The Banach-space version is outside the scope of the counterexample. [Extracta Mathematicae 20 (2005), §5, printed pp. 55–56](https://matematicas.unex.es/~extracta/Vol-20-1/20J1Masly.pdf#page=6).

Let \(X=\{0,1,2,4\}\) with the usual distance and let \(Y=\mathbb R/(24/5)\mathbb Z\) with the shortest-arc distance. Set \(C=101/100\) and \(a=\log(C)/\log 4\). Both spectra contain \(a\) and \(1\) and omit \(1/2\), with \(0<a<1/2\).

## The two included exponents

For a nonempty subset \(S\subseteq X\), fix \(q\in S\). Retain the original map on \(S\) and take its value at \(q\) at every new point. All distinct source distances lie in \([1,4]\). If the original map is \(K\)-Hölder of exponent \(a\), the extended map's distance between any distinct points is at most \(K4^a=CK\), which is at most \(CK\) times their source distance to the power \(a\). An empty domain admits a constant extension.

At exponent \(1\), take a \(K\)-Lipschitz map on a nonempty subset \(S\). Between consecutive points of \(S\), interpolate at constant speed on any shortest arc between the corresponding values. Extend constantly on the two outside parts of the line. Each piece has speed at most \(K\). For two positions on different pieces, use the triangle inequality at the intervening breakpoints and add the lengths of the segments in the source. This proves the \(K\)-Lipschitz bound across all pieces. Restricting this extension to \(X\) proves \(1\in B_1(X,Y)\), hence \(1\in B_C(X,Y)\).

Membership in \(B_C\) implies membership in \(\widetilde B_C\) by monotonicity in the constant.

## The omitted exponent

Take the domain \(\{0,2,4\}\) and values \(0,7/5,14/5\) on the circle, in that order. Their distances are \(7/5,7/5,2\) along the three shorter arcs. Because \(7/5<\sqrt{2}\) and \(2=\sqrt{4}\), the map is \(1\)-Hölder of exponent \(1/2\).

Suppose it extends at this exponent with constant \(D=51/50>C\). Take a shortest representative \(u\) of the image of \(1\), so that \(|u|\le D\) from its distance to \(0\). If \(u<0\), its distance to \(7/5\) is the smaller of \(7/5-u\) and \(24/5-(7/5-u)\), each greater than \(D\). This violates the constraint between source points \(1\) and \(2\). Therefore \(0\le u\le D\).

Now \(14/5-u\ge89/50\) and \(24/5-(14/5-u)=2+u\ge2\), so the distance from \(u\) to \(14/5\) is at least \(89/50\). The bound between \(1\) and \(4\) requires a distance at most \(D\sqrt3\), whose square is \(7803/2500\), strictly below \((89/50)^2=7921/2500\). Thus \(1/2\notin B_D(X,Y)\). Since \(D=C+1/100\), this excludes \(1/2\) from both spectra at \(C\).

## Related results and verification

Naor's phase transition concerns isometric versus finite-loss extension for \(L_p\) and \(L_q\) spaces, and Delpech's examples address closure of the union over constants in Problem 5.2. The counterexample here concerns the interval property at a fixed constant and at all constants just above it, for the same pair of metric spaces. [Naor, *Mathematika* 48 (2001), 253–271](https://web.math.princeton.edu/~naor/homepage%20files/extension.pdf), [Delpech, *Extracta Mathematicae* 23 (2008), 131–137](https://matematicas.unex.es/~extracta/Vol-23-2/23J2Delp.pdf).

In the Lean proof, `Good` quantifies over every subset of the finite source, every partial map, and every positive Hölder constant. Its maps are represented by arbitrary functions on \(\mathbb R\) with bounds and agreement required only on their indicated subsets. Every partial map into the nonempty circle has such a total representative. The target uses Mathlib's metric on `AddCircle`. `both_spectra_have_a_gap` verifies the six membership and nonmembership assertions, and `problem_five_five` proves that neither spectrum is an interval. The Lean interpolation proof adds one omitted point at a time using its closest supplied points on either side. All inequalities in the obstruction are exact.
