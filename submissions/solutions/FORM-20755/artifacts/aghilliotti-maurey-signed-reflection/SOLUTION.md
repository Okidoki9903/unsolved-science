# A non-narrow Maurey isometry for every finite \(p\)

Krasikova's Problem 3.1 in Plichko and Popov's 2012 problem list asks whether a non-narrow Maurey operator exists on \(L^p[0,1]\) when \(p\ne2\). Here \(L^p\) is real and \(1\le p<\infty\). The answer is yes for every \(p\) in the stated range. [Some open problems on Banach spaces, §3, pp. 205–206](https://matstud.org.ua/texts/2012/38_2/203-211.pdf#page=4)

Let \(r(t)=1-t\). Let \(s(t)\) be \(1\) below \(1/2\), \(-1\) above \(1/2\), and \(0\) at \(1/2\). Define

\[
 (Tf)(t)=s(t)f(r(t)).
\]

Reflection preserves Lebesgue measure and \(|s|=1\) almost everywhere. Thus \(T\) is a well-defined real linear isometry on \(L^p\). Since \(s(r(t))=-s(t)\) and \(r(r(t))=t\), it satisfies \(T^2=-\mathrm{Id}\) almost everywhere and is onto.

Take any measurable \(A\) and any mean-zero sign \(h\) on \(A\), so \(h^2=1_A\) almost everywhere. The integrand \(g(t)=h(t)(Th)(t)\) is bounded and satisfies \(g(r(t))=-g(t)\). Consequently

\[
 \int_0^1 h(t)(Th)(t)\,dt=0.
\]

For every \(A\), zero belongs to the weak-star closure of the set of its mean-zero signs. Indeed, to meet any weak-star neighborhood of zero, approximate its finitely many \(L^1\) tests by simple functions on a common finite measurable partition. Split every cell intersected with \(A\) into two parts of equal measure, and assign opposite signs to the two parts. The moment against each simple function vanishes, and the \(L^1\) approximation errors bound the moments against the original tests. For null \(A\), the zero sign suffices.

Thus both weak-star upper and lower limits of the pairing in §3 are zero. The infimum and supremum over finite partitions are also zero, giving zero upper and lower Maurey measures and Maurey seminorm zero. To rule out narrowness, take \(A=[0,1]\) and \(\varepsilon=1/2\). For every sign on this \(A\) one has \(\|Th\|_p=\|h\|_p=1\).

Krasikova's companion paper *On connections between narrow and Maurey operators on the spaces \(L_p\)* uses signed swaps of pairs of orthonormal basis vectors in \(L^2\) and explicitly leaves the \(p\ne2\) example open. The measurable reflection swaps the two Lebesgue halves and preserves the \(L^p\) norm simultaneously for every \(p\). The companion paper's Proposition 1 gives the sufficient zero-limit criterion used here directly from the definitions. The 2010 paper by Krasikova and Popov introduced the Maurey seminorm and proves that a non-Maurey operator is an isomorphic embedding on a suitable copy of \(L^p\). [Krasikova, Proposition 1 and Example 1, pp. 121–122](https://media.chnu.edu.ua/media/skboesq0/120-122-krasikova.pdf#page=2) [Krasikova and Popov, 2010, pp. 38–42](https://media.chnu.edu.ua/media/o5fb5tj3/38-42-krasikova-popov.pdf)

`MaureySwap.lean` proves `MaureySwap.problem_3_1` on Mathlib's real \(L^p\) space for the Lebesgue unit interval. The theorem constructs a continuous real linear map, verifies norm preservation and \(T^2=-\mathrm{Id}\), proves the zero pairing and its weak-star limit on every measurable set, and disproves the source's narrowness predicate. The description of the upper and lower Maurey measures from that limit uses the criterion and the written definition above.
