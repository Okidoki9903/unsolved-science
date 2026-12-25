# Twelve occurrences in each quarter suffice

At order \(n=4s-1\), split the endpoint-move word into four consecutive pieces of lengths \(s,s-1,s-1,s\). If each piece contains at least twelve letters of **each** kind, the cactus has a hooked Skolem labeling. This condition depends on just eight counts. There is no bound on the run lengths inside or across the pieces. Reversing the word or interchanging its letters preserves the condition.

Use the two base frames and the terminal-row graft in the [individual degree proof](LINEAR-DEGREE.md). Here are the needed replacements for its interval bounds. Put \(c=2s-1\). In shifted O’Keefe, every regular early row forced high by a low \(\le K_0\) has \(i\ge s-1\). If \(i=s-1\) or \(i=s+1\), the remaining suffix \([i,c)\) contains at least eleven R's by the second piece. Hence \(u-L_i\le c-i-11+2\) and \(i-(u-L_i)>1\). For \(i\ge s+2\) even the elementary bound \(u-L_i\le c-i+2\) suffices. The position \(i=s\) is the unit. The center coordinate exceeds three because the initial half has at least 24 L's. Thus \(U<K_0\) again suffices for this frame.

In complementary Bang, let \(a,b\) count the L letters of the first and second halves. Each half contains at least 24 letters of each kind. This gives \(v\le c-24+3\) at the central left endpoint and \(b\ge24\), enough for all fixed-private and terminal comparisons in the base proof. If that direction remains uncovered, a selected early high must reach the final right rail at \(i\le s-1\) and \(T-P(i)\le i+8\). The entire second piece lies in \([i,c)\). Consequently \(a-P(i)\ge12\) and \(b\le s-5\).

If the middle letters differ, both directions failing the original O’Keefe low-K rule would give \(T\ge2s-3\) in either complementary Bang reading. An early high reaching the final right endpoint would require a label at least \(10s-9\). The first \(s-1\) moves contain at least eleven R's, because the first piece has at least twelve. For \(i\le s-1\),
\[
L_i+8s-1+i-[i>s]\ \le\ 8s+2+(s-1)+P(s-1)\ \le\ 10s-11 .
\]
This excludes the rail obstruction.

If the middle letters agree, normalize them to LL and orient so that the central L run has \(\alpha\ge d\) letters before and from \(c\). A failed base pair in both directions gives \(a,b\le s-5\). Since the second piece has at least twelve R's and ends with those \(\alpha\) letters, \(\alpha\le s-13\). At least twelve L's from the first piece lie strictly before this run, so the shortened O’Keefe left endpoint \(u\ge\alpha+13\). The low-K test holds after deleting the last \(d\) central letters because the final left endpoint is at most \(a+b-d+3<2s-1\). The front and its quarter counts are unaffected by this deletion. All last \(\alpha\) early rows are after the unit. The lower donor labels are above A, and their upper labels have the even deficits \(2,4,\ldots,2d\) from the retained joint. The only ordinary high candidates this close to the joint have odd deficits. These are exactly the inequalities needed for the terminal-row construction.

If the longest run has length $D$, every interval of length $D+1$ contains both letters. The shortest quarter has length $s-1$, so the condition holds whenever $s-1\ge12(D+1)$. Each joint of run length $r$ has degree $2(r+1)$. Thus $s\ge6\Delta+1$ suffices for maximum vertex degree $\Delta$.

## Counting unlabelled graphs

Let \(F_{4s-1}\) denote the fraction of unlabelled cut-path shapes admitting the required labeling. For a uniformly chosen move word, each one-letter count in a piece of length \(h\) is binomial with parameters \(h\) and \(1/2\). There are eight counts; all four pieces have length at least \(s-1\). Taking their union bound and then passing to unlabelled shape orbits gives
\[
1-F_{4s-1}\ \le\ \min\left(1,\ \frac{16}{2^{s-1}}\sum_{j=0}^{11}\binom{s-1}{j}\right).
\]
Indeed reversal and complementation preserve the sufficient condition; each orbit has at most four words and at least two. Thus the fraction of bad orbits is at most twice the fraction of bad words. The upper bound is \(O(s^{11}2^{-s})\). The large-graph labeling is individual; this counting estimate concerns the shapes outside the sufficient condition.

There is also an exact count of the shapes that satisfy the eight tests. Put $H=2^{2s-1}$ and
$$
 b_h=\sum_{j=12}^{h-12}\binom{h}{j},\qquad B=b_s b_{s-1},
$$
where an empty sum is zero. The identity fixes $B^2$ qualifying words, since either half has $B$ choices. Reversal fixes $B$ qualifying words and reversal followed by complementation fixes another $B$. Choose the first half and the symmetry determines the second. Complementation alone fixes no word. The same four counts on all words are $H^2,H,H,0$. Averaging the fixed-word counts over the four symmetries counts the orbits, which are the unlabelled shapes. In particular
$$
F_{4s-1}\ge\frac{B(B+2)}{H(H+2)}\ge (B/H)^2,
\qquad
1-F_{4s-1}\le\min\!\left(1,\frac{8}{2^{s-1}}\sum_{j=0}^{11}\binom{s-1}{j}\right).
$$
The last inequality follows by applying the eight-event union bound to the raw word fraction $1-(B/H)^2$. For example, at $s=40$ the quarter criterion alone covers more than $96.85\%$ of the unlabelled shapes. At $s=64$ its missed fraction is below $0.000000536$. The [orbit checker](orbits.py) directly enumerates small analogous thresholds and compares them to the fixed-word formula.

Run `python -I -B -O quarters.py` and `python -I -B -O tail.py` from this directory. The first replay checks 965 actual labelings including 34 central donations. The longest observed run has length 774. The second checks 192 labelings with up to 22 donated triangles at once. The replays use the shared two-site label scorer and its Z3 Python dependency. [Quarter-count checker](quarters.py) · [Terminal graft checker](tail.py)
