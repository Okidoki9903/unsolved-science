# A one-sided score for ternary cap sets

## Statement

Let $r_3(n)$ be the largest size of a set in $\mathbb F_3^n$ in which
$x+y+z=0$ implies $x=y=z$. Then

$$
\Lambda=\lim_{n\to\infty} r_3(n)^{1/n} > 2.22965686416 .
$$

The limit exists by taking products of caps and using superadditivity
of the logarithm. We use the filling theorem of [ZeHua Lu, Proposition
5.2](https://arxiv.org/pdf/2611.30110v1) and a new 32-step rule for
synchronizing the choices of local alphabets. Our reduction to finite
checks has two parts. [Sync.lean](Sync.lean) proves that three compatible
walks passing the rule must coincide. [certify.py](certify.py) checks
the growth estimate by integer arithmetic. [runs.py](runs.py) verifies
the counts in a second way.

The comparison is with the **asymptotic** bound
$2.22964960601069160972851$ in [PR 4821](https://github.com/Okidoki9903/unsolved-science/pull/4821).
The difference between these two lower bounds exceeds $0.00000725$.
Finding more than 512 points in dimension eight remains a separate open
target. We give no upper bound on $\Lambda$.

## The construction

Lu's Sections 2–5 supply the recursive scheme and the seven-dimensional
alphabets. [LaVerdi](https://github.com/alexanderlvdi/capset-lower-bound-/tree/aa3817c)
allowed the walk length to vary and optimized score intervals.
[Linge](https://github.com/Jacklinge12/capset-capacity-bound/tree/9e6632aea4ba76622e99885651350e9079aebe4c)
used a family of 27 rows as individual steps and obtained a bound above
$2.2296496059$ with 33 steps. PR 4821 selected more walks by testing
possible partners of a given walk. We keep Linge's 27 rows. We change
the score itself, using an inequality specific to one of the two
possible states of a triple. All walks here have length 32.

Write the eight bits of a row $r$ as $r_0,\ldots,r_7$, starting at the
least significant bit. The rows in decimal are

    209  57  85 177  29 109 205 229 233 173  99 139  39 120
     75 135 180 216 116 236 226  18 156 198 170  46  78

The source is $i=r_0$ and the destination is $j=1-r_1$. In a closed
walk, each destination is the next source, including the last-to-first
transition. Bits 2 through 7 describe physical positions. A one marks
a position. Three walks are **compatible** if at no time and physical
position are exactly two of the three bits one. Repeated walks are allowed.

Define the following integers for each row, using the number of ones
in all eight bits for its weight.

$$
h(r)=[\operatorname{wt}(r)\ne4],\qquad
g(r)=1-i-h(r),\qquad
b(r)=\begin{cases}i-j&i\ne j,\\h(r)&i=j.\end{cases}
$$

For a walk $w$ write $w_t$ for the row at time $t$ and $i_t$ for its
source. Accept a walk immediately if it contains row 236. Otherwise
accept precisely when both inequalities hold.

$$
\sum_{t=0}^{31}(1-i_t)\le 21,\qquad
\sum_{t=0}^{31}g(w_t)\ge b(w_0).
$$

The second test uses only one distinguished time.

### Why the score works

Suppose three compatible walks differ. At any step whose three rows
are not identical there is a bit with exactly two ones. This finite
property of the 27 rows is checked directly. Compatibility leaves
only the two port bits as possible witnesses. Let $s_t$ count source
ones in the three rows. Then $s_t=2$ or $s_{t+1}=1$ at that step.
If a value 2 occurs, the preceding rows have mixed destinations, so
they differ and force the preceding value to be 2 as well. Otherwise
a differing step forces the next value to be 1, and 1 propagates
forward. Cyclicity gives a constant state, 1 or 2.

For either constant state, row 236 belongs to no compatible triple.
For state 1 the three walks together have 64 zero sources, exceeding
$3\cdot21$. For state 2 the following small table explains the choice
of $g$ and $b$. Group rows by $(i,j,h)$, excluding 236.

| Type | $(i,j,h)$ | $g$ | $b$ |
|---|---|---:|---:|
| A | (0,0,1) | 0 | 1 |
| B | (0,0,0) | 1 | 0 |
| C | (0,1,0) | 1 | −1 |
| D | (1,0,0) | 0 | 1 |
| E | (1,1,0) | 0 | 0 |
| F | (1,1,1) | −1 | 1 |

The only unordered type triples in state 2 are AEE, BEF, CDF and BFF.
Their sums of $g$ are $0,0,0,-1$, respectively. Their sums of $b$ are
$1,1,1,2$. Thus every step contributes at most zero and the initial
step contributes strictly less than the three thresholds together.
Summing shows that at least one walk fails. This proves synchronization.

The score and threshold in Lean list the exceptional rows explicitly.
Their values on row 236 are immaterial because of the immediate
acceptance rule. The theorem `TernaryWalk.synchronize` uses periodic functions on the
natural numbers. Its compatibility mask places a one at each bit set
in at least two rows, with the bits set in all three removed. Dividing
by four discards the two port bits. The finite table is evaluated in
the Lean kernel. The proof covers arbitrary accepted walks and uses
no symmetry assumptions on the choice of their first rows.

## From walks to caps

We give the connection to Lu's argument explicitly because the length,
score and dimension differ. Use colors ordinary and marked, encoded as
0 and 1. The key properties of a two-color slot are that a zero-sum
triple cannot have two marked entries and one ordinary entry, and that
a same-color zero-sum triple recovers identical records with zero sums
in the remaining open positions. See Lu's Definition 2.1 and Proposition
2.3. In a scalar slot the ordinary choices are $+1,-1$ and the marked
choice is zero.

Use a scalar at bit 4 and a seven-dimensional slot at each of bits
2, 3, 5, 6, 7. At time 16 put the entire previous level at bit 5,
with the color prescribed by that bit. Delete the scalar at time 0.
Its marked choice gives ordinary output, while its ordinary choice,
represented by $+1$, gives marked output. Thus output color is
$1-r_4$ at time 0 and input color is $r_5$ at time 16.

Indeed, for equal output colors the deleted scalars can be restored
identically, hence with sum zero. For two marked outputs and one
ordinary output restore $+1,-1,0$. Every physical slot now forces
compatibility. Synchronization in the latter case contradicts the
different bits at the deleted position. In the former case it
recovers the same walk, after which the slot properties recover the
records and open-coordinate sums. This is exactly the induction
needed for recursion. Each new level contributes
$32(5\cdot7+1)-7-1=1144$ dimensions.

Let $K(X,Y)$ be the two by two matrix with rows indexed by output
color and columns by input color. Sum over accepted closed walks
with these colors, omitting the two positions used for deletion and
embedding. Each remaining marked seven-dimensional slot contributes
$X$. An ordinary one contributes $64+Y$ for its 64 isolated choices
or its open part. Each remaining scalar contributes 1 if marked or
2 otherwise. Thus there are 159 seven-dimensional factors and 31
scalar factors per walk.

Start with one empty ordinary record. The ordinary-to-ordinary entry
of the $m$th matrix power counts records through $m$ levels with
weights $X^A Y^B$ for the marked and open ordinary counts $A,B$.
The word rule depends only on the walks, so the pooling of all open
positions across levels in Lu's Proposition 5.2 is unchanged. For
$9B\le718A$ and $6A\le137B$ that result gives a cap of size at least
$cX^AY^B$ per record for a constant $c>0$ independent of the depth.
Record recovery proves disjointness and allows the caps to be united.

For $t=1.000001$, put
$K_-=K(Xt^{-718},Yt^9)$ and $K_+=K(Xt^6,Yt^{-137})$.
Every record outside the indicated region has its weight increased
by at least one of these substitutions. Its contribution is therefore
covered when we subtract both tilted powers. If the main matrix is
positive and its spectral radius exceeds both tilted radii, the
ordinary entry of $K^m-K_-^m-K_+^m$ grows as a positive constant
times $\rho(K)^m$ by Perron–Frobenius. Taking roots gives
$\Lambda\ge\rho(K)^{1/1144}$. This is Lu's Theorem 4.1 argument
with the new dimension.

## Arithmetic certificate

Start at $z=2<\Lambda$ using the nine-point cap in dimension three,
for instance the graph of $x^2+y^2$ over $\mathbb F_3^2$. A line in
this graph would have a nonzero projected direction with sum of
squares zero, which is impossible in this field.

For each round use the simultaneous lower probabilities in Lu's
Lemma 5.1, Table 2, rounded down at $10^{-12}$. These smaller
probability bounds suffice at each node of the filling construction.
The following spells out the checks from Lu's Appendix A. Write
$\beta=z/3$ and let $H_b(u)$ be the positive root in $w$ of

$$
w(w-\beta\eta_b u)=\beta^2\eta_b B_b.
$$

Check the positive witnesses $s,v,p,q$ in the code by the four tests

$$
s^{251}<H_{252}(251/22),\qquad v^{640}<H_{641}(640/D),
$$

$$
p^{137}q^6<H_{144}(137x+6y),\qquad
p^9q^{718}/U^3<H_{182}(3R+178y).
$$

Here $D=12+44s$, $M=48+2Dv$, $x=(4+4z)/M$, $y=1/16$,
$U=\beta\eta_{183}(3x+180y)$ and $R=\beta B_{183}/U$.
A positive candidate lies below the root precisely when its quadratic
is negative. The prices are $X=Mp$ and $Y=128q$.

For the main matrix the dynamic program rounds every transition
weight down, after dividing by $2.2296$ to the power of its physical
dimension and multiplying by $S=10^{16}$. The two tilted calculations
round up. All remaining operations use nonnegative integer sums and
products. The common scale of the resulting matrices relative to the
unscaled ones is $S^{32}/2.2296^{1144}$. The state keeps start and
current ports, colors, the zero-source count and adjusted score.
Seeing 236 makes both counts unnecessary.

For the downward matrix with entries $a,b,c,d$ in row order take the floor $J$ of its
Perron root by integer square root. For each upper matrix with entries
$e,f,g,h$ check $J>\max(e,h)$ and $(J-e)(J-h)>fg$.
Finally compare $J/S^{32}$ with $(z_{\rm next}/2.2296)^{1144}$
by integer powers. The following are the resulting strict bounds.

| Seed | Next lower bound | $\lfloor 10^{18}J/S^{32}\rfloor$ |
|---:|---:|---:|
| 2 | 2.2292 | 864158403023429707 |
| 2.2292 | 2.229656 | 1029264426729058600 |
| 2.229656 | 2.22965686 | 1029605591300586120 |
| 2.22965686 | 2.22965686416 | 1029606234772721902 |

### Independent walk count

Cut the cycle at times 0 and 16. Between these rows lie two paths
of 15 transitions each. For fixed endpoints and number of switches,
the alternating runs of ports are determined. Distribute self-loops
among runs of the same port by weak compositions. Within each of the
four transition types, choose the exceptional row counts by binomial
coefficients. Apply the two tests to these counts after restoring the
two cut rows. This gives four homogeneous polynomials of degree 159
in $X$ and $64+Y$, including the scalar multiplicities.

The second checker compares all 640 coefficients with the dynamic
program by setting the two formal weights to $2^{192}$ and 1 with no
scaling. Each coefficient is at most $27^{32}2^{31}<2^{192}$, so
the digits cannot carry. It evaluates the polynomials separately by
rounding the two weights outward on a grid of mesh $10^{-25}$.
It shares the rows and price inputs with the first checker.

## Reproduction and limits

From this directory with Python 3.12 and the standard library, run

```text
python -B certify.py
python -B runs.py
```

From the repository root run

```text
python -I -X utf8 -B tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10109/artifacts/flash631-walk32/Sync.lean
```

The Lean proof covers synchronization. The interpretation as a cap
construction, the application of Lu's filling theorem and the
asymptotic argument above are written mathematics. Neither Python
checker proves that external filling theorem. The comparison in
[constant 4a](https://teorth.github.io/optimizationproblems/constants/4a.html)
also gives the historical context. The finite cap used in Lu's
alphabets comes from [Romera-Paredes et al.](https://doi.org/10.1038/s41586-023-06924-6).
