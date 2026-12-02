# Two unrestricted fans at prescribed joints

Choose any two original joints of a pure triangular snake and attach any number of triangles at each. Every resulting graph has the required Rosa labeling at every feasible final order. The proof for two end joints, used below as a boundary case, permits both loads to grow independently. [Order $4m$](ARBITRARY-ZERO.md) · [Order $4m+1$](ARBITRARY-ONE.md) · [Order $4m+2$](ARBITRARY-TWO.md) · [Order $4s-1$](ARBITRARY-THREE.md)

An end fan means the triangles added at one of the two end cut vertices of a pure snake. Let $n$ be the final number of triangles. The two end runs have lengths $a,b$, where each length is one plus the number of added triangles at that end. Set $k=n-1-a-b$. The word of endpoint moves consists of $a$ L's, $k$ alternating letters starting with R, and $b$ copies of the opposite letter from the last one preceding that run. In particular the terminal letters agree exactly when $k$ is odd. The $k$ intermediate cut vertices are undecorated. Reflection permits $2\le a\le b$. A load of zero returns to the existing single-fan theorem. [Move words and counting](../density/README.md) · [Single-fan theorem](../alternating/SINGLE-JOINT-THREE.md)

Every such two-end fan cactus is graceful at orders congruent to 0 or 1 modulo 4 and almost graceful at orders congruent to 2 or 3. The two loads may be unequal and have no fixed bound.

[Order 4m](ZERO-ROTATION.md) · [Order 4s−1](THREE-ROTATION.md)

## All orders $4m+1$

Use the reversed Bang pairing and normalize the large move at zero-based index $c=2m$ to L. Try both directions and both forms of its unit row $i=m$. In the original form, use the skipped unit label on the outgoing move. In the turned form, shorten the interval by one and use the label skipped on the incoming move. All three edge differences are preserved. For a chosen orientation let $P_i$ count L in the first $i$ letters. The bonus $\gamma\in\{0,1\}$ after the unit row is the L indicator at move $m$ or $m-1$ in the two forms.

Write $u=L_{\mathrm F}$ for the last early left endpoint. Every normal early low candidate is strictly above $u$; the last regular gap is three and the next two width drops are one. Select the low candidate precisely when at most $u+2m-2$. It then lies above every early left endpoint and below the new late rail, which starts at $u+2m$. The F tip is $u+2m-1$. Choose the H high tip $u+6m+2-\theta$, where $\theta$ is the L indicator on the H-to-F move. Every late row uses its low candidate. Those candidates strictly decrease from $u+6m$ to two above the final left endpoint. Hence F and H fit, and the late tips are distinct. In the early stream the low candidates decrease strictly, and the high candidates increase strictly, including across the unit interval where the neighboring gap difference is four and the width difference is three. All early highs are at least $8m+4$, which is strictly above every fixed nonunit tip since $u\le2m+1$. The skipped unit tip is either below $u$ or above every early high candidate that is below the final right rail.

The only remaining requirement is that every chosen early high be strictly below the final right endpoint. At ordinary early row $i$, let
$$
L_i=P_i+\gamma[i>m],\quad
g_i=4m-1-2i,\quad
W_i=12m+3-i-[i>m].
$$
A violation satisfies $L_i+g_i>u+2m-2$ and $L_i+W_i-g_i\ge P_{n-1}+\gamma+8m+2$. For the word above the prefix count is $i$ up to $a$, then $a+\lfloor(i-a)/2\rfloor$ up to $a+k$, then $a+\lfloor k/2\rfloor+[k\text{ odd}](i-a-k)$. Reversal gives the total count minus the appropriate suffix-prefix count, and complement replaces a count by its length minus itself.

For each parity of $a,b$, ask whether all four layouts have a violating row at some $m\ge2$, $2\le a\le b$, $a+b\le4m$. The four quantifier-free integer queries are UNSAT. The unturned versions can both fail, for instance at $m=3,\ a=b=3$. The only nontrivial case at $m=1$ has a literal witness. [Reversed Bang table](../pure/ONE.md) · [Integer conditions](ordinary_symbolic.py) · [Small witnesses](small.json)

## All orders $4m+2$

When the end loads are on joints of the same parity, the earlier alternating-joint theorem applies. For the opposite parity case the lengths $a,b$ have different parity. Use the original Hilton and O'Keefe tables, with each of the two directions and two placements of the unit row. Normalize the large move to R. Its zero-based index is $2m$ in Hilton or $2m+1$ in O'Keefe. Write $e$ for the left endpoint just before it, $U$ for the final left endpoint and $H$ for the right endpoint just after it. Thus $H=e+8m+5$ for Hilton and $H=e+8m+3$ for O'Keefe.

The monotone streams in the two original proofs give a common sufficient rule. Use the left private $e+4m+1$ just before the large move and all late right candidates. Use a normal early low when it is above $U$ and avoids the fixed tips. Otherwise require its high to exceed $H$ and avoid those same tips. The early highs increase to strictly below the early right rail. The ordinary early lows are below the pre-macro private and every late right private. The unit marks the skipped endpoint on the selected two-unit move. In Hilton reserve $2m+3$ at A if above $U$, or $10m+4$ if strictly between the two right rails. In O'Keefe reserve $L_{\mathrm E}+2m+1$ at E when the E-to-F move goes left, requiring it above $U$. Otherwise use $H+1$. At A use $4m+2$ if above $U$ and distinct from the two fixed tips, or $8m+5$ strictly between the right rails and distinct from E's tip. This is a sufficient test based on the existing width and gap formulas. [Hilton construction](../density/HILTON-WORDS.md) · [O'Keefe construction](../density/OKEEFE-TWO.md) · [Same-parity theorem](../alternating/ALTERNATING-HOOKED.md)

For each mixed parity of $a,b$, require that all eight recipes fail, either on a fixed tip or an indexed regular row. Both exact queries are UNSAT for $m\ge6$. The finite check covers every earlier order. [Integer conditions](hooked_two_symbolic.py)

## Reproduction

Run `python -I -B verify_all.py` with Z3 to replay the integer proofs and literal checks. Pass `--json` to print a new copy of the [verification record](verified.json). The reference replay used Python 3.12.14 and `z3-solver==4.13.3.0`. Each unbounded check asks whether every candidate construction fails within its stated integer domain. The two additional [common-parity replays](same-parity-three/SAME-PARITY.md) cover all loads on joints of a single parity at $4s-1$. Run `python -I -B -O same-parity-three/finite.py` and `python -I -B -O same-parity-three/single_parity.py` from this directory. For the direct order-one and order-two residue checks alone, run `python -I -B first_two_proofs.py`, then `python -I -B -O small_check.py` for the standard-library small-order checks. The literal scorer reconstructs every edge difference and slot, the hook when required, and the cut-path runs. The finite replay checks all 2,135 nontrivial end-load pairs up to reversal through $n=32$. [Finite checker](small_check.py)
