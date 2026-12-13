# Reflection asymmetry on the 12-cell grid

Every minimizing 12-cell fractional profile is **reflection-asymmetric**. A verified unrestricted profile has peak about `0.3822141399103483`. The peak of every reflection-symmetric profile is at least `0.38225883`, which exceeds that witness by more than `0.00004469`. The proof uses a finite cover of the symmetric domain with 31 rational matrix certificates. [Combined verifier](verify.py) · [Verification output](verification.json) · [Tight cover](symmetric-tight.json)

The table records the initial rational bounds. The unrestricted bound provided the localization later used in the exact global proof. The reflection-symmetric bracket has width less than $4.2\times10^{-9}$. [Exact unrestricted optimum](../twelve-exterior/README.md)

| Scope | Global lower | Feasible upper |
| --- | ---: | ---: |
| Unrestricted | $191027403412238367522233/500000000679500000000000$ | $22932848394620897549335258937/60000000000000000000000000000$ |
| Reflection-symmetric | $38225883/100000000$ | $477823542713569462404315299/1250000000000000000000000000$ |

Haugland's live table lists 11 steps followed by 15. Its 12-step URL returned HTTP 404. The 11-step page gives an upper value about `0.3820935982` on eleven equal cells. That comparison uses a different grid. [Haugland's table](https://www.neutreeko.net/mop/index.htm) · [Eleven-step profile](https://www.neutreeko.net/mop/011.htm)

## Feasible upper profiles

Use 12 equal cells of length $1/6$ on $[0,2]$. Let $a_i\in[0,1]$ and $\sum a_i=6$. At each signed lag $d=-11,\ldots,11$, the overlap is $\frac16\sum_{j-i=d}a_i(1-a_j)$. The continuous overlaps interpolate these grid values, so the largest grid value is the peak of the step function.

The two searches used 100 seeded local starts each. They independently optimized the full array and the six reflected heights. The saved rational heights have denominator $10^{14}$ and exact mass 6. The replay counts all signed pairs, including the zero lag. In the unrestricted witness the two rim heights vanish and the largest reflection differences occur at the two innermost pairs. Near equality occurs at both signs of lags 1 through 4 and on one sign of lag 5. The exact rounded witness's largest lags are $-2$ and $2$. [Search](fit.py) · [Rational profiles](fits.jsonl)

## Exact symmetric lower proof

For a symmetric profile let $e_i=2a_i-1$ for $0\le i<6$. Then $e_i\in[-1,1]$ and $\sum e_i=0$. Complementation preserves the peak, so it suffices to cover $e_0\in[0,1]$. Let $E=(e_0,\ldots,e_5,e_5,\ldots,e_0)$, and let $C_d(E)=\sum_{i=0}^{11-d} E_iE_{i+d}$. Both directed overlaps at distance $d$ are $(12-d-C_d(E))/24$. This also gives the expression at zero.

On a box $l_i\le e_i\le u_i$, use the six coordinates $(t,e_0,\ldots,e_4)$, with $e_5=-\sum_{i<5}e_i$ and actual profiles on the slice $t=1$. The twelve forms $e_i-l_it,u_it-e_i$ and the constant form $t$ are nonnegative on that slice. Every product of two distinct forms is therefore nonnegative. Normalize nonnegative lag weights $w_d$ to sum to one, and let the product weights be $r_{ab}\ge0$. Each saved certificate verifies that the matrix of

$$
\sum_d w_d\bigl[(12-d)t^2-C_d(E)\bigr]
-24 L t^2 -\sum_{a<b}r_{ab}G_aG_b
-\epsilon\sum_{i=0}^5(t^2-e_i^2)
$$

is positive definite, where $\epsilon\ge0$. Setting $t=1$ proves peak at least $L$. The last term is a legitimate box multiplier and supplies a small cushion when converting the numerical proposals to rational coefficients. Each exact replay performs rational Schur elimination, checking strictly positive pivots. It also checks the full binary cover, with each split location strictly inside the parent interval and children meeting at the split. Overlapping boundaries are included.

The shorter cover has 11 leaves and certifies `0.38221415`. The tight cover has 31 leaves and certifies `0.38225883`. Both covers are complete. The tighter certificate needed 61 proposals. Its lower bound exceeds the unrestricted witness, so compactness of the unrestricted domain and continuity of its finite maximum give the claimed symmetry separation. [Certificate generator and checker](symmetric_proof.py) · [Short cover](symmetric-certificate.json) · [Tight cover](symmetric-tight.json)

The root-box numerical relaxation gave about `0.38205481`. The box splits add tighter products that are valid on each child. This lets the proof establish the lower bound without reconstructing a profile from the two nearly null directions of the original even matrix.

## Localization for the unrestricted problem

Write $e_i=a_i+a_{11-i}-1$ and $y_i=a_i-a_{11-i}$, so $|e_i|+|y_i|\le1$. Let $E$ be the reflected extension of $e$ and $Y$ the sign-reversed reflected extension of $y$. The mixed terms vanish in their autocorrelation because reflection reverses the sign of $Y$. Write $P_h=\sum_{i<h}y_i$. The worse signed overlap at distance $d$, multiplied by 24, is $12-d-C_d(E)-C_d(Y)+2|P_{\min(d,12-d)}|$.

To certify the original unrestricted dual exactly, convert the lag and box weights to rationals. For each lag-height coefficient $c_h=2\sum_{\min(d,12-d)=h}w_d$, require $\|B_h\|_1\le c_h$. Then $c_h|P_h|-P_h(B_hy)\ge(c_h-\|B_h\|_1)|P_h|$. The two reconstructed rational positive definite matrices $G,H$ bound the remaining even and odd quadratics. With $t_i\ge0$ the diagonal penalties and $U$ the feasible unrestricted upper, every profile of peak at most $U$ satisfies

$$
e^\top G e+y^\top H y+\sum_i t_i(1-e_i^2-y_i^2)
+\sum_h(c_h-\|B_h\|_1)|P_h|\le 24(U-L_0),
$$

where $L_0$ is the exact unrestricted lower in the table and the even form uses the first five independent coordinates. The checker uses the residual row-price margins and the matrix inverse bounds $P_h^2\le(y^\top Hy) v_h^\top H^{-1}v_h$, where $v_h$ is the length-$h$ prefix indicator. The first penalty gives a lower bound on $e_0^2+y_0^2$. Combining this with the first prefix bound gives $|e_0|\ge.985$. The diamond bound $|y_0|\le1-|e_0|$ then strengthens it to $|e_0|\ge.986$ by the increase of $r^2+(1-r)^2$ on $[.985,1]$. Thus $|y_0|\le.014$. The next four prefix magnitudes are at most `.024554`, `.035556`, `.051003` and `.167896`, respectively, rounded outward. The global cover uses these box restrictions and the coupled forms $1\pm(e_i\pm y_i)$. [Rational dual and verifier](weighted-certificate.json) · [Localization](weighted-localization.json) · [Reconstruction code](weighted_branch.py) · [Global cover](../twelve-exterior/README.md)

The symmetric lower also bounds how small the odd component can be. The reflected average of any unrestricted array is a feasible symmetric array. Its peak is at most the original peak plus $2\sum_i y_i^2/24$, using $|C_d(Y)|\le2\sum_i y_i^2$ at every distance. Therefore any profile at or below the unrestricted upper satisfies $\sum_i y_i^2\ge 12(0.38225883-U)>0.000536$.

## Replay

Run `python -B verify.py` in this directory. Verification uses only the Python standard library. Regenerating numerical leads uses NumPy, SciPy and CVXOPT with one thread. The combined checker completed 888 literal signed-lag comparisons and 5,772 product evaluations. It rejected a raised bound, an invalid split, and a changed mass, and identified a missing half of the cover as incomplete. [Replay output](verification.json) · [File hashes](receipt.json)
