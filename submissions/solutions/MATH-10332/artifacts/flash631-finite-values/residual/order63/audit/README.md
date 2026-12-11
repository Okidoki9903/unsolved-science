# Independent audit of the order-63 finite exclusion

The independent replay confirms **$M(63)=25$**. It exhausted every retained case for cap 24, and direct counting verified a word attaining 25. This audit reconstructs the two rational inequalities and triangular bounds independently. The compiled replay uses its own triangular row evaluation, reflected-pair parity equations and free-variable traversal. [Rational audit](audit_duals.py) · [Compiled replay](Replay.cs) · [Replay receipt](receipt.json)

## Finite inequality and budget

For a balanced word of length $L=126$, let $D_+(d)$ count pairs with a zero at $i$ and a one at $i+d$, and let $D_-(d)$ count the opposite direction. Set $s_i=2a_i-1$, $M=\sum_i (2i+1-L)a_i$ and $h=M/63^2$. Reflection replaces $h$ by $-h$ and swaps the directed overlaps, so at any feasible cap it is sufficient to consider $0\le h\le1$. The upper bound $|M|\le63^2$ follows by putting the 63 ones at the largest position weights.

Each directed term is reconstructed as a sum of products of the form $(1-s_i)(1+s_{i+d})=4a_{i+d}(1-a_i)$, or with the signs switched. For each certificate, let $B$ be the sum of the diagonal coefficients on the constant and spin variables, counting the coefficient of every mirror pair twice. On actual balanced words, the quadratic residual is

$$
P=4\sum_d(w_d^+D_+(d)+w_d^-D_-(d))-B-\Psi(h).
$$

Here $\Psi(h)=\lambda_0(h-l)(u-h)+\lambda_1(h-l)+\lambda_2(u-h)$ and its three multipliers are nonnegative on the supplied interval $[l,u]$. The audit forms the homogenized integer Gram directly from each directed pair. It uses $h=\sum i s_i/63^2$ on the balanced subspace and verifies that the mirror-average and mirror-difference blocks are exactly orthogonal in the resulting form. The characteristic polynomial $\det(tI+K)$ of each symmetric integer block has all coefficients strictly positive. Since a symmetric matrix has real eigenvalues, this shows that every eigenvalue of $K$ is positive. The arithmetic uses one FLINT thread and no floating-point inequalities.

Write $U_d=\min(24,L-d)$ and $\Delta=4\sum_d(w_d^++w_d^-)U_d-B$. If a word has cap 24, then

$$
4\sum_d\bigl[w_d^+(U_d-D_+(d))+w_d^-(U_d-D_-(d))\bigr]+P+\Psi(h)=\Delta.
$$

The high-moment certificate gives $\Delta=-263755691<0$, which excludes that interval. The low-moment interval gives $\Delta=798321113>0$ and restricts the integer moment to $0\le M\le39$. Its residual blocks in integer matrix units are $G_e,G_o$, and $S$ is the common Gram scaling factor. The audit independently checks

$$
(2^{33})^2G_z-S\Delta\,T_z^\top T_z\succ0\qquad (z=e,o)
$$

for the stored lower triangular integer factors $T_e,T_o$. Thus $P/\Delta$ dominates the sum of their squared row values divided by $(2^{33})^2$. The factor test does not depend on the floating-point method that proposed the factors.

For each distance, define $q_d=\sum_{i<d}(a_i-a_{L-1-i})$. Subtraction gives $q_d=D_-(d)-D_+(d)=q_{L-d}$. With $t_d=U_d-\max(D_+(d),D_-(d))$, the two deficits are $\max(q_d,0)+t_d$ and $\max(-q_d,0)+t_d$. Their nonnegative counts are charged once in three groups. Positive heights use the positive-lag weights, negative heights the negative-lag weights, and the common deficit $t_d$ uses the sum of the two directional weights. The prefix-height table groups the equal heights at $d$ and $L-d$ and counts $d=63$ once.

Rescaling the whole budget to $Q=2^{24}$ gives the exact lag coefficient $4Qw/\Delta$. Flooring it only lowers the cost. The factor charge is also rounded downward. For an integer row value $r$, it is $\left\lfloor r^2/2^{42}\right\rfloor$, because $2^{24}2^{42}=(2^{33})^2$. The audit checks every rederived integer price. It separately bounds all partial dot products by a row's absolute coefficient sum. Using the largest such sum, it bounds the cost of all possible charges by 778,536,346,077, within signed 64-bit arithmetic. The square is taken with a wider integer type.

## Exhaustiveness of the pruning

The two mirror coordinates at slot $i$ are $e_i=a_i+a_{L-1-i}-1$ and $y_i=a_i-a_{L-1-i}$. The even basis has the first 62 values $e_i$, with the last implied by $\sum e_i=0$. The odd basis has a leading constant 1 followed by all 63 values $y_i$. The possible slot states are $(y_i,e_i)=(\pm1,0)$ or $(0,\pm1)$, and $q_{i+1}=q_i+y_i$. The signed moment computed in the replay is $\sum_i(2i+1-L)y_i$. This is minus the weighted sum of heights used in the original C# search.

The replay tries all $y_i$ and assigns $e_i$ in the first 16 slots. The lower triangular factors mean that each next row depends only on coordinates already assigned. All charges are nonnegative. Omitting the unassigned even rows weakens the necessary inequality, so an excess in the partial cost excludes the full branch. The replay's lookup tables encode blocks of up to five ternary digits and evaluate an integer dot product from the block codes. The original program updates a vector of future row sums instead.

Reverse-complement, $a'_i=1-a_{L-1-i}$, preserves both directed counts and the signed moment. It keeps $y$ fixed and changes $e$ to $-e$, preserving every individual squared row charge. If the first 16 slots include an equal pair, one can fix the first such pair to `00`. The original enumeration instead fixes it to `11`. When all first 16 pairs are unequal, neither enumeration makes this choice. The other moment sign is covered separately by reflection before applying the asymmetric weights.

At the end of a path, reject moments outside $[0,39]$, impossible balance parity, and impossible remaining counts of `11` pairs. If $m$ slots are unequal and $f$ `11` slots were fixed in the prefix, exactly $(63-m)/2-f$ of the still free equal slots must be `11`. Free equal slots supply one bit each. Whenever the integer price of a single $t_d$ exceeds the remaining budget, $t_d=0$ is necessary. This gives a parity row for $D_+(d)=U_d-\max(q_d,0)$.

To form the row independently, pair the directed term at $(i,i+d)$ with its reflected term. Two equal mirror slots give a linear contribution of their two bits over $\mathrm{GF}(2)$. If one slot is an unequal fixed pair, the coefficients for the other slot cancel. A self-reflected term for an equal slot is $x(1+x)=0$. Assigning zero to the free slots gives the affine constant. One can also derive the original closed mask by expanding the linear term and the products separately. The linear incidence is exactly the first $\min(d,L-d)$ slots. A neighboring unequal slot contributes one coefficient for each incidence at $i\pm d$. The self-reflected product contributes one additional bit when $2i+d=L-1$. These are the three parts of the original mask.

The replay eliminates the largest available pivot first and recursively visits assignments to every surviving independent bit. It tests exact balance and both directed caps at every distance. Parity rows replace some exact equalities with congruences, and the unassigned even charges are omitted. This leaves a superset of cap-24 words. Exhausting that superset without a cap candidate is sufficient for exclusion.

## Reproduction

Install this `audit` directory under `order63`, beside the shared `coefficients.json`, `row-0.json` and `upper.json`. The local research layout with `../verified/sphere.json` is also supported. The receipt key `sphere.json` names the byte-identical data in either layout. The rational audit uses Python with `python-flint` 0.9.0. The enumeration uses PowerShell 7 and the bundled C# compiler with checked arithmetic. From the `audit` directory run the following.

```powershell
python -B .\audit_duals.py --controls
python -B .\audit_parity.py
pwsh -NoProfile -File .\run.ps1 -Controls
pwsh -NoProfile -File .\run.ps1 -NodeLimit 1000000000
```

The rational controls evaluate literal directed products on 84 balanced words across the two intervals. They include integer moments 39 and 41 on both sides of the low-interval cutoff. Six corrupted tables or factors are rejected. The two parity row constructions agree on 253,550 literal lag parities, including exhaustive slot patterns through order five and selected larger cases. The 108 C# controls compare complete survivor sets against literal enumeration through order nine, counting both directed signs. The bounded 100,000-node production input test stopped at its limit with `UNKNOWN`. [Rational audit log](dual-audit.json) · [Parity controls](parity-audit.json) · [Literal replay controls](control-audit.json) · [Bounded production check](pilot-audit.json)

| Full run checkpoint | Original | Independent |
| --- | ---: | ---: |
| Visited nodes | 97,678,739 | 97,678,739 |
| Profiles after moment and parity | 14,558,476 | 14,558,476 |
| Consistent affine systems | 243,804 | 243,804 |
| Affine assignments | 17,024,646 | 17,024,646 |
| Balanced candidates | 352,399 | 352,399 |
| Cap-24 candidates | 0 | 0 |

The independent search was exhaustive with a one-billion-node limit, which it did not reach. The compiled run used one search thread and took 129.132 wall seconds and 126.313 CPU seconds. The saved run also reports the numbers excluded by the individual stages. [Full independent replay](enumeration-audit.json)
