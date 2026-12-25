# Why the minimum at 42 is 17

Split the integers from 0 through 83 into two sets of 42. Write $x_i=1$ for the first set and $x_i=0$ for the second. Let $D_d$ count the ordered pairs with first element minus second element equal to $d$. Shifting both sets up by one gives the usual version on the integers from 1 through 84.

The following word has largest count 17. Its first character is $x_0$. The upper bound can be checked by counting the $42^2$ differences directly.

```text
111111111100110101001110000100100100000100000000001100010001011010100100111111111111
```

For the lower bound, suppose every signed count is at most 16. Two rational matrix certificates and a finite enumeration exclude this possibility. All matrices and words in this argument concern the 84 original positions.

## The two matrix certificates

Let $s_i=2x_i-1$, so each sign is $1$ or $-1$ and their sum is zero. Introduce a first coordinate $y_0=1$ and put $y_{i+1}=s_i$. Use the moment

$$h=42^{-2}\sum_{i=0}^{83}(i-41.5)s_i.$$

Its absolute value is at most one. The maximum occurs by placing the 42 positive signs at the largest positions. Reflect the word if needed to make $h\ge0$. Reflection exchanges positive and negative shifts and preserves the assumed cap.

For $1\le d<84$, expanding the two endpoint labels of each pair gives

$$4D_{\pm d}=84-d-\sum_{i=0}^{83-d}s_i s_{i+d}
\ \pm\sum_{i=0}^{d-1}(s_{83-i}-s_i).$$

Each row of [coefficients.json](coefficients.json) supplies integers $w_j\ge0$ for every signed shift, diagonal coefficients $a_i$, and three nonnegative multipliers. The weights appear in the order $+1,-1,+2,-2,\ldots$. Each diagonal coefficient associated with a sign is shared with its reflection. On a given interval $l\le h\le u$, the checker forms the quadratic expression

$$4\sum_j w_jD_j-\sum_i a_i y_i^2
 -\lambda_1(h-l)(u-h)-\lambda_2(h-l)-\lambda_3(u-h).$$

Constants are homogenized with $y_0$, the extra coordinate equal to one. For example, $h-l$ in the linear term becomes $y_0(h-ly_0)$. The checker multiplies by a positive common denominator before testing the matrix.

To see why the matrix test is sufficient, split a balanced sign vector into its parts symmetric and antisymmetric under reflection of the 84 positions. The symmetric part has dimension 41 because it sums to zero. The antisymmetric part has dimension 42. The extra coordinate gives one more dimension. The checker constructs bases of sizes 41 and 43, checks that the mixed block is zero, and checks strict positivity of all leading principal minors in each block by integer elimination. Thus the displayed expression is nonnegative. Each subtracted moment term is nonnegative on its interval. Since every $y_i^2=1$, the certified lower bound for the weighted average of the $D_j$ is $\sum_i a_i/(4\sum_j w_j)$.

| Moment interval | Certified lower bound for the weighted average | Consequence |
|---|---:|---|
| $0\le h\le 1/100$ | $213162204201/13333333336$ | The small deficit from 16 restricts the individual shift counts. |
| $1/100\le h\le1$ | $320117275635/20000000002$ | Some count is greater than 16. |

## How the low-moment enumeration covers every word

Write $c_d=\min(16,84-d)$ for the individual cap at distance $d$. In the first interval the matrix certificate bounds the sum of all weighted deficits $w_j(c_{|j|}-D_j)$. Its allowed total is $S=\sum_jw_jc_{|j|}-\sum_i a_i/4$. This number is positive. Generate integer costs by multiplying weights by $1024/S$ and rounding each resulting cost down. A feasible word must spend at most 1024. Rounding down preserves every feasible word.

For $0\le d\le42$ let $p_d$ be the number of ones in the first $d$ positions minus the number in the last $d$. Then $p_0=0$, each increment is $-1,0,$ or $1$, and $D_{-d}-D_d=p_d$. For $42<d<84$ the same difference equals $p_{84-d}$. A positive $p_d$ consumes at least $p_d$ units of the positive-shift deficit at each distinct distance in $\{d,84-d\}$. A negative value consumes at least $-p_d$ units on the negative side. At $d=42$ the distance is counted once. These unavoidable costs allow whole branches of prefix paths to be discarded. The final signed sum $p_{42}+2\sum_{d=1}^{41}p_d$ is $-42^2h$, so its absolute value must be at most 17.

A step of $+1$ or $-1$ fixes both bits of a reflected pair. A zero step leaves one binary variable giving their common value. For each retained path, subtract its unavoidable cost from the budget. At distance $d$, write $p=p_{\min(d,84-d)}$. The largest counts consistent with the imbalance are $c_d-\max(p,0)$ for the positive shift and $c_d-\max(-p,0)$ for the negative shift. Decreasing one count below that pair of values must decrease both. If one additional unit of both deficits already costs more than the remaining budget, those two counts are forced to be exact.

Modulo two, the positive count at a forced distance is an affine function of the still-free pair variables. Indeed, the contribution involving two different free variables from a position pair also occurs from its reflection, so the quadratic term cancels. A square of one binary variable equals that variable. The parity equations for the forced counts, together with the necessary parity of the number of occupied free pairs, are therefore linear equations over the two-element field. Eliminating them gives a list of assignments containing every possible witness. Each assignment is checked for exact balance, all required equalities and the original cap on every signed shift.

The enumeration retained 250,888 prefix paths after the budget, moment and parity tests. Of those, 44,064 had consistent linear equations. The resulting 1,062,252 assignments included 261,198 balanced words. None passed the forced counts and the cap on all signed shifts. The upper-bound word and this exclusion give $M(42)=17$.

## Verification and scope

[verify_dual.py](verify_dual.py) checks the integer matrices and rebuilds [paths.json](paths.json). It uses only the Python standard library. The numerical optimizer used to find the coefficients is unnecessary for replay. The original [Erdős problem](https://www.erdosproblems.com/36) asks for the limiting constant. This computation determines one finite value.

Run the two commands below from this directory. The first verifies the explicit partition, the two matrices and the integer costs. The second exhausts the low-moment cases. Both require standard Python 3.10 or later.

```sh
python -B verify_dual.py
python -B check_paths.py
```

For a faster compiled replay, run `pwsh -File check_paths.ps1` with PowerShell 7 on .NET 7 or later. The Python and C# implementations use different ways to form the parity equations and choose elimination pivots. The optional `python -B test_paths.py` runs both against the complete word sets in 20 small control cases, including cases with surviving words. A further optional check, `python -B verify_gram.py`, uses python-flint to reconstruct a single balanced 84-dimensional quadratic form directly from ordered pairs and tests its characteristic polynomial. It produced the same rational bounds.

White's lower bound and earlier finite entries provided the starting comparison. The signed count identity appeared in earlier catalog work. Our investigation also used the continuum certificates of Sonny and J. P. Samar to discover restrictions on the low-moment words. The two finite certificates supplied here were computed directly on the 84 positions and can be verified from the supplied files. [White](https://arxiv.org/abs/2201.05704) · [Earlier signed-count identity](https://github.com/Okidoki9903/unsolved-science/pull/1431) · [Sonny's random-offset construction](https://doi.org/10.5281/zenodo.24592093) · [Samar's certificate](https://github.com/jsamar/erdos-min-overlap-record/tree/3930d3ab82189a9cb525a9bc300035c54a43a069/c1b_lower_n500_v3)
