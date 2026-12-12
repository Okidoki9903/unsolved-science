# At most 279 points in a seven-dimensional ternary cap

A cap in $\mathbb F_3^d$ contains no three distinct points summing to zero. Write $r(d)$ for the largest possible size.

**Claim.** The following upper bounds follow from the section results cited below and the two finite checks supplied here.

| Dimension | [Hashimoto, Table 1](https://doi.org/10.5281/zenodo.24850387) | This argument |
| --- | ---: | ---: |
| 7 | 286 | 279 |
| 8 | 759 | 743 |
| 9 | 2041 | 2003 |
| 10 | 5548 | 5454 |

The starting point is Hashimoto's use of quadratic, cubic and mixed counts on affine planes. We choose a direction with the largest ratio of two moments and use it in every plane we test. This leaves just 29 possibilities for the three layer sizes. A separate geometric argument restricts the planes of large layers. It extends the [transverse completion method of ExactMargin](https://isitsolved.com/journal/2611.00053/a-transverse-section-test-for-extending-109-point-caps) to the specific 108-point configurations needed here.

These are finite upper bounds. The exact maxima in the table remain open. In particular this argument does not construct more than 512 points in dimension eight. The asymptotic lower bound in [PR 4927](https://github.com/Okidoki9903/unsolved-science/pull/4927) concerns a different question.

## 1. Direction counts

A direction is a nonzero linear functional modulo sign. Its three level sets cut a cap of size $m$ into layers of sizes $t=(x,y,z)$. Define

$$
Q(t)=3(x^2+y^2+z^2)-m^2,\qquad C(t)=(3x-m)(3y-m)(3z-m).
$$

Let $p=3^d$. Over the $(p-1)/2$ directions,

$$
\sum Q=m(p-m),\qquad \sum C=m(p-m^2).
$$

Indeed $x^2+y^2+z^2$ counts ordered pairs with equal images. Also $C=3(x^3+y^3+z^3+6xyz)-m^3$, where the expression in parentheses counts ordered triples with image sum zero. For the original vectors only the $m$ diagonal pairs or triples qualify. A nonzero difference or sum is killed by $(p/3-1)/2$ directions. These counts give both identities.

Suppose there is a cap of size at least 280 in dimension seven and take exactly $m=280$ points. Since $Q$ is the sum of squares of the three pairwise differences, it is positive here. Choose a direction maximizing $-C/Q$ and call it the anchor. Write its sizes as $a\ge b\ge c$. Its ratio is at least the $Q$-weighted average, so

$$
-(2187-m)C(a,b,c)\ \ge\ (m^2-2187)Q(a,b,c).
$$

Using $a\le112$ from [Potechin](https://doi.org/10.1007/s10623-007-9132-z), enumeration gives the 29 triples checked in [grids.py](grids.py). Every other direction has ratio at most the anchor's.

## 2. Restrictions on six-dimensional sections

All numbered results in this section refer to [Thackeray](https://arxiv.org/pdf/2206.09804). We rely on the classification results and computations in that paper. We did not rerun its underlying classifications.

Each five-dimensional section has size at most 45. For a six-dimensional cap contained in a 112-cap, every sorted triple $x\le y\le z$ of layer sizes satisfies

$$
\mathrm{H}:\quad x\le22\quad\text{or}\quad (y\le36,\ z\le40).
$$

This follows by deletion from the two patterns in Lemma 3.1(a). At sizes 110 and 112 this test always applies by Theorem 3.9 and Lemma 3.1. At 111, if $x\ge24$, delete from the smallest layer and apply the 110 test. If $x=23$, deleting from the largest leaves minimum 23 and maximum at least 43, impossible at 110. Thus H also holds at 111.

For sizes 107 through 109 we use a choice **once for the whole section**. Either it is contained in a 112-cap, so all its directions obey H, or all its directions obey

$$
\mathrm{N}:\quad y+z\le87,\quad (y,z)\ne(42,45).
$$

To see this, if $y+z\ge88$ then $x\ge17$. By Proposition 3.5(b) the two large layers complete to reflected 45-caps. In case (ii) of the proof, the 22 missing midpoints form a cap completing both layers to a 112-cap, and every other midpoint has at least three representations. For any given midpoint the pairs representing it are disjoint, so deleting at most two points opens no new midpoint. If $(y,z)=(42,45)$, then $x\ge20$. Theorem 2.1 and Propositions 3.7 and 3.8 again give a 112-completion.

For sizes 108 and 109 we strengthen N to

$$
\mathrm{S}:\quad y+z\le85\quad\text{or}\quad (y,z)=(41,45).
$$

It remains to handle the three pairs $(43,44),(43,43),(42,44)$. We give the details because the 108-point case needs a different argument at equality and lower thresholds in the finite test.

### Excluding a 20-point four-flat

Let $s=108$ or $109$. Through any four-flat with 20 points the four containing five-flats would together count $s+60$ points, counting multiplicity. Each has at most 42 points by Theorem 2.1 and Lemma 2.2. This immediately excludes 109. At 108 all four must have 42 points and type $\Delta686$, with sizes $(20,16,6)$ in the indicated direction by Table 1. In the quotient affine plane the central cell of size 20 and the four cells of size 16 would form a five-point cap. Any three of them on a line would give at least 48 points in a five-flat. But a ternary affine plane has cap size four. Thus a 20-point four-flat is impossible in both cases. Every 42-point section therefore completes individually to 45, as does every larger section.

### Forcing a transverse completion

Call the two large layers left and right. Their sizes are $45-L,45-R$ with $(L,R)$ equal to $(1,2),(2,2)$ or $(1,3)$. Write $D=L+R$. The third layer needs $K=s-90+D$ points. Complete left and right separately to 45 points. The union of these two completions with the third layer empty is a cap, so Lemma 3.2 gives a shared direction in which each has counts $(18,9,18)$ with both 18-corners of type 882A2. Put the 9-cells at index zero by shifting the second coordinate by an affine function of the first.

Write $d_i,e_j$ for the counts deleted in the outer cells, and $t_k$ for the actual middle counts. The four lines joining corners $i,j\in\{1,-1\}$ lift to five-flats of sizes $36-d_i-e_j+t_{-i-j}$. If all four sizes are at most 41, adding the equal-sign and opposite-sign inequalities separately gives

$$
t_1+t_{-1}\le10+D,\qquad 2t_0\le10+D.
$$

Hence $K\le15+D+\lfloor D/2\rfloor$. This is 19 or 21, whereas we need at least 21 or 22, respectively. One transverse five-flat therefore completes to 45. Its two corners retain at least 16 and 15 points, respectively. Lemma 2.2 forces both into 18-cells, since one has more than 15 points and neither fits in a 9-cell. By Lemma 2.3 the completed corners coincide with the original outer completions. Indeed each differs by at most three replacements and neither 882A1 nor 882A2 contains a 9-cap three-flat. The transverse completion thus has the same type of direction.

### A bound for all choices of up to four deletions

We use the relative placements of [ExactMargin, steps 4–5](https://isitsolved.com/journal/2611.00053/a-transverse-section-test-for-extending-109-point-caps), also described in [this reconstruction](https://isitsolved.com/journal/2611.00562/independent-reconstruction-confirms-the-109-cap-transverse). We generate them in [corners.py](corners.py) and bound the available positions by assigning weights to endpoints. This avoids a search over deletion sets.

The template is the 45-section of the Hill cap in [Holden, Sections 2 and 4](https://arxiv.org/pdf/2611.19543). The checker constructs the points, checks the cap property, and selects a direction of the required type. For each 18-corner it tests whether two parallel eight-point sections in a split of sizes $(8,8,2)$ are affine cubes. Every 882A2 has this property by the description after Lemma 2.3. Exactly 45 of the 55 directions with sizes $(18,9,18)$ pass at both ends, so Lemma 2.2 identifies the type. By uniqueness of the 45-cap and transitivity in Lemma 2.2, use the same template for each of the three completions.

Normalize the left completion. Write $I(i,j)$ for the linear parts of affine maps taking template corner $i$ onto corner $j$, with corner labels 1 and 2. The checker builds an affine basis from the source corner and tries every affinely independent image in the target. A partial map is discarded only if it sends a source point in its current span outside the target. Each $I(i,j)$ has 16 elements.

All nine cells have the same four-dimensional translation space. If transverse corner $r$ meets left corner $l$ and the opposite transverse corner meets right corner $h$, the right linear part on this space belongs to

$$
\bigcup_{r,l,h\in\{1,2\}} I(r,l) I(h,3-r).
$$

This gives 64 linear parts $T$. The right template map in layer coordinates is $(j,y)\mapsto(\pm j,Ty+jv)$ up to a constant translation of the second coordinate, which just translates the set of missing sums. We test both signs and all 81 choices for $v$, hence 10,368 placements.

A possible middle point $-w$ requires that no left-right pair sum to $w$. If $w$ has $k$ representations, those pairs form a matching. When $k>4$, four deletions cannot erase all the pairs. When $1\le k\le4$, give each of their endpoints weight $12/k$. Erasing this sum costs at least 12 units of weight on deleted endpoints. Therefore the number of new missing sums is at most the sum of the four largest endpoint weights divided by 12, rounded down.

In 16 placements there are 22 original missing sums and every represented sum has more than four representations. The negatives of the missing sums form a cap in each case. Together with the two full outer layers they give a 112-cap containing the original section. For the other placements, the following counts include both original and potentially new missing sums.

| Upper bound on available positions | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Placements | 144 | 1488 | 3856 | 3488 | 1216 | 160 |

Seven is less than the required 21 or 22. This proves the strengthened test S for any section of size 108 or 109 without a 112-completion.

## 3. A finite contradiction at 280 points

Choose coordinates with first coordinate the anchor. Identify its layers with subsets of the same six-dimensional vector space. For each of the 364 directions in that space, record a $3\times3$ grid with rows $u,v,w$ of sums $a,b,c$. Entries count the points with each of the three images in that direction. Each cell is a five-dimensional section. Each of the twelve affine lines in the grid gives a six-dimensional section, so its three cell counts must sum to at most 112 and satisfy H if their sum is at least 110. In each of the three non-row classes of parallel lines the three line totals give a direction of the original cap. Reject the grid if any of those ratios exceeds the anchor's.

For a row $r$ of sum $n$, form two integers

$$
364Q(r)-n(729-n),\qquad 364C(r)-n(729-n^2).
$$

Their sums over the 364 grids vanish by Section 1. A seventh integer is

$$
364\left(3\sum_{i+j+k=0\bmod 3}u_i v_j w_k-abc\right)+abc.
$$

It also sums to zero. Every choice of one point from each layer has a nonzero sum in the six-dimensional space, since the first coordinates sum to zero and the original set is a cap. Exactly 121 directions kill this sum, and $3\cdot121-364=-1$.

We may replace the column index $j$ in row $i$ by $e j+f+gi$ with $e\ne0$. This preserves all the tests and the seven integers. Choose $e,f$ to sort $u$ in increasing order and $g$ to put a minimum first in $v$. Both orders of the remaining two entries of $v$ are allowed. The third row is unrestricted apart from the counts and tests.

Each line of [weights.txt](weights.txt) gives $a,b,c$, the restrictions on the first two rows, and seven integer coefficients in row order followed by the mixed coefficient. A dash leaves the row subject only to the general line test. The branches are exhaustive.

* For $a\ge110$ use the general tests alone.
* Otherwise $a$ is 107, 108 or 109. Test H on the first row and leave the second free. If the first layer has no 112-completion, test N instead.
* For $(a,b)=(108,108),(109,107),(109,108),(109,109)$, split this last branch again. Use N and H if the second layer has a completion. If neither has one, use S on the first and S on the second for $b\ge108$, or N on the second for $b=107$.

The dot product of the supplied coefficients with the seven integers is **strictly positive on every surviving grid**. There are 41 branches and 29,723,579 grid occurrences across them. The least dot product is 2,785,968. These counts include overlaps between branches. The 364 grids of an actual cap would belong to one common branch. Summing its dot products would give both a positive number and zero. This excludes 280 points.

## 4. Propagation

If $z$ is the largest layer size and $z\le R$, then

$$
(3R-m)Q+C=3(R-z)Q+3(3z-m)(z-x)(z-y)\ge0.
$$

Sum over directions using Section 1 and divide by the positive cap size $m$. This yields $m(p+3R)\le p(3R+1)$. Starting at $R=279$ and taking $p=3^8,3^9,3^{10}$ in succession gives the remaining three bounds in the table.

## 5. Reproduction and scope

From this directory with Python 3.12 and NumPy installed, run

```text
python -I -B corners.py
python -I -B grids.py
```

The first script uses only the standard library. The second uses integer arrays. Row counts are at most 112. Each centered factor has absolute value at most 224 and $0\le \sum u_i v_j w_k\le abc\le112^3$ for the restricted sum. Each of the seven entries is less than $4.2\cdot10^9$ in absolute value. The coefficients have absolute value at most $10^5$, so signed 64-bit arithmetic suffices. The three other ratios are compared by cross multiplication using the same integer type. A floating-point linear program helped find the coefficients. Neither checker uses it.

The counts and minima of all 41 branches were also checked during development by a separate C enumeration. The scripts here suffice to verify the certificates. From the repository root, run

```text
python -I -X utf8 -B tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10109/artifacts/flash631-slices7/Propagation.lean
```

[Propagation.lean](Propagation.lean) proves the single-direction algebra and the propagation inequality from the two aggregate moment identities. The incidence counts, geometric reduction and application of the finite checks are written mathematics. The two enumerations use exact arithmetic outside Lean. The comparison with Hashimoto uses the bounds in the cited preprint, without relying on its numerical certificates.
