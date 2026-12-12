# At most 275 points in a seven-dimensional ternary cap

A cap in $\mathbb F_3^d$ contains no three distinct points summing to zero. Write $r(d)$ for the largest possible size.

**Claim.** The following upper bounds follow from the section results cited below and the three finite checks supplied here.

| Dimension | [Hashimoto, Table 1](https://doi.org/10.5281/zenodo.24850387) | This argument |
| --- | ---: | ---: |
| 7 | 286 | 275 |
| 8 | 759 | 733 |
| 9 | 2041 | 1978 |
| 10 | 5548 | 5393 |

We first prove that **every 107-point cap in dimension six is contained in a 112-point cap**. We also restrict the shapes of the 106-point caps without such a completion. The main step is to bound how often two large sections can meet a third one in a particular pattern. This uses the [transverse completion method of ExactMargin](https://isitsolved.com/journal/2611.00053/a-transverse-section-test-for-extending-109-point-caps) for 109 points.

In both dimensions we use Hashimoto's quadratic, cubic and mixed counts on affine planes. Choosing a common direction by a ratio of two moments limits which planes can occur. All coefficients in the resulting contradictions are integers.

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

Choose a direction maximizing $-C/Q$ among those with $Q>0$ and call it the anchor. Its sizes are $a\ge b\ge c$. Directions with $Q=0$ also have $C=0$. Since $0<m<p$, some $Q$ is positive. Comparing with the $Q$-weighted average gives

$$
-(p-m)C(a,b,c)\ge(m^2-p)Q(a,b,c).
$$

### Planes through the anchor

Identify the layers with subsets of the same vector space of size $P=p/3$. For each of its $h=(P-1)/2$ directions record a $3\times3$ grid with rows $u,v,w$ of sums $a,b,c$. Each entry counts points with a given image under a representative functional. Each of the twelve affine lines in the grid gives a hyperplane section. Each of the three non-row classes of parallel lines gives three totals $t$ satisfying

$$
C(t)Q(a,b,c)\ge C(a,b,c)Q(t).
$$

For each row $r$ of sum $n$ form two integers

$$
hQ(r)-n(P-n),\qquad hC(r)-n(P-n^2).
$$

Their sums over the $h$ grids vanish by the same counting identities. A seventh integer is

$$
h\left(3\sum_{i+j+k=0\bmod 3}u_i v_j w_k-abc\right)+abc.
$$

It also sums to zero. Every choice of one point from each layer has nonzero sum in the common vector space, since the first coordinates sum to zero and the original set is a cap. Exactly $(P/3-1)/2$ directions kill this sum, and $3(P/3-1)/2-h=-1$.

We may replace the column index $j$ in row $i$ by $e j+f+gi$ with $e\ne0$. This preserves the seven counts and permutes the non-row lines. Choose $e,f$ to sort $u$ in increasing order and $g$ to put a minimum first in $v$. Both orders of the last two entries of $v$ are allowed. The third row is unrestricted apart from the counts and tests.

## 2. When does a six-dimensional cap extend to 112 points?

All numbered classification results below refer to [Thackeray](https://arxiv.org/pdf/2206.09804). We rely on that paper's results and did not rerun its underlying classifications. A five-dimensional cap has at most 45 points. A six-dimensional cap has at most 112 by [Potechin](https://doi.org/10.1007/s10623-007-9132-z).

In a six-dimensional cap write $x\le y\le z$ for the three layer sizes in any direction. If it lies in a 112-cap then by Lemma 3.1(a), deletion from $(22,45,45)$ or $(36,36,40)$ gives

$$
\mathrm{H}:\quad x\le22\quad\text{or}\quad (y\le36,\ z\le40).
$$

At size at least 105, if it does not lie in a 112-cap then every direction satisfies

$$
\mathrm{N}:\quad y+z\le87.
$$

Indeed $y+z\ge88$ gives $x\ge15$. Proposition 3.5(b) forces the two large layers to complete to reflected 45-caps. Case (ii) of its proof gives 22 missing midpoints which complete them to a 112-cap, with at least three representations for every other midpoint. The pairs for each midpoint are disjoint, so deleting at most two points creates no new missing midpoint.

We will exclude size 107 under this noncontainment assumption. At size 106 under the same assumption we will prove

$$
\mathrm{S}:\quad y+z\le85\quad\text{or}\quad (y,z)=(41,45).
$$

### Which directions to consider

For 107 points use the weighted average test in Section 1 with $p=729$, together with N and $a\le45$. This leaves ten possible anchors. For 106 points, if S fails in some direction, then its two largest layers form one of the pairs

$$
(45,42),\ (44,43),\ (44,42),\ (43,43).
$$

Each such triple has a larger ratio than every triple satisfying N and S. Thus the anchor also has one of these four pairs. [sections.py](sections.py) checks these comparisons as exact fractions.

### Four-dimensional cells

By Theorem 2.1, Lemma 2.2 and Table 1, a five-flat with at least 42 points either completes to 45 or is an exceptional 42-cap called $\Delta686$. A completed section has all cell sizes at most 18, with either minimum at most 9 or maximum at most 15. The exceptional cap has a 20-point four-flat, and its only split with such a cell is $(20,16,6)$.

A four-flat with $t\ge20$ points is contained in four five-flats. If the cap has size $m$, their sizes sum to $m+3t$ and each is at most 42. For $m=106,107$ this forces $t=20$.

At 107 at least three of these five-flats have size 42. In the quotient plane put the 20-cell at zero. Three 16-cells from distinct lines through zero are noncollinear since $48>45$. Up to a basis change and relabeling they lie at $e_1,e_2,e_1+e_2$. Indeed the third is a signed sum of the first two. Two minus signs would give collinearity, and a single minus sign can be moved to the other side. The two cells at $\pm(e_1-e_2)$ sum to 21 since the remaining line through zero has size 41. One has at least 11 points. It lies on a line with two 16-cells, so that five-flat has at least 43 points. This contradicts the completed section test. In particular, every 42-point section at 107 completes to 45.

At 106 we only need to exclude 20-cells in the anchor grids of the four pairs above. At least two of the four five-flats through such a cell must have size 42. For $(43,43)$ the cell could only be in the 20-point row, giving a sum at most $20+3\cdot42<166$. Otherwise the 44- or 45-point row cannot contain the cell. At least one transverse five-flat of size 42 through the cell must meet that row in 16 or 6 points. Neither number occurs on deleting at most one point from a 45-cap. Thus all cells in these grids have size at most 19. The 42-point anchor row, if present, must complete to 45 since an exceptional row would give a 20-cell in some grid. A transverse 42-point line might still be exceptional. For it the checker requires only that the largest cell be at most 18, by Table 1.

### Counting transverse sections

For either size and any of the four displayed pairs, **fix** a completion to 45 of each of the two large rows. Let $D=90-a-b\le4$ be the total number of deletions. In the 121 grids flag a direction when

* $\max u>15$ and $\max v>15$, and
* some $i,j\in\{1,2\}$ satisfy $u_i+v_j+w_{-i-j}\ge42$, using indices modulo 3.

We claim that at most 20 directions are flagged. In a flagged grid both completed rows split as $(9,18,18)$ with the small cell uniquely at index zero after normalization. By Lemma 2.2 each completion has only ten directions of type 882A1. Outside their union both rows have corners of type 882A2. We show why a flag there forces a 112-completion.

In the indicated transverse five-flat the two corners retain at least 15 points each, at least 32 together. An exceptional 42-cap here is impossible. Table 1 and the exclusion of a 20-cell leave only $(18,18,6)$ or $(18,17,7)$, with at least one intact 18-corner. Every 18-section of the exceptional cap contains a 9-point three-flat, which an 882A2 does not. To check this property of $\Delta686$, [corners.py](corners.py) uses coordinates $(i,j,v)$ with $v\in\mathbb F_3^3$. For $i,j\in\{0,1,2\}$ with ordinary sum at most 2, use the six signed coordinate vectors for $v$ if one of $i,j,2-i-j$ is 2 and the eight sign vectors otherwise. The checker verifies a 42-cap with a 20-section, hence the exceptional type by Theorem 2.1. It checks all 32 occurrences of 18-sections by slicing them with independent forms. See also [Thackeray, Figure 10](https://arxiv.org/pdf/2206.09719#page=11).

The transverse section therefore completes to 45. Its two corners must both lie in 18-cells since one has more than 15 points and neither fits in a 9-cell. By Lemma 2.3 the completed corners coincide with the original outer completions. Indeed each differs by at most three replacements and neither 882A1 nor 882A2 contains a 9-point three-flat. Thus the transverse completion has the same type of direction.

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

The third layer needs $c=m-90+D\ge19$ points. This proves the claim about the flagged directions under the assumption of no 112-completion.

### The six-dimensional contradiction

[sections.py](sections.py) enumerates the grids with cell sizes from 0 through 19. It applies the five-flat tests above to every line and requires N and the ratio test on each of the three non-row classes. Here $P=243$ and $h=121$. For the four pairs it appends an eighth integer $121\,\mathbf 1_{\rm flag}-20$ to the seven integers of Section 1. The sum of this extra entry over the grids is nonpositive. Its coefficient is nonnegative and is zero for all other pairs.

Across four anchors at 106 and ten at 107, the 46,732 surviving grids all give strictly positive dot products with their anchor's coefficients. The minimum is 4,356. Summation over any actual cap's 121 grids would give a nonpositive total. This contradiction proves S at 106 outside a 112-cap and proves containment at 107.

The same containment follows at every larger size. Take any 107 points and a 112-cap $B$ containing them. Translate $B$ by minus the sum of its points, so the new sum is zero since $112\equiv1\bmod3$. In the two profiles in Lemma 3.1(a), the exceptional size must now occur at level zero since the equal sizes at the other two levels cancel and the difference of the two sizes is nonzero modulo 3. Thus for $f=\mathbf1_B$ the unnormalized Fourier sums $\sum_x f(x)\omega^{\xi(x)}$, with $\omega$ a primitive cube root of unity, are $-23$ or $4$ at every nonzero functional. In particular $B=-B$. Both values satisfy $t^2+19t=92$, so inversion including the trivial character gives

$$
f*f=20-19f+92\mathbf1_{\{0\}}.
$$

Any point outside $B$ is therefore the midpoint of at least ten disjoint pairs in $B$. Deleting five points cannot make room for it. This proves H for all sizes at least 107.

## 3. A contradiction at 276 points

Suppose a cap in dimension seven has at least 276 points and take exactly $m=276$ of them. With $p=2187$ and $a\le112$ the average test leaves 46 possible anchors. Use the grids of Section 1 with $P=729$ and $h=364$. Every cell has size at most 45. Every line has total at most 112 and must satisfy H when its total is at least 107.

### When both outer layers are close to full

If $a+b\ge221$, no grid can have **both** $\min u\le22$ and $\min v\le22$. To see this, set $D=224-a-b\le3$. Both layers extend to 112 points. In the direction under consideration, the completions must have profile $(22,45,45)$ since at most three points are missing. Within each completion the two 45-caps are point reflections of each other, by Proposition 3.5(a).

Pair each of the two 45-cells of the first completion with each of the two of the second completion. Each pair determines the third cell on its line, in row $w$. The four pairs cover all three cells of $w$, with pairs sharing an endpoint giving distinct cells. Every such cell has size at most 22. Indeed a cell of size at least 23 would give a line of size at least $90-D+23\ge110$ with minimum at least 23 and two entries at least 42, violating H.

If a pair consists of point reflections, changing one endpoint to the other 45-cell in that completion gives two translates. A pair of translates permits at most $D$ points in the third cell. To check this, write $g$ for the indicator of one 45-cap. At a nonzero functional its Fourier sum is zero or $-9\omega^j$ by Lemma 2.2. Thus the square is $-9$ times its complex conjugate. Including the trivial character gives

$$
(g*g)(x)=10-9g(-x).
$$

Translation shifts the sums. Each sum with ten representations survives the deletions. The single representations come from distinct diagonal pairs, so at most $D$ are lost. This gives $c\le44+D$, whereas $c=52+D$.

Otherwise, any pair missing at most two points gives a third cell of size at most 14 by Proposition 3.5(b). Pairs missing three points must all share any one deleted endpoint. The two pairs avoiding that endpoint therefore give distinct cells of size at most 14. If no pair loses three points this conclusion holds immediately. Now $c\le14+14+22=50$, again impossible.

### Checking the remaining grids

Each line of [weights.txt](weights.txt) gives $a,b,c$, the restrictions on the first two rows, and seven integer coefficients in the order of Section 1. A dash leaves a row subject only to the general tests. The branches cover every possibility.

* For $(a,b)=(105,105)$ use H on the first row if it has a completion. Otherwise use N on it, and H or N on the second according to its completion status.
* For $(106,105)$ use H or S on the first row.
* For $(106,106)$ use the first rule with S in place of N.
* For every other anchor use just the general tests, including the joint restriction above.

The choice of branch depends on the layers themselves and applies to all 364 grids simultaneously. [grids.py](grids.py) checks that the dot product of the seven integers with the specified coefficients is **strictly positive on every surviving grid**. There are 51 branches and 19,101,179 grid occurrences across them, counting overlaps. The minimum is 579,672. Summing over the 364 grids in the branch of an actual cap gives both a positive number and zero. This excludes 276 points.

## 4. Propagation

If $z$ is the largest layer size and $z\le R$, then

$$
(3R-m)Q+C=3(R-z)Q+3(3z-m)(z-x)(z-y)\ge0.
$$

Sum over directions using Section 1 and divide by the positive cap size $m$. This yields $m(p+3R)\le p(3R+1)$. Starting at $R=275$ and taking $p=3^8,3^9,3^{10}$ in succession gives the remaining three bounds in the table.

## 5. Reproduction and scope

From this directory with Python 3.12 and NumPy installed, run

```text
python -I -B corners.py
python -I -B sections.py
python -I -B grids.py
```

The first two scripts use only the standard library. The third uses integer arrays. Row counts are at most 112. Each centered factor has absolute value at most 224 and $0\le \sum u_i v_j w_k\le abc\le112^3$ for the restricted sum. Each of the seven entries is less than $4.2\cdot10^9$ in absolute value. The coefficients have absolute value at most $10^5$, so signed 64-bit arithmetic suffices. The three other ratios are compared by cross multiplication using the same integer type. A floating-point linear program helped find the coefficients. All three checkers run without it.

The counts and minima of all 51 seven-dimensional branches were also checked during development by a separate C enumeration. The scripts here suffice to verify the certificates. From the repository root, run

```text
python -I -X utf8 -B tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10109/artifacts/flash631-slices7/Propagation.lean
```

[Propagation.lean](Propagation.lean) proves the single-direction algebra and the propagation inequality from the two aggregate moment identities. The incidence counts, geometric reduction and application of the finite checks are written mathematics. The three enumerations use exact arithmetic outside Lean. The comparison with Hashimoto uses the bounds in the cited preprint, without relying on its numerical certificates.
