# A dense Gδ of simple irrational spectra with a zero-gap subsequence

The Berry–Tabor prediction concerns generic integrable spectra. Near rational rectangular shapes, split arithmetic degeneracies create finite clusters. The construction below gives a precise parameter-space consequence. In any interval of squared aspect ratios inside `(1,2)`, a dense Gδ of irrational rectangles has a subsequence of nearest-neighbor spacing distributions converging to a point mass at zero, with Weyl normalization and with all levels distinct. The constructed parameter set has Lebesgue measure zero. The result distinguishes Baire-category genericity from measure-based typicality. [Berry and Tabor](https://doi.org/10.1098/rspa.1977.0140), [near-rational broadening](https://doi.org/10.1088/0305-4470/31/20/008), [small gaps for irrational rectangles](https://archive.numdam.org/articles/10.24033/asens.2345/).

## Model and finite cluster bound

For a Dirichlet rectangle use the spectrum `E_(m,n)(α)=m²+α n²` with positive integer indices. For irrational `α` the levels are distinct, because an equality with different second indices would make `α` rational, and equality with the same second index forces equal first indices. For `α∈(1,2)`, use the leading Weyl unfolding `s = ρ(α)(E_next−E)`, where `ρ(α)=π/(4√α) < 1`. The fixed reflection sector with both indices even has energies four times this list and Weyl density `ρ(α)/4`, giving the same normalized spacings.

Fix a reduced positive fraction `a/b` with `β=(a/b)²∈(1,2)`. For an integer energy cutoff `R`, let `N_β(R)` count positive index pairs with `E_(m,n)(β)≤R`, and let `S_β(R)` be the number of distinct rational levels in that set. These levels lie on a lattice of step `1/b²`. If `α=β+δ` with `0<δ<β/(4b²R)`, the reference set is exactly the set of `α` levels below `R+1/(2b²)`. Indeed, within the reference set the upward displacement `δn²` is at most `δR/β<1/(4b²)`. A reference level above `R` starts at least `1/b²` above it and moves further up. The shifted levels from any one reference value stay within an interval of width `δR/β`, and these intervals are disjoint. Therefore exactly `N_β(R)−S_β(R)` consecutive gaps are internal to reference clusters. Every such gap has unfolded width less than `δR/β`.

The lattice count gives `N_β(R) ~ πR/(4√β)`, by comparison with the area of a quadrant of the ellipse. Also `b² E_(m,n)(β)=(bm)²+(an)²`. Landau’s theorem bounds `S_β(R)` by the number of integers up to `b²R` representable as two squares, which is `O(b²R/√log(b²R))`. For each **fixed** reference `β`, the ratio `S_β(R)/N_β(R)` tends to zero as `R` increases. [Landau, 1908](https://archive.org/details/archivdermathem37unkngoog/page/n324), [modern statement of the asymptotic](https://pure.mpg.de/rest/items/item_3122284_3/component/file_3122285/content#page=1).

## One rectangle at infinitely many cutoffs

For each integer `k≥3` and each rational square `β=(a/b)²∈(1,2)` with reduced denominator `b≥k`, choose an integer `R` so that `N_β(R)≥k+1` and `(S_β(R)−1)/(N_β(R)−1)≤1/k`. This is possible for every such `β` by the fixed-parameter estimates above. Take the open parameter interval immediately to the right of `β`, of length at most

```text
min(2−β, β/(4b²R), β/(2kR), (b²)^(-k)).
```

Every parameter in that interval has a prefix with at least `k+1` levels, counted with multiplicity if a parameter happens to be rational. At least `1−1/k` of its consecutive unfolded gaps are smaller than `1/k`. The union `U_k` of these intervals over the reference rationals is open and dense in `(1,2)`, because rational squares with arbitrarily large reduced denominators are dense.

The intersection of the `U_k` is a dense Gδ by the Baire theorem. Each `α` in the intersection is approximated from below by rationals with denominators `q=b²≥k²` to within `q^(-k)`. A rational `α` of denominator `q_0` would be at least `1/(q q_0)` from each distinct approximant, which contradicts these bounds for large `k`. The parameters are therefore irrational. The approximation property also gives measure zero: for `k≥3` it implies infinitely many intervals of radius `q^(-3)` about rationals of denominator `q`. There are `O(q)` such rationals in a fixed bounded parameter range, so the summed interval lengths are finite.

For any one `α` in the intersection, the prefixes selected at successive `k` tend to infinite length since each has at least `k+1` levels. Their empirical gap distributions concentrate at zero. The mean unfolded gap still tends to one by the Weyl count. The rare larger gaps can carry the mean even when the distribution concentrates at zero. This construction concerns prefix nearest-neighbor distributions and the exceptional parameter set it defines.

## Exact finite checks near the square

Take `β=1` and `α=1+√2/(100R²)`. The same prefix argument includes exactly the positive index pairs with `m²+n²≤R`. The precise number of raw gaps smaller than `1/(50R)` is `N_1(R)−S_1(R)`. The cluster widths are smaller than that threshold and the gaps between clusters are larger. The identical count holds in leading Weyl units at that threshold, because `ρ(α)<1` and the intercluster gaps retain a lower bound above `1/(50R)` after multiplication by `ρ(α)`.

| `R` | Distinct irrational levels | Reference clusters | Small gaps | All gaps |
| ---: | ---: | ---: | ---: | ---: |
| 100 | 69 | 35 | 34 | 68 |
| 10,000 | 7,754 | 2,691 | 5,063 | 7,753 |
| 1,000,000 | 784,387 | 215,908 | 568,479 | 784,386 |
| 10,000,000 | 7,850,844 | 1,984,229 | 5,866,615 | 7,850,843 |

In the last finite case, 74.73% of the gaps are smaller than `1/500000000` in Weyl units. A unit-rate exponential spacing law assigns less than `1/500000000` probability to that interval. The aspect ratio changes with `R` in this finite table. The dense Gδ argument is what supplies subsequences for fixed ratios.

The C++ program enumerates positive index pairs and independently checks each shell count against the sum-of-two-squares divisor formula. The Python checker explicitly sorts the irrational levels for the first three cutoffs with integer sign comparisons in `Q(√2)`. The scripts use no floating-point level arithmetic.

```bash
c++ -std=c++20 -O3 -Wall -Wextra -Werror siddsg7-rectangle-gap-counts.cpp -o count
./count > replay.csv
cmp replay.csv siddsg7-rectangle-gap-counts.csv
python3.10 siddsg7-rectangle-gap-check.py
```
