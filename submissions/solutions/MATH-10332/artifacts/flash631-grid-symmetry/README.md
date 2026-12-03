# Symmetry and its first failure on small grids for minimum overlap

Twelve is the first even number of equal cells for which **every** minimizing fractional profile has four distinct images under reflection and complementation. We determine the exact unrestricted minimum and all minimizing profiles on every even grid from two through twelve cells. In the twelve-cell case there is exactly one minimizing orbit, with four profiles. On every smaller even grid there are two complementary minimizers, each fixed by a nonidentity symmetry.

## Problem and results

Divide $[0,2]$ into $2n$ equal cells with heights $a_i\in[0,1]$ and $\sum_i a_i=n$. The two densities with heights $a_i$ and $1-a_i$ are extended by zero separately. The overlap at lag $d/n$ is

$$H(d)=\frac{1}{n}\sum_{\substack{0\le i<2n\\0\le i+d<2n}} a_i(1-a_{i+d}),\qquad -2n<d<2n.$$

Between grid lags the overlap interpolates linearly, and it vanishes outside $[-2,2]$. The peak is therefore the maximum over all signed grid lags, including zero. Let $F_n$ be the minimum peak over the balanced height polytope. Reflection and complementation each interchange lag $d$ with $-d$ and preserve the peak. Their composition is called reverse-complementation.

| Cells | Unrestricted minimum | All minimizers |
| ---: | --- | --- |
| 2 | $4/9$ | Two profiles, each fixed by reverse-complementation |
| 4 | $2/5$ | Two profiles, each fixed by reflection |
| 6 | $7/18$ | Two profiles, each fixed by reflection |
| 8 | $0.38507170948721176718\ldots$ | Two profiles, each fixed by reflection |
| 10 | $0.382427116707499602226004\ldots$ | Two profiles, each fixed by reflection |
| 12 | $0.38221413991034581074276947249586\ldots$ | One orbit of four distinct profiles under reflection and complementation |

The eight- and ten-cell proofs give each algebraic optimum in terms of an isolated root of a univariate polynomial. For twelve cells, let $t_*$ be the scaled peak coordinate of the unique solution of the polynomial system in the stationary certificate's rational box. The exact minimum is $F_6=t_*/24$, with

$$0.38221413991034581074276947249586\le F_6\le 0.38221413991034581074276947249587.$$

The four attaining profiles are the one recovered from that solution and its images under reflection, complementation, and their composition. [Two through eight cells](small/README.md) · [Ten cells](ten/README.md) · [Exact twelve-cell profile](twelve-stationary/README.md) · [Global twelve-cell proof](twelve-exterior/README.md)

## Why symmetry breaks at twelve

For any twelve-cell reflection-symmetric profile the peak is at least `0.38225883`. The proof uses 31 rational quadratic certificates whose boxes cover the symmetric domain. A second checker rebuilds the quadratic forms directly from the signed pair products. The explicit rational unrestricted profile in the stationary package has peak below `0.382214139910345849`, so reflection fixes no minimizer. [Reflection exclusion](twelve/README.md) · [Independent replay](twelve-audit/verify_symmetric.py)

For any measurable $a\colon[0,2]\to[0,1]$ fixed by reverse-complementation, the peak is at least $13/33$. This bound follows by integrating an upper estimate on the signed autocorrelation of $2a-1$ over two short shift intervals. The proof also bounds the peak in terms of the squared $L^2$ distance from reverse-complementation for a general balanced profile. Since $13/33$ exceeds the same twelve-cell witness, reverse-complementation fixes no minimizer. Complementation alone fixes just the constant $1/2$ profile, whose peak is $1/2$. Compactness gives a minimizer, and its orbit must therefore have four distinct elements. The exact smaller-grid classifications establish the claimed first even grid. [Reverse-complement bound and stability estimate](twelve/antisymmetric/README.md)

The same reverse-complement estimate gives a lower bound of $13/66$ for Verbitsky's invariant for congruent measurable two-colorings of the unit interval. An eight-cell rational blurred coloring gives an upper bound of $563/2704$ using his transfer theorem. [Congruent-coloring corollary](twelve/antisymmetric/README.md#application-to-congruent-two-colorings-of-the-unit-interval) · [Verbitsky, §5.2](https://admjournal.luguniv.edu.ua/index.php/adm/article/viewFile/975/504)

## How the optima are certified

The smaller-grid proofs express the signed objective in reflection-even and reflection-odd coordinates. Nonnegative weighted lag combinations then bound the even and odd parts separately. At eight and ten cells the attaining algebraic heights lie in the kernel of the even quadratic form. The strict odd bound forces reflection symmetry, and the active lag equalities fix the two complementary minimizers. [Eight-cell certificate](small/README.md) · [Ten-cell certificate](ten/README.md) · [Independent ten-cell audit](ten-audit/README.md)

At twelve cells, a rational interval contraction isolates the exact stationary point and checks feasibility at every signed lag. An affine weighting of the active lags and rim constraints proves strict quadratic growth in two explicit neighborhoods. A separate rational weighted inequality first confines all profiles competitive with the candidate to a localized domain, up to symmetry. The exterior proof then checks 39 ordinary leaves and divides the other nine boxes against the 22 sides of a polytope contained in the tilted neighborhood. Every exterior side is either empty or has peak strictly above the certified upper endpoint for $F_6$. Inside the neighborhood the growth inequality leaves only the stationary point. This proves global optimality and uniqueness up to the two symmetries. [Exact stationary point](twelve-stationary/README.md) · [Quantitative local certificate](twelve-basin/README.md) · [Exterior proof](twelve-exterior/README.md)

A separate, shorter global lower certificate proves $F_6\ge0.38221413$ with 48 rationally verified leaves. Two checkers reconstruct its quadratic forms by different methods. [Shorter global certificate](twelve-global/README.md)

## Reproduction

Run these commands from the directory containing this README. Each replays a frozen certificate with Python's standard library. Allow several seconds for the rational box and interval checks.

```bash
python -B small/verify_eight.py
python -B ten/verify_ten.py
python -B odd_witness.py
python -B twelve/verify.py
python -B twelve/antisymmetric/check.py
python -B twelve-global/independent.py twelve-global/bound-compact.json
python -B twelve-stationary/verify_branch.py
python -B twelve-basin/verify_basin.py
python -B twelve-exterior/verify_exterior.py
```

Three additional checks use SymPy 1.14.0, python-flint 0.9.0 or NumPy 2.5.1 as described in the component notes. They can replay the ten-cell algebra and inequalities independently, rebuild the symmetric twelve-cell cover from pair products, and check the unrestricted twelve-cell cover via characteristic polynomials. None needs a numerical solver for these commands.

```bash
python -B ten-audit/check_ten.py
python -B twelve-audit/verify_symmetric.py
python -B twelve-global/cover.py twelve-global/bound-compact.json
```

## Prior work and scope

Moser and Murdeshwar exhibited the six-cell construction with value $7/18$ on p. 97 of their 1966 article. Haugland's table records the upper constructions at 2, 4, 6, 8 and 10 equal cells, with the eight- and ten-cell values given numerically. The small-grid contribution here is to certify the corresponding **global optima and equality cases**. Haugland's table passes from 11 to 15 cells, and its 11-cell construction uses a different grid. [Moser and Murdeshwar, 1966](https://doi.org/10.4064/cm-15-1-93-97) · [Haugland's construction table](https://www.neutreeko.net/mop/index.htm) · [Eight-cell data](https://www.neutreeko.net/mop/008.htm) · [Ten-cell data](https://www.neutreeko.net/mop/010.htm)

Yuksekgonul et al. reported a 600-piece asymmetric construction for the continuum problem in 2026. The present results establish necessity of symmetry breaking at a specific equal-grid size and give exact optima through that size. The unrestricted continuum value and the role of ordinary reflection in that problem remain open. [Yuksekgonul et al., §4.1.1](https://arxiv.org/html/2601.16175v2#S4.SS1.SSS1) · [Haugland's continuum formulation](https://arxiv.org/abs/1609.08000)
