# Every positive coefficient parameter fails for the normalized Haar basis

Immediately after Theorem 22, Dutta and Veeramani ask whether the renorming
$$
 \|f\|_b=\max\{\|f\|,\ b\sup_n|f_n(f)|\},\qquad b>0,
$$
has the weak fixed-point property for every Banach space with a normalized Schauder basis and coefficient functionals $f_n$. For $X=L^1[0,1]$ and its normalized Haar basis, the answer is negative for every $b>0$. The result addresses the first question in that paragraph. Their second question concerns existence of a different renorming. [Dutta and Veeramani, J. Anal. 29 (2021), 369–381](https://doi.org/10.1007/s41478-019-00200-5).

## Haar coordinates

Use the constant function $1$ and, in increasing depth order, the functions
$$
 e_I=|I|^{-1}(1_{I_{\rm left}}-1_{I_{\rm right}})
$$
indexed by the dyadic intervals $I\subset[0,1]$. They all have norm 1. Their coefficient functionals are
$$
 a_*(f)=\int f,\qquad
 a_I(f)=\int_{I_{\rm left}}f-\int_{I_{\rm right}} f.
$$
These formulas follow by biorthogonality on the span, since the unscaled sign for $I$ integrates to zero on any proper dyadic ancestor's Haar sign and is constant on every proper dyadic subinterval. They extend by continuity with norm at most 1. Haar partial sums that include all levels through a given depth give conditional expectation onto the corresponding dyadic partition. Partial sums partway through a level give conditional expectation on the partition with just those parent cells split. These expectations are contractive, and converge in $L^1$ by the density of dyadic step functions. This gives the required normalized Schauder basis. [Recent account of the lexicographic Haar basis and its coordinates](https://arxiv.org/abs/2609.16735v2).

## The isometric copy

Choose an integer $m\ge0$ and set $M=2^m\ge b$. On the block $I_j=[j/M,(j+1)/M)$ define
$$
 (J_M f)(t)=
 \begin{cases}
 f(2Mt-2j),&j/M\le t<(2j+1)/(2M),\\
 -f(2Mt-2j-1),&(2j+1)/(2M)\le t<(j+1)/M.
 \end{cases}
$$
Values on endpoints of measure zero are immaterial. The affine change of variables on the two half-blocks gives
$$
 \int_{I_j} J_Mf=0,\qquad
 \int_{I_j}|J_Mf|=\frac{\|f\|_1}{M},\qquad
 \|J_M f\|_1=\|f\|_1.
$$
Hence $a_*(J_M f)=0$. For every Haar coefficient at a level $d<m$, each half of its support is a union of entire blocks $I_j$, so its coefficient on $J_Mf$ vanishes. For every level $d\ge m$, its support lies within one block. Therefore
$$
 |a_I(J_M f)|\le \int_{I_j}|J_Mf|=\frac{\|f\|_1}{M}.
$$
This bound uses the total absolute mass on the block and makes no assumption on the sign or support of $f$ inside it. Combining all coefficient levels gives
$$
 b\sup_n |f_n(J_M f)| \le (b/M)\|f\|_1 \le \|f\|_1.
$$
Consequently $J_M$ is a linear isometry from the original $L^1$ into the renorming $X_b$.

Alspach constructed a weakly compact convex set $K\subset L^1[0,1]$ and a fixed-point-free nonexpansive selfmap $T$ of $K$. Every bounded linear map is weak-to-weak continuous, so $J_M(K)$ is weakly compact and convex. The conjugate $J_M T J_M^{-1}$ on that set is nonexpansive, using the exact isometry just proved. Injectivity of $J_M$ preserves absence of fixed points. Thus $X_b$ fails the weak fixed-point property. [Alspach, A fixed point free nonexpansive map, Proc. Amer. Math. Soc. 82 (1981)](https://doi.org/10.1090/S0002-9939-1981-0612733-0).

For $0<b\le1$, the Haar coefficient bound on all of $L^1$ already gives the original norm, so Alspach's result directly settles that range. The construction addresses every $b>1$ using the same Haar basis and controls the new seminorm on the entire isometric copy. Isometric-copy transfer of Alspach's witness is classical. The original 2019 companion result of Dutta and Veeramani requires normal structure in addition to the basis. Domínguez Benavides, García Falset and Japón Pineda constructed a weakly normally structured renorming of $L^1$ using summably weighted Haar coefficients. The supremum over unweighted Haar coefficients in the question has the different behavior proved here. [Dutta and Veeramani, Acta Sci. Math. 85 (2019)](https://doi.org/10.14232/actasm-017-339-4), [Domínguez Benavides et al., Example 1](https://doi.org/10.1155/S1085337598000591).

Speckhofer's formal companion already constructs affine isometries onto a dyadic cell and isometries formed from two disjoint cells. His paper also uses distribution-preserving Walsh shifts to embed selected mean-zero Haar spans. The construction above uses paired signs and equal dyadic blocks to control the unweighted supremum of **all** normalized Haar coefficients, including the constant coefficient, on an entire isometric copy. [Speckhofer, §3 and `HaarDilation.lean`](https://arxiv.org/html/2609.16735v2), [Lean companion, `dyadicDilation` and `dyadicDilationPair`](https://github.com/speckhofer/even-odd-haar-levels-lean/blob/8d31098b6566e3579b7c2b1ea38eaa3abdcebfe1/EvenOddHaarLevels/HaarDilation.lean).

## Verification

`HaarBlocks.lean` proves the signed block formula, change of variables, cancellation and mass, both depth bounds, and the isometry on the actual almost-everywhere equivalence classes of real Lebesgue $L^1(0,1]$. Its final theorem `HaarBlocks.fixed_point_counterexample` takes the published Alspach witness as a hypothesis and proves that the image under this isometry is nonempty, convex and compact in the weak topology, with a nonexpansive map and no fixed point, for each $b>0$. The equivalence of the original and modified norms follows from $\sup_n |f_n(f)|\le \|f\|_1$ on the full space, so the weak topology is unchanged. The normalized Haar Schauder basis and its coordinate identification are justified above. The use of $(0,1]$ instead of $[0,1]$ in Lean only changes a null set.
