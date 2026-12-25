# ARXM-30168 · Problem XXXV: the smoothability defect can exceed the degree

**Contributor** `unbowedgod`

## The question

Jelisiejew, *Open problems in deformations of Artinian algebras, Hilbert schemes and around* (arXiv:2307.08777), Problem XXXV: for a finite scheme \(\Gamma\) let \(\delta(\Gamma)\) be the least \(\deg\Gamma'-\deg\Gamma\) over finite smoothable \(\Gamma'\supseteq\Gamma\). "What is the behavior of the function \(\delta(-)\)? For example, can it happen that \(\delta(\Gamma)>\deg\Gamma\)?" The source adds: "As far as we know, nothing is known about the smoothability defect."

## Answer

**Yes**, over every infinite field (so over every algebraically closed field, of any characteristic), already for a local scheme of degree 28. Moreover \(\delta\) is not bounded by any multiple of the degree: for every \(m\ge1\) there is a local scheme of degree \(d=3m+1\) with \(\delta\ge\lfloor m(2m+1)/3\rfloor-d\), which is asymptotic to \(\tfrac{2}{27}d^2\).

## Proof

Fix \(n,r\). For structure constants \(c=(c_{ij}^l)\), symmetric in \(i,j\), let \(A_c=k\oplus k^n\oplus k^r\) with \(x_ix_j=\sum_l c_{ij}^l y_l\) and all other products of \(x\)'s and \(y\)'s zero. It is local of degree \(1+n+r\) with \(\mathfrak m^3=0\).

Let \(B\) be smoothable of dimension at most \(D\) with a surjection \(f:B\to A_c\), and let \(\mathcal B\) be an abstract smoothing over \(k[[t]]\). Lift preimages of the \(x_i\) to \(X_i\in\mathcal B\). Since \(\mathcal B\) is free, the functionals \(y_l^*\circ f\) lift to \(k[[t]]\)-linear functionals \(L_l\) on \(\mathcal B\), and \(L_l(X_iX_j)\) reduces to \(c_{ij}^l\) at \(t=0\). Over \(K=\overline{k((t))}\) the algebra \(\mathcal B_K\) is reduced, so it is \(K^{D'}\) with \(D'\le D\), and
\[
L_l(X_iX_j)=\sum_{s\le D} h_{ls}\,g_{is}\,g_{js}.
\]
The \(\binom{n+1}{2}r\) polynomials on the right depend on \((n+r)D\) variables. If \((n+r)D<\binom{n+1}{2}r\), they satisfy a nontrivial relation \(F\) over \(k\). It holds for \(L_l(X_iX_j)\), hence at \(t=0\), so \(F(c)=0\). Over an infinite field choose \(c\) with \(F(c)\ne0\): every smoothable algebra surjecting onto \(A_c\) then has dimension greater than \(D\).

For \(n=19\), \(r=8\), \(D=56\) we have \(27\cdot56=1512<190\cdot8=1520\). So \(\deg A_c=28\) and every smoothable cover has degree at least 57, that is \(\delta\ge29>28\). The choice \(n=2m\), \(r=m\) gives the quadratic bound.

## Lean file (`Solution.lean`)

| Declaration | Content |
|---|---|
| `AbstractSmoothing`, `IsSmoothable` | finite flat \(k[[t]]\)-algebra with geometrically reduced generic fibre and special fibre \(B\), as in §2.9 of the source |
| `defect` | \(\delta\) with values in \(\mathbb N\cup\{\infty\}\) |
| `problem_XXXV` | a local \(A\) of degree 28 with \(\deg A<\delta(A)<\infty\) |
| `defect_quadratic`, `defect_not_linear` | the growth statements |
| `exists_smoothable_cover` | every \(A_c\) is a quotient of a smoothable algebra, so nothing above is vacuous |

The equivalence of smoothability with the existence of an abstract smoothing is the theorem the source quotes as [22, Theorem 1.1]. It is used only to identify the Lean definition with the standard one. The covers \(\Gamma'\) are not required to lie in a fixed affine space. Requiring that can only increase \(\delta\), so the answer is the same in both readings.

## Scope and prior art

* Settled: the explicit yes/no question of Problem XXXV, with a quadratic lower bound on the worst case. Not settled: the full behaviour of \(\delta\), explicit examples (the \(c\) above are generic) and Problem XXXVI, which concerns powers of one fixed \(\Gamma\).
* The method is a parameter count. The inequality \(\deg\Gamma+\delta(\Gamma)\ge\underline{\mathbf R}(A)\) and generic border rank bounds are standard, and the source itself notes that \(\delta\) of the matrix multiplication algebras grows like \(n^\omega\). What is claimed is the answer to the printed question and its machine-checked proof.
* Buczyński and Jelisiejew (arXiv:1703.02770, after Lemma 3.25) ask for the minimal degree of such a \(\Gamma'\). Checked on 2026-11-30: arXiv titles and abstracts (no hit for "smoothability defect"), web search, the titles of the papers Semantic Scholar lists as citing the source (the closest ones were searched in full text), and the slugs of the TrueTuring index. No published answer was found. arXiv full text was not searchable this way, so a maintainer who knows a reference should downgrade this entry.
