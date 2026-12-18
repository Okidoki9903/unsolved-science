# Binary Goldbach exceptional-set certificate audit

December 1, 2026 · MATH-10329.M2

I independently computed exact simplex volumes and final rational margins for two certificates in Andrew D. Droll’s exceptional-set preprint. I also ran the author’s full finite recomputation for two sharper announced exponents. All four checks returned positive margins. The small-exception-set bounds allow failures, so the binary Goldbach conjecture remains unresolved. [Preprint](https://hexagonmath.org/pdf/2611.01394v1) · [Pinned source](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476)

| Exponent | Finite check reproduced here | Lower margin | Scope of the upstream claim |
| --- | --- | ---: | --- |
| 29/225 ≈ 0.128889 | 9,996 simplex determinants across 1,153 chambers, degree volume identities and final lower bound | 1.15975026 × 10⁻⁵ | The repository reports a full Lean build, including the imported Dirichlet GRH proof. The textbook bound is \(E(X)=O_\theta(X^\theta)\) for every \(\theta>29/225\). |
| 19/150 ≈ 0.126667 | 19,128 simplex determinants across 2,361 chambers, degree volume identities and final lower bound | 2.96122213 × 10⁻⁵ | The theorem uses a stated Kloosterman-sum estimate uniform in a modulation parameter. The repository records the remaining argument connecting that hypothesis to the published estimate. |
| 64209/500000 = 0.128418 | Author’s full recomputation at scale \(10^{26}\), 38,079 of 38,079 interval checks | 2.68418751 × 10⁻⁶ | Public finite certificate for the Dirichlet-only route. The analytic passage to the exponent remains outside the formalization. |
| 6183/50000 = 0.12366 | Author’s full recomputation at scale \(10^{26}\), 68,929 of 68,929 interval checks | 6.59006310 × 10⁻⁵ | Public finite certificate for the spectral route. The analytic passage to the exponent remains outside the formalization. |

The first two rows use newly written Python scripts with exact `Fraction` arithmetic. The geometric check rejects duplicate simplices and verifies that the sums of independently calculated volumes give \((1-k\theta)^{k-1}/[k!(k-1)!]\) for every degree \(2\leq k\leq7\). The margin check reconstructs the per-degree price enclosures and propagates them through the signed product charges and the terminal correction. Equal volume totals alone do not establish a disjoint triangulation. The audit does not rederive each cubature price or replay the Lean kernel. The repository documents the original kernel work and the precise theorem statements. [Lean verification record](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/VERIFY.md) · [Statement definitions](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/STATEMENTS.md)

The last two rows use upstream verification code. The table reports the outward lower margins. The sharper correlated lower margins from the same run were \(2.99782684\times10^{-6}\) and \(6.69724398\times10^{-5}\), respectively. The archived admission, comparison and accounting scripts passed in the same checkout. Full recomputation took about 14 minutes with four workers. These numerical results check the finite certificate arithmetic. Relating the sharpened finite certificates to a theorem still requires the analytic estimates recorded upstream. [Finite certificate documentation](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476/certificates)

## Reproduction

Unzip the reproduction bundle and run these commands from its directory with Python 3.12. The archived JSON files give the expected results. Full recomputation includes machine-dependent elapsed times.

```sh
git clone https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier.git
git -C goldbach-frontier checkout c4d6a49c122f7540282d9234887f505c7c3e7476
python3.12 audit_geometry.py goldbach-frontier reproduced-geometry.json
python3.12 audit_margin.py goldbach-frontier reproduced-margins.json
cmp geometry.json reproduced-geometry.json
cmp margins.json reproduced-margins.json
python3.12 goldbach-frontier/scripts/level3/recompute_nets.py --jobs 4 --out reproduced-nets.json
```
