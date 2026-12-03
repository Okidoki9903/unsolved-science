# Finite geoneutrino angle bins leave a mantle heat ambiguity

Two nonnegative radial mantle models give the same nonzero signals in two angular bins at every point on the surface, while their total source strengths differ by 41.31%. The models use 100 km thick layers in a spherical Earth and the same radioactive mixture. More generally, any finite partition into ordinary angle bins leaves some ambiguity in total source strength. The cosine-weighted angular moment gives the total exactly in this idealized geometry. [Fields and Hochmuth, angular geoneutrino formalism](https://arxiv.org/abs/hep-ph/0406001) · [Dziewonski and Anderson, PREM](https://authors.library.caltech.edu/records/rjkzg-1a346)

The measurements below are ideal mantle signals with a fixed source spectrum and distance-independent survival factor, or emitted flux before oscillations. A fixed isotope mixture makes total source strength proportional to radiogenic heat. The example addresses the spatial conversion from a signal to heat. Actual measurements also depend on crustal contributions, energy response and neutrino survival. [Borexino analysis of mantle signal and heat](https://doi.org/10.1103/PhysRevD.101.012009) · [KamLAND geoneutrino spectroscopy](https://doi.org/10.1029/2022GL099566)

## Shell kernels and a matched pair

Set the Earth's radius to one, and scale all measured fluxes by the physical surface area `4 pi R^2`. Let `r` be the source radius and `mu` the cosine of the arrival angle from the nadir, in `[0,1]`. For a shell with unit total source, a backwards ray with impact parameter `sqrt(1-mu^2)` crosses the shell twice if `mu >= y = sqrt(1-r^2)`. The normalized differential signal in `d mu` is

```text
k(r,mu) = 1 / [r sqrt(mu^2 - y^2)]     for y < mu <= 1,
          0                           for 0 <= mu < y.
```

This follows from the chord length per unit radial thickness, `2r/sqrt(r^2 - (1-mu^2))`, and the shell source density per unit thickness, proportional to `1/r^2`. Integrating gives the all-direction kernel `K(r) = atanh(r)/r`. The count in `0 <= mu < c` has kernel `B_c(r) = acosh(c/y)/r` when `c > y`, and is zero otherwise. Average each kernel across a layer with weights proportional to `r^2 dr` for uniform production per unit volume. [Directional flux and line-of-sight geometry](https://arxiv.org/abs/hep-ph/0406001)

For the example, `R=6371 km` and `c=0.8`. All three layers lie between radii 3480 and 6320 km. Their band-averaged kernels are

| Layer | Radius (km) | All directions per unit source | Peripheral bin per unit source |
| --- | --- | ---: | ---: |
| Deep | 3480–3580 | 1.126701858658 | 0 |
| Middle | 5500–5600 | 1.536084175733 | 1.228697208389 |
| Shallow | 6220–6320 | 2.476831495960 | 2.245460329997 |

Set the single-layer model's heat to `H_m=1/K_m` in the middle layer. In the mixed model set `H_s=H_m B_m/B_s` in the shallow layer and `H_d=(1-H_s K_s)/K_d` in the deep layer. Both coefficients are positive. These definitions give identical total signal and identical peripheral signal algebraically. The peripheral bin is about `0.799889242920` and the near-nadir bin about `0.200110757080` in both models. The middle-only heat is about `0.651005990295`, versus `0.460680865723` for the mixture. Since the outputs agree, any estimate from these bins has at least 17.12% worst-case relative error across the two models. This lower bound follows by comparing the disjoint intervals of allowable estimates when the relative tolerance is below `(H_m-H_mix)/(H_m+H_mix)`.

## Why no finite bin partition identifies the heat

Every ordinary bin kernel is a difference of cumulative kernels `B_c`, with the full sum equal to `K`. Suppose the constant function 1 were a linear combination of these bin kernels on an open interval of shell radii. Take an open subinterval that avoids all the finitely many onset radii `sqrt(1-c^2)` for cuts strictly between zero and one. On that subinterval, ignore the cumulative kernels that vanish and write the claimed identity as a combination of `K` and the active `B_c` functions.

The right side is real analytic from the largest active onset radius up to 1. Equality on the subinterval extends to that entire interval. At the largest active onset, its cumulative kernel rises as a positive constant times the square root of distance from onset. Its derivative diverges while all other terms at that radius have finite derivative. The coefficient of that kernel must therefore vanish. Repeating the argument removes every active cumulative kernel. The remaining possible term is a constant multiple of `atanh(r)/r`, which is strictly increasing and cannot equal 1 on the interval.

This non-membership implies that there are finitely many radii with a signed vector of source strengths that has zero response in every bin and nonzero total strength. To see this, choose radii whose augmented vectors `(bin kernels, 1)` span their evaluation space. The last coordinate adds one dimension since 1 is outside the kernel span. A linear combination of these vectors can therefore produce zero bin coordinates and a nonzero last coordinate. The signed weights have both signs, since the all-direction kernel is strictly positive. Taking their positive and negative parts gives two nonnegative source profiles with identical counts and different heat. The same construction works with sufficiently thin finite-volume layers. The nonzero minor expressing the extra dimension persists as narrow layer averages approach the shell responses by continuity, and any original linear dependencies among the bin rows still hold after averaging.

## The exact observable

The cosine-weighted moment of a unit shell is

```text
integral from y to 1 of mu k(r,mu) d mu = sqrt(1-y^2)/r = 1.
```

It follows by linearity that weighting each ideal direction by its incidence cosine gives the normalized total source for an arbitrary radial profile. Equivalently it measures the outward neutrino current through the surface. If only binned signals `F_i` are available, with bin boundaries `l_i <= mu <= u_i`, the same identity gives the computable bounds `sum_i l_i F_i <= H <= sum_i u_i F_i`. The finite-bin counterexample concerns exact reconstruction from ordinary counts. It leaves these bounds and other constraints from the spectrum available.

## Replay

Run `python3 replay.py` and compare the result with `results.json`. The script evaluates closed radial primitives at 65 decimal digits and verifies the matched signals. It also checks the signal kernels and the cosine-weighted moment by a separate quadrature in source-detector distance and radius. The largest absolute difference on the test layers is below `8e-10`. The comparison concerns the radiogenic component of the catalog's long-term heat problem. The broader heat-balance specification is addressed by an earlier contribution. [Earlier heat-balance audit](https://github.com/Okidoki9903/unsolved-science/pull/429)
