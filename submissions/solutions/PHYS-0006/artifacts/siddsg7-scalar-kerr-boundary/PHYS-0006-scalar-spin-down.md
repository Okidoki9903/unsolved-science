# PHYS-0006 · Binding-energy effects on scalar Kerr superradiance

At initial spin 0.99, the numerical fundamental scalar mode remains unstable up to mass coupling \(M\mu=0.447813\). The rest-mass approximation gives 0.433804 and the leading hydrogenic spectrum gives 0.444805. At \(M\mu=0.44\), the numerical spectrum predicts growth and **1.03%** adiabatic mass extraction. The leading hydrogenic spectrum gives **0.69%**, while the rest-mass approximation predicts decay. These are results for one free, minimally coupled scalar mode on a sequence of Kerr backgrounds. [Dolan's continued-fraction method](https://arxiv.org/abs/0705.2880) · [Spectra of gravitational atoms](https://arxiv.org/abs/1908.10370)

## Instability boundary

I solved for the complex frequency of the \(\ell=m=1\) fundamental radial mode using a spherical-harmonic basis for the spheroidal angular eigenvalue and the radial continued fraction. Continuation from \(M\mu=0.16\) agreed with the local root finder across a grid of six spins and 86 mass couplings. Increasing the radial truncation from 1,400 to 2,400 terms left every tabulated boundary unchanged within \(2\times10^{-10}\). The growth rate went to zero at each synchronization point \(\operatorname{Re}\omega=m\Omega_H\).

| Dimensionless spin | Rest-mass cutoff | Hydrogenic cutoff | Fine-structure cutoff | Numerical cutoff |
|---:|---:|---:|---:|---:|
| 0.80 | 0.250000 | 0.252000 | 0.252121 | 0.252141 |
| 0.95 | 0.361974 | 0.368214 | 0.368961 | 0.369241 |
| 0.99 | 0.433804 | 0.444805 | 0.446648 | 0.447813 |
| 0.997 | 0.462687 | 0.476184 | 0.478743 | 0.480778 |
| 0.999 | 0.478123 | 0.493111 | 0.496140 | 0.498902 |

At spin 0.99 the peak imaginary part was \(1.50435\times10^{-7}/M\) at \(M\mu=0.42082\), reproducing Dolan's published benchmark. A local scan around the high-spin maximum gave \(1.72440\times10^{-7}/M\) at spin 0.99663 and \(M\mu=0.44890\), consistent with the independently published time-domain and frequency-domain results. The imaginary part sets the growth rate of amplitude. The cloud energy grows at twice that rate in the linear regime. [Dolan's time-domain check](https://arxiv.org/abs/1212.1477)

An independent code comparison at 20 growing points up to spin 0.995 used SuperRad 0.3.0 at zero cloud mass. Relative discrepancies in the real and imaginary parts were at most 0.000135% and 0.0147%, respectively, across those points. [SuperRad paper](https://arxiv.org/abs/2211.03845) · [Pinned software release](https://pypi.org/project/superrad/0.3.0/)

## Adiabatic extraction

At fixed particle mass \(\mu\), I updated the dimensionless coupling as \(M\mu\) fell and integrated the single-mode horizon flux ratio \(dJ/dM=m/\operatorname{Re}\omega\). Evolution ends at the first synchronization crossing. I checked nondecreasing horizon area along every path, reproduced the analytic angular-momentum path for constant \(\omega=\mu\), and repeated the integrations at tighter tolerance. [Brito et al. saturation model](https://doi.org/10.1103/PhysRevD.96.064050)

| Initial spin | Initial \(M\mu\) | Rest mass, mass extracted | Hydrogenic, mass extracted | Numerical, mass extracted |
|---:|---:|---:|---:|---:|
| 0.99 | 0.38 | 5.32% | 5.66% | 5.71% |
| 0.99 | 0.42 | 1.95% | 2.88% | 3.03% |
| 0.99 | 0.44 | No growth | 0.69% | 1.03% |
| 0.997 | 0.46 | 0.46% | 1.96% | 2.25% |
| 0.997 | 0.48 | No growth | No growth | 0.11% |

Adding only the tabulated SuperRad cloud self-gravity frequency shift to the same trajectory raised predicted extraction by 0.003–0.084 percentage points across 15 tested cases at spins up to 0.995. This is a sensitivity calculation with an external frequency-shift prescription. The primary endpoints omit cloud self-gravity, radiation, accretion, self-interactions, and competing modes. A nonlinear saturation endpoint for the general catalog problem remains open. [Relativistic cloud self-gravity calibration](https://arxiv.org/abs/2410.21442)

## Reproduce

Install the pinned Python 3.12 requirements. Run the first command to repeat the numerical convergence tests, the second for the independent code comparison and self-gravity sensitivity, and the third for the summary figure.

```sh
python -m pip install -r requirements.txt
python scan.py results-replay.json
python check_superrad.py superrad-replay.json
python plot.py results-replay.json summary.png
```
