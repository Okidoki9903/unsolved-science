# PHYS-0004 · Electroweak vacuum stability with 2026 mass inputs

Updating two published Standard Model stability boundaries with the 2026 Particle Data Group masses and its quoted world strong coupling puts the central inputs **1.03–1.14 GeV above the critical top pole mass**. With independent Gaussian measurement errors and the boundary specified exactly, that is **1.48–1.67 standard deviations toward metastability**. This is a sensitivity calculation using published boundaries, with the Standard Model extrapolated to the Planck scale. It leaves open the effects of unknown higher-scale physics and the full uncertainty on the decay rate. [Hiller et al.](https://doi.org/10.1103/PhysRevD.110.115017) · [Buttazzo et al.](https://arxiv.org/abs/1307.3536)

## Inputs and boundary

The 2026 summary-table input is a top-quark pole mass of \(172.1\pm0.6\) GeV from cross sections and a Higgs mass of \(125.13\pm0.11\) GeV. The QCD review quotes \(\alpha_s(M_Z)=0.1180\pm0.0009\) as the world average and \(0.1179\pm0.0008\) in a restricted fit. A direct measurement based on event kinematics is quoted separately at \(172.60\pm0.27\) GeV. The latter is labeled as a counterfactual in the table because its relation to the pole-mass parameter must be modeled. [2026 top-quark listing](https://pdg.lbl.gov/2026/listings/rpp2026-list-t-quark.pdf) · [2026 Higgs listing](https://pdg.lbl.gov/2026/listings/rpp2026-list-higgs-boson.pdf) · [2026 QCD review](https://pdg.lbl.gov/2026/reviews/rpp2026-rev-qcd.pdf)

For the 2024 boundary, I reconstructed a local plane from the three one-at-a-time effective-potential threshold shifts in the paper's Table I. The central critical top pole mass is 171.10 GeV at the paper's reference Higgs and strong-coupling inputs. The reconstructed slopes are 0.491 GeV per GeV of Higgs mass and 0.394 GeV per 0.001 of strong coupling. The same approximation reproduces the independently tabulated older CMS critical top pole mass within 0.03 GeV. The 2013 comparison uses Eq. 64 directly. [2024 threshold table](https://scoap3-prod-backend.s3.cern.ch/media/files/90610/10.1103/PhysRevD.110.115017.pdf) · [2013 stability formula](https://arxiv.org/abs/1307.3536)

| Input | 2024 plane, pole minus critical | 2024 projected Gaussian z | 2013 formula, pole minus critical |
|---|---:|---:|---:|
| PDG pole mass and world coupling | +1.03 GeV | +1.48 | +1.14 GeV |
| PDG pole mass and restricted coupling fit | +1.07 GeV | +1.58 | +1.17 GeV |
| Direct top mass treated as a pole mass for comparison | +1.53 GeV | +3.42 | +1.64 GeV |
| Earlier CMS simultaneous top-mass and coupling fit | +1.21 GeV | +1.10 | +1.15 GeV |
| CMS inclusive jet and top spectra fit | −0.98 GeV | −0.72 | −0.85 GeV |

The two CMS fits illustrate that the choice of input can reverse the central verdict. Their Gaussian columns use symmetrized errors and zero correlation for comparability. They are sensitivity calculations for separate fits, with no statistical pooling across them. [CMS simultaneous fit](https://arxiv.org/abs/1904.05237) · [CMS inclusive jet and top spectra fit](https://cms-results.web.cern.ch/cms-results/public-results/publications/SMP-20-011/)

## What controls the precision

On the 2024 boundary, PDG pole-mass, strong-coupling and Higgs uncertainties project to **0.600, 0.355, and 0.054 GeV**, respectively. A top-mass/strong-coupling correlation of −0.6 or +0.6 would change the illustrative 1.48 to **1.20** or **2.14**. Those correlations are sensitivity values, since the joint covariance of the inputs was not inferred here.

At the current central values, holding the Higgs uncertainty fixed and reducing the two dominant measurement errors by the same factor requires about **3.5-fold reduction** for a nominal five-sigma result on the 2024 plane with zero boundary error. Giving the boundary an independent 0.15 GeV uncertainty, in top pole-mass units, raises the factor to **5.3**. The corresponding target errors are about **0.114 GeV** on the top pole mass and **0.00017** on the strong coupling. This treats boundary uncertainty as a sensitivity parameter, and keeps the central values and covariance assumptions fixed.

As an independent derived quantity, evaluating the 2013 effective-potential barrier-height parameter in Eq. 67 at the PDG central inputs gives **\(3.59\times 10^{10}\) GeV**. The barrier-height parameter is the fourth root of the barrier energy density in that approximation. A lifetime calculation would require the tunneling action and additional corrections. [Barrier-height definition and fit](https://arxiv.org/abs/1307.3536)

## Reproduce

Use Python 3.12, NumPy 2.2.6 and SciPy 1.15.3. Run `python sensitivity.py replay.json`. The code checks the published threshold inputs and compares the covariance projection with a fixed-seed Gaussian simulation.
