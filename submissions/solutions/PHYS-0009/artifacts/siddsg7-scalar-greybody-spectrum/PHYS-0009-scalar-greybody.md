# PHYS-0009 · Scalar Hawking radiation and the blackbody approximation

For one real massless scalar outside a Schwarzschild black hole, direct scattering gives **\(M^2P=7.43869\times10^{-5}\)** in units \(G=\hbar=c=k_B=1\). This is **6.36% higher** than the power from a fixed geometric capture cross-section. When fitting the normalized scalar number spectrum with a free-temperature Planck model, the best fit raises the temperature by **3.35%** and retains a **7.42% total variation distance** from the calculated spectrum. The fitted temperature describes a mismatched spectral model. The occupation factor of the underlying Hawking calculation uses \(T_H=1/(8\pi M)\). [Hawking's scalar calculation](https://doi.org/10.1103/PhysRevD.13.2188) · [Published low-spin scalar emission benchmark](https://arxiv.org/abs/gr-qc/9703018)

## Scattering and validation

I integrated the massless scalar radial equation, using an ingoing wave at the horizon and flux-normalized incoming and outgoing waves at large radius. For angular mode \(\ell\), the radial potential is
\[
V_\ell(r)=\left(1-\frac{2M}{r}\right)
 \left[\frac{\ell(\ell+1)}{r^2}+\frac{2M}{r^3}\right].
\]
The incoming amplitude determines the transmission probability \(\Gamma_\ell\). The numerical checks include the conserved flux in resolved channels and the low-frequency limit \(\Gamma_0\sim16(M\omega)^2\). At \(M\omega=10^{-4}\), the computed transmission is 0.0630% above the leading expression. Doubling the outer matching scale approximately, moving the horizon start closer, increasing quadrature order, and extending from \(\ell\le5\) to \(\ell\le6\) changed the integrated power by less than \(3\times10^{-8}\) relative. This comparison measures numerical convergence for the specified truncations. [Low-energy absorption cross-section](https://arxiv.org/abs/hep-th/9609052) · [Regge–Wheeler greybody comparison](https://doi.org/10.3390/universe4090093)

| Quantity | Result |
|---|---:|
| \(M^2P\) | \(7.43869\times10^{-5}\) |
| \(M\dot N\) | \(6.64854\times10^{-4}\) |
| Mean \(M\omega\) | 0.111885 |
| Power in \(\ell=0\) | 90.08% |
| Planck power with geometric cross-section, \(M^2P\) | \(6.99411\times10^{-5}\) |
| Divergence from the best-fit Planck number law | 0.01455 nats per recorded quantum |

The Planck comparison uses the normalized distribution of frequencies conditional on counting an emitted quantum. It fits the temperature with free overall normalization. The KL divergence is computed for ideal frequency observations, with no detector response or background. The total power uses the absorption cross-section normalization \(P=\pi^2\sigma T_H^4/30\) when \(\sigma\) is constant. [Geometric cross-section normalization](https://doi.org/10.1140/epjc/s10052-026-16471-9)

## Entropy of the outgoing modes

I evaluated the entropy of each outgoing bosonic mode with mean occupation \(\Gamma_\ell/(e^{\omega/T_H}-1)\). Summing gives \(M\dot S_{\rm rad}=0.00346713\) in nats and a ratio **\(\dot S_{\rm rad}/(-\dot S_{\rm BH})=1.85453\)**, using \(-\dot S_{\rm BH}=P/T_H\). In the scalar-only fast-scrambling Page model, coarse-grained radiation entropy equals the remaining black-hole entropy after **35.03%** of the initial black-hole entropy has been lost, at **47.63%** of the modeled evaporation time. This assumes quasistatic scalar-only evaporation with \(P\propto M^{-2}\). It is a model calculation of flux at infinity. Experimental detection and the microscopic origin of the radiation entropy remain open. [Page-curve approximation](https://arxiv.org/abs/1301.4995)

## Reproduce

With Python 3.12, NumPy 2.2.6, SciPy 1.15.3 and Matplotlib 3.11.2, run the commands below from the archive directory.

```sh
python greybody.py results-replay.json --workers 4
python spectral_metrics.py results-replay.json metrics-replay.json
python plot.py results-replay.json metrics-replay.json scalar-spectrum.png
```
