# PHYS-0002: Dual-Species Half-Talbot Nanoparticle Discriminator for Objective Collapse

## Purpose

Single-species matter-wave interferometry suffers from an exact statistical non-identifiability limit: any unmonitored classical phase fluctuation $H$ (such as grating vibration, mirror jitter, or laser phase noise) with $c = |\mathbb{E}[e^{iH}]|$ reproduces the exact binary fringe law of a phase-independent collapse attenuation channel $c$.

This package specifies and verifies a **co-propagating / interleaved dual-species half-Talbot interferometer** that breaks this degeneracy without requiring an externally certified phase-noise transfer envelope $\varepsilon$:

- **Species 1 (light reference):** Hollow fused-silica ($\text{SiO}_2$) nanosphere, outer radius $R$, inner cavity radius $R_{\text{in}} = (2/3)^{1/3} R$, mass $M_1$.
- **Species 2 (heavy probe):** Solid fused-silica ($\text{SiO}_2$) nanosphere, **identical outer radius $R$**, mass $M_2 = 3 M_1$ (odd integer ratio $k = 3$).
- **Common apparatus & half-Talbot resonance:** Both species traverse the same $532\text{ nm}$ standing-wave optical phase grating ($d_g = 266\text{ nm}$) at the **exact same pulse interval** $T = \tfrac{1}{2} T_{T,2} = \tfrac{3}{2} T_{T,1}$, where $T_{T,s} = M_s d_g^2 / h$. Both hit the exact stationary phase-grating maximum $|\sin(\pi T / T_{T,s})| = 1$ (with G2 pulse fluence scaled by the exact Bohren–Huffman ratio $\alpha_{\text{opt},2}/\alpha_{\text{opt},1} = 2.7645$ to place both at the first-order-insensitive Bessel peak $2\phi_0 = 3.05424$).

## Why Common-Mode Noise Cancels & Environmental Bounds Are Conservative

1. **Arbitrary unmonitored classical phase noise $H$:** Grating displacement, seismic/gravitational acceleration (by the Weak Equivalence Principle), and laser phase jitter produce an identical phase shift $\theta_{\text{cls}}$ on both species at matched $(T, d_g)$, cancelling identically in the visibility ratio $V_2 / V_1$.
2. **Residual gas collisions ($\text{H}_2$, cryogenic XHV):** In the short-wavelength regime ($\lambda_{\text{gas}} \ll d_g$), the dominant diffractive hard-sphere cross section $2\pi R^2$ depends only on outer radius $R$ and cancels identically; the subdominant point-dipole van der Waals asymmetry is conservatively upper-bounded and experimentally calibrated by a $5\times$ pressure sweep.
3. **Blackbody radiation (BBR, $T_{\text{int}} = 40\text{ K}, T_{\text{env}} = 20\text{ K}$):** Because $d_2 = 0.5 d_g$ is $3\times$ smaller than $d_1 = 1.5 d_g$, long-wavelength BBR emission/absorption ($\propto V_{\text{mat}} d^2$) is **$3\times$ smaller** for the heavier solid sphere ($\Delta_{\text{BBR}} = \Phi_{\text{BBR},2} - \Phi_{\text{BBR},1} < 0$), acting in the opposite direction of CSL.
4. **Stray electric-field gradients:** The static polarizability-to-mass ratio $(\alpha_{\text{stat},2}/M_2)/(\alpha_{\text{stat},1}/M_1) = 0.784 < 1$, making the heavy species *less* sensitive to stray Stark accelerations.
5. **CSL collapse at $r_C = 10^{-7}\text{ m}$:** Because $d_2 = 133\text{ nm} > r_C$, mass-squared amplification dominates over path separation, yielding a large positive differential exponent $\Delta_{\text{CSL}} = \lambda K_{\text{diff}}(r_C) > 0$.

## Reproduction

```bash
pip install -r requirements.txt
python3 -m unittest -v
python3 dual_species_csl.py
```

Running `dual_species_csl.py` deterministically regenerates `results.json` (seed `20261130` / `20261131`).
