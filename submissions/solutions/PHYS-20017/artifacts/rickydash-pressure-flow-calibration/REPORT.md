# Windkessel measurement identifiability and calibration

**Result:** a positive three-element Windkessel model can be recovered exactly from two distinct pressure–flow harmonics and one independently calibrated cycle volume, despite an unknown constant pressure reference and unknown multiplicative flow gain. One harmonic leaves a continuous ambiguity. Without an absolute flow calibration, even arbitrarily many noiseless harmonics leave an exact scale ambiguity.

This analytical result and reproducible benchmark apply established RCR theory to a particular measurement setup. The catalog entry covers a broader research frontier with experimental or expert-review requirements. The empirical check uses one previously published recording.

## Scope and prior work

PHYS-20017 cites Taylor and Humphrey's 2009 review, whose scope includes patient-specific hemodynamics, vessel-wall mechanics, geometry, boundary conditions, and experimental integration. The local catalog statement does not specify a single solvable mathematical target. Its existing submission is a specification audit using thin-wall and Womersley calculations. The present work addresses a separate, explicitly defined inverse problem. [Taylor and Humphrey 2009](https://doi.org/10.1016/j.cma.2009.02.004)

Windkessel parameter estimation and structural identifiability are established subjects: Kirk, Saccomani and Shroff reported global identifiability of the Windkessel models they studied. Modern methods fit measured pressure and flow at the same truncation location, including higher-order boundary models. The formulas below are derived directly rather than claimed as novel. [Kirk et al. 2013](https://doi.org/10.1007/s13239-013-0157-3), [Fevola et al. 2023](https://doi.org/10.1007/s13239-023-00669-z)

## Declared model and measurements

Let the arterial input flow be \(q(t)\), inlet pressure \(p(t)\), capacitor pressure \(p_c(t)\), and constant distal reference \(P_d\). Define \(x=p_c-P_d\). The positive, time-invariant RCR model is

\[
 C\dot x=q-x/R_d,\qquad p=P_d+R_pq+x,
 \qquad R_p,R_d,C>0.
\]

The measured signals are

\[
 U=gq,\qquad Y=p+b,\qquad g>0,
\]

where the flow gain \(g\) and constant pressure bias \(b\) are unknown. Pressure gain is calibrated. Flow has no additive bias. The time base, phase alignment and measurement location are shared. Parameters and \(P_d,b,g\) are constant over the analyzed periodic record; the initial transient has decayed. No unmeasured pressure-dependent compliance, inertance, wave propagation, time-varying external pressure, sensor filtering, or delay is included in this model.

Set

\[
 r=R_p/g,\quad d=R_d/g,\quad \tau=R_dC,\quad D=P_d+b.
\]

For every nonzero measured input phasor \(\widehat U_j\) at angular frequency \(\omega_j>0\),

\[
 Z_j=\widehat Y_j/\widehat U_j
     =r+\frac{d}{1+i\omega_j\tau}.
 \tag{1}
\]

The mean obeys \(\bar Y=D+(r+d)\bar U\). Constant offsets affect this mean but no nonzero harmonic. Resistances use mmHg s/mL, compliance mL/mmHg, and time seconds. The symbol \(P_d\) is the effective model reference; it is not assumed to equal a separately measured venous pressure.

## Exact nonuniqueness with one harmonic

Suppose the measured input has only a mean and one nonzero harmonic, with observed \(Z=x_1-i y_1\), \(x_1,y_1>0\). For **every**

\[
 \tau>\frac{y_1}{\omega x_1},
\]

the following positive resistances produce that same complex impedance:

\[
 r(\tau)=x_1-\frac{y_1}{\omega\tau},\qquad
 d(\tau)=\frac{y_1[1+(\omega\tau)^2]}{\omega\tau}.
 \tag{2}
\]

Choose \(D(\tau)=\bar Y-[r(\tau)+d(\tau)]\bar U\). Then the complete steady periodic observed waveform is identical for every member of the family, although the parameters differ. For any chosen gain \(g>0\), set \(R_p=gr\), \(R_d=gd\), and \(C=\tau/(gd)\).

**Proof.** Substitute (2) into (1). Its real part is \(x_1\), its negative imaginary part is \(y_1\), and the chosen \(D\) matches the mean. The threshold makes \(r>0\); \(d,C\) are positive. The linear stable model has no additional steady harmonics when its input has none. Thus matching these coefficients matches the whole observed waveform. This constructs a continuum, not merely a small singular value or optimizer failure.

For a rational example, use \(\gamma=\omega\tau\), \(\bar U=80\), \(\bar Y=97\), and \(Z=59/740-i\,33/185\). All three rows below match exactly, including the mean. Every displayed decimal is only a rounded presentation of the exact fractions saved in `results/results.json`.

| \(\gamma\) | \(r\) | \(d\) | \(D\), mmHg |
|---:|---:|---:|---:|
| 5.8 | 0.04897484 | 1.06534949 | 7.85405405 |
| 6.0 | 0.05000000 | 1.10000000 | 5.00000000 |
| 6.2 | 0.05095902 | 1.13471665 | 2.14594595 |

Their second-harmonic impedances differ. Thus the ambiguity persists even when the nuisance pressure reference is restricted here to positive values between 2 and 8 mmHg; a second independent harmonic distinguishes these three examples.

## Exact recovery from two harmonics

Assume two nonzero input phasors at distinct frequencies \(0<\omega_1<\omega_2\). Write \(Z_j=x_j-i y_j\). If the data are exactly generated by the declared positive RCR model, define

\[
 \tau=\frac{y_1/\omega_1-y_2/\omega_2}{x_1-x_2},\qquad
 r=x_1-\frac{y_1}{\omega_1\tau},\qquad
 d=\frac{y_1[1+(\omega_1\tau)^2]}{\omega_1\tau}.
 \tag{3}
\]

Then \(D=\bar Y-(r+d)\bar U\). These are the unique positive \((r,d,\tau,D)\) consistent with both harmonics and the mean.

**Proof.** Equation (1) implies

\[
 x_1-x_2=
 \frac{d\tau^2(\omega_2^2-\omega_1^2)}
 {[1+(\omega_1\tau)^2][1+(\omega_2\tau)^2]}>0,
\]

and \(y_j/\omega_j=\tau(x_j-r)\). Subtract the latter identities to obtain the first formula in (3); substitution gives the other two. Every positive model that matches the data must therefore have these same three values, and its mean fixes \(D\).

For arbitrary or noisy data, (3) only gives a **candidate**. All reconstructed impedances must be compared with both observed complex impedances. Two complex values contain four real constraints on three parameters; the unused consistency information is a model check. Positivity and a nonzero denominator alone do not certify compatibility.

### Why the flow calibration is still necessary

For every \(\lambda>0\), the transformation

\[
 (g,R_p,R_d,C,q)\mapsto
 (\lambda g,\lambda R_p,\lambda R_d,C/\lambda,q/\lambda)
 \tag{4}
\]

preserves \(U,Y\), \(r,d,\tau,D\), the capacitor-pressure trajectory, and **every** harmonic. Thus no pressure–flow waveform analysis can recover absolute resistance and compliance under the stated unknown-gain observation model. Arbitrarily rich excitation cannot remove this symmetry.

One independent measurement of the positive true cycle volume \(S=\int_0^Tq(t)\,dt>0\) supplies the missing scale:

\[
 g=\frac{\int_0^TU(t)\,dt}{S},\quad
 R_p=gr,\quad R_d=gd,\quad C=\frac{\tau}{gd}.
 \tag{5}
\]

Equations (3) and (5) are a constructive complete remedy for the target parameters. They recover only \(D=P_d+b\), not \(P_d\) and sensor bias separately. Those retain their own additive ambiguity unless one is independently anchored.

If the independent volume has relative error \(\eta\), with the waveform quantities otherwise exact, then \(\widehat g/g=1/(1+\eta)\), both recovered resistances scale by that same factor, and \(\widehat C/C=1+\eta\). This exact propagation prevents an unreported calibration uncertainty from disappearing into parameter estimates.

### Alternative when the pressure reference is known

If \(D\) is independently known and \(\bar U\ne0\), the mean supplies \(T_R=(\bar Y-D)/\bar U=r+d\). A single harmonic then suffices for the normalized parameters. Let \(A=T_R-x_1\). For compatible positive data,

\[
 \tau=\frac{A}{\omega y_1},\qquad
 d=\frac{A^2+y_1^2}{A},\qquad r=T_R-d.
\]

The absolute flow scale is still required. This is a different measurement contract: a known terminal pressure reference cannot be replaced silently with an arbitrary zero.

## A deterministic stability certificate

Let \(\Delta=x_1-x_2>0\). Suppose each measured real or negative-imaginary impedance component has absolute error at most \(\varepsilon\). If \(2\varepsilon<\Delta\), the time constant computed by the quotient in (3) satisfies

\[
 |\widehat\tau-\tau|\le
 \frac{\varepsilon(1/\omega_1+1/\omega_2)+2\tau\varepsilon}
 {\Delta-2\varepsilon}.
 \tag{6}
\]

**Proof.** Write \(N=\tau\Delta\), \(\widehat N=N+\delta N\), \(\widehat\Delta=\Delta+\delta\Delta\). Then \(|\delta N|\le\varepsilon(1/\omega_1+1/\omega_2)\) and \(|\delta\Delta|\le2\varepsilon\). Bound
\( |(N+\delta N)/(\Delta+\delta\Delta)-N/\Delta|\)
by the numerator errors and the positive lower bound on its denominator. This certificate assumes an impedance-error bound; it does not infer one from unknown clinical measurement error.

At \(\omega_j\tau\gg1\), \(\Delta\) shrinks in proportion to \(\tau^{-2}\) for fixed frequencies and \(d\). Exact uniqueness can therefore coexist with severe noise sensitivity. A two-tone design is sufficient for structural identification, not uniformly well conditioned over all positive parameters.

## Independent numerical checks

`verify.py` uses Python 3.13's standard library only, requires no network, verifies the bundled public-file SHA-256 hashes, and exits unsuccessfully if its assertions fail.

| Check | Observed result |
|---|---|
| Exact rational two-harmonic recoveries | 500 of 500 |
| Exact gain-symmetry and volume-calibration cases | 500 of 500 |
| Exact known-reference mean plus one-harmonic cases | 500 of 500 |
| Exact rational bounded-error checks for (6) | 500 of 500 |
| Independent RK4 state simulation followed by Fourier inversion | Maximum relative error in \(R_p,R_d,C\): \(7.13\times10^{-12}\) at 1024 samples per period |
| RK4 refinement | Observed final order 4.04; four refinements near fourth order |
| Independent replay of the public repository's WK3 reference fit | MSE difference \(7.46\times10^{-14}\) mmHg² |

The 2000 finite rational cases test the implementation using exact fractions. The displayed universal results rest on the algebraic proofs, not on treating a finite sweep as a proof. The RK4 implementation integrates the capacitor pressure from zero for 80 burn-in periods; it does not use the impedance solution or exact periodic initial condition inside its forward solver. The known synthetic coefficients are the repository's fitted WK3 values, used only as test coefficients rather than as true patient physiology.

### Finite noise experiment

For each design, 1000 paired seeded trials use 256 samples, independent Gaussian sample noise with SD 1 mmHg for pressure and 2 mL/s for measured flow, gain 1.25, and an exact independent cycle-volume calibration. The input is \(100+80\cos(\omega_0t)+20\sin(2\omega_0t)\) mL/s. The algebraic two-tone candidate is evaluated without an optimizer or a positivity repair.

| Synthetic period | Nonpositive candidates | \(R_d\) error, 5th to 95th percentile among positive candidates | \(R_p\) error, same percentiles |
|---|---:|---:|---:|
| 1 second | 61 of 1000 | −47.1% to +386.5% | −27.2% to +22.3% |
| 10 seconds | 0 of 1000 | −0.76% to +0.76% | −50.2% to +50.9% |

These examples expose a tradeoff: moving the excitation toward the relaxation pole improves distal-resistance recovery here, while proximal-resistance recovery worsens. The 10-second case is a mathematical or bench-excitation comparison, not a proposed human heart rhythm or a clinical acquisition protocol. These are conditional finite simulation percentiles, not confidence intervals, optimality results, or evidence of clinical robustness. Their different record durations are part of the declared comparison. All harmonics, noise settings, rejection counts and conditional quantiles are saved.

## Public human data check and model limits

The bundled CSV files contain one previously digitized human type A pressure–flow beat from Stergiopulos et al. Figure 4A. They come from Pigot's public package at commit `79c5eb126e840eb3e200d3e5df4ef7c14a62b975`, dated 2026-10-27. The package stores pressure in mmHg, flow in mL/s and a sample interval of 0.005 s. Its peripheral resistance `Rp` is this report's \(R_d\); its characteristic resistance `Rc` is this report's \(R_p\). The bundled manifest pins file hashes and source URLs. [Pinned data and code](https://github.com/hpigot/WindkesselIdentification.jl/tree/79c5eb126e840eb3e200d3e5df4ef7c14a62b975), [Pigot et al. 2021](https://doi.org/10.1016/j.ifacol.2021.10.307)

The independent scalar recurrence reproduces the package's current WK3 reference MSE to \(7.46\times10^{-14}\) mmHg². Its pressure RMSE is **2.8883 mmHg**, with a maximum absolute residual of **8.8679 mmHg**. This checks units, state conventions and the forward model against independently published reference outputs; it does not rerun Julia optimization or certify a global best fit.

With an explicitly declared periodic extension of the 166 raw samples, the third observed impedance harmonic is

\[
 Z_3=0.0320248124+i\,0.0018028670\quad\text{mmHg s/mL}.
\]

A positive continuous RCR has negative imaginary impedance at every positive frequency. The exact zero-order-hold sampled RCR also has negative imaginary impedance below Nyquist: with \(a=e^{-h/\tau}\),

\[
 Z_h(e^{i\theta})=R_p+\frac{R_d(1-a)}{e^{i\theta}-a},\qquad
 \operatorname{Im}Z_h=
 -\frac{R_d(1-a)\sin\theta}{|e^{i\theta}-a|^2}<0
 \quad(0<\theta<\pi).
\]

Consequently the literal noiseless synchronized periodic samples are incompatible with that positive RCR model. No uncertainty for digitization, synchronization, endpoint closure or instrument noise was supplied, so this is **not a statistical rejection of RCR or of patient physiology**. No endpoint smoothing was applied. Source authors' work also distinguishes fitted afterload parameters from model adequacy; the original 1999 study documented systematic compliance error in the three-element representation. [Stergiopulos et al. 1999](https://doi.org/10.1152/ajpheart.1999.276.1.H81)

### Arterial wall interpretation

Even a perfectly recovered RCR \(C\) is an effective storage parameter, not a spatially resolved wall modulus. As a separate illustrative counterexample, declare a linear thin-wall cylindrical law \(\delta p=E_{\rm eff}h\,\delta r/r_0^2\) at fixed length \(L\). It gives \(C_v=2\pi Lr_0^3/(E_{\rm eff}h)\). Its invariance under \((E_{\rm eff},h)\mapsto(\lambda E_{\rm eff},h/\lambda)\) prevents separating modulus from thickness even when radius, length and this local compliance are known. A global lumped compliance supplies still less spatial information. Local geometry, thickness, local pressure–area or displacement measurements, and an appropriate wall law are additional requirements for local wall mechanics; none are established by the RCR inversion.

## Reproduction and acceptance

With Python 3.13, run these commands from the directory containing this report. The symbolic check simplifies 13 identities, including the one-harmonic family, the two-harmonic inversion and the unknown-gain symmetry. The data fetch and numerical replay use the Python standard library.

```sh
python -m pip install -r requirements.txt
python symbolic.py
python fetch.py cache
python verify.py --data-dir cache --output-dir rerun
```

The run writes the numerical results, refinement checks, measured spectrum and reference replay into the selected output directory. The bundled `data/LICENSE` preserves the upstream repository's MIT notice.

This bounded inverse problem is resolved under its declared assumptions. Acceptance of a vascular model on physical measurements, and the broader research frontier PHYS-20017, remain open. The most useful retained outcome is the exact observation contract: report calibration, pressure reference, timing, harmonic support, conditioning, compatibility residuals and model validation separately.
