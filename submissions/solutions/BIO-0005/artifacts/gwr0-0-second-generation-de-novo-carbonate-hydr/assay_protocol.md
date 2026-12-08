# PCase-2 — experimental test protocol (BIO-0005)

Candidate: **PCase-2**, a 125-residue de novo antiparallel four-helix bundle (L45R/Y82R) with a
Ser49–His75(Asp79) catalytic triad and a Gln52/Tyr82 oxyanion hole, designed to hydrolyse
the carbonate linkage of poly(bisphenol A carbonate). The soluble model substrate is
**dimethyl carbonate (DMC)**: CH3OCOOCH3 + H2O -> 2 CH3OH + CO2.

## 1. Gene construction and expression
- Codon-optimise the 125-aa sequence (design.fasta) for *E. coli*; clone into pET-28a
  with an N-terminal His6-SUMO tag (or His6 only). Include a TEV/ULP1 site.
- Transform BL21(DE3); grow in LB/Kan to OD600 0.6 at 37 °C, induce with 0.2 mM IPTG,
  express 18 h at 18 °C.
- Lyse by sonication in 50 mM Tris pH 7.8, 300 mM NaCl, 10% glycerol, 20 mM imidazole,
  plus protease inhibitor. Clarify 30 min at 20,000 x g.
- Purify by Ni-NTA, cleave the tag, and polish by Superdex 75 (SEC). Confirm purity
  >95% by SDS-PAGE and monomeric state by SEC-MALS. Confirm the intact mass by ESI-MS
  (expected mass within 1 Da of the sequence).

## 2. Steady-state kinetics (primary assay)
- Buffer: 50 mM HEPES pH 7.5, 100 mM NaCl, 25 °C, 1% (v/v) DMSO.
- Enzyme: 0.5–5 uM (determined by A280 using the calculated extinction coefficient).
- Substrate: DMC 0.05–100 mM (8–10 concentrations, half-log spacing), prepared fresh.
- Start the reaction by adding enzyme; quench 100 uL aliquots at 0, 2, 5, 10, 20, 30 min
  with 10 uL 1 M H2SO4 (or 10% trichloroacetic acid), neutralise, and quantify methanol.
- Methanol detection: headspace GC-FID (DB-WAX, 40 °C hold 3 min, ramp 20 °C/min to
  200 °C) with an internal standard (2-propanol), or a coupled alcohol oxidase /
  Amplex Red assay read at 570 nm. Confirm CO2 by GC-TCD.
- Fit initial rates to v = kcat[E][S]/(KM+[S]) (nonlinear least squares, triplicates,
  95% CIs). Report kcat, KM and kcat/KM, and the total turnover number (TTN) at 1 mM DMC.

## 3. Controls and artefacts
- Boiled enzyme (95 °C, 10 min) and buffer-only blanks.
- Single-point active-site knockouts: S49A, H75A, D79A, Q52A, Y82F; express and purify
  identically. A genuine catalytic effect requires >=90% loss for S49A/H75A and a
  >=10-fold reduction for the oxyanion-hole variants.
- EDTA (10 mM) and metal analysis (ICP-MS) to exclude trace-metal catalysis.
- Solvent isotope effect: k_H2O/k_D2O (1.5–3.0 expected for a rate-limiting
  proton-transfer/acylation step).
- No activity in the absence of enzyme above the buffer background.

## 4. Polymer assay (application track)
- Poly(bisphenol A carbonate) nanoparticles (20 mg/mL, 100 nm, sonicated) in the same
  buffer; incubate 1–24 h at 25–40 °C with 1–5 uM enzyme.
- Quantify released bisphenol A and phenol by reversed-phase HPLC (C18, 0.1% formic acid/
  acetonitrile gradient, A280) and total organic carbon. Report specific monomer release
  rate (umol min^-1 mg^-1) and % depolymerisation at fixed crystallinity/surface area.
  Do not compare this interfacial rate directly with a homogeneous kcat/KM.

## 5. Falsification criterion
The prediction is falsified if the measured homogeneous **kcat/KM < 10^3 M^-1 s^-1**
under the protocol above, or if the specific activity is not >=10-fold above the matched
S49A/H75A and boiled-enzyme controls.
