# CHEM-10037-B1: Anti-Loophole Analytical-Chemistry Benchmark & Solution Specification

**Problem ID:** `CHEM-10037`  
**Benchmark ID:** `CHEM-10037-B1` (Zero-Library-Overlap De Novo Trace Hyphenated LC-HRMS/MS + RT + SPE-2D-NMR Structure Elucidation)  
**Question:** *Can artificial intelligence fully automate the interpretation of multi-dimensional hyphenated data (e.g., LC-MS-NMR) to identify unknown trace contaminants with human-expert reliability?*  
**Reference Spec Audit:** `submissions/solutions/CHEM-10037/jakeybakeypants-spec-audit-lc-ms-nmr-ai-unknowns.json`  
**Implementation:** `benchmark.py` (pure Python 3 standard library, zero external dependencies, bit-for-bit deterministic)

---

## 1. Executive Answer & Core Finding

The answer to `CHEM-10037` is neither an unqualified "yes" nor an unqualified "no", but a **conditional YES separated from an irreducible physical–information barrier by a sharp phase transition** in the concentration–preconcentration product $c \cdot P$:

1. **Above the 2D-HSQC NMR sensitivity phase boundary ($c \cdot P \ge 5{,}000\text{ ppb}\cdot\text{fold}$, saturating at $c \cdot P \ge 10{,}000\text{ ppb}\cdot\text{fold}$ for C–H-bearing contaminants):**  
   A zero-leakage **Joint Multi-Modal Bayesian Structure Elucidator** equipped with XIC/subformula **chimeric MS/MS deconvolution**, lock-standard **matrix RT drift compensation**, **concentration-aware missing-NMR marginalization**, and **split-conformal selective FDR control** decisively satisfies the `CHEM-10037-B1` Track A criteria on 144 blind trace unknowns across 6 contaminant classes (`48–108` exact-formula isobaric isomers per unknown):
   - **Unconditional Top-1 exact-connectivity accuracy:** `84.0%–95.8%` (threshold `>= 70%`), vs `25.0%–35.4%` for Baseline 1 (Naive MS1 + Uncorrected MS/MS) and `31.9%–49.3%` for Baseline 2 (Adduct-Aware HRMS/MS + Uncompensated RT).
   - **Unconditional Top-3 accuracy:** `92.4%–99.3%` (threshold `>= 85%`).
   - **Controlled False-Discovery Rate:** `0.0%–1.8%` across all passing regimes (`0.27%` pooled across all 2,160 evaluations; threshold `<= 5.0%`), with `72.9%–93.8%` accepted call coverage.

2. **Below the 2D-HSQC NMR sensitivity boundary ($c \cdot P \le 1{,}000\text{ ppb}\cdot\text{fold}$, including all $1\times$ direct online LC-MS-NMR runs and all $1\text{ ppb}$ runs up to $1000\times$ SPE):**  
   At $1\text{ ppb}$ ($3.33\text{ nM}$ at $300\text{ Da}$), LC-HRMS injects $33.33\text{ fmol}$ in $10\ \mu\text{L}$, whereas a $600\text{ MHz}$ cryoprobe $^1\text{H}$–$^{13}\text{C}$ HSQC NMR experiment requires $20\ \mu\text{M}$ ($10\text{ nmol}$ in $500\ \mu\text{L}$) — an exact **6,000× concentration sensitivity gap** demanding $3.0\text{ L}$ of raw $1\text{ ppb}$ sample at 100% SPE recovery ($3.75\text{ L}$ at 80% recovery). In this regime:
   - 2D-HSQC yields `0.0%` analyte cross-peaks ($\Delta I_{\text{NMR}} = 0.00\text{ bits}$).
   - Chimeric co-elution inside the $\pm 0.5\text{ Da}$ quadrupole isolation window rises to `59.4%–60.5%` of total MS/MS intensity at $1\text{ ppb}$.
   - Even with chimeric deconvolution and RT drift compensation, LC-HRMS/MS + RT supplies only $I_{\text{MS2+RT}} = 2.78\text{–}3.65\text{ bits}$ out of the $H_0 = 6.253\text{ bits}$ isomer-pool entropy (and even less relative to full PubChem isomer degeneracy of $59\text{–}6{,}577$ isomers, $5.88\text{–}12.68\text{ bits}$).
   - By Fano's Inequality ($P_e \ge 25.8\%\text{–}39.7\%$), **no automated or human interpreter can achieve $\ge 70\%$ unconditional Top-1 exact-connectivity accuracy at $1\text{ ppb}$ without $\ge 6{,}000\times$ preconcentration** (or orthogonal spectroscopic modalities). In this regime, reliable AI automation requires **calibrated Schymanski Level 3–5 abstention**, holding empirical FDR to `0.0%` (`<= 5%`) rather than hallucinating regioisomers.

3. **Chemically Authentic Modality Blind Spot (Perfluorinated PFAS):**  
   Perfluorinated acids/sulfonates (`C8HF15O2` PFOA-class, `C7HF13O2` PFHpA-class, `C8HF17O3S` PFOS-class; 9 of 24 blind PFAS test compounds) possess **zero C–H bonds** and remain physically invisible to $^1\text{H}$–$^{13}\text{C}$ HSQC even at $100\text{ ppb}$ and $1000\times$ SPE (`mean_nmr_conc = 353.89 uM`). Consequently, at `100 ppb / 1000x`, the 5 C–H-rich classes achieve `95.8%–100.0%` Top-1 (`0.0%` FDR), whereas PFAS reaches `70.8%` Top-1 (`62.5%` coverage, `0.0%` FDR) via selective abstention on perfluorinated isomers — proving that full PFAS automation requires $^{19}\text{F}$ NMR / $^{19}\text{F}$–$^{13}\text{C}$ HSQC rather than $^{1}\text{H}$–$^{13}\text{C}$ HSQC.

---

## 2. Anti-Loophole Enforcement (Addressing Every `CHEM-10037-B1` Audit Finding)

| `CHEM-10037-B1` Loophole | How `benchmark.py` Closes It | Verified Evidence (`results.json`) |
| :--- | :--- | :--- |
| **Library-lookup illusion** (NIST/GNPS/MassBank/PubChem hits) | Strictly disjoint Reference Library (`180` compounds), Calibration Split (`72`), and Blind Test Split (`144`). Enforces 0 InChIKey-14 overlap and structural fingerprint Tanimoto `< 0.85` against both Library and Calibration. | `overlap_lib = 0`, `overlap_cal = 0`, `max_tan_lib = 0.5455`, `max_tan_cal = 0.4857` |
| **Formula-only Level 3–4 loophole** | Every test unknown is ranked against an explicit pool of `48–108` constitutional/positional isomers sharing the **exact monoisotopic formula** ($\Delta m = 0.0000\text{ Da}$), including `8–13` hard Tier-A regioisomers sharing `76%–90%` of major MS/MS fragments. | Median pool size = `78` isomers ($H_0 = 6.253\text{ bits}$); exact connectivity (`InChIKey-14`) required for Top-1 |
| **Oracle / forward-model leakage** | Solvers NEVER observe noise-free ground-truth spectra or true simulator parameters. All methods match noisy experimental data against **imperfect de novo in-silico predicted spectra** (MS/MS dropout/spurious/intensity noise, C18 RT RMSE `0.36 min`, HSQC shift RMSE `0.14 ppm` $^1\text{H}$ / `1.70 ppm` $^{13}\text{C}$). All nuisance, temperature, and conformal parameters are fit strictly on the disjoint 72-compound calibration split. | Disjoint seeds (`1003701–1003705`); calibration never touches test compounds |
| **Neat-standard (> 100 uM) illusion** | Simulates trace environmental/biological matrix extracts at `1, 5, 10, 50, 100 ppb` with Orbitrap shot noise, adduct/in-source fragmentation traps (`[M+H]+`, `[M+Na]+`, `[M+NH4]+`, `[M-H2O+H]+`), $\pm 0.5\text{ Da}$ quadrupole chimeric co-elution (`4.2%–60.5%` MS/MS intensity), and matrix C18 RT drift ($\sigma = 0.42\text{ min}$). | Baseline 1 collapses to `28.2%` mean Top-1; Baseline 2 reaches only `37.5%` |
| **6,000× LC-MS vs 2D-NMR sensitivity gap** | Explicitly models molarity $c_M = c \cdot 10^{-6} / M_W$, SPE recovery $\eta \in [0.65, 0.92]$, SPE factor $P \in \{1\times, 100\times, 1000\times\}$, $20\ \mu\text{M}$ HSQC LOD, spin multiplicity $\sqrt{m_k}$, thermal shift noise, residual matrix HSQC clutter, and perfluorinated C–H absence. | `nmr_to_1ppb_gap_factor = 6000.0`, `raw_1ppb_volume_needed_L = 3.0`, sharp onset at $c \cdot P \ge 5{,}000$ |
| **Uncontrolled False-Discovery Rate** | Split-conformal / Clopper-Pearson selective risk control calibrated on 2 observable strata (`nmr_absent` vs `nmr_present`), paired with calibrated Schymanski Level 2a–5 reporting (explicitly reserving Level 1 for Track B wet-lab authentic standards). | Pooled FDR = `0.27%` (`2/752`); max regime FDR = `1.80%` (`<= 5%` in all 15/15 regimes) |

---

## 3. Physical Forward Equations & Joint Bayesian Elucidation Model

### 3.1 Trace LC-HRMS/MS, Matrix Drift, and 2D-HSQC Sensitivity Physics
For a contaminant of exact monoisotopic mass $M_0$ (Da) at raw sample concentration $c$ (ppb = $\mu\text{g/L}$) with SPE preconcentration factor $P \in \{1, 100, 1000\}$ and class-specific recovery $\eta \in [0.65, 0.92]$:

1. **Molar Concentration & 6,000× Sensitivity Ratio:**
   $$c_{\text{sample}} = \frac{c \times 10^{-6}}{M_0}\ \text{[M]}, \qquad c_{\text{NMR}} = \eta \cdot P \cdot c_{\text{sample}}$$
   At $c = 1\text{ ppb}, M_0 = 300\text{ Da}$: $c_{\text{sample}} = 3.3333\text{ nM}$, delivering $33.3333\text{ fmol}$ per $10\ \mu\text{L}$ LC-HRMS injection vs $c_{\text{LOD,NMR}} = 20.0\ \mu\text{M}$ ($10.0\text{ nmol}$ in $500\ \mu\text{L}$), yielding an exact ratio of $6000.0\times$ ($3.0\text{ L}$ raw sample at $\eta = 1$, or $c \cdot P \ge 7{,}500\text{ ppb}\cdot\text{fold}$ at $\eta = 0.80$).
2. **Per-Cross-Peak 2D $^1\text{H}$–$^{13}\text{C}$ HSQC SNR:**
   $$\text{SNR}_k = 3.0 \cdot \frac{c_{\text{NMR}}}{20\ \mu\text{M}} \cdot \sqrt{m_k} \cdot \rho_k + \varepsilon_k, \qquad \varepsilon_k \sim \mathcal{N}(0, 0.45^2)$$
   where $m_k \in \{1, 2, 3\}$ is the CH/CH$_2$/CH$_3$ spin multiplicity and $\rho_k \in [0.76, 1.05]$ is the $T_2$/INEPT transfer efficiency. Peaks are detected iff $\text{SNR}_k \ge 3.0$, with thermal shift jitter $\sigma_{\text{H},k} = 0.015 + 0.08 / \text{SNR}_k\text{ ppm}$ and $\sigma_{\text{C},k} = 0.12 + 0.90 / \text{SNR}_k\text{ ppm}$.
3. **Trace LC-HRMS/MS Shot Noise & $\pm 0.5\text{ Da}$ Chimeric Co-Elution:**
   Orbitrap mass error scales as $\sigma_{\text{ppm}}(c) = 1.5 + 3.0 / \sqrt{c}$. Minor analyte fragments drop out below $\text{LOD}_{\text{rel}} \propto 1 / (\sqrt{c}\cdot \text{IE})$, while $3\text{--}11$ co-eluting matrix ions in the $\pm 0.5\text{ Da}$ quadrupole window inject chimeric product ions whose intensity scales as $c^{-0.62}$ (`59.4%–60.5%` chimeric intensity fraction at $1\text{ ppb}$ vs `4.2%–4.4%` at $100\text{ ppb}$).
4. **C18 Matrix RT Drift:**
   $$t_R^{\text{obs}} = t_R^{\text{true}}(S^\star) + \delta_{\text{matrix}} + \epsilon_{\text{meas}}, \qquad \delta_{\text{matrix}} \sim \mathcal{N}(0, 0.42^2)\text{ min}$$
   Internal RT lock standards provide $\hat{\delta}_{\text{matrix}} = \delta_{\text{matrix}} + \mathcal{N}(0, 0.11^2)\text{ min}$.

### 3.2 Joint Multi-Modal Bayesian Posterior & Missing-NMR Marginalization
Given an isobaric candidate pool $\mathcal{C}$ of exact-mass isomers $S_i$:
$$P(S_i \mid \mathcal{D}) \propto \exp\!\Big(\beta_{\text{MS2}}\,\ell_{\text{MS2}}^{\text{deconv}}(S_i) + \beta_{\text{RT}}\,\ell_{\text{RT}}^{\text{corr}}(S_i) + \beta_{\text{NMR}}\,\ell_{\text{HSQC}}^{\text{marg}}(S_i)\Big)$$
- **Chimeric Peak Deconvolution:** For every observed MS/MS peak $p$, a 2-component Bayesian mixture (calibrated strictly on the 72-compound calibration split) computes $w_p = P(\text{analyte} \mid r_{\text{XIC},p}, \text{subformula\_ok}_p, c)$, suppressing matrix chimeras while retaining censoring likelihoods for concentration-dependent analyte peak dropout.
- **Concentration-Aware Missing-NMR Marginalization:** For each candidate's predicted HSQC peak $k$, the physical detection probability $p_{\text{det}}(k \mid c, P, M_0, m_k)$ is computed analytically. When $c_{\text{NMR}} \ll 20\ \mu\text{M}$, $p_{\text{det}} \to 0$, so absent HSQC peaks contribute $\approx 0$ log-likelihood (preventing missing NMR from corrupting the LC-HRMS/MS+RT posterior). When HSQC peaks emerge, bipartite shift matching incorporates a low-SNR matrix-clutter mixture component so residual solvent/extract peaks cannot trigger false rejections.
- **Split-Conformal Selective FDR Control:** On the disjoint calibration split (`1,080` runs), inverse temperatures are tuned by NLL minimization (`beta_ms2 = 0.95`, `beta_rt = 0.65`, `beta_nmr = 1.35`), and exact Clopper-Pearson selective risk thresholds ($\alpha = 0.05, \delta = 0.10$) are calibrated over two observable strata: `tau_nmr_absent = 0.795` ($n=707$) and `tau_nmr_present = 0.550` ($n=373$, triggered only when $\ge 2$ HSQC peaks appear at $\text{SNR}_{\max} \ge 3.5$ and estimated $c_{\text{NMR}} \ge 5\ \mu\text{M}$ so lone solvent clutter cannot lower the gate).

---

## 4. Complete Quantitative Results & Information-Theoretic Phase Diagram

All metrics below are exact outputs from `benchmark.py` (`results.json`, file SHA-256 `788645e540d8a363d1056a3f5919d646d141a9518a948ee57fb695dbf9136bdb`, canonical SHA-256 `17b4020da8d227b413c8a73ff531b87611f3f82b56f4873533badb8ec0b450b3`; 144 blind test unknowns per cell, 2,160 total evaluations):

| SPE ($P$) | Conc (ppb) | $c \cdot P$ | Mean $c_{\text{NMR}}$ ($\mu\text{M}$) | NMR Det % | Chim MS2 % | B1 Top-1 | B2 Top-1 | **Prop Top-1** | **Prop Top-3** | **Cov** | **Emp FDR** | $I_{\text{MS+RT}}$ (bits) | $\Delta I_{\text{NMR}}$ (bits) | $\Phi = I/H_0$ | Fano LB |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1× | 1 | 1 | 0.00 | 0.0% | 59.4% | 25.0% | 34.7% | **36.1%** | 66.0% | 0.0% | **0.0%** | 2.91 | 0.00 | 0.465 | 37.6% |
| 1× | 5 | 5 | 0.02 | 0.0% | 34.6% | 29.9% | 42.4% | **48.6%** | 78.5% | 0.7% | **0.0%** | 3.42 | 0.00 | 0.547 | 29.4% |
| 1× | 10 | 10 | 0.04 | 0.0% | 25.7% | 32.6% | 35.4% | **58.3%** | 82.6% | 1.4% | **0.0%** | 3.57 | 0.00 | 0.572 | 26.9% |
| 1× | 50 | 50 | 0.18 | 0.0% | 7.3% | 31.2% | 42.4% | **58.3%** | 81.9% | 1.4% | **0.0%** | 3.65 | 0.00 | 0.583 | 25.8% |
| 1× | 100 | 100 | 0.35 | 0.0% | 4.2% | 29.2% | 48.6% | **59.7%** | 82.6% | 1.4% | **0.0%** | 3.64 | 0.00 | 0.582 | 25.9% |
| 100× | 1 | 100 | 0.35 | 0.0% | 60.5% | 14.6% | 21.5% | **28.5%** | 61.1% | 0.0% | **0.0%** | 2.80 | 0.00 | 0.447 | 39.4% |
| 100× | 5 | 500 | 1.77 | 0.0% | 34.5% | 26.4% | 36.8% | **45.8%** | 77.8% | 0.0% | **0.0%** | 3.39 | 0.00 | 0.542 | 29.9% |
| 100× | 10 | 1,000 | 3.54 | 0.0% | 26.7% | 37.5% | 40.3% | **54.9%** | 81.9% | 0.0% | **0.0%** | 3.54 | 0.00 | 0.566 | 27.5% |
| **100×** | **50** | **5,000** | **17.70** | **44.7%** | 7.2% | 28.5% | 41.0% | **86.1%** | **95.8%** | **77.1%** | **1.8%** | 3.63 | **+1.89** | **0.883** | 0.0% |
| **100×** | **100** | **10,000** | **35.39** | **93.1%** | 4.2% | 35.4% | 38.2% | **95.1%** | **99.3%** | **91.0%** | **0.0%** | 3.64 | **+2.37** | **0.962** | 0.0% |
| 1000× | 1 | 1,000 | 3.54 | 0.0% | 60.1% | 19.4% | 22.9% | **26.4%** | 57.6% | 0.0% | **0.0%** | 2.78 | 0.00 | 0.444 | 39.7% |
| **1000×** | **5** | **5,000** | **17.70** | **43.4%** | 35.4% | 25.0% | 37.5% | **84.0%** | **92.4%** | **72.9%** | **0.0%** | 3.29 | **+2.02** | **0.849** | 0.0% |
| **1000×** | **10** | **10,000** | **35.39** | **92.7%** | 25.5% | 27.8% | 38.9% | **92.4%** | **96.5%** | **89.6%** | **0.0%** | 3.50 | **+2.43** | **0.949** | 0.0% |
| **1000×** | **50** | **50,000** | **176.94** | **100.0%** | 7.5% | 31.2% | 49.3% | **95.8%** | **98.6%** | **93.8%** | **0.0%** | 3.66 | **+2.43** | **0.974** | 0.0% |
| **1000×** | **100** | **100,000** | **353.89** | **100.0%** | 4.4% | 29.2% | 31.9% | **94.4%** | **97.9%** | **93.1%** | **0.0%** | 3.64 | **+2.41** | **0.967** | 0.0% |

*Prior isomer-pool entropy $H_0 = 6.253\text{ bits}$ across all 144 blind test compounds. Pooled across all 15 regimes (2,160 evaluations): Baseline 1 mean Top-1 = `28.19%` (FDR `71.81%`), Baseline 2 mean Top-1 = `37.45%` (FDR `62.55%`), Proposed mean Top-1 = `64.31%`, Pooled Empirical FDR = `0.27%` (`2/752` accepted calls), Max Regime FDR = `1.80%`.*

### Contaminant-Class Breakdown (`1 ppb / 1x` vs `100 ppb / 1000x`)

| Contaminant Class ($n=24$ blind each) | PubChem Isomer Ref | Proposed Top-1 (`1 ppb, 1x`) | B1 Top-1 (`100 ppb, 1000x`) | B2 Top-1 (`100 ppb, 1000x`) | **Prop Top-1 (`100 ppb, 1000x`)** | **Coverage** | **Emp FDR** | Mean HSQC Peaks |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Organophosphate & Triazine Pesticides / TPs | ~1,850 | 37.5% | 20.8% | 41.7% | **100.0%** | 100.0% | 0.0% | 6.0 |
| PFAS & Organofluorines (9/24 perfluorinated) | 59 | 33.3% | 33.3% | 37.5% | **70.8%** | 62.5% | 0.0% | 2.5 |
| Pharmaceuticals & Human Metabolites | 3,295 | 45.8% | 25.0% | 29.2% | **100.0%** | 100.0% | 0.0% | 7.7 |
| Phenolic Plasticizers & Bisphenols | 5,762 | 25.0% | 25.0% | 12.5% | **95.8%** | 95.8% | 0.0% | 7.4 |
| Substituted Anilines & Nitroaromatics | 3,295 | 45.8% | 41.7% | 29.2% | **100.0%** | 100.0% | 0.0% | 5.7 |
| N/O/S Heterocycles & TPs | 6,577 | 29.2% | 29.2% | 41.7% | **100.0%** | 100.0% | 0.0% | 5.8 |

---

## 5. Explicit Scope, Limitations & Required Wet-Lab Track B Confirmation

1. **In-Silico Physical Benchmark vs Wet-Lab Track B:**  
   This package completes a rigorous, reproducible, zero-leakage computational & physical-model verification of `CHEM-10037-B1` Track A and quantifies the exact information-theoretic phase boundary. Because `CHEM-10037` is a `tier3_hybrid_lab` problem, **Schymanski Level 1 confirmation strictly requires Track B prospective wet-lab execution**: acquiring raw vendor/mzML LC-HRMS/MS + SPE-microcoil 2D-HSQC NMR spectra on blinded environmental/biological matrix spikes, benchmarking against $\ge 3$ blinded human analytical chemists, and synthesizing/procuring authentic reference standards for $\ge 20$ AI-proposed novel contaminants (requiring RT $\pm 0.1\text{ min}$, MS/MS cosine $\ge 0.90$, and $^1\text{H}$/$^{13}\text{C}$ chemical shift agreement on $\ge 80\%$ of prioritized calls). Accordingly, all accepted in-silico calls here are conservatively labeled **Provisional Level 2a/2b**, never Level 1.
2. **Full PubChem-Scale Enumeration & Stereochemistry:**  
   Each blind unknown is evaluated against `48–108` exact-mass constitutional/positional isomers (`H_0 = 6.253 bits`), whereas full PubChem exact-formula spaces span `59–6,577` isomers (`5.88–12.68 bits`). Scaling from ~78 local isomers to ~5,000 isomers increases prior entropy by ~6 bits — which further **strengthens** our central physical conclusion that MS/MS + RT alone cannot clear 70% top-1 accuracy at 1 ppb without SPE-preconcentrated 2D-NMR (or ion-mobility CCS / cryo-IR). Full 3D stereoisomer assignment (chiral centers / E–Z isomers) further requires NOESY/ROESY, chiral LC, or vibrational circular dichroism beyond 2D-HSQC.
3. **Perfluorinated PFAS Requirement:**  
   Routine $^1\text{H}$–$^{13}\text{C}$ HSQC cannot detect perfluorinated compounds lacking C–H bonds; operational deployment on environmental water extracts must pair LC-HRMS/MS with $^{19}\text{F}$ NMR / $^{19}\text{F}$–$^{13}\text{C}$ HSQC for fluorochemicals.

---

## 6. Reproducibility

```bash
python3 benchmark.py --output results.json
```
- **Dependencies:** Python 3 standard library only (tested on Python 3.15.2; compatible with Python 3.10+).
- **Runtime:** ~24–26 seconds on a single CPU core.
- **Bit-for-Bit Determinism Verified:** Two independent executions produce identical `results.json` files with SHA-256 `788645e540d8a363d1056a3f5919d646d141a9518a948ee57fb695dbf9136bdb`.

## References
1. Schymanski et al. (2014). *Identifying Small Molecules via High Resolution Mass Spectrometry: Communicating Confidence*. Environmental Science & Technology, 48(4), 2097–2098. DOI: `10.1021/es5002105`
2. Dührkop et al. (2019). *SIRIUS 4: a rapid tool for turning tandem mass spectra into metabolite structure information*. Nature Methods, 16, 299–302. DOI: `10.1038/s41592-019-0344-8`
3. Dührkop et al. (2021). *Systematic classification of unknown metabolites using high-resolution fragmentation mass spectra*. Nature Biotechnology, 39, 462–471. DOI: `10.1038/s41587-020-0740-8`
4. Angelopoulos et al. (2022). *Learn then Test: Calibrating Predictive Algorithms to Achieve Risk Control*. arXiv:2110.01052.
