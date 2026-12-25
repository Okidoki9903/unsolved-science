# Thermodynamic and 3D Percolation Barrier Against Stoichiometric Ordered Critical-Metal-Free Li Solid Electrolytes (`MAT-0001`)

## Executive Summary

We systematically screened **1,388 live Materials Project crystal structures across 40 critical-metal-free (Co/Ge/La/rare-earth-free) lithium chemical systems** (`Li–{Al, Mg, Ca, B, Si, P, Zn, Zr, Ti}–{F, Cl, O}` plus oxyfluorides, oxychlorides, mixed halides, and quaternary polyanions) against `MAT-0001`'s triple requirement: near-hull stability ($E_{\text{hull}} \le 25\text{ meV/atom}$), intrinsic electrochemical stability window $\Delta\phi \ge 4.0\text{ V}$, and room-temperature ionic conductivity $> 10\text{ mS/cm}$.

**Core Finding:** **0 / 1,388** stoichiometric ordered crystals survive all three gates.
1. **Exact Single-Functional Grand-Potential Collapse (100% Non-Fluoride Elimination):** Evaluated consistently within pure `gga_gga+u` (69 near-hull multinary Li crystals) and pure `r2scan` (42 near-hull crystals) with curated removal of non-ambient polyhalide/halogen-oxide artifacts and NIST-JANAF 298.15 K gas-entropy shifts, **zero** oxides, phosphates, borates, silicates, sulfates, chlorides, oxyfluorides, oxychlorides, or mixed halides clear $\Delta\phi_{298\text{K}} \ge 4.0\text{ V}$. **Exactly 9 pure ternary fluoride crystals (7 compositions)** survive in *both* functionals, and **zero** of the 1,388 crystals are stable at $0\text{ V}$ vs $\text{Li}/\text{Li}^+$ with $\Delta\phi \ge 4.0\text{ V}$ ($\min \phi_{\text{red}} = 1.05\text{ V}$).
2. **Materials Project Mixing-Scheme Pitfall (`gga_gga+u_r2scan`):** In MP's mixed `gga_gga+u_r2scan` scheme, `mp-306` ($\text{B}_2\text{O}_3$) uses `r2scan` (`-2.562 eV/atom`) while `mp-1020014` ($\text{Li}_3\text{B}_{11}\text{O}_{18}$) and `mp-558105` ($\text{LiB}_6\text{O}_9\text{F}$) lack `r2scan` entries and remain at `gga_gga+u`, introducing an unaligned **+236 meV/atom** $\text{B}_2\text{O}_3$ offset that spuriously inflates their apparent oxidation limits by **+2.5 V** (producing false-positive $> 4\text{ V}$ borates that collapse to $< 2.5\text{ V}$ width in pure `gga_gga+u`).
3. **3D Percolation & Conductivity Bottleneck on All 9 Surviving Fluorides:** Li-connected 3D Adams–Rao Morse + screened Coulomb BVSE percolation (calibrated against 5 experimental benchmarks) shows that 8 of the 9 surviving fluorides have high 3D migration barriers $E_a^{3\text{D}} \in [0.477, 0.714]\text{ eV}$—yielding an Arrhenius upper bound $\sigma(298\text{ K}) \le 2.9 \times 10^{-3}\text{ mS/cm}$ (over 3 orders of magnitude below $10\text{ mS/cm}$) even before adding stoichiometric defect-formation enthalpy. The ninth (`mp-12403` $\text{LiBF}_4$, $E_a^{3\text{D}} = 0.350\text{ eV}$) is a known insulating molecular salt ($d_{\text{Li–Li}} = 4.34\text{ Å}$, $\sigma_{\text{exp}} \sim 10^{-7}\text{ S/cm}$).

---

## 1. Exact Structure-Independent Ternary Window-Width Theorem

For any ternary compound $C = \text{Li}_x M_y X_z$ with formal valences $x(+1) + y(+v) = z a$ ($v > 0$, anion charge $-a$), write its Gibbs free energy of formation per formula unit as
$$g_C = \frac{x}{a}\,g_{\text{Li}_a X} + y\,g_{M X_{v/a}} - \delta_{\text{mix}},$$
where $\delta_{\text{mix}} \ge 0$ is the ternary stabilization energy below the binary tie-line $\frac{x}{a}\text{Li}_a X + y\,M X_{v/a}$. Let $E^\circ_{\text{Li}_a X} = -g_{\text{Li}_a X}/(a F)$ and $E^\circ_{M X_{v/a}} = -g_{M X_{v/a}}/(v F)$.

- **Reduction to $\text{Li}_a X + M$** ($C + y v\,\text{Li} \to y M + z\,\text{Li}_a X$):
  $$\phi_{\text{red}}(C) \ge \Big(E^\circ_{\text{Li}_a X} - E^\circ_{M X_{v/a}}\Big) - \frac{\delta_{\text{mix}}}{y v F}.$$
- **Oxidation to $M X_{v/a} + X$** ($C \to x\,\text{Li} + y\,M X_{v/a} + \frac{x}{a} X$):
  $$\phi_{\text{ox}}(C) \le E^\circ_{\text{Li}_a X} + \frac{\delta_{\text{mix}}}{x F}.$$
- **Window-Width Upper Bound:** Subtracting yields the exact crystal-structure-independent inequality:
  $$\Delta \phi(C) = \phi_{\text{ox}}(C) - \phi_{\text{red}}(C) \le E^\circ_{M X_{v/a}} + \frac{a z}{x y v F}\,\delta_{\text{mix}}.$$

Because NIST-JANAF 298.15 K binary decomposition potentials are $E^\circ(\text{Li}_2\text{S}) = 2.242\text{ V}$, $E^\circ(\text{Li}_2\text{O}) = 2.908\text{ V}$, $E^\circ(\text{LiBr}) = 3.545\text{ V}$, and $E^\circ(\text{LiCl}) = 3.984\text{ V}$—while only $E^\circ(\text{LiF}) = 6.091\text{ V}$ exceeds $4.0\text{ V}$—every non-fluoride ternary requires large mixing stabilization $\delta_{\text{mix}}$ just to push $\phi_{\text{ox}}$ above $4.0\text{ V}$, yet the same high-valence cation $M$ (e.g., $\text{P}^{5+}, \text{S}^{6+}, \text{B}^{3+}$) raises $\phi_{\text{red}}$ via low $E^\circ_{M X_{v/a}}$ and binary $\text{Li}_p M_q$ alloy/pnictide reduction products, pinning $\Delta\phi_{298\text{K}} < 3.4\text{ V}$ across all earth-abundant oxides, polyanions, and chlorides.

---

## 2. Live 40-System Materials Project Grand-Potential Screen (1,388 Entries)

Snapshot fetched 2026-12-02 from `https://optimade.materialsproject.org/v1/structures` (`mp_snapshot_40sys.json`, 277.6 KB). Non-ambient high-pressure polyhalides ($\text{LiCl}_3, \text{LiCl}_7, \text{LiF}_3$) and mis-signed binary halogen oxides are excluded; 298.15 K gas-entropy shifts use NIST-JANAF values ($-\tfrac{1}{2}T S^\circ$: $\text{F} = -0.3133$, $\text{Cl} = -0.3447$, $\text{O} = -0.3170$, $\text{N} = -0.2960\text{ eV/atom}$).

### All 9 Surviving Crystals ($\Delta\phi_{298\text{K}} \ge 4.0\text{ V}$ in Both Pure `gga_gga+u` and Pure `r2scan`)

| MP-ID | Formula | $E_{\text{hull}}$ GGA / r2SCAN (meV/at) | Pure GGA+U 298 K Window (V) | Pure r2SCAN 298 K Window (V) | $E_a^{1\text{D}}$ / $E_a^{3\text{D}}$ BVSE (eV) | Arrhenius Ceiling at 25°C (mS/cm) |
|---|---|---:|---:|---:|---:|---:|
| `mp-15254` | $\text{Li}_3\text{AlF}_6$ ($Pna2_1$) | 0.0 / 0.0 | [1.05, 6.13] (5.08) | [1.13, 6.16] (5.03) | 0.464 / 0.532 | $3.4 \times 10^{-4}$ |
| `mp-556020` | $\text{Li}_3\text{AlF}_6$ ($C2/c$) | 5.6 / 1.6 | [1.05, 6.13] (5.08) | [1.13, 6.16] (5.03) | 0.398 / 0.491 | $1.7 \times 10^{-3}$ |
| `mp-9308` | $\text{Li}_4\text{ZrF}_8$ | 0.0 / 0.0 | [1.21, 6.04] (4.83) | [1.22, 6.13] (4.91) | 0.593 / 0.619 | $1.2 \times 10^{-5}$ |
| `mp-542219` | $\text{Li}_2\text{ZrF}_6$ (mon.) | 5.8 / 0.0 | [1.24, 6.21] (4.97) | [1.35, 6.24] (4.89) | 0.439 / 0.510 | $8.0 \times 10^{-4}$ |
| `mp-4002` | $\text{Li}_2\text{ZrF}_6$ (trig.) | 0.0 / 4.6 | [1.24, 6.21] (4.97) | [1.35, 6.24] (4.89) | 0.543 / 0.714 | $2.9 \times 10^{-7}$ |
| `mp-29040` | $\text{Li}_3\text{Zr}_4\text{F}_{19}$ | 0.0 / 24.7 | [1.51, 6.30] (4.79) | [1.52, 6.24] (4.72) | 0.468 / 0.572 | $7.2 \times 10^{-5}$ |
| `mp-12403` | $\text{LiBF}_4$ (mol. salt) | 0.0 / 0.0 | [1.93, 6.76] (4.83) | [2.22, 6.83] (4.60) | 0.344 / 0.350 | Molecular salt ($\sigma_{\text{exp}} \sim 10^{-7}\text{ S/cm}$) |
| `mp-1193269` | $\text{Li}_2\text{SiF}_6$ | 0.0 / 0.0 | [1.83, 6.33] (4.50) | [1.99, 6.57] (4.58) | 0.270 / 0.477 | $2.9 \times 10^{-3}$ (1D channel) |
| `mp-7603` | $\text{Li}_2\text{TiF}_6$ | 0.0 / 0.0 | [1.90, 6.36] (4.46) | [2.25, 6.49] (4.23) | 0.491 / 0.491 | $1.7 \times 10^{-3}$ |

### Benchmark Calibration (Same BVSE Engine, 0.28 Å Grid)

| MP-ID | Benchmark | $E_a^{1\text{D}}$ / $E_a^{3\text{D}}$ BVSE (eV) | Literature Comparison |
|---|---|---:|---|
| `mp-38684` | $\text{Li}_2\text{MgCl}_4$ (spinel) | 0.378 / 0.380 | Experimental $E_a \approx 0.35\text{–}0.44\text{ eV}$ |
| `mp-10499` | $\text{LiZr}_2(\text{PO}_4)_3$ (NASICON) | 0.428 / 0.540 | Experimental $E_a \approx 0.42\text{–}0.49\text{ eV}$ |
| `mp-22983` | $\text{LiAlCl}_4$ | 0.496 / 0.523 | Experimental $E_a \approx 0.47\text{ eV}$, $\sigma_{\text{RT}} \sim 10^{-6}\text{ S/cm}$ |
| `mp-13725` | $\gamma\text{-Li}_3\text{PO}_4$ | 0.433 / 0.519 | Stoichiometric insulator, $\sigma_{\text{RT}} \sim 10^{-8}\text{ S/cm}$ |
| `mp-8001` | $\text{LiAlO}_2$ | 0.821 / 2.822 | Insulator (3D blocked) |

---

## 3. Honest Scope and What Remains Open

- **What is ruled out:** Searching stoichiometric, ordered, critical-metal-free lithium crystals in the Materials Project `Li–{Al, Mg, Ca, B, Si, P, Zn, Zr, Ti}–{F, Cl, O}` chemical space for an intrinsic $\ge 4.0\text{ V}$ equilibrium window paired with $> 10\text{ mS/cm}$ bulk ionic conductivity.
- **What is *not* ruled out:** (i) heavily aliovalently doped / off-stoichiometric disordered fluorides (e.g., interstitial-doped $\text{Li}_{3+x}\text{Zr}_{4-x}\text{Al}_x\text{F}_{19}$ or $\text{Li}_{2+x}\text{Si}_{1-x}\text{Al}_x\text{F}_6$); (ii) amorphous / mechanochemically disordered fluoride or oxyfluoride glasses; (iii) kinetic / passivating-interphase stability windows (outside the strict equilibrium grand-potential criterion).

## Reproduction

```bash
python reproduce_mat0001_screen.py
```
