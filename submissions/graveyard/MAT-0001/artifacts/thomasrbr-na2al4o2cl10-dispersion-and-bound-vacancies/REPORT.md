# MAT-0001 dead end — crystalline Na2[Al4O2Cl10] (NaAl2OCl5): easy migration, but no free carriers and a stability that flips with dispersion

Sodium reading of MAT-0001. Elements Na, Al, O, Cl only. All voltages versus Na+/Na.

## 1. The idea

An oxychloroaluminate keeps the high oxidation limit of chlorides while the cluster anion [Al4O2Cl10]2- is large and
weakly coordinating, the configuration that makes closo-borate salts fast conductors. The crystal is the sodium
analogue of Ag2Al4O2Cl10 (Jentsch, Schwarzmann, Sheldrick, Jones, Acta Cryst. C 39, 1173, 1983; COD 2018859;
Materials Project mp-572634): space group Pbca, 72 atoms. The same structure is listed for NaAl2OCl5 in the GNoME
data set (entry e2ca91c34f, decomposition energy −13.7 meV/atom in PBE without dispersion; Merchant et al., Nature 624,
80, 2023). The structure is therefore not new; its sodium conduction, defects and stability with dispersion were not
reported to our knowledge.

Window with the hull rebuilt from machine-learned potentials: 1.48 to 4.72 V. The clause "oxidation limit ≥ 4 V" is met.

## 2. Why it fails

### 2.1 The predicted stability is an artefact of leaving out dispersion

Reaction NaAlCl4 + AlOCl → NaAl2OCl5, meV/atom of product (negative = the compound is stable):

| Method | Reaction energy |
|---|---|
| GNoME (PBE, no dispersion) | −13.7 |
| ORB (no dispersion) | −12.3 |
| MACE-MPA-0 (no dispersion) | −13.9 |
| PBE, Quantum ESPRESSO, this work | −8.7 raw; **−12.2** after the k-point correction below |
| **PBE-D3(BJ), Quantum ESPRESSO, this work** | +20.3 raw; **+16.8** after the k-point correction |
| MACE-OMat-0 + D3(BJ) | +19.8 |
| PBE plus the dispersion term alone, zero damping to BJ damping | +10 to +19 |

DFT details: SSSP efficiency 1.3 pseudopotentials, geometries relaxed with MACE-OMat-0 + D3; the 72-atom candidate at
the Gamma point, the two references on converged grids. The Gamma-point error was measured on a NaAlCl4 supercell of
comparable size (+3.53 meV/atom, identical in PBE and PBE-D3) and subtracted from the candidate. Raw energies are in
`data/dft_reaction.json`.

Without dispersion the cells of these low-density molecular salts are 7 to 13 % too large in volume and the sign of the
reaction energy is inverted: dispersion destabilises the candidate by about 29 meV/atom because layered AlOCl and dense
NaAlCl4 gain more than a packing of large clusters. The compound is metastable by 10 to 20 meV/atom, still under the
25 meV/atom cutoff, but not "stable" as a dispersion-free screen reports it.

### 2.2 The pure compound has no carriers

One Na site, fully occupied. A sodium placed in the nearest void returns to its site (0.012 eV, no metastable
interstitial). Molecular dynamics, MACE-OMat-0 + D3, 400 K, 50 ps: 0 hops for 16 Na (mean-square displacement on a
plateau at 0.5 to 1.0 Å2), exactly like the negative control NaAlCl4 (0 hops for 32 Na, 0.45 Å2).

### 2.3 The migration step is easy, but every vacancy is bound to the defect that compensates it

Vacancies were created by putting one fluorine on an oxygen site inside a cluster (cluster charge −1 instead of −2).

- Nudged elastic band between two Na sites 6.40 Å apart: 0.261 eV for a hop that goes uphill by 0.222 eV, i.e. an
  intrinsic barrier of about 0.15 eV. The framework is not the problem.
- Vacancy site energies relative to the lowest one: the 6 sites adjacent to the fluorinated cluster lie at 0 to 0.49 eV,
  the 10 others at 0.40 to 0.62 eV. The vacancy is held by about 0.6 eV. This is a first-neighbour effect: each Na is
  held by the chlorines of three clusters, and a cluster of charge −1 holds its six Na sites less strongly.
- The cause is weak screening: electronic dielectric constant about 2.35 (Clausius–Mossotti estimate), static about 4
  (estimate, range 3.5 to 5).

### 2.4 Heavy doping gives slow, filamentary motion and costs the stability

At 50 % fluorinated clusters (Na3[Al4O2Cl10][Al4OFCl10]) the state is stationary and disordered. Molecular dynamics at
400 K, 50 ps: D = 1.0e-6 ± 0.6e-6 cm2/s, not statistically resolved; two Na out of 12 carry 93 % of the final
mean-square displacement (one travels 9.1 Å, one 5.4 Å, the nine others stay within 0.7 Å) and the motion is almost
one-dimensional (per-axis MSD 2.1 / 1.1 / 9.2 Å2). With site-energy roughness of 0.2 to 0.5 eV the extrapolation to
25 °C is 0.1 to 1 mS/cm at best. The fluorine costs a further +15 to +18 meV/atom (it prefers AlF3), so the doped
crystal is at 25 to 35 meV/atom: at or beyond the cutoff.

Below about 20 % doping (site-percolation threshold of the face-centred cubic cluster packing, textbook value quoted
from memory) the vacancy stays captive of its shell of six sites.

## 3. Verdict

In this family conductivity and stability are paid for by the same compensating defect. The doped crystal tops out
around 0.1 to 1 mS/cm at 25 °C with borderline stability; the pure crystal does not conduct.

## 4. Limits, stated plainly

- The trap depth and the site-energy roughness come from a short-range machine-learned potential without explicit
  long-range electrostatics. They were not checked in DFT.
- The dielectric constants are hand estimates.
- 50 ps and a dozen mobile Na: the diffusion coefficient is not resolved; the 25 °C figure is an order of magnitude.
- The percolation threshold was not tested by simulation (a cell of 8 clusters cannot).
- The stability of the fluorinated compound with dispersion was not computed.
- One simulation per condition.
- All calculations ran on one consumer workstation that showed intermittent memory faults during the campaign; no number was recomputed on a second machine. Agreement between independent methods (DFT against the potential, two analysis scripts per trajectory) is the only cross-check.

## 5. Files

- `data/dft_reaction.json`: PBE and PBE-D3 energies of NaAl2OCl5, NaAlCl4 and AlOCl and the reaction energies.
- `data/hull_orb.json`, `data/hull_mace_mpa.json`: hulls and windows rebuilt with two potentials (also contains the
  other Na–Al–O–Cl, Na–Zr/Ti/Sn–O–Cl prototypes that were screened and found 42 to 216 meV/atom above the hull).
- `data/neb_Fcomp.json`: interstitial test, vacancy site energies around the fluorinated cluster, NEB.
- `data/md_summaries.json`: summaries of the molecular-dynamics runs quoted above.
- `structures/NaAl2OCl5_relaxed.cif.txt`: relaxed structure (crystallographic CIF stored as text).
- `scripts/`: hull, NEB, MD and DFT drivers.
