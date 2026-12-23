# MAT-0001 dead end — stoichiometric Na3SO4Cl: the published superionic conduction is not reproduced

Sodium reading of MAT-0001. Elements Na, S, O, Cl only. All voltages versus Na+/Na.

## 1. The claim that was tested

Guan et al., "Data-Driven Theoretical Design of Anion Cluster-Based Sodium Antiperovskite Superionic Conductors",
ACS Appl. Mater. Interfaces 16, 70665 (2024), doi:10.1021/acsami.4c16856 (main text read in full; supporting information
not read): stoichiometric Na3SO4Cl, no defect introduced, E_hull = 0, 9.38 mS/cm at room temperature, activation energy
0.162 eV; their machine-learned potential gives a sodium diffusion coefficient of 7.07e-8 cm2/s directly at 300 K; the
mechanism described is a concerted migration of one to three neighbouring Na coupled to sulfate rotation.

A chloride-plus-sulfate compound made of four abundant elements would be the natural sodium candidate for MAT-0001:
both anions are compatible with a high oxidation limit.

## 2. What was found

**The published value is not reproduced, and we cannot explain the difference.** This is not a refutation of the paper:
we ran no ab initio dynamics and did not read its supporting information.

### 2.1 Dynamics: no sodium hop in eight conditions

MACE-OMat-0 (medium) + D3(BJ) unless stated; Langevin NVT, 2 fs time step; positions saved every 0.1 ps; hops counted
on 1 ps block averages (nearest-site assignment, and a 1.9 Å displacement threshold); the collective displacement
|sum of Na displacements|^2 / N is reported next to the tracer mean-square displacement.

| Condition | Atoms (Na) | T | Length | Completed Na hops | Remark |
|---|---|---|---|---|---|
| Lowest-energy sulfate order (P4/nmm) | 72 (24) | 600 K | 100 ps | 0 | sulfates jump between equivalent orientations, order kept apart from one 10 ps episode |
| Same, cell dilated by 3.2 % in volume | 72 (24) | 600 K | 50 ps | 0 | order kept |
| Same order | 72 (24) | 900 K | 50 ps | 0 | sulfates rotate freely, solid intact, no step in potential energy |
| Same order | 72 (24) | 1100 K | 30 ps | 0 | solid intact |
| All sulfates parallel, 139.2 Å3 per formula unit (the volume implied by the paper's numbers) | 72 (24) | 600 K | 50 ps | 0 | parallel alignment lost within 5 ps; potential energy drops by about 15 meV/atom |
| One Na vacancy compensated by Mg on a Na site | 71 (22) | 600 K | 50 ps | 0 | two attempts reach the midpoint and fall back |
| Lowest-energy order, second potential (MACE-MPA-0 + D3) | 72 (24) | 600 K | 50 ps | 0 | chlorine rearranges (0.64 Å2), no effect on Na |
| Disordered sulfates, larger cell | 243 (81) | 600 K | 50 ps | 0 | a few excursions past the midpoint, one of them concerted between two neighbouring Na for 3 ps; none comes within 1.74 Å of the neighbouring site |

Upper bounds from zero events (Poisson, 95 %, uncorrelated 3.6 Å hops): D < 2.0e-7 cm2/s at 600 K (at least 3 216 Na·ps),
< 5.4e-7 at 900 K, < 9e-7 at 1100 K. The paper's room-temperature value and activation energy imply about 1.5e-6,
4.4e-6 and 6.4e-6 cm2/s at these temperatures. The collective displacement of sodium stays at the vibrational level
(0.01 to 0.17 Å2) in every run.

Every trajectory was analysed twice, by two independently written scripts. The length of a rigid bond (S–O) was checked
across every restart.

### 2.2 Energetics: the two defect-free routes we could build cost about 1.5 eV in DFT

| Quantity | MACE-OMat-0 + D3 | DFT (PBE-D3(BJ), Gamma point, 72 atoms) |
|---|---|---|
| Frenkel pair, Na interstitial far from its vacancy | 1.556 eV | 1.486 eV |
| Na placed in the nearest void (2.12 Å from its site) | returns to its site, 0.006 eV | — |
| Concerted exchange, ring of three Na on one face of a Na6Cl octahedron (NEB converged with MACE) | 1.631 eV | 1.479 eV at the top image; 1.282 eV on the two neighbouring images (MACE 1.424) — single points on the MACE path |
| Direct exchange of two neighbouring Na (two rotation planes; NEB not converged in 300 steps) | ≤ 2.16 eV and ≤ 4.78 eV (upper bounds of these paths) | not done |
| Schottky pair (NaCl removed) | 1.83 eV (neighbours), 2.15 eV (far apart) | not done |

A 1.5 eV Frenkel pair corresponds to about 1e-13 defects per site at 300 K. The potential overestimates DFT by 5 to 10 %
on these two events; it is not at fault for them. A DFT maximum on a fixed path is an upper bound for that path only: a
completely different path, not imagined here, is not excluded.

With a vacancy present, the energy of a Na site depends on the tilt of the four neighbouring sulfates (0 to 0.6 eV,
unrelated to the distance to the compensating Mg). No trapping energy can be quoted.

### 2.3 Stability: metastable, not on the hull

Reaction NaCl + Na2SO4 (thenardite, mp-4770) → Na3SO4Cl, meV/atom, DFT with a k-point grid on MACE-relaxed geometries:

| Structure | PBE | PBE-D3(BJ) | MACE-OMat-0 + D3 |
|---|---|---|---|
| Lowest sulfate order found, P4/nmm, 18 atoms | +19.5 | +22.2 | +20.7 |
| Cubic cell with all sulfates parallel, 9 atoms | +60.5 | +70.5 | +74.7 |

The ordered structure (two sulfate orientations in a checkerboard, a = b = 7.198 Å, c = 5.131 Å, 132.9 Å3 per formula
unit) was reached from two independent starting points out of nine. It is below the 25 meV/atom cutoff of MAT-0001 but
not at zero. The 9-atom cubic cell with one sulfate orientation is 4.7 % larger in volume and 48 meV/atom higher
(PBE-D3). Our inference, not a statement of the paper: this is probably the structure it used, because its search treats
each cluster as one "element", relaxes with a 7×7×7 k-point grid (a cell of about 5 Å), and because its diffusion
coefficient and conductivity imply 140 to 141 Å3 per formula unit, against 139.2 for this cell here.

DFT settings: Quantum ESPRESSO, SSSP efficiency 1.3 pseudopotentials, PBE and PBE-D3(BJ); k-point grid ceil(15 Å / L)
for the hull, Gamma point for the 72-atom defect cells.

Oxidation limit with Materials Project energies: 4.14 V (oxygen evolution to Na2S2O7 + NaCl + ½ O2). The margin is
smaller than the gas-entropy term (about 0.16 V) and than the spread between energy sources (0.17 V on another sulfate):
the 4 V clause is not decided for this compound, and is probably missed in free energy.

### 2.4 Evidence that does not depend on our potential

- The real parent Na3SO4F (kogarkoite) is measured at 2.0e-8 S/cm at room temperature, and 3.8e-6 S/cm at best once
  doped with magnesium (Wang et al., ACS Omega 9, 13051, 2024, doi:10.1021/acsomega.3c09500, read in full). A different
  compound: an indication, not a proof. The paper under test gives no value for this fluoride.
- The same potential applied to kogarkoite (216 atoms, 600 K, 50 ps) gives reorienting sulfates and no Na hop among
  72 ions: consistent with the measurement.
- The widest passage between two neighbouring Na sites leaves a free radius of 0.54 Å, the value of an ordinary salt
  (NaF 0.46, NASICON 0.91, beta-alumina 1.06 with the same descriptor).

## 3. Explanations of the discrepancy that were tested and failed

1. Volume overestimated by a dispersion-free calculation: the paper includes dispersion in its structural DFT (not
   established for its dynamics or its potential), and our cells dilated by 3.2 % and 4.7 % do not conduct.
2. Extrapolation from a hot conducting regime: nothing diffuses at 900 K or 1100 K, and their potential diffuses at 300 K.
3. Vacancies moving at the pace of sulfate reorientation: the vacancy does not leave its site in 50 ps.
4. The dilated parallel-sulfate structure: a plausible identification of their structure (implied volume 140 to 141 Å3
   per formula unit against 139.2 here), but it does not conduct either.

What remains possible: (a) the events seen in their ab initio dynamics at 700–900 K follow a path we did not build;
(b) a setting given in their supporting information; (c) the conversion of a tracer diffusion coefficient into a
conductivity. Their two numbers follow from each other through the Nernst–Einstein relation with a Haven ratio of 1; if
the mechanism is a closed exchange between identical ions in a fully occupied lattice it carries no charge. The main
text does not say how the conductivity was computed, so this objection is probable, not demonstrated.

## 4. Why this is a dead end for MAT-0001

Stoichiometric Na3SO4Cl has no carriers (1.5 eV per defect pair), its sulfate rotation does not move sodium, it is
22 meV/atom above the hull, and its oxidation limit is at the threshold. Creating vacancies by doping is closed by
measurement for the fluoride parent and by analogy only for the chloride.

## 5. Limits

- One potential family for the dynamics (MACE-OMat-0 for all conditions, MACE-MPA-0 for one). No ab initio dynamics.
- 72-atom cells (one of 243 atoms), 30 to 100 ps: a very slow conduction would escape us; 9.38 mS/cm would not.
- One simulation per condition.
- All calculations ran on one consumer workstation that showed intermittent memory faults during the campaign; no number was recomputed on a second machine. Agreement between independent methods (DFT against the potential, two analysis scripts per trajectory) is the only cross-check.
- DFT checks are single points on MACE geometries, not relaxations or NEB in DFT. No zero-point or entropy terms.
- The hull compares to NaCl + Na2SO4 only; a longer-period sulfate order could be lower.
- The supporting information of the paper was not read: we do not know its cell size or how it computes conductivity.

## 6. Files

- `data/exchange.json`, `data/frenkel.json`, `data/dft_check.json`: defect and exchange energies, NEB profiles, DFT single points.
- `data/dft_hull.json`: DFT and MACE energies of the four phases and the reaction energies.
- `data/orientation_energies.json`: energies and volumes of the sulfate orders tried.
- `data/vacancy_landscape.json`: site energies of the Na vacancy with a Mg compensator.
- `data/md_summaries.json`: one summary per trajectory as written by the MD driver. The automatic "sigma" lines of these
  summaries are slopes fitted on vibrational noise when there is no hop and must not be cited.
- `structures/*.cif.txt`: ground-state and parallel-sulfate structures, Frenkel configuration, top image of the ring path
  (crystallographic CIF, stored as text because the repository's CIF checker expects macromolecular files).
- `scripts/`: the MD driver, the NEB and DFT drivers, and the two independent analysis scripts.
- Trajectories (several MB each) are kept by the author and available on request.
