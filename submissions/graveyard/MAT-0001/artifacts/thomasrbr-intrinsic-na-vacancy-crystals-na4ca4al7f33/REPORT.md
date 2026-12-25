# MAT-0001 dead end — sodium crystals with intrinsic vacancies in 4 V-compatible anion classes: one real compound, and it is too slow

Sodium reading of MAT-0001. All voltages versus Na+/Na.

## 1. The idea

Two earlier dead ends of ours had the same cause: fully occupied Na sites, hence no carriers, and vacancies created by
doping stay bound to their compensator. The remedy would be a crystal in which a single Na site is partially occupied
by composition, with no compensating defect. Computed databases (Materials Project, GNoME, Alexandria) contain ordered
structures only, so the search was made in measured structures.

## 2. The search

Crystallography Open Database, entries containing Na and restricted to anion classes compatible with a 4 V oxidation
limit (fluorides, chlorides, sulfates; then phosphates, nitrates, selenates and oxyhalides as a control), abundant
elements only. The filter keeps structures in which a Na site has a refined occupancy below 1 that is a real vacancy
(not Na/K mixing and not a split position).

| Pass | Entries | With partial Na | With real Na vacancies | Kept |
|---|---|---|---|---|
| Na + (F, Cl or S), no carbon | 1 528 | 281 | 5 among 189 halides and sulfates | **Na4Ca4Al7F33** |
| Oxides with acidic polyanions, oxyhalides | — | 28 | 12 (fluorophosphates, sodalites, zeolites: classes that fail the window) | none |
| Fluorides and chlorides of K, Rb, Ag with a partial cation site (parent frameworks) | 849 | 12 | K2ZrF6 high-temperature form, KxFeF3 bronzes, a Sn(II) chloride, a Chevrel phase | none |
| Phosphates, nitrates, selenates | 883 | — | 80 (the only pyrophosphate without a redox metal, Na7Mg4.5(P2O7)4, has a window of 1.83–3.74 V) | none |

Control: the same filter applied to sulfides recovers high-temperature Na3PS4 and plastic Na2PS3.
Limit: COD coverage of inorganic halides is thin; ICSD was not accessible. "Nothing in COD" is not "nothing exists".

## 3. Na4Ca4Al7F33

Real compound: COD 1000418, cubic Im-3m, a = 10.781 Å, Z = 2 (Hemon and Courbion, J. Solid State Chem. 84, 153, 1990,
doi:10.1016/0022-4596(90)90194-3; crystallographic record read, article not read). A framework of corner-sharing AlF6
octahedra with Ca; one Na site, 12d (1/4, 0, 1/2), **refined occupancy 0.672(8)**: 8 Na on 12 equivalent positions,
each with 4 neighbours at 3.81 Å, a connected three-dimensional net (the tetrahedral sites of a body-centred packing).
No conductivity measurement was found in four literature searches.

Calculations: MACE-OMat-0 (medium) + D3(BJ), 96-atom cell.

| Quantity | Value |
|---|---|
| Energy of 10 Na/vacancy and central-fluorine arrangements | 8 within 10 meV per Na of each other; clustered vacancies +93 meV per Na: real disorder |
| Relaxed volume | 1 266 to 1 281 Å3 (measured: 1 253 Å3) |
| Energy above hull, all 95 Na–Ca–Al–F phases of Materials Project | 19.3 meV/atom, towards NaCaAlF6 + AlF3 — **not conclusive**: in this system Materials Project puts NaCaAlF6 on the hull whereas experiment gives Na2Ca3Al2F14 as the phase stable below 745 °C (Zaitseva and Yakimov, J. Solid State Chem. 182, 2246, 2009, abstract) |
| Window (Materials Project energies, phase placed on the hull) | 1.04 to 6.26 V |
| NEB, Na to a neighbouring vacancy, two hops | 0.395 eV and 0.343 eV |
| MD 600 K, 50 ps | 1 completed hop (3.7 Å), collective displacement follows the tracer |
| MD 800 K, 50 ps | 2 completed hops by the same ion, forth and back; no net transport |
| Framework in MD | intact: Ca and Al immobile, Al–F bond length constant, no fluorine diffusion |

Three hops in 100 ps over two temperatures are compatible with an effective barrier of 0.40 to 0.45 eV (hop model:
4 neighbours, one third of the sites empty, attempt frequency of 2 THz assumed). With 6.4e21 Na per cm3 this gives
**6e-7 to 5e-6 S/cm at 25 °C**, three to four orders of magnitude below the target; the target would need about 0.20 eV.

The automatic summary line of the 600 K run prints "sigma = 10.1 mS/cm, UNRESOLVED": a slope fitted on a single hop, at
600 K. It means nothing and must not be cited.

## 4. The lever, and why it cannot be pulled

| Change | Lattice parameter | NEB barriers (same two hops) |
|---|---|---|
| None | 10.837 Å | 0.395 / 0.343 eV |
| Uniform dilation +2 %, positions relaxed | — | 0.311 / 0.209 eV |
| Uniform dilation +4 % | — | 0.220 / 0.154 eV |
| MD in the +4 % cell, 600 K, 50 ps | — | 5 completed hops (1 without dilation): effective barrier 0.27 to 0.30 eV, i.e. 0.2 to 0.7 mS/cm at best |
| Ca → Sr (filler cation) | +0.46 % | **0.606 / 0.790 eV**: Sr takes 8 fluorines and pulls them into the Na passage |
| Al → Fe (octahedral cation) | +3.08 % | 0.336 / 0.187 eV |
| Al → Cr | +2.60 % | 0.322 / 0.238 eV |

- The barrier falls by about 0.045 eV per percent of lattice parameter. In dynamics the effective barrier is 0.05 to
  0.08 eV above the NEB value, both at the relaxed volume and in the dilated cell.
- The octahedral cation sets the size of the framework and opens the passage; the filler cation closes it. A reasoning
  on ionic radii without relaxation predicted the opposite for strontium.
- Reaching 0.20 eV in dynamics needs about +6 % dilation. No substitution gives more than +3.1 %. The iron compound is
  a cathode (reduction from 3.26 V); the chromium compound has a window of 2.43 to 4.76 V (oxidation limit above 4 V,
  width 2.3 V) and an estimated 1e-5 to 1e-4 S/cm.
- Reserves: Fe3+ and Cr3+ are high-spin ions and the potential has no explicit spin; M–F distances are probably
  0.02 to 0.04 Å too long.

## 5. The computed candidate that looked similar: NASICON-type Na2Mg2(SO4)3

Materials Project mp-2714819, 114 atoms, 12 Na for 24 sites of identical environment, a single connected sublattice
with 4 neighbours per site; 3 to 5 meV/atom above the hull in Materials Project (11.6 with the potential). The real
phase exists only by quenching (Trussov et al., J. Solid State Chem. 272, 157, 2019, abstract only).

| Quantity | Value |
|---|---|
| Other Na arrangements, relative to the Materials Project order | +83, +102, +121, +140 (full inversion), +162, +310 meV per Na: **ordered vacancies** |
| NEB of three occupied → empty hops (3.24, 3.62, 4.20 Å) | 0.487, 0.519, 0.603 eV; the cost is a site-energy difference (monotonic climb), not a saddle |
| Oxidation limit | 4.125 V with Materials Project energies, 3.957 V with the potential |

"Half-empty sites" read from the geometry of a computed, ordered structure is not partial occupancy: the arrangements
must be close in energy. They are for Na4Ca4Al7F33, whose partial occupancy is measured; they are not here.

## 6. Verdict

In the anion classes compatible with a 4 V oxidation limit, the only measured sodium compound with intrinsic vacancies
that we could find conducts at about 1e-6 S/cm in our calculations, and no accessible substitution brings it within
a factor of ten of the target. The route "intrinsic partial occupancy" is closed for MAT-0001 within COD.

## 7. Limits

- One machine-learned potential; no DFT check of any barrier in this family.
- One simulation per condition; three and five hops are small numbers.
- Attempt frequency assumed; conductivities are orders of magnitude.
- The hull distance of Na4Ca4Al7F33 is not decided (see table). Synthesis conditions unknown to us.
- COD only.
- All calculations ran on one consumer workstation that showed intermittent memory faults during the campaign; no number was recomputed on a second machine. Agreement between independent methods (DFT against the potential, two analysis scripts per trajectory) is the only cross-check.

## 8. Files

- `data/na4ca_configs.json`, `data/na4ca_neb.json`, `data/na4ca_lever.json`: arrangements, barriers, dilation and substitutions.
- `data/hull_mace_omat_d3.json`: hull entries (the first value for Na4Ca4Al7F33 is the collapsed-F2 artefact, annotated, with the corrected 19.3).
- `data/nasicon_configs.json`, `data/nasicon_neb.json`: Na2Mg2(SO4)3.
- `data/md_summaries.json`: MD summaries (see the warning on automatic "sigma" lines).
- `data/cod_screen_notes.md`: counts and method of the COD screen.
- `structures/*.cif.txt`: relaxed structures (crystallographic CIF stored as text).
- `scripts/`: configuration builder, NEB and dilation drivers, octahedral substitution, NASICON screen, MD driver, site-occupancy analysis, bottleneck descriptor.
