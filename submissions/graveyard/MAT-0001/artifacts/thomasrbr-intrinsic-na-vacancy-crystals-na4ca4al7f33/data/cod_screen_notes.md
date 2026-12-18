# COD screen for intrinsic sodium vacancies — method and counts

Source: Crystallography Open Database (public). Scripts: `scripts/cod_na_desordre.py`, `scripts/cod_detail.py`
(queries and occupancy parsing), `scripts/goulot.py` (bottleneck descriptor).

## Filter

1. Entries containing Na and at least one of F, Cl, S (first pass), without carbon.
2. Elements restricted to an "abundant" list (Na, K, Mg, Ca, Al, Si, P, S, Se, O, N, C, F, Cl, Br, I, H, Fe, Mo, Ti, Zr,
   Zn, Sn); rare earths, Ta, Nb, Hf, Ga, In, Ge, Co, Ni, Sb, W, Bi, Te, B and Li excluded.
3. A Na site with refined occupancy below 1.
4. Manual reading of each remaining record: real vacancy, as opposed to mixed Na/K occupancy or a split position.
5. Anion class compatible with an oxidation limit of 4 V versus Na+/Na (grand-potential window from Materials Project
   energies, artefact entries excluded).

## Counts

| Pass | Entries | In allowed elements | Partial Na | Real Na vacancies | Kept |
|---|---|---|---|---|---|
| Na + (F, Cl or S), no carbon | 1 528 | 699 | 281 | 5 among the 189 halides and sulfates | Na4Ca4Al7F33 (COD 1000418) |
| Oxides with acidic polyanions and oxyhalides | — | — | 28 | 12 | none: fluorophosphates, sodalites, zeolites fail the window; no Al, Zr or Ti oxychloride with partial Na |
| Fluorides and chlorides of K (472), Rb (253), Ag (124) | 849 | 242 | 12 | K2ZrF6 (high-temperature cubic form), three KxFeF3 bronzes, a Sn(II) chloride, a Chevrel phase | none |
| Phosphates, nitrates, selenates | 883 | 352 | — | 80 | none; Na7Mg4.5(P2O7)4 has a window of 1.83–3.74 V |

Control: in sulfides the same filter recovers high-temperature Na3PS4 and plastic Na2PS3.

## Bottleneck descriptor

Free radius at the narrowest point of the best curved path between two neighbouring Na sites = distance to the nearest
anion minus its ionic radius; points closer than 2.4 Å to a framework cation are forbidden. Values on measured or
database structures (Å): beta-alumina 1.06; NASICON 0.91; Na4Ca4Al7F33 0.76; Na2Zr3OF12 0.74; Na3SbS4 0.70; cubic
Na3PS4 0.66; Na2ZrF6, cubic Na3SO4F, Na6MgF8 0.58–0.60; ordered Na3SO4Cl 0.54; NaF 0.46; NaCl 0.40; NaAlCl4 0.37.
On relaxed structures the scale shifts down (Na4Ca4Al7F33: 0.64); the calibration against NEB barriers in this framework
is 0.64 Å ↔ 0.34–0.40 eV, 0.68 Å (+2 % dilation) ↔ 0.21–0.31 eV, 0.72 Å (+4 %) ↔ 0.15–0.22 eV. The descriptor is local
and static: it sorts candidates within one anion hardness class, it does not predict a barrier.

## Limits

COD coverage of inorganic halides is thin and its main server was intermittently unreachable (a mirror was used for the
last pass). ICSD was not accessible. Occupancies are those of the deposited refinements.
