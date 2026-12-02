# MAT-0001 testable prediction — Na4Ca4Al7F33 is a sodium-ion conductor of about 1e-6 S/cm, not a superionic one

This card does not claim progress towards the 10 mS/cm target. It states a falsifiable number for a real, already
synthesised compound whose ionic conduction has, to our knowledge, never been measured, so that a laboratory can check
the calculation in one impedance experiment. The supporting calculations and their limits are in the dead-end
submission "sodium crystals with intrinsic vacancies in 4 V-compatible anion classes" by the same author.

## The compound

Na4Ca4Al7F33, COD 1000418, cubic Im-3m, a = 10.781 Å, Z = 2 (Hemon and Courbion, J. Solid State Chem. 84, 153, 1990,
doi:10.1016/0022-4596(90)90194-3). One sodium site, 12d, refined occupancy 0.672(8): 8 Na on 12 equivalent positions
forming a connected three-dimensional net with 4 neighbours at 3.81 Å. Elements Na, Ca, Al, F.

## Basis of the prediction

MACE-OMat-0 (medium) + D3(BJ), 96-atom cell, no DFT check of the barriers:

- 8 of 10 Na/vacancy arrangements lie within 10 meV per Na of each other: the vacancies are disordered, not frozen.
- Nudged elastic band, Na to a neighbouring vacancy: 0.395 eV and 0.343 eV.
- Molecular dynamics: 1 completed hop in 50 ps at 600 K, 2 (forth and back) in 50 ps at 800 K; framework intact, no
  fluorine or calcium diffusion. Three hops are compatible with an effective barrier of 0.40 to 0.45 eV.
- Hop model (4 neighbours, one third of the sites empty, 3.81 Å, attempt frequency of 2 THz assumed, 6.4e21 Na per cm3):
  6e-7 to 5e-6 S/cm at 25 °C.
- Window from Materials Project energies with the phase placed on the hull: 1.04 to 6.26 V versus Na+/Na.

## The card

- **Prediction.** The bulk (grain) sodium-ion conductivity of phase-pure Na4Ca4Al7F33 at 25 °C lies between 1e-7 and
  1e-5 S/cm, with an Arrhenius activation energy between 0.35 and 0.50 eV from 25 to 200 °C, and an electronic
  conductivity at least 100 times smaller than the ionic one.
- **Falsification.** The prediction is refuted if the bulk conductivity at 25 °C is above 3e-5 S/cm or below 3e-8 S/cm,
  or if the activation energy is below 0.30 eV or above 0.55 eV, on a phase-pure pellet at least 90 % dense. (The outer
  bounds are half a decade and 0.05 eV wider than the prediction, to leave room for the grain/grain-boundary separation.)
- **Minimal protocol.** Solid-state synthesis from dried NaF, CaF2 and AlF3 in the molar ratio 4:4:7 in a sealed noble-
  metal tube under inert gas, following the 1990 paper (its conditions were not read by us). Powder X-ray diffraction to
  confirm the Im-3m phase (a ≈ 10.78 Å) and the absence of NaCaAlF6, Na2Ca3Al2F14 and AlF3. Densify to at least 90 %.
  Sputtered gold blocking electrodes; impedance spectroscopy from 1 MHz to 0.1 Hz between 25 and 200 °C under dry argon;
  separate the grain and grain-boundary arcs; DC polarisation for the electronic part.

## What would be learned

If the measurement falls inside the range, a 96-atom machine-learned-potential workflow predicted the conductivity of an
unmeasured fluoride within an order of magnitude. If it falls above, the compound is a better conductor than computed
and the effective barrier of this framework was overestimated; if below, grain boundaries or vacancy ordering at room
temperature dominate. In no case does this card support a claim that MAT-0001 is solved.

## Limits

One potential, one simulation per temperature, three hops, an assumed attempt frequency, no DFT check of the barrier.
The phase may be metastable at room temperature: computed 19.3 meV/atom above the hull, a value that does not decide
(the reference database disagrees with experiment in this system).
