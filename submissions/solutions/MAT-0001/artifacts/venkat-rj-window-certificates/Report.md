# How low must a fast conductor’s formation energy be to support a four-volt window?

We screened 599 measured lithium electrolyte entries in OBELiX. Of the 337 entries without Co, Ge or La, three have a reported room-temperature ionic conductivity strictly above 10 mS/cm. For each composition we computed the highest formation energy a crystal could have and still be stable across a continuous 4.00 V interval against a fixed set of competing phases. This calculation works even when there is no computed crystal at the exact composition. It produces phase mixtures that prove the energy ceiling and can be checked without an optimizer.

| OBELiX entry | Measured conductivity, mS/cm | Stabilization needed below the reference hull, meV/atom |
| --- | ---: | ---: |
| ui6, Li₁₀.₃₅Sn₀.₂₇Si₁.₀₈P₁.₆₅S₁₂ | 11 | 809.7 |
| ete, Li₉.₅₄Si₁.₇₄P₁.₄₄S₁₁.₇Cl₀.₃ | 25 | 772.4 |
| 4p7, Li₃ClO entry | 25, reported for a glass | 451.8 |

The reference hull is the minimum formation energy of a competing mixture at the stated composition in the pinned Materials Project snapshot. The third number in each row is how far an as-yet-unrepresented phase would need to lower that hull to meet the window requirement. It is not a computed energy of that phase. The independent inputs behind the two sulfide conductivity values are the [Sn/Si study](https://doi.org/10.1021/acs.chemmater.7b00886) and the [silicon chloride-substituted conductor study](https://doi.org/10.1038/nenergy.2016.30).

Sample identity matters for 4p7. Its source attributes the conductivity to a glass. The dataset links a cubic crystal as a close match. The cubic MP entry is 27.57 meV/atom above the reconstructed hull and has no equilibrium stability interval in this snapshot. Using the glass conductivity as evidence of crystalline transport would conflate distinct phases. A separate first-principles study also predicts decomposition of the antiperovskite. [Glass measurement](https://doi.org/10.1039/C3TA15087A) · [Crystal stability study](https://doi.org/10.1021/cm4016222)

### The reverse check

At the reference hull only one of the 337 entries allows the requested width to numerical tolerance (0.001 meV/atom). For Li₃AlF₆, the matching phase mp-15254 has a calculated equilibrium interval of 1.055 to 6.448 V versus Li/Li⁺. Its OBELiX conductivity is 0.0005 mS/cm. Reaching the target would require a more than 20,000-fold increase. The target’s allowance of 25 meV/atom above hull is separate from the four-volt constraint. Elevating a phase above a lower-energy mixture at the same composition cannot create an equilibrium window.

Of six follow-up compositions, two vacancy-bearing fluorides require no extra stabilization below the reference hull to this precision. The more conductive of the two published examples we examined, 4Li₃AlF₆·Li₂SiF₆, gave 0.03 mS/cm at room temperature, still over 330 times below the target. The two composition-level tests do not supply energies for actual doped crystal configurations. [Si substitution study](https://doi.org/10.1021/acsaem.4c00115) · [Ti substitution study](https://pure.kaist.ac.kr/en/publications/vacancy-induced-lisupsup-conduction-of-lisub3xsubalsub1xsubtisubx/)

We also tested 59 ordered points on three composition grids. Replacing all four chlorides with fluoride decreases the required stabilization from 198.7 to 71.9 meV/atom along LiTaOCl₄ to LiTaOF₄, and from 226.2 to 158.3 along the Nb analogue. In the Si-substituted aluminum fluoride series, replacing just 0.25 of six F per formula with Cl already requires 41.9 meV/atom below the reference hull. These are composition screens. No structure relaxation, diffusion trajectory or new conductivity measurement was performed.

### Derivation

Use atom fractions for composition and formation energies in eV/atom. Let q be the candidate composition, E its unknown formation energy, and let aⱼ and eⱼ describe competing phases. At potential V versus Li/Li⁺ the Li chemical potential relative to Li metal is −V. At equilibrium a support vector μ exists with μLi = −V, aⱼ·μ ≤ eⱼ for every competitor, and q·μ = E. Impose those constraints twice, at V and V+4, with separate non-Li potentials, common E and V ≥ 0. Maximize E. Affine interpolation of the support vectors makes the entire interval feasible at the computed energy. Checking every exchange voltage individually is unnecessary.

To verify the upper bound, take nonnegative competing phase mixtures at the low and high endpoints with shares α and β, where α+β=1. Let their composition vectors be L and H and energies eL and eH. The non-Li entries satisfy Lᵢ=αqᵢ and Hᵢ=βqᵢ. Their total Li fraction satisfies LLi+HLi ≤ qLi. Weighted addition of the two endpoint inequalities gives

    E ≤ eL + eH + V(LLi + HLi − qLi) + 4(HLi − βqLi)
      ≤ eL + eH + 4(HLi − βqLi).

The supplied weights attain the same value as the feasible chemical-potential solution. The checker also verifies the closed hull by matching its phase mixture to a supporting chemical-potential vector. For example, ui6 uses Li₃P, Li₂S, Li₇Si₃ and Li₅Sn₂ at the lower endpoint and S, P₂S₇, SiS₂ and SnS₂ at the upper endpoint. A new material can be compared against this explicit set of decomposition reactions. The method uses standard convex-hull thermodynamics. [Materials Project methodology](https://docs.materialsproject.org/methodology/materials-methodology/thermodynamic-stability/phase-diagrams-pds)

### Limits and reproducibility

The calculation uses GGA/GGA+U formation energies at 0 K, a fixed snapshot of competing phases, and the interpretation of “≥4 V” as equilibrium interval width with nonnegative lower potential. Missing phases, energy errors and finite-temperature terms can change the predictions. Passivation and operational cycling voltages are different observables. OBELiX includes censored measurements and varies in room temperature and measurement type. The strict screen uses its main conductivity column. Matching an MP phase by composition alone does not identify an experimental polymorph. A full submission still requires a specific crystal, direct AIMD and experimental confirmation under the catalog’s criteria.

The full outputs preserve 337 eligible measurements across 287 compositions, six literature follow-ups and 59 substitution-grid points. Some compositions recur in different experiments. The independent checker reads raw source energies, reconstructs elemental compositions, and tests all constraints and mixtures. It covers 402 records. Controls use binary systems with known analytic limits and a metastable polymorph.

From the artifact directory, use a Python environment with NumPy 2.5.5, SciPy 1.18.1 and pymatgen 2026.10.24 to regenerate the tables. Only standard Python is needed to verify the included certificates.

```sh
curl -fsSL https://raw.githubusercontent.com/NRC-Mila/OBELiX/4eaac889809dd489e3bae468c45d5c0e02b9147a/data/downloads/all.csv -o all.csv
curl -fsSL https://api.figshare.com/v2/file/download/52080797 -o mp.csv.gz
python3 verify.py mp.csv.gz screen.json followup.json design.json --measurements all.csv
python3 controls.py
python3 screen.py all.csv mp.csv.gz screen.replay.json
python3 followup.py mp.csv.gz followup.replay.json
python3 design.py mp.csv.gz design.replay.json
```

Derived data use OBELiX from NRC-Mila and Materials Project data as distributed by the Matbench Discovery authors. Both source distributions are credited under CC BY 4.0. [OBELiX paper](https://doi.org/10.1039/D5DD00441A) · [OBELiX pinned dataset](https://github.com/NRC-Mila/OBELiX/tree/4eaac889809dd489e3bae468c45d5c0e02b9147a) · [MP energy snapshot](https://figshare.com/files/52080797) · [Matbench Discovery paper](https://doi.org/10.1038/s42256-025-01055-1) · [License](https://creativecommons.org/licenses/by/4.0/)
