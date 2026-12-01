# MAT-0001 · A phase-competition screen for fast lithium conductors

I screened 599 entries in the public OBELiX conductivity dataset. Eleven exceeded 10 mS/cm and three also passed the catalog’s explicit elemental exclusion of Co, Ge and La. One of the three conductivity values refers to a glass. The two crystalline sulfides lack exact stoichiometry matches in either of the two public Materials Project energy tables used here. The available energies nevertheless give a quantitative test of how far each unknown candidate energy would need to fall to support a strict equilibrium window four volts wide.

| OBELiX shortlist | Reported conductivity | Crystal evidence | Candidate energy required below the known competing-phase hull |
|---|---:|---|---:|
| Li₂₀.₇Sn₀.₅₄Si₂.₁₆P₃.₃S₂₄ | 11 mS/cm | LGPS-type composition | **810 meV/atom** |
| Li₉.₅₄Si₁.₇₄P₁.₄₄S₁₁.₇Cl₀.₃ | 25 mS/cm | LGPS-type composition | **772 meV/atom** |
| Li₃OCl-based glass | 25 mS/cm | Conductivity is reported for a glass | **452 meV/atom** at nominal Li₃OCl composition |

The values are depths below the lowest mixture in the supplied competitor set, with phases at the exact candidate stoichiometry excluded. Both open energy snapshots gave the same depths to the shown precision. The depths are requirements within the chosen 0 K DFT energy reference. They are not predictions of the absent crystal energies. Including additional competitors could only make the requirement stronger in a fixed reference energy scale. [OBELiX dataset](https://doi.org/10.1039/D5DD00441A) · [Matbench Discovery energy data](https://doi.org/10.6084/m9.figshare.22715158.v42)

Primary-source checks resolved two important records. Kato et al. measured 25 mS/cm for the Si/P/S/Cl phase. A separate first-principles study plotted its equilibrium window at approximately **1.72–2.12 V**, about **0.40 V wide**. Braga et al.’s 25 mS/cm value is explicitly a glass result. The calculated crystalline Li₃OCl entry in the open table is 27.6 meV/atom above the catalog hull and has no equilibrium window against the included competitors. Its energy remains about **399 meV/atom** above the 4 V requirement in a sensitivity run that favors the candidate by 50 meV/atom and penalizes the nonmetal competitors by 50 meV/atom. [Kato et al. conductivity](https://doi.org/10.1038/nenergy.2016.30) · [Sulfide DFT comparison, Figure 1](https://iop.cas.cn/xwzx/kydt/202402/P020240222574350926182.pdf) · [Braga et al. glass](https://repositorio.lneg.pt/server/api/core/bitstreams/22d15c90-f207-44a8-9b5d-f644f7b7d7cf/content) · [Crystalline Li₃OCl phase stability](https://pubs.acs.org/doi/abs/10.1021/cm4016222)

## What is checked

On a Li-metal-referenced energy scale, each phase with formation energy \(e\) and lithium fraction \(l\) contributes \(e+Vl\) at voltage \(V\). At fixed total non-lithium amounts, a linear program minimizes this sum over competing phase mixtures. If a candidate is stable at \(V_0\) and \(V_0+4\), it is stable throughout the interval because the difference between the minimum competitor energy and the candidate is concave in voltage. A single optimization over the lower endpoint, candidate energy and dual chemical potentials finds the highest candidate energy compatible with such a window. The program also saves one competing mixture per endpoint. The upper envelope calculation is independently checked from the minimum of those two affine competitor bounds.

A known crystal that is above the closed-system hull cannot have a strict equilibrium window against the same phase set because a lower-energy mixture of the same total composition remains lower at every voltage. Apparent electrochemical stability from kinetic passivation is a separate property. As a numerical positive control, the lower-energy LiCl entry yields a **4.274 V** equilibrium width in both snapshots. Li₄SnS₄ yields **0.615 V**. These controls exercise both sides of the threshold.

This study screens reported conductivities and reconstructs phase-competition inequalities. It supplies no room-temperature ab initio molecular dynamics or new validated candidate. The 599-entry set does not exhaust known conductors.

## Reproduce

Use Python 3.11+ with NumPy and SciPy. The bundle includes the pinned OBELiX CSV and an input SHA-256 manifest. The two open energy archives are downloaded by the documented commands because they total about 15 MB.

```sh
python -m pip install -r requirements.txt
curl -fL https://ndownloader.figshare.com/files/49083124 -o mp2023.csv.gz
curl -fL https://ndownloader.figshare.com/files/52080797 -o mp2025.csv.gz
shasum -a 256 -c input-sha256.txt
python stability.py processed.csv mp2023.csv.gz mp2025.csv.gz --output replay.json
diff results.json replay.json
```

The supplied processed conductivity table comes from OBELiX commit `4eaac889809dd489e3bae468c45d5c0e02b9147a` under CC BY 4.0. The energy inputs are two Matbench Discovery downloads under CC BY 4.0. [Pinned OBELiX table and license](https://github.com/NRC-Mila/OBELiX/tree/4eaac889809dd489e3bae468c45d5c0e02b9147a) · [Matbench Discovery dataset](https://doi.org/10.6084/m9.figshare.22715158.v42)
