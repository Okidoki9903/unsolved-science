# What does the Tully monster’s eye chemistry distinguish?

The fossil *Tullimonstrum gregarium* has an uncertain position in the animal family tree. Rogers and colleagues measured the elemental composition of two specimens’ eyespots and the copper absorption spectrum of one. We recovered their plotted spectra from their archived measurements. Their main *Tullimonstrum* peak reproduces to 0.01 electronvolt. **The arrow indicating a subsidiary feature points to 8983.72 eV, while the article places the feature at 8987.8–8990.2 eV.** Both public copies of the figure show the discrepancy. [Original paper, Figure 4c](https://doi.org/10.1098/rspb.2019.1649) · [Dryad measurements](https://doi.org/10.5061/dryad.c5c7601) · [Second public copy](https://www.osti.gov/servlets/purl/1604749)

The chemistry supports two different observations. Across the calibrated 8970–9010 eV window, the single *Tullimonstrum* spectrum is closer to the available vertebrate references. In a separate comparison of elemental amounts, every measured *Tullimonstrum* region differs substantially from both sampled Mazon Creek vertebrate eyes, even after an arbitrary change in total concentration. These observations constrain interpretations of the preserved material. Neither provides a reliable taxonomic assignment for the animal.

![Calibrated copper spectra and four-element discrepancies for two Tullimonstrum eyespots](results/fossil-eye-chemistry.png)

## Reconstructing the published figure

The workbook gives 220 energy readings, eight normalized traces, and one energy shift for each trace. We calibrated the vector coordinates of Figure 4c from its four numbered ticks. Fitting the archived curves to their printed counterparts used one vertical scale and offset per curve. The recovered horizontal shifts were within 0.015 eV of the archived shifts for all eight curves, including the copper foil control. At the archived shifts, the largest root-mean-square difference was 0.14% of the corresponding curve’s plotted vertical range. The independent fossil squid ink trace cited by the authors comes from another study and has no column in the workbook. [Deposited workbook](https://zenodo.org/records/5022405) · [Figure reconstruction and residuals](results/figure-registration.json)

For specimen CKGM F 6426 the workbook’s local peak at 8997.1582 eV, adjusted by −2.77 eV, falls at **8994.3882 eV**. The article reports 8994.38 eV. On the author’s PDF the black triangle tip falls at 8983.721 eV. On the separately encoded US Department of Energy copy it falls at 8983.703 eV. Even the rightmost edge of the triangle reaches only 8985.73 eV. The squid retinal-layer and scleral arrow tips are within 0.24 eV of their corresponding textual positions, and the *Keuppia* arrow falls inside its reported interval. The horizontal discrepancy therefore has a specific location within the figure. The archived normalized curve remains available for either reading. [Authors’ PDF](https://mariamcnamara.wordpress.com/wp-content/uploads/2021/07/467ca-rogers_et_al_2019_proc_b_tullimonstrum.pdf) · [Second published copy](https://www.osti.gov/servlets/purl/1604749)

## Can the archived spectrum distinguish the comparison groups?

For each energy interval we model each comparison group by all convex mixtures of its archived spectra. A single set of nonnegative weights summing to one applies across the entire interval. The vertebrate group comprises the fossil fishes *Knightia* and an unidentified tetraodontiform, and the living lamprey *Petromyzon*. The cephalopod group comprises fossil *Keuppia* and two tissues from the living squid *Loligo*. The archived data identify one *Tullimonstrum* target spectrum. Restricting the cephalopod group to the melanized samples gives a separate sensitivity result. [Original experimental sample descriptions](https://doi.org/10.1098/rspb.2019.1649)

Distance is the root-mean-square difference in normalized absorption, weighted equally per electronvolt. Curves are linearly interpolated on the union of their calibrated knots. Two-point Gaussian quadrature on each common segment integrates the squared difference exactly for those interpolants. The code enumerates every face of the convex hull and verifies the projection inequality at every reference vertex.

| Energy interval | Best vertebrate RMS | Best cephalopod RMS | Held-out controls closer to their own group |
|---|---:|---:|---:|
| 8970–9010 eV | 0.07698 | 0.18360 | 4/6 |
| 8976.73–8990.2 eV, covering the reported lower-energy features | 0.09639 | 0.27028 | 5/6 |
| Full width of the drawn *Tullimonstrum* arrow | 0.03845 | 0.11749 | 3/6 |
| 8987.8–8990.2 eV, printed feature interval | 0.08932 | 0.11315 | 2/6 |
| 8990.2–9010 eV | 0.03855 | 0.03620 | 2/6 |
| 9010–9040 eV | 0.04638 | 0.05155 | 2/6 |

Across 8970–9010 eV, the best vertebrate match is the fossil tetraodontiform alone. The cephalopod fit uses 62.7% *Loligo* retinal tissue and 37.3% *Loligo* sclera. Removing the nonmelanized scleral reference gives RMS 0.18887. The full-window ordering persists at all 41 tested shifts of the fossil from −1 to +1 eV in increments of 0.05 eV. The small advantage above 8990.2 eV points the other way. Selecting the energy window changes which animal group is closer. [All fits, weights and perturbations](results/spectral-comparisons.json)

We also held out each known taxon in turn. Both *Loligo* spectra were excluded from training whenever either was scored. On the broad window all three vertebrate spectra and the *Keuppia* spectrum were classified correctly, while both *Loligo* tissues were closer to vertebrates. Six spectra represent just five comparison taxa. These numerical fits assess resemblance to these particular references. Identifying copper oxidation states would additionally require appropriate chemical reference compounds and an absorption model. [Every held-out result](results/held-out-spectra.csv)

## Which elemental differences survive a change in total concentration?

The original authors observed low zinc in both *Tullimonstrum* specimens relative to local vertebrate eyes. We tested what can be matched after allowing any sample abundance and any nonnegative mixture of the six reference regions from the two local fishes, *Mayomyzon* and *Gilpichthys*. All four measured elements, Fe, Ti, Cu and Zn, enter together. For positive target concentrations $t_e$ and regional reference vectors $v_j$, define the minimum factor $\rho\geq1$ for which some weights $w_j\geq0$ satisfy

$$t_e/\rho\leq\sum_j w_jv_{je}\leq\rho t_e$$

simultaneously for all four elements. The weights absorb a sample-wide intensity or thickness factor. A factor of one gives an exact compositional match. Multiplying any entire specimen vector by a positive number leaves the minimum unchanged. The minimum measures the discrepancy that an appropriate element-specific change would have to accommodate.

| Target | Local reference | Minimum factor across the target’s three regions |
|---|---|---:|
| *Tullimonstrum*, CKGM F 6426 | Two known vertebrates | 2.922–3.216 |
| *Tullimonstrum*, FMNH PE 22061 | Two known vertebrates | 7.044–8.089 |
| *Tullimonstrum*, CKGM F 6426 | *Pohlsepia* | 1.653–1.743 |
| *Tullimonstrum*, FMNH PE 22061 | *Pohlsepia* | 2.242–2.549 |

Using the other local vertebrate specimen as a reference for each known vertebrate region gives factors of only 1.069–1.205 in all six comparisons. Comparing each *Tullimonstrum* region with the other *Tullimonstrum* specimen gives factors of 3.307–3.797. The same-site cephalopod comparator, *Pohlsepia*, is represented by a single fossil. The original authors found no melanosome-like microbodies in its sampled spots. A later synchrotron study reinterpreted the animal as a nautiloid. Its spot chemistry therefore has limited value as an ocular melanin reference. [Original microscopy](https://doi.org/10.1098/rspb.2019.1649) · [2026 anatomical reanalysis](https://doi.org/10.1098/rspb.2025.2369)

The choice of denominator matters. The Zn/Ti ratios of the two *Tullimonstrum* specimens range from 0.0555–0.0672 and 0.0142–0.0152. The six known vertebrate regions range from 0.574 to 0.786. For Zn/Cu the *Tullimonstrum* specimens fall on opposite sides of the reference range. CKGM F 6426 gives 0.497–0.542, FMNH PE 22061 gives 1.560–2.005, and the local fishes give 1.157–1.343. Each range is across measured regions, with three regions per specimen. [All 48 source regions and their ratios](results/regional-element-measurements.csv)

The workbook supplies regional means and standard deviations. As a deterministic sensitivity test, allow every concentration independently to vary by one reported standard deviation, truncating at zero. With those generous bounds, the six *Tullimonstrum* regions still require factors of 2.025–5.534 against the local vertebrate pool. All six allow an exact match to *Pohlsepia*, which has very dispersed concentration measurements. These boxes measure sensitivity to within-region variability. They carry no coverage probability. Three regions in one fossil share one specimen and geological history. [All comparisons, sensitivity thresholds and out-of-site controls](results/element-mixture-fits.csv)

### How the bounds are certified

Let $A_{ej}=v_{je}/t_e$. Rescale $u=\rho w$ and minimize $R=\rho^2$ subject to $1\le(Au)_e\le R$ and $u\ge0$. To prove a proposed optimum, supply a feasible $u$ and nonnegative element weights $a,b$ satisfying $\sum b_e=1$ and $A^Ta\le A^Tb$. Then $\sum a_e\le a^TAu\le b^TAu\le R$. Equality between the computed lower bound and feasible upper bound proves sharpness. All 36 nominal optima have independently checked rational certificates using the decimal concentrations. A Lean theorem verifies the lower-bound argument. The standard-deviation boxes and spectral distances use floating-point arithmetic. [Exact certificates](results/exact-element-certificates.json) · [Independent checker](check_certificates.py) · [Lean theorem](MixtureBounds.lean)

## Reproduction

Run from this directory with Python 3.11 and the listed packages.

```sh
python -m pip install -r requirements.txt
python fetch.py data
OPENBLAS_NUM_THREADS=1 python analyze.py data replay
python check_certificates.py data/original.xlsx replay/exact-element-certificates.json
python plot.py data/original.xlsx replay
```

The fetcher checks the SHA-256 digest of each input. The workbook is openly released by Rogers and colleagues. The downloads include two copies of the same published figure, which allow a geometry check across different encodings. They represent one scientific observation. Resolving the animal’s phylogenetic position still requires independent anatomical or chemical evidence. [Source hashes](source-files.json) · [Reproduction manifest](repro.json)
