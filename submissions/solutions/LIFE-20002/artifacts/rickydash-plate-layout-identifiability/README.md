# Which RNA input effects can the CellBench plates identify?

Tian and colleagues published the exact locations, input amounts, mixture compositions and molecule counts for a 384-well RNA benchmark. On that layout, every numbered position identifies one input amount and every lettered position identifies one of eight mixture preparations. Allowing each letter and number its own measurement offset leaves nine independent ambiguities among seven distinct recipes and four doses. **Reassigning ten wells is sufficient and necessary** to resolve all nine while keeping every recipe-by-dose count. The result applies to both the additive and the full recipe-by-dose model. [Tian et al., 2019](https://doi.org/10.1038/s41592-019-0425-8) · [Authors’ layout](https://github.com/LuyiTian/sc_mixology/blob/7d00ffb0bd043467f365a9358d7312f294f13c9f/misc/mixture_design/RNAmix_design.csv) · [Open Problems benchmark](https://doi.org/10.1038/s41587-025-02694-w)

![Original plate with the ten reassigned positions circled, and endogenous counts by numbered position for both protocols](results/plate-layout.png)

Each color denotes an RNA recipe. Circles identify one minimum reassignment. Vertical divisions mark dose changes. The lower panel shows the fitted numbered-position effect on log₂ endogenous molecule counts, adjusted for lettered position and measured relative to position 1. A step at a dose boundary combines any dose effect with any local position effect.

## What the observations identify

The authors combined bulk RNA from three cell lines and diluted it to single-cell-equivalent input masses. Nominally equal thirds were prepared twice. Three pure and three enriched mixtures complete the eight preparations and seven chemical recipes. The enriched recipes have 68% RNA from the named line and 16% from each other line. Each preparation occupies two entire lettered positions. Numbered positions 1–3, 4–10, 11–17 and 18–24 received 3.75, 7.5, 15 and 30 pg, respectively. The deposited matrices retain 340 CEL-seq2 wells and 296 SORT-seq wells. All 296 SORT-seq positions appear in the CEL-seq2 matrix. They measure two protocols with the same positional treatment pattern. [Experimental data and processing](https://github.com/LuyiTian/sc_mixology/tree/7d00ffb0bd043467f365a9358d7312f294f13c9f) · [NCBI study](https://www.ncbi.nlm.nih.gov/bioproject/482132)

The table gives exact matrix rank divided by parameter count for seven recipes. Every model includes an intercept, 15 letter effects and 23 number effects. The additive model adds six recipe and three dose effects. The joint model gives each observed recipe–dose combination its own coefficient relative to a reference. The SORT-seq archive has no pure H1975 well at 15 pg. Each corrected calculation on a retained subset holds its observed positions fixed as a prospective stress test.

| Positions | Original additive | Original joint | Corrected additive | Corrected joint |
|---|---:|---:|---:|---:|
| Planned, 384 | 39/48 | 57/66 | 48/48 | 66/66 |
| CEL-seq2, 340 | 39/48 | 57/66 | 48/48 | 66/66 |
| SORT-seq, 296 | 39/48 | 56/65 | 48/48 | 65/65 |

The original layout identifies 18 dimensions of recipe-by-dose interaction on the full plate and 17 on the SORT-seq subset. Absolute recipe contrasts and common dose contrasts can be absorbed by the position effects. This identifies a limitation of analysis from these wells. The magnitude of any actual positional distortion remains unknown. Distinguishing all eight prepared mixtures gives ten ambiguities, 21 interaction dimensions on the planned plate, and a sharp minimum of eleven reassignments. [Exact results for both definitions](results/design-identifiability.json)

## Why ten is the minimum

Write the two design matrices before and after reassignment using the same column definitions. If only $m$ wells change and every joint treatment count is preserved, the $m$ changed difference rows sum to zero. Their span has dimension at most $m-1$. The rank gain of the whole design is at most the rank of this difference matrix. Removing a deficit of nine therefore requires at least ten changed wells. The same reasoning gives eleven when preparations 1 and 2 are distinct. Lean verifies the zero-sum rank bound over the rationals. [Formal proof](PlateLayout.lean)

For one attaining design, take the four doses of the equal mixture and the lowest dose of each other recipe. Select one shared position for each treatment. Each well receives the original contents of the next well in this cyclic list, with the last receiving the first well’s contents.

```text
A3 → A8 → A11 → A18 → M1 → H1 → K1 → E1 → O1 → I1 → A3
```

The explicit joint counts are preserved by this permutation. Rational rank checks establish sufficiency. The corresponding eight-preparation design uses eleven wells. Both corrections retain full rank on the complete plan after **any single well** is lost. Each exact basis row has an explicitly certified replacement outside the basis. If any two of the changed wells are lost, the seven-recipe design loses exactly one rank in all 45 cases. The eleven-well design likewise loses one rank in all 55 pairs. These minima optimize the number of reassigned wells. Precision and protection from multiple losses are separate design objectives. [Machine-readable rearrangements](results/well-reassignments.csv) · [Exact rank and deletion certificates](results/design-identifiability.json)

## A dose-response comparison available on the original plate

Let $y$ be the log₂ sum of deposited endogenous molecular counts in one well. Choose two letters representing two different recipes and two numbers representing a lower and a higher amount. Within each letter, subtract the low-dose value from the high-dose value, then subtract the two resulting responses. All additive letter and number effects cancel. We averaged over every complete four-well rectangle common to both assays for the same comparison, then exponentiated base two. The result is the geometric ratio of the two recipes’ high-to-low count responses. Within a comparison, rectangles can share wells.

Across 3.75 to 30 pg, the H1975-enriched recipe’s fold response was **1.303 times the pure H1975 response in CEL-seq2 and 1.301 times in SORT-seq**. There are 24 matched rectangles, 24 distinct physical positions and two letter pairs. Omitting each position in turn gives a range of 1.233–1.423 for CEL-seq2 and 1.136–1.490 for SORT-seq. These ranges measure sensitivity to individual positions. The comparison describes capture of endogenous molecules from these prepared aliquots and can also reflect interactions between physical row and column effects.

Other recipes show why individual cases matter. For H2228 enriched versus pure the ratios are 0.805 and 1.177 in the two assays, and one position is essential to every available rectangle. For the two nominally equal preparations the ratios are 1.061 and 1.318, with both deletion ranges crossing one. The file includes all 126 recipe-pair and dose-pair combinations and the six equal-preparation comparisons. Eighteen have no common rectangle. These are exploratory comparisons with shared physical positions. [All results and deletion sensitivity](results/matched-rectangles.csv)

## How much unmeasured position drift could mimic a common dose response?

Endogenous counts increase with input on both plates. Median CEL-seq2 counts rise from 12,331 to 66,768 across the four input levels. The corresponding SORT-seq medians rise from 11,759 to 62,363. We used the sum of deposited endogenous features. Total counts in the supplied metadata exceed the sums over all deposited features by 25 to 842 counts, depending on well and protocol.

For a sensitivity analysis, fit an unrestricted additive letter and number model to log₂ counts and let $f_j$ be its numbered-position profile. Write $f_j=\beta d_j+b_j$, where $d_j$ is the log₂ dose relative to 3.75 pg. Impose a hypothetical maximum adjacent-position drift $|b_{j+1}-b_j|\leq L$. At every within-dose step the necessary condition is $|\Delta f_j|\leq L$. At every boundary $\Delta d_j=1$, so the possible values of $\beta$ form the intersection of the three intervals $[\Delta f_j-L,\Delta f_j+L]$. These conditions are sufficient because each candidate slope determines all the increments of $b$. They describe the empirical fitted profiles and impose no statistical sampling model.

| Protocol | Smallest feasible drift $L$ | Compatible log₂ change per doubling at that $L$ | Drift needed to permit zero dose effect |
|---|---:|---:|---:|
| CEL-seq2 | 0.1250 | 0.6994–0.7674 | 0.8245 |
| SORT-seq | 0.3040 | 0.7536–0.7591 | 1.0576 |

Independent position calibrations would be needed to select a biologically plausible drift bound or infer a dose effect with sampling uncertainty. The result file includes ERCC summaries separately. [Molecule counts, profiles and drift bounds](results/dose-responses.json)

## Reproduction

Run from this directory with Python 3.11 and the listed requirements.

```sh
python -m pip install -r requirements.txt
python fetch.py data
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python analyze.py data replay
python plot.py data/RNAmix_design.csv replay
```

The five inputs have SHA-256 digests pinned to one commit of the authors’ repository. The analysis matches each retained sample to its original well, verifies all mixture and dose fields, checks the nonnegative integer matrices, and computes ranks and deletion certificates over the rationals. Least-squares profiles and fold changes use floating-point arithmetic. The two original plates supply the measured responses. The proposed reallocations have been evaluated mathematically and await prospective experimental testing. [Source hashes](source-files.json) · [Reproduction manifest](repro.json)
