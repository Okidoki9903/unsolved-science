# How accurately does inner-ear shape identify a fossil snake’s habitat?

Two studies reported 98.75% and 100% accuracy when classifying five reptile habitats from 48 inner-ear landmarks. **The supplied analysis commands reproduce both numbers on the specimens used to fit the model. Turning on the historical software’s leave-one-out option gives 38/80 (47.5%) and 44/81 (54.3%).** This changes how much weight the reference scores can carry when interpreting the fossil snakes *Dinilysia* and *Yurlunggur*. The authors also analyzed the fossils using separate typicality tests and anatomical observations. [2017 study](https://doi.org/10.1098/rsos.170685) · [2018 study](https://doi.org/10.1098/rsos.172012)

| Test | 2017 study of *Dinilysia* | 2018 study of *Yurlunggur* |
|---|---:|---:|
| Original command, evaluated on the fitted specimens | 79/80 (98.75%) | 81/81 (100%) |
| Same software, one species held out | 38/80 (47.50%) | 44/81 (54.32%) |
| Shape alignment, class proportions and classifier all refitted in each fold | 38/80 (47.50%) | 43/81 (53.09%) |
| Test species and its closest evolutionary relative or tied relatives held out | 32/80 (40.00%) | 37/81 (45.68%) |
| Living species only, with alignment and classifier refitted in each fold | 37/79 (46.84%) | 42/80 (52.50%) |

Both historical reference panels include the extinct marine reptile *Platecarpus*, labeled aquatic. The 79 taxa common to the two panels comprise *Platecarpus* and 78 living taxa. All 78 shared living taxa have numerically identical raw landmark coordinates in both archives. The two papers therefore provide strongly overlapping tests. [Specimen-level classifications](results/historical-classifications.csv) · [Archive overlap](results/archive-overlap.csv) · [Phylogenetic validation](results/phylogenetic-validation.json)

![Habitat classification accuracy for both studies under in-sample scoring, leave-one-out validation and removal of close relatives.](results/habitat-validation.png)

## Why the reported scores were so high

Both supplements pass the option `rounds=1000` to the canonical variates analysis. In the specified version of Morpho, this sets the number of permutations for group-distance tests. Leave-one-out classification is controlled by a separate option, `cv`, whose default is false. The default calls classify on the original fitted data. We ran the unmodified historical alignment, classification and compiled permutation routines with the supplied settings, then repeated them with `cv=TRUE`. An independent Python implementation matched **all 322 individual historical decisions**. It also reproduced the 810 published 2017 principal-component entries up to axis signs, with a maximum absolute difference below $10^{-13}$. In 2017 the single in-sample error was precisely the reported generalist-to-semiaquatic error, for the corn snake *Pantherophis guttatus*. [2017 supplement S5](https://doi.org/10.5061/dryad.ft0qm) · [2018 supplement S5](https://doi.org/10.5061/dryad.5gs6p) · [Versioned Morpho classifier](https://github.com/cran/Morpho/blob/5bcb6ab6b29dc7032d1dc42832625e41a4f05f60/R/CVA.r)

With the habitat labels randomly rearranged, the original in-sample method still correctly assigned a median of **76/80** and **77/81** shuffled labels. In 999 rearrangements, 63 reached or exceeded the published 2017 score and nine reached the published 2018 score. In 199 genuine leave-one-out rearrangements, the corresponding medians were **18/80** and **17/81**, with maxima of 31 and 32. The observed held-out scores exceed every shuffled held-out result in these runs. The ear measurements contain ecological information, while estimates of its predictive accuracy depend strongly on how specimens are held out. The shuffles are a diagnostic for fitting arbitrary labels. Evolutionary relatedness and taxon selection affect population-level interpretation. [Permutation distributions and seeds](results/label-permutations.json)

## Which habitats were recognizable?

| Held-out reference habitat | 2017 correct | 2018 correct |
|---|---:|---:|
| Aquatic | 2/7 | 2/7 |
| Arboreal | 7/15 | 7/15 |
| Fossorial, including semifossorial | 16/25 | 19/26 |
| Generalist | 9/22 | 11/22 |
| Semiaquatic | 4/11 | 5/11 |

Averaging recall equally over the five groups gives 43.30% and 48.75%. A separate model using ten principal components fitted on training shapes correctly predicted 42/80 and 43/81 species. With each test species and its nearest evolutionary relatives removed, the ten-component model retained 41/80 and 42/81. The full results include additional covariance-weighting choices, larger phylogenetic exclusions and the living-only panels. [All 8,960 predictions across the sensitivity analyses](results/held-out-habitats.csv)

## What can be inferred about the fossils?

In full landmark space, the closest reference animal to *Dinilysia* was the fossorial sunbeam snake *Xenopeltis unicolor*. The semiaquatic *Myron richardsoni* was fourth. The historical full-coordinate classifier assigned *Dinilysia* to the generalist category. The independently refitted ten-component classifier assigned it to the fossorial category. For *Yurlunggur*, the nearest reference was a fossorial *Aspidites*, while the full-coordinate and ten-component classifiers assigned generalist and semiaquatic habitats, respectively. These assignments are sensitivity tests using the supplied categories. [Reference neighbors, fitted calls and rank scores](results/fossil-predictions.json)

The position of *Dinilysia* also depends on how many shape dimensions are retained. When only living references are used, it has the most isolated nearest-neighbor distance among 80 shapes in the first two components. In full landmark space it ranks fifth of 80. Under a classwise nearest-neighbor rank test in full space, every one of the five proposed habitats for each fossil exceeds the 10% threshold. The small, deliberately selected reference groups limit resolution. Neither the validation data nor a habitat assigned to one stem fossil independently determines the habitat of the common ancestor of living snakes. [Rank-test definition and biological scope](methods.md) · [Original debate](https://doi.org/10.1126/sciadv.1500743)

## Reproduce the findings

Use Python 3.11 and the versions in requirements.txt. The fetcher retrieves both versioned Dryad archives and checks both the source MD5 and the recorded SHA-256. The Python analysis reconstructs the original shapes, checks both classification modes against case-level historical R outputs, repeats the taxon holdouts and label permutations, and regenerates the figure.

```sh
python -m pip install -r requirements.txt
python fetch.py data
python check.py data replay
```

For an independent replay of the original authors’ software, install R with MASS, Rcpp, RcppArmadillo and a working C++ compiler. The optional command fetches twelve pinned source files, verifies their SHA-256 digests, builds the original native permutation routine, and runs both historical settings. The supplied case-level tables were reproduced with R 4.5.3, Morpho source 2.4.1.1, geomorph source 3.0.3, Rcpp 1.1.2 and RcppArmadillo 15.6.2.1. [Checksums and versioned source URLs](historical-sources.json) · [Analysis details](methods.md)

```sh
python replay_original.py data original-replay
```
