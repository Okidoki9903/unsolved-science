# Do two simple models reproduce the branching patterns of birds, mammals, and seed plants?

Aldous and Janson compared 13 small clade shapes in ten evolutionary trees covering 995 species. We repeated their comparison across 90,642 molecularly sampled taxa in three major groups, using 402 published reconstructions. The critical beta-splitting model fits the seed-plant shapes substantially better than the Yule model. Yule has a small descriptive advantage for birds. The two models give almost the same average error for mammals. [Original study, Figure 9 and Open Problem 11](https://arxiv.org/abs/2303.02529v3)

| Primary reconstruction | Taxa | Trees | Tips in a sister pair | Critical-model error | Yule-model error |
|---|---:|---:|---:|---:|---:|
| Birds, Hackett backbone | 6,670 | 100 | 64.61% | 1.268 pp | 1.086 pp |
| Mammals, fossilized birth–death | 4,098 | 100 | 64.84% | 1.208 pp | 1.204 pp |
| Seed plants, GBMB | 79,874 | 1 | 58.93% | 0.637 pp | 2.776 pp |

A sister pair consists of two terminal taxa that share an immediate ancestor. For each branching pattern, we measure the percentage of all tips in a complete clade with that shape. Each error is the mean absolute difference, in percentage points, between the 13 observed percentages and the corresponding model expectations at the actual tree size. Patterns of different sizes can overlap. These 13 percentages have no requirement to sum to 100%.

![Sister-pair frequencies and mean model errors across the 13 shapes](results/model-comparison.png)

Horizontal intervals show the central 95% of selected reconstruction draws. The model lines give the expected fraction of tips in a sister pair, 60.79% under critical splitting and 66.67% under Yule. Only one topology was supplied for each plant backbone. The observed bird range was 64.02–65.32% and the mammal range was 64.22–65.55%. The second reconstruction of each group produced the same ordering of model errors. [All six reconstruction summaries](results/shape-comparison.csv)

## Does a fitted parameter carry over to a new group?

We fitted one splitting parameter to the two other groups and predicted the six possible six-tip shapes in the group left out. Relative to fixed critical splitting, this improved log score by 0.00764 bits per clade in birds and 0.00750 in mammals. Training on birds and mammals **worsened** the plant prediction by 0.05085 bits per clade. The alternate plant backbone gave a loss of 0.04884 bits. The primary trees supplied an average of 308 six-tip clades per bird tree and 190 per mammal tree, alongside 3,769 in the plant tree. Descriptive within-group fits were β = −0.56, −0.54 and −1.19, respectively. [Full transfer scores](results/summary.json)

As a post hoc scale comparison, we calculated the exact finite critical-model variance by recurrence. The observed mean sister-pair shares differed from that model by +6.87, +5.70 and −11.61 single-tree standard deviations for birds, mammals and seed plants, respectively. These values size the deviations under an idealized random-tree model. They provide neither a calibrated biological significance test nor independent replicates of evolution. [Model derivation](model.md)

## Which differences could come from reconstruction?

The 402 reconstructions represent three major groups. The bird and mammal draws reuse data and taxa. In all 100 matched mammal draw pairs, the two dating analyses gave the same counts for all 13 shapes after pruning. The two plant trees share a data source. Resolving every polytomy could add at most 0.081 percentage points to the sister-pair share in the primary plant tree, or 0.088 in the alternate tree. That is smaller than the observed 1.87-point shortfall against critical splitting. Incomplete molecular sampling, species delimitation, tree inference and the choice of only three broad groups limit biological generalization. This study addresses the empirical fringe comparison within the broader catalog problem.

The investigators’ molecular roster fixed mammal eligibility. One zero-gene taxon appeared in the node-dated archive, and fossil-calibration labels also appeared in the fossilized birth–death archive. We pruned those tips and required the exact set of 4,098 molecularly sampled taxa in every reconstruction. The original dated or recently extinct status had no influence on inclusion. [Sampling protocol](protocol.md)

## Data and reproduction

- Birds use Jetz, Thomas, Joy, Hartmann and Mooers (2012), *The global diversity of birds in space and time*, Nature 491, 444–448. We selected Stage 1 sequence-only trees and used the BirdTree downloads. [Paper](https://doi.org/10.1038/nature11631) · [BirdTree](https://birdtree.org/downloads/)
- Mammals use Upham, Esselstyn and Jetz (2019), *Inferring the mammal tree*. The original data are deposited on Dryad under CC0. [Paper](https://doi.org/10.1371/journal.pbio.3000494) · [Data](https://doi.org/10.5061/dryad.tb03d03)
- Seed plants use the GBMB and GBOTB sequence-based trees of Smith and Brown (2018), release v0.1. We calculated descendant-shape counts from the supplied topologies. [Paper](https://doi.org/10.1002/ajb2.1019) · [Data](https://github.com/FePhyFoFum/big_seed_plant_trees/releases/tag/v0.1) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

From this directory with Python 3.11 and the pinned requirements, run the following commands. The source archives require about 1.9 GB. Repeated runs reuse verified downloads.

```sh
python -m pip install -r requirements.txt
python fetch.py data
python analyze.py data replay
python variances.py replay
python verify.py data replay
python display.py replay
```

All six source objects are SHA-256 pinned. A separate Biopython traversal recounted every shape and polytomy bound across all 402 trees. Exact rational recursions checked the finite means and variances at 546 size–shape combinations. A separate generator verified all six transfer scores. The full local replay reproduced the distributed result files byte for byte. [Independent checks](results/verification.json) · [Counts for each tree](results/per-tree-counts.csv)
