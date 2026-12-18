# The same specimen can be MGMT-methylated under the CpG 74-78 mean and unmethylated under the CpG 74-89 mean at one cut-off, and vice versa

Constructed inputs, not source data. Specimen X has 2% methylation at each of CpGs 74-83 (10 sites) and 30% at each of CpGs 84-89 (6 sites). Its mean over 74-78 is 2%. Its mean over 74-89 is (10 x 2 + 6 x 30)/16 = 12.5%. Specimen Y has 20% at each of CpGs 74-78 (5 sites) and 2% at each of CpGs 79-89 (11 sites). Its mean over 74-78 is 20%. Its mean over 74-89 is (5 x 20 + 11 x 2)/16 = 7.625%. With a constructed cut-off of 8%, X is unmethylated by the short window and methylated by the long one, and Y is the reverse. Both patterns are constructed. The guide says only that profiles are often heterogeneous and that the 74-78 block and the distal sites 84-89 have each been analysed; it does not report these specific profiles or how often they occur.

The consequence for scoring is that no single reference label exists for X or Y. A method evaluated against short-window labels gets both 'wrong' if it uses the long window, and the reverse. Reported agreement between two protocols therefore depends partly on how many specimens are heterogeneous in this way, not only on assay quality. The guide's grey-area proposal concerns intervals of the biomarker value within which either decision is defensible; scoring a window-discordance band separately is an analogous device, not the guide's own proposal.

Source locator: the paragraphs on which CpG sites to analyse and the summary paragraph on region heterogeneity. Scope: the percentages and the 8% cut-off are illustrative. Nothing here says which window or cut-off is correct, how often discordance occurs in real cohorts, or how any patient should be managed.

## Proposed acceptance rule

A benchmark entry must declare, before scoring, the exact CpG site list, the aggregation rule (unweighted mean or stated weights) and the cut-off as a single triple. It must report its classification of every specimen under each of the published windows it has data for, and report the count of specimens whose label differs between windows as a discordance band. Accuracy claims are accepted only on specimens outside that band, or with the band scored separately. A cut-off derived on one window may not be reused on another without re-derivation.

## Exact checks

- `89-74+1 = 16`
- `(10*2+6*30)/16 = 25/2`
- `(5*20+11*2)/16 = 61/8`

[Publication](https://doi.org/10.5414/np300904) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC4542181/)
