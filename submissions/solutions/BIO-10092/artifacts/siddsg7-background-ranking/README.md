# The same egg can be a better or worse visual match depending on its surroundings

[BIO-10092](https://unsolvedscience.org/problems/#BIO-10092) presupposes a visibility cost for brighter eggs. The field data show why egg lightness and egg-to-background mismatch need separate definitions. In 208 of 264 within-nest egg pairs, the lighter egg was **closer** to the local mean under the avian lightness model. In nine nests the direction changed between different pairs in the same photograph. Under a second archive's color-contrast models, changing the viewer also changed which background best matched the same clutch in 12 of 36 photographs.

## Lightness and local contrast in 88 nests

Grandón-Ojeda et al. sampled three Kentish plover eggs and 27 egg-sized background patches in each photograph. The archive gives modeled avian and ferret achromatic channels and human CIELAB lightness. We compare all three egg pairs within each photograph. A mismatch score is the absolute difference between an egg's lightness and the mean lightness of that photograph's 27 background patches. This pairs eggs under the same photographic illumination. The paper's analyses use mixed models and cross-validation for discrimination between eggs and background patches. The within-nest egg pair ordering is a different calculation. [Paper](https://doi.org/10.1002/ece3.72847) · [Data and variable definitions](https://data.bris.ac.uk/data/en_GB/dataset/31ab42htfown02izy42gknlkcj)

| Lightness channel | Habitat | Nests | Brighter egg closer | Brighter egg farther | Brightest egg is closest |
| --- | --- | ---: | ---: | ---: | ---: |
| Avian | Beach | 28 | 79 | 5 | 24 |
| Avian | Salt marsh | 60 | 129 | 51 | 40 |
| Ferret | Beach | 28 | 77 | 7 | 23 |
| Ferret | Salt marsh | 60 | 91 | 89 | 27 |
| Human CIELAB | Beach | 28 | 78 | 6 | 22 |
| Human CIELAB | Salt marsh | 60 | 117 | 63 | 33 |

For example, the three avian egg lightnesses in beach photograph DSC_0230 are 0.32317, 0.31092, and 0.33019. The background mean is 0.52301. The brightest egg has the smallest absolute mismatch, 0.19282, versus 0.21209 for the darkest. For two lightnesses `x > y` and a common background mean `m`, the squared mismatch difference is `(x-y)(x+y-2m)`. The brighter egg is the better match whenever the background mean exceeds the eggs' midpoint. The script checks this identity's implied ordering for every applicable comparison.

The avian counts are 211 closer and 53 farther when using the background median, and the same totals when averaging absolute distances to all 27 patches. For ferret lightness the corresponding totals are 171 and 93 under each of those alternatives, versus 168 and 96 with the background mean. These are descriptive counts of within-photo comparisons. Each nest contributes three dependent pairs. This simple contrast measure omits texture, hue, size, occlusion, and the UV component omitted by the original photo model.

## Three backgrounds from each of 36 photographs

The Alothyqi archive supplies distinct egg-to-background comparisons with the nest lining, immediate surround, and near surround in the same image. All six viewer-by-background rows are present for each photograph. There are 18 nest IDs with one early and one mid-incubation image each. We compare background rankings within each photograph using the archived peafowl and ferret visual models. [Dataset and license](https://doi.org/10.6084/m9.figshare.31044814.v1) · [Author's analysis code](https://doi.org/10.6084/m9.figshare.31044862.v1)

| Metric | Background pairs that reverse between viewers | Photographs with a different closest background |
| --- | ---: | ---: |
| Chromatic difference | 24 / 108 | 12 / 36 |
| Luminance difference | 1 / 108 | 1 / 36 |
| Pattern difference (PED) | 0 / 108 | 0 / 36 |

In photograph F030_2, the peafowl model gives chromatic differences of 0.866 JND for nest lining and 1.691 for immediate surround. The ferret model gives 0.248 and 0.081 JND for the same regions, reversing their ranking. In N055_1, the same photographed clutch has ferret luminance differences of 0.149 JND to its lining and 2.946 JND to the near surround. Across the 36 photographs, the three backgrounds span both sides of 1 JND for 13 ferret luminance profiles and 7 peafowl profiles. The JSON includes the sensitivities at 2 and 3 JND. The thresholds summarize model output and have no behavioral calibration here.

## Proposed specification

State the lineage, the egg trait (achromatic lightness, chromatic saturation, or pattern), the light field, the viewer, and which backgrounds and viewing distances are available. Treat an increased visual-detection cost as a hypothesis measured under those conditions. Ask for a detection or predation outcome with a design that distinguishes the effect of changing the trait from context and nest-site choice. An explanation of evolutionary origin also needs evidence about the relevant fitness pathways, heritable variation, and historical process. The primary data here measure Kentish plover appearance and model differences. Predator behavior and the evolutionary origin of brightly colored eggs remain open.

[Open PR #2642](https://github.com/Okidoki9903/unsolved-science/pull/2642) gives a separate causal example in which an increased predation cost is assumed and the net fitness effect remains unidentified. This submission examines whether the visibility-cost premise is well defined in the first place.

## Replay

The input CSVs are served by the authors' repositories. Their bytes are checked against the versioned SHA-256 values in the replay. Bristol supplies its source data under a noncommercial license, so source tables are downloaded directly from the repository. Python 3.9 or newer suffices.

```sh
curl -fL 'https://data.bris.ac.uk/datasets/31ab42htfown02izy42gknlkcj/31ab42htfown02izy42gknlkcj.zip' -o bristol.zip
curl -fL 'https://ndownloader.figshare.com/files/60943510' -o alothyqi.csv
python3 replay.py bristol.zip alothyqi.csv > actual.json
cmp results.json actual.json
```
