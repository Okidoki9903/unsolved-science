# Are tongue worms related to fish lice?

**The sampled tongue worm and fish louse grouped together in all 12 nuclear-protein quartets under two substitution models.** The result supports the published placement of pentastomids beside branchiuran crustaceans. The date of the split is a different question. An ancient lineage can still have a living sister group. [Regier et al.](https://doi.org/10.1038/nature08742) · [Sanders and Lee](https://doi.org/10.1080/14772000903562012)

## What the original alignment says

Regier and colleagues released an 85-taxon, 13,087-column amino-acid alignment. We tested all three possible trees for four prespecified taxa. They were the tongue worm *Armillifer armillatus*, the fish louse *Argulus* sp., the small crustacean *Derocheilocaris typicus*, and an external comparator, the priapulid *Priapulus caudatus*. Only **554 columns** had a standard amino acid in all four. [Protocol](PROTOCOL.md) · [Original matrix](https://static-content.springer.com/esm/art%3A10.1038%2Fnature08742/MediaObjects/41586_2010_BFnature08742_MOESM270_ESM.txt)

| Possible partner of *Armillifer* in the primary quartet | Informative two-against-two columns | Log likelihood below best, symmetric model | Log likelihood below best, LG+F+G4 |
| --- | ---: | ---: | ---: |
| *Argulus* (fish louse) | 8 | 0 | 0 |
| *Derocheilocaris* (other crustacean) | 5 | 12.25 | 2.90 |
| *Priapulus* (external comparator) | 3 | 19.62 | 3.20 |

The flexible empirical model retained the same ranking and narrowed the gap. The primary quartet contains only 16 simple informative patterns. When we removed columns 12,251–12,500, the raw pattern count favored an alternative by one vote. Across all 53 block deletions, the fish-louse margin ranged from −1 to +4. The likelihood fits also use columns with other patterns. The log-likelihood differences are conditional fit measures and should not be read as probabilities.

Replacing the comparison taxa gave between 554 and 7,508 complete columns per quartet. All 12 combinations preferred the fish-louse pairing under both models. For LG+F+G4, the gap to the next-best tree ranged from 2.90 to 114.63 log-likelihood units. The comparisons reuse the same two focal sequences and many of the same columns. The symmetric analysis was prespecified. The LG+F+G4 follow-up was chosen after the initial scores and used all 12 quartets. [All original fits](quartets.csv) · [Follow-up protocol](MODEL-SENSITIVITY.md) · [All empirical-model fits](empirical-model.csv)

## Which published trees can test this relationship?

Two trees from Oakley et al. in the Open Tree archive each contain both focal animals. The 48-tip and 51-tip trees place *Armillifer* and *Argulus* together, with *Derocheilocaris* as the next sampled relative. The 51-tip tree stores a bootstrap value of 0.99 for the pair. The 48-tip curated tree has no support label on that edge. Both trees come from one study, and that study used some pre-existing sequence data. [Oakley et al.](https://doi.org/10.1093/molbev/mss216) · [Pinned tree record](https://github.com/OpenTreeOfLife/phylesystem-1/blob/d20c5c6494a7c8664add10cb024e6cbf7d9c2ac9/study/ot_47/ot_1047/ot_1047.json)

All **25** later trees deposited by Bernot et al. contained *Argulus siamensis*. None contained *Armillifer*. The authors themselves called for adding pentastomids to future sampling. Those trees can inform surrounding crustacean relationships, but the absence of a tongue-worm tip keeps them from directly testing this pair. The attached inventory records every terminal label in every tree. [Bernot et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC10414812/) · [Author tree files](https://zenodo.org/records/7331607) · [Sampling inventory](archived-tree-sampling.csv)

## Interpretation

The primary data and published studies support the crustacean placement. A single *Armillifer* and a single *Argulus* sequence cannot show that all members of the two groups are reciprocally monophyletic. A study sampling *Dolops*, *Chonopeltis* and several *Argulus* provides broader coverage within Branchiura. Estimating the divergence date requires a clock model and external calibrations. A prior catalog audit described the ambiguity of the written alternatives. The new contribution here is the re-fit of all three trees to measured characters and the accounting of taxon coverage. [Møller et al.](https://pubmed.ncbi.nlm.nih.gov/18394959/) · [Catalog wording audit](https://github.com/Okidoki9903/unsolved-science/pull/3496)

## Reproduce

Use Python 3.13. The first three commands that run Python scripts reproduce the primary model, archived-tree audit and independent likelihood checks. The final command runs the follow-up model with the official IQ-TREE 2.4.0 executable for your operating system. On macOS ARM the release ZIP used here had SHA-256 `e3a2cc1f11ea61b4508b8f6bee7bea78186ce27864f7924af3fcbbdda76e0b81`. The program checks the executable's version. [IQ-TREE release](https://github.com/iqtree/iqtree2/releases/tag/v2.4.0) · [IQ-TREE methods](https://doi.org/10.1093/molbev/msaa015)

```sh
python -m pip install -r requirements.txt
python quartets.py cache rerun
python trees.py cache rerun
python check.py cache rerun
python empirical_model.py /path/to/iqtree2 cache rerun
```

An independent site-by-site calculation used each observed amino acid directly and matched the split counts and likelihoods for all 36 primary fits. The four optimizer starts agreed within 1 × 10⁻¹⁰ log-likelihood units. Re-execution in a separately created environment reproduced the primary tables and tree inventory byte for byte.
