# Where does the relic silverfish belong?

**The published head-anatomy data favor placing *Tricholepidion gertschi* with the other silverfish.** On the authors’ winged-insect tree, placing it on an earlier branch requires **8 additional anatomical changes** in the NEXUS file and **12 additional changes** in the spreadsheet. The two files disagree on several observations, yet both favor the same placement. This is a reanalysis of Blanke and colleagues’ measurements. Their anatomical conclusion predates this work. [Original study](https://doi.org/10.1186/1742-9994-11-16)

The result holds even if the entire branching order among the 26 sampled winged insects is allowed to vary. With winged insects kept together as a group, the earlier-branch hypothesis always costs **at least 1 extra change** in the NEXUS data and **at least 3** in the spreadsheet. These lower bounds also hold when each hypothesis chooses its own best tree. [Derivation and assumptions](proof.md)

## What changes between the supplements?

The spreadsheet has 31 taxa. Its two tabs include *Lepisma* and *Atelura*, which are absent from the 29-taxon NEXUS matrix and the supplementary tree. Comparing the spreadsheet’s taxon-by-character tab with NEXUS on their shared taxa gives **13 different entries for *Tricholepidion* and 5 for *Thermobia***. The spreadsheet tabs themselves differ once, at character 112 for *Tricholepidion*. Both files contain 140 character columns. The paper describes 139. The analysis uses the released columns, numbered 0–139 in the workbook. [Spreadsheet](https://pmc-oa-opendata.s3.amazonaws.com/PMC3975249.1/1742-9994-11-16-S2.XLS) · [NEXUS](https://pmc-oa-opendata.s3.amazonaws.com/PMC3975249.1/1742-9994-11-16-S3.NEX) · [Tree](https://pmc-oa-opendata.s3.amazonaws.com/PMC3975249.1/1742-9994-11-16-S6.EMF)

| Matrix | Taxa | Grouped with other silverfish | Earlier branch | Extra changes for earlier branch |
|---|---:|---:|---:|---:|
| NEXUS | 29 | 306 | 314 | 8 |
| Spreadsheet, taxa in rows | Same 29 | 301 | 313 | 12 |
| Spreadsheet, characters in rows | Same 29 | 300 | 312 | 12 |
| Spreadsheet, taxa in rows | All 31 | 301 | 313 | 12 |
| Spreadsheet, characters in rows | All 31 | 300 | 312 | 12 |

Here the head-anatomy score is the smallest number of character-state changes needed by a candidate tree. The comparison allows every binary resolution of the published winged-insect tree. On matched taxa, changing the recorded character states explains the shift from an 8-step to a 12-step margin. Adding the two spreadsheet-only taxa left that margin at 12.

Removing each character in turn gave a margin of 7–9 in NEXUS and 11–13 in the workbook. Keeping any two of the 26 winged genera gave a positive margin in all 325 pairs. Those pairs share anatomy and species, so they provide a sensitivity check on taxon choice. A second scoring algorithm, Sankoff dynamic programming, reproduced category minima across 657 candidate-tree evaluations.

This resolves a question about these matrices under equally weighted, unordered parsimony. A single bristletail anchors the tree. Head characters can be correlated, and other anatomical or molecular evidence can favor different histories. A 2026 study of female anatomy still describes the species’ ordinal placement as unresolved. [2026 anatomical study](https://doi.org/10.15407/zoo2026.04.383)

## Reproduce the result

Use Python 3.11. The three unmodified source files from Blanke, Koch, Wipfler, Wilde and Misof (2014) are bundled under their Creative Commons Attribution 2.0 license. Both commands verify the source file hashes. The outputs include individual character discrepancies, each reduced-panel score, and the per-character certificate. This analysis addresses Unsolved Science BIO-10074. [Original study and license](https://pmc.ncbi.nlm.nih.gov/articles/PMC3975249/) · [CC BY 2.0](https://creativecommons.org/licenses/by/2.0/)

```sh
python -m pip install -r requirements.txt
python analyze.py source replay
python certificate.py source replay
```
