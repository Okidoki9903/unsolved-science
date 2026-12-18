# What 1,478 nuclear loci say about the relic silverfish

In the primary four-species comparison, **689 loci** individually favored placing *Tricholepidion gertschi* with the firebrat *Thermobia domestica*. The alternative placements received **170** and **140** unique locus preferences. The wider silverfish group also appears with the label 100 in four consensus trees archived by the original investigators. Those trees differ over which of the three sampled silverfish branch together inside that group. [Original phylogenomic study](https://doi.org/10.1126/science.1257570) · [Original supplementary archive](https://doi.org/10.5061/dryad.3c0f1)

## Three hypotheses on the same characters

The primary quartet fixes the jumping bristletail *Machilis hrabei* as outgroup and the mayfly *Ephemera danica* as the winged representative. The three possible unrooted splits give the following rooting interpretations.

| Locus-level result | Number of original masked loci |
| --- | ---: |
| *Tricholepidion* groups with *Thermobia* | 689 |
| *Tricholepidion* branches before the other silverfish and the mayfly | 170 |
| *Tricholepidion* groups with the mayfly | 140 |
| Tied optimum among loci with informative sites | 164 |
| Complete quartet sites, none informative for this comparison | 90 |
| No column observed in all four species | 225 |
| **Total** | **1,478** |

Among the 999 loci with a unique preference, 689/999 (69.0%) favor the joint silverfish group. The 1,253 loci with complete sites contribute 233,166 comparable alignment columns. Of these, 9,653 have an informative two-against-two pattern. They split **4,811 / 2,453 / 2,389** among the three alternatives in the order shown above. A site total and a count of locus preferences answer different questions.

For four observed amino acids with unordered unit-change costs, a two-state 2:2 pattern costs one fewer substitution on its matching split than on each alternative. Every other complete pattern ties in its topology cost. With one tip entirely unknown, assigning its state optimally also leaves the topology cost tied. Counting patterns therefore gives exact parsimony differences for this four-tip character coding. The full code retains absolute complete-case scores and distinguishes missing data from uninformative observations.

## Dependence on taxon, coding and alignment

The published original alignments support 32 combinations of two other silverfish, two bristletail outgroups and eight winged representatives. The analysis evaluates all combinations with the original 20 amino acids and a six-group chemical recoding, under three explicitly specified locus filters. Aggregate informative-site support favors joint silverfish in **192 of 192** comparisons. In the all-usable panels, the share among *uniquely resolved* loci ranged from **50.5–74.7%** with 20 amino acids and **45.8–72.0%** with six groups. The latter range illustrates that a plurality can determine the favored topology. A different winged representative can materially change the fraction assigned to each alternative.

The primary panel's mean per-locus margins over the two alternatives were 1.88 and 1.93 informative sites. Resampling the eligible loci gives conditional 95% intervals of 1.69–2.06 and 1.75–2.13. For each encoding, four panels restricted to at least 500 complete sites per locus had an interval that included zero for at least one margin. These are conditional intervals on the sampled loci. Gene linkage, model misspecification and taxon choice remain possible sources of dependence or bias. In the authors' final representative supermatrix C, all 64 panel/coding combinations also favored the silverfish split. It has 413,459 aligned columns and is a differently filtered view of the same source data.

Four native consensus-tree files provide a separate readout of the authors’ own analyses. All contain exactly *Tricholepidion*, *Thermobia* and *Atelura* in the focal clade, with stored support label 100. The amino-acid matrix B and matrix C second-codon-position tree place *Tricholepidion* basal to the other two. The all-codon matrix C tree groups it with *Thermobia*. The amino-acid matrix D consensus leaves the three-way relationship unresolved. The stored 100 is a label from the authors’ original procedure. It is neither a new bootstrap run nor an estimate for the choice of the internal pair.

This diagnostic uses exact unordered quartet parsimony. Multiple substitutions, unequal branch lengths, composition, incomplete taxon coverage and locus histories can affect it. A locus preference is not a separately inferred gene tree. The sampled loci and alternate filtered matrices come from one original study. The naming of an insect order and the evolutionary grouping measured here remain separate matters. Earlier work addresses nomenclature and anatomical character costs. [Naming audit](https://github.com/Okidoki9903/unsolved-science/pull/2733) · [Bundled audit](https://github.com/Okidoki9903/unsolved-science/pull/3496) · [Anatomical analysis](https://github.com/Okidoki9903/unsolved-science/pull/3828)

## Reproduction and validation

```sh
python -m pip install -r requirements.txt
python reproduce.py cache/Misof.tar.gz rerun
```

The first run fetches the 794 MB original archive using its public Zenodo mirror and verifies its SHA-256. Fresh extraction checks the outer size and published MD5 before parsing loci, final matrix C and native tree files. The entry point also fetches and verifies the pinned Open Tree record supplying the mapping from abbreviated tip names to species. The calculations use local derivatives during the run. [Archive mirror](https://zenodo.org/records/4978370) · [Pinned Open Tree labels](https://github.com/OpenTreeOfLife/phylesystem-1/blob/295e9f638d8a572ea04eb358c1c1314f313e2705/study/ot_11/ot_211/ot_211.json)

An independent internal-node state enumeration checks all 625 possible four-tip patterns on a small alphabet with missing observations. A scalar counter checks 100 original locus/panel/coding combinations and four complete panel/coding choices from final matrix C. The code then verifies the 192 summaries against all 94,592 per-locus profile rows. A second Newick parser checks all four source trees. A complete replay from the original archive reproduced the committed benchmark.
