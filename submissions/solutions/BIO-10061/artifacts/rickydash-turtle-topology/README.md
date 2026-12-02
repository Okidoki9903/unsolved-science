# Turtle ancestry and the placement of a disputed fossil

**Living turtles are diapsid reptiles.** Among living groups, nuclear genomic data place turtles closest to archosaurs, the group that includes birds and crocodilians. A skull without the ancestral pair of temporal openings does not establish an origin outside Diapsida. Crawford and colleagues recovered the turtle–archosaur relationship using 1,145 nuclear loci. Chiari and colleagues recovered it from a different collection of 248 nuclear genes. This answers the catalog's broad binary question using published evidence. [Crawford et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC3440978/) · [Chiari et al.](https://doi.org/10.1186/1741-7007-10-65)

**The fossil question is narrower.** Bever and colleagues placed the 260-million-year-old *Eunotosaurus africanus* on the turtle stem in 2015. Jenkins and colleagues re-examined its anatomy in 2026 and grouped it with millerettids. We tested how strongly the 2026 character matrix favors that placement when all other relationships are held fixed. [2015 study](https://doi.org/10.1038/nature14900) · [2026 study](https://doi.org/10.1016/j.cub.2026.04.070) · [Original data and trees](https://osf.io/t945w/)

## Moving the turtle lineage

We also cut the entire eight-turtle subtree from each published tree and moved it to every remaining edge. The internal relationships of the eight turtles stayed fixed. In both trees, the minimum-change placement was on the archosaur side of the split with lepidosaurs (the lineage containing lizards, snakes and tuatara). The best placement outside that split required 36 additional anatomical changes on one backbone and 27 on the other. The skull-and-jaw characters and the postcranial characters each favored the archosaur side when scored separately. [Clade comparison protocol](CLADE-PROTOCOL.md) · [Scores for 844 possible attachments](clade-edges.csv)

| Whole turtle subtree, all characters | Archosaur side | Lepidosaur side | Outside their split |
| --- | ---: | ---: | ---: |
| Extra changes, parsimony backbone | 0 | 33 | 36 |
| Extra changes, Bayesian backbone | 0 | 23 | 27 |

Each number is relative to the best attachment on that backbone. A placement outside the sampled split can include extinct stem diapsids, so the outside category alone cannot diagnose the shape of a fossil skull. This comparison independently recalculates placement scores on the authors' data. The remaining 218 taxa retain relationships estimated from those same data.

## Moving the disputed fossil

On each of two published trees, we removed *Eunotosaurus* and tried every possible edge for reattachment. The best full-data placement on both trees was beside *Milleretta rubidgei*. The best attachment within or immediately beside the eight sampled stem turtles required **126 additional character-state changes** on the parsimony backbone and **124** on the Bayesian backbone. Even the postcranial characters alone favored the *Milleretta* edge. Under these assumptions, the signal extends beyond skull anatomy.

| Character set | Best turtle-associated edge, extra changes on parsimony backbone | Best turtle-associated edge, extra changes on Bayesian backbone |
| --- | ---: | ---: |
| All 962 characters, published ordering | 126 | 124 |
| Skull and jaw only, 596 characters | 84 | 82 |
| Postcranial only, 366 characters | 36 | 37 |
| All characters treated as unordered | 125 | 123 |

The skull-and-jaw subset tied two millerettid placements on each tree. Different subsets can favor different turtle-associated edges, so their margins need not add to the full-data margin. Requiring *Eunotosaurus* to be sister to the entire eight-turtle group cost 129 and 127 extra changes. Removing each of the 962 characters singly left a margin of 124–127 on the parsimony backbone and 122–125 on the Bayesian backbone.

## How the test works

The published matrix contains 226 taxa and 962 anatomical characters, including 153 ordered characters. *Eunotosaurus* has a state or allowed set of states for 810 characters. We used minimum-change scoring with the original ordering and equal weights. Gaps and unknown states could take any value. Polymorphic and uncertain state codes could take any of their listed values. Internal nodes with more than two descendants retained that structure. Every candidate attachment was scored under the same conventions. The two trees had 435 and 437 candidate edges after pruning, including 15 turtle-associated edges apiece. [Analysis protocol](PROTOCOL.md)

This is a conditional comparison on two backbones built from the same study. It measures how well a single displaced fossil fits those backbones. An unrestricted phylogenetic search could rearrange many other fossils and return different margins. Correlated anatomical characters can also act together. The extra steps are a parsimony score, with no direct interpretation as a probability or a count of independent lines of evidence. We reanalyzed the anatomical matrix locally. The molecular result above comes from the cited studies.

## Reproduce

With Python 3.12 and curl available, run the commands from this directory. The script downloads three public OSF files and checks their SHA-256 digests. It computes all edge scores by dynamic programming and verifies five complete 962-character profiles on each backbone by constructing the grafted trees explicitly and scoring them from the tips inward.

```sh
python -m pip install -r requirements.txt
python placement.py cache rerun
python clade_placement.py cache rerun
```

[Fossil placement results](results.json) · [Turtle clade results](clade-results.json) · [Fossil placement code](placement.py) · [Clade placement code](clade_placement.py)
