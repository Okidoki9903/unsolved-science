# How sensitive is the anatomical placement of Eunotosaurus?

The catalog asks whether turtles arose among diapsid reptiles. Primary molecular studies support a turtle–archosaur relationship. A distinct anatomical question concerns *Eunotosaurus africanus*, a Permian fossil placed on the turtle stem in 2015 and outside it in a 2026 study. We will test that specific disagreement using archived data from the 2026 study.

Remove *Eunotosaurus* from each of the authors' fixed trees. One is a consensus of 96 most-parsimonious trees. The other is the published Bayesian summary topology. Ignore fossil ages and branch lengths for this reanalysis. Insert the fossil on every remaining edge in turn, using the rest of the topology unchanged. Compute the minimum number of anatomical state changes per edge with a Sankoff dynamic program.

Use all 962 characters, with published ordered and unordered character assignments. Interpret ambiguous and polymorphic codes as sets of allowed states, with missing and inapplicable states unrestricted. Keep polytomies as represented. As sensitivity checks, score the skull and jaw block (characters 1–596), the postcranial block (597–962) and a version with all characters unordered. The character labels place the transition between the final articular character and the first vertebral character.

Compare three scores on each backbone and character set: the best edge anywhere, the edge immediately sister to the eight named stem turtles in the authors' C4 constraint, and the best edge within or immediately sister to those eight. Report ties, margins and best-placement names. For the full analysis also remove each character in turn, optimizing the attachment edge again. Verify selected full-data scores independently by physically grafting a leaf, traversing the resulting tree and recalculating parsimony. Use no significance cutoff or bootstrap claim.

The backbones and the character matrix derive from the same study. Differences in tree length measure sensitivity under this fixed-backbone model. They do not establish how much worse an alternative would score under a new search over every topology.

[Bever et al., 2015](https://doi.org/10.1038/nature14900) · [Jenkins et al., 2026](https://doi.org/10.1016/j.cub.2026.04.070) · [Character matrix and tree archive](https://osf.io/t945w/)
