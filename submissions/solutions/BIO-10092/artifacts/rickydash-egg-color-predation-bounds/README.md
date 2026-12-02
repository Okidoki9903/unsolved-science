# Which conclusions about egg color survive missing nest fates?

In a Spanish field experiment, predators attacked **55 white-ground and 39 brown-ground partridge clutches**. Among the 346 clutches left after agricultural machinery destroyed 38, the observed predation rate on white clutches exceeded the rate on brown clutches by **at least 4.88 and at most 13.74 percentage points**. Both endpoints satisfy every published plot, color and predator margin. The bound measures what can be recovered for these clutches. Statistical uncertainty in carrying that result to new plots is a separate question. [Castilla et al., Tables 3 and 4](https://doi.org/10.5751/ACE-00109-020102)

## Recovering the experimental comparisons

Researchers placed 384 pairs of naturally colored, clay-filled partridge eggs in 24 plots. Every plot started with four clutches of each of four color patterns. Pooling spotted and unspotted eggs by ground color gives 192 white and 192 brown clutches. The archived tables give each plot’s remaining size and attack count, as well as separate predator totals by egg color and by habitat. The ground colors of the machinery losses are missing from those tables.

| White minus brown difference | Sharp lower bound | Sharp upper bound |
|---|---:|---:|
| Observed attacks by any predator, per clutch placed | +8.33 points | +8.33 points |
| Observed attacks by any predator, per clutch remaining | +4.88 | +13.74 |
| Bird attacks, per clutch placed, allowing either attribution for each unidentified predator | +0.52 | +18.75 |
| Bird attacks, per clutch remaining, under the same uncertainty | −1.63 | +23.49 |
| All-predator outcomes with full two-week exposure, granting either fate to every machinery loss | −8.85 | +25.52 |

A plot with k clutches remaining can have from `max(0, k−8)` to `min(8, k)` white clutches. Summing over the 24 plots gives 159 to 187 white and correspondingly 187 to 159 brown. The all-predator difference is `55/w − 39/(346−w)`, which decreases with the number `w` of white clutches remaining. The two integer tables supplied here attain both extremes while respecting the full four-color design, all five predator categories, both habitats, and each plot’s predation total. They are possible completions of the published margins. [Counts](counts.json) · [Endpoint certificates](results/witnesses.json)

Birds accounted for 24 identified attacks on white clutches and nine on brown. Predators were unidentified for another 21 white and 14 brown attacks. Even attributing all 14 brown cases to birds and zero additional white cases to birds leaves a one-attack excess among the original equal groups. A per-remaining-clutch comparison can change sign. The hypothetical full-exposure row also allows machinery-destroyed eggs to have subsequently been attacked or spared and assumes other fates would have stayed the same.

## A separate test in naturally incubated plover nests

Kittlitz’s plovers in South Africa cover their eggs with material. Across 35 photographed nests, **34 clutches matched the cover better in color than the average of two control backgrounds five metres away**. In 33 they matched the cover better than both controls. The typical background-to-cover difference ratio was 2.96, using the authors’ avian-vision measure. The original paper established that cover improved color matching and reported no significant survival association. [Troscianko et al.](https://doi.org/10.1002/ece3.2494) · [Original field archive](https://hdl.handle.net/10871/23232)

How well did that within-nest gain rank subsequent predation times? The clutch with the larger gain lasted longer in **181 of 363 comparable nest pairs**, or 49.9% (95% nest-bootstrap interval 31.5% to 69.2%). Eighteen nests suffered recorded predation. A pair contributed only if one nest was attacked before the other nest’s last observed day. Requiring more than two days of separation gave 153/310, or 49.4%. The 15-event subset excluding presumed nonvisual predation gave 148/312, or 47.4%. The wide intervals admit meaningful associations in either direction and reflect the small, censored cohort. [Nest-level methods](methods.md) · [All four analyses](results/plover.json)

![Partial-identification bounds in the partridge experiment and discrimination of predation times in natural plover nests](predation.png)

The studies measure different steps in a proposed evolutionary explanation. The experimental nests identify a color-associated attack difference in this deployment. The natural nests show how strongly parental behavior can alter the color match predators see. Neither study follows inherited coloration through generations or measures total reproductive fitness.

## Reproduce

The source fetcher verifies the SHA-256 of the field archive and of the original partridge-paper facsimile. Published results contain aggregates and feasible count tables. The plover measurements remain at the authors’ public archive. The optional `--pdf` check uses Poppler’s `pdftotext` to check every transcribed count in both paper tables. The independent verifier uses exact fractions for the bounds and for comparisons of plover color ratios.

```sh
python -m pip install -r requirements.txt
python fetch.py data
python partridge.py counts.json replay
python plover.py data/kittlitz.csv replay
python verify.py counts.json data/kittlitz.csv replay --pdf data/castilla-2007.pdf
python plot.py replay predation.png
```
