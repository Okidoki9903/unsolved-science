# How many reference choices can change the fitted Lai de l’Ombre stemma?

The score in Jurczak’s recent *Lai de l’Ombre* study counts groups united by shared departures from a chosen reference reading. The study compares the printed and majority references. Here each collation unit can keep its printed reference or designate one of its listed alternatives as the reference. We compute the exact minimum number of such choices needed to change the best-fitting rooted or unrooted arrangement under the shared-departure score.

The primary sample is the release's 755 units for which all seven witnesses are extant. The printed reference uniquely selects the rooted tree with clades AB, CG, DE, DEF and CDEFG, at score 263. There are 11 rootings of this branching pattern and 10,395 binary rooted trees in all. The two outcomes in the table compare a different root on the same branching pattern to all rooted trees, and a different branching pattern to the best of the original pattern’s 11 rootings.

| Units and allowed reference choices | Same pattern, new root ties / wins | Different pattern ties / wins |
|---|---:|---:|
| 755 complete units, any listed alternative | 15 / 16 | 12 / 13 |
| 755 complete units, only a strict majority alternative | 18 / 19 | Impossible / impossible |
| All 843 units in the release, any listed alternative | 17 / 18 | 11 / 12 |
| All 843 units, only an alternative assigned to ≥4 witnesses | 18 / 19 | Impossible / impossible |

The counts also hold when a printed apparatus note is charged once for any number of edited subunits it contains. With strict-majority alternatives on the complete sample, every tree outside the original pattern scores at least nine points behind the original rooted tree under every combination of permitted choices. A different root within the original pattern can win. With any listed alternative, the first pattern replacement in the complete sample pairs E with F by replacing DE with EF. On the unfiltered sample, the first replacement instead substitutes CDEG for DEF.

## Exact bounds and witnesses

At each unit, the explicitly listed groups are its nonprinted reading classes. Witnesses outside those groups form the printed class under the edition’s negative-apparatus convention. Changing the reference from class p to class q adds p to, and removes q from, the scored departure classes. Only proper classes of size at least two can contribute to a tree. No witness is moved between reading classes.

Enumerate binary rooted trees recursively by bipartitioning the leaf set, placing the least leaf on one designated side to avoid counting either order twice. For each challenger and each unit, calculate the maximum improvement in its score relative to the originally winning tree, including the option to leave the unit alone. Unit effects add independently. For costs grouped by apparatus note, sum the per-unit gains within the note. Ordering the gains from largest to smallest gives the exact fewest edits needed by that challenger to equal or overtake the original winner. Any challenger that ties or overtakes the relevant global optimum must at least equal or overtake this one tree. Taking the minimum over the appropriate challengers therefore gives a lower bound.

The verifier then applies the recorded edits, rebuilds all support counts from the reading classes, and scores all 10,395 trees again. The supplied witnesses attain the lower bound in every finite case and meet the global tie or strict condition in the table. When majority replacements cannot change the branching pattern, the summed gain bounds certify the positive margin even if every eligible unit can change.

Jurczak’s method introduces distinct rooted and unrooted objectives. The thresholds above apply to the branching pattern induced by the *rooted* shared-departure optimum. The witness classes themselves stay fixed. The counts quantify sensitivity to reference decisions in a published apparatus and give no independent evidence of manuscript borrowing or new editorial readings.

## Source and replay

The input consists of the release’s corrected `units_v2.json` and its verse-level lacuna list from `results_v3.json`. The primary sample removes all units on a verse listed as missing from any witness, including the release’s two verses with an unreadable siglum. The 843-unit sensitivity result uses the full encoded negative apparatus. The shared-departure objective uses one point per supporting unit with no minimum family-weight threshold. [Jurczak’s preprint](https://arxiv.org/abs/2611.37754) · [Versioned data release](https://doi.org/10.5281/zenodo.24405388) · [Hoenen on contamination](https://doi.org/10.6092/issn.2532-8816/8555)

Run with Python 3.12 or newer and NumPy. The verifier downloads the 21 MB source ZIP and checks its SHA-256 before reading the two input files, or accepts a local ZIP through `--archive`. The results record lists witnesses using page, verse, source note, and subunit.

```sh
python3 verify.py
```
