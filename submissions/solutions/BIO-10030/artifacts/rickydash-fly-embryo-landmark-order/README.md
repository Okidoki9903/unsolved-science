# Can one developmental clock order two landmarks in every fly embryo?

**No single fixed order fits these two landmarks in the observed embryos.** In 161 fruit-fly embryos the head reached a defined stage first. In 173 the gut reached its stage first. Both counts require a gap that would preserve the observed order even if each annotation moved one frame in the adverse direction. Whichever landmark a model puts first universally, it contradicts at least **161 of the 334 embryos with a resolved order**. This also sets a lower bound of **161 out of all 471 eligible embryos**, including those with missing or uncertain times.

The head landmark was when the clypeolabrum and ventral lobes became level. The gut landmark was when the developing midgut became heart-shaped. Kuntz and Eisen previously reported that their average timings cross under different oxygen conditions. Pairing the two annotations within each embryo shows that the two orders also occur on **15 of the 18 individual filming dates**, each at a single temperature and oxygen concentration. Even a rule free to select its own ordering for each of the 18 conditions contradicts at least **64 of the 334** resolved observations. [Original experiment](https://doi.org/10.12688/f1000research.7221.1) · [Authors’ annotated times](https://doi.org/10.6084/m9.figshare.1572474.v5)

![Measured landmark order in every oxygen and temperature group, including unresolved and missing pairs](event-order.png)

## How robust is the order?

The source roster lists 540 positions. Excluding 65 embryos of a second species and four outside the three study temperatures left 471 *Drosophila melanogaster*. Both landmarks had unique numeric annotations in 362. Of these, 28 could change order within the primary one-frame uncertainty allowance. The remaining 109 eligible embryos lacked an unambiguous pair. The analysis retained 25 observed pairs marked as having failed to hatch. Four correction files omitted column headers, and one midgut record gave conflicting times for the same embryo. The parser preserved the headerless observations and treated the conflict as missing.

| Allowed uncertainty per landmark | Head first | Gut first | Paired but unresolved | Minimum contradictions of any fixed order |
|---|---:|---:|---:|---:|
| 0 frames | 171 | 183 | 8 | 171 |
| 1 frame | 161 | 173 | 28 | 161 |
| 2 frames | 154 | 161 | 47 | 154 |
| 3 frames | 145 | 147 | 70 | 145 |

The recording interval was two or five minutes. If the two intervals of possible event times overlap, the pair is counted as unresolved. Treating every incomplete or unresolved pair in the way most favorable to a single order still leaves the stated contradictions. At 22.5 °C and 17% oxygen, at least 13 of 18 rostered embryos (72.2%) were head-first. At the same temperature and 29% oxygen, at most 5 of 31 (16.1%) could have been head-first, even assigning all uncertain embryos to that category.

## How much does the environment predict?

When each filming date was held out in turn, oxygen alone predicted the resolved order with **71.6% balanced accuracy**. Adding temperature and its interaction with oxygen gave **77.2%**, with 134 of 173 gut-first and 124 of 161 head-first embryos classified correctly. All 18 test dates had an oxygen–temperature combination absent from training. The roster provides one date per combination, so a condition-specific effect and a date-specific effect cannot be separated. These are predictions amongst embryos with paired, resolved annotations.

An always-head-first or always-gut-first rule has 50% balanced accuracy on pooled observations. The specified comparator that selected the majority separately in each training fold performed worse, at 28.7%, because holding out a date could change the pooled training majority. Equal weighting of the two signs avoids giving a high score for predicting only the commoner sign.

A strictly increasing developmental clock, even one that speeds up or slows down arbitrarily, preserves the order in which it crosses two fixed thresholds. These observations rule out that simple explanation across every embryo. Variation in landmark thresholds, measurement error beyond the tested allowance, or tissue-specific timing can accommodate mixed orders. The study does not by itself identify which mechanism operates.

## Reproduce the result

The source subset contains the authors’ 36 original correction files for the selected landmarks and their roster, copied byte-for-byte from the CC BY 4.0 Figshare release. The analysis checks the subset’s SHA-256. The optional download command reproduces it from the pinned 146 MB archive. [Source and license](https://figshare.com/articles/dataset/Oxygen_Imaging/1572474/5)

```sh
python -m pip install -r requirements.txt
python analyze.py source/annotations.zip replay
python verify.py source/annotations.zip replay
python fetch.py recreated-annotations.zip
```

The [analysis specification](protocol.md) preceded the event-pair join. The [independent verification](verify.py) re-reads the original tables, reconstructs each pair using interval nonoverlap and rechecks all 18 missing-data bounds and all held-date predictions. A full replay matched the result tables byte-for-byte.
