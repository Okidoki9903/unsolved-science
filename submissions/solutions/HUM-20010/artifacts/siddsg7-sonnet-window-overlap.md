# HUM-20010 · Fibonacci windows share enough data to correlate by construction

Section 3 of Ismail A. Mageed’s preprint proposes correlating the density of sonorous peaks at neighboring Fibonacci scales. It leaves the alignment of the windows unspecified. With a common starting point, the small window is entirely contained in the large one. The resulting correlation can be strong even when the signal consists of independent observations. The earlier audit raises the broader problem of choosing controls for scale and meter. This calculation isolates a specific source of positive correlation. [Mageed, Section 3](https://zenodo.org/records/18753186) · [Earlier scale audit](https://github.com/Okidoki9903/unsolved-science/blob/c863d427694e40e6b5414d61c59eab8ab6beb55d/submissions/solutions/HUM-20010/unbowedgod-spec-audit-fibonacci-scale-null.json)

## Derivation

Let independent observations have common variance σ². Take the averages of a window with *m* observations and a window with *n* observations. If they share *q* observations, the two averages have covariance *q*σ²/(*mn*) and variances σ²/*m* and σ²/*n*. Their population correlation is therefore **q / √(mn)**. For same-start nested windows this becomes √(*m/n*). For adjacent disjoint windows it is zero. For neighboring Fibonacci sizes, the nested correlation approaches about 0.786 under independence alone.

The formula describes a population correlation across independent realizations at one aligned pair of positions. Sample correlations calculated across many overlapping positions in a finite poem are dependent estimates and need their own finite-sample control.

## Check on Shakespeare’s sonnets

Convert the 154 sonnets in Project Gutenberg #1041 into a binary phoneme sequence using CMUdict’s first listed pronunciations. Vowels and the liquids L and R count as peaks. Use a common set of valid start positions for each nested/disjoint comparison and omit spans that cross an unmapped word. Keep poems intact and weight each poem equally. The shuffled reference uses 99 within-poem permutations of known indicators, preserving each poem’s peak count and the positions of unmapped words. The comparison widths use the same smaller window and a larger window one phoneme shorter than the Fibonacci width. [Project Gutenberg edition](https://www.gutenberg.org/ebooks/1041) · [CMUdict](https://github.com/cmusphinx/cmudict)

| Window sizes | Expected under independence, nested | Observed, nested | Shuffled mean, nested | Observed, disjoint |
| --- | ---: | ---: | ---: | ---: |
| 8 and 13 | 0.784 | 0.712 | 0.771 | −0.136 |
| 13 and 21 | 0.787 | 0.725 | 0.761 | −0.127 |
| 21 and 34 | 0.786 | 0.698 | 0.723 | −0.197 |
| 8 and 12 | 0.816 | 0.737 | 0.805 | −0.138 |
| 13 and 20 | 0.806 | 0.741 | 0.782 | −0.129 |
| 21 and 33 | 0.798 | 0.709 | 0.738 | −0.194 |

All 154 poems contributed to every row. The dictionary leaves 685 of 17,630 word tokens unmapped. The shuffled signal had a higher mean nested correlation at each tested Fibonacci scale. Modern U.S. pronunciations are a proxy for the historical text. This measures a specific window-density statistic. It does not estimate a fractal dimension, compare verse to prose, or test the stronger hypothesis that the result exceeds a meter-preserving null.

## Proposed benchmark adjustment

Specify window alignment and report an overlap-adjusted baseline. Require the estimator to reproduce the overlap-only correlation on independent synthetic signals and to show that any empirical excess survives a finite-sample null with the same windows. Include disjoint windows and neighboring non-Fibonacci scales. A claim about meter or English poetry more broadly calls for separately designed controls and independent corpora.

## Reproduce

Use Python 3.9 or later. Both source files are checked against pinned SHA-256 hashes.

```bash
curl -fsSLo sonnets.txt https://raw.githubusercontent.com/GITenberg/Shakespeare-s-Sonnets_1041/b6da8a3e73e7081cf71c57e930001d0b92a8f644/1041.txt
curl -fsSLo cmudict.dict https://raw.githubusercontent.com/cmusphinx/cmudict/74790861f652b15e4ac49015a90074ad62a27690/cmudict.dict
python3 siddsg7-sonnet-window-overlap.py sonnets.txt cmudict.dict > sonnet-replayed.json
diff -u siddsg7-sonnet-window-overlap-results.json sonnet-replayed.json
```
