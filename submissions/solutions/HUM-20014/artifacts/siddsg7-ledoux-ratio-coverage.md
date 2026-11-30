# HUM-20014 · The harmonic ratio grid covers almost every generic shape at 1% tolerance

Mahbub Rashid’s study reports that the number of harmonic rows rises to 57 out of 62 after replacing irrational proportions with commensurable approximations. The earlier audit identified inconsistent classifications in the table. This follow-up tests how the geometry of the candidate grid changes the background match rate even when the classification is consistent. It compares two rules that a retrospective classification could use. One asks if *any* harmonic candidate lies within a tolerance. The other selects the nearest rational from the entire grid and then tests whether that candidate is harmonic. [Rashid’s article and Table 1](https://kuscholarworks.ku.edu/bitstreams/52f18dc3-591f-4876-bcc4-eb1801b3666f/download) · [Earlier transcription audit](https://github.com/Okidoki9903/unsolved-science/pull/271)

## Results

Fold each aspect ratio to at least 1. Use a symmetric log-distance tolerance of log(1 + t) for relative tolerance t. Use the 31 rational ratios in the original Table 1 column before conversion solely to form three shape bins, with 15, 12 and 4 rows in [1, 2), [2, 4) and [4, 6]. Weight the control distributions by those bin frequencies. For the continuous control draw uniformly in log ratio within each bin. For the integer control count all ordered pairs of side lengths in 1 through *N*, with separate conditioning on the same bins. Define a harmonic candidate by the generator set 2, 3, 5 and 7, omitting the separate equal-tempered √2 convention. Compute continuous coverage by interval union and nearest-grid cells, so the results have no sampling error.

| Rule, 7-smooth harmonic candidates | Control match rate |
| --- | ---: |
| Within 0.25% of any candidate, terms capped at 100 | 52.64% |
| Within 0.50% of any candidate, terms capped at 100 | 82.42% |
| Within 1.00% of any candidate, terms capped at 100 | 99.44% |
| Nearest unrestricted bounded rational is harmonic, terms capped at 100 | 14.41% |
| Exact match, integer side lengths 1–12 and candidate terms capped at 100 | 84.97% |
| Exact match, integer side lengths 1–60 and candidate terms capped at 100 | 33.43% |

The direct rational rows contain 30 exact 7-smooth ratios out of 31 with terms capped at 100. That observation describes selected rows of Rashid’s analysis. The integer-grid controls show how strongly exact prevalence can depend on the side-length distribution. Neither control is an estimate of the proportions in eighteenth-century buildings, and the 57/62 published statistic uses a different approximation procedure from the tolerance calculation. The artifact also reports smaller term caps and the alternative generator set 2, 3 and 5.

## Proposed benchmark adjustment

Freeze the aspect-ratio extraction, selection of control plans, term bound, distance, tolerance and candidate-selection rule before scoring. Report the matched baseline under the identical rule. For historical inference, compare the Ledoux measurements with independently selected plans or a geometry-preserving control that accounts for construction grids and for several measurements sharing one building. Keep the classification of a proportion separate from a claim about design intent.

## Reproduce

Use Python 3.9 or later. The program fetches and checksums the earlier audit’s Table 1 transcription and reads its data without executing the file. Pass `--fixture` to use a downloaded copy.

```bash
python3 siddsg7-ledoux-ratio-coverage.py > ledoux-replayed.json
diff -u siddsg7-ledoux-ratio-coverage-results.json ledoux-replayed.json
```
