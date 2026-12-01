# Retrieving held-out cognates from masked Linear B and Ugaritic

On a confirmation split, the closest Greek word returned by the model was an annotated cognate for 27 of 120 Linear B queries. The closest Hebrew word was an annotated cognate for 34 of 290 labeled Ugaritic queries. A repetition-pattern edit-distance baseline had zero first-choice hits on each script. Both models searched all 1,418 Greek or 39,451 Hebrew target word types.

| Confirmation sample | Labeled / total queries | Model Top-1 | Baseline Top-1 | Model Top-5 | Baseline Top-5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Linear B to Greek | 120 / 120 | 27 | 0 | 45 | 1 |
| Ugaritic to Hebrew | 290 / 950 | 34 | 0 | 70 | 1 |

### What the model sees

The evaluator puts source types with any shared annotated target in the same connected component before splitting. The model receives unpaired source types from its fit split, the target vocabulary, and opaque integer tokens. Separate encodings hide symbol identities on both sides. Gold annotations enter only the partition and the scoring step. The method ranks every query. Accuracy uses queries with annotated cognates. The 660 other Ugaritic confirmation queries have unknown correctness.

The first attempt estimated substitutions from sign frequency, initial and final position, mean position, length of the containing word and within-word repetition. It worked for Ugaritic. For Linear B it scored 0/188 and 0/195 first-choice hits on the two initial splits. In that corpus a Greek target word averages roughly twice as many codepoints as a source word. The second attempt used this discrepancy to choose a different representation.

When the ratio of mean target to source length exceeds 1.6, we fit a two-class partition of the target adjacency graph. The smaller class supplies possible syllable nuclei. Each nucleus is combined with its immediately preceding non-nucleus when present. We compare the resulting tokens' sign profiles and their preceding and following token distributions across languages using a soft correspondence matrix. Words are ranked by normalized edit distance. The other branch retains the first model. The reference uses the same normalized edit distance, ranking each word by its pattern of first appearances. The target vocabulary, test queries and tie order are identical for both methods.

The revised model had 48/188 and 47/195 Linear B first-choice hits on the two development splits. The confirmation split selected previously unscored components and refit the model from scratch without their source forms. Those words could have appeared unpaired during earlier fits. In an additional control, we shuffled gold answers among labeled confirmation queries of equal source length. The largest Top-1 hit count among 500 permutations was eight for Linear B and five for Ugaritic. This post hoc control tests one explanation for the gain. The figures in the table use the original labels.

### Evidence and scope

The submitted result concerns word-level retrieval on public deciphered corpora. The baseline is weak. Stronger neural models have been published under different protocols. These results establish neither a new record nor sign-level readings for Linear A or Indus. Independent epigraphic review remains outstanding. [Luo, Cao and Barzilay, ACL 2019](https://aclanthology.org/P19-1303/)

The split and baseline build on the work in the [mask-recovery audit](https://github.com/Okidoki9903/unsolved-science/pull/249), the [public cognate scorer](https://github.com/Okidoki9903/unsolved-science/pull/2943), and the [component-split proposal](https://github.com/Okidoki9903/unsolved-science/pull/3284). This submission implements its own evaluator and model. The model uses the authors' two complete corpora from [NeuroDecipher revision 480bad2](https://github.com/j-luo93/NeuroDecipher/tree/480bad2487820e3737fecfdd108214efa769e34b/data).

### Replay

Run the following command in the artifact directory with a C++17 compiler, curl, Python 3.13 and NumPy 2.5.5. The script downloads the two pinned files only if missing. Both SHA-256 digests are checked before analysis. Absolute paths for the two arguments support execution from any directory.

```sh
sh replay.sh /tmp/opaque-cognate-replay /tmp/opaque-cognate-data
```

On the original CPU, the six revised-model evaluations took 7.24 seconds with one numerical-library thread and no accelerator. The original and revised evaluations, including complete per-variant scores, are in results.jsonl and confirmed.jsonl. Rankings contain the top five model and baseline target indices for every query. Source queries are sorted by their original corpus strings. Target indices follow the SHA-256 sort in benchmark.py. The replay checks the output files byte for byte. It can run offline when the data are present. Cross-platform floating-point and compiler variation remain untested.
