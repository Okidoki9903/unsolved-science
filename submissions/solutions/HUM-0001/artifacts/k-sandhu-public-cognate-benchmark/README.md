# HUM-0001 public cognate retrieval benchmark

HUM-0001 calls for Top-1 and Top-5 alignment accuracy but leaves the query denominator and abstention policy unspecified. The published Ugaritic release marks many source forms with `_` on the target side. Two diagnostic oracles get the same perfect scores on every annotated pair. One abstains where the dataset supplies no target and the other guesses for every such query. On the fixed evaluation split, that is **0 versus 1,027 unsupported-by-annotation outputs**. Both oracles read the gold labels for this demonstration.

The evaluator pins the two files from the published *Neural Decipherment* release and defines the candidate inventory, query split, coverage and retrieval metrics in executable form. It uses these released corpora for public development. Independent evaluation of blind sign recovery still needs independent transcriptions and overlap checks. [Luo, Cao and Barzilay (2019)](https://aclanthology.org/P19-1303/) · [Pinned corpus files and format](https://github.com/j-luo93/NeuroDecipher/tree/480bad2487820e3737fecfdd108214efa769e34b/data)

## Reproduce

From the repository root, run this with Python 3.10 or later and network access. It fetches the two data files at the pinned revision, checks their SHA-256 hashes, and prints aggregate JSON. `--data-dir` accepts a local directory containing the same byte-for-byte inputs for an offline run. The contribution includes its code and aggregate results. The corpora are fetched from the author repository.

```sh
python submissions/solutions/HUM-0001/artifacts/k-sandhu-public-cognate-benchmark/benchmark.py
```

The expected output is [results.json](results.json). The built-in reference ranker prefers exact within-word repetition patterns, then orders remaining targets by absolute length difference. Ties use target length and/or fixed target ID in deterministic order. It uses only the masked source forms and the target word list. The units are Unicode code points in the provided files. These scores measure word retrieval.

| Dataset | Paired evaluation forms | No annotated target | Target vocabulary | Top-1 hits | Top-5 hits |
|---|---:|---:|---:|---:|---:|
| Linear B → Greek | 183 | 0 | 1,418 | 1 | 2 |
| Ugaritic → Hebrew | 420 | 1,027 | 39,451 | 1 | 2 |

## Score a model

Add `--export-inputs inputs.json` to save a local gold-free input bundle. Each dataset key (`linear_b` and `ugaritic`) contains `dev`, `evaluation`, and `targets`. The source entries map query IDs to opaque sign arrays. The target entries map candidate IDs to source-release target forms. The split holds out the first fifth of deduplicated source forms in the protocol's SHA-256 ordering, rounded down. The candidate inventory contains every unique target form in the corresponding file, including target-only rows.

Run the script with `--predictions rankings.json` to evaluate model output. The rankings file has both dataset keys and maps evaluation query IDs to ordered lists of up to five distinct target IDs, such as `{"linear_b":{"s00000":["t00042"]},"ugaritic":{}}`. The IDs here illustrate the format. Use IDs from the exported bundle for an actual run. Omitted and empty rows are abstentions. The benchmark schema and ID lists remain fixed across runs. Public access to the original corpus makes the split and mapping reconstructable.

- Paired-query Top-1, Top-5 and mean reciprocal rank at five use all evaluation queries with at least one annotated target as the denominator, including abstentions. A hit may match any listed cognate. The parser separates `|` variants and combines their annotations by source form.
- Coverage reports how many paired queries got a prediction. A separate count and rate report outputs where the corpus supplies no annotated target. Forms without an annotation have unknown cognate status in this benchmark.
- The synthetic permutation control keeps predictions fixed and shuffles whole annotated target sets within strata with the same source length and gold-set size. The report gives the observed Top-5 hits, fixed-seed null summary, and the plus-one tail fraction over 200 draws. This is a conditional diagnostic for the supplied rankings on the same public vocabularies. Sparse and singleton strata limit its power. Evidence for a decipherment requires independent data and evaluation.

## Prior work and scope

The project already demonstrated synthetic-score inflation and opaque-sign reidentification. This artifact uses the published target annotations to isolate a separate issue in interpreting the score, and supplies a reusable public scorer. The underlying cognate labels and previous research remain attributed to their respective authors. [Synthetic controls and benchmark proposal](https://github.com/Okidoki9903/unsolved-science/pull/60) · [Source-only reidentification audit](https://github.com/Okidoki9903/unsolved-science/pull/249)
