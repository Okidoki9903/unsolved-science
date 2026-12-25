# HUM-0001 · Masked sign alignment across sites and text categories

An unsupervised bigram matcher recovered **88.4% of Linear B sign types** on unseen Knossos tablets and **72.4% of Ugaritic sign types** on unseen tablets within KTU 1. Across sites and text categories, accuracy dropped sharply. In the original five transfer tests, the bigram matcher recovered **16.7% to 39.4% of sign types** under the first mask. A frequency-normalized variant tested on two fresh target groups failed to improve sign-type accuracy over the original bigram method.

## Benchmark

The reference side uses authentic transliterations from the same language, with intact sign labels. Each target sign is replaced by a meaningless ID, preserving spelling length, repetition, and word boundaries. The matcher receives the anonymized sequences. Tablets are disjoint between source and target. It identifies a one-to-one mapping and is evaluated on the accepted transliteration labels. This isolates a component of the catalog’s proposed benchmark. Cognate alignment and unknown-language decipherment require additional evidence. [DĀMOS](https://damos.hf.uio.no/about/database/) · [Copenhagen Ugaritic Corpus](https://github.com/DT-UCPH/cuc/tree/482a0089d2dbb5d4eafa56976b0806246b83e81d) · [Aegean and Cypriot decipherment benchmark literature](https://aclanthology.org/2024.cl-2.7/)

The preparation retains 2,589 DĀMOS documents with at least one word fully tokenizable by the named Linear B syllabary, and 231 Copenhagen Ugaritic tablets with at least one unambiguously read lexical word. It excludes editorial and damaged entries that fail those criteria. Frequency assignment uses marginal counts. The context method adds word-position statistics and sorted incoming/outgoing distributions, which are invariant under the unknown sign labels. The bigram method refines the context assignment with swaps scored against the reference bigram model.

| Masked target | Target sign tokens | Frequency top-1 | Context top-1 | Bigram top-1 | Bigram top-5 |
|---|---:|---:|---:|---:|---:|
| Knossos, within site | 2,341 | 10.1% | 66.7% | **88.4%** | 94.2% |
| Pylos, from Knossos | 17,553 | 4.2% | **27.8%** | 26.4% | 52.8% |
| Knossos, from Pylos | 10,874 | 2.8% | 28.2% | **39.4%** | 64.8% |
| Thebes, from Knossos and Pylos | 1,155 | 4.6% | 15.4% | **24.6%** | 50.8% |
| KTU 1, within category | 498 | 27.6% | 34.5% | **72.4%** | 100.0% |
| KTU 2, from KTU 1 | 2,218 | 13.8% | **27.6%** | 20.7% | 55.2% |
| KTU 4, from KTU 1 and 2 | 1,002 | 13.3% | **30.0%** | 16.7% | 56.7% |

Table entries weight sign types equally. Top-five candidates are ranked by the cost of swapping an assignment into place with the rest of the final assignment held fixed. A second random mask gave the same bigram top-one accuracy in six rows and reduced Thebes from 24.6% to 18.5%. Among tokens in target word forms absent from the reference, within-domain bigram accuracy was **98.4% in Knossos** and **83.1% in KTU 1**. Repeated reference word forms therefore do not fully account for the within-domain result. The Pylos and KTU 2 transfer sets contain substantially more test tokens than the corresponding within-domain sets.

## Two new transfer targets

The frequency-normalized variant omits marginal-frequency alignment and matches positive context log-likelihood ratios. I chose it after the original transfer results and tested it on two groups that had been unused as references or targets.

| New target | Original context top-1 | Original bigram top-1 | Normalized context top-1 | Normalized bigram top-1 |
|---|---:|---:|---:|---:|
| Mycenae | 8.2% | 4.9% | 6.6% | 4.9% |
| KTU 3 | 40.0% | 60.0% | 30.0% | 3.3% |

These values repeated under both masks. Domain shifts can sharply reduce transfer even in this constrained same-language problem. They can also leave sufficient shared patterns for good transfer, as the original matcher showed on KTU 3. A within-site or within-genre masking score conceals both cases.

## Does the fitting objective prefer the accepted alignment?

For the first mask seed, I scored the accepted alignment directly under the bigram objective. For transfer to Thebes and KTU 4, the fitted alignment had lower loss than the accepted one by 0.107 and 0.129, respectively. Even a global optimizer of this objective would therefore return an incorrect alignment on those cases. For transfer to KTU 2, the accepted alignment had 0.158 lower loss than the fitted one, demonstrating a gap in optimization there. Both directions of Knossos–Pylos transfer have target signs absent in the reference, so they lack a complete accepted alignment in the objective's search space.

## Reproduce

Install Python 3.11+ with NumPy and SciPy. Download the corpus snapshots directly under their original licenses. The bundle redistributes only executable code and aggregate results.

```sh
python -m pip install -r requirements.txt
curl -fL https://github.com/ryanpavlicek/pyaegean/releases/download/damos-corpus-v2/damos-corpus.json -o damos.json
git clone https://github.com/DT-UCPH/cuc.git
git -C cuc checkout 482a0089d2dbb5d4eafa56976b0806246b83e81d
python prepare_corpora.py damos.json cuc/tf/0.4.0 clean.json
for seed in 104199 104207; do
  python benchmark.py clean.json replay-initial-$seed.json --mask-seed "$seed"
  python transfer_benchmark.py clean.json replay-transfer-$seed.json --mask-seed "$seed"
  diff seed-$seed.json replay-initial-$seed.json
  diff transfer-$seed.json replay-transfer-$seed.json
done
python objective_audit.py clean.json objective-replay.json
diff objective-audit.json objective-replay.json
```

DĀMOS is attributed to Federico Aurora and the University of Oslo under CC BY-NC-SA 4.0. The Copenhagen Ugaritic Corpus is attributed to the CACCHT team and contributors under CC BY-NC 4.0. [Pinned DĀMOS export](https://github.com/ryanpavlicek/pyaegean/releases/tag/damos-corpus-v2) · [CUC authors and license](https://github.com/DT-UCPH/cuc/tree/482a0089d2dbb5d4eafa56976b0806246b83e81d)
