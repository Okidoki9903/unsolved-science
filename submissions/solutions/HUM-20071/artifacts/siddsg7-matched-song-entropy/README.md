# Dance and lullaby spectral entropy within shared languoids and regions

In the Expanded Natural History of Song Discography, the maximum number of disjoint dance–lullaby pairs sharing both the recorded Glottocode and region is **33**, across 28 languoid–region strata in 23 regions. Over every maximum pairing, the mean dance-minus-lullaby spectral entropy is **0.04492 to 0.06613**, in the units of the released acoustic extraction. Between **23 and 28 of the 33** individual pairs favor dance, depending on the pairing.

This extends the published comparison across and within broad language families to finer matches. Selecting only one pair per stratum gives a mean difference of 0.04118 to 0.07444. Removing any one region and recomputing the best attainable pairing leaves a minimum difference of 0.03964. Mapping recorded dialect labels to the closest language ancestor gives 34 pairs and a difference of 0.04106 to 0.06165. Family-level labels, which can occur in the corpus, are excluded from that ancestor analysis.

## Conflicting released labels

The final article analysis table, the authors’ separate metadata CSV, and the D-PLACE raw corpus table share the same 1,007 song IDs. They differ in at least one context, region or Glottocode for 23 records. Eleven of those records have a label difference relevant to the dance–lullaby comparison. Keeping any whole-record metadata label triple from any of those releases for each song independently gives 3,072 distinct codings. The maximum matched panel contains 33 to 37 pairs. The mean difference is **0.04448 to 0.07146** over all codings and maximum pairings, and remains at least 0.03934 even after dropping any one region. If the matched sample is restricted to songs with identical labels in all three releases, it still supports 33 pairs and a difference of 0.04492 to 0.06393.

The result record also gives all 45 context-pair comparisons under the final labels, on their own matched strata. The mean entropy for lullabies is lower across all optimal pairings against eight of the other nine contexts. For healing versus lullaby the range spans zero, from −0.00166 to 0.03452 on 14 pairs. These comparisons use different recording sets and give no common ranking across contexts.

## Exact bounds

A stratum with a records from the first context and b from the second can contribute exactly min(a,b) disjoint pairs. For a fixed pair count within the stratum, the sum of differences depends only on the selected records. Taking the smallest eligible values on one side and largest on the other attains the minimum, and reversing those selections attains the maximum. Strata use disjoint song IDs, so the local extrema combine exactly. Values are read as rational numbers from the published feature CSV.

For the number of pairs favoring dance, first form the bipartite graph of strictly favorable edges. Its maximum matching can be extended to a full-cardinality pairing using the remaining records because every song on one side can pair with every song on the other within its stratum. To find the minimum favorable count, maximize the matching of nonfavorable edges, including ties, and subtract from the full cardinality. An ordered greedy matching and an augmenting-path implementation agree on both edge types in every stratum checked.

The acoustic feature is a released summary of fixed audio excerpts. Matching uses encoded labels, which sometimes name dialects or families. The archive samples ethnographically sourced recordings and supplies a primary function label for each song. The analysis establishes pairing and annotation sensitivity in this corpus. It does not identify a causal effect of performance context or generalize to songs outside this sample.

## Source and replay

Use Python 3.12 or newer and run `python3 verify.py`. The script fetches and hashes five pinned text tables, or accepts them in a local directory with `--input-dir`. No audio is required. [Bertolo et al., Figure 4](https://doi.org/10.1162/opmi.a.4) · [Authors’ analysis release](https://github.com/themusiclab/nhs-expanded/tree/a9233d12fa7b7fbe3f6ebc422caed4655d057b12) · [D-PLACE corpus release](https://github.com/D-PLACE/dplace-dataset-ccmc/tree/a350265d9befa96dc5c9faa73c9068cf457b4778) · [Strohm's Balzan project](https://doiserbia.nb.rs/Article.aspx?id=1450-98141927015S)
