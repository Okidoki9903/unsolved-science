# Vocal-tract shape during spontaneous and voluntary laughter

The published MRI study describes Euclidean distances between vocal-tract shapes. Its archived R code adds the absolute differences along four shape components, which gives Manhattan distance. All **25,704 archived distances** match the Manhattan calculation within 1.5 × 10⁻¹⁴. Recomputing Euclidean distances preserved the main group pattern. Spontaneous laughter was **1.246 times** as far from a speaker’s own vowel reference as voluntary laughter under Euclidean distance, compared with **1.238 times** under Manhattan distance. Four of five speakers showed the ordering under either definition. [Published study](https://doi.org/10.1098/rstb.2021.0511) · [Authors’ analysis archive](https://osf.io/mg8f5/) · [Published shape scores](https://doi.org/10.6084/m9.figshare.20409045.v1)

![Aggregate vowel-distance ratios and condition classification with whole runs held out](laughter-posture.png)

## How much did the definition matter?

The archive describes 8,568 selected, steady-state MRI frames from five speakers, including 2,299 spontaneous-laughter frames, 3,873 voluntary-laughter frames and 2,396 vowel frames. We kept the original four shape coordinates and each speaker’s coordinatewise median reference for each condition. We reconstructed both distances from the publisher’s score table and checked them against the author’s separate archive, using the same speaker and recorded vocalization labels. All source distance triples matched after accounting for row ordering.

| Comparison | Manhattan | Euclidean |
|---|---:|---:|
| Spontaneous / voluntary distance to the speaker’s vowel reference | 1.238 | 1.246 |
| 95% interval resampling the five speakers | 0.961–1.519 | 0.980–1.525 |
| Same ratio with recording runs weighted equally | 1.192 | 1.199 |
| Classifying laughter with reused references, matched run weights | 80.9% | 79.2% |
| Classifying laughter with entire paired runs held out | 71.5% | 71.7% |

For the ratios, frames were averaged within a condition and speaker, then the five ratios were combined with an equally weighted geometric mean. There are 3,125 possible ordered resamples of five speakers. The intervals describe that small cohort. One speaker’s ratio was below one under both metrics. The five individuals are the biological replicates.

Changing the distance definition altered which full-data laughter center was nearest for 279 of 6,172 laughter frames (4.52%). To test classification on different recordings, we held out one spontaneous and one voluntary run together, then estimated both centers on the other runs from the same speaker. There were 41 laughter runs and 84 paired splits. Both conditions, all run pairs and all speakers received equal weight. The two metrics differed on 6.27% of held-out decisions under those weights, despite similar aggregate balanced accuracy. This is a within-speaker check in the published shape representation. The original feature basis and steady-state filtering used all five participants.

## Biological interpretation

Relative distance from vowel posture survives the metric correction at the group level. Its magnitude varies across the five speakers and with recording duration. The fixed recording order and common image-processing basis limit extrapolation. These MRI measurements describe the vocal tract during sound production. Direct observations of neural pathways would be needed to distinguish proposed mechanisms for generating laughter. [Original study and experimental design](https://doi.org/10.1098/rstb.2021.0511)

## Reproduction

Use Python 3.13 with the package versions in requirements.txt. The entry point downloads the publisher’s complete 2.54 MB figure archive and seven hash-pinned byte ranges totaling 229,376 bytes from the authors’ 2.04 GB analysis workspace. These ranges contain the complete R source script and first serialized data table. The program verifies both extracted objects. The complete larger archive’s checksum is recorded from OSF metadata. Only the selected ranges were downloaded and verified.

```sh
python -m pip install -r requirements.txt
python reproduce.py cache rerun
```

The verification implementation uses a second R parser, scalar coordinate distances, and independent held-out and whole-speaker calculations. The package contains aggregate results, methods and code. Original data and software attribution belongs to Belyk and McGettigan and their coauthors. [Data deposit](https://osf.io/mg8f5/) · [Royal Society supplement](https://doi.org/10.6084/m9.figshare.20409045.v1)
