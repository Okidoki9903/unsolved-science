# Can a glucose trend improve early warnings of a sustained low?

Adding a 30-minute trend changed the balance between warnings and false alerts across populations. In the Shanghai type 2 cohort, the fitted trend rule produced 100 fewer false alerts and warned of 17 fewer episodes across 1,165 evaluable sensor-days. In the primary type 1 cohort, it warned of nine additional episodes with one fewer false alert. The type 1 cohort included only 12 people, and its uncertainty interval allows for a loss as well as a gain in sensitivity.

| Cohort | Rule | Episodes warned / eligible | Sensitivity | False alerts / day | Warnings followed by an episode |
| --- | --- | ---: | ---: | ---: | ---: |
| Spain, development, 23 people | Current value | 152 / 339 | 44.8% | 0.499 | 51.4% |
| Spain, development, 23 people | Current value + trend | 142 / 339 | 41.9% | 0.482 | 50.5% |
| Shanghai, type 1, 12 people | Current value | 53 / 146 | 36.3% | 0.252 | 56.4% |
| Shanghai, type 1, 12 people | Current value + trend | 62 / 146 | 42.5% | 0.246 | 60.8% |
| Shanghai, type 2, 100 people | Current value | 132 / 339 | 38.9% | 0.243 | 31.8% |
| Shanghai, type 2, 100 people | Current value + trend | 115 / 339 | 33.9% | 0.157 | 38.6% |

Both rules gave a median 15 minutes of warning among detected episodes in every cohort. Across all monitored segments, the two rules had the opportunity to warn for 339 of 352 observed incident episodes in Spain, 146 of 150 in Shanghai type 1, and 339 of 363 in Shanghai type 2. Gaps, recording boundaries and minimum history requirements account for excluded opportunities.

## What transfers

The primary type 1 sensitivity difference was +6.2 percentage points (paired participant-bootstrap 95% interval −10.6 to +22.7). The difference in false alerts per day was −0.006 (−0.162 to +0.119). In the secondary type 2 cohort, the corresponding differences were −5.0 percentage points (−15.2 to +4.7) and −0.086 false alerts per day (−0.151 to −0.027). These intervals condition on the cutoffs fitted in Spain. Ten of the twelve Shanghai participants classified as type 1 had latent autoimmune diabetes in adults, which limits comparisons between cohorts. [Shanghai cohort methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC9849330/)

Both rules received the same Spanish tuning budget of 0.5 false alerts per monitored day. The selected research score cutoffs were 73 for current glucose and 64 for the projected score. An external replay therefore tests the two fitted rules at their transported operating points. It cannot establish whether one rule would have better sensitivity at exactly equal false-alert rates after recalibration in Shanghai.

## What the data measure

We counted the first of two successive sensor readings below 70 mg/dL, following a reading at or above 70. A valid warning precedes the first low by one or two roughly 15-minute samples. For Spain, we used the earliest available historical FreeStyle export with readings inside the dates declared in its filename and capped it at 14 days from its first in-window measurement. Two exports had empty historical glucose channels. The Shanghai cohorts retained separate visits. No interpolation, insulin records, meals or scan-triggered glucose readings entered the models. The input definitions and analysis choices are recorded in the [protocol](PROTOCOL.md). [Spanish sensor data and collection methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC11214197/) · [Shanghai data](https://doi.org/10.6084/m9.figshare.21600933.v5)

An alert counted as false when the recorded trace lacked a qualifying episode in its warning window. Self-treatment during the original recording could have prevented some episodes, and actual device availability times can differ from historical sensor timestamps. These retrospective recordings measure agreement with subsequent sensor data. They cannot establish symptoms, episodes prevented, or the safety of a device setting.

## Reproduce

From this directory, in a clean Python 3.12 environment with curl available, run the following commands. The download manifest lists all original file URLs, licenses and SHA-256 digests. The final command replays alerts chronologically using an independent counting implementation.

```sh
python -m pip install -r requirements.txt
python fetch.py cache
python evaluate.py cache rerun
python check_counts.py cache rerun/results.json
```

The full results and participant-level counts provide the denominators. This is an empirical contribution to HLTH-20620. The catalog lists a pending problem-specific verifier. [Full results](results.json) · [Participant-level counts](by-participant.csv) · [Catalog source paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC11571508/)
