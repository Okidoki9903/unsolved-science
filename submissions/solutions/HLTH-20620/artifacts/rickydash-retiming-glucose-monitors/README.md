# How much disagreement between two glucose monitors can retiming remove?

**In 44 people wearing two sensors, 96.0% of the average gap remained even after giving each sensor its best possible within-day time reassignment.** The monitors differed by 34.28 mg/dL at matching minutes and by at least 32.89 mg/dL after reassignment. The participant-bootstrap 95% interval for the fraction remaining was 93.1% to 98.1%. This result describes the two devices worn at two different body sites in CGMacros. [CGMacros data and design](https://physionet.org/content/cgmacros/1.0.0/)

The source study documented differences in the sensors’ mean readings and time in hypoglycemia. This analysis asks how much of their absolute disagreement could disappear if every recorded value stayed the same and only its assigned time changed. It uses 561,158 paired minutes on 391 later days. Forty-four of 45 participants had one training day and at least three later days with 720 or more paired minutes. The remaining participant had two eligible days. Each person and each eligible day within that person received equal weight. [Original study and technical validation](https://doi.org/10.1038/s41597-025-05851-7)

| Comparison on later days | At the same minute | Best possible within-day reassignment |
|---|---:|---:|
| Mean absolute difference | 34.28 mg/dL | 32.89 mg/dL |
| One sensor below 70 mg/dL and the other at or above it | 9.32% of minutes | 9.21% |
| One sensor above 180 mg/dL and the other at or below it | 9.41% of minutes | 8.89% |
| Mean absolute difference after applying the first-day offset | 19.42 mg/dL | 15.99 mg/dL |

![Synchronous disagreement and the smallest possible disagreement after reassignment, by HbA1c group and glucose threshold](agreement.png)

## Why the minimum is exact

Sort each day’s paired observations separately for each sensor, then match equal ranks. For any two readings from one sensor and two from the other, matching smaller to smaller and larger to larger costs at most the sum of the absolute gaps for crossed matches. Uncrossing a permutation repeatedly gives the sorted pairing. It even permits a morning value to be matched to an evening value. For a threshold label, matching all the positives that can be matched leaves exactly the absolute difference between the two positive counts. The optimal pairing can differ between endpoints.

An independently written calculation recovered both continuous and binary endpoints from the raw archive. It integrated the absolute difference of the two empirical cumulative distributions and reconstructed each threshold’s four-cell table. All 45 small exhaustive permutation tests agreed with the general calculation. [Independent calculation](verify.py)

## What survives changes in sampling?

The source authors interpolated the arm-worn Libre Pro’s 15-minute observations and the abdomen-worn Dexcom G6 Pro’s five-minute observations to one minute. Taking every fifteenth minute, the fraction remaining was 95.96% to 96.01% across the 15 choices of starting minute. A separate check paired 28,897 identifiable changes in interpolation slope within two minutes of each other, across 44 people. Its fraction was 95.43%. That selected subset can miss native readings whose adjacent slopes coincide. [Study methods](https://doi.org/10.1038/s41597-025-05851-7)

Two additional checks address day boundaries and extreme readings. Allowing values to be reassigned across the entire held-out record for each wearer left 95.56% of the gap, weighting minutes equally within wearer. Excluding readings outside the common audit band of 40–400 mg/dL left 95.96% in the primary day-weighted analysis. The source had nine Libre minutes and zero Dexcom minutes outside this band. [Additional checks](results/sensitivity.json)

## A fixed offset transferred across days

Adding the first eligible day’s median Dexcom-minus-Libre difference to the later Libre data lowered mean absolute disagreement by **14.85 mg/dL** (participant-bootstrap 95% interval for the reduction 10.16 to 19.43). It lowered disagreement in 37 of 44 participants. The study lacks a longitudinal blood-glucose reference to establish which device was closer to blood glucose. Site, device, interpolation, and persistent within-person differences could all contribute. Neither the timing calculation nor the offset establishes clinical accuracy or the safety of changing a sensor reading. [Paired-sensor variability in another cohort](https://doi.org/10.1093/clinchem/hvac192)

## Reproduce

Use Python 3.11. The download is approximately 627 MiB. The fetcher verifies the SHA-256 listed by PhysioNet. The package publishes aggregate results, the analysis code, and the retrospective protocol. CGMacros 1.0.0 was created by Ricardo Gutierrez-Osuna, David Kerr, Bobak Mortazavi and Anurag Das and is distributed under CC BY-NC-SA 4.0. [Dataset citation](https://doi.org/10.13026/3z8q-x658) · [PhysioNet](https://doi.org/10.1038/s44360-026-00096-z)

```sh
python -m pip install -r requirements.txt
python fetch.py data.zip
python analyze.py data.zip replay
python verify.py data.zip replay
python sensitivity.py data.zip replay
python plot.py replay/results.json agreement.png
```

## Independent timestamped record

Seven public Open Humans members had numeric Nightscout sensor-glucose entries. One had overlapping Dexcom- and Medtronic-labelled streams. Nineteen uniquely matched pairs within two minutes differed by 12.63 mg/dL on average, and the same mean gap remained after optimal one-to-one reassignment. The observed overlap spans part of one day and the physical sensor identities are unverified. [Sources, assumptions, exact results and independent SQL check](./openhumans/README.md)

## Independent controlled bench cohort

Eight identified sensors were tested in two groups of four on consecutive days in a common glucose flow chamber. In the four runs, 99.59% to 100% of the aggregate sensor-to-sensor discrepancy remained after the best one-to-one reassignment. One individual pair had much smaller absolute differences and retained 80.00% on the first day and 67.03% on the repeat day. Comparing all four sensors on the same retained observations gave a joint remaining fraction of 99.53% to 100%. The experiment used one CGM system and no human participants. [Protocol, exact results and independent verification](./bench-7297/README.md) · [Primary study](https://doi.org/10.3390/s26227297)

## Independent 18-person arm–wrist cohort

In 2,871 timestamped test pairs from 18 people, the best reassignment within each person left 68.46% of the average arm–wrist disagreement using the time-series labels. The source workbook reverses two wrist-model labels across panels for one person's 132 observations. Using the two corroborating secondary panels gives 55.63%, and omitting that participant gives 53.62%. Six of the same people returned more than two months later. Their 745 test pairs retained 65.42%, with every glucose triple matching across panels. The wrist model was trained on earlier arm readings. This cohort measures disagreement with a training-linked comparator. [Results, label audit and reproducible code](./adaptive-74531/README.md) · [Primary study](https://doi.org/10.1038/s41467-026-74531-w)

## Three commercial monitors in six adults

Two independent PDF engines recovered all 19,010 wearable marks from twelve 48-hour experiments. At the two-minute time tolerance five adults supplied nine visits with all three device comparisons. The 11,371 pair observations had an equal-visit mean absolute difference of 32.44 mg/dL, of which 21.79 mg/dL (67.15%) survived optimal within-visit reassignment. At 150 seconds all twelve visits contributed, and 67.63% remained. The plotted time increment is about 13 seconds. Trial staff calibrated the devices against common venous measurements. [Methods, coverage and independent replay](./damiano-2013/README.md) · [Damiano et al.](https://doi.org/10.2337/dc12-0070)

A 15-minute limit on each reassigned pair left 99.64% of the two-minute cohort’s original mean absolute difference. All 345 time-restricted assignment minima and 69 critical radii have independent checks. [Finite-time results and proof](./damiano-2013/displacement.md)

## Independent bilateral Libre Pro cohort

In 13 Minnesota adults wearing a Libre Pro on each arm, the mean difference across 54,176 matched pairs on 677 days was 11.56 mg/dL. At least 10.33 mg/dL (89.31%) remained after unrestricted within-day reassignment of the same readings. A 15-minute limit left 99.9945%, with only the original pairing feasible on 565 days. The source contains preprocessed native meter timestamps with glucose restricted to 65–250 mg/dL, exclusive. Two stored layouts and two matching algorithms reproduced the result. [Evidence, limitations and replay](./tucker-bilateral/README.md) · [Primary study](https://doi.org/10.1177/19322968211018246)

## A calibrated sweat ring and a commercial CGM

Seven published runs from two people supplied 234 paired clock times. The equal-participant gap was 17.79 mg/dL at the same time, 17.65 mg/dL (99.21%) after the best reassignment within 15 minutes, and 10.07 mg/dL (56.60%) with unrestricted within-session reassignment. Only two runs permitted alternative 15-minute matches. Omitting a CGM cell reported as 6 mg/dL left 55.68% of the gap under unrestricted matching. The ring estimates blood glucose from sweat using personal calibration. [Results, source-cell sensitivity and replay](./charm-ring/README.md) · [Saha et al.](https://doi.org/10.1038/s41467-026-75980-z)

## Independent Lausanne bilateral Libre Pro cohort

Five Lausanne participants each wore a blinded Libre Pro on each arm. Across 4,496 pairs on 48 eligible participant-days, the mean absolute difference was 0.35986 mmol/L (6.48 mg/dL). Unrestricted within-day reassignment left 0.26703 mmol/L (4.81 mg/dL), or 74.20%. A 15-minute limit allowed only the original pairing on all 48 days. The two source clocks were four or five minutes apart on the primary matches. A second implementation verified all 219 participant-day/tolerance cells from the independent Zenodo copy. A 60-minute window left 89.45%, and the median window needed to reach the unrestricted minimum was 8 h 45 min. [Exact windows and certificates](./lausanne-multisensor/windows.md) [Analysis, limits and replay](./lausanne-multisensor/README.md) · [Primary study](https://doi.org/10.1016/j.crmeth.2023.100545)


## Three commercial monitors in the 2014 Boston experiments

In 24 separate 48-hour experiments, the printed device summaries bound the disagreement under any one-to-one pairing retaining all readings of the shorter stream. The equal-person, equal-device-pair average is at least 8.09 mg/dL even after assigning zero lower bounds to two figures without independent image checks. All 24 legend texts give 9.0358 mg/dL. The bounds allow glucose-dependent selection and arbitrary reordering. The cohort's two-minute and 15-minute measurements still need the individual device clocks and readings. [Proof, source checks and replay](./damiano-2014/README.md)
