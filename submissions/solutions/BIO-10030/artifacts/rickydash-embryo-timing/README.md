# Can early development tell us how long a later stage will last?

**In fruit flies, knowing how long an earlier stage took cut the error in a later-stage forecast from 56.3 to 26.8 minutes.** Much of that information was shared by embryos imaged together. Giving each fly the early timing of a randomly chosen embryo from the same batch still produced an error of 28.6 minutes. The additional benefit of matching a fly to its own measurements was uncertain. [Batch scores](batches.csv) · [Intervals and exclusions](results.json)

We held out every recording at one measured temperature at a time, then trained on the other temperatures. Each later interval started after the earlier one had ended, with a separately scored landmark between them. This avoids making prediction artificially easy by subtracting a shared timestamp. We set the comparison before scoring the workbook. [Protocol](PROTOCOL.md)

| Mean absolute error in minutes, each imaging batch weighted equally | Fruit flies | Clawed frogs |
| --- | ---: | ---: |
| Constant duration learned from other batches | 216.2 | 399.4 |
| Earlier duration × one fitted ratio, temperature unavailable | 37.8 | **74.8** |
| Temperature alone, including curvature | 56.3 | 87.2 |
| Temperature and the same embryo's earlier duration | **26.8** | 81.6 |
| Temperature and an earlier duration drawn from the same batch | 28.6 | 82.1 |

**Fruit flies.** In 55 embryos from 11 imaging batches at 11 temperatures, the earlier measurement spanned the 13th cleavage through the end of cell elongation. The target was the interval from the beginning of pole cell migration to the end of germband retraction. Adding earlier timing to temperature reduced error by 29.5 minutes (conditional 95% interval, 8.3 to 57.6) and improved 10 of 11 batches. The benefit of assigning each embryo its own timing over a randomly assigned batchmate's timing was 1.8 minutes (−0.3 to 4.4). Holding out only interior temperatures also reduced error, from 32.5 to 17.1 minutes.

**Clawed frogs.** In 122 embryos from 20 batches at 19 temperatures, we used the time from the third through eighth cleavages to forecast the ninth-cleavage-to-late-gastrulation interval. Adding earlier duration to temperature reduced average error by 5.6 minutes, with an interval spanning −14.0 to +25.6. A model using just the earlier duration and a single fitted ratio had the lowest observed error. Which model will perform best in a new laboratory remains open.

## What this says about a developmental clock

At an unseen temperature, an early fly landmark gave a more accurate estimate of later timing than temperature alone. The batchmate control distinguishes this practical result from a stronger claim about an individual embryo's internal clock. Early timing carries information shared across a batch, which can include clutch differences, the imaging environment, and temperature effects missed by the fitted curve. The study cannot separate those explanations or identify a molecular clock.

An earlier catalog audit illustrates how circadian phase can repeat at different developmental ages. This study addresses a separate ambiguity using observed event times. Even when earlier and later time intervals are unambiguous, embryos imaged together can share their predictive signal. [Related catalog contribution](https://github.com/Okidoki9903/unsolved-science/pull/3496)

The two species have different developmental landmarks and timeline lengths. The table supports within-species comparisons. It uses one published study with repeated embryos and relatively few independent temperatures. Missing or unscorable landmarks excluded 19 of 74 fly embryos and 21 of 143 frog embryos in the prespecified temperature windows. The intervals resample temperature groups while holding their predictions fixed. Independent recordings would strengthen the test.

## Reproduce

The analysis reads original event timestamps in minutes from Datasets EV3 and EV4 of Crapse, Pappireddi and colleagues and checks both publisher downloads by SHA-256. Every included pair of durations agreed with the workbooks' accumulated-time columns. The independent program used a block-deletion identity to reproduce all 708 model predictions, then enumerated all 1,221 within-batch donor–recipient pairs. [Primary paper and data](https://doi.org/10.15252/msb.20209895) · [Author analysis code](https://github.com/wuhrlab/ArrheniusAndAnimalDevelopment/tree/d8ee63bed190d7ab510dd626807b307a82422366) · [Individual predictions](predictions.csv)

```sh
python -m pip install -r requirements.txt
python timing.py cache rerun
python check.py rerun
```
