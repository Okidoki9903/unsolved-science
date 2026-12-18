# FY2012–18 tip growth reproduces the quoted 76%; shifting the baseline changes the annualized comparison

The paper gives a 76% rise in SEC whistleblower tips from 2012 to 2018. The inspector general’s report 575 reproduces the annual program counts reported to Congress. The four endpoint values used here are 3,001 (FY2012), 3,238 (FY2013), 5,282 (FY2018) and 5,212 (FY2019).

FY2012–18 grew 76.01%, a compound rate of 9.88% per fiscal-year interval. Moving the baseline one year later lowers cumulative growth to 63.13% but raises the annualized rate to 10.28%. Keeping the original baseline and extending through FY2019 instead lowers the annualized figure to 8.21%. The direction of a window change therefore depends on whether the analyst compares the cumulative or annualized number of tips.

Program tip counts are administrative events. They cannot identify the number of unique reporters, prevalence of misconduct, or mechanism behind reporting. The exercise reproduces a trend cited by the authors.

Run `python3 verify.py` in this directory. The reproducible output is

```text
[((2012, 2018), (76.01, 9.88)), ((2013, 2018), (63.13, 10.28)), ((2012, 2019), (73.68, 8.21))]
```

[Source 1](https://ora.ox.ac.uk/objects/uuid:ef83b327-a60e-4a1a-b154-2a6932137219/files/rr781wg24t) · [Source 2](https://www.sec.gov/files/secs-whistleblower-program-additional-actions-needed-report-no-575.pdf) · [Source 3](https://www.sec.gov/about/reports-publications/2019-whistleblower-annual-report) · [Source 4](https://doi.org/10.1177/2631787720969697)
