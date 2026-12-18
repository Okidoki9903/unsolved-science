# NIH dual-monitor retiming follow-up

[PR #3853](https://github.com/Okidoki9903/unsolved-science/pull/3853) found that 95.96% of disagreement remained after optimal within-day reassignment in CGMacros. The [independent NIH cohort](https://pmc.ncbi.nlm.nih.gov/articles/PMC7528568/) comprised 16 adults without diabetes who wore a Dexcom G4 Platinum and a FreeStyle Libre Pro simultaneously. The authors report 27,489 closest-timestamp pairs outside oral glucose tolerance tests.

The data and code component of the cited OSF project contains a 25-file archive from the parent feeding trial. Its two CGM-specific tables contain 40 participant-by-diet summaries and 80 chamber-day summaries. Neither has sensor timestamps or a Libre series. The related OSF archive for a different NIH feeding protocol contains daily means and coefficients of variation, and timestamped meal summaries with an AUC, which also do not provide the paired time series. The ZOE PREDICT 1 cohort has documented parallel wear and its [dataset record](https://agris.fao.org/search/en/providers/125032/records/679ba73c969e37f4376f37b6) describes a request process. The available NIH tables do not permit a replication of the 95.96% result.

## What the published aggregates establish

Across the NIH paper's original pairs, the reported mean signed difference was 12.9 mg/dL. Every permutation of those same pairs' device values, including a permutation within each day, preserves the pooled means. The triangle inequality therefore gives a minimum pooled mean absolute difference of about 12.9 mg/dL. This statement weights every observation equally.

A conditional bound on the fraction follows if the device standard errors are ordinary standard errors of the same 27,489 measurements and the reported correlation is their pooled Pearson correlation. Let (D) denote Dexcom minus Libre, and (s_x,s_y) the two sample SDs. Then
(\operatorname{mean}(D^2)=\operatorname{mean}(D)^2+((N-1)/N)(s_x^2+s_y^2-2rs_xs_y)).
The synchronous mean absolute difference is at most the square root of this second moment. Conservatively allowing for rounding of both 0.12 mg/dL standard errors, the 0.57 correlation and the 12.9 mg/dL mean difference gives a lower bound of **55.36%** on the disagreement retained. The exact pooled optimum, participant-weighted and day-weighted estimate, and any comparison against blood measurements remain unknown. The lower bound is compatible with 95.96% and also with lower values.

## Reproduce the archive inventory and arithmetic

Run the following with Python 3.12 and pandas 2.2.3. It prints schemas and summary counts only. No clinical records are copied into this submission.

```sh
python - <<'PY'
from hashlib import sha256
from io import BytesIO
from itertools import product
from math import sqrt
from urllib.request import urlopen
from zipfile import ZipFile
import pandas as pd

archives = {
    "fsqb7": ("c941c1cd33abb0cf17fb982aaec0fb23da034c94e5b86ec949a0e73704a6fbb8",
              ("dexcomvariation.sas7bdat", "gcmchamberdays.sas7bdat")),
    "2c3sz": ("d4cefa7e976bb6a44ea409727416fe134bdf0339c38e6027f3cd995e3e7e67e2",
              ("cgm.sas7bdat", "cgmmealabsoluteauc.sas7bdat")),
}
for file_id, (expected_hash, tables) in archives.items():
    with urlopen(f"https://osf.io/download/{file_id}/", timeout=60) as response:
        data = response.read()
    assert sha256(data).hexdigest() == expected_hash
    with ZipFile(BytesIO(data)) as archive:
        print(file_id, sorted(archive.namelist()))
        for table in tables:
            records = pd.read_sas(BytesIO(archive.read(table)), format="sas7bdat")
            print(table, len(records), list(records.columns))

# Round outward. The variance expression is convex in each SE
# independently, so a maximum over the rounding box is at a corner.
variance_bound = (27489 - 1) * max(
    x*x + y*y - 2 * 0.565 * x*y
    for x, y in product((0.115, 0.125), repeat=2)
)
# d/sqrt(d*d + v) increases with the positive mean d.
fraction_bound = 12.85 / sqrt(12.85**2 + variance_bound)
print(f"Lower bound on pooled fraction retained: {100*fraction_bound:.4f}%")
PY
```
