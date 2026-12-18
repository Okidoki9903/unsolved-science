# The 2019 footprint announcement gives two months of advance for the twenty-year comparison

The management article reports a three-month advance in Earth Overshoot Day over twenty years and names July 29 as the endpoint. The original Global Footprint Network news release of July 23, 2019 confirms the July 29 date but reports approximately two months of advance over the same period. Its 2019 headline also gives use equivalent to 1.75 Earths.

Working backwards from July 29, the two readings imply roughly September 29 and October 29 for the historical comparison. In non-leap years the two shifts are 62 and 92 days. Inverting the day-of-year index as 365/day implies 1.342 Earths at a hypothetical September baseline and 1.209 at an October baseline, compared to 1.738 at day 210. The implied growth differs by about 14.3 percentage points. This checks why an extra month matters even with the same endpoint.

The two historical baseline dates are calendar-month constructions from rounded prose, not independently observed exact dates. The index conversion approximates accounting years and a rounded published headline; later recalculated historical series use other data vintages.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Day indices and endpoint distances 210 272 302 62 92
210 1.738 Earths under 365/day
272 1.342 Earths under 365/day
302 1.209 Earths under 365/day
Implied increase difference (percentage points) 14.29
```

[Source 1](https://ruj.uj.edu.pl/server/api/core/bitstreams/d4c4c8f4-6a4a-4026-a0ba-883092e0f481/content) · [Source 2](https://www.overshootday.org/content/uploads/2019/07/PressRelease_July23_FINAL.pdf) · [Source 3](https://doi.org/10.7172/1644-9584.84.1)
