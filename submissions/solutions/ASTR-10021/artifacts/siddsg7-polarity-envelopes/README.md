# Sensitivity of Hale-law classifications to latitude reference choices

The deduplicated ARISE v4.0 release has 2,854 detected magnetic regions from Carrington rotations 1909–2303. Under a calendar-based cycle assignment and the heliographic equator, 146 have opposite leading polarity. Among 2,717 detections with at least one degree of longitudinal ordering and outside the cycle-transition bands, there are 111 such reversals. Allowing the latitude boundary to shift anywhere within five degrees leaves at least 111 with one shared boundary, 108 with one boundary per cycle, or 98 with one independently chosen boundary per rotation. In the last case the minimum consists exactly of the reversals whose whole-region centroids already lie more than five degrees from the equator.

## Inputs and definitions

The input is the v4.0 tagged spreadsheet of flux-weighted polarity centroids. Use the western centroid as the leading polarity, with westward displacement given by the shortest signed difference of Carrington longitudes. The positive centroid leads if its longitude minus the negative centroid's longitude, wrapped to \([-180^\circ,180^\circ)\), is positive. Heliographic longitude increases westward. Longitude separation in the cuts is the absolute wrapped angle multiplied by the cosine of the absolute whole-region latitude. The north expects positive leading polarity in cycles 23 and 25 and negative in cycle 24. The south reverses that convention. [ARISE v4.0 archive](https://doi.org/10.5281/zenodo.18830004) · [ARISE detection method](https://doi.org/10.3847/1538-4365/acef1b) · [Heliographic coordinates](https://fits.gsfc.nasa.gov/wcs/coordinates.pdf) · [Cycle-24 polarity example](https://doi.org/10.1051/0004-6361/201834627)

Start the calendar-based cycle assignments at CR 2078 and 2225, corresponding to the SILSO minima in December 2008 and December 2019. Exclude all observations within 13 Carrington rotations on either side of each boundary from the primary sensitivity calculation. This avoids letting a reversal stand solely on an old-versus-new assignment near the minima. Alternate thresholds remain in the output. The deduplicated workbook's introductory prose names an earlier endpoint, CR 2290. The analysis reads and verifies the actual row endpoints, 1909 and 2303, which agree with the v4.0 release documentation. [Cycle minima](https://www.sidc.be/index.php/SILSO/cyclesmm) · [Carrington-rotation cycle markers](https://cpaess.ucar.edu/sites/default/files/meetings/2021-whpi/agenda-uploads/luhmann-presentation.pdf#page=3)

## Exact bounds for shifted boundaries

A latitude cut \(b\) assigns north when the centroid is at or above \(b\). Each observed classification can change only when \(b\) crosses its latitude. Starting from \(-\delta\), sort the centroids inside \([-\delta,\delta)\). Whenever the cut crosses a tied group, add one for each member changing from matching to reversed and subtract one for each member changing in the other direction. The smallest and largest running totals give the exact range. Independently evaluating the endpoints and interval midpoints reproduces each range. If groups can choose their cuts separately, their minima and maxima add because each group's choice is unconstrained by the others.

| Allowed shift | One shared cut | One cut per cycle | One cut per rotation |
| --- | ---: | ---: | ---: |
| ±1 degree | 111–113 | 111–113 | 110–115 |
| ±3 degrees | 111–133 | 108–133 | 105–146 |
| ±5 degrees | 111–178 | 108–185 | 98–220 |

These are sensitivity envelopes for bounded latitude cuts. The rotation-specific calculation permits a flexible cut picked after seeing the labels, providing a lower bound even under that favourable adjustment. It does not estimate the Sun's physical magnetic equator. A fixed shift to +5 degrees removes 9 of the 111 original reversals and adds 76 former matches. Thus counting only relabelled reversals would miss a much larger movement in the other direction.

The least angle-dependent sample keeps the cycle-transition exclusion, the one-degree longitude threshold, and both polarity centroids more than five degrees into the same hemisphere. It retains 96 reversals among 2,549 regions. Requiring the weaker absolute polarity flux to be at least half the stronger retains 79 among 2,288. The alternate workbook with repeat detections included gives the same qualitative pattern, with 108 latitude-insensitive reversals on 2,792 regions under the whole-centroid cut.

## Relation to the axial dipole

Among the 98 reversals with whole-region centroids more than five degrees from the equator, 57 also have the modeled final axial-dipole sign expected for a normally tilted Hale-law region of that cycle. These are separate geometric and transport quantities. The 98 account for 6.18%, 2.39% and 3.67% of the summed absolute modeled final contributions in the filtered samples of cycles 23, 24 and 25, respectively, using the v4.0 documentation's factor of 1.36 for HMI values from CR 2097 onward. Sums of absolute contributions describe magnitude without the cancellation or timing needed to infer any net effect on the polar field. [ARISE dipole-parameter method](https://doi.org/10.3847/1538-4357/ad5b5f) · [v4.0 calibration notes](https://github.com/Wang-Ruihui/A-live-homogeneous-database-of-solar-active-regions/tree/v4.0)

The counts measure reversed ordering of **automatically detected flux centroids**. They can include complex regions that would fail a manual bipolar-sunspot or magnetic-connectivity criterion. The surviving fraction sets a target for manual checks and rules out a bounded latitude shift as a complete explanation of this sample's reversed orderings. It leaves the physical causes open. [An independent manual-catalogue approach](https://academic.oup.com/mnras/article/512/1/1365/6543714)

## Reproduction

Use Python 3 with NumPy and openpyxl. The verifier checks both workbook hashes and reports aggregate results. It also cross-checks the sign of each wrapped longitude against the sine of the unwrapped difference.

```sh
base='https://raw.githubusercontent.com/Wang-Ruihui/A-live-homogeneous-database-of-solar-active-regions/v4.0'
curl -fL "$base/database_remove_repeat_ARs.xlsx" -o deduplicated.xlsx
curl -fL "$base/database_allARs.xlsx" -o all-rows.xlsx
python3 verify.py deduplicated.xlsx all-rows.xlsx > /tmp/astr-10021-replay.json
cmp results.json /tmp/astr-10021-replay.json
```
