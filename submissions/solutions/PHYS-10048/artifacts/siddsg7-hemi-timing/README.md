# When a constant lag fails to align hemispheric sunspot cycles

The north reaches one quarter of its accumulated cycle activity before the
south in every tested version of Solar Cycles 16 and 24. The south reaches
three quarters first. In Cycle 16 the north is ahead by 4–5 months at the
first threshold and the south is ahead by 6–8 months at the second. In
Cycle 24 these ranges are 9–10 and 7–8 months. In both cycles, the north
leads by at least three months for more than 30% of central cumulative
activity levels, and the south does so for more than 30%.

This is an exact comparison of 10,478 individual profiles across Solar
Cycles 12–24. For each cycle we use every reconstruction or paired series
in Catalog B with sufficient data and both its unsmoothed and smoothed
forms. The two endpoints vary independently by any integer offset in
−6 to +6 months relative to the SILSO minima, yielding 169 intervals per
eligible column pair. The 62 eligible cycle and series combinations use
the composite, the area reconstruction, the recalibrated Temmer data and
the SILSO series wherever the complete endpoint range is available. These
are related series and sensitivity cases within each cycle.

The best constant lag in Cycle 24 still leaves 7.50–7.85 months of RMS
timing mismatch across the central 80% of accumulation. Even when omitting
any tenth of those central levels, any fitted lag has to miss at least one
retained level by at least 10 months. The shortest interval containing
90% of the central lags has width 20–21 months in every tested version.
Cycle 24 is the only cycle in this test whose minimum such width is 20
months. Allowing both a shift and a positive time scaling reduces the
Cycle 24 RMS mismatch to 2.48–2.72 months. For Cycle 16, time scaling
reduces the range from 4.78–5.42 to 0.76–1.02 months.

## Exact calculation

Within an interval from the chosen start month inclusive to the chosen
end month exclusive, divide each hemisphere's monthly counts by its own
total. For a cumulative fraction q, let N(q) and S(q) denote the first
months reaching q in the northern and southern distributions. The signed
lag is S(q) − N(q), so positive values mean the north leads. A tenfold
encoding of the published one-decimal-place numbers yields exact integer
weights. The verifier uses the least common multiple of the two totals
and 10 as a common integer mass scale.

Merge the breakpoints of the two cumulative distributions. The quantile
months and their lag are constant within each resulting cell. Restrict the
cells to q from 0.1 to 0.9 for the main calculation. Fitting the lag in
squared error yields its mean with residual variance equal to its
variance across these cells. Minimizing absolute error gives a weighted
median. Allowing a positive scale on the northern time axis gives a
weighted least-squares slope of Cov(N,S)/Var(N) and intercept
E[S] − slope × E[N]. The slopes are positive in every analyzed profile.

A lag tolerance r covers a set of levels precisely when their individual
lags belong to an interval of width 2r. Sort the integer lags and find the
shortest interval containing the target mass. The replay checks that the
reported width suffices and that every interval one month narrower fails.
At the published boundaries it also compares the full-cycle absolute
quantile loss after median-lag alignment against the independent discrete
CDF formula.

## Prior work and scope

Veronig et al. report phase differences between the two hemispheric peaks
and give the base data used here. Norton and Gallagher compare lag in
rising, maximum and declining stages. Muraközy and Ludmány compare five
phase indicators including a center-of-weight measure and discuss an
intracycle change of lead in Cycle 16. The new quantitative contribution is
the full normalized quantile comparison, bounds across all the stated
cutoffs and source variants, and the optimal shift and affine residuals.
The comparison concerns the shape of observed sunspot activity within
these assigned months. The fitted slope is descriptive and cannot
identify a mechanism or measure the time evolution of polar magnetic
fields.

Sources: WDC-SILSO, Royal Observatory of Belgium, Brussels,
[DOI 10.24414/qnza-ac80](https://doi.org/10.24414/qnza-ac80).
[Veronig et al.](https://arxiv.org/abs/2107.00553),
[Norton and Gallagher](https://arxiv.org/abs/1001.3186),
[Muraközy and Ludmány](https://academic.oup.com/mnras/article/419/4/3624/2908093),
and [SILSO cycle minima](https://sidc.be/SILSO/cyclesminmax).

## Replay

From the artifact directory, download the two source files from SILSO and
run the Python 3 standard-library verifier. The script checks the
published input hashes and replays the exact comparisons in
`results.json`. Rational values are saved as numerator and denominator
pairs. RMS values in the prose are rounded square roots of those ratios.

```sh
mkdir -p inputs
curl -fLsS https://sidc.be/SILSO/DATA/HEMI/Veronig/Catalogue_B.txt -o inputs/catalogue-b.txt
curl -fLsS https://sidc.be/SILSO/DATA/Cycles/TableCyclesMiMa.csv -o inputs/minima.csv
python3 verify.py --input-dir inputs
```
