# Repeat spectra preserve the Balmer-break and [O III] rank contrast

The de Graaff et al. Little Red Dot release has 181 JWST/NIRSpec
spectra of 146 objects. The study reports a strong anticorrelation
between [O III] λ5007 equivalent width and Balmer-break strength,
and provides repeated spectra and multiple images for some objects.
Here each object contributes exactly one measured spectrum, with all
available alternatives admitted. A fixed cohort for each diagnostic
contains the objects for which the authors' preferred spectrum has
both measurements. Within that cohort only spectra with both
reported medians are eligible.

For the 144 objects in the oxygen analysis, 27 have multiple eligible spectra.
Across every admissible set of spectra, Kendall τ-a for [O III] equivalent
width against the break is **−0.519 to −0.427**. Its absolute line luminosity
has a much weaker negative association, **−0.140 to −0.041**. Comparing
the two associations on the same 144 objects and with the same spectral
choices, luminosity minus equivalent width is **0.350 to 0.414** in
τ-a. The contrasting associations therefore survive adversarial selection
among released spectra. This does not by itself identify the emission
mechanism or explain the difference between a line divided by continuum
and an absolute line luminosity.
[Source paper](https://doi.org/10.1093/mnras/stag1567) ·
[Source catalogue, version 2](https://doi.org/10.5281/zenodo.21977747)

| Quantity associated with Balmer break | Objects | Preferred spectra τ-a | All eligible choices | Within-redshift comparisons |
|---|---:|---:|---:|---:|
| [O III] λ5007 EW | 144 | −0.503 | −0.519 to −0.427 | −0.505 to −0.422 |
| log [O III] λ5007 luminosity | 144 | −0.110 | −0.140 to −0.041 | −0.128 to −0.027 |
| Total Hα equivalent width | 137 | 0.046 | 0.017 to 0.096 | 0.030 to 0.099 |
| Total Hα/Hβ decrement | 137 | 0.288 | 0.216 to 0.329 | 0.243 to 0.337 |
| Oxygen luminosity τ-a minus EW τ-a | 144 | 0.393 | 0.350 to 0.414 | 0.353 to 0.420 |

The within-redshift column counts only pairs in the same fixed band
z < 4.5, 4.5 ≤ z < 6 or z ≥ 6, where z is taken from each preferred
spectrum. Restricting alternatives to within 0.5 arcsec of the preferred
spectrum's sky coordinates gives [−0.519, −0.429] for [O III] EW and
[0.350, 0.414] for the paired contrast. Excluding nonpositive break
medians gives [−0.540, −0.453] and [0.364, 0.425], respectively.

## Exact endpoint calculation

A concordant source pair contributes +1, a discordant pair −1, and a
pair tied on either axis 0. Divide the total by the number of tested
pairs. For the paired oxygen contrast, subtract the two pair scores
before optimization, so each endpoint has one common choice of all
spectra.

Singleton objects contribute a constant and a cost per option of each
multiply observed object. The remaining costs depend on two options at
a time. For each branch in an integer minimization, add all assigned
costs, the minimum combined unary cost of each unassigned object
including its edges to assigned objects, and the independent minimum
of each unassigned pair cost. This is a lower bound on any completion
of the branch. A branch whose lower bound reaches the best witnessed
score cannot improve it. Negating all costs gives the exact maximum.
The verifier decodes the publisher's duplicate-file groups, checks
that each object has one primary spectrum, and checks each endpoint
by rebuilding its full source-pair sum. In `results.json` the witness
maps zero-based FITS row numbers from preferred spectra to replacements.

Run with Python 3.11+, NumPy and Astropy.

```sh
curl -fL 'https://zenodo.org/api/records/21977747/files/deGraaff2026_mnras_lrds_withdups_blackbody_eline_fits.fits/content' -o lrds.fits
python verify.py lrds.fits
```

These are finite-catalogue bounds using point summaries. They do not
marginalize the spectral-fit posteriors, model line detection limits,
or generalize the sample to the unobserved population. The primary
paper used Spearman coefficients. The present calculation uses an
additive pair score to find exact extrema over released repeat choices.

The source spectra were processed by the DAWN JWST Archive and originate
from JWST programmes 1180, 1181, 1208, 1212, 1213, 1215, 1286, 1345,
1433, 2198, 2561, 2750, 2767, 4106, 4233, 5105, 5224, 5545, 5997, 6368,
6585, 8018 and 8060. Survey and PI credits appear in the catalogue's
README and Table B1 of the source paper.
[DAWN JWST Archive](https://dawn-cph.github.io/dja/index.html) ·
[Programme credits](https://zenodo.org/records/21977747/files/README.txt)
