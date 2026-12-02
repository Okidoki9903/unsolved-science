# RM-W: a testable prediction for LIFE-20128 (not a solution)

This folder supports a **testable prediction card**. It does not claim that LIFE-20128 is solved.

Version 4 of the method meets the numerical clauses of the acceptance rule proposed in the merged audit
`LIFE-20128/zmlinaric-spec-audit-seed-generator-metric`, on the audit's own seeds and on fresh seeds. That is still
not a solution, for three reasons stated in that same audit: the catalog has not adopted the rule; the generator and
its grid were written by the submitter, not by the maintainers; and the seeds were not fixed after the method was
frozen and evaluated in CI. Item 6 of the proposed rule says a self-authored generator cannot support a solution claim.

## Claim in one paragraph

When the dominant endosymbiont's load differs between two groups of ticks, differential-abundance tests based on
relative abundance, rarefaction or the centred log-ratio report taxa that did not change. RM-W, a rank test in a
reference frame with a bias correction and depth-equalised comparisons, does not, as long as fewer than about 45% of
taxa shift in the same direction. The card proposes a spike-in experiment that can refute this in the laboratory.

## The method (`rmw.py`, frozen version 4)

All ingredients but the last are published ideas.

1. **Reference frame** (idea of DACOMP): each taxon is tested against a set of reference taxa instead of the library
   total. The reference is chosen without looking at group labels: the half of the tested taxa with the most stable
   pairwise log-ratios, with no single taxon allowed more than 25% of the pooled reference counts.
2. **Bias correction** (idea of ANCOM-BC and LinDA): reference taxa that do change shift every log-ratio by a common
   amount. It is estimated as the kernel-density mode of the per-taxon shifts and removed by binomial thinning of the
   reference counts, so the data stay counts.
3. **Depth-equalised ranks**: every pair of samples is compared at the depth of the shallower one, by rarefying only
   the deeper sample's (taxon, reference) pair. Each comparison is symmetric under the null whatever the two depths
   are. The comparisons are antisymmetric, so the cross-group statistic is a sum of per-sample scores, and a
   two-sample test with the permutation variance is exact when labels are exchangeable, as for the Wilcoxon test.
   The larger of the permutation variance and the unpooled variance is used, which keeps the test conservative when
   depth is confounded with group. Scores are averaged over 8 random rarefactions per pair.
4. Benjamini-Hochberg at 0.05.

Cost: about 0.4 s for a 40 x 200 table, quadratic in the number of samples (versions 1-3: about 0.01 s).

## How it was developed (read this before trusting any table)

Four versions. Earlier results are kept: `rmw_v1_eval_results.json`, `rmw_v2_eval_results.json`,
`rmw_v3_eval_results.json`, `rmw_v3_realdata_results.json`.

| version | change | outcome that led to the next version |
|---|---|---|
| 1 | median bias estimate; rank-matched trimming + Wilcoxon | failed 3 of 17 unseen settings (30% or more of taxa shifting one way) |
| 2 | mode instead of median | failed 3 of 8 unseen settings; two exposed an eligibility filter that depended on per-group counts |
| 3 | eligibility for the bias estimate uses counts pooled over both groups | valid in 8 of 9 unseen settings (the ninth has 45% one-directional change), but less powerful than the log-ratio baseline in the benign grid cell (-0.020), so the audit's rule was not met |
| 4 | depth-equalised ranks instead of trimming + Wilcoxon | tables below |

Tried on development seeds and rejected (not part of the frozen evaluation; scripts not included):

- **Brunner-Munzel studentisation of the pairwise comparisons.** More powerful, but invalid: with no signal it made a
  false discovery in 17% of tables at 20 per group, 29% at 10 per group and 67% under a 10-fold depth difference.
  Its variance estimate collapses when one group's values are all tied.
- **Flattening the reference** (thinning abundant reference taxa to a capped share): benign-cell power changed by
  less than 0.01, so reference noise was not the main cost. Trimming was.
- **A variance-aware mode** for the bias estimate (each taxon's kernel as wide as its standard error): three to four
  times more accurate in ordinary settings, but at 45% one-directional change it chose the wrong cluster in 69-82%
  of tables against about 50% for the plain mode, because taxa that went up have more reads and look more precise.
- **Weighting taxa by read count** in the bias estimate, and a **depth-aware tie-breaking statistic**: see version 3 notes
  (FDR 0.93 in the load-shift cell; lower power in every cell).

Consequences for the evidence:

- Blocks C, D and E are **not** unseen settings for version 4.
- Untouched evidence for version 4 is block A2 (grid, fresh seeds) and block F (10 settings never run before).
- The real-data tables are a **re-evaluation**: version 3 had already been run on exactly these tables. Only the
  first ten scenarios were pre-specified (for version 3); the five power scenarios were added post hoc.

## Results on synthetic data (`rmw_eval.py` -> `rmw_eval_results.json`)

Entries are FDR / power; `*` marks a detected FDR violation (one-sided 95% lower bound of the mean false discovery
proportion above 0.05). TSS-W = relative abundance, RAR-W = rarefaction, CLR-W = centred log-ratio, each with Wilcoxon + BH.

**A. Audit grid, the audit's own seeds (400 seeds per cell)**

| cell | dominant load | depth ratio | effects | TSS-W | RAR-W | CLR-W | RM-W | RM-W power minus best valid baseline (95% CI) |
|---|---|---|---|---|---|---|---|---|
| 0 | x1 | 1 | balanced | 0.037 / 0.794 | 0.034 / 0.687 | 0.034 / 0.823 | 0.043 / 0.832 | +0.009 (+0.005, +0.013) vs CLR-W |
| 1 | x1 | 1 | all_up | 0.041 / 0.891 | 0.037 / 0.806 | 0.101* / 0.886 | 0.042 / 0.926 | +0.035 (+0.029, +0.041) vs TSS-W |
| 2 | x1 | 10 | balanced | 0.794* / 0.704 | 0.015 / 0.187 | 0.871* / 0.689 | 0.018 / 0.417 | +0.230 (+0.219, +0.241) vs RAR-W |
| 3 | x1 | 10 | all_up | 0.847* / 0.480 | 0.024 / 0.309 | 0.886* / 0.622 | 0.020 / 0.546 | +0.236 (+0.224, +0.249) vs RAR-W |
| 4 | x10 | 1 | balanced | 0.909* / 0.798 | 0.911* / 0.721 | 0.850* / 0.725 | 0.021 / 0.496 | no valid baseline |
| 5 | x10 | 1 | all_up | 0.927* / 0.627 | 0.934* / 0.523 | 0.862* / 0.688 | 0.023 / 0.614 | no valid baseline |
| 6 | x10 | 10 | balanced | 0.898* / 0.933 | 0.907* / 0.289 | 0.901* / 0.707 | 0.008 / 0.093 | no valid baseline |
| 7 | x10 | 10 | all_up | 0.904* / 0.878 | 0.951* / 0.147 | 0.909* / 0.643 | 0.017 / 0.102 | no valid baseline |

**A2. Same grid, fresh seeds**

| cell | dominant load | depth ratio | effects | TSS-W | RAR-W | CLR-W | RM-W | RM-W power minus best valid baseline (95% CI) |
|---|---|---|---|---|---|---|---|---|
| 0 | x1 | 1 | balanced | 0.029 / 0.789 | 0.033 / 0.679 | 0.035 / 0.822 | 0.046 / 0.826 | +0.004 (-0.000, +0.008) vs CLR-W |
| 1 | x1 | 1 | all_up | 0.036 / 0.896 | 0.039 / 0.814 | 0.090* / 0.894 | 0.042 / 0.927 | +0.030 (+0.025, +0.036) vs TSS-W |
| 2 | x1 | 10 | balanced | 0.787* / 0.698 | 0.014 / 0.182 | 0.868* / 0.704 | 0.018 / 0.435 | +0.253 (+0.242, +0.265) vs RAR-W |
| 3 | x1 | 10 | all_up | 0.854* / 0.458 | 0.023 / 0.291 | 0.888* / 0.617 | 0.019 / 0.524 | +0.233 (+0.220, +0.246) vs RAR-W |
| 4 | x10 | 1 | balanced | 0.909* / 0.802 | 0.911* / 0.725 | 0.845* / 0.734 | 0.019 / 0.503 | no valid baseline |
| 5 | x10 | 1 | all_up | 0.926* / 0.640 | 0.933* / 0.539 | 0.864* / 0.680 | 0.018 / 0.604 | no valid baseline |
| 6 | x10 | 10 | balanced | 0.899* / 0.924 | 0.907* / 0.284 | 0.901* / 0.703 | 0.008 / 0.092 | no valid baseline |
| 7 | x10 | 10 | all_up | 0.902* / 0.896 | 0.949* / 0.153 | 0.907* / 0.654 | 0.013 / 0.096 | no valid baseline |

Acceptance rule of the merged audit (items 4-5), applied literally: satisfied on the audit seeds
(true) and on fresh seeds (true). RM-W has no detected FDR violation in any cell, is not
significantly less powerful than the best valid baseline in any cell where one exists, and is significantly more
powerful in cells [0, 1, 2, 3] (audit seeds) and [1, 2, 3] (fresh seeds).

**B. No true signal** (mean false discoveries per table; under a load shift the dominant taxon itself is a true change)

| dominant load | depth ratio | TSS-W | RAR-W | CLR-W | RM-W |
|---|---|---|---|---|---|
| x1 | 1 | 0.01 | 0.03 | 0.03 | 0.04 |
| x1 | 10 | 60.12 | 0.02 | 102.25 | 0.01 |
| x10 | 1 | 185.35 | 172.53 | 94.77 | 0.03 |
| x10 | 10 | 192.25 | 66.35 | 149.71 | 0.00 |

**F. Ten settings never run before version 4 was frozen** (200 tables each)

| # | scenario | TSS-W | RAR-W | CLR-W | RM-W |
|---|---|---|---|---|---|
| 0 | n=8 per group, load x10 | 0.919* / 0.556 | 0.916* / 0.475 | 0.618* / 0.252 | 0.000 / 0.008 |
| 1 | unequal groups 10 vs 30, 15% all up, depth ratio 10 (small group is the deep one) | 0.793* / 0.383 | 0.058 / 0.142 | 0.860* / 0.408 | 0.008 / 0.428 |
| 2 | unequal groups 30 vs 10, 15% all up, depth ratio 10 (large group is the deep one) | 0.730* / 0.393 | 0.042 / 0.290 | 0.853* / 0.468 | 0.016 / 0.418 |
| 3 | very low depth 3000 reads, balanced | 0.031 / 0.372 | 0.012 / 0.237 | 0.037 / 0.408 | 0.029 / 0.414 |
| 4 | depth ratio 30, balanced | 0.900* / 0.716 | 0.011 / 0.052 | 0.915* / 0.581 | 0.010 / 0.170 |
| 5 | 40% of taxa differential, all up, load x3, depth ratio 3 | 0.928* / 0.087 | 0.910* / 0.035 | 0.691* / 0.381 | 0.044 / 0.689 |
| 6 | dominant share 0.70, 25% all down, load x0.2 | 0.860* / 0.454 | 0.872* / 0.387 | 0.486* / 0.964 | 0.030 / 0.942 |
| 7 | 400 taxa, depth 50000, 35% all up, load x5 | 0.970* / 0.053 | 0.971* / 0.046 | 0.551* / 0.742 | 0.022 / 0.856 |
| 8 | overdispersed sigma_bio 1.0, load x10, all up | 0.964* / 0.291 | 0.966* / 0.251 | 0.811* / 0.384 | 0.027 / 0.364 |
| 9 | 45% of taxa differential, all up, load x10, depth ratio 3 (expected breakdown) | 0.614* / 0.729 | 0.737* / 0.291 | 0.703* / 0.347 | 0.818* / 0.075 |

**C, D and E. The 34 earlier settings on fresh seeds** (not unseen for version 4)

| # | scenario | TSS-W | RAR-W | CLR-W | RM-W |
|---|---|---|---|---|---|
| 0 | n=10 per group, load x10 | 0.917* / 0.630 | 0.917* / 0.540 | 0.797* / 0.423 | 0.003 / 0.185 |
| 1 | n=40 per group, load x10 | 0.901* / 0.904 | 0.904* / 0.847 | 0.865* / 0.876 | 0.021 / 0.695 |
| 2 | unequal groups 12 vs 28, depth ratio 10 | 0.784* / 0.664 | 0.025 / 0.124 | 0.868* / 0.615 | 0.013 / 0.381 |
| 3 | unequal groups 28 vs 12, load x10 | 0.912* / 0.742 | 0.913* / 0.649 | 0.843* / 0.668 | 0.017 / 0.394 |
| 4 | dominant share 0.50, load x10 | 0.932* / 0.610 | 0.932* / 0.592 | 0.395* / 0.906 | 0.029 / 0.886 |
| 5 | dominant share 0.98, load x3 | 0.881* / 0.383 | 0.850* / 0.280 | 0.707* / 0.496 | 0.023 / 0.361 |
| 6 | load x0.1 (dominant taxon drops) | 0.938* / 0.554 | 0.936* / 0.553 | 0.331* / 0.968 | 0.033 / 0.877 |
| 7 | depth ratio 0.1 (group 2 deeper), all up | 0.266* / 0.992 | 0.037 / 0.835 | 0.465* / 0.944 | 0.025 / 0.967 |
| 8 | depth ratio 3, load x3, all up | 0.976* / 0.161 | 0.950* / 0.098 | 0.859* / 0.689 | 0.021 / 0.619 |
| 9 | weak effects log2FC 1, load x10 | 0.897* / 0.913 | 0.897* / 0.846 | 0.892* / 0.479 | 0.016 / 0.116 |
| 10 | overdispersed sigma_bio 1.0, depth ratio 10 | 0.741* / 0.511 | 0.009 / 0.042 | 0.848* / 0.475 | 0.033 / 0.181 |
| 11 | 30% of taxa differential, all up | 0.056 / 0.915 | 0.052 / 0.853 | 0.426* / 0.855 | 0.031 / 0.948 |
| 12 | 30% of taxa differential, all up, load x10 | 0.774* / 0.631 | 0.795* / 0.514 | 0.733* / 0.474 | 0.018 / 0.671 |
| 13 | 45% of taxa differential, all up (near median breakdown) | 0.055 / 0.920 | 0.054 / 0.858 | 0.499* / 0.782 | 0.132* / 0.853 |
| 14 | 60 taxa, load x10 | 0.892* / 0.903 | 0.894* / 0.877 | 0.641* / 0.899 | 0.034 / 0.811 |
| 15 | 1000 taxa, depth 100000, load x10, depth ratio 10 | 0.903* / 0.922 | 0.919* / 0.252 | 0.904* / 0.714 | 0.011 / 0.039 |
| 16 | no dominant-like skew: sigma_base 0.5, dominant share 0.05, depth ratio 10 | 0.127* / 1.000 | 0.062* / 0.980 | 0.043 / 0.997 | 0.034 / 1.000 |

| # | scenario | TSS-W | RAR-W | CLR-W | RM-W |
|---|---|---|---|---|---|
| 0 | 40% of taxa differential, all up, load x10 | 0.695* / 0.610 | 0.722* / 0.491 | 0.701* / 0.366 | 0.043 / 0.678 |
| 1 | 30% of taxa differential, all down | 0.042 / 0.761 | 0.038 / 0.634 | 0.328* / 0.625 | 0.032 / 0.794 |
| 2 | 45% of taxa differential, all up, weak effects log2FC 1 | 0.026 / 0.300 | 0.027 / 0.215 | 0.299* / 0.108 | 0.228* / 0.428 |
| 3 | 30% of taxa differential, all up, n=10 per group | 0.033 / 0.593 | 0.026 / 0.486 | 0.210* / 0.534 | 0.026 / 0.821 |
| 4 | 20% of taxa differential, all up, depth ratio 10, load x3 | 0.925* / 0.291 | 0.869* / 0.022 | 0.869* / 0.405 | 0.014 / 0.329 |
| 5 | 45% of taxa differential, all up, depth ratio 10 | 0.539* / 0.438 | 0.051 / 0.356 | 0.724* / 0.286 | 0.522* / 0.302 |
| 6 | 60 taxa, 30% differential, all up | 0.089* / 0.983 | 0.086* / 0.964 | 0.512* / 0.963 | 0.034 / 0.991 |
| 7 | 30% of taxa differential, all down, load x0.1 | 0.921* / 0.199 | 0.932* / 0.167 | 0.559* / 0.948 | 0.024 / 0.843 |

| # | scenario | TSS-W | RAR-W | CLR-W | RM-W |
|---|---|---|---|---|---|
| 0 | 40% of taxa differential, all up, depth ratio 10 | 0.581* / 0.443 | 0.053 / 0.355 | 0.740* / 0.322 | 0.049 / 0.597 |
| 1 | 35% of taxa differential, all up, load x10, depth ratio 3 | 0.704* / 0.736 | 0.802* / 0.304 | 0.777* / 0.357 | 0.052 / 0.359 |
| 2 | 40% of taxa differential, all down, load x0.1 | 0.865* / 0.240 | 0.882* / 0.199 | 0.537* / 0.885 | 0.020 / 0.851 |
| 3 | 25% of taxa differential, all up, n=10 per group, load x10 | 0.885* / 0.315 | 0.898* / 0.240 | 0.774* / 0.222 | 0.012 / 0.317 |
| 4 | 60 taxa, 40% differential, all up | 0.083* / 0.982 | 0.081* / 0.958 | 0.530* / 0.942 | 0.031 / 0.990 |
| 5 | 35% of taxa differential, all up, weak effects log2FC 1 | 0.033 / 0.301 | 0.025 / 0.224 | 0.202* / 0.171 | 0.040 / 0.518 |
| 6 | dominant share 0.98, 30% differential all up, load x3 | 0.936* / 0.043 | 0.928* / 0.023 | 0.508* / 0.364 | 0.022 / 0.580 |
| 7 | 45% of taxa differential, all up, load x10 (expected breakdown) | 0.651* / 0.610 | 0.682* / 0.487 | 0.680* / 0.329 | 0.491* / 0.362 |
| 8 | unequal groups 12 vs 28, 30% differential all up, depth ratio 10 | 0.651* / 0.422 | 0.067* / 0.245 | 0.784* / 0.342 | 0.009 / 0.556 |

Across the 44 settings outside the grid, RM-W has a detected FDR violation in 5: exactly the 5 settings with 45% of
taxa shifting one way (FDR 0.13 to 0.82). In the other 39 its FDR is at most 0.052, with no detected
violation. The baselines have violations in 37 (TSS-W), 29 (RAR-W) and 42 (CLR-W) of 44. In the 13 settings
where RM-W and at least one baseline are both valid, RM-W is significantly more powerful than the best valid
baseline in 12 and significantly less powerful in 0.

## Results on real tick data (`rmw_realdata.py` -> `rmw_realdata_results.json`)

Data: 28 *Ixodes scapularis* ticks, 2616 ASVs; the dominant ASV (*Rickettsia*) has a median share of 0.859.
Ticks are split 14 vs 14 at random (200 splits per scenario), so nothing truly differs; signal is added only by binomial
thinning. Entries are FDR / power / mean false discoveries per split.

**Scenarios pre-specified for version 3** (4-fold changes on randomly chosen ASVs)

| scenario | TSS-W | RAR-W | CLR-W | RM-W |
|---|---|---|---|---|
| no signal | 0.000 / 0.000 / 0.0 | 0.000 / 0.000 / 0.0 | 0.005 / 0.000 / 0.0 | 0.005 / 0.000 / 0.0 |
| no signal, depth ratio 10 | 0.070 / 0.000 / 0.1 | 0.000 / 0.000 / 0.0 | 1.000* / 0.000 / 161.0 | 0.010 / 0.000 / 0.0 |
| no signal, dominant load x10 | 0.976* / 0.385 / 23.6 | 0.939* / 0.325 / 14.0 | 1.000* / 0.050 / 135.9 | 0.005 / 0.275 / 0.1 |
| no signal, dominant load x10, depth ratio 10 | 0.994* / 0.850 / 173.8 | 0.919* / 0.265 / 4.1 | 0.998* / 1.000 / 417.0 | 0.000 / 0.005 / 0.0 |
| 10% of taxa 4-fold, balanced | 0.000 / 0.001 / 0.0 | 0.000 / 0.001 / 0.0 | 0.003 / 0.001 / 0.0 | 0.008 / 0.001 / 0.0 |
| 10% of taxa 4-fold, all up | 0.000 / 0.001 / 0.0 | 0.000 / 0.001 / 0.0 | 0.004 / 0.000 / 0.1 | 0.020 / 0.001 / 0.1 |
| 10% of taxa 4-fold, balanced, depth ratio 10 | 0.102* / 0.003 / 0.2 | 0.000 / 0.001 / 0.0 | 0.886* / 0.137 / 129.7 | 0.018 / 0.000 / 0.0 |
| 10% of taxa 4-fold, all up, dominant load x10 | 0.953* / 0.008 / 21.9 | 0.949* / 0.005 / 13.9 | 0.925* / 0.143 / 123.1 | 0.004 / 0.003 / 0.2 |
| 10% of taxa 4-fold, balanced, dominant load x10, depth ratio 10 | 0.896* / 0.227 / 164.7 | 0.770* / 0.011 / 3.8 | 0.914* / 0.454 / 378.4 | 0.000 / 0.000 / 0.0 |
| 30% of taxa 4-fold, all up, dominant load x10 | 0.839* / 0.004 / 14.4 | 0.846* / 0.003 / 9.4 | 0.801* / 0.096 / 66.1 | 0.000 / 0.001 / 0.0 |

No method has power for the 4-fold changes: the between-tick standard deviation of log10 relative abundance is about
0.8 even for prevalent taxa, so 4-fold is invisible at 14 per group. In the scenarios with only a load shift, "power"
is the detection rate of the dominant ASV itself.

**Post-hoc power scenarios** (50-fold change on 20% of the taxa present in at least 75% of ticks)

| scenario | TSS-W | RAR-W | CLR-W | RM-W |
|---|---|---|---|---|
| post hoc: 20% of prevalent taxa 50-fold, balanced | 0.007 / 0.544 / 0.1 | 0.006 / 0.475 / 0.1 | 0.024 / 0.618 / 1.0 | 0.025 / 0.711 / 0.6 |
| post hoc: 20% of prevalent taxa 50-fold, all up | 0.006 / 0.529 / 0.1 | 0.004 / 0.465 / 0.1 | 0.012 / 0.592 / 0.8 | 0.016 / 0.703 / 0.3 |
| post hoc: 20% of prevalent taxa 50-fold, balanced, depth ratio 10 | 0.097* / 0.455 / 1.4 | 0.002 / 0.156 / 0.0 | 0.802* / 0.640 / 152.7 | 0.009 / 0.344 / 0.1 |
| post hoc: 20% of prevalent taxa 50-fold, all up, dominant load x10 | 0.813* / 0.058 / 18.1 | 0.794* / 0.038 / 11.0 | 0.811* / 0.397 / 124.2 | 0.016 / 0.340 / 0.3 |
| post hoc: 20% of prevalent taxa 50-fold, balanced, dominant load x10, depth ratio 10 | 0.912* / 0.552 / 160.5 | 0.498* / 0.120 / 4.0 | 0.967* / 0.625 / 403.3 | 0.000 / 0.062 / 0.0 |

Version 3 against version 4 on the same tables (FDR / power):

| scenario | best valid baseline (power) | RM-W v3 | RM-W v4 |
|---|---|---|---|
| post hoc: 20% of prevalent taxa 50-fold, balanced | CLR-W (0.618) | 0.021 / 0.632 | 0.025 / 0.711 |
| post hoc: 20% of prevalent taxa 50-fold, all up | CLR-W (0.592) | 0.015 / 0.621 | 0.016 / 0.703 |
| post hoc: 20% of prevalent taxa 50-fold, balanced, depth ratio 10 | RAR-W (0.156) | 0.007 / 0.212 | 0.009 / 0.344 |
| post hoc: 20% of prevalent taxa 50-fold, all up, dominant load x10 | none valid | 0.011 / 0.260 | 0.016 / 0.340 |
| post hoc: 20% of prevalent taxa 50-fold, balanced, dominant load x10, depth ratio 10 | none valid | 0.001 / 0.029 | 0.000 / 0.062 |

**Numbers behind the prediction card** (`rmw_prediction_numbers.py`; scenario "no signal, dominant load x10")

| method | mean false discoveries | median | 95th percentile | assignments with 3 or more | assignments with at most 1 |
|---|---|---|---|---|---|
| TSS-W | 23.61 | 5.5 | 88.1 | 65.0% | 3.5% |
| RAR-W | 14.03 | 3 | 49.0 | 55.0% | 8.5% |
| CLR-W | 135.93 | 94.5 | 385.4 | 93.0% | 0.0% |
| RM-W | 0.14 | 0 | 0.0 | 0.5% | 99.5% |

RM-W reports at most one unchanged ASV in 99.5% of assignments; relative abundance or the log-ratio test reports
three or more in 94.5%; both hold together in 94.0%. In one of the 200 assignments RM-W reported 28 unchanged ASVs.

## What it does not do

- **It is not a solution** (see the top of this file).
- **It breaks down when about 45% of taxa shift the same way**, in all 5 such settings tested. This is close to a
  hard limit, not an engineering gap: from compositional counts alone, "45% of taxa went up" and "55% went down" are
  the same data, and only the assumption that unchanged taxa are the majority tells them apart. Every method of this
  kind must fail at 50%. In the settings tested the limit lies between 40% and 45%.
- **Where both a load shift and a 10-fold depth difference are present, almost no reads of the other taxa remain**
  and RM-W's power is about 0.1 (it stays valid).
- **It is slow**: about 40 times slower than versions 1-3, and quadratic in the number of samples.
- **Truth in the real-data test is constructed**, by random assignment and thinning. Thinning cannot reproduce PCR
  competition, contamination in low-biomass samples or index hopping. That is what the proposed spike-in experiment tests.
- The synthetic generator's parameters are design choices. The one real dataset happens to match its main assumption
  (one taxon holding most reads), but that is a single dataset.

## Note on the merged audit

The audit called FDR control under a dominant-taxon load shift at n = 20 per group "a checkable open target". This
bundle shows that a combination of published ideas plus one depth-equalisation step reaches it and also meets the
proposed rule's numerical clauses on the proposed grid. The grid is therefore too easy to serve as an open target.
A harder and better-posed target is the one RM-W misses: validity when 45% or more of taxa shift one way, which
needs information beyond compositional counts (total load from qPCR or a spike-in). The rule's power clause would
also be clearer with a stated non-inferiority margin instead of "not significantly less".

## Reproduce

```
pip install -r requirements.txt
python rmw_eval.py                 # about 2.5 hours on one core -> rmw_eval_results.json
python rmw_realdata.py             # about 1.5 hours on one core -> rmw_realdata_results.json
python rmw_prediction_numbers.py   # about 5 minutes -> rmw_prediction_numbers.json
Rscript make_tick_table.R <tick_microbiome/16S_microbiome/data> tick_counts_by_tick.csv   # optional: rebuild and compare the data table
```

Both long scripts can run in parallel, block by block: `python rmw_eval.py --part A` (A, A2, B, C1, C2, D, E, F) then
`python rmw_eval.py --merge`; `python rmw_realdata.py --scenario main:0` (main:0-9, posthoc:0-4) then
`python rmw_realdata.py --merge`. The stored results were produced that way on 8 cores. Blocks B and F and two
real-data scenarios were re-run from a clean copy and reproduced exactly.

Environment used: Python 3.11.16, numpy 2.4.6, scipy 1.17.1. In `rmw.py`, `TEST = "matched"` reproduces version 3
exactly (checked on its p-values); adding `SYMMETRIC_ELIGIBILITY = False` gives version 2, and `BIAS_EST = "median"`
as well gives version 1. `da_audit.py` is byte-identical to the file in the merged audit.

## Data source and licence

`tick_counts_by_tick.csv` and `tick_metadata_by_tick.csv` are derived from the DADA2 table and sample sheet of
Paulson, Lougheed, Huang and Colautti 2023, "Multiomics reveals symbionts, pathogens, and tissue-specific microbiome
of blacklegged ticks (*Ixodes scapularis*) from a Lyme disease hot spot in southeastern Ontario, Canada",
Microbiology Spectrum, doi:10.1128/spectrum.01404-23; repository https://github.com/damselflywingz/tick_microbiome
(CC BY 4.0), commit `380292189cf61c3bc915bbfb1e2792c2174cbce4`. Changes made: the six control libraries were dropped,
and replicate libraries and tissues of the same tick were summed. `make_tick_table.R` rebuilds the table from the
source files.
