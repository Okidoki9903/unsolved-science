# Dual-allergen endpoint audit

## Published inputs
Wood et al., NEJM 2024, DOI 10.1056/NEJMoa2312382, Tables 1 and 2 (https://pmc.ncbi.nlm.nih.gov/articles/PMC11193494/), independently checked 2026-12-02. Pediatric analysis only; 118 omalizumab and 59 placebo participants. Milk eligibility/success: 41/27 and 21/2. Egg eligibility/success: 51/34 and 20/0. Success is the study's on-treatment 1,000-mg single-dose threshold endpoint, not an ordinary-serving, off-treatment endpoint. There is no adult dual-allergy efficacy estimate here.

## Exact result (PROVEN conditional on supplied counts)
Let N be arm size, m/e milk/egg eligible counts, a/b corresponding successes, d overlap of eligible sets. Feasible d ranges from max(0,m+e-N) to min(m,e). Within the overlap at least Lm=max(0,a-m+d) milk and Le=max(0,b-e+d) egg successes must occur. At least max(0,Lm+Le-d) overlap in successes by inclusion-exclusion. At most min(d,a,b) succeed on both. These extrema are attainable: choose overlap successes at their respective feasible minima or maxima, arrange their intersection to be minimal or maximal, and place the remaining successes among single-food eligible participants. The remaining arm members are ineligible for both. No independence assumption is needed. These are sharp logical bounds using only these margins, not sampling uncertainty, and do not constrain other outcomes or trial design facts not included here.

For example, if d=20 in the active arm, the same four marginal counts allow zero or all 20 dual successes. If d=41, the range is 10 to 27 (24.39% to 65.85%). No exact dual-eligible count can be recovered from the selected margins alone. If d=0 a joint fraction is undefined. The placebo egg numerator is zero, so any nonempty dual cohort has zero observed joint threshold successes based on these margins. These calculations do not imply anything about the probability of a cure.

## Reproduce
Python 3.10+, no dependencies:

```sh
python bounds.py > bounds_results.csv
python -m unittest -v
```

Tests enumerate all nine per-person eligibility/outcome combinations for populations of size 1–4, checking sharpness and absence of gaps for each observed margin configuration. CSV enumerates every feasible overlap conditional on the two reported margins, not reconstructions of actual participants.

## Cure-specific reporting extension (PROPOSED)
Do not change PR #4007's prespecified six-month endpoint retroactively. At future follow-up, define the analysis cohort as all randomized adults with confirmed allergy to both foods at baseline. A joint success requires both medically supervised challenge endpoints at ordinary servings, no required maintenance dosing, no ongoing allergy-directed treatment and a prespecified clinically justified washout. Record events, rescue/ongoing treatment, missing data and time since discontinuation. Report all-randomized observed joint success divided by the enrolled denominator as a conservative composite, and missing-outcome bounds separately (best-case adds only unresolved otherwise-eligible outcomes; known failures stay failures). Report a separate safety endpoint; never equate IgE changes with clinical tolerance. Report 6, 12, 24 and 60 months without asserting permanence from finite follow-up. Treatment changes and challenges are decisions for clinical teams, not instructions for self-experimentation.

## Limits and attribution
This is a new worked application and reproducible audit, not a newly invented mathematical theorem, biological breakthrough, or exhaustive literature novelty claim. The underlying trial results belong to Wood et al. Other trial tables, supplementary individual data or design constraints could narrow these bounds; the proof explicitly conditions only on the inputs above. Related: https://github.com/Okidoki9903/unsolved-science/pull/4007.
