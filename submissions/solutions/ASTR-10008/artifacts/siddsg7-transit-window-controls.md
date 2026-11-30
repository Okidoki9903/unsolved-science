# Matching survey span and exposure can conceal different Jupiter completeness

This control tests how an ideal transit survey would classify copies of one architecture. It uses circular orbits with the Solar System's semimajor axes and J2000 orbital planes, a Sun-radius star, isotropic viewpoints and independent uniform orbital phases. A planet enters the catalogue if at least three conjunction centers that would produce transits fall during observations. The calculation isolates sky geometry and observation timing. It assumes continuous coverage inside each visit, recognizes every grazing event, and omits photometric noise, eccentricity and pipeline vetting. [JPL orbital elements](https://ssd.jpl.nasa.gov/planets/approx_pos.html), [NASA planetary sizes and periods](https://nssdc.gsfc.nasa.gov/planetary/factsheet/), [IAU solar radius](https://www.iau.org/static/resolutions/IAU2015_English.pdf), [astronomical unit](https://ssd.jpl.nasa.gov/astro_par.html).

## Two six-year surveys with the same 26-year span

Each observing interval covers two Julian years. Define year zero at the start of each survey. For the Jupiter analog the period is 4,331 days, about 11.86 years, so each visit can see at most one conjunction from that planet. Both surveys guarantee at least three conjunctions for an Earth analog when viewed from within its transit zone.

| Visit intervals in years | Jupiter phase acceptance inside its transit zone | Jupiter accepted given Earth accepted |
| --- | ---: | ---: |
| 0–2, 12–14, 24–26 | 14.47% | 0.402% |
| 0–2, 10–12, 24–26 | 0% | 0% |

The first case accepts both planets for about 0.00189% of all viewpoints and phases. Moving just the middle visit to years 10–12 eliminates the common phase interval. Six continuous years also give zero three-event acceptance for Jupiter. Thirty continuous years give 53.00% phase acceptance for Jupiter and 1.472% Jupiter acceptance among Earth detections. These probabilities describe the modeled joint selection function for an injected architecture.

## Exact phase calculation and upper bound

For period `P`, phase `x` is uniform in `[0,P)` and conjunction centers occur at `x+kP` for integer `k`. For a visit `[a,b)`, the count is `ceil((b−x)/P) − ceil((a−x)/P)`. The total is piecewise constant between visit endpoints reduced modulo `P`. The script partitions these boundaries and sums interval lengths with exact rational arithmetic. In the first case above the Jupiter phase interval is `2 − 2(12−P)` years wide, giving acceptance `1253/8662`. Shifting the middle interval makes the intersection empty.

For any finite union of disjoint visits with total exposure `L`, the mean conjunction count under a uniform phase is `L/P`. Each accepted phase has at least three events, so the acceptance fraction is at most `L/(3P)`. For any `L≤3P`, three visits of length `L/3` starting at `0,P,2P` attain that bound when there is no constraint on the calendar span. With six years of exposure this gives `1461/8662`, about 16.87%, inside the Jupiter transit zone. The upper bound describes an ideal schedule tuned to a known period.

## Joint transit geometry

For a circular orbit with normal `n`, semimajor axis `a`, and planet radius `r`, the transit condition for unit viewing direction `u` is `|n·u| ≤ (R_sun+r)/a`. At a fixed longitude the code solves each band's two latitude boundaries. It integrates each latitude segment with its spherical area weight and sums over a uniform longitude grid. Replays at 4,096, 8,192 and 16,384 longitudes give a full-sky Earth–Jupiter geometric overlap of about 0.01303%. About 2.777% of Earth-transit viewpoints are in Jupiter’s transit zone, compared with 21.003% in the coplanar control. The geometry-only any-planet probability is 2.555%, close to the 2.518% reported by Wells et al. under their geometry. Their transit-zone calculation and the CORBITS study are precedents for treating geometric overlap jointly. [Wells et al.](https://doi.org/10.1093/mnras/stx2077), [CORBITS](https://doi.org/10.3847/0004-637X/821/1/47).

Survey completeness for a joint architecture depends on the actual time windows and orbital geometry. Recording only total exposure and survey span can lose all information about whether the outer orbit is detectable. This control extends the earlier catalogue-count and single-companion bias audits with a joint, phase-resolved injected architecture. [Survey completeness audit](https://github.com/Okidoki9903/unsolved-science/pull/690).

## Replay

Run `python3.10 siddsg7-transit-window-controls.py` or use a newer Python interpreter. The script checks the numerical geometry against each analytic single-planet transit probability and the coplanar Earth–Jupiter limit. It verifies the exact phase weights with direct conjunction counts on a 4,096-point grid per planet and schedule. The attached JSON records the exact phase weights and the numerical geometry results. The quoted geometric figures are numerical approximations for the circular-orbit model.
