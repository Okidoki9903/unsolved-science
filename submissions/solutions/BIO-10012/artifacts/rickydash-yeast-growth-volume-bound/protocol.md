# Can growth rate alone determine fission-yeast division volume?

This local analysis specification was fixed on 2026-12-02 before computing culture means or fitting any models. Bertaux and colleagues already report distinct trends for different growth conditions. This reanalysis quantifies the smallest worst-case error of any nondecreasing growth-rate-only prediction on their measured conditions.

Use the pinned pombesize single-cell and culture tables from Bertaux et al. (2023). The culture is the unit of comparison. The primary outcome is arithmetic mean septating-cell volume. Use the 25 released cultures, equally represented as constraints, and their published growth rates. Compute the exact smallest symmetric multiplicative factor that allows a single nondecreasing function of growth rate to fit all observed culture means. Verify it by constructing an attaining function and by independent linear optimization in log space. Report the pair of cultures forcing the largest violation, sample sizes, growth rates, means and factor.

Repeat descriptively for surface area and length, the combined glucose/ammonium nutrient titrations with their common base medium, and each modulation family separately with the base medium. Vary allowed rate error by ±0.0005, ±0.005, ±0.010 and ±0.020 per hour. Use only pairs with unambiguously ordered rates at each tolerance to derive conservative lower bounds.

Split cells within each culture into two halves by seeded permutation in the deposited row order, seed 20261202. Select the volume witness on the first halves and evaluate only that pair on the other halves, maintaining its direction. This checks sensitivity to which individual cells supply the means. The halves come from the same cultures. Neither constitutes an independent laboratory replication, and culture-level uncertainty cannot be computed from unlabeled cells.

An exact finite-data obstruction can establish model inadequacy for these measurements under the stated constraints. Molecular sensing mechanisms and other growth environments require separate evidence.
