# How many arbitrary offsets can explain the unexpanded CODATA measurements of G?

The 16 measurements in CODATA 2022 Table XXX have an unexpanded generalized least-squares discrepancy of χ² = 195.679 on 15 degrees of freedom. Allowing arbitrary additive offsets to any six readings leaves a minimum χ² of 20.785 on 9 degrees of freedom. Its conservative p-value is **0.01364**. The unexpanded Gaussian model with **at most six shifted readings** is therefore rejected at 5%, even when the test gives that hypothesis the best of all 8,008 possible correction supports.

Allowing seven offsets first gives a nonrejected result (minimum χ² = 13.935 on 8 degrees of freedom, p = 0.08347). Two of the 11,440 seven-record supports pass the corresponding 5% residual cutoff. Both contain NIST-82, BIPM-01, BIPM-14, HUST-09, HUSTA-18 and JILA-18. The remaining slot can be TR&D-96 or LENS-14. These identities are members of best-fitting hypothetical support sets under a restrictive model. They do not assign fault to particular experiments.

| Maximum record offsets | Best χ² | Degrees of freedom | Conservative p-value |
|---:|---:|---:|---:|
| 0 | 195.679 | 15 | 1.60 × 10⁻³³ |
| 2 | 88.691 | 13 | 2.49 × 10⁻¹³ |
| 4 | 46.177 | 11 | 3.01 × 10⁻⁶ |
| 5 | 30.408 | 10 | 0.000735 |
| 6 | 20.785 | 9 | 0.01364 |
| 7 | 13.935 | 8 | 0.08347 |

A second model gives every laboratory its own offset and every method category its own offset, simultaneously. It still leaves **χ² = 16.091 on 3 degrees of freedom** (p = 0.00109). The three contrasts that survive are the two HUST comparisons among readings classified as fiber torsion balance in dynamic mode, plus the difference between the two BIPM readings. These contrasts mean common lab and method shifts alone cannot reconcile the table under the unexpanded covariance model.

## Exact profile and test

For a fixed set S of h observations with possible arbitrary shifts, write the mean model as G times the all-ones vector plus one freely adjustable coefficient per record in S. Let C be the quoted covariance, and let K be the complement of S. The fitted residual sum of squares equals the one-mean GLS fit to K with marginal covariance C_KK. To see this, fix the residual on K and minimize the full quadratic form over its free entries on S. The minimizer sets r_S = C_SK C_KK⁻¹r_K and yields r_KᵀC_KK⁻¹r_K.

The table's three nonzero correlations yield connected covariance blocks of sizes two and three, along with eleven singleton rows. For each possible retained subset of each block, compute 1ᵀC⁻¹1, 1ᵀC⁻¹y and yᵀC⁻¹y exactly from the printed decimal inputs. Sum across blocks to obtain the fitted mean and minimized χ² for each support. The verifier independently recomputes the best value at each budget using the full covariance of a basis of mean-free contrasts.

Let T_h be the minimum residual sum of squares over all supports of size h. If at most h measurements have fixed additive biases and the centered errors are jointly normal with the quoted covariance, some size-h support includes every biased record. Its residual χ² has 15−h degrees of freedom. Since T_h is no larger than that particular fit, using its χ² upper tail is conservative. The same argument justifies inverting the point tests with 16−h degrees of freedom and taking the union across supports. With a budget of seven **fixed in advance** and the same assumptions, this union is [6.67413139, 6.67429794] × 10⁻¹¹ SI at 95%. The results give unions for other budgets. The fixed-budget coverage statement does not adjust for choosing the budget after looking at the data.

The group fit uses the lab abbreviations and eight method categories printed in the table, preserving both compensation and dynamic-mode distinctions. A rational GLS projection and a separate contrast covariance calculation agree exactly. The contrast calculation shows where a lab-plus-method model falls short without requiring estimates of individual shared offsets.

## Context and replay

CODATA multiplied all reported standard uncertainties by 3.9 and obtained χ² of about 12.9. The calculation here explores a different explanation for the **same historical** input table. The Gaussian and covariance calibration assumptions are strong, and shared mechanisms within methods could be more complex than additive offsets. Hierarchical dark-uncertainty models and the 2026 NIST reassessment use different assumptions or measurements. This analysis supplies no replacement recommendation for G. [CODATA Table XXX](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=42) · [Dark-uncertainty study](https://doi.org/10.1088/1681-7575/ab3365) · [2026 NIST reassessment](https://doi.org/10.1088/1681-7575/ae570f)

Run `python3 verify.py` with Python 3.12 or newer. The artifact contains the audited 16-row transcription and all three correlations. The script performs exact subset profiles and contrast checks, and computes χ² tail probabilities by the even- and odd-degree incomplete-gamma recurrence.
