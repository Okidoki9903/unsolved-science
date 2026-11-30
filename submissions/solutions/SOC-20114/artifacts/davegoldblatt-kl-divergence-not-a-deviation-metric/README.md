# KL argument order can reverse which manufacturing process is closest to target

The paper proposes mapping process distributions onto a shared statistical manifold equipped with the Fisher information metric. Its printed formula uses current-to-target KL divergence as a measure of deviation from the target. The reverse orientation below is a comparison rule.

Use a constructed example with outcomes {conforming, defective}. Write P_p = (1−p, p) for the process with defect probability p. The target is P_0.20, and the two candidates are P_0.05 and P_0.40. All three distributions have full support and lie on the same regular Bernoulli manifold. For this comparison, approve the candidate with the uniquely smaller deviation score.

- **Actual-to-target KL.** D_KL(P_0.05 ∥ P_0.20) ≈ 0.09394 and D_KL(P_0.40 ∥ P_0.20) ≈ 0.10465. Approve the 5% candidate.
- **Target-to-actual KL.** D_KL(P_0.20 ∥ P_0.05) ≈ 0.13978 and D_KL(P_0.20 ∥ P_0.40) ≈ 0.09152. Approve the 40% candidate.

A metric would give the same score after swapping the arguments. Here the swap reverses the approval decision. As the target defect probability tends to zero through positive values, actual-to-target KL diverges for every fixed positive defect probability. If the model admits the zero-defect boundary as a target, the forward score is infinite and the reverse score is −ln(1−p) for 0<p<1.

The example establishes that argument order affects selection even on a regular shared manifold. A monitoring procedure that uses KL as a directed score has to specify that order. The zero-defect calculation concerns the boundary of the Bernoulli model.

### Evidence locations

- Article search phrase “The manifold is equipped with the Fisher Information Metric”.
- Article search phrase “This provides a unified metric for quantifying the”.

[Catalog source](https://doi.org/10.5281/zenodo.17792999) · [Full text](https://zenodo.org/records/17793000/files/Ismail%20A.%20Mageed%E2%80%99s%20Phenomenal%20Septem%20-Part%20Fifteen-%20The%20Phenomenal%20Impact%20on%20Industrial%20Engineering,%20and%20Manufacturing%20Engineeri.pdf)
