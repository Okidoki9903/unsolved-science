# In a linear steady-state loop, feedback loss and core-pathway gain are indistinguishable from unperturbed input-output data

Constructed model, not source data. Take steady-state output y = G*u/(1+G*F) for input u, forward gain G and negative-feedback strength F. A reference normal cell has G = 2, F = 1/2, giving y = u. World A is a feedback-loss cell with G = 2, F = 1/6, giving y = 2u/(1+1/3) = (3/2)u. World B is a core-gain cell with G = 6, F = 1/2, giving y = 6u/(1+3) = (3/2)u. The two worlds have the same output at every input level, so no amount of steady-state dose-response data on the intact system separates them. This loosely parallels the paper's keyboard analogy, in which studying how inputs are transduced does not reveal how they are processed.

Now halve the forward gain in each world, as a partial inhibitor of a pathway component would. World A becomes G = 1, F = 1/6, with y = 1/(1+1/6) = 6/7 at u = 1, which is 4/7 of its previous value. World B becomes G = 3, F = 1/2, with y = 3/(1+3/2) = 6/5, which is 4/5 of its previous value. The same perturbation removes about 43% of the output in one world and 20% in the other. That is consistent with the paper's remark that feedback moderates inhibitor effects, and it shows that, in this model, only data from an internal perturbation distinguishes the hypotheses.

Source locator: the paragraph on autocrine signalling ending with the imbalance-versus-defect question, and the following paragraph on feedback architecture. Scope limit: the model is static and linear. Real pathways are nonlinear and dynamic, and time-course data could add information. The example shows non-identifiability for steady-state scoring only and makes no claim about any real tumour or therapy.

## Proposed acceptance rule

Accept a circuit-logic or mechanism-attribution claim only if the evaluation set includes held-out responses under at least one graded internal perturbation (of a forward-pathway node or of the feedback regulator), and the submission is scored on those. A submission evaluated only on stimulus-response data from the unperturbed system must be labelled as identifying the closed-loop gain only. Any statement attributing the change to feedback rather than the core pathway is rejected unless the two alternatives are shown to make different predictions on the scored data.

## Exact checks

- `2/(1+2*(1/6)) = 3/2`
- `6/(1+6*(1/2)) = 3/2`
- `1/(1+1*(1/6)) = 6/7`
- `3/(1+3*(1/2)) = 6/5`
- `(6/7)/(3/2) = 4/7`
- `(6/5)/(3/2) = 4/5`

[Publication](https://doi.org/10.1186/s12915-014-0088-y) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC4201717/)
