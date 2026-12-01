# A fixed cortisol cutoff misclassifies in opposite directions for hyper- and hypocortisolism when the assay changes

Constructed simplification: suppose the immunoassay reads a constant b = 0.4 μg/dL above the specific method because of cross-reacting steroids (b is illustrative; real cross-reactivity varies by patient, kit and concentration). Counterexample 1, hypercortisolism rule (positive if post-dexamethasone cortisol is at or above 1.8): a patient with specific-method cortisol 1.6 reads 2.0 on immunoassay. That patient is positive on the legacy assay and negative on the specific assay under the same cutoff. Everyone with specific-method values in [1.4, 1.8) flips from positive to negative. Equivalently, 1.8 on the immunoassay is the same boundary as 1.4 on the specific method, so a 'lower cutoff' recommendation derived on the specific assay may not be a more sensitive rule at all. Applying the offset to the dexamethasone-test cutoff is an extension: the paper states the false-positive reduction for saliva and urine cortisol, and the same threshold logic applies to any fixed cutoff on those measurements.

Counterexample 2, insufficiency rule (insufficient if stimulated cortisol falls below a legacy threshold c): a patient reading c + 0.2 on immunoassay reads c - 0.2 on the specific method. That patient is sufficient on the legacy assay and insufficient on the specific assay. Everyone with immunoassay values in [c, c + 0.4) flips toward disease. The same assay change therefore removes positives in one disease direction and creates them in the other, with a flip window of width b in each. This agrees with the paper's two separate qualitative statements and suggests one mechanism could underlie both.

Source locator: the paragraph on legacy diagnostic cutoffs and newer cortisol assays, the paragraph comparing immunoassay with LC-MS/MS, and the Figure 1 caption giving the 1.8 μg/dL normal limit. Scope limit: the constant-offset model and the 0.4 value are constructed. The paper also notes that immunoassay cross-reactivity with precursors may sometimes help detection, so the direction of clinical benefit is not asserted here, only the non-comparability of labels across assays.

## Proposed acceptance rule

Accept diagnostic labels or cutoff-performance claims only if each cortisol value carries its assay method and the cutoff is stated per method. Reject pooled analyses applying one threshold across immunoassay and LC-MS/MS. For any claim that a lower dexamethasone-test cutoff improves sensitivity, require the comparison within a single assay, or an explicit between-assay conversion with its uncertainty. Report reclassification counts in both directions (overnight suppression test and insufficiency testing) when the assay is switched.

## Exact checks

- `8/5+2/5 = 2`
- `9/5-2/5 = 7/5`

[Publication](https://doi.org/10.3389/fendo.2021.747006) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC8446680/)
