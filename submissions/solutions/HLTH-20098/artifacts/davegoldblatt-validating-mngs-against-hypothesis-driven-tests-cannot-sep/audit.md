# Validating mNGS against hypothesis-driven tests cannot separate new true detections from contamination

Constructed table: 100 intraocular fluid samples, of which the hypothesis-driven reference is positive in 30 (all taken as true positives for this construction). Scenario A: sequencing is positive in those 30 and in 20 more that carry real pathogens outside the reference's targets. Scenario B: sequencing is positive in the same 30 and in 20 samples carrying only environmental background. In both, apparent sensitivity is 30/30 and apparent specificity is 50/70 = 5/7, with 30/50 = 3/5 of positives confirmed. True positive predictive value is 50/50 in A and 30/50 in B. The observed table is identical, so validation by agreement with these methods alone cannot tell the method's stated advantage from a contamination failure.

The same logic shows the reference must be class-specific. The source calls culture highly sensitive and specific, but also says it is rarely used for viral infections and is impaired by prior antimicrobial exposure. Its sensitivity is therefore conditional on organism class and sample history, and a single pooled reference would bias agreement differently for each class.

Locator: the paragraphs on microscopy and culture, on PCR approaches, and on combined sequencing with metagenomics (PMC11182270). Scope: all counts are constructed; the source is a narrative overview with no accuracy data. It does not specify a validation design, so the 2x2 agreement analysis is my assumed reading of 'proven methods'. Contamination of sequencing runs is a constructed scenario here; the source attributes environmental contamination to the amplification techniques and does not describe it as a failure mode of sequencing. A prior batch audit also covers this card and its content was not visible, so overlap could not be checked.

## Proposed acceptance rule

A diagnostic-accuracy claim for unbiased sequencing must: (1) name the reference standard per organism class and state its known blind spots; (2) report reference-negative, index-positive samples as a separate discordant category, not as false positives; (3) apply a pre-specified discordant-resolution rule that uses evidence independent of both index and reference, together with negative-control background; (4) report positive predictive value as a range bounded by the two extreme resolutions when discordants are unresolved.

## Exact checks

- `50/70 = 5/7`
- `30/50 = 3/5`
- `100-30 = 70`

[Publication](https://doi.org/10.3389/fopht.2022.756689) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC11182270/)
