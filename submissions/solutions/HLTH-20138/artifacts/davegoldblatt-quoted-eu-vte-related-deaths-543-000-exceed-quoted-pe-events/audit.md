# Quoted EU VTE-related deaths (543,000) exceed quoted PE events (435,000) by 108,000, so deaths-over-events case fatality is denominator-dependent

Calculation from the quoted figures: 543,000 - 435,000 = 108,000 more deaths than PE events. Deaths over PE events is about 1.25, which is impossible as a case-fatality proportion. Deaths over all counted events (684,000 + 435,000 = 1,119,000) is 181/373, about 48.5%, and treats every DVT as a separate at-risk episode. Under the premise that VTE-related deaths are PE-mediated, the lower bound on deaths that cannot map to a counted PE event is 108,000/543,000 = 36/181. On the stated population, the death figure corresponds to about 120.7 per 100,000 (362/3).

The consequence for scoring is that, under the PE-mediation premise, the two series must come from different frames, for example deaths that include embolism never recorded as a diagnosed event. This is an inference from the arithmetic plus that premise; the supplied text does not describe the underlying model or define 'VTE-related'. Two submissions using the same three numbers could report 'case fatality' of 125% or 48.5% depending on denominator, and neither is a valid target.

Source locator: first introductory paragraph, the sentence giving EU DVT, PE and VTE-death estimates for 2004. Scope limit: this identifies a denominator incompatibility in the figures as quoted. It does not assert a transcription error, and it does not estimate true VTE case fatality.

## Proposed acceptance rule

Any benchmark or baseline using these figures must (1) declare the ascertainment frame for events and for deaths (diagnosed only vs including undiagnosed or fatal-at-presentation), (2) enforce deaths <= events within a frame as a validity check, (3) express burden as population rates (per 100,000 on the stated ~450 million) rather than deaths divided by events, and (4) reject any case-fatality target computed as 543,000 over 435,000 or over 1,119,000.

## Exact checks

- `543000-435000 = 108000`
- `684000+435000 = 1119000`
- `108000/543000 = 36/181`
- `543000/1119000 = 181/373`
- `543000*100000/450000000 = 362/3`

[Publication](https://doi.org/10.3389/fcvm.2021.637005) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC8129168/)
