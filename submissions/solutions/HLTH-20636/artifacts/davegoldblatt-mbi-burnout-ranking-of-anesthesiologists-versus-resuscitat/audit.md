# MBI burnout ranking of anesthesiologists versus resuscitators reverses between the 'all three subscales' and 'any subscale' case definitions

Counterexample from the abstract's Results sentences. Take the claim 'anesthesiologists are the most burned-out group'. Under the all-three-subscales definition it is rejected, because 15% for anesthesiologists is below 17.5% for resuscitators. Under the some-subscale definition it is accepted, because 82% is above 66.25%. The data, the instrument and the people are the same and the acceptance decision is opposite. A prevalence threshold behaves the same way: 'more than half of anesthesiologists are burned out' is true at 82% and false at 15%.

Denominator recovery, assuming the percentages are conventionally rounded at the printed precision. 66.25% equals 53/80 exactly. For a group of n up to 311, a count k that prints as 66.25% must satisfy |k/n − 0.6625| < 0.00005, i.e. |80k − 53n| < 0.004n, which is at most 1.244, so the integer 80k − 53n is 0 or ±1. Zero forces n to be a multiple of 80. The value −1 needs n congruent to 77 mod 80 (77, 157, 237, 317) and the value +1 needs n congruent to 3 mod 80 (3, 83, 163, 243, 323). Either also needs 0.004n > 1, i.e. n > 250, and none of these values lies between 251 and 311. So the resuscitator group is 80, 160 or 240 people, and 17.5% = 14/80 fits the same denominator. If the figure were truncated instead of rounded, 108/163 and 161/243 would also print as 66.25%, so this recovery depends on the rounding rule. With 311 staff across three groups, 80 is the natural reading: 14 resuscitators high on all three subscales and 53 high on at least one. On that reading the 15% versus 17.5% gap is a difference of about two people, which is the reason a ranking should not be accepted without counts. The control figure of 14% is 7 of 50. The 56.59% figure is consistent with 176 of 311, which would mean 135 staff reported some suicidal thoughts, but it does not establish that the whole staff sample answered the item: 73/129 and 103/182 also round to 56.59%.

Scope limit: I read 'some of the three subscales' as 'at least one subscale high'; the translated abstract does not define it. I also treat 'anesthetists' and 'anesthesiologists', and 'nursing staff' and 'nurses and nursing assistants', as the same groups across the two sentences, which the translation does not confirm. The nurse and anesthesiologist group sizes are not uniquely recoverable. For example, the constructed splits 130/80/101 and 39/80/192 both reproduce the rounded percentages, so I assert no specific sizes for them. This is a measurement-definition point and says nothing about causes or consequences of burnout.

## Proposed acceptance rule

The card must name the MBI case definition (high on all three subscales, or high on at least one, with the subscale cut-offs) and report counts with group denominators. Accept a between-group ranking or 'highest-risk group' claim only if it holds under both definitions, or if it is explicitly labelled definition-specific with an interval for the difference. Accept a healthcare-versus-control claim on suicidal thoughts only if the same item is reported for the 50 controls.

## Exact checks

- `311+50 = 361`
- `53/80 = 6625/10000`
- `14/80 = 175/1000`
- `7/50 = 14/100`
- `311-176 = 135`
- `80*51-53*77 = -1`
- `80*2-53*3 = 1`
- `176*10000-311*5659 = 51`
- `73*10000-129*5659 = -11`
- `103*10000-182*5659 = 62`

[Publication](https://doi.org/10.23934/2223-9022-2019-8-3-266-273)
