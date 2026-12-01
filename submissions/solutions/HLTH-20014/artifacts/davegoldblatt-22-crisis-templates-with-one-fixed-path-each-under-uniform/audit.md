# 22 crisis templates with one fixed path each: under uniform random assignment a repeat is more likely than not by session 6, and unavoidable by session 23

Calculation from a source datum plus one constructed assumption. The source describes the crisis manual behind the lab's scenario builder as holding 22 crises. Assume (constructed) one fixed scenario per crisis, assigned uniformly at random with replacement. The probability that 6 sessions are all different is (22*21*20*19*18*17)/22^6 = 53721360/113379904, about 0.474. The probability of at least one repeat is therefore 59658544/113379904, about 52.6%. For 5 sessions the repeat probability is 1 - 3160080/5153632, about 38.7%, so 6 is the first session count at which a repeat is more likely than not. By the pigeonhole principle a repeat is certain by session 23 under any assignment scheme.

This changes an acceptance decision. Platform P1 covers all 22 crises with one path each. Platform P2 covers only 11 crises but has 10 parameterised variants per crisis, giving 110 instances. A check based on template coverage prefers P1. On the repetition metric the source cares about, P2's 6-session repeat probability is far lower, at about 13%. That approximate figure is illustrative, uses the same formula, and is not included in the exact tests.

Source locator: the limitations list in the abstract and introduction, and the authoring-platform paragraph describing the crisis manual. Scope limit: uniform random assignment and one path per template are constructed assumptions. Curricula that schedule scenarios without replacement delay the first repeat to session 23 but do not remove it. The calculation concerns exact repeats, not learning effectiveness.

## Proposed acceptance rule

A claim to address the fixed-scenario limitation must report (1) N, the number of distinct realizable scenario instances a trainee can meet, counting parameterised variants and not only templates; (2) k, the intended number of sessions per trainee; and (3) the repeat-exposure probability 1 - prod_{i=0}^{k-1}(1 - i/N) under the stated assignment scheme. Accept only if this is below a pre-declared threshold at the intended k. Otherwise require evidence of within-template variation.

## Exact checks

- `22*21*20*19*18*17 = 53721360`
- `22*22*22*22*22*22 = 113379904`
- `1-53721360/113379904 = 59658544/113379904`
- `1-3160080/5153632 = 1993552/5153632`

[Publication](https://doi.org/10.7759/cureus.68483) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC11446735/)
