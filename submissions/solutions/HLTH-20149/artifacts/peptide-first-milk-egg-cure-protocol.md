# Peptide-first finite cure protocol for persistent milk+egg anaphylaxis

**Problem:** HLTH-20149 ("Grand Challenges in Food Allergy")
**Contribution:** proposed solution design — a falsifiable protocol, not a demonstrated cure
**Date:** 2026-12-02
**Author handle:** cmcalebm-blip

## Status — read first

This document proposes a treatment design and the experiment that would test it. It is a
**prediction, not a reported cure**. As of 2026-12-02, no human trial has demonstrated that
adults with persistent anaphylaxis to both milk and egg can finish a treatment, go months
without either food, and then safely eat ordinary servings of both. Current care for such
patients remains avoidance plus access to epinephrine. Every food challenge described here
belongs in a medically supervised trial or allergy clinic.

## Relation to prior work on this problem

PR #2104 (open spec audit of HLTH-20149) formalized B1 — a finite dual-compartment immune
reset (anti-CD38 clearing bone-marrow IgE plasma cells plus deep anti-CD19 depletion of
memory B cells, under mast-cell protection, then IL-4Ralpha-blocked oral tolerance
repopulation, then complete cessation) — with B2 (CD22-STALs) and B3 (shielded
allergen-bait CAAR-T) as alternatives. This submission is a **different solution attempt**:
it does not repeat B1–B3. It proposes a peptide-first route and explicitly reverses the
emphasis of a November 1, 2026 "Muse snapshot" page (pipeline, AI, and root-cause
sections), which gave top billing to a disruptive anti-IgE antibody combined with
immunotherapy. The shared link to that snapshot could not be re-read by text fetch during
verification (access blocked), so the reversal is recorded here from the hypothesis
author's description of the page, not from a fresh read of it.

## 1. The prediction

Persistent milk and egg anaphylaxis can be solved by a **finite course of food-specific
peptide immunotherapy**. The treatment teaches the immune system to recognize milk and egg
proteins without repeatedly triggering the cells that cause anaphylaxis. For people who need
protection during treatment, a temporary anti-IgE drug makes that period safer. The lasting
benefit comes from changing what happens the next time the immune system encounters the
food, after both treatments have stopped.

In one sentence: researchers learned how to show the immune system enough of milk and egg
to change its memory, in a form that largely avoided setting off the immediate reaction,
and then proved that people could eat the real foods after treatment stopped.

## 2. The bar: what "solved" means

- Population: adults with persistent, challenge-confirmed allergy to **both** milk and egg.
  Adults make the claim harder and more relevant to someone who has carried both allergies
  into adulthood, and reduce the natural-outgrowth problem that complicates uncontrolled
  pediatric studies.
- Endpoint per food, assessed separately: passing a double-blind, placebo-controlled food
  challenge (DBPCFC) to a prespecified ordinary serving in a clinically relevant form
  (a glass of milk; a whole cooked egg, not only egg baked into a muffin) after treatment
  has stopped, after verified washout, and after a prespecified period with no maintenance
  consumption of either food. Passing milk and failing egg counts as milk remission and
  failure of the combined endpoint.

## 3. The clue that makes this route more plausible: Aravax PVX108 (peanut)

On November 12, 2026, Aravax reported Phase 2 results for PVX108, a peanut treatment made
of seven short peptides (four from Ara h 1, three from Ara h 2) representing immunodominant
T-cell epitopes. The reason to take it seriously is what those pieces can do separately.
A T cell can recognize a short fragment presented by another immune cell. An immediate
allergic reaction, meanwhile, depends on an allergen bringing together IgE antibodies
already attached to mast cells or basophils. Those are different recognition events, so a
treatment can preserve the information a T cell needs while greatly reducing the ability of
the treatment itself to trigger an immediate reaction. Earlier peer-reviewed work tested
that distinction directly with human cells: ex vivo basophil activation tests (n = 185)
showed negligible activation by PVX108, and a first-in-human Phase 1 trial in 67
peanut-allergic adults (46 active, 21 placebo) found it safe and well tolerated, with
evidence of durable peanut-specific T-cell modulation to Month 18.

Phase 2 (AVX-201, NCT05621317; randomized, double-blind, placebo-controlled; 14 sites in
the US and Australia; monthly intradermal dosing for 12 months), main efficacy cohort of
71 children aged 4–11:

- Higher-dose (50 nmol) group: **2.4-fold** increase in maximum tolerated peanut dose from
  baseline to Month 12, vs **1.2-fold** on placebo (statistically significant, intent-to-treat).
- At Month 12, **39.4%** of the 50 nmol group vs **16.7%** of placebo tolerated a cumulative
  dose of at least **443 mg** of peanut protein.
- No treatment-related allergic adverse events, anaphylaxis, or treatment-related serious
  adverse events at either dose; 96% (68/71) completed treatment and the Month 12 challenge.
- After a further six-month treatment-free period, a Month 18 food challenge showed
  maintenance or improvement of clinical effects vs Month 12.

These are **sponsor-reported topline results** presented as a late-breaking oral abstract at
the ACAAI 2026 Annual Scientific Meeting (November 12–16, 2026, Phoenix), not yet a
peer-reviewed efficacy publication. A child who starts with a very low threshold can improve
substantially and still react to an ordinary serving. And this was peanut in children, not
milk and egg in adults. The claim here is only that the peptide result gives a human reason
to think the food-specific treatment could do the lasting work — and to reverse the
emphasis: the peptide treatment is the candidate for durable benefit, while the anti-IgE
antibody is a candidate for helping people get through treatment safely.

## 4. The proposed treatment

| Part | What it would do | What has to be demonstrated |
|---|---|---|
| Milk peptide set | Present fragments from relevant caseins and whey proteins. A logical starting point is alphaS1-casein, also called Bos d 9, plus coverage of other clinically important proteins such as beta-lactoglobulin. | People recognize different fragments. A candidate must cover enough of those differences to protect against actual milk. Training against one purified protein cannot establish that. |
| Egg peptide set | Present fragments from major egg proteins, including ovomucoid and ovalbumin. The desired outcome is tolerance of an ordinary cooked egg. | The product must protect people with different component sensitivities. Someone who can eat egg baked into a muffin may still react to a serving of scrambled egg. |
| Delivery method that favors tolerance | First bet: a clinically administered peptide formulation, because a related approach has human peanut data. An allergen-encapsulating nanoparticle is a credible alternative if it gives a stronger or more durable regulatory response. | T cells recognizing a fragment establishes that the immune system saw it. The harder result is showing that later exposure to the whole food produces a less allergic response. Animal nanoparticle studies support that possibility. |
| Temporary anti-IgE protection, if needed | Reduce immediate reactivity during induction. A future disruptive antibody could remove IgE already attached to its high-affinity receptor, FcεRI. | It must remove bound IgE without activating the cell. A trial must also show whether adding it improves safety, completion, or eventual remission enough to justify using it. |

Not every patient needs the anti-IgE component. There is already a direct human test of a
closely related idea: in a randomized, double-blind, placebo-controlled trial of omalizumab
combined with cow's-milk oral immunotherapy (n = 57, ages 7–32), adding omalizumab made
milk OIT safer (adverse reactions markedly reduced during escalation), but after withdrawal
48.1% of the omalizumab group and 35.7% of the placebo group passed the
sustained-unresponsiveness challenge — a statistically inconclusive difference
(p = 0.42). That trial is a concrete reason to separate making treatment safer today from
making tolerance more durable tomorrow.

## 5. Mechanism: three timescales, and the disagreement about memory B cells

Consider what happens when someone with persistent milk allergy drinks milk. There are
three biologically distinct problems, operating on different time scales.

**1. The immediate reaction is already prepared before the milk arrives.** Mast cells in
tissues and basophils in blood carry IgE on their surfaces. If a milk protein binds nearby
milk-specific IgE molecules and brings their receptors together, the cell can release
mediators that cause symptoms. An anti-IgE drug acts on this part. Omalizumab reduces the
availability of free IgE. Brigger and colleagues went further with engineered antibodies
(C03 variants, ~10-fold higher IgE affinity than omalizumab) that displaced receptor-bound
IgE from humanized mouse mast cells and human basophils without triggering spontaneous cell
activation, and a single dose fully prevented antigen-induced anaphylaxis in a systemic
anaphylaxis mouse model within 36 hours. That is persuasive evidence for the stripping
mechanism. It does not tell us what the animal's immune system will remember months later.

**2. The ability to rebuild the allergy can survive even when IgE falls.** Two 2024 human
studies identified type-2-polarized memory B cells capable of giving rise to new
IgE-producing cells. Ota and colleagues found high-affinity, peanut-specific clones among
cells carrying IgG1 (CD23+IgG1+ memory B cells transcribing germline IGHE). Separately,
researchers recovered peanut-binding IgE from human bone-marrow plasma cells (a 2024
preprint: most IgE bone-marrow plasma cells were from peanut-allergic donors, and IgE
bone-marrow plasma cells from independent donors bound peanut in vitro and in vivo).
An intervention that removes circulating IgE can therefore leave both a source of antibody
and a capacity to make more. How much each source contributes in an adult with milk or egg
allergy remains uncertain.

**3. The curative step, in this hypothesis, is changing what those cells do upon
re-exposure.** A milk-specific helper T cell recognizes a milk fragment presented to it.
Under allergic conditions, helper signals can support B cells that regenerate the IgE
response. The proposed therapy would repeatedly present the relevant fragments in a context
that reduces that type of help and favors regulation. If it worked, a later glass of milk
would still be recognized, but exposure would no longer efficiently rebuild enough
pathogenic IgE activity to cause a clinical reaction. The equivalent process would have to
happen independently for egg. This causal chain is a hypothesis for treatment. Human peptide
studies establish recognition, and human immunotherapy studies show cellular changes
associated with remission. They have not established this entire chain for milk and egg.

**Disagreement with the snapshot: deletion of pathogenic memory B cells is too strong a
requirement.** A better reference group than a theoretical immune system with its allergic
cells erased is people who used to react to milk and now tolerate it. Researchers compared
milk-specific B cells (Bos d 9) from children who naturally outgrew milk allergy, children
who achieved remission after oral immunotherapy, and children who were only desensitized,
and found differences in the state of Bos d 9-specific B cells across the groups, with
regulatory features (including higher IL-10 and TGF-beta secretion) after OIT and natural
outgrowth. In a separate mouse study, removing broad populations of B cells (CD20+
depletion) after tolerogenic allergen-encapsulating nanoparticle treatment increased severe
reactions on subsequent food challenge and reduced expansion of regulatory immune cells —
some B cells appeared to be helping maintain protection.

The prediction is therefore **durable regulation despite some residual allergic memory**.
Two distinct ways it could fail: (a) pre-existing plasma cells keep producing enough
pathogenic IgE despite successful T-cell retraining, so the patient remains allergic;
(b) treatment works only while regulatory cells are repeatedly stimulated by scheduled food
exposure, so it is maintenance-dependent rather than a cure.

## 6. Where the AI-designed antibody fits

The Divergence Labs work is relevant for a narrower reason than the headline suggests. The
idea was to build an antibody with two functions: one part anchors it to IgE, the other
disrupts IgE's attachment to its receptor. The early work demonstrated activity for
individual components in a purified molecular assay: of 91 experimentally characterized
disruptor designs, 20 showed activity against receptor-bound IgE by competitive bio-layer
interferometry, and in a dose-titration assay three variants removed more IgE than
omalizumab at therapeutically relevant concentrations (25–400 nM). The work did not
demonstrate a combined medicine that safely prevents reactions in patients; the anchor and
disruptor arms were characterized separately, and whether the best variants improve on the
known parent disruptor (sdAb026) is not established by the abstract-level results.

There are two different engineering wins hiding here. One is making an antibody that
disarms mast cells without accidentally activating them. The other is selecting food
fragments that a broad range of people's T cells recognize while their allergic effector
cells remain quiet. For a durable cure, the second win matters more. An excellent IgE
stripper could still require indefinite redosing. A successful peptide treatment could keep
working after the last dose. A structure prediction alone establishes neither result.

## 7. The experiment that would convince us

**Population:** adults with persistent, challenge-confirmed allergy to both milk and egg.

**Design (after initial safety studies):** four randomized groups — peptides alone,
temporary anti-IgE alone, the combination, and placebo — all with standard allergy care.
That design answers three questions at once: do the peptides produce lasting benefit? Does
anti-IgE mainly help people complete treatment safely? Does the combination do something
neither component can accomplish alone?

**Proposed standard of success (all six required):**

1. Stop the investigational treatments. Allow enough time to exclude residual drug
   protection. Measure drug levels and relevant biological effects rather than assuming a
   calendar interval guarantees washout.
2. Include a prespecified period without maintenance consumption of either food. Otherwise,
   someone who must eat a dose every day to remain protected can be counted as cured. The
   proposed first durability milestone is six months, followed by longer follow-up.
3. Challenge milk and egg separately under double-blind, placebo-controlled medical
   supervision. Each challenge must reach a prespecified ordinary-serving equivalent in a
   clinically relevant form. Passing milk and failing egg counts as milk remission and
   failure of the combined endpoint.
4. Count all randomized participants and report harms. Report withdrawals, anaphylaxis,
   epinephrine use, gastrointestinal complications, and results in people who started with
   the lowest thresholds. The OUtMATCH comparison demonstrated how much the answer can
   change when treatment is hard to complete: in Stage 2, 36% of the omalizumab arm vs 19%
   of the OIT arm tolerated at least 2 g of all three study foods in the intent-to-treat
   analysis, but among participants who completed therapy the proportions were the same —
   the difference was driven by discontinuations (29 of 59 in the OIT arm, 15 for allergic
   reactions or intolerable symptoms; treatment completion 51% vs 88%).
5. Follow people into ordinary life. Can they eat yogurt one week, skip dairy during
   travel, and later drink milk? Can they eat scrambled eggs after a gap? Record reactions,
   rescue treatment, dietary restrictions, and whether anyone has to resume therapy. Follow
   for years. A single passed challenge is a milestone, not a lifetime guarantee.
6. Use immune measurements to explain the outcome. Track food-specific basophil activation,
   allergen-specific B-cell states, helper and regulatory T-cell responses, and functional
   IgE activity. The most informative patients may be the exceptions: the person whose blood
   looks "cured" but still reacts, and the person who eats both foods safely despite
   measurable IgE. Those cases tell us which mechanisms actually matter.

Context on what uncontrolled pediatric data can and cannot show: the PREMO study reported
that 11 of 20 egg-allergic children and 10 of 20 milk-allergic children passed a challenge
after eight weeks of avoidance following probiotic plus oral immunotherapy. That is
encouraging, but the study had separate food groups and no placebo control, so it cannot
answer the dual-allergy adult question or isolate the probiotic's contribution. Only 45% of
the egg group and 35% of the milk group completed dose escalation per protocol, and 45% of
the egg group and 65% of the milk group had at least one moderate or severe adverse event.

## 8. Explicit falsifier

The peptides reach their intended T cells and change the predicted blood markers, yet after
washout the peptide groups react to ordinary servings as often as placebo. That would show
the mechanism bet on here is insufficient, and the hypothesis is abandoned. Conversely, if
peptides alone and the combination produce similar durable remission but the combination is
easier to complete, we would know precisely what the anti-IgE drug contributed.

## 9. Evidence register

| # | Claim | Result | Source |
|---|---|---|---|
| 1 | PVX108 Phase 2 (peanut, 71 children 4–11): 50 nmol 2.4-fold vs 1.2-fold placebo MTD increase at 12 months; 39.4% vs 16.7% tolerated ≥443 mg peanut protein; effect maintained/improved 6 months off treatment | Verified as sponsor-reported topline + ACAAI late-breaking oral, announced Nov 12, 2026 | [1] |
| 2 | PVX108 peptides: negligible basophil activation, ex vivo tests n = 185 peanut-allergic adults; Phase 1 in 67 adults safe, durable T-cell modulation | Verified (peer-reviewed, Allergy 2024) | [2] |
| 3 | Milk OIT + omalizumab RCT: SU 48.1% vs 35.7%, p = 0.42; safety improved | Verified (peer-reviewed, J Allergy Clin Immunol 2016) | [3] |
| 4 | PREMO: 11/20 egg, 10/20 milk attained SU after 8 weeks avoidance; open-label, no placebo; 45%/65% moderate-or-severe AE | Verified (peer-reviewed, Pediatr Allergy Immunol 2025) | [4] |
| 5 | Type-2-polarized memory B cells (Ota; Koenig) can generate new IgE-producing cells; Ota found high-affinity peanut-specific IgG1 clones | Verified (peer-reviewed, Sci Transl Med 2024); Koenig confirmed via the companion commentary record | [5], [6] |
| 6 | Peanut-binding IgE recovered from human bone-marrow plasma cells | Verified, with caveat: 2024 preprint, not yet peer-reviewed | [7] |
| 7 | Bos d 9-specific B cells compared across natural outgrowth vs OIT remission vs desensitization-only | Verified (peer-reviewed, Allergy 2025) | [8] |
| 8 | Broad B-cell (CD20+) removal after tolerogenic nanoparticle treatment increased severe reactions on challenge | Verified (peer-reviewed, JCI Insight 2026) | [9] |
| 9 | Brigger C03 antibodies displaced receptor-bound IgE without activation; single dose fully prevented anaphylaxis in a mouse model within 36 h | Verified (peer-reviewed, J Allergy Clin Immunol 2025) | [10] |
| 10 | Divergence Labs: 20/91 disruptor designs active; 3 beat omalizumab at 25–400 nM in purified-protein assay; no combined medicine in patients | Verified (bioRxiv preprint, Nov 2026) | [11] |
| 11 | OUtMATCH Stage 2: ITT 36% vs 19% tolerated ≥2 g of all 3 foods; completers equal; OIT discontinuations drove the gap | Verified (NIAID report of Wood et al., J Allergy Clin Immunol 2025) | [12] |

## References

1. Aravax. Aravax announces positive results of Phase 2 clinical trial of PVX108, a novel immunotherapy for the treatment of peanut allergy. GlobeNewswire, Nov 12, 2026. https://www.globenewswire.com/news-release/2026/11/12/3401821/0/en/aravax-announces-positive-results-of-phase-2-clinical-trial-of-pvx108-a-novel-immunotherapy-for-the-treatment-of-peanut-allergy.html
2. Voskamp AL, et al. Phase 1 trial supports safety and mechanism of action of peptide immunotherapy for peanut allergy. Allergy. 2024;79(2):485–498. https://pubmed.ncbi.nlm.nih.gov/38112286/
3. Wood RA, et al. A randomized, double-blind, placebo-controlled study of omalizumab combined with oral immunotherapy for the treatment of cow's milk allergy. J Allergy Clin Immunol. 2016;137(4):1103–1110. https://pmc.ncbi.nlm.nih.gov/articles/PMC5395304/
4. Lloyd M, et al. Probiotic oral immunotherapy for egg and milk allergy induces sustained unresponsiveness. Pediatr Allergy Immunol. 2025;36(10):e70222. https://pubmed.ncbi.nlm.nih.gov/41097819/
5. Ota M, et al. CD23+IgG1+ memory B cells are poised to switch to pathogenic IgE production in food allergy. Sci Transl Med. 2024;16(733):eadi0673. https://pubmed.ncbi.nlm.nih.gov/38324641/
6. Koenig JFE, et al. Type 2-polarized memory B cells hold allergen-specific IgE memory. Sci Transl Med. 2024;16:eadi0944. https://doi.org/10.1126/scitranslmed.adi0944
7. Pacheco GA, et al. Origins and diversity of pan-isotype human bone marrow plasma cells. bioRxiv preprint, 2024. https://pmc.ncbi.nlm.nih.gov/articles/PMC11100731/
8. Satitsuksanoa P, et al. Allergen-specific B cell responses in oral immunotherapy-induced desensitization, remission, and natural outgrowth in cow's milk allergy. Allergy. 2025;80(1):161–180. https://www.research-collection.ethz.ch/items/1728a226-c163-4f93-ae63-bd125055416a
9. Rad LM, et al. Regulatory B cells contribute to allergen-encapsulating nanoparticle immunotherapy efficacy for food allergy. JCI Insight. 2026;11(15):e199988. https://doi.org/10.1172/jci.insight.199988
10. Brigger D, et al. High-affinity omalizumab variants with optimized disruptive potency prevent anaphylaxis in vivo. J Allergy Clin Immunol. 2025;156(5):1290–1302. https://pubmed.ncbi.nlm.nih.gov/41081658/
11. Erives E, et al. Towards a best-in-class IgE disruptor for food allergy with Claude-enabled antibody design. bioRxiv, 2026. https://www.biorxiv.org/content/10.64898/2026.11.09.765431v1
12. National Institute of Allergy and Infectious Diseases. Omalizumab treats multi-food allergy better than oral immunotherapy (OUtMATCH Stage 2), Mar 3, 2025. https://www.niaid.nih.gov/news-events/omalizumab-treats-multi-food-allergy-better-oral-immunotherapy
13. Problem source paper: van Ree R, et al. Grand challenges in food allergy. Front Allergy. 2021. https://doi.org/10.3389/falgy.2021.668479
14. Prior work on this problem: spec audit PR #2104 (B1 dual-compartment immune reset; B2 CD22-STALs; B3 shielded allergen-bait CAAR-T). https://github.com/Okidoki9903/unsolved-science/pull/2104
15. Saunders MN, et al. Allergen-encapsulating nanoparticles reprogram pathogenic allergen-specific Th2 cells to suppress food allergy. Adv Healthc Mater. https://d-nb.info/1328909107/34
