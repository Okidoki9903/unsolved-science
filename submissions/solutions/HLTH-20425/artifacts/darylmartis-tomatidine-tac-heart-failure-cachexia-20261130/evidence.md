# Evidence — HLTH-20425 wet-lab prediction: dietary tomatidine against skeletal muscle wasting in TAC-induced heart failure

## The prediction

Dietary tomatidine (0.05% in chow, from the day of surgery) reduces skeletal
muscle wasting in male C57BL/6J mice with transverse aortic constriction
(TAC)-induced heart failure at 14 weeks: gastrocnemius muscle mass loss
versus sham-operated controls is reduced by at least 50% relative to
untreated TAC mice (gastrocnemius at least 14.06 mg/mm tibia length, versus
12.79 mg/mm in untreated TAC and 15.34 mg/mm in sham, per Chaudhari et al.
2024); forelimb grip-strength decline is attenuated by at least 50% (at
least 2.17 N, versus 1.52 N in untreated TAC and 2.81 N in sham);
gastrocnemius total fiber cross-sectional area loss is attenuated by at
least 50% (at least 18.7 µm², versus 13.1 in untreated TAC and 24.3 in
sham); gastrocnemius Atrogin1 (Fbxo32) mRNA induction is reduced by at
least 50% (at most 1.25-fold versus sham, versus ~1.5-fold in untreated
TAC); and gastrocnemius phospho-S6K (Thr389) over total S6K is at least
1.5-fold higher than in untreated TAC mice.

## Why this pairing, and why it is the problem's own open question

The problem, "Cachexia in heart failure: An unsolved problem" (Lenzen,
Şimşek & Deckers, Hart Bulletin 2011, as recorded in the repo catalog via
OpenAlex W2567689096 — the article itself is closed-access, so it is cited
as recorded, contents not independently verified), is exactly the gap this
prediction closes: muscle wasting affects 20–50% of heart failure patients,
worsens functional capacity and raises mortality, and the drugs that treat
the failing heart "provide only minor benefits in reversing muscle wasting"
(Chaudhari et al. 2024). No therapy exists that directly preserves skeletal
muscle in heart failure. Tomatidine is the best-validated small-molecule
anti-atrophy agent in skeletal muscle — it works in fasting, disuse and
ageing models — but it has never been tested in any heart-failure model in
vivo. The TAC mouse is the standard, quantitatively characterized model of
heart-failure cachexia, so this is the first test of a proven anti-atrophy
compound in the disease where muscle wasting is the unsolved problem.

## Grounding numbers (all from the cited papers, none invented)

- **Dyle et al., J Biol Chem 2014, 289:14913–14924**
  (DOI 10.1074/jbc.M114.556241; PMID 24719321): tomatidine was found by a
  systems-based screen for molecules whose mRNA signature opposes human
  muscle-atrophy signatures. In cultured human and mouse myotubes it
  stimulated mTORC1 signaling (increased S6K phosphorylation, total protein,
  mitochondrial DNA) and cell growth. In mice fed 0.05% tomatidine in chow
  for 5 weeks, overall skeletal muscle mass rose **13.7% (p < 0.001)**; in
  61-week-old mice fed 0.05% for 9 weeks, overall muscle mass rose
  **14.2% (p < 0.001)**. Grip strength in vivo and EDL specific tetanic
  force ex vivo both increased, as did treadmill running distance.
  Intraperitoneal tomatidine (25 mg/kg every 12 h) reduced skeletal muscle
  mass loss and loss of specific force during 24 h fasting, with increased
  S6K phosphorylation, and reduced TA mass loss and fiber atrophy during
  7-day unilateral hindlimb immobilization, and enhanced recovery after
  remobilization. Akt phosphorylation was unchanged — the effect is
  mTORC1-specific, not general anabolic signaling.
- **Ebert et al., J Biol Chem 2015, 290:25497–25511**
  (DOI 10.1074/jbc.M115.681445; PMID 26338703): in 22-month-old mice fed
  0.05% tomatidine (or 0.27% ursolic acid) for 2 months, muscle mass rose
  **~10%** and muscle strength rose **~30%** (specific force +33%),
  restoring aged muscle toward young-adult levels. The mechanism is
  repression of the ATF4 transcriptional program: the mRNAs repressed by
  tomatidine in aged muscle are positively regulated by ATF4, and targeted
  reduction of skeletal-muscle ATF4 expression reproduced the same rescue
  of strength, quality and mass.
- **Chaudhari et al., Skelet Muscle 2024, 14:24**
  (DOI 10.1186/s13395-024-00354-2; PMID 39425168): male C57BL/6J mice,
  12 weeks old, TAC with a 27-gauge needle. No muscle loss at 4 or 8 weeks;
  after **14 weeks**, gastrocnemius **15.34 ± 2.0 vs 12.79 ± 2.0 mg/mm
  tibia (−16.6%, p = 0.02)** and soleus **4.24 ± 0.80 vs 3.50 ± 0.62
  mg/mm (−17.5%, p = 0.04)**, while TA and EDL were unchanged. Total
  gastrocnemius fiber cross-sectional area **24.3 ± 7.7 vs 13.1 ± 7.2 µm²
  (−46%, p = 0.04)**. Forelimb grip strength **2.81 ± 0.36 vs 1.52 ± 0.27
  N (−46%, p = 0.0001)**; total grip strength **3.56 ± 0.29 vs 2.64 ±
  0.32 N (−26%, p = 0.0001)**. Gastrocnemius *Atrogin1* mRNA **~1.5-fold
  (p < 0.05)**; *Trim63/MuRF1* trended up (p = 0.08, not significant);
  *TNF-α* **~1–2-fold (p = 0.004)**. Ejection fraction **68 ± 5.7% vs
  28 ± 13.0% (p = 0.00001)**, confirming heart failure. HNE and acrolein
  protein adducts rose ~2–3-fold and ALDH2 fell ~1.5-fold in the atrophic
  gastrocnemius.
- **Aquila et al., Cells 2020, 9:2536**
  (DOI 10.3390/cells9122536; PMID 33255345): a cachexia review stating
  explicitly that "other natural alkaloids have not been tested for
  managing cachexia but call for proper investigation. For instance,
  tomatidine ... Therefore, it remains to be seen whether tomatidine ...
  will have a beneficial effect also against CC-mediated muscle atrophy."
  (That statement is about cancer cachexia; the heart-failure gap is
  established by the literature search below.)

The bars are set at half the demonstrated effect, not at the full effect.
Tomatidine raised muscle mass 13.7–14.2% in healthy and middle-aged mice
and 10% in aged mice, against a TAC-induced gastrocnemius loss of only
16.6% — so a ≥50% rescue (8.3 percentage points of mass) sits well inside
the demonstrated effect size. The grip-strength bar (50% attenuation of a
46% decline) is likewise conservative against the ~30% strength gain
tomatidine produced in aged mice. The phospho-S6K bar (≥1.5-fold vs
untreated TAC) is the mechanistic readout Dyle et al. used to demonstrate
mTORC1 activation in muscle.

## Verification that the test is genuinely unreported

Searched (2026-11-30): "tomatidine heart failure cardiac hypertrophy TAC",
"tomatidine cancer cachexia muscle wasting C26 mouse study", "tomatidine
rat skeletal muscle study", and the cachexia review's own statement above.
Results: tomatidine's in vivo muscle work is confined to fasting,
immobilization and ageing models (Dyle 2014; Ebert 2015), plus C. elegans
mitophagy and lifespan studies. The only cardiac exposure anywhere is
tomatidine stimulating maturation of human embryonic stem cell-derived
cardiomyocytes in vitro (Exp Mol Med 2022, DOI 10.1038/s12276-022-00746-8)
— no heart-failure animal model, no TAC study, no cachexia study of any
kind has tested tomatidine. The Aquila et al. 2020 review says so in so
many words for cancer cachexia, and no heart-failure cachexia test exists
either.

## Honest caveats, stated in the submission

- **Heart-failure muscle is not fasting or disuse muscle.** Tomatidine's
  wins were in fasting, immobilization and ageing atrophy. TAC muscle adds
  chronic inflammation (TNF-α up 1–2-fold), carbonyl stress (HNE/acrolein
  adducts up 2–3-fold, ALDH2 down 1.5-fold) and anabolic resistance, and
  Chaudhari et al. note that antioxidant interventions in heart failure
  failed to improve cardiac function. mTORC1 activation may be blunted in
  this milieu; a null result would be informative, not a failure of the
  prediction format.
- **Long experiment, late onset.** Muscle loss in the TAC model appears
  only at 14 weeks (none at 4 or 8 weeks), so the study needs 14 weeks of
  dosing plus TAC surgical attrition; n ≥ 10 per group is the minimum, and
  the protocol should pre-register a replacement rule for peri-operative
  deaths.
- **Cardiac confound.** Tomatidine matures cardiomyocytes in vitro, so an
  in vivo cardiac effect cannot be excluded a priori. The protocol guards
  this by requiring ejection fraction to be reported for both TAC groups
  and by treating a >10-percentage-point EF difference between the TAC
  groups as making the muscle result uninterpretable as a direct muscle
  effect. A tomatidine benefit on the heart itself would be a separate,
  interesting finding — it is not what this prediction claims.
- **Sex.** All grounding data are in male mice (Chaudhari et al. used male
  C57BL/6J; Dyle/Ebert used male mice). The prediction is explicitly
  male-only; a female cohort would be a follow-up, not part of this test.
  A recent rat TAC study found sex-specific muscle effects, so the result
  may not generalize to females.
- **No human claim.** Tomatidine has no human trial data; dietary exposure
  from green tomatoes is far below the 0.05% chow dose. A positive mouse
  result would motivate, not justify, human work.
- **Problem source.** The problem's source (Lenzen et al. 2011, Hart
  Bulletin) is closed-access; it is cited as recorded in the repo catalog
  and its contents were not independently verified. The prediction is
  grounded in the primary literature above, not in that review.
