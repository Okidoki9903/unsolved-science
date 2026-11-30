# Evidence — HLTH-20399: semaglutide slows kidney disease in Col4a3-/- (Alport) mice

## Problem

HLTH-20399 — "Thin basement membrane disease and autosomal dominant Alport
syndrome are a unity of opposites. Modern ideas and unsolved problems" (2023,
DOI 10.28996/2618-9801-2023-4-554-563; catalog source OpenAlex — the Russian
journal page could not be opened in this session, so the DOI is cited as
recorded in the repo catalog). Alport syndrome is a progressive monogenic
glomerular disease caused by COL4A3/COL4A4/COL4A5 variants that disrupt the
glomerular basement membrane (GBM), driving albuminuria, glomerulosclerosis,
tubulointerstitial fibrosis and early kidney failure. RAAS blockade is the only
standard therapy and does not stop progression. This prediction tests the
first GLP-1 receptor agonist in an Alport model — a drug class a 2025 review
explicitly flags as promising for Alport but never tested in it.

## Prediction

Semaglutide 30 nmol/kg/day s.c., started at 4 weeks of age in Col4a3-/-
mice, reduces urine albumin-to-creatinine ratio (UACR) by at least 30% versus
vehicle at 8 weeks of age (after 4 weeks of treatment), and extends mean
survival by at least 15% versus vehicle (at least 73 days vs 63.7 days).

## Grounding numbers (all verified in the cited papers)

### 1. No GLP-1 receptor agonist has ever been tested in any Alport model or patient

Boeckhaus, Mabillard & Sayer 2025, J Rare Dis 4:5,
DOI 10.1007/s44162-024-00065-8 (PMID 40026358, full text read on PMC):

- A dedicated review asking whether GLP-1 RAs are "another promising therapy
  for Alport syndrome?" It summarises preclinical and clinical GLP-1 RA data
  — all of it from diabetic kidney disease or other CKD models — and
  concludes that application in Alport "requires further exploration" and
  advocates "further research into their application in AS" plus inclusion of
  Alport patients in future trials. No GLP-1 RA study in any Alport model or
  in Alport patients is cited anywhere in the review.
- Alport patients were excluded from the major CKD trials; the review notes
  this explicitly.
- Mechanism rationale: GLP-1 RAs inhibit oxidative stress (NADPH oxidase via
  cAMP-PKA), suppress TGF-beta-driven fibrosis, reduce TNF-alpha/NF-kB
  signalling, protect podocytes and promote natriuresis — the pathways that
  drive Alport progression after GBM disruption.

### 2. The Col4a3-/- model and its published numbers

Zhu et al. 2023, J Am Soc Nephrol 34:1513–1520,
DOI 10.1681/ASN.0000000000000186 (PMID 37428955):

- Preclinical randomised controlled trial in Col4a3-deficient mice with
  established Alport nephropathy (treatment from 6 weeks of age, when mice
  already had elevated creatinine and albuminuria, glomerulosclerosis,
  interstitial fibrosis and tubular atrophy). 40 male + 40 female mice,
  block-randomised.
- Mean survival: vehicle **63.7 ± 10.0 days**; ramipril 10 mg/kg
  **77.3 ± 5.3 days** (+21%); ramipril + empagliflozin 30 mg/kg
  **80.3 ± 11.0 days**; triple therapy + finerenone 10 mg/kg
  **103.1 ± 20.3 days**. UACR was lower in the triple-therapy group.
- This gives the model its anchor numbers and a ready positive control:
  ramipril monotherapy extended survival 21% even when started late at
  6 weeks. The survival bar in this prediction (≥15%) sits below that.

Gross et al. 2012, Kidney Int 81:494–501, DOI 10.1038/ki.2011.407
(cited in the Boeckhaus review): early ACE inhibition in Alport mice delays
renal failure — the basis for starting treatment at 4 weeks of age, when
albuminuria is first detectable, rather than at 6 weeks.

### 3. Semaglutide's kidney effect in mice — the dose and the effect size

Dalbøge et al. 2022, Biomedicines 10:1661,
DOI 10.3390/biomedicines10071661:

- Semaglutide **30 nmol/kg/day s.c. for 11 weeks** in db/db UNx-ReninAAV
  mice (hypertension-accelerated advanced diabetic kidney disease):
  albumin-to-creatinine ratio **5,417 ± 1,825 vs 51,573 ± 7,669 µg/mg**
  (vehicle) — roughly a **90% reduction**, p < 0.001 — with notable
  improvements in glomerulosclerosis severity, podocyte filtration slit
  density, urine/renal KIM-1 and gene-expression markers of inflammation and
  fibrogenesis.
- The 30 nmol/kg/day dose and the UACR readout are adopted directly from
  this study. The ≥30% UACR bar is far below the ~90% reduction seen there.

### 4. Semaglutide's kidney effect in humans — the low end of the range

Perkovic et al. 2024, N Engl J Med 391:109–121 (FLOW),
DOI 10.1056/NEJMoa2403347:

- Semaglutide 1.0 mg once weekly in CKD with type 2 diabetes: primary
  kidney outcome (kidney failure, ≥50% eGFR decline, or kidney/CV death)
  reduced **24%** (HR 0.76, 95% CI 0.66–0.88, p = 0.0003); at 104 weeks
  UACR fell **40%** on semaglutide vs **12%** on placebo; eGFR decline
  −2.19 vs −3.36 ml/min/1.73 m² per year.
- Pooled SUSTAIN-6/LEADER analysis (cited in the Boeckhaus review):
  semaglutide and liraglutide reduced albuminuria **24% versus placebo**
  at 2 years.
- The ≥30% UACR bar sits at the low end of the human range (net ~32%
  vs placebo in FLOW) and far below the mouse diabetic-model effect (~90%).

### 5. The honest caveat: GLP-1 RA anti-fibrotic effects are unproven in non-diabetic kidney disease

Nielsen et al. 2016, PLoS One 11:e0168396,
DOI 10.1371/journal.pone.0168396:

- Liraglutide 1,000 µg/kg/day s.c. for 13 weeks in LDLr-/- mice with
  5/6 nephrectomy (non-diabetic uraemia): reduced kidney inflammation and
  atherosclerosis (~40%) but had **no effect on fibrosis markers
  (Col1a1, Col3a1) or kidney histology**.
- This is why interstitial fibrosis is a secondary, not falsifying, bar
  here: the anti-inflammatory effect of GLP-1 RAs transfers across models,
  but the anti-fibrotic effect in non-diabetic CKD is not established.
  If semaglutide lowers albuminuria without touching fibrosis, that is
  itself an informative result.

## Genuinely untested

Targeted searches ("semaglutide Alport mouse Col4a3", "GLP-1 Alport mouse",
"Alport syndrome GLP-1 clinical trial") return only the Boeckhaus 2025
review and general Alport therapy reviews, which list GLP-1 RAs as a
candidate class with no study attached. The only Alport-specific
randomised trial of a metabolic modulator is dapagliflozin
(DOUBLE_PROTECT, NCT05944016). No GLP-1 RA — semaglutide, liraglutide,
dulaglutide or any other — has been tested in Col4a3-/-, Col4a5-mutant or
any other Alport mouse model, or in Alport patients.

## Honest caveats stated here

- All quantitative GLP-1 RA kidney data come from diabetic models or
  diabetic patients; Alport's GBM defect is structural, and the drug may
  lower albuminuria without slowing the underlying sclerosis. The
  prediction tests exactly that transfer.
- GLP-1 RAs reduce appetite and body weight; in rapidly progressive
  Col4a3-/- mice this could confound survival. Body weight and food intake
  are measured weekly and reported, and a sensitivity analysis with body
  weight as a covariate is pre-specified; >15% weight loss vs vehicle is
  flagged as a confound.
- Hypoglycaemia risk is low (glucose-dependent mechanism) but fasting
  glucose is monitored.
- The mechanism claims in the review (TGF-beta suppression, Nrf2
  activation, podocyte protection) come from diabetic models, not Alport.
- In vitro only in the sense that this is a mouse-model prediction; no
  human claim is made.
