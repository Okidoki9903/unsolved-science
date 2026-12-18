# Evidence — HLTH-20705 wet-lab prediction: low-dose radiotherapy priming enhances epcoritamab killing of DLBCL cells

## Problem
HLTH-20705 — "Radiotherapy in Combination with CD20×CD3 Bispecific Antibodies for B-Cell Lymphoma: Biological Rationale, Current Evidence, and Open Questions" (Cancers 2026, 18:2895, DOI 10.3390/cancers18172895).
Problem link: https://unsolvedscience.org/problems/HLTH-20705

The review's open question is whether and how radiotherapy (RT) can be safely and usefully combined with CD20×CD3 bispecific antibodies in B-cell lymphoma. Its central finding, after searching PubMed/MEDLINE, Cochrane and ClinicalTrials.gov through July 2026 plus a post-hoc verification search in August 2026: **direct evidence is limited to three case reports, a 7-patient subgroup and a 29-patient cohort, all non-comparative** — and, crucially, **"We did not identify direct preclinical evidence of RT enhancing CD20×CD3 BsAb activity specifically."** The review also flags antagonistic mechanisms that have barely been studied: CD20 loss, T-cell depletion, damage to draining lymphoid structures. This prediction supplies the missing preclinical test, in the cleanest possible form: irradiate only the tumour cells, add the T cells afterwards, and ask whether the combination kills more than the bispecific alone.

## Prediction (one sentence)
A single 0.5 Gy X-ray dose delivered to diffuse large B-cell lymphoma (DLBCL) cells (SU-DHL-10) 24 h before co-culture with healthy-donor peripheral blood mononuclear cells (PBMCs, effector:target 10:1) plus epcoritamab at 500 pM increases epcoritamab-specific cytotoxicity at 48 h by at least 15 percentage points versus epcoritamab alone (from ~50% to at least 65%), and raises CD20 surface expression (mean fluorescence intensity) on the tumour cells at least 1.5-fold at 24 h after irradiation.

## Grounding numbers (all read from the cited papers, none invented)

### The problem's own source review — Cancers 2026, 18:2895, DOI 10.3390/cancers18172895
- Pivotal single-agent trials: glofitamab, epcoritamab and odronextamab achieved overall response rates of **52–66% (complete response 36–39%)** in heavily pretreated relapsed/refractory DLBCL; 12-month progression-free survival only **37% with glofitamab**, median PFS **4.4 months with epcoritamab**. The gap — patients who do not respond or do not sustain response — is the clinical rationale for adding RT.
- Direct clinical evidence on RT + CD20×CD3: three case reports, one 7-patient LBCL subgroup, one 29-patient cohort (Baron et al.) with disaggregated CRS/neurotoxicity data, plus a 12-patient mixed series. **No comparator arm anywhere.**
- Baron et al.: in-field overall response rate **84% (complete response 45%) among 44 evaluable lesions** — but this pools CD20×CD3 and blinatumomab (CD19×CD3) courses, and lymphomas are intrinsically radiosensitive, so the review stresses this "cannot, without a comparator, be interpreted as evidence of additive or synergistic activity."
- CRS in 6/24 (25%) CD20×CD3 courses in Baron et al., ICANS 2/24 (8.3%) — in line with monotherapy trials.
- **Three registered prospective trials (NCT07528352, NCT06867536, NCT07634289) have no reported results.** The prediction is preclinical and distinct: it tests the CD20-upregulation mechanism in vitro, which none of the trials isolates.
- The review explicitly lists five hypothesised rationales (cytoreduction, tumour-microenvironment modulation, flare management, consolidation, urgent local control) and states the microenvironment rationale "does not demonstrate synergy with CD20×CD3-mediated immune-synapse formation" in any identified preclinical study.

### Kunala & Macklis 2001, Int J Cancer 96:178–181, DOI 10.1002/ijc.1018, PMID 11410886
- **Relatively low doses of external-beam radiotherapy cause significant and consistent increases in CD20 surface expression in vitro.** The effect is dose-related up to approximately 10 Gy and **maximal in the first day after radiotherapy**.
- The authors explicitly propose the combination this prediction tests: "a short pretreatment course of external beam radiotherapy with a subsequent course of immunotherapy using either an unlabeled antibody or a radio-immunotoxin" — for anti-CD20 antibodies, not bispecifics, which did not exist then.

### Gupta et al. 2008, Free Radic Biol Med 44:614–623, DOI 10.1016/j.freeradbiomed.2007.10.048, PMID 18060882, PMCID PMC2917596
- In Burkitt lymphoma lines Daudi and Raji, **0.5 Gy X-irradiation raised cell-surface CD20, maximal at 20 h (Daudi) and 12 h (Raji)**; higher doses (1.5 Gy Daudi, 2.0 Gy Raji, ~37% cell death) also raised CD20 significantly, maximal at 24 h and 16 h respectively. The increase was transient but remained significantly above control.
- **H2O2 (1 µM) gave a 1.65 ± 0.24-fold (Raji, 12 h) and 1.58 ± 0.18-fold (Daudi, 20 h) increase in CD20**; the glutathione-depleting agent BSO gave 2.3 ± 0.21-fold and 2.16 ± 0.24-fold. The radiation-induced increase was of similar magnitude to the 0.5 Gy effect.
- **Amifostine (0.1 µg/mL, 1 h before irradiation) significantly inhibited the radiation-induced increase in CD20** at both 0.5 Gy and the higher doses — the mechanistic control used in this prediction.
- Radiosensitivity: clonogenic **LD50 3.2 ± 0.4 Gy (Raji) and 1.7 ± 0.2 Gy (Daudi)**. At 0.5 Gy, cytochrome c release was not detected at 24 or 48 h in Daudi cells — i.e. **0.5 Gy is sublethal**, which is why the prediction uses 0.5 Gy rather than 2 Gy: it isolates the CD20 signal from direct radiation killing.
- Mechanism: CD20 upregulation is redox-driven (ROS generation peaked 2.8 ± 0.3-fold at 12 h in Raji after 0.5 Gy) and transcriptionally regulated (actinomycin D blocked the 10 Gy-induced rise in the earlier work).

### Engelberts et al. 2020, EBioMedicine 52:102625, DOI 10.1016/j.ebiom.2019.102625
- Epcoritamab (DuoBody-CD3xCD20, GEN3013) induced highly potent T-cell activation and T-cell-mediated cytotoxicity towards malignant B cells in vitro and anti-tumour activity in humanised mouse models, also in the presence of excess competing CD20 antibody.
- **Honest counter-note from this paper (see Caveats): epcoritamab's potency "could not be explained by CD20 expression levels or binding characteristics of its CD20-binding Fab arm."** A CD20 rise therefore does not guarantee more killing — which is exactly why this is a genuine test, not a foregone conclusion.

### van der Horst et al. 2021, Blood Cancer J 11:38, DOI 10.1038/s41408-021-00430-6
- Epcoritamab at **30 ng/mL with healthy-donor PBMCs at E:T 10:1** mediated median cytotoxicity of **65% in DLBCL (range 0–93%, n = 16)**, 69% in FL (n = 15) and 84% in MCL (n = 8) primary tumour cells.
- **EC50 median 0.32 ng/mL (range 0.04–3.7 ng/mL) in DLBCL.** The assay format (PBMCs 10:1, flow-cytometric cytotoxicity, % cytotoxicity = 100 − % viability) is the template for this prediction's protocol.

### Bray et al. 2025, Br J Haematol 206:1350–1354, DOI 10.1111/bjh.20033, PMID 40032583
- Head-to-head in vitro comparison of four CD20×CD3 biosimilars (ProteoGenix) against DLBCL lines with CD20 spanning ~100-fold, flow-cytometry cytotoxicity assay, healthy-volunteer PBMCs, 24 h.
- **Epcoritamab EC50 71 pM (UoL-RAD, 148,600 CD20 molecules/cell) and 537 pM (SU-DHL-10, 588,400 CD20 molecules/cell).** This fixes the prediction's dose: **500 pM ≈ EC50 in SU-DHL-10**, so baseline killing is ~50% and there is headroom to detect enhancement.
- **UoL-AME (2,300 CD20 molecules/cell) was resistant to epcoritamab (EC50 > 10,000 pM)** — killing is CD20-gated at the low end, which is the mechanistic basis for expecting a CD20 rise to help.
- **Karpas-1718 (52,820 CD20 molecules/cell) was resistant to all four bispecifics (EC50 > 10,000 pM) despite BsAb binding and marked T-cell activation/degranulation** — intrinsic resistance exists, so a negative result in a different line would not by itself invalidate the SU-DHL-10 test.

### Rituximab + radiation synergy (precedent for the combination logic)
- J Radiat Res 2006;47(2):183 — rituximab (10 µg/mL) 24 h before a single 9 Gy dose markedly enhanced radiation-triggered apoptosis and cell-growth delay in RL and Raji B-lymphoma cells (and abrogated Raji radioresistance), via caspase-dependent and -independent mechanisms. The reverse sequencing (antibody before RT) is already known to synergise; **this prediction tests the opposite, clinically motivated sequencing — RT first, to raise the target — with a bispecific instead of a naked antibody.**

## Gap verification (genuinely untested)
- The HLTH-20705 source review (searches through August 2026) states: "We did not identify direct preclinical evidence of RT enhancing CD20×CD3 BsAb activity specifically" and "We are not aware of direct CD20×CD3-specific data addressing any of these possibilities" (the antagonistic mechanisms).
- Targeted searches for "epcoritamab" + radiation/radiotherapy return only the review itself, the REBEL trial listing (NCT07528352, no results) and the 2023 Cancers review stating "the combination of ... epcoritamab or glofitamab with radiotherapy deserves consideration in NHL, but currently no data are available."
- No in vitro study of irradiated DLBCL cells co-cultured with PBMCs + any CD20×CD3 bispecific was found. The RT + rituximab synergy papers use a naked antibody and the opposite sequencing; the CD20-upregulation papers (Kunala 2001, Gupta 2008) never combined irradiation with a T-cell engager.

## Why the bar is set where it is
- **CD20 ≥ 1.5-fold:** just below the 1.58–1.65-fold rise H2O2 produced in the same assay system (Gupta 2008), and the radiation-induced rise was of similar magnitude to the 0.5 Gy effect. A 1.5-fold bar demands a real, reproducible upregulation while allowing for SU-DHL-10 (already CD20-high) to respond less than Daudi/Raji.
- **+15 percentage points of specific lysis:** at 500 pM (≈ EC50 537 pM) baseline killing is ~50%; +15 points (≈ 50% → ≥65%) is a substantial, clinically meaningful gain — it would move the response from the trial median towards the top of the observed range — while being smaller than the full dynamic range, so it does not demand saturation.
- **0.5 Gy, not 2 Gy:** 0.5 Gy is sublethal (no cytochrome c release at 24–48 h in Daudi; LD50s 1.7–3.2 Gy) yet still raised CD20 with a 12–20 h peak. Using 2 Gy would conflate radiation killing with bispecific killing.
- **24 h gap:** CD20 peaked 12–24 h after irradiation in both lines studied; adding PBMCs + epcoritamab at 24 h catches the peak.
- **Validity gates:** epcoritamab alone must reach ≥30% lysis (reproduces the published EC50 behaviour and guards against a dead drug batch or dead PBMCs being misread as a refutation); RT alone must kill ≤20% (guards against the dose being cytotoxic rather than priming); PBMC viability ≥80% (guards against effector failure).
- **Amifostine control:** if the enhancement disappears when amifostine blocks the CD20 rise, the mechanism is confirmed as CD20-mediated; if enhancement persists, the headline prediction can still hold but the stated mechanism is wrong — reported as such.

## Caveats (stated honestly)
- **A CD20 rise may not translate into more killing.** Engelberts et al. 2020 explicitly found epcoritamab potency could not be explained by CD20 expression levels alone. SU-DHL-10 already carries 588,400 CD20 molecules/cell — near the top of the tested range — so the gain may be blunted or absent. A negative result would be informative: it would show the RT–BsAb rationale does not work through CD20 upregulation in a high-CD20 line.
- **The review's antagonistic mechanisms are real and untested.** RT can reduce the CD20 antigenic target, deplete T cells and damage draining lymphoid structures. This design avoids T-cell depletion (T cells are added after irradiation) but cannot rule out CD20 loss in SU-DHL-10 — if CD20 falls instead of rising, that is itself a refutation of the prediction and a data point for the antagonistic hypothesis.
- **In vitro only.** This is a single co-culture assay. It says nothing about RT sequencing in patients, lymphopenia, CRS risk (one case report describes a CRS-compatible febrile episode after RT during epcoritamab therapy), or the three registered trials, which test clinical sequencing and have no results yet. No human efficacy is claimed.
- **One cell line, one bispecific, one dose.** Glofitamab was more potent than epcoritamab in the Bray 2025 head-to-head (EC50 59 pM vs 537 pM in SU-DHL-10, bivalent CD20 binding); a positive result with epcoritamab would motivate, not replace, testing glofitamab and lower-CD20 lines such as UoL-RAD.
- **The source review is a Perspective, not a systematic review** (targeted, non-systematic search; the authors flag a zero-duplicate yield as a possible search-sensitivity limitation). The "no preclinical evidence" claim rests on their search plus the targeted searches above; a non-English or conference-only preclinical report could in principle exist and was not found.
