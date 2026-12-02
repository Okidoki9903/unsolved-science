# Evidence — HLTH-20390 wet-lab prediction: apigenin in a house dust mite asthma model

## Problem
HLTH-20390 — "Bronchial asthma: difficult and unsolved problems" (Fedoseev & Emelyanov, 1991, OpenAlex W2427016183, no DOI; source cited as recorded in the repo catalog).
Problem link: https://unsolvedscience.org/problems/HLTH-20390

## Prediction (one sentence)
Oral apigenin 20 mg/kg/day, given 1 h before each house dust mite (HDM) challenge, reduces bronchoalveolar lavage fluid (BALF) eosinophil counts by at least 30% and the fraction of PAS-positive goblet cells per bronchiole by at least 30% versus vehicle in BALB/c mice sensitized and challenged intranasally with HDM extract, measured on day 14.

## Grounding numbers (all read from the cited papers, none invented)

### Yu et al. 2023, Phytother Res 37(9):4002-4017, DOI 10.1002/ptr.7859, PMID 37128812
"Apigenin ameliorates chronic asthma via MAPK pathway in mouse model of ovalbumin-induced asthma." BALB/c mice sensitized with ovalbumin (OVA); apigenin 10 or 20 mg/kg by oral gavage, dexamethasone 2 mg/kg as control.
- "Different doses of API intervention effectively reduced airway resistance in the administered group. Additionally, inflammation was downregulated, mucus secretion was reduced, and airway remodeling was inhibited in the API intervention group compared with the model group."
- "Asthma-related inflammatory cytokines, such as IgE, IL-4, IL-5, IL-13, and IL-17, were downregulated in alveolar lavage fluid."
- Mechanism: "the phosphorylation levels of ERKs, JNKs, and p38 MAPKs were inhibited in the administered group relative to the model group"; Bcl-2 upregulated, Bax and cleaved caspase-3 downregulated.
- In vitro HDM arm (same paper): "we established an in vitro model with house dust mite (HDM) stimulation, using API (10, 20 μM) for administration intervention. The results showed that API was able to improve cell viability, inhibit ROS production, and reverse HDM-induced decreases in mitochondrial membrane potential (MMP) and apoptosis in airway epithelial cells via the MAPK pathway."
- Note: the Wiley full text was unavailable at the time of writing ("technical difficulties" on the publisher page), so the in vivo numbers above are taken from the abstract; the in vitro HDM results are likewise abstract-level. No exact BALF eosinophil percentages are available from this paper in the accessible text.

### Pang et al. 2019, Int J Clin Exp Pathol 12(10):3700-3709, PMCID PMC6949738, PMID 31933758
"Apigenin attenuates PM2.5-induced airway hyperresponsiveness and inflammation by down-regulating NF-κB in murine model of asthma." Full text read. Female BALB/c mice, 6 weeks, n = 12/group; OVA sensitization and challenge; apigenin 20 mg/kg/day i.p. days 15-23; PM2.5 100 µg/mouse intranasally before each challenge; dexamethasone 2 mg/kg control.
- "Apigenin treatment markedly decreased both AHR and the percentage of eosinophils, as well as neutrophil infiltration in the bronchoalveolar lavage fluid (BALF) and lung tissue of OVA-sensitized and PM2.5-exposed mice" (P < 0.05; Figure 4, graphical only — no exact percentages in the text).
- "There were significant reductions in the levels of total serum immunoglobulin IgE and T helper cell type 2 (Th2)-related cytokines (IL-4, IL-13) and Th17-related cytokine IL-17 in BALF" (P < 0.05; Figure 7, graphical only).
- "Treatment with apigenin or dexamethasone significantly attenuated this OVA and PM2.5-induced overproduction of mucus and goblet cell hyperplasia in mice, as determined from the percentages of PAS-positive cells" (Figure 6, quantified as the percentage of PAS-positive cells per bronchiole — the endpoint this prediction adopts).
- "Treatment with apigenin or dexamethasone markedly decreased the expression of NF-κB p65" in lung (P < 0.05; Figure 8).
- Dexamethasone "failed to decrease the level of IL-17" and was less able to decrease neutrophils — apigenin beat the steroid on those two readouts.

### Li & Zhang 2013, Fitoterapia 91:298-304, DOI 10.1016/j.fitote.2013.09.009, PMID 24060907
"Apigenin protects ovalbumin-induced asthma through the regulation of Th17 cells." 50 mice in six groups: control, model, dexamethasone 2 mg/kg, apigenin 5 and 10 mg/kg.
- "Our study demonstrated that apigenin inhibited OVA-induced increases in Raw [airway resistance] and eosinophil count; interleukin (IL)-6, TNF-α and IL-17A levels were recovered."
- "Histological studies demonstrated that apigenin substantially inhibited OVA-induced eosinophilia in lung tissue and airway tissue"; flow cytometry showed apigenin "substantially inhibited Th17 cells" and Western blotting showed it "substantially inhibited RORγt protein level."
- This is the lowest effective dose on record: eosinophil-count inhibition already at 5 mg/kg — the prediction's 20 mg/kg dose sits 4× above it.

### Kim et al. 2023, J Cell Mol Med 27(13):1900-1910, DOI 10.1111/jcmm.17804, PMID 37315181, PMCID PMC10315829
"The effect of apigenin, an aryl hydrocarbon receptor antagonist, in phthalate-exacerbated eosinophilic asthma model." BALB/c mice sensitized i.p. with OVA + alum, three nebulized OVA challenges; mono-n-butyl phthalate (MnBP) in drinking water; apigenin orally for 14 days before OVA challenges.
- "MnBP treatment increased AHR, airway inflammatory cells (including eosinophils), and type 2 cytokines following OVA challenge compared to vehicle-treated mice. However, apigenin treatment reduced all asthma features, such as AHR, airway inflammation, type 2 cytokines, and the expression of the aryl hydrocarbon receptor in MnBP-augmented eosinophilic asthma."
- Fourth independent OVA-model confirmation, this time by the oral route (as in Yu 2023) and in an exacerbated, harder model.

### The HDM model (target model — what makes this prediction new)
- Hammad et al. 2010, J Exp Med 207(10):2097-2111, DOI 10.1084/jem.20101563, PMID 20819925: "mice were sensitized i.n. with 100 µg HDM extracts (Greer Laboratories) on day 0, were subsequently challenged with 10 µg HDM i.n. on days 7-11. On day 14, lungs were collected... BAL was performed with 3× 1 ml of PBS containing EDTA." This is the protocol the prediction uses verbatim. (Note: the correct DOI is 10.1084/jem.20101563 — an earlier draft of a sibling submission guessed 10.1084/jem.20100311, which is wrong.)
- HDM is the clinically relevant, naturally occurring allergen: "Whereas the surrogate allergen ovalbumin has been extremely valuable for unravelling underlying mechanisms of the disease, murine asthma models depend nowadays on naturally occurring allergens, such as house dust mite (HDM)" (Debeuf et al. 2016, Curr Protoc Mouse Biol, PMID 27248433 — cited in the sibling kaempferol submission HLTH-20237 / PR #2802, same HDM protocol).
- The OVA positive-control arm follows the standard protocol structure of Gong et al. 2012, J Nutr, DOI 10.3945/jn.111.150748 (20 µg OVA + alum s.c. days 0 and 14; 5% OVA inhalation 20 min days 28-30; drug by gavage 1 h before each challenge; BALF 24 h after the last challenge) — the same arm structure used in the kaempferol HDM submission.

### Problem source (HLTH-20390)
- Fedoseev & Emelyanov 1991, "Bronchial asthma: difficult and unsolved problems", OpenAlex W2427016183, 1 citation. The source paper could not be opened (no DOI, not indexed beyond OpenAlex); it is cited as recorded in the repo catalog, as in earlier submissions with closed-access sources. The prediction addresses the problem's core: asthma pathophysiology is still not clarified in sufficient detail, and animal models only partly mimic human disease — hence testing a compound with proven OVA-model efficacy against the natural allergen.

## Gap verification (genuinely untested)
- Quoted searches for `"apigenin" "house dust mite" asthma mouse model` and `"apigenin" Dermatophagoides asthma in vivo` return only: Yu et al. 2023 (OVA in vivo, HDM in vitro), Pang et al. 2019 (OVA in vivo), Li & Zhang 2013 (OVA in vivo), Kim et al. 2023 (OVA in vivo), and a 2023 Phytomedicine study of apigenin in chronic obese asthma (OVA in vivo; HDM only in human bronchial epithelial cells in vitro). No study tests apigenin in any in vivo HDM asthma model.
- Apigenin's anti-asthma effect has been shown in four independent OVA-model studies (2013, 2019, 2023 ×2) and in vitro against HDM-stimulated airway epithelial cells — never in an HDM-sensitized animal.

## Why the bars are set where they are
- ≥30% BALF eosinophil reduction: a chosen conservative threshold. The OVA reductions are reported as significant in all four papers without exact percentages in the accessible text (Pang 2019's BALF eosinophil percentages are in Figure 4, graphical only; Yu 2023's full text was unavailable). The same "chosen conservative threshold" precedent was used in the metformin/PD-L1 prediction (HLTH-20488, PR #2801), where the grounding flow reduction was likewise graphical only. The effect is dose-supported: Li & Zhang saw eosinophil-count inhibition at 5 mg/kg, so 20 mg/kg in a different allergen model has room to clear a 30% bar.
- ≥30% PAS-positive goblet-cell reduction: Pang 2019 quantified exactly this endpoint (percentage of PAS-positive cells per bronchiole) and found apigenin significantly attenuated OVA+PM2.5-induced mucus overproduction and goblet cell hyperplasia; Yu 2023 independently reports reduced mucus secretion at 10-20 mg/kg. 30% is a conservative fraction of a significant, two-study effect.
- The parallel OVA positive-control arm (same batch, same dose, must reproduce ≥30% eosinophil reduction) guards against a dead compound batch or dosing failure being misread as a refutation — the same guard design used in the HLTH-20247 and HLTH-20237 predictions.
- HDM is a harder test than OVA in one respect: HDM extract contains protease allergens (Der p 1, Der p 9) plus endotoxin, and drives Th2 immunity partly via TLR4 on structural cells (Hammad et al. 2010) — a broader innate trigger than alum-adjuvanted OVA, and one that acts through epithelial alarmins (IL-33/TSLP/IL-25) upstream of the MAPK/NF-κB nodes apigenin inhibits. That is exactly why the result is informative rather than a foregone conclusion.

## Caveats
- The HDM extract source matters (Greer Laboratories in Hammad 2010; Der p vs Der f; endotoxin content varies by lot) — the protocol fixes the supplier and requires recording the lot.
- Apigenin has low oral bioavailability; the 20 mg/kg oral dose is the one proven in OVA mice (Yu 2023; Kim 2023), which is why it is used rather than the i.p. route of Pang 2019.
- BALF eosinophil counts are the primary endpoint; PAS-positive goblet cells are a co-primary endpoint. Airway hyperresponsiveness (AHR) is measured in the cited OVA studies but is not predicted here, to keep the falsification criterion to the two endpoints with the cleanest grounding.
- A negative result would show the flavonoid's effect does not generalize from the artificial OVA model to the natural allergen — which is itself the point the HLTH-20390 problem raises about asthma models.
- Apigenin is a dietary flavonoid (parsley, celery, chamomile); the prediction is a preclinical mouse-model test, not a clinical claim.
