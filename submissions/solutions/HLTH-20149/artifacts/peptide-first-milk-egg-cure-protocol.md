# Can a finite peptide treatment produce six-month remission of both milk and egg allergy in adults?

**HLTH-20149 · Clinical prediction · cmcalebm-blip · 2 December 2026**

The proposed test asks whether more adults can eat an ordinary serving of **both** foods after a finite course of milk- and egg-specific peptides and six months without maintenance exposure. The unit of success is one person passing both challenges. This is a prediction for one IgE-mediated adult population within a broad food-allergy catalog entry. No participants, candidate product, or trial results are submitted.

## What motivates the prediction

| Evidence | Observed result | Inference for this proposal |
|---|---|---|
| Voskamp et al., phase 1 peanut peptide study, PMID 38112286 | Human basophil testing and a small adult safety study support evaluating this mode of antigen presentation. | Each new milk and egg formulation needs its own safety and recognition data. |
| Aravax, PVX108 pediatric peanut phase 2, NCT05621317, sponsor report of 12 November 2026 | At month 12, the higher-dose and placebo arms showed 2.4-fold and 1.2-fold changes in maximum tolerated dose. The sponsor describes persistence at month 18 without reporting an arm-level effect estimate or uncertainty for that visit. | A shift in peanut reaction threshold motivates testing a peptide approach. It supplies neither an adult dual-remission rate nor a control rate for powering this study. |
| Wood et al., randomized milk oral immunotherapy study, PMID 26581915 | Adding omalizumab improved dosing safety. After withdrawal, 48.1% versus 35.7% achieved sustained unresponsiveness (P = 0.42). | Safety during treatment and remission after withdrawal require separate comparisons. The durability estimate leaves room for benefit or harm. |
| Lloyd et al., PREMO, PMID 41097819 | After eight weeks of avoidance, 11/20 children in the egg cohort and 10/20 in the milk cohort passed. Each cohort received an open-label intervention. | Separate cohorts cannot estimate how often the same adult passes both foods. Multiplying their rates would assume independence and transportability. |

The biological hypothesis is that peptide presentation changes allergen-specific T-cell help enough to reduce reactions to whole foods. Persistent IgE-producing cells, incomplete recognition across participants, or a response that fades during avoidance could each defeat it. A candidate might cover caseins and whey for milk and ovomucoid and ovalbumin for egg. These are target families only. The proposed experiment addresses a separate question from the immune-depletion strategy in PR #2104.

## Candidate status — 2 December 2026 (IgE-mask correction)

The prediction above is unchanged. The candidate set is not: a correction to the egg IgE-avoidance mask held all three shortlisted egg peptides, and the effective shortlist is now zero.

**How the shortlist was built.** An in-silico screen scored 876 sliding 15-mers over four mature allergen chains (Bos d 9, Bos d 5, Gal d 1, Gal d 2) with MixMHC2pred 2.1-beta1 against 10 HLA alleles (7 DR + 3 DQ); strong binder = %Rank ≤ 2.0. The pass rule, set before looking, was zero overlap with experimentally mapped linear IgE epitopes plus ≥3 residues clearance. Four candidates emerged, all ovalbumin. A second predictor, NetMHCIIpan 4.3, cross-checked them (6 of 11 strong calls confirmed): B2 `EKYNLTSVLMAMGIT` was killed (both strong calls contradicted), A1 was demoted to a 2-DR binder, B1 was confirmed DQ-only, and B3 was strengthened to three strong-binder alleles.

**What the original mask missed.** The Gal d 2 IgE map omitted three experimentally IgE-interacting segments, each verified by exact sequence match against the UniProt P01012 mature chain:

- Ovalbumin 11–19, peptide `CFDVFKELK` — specific inhibition of human IgE in sera from egg-allergic patients. Elsayed & Stavseng, *Int Arch Allergy Immunol* 1994;104(1):65–71, https://doi.org/10.1159/000236710
- Ovalbumin 56–70 — human IgE inhibition in the same 1994 study.
- Ovalbumin 357–366, peptide `EFRADHPFLF` — IgE-binding epitope in two patients; as a haptenic peptide it completely inhibited basophil histamine release in one patient and by more than 40% in another. Honma et al., *Clin Exp Immunol* 1996;103(3):446–453, https://doi.org/10.1111/j.1365-2249.1996.tb08301.x

**Old versus new clearance.** The rerun recomputed pass/fail for all 876 windows from the existing scores (no new predictor jobs); the recompute reproduced the original values exactly before the mask change, so the comparison is clean.

| Candidate | Old clearance | New result |
|---|---|---|
| A1 `FDVFKELKVHHANEN` (Gal d 2, 12–26) | 11-residue gap, pass | 8-residue overlap with 11–19, fail |
| B1 `AEAGVDAASVSEEFR` (Gal d 2, 345–359) | 8-residue gap, pass | 3-residue overlap with 357–366, fail |
| B3 `INKVVRFDKLPGFGD` (Gal d 2, 53–67) | 3-residue gap, pass | 12-residue overlap with 56–70, fail |

**Whole-screen effect.** Gal d 2 passing windows 127 → 73; passing + strong 20 → 8; Tier A 1 → 0; Tier B (clustered) 3 → 1. Fifty-four windows changed status, all PASS→FAIL, zero FAIL→PASS (20 around 11–19, 21 around 56–70, 13 around 357–366). The other three proteins are unchanged. The single surviving Tier B window is B2, already killed by the NetMHCIIpan cross-check — so the effective shortlist is **zero**. Gal d 2 IgE coverage rose from 31% to 39.5% of the chain.

**What the holds mean.** A1, B1, and B3 are HELD as product candidates: each fails the project's own zero-overlap-plus-three-residues rule. None of the three findings proves the exact 15-mer activates basophils — the hold is about the rule, not proven activation. The three peptides remain only as research comparators in ex vivo basophil testing, where a negative result cannot reverse their map exclusions.

**Next steps.** (1) Expanded screen: adjudicate the disputed κ-casein tract (mature 82–91) first, investigate bovine serum albumin (Bos d 6) as the best secondary milk protein, and run the interval-only audit for αS2-/β-casein (predicted geometric zeros even at 9-mers) and α-lactalbumin before any further HLA scoring. (2) Egg replacement hunt alongside the milk hunt — new egg candidates must clear the corrected mask. (3) Ex vivo basophil-activation plan, priced separately for the comparator arm (A1/B1/B3) and the advancement arm (replacement candidates, once they clear the mask). No candidate is nominated for formulation until one clears the corrected mask and passes effector-cell testing.

## Milk audit and replacement targets — 2 December 2026

The prediction above is unchanged. The candidate hunt moved: the interval-only milk audit closed the remaining milk proteins as geometric zeros, and the replacement hunt now has two named targets.

**Milk audit — sequence-aligned interval unions, ±3-residue buffer.** For each protein, every published IgE interval was unioned on the mature chain and expanded by three residues on each side (clipped to the chain). A 9-mer needs a 15-residue unmasked gap, a 12-mer 18, a 15-mer 21 (12/15/18 at a true chain terminus). No 9-, 12-, or 15-mer survives in any audited protein.

| Protein | Mature length | Raw coverage | Post-buffer coverage | Longest post-buffer run | Surviving 9/12/15-mers | Verdict |
|---|---|---|---|---|---|---|
| αS2-casein / Bos d 10 (P02663) | 207 aa (16–222) | 172/207 (83.1%) | 191/207 (92.3%) | 8 aa (132–139) | 0 / 0 / 0 | CLOSED |
| β-casein / Bos d 11 (P02666) | 209 aa (16–224) | 154/209 (73.7%) | 185/209 (88.5%) | 8 aa (96–103, 124–131) | 0 / 0 / 0 | CLOSED |
| κ-casein / Bos d 12 (P02668) | 169 aa (22–190) | 152/169 (89.9%) | 167/169 (98.8%) | 2 aa (16–17) | 0 / 0 / 0 | CLOSED |
| α-lactalbumin / Bos d 4 (P00711) | 123 aa (20–142) | 100/123 (81.3%) | 113/123 (91.9%) | 6 aa (38–43) | 0 / 0 / 0 | CLOSED |

IgE intervals used: αS2-casein — Busse et al. 2002 (PMID 12373003): 31–44, 43–56, 83–100, 93–108, 105–114, 117–128, 143–158, 157–172, 165–188, 191–200; Cerecedo et al. 2008 (DOI 10.1016/j.jaci.2008.06.040): 1–32, 67–86. β-casein — Chatchatee et al. 2001 (PMID 11529896): 1–16, 45–54, 55–70, 83–92, 107–120, 135–144, 149–164, 167–184, 185–208; Cerecedo et al. 2008: 25–50. κ-casein — Chatchatee et al. 2001 and Han et al. 2008 (PMID 18186809): 1–12, 21–78, 81–94, 95–124, 129–166. α-lactalbumin — Järvinen et al. 2001 (PMID 11729348): 1–16, 13–26, 47–58, 93–102; Hochwallner et al. 2010 (PMID 20466413): 1–34, 60–79, 90–123. αS1-casein (Bos d 9) and β-lactoglobulin (Bos d 5) were already closed in the original 876-window screen (their IgE maps cover 64% and 94% of their chains) — so all four caseins and both major whey proteins are now closed as geometric zeros under the project's rule.

**κ-casein adjudication — the last tract is closed.** The precursor 100–115 / mature 79–94 tract was the only disputed opening. It is closed by three experimentally IgE-reactive decapeptides mapping literally inside it, each verified by exact sequence match against UniProt P02668: `NTVPAKSCQA` (mature 81–90), `VPAKSCQAQP` (mature 83–92), and `AKSCQAQPTT` (mature 85–94); the 14-residue tract `NTVPAKSCQAQPTT` matches P02668 mature 81–94 exactly. Incorporating 81–94 eliminates both putative 9-mers (mature 82–90 and 83–91), leaving a maximum post-buffer run of 2 residues. Sources: Chatchatee et al. 2001 (PMID 11529896, DOI 10.1046/j.1365-2222.2001.01167.x); Han et al. 2008 (PMID 18186809, DOI 10.1111/j.1398-9995.2007.01539.x). IEDB entries 115876, 116020, 115679 as reported.

**T-cell overlay.** Archila et al. 2017 (*J Allergy Clin Immunol* 140(3):854–857.e6, PMID 28343843) identified 23 human CD4+ T-cell epitopes by MHC-II tetramer mapping in milk-allergic patients (5 αS1-casein, 8 β-casein, 3 αS2-casein, 4 κ-casein, 3 β-lactoglobulin). Every tetramer-validated casein epitope intersects the buffered IgE mask — the geometric zero is a closed finding, not a gap in the search.

**Replacement targets.** (1) Hen egg lysozyme, Gal d 4 (P00698, mature 129 aa) — first target. Wang et al., *J Agric Food Chem* 2023;71(16):6458–6467 (PMID 37053565, DOI 10.1021/acs.jafc.3c00386) mapped seven linear IgE epitopes with three dominant, including AA31–34 and AA88–91 as shared dominant epitopes at pooled and individual levels. Primary risk: heat-lability — lysozyme sensitization tracks raw or lightly heated egg, which threatens the cooked-egg challenge endpoint. (2) Bovine serum albumin, Bos d 6 (P02769, mature 583 aa) — the sole open milk protein, contingent on milk-donor IgE and T-cell verification before any nomination; no known human BSA T-cell epitope currently clears the IgE mask. (3) Gal d 2 surviving clusters (289–303, 302–316, 270–284, 214–228): none qualifies today — 289–303 contains B2, already killed by the NetMHCIIpan cross-check, and the other three clusters have not passed NetMHCIIpan cross-validation.

**DQ8 population verdict.** Sidney et al. 2010 (*J Immunol* 185(7):4189–4198, Table I, PMID 20810981, DOI 10.4049/jimmunol.1001006) gives phenotypic frequencies for DQ8 (DQA1*03:01/DQB1*03:02): Europe 12.7%, North America 67.6%, South America 24.0%, Sub-Saharan Africa 4.7%, Southwest Asia 0.0%, cross-region average 23.4%; DQ2.5 Europe 19.1% / average 10.9%; DQ6.2 Europe 16.3% / average 12.6%. A DQ8-only peptide (such as B1) is not viable as a standalone population-level product; any DQ-restricted replacement candidate must be paired with promiscuous HLA-DR binders, targeting ≥80% joint population coverage.

**Verified formulation numbers (comparators A1/B1/B3, held as product candidates).** Independently recomputed from IUPAC residue masses and Bjellqvist pKa values:

| Peptide | Formula | MW avg / mono (Da) | pI | Charge pH 7.4 / pH 5.0 |
|---|---|---|---|---|
| A1 `FDVFKELKVHHANEN` | C83H123N23O24 | 1827.0 / 1825.9111 | 6.01 | −1.37 / +1.38 (dual-His charge flip) |
| B1 `AEAGVDAASVSEEFR` | C64H100N18O26 | 1537.6 / 1536.7056 | 4.00 | −3.44 / −2.21 |
| B3 `INKVVRFDKLPGFGD` | C79H125N21O21 | 1705.0 / 1703.9359 | 8.59 | +0.55 / +1.23 |

Modular formulation platform (proposal): lyophilized single-use vial, reconstituted to 0.10 mL for one intradermal wheal; if co-solubility fails from opposite net charges (acidic B1 vs basic B3 at pH 5.0), use a two-vial/two-site split — acidic-pI vial + basic-pI vial, 0.10 mL each at separate sites. Default to native free termini; C-terminal amidation only if needed; avoid N-terminal acetylation, D-amino acids, PEGylation, stapling, and cyclization (each risks disrupting TCR/MHC-II register recognition). Confirmed PVX108 precedent (Voskamp et al. 2024, PMID 38112286; Phase 2 reporting): 7 synthetic peptides, 11–20 aa, 5 and 50 nmol monthly intradermal for 12 months, 0.1 mL dose volume, 96% completion (68/71), zero treatment-related anaphylaxis.

**Ex vivo basophil-activation (BAT) design.** Thirty evaluable allergic adults (15 dual, 8 egg-only, 7 milk-only) plus 6 tolerant controls; individual peptides and mixtures tested at six tenfold concentrations, duplicates — 72 test wells per donor. Validity: ≥500 gated basophils per condition, vehicle <5% CD63+, anti-IgE >10%, relevant whole-food extract ≥15%. An individual positive is a valid duplicate mean ≥15% CD63+ and ≥10 percentage points above matched vehicle at any qualified concentration, confirmed on a fresh draw with an independently prepared lot. With zero responders, the one-sided exact 95% upper bounds are 12.2% (n=23 egg-relevant), 12.7% (n=22 milk-relevant), and 18.1% (n=15 dual).

## BAT costing plan — 2 December 2026

All figures are ESTIMATES on a US academic / core-facility basis (HLTH20149_BAT_Lab_Costing_Plan.pdf, 2 pages, 2 December 2026). Internal arithmetic was re-added exactly; rate bases were confirmed against primary sources (see below).

Itemized budget — full pilot (3 comparators + 2 advancement leads):

| # | Item | Cost (ESTIMATE) | Basis |
|---|---|---|---|
| 1 | Recruitment, screening & phlebotomy (36 + 6–9 replacements) | $12,600–$25,200 | 42–45 screened/drawn × $300–$560/donor; CRC time, stipend $75–$150, phlebotomy, sIgE verification; typical US academic CTRC rates |
| 2 | High-resolution NGS HLA typing (36 evaluable donors) | $7,200–$12,600 | 36 × $200–$350/sample; basis: HistoGenetics SEC-filed NGS HLA rate $250/sample, Class I+II 8× HR (SEC Ex. 10.24, BriaCell/HistoGenetics HLA Typing Service Agreement, June 2019) |
| 3a | Comparator peptides A1, B1, B3 (2 independent lots each) | $5,400–$10,800 | 6 lots × $900–$1,800/lot; ≥95% HPLC, MS, LAL ≤0.01 EU/µg, DLS/SEC aggregation; GenScript/AAPPTec pricing |
| 3b | Advancement peptides (per candidate; 2 independent lots) | $1,800–$3,600 per candidate | Scaled ×2 in the full-pilot total |
| 4 | Assay setup, optimization & pre-qualification | $6,000–$12,000 | 40–60 h tech/scientist $95–$158/h; Fred Hutch/OHSU 2025–26 flow-core sheets; + 3 pilot blood runs for solubility/gating lock |
| 5 | Per-donor BAT execution (36 donors; ~88 wells/donor) | $25,200–$46,800 | 36 × $700–$1,300/donor; ~3.5 h flow cytometer @ $66–$188/h + tech labor + FlowCAST/CD63/CD203c kits |
| 6 | Repeat draws + independent-lot verification (budget 4 repeats) | $2,800–$5,600 | 4 × $700–$1,400/repeat |
| 7 | Controls & specialty reagents | $2,500–$5,000 | Whole milk/egg extracts, native Gal d 2, milk parent protein, anti-IgE, fMLP, irrelevant peptide mix, buffers, sterile consumables |
| 8 | Blinded data analysis, gating audit & final report | $4,500–$9,000 | 30–50 h biostatistician/flow specialist $150–$180/h; FlowJo audit, continuous curves, exact 95% bounds, CSR-grade report |

Totals (ESTIMATES): direct subtotal, full pilot $69,800–$134,200; comparator arm alone (direct) $66,200–$127,000; +$1,800–$3,600 direct per advancement peptide. Institutional indirects / F&A (50% low / 60% high): $34,900–$80,520. **TOTAL full pilot (incl. F&A): $104,700–$214,720.** Comparator arm alone (incl. F&A): $99,300–$203,200. Incremental per advancement peptide (incl. F&A): $2,700–$5,760.

**Timeline.** Weeks 1–3 peptide synthesis & QC (advancement leads only after mask clearance); Weeks 2–4 IRB, screening & assay lock; Weeks 5–8 primary BAT collection (12 collection days, 3 donors/day, 3 days/week); Weeks 9–10 repeat draws & omission; Weeks 11–12 audit, unblinding & report.

**Scope limits** (verbatim from the costing plan): a negative BAT cannot establish clinical immune tolerance, regulatory T-cell (Treg) induction, delayed-type hypersensitivity safety, tissue mast-cell safety, clinical protection on food challenge, or a safe human starting dose; nor can a negative BAT reverse an IgE-map exclusion for A1, B1, or B3.

**Rate bases confirmed.** HistoGenetics $250/sample — SEC filing EX-10.24, BriaCell/HistoGenetics HLA Typing Service Agreement, June 2019: "The cost of HLA-A, -B, -C, -DRB1, -DRB345, -DQA1, -DQB1, -DPA1 and DPB1 8x high resolution typing by NGS is $250/sample". Fred Hutch flow-core academic rates: Benchtop $115.95/h, Sorter $128.66/h, Technical Support $94.67/h, Professional Support $157.97/h. OHSU 2026–27 external rate sheet: A5 Symphony academic $195.70/h, Cytek $158.32/h, Flow Core Assistant $152.60/h.

## Cluster cross-check — 2 December 2026

The mask correction left four Gal d 2 clusters with passing strong-binding windows (289–303, 302–316, 270–284, 214–228). Each cluster's best-scoring pass+strong window (from `combined_all_rev2.csv`) was cross-checked on NetMHCIIpan 4.3 (DTU web service, job `6B106E18000BE03C79939E5F`), scored on the same 10 alleles as the screen (7 DR + DQ2.5/DQ8/DQ6.2). The 289–303 cluster was not re-checked — it contains B2, already killed in the first cross-check run (job `6B105D05000BBEC3C677ED5E`).

| Cluster | Representative 15-mer | MixMHC2pred best | NetMHCIIpan verdict |
|---|---|---|---|
| 214–228 (C1) | `IGLFRVASMASEKMK` | 1.57 (DQ8), IgE gap 13 | **Demoted** (boundary case): sole strong call contradicted (DQ8 1.57 → 14.02). NetMHCIIpan finds DQ2.5 at 1.46 (NB = 1), the same allele MixMHC2pred ranked second-best (3.47). What survives is a marginal DQ2.5-only signal, strong on one predictor and weak on the other. Not promotable; its 13-residue IgE clearance is now moot. |
| 270–284 (C2) | `SNVMEERKIKVYLPR` | 1.23 (DRB1\*13:01), IgE gap 9 | **Killed**: single strong call contradicted (DRB1\*13:01 1.23 → 9.86); no allele ≤5.0 on any of the 10 alleles — the same pattern as B2. |
| 302–316 (C3) | `ITDVFSSSANLSGIS` | 1.15 (DRB1\*04:01), IgE gap 9 | **Confirmed**: single strong call confirms at strong-binder level (DRB1\*04:01 1.15 → 0.83). 1/1 confirmed at ≤2.0 and at SB. No added breadth (NB = 1; DRB1\*07:01 sits just above the weak cut at 5.98). Single-allele DRB1\*04:01 binder, IgE gap 9. |

Agreement: this run 1/3 MixMHC2pred strong calls confirmed at NetMHCIIpan ≤2.0 (1/3 at SB). Combined across both cross-check runs: 7/14 confirmed at ≤2.0 (6/14 at SB).

**Bottom line:** the effective Gal d 2 shortlist after both runs is one window — C3 (302–316), a single-allele DRB1\*04:01 binder, which is NOT a Tier A/B candidate by the screen's own rules (Tier B required ≥2 strong alleles). The effective shortlist remains zero by the screen's own rules. The clinical prediction can stand; the egg candidate set is now effectively a single narrow DRB1\*04:01 binder plus the Gal d 4 / Bos d 6 replacement hunt.

**Loose end:** the 308–322 window in the same cluster (best 1.45, n_strong 2, IgE gap 3) was not submitted and remains untested.

**Raw screen data now attached in this artifacts directory:** `combined_all_rev2.csv` and `combined_rev2.json` (the pass/fail record after the mask correction); `netmhciipan_parsed.csv` and `netmhciipan_clusters_parsed.csv` (per-peptide %Rank_EL tables for both cross-check runs); `netmhciipan_out.xls` and `netmhciipan_clusters_out.xls` (raw NetMHCIIpan outputs); `netmhciipan-crosscheck.md` (cross-check writeup, both runs, with side-by-side tables); `run-log.md` (screen method log); `HLTH20149_BAT_Lab_Costing_Plan.pdf` (2 pages, the itemized BAT costing plan).

## Mask-rule decision and replacement-candidate status — 2 December 2026

**Decision: HOLD the zero-overlap + 3-residue rule for advancement.** The protocol has no milk component and no egg component under the current rule, and the rule stays. The reasoning: Tanabe et al. 2002 demonstrated human IgE recognition of a 4-residue core (`EYAV`) and a 5-residue core (`LILNR`) by inhibition ELISA — there is no universal safe overlap-length cutoff, so a shorter overlap is not automatically safe. A negative BAT in 30 donors bounds detectable donor activation at ~9.5% (exact one-sided 95% upper bound 1 − 0.05^(1/30)); at 60 donors ~4.9%; 299 zero-positive donors are needed to get below 1% — and BAT does not test every pathway (e.g. delayed-type reactions). A1/B1/B3 stay as ex vivo comparators only, not formulation candidates. The rule is revisited only with a prespecified expanded dataset + direct IgE testing + final-mixture results + independent safety review. If a future amendment allows IgE-binding but BAT-negative peptides, that changes the prediction's claim from "does not bind IgE" to "does not measurably activate basophils under specified conditions" and must be recorded as a protocol amendment, not a silent edit.

**Tanabe coordinate corrections (verified 2 December 2026 by direct fetch from UniProt P02769; mature BSA = precursor 25–607, 583 aa).** Earlier drafts used Tanabe's paper labels, which are one residue off against the current reference. The corrected coordinates below are the record; no old coordinates appear elsewhere in this artifact.

| Peptide / locus | Paper label | Corrected mature P02769 |
|---|---|---|
| `LSLILNRLC` | 451–459 | **452–460** (precursor 476–484) |
| `HPEYAVSVLL`; `EYAV` core | 336–345; core 338–341 | **337–346**; core **339–342** |
| `PHACYTSVFDKLKHLVDEP` locus | 364–382 | **365–383**; canonical sequence `PHACYSTVFDKLKHLVDEP` — the experimental peptide had `TS` where canonical P02769 has `ST`. Keep the locus flagged; do NOT silently substitute the sequence. |
| `PVESKVT` locus | 466–472 | **467–473**; canonical `PVSEKVT` (paper `PVESKVT` differs) |
| `VMENFVAF` | 545–552 | **546–553** |
| Beretta et al. 2001 (PMID 11752875), broad 524–598 / critical 524–542 | — | **Unresolved**: the reported endpoint 598 cannot be mature P02769. Do NOT import a provisional precursor-to-mature conversion without checking the fragment table. |

**Bos d 6 dossier — none of the three Tanabe T-cell peptides clears the mask.**

| Experimental peptide | Mature P02769 | Verdict |
|---|---|---|
| `DDSPDLPKLKPDPNTLC` | 107–123, exact | **FAIL**: the same peptide was recognized by IgE. |
| `PHACYTSVFDKLKHLVDEP` locus | 365–383 | **NO CLEARANCE**: the experimental peptide had IgE recognition; the canonical sequence needs separate testing, not a pass by mismatch. |
| `LSLILNRLC` | 452–460, exact | **FAIL**: the whole interval was IgE-reactive and contains the `LILNR` core at 454–458. |

**Milk-donor verification gate** (a research advancement gate, not a clinical safety threshold): expand to **30 independent, evaluable milk-allergic adults** before a Bos d 6 advancement decision; use the pilot's 22 milk-allergic adults for discovery. Feasibility floor: at least **6 independent native-BSA/candidate responders spanning at least 2 experimentally supported HLA restrictions**. A BSA-reactive enrichment set, if used, must be reported separately and never used to estimate prevalence. First priority for paired IgE + CD4 mapping (not advancement): the mature region around **192–291**, a long contiguous local mapping gap away from the confirmed short cores — but broad N-terminal fragment reactivity means the gap cannot be called negative. **Beef-to-milk transfer:** no defensible adult estimate exists; do not cite a pediatric or beef-extract figure as an adult BSA sensitization rate.

**Gal d 4 provisional mask — PROVISIONAL throughout.** Wang et al. 2023 (PMID 37053565) report seven IgE-binding intervals, three dominant, but the article body was paywalled — only the abstract and the free Supplementary Table S1 were accessible, and S1 enumerates the 39-peptide test library, not the positive calls. **Five of the seven intervals are UNVERIFIED**, including the identity of the third dominant interval. The two disclosed intervals are **31–34** (`AAKF`, dominant) and **88–91** (`ITAS`, dominant). Additional provisional intervals from Jiménez-Saiz et al. 2013 (PMID 24123796) digest evidence — simulated gastric/duodenal digestion, mass spectrometry, IgE binding: **11–27, 57–83, 108–122** — secondary-source coordinates; NOT proof that the isolated linear peptide binds or activates by itself. The broad 24–129 chymotryptic fragment is context only, not a mask row. Mature Gal d 4 sequence (verified byte-identical to UniProt P00698 mature 19–147, 129 aa):

```
KVFGRCELAAAMKRHGLDNYRGYSLGNWVCAAKFESNFNTQATNRNTDGSTDYGILQINSRWWCNDGRTPGSRNLCNIPCSALLSSDITASVNCAKKIVSDGNGMNAWVAWRNRCKGTDVQAWIRGCRL
```

Window counts before HLA scoring, recomputed from the five intervals with ±3-residue buffer: **10 nine-mers, 5 twelve-mers, 2 fifteen-mers (38–52 and 39–53)**. These are counts, not clearance calls — the missing Wang intervals could eliminate either 15-mer. Machine-readable files, verified Dec 2, 2026 against the UniProt-verified mature Gal d 4 sequence (P00698 mature 19–147, 129 aa) and now attached as artifacts: `Gal_d_4_Wang_Table_S1_library.csv` — all 39 peptides tile the mature sequence exactly (starts 1, 4, …, 115; each start+14; source DOI 10.1021/acs.jafc.3c00386), zero mismatches; `Gal_d_4_provisional_exclusion_intervals.csv` — all 5 intervals (11–27, 31–34, 57–83, 88–91, 108–122) match the mature sequence exactly, and the window counts recomputed from them with ±3-residue buffer are 10 nine-mers, 5 twelve-mers, 2 fifteen-mers (38–52 and 39–53); `Gal_d_4_mask_status.json` — confirms `mask_complete: false` and `release_allowed: false`, with 5 missing Wang intervals (1 dominant), 3 intervening unmasked residues required, and the broad 24–129 context (DOI 10.1002/mnfr.201300442, an immunoreactive digest fragment, not a local linear map). One data quirk is recorded as-is: the status file contains a mixed-language key `allowed用途` with value `exclusion_only_exploratory` — it was not renamed. The mature FASTA file is now attached as `Gal_d_4_P00698_mature.fasta` (revision 21); the sequence printed above (verified byte-identical to UniProt) stands as the reference.

**Cooked-egg endpoint.** Keep the prespecified cooked-egg challenge as a **food-level** endpoint for that preparation. "Cooked" does not guarantee absence of immunoreactive lysozyme — Mine & Zhang (PMID 11958641) found strong IgE binding to partially denatured lysozyme. If Gal d 4 advances, verify measurable Gal d 4 and its immunoreactivity in representative preparations and pair the clinical endpoint with native Gal d 4–specific assays. Changing the challenge preparation or primary endpoint would be a PR protocol amendment.

**PVX108 one-donor note.** Preclinical BAT n=185: 184 samples showed no activation; a single donor showed low-level activation at the highest concentration tested, 100 nmol/mL (Healio's January 2024 report of Voskamp et al. 2024, PMID 38112286). The exact percentages for that donor were NOT independently confirmed from accessible sources and are NOT included here. This does not change the PVX108 precedent; it is recorded so the protocol's "negligible activation" summary carries the one-donor exception.

**Altered peptide ligands (APLs) — a separate experimental arm, NOT a way to pass the native-coordinate mask.** Substitution does not change coordinate overlap: a peptide spanning a masked position still spans it after a side-chain change. **Table E2 recovered (revision 12):** the Archila et al. 2017 supplement is now attached with all 23 epitopes transcribed and sequence-verified (20-mers, restricting alleles, responder counts) — but the table has NO binding-register column, so registers must still be predicted, not read off; the row-level IgE mask was not supplied, so residue overlaps for the 23 epitopes remain unverified. APL design order: (1) recover Table E2 + locked unbuffered IgE intervals, exact-match native peptides to versioned mature accessions, record true IgE overlap and buffer-only intersection separately; (2) establish the restricting allele and binding register before nominating substitutions, measure variant-vs-native HLA binding, confirm the SAME native-reactive CD4 cells recognize the variant; (3) prioritize a single substitution only where human IgE contact evidence supports it; rank by verified IgE reduction, retained HLA binding and native cross-recognition, and absence of activation — not by a geometric margin the mutation cannot change. An APL is a distinct investigational peptide; a variant that fails to engage native-reactive T cells is an APL design failure, not a falsification of native-peptide tolerance.

**Advancement shortlist remains ZERO on both sides (milk and egg).**

## Complete-mask / BSA-panel / Archila answer — 2 December 2026 (revision 10)

**HOLD remains in force.** Nothing below advances a peptide to formulation; A1/B1/B3 remain ex vivo comparators only. Six new artifacts are attached (filenames exact): `Gal_d_4_provisional_windows.csv`, `Gal_d_4_IEDB_alleles.txt`, `Gal_d_4_IEDB_rank_tracking.csv`, `Bos_d_6_P02769_paired_mapping_36_tiles.csv`, `input_gald4_2mers.txt`, `raw_mixmhc2pred_gald4_2mers.txt`.

**Wang 2023 — still 2 of 7 verified.** Re-verified live against the PubMed abstract (PMID 37053565): seven IgE-binding epitopes, three dominant, with AA31–34 and AA88–91 the shared dominant sIgG/sIgE epitopes at pooled and individual levels; authors Qian Wang, Dingjin Ju, Jinyan Gao, Ping Tong, Hongbing Chen (Nanchang University). No additions or corrections to the five-row provisional mask: the third dominant interval and four non-dominant intervals remain unidentified. Retrieval attempts (ACS article/PDF routes, free supplement, EBSCOhost exact-title/DOI searches, IEDB reference and query routes) returned only the abstract and the 39-peptide library — a retrieval failure, not proof the study was never curated. The Jiménez-Saiz digest intervals are independent evidence and cannot fill the Wang table.

**Author-request email — DRAFT ONLY, nothing sent.** The draft text is recorded here for the record; its routing claim (a corresponding-author address printed in the ACS supplement) is UNVERIFIED — the ACS supplement PDF returned 403 via curl and the PubMed page as crawled names no corresponding author or email address. Do not send without verifying the recipient first.

> Subject: Request for Gal d 4 IgE epitope table — DOI 10.1021/acs.jafc.3c00386
>
> Hello,
>
> I'm checking a research-use exclusion mask for hen egg-white lysozyme against your 2023 study. The abstract identifies residues 31–34 and 88–91, and Table S1 gives the 39 test peptides. Could you share the results table or a de-identified export for all seven IgE-binding intervals, including which three were dominant?
>
> For each interval, could you include the mature-protein coordinates and sequence, the number of individual sera tested and positive, the pool sizes, and the criteria for an individual positive call and for dominance? If the short intervals were inferred from overlapping 15-mers rather than confirmed with isolated shorter peptides, that distinction would also help us record the evidence accurately.
>
> No personal or identifying donor data are needed. Thank you.

**Gal d 4 windows — verified; both 15-mers are non-binders.** `Gal_d_4_provisional_windows.csv` (17 rows: 10 nine-mers, 5 twelve-mers, 2 fifteen-mers) — all sequences match the mature Gal d 4 sequence exactly and all rows carry `release_allowed: false`. A local MixMHC2pred 2.1-beta1 run (install previously verified byte-identical; input and raw output attached) scored the two surviving 15-mers on the same 10-allele panel: **38–52 `FNTQATNRNTDGSTD`, best %Rank 18.6 (DRB1\*11:01); 39–53 `NTQATNRNTDGSTDY`, best %Rank 27.1 (DRB1\*13:01). All 20 ranks are above 18**, far above the ≤2.0 strong / ≤5.0 weak thresholds. This is the first HLA result on the two Gal d 4 survivors: the egg side now stays at zero by binding as well as by mask.

| Allele | 38–52 %Rank | 39–53 %Rank |
|---|---:|---:|
| DRB1\*01:01 | 54.6 | 77.1 |
| DRB1\*03:01 | 36.8 | 63.5 |
| DRB1\*04:01 | 21.2 | 33.2 |
| DRB1\*07:01 | 63.4 | 43.0 |
| DRB1\*11:01 | 18.6 | 47.2 |
| DRB1\*13:01 | 25.4 | 27.1 |
| DRB1\*15:01 | 34.8 | 33.6 |
| DQ2.5 (DQA1\*05:01–DQB1\*02:01) | 66.7 | 34.7 |
| DQ8 (DQA1\*03:01–DQB1\*03:02) | 64.6 | 42.8 |
| DQ6.2 (DQA1\*01:02–DQB1\*06:02) | 24.9 | 59.8 |

Second-predictor cross-check — COMPLETED in revision 11 below (NetMHCIIpan 4.3k EL, DTU web service, job 6B1073A2000BE90D3E403CD4). The IEDB inputs (`Gal_d_4_IEDB_alleles.txt`, `Gal_d_4_IEDB_rank_tracking.csv` — all 20 ranks `unknown`, `not_run`) remain attached as the record of the planned run; the completed run used the DTU web service directly, not the IEDB API, and is version 4.3k — do not label it a 4.1 result.

**Bos d 6 paired-mapping panel — verified.** `Bos_d_6_P02769_paired_mapping_36_tiles.csv` (36 rows): all sequences match mature BSA (P02769, precursor 25–607, 583 aa) exactly; stride 3 within all four blocks (30 tiles over 192–291, 2 over 107–123, 3 over 365–383, 1 centered on 452–460); every 9-mer wholly inside each of the four targets is contained in at least one tile. Tanabe loci re-confirmed (452–460 `LSLILNRLC`; 337–346 `HPEYAVSVLL`; 365–383 canonical `PHACYSTVFDKLKHLVDEP` with ST, not Tanabe's historical TS; 467–473 `PVSEKVT`; 546–553 `VMENFVAF`). The 365–383 block uses the current canonical ST sequence. The six Tanabe-locus tiles are mapping comparators, not presumed positive controls or eligible advancement peptides.

**BSA assay design, donors and decision rule — PROPOSED research rules, not published cutoffs.** Duplicate peptide IgE ELISA on all 36 tiles with BSA-free blocking reagents and per-donor controls (capture-only blank, irrelevant peptide, native BSA, human serum albumin, whole milk, no-serum blank), plus plate-level reference sera; preliminary positive if both wells exceed the prequalified analytical cutoff and the donor's matched negative control, confirmed on a separate run by reproducible binding and specific inhibition with soluble homologous peptide versus irrelevant peptide. Duplicate CD154 activation-induced-marker flow screen in viable memory CD4 cells for all 36 tiles; proposed hit flag: at least twofold matched-vehicle response and a net increase of at least 0.02 percentage points above the qualified quantitation floor, with concordant duplicates; on hits, HLA typing plus allele-specific tetramers or a restriction assay, and demonstration that the same peptide-responsive cells recognize intact BSA presented by processing-competent antigen-presenting cells. Fresh-blood CD63/CD203c BAT: six control conditions in the initial screen (vehicle, anti-IgE, fMLP, native BSA, whole milk, irrelevant peptide); proposed CD63 alert: >15% positive cells, or a rise of at least five percentage points and at least twofold over vehicle on a qualified run; confirm an alert on a fresh draw with a separately prepared lot. Main cohort: 30 independent adults aged 18 or older with persistent IgE-mediated cow's-milk allergy and a documented positive supervised milk challenge, not selected on Bos d 6 sIgE; enrichment of up to 10 additional challenge-documented adults selected for Bos d 6 sIgE and/or prior functional BSA reactivity, reported separately and never folded into prevalence estimates. Put a BSA peptide on the ex vivo advancement shortlist only when the sequence-normalized literature-plus-new-data mask is locked for the candidate and its flanks; the peptide has zero IgE overlap and at least three intervening unmasked residues; there is no confirmed peptide-specific IgE binding or candidate/mixture BAT activation; and at least six independent main-cohort donors show confirmed peptide/native-BSA CD4 recognition across at least two experimentally supported HLA restrictions. Close this BSA route for the current PR if the valid study completes and no eligible tile meets both native-target recognition and IgE/BAT criteria; unresolved literature coordinates, inadequate BSA-reactive recruitment, or failed assay QC are holds, not biological negatives.

**BSA quote scope — arithmetic verified.** A new work package, separate from the existing 72-well egg/milk comparator pilot. Stage 1 IgE ELISA: 84 wells/donor (36×2 + 6×2), 3,024 donor wells for 36 donors, plus plate-level QC. Stage 1 CD4 screen: same arithmetic, 3,024 wells, plus PBMC processing, viability, flow acquisition, gating, and high-resolution HLA typing. Stage 1 BAT phenotyping: 12 wells/donor (6 controls ×2), 432 total. Base total: 180 wells/donor, 6,480 donor wells before plate-level QC and reruns. Stage 2 BAT option: up to two individual hits plus one actual mixture × six concentrations × two replicates, plus six controls × two = 48 wells/donor, ceiling 1,728 for 36 donors. Optional enrichment (up to 10 donors): up to 1,800 Stage 1 wells + 480 Stage 2 BAT wells. Deliverables: plate map, raw ELISA values, FCS files, gates, HLA calls, peptide/lot QC, continuous assay readouts, donor-level evaluability/repeat flags; itemized direct costs, F&A rate/base/exclusions, and recruitment and assay timelines separately; blood volume and whether the 180-well scope needs more than one visit.

**Archila 2017 — main-text tabulation verified; Table E2 RECOVERED (revision 12).** Verified live against the PMC HTML (PMC5591766): 23 tetramer-mapped regions — 5 αS1-casein (including 4 previously identified), 3 αS2-casein, 8 β-casein, 4 κ-casein, 3 β-lactoglobulin — with detectable responses in 13/23, 7/23, 11/23, 4/23 and 6/23 milk-allergic participants respectively (not additive across proteins). The one explicitly named pair is **Bos d 9 145–164 / DRB1\*10:01** (Fig. 1C); the published label does not print the exact loaded sequence or establish its binding register. Fig. 2's DRB1\*01:01 labels describe example subjects, not demonstrated per-peptide restrictions. Table E2 was recovered on 2026-12-02 by live-browser download after five curl/API routes failed — see the revision-12 section below for the full dataset, the verification, and the three coordinate-label flags. Elsayed et al.'s seven αS1-casein reactive regions (1–18, 16–35, 67–85, 91–110, 136–155, 152–169, 166–183) are recorded as Sol-reported and NOT independently verified; Table E2's ± footnote now identifies the four Elsayed-identified αS1-casein epitopes as rows 4, 5, 6 and 8 (row 7 has no ± mark).

**CORRECTION — the mature Gal d 4 FASTA is still outstanding.** Sol's answer stated "The mature FASTA is attached." That is wrong: no FASTA file arrived (checked `~/workspace/user/files/` — no `*fasta*` or `*P00698*` file exists). Do not repeat that claim. The printed mature sequence above (verified byte-identical to UniProt P00698 mature 19–147, 129 aa) remains the reference.

**Advancement shortlist remains ZERO on both sides (milk and egg).**

## NetMHCIIpan second-predictor cross-check — 2 December 2026 (revision 11)

**HOLD remains in force.** Nothing below advances a peptide to formulation; A1/B1/B3 remain ex vivo comparators only. Three new artifacts are attached (filenames exact): `netmhciipan_gald4_2mers_raw_job_6B1073A2000BE90D3E403CD4.html`, `netmhciipan_gald4_2mers_out.xls`, `netmhciipan_gald4_2mers_parsed.csv`.

**Both Gal d 4 15-mers are confirmed non-binders by TWO independent predictors.** NetMHCIIpan version **4.3k**, EL prediction mode, DTU Health Tech web service, job 6B1073A2000BE90D3E403CD4, submitted 2026-12-02 19:38:10 UTC — same POST procedure as the earlier cross-checks (302 Location captured, not followed with `-L`; DQ alleles with the `HLA-` prefix). Results page: https://services.healthtech.dtu.dk/cgi-bin/webface2.cgi?jobid=6B1073A2000BE90D3E403CD4&wait=20

| Allele | 38–52 %Rank_EL | 39–53 %Rank_EL |
|---|---:|---:|
| DRB1\*01:01 | 89.761 | 93.477 |
| DRB1\*03:01 | 75.945 | 78.918 |
| DRB1\*04:01 | 48.716 | 62.838 |
| DRB1\*07:01 | 92.527 | 87.959 |
| DRB1\*11:01 | 74.411 | 85.032 |
| DRB1\*13:01 | 77.473 | 80.824 |
| DRB1\*15:01 | 88.859 | 85.047 |
| DQ2.5 (DQA1\*05:01–DQB1\*02:01) | 89.168 | 83.398 |
| DQ8 (DQA1\*03:01–DQB1\*03:02) | 57.623 | 42.767 |
| DQ6.2 (DQA1\*01:02–DQB1\*06:02) | 41.179 | 71.562 |
| **Best** | **41.179 (DQ6.2)** | **42.767 (DQ8)** |
| **Alleles ≤ 5.0** | **0** | **0** |

MixMHC2pred 2.1-beta1 said best 18.6 / 27.1; NetMHCIIpan 4.3k is even more negative (best 41.2 / 42.8). No allele ≤ 5.0 on either predictor for either peptide. The five unverified Wang intervals can only shrink the unmasked set further, not rescue these two.

**Version note — read this before citing the run.** This is NetMHCIIpan **4.3k**, NOT 4.1 as the research prompt planned. It is recorded honestly as 4.3k EL and must not be labeled a 4.1 result. NetMHCIIpan's own thresholds are strong binder %Rank ≤ 1.0 and weak binder ≤ 5.0; the PR's ≤ 2.0 flag is the MixMHC2pred convention. The best ranks here (41.2 and 42.8) clear neither threshold by a wide margin, so the verdict does not depend on which convention is used. Do not mix EL ranks with BA ranks.

**Advancement shortlist remains ZERO on both sides (milk and egg).**

## Archila Table E2 recovered and verified — 2 December 2026 (revision 12)

**HOLD remains in force.** Nothing below advances a peptide to formulation; A1/B1/B3 remain ex vivo comparators only. Two new artifacts are attached (filenames exact): `Archila_2017_Table_E2_supplement_NIHMS862477.pdf` (the 12-page supplement, 251,872 bytes, DOI 10.1016/j.jaci.2017.02.028) and `Archila_2017_Table_E2_transcribed.csv` (31 rows: one per restricting-allele cell of the 23 epitopes).

**Retrieval route.** Table E2 resisted five curl/API routes (PMC direct supplement URL 404; PMC /bin/ lowercase URL 404; PMC /bin/ uppercase URL via curl returns HTTP 200 but only a 1.8 KB HTML interstitial, not the PDF; Europe PMC supplementaryFiles API returns "Article with id PMC5591766 is not open access one"; Europe PMC fullTextXML returns 500). A live-browser download from the PMC article page succeeded on 2026-12-02: the supplement link opened the 12-page PDF at https://pmc.ncbi.nlm.nih.gov/articles/instance/5591766/bin/NIHMS862477-supplement-supplement_1.pdf and downloaded as a 246 KB file (251,872 bytes on disk).

**The dataset.** Table E2 (supplement pp. 5–6), "Bos d 5, Bos d 9, Bos d 10, Bos d 11 and Bos d 12 CD4+ T-cell epitopes": 23 epitopes — Bos d 5: 3, Bos d 9: 5, Bos d 10: 3, Bos d 11: 8, Bos d 12: 4. **All 23 peptides are 20-mers. There is NO binding-register column** — registers must be predicted, not read off. Allele columns are headed "HLA DRB1 Restriction" (DRB1*01:01, 03:01, 04:01, 07:01, 09:01, 10:01, 11:01, 15:01, DRB4, DRB5, DQ6). Each cell gives responders/subjects tested, split by baked-milk tolerance († = tolerant, ‡ = intolerant). Footnotes: * = previously identified as HLA-II-restricted in IEDB (IEDB IDs listed per epitope); ± = previously identified by Elsayed et al. (Mol Immunol 2004) — four of the five αS1-casein epitopes (rows 4, 5, 6, 8; row 7 has no ± mark).

**Sequence verification.** All 23 sequences were verified by exact string match against the correct UniProt mature proteins (Bos d 5 P02754 mature 162 aa; Bos d 9 P02662 mature 199 aa; Bos d 10 P02663 mature 207 aa; Bos d 11 P02666 mature 209 aa; Bos d 12 P02668 mature 169 aa). Allele cells were transcribed from the PDF (visually checked at enlarged zoom) and spot-checked against the PDF text layer for rows 2, 7, 8 and 17 — all four matched.

**Coordinate verdict — 17 of 23 rows match UniProt mature numbering exactly; THREE coordinate-label discrepancies, all label issues, not sequence problems.** The CSV records table coordinates and verified mature coordinates side by side for every row. (1) Row 8, Bos d 9 `SGAWYYVPLGTQYTDAPSFS`: table 169–188, verified mature **161–180** (off by 8; the peptide occurs exactly once in mature Bos d 9, and mature 169–188 is a different sequence, `LGTQYTDAPSFSDIPNPIGS`; rows 7 and 8 overlap by 4 residues, 161–164 `SGAW`). (2) Row 19, Bos d 11 `FLLYQEPVLGPVRGPFPIIV`: table 193–212, verified mature **190–209** (off by 3; the C-terminal 20-mer — mature β-casein is 209 aa, so the table label runs past the end of the chain). (3) Row 23, Bos d 12 `PEVIESPPEINTVQVTSTAV`: table 153–172, verified mature **150–169** (off by 3; off by 2 under the precursor-minus-20 convention below). The κ-casein (Bos d 12) rows otherwise fit a precursor-minus-20 convention (signal counted as 20, not UniProt's 21): rows 21 and 22 are off by 1 from mature for that reason, and row 20 (`AQEQNQEQPIRCEKDERFFS`, table 1–20) spans the signal/mature boundary (precursor 21–40) and has no mature coordinates.

**Fig. E1** (supplement p. 10, legend p. 9): tetramer-guided epitope mapping (TGEM) of DRB1*10:01-restricted Bos d 11 (β-casein)-specific CD4+ T cells — only Pool #1 of five peptide pools shows a tetramer-positive CD4+ population, and within that pool only Peptide 4 does; the legend identifies p4 (Bos d 11) as a DRB1*10:01-restricted Bos d 11 T-cell epitope. (Fig. E2 on p. 11 is the CD154 frequency plots, not E1.) Row 7 confirms the main-text Fig. 1C pair: Bos d 9 145–164 `FYPELFRQFYQLDAYPSGAW` restricted by DRB1*01:01 (2/2 tolerant, 2/2 intolerant), DRB1*10:01 (1/2, 3/4) and DRB1*11:01 (0/0, 1/1).

**What this unblocks.** The APL design is no longer blocked on Table E2: exact sequences, restricting alleles and responder counts are now on file. What remains open: binding registers must be predicted (the table gives 20-mers, no cores), and the row-level IgE mask was not supplied, so residue overlaps for the 23 epitopes remain unverified. APL design order stands: establish the restricting allele and binding register before nominating substitutions; a variant that fails to engage native-reactive T cells is an APL design failure, not a falsification of native-peptide tolerance.

**Advancement shortlist remains ZERO on both sides (milk and egg).**

## Corrected APL audit of the 23 Archila epitopes — 2 December 2026 (revision 13)

**HOLD remains in force.** Nothing below advances a peptide to formulation; the APL arm is a separate experimental hypothesis, not a way to pass the native-coordinate mask. Six new artifacts are attached (filenames exact): `A_core_tracking.csv` (31 restriction pairs with original responder counts), `B_ige_overlap.csv` (23 calculated IgE-overlap records), `B_interval_sources.csv` (41-row source-level interval provenance), `C_D_candidate_disposition.csv` (23 candidate rows), `README.md` (interpretation, references and falsification criteria) and `status.json` (machine-readable audit status). The audit was run against the supplied Table E2 transcription with the corrected coordinate verdict (17/23 exact, flags on rows 8, 19, 23); the research partner's public retrieval of the PR still showed revision 11, so it treated the supplied transcription as the locked revision-12 input and claimed no independent verification of the newly uploaded supplement.

**Task A — HLA binding registers: incomplete; no predictor run completed.** The 31 epitope–restriction pairs break down as DRB1*01:01: 2, DRB1*03:01: 1, DRB1*04:01: **6**, DRB1*07:01: 4, DRB1*09:01: 5, DRB1*10:01: 5, DRB1*11:01: 2, DRB1*15:01: 1, DRB4: 2, DRB5: 2, DQ6: 1. **Correction to the partner's pasted text table, which said DRB1*04:01 = 5: the CSV proves 6** (epitopes 3, 14, 15, 16, 20, 23); 6 is the count recorded here. No predictor was available as an installed executable and no prediction job completed, so every `predicted_core` and `percent_rank` in the CSV is "unknown" — **no binding cores or percentile ranks are reported as computed**. 26 labels are allele-specific; 5 are unresolved (DRB4, DRB5, DQ6 — insufficiently specific without the corresponding tetramer reagent metadata). Methodological note, recorded as stated: NetMHCIIpan 4.3k normally reports the optimal binding core, its reliability and a peptide-level percentile rank — that is not equivalent to an independent rank for every possible register, so the twofold ambiguity criterion requires genuinely register-specific scoring or experimental confirmation.

**Task B — IgE overlap: all 23 epitopes intersect at least one documented human IgE-binding interval.** Raw inclusive intersections, **no three-residue safety buffer applied**; overlap counts measure geometry, not IgE affinity or anaphylaxis probability. Residues overlapped (of 20) by epitope: 20, 20, 20, 20, 14, 16, 16, 20, 20, 18, 14, 20, 20, 20, 8, 6, 8, 18, 19, 12, 20, 20, 17. Caveat, recorded as stated: for Bos d 10, Bos d 11 and Bos d 12 the calculations use the locked intervals from this PR (15 rows, scope "locked PR union"); for Bos d 5 and Bos d 9 they use a partial literature overlay (8 rows, scope "partial literature overlay; original exact mask not retrieved") — the complete original interval manifests for Bos d 5 and Bos d 9 were not recovered, and source-variant alignment was not independently completed. The counts are therefore lower bounds conditional on the input alignment. The κ-casein 81–94 tract remains part of the locked mask although it does not directly intersect the four κ-casein epitopes in Table E2. Every row in the CSV has `release_allowed` false.

**Task C — single-substitution APLs: zero qualified candidates.** All 23 rows in the disposition CSV carry status "HOLD; no qualifying exact-20mer substitution-level evidence, HLA rerun, cross-recognition or BAT result adjudicated", substitutions "unknown", `release_allowed` false. The key caution is Sol-reported (Cocco 2003, PMID 12897753): single substitutions eliminated pooled-serum IgE binding for two of eight examined peptides, but for four of the eight, substitutions identified using pooled sera failed to significantly reduce binding in at least one individual patient — so neither pooled-serum binding reduction nor retained predicted HLA affinity is sufficient for advancement. Cocco 2007 (PMID 17517096) and Han 2008 (PMID 18186809) are cited by the partner as reinforcing patient heterogeneity. Tanabe-style BSA analogue evidence is precedent for separating IgE binding and T-cell activity, not casein substitution evidence. No exact substituted Archila 20-mer has been qualified; its modified HLA rank, native cross-recognition and BAT status remain unknown or untested.

**Task D — falsification and advancement criteria (as defined by the audit).** A candidate fails advancement if it shows reproducible effector-cell activation, fails to achieve reproducible IgE reduction, loses relevant HLA presentation or native cross-recognition, or produces an adverse functional T-cell phenotype. The defined single-substitution arm closes only if all evidence-eligible candidates fail the prespecified composite criteria. Missing or inconclusive evidence maintains HOLD; it does not falsify the APL hypothesis. Negative BAT results alone do not establish clinical safety.

**Advancement shortlist remains ZERO on both sides (milk and egg). Qualified APL candidates: 0.**

## NetMHCIIpan 4.3k EL binding cores for the 26 resolvable Archila pairs — 2 December 2026 (revision 14)

**HOLD remains in force.** Task A is now complete at the predictor level — all 26 resolvable pairs were run in a single NetMHCIIpan 4.3k EL batch (DTU job 6B1078AE000BEFDFC8650237; PEPTIDEMHC input; context encoding, binding-affinity output, filtering and non-DP inversion off; submitted via POST, job ID read from the 302 Location header, results fetched separately). Three new artifacts are attached (filenames exact): `HLTH-20149_NetMHCIIpan_4.3k_EL.csv` (31 rows: 26 results + 5 unsubmitted), `HLTH-20149_audit_notes.txt` (run notes, unresolvable pairs, twofold test, coordinates) and `HLTH-20149_DTU_raw_output.txt` (the raw DTU report, kept in case the job URL expires). All 26 CSV result rows match the raw output exactly — predicted core, %Rank_EL and mature core coordinates recomputed from the raw 0-based offset — and every core is a substring of its 20-mer.

**Result: 0 strong binders (%Rank_EL ≤ 1.0) and 5 weak binders (%Rank_EL ≤ 5.0).** The five weak binders: epitope 5 (Bos d 9, 105–124) / DRB1*03:01, core IVPNSAEER, 111–119, 1.48; epitope 7 (Bos d 9, 145–164) / DRB1*01:01, core FYQLDAYPS, 153–161, 2.01; epitope 7 / DRB1*10:01, same core, 1.09; epitope 8 (Bos d 9, 161–180) / DRB1*10:01, core YVPLGTQYT, 166–174, 3.05; epitope 17 (Bos d 11, 113–132) / DRB1*07:01, core FTESQSLTL, 119–127, 1.13. The other 21 pairs rank 5.78–93.18; the weakest ranks are epitope 19 (Bos d 11, 190–209) / DRB1*07:01 at 93.18 and epitope 15 (Bos d 11, 65–84) / DRB1*04:01 at 78.65. No submitted pair failed. **Five pairs were not submitted** (unresolved labels, no subtype guessed): epitope 2 DRB4, epitope 2 DRB5, epitope 8 DRB4, epitope 11 DQ6, epitope 21 DRB5.

**Twofold-ambiguity test: UNRESOLVED for all 26 pairs.** The service reports one ensemble-selected core and one %Rank_EL per peptide, not separately calibrated ranks per register. Core_Rel — the fraction of ensemble networks voting for the reported register — is below 1.000 in 18 of 26 rows; lowest are epitope 4 (Bos d 9, 17–36) / DRB1*09:01, core FFVAPFPEV, Core_Rel 0.340 (peptide rank 49.34%), and epitope 16 (Bos d 11, 89–108) / DRB1*04:01, core VKEAMAPKH, Core_Rel 0.490 (rank 46.86%). Core_Rel is not a rank and not a second-core identity; the other registers and their ranks remain unknown even for unanimous rows. Settling the twofold test needs validated register-resolved scoring on the same intact 20-mer; a separately submitted 9-mer cannot establish it. Coordinate note: for epitope 20 the leading A is the final signal-peptide residue; the 20-mer was submitted unchanged, and offset 9 in the raw report maps to mature 9–17, core IRCEKDERF, for both alleles; the CSV uses 1–19 for the mature portion of epitope 20.

**Interpretation, as stated in the audit notes:** EL rank estimates presentation likelihood, not measured affinity; a high percentile is not a refutation of the tetramer result. A weak or non-binding EL rank does not remove an epitope from the IgE-overlap HOLD — all 23 epitopes still intersect documented IgE intervals (revision 13), and no candidate advances. **Advancement shortlist remains ZERO on both sides. Qualified APL candidates: 0.**

## Register-resolved MHC-II scoring survey — 2 December 2026 (revision 15)

**HOLD remains in force.** No data files were received with this survey — the methods findings below are recorded from a research partner's survey (Dot-reported) except where marked Smaug-verified; there is nothing to attach.

**Verdict (Dot-reported):** a runnable per-register scorer exists, but no verified tool supplies calibrated, NetMHCIIpan-comparable percentiles for all 12 registers of an intact 20-mer. The twofold percentile test therefore stays unknown for all 26 pairs.

**Five-method table (Dot-reported):**
- MixMHC2pred 2.1 — pan-allelic for all eight alleles (web service and local executable); returns one presentation percentile and one selected core per peptide–allele pair. Its raw/PWM outputs are still per peptide–allele, not per offset, and its percentiles use its own reference — they cannot substitute for DTU's.
- NNAlign 2.0 / NNAlign_MA — NNAlign is a train-or-upload framework; NNAlign_MA is a training method, not a separate runner for per-register percentiles. The deployed pan-allelic implementation is NetMHCIIpan, which gives a single EL rank per pair.
- IEDB MHC-II — one row per peptide–allele prediction; consensus may show different methods' chosen cores, not 12 ranked registers; binding-affinity and consensus ranks are not EL ranks.
- TFold / seqnn — local research code; accepts 20-mers and both HLA chain sequences, so all eight alleles are addressable in principle; returns an array of predicted log-Kd values, one per register, using each core and its flanking lengths; supplies no register percentiles. Dot checked the code, not a live run.
- MultiRTA — register-level energy estimates feeding a whole-peptide affinity model; 7 of 8 alleles appear in its reported panel (DRB1*10:01 coverage not verified); no working server verified.

**TFold / seqnn — Smaug-verified:** Mikhaylov & Levine, "Accurate modeling of peptide-MHC structures with AlphaFold," Structure 2024, 32(2):228–241.e4, doi 10.1016/j.str.2023.11.011 (bioRxiv 2023.03.06.531396; code at github.com/v-mikhaylov/tfold-release). Its seqnn neural net predicts the pMHC dissociation constant Kd for each peptide register; only registers with Kd within a certain factor of the lowest Kd for a given pMHC are considered in modeling. For class II it outperformed NetMHCIIpan 3.2 and 4.0 in peptide register prediction in the paper. Constraint from the repo README: the pipeline was tested with AlphaFold 2.1.0 and will not work with newer versions of AlphaFold.

**What would settle it (Dot-reported):** to keep the original criterion, a scorer that forces each register on the same intact 20-mer and calibrates those scores against a held-out, allele- and length-matched reference, scoring the background registers the same way — a new calibration, not DTU %Rank_EL. If the real question is whether two registers bind comparably, preregister a separate affinity or occupancy endpoint. Competition on the native 20-mer alone gives aggregate binding; register-restricted competitors with binding measurements, plus register-specific tetramers or structural evidence, can distinguish binding modes from T-cell recognition. None of those measurements is itself an EL percentile.

**Advancement shortlist remains ZERO on both sides. Qualified APL candidates: 0.**

## TFold/seqnn per-register affinity results for the 26 Archila pairs — 2 December 2026 (revision 16)

**HOLD remains in force.** Dot ran the released TFold/seqnn model on all 26 resolvable Archila pairs (three files attached). Smaug verified the files' internal consistency as below; Smaug did NOT re-execute TFold (no TFold/AlphaFold environment here), so the reproduction bundle is recorded as supplied, with its pinned dependencies and scripts — not as independently re-run.

**Run (Dot-reported, provenance from the bundle):** TFold release commit aed5d58a43c8dbbb41693c4d932e58e5f43ec04b; official data archive MD5 b8697dd71e6bac2cda7d3855e54a36a8 matched; default released class-II seqnn ensemble (run 11, all 150 checkpoints); exact released HLA-DRA*01:01 and restricting DRB1 sequences; intact 20-mers, all 12 contiguous forward 9-mer registers scored; two scoring passes with different padding seeds returned identical values for all 312 entries. logKd is log10(Kd in nM); fold difference = 10^(second_logKd − best_logKd).

**Files (Smaug-verified counts):** `HLTH-20149_seqnn_summary.csv` — 26 rows, top two cores per pair. `HLTH-20149_seqnn_all_registers.csv` — 312 rows = 26 pairs × 12 registers; every pair has exactly 12 registers. `HLTH-20149_seqnn_reproduction.zip` — RUN_NOTES.txt, archila_input.json, run_seqnn.py, verify_csv.py, run_metadata.json, plus copies of both CSVs.

**The twofold question, resolved in affinity terms (Smaug-verified from the logKd values, 0 mismatches):** exactly four pairs have a runner-up register within 2× of the best predicted Kd — epitope 15 / DRB1*04:01, 1.09× (best Kd 36.1 µM); epitope 16 / DRB1*04:01, 1.12× (12.7 µM); epitope 19 / DRB1*07:01, 1.04× (11.8 µM); epitope 20 / DRB1*04:01, 1.83× (13.8 µM). All four best Kds are micromolar (weak): a close ratio is NOT evidence of strong binding, and a 2× affinity ratio is not a 2× percentile ratio. The EL percentile test remains unknown — these are model affinity estimates, not EL ranks, binding measurements, or probabilities of native register occupancy.

**Cross-checks (Smaug-verified):** summary vs full array — 0 core mismatches (the summary's best/second cores are ranks 1/2 in the full array for every pair). seqnn's best core matches NetMHCIIpan's reported core on all five weak binders from revision 14 (ep 5 / DRB1*03:01 IVPNSAEER; ep 7 / DRB1*01:01 and DRB1*10:01 FYQLDAYPS; ep 8 / DRB1*10:01 YVPLGTQYT; ep 17 / DRB1*07:01 FTESQSLTL). For ep 16 / DRB1*04:01, NetMHCIIpan's core VKEAMAPKH is seqnn's second register at 1.12× (seqnn best VMGVSKVKE).

**Epitope 20 coordinate note (Smaug-verified):** best core IRCEKDERF = mature 9–17, runner-up CEKDERFFS = mature 11–19, for BOTH alleles (DRB1*04:01 and DRB1*15:01). The leading signal-peptide alanine was included in the input and accounted for in the coordinates (submitted residue 1 = signal A, residue 2 = mature residue 1).

**Conclusion:** the register arm is now closed as far as available predictors go — the twofold question is answered in affinity terms (four close pairs, all weak), and no predictor can supply the EL-percentile version. Further settlement needs experimental evidence: register-restricted competitors with binding measurements, register-specific tetramers, or structural evidence.

**Advancement shortlist remains ZERO on both sides. Qualified APL candidates: 0.**

## Solo Stage-1 IgE route: PlasmaLab serum + PEPperPRINT, with a BSA pre-screen — 2 December 2026 (revision 17)

**HOLD remains in force.** No new data files were received with Hark's solo-IgE answer (text only) — nothing attached. Hark's findings are recorded as Hark-reported except where marked Smaug-verified below.

**Verdict (Hark-reported):** the solo Stage-1 IgE route is executable as an individual — buy IgE-characterized milk-allergic serum from PlasmaLab, run the 36 BSA tiles at PEPperPRINT. The CD4 (b) and BAT (c) pieces still need live cells and are not part of this route.

**PlasmaLab milk serum (Hark-reported, except where marked verified):** the milk panel exists; donors are characterized by ImmunoCAP FEIA — F2 cow milk, F76 α-lactalbumin, F77 β-lactoglobulin, F78 casein, F236 whey, F300 goat, F325 sheep, F334 lactoferrin, plus cheese and cow dander. NO e204 / BSA. Several donors list casein F78 and whole-milk F2 at ≥100 kU/L. Format: plasma or serum, 2 mL and 10 mL research samples (mostly sodium-citrate plasma), bulk available; each sample ships with the donor's ImmunoCAP data sheet, demographics, and diagnosis. Smaug-verified from PlasmaLab's own Special Pricing page and its September 2021 Allergy IgE Sale PDF: "$1.00 per ml" on sale lots; "Must purchase full bulk volume or research sample volume"; "Additional Cost for Dry Ice and Shipping"; sample prices in the PDF (e.g. $104.00, $34.00). Each sample ships with an antibody data sheet (ImmunoCAP FEIA methodology, component results, demographics, diagnosis) and certification of negative HIV/HCV antibodies, non-reactive HBsAg, and non-reactive HIV-1/HCV RNA by FDA-licensed tests. PlasmaLab's biorepository page serves individual researchers (verified earlier from plasmalab.com). The standard milk ImmunoCAP component panel is F2 cow milk with reflex F78 casein, F76 α-lactalbumin, F77 β-lactoglobulin — Smaug-verified via Sonora Quest's test directory, which lists exactly that reflex panel — consistent with Hark's reported PlasmaLab characterization. The 2021 pricing is OLD (September 2021 sale sheet): treat as rough; current prices are quote-only. Ordering (Hark-reported): online order form, or the vendor's published contact (phone 425-258-3653), reply within ~2 business days. Cold chain: dry ice or refrigerated, FedEx, insured at buyer's expense, DOT-compliant packaging.

**PEPperPRINT (Hark-reported):** standard 15-mers with 14-aa overlap (1-aa shift), printed in duplicate, all adjustable; the 36 BSA tiles are a custom peptide list, which is exactly what they print; capacity ~120–35,500 peptides, so 36 tiles is trivial. A full BSA walk (583 aa) at shift 1 would be ~569 peptides — 36 tiles samples regions or uses a coarse step. Serum needed: only 10–20 µL per sample, so one 2 mL PlasmaLab sample covers many arrays. Inputs: sequences in FASTA. Turnaround 4–5 weeks (5–6 with the PEPperMAP service). Two options: DIY kit (needs a microarray scanner) vs PEPperMAP full service (they run the assay and return a report) — full service is the right choice here. Precedent: published cashew Ana o 3 IgE epitope mapping. Quote by request form only, free design consultation included, no published prices. Whether they contract with an individual: UNVERIFIED — ask in the quote.

**The Bos d 6 gap (Hark-reported):** nothing in PlasmaLab's data establishes BSA IgE; their highest-value milk donors are casein-driven, so BSA reactivity has to be measured separately. Pre-screen: BSA-specific IgE (ImmunoCAP e204) is a standard clinical test — Quest 2612 (~$38 all-in via Jason Health, no doctor's order), Viracor 84110A, Mayo BOV, Labcorp via Viracor; needs 0.5–1 mL serum. BUT clinical tests are on named patients, not research aliquots — whether a clinical lab will run e204 on a purchased research sample is UNVERIFIED; the fallback is a research ELISA against whole BSA (in-house or at a CRO).

**Practical sequence (Hark-reported):** (1) ask PlasmaLab for milk-allergic donors with the highest total IgE and F2, and ask directly whether any have BSA / e204 historical data (they mark some results "H = historic, inquire"); (2) buy a handful of 2 mL samples from the strongest donors; (3) confirm BSA IgE on each (e204 or whole-BSA ELISA); (4) send the BSA-positive ones to PEPperPRINT for the 36-tile PEPperMAP run. Do NOT order the array before confirming BSA reactivity, or you may map serum with no BSA IgE.

**Unverified across the board:** current PlasmaLab prices (2021 sheet only); PEPperPRINT individual acceptance; e204-on-research-sample routing.

**Advancement shortlist remains ZERO on both sides. Qualified APL candidates: 0.**

## e204 / BSA pre-screen routing for the solo Stage-1 IgE route — 2 December 2026 (revision 18)

**HOLD remains in force.** No data files were received with Hark's e204-routing answer (text only) — nothing attached. Hark's findings are recorded as Hark-reported except where marked Smaug-verified below. This resolves the one routing question left open at revision 17: clinical labs will not run e204 on a purchased research aliquot, and the workable pre-screen is a research multiplex.

**Clinical labs are dead ends for a mailed research aliquot (Hark-reported):** Quest test 2612 via Jason Health (~$38) requires the buyer to be the patient — PWNHealth issues the order under the buyer's name and the draw happens at a Quest patient service center; there is no way to mail in a third-party research aliquot. Viracor clinical 84110A requires an established client account (hospital/reference lab) and the request form makes the submitter certify patient informed consent; specimens need two patient-specific identifiers. Mayo BOV and Labcorp (routes to Viracor) use the same reference-lab model — named patient plus ordering institution required. Reason: these are clinical diagnostic tests on named patients; a purchased research aliquot has no patient, no consent, and no ordering provider.

**Research fallback — MADx ALEX2 (Hark-reported, except where marked verified):** one ALEX2 run reports BSA (Bos d 6) plus casein, α-lactalbumin and β-lactoglobulin all at once, so a single run both screens BSA and confirms the donor. 400 µL serum or plasma (no EDTA), research-use, no patient restriction. Contact: the vendor's published contact. Price: quote-only. Smaug-verified: ALEX2 is a real multiplex IgE assay by MacroArray Diagnostics (MADx), Vienna, Austria; Bos d 6 IS on the ALEX2 panel — the manufacturer's allergen list carries Bos d 6 Serum Albumin (e204) alongside Bos d 4 α-lactalbumin, Bos d 5 β-lactoglobulin and Bos d 8 casein, and a 2025 Pediatr Allergy Immunol study (doi 10.1111/pai.70157) records ALEX2 sensitization profiles for exactly those four milk molecules. Published studies mailed/transported frozen serum to MADx Vienna for ALEX2 testing (Frontiers in Allergy 2025, doi 10.3389/falgy.2025.1669268 — frozen samples transported to MADx, Vienna, where the ALEX2 tests were performed). Caveat (Hark-reported, unverified): a 2024 comparison put ALEX2 BSA agreement at ~82% vs ImmunoCAP — fine for a yes/no screen; do not over-read a borderline value. NOT verified by Smaug: MADx's service offer to research groups, the 400 µL volume, the vendor's published contact details, any prices or turnarounds, or the ~82% agreement figure.

**Alternates (Hark-reported, unverified):** Creative Diagnostics allergen-specific IgE ELISA service (mailed samples, quote-based; a whole-BSA IgE ELISA is squarely in scope); Eurofins Viracor BioPharma research arm runs ImmunoCAP for research/biopharma clients (separate from the clinical arm that blocked the route); university cores (Arizona AZClinCore, Penn Human Immunology Core, Hopkins ICTR Research Lab Core) run ELISA on outside serum but typically want an institutional PI, an iLab account, and often IRB coverage — a weak fit for an unaffiliated individual.

**Cheapest path (Hark-reported):** ask PlasmaLab to add e204 / BSA to the ImmunoCAP characterization of candidate milk donors (or find donors with historic BSA data) as part of the purchase — one invoice, no cold-chain reshipment. Note: the PlasmaLab inquiry email was already sent on 2 December 2026 to the vendor's published contact, and its question 2 asks about historical BSA/e204 results — so the historic-data ask is done. The "add e204 to characterization" ask is the follow-up if PlasmaLab replies without BSA data. No email is sent with this revision.

**Practical sequence, updated (Hark-reported):** (1) PlasmaLab reply — historic BSA data or an e204 add-on; (2) if no, buy a few 2 mL samples and send each to MADx for one ALEX2 run (BSA plus all milk components in one shot); (3) send the BSA-positive samples to PEPperPRINT for the 36-tile map.

**Bonus (Smaug-verified, children not adults):** Bos d 6 sensitization was found in 61.4% of children with cow's milk allergy (43 of 70; Pediatr Allergy Immunol 2025, doi 10.1111/pai.70157) — a children's figure; do NOT present it as an adult BSA-sensitization estimate. No defensible adult BSA-sensitization estimate exists.

**Unverified across the board:** MADx prices/turnarounds and service offer; whether PlasmaLab will add e204 or has historic BSA data; Creative Diagnostics / Viracor BioPharma service details and prices; whether any US university core would take an unaffiliated individual's sample without an IRB protocol; the ~82% ALEX2-vs-ImmunoCAP agreement figure.

**Advancement shortlist remains ZERO on both sides. Qualified APL candidates: 0.**

## Permanent-cure deep dives: engineered Tregs and AAV — 2 December 2026 (revision 19)

**HOLD remains in force.** No data files were received with either Sol answer (text only) — nothing attached. Sol's findings are recorded as Sol-reported except where marked Smaug-verified below. These are the last two of the four permanent-cure deep dives (plasma-cell targeting + MBC2 reprogramming and tolerogenic mRNA were recorded earlier in the cure thread); the PR's prediction is the peptide-first route, and these routes are context for it, not part of the prediction. The ranking below is Sol's subjective prioritization, not calculated probabilities.

**Engineered regulatory T cells (Sol-reported, except where marked verified):** the key paper is Abdeladhim et al., Clin Immunol 2019, PMID 31325629, DOI 10.1016/j.clim.2019.07.009 — Smaug-verified: BAR-Tregs (B-cell Antibody Receptor) expressing ovalbumin protected ovalbumin-sensitized mice against experimental anaphylaxis, including in a passive-anaphylaxis model; the corresponding author's published contact details are confirmed in the paper. Full-text details Sol-reported: mouse-derived BAR-Tregs protected ~30 days after a single administration; human-derived BAR-Tregs protected ~10 days, then waned (attributed to rejection of the human cells by the mouse immune system). Crucial negative: NO reduction in circulating allergen-specific IgE or IgG during the 9–30-day observation period — protection likely came from mast-cell suppression, not erasure of allergic memory. Mechanisms: direct suppression, bystander suppression, infectious tolerance (PMID 18710931, 12119350). Other food-allergy evidence (Sol-reported): PMID 22050332 (Treg transfer suppressed oral anaphylaxis, mice); PMID 21338425 (natural Tregs failed to establish oral tolerance, peanut — useful negative); PMID 25769611 (Noval Rivas 2015 — IL-4R–STAT6 drives Tregs toward a Th2-like phenotype and impairs oral tolerance; the same IL-4Rα axis as the MBC2/Regeneron work).

**Human engineered-Treg evidence (all Sol-reported, NOT independently verified):** GentiBio GNTI-122, POLARIS, NCT06919354 (type 1 diabetes, first participant dosed 18 March 2026, n=16, estimated completion February 2028; some participants receive rapamycin; preclinical PMID 38516892); Quell QEL-001, LIBERATE, NCT05234190 (liver transplant, engineered-cell persistence ≥12 months, 5/5 discontinued tacrolimus, 3/5 rejection on further withdrawal — preliminary 2026 conference results); Sangamo TX200, NCT04817774 (HLA-A2 CAR-Tregs, kidney transplant, detection up to 8 months, full results unverified); natural polyclonal Tregs in type 1 diabetes — Phase 1 2015 (PMID 26606968, encouraging) vs Phase 2 2024 (PMID 38718135, failed to preserve β-cell function); Todo et al., Hepatology 2016, PMID 26773713 (regulatory-cell-enriched product after liver transplant, 7/10 discontinued immunosuppression, 16–33 months drug-free — small, uncontrolled, liver-specific); ARTEMIS manufacturing failures (PMID 36322627, four patients could not receive cells); CATS1 2012, PMID 22885333 (ovalbumin-specific Tregs for Crohn's disease, n=20, 40% response at weeks 5 and 8, three treatment-related serious adverse events, all resolved — manufacturing precedent for ovalbumin-specific Tregs, not safety in anaphylactic patients).

**Proposed benchmark HLTH-20149-TREG-TOL-01 (Sol-proposed, not an established protocol):** ~240 mL milk + one ordinary whole cooked egg, no maintenance dosing, no repeat infusions, no protective adjunct medications; follow-up through at least five years; two endpoints distinguished — Endpoint A intervention-free remission vs Endpoint B autonomous tolerance (endogenous immune system maintains tolerance after the engineered cells are no longer detectably active).

**Email sent:** inquiry sent to the corresponding author (Dr. David W. Scott) on 2 December 2026, subject "Questions on engineered ovalbumin-specific Tregs — durability and milk/egg applications", exact approved text; five questions (persistence beyond transferred-cell activity, additional allergens / multi-allergen sensitization, endogenous regulatory induction / B-cell memory changes, first-in-human plans, complementarity with memory-directed approaches) plus a referral request. No email is sent with this revision.

**AAV gene therapy (Sol-reported, except where marked verified):** the key paper is Gonzalez-Visiedo et al., Mol Ther Methods Clin Dev 2022, PMID 35990748, DOI 10.1016/j.omtm.2022.07.008 — Smaug-verified: single-dose AAV8 expressing ovalbumin in flaky-tail mice; liver-specific (TTR) and ubiquitous (EF1α) promoters both completely protected naive mice from sensitization, with reduced OVA-specific IgE; in established allergy ONLY the ubiquitous promoter mitigated responses; OVA-specific FoxP3+ CD4+ T-cell expansion, IL-10 up, IL-13 down; open access (PMC9361215). Full-text detail Sol-reported: ~85% of treated mice avoided the hypothermia endpoint ~4 weeks after treatment — but only when the initial systemic challenge was omitted; do NOT present as an 85% cure rate. Peanut 2024 (Sol-reported): Gonzalez-Visiedo et al., Viruses 2024, PMID 39066287 — four peanut allergens, combined approach strong preventive protection; established-allergy reversal NOT rigorously established (sensitized controls did not respond adequately in delayed challenges).

**Human AAV durability (all Sol-reported, NOT independently verified):** 13-year AAV8 hemophilia B follow-up, NEJM June 2025, PMID 40499172 (10 participants, 7/10 free of regular prophylaxis, liver biopsy at 10 years transcriptionally active); HEMGENIX 5-year phase 3, PMID 41358585 (54 participants, mean factor IX 36.1% at year 5); ROCTAVIAN 5-year, PMID 42064204 (134 participants, median factor VIII 6.2%, 25 resumed prophylaxis — expression not always stable). Tolerance principle: Mingozzi 2003, PMID 12727926 (hepatic AAV factor IX induced antigen-specific tolerance in mice); Pompe phase 1, PMID 36805083 (3 adults, 52 weeks); counter-example: 2026 case report of high-titer inhibitors after AAV factor VIII (DOI 10.1016/j.bvth.2026.100170) — sustained expression can stimulate immunity, not only tolerance.

**AAV obstacles (Sol-reported):** persistent production of an allergen in someone already anaphylactic is the top safety concern (hard to reverse if it provokes an adverse response); pre-existing and acquired anti-AAV immunity (HOPE-B: 21/54 with pre-existing AAV5 neutralizing antibodies, PMID 41756540); capsid immune destruction of transduced cells (PMID 34788507); mouse-to-human liver targeting does not transfer directly (DOI 10.1038/s41587-024-02523-6); integration/genotoxicity (dog study PMID 33199875; human HCC analysis DOI 10.1182/bloodadvances.2023009876); systemic toxicity (FDA ELEVIDYS liver failure, 2025). AAV cargo capacity also limits multi-allergen coverage; bystander suppression might reduce the coverage needed, but its extent is unknown.

**Proposed benchmark HLTH-20149-AAV-TOL-01 (Sol-proposed, not an established protocol):** one ordinary serving ~240 mL milk + one ordinary whole cooked egg, no further vector administration, no maintenance immunotherapy, no protective medications; follow-up 5 years, extended surveillance 10–15 years; Endpoint A one-time remission vs Endpoint B autonomous tolerance. Note: AAV has no conventional washout — vector clearance does not mean the therapeutic effect has ended.

**Email sent:** inquiry sent to the corresponding author (Dr. Roland W. Herzog, Indiana University) on 2 December 2026, subject "Questions on AAV gene immunotherapy for food allergy — durability and milk/egg applications", exact approved text; six questions (replication/extension of the 2022 reversal, longest protection duration, whether continued expression is required, additional allergens / multi-food tolerance, translational safety of sustained allergen expression, IND-enabling studies / first-in-human plans) plus a participation offer and referral request. The corresponding author's published contact details were verified by Smaug (PMC correspondence and the Emory investigators page); the senior author's published contact details were verified in the 2022 paper. No email is sent with this revision.

**Updated permanent-cure ranking (Sol's, subjective — not calculated probabilities):** 1) plasma-cell targeting + MBC2 reprogramming (direct human food-allergy trial); 2) tolerogenic mRNA (food-allergy animal evidence; related human platforms); 3) engineered regulatory T cells (food-allergy animal evidence; engineered-cell human trials); 4) AAV-mediated tolerance (food-allergy animal evidence; approved AAV therapies for other diseases). Unchanged after the AAV deep dive. AAV would rank first on demonstrated duration of therapeutic gene expression alone.

**Unverified across the board:** all human Treg program details above (GNTI-122, QEL-001, TX200, Todo, ARTEMIS, CATS1); all human AAV durability figures (13-year, HEMGENIX, ROCTAVIAN); the peanut 2024 results; the 85% mouse figure and its challenge-omission qualification; the AAV obstacle citations; both proposed benchmarks are Sol-proposed endpoints, not established protocols. No human milk-and-egg trial exists for either route; no timeline to one can be assigned.

**Advancement shortlist remains ZERO on both sides. Qualified APL candidates: 0.**

## Privacy cleanup: contact email addresses removed from the PR record — 2 December 2026 (revision 20)

**No new science in this revision; no data files; the prediction, the HOLD, and all verified findings are unchanged.**

**Standing rule restated:** no one's name appears in this PR without consent, except published authors named in citations (standard citation practice). Revisions 17–19 went past that rule by recording outreach with researchers' and vendors' email addresses in the PR body and in this protocol file. This revision removes every email address from the PR record:

- Protocol file: the vendor contact addresses in the rev-17 ordering line and the rev-18 fallback contact line; the vendor address in the rev-18 cheapest-path note; the corresponding-author addresses in the rev-19 Treg and AAV email records and in the contact-verification notes.
- Raw tool output (`raw_mixmhc2pred_gald4_2mers.txt`): the contact address in the tool header's private-companies line — replaced with a redaction note; the tool's numerical output is untouched.
- PR body: the same addresses in the rev-17, rev-18 and rev-19 sections and in the rev-18/rev-19 verification bullets.

**Replacement phrasing going forward:** an inquiry is recorded only as sent to "the corresponding author" (with the paper cited) for researchers, or to "the vendor's published contact" for companies — never an address, never an inbox name. Published author names stay where they are cited authors; that is the allowed exception. No new personal names are added by this revision.

**Verification:** after the edit, a sweep of the PR body and of every file in this submission for email-address patterns returns zero matches.

## Durability corrections, recall–washout–recall pilot, Bos d 6 array pause, and Gal d 4 FASTA — 2 December 2026 (revision 21)

**Prediction, falsification criterion, and minimal protocol unchanged.**

### Durability corrections — verified against the primary sources

- Burks et al. 2012, *N Engl J Med* (PMID 22808958; PMC3424505): sustained unresponsiveness 11/40 (28%) — after 22 months of egg OIT and 4–6 weeks off therapy, challenge at 24 months. NOT 12 months off therapy. All 11 who passed at 24 months were consuming egg on an ad libitum diet at 30 and 36 months.
- Kim et al. 2020, *J Allergy Clin Immunol* (PMID 32535135; PMC7554054): sustained unresponsiveness 10/23 (43.5%) egg OIT vs 3/27 (11.1%) baked egg (P = .009) — after 2 years of treatment and 8–10 weeks off. Participants were baked-egg-tolerant but unbaked-egg-reactive children, ages 3–16: a selected group, not a general egg-allergy population.
- Wood et al. 2016, *J Allergy Clin Immunol* (PMID 26581915; PMC5395304): milk OIT + omalizumab, sustained unresponsiveness 13/27 (48.1%) vs placebo 10/28 (35.7%), P = 0.42 — difference NOT significant; measured after 8 weeks off milk OIT (16 weeks off omalizumab). Ages 7–32.
- Dantzer et al. 2025, *J Allergy Clin Immunol* (PMID 40447195; PMC12232453): first 60 OUtMATCH stage-1 completers; after a 24-week open-label extension and entry to stage 3, 82% of initial treatment plans included dietary consumption of retail foods; dietary-consumption success (median ≥300 mg food protein/day over 12 months) was 61–70% for milk, egg, or wheat vs 38–56% for peanut/tree nuts. Most participants introduced foods in dietary form — but adverse reactions occurred (including anaphylaxis, epinephrine use, 2 eosinophilic esophagitis diagnoses) and many returned to avoidance. Continued dietary consumption is NOT a maintenance-free washout test.
- Consequence: none of these results establishes the requested adult dual-food, full-serving, 12-month off-therapy benchmark. "Everyone relapses" is too strong; "no cited result establishes the benchmark" is the supported statement.

### Recommended next experiment: recall–washout–recall ex vivo pilot (PROPOSED design, not a verified result)

- Question: does milk- and egg-specific IgE production return after IL-4Rα blockade is withdrawn? The Regeneron trial (NCT06369467) tests plasma-cell depletion on top of chronic dupilumab; it does not answer persistence after withdrawal.
- Design: staged, blinded pilot through an academic allergy/immunology core. The sponsor owns the question, analysis plan, and funding; the core handles consent, ethics review, recruitment, and specimens. No participant receives an experimental product or undergoes a food challenge in the pilot.
- Stage 0 — qualify the assay: small set of adults with specialist-documented persistent dual allergy. The core must demonstrate measurable, repeatable milk- and egg-specific IgE recall in untreated cultures. Where feasible, include single-food-allergic donors (specificity) and tolerant donors (background). If untreated recall is not measurable for both foods, stop — the assay cannot answer the question.
- Four conditions within each donor: (a) untreated recall; (b) continuous IL-4Rα blockade; (c) blockade during first recall only, verified removal, then second recall; (d) sham washout — untreated first recall, same wash procedure, second recall. Primary readout: newly produced allergen-specific IgE on second recall, separately for milk and egg; primary comparison is (c) vs (d). Prespecify how the core rules out drug carryover, low viability, and generalized failure to respond. Bank samples for antibody-clone tracking if the functional result warrants it. Donors — not replicate wells — are the independent observations.
- Go/no-go: advance to an independent replication cohort only if post-washout persistent reduction in IgE output exceeds prespecified assay variability, is reproducible across donors for BOTH foods, and occurs with preserved viability and control responses. If IgE rebounds after withdrawal despite clear on-drug suppression, or the effect holds for one food only, do not advance the dual-reprogramming hypothesis on those data. A failed control is inconclusive, not negative. A clean go is evidence for an ex vivo mechanism, not permission to dose or challenge anyone.
- Grounding (verified): Bruton et al. 2026, *Science Immunology* (PMID 41481696) — the durable fate switch to long-lived IgG2c+ memory B cells is the MOUSE result (IFN-γ-dependent); the human signal is a diminished type-2 memory B-cell phenotype. Durable human reprogramming after withdrawal is NOT established. That gap is exactly what this pilot tests.

### Bos d 6 36-tile array PAUSED — sequencing change vs revision 17

- Özdemiral et al. 2025, *Pediatr Allergy Immunol* (PMID 40708118; PMC12290251) — verified: 70 children with cow's-milk allergy (58 present, 12 past/tolerant) tested by ALEX2. Bos d 6 positivity: 35/58 (60.3%) present vs 8/12 (66.7%) past, P = .75; total 43/70 = 61.4%. By contrast, the other milk molecules fell sharply with tolerance — Bos d 4 86.2% → 58.3% (P = .039), Bos d 5 77.6% → 25.0% (P = .001), Bos d 8 89.7% → 41.7% (P = .001) — while Bos d 6 did not.
- Inference: Bos d 6 positivity alone does not discriminate current from resolved milk allergy, so it is a poor stand-alone rationale for choosing BSA as a milk tolerance target. Pediatric cohort (median age 2 years) — not an adult estimate; do not cite it as one.
- Decision: the 36-tile PEPperMAP array is PAUSED. Do not order it until BSA-specific FUNCTIONAL reactivity (BAT or equivalent) is established in clinically characterized ADULT samples. This reorders the revision-17 sequence: functional proof first, array second. The MADx ALEX2 pre-screen (revision 18) still stands as the screening step; the array follows only after functional proof.

### Peptide-path HOLD reaffirmed — a hold under the rule, not proof of exhaustion

- The HOLD stands under the stated zero-overlap-plus-three-residues rule. It is not proof that native epitopes are biologically exhausted.
- What would verify the screen: versioned mature sequences; source-to-reference coordinate mappings; an evidence tier for each IgE interval; exact predictor versions and cutoffs; a row-level exclusion table.
- Status check (2 December 2026): the row-level exclusion table ALREADY EXISTS in this PR's artifacts — `combined_all_rev2.csv` (876 windows + header) carries per-window `ige_overlap_new`, `ige_gap_new`, and `pass_strict_new` (plus the old-rule columns), and `C_D_candidate_disposition.csv` carries a per-epitope disposition (23 rows) with status and `release_allowed`. Per-interval source and scope are recorded in `B_interval_sources.csv` (no formal evidence-tier field yet). Predictor versions and cutoffs are recorded per run (MixMHC2pred v2.1-beta1, strong ≤2.0; NetMHCIIpan 4.3k EL, strong ≤1.0 / weak ≤5.0). Remaining: versioned mature sequences as files — Gal d 4 FASTA attached this revision; milk-protein FASTAs not yet attached.
- Mask-source nuance (as recorded in the cited papers): Elsayed & Stavseng 1994 report serum-dependent IgE inhibition distributed across ovalbumin residues 11–70, not two universal minimal epitopes; Honma et al. 1996 localized a signal to 357–366 in two patients by functional inhibition, which does not show the isolated fragment itself triggers degranulation. The three-residue buffer stays a conservative design rule, not a validated safety threshold.

### Registry corrections

- NCT06631677 (verified live from ClinicalTrials.gov, 2 December 2026): open-label Expanded Access program of dupilumab — continued dupilumab for adults who completed the end-of-study visit in parent study NCT06369467. Study type: Expanded Access. NOT an independent cure trial; it has no efficacy endpoint for durable remission. Do not cite it as a separate trial.
- Bruton et al. durable fate switch: mouse result (see the pilot section above).

### Gal d 4 mature FASTA attached

- `Gal_d_4_P00698_mature.fasta` (189 bytes): mature 19–147, 129 aa, generated from the protocol's printed reference sequence; verified byte-identical to a fresh live UniProt P00698 fetch (precursor 147 aa; mature = residues 19–147). Sequence SHA-256 `eaf1f8d7f5bf78bbefe1100d912a09893361c57dda057f634adb5c5af6dfe79c`; file SHA-256 `bb4e2ec245ceaa0ddcb85702dac24367b4e0086c7ae0df3080f9f51ee679d5b9`. Header `>sp|P00698|LYSC_CHICK Lysozyme C, mature 19-147 (129 aa)`; sequence wrapped at 60 characters.
- The three re-uploaded rev-9 files (library CSV, mask status JSON, exclusion-intervals CSV) were verified byte-identical (same SHA-256) to the copies already filed in revision 9 — no new content from them. The paste's claim that the FASTA was attached was wrong for the third time; no FASTA file arrived. This file was generated locally from the verified reference, not from a partner upload.
- `Gal_d_4_mask_status.json` is unchanged: mask_complete false, release_allowed false. The FASTA supplies the reference sequence; it does NOT complete the mask (5 Wang intervals still unverified, 1 dominant).

## Dual-allergen endpoint audit — 2 December 2026 (revision 22)

**Prediction, falsification criterion, and minimal protocol unchanged.**

### What was audited

- Wood et al. 2024, *N Engl J Med* (PMID 38407394; PMC11193494) — OUtMATCH stage 1, pediatric: 177 children and adolescents, 118 omalizumab / 59 placebo. Key secondary endpoints: consumption of a single dose of at least 1,000 mg of food protein without dose-limiting symptoms, on treatment at week 16. Milk: 27/41 (66%) omalizumab vs 2/21 (10%) placebo. Egg: 34/51 (67%) vs 0/20 (0%). The denominators differ by food; joint eligibility and joint outcomes are not reported in those margins.
- The paper's own multi-food figures (69% consumed 1,044 mg cumulative of two foods, 47% of three foods) are any-food counts, not the milk-plus-egg joint rate — they do not pin the milk+egg joint rate either.

### Exact result — sharp logical bounds from the margins alone

- Conditioned on d dual-eligible participants, the dual-success count ranges from max(0, max(0, 27−(41−d)) + max(0, 34−(51−d)) − d) to min(d, 27, 34). Inclusion–exclusion only; no independence assumption. At d = 20 the compatible range is 0–20 dual successes (0–100%); at d = 41 it is 10–27 (24.4–65.9%). No exact dual-eligible count can be recovered from the published margins alone. In the placebo arm the egg numerator is zero, so any nonempty dual cohort has zero observed joint threshold successes from these margins.
- These are logical bounds, NOT a confidence interval, an estimate, or a cure probability. They say nothing about adult dual-allergy efficacy, ordinary servings, or off-treatment remission. This audit does not invalidate omalizumab efficacy and does not claim a cure.
- Verification (re-run 2 December 2026): `python bounds.py` regenerates `bounds_results.csv` byte-identically; `test_bounds.py` passes 3/3, including an exhaustive sharpness check over 489 distinct margin configurations (populations of size 1–4, all nine per-person eligibility/outcome combinations, no gaps).

### Remedy (PROPOSED reporting extension, not retroactive)

- Do not change this PR's prespecified six-month endpoint retroactively. At future follow-up, report joint baseline eligibility, joint ordinary-serving challenge outcomes, treatment/maintenance status, attrition, and follow-up at the participant level (or privacy-preserving cross-tabulations), with outcomes at 12, 24, and 60 months. Report the all-randomized observed joint success over the enrolled denominator as a conservative composite, and missing-outcome bounds separately. Never equate IgE changes with clinical tolerance.

### Artifacts and what was NOT filed

- Artifacts: `dual_remission_endpoint_audit/bounds.py`, `test_bounds.py`, `bounds_results.csv`, `README.md`. The draft standalone PR body for this audit was NOT filed as a separate PR; the audit is folded in here as supporting artifacts to #4007.
- The companion memory-reprogramming benchmark was reviewed and NOT filed: verified code and a real dataset (PRJEB102286), but no biological result, at most 3 biological units with unresolved animal/pooling IDs, and its own stop conditions say HOLD.

## Recall–washout–recall pilot protocol, revision 3, and investigator outreach — 2 December 2026 (revision 23)

**Prediction, falsification criterion, and minimal protocol unchanged.**

### What changed in the pilot protocol (revision 3)

- The full step-by-step protocol and one-page summary are filed as artifacts: `recall_washout_recall_pilot/recall-washout-recall-pilot-protocol-2026-12-02.md` and `recall_washout_recall_pilot/pilot-one-page-summary-2026-12-02.md`. Contact details in the summary are redacted in the PR copy per the revision-20 privacy rule; the author is identified only by the GitHub handle.
- Four conditions within each donor (milk and egg separately): (a) untreated recall; (b) continuous IL-4Rα blockade; (c) blockade during first recall only, verified removal, then second recall; (d) sham washout — untreated first recall, same wash procedure, second recall. The primary comparison is now (c) vs (d), not (c) vs (a): both arms went through a first recall, a wash, and a second recall, so a drop in (c) that also appears in (d) is recall fatigue or a wash effect, not reprogramming.
- Washout verification now requires BOTH direct drug measurement AND functional IL-4Rα signaling recovery in every counted donor, plus a spike-in check proving the detection assay can see the drug at all. A donor whose washout cannot be verified by both methods is inconclusive, not negative.
- Newly produced IgE must be validated as newly produced: pre-culture wash to remove carryover IgE plus a baseline supernatant measurement. IgE is reported per viable memory B cell alongside raw values, so reduced proliferation cannot mimic reprogramming.
- Separate analytical and biological thresholds, both prespecified in Stage 0: the analytical threshold (detection/quantitation floor and replicate variability) and the biological threshold (prespecified % suppression vs the sham-washout arm). Technical variability alone never determines biological success.
- T-cell scope: the mixed-PBMC system cannot distinguish B-cell-intrinsic reprogramming from T-cell-mediated effects; no B-cell-intrinsic mechanism is claimed from this pilot. IFN-γ and type-1 markers are secondary readouts — Bruton et al. 2026 found the fate divergence IFN-γ-dependent, so blocking IL-4Rα alone may not supply all conditions for a durable fate change.
- Stage 0 may proceed with single-food-allergic donors if dual-allergic donors are scarce; the full pilot still requires dual-allergic donors. The observation window between washout and second recall is prespecified in Stage 0; claims are limited to that window.
- Viability contradiction fixed: failed viability or failed controls are inconclusive everywhere in this protocol — never a NO-GO on the hypothesis. A failed assay justifies stopping expenditure on that assay until it is fixed, not a negative finding.
- Limitations stated: long-lived plasma cells are a separate research problem (this pilot does not address the IgE-producing reservoir); only circulating blood cells are sampled, so conclusions are limited to circulating memory and say nothing about tissue-resident memory; novelty is provisional — no published study was found resolving the human post-withdrawal question for milk and egg in persistently allergic adults, but a complete determination requires the full Bruton paper and supplementary methods, unpublished work, and direct communication with the investigators.
- Milestone architecture: 00 novelty audit (ask the investigators first) → 01 assay feasibility (Stage 0) → 02 post-withdrawal persistence → 03 mechanism discrimination → 04 independent replication → 05 clinical translation (out of scope for this pilot).

## Recall–washout–recall pilot protocol, revision 4 — 3 December 2026 (revision 24)

**Prediction, falsification criterion, and minimal protocol unchanged.**

### What changed in the pilot protocol (revision 4)

- Review-driven refinements from three independent reviews of the pilot briefing (claims verified against primary sources where stated; the Bruton preprint 50 µg/mL / 8-day figures could NOT be verified and are not stated anywhere in this revision).
- Matched mouse IgG2a isotype control added to Conditions A and D (MAB230 is mouse IgG2a), so Fc-receptor interactions cannot confound the C vs D comparison.
- Post-washout B-cell viability and cell recovery are explicit Stage 0 feasibility metrics; the two-recall-plus-washout sequence spans roughly 16–24 days and the timeline is set by the collaborating lab.
- Readout is now IgE-capture (sandwich) ELISA or B-cell ELISPOT/FluoroSpot per the core's standard (an indirect ELISA risks antigen-specific IgG competing for solid-phase allergen).
- Blocker language corrected: MAB230 (mouse IgG2a, clone 25463) has documented neutralizing activity in a manufacturer-described human TF-1 assay (ND50 typically 3–6 ng/mL); potency, specificity, and withdrawal behavior in the donor-cell model remain to be qualified; concentration and exposure are set during qualification. No dose or recall timeline is prespecified.
- Washout acceptance criteria must be tied to assay sensitivity and a justified threshold for residual biological activity; 'below detection' does not mean absent.
- Clone tracking softened: clonal measurements alone are not conclusive proof of reprogramming; a GO requires clone tracking together with cell-state evidence supporting a fate change rather than selective loss. Clone tracking is now Stage 2, run only if Stage 1 passes.
- Primary endpoint language is now 'persistent reduction in IgE output' throughout; 'evidence consistent with a fate change' is reserved for results with clone-level and cell-state evidence.
- Outcome → interpretation → decision table added: assay failure is inconclusive; a qualified-assay biological negative does not advance the tested design; a one-food persistent effect is a food-specific finding reported on its own terms; both foods are still required to advance the two-food hypothesis (GO criterion unchanged).
- Plan restaged as Stage 0 (feasibility + viability) → Stage 1 (C-vs-D persistence) → Stage 2 (clone tracking on banked cells).
- Ethics pathway: the host organization will determine the applicable ethics and regulatory pathway before specimen acquisition or research begins.
- New references: Dantzer et al. 2025 (PMID 40447195, OUtMATCH Stage 3); Bruton et al. 2021 JACI human PBMC recall platform; R&D Systems MAB230 datasheet.

### Gal d 4 mature FASTA — upload confirmed

- The mature Gal d 4 FASTA uploaded on 2 December 2026 was verified byte-identical in sequence to the FASTA filed in revision 21 (129 aa; sequence SHA-256 `eaf1f8d7f5bf78bbefe1100d912a09893361c57dda057f634adb5c5af6dfe79c`), and therefore identical to UniProt P00698 mature residues 19–147. Confirmation only — no new file. The mask remains incomplete (5 Wang intervals unverified, 1 dominant).

### Investigator outreach — record (no contact addresses, per revision 20)

- An inquiry was sent to the first author of Koenig et al. 2024 (*Science Translational Medicine*, PMID 38324637) on 2 December 2026, with the one-page pilot summary attached; reply pending. The pitch asks whether the human post-withdrawal question is already answered or underway, and whether the pilot could fit research already in progress at McMaster — investigator-led collaboration, no funding promised, no IP or control requested.
- An inquiry was sent to the first author of Bruton et al. 2026 (*Science Immunology*, PMID 41481696) and the senior author of the same group on 2 December 2026, with five questions on the paper's IgE-fated memory B-cell plasticity findings; reply pending.
- A follow-up inquiry to the director of the Stanford Human Immune Monitoring Center, with the pilot protocol attached, was drafted and corrected (no out-of-pocket funding promised) but NOT sent — the send approval was declined on 2 December 2026. Do not send it without a fresh approval.
- Funding note: the pilot has no committed funding. The one-page summary's funding-fit note states FARE's Early Career Investigator Award at $150,000 over two years (2024 cycle verified) with the caution that the October 1, 2024 deadline shown on FARE's page is stale — it is not presented as a currently open rolling opportunity.

## What must precede an efficacy trial

Lock the identity, composition, route, schedule and manufacturing specifications of one candidate. Establish evidence of recognition across the intended population, assess immediate effector-cell activation, and complete independent safety review and staged clinical safety evaluation of the combined product. Until these prerequisites are met, this is a research design. Eligibility, challenge procedures, rescue access, individual stopping rules and trial-wide pause rules require ethics approval and specialist oversight. Participants who need ongoing anti-IgE therapy for clinical care should not be asked to discontinue it to qualify.

## Trial and endpoint

Enroll consenting adults with documented persistent IgE-mediated allergy to both foods, objectively confirmed against each specified food form at baseline. Record prior anaphylaxis, baked-food tolerance and baseline reaction thresholds separately. Randomize centrally with concealed allocation to peptides or matched placebo. This two-arm primary comparison directly tests whether the peptides can work on their own. If a temporary anti-IgE adjunct merits study, add anti-IgE-only and combination arms with matching placebos, separate power calculations and a prespecified interaction analysis. A combination-only signal would support a different treatment hypothesis.

At a fixed visit six months after the last scheduled treatment, assess each food on a separate medically supervised double-blind, placebo-controlled challenge. Lock ordinary-serving equivalents in grams of protein, milk preparation, cooked-egg preparation, masking, challenge order allocation, observation windows and objective stopping/adjudication rules before enrollment, following AAAAI–EAACI PRACTALL guidance (PMID 39560049). Keep both endpoint visits within a fixed window and defer routine reintroduction until both assessments are complete. Record accidental exposures and rescue treatment prospectively. Prespecify how incidental traces differ from substantive exposures. In an adjunct trial, define and validate a drug-specific residual exposure rule before randomization and assess arms on the same schedule. Use a drug-specific assay so durable peptide-related biological changes cannot themselves disqualify a responder.

**Primary outcome:** documented six-month dual remission. Success requires passing both food challenges after the specified avoidance interval, with no resumed disease-modifying therapy or maintenance intake. Keep every randomized participant in the denominator assigned at randomization. One failed food, disqualifying exposure, resumed therapy, unconfirmed washout where required, or an incomplete pair gives no documented dual success. Tabulate each reason individually, including missing data and safety-related discontinuation. A participant who misses a visit has unknown biological tolerance. Report sensitivity bounds assigning missing outcomes both ways by arm. Report both-pass, milk-only, egg-only, neither and incomplete outcomes with explicit denominators.

## A decision rule that can say “inconclusive”

Define Δ as the peptide-alone minus placebo absolute difference in the proportion with documented dual remission. The quantitative prediction is **Δ ≥ 15 percentage points**. Fifteen points is a proposed design target, equivalent to 15 additional documented dual responders per 100 treated. It is a judgment for prospective patient and clinician review, with no implied historical estimate.

Prespecify a two-sided 95% Newcombe score interval for the difference of independent proportions. A lower limit at or above +15 points supports the target. An upper limit below +15 points rules out the target for this candidate and regimen. An interval spanning the cutoff is inconclusive. For example, an interval of +2 to +12 points supports a smaller positive effect while ruling out the proposed magnitude. Biomarker results cannot override this decision. Repeat the interpretation under the missing-outcome sensitivity bounds and flag conclusions that depend on incomplete ascertainment.

Power for the **interval decision**, using an anticipated true effect above the target if the goal is to clear the target. Specify control risk, alternative risk, attrition, desired decision probability and recruitment feasibility before enrollment. No adult dual-allergy control rate is established by the cited trials. If plausible recruitment only permits a feasibility study, report completion, safety and interval precision without a confirmatory efficacy claim.

## Secondary outcomes and durability

Report adverse events, anaphylaxis, epinephrine use and discontinuations by randomized group during treatment, washout and challenges, with both participant and exposure denominators. If the adjunct is tested, compare combination versus peptides directly for induction harms. Similar remission point estimates cannot establish equivalence. Predefine an equivalence margin and power that comparison before claiming the adjunct affects safety alone.

Track per-food basophil responses, functional IgE and antigen-specific T- and B-cell changes as exploratory measures. Prespecify longer follow-up for actual dietary freedom, gaps in consumption, reactions and therapy resumption, recording each food separately. Once participants reintroduce food, that follow-up describes life with dietary exposure. The blinded six-month result supports a time-limited remission claim.

## Sources

- https://pubmed.ncbi.nlm.nih.gov/38112286/
- https://www.globenewswire.com/news-release/2026/11/12/3401821/0/en/aravax-announces-positive-results-of-phase-2-clinical-trial-of-pvx108-a-novel-immunotherapy-for-the-treatment-of-peanut-allergy.html
- https://clinicaltrials.gov/study/NCT05621317
- https://pubmed.ncbi.nlm.nih.gov/26581915/
- https://pubmed.ncbi.nlm.nih.gov/41097819/
- https://pubmed.ncbi.nlm.nih.gov/39560049/
- https://doi.org/10.3389/falgy.2021.668479
- https://doi.org/10.1159/000236710
- https://doi.org/10.1111/j.1365-2249.1996.tb08301.x
- https://pubmed.ncbi.nlm.nih.gov/12373003/
- https://pubmed.ncbi.nlm.nih.gov/11529896/
- https://pubmed.ncbi.nlm.nih.gov/18186809/
- https://pubmed.ncbi.nlm.nih.gov/11729348/
- https://pubmed.ncbi.nlm.nih.gov/20466413/
- https://pubmed.ncbi.nlm.nih.gov/28343843/
- https://pubmed.ncbi.nlm.nih.gov/37053565/
- https://pubmed.ncbi.nlm.nih.gov/20810981/
- https://pubmed.ncbi.nlm.nih.gov/12054661/
- https://pubmed.ncbi.nlm.nih.gov/15261460/
- https://pubmed.ncbi.nlm.nih.gov/24123796/
- https://pubmed.ncbi.nlm.nih.gov/11958641/
- https://pubmed.ncbi.nlm.nih.gov/11752875/
- https://doi.org/10.1016/j.jaci.2008.06.040
- https://doi.org/10.1016/j.str.2023.11.011
- https://github.com/Okidoki9903/unsolved-science/pull/2104
- https://pubmed.ncbi.nlm.nih.gov/22808958/
- https://pubmed.ncbi.nlm.nih.gov/32535135/
- https://pubmed.ncbi.nlm.nih.gov/40447195/
- https://pmc.ncbi.nlm.nih.gov/articles/PMC12290251/
- https://clinicaltrials.gov/study/NCT06631677
- https://pmc.ncbi.nlm.nih.gov/articles/PMC11193494/
- https://pubmed.ncbi.nlm.nih.gov/38324637/
- https://pubmed.ncbi.nlm.nih.gov/41481696/
