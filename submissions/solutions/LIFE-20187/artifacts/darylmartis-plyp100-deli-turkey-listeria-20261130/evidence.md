# Evidence — LIFE-20187: PlyP100 endolysin on deli turkey breast

## Problem

LIFE-20187 — "Foodborne Pathogens: *Staphylococcus aureus* and *Listeria monocytogenes*:
An Unsolved Problem of the Food Industry" (review, Pakistan Journal of Nutrition 2016,
DOI 10.3923/pjn.2016.505.514, as recorded in the repo catalog; the publisher page is
firewall-blocked, so that source is cited as recorded and its contents were not
independently verified). The problem is the persistence of *L. monocytogenes* in
ready-to-eat foods that cannot be heat-treated after processing. Deli turkey breast is
one of the classic vehicles: the 2002 multistate outbreak linked to turkey deli meat
caused 54 cases, 8 deaths and 3 fetal deaths and led to the recall of >30 million
pounds of product and new USDA *Listeria* control rules (Gottlieb et al. 2006).

## Prediction

Recombinant *Listeria* bacteriophage endolysin PlyP100, applied to the surface of
sliced, vacuum-packaged deli turkey breast at 750 µg/g, holds *Listeria monocytogenes*
at least 2.0 log CFU/g below the paired untreated control after 14 days of storage at
4 °C, with treated counts not exceeding the starting inoculum.

## Grounding numbers (all verified in the cited papers)

**The enzyme in a food matrix — Van Tassell et al. 2017, J Dairy Sci 100:2482–2487
(DOI 10.3168/jds.2016-11990).** PlyP100 is an N-acetylmuramoyl-L-alanine amidase from
the GRAS *Listeria* phage P100 (GenBank DQ004855.1). In vitro (turbidity reduction,
2.5 µg/mL, 30 min) it lysed every *L. monocytogenes* strain tested across serovars
1/2a, 1/2b, 1/2c, 3b, 3c, 4a, 4b, 4c, 4d (relative activity 0.89–1.04 vs strain
10403S), plus *L. innocua*, *L. ivanovii*, *L. welshimeri* and *L. seeligeri*, while
barely touching dairy lactobacilli and lactococci (0.01–0.16). Environmental optima:
near-neutral pH (little activity below pH 6 or above pH 10), salt optimum ~100–150 mM
NaCl with high activity at 1–2% salt (up to ~350 mM), activity retained at 4 °C.
In the queso fresco challenge, 750 µg/g PlyP100 added to the curd: untreated cheese
grew from 5 to 8 log CFU/g in ~2 weeks at 4 °C; treated cheese fell ~0.5 log below
the inoculum and did not grow further for >3 weeks — **a ~3.5-log treatment-vs-control
difference over 4 weeks**.

**Stability and resistance — Ibarra-Sánchez et al. 2018, Food Microbiol 72:128–134
(DOI 10.1016/j.fm.2017.11.013).** PlyP100 was stable in queso fresco for 28 days at
4 °C with the same antilisterial activity regardless of when contamination occurred;
at a 1 log CFU/g inoculum there was no pathogen recovery after enrichment. PlyP100 +
nisin gave non-enumerable levels after 4 weeks (synergy). No *Listeria* isolate from
treated cheeses developed resistance to PlyP100 or nisin. A 2025 structural study
(J Biol Chem, DOI 10.1016/j.jbc.2025.110295) confirmed the domain architecture
(D1 catalytic, D3 cell-wall binding, D2 required for full activity on live cells).

**The target matrix — deli turkey breast.** Golden et al. 2014 (J Food Prot
77:1787–1793, DOI 10.4315/0362-028X.JFP-14-059): deli-style turkey (73–74%
moisture, 1.8% salt, pH 6.4), surface-inoculated at 3 log CFU/g, vacuum-packaged,
4 °C — the control without antimicrobials grew on average **2.4 log in 3 weeks**.
Glass et al. 2013 (J Food Prot 76:2074–2078, DOI 10.4315/0362-028X.JFP-13-155):
control sliced cured deli turkey grew >2 log within 4 weeks at 4 °C. Retail deli
meats reach maximum *L. monocytogenes* densities of 8.47 log CFU/g at 4 °C without
inhibitors (J Food Prot 2012, 75:896–905). The matrix matches PlyP100's optima:
pH 6.4 (near-neutral optimum), 1.8% salt (inside the 1–2% high-activity window),
refrigerated storage (activity retained at 4 °C, as shown in cheese).

**Why the 2.0-log bar is conservative.** It sits below the ~3.5-log
treatment-vs-control difference PlyP100 achieved in queso fresco over 28 days, below
the 5-log reduction of the PlyP100 + nisin combination, and below the ~2.4-log growth
of the untreated deli turkey control itself in the same window — i.e. the bar is
essentially "PlyP100 holds *Listeria* at the inoculum while the control grows ~2 log",
which is exactly the behaviour demonstrated in cheese, halved for the shorter
14-day window and for surface application rather than mixing into curd.

## Genuinely untested

No *Listeria* endolysin has been tested in any ready-to-eat meat. The endolysin
food literature covers milk, mozzarella, fresh cheese/queso fresco, iceberg lettuce,
ham (LysSA11, against *S. aureus*, not *Listeria*), utensils and boiled rice
(reviews: Khan et al. 2023, Front Microbiol, DOI 10.3389/fmicb.2023.1259210;
Schmelcher & Loessner 2016, Curr Opin Biotechnol 37:76–87). Targeted searches for
"PlyP100" + turkey/deli meat, and for endolysin + deli turkey/RTE meat, return
nothing. The boundary is explicit: the **whole parent phage P100** (LISTEX P100)
was tested in cooked turkey and roast beef (Chibeu et al. 2013, Int J Food Microbiol
167:208–214, DOI 10.1016/j.ijfoodmicro.2013.08.018) and on raw salmon, and
ListShield phage cocktail was tested on pre-sliced turkey breast — but a whole
lytic phage is a different agent from its purified endolysin: the phage must infect
and replicate, has a narrower host range, and can select resistant mutants, while
the endolysin acts externally on conserved peptidoglycan, works on non-growing
cells, and showed no resistance in 28-day cheese storage. This prediction tests
the purified enzyme, not the phage.

## Honest caveats

- PlyP100 in cheese was largely **listeriostatic** (~0.5 log kill, growth
  prevention), not strongly bactericidal in a food matrix. The 2.0-log bar is
  therefore a treatment-vs-control difference, not an absolute kill — stated
  explicitly in the falsification criterion.
- Surface application on slices (spray/dip) is not the same as mixing into curd;
  enzyme–cell contact may be poorer on a meat surface, which is one reason the bar
  is set below the cheese effect. A parallel queso fresco positive-reference arm
  (same enzyme batch) guards against a dead batch being misread as a refutation.
- The aqueous-phase salt in deli turkey runs somewhat above PlyP100's in-vitro
  optimum (~100–150 mM NaCl); activity at the product's 1.8% salt was high in
  vitro, but if the prediction fails, salt is the leading mechanistic suspect.
- Cured turkey contains nitrite (120 ppm); the protocol uses the standard cured
  control formulation, but nitrite–enzyme interaction is uncharacterised.
- Endolysins have no established regulatory pathway as food additives; this is a
  proof-of-concept prediction, not a commercial claim.

## References

1. Problem source review (as recorded in the repo catalog):
   https://doi.org/10.3923/pjn.2016.505.514
2. Van Tassell ML, Ibarra-Sánchez LA, Hoepker GP, Miller MJ (2017). Hot topic:
   Antilisterial activity by endolysin PlyP100 in fresh cheese. J Dairy Sci
   100:2482–2487. https://doi.org/10.3168/jds.2016-11990
3. Ibarra-Sánchez LA, Van Tassell ML, Miller MJ (2018). Antimicrobial behavior of
   phage endolysin PlyP100 and its synergy with nisin to control *Listeria
   monocytogenes* in Queso Fresco. Food Microbiol 72:128–134.
   https://doi.org/10.1016/j.fm.2017.11.013
4. Golden MC, McDonnell LM, Sheehan V, Sindelar JJ, Glass KA (2014). Inhibition
   of *Listeria monocytogenes* in deli-style turkey breast formulated with
   cultured celery powder and/or cultured sugar–vinegar blend during storage at
   4 °C. J Food Prot 77:1787–1793.
   https://doi.org/10.4315/0362-028X.JFP-14-059
5. Glass KA, McDonnell LM, VonTayson R, Wanless B, Badvela M (2013). Inhibition
   of *Listeria monocytogenes* by propionic acid–based ingredients in cured
   deli-style turkey. J Food Prot 76:2074–2078.
   https://doi.org/10.4315/0362-028X.JFP-13-155
6. Gottlieb SL et al. (2006). Multistate outbreak of listeriosis linked to
   turkey deli meat and subsequent changes in US regulatory policy. Clin Infect
   Dis 42:29–36. https://doi.org/10.1086/498113
7. Chibeu A et al. (2013). Efficacy of bacteriophage LISTEX P100 combined with
   chemical antimicrobials in reducing *Listeria monocytogenes* in cooked turkey
   and roast beef. Int J Food Microbiol 167:208–214.
   https://doi.org/10.1016/j.ijfoodmicro.2013.08.018
8. Structural and functional insights into *Listeria monocytogenes* phage
   endolysin PlyP100 (2025). J Biol Chem.
   https://doi.org/10.1016/j.jbc.2025.110295
