# Evidence note — HLTH-20727 wet-lab prediction (proBDNF in human iPSC-derived neurons)

## The problem

HLTH-20727: "The role of brain-derived neurotrophic factor and its recombinant
pro-isoforms in depressive disorder: Open questions". BDNF is made as a
precursor, proBDNF, which is not an inert intermediate: it binds a p75NTR /
sortilin receptor complex and is pro-apoptotic, the opposite of mature BDNF,
which binds TrkB and promotes survival. Whether and how the pro-isoform acts
in human neurons is an open question — all of the apoptosis evidence comes
from rodent neurons.

## What was already shown (all in rodent neurons)

- Teng et al., J Neurosci 2005, 25:5455-5463 (DOI 10.1523/JNEUROSCI.5123-04.2005):
  recombinant cleavage-resistant proBDNF is an apoptotic ligand for sympathetic
  neurons co-expressing p75NTR and sortilin, active at subnanomolar
  concentrations. At 4 ng/mL it significantly increased the apoptotic fraction
  of NGF-deprived rat superior cervical ganglion (SCG) neurons, and induced an
  ~50% increase in neuronal apoptosis in wild-type mouse SCG cultures. Mature
  BDNF at the same 4 ng/mL did not enhance apoptosis. The effect requires both
  receptors: p75NTR-null neurons are resistant, and sortilin antagonists block
  the death. Mature BDNF, but not proBDNF, phosphorylates TrkB.
- Volosin et al., J Neurosci 2008, 28:9870-9879 (DOI 10.1523/JNEUROSCI.2841-08.2008):
  proBDNF at 1 ng/mL elicited neuronal loss in E18 rat hippocampal neurons
  grown 5 days in vitro; the loss was blocked by antibodies to p75NTR or to
  sortilin.
- Riffault et al., J Neurosci 2014, 34:13516-13534 (DOI 10.1523/JNEUROSCI.2069-14.2014):
  a boundary condition. In mature (14 DIV) rat hippocampal cultures,
  cleavage-resistant proBDNF did NOT increase the number of cleaved-caspase-3
  apoptotic neurons (it instead modulated GABA-A receptor trafficking). The
  pro-apoptotic effect is therefore developmental / context-dependent: it
  appears in sympathetic neurons and in young (5 DIV) hippocampal neurons,
  not in mature hippocampal cultures. This is why the prediction targets
  early-stage (day 21-28) human iPSC-derived cortical neurons and states the
  maturation window explicitly.

## What has NOT been reported (the gap this prediction fills)

No published test of proBDNF in any human neuron was found. Searches for
"proBDNF iPSC neurons" and "pro-BDNF human iPSC-derived neurons apoptosis"
returned only the rodent papers above,
vendor product pages for recombinant human proBDNF, and reviews. Human
evidence is limited to post-mortem / serum proBDNF measurements in
depression, which cannot establish the cellular effect. The prediction is
therefore the first direct test of whether the rodent pro-apoptotic
mechanism operates in human neurons.

## Why the prediction is reasonable (and why the bar is 30%)

- The mechanism is receptor-defined, not species-defined: apoptosis requires
  co-expression of p75NTR and sortilin on the cell surface, and both
  receptors are expressed in human neurons (sortilin broadly; p75NTR in
  developing cortical neurons). The protocol confirms co-expression before
  assay, so the prediction is conditioned on the mechanism's premise holding.
- The bar (>= 30% relative increase in the TUNEL-positive fraction at
  4 ng/mL) is BELOW the ~50% increase reported in rodent sympathetic neurons
  at the same dose, i.e. conservative: it asks only that a substantial part
  of the rodent effect survives the move to human neurons, not that it match
  or beat the published numbers.
- The controls make the claim specific rather than generic: mature BDNF at
  the same dose must not kill (it activates TrkB instead), and receptor
  blockade must rescue — so a positive result implicates the p75NTR/sortilin
  mechanism, not non-specific toxicity.
- Recombinant human proBDNF is commercially available as the cleavage-
  resistant furin-site mutant (R125A/R127A/R128A), the same form used in the
  rodent work, so the reagent matches the grounding experiments.

## What would change the verdict

- A published test of recombinant proBDNF in human iPSC-derived neurons (or
  any human neuron) would make this prediction moot (already tested, not a
  prediction). None was found as of 2026-11-30.
- If p75NTR/sortilin co-expression cannot be established in early-stage
  human iPSC-derived cortical neurons, the prediction's premise fails and the
  assay should be run in a human neuronal population that does co-express
  them (e.g. iPSC-derived basal forebrain cholinergic neurons, which are
  p75NTR-high) rather than forcing the cortical model.
