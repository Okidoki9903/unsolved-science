# Fixed retrospective fossil evidence diagnostic

Scope fixed 2026-12-02 after inspecting the original archive, its schema and earliest records, before computing reference-deletion statistics. This is a descriptive archival diagnostic, not a blinded taxonomic reassessment or preregistration.

## Primary input and unit

Use the original Silvestro et al.2021 Nature Ecology & Evolution study, doi:10.1038/s41559-020-01387-8. Zenodo4290423 contains BBB_code_and_data.zip (745176bytes; MD5 0475e1bcf617de81e9a08012ca152775), including Table_S1.xlsx. Cross-check every fossil row with the publisher's Supplementary Table3, which has the same columns and an extra title row. Keep all14571 source rows and their198 assigned families. The archive is CC BY4.0.

The data unit is a bibliographic occurrence record, not a specimen, biological species, site, formation or independent collection. Preserve literal IDs, including NA, and repeated tuples; report duplicates rather than guessing their meaning. The archive lacks site, formation and organ columns. It deliberately requires extant-family assignment and excludes most pollen, unplaced taxa and intervals wider than20Myr. It is not a comprehensive earliest-angiosperm occurrence dataset.

## Calculations and uncertainty

For records with age a_i in[min_i,max_i] Ma, report the enclosure [max(min_i), max(max_i)] for the oldest represented record age. These are bounds implied by reported age intervals, not a confidence interval, an origin interval, or a probability distribution. Do not independently sample geological ages uniformly. Keep original age assignments; do not silently update chronostratigraphy.

Compute the enclosure per family. Normalize reference labels only by Unicode NFKC normalization, case folding and whitespace collapse; do not infer independent studies from the resulting labels. For each family, delete every reference label in turn. Report (a) families that lose their entire record when one label is deleted, (b) how often one reference is the sole support for the oldest possible age endpoint, and (c) the largest reduction in the oldest possible endpoint among families retaining other records. Save every family-reference deletion. No bootstrap over individual rows and no Poisson preservation model: independent sampling effort is unavailable.

## Early anatomy and geological provenance

Audit all10 rows with MaxAge>=110Ma, a bounded early-tail subset chosen after inspecting source coverage. Annotate organs, named localities, stratigraphic units and qualifications from the cited primary descriptions, retaining original assigned family and ages. These annotations do not establish a new phylogeny.

Compute the early subset's age enclosure under fixed descriptive scenarios: all10 rows; reproductive structures only; omit Potomacapnos as a family-specific anchor; and, within reproductive records, omit either the Figueira da Foz Formation contribution or the entire Potomac Group contribution. Keep a conservative family-assignment sensitivity omitting Potomacapnos and Kajanthus only as anchors of their named modern families, while retaining their status as angiosperm evidence. For Kajanthus, family uncertainty must be supported by a primary phylogenetic analysis before this sensitivity is reported.

Treat the Aquia / archived Friiscarpus / Sapindopsis entries from the Brooke assemblage as associated organ records described in one paper, not three independently established biological species or collection events. Grouping is for dependency diagnosis, not automatic taxonomic synonymization. Chicalhão and Vale de Água are separate localities assigned to the same broader Figueira da Foz Formation; do not call them the same collection or assume independent geological age errors. Potomac Group is a group, not a single formation. Report the difference between site and formation/group scales.

## Limits and verification

The main scientific target is fragility of the observed assigned-family age anchors, not a new true-origin estimate or a reconstruction of why preservation increased. Published origin-model estimates and critiques may contextualize the result but will not be presented as independently refitted. No observations of absence or unsampled formations are inferred from blank metadata.

Independently verify extraction using XLSX XML instead of openpyxl; cross-check publisher/archive rows; recompute age enclosures and every deletion using a separate algorithm. Inspect original source passages for the ten annotated early records and visually check source PDF pages when their tables or anatomical diagrams support a calculation. Package the attributed numeric extraction, reference map, bounded annotations, code, results, figures, source hashes and a standalone replay receipt. No catalog edits, external posts or repository-wide tests.

## Lean public replay

The public candidate retains this historical analysis plan. It omits bundled source-derived occurrence tables, downloaded workbooks, article PDFs and plotting dependencies. The end-to-end entrypoint regenerates the numeric tables from pinned originals and verifies their source cells and numerical results. The ten primary-source annotations remain included. No analysis criterion changes in this packaging step.
