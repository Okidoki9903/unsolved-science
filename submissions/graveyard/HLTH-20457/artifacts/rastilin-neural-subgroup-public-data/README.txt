HLTH-20457: failed attempt to validate a treatment-responsive neural subgroup

Start with closure.txt for the exact datasets and stopping decision;
assessment.txt gives the full analysis and limitations. The parent JSON is
a failed_attempt Graveyard entry, not a solution or biological refutation.

This bundle contains the unchanged analysis code and frozen protocol, source
URLs/hashes, all result tables, saved bootstrap arrays, figures and run/test
logs. Raw workbooks, third-party article text and supplements are retrieved
from their original sources rather than redistributed in this submission.
All participant IDs are anonymous labels from the deposited public data.

Reproduction (run from this directory in a virtual environment)

  python -m pip install -r requirements-lock.txt
  python fetch_data.py
  python verify.py

The recorded environment is Python 3.14.6. requirements-lock.txt snapshots
the original shared environment, including packages used by a separate
earlier analysis; requirements.txt lists this analysis's direct dependencies.
fetch_data.py downloads bounded public sources, verifies the pinned source
bytes, and records optional source failures without treating them as success.
The optional Kerr DOCX supplement was unavailable and was not reanalyzed.
If a required remote source changes, hash verification stops; do not silently
replace a pinned source. The PIC repository commit is fixed in the manifest.

verify.py runs the 14 tests, checks dependencies and reruns the analysis,
comparing all 16 CSV files and nine bootstrap arrays to the saved outputs.
The reproducibility claim is same-environment numerical identity. Different
library or platform versions can change floating-point/rendering details.
PNG/PDF metadata and timestamps are not included in the exact rerun check.

From the upstream repository root, validate the submission and bundle:

  python tools/unsolved.py check submissions/graveyard/HLTH-20457/rastilin-neural-subgroup-public-data.json
  python tools/sci_check.py submissions/graveyard/HLTH-20457/artifacts/rastilin-neural-subgroup-public-data/repro.json

repro.json describes the entrypoint, environment, public workbooks, selected
numeric results and hashes of all submitted bundle files. It is a static
integrity manifest, not a clinical verifier. Repo CI does not execute this
research code. The local .gitattributes preserves the original hashed bytes.
analysis-notes.txt retains the original detailed table dictionary and local
workspace commands; use the portable commands above for this public bundle.

No intervention was conducted by this reanalysis. The primary human criterion
was not met. Animal effects are separately labelled and cannot establish
human treatment response. The original published work is credited by DOI in
closure.txt, assessment.txt and the submission's references.
