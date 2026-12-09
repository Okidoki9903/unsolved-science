# Reproduce the rate exclusion

This is one PHYS-0001 theoretical dead-end contribution. Read PROOF.md for the all-orders argument and its exact scope. No solver or package installation is required; use a Node runtime with BigInt support.

Run `node s4-base.js`, `node s4-twist.js`, `node a5-base.js`, and `node a5-twist.js`. These standalone deterministic executables regenerate the gauge enumeration and tables. A5 is the slower case. The separate `node lift-controls.js` confirms the CSS ranks on noncentral S4 test lifts and is a numerical check, not the universal proof. Summaries and file checksums are in RECEIPT.json and SHA256SUMS. Keep the result classified as a theoretical dead end, not as a solution to the registered benchmark.
