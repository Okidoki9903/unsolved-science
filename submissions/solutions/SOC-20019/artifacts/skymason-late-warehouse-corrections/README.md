# Late corrections and rolling SQL refreshes

Run `node replay.cjs` with Node.js 22.13+ and compare the JSON with results.json. The benchmark uses SQLite with integer cents. It creates two sales for each of 42 event days and one partial return for the first order each day. The arrival delays rotate through 0, 1, 3, 7, 14 and 21 days. Sales precede returns on tied arrival dates. Each policy receives identical ordered input. Every one of the 126 snapshots is checked.

A width W includes arrival day and the preceding W−1 days. Full recomputation revisits every ledger contribution. Changed-day refresh revisits contributions for the actual day on each event. The count measures logical contribution rows, excluding the validation queries, cache metadata, indexes and I/O. It represents neither wall-clock latency nor a general database speedup. Baseline tables begin empty for every policy.

Independently, a correction outside the trailing horizon can never enter that horizon later because the arrival clock advances monotonically. The difference between cached and true totals on a given day is the negated sum of omitted signed deltas on that day. The replay checks this equality for every date and arrival. This benchmark is a constructed workload and measures no production distribution of lateness.
