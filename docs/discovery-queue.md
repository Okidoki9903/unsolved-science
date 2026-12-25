# Reviewing a snapshot of open scientific PRs

Use this offline tool before the merged-entry workflow in scripts/build_review_packets.py. It groups submissions by the next useful review step. It has no GitHub client and never changes repository data.

## Input

Freeze one JSON object per descriptor per line, up to 2 MB each. Copy number, headRefOid and files (objects with a path) from the same PR revision. Set path to the descriptor in that list and doc to its parsed JSON. Include a checks object mapping job names to their latest uppercase conclusion at this revision. Omitted check data is treated as missing. A descriptor with no accessible content cannot be routed. Count these exclusions separately. Reject snapshots that mix different heads for the same PR.

Example input for a local fixture

~~~json
{"number":1,"headRefOid":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","path":"submissions/solutions/MATH-10000/work.json","files":[{"path":"submissions/solutions/MATH-10000/work.json"},{"path":"submissions/solutions/MATH-10000/artifacts/witness.json"}],"doc":{"problem_id":"MATH-10000","contribution_type":"reduction","summary":"Check a proposed counterexample","artifact_file":"artifacts/witness.json","novelty":{"class":"new_result"}},"checks":{"validate-and-verify":"SUCCESS"}}
~~~

Run `python tools/discovery_queue.py snapshot.jsonl` for JSON on stdout. Test with `python tests/test_discovery_queue.py`.

## Interpreting the output

- Resolve validation issues and missing references before drawing conclusions.
- Recompute proposed examples, reductions and bounds using independent code.
- Compare Lean declarations, definitions and hypotheses with the source. Check kernel logs separately even when the CI summary is green.
- Review the literature for other novelty claims. Compare replications with their original result.
- Inspect the scope of remaining submissions. A failed triage check stays visible in pending actions.

The order within each group starts with the lowest PR number. This is a routing aid, with no author score or judgment of scientific merit. English keywords can miss other languages. Summary text is untrusted and truncated to 1,200 characters. Keep the output private, never pass it to a shell or a workflow command, and check the current head before using a packet. A listed artifact may be irrelevant or incomplete.
