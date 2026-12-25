# Agreement and accuracy in a finite gossip schedule

Run `node replay.cjs` and compare the JSON with `results.json`. Node.js 18 or later is sufficient.

Four workers start at 0, 0, 0 and 4. At each serial exchange both endpoints read the pre-exchange values and take the pair mean. The edge order repeats 0–1, 1–2, 2–3, 3–0. A one-unit perturbation on one transmitted value increases only its recipient's new value by 0.5. We enumerate both receive directions at steps 1 through 12 and observe through step 24. Agreement means a spread of at most 0.01 in the original input units. Inaccuracy requires every worker to differ from the original mean by more than 0.05. Tests start after each completed exchange. The earliest result is over this schedule and fault family.

The perturbation raises the total from 4 to 4.5. Subsequent correct exchanges conserve that total, making 1.125 the new system mean. The replay checks mass at every step. All values are dyadic and their numerators remain exactly representable over this horizon. The 2 remaining cases are right-censored. This audit characterizes this specified averaging implementation. The source paper studies additional protocols and fault models.

The JSON contains every case, the deterministic tie-breaking order for the witness, and each pre- and post-exchange state on that witness.
