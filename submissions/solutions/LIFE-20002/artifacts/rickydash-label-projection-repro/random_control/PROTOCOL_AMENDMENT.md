# Pre-campaign correction: undeclared CLI seed is warned about and ignored

Declared 2026-12-02 before any new official-resource random-control prediction or
score campaign. The immutable original protocol remains unchanged.

Protocol step8 expected the original CLI to reject a new --seed option. A
synthetic probe disproved that expectation: with every required input present,
Viash0.9.7's original executable prints a warning that --seed is not a defined
parameter and will be treated as a positional argument, then exits0 and writes
an unseeded prediction. An earlier probe missing required inputs exited1 for
that separate reason and is explicitly superseded.

The campaign will therefore expect exit0 plus that specific warning and an
output file for the original unknown-option probe. That unseeded prediction is
retained as raw evidence, excluded from seeded byte-equality comparisons, and
never scored or included among the32fixed random draws or scaling anchors.
The component still has no declared seed argument and does not read one.

The candidate explicitly declares and honors uint32 seeds using an isolated
RandomState. Controlled incoming RNG tests, original-script direct references,
and independent native repetitions establish the relevant behavior; no test
merely hopes two unseeded executions differ.

All split, method,32seed, scoring, analytical and truth-intervention choices in
the original protocol remain unchanged. No benchmark threshold was changed
after results. The new expectation corrects a CLI hypothesis before execution.

Additional disclosure: the scientific-contract reviewer calculated analytical
chance quantities from already-published label support during discovery before
the original protocol lock. No new official random predictions or scores were
generated then, and those quantities were not used to select seeds or tune methods.
