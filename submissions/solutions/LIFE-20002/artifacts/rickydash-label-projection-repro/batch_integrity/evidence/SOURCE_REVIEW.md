# Independent AI source and executable review

Reviewer: separate GPT-6 Astra Pro subagent, 2026-12-02. This is not human peer
review. The reviewer did not implement the candidate or select model settings.

## Scope and result

Reviewed the processor patch, argument help, changelog, registered regression,
common-data API, task documentation and declared follow-up protocol. The source
base is `f37b6048a071ee81280b05e4b5c582903fa6287b`. Reviewed source hashes are in
`reviewed_source_hashes.json`. The seed-zero guard is unchanged, leaving that
separate proposed repair independently reviewable.

No implementation blocker was found. For categorical input, the conversion and
removal of unused categories retains existing categorical order and the ordered
flag. Nonmissing observations all belong to an eligible group; selecting at
least one and fewer than all observed groups therefore gives a nonempty train
and test partition. Invalid inputs stop before any output-writing code.

## Requested correction

The initial candidate comment compared inferred pandas sorting with ordinary
AnnData writing. That comparison is inaccurate: AnnData 0.11.4 uses natural
sorting, whereas pandas infers lexical string order. With `batch1`, `batch2`,
`batch10`, the two orders differ. The parent was asked to remove that comparison,
say lexical sorting explicitly, and exercise numeric suffixes in the plain-string
regression. The declared protocol already allows the explicit inferred pandas
order. Do not claim invariance between arbitrary declared categorical orders and
plain-string storage.

## Additional independent executable checks actually run

Built a separate copy of the candidate using Viash 0.9.7, its native executable
runner and `.engines := []`. Used the pinned Python environment and real core
helper. One initial build command used the wrong working directory and failed
before any processor execution; the corrected build succeeded.

`check_processor.py` completed fourteen native invocations, independently of the
registered upstream regression. Its raw command records and logs are in
`probes/results.json` and named probe directories.

- Two valid categorical comparisons (seeds 123/5, k=1/2) retain the exact ordered
  memberships from the old processor for a deliberately nonalphabetical order.
- Adding unused categories before, between and after the observed levels leaves
  the candidate memberships unchanged in both cases.
- Original k=0 exits successfully with 6 training and zero test cells; original
  k=3 exits successfully with zero training and 6 test cells. Candidate rejects
  both before writing outputs.
- Original accepts a missing batch value; candidate rejects it before outputs.
- Original plain strings raise an AttributeError. Candidate accepts the same
  values and follows its inferred lexical order for numeric-suffix batch names.
- Every successful output preserves cell partition completeness/disjointness,
  query/solution row alignment, query-label absence, corresponding PCA/count/
  normalized-expression rows, and the feature metadata.

These synthetic probes establish software behavior only. Real-resource campaign
and independent metric reconstruction are reviewed separately once completed.
