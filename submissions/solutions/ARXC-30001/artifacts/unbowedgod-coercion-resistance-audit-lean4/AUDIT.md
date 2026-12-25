# Audit of ARXC-30001: an agenda, and its most definite problem is ill-posed

## The entry

The statement is a cut-off abstract. The paper (arXiv:2310.19201v2) lists open-ended questions from computer
science, economics, ethics, law, organizational and political science; it contains no conjecture and no
acceptance criterion. The item closest to a formal problem is in Section 2.4, "a practical realization of the
full set of four voting security properties": integrity, public verifiability, privacy, coercion-resistance.

## What fails, with Lean witnesses (`CoercionAudit.lean`)

Literal text: "Coercion-resistance: Voters should be unable to prove to anyone how they voted. As a result,
coercion—which encompasses voter bribery, i.e., vote-buying, as well as voter intimidation—should be
infeasible."

1. **Impossible as stated for token-weighted votes.** If a holder has more than half of the tokens, then every
   execution of every correct and publicly verifiable scheme proves how that holder voted, whatever the
   cryptography: the outcome alone reveals it (`majority_holder_exposed`). The same holds for a holder with a
   veto when a proposal passes (`veto_exposed`). The privacy property of the same list exempts "the outcome";
   this one does not. A one-line "impossibility proof" would therefore settle the literal problem.
2. **Not sufficient for its purpose.** The inference "as a result" is false. Under majority voting with at
   least three voters, the scheme that publishes only the outcome proves nobody's vote (`ideal_unprovable`), and
   still a promise that is conditioned on the public outcome makes "yes" weakly dominant for every opponent,
   strictly better whenever pivotal, and the proposal passes (`unprovable_but_bribable`; for general monotone
   rules `bribe_dominant`, `bribe_strict`). A smart contract can read the outcome and pay. Hiding
   ballots does not address this, so a submission could meet the definition without meeting the goal.

## Proposed fix

See `spec_issue.proposed_fix` in the JSON record.

## Prior art

That bribes can be conditioned on outcomes is well known in the vote-buying literature (for instance Dal Bó,
"Bribing Voters", AJPS 2007; Dekel, Jackson, Wolinsky, "Vote Buying: General Elections", JPE 2008), and
cryptographic definitions of coercion-resistance (Juels, Catalano, Jakobsson) are relative to what the outcome
reveals. The point here is that the text of this entry is not.

## Check

    python tools/lean_check.py submissions/solutions/ARXC-30001/artifacts/unbowedgod-coercion-resistance-audit-lean4/CoercionAudit.lean
