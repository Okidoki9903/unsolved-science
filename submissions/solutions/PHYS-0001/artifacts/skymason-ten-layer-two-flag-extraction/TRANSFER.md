# Auditing a flagged memory directly from its physical circuit

The audit compares independent error probabilities for every retained joint flip of syndrome changes, flags and terminal readouts. Its input is a literal Stim circuit. The backward transfer only examines its instructions, including the record indices in each detector. The code geometry enters only through that circuit.

## Reverse transfer

For each physical qubit, store two binary masks. The masks say which outputs would change if an X or Z were inserted at that point. A forward pass attaches output coordinates to absolute measurement records. A backward pass propagates the masks.

* On a CNOT, an incoming X on the control acquires X on the target and an incoming Z on the target acquires Z on the control. The implementation processes grouped CNOT pairs in reverse order.
* A Z measurement deletes sensitivity to a Z immediately before it. An X immediately before it flips its classical outcome and continues on the resulting eigenstate. Thus its response is the output mask assigned to the result, XOR the future X response. The X measurement exchanges these roles. Classical measurement error only flips the record. A reset deletes both incoming responses.
* The four single-qubit Pauli operators form a binary vector space of dimension two. Two-qubit Paulis have dimension four. Suppose a uniform depolarizing source with probability \(p\) has dimension \(m\) before projection and rank \(r>0\) on the retained outputs. Every nonconstant binary Fourier character of the projected law has expectation \(1-2^m p/(2^m-1)\). Precisely \(2^{r-1}\) nonzero projected directions toggle each such character. Consequently an independent flip of each nonzero direction with probability
  \[
  q_r=\frac{1-[1-2^m p/(2^m-1)]^{1/2^{r-1}}}{2}
  \]
  reproduces the full projected distribution at the studied noise rates. Equal masks from separate sources coalesce under the odd-parity rule \(a+b-2ab\). This retains correlations when the two components of a Y fault, or those of a two-qubit fault, affect different outputs.

## Two references

The raw-data check compares every projected detector and all \(n\) physical data-flip coordinates with the forward all-Z Clifford calibration from the earlier serial study. The integer signature packs the physical readout flips into bits 0 through \(n-1\), followed by detector bits in the supplied order.

A second check uses Stim's exact, undecomposed detector-error model on the *original* noisy, mixed-basis memory. Ideal individual terminal data measurements can be random. To obtain deterministic Stim observables, the check constructs a complete set of logical parities and appends those parities to the original circuit. It independently projects the backward table onto those same parity coordinates. The syndrome chart starts with the pivot positions of the matching checks. The remaining coordinates give an injective chart for the syndrome kernel. Stabilizer rows project injectively to that chart. After eliminating their pivots, the remaining \(k\) coordinates give independent linear functionals on the logical quotient. At the smaller size a separate control uses every physical detector from both Pauli sectors.

A match requires equality of the complete nonzero signature sets and absolute probability difference at most \(10^{-12}\) individually. The experiment records the maximum observed difference. These checks verify the modeled input distribution for the four-round finite decoder experiment.


## Replay

The two audit scripts reside alongside the study’s core Python modules and calendar. Use the study’s environment with Stim 1.15.0, NumPy and SciPy. This command writes the full comparison matrix, settings, per-circuit fingerprints and observed maximum deviations to one receipt.

```sh
python3 mixed_audit.py --output model_audit_receipt.json
```

Every memory uses four rounds. The raw comparison at \(p=0.001\) covers periods 1 and 10, all three schedules and both memories. The direct Stim comparison at \(p=0.008\) checks all logical axes for periods 1, 5, 6 and 10, all three schedules and both memories. An additional direct control keeps every physical detector from both Pauli sectors at period 1. The three small gate-level examples cover a full-rank two-qubit depolarizing source, mixed-basis measurements, repeat measurements, resets and classical measurement noise.
