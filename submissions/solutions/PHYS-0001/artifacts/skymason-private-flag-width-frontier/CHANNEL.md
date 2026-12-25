# Longer X-to-Z delay makes optimal full-block error nondecreasing

For the common four-row schedule in `calendar_family.json`, moving the Z checks later adds an independent Pauli noise channel on the stored data. Consequently the lowest achievable probability of a full-block logical error is nondecreasing with lag. Equality is possible. The claim holds for a fixed code, memory basis, number of rounds, and elementary noise model. It applies to the optimal decoder of the specified observations. A fixed approximate decoder can have different finite-sample behavior.

## Where the extra noise acts

The X meter contacts keep their original clocks. All Z meter contacts, preparations and readouts move later by the same integer lag. At lag six, the last X and first Z data contacts in each native data block occur at the following gate clocks.

| Data block | Last X contact | First Z contact |
|---|---:|---:|
| Q00 | 6 | 7 |
| Q01 | 3 | 14 |
| Q10 | 10 | 11 |
| Q11 | 10 | 14 |
| V | 6 | 7 |

Every contact batch permutes all qubits of its block. Thus the strict order in the table holds on each individual data wire. Increasing the lag by \(\delta\ge0\) preserves the order of data contacts and every within-meter/flag contact. For each data wire it leaves all gaps within the X part and within the Z part unchanged, preserves the gap from this round's last Z contact to the next round's first X contact, and extends the gap between this round's X and Z contacts by exactly \(\delta\) ticks. The rounds have the same leading data preparation and final noisy data measurement. With \(R\) rounds and \(n\) data wires there are exactly \(\delta nR\) extra data-idle channels.

Treat each prepared meter or flag as a separate wire from its reset to its destructive readout. Independent spectator noise on a physical slot after its readout and before its next fresh reset has no downstream effect. The operations and active idle gaps on each such virtual wire are unchanged. The two circuits can therefore be put in the same order by permuting operations on disjoint wires, after inserting the extra data idles on the shorter circuit. The cut on each data wire is immediately after its own last X contact and before its first Z contact. A common hardware tick for all five cuts is unnecessary. This reasoning covers every integer lag at least six in this row family, including the measured gate spans 16, 18 and 20.

The physical assumptions are the destructive measurements and local resets in the builder, independent per-location Pauli preparation, gate, data/ancilla idle and readout noise, basis preparation and terminal measurement of all data, and no data-dependent feed-forward. Noise correlated across clocks or wires would require a different argument.

## The optimal full-block decision

Let \(P(d,\ell)\) be the joint law of the canonical detector vector and complete \(k\)-bit logical vector. Clifford propagation and binary combinations of measurement records send each inserted Pauli to an additive vector \((e,f)\) on these same coordinates. With independently sampled extra Pauli faults having law \(Q\), the longer schedule has joint law \(P*Q\), where addition is bitwise XOR. The detector component and logical component of the added vector may themselves be correlated. Either the full set of deterministic detectors or the fixed decoder projection can be used, provided both schedules use identical named coordinates.

A decoder seeing \(d\) maximizes its probability of identifying the entire logical vector by choosing the most probable \(\ell\). Its optimal success probability obeys

\[
S(P*Q) = \sum_d \max_{\ell}\sum_{e,f}Q(e,f)P(d\oplus e,\ell\oplus f)
\le \sum_{e,f}Q(e,f)\sum_d\max_\ell P(d\oplus e,\ell\oplus f)=S(P).
\]

This establishes the direction of the optimal-error inequality without computing an optimal decoder or an absolute failure rate. An observed difference in either direction for BP+LSD is compatible with this result. No asymptotic threshold follows from the inequality.

## Exact integer comparison

`channel_check.py` first names all deterministic detector axes by syndrome/flag type, extraction round, check type and group element. It includes all native terminal logical observables in a common CSS quotient basis. It tracks absolute physical measurement indices independently in each circuit, so moving a read or changing a recycled wire label does not relabel a physical outcome.

For each elementary single-flip location the checker propagates the full binary detector/logical signature. For a one-qubit or two-qubit depolarizing location it propagates the three or fifteen nonidentity physical Paulis, retaining repeated output signatures. Pauli propagation is exact over \(\mathbb F_2\). For each nonzero direction it records the three multiplicities associated with single preparation/readout flips, one-qubit depolarization and two-qubit depolarization. For the extra channel the checker literally inserts one independent data-idle event per data qubit per round at the indicated cut in the noiseless span-16 memory.

For every output direction \(s\) and each of the three location types, the program verifies both integer equalities with zero tolerance,

\[
M_{18}(s)=M_{16}(s)+2M_{\mathrm{extra}}(s),\qquad
M_{20}(s)=M_{18}(s)+2M_{\mathrm{extra}}(s).
\]

To see how the integers specify an output law, a \(w\)-qubit depolarizing channel of strength \(p\) has bias \(1-4^wp/(4^w-1)\) for every nontrivial binary character of the physical Pauli label. Exactly \(4^w/2\) physical Pauli directions anticommute with that character. Independent equal-bias Bernoulli factors along the nonzero directions therefore reproduce the same characteristic function, and linear propagation preserves it. When nonzero output direction \(s\) has multiplicities \((a,b,c)\), the combined independent flip probability in this representation satisfies

\[
1-2q_s=(1-2p)^a(1-4p/3)^{b/2}(1-16p/15)^{c/8}.
\]

The integer comparison proves equality for the stated common-strength model wherever this positive-bias representation applies. The direct circuit insertion argument does not require a particular representation of the output generator probabilities. General factorizations can redistribute signed or deterministic terms, and the physical conclusion concerns equality of joint laws. In the numerical checks all retained generator probabilities lie below one half, allowing their positive biases to be combined in logarithms.

## Independent Stim comparison and replay

For each case the original noisy mixed-basis circuit, the shorter physical circuit and the literal extra-noise-only circuit also produce Stim detector error models. All native logical axes and all declared detector axes are retained. The extractor disables approximate disjoint errors and combines repeated exact parity directions. It requires identical sets of nonzero directions and a maximum absolute flip-probability discrepancy of \(10^{-12}\) for each comparison. Each integer histogram also has an independently checkable SHA-256 digest. Two negative controls move the extra idles before the X contacts and reverse detector declarations without remapping their names. The corrected detector permutation reconstructs the original channel.

| Code | Basis | Rounds | Deterministic detector axes | Encoded logical axes |
|---|:---:|---:|---:|---:|
| 275 physical qubits | X, Z | 2 | 1,320 | 59 |
| 1,650 physical qubits | X, Z | 4 | 15,840 | 334 |

The 275-qubit runs each have 16,985 nonzero physical directions and 1,100 extra-channel directions. At 1,650 qubits those counts are 242,550 and 16,500 in each basis. Across both bases, periods and physical noise points, the largest discrepancy for the direct Stim convolution was \(2.78\times10^{-17}\). The largest discrepancy for Stim versus the integer-derived probabilities was \(1.03\times10^{-15}\). Moving the same extra locations before X changed 1,375 integer directions in the small X-memory control and 1,100 in Z.

Run `python channel_check.py --all --jobs 2` in the artifact directory using the pinned dependencies. This recomputes the four cases at physical noise probabilities 0.001 and 0.008, verifies the stored exact histogram digests, checks all floating-point diagnostics, and reruns both controls. `python channel_check.py --stored` checks the saved receipt structure and recorded bounds. The raw case details and discrepancies for both transitions and both noise points are in `channel_receipt.json`.
