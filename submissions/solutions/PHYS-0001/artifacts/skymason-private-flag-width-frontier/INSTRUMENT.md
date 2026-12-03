# Verifying extraction with recycled ancillas

Each meter or private flag gets a group-sized physical bank from one clock before its first CNOT through one clock after its last CNOT. Reset and destructive read occupy those endpoints. The same bank can serve another role on the next clock. The circuit compiler checks the full set of reset, CNOT and read operands at every clock. It gives each read its own permanent classical record.

## Complete ideal instrument

Prepare a Bell pair between every data qubit and an untouched reference. At each round the circuit produces an individual classical result for every meter and flag. Perform separate runs with X and Z readout. For each basis, the annotated circuit tests the following parities with Stim.

* Every flag reads zero, including flags subsequently overwritten on that physical wire.
* Every syndrome equals the matching native check parity on the untouched references. The last syndrome also equals its check on the terminal data.
* Every one of the independent logical parities agrees between the terminal data and references.

Both experiments use the same Bell preparation and syndrome extraction. Their readouts probe complementary stabilizer generators of the conditional state. For a fixed syndrome, the two sets of native check stabilizers contribute \(2(n-k)\) independent generators on the data and references together. The logical Bell parities contribute another \(2k\). The full set of \(2n\) generators specifies the joint pure state. Before conditioning, the reference is maximally mixed, so its check parities give the required syndrome distribution. This characterizes the ideal stabilizer measurement instrument on arbitrary input using its Choi state.

Stim first verifies that the proposed detector and logical parities are deterministic. Its absolute reference signs are checked separately. An ordinary product-state memory, an injected terminal data fault and an omitted physical CNOT exercise the same readout on additional inputs.

## Handoffs and meter faults

On one representative site of every bank handoff, the replay toggles the old read, inserts both individual Pauli components immediately before the next reset, toggles the newly reset role, and toggles both readouts together. The predicted detector flips are computed by explicitly tracing the two distinct classical record IDs. Omitting the addressed reset is a negative control.

For each of the four meter types, a spreading Pauli is injected after reset and at all ten CNOT cuts. The expected flags follow from the parity of the flag contacts still to come. The terminal data Pauli is the suffix of the corresponding six data contacts. The replay checks every flag label and every logical parity in a two-round circuit. This tests the physical effect of a fault through a later reuse.

```sh
python3 validate_recycled.py --output recycled_controls.json
```

The scripts expect a collocated calendar_family.json and family.py, plus Stim 1.15.0 and NumPy. The default covers the three specified lags, periods 1, 5, 6 and 10, and both memory bases. Measurement noise is zero in these instrument and planted-fault controls.
