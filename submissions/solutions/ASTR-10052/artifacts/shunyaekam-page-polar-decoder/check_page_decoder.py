"""Independent Page-qubit recovery check, including an explicit polar decoder."""
from argparse import ArgumentParser
from fractions import Fraction

CUTS = range(19, 24)
QUBITS = 24
SEED = 51421
DELTA = Fraction(1, 64)


def moment_certificate():
    hilbert_dimension = 1 << QUBITS
    # Non-identity Paulis on B contribute, with any Pauli on A.
    pauli_count = sum(3 * 4 ** (QUBITS - k - 1) for k in CUTS)
    simultaneous = 1 - Fraction(pauli_count, 4 * (hilbert_dimension + 1)) / DELTA**2
    interior_ceiling = Fraction(1, 4) + DELTA
    radiation_floor = (1 - DELTA)**2
    assert simultaneous == Fraction(15729665, 16777217) > Fraction(15, 16)
    assert interior_ceiling == Fraction(17, 64)
    assert radiation_floor == Fraction(3969, 4096)
    print(f"exact probability >= {simultaneous}: interior <= {interior_ceiling}, "
          f"constructive radiation >= {radiation_floor}")


def page_curve_certificate():
    # Page–Sen mean entropy step before the midpoint is H_n-H_(n/2)
    # minus (3m-1)/(2n). The harmonic sum has n/2 terms each >= 1/n.
    for k in range(QUBITS // 2):
        m = 1 << k
        n = 1 << (QUBITS - k)
        assert Fraction(1, 2) - Fraction(3 * m - 1, 2 * n) > Fraction(1, 8)
    assert all(k >= QUBITS // 2 for k in CUTS)
    print("Page–Sen expected entropy rises to cut 12 then falls by symmetry")


def decode_bell_overlap(np, rho, interior):
    # Canonical purification sqrt(rho) is reached by the radiation polar
    # isometry. Contract B and the first output qubit against |Phi+>.
    eigenvalues, eigenvectors = np.linalg.eigh(rho)
    root = (eigenvectors * np.sqrt(np.maximum(eigenvalues, 0))) @ eigenvectors.conj().T
    projected = (root[:interior, :interior] + root[interior:, interior:]) / np.sqrt(2)
    overlap = np.vdot(projected, projected).real
    sigma = np.kron(np.eye(2) / 2, rho[:interior, :interior] + rho[interior:, interior:])
    trace_distance = np.abs(np.linalg.eigvalsh(rho - sigma)).sum() / 2
    return overlap, trace_distance


def test_controls(np):
    # Use complex phases and a nontrivial radiation basis to verify that the
    # implemented map Q.conj() sends matrix entries to the canonical state.
    source = np.random.default_rng(211)
    psi = source.normal(size=(4, 8)) + 1j * source.normal(size=(4, 8))
    psi /= np.linalg.norm(psi)
    rho = psi @ psi.conj().T
    spectrum, basis = np.linalg.eigh(rho)
    root = (basis * np.sqrt(spectrum)) @ basis.conj().T
    inverse_root = (basis / np.sqrt(spectrum)) @ basis.conj().T
    radiation_map = (inverse_root @ psi).conj()
    assert np.allclose(radiation_map @ radiation_map.conj().T, np.eye(4))
    mapped = psi @ radiation_map.T
    assert np.allclose(mapped, root)
    overlap, distance = decode_bell_overlap(np, rho, 2)
    assert overlap >= (1 - distance)**2
    direct_projection = (mapped.reshape(2, 2, 2, 2)[0, :, 0, :]
                         + mapped.reshape(2, 2, 2, 2)[1, :, 1, :]) / np.sqrt(2)
    assert np.isclose(overlap, np.linalg.norm(direct_projection)**2)

    bell = np.array([1, 0, 0, 1]) / np.sqrt(2)
    interior_pair = np.outer(bell, bell)
    encoded_pair = np.kron(np.eye(2) / 2, np.diag([0.8, 0.2]))
    assert np.isclose(decode_bell_overlap(np, interior_pair, 2)[0], 0.25)
    assert np.isclose(decode_bell_overlap(np, encoded_pair, 2)[0], 1)


def simulate(samples):
    import numpy as np

    test_controls(np)
    rng = np.random.default_rng(SEED)
    minima = np.ones(len(CUTS))
    max_distances = np.zeros(len(CUTS))
    simultaneous_successes = 0
    # Axes are ordered little-endian: earlier emissions vary fastest.
    d = 1 << QUBITS
    for _ in range(samples):
        psi = np.empty(d, dtype=np.complex128)
        psi.real = rng.standard_normal(d)
        psi.imag = rng.standard_normal(d)
        psi /= np.linalg.norm(psi)
        success_on_all_cuts = True
        for cut_index, earlier in enumerate(CUTS):
            interior = 1 << (QUBITS - earlier - 1)
            # Flattening orders rows [A,B]. Reorder to [B,A] for decoding.
            reshaped = psi.reshape(interior, 2, 1 << earlier)
            psi_rows = reshaped.transpose(1, 0, 2).reshape(2 * interior, -1)
            rho = psi_rows @ psi_rows.conj().T
            overlap, distance = decode_bell_overlap(np, rho, interior)
            assert overlap + 1e-12 >= (1 - distance)**2
            success_on_all_cuts &= (distance <= float(DELTA))
            minima[cut_index] = min(minima[cut_index], overlap)
            max_distances[cut_index] = max(max_distances[cut_index], distance)
        simultaneous_successes += success_on_all_cuts
        del psi_rows, reshaped, psi
    print(f"PCG64 seed {SEED}, simultaneous successes {simultaneous_successes}/{samples}")
    for cut, overlap, distance in zip(CUTS, minima, max_distances):
        print(f"samples={samples}, cut={cut}, minimum decoded overlap={overlap:.9f}, "
              f"maximum trace distance={distance:.9f}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=0)
    options = parser.parse_args()
    if options.samples < 0:
        parser.error("--samples must be nonnegative")
    moment_certificate()
    page_curve_certificate()
    if options.samples:
        simulate(options.samples)
