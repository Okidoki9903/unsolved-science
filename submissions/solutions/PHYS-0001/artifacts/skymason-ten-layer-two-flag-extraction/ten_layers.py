"""Ten simultaneous CNOT layers for two-flag five-block Cayley extraction.

Run python3 ten_layers.py for the complete local replay. Uses only Python 3.10+.
Rows and gate pairs use the untranslated coordinate first. Row order is X0,
X1, Z0, Z1. Data blocks are Q00,Q01,Q10,Q11,V. Flag keys denote the
two private lines of this individual syndrome, not shared physical flags.
"""
import argparse
from collections import Counter
import gzip
import hashlib
from itertools import combinations, product
import json
from pathlib import Path


CALENDAR = (
    {"V": (1, 8), "Q00": (6, 3), "Q10": (5, 9), "F1": (2, 7), "F2": (4, 10)},
    {"V": (3, 9), "Q01": (8, 1), "Q11": (5, 6), "F1": (2, 7), "F2": (4, 10)},
    {"V": (2, 10), "Q00": (8, 5), "Q01": (3, 6), "F1": (1, 7), "F2": (4, 9)},
    {"V": (5, 6), "Q10": (10, 1), "Q11": (8, 3), "F1": (2, 7), "F2": (4, 9)},
)
BLOCKS = ("Q00", "Q01", "Q10", "Q11", "V")


def group(label):
    if label == "C7":
        return 7, lambda x, y: (x + y) % 7, (1, 2), (3, 5)
    if label == "D8":
        def mul(x, y):
            a, p = divmod(x, 2)
            b, q = divmod(y, 2)
            return 2 * ((a + (1 if p == 0 else -1) * b) % 4) + (p ^ q)
        return 8, mul, (2, 1), (3, 2)
    tower_periods = {"Cayley275": 5, "Cayley330": 6, "Cayley550": 10}
    if label in tower_periods:
        return tower_group(tower_periods[label])
    raise ValueError(label)


def tower_group(period):
    """Group and native shift labels of the fixed-voltage five-block family."""
    if period < 1:
        raise ValueError("period must be positive")

    def mul(x, y):
        def split(element):
            base, z = divmod(element, period)
            e, r = divmod(base, 11)
            return r, e, z
        r, e, s = split(x)
        u, f, t = split(y)
        return period * ((r + pow(3, e, 11)*u) % 11 + 11*((e+f) % 5)) + (s+t) % period

    left = (11*period+(-1) % period, 24*period+(-1) % period)
    right = (11*period+(-5) % period, 24*period+(-3) % period)
    return 55*period, mul, left, right


def word(row):
    ticks = [None]*10
    for block, pair in row.items():
        for tick in pair:
            assert 1 <= tick <= 10 and ticks[tick-1] is None
            ticks[tick-1] = block if block.startswith("F") else "D"
    assert None not in ticks
    return tuple(ticks)


def sector_passes(order):
    """Exhaustive projected physical fault check for a single X-directional star.

    The eight output bits record six data X errors followed by the two measured
    flags. A control X at a given cut adds the full downstream toggle suffix.
    A cut may have an arbitrary single-wire error. At a gate, we also allow a
    correlated control and target error. Other Pauli components cannot affect
    this projection.
    """
    data_position = 0
    targets = []
    for site in order:
        if site == "D":
            targets.append(data_position)
            data_position += 1
        else:
            targets.append(6 if site == "F1" else 7)
    assert data_position == 6
    images = {1 << q for q in range(8)} | {0}
    suffix = 0
    for site in reversed(targets):
        current = 1 << site
        images.update((suffix, suffix ^ current))
        suffix ^= current
    images.add(suffix)

    def violates(mask, faults):
        size = (mask & 63).bit_count()
        return mask < 64 and min(size, 6-size) > faults

    if any(violates(effect, 1) for effect in images):
        return False
    return not any(violates(a ^ b, 2) for a, b in combinations(images, 2))


def local_census():
    successes = set()
    tested = 0
    for slots in combinations(range(10), 4):
        for pattern in (("F1", "F1", "F2", "F2"),
                        ("F1", "F2", "F1", "F2"),
                        ("F1", "F2", "F2", "F1")):
            order = ["D"]*10
            for t, label in zip(slots, pattern):
                order[t] = label
            tested += 1
            if sector_passes(order):
                successes.add(tuple(order))
    assert tested == 630 and len(successes) == 4
    assert all(word(row) in successes for row in CALENDAR)
    return {"tested": tested, "passing": [" ".join(w) for w in sorted(successes)]}


def termwise(calendar):
    checked = 0
    for i, j, s, t in product(range(2), repeat=4):
        x = calendar[j]
        z = calendar[2+i]
        block = f"Q{i}{j}"
        assert x[block][s] != z[block][t] and x["V"][t] != z["V"][s]
        assert (x[block][s] < z[block][t]) == (x["V"][t] < z["V"][s])
        checked += 1
    return checked


def expand(m, mul, a, b, calendar=CALENDAR):
    """Return static parity-check masks and gate pairs in native register order."""
    left = [[mul(s, g) for g in range(m)] for s in a]
    right = [[mul(g, s) for g in range(m)] for s in b]
    return expand_actions(left, right, calendar)


def expand_actions(left, right, calendar=CALENDAR):
    """Accept two left and two right fixed-point-free commuting-across-side permutations."""
    m = len(left[0])
    assert len(left) == len(right) == 2

    def inverse(perm):
        assert sorted(perm) == list(range(m))
        result = [0]*m
        for g, h in enumerate(perm):
            assert g != h
            result[h] = g
        return result

    left_inv = [inverse(p) for p in left]
    right_inv = [inverse(p) for p in right]
    assert all(l[r[g]] == r[l[g]] for l in left for r in right for g in range(m))
    hx, hz = [], []
    for row_type in range(2):
        for g in range(m):
            sites_x = [(2*i+row_type)*m+h for i in range(2) for h in (g, left[i][g])]
            sites_z = [(2*row_type+j)*m+h for j in range(2) for h in (g, right[j][g])]
            sites_x += [4*m+g, 4*m+right_inv[row_type][g]]
            sites_z += [4*m+g, 4*m+left_inv[row_type][g]]
            assert len(set(sites_x)) == len(set(sites_z)) == 6
            hx.append(sum(1 << q for q in sites_x))
            hz.append(sum(1 << q for q in sites_z))

    layers = [[] for _ in range(10)]
    for row_type, assignment in enumerate(calendar):
        x = row_type < 2
        index = row_type % 2
        for block, ticks in assignment.items():
            for g in range(m):
                rid = row_type*m + g
                syndrome = 5*m + rid
                if block.startswith("F"):
                    flag = (9 if block == "F1" else 13)*m + rid
                    pair = (flag, flag)
                else:
                    q = BLOCKS.index(block)
                    if block == "V":
                        h = right_inv[index][g] if x else left_inv[index][g]
                    else:
                        i, j = divmod(q, 2)
                        assert index == (j if x else i)
                        h = left[i][g] if x else right[j][g]
                    pair = (q*m + g, q*m + h)
                for tick, wire in zip(ticks, pair):
                    gate = (syndrome, wire) if x else (wire, syndrome)
                    layers[tick-1].append(gate)
    return hx, hz, layers


def transfer(m, hx, hz, layers):
    """Evaluate the complete CNOT unitary as a reversible GF(2) linear map."""
    n = 5*m
    actual = [1 << q for q in range(17*m)]
    for layer in layers:
        active = [q for gate in layer for q in gate]
        assert len(layer) == 4*m and len(active) == len(set(active))
        for c, t in layer:
            actual[t] ^= actual[c]
    expected = [1 << q for q in range(17*m)]
    for r, row in enumerate(hx):
        while row:
            bit = row & -row
            expected[bit.bit_length()-1] ^= 1 << (n+r)
            row ^= bit
    for r, row in enumerate(hz):
        expected[7*m+r] ^= row
    residual = [a ^ b for a, b in zip(actual, expected)]
    mismatched = [i for i, value in enumerate(residual) if value]
    assert all(7*m <= r < 9*m for r in mismatched)
    assert all((residual[r] >> n) << n == residual[r] and residual[r].bit_length() <= 7*m
               for r in mismatched)
    return {"output_wires_with_residual": len(mismatched),
            "extra_X_syndrome_to_Z_syndrome_terms": sum(r.bit_count() for r in residual)}


def verify(label):
    if label == "nonregular_square_product":
        # D8 acts on four square vertices with a nontrivial point stabilizer.
        m = 16
        base = ((1, 2, 3, 0), (1, 0, 3, 2))
        left = [[4*p[g//4]+g%4 for g in range(m)] for p in base]
        right = [[4*(g//4)+p[g%4] for g in range(m)] for p in base]
        hx, hz, layers = expand_actions(left, right)
    else:
        m, mul, a, b = group(label)
        hx, hz, layers = expand(m, mul, a, b)
    assert all((x&z).bit_count() % 2 == 0 for x in hx for z in hz)
    exact = transfer(m, hx, hz, layers)
    assert exact["output_wires_with_residual"] == 0
    bad = list(layers)
    # Both affected slots are occupied by data for every syndrome, so every
    # local projected flag word survives this negative control.
    bad[2], bad[4] = bad[4], bad[2]
    control = transfer(m, hx, hz, bad)
    assert control["output_wires_with_residual"] > 0
    data_counts = Counter(q for layer in layers for gate in layer for q in gate if q < 5*m)
    assert Counter(data_counts.values()) == {4:4*m, 8:m}
    return {"qubits": 5*m, "syndrome_wires": 4*m, "flag_wires": 8*m, "total_wires": 17*m,
            "CNOTs_each_layer": [len(layer) for layer in layers], "CNOTs_per_round": 40*m,
            "idle_wire_locations_during_10_CNOT_layers": 90*m, "data_idles": 26*m,
            "exact_transfer": exact, "negative_control_swap_ticks_3_and_5": control}


def compare_payload(path):
    reader = gzip.open if path.suffix == ".gz" else open
    with reader(path, "rt") as f:
        payload = json.load(f)
    m, mul, a, b = group("Cayley550")
    hx, hz, _ = expand(m, mul, a, b)
    for name, expected in (("H_X", hx), ("H_Z", hz)):
        rows = payload[name]
        assert all(len(row) == 5*m for row in rows)
        raw = [sum(1 << q for q, x in enumerate(row) if x) for row in rows]
        assert raw == expected
    return {"n": 5*m, "matched_H_X_rows": len(hx), "matched_H_Z_rows": len(hz)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-payload", type=Path)
    parser.add_argument("--compare-calendar", type=Path)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    examples = ("C7", "D8", "nonregular_square_product", "Cayley275", "Cayley330", "Cayley550")
    types = ("X0", "X1", "Z0", "Z1")
    canonical = {label: {k: list(pair) for k, pair in row.items()}
                 for label, row in zip(types, CALENDAR)}
    packed = json.dumps(canonical, sort_keys=True, separators=(",", ":")).encode()
    if args.compare_calendar:
        assert json.loads(args.compare_calendar.read_text()) == canonical
    result = {"calendar_sha256_sorted_compact_json": hashlib.sha256(packed).hexdigest(),
              "row_words": {label: " ".join(word(row)) for label, row in zip(types, CALENDAR)},
              "local_projected_words": local_census(), "termwise_comparisons": termwise(CALENDAR),
              "groups": {name: verify(name) for name in examples}}
    if args.compare_payload:
        result["compare_payload"] = compare_payload(args.compare_payload)
    encoded = json.dumps(result, indent=2)
    print(encoded)
    if args.receipt:
        args.receipt.write_text(encoded+"\n")


if __name__ == "__main__":
    main()
