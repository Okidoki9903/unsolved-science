"""Cross-check both released distance searches against exact small CSS codes.

Run with Python 3.10+ and a C++20 compiler. By default the source files are
read beside this script, or from the sibling development release. Set
--sources explicitly if they are elsewhere. Compiled binaries are temporary.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
from random import Random
import shlex
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ENGINES = ("logical", "parity")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bits(word):
    while word:
        least = word & -word
        yield least.bit_length() - 1
        word ^= least


def mask(indices):
    return sum(1 << i for i in indices)


def translate(word, period, step):
    return mask((site // period) * period + (site + step) % period for site in bits(word))


def explicit_span(generators):
    values = {0}
    for g in generators:
        values |= {v ^ g for v in values}
    return values


@dataclass(frozen=True)
class Code:
    name: str
    width: int
    x: tuple
    z: tuple
    period: int = 1


def fixtures():
    hamming = tuple(mask(i for i in range(7) if (i + 1) >> j & 1) for j in range(3))
    yield Code("Steane with redundant rows", 7,
               hamming + (hamming[0] ^ hamming[1], 0), hamming + (hamming[2],))
    triples = tuple(mask(range(3 * j, 3 * j + 3)) for j in range(3))
    pairs = tuple(mask((3 * j + a, 3 * j + a + 1)) for j in range(3) for a in range(2))
    yield Code("Shor with weight-two stabilizers", 9,
               (triples[0] | triples[1], triples[1] | triples[2]), pairs)

    # Independently sampled CSS pairs, made orthogonal by exact enumeration.
    rng = Random(609213)
    for index in range(10):
        n = 7 + index % 5
        universe = [w for w in range(1, 1 << n) if 2 <= w.bit_count() <= 6]
        x = tuple(rng.sample(universe, 2 + index % 3))
        admissible = [w for w in universe if all((w & h).bit_count() % 2 == 0 for h in x)]
        z = tuple(rng.sample(admissible, 2 + (index // 2) % 3))
        yield Code(f"seeded CSS {index + 1:02}", n, x, z)

    # These automorphisms move every site in a given contiguous fiber through
    # that entire fiber. Both X and Z row multisets are closed under the shift.
    for period in (3, 4, 5):
        all_bits = mask(range(period))
        edges = tuple(translate(mask((0, 1)), period, j) for j in range(period))
        offset = tuple(g << period for g in edges)
        # Use period-three asymmetric Shor; for longer fibers use the CSS
        # bicycle A=B=I+S so no input check ever exceeds six sites.
        if period == 3:
            yield Code("cyclic two-block asymmetric Shor", 2 * period,
                       (all_bits | (all_bits << period),), edges + offset, period)
        else:
            coupled = tuple(a | b for a, b in zip(edges, offset))
            yield Code(f"cyclic two-block bicycle C{period}", 2 * period,
                       coupled, coupled, period)
    period = 3
    blocks = 5
    triples = [mask(range(3 * i, 3 * i + 3)) for i in range(blocks)]
    coupled = tuple(triples[i] | triples[i + 1] for i in range(blocks - 1))
    ring_pairs = tuple(translate(mask((3 * i, 3 * i + 1)), period, step)
                       for i in range(blocks) for step in range(period))
    yield Code("cyclic five-block asymmetric Shor", blocks * period, coupled, ring_pairs, period)

    period = 4
    bell = tuple(mask((i, period + i)) for i in range(period))
    yield Code("cyclic full-rank Bell blocks", 2 * period, bell, bell, period)

    # A 2-by-3 torus with physical sites grouped into four fibers of size 3.
    # Horizontal and vertical edges are separate even along the length-two side.
    period = 3
    edge = lambda direction, x, y: (direction * 2 + x % 2) * period + y % period
    stars, faces = [], []
    for x in range(2):
        for y in range(3):
            stars.append(mask([edge(0, x, y), edge(0, x-1, y),
                               edge(1, x, y), edge(1, x, y-1)]))
            faces.append(mask([edge(0, x, y), edge(1, x+1, y),
                               edge(0, x, y+1), edge(1, x, y)]))
    yield Code("connected rectangular toric CSS", 12, tuple(stars), tuple(faces), period)


def exact_oracle(n, checks, stabilizers):
    # Deliberately use no syndrome branching, Gaussian rank or symmetry.
    # Materialize the entire stabilizer span, then inspect every nonempty word.
    stab = explicit_span(stabilizers)
    logicals = {w for w in range(1, 1 << n) if w not in stab and
                all((w & h).bit_count() % 2 == 0 for h in checks)}
    distance = min((w.bit_count() for w in logicals), default=None)
    return logicals, stab, distance


def check_action(code, logicals):
    p = code.period
    require(code.width % p == 0, "invalid fiber length")
    for rows in (code.x, code.z):
        require(Counter(translate(w, p, 1) for w in rows) == Counter(rows),
                f"{code.name}: cyclic shift does not preserve the input row multiset")
    for first in range(0, code.width, p):
        require({next(bits(translate(1 << first, p, j))) for j in range(p)} ==
                set(range(first, first + p)), "action on fiber is not transitive")
    # Every logical support, not only each minimum one, admits both choices.
    for word in logicals:
        orbit = {translate(word, p, j) for j in range(p)}
        require(orbit <= logicals, "translated support failed the independent logical test")
        require(any(next(bits(w)) % p == 0 for w in orbit), "missing least-index representative")
        require(any((w.bit_length() - 1) % p == p - 1 for w in orbit),
                "missing greatest-index representative")


def invoke(binary, width, period, checks, stabilizers, limit):
    lines = [f"{width} {len(checks)} {len(stabilizers)} {limit}"]
    for row in (*checks, *stabilizers):
        sites = list(bits(row))
        lines.append(" ".join(map(str, [len(sites), *sites])))
    result = subprocess.run([str(binary), str(period)], input="\n".join(lines) + "\n",
                            check=True, capture_output=True, text=True)
    nodes, *sites = map(int, result.stdout.split())
    require(nodes > 0 and sites == sorted(set(sites)) and
            all(0 <= j < width for j in sites), "invalid search record")
    return sites


def compare(binaries, code, side, checks, stabilizers, periods, caps, is_logical, distance):
    counts = {"witness": 0, "exclusion": 0}
    for cap in caps:
        expected = distance is not None and distance <= cap
        for period in periods:
            for name, exe in binaries.items():
                sites = invoke(exe, code.width, period, checks, stabilizers, cap)
                where = f"{code.name}, {side}, {name}, cap {cap}, period {period}"
                require(bool(sites) == expected, f"{where}: disagrees with exact enumeration")
                if sites:
                    require(len(sites) <= cap and is_logical(mask(sites)), f"{where}: invalid witness")
                    if name == "logical":
                        require(sites[0] % period == 0, f"{where}: invalid least representative")
                    else:
                        require(sites[-1] % period == period - 1, f"{where}: invalid greatest representative")
                counts["witness" if sites else "exclusion"] += 1
    return counts


def cross_word_control(binaries):
    # A direct sum lets a 71-site oracle factor into 62 one-site enumerations
    # and one nine-site enumeration. The Shor block straddles the 64-bit
    # boundary, and redundant checks make both syndrome bitsets multiword.
    code = next(c for c in fixtures() if c.name.startswith("Shor"))
    offset, total = 62, 71
    fixed_x = tuple(1 << i for i in range(0, offset, 2))
    fixed_z = tuple(1 << i for i in range(1, offset, 2))
    x = fixed_x + tuple(w << offset for w in code.x)
    z = fixed_z + tuple(w << offset for w in code.z)
    wide = Code("cross-64-bit Shor and fixed qubits", total, x * 3, z * 3)
    result = {}
    for side, opp, same, opp9, same9, same_fixed in (
        ("X", wide.z, wide.x, code.z, code.x, mask(range(0, offset, 2))),
        ("Z", wide.x, wide.z, code.x, code.z, mask(range(1, offset, 2))),
    ):
        logicals, _, d = exact_oracle(9, opp9, same9)
        require(d == 3 and len(opp) > 64, "ineffective wide control")
        def matches(word):
            return (word >> offset in logicals and
                    (word & ((1 << offset) - 1) & ~same_fixed) == 0)
        result[side] = dict(distance=d, caps=[1, 2, 3], search_outcomes=compare(
            binaries, wide, side, opp, same, [1], [1, 2, 3], matches, d))
    return dict(name=wide.name, width=total, periods=[1], exact_method="direct-sum component enumeration",
                syndrome_rows={"X": len(wide.x), "Z": len(wide.z)}, sectors=result)


def run(source_dir):
    source_hash = {}
    entries = []
    with TemporaryDirectory() as temporary:
        binaries = {}
        for name in ENGINES:
            path = source_dir / f"{name}_search.cpp"
            source_hash[path.name] = sha256(path.read_bytes()).hexdigest()
            executable = Path(temporary) / name
            subprocess.run([*shlex.split(os.environ.get("CXX", "c++")), "-std=c++20", "-O2",
                            str(path), "-o", str(executable)], check=True)
            binaries[name] = executable
        for code in fixtures():
            require(max(r.bit_count() for r in (*code.x, *code.z)) <= 6, "unsupported check size")
            require(all((x & z).bit_count() % 2 == 0 for x in code.x for z in code.z),
                    f"{code.name}: input CSS commutation failed")
            periods = [1] if code.period == 1 else [1, code.period]
            sectors = {}
            for side, opp, same in (("X", code.z, code.x), ("Z", code.x, code.z)):
                logicals, stab, d = exact_oracle(code.width, opp, same)
                if code.period > 1:
                    check_action(code, logicals)
                caps = list(range(1, code.width + 1))
                outcomes = compare(binaries, code, side, opp, same, periods, caps,
                                   logicals.__contains__, d)
                weights = [w.bit_count() for w in stab if w]
                sectors[side] = dict(distance=d, nonzero_stabilizers=len(stab) - 1,
                                     lighter_stabilizers=sum(w < d for w in weights) if d else None,
                                     minimum_logicals=sum(w.bit_count() == d for w in logicals),
                                     search_outcomes=outcomes)
            known = {"Steane with redundant rows": (3, 3),
                     "Shor with weight-two stabilizers": (3, 3),
                     "cyclic two-block asymmetric Shor": (3, 2),
                     "cyclic five-block asymmetric Shor": (3, 5),
                     "cyclic full-rank Bell blocks": (None, None),
                     "connected rectangular toric CSS": (2, 2)}
            if code.name in known:
                require(tuple(sectors[side]["distance"] for side in ("X", "Z")) == known[code.name],
                        f"{code.name}: independent oracle failed the known distances")
            if code.name.startswith("Shor"):
                require(sectors["Z"]["lighter_stabilizers"] > 0, "missing a degenerate stabilizer control")
            entries.append(dict(name=code.name, width=code.width, periods=periods,
                                caps=f"all 1 through {code.width}", sectors=sectors))
        entries.append(cross_word_control(binaries))
    outcomes = Counter()
    for entry in entries:
        for side in entry["sectors"].values():
            outcomes.update(side["search_outcomes"])
    return dict(engines_sha256=source_hash, least_index_engine="logical",
                greatest_index_engine="parity", seeded_general_css=609213,
                small_code_oracle="enumerated all binary supports and all stabilizer sums",
                cyclic_orbit_check="both representatives present in every logical-support orbit",
                examples=len(entries), engine_runs=sum(outcomes.values()),
                outcomes=dict(outcomes), controls=entries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, help="directory containing both released *_search.cpp files")
    parser.add_argument("--output", type=Path, default=HERE / "search_controls.json")
    args = parser.parse_args()
    source_dir = args.sources
    if source_dir is None:
        source_dir = HERE if (HERE / "logical_search.cpp").exists() else HERE.parent.parent / "positive" / "release"
    report = run(source_dir)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{report['examples']} controls, {report['engine_runs']} engine runs, "
          f"{report['outcomes']['witness']} validated witnesses and "
          f"{report['outcomes']['exclusion']} validated exclusions.")


if __name__ == "__main__":
    main()
