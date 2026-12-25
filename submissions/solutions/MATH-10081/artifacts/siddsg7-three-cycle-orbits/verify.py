#!/usr/bin/env python3
"""Cross-check cyclic triangle-orbit exclusions with two exact searches."""

from collections import Counter
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def component_lists(n):
    """Connected components of a weighted deficit graph with row sums at most two."""
    options = [(1, "isolated")]
    options += [(k, "path") for k in range(2, n + 1)]
    options += [(k, "cycle") for k in range(3, n + 1)]
    options += [(2, "double edge")]

    def partitions(left, minimum):
        if left == 0:
            yield ()
        for index in range(minimum, len(options)):
            size, kind = options[index]
            if size <= left:
                for suffix in partitions(left - size, index):
                    yield ((size, kind),) + suffix

    for components in partitions(n, 0):
        edges = []
        start = 0
        for size, kind in components:
            if kind in ("path", "cycle"):
                edges += [(start + j, start + j + 1, 1) for j in range(size - 1)]
                if kind == "cycle":
                    edges.append((start, start + size - 1, 1))
            if kind == "double edge":
                edges.append((start, start + 1, 2))
            start += size
        yield components, edges


def run_case(binaries, n, components, edges):
    args = [str(n)] + [str(part) for edge in edges for part in edge]
    first, second = [
        subprocess.check_output([str(path), *args], text=True).splitlines()
        for path in binaries
    ]
    witnesses, alternate = first[:-1], second[:-1]
    assert witnesses == alternate
    counts = first[-1].split()
    assert counts[0] == "attempted" and counts[n + 1] == "valid"
    assert counts[-2] == "four-set-exclusions"
    passed = int(counts[2*n + 1])
    assert passed == len(witnesses) == int(second[-1].split()[-1])
    return {
        "components": components,
        "deficit_edges": edges,
        "walk_search_proposals": list(map(int, counts[1:n+1])),
        "walk_search_survivors": list(map(int, counts[n+2:2*n+2])),
        "survivors": passed,
        "witnesses_excluding_zero_or_one_orbit_attachment": int(counts[-1]),
        "first_survivor": [int(x) for x in witnesses[0].split()[1:]] if witnesses else None,
    }


def main():
    compiler = shutil.which("c++")
    if compiler is None:
        raise SystemExit("A C++17 compiler selected by c++ is required")
    with tempfile.TemporaryDirectory(prefix="ramsey-orbits-") as scratch:
        binaries = [Path(scratch) / label for label in ("clique_search", "five_set_search")]
        for binary in binaries:
            subprocess.run([
                compiler, "-O3", "-std=c++17", "-Wall", "-Wextra", "-pedantic",
                str(HERE / f"{binary.name}.cpp"), "-o", str(binary),
            ], check=True)

        control = run_case(binaries, 6, ((1, "isolated"),) * 6, [])
        assert control["survivors"] == 30
        seven = [
            run_case(binaries, 7, components, edges)
            for components, edges in component_lists(7)
            if sum(deficit for _, _, deficit in edges) <= 2
        ]
        assert len(seven) == 5 and not any(x["survivors"] for x in seven)
        eight = [
            run_case(binaries, 8, components, edges)
            for components, edges in component_lists(8)
        ]
        assert len(eight) == 75
        matching = [x for x in eight if all(size <= 2 and kind != "double edge"
                                            for size, kind in x["components"])]
        assert len(matching) == 5 and sum(x["survivors"] for x in matching) == 24
        total = sum(x["survivors"] for x in eight)
        assert total == 221819
        assert sum(x["witnesses_excluding_zero_or_one_orbit_attachment"] for x in eight) == total

        output = {
            "six_orbit_control": control,
            "seven_orbits_total_deficit_at_most_two": seven,
            "eight_orbits_deficit_degree_at_most_two": eight,
            "eight_orbit_phase_witnesses": total,
            "eight_orbit_phase_witnesses_when_deficit_graph_is_a_matching": 24,
        }
        print(json.dumps(output, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    main()
