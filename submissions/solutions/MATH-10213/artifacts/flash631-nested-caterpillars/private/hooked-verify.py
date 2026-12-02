"""Verify scheduled and finite hooked private-pendant graphs with integer labels."""

import argparse
from collections import Counter
import json
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
SOURCE = run_path(str(HERE / "hooked-recipes.py"))
EXACT = run_path(str(HERE / "odd-verify.py"))


def data_for(residue, m, alternative=False):
    if residue == 2:
        return SOURCE["okeefe_even" if alternative else "hilton"](m)
    return SOURCE["okeefe"](m)


def verify_pairs(n, data):
    assert len(data) == n
    assert sorted(g for _, g, _ in data) == list(range(1, n + 1))
    labels = sorted(a for width, gap, _ in data for a in (width - n - gap, width - n))
    assert labels == [*range(1, 2 * n), 2 * n + 1]


def literal_schedule(data, trials):
    counts = Counter()
    for part in data:
        residue, first, period = [part[k] for k in ("residue", "first", "period")]
        for t in trials:
            m = first + t * period
            n = 4 * m + (2 if residue == 2 else -1)
            covered = set()
            for parity, lo, a, hi, b, removal, c, flags, rev, shape in part["sections"]:
                assert (lo + a * t) % 2 == parity
                alternative = residue == 2 and len(flags) == 5
                if alternative:
                    tags = ("A", "C", "E", "F", "late")
                elif residue == 2:
                    tags = ("A", "C", "F", "late")
                else:
                    tags = ("A", "H", "F", "C", "late")
                pairing = data_for(residue, m, alternative)
                verify_pairs(n, pairing)
                info = SOURCE["layout"](n, pairing, removal + c * t, dict(zip(tags, flags, strict=True)))
                w, d, rows, _, _ = info
                for site in range(lo + a * t, hi + b * t + 1, 2):
                    i = n - 2 - site if rev else site
                    tip, others = list(SOURCE["placements"](*rows[i], w, d))[shape]
                    hit = SOURCE["attach"](n, info, i, tip, others)
                    if hit is None:
                        raise RuntimeError((residue, m, site, t, rev, shape))
                    EXACT["verify"](n, *hit, i)
                    covered.add(site)
                    counts[residue] += 1
            holes = {a + b * t for a, b in part.get("holes", [])}
            assert covered | holes == set(range(n // 2)) and not covered & holes
    return dict(counts)


def finite(n):
    m, residue = divmod(n, 4)
    if residue == 3:
        m += 1
    if residue == 2 and m < 3:
        pairs = (
            ((1, 2), (3, 5)),
            ((1, 7), (2, 3), (4, 9), (5, 8), (6, 10), (11, 13)),
            ((1, 11), (2, 10), (3, 12), (4, 8), (5, 7), (6, 13), (9, 14),
             (15, 21), (16, 19), (17, 18)),
        )[m]
        pairing = sorted(((n + q, q - p, "free") for p, q in pairs), reverse=True)
    elif residue == 3 and m == 1:
        pairing = [(10, 2, "free"), (7, 3, "free"), (6, 1, "free")]
    else:
        pairing = data_for(residue, m)
    verify_pairs(n, pairing)
    gaps = [(w, g) for w, g, _ in pairing]
    # The template already checks each witness before it removes the site.
    if m >= 10:
        _, remainder = SOURCE["probe"](m, residue)
        missing = set(remainder)
    else:
        missing = set(range(n // 2))
    for removed in range(n - 1, -1, -1):
        if not missing:
            break
        core = gaps[:removed] + gaps[removed + 1:]
        for right_first in (True, False):
            for shift in range(3 * n + 2 - core[0][0]):
                info = EXACT["matching_frame"](n, core, right_first, shift)
                if info is None:
                    continue
                for site in tuple(missing):
                    if any(EXACT["at_site"](n, info, gaps[removed], k) is not None
                           for k in {site, n - 2 - site}):
                        missing.remove(site)
    return sorted(missing)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path, nargs="?", default=HERE / "hooked-schedule.json")
    parser.add_argument("--finite-through", type=int)
    parser.add_argument("--trials", type=int, nargs="+", default=[0, 1, 3])
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    if args.finite_through is not None:
        counts, missed = Counter(), {}
        for n in range(2, args.finite_through + 1):
            if n % 4 not in (2, 3):
                continue
            if holes := finite(n):
                missed[n] = holes
            counts[n % 4] += n // 2 - len(holes)
        print(json.dumps({"finiteThrough": args.finite_through, "verifiedByResidue": counts,
                          "unresolved": missed}, sort_keys=True))
        if missed:
            raise SystemExit("At least one finite site remains unresolved")
    else:
        print(json.dumps({"trials": args.trials, "verifiedByResidue":
                         literal_schedule(json.loads(args.table.read_text(encoding="utf-8")),
                                          args.trials)}, sort_keys=True))


if __name__ == "__main__":
    main()
