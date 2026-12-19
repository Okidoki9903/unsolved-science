"""D(13) modulo 9, with explicit index-three kernels and smaller controls."""

import subprocess
from itertools import product
from tempfile import TemporaryDirectory

from groups import jobs, reorder
from reproduce import compile_program, encode


def character(g, h):
    def valid(p, c):
        return (
            c[0] * sum(p[i] % 3 for i in (0, 3, 6))
            + c[1] * (p[0] // 3)
            + c[2] * (p[9] - 9)
        ) % 3 == 0

    chars = [
        c
        for c in product(range(3), repeat=3)
        if c != (0, 0, 0) and all(valid(g.el[x], c) for x in h)
    ]
    if h == g.whole:
        assert not chars
        return "000"
    assert len(chars) == 2
    return "".join(map(str, min(chars)))


def tiny(s):
    def rep(x):
        return min(x, x[1:] + x[:1], x[2:] + x[:2])

    p = sorted({rep(x) for x in product(range(s), repeat=3)})
    q = []
    for i, x in enumerate(p):
        pred = {
            p.index(rep(x[:j] + (v - 1,) + x[j + 1 :])) for j, v in enumerate(x) if v
        }
        for a in range(16):
            row = [16 * j + a for j in pred] + [
                16 * i + (a ^ b) for b in (1, 2, 4, 8) if a & b
            ]
            q.append((sum(x) + a.bit_count(), sorted(row)))
    return q


def run(wd, full):
    counts = {}
    inputs = []
    for key, mult, above, g, h in jobs(13, 3, 1):
        tag = character(g, h)
        assert mult == 1 and (not above if tag == "000" else above == {"13.3.0.0": 1})
        if tag == "000" or tag[0] == "1":
            inputs.append(encode(tag, reorder(g, h, "rev")))
    for s in [2, 3]:
        inputs.append(encode("side" + str(s), tiny(s)))
    count = compile_program("count", wd)
    data = subprocess.check_output(
        [count, "23", "0", "200000000"], input="".join(inputs), text=True
    )
    for line in data.splitlines():
        tag, _, v, *_ = line.split()
        assert tag not in counts
        counts[tag] = int(v)
    assert counts.pop("side2") == 2068224 and counts.pop("side3") == 27215869636620
    assert counts == {
        "000": 1054766238025,
        "100": 30437582680323340,
        "101": 276303985697008,
        "102": 276303985697008,
        "110": 149911003385881,
        "120": 149911003385881,
        "111": 21526063293829,
        "112": 21526063293829,
        "121": 21526063293829,
        "122": 21526063293829,
    }
    for side, value in [(2, 2068224), (3, 27215869636620), (4, 4)]:
        if side == 4 and not full:
            continue
        four = compile_program("four", wd, ["-pthread", f"-DSIDE={side}"])
        result = subprocess.check_output([four], text=True)
        assert int(result.split()[-1]) == value % 9
    if full:
        mod = compile_program("mod9", wd, ["-pthread"])
        for args in [[], ["mixed"]]:
            assert int(subprocess.check_output([mod, *args], text=True)) == 7
    else:
        print(
            "Using recorded residues for 001, 010, 011 and 012. Use --full to recompute."
        )
    counts.update({"001": 4, "010": 7, "011": 7, "012": 7})
    base = counts.pop("000")
    assert len(counts) == 13 and all((v - base) % 3 == 0 for v in counts.values())
    r = (base + sum(v - base for v in counts.values())) % 9
    assert r == 7
    print(f"D(13) ≡ {r} (mod 9)")
    print("With D(13) ≡ 2 (mod 4) this gives D(13) ≡ 34 (mod 36).")


if __name__ == "__main__":
    import argparse

    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as wd:
        run(wd, args.full)
