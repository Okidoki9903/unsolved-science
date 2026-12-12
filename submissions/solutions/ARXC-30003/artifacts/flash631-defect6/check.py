"""Replay the three branches of the defect-six proof. Compile the C files first."""

import ctypes as ct
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import blocks
from graphs20 import cores
from twelve import check_full

I = ct.c_int
IP = ct.POINTER(I)
C = ct.c_ulonglong


def library(name):
    suffix = ".dll" if sys.platform == "win32" else ".so"
    return ct.CDLL(str(HERE / (name + suffix)))


def late_state():
    replay = library("replayf").replay_case
    replay.argtypes = I, ct.POINTER(C)
    replay.restype = I
    counts = []
    for m in range(1, 6):
        out = (C * 3)()
        code = replay(m, out)
        if code or out[2]:
            raise RuntimeError(("late state", m, code, list(out)))
        counts.append(out[0] * out[1])
    if counts != [16, 968, 74536, 7697088, 649132776]:
        raise RuntimeError(("unexpected counts", counts))
    print(
        "Twelve vertices with a late state",
        sum(counts),
        "pairs of letters excluded",
        flush=True,
    )


def partitions():
    run = library("block").run
    run.argtypes = I, IP, I, I, I, IP
    run.restype = I
    expected = {
        "26": 12,
        "35": 25,
        "44": 17,
        "225": 25,
        "234": 65,
        "333": 17,
        "2224": 32,
        "2233": 52,
        "22223": 33,
    }
    totals = [0] * 13
    for key, wanted in expected.items():
        sizes = tuple(map(int, key))
        cases = list(blocks.configs(sizes))
        if len(cases) != wanted or blocks.check_configs(sizes) != wanted:
            raise RuntimeError(("configuration count", key))
        for parts, a, b, t in cases:
            masks = (I * len(parts))(*(sum(1 << x for x in part) for part in parts))
            out = (I * 20)()
            code = run(sum(sizes), masks, a, b, t, out)
            if code:
                raise RuntimeError(("partition", key, a, b, t, code, list(out)))
            totals = [x + y for x, y in zip(totals, out)]
        print("Block sizes", sizes, len(cases), "cases excluded", flush=True)
    print("Partition counters", totals, flush=True)


def core_search():
    lib = library("letters")
    rank_search, layer_search = lib.check_core, lib.check_layers
    for f in rank_search, layer_search:
        f.argtypes = I, IP, IP
        f.restype = I
    counts = Counter()
    reruns = Counter()
    totals = [0] * 6
    other = [0] * 3
    for k, adj, partitioned in cores():
        counts[k, partitioned] += 1
        if partitioned:
            continue
        data = (I * k)(*adj)
        out = (I * 6)()
        code = rank_search(k, data, out)
        if code == -1 and (out[3] >= 35000 or out[5] >= 150000):
            reruns[k] += 1
            code = layer_search(k, data, out)
            other = [x + y for x, y in zip(other, out)]
        else:
            totals = [x + y for x, y in zip(totals, out)]
        if code or out[4]:
            raise RuntimeError(("unresolved core", k, adj, code, list(out)))
        if counts[k, False] % 1000 == 0:
            print(k, counts[k, False], "cores without partition checked", flush=True)
    for k, both in {
        8: (178, 88),
        9: (9384, 7213),
        10: (47255, 31722),
        11: (42918, 16008),
    }.items():
        observed = counts[k, True], counts[k, False]
        if observed != both:
            raise RuntimeError(("unexpected counts", k, observed))
        print(k, "vertices", *observed, "layer searches", reruns[k], flush=True)
    print("Rank search totals", totals)
    print("Layer search totals", other)


def main():
    late_state()
    check_full()
    partitions()
    core_search()
    print("All cases excluded.")


if __name__ == "__main__":
    main()
