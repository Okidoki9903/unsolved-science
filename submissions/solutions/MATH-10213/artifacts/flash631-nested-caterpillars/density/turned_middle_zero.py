"""Turn the width 10m+1 triangle into a width 8m+2 interval at order 4m."""
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path


base = run_path(str(Path(__file__).with_name("path_density.py")))


def place(m, word):
    center = 2*m-1
    word = base["orient"](word, center-1, "L")
    if word[center-2] != "L":
        raise ValueError("the two moves preceding the center must agree")
    rows = base["ordinary_rows"](m, 0)
    middle = rows.pop(center-1)
    width, gap, _ = middle
    rows.insert(center, (width-gap, gap, "turned"))
    visits = base["frame"](rows, word)
    first_after_jump = visits[center][0]
    graph = []
    for i, (left, right, gap, kind) in enumerate(visits):
        if kind == "turned":
            tip = left-gap
        elif kind == "early":
            tip = left+gap if left+gap < first_after_jump else right-gap
        elif kind == "unit":
            tip = left+1 if word[i] == "L" else right-1
        elif kind == "large":
            tip = right-gap
        else:
            tip = left+gap
        graph.append((left, right, tip))
    return graph


def regular(word, m):
    height = low = high = 0
    for move in word:
        height += 1 if move == "L" else -1
        low, high = min(low, height), max(high, height)
    return 20*(high-low) <= m


if __name__ == "__main__":
    rng = Random(300321)
    for m in (3, 4, 18, 35, 101, 400, 557, 800):
        center = 2*m-1
        if m <= 4:
            words = ("".join(x[:center-2])+"LL"+"".join(x[center-2:])
                     for x in product("LR", repeat=4*m-3))
        else:
            words = []
            for j in range(196):
                w = (rng.choices("LR", k=4*m-1) if j%2 else
                     list("".join(rng.choice(("LR", "RL")) for _ in range(2*m)))[:-1])
                w[center-2:center] = "LL"
                words.append("".join(w))
        n_pass = n_fail = n_regular = 0
        for w in words:
            claimed = m >= 400 and regular(w, m)
            try:
                base["audit"](place(m,w), w)
            except ValueError:
                if claimed:
                    raise
                n_fail += 1
            else:
                n_pass += 1
                n_regular += int(claimed)
        print(m, n_pass, n_fail, n_regular)
