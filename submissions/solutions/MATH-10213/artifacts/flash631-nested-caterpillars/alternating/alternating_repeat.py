"""A shared terminal vertex at order 4m, with both end joints decorated."""
from pathlib import Path
from runpy import run_path
from random import Random

root = Path(__file__).resolve().parent
prior = run_path(str(root / "alternating_zero.py"))
audit = prior["support"]["audit"]


def repeated(m, word):
    if not (m >= 3 and len(word) == 4*m-1 and "RR" not in word
            and word.startswith("LL") and word.endswith("LL") and word[2*m-1] == "R"):
        raise ValueError("use the shared cap on a repeated end with an isolated R center")
    rows = prior["original"](m, word)[:-1]
    last = rows[-1][1]
    low = last - 5*m - 1
    used = {p: i for i, (_, _, p) in enumerate(rows)}
    j = used.get(low)
    steps = 0
    if j is not None:
        if j <= 2*m+1:
            raise ValueError("cap low hit outside the late stream")
        left, right, p = rows[j]
        high = right - (p-left)
        k = used.get(high)
        if k is not None and k != 2*m+1:
            return None, "early collision"
        rows[j] = (left, right, high)
        steps = 1
        if k is not None:
            left, right, _ = rows[k]
            new = left + 2*m-1
            h = used.get(new)
            rows[k] = (left, right, new)
            steps = 2
            if h is not None:
                if h <= j:
                    raise ValueError("second collision outside the later stream")
                left, right, p = rows[h]
                rows[h] = (left, right, right - (p-left))
                steps = 3
    return rows + [(last, last-1, low)], steps


def literal(m, word):
    result, steps = repeated(m, word)
    if result is not None:
        audit(result, word)
    return steps


def probable(m, word):
    tail = word[2*m+1:-1]
    count = 0
    for j, letter in enumerate(tail, start=1):
        count += letter == "R"
        if 100*count > 28*j+m:
            return False
    return 54*m <= 100*count <= 57*m and m >= 100


def test():
    audit([(0,24,3), (1,24,2), (4,24,20), (5,24,18),
           (5,23,12), (6,23,14), (8,23,13), (9,23,11)], "LLLRLLL")
    stats = {}
    protected = 0
    for m in range(3, 7):
        for word in prior["short"]["words"](4*m-1):
            if not (word.startswith("LL") and word.endswith("LL") and word[2*m-1] == "R"):
                continue
            steps = literal(m, word)
            stats[steps] = stats.get(steps, 0)+1
            if word.count("R") <= m:
                if steps == "early collision" and literal(m, word[::-1]) == "early collision":
                    raise ValueError("few-joint guarantee failed")
                protected += 1
    print("exhaustive", stats, "covered under few-joint bound", protected)
    rng = Random(412)
    larger = {}
    typical = 0
    for m in (8, 25, 100, 200, 400):
        for rate in (0, 0.1, 0.28, 0.382, 0.5, 0.74, 0.92):
            for _ in range(16):
                letters = []
                for i in range(4*m-1):
                    if i == 2*m-1:
                        letter = "R"
                    elif i in (0, 1, 2*m-2, 2*m, 4*m-3, 4*m-2):
                        letter = "L"
                    else:
                        letter = "R" if letters[-1] == "L" and rng.random() < rate else "L"
                    letters.append(letter)
                word = "".join(letters)
                steps = literal(m, word)
                larger[steps] = larger.get(steps, 0)+1
                if probable(m, word):
                    if steps == "early collision":
                        raise ValueError("typical-tail guarantee failed")
                    typical += 1
                if word.count("R") <= m and steps == "early collision":
                    if literal(m, word[::-1]) == "early collision":
                        raise ValueError("large few-joint guarantee failed")
    print("larger", larger, "typical-tail controls", typical)
    balanced = {}
    for m in (120, 180, 240, 360):
        for phase in range(29):
            letters = ["R" if (8*(i+1)+phase)//29 > (8*i+phase)//29 else "L"
                       for i in range(4*m-1)]
            for i in (0, 1, 2*m-2, 2*m, 4*m-3, 4*m-2):
                letters[i] = "L"
            letters[2*m-1] = "R"
            word = "".join(letters)
            if not probable(m, word):
                raise ValueError("unbalanced control")
            steps = literal(m, word)
            if steps == "early collision":
                raise ValueError("balanced control failed")
            balanced[steps] = balanced.get(steps, 0)+1
    print("balanced controls", balanced)


if __name__ == "__main__":
    test()
