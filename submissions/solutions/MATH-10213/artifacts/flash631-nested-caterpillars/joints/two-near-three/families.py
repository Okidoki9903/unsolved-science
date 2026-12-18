"""The elementary late-half, end and coincident-joint constructions."""

from pathlib import Path
from runpy import run_path


SCAN = run_path(str(Path(__file__).with_name("scan.py")))


def correction(a, b):
    first, second = a + 1, b + 2
    return 0 if (second - first) % 2 == 0 else (1 if first % 2 == 0 else -1)


def late(s, a, b):
    if s < 6 or not 2 * s - 1 <= a <= b <= 4 * s - 6:
        raise ValueError("sites outside the late portion")
    delta = correction(a, b)
    use_c = delta < 0 and s % 3 != 1
    removed = 4 * s - 2 if use_c else 2 * s
    rows = [data[:2] for j, data in enumerate(SCAN["OKEEFE"](s)) if j != removed]
    word = SCAN["words"](s, a, b)[0]
    frame = SCAN["frames"](rows, word)
    output = []
    for i, (l, r, g) in enumerate(frame):
        if i in (0, 2 * s - 1) or use_c and i == 2 * s:
            tip = r - g
        elif i < 2 * s - 1 and (l + g > 3 * s - 1 - use_c or not use_c and l + g == 2 * s + delta):
            tip = r - g
        else:
            tip = l + g
        output.append((l, r, tip))
    output.append((4 * s - 1, 4 * s, 9 * s - 1) if use_c else
                  (2 * s + delta, 4 * s - 1 + delta, 10 * s - 2 + delta))
    return output


def ends(s):
    if s < 6:
        raise ValueError("use s at least six")
    rows = [(0, 2 * s - 1, 8 * s - 2), (0, 4 * s - 1, 12 * s - 2)]
    for i in range(1, 2 * s - 1):
        l = i // 2
        r = l + 12 * s - 3 - i
        g = 4 * s - 2 - 2 * i
        x = l + g
        rows.append((l, r, x if x <= 3 * s - 1 and x != 2 * s - 1 else r - g))
    rows.append((s - 1, 7 * s - 1, 11 * s - 3))
    for j in range(1, 2 * s - 2):
        l = 3 * s + (j - 1) // 2
        r = 11 * s - 3 - j // 2
        g = 4 * s - 1 - 2 * j - 2 * (j >= s)
        rows.append((l, r, r - g if l + g in (5 * s - 1, 5 * s) else l + g))
    rows.append((5 * s - 1, 5 * s, 10 * s - 1))
    return rows


def end_same(s):
    rows = [(0, 8 * s - 1, 12 * s - 2)]
    for i in range(1, 2 * s - 1):
        l = i // 2
        r = l + 12 * s - 3 - i
        g = 4 * s - 2 - 2 * i
        x = l + g
        rows.append((l, r, x if x <= 3 * s - 1 and x != 2 * s + 1 else r - g))
    rows.append((s - 1, 7 * s - 1, 11 * s - 3))
    for j in range(1, 2 * s - 2):
        l = 3 * s + (j - 1) // 2
        r = 11 * s - 3 - j // 2
        g = 4 * s - 1 - 2 * j - 2 * (j >= s)
        rows.append((l, r, r - g if l + g == 5 * s - 1 else l + g))
    rows.extend(((2 * s + 1, 4 * s, 10 * s - 1), (5 * s - 1, 10 * s - 2, 10 * s - 1)))
    return rows


def center_same(s):
    rows = [(0, 4 * s - 1, 12 * s - 2)]
    for i in range(1, 2 * s - 1):
        l = i // 2
        r = l + 12 * s - 3 - i
        g = 4 * s - 2 - 2 * i
        x = l + g
        valid = x > 2 * s - 3 and (s % 3 == 1 or x != 3 * s - 2)
        rows.append((l, r, x if valid else r - g))
    rows.extend(((s - 1, 5 * s - 3, 11 * s - 3), (s - 1, 7 * s - 2, 9 * s - 3)))
    for j in range(1, 2 * s - 2):
        l = s - 1 + j // 2
        r = 9 * s - 4 - (j - 1) // 2
        g = 4 * s - 1 - 2 * j - 2 * (j >= s)
        use_left = r - g == 7 * s - 2 or s % 3 == 1 and j == 2 * s - 4
        rows.append((l, r, l + g if use_left else r - g))
    rows.append((3 * s - 5, 8 * s - 6, 8 * s - 5) if s % 3 == 1 else
                (3 * s - 2, 8 * s - 3, 8 * s - 2))
    return rows
