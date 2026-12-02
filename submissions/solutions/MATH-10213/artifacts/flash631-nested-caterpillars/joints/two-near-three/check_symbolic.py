"""Compare failed symbolic recipes against directly constructed interval labels."""

from pathlib import Path
from random import Random
from runpy import run_path

import z3


HERE = Path(__file__).resolve().parent
F = run_path(str(HERE / "flexible.py"))
P = run_path(str(HERE / "arithmetic.py"))


def main():
    rng = Random(95013)
    tested = same = 0
    for s in (8, 9, 10, 11, 12, 20, 29, 30):
        for trial in range(7):
            a, b = sorted(rng.choices(range(4 * s - 4), k=2))
            if trial == 6:
                b = a
            for reverse in (0, 1):
                words = F["SCAN"]["words"](s, a, b)
                word = words[min(reverse, len(words) - 1)]
                for mode, cap in (("O", None), ("C", (0, trial % 6)), ("F", (1, trial % 6))):
                    flags = "".join(rng.choices("01", k=5))
                    positive = any(key == cap for key, _ in F["choices"](s, word, mode, flags))
                    geometry = P["LAYOUT"](z3.IntVal(s), z3.IntVal(a + 1), z3.IntVal(b + 2),
                                           reverse, "full" if mode == "O" else mode, flags)
                    solver = z3.SolverFor("QF_LIA")
                    solver.set(threads=1, timeout=2000)
                    solver.add(z3.simplify(P["fails"](geometry, cap, "check")))
                    status = solver.check()
                    if status != (z3.unsat if positive else z3.sat):
                        raise ValueError((s, a, b, reverse, mode, flags, cap, positive, status))
                    tested += 1
                    same += a == b
    print(f"{tested} symbolic/literal comparisons, {same} for coincident joints")


if __name__ == "__main__":
    main()
