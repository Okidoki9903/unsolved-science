"""Exact single-segment repair of record snakes.

  python window_repair.py extract PAGE_HTML FOLDER     extract and check snakes sn9..sn13
  python window_repair.py pass FILE W BUDGET_S OUT.json
Every window of W edges (and both ends with W edges) is solved once.
"""
import json
import multiprocessing as mp
import re
import sys
import time

from ortools.sat.python import cp_model

from cpsat_model import DUMMY, build_model, extract_path, read_snake
from snake_check import check

WINDOW_TIME_LIMIT = 60  # seconds per window; None = no limit
THREADS = 1


def extract_records(page, folder):
    text = open(page, encoding="utf-8", errors="replace").read()
    for n in range(9, 14):
        m = re.search(r'id:\s*"sn%d"\s*,\s*ref:\s*"([^"]*)"\s*,\s*ts:\s*((?:"[^"]*"[\s+]*)+)' % n, text)
        transitions = "".join(re.findall(r'"([^"]*)"', m.group(2)))
        digits = "".join(c for c in transitions if c in "0123456789abcdef")  # the rest only groups
        v = [0]
        for c in digits:
            d = int(c, 16)
            assert d < n
            v.append(v[-1] ^ (1 << d))
        error = check(n, v)
        print(f"n={n} ref={m.group(1)} length={len(v)-1} " + ("VALID" if error is None else error))
        if error is None:
            with open(f"{folder}/sn{n}_{len(v)-1}.txt", "w") as f:
                f.write(f"{n}\n{' '.join(map(str, v))}\n")


def init_worker(filename, w):
    global N, SNAKE, W
    N, SNAKE = read_snake(filename)
    W = w


def solve_window(task):
    """task = (kind, start) with kind 'head', 'tail' or 'middle'."""
    kind, i = task
    L = len(SNAKE)
    if kind == "middle":  # both end vertices of the window stay
        outside, a, b = SNAKE[:i] + SNAKE[i + W + 1:], SNAKE[i], SNAKE[i + W]
    elif kind == "head":  # the first end of the snake is free
        outside, a, b = SNAKE[W + 1:], None, SNAKE[W]
    else:
        outside, a, b = SNAKE[:L - W - 1], SNAKE[L - W - 1], None
    occupied = set(outside)
    forbidden = occupied | {v ^ (1 << k) for v in outside for k in range(N)}
    root = a if a is not None else b
    reachable, stack = {root}, [root]
    while stack:  # only free vertices connected to a fixed end can be used
        v = stack.pop()
        for k in range(N):
            u = v ^ (1 << k)
            if u not in reachable and (u == a or u == b or u not in forbidden):
                reachable.add(u)
                stack.append(u)
    m, x, arc = build_model(N, sorted(reachable))
    if a is not None:
        m.Add(arc[DUMMY, a] == 1)
    if b is not None:
        m.Add(arc[b, DUMMY] == 1)
    current = set(SNAKE)
    for v in x:
        m.AddHint(x[v], v in current)
    m.Maximize(sum(x.values()))
    solver = cp_model.CpSolver()
    if WINDOW_TIME_LIMIT:
        solver.parameters.max_time_in_seconds = WINDOW_TIME_LIMIT
    solver.parameters.num_workers = THREADS
    status = solver.Solve(m)
    longer = None
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        segment = extract_path(solver, arc)
        if len(segment) - 1 > W:
            if kind == "middle":
                longer = SNAKE[:i] + segment + SNAKE[i + W + 1:]
            elif kind == "head":
                longer = segment + SNAKE[W + 1:]
            else:
                longer = SNAKE[:L - W - 1] + segment
            assert check(N, longer) is None and len(longer) > L
    return kind, i, solver.StatusName(status), len(reachable), longer


def run_pass(filename, w, budget, output):
    n, snake = read_snake(filename)
    tasks = [("head", 0), ("tail", 0)] + [("middle", i) for i in range(len(snake) - w)]
    # scattered order: if the budget runs out, the sample still covers the whole snake
    tasks = tasks[:2] + sorted(tasks[2:], key=lambda t: (t[1] * 2654435761) % (1 << 32))
    t0, statuses, done, vertices, improved = time.time(), {}, 0, 0, None
    with mp.Pool(14, initializer=init_worker, initargs=(filename, w)) as pool:
        for kind, i, status, size, longer in pool.imap_unordered(solve_window, tasks):
            done += 1
            vertices += size
            statuses[status] = statuses.get(status, 0) + 1
            if longer:
                improved = len(longer) - 1
                with open(f"{output}.improved_{improved}.txt", "w") as f:
                    f.write(f"{n}\n{' '.join(map(str, longer))}\n")
                print(f"IMPROVEMENT n={n}: {len(snake)-1} -> {improved} ({kind} {i})", flush=True)
                break
            if time.time() - t0 > budget:
                break
    result = {"n": n, "length": len(snake) - 1, "window": w, "tasks": len(tasks), "done": done,
              "statuses": statuses, "mean_model_vertices": round(vertices / max(1, done), 1),
              "improved": improved, "seconds": round(time.time() - t0)}
    print(json.dumps(result), flush=True)
    with open(output, "w") as f:
        json.dump(result, f)


if __name__ == "__main__":
    if sys.argv[1] == "extract":
        extract_records(sys.argv[2], sys.argv[3])
    else:
        run_pass(sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), sys.argv[5])
