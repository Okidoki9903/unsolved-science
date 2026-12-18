"""Single-segment repair with no time limit, resumable.

  python unlimited_search.py RECORDS_FOLDER LOG.jsonl
Runs w = 75, 90, 105, ... and for each w the snakes sn9..sn13. Every solved window is
appended to the log; a new run skips the windows already logged as OPTIMAL. It stops only
if a snake gets longer or the process is interrupted.
"""
import glob
import itertools
import json
import multiprocessing as mp
import os
import sys
import time

import window_repair
from cpsat_model import read_snake

PROCESSES, THREADS = 2, 8


def init_process():
    window_repair.WINDOW_TIME_LIMIT, window_repair.THREADS = None, THREADS


def run_task(task):
    filename, w, kind, i = task
    window_repair.init_worker(filename, w)
    t0 = time.time()
    _, _, status, size, longer = window_repair.solve_window((kind, i))
    return task, status, size, longer, time.time() - t0


def main():
    folder, log_path = sys.argv[1], sys.argv[2]
    files = sorted(glob.glob(os.path.join(folder, "sn*.txt")), key=lambda r: read_snake(r)[0])
    solved = set()
    if os.path.exists(log_path):
        with open(log_path) as f:
            for line in f:
                r = json.loads(line)
                if r["status"] == "OPTIMAL":
                    solved.add((r["n"], r["window"], r["kind"], r["start"]))
    with mp.Pool(PROCESSES, initializer=init_process) as pool, open(log_path, "a") as log:
        for w in itertools.count(75, 15):
            for filename in files:
                n, snake = read_snake(filename)
                if w >= len(snake) - 1:
                    continue
                windows = [("head", 0), ("tail", 0)] + [("middle", i) for i in range(len(snake) - w)]
                tasks = [(filename, w, k, i) for k, i in windows if (n, w, k, i) not in solved]
                t0, slowest = time.time(), 0.0
                for (_, _, kind, i), status, size, longer, seconds in pool.imap_unordered(run_task, tasks):
                    slowest = max(slowest, seconds)
                    log.write(json.dumps({"n": n, "window": w, "kind": kind, "start": i, "status": status,
                                          "vertices": size, "seconds": round(seconds, 2)}) + "\n")
                    log.flush()
                    if longer:
                        target = f"{filename}.improved_{len(longer)-1}"
                        with open(target, "w") as f:
                            f.write(f"{n}\n{' '.join(map(str, longer))}\n")
                        print(f"IMPROVEMENT n={n}: {len(snake)-1} -> {len(longer)-1} in {target}", flush=True)
                        return
                print(f"done n={n} w={w}: {len(windows)} windows, no improvement, "
                      f"{time.time()-t0:.0f}s, slowest {slowest:.0f}s", flush=True)


if __name__ == "__main__":
    main()
