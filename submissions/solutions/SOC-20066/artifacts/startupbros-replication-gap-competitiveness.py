"""Independent re-check of SOC-20066 (constant-gap SRPT competitiveness). Standard library only.

Written from the statement and proof formulas, not from the merged script:
  1. every constant in the proof's chain is recomputed from the model parameters at each
     integer B in 1..3000 (no closed forms for the slopes), and the witness size for a target
     ratio is recomputed by a different route;
  2. an event-driven simulation of the proof's admissible policy (shorts first, long jobs in
     unit chunks, one unit of overhead on interrupting a long with shorts waiting) estimates the
     mean response time for several B and compares it with the claimed bound 20885/8064 < 3;
  3. an event-driven simulation of gap-SRPT for a grid of gaps p > 1 compares its mean response
     time with the claimed lower bound 9B/544.
Results are written next to this file.
"""
import json
import pathlib
import random
from fractions import Fraction as F

S = F(1, 32)
LAM_S = F(4)


def chain(B):
    lam_l = F(1, 4 * B)
    rho = LAM_S * S + lam_l * B
    assert rho == F(3, 8)
    # necessary-overhead step: 3/8 + 4*lam_l*(B-h) <= 1  =>  h >= B - (1-rho)/(4*lam_l)
    h_min = B - (1 - rho) / (LAM_S * lam_l)
    assert h_min == F(3, 8) * B
    lower_short = lam_l * h_min ** 2 / 2
    share_short = LAM_S / (LAM_S + lam_l)
    lower_mean = share_short * lower_short
    assert lower_mean >= F(9, 544) * B
    # admissible policy: ordinary M/G/1 with sizes s and 2B
    rho2 = LAM_S * S + lam_l * 2 * B
    assert rho2 == F(5, 8)
    EV = (LAM_S * S ** 2 + lam_l * (2 * B) ** 2) / (2 * (1 - rho2))
    assert EV == F(4, 3) * (B + F(1, 256))
    ET_long = (EV + 2 * B) / (1 - rho2)
    assert ET_long == F(80, 9) * B + F(1, 72)
    ET_short = 2 + S + LAM_S * S ** 2 / (2 * (1 - LAM_S * S))
    assert ET_short == F(911, 448)
    upper_mean = (LAM_S * ET_short + lam_l * ET_long) / (LAM_S + lam_l)
    assert upper_mean <= F(20885, 8064)
    assert upper_mean < 3
    return lower_mean, upper_mean


def witness(target):
    # smallest B with (9B/544)/3 > target, via an exact integer comparison
    B = 1
    lo, hi = 1, 10 ** 9
    while lo < hi:
        mid = (lo + hi) // 2
        if F(9 * mid, 544) / 3 > target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def arrivals(rng, horizon, lam_l):
    ev = []
    t = 0.0
    while True:
        t += rng.expovariate(4.0)
        if t > horizon:
            break
        ev.append((t, "s"))
    t = 0.0
    while True:
        t += rng.expovariate(lam_l)
        if t > horizon:
            break
        ev.append((t, "l"))
    ev.sort()
    return ev


def sim_policy(B, horizon, seed):
    rng = random.Random(seed)
    ev = arrivals(rng, horizon, 1.0 / (4 * B))
    i = 0
    n = len(ev)
    shorts, longs = [], []  # arrival times; longs: [arrival, done_units]
    t = 0.0
    total, count = 0.0, 0
    s = 1 / 32

    def admit(upto):
        nonlocal i
        while i < n and ev[i][0] <= upto:
            if ev[i][1] == "s":
                shorts.append(ev[i][0])
            else:
                longs.append([ev[i][0], 0])
            i += 1

    sh = 0  # head index into shorts
    while True:
        admit(t)
        if sh < len(shorts):
            a = shorts[sh]
            sh += 1
            t += s
            total += t - a
            count += 1
        elif longs:
            job = longs[0]
            t += 1.0
            job[1] += 1
            admit(t)
            if job[1] >= B:
                total += t - job[0]
                count += 1
                longs.pop(0)
            elif sh < len(shorts):
                t += 1.0  # interruption overhead
        else:
            if i >= n:
                break
            t = ev[i][0]
        if t > horizon * 1.5 and i >= n and sh >= len(shorts) and not longs:
            break
    return total / count, count


def sim_gap_srpt(B, p, horizon, seed):
    """Preempt-resume SRPT with gap p; interrupting an unfinished job costs 1 time unit of dead time."""
    rng = random.Random(seed)
    ev = arrivals(rng, horizon, 1.0 / (4 * B))
    i, n = 0, len(ev)
    jobs = []  # [arrival, remaining]
    t = 0.0
    total, count = 0.0, 0
    cur = None
    while i < n or jobs or cur is not None:
        if cur is None:
            # dispatch least remaining (free)
            if not jobs:
                t = max(t, ev[i][0])
                while i < n and ev[i][0] <= t:
                    jobs.append([ev[i][0], (1 / 32) if ev[i][1] == "s" else float(B)])
                    i += 1
            if not jobs:
                continue
            jobs.sort(key=lambda j: j[1])
            cur = jobs.pop(0)
        # run cur until completion or an arrival that triggers an interruption
        finish = t + cur[1]
        nxt = ev[i][0] if i < n else float("inf")
        if nxt >= finish:
            t = finish
            total += t - cur[0]
            count += 1
            cur = None
            while i < n and ev[i][0] <= t:
                jobs.append([ev[i][0], (1 / 32) if ev[i][1] == "s" else float(B)])
                i += 1
            continue
        cur[1] -= nxt - t
        t = nxt
        newj = [ev[i][0], (1 / 32) if ev[i][1] == "s" else float(B)]
        i += 1
        jobs.append(newj)
        best = min(jobs, key=lambda j: j[1])
        if cur[1] - best[1] > p:
            jobs.remove(best)
            jobs.append(cur)
            t += 1.0  # overhead: arrivals queue meanwhile
            while i < n and ev[i][0] <= t:
                jobs.append([ev[i][0], (1 / 32) if ev[i][1] == "s" else float(B)])
                i += 1
            cur = best
    return total / count


if __name__ == "__main__":
    ok = True
    for B in range(1, 3001):
        lo, up = chain(B)
        ok = ok and lo >= F(9, 544) * B and up < 3
    print("exact chain holds for every B in 1..3000:", ok)
    w = witness(1000)
    print("witness B for ratio > 1000:", w, " ratio lower bound:", F(9 * w, 544) / 3)
    out = {"chain_ok": ok, "witness_1000": w, "sims": []}
    for B in (1, 2, 4, 8):
        m, c = sim_policy(B, 40000.0, 100 + B)
        print("B =", B, "admissible policy simulated mean", round(m, 4), "jobs", c, "bound 20885/8064 =", round(20885 / 8064, 4),
              "OK" if m < 20885 / 8064 else "ABOVE BOUND")
        ok = ok and m < 20885 / 8064
        best = None
        for gap in (1.5, 2, 4, B + 1, 2 * B + 1, 4 * B + 1):
            g = sim_gap_srpt(B, gap, 20000.0, 200 + B)
            best = g if best is None else min(best, g)
        print("   best simulated gap-SRPT mean over 6 gaps", round(best, 4), " claimed lower bound 9B/544 =", round(9 * B / 544, 4),
              "OK" if best >= 9 * B / 544 else "BELOW BOUND")
        ok = ok and best >= 9 * B / 544
        out["sims"].append({"B": B, "policy_mean": m, "best_gap_mean": best, "lower_bound": 9 * B / 544})
    print("AGREE" if ok and w == 181334 else "DISAGREE")
    out["agree"] = bool(ok and w == 181334)
    (pathlib.Path(__file__).parent / "startupbros-replication-gap-competitiveness.out.json").write_text(json.dumps(out, indent=1))
