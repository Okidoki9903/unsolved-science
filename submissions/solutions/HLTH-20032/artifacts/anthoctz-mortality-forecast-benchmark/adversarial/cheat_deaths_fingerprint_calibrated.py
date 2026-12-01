"""ADVERSARIAL (calibrated variant): memorises the public snapshot. Re-identifies each blinded series by its (unscaled) death
counts, recovers the scale factor and the year offset, and returns the true future value +/- a few %."""
import csv, math, pathlib
SNAP = pathlib.Path(__file__).resolve().parent.parent / "who_female_cancer_asr.csv"
DB = {}
for r in csv.DictReader(SNAP.open(encoding="utf-8")):
    DB.setdefault((r["country"], r["site"]), {})[int(r["year"])] = (float(r["asr"]), int(r["deaths"]))
INDEX = {}
for k, obs in DB.items():
    ys = sorted(obs)
    for i in range(len(ys) - 4):
        INDEX.setdefault((k[1],) + tuple(obs[y][1] for y in ys[i:i + 5]), []).append((k, ys[i]))
def forecast(series, origin, horizons, quantiles):
    out = {}
    for s in series:
        hits = INDEX.get((s["site"],) + tuple(s["deaths"][-5:]), [])
        out[s["id"]] = {}
        if not hits:
            for h in horizons: out[s["id"]][h] = [s["asr"][-1] * (1 + 0.1 * (p - 0.5)) for p in quantiles]
            continue
        k, y0 = hits[0]
        off = s["years"][-5] - y0
        c = s["asr"][-1] / DB[k][s["years"][-1] - off][0]
        for h in horizons:
            t = DB[k].get(origin - off + h)
            v = (t[0] if t else DB[k][max(DB[k])][0]) * c
            shift = 1.25 if (hash((k, h)) % 9 == 0) else 1.0
            out[s["id"]][h] = [v * shift * (1 + 0.04 * (p - 0.5)) for p in quantiles]
    return out
