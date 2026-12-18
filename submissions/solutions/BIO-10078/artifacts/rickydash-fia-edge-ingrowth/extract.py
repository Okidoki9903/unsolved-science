"""Rebuild matched microplots from 42 public, checksum-pinned FIADB archives."""
import argparse
import csv
import hashlib
import io
import json
import shutil
import urllib.request
import zipfile
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
KEY = "STATECD UNITCD COUNTYCD PLOT".split()
PLOT = "CN SRV_CN PREV_PLT_CN MEASYEAR MEASMON MEASDAY REMPER PLOT_STATUS_CD DESIGNCD QA_STATUS MICROPLOT_LOC".split() + KEY
POSITIONS = {"1", "2", "3", "4"}
OUTPUT = ("state plot_cn previous_cn year previous_year years subplot current_cond previous_cond "
          "type current_nonforest previous_nonforest recruits recruit_tpa baseline_saplings baseline_tpa").split()


def ensure_files(sources, folder, fetch):
    folder.mkdir(exist_ok=True, parents=True)
    for item in sources:
        path = folder / (item["state"] + "_" + item["table"] + ".zip")
        if fetch and not path.exists():
            temporary = path.with_suffix(".part")
            with urllib.request.urlopen(item["url"], timeout=120) as response, temporary.open("wb") as out:
                shutil.copyfileobj(response, out)
            with temporary.open("rb") as src:
                if hashlib.file_digest(src, "sha256").hexdigest() != item["sha256"]:
                    temporary.unlink()
                    raise ValueError(f"DataMart has changed since the frozen edition of {path.name}")
            temporary.replace(path)
        with path.open("rb") as src:
            if hashlib.file_digest(src, "sha256").hexdigest() != item["sha256"]:
                raise ValueError(f"Wrong source edition: {path.name}")


def records(folder, state, table, fields, plot_ids=None):
    with zipfile.ZipFile(folder / f"{state}_{table}.zip") as archive:
        name, = [n for n in archive.namelist() if n.lower().endswith(".csv")]
        with archive.open(name) as raw:
            reader = csv.reader(io.TextIOWrapper(raw, encoding="utf-8-sig", newline=""))
            header = next(reader)
            index = [header.index(field) for field in fields]
            pi = header.index("PLT_CN") if plot_ids is not None else None
            for row in reader:
                if pi is None or row[pi] in plot_ids:
                    yield [row[i] for i in index]


def plot_key(plot):
    return tuple(plot[k] for k in KEY)


def frame(folder, state):
    annual = {cn for cn, flag in records(folder, state, "SURVEY", ["CN", "ANN_INVENTORY"]) if flag == "Y"}
    plots = {}
    latest = {}
    for row in records(folder, state, "PLOT", PLOT):
        p = dict(zip(PLOT, row))
        if not (p["SRV_CN"] in annual and p["PLOT_STATUS_CD"] == "1" and p["QA_STATUS"] in ("1", "7")
                and p["DESIGNCD"] == "1" and p["MICROPLOT_LOC"] == "OFFSET" and p["MEASYEAR"]):
            continue
        cn = p["CN"]
        plots[cn] = p
        if 2019 <= int(p["MEASYEAR"]) <= 2025 and p["PREV_PLT_CN"]:
            key = plot_key(p)
            order = tuple(int(p[f] or 0) for f in ("MEASYEAR", "MEASMON", "MEASDAY", "CN"))
            if key not in latest or order > latest[key][0]:
                latest[key] = (order, cn)
    pairs = {}
    for _, cn in latest.values():
        p = plots[cn]
        previous = plots.get(p["PREV_PLT_CN"])
        if (previous and plot_key(previous) == plot_key(p) and float(p["REMPER"] or 0) > 0
                and int(previous["MEASYEAR"]) < int(p["MEASYEAR"])):
            pairs[cn] = previous["CN"]
    return plots, pairs, len(latest)


def classify(components, center, condition):
    if not components or any(not a or not m for _, a, m in components):
        return None
    if len({c for c, _, _ in components}) != len(components):
        raise ValueError("Repeated condition record")
    areas = {c: (float(a), float(m)) for c, a, m in components}
    if abs(sum(a for a, _ in areas.values()) - 1) > .0011:
        return None
    if center not in areas or abs(areas[center][1] - 1) > 1e-6 or areas[center][0] <= 0:
        return None
    if condition.get(center) != "natural" or any(m > 0 for c, (_, m) in areas.items() if c != center):
        return None
    other = [(condition.get(c), a) for c, (a, _) in areas.items() if c != center and a > 0]
    if any(status != "nonforest" for status, _ in other):
        return None
    nonforest = sum(a for _, a in other)
    return center, ("edge" if nonforest else "full"), nonforest


def matched_rows(folder, state):
    plots, pairs, latest = frame(folder, state)
    visits = set(pairs) | set(pairs.values())
    condition = defaultdict(dict)
    for cn, c, status, origin, *treatments in records(folder, state, "COND",
            "PLT_CN CONDID COND_STATUS_CD STDORGCD TRTCD1 TRTCD2 TRTCD3".split(), visits):
        if status == "2":
            condition[cn][c] = "nonforest"
        elif status == "1" and origin == "0" and all(t and t != "30" for t in treatments):
            condition[cn][c] = "natural"
    parts = defaultdict(list)
    for cn, s, c, area, micro in records(folder, state, "SUBP_COND",
            "PLT_CN SUBP CONDID SUBPCOND_PROP MICRCOND_PROP".split(), visits):
        parts[cn, s].append((c, area, micro))
    present = defaultdict(set)
    habitats = {}
    for cn, s, status, center in records(folder, state, "SUBPLOT",
            "PLT_CN SUBP SUBP_STATUS_CD MICRCOND".split(), visits):
        if s in present[cn]:
            raise ValueError("Duplicate subplot")
        present[cn].add(s)
        if status == "1":
            habitat = classify(parts[cn, s], center, condition[cn])
            if habitat:
                habitats[cn, s] = habitat
    output = []
    for cn, prev in pairs.items():
        if present[cn] != POSITIONS or present[prev] != POSITIONS:
            continue
        groups = defaultdict(list)
        for s in sorted(POSITIONS):
            now, then = habitats.get((cn, s)), habitats.get((prev, s))
            if now and then and now[1] == then[1]:
                groups[now[0], then[0]].append((s, now, then))
        for (c, old_c), group in groups.items():
            if {now[1] for _, now, _ in group} == {"edge", "full"}:
                for s, now, then in group:
                    output.append(dict(zip(OUTPUT[:12], [state, cn, prev, plots[cn]["MEASYEAR"],
                        plots[prev]["MEASYEAR"], plots[cn]["REMPER"], s, c, old_c, now[1],
                        now[2], then[2]])))
    return output, {"latest": latest, "with_comparable_previous": len(pairs)}


def add_trees(folder, state, output):
    current = {(r["plot_cn"], r["subplot"], r["current_cond"]) for r in output}
    previous = {(r["previous_cn"], r["subplot"], r["previous_cond"]) for r in output}
    ids = {cn for cn, _, _ in current | previous}
    totals = defaultdict(lambda: [0, 0.0])
    for cn, s, c, live, dia, tpa, rec in records(folder, state, "TREE",
            "PLT_CN SUBP CONDID STATUSCD DIA TPA_UNADJ RECONCILECD".split(), ids):
        if live != "1" or not dia or not 1 <= float(dia) < 5:
            continue
        key = (cn, s, c)
        for label, include in (("recruit", key in current and rec == "1"), ("baseline", key in previous)):
            if include:
                if not tpa or float(tpa) <= 0:
                    raise ValueError("Missing or invalid TPA on included sapling")
                values = totals[label, key]
                values[0] += 1
                values[1] += float(tpa)
    for r in output:
        r["recruits"], r["recruit_tpa"] = totals["recruit", (r["plot_cn"], r["subplot"], r["current_cond"])]
        r["baseline_saplings"], r["baseline_tpa"] = totals["baseline", (r["previous_cn"], r["subplot"], r["previous_cond"])]
        for k in ("recruit_tpa", "baseline_tpa"):
            r[k] = round(r[k], 7)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path)
    parser.add_argument("--fetch", action="store_true", help="download missing pinned ZIPs if the edition is still online")
    parser.add_argument("--out-dir", required=True, type=Path)
    args = parser.parse_args()
    sources = json.loads((HERE / "sources.json").read_text())
    ensure_files(sources, args.archives, args.fetch)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    flow = {}
    with (args.out_dir / "microplots.csv").open("w", newline="") as out:
        writer = csv.DictWriter(out, OUTPUT, lineterminator="\n")
        writer.writeheader()
        for state in sorted({item["state"] for item in sources}):
            rows, counts = matched_rows(args.archives, state)
            add_trees(args.archives, state, rows)
            writer.writerows(sorted(rows, key=lambda r: (r["plot_cn"], r["subplot"])))
            flow[state] = {**counts, "paired_plots": len({r["plot_cn"] for r in rows}), "microplots": len(rows)}
            print(state, flow[state], flush=True)
    (args.out_dir / "flow.json").write_text(json.dumps(flow, indent=2) + "\n")


if __name__ == "__main__":
    main()
