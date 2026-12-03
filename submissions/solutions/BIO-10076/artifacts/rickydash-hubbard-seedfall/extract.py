"""Extract published numeric seedfall bars and daily-grid summer temperatures."""
import argparse
import csv
import datetime
import hashlib
import io
import json
from collections import defaultdict
from html.parser import HTMLParser
from pathlib import Path
from statistics import mean
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent


class ChartScripts(HTMLParser):
    def __init__(self):
        super().__init__()
        self.inside = False
        self.series = []

    def handle_starttag(self, tag, attrs):
        if tag == "script":
            self.inside = dict(attrs).get("type") == "application/json"

    def handle_endtag(self, tag):
        if tag == "script":
            self.inside = False

    def handle_data(self, data):
        if self.inside:
            for trace in json.loads(data).get("x", {}).get("data", []):
                if trace.get("type") == "bar":
                    self.series.append(trace)


def crops(payload):
    chart = ChartScripts()
    chart.feed(payload.decode())
    result = {}
    for sp in ("ACSA", "FAGR"):
        traces = [tr for tr in chart.series if all(f"{sp}annm2mean:" in t for t in tr["text"])]
        trace, = traces
        assert trace["x"] == list(range(1993, 2025))
        result[sp] = dict(zip(trace["x"], trace["y"], strict=True))
    return result


def summers(payload):
    stream = io.StringIO(payload.decode())
    for line in stream:
        if line.startswith("year,yday,"):
            break
    else:
        raise ValueError("Missing Daymet header")
    rows = csv.DictReader(stream, fieldnames=line.rstrip().split(","))
    groups = defaultdict(list)
    for r in rows:
        y = int(r["year"])
        date = datetime.date(y, 1, 1) + datetime.timedelta(days=int(r["yday"])-1)
        if date.month in (6, 7, 8):
            t = [float(r[k]) for k in ("tmax (deg c)", "tmin (deg c)")]
            assert -75 < min(t) <= max(t) < 65
            groups[y, date.month].append((date.day, mean(t)))
    out = {}
    for y in range(1995, 2024):
        parts = []
        for m, days in [(6,30),(7,31),(8,31)]:
            data = groups[y,m]
            assert sorted(d for d,_ in data)==list(range(1,days+1))
            parts.append(mean(t for _,t in data))
        out[y] = sum(parts)
    return out


def get_source(directory, item, fetch):
    path = directory / item["local_name"]
    if not path.exists() and fetch:
        data = urlopen(item["url"], timeout=90).read()
    else:
        data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != item["sha256"]:
        raise ValueError(f"Unexpected edition of {path.name}")
    if not path.exists():
        path.write_bytes(data)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source_dir", type=Path)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--output", type=Path, default=Path("annual.csv"))
    args = parser.parse_args()
    args.source_dir.mkdir(exist_ok=True, parents=True)
    src = {s["id"]: get_source(args.source_dir, s, args.fetch) for s in json.loads((HERE / "sources.json").read_text())}
    crop = crops(src["graph"])
    temp = {k:summers(src[k]) for k in ("STA_1","STA_6")}
    with args.output.open("w", newline="") as f:
        w=csv.writer(f, lineterminator="\n")
        w.writerow(("year","ACSA_seeds_m2","FAGR_seeds_m2","STA_1_JJA_sum_degC","STA_6_JJA_sum_degC"))
        for y in range(1993,2025):
            w.writerow((y,crop["ACSA"][y],crop["FAGR"][y],temp["STA_1"].get(y,""),temp["STA_6"].get(y,"")))


if __name__=="__main__":
    main()
