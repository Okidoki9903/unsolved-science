#!/usr/bin/env python3
"""Download original public BNCI 001-2014 files; do not redistribute data.

Provider: Institute for Knowledge Discovery, Graz University of Technology.
License: CC BY-ND 4.0; https://bnci-horizon-2020.eu/database/data-sets
"""

from pathlib import Path
from urllib.request import urlopen, Request
from concurrent.futures import ThreadPoolExecutor, as_completed
import argparse, hashlib, json, time

BASE = "https://bnci-horizon-2020.eu/database/data-sets/001-2014/"


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for b in iter(lambda: f.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", type=Path, default=Path(__file__).parent / "data")
    ap.add_argument(
        "--manifest", type=Path, default=Path(__file__).with_name("data_manifest.json")
    )
    ap.add_argument("--expected", type=Path)
    a = ap.parse_args()
    a.data.mkdir(exist_ok=True, parents=True)
    expected = (
        {r["filename"]: r for r in json.loads(a.expected.read_text())["files"]}
        if a.expected
        else {}
    )

    def one(name):
        p = a.data / name
        u = BASE + name
        if not p.exists():
            part = p.with_suffix(".mat.part")
            for attempt in range(2):
                try:
                    r = urlopen(
                        Request(
                            u,
                            headers={
                                "User-Agent": "MotorImageryReproducibleAnalysis/1.0"
                            },
                        ),
                        timeout=60,
                    )
                    declared = int(r.headers.get("Content-Length", 0))
                    total = 0
                    with part.open("wb") as f:
                        while True:
                            b = r.read(1024 * 1024)
                            if not b:
                                break
                            f.write(b)
                            total += len(b)
                    assert not declared or total == declared, (name, total, declared)
                    assert total > 1000000 and part.open("rb").read(6) == b"MATLAB"
                    part.replace(p)
                    break
                except Exception:
                    if attempt == 1:
                        raise
        row = dict(filename=name, url=u, bytes=p.stat().st_size, sha256=digest(p))
        if name in expected:
            assert (
                row["sha256"] == expected[name]["sha256"]
                and row["bytes"] == expected[name]["bytes"]
            ), f"Input differs from pinned file {name}"
        print(
            "Verified" if name in expected else "Downloaded",
            name,
            row["bytes"],
            flush=True,
        )
        return row

    names = [f"A{i:02d}{s}.mat" for i in range(1, 10) for s in ["T", "E"]]
    rows = []
    with ThreadPoolExecutor(3) as pool:
        for f in as_completed([pool.submit(one, n) for n in names]):
            rows.append(f.result())
    rows.sort(key=lambda x: x["filename"])
    m = dict(
        dataset="BNCI 001-2014 / BCI Competition IV 2a",
        provider="Institute for Knowledge Discovery, Graz University of Technology",
        license="CC BY-ND 4.0",
        license_url="https://creativecommons.org/licenses/by-nd/4.0/",
        source="https://bnci-horizon-2020.eu/database/data-sets",
        files=rows,
        total_bytes=sum(x["bytes"] for x in rows),
    )
    a.manifest.write_text(json.dumps(m, indent=2) + "\n")
    print("Complete", m["total_bytes"], "bytes", flush=True)


if __name__ == "__main__":
    main()
