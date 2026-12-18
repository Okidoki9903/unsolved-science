"""Pin Allen's public source objects before reading the spike data."""
import csv
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import io
import json
from pathlib import Path
from urllib.request import Request, urlopen

BASE = "https://allen-brain-observatory.s3.amazonaws.com/visual-coding-neuropixels/ecephys-cache/"


def main():
    b = urlopen(BASE + "sessions.csv", timeout=35).read()
    src = list(csv.DictReader(io.StringIO(b.decode())))
    cohort = [r for r in src if r["session_type"] == "brain_observatory_1.1" and r["has_nwb"] == "True"]
    assert len(cohort) == len({r["specimen_id"] for r in cohort}) == 32

    def header(row):
        session = int(row["id"])
        url = BASE + f"session_{session}/session_{session}.nwb"
        with urlopen(Request(url, method="HEAD"), timeout=40) as response:
            return {"session": session, "specimen": int(row["specimen_id"]), "url": url,
                    "etag": response.headers["ETag"], "size": int(response.headers["Content-Length"])}
    with ThreadPoolExecutor(max_workers=5) as pool:
        pinned = list(pool.map(header, cohort))
    out = {"sessions_table_url": BASE + "sessions.csv", "sessions_table_sha256": sha256(b).hexdigest(),
           "cohort": sorted(pinned, key=lambda r: r["session"])}
    Path(__file__).with_name("source_objects.json").write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
