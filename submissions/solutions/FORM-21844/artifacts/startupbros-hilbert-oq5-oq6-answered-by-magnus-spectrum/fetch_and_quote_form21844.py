#!/usr/bin/env python3
"""Fetch-and-quote check for the spec audit of FORM-21844.

Standard library only. Fetches each source named in CONFIG, strips it to plain text,
and reports whether each quoted passage appears verbatim (whitespace-normalised) in the
fetched text. Writes fetch_and_quote_results.json next to this script and always exits 0:
a source that cannot be fetched is reported as "not_fetched", never as a pass.
"""
import json
import re
import sys
import time
import urllib.request
from html.parser import HTMLParser
from pathlib import Path

HERE = Path(__file__).parent
UA = "Mozilla/5.0 (spec-audit fetch-and-quote; github.com/StartupBros)"
CONFIG = json.loads(r'''{
 "problem_id": "FORM-21844",
 "sources": [
  {
   "label": "Gerth-Hofmann arXiv:2206.04127 (HTML)",
   "url": "https://arxiv.org/html/2206.04127",
   "kind": "html",
   "quotes": [
    "Open Question 5: Is",
    "or, if not, what is the behaviour of",
    "Open Question 6: How does",
    "behave as function of n",
    "but we could not find publications on the remainder",
    "but the spectrum of",
    "is purely continuous",
    "W. Magnus, On the spectrum of Hilbert"
   ]
  },
  {
   "label": "Zampaglione, Zenodo doi:10.5281/zenodo.22736840 (DataCite record)",
   "url": "https://api.datacite.org/dois/10.5281/zenodo.22736840",
   "kind": "datacite",
   "quotes": [
    "Two open questions of Gerth-Hofmann on finite sections of the Hilbert matrix",
    "OQ5. For every fixed i, sigma_i(H_n) increases strictly and converges to pi.",
    "OQ6. ||H - H_n|| = pi = ||H|| for every n >= 0.",
    "the spectrum of H is [0,pi], purely absolutely continuous, with no eigenvalue (Magnus 1950; Rosenblum 1958)",
    "OQ5 then follows from Cauchy interlacing and the min-max principle",
    "Zampaglione, Fortunato",
    "2026-09-13"
   ]
  }
 ]
}''')


class _Text(HTMLParser):
    def __init__(self):
        super().__init__()
        self.out = []
        self.skip = 0

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style"):
            self.skip += 1
        elif tag == "math":
            self.out.append(" " + dict(attrs).get("alttext", "") + " ")
            self.skip += 1

    def handle_endtag(self, tag):
        if tag in ("script", "style", "math"):
            self.skip = max(0, self.skip - 1)

    def handle_data(self, data):
        if not self.skip:
            self.out.append(data)


def norm(s):
    s = s.replace("’", "'").replace("‘", "'").replace("“", '"').replace("”", '"')
    s = s.replace("–", "-").replace("—", "-").replace(" ", " ")
    return re.sub(r"\s+", " ", s).strip().lower()


def to_text(kind, raw):
    if kind == "datacite":
        attrs = json.loads(raw)["data"]["attributes"]
        parts = [t["title"] for t in attrs.get("titles", [])]
        parts += [d["description"] for d in attrs.get("descriptions", [])]
        parts += [c["name"] for c in attrs.get("creators", [])]
        parts += [str(attrs.get("publicationYear", ""))]
        parts += [d["date"] for d in attrs.get("dates", [])]
        return " ".join(parts)
    if kind == "crossref":
        msg = json.loads(raw)["message"]
        parts = [" ".join(msg.get("title", [])), msg.get("abstract", "") or ""]
        parts += [a.get("given", "") + " " + a.get("family", "") for a in msg.get("author", [])]
        parts += [str(msg.get("issued", {}).get("date-parts", ""))]
        raw = " ".join(parts)
    p = _Text()
    p.feed(raw)
    return "".join(p.out)


def fetch(url):
    last = ""
    for attempt in range(3):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": UA})
            with urllib.request.urlopen(req, timeout=60) as resp:
                return resp.read().decode("utf-8", errors="replace"), ""
        except Exception as exc:  # network failures are reported, not raised
            last = type(exc).__name__ + ": " + str(exc)[:120]
            time.sleep(4 * (attempt + 1))
    return None, last


def extra_checks():
    return {}


def main():
    results = []
    found_all = True
    for i, src in enumerate(CONFIG["sources"]):
        if i:
            time.sleep(3)  # polite pause between requests
        raw, err = fetch(src["url"])
        entry = {"label": src["label"], "url": src["url"], "fetched": raw is not None, "quotes": []}
        text = norm(to_text(src["kind"], raw)) if raw is not None else ""
        if raw is None:
            entry["error"] = err
        for q in src["quotes"]:
            ok = raw is not None and norm(q) in text
            found_all = found_all and ok
            entry["quotes"].append({"quote": q, "found_verbatim": ok if raw is not None else "not_fetched"})
            print(("FOUND   " if ok else "MISSING ") + src["label"] + ": " + q[:110])
        results.append(entry)
    extra = extra_checks()
    out = {
        "problem_id": CONFIG["problem_id"],
        "all_quotes_found": found_all,
        "sources": results,
        "extra_checks": extra,
    }
    (HERE / "fetch_and_quote_results.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print("all_quotes_found =", found_all)
    for k, v in extra.items():
        print("extra check", k, "=", v)
    return 0


if __name__ == "__main__":
    sys.exit(main())
