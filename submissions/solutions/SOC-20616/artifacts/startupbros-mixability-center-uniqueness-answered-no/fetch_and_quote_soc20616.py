#!/usr/bin/env python3
"""Fetch-and-quote check for the spec audit of SOC-20616.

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
 "problem_id": "SOC-20616",
 "sources": [
  {
   "label": "Crossref record of doi:10.1214/14-ps250 (the card's source)",
   "url": "https://api.crossref.org/works/10.1214/14-ps250",
   "kind": "crossref",
   "quotes": [
    "Current open questions in complete mixability",
    "We list various open questions in the theory of complete and joint mixability"
   ]
  },
  {
   "label": "R. Wang, Current open questions in complete mixability, arXiv:1411.6190 (HTML)",
   "url": "https://arxiv.org/html/1411.6190",
   "kind": "html",
   "quotes": [
    "Open Problem 1. Is the center of mixability always unique for a distribution on",
    "We are interested in whether the center"
   ]
  },
  {
   "label": "Puccetti-Rigo-Wang-Wang, Centers of probability measures without the mean, arXiv:1704.02660 (HTML)",
   "url": "https://arxiv.org/html/1704.02660",
   "kind": "html",
   "quotes": [
    "The general question of whether the center of a JM",
    "was stated as an open problem in",
    "we became aware of the Chen-Shepp example",
    "providing an early negative answer to the question",
    "the first explicit construction of two joint (complete) mixes having the same marginal distributions and different centers",
    "Example 2.6 (Center of a JM triplet is not unique)."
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
    from fractions import Fraction as F
    n = 60
    ok_sums = True
    # Example 2.6 of arXiv:1704.02660: Z geometric(1/2), B Bernoulli(1/2) independent.
    for z in range(n + 1):
        for b in (0, 1):
            x1 = x2 = 2 ** z
            x3 = -(2 ** (z + 1))
            y1 = b * 2 ** (z + 1) + (1 - b)
            y2 = (1 - b) * 2 ** (z + 1) + b
            y3 = -(2 ** (z + 1))
            ok_sums = ok_sums and (x1 + x2 + x3 == 0) and (y1 + y2 + y3 == 1) and (x3 == y3)
    pz = lambda k: F(1, 2 ** (k + 1)) if k >= 0 else F(0)
    pb = F(1, 2)
    # atom probabilities, hand-coded from the formulas of Example 2.6
    pmf_x = {1: pz(0)}
    pmf_y1 = {1: pb}
    pmf_y2 = {1: pb}
    for k in range(1, n + 1):
        pmf_x[2 ** k] = pz(k)
        pmf_y1[2 ** k] = pb * pz(k - 1)
        pmf_y2[2 ** k] = pb * pz(k - 1)
    ok_marg = pmf_x == pmf_y1 == pmf_y2
    return {
        "sum_X_is_0_and_sum_Y_is_1_on_all_(z,b)_with_z<=60": ok_sums,
        "marginals_X1_Y1_Y2_agree_exactly_on_atoms_1_2_..._2^60": ok_marg,
        "mass_of_checked_atoms": str(sum(pmf_x.values())),
    }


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
