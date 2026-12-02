"""What Drives Populist Votes? Recent Insights and Open Questions

Only the author abstract was available. It summarises a review of research on Europe and reports no estimates, so no estimates or causal findings are attributed to the paper. The proposed test addresses the abstract's party-strategy channel. It does not test the roles the abstract gives to culture, immigration or austerity.

Constructed illustration: take two equally exposed low-skill voters in regions hit by the same shock. Each region has a populist party on the ballot, but only one region's party runs an economic-anxiety campaign. Similar populist vote rates would suggest that campaign emphasis adds little beyond exposure. A higher rate only where the party ran that campaign would suggest strategy carries weight of its own, provided the campaign choice did not follow pre-existing differences in anxiety.

The source evidence is the author’s abstract on the publication or repository site. The check is limited to that abstract.
"""

KIND = 'html_abstract'
SOURCE_URL = 'https://EconPapers.repec.org/paper/agzwpaper/1901.htm'
EDITION_SHA256 = '91dbbc85dd512f99f048c459d976f7d1b289d3ee68f95932fd3cb9f03e0c202a'
ANCHORS = [(1, 'Economics alone, however, is not sufficient for explaining'), (1, 'Perceived distributional conflict was exacerbated by immigration and austerity policies')]

from argparse import ArgumentParser
from hashlib import sha256
from html import unescape
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unicodedata
from urllib.request import Request, urlopen


def normalized(text):
    return "".join(c.lower() for c in unicodedata.normalize("NFKC", text) if c.isalnum())


class WebText(HTMLParser):
    def __init__(self):
        super().__init__()
        self.text = []
        self.attributes = []
        self.suppressed = 0

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style", "nav", "noscript", "svg", "footer", "header"):
            self.suppressed += 1
        if tag == "meta":
            self.attributes += [v for _, v in attrs if v]

    def handle_endtag(self, tag):
        if tag in ("script", "style", "nav", "noscript", "svg", "footer", "header"):
            self.suppressed = max(0, self.suppressed-1)

    def handle_data(self, data):
        if not self.suppressed:
            self.text.append(data)


def source_pages(raw):
    if KIND == "pdf":
        if sha256(raw).hexdigest() != EDITION_SHA256:
            raise ValueError("Different PDF edition; check the specified version.")
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "article.pdf"
            p.write_bytes(raw)
            result = subprocess.run(["pdftotext", "-layout", str(p), "-"], capture_output=True, check=True)
        return result.stdout.decode().split("\f")
    if KIND in ("crossref_abstract", "pubmed_abstract"):
        payload = json.loads(raw)
        if KIND == "crossref_abstract":
            s = payload["message"]["abstract"]
        else:
            s = payload["resultList"]["result"][0]["abstractText"]
        text = " ".join(unescape(re.sub(r"<[^<>]*>", " ", s)).split())
        if sha256(text.encode()).hexdigest() != EDITION_SHA256:
            raise ValueError("The deposited abstract changed.")
        return [text]
    p = WebText()
    p.feed(raw.decode(errors="replace"))
    return [" ".join(p.text + p.attributes)]


if __name__ == "__main__":
    parser = ArgumentParser(description="Verify the cited primary-source passages.")
    parser.add_argument("source", type=Path, nargs="?", help="the source PDF, HTML or deposited JSON")
    args = parser.parse_args()
    if args.source:
        data = args.source.read_bytes()
    else:
        request = Request(SOURCE_URL, headers={"User-Agent": "Scientific catalog source check/1.0"})
        with urlopen(request, timeout=45) as response:
            data = response.read()
    pages = source_pages(data)
    for number, excerpt in ANCHORS:
        if not 1 <= number <= len(pages) or normalized(excerpt) not in normalized(pages[number-1]):
            raise ValueError(f"Missing source passage in document/page {number}.")
    print("Both primary-source passages verified.")
