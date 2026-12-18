"""Speech First, Inc. v. Sands: Speech, Antidiscrimination, and the Open Question of Equity in Education

Only the author abstract was supplied. It reports that Speech First has brought nine suits against public universities since 2018, and that its challenges have succeeded under longstanding marketplace-of-ideas approaches. It reports that the Fourth Circuit opinion upheld Virginia Tech's bias response policies as government speech, and that the Supreme Court vacated Sands. It also reports that the Note connects the opinion to critical race theory and legal realism literature advocating balance between free expression and antidiscrimination, and considers the benefits of a more nuanced approach. The proposed classification organizes that discussion. It does not state current law or describe the actual Virginia Tech policy terms.

Constructed paired policies: (a) a team that only publishes institutional statements condemning a reported incident, and (b) a team that contacts the reported student and can refer the matter for discipline. The record's constructed expectation, not drawn from the abstract and not a statement of law, is that (a) is the clearer candidate for the government-speech label. Whether (b) also fits is the contested question.

The source evidence is the author’s abstract on the publication or repository site. The check is limited to that abstract.
"""

KIND = 'html_abstract'
SOURCE_URL = 'https://digitalcommons.du.edu/dlrforum/vol102/iss1/6/'
EDITION_SHA256 = 'dc32ea93a2d9a9ffeac71027641a4615642afcf03cbeb7d77e10fd2d7f97088a'
ANCHORS = [(1, 'uphold bias response policies at Virginia Tech'), (1, 'policies are a form of government speech')]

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
