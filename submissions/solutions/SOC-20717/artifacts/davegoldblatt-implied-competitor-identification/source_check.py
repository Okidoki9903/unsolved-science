"""Comparative Advertising in Europe: The Preliminary Ruling in Pippig vs. Hartlauer and Open Questions After the 1997 Directive

The article reconstructs German and Austrian doctrine before the Directive, the 1988 Austrian reform, and the 1997 Directive. It then discusses the European Court of Justice's preliminary ruling in Pippig v. Hartlauer on these issues: naming a competitor's label, stricter national rules, distribution channels, test purchases, and denigration. All rules are attributed to the author's account as of spring 2003. Nothing here states current law. The proposed classification tests one definitional boundary suggested by the article's materials. The article does not analyze that boundary itself, and this record does not re-argue the ruling.

Constructed case, not data. Take the author's cited example of a product-type comparison: caffeinated versus decaffeinated coffee. In a hypothetical market with many decaffeinated brands, the advertisement plausibly identifies no competitor and falls outside the Article 2a definition. In a hypothetical market where only one rival sells decaffeinated coffee, the same advertisement arguably identifies that rival by implication and falls within the definition. The article reports neither outcome as a holding.

The evidence is the text of the published PDF as exposed by the browser. The checker matches both passages in the full PDF or a browser text export.
"""

KIND = 'browser_pdf'
SOURCE_URL = 'https://journals.tulane.edu/teclf/article/download/1727/1574'
EDITION_SHA256 = 'f37e96286d633825919c6e9cf38e8cd8384448141463f4e8a5fde407b4aea92e'
ANCHORS = [(1, 'as long they did not name a certain producer'), (1, 'explicitly or by implication identifies a competitor')]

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
from xml.etree import ElementTree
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
    if KIND == "pubmed_xml":
        root = ElementTree.fromstring(raw)
        abstract = root.findall(".//Article/Abstract/AbstractText")
        return [" ".join("".join(section.itertext()) for section in abstract)]
    if KIND == "pdf" or (KIND == "browser_pdf" and raw.startswith(b"%PDF")):
        if KIND == "pdf" and sha256(raw).hexdigest() != EDITION_SHA256:
            raise ValueError("Different PDF edition; check the specified version.")
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "article.pdf"
            p.write_bytes(raw)
            result = subprocess.run(["pdftotext", "-layout", str(p), "-"], capture_output=True, check=True)
        text = result.stdout.decode()
        return [text] if KIND == "browser_pdf" else text.split("\f")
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
    parser.add_argument("source", type=Path, nargs="?", help="the source PDF, HTML, XML, deposited JSON or browser text export")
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
