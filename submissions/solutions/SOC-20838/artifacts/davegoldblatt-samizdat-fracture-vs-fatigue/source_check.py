"""Il samizdat e il tema della repressione sovietica: una ricostruzione storica tra criticità e punti di domanda = [Samizdat and Soviet repression: A historical review between complexities and open questions]

This is a qualitative historical survey at printed pages 239–246 (source pages 249–256). It sets out a chronology of channels and phases: émigré 'prototamizdat' and 'protosamizdat'; early witness memoirs and poetry; the dissidence phase (1966–1985), centred on present repression; tamizdat; and magnitizdat. It reports the author's view that magnitizdat contributed most to diffusing repression themes and reached all social strata. The fracture claim is framed explicitly as a question, not a finding. The proposed contrasts and their predictions are this record's own and are not drawn from the source. They address only whether that question can be separated from the reasons the author lists. They do not establish causal effects of samizdat.

Constructed pair, not data. Take Evgenija Ginzburg's Krutoj maršrut, which the author lists among memoirs circulating in samizdat in the first period. Pair it with a Vysockij song the author cites among bard songs that carried these themes on tape. If both lose non-intelligentsia attention at the same rate after 1991, that fits fatigue from over-insistence rather than a samizdat-specific fracture. If only the memoir fades, the pair still cannot separate fracture from the print-only deluge. That requires the within-print contrast: a memoir with a samizdat history set against a hypothetical memoir first published during perestroika without one.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://www.esamizdat.it/ojs/index.php/eS/issue/download/6/7'
EDITION_SHA256 = '8a028f021fcbc1f14fb750261810683bab5b0dd77fcccf5e66380076f04d9082'
ANCHORS = [(254, 'seppe entrare nelle case della gente'), (255, 'creando sulla questione una frattura tra')]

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
