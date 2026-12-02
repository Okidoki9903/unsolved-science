"""What Kind of Use is this? Open Questions after ONEL/OMEL

This is a short newsletter commentary (IPRinfo 3/2013), not an empirical study, and the displayed passages end mid-sentence. It reports the Benelux Intellectual Property Office and Hungarian Patent Office decisions, the 1993 Joint Statement, the Trade Mark Study's reading of it, and Commissioner Barnier's concerns. It also gives the author's interpretation of the 2012 judgment, which the author concedes goes beyond a strictly literal reading. It offers no quantitative data on office practice or on how many marks are affected. Its forecast effects are conjecture: prolonged proceedings, higher costs, and more registrations in Member States where no use has been made. The proposed test would measure what the author treats as unknown. It does not state current law or offer legal advice.

This is a constructed illustration, not data. Mark A is used only in the Netherlands, as with ONEL, for goods whose market extends across the Union. Mark B has the same volume and duration of use, confined to one Member State, for goods whose market is in fact restricted to that State. On the author's reading, A may fall short of genuine use in the Community even if comparable use would maintain a national mark. B may still qualify, because the Court does not rule out a single-State market in certain circumstances. Mark C has the same volume of use over an area of the same size that straddles the Dutch–Belgian border. Because national borders must be disregarded, C cannot be preferred to A merely for crossing a border; any difference must rest on geographic extent or other circumstances. If the essential origin function test is read as broadly as the author fears, A, B and C could all pass as non-token use. That is the unresolved point.

The two passages were checked in the published browser text. Supply a saved copy of the article or its text export to check them offline.
"""

KIND = 'browser_article'
SOURCE_URL = 'https://iprinfo.fi/artikkeli/What_Kind_of_Use_is_This/'
EDITION_SHA256 = '4cefad625502101f49c81f5a9130e46e9c6b54dd3964bbf2c5a30128c0858003'
ANCHORS = [(1, 'it is still unclear how substantial the use must be'), (1, 'restricted to the territory of a single Member State')]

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
