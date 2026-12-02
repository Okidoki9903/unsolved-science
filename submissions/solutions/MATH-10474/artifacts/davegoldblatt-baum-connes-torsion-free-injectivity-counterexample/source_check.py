"""Baum–Connes conjecture

Claimed: failure of rational injectivity in degree 0 for one finitely generated torsion-free group. Untreated: surjectivity, the finitely presented case, and every assertion about other groups.

Restate the card for the coefficient-free reduced assembly map, with G a torsion-free discrete group. Status: rational injectivity claimed false (preprint Theorem 1.1, Sept 23, 2026, unrefereed). The claimed witness is h = (Bi)_*[D_{T²}], the image of the torus Dirac class. It has infinite order in K₀(BG_inj), and its reduced assembly image is zero. Left untreated: surjectivity, and injectivity for more restricted classes such as finitely presented torsion-free groups.

Using this result to refute the conjecture for finitely presented torsion-free groups is unsupported, because the paper states that finite presentation is not part of its conclusion. A claim that the map fails to be surjective for G_inj is also not established by this source.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Torsion-Free-Counterexample-to-Reduced-Baum-Connes-Injectivity-September-23-2026/paper.pdf'
PDF_SHA256 = 'df8d9301aa6d0306d7ac652e989c37a3c46b4c2285944694b746449157fc6714'
EVIDENCE = [(1, 'disproves rational injectivity of coefficient-free reduced assembly'), (1, 'finite presentation is not part of the conclusion')]

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
import unicodedata
from urllib.request import Request, urlopen


def normalized(text):
    return "".join(ch.lower() for ch in unicodedata.normalize("NFKC", text) if ch.isalnum())


def verify(path):
    actual = sha256(path.read_bytes()).hexdigest()
    if actual != PDF_SHA256:
        raise ValueError("The PDF differs from the edition cited in the submission.")
    result = subprocess.run(["pdftotext", "-layout", str(path), "-"], capture_output=True, check=True)
    pages = result.stdout.decode("utf-8").split("\f")
    for page, anchor in EVIDENCE:
        if not 1 <= page <= len(pages) or normalized(anchor) not in normalized(pages[page-1]):
            raise ValueError(f"Source passage missing from PDF page {page}")
    print("Verified the PDF fingerprint and both page-specific source passages.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Check the cited passages using Poppler pdftotext.")
    parser.add_argument("pdf", nargs="?", type=Path, help="local copy of the cited PDF")
    args = parser.parse_args()
    if args.pdf:
        verify(args.pdf)
    else:
        request = Request(PDF_URL, headers={"User-Agent": "Scientific catalog source check/1.0"})
        with urlopen(request, timeout=45) as response, tempfile.TemporaryDirectory() as tmp:
            local = Path(tmp) / "source.pdf"
            local.write_bytes(response.read())
            verify(local)
