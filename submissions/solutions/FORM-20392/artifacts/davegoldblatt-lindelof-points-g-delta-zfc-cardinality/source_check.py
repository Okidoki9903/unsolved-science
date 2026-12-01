"""Selected Old Open Problems in General Topology

Established per the survey: the bound holds for Lindelof first-countable spaces and under countable tightness, and its failure is consistent. Open: a ZFC example of a large Lindelof space in which every point is a G-delta.

Following Problem 1 (page 2), construct in ZFC alone, with no additional set-theoretic hypothesis, a Lindelof space X in which every point is a G-delta and |X| > 2^omega. Since a negative answer is already known to be consistent, a ZFC proof of the bound |X| <= 2^omega is not available; the only other resolution is a model of ZFC in which the bound holds for all such spaces. Success is one of these two outcomes, stated with the axioms used.

A large Lindelof space with G-delta points built under an extra axiom or in a forcing extension is insufficient, since the survey already records the answer as consistently 'no'. A candidate with countable tightness is also excluded, because the survey states the answer is 'yes' under that assumption.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://ibn.idsi.md/sites/default/files/imag_file/Selected%20old%20open%20problems%20in%20General%20Topology.pdf'
PDF_SHA256 = '4d8bb65bf3300dfbc40373cae80a6b7f305afc78883748310cb630ef1509ef2c'
EVIDENCE = [(2, 'the problem still remains unsolved'), (2, 'assumption that the tightness of X is countable')]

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
