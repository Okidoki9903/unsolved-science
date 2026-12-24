"""A Quick Update on the Open Problems in Blass-Gurevich-Shelah's article \On Polynomial Time Computations Over Unordered Structures"

Established (as of Dec 2005): Question 1 solved positively (Rossman), and the necessity of unbounded rank (Dawar–Richerby). The status of the other five BGS questions is not given in this excerpt.

Reproduction task, not an open problem: give a Choiceless Polynomial Time program (BGS model, no counting needed) that distinguishes the unpadded Cai–Fürer–Immerman graph pairs, per Theorem 1 of the update. Success means a uniform program running in polynomial time that accepts one member of each pair and rejects the other. The program must build hereditarily finite sets of rank growing with the input, as Theorem 2 requires.

Any proposed distinguisher in Choiceless Polynomial Time with counting that uses sets of a fixed bounded set-theoretic rank is rejected outright, since Dawar & Richerby prove no such program can distinguish the CFI graphs.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.microsoft.com/en-us/research/wp-content/uploads/2017/01/150a.pdf'
PDF_SHA256 = '19cfb8a1e88b2171950ad42cecc17a95072634bf52408eb87fa14c055a6158ff'
EVIDENCE = [(2, 'The first question has been answered positively'), (2, 'any fixed bound on the set-theoretic rank of the sets')]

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
