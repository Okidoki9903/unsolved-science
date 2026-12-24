"""On some open problems concerning strong d-spaces and super H-sober spaces

Authors establish that finite products of hyper-sober spaces are hyper-sober (abstract, Section 5). The excerpt says nothing about infinite products, so no residual open question is asserted here.

Reproduce the Section 5 answer to Question 1.10 (PDF p. 2). Let X and Y be hyper-sober, meaning every irreducible subset F has a unique point x in F with F contained in cl({x}); prove X×Y with the product topology is hyper-sober. Success means that for every irreducible F in X×Y one exhibits a point of F whose closure contains F, and proves it is the only such point of F.

Insufficient: applying hyper-sobriety to the two projections of F gives a in π_X(F) and b in π_Y(F), but this does not show (a,b) lies in F. The definition demands the witness be a member of F, so membership of the pair needs its own argument.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2109.11299'
PDF_SHA256 = '99baaa18d6462ce4d6a469e76e118c27dfe755eb101f07a60262e808fca6d96c'
EVIDENCE = [(2, 'product space of two hyper-sober spaces again'), (2, 'is called hyper-sober if for any irreducible set')]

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
