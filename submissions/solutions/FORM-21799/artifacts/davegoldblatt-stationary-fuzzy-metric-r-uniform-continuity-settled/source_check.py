"""Answering an open question in fuzzy metric spaces

Both the sectionwise result (Theorem 5) and the joint result on (X², M̂, ∗) (Theorem 6) are proved for stationary spaces. The excerpt claims nothing for fuzzy metrics that depend on t.

Reproduce Theorem 5. Let (X,M,∗) be a stationary fuzzy metric space in the George–Veeramani sense, with ∗ an arbitrary continuous t-norm, and fix y in X. Show that for every ε>0 there is n such that M(x,z) > 1-1/n implies |M(x,y)-M(z,y)| < ε for all x,z in X, which is the property negated in the page-2 proof. Success is a full proof using only (GV1)–(GV5) and M(y,x)∗M(x,z) ≤ M(y,z); it must be labelled a reproduction of a settled question.

An argument that picks the closeness threshold depending on the base point x gives only continuity of M_y, not R-uniform continuity. The proof's negation lets both x_n and z_n vary freely with M(x_n,z_n) > 1-1/n, so the threshold must work for all pairs at once.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1907.08935'
PDF_SHA256 = '76cb10ffc5459be6b635f7e964cb5686bbf116e0e40639a4b7dddd2b6f99745c'
EVIDENCE = [(2, 'giving a positive answer to Question 4'), (3, 'Similarly to Theorem 5, the following theorem proves the')]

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
