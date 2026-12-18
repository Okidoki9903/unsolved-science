"""Recent Progress and Open Problems in Function Field Arithmetic - The Influence of John Tate’s Work

The author reports Theorem 3 as established. The excerpt says nothing about the ratio or the ℘-adic value when q-1 divides s, and calls only the classical odd Riemann zeta values a mystery.

With A=F_q[t], the survey's zeta function ζ and the period π̃ of Theorem 1, reproduce Theorem 3 (packet page 6) as a proved result. Show that ζ(s) is transcendental for every positive integer s. Show that if s is not divisible by q-1, then ζ(s)/π̃^s and the Goss interpolation ζ_℘(s) at a prime ℘ of A are both transcendental. Success is a complete proof of all three claims, starting from Anderson's t-motives as the survey's sketch does, and recorded as a reproduction rather than an open question.

Take s divisible by q-1 (the survey's 'even' case). Theorem 3 still gives transcendence of ζ(s), but makes no claim about ζ(s)/π̃^s or ζ_℘(s), so a statement asserting transcendence of the ratio for all positive s is rejected as overreach.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.intlpress.com/site/pub/files/_fulltext/journals/pamq/2010/0006/0001/PAMQ-2010-0006-0001-a001.pdf'
PDF_SHA256 = '16f6eb12e09e05e24bcc9a3e4aa579432b3f34fe42555043ecfb923b2d444888'
EVIDENCE = [(6, 'If s is a positive integer, then'), (6, 'not divisible by q')]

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
