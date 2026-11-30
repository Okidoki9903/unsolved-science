"""Barendregt–Geuvers–Klop conjecture

The preprint asserts the β case for all specifications (S, A, R), including reduction inside annotations, and explicitly makes no claim about adding η. The source does not show peer review or independent confirmation.

Status audit of Theorem 1 (PDF page 3): for an arbitrary pure type system P = (S, A, R), with no functionality assumption, if every legal expression in every valid context is weakly β-normalizing, then every such expression is strongly β-normalizing. Reduction acts inside type annotations but does not unfold context declarations. Record this as a reported, not independently verified, resolution of the β instance of Geuvers' Conjecture 8.1.2. The residual open task is the βη instance: decide whether system-wide weak βη-normalization implies system-wide strong βη-normalization, where success is a proof or a specific pure type system separating the two.

The inference 'this particular legal term has a β-normal form, so all its reduction sequences terminate' is not what is established. The hypothesis is weak normalization of every legal expression of the system, and the proof may use normal forms of expressions other than the one under study.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Weak-and-strong-normalization-in-pure-type-systems-September-25-2026/paper.pdf'
PDF_SHA256 = '9db295a439634e3169700af595760553afafc9c5db979de9d2ac27a534af63ef'
EVIDENCE = [(3, 'No functionality assumption is imposed on A or R'), (3, 'individual term with a normal form is strongly normalizing')]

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
