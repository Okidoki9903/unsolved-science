"""Further investigation "On an open problem of Zhang and Xu"

Theorem B is a 1997 result quoted as background. The paper's own contribution, Theorem 1.1 with n > 3k + m + 6 and weighted sharing, is proved, and the excerpt identifies no remaining open problem.

Reproduce Theorem B (page 3, Yang and Hua): let f and g be non-constant meromorphic functions and n ≥ 11 an integer, and suppose f^n f' and g^n g' share the value 1 CM (they take the value 1 at the same points with the same multiplicities). Prove that either f = c1 e^{cz} and g = c2 e^{-cz} with constants satisfying (c1 c2)^{n+1} c^2 = -1, or f = t g for a constant t with t^{n+1} = 1. Success is a proof giving exactly this dichotomy, presented as a known theorem.

The pair f = c1 e^{cz}, g = c2 e^{-cz} with (c1 c2)^{n+1} c^2 = -1 gives f^n f' times g^n g' identically 1, so the two functions share 1 CM, while f/g is a non-constant exponential. An answer concluding only f = t g is therefore wrong; the exponential alternative must be kept.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://dml.cz/bitstream/handle/10338.dmlcz/147392/MathBohem_143-2018-3_2.pdf'
PDF_SHA256 = '5c470818642dae95bea3a1d2198d1a1d990c4092370900a48dedf2562de34f25'
EVIDENCE = [(3, 'Yang and Hua obtained the following uniqueness result corresponding'), (3, 'for a constant t such that')]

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
