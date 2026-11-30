"""O-minimality and the André-Oort conjecture for C^n

The author proves Theorem 1.1/1.1* unconditionally; the result was earlier known under GRH for imaginary quadratic fields (Edixhoven). Section 12 adds an abelian-variety factor. The excerpt claims nothing for other Shimura varieties.

Reproduce Theorem 1.1* (Section 1) for X = Y_1 x ... x Y_n, a product of modular curves: for an arbitrary set Sigma of special points of X, every irreducible component of the Zariski closure of Sigma is a special subvariety in the sense of the paper's Definition 1.3. Equivalently (Theorem 1.1), every subvariety V of X contains only finitely many maximal special subvarieties. Success is an unconditional proof, with no appeal to the Generalized Riemann Hypothesis.

The weak form stated in Section 1 is insufficient: it says V contains only finitely many special points unless it contains a special subvariety of positive dimension. When V does contain such a subvariety, the weak form gives no finiteness of maximal special subvarieties, so it does not show that the components of the closure of Sigma are special.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n3-p11-p.pdf'
PDF_SHA256 = 'cef3f37837e592309f4200b36a998ef2f1bb9c0d7c9267d5879b440effdc3bf4'
EVIDENCE = [(3, 'this second version is equivalent to the first'), (11, 'contains only finitely many special points')]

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
