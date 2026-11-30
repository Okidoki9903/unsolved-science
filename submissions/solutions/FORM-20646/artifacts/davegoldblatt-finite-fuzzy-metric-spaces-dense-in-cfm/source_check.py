"""Open problems in the theory of fuzzy metric spaces

In the excerpt the authors pose Questions 1–3 without proof and suggest, as a conjecture, that CFM is completable. Question 2 concerns general compact fuzzy metric spaces. The stationary analogue is mentioned only as a similar question that can be formulated, and the excerpt gives no result for either case.

Take Question 2 (PDF page 2). CFM is the set of isometry classes of compact fuzzy metric spaces (X, M, ∗) in the George–Veeramani sense, with the fuzzy Gromov–Hausdorff metric as defined in the paper. Decide whether the isometry classes of finite fuzzy metric spaces are dense in CFM. Success is a proof of density for arbitrary compact (X, M, ∗), or one explicit compact fuzzy metric space with a proof that no sequence of finite ones converges to it.

An approximation argument that works only for stationary fuzzy metrics does not answer Question 2. PDF page 2 calls a fuzzy metric space stationary when its fuzzy metric does not depend on t and lists the stationary case as a separate 'similar question', whereas CFM consists of all compact fuzzy metric spaces, whose fuzzy metrics may depend on t.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://doi.org/10.15330/ms.43.1.110-112'
PDF_SHA256 = '1df5c9a36aae30f9f99b50d7903462cda354e95df0d18f4d54d57f4cce650031'
EVIDENCE = [(2, 'finite fuzzy metric spaces dense in CFM'), (2, 'fuzzy metric does not depend on t')]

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
