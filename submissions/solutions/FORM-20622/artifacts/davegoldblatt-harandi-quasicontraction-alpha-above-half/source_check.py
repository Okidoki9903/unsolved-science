"""AN AFFIRMATIVE ANSWER TO QUASI-CONTRACTION'S OPEN PROBLEM UNDER SOME LOCAL CONSTRAINTS IN JS-METRIC SPACES

Established: a fixed point exists for well-behaved quasi-contractions with δ(Θ,T,u0) < ∞ in Θ-complete JS-metric spaces (Theorem 2). Open, per the authors: Problem 1 in general for α ∈ (1/2,1). The paper also poses new Problems 3 and 4.

Input: a complete metric space (M,d) and a set-valued quasi-contraction T: M → P_cb(M) (values are closed bounded subsets) with constant α ∈ (1/2,1), as in Problem 1 on page 2. Task: either prove that every such T has a fixed point, or construct a T with no fixed point. The well-behavedness and δ(Θ,T,u0) < ∞ hypotheses of Theorem 2 (page 8) must not be assumed.

A proof that works only for α ∈ [0,1/2] does not count, because the abstract says that range is already solved. A proof that adds the well-behaved condition and δ(Θ,T,u0) < ∞ only reproduces Theorem 2, so it is also rejected.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://journals.vilniustech.lt/index.php/MMA/article/download/6495/8884'
PDF_SHA256 = 'cb22cbafa56b90eb75f619d2173118009617d378ffb1dd6c15b28308990416fb'
EVIDENCE = [(2, 'be a set-valued quasi-contraction for some'), (8, 'well-behaved quasi-contraction. Moreover, suppose that there exists')]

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
