"""Lipschitz curve selection and its application to Thamrongthanyalak’s open problem

Lemma 2.2 is proved. Theorem 1.1 (strong Banach fixed point property) is asserted with only a rough proof strategy, following [11, Theorem A]. The excerpt supports no residual open question.

Reproduce Lemma 2.2 (page 2). Let F be a definably complete, locally o-minimal expansion of an ordered field, X a definable subset of F^n, and a a point of the frontier of X. Construct d > 0 and a definable, injective, Lipschitz continuous map gamma from [0, d] to F^n with gamma(0) = a and gamma((0, d]) contained in X. Success requires an explicit Lipschitz bound on the whole closed interval including 0, not continuity alone.

The cited [5, Lemma 5.16] already gives a definable continuous curve into X starting at a, so a continuous-only output proves nothing new. As an illustrative test not taken from the paper: in the real field with X the graph of the square root over t > 0 and a the origin, t -> (t, sqrt t) is continuous and injective but not Lipschitz at 0, and must be replaced by s -> (s^2, s).

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2411.14661'
PDF_SHA256 = 'cf34a789d3082e5bbffdcbe51c803b158671dfdcfccf4c28489346d4360f6ff8'
EVIDENCE = [(2, 'there exists a definable injective Lipschitz continuous map'), (2, 'and a definable continuous map f')]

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
