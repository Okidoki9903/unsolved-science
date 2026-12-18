"""On a result of Zhang and Xu concerning their open problem

The authors present Theorem 1 as their response to Questions 2–4. Lemma 4 is a tool cited from [7, Theorem 3.10] and is reported, not proved, in this paper. The excerpt supports no residual open question, and whether the bound on n in Theorem 1 is sharp is not addressed in the supplied pages.

Reproduce Lemma 4 (page 7, quoted from [7, Theorem 3.10]): let f be a non-constant meromorphic function in the plane and k an integer with k ≥ 2. If the sum of the printed counting functions of the poles of f, the zeros of f and the zeros of the k-th derivative f^(k) is S(r, f'/f), prove that f(z) = e^{az+b} with constants a ≠ 0 and b. Success is a complete proof under exactly these hypotheses, labelled as a known auxiliary lemma and not as an open question.

For k = 1 take f(z) = exp(e^z): f has no zeros or poles and f' = e^z exp(e^z) has no zeros, so the hypothesis holds trivially, yet f is not of the form e^{az+b}. A version that admits k = 1 is false, so the exclusion of k = 1 is scope-critical.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://dml.cz/bitstream/handle/10338.dmlcz/147214/ArchMathRetro_054-2018-2_1.pdf'
PDF_SHA256 = '610a2542c04ee84893e36a4b3ff53792ff2e17b487f02e4104fbdc9f4bc6df7d'
EVIDENCE = [(7, 'Suppose that f is a non-constant meromorphic'), (4, 'Our main objective to write this paper is')]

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
