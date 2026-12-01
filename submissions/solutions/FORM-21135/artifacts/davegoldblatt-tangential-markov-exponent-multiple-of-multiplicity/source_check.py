"""Selected open problems in polynomial approximation and potential theory

Established and cited in the paper: the best exponent 2p for gamma_r from [23], and Gendre's pointwise result for real algebraic curves. The multiple-of-multiplicity statement is offered only as a conjecture, and Problems 4.1–4.6 are posed as open.

Following Problem 4.4 and the conjecture after it (page 4): let K be a compact subset of a singular real algebraic curve such that a singular point of the curve is an endpoint of K, and suppose K admits a tangential Markov inequality in the uniform norm. Prove or refute that the best possible exponent is an integer multiple of the multiplicity at that point, where multiplicity is defined on page 4 through sheeted projections and taken, as in the gamma_r example, for the smallest complex algebraic curve containing K. Success is a proof for all such K or an explicit K whose best exponent is not such a multiple.

For gamma_r = {(x, x^r) : 0 ≤ x ≤ 1} with r = q/p in lowest terms and q ≥ p, the paper reports best exponent 2p, which is twice the multiplicity. The 'multiple' formulation accepts this case, whereas an 'exponent equals multiplicity' formulation (Problem 4.3) is violated by it, so the two problems must not be merged.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://publicatio.bibl.u-szeged.hu/12798/1/BaranCiezEgginkKowalskaNagyPierzcha%C5%82a_DRNA2017.pdf'
PDF_SHA256 = '9af6eed7392b8597512526b0c906a367a01764e20478f7424942c52b080509aa'
EVIDENCE = [(4, 'When is the best exponent a multiple of the multiplicity'), (4, 'the best exponent is also equal to twice the multiplicity')]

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
