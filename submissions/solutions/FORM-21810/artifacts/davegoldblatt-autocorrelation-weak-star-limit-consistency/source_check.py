"""The Inverse Problem of Pure Point Diffraction—Examples and Open Questions

The author proves that solution classes contain non-measures (only measures iff the supporting set is finite, Theorem 3.4). Consistency of a limit-defined autocorrelation is stated only as Conjecture 4.1, without proof.

Let (mu_n) be uniformly translation bounded measures on R^d, viewed as tempered distributions, each possessing a natural autocorrelation, and suppose their weak-* limit mu is again a translation bounded measure. Prove or refute Conjecture 4.1 (p. 14): for every Schwartz function f, the autocorrelation of mu evaluated at f equals the limit over n of the autocorrelations of mu_n evaluated at f. Success is a proof under exactly these hypotheses, or one explicit sequence meeting all of them for which the equality fails for some f.

The conjecture is the consistency check stated on p. 14: when the limit of the mu_n is itself a measure, the limit of their autocorrelations must equal the usual convolution autocorrelation of mu. A counterexample must meet every hypothesis at once: translation bounds uniform in n, a natural autocorrelation for each mu_n, and a translation bounded measure as the weak-* limit. A sequence whose translation bounds grow with n refutes nothing. The proved results that diffraction solution classes contain non-measures (Theorem 3.1 for delta_Z, Theorem 3.4 for any infinite supporting set) concern the inverse problem and are evidence neither for nor against this limit identity.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1303.3260'
PDF_SHA256 = '49d4f459a8f21b8eeb7dede42858df3ede5d01487037f14e63e1ad6cfd5919cd'
EVIDENCE = [(14, 'be a sequence of uniformly translation bounded'), (14, 'get via the usual convolution calculation')]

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
