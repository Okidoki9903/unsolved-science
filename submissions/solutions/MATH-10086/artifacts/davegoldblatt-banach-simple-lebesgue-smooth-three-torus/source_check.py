"""Banach's problem – is there an ergodic system with simple Lebesgue spectrum?

Claimed: existence of one smooth example on the three-torus with standard volume, settling the probability-preserving form with spectrum on the orthogonal complement of the constants. The excerpt addresses only that form; it makes no claim about other manifolds or other formulations. It shows no peer review or independent verification.

Record as a reported existence theorem: per Theorem 1.1, there are a C-infinity volume-preserving diffeomorphism T of the three-torus and a real mean-zero square-integrable f whose orbit {f∘T^n : n in Z} is an orthonormal basis of the mean-zero L2 space. The reviewer task is to verify both orthonormality and completeness of that orbit. Together they make the Koopman operator on the mean-zero space unitarily equivalent to multiplication by the coordinate on L2 of the circle with Haar measure, and force ergodicity.

An orthonormal orbit {f∘T^n} whose closed span is a proper subspace of the mean-zero space gives only a Lebesgue component, not simple Lebesgue spectrum, so it is insufficient. Asking for the property on all of L2 is rejected, because the constants are an invariant subspace on a probability space.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-smooth-three-torus-diffeomorphism-with-simple-Lebesgue-spectrum-September-23-2026/paper.pdf'
PDF_SHA256 = '0a6684b31440fc6b221df4abae9cf68ff989d6e4978cc53fa599fb4517b035c1'
EVIDENCE = [(1, 'restriction has a bilateral orthonormal orbit which is complete'), (1, 'constants form an invariant subspace')]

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
