"""Applying Saturation-Based Theorem Proving to Open Problems in Positive Implicational Logic

The authors establish that u1, u2 and u3 are not single axioms, and that the shortest single axioms have length 17 if and only if u4 is not one. The status of u4 is open; the authors suspect it is not a single axiom but could not show it.

Decide whether the formula u4 (given in the paper, not reproduced in the excerpt) is a single axiom for positive implication under modus ponens (condensed detachment), per Section 4, page 4. Success is one of two things. Either a derivation from u4 of a known axiom basis for positive implication, or a verified saturated clause set or countermodel showing that some genuine theorem of the logic is not derivable from u4, in the way reflexivity p(i(X,X)) is used against u1 in Section 2. A negative answer would also establish that the shortest single axioms have length 17.

A proof search from u4 that only produces ever longer formulae, or a finite-model search that finds nothing, does not count. The paper reports exactly that behaviour for the candidates and treats it as suggestive only; refutation needs a terminating saturation or an explicit countermodel.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://link.springer.com/content/pdf/10.1007/s10817-026-09752-1.pdf'
PDF_SHA256 = '7a40862c5e756db08b1b258f52518b679524b0bee551f06411177b4c9cca371d'
EVIDENCE = [(4, 'status as a single axiom for positive implication remains open'), (2, 'condensed detachment produce increasingly long')]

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
