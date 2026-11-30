"""On an open question about the equivalence of monotone maximality and surjectivity condition in $\mathrm{CAT}(0)$ spaces: Negative and partially positive answers

Proved: the equivalence fails for Approaches A and B (Theorem 3.3), and holds for Approach C on Ω (Theorem 4.6) and in other special cases via flat slices. The excerpt does not settle Approach C on general complete CAT(0) spaces.

Restrict Question 1 to Approach C: X is a complete CAT(0) space and A : X ⇒ TX is a maximally monotone vector field. Decide whether A must satisfy the surjectivity condition, i.e. whether the resolvent J_A^λ(x) is nonempty for every x in X and every λ > 0. Success is either a proof valid for all complete CAT(0) spaces, or an explicit complete CAT(0) space X with a maximally monotone vector field A : X ⇒ TX and some x in X, λ > 0 with J_A^λ(x) empty. The converse direction (surjectivity implies maximality) is already known and does not count, and results confined to Ω (Theorem 4.6) or to the paper's flat-slice settings are already proved.

The constant operator Ax = {x*} of Theorem 3.3 is monotone with dom A = Ω, yet every monotone extension B has J_B^λ(O) empty for all λ > 0, so any formulation that includes Approaches A or B is false. A counterexample for Approach C must be a vector field into TX on a space other than Ω, where Theorem 4.6 already proves surjectivity.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2610.25080'
PDF_SHA256 = '77bd4f6f7df1b0e0cfafb327599eb502ae927deef329cdbf683f768b29331687'
EVIDENCE = [(3, 'surjectivity condition of A equivalent to its monotone maximality'), (6, 'gives a negative answer to Question 1')]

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
