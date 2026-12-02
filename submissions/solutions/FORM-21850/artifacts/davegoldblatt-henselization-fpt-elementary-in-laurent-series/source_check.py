"""Model theory of tame valued fields and beyond: recent developments and open questions

Established: existential closedness (Theorem 10, Kuhlmann 2016) and elementarity for the perfect-hull analogue (Jahnke–Kartas, cited as [17, Corollary 1.7.5]). Open per the survey: full elementarity of F_p(t)^h in F_p((t)).

Decide Open problem 6 (PDF page 9): with v_t the t-adic valuation, is the henselization (F_p(t)^h, v_t) an elementary substructure of (F_p((t)), v_t) as valued fields? Success is either a proof that every first-order valued-field formula with parameters from F_p(t)^h has the same truth value in both fields, or one explicit formula and parameter tuple from F_p(t)^h on which the two fields disagree. Theorem 10 (PDF page 8) may be assumed.

A purely existential formula cannot be the separating witness, because Theorem 10 already gives that (k(t), v_t)^h is existentially closed in (k((t)), v_t) for every field k; any disproof needs quantifier alternation. The Jahnke–Kartas result that F_p(t^{1/p^∞})^h is elementary in F_p((t))^{1/p^∞} concerns the perfect hulls and does not answer the question as stated.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2512.06386'
PDF_SHA256 = '674297328d51e3bb98e9bbe3640f3a0310c19b846746f62f1b603f5303ca1ecc'
EVIDENCE = [(9, 'an elementary substructure of Fp ((t))'), (8, 'Let k be an arbitrary field')]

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
