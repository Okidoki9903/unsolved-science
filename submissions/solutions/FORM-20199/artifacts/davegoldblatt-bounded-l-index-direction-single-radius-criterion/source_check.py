"""Open problems for entire functions of bounded index in direction

Theorem 1 from [1] establishes the criterion with a universal quantifier over R; the existential-R version is stated only as Conjecture 1 and left open.

Let L belong to the class Q^n_b and let F be entire on C^n with direction b. Per Problem 6 on PDF page 4, prove or refute: F has bounded L-index in direction b if and only if there exist one R > 0, P2(R) >= 1 and eta(R) in (0, R) such that for all z^0 in C^n and t_0 in C, some r in [eta(R), R] satisfies inequality (7), the max-versus-min bound for |F(z^0 + tb)| on the corresponding circle about t_0. Success is a proof of both directions or an explicit pair (F, L) violating one.

A valid counterexample is an entire F with L in Q^n_b for which inequality (7) holds for one specific R yet F has unbounded L-index in direction b. Showing that bounded index gives the inequality for some R is not progress, because Theorem 1 already gives it for every R; the open content is sufficiency from a single R.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://doi.org/10.15330/ms.43.1.103-109'
PDF_SHA256 = 'c56e005395935ba513afc075b5a908b5e441dd018837e3d46e6d6eebc8692e96'
EVIDENCE = [(4, 'Problem 6. Is Conjecture 1 true?'), (3, 'distinguished the universal quantifiers and the existential quantifiers')]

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
