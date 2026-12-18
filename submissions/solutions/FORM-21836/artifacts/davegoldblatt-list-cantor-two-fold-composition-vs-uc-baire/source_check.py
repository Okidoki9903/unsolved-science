"""An update on Weihrauch complexity, and some open questions

The survey reports as proved that List is strictly below its three-fold composition and that the latter equals UC_{N^N}. Whether the two-fold composition already attains that degree is stated as open; the excerpt contains no proofs.

Following Open Question 13 (PDF p.2), let List_{{0,1}^N} be the problem 'given a countable closed subset of Cantor space, find an enumeration of its elements', and let ⋆ denote the compositional (sequential) product of Weihrauch degrees. Decide whether List_{{0,1}^N} ⋆ List_{{0,1}^N} ≡_W UC_{N^N}. Success is either a proof of this Weihrauch equivalence or a proof that it fails.

Re-proving List * List * List ≡_W UC_{N^N} does not count: that is Theorem 10 (Kihara, Marcone & Pauly), which also puts a single List strictly below. Theorem 11 (DS * DS ≡_W C_{N^N}) shows that two compositions suffice for a different principle, but it does not transfer to List.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2008.11168'
PDF_SHA256 = 'f44c32a8ad227a49d7a7109c8b7dd7564274106f9c47f14eebd83ba6ba544477'
EVIDENCE = [(2, 'given a countable closed subset of Cantor space'), (2, 'We do know a few counterexamples to this')]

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
