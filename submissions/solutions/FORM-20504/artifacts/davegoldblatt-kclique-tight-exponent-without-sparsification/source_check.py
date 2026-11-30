"""09511 Open Problems – Parameterized complexity and approximation algorithms

Stated as known: n^(o(k)) lower bounds for k-clique and k-SUM under the Exponential Time Hypothesis. Open: the fine-grained exponent 2k/3 under the stronger CNF-SAT assumption. The excerpt also leaves open whether that assumption is equivalent to the k-SAT limit assumption.

From the section 'Reduction without Sparsification' (Mihai Pǎtraşcu): assume CNF SAT cannot be solved in 2^(αn) time for constant α < 1. Prove under this assumption that k-clique requires Ω(n^(2k/3)) time. The source names the main issue: the reduction must avoid the sparsification lemma, which is crucially needed in the current reductions. Success is a proof of this conditional lower bound by a reduction that keeps control of the constant in the exponent.

A proof that k-clique cannot be solved in n^(o(k)) time under the Exponential Time Hypothesis is insufficient: the source already states that bound as known, and it is the stronger CNF-SAT assumption that, in the source's words, gives a handle on the constant in the exponent. The source says Ω(n^(2k/3)) would be a tight bound if fast matrix multiplication takes quadratic time, so tightness is conditional and establishing a matching upper bound is not part of the task.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol09511/DagSemProc.09511.3/DagSemProc.09511.3.pdf'
PDF_SHA256 = 'd73603539b488d4d140a8a44185fa255ec6cdc1f3ce7fb09b04e2736e953cb34'
EVIDENCE = [(1, 'Can we prove that k-clique requires'), (1, 'The main issue is to avoid the sparsification lemma')]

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
