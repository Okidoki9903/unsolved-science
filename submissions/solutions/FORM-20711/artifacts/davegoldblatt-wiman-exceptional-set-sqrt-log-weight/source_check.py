"""Erdős-Macintyre type theorem’s for multiple Dirichlet series: exceptional sets and open problems

The authors pose Question 1 as open. Their proved results (three propositions and one theorem) concern exceptional sets for multiple Dirichlet series in a special case, not this one-variable question.

Following Question 1 on PDF page 2 (journal p. 213): let E be a set of the form specified in Problem 1, a union of closed intervals [a_n, b_n], with the integral over E of ln^{1/2} r d ln r finite, and fix ε > 0. Decide whether there is always an entire function f for which E is exceptional in Wiman's inequality for that ε (the inequality with exponent 1/2 + ε on ln µ_f(r), in the paper's notation). Success is either a construction that works for every such E or one explicit admissible E for which no entire function works. The statement must say whether 'exceptional' means E equals the failure set or only contains it, since the excerpt does not settle this.

The note on PDF page 2 (journal p. 213) citing [4,5] gives, for each ε, one function f and one set E1 on which the reverse inequality holds with divergent integral of (ln µ_f)^{1/2+ε} d ln r. That is existence of some pair (f, E1), not a function for a prescribed E, so it does not answer Question 1, which quantifies over every admissible E.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://matstud.org.ua/ojs/index.php/matstud/article/download/382/173'
PDF_SHA256 = '3f994c0abfc9aaa4327692dd55e45e901c0e41fb7caf3cdf96afb53591b98e61'
EVIDENCE = [(2, 'Is there an entire function f for each set E'), (2, 'there exist an entire function f and a set')]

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
