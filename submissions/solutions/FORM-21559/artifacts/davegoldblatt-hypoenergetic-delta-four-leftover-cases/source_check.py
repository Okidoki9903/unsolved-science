"""Solutions of Some Unsolved Problems on Hypoenergetic Unicyclic, Bicyclic and Tricyclic Graphs †

The paper establishes nonexistence for exactly the twelve listed (class, n) pairs at maximum degree 4; existence for the remaining n at maximum degree at least 4 is Li and Ma's prior result, and the excerpt says nothing about maximum degree 3 or lower.

For maximum degree Δ=4, prove there is no hypoenergetic graph (E<n) in each of the twelve cases Li and Ma left open: unicyclic n=13; bicyclic n=8,10,11,12,14,15; tricyclic n=8,9,11,12,15. The paper's analysis enumerates the Δ=4 degree sequences (n1,n2,n3,n4) compatible with the vertex and edge counts, each with its sum of squared degrees. Examples are n1+n2+n3+n4=13 with n1+2n2+3n3+4n4=26 and 1≤n4≤4 (14 sequences, Table 1, page 3), and n1+n2+n3+n4=8 with n1+2n2+3n3+4n4=18 and 1≤n4≤3 (8 sequences, Table 2, page 3). Success = a nonexistence proof covering all twelve (class, n) pairs, with every admissible degree sequence in each pair handled, not only the rows of Tables 1 and 2.

A hypoenergetic graph in one of these classes and vertex counts with maximum degree 5 or more is not a counterexample. Li and Ma's result, as summarized in the abstract (page 1), already gives hypoenergetic unicyclic, bicyclic and tricyclic graphs for all n and Δ≥4 outside the listed Δ=4 cases. Existence at Δ≥5 is therefore consistent with Xiao and Deng's nonexistence at Δ=4. Only a hypoenergetic graph with Δ exactly 4 in one of the twelve listed (class, n) pairs would refute the paper.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://match.pmf.kg.ac.rs/electronic_versions/Match64/n1/match64n1_231-238.pdf'
PDF_SHA256 = '81db992ac33aa2f29e157af8b5039e9936d9e0e4356dacf747e2f7770ceb7d61'
EVIDENCE = [(3, 'the solutions of n1 , n2 , n3 , n4 are shown'), (1, 'did not determine whether or not there exist hypoenergetic graphs')]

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
