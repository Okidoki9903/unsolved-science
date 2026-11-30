"""Thirty-Six Unsolved Problems in Number Theory

Answered in the source (comment (a), PDF page 26): no, n geometric progressions of integers cannot cover the positive integers. The source's argument is truncated in the excerpt. This card asks only for a reproduction. The starred follow-up names no class and is not treated as an open problem here.

Reproduction task (PDF page 26, comment (a)): prove that for every fixed n ≥ 1, no n geometric progressions of integers have a union containing every positive integer. The author's argument is cut off in the excerpt after its first sentence. The proof must therefore be self-contained and handle every admissible ratio. The starred necessary-and-sufficient-condition question on the same page is not part of this card.

The analogous statement fails for arithmetic progressions: the odd and the even positive integers are two arithmetic progressions whose union is every positive integer. Any argument that would also apply to arithmetic progressions is rejected, for example one using only that each sequence is infinite. A valid proof must use the sparsity of integer geometric progressions. With integer ratio |r| ≥ 2, a progression has O(log N) terms up to N. With any other ratio, it takes only finitely many integer values. Hence n progressions meet at most O(n log N) of the integers 1..N.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/math/0010143'
PDF_SHA256 = '8050b411475b2c7f622d3a7275c45ca935a957425e2b8fe1b5a0b729f3f37bc1'
EVIDENCE = [(26, 'cover all (positive) integers with n geometrical progressions'), (26, 'Let a1, ..., an be respectively the first')]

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
