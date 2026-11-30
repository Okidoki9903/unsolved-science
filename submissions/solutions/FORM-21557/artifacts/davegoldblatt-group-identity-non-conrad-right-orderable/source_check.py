"""Unsolved problems in ordered and orderable groups

The survey reports the amenable-case theorem and Navas's remark that no example seemed to be known as of 2009. It asserts neither existence nor non-existence of such a group.

A right order on a group is Conrad if 1 < f < g implies f g^m f^{-1} > g for some positive integer m (p. 10; m = 2 always suffices). Following the comment on 2.35 (p. 16), either construct a right-orderable group G satisfying a nontrivial group identity such that no right order on G is Conrad, or prove every right-orderable group satisfying such an identity admits a Conrad right order. A construction must state the identity, prove right-orderability, and show every right order on G has a pair f, g violating the Conrad condition.

Any amenable candidate is rejected, since every right-orderable amenable group is Conrad right-orderable (Witte Morris [72]); a counterexample must be a non-amenable group satisfying an identity. Exhibiting one non-Conrad right order on G is also insufficient, because the property requires that no right order on G is Conrad.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/0906.2621'
PDF_SHA256 = 'f1972d4fcf280e2b717aab6281c4fb30e0c8a80dabf3668e6759f6294f7c0ccc'
EVIDENCE = [(16, 'known example of a right-orderable group satisfying a group identity'), (16, 'Every right-orderable amenable group is Conrad right-orderable')]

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
