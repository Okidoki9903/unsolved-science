"""Building an Internal Coding Agent at Zup: Lessons and Open Questions

The authors report from one internal agent (CodeGen at Zup) that tool specifications mattered more than prompt tuning. The design methodology is posed as open, with no metric or framework supplied.

Following Open Question 1 (Section 5, p. 7): for an LLM-based coding agent with the model and prompt held fixed, give principles, metrics, or an evaluation framework for tool manifests (tool descriptions, parameter schemas, error contracts) that reduces model misuse and increases correct invocation. Success is a stated, repeatable procedure that compares alternative manifests for the same tool, replacing the trial and error the authors describe.

Two cases fall outside the question. First, rewording the prompt while a tool's description, parameter schema and error contract stay unchanged is prompt tuning, which the authors set against tool specifications (Section 5, p. 7). Second, choosing between different tools, such as the abstract's string-replacement edit versus full-file rewrite, changes the tool rather than its manifest. A qualifying answer must rank alternative descriptions, schemas or error contracts for one and the same tool.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2604.09805'
PDF_SHA256 = '66031118d570eef52765cb595fd9af6bd7efa2bfe1dd34e8805d4451d34af331'
EVIDENCE = [(7, 'How should tool manifests be designed to minimize model misuse'), (7, 'there is no established methodology for designing tool')]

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
