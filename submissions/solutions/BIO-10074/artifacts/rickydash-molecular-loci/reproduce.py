"""Rebuild the relic-silverfish quartet diagnostic from the original Misof archive."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import shutil
import subprocess
import sys
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
SOURCE = "https://zenodo.org/api/records/4978370/files/Misof_et_al_Supplementary_Archives.tar.gz/content"
SHA256 = "a353ace752efefa75acbb24cc3bc858c31abe0b1b764dad56b12909d1ba9406c"


def fetch_source(path, url, expected_size, expected_sha):
    def verified(file):
        with file.open("rb") as fd:
            return (
                file.stat().st_size == expected_size
                and file_digest(fd, "sha256").hexdigest() == expected_sha
            )

    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        temp = path.with_suffix(".part")
        with urlopen(url, timeout=90) as source, temp.open("wb") as fd:
            shutil.copyfileobj(source, fd, length=4 * 1024 * 1024)
        if not verified(temp):
            raise ValueError("Unexpected archive download")
        temp.replace(path)
    elif not verified(path):
        raise ValueError("Source archive differs from original")
    return path.resolve()


def metrics(genes, final, trees):
    primary = next(
        q
        for q in genes["summaries"]
        if (q["panel"], q["encoding"], q["sensitivity"])
        == ("E1_O1_P1", "aa20", "all_usable")
    )

    def favors_silverfish(row):
        votes = row["informative_site_support"]
        return votes["TE_PO"] > max(votes["TO_EP"], votes["TP_EO"])

    counts = primary["gene_quartet_counts"]
    return dict(
        loci=genes["input_loci"],
        complete_loci=primary["selected_genes"],
        primary_silverfish=counts["TE_PO"],
        primary_basal=counts["TO_EP"],
        primary_winged=counts["TP_EO"],
        primary_optimal_ties=counts["tie"],
        primary_uninformative=counts["uninformative"],
        primary_no_complete_site=primary["genes_without_complete_site"],
        primary_support_sites=primary["informative_site_support"],
        panel_filter_encoding_summaries=len(genes["summaries"]),
        summaries_favoring_silverfish=sum(
            favors_silverfish(r) for r in genes["summaries"]
        ),
        final_c_columns=final["alignment_length"],
        final_c_summaries_favoring_silverfish=sum(
            favors_silverfish(r) for r in final["rows"]
        ),
        original_three_silverfish_clade_labels={
            r["file"]: r["focal_clade_bootstrap_label"] for r in trees["rows"]
        },
        original_tree_focal_subtrees={
            r["file"]: r["focal_subtree"] for r in trees["rows"]
        },
    )


def main(path, out):
    archive = fetch_source(path, SOURCE, 793910423, SHA256)
    labels = fetch_source(
        path.with_name("misof-pinned-names.json"),
        "https://raw.githubusercontent.com/OpenTreeOfLife/phylesystem-1/295e9f638d8a572ea04eb358c1c1314f313e2705/study/ot_11/ot_211/ot_211.json",
        53763,
        "7977d25e2ca652b9ecacaf51f99f784af72d58ddb7d2bfc3850f948bc1b2f8c7",
    )
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)

    def run(script, *args):
        subprocess.run([sys.executable, HERE / script, *args], check=True)

    inp = out / "focal_alignments.json.gz"
    run("extract_focal.py", "--archive", archive, "--out", inp)
    run("quartet_patterns.py", "--input", inp, "--out", out / "pattern_results")
    run(
        "final_c_sensitivity.py",
        "--archive",
        archive,
        "--labels",
        labels,
        "--out",
        out / "final_c_results",
    )
    run(
        "extract_author_trees.py", "--archive", archive, "--out", out / "original_trees"
    )
    run(
        "audit_author_trees.py",
        "--trees",
        out / "original_trees",
        "--out",
        out / "author_tree_results.json",
    )
    run("verify_quartets.py", "--bundle", out, "--archive", archive)
    run("verify_author_trees.py", "--bundle", out)
    load = lambda n: json.loads((out / n).read_text())
    result = metrics(
        load("pattern_results/results.json"),
        load("final_c_results/results.json"),
        load("author_tree_results.json"),
    )
    assert result == json.loads((HERE / "benchmark.json").read_text()), (
        "Archived quantitative benchmark differs"
    )
    (out / "benchmark.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    main(args.archive, args.out)
