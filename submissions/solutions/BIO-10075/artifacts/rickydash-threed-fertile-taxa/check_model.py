"""Reconstruct the paired treatment holdout directly from v003 using a design matrix."""
import argparse
import hashlib
import json
from pathlib import Path

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parent


def rebuild(source):
    with source.open("rb") as stream:
        expected = "0d5394fccceb37b9fd2d6957c0fc5f9f68ed16e19c192111bfeb034713f31f70"
        if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
            raise ValueError("Unexpected source hash")
    raw = pd.read_csv(source, usecols=["year","origSiteID","origBlockID","turfID","grazing","warming",
                                        "Namount_kg_ha_y","Nlevel","variable","value","species"])
    rates = raw.dropna(subset="Namount_kg_ha_y").groupby("Nlevel").Namount_kg_ha_y
    assert (rates.nunique() == 1).all()
    raw["dose"] = raw.Nlevel.map(rates.first())
    frame = raw[raw.year.isin([2019,2022]) & raw.grazing.isin(["I","C"])]
    keys = ["origSiteID","origBlockID","dose","warming","grazing","turfID","year"]
    censuses = frame[keys].drop_duplicates().set_index(keys)
    positive = frame[(frame.variable=="fertile") & (frame.value==1) & ~frame.species.str.startswith("Unknown")]
    counts = positive.groupby(keys).species.nunique().reindex(censuses.index, fill_value=0)
    counts = counts.unstack("year").reset_index()
    assert len(counts) == 80
    published = pd.read_csv(ROOT/"predictions.csv").set_index("turf")
    expected_metrics = json.loads((ROOT/"metrics.json").read_text())
    for site, turfs in counts.groupby("origSiteID"):
        blocks = sorted(turfs.origBlockID.unique())
        block_matrix = (turfs.origBlockID.values[:,None] == np.array(blocks)).astype(float)
        warm = (turfs.warming=="W").to_numpy(float)
        cut = (turfs.grazing=="I").to_numpy(float)
        # Each block has its own intercept and main contrasts. Only the
        # transplant-by-clipping interaction is shared across its origin site.
        design = np.column_stack([block_matrix,block_matrix*warm[:,None],block_matrix*cut[:,None],warm*cut])
        test = (turfs.dose > 0).to_numpy() & (warm*cut==1)
        assert test.sum() == 7 and np.linalg.matrix_rank(design[~test]) == 31
        for key, response in (("all",turfs[2022]-turfs[2019]),("post_only",turfs[2022])):
            beta = np.linalg.lstsq(design[~test],response.to_numpy()[~test],rcond=None)[0]
            predicted = design[test] @ beta
            observed = response.to_numpy()[test]
            result = expected_metrics[key][site]
            assert np.isclose(np.mean(abs(predicted-observed)),result["transferred_mae"],atol=1e-10,rtol=0)
            assert np.isclose(np.mean(predicted-observed),result["mean_error"],atol=1e-10,rtol=0)
            if key == "all":
                reference = published.loc[turfs.loc[test,"turfID"]]
                np.testing.assert_allclose(predicted,reference.transferred,atol=1e-10,rtol=0)
                np.testing.assert_array_equal(observed,reference.observed)
        print(f"{site}: held-out counts and predictions reproduced from raw data by least squares.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    rebuild(parser.parse_args().source)
