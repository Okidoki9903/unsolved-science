"""Reconstruct every tolerance-study prediction without reading the study analysis."""
import argparse
import csv
import gzip
import hashlib
import io
import json
import platform
import warnings
from pathlib import Path

import h5py
import numpy as np
import scipy
import sklearn
import threadpoolctl
from scipy.linalg import eigh, svd
from scipy.sparse import csr_matrix
from sklearn.exceptions import ConvergenceWarning
from sklearn.linear_model import LogisticRegression

STUDIES = {
    "human_immune": ("cxg_immune_cell_atlas_subsample", "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c",
                     ("A29", "A31", "A35")),
    "mouse_pancreatic_islet": ("cxg_mouse_pancreas_atlas_subsample", "a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e",
                              tuple("mouse_pancreatic_islet_atlas_Hrovatin__Fltp_2y__" + s for s in
                                    ("MUC13974", "MUC13975", "MUC13976"))),
}
PATHS = ("scipy_gram", "numpy_gram", "feature_svd")
PANELS = ("all_prepared", "frozen_hvg")
COUNTS = (10, 20, 30, 40, 50)
ARMS = ("all_cells", "training_cells")
TOLS = {"default_tolerance": 1e-4, "stricter_tolerance": 1e-8}
HEADER = ("dataset", "batch", "cell_id", "panel", "components", "tolerance", "arm",
          "algorithm", "prediction", "top_two_probability_margin")


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def decode(column, ix=slice(None)):
    if isinstance(column, h5py.Group):
        codes = column["codes"][ix]
        assert (codes >= 0).all()
        return column["categories"].asstr()[:][codes]
    return column.asstr()[ix]


def projections(x, rows, method):
    center = x[rows].mean(axis=0)
    fitted = x[rows] - center
    if method == "feature_svd":
        _, singular, right = svd(fitted, full_matrices=False, lapack_driver="gesdd")
        eigen = singular**2
        axes = {k: right[:k].T for k in COUNTS}
    else:
        eigensolver = eigh if method == "scipy_gram" else np.linalg.eigh
        eigen, left = eigensolver(fitted @ fitted.T)
        eigen = eigen[::-1]
        axes = {k: (fitted.T @ left[:, -k:][:, ::-1]) / np.sqrt(eigen[:k]) for k in COUNTS}
    assert all(eigen[k-1] > eigen[k] > 0 for k in COUNTS)
    return {k: (x - center) @ axes[k] for k in COUNTS}


def fit_all(human, mouse, output):
    kwargs = LogisticRegression(max_iter=5000).get_params()
    strict = LogisticRegression(max_iter=5000, tol=1e-8).get_params()
    assert kwargs["tol"] == TOLS["default_tolerance"] and kwargs["max_iter"] == 5000
    assert {k for k in kwargs if kwargs[k] != strict[k]} == {"tol"}
    results, records, sample_order, sources = {}, [], {}, {}
    for study, path in zip(STUDIES, (human, mouse), strict=True):
        identifier, expected, batches = STUDIES[study]
        assert digest(path) == expected
        with h5py.File(path, "r") as h:
            assert decode(h["uns/dataset_id"], ()) == identifier
            ids = decode(h["obs"][h["obs"].attrs["_index"]])
            groups = decode(h["obs/batch"])
            features = decode(h["var"][h["var"].attrs["_index"]])
            mask = h["var/hvg"][:]
            assert len(ids) == len(set(ids)) == 600 and set(groups) == set(batches)
            assert len(features) == len(set(features)) == 1500 and mask.dtype == np.dtype(bool)
            assert mask.shape == (1500,) and int(mask.sum()) == 1000
            layer = h["layers/normalized"]
            assert layer.attrs["encoding-type"] == "csr_matrix"
            matrix = csr_matrix((layer["data"][:], layer["indices"][:], layer["indptr"][:]),
                                shape=layer.attrs["shape"]).toarray().astype(np.float64)
            assert matrix.shape == (600,1500) and np.isfinite(matrix).all()
            sources[study] = {"sha256": expected, "dataset_id": identifier,
                              "cell_order_sha256": hashlib.sha256("\n".join(ids).encode()).hexdigest(),
                              "feature_order_sha256": hashlib.sha256("\n".join(features).encode()).hexdigest(),
                              "hvg_order_sha256": hashlib.sha256("\n".join(features[mask]).encode()).hexdigest()}
            for batch in batches:
                sample_order[study,batch] = ids[groups == batch].tolist()
            for panel in PANELS:
                x = matrix if panel == PANELS[0] else matrix[:, mask]
                for method in PATHS:
                    pooled = projections(x, np.arange(len(ids)), method)
                    for batch in batches:
                        reference, query = np.flatnonzero(groups != batch), np.flatnonzero(groups == batch)
                        ref_labels = decode(h["obs/cell_type"], reference)
                        restricted = projections(x, reference, method)
                        for k in COUNTS:
                            for arm, features_by_count in zip(ARMS, (pooled, restricted), strict=True):
                                z = features_by_count[k]
                                for name in TOLS:
                                    model = (LogisticRegression(max_iter=5000) if name == "default_tolerance"
                                             else LogisticRegression(max_iter=5000, tol=1e-8))
                                    with warnings.catch_warnings(record=True) as ws:
                                        warnings.simplefilter("always")
                                        model.fit(z[reference], ref_labels)
                                        pred = model.predict(z[query])
                                        probs = model.predict_proba(z[query])
                                    warned = any(issubclass(w.category, ConvergenceWarning) for w in ws)
                                    assert np.array_equal(pred, model.classes_[probs.argmax(axis=1)])
                                    assert np.allclose(probs.sum(axis=1), 1, atol=1e-13, rtol=0)
                                    top = np.partition(probs, -2, axis=1)[:, -2:]
                                    margins = top[:,1] - top[:,0]
                                    assert np.all((margins >= 0) & (margins <= 1))
                                    key = study,batch,panel,k,name,arm,method
                                    assert key not in results
                                    results[key] = (pred.tolist(), margins.tolist())
                                    records.append({"dataset": study, "batch": batch, "panel": panel,
                                                    "components": k, "tolerance": name, "arm": arm,
                                                    "algorithm": method, "n_iter": int(max(model.n_iter_)),
                                                    "convergence_warning": bool(warned)})
    # Save every prediction and probability margin before any held-out truth is opened for scoring.
    output.mkdir(parents=True, exist_ok=True)
    raw = io.StringIO(newline="")
    write = csv.writer(raw, lineterminator="\n")
    write.writerow(HEADER)
    n = 0
    for study, (_, _, batches) in STUDIES.items():
        for batch in batches:
            ids = sample_order[study,batch]
            for panel in PANELS:
                for k in COUNTS:
                    for name in TOLS:
                        for arm in ARMS:
                            for method in PATHS:
                                pred, margins = results[study,batch,panel,k,name,arm,method]
                                for cell, label, margin in zip(ids,pred,margins,strict=True):
                                    write.writerow((study,batch,cell,panel,k,name,arm,method,label,repr(margin)))
                                    n += 1
    assert n == 144000 and len(records) == len(results) == 720
    (output/"independent-predictions.csv.gz").write_bytes(gzip.compress(raw.getvalue().encode(), mtime=0))
    software = {"python":platform.python_version(),"h5py":h5py.__version__,"numpy":np.__version__,
                "scipy":scipy.__version__,"scikit_learn":sklearn.__version__,
                "threadpoolctl":threadpoolctl.__version__,"blas_threads":1}
    data = {"source": sources, "software":software, "fits":records,
            "predictions_and_margins":n, "prediction_sha256":digest(output/"independent-predictions.csv.gz")}
    (output/"independent-fits.json").write_text(json.dumps(data, sort_keys=True, indent=2)+"\n")
    print(json.dumps({"fits":len(records),"predictions_and_margins":n,"prediction_sha256":data["prediction_sha256"]}))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with Python assertions enabled.")
    parser = argparse.ArgumentParser()
    for arg in ("human", "mouse", "output"):
        parser.add_argument("--"+arg, type=Path, required=True)
    opts = parser.parse_args()
    with threadpoolctl.threadpool_limits(limits=1):
        fit_all(opts.human,opts.mouse,opts.output)
