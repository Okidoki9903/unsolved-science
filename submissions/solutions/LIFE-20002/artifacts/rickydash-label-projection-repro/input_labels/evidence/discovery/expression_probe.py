"""Controlled synthetic method-boundary probe; not a native task pipeline run."""
import json
import platform
from pathlib import Path
import numpy as np
import pandas as pd
import sklearn
from sklearn.neighbors import KNeighborsClassifier

labels = pd.Series(pd.Categorical([None] * 5 + ["A"] * 5))
x_train = np.array([[-0.4], [-0.2], [0.0], [0.2], [0.4], [99.6], [99.8], [100.0], [100.2], [100.4]])
x_query = np.array([[0.0], [100.0]])
coerced = labels.astype(str)
model = KNeighborsClassifier().fit(x_train, coerced)
distribution = labels.value_counts()
distribution = distribution / distribution.sum()
random_reference = np.random.RandomState(123).choice(distribution.index, size=2, replace=True, p=distribution)
result = {
    "kind": "synthetic method-boundary expression probe, not a native full component",
    "versions": {"python": platform.python_version(), "numpy": np.__version__, "pandas": pd.__version__, "scikit_learn": sklearn.__version__},
    "source_commit": "f37b6048a071ee81280b05e4b5c582903fa6287b",
    "source_paths": ["src/methods/knn/script.py", "src/control_methods/random_labels/script.py", "src/control_methods/majority_vote/script.py"],
    "null_training_labels": int(labels.isna().sum()),
    "observed_nonnull_training_labels": labels.dropna().astype(str).unique().tolist(),
    "coerced_training_labels": coerced.tolist(),
    "fitted_classes": model.classes_.tolist(),
    "knn_prediction": model.predict(x_query).tolist(),
    "majority_prediction": [str(labels.value_counts().index[0])] * 2,
    "random_distribution": {str(k): float(v) for k, v in distribution.items()},
    "random_prediction_controlled_reference": random_reference.tolist(),
    "limitations": "Uses exact fitting and frequency expressions from source on constructed arrays. Does not exercise H5AD I/O, processor, native wrapper, schema validator, or metric components; those require later confirmation."
}
assert result["knn_prediction"] == ["nan", "A"]
assert result["random_prediction_controlled_reference"] == ["A", "A"]
assert result["fitted_classes"] == ["A", "nan"]
Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
