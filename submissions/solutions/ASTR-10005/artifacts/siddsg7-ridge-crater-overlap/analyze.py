"""Compare the spatial support of the published Iapetus ridge and crater figures."""

import argparse
import csv
import hashlib
import json
from fractions import Fraction as F
from io import BytesIO
from pathlib import Path
import tarfile

from PIL import Image


RIDGE_HASH = "da837832055ab6280a69c08ecd625c4ba55b3505129342322fd31f10e35767de"


def read_craters(path):
    with path.open() as stream:
        for row in csv.DictReader(stream):
            x2, y2, x3, y3 = (F(row[key]) for key in ("fig2_x", "fig2_y", "fig3_x", "fig3_y"))
            yield int(row["id"]), {
                "fig2": ((180 + (x2 - 37) * 360 / 971) % 360, (248 - y2) * 180 / 480),
                "fig3": ((x3 - 63) * 360 / 704, (F("209.5") - y3) * 180 / 400),
            }


def longitudes(image, contrast, count):
    colors = image.load()
    columns = [x for x in range(206, 1433)
               if sum(max(colors[x, y]) - min(colors[x, y]) >= contrast
                      for y in range(336, 417)) >= count]
    return tuple((180 + F((x - 206) * 360, 1226)) % 360 for x in columns)


def distance(lon, supported):
    return min(abs((lon - p + 180) % 360 - 180) for p in supported)


def membership(points, support, latitude_limit, longitude_buffer, margin=F(0)):
    return {
        view: [key for key, position in points
               if abs(position[view][1]) + margin <= latitude_limit
               and distance(position[view][0], support) + margin <= longitude_buffer]
        for view in ("fig2", "fig3")
    }


def per_point(points, support):
    for key, position in points:
        lat2, lat3 = (position[name][1] for name in ("fig2", "fig3"))
        yield str(key), {
            "fig2_minus_fig3_latitude_deg": float(lat2 - lat3),
            "coordinates": {
                name: {"E": float(lon), "N": float(lat), "nearest_ridge_mark_longitude_deg":
                       float(distance(lon, support))}
                for name, (lon, lat) in position.items()
            },
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arxiv_source", type=Path)
    args = parser.parse_args()
    with tarfile.open(args.arxiv_source, "r:*") as archive:
        png = archive.extractfile("Fig1.png").read()
    assert hashlib.sha256(png).hexdigest() == RIDGE_HASH
    source = Image.open(BytesIO(png)).convert("RGB")
    assert source.size == (1582, 790)
    points = tuple(read_craters(Path(__file__).with_name("points.csv")))
    assert len(points) == len({key for key, _ in points}) == 23
    support = longitudes(source, 120, 10)
    matched = membership(points, support, 10, 2)
    assert matched["fig2"] == matched["fig3"] == [9, 10, 11, 14, 15, 17, 18, 24, 48]
    controls = {}
    for contrast, count in ((80, 5), (120, 10), (180, 15)):
        sample = longitudes(source, contrast, count)
        controls[f"contrast_{contrast}_count_{count}"] = {
            "colored_plot_columns": len(sample), "matched_at_10_lat_2_lon_deg":
                membership(points, sample, 10, 2),
        }
    results = {
        "mask_sensitivity": controls,
        "robust_10_lat_2_lon_with_quarter_degree_perturbation":
            membership(points, support, 10, 2, F(1, 4)),
        "buffer_sensitivity": {
            str(d): membership(points, support, 10, d) for d in (1, 2, 3, 5)
        },
        "latitude_sensitivity": {
            str(l): membership(points, support, l, 2) for l in (5, 10, 15, 20)
        },
        "crater_estimates": dict(per_point(points, support)),
        # Markov bounds on the shifted variables use the printed central estimates.
        "triangular_face_max_fraction_at_least_25_deg_from_means_and_minima": {
            direction: float((mean - low) / (25 - low))
            for direction, mean, low in (
                ("north", F("15.2"), F("3.8")), ("south", F("16.5"), F("2.7"))
            )
        },
    }
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
