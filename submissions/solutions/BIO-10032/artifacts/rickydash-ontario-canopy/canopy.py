"""Compare archived forest-ring crossings with flanks in native Ontario lidar cells."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import shutil
import urllib.request

import numpy as np
from osgeo import gdal, osr

ROOT = Path(__file__).resolve().parent
gdal.UseExceptions()

# Native embedded map pixels (x to the right, y down), tick centres and grid labels.
# Both figures are unrotated NAD83 / UTM zone 17N (EPSG:26917).
TICKS = {
    "Bean": ((132.5, 516, 293700, 294300), (71, 454.5, 5550200, 5549600)),
    "Thorn North": ((247, 891.5, 450500, 451500), (160, 482, 5403000, 5402500)),
}
SHIFTS = (-100, -10, -5, 0, 5, 10, 100)


def read_rows(filename):
    with (ROOT / filename).open(newline="") as source:
        return list(csv.DictReader(source))


def register(anchors, crossing):
    site = crossing["ring"]
    points = [p for p in anchors if (p["ring"], p["axis"]) == (site, crossing["axis"])]
    distances = np.array([float(p["chainage_m"]) for p in points])
    coordinates = []
    for name, (pixel_a, pixel_b, coord_a, coord_b) in zip(("pixel_x", "pixel_y"), TICKS[site]):
        pixels = np.array([float(p[name]) for p in points])
        coordinates.append(coord_a + (pixels - pixel_a) * (coord_b - coord_a) / (pixel_b - pixel_a))
    coordinates = np.array(coordinates).T
    design = np.column_stack((distances, np.ones(len(points))))
    fitted = np.array([p["role"] == "fit" for p in points])
    slope, intercept = np.linalg.lstsq(design[fitted], coordinates[fitted], rcond=None)[0]
    residual = np.linalg.norm(design @ [slope, intercept] - coordinates, axis=1)
    if max(residual) > 3.0 or abs(np.linalg.norm(slope) - 1) > 0.04:
        raise ValueError(f"Map/station mismatch at {site} {crossing['axis']}: {residual}")
    edges = [float(crossing[k]) for k in ("chainage_a_m", "chainage_b_m")]
    mid = np.mean(edges)
    center = mid * slope + intercept
    outward = np.sign(mid) * slope / np.linalg.norm(slope)
    return center, outward, abs(edges[0] - edges[1]), float(max(residual[~fitted]))


def source_tiles(cache, fetch):
    sources = json.loads((ROOT / "repro.json").read_text())["datasets"]
    tiles = {}
    for src in sources:
        if not src["url"].endswith(".tif"):
            continue
        filename = src["url"].rsplit("/", 1)[-1]
        path = cache / filename
        if not path.exists() and fetch:
            cache.mkdir(parents=True, exist_ok=True)
            partial = path.with_suffix(".part")
            with urllib.request.urlopen(src["url"], timeout=120) as response, partial.open("wb") as dest:
                shutil.copyfileobj(response, dest)
            with partial.open("rb") as stream:
                if hashlib.file_digest(stream, "sha256").hexdigest() != src["sha256"]:
                    raise ValueError(f"Source version changed: {filename}")
            partial.replace(path)
        with path.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != src["sha256"]:
                raise ValueError(f"Source checksum mismatch: {filename}")
        if not filename.endswith("_Canopy.tif"):
            continue
        ds = gdal.Open(str(path), gdal.GA_ReadOnly)
        x, dx, rx, top, ry, dy = ds.GetGeoTransform()
        assert (dx, dy, rx, ry, ds.RasterXSize, ds.RasterYSize) == (0.5, -0.5, 0, 0, 2000, 2000)
        assert ds.GetSpatialRef().GetName() == "NAD83(CSRS) / UTM zone 17N"
        tiles[(int(x), int(top - 1000))] = ds
    return tiles


def datum_transform(cache):
    osr.SetPROJSearchPaths([str(cache.resolve()), *osr.GetPROJSearchPaths()])
    options = osr.CoordinateTransformationOptions()
    options.SetOperation("+proj=pipeline +step +inv +proj=utm +zone=17 +ellps=GRS80 "
                         "+step +proj=hgridshift +grids=ca_nrc_ON83CSv1.tif "
                         "+step +proj=utm +zone=17 +ellps=GRS80")
    mapping_crs, lidar_crs = osr.SpatialReference(), osr.SpatialReference()
    mapping_crs.ImportFromEPSG(26917)
    lidar_crs.ImportFromEPSG(2958)
    return osr.CreateCoordinateTransformation(mapping_crs, lidar_crs, options)


def surface_window(tiles, center):
    # All nominal, shifted and flanking footprints fit inside this 384-m square.
    west, south = (np.floor(center).astype(int) - 192)
    east, north = west + 384, south + 384
    canvas = np.full((768, 768), np.nan)
    for (tile_west, tile_south), ds in tiles.items():
        left, right = max(west, tile_west), min(east, tile_west + 1000)
        bottom, top = max(south, tile_south), min(north, tile_south + 1000)
        if left >= right or bottom >= top:
            continue
        band = ds.GetRasterBand(1)
        block = band.ReadAsArray(int(2*(left-tile_west)), int(2*(tile_south+1000-top)),
                                 int(2*(right-left)), int(2*(top-bottom))).astype(float)
        block[block == band.GetNoDataValue()] = np.nan
        canvas[2*(north-top):2*(north-bottom), 2*(left-west):2*(right-west)] = block
    x = west + (np.arange(768) + 0.5) / 2
    y = north - (np.arange(768) + 0.5) / 2
    return canvas, x - center[0], y - center[1]


def analyze(cache, fetch=False):
    tiles = source_tiles(cache, fetch)
    transform = datum_transform(cache)
    anchors = read_rows("anchors.csv")
    results = []
    for crossing in read_rows("crossings.csv"):
        center, outward, width, error = register(anchors, crossing)
        shifted = np.array(transform.TransformPoint(*(center + outward))[:2])
        center = np.array(transform.TransformPoint(*center)[:2])
        outward = (shifted - center) / np.linalg.norm(shifted - center)
        surface, x, y = surface_window(tiles, center)
        along = outward[0] * x + outward[1] * y[:, None]
        across = -outward[1] * x + outward[0] * y[:, None]
        strip = (np.abs(across) >= 12) & (np.abs(across) < 32)
        for shift in SHIFTS:
            row = {"ring": crossing["ring"], "axis": crossing["axis"], "shift_m": shift,
                   "easting": round(center[0], 3), "northing": round(center[1], 3),
                   "holdout_error_m": round(error, 3)}
            for name, offset in (("inner", -40), ("rim", 0), ("outer", 40)):
                displacement = along - shift - offset
                mask = strip & (displacement >= -width/2) & (displacement < width/2)
                samples = surface[mask]
                valid = samples[np.isfinite(samples)]
                coverage = len(valid) / len(samples)
                if coverage < 0.9:
                    raise ValueError(f"Insufficient coverage {coverage:.3f} at {crossing}, {shift}, {name}")
                row[name] = float(np.median(valid))
                row[name + "_valid"] = len(valid)
                row[name + "_total"] = len(samples)
            row["rim_minus_flanks_m"] = row["rim"] - (row["inner"] + row["outer"]) / 2
            row["below_both"] = row["rim"] < min(row["inner"], row["outer"])
            results.append(row)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path, help="Directory for the original .tif files")
    parser.add_argument("--fetch", action="store_true", help="Download missing pinned Ontario files")
    parser.add_argument("--out", type=Path, help="Write all masks, counts and site effects to CSV")
    args = parser.parse_args()
    results = analyze(args.cache, args.fetch)
    if args.out:
        with args.out.open("w", newline="") as dest:
            writer = csv.DictWriter(dest, fieldnames=results[0].keys(), lineterminator="\n")
            writer.writeheader()
            writer.writerows(results)
    for site in TICKS:
        for shift in SHIFTS:
            rows = [r for r in results if r["ring"] == site and r["shift_m"] == shift]
            print(f"{site:12s} shift {shift:+4d} m  mean contrast {np.mean([r['rim_minus_flanks_m'] for r in rows]):+6.3f} m  "
                  f"lower than both {sum(r['below_both'] for r in rows)}/{len(rows)}")


if __name__ == "__main__":
    main()
