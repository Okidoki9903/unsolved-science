"""Independent implementation using vector footprints and GDAL rasterization."""
import argparse
import csv
from collections import defaultdict
import hashlib
import json
import math
from pathlib import Path
from statistics import mean, median

from osgeo import gdal, ogr, osr

gdal.UseExceptions()
ROOT = Path(__file__).resolve().parent


def read(name):
    with (ROOT / name).open(newline="") as file:
        return list(csv.DictReader(file))


def locate(crossing, points, interpolate):
    site, axis = crossing["ring"], crossing["axis"]
    bounds = tuple(float(crossing[k]) for k in ("chainage_a_m", "chainage_b_m"))
    at = mean(bounds)
    stations = []
    for point in points:
        if (point["ring"], point["axis"]) != (site, axis):
            continue
        if not interpolate and point["role"] != "fit":
            continue
        x, y = float(point["pixel_x"]), float(point["pixel_y"])
        if site == "Bean":
            e = 293700 + (x - 132.5) * 600 / 383.5
            n = 5550200 - (y - 71) * 600 / 383.5
        else:
            e = 450500 + (x - 247) * 1000 / 644.5
            n = 5403000 - (y - 160) * 500 / 322
        stations.append((float(point["chainage_m"]), e, n))
    if interpolate:
        stations = [max(z for z in stations if z[0] <= at), min(z for z in stations if z[0] >= at)]
    ds, es, ns = zip(*stations)
    dbar = mean(ds)
    ss = sum((d - dbar)**2 for d in ds)
    ve = sum((d-dbar)*(e-mean(es)) for d,e in zip(ds,es)) / ss
    vn = sum((d-dbar)*(n-mean(ns)) for d,n in zip(ds,ns)) / ss
    sign = math.copysign(1, at)
    return (mean(es)+(at-dbar)*ve, mean(ns)+(at-dbar)*vn,
            sign*ve/math.hypot(ve,vn), sign*vn/math.hypot(ve,vn), abs(bounds[1]-bounds[0]))


def footprints(east, north, dx, dy, shift, width):
    polys = ogr.Geometry(ogr.wkbMultiPolygon)
    for near, far in ((-32, -12), (12, 32)):
        ring = ogr.Geometry(ogr.wkbLinearRing)
        corners = ((-1, near), (1, near), (1, far), (-1, far), (-1, near))
        for end, offset in corners:
            t = shift + end * width / 2
            ring.AddPoint_2D(east + t*dx - offset*dy, north + t*dy + offset*dx)
        p = ogr.Geometry(ogr.wkbPolygon)
        p.AddGeometry(ring)
        polys.AddGeometry(p)
    return polys


def sample(mosaic, crs, shape):
    xmin, xmax, ymin, ymax = shape.GetEnvelope()
    left, top = math.floor(xmin), math.ceil(ymax)
    width, height = 2*(math.ceil(xmax)-left), 2*(top-math.floor(ymin))
    vector = ogr.GetDriverByName("Memory").CreateDataSource("")
    layer = vector.CreateLayer("plots", crs, ogr.wkbMultiPolygon)
    feature = ogr.Feature(layer.GetLayerDefn())
    feature.SetGeometry(shape)
    layer.CreateFeature(feature)
    mask = gdal.GetDriverByName("MEM").Create("", width, height, 1, gdal.GDT_Byte)
    mask.SetGeoTransform((left, .5, 0, top, 0, -.5))
    mask.SetSpatialRef(crs)
    gdal.RasterizeLayer(mask, [1], layer, burn_values=[1])
    selected = mask.ReadAsArray() == 1
    west, _, _, max_north, _, _ = mosaic.GetGeoTransform()
    band = mosaic.GetRasterBand(1)
    heights = band.ReadAsArray(round(2*(left-west)), round(2*(max_north-top)), width, height)
    values = [float(v) for v in heights[selected] if math.isfinite(v) and v != band.GetNoDataValue()]
    return median(values), len(values), int(selected.sum())


def verify(cache, interpolate):
    datasets = json.loads((ROOT/"repro.json").read_text())["datasets"]
    rasters = []
    for item in datasets:
        name = item["url"].rsplit("/", 1)[-1]
        if not name.endswith(".tif"):
            continue
        path = cache / name
        with path.open("rb") as stream:
            assert hashlib.file_digest(stream, "sha256").hexdigest() == item["sha256"]
        if name.endswith("_Canopy.tif"):
            rasters.append(str(path))
    rasters.sort()
    srs = osr.SpatialReference()
    srs.ImportFromEPSG(2958)
    # Native grids are identical. 2018 GeoTIFFs have an older WKT spelling of CSRS.
    options = gdal.BuildVRTOptions(allowProjectionDifference=True, outputSRS=srs.ExportToWkt())
    mosaic = gdal.BuildVRT("", rasters, options=options)
    osr.SetPROJSearchPaths([str(cache.resolve()), *osr.GetPROJSearchPaths()])
    config = osr.CoordinateTransformationOptions()
    config.SetOperation("+proj=pipeline +step +inv +proj=utm +zone=17 +ellps=GRS80 "
                        "+step +proj=hgridshift +grids=ca_nrc_ON83CSv1.tif "
                        "+step +proj=utm +zone=17 +ellps=GRS80")
    src = osr.SpatialReference()
    src.ImportFromEPSG(26917)
    transform = osr.CreateCoordinateTransformation(src, srs, config)
    expected = {(r["ring"], r["axis"], int(r["shift_m"])): r for r in read("contrasts.csv")}
    estimates = defaultdict(list)
    for crossing in read("crossings.csv"):
        site, axis = crossing["ring"], crossing["axis"]
        x, y, u, v, w = locate(crossing, read("anchors.csv"), interpolate)
        e, n, _ = transform.TransformPoint(x,y)
        e1, n1, _ = transform.TransformPoint(x+u,y+v)
        length = math.hypot(e1-e,n1-n)
        for shift in ((0,) if interpolate else (-100,-10,-5,0,5,10,100)):
            row = expected[site,axis,shift]
            heights = []
            for label, offset in (("inner",-40), ("rim",0), ("outer",40)):
                geom = footprints(e,n,(e1-e)/length,(n1-n)/length,offset+shift,w)
                h, valid, total = sample(mosaic,srs,geom)
                if not interpolate:
                    assert (valid,total) == (int(row[label+"_valid"]),int(row[label+"_total"])), (site,axis,shift,label)
                    assert abs(h-float(row[label])) < 2e-6, (site,axis,shift,label,h)
                heights.append(h)
            inside, rim, outside = heights
            estimates[site,shift].append((rim-(inside+outside)/2,rim<min(inside,outside)))
    for (site, shift), group in estimates.items():
        if shift == 0:
            print(f"{site}: {mean(r[0] for r in group):+.4f} m, {sum(r[1] for r in group)}/4 below both")
    if not interpolate:
        print(f"Verified {len(expected)*3} footprint medians and their valid/total cell counts.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("--interpolate", action="store_true", help="Use the two bracketing map stations, including unused check stations")
    args = parser.parse_args()
    verify(args.cache, args.interpolate)
