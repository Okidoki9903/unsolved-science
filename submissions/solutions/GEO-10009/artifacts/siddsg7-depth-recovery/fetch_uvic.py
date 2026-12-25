"""Fetch and cache selected public UVic NetCDF byte ranges."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

from scipy.io import netcdf_file


ROOT = "https://www.frdr-dfdr.ca/repo/files/8/published/publication_246/submitted_data"
FIELDS = ("O_temp", "O_sal", "O_dic", "O_alk", "O_po4", "O_phsur", "time")
FIXED = ("G_areaT", "G_kmt", "G_latT", "G_lonT", "depth", "depth_edges", "G_dzt")
PLAN = {
    "tavg.hist.nc": (0,),
    "tavg.2006_2300rcp26.nc": (9, 19, 29),
    "tavg.2006_2300rcp85.nc": (9, 19, 29),
    "tavg.2306_3000rcp26a.nc": (0, 4, 9, 14, 19, 29, 39, 49, 59, 69),
    "tavg.2306_3000rcp85a.nc": (0, 4, 9, 14, 19, 29, 39, 49, 59, 69)
}
ANNUAL = tuple(f"tsi.{suffix}.nc" for suffix in (
    "2006_2300rcp26", "2006_2300rcp85", "2306_3000rcp26a", "2306_3000rcp85a"
))


def fetch(cache, name, begin=None, size=None):
    target = cache / (name if begin is None else f"{name}.{begin}-{begin + size - 1}.part")
    if target.exists() and (size is None or target.stat().st_size == size):
        return target
    tmp = target.with_suffix(target.suffix + ".tmp")
    command = ["curl", "-fsSL", "--retry", "2", "--max-time", "45", "-D", "-", "-o", str(tmp)]
    if begin is not None:
        end = begin + size - 1
        command += ["-r", f"{begin}-{end}", "--max-filesize", str(size)]
    headers = subprocess.run(command + [f"{ROOT}/{name}"], check=True, capture_output=True).stdout
    if begin is not None:
        if not re.search(rb"(?im)^Content-Range: bytes " + f"{begin}-{end}/".encode(), headers):
            raise RuntimeError(f"Incorrect range from data server for {name} at {begin}.")
        if tmp.stat().st_size != size:
            raise RuntimeError(f"Incorrect byte count for {name} at {begin}.")
    tmp.replace(target)
    return target


class Header(netcdf_file):
    """Read classic metadata from an intentionally short slice."""
    def _read_var_array(self):
        if self.fp.read(4) != b"\x00\x00\x00\x0b":
            raise ValueError("Expected a NetCDF variable list.")
        self.header = {var[0]: var[1:] for var in (self._read_var() for _ in range(self._unpack_int()))}


def header_and_ranges(cache, name, schedule):
    header = fetch(cache, name, 0, 65536)
    with Header(header, "r", mmap=False) as source:
        layout = source.header
        record_size = sum(v[-1] for v in layout.values() if v[1] and v[1][0] is None)
        static_begin = min(layout[field][-2] for field in FIXED)
        static_end = max(layout[field][-2] + layout[field][-1] for field in FIXED)
        yield cache, name, static_begin, static_end - static_begin
        time_start = layout["time"][-2]
        ph_end = layout["O_phsur"][-2] + layout["O_phsur"][-1]
        hydro_start = min(layout[field][-2] for field in FIELDS[:5])
        hydro_end = max(layout[field][-2] + layout[field][-1] for field in FIELDS[:5])
        for step in schedule:
            assert step < source._recs
            offset = step * record_size
            yield cache, name, time_start + offset, layout["time"][-1]
            yield cache, name, ph_end - layout["O_phsur"][-1] + offset, layout["O_phsur"][-1]
            yield cache, name, hydro_start + offset, hydro_end - hydro_start


def main():
    cache = Path(sys.argv[1])
    cache.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        headers = [pool.submit(fetch, cache, name, 0, 65536) for name in PLAN]
        annual = [pool.submit(fetch, cache, name) for name in ANNUAL]
        for job in headers + annual:
            job.result()
        ranges = [args for name, times in PLAN.items() for args in header_and_ranges(cache, name, times)]
        for number, result in enumerate(pool.map(lambda job: fetch(*job), ranges), 1):
            if number % 25 == 0 or number == len(ranges):
                print(f"Verified {number}/{len(ranges)} public byte ranges", flush=True)


if __name__ == "__main__":
    main()
