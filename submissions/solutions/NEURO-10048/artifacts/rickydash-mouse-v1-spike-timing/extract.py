"""Extract eligible V1 spike times from byte ranges of pinned public NWB files."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import time

import fsspec
import h5py
import numpy as np
from urllib.request import Request, urlopen

FREQUENCIES = np.array([1, 2, 4, 8, 15])
UNITS = 16


def as_text(value):
    return value.decode() if isinstance(value, bytes) else str(value)


def choose_units(h5, sid):
    e = h5["general/extracellular_ephys/electrodes"]
    channels = {int(cid): (as_text(area), str(pid), as_text(name)) for cid, area, pid, name in
                zip(e["id"][:], e["location"][:], e["probe_id"][:], e["group_name"][:], strict=True)}
    u = h5["units"]
    ids = u["id"][:]
    peaks = u["peak_channel_id"][:]
    quality = ((u["quality"].asstr()[:] == "good") & (u["presence_ratio"][:] > 0.95)
               & (u["amplitude_cutoff"][:] < 0.1) & (u["isi_violations"][:] < 0.5))
    eligible = [i for i in np.flatnonzero(quality) if channels[int(peaks[i])][0] == "VISp"]
    rank = lambda i: sha256(f"{sid}/{ids[i]}".encode("ascii")).digest()
    selected = sorted(eligible, key=rank)[:UNITS]
    probe_tags = {x for i in selected for x in channels[int(peaks[i])][1:]}
    all_probes = {x for fields in channels.values() for x in fields[1:]}
    return selected, ids[selected].astype(np.int64), probe_tags, all_probes, len(eligible)


def get_trials(h5, selected_probes, known_probes):
    g = h5["intervals/drifting_gratings_presentations"]
    starts, stops = g["start_time"][:], g["stop_time"][:]
    lo, hi = starts + 0.5, starts + 1.5
    frequency, orientation, blocks = (g[x][:] for x in ["temporal_frequency", "orientation", "stimulus_block"])
    valid = (np.isclose(g["contrast"][:], .8) & np.isin(frequency, FREQUENCIES)
             & np.isin(orientation, np.arange(0, 360, 45)) & np.isfinite(blocks) & (stops >= hi))
    original = int(valid.sum())
    if "intervals/invalid_times" in h5:
        invalid = h5["intervals/invalid_times"]
        offsets = np.r_[0, invalid["tags_index"][:]].astype(int) if "tags_index" in invalid else None
        tags = invalid["tags"].asstr()[:] if offsets is not None else ()
        for i, (left, right) in enumerate(zip(invalid["start_time"][:], invalid["stop_time"][:], strict=True)):
            labels = set(tags[offsets[i]:offsets[i+1]]) if offsets is not None else set()
            referenced = labels & known_probes
            probe_only = (referenced and "EcephysProbe" in labels and
                          labels <= (known_probes | {"EcephysProbe"}))
            if probe_only and not (referenced & selected_probes):
                continue
            valid &= ~((lo < right) & (hi > left))
    return (lo[valid], hi[valid], frequency[valid].astype(int), orientation[valid].astype(int),
            blocks[valid].astype(int), g["id"][:][valid], original - int(valid.sum()))


def trial_events(h5, selected, lo, hi):
    u = h5["units"]
    ends = np.r_[0, u["spike_times_index"][:]].astype(np.int64)
    chunks, event = [], []
    for col, row in sorted(enumerate(selected), key=lambda p: p[1]):
        spikes = u["spike_times"][ends[row]:ends[row+1]]
        if np.any(np.diff(spikes) < 0):
            raise ValueError("Unsorted spike train")
        left = np.searchsorted(spikes, lo)
        right = np.searchsorted(spikes, hi)
        for trial in np.flatnonzero(right > left):
            times = spikes[left[trial]:right[trial]] - lo[trial]
            chunks.append(times)
            event.append(np.full(len(times), trial * UNITS + col, dtype=np.int32))
    if not chunks:
        return np.array([], dtype=float), np.array([], dtype=np.int32)
    return np.concatenate(chunks), np.concatenate(event)


def read_source(source):
    with urlopen(Request(source["url"], method="HEAD"), timeout=45) as reply:
        if reply.headers["ETag"] != source["etag"] or int(reply.headers["Content-Length"]) != source["size"]:
            raise ValueError("Source version differs from the pinned manifest")
    info = dict(session=source["session"], specimen=source["specimen"], etag=source["etag"], status="excluded")
    with fsspec.open(source["url"], "rb", block_size=1048576, cache_type="blockcache",
                     cache_options={"maxblocks":48}, headers={"If-Match":source["etag"]}) as remote, h5py.File(remote) as h5:
        selected, ids, probes, all_probes, eligible = choose_units(h5, source["session"])
        info["eligible_units"] = eligible
        if len(selected) < UNITS:
            info["reason"] = "fewer than 16 qualifying V1 units"
            return info, None
        lo, hi, y, angle, block, trial_ids, excluded = get_trials(h5, probes, all_probes)
        blocks = sorted(set(block.tolist()))
        info.update(selected_units=ids.tolist(), selected_probes=sorted(probes), blocks=blocks,
                    excluded_invalid_trials=excluded, valid_trials=len(y))
        if len(blocks) < 3:
            info["reason"] = "fewer than three grating blocks"
            return info, None
        test = block == blocks[-1]
        if max(lo[~test]) >= min(lo[test]):
            raise ValueError("Final block is not chronologically last")
        group_counts = [[int(np.sum(y[mask] == f)) for f in FREQUENCIES] for mask in (~test, test)]
        info["class_counts_train_test"] = group_counts
        if min(sum(group_counts, [])) < 10:
            info["reason"] = "fewer than ten trials per frequency in one partition"
            return info, None
        times, events = trial_events(h5, selected, lo, hi)
        if np.any((times < 0) | (times >= 1.0)) or len(times) != len(events):
            raise ValueError("Invalid clipped spike times")
        info.update(status="included", spikes=len(times))
        return info, dict(times=times, events=events, frequency=y, orientation=angle, block=block,
                          trial_ids=trial_ids, unit_ids=ids, window_start=lo)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def extract(args):
    source, folder = args
    sid = source["session"]
    meta, data = folder / f"{sid}.json", folder / f"{sid}.npz"
    if meta.is_file():
        info = json.loads(meta.read_text())
        if info["etag"] == source["etag"] and (info["status"] == "excluded" or
                                              data.is_file() and digest(data) == info["extraction_sha256"]):
            return f"{sid} cached {info['status']}"
    for attempt in range(4):
        try:
            info, arrays = read_source(source)
            break
        except (OSError, TimeoutError) as err:
            if attempt == 3:
                raise
            print(f"{sid} transient read failure {type(err).__name__}, retrying", flush=True)
            time.sleep(2**attempt)
    if arrays is not None:
        tmp = data.with_suffix(".new.npz")
        np.savez_compressed(tmp, **arrays)
        tmp.replace(data)
        info["extraction_sha256"] = digest(data)
    tmp = meta.with_suffix(".new.json")
    tmp.write_text(json.dumps(info, indent=2)+"\n")
    tmp.replace(meta)
    return f"{sid} {info['status']}, {info['eligible_units']} eligible units"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--session", type=int)
    args = parser.parse_args()
    cohort = json.loads(Path(__file__).with_name("source_objects.json").read_text())["cohort"]
    if args.session is not None:
        cohort = [c for c in cohort if c["session"] == args.session]
        assert len(cohort) == 1
    args.folder.mkdir(exist_ok=True, parents=True)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for msg in pool.map(extract, [(c,args.folder) for c in cohort]):
            print(msg, flush=True)


if __name__ == "__main__":
    main()
