"""Load only historic sensor glucose, timestamps and pseudonymous cluster IDs."""

from collections import Counter, defaultdict
import csv
from datetime import datetime, timedelta
from io import BytesIO
import math
from pathlib import Path, PurePosixPath
import re
from zipfile import ZipFile

import openpyxl
import xlrd


EPOCH = datetime(1970, 1, 1)


def minutes(time):
    return (time - EPOCH).total_seconds() / 60


def segments(rows, counts):
    by_time = defaultdict(set)
    for time, glucose in rows:
        if not math.isfinite(glucose) or glucose <= 0:
            raise ValueError("Source contains an unexpected glucose value.")
        by_time[time].add(glucose)
    counts["unique_timestamps"] += len(by_time)
    result = []
    segment = []
    for time, values in sorted(by_time.items()):
        conflict = len(values) != 1
        if conflict or (segment and not 13 <= time - segment[-1][0] <= 17):
            if segment:
                result.append(segment)
            segment = []
        if conflict:
            counts["conflicting_timestamps"] += 1
        else:
            segment.append((time, next(iter(values))))
    if segment:
        result.append(segment)
    counts["segments"] += len(result)
    return result


def hupa_rows(path, start):
    content = path.read_bytes()
    try:
        lines = content.decode("utf-8-sig").splitlines()
    except UnicodeDecodeError:
        lines = content.decode("latin1").splitlines()
    header_pos = next(i for i, line in enumerate(lines) if "tipo de registro" in line.lower())
    header = lines[header_pos]
    reader = csv.DictReader(lines[header_pos:], delimiter=max(";\t,", key=header.count))
    g_col = next(key for key in reader.fieldnames if "hist" in key.lower() and "gluc" in key.lower())
    t_col = next(key for key in reader.fieldnames if key in ("Hora", "Sello de tiempo del dispositivo"))
    dates = re.findall(r"\d{4}-\d{2}-\d{2}", path.name)
    stop = datetime.fromisoformat(dates[1]) + timedelta(days=1) if len(dates) > 1 else None
    rows = []
    for row in reader:
        glucose = (row[g_col] or "").strip()
        if not glucose:
            continue
        raw = row[t_col].strip()
        if re.match(r"^\d{4}/", raw):
            fmt = "%Y/%m/%d %H:%M"
        elif "-" in raw:
            fmt = "%d-%m-%Y %H:%M"
        else:
            fmt = "%d/%m/%y %H:%M"
        timestamp = datetime.strptime(raw, fmt)
        if timestamp >= start and (stop is None or timestamp < stop):
            rows.append((minutes(timestamp), float(glucose)))
    if not rows:
        return []
    limit = min(t for t, _ in rows) + 14 * 1440
    return [(t, g) for t, g in rows if t < limit]


def hupa(cache):
    people = {}
    counts = Counter()
    for path in sorted((cache / "hupa").glob("*.csv")):
        counts["available_files"] += 1
        participant = path.name.split("_")[0]
        if participant in people:
            counts["later_files_excluded"] += 1
            continue
        start = datetime.fromisoformat(re.search(r"\d{4}-\d{2}-\d{2}", path.name)[0])
        rows = hupa_rows(path, start)
        if rows:
            people[participant] = segments(rows, counts)
            counts["included_files"] += 1
        else:
            counts["empty_historical_channel"] += 1
    return people, dict(counts)


def excel_rows(content, extension):
    if extension == ".xls":
        workbook = xlrd.open_workbook(file_contents=content, on_demand=True)
        try:
            sheet = workbook.sheet_by_index(0)
            if sheet.cell_value(0, 0) != "Date" or not sheet.cell_value(0, 1).startswith("CGM"):
                raise ValueError("Unexpected sheet layout")
            for index in range(1, sheet.nrows):
                value = sheet.cell_value(index, 1)
                if value in ("", None):
                    continue
                date = xlrd.xldate_as_datetime(sheet.cell_value(index, 0), workbook.datemode)
                yield minutes(date), float(value)
        finally:
            workbook.release_resources()
    else:
        workbook = openpyxl.load_workbook(BytesIO(content), read_only=True, data_only=True)
        try:
            rows = workbook.active.iter_rows(max_col=2, values_only=True)
            date_name, glucose_name = next(rows)
            if date_name != "Date" or not glucose_name.startswith("CGM"):
                raise ValueError("Unexpected sheet layout")
            for date, value in rows:
                if value not in ("", None):
                    yield minutes(date), float(value)
        finally:
            workbook.close()


def shanghai(cache, group):
    people = defaultdict(list)
    counts = Counter()
    with ZipFile(cache / "shanghai.zip") as archive:
        for name in sorted(archive.namelist()):
            path = PurePosixPath(name)
            if path.parent != PurePosixPath("Shanghai_" + group) or path.suffix not in {".xls", ".xlsx"}:
                continue
            participant = path.stem.split("_")[0]
            people[participant].extend(segments(excel_rows(archive.read(name), path.suffix), counts))
            counts["included_files"] += 1
    return dict(people), dict(counts)
