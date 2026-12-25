"""Independent standard-library SQLite check. Pass the original weather.csv path."""
import csv, json, sqlite3, sys
from pathlib import Path
folder=Path(__file__).resolve().parent
db=sqlite3.connect(":memory:")
db.execute("CREATE TABLE weather(site TEXT,utc TEXT,speed REAL,PRIMARY KEY(site,utc))")
with open(sys.argv[1],newline="",encoding="utf8") as f:
    rows=((r["origin"],r["time_hour"],float(r["wind_speed"])) for r in csv.DictReader(f) if r["wind_speed"])
    db.executemany("INSERT INTO weather VALUES(?,?,?)",(r for r in rows if 0<=r[2]<=100))
expected={(r["target"],r["month"]):r for r in json.loads((folder/"results.json").read_text())["primary"]["months"]}
actual=list(db.execute((folder/"independent.sql").read_text()))
assert len(actual)==len(expected)==36
for site,month,n,raw,cal in actual:
    r=expected[site,month]
    assert n==r["scoredHours"] and abs(raw-r["mae0"])<5.1e-7 and abs(cal-r["mae7"])<5.1e-7
print("36 monthly folds matched independently")
