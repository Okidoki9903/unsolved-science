"""Repeat cohort selection, tree tally and mean contrast in SQL against the raw ZIPs."""
import argparse
from contextlib import nullcontext
import zipfile
import sqlite3
from pathlib import Path

import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
FIELDS = {
    "SURVEY": "CN ANN_INVENTORY",
    "PLOT": "CN SRV_CN PREV_PLT_CN STATECD UNITCD COUNTYCD PLOT MEASYEAR MEASMON MEASDAY REMPER PLOT_STATUS_CD DESIGNCD QA_STATUS MICROPLOT_LOC",
    "COND": "PLT_CN CONDID COND_STATUS_CD STDORGCD TRTCD1 TRTCD2 TRTCD3",
    "SUBPLOT": "PLT_CN SUBP SUBP_STATUS_CD MICRCOND",
    "SUBP_COND": "PLT_CN SUBP CONDID MICRCOND_PROP SUBPCOND_PROP",
    "TREE": "PLT_CN SUBP CONDID STATUSCD DIA TPA_UNADJ RECONCILECD",
}
FRAME = """
WITH production AS (
  SELECT p.* FROM plot p JOIN survey z ON z.cn=p.srv_cn
  WHERE z.ann_inventory='Y' AND p.plot_status_cd='1' AND p.qa_status IN ('1','7')
    AND p.designcd='1' AND p.microplot_loc='OFFSET'
), candidates AS (
  SELECT *, row_number() OVER (PARTITION BY statecd,unitcd,countycd,plot
    ORDER BY cast(measyear AS integer) DESC, cast(measmon AS integer) DESC,
    cast(measday AS integer) DESC, cast(cn AS integer) DESC) AS rn
  FROM production WHERE measyear BETWEEN '2019' AND '2025' AND prev_plt_cn!=''
), four AS (
  SELECT plt_cn FROM subplot GROUP BY plt_cn HAVING count(*)=4 AND count(DISTINCT subp)=4
    AND sum(subp IN ('1','2','3','4'))=4
), pairs AS (
  SELECT n.cn,n.prev_plt_cn,n.measyear,o.measyear AS old_year,n.remper
  FROM candidates n JOIN production o ON n.prev_plt_cn=o.cn
    AND (n.statecd,n.unitcd,n.countycd,n.plot)=(o.statecd,o.unitcd,o.countycd,o.plot)
  JOIN four f ON f.plt_cn=n.cn JOIN four g ON g.plt_cn=o.cn
  WHERE rn=1 AND n.measyear>o.measyear AND cast(n.remper AS real)>0
), visits AS (
  SELECT cn FROM pairs UNION SELECT prev_plt_cn FROM pairs
), eligible AS (
  SELECT s.plt_cn,s.subp,s.micrcond,
    sum(CASE WHEN c.cond_status_cd='2' THEN a.subpcond_prop ELSE 0 END) AS nf
  FROM subplot s JOIN visits v ON v.cn=s.plt_cn
  JOIN subp_cond a ON (s.plt_cn,s.subp)=(a.plt_cn,a.subp)
  LEFT JOIN cond c ON (a.plt_cn,a.condid)=(c.plt_cn,c.condid)
  WHERE s.subp_status_cd='1'
  GROUP BY s.plt_cn,s.subp,s.micrcond
  HAVING abs(sum(a.subpcond_prop)-1)<=.0011 AND min(a.subpcond_prop!='' AND a.micrcond_prop!='')=1
     AND sum(CASE WHEN a.condid=s.micrcond AND cast(a.subpcond_prop AS real)>0
                   AND abs(cast(a.micrcond_prop AS real)-1)<=.000001 AND c.cond_status_cd='1'
                   AND c.stdorgcd='0' AND c.trtcd1 NOT IN ('','30') AND c.trtcd2 NOT IN ('','30')
                   AND c.trtcd3 NOT IN ('','30') THEN 1 ELSE 0 END)=1
     AND sum(CASE WHEN a.condid!=s.micrcond AND (cast(a.micrcond_prop AS real)>0 OR
                 (cast(a.subpcond_prop AS real)>0 AND coalesce(c.cond_status_cd,'')!='2')) THEN 1 ELSE 0 END)=0
), stable AS (
  SELECT p.cn AS plot_cn,p.prev_plt_cn AS previous_cn,p.measyear AS year,p.old_year AS previous_year,
    p.remper AS years,n.subp AS subplot,n.micrcond AS current_cond,o.micrcond AS previous_cond,
    n.nf AS current_nonforest,o.nf AS previous_nonforest,
    CASE WHEN n.nf>0 THEN 'edge' ELSE 'full' END AS type
  FROM pairs p JOIN eligible n ON p.cn=n.plt_cn JOIN eligible o
    ON p.prev_plt_cn=o.plt_cn AND o.subp=n.subp AND (n.nf>0)=(o.nf>0)
), contrasted AS (
  SELECT *,min(type) OVER w AS first_type,max(type) OVER w AS last_type FROM stable
  WINDOW w AS (PARTITION BY plot_cn,current_cond,previous_cond)
)
SELECT plot_cn,previous_cn,year,previous_year,years,subplot,current_cond,previous_cond,
  type,current_nonforest,previous_nonforest FROM contrasted WHERE first_type!=last_type
"""
TALLIES = """
WITH live AS (SELECT * FROM tree WHERE statuscd='1' AND cast(dia AS real)>=1 AND cast(dia AS real)<5),
cohort AS (
  SELECT m.*, (SELECT count(*) FROM live t WHERE (t.plt_cn,t.subp,t.condid)=
    (m.plot_cn,m.subplot,m.current_cond) AND t.reconcilecd='1') AS recruits,
  coalesce((SELECT sum(t.tpa_unadj) FROM live t WHERE (t.plt_cn,t.subp,t.condid)=
    (m.plot_cn,m.subplot,m.current_cond) AND t.reconcilecd='1'),0) AS recruit_tpa,
  (SELECT count(*) FROM live t WHERE (t.plt_cn,t.subp,t.condid)=
    (m.previous_cn,m.subplot,m.previous_cond)) AS baseline_saplings,
  coalesce((SELECT sum(t.tpa_unadj) FROM live t WHERE (t.plt_cn,t.subp,t.condid)=
    (m.previous_cn,m.subplot,m.previous_cond)),0) AS baseline_tpa FROM membership m)
SELECT * FROM cohort
"""
CONTRAST = """
WITH arms AS (
  SELECT state,plot_cn,current_cond,previous_cond,type,avg(recruit_tpa*4*2.47105/years) AS rate
  FROM micro GROUP BY state,plot_cn,current_cond,previous_cond,type
), strata AS (
  SELECT e.state,e.plot_cn,e.rate-f.rate AS diff FROM arms e JOIN arms f
    USING(state,plot_cn,current_cond,previous_cond) WHERE e.type='edge' AND f.type='full'
) SELECT avg(d) FROM (SELECT avg(diff) AS d FROM strata GROUP BY state,plot_cn)
"""


def save_table(archive, name, df):
    if archive is not None:
        info = zipfile.ZipInfo(name)
        info.compress_type = zipfile.ZIP_DEFLATED
        archive.writestr(info, df.to_csv(index=False, lineterminator="\n").encode())


def load_state(folder, state, snapshot=None):
    is_snapshot = folder.is_file()
    with (zipfile.ZipFile(folder) if is_snapshot else nullcontext()) as compressed, sqlite3.connect(":memory:") as con:
        def read(table, chunked=False):
            name = f"{state}_{table}"
            options = dict(usecols=FIELDS[table].split(), dtype=str, keep_default_na=False)
            if is_snapshot:
                stream = compressed.open(name + ".csv")
                return pd.read_csv(stream, **options, chunksize=60000 if chunked else None)
            return pd.read_csv(folder / (name + ".zip"), **options, chunksize=60000 if chunked else None)

        for table in ("SURVEY","PLOT","COND","SUBPLOT","SUBP_COND"):
            df = read(table)
            if table == "PLOT":
                candidate = df[df.MEASYEAR.between("2019","2025") & df.PREV_PLT_CN.ne("")]
                possible_visits = set(candidate.CN) | set(candidate.PREV_PLT_CN)
            elif table in ("COND","SUBPLOT","SUBP_COND"):
                df = df.loc[df.PLT_CN.isin(possible_visits)]
            save_table(snapshot, f"{state}_{table}.csv", df)
            df.to_sql(table, con, index=False)
        membership = pd.read_sql_query(FRAME, con)
        membership.to_sql("membership", con, index=False)
        ids = set(membership.plot_cn) | set(membership.previous_cn)
        if is_snapshot:
            with compressed.open(f"{state}_tree_visits.csv") as f:
                assert set(pd.read_csv(f, dtype=str).PLT_CN) == ids
        save_table(snapshot, f"{state}_tree_visits.csv", pd.DataFrame({"PLT_CN":sorted(ids)}))
        rows = [chunk.loc[chunk.PLT_CN.isin(ids)] for chunk in read("TREE", chunked=True)]
        trees = pd.concat(rows, ignore_index=True)
        save_table(snapshot, f"{state}_TREE.csv", trees)
        trees.to_sql("tree", con, index=False)
        result = pd.read_sql_query(TALLIES, con)
        result["state"] = state
        return result


def main():
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path, nargs="?", default=HERE / "field-snapshot.zip")
    parser.add_argument("--write-snapshot", type=Path, help="archive field columns from original ZIPs")
    args = parser.parse_args()
    ref = pd.read_csv(HERE / "microplots.csv", dtype=str, keep_default_na=False)
    states = sorted({r["state"] for r in json.loads((HERE / "sources.json").read_text())})
    with (zipfile.ZipFile(args.write_snapshot, "w") if args.write_snapshot else nullcontext()) as snap:
        raw = pd.concat([load_state(args.archives, state, snap) for state in states])
    keys = ["state", "plot_cn", "subplot"]
    a, b = [df.sort_values(keys).reset_index(drop=True) for df in (raw, ref)]
    for k in ["state","plot_cn","previous_cn","year","previous_year","subplot","current_cond","previous_cond","type"]:
        assert a[k].astype(str).equals(b[k]), k
    for k in ["years","current_nonforest","previous_nonforest","recruits","recruit_tpa","baseline_saplings","baseline_tpa"]:
        np.testing.assert_allclose(a[k].astype(float), b[k].astype(float), atol=1e-7, rtol=0)
    with sqlite3.connect(":memory:") as con:
        raw.to_sql("micro", con, index=False)
        contrast, = con.execute(CONTRAST).fetchone()
    metric = json.loads((HERE / "metrics.json").read_text())["primary"]["difference_rate"]
    assert abs(contrast-metric)<1e-8
    print(f"Verified {len(raw)} microplots in {raw.plot_cn.nunique()} plots. Raw SQL contrast {contrast:.9f}.")


if __name__ == "__main__":
    main()
