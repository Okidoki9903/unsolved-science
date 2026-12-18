WITH donors(target, donor) AS (VALUES ('EWR','LGA'),('JFK','LGA'),('LGA','JFK')),
paired AS (
  SELECT target, donor, substr(t.utc,1,7) AS month, CAST(substr(t.utc,9,2) AS INTEGER) AS day,
         t.speed AS observed, s.speed AS neighbor
  FROM donors JOIN weather t ON t.site=target JOIN weather s ON s.site=donor AND s.utc=t.utc
), calibration AS (
  SELECT target, donor, month, AVG(observed-neighbor) AS offset FROM paired
  WHERE day<=7 GROUP BY target, donor, month
)
SELECT p.target,p.month,COUNT(*) AS n,AVG(abs(p.observed-p.neighbor)) AS mae0,
       AVG(abs(p.observed-max(0,p.neighbor+c.offset))) AS mae7
FROM paired p JOIN calibration c USING(target,donor,month)
WHERE day>7 GROUP BY p.target,p.month ORDER BY p.target,p.month;
