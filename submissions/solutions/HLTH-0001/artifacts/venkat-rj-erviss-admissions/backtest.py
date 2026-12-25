"""Rolling-origin admissions evaluation using frozen ERVISS releases."""
from bisect import bisect_left
from collections import Counter, defaultdict
from datetime import date, timedelta
from math import ceil, sqrt
from pathlib import Path
from statistics import mean, median
import json

HERE=Path(__file__).parent


def quantile(values,p):
    return sorted(values)[max(0,ceil(p*len(values))-1)]


def counts(row,week):
    return [row.get((week-timedelta(weeks=offset)).strftime('%G-W%V')) for offset in range(5)]


def predictions(x,history,baseline):
    if baseline:
        q50=quantile([abs(v) for v in history],.50)
        q90=quantile([abs(v) for v in history],.90)
        shifts=(-q90,-q50,0,q50,q90)
    else:
        shifts=[quantile(history,p) for p in (.05,.25,.50,.75,.95)]
    root=sqrt(x+3/8)
    return [max(0,x+s*(2*root+s)) if root+s>0 else 0 for s in shifts]


def score(q,y):
    def interval(lo,hi,alpha):
        return hi-lo+2/alpha*(max(0,lo-y)+max(0,y-hi))
    return (.5*abs(q[2]-y)+.25*interval(q[1],q[3],.50)+.05*interval(q[0],q[4],.10))/2.5


def outbreak(value,prior):
    level=mean(prior)
    return value>max(10,level+5,1.3*level)


def main():
    snapshots=[json.loads(l) for l in (HERE/'vintages.jsonl').read_text().splitlines()]
    dates=[date.fromisoformat(s['issue']) for s in snapshots]
    assert dates==sorted(set(dates))
    experience=defaultdict(list)
    results=[]
    omissions=Counter()
    for i,(issue,s) in enumerate(zip(dates,snapshots)):
        week=issue-timedelta(days=issue.weekday()+1)
        j=bisect_left(dates,issue+timedelta(days=56))
        if j>=len(dates) or (dates[j]-issue).days>70:
            omissions['issue_without_mature_vintage']+=1
            continue
        for country,data in s['data'].items():
            obs=counts(data,week)
            recent=[x for x in obs[1:4] if x is not None]
            if not recent:
                omissions['country_issue_no_persistence_input']+=1
                continue
            truth=counts(snapshots[j]['data'].get(country,{}),week)
            if truth[0] is None:
                omissions['country_issue_missing_mature_target']+=1
                continue
            persistence=median(recent)
            x=obs[0] if obs[0] is not None else persistence
            pool=[r for r in experience[country] if r[0]<=issue][-52:]
            if len(pool)>=12 and issue>=date(2025,1,1):
                past=[r[1] for r in pool]
                previous=[r[2] for r in pool]
                evaluable=None not in obs[1:] and None not in truth[1:]
                forecasts={'corrected':predictions(x,past,False),
                           'uncorrected':predictions(x,past,True),
                           'persistence':predictions(persistence,previous,True)}
                result=dict(country=country,issue=str(issue),week=str(week),maturity=str(dates[j]),
                            first=obs[0],reference=truth[0],training=len(pool),models={})
                if evaluable: result['event']=outbreak(truth[0],truth[1:])
                for model,q in forecasts.items():
                    tolerance=1e-9
                    scores=dict(wis=score(q,truth[0]),covered=q[0]-tolerance<=truth[0]<=q[-1]+tolerance,width=q[-1]-q[0])
                    if evaluable: scores['alarm']=outbreak(q[0],obs[1:])
                    result['models'][model]=scores
                results.append(result)
            elif issue>=date(2025,1,1):
                omissions['country_issue_insufficient_calibration']+=1
            experience[country].append((dates[j],sqrt(truth[0]+3/8)-sqrt(x+3/8),
                                        sqrt(truth[0]+3/8)-sqrt(persistence+3/8)))
    def summarize(rows):
        out={}
        for model in ('corrected','uncorrected','persistence'):
            values=[r['models'][model] for r in rows]
            positive=[r['models'][model]['alarm'] for r in rows if r.get('event') is True]
            negative=[r['models'][model]['alarm'] for r in rows if r.get('event') is False]
            out[model]=dict(wis=mean(v['wis'] for v in values),coverage=mean(v['covered'] for v in values),
                            mean_width=mean(v['width'] for v in values),event_count=len(positive),
                            nonevent_count=len(negative),true_alarms=sum(positive),false_alarms=sum(negative),
                            recall=mean(positive) if positive else None,fpr=mean(negative) if negative else None)
        return out
    countries=sorted({r['country'] for r in results})
    summary=dict(snapshots=len(snapshots),cases=len(results),countries=countries,
                 first_issue=min(r['issue'] for r in results),last_issue=max(r['issue'] for r in results),
                 missing_first=sum(r['first'] is None for r in results),omissions=omissions,
                 pooled=summarize(results),per_country={c:summarize([r for r in results if r['country']==c]) for c in countries})
    (HERE/'scores.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in results))
    (HERE/'results.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps({k:v for k,v in summary.items() if k!='per_country'}))

if __name__=='__main__':main()
