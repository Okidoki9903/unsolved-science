"""Retrospective issue-time nowcasting of country-level admissions revisions."""
import argparse
import json
from collections import Counter,defaultdict
from datetime import date,timedelta
from math import exp,log,sqrt
from pathlib import Path
from statistics import mean,median

from backtest import counts,outbreak,predictions,score
HERE=Path(__file__).parent
LEVELS=(.05,.25,.50,.75,.95)
MODELS=('conditional','first','persistence','completion')


def anchors(obs):
    known=[v for v in obs[1:4] if v is not None]
    if not known:return None
    last=known[0]
    trend=last if obs[1] is None or obs[2] is None else max(0,sqrt(obs[1]+.375)+.6*(sqrt(obs[1]+.375)-sqrt(obs[2]+.375)))**2-.375
    return (obs[0] if obs[0] is not None else last,last,median(known),max(0,trend))


def empirical(values,weights,level):
    data=sorted(zip(values,weights))
    cap=sum(weights)*level
    accum=0.
    for x,w in data:
        accum+=w
        if accum>=cap:return x
    return data[-1][0]


def invsqrt(x,err):
    root=sqrt(x+.375)
    return max(0,x+err*(2*root+err)) if root+err>0 else 0


def forecasts(past,obs):
    points=anchors(obs)
    first=obs[0] if obs[0] is not None else points[2]
    raw=[r['first_resid'] for r in past]
    persistence=[r['persist_resid'] for r in past]
    ref={'first':predictions(first,raw,True),'persistence':predictions(points[2],persistence,True)}
    # Estimate the ratio from observed matched reports only. Corrections can be downward.
    seen=[r for r in past if r['observed']]
    ratio=(10+sum(r['truth'] for r in seen))/(10+sum(r['centers'][0] for r in seen))
    factor=min(4,max(.25,ratio))
    def complete(p,observed):
        return p[0]*factor if observed else p[1]
    cc=complete(points,obs[0] is not None)
    err=[sqrt(r['truth']+.375)-sqrt(complete(r['centers'],r['observed'])+.375) for r in past]
    ref['completion']=predictions(cc,err,False)
    # Both density and forecast selection are based only on matured history.
    conditional_weights=[]
    for r in past:
        same=bool(obs[0] is not None)==r['observed']
        level_gap=abs(log((r['centers'][1]+5)/(points[1]+5)))
        conditional_weights.append((1 if same else .12)*(.22+.78*exp(-level_gap)))
    scale=sum(conditional_weights)
    centers=[]
    losses=[]
    for j,point in enumerate(points):
        errors=[sqrt(r['truth']+.375)-sqrt(r['centers'][j]+.375) for r in past]
        center=empirical(errors,conditional_weights,.5)
        losses.append(sum(w*abs(e-center) for w,e in zip(conditional_weights,errors))/scale)
        centers.append([invsqrt(point,empirical(errors,conditional_weights,p)) for p in LEVELS])
    best=min(losses)
    prior=[3 if obs[0] is not None else 1,1,1,1]
    weights=[a*((.25+best)/(.25+loss))**5 for a,loss in zip(prior,losses)]
    ref['conditional']=[sum(w*row[i] for w,row in zip(weights,centers))/sum(weights) for i in range(5)]
    return ref


def evaluate(snapshots):
    dates=[date.fromisoformat(r['issue']) for r in snapshots]
    assert dates==sorted(set(dates))
    def targetweek(day):
        return day-timedelta(days=day.weekday()+1)
    history=defaultdict(list)
    issued=[]
    active={}
    omissions=Counter()
    seen_weeks=set()
    for day,snapshot in zip(dates,snapshots):
        # The first release at least 56 days later matures each target once.
        for week,track in list(active.items()):
            age=(day-track['initial']).days
            if age<56:continue
            del active[week]
            if age>70:
                omissions['week_without_mature_reference']+=1
                continue
            for country in track['countries']:
                truth=counts(snapshot['data'].get(country,{}),week)
                if truth[0] is None:
                    omissions['country_week_without_reference_count']+=1
                    continue
                for lag,obs,points,prediction in track['updates'].get(country,[]):
                    fallback=obs[0] if obs[0] is not None else points[2]
                    history[country,lag].append(dict(mature=day,truth=truth[0],centers=points,
                         observed=obs[0] is not None,first_resid=sqrt(truth[0]+.375)-sqrt(fallback+.375),
                         persist_resid=sqrt(truth[0]+.375)-sqrt(points[2]+.375)))
                    if prediction is None:continue
                    prediction.update(mature=str(day),outcome=truth[0],mature_prior=truth[1:])
                    evaluable=None not in truth[1:] and None not in obs[1:]
                    prediction['event']=outbreak(truth[0],truth[1:]) if evaluable else None
                    for value in prediction['models'].values():
                        q=value['quantiles']
                        value.update(wis=score(q,truth[0]),covered=q[0]-1e-8<=truth[0]<=q[-1]+1e-8)
        latest=targetweek(day)
        if latest in seen_weeks:continue
        seen_weeks.add(latest)
        active[latest]=dict(initial=day,countries=sorted(snapshot['data']),updates=defaultdict(list))
        for week,track in active.items():
            lag=(latest-week).days//7
            if lag>4:continue
            initial=track['initial']
            for country in track['countries']:
                obs=counts(snapshot['data'].get(country,{}),week)
                points=anchors(obs)
                if points is None:
                    omissions[f'no_history_at_lag_{lag}']+=1
                    continue
                pool=history[country,lag][-52:]
                forecast=None
                if len(pool)>=12 and initial>=date(2025,1,1):
                    assert max(r['mature'] for r in pool)<=day
                    forecast=dict(country=country,week=str(week),initial=str(initial),issue=str(day),
                                 day=(day-initial).days,lag=lag,first=obs[0],prior=obs[1:],training=len(pool),models={})
                    for name,q in forecasts(pool,obs).items():
                        assert q[0]>=0 and all(a<=b+1e-10 for a,b in zip(q,q[1:]))
                        forecast['models'][name]=dict(quantiles=q,alarm=outbreak(q[0],obs[1:]) if None not in obs[1:] else None)
                    issued.append(forecast)
                elif initial>=date(2025,1,1):omissions[f'short_calibration_lag_{lag}']+=1
                track['updates'][country].append((lag,obs,points,forecast))
    omissions['weeks_still_pending_at_cutoff']=len(active)
    return issued,omissions


def summarize(rows):
    result={}
    for m in MODELS:
        positive=[r['models'][m]['alarm'] for r in rows if r['event'] is True]
        negative=[r['models'][m]['alarm'] for r in rows if r['event'] is False]
        result[m]=dict(n=len(rows),wis=mean(r['models'][m]['wis'] for r in rows),
                coverage=mean(r['models'][m]['covered'] for r in rows),alerts=sum(positive),
                events=len(positive),false=sum(negative),nonevents=len(negative),
                recall=mean(positive) if positive else None,fpr=mean(negative) if negative else None)
    return result


def delays(rows):
    groups=defaultdict(list)
    for r in rows:groups[r['country'],r['week']].append(r)
    complete=[rs for rs in groups.values() if len(rs)==5 and all(r['event'] is not None for r in rs)]
    events=[rs for rs in complete if rs[0]['event']]
    def lag(rs,m):
        return min((r['day'] for r in rs if r['models'][m]['alarm']),default=35)
    return dict(complete=len(complete),events=len(events),by_model={m:dict(
          detected=sum(lag(rs,m)<35 for rs in events),
          mean_days=mean(lag(rs,m) for rs in events) if events else None) for m in MODELS})


def run(path,tag,dest):
    snaps=[json.loads(l) for l in path.read_text().splitlines()]
    if tag!='COVID19':snaps=[{**s,'data':s['data'][tag]} for s in snaps]
    issued,omissions=evaluate(snaps)
    rows=[r for r in issued if 'outcome' in r]
    first=[r for r in rows if r['lag']==0]
    summary=dict(cohort=tag,releases=len(snaps),omissions=omissions,countries=sorted({r['country'] for r in first}),
                issued_forecasts=len(issued),scored_forecasts=len(rows),pooled=summarize(first),lag_analysis=delays(rows),
                per_country={c:summarize([r for r in first if r['country']==c]) for c in sorted({r['country'] for r in first})})
    dest.mkdir(exist_ok=True,parents=True)
    (dest/f'{tag}-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    (dest/f'{tag}-scores.jsonl').write_text(''.join(json.dumps(r,separators=(',',':'))+'\n' for r in issued))
    print(json.dumps({k:v for k,v in summary.items() if k in ('cohort','countries','pooled','lag_analysis')}),flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('cohort',choices=['COVID19','Influenza','RSV'])
    args=ap.parse_args()
    run(HERE/('vintages.jsonl' if args.cohort=='COVID19' else 'confirmation-vintages.jsonl'),args.cohort,HERE/'transfer-results')
