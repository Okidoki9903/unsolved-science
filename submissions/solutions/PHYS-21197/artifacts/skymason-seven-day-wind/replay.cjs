// Node.js 18+. Pass the path to weather.csv, or let the CLI fetch the pinned file.
const sourceUrl = 'https://raw.githubusercontent.com/vincentarelbundock/Rdatasets/1dcc2bf5f955cc1224a3e1307256e1fe86b68dae/csv/nycflights13/weather.csv';
const sourceBlob = 'a0d79ac1a1739826c7c36b8937f0ccec49d6476f';
const coords = {EWR:[40.6925,-74.168667],JFK:[40.639751,-73.778925],LGA:[40.777245,-73.872608]};
function distance(a,b) {
  const rad=Math.PI/180, h=Math.sin((b[0]-a[0])*rad/2)**2+Math.cos(a[0]*rad)*Math.cos(b[0]*rad)*Math.sin((b[1]-a[1])*rad/2)**2;
  return 6371.0088*2*Math.asin(Math.sqrt(h));
}
function analyze(csv, maxSpeed=100) {
  const sites=Object.keys(coords);
  const records=Object.fromEntries(sites.map(s=>[s,new Map()]));
  const [header,...lines]=csv.trimEnd().split(/\r?\n/);
  const names=header.split(','), siteCol=names.indexOf('origin'), speedCol=names.indexOf('wind_speed'), timeCol=names.indexOf('time_hour');
  if(Math.min(siteCol,speedCol,timeCol)<0) throw Error('Input header mismatch');
  const rejected={missing:0,outside:0};
  for(const line of lines) {
    const f=line.split(','), site=f[siteCol], time=f[timeCol], raw=f[speedCol];
    if(!records[site]) throw Error('Unexpected site '+site);
    if(raw===''){rejected.missing++; continue;}
    const speed=Number(raw);
    if(!Number.isFinite(speed)||speed<0||speed>maxSpeed){rejected.outside++; continue;}
    if(records[site].has(time)) throw Error('Duplicate UTC hour at '+site+' '+time);
    records[site].set(time,speed);
  }
  const months=[],summary=[];let total=0,rawError=0,correctedError=0,gains=0;
  const round=x=>Number(x.toFixed(6));
  for(const target of sites) {
    const donor=sites.filter(s=>s!==target).sort((a,b)=>distance(coords[target],coords[a])-distance(coords[target],coords[b]))[0];
    const km=distance(coords[target],coords[donor]);let n=0,base=0,cal=0,win=0;
    for(let m=1;m<=12;m++) {
      const prefix='2013-'+String(m).padStart(2,'0'), train=[],test=[];
      for(const [time,speed] of records[target]){
        if(!time.startsWith(prefix)||!records[donor].has(time))continue;
        const pair=[speed,records[donor].get(time)];
        (Number(time.slice(8,10))<=7?train:test).push(pair);
      }
      if(train.length<120||test.length<240)throw Error('Insufficient overlap at '+target+' '+prefix);
      const offset=train.reduce((sum,[truth,pred])=>sum+truth-pred,0)/train.length;
      let e0=0,e7=0;
      for(const [truth,pred] of test){e0+=Math.abs(truth-pred);e7+=Math.abs(truth-Math.max(0,pred+offset));}
      months.push({target,donor,month:prefix,calibrationHours:train.length,scoredHours:test.length,offsetMph:round(offset),mae0:round(e0/test.length),mae7:round(e7/test.length)});
      n+=test.length;base+=e0;cal+=e7;win+=Number(e7<e0);
    }
    summary.push({target,donor,km:round(km),scoredHours:n,mae0:round(base/n),mae7:round(cal/n),monthsImproved:win});
    total+=n;rawError+=base;correctedError+=cal;gains+=win;
  }
  return {rejected,summary,months,pooled:{scoredHours:total,mae0:round(rawError/total),mae7:round(correctedError/total),monthsImproved:gains,folds:months.length}};
}
async function main(){
  const fs=require('node:fs'),crypto=require('node:crypto');
  let buf;
  if(process.argv[2])buf=fs.readFileSync(process.argv[2]);
  else {const r=await fetch(sourceUrl);if(!r.ok)throw Error('HTTP '+r.status);buf=Buffer.from(await r.arrayBuffer());}
  const sha=crypto.createHash('sha1').update('blob '+buf.length+'\0').update(buf).digest('hex');
  if(sha!==sourceBlob)throw Error('Unexpected weather.csv blob '+sha);
  const t=buf.toString('utf8');console.log(JSON.stringify({primary:analyze(t),noUpperFilter:analyze(t,Infinity).pooled},null,2));
}
if(typeof module!=='undefined'&&require.main===module)main().catch(e=>{console.error(e);process.exitCode=1;});
