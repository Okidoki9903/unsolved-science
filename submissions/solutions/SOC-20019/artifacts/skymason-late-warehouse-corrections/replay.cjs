// Node.js 22.13+ (node:sqlite). No downloaded libraries are needed.
function events() {
  const e=[];
  for(let d=1;d<=42;d++){
    e.push({arr:d,day:d,cents:1000+13*d,order:2*d,kind:0});
    e.push({arr:d,day:d,cents:1800+17*d,order:2*d+1,kind:0});
    e.push({arr:d+[0,1,3,7,14,21][(d-1)%6],day:d,cents:-(80+2*d),order:2*d,kind:1});
  }
  return e.sort((a,b)=>a.arr-b.arr||a.kind-b.kind||a.order-b.order);
}
function experiment(db) {
  db.run('CREATE TABLE ledger(seq INTEGER PRIMARY KEY,day INTEGER,arrival INTEGER,order_id INTEGER,cents INTEGER)');
  db.run('CREATE INDEX ledger_day ON ledger(day)');
  const trace=events(),out=[];
  for(const width of [1,3,7,14,22,'full','changed-day']){
    db.run('DELETE FROM ledger');
    db.run('DROP TABLE IF EXISTS totals');db.run('CREATE TABLE totals(day INTEGER PRIMARY KEY,cents INTEGER)');
    let reads=0,badSteps=0,maxAbs=0,first=null,last=[];
    for(let i=0;i<trace.length;i++){
      const e=trace[i];
      db.run('INSERT INTO ledger VALUES ('+[i+1,e.day,e.arr,e.order,e.cents].join(',')+')');
      const cond=width==='full'?'1':width==='changed-day'?'day='+e.day:'day BETWEEN '+(e.arr-width+1)+' AND '+e.arr;
      reads+=db.query('SELECT COUNT(*) FROM ledger WHERE '+cond)[0][0];
      db.run('INSERT OR REPLACE INTO totals SELECT day,SUM(cents) FROM ledger WHERE '+cond+' GROUP BY day');
      const wrong=db.query('WITH exact AS (SELECT day,SUM(cents) AS truth FROM ledger GROUP BY day) SELECT exact.day,truth,COALESCE(totals.cents,0) FROM exact LEFT JOIN totals USING(day) WHERE truth<>COALESCE(totals.cents,0) ORDER BY exact.day');
      // Independent algebraic oracle: once a dated correction arrives outside a
      // trailing window, that day can never re-enter it under monotone arrival.
      const omitted=new Map();
      if(typeof width==='number') for(const old of trace.slice(0,i+1)) if(old.arr-old.day>=width) omitted.set(old.day,(omitted.get(old.day)||0)-old.cents);
      if(wrong.length!==omitted.size || wrong.some(([d,truth,cache])=>cache-truth!==omitted.get(d))) throw Error('Oracle discrepancy at step '+(i+1));
      if(wrong.length){badSteps++;if(!first)first={step:i+1,event:e,incorrect:wrong};}
      const absolute=wrong.reduce((s,[,truth,cache])=>s+Math.abs(cache-truth),0);
      maxAbs=Math.max(maxAbs,absolute);last=wrong;
    }
    out.push({width,events:trace.length,logicalRowsRead:reads,incorrectSteps:badSteps,maxAbsoluteCents:maxAbs,finalIncorrectDays:last.length,firstFailure:first});
  }
  return {units:'integer US cents',rowsRead:'ledger contributions to refreshes, excluding verification and metadata reads',results:out};
}
if(typeof module!=='undefined'&&require.main===module){
  const {DatabaseSync}=require('node:sqlite'), sql=new DatabaseSync(':memory:');
  const db={run:q=>sql.exec(q),query:q=>{const s=sql.prepare(q);return s.all().map(row=>Object.values(row));}};
  console.log(JSON.stringify(experiment(db),null,2));sql.close();
}
