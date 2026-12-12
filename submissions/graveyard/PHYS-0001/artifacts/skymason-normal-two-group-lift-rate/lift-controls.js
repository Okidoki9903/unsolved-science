const record = (result) => console.log(JSON.stringify(result));

const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(b=>[x,...b])):[[]];
function permtable(even,n){const p=perm(Array.from({length:n},(_,i)=>i)).filter(a=>!even||a.reduce((z,x,i)=>z+a.slice(i+1).filter(y=>y<x).length,0)%2===0), q=new Map(p.map((x,i)=>[x.join(),i]));return [p.map(a=>p.map(b=>q.get(b.map(i=>a[i]).join()))),q];}
const [s4,index]=permtable(false,4),[a5]=permtable(true,5);
function prod(B,m,elem){const g=B.length*m,F=Array.from({length:g},(_,i)=>Math.floor(i/m));return [Array.from({length:g},(_,i)=>Array.from({length:g},(_,j)=>m*B[F[i]][F[j]]+elem(i%m,j%m))),F];}

function semi(B,m,addition,act){
 const n=B.length*m,F=Array.from({length:n},(_,i)=>Math.floor(i/m));
 return [Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>m*B[F[i]][F[j]]+addition(i%m,act(F[i],j%m)))),F];
}
function qmul(a,b){
 const signs=(a&1)^(b&1),i=a>>>1,j=b>>>1;
 if(!i||!j)return ((i||j)<<1)|signs;
 if(i===j)return signs^1;
 return ((i^j)<<1)|(signs^Number((i===1&&j===3)||(i===2&&j===1)||(i===3&&j===2)));
}
const qi=2,qj=4;
const qm=Array.from({length:8},(_,y)=>qmul(qmul(qi,y),qi^1));
if(qm[qj]===qj||qm.some((x,i)=>qm[x]!==i))throw Error('Quaternion conjugation');
function maps(G,L,R){
 const g=G.length,H=Array.from({length:9*g},()=>[]),V=Array.from({length:21*g},()=>[]);
 const shift=(r,i)=>[r?G[i][r]:i];
 const term=(dst,offset,list)=>{for(const v of list)dst.push(offset+v);};
 for(let x=0;x<g;x++)for(let i=0;i<3;i++)for(let u=0;u<3;u++){
   const row=H[(3*i+u)*g+x];
   term(row,(3*i+u)*g,[x,G[L[i]][x]]);term(row,(9+u)*g,[x]);
   for(let v=0;v<3;v++)term(row,(12+3*i+v)*g,shift(R[u][v],x));
 }
 for(let x=0;x<g;x++)for(let i=0;i<4;i++)for(let u=0;u<3;u++){
   const row=V[(3*i+u)*g+x];
   for(let v=0;v<3;v++)term(row,(3*i+v)*g,shift(R[u][v],x));
 }
 for(let x=0;x<g;x++)for(let i=0;i<3;i++)for(let u=0;u<3;u++){
   const row=V[(12+3*i+u)*g+x];
   term(row,(3*i+u)*g,[x,G[L[i]][x]]);term(row,(9+u)*g,[x]);
 }
 return [H,V];}
function compute(G,L,R){
 const g=G.length,bits=Array.from({length:21*g},(_,i)=>1n<<BigInt(i));const toBit=l=>l.reduce((z,i)=>z^bits[i],0n);
 function rank(rows){const p=new Map();let t=0;for(let v of rows){while(v){const a=v&(-v);if(p.has(a))v^=p.get(a);else{p.set(a,v);t++;break;}}}return t;}
 const [rawH,rawV]=maps(G,L,R),H=rawH.map(toBit),V=rawV.map(toBit),count=new Uint8Array(12*g);
 for(const raw of rawH){if(raw.length>6||raw.reduce((m,i)=>m^V[i],0n))throw Error('commutation');}
 for(const row of rawV)for(const v of row)count[v]++;
 if(count.some(n=>n>6))throw Error('checks');
 const a=rank(H),b=rank(V);return [a,b,21*g-a-b];}
let seed=120945;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>10)%n}

function parityFunc(){const p=perm([0,1,2,3]);return p.map(a=>a.reduce((n,x,i)=>n+a.slice(i+1).filter(y=>y<x).length,0)%2);}
const sign=parityFunc();
const setups=[
 ['C4 inverse on odd S4',s4,...semi(s4,4,(x,y)=>(x+y)%4,(i,y)=>sign[i]?(4-y)%4:y),18],
 ['C8 inverse on odd S4',s4,...semi(s4,8,(x,y)=>(x+y)%8,(i,y)=>sign[i]?(8-y)%8:y),16],
 ['C16 inverse on odd S4',s4,...semi(s4,16,(x,y)=>(x+y)%16,(i,y)=>sign[i]?(16-y)%16:y),12],
 ['V4 shear on odd S4',s4,...semi(s4,4,(x,y)=>x^y,(i,y)=>sign[i]?(y^((y&1)<<1)):y),24],
 ['Q8 action of order 2 on odd S4',s4,...semi(s4,8,qmul,(i,y)=>sign[i]?qm[y]:y),18]
];
function ord(B,i){let j=i,r=1;while(j){j=B[j][i];r++;}return r}
function baseValid(B,q){const [a,b,c,d]=q;return !q.includes(0)&&a!==b&&a!==c&&b!==d&&c!==d&& B[B[a].indexOf(0)][b]!==B[B[c].indexOf(0)][d];}
const results=[];
for(const [tag,B,G,F,n] of setups){
 const m=G.length/B.length, pre=B.map((_,i)=>F.flatMap((x,j)=>x===i?[j]:[]));
 if(pre.some(v=>v.length!==m)||!pre[0].some(i=>G.some((row,j)=>row[i]!==G[i][j])))throw Error('not a noncentral normal kernel');
 for(let i=0;i<G.length;i++)for(let j=0;j<G.length;j++)if(F[G[i][j]]!==B[F[i]][F[j]])throw Error('projection');
 const out={tag, n, liftOrder:G.length, equalRate:0,strictRateDrop:0,rankGainsX:0,rankGainsZ:0,maxFixedRateNumerator:0};
 for(let test=0;test<n;test++){
  let L,q;
  if(test%4===0){[L,q]=B.length===24?[[1,3,4],[1,6,6,7]]:[[1,2,12],[3,8,8,11]];}
  else {do{L=[rng(B.length),rng(B.length),rng(B.length)];}while(L.includes(0)||new Set(L).size!==3||L.filter(i=>ord(B,i)===2).length>1);
   do{q=[rng(B.length),rng(B.length),rng(B.length),rng(B.length)];}while(!baseValid(B,q));}
  if(!baseValid(B,q))throw Error('base canonical labels');
  const R=[[0,0,0],[0,q[0],q[1]],[0,q[2],q[3]]];
  const mark=j=>pre[j][rng(m)];
  const Lt=L.map(mark),Rt=R.map(r=>r.map(mark));
  const [a,b,k]=compute(B,L,R),[c,d,l]=compute(G,Lt,Rt);
  if(c<m*a||d<m*b||l>m*k||20*l>=63*G.length)throw Error('rank relation');
  out.equalRate+=Number(l===m*k);out.strictRateDrop+=Number(l<m*k);out.rankGainsX+=Number(c>m*a);out.rankGainsZ+=Number(d>m*b);out.maxFixedRateNumerator=Math.max(out.maxFixedRateNumerator,l);
 }
 results.push(out);
}
record(results);
