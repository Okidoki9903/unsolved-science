// Compare "trees with equality" with the paper's recursive families by inverse operations, orders up to MX.
const MX=+process.argv[2]; const INF=1e6;
function adjOf(p){const n=p.length,a=Array.from({length:n},()=>[]);for(let i=1;i<n;i++){a[i].push(p[i]);a[p[i]].push(i);}return a;}
function order(a,r){const par=new Int32Array(a.length).fill(-1),o=[r];for(let i=0;i<o.length;i++)for(const w of a[o[i]])if(w!==par[o[i]]){par[w]=o[i];o.push(w);}return [o,par];}
// min size of a dve set; forced: list of vertices in S; relax: vertex u whose incident edges need only 1
function dve(a,forced=[],relax=-1){const n=a.length,[o,par]=order(a,0);const F=new Uint8Array(n);for(const f of forced)F[f]=1;
 const g=new Array(n);
 for(let ii=n-1;ii>=0;ii--){const p=o[ii];const ch=a[p].filter(w=>w!==par[p]);
  const res=[];for(let s=0;s<2;s++){const row=[[INF,INF],[INF,INF],[INF,INF]];
   for(let sp=0;sp<2;sp++){if(par[p]<0&&sp)continue;for(let C=0;C<3;C++){
     if(F[p]&&!s)continue;
     let k=[0,INF,INF];
     for(const v of ch){const req=(v===relax||p===relax)?1:2;const need=Math.max(0,req-s-sp-C);
       if(need>2){k=[INF,INF,INF];break;}
       const b=[INF,INF];for(let sv=0;sv<2;sv++)for(let c=need;c<3;c++)b[sv]=Math.min(b[sv],g[v][sv][c][s]);
       k=[k[0]+b[0],Math.min(k[1]+b[0],k[0]+b[1]),Math.min(k[2]+b[0],k[2]+b[1],k[1]+b[1])];}
     if(k[C]<INF)row[C][sp]=Math.min(row[C][sp],k[C]+s);}}
   res.push(row);}
  g[p]=res;}
 let m=INF;for(let s=0;s<2;s++)for(let c=0;c<3;c++)m=Math.min(m,g[0][s][c][0]);return m;}
function gt(a){const n=a.length,[o,par]=order(a,0);const g=new Array(n);
 for(let ii=n-1;ii>=0;ii--){const p=o[ii];const res=[[INF,INF],[INF,INF]]; // [s][spar]
  for(let s=0;s<2;s++)for(let sp=0;sp<2;sp++){let z=0,y=INF;for(const v of a[p])if(v!==par[p]){const b0=g[v][0][s],b1=g[v][1][s];const ny=Math.min(y+b0,y+b1,z+b1);z=z+b0;y=ny;}
   res[s][sp]=s+(sp?Math.min(z,y):y);}
  g[p]=res;}
 return Math.min(g[0][0][0],g[0][1][0]);}
function g2(a,forced=-1){const n=a.length,[o,par]=order(a,0);const g=new Array(n);
 for(let ii=n-1;ii>=0;ii--){const p=o[ii];const res=[[INF,INF],[INF,INF]];
  for(let s=0;s<2;s++)for(let sp=0;sp<2;sp++){if(p===forced&&!s)continue;let k=[0,INF,INF];for(const v of a[p])if(v!==par[p]){const b0=g[v][0][s],b1=g[v][1][s];k=[k[0]+b0,Math.min(k[1]+b0,k[0]+b1),Math.min(k[2]+b0,k[2]+b1,k[1]+b1)];}
   if(s)res[s][sp]=1+Math.min(...k);else{const nd=2-sp;let m=INF;for(let c=nd;c<3;c++)m=Math.min(m,k[c]);res[s][sp]=m;}}
  g[p]=res;}
 return Math.min(g[0][0][0],g[0][1][0]);}
function canonP(a){ // canonical string from center(s)
 const n=a.length;let deg=a.map(x=>x.length),layer=[];let rem=n;for(let i=0;i<n;i++)if(deg[i]<=1)layer.push(i);
 const gone=new Uint8Array(n);while(rem>2){const nx=[];for(const v of layer){gone[v]=1;rem--;for(const w of a[v])if(!gone[w]&&--deg[w]===1)nx.push(w);}layer=nx;}
 const enc=(v,p)=>{const s=[];for(const w of a[v])if(w!==p)s.push(enc(w,v));s.sort();return "("+s.join("")+")";};
 return layer.map(c=>enc(c,-1)).sort()[0];}
function parse(s){const p=[];const st=[];for(const ch of s){if(ch==="("){p.push(st.length?st[st.length-1]:-1);st.push(p.length-1);}else st.pop();}return p;}
function remove(a,rs){const R=new Set(rs),m=new Int32Array(a.length).fill(-1);let k=0;for(let i=0;i<a.length;i++)if(!R.has(i))m[i]=k++;
 const b=Array.from({length:k},()=>[]);for(let i=0;i<a.length;i++)if(!R.has(i))for(const w of a[i])if(!R.has(w))b[m[i]].push(m[w]);return [b,m];}
const leaf=(a,v)=>a[v].length===1, supp=(a,v)=>a[v].some(w=>leaf(a,w));
const endsupp=(a,v)=>supp(a,v)&&a[v].filter(w=>!leaf(a,w)).length<=1;
const pend2=(a,u)=>a[u].some(x=>a[x].length===2&&a[x].some(y=>y!==u&&leaf(a,y)));
function pend3(a,u){return a[u].some(x=>a[x].length===2&&a[x].some(y=>y!==u&&a[y].length===2&&a[y].some(z=>z!==x&&leaf(a,z))));}
function inA(b){if(b.length<2)return false;return dve(b)===gt(b);}
function inB(b){if(b.length<2)return false;return dve(b)===g2(b);}
const W1=(b,u)=>dve(b,[],u)===dve(b);
const W2=(b,u)=>{const d=dve(b);return [u,...b[u]].some(w=>dve(b,[w])===d);};
const W3=(b,u)=>g2(b,u)===g2(b);
const W4=(b,u)=>dve(b,[u])>dve(b);
function* chainsAt(a,u,k){ // pendant paths of k vertices attached at u: all degree 2 except last leaf
 for(const x of a[u]){let p=[x],prev=u,cur=x,ok=true;for(let i=1;i<k;i++){if(a[cur].length!==2){ok=false;break;}const nx=a[cur][0]===prev?a[cur][1]:a[cur][0];prev=cur;cur=nx;p.push(cur);}
  if(ok&&leaf(a,cur)&&p.length===k)yield p;}}
function* invT(a){const n=a.length;for(let u=0;u<n;u++){
  for(const p of chainsAt(a,u,1)){const [b,m]=remove(a,p);if(b.length>=2&&(supp(b,m[u])||(!leaf(b,m[u])&&b[m[u]].some(w=>endsupp(b,w)))))yield [1,b];
    if(a[u].length===2){const v=m[u];if(leaf(b,v)){for(const x1 of b[v])for(const x2 of b[x1])if(x2!==v)for(const x3 of b[x2])if(x3!==x1&&leaf(b,x3)){if(dve(b,[v,x1])>dve(b))yield [6,b];}}}}
  for(const p of chainsAt(a,u,2)){const [b,m]=remove(a,p);if(b.length>=2&&pend2(b,m[u]))yield [2,b];}
  for(const p of chainsAt(a,u,4)){const [b,m]=remove(a,p);if(b.length>=2&&W2(b,m[u]))yield [3,b];}
  for(const p of chainsAt(a,u,3)){const [b,m]=remove(a,p);if(b.length>=2&&pend2(b,m[u]))yield [4,b];if(b.length>=2&&pend3(b,m[u])&&W1(b,m[u]))yield [5,b];}
  for(const p of chainsAt(a,u,5))for(const q of chainsAt(a,u,3)){if(p[0]===q[0])continue;const [b,m]=remove(a,[...p.slice(1),q[2]]);if(b.length>=2)yield [7,b];}
 }}
function* invF(a){const n=a.length;for(let u=0;u<n;u++){
  for(const p of chainsAt(a,u,2)){const [b,m]=remove(a,p);if(b.length>=2&&pend2(b,m[u]))yield [1,b];}
  for(const p of chainsAt(a,u,3)){const [b,m]=remove(a,p);if(b.length>=2&&pend2(b,m[u]))yield [2,b];}
  for(const c of a[u]){const ps=[...chainsAt(a,c,3)].filter(p=>p[0]!==u);if(ps.length>=2&&ps.length===a[c].length-1){const [b,m]=remove(a,[c,...ps.flat()]);if(b.length>=2)yield [3,b];}
    if(a[c].length===3){const q1=[...chainsAt(a,c,1)].filter(p=>p[0]!==u),q3=[...chainsAt(a,c,3)].filter(p=>p[0]!==u);
      if(q1.length===1&&q3.length===1){const [b,m]=remove(a,[c,...q1[0],...q3[0]]);if(b.length>=2&&W1(b,m[u])&&W4(b,m[u]))yield [4,b];}
      if(q1.length===2){const [b,m]=remove(a,[c,...q1[0],...q1[1]]);if(b.length>=2&&pend3(b,m[u])&&W4(b,m[u]))yield [6,b];}}}
  for(const p of chainsAt(a,u,4)){const [b,m]=remove(a,p);if(b.length>=2&&W3(b,m[u]))yield [5,b];}
 }}
let level=["(())"];let badTm=0,badTe=0,badFm=0,badFe=0;const ex={};
const P4=canonP(adjOf([-1,0,1,2]));
for(let n=3;n<=MX;n++){const next=new Set();for(const s of level){const a=adjOf(parse(s));for(let u=0;u<a.length;u++){const b=a.map(x=>x.slice());b.push([u]);b[u].push(a.length);next.add(canonP(b));}}
 level=[...next];let cA=0,cB=0;const used={};
 for(const s of level){const a=adjOf(parse(s));const d=dve(a),t=gt(a),g=g2(a);
  const A=d===t,B=d===g;if(A)cA++;if(B)cB++;
  let okT=false;for(const [op,b] of invT(a)){if(A&&okT)break;if(inA(b)){okT=true;if(!A){badTe++;ex["total: op "+op+" leaves class"]??=s;}}}
  if(A&&n>=4&&!okT&&s!==P4){badTm++;ex["total: not produced"]??=s;}
  const ops=new Set();for(const [op,b] of invF(a)){if(inB(b)){ops.add(op);if(!B){badFe++;ex["2-dom: op "+op+" leaves class"]??=s;}}}
  if(B&&n>=4&&!ops.size){badFm++;ex["2-dom: not produced"]??=s;}
  if(B&&ops.size&&[...ops].every(o=>o===4||o===6)){used["only W4 ops"]=(used["only W4 ops"]||0)+1;ex["2-dom: produced only by T4/T6"]??=s;}}
 console.log(n,level.length,"total class",cA,"2-dom class",cB,"| total missing",badTm,"op-failures",badTe,"| 2dom missing",badFm,"op-failures",badFe,JSON.stringify(used));}
console.log(ex);
