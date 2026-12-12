const record = (result) => console.log(JSON.stringify(result));
// Sampled S4 right layouts, with all eligible left triples on the necessary survivors.
// Lexicographic permutations index S4. Call with a record callback, or use the simple Node wrapper below.

const perms=(a)=>a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[x,...p])):[[]];
const p=perms([0,1,2,3]);
const ix=new Map(p.map((a,i)=>[a.join(''),i]));
const M=p.map(a=>p.map(b=>ix.get(b.map(x=>a[x]).join(''))));
const inv=M.map(a=>a.indexOf(0)), ord=M.map((a,i)=>{let j=i,r=1;while(j){j=a[j];r++;}return r;});
const G=24, bits=Array.from({length:48},(_,i)=>1n<<BigInt(i));const bitix=new Map(bits.map((b,i)=>[b,i]));
const R=M.map((_,a)=>M.map((_,i)=>M[i][a]));
const BT=R.map(a=>a.map((s,i)=>bits[s]^bits[i]));
function mat(q){return Array.from({length:2*G},(_,i)=>{const j=i%G,k=i>=G?2:0;return BT[q[k]][j]|(BT[q[k+1]][j]<<24n);});}
function rank(rows){const d=[];let n=0;for(let v of rows){while(v){const j=bitix.get(v&-v);if(d[j])v^=d[j];else{d[j]=v;n++;break;}}}return n;}
function gen(q){let seen=new Set([0]),Q=[0];for(const i of Q)for(const a of q){const j=M[i][a];if(!seen.has(j)){seen.add(j);Q.push(j);}}return seen.size===24;}
function valid([a,b,c,d]){return a*b*c*d!==0&&a!==b&&a!==c&&b!==d&&c!==d&&M[inv[a]][b]!==M[inv[c]][d];}

function balancedDirect(T) {
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let u=0;u<3;u++)for(let v=u+1;v<3;v++)
  if(M[inv[T[i][u]]][T[i][v]]===M[inv[T[j][u]]][T[j][v]])return true;
 return false;
}
const orderings=perms([0,1,2]), pack=([a,b,c,d])=>((a*24+b)*24+c)*24+d;
const seen=new Uint8Array(24**4),out=[];
let checked=0, connected=0,unbalanced=0,orbits=0,orbitTypes=[0,0],weightCovered=0,rankChecks=0,passingLayouts=0,weighted={};
for(let a=1;a<24;a++)for(let b=1;b<24;b++)for(let c=1;c<24;c++)for(let d=1;d<24;d++){
 const q=[a,b,c,d],T=[[0,0,0],[0,a,b],[0,c,d]],isv=valid(q);
 if(isv===balancedDirect(T))throw Error("balance");
 checked++;
 if(!isv)continue;
 unbalanced++;
 const conn=Number(gen(q));connected+=conn;
 if(seen[pack(q)])continue;
 const t=48-rank(mat(q)), orb=new Map();
 for (const pi of orderings)for(const si of orderings){
  const [i,u]=[pi[0],si[0]],base=pi.slice(1).flatMap(j=>si.slice(1).map(v=>M[M[inv[T[j][u]]][T[j][v]]][M[inv[T[i][v]]][T[i][u]]]));
  for(let z=0;z<24;z++){const w=base.map(y=>M[M[z][y]][inv[z]]);orb.set(pack(w),w);}
 }
 if(!orb.has(pack(q)))throw Error("identity");
 let n=0;for(const [wKey,w] of orb){
  if(!valid(w)||Number(gen(w))!==conn||seen[wKey])throw Error("overlap or disconnect");
  if(n%Math.max(1,Math.floor(orb.size/7))===0){if(48-rank(mat(w))!==t)throw Error("gauge rank");rankChecks++;}
  seen[wKey]=1;n++;
 }
 orbits++;orbitTypes[conn]++;weightCovered+=orb.size;weighted[t]=(weighted[t]??0)+orb.size;
 {out.push({q,t,orders:q.map(v=>ord[v]),weight:orb.size,conn});passingLayouts+=orb.size;}
}
if(unbalanced!==weightCovered)throw Error('coverage '+unbalanced+' '+weightCovered);
const DATA=out;
record({checked,unbalanced,connected,orbits,orbitTypes,weightCovered,rankChecks,analyzedOrbits:out.length,analyzedLayouts:passingLayouts,weighted});
function nullBasis(rows,n){const basis=[];for(let v of rows){while(v){const j=bitix.get(v&-v);if(basis[j])v^=basis[j];else{basis[j]=v;break;}}}
 const free=[];for(let i=0;i<n;i++)if(!basis[i])free.push(i);
 const vectors=free.map(i=>{let v=bits[i];for(let j=n-1;j>=0;j--)if(basis[j]){let x=basis[j]&v,b=0;while(x){x&=x-1n;b^=1;}if(b)v|=bits[j];}return v;});
 return {free,vectors};
}
function tr(rows,n){const out=Array(n).fill(0n);for(let i=0;i<rows.length;i++){let v=rows[i];while(v){const b=v&-v;out[bitix.get(b)]|=bits[i];v^=b;}}return out;}
function fix(A, m, dual){
 const d=A.free.length, mat=Array(d).fill(0n);
 for(let j=0;j<d;j++){let v=A.vectors[j], w=0n;while(v){const b=v&-v, i=bitix.get(b);w|=bits[G*Math.floor(i/G)+M[m][i%G]];v^=b;}
  w^=A.vectors[j];for(let k=0;k<d;k++)if(w&bits[A.free[k]])mat[k]|=bits[j];
 }return nullBasis(dual?tr(mat,d):mat,d).vectors;
}
function expandedRank(A,E,which){
 const lim=which===0?9:21;
 const q=Array.from({length:lim},()=>[]);
 const add=(r,c,terms)=>(q[r].push([c,terms]));
 if(which===0){
  for(let i=0;i<3;i++)for(let j=0;j<4;j++)for(let v=0;v<3;v++)add(3*i+v,3*j+v,A[i][j]);
  for(let i=0;i<3;i++)for(let u=0;u<3;u++)for(let v=0;v<3;v++)add(3*i+u,12+3*i+v,E[u][v]);
 } else {
  for(let j=0;j<4;j++)for(let u=0;u<3;u++)for(let v=0;v<3;v++)add(3*j+u,3*j+v,E[u][v]);
  for(let i=0;i<3;i++)for(let j=0;j<4;j++)for(let v=0;v<3;v++)add(12+3*i+v,3*j+v,A[i][j]);
 }
 const b=Array.from({length:504},(_,i)=>1n<<BigInt(i));
 let piv=new Map(),rank=0;
 for(const row of q)for(let x=0;x<24;x++){
  let val=0n;for(const [c,z] of row)for(const [a,isleft] of z)val^=b[24*c+(isleft?M[a][x]:M[x][a])];
  while(val){const key=val&-val;if(piv.has(key))val^=piv.get(key);else {piv.set(key,val);rank++;break;}}
 }return rank;
}

const pkey=x=>x.map(m=>m.slice().sort().join('')).sort().join('|');
const matchings=[[],[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
const matchid=new Map(matchings.map((a,i)=>[pkey(a),i]));
const rho=p.map(a=>matchings.map(m=>matchid.get(pkey(m.map(pair=>pair.map(x=>a[x]))))));
for(let i=0;i<G;i++)for(let j=0;j<G;j++)for(let x=0;x<4;x++)if(rho[M[i][j]][x]!==rho[i][rho[j][x]])throw Error('rho action');
function ird(m){
 return [0,1,2,3].map(x=>[1,2].reduce((n,v,i)=>{
  const w=x&rho[inv[m]][v];return n|((Number(Boolean(w&1))^Number(Boolean(w&2)))<<i);
 },0));
}
function twistFix(A,m,dual){
 const d=A.free.length,mat=Array(2*d).fill(0n),F=dual?rho[m]:ird(m);
 for(let j=0;j<d;j++){
  let v=A.vectors[j],w=0n;while(v){const b=v&-v,i=bitix.get(b);w|=bits[G*Math.floor(i/G)+M[m][i%G]];v^=b;}
  for(let k=0;k<d;k++)if(w&bits[A.free[k]])for(let i=0;i<2;i++)for(let z=0;z<2;z++)if(F[1<<i]&(1<<z))mat[2*k+z]|=bits[2*j+i];
 }
 for(let i=0;i<2*d;i++)mat[i]^=bits[i];
 return nullBasis(dual?tr(mat,2*d):mat,2*d).vectors;
}
function twistedExpanded(q,l){
 const n=21*G*2, b=Array.from({length:n},(_,i)=>1n<<BigInt(i));
 const E=[[0,0,0],[0,q[0],q[1]],[0,q[2],q[3]]];
 const H=Array(9*G*2).fill(0n),V=Array(n).fill(0n);
 const slot=(s,x,u)=>(s*G+x)*2+u;
 const insert=(row,s,a,isleft,x,u)=>{
  if(!isleft)return row^b[slot(s,M[x][a],u)];
  for(let v=0;v<2;v++)if(rho[a][1<<v]&(1<<u))row^=b[slot(s,M[inv[a]][x],v)];
  return row;
 };
 function left(row,i,u,x,e){
  row=insert(row,3*i+u,0,true,x,e);
  row=insert(row,3*i+u,l[i],true,x,e);
  return insert(row,9+u,0,true,x,e);
 }
 for(let i=0;i<3;i++)for(let u=0;u<3;u++)for(let x=0;x<G;x++)for(let z=0;z<2;z++){
  let h=left(0n,i,u,x,z);for(let j=0;j<3;j++)h=insert(h,12+3*i+j,E[u][j],false,x,z);
  H[slot(3*i+u,x,z)]=h;
  V[slot(12+3*i+u,x,z)]=left(0n,i,u,x,z);
 }
 for(let i=0;i<4;i++)for(let u=0;u<3;u++)for(let x=0;x<G;x++)for(let z=0;z<2;z++){
  let v=0n;for(let j=0;j<3;j++)v=insert(v,3*i+j,E[u][j],false,x,z);
  V[slot(3*i+u,x,z)]=v;
 }
 const keys=new Map(b.map((v,i)=>[v,i]));
 function rb(rows){let n=0;const e=new Map();for(let v of rows)while(v){const t=v&-v;if(e.has(t))v^=e.get(t);else{e.set(t,v);n++;break;}}return n;}
 for(let v of H){let z=0n;while(v){const q=v&-v;z^=V[keys.get(q)];v^=q;}if(z)throw Error('twisted commutation');}
 return n-rb(H)-rb(V);
}
const complement=DATA.filter(x=>x.t>=16);if(complement.reduce((n,x)=>n+x.weight,0)!==7112)throw Error('coverage '+JSON.stringify(complement));
const vals=[];
for(const {q,t,weight} of complement){
 const e=mat(q),u=nullBasis(e,2*G),vd=nullBasis(tr(e,2*G),2*G);
 const U=M.map((_,i)=>i?fix(u,i,true):[]),V=M.map((_,i)=>i?fix(vd,i,false):[]);
 const Ut=M.map((_,i)=>i?twistFix(u,i,true):[]),Vt=M.map((_,i)=>i?twistFix(vd,i,false):[]);
 function ks(t,A,i,j,l){return A[i].length+A[j].length+A[l].length-rank([...A[i],...A[j],...A[l]]);}
 let n=0,controls=0,best=0,bestk=0,bestt=0,witness;
 for(let i=1;i<G;i++)for(let j=i+1;j<G;j++)for(let l=j+1;l<G;l++){
  if(Number(ord[i]===2)+Number(ord[j]===2)+Number(ord[l]===2)>1)continue;
  const k=t+ks(t,U,i,j,l)+ks(t,V,i,j,l),tw=2*t+ks(t,Ut,i,j,l)+ks(t,Vt,i,j,l);
  n++;
  if(n%79===1){if(tw!==twistedExpanded(q,[i,j,l]))throw Error('twisted expanded');controls++;}
  bestk=Math.max(bestk,k);bestt=Math.max(bestt,tw);
  if(tw>best){best=tw;witness=[i,j,l,k,tw];}
 }
 if(witness[4]!==twistedExpanded(q,witness.slice(0,3)))throw Error('max expanded');
 vals.push({q,t,weight,n,controls:controls+1,best,bestk,bestt,witness});
}
record(vals);


