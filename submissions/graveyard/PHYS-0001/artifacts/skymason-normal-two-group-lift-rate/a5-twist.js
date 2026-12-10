const record = (result) => console.log(JSON.stringify(result));
// Exhaustive normalized A5 right layouts, all eligible left triples on the necessary survivors.
// Lexicographic even permutations index A5.

const perms=(a)=>a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[x,...p])):[[]];
const p=perms([0,1,2,3,4]).filter(a=>a.reduce((n,x,i)=>n+a.slice(i+1).filter(y=>y<x).length,0)%2===0);
const ix=new Map(p.map((a,i)=>[a.join(''),i]));
const M=p.map(a=>p.map(b=>ix.get(b.map(x=>a[x]).join(''))));
const inv=M.map(a=>a.indexOf(0)), ord=M.map((a,i)=>{let j=i,r=1;while(j){j=a[j];r++;}return r;});
const G=60, bits=Array.from({length:256},(_,i)=>1n<<BigInt(i));const bitix=new Map(bits.map((b,i)=>[b,i]));
const R=M.map((_,a)=>M.map((_,i)=>M[i][a]));
const BT=R.map(a=>a.map((s,i)=>bits[s]^bits[i]));
function mat(q){return Array.from({length:2*G},(_,i)=>{const j=i%G,k=i>=G?2:0;return BT[q[k]][j]|(BT[q[k+1]][j]<<60n);});}
function rank(rows){const d=[];let n=0;for(let v of rows){while(v){const j=bitix.get(v&-v);if(d[j])v^=d[j];else{d[j]=v;n++;break;}}}return n;}
function gen(q){let seen=new Set([0]),Q=[0];for(const i of Q)for(const a of q){const j=M[i][a];if(!seen.has(j)){seen.add(j);Q.push(j);}}return seen.size===60;}
function valid([a,b,c,d]){return a*b*c*d!==0&&a!==b&&a!==c&&b!==d&&c!==d&&M[inv[a]][b]!==M[inv[c]][d];}

function balancedDirect(T) {
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let u=0;u<3;u++)for(let v=u+1;v<3;v++)
  if(M[inv[T[i][u]]][T[i][v]]===M[inv[T[j][u]]][T[j][v]])return true;
 return false;
}

const orderings=perms([0,1,2]), pack=([a,b,c,d])=>((a*60+b)*60+c)*60+d;
const domain=60**4,seen=new Uint8Array(domain),out=[];
const conj=M.map((_,z)=>M.map((_,y)=>M[M[z][y]][inv[z]]));
let checked=0,connected=0,unbalanced=0,orbits=0,orbitTypes=[0,0],weightCovered=0,rankChecks=0,balanceChecks=0,passingLayouts=0,weighted={};
function decode(x){const d=x%60;x=(x-d)/60;const c=x%60;x=(x-c)/60;const b=x%60;return [(x-b)/60,b,c,d];}
for(let a=1;a<60;a++)for(let b=1;b<60;b++)for(let c=1;c<60;c++)for(let d=1;d<60;d++){
 checked++;
 const qa=((a*60+b)*60+c)*60+d;
 if(!seen[qa]&&checked%313===0){const T=[[0,0,0],[0,a,b],[0,c,d]];
  if(valid([a,b,c,d])===balancedDirect(T))throw Error('balance');
  balanceChecks++;}
 if(!valid([a,b,c,d]))continue;
 unbalanced++;
 if(seen[qa]) continue;
 const q=[a,b,c,d],T=[[0,0,0],[0,a,b],[0,c,d]],conn=Number(gen(q));
 const t=120-rank(mat(q)),orb=[];
 for(const pi of orderings)for(const si of orderings){
  const [i,u]=[pi[0],si[0]],base=pi.slice(1).flatMap(j=>si.slice(1).map(v=>M[M[inv[T[j][u]]][T[j][v]]][M[inv[T[i][v]]][T[i][u]]]));
  for(const j of conj){const key=((j[base[0]]*60+j[base[1]])*60+j[base[2]])*60+j[base[3]];
   if(seen[key]===2)continue;
   if(seen[key]===1)throw Error('orbits overlap');
   seen[key]=2;orb.push(key);}
 }
 if(seen[qa]!==2)throw Error('identity');
 const step=Math.max(1,Math.floor(orb.length/3));
 for(let j=0;j<orb.length;j++){
  const key=orb[j];seen[key]=1;
  if(j%step===0){const w=decode(key);if(!valid(w)||gen(w)!==Boolean(conn)||120-rank(mat(w))!==t)throw Error('gauge rank');rankChecks++;}
 }
 orbits++;orbitTypes[conn]++;weightCovered+=orb.length;connected+=conn*orb.length;weighted[t]=(weighted[t]??0)+orb.length;
 if(t>=38){out.push({q,t,orders:q.map(v=>ord[v]),weight:orb.length,conn});passingLayouts+=orb.length;}
}
if(unbalanced!==weightCovered)throw Error('coverage '+unbalanced+' '+weightCovered);
const DATA=out;
record({checked,unbalanced,connected,orbits,orbitTypes,weightCovered,rankChecks,balanceChecks,passingOrbits:out.length,passingLayouts,weighted});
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
 const b=Array.from({length:1260},(_,i)=>1n<<BigInt(i));
 let piv=new Map(),rank=0;
 for(const row of q)for(let x=0;x<60;x++){
  let val=0n;for(const [c,z] of row)for(const [a,isleft] of z)val^=b[60*c+(isleft?M[a][x]:M[x][a])];
  while(val){const key=val&-val;if(piv.has(key))val^=piv.get(key);else {piv.set(key,val);rank++;break;}}
 }return rank;
}
const fm=(a,b)=>{let z=0;while(b){if(b&1)z^=a;a<<=1;if(a&4)a^=7;b>>=1;}return z;};
const fi=[0,1,3,2];const sl=Array(60).fill(null);
for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)if((fm(a,d)^fm(b,c))===1){
 const pts=[0,1,2,3,4].map(z=>{const x=z<4?1:0,y=z<4?z:1,u=fm(a,x)^fm(b,y),v=fm(c,x)^fm(d,y);return u?fm(v,fi[u]):4;});
 const idx=ix.get(pts.join(''));if(idx==null||sl[idx])throw Error('projective identification');sl[idx]=[a,b,c,d];}
if(sl.some(x=>!x))throw Error('incomplete group');
const nat=sl.map(([a,b,c,d])=>Array.from({length:16},(_,x)=>{const u=x&3,v=x>>2;return (fm(a,u)^fm(b,v))|((fm(c,u)^fm(d,v))<<2);}));
function parity(x){let b=0;while(x){x&=x-1;b^=1}return b;}
const del=p.map(a=>Array.from({length:16},(_,x)=>{x|=parity(x)<<4;let y=0;for(let i=0;i<5;i++)if((x>>i)&1)y|=1<<a[i];return y&15;}));
for(let i=0;i<60;i++)for(let j=0;j<60;j++)for(let x=0;x<16;x++)
 if(nat[M[i][j]][x]!==nat[i][nat[j][x]]||del[M[i][j]][x]!==del[i][del[j][x]])throw Error('group-table action');
function radCheck(){
 const dictionary=new Map(),kernel=[];
 for(let i=0;i<60;i++){
  let v=1;for(let j=0;j<4;j++){v|=del[i][1<<j]<<(1+4*j);v|=sl[i][j]<<(17+2*j);}
  let c=bits[i];
  while(v){const l=v&-v,u=dictionary.get(l);if(!u){dictionary.set(l,[v,c]);break;}v^=u[0];c^=u[1];}
  if(!v)kernel.push(c);
 }
 if(dictionary.size!==25||kernel.length!==35)throw Error('algebra image dimension');
 const mul=(a,b)=>{let q=0n;while(a){const x=a&-a,i=bitix.get(x);a^=x;let c=b;while(c){const y=c&-c,j=bitix.get(y);c^=y;q^=bits[M[i][j]];}}return q;};
 let pow=kernel;const dimensions=[pow.length];
 while(pow.length){const U=new Map();
  for(const a of pow)for(const b of kernel){let v=mul(a,b);while(v){const j=v&-v;if(U.has(j))v^=U.get(j);else{U.set(j,v);break;}}}
  if(U.size>=pow.length)throw Error('not nilpotent');
  pow=[...U.values()];dimensions.push(pow.length);
 }
 return {rank:dictionary.size,kernelPowers:dimensions};
}
record(radCheck());
let rho;
function ird(m){
 return Array.from({length:16},(_,x)=>[1,2,4,8].reduce((n,v,i)=>{
  let w=x&rho[inv[m]][v],b=0;while(w){w&=w-1;b^=1;}return n|(b<<i);
 },0));
}
function twistFix(A,m,dual){
 const d=A.free.length,mat=Array(D*d).fill(0n),F=dual?rho[m]:ird(m);
 for(let j=0;j<d;j++){
  let v=A.vectors[j],w=0n;while(v){const b=v&-v,i=bitix.get(b);w|=bits[G*Math.floor(i/G)+M[m][i%G]];v^=b;}
  for(let k=0;k<d;k++)if(w&bits[A.free[k]])for(let i=0;i<D;i++)for(let z=0;z<D;z++)if(F[1<<i]&(1<<z))mat[D*k+z]|=bits[D*j+i];
 }
 for(let i=0;i<D*d;i++)mat[i]^=bits[i];
 return nullBasis(dual?tr(mat,D*d):mat,D*d).vectors;
}
function twistedExpanded(q,l){
 const n=21*G*D, b=Array.from({length:n},(_,i)=>1n<<BigInt(i));
 const E=[[0,0,0],[0,q[0],q[1]],[0,q[2],q[3]]];
 const H=Array(9*G*D).fill(0n),V=Array(n).fill(0n);
 const slot=(s,x,u)=>(s*G+x)*D+u;
 const insert=(row,s,a,isleft,x,u)=>{
  if(!isleft)return row^b[slot(s,M[x][a],u)];
  for(let v=0;v<D;v++)if(rho[a][1<<v]&(1<<u))row^=b[slot(s,M[inv[a]][x],v)];
  return row;
 };
 function left(row,i,u,x,e){
  row=insert(row,3*i+u,0,true,x,e);
  row=insert(row,3*i+u,l[i],true,x,e);
  return insert(row,9+u,0,true,x,e);
 }
 for(let i=0;i<3;i++)for(let u=0;u<3;u++)for(let x=0;x<G;x++)for(let z=0;z<D;z++){
  let h=left(0n,i,u,x,z);for(let j=0;j<3;j++)h=insert(h,12+3*i+j,E[u][j],false,x,z);
  H[slot(3*i+u,x,z)]=h;
  V[slot(12+3*i+u,x,z)]=left(0n,i,u,x,z);
 }
 for(let i=0;i<4;i++)for(let u=0;u<3;u++)for(let x=0;x<G;x++)for(let z=0;z<D;z++){
  let v=0n;for(let j=0;j<3;j++)v=insert(v,3*i+j,E[u][j],false,x,z);
  V[slot(3*i+u,x,z)]=v;
 }
 const keys=new Map(b.map((v,i)=>[v,i]));
 function rb(rows){let n=0;const e=new Map();for(let v of rows)while(v){const t=v&-v;if(e.has(t))v^=e.get(t);else{e.set(t,v);n++;break;}}return n;}
 for(let v of H){let z=0n;while(v){const q=v&-v;z^=V[keys.get(q)];v^=q;}if(z)throw Error('twisted commutation');}
 return n-rb(H)-rb(V);
}


const D=4;
const vals=[];
for(const {q,t,weight,conn} of DATA){
 const e=mat(q),u=nullBasis(e,2*G),vd=nullBasis(tr(e,2*G),2*G);
 for(const [tag,action] of [['natural',nat],['deleted',del]]){
  rho=action;
  const U=M.map((_,i)=>i?twistFix(u,i,true):[]),V=M.map((_,i)=>i?twistFix(vd,i,false):[]);
  const pair=(A)=>A.map(a=>A.map(b=>a.length+b.length-rank([...a,...b]))),pu=pair(U),pv=pair(V);
  let n=0,ec=0,controls=0,best=0,witness;
  for(let i=1;i<G;i++)for(let j=i+1;j<G;j++)for(let l=j+1;l<G;l++){
   if(Number(ord[i]===2)+Number(ord[j]===2)+Number(ord[l]===2)>1)continue;
   const a=U[i],b=U[j],c=U[l],d=V[i],f=V[j],g=V[l];
   const cap=D*t+Math.min(pu[i][j]+c.length,pu[i][l]+b.length,pu[j][l]+a.length)+Math.min(pv[i][j]+g.length,pv[i][l]+f.length,pv[j][l]+d.length);
   n++;
   if(cap<=best&&n%13231!==1)continue;
   ec++;
   const k=D*t+a.length+b.length+c.length+d.length+f.length+g.length-rank([...a,...b,...c])-rank([...d,...f,...g]);
   if(k>best){best=k;witness=[i,j,l];}
   if(n%13231===1){if(k!==twistedExpanded(q,[i,j,l]))throw Error('expanded');controls++;}
  }
  if(best!==twistedExpanded(q,witness))throw Error('max expanded');
  vals.push({tag,q,t,weight,conn,n,ec,controls:controls+1,best,witness});
 }
}
record({classes:DATA.length,triples:vals.reduce((n,x)=>n+x.n,0),controls:vals.reduce((n,x)=>n+x.controls,0),exactUnpruned:vals.reduce((n,x)=>n+x.ec,0),maxNatural:Math.max(...vals.filter(x=>x.tag==="natural").map(x=>x.best)),maxDeleted:Math.max(...vals.filter(x=>x.tag==="deleted").map(x=>x.best)),detail:vals});

