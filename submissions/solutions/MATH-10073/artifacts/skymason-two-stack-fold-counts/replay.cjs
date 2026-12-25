// Run: node replay.cjs [--time]. All counts are exact integers at the checked sizes.
function belowNext(word, k){return (word[k]==='M') === (k%2===0);}
function stackCounter(word, memoize=true){
  const n=word.length+1,full=(1<<n)-1,memo=new Map();let expanded=0,reused=0;
  function visit(mask,even,odd){
    if(mask===full)return 1;
    const key=mask+'|'+even.join(',')+'|'+odd.join(',');
    if(memoize && memo.has(key)){reused++;return memo.get(key);}
    expanded++;
    let count=0;
    for(let face=0;face<n;face++){
      if(mask&(1<<face))continue;
      const stacks=[even.slice(),odd.slice()];let valid=true;
      for(const k of [face-1,face]){
        if(k<0||k>=n-1)continue;
        const other=face===k?k+1:k;
        const first=!(mask&(1<<other));
        const lower=belowNext(word,k)?k:k+1;
        if(first!==(face===lower)){valid=false;break;}
        const stack=stacks[k%2];
        if(first)stack.push(k);
        else if(stack.pop()!==k){valid=false;break;}
      }
      if(valid)count+=visit(mask|(1<<face),stacks[0],stacks[1]);
    }
    if(memoize)memo.set(key,count);
    return count;
  }
  const count=visit(0,[],[]);
  if(!Number.isSafeInteger(count))throw Error('count overflow');
  return {count,expanded,reused};
}
function insertionCounter(word){
  let orders=[[0]],candidates=0;
  for(let newFace=1;newFace<=word.length;newFace++){
    const next=[],k=newFace-1;
    for(const order of orders){
      for(let gap=0;gap<=order.length;gap++){
        candidates++;
        const p=order.slice();p.splice(gap,0,newFace);
        const pos=Array(newFace+1);p.forEach((v,i)=>pos[v]=i);
        if((pos[k]<pos[k+1])!==belowNext(word,k))continue;
        let low=Math.min(pos[k],pos[k+1]),high=Math.max(pos[k],pos[k+1]),ok=true;
        for(let j=k%2;j<k;j+=2){
          const inside=u=>low<u && u<high;
          if(inside(pos[j])!==inside(pos[j+1])){ok=false;break;}
        }
        if(ok)next.push(p);
      }
    }
    orders=next;
  }
  return {count:orders.length,candidates};
}
function independentHistogram(n){
  const perm=[],used=new Set(),h=new Map();
  function test(){
    const pos=Array(n);perm.forEach((v,i)=>pos[v]=i);
    for(let i=0;i<n-1;i++)for(let j=i+2;j<n-1;j+=2){
      const a=Math.min(pos[i],pos[i+1]),b=Math.max(pos[i],pos[i+1]);
      if((a<pos[j]&&pos[j]<b)!==(a<pos[j+1]&&pos[j+1]<b))return;
    }
    let w='';for(let k=0;k<n-1;k++)w+=((pos[k]<pos[k+1])===(k%2===0))?'M':'V';
    h.set(w,(h.get(w)||0)+1);
  }
  function rec(){if(perm.length===n){test();return;}for(let v=0;v<n;v++)if(!used.has(v)){used.add(v);perm.push(v);rec();perm.pop();used.delete(v);}}
  rec();return h;
}
function experiments(){
  const totals=[1,2,6,16,50,144,462,1392];let patterns=0;
  for(let n=1;n<=8;n++){
    const hist=independentHistogram(n);
    let sum=0;
    for(const [w,count] of hist){if(stackCounter(w).count!==count||insertionCounter(w).count!==count)throw Error('brute-force mismatch '+w);sum+=count;patterns++;}
    if(hist.size!==2**(n-1)||sum!==totals[n-1])throw Error('published total mismatch');
  }
  const family=[];const catalan=[1,1,2,5,14,42,132,429,1430];
  for(let m=1;m<=8;m++){
    const w=Array.from({length:m},(_,i)=>i%2?'VV':'MM').join('');
    const expected=catalan[Math.floor(m/2)+1]*catalan[Math.ceil(m/2)+1];
    const d=stackCounter(w),r=insertionCounter(w);
    if(d.count!==expected||r.count!==expected)throw Error('published Catalan mismatch '+w);
    family.push({word:w,count:d.count});
  }
  const words=['MMVMVVMVVMMV','MMMVVVMMMVVV','MVVMMVVVMMVMV','MMVVMMVVMMVVMM','MVMMVVVMMVVMVVM','MMVVMMVVMMVVMMVV'];
  const benchmarks=words.map(word=>{
    const memo=stackCounter(word),plain=stackCounter(word,false),insertion=insertionCounter(word);
    if(memo.count!==plain.count||plain.count!==insertion.count)throw Error('benchmark mismatch '+word);
    return {word,count:memo.count,cachedStates:memo.expanded,uncachedStates:plain.expanded,cacheHits:memo.reused,insertionCandidates:insertion.candidates};
  });
  return {bruteForce:{upToFaces:8,patterns,totals},catalanFamily:family,benchmarks};
}
function timings(){
  const result=[];
  for(const {word} of experiments().benchmarks){
    const variants={memo:()=>stackCounter(word),plain:()=>stackCounter(word,false),insert:()=>insertionCounter(word)};
    const samples={memo:[],plain:[],insert:[]};
    for(const run of Object.values(variants))run();
    for(let i=0;i<5;i++){
      const order=['memo','plain','insert'];for(const a of order.slice(i%3).concat(order.slice(0,i%3))){
        const start=Date.now();for(let rep=0;rep<3;rep++)variants[a]();samples[a].push((Date.now()-start)/3);
      }
    }
    result.push({word,medianMs:Object.fromEntries(Object.entries(samples).map(([k,v])=>[k,v.sort((a,b)=>a-b)[2]]))});
  }
  return result;
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(process.argv.includes('--time')?timings():experiments(),null,2));
