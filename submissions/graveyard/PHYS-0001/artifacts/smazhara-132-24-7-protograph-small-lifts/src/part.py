import sys,time,json,random,itertools,drv
from multiprocessing import Pool
L=int(sys.argv[1]);npre=int(sys.argv[2]);limit=int(sys.argv[3]);ntask=int(sys.argv[4]);seed=int(sys.argv[5])
BX,BZ=drv.load_base();desc,info=drv.build(BX,BZ,L)
def task(p):
    drv.lib().set_limit(limit); return p,drv.run(desc,list(p),6)
rng=random.Random(seed)
pres=drv.prefixes(info,npre); rng.shuffle(pres); pres=pres[:ntask] if ntask else pres
tot={};keep=[];t=time.time();done=0
with Pool(5) as pool:
    for p,(h,k) in pool.imap_unordered(task,pres):
        done+=1
        for a,b in h.items(): tot[a]=tot.get(a,0)+b
        keep+=k
        json.dump({'L':L,'npre':npre,'limit':limit,'tasks_done':done,'tasks_total':len(pres),'hist':tot,'keep':keep},open(f'part_L{L}.json','w'))
        print(done,len(pres),tot,len(keep),round(time.time()-t,1),flush=True)
