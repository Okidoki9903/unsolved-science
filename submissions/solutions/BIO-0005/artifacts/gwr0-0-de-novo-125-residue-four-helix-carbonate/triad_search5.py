import sys; sys.path.insert(0,'.')
import numpy as np, json, build_backbone as bb, rotalib
L,loop=26,7; ch,_=bb.build_bundle(None,L=L,loop=loop,verbose=False); starts=[0,L+loop,2*(L+loop),3*(L+loop)]
lib=rotalib.load()
BB={ri:{nm:ch.atoms[ch.res[ri][nm]][1] for nm in ('N','CA','C','O') if ch.res[ri][nm] is not None} for ri in range(len(ch.res))}
def place(ri,rot): return rotalib.place(rot,BB[ri]['N'],BB[ri]['CA'],BB[ri]['C'])
def pc(P1,P2,cut=2.6): return int((np.linalg.norm(P1[:,None,:]-P2[None,:,:],axis=2)<cut).sum())
# candidate Ser/His pairs
SH=[]
for i in range(L):
  ri=starts[1]+i
  for j in range(L):
    rj=starts[2]+j
    if np.linalg.norm(BB[ri]['CA']-BB[rj]['CA'])>13: continue
    for a,rs in enumerate(lib['SER']):
      ds=place(ri,rs)
      for b,rh in enumerate(lib['HIS']):
        dh=place(rj,rh)
        d=np.linalg.norm(ds['OG']-dh['NE2'])
        if 2.55<=d<=3.25:
          SH.append((abs(d-2.8),i,j,a,b,ds,dh))
SH.sort(); print('SH',len(SH),flush=True)
best=[]
seen=set()
for sc0,i,j,a,b,ds,dh in SH[:600]:
  for helix in (2,1):
    for k in range(L):
      if helix==2 and abs(k-j)<2: continue
      if helix==1 and abs(k-i)<2: continue
      rk=starts[helix]+k
      if np.linalg.norm(BB[rk]['CA']-BB[starts[2]+j]['CA'])>12: continue
      for c,ra in enumerate(lib['ASP']):
        da=place(rk,ra)
        dd=min(np.linalg.norm(dh['ND1']-da['OD1']),np.linalg.norm(dh['ND1']-da['OD2']))
        if not (2.55<=dd<=3.30): continue
        Ps=np.array(list(ds.values())); Ph=np.array(list(dh.values())); Pa=np.array(list(da.values()))
        if pc(Ps,Pa)+pc(Ph,Pa)>0: continue
        key=(i,j,helix,k)
        if key in seen: continue
        seen.add(key)
        # burial: mean distance of sidechain atoms to protein CA centroid? use number of CA within 10 A
        cen=BB[rk]['CA']
        nbur=sum(1 for q in range(len(ch.res)) if np.linalg.norm(BB[q]['CA']-cen)<10)
        best.append((sc0+abs(dd-2.7), i,j,helix,k,a,b,c,dd,nbur))
best.sort()
print('distinct triads',len(best))
for x in best[:30]:
  print('Ser h2 %2d  His h3 %2d  Asp h%d %2d  ND1-OD %.2f  nbur %d  score %.2f'%(x[1],x[2],x[3],x[4],x[8],x[9],x[0]))
if best:
  x=best[0]
  json.dump({'SER':x[5],'HIS':x[6],'ASP':x[7],'SER_pos':[1,x[1]],'HIS_pos':[2,x[2]],'ASP_pos':[x[3],x[4]]},open('triad_choice.json','w'))
