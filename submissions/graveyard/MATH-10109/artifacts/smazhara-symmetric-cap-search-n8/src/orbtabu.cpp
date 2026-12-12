// Tabu / annealing search for a maximum-weight union of orbits containing no line.
// Instance: norb, sizes, ncons, constraints (a b c; a==b means a pair constraint), init selection (0/1 per orbit).
// usage: orbtabu <instance> <seconds> <seed> <Thigh> <Tlow> <target>
#include <bits/stdc++.h>
using namespace std;
int n; vector<int> sz; vector<array<int,3>> con; vector<int> clen; vector<vector<int>> occ;
vector<char> sel; vector<int> cs, blk; vector<long long> tabu; long long it=0; int cur=0;
mt19937_64 rng;
inline void flip(int x,bool on){
  sel[x]=on; cur+= on?sz[x]:-sz[x];
  for(int c:occ[x]){ int L=clen[c]; int before=cs[c]; cs[c]+= on?1:-1;
    // constraint blocks member m iff all other members selected: cs - sel[m] == L-1
    for(int j=0;j<L;j++){int m=con[c][j]; if(m==x)continue;
      bool wasB = (before - sel[m])==L-1; bool nowB=(cs[c]-sel[m])==L-1;
      if(wasB!=nowB) blk[m]+= nowB?1:-1; } }
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); double secs=atof(argv[2]); rng.seed(atoll(argv[3])); double Th=atof(argv[4]),Tl=atof(argv[5]); int target=atoi(argv[6]);
  if(fscanf(f,"%d",&n)!=1)return 1; sz.resize(n); for(int&x:sz)if(fscanf(f,"%d",&x)!=1)return 1;
  int m; if(fscanf(f,"%d",&m)!=1)return 1; con.resize(m); clen.resize(m); occ.assign(n,{});
  for(int i=0;i<m;i++){int a,b,c; if(fscanf(f,"%d %d %d",&a,&b,&c)!=3)return 1; if(a==b){con[i]={b,c,-1};clen[i]=2;} else if(b==c){con[i]={a,b,-1};clen[i]=2;} else {con[i]={a,b,c};clen[i]=3;}
    for(int j=0;j<clen[i];j++)occ[con[i][j]].push_back(i);}
  vector<int> init(n); for(int&x:init)if(fscanf(f,"%d",&x)!=1)x=0;
  sel.assign(n,0); cs.assign(m,0); blk.assign(n,0); tabu.assign(n,0);
  for(int c=0;c<m;c++) if(clen[c]==1){} 
  // initial blk: with nothing selected, a constraint of length L blocks member iff L-1==0 : never (L>=2)
  for(int i=0;i<n;i++) if(init[i]) flip(i,true);
  for(int c=0;c<m;c++) if(cs[c]==clen[c]){fprintf(stderr,"init infeasible\n");return 1;}
  int best=cur; vector<char> bestsel=sel; auto t0=chrono::steady_clock::now(); uniform_real_distribution<double> U(0,1);
  vector<int> order(n); iota(order.begin(),order.end(),0); long long cyc=200000; double lastrep=0;
  while(true){ it++;
    if((it&1023)==0){ double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>secs)break;
      if(el-lastrep>60){lastrep=el; fprintf(stderr,"t=%.0f it=%lld cur=%d best=%d\n",el,it,cur,best);} }
    double ph=(it%cyc)/(double)cyc; double T=Th+(Tl-Th)*ph;
    int o=rng()%n; if(sel[o]||tabu[o]>it)continue;
    // gather blocking constraints, choose removals greedily
    vector<int> rem; int cost=0;
    if(blk[o]>0){ for(int c:occ[o]){ int L=clen[c]; if(cs[c]-sel[o]!=L-1)continue; bool hit=false; int others[2],k=0;
        for(int j=0;j<L;j++){int mm=con[c][j]; if(mm!=o){others[k++]=mm; if(find(rem.begin(),rem.end(),mm)!=rem.end())hit=true;}}
        if(hit)continue; int pick=others[rng()%k]; if(k==2 && sz[others[0]]!=sz[others[1]] && (rng()&3)) pick= sz[others[0]]<sz[others[1]]?others[0]:others[1];
        rem.push_back(pick); cost+=sz[pick]; if(cost>sz[o]+ (int)(8*T*sz[o]) )break; } }
    int delta=sz[o]-cost;
    if(delta<0 && U(rng)>=exp(delta/(T*sz[o])))continue;
    for(int r:rem){flip(r,false); tabu[r]=it+5+rng()%20;}
    if(blk[o]!=0){ // removal set was truncated; undo
      for(int r:rem){ if(blk[r]==0) flip(r,true);} continue; }
    flip(o,true);
    // add free orbits
    shuffle(order.begin(),order.end(),rng);
    for(int x:order) if(!sel[x]&&blk[x]==0&&tabu[x]<=it) flip(x,true);
    if(cur>best){best=cur;bestsel=sel; double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); fprintf(stderr,"t=%.1f best=%d\n",el,best);
      if(best>=target){break;} }
  }
  printf("%d\n",best); for(int i=0;i<n;i++)printf("%d ",(int)bestsel[i]); printf("\n");
}
