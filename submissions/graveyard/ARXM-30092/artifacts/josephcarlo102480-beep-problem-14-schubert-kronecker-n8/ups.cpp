// Principal Schubert evaluation Upsilon_w = S_w(1,...,1) via the Lascoux-Schutzenberger
// transition formula (as specialised in Anderson-Panova-Petrov, arXiv:2603.20104, Thm 2.2),
// exact unsigned __int128 arithmetic (overflow-checked), memoised DFS.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128;
typedef vector<int> Perm;  // 0-based values, w[i] in 0..n-1
struct Key { u128 k; bool operator==(const Key&o)const{return k==o.k;} };
struct KH { size_t operator()(const Key&x)const{ uint64_t a=(uint64_t)x.k, b=(uint64_t)(x.k>>64); return a*0x9E3779B97F4A7C15ULL ^ (b+0x632BE59BD9B4E019ULL+(a<<6)+(a>>2)); } };
static unordered_map<Key,u128,KH> memo;
static bool overflow=false;
static size_t MEMOCAP = getenv("MEMOCAP")?strtoull(getenv("MEMOCAP"),0,10):20000000ULL;
static Perm strip(Perm w){ while(!w.empty() && w.back()==(int)w.size()-1) w.pop_back(); return w; }
static Key enc(const Perm&w){ u128 k=w.size(); for(int x:w) k=(k<<5)|(u128)x; return {k}; }
static int inv(const Perm&w){ int c=0; for(size_t i=0;i<w.size();i++) for(size_t j=i+1;j<w.size();j++) if(w[i]>w[j]) c++; return c; }
static u128 add(u128 a,u128 b){ u128 c=a+b; if(c<a) overflow=true; return c; }
u128 ups(Perm w){
  w=strip(w); int n=w.size(); if(n<=1) return 1;
  Key key=enc(w); auto it=memo.find(key); if(it!=memo.end()) return it->second;
  // r = largest index that is the '3' of a 132 pattern
  int r=-1;
  for(int rr=n-1; rr>=0 && r<0; rr--){
    int mn=INT_MAX; for(int i=0;i<rr;i++) mn=min(mn,w[i]);
    for(int s=rr+1;s<n;s++) if(w[s]<w[rr] && mn<w[s]) { r=rr; break; }
  }
  u128 res;
  if(r<0) res=1; // dominant
  else{
    int mn=INT_MAX; for(int i=0;i<r;i++) mn=min(mn,w[i]);
    int s=-1; for(int ss=n-1; ss>r; ss--) if(w[ss]<w[r] && mn<w[ss]) { s=ss; break; }
    Perm v=w; swap(v[r],v[s]);
    res=ups(v);
    int L=inv(w);
    // children v*(i,r), i<r, with length l(w): need v[i]<v[r] and no k in (i,r) with v[i]<v[k]<v[r]
    for(int i=0;i<r;i++){
      if(v[i]<v[r]){ bool ok=true; for(int k=i+1;k<r;k++) if(v[i]<v[k]&&v[k]<v[r]){ok=false;break;}
        if(ok){ Perm u=v; swap(u[i],u[r]); (void)L; res=add(res,ups(u)); } }
    }
  }
  if(memo.size()>MEMOCAP) memo.clear();
  memo[key]=res; return res;
}
string s128(u128 x){ if(x==0) return "0"; string s; while(x){ s+=char('0'+(int)(x%10)); x/=10;} reverse(s.begin(),s.end()); return s; }
int main(int argc,char**argv){
  // mode "eval": read permutations (1-based, space separated) one per line, print Upsilon
  // mode "kron n k": for all w in S_n (w <= w^{-1} lexicographically), print w, U_w, U_{w (x) 1_k}
  string mode=argv[1];
  if(mode=="eval"){ string line; while(getline(cin,line)){ istringstream is(line); Perm w; int x; while(is>>x) w.push_back(x-1); cout<<s128(ups(w))<<(overflow?" OVERFLOW":"")<<"\n"; } return 0; }
  int n=atoi(argv[2]), k=atoi(argv[3]);
  int part = argc>5? atoi(argv[4]):0, nparts = argc>5? atoi(argv[5]):1; // optional split on w(1) mod nparts
  Perm w(n); iota(w.begin(),w.end(),0);
  long cnt=0, viol=0; double minratio=1e300; string arg;
  do{
    Perm wi(n); for(int i=0;i<n;i++) wi[w[i]]=i;
    if(w[0]%nparts!=part) continue;
    if(wi<w) continue; // Upsilon_w = Upsilon_{w^-1} and (w(x)1_k)^-1 = w^-1 (x) 1_k
    Perm K(n*k); for(int i=0;i<n;i++) for(int a=0;a<k;a++) K[k*i+a]=k*w[i]+a;
    u128 uw=ups(w), uk=ups(K);
    // compare uk >= uw^(k*k) exactly
    u128 p=1; bool big=false; for(int t=0;t<k*k;t++){ if(p> ((~(u128)0)/ (uw?uw:1))) {big=true;break;} p*=uw; }
    bool ok = !big && uk>=p;
    cnt++; if(!ok){ viol++; }
    string ws; for(int x:w) ws+=to_string(x+1)+(n>9?",":"");
    cout<<ws<<" "<<s128(uw)<<" "<<s128(uk)<<" "<<(big?string("POW_OVERFLOW"):s128(p))<<(ok?"":" VIOLATION")<<"\n";
  } while(next_permutation(w.begin(),w.end()));
  cerr<<"n="<<n<<" k="<<k<<" part="<<part<<"/"<<nparts<<" checked "<<cnt<<" (w up to inverse) violations="<<viol<<" overflow="<<overflow<<" memo="<<memo.size()<<"\n";
}
