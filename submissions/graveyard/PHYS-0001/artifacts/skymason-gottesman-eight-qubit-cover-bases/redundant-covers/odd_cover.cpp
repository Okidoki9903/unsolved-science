// Search prime cyclic incidence covers of six-local Gottesman presentations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
constexpr int M=6, N=8, B=23;
using Vec=array<int,B>;
using Source=array<int,N>;
const array<string,5> seed={"XYYXZIIZ","ZXIZXIZZ","XZZIIXZZ","YIYZIZXZ","YZXIZZIY"};
const string letters="IXZY";
int prime, enumerate_limit;
vector<int> inverse_mod;
int mod(int a){ a%=prime; return a<0 ? a+prime : a; }
bool anti(int a,int b){return a && b && a!=b;}

struct Space {
    array<Vec,B> equations{};
    array<bool,B> occupied{};
    int rank=0;
    Vec reduced(Vec v) const {
        for(int i=0;i<B;++i) {
            if(!occupied[i] || !v[i]) continue;
            int c=v[i];
            for(int j=i;j<B;++j) v[j]=mod(v[j]-c*equations[i][j]);
        }
        return v;
    }
    void add(Vec v) {
        v=reduced(v);
        for(int i=0;i<B;++i) if(v[i]) {
            int inv=inverse_mod[v[i]];
            for(int j=i;j<B;++j) v[j]=mod(v[j]*inv);
            equations[i]=v; occupied[i]=true; ++rank;
            return;
        }
    }
    vector<Vec> kernel() const {
        vector<Vec> basis;
        for(int i=0;i<B;++i) if(!occupied[i]) {
            Vec v{}; v[i]=1;
            for(int j=B-1;j>=0;--j) if(occupied[j]) {
                int dot=0;
                for(int k=j+1;k<B;++k) dot+=equations[j][k]*v[k];
                v[j]=mod(-dot);
            }
            basis.push_back(v);
        }
        return basis;
    }
};
int dot(const Vec&a,const Vec&b){int z=0;for(int j=0;j<B;++j) z+=a[j]*b[j];return mod(z);}
Vec minusv(const Vec&a,const Vec&b){Vec v;for(int j=0;j<B;++j)v[j]=mod(a[j]-b[j]);return v;}
Vec sumv(const Vec&a,const Vec&b){Vec v;for(int j=0;j<B;++j)v[j]=mod(a[j]+b[j]);return v;}
bool zero(const Vec&v){return all_of(v.begin(),v.end(),[](int j){return j==0;});}

struct PairConstraints {array<array<Vec,2>,3> matching{};};
struct TripleEdge {int u,v; Vec diff;};
struct Case {
    array<Source,M> rows{};
    array<array<Vec,N>,M> edge{};
    vector<PairConstraints> alternative;
    vector<vector<Vec>> triples;
    set<Vec> good;
    long long branches=0, viable=0, unresolved=0;
    map<int,long long> dim_histogram;

    Case(const array<int,M>&labels) {
        for(int i=0;i<M;++i) for(int k=0;k<5;++k) if(labels[i]&(1<<k))
            for(int j=0;j<N;++j) rows[i][j]^=int(letters.find(seed[k][j]));
        array<int,M+N> parent{};
        for(int j=0;j<M+N;++j) parent[j]=j;
        auto root=[&](int j){while(j!=parent[j])j=parent[j];return j;};
        int b=0;
        for(int i=0;i<M;++i) for(int j=0;j<N;++j) if(rows[i][j]) {
            int s=root(i+N),t=root(j);
            if(s!=t)parent[s]=t;
            else {if(b>=B)throw runtime_error("cycle rank"); edge[i][j][b++]=1;}
        }
        if(b!=B)throw runtime_error("cycle rank");
    }
    void assemble(Space &base){
        for(int i=0;i<M;++i)for(int j=0;j<i;++j){
            vector<Vec> diff;
            for(int q=0;q<N;++q)if(anti(rows[i][q],rows[j][q]))
                diff.push_back(minusv(edge[i][q],edge[j][q]));
            if(diff.size()==2)base.add(minusv(diff[0],diff[1]));
            else if(diff.size()==4){
                PairConstraints ps;
                for(int k=1;k<4;++k){
                    array<int,2> rest{};int length=0;
                    for(int h=1;h<4;++h)if(h!=k)rest[length++]=h;
                    ps.matching[k-1]={minusv(diff[0],diff[k]),minusv(diff[rest[0]],diff[rest[1]])};
                }
                alternative.push_back(ps);
            } else throw runtime_error("bad pair");
        }
        for(int i=0;i<N;++i)for(int j=i+1;j<N;++j)for(int k=j+1;k<N;++k){
            for(int a=1;a<=3;++a)for(int b=1;b<=3;++b)for(int c=1;c<=3;++c){
                Source w{}; w[i]=a;w[j]=b;w[k]=c;
                vector<TripleEdge> es;bool admissible=true;
                for(int r=0;r<M;++r){
                    vector<int> sites;
                    for(int q : {i,j,k})if(anti(w[q],rows[r][q])) sites.push_back(q);
                    if(sites.size()%2){admissible=false;break;}
                    if(sites.size()==2){
                        int u=sites[0],v=sites[1];
                        es.push_back({u,v,minusv(edge[r][v],edge[r][u])});
                    }
                }
                if(!admissible)continue;
                array<Vec,N> potentials{}; array<bool,N> known{};known[i]=true;
                for(int pass=0;pass<3;++pass)for(const auto&e:es){
                    if(known[e.u] && !known[e.v]){potentials[e.v]=sumv(potentials[e.u],e.diff);known[e.v]=true;}
                    if(known[e.v] && !known[e.u]){potentials[e.u]=minusv(potentials[e.v],e.diff);known[e.u]=true;}
                }
                if(!known[j]||!known[k])throw runtime_error("disconnected triple");
                vector<Vec> cycle;
                for(const auto&e:es){
                    Vec constraint=minusv(minusv(potentials[e.v],potentials[e.u]),e.diff);
                    if(!zero(constraint))cycle.push_back(constraint);
                }
                triples.push_back(cycle);
            }
        }
        if(triples.size()!=56)throw runtime_error("missing triples");
        stable_sort(triples.begin(),triples.end(),[](const auto&a,const auto&b){return a.size()<b.size();});
    }
    bool forces_triple(const Space&s){
        for(const auto&t:triples) {
            bool forced=true;
            for(const Vec&cycle:t)if(!zero(s.reduced(cycle))){forced=false;break;}
            if(forced)return true;
        }
        return false;
    }
    void visit(int depth,const Space&s){
        if(forces_triple(s))return;
        if(depth<int(alternative.size())){
            for(const auto &matching:alternative[depth].matching) {
                Space child=s;for(const Vec&e:matching)child.add(e);
                visit(depth+1,child);
            }
            return;
        }
        ++branches;
        auto basis=s.kernel();
        int dim=int(basis.size());
        ++dim_histogram[dim];
        if(dim>enumerate_limit){++unresolved;return;}
        uint64_t count=1;for(int h=0;h<dim;++h)count*=prime;
        bool found=false;
        for(uint64_t t=1;t<count;++t){
            uint64_t z=t;Vec v{};bool first=true;bool canonical=true;
            for(const Vec&u:basis){
                int c=z%prime;z/=prime;
                if(c && first){first=false;if(c!=1){canonical=false;break;}}
                if(c)for(int j=0;j<B;++j)v[j]=mod(v[j]+c*u[j]);
            }
            if(!canonical)continue;
            bool has_triple=false;
            for(const auto&triple:triples){
                bool fixed=true;
                for(const Vec&cycle:triple)if(dot(cycle,v)){fixed=false;break;}
                if(fixed){has_triple=true;break;}
            }
            if(!has_triple){
                for(int h:v)if(h){int f=inverse_mod[h];for(int &x:v)x=mod(x*f);break;}
                good.insert(v);found=true;
            }
        }
        viable+=found;
    }
};

int main(int argc,char**argv){
    if(argc!=5){cerr<<"Usage: odd_cover PRIME LIMIT PRESENTATIONS RESULT\n";return 2;}
    prime=stoi(argv[1]);enumerate_limit=stoi(argv[2]);
    inverse_mod.assign(prime,0);
    for(int a=1;a<prime;++a){for(int b=1;b<prime;++b)if(mod(a*b)==1)inverse_mod[a]=b;if(!inverse_mod[a])throw runtime_error("prime required");}
    ifstream inputs(argv[3]);ofstream out(argv[4]);if(!inputs||!out)return 2;
    int weight=0;int cases=0;uint64_t total=0;
    while(inputs>>weight){
        array<int,M>labels{};for(int &i:labels)if(!(inputs>>i))return 2;
        Case c(labels);Space s;c.assemble(s);c.visit(0,s);
        out<<weight;
        for(int i:labels)out<<" "<<i;
        out<<" "<<c.alternative.size()<<" "<<c.branches<<" "<<c.viable<<" "<<c.unresolved<<" "<<c.good.size()<<"\n";
        for(const auto&v:c.good){out<<"v";for(int i:v)out<<" "<<i;out<<"\n";}
        ++cases;total+=c.good.size();
    }
    cout<<"presentations "<<cases<<", projective voltages without triples "<<total<<"\n";
    return 0;
}
