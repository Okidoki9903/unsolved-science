// Screen prime covers with projected four- and five-site logical words.
// Any row matched by these tests supplies a physical normalizer whose base
// projection is outside the stabilizer. The residuals get a physical check.
#define main prime_search_main
#include "odd_cover.cpp"
#undef main
#include <sstream>
#include <utility>

using SmallForm=vector<pair<int,int>>;
using Certificate=vector<SmallForm>;
struct EqualPair {int check,u,v;};
struct SourceTest {
    const Case& base;
    vector<Certificate> constraints;
    int target;
    SourceTest(const Case& b,int t):base(b),target(t){
        for(int w=1;w<(1<<(2*N));++w) {
            int nonzero=0;Source symbols{};
            for(int j=0;j<N;++j){symbols[j]=(w>>(2*j))&3;nonzero+=(symbols[j]!=0);}
            if(nonzero!=target)continue;
            vector<vector<int>> matches(M);
            bool admissible=true;
            for(int r=0;r<M;++r) {
                for(int j=0;j<N;++j)if(anti(symbols[j],base.rows[r][j]))matches[r].push_back(j);
                if(matches[r].size()%2){admissible=false;break;}
            }
            if(!admissible)continue;
            int start=0;while(!symbols[start])++start;
            vector<EqualPair> edges;
            generate(0,start,matches,edges);
        }
        stable_sort(constraints.begin(),constraints.end(),[](const auto&a,const auto&b){return a.size()<b.size();});
    }
    void generate(int r,int start,const vector<vector<int>>&matches,vector<EqualPair>&edges) {
        if(r==M){
            array<Vec,N> pot{}; array<bool,N> seen{};seen[start]=true;
            for(int pass=0;pass<target;++pass)for(const auto&e:edges){
                if(seen[e.u]==seen[e.v])continue;
                Vec diff=minusv(base.edge[e.check][e.v],base.edge[e.check][e.u]);
                if(seen[e.u]){pot[e.v]=sumv(pot[e.u],diff);seen[e.v]=true;}
                else {pot[e.u]=minusv(pot[e.v],diff);seen[e.u]=true;}
            }
            if(count(seen.begin(),seen.end(),true)!=target)throw runtime_error("disconnected source support");
            Certificate sets;
            for(const auto&e:edges){
                Vec delta=minusv(base.edge[e.check][e.v],base.edge[e.check][e.u]);
                Vec c=minusv(minusv(pot[e.v],pot[e.u]),delta);
                SmallForm label;
                for(int j=0;j<B;++j)if(c[j])label.push_back({j,c[j]<=prime/2? c[j]:c[j]-prime});
                if(!label.empty())sets.push_back(label);
            }
            constraints.push_back(sets);return;
        }
        auto const& e=matches[r];
        if(e.empty()){generate(r+1,start,matches,edges);return;}
        if(e.size()==2) {
            edges.push_back({r,e[0],e[1]});generate(r+1,start,matches,edges);edges.pop_back();return;
        }
        for(int k=1;k<4;++k){
            array<int,2> rest{};int length=0;
            for(int h=1;h<4;++h)if(h!=k)rest[length++]=e[h];
            edges.push_back({r,e[0],e[k]});edges.push_back({r,rest[0],rest[1]});
            generate(r+1,start,matches,edges);edges.resize(edges.size()-2);
        }
    }
    bool present(const Vec&v)const {
        for(const auto&candidate:constraints){
            bool fixed=true;
            for(const SmallForm&c:candidate){
                int dot=0;for(auto [index,value]:c)dot+=value*v[index];
                if(mod(dot)){fixed=false;break;}
            }
            if(fixed)return true;
        }
        return false;
    }
};

int main(int argc,char**argv){
    if(argc!=5){cerr<<"Usage: screen PRIME INPUT REMAINDER SUMMARIES\n";return 2;}
    prime=stoi(argv[1]);ifstream in(argv[2]);ofstream out(argv[3]), summaries(argv[4]);
    if(!in||!out||!summaries)return 2;
    string line;int total=0,within4=0,within5=0,large=0;
    while(getline(in,line)){
        istringstream is(line);int mult;array<int,M>labels;int alt,leaves,viable,unresolved,number;
        is>>mult;for(int&i:labels)is>>i;is>>alt>>leaves>>viable>>unresolved>>number;
        if(!is||unresolved)throw runtime_error("unexpected input");
        if(!number)continue;
        Case base(labels);SourceTest f4(base,4);
        vector<Vec> no4;
        for(int j=0;j<number;++j){
            if(!getline(in,line))throw runtime_error("missing vector");
            istringstream ve(line);char c;ve>>c;Vec v;for(int&h:v)ve>>h;
            if(!ve||c!='v')throw runtime_error("bad vector");
            ++total;
            if(f4.present(v))++within4;
            else no4.push_back(v);
        }
        if(no4.empty())continue;
        SourceTest f5(base,5);
        int no5=0;
        for(const Vec&v:no4){
            bool has5=f5.present(v);if(has5)++within5;else {++large;++no5;}
            out<<mult;for(int c:labels)out<<" "<<c;out<<" "<<(has5?5:0);
            for(int k:v)out<<" "<<k;out<<"\n";
        }
        summaries<<mult;for(int i:labels)summaries<<" "<<i;
        summaries<<" "<<number<<" "<<no4.size()<<" "<<no5<<"\n";
    }
    cout<<"total "<<total<<" projected weight four "<<within4<<" weight five "<<within5<<" remaining "<<large<<"\n";
    return 0;
}
