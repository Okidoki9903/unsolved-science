// Count labelled ten-tick four-row-type calendars with termwise X/Z cancellation.
// g++ -std=c++20 -O3 count_calendar.cpp -o count_calendar
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Pair=std::array<int,2>;
struct Row {
    Pair v;
    std::array<Pair,2> q;
    int pattern, extra;
};
struct Mask {
    uint64_t a=0,b=0;
    void set(int i){if(i<64)a|=uint64_t(1)<<i;else b|=uint64_t(1)<<(i-64);}
};
Mask operator&(Mask x,Mask y){return {x.a&y.a,x.b&y.b};}
int count(Mask x){return std::popcount(x.a)+std::popcount(x.b);}
int first(Mask x){return x.a?std::countr_zero(x.a):64+std::countr_zero(x.b);}
using Masks=std::array<Mask,3>;
using Compatible=std::array<Masks,2>;
std::array<std::string,4> words={"ADDBDDADBD","ADDBDDADDB","DADBDDADBD","DADBDDADDB"};
std::array<std::array<std::vector<Row>,10>,10> pools;
bool ok(const Row& x,const Row& z,int i,int j){
    for(int s=0;s<2;s++)for(int t=0;t<2;t++){
        int a=x.q[i][s],b=z.q[j][t];
        if(a==b||(a<b)!=(x.v[t]<z.v[s]))return false;
    }
    return true;
}
void make_pool(int l,int h){
    auto& out=pools[l][h];
    for(int w=0;w<4;w++){
        const std::string& word=words[w];
        if(word[l]!='D'||word[h]!='D')continue;
        std::vector<int> free;
        for(int k=0;k<10;k++)if(word[k]=='D'&&k!=l&&k!=h)free.push_back(k);
        do {
            Row row;
            row.v={l,h};row.q[0]={free[0],free[1]};row.q[1]={free[2],free[3]};
            row.pattern=w;row.extra=int(word.front()=='A')+int(word.back()=='B');
            out.push_back(row);
        }while(std::next_permutation(free.begin(),free.end()));
    }
}
void print(const std::array<Row,4>& rows){
    for(auto& r: rows){
        std::cout<<words[r.pattern]<<" V "<<r.v[0]+1<<","<<r.v[1]+1;
        for(auto a:r.q)std::cout<<" Q "<<a[0]+1<<","<<a[1]+1;
        std::cout<<"\n";
    }
}
int main(int argc,char** argv){
    bool labelled=argc==2 && std::string(argv[1])=="--all-labels";
    if(argc>1 && !labelled)return 2;
    std::array<int,8> v={0,1,2,4,5,7,8,9};
    for(auto l:v)for(auto h:v)if(l!=h && (labelled||l<h))make_pool(l,h);
    std::array<uint64_t,9> hist{};
    std::array<Row,4> example;
    int mincost=32, audited=0, nonempty=0;
    do{
        // With ordered V pairs and ordered row types within X and within Z
        // there are 8!/(2^4*2!*2!)=630 V assignments. The action is free.
        if(!labelled && (v[0]>v[1]||v[2]>v[3]||v[4]>v[5]||v[6]>v[7]||v[0]>v[2]||v[4]>v[6]))continue;
        audited++;
        std::array<std::vector<Row>*,4> p;
        bool feasible=true;
        for(int k=0;k<4;k++){p[k]=&pools[v[2*k]][v[2*k+1]];if(p[k]->empty())feasible=false;}
        if(!feasible)continue;
        std::array<std::vector<Compatible>,2> masks;
        for(int i=0;i<2;i++){
            for(auto& z:*p[i+2]){
                Compatible hits{};
                for(int j=0;j<2;j++){
                    auto& xs=*p[j];
                    if(xs.size()>128)return 1;
                    for(size_t k=0;k<xs.size();k++)if(ok(xs[k],z,i,j))hits[j][xs[k].extra].set(int(k));
                }
                masks[i].push_back(hits);
            }
        }
        bool worked=false;
        for(size_t a=0;a<p[2]->size();a++)for(size_t b=0;b<p[3]->size();b++){
            auto& aa=masks[0][a];auto& bb=masks[1][b];
            const Row& za=(*p[2])[a];const Row& zb=(*p[3])[b];
            for(int u=0;u<=2;u++){
                Mask ke0=aa[0][u]&bb[0][u];int n0=count(ke0);
                if(!n0)continue;
                for(int w=0;w<=2;w++){
                    Mask ke1=aa[1][w]&bb[1][w];int n1=count(ke1);
                    if(!n1)continue;
                    int cost=za.extra+zb.extra+u+w;
                    hist[cost]+=uint64_t(n0)*n1;
                    worked=true;
                    if(cost<mincost){
                        mincost=cost;
                        example={(*p[0])[first(ke0)],(*p[1])[first(ke1)],za,zb};
                    }
                }
            }
        }
        if(worked)nonempty++;
    }while(std::next_permutation(v.begin(),v.end()));
    uint64_t total=0;
    int factor=labelled?1:64;
    std::cout<<(labelled?"all labelled":"symmetry-reduced")<<" V assignments "<<audited<<"; yielding a valid schedule "<<nonempty<<"\n";
    for(int i=0;i<9;i++)if(hist[i]){
        total+=hist[i];
        std::cout<<"flag-open idle count "<<32+i<<" counted "<<hist[i]<<" labelled "<<factor*hist[i]<<"\n";
    }
    std::cout<<"total counted "<<total<<" labelled "<<factor*total<<"\n";
    if(total)print(example);
}
