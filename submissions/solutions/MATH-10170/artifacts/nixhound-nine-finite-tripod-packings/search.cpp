/* Positive-axis tripod packing local search by exact one-plane replacement. */
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Point = std::array<int,3>;
using Packing = std::vector<Point>;
constexpr int max_side=64;
struct Search {
    int n;
    std::mt19937 rng;
    explicit Search(int n,unsigned seed): n(n),rng(seed) {}
    int draw(int k) { return rng()%k; }

    void optimize_plane(Packing& p, int axis, int plane) {
        const int a=(axis+1)%3, b=(axis+2)%3;
        int low_y[max_side]{}, low_x[max_side]{}, high_y[max_side], high_x[max_side];
        std::fill_n(high_x,n,n); std::fill_n(high_y,n,n);
        size_t kept=0;
        for(auto q:p) {
            if(q[axis]==plane) continue;
            p[kept++]=q;
            int x=q[a], y=q[b];
            if(q[axis]<plane) {
                low_y[x]=std::max(low_y[x],y+1);
                low_x[y]=std::max(low_x[y],x+1);
            } else {
                high_y[x]=std::min(high_y[x],y);
                high_x[y]=std::min(high_x[y],x);
            }
        }
        p.resize(kept);
        // Longest strictly increasing chain of allowed cells (i,j).
        unsigned char dp[max_side+1][max_side+1]{}, parent[max_side][max_side];
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
            bool legal=low_y[i]<=j && j<high_y[i] && low_x[j]<=i && i<high_x[j];
            int top=dp[i][j+1], left=dp[i+1][j], diagonal=legal ? 1+dp[i][j] : -1;
            int best=std::max({top,left,diagonal});
            unsigned char choices[3]; int k=0;
            if(best==top) choices[k++]=0;
            if(best==left) choices[k++]=1;
            if(best==diagonal) choices[k++]=2;
            dp[i+1][j+1]=best;
            parent[i][j]=choices[k==1?0:draw(k)];
        }
        for(int i=n-1,j=n-1;i>=0 && j>=0;) {
            int path=parent[i][j];
            if(path==0) i--;
            else if(path==1) j--;
            else {
                Point q{}; q[axis]=plane; q[a]=i--; q[b]=j--; p.push_back(q);
            }
        }
    }

    Packing embed(const Packing& input,int old_n, const Point& gaps) {
        Packing p;
        for(auto q:input) {
            bool deleted=false;
            for(int a=0;a<3;a++) {
                if(n>old_n) q[a]+=q[a]>=gaps[a];
                else if(n<old_n) {
                    if(q[a]==gaps[a]) deleted=true;
                    q[a]-=q[a]>gaps[a];
                }
            }
            if(!deleted) p.push_back(q);
        }
        return p;
    }
    void save(Packing p,const char *path) {
        std::sort(p.begin(),p.end());
        std::ofstream out(path);
        if(!out) throw std::runtime_error("cannot write witness");
        for(auto q:p) out<<q[0]<<" "<<q[1]<<" "<<q[2]<<"\n";
    }
    void run(const Packing& input,int old_n,int trials,const char *out) {
        Packing best;
        std::vector<int> planes(3*n); std::iota(planes.begin(),planes.end(),0);
        for(int t=0;t<trials;t++) {
            Point gaps{draw(std::max(old_n,n)),draw(std::max(old_n,n)),draw(std::max(old_n,n))};
            Packing p;
            if(t%3==0 || best.empty()) {
                p=embed(input,old_n,gaps);
                if(n>old_n) for(int a=0;a<3;a++) optimize_plane(p,a,gaps[a]);
            } else {
                p=best;
                // Erase a handful of centers to escape a saturated plane-wise optimum.
                std::shuffle(p.begin(),p.end(),rng);
                int remove=draw(15);
                if(t%9==2) remove=draw(30);
                if(remove<(int)p.size()) p.resize(p.size()-remove);
            }
            for(int sweep=0;sweep<4;sweep++) {
                std::shuffle(planes.begin(),planes.end(),rng);
                for(int ap:planes) optimize_plane(p,ap/n,ap%n);
                if(p.size()>best.size()) {
                    std::cout<<"trial "<<t<<" sweep "<<sweep<<" -> "<<p.size()<<std::endl;
                    best=p; save(best,out);
                }
            }
        }
    }
};

int main(int argc,char** argv) {
    if(argc!=7) {std::cerr<<"old-side new-side source.txt trials seed result.txt\n";return 2;}
    int old=std::atoi(argv[1]), n=std::atoi(argv[2]);
    if(old<=0 || n<=0 || std::max(n,old)>max_side || std::abs(n-old)>1) return 2;
    std::ifstream in(argv[3]);
    Packing p; Point q;
    while(in>>q[0]>>q[1]>>q[2]) {
        for(int x:q) if(x<0 || x>=old) return 2;
        for(auto other:p) {
            int less=0, greater=0;
            for(int axis=0;axis<3;axis++) {
                less += q[axis]<other[axis]; greater += q[axis]>other[axis];
            }
            if(std::max(less,greater)<2) return 2;
        }
        p.push_back(q);
    }
    if(p.empty()) return 2;
    Search(n,std::stoul(argv[5])).run(p,old,std::stoi(argv[4]),argv[6]);
}
