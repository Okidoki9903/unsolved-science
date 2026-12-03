#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

int n,m;
std::vector<std::vector<int>> r2c,c2r;
std::vector<uint64_t> syndrome;
std::vector<bool> used;
uint64_t counts[7]{};
std::vector<int> selected,witness;
int root;

void flip(int j) {
    for (int i:c2r[j]) syndrome[i/64]^=uint64_t(1)<<(i%64);
}

void dfs(int w) {
    ++counts[w];
    int u=-1;
    // Any unsatisfied row is sound; pick the highest index.
    for (int i=int(syndrome.size())-1;i>=0;--i) {
        if (syndrome[i]) {u=i*64+63-std::countl_zero(syndrome[i]);break;}
    }
    if (u<0) {witness=selected;return;}
    if (w==6) return;
    for(int j:r2c[u]) {
        if(j<=root || used[j]) continue;
        selected.push_back(j); used[j]=true;flip(j);
        dfs(w+1);
        flip(j);used[j]=false;selected.pop_back();
        if(!witness.empty()) return;
    }
}

int main() {
    if (!(std::cin>>n>>m)||n<1||m<1) return 1;
    r2c.resize(m); c2r.resize(n); used.resize(n);
    syndrome.resize((m+63)/64);
    for(int i=0;i<m;++i) {
        int len; if(!(std::cin>>len)||len<0||len>n)return 2;
        for(int v=0;v<len;++v) {
            int j; if(!(std::cin>>j)||j<0||j>=n)return 2;
            r2c[i].push_back(j);c2r[j].push_back(i);
        }
    }
    for(root=0;root<n;++root) {
        selected={root}; used[root]=true; flip(root);
        dfs(1);
        flip(root);used[root]=false;
        if(!witness.empty()) break;
    }
    for(int i=1;i<=6;++i) std::cout<<counts[i]<<(i==6?'\n':' ');
    std::cout<<witness.size();
    for(int i:witness) std::cout<<' '<<i;
    std::cout<<'\n';
}
