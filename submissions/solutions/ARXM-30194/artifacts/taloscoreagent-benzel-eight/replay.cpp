// Independent checker in difference coordinates u=j-i and v=k-j.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Cell = std::pair<int, int>;
using Tile = std::array<Cell, 3>;

std::set<Cell> region(int a, int b) {
    std::set<Cell> cells;
    for (int u = 1-a; u < b; ++u) {
        for (int v = 1-a; v < b; ++v) {
            const int w = -u-v;
            if ((v-u-1) % 3 == 0 && w >= 1-a && w < b)
                cells.emplace(u, v);
        }
    }
    return cells;
}

Cell order_key(Cell c) {
    // These are 3i−1 and 3j−1, respectively.
    const auto [u,v] = c;
    return {-2*u-v, u-v};
}

Cell reflected(Cell c) {
    // Interchange i and j in the original cell coordinates.
    return {-c.first, c.first+c.second};
}

Tile tile(Cell c, char code) {
    const auto [u,v] = c;
    if (code == 'R') return {c, Cell{u-1,v-1}, Cell{u+1,v-2}};
    const std::map<char,Cell> delta = {{'X',{-1,-1}}, {'Y',{1,-2}}, {'D',{-2,1}}};
    const auto [du,dv] = delta.at(code);
    return {c, Cell{u+du,v+dv}, Cell{u+2*du,v+2*dv}};
}

size_t check(int a, int b, const std::string& codes) {
    auto left = region(a,b);
    auto mirror = region(b,a);
    std::vector<Cell> order(left.begin(), left.end());
    std::sort(order.begin(),order.end(),[](Cell x, Cell y){ return order_key(x)<order_key(y); });
    size_t position=0;
    int stones=0;
    for (char code : codes) {
        while (position<order.size() && !left.count(order[position])) ++position;
        if (position==order.size()) throw std::runtime_error("extra tile");
        stones += code=='R';
        for (Cell c : tile(order[position],code)) {
            if (!left.erase(c) || !mirror.erase(reflected(c)))
                throw std::runtime_error("cell missing or repeated");
        }
    }
    if (!left.empty() || !mirror.empty()) throw std::runtime_error("uncovered cells");
    if (6*stones != 3*(a-b)*(a-b)-a-b) throw std::runtime_error("wrong stone count");
    return order.size();
}

int main(int argc, char** argv) {
    if (argc!=2) return 2;
    std::ifstream in(argv[1]);
    if (!in) return 2;
    std::set<Cell> required={{77,85},{80,88},{83,91},{86,94},{89,97}};
    for (int b=61;b<=64;++b) {
        for (int a=2;a<b;++a) {
            if (2*a>b && (a+b)%3==0 && b-a>=3 && 3*(b-a)*(b-a)>a+b)
                required.emplace(a,b);
        }
    }
    size_t total=0, cases=0;
    int a,b;
    std::string codes;
    while (in >> a >> b >> codes) {
        if (!required.erase({a,b})) throw std::runtime_error("unexpected or duplicate case");
        total+=check(a,b,codes);
        ++cases;
    }
    if (!in.eof() || !required.empty()) throw std::runtime_error("incomplete file");
    std::cout << cases << " tilings and their reflections verified, " << total
              << " cells in the original orientations\n";
}
