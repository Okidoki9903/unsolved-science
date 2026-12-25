// Rank integer strings by normalized edit distance. Input contains no pair labels.
#include <algorithm>
#include <iostream>
#include <numeric>
#include <vector>
using Word = std::vector<int>;

std::vector<Word> read_words(int count) {
    std::vector<Word> words(count);
    for (auto &word : words) {
        int length;
        std::cin >> length;
        word.resize(length);
        for (auto &symbol : word) std::cin >> symbol;
    }
    return words;
}

int main() {
    std::ios::sync_with_stdio(false);
    int a,b,queries,targets;
    if (!(std::cin >> a >> b >> queries >> targets)) return 1;
    std::vector<std::vector<double>> cost(a,std::vector<double>(b));
    for (auto &row:cost) for(auto &v:row) std::cin >> v;
    const auto query=read_words(queries), target=read_words(targets);
    if (!std::cin || targets<5) return 1;
    std::size_t longest=0;
    for(const auto &w:target) longest=std::max(longest,w.size());
    std::vector<double> dp(longest+1);
    std::vector<std::pair<double,int>> scores(targets);
    for(const auto &s:query) {
        for(int j=0;j<targets;j++) {
            const auto &t=target[j];
            std::iota(dp.begin(),dp.begin()+t.size()+1,0.0);
            for(int x:s) {
                double diagonal=dp[0]++;
                for(std::size_t i=1;i<=t.size();i++) {
                    const double old=dp[i];
                    dp[i]=std::min({dp[i-1]+1,old+1,diagonal+cost[x][t[i-1]]});
                    diagonal=old;
                }
            }
            scores[j]={dp[t.size()]/std::max(s.size(),t.size()),j};
        }
        std::partial_sort(scores.begin(),scores.begin()+5,scores.end());
        for(int k=0;k<5;k++) std::cout << scores[k].second << (k==4?'\n':' ');
    }
}
