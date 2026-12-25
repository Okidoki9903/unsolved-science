#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <vector>
using Point = std::array<int, 3>;
class Packing {
public:
  explicit Packing(int size, unsigned seed)
      : n(size), total(size * size * size), adjacent(total), selected(total),
        used(total), generator(seed) {
    for (int i = 0; i < total; i++)
      for (int k = 0; k < 3; k++) {
        Point p = point(i);
        int u = (k + 1) % 3, v = (k + 2) % 3;
        for (int a = 0; a < n; a++)
          for (int b = 0; b < n; b++) {
            bool same_u = a == p[u], same_v = b == p[v];
            if (same_u && same_v)
              continue;
            // A collision with two equal coordinates is built twice. Assign it
            // to the smaller equal coordinate index.
            if (same_u && u < k)
              continue;
            if (same_v && v < k)
              continue;
            if (same_u || same_v || (a < p[u]) != (b < p[v])) {
              Point q = p;
              q[u] = a;
              q[v] = b;
              adjacent[i].push_back(id(q));
            }
          }
      }
  }
  int id(const Point &p) const { return (p[0] * n + p[1]) * n + p[2]; }
  Point point(int j) const { return {j / n / n, j / n % n, j % n}; }
  void load(const std::vector<Point> &points) {
    std::fill(selected.begin(), selected.end(), false);
    std::fill(used.begin(), used.end(), 0);
    count = 0;
    for (Point p : points)
      add(id(p));
  }
  int size() const { return count; }
  std::vector<Point> points() const {
    std::vector<Point> answer;
    for (int i = 0; i < total; i++)
      if (selected[i])
        answer.push_back(point(i));
    return answer;
  }
  void fill() {
    int start = generator() % total;
    for (int offset = 0; offset < total; offset++) {
      int j = (start + offset) % total;
      if (!selected[j] && used[j] == 0)
        add(j);
    }
  }
  void step(int cost) {
    int target = -1;
    for (int attempts = 0; attempts < 650; attempts++) {
      int j = generator() % total;
      if (!selected[j] && used[j] == cost) {
        target = j;
        break;
      }
    }
    if (target < 0)
      return;
    for (int j : adjacent[target])
      if (selected[j])
        remove(j);
    add(target);
    fill();
  }

private:
  void add(int i) {
    if (used[i] || selected[i]) {
      std::cerr << "invalid seed\n";
      std::exit(2);
    }
    selected[i] = true;
    count++;
    for (int j : adjacent[i])
      used[j]++;
  }
  void remove(int i) {
    selected[i] = false;
    count--;
    for (int j : adjacent[i])
      used[j]--;
  }
  int n, total, count = 0;
  std::vector<std::vector<int>> adjacent;
  std::vector<char> selected;
  std::vector<int> used;
  std::mt19937 generator;
};
int main(int argc, char **argv) {
  if (argc != 7)
    return 1;
  int n = std::stoi(argv[1]), old = std::stoi(argv[2]);
  unsigned seed = std::stoul(argv[3]);
  int iterations = std::stoi(argv[4]);
  std::ifstream file(argv[5]);
  std::vector<Point> source;
  Point p;
  while (file >> p[0] >> p[1] >> p[2])
    source.push_back(p);
  if (source.empty())
    return 2;
  Packing set(n, seed);
  std::mt19937 generator(seed + 1);
  std::vector<Point> best;
  for (int i = 0; i < iterations; i++) {
    if (i % 2700 == 0) {
      if (old == n)
        set.load(i == 0 || i % 5400 == 0 ? source : best);
      else {
        Point split;
        if (i == 0)
          split = {old, old, old};
        else
          for (int k = 0; k < 3; k++)
            split[k] = generator() % n;
        std::vector<Point> embedded;
        for (Point q : source) {
          for (int k = 0; k < 3; k++)
            q[k] += q[k] >= split[k];
          embedded.push_back(q);
        }
        if (i % 5400 == 0 || best.empty())
          set.load(embedded);
        else
          set.load(best);
      }
      set.fill();
    }
    if (i % 173 == 0 && i > 0 && (int)best.size() > set.size() + 5)
      set.load(best);
    int draw = generator() % 100;
    set.step(draw < 83 ? 1 : draw < 97 ? 2 : 3);
    if (set.size() > (int)best.size()) {
      best = set.points();
      std::cerr << "n=" << n << " seed=" << seed << " i=" << i
                << " value=" << best.size() << std::endl;
      std::ofstream out(argv[6]);
      for (auto [x, y, z] : best)
        out << x << ' ' << y << ' ' << z << '\n';
    }
  }
}
