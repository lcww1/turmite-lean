// Independent enumeration from ordinary exterior entries. No compression of the
// dynamics.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using Four = array<int, 4>;
using Set = vector<uint64_t>;
struct Square {

  Four n, edges;
  unordered_map<uint64_t, Set> table;
  const Set &visit(Four t, Four e) {
    static const Set none{}, end{0};
    if (t == n)
      return e == edges ? end : none;
    uint64_t key = 0;
    for (int i = 0; i < 4; i++) {
      int a = edges[(i + 3) % 4] - e[(i + 3) % 4], b = edges[i] - e[i], w = 0;
      for (int k = t[i]; k < n[i]; k++)
        w += ("LRRRL"[k % 5] == 'L');
      if (w < abs(a - b) || w > a + b || w > 2 * (n[i] - t[i]) - a - b)
        return none;
      key = (key << 10) + (t[i] << 5) + e[i];
    }
    auto [it, fresh] = table.try_emplace(key);
    Set &out = it->second;
    if (!fresh)
      return out;
    for (int a = 0; a < 4; a++) {
      auto u = t, d = e;
      uint64_t delta = 0;
      bool inside = false;
      int i = a;
      while (u[i] < n[i]) {
        int k = u[i]++;
        bool left = "LRRRL"[k % 5] == 'L';
        if (inside) {
          int R = n[i] / 5, L = 2 * R + 1;
          assert(n[i] % 5 == 1 && n[i] <= 16);
          int j = 2 * (k / 5) + (k % 5 == 4);
          if (left && j < L)
            delta |= 1ull << (16 * i + j);
          if (!left && k / 5 < R)
            delta += 1ull << (16 * i + L + 2 * (k / 5));
        }
        inside ^= left;
        if (!inside) {
          for (auto y : visit(u, d))
            out.push_back(y + delta);
          break;
        }
        if (++d[i] > edges[i])
          break;
        i = (i + 1) % 4;
      }
    }
    sort(out.begin(), out.end());
    out.erase(unique(out.begin(), out.end()), out.end());
    return out;
  }
};
int main() {
  int id;
  while (cin >> id) {
    Square a;

    for (auto &x : a.n) {
      cin >> x;
      assert(0 <= x && x < 32);
    }
    for (auto &x : a.edges) {
      cin >> x;
      assert(0 <= x && x < 32);
    }
    auto &all = a.visit({}, {});
    cerr << id << " " << all.size() << " " << a.table.size() << endl;
    cout << id << " " << all.size();
    for (auto z : all)
      cout << " " << z;
    cout << endl;
  }
}
