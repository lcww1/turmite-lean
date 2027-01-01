#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using V = vector<uint64_t>;
using Four = array<int, 4>;
struct S {
  int a[4] = {}, b[4] = {}, l[4] = {}, r[4] = {};
};
struct Search {
  Four n, e;
  int L[4], A[4], B[4];
  unordered_map<uint64_t, V> dp;
  V empty;
  int mode;
  // a,b: L entered externally, internally. l: total R passes. r: runs within
  // current right triple.
  bool consume(S &t, int i, int op, uint64_t &w) {
    int z = t.a[i] + t.b[i];
    if (z >= L[i])
      return false;
    if (op == 2) {
      if (z % 2 == 0 || t.r[i] == 3 || t.l[i] >= e[i] - A[i])
        return false;
      ++t.l[i];
      ++t.r[i];
    } else {
      if (op == 0) {
        if (++t.a[i] > A[i])
          return false;
      } else {
        if (++t.b[i] > B[i])
          return false;
        w |= 1ull << (i * 16 + z);
      }
      if (mode && (z % 2))
        w |= uint64_t(t.r[i]) << (i * 16 + L[i] + z - 1);
      t.r[i] = 0;
    }
    int h = t.a[i] + t.b[i];
    if (t.l[i] + 3 * ((L[i] - h) / 2) - t.r[i] < e[i] - A[i])
      return false;
    return true;
  }
  const V &get(S t, int k) {
    if (k == 0) {
      static V end{0};
      return end;
    }
    uint64_t key = 0;
    for (int i = 0; i < 4; i++)
      key = (key << 16) + ((t.a[i] * 16 + t.b[i]) * 16 + t.l[i]) * 4 + t.r[i];
    auto [it, inserted] = dp.try_emplace(key);
    V &best = it->second;
    if (!inserted)
      return best;
    for (int start = 0; start < 4; start++) {
      auto u = t;
      uint64_t mask = 0;
      if (!consume(u, start, 0, mask))
        continue;
      for (int m = 1; m <= 4; m++) {
        int i = (start + m) % 4;
        auto v = u;
        auto z = mask;
        if ((m < 4 || (v.a[i] + v.b[i]) % 2 == 0) && consume(v, i, 1, z)) {
          bool ok = true;
          for (int j = 0; j < 4; j++)
            if (e[j] - v.a[j] - v.l[j] > k - 1 ||
                e[(j + 3) % 4] - v.b[j] - v.l[j] > k - 1) {
              ok = false;
              break;
            }
          if (ok)
            for (auto y : get(v, k - 1))
              best.push_back(y | z);
        }
        if (m == 4 || !consume(u, i, 2, mask))
          break;
      }
    }
    sort(best.begin(), best.end());
    best.erase(unique(best.begin(), best.end()), best.end());
    return best;
  }
  void solve(int id) {
    int g = 0;
    for (int i = 0; i < 4; i++) {
      assert(n[i] % 5 == 1);
      L[i] = 2 * (n[i] / 5) + 1;
      A[i] = (L[i] + e[i] - e[(i + 3) % 4]) / 2;
      B[i] = L[i] - A[i];
      g += A[i];
      if (mode)
        assert(L[i] * 2 - 1 <= 16);
    }
    auto &all = get({}, g);
    cerr << id << " states " << dp.size() << " tuples " << all.size() << endl;
    cout << id << " " << all.size();
    for (auto m : all)
      cout << " " << m;
    cout << endl;
  }
};
int main(int argc, char **argv) {
  int id;
  while (cin >> id) {
    Search s;
    s.mode = argc > 1 ? atoi(argv[1]) : 0;
    for (auto &x : s.n)
      cin >> x;
    for (auto &x : s.e)
      cin >> x;
    s.solve(id);
  }
}
