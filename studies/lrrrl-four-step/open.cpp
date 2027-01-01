#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint32_t;
using W = uint64_t;
struct Face {
  int n[4], e[4];
  vector<W> rows;
};
struct Link {
  int f[2], rot[2];
  vector<int> next;
  vector<W> edges;
};
vector<Face> F;
vector<Link> T;
U pack(U a, U b) { return a | (b << 16); }
struct Record {
  U a, b, c, d;
};
Record readrow(int f, int r, W z) {
  U a = z >> (16 * r) & 65535, b = z >> (16 * ((r + 1) % 4)) & 65535,
    c = z >> (16 * ((r + 2) % 4)) & 65535,
    d = z >> (16 * ((r + 3) % 4)) & 65535;
  return {a, b, c, d};
}
U flip(int f, int h, U a) {
  int n = F[f].n[h % 4];
  assert(n % 5 == 1 && n <= 16);
  return a ^ ((1u << (4 * (n / 5) + 1)) - 1);
}
template <class Callback> void visit(Link &l, Callback call) {
  unordered_map<U, vector<W>> M;
  int f = l.f[0], g = l.f[1], p = l.rot[0], q = l.rot[1];
  for (W x : F[f].rows) {
    auto a = readrow(f, p, x);
    M[pack(flip(f, p + 3, a.d), flip(f, p + 1, a.b))].push_back(x);
  }
  for (W y : F[g].rows) {
    auto b = readrow(g, q, y);
    auto it = M.find(pack(b.b, b.d));
    if (it == M.end())
      continue;
    for (W x : it->second) {
      auto a = readrow(f, p, x);
      U in = pack(a.a, b.a),
        out = pack(flip(g, q + 2, b.c), flip(f, p + 2, a.c));
      if (call(in, out, x, y))
        return;
    }
  }
}
#include "order.h"

#include "audit.h"
int main() {
  audit();
  ifstream data("tuples");
  int m, n;
  cin >> m >> n;
  F.resize(m);
  T.resize(n);
  for (int i = 0; i < m; i++) {
    int id;
    cin >> id;
    assert(id == i);
    for (int &x : F[i].n)
      cin >> x;
    for (int &x : F[i].e)
      cin >> x;
    int k;
    data >> id >> k;
    assert(id == i);
    F[i].rows.resize(k);
    for (W &x : F[i].rows)
      data >> x;
    assert(data);
  }
  for (int i = 0; i < n; i++) {
    auto &l = T[i];
    cin >> l.f[0] >> l.rot[0] >> l.f[1] >> l.rot[1];
    int k;
    cin >> k;
    l.next.resize(k);
    for (auto &x : l.next)
      cin >> x;
    assert(cin);
    visit(l, [&](U a, U b, W x, W y) {
      if (!test(l, x, y, 0) || !test(l, x, y, 1))
        return false;
      l.edges.push_back(W(a) << 32 | b);
      return false;
    });
    auto &E = l.edges;
    size_t before = E.size();
    sort(E.begin(), E.end());
    E.erase(unique(E.begin(), E.end()), E.end());
    cerr << i + 1 << " " << before << " " << E.size() << endl;
  }
  using S = unordered_set<U>;
  using P = vector<int>;
  map<P, S> Q;
  for (int i = 0; i < n; i++)
    for (W e : T[i].edges)
      Q[{i}].insert(U(e));
  set<P> bad;
  for (int j = 2; j <= 7; j++) {
    map<P, S> H;
    for (auto &it : Q) {
      int i = it.first.back();
      for (int k : T[i].next) {
        P p = it.first;
        p.push_back(k);
        bool skip = false;
        for (int b = 1; b < j - 1; b++)
          if (bad.count(P(p.begin() + b, p.end())))
            skip = true;
        if (skip)
          continue;
        S out;
        for (W e : T[k].edges)
          if (it.second.count(e >> 32))
            out.insert(U(e));
        if (out.empty()) {
          bad.insert(p);
          for (int a : p)
            cout << a + 1 << " ";
          cout << "\n";
        } else
          H.emplace(p, std::move(out));
      }
    }
    Q.swap(H);
    cerr << "length " << j << " surviving " << Q.size() << " exclusions "
         << bad.size() << endl;
  }
  assert(Q.empty());
}
