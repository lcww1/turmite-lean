#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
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
int main() {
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
      l.edges.push_back(W(a) << 32 | b);
      return false;
    });
    auto &E = l.edges;
    size_t before = E.size();
    sort(E.begin(), E.end());
    E.erase(unique(E.begin(), E.end()), E.end());
    cerr << i + 1 << " " << before << " " << E.size() << endl;
  }
  for (int step = 0;; step++) {
    vector<unordered_set<U>> pre(n), post(n);
    size_t count = 0, remaining = 0, live = 0;
    for (int i = 0; i < n; i++)
      for (int j : T[i].next) {
        for (auto w : T[i].edges)
          pre[j].insert(U(w));
        for (auto w : T[j].edges)
          post[i].insert(U(w >> 32));
      }
    for (int i = 0; i < n; i++) {
      auto &E = T[i].edges;
      count += E.size();
      E.erase(remove_if(E.begin(), E.end(),
                        [&](W e) {
                          return !(pre[i].count(e >> 32) &&
                                   post[i].count(U(e)));
                        }),
              E.end());
      remaining += E.size();
      live += !E.empty();
    }
    cerr << "step " << step << " rows " << live << " before " << count
         << " after " << remaining << endl;
    if (count == remaining)
      break;
  }
  for (int i = 0; i < n; i++) {
    auto &l = T[i];
    if (l.edges.empty())
      continue;
    size_t k = 0;
    visit(l, [&](U a, U b, W x, W y) {
      if (binary_search(l.edges.begin(), l.edges.end(), W(a) << 32 | b)) {
        cout << i + 1 << " " << x << " " << y << "\n";
        k++;
      }
      return false;
    });
    cerr << "live " << i + 1 << " " << l.edges.size() << " " << k << endl;
  }
}
