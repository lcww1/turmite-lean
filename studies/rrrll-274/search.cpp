// Optional certificate discovery, building on Josh Miller's local row method.
// stdin contains the original 33,628 numeric rows. stdout emits the extension.
// The proof checks these rows independently of this heuristic.
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
constexpr int P = 31, Q = 13, L = 3, lim = 380000;
int cap;
// n=1 unmarked, A=2 marked, O=3 owes R, I=6 inside, X=7 outside.
// The room and site slots have independent indices.
struct Fact {
  int v, i, j;
  int ix() const { return ((v >= 6) * 8192 + (i + 40) * 90 + j + 40); }
  int dist() const { return i * i + j * j + (v >= 6 ? 1 : 0); }
};
using State = vector<Fact>;
using Map = array<char, 17000>;
bool serves(int w, int v) {
  return v == w || (w >= 3 && w <= 5 && (v == 1 || (v >= 3 && v <= w)));
}
Map indexof(const State &s) {
  Map m = {};
  for (auto f : s)
    m[f.ix()] = f.v;
  return m;
}
struct Row {
  State facts;
  int c;
};
vector<Row> rows;
int loc(Fact f) { return 8 * f.ix() + f.v; }
struct Node {
  int id = -1, c = 100000;
  vector<pair<Fact, int>> edges;
};
vector<Node> trie(1);
void record(int id) {
  int v = 0;
  for (auto f : rows[id].facts) {
    trie[v].c = min(trie[v].c, rows[id].c);
    int next = 0;
    for (auto [g, h] : trie[v].edges)
      if (loc(g) == loc(f)) {
        next = h;
        break;
      }
    if (!next) {
      next = trie.size();
      trie[v].edges.emplace_back(f, next);
      trie.emplace_back();
    }
    v = next;
  }
  trie[v].c = min(trie[v].c, rows[id].c);
  if (trie[v].id < 0 || rows[trie[v].id].c > rows[id].c)
    trie[v].id = id;
}
int search(int v, const Map &m, int c) {
  auto &t = trie[v];
  if (t.c > c)
    return -1;
  if (t.id != -1 && rows[t.id].c <= c)
    return t.id;
  for (auto &[f, h] : t.edges)
    if (serves(m[f.ix()], f.v)) {
      int w = search(h, m, c);
      if (w >= 0)
        return w;
    }
  return -1;
}
// Look up an earlier row whose facts follow from the current observations.
int lookup(const State &s, int c) {
  if (c >= cap)
    return 0;
  static Map m = {};
  for (auto f : s)
    m[f.ix()] = f.v;
  int id = search(0, m, c);
  for (auto f : s)
    m[f.ix()] = 0;
  return id;
}
using Marks = array<int, 4>;
bool close(Marks &m) {
  int p = 0, n = 0, h = 0;
  for (int i = 0; i < 4; i++) {
    p ^= m[i] == 2;
    if (!m[i])
      n++, h = i;
  }
  if (n == 1)
    m[h] = p ? 1 : 2;
  return n || p;
}
int x[] = {0, 1, 1, 0}, y[] = {0, 0, 1, 1};
State forwardState(State s, Marks m, int k) {
  State out;
  auto add = [&](Fact f) {
    int i = f.i, j = f.j, h = f.v >= 6 ? 0 : 1;
    for (int b = 0; b < k; b++) {
      int t = i;
      i = j;
      j = h - t;
    }
    j += 1 - h;
    if (abs(i) < 29 && abs(j) < 29)
      out.push_back({f.v, -j, i + 1});
  };
  for (auto f : s)
    if (f.v >= 6 || f.i < 0 || f.j < 0 || f.i > 1 || f.j > 1)
      add(f);
  for (int l = 0; l < 4; l++)
    if (m[l])
      add({m[l], x[l], y[l]});
  add({6, 0, 0});
  return out;
}
int depth = 0;
string trace;
int prove(State s, int c);
// Explore each possible endpoint of this stay. Deduct only internal R reads.
bool verify(const State &s, int c, bool explore, vector<int> *cert = nullptr) {
  auto a = indexof(s);
  Marks m;
  for (int k = 0; k < 4; k++)
    m[k] = a[Fact{1, x[k], y[k]}.ix()];
  int spent = 0;
  for (int k = 0; k < 4; k++) {
    if (!close(m))
      return true;
    int room = a[Fact{6, x[k] * 2 - 1, y[k] * 2 - 1}.ix()];
    int d = c + P - Q * (spent + 1);
    if (room != 7)
      spent++;
    for (int b = 1; b <= 2; b++)
      if (!m[k] || m[k] == b) {
        Marks z = m;
        z[k] = b;
        if (!close(z))
          continue;
        if (room != 6 && d < 0) {
          if (explore) {
            cerr << "bad exit " << trace << k + 1 << (b == 1 ? 'A' : 'E')
                 << " residual " << d << endl;
            exit(2);
          }
          return false;
        }
        if (room != 7) {
          z[k] = b == 1 ? 2 : L;
          auto t = forwardState(s, z, k);
          int h = lookup(t, d);
          if (h < 0 && explore) {
            trace += char('1' + k);
            trace += b == 1 ? 'A' : 'E';
            h = prove(t, d);
            trace.resize(trace.size() - 2);
          }
          if (h < 0)
            return false;
          if (cert)
            cert->push_back(h);
        }
      }
    if (m[k] == 2)
      return true;
    m[k] = m[k] >= 4 ? m[k] - 1 : 1;
  }
  return !close(m);
}
// Recursive strategy search. Remove facts whenever verification still succeeds.
int prove(State s, int c) {
  if (++depth > 300 || rows.size() > lim) {
    cerr << "fail " << trace << " " << rows.size() << endl;
    exit(3);
  }
  if (!verify(s, c, true))
    abort();
  --depth;
  int t = lookup(s, c);
  if (t >= 0)
    return t;
  vector<int> cert;
  if (!verify(s, c, false, &cert))
    abort();
  static Map used = {};
  Marks m;
  auto a = indexof(s);
  for (int k = 0; k < 4; k++)
    m[k] = a[Fact{1, x[k], y[k]}.ix()];
  int i = 0;
  for (int k = 0; k < 4; k++) {
    used[Fact{1, x[k], y[k]}.ix()] = 1;
    used[Fact{6, x[k] * 2 - 1, y[k] * 2 - 1}.ix()] = 1;
  }
  for (int k = 0; k < 4; k++) {
    if (!close(m))
      break;
    int room = a[Fact{6, x[k] * 2 - 1, y[k] * 2 - 1}.ix()];
    for (int b = 1; b <= 2; b++)
      if (!m[k] || m[k] == b) {
        auto z = m;
        z[k] = b;
        if (!close(z) || room == 7)
          continue;
        for (auto f : rows[cert[i++]].facts) {
          int h = f.v >= 6 ? 0 : 1;
          int p = f.j - 1, q = -f.i - 1 + h;
          for (int v = 0; v < k; v++) {
            int t = p;
            p = h - q;
            q = t;
          }
          used[Fact{f.v, p, q}.ix()] = 1;
        }
      }
    if (m[k] == 2)
      break;
    m[k] = m[k] >= 4 ? m[k] - 1 : 1;
  }
  s.erase(remove_if(s.begin(), s.end(), [](Fact f) { return !used[f.ix()]; }),
          s.end());
  used.fill(0);
  if (!verify(s, c, false))
    abort();
  sort(s.begin(), s.end(), [](Fact a, Fact b) {
    return a.dist() != b.dist() ? a.dist() < b.dist() : loc(a) < loc(b);
  });
  for (int i = s.size() - 1; i >= 0; i--) {
    auto f = s[i];
    s.erase(s.begin() + i);
    if (!verify(s, c, false)) {
      s.insert(s.begin() + i, f);
      if (f.v >= 3 && f.v <= 5)
        for (int h : {1, 3, 4})
          if (h < f.v) {
            s[i].v = h;
            if (verify(s, c, false))
              break;
            s[i].v = f.v;
          }
    }
  }
  while (c > -22 && verify(s, c - 1, false))
    --c;
  if (rows.size() % 10000 == 0)
    cerr << "rows " << rows.size() << " " << trace.size() / 2 << " " << c << " "
         << s.size() << endl;
  rows.push_back({s, c});
  record(rows.size() - 1);
  return rows.size() - 1;
}

bool cmp(const Row &a, const Row &b) {
  return a.facts.size() != b.facts.size() ? a.facts.size() < b.facts.size()
                                          : a.c < b.c;
}
int code(Fact f) {
  return (f.v >= 6 ? f.v - 2 : f.v) + 8 * (f.j + 32) + 512 * (f.i + 32);
}

int main() {
  string line;
  while (getline(cin, line)) {
    istringstream in(line);
    int c, w;
    if (!(in >> c))
      return 1;
    State state;
    while (in >> w) {
      int v = w % 8, i = w / 512 - 32, j = w / 8 % 64 - 32;
      if (v < 1 || v > 5 || abs(i) > 29 || abs(j) > 29)
        return 1;
      state.push_back({v >= 4 ? v + 2 : v, i, j});
    }
    rows.push_back({state, c - 78});
  }
  constexpr int n = 33628, width = 7, k = 19;
  if (rows.size() != n)
    return 1;
  cap = rows[0].c;
  for (int i = n - 1; i > 0; i--)
    record(i);
  // Tighten the raw entry budget one unit at a time.
  for (int budget = 44; budget >= k; --budget) {
    for (int x : {2, 3})
      for (int side : {0, 1}) {
        State facts = {{x, 0, 1}};
        for (int i = -width; i <= width; i++)
          for (int j = -width; j <= width; j++)
            if ((i + j) % 2 == 0 &&
                ((side == 0 ? i : -j) == -1 || (side == 0 ? i : -j) == -2))
              facts.push_back({7, i, j});
        if (lookup(facts, budget) < 0)
          prove(facts, budget);
      }
    cerr << "budget " << budget << ", pool " << rows.size() << endl;
  }
  // Select cheap links first. Equal-cost ordering is standard-library
  // dependent. Traverse the four opening rows, retaining only reachable new
  // rows.
  sort(rows.begin() + n, rows.end(), cmp);
  trie.clear();
  trie.emplace_back();
  for (int i = 1; i < rows.size(); i++)
    record(i);
  vector<int> id(rows.size(), -1), q;
  for (int i = 0; i < n; i++)
    id[i] = i;
  auto take = [&](int j) {
    if (id[j] == -1) {
      id[j] = 1000000 + q.size();
      q.push_back(j);
    }
    return id[j];
  };
  for (int x : {2, 3})
    for (int side : {0, 1}) {
      State s = {{x, 0, 1}};
      for (int i = -width; i <= width; i++)
        for (int j = -width; j <= width; j++)
          if ((i + j) % 2 == 0 && (i || j) && (side == 0 ? i : -j) >= -2)
            s.push_back({(side == 0 ? i : -j) >= 0 ? 6 : 7, i, j});
      int j = lookup(s, k);
      if (j < 0)
        abort();
      cerr << take(j) << " cost " << rows[j].c;
      for (auto f : rows[j].facts)
        cerr << " " << "?nAOTUIX"[f.v] << f.i << "," << f.j;
      cerr << endl;
    }
  int low = 100, facts = 0;
  for (int i = 0; i < q.size(); i++) {
    auto &r = rows[q[i]];
    low = min(low, r.c);
    facts += r.facts.size();
    vector<int> links;
    if (!verify(r.facts, r.c, false, &links))
      abort();
    cout << r.c + 78;
    for (auto f : r.facts)
      cout << " " << code(f);
    cout << " :";
    for (auto k : links)
      cout << " " << take(k);
    cout << "\n";
  }
  cerr << "total " << q.size() << " min " << low << " facts " << facts << endl;
}
