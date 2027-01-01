struct Ord {
  int n;
  int in[17], out[17], list[17];
};
Ord ord(int n, U w, int k) {
  Ord t{};
  t.n = n;
  int a = 0, b = 0;
  for (int i = 0; i < n; ++i) {
    int j = i / 5, r = i % 5;
    int left = r == 0 || r == 4;
    int cnt = w >> (2 * (n / 5) + 1 + 2 * j) & 3;
    int bit = left ? int(w >> (2 * j + (r == 4)) & 1) : int(r > 3 - cnt);
    if (bit == (k != 2))
      t.in[++a] = i + 1;
    if ((bit ^ left) == (k != 1)) {
      t.out[i + 1] = ++b;
      t.list[b] = i + 1;
    }
  }
  return t;
}
bool allows(int h, array<Ord, 4> const &v) {
  for (int i = 0; i < 4; i++) {
    for (int a = 1; a <= v[i].n && v[i].list[a]; a++) {
      int rank = a, arrival = 0;
      for (int k = 1; k <= 4; k++) {
        auto &s = v[(i + k) % 4];
        arrival = s.in[rank];
        assert(arrival != 0);
        if (k == 4) {
          if (h ? arrival >= v[i].list[a] : arrival <= v[i].list[a])
            return false;
        } else {
          rank = s.out[arrival];
          if (!rank)
            break;
        }
      }
    }
  }
  return true;
}
bool test(const Link &l, W x, W y, int h) {
  array<Ord, 4> v;
  for (int i = 0; i < 4; i++) {
    int s = i / 2, c = h + i % 2;
    int j = (l.rot[s] + c) % 4;
    U w = ((s ? y : x) >> (16 * j)) & 65535;
    v[i] = ord(F[l.f[s]].n[j], w, h * 2 + i % 2);
  }
  return allows(h, v);
}
