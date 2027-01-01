// Compare every possible raw word against the selected sorted representative.
// For every incoming ordinal, the outgoing ordinal (zero on exit) must agree.
// Every failure forced on the representative must persist for that same
// pair of outgoing and returning ordinals on the raw word.
void audit() {
  size_t tests = 0;
  for (int n : {6, 11, 16}) {
    int L = 2 * (n / 5) + 1;
    for (U raw = 0; raw < (1u << n); raw++) {
      U z = 0;
      int p = 0;
      for (int i = 0; i < n; i++) {
        int bit = (raw >> i) & 1;
        if (string("LRRRL")[i % 5] == 'L')
          z |= U(bit) << p++;
        else
          z += U(bit) << (L + 2 * (i / 5));
      }
      assert(p == L);
      for (int k = 0; k < 4; k++) {
        tests++;
        Ord t = ord(n, z, k);
        vector<int> in{0}, out{0};
        for (int i = 1; i <= n; i++) {
          bool b = (raw >> (i - 1)) & 1;
          bool d = (i % 5 < 2) ? !b : b;
          bool accepts = k == 2 ? !b : b;
          bool leaves = k == 1 ? !d : d;
          if (accepts)
            in.push_back(i);
          if (leaves)
            out.push_back(i);
        }
        for (int i = 1; i <= n; i++) {
          assert(bool(t.in[i]) == (i < in.size()));
          assert(bool(t.list[i]) == (i < out.size()));
        }
        for (int i = 1; i < in.size(); i++) {
          int through = 0;
          for (int j = 1; j < out.size(); j++) {
            if (in[i] == out[j])
              through = j;
            if (k < 2) {
              if (t.in[i] <= t.list[j])
                assert(in[i] <= out[j]);
            } else {
              if (t.in[i] >= t.list[j])
                assert(in[i] >= out[j]);
            }
          }
          assert(t.out[t.in[i]] == through);
        }
      }
    }
  }
  cerr << "Verified all " << tests << " site and role combinations" << endl;
}
