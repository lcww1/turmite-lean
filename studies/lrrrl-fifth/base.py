from functools import cache


@cache
def groups(p):
    out = []
    for i in range(4):
        t = list(p)
        v = i
        sk = [0] * 4
        E = [0] * 4
        cnt = [0] * 4
        bits = 0
        for j in range(6):
            z = t[v]
            t[v] = (z + 1) % 5
            cnt[v] += 1
            if v == 0:
                bits |= bool(j) << (cnt[v] - 1)
            L = z in (0, 4)
            if bool(j) == L:
                if not L:
                    sk[i] += 1
                out.append((tuple(t), tuple(sk), tuple(E), tuple(cnt), bits, i))
                break
            E[v] += 1
            v = (v + 1) % 4
        else:
            raise ValueError
    return out
