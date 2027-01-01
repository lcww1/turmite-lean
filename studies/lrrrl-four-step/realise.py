from profiles import *
from functools import cache


def recover(f, z):
    g = normalize(f)
    k = next(k for k in range(4) if rotate(g, k) == f)
    result = []
    for i, n in enumerate(f[0]):
        x = (z >> (16 * ((i + k) % 4))) & 65535
        w = []
        for u in range(n // 5):
            m = (x >> (2 * (n // 5) + 1 + 2 * u)) & 3
            w += (
                [(x >> (2 * u)) & 1]
                + [1] * m
                + [0] * (3 - m)
                + [(x >> (2 * u + 1)) & 1]
            )
        w += [(x >> (2 * (n // 5))) & 1]
        result.append(w)
    return result


def realise(f, w):
    n, e = f

    @cache
    def go(t):
        if t == n:
            return ""
        for i in range(4):
            u = list(t)
            j = i
            inside = False
            while u[j] < n[j] and w[j][u[j]] == inside:
                inside ^= "LRRRL"[u[j] % 5] == "L"
                u[j] += 1
                if not inside:
                    y = go(tuple(u))
                    if y != None:
                        return str(i) + y
                    break
                j = (j + 1) % 4
        return None

    ans = go((0,) * 4)
    assert ans != None, (f, w)
    return ans
