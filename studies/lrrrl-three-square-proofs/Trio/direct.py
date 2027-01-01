from functools import cache


def histories(n, e):
    @cache
    def go(t, d):
        if t == n:
            return {0} if d == e else set()
        for j in range(4):
            k = t[j]
            left = sum("LRRRL"[a % 5] == "L" for a in range(k, n[j]))
            x, y = e[j - 1] - d[j - 1], e[j] - d[j]
            if not abs(x - y) <= left <= min(x + y, 2 * (n[j] - k) - x - y):
                return set()
        out = set()
        for j in range(4):
            a, b = list(t), list(d)
            z = 0
            inside = False
            while a[j] < n[j]:
                k = a[j]
                a[j] += 1
                if inside and k < 6:
                    z += 1 << (5 * j + [0, 1, 1, 1, 3, 4][k])
                inside ^= "LRRRL"[k % 5] == "L"
                if not inside:
                    out.update(z + u for u in go(tuple(a), tuple(b)))
                    break
                b[j] += 1
                if b[j] > e[j]:
                    break
                j = (j + 1) % 4
        return out

    W = go((0,) * 4, (0,) * 4)
    return sorted({tuple((w >> (5 * i)) & 31 for i in range(4)) for w in W})
