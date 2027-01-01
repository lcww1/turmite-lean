from functools import cache

profiles = [
    ((11, 11, 11, 11), (7, 6, 7, 6)),
    ((11, 11, 6, 11), (4, 5, 4, 5)),
    ((6, 6, 6, 6), (2, 1, 2, 1)),
    ((11, 6, 11, 6), (4, 5, 4, 5)),
]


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


def bits(x):
    return x & 1, (x >> 1) & 3, (x >> 3) & 1, x >> 4


def score(x):
    _, r, b, c = bits(x)
    return r + 2 * b - c


def prove():
    A, B, D = [histories(*profiles[i]) for i in (0, 1, 3)]
    assert list(map(len, (A, B, D))) == [44, 375, 20]
    # Each five-bit value is b1 + 2*(b2+b3+b4) + 8*b5 + 16*b6.
    # At a shared corner complementation sends x to 31-x.
    joint = [
        a[2]
        for a in A
        for b in B
        if a[3] + b[1] == 31 and (a[1] >> 4) + (b[3] >> 4) == 1
    ]
    left = sorted(set(bits(x)[1:] for x in joint))
    right = sorted(set(bits(x[0])[1:] for x in D))
    print("AB triples on A2", left, "D triples on D0", right)
    assert max(map(score, joint)) == 2 and max(score(x[0]) for x in D) == 1
    assert all(score(x) + score(31 - x) == 4 for x in range(32))
    print("Three-square obstruction through visit six. Supply 2 + 1, demand 4.")


if __name__ == "__main__":
    prove()
