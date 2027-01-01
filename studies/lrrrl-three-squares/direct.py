from functools import cache
# Corners are numbered clockwise. Edge i leaves corner i.
profiles = [
    ((11, 11, 11, 11), (6, 7, 6, 7)),
    ((11, 11, 6, 11), (5, 4, 5, 4)),
    ((11, 6, 11, 6), (5, 4, 5, 4)),
]

weights = [
    [0, 1, 1, 1, 2, 0, 0, 0, 0, 1, 0],
    [0, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0],
    [2, 1, 1, 1, 4, 0, 0, 0, 0, 2, 2],
]
zero = [0] * 11

W = [
    [zero, weights[0], weights[2], weights[1]],
    [zero, weights[1], zero, weights[0]],
    [weights[2], zero, zero, zero],
]


def solve(f, w):
    n, e = f

    @cache
    def opt(t, d):
        if t == n:
            return (0, "") if not any(d) else (-1, "")
        for i in range(4):
            a, b = d[i - 1], d[i]
            L = sum("LRRRL"[k % 5] == "L" for k in range(t[i], n[i]))
            if abs(a - b) > L or L > min(a + b, 2 * (n[i] - t[i]) - a - b):
                return -1, ""
        best = (-1, "")
        for j in range(4):
            v = list(t)
            u = list(d)
            inside = False
            i = j
            s = 0
            while v[i] < n[i]:
                if inside:
                    s += w[i][v[i]]
                v[i] += 1
                if "LRRRL"[(v[i] - 1) % 5] == "L":
                    inside = not inside
                if not inside:
                    z, h = opt(tuple(v), tuple(u))
                    if z >= 0:
                        best = max(best, (z + s, str(j) + h))
                    break
                if not u[i]:
                    break
                u[i] -= 1
                i = (i + 1) % 4
        return best

    ans = opt((0,) * 4, e)
    print(f, ans, opt.cache_info())
    opt.cache_clear()
    return ans


def replay(f, w, entries):
    n, e = f
    t = [0] * 4
    used = [0] * 4
    value = 0
    for i in map(int, entries):
        inside = False
        while True:
            assert 0 <= i < 4 and t[i] < n[i]
            if inside:
                value += w[i][t[i]]
            inside ^= t[i] % 5 in (0, 4)
            t[i] += 1
            if not inside:
                break
            used[i] += 1
            i = (i + 1) % 4
    assert (tuple(t), tuple(used)) == (n, e)
    return value


if __name__ == "__main__":
    assert W[0][1] == W[1][3] and W[0][3] == W[1][1] and W[0][2] == W[2][0]
    total = 0
    for f, w, cap in zip(profiles, W, [12, 7, 4], strict=True):
        k, entries = solve(f, w)
        assert k == cap == replay(f, w, entries)
        total += k
    demand = sum(map(sum, weights))
    assert total == 23 < demand == 24
    print("capacity", total, "demand", demand)
