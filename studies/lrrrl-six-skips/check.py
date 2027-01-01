"""Square model. A visit forced by a square edge is internal on arrival.
The transition cost counts visits that use no square edge.
"""

from functools import lru_cache

start = ((0, 0, 0, 0), -1)
finish = ((1, 1, 1, 1), -1)


@lru_cache(None)
def moves(word, state):
    t, j = state
    result = []
    for i in range(4) if j == -1 else (j,):
        preserve = word[t[i]] == "P"
        internal = (j != -1) if preserve else (j == -1)
        u = t[:i] + ((t[i] + 1) % len(word),) + t[i + 1 :]
        result.append(
            (i, (u, (i + 1) % 4 if internal else -1), int(preserve and j == -1))
        )
    return result


def run_schedule(word, segments):
    # A singleton segment is a skip. Longer segments must be uninterrupted runs.
    state = start
    visits = [0] * 4
    edges = [0] * 4
    skips = 0
    for segment in segments:
        for k, c in enumerate(segment):
            assert (state[1] < 0) == (k == 0)
            i = int(c)
            _, state, d = next(m for m in moves(word, state) if m[0] == i)
            visits[i] += 1
            edges[i] += state[1] >= 0
            skips += d
        assert state[1] < 0
    assert state == finish
    return visits, edges, skips


def example(K):
    assert K >= 2
    if K == 2:
        return "23 1230 2 2 3 3 23 23".split()
    if K == 3:
        return "01 0 0 0 012 0123 1 2 2 12 12".split()

    def turn(text, i):
        return "".join(str((int(c) + i) % 4) for c in text)

    result = "01 3012 0 0 1 2".split()
    for i in range(K - 4):
        result.append(turn("01230", i))
    return result + [turn(x, K - 4) for x in "1 3 1230 1230 23 23".split()]


def capcheck():
    V = {(start, 0)}
    U = set()
    for n in range(25):
        if n >= 19:
            print(n, len(V))
            assert not any(t == finish for t, c in V)
            if n < 24:
                U.update(V)
            else:
                assert V <= U
        V = {(s, c + d) for t, c in V for _, s, d in moves("SPPPS", t) if c + d < 6}
    assert len(U) == 570
    assert all(
        c + d >= 6 or (s, c + d) in U for t, c in U for _, s, d in moves("SPPPS", t)
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please run without -O")
    capcheck()
    for k in range(2, 101):
        n, e, z = run_schedule("SPPPS", example(k))
        assert (
            sum(n) == 4 + 5 * k
            and z == (4 if k == 2 else 6)
            and sum(e) == 4 * k + 2 - z
        )
        if k % 4 == 0:
            assert n == [5 * (k // 4) + 1] * 4
        if k in (2, 3, 4, 12):
            print("K", k, n, e, z, " ".join(example(k)))
