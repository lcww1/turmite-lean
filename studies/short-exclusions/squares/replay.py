"""Independent Python replay. Counts are absolute departures before the next move."""


if not __debug__:
    raise RuntimeError("keep assertions enabled")
VECTORS = [(0, 1), (1, 0), (0, -1), (-1, 0)]
WORD = "LRLLLLLLLLLLLLRL"


def replay(word=WORD, height=128, capture=None):
    x = y = d = l = r = b = u = t = origin = last = high = recent = 0
    visits = {}
    events = []
    while u < height:
        if t > 2000000000:
            raise RuntimeError("clock limit")
        v = visits.get((x, y), 0)
        d = (d + (1 if word[v % len(word)] == "R" else -1)) % 4
        visits[x, y] = v + 1
        if v > recent:
            recent = v
        if v > high:
            high = v
        x += VECTORS[d][0]
        y += VECTORS[d][1]
        t += 1
        if x == 0 and y == 0:
            origin += 1
            last = t
        if x < l or x > r or y < b or y > u:
            l = min(l, x)
            r = max(r, x)
            b = min(b, y)
            u = max(u, y)
            assert (x, y) not in visits
            events.append(
                (t, len(visits) + 1, x, y, d, l, r, b, u, origin, last, v, recent, high)
            )
            if capture is not None and d == 0 and y in capture:
                capture[y] = visits.copy()
            recent = 0
    return visits, events
