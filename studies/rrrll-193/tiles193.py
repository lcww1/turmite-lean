"""Independent arithmetic checks. The Lean proof imports no Python data."""
from collections import Counter
from pathlib import Path
import re


def edges(b, a, m):
    # Return the new state, read cost, right exit and left input.
    # Modes are numbered as in Vault.lean.
    if m in (0, 1):
        up = (b >= 3) == (m == 0)
        yield ((b+1) % 5, a, 2 if up else 0), 26-62*(b >= 3), 0, int(m == 0)
    if m in (0, 4):
        right = (a < 3) == (m == 0)
        yield (b, (a+1) % 5, 0 if right else 1), 26-62*(a >= 3), int(right), 0
    if m in (2, 3):
        yield (b, a, m+1), 26, 0, 0


def table(xc, yc, prize):
    p = {(0, 0, 0): 0}
    for _ in range(125):
        q = p.copy()
        for (b, a, m), v in p.items():
            for z, w, x, y in edges(b, a, m):
                val = v + w + xc*x + yc*y - prize*(m == 2)
                q[z] = min(q.get(z, val), val)
        if p == q:
            return p
        p = q
    raise ValueError("potential did not stabilize")


def verify():
    source = Path(__file__).with_name('Vault.lean').read_text()
    for zone, terms in [('west', (-12, 12, 0)), ('east', (12, -12, 0)),
                        ('middle', (12, 12, 94))]:
        p = table(*terms)
        rows = re.findall(r'\| \.'+zone+r', [0-3_] => \[([^\]]+)\]', source)
        assert len(rows) == 5
        for m, row in enumerate(rows):
            assert list(map(int, row.split(','))) == [
                p.get((b, a, m), 1000) for b in range(5) for a in range(5)]
        assert min(v for (_, _, m), v in p.items() if m == 0) == 0
        if zone == 'middle':
            assert min(v for (_, _, m), v in p.items() if m == 2) == 90
        print(zone, len(p), 'reachable states, all 125 entries match')


def deadline(d, base):
    assert d >= 2
    n = 6
    for i in range(2, d):
        n += 4*((3*n + 71*i + base + 21)//104) - 3
    return (5*n + 3*d + 7)//2


def witness():
    # Supply a free choice of northward arrival into A after every exit
    # to the south. This relaxation ignores the dynamics of all lower rows.
    seq = [0]*11 + [1]*3 + [0, -1]
    counts = Counter()
    left = 0
    for j, i in enumerate(seq):
        site, heading = 'A', 'N'
        for _ in range(100):
            turn_left = counts[site, i] % 5 >= 3
            counts[site, i] += 1
            left += turn_left
            if site == 'A':
                if (heading == 'N') != turn_left:
                    site, heading, i = 'B', 'E', i+1
                else:
                    site, heading = 'B', 'W'
            elif site == 'B':
                if (heading == 'E') != turn_left:
                    break
                site, heading = 'Z', 'N'
            elif site == 'Z':
                if turn_left:
                    assert j == len(seq)-1 and i == 0
                    v = sum(counts.values())
                    assert (v, left, 26*v-62*left) == (53, 16, 386)
                    print('Free-entry witness', v, 'reads,', left, 'left turns, score 386')
                    return
                site, heading = 'Y', 'E'
            else:
                assert site == 'Y' and not turn_left
                site, heading = 'A', 'S'
        else:
            raise ValueError('simulation limit exceeded')
    raise ValueError('record missing')


if __name__ == '__main__':
    verify()
    for d in (193, 194):
        print('height', d, 'deadline', deadline(d, 336))
    witness()
    print('relaxed score 386 gives', deadline(193, 386))
    print('first sufficient even score for 192 rooms',
          next(b for b in range(206, 500, 2) if deadline(193, b) > 10**12))
