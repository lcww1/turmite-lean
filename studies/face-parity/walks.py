"""Independent walk checks of the two first-hit bounds. No simulation enters Lean."""
from fractions import Fraction as F
from itertools import product
from decay import prices


def walk(word, steps, eta, theta):
    left = [i for i, c in enumerate(word) if c == 'L']
    sep = all(j == i+1 and word[(j+1) % len(word)] == 'R'
              for i, j in zip(left[::2], left[1::2]))
    u = F(22, 9) if sep else F(5, 2)
    b = F(23, 9)
    shift = (2*(u-theta)-b)/(1-theta)
    a, d = eta.numerator, eta.denominator
    # East and north positive. The right face is labelled by its NW corner.
    x = y = heading = high = bound = 0
    cells = {}
    visits = [0]
    for t in range(steps):
        dx, dy = [(0,0), (-1,0), (-1,1), (0,1)][heading]
        r = max(abs(x+dx), abs(y+dy))
        phase = cells.get((x,y), 0)
        heading = (heading + (1 if word[phase] == 'R' else -1)) % 4
        cells[x,y] = (phase+1) % len(word)
        dx, dy = [(0,1), (1,0), (0,-1), (-1,0)][heading]
        x, y = x+dx, y+dy
        dx, dy = [(0,0), (-1,0), (-1,1), (0,1)][heading]
        m = max(abs(x+dx), abs(y+dy))
        if m > high:
            assert m == high+1 and phase == left[0]
            assert theta**m * (t+shift) >= b + shift
            high = m
            visits.append(0)
            if a < d:
                bound = (d*(bound+4)+(3*d-a)*m+a-1)//a
                assert bound <= t+1
        for k in range(r+1):
            visits[k] += 1
        if a < d:
            for k in range(1, high+1):
                assert d*visits[k] <= a*visits[k-1]
    return high


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    words = records = 0
    for n in range(2, 17):
        for suffix in product('RL', repeat=n-1):
            w = 'R'+''.join(suffix)
            fees = prices(w)
            if fees and fees[1] < 1:
                records += walk(w, 4096, *fees)
                words += 1
    assert words == 360
    print(words, 'R-first walks of 4096 moves,', records, 'first hits')
    T = 10**12
    assert 176*45**1097 <= 9*(T+16)*44**1097
    assert 176*45**1098 > 9*(T+16)*44**1098
    assert 45**(1346-117) <= T*44**(1346-117)
    assert 45**(1347-117) > T*44**(1347-117)
    print('RRRLL at one trillion moves. Earlier main cap 1346, new cap 1097.')
