"""All upper-arc completions through 16 upper moves from a free board."""
from collections import Counter
from fractions import Fraction
from itertools import product
D = ((0, 1), (1, 0), (0, -1), (-1, 0))
cap = 16

# Explore the binary tree, branching only on a first read.
def walk(x=0, y=0, h=0, i=0, board=None):
    if board is None:
        board = {}
    if y < 0 or i == cap:
        right = sum(t == 1 for t in board.values())
        yield (2*i if y < 0 else 0, right, len(board)-right, x if y < 0 else None)
        return
    for t in ([board[x, y]] if (x, y) in board else [1, -1]):
        a = (h+t) % 4
        dx, dy = D[a]
        yield from walk(x+dx, y+dy, a, i+1, {**board, (x, y): t})

# A second calculation uses every full tape. Use complex coordinates
# and retrieve the two-use sign from the previous visit.
def play(tape):
    turns = iter(tape)
    z, direction, cache, seen = 0j, 1j, {}, set()
    for i in range(1, cap+1):
        assert (z, direction) not in seen
        seen.add((z, direction))
        if z in cache:
            direction *= cache.pop(z)
        else:
            cache[z] = -1j if next(turns) else 1j
            direction *= cache[z]
        z += direction
        if z.imag < 0:
            assert z.real % 2 == 1
            return 2*i, int(z.real)
    return 0, None

def check():
    prefixes = Counter(walk())
    padded, full = Counter(), Counter()
    for (length, r, l, exit_port), count in prefixes.items():
        for pad in product([0,1], repeat=cap-r-l):
            padded[length, exit_port, r+sum(pad)] += count
    for tape in product([0,1], repeat=cap):
        full[(*play(tape), sum(tape))] += 1
    assert full == padded and sum(full.values()) == 2**cap
    for p in [Fraction(1,2), Fraction(2,3)]:
        print('p =', p)
        mass = Counter()
        for (length, r, l, _), count in prefixes.items():
            mass[length] += count*p**r*(1-p)**l
        assert sum(mass.values()) == 1
        assert mass[4] == p*p+(1-p)**2
        for n in sorted(mass, key=lambda n:n or 1000):
            print(n or '>32', mass[n], '%.8f' % mass[n])
        for k in (4,8,16,32):
            print('cap', k, 'mean', sum(min(n or k,k)*v for n,v in mass.items()))

if __name__ == '__main__':
    check()
