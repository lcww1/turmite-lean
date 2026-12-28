"""Join archived M2 site counts to the M5 face clocks and literal boards."""
import argparse
from collections import defaultdict
import csv
import io
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / 'data'
VALUE = (0, -2, -4, -1, 2)


def rows(path):
    with path.open(newline='') as f:
        yield from csv.DictReader(f)


def check(cond, *where):
    if not cond:
        raise ValueError(where)


def ends(x, y):
    # From the physical frame to the reflected frame used in Record.lean
    u, v = -x, -y
    if (u + v) % 2 == 0:
        return (u, v), (u-1, v-1)
    return (u-1, v), (u, v-1)


def shell(z):
    return max(abs(i) for f in ends(*z) for i in f)


def ring(x, y, f):
    u, v = f
    return max(0, u+x, -x-u-1, v+y, -y-v-1)


def crossings(n):
    return 2*(n//5) + max(0, n%5-2)


def borders(x, y, r, sites):
    b = [0] * r
    square = [0] * r
    for (u, v), n in sites.items():
        i, j = sorted(ring(x, y, f) for f in ends(u, v))
        check(j == max(abs(u-x), abs(v-y)) and j-i <= 1, r, u, v)
        if j < r:
            square[j] += crossings(n)
            if i < j:
                b[j] += crossings(n)
    return b, square


def verify(base):
    landings = [tuple(map(int, s.split(','))) for s in (DATA/'landings.csv').read_text().splitlines()]
    old = list(rows(DATA/'shells.csv'))
    records = list(rows(base/'records.csv'))
    check(len(landings) == len(old) == 34 and len(records) == 36, 'records')
    reads, boards, layers = (defaultdict(dict) for _ in range(3))
    for row in rows(DATA/'reads.csv'):
        r, x, y, n = (int(row[k]) for k in ('r', 'x', 'y', 'n'))
        check(1 <= r <= 34 and max(abs(x), abs(y)) < r and n > 0 and (x,y) not in reads[r], row)
        reads[r][x,y] = n
    for row in rows(base/'grid.csv'):
        r, y, seq = int(row['R']), int(row['y']), row['colours']
        check(1 <= r <= 36 and abs(y) <= r and len(seq) == 2*r+1 and (-r,y) not in boards[r], row)
        for x, c in enumerate(seq, -r):
            check(c in '01234' and (max(abs(x),abs(y)) < r or c == '0'), r, x, y)
            boards[r][x,y] = int(c)
    for row in rows(base/'layers.csv'):
        r, t, j, n = (int(row[k]) for k in ('R', 'T', 'r', 'visits'))
        check(1 <= r <= 36 and int(records[r-1]['T']) == t and 0 <= j <= r and
              j not in layers[r] and n >= 0, row)
        layers[r][j] = n
    result = io.StringIO()
    out = csv.writer(result, lineterminator='\n')
    out.writerow('R T x y d m B F maxScore H Hnext Cmin Imin C I A square priorR priorA priorSquare goodInner'.split())
    checked = 0
    scores = 0
    for r, row in enumerate(records, 1):
        t, x, y = (int(row[k]) for k in ('T', 'x', 'y'))
        d, m, B = (r-1)//2, r//2, (2*r+1)**2
        check(r == int(row['R']) == max(abs(x),abs(y)) and d+m < r, r)
        check(t > (int(records[r-2]['T']) if r > 1 else 0), r, t)
        board, layer = boards[r], layers[r]
        check(len(board) == B and len(layer) == r+1 and sum(layer.values()) == t, r)
        F = sum(c == 4 for c in board.values())
        H = [sum(n for k,n in layer.items() if k >= j) for j in range(r+2)]
        score = [sum(VALUE[c] for z,c in board.items() if shell(z) > j) for j in range(d+1)]
        check(max(score) < 0 and max(score) <= 2*F, r, score)
        scores += len(score)
        # Lower bounds from local_time, incidence and the exact score identity.
        cn = max(0, (20*H[d+1]-140+48)//49, (2*H[d+1]+score[d]+4)//5)
        inn = max(H[d+1], (5*cn-score[d]+1)//2)
        check(cn <= H[d] and inn <= H[d], r, cn, inn)
        C = I = A = square = good = ''
        prior = min(34, r-1)
        pb, ps = borders(x, y, r, reads[prior])
        pa, pq = sum(pb[:m+1]), sum(ps[:m+1])
        if r <= 34:
            sites, orig = reads[r], old[r-1]
            check(landings[r-1] == (r,t,x,y) and (int(orig['R']),int(orig['T'])) == (r,t), r)
            check(sum(sites.values()) == t and all(sites.get(z,0)%5 == c for z,c in board.items()), r)
            check(all(sites.get(z,0) >= n for z,n in reads[prior].items()), r, 'monotonicity')
            b, sq = borders(x, y, r, sites)
            check(all(i%2 for i in b[1:]), r, b)
            for j in range(1,22):
                val = str(sum(b[:j+1])) if j < r else ''
                check(orig['A'+str(j)] == val, r, j, orig['A'+str(j)], val)
                checked += int(j < r)
            A, square = sum(b[:m+1]), sum(sq[:m+1])
            good = 0
            for j in range(d+1):
                values = [n for z,n in sites.items() if shell(z) > j]
                C, I = sum(map(crossings, values)), sum(values)
                Z = 8*I - 19*C
                check(H[j+1] <= I <= H[j] and 20*H[j+1] <= 49*C + 140, r, j)
                check(5*C-2*I == score[j] and 4*score[j] == C-Z, r, j)
                ok = 99*C <= 40*H[j]
                check(ok == (4*C <= 5*Z + 40*(H[j]-I)), r, j)
                good += int(ok)
            check(pa <= A <= square <= C and pq <= square and cn <= C and inn <= I, r)
            check(good == d+1 and (I >= 99*B) == (r >= 22) and (C >= 40*B) == (r >= 22), r)
            check((square >= 40*B) == (r >= 28) and (A >= 40*B) == (r >= 28), r)
            check((A > 20*F+140) == (r == 18 or r >= 20), r)
            check((C > 20*F+140) == (r >= 12) and (C > 140) == (r >= 8), r)
        else:
            check(cn >= 40*B and inn >= 99*B and pa >= 40*B, r)
        check((pa >= 40*B) == (r >= 30) and (H[d+1] >= 98*B+7) == (r >= 24), r)
        out.writerow([r,t,x,y,d,m,B,F,max(score),H[d],H[d+1],cn,inn,C,I,A,square,prior,pa,pq,good])
    print('Matched 34 landings,', sum(map(len, reads.values())), 'site counts,', checked,
          'border totals and 36 layer clocks.')
    print('Strictly negative scores on', scores, 'inner-half cuts.')
    return result.getvalue().encode()


def forward(base):
    data = {}
    for row in rows(base/'terminal.csv'):
        r, t, j, n = (int(row[k]) for k in ('R', 'T', 'r', 'visits'))
        check(r == 36 and t == 10**12 and 0 <= j <= r+1 and j not in data and n >= 0, row)
        data[j] = n
    check(len(data) == 38 and data[37] == 0 and sum(data.values()) == 10**12, 'terminal layer totals')
    H = [sum(n for j,n in data.items() if j >= d) for d in range(37)]
    check(H[23:26] == [1371542, 731376, 389286], 'forward clocks')
    check(H[23] >= 952411 and H[24] >= 724315, 'through_fifty')
    # For each candidate radius test every cut of its inner half against
    # the frozen earlier clocks. Stop at the first uncovered radius.
    for r in range(37, 52):
        missing = []
        cuts = range((r+1)//2)
        check(list(cuts) == [d for d in range(r+1) if 2*d < r], r)
        for d in cuts:
            earlier = 73**2 - 4*d*d
            later = (2*r-1)**2 - 4*d*d
            need = 95*later + 4*earlier
            if H[d] < need:
                missing.append((d, H[d], need))
        if r <= 50:
            check(not missing, r, missing)
        else:
            check(missing == [(24,731376,762315),(25,389286,742911)], r, missing)
    print('At one trillion moves the clocks suffice through R=50. At R=51 the frozen test',
          'leaves cuts 24 and 25 uncovered. No later visits have been assumed.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--m5', type=Path, default=HERE.parent/'layer-visits/llrrl')
    p.add_argument('--write', action='store_true', help='regenerate the comparison table')
    args = p.parse_args()
    content = verify(args.m5)
    forward(args.m5)
    target = HERE/'comparison.csv'
    if args.write:
        target.write_bytes(content)
    check(content == target.read_bytes(), 'comparison.csv')
    print('Comparison table verified. No trajectory regenerated.')
