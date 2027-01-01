"""Pack the C++ replay tables into Lean data. The kernel checks the inequalities."""
from pathlib import Path
import sys

src, out = map(Path, sys.argv[1:])
weights = [tuple(map(int, line.split())) for line in (src / 'values.txt').read_text().splitlines()]
assert len(weights) == 4578
assert all(h in (0, 1) and abs(w) <= 8033054 for h, w in weights)
codes = [2 * (8033054 + w) + h for h, w in weights]
names = {}
modules = []
for kind, width, count in [('Rooms', 4, 362500), ('Pairs', 2, 11909)]:
    lines = (src / (kind.lower() + '.txt')).read_text().splitlines()
    assert len(lines) == count
    rows = []
    for line in lines:
        ix = list(map(int, line.split()))
        assert len(ix) == width and all(0 <= i < len(codes) for i in ix)
        rows.append(''.join(f'{codes[i]:08d}' for i in ix[::-1]))
    # The final pair block is padded with two copies of the zero-score light type.
    assert weights[0] == (0, 0)
    rows.extend([f'{codes[0]:08d}' * width] * (-len(rows) % 100))
    blocks = [''.join(rows[i:i+100]) for i in range(0, len(rows), 100)]
    names[kind] = []
    for i in range(0, len(blocks), 100):
        name = f'{kind}{i//100:02d}'
        modules.append(name)
        with (out / (name + '.lean')).open('w') as f:
            print('import Common\nnamespace Twelve\nset_option maxRecDepth 10000\nset_option maxHeartbeats 50000000', file=f)
            for j in range(i, min(i+100,len(blocks)), 10):
                key = f'data{kind}{j}'
                names[kind].append(key)
                print(f'def {key} : Blocks checked{kind} where', file=f)
                print('  nums := [' + ',\n    '.join(blocks[j:j+10]) + ']', file=f)
                print('  ok := by decide +kernel', file=f)
            print('end Twelve',file=f)
with (out / 'Catalogue.lean').open('w') as f:
    for name in modules:
        print('import',name,file=f)
    print('namespace Twelve',file=f)
    for k, key in [('Rooms','roomBlocks'), ('Pairs','pairBlocks')]:
        print('def ' + key + ' := [' + ', '.join(names[k]) + ']', file=f)
    print('end Twelve',file=f)
