"""Intersect the unresolved lengths from two independent Lean reductions.

Run python3 reconcile.py with assertions enabled. Use --sources from a checkout
containing both research branches to check all five inputs against Git as well.
"""
import csv
import io
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOW = 'b52e73a11718d31acadf0cab404f02cb7e20aae1:docs/single_right_low_data/30_63_35_44_36_47_64_60_56_15_29/'
REUSE = '56b2de7639d43bfc49d7fc929bc225a9afd0a76f:docs/single_right_reuse_data/'
SOURCES = {
    'baseline': '199f05bdafdbfa1d394fc09fb5afe79b355bbbcd:docs/single_right_finite_data/outstanding.csv',
    'reuse': REUSE + 'batch.csv',
    'reuse-pending': REUSE + 'outstanding.csv',
    'low-newly_checked': LOW + 'newly_checked.csv',
    'low-outstanding': LOW + 'outstanding.csv',
}


def load(name, count):
    path = HERE / (name + '.csv')
    if '--sources' in sys.argv:
        assert subprocess.check_output(['git', 'show', SOURCES[name]], cwd=HERE) == path.read_bytes()
    with path.open(newline='') as f:
        reader = csv.DictReader(f)
        assert reader.fieldnames == ['n', 'completed_rights', 'step', 'period']
        rows = [tuple(map(int, row.values())) for row in reader]
    assert len(rows) == len(set(row[0] for row in rows)) == count
    assert all(7 <= n <= 689 and p == 56*n-52 and t >= r > 0 for n,r,t,p in rows)
    return set(rows)


def emit(name, rows):
    output = io.StringIO()
    writer = csv.writer(output, lineterminator='\n')
    writer.writerow(['n','completed_rights','step','period'])
    writer.writerows(rows)
    path = HERE / (name + '.csv')
    if '--write' in sys.argv:
        path.write_text(output.getvalue())
    else:
        assert path.read_bytes() == output.getvalue().encode()


if not __debug__:
    raise RuntimeError('Enable assertions')
base = load('baseline', 608)
low = load('low-newly_checked', 16)
reuse = load('reuse', 24)
assert low | reuse <= base
assert base - low == load('low-outstanding', 592)
assert base - reuse == load('reuse-pending', 584)
assert {r[0] for r in low & reuse} == {14,30,33,49,50,53}
pending = sorted(base - (low | reuse))
queue = sorted([r for r in pending if r[0]<65], key=lambda r:r[1])
assert len(pending) == 574 and len(queue) == 34
emit('pending', pending)
emit('below65', queue)
emit('overlap', sorted(low & reuse))
print(len(pending), 'outstanding,', len(queue), 'below 65,', sum(r[1] for r in queue), 'rights')
