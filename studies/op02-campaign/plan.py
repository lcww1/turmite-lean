"""Frozen inputs for the OP-02 comparison and the proposed next case."""
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
SEVEN = HERE.parent / 'single-right-seven'
REFERENCE = HERE.parent / 'single-right-39'
sys.path.insert(0, str(SEVEN))
import build
import check
from generate import PACKAGE, STEP, must, sources

ROOT = check.ROOT
NS = PACKAGE + '.Blank.'
COMMIT = '5045d0056413266e57c625dcd7c365b10e377c52'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.stat().st_size < 2**20 else file_sha(path)


def file_sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(2**21), b''):
            h.update(block)
    return h.hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def sync_file(path):
    with path.open('rb') as f:
        os.fsync(f.fileno())


def sync_dir(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def save(path, data):
    tmp = path.with_suffix(path.suffix + '.partial')
    with tmp.open('w') as f:
        json.dump(data, f, indent=2, sort_keys=True, allow_nan=False)
        f.write('\n')
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(path)
    sync_dir(path.parent)


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def relative(name):
    must(re.fullmatch(r'[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*', name), 'bad module name')
    return Path(*name.split('.')).with_suffix('.olean')


def verify_pins():
    for root, manifest in [(ROOT, HERE/'sources.sha256'), (HERE, HERE/'SHA256SUMS')]:
        files = set()
        for line in manifest.read_text().splitlines():
            digest, rel = line.split('  ', 1)
            path = root / rel
            files.add(path)
            must(not path.is_symlink() and sha(path) == digest, f'input changed: {path}')
        if root == ROOT:
            for f in (ROOT/'TurmiteLean').rglob('*'):
                must(not f.is_symlink() and (f.is_dir() or f in files), f'unpinned input {f}')
    return sha(HERE/'SHA256SUMS')


def proposed(n):
    must(n in (39, 54), 'select 39 or 54')
    path = REFERENCE if n == 39 else HERE
    case, = rows(path / ('cases.csv' if n == 39 else 'case54.csv'))
    a = {k: int(v) for k, v in case.items() if k != 'tape_sha256'}
    count = 162 if n == 39 else 176
    must((a['n'], a['period'], a['segments']) == (n, 56*n-52, count), 'case')
    must((count-1)*STEP < a['rights'] <= count*STEP, 'coverage')
    ledger = (ROOT/check.NS/'Ledger.lean').read_text()
    line, = [x.strip() for x in ledger.splitlines() if x.strip().startswith(f'⟨{n},')]
    frame, heading = ('east', 'north') if n == 39 else ('west', 'south')
    must(a['heading'] == (0 if n == 39 else 2), 'physical heading')
    must(line.startswith(f"⟨{n},{a['step']},⟨({a['x']},{a['y']}),.{frame}⟩,.{heading},"), 'ledger')
    tasks = list(sources(a, a, ledger))
    register = rows(path / ('modules.csv' if n == 39 else 'modules54.csv'))
    grids = rows(path / ('grids.csv' if n == 39 else 'grids54.csv'))
    must(len(tasks) == len(register) == (186 if n == 39 else 201), 'task count')
    must(len({e['module'] for e in register}) == len(tasks), 'duplicate')
    must([(int(x['n']), int(x['index'])) for x in grids] ==
         [(n, i) for i in range(1, count)], 'grid indices')
    for entry, (phase, short, text, names, meta) in zip(register, tasks):
        must(entry['module'] == PACKAGE+'.'+short and entry['phase'] == phase, short)
        must(check.digest(text.encode()) == entry['source_sha256'], short)
    spans = [(m['first'], m['limit']) for k, _, _, _, m in tasks if k == 'group']
    must([i for lo, hi in spans for i in range(lo, hi)] == list(range(count)), 'group coverage')
    return a, tasks, grids, case['tape_sha256']


def sample_ids(count):
    must(count in (4, 8, 16, 32), 'sample count')
    # Fixed total work per comparison, including identical early and late full parts.
    return [round(j*160/(count-1)) for j in range(count)]


def trial(task, block):
    phase, short, text, names, meta = task
    must(phase == 'part' and block in (8192, 32768), 'benchmark only')
    must(text.count('" 8192 ') == 1, 'block field')
    return phase, short, text.replace('" 8192 ', f'" {block} '), names, meta


def library():
    records = {}
    for path, count in [(HERE/'parents.csv', 3621), (REFERENCE/'objects.csv', 186)]:
        entries = rows(path)
        must(len(entries) == count, str(path))
        for record in entries:
            name = record['module']
            must(name.startswith('TurmiteLean.') and name not in records, name)
            records[name] = (relative(name), int(record['bytes']), record['sha256'])
    must(sum(v[1] for v in records.values()) == 191588932328, 'library size')
    return records
