"""Build and independently replay each requested Lean module."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import os
import re
import shutil
import time

from plan import (HERE, NS, PACKAGE, REFERENCE, SEVEN, STEP, check, library,
                  must, proposed, read, relative, rows, sample_ids, save, sha, trial)
from plan import sync_dir, sync_file
from runtime import GIB, lean_env, run

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def audit(text, names):
    must(not re.search(r'warning:|error:|sorryAx|ofReduceBool', text), text[-400:])
    found = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    must([name for name, _ in found] == names, 'unexpected axiom report')
    for name, ax in found:
        must({x.strip() for x in ax.split(',') if x.strip()} <= ALLOWED, name)


def replay(text, name):
    must(text.splitlines() == ['replaying '+name], f'wrong checker target for {name}')


def prepared(work, n):
    core = work/'inputs/core/.lake/build/lib/lean'
    deps = read(work/'inputs/imports.json')
    for rel, digest in deps.items():
        must(sha(core/rel) == digest, rel)
    for row in proposed(n)[2]:
        path = work/'inputs/.lake/finite-input'/str(n)/(row['index']+'.txt')
        must(sha(path) == row['sha256'], str(path))
    return core, deps


def link(src, dst):
    dst.parent.mkdir(parents=True, exist_ok=True)
    src = src.resolve(strict=True)
    if not dst.is_symlink():
        dst.symlink_to(src)
    must(dst.readlink() == src, f'unexpected import {dst}')


def inherited(work, deps):
    # Use the exact shared objects that will be visible in the final joint import.
    index = {str(path): (size, digest) for path, size, digest in library().values()}
    for rel in deps:
        path = work/'library'/rel
        must(path.resolve() == path and (path.stat().st_size, sha(path)) == index[rel], rel)
    return work/'library'


def setup(work, root, n):
    core, deps = prepared(work, n)
    if n == 54:
        core = inherited(work, deps)
    root.mkdir(exist_ok=True)
    for rel in deps:
        link(core/rel, root/'objects'/rel)
    link(work/'inputs/.lake/finite-input'/str(n), root/'.lake/finite-input'/str(n))
    return root/'objects'


def validate(root, task):
    phase, short, text, names, _ = task
    name = PACKAGE+'.'+short
    path = relative(name)
    obj = root/'objects'/path
    src = root/'src'/path.with_suffix('.lean')
    folder = root/'logs'/short
    receipt = read(folder/'passed.json')
    must((receipt['module'], receipt['phase']) == (name, phase), name)
    must(src.read_bytes() == text.encode() and sha(src) == receipt['source_sha256'], name)
    must(not obj.is_symlink() and sha(obj) == receipt['sha256'] and
         obj.stat().st_size == receipt['bytes'], name)
    for stage in ('build', 'replay'):
        stats = read(folder/(stage+'.json'))
        log = folder/(stage+'.log')
        must(stats == receipt[stage] and stats['exit'] == 0 and
             stats['log_sha256'] == sha(log), f'corrupt receipt for {name}')
        if stage == 'build':
            audit(log.read_text(), names)
        else:
            replay(log.read_text(), name)
    return receipt


def build_one(root, task):
    phase, short, text, names, _ = task
    name = PACKAGE+'.'+short
    folder = root/'logs'/short
    if (folder/'passed.json').exists():
        return validate(root, task)
    objects = root/'objects'
    env = lean_env(objects)
    path = relative(name)
    obj = objects/path
    src = Path('src')/path.with_suffix('.lean')
    must(not obj.is_symlink() and not (root/src).is_symlink(), 'occupied by link')
    obj.parent.mkdir(parents=True, exist_ok=True)
    (root/src).parent.mkdir(parents=True, exist_ok=True)
    (root/src).write_bytes(text.encode())
    # The checker must see the final module name. Only a successful pair gets a receipt.
    temp = obj.with_suffix('.partial.olean')
    must(not temp.is_symlink(), 'unexpected temporary link')
    output, compiler = run(root, env, folder/'build.log', 'lean', '-j1', '-R', 'src', '-o', temp, src)
    audit(output, names)
    sync_file(temp)
    sync_file(root/src)
    temp.replace(obj)
    sync_dir(obj.parent)
    sync_dir((root/src).parent)
    before = sha(obj)
    output, checker = run(root, env, folder/'replay.log', 'leanchecker', '--verbose', name)
    replay(output, name)
    must(before == sha(obj), name)
    save(folder/'passed.json', dict(phase=phase, module=name, source_sha256=sha(root/src),
         sha256=before, bytes=obj.stat().st_size, build=compiler, replay=checker))
    print('PASS', name, compiler['seconds'], checker['seconds'], flush=True)
    return validate(root, task)


def wave(monitor, root, tasks, workers, ram=6):
    # No later dependency is scheduled until every member of the wave is accepted.
    for i in range(0, len(tasks), workers):
        batch = tasks[i:i+workers]
        monitor.guard((2+len(batch))*GIB, (4+ram*len(batch))*GIB, len(batch))
        with ThreadPoolExecutor(len(batch)) as pool:
            futures = [pool.submit(build_one, root, t) for t in batch]
            for future in as_completed(futures):
                future.result()


def bench_tasks(samples, block):
    parts = proposed(39)[1]
    return [trial(parts[i], block) for i in sample_ids(samples)]


def totals(results, elapsed, rights):
    timings = [r[k] for r in results for k in ('build', 'replay')]
    return dict(wall_s=round(elapsed, 3), rights=rights,
                seconds_per_million=round(elapsed*1e6/rights, 4),
                cpu_s=round(sum(t['cpu_s'] for t in timings), 3),
                max_process_rss=max(t['max_rss_bytes'] for t in timings),
                object_bytes=sum(t['bytes'] for t in results))


def benchmark(monitor, root, identity, samples, block, workers):
    tasks = bench_tasks(samples, block)
    must(workers <= samples and samples % workers == 0, 'unbalanced trial')
    monitor.guard((4+samples)*GIB, (4+6*workers)*GIB, workers)
    root.mkdir()
    setup(monitor.work, root, 39)
    with monitor.watch(root/'telemetry.json'):
        start = time.monotonic()
        wave(monitor, root, tasks, workers)
        elapsed = time.monotonic()-start
    results = [validate(root, t) for t in tasks]
    prepared(monitor.work, 39)
    stats = totals(results, elapsed, STEP*samples)
    original = {r['module']: r['sha256'] for r in rows(REFERENCE/'objects.csv')}
    matches = sum(r['sha256'] == original[r['module']] for r in results) if block == 8192 else None
    body = dict(identity=identity, workers=workers, samples=samples, block=block,
                part_ids=sample_ids(samples), matching_archived_objects=matches, metrics=stats,
                telemetry_sha256=sha(root/'telemetry.json'), receipts=results)
    save(root/'result.json', body)
    print(stats, 'archived digest matches', matches, flush=True)


def statement(n, joint=False):
    text = (REFERENCE/('Audit.lean' if joint else 'CaseAudit.lean')).read_text()
    if n == 54:
        a = proposed(54)[0]
        for old, new in [('Case39', 'Case54'), ('Checked39', 'Checked54'),
                         ('word 37', f"word {a['n']-2}"), ('HasPeriod 37', f"HasPeriod {a['n']-2}"),
                         ('6222103544', str(a['step'])), ('2132', str(a['period'])),
                         ('(2, -2)', f"({a['dx']}, {a['dy']})")]:
            must(old in text, old)
            text = text.replace(old, new)
        if joint:
            text = text.replace('After39', 'After54')
    return text


def standalone(root, n):
    env = lean_env(root/'objects')
    text = statement(n)
    (root/'CaseAudit.lean').write_text(text)
    output, _ = run(root, env, root/'case-audit.log', 'lean', '-j1', 'CaseAudit.lean')
    names = [NS+line.split()[-1] for line in text.splitlines() if line.startswith('#print axioms')]
    must(len(names) == 5, 'standalone audit declarations')
    audit(output, names)


def qualify(monitor, root, identity):
    monitor.guard(8*GIB, 32*GIB)
    must(monitor.host['nofile'] >= 32768, 'raise the soft file descriptor limit to 32768')
    root.mkdir()
    objects = root/'objects'
    env = lean_env(objects)
    with monitor.watch(root/'telemetry.json'):
        start = time.monotonic()
        for name, (rel, size, digest) in library().items():
            f = monitor.work/'library'/rel
            must(f.is_file() and f.resolve() == f and f.stat().st_size == size and sha(f) == digest, name)
            link(f, objects/rel)
        print('Hash-verified 3807 historical objects', flush=True)
        # leanchecker enumerates regular target files, so point at the original library.
        original = lean_env(monitor.work/'library')
        for mod in ('Grouping', 'Finite39.Part000', 'Finite39.Part161', 'Finite39.Group00'):
            name = PACKAGE+'.'+mod
            replay(run(root, original, root/(mod+'.log'), 'leanchecker', '--verbose', name)[0], name)
        standalone(root, 39)
        for name, directory in [('AfterSeven', SEVEN), ('After39', REFERENCE)]:
            monitor.guard(4*GIB, 24*GIB)
            shutil.copyfile(directory/(name+'.lean'), root/(name+'.lean'))
            output, _ = run(root, env, root/(name+'-build.log'), 'lean', '-j1',
                            '-o', objects/(name+'.olean'), name+'.lean')
            must(not output.strip(), output[:300])
            replay(run(root, env, root/(name+'-replay.log'), 'leanchecker', '--verbose', name)[0], name)
            shutil.copyfile(directory/'Audit.lean', root/'Audit.lean')
            output, _ = run(root, env, root/(name+'-audit.log'), 'lean', '-j1', 'Audit.lean')
            must(output.rstrip() == (directory/'axioms.txt').read_text().rstrip(), name+' audit')
    save(root/'result.json', dict(identity=identity, objects=3807, elapsed=time.monotonic()-start,
         telemetry_sha256=sha(root/'telemetry.json'), receipts={f.name: sha(f) for f in root.glob('*.log')}))
