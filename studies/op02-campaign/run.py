#!/usr/bin/env python3
"""OP-02 readiness checks, fixed-work benchmark, and resumable length-54 campaign."""
import argparse
import hashlib
import reduction
import json
import os
from pathlib import Path
import sys
import time

from jobs import (bench_tasks, benchmark, library, prepared, qualify, setup, standalone,
                  totals, validate, wave)
from plan import HERE, REFERENCE, must, proposed, read, rows, save, sha, verify_pins
from runtime import GIB, lean_env, locked, run, toolchain

RUNG = (1, 2, 4, 8, 16, 32)


def machine(m):
    system = {key: m.host[key] for key in ('model', 'arch', 'os')}
    if system['os'] == 'Linux':
        system['node'] = hashlib.sha256(b'op02-local-' + Path('/etc/machine-id').read_bytes()).hexdigest()
    return system


def identity(m, pins):
    return dict(machine=machine(m), kit=pins, lean=toolchain())


def fresh(work, name):
    final = work/name
    must(not final.exists() and not final.is_symlink(), f'already exists: {final}')
    tmp = work/f'{name}.running-{time.time_ns()}'
    return tmp, final


def prepare(m, ident):
    m.guard(10*GIB, 8*GIB)
    tmp, final = fresh(m.work, 'inputs')
    tmp.mkdir()
    with m.watch(tmp/'telemetry.json'):
        text, stats = run(tmp, lean_env(None), tmp/'preparation.log',
                          sys.executable, '-Bu', HERE/'prepare.py', tmp)
    print(text[-450:], flush=True)
    save(tmp/'prepared.json', dict(identity=ident, imports=sha(tmp/'imports.json'), stats=stats))
    tmp.rename(final)


def check_inputs(work, ident):
    root = work/'inputs'
    r = read(root/'prepared.json')
    must(r['identity'] == ident and r['stats']['exit'] == 0 and
         sha(root/'preparation.log') == r['stats']['log_sha256'] and
         sha(root/'imports.json') == r['imports'], 'preparation changed')


def bench_name(samples, workers, block):
    return f'bench-{samples}-{workers}-{block}'


def require_qualified(m, ident):
    root = m.work/'qualified'
    proof = read(root/'result.json')
    must(proof['identity'] == ident and proof['objects'] == 3807, 'qualification identity')
    expected = {'case-audit.log', 'Finite39.Part000.log', 'Finite39.Part161.log',
                'Finite39.Group00.log', 'Grouping.log'} | {
                name+'-'+stage+'.log' for name in ('AfterSeven', 'After39')
                for stage in ('build', 'replay', 'audit')}
    must(set(proof['receipts']) == expected, 'missing qualification logs')
    must(proof['telemetry_sha256'] == sha(root/'telemetry.json'), 'qualification telemetry')
    for name, digest in proof['receipts'].items():
        must(sha(root/name) == digest, name)
    return sha(root/'result.json')


def preview(m, ident):
    require_qualified(m, ident)
    root, final = fresh(m.work, 'trial54')
    tasks = preview_tasks()
    setup(m.work, root, 54)
    with m.watch(root/'telemetry.json'):
        start = time.monotonic()
        wave(m, root, tasks, 1)
        elapsed = time.monotonic()-start
    results = [validate(root, t) for t in tasks]
    metrics = totals(results, elapsed, sum(t[4]['end']-t[4]['start'] for t in tasks))
    save(root/'result.json', dict(identity=ident, metrics=metrics, receipts=results,
         telemetry_sha256=sha(root/'telemetry.json')))
    root.rename(final)
    print(metrics, flush=True)


def preview_tasks():
    parts = proposed(54)[1]
    return [parts[i] for i in (0, 88, 174)]


def reviewed_trial(root, ident, tasks):
    data = read(root/'result.json')
    must(data['identity'] == ident, 'wrong machine or kit')
    must(sha(root/'telemetry.json') == data['telemetry_sha256'], 'telemetry changed')
    receipts = [validate(root, t) for t in tasks]
    must(data['receipts'] == receipts, 'incomplete trial')
    must(max(r[k]['max_rss_bytes'] for r in receipts for k in ('build', 'replay')) <= 6*GIB,
         'exceeded per-worker allowance')
    points = read(root/'telemetry.json')
    must(len(points) >= 2 and all(p['available'] is not None and p['available'] >= 4*GIB
         and p['group_swap'] == 0 for p in points), 'low RAM, swap or missing cgroup v2 data')
    return sha(root/'result.json')


def admit(m, ident, samples, workers):
    """Bind the import check, all required trials and the selected concurrency."""
    must(m.host['os'] == 'Linux' and m.host['arch'] == 'x86_64', 'production target is x86-64 Linux')
    records = {'qualified': require_qualified(m, ident)}
    records['trial54'] = reviewed_trial(m.work/'trial54', ident, preview_tasks())
    for w, block in [(k, 8192) for k in RUNG if k <= max(4, workers)] + [(1, 32768)]:
        root = m.work/bench_name(samples, w, block)
        data = read(root/'result.json')
        must((data['workers'], data['samples'], data['block']) == (w, samples, block),
             'benchmark mismatch')
        tasks = bench_tasks(samples, block)
        records[root.name] = reviewed_trial(root, ident, tasks)
        if block == 8192:
            original = {r['module']: r['sha256'] for r in rows(REFERENCE/'objects.csv')}
            must(all(r['sha256'] == original[r['module']] for r in data['receipts']),
                 'archived digest mismatch, investigate before dispatch')
    must(m.host['nofile'] >= 32768, 'need 32768 file descriptors')
    m.guard(32*GIB, max(24, 4+workers*6)*GIB, workers)
    return dict(identity=ident, samples=samples, workers=workers, records=records)


def authorization(m, ident, args):
    decision = admit(m, ident, args.samples, args.workers)
    ticket = m.work/f'approval-{args.samples}-{args.workers}.json'
    if args.command == 'approve54':
        must(not ticket.exists() and len(args.note.strip()) >= 12, 'provide a fresh review decision')
        save(ticket, dict(decision=decision, note=args.note.strip(), at=time.time()))
        print('Recorded approval. No production work started.')
        return
    signed = read(ticket)
    must(signed['decision'] == decision and signed['note'], 'approval does not match the evidence')
    campaign(m, ident, args.workers, args.command == 'resume54', sha(ticket))


def campaign(m, ident, workers, resume, approval):
    a, tasks, _, _ = proposed(54)
    root = m.work/'case54'
    must(not root.is_symlink(), 'unexpected case link')
    if resume:
        must(read(root/'identity.json') == ident, 'wrong resume identity')
        must(not (root/'complete.json').exists(), 'already sealed')
    else:
        staging, _ = fresh(m.work, 'case54')
        staging.mkdir()
        save(staging/'identity.json', ident)
        staging.rename(root)
    setup(m.work, root, 54)
    invocation = root/f'run-{time.time_ns()}'
    invocation.mkdir()
    save(invocation/'settings.json', dict(workers=workers, resume=resume, host=m.host, approval=approval))
    with m.watch(invocation/'telemetry.json'):
        for phase in ('part', 'group', 'entrance', 'join', 'case'):
            members = [task for task in tasks if task[0] == phase]
            wave(m, root, members, workers if phase == 'part' else 1, 6 if phase == 'part' else 16)
        standalone(root, 54)
        results = [validate(root, t) for t in tasks]
        must(len(results) == 201, 'incomplete campaign')
        setup(m.work, root, 54)
    save(root/'complete.json', dict(identity=ident, rights=a['rights'], receipts=results,
         audit_sha256=sha(root/'case-audit.log')))
    print('201 modules built and replayed. Independent review and classification integration pending.')


def report(work, ident):
    for f in sorted(work.glob('bench-*/result.json')) + sorted(work.glob('trial54/result.json')):
        data = read(f)
        if '.running-' in f.parent.name or data['identity'] != ident:
            continue
        must(sha(f.parent/'telemetry.json') == data['telemetry_sha256'], 'telemetry changed')
        points = read(f.parent/'telemetry.json')
        def extreme(key, op):
            return op((p[key] for p in points if p[key] is not None), default=None)
        print(json.dumps(dict(run=f.parent.name, **data['metrics'],
              matched=data.get('matching_archived_objects'), min_available=extreme('available', min),
              group_peak=extreme('group_peak', max), max_group_swap=extreme('group_swap', max),
              peak_temp_c=extreme('cpu_c', max), min_free=extreme('free', min),
              swap_free_delta=points[-1]['swap_free']-points[0]['swap_free']
              if points[0]['swap_free'] is not None else None,
              writes=points[-1]['write_bytes']-points[0]['write_bytes']
              if all(p['write_bytes'] is not None for p in (points[0], points[-1])) else None)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    commands.add_parser('check')
    for cmd in ('probe', 'prepare', 'qualify', 'bench', 'report', 'trial54',
                'approve54', 'start54', 'resume54', 'join54'):
        sub = commands.add_parser(cmd)
        sub.add_argument('--work', type=Path, required=True)
        sub.add_argument('--reserve-gib', type=int, default=16)
        if cmd == 'approve54':
            sub.add_argument('--note', required=True, help='operator decision on scaling, thermal and I/O data')
        if cmd in ('bench', 'approve54', 'start54', 'resume54'):
            sub.add_argument('--workers', type=int, required=True, choices=RUNG)
            sub.add_argument('--samples', type=int, choices=RUNG[2:], default=4)
        if cmd == 'bench':
            sub.add_argument('--block', type=int, choices=(8192, 32768), default=8192)
    args = parser.parse_args()
    pins = verify_pins()
    for n in (39, 54):
        a, tasks, grids, _ = proposed(n)
        print(f"{n} matched {len(tasks)} sources, {len(grids)} grid entries, {a['rights']} rights.")
    reduction.source()
    print('Historical object register:', len(library()))
    if args.command == 'check':
        return
    os.umask(0o077)
    with locked(args.work, args.reserve_gib) as m:
        work = m.work
        ident = identity(m, pins)
        if args.command == 'probe':
            data = dict(host=m.host, identity=ident, reserve=m.reserve, current=m.capture())
            print(json.dumps(data, indent=2))
            save(work/f'probe-{time.time_ns()}.json', data)
            return
        if args.command == 'prepare':
            prepare(m, ident)
            return
        check_inputs(work, ident)
        if args.command == 'report':
            report(work, ident)
        elif args.command == 'bench':
            root, final = fresh(work, bench_name(args.samples, args.workers, args.block))
            benchmark(m, root, ident, args.samples, args.block, args.workers)
            root.rename(final)
        elif args.command == 'qualify':
            root, final = fresh(work, 'qualified')
            qualify(m, root, ident)
            root.rename(final)
        elif args.command == 'trial54':
            preview(m, ident)
        elif args.command == 'join54':
            root, final = fresh(work, 'joint54')
            reduction.join(m, root, ident)
            root.rename(final)
        else:
            must(args.workers <= args.samples, 'not enough samples')
            authorization(m, ident, args)


if __name__ == '__main__':
    main()
