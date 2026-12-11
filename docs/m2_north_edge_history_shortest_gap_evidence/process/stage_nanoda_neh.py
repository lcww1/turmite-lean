#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): stage the focused nanoda
audit's evidence for the repository.

usage: python3 -I stage_nanoda_neh.py check <README source file> | write <README source file>
Copies from the audit workspace W = SP/neh_nanoda_record (the run of record on the frozen modules; the first run,
on the bytes of the subagent's first hand-back, is represented by its output and its script set's one differing
file) and from my driver
folder into SP/neh_orch_evidence/nanoda (which must
not exist in `write` mode), in the layout of the previous milestone's nanoda evidence. Evidence naming rules: no file
ends in .lean, .olean, .ilean or .ndjson (inert copies get .txt or .jsonl.txt); no link; mode 644. The exports and
the fixtures themselves are NOT staged (their SHA-256 are, in manifests/exports_and_fixtures.sha256). Module build
logs are joined into one file; no file content is displayed. README.md is the file named as the second argument.
"""
import hashlib
import os
import pathlib
import shutil
import sys

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
W = SP / 'neh_nanoda_record'
RP = SP / 'review_neh'
DST = SP / 'neh_orch_evidence' / 'nanoda'
mode = sys.argv[1]
assert mode in ('check', 'write')
README = pathlib.Path(sys.argv[2])
assert README.is_absolute()


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


plan = []  # (source path, relative destination)
for p in sorted((W / 'configs').glob('*.json')):
    plan.append((p, 'configs/' + p.name))
plan.append((W / 'controls/results.json', 'controls/results.json'))
for src, dst in (('compiler-helpers.tsv', 'compiler-helpers.tsv'), ('focused-pretty.txt', 'focused-pretty.txt'),
                 ('focused-records.ndjson', 'focused-records.jsonl.txt'), ('focused-roots.txt', 'focused-roots.txt'),
                 ('focused-summary.json', 'focused-summary.json'), ('import-roots.txt', 'import-roots.txt'),
                 ('module-imports.json', 'module-imports.json'), ('principal-roots.txt', 'principal-roots.txt'),
                 ('source-declarations.ndjson', 'source-declarations.jsonl.txt'),
                 ('closed-modules-in-closure.txt', 'closed-modules-in-closure.txt')):
    plan.append((W / 'coverage' / src, 'coverage/' + dst))
for p in sorted((W / 'coverage').glob('defining-modules*')):
    plan.append((p, 'coverage/' + p.name + ('' if p.suffix in ('.txt', '.tsv', '.json') else '.txt')))
for p in sorted((W / 'logs').iterdir()):
    if p.is_file():
        plan.append((p, 'logs/' + p.name + '.txt'))
for name in ('oleans.sha256', 'snapshot.sha256', 'tools.sha256'):
    plan.append((W / 'manifests' / name, 'manifests/' + name))
for p in sorted((RP / 'nanoda_scripts_record').iterdir()):
    if p.is_file() and p.suffix in ('.py', '.lean'):
        plan.append((p, 'scripts/' + p.name + ('.txt' if p.suffix == '.lean' else '')))
plan.append((RP / 'adapt_nanoda_scripts_neh.py', 'scripts/adapt_nanoda_scripts_neh.py'))
plan.append((RP / 'olean_compare_neh.lean', 'scripts/olean_compare_neh.lean.txt'))
plan.append((RP / 'run_olean_compare_neh.sh', 'scripts/run_olean_compare_neh.sh.txt'))
plan.append((RP / 'extra_checks_neh.py', 'scripts/extra_checks_neh.py'))
plan.append((RP / 'rows_vs_inventory_neh.py', 'scripts/rows_vs_inventory_neh.py'))
plan.append((RP / 'inventory_compare_neh.py', 'scripts/inventory_compare_neh.py'))
# this round's chain ran TWICE (each output's START and END lines carry the times): on the bytes of the
# subagent's first hand-back, and, after the documentation edits of Phase 1b, on the final bytes (the run of record)
for src, dst in (('nanoda_run_record.txt', 's01_to_s08_run_of_record_output.txt'),
                 ('nanoda_run_final.txt', 's01_to_s08_first_run_on_the_bytes_of_handback_1_output.txt'),
                 ('nanoda_run_command.txt', 's01_to_s08_run_command.txt'),
                 ('rows_vs_inventory_dev_output.txt', 'rows_vs_inventory_output_development.txt'),
                 ('rows_vs_inventory_record_output.txt', 'rows_vs_inventory_output_record.txt'),
                 ('extra_checks_output_development.txt', 'extra_root_and_source_checks_on_development_output.txt'),
                 ('extra_checks_output_record.txt', 'extra_root_and_source_checks_on_record_output.txt'),
                 ('olean_compare_lake_vs_fresh_out.txt', 'olean_compare_lake_vs_fresh_out.txt'),
                 ('olean_compare_times.txt', 'olean_compare_times.txt'),
                 ('inventory_compare_output.txt', 'inventory_compare_output.txt'),
                 ('inventory_compare_output_phase1.txt', 'inventory_compare_output_phase1.txt')):
    plan.append((RP / src, 'step_outputs/' + dst))
plan.append((README, 'README.md'))

missing = [str(s) for s, d in plan if not s.is_file()]
dsts = [d for s, d in plan]
assert len(dsts) == len(set(dsts)), 'duplicate destination'
bad = [d for d in dsts if d.endswith(('.lean', '.olean', '.ilean', '.ndjson'))]
modlogs = sorted((W / 'logs/modules').glob('*.log'))
fixtures = [W / 'exports/focused.ndjson'] + sorted((W / 'controls').glob('*.ndjson'))
print('planned files: %d (+ logs/module-build-logs.txt from %d module logs, + manifests/exports_and_fixtures.sha256 for %d files)' % (
    len(plan), len(modlogs), len(fixtures)))
print('missing sources: %s' % missing)
print('forbidden suffix among destinations: %s' % bad)
if mode == 'check':
    sys.exit(0)
assert not missing and not bad
assert not DST.exists(), 'destination exists'
for s, d in plan:
    out = DST / d
    out.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(s, out)
    os.chmod(out, 0o644)
    assert sha(out) == sha(s)
with open(DST / 'logs/module-build-logs.txt', 'wb') as o:
    for p in modlogs:
        o.write(('===== %s =====\n' % p.stem).encode())
        b = p.read_bytes()
        o.write(b)
        if b and not b.endswith(b'\n'):
            o.write(b'\n')
os.chmod(DST / 'logs/module-build-logs.txt', 0o644)
with open(DST / 'manifests/exports_and_fixtures.sha256', 'w') as o:
    for p in fixtures:
        o.write('%s  %s\n' % (sha(p), p.relative_to(W).as_posix()))
os.chmod(DST / 'manifests/exports_and_fixtures.sha256', 0o644)
files = sorted(p for p in DST.rglob('*') if p.is_file())
with open(SP / 'neh_orch_evidence_nanoda_SHA256SUMS', 'w') as o:
    for p in files:
        o.write('%s  %s\n' % (sha(p), p.relative_to(DST.parent).as_posix()))
total = sum(p.stat().st_size for p in files)
print('staged: %d files, %d bytes, in %s' % (len(files), total, DST))
print('links: %d | executables: %d | forbidden suffixes: %d' % (
    sum(1 for p in DST.rglob('*') if p.is_symlink()), sum(1 for p in files if os.access(p, os.X_OK)),
    sum(1 for p in files if p.name.endswith(('.lean', '.olean', '.ilean', '.ndjson')))))
