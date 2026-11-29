#!/usr/bin/env python3
"""Orchestrator's own sample of the destination guard under SIMULATED lookup faults (independent of the subagent's
harness and of its python3 shim). Usage: python3 -I my_fault_spot.py <mountpoint> <parent script> <repaired script>
For each scenario, version (parent, repaired) and destination, the replica <mountpoint>/rep is rebuilt
(scripts/verify_parity.sh and docs/ordinary_parent/, the only entry of docs/), and `sh scripts/verify_parity.sh` runs
with EVIDENCE set and three shims first on PATH: lean and lake (they log each call; `lake build` exits 1, so an
accepted run stops right after toolchain.txt) and python3, which runs the guard's own program text UNCHANGED (read
from standard input, as the verifier passes it) after replacing os.pathconf, os.lstat and os.listdir by functions that
raise the scenario's SIMULATED error for the named entry of docs/ and otherwise call the real ones; each lstat of an
entry of docs/ is written to a trace. The expectations below are the orchestrator's own derivation from the two
program texts; nothing is taken from the subagent's tables. This is the form for the SECOND versions: a refusal that
names a failed lookup of docs/F or docs/N is its own class (L), and scenario N6 is added."""
import json, os, shutil, subprocess, sys
mnt, parent, repaired = sys.argv[1:4]
assert os.path.ismount(mnt) and '/scratchpad/kie_fsprobe/' in mnt, mnt
mc = os.path.join(mnt, 'modecheck'); os.makedirs(mc, exist_ok=True)
open(os.path.join(mc, 'Probe'), 'w').close()
mode = 'CI' if os.path.exists(os.path.join(mc, 'probe')) else 'CS'
shims = os.path.join(mnt, 'shims_fault'); os.makedirs(shims, exist_ok=True)
log = os.path.join(mnt, 'shim_calls_fault.txt'); trace = os.path.join(mnt, 'lstat_trace.txt')
for tool in ('lean', 'lake'):
    p = os.path.join(shims, tool)
    open(p, 'w').write('#!/bin/sh\necho "%s $*" >> "%s"\nif [ "$1" = --version ]; then echo "%s (shim)"; exit 0; fi\nexit 1\n' % (tool, log, tool))
    os.chmod(p, 0o755)
wrapper = os.path.join(shims, 'fault_wrapper.py')
open(wrapper, 'w').write(r'''
import errno, json, os, sys
REAL = %r
args = sys.argv[1:]
if not args or args[0] != '-':
    os.execv(REAL, [REAL] + args)
spec = json.loads(os.environ['MY_FAULT_SPEC']); root = os.environ['MY_FAULT_ROOT']; trace = os.environ['MY_FAULT_TRACE']
counts = {}
real_lstat, real_listdir, real_pathconf = os.lstat, os.listdir, os.pathconf
def rel(p):
    p = os.fspath(p)
    return p[len(root) + 1:] if isinstance(p, str) and p.startswith(root + os.sep) else None
def note(text):
    with open(trace, 'a') as f: f.write(text + '\n')
def lstat(p, *a, **k):
    r = rel(p)
    if r is not None and r.startswith('docs/') and r.count('/') == 1:
        counts[r] = counts.get(r, 0) + 1
        for f in spec.get('lstat', []):
            if f['rel'] == r and (f['calls'] == 'all' or counts[r] in f['calls']):
                note('%%s #%%d RAISED %%s' %% (r, counts[r], f['errno']))
                code = getattr(errno, f['errno'])
                raise OSError(code, os.strerror(code), p)
        note('%%s #%%d real' %% (r, counts[r]))
    return real_lstat(p, *a, **k)
def listdir(p='.'):
    if spec.get('listdir') and rel(p) == 'docs':
        note('listdir docs RAISED %%s' %% spec['listdir'])
        code = getattr(errno, spec['listdir']); raise OSError(code, os.strerror(code), p)
    return real_listdir(p)
def pathconf(p, key):
    if spec.get('pathconf'):
        note('pathconf RAISED EINVAL')
        raise OSError(errno.EINVAL, os.strerror(errno.EINVAL), p)
    answer = real_pathconf(p, key); note('pathconf real -> %%r' %% (answer,)); return answer
os.lstat, os.listdir, os.pathconf = lstat, listdir, pathconf
source = sys.stdin.read(); sys.argv = ['-'] + args[1:]
exec(compile(source, '<the guard program from standard input>', 'exec'), {'__name__': '__main__'})
''' % sys.executable)
open(os.path.join(shims, 'python3'), 'w').write('#!/bin/sh\necho "python3 $1" >> "%s"\nexec "%s" -I "%s" "$@"\n' % (log, sys.executable, wrapper))
os.chmod(os.path.join(shims, 'python3'), 0o755)
env = dict(os.environ, PATH=shims + os.pathsep + os.environ['PATH'])
def tree(root):
    out = []
    for d, ds, fs in os.walk(root):
        for n in ds + fs: out.append(os.path.relpath(os.path.join(d, n), root))
    return sorted(out)
UP, UN, N = 'docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE', 'docs/my_unrelated_fresh_destination', 'docs/m6_collision_paper_scratch_archive'
def E(rel, code, calls='all'): return {'rel': rel, 'errno': code, 'calls': calls}
# scenario: (label, spec, expected for the UPPER spelling as {version: {mode: outcome}}); the unrelated sibling: A always.
# Outcomes: A accepted; K refused with the name-equivalence text (mode known); U refused with "could not be established";
# L refused with "the lookup of docs/<entry> failed (<errno name>)".
scenarios = [
    ('S0 no fault, native query unavailable',            {'pathconf': 1}, {'parent': {'CS': 'A', 'CI': 'K'}, 'repaired': {'CS': 'A', 'CI': 'K'}}),
    ('S1 EIO on the swapped lookup',                     {'pathconf': 1, 'lstat': [E('docs/ORDINARY_PARENT', 'EIO')]}, {'parent': {'CS': 'A', 'CI': 'A'}, 'repaired': {'CS': 'U', 'CI': 'U'}}),
    ('S2 EACCES on the swapped lookup',                  {'pathconf': 1, 'lstat': [E('docs/ORDINARY_PARENT', 'EACCES')]}, {'parent': {'CS': 'A', 'CI': 'A'}, 'repaired': {'CS': 'U', 'CI': 'U'}}),
    ('S3 EIO on the original lookup',                    {'pathconf': 1, 'lstat': [E('docs/ordinary_parent', 'EIO')]}, {'parent': {'CS': 'U', 'CI': 'U'}, 'repaired': {'CS': 'U', 'CI': 'U'}}),
    ('S4 the original gone at its second look (ENOENT)', {'pathconf': 1, 'lstat': [E('docs/ordinary_parent', 'ENOENT', [2])]}, {'parent': {'CS': 'K', 'CI': 'A'}, 'repaired': {'CS': 'U', 'CI': 'U'}}),
    ('S5 the listing of docs/ fails (EIO)',              {'pathconf': 1, 'listdir': 'EIO'}, {'parent': {'CS': 'U', 'CI': 'U'}, 'repaired': {'CS': 'U', 'CI': 'U'}}),
    ('S6 EIO on docs/F itself',                          {'pathconf': 1, 'lstat': [E(UP, 'EIO'), E(UN, 'EIO')]}, {'parent': {'CS': 'A', 'CI': 'K'}, 'repaired': {'CS': 'L', 'CI': 'L'}}),
    ('S7 EIO on the reserved docs/N',                    {'pathconf': 1, 'lstat': [E(N, 'EIO')]}, {'parent': {'CS': 'A', 'CI': 'K'}, 'repaired': {'CS': 'L', 'CI': 'L'}}),
    ('N6 EIO on docs/F itself, NATIVE query left',       {'lstat': [E(UP, 'EIO'), E(UN, 'EIO')]}, {'parent': {'CS': 'A', 'CI': 'K'}, 'repaired': {'CS': 'L', 'CI': 'L'}}),
    ('N7 EIO on the reserved docs/N, NATIVE query left', {'lstat': [E(N, 'EIO')]}, {'parent': {'CS': 'A', 'CI': 'K'}, 'repaired': {'CS': 'L', 'CI': 'L'}}),
    ('N0 no fault at all, NATIVE query left',            {}, {'parent': {'CS': 'A', 'CI': 'K'}, 'repaired': {'CS': 'A', 'CI': 'K'}}),
]
print('mode established independently (a file Probe outside docs/, looked up as probe): %s' % mode)
print('every fault below is SIMULATED by the python3 shim; the guard program text is the version\'s own, unchanged')
bad = runs = 0
for label, spec, expect in scenarios:
    for version, script in (('parent', parent), ('repaired', repaired)):
        for dname, dest in (('upper', UP), ('unrelated', UN)):
            rep = os.path.join(mnt, 'rep')
            if os.path.exists(rep): shutil.rmtree(rep)
            os.makedirs(os.path.join(rep, 'scripts')); os.makedirs(os.path.join(rep, 'docs', 'ordinary_parent'))
            shutil.copyfile(script, os.path.join(rep, 'scripts', 'verify_parity.sh'))
            for f in (log, trace):
                if os.path.exists(f): os.remove(f)
            before = tree(rep)
            r = subprocess.run(['sh', os.path.join(rep, 'scripts', 'verify_parity.sh')], capture_output=True, text=True, cwd=mnt,
                               env=dict(env, EVIDENCE=dest, MY_FAULT_SPEC=json.dumps(spec), MY_FAULT_ROOT=os.path.realpath(rep), MY_FAULT_TRACE=trace))
            calls = open(log).read().splitlines() if os.path.exists(log) else []
            tools = [c for c in calls if not c.startswith('python3 ')]
            after = tree(rep)
            refused = r.returncode == 2 and not tools and after == before and calls == ['python3 -']
            accepted = (r.returncode == 1 and tools == ['lean --version', 'lake --version', 'lake build']
                        and os.path.isfile(os.path.join(rep, dest, 'toolchain.txt')))
            obs = ('U' if 'could not be established' in r.stderr else 'L' if ('the lookup of docs/' in r.stderr and ' failed (' in r.stderr) else 'K' if 'name equivalence' in r.stderr else 'R?') if refused else 'A' if accepted else '?'
            exp = expect[version][mode] if dname == 'upper' else 'A'
            ok = obs == exp; bad += not ok; runs += 1
            raised = [l for l in (open(trace).read().splitlines() if os.path.exists(trace) else []) if 'RAISED' in l]
            print('%-52s %-8s %-9s exit %d -> %-2s (expected %-2s) %s | raised: %s' % (label, version, dname, r.returncode, obs, exp,
                  'ok' if ok else 'MISMATCH', '; '.join(raised) or 'none'))
            if not ok or (version == 'repaired' and dname == 'upper' and label.startswith(('S1', 'S6', 'S7', 'N6', 'N7'))):
                for line in r.stderr.strip().splitlines(): print('      stderr: %s' % line.replace(mnt, '<mount>')[:520])
print('runs: %d | mismatches: %d' % (runs, bad))
