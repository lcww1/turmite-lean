#!/usr/bin/env python3
"""Orchestrator's own spot check of the destination guard on a mounted disposable image (independent of the
subagent's harness). Usage: python3 -I my_guard_spot.py <mountpoint> <parent script> <repaired script>
For each version (parent, repaired), docs/ state (empty, digit) and case, the replica <mountpoint>/rep is rebuilt,
docs/ is listed, and `sh scripts/verify_parity.sh` runs with EVIDENCE set and lean/lake shims first on PATH (the shims
log each call outside docs/; `lake build` exits 1, so an accepted run stops right after toolchain.txt)."""
import os, shutil, subprocess, sys
mnt, parent, repaired = sys.argv[1:4]
assert os.path.ismount(mnt) and '/scratchpad/kie_fsprobe/' in mnt, mnt
mc = os.path.join(mnt, 'modecheck'); os.makedirs(mc, exist_ok=True)
open(os.path.join(mc, 'Probe'), 'w').close()
mode = 'CI' if os.path.exists(os.path.join(mc, 'probe')) else 'CS'
shims = os.path.join(mnt, 'shims'); os.makedirs(shims, exist_ok=True); log = os.path.join(mnt, 'shim_calls.txt')
for tool in ('lean', 'lake'):
    p = os.path.join(shims, tool)
    open(p, 'w').write('#!/bin/sh\necho "%s $*" >> "%s"\nif [ "$1" = --version ]; then echo "%s (shim)"; exit 0; fi\nexit 1\n' % (tool, log, tool))
    os.chmod(p, 0o755)
env = dict(os.environ, PATH=shims + os.pathsep + os.environ['PATH'])
def tree(root):
    out = []
    for d, ds, fs in os.walk(root):
        for n in ds + fs: out.append(os.path.relpath(os.path.join(d, n), root))
    return sorted(out)
cases = [('exact-root', 'docs/m6_collision_paper_scratch_archive', 'R', 'R'),
         ('exact-child', 'docs/m6_collision_paper_scratch_archive/child', 'R', 'R'),
         ('upper-root', 'docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE', 'A', 'R'),
         ('upper-child', 'docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE/child', 'A', 'R'),
         ('unrelated', 'docs/my_unrelated_fresh_destination', 'A', 'A')]
print('mode established independently (a file Probe outside docs/, looked up as probe): %s' % mode)
bad = 0
for version, script in (('parent', parent), ('repaired', repaired)):
    for state in ('empty', 'digit'):
        for label, dest, cs, ci in cases:
            rep = os.path.join(mnt, 'rep')
            if os.path.exists(rep): shutil.rmtree(rep)
            os.makedirs(os.path.join(rep, 'scripts')); os.makedirs(os.path.join(rep, 'docs'))
            if state == 'digit': os.makedirs(os.path.join(rep, 'docs', '20261128'))
            shutil.copyfile(script, os.path.join(rep, 'scripts', 'verify_parity.sh'))
            if os.path.exists(log): os.remove(log)
            listing = sorted(os.listdir(os.path.join(rep, 'docs'))); before = tree(rep)
            r = subprocess.run(['sh', os.path.join(rep, 'scripts', 'verify_parity.sh')], env=dict(env, EVIDENCE=dest),
                               capture_output=True, text=True, cwd=mnt)
            calls = open(log).read().splitlines() if os.path.exists(log) else []
            after = tree(rep); new = [p for p in after if p not in before]
            obs = 'R' if (r.returncode == 2 and not calls and after == before) else \
                  'A' if (r.returncode == 1 and calls == ['lean --version', 'lake --version', 'lake build']
                          and os.path.isfile(os.path.join(rep, dest, 'toolchain.txt'))) else '?'
            exp = (cs if mode == 'CS' else ci) if version == 'repaired' else ('R' if label != 'unrelated' else 'A')
            ok = obs == exp; bad += not ok
            why = (r.stderr.strip().splitlines() or [''])[-1]
            mark = 'case mode could not be established' if 'could not be established' in r.stderr else ('name equivalence' if 'name equivalence' in r.stderr else ('historical' if 'historical evidence archive' in r.stderr else ''))
            print('%-8s %-5s docs=%-12s %-11s exit %d calls %d new %s -> %s (expected %s) %s %s' % (
                version, state, listing, label, r.returncode, len(calls), new, obs, exp, 'ok' if ok else 'MISMATCH', mark))
print('mismatches: %d' % bad)
