#!/usr/bin/env python3
"""Orchestrator (plateau terminal sliding): checks that bind the focused nanoda audit to the final sources and to the
verifier's own audit. Reads only; writes nothing. Run after the verifier's run of record.

usage: python3 -I extra_checks_pts.py
1. The export roots (coverage/focused-roots.txt) against the names in the verifier's
   plateau_terminal_sliding_kernel_axiom_audit.txt (the defining-module audit): equal as sets.
2. Every root is a record of the export, with the kind Lean reported and a body where it has one.
3. The inventory's non-safe constants (compiler helpers): listed, none expected.
4. Every snapshot file equals the working-tree file now (sha256), and which snapshot files are untracked at HEAD.
5. The export's sha256 and size; the four new modules' sha256 in the snapshot and in the working tree.
No file content is displayed; closed Replay modules are hashed by name, never opened for display."""
import hashlib, json, pathlib, re, subprocess

REPO = pathlib.Path('/Users/liamwelsh/Claude/turmite-lean')
SP = pathlib.Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
W = SP / 'pts_nanoda'
AUDIT = REPO / 'docs/m2_plateau_terminal_sliding_evidence/plateau_terminal_sliding_kernel_axiom_audit.txt'


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


roots = [l for l in (W / 'coverage/focused-roots.txt').read_text().splitlines() if l]
audit_names = []
for line in AUDIT.read_text().splitlines():
    m = re.match(r"^'([^ ]+)' (does not depend on any axioms|depends on axioms: \[.*\])$", line)
    assert m, line
    audit_names.append(m.group(1))
assert len(audit_names) == len(set(audit_names)) and len(roots) == len(set(roots))
print('export roots: %d | names in the verifier\'s plateau_terminal_sliding_kernel_axiom_audit.txt: %d | equal sets: %s' % (
    len(roots), len(audit_names), set(roots) == set(audit_names)))
print('only in the roots: %s | only in the verifier list: %s' % (sorted(set(roots) - set(audit_names)), sorted(set(audit_names) - set(roots))))
inv = [json.loads(l) for l in (W / 'coverage/source-declarations.ndjson').read_text().splitlines()]
print('inventory rows (constants defined by the new modules): %d | safe %d | not safe %d: %s' % (
    len(inv), sum(1 for r in inv if r[3] == 'safe'), sum(1 for r in inv if r[3] != 'safe'), [r[0] for r in inv if r[3] != 'safe']))
print('inventory names = export roots: %s | inventory names = verifier audit names: %s' % (
    {r[0] for r in inv if r[3] == 'safe'} == set(roots), {r[0] for r in inv} == set(audit_names)))
recs = {}
for l in (W / 'coverage/focused-records.ndjson').read_text().splitlines():
    d = json.loads(l)
    recs[d['name']] = d
kind = {r[0]: r[2] for r in inv}
present = [n for n in roots if n in recs]
print('roots present as export records: %d of %d | kinds agree: %s | every theorem and definition root has a body: %s' % (
    len(present), len(roots), all(recs[n]['kind'] == kind[n] for n in present),
    all(recs[n]['has_value'] for n in present if recs[n]['kind'] in ('thm', 'def', 'opaque'))))
rows = [l.split('  ', 1) for l in (W / 'manifests/snapshot.sha256').read_text().splitlines()]
same = [rel for digest, rel in rows if (REPO / rel).is_file() and sha(REPO / rel) == digest]
print('snapshot files: %d | equal to the working-tree file now: %d' % (len(rows), len(same)))
tracked = set(subprocess.run(['git', '-C', str(REPO), 'ls-files', 'TurmiteLean'], capture_output=True, text=True, check=True).stdout.split('\n'))
untracked = sorted(rel for _, rel in rows if rel not in tracked)
print('snapshot files not tracked at HEAD (the new modules): %s' % untracked)
changed = subprocess.run(['git', '-C', str(REPO), 'diff', '--name-only', 'HEAD', '--', 'TurmiteLean'], capture_output=True, text=True, check=True).stdout.split()
print('tracked files under TurmiteLean that differ from HEAD: %d %s' % (len(changed), changed))
for digest, rel in rows:
    if rel in untracked:
        print('   %s  %s' % (digest, rel))
exp = W / 'exports/focused.ndjson'
print('export: %d bytes, sha256 %s' % (exp.stat().st_size, sha(exp)))
print('nanoda stdout: %s' % (W / 'logs/focused-check.stdout').read_text().strip())
