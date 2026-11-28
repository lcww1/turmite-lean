"""Refusal rehearsal of the edited scripts/verify_parity.sh on a scratch replica (never on the repository),
m2-plateau-terminal-sliding milestone (Phase 2 brief, step 3). Adapted from the previous milestone's
docs/m2_plateau_first_single_pass_evidence/rehearse.py (a read-only model): the historical list now has 80 entries, the
newly protected archive is docs/m2_plateau_first_single_pass_evidence, and the genuine destination is
docs/m2_plateau_terminal_sliding_evidence. The replica was created BEFORE this script by ONE `rsync -a` (a local copy;
without .git, .lake, backups/, docs/postrelease_* and the six closed Replay modules, excluded by name) at
<scratch>/replicas/rehearsal; it is a COPY, never a link into the repository, and it carries the NEW verifier,
TurmiteLean/Highways/PlateauTerminalSliding/ and scripts/plateau_terminal_sliding/. lake and lean are shimmed to fail
loudly, so any build attempt is visible. Cases: EVIDENCE unset (1); the newly protected archive as plain path, trailing
slash, dot path, absolute path, symlink alias under docs, descendant through the alias, direct descendant (7); each of
the earlier entries of the list (counted from the replica's verifier); an existing directory, an existing file, an
existing dangling symlink, a path outside docs/, docs itself (5); then the control (the genuine destination passes the
guard and the shim stops the build). The counts are printed from the cases built here. The docs-tree snapshot hashes
every file of the REPLICA's docs/ (copies; contents not displayed) and prints only the combined digest; the link check
lists names under the replica without reading any file. This script starts processes: `sh scripts/verify_parity.sh`
in the replica, once per case, with the REPLICA as working directory (the one place where a process of this milestone
has another working directory than the repository), as the brief's step 3 requires.
Usage: python3 -I rehearse.py <scratch dir>"""
import os, subprocess, sys, hashlib, re
S = sys.argv[1]
REPO = '/Users/liamwelsh/Claude/turmite-lean'
REP = os.path.join(S, 'replicas', 'rehearsal')
SHIM = os.path.join(S, 'shimbin')
NEWARCH = [('docs/m2_plateau_first_single_pass_evidence', 'alias_pfsp', 'plateau first single pass')]
GENUINE = 'docs/m2_plateau_terminal_sliding_evidence'
assert os.path.isdir(REP), 'replica missing'
assert not os.path.lexists(SHIM), 'shim dir exists already'
assert not os.path.lexists(os.path.join(S, 'refusal_rehearsal_log.txt')), 'log exists already'
os.makedirs(SHIM)
for tool in ('lake', 'lean'):
    path = os.path.join(SHIM, tool)
    with open(path, 'w') as f:
        f.write('#!/bin/sh\necho "SHIM: %s was called -- a build was attempted" >&2\nexit 1\n' % tool)
    os.chmod(path, 0o755)
docs = os.path.join(REP, 'docs')
assert not any(n.startswith('postrelease_') for n in os.listdir(docs)), 'postrelease material in replica'
assert not os.path.lexists(os.path.join(REP, 'backups')) and not os.path.lexists(os.path.join(REP, '.git'))
assert not os.path.lexists(os.path.join(REP, '.lake'))
par = os.listdir(os.path.join(REP, 'TurmiteLean', 'Parity'))
assert not any('Replay' in n for n in par), 'a closed module was copied'
print('replica: no .git, .lake, backups/, docs/postrelease_*, and no *Replay* name under TurmiteLean/Parity (%d names)' % len(par))
hw = sorted(os.listdir(os.path.join(REP, 'TurmiteLean', 'Highways')))
pts = sorted(os.listdir(os.path.join(REP, 'TurmiteLean', 'Highways', 'PlateauTerminalSliding')))
sts = sorted(os.listdir(os.path.join(REP, 'scripts', 'plateau_terminal_sliding')))
print('replica: TurmiteLean/Highways %s; .../PlateauTerminalSliding %s; scripts/plateau_terminal_sliding %s' % (hw, pts, sts))
assert len([n for n in hw if n.endswith('.lean')]) == 9
assert all(d in hw for d in ('Plateau', 'PlateauSeparation', 'PlateauFirstContact', 'PlateauTerminalSliding'))
assert pts == ['ShiftedData.lean', 'Slide.lean', 'Terminal.lean', 'Witnesses.lean']
assert sts == ['KernelAudit.lean', 'TheoremStatements.lean', 'generate_plateau_terminal_sliding_statement_checks.py']
for rel in (['TurmiteLean/Highways/PlateauTerminalSliding/' + n for n in pts]
            + ['scripts/plateau_terminal_sliding/' + n for n in sts] + ['scripts/verify_parity.sh']):
    assert open(os.path.join(REP, rel), 'rb').read() == open(os.path.join(REPO, rel), 'rb').read(), rel
print('replica: the four modules, the three scripts/plateau_terminal_sliding files and scripts/verify_parity.sh are '
      'byte-identical to the repository')
links = [os.path.join(dp, n) for dp, dn, fn in os.walk(REP, followlinks=False) for n in dn + fn
         if os.path.islink(os.path.join(dp, n))]
into_repo = [l for l in links if os.path.realpath(l) == REPO or os.path.realpath(l).startswith(REPO + os.sep)]
print('symbolic links in the replica before the fixtures: %d; resolving into the repository: %d' % (len(links), len(into_repo)))
assert not into_repo, ('a replica link resolves into the repository', into_repo[:5])
assert all(os.path.isdir(os.path.join(REP, a)) for a, _, _ in NEWARCH), 'newly protected archive missing in the replica'
os.makedirs(os.path.join(docs, 'existing_dir'))
with open(os.path.join(docs, 'existing_file.txt'), 'w') as f: f.write('fixture\n')
os.symlink('missing_target', os.path.join(docs, 'existing_symlink'))
for arch, alias, _ in NEWARCH:
    os.symlink(os.path.basename(arch), os.path.join(docs, alias))
    assert os.path.isdir(os.path.join(docs, alias)), alias
assert not os.path.lexists(os.path.join(docs, 'missing_target'))
assert os.path.islink(os.path.join(docs, 'existing_symlink')) and not os.path.exists(os.path.join(docs, 'existing_symlink'))
def snapshot():
    h = hashlib.sha256()
    for dirpath, dirnames, filenames in os.walk(docs, followlinks=False):
        dirnames.sort()
        for name in sorted(dirnames + filenames):
            p = os.path.join(dirpath, name); rel = os.path.relpath(p, REP)
            if os.path.islink(p): h.update(f'L {rel} -> {os.readlink(p)}\n'.encode())
            elif os.path.isdir(p): h.update(f'D {rel}\n'.encode())
            else:
                with open(p, 'rb') as f: h.update(f'F {rel} '.encode() + hashlib.sha256(f.read()).hexdigest().encode() + b'\n')
    return h.hexdigest()
script = open(os.path.join(REP, 'scripts/verify_parity.sh')).read()
assert script == open(os.path.join(REPO, 'scripts/verify_parity.sh')).read(), 'replica script differs'
historical = re.findall(r"'([^']+)'", re.search(r"historical = \[(.*?)\]", script, re.S).group(1))
assert len(historical) == 80 and historical[-1:] == [a for a, _, _ in NEWARCH], historical[-2:]
earlier = historical[:79]
cases = [('EVIDENCE unset', None)]
for arch, alias, label in NEWARCH:
    base = os.path.basename(arch)
    cases += [(f'new archive ({label}), plain', arch),
              (f'new archive ({label}), trailing slash', arch + '/'),
              (f'new archive ({label}), dot path', 'docs/./' + base),
              (f'new archive ({label}), absolute path', os.path.join(REP, arch)),
              (f'new archive ({label}), symlink alias docs/{alias}', 'docs/' + alias),
              (f'new archive ({label}), descendant through the symlink alias', 'docs/' + alias + '/sub'),
              (f'new archive ({label}), descendant', arch + '/sub')]
cases += [(f'earlier archive {a}', a) for a in earlier]
cases += [('existing directory docs/existing_dir', 'docs/existing_dir'),
          ('existing file docs/existing_file.txt', 'docs/existing_file.txt'),
          ('existing symlink docs/existing_symlink (dangling)', 'docs/existing_symlink'),
          ('outside docs (scripts/evidence_x)', 'scripts/evidence_x'),
          ('docs itself', 'docs')]
counts = (1, 7 * len(NEWARCH), len(earlier), 5)
assert len(cases) == sum(counts), (len(cases), counts)
print('cases: %d (EVIDENCE unset %d, newly protected archive %d, earlier entries %d, fixtures and limits %d), '
      'then the control' % ((len(cases),) + counts))
def run(ev):
    env = dict(os.environ); env['PATH'] = SHIM + os.pathsep + env['PATH']
    env.pop('EVIDENCE', None)
    if ev is not None: env['EVIDENCE'] = ev
    r = subprocess.run(['sh', 'scripts/verify_parity.sh'], cwd=REP, env=env, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr
log = []; ok_ref = 0; bad = 0
log.append('working directory of every verifier process below: the replica ' + REP)
log.append('cases: %d refusals (EVIDENCE unset %d, newly protected archive %d, earlier entries %d, fixtures and '
           'limits %d), then the control' % ((len(cases),) + counts))
before = snapshot()
log.append(f'replica docs-tree snapshot before the refusals: {before}')
for label, ev in cases:
    code, out = run(ev)
    good = code == 2 and 'Nothing was built or written' in out and 'SHIM:' not in out
    log.append(f'{"ok  " if good else "FAIL"} [exit {code}] {label}')
    if good: ok_ref += 1
    else: bad += 1; log.append('     output: ' + out.replace('\n', ' | ')[:400])
after = snapshot()
same = before == after
log.append(f'docs tree of the replica unchanged across all refusals (snapshot after {after})' if same
           else f'DOCS TREE CHANGED: {before} -> {after}')
log.append(f'refusals: {ok_ref} ok, {bad} failed')
assert not os.path.lexists(os.path.join(REP, GENUINE))
code, out = run(GENUINE)
good = code == 1 and 'SHIM: lean was called' in out and 'Nothing was built or written' not in out
log.append(f'{"ok  " if good else "FAIL"} [exit {code}] control: the genuine destination passes the guard; the shim then stops the build')
created = os.path.isdir(os.path.join(REP, GENUINE)); in_repo = os.path.lexists(os.path.join(REPO, GENUINE))
log.append(f'control: directory created in the replica only (as designed): created in replica {created}, present in repository {in_repo}')
total_ok = ok_ref + (1 if good and created and not in_repo else 0)
log.append(f'total: {total_ok} ok, {len(cases) + 1 - total_ok} failed (of {len(cases) + 1})')
text = '\n'.join(log) + '\n'
open(os.path.join(S, 'refusal_rehearsal_log.txt'), 'x').write(text)
print(text)
sys.exit(0 if (bad == 0 and same and total_ok == len(cases) + 1) else 1)
