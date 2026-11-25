"""Second refusal rehearsal (continuation brief of Phase A2, step R3) of the FINAL scripts/verify_parity.sh on the
same scratch replica as the first rehearsal (never on the repository). Same 93 cases as rehearse.py, whose logic this
script repeats with three adaptations to the replica's state after the first rehearsal: (1) the shims of the first
rehearsal are reused (their text is asserted, not rewritten); (2) the fixtures of the first rehearsal (existing_dir,
existing_file.txt, the dangling existing_symlink and the two archive aliases) are reused (asserted, not recreated);
(3) the directory that the first rehearsal's control created in the REPLICA, docs/m2_growth_clock_integration_evidence,
is moved (inside the replica, nothing deleted) to <replica>/rehearsal_run1_control_destination before the docs-tree
snapshot, so that the control can again meet an absent destination. The final verifier was copied into the replica
before this script ran; that copy is asserted equal to the repository's file. lake and lean stay shimmed to fail
loudly. Cases: EVIDENCE unset (1); each of the two newly protected archives as plain path, trailing slash, dot path,
absolute path, symlink alias under docs, descendant through the alias, direct descendant (14); each of the 72 earlier
entries (72); an existing directory, an existing file, an existing dangling symlink, a path outside docs/, docs itself
(5) -- 92 refusals; then the control: 93 in all. Writes <scratch>/refusal_rehearsal_log.txt.
Usage: python3 -I rehearse_2.py <scratch dir>"""
import os, subprocess, sys, hashlib, re
S = sys.argv[1]
REPO = '/Users/liamwelsh/Claude/turmite-lean'
REP = os.path.join(S, 'replicas', 'rehearsal')
SHIM = os.path.join(S, 'shimbin')
NEWARCH = [('docs/m6_stage13_reachability_exclusion_evidence', 'alias_reach13', 'stage-13 reachability exclusion'),
           ('docs/m6_nanoda_audit_record_evidence', 'alias_nanoda', 'nanoda audit record')]
GENUINE = 'docs/m2_growth_clock_integration_evidence'
assert os.path.isdir(REP), 'replica missing'
for tool in ('lake', 'lean'):
    path = os.path.join(SHIM, tool)
    expected = '#!/bin/sh\necho "SHIM: %s was called -- a build was attempted" >&2\nexit 1\n' % tool
    assert open(path).read() == expected and os.access(path, os.X_OK), ('shim changed', tool)
print('shims of the first rehearsal reused unchanged: %s' % SHIM)
docs = os.path.join(REP, 'docs')
assert not any(n.startswith('postrelease_') for n in os.listdir(docs)), 'postrelease material in replica'
assert not os.path.lexists(os.path.join(REP, 'backups')) and not os.path.lexists(os.path.join(REP, '.git'))
assert not os.path.lexists(os.path.join(REP, '.lake'))
par = os.listdir(os.path.join(REP, 'TurmiteLean', 'Parity'))
assert not any('Replay' in n for n in par), 'a closed module was copied'
print('replica: no .git, .lake, backups/, docs/postrelease_*, and no *Replay* name under TurmiteLean/Parity (%d names)' % len(par))
hw = sorted(os.listdir(os.path.join(REP, 'TurmiteLean', 'Highways')))
sh = sorted(os.listdir(os.path.join(REP, 'scripts', 'highways')))
assert len(hw) == 9 and sh == ['KernelAudit.lean', 'TheoremStatements.lean', 'generate_highways_statement_checks.py']
for d in ('TurmiteLean/Highways', 'scripts/highways'):
    for n in os.listdir(os.path.join(REP, d)):
        assert open(os.path.join(REP, d, n), 'rb').read() == open(os.path.join(REPO, d, n), 'rb').read(), (d, n)
print('replica: TurmiteLean/Highways (9 files) and scripts/highways (3 files) equal to the repository files')
# fixtures of the first rehearsal, reused
assert os.path.isdir(os.path.join(docs, 'existing_dir')) and not os.path.islink(os.path.join(docs, 'existing_dir'))
assert open(os.path.join(docs, 'existing_file.txt')).read() == 'fixture\n'
assert os.path.islink(os.path.join(docs, 'existing_symlink')) and os.readlink(os.path.join(docs, 'existing_symlink')) == 'missing_target'
assert not os.path.exists(os.path.join(docs, 'existing_symlink')) and not os.path.lexists(os.path.join(docs, 'missing_target'))
for arch, alias, _ in NEWARCH:
    assert os.path.islink(os.path.join(docs, alias)) and os.readlink(os.path.join(docs, alias)) == os.path.basename(arch)
    assert os.path.isdir(os.path.join(docs, alias)), alias
print('fixtures of the first rehearsal reused: existing_dir, existing_file.txt, existing_symlink (dangling), '
      'alias_reach13, alias_nanoda')
# the first rehearsal's control destination, moved aside inside the replica
first_control = os.path.join(REP, GENUINE)
aside = os.path.join(REP, 'rehearsal_run1_control_destination')
assert os.path.isdir(first_control) and not os.path.lexists(aside)
print('first rehearsal control destination in the replica contains: %s' % sorted(os.listdir(first_control)))
os.rename(first_control, aside)
assert not os.path.lexists(first_control) and os.path.isdir(aside)
print('moved inside the replica: %s -> %s' % (GENUINE, os.path.relpath(aside, REP)))
links = [os.path.join(dp, n) for dp, dn, fn in os.walk(REP, followlinks=False) for n in dn + fn
         if os.path.islink(os.path.join(dp, n))]
into_repo = [l for l in links if os.path.realpath(l) == REPO or os.path.realpath(l).startswith(REPO + os.sep)]
print('symbolic links in the replica (the first rehearsal\'s three fixtures included): %d; resolving into the repository: %d'
      % (len(links), len(into_repo)))
assert not into_repo, ('a replica link resolves into the repository', into_repo[:5])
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
print('replica verifier sha256: %s' % hashlib.sha256(script.encode('utf-8')).hexdigest())
historical = re.findall(r"'([^']+)'", re.search(r"historical = \[(.*?)\]", script, re.S).group(1))
assert len(historical) == 74 and historical[-2:] == [a for a, _, _ in NEWARCH], historical[-2:]
earlier = historical[:72]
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
assert len(cases) == 92, len(cases)
def run(ev):
    env = dict(os.environ); env['PATH'] = SHIM + os.pathsep + env['PATH']
    env.pop('EVIDENCE', None)
    if ev is not None: env['EVIDENCE'] = ev
    r = subprocess.run(['sh', 'scripts/verify_parity.sh'], cwd=REP, env=env, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr
log = ['second rehearsal (final verifier, sha256 %s), on the replica of the first rehearsal'
       % hashlib.sha256(script.encode('utf-8')).hexdigest()]
ok_ref = 0; bad = 0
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
log.append(f'total: {total_ok} ok, {93 - total_ok} failed')
text = '\n'.join(log) + '\n'
open(os.path.join(S, 'refusal_rehearsal_log.txt'), 'w').write(text)
print(text)
sys.exit(0 if (bad == 0 and same and total_ok == 93) else 1)
