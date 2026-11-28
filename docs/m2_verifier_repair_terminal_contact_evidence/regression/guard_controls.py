"""guard_controls.py -- regression controls for the evidence-destination guard of scripts/verify_parity.sh
(M2 verifier-repair milestone, Phase 1 steps 3-4; Phase 2 copy with g14-g16). Every case runs twice: against the BASELINE
script (the pre-fix record, reproducing the original failure) and against the script UNDER TEST, each time in a
disposable stand-in replica.
Phase 2: Phase 1's informational cases x08u-root / x08u-child are now the expectations g14-root / g14-child (a reserved
name whose stand-in is removed, in another letter case: baseline A, repaired R, the refusal naming the reserved name);
new are g15 (an existing reserved root in another letter case: refused as existing by both, same standard error) and g16
(a fresh name that extends a reserved name in another letter case without a separator: accepted by both). The cases run
only on a case-insensitive volume (g14, g15) are skipped otherwise; g16 runs everywhere.

Usage:
  python3 -I guard_controls.py WORKDIR --repo REPO --baseline BASELINE_SH --under-test SCRIPT_SH

WORKDIR must not exist yet or be an empty directory; this script writes ONLY beneath it:
  WORKDIR/replica/    the replica. It is DELETED AND REBUILT FROM SCRATCH before every case and before every lifecycle
                      sequence (deliberately exempt from the no-overwrite rule: it is a fixture, not a result).
  WORKDIR/shims/      `lean` and `lake` shims: each appends its invocation to the run's own shim log; `--version` prints a
                      stub line and exits 0; `lake build` exits 97; anything else exits 96. No real toolchain is started.
  WORKDIR/shimlogs/   one shim log per verifier run (created empty before the run, never reused).
  WORKDIR/home/       an empty HOME for the verifier processes.
  WORKDIR/guard_controls_log.txt, WORKDIR/guard_controls_results.json   (opened with mode 'x').
The replica holds scripts/verify_parity.sh (the version of the run) and a docs/ of STAND-INS made here -- never a copy
of the real docs/: one small directory per reserved name of the script's own list (80; toolchain.txt in every other
one, never in docs/m6_collision_paper_scratch_archive), the archive of HEAD docs/m2_plateau_terminal_sliding_evidence
(toolchain.txt, process/, dummy files), two unlisted archives without toolchain.txt, an ordinary parent, an
ordinary-named directory holding toolchain.txt (docs/earlier_run), and the symlink fixtures. Every link resolves inside
the replica (asserted). Each verifier process: `sh scripts/verify_parity.sh` with the REPLICA as working directory and
PATH = shims : the directory of this python3 : /usr/bin : /bin (asserted to hold no lean/lake).
An ACCEPTED run = exit 97, the destination directory created holding toolchain.txt, shim log not empty.
A REFUSED run = exit 2, the refusal on standard error (two lines; three for an unset/empty EVIDENCE, whose message the
script prints from the shell), empty standard output, EMPTY shim log, and the replica's whole tree (names, types,
sizes, link targets, file hashes) identical before and after.
The repository is only read: `git -C REPO --no-optional-locks status --porcelain` before and after the matrix,
asserted equal. Exit status 0 iff every expectation of the brief's cases is met (informational cases are reported
separately and do not affect it).
"""
import argparse, hashlib, json, os, re, shutil, stat, subprocess, sys, time

ap = argparse.ArgumentParser()
ap.add_argument('workdir')
ap.add_argument('--repo', required=True)
ap.add_argument('--baseline', required=True)
ap.add_argument('--under-test', required=True)
args = ap.parse_args()

W = os.path.realpath(os.path.abspath(args.workdir))
REPO = os.path.realpath(args.repo)
if os.path.lexists(W):
    assert os.path.isdir(W) and not os.listdir(W), 'WORKDIR must be an empty directory'
else:
    os.makedirs(W)
assert W != REPO and not W.startswith(REPO + os.sep), 'WORKDIR lies inside the repository'
REP = os.path.join(W, 'replica')
SHIMS = os.path.join(W, 'shims')
SHIMLOGS = os.path.join(W, 'shimlogs')
HOME = os.path.join(W, 'home')
for d in (SHIMS, SHIMLOGS, HOME):
    os.makedirs(d)
VERSIONS = {'baseline': open(args.baseline, 'rb').read(), 'repaired': open(args.under_test, 'rb').read()}
LOG = []


def say(line='', console=True):
    LOG.append(line)
    if console:
        print(line, flush=True)


def git_status():
    r = subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'status', '--porcelain'],
                       capture_output=True, text=True, check=True)
    return r.stdout


def historical_of(text):
    block = re.search(r"historical = \[(.*?)\]", text, re.S).group(1)
    return re.findall(r"'([^']+)'", block)


H = historical_of(VERSIONS['baseline'].decode())
assert len(H) == 80 and len(set(H)) == 80, len(H)
assert historical_of(VERSIONS['repaired'].decode()) == H, 'the script under test changed the reserved list'
assert len({h.casefold() for h in H}) == 80
M2 = 'docs/m2_plateau_terminal_sliding_evidence'
M6 = 'docs/m6_collision_paper_scratch_archive'
PARITY = 'docs/parity_certificate_evidence'
REMOVED = 'docs/verification_path_check_evidence'
UNLISTED = ['docs/phase2_D1_evidence', 'docs/postrelease_adjacent_box_M3b_20261016T210252Z_evidence']
assert M2 not in H and M6 in H and PARITY in H and REMOVED in H and not any(u in H for u in UNLISTED)

SHIM = '''#!/bin/sh
# {tool} shim written by guard_controls.py: records every invocation; never starts a real toolchain.
if [ -z "${{VRC_SHIM_LOG:-}}" ]; then echo "SHIM {tool}: VRC_SHIM_LOG unset" >&2; exit 95; fi
printf '%s\\n' "{tool} $*" >> "$VRC_SHIM_LOG"
case " $* " in
  *" --version "*) echo "SHIM-STUB {tool} --version (no real toolchain was started)"; exit 0 ;;
esac
{extra}
echo "SHIM {tool}: unexpected invocation: $*" >&2
exit 96
'''
for tool, extra in (('lean', ''), ('lake', 'if [ "${1:-}" = build ]; then exit 97; fi')):
    p = os.path.join(SHIMS, tool)
    with open(p, 'x') as f:
        f.write(SHIM.format(tool=tool, extra=extra))
    os.chmod(p, 0o755)
PYDIR = os.path.dirname(sys.executable)
REST = os.pathsep.join([PYDIR, '/usr/bin', '/bin'])
PATH = SHIMS + os.pathsep + REST
assert shutil.which('lean', path=REST) is None and shutil.which('lake', path=REST) is None, 'lean/lake reachable'
assert shutil.which('python3', path=PATH) == os.path.join(PYDIR, 'python3'), shutil.which('python3', path=PATH)
assert shutil.which('lean', path=PATH) == os.path.join(SHIMS, 'lean')
assert shutil.which('lake', path=PATH) == os.path.join(SHIMS, 'lake')


def put(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'x') as f:
        f.write(text)


def build_replica(version, removed=False):
    assert REP.startswith(W + os.sep)
    if os.path.lexists(REP):
        shutil.rmtree(REP)
    os.makedirs(os.path.join(REP, 'scripts'))
    with open(os.path.join(REP, 'scripts', 'verify_parity.sh'), 'xb') as f:
        f.write(VERSIONS[version])
    docs = os.path.join(REP, 'docs')
    os.makedirs(docs)
    for i, name in enumerate(H):
        if removed and name == REMOVED:
            continue
        put(os.path.join(REP, name, 'standin.txt'), f'stand-in for {name} (reserved entry {i + 1} of 80)\n')
        if i % 2 == 0 and name != M6:
            put(os.path.join(REP, name, 'toolchain.txt'), 'stand-in toolchain record\n')
    m2 = os.path.join(REP, M2)
    put(os.path.join(m2, 'toolchain.txt'), 'stand-in toolchain record of the archive of HEAD\n')
    put(os.path.join(m2, 'kernel_axiom_audit.txt'), 'stand-in\n')
    put(os.path.join(m2, 'theorem_statements.txt'), 'stand-in\n')
    put(os.path.join(m2, 'process', 'note.txt'), 'stand-in process note\n')
    for name in UNLISTED:
        put(os.path.join(REP, name, 'standin.txt'), f'stand-in for the unlisted archive {name}\n')
    put(os.path.join(docs, 'ordinary_parent', 'unrelated.txt'), 'an unrelated file in an ordinary parent\n')
    put(os.path.join(docs, 'earlier_run', 'toolchain.txt'), 'toolchain record left by an earlier run\n')
    os.symlink('m2_plateau_terminal_sliding_evidence', os.path.join(docs, 'alias_to_archive'))
    os.symlink('m2_plateau_terminal_sliding_evidence/child', os.path.join(docs, 'dangling_to_child'))
    os.symlink('ordinary_parent', os.path.join(docs, 'existing_link'))
    os.symlink('nowhere_target', os.path.join(docs, 'dangling_link'))
    os.makedirs(os.path.join(REP, 'elsewhere'))
    os.symlink('../docs/m2_plateau_terminal_sliding_evidence', os.path.join(REP, 'elsewhere', 'to_archive'))


def sha256(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def snapshot():
    out = []
    for dp, dn, fn in os.walk(REP, followlinks=False):
        dn.sort()
        for n in sorted(dn + fn):
            p = os.path.join(dp, n)
            rel = os.path.relpath(p, REP)
            st = os.lstat(p)
            if stat.S_ISLNK(st.st_mode):
                out.append(('L', rel, os.readlink(p)))
            elif stat.S_ISDIR(st.st_mode):
                out.append(('D', rel))
            elif stat.S_ISREG(st.st_mode):
                out.append(('F', rel, st.st_size, sha256(p)))
            else:
                out.append(('?', rel))
    return sorted(set(out))


def links_resolve_inside():
    bad, count = [], 0
    for dp, dn, fn in os.walk(REP, followlinks=False):
        for n in dn + fn:
            p = os.path.join(dp, n)
            if os.path.islink(p):
                count += 1
                t = os.path.realpath(p)
                if not t.startswith(REP + os.sep) or t == REPO or t.startswith(REPO + os.sep):
                    bad.append((p, t))
    return count, bad


SEQ = [0]


def run(version, evidence, label):
    SEQ[0] += 1
    shim_log = os.path.join(SHIMLOGS, f'{SEQ[0]:04d}_{label}_{version}.txt')
    open(shim_log, 'x').close()
    env = {'PATH': PATH, 'HOME': HOME, 'VRC_SHIM_LOG': shim_log}
    if evidence is not None:
        env['EVIDENCE'] = evidence
    resolved = None
    if evidence:
        resolved = os.path.realpath(evidence if os.path.isabs(evidence) else os.path.join(REP, evidence))
    before = snapshot()
    r = subprocess.run(['sh', 'scripts/verify_parity.sh'], cwd=REP, env=env, capture_output=True, text=True,
                       timeout=120)
    after = snapshot()
    shim = open(shim_log).read()
    res = dict(seq=SEQ[0], version=version, label=label, evidence=evidence, code=r.returncode, stdout=r.stdout,
               stderr=r.stderr, shim_log=shim_log, shim_len=len(shim), shim_lines=shim.splitlines(),
               same=before == after, created=[e[1] + ('/' if e[0] == 'D' else '') for e in after if e not in before],
               vanished=[e[1] for e in before if e not in after], resolved=resolved,
               dest_dir=bool(resolved) and os.path.isdir(resolved),
               dest_toolchain=bool(resolved) and os.path.isfile(os.path.join(resolved, 'toolchain.txt')))
    err = r.stderr.splitlines()
    res['stderr1'] = err[0] if err else ''
    res['rules'] = sorted(set(re.findall(r'\b(R[123]) \(', res['stderr1'])))
    m = re.search(r'beneath the existing evidence archive (\S+) \(recognised by', res['stderr1'])
    res['archive'] = m.group(1) if m else None
    return res


def observed(res, lines):
    err = res['stderr'].splitlines()
    if (res['code'] == 2 and res['stdout'] == '' and len(err) == lines and err[0].startswith('verify_parity: refused: ')
            and err[-1] == 'Nothing was built or written.' and res['shim_len'] == 0 and res['same']
            and not res['created'] and not res['vanished']):
        return 'R'
    if (res['code'] == 97 and res['shim_len'] > 0 and res['dest_dir'] and res['dest_toolchain']
            and res['shim_lines'] == ['lean --version', 'lake --version', 'lake build']):
        return 'A'
    return '?'


def check(case, version, res):
    """Return (met, notes) for one run against the case's expectation for that version."""
    exp = case['expect'][version]
    obs = observed(res, case.get('lines', 2))
    notes = []
    met = obs == exp
    if exp == 'R' and obs == 'R' and version == 'repaired' and case.get('rules') is not None:
        want = case['rules']
        ok = set(res['rules']) == set(want) if case.get('rules_exact', True) else set(want) <= set(res['rules'])
        if not ok:
            met = False
            notes.append(f'rules {res["rules"]} != expected {sorted(want)}')
        if case.get('archive') and res['archive'] != case['archive']:
            met = False
            notes.append(f'archive {res["archive"]} != expected {case["archive"]}')
        if not res['stderr1'].endswith('these archives are preserved byte-for-byte'):
            met = False
            notes.append('first line does not end "these archives are preserved byte-for-byte"')
    if exp == 'R' and obs == 'R' and case.get('contains') and case['contains'] not in res['stderr1']:
        met = False
        notes.append(f'first line of standard error lacks {case["contains"]!r}')
    if exp == 'R' and obs == 'R' and version == 'repaired' and case.get('names'):
        if (f' {case["names"]} ' not in res['stderr1']
                or not res['stderr1'].endswith('these archives are preserved byte-for-byte')):
            met = False
            notes.append(f'the refusal does not name {case["names"]} or does not end '
                         '"these archives are preserved byte-for-byte"')
    return obs, met, notes


def fmt(res, obs):
    s = (f'#{res["seq"]:04d} {res["version"]:8s} EVIDENCE={res["evidence"]!r} exit={res["code"]} observed={obs} '
         f'shim-log={res["shim_len"]}B snapshot={"equal" if res["same"] else "CHANGED"}')
    if res['stderr1']:
        s += f'\n        stderr[0]: {res["stderr1"]}'
    if res['created']:
        s += f'\n        created: {", ".join(res["created"])}'
    if res['vanished']:
        s += f'\n        VANISHED: {", ".join(res["vanished"])}'
    return s


# ---------------------------------------------------------------------------------------------------------------
say('guard_controls.py -- ' + time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime()))
say(f'workdir {W}')
say(f'repository (read only by git status) {REPO}')
say(f'baseline script   {os.path.realpath(args.baseline)} sha256 {hashlib.sha256(VERSIONS["baseline"]).hexdigest()}')
say(f'script under test {os.path.realpath(args.under_test)} sha256 {hashlib.sha256(VERSIONS["repaired"]).hexdigest()}')
say(f'PATH of every verifier process: {PATH}')
say(f'python3 for the verifier: {shutil.which("python3", path=PATH)}; lean -> {shutil.which("lean", path=PATH)}; '
    f'lake -> {shutil.which("lake", path=PATH)}; lean/lake on PATH without the shims: none')
say(f'reserved list: {len(H)} entries, identical in both scripts; stand-in removed for the removal case: {REMOVED}')
status_before = git_status()
say(f'repository status before the matrix: {len(status_before.splitlines())} lines')

PRISTINE = {}


def fresh_replica(version, removed=False):
    """Rebuild the replica from scratch and show it equal to the first replica built for (version, removed)."""
    build_replica(version, removed)
    snap = snapshot()
    key = (version, removed)
    if key not in PRISTINE:
        PRISTINE[key] = snap
    assert snap == PRISTINE[key], f'rebuilt replica differs from the pristine snapshot for {key}'


fresh_replica('baseline')
pristine = PRISTINE[('baseline', False)]
nlinks, bad = links_resolve_inside()
assert not bad, bad
say(f'pristine replica: {len(pristine)} entries ({sum(1 for e in pristine if e[0] == "D")} directories, '
    f'{sum(1 for e in pristine if e[0] == "F")} files, {sum(1 for e in pristine if e[0] == "L")} symlinks); '
    f'{nlinks} symlinks, all resolving inside the replica, none into the repository')
upper = os.path.join(REP, 'docs', 'M2_PLATEAU_TERMINAL_SLIDING_EVIDENCE')
CASE_INSENSITIVE = os.path.isdir(upper) and os.path.samefile(upper, os.path.join(REP, M2))
say(f'case-insensitivity test in the replica: docs/M2_PLATEAU_TERMINAL_SLIDING_EVIDENCE '
    f'{"IS" if CASE_INSENSITIVE else "is NOT"} the same directory as {M2} -> the volume is '
    f'{"case-insensitive" if CASE_INSENSITIVE else "case-sensitive"}')
shutil.rmtree(REP)

REPABS = '@REP@'


def C(cid, group, evidence, base, rep, **kw):
    d = dict(id=cid, group=group, evidence=evidence, expect={'baseline': base, 'repaired': rep})
    d.update(kw)
    return d


R23 = ['R2', 'R3']
cases = [
    C('g01a', 'g01', None, 'R', 'R', lines=3, same_stderr=True),
    C('g01b', 'g01', '', 'R', 'R', lines=3, same_stderr=True),
    C('g02a', 'g02', M2, 'R', 'R', same_stderr=True),
    C('g02b', 'g02', M2 + '/', 'R', 'R', same_stderr=True),
    C('g02c', 'g02', 'docs/./m2_plateau_terminal_sliding_evidence', 'R', 'R', same_stderr=True),
    C('g02d', 'g02', REPABS + '/' + M2, 'R', 'R', same_stderr=True),
    C('g03', 'g03', M2 + '/child', 'A', 'R', rules=R23, archive=M2),
    C('g04', 'g04', M2 + '/a/b/c', 'A', 'R', rules=R23, archive=M2),
    C('g05', 'g05', M2 + '/process/new', 'A', 'R', rules=R23, archive=M2),
    C('g06a', 'g06', 'docs/alias_to_archive/child', 'A', 'R', rules=R23, archive=M2),
    C('g06b', 'g06', REPABS + '/elsewhere/to_archive/child', 'A', 'R', rules=R23, archive=M2),
    C('g06c', 'g06', 'docs/ordinary_parent/../m2_plateau_terminal_sliding_evidence/child', 'A', 'R', rules=R23, archive=M2),
    C('g06d', 'g06', 'docs/./m2_plateau_terminal_sliding_evidence/child', 'A', 'R', rules=R23, archive=M2),
    C('g06e', 'g06', M2 + '/process/../child', 'A', 'R', rules=R23, archive=M2),
    C('g06f', 'g06', 'docs/dangling_to_child', 'R', 'R', rules=R23, archive=M2,
      note='dangling symlink whose target is .../child: the brief allows "refused by both"'),
]
if CASE_INSENSITIVE:
    cases += [
        C('g07a', 'g07', 'docs/M2_PLATEAU_TERMINAL_SLIDING_EVIDENCE/child', 'A', 'R', rules=R23,
          archive='docs/M2_PLATEAU_TERMINAL_SLIDING_EVIDENCE'),
        C('g07b', 'g07', 'docs/PARITY_CERTIFICATE_EVIDENCE/child', 'A', 'R', rules=['R1'], rules_exact=False,
          archive='docs/PARITY_CERTIFICATE_EVIDENCE'),
        C('g07c', 'g07', 'docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE/child', 'A', 'R', rules=['R1'],
          archive='docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE'),
    ]
for name in H:
    cases.append(C('g08:' + name.split('/', 1)[1], 'g08-root', name, 'R', 'R', same_stderr=True))
for name in H:
    cases.append(C('g08:' + name.split('/', 1)[1] + '/child', 'g08-child', name + '/child', 'R', 'R', same_stderr=True))
cases += [
    C('g08r-root', 'g08-removed', REMOVED, 'R', 'R', removed=True, same_stderr=True),
    C('g08r-child', 'g08-removed', REMOVED + '/child', 'R', 'R', removed=True, same_stderr=True),
    C('g09a', 'g09', 'docs/phase2_D1_evidence/child', 'A', 'R', rules=['R2'], archive='docs/phase2_D1_evidence'),
    C('g09b', 'g09', UNLISTED[1] + '/x/y', 'A', 'R', rules=['R2'], archive=UNLISTED[1]),
    C('g10', 'g10', 'docs/earlier_run/child', 'A', 'R', rules=['R3'], archive='docs/earlier_run'),
    C('g11a', 'g11', 'outside_docs/x', 'R', 'R', same_stderr=True),
    C('g11b', 'g11', REPABS + '/outside_docs/x', 'R', 'R', same_stderr=True),
    C('g11c', 'g11', 'docs', 'R', 'R', same_stderr=True),
    C('g11d', 'g11', 'docs/..', 'R', 'R', same_stderr=True),
    C('g11e', 'g11', 'docs/ordinary_parent', 'R', 'R', same_stderr=True),
    C('g11f', 'g11', 'docs/ordinary_parent/unrelated.txt', 'R', 'R', same_stderr=True),
    C('g11g', 'g11', 'docs/existing_link', 'R', 'R', same_stderr=True),
    C('g11h', 'g11', 'docs/dangling_link', 'R', 'R', same_stderr=True),
    C('g12a', 'g12', 'docs/vrc_fresh_run_evidence', 'A', 'A'),
    C('g12b', 'g12', M2 + '_2', 'A', 'A'),
    C('g12c', 'g12', M2 + '2', 'A', 'A'),
    C('g12d', 'g12', 'docs/m2_plateau_terminal_sliding_evidenc', 'A', 'A'),
    C('g12e', 'g12', 'docs/m2_plateau_terminal_sliding', 'A', 'A'),
    C('g12f', 'g12', 'docs/ordinary_parent/new_run', 'A', 'A'),
    C('g12g', 'g12', 'docs/new_parent/new_child', 'A', 'A'),
]
informational = []
if CASE_INSENSITIVE:
    cases += [
        C('g14-root', 'g14', 'docs/VERIFICATION_PATH_CHECK_EVIDENCE', 'A', 'R', removed=True, names=REMOVED,
          note='a reserved name whose stand-in is REMOVED, in another letter case (Phase 1: x08u-root)'),
        C('g14-child', 'g14', 'docs/VERIFICATION_PATH_CHECK_EVIDENCE/child', 'A', 'R', removed=True, names=REMOVED,
          note='as above, a child (Phase 1: x08u-child)'),
        C('g15', 'g15', 'docs/PARITY_CERTIFICATE_EVIDENCE', 'R', 'R', same_stderr=True, contains='already exists',
          note='an EXISTING reserved root in another letter case: refused as existing by both versions'),
    ]
cases += [
    C('g16', 'g16', 'docs/PARITY_CERTIFICATE_EVIDENCE_2', 'A', 'A',
      note='a fresh name that contains a reserved name in another letter case as a proper prefix, without a separator'),
]
LIFECYCLE = [
    ('g13(i)', [('docs/lifecycle_one_evidence', 'A', 'A', None, None),
                ('docs/lifecycle_one_evidence', 'R', 'R', None, None),
                ('docs/lifecycle_one_evidence/child', 'A', 'R', R23, 'docs/lifecycle_one_evidence'),
                ('docs/lifecycle_one_evidence/a/b', 'A', 'R', R23, 'docs/lifecycle_one_evidence')]),
    ('g13(ii)', [('docs/lifecycle_two', 'A', 'A', None, None),
                 ('docs/lifecycle_two/child', 'A', 'R', ['R3'], 'docs/lifecycle_two')]),
    ('g13(iii)', [('docs/ordinary_parent/lifecycle_three_evidence', 'A', 'A', None, None),
                  ('docs/ordinary_parent/lifecycle_three_evidence/child', 'A', 'R', R23,
                   'docs/ordinary_parent/lifecycle_three_evidence'),
                  ('docs/ordinary_parent/another_run', 'A', 'A', None, None)]),
]

results = []
table = []
met_count = {'met': 0, 'not met': 0}
by_group = {}


def record(group, cid, evidence, per_version, met, notes, informational_case=False):
    key = 'informational' if informational_case else 'brief'
    g = by_group.setdefault((key, group), {'cases': 0, 'met': 0, 'not met': 0})
    g['cases'] += 1
    g['met' if met else 'not met'] += 1
    if not informational_case:
        met_count['met' if met else 'not met'] += 1
    cols = ' | '.join(f'{v} {o} (exit {r["code"]}{", " + ",".join(r["rules"]) if r["rules"] else ""})'
                      for v, (o, r) in per_version.items())
    table.append(f'{cid:62s} {"met" if met else "NOT MET":7s} {cols}' + (f'  [{"; ".join(notes)}]' if notes else ''))


say('')
say('=== per-run log (single cases; each run starts from a freshly rebuilt replica) ===')
for case in cases + informational:
    per_version, met, notes = {}, True, []
    ev = case['evidence'].replace(REPABS, REP) if case['evidence'] else case['evidence']
    for version in ('baseline', 'repaired'):
        fresh_replica(version, removed=case.get('removed', False))
        res = run(version, ev, case['id'].replace('/', '_').replace(':', '_'))
        obs, ok, n = check(case, version, res)
        per_version[version] = (obs, res)
        met = met and ok
        notes += [f'{version}: {x}' for x in n]
        say(f'[{case["id"]}] ' + fmt(res, obs) + ('' if ok else '   <-- expectation NOT met'), console=False)
        results.append(dict(case=case['id'], group=case['group'], **{k: v for k, v in res.items() if k != 'stdout'}))
    if case.get('same_stderr'):
        same = per_version['baseline'][1]['stderr'] == per_version['repaired'][1]['stderr']
        say(f'[{case["id"]}] standard error identical in both versions: {"yes" if same else "NO"}', console=False)
        if not same:
            met = False
            notes.append('standard error differs between the versions')
    if case.get('note'):
        say(f'[{case["id"]}] note: {case["note"]}', console=False)
    record(case['group'], case['id'], ev, per_version, met, notes, informational_case=case in informational)

say('')
say('=== lifecycle sequences (one replica per sequence and version; not rebuilt between the runs of a sequence) ===')
for seq_id, steps in LIFECYCLE:
    for version in ('baseline', 'repaired'):
        fresh_replica(version)
        for k, (ev, base, rep, rules, archive) in enumerate(steps, 1):
            case = C(f'{seq_id}.{k}', seq_id, ev, base, rep, rules=rules, archive=archive)
            res = run(version, ev, f'{seq_id}_{k}'.replace('(', '').replace(')', ''))
            obs, ok, n = check(case, version, res)
            say(f'[{seq_id}.{k}] ' + fmt(res, obs) + ('' if ok else '   <-- expectation NOT met'), console=False)
            results.append(dict(case=case['id'], group=seq_id, **{kk: vv for kk, vv in res.items() if kk != 'stdout'}))
            record(seq_id, f'{seq_id}.{k} [{version}] {ev}', ev, {version: (obs, res)}, ok, n)

shutil.rmtree(REP)
status_after = git_status()
say('')
say(f'repository status after the matrix: {len(status_after.splitlines())} lines; identical to before: '
    f'{"yes" if status_after == status_before else "NO"}')
say('')
say('=== table of cases (expectation per version as baseline -> repaired; lifecycle rows are per version) ===')
for row in table:
    say(row)
say('')
say('=== totals (counted from the cases run) ===')
for (key, group), g in sorted(by_group.items(), key=lambda kv: (kv[0][0] != 'brief', kv[0][1])):
    say(f'{key:13s} {group:22s} cases {g["cases"]:4d}  met {g["met"]:4d}  not met {g["not met"]:4d}')
runs = SEQ[0]
say(f'verifier runs: {runs}; brief expectations met: {met_count["met"]}, not met: {met_count["not met"]}; '
    f'informational cases: {sum(g["cases"] for (k, _), g in by_group.items() if k == "informational")}')
named = [os.path.join(dp, n) for dp, dn, fn in os.walk(W) for n in dn + fn if 'report' in n.lower()]
say(f'names containing "report" beneath the workdir: {len(named)}')
ok_all = met_count['not met'] == 0 and status_after == status_before and not named
say('RESULT: ' + ('ALL EXPECTATIONS MET' if ok_all else 'EXPECTATIONS NOT MET'))
with open(os.path.join(W, 'guard_controls_log.txt'), 'x') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(W, 'guard_controls_results.json'), 'x') as f:
    json.dump(results, f, indent=1)
sys.exit(0 if ok_all else 1)
