"""guard_controls_nfa.py -- regression controls of the evidence-destination guard of scripts/verify_parity.sh (M2,
branch lean/m2-audit-names-guard-identity-anchor-e-2026-11-28, Phase 1 step 4). Adapted from the previous milestone's
docs/m2_verifier_repair_terminal_contact_evidence/regression/guard_controls.py (byte copy: orig/guard_controls.py).
Every case runs twice, against the BASELINE (scripts/verify_parity.sh as committed at 6a1e91bf) and against the script
UNDER TEST, each time in a disposable stand-in replica rebuilt from scratch (the lifecycle sequences excepted: one
replica per sequence and version). The SAME cases run in both file-system modes; only their expectations differ, and
those are chosen from the lookup this script makes in the replica (never from an assumption or from --mode-label).

Usage:
  python3 -I guard_controls_nfa.py WORKDIR OUTDIR --repo REPO --baseline BASELINE_SH --under-test SCRIPT_SH
                                   --mode-label CI|CS

WORKDIR must not exist yet or be an empty directory; it is the place ON THE VOLUME UNDER TEST (the scratch volume for
CI; the attached case-sensitive image for CS). This script writes ONLY beneath WORKDIR and OUTDIR:
  WORKDIR/replica/   the replica: scripts/verify_parity.sh (the version of the run) and a docs/ of STAND-INS made here,
                     never a copy of the real docs/. It is DELETED AND REBUILT FROM SCRATCH before every case and every
                     lifecycle sequence (deliberately exempt from the no-overwrite rule: a fixture, not a result).
  WORKDIR/shims/     `lean` and `lake` shims: each appends its invocation to the run's own shim log; `--version` prints a
                     stub line and exits 0; `lake build` exits 97; anything else exits 96. No real toolchain is started.
  WORKDIR/shimlogs/  one shim log per verifier run (created empty before the run, never reused).
  WORKDIR/home/      an empty HOME for the verifier processes.
  OUTDIR/            (on the scratch volume) script_used.py, filesystem.txt, guard_controls_log.txt,
                     guard_controls_results.json, version_differences.txt (all opened with mode 'x').
Replica docs/: one directory per reserved name of the script's own list (80; toolchain.txt in every other one, never in
docs/m6_collision_paper_scratch_archive), the archive of HEAD docs/m2_plateau_terminal_sliding_evidence, the UNLISTED
COMPLETED archive docs/m2_verifier_repair_terminal_contact_evidence (toolchain.txt, process/, dummy files), two unlisted
archives without toolchain.txt, an ordinary parent, an ordinary-named directory holding toolchain.txt, the symlink
fixtures (aliases to both archives, inside and outside docs/, dangling links). Per case, a reserved stand-in may be
REMOVED and an EXTRA ordinary directory may be made (case d: docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE, made only if the
lookup does not already find an entry under that spelling; what the lookup found is recorded).
Each verifier process: `sh scripts/verify_parity.sh` with the REPLICA as working directory and PATH = shims : the
directory of this python3 : /usr/bin : /bin (asserted to hold no lean/lake).
ACCEPTED = exit 97, the destination directory created holding toolchain.txt, the shim log not empty (exactly
`lean --version`, `lake --version`, `lake build`). REFUSED = exit 2, the refusal on standard error (two lines; three for
an unset/empty EVIDENCE), empty standard output, EMPTY shim log, the replica's whole tree (names, types, sizes, link
targets, file hashes) identical before and after.
Other processes: `mount` and `diskutil info <mount point>` (read only, to record the file system of the replica), git
(read only: -C REPO --no-optional-locks status --porcelain before and after, asserted equal).
Exit status 0 iff every expectation is met.
"""
import argparse, hashlib, json, os, re, shutil, stat, subprocess, sys, time

ap = argparse.ArgumentParser()
ap.add_argument('workdir')
ap.add_argument('outdir')
ap.add_argument('--repo', required=True)
ap.add_argument('--baseline', required=True)
ap.add_argument('--under-test', required=True)
ap.add_argument('--mode-label', required=True, choices=('CI', 'CS'))
args = ap.parse_args()

W = os.path.realpath(os.path.abspath(args.workdir))
OUT = os.path.realpath(os.path.abspath(args.outdir))
REPO = os.path.realpath(args.repo)
for d in (W, OUT):
    if os.path.lexists(d):
        assert os.path.isdir(d) and not os.listdir(d), f'{d} must be an empty directory'
    else:
        os.makedirs(d)
    assert d != REPO and not d.startswith(REPO + os.sep), f'{d} lies inside the repository'
shutil.copy2(os.path.abspath(__file__), os.path.join(OUT, 'script_used.py'))
REP = os.path.join(W, 'replica')
SHIMS = os.path.join(W, 'shims')
SHIMLOGS = os.path.join(W, 'shimlogs')
HOME = os.path.join(W, 'home')
for d in (SHIMS, SHIMLOGS, HOME):
    os.makedirs(d)
VERSIONS = {'baseline': open(args.baseline, 'rb').read(), 'repaired': open(args.under_test, 'rb').read()}
LOG = []
T0 = time.time()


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
assert all(h.startswith('docs/') and '/' not in h[5:] for h in H), 'a reserved name is not directly beneath docs/'


def up(rel):
    """The upper-case spelling of the component beneath docs/ (docs/ itself kept)."""
    return 'docs/' + rel[5:].upper()


M2 = 'docs/m2_plateau_terminal_sliding_evidence'
M6 = 'docs/m6_collision_paper_scratch_archive'
PARITY = 'docs/parity_certificate_evidence'
REMOVED = 'docs/verification_path_check_evidence'
UD = 'docs/m2_verifier_repair_terminal_contact_evidence'          # an unlisted COMPLETED archive (stand-in)
UNLISTED = ['docs/phase2_D1_evidence', 'docs/postrelease_adjacent_box_M3b_20261016T210252Z_evidence']
assert M2 not in H and UD not in H and M6 in H and PARITY in H and REMOVED in H and not any(u in H for u in UNLISTED)
M6U, PU, M2U, UDU = up(M6), up(PARITY), up(M2), up(UD)

SHIM = '''#!/bin/sh
# {tool} shim written by guard_controls_nfa.py: records every invocation; never starts a real toolchain.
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


def entry(path):
    """(device, inode) of a lookup that does not follow a final link, or None when the lookup fails."""
    try:
        st = os.lstat(path)
    except FileNotFoundError:
        return None
    return (st.st_dev, st.st_ino)


def build_replica(version, removed=(), extra=()):
    """Build the replica from scratch; return the fixture notes (what an EXTRA directory's lookup found)."""
    assert REP.startswith(W + os.sep)
    if os.path.lexists(REP):
        shutil.rmtree(REP)
    os.makedirs(os.path.join(REP, 'scripts'))
    with open(os.path.join(REP, 'scripts', 'verify_parity.sh'), 'xb') as f:
        f.write(VERSIONS[version])
    docs = os.path.join(REP, 'docs')
    os.makedirs(docs)
    for i, name in enumerate(H):
        if name in removed:
            continue
        put(os.path.join(REP, name, 'standin.txt'), f'stand-in for {name} (reserved entry {i + 1} of 80)\n')
        if i % 2 == 0 and name != M6:
            put(os.path.join(REP, name, 'toolchain.txt'), 'stand-in toolchain record\n')
    m2 = os.path.join(REP, M2)
    put(os.path.join(m2, 'toolchain.txt'), 'stand-in toolchain record of the archive of HEAD\n')
    put(os.path.join(m2, 'kernel_axiom_audit.txt'), 'stand-in\n')
    put(os.path.join(m2, 'theorem_statements.txt'), 'stand-in\n')
    put(os.path.join(m2, 'process', 'note.txt'), 'stand-in process note\n')
    ud = os.path.join(REP, UD)
    put(os.path.join(ud, 'toolchain.txt'), 'stand-in toolchain record of the unlisted completed archive\n')
    put(os.path.join(ud, 'kernel_axiom_audit.txt'), 'stand-in\n')
    put(os.path.join(ud, 'process', 'note.txt'), 'stand-in process note\n')
    for name in UNLISTED:
        put(os.path.join(REP, name, 'standin.txt'), f'stand-in for the unlisted archive {name}\n')
    put(os.path.join(docs, 'ordinary_parent', 'unrelated.txt'), 'an unrelated file in an ordinary parent\n')
    put(os.path.join(docs, 'earlier_run', 'toolchain.txt'), 'toolchain record left by an earlier run\n')
    os.symlink('m2_plateau_terminal_sliding_evidence', os.path.join(docs, 'alias_to_archive'))
    os.symlink('m2_plateau_terminal_sliding_evidence/child', os.path.join(docs, 'dangling_to_child'))
    os.symlink('m2_verifier_repair_terminal_contact_evidence', os.path.join(docs, 'alias_to_unlisted'))
    os.symlink('ordinary_parent', os.path.join(docs, 'existing_link'))
    os.symlink('nowhere_target', os.path.join(docs, 'dangling_link'))
    os.makedirs(os.path.join(REP, 'elsewhere'))
    os.symlink('../docs/m2_plateau_terminal_sliding_evidence', os.path.join(REP, 'elsewhere', 'to_archive'))
    os.symlink('../docs/m2_verifier_repair_terminal_contact_evidence', os.path.join(REP, 'elsewhere', 'to_unlisted'))
    notes = []
    for rel in extra:
        p = os.path.join(REP, rel)
        found = entry(p)
        if found is None:
            os.makedirs(p)
            put(os.path.join(p, 'unrelated.txt'), 'an unrelated file in an ordinary directory\n')
            notes.append(f'EXTRA {rel}: the lookup found no entry under this spelling; made as a separate ordinary '
                         f'directory (holding unrelated.txt), entry {entry(p)}')
        else:
            same = [n for n in H + [M2, UD] if entry(os.path.join(REP, n)) == found]
            notes.append(f'EXTRA {rel}: NOT made -- the lookup under this spelling already finds an existing entry '
                         f'{found}, the same entry as {same}')
    return notes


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


ENDING = 'these archives are preserved byte-for-byte'


def check(case, version, res):
    """Return (observed, met, notes) for one run against the case's expectation for that version."""
    exp = case['expect'][version]
    obs = observed(res, case.get('lines', 2))
    notes = []
    met = obs == exp
    if exp == 'R' and obs == 'R':
        want = case.get('rules' if version == 'repaired' else 'rules_base')
        if want is not None:
            if set(res['rules']) != set(want):
                met = False
                notes.append(f'rules {res["rules"]} != expected {sorted(want)}')
            if case.get('archive') and res['archive'] != case['archive']:
                met = False
                notes.append(f'archive {res["archive"]} != expected {case["archive"]}')
            if not res['stderr1'].endswith(ENDING):
                met = False
                notes.append(f'first line does not end "{ENDING}"')
        if case.get('contains') and case['contains'] not in res['stderr1']:
            met = False
            notes.append(f'first line of standard error lacks {case["contains"]!r}')
        name = case.get('names' if version == 'repaired' else 'names_base')
        if name:
            if f' {name} ' not in res['stderr1'] or not res['stderr1'].endswith(ENDING):
                met = False
                notes.append(f'the refusal does not name {name} or does not end "{ENDING}"')
            if version == 'repaired':
                head = f'verify_parity: refused: {res["evidence"]!r} resolves to {res["resolved"]}'
                if not res['stderr1'].startswith(head):
                    met = False
                    notes.append(f'the refusal does not begin {head!r}')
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


# --------------------------------------------------------------------------------------------- header, file system
say('guard_controls_nfa.py -- ' + time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime()) + f'  [mode label {args.mode_label}]')
say(f'workdir (on the volume under test) {W}')
say(f'outdir {OUT}')
say(f'repository (read only by git status) {REPO}')
say(f'baseline script   {os.path.realpath(args.baseline)} sha256 {hashlib.sha256(VERSIONS["baseline"]).hexdigest()}')
say(f'script under test {os.path.realpath(args.under_test)} sha256 {hashlib.sha256(VERSIONS["repaired"]).hexdigest()}')
say(f'this script as run: {os.path.join(OUT, "script_used.py")} sha256 {sha256(os.path.join(OUT, "script_used.py"))}')
say(f'PATH of every verifier process: {PATH}')
say(f'python3 for the verifier: {shutil.which("python3", path=PATH)}; lean -> {shutil.which("lean", path=PATH)}; '
    f'lake -> {shutil.which("lake", path=PATH)}; lean/lake on PATH without the shims: none')
say(f'reserved list: {len(H)} entries, identical in both scripts, all directly beneath docs/')
status_before = git_status()
say(f'repository status before the matrix: {len(status_before.splitlines())} lines')

fs = []
dev = os.stat(W).st_dev
mr = subprocess.run(['mount'], capture_output=True, text=True)
hits = []
for line in mr.stdout.splitlines():
    m = re.match(r'^(.+?) on (.+) \(([^()]*)\)$', line)
    if m:
        try:
            if os.stat(m.group(2)).st_dev == dev:
                hits.append((len(m.group(2)), m.group(2), line))
        except OSError:
            pass
hits.sort()
fs.append(f'`mount` exit {mr.returncode}; entries whose mount point has the device of {W}: {len(hits)}')
for _, mp, line in hits:
    fs.append(f'  mount: {line}')
if hits:
    mp = hits[-1][1]
    di = subprocess.run(['diskutil', 'info', mp], capture_output=True, text=True)
    fs.append(f'`diskutil info {mp}` exit {di.returncode}; its output:')
    fs += ['  | ' + l for l in (di.stdout + di.stderr).splitlines()]
for l in fs:
    say(l)

PRISTINE = {}


def fresh_replica(version, removed=(), extra=()):
    """Rebuild the replica from scratch and show it equal to the first replica built for the same key."""
    notes = build_replica(version, removed, extra)
    snap = snapshot()
    key = (version, tuple(removed), tuple(extra))
    if key not in PRISTINE:
        PRISTINE[key] = snap
        for n in notes:
            say(f'  fixture note for {key}: {n}')
    assert snap == PRISTINE[key], f'rebuilt replica differs from the pristine snapshot for {key}'
    return notes


fresh_replica('baseline')
pristine = PRISTINE[('baseline', (), ())]
nlinks, bad = links_resolve_inside()
assert not bad, bad
say(f'pristine replica: {len(pristine)} entries ({sum(1 for e in pristine if e[0] == "D")} directories, '
    f'{sum(1 for e in pristine if e[0] == "F")} files, {sum(1 for e in pristine if e[0] == "L")} symlinks); '
    f'{nlinks} symlinks, all resolving inside the replica, none into the repository')
lo, hi = entry(os.path.join(REP, M2)), entry(os.path.join(REP, M2U))
FOLD = hi is not None and hi == lo
obs_text = (f'LOOKUP in the replica: lstat(docs/{M2[5:]}) -> {lo}; lstat(docs/{M2U[5:]}) -> '
            f'{"no entry (FileNotFoundError)" if hi is None else hi}; the upper-case lookup '
            f'{"FINDS the same entry" if FOLD else ("finds a DIFFERENT entry" if hi is not None else "finds NO entry")} '
            f'-> docs/ of this replica {"FOLDS letter case (case-insensitive)" if FOLD else "does NOT fold letter case (case-sensitive)"}')
say(obs_text)
lo6, hi6 = entry(os.path.join(REP, M6)), entry(os.path.join(REP, M6U))
say(f'second lookup (recorded only): lstat(docs/{M6[5:]}) -> {lo6}; lstat(docs/{M6U[5:]}) -> {hi6}')
say(f'mode label {args.mode_label}; observed behaviour {"CI" if FOLD else "CS"}'
    + ('' if (args.mode_label == 'CI') == FOLD else '  <-- the label and the observation DIFFER; the expectations follow the observation'))
with open(os.path.join(OUT, 'filesystem.txt'), 'x') as f:
    f.write('\n'.join(fs + [obs_text, f'second lookup: {lo6} {hi6}']) + '\n')
shutil.rmtree(REP)

REPABS = '@REP@'


def C(cid, group, evidence, base, rep, **kw):
    d = dict(id=cid, group=group, evidence=evidence, expect={'baseline': base, 'repaired': rep})
    d.update(kw)
    return d


R23 = ['R2', 'R3']
R123 = ['R1', 'R2', 'R3']
F = FOLD
cases = []
# a. the exceptional reserved name, stand-in PRESENT (no toolchain.txt in it)
for sfx, tag in (('', 'root'), ('/child', 'child'), ('/a/b', 'deep')):
    cases.append(C(f'a-{tag}', 'a', M6 + sfx, 'R', 'R', same_stderr=True))
# b. its upper-case spelling, stand-in present
cases.append(C('b-root', 'b', M6U, 'R', 'R', same_stderr=True, contains='already exists') if F else
             C('b-root', 'b', M6U, 'R', 'A', names_base=M6))
for sfx, tag in (('/child', 'child'), ('/a/b', 'deep')):
    cases.append(C(f'b-{tag}', 'b', M6U + sfx, 'R', 'R', same_stderr=True, rules=['R1'], rules_base=['R1'], archive=M6U) if F else
                 C(f'b-{tag}', 'b', M6U + sfx, 'R', 'A', names_base=M6))
# c. the same six destinations with the stand-in REMOVED (the reservation absent on disk)
for sfx, tag in (('', 'root'), ('/child', 'child'), ('/a/b', 'deep')):
    cases.append(C(f'c-lower-{tag}', 'c', M6 + sfx, 'R', 'R', removed=[M6], same_stderr=True))
for sfx, tag in (('', 'root'), ('/child', 'child'), ('/a/b', 'deep')):
    cases.append(C(f'c-upper-{tag}', 'c', M6U + sfx, 'R', 'R', removed=[M6], names=M6, names_base=M6) if F else
                 C(f'c-upper-{tag}', 'c', M6U + sfx, 'R', 'A', removed=[M6], names_base=M6))
# d. an existing ORDINARY directory docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE (the stand-in present)
cases.append(C('d-root', 'd', M6U, 'R', 'R', extra=[M6U], same_stderr=True, contains='already exists'))
for sfx, tag in (('/child', 'child'), ('/a/b', 'deep')):
    cases.append(C(f'd-{tag}', 'd', M6U + sfx, 'R', 'R', extra=[M6U], same_stderr=True, rules=['R1'], rules_base=['R1'], archive=M6U) if F else
                 C(f'd-{tag}', 'd', M6U + sfx, 'R', 'A', extra=[M6U], names_base=M6))
# d2 (EXTRA). the same ordinary directory with the reserved stand-in REMOVED
cases.append(C('d2-root', 'd2', M6U, 'R', 'R', removed=[M6], extra=[M6U], same_stderr=True, contains='already exists'))
for sfx, tag in (('/child', 'child'), ('/a/b', 'deep')):
    cases.append(C(f'd2-{tag}', 'd2', M6U + sfx, 'R', 'R', removed=[M6], extra=[M6U], same_stderr=True, rules=['R1'], rules_base=['R1'], archive=M6U) if F else
                 C(f'd2-{tag}', 'd2', M6U + sfx, 'R', 'A', removed=[M6], extra=[M6U], names_base=M6))
# e. a reserved name ending in _evidence: docs/PARITY_CERTIFICATE_EVIDENCE, stand-in present and absent
cases.append(C('e-root', 'e', PU, 'R', 'R', same_stderr=True, contains='already exists') if F else
             C('e-root', 'e', PU, 'R', 'A', names_base=PARITY))
cases.append(C('e-child', 'e', PU + '/child', 'R', 'R', same_stderr=True, rules=R123, rules_base=R123, archive=PU) if F else
             C('e-child', 'e', PU + '/child', 'R', 'A', names_base=PARITY))
for sfx, tag in (('', 'root'), ('/child', 'child')):
    cases.append(C(f'e-absent-{tag}', 'e', PU + sfx, 'R', 'R', removed=[PARITY], names=PARITY, names_base=PARITY) if F else
                 C(f'e-absent-{tag}', 'e', PU + sfx, 'R', 'A', removed=[PARITY], names_base=PARITY))
# f. an unlisted COMPLETED archive with toolchain.txt, its aliases and dot segments
cases += [
    C('f-root', 'f', UD, 'R', 'R', same_stderr=True, contains='already exists'),
    C('f-child', 'f', UD + '/child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=UD),
    C('f-deep', 'f', UD + '/a/b', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=UD),
    C('f-alias-docs-root', 'f', 'docs/alias_to_unlisted', 'R', 'R', same_stderr=True, contains='already exists'),
    C('f-alias-docs-child', 'f', 'docs/alias_to_unlisted/child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=UD),
    C('f-alias-outside-child', 'f', REPABS + '/elsewhere/to_unlisted/child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=UD),
    C('f-dot-1', 'f', 'docs/./m2_verifier_repair_terminal_contact_evidence/child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=UD),
    C('f-dot-2', 'f', 'docs/ordinary_parent/../m2_verifier_repair_terminal_contact_evidence/child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=UD),
    C('f-dot-3', 'f', UD + '/process/../child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=UD),
]
cases.append(C('f-upper-child', 'f', UDU + '/child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=UDU,
               note='EXTRA: the unlisted archive in upper case') if F else
             C('f-upper-child', 'f', UDU + '/child', 'A', 'A',
               note='EXTRA: the unlisted archive in upper case: on a non-folding docs/ a fresh case-distinct name'))
# g. ordinary fresh destinations
cases += [
    C('g-fresh', 'g', 'docs/fresh_run_evidence', 'A', 'A'),
    C('g-ordinary-child', 'g', 'docs/ordinary_parent/new_run', 'A', 'A'),
    C('g-new-chain', 'g', 'docs/new_parent/new_child', 'A', 'A'),
    C('g-new-chain-deep', 'g', 'docs/new_parent/a/b', 'A', 'A'),
]
# i. the previous matrix g01-g16 (expectations re-derived for the baseline 6a1e91bf and the observed lookup);
#    g01 and g11 are also case j (preserved handling: identical standard error from both versions).
cases += [
    C('g01a', 'g01 [j]', None, 'R', 'R', lines=3, same_stderr=True),
    C('g01b', 'g01 [j]', '', 'R', 'R', lines=3, same_stderr=True),
    C('g02a', 'g02', M2, 'R', 'R', same_stderr=True, contains='already exists'),
    C('g02b', 'g02', M2 + '/', 'R', 'R', same_stderr=True, contains='already exists'),
    C('g02c', 'g02', 'docs/./m2_plateau_terminal_sliding_evidence', 'R', 'R', same_stderr=True, contains='already exists'),
    C('g02d', 'g02', REPABS + '/' + M2, 'R', 'R', same_stderr=True, contains='already exists'),
    C('g03', 'g03', M2 + '/child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=M2),
    C('g04', 'g04', M2 + '/a/b/c', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=M2),
    C('g05', 'g05', M2 + '/process/new', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=M2),
    C('g06a', 'g06', 'docs/alias_to_archive/child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=M2),
    C('g06b', 'g06', REPABS + '/elsewhere/to_archive/child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=M2),
    C('g06c', 'g06', 'docs/ordinary_parent/../m2_plateau_terminal_sliding_evidence/child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=M2),
    C('g06d', 'g06', 'docs/./m2_plateau_terminal_sliding_evidence/child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=M2),
    C('g06e', 'g06', M2 + '/process/../child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=M2),
    C('g06f', 'g06', 'docs/dangling_to_child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=M2),
]
cases.append(C('g07a', 'g07', M2U + '/child', 'R', 'R', same_stderr=True, rules=R23, rules_base=R23, archive=M2U) if F else
             C('g07a', 'g07', M2U + '/child', 'A', 'A', note='non-folding docs/: a fresh case-distinct sibling of an unlisted archive'))
cases.append(C('g07b', 'g07', PU + '/child', 'R', 'R', same_stderr=True, rules=R123, rules_base=R123, archive=PU) if F else
             C('g07b', 'g07', PU + '/child', 'R', 'A', names_base=PARITY))
cases.append(C('g07c', 'g07', M6U + '/child', 'R', 'R', same_stderr=True, rules=['R1'], rules_base=['R1'], archive=M6U) if F else
             C('g07c', 'g07', M6U + '/child', 'R', 'A', names_base=M6))
for name in H:
    cases.append(C('g08:' + name[5:], 'g08-root', name, 'R', 'R', same_stderr=True))
for name in H:
    cases.append(C('g08:' + name[5:] + '/child', 'g08-child', name + '/child', 'R', 'R', same_stderr=True))
cases += [
    C('g08r-root', 'g08-removed', REMOVED, 'R', 'R', removed=[REMOVED], same_stderr=True),
    C('g08r-child', 'g08-removed', REMOVED + '/child', 'R', 'R', removed=[REMOVED], same_stderr=True),
    C('g09a', 'g09', 'docs/phase2_D1_evidence/child', 'R', 'R', same_stderr=True, rules=['R2'], rules_base=['R2'], archive='docs/phase2_D1_evidence'),
    C('g09b', 'g09', UNLISTED[1] + '/x/y', 'R', 'R', same_stderr=True, rules=['R2'], rules_base=['R2'], archive=UNLISTED[1]),
    C('g10', 'g10', 'docs/earlier_run/child', 'R', 'R', same_stderr=True, rules=['R3'], rules_base=['R3'], archive='docs/earlier_run'),
    C('g11a', 'g11 [j]', 'outside_docs/x', 'R', 'R', same_stderr=True),
    C('g11b', 'g11 [j]', REPABS + '/outside_docs/x', 'R', 'R', same_stderr=True),
    C('g11c', 'g11 [j]', 'docs', 'R', 'R', same_stderr=True),
    C('g11d', 'g11 [j]', 'docs/..', 'R', 'R', same_stderr=True),
    C('g11e', 'g11 [j]', 'docs/ordinary_parent', 'R', 'R', same_stderr=True, contains='already exists'),
    C('g11f', 'g11 [j]', 'docs/ordinary_parent/unrelated.txt', 'R', 'R', same_stderr=True, contains='already exists'),
    C('g11g', 'g11 [j]', 'docs/existing_link', 'R', 'R', same_stderr=True, contains='already exists'),
    C('g11h', 'g11 [j]', 'docs/dangling_link', 'R', 'R', same_stderr=True, contains='already exists'),
    C('g12a', 'g12', 'docs/vrc_fresh_run_evidence', 'A', 'A'),
    C('g12b', 'g12', M2 + '_2', 'A', 'A'),
    C('g12c', 'g12', M2 + '2', 'A', 'A'),
    C('g12d', 'g12', 'docs/m2_plateau_terminal_sliding_evidenc', 'A', 'A'),
    C('g12e', 'g12', 'docs/m2_plateau_terminal_sliding', 'A', 'A'),
    C('g12f', 'g12', 'docs/ordinary_parent/new_run', 'A', 'A'),
    C('g12g', 'g12', 'docs/new_parent/new_child', 'A', 'A'),
]
for sfx, tag in (('', 'root'), ('/child', 'child')):
    cases.append(C(f'g14-{tag}', 'g14', up(REMOVED) + sfx, 'R', 'R', removed=[REMOVED], names=REMOVED, names_base=REMOVED) if F else
                 C(f'g14-{tag}', 'g14', up(REMOVED) + sfx, 'R', 'A', removed=[REMOVED], names_base=REMOVED))
cases.append(C('g15', 'g15', PU, 'R', 'R', same_stderr=True, contains='already exists') if F else
             C('g15', 'g15', PU, 'R', 'A', names_base=PARITY))
cases.append(C('g16', 'g16', PU + '_2', 'A', 'A'))

# Lifecycle sequences: one replica per sequence and version, not rebuilt between the steps.
# step = (evidence, baseline, repaired, extra keys)
LIFECYCLE = [
    ('e-life', [(PU, 'R', 'R', dict(contains='already exists')) if F else (PU, 'R', 'A', dict(names_base=PARITY)),
                (PU + '/child', 'R', 'R', dict(rules=R123, rules_base=R123, archive=PU)) if F else
                (PU + '/child', 'R', 'R', dict(names_base=PARITY, rules=R23, archive=PU)),
                (PU + '/a/b', 'R', 'R', dict(rules=R123, rules_base=R123, archive=PU)) if F else
                (PU + '/a/b', 'R', 'R', dict(names_base=PARITY, rules=R23, archive=PU))]),
    ('h1', [('docs/lifecycle_one_evidence', 'A', 'A', {}),
            ('docs/lifecycle_one_evidence', 'R', 'R', dict(contains='already exists')),
            ('docs/lifecycle_one_evidence/child', 'R', 'R', dict(rules=R23, rules_base=R23, archive='docs/lifecycle_one_evidence')),
            ('docs/lifecycle_one_evidence/a/b', 'R', 'R', dict(rules=R23, rules_base=R23, archive='docs/lifecycle_one_evidence'))]),
    ('h2', [('docs/lifecycle_two', 'A', 'A', {}),
            ('docs/lifecycle_two', 'R', 'R', dict(contains='already exists')),
            ('docs/lifecycle_two/child', 'R', 'R', dict(rules=['R3'], rules_base=['R3'], archive='docs/lifecycle_two')),
            ('docs/lifecycle_two/a/b', 'R', 'R', dict(rules=['R3'], rules_base=['R3'], archive='docs/lifecycle_two'))]),
    ('g13(i)', [('docs/lifecycle_one_evidence', 'A', 'A', {}),
                ('docs/lifecycle_one_evidence', 'R', 'R', dict(contains='already exists')),
                ('docs/lifecycle_one_evidence/child', 'R', 'R', dict(rules=R23, rules_base=R23, archive='docs/lifecycle_one_evidence')),
                ('docs/lifecycle_one_evidence/a/b', 'R', 'R', dict(rules=R23, rules_base=R23, archive='docs/lifecycle_one_evidence'))]),
    ('g13(ii)', [('docs/lifecycle_two', 'A', 'A', {}),
                 ('docs/lifecycle_two/child', 'R', 'R', dict(rules=['R3'], rules_base=['R3'], archive='docs/lifecycle_two'))]),
    ('g13(iii)', [('docs/ordinary_parent/lifecycle_three_evidence', 'A', 'A', {}),
                  ('docs/ordinary_parent/lifecycle_three_evidence/child', 'R', 'R',
                   dict(rules=R23, rules_base=R23, archive='docs/ordinary_parent/lifecycle_three_evidence')),
                  ('docs/ordinary_parent/another_run', 'A', 'A', {})]),
]

results, table, diffs = [], [], []
met_count = {'met': 0, 'not met': 0}
by_group = {}


def record(group, cid, per_version, met, notes):
    g = by_group.setdefault(group, {'cases': 0, 'met': 0, 'not met': 0})
    g['cases'] += 1
    g['met' if met else 'not met'] += 1
    met_count['met' if met else 'not met'] += 1
    cols = ' | '.join(f'{v} {o} (exit {r["code"]}{", " + ",".join(r["rules"]) if r["rules"] else ""})'
                      for v, (o, r) in per_version.items())
    table.append(f'{cid:62s} {"met" if met else "NOT MET":7s} {cols}' + (f'  [{"; ".join(notes)}]' if notes else ''))


def note_difference(cid, b, r):
    """Record a case whose outcome or standard error differs between the two versions."""
    ob, rb = b
    orr, rr = r
    if ob != orr or rb['stderr'] != rr['stderr']:
        diffs.append(f'{cid}: baseline {ob} (exit {rb["code"]}), repaired {orr} (exit {rr["code"]}); standard error '
                     f'{"identical" if rb["stderr"] == rr["stderr"] else "DIFFERS"}\n'
                     f'    baseline stderr[0]: {rb["stderr1"]}\n    repaired stderr[0]: {rr["stderr1"]}')


say('')
say('=== per-run log (single cases; each run starts from a freshly rebuilt replica) ===')
for case in cases:
    per_version, met, notes = {}, True, []
    ev = case['evidence'].replace(REPABS, REP) if case['evidence'] else case['evidence']
    for version in ('baseline', 'repaired'):
        fresh_replica(version, removed=case.get('removed', ()), extra=case.get('extra', ()))
        res = run(version, ev, re.sub(r'[^A-Za-z0-9._-]+', '_', case['id']))
        obs, ok, n = check(case, version, res)
        per_version[version] = (obs, res)
        met = met and ok
        notes += [f'{version}: {x}' for x in n]
        say(f'[{case["id"]}] ' + fmt(res, obs) + ('' if ok else '   <-- expectation NOT met'), console=False)
        results.append(dict(case=case['id'], group=case['group'], expected=case['expect'][version], observed=obs, met=ok,
                            **{k: v for k, v in res.items() if k != 'stdout'}))
    if case.get('same_stderr'):
        same = per_version['baseline'][1]['stderr'] == per_version['repaired'][1]['stderr']
        say(f'[{case["id"]}] standard error identical in both versions: {"yes" if same else "NO"}', console=False)
        if not same:
            met = False
            notes.append('standard error differs between the versions')
    if case.get('note'):
        say(f'[{case["id"]}] note: {case["note"]}', console=False)
    note_difference(case['id'], per_version['baseline'], per_version['repaired'])
    record(case['group'], case['id'], per_version, met, notes)

say('')
say('=== lifecycle sequences (one replica per sequence and version; not rebuilt between the runs of a sequence) ===')
for seq_id, steps in LIFECYCLE:
    runs_of = {}
    for version in ('baseline', 'repaired'):
        fresh_replica(version)
        for k, (ev, base, rep, kw) in enumerate(steps, 1):
            case = C(f'{seq_id}.{k}', seq_id, ev, base, rep, **kw)
            res = run(version, ev, re.sub(r'[^A-Za-z0-9._-]+', '_', f'{seq_id}_{k}'))
            obs, ok, n = check(case, version, res)
            say(f'[{seq_id}.{k}] ' + fmt(res, obs) + ('' if ok else '   <-- expectation NOT met'), console=False)
            results.append(dict(case=case['id'], group=seq_id, expected=case['expect'][version], observed=obs, met=ok,
                                **{kk: vv for kk, vv in res.items() if kk != 'stdout'}))
            record(seq_id, f'{seq_id}.{k} [{version}] {ev}', {version: (obs, res)}, ok, n)
            runs_of[(k, version)] = (obs, res)
    for k in range(1, len(steps) + 1):
        note_difference(f'{seq_id}.{k} {steps[k - 1][0]}', runs_of[(k, 'baseline')], runs_of[(k, 'repaired')])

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
say(f'=== cases whose outcome or standard error DIFFERS between the baseline and the script under test ({len(diffs)}) ===')
for d in diffs:
    say(d)
say('')
say('=== totals (counted from the cases run) ===')
for group, g in sorted(by_group.items()):
    say(f'{group:22s} cases {g["cases"]:4d}  met {g["met"]:4d}  not met {g["not met"]:4d}')
runs = SEQ[0]
say(f'observed behaviour of the replica\'s docs/: {"CI (folds letter case)" if FOLD else "CS (does not fold letter case)"}')
say(f'verifier runs: {runs}; expectations met: {met_count["met"]}, not met: {met_count["not met"]}; '
    f'{time.time() - T0:.0f} s')
named = [os.path.join(dp, n) for top in (W, OUT) for dp, dn, fn in os.walk(top) for n in dn + fn if 'report' in n.lower()]
say(f'names containing "report" beneath the workdir and the outdir: {len(named)}')
ok_all = met_count['not met'] == 0 and status_after == status_before and not named
say('RESULT: ' + ('ALL EXPECTATIONS MET' if ok_all else 'EXPECTATIONS NOT MET'))
with open(os.path.join(OUT, 'guard_controls_log.txt'), 'x') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(OUT, 'guard_controls_results.json'), 'x') as f:
    json.dump(dict(mode_label=args.mode_label, fold=FOLD, lookup=obs_text, filesystem=fs, runs=results), f, indent=1)
with open(os.path.join(OUT, 'version_differences.txt'), 'x') as f:
    f.write(f'mode label {args.mode_label}; observed {"CI" if FOLD else "CS"}; {len(diffs)} cases differ between the '
            'baseline and the script under test (outcome or standard error):\n' + '\n'.join(diffs) + '\n')
sys.exit(0 if ok_all else 1)
