"""iif_guard_r2.py -- Phase 2 (brief_iif_phase2.md): the destination-guard controls of SPECIFICATION F again, on the
SECOND version (v2: G1 gives a failed lookup of docs/F or docs/N a refusal reason of its own), M2 branch
lean/m2-independent-inventory-case-mode-fallback-2026-11-29, on ONE NEW disposable APFS disk image per invocation (mode
CS: -fs "Case-sensitive APFS"; mode CI: -fs "APFS"): the PARENT (verify_parity.sh as committed at ccf81af0) against the
REPAIRED script (default A/verify_parity_repaired_v2.sh). A byte copy of Phase 1's iif_guard.py (sha256 35fe06b9...),
changed only as follows: the defaults (run r2, v2); this docstring; the refusal CLASS of every refused run (archive,
KNOWN, UNKNOWN, LOOKUP; other refusals by their kind), recorded and, where a case names one, checked; the F-faults
expectations for v2 by class (the derivation of A/spec_check_v2.txt G-4); the new SIMULATED scenarios N6 and N7, with
the native query LEFT IN PLACE (the shim's pathconf variant 'native' patches nothing; only the lstat fault is injected);
a check that no LOOKUP refusal occurs outside the F-faults group. As in Phase 1: adapted from a COPY of
docs/m2_kernel_identities_empty_directory_guard_evidence/regression/kie_guard_r2.py (a read-only input): its replica of
stand-ins, its lean/lake shims, its snapshot discipline, its independent mode check and docs/ listing before every run,
and every group of its cases are reused, each expecting the same outcome and standard error in both versions. The group
F-faults (SIMULATED): a python3 shim first on PATH makes the native query unavailable (os.pathconf raises; for N6 and N7
it is left in place) and injects an os.lstat or os.listdir fault for named spellings; the guard program itself is
unchanged and read from standard input as the verifier passes it; every lstat of a path under docs/ is traced in the
SIMULATED log.

Usage: python3 -I iif_guard_r2.py CS|CI [rN] [--base D] [--parent-sh F] [--repaired-sh F] [--repo R]
  rN             the run label (default r2); a rerun takes a new one, results are never overwritten
  --base D       the folder that receives guard_<cs|ci>_<rN>/ (default: the folder of this script)
  --parent-sh F  verify_parity.sh as committed at ccf81af0 (sha256 11a31169...c658c; checked)
  --repaired-sh F  the repaired verifier under test (default A/verify_parity_repaired_v2.sh)   --repo R  read only

Writes ONLY: D/guard_<cs|ci>_<rN>/ (created here, must not exist): image.dmg (the disposable image), mnt/ (its mount
point), out/ (logs and results, on the scratch volume); and on the attached image: work/replica (the replica: scripts/
with the version of the run and a docs/ of STAND-INS made here, never a copy of the real docs/; it is DELETED AND REBUILT
FROM SCRATCH before every independent case and every lifecycle sequence -- a fixture, deliberately exempt from the
no-overwrite rule), work/shims (lean and lake shims that log every call; lake build exits 97, so no toolchain ever
starts), work/shimlogs (one log per verifier run, created empty, never reused), work/home (an empty HOME),
work/modecheck (the mode-check fixture, outside docs/), work/simshims and work/simlogs (the SIMULATED python3 shims and
their logs; every file and every result row of those groups says SIMULATED). The image is detached at the end, also on
failure.
Processes: hdiutil (create, attach, detach), diskutil info (read only), sh (the verifier entry point, with the replica
as working directory), python3 (the verifier's own guard; under the SIMULATED variants a shim that starts this same
interpreter), git -C REPO --no-optional-locks status --porcelain (read only, before and after). No Lean, no Lake.
ACCEPTED = exit 97 (the lake build shim), the destination created holding toolchain.txt, the shim log exactly
`lean --version`, `lake --version`, `lake build`, and the created entries exactly the destination's new directories and
its toolchain.txt. REFUSED = exit 2, the refusal on standard error (two lines; three for an unset or empty EVIDENCE),
empty standard output, an EMPTY shim log, the replica's whole tree (names, types, sizes, link targets, file hashes)
identical before and after. This file is ASCII.
"""
import argparse, hashlib, json, os, re, shutil, stat, subprocess, sys, time

HERE = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
_ap = argparse.ArgumentParser()
_ap.add_argument('mode', choices=('CS', 'CI'))
_ap.add_argument('run', nargs='?', default='r2')
_ap.add_argument('--base', default=HERE)
_ap.add_argument('--parent-sh', default=os.path.join(os.path.dirname(HERE), 'iif_inputs_open', 'verify_parity_ccf81af0.sh'))
_ap.add_argument('--repaired-sh', default=os.path.join(HERE, 'verify_parity_repaired_v2.sh'))
_ap.add_argument('--repo', default='/Users/liamwelsh/Claude/turmite-lean')
OPTS = _ap.parse_args()
MODE, RUN = OPTS.mode, OPTS.run
assert re.fullmatch(r'r[0-9]+', RUN), 'the run label must be rN'
REPO = os.path.realpath(OPTS.repo)
G = os.path.join(os.path.realpath(OPTS.base), 'guard_' + MODE.lower() + '_' + RUN)
assert G != REPO and not G.startswith(REPO + os.sep), 'the output folder lies inside the repository'
assert not os.path.lexists(G), f'{G} exists already'
IMG, MNT, OUT = os.path.join(G, 'image.dmg'), os.path.join(G, 'mnt'), os.path.join(G, 'out')
for d in (G, MNT, OUT):
    os.makedirs(d)
shutil.copy2(os.path.abspath(__file__), os.path.join(OUT, 'script_used.py'))
LOGF = open(os.path.join(OUT, 'guard_log.txt'), 'x', encoding='utf-8')
T0 = time.time()


def stamp():
    return time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime())


def say(line='', console=True):
    LOGF.write(line + '\n')
    LOGF.flush()
    if console:
        print(line, flush=True)


def sha256(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def git_status():
    return subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'status', '--porcelain'],
                          capture_output=True, text=True, check=True).stdout


VERSIONS = {'parent': open(os.path.realpath(OPTS.parent_sh), 'rb').read(),
            'repaired': open(os.path.realpath(OPTS.repaired_sh), 'rb').read()}
say(f'{os.path.basename(__file__)} {MODE} {RUN} -- {stamp()}; parent {os.path.realpath(OPTS.parent_sh)}; repaired '
    f'{os.path.realpath(OPTS.repaired_sh)}')
assert hashlib.sha256(VERSIONS['parent']).hexdigest() == '11a31169c071babbbefc48ac6b5ac2e8b9ad7bfec20c3feb4f63759c566c658c', \
    'the parent file is not verify_parity.sh of ccf81af0'
say(f'  this script as run: {os.path.join(OUT, "script_used.py")} sha256 {sha256(os.path.join(OUT, "script_used.py"))}')
for v, b in VERSIONS.items():
    say(f'  {v}: sha256 {hashlib.sha256(b).hexdigest()}')
STATUS_BEFORE = git_status()
say(f'  repository status before: {len(STATUS_BEFORE.splitlines())} lines')


def hdiutil(*argv):
    t = time.time()
    r = subprocess.run(['hdiutil', *argv], capture_output=True, text=True)
    say(f'  $ hdiutil {" ".join(argv)}\n    exit {r.returncode} ({time.time() - t:.1f} s) [{stamp()}]\n'
        f'    stdout: {r.stdout!r}\n    stderr: {r.stderr!r}')
    return r


fs = 'Case-sensitive APFS' if MODE == 'CS' else 'APFS'
r = hdiutil('create', '-size', '64m', '-fs', fs, '-volname', 'IIF_' + MODE, IMG)
if r.returncode != 0 or not os.path.isfile(IMG):
    say('STOP: hdiutil create failed; nothing else is tried')
    LOGF.close()
    sys.exit(3)
r = hdiutil('attach', IMG, '-mountpoint', MNT, '-nobrowse')
if r.returncode != 0 or not os.path.ismount(MNT):
    say(f'STOP: hdiutil attach failed (the mount point is a mount point: {os.path.ismount(MNT)}); nothing else is tried')
    if os.path.ismount(MNT):
        hdiutil('detach', MNT)
    LOGF.close()
    sys.exit(3)
say(f'  attached: {MNT} is a mount point; device {os.stat(MNT).st_dev} (the scratch directory: {os.stat(G).st_dev})')

W = os.path.join(MNT, 'work')
REP = os.path.join(W, 'replica')
SHIMS, SHIMLOGS, HOME = os.path.join(W, 'shims'), os.path.join(W, 'shimlogs'), os.path.join(W, 'home')
MODECHECK, SIMSHIMS, SIMLOGS = os.path.join(W, 'modecheck'), os.path.join(W, 'simshims'), os.path.join(W, 'simlogs')
RESULTS, TABLE, DIFFS = [], [], []
COUNT = {'met': 0, 'not met': 0}
BYGROUP = {}
SEQ = [0]
SIMSEQ = [0]


def put(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'x') as f:
        f.write(text)


def entry(path):
    try:
        st = os.lstat(path)
    except FileNotFoundError:
        return None
    return (st.st_dev, st.st_ino)


RUNNER_TEXT = '''"""SIMULATED fault injection, written by iif_guard.py: NOT a production path. Started by a python3 shim instead of
`python3 - ROOT EVIDENCE`. It reads its spec (JSON) from the path in argv[1]; makes the case-sensitivity capability
unavailable as the spec says (oserror: os.pathconf raises OSError; minus1: it returns -1; linux: sys.platform reads
'linux'; native: nothing is patched, the capability stays as it is); replaces os.lstat with a tracer that logs every lstat of a path under ROOT/docs to $KIE_SIM_LOG and raises
OSError(errno) for the spec's named spellings at the named calls (`all` or a list of call numbers counted per path);
optionally makes os.listdir of ROOT/docs raise; then runs the guard program read from standard input UNCHANGED."""
import errno, json, os, sys
spec_path, args = sys.argv[1], sys.argv[2:]
assert args and args[0] == '-', ('SIMULATED shim: only `python3 - ...` is expected', args)
spec = json.load(open(spec_path, encoding='utf-8'))
log = open(os.environ['KIE_SIM_LOG'], 'a', buffering=1)
log.write('SIMULATED ' + spec['label'] + ' guard run ' + ' '.join(args[1:]) + '\\n')
root = os.path.realpath(args[1])
docs = os.path.join(root, 'docs')
variant = spec.get('pathconf')
if variant == 'oserror':
    def _pathconf(path, name):
        raise OSError(errno.EINVAL, 'SIMULATED: pathconf unavailable')
    os.pathconf = _pathconf
elif variant == 'minus1':
    os.pathconf = lambda path, name: -1
elif variant == 'linux':
    sys.platform = 'linux'
elif variant == 'native':
    pass  # N6, N7: the native query LEFT IN PLACE; only the lstat fault below is injected
else:
    raise SystemExit('SIMULATED shim: unknown pathconf variant ' + repr(variant))
faults = {os.path.join(root, f['rel']): f for f in spec.get('lstat', [])}
counts = {}
_real_lstat = os.lstat


def _lstat(path, *a, **k):
    p = os.fsdecode(os.fspath(path))
    inside = p == docs or p.startswith(docs + os.sep)
    n = 0
    if inside:
        counts[p] = n = counts.get(p, 0) + 1
        f = faults.get(p)
        if f is not None and (f['calls'] == 'all' or n in f['calls']):
            code = getattr(errno, f['errno'])
            log.write('SIMULATED lstat ' + os.path.relpath(p, root) + ' call ' + str(n) + ': INJECTED ' + f['errno'] + '\\n')
            raise OSError(code, os.strerror(code), p)
    try:
        st = _real_lstat(path, *a, **k)
    except OSError as e:
        if inside:
            log.write('SIMULATED lstat ' + os.path.relpath(p, root) + ' call ' + str(n) + ': real error '
                      + errno.errorcode.get(e.errno, str(e.errno)) + '\\n')
        raise
    if inside:
        log.write('SIMULATED lstat ' + os.path.relpath(p, root) + ' call ' + str(n) + ': real found\\n')
    return st


os.lstat = _lstat
if spec.get('listdir'):
    _real_listdir = os.listdir
    code = getattr(errno, spec['listdir'])

    def _listdir(path='.'):
        if os.fsdecode(os.fspath(path)) == docs:
            log.write('SIMULATED listdir docs: INJECTED ' + spec['listdir'] + '\\n')
            raise OSError(code, os.strerror(code), path)
        return _real_listdir(path)
    os.listdir = _listdir
program = sys.stdin.read()
sys.argv = ['-'] + args[1:]
exec(compile(program, '<stdin>', 'exec'), {'__name__': '__main__', '__builtins__': __builtins__})
'''


def main():
    global FOLD, PATH, REST, H, M6, M6U, PARITY, PU, M2, UD, UNLISTED, REMOVED, RUNNER
    for d in (W, SHIMS, SHIMLOGS, HOME, MODECHECK, SIMSHIMS, SIMLOGS):
        os.makedirs(d)
    di = subprocess.run(['diskutil', 'info', MNT], capture_output=True, text=True)
    with open(os.path.join(OUT, 'diskutil_info.txt'), 'x') as f:
        f.write(f'$ diskutil info {MNT}\nexit {di.returncode}\n' + di.stdout + di.stderr)
    pers = [l.strip() for l in di.stdout.splitlines() if 'Personality' in l or 'Type (Bundle)' in l]
    say(f'  `diskutil info {MNT}` exit {di.returncode}; ' + '; '.join(pers) + f' (full output: {OUT}/diskutil_info.txt)')
    put(os.path.join(MODECHECK, 'ModeCheck_Entry'), 'the mode-check fixture of iif_guard.py (outside docs/)\n')
    SHIM = '''#!/bin/sh
# {tool} shim written by iif_guard.py: records every invocation; never starts a real toolchain.
if [ -z "${{KIE_SHIM_LOG:-}}" ]; then echo "SHIM {tool}: KIE_SHIM_LOG unset" >&2; exit 95; fi
printf '%s\\n' "{tool} $*" >> "$KIE_SHIM_LOG"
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
    say(f'  PATH of every verifier process: {PATH}')
    RUNNER = os.path.join(SIMSHIMS, 'sim_runner_iif.py')
    put(RUNNER, RUNNER_TEXT)

    def historical_of(text):
        block = re.search(r"historical = \[(.*?)\]", text, re.S).group(1)
        return re.findall(r"'([^']+)'", block)
    H = historical_of(VERSIONS['parent'].decode())
    assert len(H) == 80 and len(set(H)) == 80 and historical_of(VERSIONS['repaired'].decode()) == H
    assert all(h.startswith('docs/') and re.fullmatch(r'[a-z0-9_]+', h[5:]) for h in H), 'a reserved name is not lower-case ASCII'
    say('  reserved list: 80 entries, identical in both scripts, each docs/ + [a-z0-9_]+ (lower-case ASCII)')
    M6, PARITY = 'docs/m6_collision_paper_scratch_archive', 'docs/parity_certificate_evidence'
    M6U, PU = 'docs/' + M6[5:].upper(), 'docs/' + PARITY[5:].upper()
    M2, UD = 'docs/m2_plateau_terminal_sliding_evidence', 'docs/m2_verifier_repair_terminal_contact_evidence'
    UNLISTED = ['docs/phase2_D1_evidence', 'docs/postrelease_adjacent_box_M3b_20261016T210252Z_evidence']
    REMOVED = 'docs/verification_path_check_evidence'
    assert M6 in H and PARITY in H and REMOVED in H and M2 not in H and UD not in H
    first = mode_check()
    FOLD = first == 'CI'
    say(f'  independent mode check (outside docs/): {first}' + ('' if first == MODE else
        f'  <-- DIFFERS from the label {MODE}; the expectations follow the observation'))
    run_all()


def mode_check():
    lo = entry(os.path.join(MODECHECK, 'ModeCheck_Entry'))
    hi = entry(os.path.join(MODECHECK, 'mODEcHECK_eNTRY'))
    assert lo is not None
    return 'CI' if hi == lo else 'CS'


# ------------------------------------------------------------------------------------------------ replicas
def base_replica(version):
    assert REP.startswith(W + os.sep)
    if os.path.lexists(REP):
        shutil.rmtree(REP)
    os.makedirs(os.path.join(REP, 'scripts'))
    with open(os.path.join(REP, 'scripts', 'verify_parity.sh'), 'xb') as f:
        f.write(VERSIONS[version])
    os.makedirs(os.path.join(REP, 'docs'))


def build_state(version, state, removed=(), extra=()):
    """state: populated (the previous matrix's replica), empty, digit, lettered, lettered2, pres."""
    base_replica(version)
    docs = os.path.join(REP, 'docs')
    notes = []
    if state == 'empty':
        pass
    elif state == 'digit':
        os.makedirs(os.path.join(docs, '20261128'))
    elif state == 'lettered':
        put(os.path.join(docs, 'ordinary_parent', 'unrelated.txt'), 'an unrelated file in an ordinary parent\n')
    elif state == 'lettered2':
        put(os.path.join(docs, 'ordinary_parent', 'unrelated.txt'), 'an unrelated file in an ordinary parent\n')
        put(os.path.join(docs, 'second_parent', 'unrelated.txt'), 'an unrelated file in a second ordinary parent\n')
    elif state == 'pres':
        put(os.path.join(docs, 'ordinary_parent', 'unrelated.txt'), 'an unrelated file in an ordinary parent\n')
        os.symlink('ordinary_parent', os.path.join(docs, 'existing_link'))
        os.symlink('nowhere_target', os.path.join(docs, 'dangling_link'))
    else:
        assert state == 'populated'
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
        for rel in extra:
            p = os.path.join(REP, rel)
            found = entry(p)
            if found is None:
                os.makedirs(p)
                put(os.path.join(p, 'unrelated.txt'), 'an unrelated file in an ordinary directory\n')
                notes.append(f'EXTRA {rel}: the lookup found no entry under this spelling; made as a separate directory')
            else:
                notes.append(f'EXTRA {rel}: NOT made -- the lookup under this spelling already finds an existing entry')
    return notes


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


PRISTINE = {}


def fresh(version, state, removed=(), extra=()):
    notes = build_state(version, state, removed, extra)
    snap = snapshot()
    key = (version, state, tuple(removed), tuple(extra))
    if key not in PRISTINE:
        PRISTINE[key] = snap
        for n in notes:
            say(f'  fixture note for {key}: {n}', console=False)
    assert snap == PRISTINE[key], f'rebuilt replica differs from the pristine snapshot for {key}'


# ------------------------------------------------------------------------------------------------ one run
def sim_shim(sim):
    """A SIMULATED python3 shim for the spec `sim` (a dict with a label); returns its directory."""
    SIMSEQ[0] += 1
    d = os.path.join(SIMSHIMS, f'{SIMSEQ[0]:04d}_' + re.sub(r'[^A-Za-z0-9._-]+', '_', sim['label']))
    os.makedirs(d)
    spec = os.path.join(d, 'spec.json')
    with open(spec, 'x', encoding='utf-8') as f:
        json.dump(sim, f, indent=1, sort_keys=True)
    p = os.path.join(d, 'python3')
    put(p, f'#!/bin/sh\n# SIMULATED ({sim["label"]}) python3 shim written by iif_guard.py: NOT a production path.\n'
           f'exec "{sys.executable}" -I "{RUNNER}" "{spec}" "$@"\n')
    os.chmod(p, 0o755)
    assert shutil.which('python3', path=d + os.pathsep + PATH) == p
    return d


def run(version, evidence, label, sim=None):
    SEQ[0] += 1
    tagname = re.sub(r'[^A-Za-z0-9._-]+', '_', label)
    shim_log = os.path.join(SHIMLOGS, f'{SEQ[0]:04d}_{tagname}_{version}.txt')
    open(shim_log, 'x').close()
    env = {'PATH': PATH, 'HOME': HOME, 'KIE_SHIM_LOG': shim_log}
    sim_log = None
    if sim:
        env['PATH'] = sim_shim(sim) + os.pathsep + PATH
        sim_log = os.path.join(SIMLOGS, f'{SEQ[0]:04d}_{tagname}_{version}_SIMULATED.txt')
        open(sim_log, 'x').close()
        env['KIE_SIM_LOG'] = sim_log
    if evidence is not None:
        env['EVIDENCE'] = evidence
    resolved = None
    if evidence:
        resolved = os.path.realpath(evidence if os.path.isabs(evidence) else os.path.join(REP, evidence))
    mode_now = mode_check()                               # (i) the mode, independently, immediately before the test
    docs_now = sorted(os.listdir(os.path.join(REP, 'docs')))  # (ii) the names in the replica's docs/
    before = snapshot()
    r = subprocess.run(['sh', 'scripts/verify_parity.sh'], cwd=REP, env=env, capture_output=True, text=True, timeout=120)
    after = snapshot()
    shim = open(shim_log).read()
    created = [e for e in after if e not in before]
    rel_dest = os.path.relpath(resolved, REP) if resolved and resolved.startswith(REP + os.sep) else None
    chain_ok = (rel_dest is not None and created and
                all(e[0] == 'D' and (e[1] == rel_dest or rel_dest.startswith(e[1] + '/')) and e[1].startswith('docs/')
                    for e in created if e[0] != 'F')
                and [e[1] for e in created if e[0] == 'F'] == [rel_dest + '/toolchain.txt']
                and any(e[0] == 'D' and e[1] == rel_dest for e in created))
    res = dict(seq=SEQ[0], version=version, label=label, evidence=evidence, sim=sim, code=r.returncode,
               stdout=r.stdout, stderr=r.stderr, shim_log=shim_log, shim_lines=shim.splitlines(), mode_before=mode_now,
               docs_before=docs_now, same=before == after,
               created=[e[1] + ('/' if e[0] == 'D' else '') for e in created],
               vanished=[e[1] for e in before if e not in after], resolved=resolved, chain_ok=bool(chain_ok),
               sim_lines=open(sim_log).read().splitlines() if sim_log else None)
    err = r.stderr.splitlines()
    res['stderr1'] = err[0] if err else ''
    res['rules'] = sorted(set(re.findall(r'\b(R[123]) \(', res['stderr1'])))
    m = re.search(r'beneath the existing evidence archive (\S+) \(recognised by', res['stderr1'])
    res['archive'] = m.group(1) if m else None
    res['cls'] = refusal_class(res['stderr1']) if r.returncode == 2 else ''
    return res


def refusal_class(first_line):
    """The class of a refusal by its first line: archive (the reserved name or a path beneath it), KNOWN (the
    name-equivalence text), UNKNOWN (the unknown-mode text), LOOKUP (a failed lookup of docs/F or docs/N named), and the
    kinds of the other refusals: exists, beneath (R1-R3), outside, unset."""
    if 'a historical evidence archive' in first_line:
        return 'archive'
    if 'the case mode of docs/ could not be established' in first_line:
        return 'UNKNOWN'
    if re.search(r'the lookup of docs/[^ ]+ failed \([A-Z0-9]+\), so the file system did not say whether the two name '
                 r'the same entry', first_line):
        return 'LOOKUP'
    if 'which would name the same entry of docs/ as the reserved archive name' in first_line:
        return 'KNOWN'
    if 'already exists (file, directory or symlink)' in first_line:
        return 'exists'
    if 'beneath the existing evidence archive' in first_line:
        return 'beneath'
    if 'outside the authorised docs/ directory' in first_line:
        return 'outside'
    if 'EVIDENCE is not set or empty' in first_line:
        return 'unset'
    return 'other'


def observed(res, lines):
    err = res['stderr'].splitlines()
    if (res['code'] == 2 and res['stdout'] == '' and len(err) == lines and err[0].startswith('verify_parity: refused: ')
            and err[-1] == 'Nothing was built or written.' and res['shim_lines'] == [] and res['same']
            and not res['created'] and not res['vanished']):
        return 'R'
    if (res['code'] == 97 and res['shim_lines'] == ['lean --version', 'lake --version', 'lake build'] and res['chain_ok']
            and not res['vanished']):
        return 'A'
    return '?'


ENDING = 'these archives are preserved byte-for-byte'


def check(case, version, res):
    exp = case['expect'][version]
    obs = observed(res, case.get('lines', 2))
    notes = []
    met = obs == exp
    key = lambda k: case.get(k + '_' + version, case.get(k))   # a per-version key overrides the common one
    if exp == 'R' and obs == 'R':
        want = key('rules')
        if want is not None and set(res['rules']) != set(want):
            met = False
            notes.append(f'rules {res["rules"]} != expected {sorted(want)}')
        if key('archive') and res['archive'] != key('archive'):
            met = False
            notes.append(f'archive {res["archive"]} != expected {key("archive")}')
        if want is not None and not res['stderr1'].endswith(ENDING):
            met = False
            notes.append(f'first line does not end "{ENDING}"')
        if key('contains') and key('contains') not in res['stderr1']:
            met = False
            notes.append(f'first line of standard error lacks {key("contains")!r}')
        if key('lacks') and key('lacks') in res['stderr1']:
            met = False
            notes.append(f'first line of standard error holds {key("lacks")!r}')
        name = key('names')
        if name and (f' {name} ' not in res['stderr1'] or not res['stderr1'].endswith(ENDING)):
            met = False
            notes.append(f'the refusal does not name {name} or does not end "{ENDING}"')
        want_cls = key('cls')
        if want_cls and res['cls'] != want_cls:
            met = False
            notes.append(f'refusal class {res["cls"]} != expected {want_cls}')
    if case.get('sim'):
        sl = res['sim_lines'] or []
        if not (sl and sl[0].startswith('SIMULATED ') and ' guard run ' in sl[0]):
            met = False
            notes.append('SIMULATED log does not begin with its guard-run line')
        inj = key('injected')
        if inj and not any(' INJECTED ' in l and l.startswith(tuple('SIMULATED ' + x for x in inj)) for l in sl):
            met = False
            notes.append(f'SIMULATED log shows no injected fault on {inj}')
    if res['mode_before'] != ('CI' if FOLD else 'CS'):
        met = False
        notes.append(f'the mode check before this test gave {res["mode_before"]}')
    return obs, met, notes


def record(group, cid, per_version, met, notes):
    g = BYGROUP.setdefault(group, {'cases': 0, 'met': 0, 'not met': 0})
    g['cases'] += 1
    g['met' if met else 'not met'] += 1
    COUNT['met' if met else 'not met'] += 1
    cols = ' | '.join(f'{v} {o} (exit {r["code"]})' for v, (o, r) in per_version.items())
    TABLE.append(f'{cid:64s} {"met" if met else "NOT MET":7s} {cols}' + (f'  [{"; ".join(notes)}]' if notes else ''))


def fmt(res, obs):
    s = (f'#{res["seq"]:04d} {res["version"]:8s} EVIDENCE={res["evidence"]!r}' + (f' SIMULATED={res["sim"]["label"]}' if res['sim'] else '')
         + f' exit={res["code"]} observed={obs} shim-log={len(res["shim_lines"])} lines snapshot='
         f'{"equal" if res["same"] else "CHANGED"} mode-before={res["mode_before"]} docs-before={len(res["docs_before"])} names'
         + (f' {res["docs_before"]}' if len(res['docs_before']) <= 4 else ''))
    if res['stderr1']:
        s += f'\n        stderr[0]: {res["stderr1"]}'
    if res['created']:
        s += f'\n        created: {", ".join(res["created"])} (exactly the destination chain: {res["chain_ok"]})'
    if res['vanished']:
        s += f'\n        VANISHED: {", ".join(res["vanished"])}'
    if res['sim_lines']:
        fb = [l for l in res['sim_lines'] if ('ordinary_parent' in l.lower() or 'second_parent' in l.lower()
                                               or 'INJECTED' in l or 'listdir' in l)]
        s += '\n        SIMULATED trace (fallback entries and injected faults): ' + ' || '.join(fb[:12])
    return s


def C(cid, group, evidence, parent, repaired, **kw):
    d = dict(id=cid, group=group, evidence=evidence, expect={'parent': parent, 'repaired': repaired})
    d.update(kw)
    return d


def run_cases(cases, versions=('parent', 'repaired')):
    for case in cases:
        per, met, notes = {}, True, []
        ev = case['evidence'].replace('@REP@', REP) if case['evidence'] else case['evidence']
        for version in versions:
            fresh(version, case['state'], case.get('removed', ()), case.get('extra', ()))
            res = run(version, ev, case['id'], sim=case.get('sim'))
            obs, ok, n = check(case, version, res)
            per[version] = (obs, res)
            met = met and ok
            notes += [f'{version}: {x}' for x in n]
            say(f'[{case["id"]}] ' + fmt(res, obs) + ('' if ok else '   <-- expectation NOT met'), console=False)
            RESULTS.append(dict(case=case['id'], group=case['group'], state=case['state'], expected=case['expect'][version],
                                observed=obs, met=ok, **{k: v for k, v in res.items() if k != 'stdout'}))
        if len(versions) == 2:
            b, t = per['parent'], per['repaired']
            if b[0] != t[0] or b[1]['stderr'] != t[1]['stderr']:
                DIFFS.append((case['state'], f'{case["group"]} {case["id"]}: parent {b[0]} (exit {b[1]["code"]}), '
                              f'repaired {t[0]} (exit {t[1]["code"]}); standard error '
                              f'{"identical" if b[1]["stderr"] == t[1]["stderr"] else "DIFFERS"}\n'
                              f'    parent   stderr[0]: {b[1]["stderr1"]}\n    repaired stderr[0]: {t[1]["stderr1"]}'))
                if case.get('same_stderr'):
                    met = False
                    notes.append('outcome or standard error differs between the versions')
        record(case['group'], case['id'], per, met, notes)


def run_lifecycle(seq_id, state, steps):
    """steps: (evidence, expected, kw); one replica per sequence and version, not rebuilt between steps; BOTH versions
    expect the same outcome, and each step must give the same standard error in both."""
    runs_of = {}
    for version in ('parent', 'repaired'):
        fresh(version, state)
        for k, (ev, exp, kw) in enumerate(steps, 1):
            case = C(f'{seq_id}.{k}', seq_id, ev, exp, exp, state=state, **kw)
            res = run(version, ev, f'{seq_id}_{k}')
            obs, ok, n = check(case, version, res)
            say(f'[{seq_id}.{k}] ' + fmt(res, obs) + ('' if ok else '   <-- expectation NOT met'), console=False)
            RESULTS.append(dict(case=case['id'], group=seq_id, state=state, expected=case['expect'][version],
                                observed=obs, met=ok, **{kk: vv for kk, vv in res.items() if kk != 'stdout'}))
            runs_of[(k, version)] = (obs, res, ok, n)
    for k in range(1, len(steps) + 1):
        b, t = runs_of[(k, 'parent')], runs_of[(k, 'repaired')]
        same = b[0] == t[0] and b[1]['stderr'] == t[1]['stderr']
        if not same:
            DIFFS.append((state, f'{seq_id} {seq_id}.{k} {steps[k - 1][0]}: parent {b[0]} (exit {b[1]["code"]}), repaired '
                          f'{t[0]} (exit {t[1]["code"]}); standard error '
                          f'{"identical" if b[1]["stderr"] == t[1]["stderr"] else "DIFFERS"}'
                          f'\n    parent   stderr[0]: {b[1]["stderr1"]}\n    repaired stderr[0]: {t[1]["stderr1"]}'))
        notes = [f'parent: {x}' for x in b[3]] + [f'repaired: {x}' for x in t[3]] + ([] if same else ['versions differ'])
        record(seq_id, f'{seq_id}.{k} {steps[k - 1][0]}', {'parent': b[:2], 'repaired': t[:2]}, b[2] and t[2] and same, notes)


# ------------------------------------------------------------------------------------------------ the cases
UNKNOWN_TEXT = 'the case mode of docs/ could not be established'


def run_all():
    F = FOLD
    CS = not F
    R23, R123 = ['R2', 'R3'], ['R1', 'R2', 'R3']
    up = 'A' if CS else 'R'
    say('')
    say('=== E-empty and E-digit: the reservation absent (both versions: the previous repaired column)')
    for state in ('empty', 'digit'):
        g = f'E-{state}'
        cases = [
            C(f'{state}-exact-root', g, M6, 'R', 'R', state=state, contains='a historical evidence archive', same_stderr=True),
            C(f'{state}-exact-child', g, M6 + '/child', 'R', 'R', state=state, contains='a historical evidence archive', same_stderr=True),
            C(f'{state}-upper-root', g, M6U, up, up, state=state, names=M6, lacks=UNKNOWN_TEXT, same_stderr=True),
            C(f'{state}-upper-child', g, M6U + '/child', up, up, state=state, names=M6, lacks=UNKNOWN_TEXT, same_stderr=True),
            C(f'{state}-evid-exact-root', g, PARITY, 'R', 'R', state=state, contains='a historical evidence archive', same_stderr=True),
            C(f'{state}-evid-exact-child', g, PARITY + '/child', 'R', 'R', state=state, contains='a historical evidence archive', same_stderr=True),
            C(f'{state}-evid-upper-root', g, PU, up, up, state=state, names=PARITY, lacks=UNKNOWN_TEXT, same_stderr=True),
            C(f'{state}-evid-upper-child', g, PU + '/child', up, up, state=state, names=PARITY, lacks=UNKNOWN_TEXT, same_stderr=True),
            C(f'{state}-unrelated', g, 'docs/kie_unrelated_fresh_run', 'A', 'A', state=state, same_stderr=True),
            C(f'{state}-unrelated-child', g, 'docs/kie_unrelated_parent/new_child', 'A', 'A', state=state, same_stderr=True),
        ]
        run_cases(cases)
        say(f'  {g}: done')
    say('')
    say('=== lifecycles from the empty and the digit-only docs/ (one replica per sequence and version)')
    for state in ('empty', 'digit'):
        run_lifecycle(f'{state}-life-plain', state, [
            ('docs/kie_lifecycle_fresh', 'A', {}),
            ('docs/kie_lifecycle_fresh', 'R', dict(contains='already exists')),
            ('docs/kie_lifecycle_fresh/child', 'R', dict(rules=['R3'], archive='docs/kie_lifecycle_fresh')),
            ('docs/kie_lifecycle_fresh/a/b', 'R', dict(rules=['R3'], archive='docs/kie_lifecycle_fresh'))])
        run_lifecycle(f'{state}-life-evidence', state, [
            ('docs/kie_lifecycle_fresh_evidence', 'A', {}),
            ('docs/kie_lifecycle_fresh_evidence', 'R', dict(contains='already exists')),
            ('docs/kie_lifecycle_fresh_evidence/child', 'R', dict(rules=R23, archive='docs/kie_lifecycle_fresh_evidence')),
            ('docs/kie_lifecycle_fresh_evidence/a/b', 'R', dict(rules=R23, archive='docs/kie_lifecycle_fresh_evidence'))])
        if CS:
            run_lifecycle(f'{state}-life-upper', state, [
                (M6U, 'A', {}),
                (M6U, 'R', dict(contains='already exists')),
                (M6U + '/child', 'R', dict(rules=['R3'], archive=M6U))])
        else:
            run_lifecycle(f'{state}-life-upper', state, [
                (M6U, 'R', dict(names=M6)),
                (M6U + '/child', 'R', dict(names=M6))])
    say('')
    say('=== preserved handling (parent = repaired, the same standard error)')
    pres = [
        C('pres-unset', 'preserved', None, 'R', 'R', state='pres', lines=3, same_stderr=True),
        C('pres-empty', 'preserved', '', 'R', 'R', state='pres', lines=3, same_stderr=True),
        C('pres-outside', 'preserved', 'outside_docs/x', 'R', 'R', state='pres', same_stderr=True),
        C('pres-outside-abs', 'preserved', '@REP@/outside_docs/x', 'R', 'R', state='pres', same_stderr=True),
        C('pres-docs', 'preserved', 'docs', 'R', 'R', state='pres', same_stderr=True),
        C('pres-docs-dotdot', 'preserved', 'docs/..', 'R', 'R', state='pres', same_stderr=True),
        C('pres-existing-dir', 'preserved', 'docs/ordinary_parent', 'R', 'R', state='pres', same_stderr=True, contains='already exists'),
        C('pres-existing-file', 'preserved', 'docs/ordinary_parent/unrelated.txt', 'R', 'R', state='pres', same_stderr=True, contains='already exists'),
        C('pres-symlink', 'preserved', 'docs/existing_link', 'R', 'R', state='pres', same_stderr=True, contains='already exists'),
        C('pres-dangling', 'preserved', 'docs/dangling_link', 'R', 'R', state='pres', same_stderr=True, contains='already exists'),
        C('pres-dot-1', 'preserved', 'docs/./kie_dot_fresh', 'A', 'A', state='pres', same_stderr=True),
        C('pres-dot-2', 'preserved', 'docs/ordinary_parent/../kie_dot_fresh_2', 'A', 'A', state='pres', same_stderr=True),
        C('pres-new-child', 'preserved', 'docs/ordinary_parent/new_run', 'A', 'A', state='pres', same_stderr=True),
        C('pres-empty-unset', 'preserved', None, 'R', 'R', state='empty', lines=3, same_stderr=True),
        C('pres-empty-empty', 'preserved', '', 'R', 'R', state='empty', lines=3, same_stderr=True),
        C('pres-empty-outside', 'preserved', 'outside_docs/x', 'R', 'R', state='empty', same_stderr=True),
        C('pres-empty-docs', 'preserved', 'docs', 'R', 'R', state='empty', same_stderr=True),
        C('pres-empty-docs-dotdot', 'preserved', 'docs/..', 'R', 'R', state='empty', same_stderr=True),
        C('pres-empty-dot', 'preserved', 'docs/./kie_dot_fresh', 'A', 'A', state='empty', same_stderr=True),
    ]
    run_cases(pres)
    say('')
    say('=== E-populated: the previous matrix (258 cases), the same expectation for BOTH versions')
    populated_cases(F, R23, R123)
    say('')
    say('=== E-fallback (SIMULATED): the previous group, now BOTH versions, a python3 shim first on PATH (no lookup fault)')
    fb = []
    for sim in ('oserror', 'minus1', 'linux'):
        for state in ('empty', 'digit', 'lettered'):
            lettered = state == 'lettered'
            e_up = ('A' if CS else 'R') if lettered else 'R'
            spec = dict(label=f'E-fallback {sim}', pathconf=sim)
            fb += [
                C(f'SIMULATED-{sim}-{state}-upper', 'E-fallback (SIMULATED)', M6U, e_up, e_up, state=state, sim=spec,
                  names=M6, same_stderr=True, **({'lacks': UNKNOWN_TEXT} if lettered else {'contains': UNKNOWN_TEXT})),
                C(f'SIMULATED-{sim}-{state}-unrelated', 'E-fallback (SIMULATED)', 'docs/kie_unrelated_fresh_run', 'A', 'A',
                  state=state, sim=spec, same_stderr=True),
                C(f'SIMULATED-{sim}-{state}-exact', 'E-fallback (SIMULATED)', M6, 'R', 'R', state=state, sim=spec,
                  contains='a historical evidence archive', same_stderr=True),
            ]
    run_cases(fb)
    say('=== the lettered state WITHOUT a shim (the real capability), both versions')
    run_cases([C('lettered-upper', 'lettered (real)', M6U, up, up, state='lettered', names=M6, same_stderr=True),
               C('lettered-unrelated', 'lettered (real)', 'docs/kie_unrelated_fresh_run', 'A', 'A', state='lettered',
                 same_stderr=True)])
    say('')
    say('=== F-faults (SIMULATED): S0-S7 the native query made unavailable (os.pathconf raises) AND an lstat/listdir '
        'fault; N6, N7 (new) the native query LEFT IN PLACE and an lstat fault')
    fault_cases(CS)


def fault_cases(CS):
    OP, OPU = 'docs/ordinary_parent', 'docs/ORDINARY_PARENT'
    A_ = ('A', {})
    K = ('R', dict(cls='KNOWN', lacks=UNKNOWN_TEXT))
    U = ('R', dict(cls='UNKNOWN', contains=UNKNOWN_TEXT))
    LF_ = ('R', dict(cls='LOOKUP', contains='the lookup of docs/' + M6U[5:] + ' failed (EIO)', lacks=UNKNOWN_TEXT))
    LN_ = ('R', dict(cls='LOOKUP', contains='the lookup of ' + M6 + ' failed (EIO)', lacks=UNKNOWN_TEXT))
    # (scenario, state, lstat faults as a function of the destination's first component, listdir fault, the shim's
    #  pathconf variant, expected for the upper-case spelling of the reserved m6 name: CS (parent, v2), CI (parent, v2),
    #  by refusal class: the derivation of A/spec_check_v2.txt G-4)
    scenarios = [
        ('S0 no lookup fault (CS: genuine ENOENT on the swapped spelling; CI: a successful same-entry lookup)', 'lettered',
         lambda f: [], None, 'oserror', (A_, A_), (K, K)),
        ('S1 EIO on the swapped lookup after a successful original lookup', 'lettered',
         lambda f: [dict(rel=OPU, errno='EIO', calls='all')], None, 'oserror', (A_, U), (A_, U)),
        ('S2 EACCES on the swapped lookup after a successful original lookup', 'lettered',
         lambda f: [dict(rel=OPU, errno='EACCES', calls='all')], None, 'oserror', (A_, U), (A_, U)),
        ('S3 EIO on the original lookup (one lettered entry)', 'lettered',
         lambda f: [dict(rel=OP, errno='EIO', calls='all')], None, 'oserror', (U, U), (U, U)),
        ('S3b EIO on the original lookup (two lettered entries: the parent tries the second)', 'lettered2',
         lambda f: [dict(rel=OP, errno='EIO', calls='all')], None, 'oserror', (A_, U), (K, U)),
        ('S4 the original entry gone at its second look (ENOENT at the second lstat of it)', 'lettered',
         lambda f: [dict(rel=OP, errno='ENOENT', calls=[2])], None, 'oserror', (K, U), (A_, U)),
        ('S5 the listing of docs/ fails (EIO)', 'lettered', lambda f: [], 'EIO', 'oserror', (U, U), (U, U)),
        ('S6 EIO on the lookup of docs/F itself', 'lettered',
         lambda f: [dict(rel='docs/' + f, errno='EIO', calls='all')], None, 'oserror', (A_, LF_), (K, LF_)),
        ('S7 EIO on the lookup of the fold-equal docs/N (m6_collision_paper_scratch_archive)', 'lettered',
         lambda f: [dict(rel=M6, errno='EIO', calls='all')], None, 'oserror', (A_, LN_), (K, LN_)),
        ('N6 the native query LEFT IN PLACE; EIO on the lookup of docs/F itself', 'lettered',
         lambda f: [dict(rel='docs/' + f, errno='EIO', calls='all')], None, 'native', (A_, LF_), (K, LF_)),
        ('N7 the native query LEFT IN PLACE; EIO on the lookup of the reserved docs/N (m6_collision_paper_scratch_archive)',
         'lettered', lambda f: [dict(rel=M6, errno='EIO', calls='all')], None, 'native', (A_, LN_), (K, LN_)),
    ]
    cases = []
    for k, (what, state, faults, listdir, pathconf, cs_exp, ci_exp) in enumerate(scenarios):
        sid = what.split(' ')[0]
        exp = cs_exp if CS else ci_exp
        for dest, dkind in ((M6U, 'upper'), ('docs/kie_unrelated_fresh_run', 'unrelated'), (M6, 'exact')):
            fl = faults(dest[5:])
            spec = dict(label=f'F-faults {sid} {dkind}', pathconf=pathconf, lstat=fl, listdir=listdir)
            inj = ['lstat ' + x['rel'] for x in fl] + (['listdir docs'] if listdir else [])
            if dkind == 'upper':
                (pe, pkw), (re_, rkw) = exp
                kw = dict(names=M6, injected=inj or None)
                kw.update({k2 + '_parent': v for k2, v in pkw.items()})
                kw.update({k2 + '_repaired': v for k2, v in rkw.items()})
                cases.append(C(f'{sid}-upper', 'F-faults (SIMULATED)', dest, pe, re_, state=state, sim=spec,
                               scenario=what, **kw))
            elif dkind == 'unrelated':
                cases.append(C(f'{sid}-unrelated', 'F-faults (SIMULATED)', dest, 'A', 'A', state=state, sim=spec,
                               scenario=what, injected=inj or None))
            else:
                cases.append(C(f'{sid}-exact', 'F-faults (SIMULATED)', dest, 'R', 'R', state=state, sim=spec,
                               scenario=what, contains='a historical evidence archive', cls='archive', same_stderr=True))
    run_cases(cases)


def populated_cases(F, R23, R123):
    """The previous matrix (kie_guard_r2.py lines 607-762), its expectation for BOTH versions here; every case must give
    the same standard error in both versions."""
    cases = []
    P = 'populated'

    def c(cid, group, evidence, rep, **kw):
        cases.append(C(cid, group, evidence, rep, rep, state=P, same_stderr=True, **kw))

    for sfx, tag in (('', 'root'), ('/child', 'child'), ('/a/b', 'deep')):
        c(f'a-{tag}', 'a', M6 + sfx, 'R')
    if F:
        c('b-root', 'b', M6U, 'R', contains='already exists')
    else:
        c('b-root', 'b', M6U, 'A')
    for sfx, tag in (('/child', 'child'), ('/a/b', 'deep')):
        if F:
            c(f'b-{tag}', 'b', M6U + sfx, 'R', rules=['R1'], archive=M6U)
        else:
            c(f'b-{tag}', 'b', M6U + sfx, 'A')
    for sfx, tag in (('', 'root'), ('/child', 'child'), ('/a/b', 'deep')):
        c(f'c-lower-{tag}', 'c', M6 + sfx, 'R', removed=[M6])
    for sfx, tag in (('', 'root'), ('/child', 'child'), ('/a/b', 'deep')):
        if F:
            c(f'c-upper-{tag}', 'c', M6U + sfx, 'R', removed=[M6], names=M6)
        else:
            c(f'c-upper-{tag}', 'c', M6U + sfx, 'A', removed=[M6])
    c('d-root', 'd', M6U, 'R', extra=[M6U], contains='already exists')
    for sfx, tag in (('/child', 'child'), ('/a/b', 'deep')):
        if F:
            c(f'd-{tag}', 'd', M6U + sfx, 'R', extra=[M6U], rules=['R1'], archive=M6U)
        else:
            c(f'd-{tag}', 'd', M6U + sfx, 'A', extra=[M6U])
    c('d2-root', 'd2', M6U, 'R', removed=[M6], extra=[M6U], contains='already exists')
    for sfx, tag in (('/child', 'child'), ('/a/b', 'deep')):
        if F:
            c(f'd2-{tag}', 'd2', M6U + sfx, 'R', removed=[M6], extra=[M6U], rules=['R1'], archive=M6U)
        else:
            c(f'd2-{tag}', 'd2', M6U + sfx, 'A', removed=[M6], extra=[M6U])
    if F:
        c('e-root', 'e', PU, 'R', contains='already exists')
        c('e-child', 'e', PU + '/child', 'R', rules=R123, archive=PU)
    else:
        c('e-root', 'e', PU, 'A')
        c('e-child', 'e', PU + '/child', 'A')
    for sfx, tag in (('', 'root'), ('/child', 'child')):
        if F:
            c(f'e-absent-{tag}', 'e', PU + sfx, 'R', removed=[PARITY], names=PARITY)
        else:
            c(f'e-absent-{tag}', 'e', PU + sfx, 'A', removed=[PARITY])
    c('f-root', 'f', UD, 'R', contains='already exists')
    c('f-child', 'f', UD + '/child', 'R', rules=R23, archive=UD)
    c('f-deep', 'f', UD + '/a/b', 'R', rules=R23, archive=UD)
    c('f-alias-docs-root', 'f', 'docs/alias_to_unlisted', 'R', contains='already exists')
    c('f-alias-docs-child', 'f', 'docs/alias_to_unlisted/child', 'R', rules=R23, archive=UD)
    c('f-alias-outside-child', 'f', '@REP@/elsewhere/to_unlisted/child', 'R', rules=R23, archive=UD)
    c('f-dot-1', 'f', 'docs/./m2_verifier_repair_terminal_contact_evidence/child', 'R', rules=R23, archive=UD)
    c('f-dot-2', 'f', 'docs/ordinary_parent/../m2_verifier_repair_terminal_contact_evidence/child', 'R', rules=R23, archive=UD)
    c('f-dot-3', 'f', UD + '/process/../child', 'R', rules=R23, archive=UD)
    UDU = 'docs/' + UD[5:].upper()
    if F:
        c('f-upper-child', 'f', UDU + '/child', 'R', rules=R23, archive=UDU)
    else:
        c('f-upper-child', 'f', UDU + '/child', 'A')
    c('g-fresh', 'g', 'docs/fresh_run_evidence', 'A')
    c('g-ordinary-child', 'g', 'docs/ordinary_parent/new_run', 'A')
    c('g-new-chain', 'g', 'docs/new_parent/new_child', 'A')
    c('g-new-chain-deep', 'g', 'docs/new_parent/a/b', 'A')
    c('g01a', 'g01 [j]', None, 'R', lines=3)
    c('g01b', 'g01 [j]', '', 'R', lines=3)
    c('g02a', 'g02', M2, 'R', contains='already exists')
    c('g02b', 'g02', M2 + '/', 'R', contains='already exists')
    c('g02c', 'g02', 'docs/./m2_plateau_terminal_sliding_evidence', 'R', contains='already exists')
    c('g02d', 'g02', '@REP@/' + M2, 'R', contains='already exists')
    c('g03', 'g03', M2 + '/child', 'R', rules=R23, archive=M2)
    c('g04', 'g04', M2 + '/a/b/c', 'R', rules=R23, archive=M2)
    c('g05', 'g05', M2 + '/process/new', 'R', rules=R23, archive=M2)
    c('g06a', 'g06', 'docs/alias_to_archive/child', 'R', rules=R23, archive=M2)
    c('g06b', 'g06', '@REP@/elsewhere/to_archive/child', 'R', rules=R23, archive=M2)
    c('g06c', 'g06', 'docs/ordinary_parent/../m2_plateau_terminal_sliding_evidence/child', 'R', rules=R23, archive=M2)
    c('g06d', 'g06', 'docs/./m2_plateau_terminal_sliding_evidence/child', 'R', rules=R23, archive=M2)
    c('g06e', 'g06', M2 + '/process/../child', 'R', rules=R23, archive=M2)
    c('g06f', 'g06', 'docs/dangling_to_child', 'R', rules=R23, archive=M2)
    M2U = 'docs/' + M2[5:].upper()
    if F:
        c('g07a', 'g07', M2U + '/child', 'R', rules=R23, archive=M2U)
        c('g07b', 'g07', PU + '/child', 'R', rules=R123, archive=PU)
        c('g07c', 'g07', M6U + '/child', 'R', rules=['R1'], archive=M6U)
    else:
        c('g07a', 'g07', M2U + '/child', 'A')
        c('g07b', 'g07', PU + '/child', 'A')
        c('g07c', 'g07', M6U + '/child', 'A')
    for name in H:
        c('g08:' + name[5:], 'g08-root', name, 'R')
    for name in H:
        c('g08:' + name[5:] + '/child', 'g08-child', name + '/child', 'R')
    c('g08r-root', 'g08-removed', REMOVED, 'R', removed=[REMOVED])
    c('g08r-child', 'g08-removed', REMOVED + '/child', 'R', removed=[REMOVED])
    c('g09a', 'g09', 'docs/phase2_D1_evidence/child', 'R', rules=['R2'], archive='docs/phase2_D1_evidence')
    c('g09b', 'g09', UNLISTED[1] + '/x/y', 'R', rules=['R2'], archive=UNLISTED[1])
    c('g10', 'g10', 'docs/earlier_run/child', 'R', rules=['R3'], archive='docs/earlier_run')
    c('g11a', 'g11 [j]', 'outside_docs/x', 'R')
    c('g11b', 'g11 [j]', '@REP@/outside_docs/x', 'R')
    c('g11c', 'g11 [j]', 'docs', 'R')
    c('g11d', 'g11 [j]', 'docs/..', 'R')
    c('g11e', 'g11 [j]', 'docs/ordinary_parent', 'R', contains='already exists')
    c('g11f', 'g11 [j]', 'docs/ordinary_parent/unrelated.txt', 'R', contains='already exists')
    c('g11g', 'g11 [j]', 'docs/existing_link', 'R', contains='already exists')
    c('g11h', 'g11 [j]', 'docs/dangling_link', 'R', contains='already exists')
    c('g12a', 'g12', 'docs/vrc_fresh_run_evidence', 'A')
    c('g12b', 'g12', M2 + '_2', 'A')
    c('g12c', 'g12', M2 + '2', 'A')
    c('g12d', 'g12', 'docs/m2_plateau_terminal_sliding_evidenc', 'A')
    c('g12e', 'g12', 'docs/m2_plateau_terminal_sliding', 'A')
    c('g12f', 'g12', 'docs/ordinary_parent/new_run', 'A')
    c('g12g', 'g12', 'docs/new_parent/new_child', 'A')
    for sfx, tag in (('', 'root'), ('/child', 'child')):
        if F:
            c(f'g14-{tag}', 'g14', 'docs/' + REMOVED[5:].upper() + sfx, 'R', removed=[REMOVED], names=REMOVED)
        else:
            c(f'g14-{tag}', 'g14', 'docs/' + REMOVED[5:].upper() + sfx, 'A', removed=[REMOVED])
    if F:
        c('g15', 'g15', PU, 'R', contains='already exists')
    else:
        c('g15', 'g15', PU, 'A')
    c('g16', 'g16', PU + '_2', 'A')
    assert len(cases) == 238, len(cases)
    run_cases(cases)
    life = [
        ('e-life', [(PU, 'R', dict(contains='already exists')) if F else (PU, 'A', {}),
                    (PU + '/child', 'R', dict(rules=R123, archive=PU)) if F else (PU + '/child', 'R', dict(rules=R23, archive=PU)),
                    (PU + '/a/b', 'R', dict(rules=R123, archive=PU)) if F else (PU + '/a/b', 'R', dict(rules=R23, archive=PU))]),
        ('h1', [('docs/lifecycle_one_evidence', 'A', {}),
                ('docs/lifecycle_one_evidence', 'R', dict(contains='already exists')),
                ('docs/lifecycle_one_evidence/child', 'R', dict(rules=R23, archive='docs/lifecycle_one_evidence')),
                ('docs/lifecycle_one_evidence/a/b', 'R', dict(rules=R23, archive='docs/lifecycle_one_evidence'))]),
        ('h2', [('docs/lifecycle_two', 'A', {}),
                ('docs/lifecycle_two', 'R', dict(contains='already exists')),
                ('docs/lifecycle_two/child', 'R', dict(rules=['R3'], archive='docs/lifecycle_two')),
                ('docs/lifecycle_two/a/b', 'R', dict(rules=['R3'], archive='docs/lifecycle_two'))]),
        ('g13(i)', [('docs/lifecycle_one_evidence', 'A', {}),
                    ('docs/lifecycle_one_evidence', 'R', dict(contains='already exists')),
                    ('docs/lifecycle_one_evidence/child', 'R', dict(rules=R23, archive='docs/lifecycle_one_evidence')),
                    ('docs/lifecycle_one_evidence/a/b', 'R', dict(rules=R23, archive='docs/lifecycle_one_evidence'))]),
        ('g13(ii)', [('docs/lifecycle_two', 'A', {}),
                     ('docs/lifecycle_two/child', 'R', dict(rules=['R3'], archive='docs/lifecycle_two'))]),
        ('g13(iii)', [('docs/ordinary_parent/lifecycle_three_evidence', 'A', {}),
                      ('docs/ordinary_parent/lifecycle_three_evidence/child', 'R',
                       dict(rules=R23, archive='docs/ordinary_parent/lifecycle_three_evidence')),
                      ('docs/ordinary_parent/another_run', 'A', {})]),
    ]
    assert sum(len(s) for _, s in life) == 20
    for seq_id, steps in life:
        run_lifecycle('populated ' + seq_id, P, steps)


# ------------------------------------------------------------------------------------------------ run and detach
code = 1
detached = False
try:
    main()
    if os.path.lexists(REP):
        shutil.rmtree(REP)
    status_after = git_status()
    say('')
    say(f'repository status after: {len(status_after.splitlines())} lines; identical to before: '
        f'{"yes" if status_after == STATUS_BEFORE else "NO"}')
    say('')
    say('=== table of cases (lifecycle rows are per step, both versions)')
    for row in TABLE:
        say(row, console=False)
    say(f'  ({len(TABLE)} rows; in {OUT}/guard_log.txt)')
    say('')
    say(f'=== cases whose outcome or standard error DIFFERS between the parent and the repaired script ({len(DIFFS)})')
    for state, d in DIFFS:
        say(f'[state {state}] {d}')
    say('')
    say('=== totals (counted from the cases run)')
    for group, g in sorted(BYGROUP.items()):
        say(f'{group:30s} cases {g["cases"]:4d}  met {g["met"]:4d}  not met {g["not met"]:4d}')
    pop = [r for r in RESULTS if r['state'] == 'populated']
    say(f'E-populated: {len(pop)} verifier runs; per-run expectations met {sum(1 for r in pop if r["met"])}, not met '
        f'{sum(1 for r in pop if not r["met"])}; cases whose outcome or standard error differs between the versions: '
        f'{sum(1 for s, d in DIFFS if s == "populated")}')
    modes = sorted({r['mode_before'] for r in RESULTS})
    say(f'mode label {MODE}; the independent mode check before every one of the {len(RESULTS)} verifier runs gave {modes}')
    say(f'verifier runs: {SEQ[0]}; case expectations met: {COUNT["met"]}, not met: {COUNT["not met"]}; '
        f'{time.time() - T0:.0f} s')
    lookup_outside = [f'{r["case"]} ({r["version"]})' for r in RESULTS if r.get('cls') == 'LOOKUP'
                      and r['group'] != 'F-faults (SIMULATED)']
    say(f'LOOKUP refusals outside the F-faults group: {len(lookup_outside)} {lookup_outside[:10]}')
    classes = {}
    for r in RESULTS:
        if r.get('cls'):
            t = classes.setdefault((r['group'], r['version']), {})
            t[r['cls']] = t.get(r['cls'], 0) + 1
    say('=== refusal classes per group and version (refused runs)')
    for (g, v), t in sorted(classes.items()):
        say(f'  {g:30s} {v:8s} ' + ', '.join(f'{c} {n}' for c, n in sorted(t.items())))
    named = [os.path.join(dp, n) for top in (G,) for dp, dn, fn in os.walk(top) for n in dn + fn if 'report' in n.lower()]
    ok_all = (COUNT['not met'] == 0 and status_after == STATUS_BEFORE and not named and modes == [MODE]
              and not lookup_outside)
    say(f'names containing "report": {len(named)}')
    say('RESULT: ' + ('ALL EXPECTATIONS MET' if ok_all else 'EXPECTATIONS NOT MET'))
    with open(os.path.join(OUT, 'guard_results.json'), 'x') as f:
        json.dump(dict(mode=MODE, fold=FOLD, runs=RESULTS, diffs=DIFFS, totals=BYGROUP), f, indent=1)
    code = 0 if ok_all else 1
finally:
    if os.path.lexists(REP):
        try:
            shutil.rmtree(REP)
        except OSError as e:
            say(f'  could not remove the replica: {e}')
    r = hdiutil('detach', MNT)
    if r.returncode != 0:
        r = hdiutil('detach', MNT)
    if r.returncode != 0:
        r = hdiutil('detach', '-force', MNT)
    detached = not os.path.ismount(MNT)
    say(f'after detach: {MNT} is a mount point: {not detached}; it holds {os.listdir(MNT)}; image file {IMG} '
        f'{"present" if os.path.isfile(IMG) else "ABSENT"} ({os.path.getsize(IMG) if os.path.isfile(IMG) else 0} bytes)')
    LOGF.close()
sys.exit(code if detached else 4)
