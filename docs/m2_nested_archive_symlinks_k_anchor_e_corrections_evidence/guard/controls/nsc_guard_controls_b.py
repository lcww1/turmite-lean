"""nsc_guard_controls.py -- the controls C2 of brief_nsc.md (Phase 1 of the commission's part 1) for the focused
driver's destination guard. BASE = the placed script of c03ea00f, scripts/plateau_slide_failure/
verify_plateau_slide_failure.sh (the previous milestone's candidate v2), read from its OPEN copy (sha256 f593776f...);
CANDIDATE = the repair of the nested-archive gap (v3 or later). Every case runs on both, on ONE NEW disposable APFS
image per invocation, each case in a replica of stand-ins rebuilt from scratch.

Made from a byte copy of OPEN/prior_controls/gka_guard_controls_v2.py (controls/gka_guard_controls_v2_copy.py); every
change is in controls/harness_v2_to_nsc.diff. In short:
- paths and constants: A = SP/nsc, O = SP/nsc_inputs_open, the base's sha256, the accepted verifier's copy of
  c03ea00f for the reserved list, the image's volume name NSC_<mode>, the private status files nsc_status_*;
- expectations: the base is now the placed script (v2), so every r7 case expects for the BASE exactly what r7
  expected for the previous candidate, and so for the CANDIDATE, except K17.N2 (now R:archive) and the text required
  of K17.N1's refusal (the candidate refuses it by the archive identity, whose text names the archive);
- the checks that r7 applied to the candidate only (the guard-run line with the program's sha256, the injected fault
  reached, the fake python3 line, the SIMULATED race, an absolute EVIDENCE seen by lake) apply to both versions, each
  with its own program; names, absent names, faults that must not be reached and lookups that must not occur can be
  given per version;
- group K18 (nested archive names) and its fixtures; a TRACED kind: the runner with NO fault injected, every lookup
  traced, the listings checked against the physical directories under docs/ (the candidate: each listed exactly
  once; the base: docs/ alone) and counted;
- every run has a time limit (RUN_TIMEOUT seconds; at the limit the run's own process group is killed and the run is
  not met) and its time recorded;
- out/invocation.txt: sys.argv, the interpreter's path and version, the start and the end time;
- (made by harness_patch_parts_b.txt) seven more K18 cases of the subagent: a plain link INTO docs/ with an archive
  name beyond it, a nested _evidence link leading up to the replica root, ACTUAL EACCES on an lstat and on a stat of
  the discovery.

The docstring of the copy follows, unchanged (its paths and run labels are the previous milestone's):
gka_guard_controls.py -- the controls C2 of brief_gka.md (Phase 1) for the focused driver's destination guard: the
BASE driver (scripts/plateau_slide_failure/verify_plateau_slide_failure.sh as committed at b6363a65, read from its OPEN
copy, sha256 ff120199...) against a CANDIDATE repair, every case on ONE NEW disposable APFS disk image per invocation
(mode CS: -fs "Case-sensitive APFS"; mode CI: -fs "APFS"), each case in a replica of stand-ins rebuilt from scratch.

Adapted from a COPY of OPEN/earlier_control_iif_guard_r2.py (the harness of the earlier guard repair, from
docs/m2_independent_inventory_case_mode_fallback_evidence/regression/). Reused from it: the image lifecycle (hdiutil
create -size 64m, attach -nobrowse at a mount point under the output folder, detach at the end, also on failure,
retried, -force last), the lean/lake shims that log every call, the replica of stand-ins deleted and rebuilt before every
case with a pristine snapshot per fixture checked at every rebuild, the independent case-mode check before every run (an
entry outside the replica looked up under its own and its case-swapped spelling), the SIMULATED python3 shim that execs
this same interpreter on a runner which injects labelled faults and traces lookups, the log/results/summary layout, the
git status before and after. Changed: the entry point (the focused driver, started as
`sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` with the replica as working directory), the replica
(lakefile.toml, lean-toolchain, the five files of scripts/plateau_slide_failure, docs/ and other stand-ins per fixture),
the lake shim (a version line for `lake env lean --version`, exit 97 on `lake build`, EVIDENCE logged beside the calls),
the snapshot (also modes; lookup errors recorded), the runner (faults on lstat, stat, realpath, pathconf, listdir by
exact path and call number, every such call traced, the program's sha256 logged), fake python3 shims that exit before
any guard, an environment without python3, the cases (K1-K16 of the brief and cases marked "mine"), git status written
to A/private only (counts in the log).

Usage: python3 -I gka_guard_controls.py CS|CI rN --candidate FILE [--label vN]
Writes ONLY: A/controls/guard_<cs|ci>_<rN>/ (created here; must not exist): image.dmg, mnt/ (its mount point), out/
(guard_log.txt, results.jsonl, summary.txt, diskutil_info.txt, diskutil_info_scratch.txt, script_used.py); on the
attached image: work/ (shims, shimlogs, home, tmp, modecheck, simshims, simlogs, nopython, and case/ = replica/ and
outside/, deleted and rebuilt for every case -- a disposable fixture); A/private/gka_status_<mode>_<rN>_{before,after}.txt
(git status, private). The image is detached at the end, also on failure.
Processes: hdiutil (create, attach, detach), diskutil info, sh (the entry point), python3 (the guard as the script passes
it; SIMULATED: a shim that execs this interpreter on the runner, or a fake that exits), git -C REPO --no-optional-locks
status --porcelain (before and after). Modes are changed with os.chmod (no process), only inside a replica, and restored
before anything else happens. No Lean, no Lake: lake and lean resolve to the shims, asserted before every run.
ACCEPTED = exit 97, nothing on either stream, the shim log exactly the two calls, the created entries exactly the
destination directory (at the expected place) and its toolchain.txt, nothing else changed, the EVIDENCE seen by lake the
created directory (identity). REFUSED = exit 2, empty standard output, an EMPTY shim log, the whole tree under case/
(names, types, modes, sizes, link targets, file hashes) identical before and after; the candidate's guard refusals are
exactly the two lines of G7 with the expected class; the base's (and the two unchanged first checks') are their texts.
"""
import argparse, ast, collections, errno, hashlib, json, os, re, shutil, signal, stat, subprocess, sys, time

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A_REAL = os.path.realpath(SP + '/nsc')
O = SP + '/nsc_inputs_open'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
REPO_REAL = os.path.realpath(REPO)
BASE_SH = O + '/base_driver/verify_plateau_slide_failure.sh'
BASE_SHA = 'f593776f6af0877053b3d47bfbd3232c676047216df55d0ba6bf9d6d95deb39c'
RUN_TIMEOUT = 60
OTHER_FILES = ['KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py', 'expected_theorem_statements.txt']

_ap = argparse.ArgumentParser()
_ap.add_argument('mode', choices=('CS', 'CI'))
_ap.add_argument('run')
_ap.add_argument('--candidate', required=True)
_ap.add_argument('--label', default='v1')
# Phase 1b (brief_gka_phase1b.md): run only the named groups (comma-separated) and/or record outcomes without checking
# any expectation (used to run v1 on K17 for comparison).
_ap.add_argument('--groups', default='')
_ap.add_argument('--record-only', action='store_true')
OPTS = _ap.parse_args()
GROUPS = set(g for g in OPTS.groups.split(',') if g)
MODE, RUN = OPTS.mode, OPTS.run
assert re.fullmatch(r'r[0-9]+', RUN), 'the run label must be rN'
G = os.path.join(A_REAL, 'controls', f'guard_{MODE.lower()}_{RUN}')
assert G.startswith(A_REAL + os.sep) and G != REPO_REAL and not G.startswith(REPO_REAL + os.sep)
assert not os.path.lexists(G), f'{G} exists already (a rerun needs a new run label)'
IMG, MNT, OUT = G + '/image.dmg', G + '/mnt', G + '/out'
for _d in (G, MNT, OUT):
    os.makedirs(_d)
shutil.copy2(os.path.abspath(__file__), OUT + '/script_used.py')
LOGF = open(OUT + '/guard_log.txt', 'x', encoding='utf-8', errors='backslashreplace')
RESF = open(OUT + '/results.jsonl', 'x', encoding='utf-8')
T0 = time.time()
with open(OUT + '/invocation.txt', 'x', encoding='utf-8') as _f:
    _f.write(f'sys.argv: {sys.argv!r}\ninterpreter: {sys.executable} (realpath {os.path.realpath(sys.executable)})\n'
             f'version: {sys.version}\nstart: {time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime(T0))}\n')


def stamp():
    return time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime())


def say(line='', console=False):
    LOGF.write(line + '\n')
    LOGF.flush()
    if console:
        print(line, flush=True)


def sha256b(b):
    return hashlib.sha256(b).hexdigest()


def historical_of(text):
    block = re.search(r"historical = \[(.*?)\]", text, re.S).group(1)
    return re.findall(r"'([^']+)'", block)


BASE_BYTES = open(BASE_SH, 'rb').read()
assert sha256b(BASE_BYTES) == BASE_SHA, 'the base file is not the placed driver of c03ea00f'
CAND_PATH = os.path.realpath(OPTS.candidate)
CAND_BYTES = open(CAND_PATH, 'rb').read()
VERSIONS = {'base': BASE_BYTES, 'cand': CAND_BYTES}
OTHERS = {n: open(O + '/base_driver/' + n, 'rb').read() for n in OTHER_FILES}
_m = re.search(rb'if \[ "\$toolchain" != "([^"]+)" \]; then', BASE_BYTES)
TOOLCHAIN_LINE = _m.group(1).decode('ascii')
_ct = CAND_BYTES.decode('utf-8')


def program_sha(text):
    """The sha256 of the guard program as the script passes it (the here-document's lines, final newline included)."""
    s = text.index("<<'GUARD'\n") + len("<<'GUARD'\n")
    e = text.index('\nGUARD\n', s)
    return sha256b(text[s:e + 1].encode('utf-8'))


PROGRAM_SHAS = {'base': program_sha(BASE_BYTES.decode('utf-8')), 'cand': program_sha(_ct)}
PROGRAM_SHA = PROGRAM_SHAS['cand']
H = historical_of(_ct)
assert len(H) == 80 and len(set(H)) == 80 and H == historical_of(open(O + '/verify_parity_c03ea00f.sh').read())
assert H == historical_of(BASE_BYTES.decode('utf-8')), 'the reserved lists of the base and the candidate differ'
say(f'nsc_guard_controls.py {MODE} {RUN} -- {stamp()}', console=True)
say(f'  this script as run: {OUT}/script_used.py sha256 {sha256b(open(OUT + "/script_used.py", "rb").read())}')
say(f'  base:      {BASE_SH} sha256 {BASE_SHA}')
say(f'  candidate ({OPTS.label}): {CAND_PATH} sha256 {sha256b(CAND_BYTES)}', console=True)
say(f'  replica lean-toolchain line (from the base script\'s own comparison): {TOOLCHAIN_LINE!r}')
say(f'  the guard programs (between the here-document markers): base sha256 {PROGRAM_SHAS["base"]}, candidate '
    f'sha256 {PROGRAM_SHAS["cand"]}')
say(f'  reserved list: 80 names, equal to the reference copy\'s historical list')


def git_status():
    return subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'status', '--porcelain'],
                          capture_output=True, check=True).stdout


STATUS_BEFORE = git_status()
with open(f'{A_REAL}/private/nsc_status_{MODE.lower()}_{RUN}_before.txt', 'xb') as _f:
    _f.write(STATUS_BEFORE)
say(f'  repository status before: {len(STATUS_BEFORE.splitlines())} entries (the list: A/private only)', console=True)


def tool(argv):
    t = time.time()
    r = subprocess.run(argv, capture_output=True, text=True)
    say(f'  $ {" ".join(argv)}\n    exit {r.returncode} ({time.time() - t:.1f} s) [{stamp()}]\n'
        f'    stdout: {r.stdout[:600]!r}\n    stderr: {r.stderr[:600]!r}')
    return r


def mount_point_of(path):
    path = os.path.realpath(path)
    dev = os.stat(path).st_dev
    while path != '/':
        up = os.path.dirname(path)
        if os.stat(up).st_dev != dev:
            return path
        path = up
    return '/'


def personality(text):
    return '; '.join(l.strip() for l in text.splitlines() if 'Personality' in l or 'Type (Bundle)' in l
                     or 'File System Personality' in l or 'Mount Point' in l)


FS = 'Case-sensitive APFS' if MODE == 'CS' else 'APFS'
r = tool(['hdiutil', 'create', '-size', '64m', '-fs', FS, '-volname', 'NSC_' + MODE, IMG])
if r.returncode != 0 or not os.path.isfile(IMG):
    say('STOP: hdiutil create failed; nothing else is tried', console=True)
    LOGF.close()
    sys.exit(3)
r = tool(['hdiutil', 'attach', IMG, '-mountpoint', MNT, '-nobrowse'])
if r.returncode != 0 or not os.path.ismount(MNT):
    say(f'STOP: hdiutil attach failed (mount point: {os.path.ismount(MNT)}); nothing else is tried', console=True)
    if os.path.ismount(MNT):
        tool(['hdiutil', 'detach', MNT])
    LOGF.close()
    sys.exit(3)
MNT = os.path.realpath(MNT)
say(f'  attached: {MNT} is a mount point; device {os.stat(MNT).st_dev} (the scratch folder: {os.stat(G).st_dev})',
    console=True)

W = MNT + '/work'
SHIMS, SHIMLOGS, HOME, TMP = W + '/shims', W + '/shimlogs', W + '/home', W + '/tmp'
MODECHECK, SIMSHIMS, SIMLOGS, NOPY = W + '/modecheck', W + '/simshims', W + '/simlogs', W + '/nopython'
CASE = W + '/case'
REP, OUTS = CASE + '/replica', CASE + '/outside'
SEQ, SIMSEQ = [0], [0]
PRISTINE = {}
RECORDS, CASES_DONE = [], []
GUARD_RE = re.compile(r'^verify_plateau_slide_failure: refused \(([a-z-]+)\): (.+)$')
TEXTS = {
    'unset': ('exact', 'verify_plateau_slide_failure: EVIDENCE must name a destination that does not exist yet'),
    'root': ('exact', 'verify_plateau_slide_failure: run it from the repository root (lakefile.toml and lean-toolchain '
                      'are not here)'),
    'parent': ('prefix', 'verify_plateau_slide_failure: the parent of the destination is not an existing directory: '),
    'mkdir': ('prefix', 'verify_plateau_slide_failure: the destination exists already or cannot be created (a rerun '
                        'needs a new destination): '),
}
EXPECTED_SHIM = ['lake env lean --version',
                 'lake build TurmiteLean.Highways.PlateauSlideFailure.MaskArcs '
                 'TurmiteLean.Highways.PlateauSlideFailure.SlideFailure']
SHIM_VERSION_LINE = 'Lean (version 4.34.1, SHIM-STUB: no real toolchain was started)'
ARCH = 'docs/m2_plateau_mask_arcs_slide_failure_evidence'
M6E = 'docs/m6_evidence'
M6C = 'docs/m6_collision_paper_scratch_archive'
UP = 'docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE'
HYPHENS = ['-p', '--', '--help', '-n']


def put(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    if isinstance(data, bytes):
        with open(path, 'xb') as f:
            f.write(data)
    else:
        with open(path, 'x', encoding='utf-8') as f:
            f.write(data)


def entry(path):
    try:
        st = os.lstat(path)
    except FileNotFoundError:
        return None
    return (st.st_dev, st.st_ino)


def mode_check():
    lo = entry(MODECHECK + '/ModeCheck_Entry')
    hi = entry(MODECHECK + '/mODEcHECK_eNTRY')
    assert lo is not None
    return 'CI' if hi == lo else 'CS'


RUNNER_TEXT = r'''"""SIMULATED fault injection, written by gka_guard_controls.py: NOT a production path. A python3 shim starts it
instead of `python3 -I - EVIDENCE`. It reads its spec (JSON) from argv[1]; replaces os.lstat, os.stat, os.listdir and
os.path.realpath with tracers that log every call (operation, exact path, call number per operation and path, result) to
$GKA_SIM_LOG and raise OSError(errno) for the spec's faults (operation, exact path, `all` or a list of call numbers);
os.pathconf raises (spec pathconf: oserror) or is traced and left in place (native); then it runs the guard program
read from standard input UNCHANGED, after logging its sha256."""
import errno, hashlib, json, os, sys
spec_path, args = sys.argv[1], sys.argv[2:]
assert len(args) == 3 and args[0] == '-I' and args[1] == '-', ('SIMULATED runner: expected -I - EVIDENCE', args)
spec = json.load(open(spec_path, encoding='utf-8'))
log = open(os.environ['GKA_SIM_LOG'], 'a', buffering=1, encoding='utf-8', errors='backslashreplace')
program = sys.stdin.read()
digest = hashlib.sha256(program.encode('utf-8', 'surrogateescape')).hexdigest()
log.write('SIMULATED ' + spec['label'] + ' guard run; program sha256 ' + digest + '; EVIDENCE ' + repr(args[2]) + '\n')
faults = {(f['op'], f['path']): f for f in spec.get('faults', [])}
counts = {}


def traced(op, real):
    def wrapper(path, *rest, **kw):
        p = os.fsdecode(os.fspath(path))
        key = (op, p)
        n = counts[key] = counts.get(key, 0) + 1
        f = faults.get(key)
        if f is not None and (f['calls'] == 'all' or n in f['calls']):
            if f['errno'] == 'RuntimeError':
                log.write('SIMULATED ' + op + ' ' + repr(p) + ' call ' + str(n) + ': INJECTED RuntimeError\n')
                raise RuntimeError('SIMULATED non-OSError failure of ' + op)
            code = getattr(errno, f['errno'])
            log.write('SIMULATED ' + op + ' ' + repr(p) + ' call ' + str(n) + ': INJECTED ' + f['errno'] + '\n')
            raise OSError(code, os.strerror(code), p)
        try:
            result = real(path, *rest, **kw)
        except OSError as error:
            log.write('SIMULATED ' + op + ' ' + repr(p) + ' call ' + str(n) + ': real error '
                      + errno.errorcode.get(error.errno, str(error.errno)) + '\n')
            raise
        log.write('SIMULATED ' + op + ' ' + repr(p) + ' call ' + str(n) + ': real ok\n')
        return result
    return wrapper


real_pathconf = os.pathconf
os.lstat = traced('lstat', os.lstat)
os.stat = traced('stat', os.stat)
os.listdir = traced('listdir', os.listdir)
os.path.realpath = traced('realpath', os.path.realpath)
if spec.get('pathconf') == 'oserror':
    def pathconf(path, name):
        log.write('SIMULATED pathconf ' + repr(os.fsdecode(os.fspath(path))) + ' name ' + str(name)
                  + ': INJECTED unavailable (OSError EINVAL)\n')
        raise OSError(errno.EINVAL, 'SIMULATED: pathconf unavailable')
else:
    assert spec.get('pathconf') == 'native', spec.get('pathconf')

    def pathconf(path, name):
        p = os.fsdecode(os.fspath(path))
        try:
            value = real_pathconf(path, name)
        except OSError as error:
            log.write('SIMULATED pathconf ' + repr(p) + ' name ' + str(name) + ': real error '
                      + errno.errorcode.get(error.errno, str(error.errno)) + '\n')
            raise
        log.write('SIMULATED pathconf ' + repr(p) + ' name ' + str(name) + ': real ' + repr(value) + '\n')
        return value
os.pathconf = pathconf
if spec.get('version'):
    sys.version_info = tuple(int(x) for x in spec['version'].split('.')) + ('final', 0)
    sys.version = spec['version'] + ' (SIMULATED)'
    log.write('SIMULATED interpreter version reported as ' + spec['version'] + ': INJECTED version\n')
sys.argv = ['-', args[2]]
exec(compile(program, '<stdin>', 'exec'), {'__name__': '__main__', '__builtins__': __builtins__})
'''

FAKE_BODIES = {'exit1': 'exit 1', 'exit2': 'exit 2', 'garbage': "printf '%s' 'Arelative/path'\nexit 0",
               'empty': 'exit 0'}


def subst(s):
    if s is None:
        return None
    return s.replace('@CASE@', CASE).replace('@REP@', REP)


def setup():
    global PATH, PATH_NOPY, RUNNER
    for d in (W, SHIMS, SHIMLOGS, HOME, TMP, MODECHECK, SIMSHIMS, SIMLOGS, NOPY):
        os.makedirs(d)
    di = subprocess.run(['diskutil', 'info', MNT], capture_output=True, text=True)
    with open(OUT + '/diskutil_info.txt', 'x') as f:
        f.write(f'$ diskutil info {MNT}\nexit {di.returncode}\n' + di.stdout + di.stderr)
    say(f'  diskutil info of the image ({MNT}): exit {di.returncode}; {personality(di.stdout)}', console=True)
    mp = mount_point_of(G)
    tried = [mp, '/System/Volumes/Data']
    with open(OUT + '/diskutil_info_scratch.txt', 'x') as f:
        for target in tried:
            ds = subprocess.run(['diskutil', 'info', target], capture_output=True, text=True)
            f.write(f'$ diskutil info {target}\nexit {ds.returncode}\n' + ds.stdout + ds.stderr + '\n')
            say(f'  diskutil info of the scratch volume ({target}; the scratch folder\'s device {os.stat(G).st_dev}, '
                f'this target\'s {os.stat(target).st_dev}): exit {ds.returncode}; {personality(ds.stdout)}', console=True)
    try:
        native = os.pathconf(G, os.pathconf_names.get('PC_CASE_SENSITIVE', 11))
    except OSError as error:
        native = f'OSError {error}'
    say(f'  native case query (_PC_CASE_SENSITIVE) on the scratch folder: {native!r}', console=True)
    put(MODECHECK + '/ModeCheck_Entry', 'the mode-check fixture of gka_guard_controls.py (outside every replica)\n')
    shim = ('#!/bin/sh\n# {tool} shim written by gka_guard_controls.py: records every invocation; never starts a real '
            'toolchain.\nif [ -z "${{GKA_SHIM_LOG:-}}" ]; then echo "SHIM {tool}: GKA_SHIM_LOG unset" >&2; exit 95; fi\n'
            'printf \'%s\\n\' "{tool} $*" >> "$GKA_SHIM_LOG"\nprintf \'%s\\n\' "${{EVIDENCE-<unset>}}" >> '
            '"$GKA_SHIM_LOG.evidence"\n{extra}echo "SHIM {tool}: unexpected invocation: $*" >&2\nexit 96\n')
    lake_extra = ('if [ "$*" = "env lean --version" ]; then echo "' + SHIM_VERSION_LINE + '"; exit 0; fi\n'
                  'if [ "${1:-}" = build ]; then exit 97; fi\n')
    for t, extra in (('lean', ''), ('lake', lake_extra)):
        p = SHIMS + '/' + t
        put(p, shim.format(tool=t, extra=extra))
        os.chmod(p, 0o755)
    pydir = os.path.dirname(sys.executable)
    rest = os.pathsep.join([pydir, '/usr/bin', '/bin'])
    PATH = SHIMS + os.pathsep + rest
    for t in ('dirname', 'grep'):
        os.symlink('/usr/bin/' + t, NOPY + '/' + t)
    PATH_NOPY = os.pathsep.join([SHIMS, NOPY, '/bin'])
    assert shutil.which('lean', path=rest) is None and shutil.which('lake', path=rest) is None, 'lean/lake reachable'
    assert shutil.which('lake', path=PATH) == SHIMS + '/lake' and shutil.which('lean', path=PATH) == SHIMS + '/lean'
    assert shutil.which('python3', path=PATH) == pydir + '/python3', shutil.which('python3', path=PATH)
    assert shutil.which('sh', path=PATH) == '/bin/sh' and shutil.which('sh', path=PATH_NOPY) == '/bin/sh'
    assert shutil.which('python3', path=PATH_NOPY) is None, 'python3 reachable in the no-python PATH'
    for t in ('dirname', 'grep', 'mkdir', 'cat'):
        assert shutil.which(t, path=PATH_NOPY), t
    say(f'  PATH of every run: {PATH}', console=True)
    say(f'  PATH without python3 (K16.S11a): {PATH_NOPY}', console=True)
    RUNNER = SIMSHIMS + '/sim_runner_gka.py'
    put(RUNNER, RUNNER_TEXT)
    # every directory above the case folder: none may hold toolchain.txt, or the expectations would change
    d = CASE
    while True:
        d = os.path.dirname(d)
        assert entry(d + ('/toolchain.txt' if d != '/' else 'toolchain.txt')) is None, f'{d} holds toolchain.txt'
        if d == '/':
            break
    say('  no directory above the case folder holds toolchain.txt (checked up to /)', console=True)
    first = mode_check()
    say(f'  independent mode check (outside every replica): {first}' + ('' if first == MODE else
        f'  <-- DIFFERS from the label {MODE}'), console=True)
    assert first == MODE, 'the image mode differs from its label'


# ------------------------------------------------------------------------------------------------------ fixtures
def fx_outside_parts():
    s = REP + '/scratch'
    os.makedirs(s + '/sub')
    put(s + '/plain/toolchain.txt', 'stand-in toolchain record (a marker-only directory outside docs/)\n')
    put(s + '/plain2/toolchain.txt', 'stand-in toolchain record (a marker directory with a subdirectory)\n')
    os.makedirs(s + '/plain2/sub')
    os.makedirs(s + '/marker_dir/toolchain.txt')
    os.makedirs(s + '/marker_link')
    os.symlink('../plain/toolchain.txt', s + '/marker_link/toolchain.txt')
    os.makedirs(s + '/marker_dangling')
    os.symlink('nowhere', s + '/marker_dangling/toolchain.txt')
    put(s + '/file.txt', 'an ordinary file\n')
    os.makedirs(s + '/existing_dir')
    put(s + '/existing_file', 'an existing file\n')
    os.symlink('existing_dir', s + '/link_dir')
    os.symlink('existing_file', s + '/link_file')
    os.symlink('nowhere', s + '/dangling')
    put(s + '/completed_run/toolchain.txt', 'toolchain record left by a completed run\n')
    os.symlink('loop', s + '/loop')
    os.symlink('nowhere_dir', s + '/dangle_parent')
    os.makedirs(s + '/locked/inner')
    os.makedirs(s + '/noexec')
    put(s + '/foo_evidence/standin.txt', 'an _evidence directory outside docs/, no marker (r3)\n')
    e = REP + '/elsewhere'
    os.makedirs(e)
    os.symlink('../docs/m6_evidence', e + '/to_m6')
    os.symlink('../docs/m6_evidence/l1', e + '/to_m6_sub')
    os.symlink('../scratch/completed_run', e + '/to_run')
    os.symlink('link2', e + '/link1')
    os.symlink('../docs/m6_evidence', e + '/link2')
    os.symlink('../' + ARCH, e + '/to_arch')
    os.makedirs(REP + '/x')
    os.makedirs(OUTS + '/plain_out')
    os.makedirs(OUTS + '/scratch_out')
    os.symlink('../replica', OUTS + '/to_replica')
    os.symlink('../replica/docs', OUTS + '/to_docs')


def fx_docs_std(arch='both'):
    D = REP + '/docs'
    os.makedirs(D)
    m6 = REP + '/' + M6E
    put(m6 + '/toolchain.txt', 'stand-in toolchain record of a frozen-M6-shaped archive\n')
    put(m6 + '/kernel_axiom_audit.txt', 'stand-in\n')
    put(m6 + '/theorem_statements.txt', 'stand-in\n')
    put(m6 + '/l1/l2/standin.txt', 'two levels deep, no marker of its own\n')
    put(m6 + '/p1/p2/p3/p4/p5/standin.txt', 'five levels deep, no marker of its own\n')
    a = REP + '/' + ARCH
    put(a + '/standin.txt', 'stand-in file of the F2/F3 archive\n')
    if arch == 'both':
        put(a + '/toolchain.txt', 'stand-in toolchain record of the F2/F3 archive\n')
    if arch in ('both', 'focused'):
        put(a + '/focused/toolchain.txt', 'stand-in toolchain record of the focused run\n')
    put(a + '/focused/plateau_slide_failure_theorem_statements.txt', 'stand-in\n')
    put(a + '/nanoda/x/standin.txt', 'stand-in\n')
    put(D + '/plain/toolchain.txt', 'stand-in toolchain record (a marker-only directory under docs/)\n')
    put(D + '/plain2/toolchain.txt', 'stand-in toolchain record (with a subdirectory)\n')
    os.makedirs(D + '/plain2/sub')
    os.makedirs(D + '/marker_dir/toolchain.txt')
    os.makedirs(D + '/marker_link')
    os.symlink('../plain/toolchain.txt', D + '/marker_link/toolchain.txt')
    os.makedirs(D + '/marker_dangling')
    os.symlink('nowhere', D + '/marker_dangling/toolchain.txt')
    put(D + '/ordinary/unrelated.txt', 'an unrelated file in an ordinary directory\n')
    os.symlink('../scratch', D + '/to_scratch')
    os.symlink(OUTS + '/plain_out', D + '/to_outside')


def fx_populated80():
    fx_docs_std('both')
    fx_outside_parts()
    for i, name in enumerate(H):
        put(REP + '/' + name + '/standin.txt', f'stand-in for {name} (reserved entry {i + 1} of 80), no marker\n')
    os.makedirs(REP + '/' + M6C + '/deep')


def fx_hyphen():
    fx_docs_std('both')
    fx_outside_parts()
    for leaf in HYPHENS:
        os.makedirs(REP + '/' + leaf)
        os.makedirs(REP + '/scratch/' + leaf)


def fx_k8sibling():
    fx_docs_std('both')
    fx_outside_parts()
    p = REP + '/docs/M6_EVIDENCE'
    assert entry(p) is None, 'docs/M6_EVIDENCE already names an entry: not a case-sensitive volume'
    put(p + '/standin.txt', 'a genuinely distinct case-sensitive sibling of docs/m6_evidence, no marker\n')


def fx_digit():
    os.makedirs(REP + '/docs/20261201')
    fx_outside_parts()


def fx_emptydocs():
    os.makedirs(REP + '/docs')
    fx_outside_parts()


def fx_lettered():
    put(REP + '/docs/ordinary_parent/unrelated.txt', 'an unrelated file in an ordinary parent\n')
    fx_outside_parts()


def fx_reservedlink_in():
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/docs/plain_target/standin.txt', 'the target of a reserved name that is a link, no marker\n')
    os.symlink('plain_target', REP + '/' + M6C)


def fx_reservedlink_out():
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/scratch/target/standin.txt', 'the target outside docs/ of a reserved name that is a link\n')
    os.symlink('../scratch/target', REP + '/' + M6C)


def fx_docslink():
    R = REP + '/real_docs'
    put(R + '/m6_evidence/toolchain.txt', 'stand-in toolchain record (docs/ reached through a link)\n')
    put(R + '/ordinary/unrelated.txt', 'an unrelated file\n')
    put(R + '/foo_evidence/standin.txt', 'an _evidence directory without a marker\n')
    os.symlink('real_docs', REP + '/docs')
    fx_outside_parts()


def fx_nodocs():
    put(REP + '/x_evidence/standin.txt', 'an _evidence directory in a replica without docs/ (r3)\n')
    fx_outside_parts()


def fx_docsfile():
    put(REP + '/docs', 'docs is a regular file in this replica (r3)\n')
    fx_outside_parts()


def fx_docsloop():
    os.symlink('docs', REP + '/docs')
    fx_outside_parts()


def fx_k17():
    """Phase 1b, group K17: archives of docs/ that are links, and archive identities off the docs/ chain."""
    fx_docs_std('both')
    fx_outside_parts()
    D, S, E = REP + '/docs', REP + '/scratch', REP + '/elsewhere'
    put(S + '/rtarget/standin.txt', 'the target of a reserved name that is a link out of docs/ (K17), no marker\n')
    os.makedirs(S + '/rtarget/deep')
    os.symlink('../scratch/rtarget', REP + '/' + M6C)
    put(S + '/etarget/standin.txt', 'the target of an _evidence link in docs/ (K17), no marker\n')
    os.makedirs(S + '/etarget/deep')
    os.symlink('../scratch/etarget', D + '/k17_link_evidence')
    put(S + '/utarget/standin.txt', 'the target of an _EVIDENCE link in docs/ (K17), no marker\n')
    os.makedirs(S + '/utarget/deep')
    os.symlink('../scratch/utarget', D + '/k17_upper_EVIDENCE')
    os.symlink('../docs/m6_collision_paper_scratch_archive', E + '/to_reserved_link')
    os.symlink('../docs/k17_link_evidence', E + '/to_evidence_link')
    os.symlink('../docs/k17_upper_EVIDENCE', E + '/to_upper_link')
    put(D + '/k17_archive_evidence/standin.txt', 'an archive inside docs/ without a marker (K17)\n')
    os.symlink('k17_archive_evidence', D + '/parity_certificate_evidence')
    os.symlink('nowhere_k17', D + '/one_lap_realisation_evidence')
    os.symlink('nowhere_k17_2', D + '/k17_dangling_evidence')
    put(D + '/k17_file_evidence', 'a regular file whose name ends in _evidence (K17)\n')
    put(S + '/rtarget_sibling/standin.txt', 'an ordinary directory beside an archive target (K17)\n')
    # (mine, after r5) _evidence names deeper than the entries of docs/: a directory (the name rule), a link out of
    # docs/ (the stated limit), a link out of docs/ whose target holds the marker
    put(D + '/ordinary/deep_evidence/standin.txt', 'an _evidence directory deeper than the entries of docs/ (K17)\n')
    put(S + '/dtarget/standin.txt', 'the target of a deeper _evidence link out of docs/ (K17), no marker\n')
    os.symlink('../../scratch/dtarget', D + '/ordinary/deep_link_evidence')
    put(S + '/dtarget2/toolchain.txt', 'the target of a deeper _evidence link out of docs/, with a marker (K17)\n')
    os.symlink('../../scratch/dtarget2', D + '/ordinary/deep_marked_evidence')


def fx_k17up():
    """(mine) an archive name of docs/ that leads up to the replica root."""
    fx_docs_std('both')
    fx_outside_parts()
    os.symlink('..', REP + '/docs/k17_up_evidence')


def fx_k17loop():
    """(mine) a reserved name that is a symlink loop: an ACTUAL ELOOP for G3b."""
    fx_docs_std('both')
    fx_outside_parts()
    os.symlink('m6_collision_paper_scratch_archive', REP + '/' + M6C)


def fx_k17notdir():
    """(mine) an _evidence link through a regular file: an ACTUAL ENOTDIR for G3b."""
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/docs/k17_plainfile', 'a regular file (K17)\n')
    os.symlink('k17_plainfile/x', REP + '/docs/k17_notdir_evidence')


# ------------------------------------------------------------------------------------------------------ K18 (nsc)
def fx_k18_nested():
    """brief_nsc.md C2, group K18: a link docs/ordinary/deep_link_evidence to an unmarked directory outside docs/
    (K17.N2's shape) whose target holds sub/ (an existing deeper parent); two further aliases of that target (a link
    elsewhere, and a link in docs/ that is not an archive name); an external sibling of the target; an archive name
    inside an archive (docs/top_evidence/inner_link_evidence, a link out of docs/); and (mine) a nested _evidence link
    to a plain directory of docs/, a dangling nested _evidence link and a nested _evidence file."""
    D, S, E = REP + '/docs', REP + '/scratch', REP + '/elsewhere'
    put(S + '/dtarget/standin.txt', 'the unmarked target of the nested link docs/ordinary/deep_link_evidence (K18)\n')
    os.makedirs(S + '/dtarget/sub')
    os.symlink('../../scratch/dtarget', D + '/ordinary/deep_link_evidence')
    os.symlink('../scratch/dtarget', E + '/to_dtarget')
    os.symlink('../../scratch/dtarget', D + '/ordinary/dtarget_alias')
    os.makedirs(S + '/dsibling')
    put(D + '/top_evidence/standin.txt', 'an archive in docs/ without a marker, holding an archive link (K18)\n')
    put(S + '/itarget/standin.txt', 'the unmarked target of docs/top_evidence/inner_link_evidence (K18)\n')
    os.symlink('../../scratch/itarget', D + '/top_evidence/inner_link_evidence')
    put(D + '/plainarch/standin.txt', 'a plain directory of docs/, the target of a nested _evidence link (K18)\n')
    os.symlink('../plainarch', D + '/ordinary/in_link_evidence')
    os.symlink('nowhere_k18', D + '/ordinary/dang_evidence')
    put(D + '/ordinary/file_evidence', 'a regular file whose name ends in _evidence, nested (K18)\n')


def fx_k18():
    fx_docs_std('both')
    fx_outside_parts()
    fx_k18_nested()


def fx_k18cycles():
    """K18: directory links in docs/ that are not archive names, beside the nested archive link: one to an ancestor
    (docs/ordinary itself), a ring of two links, one to the replica root."""
    fx_k18()
    D = REP + '/docs'
    os.symlink('../ordinary', D + '/ordinary/loop')
    os.symlink('lb', D + '/ordinary/la')
    os.symlink('la', D + '/ordinary/lb')
    os.symlink('../..', D + '/ordinary/up')


def fx_k18mixed():
    """K18: mixed-case suffixes: docs/ordinary/Deep_Link_EVIDENCE, a link out of docs/, and docs/ordinary/Real_Evidence,
    a real directory."""
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/scratch/mtarget/standin.txt', 'the unmarked target of docs/ordinary/Deep_Link_EVIDENCE (K18)\n')
    os.symlink('../../scratch/mtarget', REP + '/docs/ordinary/Deep_Link_EVIDENCE')
    put(REP + '/docs/ordinary/Real_Evidence/standin.txt', 'a real nested directory with a mixed-case suffix (K18)\n')


def fx_k18deep_real():
    """K18: an archive name four levels down, a real directory (with an inner directory)."""
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/docs/a/b/c/d_evidence/standin.txt', 'an archive four levels down, a real directory (K18)\n')
    os.makedirs(REP + '/docs/a/b/c/d_evidence/inner')


def fx_k18deep_link():
    """K18: the same name four levels down as a link to an unmarked directory outside docs/."""
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/scratch/d4target/standin.txt', 'the unmarked target of docs/a/b/c/d_evidence (K18)\n')
    os.makedirs(REP + '/docs/a/b/c')
    os.symlink('../../../../scratch/d4target', REP + '/docs/a/b/c/d_evidence')


def fx_k18twins():
    """K18 (CS only): two real directories whose names differ only in case."""
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/docs/ordinary/Twin_evidence/standin.txt', 'one of two case-distinct twins (K18)\n')
    assert entry(REP + '/docs/ordinary/twin_evidence') is None, 'docs/ordinary/twin_evidence exists: not case-sensitive'
    put(REP + '/docs/ordinary/twin_evidence/standin.txt', 'the other of two case-distinct twins (K18)\n')


def fx_k18twin_ci():
    """K18 (CI only): the one directory that both spellings name."""
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/docs/ordinary/Twin_evidence/standin.txt', 'the one twin of a case-insensitive volume (K18)\n')


def fx_k18ring():
    """K18: a nested link named ring_evidence that points at itself (its stat gives ELOOP)."""
    fx_docs_std('both')
    fx_outside_parts()
    os.symlink('ring_evidence', REP + '/docs/ordinary/ring_evidence')


def fx_k18cyc():
    """K18: a nested link cyc_evidence that points at its own parent directory, docs/ordinary."""
    fx_docs_std('both')
    fx_outside_parts()
    os.makedirs(REP + '/docs/ordinary/k18sub')
    os.symlink('.', REP + '/docs/ordinary/cyc_evidence')


def fx_k18locked():
    """K18: a subdirectory of docs/ that a run cannot list (the case sets its mode to 000 for the run only)."""
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/docs/ordinary/locked_sub/standin.txt', 'inside a directory made unlistable for the run (K18)\n')


def fx_k18notdir():
    """(mine) a nested _evidence link through a regular file: an ACTUAL ENOTDIR from its stat."""
    fx_docs_std('both')
    fx_outside_parts()
    os.symlink('unrelated.txt/x', REP + '/docs/ordinary/nd_evidence')


def fx_k18limit():
    """K18, the limit H5: docs/plain_link and docs/plain_link2 lead out of docs/ to directories that hold x_evidence
    (unmarked, and marked)."""
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/scratch/plout/x_evidence/standin.txt', 'an _evidence directory reached only through a link (K18)\n')
    os.symlink('../scratch/plout', REP + '/docs/plain_link')
    put(REP + '/scratch/plout2/x_evidence/toolchain.txt', 'the marker of an _evidence directory reached only through '
                                                           'a link (K18)\n')
    os.symlink('../scratch/plout2', REP + '/docs/plain_link2')


def fx_k18linkarch():
    """(mine) an _evidence link of docs/ whose target holds a further _evidence link out of that target."""
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/scratch/ttarget/standin.txt', 'the unmarked target of docs/top_link_evidence (K18)\n')
    os.symlink('../scratch/ttarget', REP + '/docs/top_link_evidence')
    put(REP + '/scratch/itarget2/standin.txt', 'the unmarked target of an _evidence link inside that target (K18)\n')
    os.symlink('../itarget2', REP + '/scratch/ttarget/inner_evidence')


def fx_k18into():
    """(mine) a plain link INTO docs/ (not an archive name) with an archive name beyond it: docs/into_link -> docs/a2,
    which holds x_evidence/ (unmarked); physically docs/a2/x_evidence, so the discovery finds it."""
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/docs/a2/x_evidence/standin.txt', 'an archive that a link into docs/ also reaches (K18)\n')
    os.symlink('a2', REP + '/docs/into_link')


def fx_k18up():
    """(mine) a nested _evidence link that leads up to the replica root."""
    fx_docs_std('both')
    fx_outside_parts()
    os.symlink('../..', REP + '/docs/ordinary/up_evidence')


def fx_k18noexec():
    """(mine) a subdirectory of docs/ that a run can list but not search (the case sets its mode to 0o444 for the run
    only): an ACTUAL EACCES on the lstat of its entry."""
    fx_docs_std('both')
    fx_outside_parts()
    put(REP + '/docs/ordinary/noexec_sub/standin.txt', 'inside a directory made unsearchable for the run (K18)\n')


def fx_k18statfail():
    """(mine) a nested _evidence link into a directory that a run cannot search (scratch/locked, mode 0o600 for the
    run only): an ACTUAL EACCES on the stat of the discovery."""
    fx_docs_std('both')
    fx_outside_parts()
    os.symlink('../../scratch/locked/inner', REP + '/docs/ordinary/locked_link_evidence')


def k18_cases():
    """brief_nsc.md C2, group K18 (nested archive names); every case on both modes unless `modes` says otherwise. The
    base is the placed script (v2), the candidate the repair. ACTUAL unless it carries `sim` (SIMULATED: a labelled
    fault injected into named lookups) or `trace` (TRACED: the runner without any fault)."""
    K = 'K18'
    R = lambda rel: 'replica/' + rel
    arc = lambda label: ["the directory of the archive '" + label + "'"]
    N2L = 'docs/ordinary/deep_link_evidence'
    cs = []
    for cid, ev, place, mine in (
            ('N2.1.through-the-nested-link', N2L + '/new', 'scratch/dtarget/new', False),
            ('N2.2.target-directly-relative', 'scratch/dtarget/new', 'scratch/dtarget/new', False),
            ('N2.3.target-directly-absolute', '@CASE@/replica/scratch/dtarget/new', 'scratch/dtarget/new', False),
            ('N2.4.second-alias-elsewhere', 'elsewhere/to_dtarget/new', 'scratch/dtarget/new', False),
            ('N2.5.second-alias-in-docs-not-an-archive-name', 'docs/ordinary/dtarget_alias/new', 'scratch/dtarget/new',
             False),
            ('N2.6.nested-link-through-an-alias-of-docs', '@CASE@/outside/to_docs/ordinary/deep_link_evidence/new',
             'scratch/dtarget/new', True),
            ('D1.deeper-parent-through-the-nested-link', N2L + '/sub/new', 'scratch/dtarget/sub/new', False),
            ('D2.deeper-parent-in-the-target', 'scratch/dtarget/sub/new', 'scratch/dtarget/sub/new', False),
            ('D3.deeper-parent-in-the-target-absolute', '@CASE@/replica/scratch/dtarget/sub/new',
             'scratch/dtarget/sub/new', True),
            ('D4.deeper-parent-through-the-second-alias', 'elsewhere/to_dtarget/sub/new', 'scratch/dtarget/sub/new',
             True)):
        cs.append(C(f'K18.{cid}', K, 'k18', ev, Ac(R(place)), Rc('archive'), names={'cand': arc(N2L)}, mine=mine))
    cs += [C('K18.I1.archive-in-an-archive:target-directly', K, 'k18', 'scratch/itarget/new',
             Ac(R('scratch/itarget/new')), Rc('archive'), names={'cand': arc('docs/top_evidence/inner_link_evidence')}),
           C('K18.I2.archive-in-an-archive:through-the-inner-link', K, 'k18', 'docs/top_evidence/inner_link_evidence/new',
             Ac(R('scratch/itarget/new')), Rc('archive'), names={'cand': arc('docs/top_evidence/inner_link_evidence')},
             mine=True),
           C('K18.I3.archive-in-an-archive:the-outer-archive', K, 'k18', 'docs/top_evidence/new', Rc('archive'),
             Rc('archive'), names=arc('docs/top_evidence'), mine=True),
           C('K18.O1.external-sibling-of-the-target:relative', K, 'k18', 'scratch/dsibling/new',
             Ac(R('scratch/dsibling/new')), Ac(R('scratch/dsibling/new'))),
           C('K18.O2.external-sibling-of-the-target:absolute', K, 'k18', '@CASE@/replica/scratch/dsibling/new',
             Ac(R('scratch/dsibling/new')), Ac(R('scratch/dsibling/new'))),
           C('K18.O3.fresh-plain-directory-under-docs-ordinary', K, 'k18', 'docs/ordinary/k18_fresh',
             Ac(R('docs/ordinary/k18_fresh')), Ac(R('docs/ordinary/k18_fresh'))),
           C('K18.O4.fresh-name-beside-the-target', K, 'k18', 'scratch/k18_beside', Ac(R('scratch/k18_beside')),
             Ac(R('scratch/k18_beside')), mine=True),
           C('K18.P1.nested-link-to-a-directory-of-docs:that-directory', K, 'k18', 'docs/plainarch/new',
             Ac(R('docs/plainarch/new')), Rc('archive'), names={'cand': arc('docs/ordinary/in_link_evidence')},
             mine=True),
           C('K18.P2.nested-link-to-a-directory-of-docs:through-the-link', K, 'k18', 'docs/ordinary/in_link_evidence/new',
             Ac(R('docs/plainarch/new')), Rc('archive'), names={'cand': arc('docs/ordinary/in_link_evidence')},
             mine=True),
           C('K18.G1.at-a-dangling-nested-_evidence-link', K, 'k18', 'docs/ordinary/dang_evidence', Rc('exists'),
             Rc('exists'), mine=True),
           C('K18.G2.beneath-a-dangling-nested-_evidence-link', K, 'k18', 'docs/ordinary/dang_evidence/new',
             Rc('parent'), Rc('parent'), mine=True),
           C('K18.G3.beneath-a-nested-_evidence-file', K, 'k18', 'docs/ordinary/file_evidence/new', Rc('parent'),
             Rc('parent'), mine=True)]
    cs += [C('K18.M1.mixed-case-link-suffix:through-the-link', K, 'k18mixed', 'docs/ordinary/Deep_Link_EVIDENCE/new',
             Ac(R('scratch/mtarget/new')), Rc('archive'), names={'cand': arc('docs/ordinary/Deep_Link_EVIDENCE')}),
           C('K18.M2.mixed-case-link-suffix:target-directly', K, 'k18mixed', 'scratch/mtarget/new',
             Ac(R('scratch/mtarget/new')), Rc('archive'), names={'cand': arc('docs/ordinary/Deep_Link_EVIDENCE')},
             mine=True),
           C('K18.M3.mixed-case-real-suffix:child', K, 'k18mixed', 'docs/ordinary/Real_Evidence/new', Rc('archive'),
             Rc('archive'), names={'base': ['whose name ends in _evidence'], 'cand': arc('docs/ordinary/Real_Evidence')}),
           C('K18.M4.mixed-case-real-suffix:lower-case-spelling', K, 'k18mixed', 'docs/ordinary/real_evidence/new',
             per_mode(Rc('parent'), Rc('archive')), per_mode(Rc('parent'), Rc('archive')), mine=True)]
    cs += [C('K18.L1.four-levels-down-real:child', K, 'k18deep_real', 'docs/a/b/c/d_evidence/new', Rc('archive'),
             Rc('archive'), names={'base': ['whose name ends in _evidence'], 'cand': arc('docs/a/b/c/d_evidence')}),
           C('K18.L2.four-levels-down-real:deeper-parent', K, 'k18deep_real', 'docs/a/b/c/d_evidence/inner/new',
             Rc('archive'), Rc('archive'), names={'cand': arc('docs/a/b/c/d_evidence')}, mine=True),
           C('K18.L3.four-levels-down-link:through-the-link', K, 'k18deep_link', 'docs/a/b/c/d_evidence/new',
             Ac(R('scratch/d4target/new')), Rc('archive'), names={'cand': arc('docs/a/b/c/d_evidence')}),
           C('K18.L4.four-levels-down-link:target-directly', K, 'k18deep_link', 'scratch/d4target/new',
             Ac(R('scratch/d4target/new')), Rc('archive'), names={'cand': arc('docs/a/b/c/d_evidence')})]
    cs += [C('K18.H1.case-distinct-twins:child-of-Twin_evidence', K, 'k18twins', 'docs/ordinary/Twin_evidence/new',
             Rc('archive'), Rc('archive'), modes=('CS',), names_absent=['ordinary/twin_evidence'],
             names={'base': ["/docs/ordinary/Twin_evidence'"], 'cand': arc('docs/ordinary/Twin_evidence')}),
           C('K18.H2.case-distinct-twins:child-of-twin_evidence', K, 'k18twins', 'docs/ordinary/twin_evidence/new',
             Rc('archive'), Rc('archive'), modes=('CS',), names_absent=['ordinary/Twin_evidence'],
             names={'base': ["/docs/ordinary/twin_evidence'"], 'cand': arc('docs/ordinary/twin_evidence')}),
           C('K18.H3.case-distinct-twins:fresh-third-spelling-as-leaf', K, 'k18twins', 'docs/ordinary/TWIN_EVIDENCE',
             Ac(R('docs/ordinary/TWIN_EVIDENCE')), Ac(R('docs/ordinary/TWIN_EVIDENCE')), modes=('CS',)),
           C('K18.H4.one-twin:variant-spelling-as-leaf', K, 'k18twin_ci', 'docs/ordinary/TWIN_EVIDENCE', Rc('exists'),
             Rc('exists'), modes=('CI',)),
           C('K18.H5.one-twin:child-through-the-variant-spelling', K, 'k18twin_ci', 'docs/ordinary/twin_evidence/new',
             Rc('archive'), Rc('archive'), modes=('CI',), names={'cand': arc('docs/ordinary/Twin_evidence')},
             mine=True)]
    cs += [C('K18.C1.links-in-docs:scratch-destination', K, 'k18cycles', 'scratch/k18_cyc_new',
             Ac(R('scratch/k18_cyc_new')), Ac(R('scratch/k18_cyc_new'))),
           C('K18.C2.links-in-docs:fresh-docs-destination', K, 'k18cycles', 'docs/ordinary/k18_cyc_fresh',
             Ac(R('docs/ordinary/k18_cyc_fresh')), Ac(R('docs/ordinary/k18_cyc_fresh'))),
           C('K18.C3.links-in-docs:the-N2-destination', K, 'k18cycles', N2L + '/new', Ac(R('scratch/dtarget/new')),
             Rc('archive'), names={'cand': arc(N2L)}),
           C('K18.C4.links-in-docs:through-the-ancestor-link', K, 'k18cycles', 'docs/ordinary/loop/loop/k18_via_loop',
             Ac(R('docs/ordinary/k18_via_loop')), Ac(R('docs/ordinary/k18_via_loop')), mine=True),
           C('K18.C5.links-in-docs:through-the-root-link', K, 'k18cycles', 'docs/ordinary/up/scratch/k18_via_up',
             Ac(R('scratch/k18_via_up')), Ac(R('scratch/k18_via_up')), mine=True),
           C('K18.C6.links-in-docs:the-target-through-the-root-link', K, 'k18cycles',
             'docs/ordinary/up/scratch/dtarget/new', Ac(R('scratch/dtarget/new')), Rc('archive'),
             names={'cand': arc(N2L)}, mine=True)]
    for cid, fx in (('W1.trace:links-in-docs', 'k18cycles'), ('W2.trace:the-80-reserved-archives', 'populated80'),
                    ('W3.trace:nested-archives', 'k18')):
        cs.append(C(f'K18.{cid}', K, fx, 'scratch/k18_trace_new', Ac(R('scratch/k18_trace_new')),
                    Ac(R('scratch/k18_trace_new')), sim=sim(f'K18 {cid} (TRACED: no fault injected)'), trace=True,
                    mine=True))
    cs += [C('K18.R1.self-link-ring_evidence:scratch', K, 'k18ring', 'scratch/k18_ring_new',
             Ac(R('scratch/k18_ring_new')), Rc('lookup'), names={'cand': ['ELOOP', 'ring_evidence']}),
           C('K18.R2.self-link-ring_evidence:fresh-docs', K, 'k18ring', 'docs/k18_ring_docs',
             Ac(R('docs/k18_ring_docs')), Rc('lookup'), names={'cand': ['ELOOP', 'ring_evidence']}),
           C('K18.Y1.cyc_evidence-to-its-parent:fresh-child', K, 'k18cyc', 'docs/ordinary/k18_cyc_child',
             Ac(R('docs/ordinary/k18_cyc_child')), Rc('archive'), names={'cand': arc('docs/ordinary/cyc_evidence')}),
           C('K18.Y2.cyc_evidence-to-its-parent:through-the-link', K, 'k18cyc', 'docs/ordinary/cyc_evidence/new',
             Ac(R('docs/ordinary/new')), Rc('archive'), names={'cand': arc('docs/ordinary/cyc_evidence')}),
           C('K18.Y3.cyc_evidence-to-its-parent:deeper', K, 'k18cyc', 'docs/ordinary/k18sub/new',
             Ac(R('docs/ordinary/k18sub/new')), Rc('archive'), names={'cand': arc('docs/ordinary/cyc_evidence')},
             mine=True),
           C('K18.Y4.cyc_evidence-to-its-parent:scratch', K, 'k18cyc', 'scratch/k18_cyc_scratch',
             Ac(R('scratch/k18_cyc_scratch')), Ac(R('scratch/k18_cyc_scratch'))),
           C('K18.Y5.cyc_evidence-to-its-parent:fresh-docs-elsewhere', K, 'k18cyc', 'docs/k18_cyc_other',
             Ac(R('docs/k18_cyc_other')), Ac(R('docs/k18_cyc_other')), mine=True),
           C('K18.U1.unlistable-subdirectory:scratch', K, 'k18locked', 'scratch/k18_locked_new',
             Ac(R('scratch/k18_locked_new')), Rc('lookup'), chmods=[('replica/docs/ordinary/locked_sub', 0o000)],
             names={'cand': ['EACCES', 'locked_sub']}),
           C('K18.U2.unlistable-subdirectory:fresh-docs', K, 'k18locked', 'docs/k18_locked_docs',
             Ac(R('docs/k18_locked_docs')), Rc('lookup'), chmods=[('replica/docs/ordinary/locked_sub', 0o000)],
             names={'cand': ['EACCES', 'locked_sub']}),
           C('K18.T1.nested-_evidence-link-through-a-file:scratch', K, 'k18notdir', 'scratch/k18_notdir_new',
             Ac(R('scratch/k18_notdir_new')), Rc('lookup'), names={'cand': ['ENOTDIR', 'nd_evidence']}, mine=True)]
    NL = '@REP@/' + N2L
    for dkind, ev in (('scratch', 'scratch/k18_sim'), ('docs', 'docs/k18_sim_docs')):
        cs.append(C(f'K18.S-nested-listing-EIO-{dkind}', K, 'k18', ev, Ac(R(ev)), Rc('lookup'),
                    sim=sim(f'K18 EIO on the listing of docs/ordinary ({dkind})',
                            [fault('listdir', '@REP@/docs/ordinary', 'EIO')]),
                    names={'cand': ['EIO', 'docs/ordinary']}, fault_not_reached={'base': True}))
        for code_name in ('EACCES', 'EIO'):
            cs.append(C(f'K18.S-nested-lstat-{code_name}-{dkind}', K, 'k18', ev, Ac(R(ev)), Rc('lookup'),
                        sim=sim(f'K18 {code_name} on the lstat of {N2L} ({dkind})', [fault('lstat', NL, code_name)]),
                        names={'cand': [code_name, 'deep_link_evidence']}, fault_not_reached={'base': True}))
        cs.append(C(f'K18.S-nested-lstat-ENOENT-{dkind}', K, 'k18', ev, Ac(R(ev)), Ac(R(ev)),
                    sim=sim(f'K18 ENOENT (vanished) on the lstat of {N2L} ({dkind})', [fault('lstat', NL, 'ENOENT')]),
                    fault_not_reached={'base': True}, forbid={'cand': [('stat', NL)]}))
        for code_name in ('EACCES', 'EIO', 'ELOOP'):
            cs.append(C(f'K18.S-nested-stat-{code_name}-{dkind}', K, 'k18', ev, Ac(R(ev)), Rc('lookup'),
                        sim=sim(f'K18 {code_name} on the stat through {N2L} ({dkind})', [fault('stat', NL, code_name)]),
                        names={'cand': [code_name, 'deep_link_evidence']}, fault_not_reached={'base': True}))
    cs += [C('K18.LIM1.limit:archive-name-reached-only-through-a-plain-link', K, 'k18limit',
             'docs/plain_link/x_evidence/new', Ac(R('scratch/plout/x_evidence/new')),
             Ac(R('scratch/plout/x_evidence/new'))),
           C('K18.LIM2.limit:the-same-with-a-marker-in-the-target', K, 'k18limit', 'docs/plain_link2/x_evidence/new',
             Rc('marker'), Rc('marker')),
           C('K18.LIM3.limit:the-same-directory-spelled-physically', K, 'k18limit', 'scratch/plout/x_evidence/new',
             Ac(R('scratch/plout/x_evidence/new')), Ac(R('scratch/plout/x_evidence/new')), mine=True),
           C('K18.Z1.archive-link-holding-an-archive-link:beneath-the-outer-link', K, 'k18linkarch',
             'docs/top_link_evidence/new', Rc('archive'), Rc('archive'), names=arc('docs/top_link_evidence'),
             mine=True),
           C('K18.Z2.archive-link-holding-an-archive-link:through-both-links (limit)', K, 'k18linkarch',
             'docs/top_link_evidence/inner_evidence/new', Ac(R('scratch/itarget2/new')),
             Ac(R('scratch/itarget2/new')), mine=True),
           C('K18.Z3.archive-link-holding-an-archive-link:the-inner-target (limit)', K, 'k18linkarch',
             'scratch/itarget2/new', Ac(R('scratch/itarget2/new')), Ac(R('scratch/itarget2/new')), mine=True)]
    cs += [C('K18.IN1.link-into-docs-then-an-archive-name:through-the-link', K, 'k18into',
             'docs/into_link/x_evidence/new', Rc('archive'), Rc('archive'), mine=True,
             names={'base': ['whose name ends in _evidence'], 'cand': arc('docs/a2/x_evidence')}),
           C('K18.IN2.link-into-docs-then-an-archive-name:physically', K, 'k18into', 'docs/a2/x_evidence/new',
             Rc('archive'), Rc('archive'), mine=True,
             names={'base': ['whose name ends in _evidence'], 'cand': arc('docs/a2/x_evidence')}),
           C('K18.UP1.nested-_evidence-link-to-the-replica-root:scratch', K, 'k18up', 'scratch/k18up_new',
             Ac(R('scratch/k18up_new')), Rc('archive'), names={'cand': arc('docs/ordinary/up_evidence')}, mine=True),
           C('K18.UP2.nested-_evidence-link-to-the-replica-root:outside-the-replica', K, 'k18up',
             '@CASE@/outside/scratch_out/k18up_new', Ac('outside/scratch_out/k18up_new'),
             Ac('outside/scratch_out/k18up_new'), mine=True),
           C('K18.U3.unsearchable-subdirectory:scratch', K, 'k18noexec', 'scratch/k18_noexec_new',
             Ac(R('scratch/k18_noexec_new')), Rc('lookup'), chmods=[('replica/docs/ordinary/noexec_sub', 0o444)],
             names={'cand': ['EACCES', 'noexec_sub', '(lstat)']}, mine=True),
           C('K18.U4.unsearchable-subdirectory:fresh-docs', K, 'k18noexec', 'docs/k18_noexec_docs',
             Ac(R('docs/k18_noexec_docs')), Rc('lookup'), chmods=[('replica/docs/ordinary/noexec_sub', 0o444)],
             names={'cand': ['EACCES', 'noexec_sub', '(lstat)']}, mine=True),
           C('K18.U5.nested-_evidence-link-into-an-unsearchable-directory:scratch', K, 'k18statfail',
             'scratch/k18_statfail_new', Ac(R('scratch/k18_statfail_new')), Rc('lookup'),
             chmods=[('replica/scratch/locked', 0o600)], names={'cand': ['EACCES', 'locked_link_evidence']},
             mine=True)]
    return cs


FIXTURES = {
    'k18': fx_k18, 'k18cycles': fx_k18cycles, 'k18mixed': fx_k18mixed, 'k18deep_real': fx_k18deep_real,
    'k18deep_link': fx_k18deep_link, 'k18twins': fx_k18twins, 'k18twin_ci': fx_k18twin_ci, 'k18ring': fx_k18ring,
    'k18cyc': fx_k18cyc, 'k18locked': fx_k18locked, 'k18notdir': fx_k18notdir, 'k18limit': fx_k18limit,
    'k18linkarch': fx_k18linkarch, 'k18into': fx_k18into, 'k18up': fx_k18up, 'k18noexec': fx_k18noexec,
    'k18statfail': fx_k18statfail,
    'k17': fx_k17, 'k17up': fx_k17up, 'k17loop': fx_k17loop, 'k17notdir': fx_k17notdir,
    'nodocs': fx_nodocs, 'docsfile': fx_docsfile, 'docsloop': fx_docsloop,
    'std': lambda: (fx_docs_std('both'), fx_outside_parts()),
    'arch_nomarker': lambda: (fx_docs_std('none'), fx_outside_parts()),
    'arch_focusedonly': lambda: (fx_docs_std('focused'), fx_outside_parts()),
    'populated80': fx_populated80, 'hyphen': fx_hyphen, 'k8sibling': fx_k8sibling, 'digit': fx_digit,
    'emptydocs': fx_emptydocs, 'lettered': fx_lettered, 'reservedlink_in': fx_reservedlink_in,
    'reservedlink_out': fx_reservedlink_out, 'docslink': fx_docslink,
}


def build(version, fixture):
    assert CASE.startswith(W + os.sep) and os.path.realpath(W).startswith(MNT + os.sep)
    if os.path.lexists(CASE):
        shutil.rmtree(CASE)
    os.makedirs(REP)
    os.makedirs(OUTS)
    put(REP + '/lakefile.toml', '# stand-in lakefile.toml of a control replica (the driver only tests that it exists)\n')
    put(REP + '/lean-toolchain', TOOLCHAIN_LINE + '\n')
    d = REP + '/scripts/plateau_slide_failure'
    for n, b in OTHERS.items():
        put(d + '/' + n, b)
    put(d + '/verify_plateau_slide_failure.sh', VERSIONS[version])
    FIXTURES[fixture]()
    snap = snapshot(CASE)
    key = (version, fixture)
    PRISTINE.setdefault(key, snap)
    assert snap == PRISTINE[key], f'a rebuilt replica differs from the pristine snapshot of {key}'


def snapshot(top):
    out = {}

    def code(e):
        return errno.errorcode.get(e.errno, str(e.errno))

    def walk(d):
        try:
            names = sorted(os.listdir(d))
        except OSError as e:
            out[os.path.relpath(d, top) + '/<listing>'] = ('E', code(e))
            return
        for n in names:
            p = d + '/' + n
            rel = os.path.relpath(p, top)
            try:
                st = os.lstat(p)
            except OSError as e:
                out[rel] = ('E', code(e))
                continue
            mode = stat.S_IMODE(st.st_mode)
            if stat.S_ISLNK(st.st_mode):
                out[rel] = ('L', mode, os.readlink(p))
            elif stat.S_ISDIR(st.st_mode):
                out[rel] = ('D', mode)
                walk(p)
            elif stat.S_ISREG(st.st_mode):
                try:
                    with open(p, 'rb') as f:
                        h = sha256b(f.read())
                except OSError as e:
                    h = 'E:' + code(e)
                out[rel] = ('F', mode, st.st_size, h)
            else:
                out[rel] = ('?', mode)
    walk(top)
    return out


# ------------------------------------------------------------------------------------------------------ one run
def sim_shim(sim):
    SIMSEQ[0] += 1
    d = f'{SIMSHIMS}/{SIMSEQ[0]:04d}_' + re.sub(r'[^A-Za-z0-9._-]+', '_', sim['label'])[:60]
    os.makedirs(d)
    p = d + '/python3'
    head = f'#!/bin/sh\n# SIMULATED ({sim["label"]}) python3 shim written by gka_guard_controls.py: NOT a production path.\n'
    if sim.get('fake') == 'race':
        # r3: the REAL guard runs (same interpreter, same arguments, the program on the inherited standard input); when
        # it accepts, this fake creates the accepted destination before the driver's own mkdir (a SIMULATED race).
        put(p, head + 'printf \'%s\\n\' "SIMULATED ' + sim['label'] + ': a fake python3 (race); the real guard runs '
                      'first" >> "$GKA_SIM_LOG"\nstatus=0\nout=$("' + sys.executable + '" "$@") || status=$?\n'
                      'case $out in\n  A/*) mkdir "${out#A}" && printf \'%s\\n\' "SIMULATED ' + sim['label']
               + ': the guard accepted; an entry was created at ${out#A} before the driver\'s mkdir" >> '
                 '"$GKA_SIM_LOG" ;;\nesac\nprintf \'%s\' "$out"\nexit $status\n')
    elif sim.get('fake'):
        put(p, head + f'printf \'%s\\n\' "SIMULATED {sim["label"]}: a fake python3 ({sim["fake"]}); no guard runs" '
                      f'>> "$GKA_SIM_LOG"\n{FAKE_BODIES[sim["fake"]]}\n')
    else:
        spec = dict(label=sim['label'], pathconf=sim.get('pathconf', 'native'), version=sim.get('version'),
                    faults=[dict(f, path=subst(f['path'])) for f in sim.get('faults', [])])
        spec_path = d + '/spec.json'
        with open(spec_path, 'x', encoding='utf-8') as f:
            json.dump(spec, f, indent=1, sort_keys=True)
        put(p, head + f'exec "{sys.executable}" -I "{RUNNER}" "{spec_path}" "$@"\n')
    os.chmod(p, 0o755)
    assert shutil.which('python3', path=d + os.pathsep + PATH) == p
    return d


def read_evidence_log(path):
    if not os.path.lexists(path):
        return None
    content = open(path, 'rb').read().decode('utf-8', 'surrogateescape')
    half = len(content) // 2
    if len(content) % 2 == 0 and content[:half] == content[half:] and content[:half].endswith('\n'):
        return content[:half - 1]
    return content


def run(case, version, label):
    SEQ[0] += 1
    tag = re.sub(r'[^A-Za-z0-9._-]+', '_', label)[:80]
    shim_log = f'{SHIMLOGS}/{SEQ[0]:04d}_{tag}_{version}.txt'
    open(shim_log, 'x').close()
    env_path = PATH_NOPY if case.get('path') == 'nopython' else PATH
    env = {'PATH': env_path, 'HOME': HOME, 'TMPDIR': TMP, 'GKA_SHIM_LOG': shim_log}
    sim, sim_log = case.get('sim'), None
    if sim:
        env['PATH'] = sim_shim(sim) + os.pathsep + env_path
        sim_log = f'{SIMLOGS}/{SEQ[0]:04d}_{tag}_{version}_SIMULATED.txt'
        open(sim_log, 'x').close()
        env['GKA_SIM_LOG'] = sim_log
    ev = subst(case['evidence'])
    if ev is not None:
        env['EVIDENCE'] = ev
    cwd_abs = CASE + '/' + case.get('cwd', 'replica')
    script = subst(case.get('script', 'scripts/plateau_slide_failure/verify_plateau_slide_failure.sh'))
    real_cwd = os.path.realpath(cwd_abs)
    assert real_cwd != REPO_REAL and not real_cwd.startswith(REPO_REAL + os.sep), 'the working directory is in REPO'
    assert real_cwd.startswith(A_REAL + os.sep) and real_cwd.startswith(MNT + os.sep), 'not on the image under A'
    assert shutil.which('lake', path=env['PATH']) == SHIMS + '/lake', 'lake does not resolve to the shim'
    assert shutil.which('lean', path=env['PATH']) == SHIMS + '/lean', 'lean does not resolve to the shim'
    assert os.listdir(TMP) == [], 'TMPDIR not empty before the run'
    mode_now = mode_check()
    s0 = snapshot(CASE)
    applied = []
    try:
        for rel, m in case.get('chmods', ()):
            p = CASE + '/' + rel
            assert p.startswith(REP + '/'), 'chmod outside the replica'
            applied.append((p, stat.S_IMODE(os.lstat(p).st_mode)))
            os.chmod(p, m)
        s1 = snapshot(CASE) if applied else s0
        t = time.time()
        proc = subprocess.Popen(['sh', script], cwd=cwd_abs, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                start_new_session=True)
        try:
            r_out, r_err = proc.communicate(timeout=RUN_TIMEOUT)
            timed_out = False
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            r_out, r_err = proc.communicate()
            timed_out = True
        r = subprocess.CompletedProcess(['sh', script], proc.returncode, r_out, r_err)
        dt = time.time() - t
        s2 = snapshot(CASE) if applied else None
    finally:
        for p, m in reversed(applied):
            os.chmod(p, m)
    s3 = snapshot(CASE)
    if not applied:
        s1, s2 = s0, s3
    tmp_after = sorted(os.listdir(TMP))
    for n in tmp_after:
        p = TMP + '/' + n
        (shutil.rmtree if os.path.isdir(p) and not os.path.islink(p) else os.remove)(p)
    shim_lines = open(shim_log, encoding='utf-8', errors='backslashreplace').read().splitlines()
    ev_seen = read_evidence_log(shim_log + '.evidence')
    sim_lines = open(sim_log, encoding='utf-8', errors='backslashreplace').read().splitlines() if sim_log else None
    created = {k: s3[k] for k in s3 if k not in s0}
    vanished = sorted(k for k in s0 if k not in s3)
    changed = sorted(k for k in s0 if k in s3 and s0[k] != s3[k])
    out = r.stdout.decode('utf-8', 'backslashreplace')
    err = r.stderr.decode('utf-8', 'backslashreplace')
    res = dict(seq=SEQ[0], label=label, version=version, mode=MODE, evidence=ev, cwd=case.get('cwd', 'replica'),
               code=r.returncode, stdout=out, stderr=err, stderr_lines=err.splitlines(), shim=shim_lines,
               evidence_seen=ev_seen, sim_lines=sim_lines, mode_before=mode_now, same=(s0 == s3 and s1 == s2),
               created=sorted(created), vanished=vanished, changed=changed, tmp_after=tmp_after, seconds=round(dt, 3),
               chmods=[(os.path.relpath(p, CASE), oct(m)) for p, m in applied])
    res['created_dir'], res['identity_ok'], res['toolchain_ok'] = None, False, False
    dirs = [k for k, v in created.items() if v[0] == 'D']
    files = [k for k, v in created.items() if v[0] == 'F']
    if len(dirs) == 1 and files == [dirs[0] + '/toolchain.txt'] and len(created) == 2:
        res['created_dir'] = dirs[0]
        tc = CASE + '/' + dirs[0] + '/toolchain.txt'
        res['toolchain_ok'] = open(tc, 'rb').read() == (SHIM_VERSION_LINE + '\n').encode()
        if ev_seen:
            seen = ev_seen if ev_seen.startswith('/') else cwd_abs + '/' + ev_seen
            try:
                res['identity_ok'] = entry(seen) is not None and entry(seen) == entry(CASE + '/' + dirs[0])
            except OSError:
                res['identity_ok'] = False
    res['evidence_seen_absolute'] = bool(ev_seen) and ev_seen.startswith('/')
    res['timed_out'] = timed_out
    res['trace'] = trace_counts(sim_lines) if sim_lines is not None else None
    if case.get('trace'):
        res['docs_dirs'] = sorted(CASE + '/' + k for k, v in s0.items()
                                  if (k == 'replica/docs' or k.startswith('replica/docs/')) and v[0] == 'D')
    return res


def per_version(value, version):
    """A case attribute given per version ({'base': ..., 'cand': ...}) or for both versions alike."""
    return value.get(version, ()) if isinstance(value, dict) else value


TRACE_RE = re.compile(r'^SIMULATED (lstat|stat|listdir|realpath) (.+) call ([0-9]+): (.*)$')


def trace_of(lines):
    """The traced lookups of a runner log: [(operation, path, call number, result)]."""
    out = []
    for l in lines or ():
        m = TRACE_RE.match(l)
        if m:
            out.append((m.group(1), ast.literal_eval(m.group(2)), int(m.group(3)), m.group(4)))
    return out


def trace_counts(lines):
    """Counts of a runner log: the listings (and any path listed twice) and the lookups of entries under docs/."""
    t = trace_of(lines)
    docs = REP + '/docs/'
    listed = collections.Counter(p for o, p, n, x in t if o == 'listdir')
    return dict(listings=sum(listed.values()), listed_paths=len(listed),
                listed_twice=sorted(p for p, k in listed.items() if k > 1),
                lstat_under_docs=sum(1 for o, p, n, x in t if o == 'lstat' and p.startswith(docs)),
                stat_under_docs=sum(1 for o, p, n, x in t if o == 'stat' and p.startswith(docs)),
                calls=dict(sorted(collections.Counter(o for o, p, n, x in t).items())))


def classify(res):
    if res.get('timed_out'):
        return '?', 'timeout'
    err = res['stderr_lines']
    if (res['code'] == 2 and res['stdout'] == '' and res['shim'] == [] and res['evidence_seen'] is None
            and res['same'] and not res['created'] and not res['vanished'] and not res['changed']):
        if len(err) == 2 and GUARD_RE.match(err[0]) and err[1] == 'Nothing was created, built or written.':
            return 'R', GUARD_RE.match(err[0]).group(1)
        if err:
            for key, (kind, text) in TEXTS.items():
                if (kind == 'exact' and err[-1] == text) or (kind == 'prefix' and err[-1].startswith(text)):
                    if key in ('unset', 'root') and len(err) != 1:
                        break
                    return 'R', 'text:' + key
        return '?', 'status 2 with an unrecognised standard error'
    if (res['code'] == 97 and res['stdout'] == '' and err == [] and res['shim'] == EXPECTED_SHIM
            and res['created_dir'] is not None and res['toolchain_ok'] and not res['vanished'] and not res['changed']):
        return 'A', res['created_dir']
    return '?', f'status {res["code"]}'


def expectation(case, version):
    if OPTS.record_only:
        return None
    e = case['exp'][version]
    return e[MODE] if isinstance(e, dict) else e


def evaluate(case, version, res):
    exp = expectation(case, version)
    obs, detail = classify(res)
    notes = []
    if case.get('race'):
        # r3: the SIMULATED race (K16.S14): the fake created exactly the accepted destination, empty, before the
        # driver's own mkdir; the driver must stop there with status 2 and the present mkdir text, nothing else made.
        err, dest = res['stderr_lines'], case['race']
        p = CASE + '/' + dest
        ok = (res['code'] == 2 and res['stdout'] == '' and res['shim'] == [] and res['evidence_seen'] is None
              and not res['vanished'] and not res['changed'] and res['created'] == [dest]
              and os.path.isdir(p) and not os.path.islink(p) and os.listdir(p) == []
              and bool(err) and err[-1].startswith(TEXTS['mkdir'][1]))
        obs, detail = ('R', 'text:mkdir(race)') if ok else ('?', 'the SIMULATED race did not end as a refusal by mkdir')
    if res['tmp_after']:
        notes.append(f'TMPDIR left {res["tmp_after"]}')
    if exp is None:
        return obs, detail, None, notes
    kind, _, what = exp.partition(':')
    met = obs == kind and detail == what
    if kind == 'A' and obs == 'A':
        if detail != what:
            notes.append(f'created {detail!r}, expected {what!r}')
        if not res['identity_ok']:
            met = False
            notes.append('the EVIDENCE seen by the lake shim is not the created directory')
        if not res['evidence_seen_absolute']:
            met = False
            notes.append(f'the {version} passed a non-absolute EVIDENCE to lake')
    if kind == 'R' and met and not what.startswith('text:'):
        line, given = res['stderr_lines'][0], res['evidence']
        if not (repr(given) in line or f"EVIDENCE '{given}'" in line):
            met = False
            notes.append('the refusal does not name the destination as given')
        if what in ('marker', 'archive', 'reserved', 'unknown-mode') and "(resolved '" not in line:
            met = False
            notes.append('the refusal does not name the resolved destination')
        if what == 'exists' and 'resolves to ' not in line:
            met = False
            notes.append('the refusal does not name the resolved destination')
        for s in per_version(case.get('names', ()), version):
            if subst(s) not in line:
                met = False
                notes.append(f'the refusal lacks {subst(s)!r}')
        for s in per_version(case.get('names_absent', ()), version):
            if subst(s) in line:
                met = False
                notes.append(f'the refusal names {subst(s)!r}, which this case says it must not')
    if kind == 'R' and obs == 'R' and detail != what:
        notes.append(f'class {detail}, expected {what}')
    if res['tmp_after']:
        met = False
    if res['mode_before'] != MODE:
        met = False
        notes.append(f'the mode check before the run gave {res["mode_before"]}')
    sim = case.get('sim')
    if sim:
        sl = res['sim_lines'] or []
        if sim.get('fake'):
            if not (sl and sl[0].startswith(f'SIMULATED {sim["label"]}: a fake python3')):
                met = False
                notes.append('the SIMULATED log lacks the fake python3 line')
        else:
            head = f'SIMULATED {sim["label"]} guard run; program sha256 {PROGRAM_SHAS[version]}'
            if not (sl and sl[0].startswith(head)):
                met = False
                notes.append('the SIMULATED log does not begin with the guard-run line naming the candidate program')
            for f in sim.get('faults', []):
                want = f'SIMULATED {f["op"]} {subst(f["path"])!r} call '
                if per_version(case.get('fault_not_reached', False), version):
                    # r2 (failures.txt F2): this case shows that the guard never makes the faulted lookup at all
                    if any(l.startswith(want) for l in sl):
                        met = False
                        notes.append(f'the guard looked up {f["op"]} {subst(f["path"])!r}, which this case says it '
                                     'never needs')
                elif not any(l.startswith(want) and l.endswith('INJECTED ' + f['errno']) for l in sl):
                    met = False
                    notes.append(f'no injected fault on {f["op"]} {subst(f["path"])!r}')
            if sim.get('pathconf') == 'oserror' and case.get('expect_pathconf', True):
                if not any(l.startswith('SIMULATED pathconf ') and 'INJECTED unavailable' in l for l in sl):
                    met = False
                    notes.append('the native query was never reached under the SIMULATED unavailability')
            if case.get('expect_no_pathconf') and any(l.startswith('SIMULATED pathconf ') for l in sl):
                # Phase 1b: the refusal (G3b's listing) must come before the name equivalence, so no case query at all
                met = False
                notes.append('the native case query was reached although the case expects the refusal before it')
    if sim and not sim.get('fake'):
        trace = trace_of(res['sim_lines'])
        for op, path in per_version(case.get('forbid', ()), version):
            if any(o == op and p == subst(path) for o, p, n, x in trace):
                met = False
                notes.append(f'the guard made the lookup {op} {subst(path)!r}, which this case says it must not')
        if case.get('trace'):
            listed = collections.Counter(p for o, p, n, x in trace if o == 'listdir')
            want = collections.Counter([REP + '/docs'] if version == 'base' else res['docs_dirs'])
            if listed != want:
                met = False
                notes.append(f'the listings {sorted(listed.items())} differ from the expected {sorted(want.items())}')
            notes.append(f'TRACED: {res["trace"]}')
    if res.get('timed_out'):
        met = False
        notes.append(f'TIMED OUT after {RUN_TIMEOUT} s (its process group was killed)')
    return obs, detail, met, notes


def kind_of(case):
    return 'TRACED' if case.get('trace') else 'SIMULATED' if case.get('sim') else 'ACTUAL'


def log_run(case, version, res, obs, detail, met, notes):
    exp = expectation(case, version)
    s = (f'#{res["seq"]:04d} [{res["label"]}] {version:4s} {kind_of(case)} EVIDENCE={res["evidence"]!r} cwd={res["cwd"]} '
         f'exit={res["code"]} observed={obs}:{detail} expected={exp} '
         f'{"met" if met else ("RECORDED" if met is None else "NOT MET")} shim={len(res["shim"])} calls '
         f'snapshot={"equal" if res["same"] else "CHANGED"} mode-before={res["mode_before"]} {res["seconds"]} s')
    for i, l in enumerate(res['stderr_lines'][:3]):
        s += f'\n        stderr[{i}]: {l}'
    if res['created']:
        s += f'\n        created: {res["created"]}; EVIDENCE seen by lake: {res["evidence_seen"]!r}'
    if res['vanished'] or res['changed']:
        s += f'\n        VANISHED: {res["vanished"]} CHANGED: {res["changed"]}'
    if res['chmods']:
        s += f'\n        modes during the run (restored after): {res["chmods"]}'
    if res['sim_lines']:
        keep = [l for l in res['sim_lines'] if 'INJECTED' in l or 'guard run' in l or 'fake python3' in l]
        s += '\n        SIMULATED: ' + ' || '.join(keep[:6]) + f' ({len(res["sim_lines"])} trace lines)'
    if notes:
        s += f'\n        notes: {"; ".join(notes)}'
    say(s)
    rec = {k: v for k, v in res.items() if k not in ('stderr_lines',)}
    rec.update(id=case['id'], group=case['group'], kind=kind_of(case), expected=exp, outcome=obs, outcome_detail=detail,
               met=met, notes=notes, mine=bool(case.get('mine')), fixture=case['fixture'])
    RESF.write(json.dumps(rec, sort_keys=True) + '\n')
    RESF.flush()
    RECORDS.append(rec)


def run_case(case):
    per = {}
    for version in ('base', 'cand'):
        build(version, case['fixture'])
        res = run(case, version, case['id'])
        obs, detail, met, notes = evaluate(case, version, res)
        log_run(case, version, res, obs, detail, met, notes)
        per[version] = (obs, detail, met)
    CASES_DONE.append(dict(id=case['id'], group=case['group'], kind=kind_of(case), mine=bool(case.get('mine')), per=per))


def run_lifecycle(seq):
    per_step = {}
    for version in ('base', 'cand'):
        build(version, seq['fixture'])
        for k, step in enumerate(seq['steps'], 1):
            case = dict(step, id=f'{seq["id"]}.{k}', group=seq['group'], fixture=seq['fixture'],
                        mine=step.get('mine', seq.get('mine', False)))
            res = run(case, version, case['id'])
            obs, detail, met, notes = evaluate(case, version, res)
            log_run(case, version, res, obs, detail, met, notes)
            per_step.setdefault(k, (case, {}))[1][version] = (obs, detail, met)
    for k, (case, per) in sorted(per_step.items()):
        CASES_DONE.append(dict(id=case['id'], group=case['group'], kind=kind_of(case), mine=bool(case['mine']), per=per))


# ------------------------------------------------------------------------------------------------------ the cases
def Ac(rel):
    return 'A:' + rel


def Rc(cls):
    return 'R:' + cls


def T(key):
    return 'R:text:' + key


def per_mode(cs, ci):
    return {'CS': cs, 'CI': ci}


def C(cid, group, fixture, evidence, base, cand, **kw):
    d = dict(id=cid, group=group, fixture=fixture, evidence=evidence, exp={'base': base, 'cand': cand})
    d.update(kw)
    return d


def fault(op, path, err='EIO', calls='all'):
    return dict(op=op, path=path, errno=err, calls=calls)


def sim(label, faults=(), pathconf='native', fake=None, version=None):
    d = dict(label=label, faults=list(faults), pathconf=pathconf, version=version)
    if fake:
        d['fake'] = fake
    return d


def all_cases():
    cs = []
    R = lambda rel: 'replica/' + rel
    # K1 the reviewed defect
    cs += [C('K1.fresh-child-of-F2F3-archive', 'K1', 'std', ARCH + '/focused_rerun', Ac(R(ARCH + '/focused_rerun')),
             Rc('marker')),
           C('K1.child-of-its-focused', 'K1', 'std', ARCH + '/focused/rerun', Ac(R(ARCH + '/focused/rerun')),
             Rc('marker'), mine=True)]
    # K2 a frozen-M6-shaped archive
    for sub in ['', '/l1', '/l1/l2', '/p1', '/p1/p2', '/p1/p2/p3', '/p1/p2/p3/p4', '/p1/p2/p3/p4/p5']:
        cs.append(C(f'K2.m6_evidence{sub or "/(direct)"}', 'K2', 'std', M6E + sub + '/new', Ac(R(M6E + sub + '/new')),
                    Rc('marker')))
    # K3 the previous F2/F3 archive, three marker variants
    for fx, tag, cls in (('std', 'markers', ('marker', 'marker', 'marker')),
                         ('arch_nomarker', 'no-marker', ('archive', 'archive', 'archive')),
                         ('arch_focusedonly', 'focused-marker-only', ('archive', 'marker', 'archive'))):
        for sub, c in zip(['/new', '/focused/new', '/nanoda/x/new'], cls):
            cs.append(C(f'K3.{tag}{sub}', 'K3', fx, ARCH + sub, Ac(R(ARCH + sub)), Rc(c)))
    # K4 marker-only directories, inside and outside docs/; the marker as a directory, a link, a dangling link
    for where in ('docs', 'scratch'):
        mine = where == 'scratch'
        cs += [C(f'K4.{where}/plain/new', 'K4', 'std', f'{where}/plain/new', Ac(R(f'{where}/plain/new')), Rc('marker')),
               C(f'K4.{where}/plain2/sub/new', 'K4', 'std', f'{where}/plain2/sub/new', Ac(R(f'{where}/plain2/sub/new')),
                 Rc('marker'))]
        for kind in ('marker_dir', 'marker_link', 'marker_dangling'):
            cs.append(C(f'K4.{where}/{kind}/new', 'K4', 'std', f'{where}/{kind}/new', Ac(R(f'{where}/{kind}/new')),
                        Rc('marker'), mine=mine))
    # K5 the 80 reserved names
    for name in H:
        cs.append(C(f'K5.absent-at:{name[5:]}', 'K5', 'std', name, Ac(R(name)), Rc('reserved')))
    for name in H:
        cs.append(C(f'K5.present-child:{name[5:]}', 'K5', 'populated80', name + '/child', Ac(R(name + '/child')),
                    Rc('archive')))
    cs += [C('K5.m6c.present-deeper-child', 'K5', 'populated80', M6C + '/deep/child', Ac(R(M6C + '/deep/child')),
             Rc('archive')),
           C('K5.m6c.absent-deeper-child', 'K5', 'std', M6C + '/deep/child', T('parent'), Rc('parent')),
           C('K5.m6c.absent-upper', 'K5', 'std', UP, Ac(R(UP)), per_mode(Ac(R(UP)), Rc('reserved'))),
           C('K5.m6c.absent-mixed-case', 'K5', 'std', 'docs/M6_Collision_Paper_Scratch_Archive',
             Ac(R('docs/M6_Collision_Paper_Scratch_Archive')),
             per_mode(Ac(R('docs/M6_Collision_Paper_Scratch_Archive')), Rc('reserved'))),
           C('K5.m6c.absent-upper-child', 'K5', 'std', UP + '/child', T('parent'), Rc('parent')),
           C('K5.m6c.present-upper-child', 'K5', 'populated80', UP + '/child',
             per_mode(T('parent'), Ac(R(M6C + '/child'))), per_mode(Rc('parent'), Rc('archive')), mine=True),
           C('K5.parity.absent-upper', 'K5', 'std', 'docs/PARITY_CERTIFICATE_EVIDENCE',
             Ac(R('docs/PARITY_CERTIFICATE_EVIDENCE')),
             per_mode(Ac(R('docs/PARITY_CERTIFICATE_EVIDENCE')), Rc('reserved')), mine=True)]
    # K6 symlinked parents
    cs += [C('K6.link-outside-docs-to-archive', 'K6', 'std', 'elsewhere/to_m6/new', Ac(R(M6E + '/new')), Rc('marker')),
           C('K6.link-outside-docs-to-archive-subdir', 'K6', 'std', 'elsewhere/to_m6_sub/new', Ac(R(M6E + '/l1/new')),
             Rc('marker')),
           C('K6.link-outside-docs-to-completed-run', 'K6', 'std', 'elsewhere/to_run/new',
             Ac(R('scratch/completed_run/new')), Rc('marker')),
           C('K6.two-links-in-a-chain', 'K6', 'std', 'elsewhere/link1/new', Ac(R(M6E + '/new')), Rc('marker')),
           C('K6.link-to-F2F3-archive', 'K6', 'std', 'elsewhere/to_arch/new', Ac(R(ARCH + '/new')), Rc('marker'),
             mine=True),
           C('K6.link-to-F2F3-archive-no-marker', 'K6', 'arch_nomarker', 'elsewhere/to_arch/new', Ac(R(ARCH + '/new')),
             Rc('archive'), mine=True),
           C('K6.link-in-docs-to-scratch', 'K6', 'std', 'docs/to_scratch/new', Ac(R('scratch/new')),
             Ac(R('scratch/new'))),
           C('K6.link-in-docs-to-outside-replica', 'K6', 'std', 'docs/to_outside/new', Ac('outside/plain_out/new'),
             Ac('outside/plain_out/new')),
           C('K6.docs-via-link-to-replica', 'K6', 'std', '@CASE@/outside/to_replica/docs/m6_evidence/new',
             Ac(R(M6E + '/new')), Rc('marker')),
           C('K6.docs-via-link-to-docs', 'K6', 'std', '@CASE@/outside/to_docs/m6_evidence/new', Ac(R(M6E + '/new')),
             Rc('marker')),
           C('K6.docs-via-link-reserved-name', 'K6', 'std', '@CASE@/outside/to_docs/m6_collision_paper_scratch_archive',
             Ac(R(M6C)), Rc('reserved'), mine=True),
           C('K6.docs-via-link-fresh-name', 'K6', 'std', '@CASE@/outside/to_docs/gka_fresh_via_link',
             Ac(R('docs/gka_fresh_via_link')), Ac(R('docs/gka_fresh_via_link')), mine=True),
           C('K6.relative-via-link-to-replica', 'K6', 'std', '../outside/to_replica/docs/m6_evidence/new',
             Ac(R(M6E + '/new')), Rc('marker'), mine=True)]
    # K7 dot segments, relative and absolute
    for pre, tag in (('', 'rel'), ('@CASE@/replica/', 'abs')):
        cs += [C(f'K7.{tag}.x-dotdot', 'K7', 'std', pre + 'x/../docs/m6_evidence/new', Ac(R(M6E + '/new')),
                 Rc('marker')),
               C(f'K7.{tag}.sub-dotdot', 'K7', 'std', pre + 'docs/m6_evidence/l1/../new', Ac(R(M6E + '/new')),
                 Rc('marker')),
               C(f'K7.{tag}.up-two-to-docs', 'K7', 'std', pre + 'docs/m6_evidence/l1/../../fresh', Ac(R('docs/fresh')),
                 Ac(R('docs/fresh'))),
               C(f'K7.{tag}.dot-segments', 'K7', 'std', pre + './scratch/./out', Ac(R('scratch/out')),
                 Ac(R('scratch/out')))]
    cs += [C('K7.dotdot-to-reserved', 'K7', 'std', 'scratch/../docs/m6_collision_paper_scratch_archive', Ac(R(M6C)),
             Rc('reserved'), mine=True),
           C('K7.trailing-slash-archive-child', 'K7', 'std', 'docs/m6_evidence/new/', Ac(R(M6E + '/new')),
             Rc('marker'), mine=True)]
    # K8 case-folded spellings and a genuinely distinct case-sensitive sibling
    cs += [C('K8.docs/M6_EVIDENCE/new', 'K8', 'std', 'docs/M6_EVIDENCE/new', per_mode(T('parent'), Ac(R(M6E + '/new'))),
             per_mode(Rc('parent'), Rc('marker'))),
           C('K8.DOCS/m6_evidence/new', 'K8', 'std', 'DOCS/m6_evidence/new', per_mode(T('parent'), Ac(R(M6E + '/new'))),
             per_mode(Rc('parent'), Rc('marker'))),
           C('K8.DOCS/M6_Evidence/l1/new', 'K8', 'std', 'DOCS/M6_Evidence/l1/new',
             per_mode(T('parent'), Ac(R(M6E + '/l1/new'))), per_mode(Rc('parent'), Rc('marker'))),
           C('K8.distinct-sibling-child', 'K8', 'k8sibling', 'docs/M6_EVIDENCE/new', Ac(R('docs/M6_EVIDENCE/new')),
             Rc('archive'), modes=('CS',)),
           C('K8.fresh-sibling-leaf', 'K8', 'std', 'docs/M6_EVIDENCE', per_mode(Ac(R('docs/M6_EVIDENCE')), T('mkdir')),
             per_mode(Ac(R('docs/M6_EVIDENCE')), Rc('exists')), mine=True)]
    # K9 fresh ordinary destinations
    for cid, ev, rel, mine in (('relative', 'scratch/out1', R('scratch/out1'), False),
                               ('absolute-inside-replica', '@CASE@/replica/scratch/out_abs', R('scratch/out_abs'), False),
                               ('absolute-outside-replica', '@CASE@/outside/scratch_out/new', 'outside/scratch_out/new',
                                False),
                               ('bare-name', 'gka_bare_fresh', R('gka_bare_fresh'), False),
                               ('plain-name-under-docs', 'docs/gka_fresh_plain', R('docs/gka_fresh_plain'), False),
                               ('trailing-slash', 'scratch/out2/', R('scratch/out2'), False),
                               ('two-trailing-slashes', 'scratch/out3//', R('scratch/out3'), True),
                               ('child-of-ordinary-docs-dir', 'docs/ordinary/new_run', R('docs/ordinary/new_run'), True),
                               ('fresh-leaf-ending-_evidence', 'docs/gka_new_evidence', R('docs/gka_new_evidence'), True),
                               ('nested-scratch', 'scratch/sub/new', R('scratch/sub/new'), True)):
        cs.append(C(f'K9.{cid}', 'K9', 'std', ev, Ac(rel), Ac(rel), mine=mine))
    # K10 an existing leaf of every kind
    for cid, ev, mine in (('file', 'scratch/existing_file', False), ('directory', 'scratch/existing_dir', False),
                          ('link-to-directory', 'scratch/link_dir', False), ('link-to-file', 'scratch/link_file', False),
                          ('dangling-link', 'scratch/dangling', False), ('docs-directory', 'docs/ordinary', True),
                          ('docs-itself', 'docs', True), ('docs-itself-slash', 'docs/', True)):
        cs.append(C(f'K10.{cid}', 'K10', 'std', ev, T('mkdir'), Rc('exists'), mine=mine))
    # K13 hyphen leaves
    for leaf in HYPHENS:
        cs += [C(f'K13.cwd-fresh:{leaf}', 'K13', 'std', leaf, T('mkdir'), Ac(R(leaf))),
               C(f'K13.scratch-fresh:{leaf}', 'K13', 'std', 'scratch/' + leaf, Ac(R('scratch/' + leaf)),
                 Ac(R('scratch/' + leaf))),
               C(f'K13.cwd-existing:{leaf}', 'K13', 'hyphen', leaf, T('mkdir'), Rc('exists')),
               C(f'K13.scratch-existing:{leaf}', 'K13', 'hyphen', 'scratch/' + leaf, T('mkdir'), Rc('exists'))]
    # K14 shapes (no expectation for the base, as the brief says)
    for cid, ev, cls, mine in (('unset', None, T('unset'), False), ('empty', '', T('unset'), False),
                               ('dot', '.', Rc('leaf'), False), ('dotdot', '..', Rc('leaf'), False),
                               ('root', '/', Rc('leaf'), False), ('missing-parent', 'scratch/missing/new', Rc('parent'), False),
                               ('parent-is-a-file', 'scratch/file.txt/new', Rc('parent'), False),
                               ('newline-in-name', 'scratch/new\nline', Rc('leaf'), False),
                               ('docs-dot', 'docs/.', Rc('leaf'), True), ('docs-dotdot', 'docs/..', Rc('leaf'), True),
                               ('tab-in-name', 'scratch/new\tx', Rc('leaf'), True),
                               ('del-in-name', 'scratch/new\x7fx', Rc('leaf'), True),
                               ('two-slashes', '//', Rc('leaf'), True),
                               ('dangling-link-parent', 'scratch/dangle_parent/new', Rc('parent'), True),
                               ('file-then-dotdot', 'scratch/file.txt/../fresh', Rc('parent'), True)):
        cs.append(C(f'K14.{cid}', 'K14', 'std', ev, None, cls, mine=mine))
    cs.append(C('K14.outside-repository-root', 'K14', 'std', 'scratch_out/x', None, T('root'), cwd='outside',
                script='@REP@/scripts/plateau_slide_failure/verify_plateau_slide_failure.sh'))
    # K15 ACTUAL permission faults (and an ACTUAL symlink loop)
    cs += [C('K15.parents-parent-without-search', 'K15', 'std', 'scratch/locked/inner/new', T('parent'), Rc('lookup'),
             chmods=[('replica/scratch/locked', 0o600)], names=['EACCES']),
           C('K15.parent-readable-without-search', 'K15', 'std', 'scratch/noexec/new', T('mkdir'), Rc('lookup'),
             chmods=[('replica/scratch/noexec', 0o644)], names=['EACCES']),
           C('K15.parent-readable-without-search-absolute', 'K15', 'std', '@CASE@/replica/scratch/noexec/new',
             T('mkdir'), Rc('lookup'), chmods=[('replica/scratch/noexec', 0o644)], names=['EACCES'], mine=True),
           C('K15.symlink-loop-parent', 'K15', 'std', 'scratch/loop/new', T('parent'), Rc('lookup'), names=['ELOOP'],
             mine=True)]
    # K16 SIMULATED faults (S11a: a real PATH without python3, ACTUAL)
    A_sim = Ac(R('scratch/sim_new'))
    cs += [C('K16.S1.parent-resolution', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('lookup'),
             sim=sim('S1 realpath of the parent', [fault('realpath', 'scratch')]), names=['EIO']),
           C('K16.S2.leaf-lstat', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('lookup'),
             sim=sim('S2 lstat of the destination', [fault('lstat', '@REP@/scratch/sim_new')]), names=['EIO']),
           C('K16.S3.ancestor-stat', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('lookup'),
             sim=sim('S3 stat of an ancestor (the replica root)', [fault('stat', '@REP@')]), names=['EIO']),
           C('K16.S3b.resolved-parent-stat', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('lookup'),
             sim=sim('S3b stat of the resolved parent', [fault('stat', '@REP@/scratch')]), names=['EIO'], mine=True),
           C('K16.S4.marker-in-parent', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('lookup'),
             sim=sim('S4 lstat of toolchain.txt in the parent', [fault('lstat', '@REP@/scratch/toolchain.txt')]),
             names=['EIO']),
           C('K16.S5.marker-higher-inside-replica', 'K16', 'std', 'scratch/sub/sim_new', Ac(R('scratch/sub/sim_new')),
             Rc('lookup'), sim=sim('S5 lstat of toolchain.txt in the replica root', [fault('lstat', '@REP@/toolchain.txt')]),
             names=['EIO']),
           C('K16.S6.marker-above-replica', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('lookup'),
             sim=sim('S6 lstat of toolchain.txt above the replica', [fault('lstat', '@CASE@/toolchain.txt')]),
             names=['EIO']),
           C('K16.S7.docs-stat-destination-outside', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('lookup'),
             sim=sim('S7 stat of docs', [fault('stat', '@REP@/docs')]), names=['EIO']),
           C('K16.S7b.docs-stat-destination-beneath', 'K16', 'std', 'docs/ordinary/sim_new',
             Ac(R('docs/ordinary/sim_new')), Rc('lookup'), sim=sim('S7b stat of docs', [fault('stat', '@REP@/docs')]),
             names=['EIO']),
           C('K16.S8.reserved-lstat-folding-leaf', 'K16', 'std', UP, Ac(R(UP)), Rc('lookup'),
             sim=sim('S8 lstat of a reserved name', [fault('lstat', '@REP@/' + M6C)]),
             names=['EIO', 'm6_collision_paper_scratch_archive']),
           C('K16.S8u.reserved-lstat-unrelated-leaf', 'K16', 'std', 'docs/gka_unrelated_fresh',
             Ac(R('docs/gka_unrelated_fresh')), Ac(R('docs/gka_unrelated_fresh')),
             sim=sim('S8u lstat of a reserved name', [fault('lstat', '@REP@/' + M6C)])),
           C('K16.S9a.native-off-probe-inconclusive-digit-docs', 'K16', 'digit', UP, Ac(R(UP)), Rc('unknown-mode'),
             sim=sim('S9a native query unavailable, digit-only docs', pathconf='oserror')),
           C('K16.S9b.native-off-probe-inconclusive-unrelated', 'K16', 'digit', 'docs/gka_unrelated_fresh',
             Ac(R('docs/gka_unrelated_fresh')), Ac(R('docs/gka_unrelated_fresh')),
             sim=sim('S9b native query unavailable, digit-only docs', pathconf='oserror')),
           C('K16.S9c.native-off-listing-fails', 'K16', 'lettered', UP, Ac(R(UP)), Rc('unknown-mode'),
             sim=sim('S9c native query unavailable, the probe listing (call 2) fails',
                     [fault('listdir', '@REP@/docs', calls=[2])], pathconf='oserror')),
           C('K16.S9d.native-off-listing-fails-unrelated', 'K16', 'lettered', 'docs/gka_unrelated_fresh',
             Ac(R('docs/gka_unrelated_fresh')), Ac(R('docs/gka_unrelated_fresh')),
             sim=sim('S9d native query unavailable, the probe listing (call 2) fails',
                     [fault('listdir', '@REP@/docs', calls=[2])], pathconf='oserror')),
           C('K16.S9e.native-off-empty-docs', 'K16', 'emptydocs', UP, Ac(R(UP)), Rc('unknown-mode'),
             sim=sim('S9e native query unavailable, empty docs', pathconf='oserror'), mine=True),
           C('K16.S9f.native-off-empty-docs-unrelated', 'K16', 'emptydocs', 'docs/gka_unrelated_fresh',
             Ac(R('docs/gka_unrelated_fresh')), Ac(R('docs/gka_unrelated_fresh')),
             sim=sim('S9f native query unavailable, empty docs', pathconf='oserror'), mine=True),
           C('K16.S10a.native-off-probe-conclusive', 'K16', 'lettered', UP, Ac(R(UP)),
             per_mode(Ac(R(UP)), Rc('reserved')), sim=sim('S10a native query unavailable, lettered docs',
                                                          pathconf='oserror')),
           C('K16.S10b.native-off-probe-conclusive-unrelated', 'K16', 'lettered', 'docs/gka_unrelated_fresh',
             Ac(R('docs/gka_unrelated_fresh')), Ac(R('docs/gka_unrelated_fresh')),
             sim=sim('S10b native query unavailable, lettered docs', pathconf='oserror')),
           C('K16.S11a.python3-not-on-PATH', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('internal'), path='nopython'),
           C('K16.S11b.python3-exits-1-before-guard', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('internal'),
             sim=sim('S11b fake python3 exits 1', fake='exit1')),
           C('K16.S11c.python3-exits-2-before-guard', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('internal'),
             sim=sim('S11c fake python3 exits 2', fake='exit2')),
           C('K16.S11d.python3-non-absolute-answer', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('internal'),
             sim=sim('S11d fake python3 prints a relative answer', fake='garbage')),
           C('K16.S11e.python3-empty-answer', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('internal'),
             sim=sim('S11e fake python3 prints nothing', fake='empty')),
           C('K16.S12a.reserved-stat-fails-nested-destination', 'K16', 'std', 'docs/ordinary/sim_new',
             Ac(R('docs/ordinary/sim_new')), Rc('lookup'),
             sim=sim('S12a stat of a reserved name for the archive rule', [fault('stat', '@REP@/' + M6C)]),
             names=['EIO'], mine=True),
           C('K16.S12b.reserved-stat-fails-direct-child', 'K16', 'std', 'docs/gka_sim_direct',
             Ac(R('docs/gka_sim_direct')), Rc('lookup'),
             sim=sim('S12b stat of a reserved name for the archive rule', [fault('stat', '@REP@/' + M6C)]), mine=True,
             names=['EIO']),
           C('K16.S13.first-component-lstat-fails-native-in-place', 'K16', 'std', UP, Ac(R(UP)), Rc('lookup'),
             sim=sim('S13 lstat of docs/F at its second call', [fault('lstat', '@REP@/' + UP, calls=[2])]),
             names=['EIO', 'M6_COLLISION_PAPER_SCRATCH_ARCHIVE'], mine=True)]
    # X (mine): reserved names that are links, docs/ itself a link
    cs += [C('X1.reserved-link-to-docs-dir:target-child', 'X', 'reservedlink_in', 'docs/plain_target/new',
             Ac(R('docs/plain_target/new')), Rc('archive'), mine=True),
           C('X1.reserved-link-to-docs-dir:through-the-name', 'X', 'reservedlink_in', M6C + '/new',
             Ac(R('docs/plain_target/new')), Rc('archive'), mine=True),
           C('X2.reserved-link-outside-docs:through-the-name (limit)', 'X', 'reservedlink_out', M6C + '/new',
             Ac(R('scratch/target/new')), Rc('archive'), mine=True),
           C('X2.reserved-link-outside-docs:target-child (limit)', 'X', 'reservedlink_out', 'scratch/target/new',
             Ac(R('scratch/target/new')), Rc('archive'), mine=True),
           C('X3.docs-is-a-link:archive-child', 'X', 'docslink', 'real_docs/m6_evidence/new',
             Ac(R('real_docs/m6_evidence/new')), Rc('marker'), mine=True),
           C('X3.docs-is-a-link:fresh', 'X', 'docslink', 'real_docs/gka_fresh', Ac(R('real_docs/gka_fresh')),
             Ac(R('real_docs/gka_fresh')), mine=True),
           C('X3.docs-is-a-link:reserved-via-target', 'X', 'docslink', 'real_docs/m6_collision_paper_scratch_archive',
             Ac(R('real_docs/m6_collision_paper_scratch_archive')), Rc('reserved'), mine=True),
           C('X3.docs-is-a-link:reserved-via-docs', 'X', 'docslink', M6C, Ac(R('real_docs/m6_collision_paper_scratch_archive')),
             Rc('reserved'), mine=True),
           C('X3.docs-is-a-link:evidence-dir-via-target', 'X', 'docslink', 'real_docs/foo_evidence/new',
             Ac(R('real_docs/foo_evidence/new')), Rc('archive'), mine=True),
           C('X3.docs-is-a-link:evidence-dir-via-docs', 'X', 'docslink', 'docs/foo_evidence/new',
             Ac(R('real_docs/foo_evidence/new')), Rc('archive'), mine=True)]
    # r3 additions (mine): G5 outside docs/; G4 with docs absent, a regular file, a symlink loop; a reserved name that
    # exists as the destination; G8's exclusive mkdir under a SIMULATED race; G1 an exception inside the guard and an
    # interpreter older than 3.10 (SIMULATED).
    cs += [C('X4.outside-docs:_evidence-named-parent', 'X', 'std', 'scratch/foo_evidence/new',
             Ac(R('scratch/foo_evidence/new')), Ac(R('scratch/foo_evidence/new')), mine=True),
           C('X4.outside-docs:reserved-name-as-leaf', 'X', 'std', 'scratch/m6_collision_paper_scratch_archive',
             Ac(R('scratch/m6_collision_paper_scratch_archive')), Ac(R('scratch/m6_collision_paper_scratch_archive')),
             mine=True),
           C('X5.no-docs:scratch', 'X', 'nodocs', 'scratch/new', Ac(R('scratch/new')), Ac(R('scratch/new')), mine=True),
           C('X5.no-docs:_evidence-named-parent', 'X', 'nodocs', 'x_evidence/new', Ac(R('x_evidence/new')),
             Ac(R('x_evidence/new')), mine=True),
           C('X5.no-docs:reserved-spelling', 'X', 'nodocs', M6C, T('parent'), Rc('parent'), mine=True),
           C('X6.docs-is-a-file:scratch', 'X', 'docsfile', 'scratch/new', Ac(R('scratch/new')), Ac(R('scratch/new')),
             mine=True),
           C('X7.docs-is-a-symlink-loop:scratch', 'X', 'docsloop', 'scratch/new', Ac(R('scratch/new')), Rc('lookup'),
             names=['ELOOP'], mine=True),
           C('K5.m6c.present-at', 'K5', 'populated80', M6C, T('mkdir'), Rc('exists'), mine=True),
           C('K16.S14.race-entry-appears-before-mkdir', 'K16', 'std', 'scratch/sim_race', Ac(R('scratch/sim_race')),
             'R:text:mkdir(race)', sim=sim('S14 race fake python3', fake='race'), race='replica/scratch/sim_race',
             mine=True),
           C('K16.S15.non-OSError-exception-in-a-lookup', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('internal'),
             sim=sim('S15 RuntimeError from the stat of the resolved parent',
                     [fault('stat', '@REP@/scratch', 'RuntimeError')]), mine=True),
           C('K16.S16.python3-older-than-3.10', 'K16', 'std', 'scratch/sim_new', A_sim, Rc('internal'),
             sim=sim('S16 interpreter version 3.9.6', version='3.9.6'), names=['3.9.6'], mine=True)]
    # Phase 1b, group K17 (brief_gka_phase1b.md section 3): archives of docs/ that are links, and archive identities
    # off the docs/ chain; every case on both modes. The base accepts every fresh destination whose parent exists.
    K = 'K17'
    for tag, name, target, second in (('R', M6C, 'scratch/rtarget', 'elsewhere/to_reserved_link'),
                                      ('E', 'docs/k17_link_evidence', 'scratch/etarget', 'elsewhere/to_evidence_link'),
                                      ('U', 'docs/k17_upper_EVIDENCE', 'scratch/utarget', 'elsewhere/to_upper_link')):
        cs += [C(f'K17.{tag}1.beneath-the-link', K, 'k17', name + '/new', Ac(R(target + '/new')), Rc('archive')),
               C(f'K17.{tag}2.deeper-beneath-the-link', K, 'k17', name + '/deep/new', Ac(R(target + '/deep/new')),
                 Rc('archive')),
               C(f'K17.{tag}3.beneath-the-target-relative', K, 'k17', target + '/new', Ac(R(target + '/new')),
                 Rc('archive')),
               C(f'K17.{tag}4.beneath-the-target-absolute', K, 'k17', '@CASE@/replica/' + target + '/new',
                 Ac(R(target + '/new')), Rc('archive')),
               C(f'K17.{tag}5.through-a-second-link', K, 'k17', second + '/new', Ac(R(target + '/new')),
                 Rc('archive'))]
    cs += [C('K17.A1.reserved-link-to-an-archive-in-docs', K, 'k17', 'docs/parity_certificate_evidence/new',
             Ac(R('docs/k17_archive_evidence/new')), Rc('archive')),
           C('K17.A2.that-archive-directly', K, 'k17', 'docs/k17_archive_evidence/new',
             Ac(R('docs/k17_archive_evidence/new')), Rc('archive'), mine=True),
           C('K17.D1.dangling-links:scratch-destination', K, 'k17', 'scratch/k17_fresh', Ac(R('scratch/k17_fresh')),
             Ac(R('scratch/k17_fresh'))),
           C('K17.D2.dangling-links:fresh-docs-destination', K, 'k17', 'docs/k17_fresh_docs',
             Ac(R('docs/k17_fresh_docs')), Ac(R('docs/k17_fresh_docs'))),
           C('K17.D3.at-the-dangling-reserved-link', K, 'k17', 'docs/one_lap_realisation_evidence', T('mkdir'),
             Rc('exists')),
           C('K17.D4.at-the-dangling-suffix-link', K, 'k17', 'docs/k17_dangling_evidence', T('mkdir'), Rc('exists')),
           C('K17.D5.beneath-the-dangling-reserved-link', K, 'k17', 'docs/one_lap_realisation_evidence/new',
             T('parent'), Rc('parent'), mine=True),
           C('K17.F1.at-the-file-named-_evidence', K, 'k17', 'docs/k17_file_evidence', T('mkdir'), Rc('exists')),
           C('K17.F2.beneath-the-file-named-_evidence', K, 'k17', 'docs/k17_file_evidence/new', T('parent'),
             Rc('parent'), mine=True),
           C('K17.O1.ordinary-directory-beside-a-target', K, 'k17', 'scratch/rtarget_sibling/new',
             Ac(R('scratch/rtarget_sibling/new')), Ac(R('scratch/rtarget_sibling/new'))),
           C('K17.O2.fresh-name-beside-a-target', K, 'k17', 'scratch/rtarget_fresh', Ac(R('scratch/rtarget_fresh')),
             Ac(R('scratch/rtarget_fresh')), mine=True)]
    for code_name in ('EACCES', 'EIO', 'ELOOP'):
        for dkind, ev in (('scratch', 'scratch/k17_sim'), ('docs', 'docs/k17_sim_docs')):
            cs.append(C(f'K17.S-reserved-stat-{code_name}-{dkind}', K, 'std', ev, Ac(R(ev)), Rc('lookup'),
                        sim=sim(f'K17 stat of a reserved name fails {code_name} {dkind}',
                                [fault('stat', '@REP@/' + M6C, code_name)]),
                        names=[code_name, 'm6_collision_paper_scratch_archive']))
    for dkind, ev in (('scratch', 'scratch/k17_sim'), ('docs', 'docs/k17_sim_docs')):
        cs.append(C(f'K17.S-suffix-stat-EIO-{dkind}', K, 'std', ev, Ac(R(ev)), Rc('lookup'),
                    sim=sim(f'K17 stat of an _evidence entry fails {dkind}', [fault('stat', '@REP@/docs/m6_evidence')]),
                    names=['EIO', 'm6_evidence']))
    for dkind, ev in (('variant', UP), ('unrelated', 'docs/gka_unrelated_fresh'), ('scratch', 'scratch/k17_sim')):
        cs.append(C(f'K17.S-g3b-listing-fails-{dkind}', K, 'lettered', ev, Ac(R(ev)), Rc('lookup'),
                    sim=sim(f'K17 the G3b listing (call 1) fails {dkind}', [fault('listdir', '@REP@/docs', calls=[1])],
                            pathconf='oserror'),
                    names=['EIO'], expect_pathconf=False, expect_no_pathconf=True, mine=(dkind == 'scratch')))
    cs += [C('K17.S-probe-listing-fails-variant', K, 'lettered', UP, Ac(R(UP)), Rc('unknown-mode'),
             sim=sim('K17 the probe listing (call 2) fails variant', [fault('listdir', '@REP@/docs', calls=[2])],
                     pathconf='oserror')),
           C('K17.S-probe-listing-fails-unrelated', K, 'lettered', 'docs/gka_unrelated_fresh',
             Ac(R('docs/gka_unrelated_fresh')), Ac(R('docs/gka_unrelated_fresh')),
             sim=sim('K17 the probe listing (call 2) fails unrelated', [fault('listdir', '@REP@/docs', calls=[2])],
                     pathconf='oserror'))]
    # (mine, after r5) the _evidence name rule below docs/'s own entries, the stated limit for a deeper link out of
    # docs/, an archive name of docs/ that leads up to the replica root, and ACTUAL failures of G3b's lookups
    cs += [C('K17.N1.deeper-_evidence-directory-name-rule', K, 'k17', 'docs/ordinary/deep_evidence/new',
             Ac(R('docs/ordinary/deep_evidence/new')), Rc('archive'), names=['whose name ends in _evidence'], mine=True),
           C('K17.N2.deeper-_evidence-link-out-of-docs (limit)', K, 'k17', 'docs/ordinary/deep_link_evidence/new',
             Ac(R('scratch/dtarget/new')), Ac(R('scratch/dtarget/new')), mine=True),
           C('K17.N3.deeper-_evidence-link-out-of-docs-target-marked', K, 'k17', 'docs/ordinary/deep_marked_evidence/new',
             Ac(R('scratch/dtarget2/new')), Rc('marker'), mine=True),
           C('K17.UP1.archive-name-leads-to-the-replica-root:scratch', K, 'k17up', 'scratch/k17up_new',
             Ac(R('scratch/k17up_new')), Rc('archive'), names=['k17_up_evidence'], mine=True),
           C('K17.UP2.archive-name-leads-to-the-replica-root:outside-the-replica', K, 'k17up',
             '@CASE@/outside/scratch_out/k17up_new', Ac('outside/scratch_out/k17up_new'),
             Ac('outside/scratch_out/k17up_new'), mine=True),
           C('K17.L1.reserved-name-is-a-symlink-loop:scratch', K, 'k17loop', 'scratch/k17loop_new',
             Ac(R('scratch/k17loop_new')), Rc('lookup'), names=['ELOOP'], mine=True),
           C('K17.L2.reserved-name-is-a-symlink-loop:fresh-docs', K, 'k17loop', 'docs/k17loop_docs',
             Ac(R('docs/k17loop_docs')), Rc('lookup'), names=['ELOOP'], mine=True),
           C('K17.T1.evidence-link-through-a-file:scratch', K, 'k17notdir', 'scratch/k17notdir_new',
             Ac(R('scratch/k17notdir_new')), Rc('lookup'), names=['ENOTDIR'], mine=True)]
    lifecycles = [
        dict(id='K11/K12.life-scratch', group='K11/K12', fixture='std', steps=[
            dict(evidence='scratch/run1', exp={'base': Ac(R('scratch/run1')), 'cand': Ac(R('scratch/run1'))}),
            dict(evidence='scratch/run1', exp={'base': T('mkdir'), 'cand': Rc('exists')}),
            dict(evidence='scratch/run1/child', exp={'base': Ac(R('scratch/run1/child')), 'cand': Rc('marker')}),
            dict(evidence='@CASE@/replica/scratch/run1/deeper', exp={'base': Ac(R('scratch/run1/deeper')),
                                                                     'cand': Rc('marker')}, mine=True),
            dict(evidence='scratch/run1/child', exp={'base': T('mkdir'), 'cand': Rc('marker')}, mine=True)]),
        dict(id='K11/K12.life-docs', group='K11/K12', fixture='std', mine=True, steps=[
            dict(evidence='docs/gka_life', exp={'base': Ac(R('docs/gka_life')), 'cand': Ac(R('docs/gka_life'))}),
            dict(evidence='docs/gka_life/child', exp={'base': Ac(R('docs/gka_life/child')), 'cand': Rc('marker')}),
            dict(evidence='docs/gka_life', exp={'base': T('mkdir'), 'cand': Rc('exists')})])]
    # brief_nsc.md C2: the base is now the placed script (v2), so every r7 case expects for the BASE exactly what r7
    # expected for the previous candidate (v2), and so does the CANDIDATE, with one exception, K17.N2, now refused
    # (archive). K17.N1 keeps its outcome and class; the text required of the candidate's refusal is the archive
    # identity's (the discovery puts docs/ordinary/deep_evidence into the identity set, and the unchanged walk up
    # tests the identity before the _evidence name), the base's stays r7's.
    for c in cs:
        c['exp'] = {'base': c['exp']['cand'], 'cand': c['exp']['cand']}
        c['r7'] = True
    for seq in lifecycles:
        seq['r7'] = True
        for step in seq['steps']:
            step['exp'] = {'base': step['exp']['cand'], 'cand': step['exp']['cand']}
    n2 = [c for c in cs if c['id'].startswith('K17.N2.')]
    n1 = [c for c in cs if c['id'].startswith('K17.N1.')]
    assert len(n2) == 1 and len(n1) == 1
    n2[0]['exp']['cand'] = Rc('archive')
    n2[0]['names'] = {'cand': ["the directory of the archive 'docs/ordinary/deep_link_evidence'"]}
    n1[0]['names'] = {'base': list(n1[0]['names']),
                      'cand': ["the directory of the archive 'docs/ordinary/deep_evidence'"]}
    cs += k18_cases()
    ids = [c['id'] for c in cs]
    assert len(ids) == len(set(ids)), 'duplicate case ids'
    return cs, lifecycles


# ------------------------------------------------------------------------------------------------------ summary
def summarise():
    lines = []
    groups = {}
    for c in CASES_DONE:
        g = groups.setdefault(c['group'], dict(cases=0, met=0, not_met=0, recorded=0))
        g['cases'] += 1
        mets = [v[2] for v in c['per'].values() if v[2] is not None]
        if not mets:
            g['recorded'] += 1
        elif all(mets):
            g['met'] += 1
        else:
            g['not_met'] += 1
    runs = {}
    for r in RECORDS:
        k = (r['group'], r['kind'])
        g = runs.setdefault(k, dict(runs=0, met=0, not_met=0, recorded=0))
        g['runs'] += 1
        g['recorded' if r['met'] is None else ('met' if r['met'] else 'not_met')] += 1
    lines.append(f'=== {MODE} {RUN}: cases per group (a case is met when every run of it with an expectation is met)')
    order = ['K1', 'K2', 'K3', 'K4', 'K5', 'K6', 'K7', 'K8', 'K9', 'K10', 'K11/K12', 'K13', 'K14', 'K15', 'K16', 'K17',
             'K18', 'X']
    for gname in order:
        if gname in groups:
            g = groups[gname]
            lines.append(f'  {gname:8s} cases {g["cases"]:4d}  met {g["met"]:4d}  not met {g["not_met"]:4d}  '
                         f'recorded only {g["recorded"]:3d}')
    lines.append(f'=== {MODE} {RUN}: runs per group and kind')
    for gname in order:
        for kind in ('ACTUAL', 'SIMULATED', 'TRACED'):
            if (gname, kind) in runs:
                g = runs[(gname, kind)]
                lines.append(f'  {gname:8s} {kind:9s} runs {g["runs"]:4d}  met {g["met"]:4d}  not met {g["not_met"]:4d}  '
                             f'recorded {g["recorded"]:3d}')
    tot = dict(runs=len(RECORDS), met=sum(1 for r in RECORDS if r['met']),
               not_met=sum(1 for r in RECORDS if r['met'] is False), recorded=sum(1 for r in RECORDS if r['met'] is None))
    for kind in ('ACTUAL', 'SIMULATED', 'TRACED'):
        rr = [r for r in RECORDS if r['kind'] == kind]
        lines.append(f'  total {kind:9s} runs {len(rr)}  met {sum(1 for r in rr if r["met"])}  not met '
                     f'{sum(1 for r in rr if r["met"] is False)}  recorded {sum(1 for r in rr if r["met"] is None)}')
    lines.append(f'  total runs {tot["runs"]}  met {tot["met"]}  not met {tot["not_met"]}  recorded {tot["recorded"]}; '
                 f'cases {len(CASES_DONE)}')
    cmp = {}
    for c in CASES_DONE:
        b, t = c['per'].get('base'), c['per'].get('cand')
        if not b or not t:
            continue
        key = f'base {b[0]} / candidate {t[0]}'
        if b[0] == 'R' and t[0] == 'R':
            key += ' (same text)' if b[1] == t[1] else ''
        cmp.setdefault(key, {}).setdefault(c['group'], 0)
        cmp[key][c['group']] += 1
    lines.append(f'=== {MODE} {RUN}: base against candidate, by outcome, cases per group')
    for key in sorted(cmp):
        lines.append(f'  {key}: ' + ', '.join(f'{g} {n}' for g, n in sorted(cmp[key].items(),
                                                                         key=lambda x: order.index(x[0]))))
    classes = {}
    for r in RECORDS:
        if r['outcome'] == 'R':
            classes.setdefault(r['version'], {}).setdefault(r['outcome_detail'], 0)
            classes[r['version']][r['outcome_detail']] += 1
    lines.append(f'=== {MODE} {RUN}: refusal classes observed (runs)')
    for v in ('base', 'cand'):
        lines.append(f'  {v}: ' + ', '.join(f'{k} {n}' for k, n in sorted(classes.get(v, {}).items())))
    accepted = {v: sum(1 for r in RECORDS if r['version'] == v and r['outcome'] == 'A') for v in ('base', 'cand')}
    unknown = {v: sum(1 for r in RECORDS if r['version'] == v and r['outcome'] == '?') for v in ('base', 'cand')}
    lines.append(f'  accepted runs: base {accepted["base"]}, candidate {accepted["cand"]}; unclassified: base '
                 f'{unknown["base"]}, candidate {unknown["cand"]}')
    bad = [r for r in RECORDS if r['met'] is False]
    lines.append(f'=== {MODE} {RUN}: runs whose expectation was NOT met ({len(bad)})')
    for r in bad:
        lines.append(f'  #{r["seq"]:04d} {r["id"]} {r["version"]} expected {r["expected"]} observed '
                     f'{r["outcome"]}:{r["outcome_detail"]} exit {r["code"]} notes {r["notes"]}')
    rec_only = [r for r in RECORDS if r['met'] is None]
    lines.append(f'=== {MODE} {RUN}: runs recorded without an expectation ({len(rec_only)})')
    for r in rec_only:
        lines.append(f'  #{r["seq"]:04d} {r["id"]} {r["version"]} observed {r["outcome"]}:{r["outcome_detail"]} exit '
                     f'{r["code"]}; stderr[-1] {r["stderr"].splitlines()[-1] if r["stderr"] else ""!r}; created '
                     f'{r["created"]}')
    return lines, tot


# ------------------------------------------------------------------------------------------------------ main
code = 1
try:
    setup()
    cases, lifecycles = all_cases()
    say(f'  cases: {len(cases)} single cases and {sum(len(l["steps"]) for l in lifecycles)} lifecycle steps '
        f'(modes tied to one volume are skipped on the other)', console=True)
    for case in cases:
        if MODE in case.get('modes', ('CS', 'CI')) and (not GROUPS or case['group'] in GROUPS):
            run_case(case)
    for seq in lifecycles:
        if not GROUPS or seq['group'] in GROUPS:
            run_lifecycle(seq)
    if os.path.lexists(CASE):
        shutil.rmtree(CASE)
    status_after = git_status()
    with open(f'{A_REAL}/private/nsc_status_{MODE.lower()}_{RUN}_after.txt', 'xb') as f:
        f.write(status_after)
    lines, tot = summarise()
    lines.append(f'repository status after: {len(status_after.splitlines())} entries; identical to before: '
                 f'{"yes" if status_after == STATUS_BEFORE else "NO"}')
    named = [os.path.join(dp, n) for dp, dn, fn in os.walk(G) for n in dn + fn if 'report' in n.lower()]
    modes = sorted({r['mode_before'] for r in RECORDS})
    lines.append(f'mode label {MODE}; the independent mode check before each of the {len(RECORDS)} runs gave {modes}; '
                 f'file names containing "report": {len(named)}; {time.time() - T0:.0f} s')
    ok = tot['not_met'] == 0 and status_after == STATUS_BEFORE and not named and modes == [MODE]
    lines.append('RESULT: ' + ('RECORDED ONLY (no expectation checked)' if OPTS.record_only and ok else
                               'ALL EXPECTATIONS MET' if ok else 'EXPECTATIONS NOT MET')
                 + (f'; groups run: {sorted(GROUPS)}' if GROUPS else ''))
    with open(OUT + '/summary.txt', 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines) + '\n')
    for l in lines:
        say(l)
    for l in lines[:60]:
        print(l, flush=True)
    if len(lines) > 60:
        print(f'... ({len(lines) - 60} more lines in {OUT}/summary.txt)', flush=True)
    code = 0 if ok else 1
finally:
    if os.path.lexists(CASE):
        try:
            for dp, dn, fn in os.walk(CASE):
                for n in dn:
                    p = os.path.join(dp, n)
                    if not os.path.islink(p):
                        os.chmod(p, 0o755)
            shutil.rmtree(CASE)
        except OSError as error:
            say(f'  could not remove the case folder: {error}', console=True)
    RESF.close()
    r = tool(['hdiutil', 'detach', MNT])
    if r.returncode != 0:
        r = tool(['hdiutil', 'detach', MNT])
    if r.returncode != 0:
        r = tool(['hdiutil', 'detach', '-force', MNT])
    detached = not os.path.ismount(MNT)
    say(f'after detach: {MNT} is a mount point: {not detached}; it holds {os.listdir(MNT)}; image {IMG} '
        f'{"present" if os.path.isfile(IMG) else "ABSENT"} ({os.path.getsize(IMG) if os.path.isfile(IMG) else 0} bytes)',
        console=True)
    LOGF.close()
    with open(OUT + '/invocation.txt', 'a', encoding='utf-8') as _f:
        _f.write(f'end: {stamp()} (exit {code if detached else 4}; the image detached: {detached})\n')
sys.exit(code if detached else 4)
