"""iif_audit_r2.py -- Phase 2 (brief_iif_phase2.md): the controls of SPECIFICATION R (the independent reference inventory
of the terminal-sliding evidence of scripts/verify_parity.sh) again, on the SECOND versions (v2), in a new isolated copy
(A/w3), M2 branch lean/m2-independent-inventory-case-mode-fallback-2026-11-29. A byte copy of Phase 1's iif_audit.py
(sha256 9ddbfbe6...), changed only as follows: the defaults (A/w3, the v2 files, the label v2); this docstring (Phase
1's said "E1-E13" and did not list faultystage); the log line of load_repaired (it said "the producer is the parent's
(unchanged)" even for states that install a labelled faulty producer: now every state line names the producer it
installs); R-all's expectation of the stage's printed lines (the driver's line with 112, the scan line with 8 files and
the audit line with 112, each exactly once); the new case E16; the second LABELLED FAULTY producer X-producer-b (at
stage level and at both entry points); the check of D1 (no driver output holds the word "either").
As in Phase 1: adapted from a COPY of docs/m2_kernel_identities_empty_directory_guard_evidence/regression/kie_audit_r2.py
(a read-only input): its isolated copy, its process discipline, its fixtures (the names with a line feed, with U+2028
and with the raw guillemet; the three pairs that print alike; reviewDigits with a numeric and a string 7; the ordinary
private theorem; the private def with its generated auxiliary; PaperReview.ordinaryName; the foreign declaration; the
forbidden-dependency and stage-axiom fixtures; the renamed target) and its states are reused unchanged. Nothing is
written into the repository.

Usage: python3 -I iif_audit_r2.py [OPTIONS] SUBCOMMAND [ARG]
  OPTIONS (defaults: this Phase 2 scratch layout)
    --workdir W        everything is written beneath W (default A/w3); W must not lie inside the repository
    --repo R           the repository, read only (default /Users/liamwelsh/Claude/turmite-lean)
    --parent-sh F      scripts/verify_parity.sh as committed at ccf81af0 (sha256 11a31169...c658c; checked)
    --parent-ka F      scripts/plateau_terminal_sliding/KernelAudit.lean at ccf81af0 (sha256 01647aad...5a7; checked).
                       It is also the REPAIRED pair's producer: the repair does not change it.
    --repaired-sh F    the repaired verifier under test (default A/verify_parity_repaired_v2.sh)
    --driver F         the new driver under test (default A/KernelReference_v2.lean)
    --label L          a short label of the repaired files in names of files (default v2)
    --old-evidence D   the reference outputs (default REPO/docs/m2_kernel_identities_empty_directory_guard_evidence)
    --tracked-hashes F a `sha256  path` list of the tracked files (default B/tracked.sha256): every copied file must
                       equal its entry
  SUBCOMMANDS (each writes one log W/logs/<UTC>_<subcommand>.txt and a byte copy of this script as run)
    build              build the isolated copy W/iso ONCE (as kie_audit_r2.py's build: the tracked files under
                       TurmiteLean/ and scripts/ -- the six closed Parity modules among them, copied unseen --, the
                       eight named extra files, a copy-on-write clone of REPO/.lake/build; no .git; no evidence archive);
                       the version check, `lean --print-prefix`, the pristine stage build.
    dev FILE           DEVELOPMENT ONLY (not a control of record): the production sources with FILE installed as
                       scripts/plateau_terminal_sliding/KernelReference.lean; the stage build; the producer's own line;
                       the driver line on the pair just written. Records exit, output and timing.
    prodstage          control a, production (DIRECT): the producer's two files against OLD byte for byte; the driver
                       line (taken from the repaired verifier) on them and on a byte copy of OLD's pair.
    stageall           control a, fixture (DIRECT): the state ALL; the stream against the inspection script; the
                       driver line on the fixture pair (its count reported separately).
    mutants prod       controls b and c in the PRODUCTION environment (DIRECT): labelled derived copies M1, M2, M3, M4,
                       M7 and the extra variants E1-E16, each through the parent's final block, the repaired final
                       block and the driver line.
    mutants fixture    controls c in the FIXTURE environment (state ALL; DIRECT): M5a-c, M6 and the genuine fixture pair.
    mutants axiom      the driver's own abort (DIRECT): the state X-axiom, the driver line on the genuine production pair.
    evidence           control d: the previous milestone's 42 labelled copies, rebuilt from this phase's genuine
                       R-all / X-forbidden / prodstage outputs, through the repaired final block; compared with OLD's
                       results (regression/audit/evidence_results.json and its log).
    faultystage [X-producer|X-producer-b]   the state of a LABELLED FAULTY producer at STAGE LEVEL (DIRECT): the
                       production sources, the repaired verifier, the driver and that producer; the producer's own
                       line, then the parent's final block and the driver line on the pair it wrote (default
                       X-producer: one non-required record left out of both files; X-producer-b: the identity of
                       F1_witness._proof_1_1 written as that of the unused F1_witness._proof_1_9).
    full R-all|X-forbidden|X-axiom|X-missing|X-producer|X-producer-b   control e: ONE full run of the REPAIRED entry
                       point.
    parentfull X-producer|X-producer-b   control e: ONE full run of the PARENT entry point on a faulty-producer state.

Writes ONLY beneath W:
  W/iso/            the isolated copy. A FIXTURE, not a result: every switched file is restored from W/iso_pristine/ and
                    every created file removed before each state (deliberately exempt from the no-overwrite rule);
                    the evidence directories that full runs write inside it (W/iso/docs/...) are results, never removed.
  W/iso_pristine/   the copy's original bytes of every file that a state may switch.
  W/runs/           standard output and error of every child process (NNN_label.out / .err, opened with 'x').
  W/logs/ W/states/ W/stage/ W/derived/ W/blocks/   logs, state diffs, stage-level outputs, labelled derived copies
                    (each with DERIVED_NOTE.txt), extracted final blocks (all opened with 'x').
Child processes: git (read only, `git -C REPO ...`), cp, diff, sh, and lean/lake ONLY with W/iso as working directory,
one at a time, always under nice -n 19. Every child process except git runs with W/iso as its working directory. No
#eval, no #reduce, no evaluation of any stage: the Lean that runs is the copy's own build and audit lines, the driver,
the inspection script and the fixtures (declarations only).
This file is ASCII; every non-ASCII character it writes is built from code points (chr).
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
SPAD = os.path.dirname(HERE)
OPEN = os.path.join(SPAD, 'iif_inputs_open')
_ap = argparse.ArgumentParser()
_ap.add_argument('--workdir', default=os.path.join(HERE, 'w3'))
_ap.add_argument('--repo', default='/Users/liamwelsh/Claude/turmite-lean')
_ap.add_argument('--parent-sh', default=os.path.join(OPEN, 'verify_parity_ccf81af0.sh'))
_ap.add_argument('--parent-ka', default=os.path.join(OPEN, 'KernelAudit_ccf81af0.lean'))
_ap.add_argument('--repaired-sh', default=os.path.join(HERE, 'verify_parity_repaired_v2.sh'))
_ap.add_argument('--driver', default=os.path.join(HERE, 'KernelReference_v2.lean'))
_ap.add_argument('--label', default='v2')
_ap.add_argument('--old-evidence', default=None)
_ap.add_argument('--tracked-hashes', default=os.path.join(SPAD, 'baseline_iif', 'tracked.sha256'))
_ap.add_argument('subcommand')
_ap.add_argument('arg', nargs='?')
OPTS = _ap.parse_args()
REPO = os.path.realpath(OPTS.repo)
W = os.path.realpath(os.path.abspath(OPTS.workdir))
assert W != REPO and not W.startswith(REPO + os.sep), 'the workdir lies inside the repository'
OLD = os.path.realpath(OPTS.old_evidence or os.path.join(REPO, 'docs', 'm2_kernel_identities_empty_directory_guard_evidence'))
ISO = os.path.join(W, 'iso')
PRISTINE = os.path.join(W, 'iso_pristine')
RUNS = os.path.join(W, 'runs')
LOGS = os.path.join(W, 'logs')
PARENT_SH, PARENT_KA = os.path.realpath(OPTS.parent_sh), os.path.realpath(OPTS.parent_ka)
PARENT_SH_SHA = '11a31169c071babbbefc48ac6b5ac2e8b9ad7bfec20c3feb4f63759c566c658c'
PARENT_KA_SHA = '01647aadc01425b3b6ccad6e2c4548a268613737a2dd210e29f20b54073be5a7'
TRACKED = OPTS.tracked_hashes
os.makedirs(W, exist_ok=True)

CLOSED = ['TurmiteLean/Parity/BlankReplayCandidates.lean', 'TurmiteLean/Parity/BlankReplayCorrespondence.lean',
          'TurmiteLean/Parity/BlankReplayCoverage.lean', 'TurmiteLean/Parity/BlankReplayObservation.lean',
          'TurmiteLean/Parity/BlankReplayState.lean', 'TurmiteLean/Parity/ReplayTraversal.lean']
EXTRA = ['TurmiteLean.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
         'docs/milestone_C2_baseline_theorem_statements.txt', 'docs/theorem_statements.txt',
         'docs/milestone_C2_baseline_kernel_audit.txt', 'docs/kernel_axiom_audit.txt']
TERMINAL = 'TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean'
STAGE_STATEMENTS = 'scripts/plateau_terminal_sliding/TheoremStatements.lean'
STAGE_KA = 'scripts/plateau_terminal_sliding/KernelAudit.lean'
DRIVER_REL = 'scripts/plateau_terminal_sliding/KernelReference.lean'
VERIFIER = 'scripts/verify_parity.sh'
SWITCHED = [TERMINAL, STAGE_STATEMENTS, STAGE_KA, VERIFIER]

PYDIR = os.path.dirname(sys.executable)
BASE_ENV = {k: v for k, v in os.environ.items() if k not in ('EVIDENCE', 'TURMITE_LEAN_KERNEL_IDENTITIES',
                                                              'TURMITE_LEAN_REFERENCE_STREAM',
                                                              'TURMITE_LEAN_REFERENCE_TRANSCRIPT')}
BASE_ENV['PATH'] = PYDIR + os.pathsep + os.environ.get('PATH', '')
COUNTS = {'met': 0, 'not met': 0}
ROWS = []
LOGF = None
# The driver line the repaired verifier must carry (checked against the repaired file wherever that file is used).
DRIVER_LINE = ('TURMITE_LEAN_REFERENCE_STREAM="$EVIDENCE/plateau_terminal_sliding_kernel_identities.txt" '
               'TURMITE_LEAN_REFERENCE_TRANSCRIPT="$EVIDENCE/plateau_terminal_sliding_kernel_axiom_audit.txt" '
               'lake env lean scripts/plateau_terminal_sliding/KernelReference.lean')


def ok_line(n):
    return (f'Independent kernel inventory: {n} plateau terminal-sliding declarations; the delivered identity stream and '
            'transcript are the ones this environment requires.')


def stamp():
    return time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime())


def say(line='', console=True):
    LOGF.write(line + '\n')
    LOGF.flush()
    if console:
        print(line, flush=True)


def expect(cid, what, ok, detail='', console=True):
    COUNTS['met' if ok else 'not met'] += 1
    row = f'{cid:14s} {"met" if ok else "NOT MET":7s} {what}' + (f' -- {detail}' if detail else '')
    ROWS.append(row)
    say('  EXPECT ' + row, console=console)
    return ok


def sha256(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def sha256b(data):
    return hashlib.sha256(data).hexdigest()


def git(*a):
    return subprocess.run(['git', '-C', REPO, *a], capture_output=True, text=True, check=True).stdout


def git_status():
    return subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'status', '--porcelain'],
                          capture_output=True, text=True, check=True).stdout


def next_seq():
    nums = [int(m.group(1)) for n in os.listdir(RUNS) for m in [re.match(r'^(\d{3})_', n)] if m]
    return max(nums, default=0) + 1


def proc(argv, label, evidence=None, nice=False, extra_env=None):
    """One child process with the isolated copy as working directory; its output kept under W/runs."""
    seq = next_seq()
    stem = os.path.join(RUNS, f'{seq:03d}_{label}')
    env = dict(BASE_ENV)
    if evidence is not None:
        env['EVIDENCE'] = evidence
    if extra_env:
        env.update(extra_env)
    cmd = (['nice', '-n', '19'] if nice else []) + list(argv)
    t = time.time()
    with open(stem + '.out', 'xb') as fo, open(stem + '.err', 'xb') as fe:
        r = subprocess.run(cmd, cwd=ISO, env=env, stdout=fo, stderr=fe)
    dt = time.time() - t
    out = open(stem + '.out', 'rb').read()
    err = open(stem + '.err', 'rb').read()
    say(f'  process {seq:03d} [{label}] {" ".join(cmd)}  (cwd = the copy'
        + (f'; EVIDENCE={evidence}' if evidence is not None else '')
        + (f'; env {sorted(extra_env)}' if extra_env else '')
        + f')  exit {r.returncode}, {dt:.1f} s, stdout {len(out)} B, stderr {len(err)} B  [{stamp()}]', console=False)
    return r.returncode, out, err, dt, stem


def last_line(data):
    lines = [l for l in data.decode('utf-8', 'replace').splitlines() if l.strip()]
    return lines[-1] if lines else ''


def script_line(text, prefix):
    found = [l for l in text.decode('utf-8').split('\n') if l.startswith(prefix)]
    assert len(found) == 1, (prefix, found)
    return found[0]


def open_log(sub):
    global LOGF
    os.makedirs(LOGS, exist_ok=True)
    os.makedirs(RUNS, exist_ok=True)
    tag = time.strftime('%Y%m%dT%H%M%SZ', time.gmtime()) + '_' + sub
    LOGF = open(os.path.join(LOGS, tag + '.txt'), 'x', encoding='utf-8')
    shutil.copy2(os.path.abspath(__file__), os.path.join(LOGS, tag + '_script_used.py'))
    say(f'{os.path.basename(__file__)} {sub} -- {stamp()}')
    say(f'  this script as run: {os.path.join(LOGS, tag + "_script_used.py")} sha256 '
        f'{sha256(os.path.join(LOGS, tag + "_script_used.py"))}')
    say(f'  log: {os.path.join(LOGS, tag + ".txt")}')
    return tag


def finish(status_before):
    status_after = git_status()
    expect('end', 'repository status (rule 4) identical before and after this invocation', status_after == status_before,
           f'{len(status_after.splitlines())} lines')
    named = [os.path.join(dp, n) for dp, dn, fn in os.walk(W) for n in dn + fn if 'report' in n.lower()]
    expect('end', 'no name containing "report" beneath the workdir', not named, f'{len(named)}')
    say('=== expectations of this invocation')
    for r in ROWS:
        say(r, console=False)
    say(f'=== totals: met {COUNTS["met"]}, not met {COUNTS["not met"]}')
    say('RESULT: ' + ('ALL EXPECTATIONS MET' if COUNTS['not met'] == 0 else 'EXPECTATIONS NOT MET'))
    LOGF.close()
    sys.exit(0 if COUNTS['not met'] == 0 else 1)


def parent_bytes():
    sh, ka = open(PARENT_SH, 'rb').read(), open(PARENT_KA, 'rb').read()
    assert sha256b(sh) == PARENT_SH_SHA and sha256b(ka) == PARENT_KA_SHA, 'the parent files are not those of ccf81af0'
    return sh, ka


# ------------------------------------------------------------------------------------------------------------- build
def cmd_build(argv):
    open_log('build')
    status_before = git_status()
    say(f'  repository status before: {len(status_before.splitlines())} lines')
    assert not os.path.lexists(ISO) and not os.path.lexists(PRISTINE), 'the copy exists already'
    parent_sh, parent_ka = parent_bytes()
    expect('build', f'the parent files given ({PARENT_SH}, {PARENT_KA}) have the sha256 of ccf81af0', True)
    say(f'  workdir {W}; repository (read only) {REPO}; reference outputs {OLD}')
    tracked = [p for p in git('ls-files', '-z', '--', os.path.join(REPO, 'TurmiteLean'),
                              os.path.join(REPO, 'scripts')).split('\0') if p]
    listed = sorted(p for p in git('ls-files', '-z', '--', *[os.path.join(REPO, e) for e in EXTRA]).split('\0') if p)
    expect('build', 'the eight named extra files are tracked', listed == sorted(EXTRA), f'{listed}')
    files = sorted(set(tracked) | set(EXTRA))
    n_tl = sum(1 for p in files if p.startswith('TurmiteLean/'))
    n_sc = sum(1 for p in files if p.startswith('scripts/'))
    assert not [p for p in files if 'report' in p.lower()]
    expect('build', 'the six closed modules are tracked (copied unseen)', all(c in files for c in CLOSED))
    expect('build', 'no file of the new driver exists in the repository (it is created only inside the copy)',
           DRIVER_REL not in files and not os.path.lexists(os.path.join(REPO, DRIVER_REL)))
    for rel in files:
        src, dst = os.path.join(REPO, rel), os.path.join(ISO, rel)
        assert os.path.isfile(src) and not os.path.islink(src), rel
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copy2(src, dst)
    hashes = {rel: sha256(os.path.join(ISO, rel)) for rel in files}
    same = [rel for rel in files if hashes[rel] == sha256(os.path.join(REPO, rel))]
    with open(os.path.join(W, 'iso_sources.sha256'), 'x') as f:
        f.writelines(f'{hashes[rel]}  {rel}\n' for rel in files)
    expect('build', f'{len(files)} files copied ({n_tl} under TurmiteLean/, {n_sc} under scripts/, {len(EXTRA)} named); '
           'every copy byte-identical to the repository working tree', len(same) == len(files),
           f'{len(same)} identical; list in W/iso_sources.sha256')
    if TRACKED:
        base = {}
        for line in open(TRACKED, encoding='utf-8'):
            m = re.match(r'^([0-9a-f]{64})  (.+)$', line.rstrip('\n'))
            if m:
                base[m.group(2)] = m.group(1)
        expect('build', f'every copied file equals its entry in {TRACKED} ({len(base)} entries)',
               all(base.get(rel) == hashes[rel] for rel in files),
               f'{sum(1 for rel in files if base.get(rel) == hashes[rel])} of {len(files)} equal')
    expect('build', 'the copied verify_parity.sh and KernelAudit.lean are the parent\'s (ccf81af0) bytes',
           hashes[VERIFIER] == PARENT_SH_SHA and hashes[STAGE_KA] == PARENT_KA_SHA)
    manifest = json.load(open(os.path.join(ISO, 'lake-manifest.json'), encoding='utf-8'))
    npk = len(manifest.get('packages', []))
    if not expect('build', f'the copy\'s lake-manifest.json lists {npk} packages (0 needed: nothing may be fetched)',
                  npk == 0):
        say('STOP: Lake might try to fetch a package; nothing further is run')
        finish(status_before)
    for rel in SWITCHED:
        os.makedirs(os.path.dirname(os.path.join(PRISTINE, rel)), exist_ok=True)
        shutil.copy2(os.path.join(ISO, rel), os.path.join(PRISTINE, rel))
    os.makedirs(os.path.join(ISO, '.lake'))
    code, out, err, dt, _ = proc(['cp', '-cR', os.path.join(REPO, '.lake', 'build'), os.path.join(ISO, '.lake', 'build')],
                                 'clone_build')
    nfiles = sum(len(fn) for _, _, fn in os.walk(os.path.join(ISO, '.lake', 'build')))
    expect('build', f'copy-on-write clone of REPO/.lake/build: exit {code}, {dt:.1f} s, {nfiles} files', code == 0)
    links, gits, named, archives = [], [], [], []
    for dp, dn, fn in os.walk(ISO, followlinks=False):
        for n in dn + fn:
            p = os.path.join(dp, n)
            if os.path.islink(p):
                links.append(p)
            if n == '.git':
                gits.append(p)
            if 'report' in n.lower():
                named.append(p)
            if n.lower().endswith('_evidence') or n == 'toolchain.txt':
                archives.append(p)
    expect('build', f'the copy holds no symlink ({len(links)}), no .git ({len(gits)}), no name containing "report" '
           f'({len(named)}), no evidence archive or toolchain.txt ({len(archives)})',
           not links and not gits and not named and not archives)
    code, out, err, dt, _ = proc(['lake', 'env', 'lean', '--version'], 'version_check', nice=True)
    version = (out + err).decode('utf-8', 'replace').strip()
    expect('build', f'`lake env lean --version` in the copy: {version!r}',
           code == 0 and '4.34.1' in version and 'download' not in version.lower())
    code, out, err, dt, _ = proc(['lean', '--print-prefix'], 'print_prefix', nice=True)
    prefix = out.decode('utf-8', 'replace').strip()
    expect('build', f'`lean --print-prefix` in the copy: {prefix!r} (stderr {err.decode("utf-8", "replace").strip()!r})',
           code == 0 and os.path.isdir(prefix))
    l_build = script_line(parent_sh, 'lake build TurmiteLean.Highways.PlateauTerminalSliding.Terminal')
    code, out, err, dt, _ = proc(['sh', '-c', l_build], 'pristine_stage_build', nice=True)
    expect('build', f'pristine copy, the parent\'s own stage build line {l_build!r}: exit {code}, {dt:.1f} s; '
           f'last line {last_line(out + err)!r}', code == 0)
    finish(status_before)


# ---------------------------------------------------------------------------------------------------------- fixtures
# Fixture text (Lean, inert here), copied from kie_audit_r2.py unchanged. It exists as a .lean file only inside W/iso.
# Every non-ASCII character is built from its code point: U+00AB, U+00BB (guillemets), U+000A (line feed), U+2028 (line
# separator), U+271D (the inaccessible-name mark of Lean's Name.toString).
GL, GR, LF, LS, CROSS = chr(0xAB), chr(0xBB), chr(0x0A), chr(0x2028), chr(0x271D)
NS = 'TurmiteLean.Highways.PlateauTerminalSliding'
END = 'end TurmiteLean.Highways.PlateauTerminalSliding\n'
IMPORT_OLD = 'import TurmiteLean.Highways.PlateauTerminalSliding.Slide\n'
FOREIGN = 'TurmiteLean/ReviewFixture/Foreign.lean'
GENMOD = 'TurmiteLean/Highways/PlateauTerminalSliding/ReviewKernelNames.lean'
PROBE = 'kie_probe/Inspect.lean'
IMPORT_FOREIGN = 'import TurmiteLean.ReviewFixture.Foreign\n'
IMPORT_GEN = 'import TurmiteLean.Highways.PlateauTerminalSliding.ReviewKernelNames\n'
CREATED = [FOREIGN, GENMOD, PROBE, DRIVER_REL]

LF_NAME = GL + 'review line' + LF + 'feed' + GR
LS_NAME = GL + 'review line' + LS + 'separator' + GR
F_LF = f'private theorem {LF_NAME} : True := True.intro\n'
F_LS = f'private theorem {LS_NAME} : True := True.intro\n'
F_ORD = 'private theorem review_ordinary_private : True := True.intro\n'
F_DEF = 'private def review_private_def (n : Nat) : Fin (n + 1) := Fin.mk 0 (by omega)\n'
F_PUB = f'\ntheorem PaperReview.ordinaryName : True := {NS}.{LF_NAME}\n'
F_FOREIGN = f'theorem {NS}.review_foreign : True := True.intro\n'
FORBIDDEN_AXIOM = 'review_forbidden_dependency'
F_FOREIGN_AXIOM = f'axiom {FORBIDDEN_AXIOM} : True\n'
F_LF_FORBIDDEN = f'private theorem {LF_NAME} : True := {FORBIDDEN_AXIOM}\n'
F_STAGE_AXIOM = 'axiom review_stage_axiom : True\n'
GEN = [
    ('F-gen', f'Name.str base "review{GR} anchor"'),
    ('F-pair-a', f'Name.str base "review.twin{GR}"'),
    ('F-pair-b', f'Name.str (Name.str base "review") "twin{GR}"'),
    ('F-num-n', 'Name.num (Name.str base "reviewDigits") 7'),
    ('F-num-s', 'Name.str (Name.str base "reviewDigits") "7"'),
    ('F-pair2-a', f'Name.str (Name.str base "review.mark") "x{CROSS}"'),
    ('F-pair2-b', f'Name.str (Name.str (Name.str base "review") "mark") "x{CROSS}"'),
    ('F-pair3-a', f'Name.str (Name.num (Name.str base "reviewHidden") 7) "y{CROSS}"'),
    ('F-pair3-b', f'Name.str (Name.str (Name.str base "reviewHidden") "7") "y{CROSS}"'),
]
ALL_GEN = [label for label, _ in GEN]


def gen_module(labels):
    lines = ['import Lean', '',
             '-- Review fixtures of the isolated copy (kie): theorems added through the kernel under names that no',
             '-- source identifier can spell. Declarations only; nothing is evaluated.',
             'open Lean Elab Command in',
             'run_cmd do',
             '  let base : Name := `' + NS,
             '  let addTrue (n : Name) : CommandElabM Unit :=',
             '    liftCoreM <| addDecl <| Declaration.thmDecl',
             '      { name := n, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }']
    lines += [f'  addTrue ({expr})' for label, expr in GEN if label in labels]
    return '\n'.join(lines) + '\n'


PROBE_TEXT = '''import TurmiteLean.Highways.PlateauTerminalSliding.Terminal
import Lean

-- Inspection script of the isolated copy (kie), not part of the verifier: every constant whose defining module lies
-- under TurmiteLean.Highways.PlateauTerminalSliding, with its kind, its module, its components (s: lower-case hex of
-- the UTF-8 bytes, n: decimal; root first, preceded by their number), the hex of its Name.toString, and its
-- collectAxioms result (encoded, then the hex of each display). Declarations are inspected; nothing is evaluated.
def kieByteHex (b : UInt8) : String :=
  let s := String.mk (Nat.toDigits 16 b.toNat)
  if b.toNat < 16 then "0" ++ s else s

def kieHex (s : String) : String :=
  String.join (s.toUTF8.data.toList.map kieByteHex)

def kieComps : Lean.Name -> List String
  | .anonymous => []
  | .str p s => kieComps p ++ ["s:" ++ kieHex s]
  | .num p n => kieComps p ++ ["n:" ++ toString n]

def kieEnc (n : Lean.Name) : String :=
  let cs := kieComps n
  String.intercalate "/" (toString cs.length :: cs)

open Lean Elab Command in
run_cmd do
  let env <- getEnv
  let modOf (n : Name) : Option Name :=
    match env.getModuleIdxFor? n with
    | some idx => some env.header.moduleNames[idx.toNat]!
    | none => none
  let inStage (n : Name) : Bool :=
    match modOf n with
    | some m => (`TurmiteLean.Highways.PlateauTerminalSliding).isPrefixOf m
    | none => false
  let names := (env.constants.toList.map Prod.fst |>.filter inStage).toArray.qsort Name.lt
  for n in names do
    let kind := match env.find? n with
      | some (.thmInfo _) => "thm"
      | some (.defnInfo _) => "def"
      | some (.axiomInfo _) => "ax"
      | some (.opaqueInfo _) => "opaque"
      | some (.inductInfo _) => "induct"
      | some (.ctorInfo _) => "ctor"
      | some (.recInfo _) => "rec"
      | some (.quotInfo _) => "quot"
      | none => "none"
    let used <- collectAxioms n
    let deps := (used.qsort Name.lt).toList
    let fields := ["PROBE", kind, kieEnc ((modOf n).getD .anonymous), kieEnc n, kieHex n.toString,
      toString deps.length] ++ deps.map kieEnc ++ deps.map (fun d => kieHex d.toString)
    logInfo (String.intercalate " " fields)
  for n in [`TurmiteLean.Highways.PlateauTerminalSliding.review_foreign, `PaperReview.ordinaryName] do
    logInfo (String.intercalate " " ["LOOKUP", kieEnc n, toString (env.contains n),
      kieEnc ((modOf n).getD .anonymous), toString (inStage n)])
'''

STATES = {
    # every good fixture in ONE state (R-all and the fixture environment of the direct controls)
    'ALL': dict(imports=['foreign', 'gen'], inside=F_LF + F_LS + F_ORD + F_DEF + '\n', after=F_PUB,
                foreign=F_FOREIGN, gen=ALL_GEN),
    'X-forbidden': dict(imports=['foreign'], inside=F_LF_FORBIDDEN + '\n', after=F_PUB, foreign=F_FOREIGN_AXIOM),
    'X-axiom': dict(inside=F_STAGE_AXIOM + '\n'),
    'X-missing': dict(rename=[('theorem terminal_sliding (', 'theorem terminal_sliding_renamed ('),
                              ('#print axioms terminal_sliding\n', '#print axioms terminal_sliding_renamed\n')]),
    'PRISTINE': dict(),
}

# The LABELLED FAULTY PRODUCER of X-producer (new): the parent's KernelAudit.lean with ONE exact replacement that leaves
# one non-required record, TurmiteLean.Highways.PlateauTerminalSliding.slide_package._proof_1_3, out of BOTH files
# consistently (indices, header and trailer stay true, because the record never enters the traversal).
FAULTY_OLD = '  let names := env.constants.toList.map Prod.fst |>.filter inPlateauTerminalSliding\n'
FAULTY_NEW = FAULTY_OLD + (
    '  -- LABELLED FAULTY PRODUCER of the isolated copy (iif X-producer), never the real script: one non-required\n'
    '  -- record, slide_package._proof_1_3, is left out of both files consistently.\n'
    '  let names := names.filter (fun n => n != (`TurmiteLean.Highways.PlateauTerminalSliding.slide_package).str "_proof_1_3")\n')
FAULTY_OMITTED = (('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauTerminalSliding'), ('s', 'slide_package'),
                  ('s', '_proof_1_3'))


def faulty_producer():
    parent_sh, parent_ka = parent_bytes()
    text = parent_ka.decode('utf-8')
    assert text.count(FAULTY_OLD) == 1
    return text.replace(FAULTY_OLD, FAULTY_NEW, 1).encode('utf-8')


# The second LABELLED FAULTY PRODUCER, X-producer-b (Phase 2; the commission's FIRST bullet at the entry point): the
# parent's KernelAudit.lean with ONE exact replacement that writes the identity of F1_witness._proof_1_1 as that of the
# unused, well-formed F1_witness._proof_1_9 (one byte of the stream: M1's change); the count, the dependencies and every
# text stay genuine, so the transcript is the genuine one.
FAULTY_B_OLD = '    records := records.push (String.intercalate " " (["D", toString records.size, kernelIdentity name,\n'
FAULTY_B_NEW = (
    '    -- LABELLED FAULTY PRODUCER of the isolated copy (iif X-producer-b), never the real script: the identity of\n'
    '    -- F1_witness._proof_1_1 is written as that of the unused F1_witness._proof_1_9 (one byte of the stream); the\n'
    '    -- count, the dependencies and every text stay genuine.\n'
    '    let written := if name == (`TurmiteLean.Highways.PlateauTerminalSliding.F1_witness).str "_proof_1_1" then '
    '(`TurmiteLean.Highways.PlateauTerminalSliding.F1_witness).str "_proof_1_9" else name\n'
    '    records := records.push (String.intercalate " " (["D", toString records.size, kernelIdentity written,\n')
FAULTY_B_FROM = (('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauTerminalSliding'), ('s', 'F1_witness'),
                 ('s', '_proof_1_1'))
FAULTY_B_TO = FAULTY_B_FROM[:4] + (('s', '_proof_1_9'),)


def faulty_producer_b():
    parent_sh, parent_ka = parent_bytes()
    text = parent_ka.decode('utf-8')
    assert text.count(FAULTY_B_OLD) == 1
    return text.replace(FAULTY_B_OLD, FAULTY_B_NEW, 1).encode('utf-8')


def producer_name(kernel_audit):
    """What a state installs as scripts/plateau_terminal_sliding/KernelAudit.lean (named in every state line)."""
    if kernel_audit == parent_bytes()[1]:
        return 'the parent\'s KernelAudit.lean (ccf81af0, unchanged)'
    if kernel_audit == faulty_producer():
        return 'the LABELLED FAULTY producer X-producer (slide_package._proof_1_3 left out of both files)'
    if kernel_audit == faulty_producer_b():
        return 'the LABELLED FAULTY producer X-producer-b (F1_witness._proof_1_1 written as F1_witness._proof_1_9)'
    return 'AN UNLABELLED PRODUCER (sha256 ' + sha256b(kernel_audit) + ')'


def b_pair_check(stream, transcript):
    """X-producer-b's pair against OLD's: the stream differs in exactly one byte, its records are OLD's records with
    record 2's identity F1_witness._proof_1_1 replaced by F1_witness._proof_1_9 (dependencies and texts unchanged), the
    trailer true, and the transcript is OLD's byte for byte."""
    os_, ot = open(os.path.join(OLD, STREAM), 'rb').read(), open(os.path.join(OLD, TRANSCRIPT), 'rb').read()
    n, recs, tr = parse_stream(stream)
    on, orecs, otr = parse_stream(os_)
    want = [dict(r, name=FAULTY_B_TO) if r['name'] == FAULTY_B_FROM else r for r in orecs]
    return (len(stream) == len(os_) and sum(1 for a, b in zip(stream, os_) if a != b) == 1 and n == on == 96
            and [(r['name'], r['deps'], r['text']) for r in recs] == [(r['name'], r['deps'], r['text']) for r in want]
            and recs[2]['name'] == FAULTY_B_TO and tr == otr and transcript == ot)


def restore_pristine():
    for rel in SWITCHED:
        shutil.copy2(os.path.join(PRISTINE, rel), os.path.join(ISO, rel))
        assert sha256(os.path.join(ISO, rel)) == sha256(os.path.join(PRISTINE, rel)), rel
    keep = {os.path.join(ISO, 'TurmiteLean', 'Highways', 'PlateauTerminalSliding'),
            os.path.join(ISO, 'scripts', 'plateau_terminal_sliding')}
    for rel in CREATED:
        p = os.path.join(ISO, rel)
        if os.path.lexists(p):
            os.remove(p)
            d = os.path.dirname(p)
            if d not in keep and not os.listdir(d):
                os.rmdir(d)
    assert not any(os.path.lexists(os.path.join(ISO, rel)) for rel in CREATED)


def write_new(rel, text):
    p = os.path.join(ISO, rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'x', encoding='utf-8') as f:
        f.write(text)


def apply_state(name, verifier, kernel_audit, driver=None, probe=False):
    """Restore the pristine copy, then switch it to the state `name`; install the given verifier and inventory script
    (both REQUIRED, as bytes), the driver if given (bytes; absent otherwise) and, optionally, the inspection script.
    Records a diff of every changed or created file."""
    assert verifier is not None and kernel_audit is not None
    restore_pristine()
    spec = STATES[name]
    text = open(os.path.join(PRISTINE, TERMINAL), encoding='utf-8').read()
    imports = ''.join({'foreign': IMPORT_FOREIGN, 'gen': IMPORT_GEN}[k] for k in spec.get('imports', []))
    if imports:
        assert text.startswith(IMPORT_OLD) and text.count(IMPORT_OLD) == 1
        text = text.replace(IMPORT_OLD, IMPORT_OLD + imports, 1)
    for old, new in spec.get('rename', []):
        assert text.count(old) == 1, old
        text = text.replace(old, new, 1)
    assert text.endswith(END) and text.count(END) == 1
    text = text[:-len(END)] + spec.get('inside', '') + END + spec.get('after', '')
    with open(os.path.join(ISO, TERMINAL), 'w', encoding='utf-8') as f:
        f.write(text)
    if spec.get('foreign'):
        write_new(FOREIGN, spec['foreign'])
    if spec.get('gen'):
        write_new(GENMOD, gen_module(spec['gen']))
    if probe:
        write_new(PROBE, PROBE_TEXT)
    if driver is not None:
        p = os.path.join(ISO, DRIVER_REL)
        with open(p, 'xb') as f:
            f.write(driver)
    with open(os.path.join(ISO, VERIFIER), 'wb') as f:
        f.write(verifier)
    with open(os.path.join(ISO, STAGE_KA), 'wb') as f:
        f.write(kernel_audit)
    os.makedirs(os.path.join(W, 'states'), exist_ok=True)
    k = 0
    while True:
        diff_path = os.path.join(W, 'states', f'{name}_{next_seq():03d}_{k}.diff')
        if not os.path.lexists(diff_path):
            break
        k += 1
    changed = []
    with open(diff_path, 'x', encoding='utf-8') as f:
        for rel in SWITCHED + CREATED:
            p, q = os.path.join(PRISTINE, rel), os.path.join(ISO, rel)
            if not os.path.lexists(q):
                continue
            if os.path.lexists(p) and sha256(p) == sha256(q):
                continue
            changed.append(rel)
            r = subprocess.run(['diff', '-u', '-N', p if os.path.lexists(p) else '/dev/null', q], cwd=ISO,
                               capture_output=True)
            assert r.returncode == 1, (rel, r.returncode, r.stderr)
            f.write(r.stdout.decode('utf-8'))
    say(f'  state {name}: changed or created files {changed}; producer installed: {producer_name(kernel_audit)}; '
        f'diff against the pristine copy: {diff_path}')
    return changed, diff_path


# ------------------------------------------------------------------------------------------------- name helpers
def dec_name(enc):
    """Decode the name encoding of the stream: `k` then k times `/component`."""
    parts = enc.split('/')
    k = int(parts[0])
    assert len(parts) == k + 1, enc
    comps = []
    for p in parts[1:]:
        if p.startswith('s:'):
            comps.append(('s', bytes.fromhex(p[2:]).decode('utf-8')))
        else:
            assert p.startswith('n:') and re.fullmatch(r'0|[1-9][0-9]*', p[2:]), p
            comps.append(('n', p[2:]))
    return tuple(comps)


def enc_name(comps):
    return '/'.join([str(len(comps))] + [('s:' + c.encode('utf-8').hex()) if t == 's' else ('n:' + c) for t, c in comps])


def comps_json(comps):
    return json.dumps([c if t == 's' else int(c) for t, c in comps], ensure_ascii=True)


def statement_blocks(path):
    blocks = []
    for line in open(path, encoding='utf-8').read().splitlines():
        if line and not line[0].isspace():
            assert ' :' in line, (path, line)
            blocks.append([line.split(' :', 1)[0].lstrip('@'), [line]])
        else:
            assert blocks, (path, line)
            blocks[-1][1].append(line)
    return [(n, '\n'.join(ls)) for n, ls in blocks]


def parse_probe(data):
    recs, lookups = [], []
    for line in data.decode('utf-8', 'replace').split('\n'):
        f = line.split(' ')
        if f[0] == 'PROBE':
            nd = int(f[5])
            assert len(f) == 6 + 2 * nd, line
            recs.append(dict(kind=f[1], module=dec_name(f[2]), name=dec_name(f[3]), enc=f[3],
                             display=bytes.fromhex(f[4]).decode('utf-8'),
                             deps=[dec_name(d) for d in f[6:6 + nd]], deps_enc=f[6:6 + nd],
                             deps_display=[bytes.fromhex(h).decode('utf-8') for h in f[6 + nd:]]))
        elif f[0] == 'LOOKUP':
            lookups.append(dict(name=dec_name(f[1]), exists=f[2], module=dec_name(f[3]), in_stage=f[4]))
    return recs, lookups


def record_text(display, deps_display):
    if not deps_display:
        return "'" + display + "' does not depend on any axioms"
    return "'" + display + "' depends on axioms: [" + ', '.join(deps_display) + ']'


OUTPUTS = ['toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt', 'highways_kernel_axiom_audit.txt',
           'highways_theorem_statements.txt', 'plateau_kernel_axiom_audit.txt', 'plateau_theorem_statements.txt',
           'plateau_separation_kernel_axiom_audit.txt', 'plateau_separation_theorem_statements.txt',
           'plateau_first_contact_kernel_axiom_audit.txt', 'plateau_first_contact_theorem_statements.txt',
           'plateau_terminal_sliding_kernel_axiom_audit.txt', 'plateau_terminal_sliding_theorem_statements.txt']
TRANSCRIPT, STATEMENTS = OUTPUTS[11], OUTPUTS[12]
STREAM = 'plateau_terminal_sliding_kernel_identities.txt'
OTHER12 = [f for f in OUTPUTS if f != TRANSCRIPT]
ELEVEN = [f for f in OUTPUTS if f not in (TRANSCRIPT, STATEMENTS)]
TARGET_SHORT = ['shifted_data_iff_record', 'shifted_record_iff', 'shifted_data_iff', 'mask_avoids_K2_iff',
                'shifted_data_iff_K2', 'mask_companion_in_piDom', 'original_mask_avoids_K2', 'contact_cell_on_companion',
                'pi_witness', 'avoidance_fails_at_tau_minus_two', 'exchange_decisions_opposite', 'F1_witness',
                'F0_witness', 'shifted_data_ne_at_tau_minus_two', 'shifted_data_ne_at_tau_minus_one',
                'shifted_data_ne_at_tau', 'shifted_data_ne_at_tau_plus_one', 'four_differences',
                'three_record_differences', 'two_step_slide_iff', 'slide_requires_five', 'returnMask_shift',
                'firstSinglePass_shift', 'firstSinglePass_shift_two', 'slide_package', 'terminal_alternatives',
                'terminal_chain_of_first', 'terminal_sliding']
FOUNDATION = {(('s', 'propext'),): 'propext', (('s', 'Classical'), ('s', 'choice')): 'Classical.choice',
              (('s', 'Quot'), ('s', 'sound')): 'Quot.sound'}


def target_identity(short):
    return (('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauTerminalSliding'), ('s', short))


def load_repaired():
    sh, drv = open(os.path.realpath(OPTS.repaired_sh), 'rb').read(), open(os.path.realpath(OPTS.driver), 'rb').read()
    say(f'  repaired files ({OPTS.label}): {os.path.realpath(OPTS.repaired_sh)} sha256 {sha256b(sh)}; '
        f'{os.path.realpath(OPTS.driver)} sha256 {sha256b(drv)}; the producer that each state installs is named in its '
        'state line')
    assert script_line(sh, 'TURMITE_LEAN_REFERENCE_STREAM=') == DRIVER_LINE, 'the repaired verifier lacks the driver line'
    return sh, drv


def stage_cmds(script):
    lines = script.decode('utf-8').split('\n')
    audit = [l for l in lines if 'lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > ' in l]
    assert len(audit) == 1, audit
    d = dict(build=script_line(script, 'lake build TurmiteLean.Highways.PlateauTerminalSliding.Terminal'),
             gen=script_line(script, 'python3 scripts/plateau_terminal_sliding/generate_plateau_terminal_sliding_statement_checks.py'),
             audit=audit[0],
             stmt=script_line(script, 'lake env lean scripts/plateau_terminal_sliding/TheoremStatements.lean > '))
    drv = [l for l in lines if 'scripts/plateau_terminal_sliding/KernelReference.lean' in l and not l.startswith('#')]
    d['driver'] = drv[0] if len(drv) == 1 else None
    return d


def final_block(script):
    lines = script.decode('utf-8').split('\n')
    start = [i for i, l in enumerate(lines) if l == 'EVIDENCE="$EVIDENCE" python3 - <<\'PY\'']
    assert len(start) == 1, start
    end = lines.index('PY', start[0] + 1)
    return ('\n'.join(lines[start[0]:end + 1]) + '\n').encode('utf-8'), start[0] + 1, end + 1


def block_file(script, name):
    data, a, b = final_block(script)
    os.makedirs(os.path.join(W, 'blocks'), exist_ok=True)
    p = os.path.join(W, 'blocks', name)
    if os.path.lexists(p):
        assert open(p, 'rb').read() == data, f'{p} exists with other bytes'
    else:
        with open(p, 'xb') as f:
            f.write(data)
    say(f'  final check block {name}: lines {a}-{b} of its script, extracted byte for byte, sha256 {sha256(p)}')
    return p


def run_block(block_path, label, evidence_dir):
    code, out, err, dt, stem = proc(['sh', block_path], label, evidence=evidence_dir)
    return code, out, err, last_line(err), stem


def run_driver(line, label, evidence_dir):
    """The driver as the verifier's line runs it (or a labelled variant of that line), the copy's state fixed."""
    code, out, err, dt, stem = proc(['sh', '-c', line], label, evidence=evidence_dir, nice=True)
    lines = out.decode('utf-8', 'replace').split('\n')
    first = next((l for l in lines if l.strip()), '')
    return code, out, err, first, dt, stem


def parse_stream(data):
    """The controls' OWN decoder of the stream (independent of the verifier's and the driver's code)."""
    lines = data.decode('ascii').split('\n')
    assert lines[-1] == '', 'no final LF'
    lines = lines[:-1]
    m = re.fullmatch(r'turmite-lean-kernel-identities 1 plateau_terminal_sliding (0|[1-9][0-9]*)', lines[0])
    assert m, lines[0][:100]
    recs = []
    for i, line in enumerate(lines[1:-1]):
        f = line.split(' ')
        assert f[0] == 'D' and f[1] == str(i), line[:100]
        d = int(f[3])
        assert len(f) == d + 5, line[:100]
        recs.append(dict(name=dec_name(f[2]), enc=f[2], deps=[dec_name(x) for x in f[4:4 + d]], deps_enc=f[4:4 + d],
                         text_hex=f[-1], text=bytes.fromhex(f[-1])))
    tr = lines[-1].split(' ')
    assert tr[0] == 'end' and len(tr) == 4, lines[-1]
    return int(m.group(1)), recs, [int(x) for x in tr[1:]]


def enc_record(i, r):
    return ' '.join(['D', str(i), r['enc'], str(len(r['deps_enc']))] + r['deps_enc'] + [r['text_hex']])


def build_stream(recs, n=None, trailer=None):
    n = len(recs) if n is None else n
    lines = [f'turmite-lean-kernel-identities 1 plateau_terminal_sliding {n}'] + [enc_record(i, r) for i, r in enumerate(recs)]
    if trailer is None:
        trailer = f'end {len(recs)} {sum(len(r["deps_enc"]) for r in recs)} {sum(len(bytes.fromhex(r["text_hex"])) for r in recs)}'
    lines.append(trailer)
    return ('\n'.join(lines) + '\n').encode('ascii')


def tx(rs):
    return b''.join(r['text'] + b'\n' for r in rs)


def clone(rs):
    return [dict(r, deps_enc=list(r['deps_enc']), deps=list(r['deps'])) for r in rs]


def describe(r):
    return (f'components {comps_json(r["name"])}; dependencies {[comps_json(d) for d in r["deps"]]}; '
            f'text {ascii(r["text"].decode("utf-8"))}')


def make_derived(group, name, source_dir, note, transcript=None, stream=None, others=OTHER12, stream_is_dir=False):
    """A derived evidence folder: the given outputs copied from a genuine run, the transcript and the stream given
    (None: no such file), DERIVED_NOTE.txt saying what it is."""
    d = os.path.join(W, 'derived', group, name)
    os.makedirs(d)
    for f in others:
        shutil.copy2(os.path.join(source_dir, f), os.path.join(d, f))
    if transcript is not None:
        with open(os.path.join(d, TRANSCRIPT), 'xb') as f:
            f.write(transcript)
    if stream is not None:
        with open(os.path.join(d, STREAM), 'xb') as f:
            f.write(stream)
    if stream_is_dir:
        os.makedirs(os.path.join(d, STREAM))
    with open(os.path.join(d, 'DERIVED_NOTE.txt'), 'x', encoding='utf-8') as f:
        f.write(note)
    return d


def latest(prefix):
    hits = sorted(n for n in os.listdir(os.path.join(W, 'stage')) if n.startswith(prefix))
    assert hits, prefix
    return os.path.join(W, 'stage', hits[-1])


# ------------------------------------------------------------------------------------------------ dev (development)
def cmd_dev(argv):
    """dev FILE: DEVELOPMENT of the driver only -- not a control of record. The production sources with FILE as the
    driver; the stage build; the producer's own line; then the driver line on the pair just written."""
    tag = open_log('dev')
    status_before = git_status()
    parent_sh, parent_ka = parent_bytes()
    drv = open(argv[0], 'rb').read()
    say(f'  DEVELOPMENT run (not a control of record): driver {argv[0]} sha256 {sha256b(drv)}')
    cmds = stage_cmds(parent_sh)
    apply_state('PRISTINE', parent_sh, parent_ka, driver=drv)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['build']], 'dev_stage_build', nice=True)
    expect('dev', 'stage build exits 0', code == 0, f'{dt:.1f} s')
    sd = os.path.join(W, 'stage', f'dev_{tag}')
    os.makedirs(sd)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['audit']], 'dev_producer', evidence=sd, nice=True)
    expect('dev', 'the producer line exits 0', code == 0, f'{dt:.1f} s')
    code, out, err, first, dt, stem = run_driver(DRIVER_LINE, 'dev_driver', sd)
    say(f'  driver: exit {code}, {dt:.1f} s; stdout {len(out)} B, stderr {len(err)} B; output {stem}.out/.err')
    for l in out.decode('utf-8', 'replace').split('\n')[:60]:
        say('    | ' + ascii(l)[1:-1][:300])
    for l in err.decode('utf-8', 'replace').split('\n')[:20]:
        say('    E ' + ascii(l)[1:-1][:300])
    expect('dev', 'the driver accepts the genuine production pair and prints the 96 line',
           code == 0 and out.decode('utf-8', 'replace') == ok_line(96) + '\n', f'exit {code}')
    restore_pristine()
    finish(status_before)


# ------------------------------------------------------------------------------------------------ prodstage (a)
def cmd_prodstage(argv):
    tag = open_log('prodstage')
    status_before = git_status()
    rep_sh, drv = load_repaired()
    parent_sh, parent_ka = parent_bytes()
    cmds = stage_cmds(rep_sh)
    expect('a-prod', 'the repaired verifier carries the driver line exactly once, and the producer\'s and the '
           'statements\' lines unchanged', cmds['driver'] == DRIVER_LINE and cmds['audit'] == stage_cmds(parent_sh)['audit']
           and cmds['stmt'] == stage_cmds(parent_sh)['stmt'] and cmds['build'] == stage_cmds(parent_sh)['build'])
    apply_state('PRISTINE', rep_sh, parent_ka, driver=drv)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['build']], 'prod_stage_build', nice=True)
    expect('a-prod', 'stage build of the production sources exits 0', code == 0, f'{dt:.1f} s')
    sd = os.path.join(W, 'stage', f'prodstage_{tag}')
    os.makedirs(sd)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['audit']], 'prod_producer', evidence=sd, nice=True)
    expect('a-prod', 'the producer line exits 0 with empty standard error', code == 0 and err == b'', f'{dt:.1f} s')
    for f in (TRANSCRIPT, STREAM):
        a, b = open(os.path.join(sd, f), 'rb').read(), open(os.path.join(OLD, f), 'rb').read()
        expect('a-prod', f'the producer\'s {f} is BYTE-IDENTICAL to OLD\'s', a == b,
               f'{len(a)} B vs {len(b)} B; sha256 {sha256b(a)} vs {sha256b(b)}')
    n, recs, tr = parse_stream(open(os.path.join(sd, STREAM), 'rb').read())
    expect('a-prod', 'the stream holds N = 96 distinct identities (36 of four components, 60 of five), trailer 96 232 11663',
           n == 96 and len({r['name'] for r in recs}) == 96 and tr == [96, 232, 11663]
           and sum(1 for r in recs if len(r['name']) == 4) == 36 and sum(1 for r in recs if len(r['name']) == 5) == 60)
    code, out, err, first, dt, stem = run_driver(cmds['driver'], 'prod_driver_on_producer_pair', sd)
    expect('a-prod', 'DIRECT: the driver line on the producer\'s pair exits 0, prints exactly the one line with 96, empty '
           'standard error', code == 0 and out == (ok_line(96) + '\n').encode('ascii') and err == b'',
           f'exit {code}; {dt:.1f} s; {first!r}')
    dd = make_derived(f'prodstage_{tag}', 'NOT_EDITED_OLD_pair', OLD,
                      'NOT edited: byte copies of OLD\'s fourteen outputs (docs/m2_kernel_identities_empty_directory_guard_'
                      'evidence)\n', transcript=open(os.path.join(OLD, TRANSCRIPT), 'rb').read(),
                      stream=open(os.path.join(OLD, STREAM), 'rb').read())
    code, out, err, first, dt, stem = run_driver(cmds['driver'], 'prod_driver_on_OLD_pair', dd)
    expect('a-prod', 'DIRECT: the driver line on a byte copy of OLD\'s pair exits 0 and prints the 96 line',
           code == 0 and out == (ok_line(96) + '\n').encode('ascii') and err == b'', f'exit {code}; {first!r}')
    restore_pristine()
    finish(status_before)


# ------------------------------------------------------------------------------------------------ stageall (a)
def check_stream_against_probe(cid, sd, probe):
    transcript = open(os.path.join(sd, TRANSCRIPT), 'rb').read()
    stream = open(os.path.join(sd, STREAM), 'rb').read()
    n, recs, tr = parse_stream(stream)
    ids = [r['name'] for r in recs]
    pid = [p['name'] for p in probe]
    expect(cid, f'the stream holds N = {len(probe)} records, one per constant the inspection script selects; every '
           'identity ONCE', n == len(probe) == len(recs) and len(set(ids)) == len(ids) and set(ids) == set(pid),
           f'header {n}, records {len(recs)}, probe {len(probe)}, distinct {len(set(ids))}')
    byname = {p['name']: p for p in probe}
    texts_ok = all(r['text'].decode('utf-8') == record_text(byname[r['name']]['display'], byname[r['name']]['deps_display'])
                   and r['deps'] == byname[r['name']]['deps'] for r in recs if r['name'] in byname)
    expect(cid, 'each record\'s text and dependencies are those the inspection script derives for that identity', texts_ok)
    expect(cid, 'the transcript is the records\' texts in stream order, each + LF, byte for byte',
           transcript == b''.join(r['text'] + b'\n' for r in recs))
    pairs = {}
    for r in recs:
        pairs.setdefault(r['text'], []).append(r['name'])
    same = [v for v in pairs.values() if len(v) > 1]
    expect(cid, f'same-display pairs survive as separate identities: {len(same)} texts carried by two different '
           'identities each', len(same) == 3 and all(len(set(v)) == len(v) == 2 for v in same))
    digits = [r['name'] for r in recs if len(r['name']) >= 4 and r['name'][3] == ('s', 'reviewDigits')]
    expect(cid, 'reviewDigits with the numeric 7 and with the string "7": two identities',
           sorted(c[-1] for c in digits) == [('n', '7'), ('s', '7')], f'{[comps_json(x) for x in digits]}')
    foreign = (('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauTerminalSliding'), ('s', 'review_foreign'))
    expect(cid, 'NO identity for the imported review_foreign (defined outside the target modules)', foreign not in set(ids))
    return n, recs, tr, transcript, stream


def cmd_stageall(argv):
    tag = open_log('stageall')
    status_before = git_status()
    rep_sh, drv = load_repaired()
    parent_sh, parent_ka = parent_bytes()
    cmds = stage_cmds(rep_sh)
    apply_state('ALL', rep_sh, parent_ka, driver=drv, probe=True)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['build']], 'all_stage_build', nice=True)
    expect('a-fix', 'stage build of the state ALL exits 0', code == 0, f'{dt:.1f} s')
    sd = os.path.join(W, 'stage', f'stageall_{tag}')
    os.makedirs(sd)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['audit']], 'all_producer', evidence=sd, nice=True)
    expect('a-fix', 'the producer line exits 0 with empty standard error', code == 0 and err == b'', f'{dt:.1f} s')
    code, pout, perr, dt, pstem = proc(['lake', 'env', 'lean', PROBE], 'all_probe', nice=True)
    probe, lookups = parse_probe(pout)
    expect('a-fix', 'the inspection script exits 0', code == 0, f'{len(probe)} constants')
    n, recs, tr, transcript, stream = check_stream_against_probe('a-fix', sd, probe)
    code, out, err, first, dt, stem = run_driver(cmds['driver'], 'all_driver_on_fixture_pair', sd)
    expect('a-fix', f'DIRECT: the driver line on the fixture pair exits 0 and prints exactly the one line with the '
           f'fixture count {len(probe)}', code == 0 and out == (ok_line(len(probe)) + '\n').encode('ascii') and err == b'',
           f'exit {code}; {dt:.1f} s; {first!r}')
    say(f'  FIXTURE COUNT (reported separately): {len(probe)} declarations; the 96 production records among them: '
        f'{sum(1 for r in recs if r["text"] in set(open(os.path.join(OLD, TRANSCRIPT), "rb").read().split(chr(10).encode())))}')
    restore_pristine()
    finish(status_before)


# ------------------------------------------------------------------------------------------------ mutants (b, c)
def slug(s):
    return re.sub(r'[^A-Za-z0-9]+', '_', s).strip('_')[:60]


def stream_lines(S):
    ls = S.split(b'\n')
    assert ls[-1] == b''
    return ls


def first_v7(out):
    """The first line of the driver's standard output and the number of its lines."""
    lines = [l for l in out.decode('utf-8', 'replace').split('\n') if l]
    return (lines[0] if lines else ''), len(lines)


def run_variants(group, variants, rep_sh, parent_sh, results, env_label):
    """Each variant: (id, what, folder, driver line, expect_blocks_accept or None, note). The parent's final block, the
    repaired final block and the driver line (the copy's state fixed) on the labelled folder."""
    rb = block_file(rep_sh, f'repaired_{OPTS.label}_final_block.sh')
    pb = block_file(parent_sh, 'parent_ccf81af0_final_block.sh')
    for vid, what, folder, line, blocks_accept in variants:
        say('')
        say(f'--- {vid} ({env_label} environment): {what}')
        say(f'    folder {folder}')
        pcode, pout, perr, plast, _ = run_block(pb, f'{vid}_parent_block', folder)
        rcode, rout, rerr, rlast, _ = run_block(rb, f'{vid}_repaired_block', folder)
        say(f'    parent final block: exit {pcode}' + ('' if pcode == 0 else f'; last line {plast[:240]!r}'))
        say(f'    repaired final block: exit {rcode}' + ('' if rcode == 0 else f'; last line {rlast[:240]!r}'))
        expect(vid, 'the repaired final block (byte-identical to the parent\'s) gives the parent\'s exit and last line',
               (rcode, rlast) == (pcode, plast), console=False)
        if blocks_accept is not None:
            expect(vid, f'internally consistent: the parent\'s final block {"ACCEPTS" if blocks_accept else "rejects"} it '
                   f'(V1-V6 {"pass" if blocks_accept else "fail"})', (pcode == 0) == blocks_accept, f'exit {pcode}')
        dcode, dout, derr, dfirst, ddt, dstem = run_driver(line, f'{vid}_driver', folder)
        first, nlines = first_v7(dout)
        say(f'    DIRECT driver: exit {dcode}, {ddt:.1f} s, {nlines} lines on standard output, standard error {len(derr)} B')
        for l in dout.decode('utf-8', 'replace').split('\n')[:16]:
            if l:
                say('      | ' + (l if l.isascii() else ascii(l)[1:-1])[:700])
        expect(vid, 'the driver ends NON-ZERO with a V7 diagnostic on standard output (first line "...: error: V7: ...")',
               dcode != 0 and ': error: V7: ' in first and b'Independent kernel inventory' not in dout, f'exit {dcode}')
        results.append(dict(id=vid, what=what, environment=env_label, folder=folder, driver_line=line,
                            parent_block_exit=pcode, parent_block_last=plast, repaired_block_exit=rcode,
                            repaired_block_last=rlast, driver_exit=dcode, driver_stdout=dout.decode('utf-8', 'replace'),
                            driver_stderr=derr.decode('utf-8', 'replace'), driver_output_files=dstem))


def cmd_mutants(argv):
    which = argv[0]
    assert which in ('prod', 'fixture', 'axiom'), which
    tag = open_log('mutants_' + which)
    status_before = git_status()
    rep_sh, drv = load_repaired()
    parent_sh, parent_ka = parent_bytes()
    cmds = stage_cmds(rep_sh)
    line = cmds['driver']
    group = f'mutants_{which}_{tag}'
    results = []
    PS = latest('prodstage_2')
    FS = latest('stageall_2')
    PT, PSB = open(os.path.join(PS, TRANSCRIPT), 'rb').read(), open(os.path.join(PS, STREAM), 'rb').read()
    FT, FSB = open(os.path.join(FS, TRANSCRIPT), 'rb').read(), open(os.path.join(FS, STREAM), 'rb').read()
    expect('genuine', f'the genuine production pair (prodstage {PS}) is byte-identical to OLD\'s',
           PT == open(os.path.join(OLD, TRANSCRIPT), 'rb').read() and PSB == open(os.path.join(OLD, STREAM), 'rb').read())
    if which == 'prod':
        apply_state('PRISTINE', rep_sh, parent_ka, driver=drv)
        code, out, err, dt, stem = proc(['sh', '-c', cmds['build']], 'mut_prod_stage_build', nice=True)
        expect('env', 'the production environment is built (stage build exit 0)', code == 0, f'{dt:.1f} s')
        n, G, tr = parse_stream(PSB)
        src = (f'source: the genuine production pair {PS} (byte-identical to OLD\'s), OLD\'s twelve other outputs\n')

        def folder(vid, what, transcript, stream, stream_is_dir=False):
            return make_derived(group, f'{vid}_DERIVED_{slug(what)}', OLD, src + f'LABELLED DERIVED COPY ({vid}): {what}\n',
                                transcript=transcript, stream=stream, stream_is_dir=stream_is_dir)
        L = stream_lines(PSB)
        # M1: one byte of a non-required auxiliary's encoded identity (record 2, F1_witness._proof_1_1 -> _proof_1_9)
        i1 = 2
        assert G[i1]['name'][3:] == (('s', 'F1_witness'), ('s', '_proof_1_1')), G[i1]['name']
        f2 = L[1 + i1].decode('ascii').split(' ')
        assert f2[2].endswith('5f31')
        f2[2] = f2[2][:-1] + '9'
        new_id = dec_name(f2[2])
        assert new_id not in {r['name'] for r in G} and new_id[-1] == ('s', '_proof_1_9')
        M1S = b'\n'.join(L[:1 + i1] + [' '.join(f2).encode('ascii')] + L[2 + i1:])
        assert len(M1S) == len(PSB) and sum(1 for a, b in zip(M1S, PSB) if a != b) == 1
        # M2: a non-required record omitted from both files, indices and totals corrected (record 3)
        i2 = 3
        assert G[i2]['name'][3:] == (('s', 'F1_witness'), ('s', '_proof_1_2'))
        G2 = clone(G[:i2] + G[i2 + 1:])
        # M3: the display name changed in both files, the identity retained (record 27; same length)
        i3 = 27
        old3 = G[i3]['text']
        assert b'not_iff_of_iff_not_left' in old3 and G[i3]['name'][3] == ('s', 'not_iff_of_iff_not_left')
        G3 = clone(G)
        G3[i3]['text'] = old3.replace(b'not_iff_of_iff_not_left', b'not_iff_of_iff_not_lift', 1)
        G3[i3]['text_hex'] = G3[i3]['text'].hex()
        # M4: a different allowlisted dependency substituted, the printed status made to agree (record 29)
        i4 = 29
        assert G[i4]['deps'] == [(('s', 'propext'),)] and G[i4]['text'].endswith(b"' depends on axioms: [propext]")
        G4 = clone(G)
        G4[i4]['deps'] = [(('s', 'Quot'), ('s', 'sound'))]
        G4[i4]['deps_enc'] = [enc_name((('s', 'Quot'), ('s', 'sound')))]
        G4[i4]['text'] = G[i4]['text'][:-len(b'[propext]')] + b'[Quot.sound]'
        G4[i4]['text_hex'] = G4[i4]['text'].hex()
        # E10: a record in excess (a well-formed record of an identity the environment lacks), totals corrected
        extra_name = target_identity('review_extra')
        extra_text = b"'TurmiteLean.Highways.PlateauTerminalSliding.review_extra' does not depend on any axioms"
        G10 = clone(G) + [dict(name=extra_name, enc=enc_name(extra_name), deps=[], deps_enc=[], text=extra_text,
                               text_hex=extra_text.hex())]
        # E11: two records exchanged in both files (records 10 and 11), indices renumbered
        G11 = clone(G[:10] + [G[11], G[10]] + G[12:])
        t6 = bytearray(PT)
        p6 = PT.index(b'shifted')
        t6[p6] = ord('S')
        cut = len(b'\n'.join(L[:51])) + 1 + len(L[51]) // 2
        L7 = list(L)
        L7[11] = L7[11][:len(L7[11]) // 2] + b'\xff' + L7[11][len(L7[11]) // 2:]
        no_stream_var = line.replace('TURMITE_LEAN_REFERENCE_STREAM="$EVIDENCE/plateau_terminal_sliding_kernel_identities.txt" ', '', 1)
        no_transcript_var = line.replace('TURMITE_LEAN_REFERENCE_TRANSCRIPT="$EVIDENCE/plateau_terminal_sliding_kernel_axiom_audit.txt" ', '', 1)
        empty_stream_var = line.replace('TURMITE_LEAN_REFERENCE_STREAM="$EVIDENCE/plateau_terminal_sliding_kernel_identities.txt"',
                                        'TURMITE_LEAN_REFERENCE_STREAM=""', 1)
        assert no_stream_var != line and no_transcript_var != line and empty_stream_var != line
        V = [
            ('M1', f'one byte of record {i1}\'s encoded declaration identity changed (F1_witness._proof_1_1 -> the unused, '
             'well-formed F1_witness._proof_1_9); count, dependencies and transcript kept',
             folder('M1', 'one byte of a non-required auxiliary identity', PT, M1S), line, True),
            ('M2', f'record {i2} (F1_witness._proof_1_2, not a required target) omitted from both files; indices, header '
             'and trailer corrected; the 28 targets retained',
             folder('M2', 'a non-required record omitted from both files', tx(G2), build_stream(G2)), line, True),
            ('M3', f'the display name of record {i3} changed in both files (not_iff_of_iff_not_left -> '
             'not_iff_of_iff_not_lift, same length), the real identity retained',
             folder('M3', 'display name changed in both files', tx(G3), build_stream(G3)), line, True),
            ('M4', f'record {i4}: the dependency propext replaced by Quot.sound in both files, the printed status made to '
             'agree, the trailer\'s text total corrected',
             folder('M4', 'allowlisted dependency substituted', tx(G4), build_stream(G4)), line, True),
            ('M7', f'the genuine FIXTURE pair (stageall {FS}) presented to the production environment',
             folder('M7', 'the genuine fixture pair', FT, FSB), line, True),
            ('E1', 'the stream truncated in the middle of record 50 (no final LF)',
             folder('E1', 'stream truncated', PT, PSB[:cut]), line, False),
            ('E2', f'the transcript changed alone (offset {p6}: s -> S); the stream genuine',
             folder('E2', 'transcript changed alone', bytes(t6), PSB), line, False),
            ('E3', 'TURMITE_LEAN_REFERENCE_STREAM not set (the verifier\'s line with that assignment removed); genuine pair',
             folder('E3', 'stream variable missing', PT, PSB), no_stream_var, True),
            ('E4', 'TURMITE_LEAN_REFERENCE_TRANSCRIPT not set (the line with that assignment removed); genuine pair',
             folder('E4', 'transcript variable missing', PT, PSB), no_transcript_var, True),
            ('E5', 'the stream path names a directory (unreadable as a file); the transcript genuine',
             folder('E5', 'stream path is a directory', PT, None, stream_is_dir=True), line, False),
            ('E6', 'the transcript file absent; the stream genuine',
             folder('E6', 'transcript file absent', None, PSB), line, False),
            ('E7', 'the stream holds a byte that is not UTF-8 (0xff in the middle of record 10\'s line)',
             folder('E7', 'stream not UTF-8', PT, b'\n'.join(L7)), line, False),
            ('E8', 'the stream with CR LF line ends throughout',
             folder('E8', 'stream with CRLF', PT, PSB.replace(b'\n', b'\r\n')), line, False),
            ('E9', 'the stream empty (0 bytes); the transcript genuine',
             folder('E9', 'stream empty', PT, b''), line, False),
            ('E10', 'a record in excess: a well-formed record of an identity the environment lacks '
             '(TurmiteLean.Highways.PlateauTerminalSliding.review_extra) appended in both files, totals corrected',
             folder('E10', 'a record in excess', tx(G10), build_stream(G10)), line, True),
            ('E11', 'records 10 and 11 exchanged in both files, indices renumbered (the order changed)',
             folder('E11', 'two records exchanged', tx(G11), build_stream(G11)), line, True),
            ('E12', 'the transcript empty; the stream genuine',
             folder('E12', 'transcript empty', b'', PSB), line, False),
            ('E13', 'TURMITE_LEAN_REFERENCE_STREAM set to the empty string; genuine pair',
             folder('E13', 'stream variable empty', PT, PSB), empty_stream_var, True),
            ('E14', 'the stream genuine plus one more LF after its final LF',
             folder('E14', 'stream with an extra LF', PT, PSB + b'\n'), line, False),
            ('E15', 'the stream\'s header count alone changed (N = 97)',
             folder('E15', 'header count changed', PT, PSB.replace(b'plateau_terminal_sliding 96\n', b'plateau_terminal_sliding 97\n', 1)),
             line, False),
            ('E16', f'TURMITE_LEAN_REFERENCE_STREAM not set AND the transcript changed alone (offset {p6}: s -> S); the '
             'stream genuine (D1: the transcript sentence where no stream was read)',
             folder('E16', 'stream variable missing and transcript changed', bytes(t6), PSB), no_stream_var, False),
        ]
        run_variants(group, V, rep_sh, parent_sh, results, 'production')
        expect('b', 'control b: the PARENT\'s final block accepts M1 and M2 (exit 0)',
               all(r['parent_block_exit'] == 0 for r in results if r['id'] in ('M1', 'M2')))
        e16 = [l for l in next(r for r in results if r['id'] == 'E16')['driver_stdout'].split('\n') if l]
        expect('E16', 'the driver names the unset stream variable, then gives D1\'s sentence on the transcript: "The '
               f'delivered transcript is not the one this environment requires: its first difference is at byte offset '
               f'{p6}."', len(e16) == 2 and e16[0].endswith(': error: V7: the identity stream cannot be compared: '
               'TURMITE_LEAN_REFERENCE_STREAM is not set; the environment requires N = 96 records.')
               and e16[1] == f'The delivered transcript is not the one this environment requires: its first difference '
               f'is at byte offset {p6}.', f'{e16!r}')
    elif which == 'fixture':
        apply_state('ALL', rep_sh, parent_ka, driver=drv)
        code, out, err, dt, stem = proc(['sh', '-c', cmds['build']], 'mut_fixture_stage_build', nice=True)
        expect('env', 'the fixture environment (state ALL) is built (stage build exit 0)', code == 0, f'{dt:.1f} s')
        n, G, tr = parse_stream(FSB)
        src = f'source: the genuine fixture pair {FS} (state ALL), OLD\'s twelve other outputs\n'

        def folder(vid, what, transcript, stream):
            return make_derived(group, f'{vid}_DERIVED_{slug(what)}', OLD, src + f'LABELLED DERIVED COPY ({vid}): {what}\n',
                                transcript=transcript, stream=stream)
        pairs = [i for i in range(len(G) - 1) if G[i]['text'] == G[i + 1]['text']]
        expect('fixture', f'the fixture pair holds three same-display pairs, each two adjacent records ({pairs})',
               len(pairs) == 3 and all(G[i]['name'] != G[i + 1]['name'] for i in pairs))
        V = []
        for label, i in zip('abc', pairs):
            G5 = clone(G)
            G5[i]['name'], G5[i + 1]['name'] = G[i + 1]['name'], G[i]['name']
            G5[i]['enc'], G5[i + 1]['enc'] = G[i + 1]['enc'], G[i]['enc']
            S5 = build_stream(G5)
            assert len(S5) == len(FSB) and {r['enc'] for r in G5} == {r['enc'] for r in G}
            V.append((f'M5{label}', f'the identity fields of records {i} and {i + 1} exchanged (same display '
                      f'{ascii(G[i]["text"].decode("utf-8"))[:120]}): the set of identities and the count unchanged, the '
                      'transcript untouched', folder(f'M5{label}', f'identity fields exchanged {label}', FT, S5), line, True))
        V.append(('M6', 'the genuine 96-declaration PRODUCTION pair (OLD\'s, byte-identical to prodstage) presented to the '
                  'fixture environment', folder('M6', 'the genuine production pair', PT, PSB), line, True))
        run_variants(group, V, rep_sh, parent_sh, results, 'fixture')
        d0 = folder('F0', 'NOT EDITED genuine fixture pair', FT, FSB)
        code, out, err, first, dt, stem = run_driver(line, 'F0_driver', d0)
        expect('F0', f'the genuine fixture pair against its own environment: exit 0 and the line with the fixture count {n}',
               code == 0 and out == (ok_line(n) + '\n').encode('ascii'), f'exit {code}; {first!r}')
    else:
        apply_state('X-axiom', rep_sh, parent_ka, driver=drv)
        code, out, err, dt, stem = proc(['sh', '-c', cmds['build']], 'mut_axiom_stage_build', nice=True)
        expect('env', 'the X-axiom environment is built (stage build exit 0)', code == 0, f'{dt:.1f} s')
        sd = os.path.join(W, 'stage', f'xaxiom_{tag}')
        os.makedirs(sd)
        code, out, err, dt, stem = proc(['sh', '-c', cmds['audit']], 'xaxiom_producer', evidence=sd, nice=True)
        t = open(os.path.join(sd, TRANSCRIPT), 'rb').read()
        hits = [l for l in t.decode('utf-8', 'replace').split('\n') if 'Unproved project declaration' in l]
        say(f'  the producer in this state: exit {code}; {hits!r}')
        expect('X-axiom-d', 'for comparison, the producer aborts in this state (non-zero, "Unproved project declaration")',
               code != 0 and bool(hits))
        d = make_derived(group, 'XA_DERIVED_genuine_production_pair', OLD, 'NOT edited: OLD\'s fourteen outputs, presented '
                         'to the X-axiom environment\n', transcript=PT, stream=PSB)
        code, out, err, first, dt, stem = run_driver(line, 'xaxiom_driver', d)
        say(f'  DIRECT driver in the X-axiom environment: exit {code}; first line {first!r}')
        expect('X-axiom-d', 'the driver stops on its own: non-zero, "V7: the independent inventory stops: unproved project '
               'declaration: TurmiteLean.Highways.PlateauTerminalSliding.review_stage_axiom"',
               code != 0 and first.endswith('error: V7: the independent inventory stops: unproved project declaration: '
                                            'TurmiteLean.Highways.PlateauTerminalSliding.review_stage_axiom'), f'{first!r}')
        results.append(dict(id='X-axiom-d', folder=d, driver_exit=code, driver_stdout=out.decode('utf-8', 'replace')))
    expect('D1', 'no driver output of this batch holds the word "either"',
           not any('either' in r.get('driver_stdout', '') for r in results), f'{len(results)} driver outputs')
    with open(os.path.join(W, 'derived', group, 'results.json'), 'x', encoding='utf-8') as f:
        json.dump(results, f, indent=1, ensure_ascii=True)
    say(f'  results: {os.path.join(W, "derived", group, "results.json")}')
    restore_pristine()
    finish(status_before)


# ------------------------------------------------------------------------------------------------ full runs (e)
FULL = {'R-all': 'ALL', 'X-forbidden': 'X-forbidden', 'X-axiom': 'X-axiom', 'X-missing': 'X-missing',
        'X-producer': 'PRISTINE', 'X-producer-b': 'PRISTINE'}


def driver_lines(out):
    """The lines of a full run's standard output that the driver printed: its one line, or its V7 diagnostic (the
    error line and the lines that follow it, up to 24)."""
    lines = out.decode('utf-8', 'replace').split('\n')
    ok = [l for l in lines if l.startswith('Independent kernel inventory: ')]
    err = [i for i, l in enumerate(lines) if 'KernelReference.lean:' in l and ': error: ' in l]
    diag = lines[err[0]:err[0] + 24] if err else []
    return ok, [l for l in diag if l]


def cmd_full(argv):
    """full R-all|X-forbidden|X-axiom|X-missing|X-producer|X-producer-b: ONE full run of the REPAIRED entry point in the
    copy (the repaired verifier, the driver and the producer -- the parent's, or for X-producer and X-producer-b the
    LABELLED FAULTY producer of that name -- installed), then the checks of that control."""
    label = argv[0]
    assert label in FULL, label
    tag = open_log('full_' + label)
    status_before = git_status()
    rep_sh, drv = load_repaired()
    parent_sh, parent_ka = parent_bytes()
    ka = {'X-producer': faulty_producer(), 'X-producer-b': faulty_producer_b()}.get(label, parent_ka)
    apply_state(FULL[label], verifier=rep_sh, kernel_audit=ka, driver=drv, probe=(label == 'R-all'))
    ev = 'docs/iif_' + label.lower().replace('-', '_') + '_' + tag[:15].lower() + '_evidence'
    E = os.path.join(ISO, ev)
    assert not os.path.lexists(E)
    t0 = stamp()
    code, out, err, dt, stem = proc(['sh', os.path.join(ISO, VERIFIER)], f'{label}_full_run', evidence=ev, nice=True)
    say(f'  FULL RUN (ENTRY POINT, repaired) {label}: started {t0}, {dt:.1f} s, exit {code}; last line of standard output '
        f'{last_line(out)!r}; last line of standard error {last_line(err)[:400]!r}; output {stem}.out/.err; EVIDENCE={ev}')
    present = [f for f in OUTPUTS + [STREAM] if os.path.exists(os.path.join(E, f))]
    say(f'  outputs present: {len(present)} of 14; missing {[f for f in OUTPUTS + [STREAM] if f not in present]}')
    stage = [l for l in out.decode('utf-8', 'replace').splitlines() if 'plateau terminal-sliding' in l]
    say(f'  terminal-sliding lines printed: {stage!r}')
    ok, diag = driver_lines(out)
    say(f'  the driver\'s line(s) on standard output: {ok!r}')
    for l in diag:
        say('    V7 | ' + l[:700])
    if label == 'R-all':
        expect(label, 'the full run exits 0 and its last line is "verify_parity: PASS"',
               code == 0 and last_line(out) == 'verify_parity: PASS', f'{dt:.1f} s')
        expect(label, 'all thirteen historical outputs and the stream were written', len(present) == 14)
        code2, pout, perr, dt2, pstem = proc(['lake', 'env', 'lean', PROBE], 'R-all_probe', nice=True)
        probe, lookups = parse_probe(pout)
        expect(label, 'the inspection script exits 0', code2 == 0, f'{len(probe)} constants')
        n, recs, tr, transcript, stream = check_stream_against_probe(label, E, probe)
        expect(label, f'the driver printed exactly its one line, with the fixture count N = {n}, and no diagnostic',
               ok == [ok_line(n)] and not diag)
        expect(label, f'the stage printed exactly three terminal-sliding lines, each once: the driver\'s line with N = '
               f'{n}, the scan line for 8 files (the driver among them) and the audit line with N = {n}, and N = 112',
               n == 112 and stage == [ok_line(n), 'Proof-source scan passed for 8 plateau terminal-sliding Lean files.',
                                      f'Kernel dependency audit passed for {n} plateau terminal-sliding declarations.'],
               f'{stage!r}')
        blocks = statement_blocks(os.path.join(E, STATEMENTS))
        old_blocks = statement_blocks(os.path.join(OLD, STATEMENTS))
        extra = [b for b in blocks if b not in old_blocks]
        expect(label, 'statements = the 36 production blocks (same text, order) plus exactly the public fixture\'s',
               len(old_blocks) == 36 and [b for b in blocks if b in old_blocks] == old_blocks and len(extra) == 1
               and extra[0][0] == 'PaperReview.ordinaryName', f'{len(blocks)} blocks')
        diffs = [f for f in ELEVEN if open(os.path.join(E, f), 'rb').read() != open(os.path.join(OLD, f), 'rb').read()]
        expect(label, 'the other eleven historical outputs are byte-identical to OLD\'s', not diffs, f'differing {diffs}')
    else:
        expect(label, 'the full run ends non-zero and never prints "verify_parity: PASS"',
               code != 0 and b'verify_parity: PASS' not in out, f'exit {code}')
        if label == 'X-forbidden':
            last = last_line(err)
            expect(label, 'all thirteen outputs and the stream were written (the run reached the final block)',
                   len(present) == 14)
            n, recs, tr = parse_stream(open(os.path.join(E, STREAM), 'rb').read())
            expect(label, f'the driver passed (its one line, N = {n}): the stream is the one this environment requires',
                   ok == [ok_line(n)] and not diag)
            bad = [r for r in recs if any(d not in FOUNDATION for d in r['deps'])]
            for r in bad:
                say('    record with a dependency outside the three: ' + describe(r))
            axiom_id = (('s', FORBIDDEN_AXIOM),)
            expect(label, f'the stream carries the forbidden dependency {comps_json(axiom_id)} in exactly two records: '
                   'PaperReview.ordinaryName and the line-feed theorem', len(bad) == 2 and all(r['deps'] == [axiom_id]
                   for r in bad) and {r['name'][-1] for r in bad} == {('s', 'ordinaryName'), ('s', 'review line' + LF + 'feed')})
            expect(label, 'the failure is V3, quoting the first such record (PaperReview.ordinaryName)',
                   last.startswith('AssertionError: V3: record ') and repr(bad[0]['text'].decode('utf-8')) in last,
                   f'{last[:300]!r}')
        elif label == 'X-axiom':
            text = open(os.path.join(E, TRANSCRIPT), 'rb').read() if TRANSCRIPT in present else b''
            hits = [l for l in text.decode('utf-8', 'replace').splitlines() if 'Unproved project declaration' in l]
            for l in hits:
                say(f'    printed into {TRANSCRIPT}: {l!r}')
            expect(label, 'the traversal aborted: lean wrote "Unproved project declaration: '
                   'TurmiteLean.Highways.PlateauTerminalSliding.review_stage_axiom" into the transcript file; no stream; '
                   'the run stopped at the inventory, before the driver', bool(hits) and hits[-1].endswith(
                       'Unproved project declaration: TurmiteLean.Highways.PlateauTerminalSliding.review_stage_axiom')
                   and STREAM not in present and STATEMENTS not in present and not ok and not diag, f'exit {code}')
        elif label == 'X-missing':
            last = last_line(err)
            want = 'AssertionError: V4: required target missing from the audit: TurmiteLean.Highways.PlateauTerminalSliding.terminal_sliding'
            n, recs, tr = parse_stream(open(os.path.join(E, STREAM), 'rb').read())
            expect(label, 'all thirteen outputs and the stream were written', len(present) == 14)
            expect(label, f'the driver passed (its one line, N = {n}): the stream is the one this environment requires',
                   ok == [ok_line(n)] and not diag)
            expect(label, f'the failure is V4: {want!r}', last == want, f'{last[:300]!r}')
        elif label == 'X-producer-b':
            S = open(os.path.join(E, STREAM), 'rb').read()
            T = open(os.path.join(E, TRANSCRIPT), 'rb').read()
            expect(label, 'the faulty producer b wrote both files: the stream is OLD\'s with exactly one byte changed, '
                   'record 2\'s identity F1_witness._proof_1_1 written as F1_witness._proof_1_9 (count, dependencies, '
                   'texts and trailer genuine), and the transcript is OLD\'s byte for byte', b_pair_check(S, T))
            expect(label, 'the run stopped AT THE DRIVER: no statements file, no "Kernel dependency audit passed" line, no '
                   'driver success line, and the V7 diagnostic on standard output naming record 2',
                   STATEMENTS not in present and not any('Kernel dependency audit passed' in l for l in stage)
                   and not ok and bool(diag) and ': error: V7: the delivered identity stream is not the one this '
                   'environment requires' in diag[0] and 'in record 2 of the required stream' in diag[0], f'{diag[:1]!r}')
            expect(label, 'the diagnostic names the declaration identity as the part that differs',
                   any(l.startswith('The part that differs there is the declaration identity: ') for l in diag))
            expect(label, 'no line of the V7 diagnostic holds the word "either" (D1)', not any('either' in l for l in diag))
        else:
            n, recs, tr = parse_stream(open(os.path.join(E, STREAM), 'rb').read())
            T = open(os.path.join(E, TRANSCRIPT), 'rb').read()
            on, orecs, otr = parse_stream(open(os.path.join(OLD, STREAM), 'rb').read())
            kept = [r for r in orecs if r['name'] != FAULTY_OMITTED]
            expect(label, 'the faulty producer wrote both files, internally consistent: N = 95, the 95 records are OLD\'s '
                   'records without slide_package._proof_1_3 (same identities, dependencies and texts, re-indexed), the '
                   'transcript exactly their texts, the trailer true',
                   n == 95 and len(orecs) == 96 and len(kept) == 95
                   and [(r['enc'], r['deps_enc'], r['text_hex']) for r in recs] == [(r['enc'], r['deps_enc'], r['text_hex']) for r in kept]
                   and T == tx(kept) and tr == [95, sum(len(r['deps']) for r in kept), sum(len(r['text']) for r in kept)])
            expect(label, 'the run stopped AT THE DRIVER: no statements file, no "Kernel dependency audit passed" line, no '
                   'driver success line, and the V7 diagnostic on standard output',
                   STATEMENTS not in present and not any('Kernel dependency audit passed' in l for l in stage)
                   and not ok and bool(diag) and ': error: V7: the delivered identity stream is not the one this '
                   'environment requires' in diag[0], f'{diag[:1]!r}')
            expect(label, 'the diagnostic names the lacked record slide_package._proof_1_3 and the counts 95 and 96',
                   any('lacks 1 record(s) of the environment' in l and 'slide_package._proof_1_3' in l for l in diag)
                   and any('N = 95' in l and 'N = 96' in l for l in diag))
            expect(label, 'no line of the V7 diagnostic holds the word "either"; its last line is D1\'s transcript sentence',
                   not any('either' in l for l in diag) and diag[-1].startswith(
                       'The delivered transcript is not the one this environment requires: its first difference is at '
                       'byte offset '), f'{diag[-1:]!r}')
    restore_pristine()
    finish(status_before)


def cmd_faultystage(argv):
    """faultystage [X-producer|X-producer-b]: the state of a LABELLED FAULTY producer at STAGE LEVEL (DIRECT): the
    production sources, the repaired verifier, the driver and that producer; the producer's own line, then the parent's
    final block and the driver line on the pair it wrote (with OLD's twelve other outputs). X-producer (the default, as
    in Phase 1): one non-required record left out of both files; X-producer-b: record 2's identity F1_witness._proof_1_1
    written as that of the unused F1_witness._proof_1_9 (M1's one byte), the transcript genuine. A preview of the full
    run of the same name."""
    which = argv[0] if argv else 'X-producer'
    assert which in ('X-producer', 'X-producer-b'), which
    b = which == 'X-producer-b'
    cid, pfx = which + '-d', ('faultyb' if b else 'faulty')
    tag = open_log('faultystage' + ('_X-producer-b' if b else ''))
    status_before = git_status()
    rep_sh, drv = load_repaired()
    parent_sh, parent_ka = parent_bytes()
    cmds = stage_cmds(rep_sh)
    apply_state('PRISTINE', rep_sh, faulty_producer_b() if b else faulty_producer(), driver=drv)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['build']], pfx + '_stage_build', nice=True)
    expect(cid, 'stage build exits 0', code == 0, f'{dt:.1f} s')
    sd = os.path.join(W, 'stage', f'faultystage{"_b" if b else ""}_{tag}')
    os.makedirs(sd)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['audit']], pfx + '_producer', evidence=sd, nice=True)
    expect(cid, 'the faulty producer line exits 0 with empty standard error', code == 0 and err == b'',
           f'{dt:.1f} s; stderr {err[:300]!r}')
    S, T = open(os.path.join(sd, STREAM), 'rb').read(), open(os.path.join(sd, TRANSCRIPT), 'rb').read()
    n, recs, tr = parse_stream(S)
    if b:
        expect(cid, 'the pair is internally consistent and is OLD\'s pair with record 2\'s identity F1_witness._proof_1_1 '
               'written as F1_witness._proof_1_9 (one byte of the stream; count, dependencies, texts, trailer and the '
               'transcript genuine)', b_pair_check(S, T))
        dd = os.path.join(W, 'derived')
        m1 = sorted(os.path.join(dd, g, f) for g in (os.listdir(dd) if os.path.isdir(dd) else [])
                    if g.startswith('mutants_prod_') for f in os.listdir(os.path.join(dd, g))
                    if f.startswith('M1_DERIVED_'))
        expect(cid, 'the pair is byte-identical to the labelled copy M1 of mutants prod (the same one-byte change)',
               len(m1) == 1 and open(os.path.join(m1[0], STREAM), 'rb').read() == S
               and open(os.path.join(m1[0], TRANSCRIPT), 'rb').read() == T, f'{m1}')
    else:
        on, orecs, otr = parse_stream(open(os.path.join(OLD, STREAM), 'rb').read())
        kept = [r for r in orecs if r['name'] != FAULTY_OMITTED]
        expect(cid, 'the pair is internally consistent and is OLD\'s pair without slide_package._proof_1_3 (N = 95)',
               n == 95 and [(r['enc'], r['deps_enc'], r['text_hex']) for r in recs] == [(r['enc'], r['deps_enc'], r['text_hex']) for r in kept]
               and T == tx(kept) and tr[0] == 95)
    d = make_derived(f'faultystage_{tag}', ('XPB_NOT_EDITED_faulty_producer_b_pair' if b else 'XP_NOT_EDITED_faulty_producer_pair'),
                     OLD, f'NOT edited: the pair written by the LABELLED FAULTY producer {which} ({sd}) and OLD\'s twelve '
                     'other outputs\n', transcript=T, stream=S)
    pb = block_file(parent_sh, 'parent_ccf81af0_final_block.sh')
    code, out, err, last, stem = run_block(pb, pfx + '_parent_block', d)
    n_want = 96 if b else 95
    expect(cid, f'the PARENT\'s final block accepts the pair (exit 0, {n_want} declarations)', code == 0 and
           f'Kernel dependency audit passed for {n_want} plateau terminal-sliding declarations.' in out.decode().splitlines(),
           f'exit {code}; {last!r}')
    code, out, err, first, dt, stem = run_driver(cmds['driver'], pfx + '_driver', d)
    for l in out.decode('utf-8', 'replace').split('\n')[:12]:
        if l:
            say('      | ' + (l if l.isascii() else ascii(l)[1:-1])[:700])
    if b:
        expect(cid, 'the driver rejects it: non-zero, V7, naming record 2 and the declaration identity',
               code != 0 and ': error: V7: the delivered identity stream is not the one this environment requires' in first
               and 'in record 2 of the required stream' in first
               and b'The part that differs there is the declaration identity: ' in out, f'exit {code}; {first!r}')
    else:
        expect(cid, 'the driver rejects it: non-zero, V7, the lacked slide_package._proof_1_3 named',
               code != 0 and ': error: V7: ' in first and b'lacks 1 record(s) of the environment' in out
               and b'slide_package._proof_1_3' in out, f'exit {code}')
    expect(cid, 'the driver\'s output holds no word "either" (D1); its standard error is empty',
           b'either' not in out and err == b'', f'stderr {len(err)} B')
    restore_pristine()
    finish(status_before)


def cmd_parentfull(argv):
    """parentfull X-producer|X-producer-b: ONE full run of the PARENT entry point (ccf81af0; no driver file in the copy)
    on the state of that LABELLED FAULTY producer (the production sources and the producer): the parent must PASS, which
    shows that the coordinated omission (X-producer) or the one-byte identity change (X-producer-b) passes V1-V6 at a
    full run."""
    label = argv[0]
    assert label in ('X-producer', 'X-producer-b'), label
    b = label == 'X-producer-b'
    ka = faulty_producer_b() if b else faulty_producer()
    n_want = 96 if b else 95
    tag = open_log('parentfull_' + label)
    status_before = git_status()
    parent_sh, parent_ka = parent_bytes()
    apply_state('PRISTINE', parent_sh, ka)
    expect(label, 'the copy holds the PARENT verifier, the faulty producer of this state and no driver file',
           sha256(os.path.join(ISO, VERIFIER)) == PARENT_SH_SHA and not os.path.lexists(os.path.join(ISO, DRIVER_REL))
           and open(os.path.join(ISO, STAGE_KA), 'rb').read() == ka)
    ev = 'docs/iif_parentfull_' + label.lower().replace('-', '_') + '_' + tag[:15].lower() + '_evidence'
    E = os.path.join(ISO, ev)
    assert not os.path.lexists(E)
    t0 = stamp()
    code, out, err, dt, stem = proc(['sh', os.path.join(ISO, VERIFIER)], f'{label}_parent_full_run', evidence=ev, nice=True)
    say(f'  FULL RUN (ENTRY POINT, PARENT) {label}: started {t0}, {dt:.1f} s, exit {code}; last line of standard output '
        f'{last_line(out)!r}; last line of standard error {last_line(err)[:400]!r}; output {stem}.out/.err; EVIDENCE={ev}')
    present = [f for f in OUTPUTS + [STREAM] if os.path.exists(os.path.join(E, f))]
    stage = [l for l in out.decode('utf-8', 'replace').splitlines() if 'plateau terminal-sliding' in l]
    say(f'  outputs present: {len(present)} of 14; terminal-sliding lines printed: {stage!r}')
    n, recs, tr = parse_stream(open(os.path.join(E, STREAM), 'rb').read())
    expect(label, f'the PARENT entry point ACCEPTS the {"one-byte identity change" if b else "coordinated omission"}: '
           f'exit 0, last line "verify_parity: PASS", "Kernel dependency audit passed for {n_want} plateau '
           'terminal-sliding declarations."',
           code == 0 and last_line(out) == 'verify_parity: PASS' and n == n_want and stage ==
           ['Proof-source scan passed for 6 plateau terminal-sliding Lean files.',
            f'Kernel dependency audit passed for {n_want} plateau terminal-sliding declarations.'], f'exit {code}; {stage!r}')
    if b:
        expect(label, 'the pair that passed is the faulty producer b\'s: OLD\'s stream with exactly one byte changed '
               '(record 2\'s identity), the transcript OLD\'s byte for byte',
               b_pair_check(open(os.path.join(E, STREAM), 'rb').read(), open(os.path.join(E, TRANSCRIPT), 'rb').read()))
    expect(label, 'all fourteen outputs were written', len(present) == 14)
    restore_pristine()
    finish(status_before)


# ------------------------------------------------------------------------------------------------ evidence (d)
def find_one(prefix):
    hits = sorted(n for n in os.listdir(os.path.join(ISO, 'docs')) if n.startswith(prefix) and n.endswith('_evidence'))
    assert len(hits) == 1, (prefix, hits)
    return os.path.join(ISO, 'docs', hits[0])


def cmd_evidence(argv):
    """evidence (control d): the previous milestone's labelled copies (the derivations of kie_audit_r2.py's
    cmd_evidence, copied unchanged), rebuilt from THIS phase's genuine R-all, X-forbidden and prodstage outputs, through
    the REPAIRED final block (byte-identical to the parent's), each result compared with OLD's
    (regression/audit/evidence_results.json; folder paths normalised); then, as an addition, the driver line on every
    copy in its own environment (ALL for the R-all copies, PRISTINE for the production copies, X-forbidden for
    X-forbidden-b): it must end non-zero with a V7 diagnostic for each."""
    tag = open_log('evidence')
    status_before = git_status()
    rep_sh, drv = load_repaired()
    parent_sh, parent_ka = parent_bytes()
    cmds = stage_cmds(rep_sh)
    apply_state('PRISTINE', rep_sh, parent_ka, driver=drv)
    rb = block_file(rep_sh, f'repaired_{OPTS.label}_final_block.sh')
    pb = block_file(parent_sh, 'parent_ccf81af0_final_block.sh')
    expect('d', 'the repaired final block is byte-identical to the parent\'s', open(rb, 'rb').read() == open(pb, 'rb').read())
    RA = find_one('iif_r_all_')
    XF = find_one('iif_x_forbidden_')
    PS = latest('prodstage_2')
    T = open(os.path.join(RA, TRANSCRIPT), 'rb').read()
    S = open(os.path.join(RA, STREAM), 'rb').read()
    n, G, tr = parse_stream(S)
    say(f'  genuine R-all evidence {RA}: transcript sha256 {sha256b(T)}, stream sha256 {sha256b(S)}, N = {n}')
    old_ra_t = open(os.path.join(OLD, 'regression', 'audit', 'fixture_run',
                                 'LABELLED_fixture_run_plateau_terminal_sliding_kernel_axiom_audit.txt'), 'rb').read()
    old_ra_s = open(os.path.join(OLD, 'regression', 'audit', 'fixture_run',
                                 'LABELLED_fixture_run_plateau_terminal_sliding_kernel_identities.txt'), 'rb').read()
    expect('d', 'this phase\'s genuine R-all pair is byte-identical to the previous milestone\'s fixture-run pair '
           '(OLD/regression/audit/fixture_run/)', T == old_ra_t and S == old_ra_s)
    group = f'evidence_{tag}'
    results = []

    def idx(pred, what):
        hits = [i for i, r in enumerate(G) if pred(r)]
        assert hits, what
        return hits[0]

    i_lf = idx(lambda r: r['name'][-1] == ('s', 'review line' + LF + 'feed'), 'F-lf')
    i_ts = idx(lambda r: r['name'] == target_identity('terminal_sliding'), 'terminal_sliding')
    i_d2 = idx(lambda r: len(r['deps']) == 2 and r['deps'][0] != r['deps'][1], 'two dependencies')
    i_cc = idx(lambda r: (('s', 'Classical'), ('s', 'choice')) in r['deps'], 'Classical.choice')
    i_d0 = idx(lambda r: not r['deps'] and len(r['name']) == 4 and r['name'][3][1] not in TARGET_SHORT, 'd = 0')
    i_num = idx(lambda r: r['name'][-1] == ('n', '7') and len(r['name']) == 5, 'F-num numeric')
    k = idx(lambda r: len(r['name']) == 4 and r['name'][3][1] not in TARGET_SHORT and r['name'][0] == ('s', 'TurmiteLean')
            and len(r['deps']) > 0, 'an ordinary production record')
    j_swap = next(j for j in range(len(G) - 1) if G[j]['text'] != G[j + 1]['text'])
    lines = S.split(b'\n')
    assert lines[-1] == b'' and len(lines) == n + 3

    def lines_join(ls):
        return b'\n'.join(ls)

    def rec_line(i, f):
        ls = list(lines)
        ls[1 + i] = f(ls[1 + i].decode('ascii')).encode('ascii')
        return lines_join(ls)

    def field_edit(i, pos, f):
        return rec_line(i, lambda line: ' '.join(x if p != pos else f(x) for p, x in enumerate(line.split(' '))))

    def last_comp(field, f):
        parts = field.split('/')
        parts[-1] = f(parts[-1])
        return '/'.join(parts)

    extra = b"'TurmiteLean.Highways.PlateauTerminalSliding.review_extra' does not depend on any axioms\n"
    t6 = bytearray(T)
    p6 = T.index(b'shifted')
    t6[p6] = ord('S')
    V5 = 'AssertionError: V5: the transcript is not, byte for byte'
    variants = [
        ('T1', 'transcript cut in the middle of its last record', 'V5', T[:-10], S, V5),
        ('T2', 'transcript cut: its last record removed', 'V5', tx(G[:-1]), S, V5),
        ('T3', 'transcript extended by one well-formed record', 'V5', T + extra, S, V5),
        ('T4', 'transcript with one record duplicated (the line-feed theorem)', 'V5',
         tx(G[:i_lf + 1] + [G[i_lf]] + G[i_lf + 1:]), S, V5),
        ('T5', f'transcript with two records swapped (records {j_swap} and {j_swap + 1})', 'V5',
         tx(G[:j_swap] + [G[j_swap + 1], G[j_swap]] + G[j_swap + 2:]), S, V5),
        ('T6', f'transcript with one byte changed (offset {p6}: s -> S)', 'V5', bytes(t6), S, V5),
        ('T7', 'transcript empty', 'V5', b'', S, V5),
        ('S1', f'stream with a record removed (record {k}, nothing adjusted)', 'V1 (record count)', T,
         lines_join(lines[:1 + k] + lines[2 + k:]), 'AssertionError: V1: the stream holds '),
        ('S1b', f'stream with a record removed (record {k}; indices, header and trailer adjusted)', 'V5', T,
         build_stream(clone(G)[:k] + clone(G)[k + 1:]), V5),
        ('S2', f'stream with a record duplicated (record {k}, nothing adjusted)', 'V1 (record count)', T,
         lines_join(lines[:2 + k] + [lines[1 + k]] + lines[2 + k:]), 'AssertionError: V1: the stream holds '),
        ('S2b', f'stream with a record duplicated (record {k}; indices, header and trailer adjusted)', 'V2', T,
         build_stream(clone(G)[:k + 1] + [clone(G)[k]] + clone(G)[k + 1:]), 'AssertionError: V2: the declaration identity'),
        ('S3', 'stream with a wrong index (record 5 carries 6)', 'V1 (index)', T, field_edit(5, 1, lambda x: '6'),
         'AssertionError: V1: record 5 carries the index'),
        ('S4', f'stream with a wrong header count ({n + 1})', 'V1 (record count)', T,
         lines_join([f'turmite-lean-kernel-identities 1 plateau_terminal_sliding {n + 1}'.encode('ascii')] + lines[1:]),
         'AssertionError: V1: the stream holds '),
        ('S5', 'stream with a wrong trailer total (the dependency sum + 1)', 'V1 (trailer totals)', T,
         lines_join(lines[:-2] + [f'end {tr[0]} {tr[1] + 1} {tr[2]}'.encode('ascii'), b'']),
         'AssertionError: V1: the trailer does not hold the true totals'),
        ('S6', 'stream without its trailer', 'V1 (trailer)', T, lines_join(lines[:-2] + [b'']),
         'AssertionError: V1: the last line of the identity stream is not its trailer'),
        ('S7', 'stream with text after the trailer', 'V1 (trailer)', T, S + b'text after the trailer\n',
         'AssertionError: V1: the last line of the identity stream is not its trailer'),
        ('S8', 'stream without its final LF', 'V1 (LF-terminated)', T, S[:-1],
         'AssertionError: V1: the identity stream does not end with an LF'),
        ('S9', 'stream with a CR (the header ends CR LF)', 'V1 (ASCII/LF)', T, S.replace(b'\n', b'\r\n', 1),
         'AssertionError: V1: the identity stream holds a byte that is not printable ASCII or LF'),
        ('S10', 'stream with an empty line after the header', 'V1 (empty line)', T, S.replace(b'\n', b'\n\n', 1),
         'AssertionError: V1: the identity stream holds an empty line'),
        ('S11', f'stream with a non-ASCII byte pair C2 BB at the start of record {k}', 'V1 (ASCII/LF)', T,
         lines_join(lines[:1 + k] + [b'\xc2\xbb' + lines[1 + k]] + lines[2 + k:]),
         'AssertionError: V1: the identity stream holds a byte that is not printable ASCII or LF'),
        ('S12', f'stream with upper-case hex (the text of record {k})', 'V1 (hex grammar)', T,
         rec_line(k, lambda line: ' '.join(line.split(' ')[:-1] + [line.split(' ')[-1].upper()])),
         f'AssertionError: V1: the text of record {k} is not lower-case hexadecimal of whole bytes'),
        ('S13', f'stream with an odd number of hex digits (the last name component of record {k})', 'V1 (hex grammar)', T,
         field_edit(k, 2, lambda x: last_comp(x, lambda c: c[:-1])),
         f'AssertionError: V1: a string component of the name of record {k} is not lower-case hexadecimal of whole bytes'),
        ('S14', f'stream with hex that is not UTF-8 (the last name component of record {k} = s:ff)', 'V1 (UTF-8)', T,
         field_edit(k, 2, lambda x: last_comp(x, lambda c: 's:ff')),
         f'AssertionError: V1: a string component of the name of record {k} is not valid UTF-8'),
        ('S15', 'stream with a leading zero in a number (record 7 carries the index 07)', 'V1 (decimal grammar)', T,
         field_edit(7, 1, lambda x: '07'), 'AssertionError: V1: a record index is not a decimal without leading zeros'),
        ('S15b', f'stream with a leading zero in a numeric component (record {i_num}: n:07)', 'V1 (component grammar)', T,
         field_edit(i_num, 2, lambda x: last_comp(x, lambda c: 'n:07')),
         f'AssertionError: V1: the name of record {i_num} holds a component that is neither s:HEX nor n:DECIMAL'),
        ('S16', f'stream with a wrong component count (the name of record {k}: 4 -> 5)', 'V1 (component count)', T,
         field_edit(k, 2, lambda x: '5' + x[1:]), f'AssertionError: V1: the name of record {k} does not hold exactly its 5 components'),
        ('S17', f'stream with a dependency outside the three (record {i_d2}: its first dependency -> sorryAx)', 'V3', T,
         field_edit(i_d2, 4, lambda x: enc_name((('s', 'sorryAx'),))),
         f'AssertionError: V3: record {i_d2} depends on an identity outside'),
        ('S17b', f'stream with the one-component name "Classical.choice" as a dependency (record {i_cc})', 'V3', T,
         rec_line(i_cc, lambda line: line.replace(' ' + enc_name((('s', 'Classical'), ('s', 'choice'))) + ' ',
                                                  ' ' + enc_name((('s', 'Classical.choice'),)) + ' ', 1)),
         f'AssertionError: V3: record {i_cc} depends on an identity outside'),
        ('S18', f'stream with a dependency twice (record {i_d2}: its second dependency = its first)', 'V3', T,
         field_edit(i_d2, 5, lambda x: G[i_d2]['deps_enc'][0]), f'AssertionError: V3: record {i_d2} lists a dependency twice'),
        ('S19', f'stream with a declaration identity twice (record {k + 1} carries the name of record {k})', 'V2', T,
         field_edit(k + 1, 2, lambda x: G[k]['enc']),
         f'AssertionError: V2: the declaration identity of record {k + 1} occurs in an earlier record'),
        ('S20', f'stream whose dependency fields disagree with the status text (record {i_d2}: d -> 0; trailer adjusted)',
         'V6', T, build_stream([dict(r, deps_enc=[], deps=[]) if i == i_d2 else r for i, r in enumerate(clone(G))]),
         f'AssertionError: V6: the text of record {i_d2}'),
        ('S20b', f'stream whose dependency fields disagree with the status text (record {i_d0}: d 0 -> 1, propext; trailer '
         'adjusted)', 'V6', T, build_stream([dict(r, deps_enc=[enc_name((('s', 'propext'),))], deps=[(('s', 'propext'),)])
                                             if i == i_d0 else r for i, r in enumerate(clone(G))]),
         f'AssertionError: V6: the text of record {i_d0}'),
        ('S21', 'a required target\'s record (terminal_sliding) removed from BOTH files (stream adjusted)', 'V4',
         tx(G[:i_ts] + G[i_ts + 1:]), build_stream(clone(G)[:i_ts] + clone(G)[i_ts + 1:]),
         'AssertionError: V4: required target missing from the audit: TurmiteLean.Highways.PlateauTerminalSliding.terminal_sliding'),
        ('S22', 'stream file empty (0 bytes)', 'V1 (LF-terminated)', T, b'',
         'AssertionError: V1: the identity stream does not end with an LF'),
        ('S23', 'stream with N = 0 (header and trailer only) and an empty transcript', 'V1 (nonempty inventory)', b'',
         b'turmite-lean-kernel-identities 1 plateau_terminal_sliding 0\nend 0 0 0\n',
         'AssertionError: V1: Empty plateau terminal-sliding kernel dependency audit'),
        ('S24', 'stream file missing', 'V1 (stream written)', T, None, 'AssertionError: V1: the identity stream '),
    ]
    old_rows = {r['id']: r for r in json.load(open(os.path.join(OLD, 'regression', 'audit', 'evidence_results.json'),
                                                      encoding='utf-8'))}

    def norm(text, folder):
        return text.replace(folder, '<FOLDER>')

    def compare(vid, folder, code, last):
        o = old_rows[vid]
        o_exit = o.get('repaired_exit', o.get('parent_exit'))   # OLD's U rows carry the repaired exit as parent_exit
        same = (code == o_exit and norm(last, folder) == norm(o['repaired_last'], o['folder']))
        expect(vid, 'the same rejection with the same reason as in OLD (exit and last line, folder paths normalised)',
               same, f'exit {code} vs {o_exit}; last {last[:160]!r}', console=False)
        return same

    src_note = (f'source: the genuine R-all run {RA} (transcript sha256 {sha256b(T)}, stream sha256 {sha256b(S)}); the '
                'twelve other outputs are byte copies of that run\'s\n')
    folders = []
    for vid, what, check, tbytes, sbytes, want in variants:
        d = make_derived(group, f'{vid}_DERIVED_{slug(what)}', RA, src_note + f'LABELLED DERIVED COPY ({vid}): {what}; '
                         f'intended check {check}\n', transcript=tbytes, stream=sbytes)
        code, out, err, last, stem = run_block(rb, f'{vid}_repaired_block', d)
        ok = code != 0 and last.startswith(want)
        expect(vid, f'{what}: rejected by the repaired block, {check}', ok, f'exit {code}; last line {last[:200]!r}',
               console=False)
        same = compare(vid, d, code, last)
        results.append(dict(id=vid, what=what, intended=check, folder=d, repaired_exit=code, repaired_last=last, met=ok,
                            same_as_old=same, environment='ALL'))
        folders.append((vid, d, 'ALL'))
    PT = open(os.path.join(PS, TRANSCRIPT), 'rb').read()
    PSB = open(os.path.join(PS, STREAM), 'rb').read()
    pn, PG, ptr = parse_stream(PSB)
    pk = next(i for i, r in enumerate(PG) if r['name'][-1][1] not in TARGET_SHORT and i not in (0, len(PG) - 1))
    plast_rec = len(PG) - 1
    changed = PG[pk]['text'].replace(b"' ", b"x' ", 1)
    uvars = [
        ('U1', f'transcript cut: its last record removed (record {plast_rec}: '
         f'{"a required target" if PG[plast_rec]["name"][-1][1] in TARGET_SHORT else "not a required target"})',
         b''.join(r['text'] + b'\n' for r in PG[:-1])),
        ('U2', 'transcript extended by one well-formed record', PT + extra),
        ('U3', f'transcript with one record duplicated (record {pk}, not a required target)',
         b''.join(r['text'] + b'\n' for r in PG[:pk + 1] + [PG[pk]] + PG[pk + 1:])),
        ('U4', f'transcript with two records swapped (records {pk} and {pk + 1})',
         b''.join(r['text'] + b'\n' for r in PG[:pk] + [PG[pk + 1], PG[pk]] + PG[pk + 2:])),
        ('U5', f'transcript with one byte inserted into a name that is not a required target (record {pk})',
         b''.join((changed if i == pk else r['text']) + b'\n' for i, r in enumerate(PG))),
    ]
    for vid, what, tbytes in uvars:
        d = make_derived(group, f'{vid}_DERIVED_{slug(what)}', OLD,
                         f'source: prodstage {PS} (genuine transcript and stream of the production sources) and OLD\'s '
                         f'twelve other outputs\nLABELLED DERIVED COPY ({vid}): {what}\n', transcript=tbytes, stream=PSB)
        code, out, err, last, stem = run_block(rb, f'{vid}_repaired_block', d)
        ok = code != 0 and last.startswith(V5)
        expect(vid, f'{what}: rejected by the repaired block, V5', ok, f'exit {code}; last line {last[:200]!r}', console=False)
        same = compare(vid, d, code, last)
        results.append(dict(id=vid, what=what, intended='V5', folder=d, repaired_exit=code, repaired_last=last, met=ok,
                            same_as_old=same, environment='PRISTINE'))
        folders.append((vid, d, 'PRISTINE'))
    XT = open(os.path.join(XF, TRANSCRIPT), 'rb').read()
    XS = open(os.path.join(XF, STREAM), 'rb').read()
    xn, XG, xtr = parse_stream(XS)
    xp = next(i for i, r in enumerate(XG) if r['name'] == (('s', 'PaperReview'), ('s', 'ordinaryName')))
    XG2 = [r for i, r in enumerate(XG) if i != xp]
    xlf = next(i for i, r in enumerate(XG2) if r['name'][-1] == ('s', 'review line' + LF + 'feed'))
    d = make_derived(group, 'X-forbidden-b_DERIVED_public_record_removed_from_both', XF,
                     f'source: the genuine X-forbidden run {XF}\nLABELLED DERIVED COPY (X-forbidden-b): the '
                     f'PaperReview.ordinaryName record removed from the transcript and the stream (indices, header and '
                     f'trailer adjusted), so that V3 reaches the line-feed theorem\n',
                     transcript=b''.join(r['text'] + b'\n' for r in XG2), stream=build_stream(XG2))
    code, out, err, last, stem = run_block(rb, 'X-forbidden-b_repaired_block', d)
    want = (f'AssertionError: V3: record {xlf} depends on an identity outside propext, Classical.choice and Quot.sound: '
            + repr(XG2[xlf]['text'].decode('utf-8')))
    ok = code != 0 and last == want
    expect('X-forbidden-b', 'the repaired block rejects the line-feed theorem itself for its forbidden dependency (V3), '
           'the reason OLD\'s expectation names (the same formula; met in OLD)', ok, f'last line {last[:300]!r}')
    results.append(dict(id='X-forbidden-b', folder=d, repaired_exit=code, repaired_last=last, met=ok, environment='X-forbidden'))
    folders.append(('X-forbidden-b', d, 'X-forbidden'))
    n_rej = sum(1 for r in results if r['met'])
    n_same = sum(1 for r in results if r.get('same_as_old'))
    expect('d', f'all {len(results)} labelled copies rejected by the repaired final block ({n_rej}); the {len(old_rows)} '
           f'with a row in OLD\'s results give OLD\'s exit and reason ({n_same})',
           len(results) == 42 and n_rej == 42 and n_same == len(old_rows) == 41)
    say('')
    say('=== addition: the driver line on every labelled copy, in its own environment (DIRECT)')
    for env_name in ('ALL', 'PRISTINE', 'X-forbidden'):
        apply_state(env_name, rep_sh, parent_ka, driver=drv)
        code, out, err, dt, stem = proc(['sh', '-c', cmds['build']], f'evidence_{env_name}_stage_build', nice=True)
        expect('d-driver', f'the {env_name} environment is built (stage build exit 0)', code == 0, f'{dt:.1f} s')
        for vid, d, e in folders:
            if e != env_name:
                continue
            code, out, err, first, dt, stem = run_driver(cmds['driver'], f'{vid}_evidence_driver', d)
            ok = code != 0 and ': error: V7: ' in first and b'Independent kernel inventory' not in out
            expect(vid, f'the driver ({env_name} environment) ends non-zero with a V7 diagnostic', ok,
                   f'exit {code}; {first[first.find("V7:"):][:200]!r}', console=False)
            for r in results:
                if r['id'] == vid:
                    r.update(driver_exit=code, driver_stdout=out.decode('utf-8', 'replace'))
    n_drv = sum(1 for r in results if r.get('driver_exit', 0) != 0 and ': error: V7: ' in r.get('driver_stdout', ''))
    expect('d-driver', f'the driver rejected all 42 copies with a V7 diagnostic ({n_drv})', n_drv == 42)
    expect('D1', 'no driver output of the 42 holds the word "either"',
           not any('either' in r.get('driver_stdout', '') for r in results), f'{len(results)} driver outputs')
    with open(os.path.join(W, 'derived', group, 'results.json'), 'x', encoding='utf-8') as f:
        json.dump(results, f, indent=1, ensure_ascii=True)
    say(f'  results: {os.path.join(W, "derived", group, "results.json")}')
    restore_pristine()
    finish(status_before)


SUBCOMMANDS = {'build': cmd_build, 'dev': cmd_dev, 'prodstage': cmd_prodstage, 'stageall': cmd_stageall,
               'mutants': cmd_mutants, 'full': cmd_full, 'parentfull': cmd_parentfull, 'evidence': cmd_evidence,
               'faultystage': cmd_faultystage}

if __name__ == '__main__':
    assert OPTS.subcommand in SUBCOMMANDS, f'usage: iif_audit_r2.py [OPTIONS] {"|".join(SUBCOMMANDS)} [ARG]'
    SUBCOMMANDS[OPTS.subcommand]([OPTS.arg] if OPTS.arg else [])
