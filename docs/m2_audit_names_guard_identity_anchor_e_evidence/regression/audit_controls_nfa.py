"""audit_controls_nfa.py -- controls of the terminal-sliding kernel-audit validation of scripts/verify_parity.sh (M2,
branch lean/m2-audit-names-guard-identity-anchor-e-2026-11-28, Phase 1 steps 5-6). Adapted from the previous
milestone's docs/m2_verifier_repair_terminal_contact_evidence/regression/private_audit_controls.py (byte copy in
orig/private_audit_controls.py): the same isolated copy and process discipline; new fixtures and controls.

Usage:
  python3 -I audit_controls_nfa.py WORKDIR --repo REPO --baseline BASELINE_SH --old-evidence OLD_DIR
                                   [--under-test SCRIPT_SH] [--tracked-hashes SHASUM_LIST] [--observe-only]
                                   [--form full|open]

  BASELINE_SH  scripts/verify_parity.sh as committed at 6a1e91bf.
  SCRIPT_SH    the script under test (required unless --observe-only).
  OLD_DIR      docs/m2_verifier_repair_terminal_contact_evidence, read only: its thirteen verifier outputs are the
               reference of every comparison (the 96 audit records, the 36 statement blocks, the other eleven files).
  --form       how PaperReview.ordinaryName (after the namespace's `end`) names the private theorem: `full` (by its
               full name; tried first) or `open` (an `open ... in` line before it; the ONE other form, tried by the
               observation only if `full` does not elaborate). The full controls use the form the observation found.

--observe-only (step 5): build the copy, check it, apply the R-both fixture, run the verifier's own stage build,
inventory, statement-generator and statement lines, print every audit record that the 96 reference records do not
contain and every statement block that the 36 reference blocks do not contain, EXACTLY as Lean printed them, restore.

WORKDIR must not exist yet or be an empty directory; this script writes ONLY beneath it:
  WORKDIR/script_used.py  a byte copy of this script as run.
  WORKDIR/iso/       the isolated copy, built from REPO's working tree by an explicit file list (the tracked files under
                     TurmiteLean/ and scripts/ -- the six closed Parity modules copied unseen: bytes and hashes only --,
                     TurmiteLean.lean, lakefile.toml, lake-manifest.json, lean-toolchain and the four docs/*.txt files
                     read by scripts/verify_preserved_milestones.py). Its scripts/verify_parity.sh is replaced by the
                     script under test (by the baseline under --observe-only); .lake/build is a copy-on-write clone
                     (cp -cR) of REPO/.lake/build. No .git, no evidence archive, no link into REPO. Its fixture files are
                     SWITCHED between states (restored from WORKDIR/pristine/ before each state): the copy is a fixture,
                     not a result, and is deliberately exempt from the no-overwrite rule.
  WORKDIR/pristine/  the copy's original bytes of Terminal.lean and of the stage's TheoremStatements.lean.
  WORKDIR/states/    for each fixture state, `diff -u -N` of every changed file against the pristine copy.
  WORKDIR/stage/     EVIDENCE directories of the stage-level runs.
  WORKDIR/derived/   evidence directories made of the R-both run's twelve other outputs plus one audit: LABELLED
                     derived ones (an edited copy of a genuine audit) and NOT-edited ones (a real stage inventory); each
                     holds DERIVED_NOTE.txt saying which.
  WORKDIR/blocks/    the final check blocks extracted byte for byte from BASELINE_SH and SCRIPT_SH.
  WORKDIR/runs/      standard output and error of every child process.
  WORKDIR/audit_controls_log.txt  (written as the run proceeds).
Processes: git (read only: ls-files with absolute pathspecs; --no-optional-locks status --porcelain before and after,
asserted equal), cp, diff, sh (the verifier, its extracted blocks, its own stage command lines), lean/lake (only inside
WORKDIR/iso, one at a time, always under nice -n 19). Every child process except git runs with WORKDIR/iso as its
working directory; git runs as git -C REPO. The fixtures are declarations only: no #eval, #reduce, no evaluation.
Exit status 0 iff every expectation is met.
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time

ap = argparse.ArgumentParser()
ap.add_argument('workdir')
ap.add_argument('--repo', required=True)
ap.add_argument('--baseline', required=True)
ap.add_argument('--old-evidence', required=True)
ap.add_argument('--under-test')
ap.add_argument('--tracked-hashes')
ap.add_argument('--observe-only', action='store_true')
ap.add_argument('--form', choices=('full', 'open'), default='full')
args = ap.parse_args()
assert args.observe_only or args.under_test, '--under-test is required unless --observe-only'

W = os.path.realpath(os.path.abspath(args.workdir))
REPO = os.path.realpath(args.repo)
OLD = os.path.realpath(args.old_evidence)
if os.path.lexists(W):
    assert os.path.isdir(W) and not os.listdir(W), 'WORKDIR must be an empty directory'
else:
    os.makedirs(W)
assert W != REPO and not W.startswith(REPO + os.sep), 'WORKDIR lies inside the repository'
shutil.copy2(os.path.abspath(__file__), os.path.join(W, 'script_used.py'))
ISO = os.path.join(W, 'iso')
PRISTINE = os.path.join(W, 'pristine')
D = {k: os.path.join(W, k) for k in ('states', 'stage', 'derived', 'blocks', 'runs')}
for d in D.values():
    os.makedirs(d)
BASELINE = open(args.baseline, 'rb').read()
SCRIPT = open(args.under_test, 'rb').read() if args.under_test else BASELINE
LOGF = open(os.path.join(W, 'audit_controls_log.txt'), 'x', encoding='utf-8')
ROWS, COUNTS, INFO = [], {'met': 0, 'not met': 0}, []
T0 = time.time()


def say(line='', console=True):
    LOGF.write(line + '\n')
    LOGF.flush()
    if console:
        print(line, flush=True)


def stamp():
    return time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime())


def expect(cid, what, ok, detail=''):
    COUNTS['met' if ok else 'not met'] += 1
    row = f'{cid:9s} {"met" if ok else "NOT MET":7s} {what}' + (f' -- {detail}' if detail else '')
    ROWS.append(row)
    say('  EXPECT ' + row)
    return ok


def observe(cid, what, detail):
    row = f'{cid:9s} {"record":7s} {what} -- {detail}'
    INFO.append(row)
    say('  OBSERVE ' + row)


def sha256(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def git(*a):
    return subprocess.run(['git', '-C', REPO, *a], capture_output=True, text=True, check=True).stdout


def git_status():
    return subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'status', '--porcelain'],
                          capture_output=True, text=True, check=True).stdout


PYDIR = os.path.dirname(sys.executable)
BASE_ENV = {k: v for k, v in os.environ.items() if k != 'EVIDENCE'}
BASE_ENV['PATH'] = PYDIR + os.pathsep + os.environ.get('PATH', '')
SEQ = [0]


def proc(argv, label, evidence=None, nice=False):
    """Run one child process with the isolated copy as working directory; keep its output under WORKDIR/runs."""
    SEQ[0] += 1
    stem = os.path.join(D['runs'], f'{SEQ[0]:02d}_{label}')
    env = dict(BASE_ENV)
    if evidence is not None:
        env['EVIDENCE'] = evidence
    cmd = (['nice', '-n', '19'] if nice else []) + list(argv)
    t = time.time()
    with open(stem + '.out', 'x') as fo, open(stem + '.err', 'x') as fe:
        r = subprocess.run(cmd, cwd=ISO, env=env, stdout=fo, stderr=fe)
    dt = time.time() - t
    out = open(stem + '.out', encoding='utf-8', errors='replace').read()
    err = open(stem + '.err', encoding='utf-8', errors='replace').read()
    say(f'  process #{SEQ[0]:02d} [{label}] {" ".join(cmd)}  (cwd = the copy'
        + (f'; EVIDENCE={evidence}' if evidence is not None else '') + f')  exit {r.returncode}, {dt:.1f} s, '
        f'stdout {len(out)} B, stderr {len(err)} B  [{stamp()}]')
    return r.returncode, out, err, dt


def last_line(text):
    lines = [l for l in text.splitlines() if l.strip()]
    return lines[-1] if lines else ''


def script_line(text, prefix):
    found = [l for l in text.decode('utf-8').split('\n') if l.startswith(prefix)]
    assert len(found) == 1, (prefix, found)
    return found[0]


def final_block(text):
    lines = text.decode('utf-8').split('\n')
    start = [i for i, l in enumerate(lines) if l == 'EVIDENCE="$EVIDENCE" python3 - <<\'PY\'']
    assert len(start) == 1, start
    end = lines.index('PY', start[0] + 1)
    return ('\n'.join(lines[start[0]:end + 1]) + '\n').encode('utf-8'), start[0] + 1, end + 1


def shown(line):
    """A record exactly as printed, and its ascii() form (non-ASCII characters escaped) to show every character."""
    return f'{line}\n          ascii(): {ascii(line)}'


OUTPUTS = ['toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt', 'highways_kernel_axiom_audit.txt',
           'highways_theorem_statements.txt', 'plateau_kernel_axiom_audit.txt', 'plateau_theorem_statements.txt',
           'plateau_separation_kernel_axiom_audit.txt', 'plateau_separation_theorem_statements.txt',
           'plateau_first_contact_kernel_axiom_audit.txt', 'plateau_first_contact_theorem_statements.txt',
           'plateau_terminal_sliding_kernel_axiom_audit.txt', 'plateau_terminal_sliding_theorem_statements.txt']
AUDIT, STATEMENTS = OUTPUTS[11], OUTPUTS[12]
OTHER12 = [f for f in OUTPUTS if f != AUDIT]
ELEVEN = [f for f in OUTPUTS if f not in (AUDIT, STATEMENTS)]
NS = 'TurmiteLean.Highways.PlateauTerminalSliding.'
TERMINAL = 'TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean'
STAGE_STATEMENTS = 'scripts/plateau_terminal_sliding/TheoremStatements.lean'
FOREIGN = 'TurmiteLean/ReviewFixture/Foreign.lean'
IMPORT_OLD = 'import TurmiteLean.Highways.PlateauTerminalSliding.Slide\n'
IMPORT_NEW = IMPORT_OLD + 'import TurmiteLean.ReviewFixture.Foreign\n'
END = 'end TurmiteLean.Highways.PlateauTerminalSliding\n'
CLOSED = ['TurmiteLean/Parity/BlankReplayCandidates.lean', 'TurmiteLean/Parity/BlankReplayCorrespondence.lean',
          'TurmiteLean/Parity/BlankReplayCoverage.lean', 'TurmiteLean/Parity/BlankReplayObservation.lean',
          'TurmiteLean/Parity/BlankReplayState.lean', 'TurmiteLean/Parity/ReplayTraversal.lean']
PUB = 'PaperReview.ordinaryName'
ANCHOR = '«review anchor»'
FORBIDDEN_AXIOM = 'review_forbidden_dependency'


def after_text(form, target):
    """PaperReview.ordinaryName, appended AFTER the namespace's `end`, proved by the private theorem `target`."""
    if form == 'full':
        return f'\ntheorem {PUB} : True := TurmiteLean.Highways.PlateauTerminalSliding.{target}\n'
    return f'\nopen TurmiteLean.Highways.PlateauTerminalSliding in\ntheorem {PUB} : True := {target}\n'


def states(form):
    """Fixture text (Lean, inert here). It exists as a .lean file only inside WORKDIR/iso."""
    return {
        # R-both: the private «review anchor» inside the namespace, the public PaperReview.ordinaryName after its end
        # (using it), and an imported declaration defined outside the stage with a name inside the stage namespace.
        'R-both': dict(imports=True,
                       inside=f'private theorem {ANCHOR} : True := True.intro\n\n',
                       after=after_text(form, ANCHOR),
                       foreign='theorem TurmiteLean.Highways.PlateauTerminalSliding.review_foreign : True := True.intro\n'),
        # B-pub: ONLY the public PaperReview.ordinaryName, using an ordinarily named private theorem.
        'B-pub': dict(inside='private theorem review_ordinary_private : True := True.intro\n\n',
                      after=after_text(form, 'review_ordinary_private')),
        # B-priv: ONLY the private «review anchor», used by a public theorem named in the stage's namespace.
        'B-priv': dict(inside=f'private theorem {ANCHOR} : True := True.intro\n'
                              f'theorem review_anchor_user : True := {ANCHOR}\n\n'),
        # R-ordinary: the previous milestone's P+U fixture (an ordinarily named private theorem; its foreign theorem
        # now in this script's foreign module) and its PA fixture (a private definition with generated auxiliaries).
        'RO-P': dict(imports=True,
                     inside='private theorem vrc_fixture_private : True := True.intro\n'
                            'theorem vrc_fixture_public : True := vrc_fixture_private\n\n',
                     foreign='theorem TurmiteLean.Highways.PlateauTerminalSliding.vrc_fixture_foreign : True := True.intro\n'),
        'RO-PA': dict(inside='private def vrc_fixture_private_def (n : Nat) : Fin (n + 1) := ⟨0, by omega⟩\n'
                             'theorem vrc_fixture_public_def (n : Nat) : (vrc_fixture_private_def n).val = 0 := rfl\n\n'),
        # EXTRA (the previous N1b): an axiom inside a stage module; the inventory must refuse it.
        'X-N1b': dict(inside='axiom vrc_fixture_stage_axiom : True\n\n'),
        # R-forbidden: an axiom in the unrelated module, «review anchor» proved from it, PaperReview.ordinaryName
        # using «review anchor».
        'R-forbidden': dict(imports=True,
                            inside=f'private theorem {ANCHOR} : True := {FORBIDDEN_AXIOM}\n\n',
                            after=after_text(form, ANCHOR),
                            foreign=f'axiom {FORBIDDEN_AXIOM} : True\n'),
    }


def restore():
    for rel in (TERMINAL, STAGE_STATEMENTS):
        shutil.copy2(os.path.join(PRISTINE, rel), os.path.join(ISO, rel))
        assert sha256(os.path.join(ISO, rel)) == sha256(os.path.join(PRISTINE, rel))
    u = os.path.join(ISO, FOREIGN)
    if os.path.lexists(u):
        os.remove(u)
        os.rmdir(os.path.dirname(u))


def apply_state(name, spec):
    restore()
    text = open(os.path.join(PRISTINE, TERMINAL), encoding='utf-8').read()
    if spec.get('imports'):
        assert text.startswith(IMPORT_OLD) and text.count(IMPORT_OLD) == 1
        text = text.replace(IMPORT_OLD, IMPORT_NEW, 1)
    assert text.endswith(END) and text.count(END) == 1
    text = text[:-len(END)] + spec.get('inside', '') + END + spec.get('after', '')
    with open(os.path.join(ISO, TERMINAL), 'w', encoding='utf-8') as f:
        f.write(text)
    if spec.get('foreign'):
        os.makedirs(os.path.dirname(os.path.join(ISO, FOREIGN)))
        with open(os.path.join(ISO, FOREIGN), 'x', encoding='utf-8') as f:
            f.write(spec['foreign'])
    diff_path = os.path.join(D['states'], name + '.diff')
    if os.path.lexists(diff_path):
        diff_path = os.path.join(D['states'], f'{name}.{SEQ[0]:02d}.diff')
    with open(diff_path, 'x') as f:
        for rel in [TERMINAL] + ([FOREIGN] if spec.get('foreign') else []):
            r = subprocess.run(['diff', '-u', '-N', os.path.join(PRISTINE, rel) if rel == TERMINAL else '/dev/null',
                                os.path.join(ISO, rel)], cwd=ISO, capture_output=True, text=True)
            assert r.returncode == 1, (rel, r.returncode, r.stderr)
            f.write(r.stdout)
    body = open(diff_path, encoding='utf-8').read().splitlines()
    added = [l[1:] for l in body if l.startswith('+') and not l.startswith('+++')]
    removed = [l[1:] for l in body if l.startswith('-') and not l.startswith('---')]
    say(f'  state {name}: diff against the pristine copy in {diff_path}: {len(added)} lines added, {len(removed)} removed')
    for l in removed:
        say(f'      - {l}')
    for l in added:
        say(f'      + {l}')


def statement_blocks(path):
    """Blocks of a #check output file: a block starts at a line that does not begin with white space."""
    blocks = []
    for line in open(path, encoding='utf-8').read().splitlines():
        if line and not line[0].isspace():
            assert ' :' in line, (path, line)
            blocks.append([line.split(' :', 1)[0].lstrip('@'), [line]])
        else:
            assert blocks, (path, line)
            blocks[-1][1].append(line)
    return [(n, '\n'.join(ls)) for n, ls in blocks]


def statement_blocks_previous(path):
    """The previous milestone's parser (blocks start at ^@?TurmiteLean.<name> :), for a cross-check on the reference."""
    blocks = []
    for line in open(path, encoding='utf-8').read().splitlines():
        m = re.match(r'^@?(TurmiteLean\.[\w.\']+)\s*:', line)
        if m:
            blocks.append([m.group(1), [line]])
        else:
            assert blocks, (path, line)
            blocks[-1][1].append(line)
    return [(n, '\n'.join(ls)) for n, ls in blocks]


def make_dir(name, source_dir, note, audit_lines=None, audit_file=None):
    d = os.path.join(D['derived'], name)
    os.makedirs(d)
    for f in OTHER12:
        shutil.copy2(os.path.join(source_dir, f), os.path.join(d, f))
    if audit_file is not None:
        shutil.copy2(audit_file, os.path.join(d, AUDIT))
    else:
        with open(os.path.join(d, AUDIT), 'x', encoding='utf-8') as f:
            f.write(''.join(l + '\n' for l in audit_lines))
    with open(os.path.join(d, 'DERIVED_NOTE.txt'), 'x', encoding='utf-8') as f:
        f.write(note)
    return d


def run_block(block_path, label, evidence_dir):
    code, out, err, _ = proc(['sh', block_path], label, evidence=evidence_dir)
    return code, out, err, last_line(err)


def rejected_with(code, last, line):
    return code != 0 and last.startswith('AssertionError') and (repr(line) in last or (line != '' and line in last))


def stage_count_line(out):
    return [l for l in out.splitlines() if l.endswith('plateau terminal-sliding declarations.')]


# ------------------------------------------------------------------------------------------------ the isolated copy
say(f'audit_controls_nfa.py -- {stamp()}' + ('  [--observe-only]' if args.observe_only else '') + f'  [--form {args.form}]')
say(f'workdir {W}')
say(f'repository (read only) {REPO}')
say(f'reference outputs (read only) {OLD}')
say(f'baseline script   {os.path.realpath(args.baseline)} sha256 {hashlib.sha256(BASELINE).hexdigest()}')
if args.under_test:
    say(f'script under test {os.path.realpath(args.under_test)} sha256 {hashlib.sha256(SCRIPT).hexdigest()}')
say(f'this script as run: {os.path.join(W, "script_used.py")} sha256 {sha256(os.path.join(W, "script_used.py"))}')
say(f'PATH of every child process: {BASE_ENV["PATH"]}')
say(f'  python3 -> {shutil.which("python3", path=BASE_ENV["PATH"])}; lean -> {shutil.which("lean", path=BASE_ENV["PATH"])}; '
    f'lake -> {shutil.which("lake", path=BASE_ENV["PATH"])}')
status_before = git_status()
say(f'repository status before: {len(status_before.splitlines())} lines')
L_BUILD = script_line(SCRIPT, 'lake build TurmiteLean.Highways.PlateauTerminalSliding.Terminal')
L_GEN = script_line(SCRIPT, 'python3 scripts/plateau_terminal_sliding/generate_plateau_terminal_sliding_statement_checks.py')
L_AUDIT = script_line(SCRIPT, 'lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > ')
L_STMT = script_line(SCRIPT, 'lake env lean scripts/plateau_terminal_sliding/TheoremStatements.lean > ')
for l, prefix in ((L_BUILD, 'lake build TurmiteLean.Highways.PlateauTerminalSliding.Terminal'),
                  (L_GEN, 'python3 scripts/plateau_terminal_sliding/generate_plateau_terminal_sliding_statement_checks.py'),
                  (L_AUDIT, 'lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > '),
                  (L_STMT, 'lake env lean scripts/plateau_terminal_sliding/TheoremStatements.lean > ')):
    assert l == script_line(BASELINE, prefix), prefix
say(f'stage command lines taken from the script (identical in the baseline): {L_BUILD!r}; {L_GEN!r}; {L_AUDIT!r}; {L_STMT!r}')
base_audit = open(os.path.join(OLD, AUDIT), encoding='utf-8').read().splitlines()
base_set = set(base_audit)
base_blocks = statement_blocks(os.path.join(OLD, STATEMENTS))
expect('ref', f'reference audit {os.path.join(OLD, AUDIT)}: 96 records, all distinct', len(base_audit) == 96 and len(base_set) == 96,
       f'{len(base_audit)} lines')
expect('ref', f'reference statements {os.path.join(OLD, STATEMENTS)}: 36 blocks; the same 36 by the previous parser',
       len(base_blocks) == 36 and base_blocks == statement_blocks_previous(os.path.join(OLD, STATEMENTS)), f'{len(base_blocks)} blocks')

say('')
say(f'=== the isolated copy  [{stamp()}]')
tracked = [p for p in git('ls-files', '-z', '--', os.path.join(REPO, 'TurmiteLean'), os.path.join(REPO, 'scripts')).split('\0') if p]
EXTRA = ['TurmiteLean.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
         'docs/milestone_C2_baseline_theorem_statements.txt', 'docs/theorem_statements.txt',
         'docs/milestone_C2_baseline_kernel_audit.txt', 'docs/kernel_axiom_audit.txt']
assert sorted(p for p in git('ls-files', '-z', '--', *[os.path.join(REPO, e) for e in EXTRA]).split('\0') if p) == sorted(EXTRA)
files = sorted(set(tracked) | set(EXTRA))
n_tl = sum(1 for p in files if p.startswith('TurmiteLean/'))
n_sc = sum(1 for p in files if p.startswith('scripts/'))
assert not [p for p in files if 'report' in p.lower()]
assert all(c in files for c in CLOSED), 'a closed module is not tracked'
for rel in files:
    src, dst = os.path.join(REPO, rel), os.path.join(ISO, rel)
    assert os.path.isfile(src) and not os.path.islink(src), rel
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    shutil.copy2(src, dst)
hashes = {rel: sha256(os.path.join(ISO, rel)) for rel in files}
same_as_repo = all(hashes[rel] == sha256(os.path.join(REPO, rel)) for rel in files)
with open(os.path.join(W, 'iso_sources.sha256'), 'x') as f:
    f.writelines(f'{hashes[rel]}  {rel}\n' for rel in files)
expect('copy', f'{len(files)} files copied ({n_tl} tracked under TurmiteLean/ -- the six closed modules among them, copied '
       f'unseen --, {n_sc} tracked under scripts/, {len(EXTRA)} named files); every copy byte-identical to the repository '
       'working tree (sha256 lists)', same_as_repo)
if args.tracked_hashes:
    listed = {}
    for line in open(args.tracked_hashes):
        m = re.match(r'^([0-9a-f]{64})  (.+)$', line.rstrip('\n'))
        if m:
            listed[m.group(2)] = m.group(1)
    expect('copy', f'every copied file equals its entry in {args.tracked_hashes} ({len(listed)} entries)',
           all(listed.get(rel) == hashes[rel] for rel in files))
manifest = json.load(open(os.path.join(ISO, 'lake-manifest.json'), encoding='utf-8'))
npk = len(manifest.get('packages', []))
if not expect('copy', f'the copy\'s lake-manifest.json lists {npk} packages (0 needed: only .lake/build is cloned, so Lake '
              'must not need to fetch anything)', npk == 0):
    say('STOP: Lake might try to fetch a package; nothing further is run')
    LOGF.close()
    sys.exit(1)
for rel in (TERMINAL, STAGE_STATEMENTS):
    os.makedirs(os.path.dirname(os.path.join(PRISTINE, rel)), exist_ok=True)
    shutil.copy2(os.path.join(ISO, rel), os.path.join(PRISTINE, rel))
with open(os.path.join(ISO, 'scripts', 'verify_parity.sh'), 'wb') as f:
    f.write(SCRIPT)
say(f'  the copy\'s scripts/verify_parity.sh replaced by {"the script under test" if args.under_test else "the baseline"} '
    f'(sha256 {sha256(os.path.join(ISO, "scripts", "verify_parity.sh"))})')
os.makedirs(os.path.join(ISO, '.lake'))
code, out, err, dt = proc(['cp', '-cR', os.path.join(REPO, '.lake', 'build'), os.path.join(ISO, '.lake', 'build')],
                          'clone_build')
nfiles = sum(len(fn) for _, _, fn in os.walk(os.path.join(ISO, '.lake', 'build')))
expect('copy', f'copy-on-write clone of REPO/.lake/build: exit {code}, {dt:.1f} s, {nfiles} files', code == 0)
links, gits, reported, archives = [], [], [], []
for dp, dn, fn in os.walk(ISO, followlinks=False):
    for n in dn + fn:
        p = os.path.join(dp, n)
        if os.path.islink(p):
            links.append(p)
        if n == '.git':
            gits.append(p)
        if 'report' in n.lower():
            reported.append(p)
        if n.lower().endswith('_evidence') or n == 'toolchain.txt':
            archives.append(p)
expect('copy', f'the copy holds no symlink ({len(links)}), no .git ({len(gits)}), no name containing "report" '
       f'({len(reported)}), no evidence archive or toolchain.txt ({len(archives)})',
       not links and not gits and not reported and not archives)
code, out, err, dt = proc(['lake', 'env', 'lean', '--version'], 'version_check', nice=True)
version = (out + err).strip()
expect('copy', f'version check `lake env lean --version` in the copy prints 4.34.1: {version!r}',
       code == 0 and '4.34.1' in version and 'download' not in (out + err).lower())
code, out, err, dt = proc(['sh', '-c', L_BUILD], 'pristine_stage_build', nice=True)
expect('copy', f'pristine copy, the verifier\'s own stage build line: exit {code}, {dt:.1f} s; "Built" lines '
       f'{len(re.findall(r"] Built ", out + err))}; last line {last_line(out + err)!r}', code == 0)


def new_records(audit):
    return [l for l in audit if l not in base_set]


if args.observe_only:
    say('')
    say(f'=== step 5 OBSERVATION: the R-both fixture, the verifier\'s own stage lines  [{stamp()}]')
    form_used = None
    for form in ('full', 'open'):
        if form == 'open':
            say('  the first form did not elaborate: trying the ONE other form (an `open ... in` line)')
        apply_state(f'observe_R-both_{form}', states(form)['R-both'])
        code, out, err, dt = proc(['sh', '-c', L_BUILD], f'observe_{form}_stage_build', nice=True)
        if code == 0:
            form_used = form
            expect('obs', f'stage build of the R-both state (form {form}) exits 0', True, f'{dt:.1f} s; last line {last_line(out + err)!r}')
            break
        observe('obs', f'stage build of the R-both state (form {form})', f'exit {code}; last lines: {(out + err).strip().splitlines()[-6:]!r}')
    if form_used is None:
        expect('obs', 'a form of PaperReview.ordinaryName that elaborates was found', False, 'neither form elaborated')
    else:
        sd = os.path.join(D['stage'], 'observe_R-both')
        os.makedirs(sd)
        code, out, err, dt = proc(['sh', '-c', L_AUDIT], 'observe_inventory', evidence=sd, nice=True)
        audit = open(os.path.join(sd, AUDIT), encoding='utf-8').read().splitlines()
        expect('obs', 'the verifier\'s inventory line exits 0', code == 0, f'{dt:.1f} s; {len(audit)} records; stderr {err.strip()!r}')
        new = new_records(audit)
        say(f'  every record that the 96 reference records do not contain, EXACTLY as Lean printed it ({len(new)}):')
        for l in new:
            say('      ' + shown(l))
        expect('obs', 'the 96 reference records are all present, same text and order', [l for l in audit if l in base_set] == base_audit)
        expect('obs', 'no record names review_foreign', not any('review_foreign' in l for l in audit))
        code, out, err, dt = proc(['sh', '-c', L_GEN], 'observe_generator', nice=True)
        expect('obs', 'the statement generator line exits 0', code == 0, f'{out.strip()!r}')
        gen = open(os.path.join(ISO, STAGE_STATEMENTS), encoding='utf-8').read().splitlines()
        pristine_gen = set(open(os.path.join(PRISTINE, STAGE_STATEMENTS), encoding='utf-8').read().splitlines())
        say('  lines the generator added to TheoremStatements.lean: ' + repr([l for l in gen if l not in pristine_gen]))
        code, out, err, dt = proc(['sh', '-c', L_STMT], 'observe_statements', evidence=sd, nice=True)
        expect('obs', 'the statement line (#check of every generated name) exits 0 with an empty standard error',
               code == 0 and err.strip() == '', f'{dt:.1f} s; stderr {err.strip()!r}')
        blocks = statement_blocks(os.path.join(sd, STATEMENTS))
        extra = [b for b in blocks if b not in base_blocks]
        say(f'  every statement block that the 36 reference blocks do not contain, EXACTLY as Lean printed it ({len(extra)}):')
        for n, text in extra:
            say('      ' + shown(text))
        expect('obs', 'the 36 reference blocks are all present, same text and order', [b for b in blocks if b in base_blocks] == base_blocks)
        say(f'  FORM FOUND: {form_used}')
    restore()
else:
    REF_PUB = None
    ub_bytes, ua, ubn = final_block(SCRIPT)
    bb_bytes, ba, bbn = final_block(BASELINE)
    UB, BB = os.path.join(D['blocks'], 'under_test_final_block.sh'), os.path.join(D['blocks'], 'baseline_final_block.sh')
    with open(UB, 'xb') as f:
        f.write(ub_bytes)
    with open(BB, 'xb') as f:
        f.write(bb_bytes)
    say(f'  final check blocks extracted byte for byte: script under test lines {ua}-{ubn} -> {UB} (sha256 {sha256(UB)}); '
        f'baseline lines {ba}-{bbn} -> {BB} (sha256 {sha256(BB)})')
    ST = states(args.form)

    # ------------------------------------------------------------------------------------- R-both (FULL run)
    say('')
    say(f'=== R-both: «review anchor» + PaperReview.ordinaryName + review_foreign; FULL run of the entry point  [{stamp()}]')
    apply_state('R-both', ST['R-both'])
    code, out, err, dt = proc(['sh', os.path.join(ISO, 'scripts', 'verify_parity.sh')], 'R-both_full_run',
                              evidence='docs/review_fixture_both_evidence', nice=True)
    RB = os.path.join(ISO, 'docs', 'review_fixture_both_evidence')
    expect('R-both', 'full run of the entry point exits 0 and its last line is "verify_parity: PASS"',
           code == 0 and last_line(out) == 'verify_parity: PASS', f'{dt:.1f} s; last line {last_line(out)!r}')
    stage_lines = [l for l in out.splitlines() if l.endswith('plateau terminal-sliding Lean files.') or l.endswith('plateau terminal-sliding declarations.')]
    for l in stage_lines:
        say(f'    stage line printed: {l!r}')
    complete = all(os.path.exists(os.path.join(RB, f)) for f in OUTPUTS)
    expect('R-both', 'all thirteen outputs were written', complete)
    if not complete:
        say('  R-both outputs incomplete: the controls that use them cannot run; stopping here')
        LOGF.close()
        sys.exit(1)
    audit = open(os.path.join(RB, AUDIT), encoding='utf-8').read().splitlines()
    expect('R-both', f'the stage printed its two lines; the count line names the audit file\'s {len(audit)} records',
           len(stage_lines) == 2 and stage_lines[1] == f'Kernel dependency audit passed for {len(audit)} plateau terminal-sliding declarations.')
    fixture = new_records(audit)
    say(f'    the records that the 96 reference records do not contain, exactly as Lean printed them ({len(fixture)}):')
    for l in fixture:
        say('      ' + shown(l))
    expect('R-both', 'audit minus those records = the 96 reference records, same text and order',
           [l for l in audit if l in base_set] == base_audit)
    pubs = [l for l in audit if l.startswith(f"'{PUB}' ")]
    privs = [l for l in audit if ANCHOR in l]
    expect('R-both', f'exactly ONE record names {PUB}', len(pubs) == 1, pubs[0] if pubs else 'none')
    expect('R-both', f'exactly ONE record holds {ANCHOR}', len(privs) == 1, privs[0] if privs else 'none')
    expect('R-both', 'the records beyond the 96 are exactly those two', sorted(fixture) == sorted(pubs + privs), f'{len(fixture)} records')
    expect('R-both', 'NO record for review_foreign (defined outside the stage, name inside the stage namespace)',
           not any('review_foreign' in l for l in audit))
    blocks = statement_blocks(os.path.join(RB, STATEMENTS))
    extra = [b for b in blocks if b not in base_blocks]
    for n, text in extra:
        say('    statement block beyond the 36: ' + shown(text))
    expect('R-both', 'statements = the 36 reference blocks (same text, same order) plus exactly one block, the public fixture\'s',
           [b for b in blocks if b in base_blocks] == base_blocks and len(extra) == 1 and extra[0][0] == PUB, f'{len(blocks)} blocks')
    diffs = [f for f in ELEVEN if open(os.path.join(RB, f), 'rb').read() != open(os.path.join(OLD, f), 'rb').read()]
    expect('R-both', 'the other eleven outputs are byte-identical to the reference\'s eleven', not diffs, f'differing: {diffs}')
    if len(pubs) != 1 or len(privs) != 1:
        say('  the R-both audit lacks a fixture record: the derived controls cannot run; stopping here')
        LOGF.close()
        sys.exit(1)
    pub, priv = pubs[0], privs[0]
    ts = next(l for l in audit if l.startswith(f"'{NS}terminal_sliding' "))
    src_note = f'source: {os.path.join(RB, AUDIT)} (sha256 {sha256(os.path.join(RB, AUDIT))}), the genuine R-both inventory\n'

    # ------------------------------------------------------------------------------------- R-labelled (derived)
    say('')
    say(f'=== R-labelled: LABELLED derived copies of the genuine R-both audit through the extracted blocks  [{stamp()}]')
    cut = priv[:priv.index("' ") + 1]
    no_guillemets = priv.replace(ANCHOR, 'review anchor')
    spaced_pub = pub.replace(PUB, 'PaperReview.ordinary Name')
    rep = lambda old, new: [new if l == old else l for l in audit]
    dup = lambda rec: [x for l in audit for x in ([l, l] if l == rec else [l])]
    pay = lambda payload: f"'{NS}terminal_sliding' depends on axioms: [{payload}]"
    variants = [
        ('L1', 'trailing text after a status', rep(priv, priv + ' trailing'), ('line', priv + ' trailing')),
        ('L1b', 'trailing text after a payload', rep(ts, ts + ' trailing'), ('line', ts + ' trailing')),
        ('L2', 'a record cut after its name', rep(priv, cut), ('line', cut)),
        ('L3', 'white space in a name outside «…» (the guillemets removed)', rep(priv, no_guillemets), ('line', no_guillemets)),
        ('L3b', 'white space in a name outside «…» (a space inserted)', rep(pub, spaced_pub), ('line', spaced_pub)),
        ('L4', 'a payload with a repeated entry', rep(ts, pay('propext, propext')), ('line', pay('propext, propext'))),
        ('L5a', 'a malformed entry [propext,Quot.sound]', rep(ts, pay('propext,Quot.sound')), ('line', pay('propext,Quot.sound'))),
        ('L5b', 'a malformed entry [propext, ]', rep(ts, pay('propext, ')), ('line', pay('propext, '))),
        ('L5c', 'a malformed entry [sorryAx, [propext]', rep(ts, pay('sorryAx, [propext')), ('line', pay('sorryAx, [propext'))),
        ('L6', 'an empty line (appended)', audit + [''], ('line', '')),
        ('L7', 'one record duplicated (the private escaped name)', dup(priv), ('line', priv)),
        ('L7b', 'one record duplicated (the public name outside the namespace)', dup(pub), ('line', pub)),
        ('L8', 'one required target\'s record removed (terminal_sliding)', [l for l in audit if l != ts], ('target', f'{NS}terminal_sliding')),
        ('L9', 'EXTRA: an empty audit file', [], ('empty', 'Empty plateau terminal-sliding kernel dependency audit')),
    ]
    for cid, what, lines, (kind, offending) in variants:
        d = make_dir(f'{cid}_DERIVED_' + re.sub(r'[^A-Za-z0-9]+', '_', what).strip('_'), RB,
                     src_note + f'LABELLED DERIVED COPY ({cid}): {what}\n', audit_lines=lines)
        code, out, err, last = run_block(UB, f'{cid}_under_test_block', d)
        say(f'    {cid} ({what}): repaired block exit {code}; last line of standard error: {last!r}')
        if kind == 'line':
            ok = rejected_with(code, last, offending)
        elif kind == 'target':
            ok = code != 0 and last.startswith('AssertionError: V5') and offending in last
        else:
            ok = code != 0 and last == 'AssertionError: ' + offending
        expect(cid, f'the repaired block rejects it ({what}), quoting {offending!r}' if kind != 'target'
               else f'the repaired block rejects it, naming the target {offending}', ok)
        code, out, err, last = run_block(BB, f'{cid}_baseline_block', d)
        observe(cid, 'the BASELINE block on the same labelled copy', f'exit {code}; ' + (
            f'ACCEPTS ({stage_count_line(out)!r})' if code == 0 else f'rejects: {last!r}'))
    say('    the BASELINE block on the payload / duplicate / missing variants with the two fixture records removed '
        '(so that no fixture record masks the variant):')
    unmasked = lambda ls: [l for l in ls if l not in (pub, priv)]
    for cid, what, lines in [('L1b', 'trailing text after a payload', rep(ts, ts + ' trailing')),
                             ('L4', 'repeated entry', rep(ts, pay('propext, propext'))),
                             ('L5a', '[propext,Quot.sound]', rep(ts, pay('propext,Quot.sound'))),
                             ('L5b', '[propext, ]', rep(ts, pay('propext, '))),
                             ('L5c', '[sorryAx, [propext]', rep(ts, pay('sorryAx, [propext'))),
                             ('L7c', 'terminal_sliding record duplicated', dup(ts)),
                             ('L8', 'terminal_sliding record removed', [l for l in audit if l != ts])]:
        d = make_dir(f'{cid}u_DERIVED_unmasked_' + re.sub(r'[^A-Za-z0-9]+', '_', what).strip('_'), RB,
                     src_note + f'LABELLED DERIVED COPY ({cid}, unmasked): {what}; both fixture records removed\n',
                     audit_lines=unmasked(lines))
        code, out, err, last = run_block(BB, f'{cid}u_baseline_block', d)
        observe(cid + 'u', f'the BASELINE block, {what}, fixture records removed', f'exit {code}; ' + (
            f'ACCEPTS ({stage_count_line(out)!r})' if code == 0 else f'rejects: {last!r}'))
        code, out, err, last = run_block(UB, f'{cid}u_under_test_block', d)
        observe(cid + 'u', f'the repaired block, {what}, fixture records removed', f'exit {code}; ' + (
            f'ACCEPTS ({stage_count_line(out)!r})' if code == 0 else f'rejects: {last!r}'))

    # ------------------------------------------------------------------------------------- B-pub, B-priv (stage level)
    for state, reason, who in (('B-pub', 'V2: not a constant of the stage as Lean prints it: ', PUB),
                               ('B-priv', 'V1: not one complete audit record: ', ANCHOR)):
        say('')
        say(f'=== {state}: real stage inventory through the BASELINE block (6a1e91bf) and the repaired block  [{stamp()}]')
        apply_state(state, ST[state])
        code, out, err, dt = proc(['sh', '-c', L_BUILD], f'{state}_stage_build', nice=True)
        expect(state, 'stage build exits 0', code == 0, f'{dt:.1f} s')
        sd = os.path.join(D['stage'], state)
        os.makedirs(sd)
        code, out, err, dt = proc(['sh', '-c', L_AUDIT], f'{state}_inventory', evidence=sd, nice=True)
        inv = open(os.path.join(sd, AUDIT), encoding='utf-8').read().splitlines()
        expect(state, 'the verifier\'s inventory line exits 0', code == 0, f'{dt:.1f} s; {len(inv)} records')
        new = new_records(inv)
        say(f'    the records beyond the 96 reference records, exactly as Lean printed them ({len(new)}):')
        for l in new:
            say('      ' + shown(l))
        expect(state, 'the 96 reference records are all present, same text and order', [l for l in inv if l in base_set] == base_audit)
        legit = [l for l in new if who in l]
        expect(state, f'exactly one record beyond the 96 holds {who}', len(legit) == 1, legit[0] if legit else 'none')
        d = make_dir(f'{state}_NOT_EDITED_real_inventory', RB,
                     f'NOT edited: the R-both run\'s twelve other outputs plus the audit printed by the real inventory of '
                     f'the {state} state ({os.path.join(sd, AUDIT)}, sha256 {sha256(os.path.join(sd, AUDIT))})\n',
                     audit_file=os.path.join(sd, AUDIT))
        code, out, err, last = run_block(BB, f'{state}_baseline_block', d)
        say(f'    BASELINE block: exit {code}; last line of standard error: {last!r}')
        if legit:
            expect(state, f'6a1e91bf rejects the legitimate record for the reviewed reason ({reason.split(":")[0]})',
                   code != 0 and last == 'AssertionError: ' + reason + repr(legit[0]), f'expected {("AssertionError: " + reason + repr(legit[0]))!r}')
        code, out, err, last = run_block(UB, f'{state}_under_test_block', d)
        cl = stage_count_line(out)
        say(f'    repaired block: exit {code}; ' + (f'it printed {cl[0]!r}' if cl else f'last line of standard error {last!r}'))
        expect(state, f'the repaired block accepts the same real inventory (exit 0; its count line names {len(inv)})',
               code == 0 and cl == [f'Kernel dependency audit passed for {len(inv)} plateau terminal-sliding declarations.'])

    # ------------------------------------------------------------------------------------- R-ordinary (stage level)
    for state, marker in (('RO-P', 'vrc_fixture_private'), ('RO-PA', 'vrc_fixture_private_def')):
        say('')
        say(f'=== R-ordinary {state}: the previous milestone\'s fixture, real stage inventory, repaired block  [{stamp()}]')
        apply_state(state, ST[state])
        code, out, err, dt = proc(['sh', '-c', L_BUILD], f'{state}_stage_build', nice=True)
        expect(state, 'stage build exits 0', code == 0, f'{dt:.1f} s')
        sd = os.path.join(D['stage'], state)
        os.makedirs(sd)
        code, out, err, dt = proc(['sh', '-c', L_AUDIT], f'{state}_inventory', evidence=sd, nice=True)
        inv = open(os.path.join(sd, AUDIT), encoding='utf-8').read().splitlines()
        expect(state, 'the verifier\'s inventory line exits 0', code == 0, f'{dt:.1f} s; {len(inv)} records')
        new = new_records(inv)
        say(f'    the records beyond the 96 reference records, exactly as Lean printed them ({len(new)}):')
        for l in new:
            say('      ' + shown(l))
        expect(state, 'the 96 reference records are all present, same text and order', [l for l in inv if l in base_set] == base_audit)
        privs_here = [l for l in new if l.startswith("'_private.") and marker in l]
        expect(state, f'at least one private record of {marker} beyond the 96', bool(privs_here), f'{len(privs_here)}')
        if state == 'RO-PA':
            aux = [l for l in new if re.match(r"^'_private\.\S*vrc_fixture_private_def\.\S+' ", l)]
            expect(state, 'at least one generated auxiliary record under the private name', bool(aux), f'{len(aux)}')
        d = make_dir(f'{state}_NOT_EDITED_real_inventory', RB,
                     f'NOT edited: the R-both run\'s twelve other outputs plus the audit printed by the real inventory of '
                     f'the {state} state ({os.path.join(sd, AUDIT)}, sha256 {sha256(os.path.join(sd, AUDIT))})\n',
                     audit_file=os.path.join(sd, AUDIT))
        code, out, err, last = run_block(UB, f'{state}_under_test_block', d)
        cl = stage_count_line(out)
        say(f'    repaired block: exit {code}; ' + (f'it printed {cl[0]!r}' if cl else f'last line of standard error {last!r}'))
        expect(state, f'the repaired block accepts every record (exit 0; its count line names {len(inv)})',
               code == 0 and cl == [f'Kernel dependency audit passed for {len(inv)} plateau terminal-sliding declarations.'])
        code, out, err, last = run_block(BB, f'{state}_baseline_block', d)
        observe(state, 'the BASELINE block on the same real inventory', f'exit {code}; ' + (
            f'ACCEPTS ({stage_count_line(out)!r})' if code == 0 else f'rejects: {last!r}'))

    # ------------------------------------------------------------------------------------- EXTRA X-N1b (stage level)
    say('')
    say(f'=== EXTRA X-N1b: an axiom inside a stage module; the verifier\'s stage build and inventory lines  [{stamp()}]')
    apply_state('X-N1b', ST['X-N1b'])
    code, out, err, dt = proc(['sh', '-c', L_BUILD], 'X-N1b_stage_build', nice=True)
    expect('X-N1b', 'stage build exits 0', code == 0, f'{dt:.1f} s')
    sd = os.path.join(D['stage'], 'X-N1b')
    os.makedirs(sd)
    code, out, err, dt = proc(['sh', '-c', L_AUDIT], 'X-N1b_inventory', evidence=sd, nice=True)
    text = open(os.path.join(sd, AUDIT), encoding='utf-8').read()
    hit = [l for l in (text + '\n' + out + '\n' + err).splitlines() if 'Unproved project declaration' in l]
    for l in hit:
        say(f'    printed: {l}')
    expect('X-N1b', 'Lean ends non-zero with "Unproved project declaration"', code != 0 and bool(hit), f'exit {code}')

    # ------------------------------------------------------------------------------------- R-forbidden (FULL run)
    say('')
    say(f'=== R-forbidden: axiom in the unrelated module, «review anchor» proved from it, PaperReview.ordinaryName using '
        f'it; FULL run of the entry point  [{stamp()}]')
    apply_state('R-forbidden', ST['R-forbidden'])
    code, out, err, dt = proc(['sh', os.path.join(ISO, 'scripts', 'verify_parity.sh')], 'R-forbidden_full_run',
                              evidence='docs/review_fixture_forbidden_evidence', nice=True)
    RF = os.path.join(ISO, 'docs', 'review_fixture_forbidden_evidence')
    last = last_line(err)
    say(f'    R-forbidden run: exit {code}, {dt:.1f} s; last line of standard error: {last!r}')
    fa = open(os.path.join(RF, AUDIT), encoding='utf-8').read().splitlines() if os.path.exists(os.path.join(RF, AUDIT)) else []
    forb = [l for l in fa if FORBIDDEN_AXIOM in l.split('depends on axioms: [', 1)[-1] and 'depends on axioms: [' in l]
    for l in forb:
        say('    record with the forbidden name in its payload, exactly as Lean printed it: ' + shown(l))
    expect('R-forbidden', 'the run ends non-zero and never prints "verify_parity: PASS"', code != 0 and 'verify_parity: PASS' not in out)
    expect('R-forbidden', 'all thirteen outputs were written (the run reached the final check block)',
           all(os.path.exists(os.path.join(RF, f)) for f in OUTPUTS))
    expect('R-forbidden', f'the inventory emitted the records of {PUB} and of {ANCHOR} with {FORBIDDEN_AXIOM} in their payloads',
           len(forb) == 2 and any(l.startswith(f"'{PUB}' ") for l in forb) and any(ANCHOR in l for l in forb), f'{len(forb)} records')
    expect('R-forbidden', 'the failure is the terminal-sliding validation (V3), quoting such a record',
           any(rejected_with(code, last, l) for l in forb) and 'V3' in last)
    fpriv = [l for l in forb if ANCHOR in l]
    if fpriv:
        d = make_dir('R-forbidden-b_DERIVED_public_record_removed', RF,
                     f'source: {os.path.join(RF, AUDIT)} (sha256 {sha256(os.path.join(RF, AUDIT))}), the genuine R-forbidden '
                     f'inventory\nLABELLED DERIVED COPY (R-forbidden-b): the {PUB} record removed, so that the validation '
                     f'reaches the {ANCHOR} record\n', audit_lines=[l for l in fa if not l.startswith(f"'{PUB}' ")])
        code, out, err, last = run_block(UB, 'R-forbidden-b_under_test_block', d)
        say(f'    R-forbidden-b: repaired block exit {code}; last line of standard error: {last!r}')
        expect('R-forbidden-b', f'EXTRA: the repaired block rejects the {ANCHOR} record for its forbidden payload (V3)',
               rejected_with(code, last, fpriv[0]) and 'V3' in last)

    # ------------------------------------------------------------------------------------- restore
    say('')
    say(f'=== restore the pristine sources  [{stamp()}]')
    restore()
    now = {rel: sha256(os.path.join(ISO, rel)) for rel in files}
    changed = [rel for rel in files if now[rel] != hashes[rel]]
    expect('end', 'after restoring, every copied source equals its pristine hash except scripts/verify_parity.sh '
           '(replaced by design)', changed == ['scripts/verify_parity.sh'], f'differing: {changed}')

status_after = git_status()
say('')
expect('end', 'repository status (rule 4) identical before and after', status_after == status_before,
       f'{len(status_after.splitlines())} lines')
named = [os.path.join(dp, n) for dp, dn, fn in os.walk(W) for n in dn + fn if 'report' in n.lower()]
expect('end', 'no name containing "report" beneath the workdir', not named, f'{len(named)}')
say('')
say('=== table of expectations')
for r in ROWS:
    say(r)
if INFO:
    say('=== recorded observations (no expectation of the brief, or "say what the BASELINE does")')
    for r in INFO:
        say(r)
say(f'=== totals: expectations met {COUNTS["met"]}, not met {COUNTS["not met"]}; observations {len(INFO)}; '
    f'processes {SEQ[0]}; {time.time() - T0:.0f} s')
say('RESULT: ' + ('ALL EXPECTATIONS MET' if COUNTS['not met'] == 0 else 'EXPECTATIONS NOT MET'))
LOGF.close()
sys.exit(0 if COUNTS['not met'] == 0 else 1)
