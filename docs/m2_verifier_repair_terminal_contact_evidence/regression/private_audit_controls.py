"""private_audit_controls.py -- regression controls for the terminal-sliding kernel-audit validation of
scripts/verify_parity.sh (M2 verifier-repair milestone, Phase 1 steps 5-6; Phase 2 copy with the control PA).
Phase 2 adds PA (stage level, after N2, using the P+U run's outputs): a private definition whose `by omega` proof Lean is
expected to abstract into an auxiliary constant under the private name, and a public theorem using it; every record that
the baseline's 96 do not contain is printed exactly as Lean printed it, and the repaired final block must accept the
audit. If no such record appears, ONE other fixture is tried (a private definition by pattern matching).

Usage:
  python3 -I private_audit_controls.py WORKDIR --repo REPO --under-test SCRIPT_SH --baseline BASELINE_SH
                                       [--tracked-hashes SHASUM_LIST] [--observe-only] [--skip-version-check]

WORKDIR must not exist yet or be an empty directory; this script writes ONLY beneath it:
  WORKDIR/iso/       the isolated copy, built from REPO's working tree by an explicit file list: the tracked files under
                     TurmiteLean/ (the six closed modules are copied unseen: bytes and hashes only), TurmiteLean.lean, the
                     tracked files under scripts/, lakefile.toml, lake-manifest.json, lean-toolchain, and the four docs/*.txt
                     files read by scripts/verify_preserved_milestones.py. Its scripts/verify_parity.sh is then replaced by
                     SCRIPT_SH, and .lake/build is a copy-on-write clone (cp -cR) of REPO/.lake/build. No .git, no evidence
                     archive, no link into REPO. Its fixture files are SWITCHED between states (restored from
                     WORKDIR/pristine/ before each state): the copy is a fixture, not a result.
  WORKDIR/pristine/  the copy's original bytes of the file the fixtures change (Terminal.lean)
  WORKDIR/states/    for each fixture state, `diff -u -N` of every changed file against the pristine copy
  WORKDIR/stage/     EVIDENCE directories of the stage-level runs (observation, N1b, N2)
  WORKDIR/derived/   evidence directories made of the P+U run's twelve other outputs plus one audit: DERIVED ones (N3, M:
                     an edited copy of the real audit; each holds DERIVED_NOTE.txt) and N2's (the real N2 inventory)
  WORKDIR/blocks/    the final check blocks extracted byte for byte from BASELINE_SH and SCRIPT_SH (from the line
                     `EVIDENCE="$EVIDENCE" python3 - <<'PY'` to the closing `PY`)
  WORKDIR/runs/      standard output and error of every child process (never displayed in full by this script)
  WORKDIR/private_audit_controls_log.txt  (written as the run proceeds)
Processes started: git (read only: `ls-files`, and `--no-optional-locks status --porcelain` before and after, asserted
equal), cp, diff, sh (the verifier and its extracted blocks and command lines), lean/lake (only inside WORKDIR/iso, one at
a time, always under `nice -n 19`). Every child process except git runs with WORKDIR/iso as its working directory.
--observe-only: build the copy, check it, apply the P+U fixture, run the verifier's own stage build (line 204) and
inventory (line 210) command lines, print every record the inventory emitted for the fixtures, and stop.
Exit status 0 iff every expectation is met.
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time

ap = argparse.ArgumentParser()
ap.add_argument('workdir')
ap.add_argument('--repo', required=True)
ap.add_argument('--under-test', required=True)
ap.add_argument('--baseline', required=True)
ap.add_argument('--tracked-hashes')
ap.add_argument('--observe-only', action='store_true')
ap.add_argument('--skip-version-check', action='store_true')
args = ap.parse_args()

W = os.path.realpath(os.path.abspath(args.workdir))
REPO = os.path.realpath(args.repo)
if os.path.lexists(W):
    assert os.path.isdir(W) and not os.listdir(W), 'WORKDIR must be an empty directory'
else:
    os.makedirs(W)
assert W != REPO and not W.startswith(REPO + os.sep), 'WORKDIR lies inside the repository'
ISO = os.path.join(W, 'iso')
PRISTINE = os.path.join(W, 'pristine')
D = {k: os.path.join(W, k) for k in ('states', 'stage', 'derived', 'blocks', 'runs')}
for d in D.values():
    os.makedirs(d)
SCRIPT = open(args.under_test, 'rb').read()
BASELINE = open(args.baseline, 'rb').read()
LOGF = open(os.path.join(W, 'private_audit_controls_log.txt'), 'x')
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
    row = f'{cid:5s} {"met" if ok else "NOT MET":7s} {what}' + (f' -- {detail}' if detail else '')
    ROWS.append(row)
    say('  EXPECT ' + row)
    return ok


def observe(cid, what, detail):
    row = f'{cid:5s} {"record":7s} {what} -- {detail}'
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


EVID = 'docs/m2_plateau_terminal_sliding_evidence'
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
UNRELATED = 'TurmiteLean/VrcFixture/Unrelated.lean'
IMPORT_OLD = 'import TurmiteLean.Highways.PlateauTerminalSliding.Slide\n'
IMPORT_NEW = IMPORT_OLD + 'import TurmiteLean.VrcFixture.Unrelated\n'
END = 'end TurmiteLean.Highways.PlateauTerminalSliding\n'
# Fixture text (Lean, inert here). It exists as a .lean file only inside WORKDIR/iso.
STATES = {
    'P+U': dict(imports=True,
                tail='private theorem vrc_fixture_private : True := True.intro\n'
                     'theorem vrc_fixture_public : True := vrc_fixture_private\n\n',
                unrelated='theorem TurmiteLean.Highways.PlateauTerminalSliding.vrc_fixture_foreign : True := True.intro\n'),
    'N1': dict(imports=True,
               tail='private theorem vrc_fixture_uses_forbidden : True := vrc_fixture_forbidden\n\n',
               unrelated='axiom vrc_fixture_forbidden : True\n'),
    'N1b': dict(tail='axiom vrc_fixture_stage_axiom : True\n\n'),
    'N2': dict(renames=[('theorem terminal_sliding (i j : Nat)', 'theorem terminal_sliding_vrc_renamed (i j : Nat)'),
                        ('#print axioms terminal_sliding\n', '#print axioms terminal_sliding_vrc_renamed\n')]),
    # Phase 2, PA: a private declaration for which Lean generates an auxiliary constant under the private name.
    'PA': dict(tail='private def vrc_fixture_private_def (n : Nat) : Fin (n + 1) := ⟨0, by omega⟩\n'
                    'theorem vrc_fixture_public_def (n : Nat) : (vrc_fixture_private_def n).val = 0 := rfl\n\n'),
    # The ONE other fixture, tried only if PA yields no such record: a private definition by pattern matching.
    'PA2': dict(tail='private def vrc_fixture_private_match : Nat → Nat\n'
                     '  | 0 => 0\n'
                     '  | n + 1 => n\n'
                     'theorem vrc_fixture_public_match : vrc_fixture_private_match 0 = 0 := rfl\n\n'),
}


def restore():
    shutil.copy2(os.path.join(PRISTINE, TERMINAL), os.path.join(ISO, TERMINAL))
    u = os.path.join(ISO, UNRELATED)
    if os.path.lexists(u):
        os.remove(u)
        os.rmdir(os.path.dirname(u))
    assert sha256(os.path.join(ISO, TERMINAL)) == sha256(os.path.join(PRISTINE, TERMINAL))


def apply_state(name):
    restore()
    spec = STATES[name]
    text = open(os.path.join(PRISTINE, TERMINAL), encoding='utf-8').read()
    if spec.get('imports'):
        assert text.startswith(IMPORT_OLD) and text.count(IMPORT_OLD) == 1
        text = text.replace(IMPORT_OLD, IMPORT_NEW, 1)
    if spec.get('tail'):
        assert text.endswith(END) and text.count(END) == 1
        text = text[:-len(END)] + spec['tail'] + END
    for old, new in spec.get('renames', []):
        assert text.count(old) == 1, old
        text = text.replace(old, new, 1)
    with open(os.path.join(ISO, TERMINAL), 'w', encoding='utf-8') as f:
        f.write(text)
    if spec.get('unrelated'):
        os.makedirs(os.path.dirname(os.path.join(ISO, UNRELATED)))
        with open(os.path.join(ISO, UNRELATED), 'x', encoding='utf-8') as f:
            f.write(spec['unrelated'])
    diff_path = os.path.join(D['states'], name.replace('+', '_') + '.diff')
    with open(diff_path, 'x') as f:
        for rel in [TERMINAL] + ([UNRELATED] if spec.get('unrelated') else []):
            r = subprocess.run(['diff', '-u', '-N', os.path.join(PRISTINE, rel), os.path.join(ISO, rel)], cwd=ISO,
                               capture_output=True, text=True)
            assert r.returncode == 1, (rel, r.returncode, r.stderr)
            f.write(r.stdout)
    added = [l[1:] for l in open(diff_path).read().splitlines() if l.startswith('+') and not l.startswith('+++')]
    removed = [l[1:] for l in open(diff_path).read().splitlines() if l.startswith('-') and not l.startswith('---')]
    say(f'  state {name}: diff against the pristine copy in {diff_path}: {len(added)} lines added, {len(removed)} removed')
    for l in removed:
        say(f'      - {l}')
    for l in added:
        say(f'      + {l}')


def statement_blocks(path):
    blocks, name = [], None
    for line in open(path, encoding='utf-8').read().splitlines():
        m = re.match(r'^@?(TurmiteLean\.[\w.\']+)\s*:', line)
        if m:
            blocks.append([m.group(1), [line]])
        else:
            assert blocks, (path, line)
            blocks[-1][1].append(line)
    return [(n, '\n'.join(ls)) for n, ls in blocks]


def make_dir_with(name, audit_lines, source_dir, note=None):
    d = os.path.join(D['derived'], name)
    os.makedirs(d)
    for f in OTHER12:
        shutil.copy2(os.path.join(source_dir, f), os.path.join(d, f))
    with open(os.path.join(d, AUDIT), 'x', encoding='utf-8') as f:
        f.write('\n'.join(audit_lines) + '\n')
    if note:
        with open(os.path.join(d, 'DERIVED_NOTE.txt'), 'x', encoding='utf-8') as f:
            f.write(note)
    return d


def run_block(block_path, label, evidence_dir):
    code, out, err, _ = proc(['sh', block_path], label, evidence=evidence_dir)
    return code, out, err, last_line(err)


def rejected_with(code, last, line):
    return code != 0 and last.startswith('AssertionError') and (repr(line) in last or (line != '' and line in last))


# ------------------------------------------------------------------------------------------------ the isolated copy
say(f'private_audit_controls.py -- {stamp()}' + ('  [--observe-only]' if args.observe_only else ''))
say(f'workdir {W}')
say(f'repository (read only) {REPO}')
say(f'script under test {os.path.realpath(args.under_test)} sha256 {hashlib.sha256(SCRIPT).hexdigest()}')
say(f'baseline script   {os.path.realpath(args.baseline)} sha256 {hashlib.sha256(BASELINE).hexdigest()}')
say(f'PATH of every child process: {BASE_ENV["PATH"]}')
say(f'  python3 -> {shutil.which("python3", path=BASE_ENV["PATH"])}; lean -> {shutil.which("lean", path=BASE_ENV["PATH"])}; '
    f'lake -> {shutil.which("lake", path=BASE_ENV["PATH"])}')
status_before = git_status()
say(f'repository status before: {len(status_before.splitlines())} lines')
L204 = script_line(SCRIPT, 'lake build TurmiteLean.Highways.PlateauTerminalSliding.Terminal')
L210 = script_line(SCRIPT, 'lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > ')
assert L204 == script_line(BASELINE, 'lake build TurmiteLean.Highways.PlateauTerminalSliding.Terminal')
assert L210 == script_line(BASELINE, 'lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > ')
say(f'stage command lines taken from the script under test (identical in the baseline): {L204!r}; {L210!r}')

say('')
say(f'=== step 5: the isolated copy  [{stamp()}]')
tracked = [p for p in git('ls-files', '-z', '--', 'TurmiteLean', 'scripts').split('\0') if p]
EXTRA = ['TurmiteLean.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
         'docs/milestone_C2_baseline_theorem_statements.txt', 'docs/theorem_statements.txt',
         'docs/milestone_C2_baseline_kernel_audit.txt', 'docs/kernel_axiom_audit.txt']
assert sorted(p for p in git('ls-files', '-z', '--', *EXTRA).split('\0') if p) == sorted(EXTRA)
files = sorted(set(tracked) | set(EXTRA))
n_tl = sum(1 for p in files if p.startswith('TurmiteLean/'))
n_sc = sum(1 for p in files if p.startswith('scripts/'))
assert not [p for p in files if 'report' in p.lower()]
for rel in files:
    src, dst = os.path.join(REPO, rel), os.path.join(ISO, rel)
    assert os.path.isfile(src) and not os.path.islink(src), rel
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    shutil.copy2(src, dst)
hashes = {rel: sha256(os.path.join(ISO, rel)) for rel in files}
same_as_repo = all(hashes[rel] == sha256(os.path.join(REPO, rel)) for rel in files)
with open(os.path.join(W, 'iso_sources.sha256'), 'x') as f:
    f.writelines(f'{hashes[rel]}  {rel}\n' for rel in files)
expect('copy', f'{len(files)} files copied ({n_tl} tracked under TurmiteLean/, {n_sc} tracked under scripts/, '
       f'{len(EXTRA)} named files); every copy byte-identical to the repository working tree (sha256 lists)', same_as_repo)
if args.tracked_hashes:
    listed = {}
    for line in open(args.tracked_hashes):
        m = re.match(r'^([0-9a-f]{64})  (.+)$', line.rstrip('\n'))
        if m:
            listed[m.group(2)] = m.group(1)
    expect('copy', f'every copied file equals its entry in {args.tracked_hashes} ({len(listed)} entries)',
           all(listed.get(rel) == hashes[rel] for rel in files))
os.makedirs(os.path.dirname(os.path.join(PRISTINE, TERMINAL)))
shutil.copy2(os.path.join(ISO, TERMINAL), os.path.join(PRISTINE, TERMINAL))
with open(os.path.join(ISO, 'scripts', 'verify_parity.sh'), 'wb') as f:
    f.write(SCRIPT)
say(f'  the copy\'s scripts/verify_parity.sh replaced by the script under test (sha256 '
    f'{sha256(os.path.join(ISO, "scripts", "verify_parity.sh"))})')
os.makedirs(os.path.join(ISO, '.lake'))
code, out, err, dt = proc(['cp', '-cR', os.path.join(REPO, '.lake', 'build'), os.path.join(ISO, '.lake', 'build')],
                          'clone_build')
nfiles = sum(len(fn) for _, _, fn in os.walk(os.path.join(ISO, '.lake', 'build')))
nbytes = sum(os.lstat(os.path.join(dp, n)).st_size for dp, _, fn in os.walk(os.path.join(ISO, '.lake', 'build')) for n in fn)
expect('copy', f'copy-on-write clone of REPO/.lake/build: exit {code}, {dt:.1f} s, {nfiles} files, {nbytes} bytes '
       f'(apparent size; shared blocks)', code == 0)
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
if args.skip_version_check:
    say('  version check skipped (--skip-version-check: it was made once, in an earlier isolated copy built the same '
        'way; the verifier records lean/lake --version in toolchain.txt, compared below with the baseline)')
else:
    code, out, err, dt = proc(['lake', 'env', 'lean', '--version'], 'version_check', nice=True)
    version = (out + err).strip()
    expect('copy', f'version check `lake env lean --version` in the copy prints 4.34.1: {version!r}',
           code == 0 and '4.34.1' in version and 'download' not in (out + err).lower())
code, out, err, dt = proc(['sh', '-c', L204], 'pristine_stage_build', nice=True)
built = len(re.findall(r'\] Built ', out + err))
replayed = len(re.findall(r'\] Replayed ', out + err))
expect('copy', f'pristine copy, the verifier\'s own stage build line ({L204!r}): exit {code}, {dt:.1f} s; '
       f'"Built" lines {built}, "Replayed" lines {replayed}; last line {last_line(out + err)!r}', code == 0)
observe('copy', 'did Lake rebuild after the clone?', 'no module was rebuilt' if built == 0 else f'{built} jobs rebuilt')

if args.observe_only:
    say('')
    say(f'=== observation: P+U fixture, stage build + inventory  [{stamp()}]')
    apply_state('P+U')
    code, out, err, dt = proc(['sh', '-c', L204], 'observe_PU_stage_build', nice=True)
    expect('obs', 'stage build of the P+U state exits 0', code == 0, f'{dt:.1f} s; last line {last_line(out + err)!r}')
    sd = os.path.join(D['stage'], 'observe_PU')
    os.makedirs(sd)
    code, out, err, dt = proc(['sh', '-c', L210], 'observe_PU_inventory', evidence=sd, nice=True)
    audit = open(os.path.join(sd, AUDIT), encoding='utf-8').read().splitlines()
    expect('obs', 'inventory (line 210) exits 0', code == 0, f'{dt:.1f} s; {len(audit)} records')
    say('  records the inventory emitted whose text mentions a fixture name, exactly as printed:')
    for l in audit:
        if 'vrc_fixture' in l:
            say('    ' + l)
    say('  records whose name begins with _private (exactly as printed):')
    for l in audit:
        if l.startswith("'_private"):
            say('    ' + l)
    expect('obs', 'no record names vrc_fixture_foreign', not any('vrc_fixture_foreign' in l for l in audit))
    restore()
else:
    REPO_EVID = os.path.join(REPO, EVID)
    base_audit = open(os.path.join(REPO_EVID, AUDIT), encoding='utf-8').read().splitlines()
    ub_bytes, ua, ubn = final_block(SCRIPT)
    bb_bytes, ba, bbn = final_block(BASELINE)
    UB, BB = os.path.join(D['blocks'], 'under_test_final_block.sh'), os.path.join(D['blocks'], 'baseline_final_block.sh')
    with open(UB, 'xb') as f:
        f.write(ub_bytes)
    with open(BB, 'xb') as f:
        f.write(bb_bytes)
    say(f'  final check blocks extracted byte for byte: script under test lines {ua}-{ubn} -> {UB} '
        f'(sha256 {sha256(UB)}); baseline lines {ba}-{bbn} -> {BB} (sha256 {sha256(BB)})')

    # ------------------------------------------------------------------------------------- P+U (FULL run)
    say('')
    say(f'=== P+U: private + public fixture in Terminal.lean, foreign theorem in an unrelated module; FULL run  [{stamp()}]')
    apply_state('P+U')
    code, out, err, dt = proc(['sh', os.path.join(ISO, 'scripts', 'verify_parity.sh')], 'PU_full_run',
                              evidence='docs/vrc_fixture_P_evidence', nice=True)
    PU = os.path.join(ISO, 'docs', 'vrc_fixture_P_evidence')
    expect('P+U', 'full run of the repaired entry point exits 0 and its last line is "verify_parity: PASS"',
           code == 0 and last_line(out) == 'verify_parity: PASS', f'{dt:.0f} s')
    stage_lines = [l for l in out.splitlines() if l.endswith('plateau terminal-sliding Lean files.')
                   or l.endswith('plateau terminal-sliding declarations.')]
    for l in stage_lines:
        say(f'    stage line printed: {l!r}')
    say(f'    lake "Built" lines in the run: {len(re.findall(r"] Built ", out + err))}')
    pu_complete = all(os.path.exists(os.path.join(PU, f)) for f in OUTPUTS)
    expect('P+U', 'all thirteen outputs were written', pu_complete)
    if not pu_complete:
        say('  P+U outputs incomplete: the controls that use them cannot run; stopping here')
        LOGF.close()
        sys.exit(1)
    audit = open(os.path.join(PU, AUDIT), encoding='utf-8').read().splitlines()
    fixture = [l for l in audit if 'vrc_fixture' in l]
    rest = [l for l in audit if 'vrc_fixture' not in l]
    expect('P+U', f'stage printed its two lines, the audit count = the audit file\'s {len(audit)} records',
           len(stage_lines) == 2 and stage_lines[1] == f'Kernel dependency audit passed for {len(audit)} plateau terminal-sliding declarations.')
    say('    the fixture records, exactly as Lean printed them:')
    for l in fixture:
        say('      ' + l)
    expect('P+U', 'audit minus the fixture records = the 96 baseline records, same text and order',
           rest == base_audit and len(base_audit) == 96, f'{len(rest)} other records')
    priv = [l for l in fixture if l.startswith("'_private.") and 'vrc_fixture_private' in l]
    expect('P+U', 'the private fixture record was emitted in Lean\'s _private. form', len(priv) == 1,
           priv[0] if priv else 'none')
    expect('P+U', 'the public fixture record was emitted',
           f"'{NS}vrc_fixture_public' does not depend on any axioms" in audit)
    expect('P+U', 'every fixture record belongs to a declaration of Terminal.lean (vrc_fixture_private/_public)',
           all('vrc_fixture_private' in l or 'vrc_fixture_public' in l for l in fixture), f'{len(fixture)} records')
    expect('P+U', 'NO record for vrc_fixture_foreign (unrelated defining module, name in the stage namespace)',
           not any('vrc_fixture_foreign' in l for l in audit))
    cb, bb_ = statement_blocks(os.path.join(PU, STATEMENTS)), statement_blocks(os.path.join(REPO_EVID, STATEMENTS))
    extra_blocks = [b for b in cb if b[0] == NS + 'vrc_fixture_public']
    expect('P+U', 'statement file = the 36 baseline blocks (same text, same order) plus the public fixture\'s block',
           len(bb_) == 36 and len(extra_blocks) == 1 and [b for b in cb if b[0] != NS + 'vrc_fixture_public'] == bb_,
           repr(extra_blocks[0][1]) if extra_blocks else 'no fixture block')
    diffs = [f for f in ELEVEN if open(os.path.join(PU, f), 'rb').read() != open(os.path.join(REPO_EVID, f), 'rb').read()]
    expect('P+U', 'the other eleven outputs are byte-identical to the baseline\'s eleven', not diffs, f'differing: {diffs}')
    priv_line = priv[0] if priv else None
    first_priv = next((l for l in audit if l.startswith("'_private")), None)
    if priv_line is None or not any(l.startswith(f"'{NS}terminal_sliding' ") for l in audit):
        expect('P+U', 'the P+U audit holds the private fixture record and the terminal_sliding record', False)
        LOGF.close()
        sys.exit(1)

    # ------------------------------------------------------------------------------------- PRE
    say('')
    say(f'=== PRE: the BASELINE final block on the P+U outputs  [{stamp()}]')
    code, out, err, last = run_block(BB, 'PRE_baseline_block_on_PU', PU)
    say(f'    baseline block: exit {code}; last line of standard error: {last!r}')
    expect('PRE', 'the baseline validator rejects Lean\'s own private record (AssertionError quoting it)',
           code != 0 and first_priv is not None and last == 'AssertionError: ' + first_priv)

    # ------------------------------------------------------------------------------------- N3 and M (derived)
    say('')
    say(f'=== N3 and M: DERIVED copies of the real P+U audit through the extracted blocks  [{stamp()}]')
    pub = next(l for l in audit if l.startswith(f"'{NS}terminal_sliding' "))
    cut = priv_line[:priv_line.index("' ") + 1]
    bad_pub = f"'{NS}terminal_sliding' depends on axioms: [sorryAx, [propext]"
    m_line = priv_line[:priv_line.index("' ") + 1] + ' depends on axioms: [sorryAx]'
    no_priv = lambda ls: [l for l in ls if not l.startswith("'_private")]
    src_note = f'source: {os.path.join(PU, AUDIT)} (sha256 {sha256(os.path.join(PU, AUDIT))}), the real P+U inventory\n'
    variants = [
        ('N3a', 'N3a_DERIVED_private_record_cut_after_name', [cut if l == priv_line else l for l in audit],
         f'DERIVED: the private record cut off after its name: {priv_line!r} -> {cut!r}\n', cut, UB),
        ('N3b', 'N3b_DERIVED_public_status_sorryAx_nested', [bad_pub if l == pub else l for l in audit],
         f'DERIVED: one public record\'s status replaced: {pub!r} -> {bad_pub!r}\n', bad_pub, UB),
        ('N3c', 'N3c_DERIVED_empty_line_appended', audit + [''], 'DERIVED: an empty line appended\n', '', UB),
        ('N3d', 'N3d_DERIVED_public_record_duplicated',
         [x for l in audit for x in ([l, l] if l == pub else [l])],
         f'DERIVED: one record duplicated: {pub!r}\n', pub, UB),
        ('M', 'M_DERIVED_private_status_sorryAx', [m_line if l == priv_line else l for l in audit],
         f'DERIVED: only the private record\'s status replaced: {priv_line!r} -> {m_line!r}\n', m_line, UB),
    ]
    for cid, dname, lines, note, offending, block in variants:
        d = make_dir_with(dname, lines, PU, src_note + note)
        code, out, err, last = run_block(block, f'{cid}_under_test_block', d)
        say(f'    {cid}: repaired block exit {code}; last line of standard error: {last!r}')
        expect(cid, f'the repaired block rejects it, quoting the offending line {offending!r}',
               rejected_with(code, last, offending))
    for cid, dname, lines, note in [
            ('N3b\'', 'N3b2_DERIVED_public_status_sorryAx_nested_private_removed', no_priv([bad_pub if l == pub else l for l in audit]),
             f'DERIVED: N3b with every _private record removed: {pub!r} -> {bad_pub!r}\n'),
            ('N3d\'', 'N3d2_DERIVED_public_record_duplicated_private_removed',
             no_priv([x for l in audit for x in ([l, l] if l == pub else [l])]),
             f'DERIVED: N3d with every _private record removed: {pub!r} duplicated\n')]:
        d = make_dir_with(dname, lines, PU, src_note + note)
        code, out, err, last = run_block(BB, f'{cid.replace(chr(39), "2")}_baseline_block', d)
        stage = [l for l in out.splitlines() if l.endswith('plateau terminal-sliding declarations.')]
        observe(cid, 'the BASELINE block on this derived audit (what does it do?)',
                f'exit {code}; ' + (f'ACCEPTS (prints {stage[0]!r})' if code == 0 and stage else f'rejects: {last!r}'))
    say(f'    for comparison, the repaired block on N3b\' and N3d\':')
    for cid, dname in (('N3b\'', 'N3b2_DERIVED_public_status_sorryAx_nested_private_removed'),
                       ('N3d\'', 'N3d2_DERIVED_public_record_duplicated_private_removed')):
        code, out, err, last = run_block(UB, f'{cid.replace(chr(39), "2")}_under_test_block', os.path.join(D['derived'], dname))
        observe(cid, 'the repaired block on the same derived audit', f'exit {code}; {last!r}')

    # ------------------------------------------------------------------------------------- N1 (FULL run)
    say('')
    say(f'=== N1: forbidden axiom in an unrelated module, used only by a private stage theorem; FULL run  [{stamp()}]')
    apply_state('N1')
    code, out, err, dt = proc(['sh', os.path.join(ISO, 'scripts', 'verify_parity.sh')], 'N1_full_run',
                              evidence='docs/vrc_fixture_N1_evidence', nice=True)
    N1 = os.path.join(ISO, 'docs', 'vrc_fixture_N1_evidence')
    n1_audit = open(os.path.join(N1, AUDIT), encoding='utf-8').read().splitlines() if os.path.exists(os.path.join(N1, AUDIT)) else []
    forb = [l for l in n1_audit if l.startswith("'_private.") and 'vrc_fixture_uses_forbidden' in l]
    last = last_line(err)
    say(f'    N1 run: exit {code}, {dt:.0f} s; last line of standard error: {last!r}')
    for l in forb:
        say(f'    the private record, exactly as Lean printed it: {l}')
    expect('N1', 'the run ends non-zero and never prints "verify_parity: PASS"', code != 0 and 'verify_parity: PASS' not in out)
    expect('N1', 'the inventory emitted the private record with the forbidden axiom in its payload',
           len(forb) == 1 and 'vrc_fixture_forbidden' in forb[0].split('depends on axioms: [', 1)[-1])
    expect('N1', 'all thirteen outputs were written (the run reached the final check block)',
           all(os.path.exists(os.path.join(N1, f)) for f in OUTPUTS))
    expect('N1', 'the failure is the terminal-sliding validation, with that record in the assertion',
           bool(forb) and rejected_with(code, last, forb[0]))

    # ------------------------------------------------------------------------------------- N1b (stage level)
    say('')
    say(f'=== N1b: an axiom inside a stage module; the verifier\'s stage build and inventory lines  [{stamp()}]')
    apply_state('N1b')
    code, out, err, dt = proc(['sh', '-c', L204], 'N1b_stage_build', nice=True)
    expect('N1b', 'stage build exits 0', code == 0, f'{dt:.1f} s')
    sd = os.path.join(D['stage'], 'N1b')
    os.makedirs(sd)
    code, out, err, dt = proc(['sh', '-c', L210], 'N1b_inventory', evidence=sd, nice=True)
    text = open(os.path.join(sd, AUDIT), encoding='utf-8').read()
    hit = [l for l in (text + '\n' + out + '\n' + err).splitlines() if 'Unproved project declaration' in l]
    for l in hit:
        say(f'    printed: {l}')
    expect('N1b', 'Lean ends non-zero with "Unproved project declaration"', code != 0 and bool(hit))

    # ------------------------------------------------------------------------------------- N2 (stage level)
    say('')
    say(f'=== N2: required target terminal_sliding renamed (with its own #print axioms line)  [{stamp()}]')
    apply_state('N2')
    code, out, err, dt = proc(['sh', '-c', L204], 'N2_stage_build', nice=True)
    expect('N2', 'stage build exits 0 (nothing in the stage build depends on the old name)', code == 0, f'{dt:.1f} s')
    sd = os.path.join(D['stage'], 'N2')
    os.makedirs(sd)
    code, out, err, dt = proc(['sh', '-c', L210], 'N2_inventory', evidence=sd, nice=True)
    n2 = open(os.path.join(sd, AUDIT), encoding='utf-8').read().splitlines()
    renamed = [l for l in n2 if l.startswith(f"'{NS}terminal_sliding_vrc_renamed' ")]
    back = sorted(l.replace(f"'{NS}terminal_sliding_vrc_renamed' ", f"'{NS}terminal_sliding' ") for l in n2)
    expect('N2', 'inventory exits 0; 96 records; the old name absent, the new one present; renaming back gives the '
           'baseline records', code == 0 and len(n2) == 96 and len(renamed) == 1
           and not any(l.startswith(f"'{NS}terminal_sliding' ") for l in n2) and back == sorted(base_audit))
    d = make_dir_with('N2_PU_outputs_with_the_real_N2_inventory', n2, PU,
                      'NOT edited: the P+U run\'s twelve other outputs plus the audit printed by the real inventory '
                      'of the N2 state (terminal_sliding renamed)\n')
    code, out, err, last = run_block(UB, 'N2_under_test_block', d)
    say(f'    repaired block: exit {code}; last line of standard error: {last!r}')
    expect('N2', 'the repaired block fails with an AssertionError naming the target',
           code != 0 and last.startswith('AssertionError') and f'{NS}terminal_sliding' in last and 'vrc_renamed' not in last)

    # ------------------------------------------------------------------------------------- PA (stage level, Phase 2)
    say('')
    say(f'=== PA: a private declaration for which Lean generates an auxiliary constant; stage level, after P+U  [{stamp()}]')
    base_set = set(base_audit)
    pa_done = False
    for state in ('PA', 'PA2'):
        if state == 'PA2':
            say('    the first fixture gave no generated auxiliary under a private name: trying ONE other fixture')
        apply_state(state)
        code, out, err, dt = proc(['sh', '-c', L204], f'{state}_stage_build', nice=True)
        expect('PA', f'[{state}] stage build exits 0', code == 0, f'{dt:.1f} s')
        sd = os.path.join(D['stage'], state)
        os.makedirs(sd)
        code, out, err, dt = proc(['sh', '-c', L210], f'{state}_inventory', evidence=sd, nice=True)
        pa = open(os.path.join(sd, AUDIT), encoding='utf-8').read().splitlines()
        expect('PA', f'[{state}] inventory (line 210) exits 0', code == 0, f'{dt:.1f} s; {len(pa)} records')
        new = [l for l in pa if l not in base_set]
        say(f'    every record that the baseline\'s 96 do not contain, exactly as Lean printed it ({len(new)}):')
        for l in new:
            say('      ' + l)
        expect('PA', f'[{state}] the 96 baseline records are all present, same text and order',
               [l for l in pa if l in base_set] == base_audit)
        names = [l[1:l.index("' ")] for l in new if "' " in l]
        private = [n for n in names if n.startswith('_private.')]
        aux = [n for n in names if any(n.startswith(p + '.') for p in private)]
        if not aux:
            observe('PA', f'[{state}] a record whose name extends a private fixture name by a generated suffix',
                    'none was printed')
            continue
        expect('PA', f'[{state}] at least one record whose name extends a private fixture name by a generated suffix',
               True, '; '.join(aux))
        d = make_dir_with(f'{state}_PU_outputs_with_the_real_{state}_inventory', pa, PU,
                          'NOT edited: the P+U run\'s twelve other outputs plus the audit printed by the real inventory '
                          f'of the {state} state\n')
        code, out, err, last = run_block(UB, f'{state}_under_test_block', d)
        stage = [l for l in out.splitlines() if l.endswith('plateau terminal-sliding declarations.')]
        say(f'    repaired block: exit {code}; '
            + (f'it printed {stage[0]!r}' if stage else f'last line of standard error {last!r}'))
        expect('PA', f'[{state}] the repaired block accepts every record (exit 0; its count line names {len(pa)})',
               code == 0 and stage == [f'Kernel dependency audit passed for {len(pa)} plateau terminal-sliding declarations.'])
        pa_done = True
        break
    if not pa_done:
        expect('PA', 'a private declaration with a generated auxiliary constant was audited and accepted', False,
               'neither fixture made Lean print a generated auxiliary under a private name')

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
    say('=== recorded observations (no expectation of the brief, or "record what it does")')
    for r in INFO:
        say(r)
say(f'=== totals: expectations met {COUNTS["met"]}, not met {COUNTS["not met"]}; observations {len(INFO)}; '
    f'processes {SEQ[0]}; {time.time() - T0:.0f} s')
say('RESULT: ' + ('ALL EXPECTATIONS MET' if COUNTS['not met'] == 0 else 'EXPECTATIONS NOT MET'))
LOGF.close()
sys.exit(0 if COUNTS['not met'] == 0 else 1)
