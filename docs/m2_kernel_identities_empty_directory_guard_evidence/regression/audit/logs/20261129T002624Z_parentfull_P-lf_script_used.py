"""kie_audit_r2.py -- the controls of SPECIFICATION K (the kernel identities of the terminal-sliding audit of
scripts/verify_parity.sh), M2 branch lean/m2-kernel-identities-empty-directory-guard-2026-11-28. This is the FINAL
form, the one the Phase 2 runs used on the second versions (v2); Phase 1 ran its first form (kie_audit.py, the same
controls with the scratch paths fixed in the code) on v1. Adapted from
docs/m2_audit_names_guard_identity_anchor_e_evidence/regression/audit_controls_nfa.py (its isolated copy and process
discipline are reused; the fixtures and the controls are new). Nothing is written into the repository.

Usage: python3 -I kie_audit_r2.py [OPTIONS] SUBCOMMAND [ARG]
  OPTIONS (every default is this milestone's Phase 2 scratch layout)
    --workdir W         where everything is written; must not lie inside the repository; a new folder per series
    --repo R            the repository, read only (default /Users/liamwelsh/Claude/turmite-lean)
    --parent-sh F       scripts/verify_parity.sh as committed at 06fc1f00 (sha256 0a28529b...55f9; checked by `build`)
    --parent-ka F       scripts/plateau_terminal_sliding/KernelAudit.lean as committed at 06fc1f00 (14cc59b5...115b)
    --repaired-sh F     the repaired verifier under test       --repaired-ka F  the repaired inventory script under test
    --label L           a short label of the repaired pair in names of files (default v2)
    --old-evidence D    the reference outputs (default REPO/docs/m2_audit_names_guard_identity_anchor_e_evidence)
    --tracked-hashes F  a `sha256  path` list of the tracked files: every copied file must equal its entry
  SUBCOMMANDS (each run writes one log W/logs/<UTC>_<subcommand>.txt and a byte copy of this script as run)
    build                       build the isolated copy W/iso ONCE: the tracked files under TurmiteLean/ and scripts/
                                (the six closed Parity modules among them, copied unseen: bytes and hashes only),
                                TurmiteLean.lean, lakefile.toml, lake-manifest.json, lean-toolchain and the four
                                docs/*.txt files read by scripts/verify_preserved_milestones.py; .lake/build a
                                copy-on-write clone (cp -cR) of REPO/.lake/build; no .git, no evidence archive, no
                                link into REPO; then the version check, `lean --print-prefix` and the stage build.
    observe                     every good fixture with the PARENT files: what the parent inventory prints, and the
                                components of every selected constant (an inspection script, run_cmd, inspects only)
    prodstage                   R-prod-stage: the unchanged production sources, the repaired inventory line; the
                                transcript against OLD byte for byte, the stream, the by-hand run without the variable
    stageall                    a stage-level pre-check of R-all
    parent P-lf|P-ls|P-gen      stage level: the parent inventory and the parent final check block (extracted)
    parentfull P-lf|P-ls|P-gen  ONE full run of the PARENT entry point (parent verifier and inventory installed)
    full R-all|X-forbidden|X-axiom|X-missing   ONE full run of the repaired entry point (repaired pair installed)
    evidence                    X-evidence: labelled derived copies of the genuine R-all output through the blocks
    codec                       the encoder/decoder property over the genuine streams
  Every state installs the verifier and the inventory script it needs explicitly (parent or repaired), whatever the
  repository's working tree held when the copy was built.

Writes ONLY beneath W:
  W/iso/            the isolated copy. It is a FIXTURE, not a result: every file a state switches is restored from
                    W/iso_pristine/ before every state (deliberately exempt from the no-overwrite rule); evidence
                    directories that runs write inside it (W/iso/docs/...) are results and are never removed.
  W/iso_pristine/   the copy's original bytes of every file that a state may switch.
  W/runs/           standard output and error of every child process (NNN_label.out / .err, opened with 'x').
  W/logs/ W/states/ W/stage/ W/derived/ W/blocks/ W/obs/ W/codec/   logs, state diffs, stage-level evidence, labelled
                    derived copies, extracted blocks, observations, decoded identities (all opened with 'x').
Child processes: git (read only, always `git -C REPO ...`; it inherits the caller's working directory), cp, diff, sh,
lean/lake (only with W/iso as working directory, one at a time, always under nice -n 19). Every child process except
git runs with W/iso as its working directory. No #eval, no #reduce, no evaluation of any stage.
This file is ASCII; every non-ASCII character it writes is built from code points (chr).
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
SPAD = os.path.dirname(HERE)
_ap = argparse.ArgumentParser()
_ap.add_argument('--workdir', default=os.path.join(HERE, 'r2'))
_ap.add_argument('--repo', default='/Users/liamwelsh/Claude/turmite-lean')
_ap.add_argument('--parent-sh', default=os.path.join(SPAD, 'kie_inputs_open', 'verify_parity_06fc1f00.sh'))
_ap.add_argument('--parent-ka', default=os.path.join(SPAD, 'kie_inputs_open', 'KernelAudit_06fc1f00.lean'))
_ap.add_argument('--repaired-sh', default=os.path.join(HERE, 'verify_parity_repaired_v2.sh'))
_ap.add_argument('--repaired-ka', default=os.path.join(HERE, 'KernelAudit_repaired_v2.lean'))
_ap.add_argument('--label', default='v2')
_ap.add_argument('--old-evidence', default=None)
_ap.add_argument('--tracked-hashes', default=os.path.join(SPAD, 'baseline_kie', 'tracked.sha256'))
_ap.add_argument('subcommand')
_ap.add_argument('arg', nargs='?')
OPTS = _ap.parse_args()
REPO = os.path.realpath(OPTS.repo)
W = os.path.realpath(os.path.abspath(OPTS.workdir))
assert W != REPO and not W.startswith(REPO + os.sep), 'the workdir lies inside the repository'
OLD = os.path.realpath(OPTS.old_evidence or os.path.join(REPO, 'docs', 'm2_audit_names_guard_identity_anchor_e_evidence'))
ISO = os.path.join(W, 'iso')
PRISTINE = os.path.join(W, 'iso_pristine')
RUNS = os.path.join(W, 'runs')
LOGS = os.path.join(W, 'logs')
PARENT_SH, PARENT_KA = os.path.realpath(OPTS.parent_sh), os.path.realpath(OPTS.parent_ka)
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
VERIFIER = 'scripts/verify_parity.sh'
SWITCHED = [TERMINAL, STAGE_STATEMENTS, STAGE_KA, VERIFIER]

PYDIR = os.path.dirname(sys.executable)
BASE_ENV = {k: v for k, v in os.environ.items() if k not in ('EVIDENCE', 'TURMITE_LEAN_KERNEL_IDENTITIES')}
BASE_ENV['PATH'] = PYDIR + os.pathsep + os.environ.get('PATH', '')
COUNTS = {'met': 0, 'not met': 0}
ROWS = []
LOGF = None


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
    say(f'kie_audit.py {sub} -- {stamp()}')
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


# ------------------------------------------------------------------------------------------------------------- build
def cmd_build(argv):
    open_log('build')
    status_before = git_status()
    say(f'  repository status before: {len(status_before.splitlines())} lines')
    assert not os.path.lexists(ISO) and not os.path.lexists(PRISTINE), 'the copy exists already'
    parent_sh = open(PARENT_SH, 'rb').read()
    parent_ka = open(PARENT_KA, 'rb').read()
    expect('build', f'the parent files given ({PARENT_SH}, {PARENT_KA}) have the sha256 of 06fc1f00',
           sha256b(parent_sh) == '0a28529bc245daf0a569e467032cc6c7a9851b7dd5e1b3143ff36dc1cd5755f9'
           and sha256b(parent_ka) == '14cc59b5b3440de108c27bd750a3257e25bceed518f4763ce994a864cb93115b')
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
    for rel in files:
        src, dst = os.path.join(REPO, rel), os.path.join(ISO, rel)
        assert os.path.isfile(src) and not os.path.islink(src), rel
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copy2(src, dst)
    hashes = {rel: sha256(os.path.join(ISO, rel)) for rel in files}
    same = [rel for rel in files if hashes[rel] == sha256(os.path.join(REPO, rel))]
    with open(os.path.join(W,'iso_sources.sha256'), 'x') as f:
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
    which = lambda h, p, r: 'the parent\'s' if h == p else ('the repaired' if h == r else 'neither')
    rep_sh_h, rep_ka_h = sha256(os.path.realpath(OPTS.repaired_sh)), sha256(os.path.realpath(OPTS.repaired_ka))
    say(f'  RECORDED: the working tree\'s verify_parity.sh, copied, is {which(hashes[VERIFIER], sha256b(parent_sh), rep_sh_h)} '
        f'file and its KernelAudit.lean {which(hashes[STAGE_KA], sha256b(parent_ka), rep_ka_h)} (every state installs the '
        'pair it needs explicitly)')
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
# Fixture text (Lean, inert here). It exists as a .lean file only inside A/iso. Every non-ASCII character is built
# from its code point: U+00AB, U+00BB (guillemets), U+000A (line feed), U+2028 (line separator), U+271D (the
# inaccessible-name mark of Lean's Name.toString).
GL, GR, LF, LS, CROSS = chr(0xAB), chr(0xBB), chr(0x0A), chr(0x2028), chr(0x271D)
NS = 'TurmiteLean.Highways.PlateauTerminalSliding'
END = 'end TurmiteLean.Highways.PlateauTerminalSliding\n'
IMPORT_OLD = 'import TurmiteLean.Highways.PlateauTerminalSliding.Slide\n'
FOREIGN = 'TurmiteLean/ReviewFixture/Foreign.lean'
GENMOD = 'TurmiteLean/Highways/PlateauTerminalSliding/ReviewKernelNames.lean'
PROBE = 'kie_probe/Inspect.lean'
IMPORT_FOREIGN = 'import TurmiteLean.ReviewFixture.Foreign\n'
IMPORT_GEN = 'import TurmiteLean.Highways.PlateauTerminalSliding.ReviewKernelNames\n'
CREATED = [FOREIGN, GENMOD, PROBE]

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
# Names added through the kernel by the fixture metaprogram (no source identifier can spell them).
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
    # every good fixture of step 3 in ONE state (the observation and R-all)
    'ALL': dict(imports=['foreign', 'gen'], inside=F_LF + F_LS + F_ORD + F_DEF + '\n', after=F_PUB,
                foreign=F_FOREIGN, gen=ALL_GEN),
    'P-lf': dict(inside=F_LF + '\n'),
    'P-ls': dict(inside=F_LS + '\n'),
    'P-gen': dict(imports=['gen'], gen=['F-gen']),
    'X-forbidden': dict(imports=['foreign'], inside=F_LF_FORBIDDEN + '\n', after=F_PUB, foreign=F_FOREIGN_AXIOM),
    'X-axiom': dict(inside=F_STAGE_AXIOM + '\n'),
    'X-missing': dict(rename=[('theorem terminal_sliding (', 'theorem terminal_sliding_renamed ('),
                              ('#print axioms terminal_sliding\n', '#print axioms terminal_sliding_renamed\n')]),
    'PRISTINE': dict(),
}


def restore_pristine():
    for rel in SWITCHED:
        shutil.copy2(os.path.join(PRISTINE, rel), os.path.join(ISO, rel))
        assert sha256(os.path.join(ISO, rel)) == sha256(os.path.join(PRISTINE, rel)), rel
    for rel in CREATED:
        p = os.path.join(ISO, rel)
        if os.path.lexists(p):
            os.remove(p)
            d = os.path.dirname(p)
            if d != os.path.join(ISO, 'TurmiteLean', 'Highways', 'PlateauTerminalSliding') and not os.listdir(d):
                os.rmdir(d)
    assert not any(os.path.lexists(os.path.join(ISO, rel)) for rel in CREATED)


def write_new(rel, text):
    p = os.path.join(ISO, rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'x', encoding='utf-8') as f:
        f.write(text)


def apply_state(name, verifier, kernel_audit, probe=False):
    """Restore the pristine copy, then switch it to the state `name`; install the given verifier and inventory script
    (both REQUIRED: the parent's or the repaired bytes, whatever the copy was built from) and, optionally, the
    inspection script. Records a diff of every changed file."""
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
    if verifier is not None:
        with open(os.path.join(ISO, VERIFIER), 'wb') as f:
            f.write(verifier)
    if kernel_audit is not None:
        with open(os.path.join(ISO, STAGE_KA), 'wb') as f:
            f.write(kernel_audit)
    os.makedirs(os.path.join(W,'states'), exist_ok=True)
    k = 0
    while True:
        diff_path = os.path.join(W,'states', f'{name}_{next_seq():03d}_{k}.diff')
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
    say(f'  state {name}: changed or created files {changed}; diff against the pristine copy: {diff_path}')
    return changed, diff_path


# ------------------------------------------------------------------------------------------------- name helpers
def dec_name(enc):
    """Decode the K2 name encoding (the probe uses the same one): `k` then k times `/component`."""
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


def comps_json(comps):
    """Every string component as a JSON string (ensure_ascii), every numeric one as a number."""
    return json.dumps([c if t == 's' else int(c) for t, c in comps], ensure_ascii=True)


def statement_blocks(path):
    """Blocks of a #check output file (the previous controls' parser): a block starts at a line that does not begin
    with white space."""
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
    """The record text the parent's inventory prints (A3 of spec_check.txt), without the final LF."""
    if not deps_display:
        return "'" + display + "' does not depend on any axioms"
    return "'" + display + "' depends on axioms: [" + ', '.join(deps_display) + ']'


def old_lines():
    return open(os.path.join(OLD, 'plateau_terminal_sliding_kernel_axiom_audit.txt'), 'rb').read().decode('utf-8').split('\n')[:-1]


def shown_bytes(b):
    return f'hex {b.hex()} | repr {b.decode("utf-8")!r} | ascii {ascii(b.decode("utf-8"))}'


# ---------------------------------------------------------------------------------------------------- observe
def cmd_observe(argv):
    """observe (step 3): the state ALL with the PARENT scripts; the parent's stage build, inventory, statement generator
    and statement lines, and the inspection script; writes W/obs/observation_<tag>.txt; restores the pristine copy."""
    tag = open_log('observe')
    status_before = git_status()
    parent_sh = open(PARENT_SH, 'rb').read()
    l_build = script_line(parent_sh, 'lake build TurmiteLean.Highways.PlateauTerminalSliding.Terminal')
    l_gen = script_line(parent_sh, 'python3 scripts/plateau_terminal_sliding/generate_plateau_terminal_sliding_statement_checks.py')
    l_audit = script_line(parent_sh, 'lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > ')
    l_stmt = script_line(parent_sh, 'lake env lean scripts/plateau_terminal_sliding/TheoremStatements.lean > ')
    changed, diff_path = apply_state('ALL', parent_sh, open(PARENT_KA, 'rb').read(), probe=True)
    os.makedirs(os.path.join(W,'obs'), exist_ok=True)
    OBS = open(os.path.join(W,'obs', f'observation_{tag}.txt'), 'x', encoding='utf-8')

    def note(line=''):
        OBS.write(line + '\n')

    note(f'observation_{tag}.txt -- step 3, the state ALL (every good fixture) with the PARENT scripts (06fc1f00).')
    note(f'state diff: {diff_path}')
    code, out, err, dt, stem = proc(['sh', '-c', l_build], 'obs_stage_build', nice=True)
    ok = expect('obs', f'stage build of the state ALL (parent line {l_build!r}) exits 0', code == 0,
                f'{dt:.1f} s; last line {last_line(out + err)!r}; output {stem}.out/.err')
    if not ok:
        tail = (out + err).decode('utf-8', 'replace').splitlines()[-25:]
        for l in tail:
            say('    | ' + ascii(l)[1:-1][:220])
        OBS.close()
        restore_pristine()
        finish(status_before)
    sd = os.path.join(W,'stage', f'obs_{tag}')
    os.makedirs(sd)
    code, out, err, dt, stem = proc(['sh', '-c', l_audit], 'obs_parent_inventory', evidence=sd, nice=True)
    tpath = os.path.join(sd, 'plateau_terminal_sliding_kernel_axiom_audit.txt')
    transcript = open(tpath, 'rb').read()
    expect('obs', 'the parent inventory line exits 0', code == 0, f'{dt:.1f} s; {len(transcript)} B; {tpath}')
    code, pout, perr, dt, pstem = proc(['lake', 'env', 'lean', PROBE], 'obs_probe', nice=True)
    expect('obs', 'the inspection script exits 0', code == 0, f'{dt:.1f} s; output {pstem}.out')
    recs, lookups = parse_probe(pout)
    other = [l for l in pout.decode('ascii', 'replace').split('\n') if l and not l.startswith(('PROBE ', 'LOOKUP '))]
    note(f'inspection script: {len(recs)} constants selected by defining module; {len(lookups)} lookups; '
         f'{len(other)} other output lines: {other[:5]!r}')
    old = old_lines()
    old_display = {l[1:l.index("' ")] for l in old}
    expect('obs', 'the reference transcript (OLD) has 96 records, all distinct', len(old) == 96 and len(set(old)) == 96)
    prod = [r for r in recs if r['display'] in old_display]
    fix = [r for r in recs if r['display'] not in old_display]
    expect('obs', 'the inspection finds the 96 production constants (by display) and every one once',
           len(prod) == 96 and len({r['display'] for r in prod}) == 96, f'{len(prod)}')
    # the parent's transcript equals the concatenation, in toString order, of the records the probe predicts
    expected = b''.join((record_text(r['display'], r['deps_display']) + '\n').encode('utf-8')
                        for r in sorted(recs, key=lambda r: r['display']))
    expect('obs', 'the parent transcript is exactly the concatenation in toString order of "record text + LF" for '
           'every selected constant (A2/A3 confirmed by observation)', transcript == expected,
           f'{len(transcript)} vs {len(expected)} B')
    expect('obs', 'the 96 OLD lines occur in the parent transcript as complete lines, in order',
           [l for l in transcript.decode('utf-8').split('\n') if l in set(old)] == old)
    note('')
    note(f'=== {len(fix)} constants beyond the 96 production ones (sorted by Name.lt, as the probe lists them)')
    for r in fix:
        rec = (record_text(r['display'], r['deps_display']) + '\n').encode('utf-8')
        note(f'- kind {r["kind"]}; module {comps_json(r["module"])}')
        note(f'  components {comps_json(r["name"])}')
        note(f'  encoding   {r["enc"]}')
        note(f'  toString   {shown_bytes(r["display"].encode("utf-8"))}')
        note(f'  deps       {[comps_json(d) for d in r["deps"]]} displays {r["deps_display"]!r}')
        note(f'  parent record bytes ({transcript.count(rec)} occurrence(s) in the transcript): {shown_bytes(rec)}')
    note('')
    note('=== same-display pairs among the selected constants (toString byte-identical, names different)')
    by_disp = {}
    for r in recs:
        by_disp.setdefault(r['display'], []).append(r)
    pairs = [v for v in by_disp.values() if len(v) > 1]
    for v in pairs:
        note(f'- toString {shown_bytes(v[0]["display"].encode("utf-8"))}')
        for r in v:
            note(f'    components {comps_json(r["name"])} (encoding {r["enc"]})')
        note(f'    names different: {len({r["name"] for r in v}) == len(v)}; toString bytes identical: '
             f'{len({r["display"].encode("utf-8") for r in v}) == 1}')
    note('')
    note('=== lookups')
    for lk in lookups:
        note(f'- {comps_json(lk["name"])}: exists {lk["exists"]}; module {comps_json(lk["module"])}; '
             f'selected (defining module under the stage) {lk["in_stage"]}')
    code, out, err, dt, stem = proc(['sh', '-c', l_gen], 'obs_generator', nice=True)
    gen = open(os.path.join(ISO, STAGE_STATEMENTS), encoding='utf-8').read().splitlines()
    pristine_gen = open(os.path.join(PRISTINE, STAGE_STATEMENTS), encoding='utf-8').read().splitlines()
    added = [l for l in gen if l not in set(pristine_gen)]
    expect('obs', 'the statement generator exits 0 and adds exactly one #check line, the public fixture\'s',
           code == 0 and added == ['#check @PaperReview.ordinaryName'], f'{out.decode().strip()!r}; added {added!r}')
    code, out, err, dt, stem = proc(['sh', '-c', l_stmt], 'obs_statements', evidence=sd, nice=True)
    blocks = statement_blocks(os.path.join(sd, 'plateau_terminal_sliding_theorem_statements.txt'))
    old_blocks = statement_blocks(os.path.join(OLD, 'plateau_terminal_sliding_theorem_statements.txt'))
    extra = [b for b in blocks if b not in old_blocks]
    expect('obs', 'the statement line exits 0 with an empty standard error; its blocks = the 36 reference blocks '
           '(same text, same order) plus exactly one block, the public fixture\'s',
           code == 0 and err == b'' and len(old_blocks) == 36 and [b for b in blocks if b in old_blocks] == old_blocks
           and len(extra) == 1 and extra[0][0] == 'PaperReview.ordinaryName', f'{len(blocks)} blocks; stderr {err[:200]!r}')
    note('')
    note(f'=== statements: {len(blocks)} blocks; beyond the 36 reference blocks: '
         + '; '.join(shown_bytes(t.encode('utf-8')) for n, t in extra))
    for r in fix:
        say(f'  fixture {comps_json(r["name"])[:150]}  kind {r["kind"]}  deps {len(r["deps"])}', console=False)
    OBS.close()
    say(f'  observation file: {os.path.join(W,"obs", f"observation_{tag}.txt")}')
    restore_pristine()
    expect('obs', 'the pristine copy restored (switched files equal their pristine hashes; created files removed)', True)
    finish(status_before)


# ------------------------------------------------------------------------------------------- shared by the K controls
VER = OPTS.label
REPAIRED_SH = os.path.realpath(OPTS.repaired_sh)
REPAIRED_KA = os.path.realpath(OPTS.repaired_ka)
BLOCKS = os.path.join(W,'blocks')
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
    sh, ka = open(REPAIRED_SH, 'rb').read(), open(REPAIRED_KA, 'rb').read()
    say(f'  repaired files ({VER}): {REPAIRED_SH} sha256 {sha256b(sh)}; {REPAIRED_KA} sha256 {sha256b(ka)}')
    return sh, ka


def stage_cmds(script):
    lines = script.decode('utf-8').split('\n')
    audit = [l for l in lines if 'lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > ' in l]
    assert len(audit) == 1, audit
    return dict(build=script_line(script, 'lake build TurmiteLean.Highways.PlateauTerminalSliding.Terminal'),
                gen=script_line(script, 'python3 scripts/plateau_terminal_sliding/generate_plateau_terminal_sliding_statement_checks.py'),
                audit=audit[0],
                stmt=script_line(script, 'lake env lean scripts/plateau_terminal_sliding/TheoremStatements.lean > '))


def final_block(script):
    lines = script.decode('utf-8').split('\n')
    start = [i for i, l in enumerate(lines) if l == 'EVIDENCE="$EVIDENCE" python3 - <<\'PY\'']
    assert len(start) == 1, start
    end = lines.index('PY', start[0] + 1)
    return ('\n'.join(lines[start[0]:end + 1]) + '\n').encode('utf-8'), start[0] + 1, end + 1


def block_file(script, name):
    data, a, b = final_block(script)
    os.makedirs(BLOCKS, exist_ok=True)
    p = os.path.join(BLOCKS, name)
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


def parse_stream(data):
    """The controls' OWN decoder of the stream (independent of the verifier's code)."""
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


def enc_name(comps):
    return '/'.join([str(len(comps))] + [('s:' + c.encode('utf-8').hex()) if t == 's' else ('n:' + c) for t, c in comps])


def enc_record(i, r):
    return ' '.join(['D', str(i), r['enc'], str(len(r['deps_enc']))] + r['deps_enc'] + [r['text_hex']])


def build_stream(recs, n=None, trailer=None):
    n = len(recs) if n is None else n
    lines = [f'turmite-lean-kernel-identities 1 plateau_terminal_sliding {n}'] + [enc_record(i, r) for i, r in enumerate(recs)]
    if trailer is None:
        trailer = f'end {len(recs)} {sum(len(r["deps_enc"]) for r in recs)} {sum(len(bytes.fromhex(r["text_hex"])) for r in recs)}'
    lines.append(trailer)
    return ('\n'.join(lines) + '\n').encode('ascii')


def describe(r):
    return (f'components {comps_json(r["name"])}; dependencies {[comps_json(d) for d in r["deps"]]}; '
            f'text hex {r["text"].hex()}; text repr {r["text"].decode("utf-8")!r}')


def make_derived(group, name, source_dir, note, transcript=None, stream=None, others=OTHER12):
    """A derived evidence folder: the given outputs copied from a genuine run, the transcript and stream given (None
    for the stream: no stream file), DERIVED_NOTE.txt saying what it is."""
    d = os.path.join(W,'derived', group, name)
    os.makedirs(d)
    for f in others:
        shutil.copy2(os.path.join(source_dir, f), os.path.join(d, f))
    if transcript is not None:
        with open(os.path.join(d, TRANSCRIPT), 'xb') as f:
            f.write(transcript)
    if stream is not None:
        with open(os.path.join(d, STREAM), 'xb') as f:
            f.write(stream)
    with open(os.path.join(d, 'DERIVED_NOTE.txt'), 'x', encoding='utf-8') as f:
        f.write(note)
    return d


PARENT_TRECORD = re.compile(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])")
PARENT_TNAME = re.compile('(?:' + GL + '[^' + GR + ']*' + GR + r'|[^\s' + GL + '])+')


def parent_expected_reason(transcript):
    """What the parent's consumer (06fc1f00, lines 438-452) reports first for a transcript: replayed here from its own
    regular expressions (copied from the parent) to predict the rejection of P-lf, P-ls, P-gen."""
    for line in transcript.decode('utf-8').splitlines():
        rec = PARENT_TRECORD.fullmatch(line)
        if not rec:
            return 'AssertionError: V1: not one complete audit record: ' + repr(line)
        if not PARENT_TNAME.fullmatch(rec.group(1)):
            return ('AssertionError: V2: not a name as Lean prints it (white space only inside an escaped identifier): '
                    + repr(line))
    return None


# ------------------------------------------------------------------------------------------------ prodstage
def cmd_prodstage(argv):
    """prodstage (R-prod-stage): the UNCHANGED production sources, the repaired inventory with the repaired verifier's own
    stage line; the transcript against OLD, the stream (N = 96), the by-hand command without the variable, and the
    repaired and parent final blocks on OLD's twelve other outputs plus this transcript and stream."""
    tag = open_log('prodstage')
    status_before = git_status()
    rep_sh, rep_ka = load_repaired()
    parent_sh = open(PARENT_SH, 'rb').read()
    cmds = stage_cmds(rep_sh)
    say(f'  the repaired verifier\'s stage lines: {cmds!r}')
    apply_state('PRISTINE', rep_sh, rep_ka)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['build']], 'prod_stage_build', nice=True)
    expect('R-prod-stage', 'stage build of the pristine sources exits 0', code == 0, f'{dt:.1f} s; {last_line(out + err)!r}')
    sd = os.path.join(W,'stage', f'prodstage_{tag}')
    os.makedirs(sd)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['audit']], 'prod_repaired_inventory', evidence=sd, nice=True)
    expect('R-prod-stage', 'the repaired inventory line exits 0 with empty standard error', code == 0 and err == b'',
           f'{dt:.1f} s; stderr {err[:300]!r}')
    transcript = open(os.path.join(sd, TRANSCRIPT), 'rb').read()
    old = open(os.path.join(OLD, TRANSCRIPT), 'rb').read()
    expect('R-prod-stage', f'the transcript is BYTE-IDENTICAL to OLD/{TRANSCRIPT}', transcript == old,
           f'{len(transcript)} B vs {len(old)} B; sha256 {sha256b(transcript)} vs {sha256b(old)}')
    stream = open(os.path.join(sd, STREAM), 'rb').read()
    n, recs, tr = parse_stream(stream)
    ids = [r['name'] for r in recs]
    expect('R-prod-stage', 'the stream holds N = 96 records (header, records, trailer), 96 distinct identities',
           n == 96 and len(recs) == 96 and len(set(ids)) == 96 and tr[0] == 96, f'header {n}; trailer {tr}')
    expect('R-prod-stage', 'the stream\'s texts, each + LF, are the OLD transcript byte for byte',
           b''.join(r['text'] + b'\n' for r in recs) == old)
    expect('R-prod-stage', 'the 28 required target identities are among the records',
           all(target_identity(s) in set(ids) for s in TARGET_SHORT))
    expect('R-prod-stage', 'every dependency is one of the three foundation identities',
           all(d in FOUNDATION for r in recs for d in r['deps']), f'{sum(len(r["deps"]) for r in recs)} dependencies')
    expect('R-prod-stage', 'codec: every name re-encodes to its own text; the whole stream rebuilds byte for byte',
           all(enc_name(r['name']) == r['enc'] and all(enc_name(d) == e for d, e in zip(r['deps'], r['deps_enc']))
               for r in recs) and build_stream(recs) == stream)
    say(f'  stream {os.path.join(sd, STREAM)}: {len(stream)} B, sha256 {sha256b(stream)}, trailer {tr}')
    sd2 = os.path.join(W,'stage', f'prodstage_byhand_{tag}')
    os.makedirs(sd2)
    byhand = 'lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > "$EVIDENCE/' + TRANSCRIPT + '"'
    code, out, err, dt, stem = proc(['sh', '-c', byhand], 'prod_byhand_inventory', evidence=sd2, nice=True)
    t2 = open(os.path.join(sd2, TRANSCRIPT), 'rb').read()
    expect('R-prod-stage', 'the by-hand command (variable NOT set) exits 0, prints the same transcript, writes no stream',
           code == 0 and t2 == old and sorted(os.listdir(sd2)) == [TRANSCRIPT], f'{byhand!r}; {sorted(os.listdir(sd2))}')
    dd = make_derived(f'prodstage_{tag}', 'NOT_EDITED_prodstage', OLD,
                      f'NOT edited: OLD\'s twelve other outputs (docs/m2_audit_names_guard_identity_anchor_e_evidence) '
                      f'plus the transcript and stream of the real repaired inventory {sd} (production sources)\n',
                      transcript=transcript, stream=stream)
    rb = block_file(rep_sh, f'repaired_{VER}_final_block.sh')
    pb = block_file(parent_sh, 'parent_06fc1f00_final_block.sh')
    code, out, err, last, stem = run_block(rb, 'prod_repaired_block', dd)
    lines = out.decode().splitlines()
    expect('R-prod-stage', 'the repaired final block accepts it (exit 0) and prints "Kernel dependency audit passed for 96 '
           'plateau terminal-sliding declarations."', code == 0 and
           'Kernel dependency audit passed for 96 plateau terminal-sliding declarations.' in lines, f'exit {code}; {last!r}')
    code, out, err, last, stem = run_block(pb, 'prod_parent_block', dd)
    expect('R-prod-stage', 'the parent final block accepts the same folder (exit 0, 96 declarations)', code == 0 and
           'Kernel dependency audit passed for 96 plateau terminal-sliding declarations.' in out.decode().splitlines(),
           f'exit {code}; {last!r}')
    restore_pristine()
    finish(status_before)


# ------------------------------------------------------------------------------------------------ stageall
def cmd_stageall(argv):
    """stageall (a stage-level pre-check of R-all): the state ALL with the repaired inventory; the stream against the
    inspection script's constants; the repaired and parent final blocks on OLD's twelve other outputs plus this
    transcript and stream."""
    tag = open_log('stageall')
    status_before = git_status()
    rep_sh, rep_ka = load_repaired()
    parent_sh = open(PARENT_SH, 'rb').read()
    cmds = stage_cmds(rep_sh)
    apply_state('ALL', rep_sh, rep_ka, probe=True)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['build']], 'all_stage_build', nice=True)
    expect('stage-ALL', 'stage build exits 0', code == 0, f'{dt:.1f} s')
    sd = os.path.join(W,'stage', f'stageall_{tag}')
    os.makedirs(sd)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['audit']], 'all_repaired_inventory', evidence=sd, nice=True)
    expect('stage-ALL', 'the repaired inventory line exits 0 with empty standard error', code == 0 and err == b'',
           f'{dt:.1f} s; stderr {err[:300]!r}')
    code, pout, perr, dt, pstem = proc(['lake', 'env', 'lean', PROBE], 'all_probe', nice=True)
    probe, lookups = parse_probe(pout)
    check_stream_against_probe('stage-ALL', sd, probe)
    dd = make_derived(f'stageall_{tag}', 'NOT_EDITED_stageall', OLD,
                      f'NOT edited: OLD\'s twelve other outputs plus the transcript and stream of the real repaired '
                      f'inventory {sd} (state ALL)\n',
                      transcript=open(os.path.join(sd, TRANSCRIPT), 'rb').read(),
                      stream=open(os.path.join(sd, STREAM), 'rb').read())
    rb = block_file(rep_sh, f'repaired_{VER}_final_block.sh')
    pb = block_file(parent_sh, 'parent_06fc1f00_final_block.sh')
    code, out, err, last, stem = run_block(rb, 'all_repaired_block', dd)
    want = f'Kernel dependency audit passed for {len(probe)} plateau terminal-sliding declarations.'
    expect('stage-ALL', f'the repaired final block accepts it: exit 0 and "{want}"', code == 0 and want in out.decode().splitlines(),
           f'exit {code}; {last!r}')
    code, out, err, last, stem = run_block(pb, 'all_parent_block', dd)
    say(f'  OBSERVE the parent final block on the same folder: exit {code}; last line of standard error {last[:400]!r}')
    restore_pristine()
    finish(status_before)


def check_stream_against_probe(cid, sd, probe):
    """The stream and transcript of a real repaired inventory against the inspection script's constants."""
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
    expect(cid, 'each record\'s text and dependencies are those the inspection script derives for that identity',
           texts_ok)
    expect(cid, 'the transcript is the records\' texts in stream order, each + LF, byte for byte',
           transcript == b''.join(r['text'] + b'\n' for r in recs))
    old = old_lines()
    old_set = set(old)
    prod = [r for r in recs if r['text'].decode('utf-8') in old_set]
    expect(cid, 'the production records (texts in OLD) are the 96 OLD records, same text, same order',
           [r['text'].decode('utf-8') for r in prod] == old, f'{len(prod)}')
    fix = [r for r in recs if r['text'].decode('utf-8') not in old_set]
    say(f'  {cid}: the {len(fix)} records beyond the 96 production records:', console=False)
    for r in fix:
        say('    ' + describe(r), console=False)
    pairs = {}
    for r in recs:
        pairs.setdefault(r['text'], []).append(r['name'])
    same = [v for v in pairs.values() if len(v) > 1]
    expect(cid, f'same-display pairs survive as separate identities: {len(same)} texts carried by two different '
           'identities each', len(same) == 3 and all(len(set(v)) == len(v) == 2 for v in same))
    digits = [r['name'] for r in recs if len(r['name']) >= 4 and r['name'][3] == ('s', 'reviewDigits')]
    expect(cid, 'the numeric component 7 and the string component "7" under TurmiteLean.Highways.PlateauTerminalSliding.'
           'reviewDigits are two identities', sorted(c[-1] for c in digits) == [('n', '7'), ('s', '7')],
           f'{[comps_json(x) for x in digits]}')
    foreign = (('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauTerminalSliding'), ('s', 'review_foreign'))
    expect(cid, 'NO identity for the imported review_foreign (defined outside the target modules)', foreign not in set(ids))
    return n, recs, tr, transcript, stream


# ------------------------------------------------------------------------------------------------ parent
def cmd_parent(argv):
    """parent P-lf|P-ls|P-gen: one awkward fixture, the parent's stage build and inventory, and the parent's own final
    check block (extracted byte for byte) on OLD's twelve other outputs plus the real transcript."""
    label = argv[0]
    assert label in ('P-lf', 'P-ls', 'P-gen'), label
    tag = open_log('parent_' + label)
    status_before = git_status()
    parent_sh = open(PARENT_SH, 'rb').read()
    cmds = stage_cmds(parent_sh)
    apply_state(label, parent_sh, open(PARENT_KA, 'rb').read())
    code, out, err, dt, stem = proc(['sh', '-c', cmds['build']], f'{label}_stage_build', nice=True)
    expect(label, 'stage build exits 0', code == 0, f'{dt:.1f} s')
    sd = os.path.join(W,'stage', f'{label}_{tag}')
    os.makedirs(sd)
    code, out, err, dt, stem = proc(['sh', '-c', cmds['audit']], f'{label}_parent_inventory', evidence=sd, nice=True)
    transcript = open(os.path.join(sd, TRANSCRIPT), 'rb').read()
    expect(label, 'the parent inventory line exits 0', code == 0, f'{dt:.1f} s; {len(transcript)} B')
    old = open(os.path.join(OLD, TRANSCRIPT), 'rb').read()
    segs = transcript.split(b'\n')
    oldset = set(old.split(b'\n'))
    new = [s for s in segs if s not in oldset]
    say(f'  {label}: LF-separated segments of the transcript that are not OLD lines ({len(new)}):')
    for s in new:
        say(f'    {shown_bytes(s)}', console=False)
        say(f'    repr {s.decode("utf-8")!r}')
    dd = make_derived(f'{label}_{tag}', f'{label}_NOT_EDITED_real_inventory', OLD,
                      f'NOT edited: OLD\'s twelve other outputs plus the transcript printed by the real parent inventory '
                      f'of the state {label} ({sd})\n', transcript=transcript)
    pb = block_file(parent_sh, 'parent_06fc1f00_final_block.sh')
    code, out, err, last, stem = run_block(pb, f'{label}_parent_block', dd)
    want = parent_expected_reason(transcript)
    say(f'  {label}: parent final block exit {code}; last line of standard error: {last!r}')
    expect(label, f'the parent (06fc1f00) rejects the genuine declaration, with the reason its own rules predict',
           code != 0 and want is not None and last == want and 'verify_parity: PASS' not in out.decode(),
           f'predicted {want!r}')
    restore_pristine()
    finish(status_before)


# ------------------------------------------------------------------------------------------------ full runs
FULL = {'R-all': 'ALL', 'X-forbidden': 'X-forbidden', 'X-axiom': 'X-axiom', 'X-missing': 'X-missing'}


def cmd_full(argv):
    """full R-all|X-forbidden|X-axiom|X-missing: ONE full run of the repaired entry point in the copy (the repaired
    verifier and inventory installed), then the checks of that control (R-all also runs the inspection script)."""
    label = argv[0]
    assert label in FULL, label
    tag = open_log('full_' + label)
    status_before = git_status()
    rep_sh, rep_ka = load_repaired()
    apply_state(FULL[label], verifier=rep_sh, kernel_audit=rep_ka, probe=(label == 'R-all'))
    ev = 'docs/kie_' + label.lower().replace('-', '_') + '_' + tag[:15].lower() + '_evidence'
    E = os.path.join(ISO, ev)
    assert not os.path.lexists(E)
    t0 = stamp()
    code, out, err, dt, stem = proc(['sh', os.path.join(ISO, VERIFIER)], f'{label}_full_run', evidence=ev, nice=True)
    say(f'  FULL RUN {label}: started {t0}, {dt:.1f} s, exit {code}; last line of standard output {last_line(out)!r}; '
        f'last line of standard error {last_line(err)[:500]!r}; output {stem}.out/.err; EVIDENCE={ev}')
    present = [f for f in OUTPUTS + [STREAM] if os.path.exists(os.path.join(E, f))]
    say(f'  outputs present: {len(present)} of 14: missing {[f for f in OUTPUTS + [STREAM] if f not in present]}')
    stage = [l for l in out.decode('utf-8', 'replace').splitlines() if 'plateau terminal-sliding' in l]
    say(f'  terminal-sliding lines printed: {stage!r}')
    if label == 'R-all':
        expect(label, 'the full run exits 0 and its last line is "verify_parity: PASS"',
               code == 0 and last_line(out) == 'verify_parity: PASS', f'{dt:.1f} s')
        expect(label, 'all thirteen historical outputs and the new stream were written', len(present) == 14)
        code2, pout, perr, dt2, pstem = proc(['lake', 'env', 'lean', PROBE], 'R-all_probe', nice=True)
        probe, lookups = parse_probe(pout)
        expect(label, 'the inspection script exits 0', code2 == 0, f'{len(probe)} constants')
        n, recs, tr, transcript, stream = check_stream_against_probe(label, E, probe)
        expect(label, f'the stage printed its two lines; the count line names N = {n}', len(stage) == 2 and stage[1] ==
               f'Kernel dependency audit passed for {n} plateau terminal-sliding declarations.')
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
               code != 0 and b'verify_parity: PASS' not in out)
        if label == 'X-forbidden':
            last = last_line(err)
            expect(label, 'all thirteen outputs and the stream were written (the run reached the final block)',
                   len(present) == 14)
            n, recs, tr = parse_stream(open(os.path.join(E, STREAM), 'rb').read())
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
                   'the run stopped at the inventory', bool(hits) and hits[-1].endswith(
                       'Unproved project declaration: TurmiteLean.Highways.PlateauTerminalSliding.review_stage_axiom')
                   and STREAM not in present and STATEMENTS not in present, f'exit {code}')
        else:
            last = last_line(err)
            want = 'AssertionError: V4: required target missing from the audit: TurmiteLean.Highways.PlateauTerminalSliding.terminal_sliding'
            expect(label, 'all thirteen outputs and the stream were written', len(present) == 14)
            expect(label, f'the failure is V4: {want!r}', last == want, f'{last[:300]!r}')
    restore_pristine()
    finish(status_before)


# ------------------------------------------------------------------------------------------------ evidence
def find_one(prefix):
    hits = sorted(n for n in os.listdir(os.path.join(ISO, 'docs')) if n.startswith(prefix) and n.endswith('_evidence'))
    assert len(hits) == 1, (prefix, hits)
    return os.path.join(ISO, 'docs', hits[0])


def slug(s):
    return re.sub(r'[^A-Za-z0-9]+', '_', s).strip('_')[:60]


def cmd_evidence(argv):
    """evidence (X-evidence): LABELLED derived copies of the genuine R-all transcript and stream (and of the genuine
    X-forbidden and R-prod-stage outputs), each through the repaired final block; the transcript damages also through the
    parent's block. The copy is in its pristine state with the repaired inventory script in place (the blocks scan it)."""
    tag = open_log('evidence')
    status_before = git_status()
    rep_sh, rep_ka = load_repaired()
    parent_sh = open(PARENT_SH, 'rb').read()
    apply_state('PRISTINE', rep_sh, rep_ka)
    rb = block_file(rep_sh, f'repaired_{VER}_final_block.sh')
    pb = block_file(parent_sh, 'parent_06fc1f00_final_block.sh')
    RA = find_one('kie_r_all_')
    XF = find_one('kie_x_forbidden_')
    PS = sorted(os.path.join(W,'stage', n) for n in os.listdir(os.path.join(W,'stage')) if n.startswith('prodstage_2'))[-1]
    T = open(os.path.join(RA, TRANSCRIPT), 'rb').read()
    S = open(os.path.join(RA, STREAM), 'rb').read()
    n, G, tr = parse_stream(S)
    say(f'  genuine R-all evidence {RA}: transcript sha256 {sha256b(T)}, stream sha256 {sha256b(S)}, N = {n}')
    group = f'evidence_{tag}'
    results = []

    def clone(rs=None):
        return [dict(r, deps_enc=list(r['deps_enc']), deps=list(r['deps'])) for r in (G if rs is None else rs)]

    def tx(rs):
        return b''.join(r['text'] + b'\n' for r in rs)

    def idx(pred, what):
        hits = [i for i, r in enumerate(G) if pred(r)]
        assert hits, what
        return hits[0]

    i_lf = idx(lambda r: r['name'][-1] == ('s', 'review line' + LF + 'feed'), 'F-lf')
    i_pub = idx(lambda r: r['name'] == (('s', 'PaperReview'), ('s', 'ordinaryName')), 'F-pub')
    i_ts = idx(lambda r: r['name'] == target_identity('terminal_sliding'), 'terminal_sliding')
    i_d2 = idx(lambda r: len(r['deps']) == 2 and r['deps'][0] != r['deps'][1], 'two dependencies')
    i_cc = idx(lambda r: (('s', 'Classical'), ('s', 'choice')) in r['deps'], 'Classical.choice')
    i_d0 = idx(lambda r: not r['deps'] and len(r['name']) == 4 and r['name'][3][1] not in TARGET_SHORT, 'd = 0')
    i_num = idx(lambda r: r['name'][-1] == ('n', '7') and len(r['name']) == 5, 'F-num numeric')
    k = idx(lambda r: len(r['name']) == 4 and r['name'][3][1] not in TARGET_SHORT and r['name'][0] == ('s', 'TurmiteLean')
            and len(r['deps']) > 0, 'an ordinary production record')
    j_swap = next(j for j in range(len(G) - 1) if G[j]['text'] != G[j + 1]['text'])
    lines = S.split(b'\n')   # lines[0] header, lines[1..n] records, lines[n+1] trailer, lines[n+2] == b''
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
        # (id, what, intended check, transcript bytes, stream bytes or None (absent), expected start of the last line)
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
         build_stream(clone()[:k] + clone()[k + 1:]), V5),
        ('S2', f'stream with a record duplicated (record {k}, nothing adjusted)', 'V1 (record count)', T,
         lines_join(lines[:2 + k] + [lines[1 + k]] + lines[2 + k:]), 'AssertionError: V1: the stream holds '),
        ('S2b', f'stream with a record duplicated (record {k}; indices, header and trailer adjusted)', 'V2', T,
         build_stream(clone()[:k + 1] + [clone()[k]] + clone()[k + 1:]), 'AssertionError: V2: the declaration identity'),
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
         field_edit(k, -1, lambda x: x.upper()) if False else rec_line(k, lambda line: ' '.join(line.split(' ')[:-1] + [line.split(' ')[-1].upper()])),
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
         'V6', T, build_stream([dict(r, deps_enc=[], deps=[]) if i == i_d2 else r for i, r in enumerate(clone())]),
         f'AssertionError: V6: the text of record {i_d2}'),
        ('S20b', f'stream whose dependency fields disagree with the status text (record {i_d0}: d 0 -> 1, propext; trailer '
         'adjusted)', 'V6', T, build_stream([dict(r, deps_enc=[enc_name((('s', 'propext'),))], deps=[(('s', 'propext'),)])
                                             if i == i_d0 else r for i, r in enumerate(clone())]),
         f'AssertionError: V6: the text of record {i_d0}'),
        ('S21', 'a required target\'s record (terminal_sliding) removed from BOTH files (stream adjusted)', 'V4',
         tx(G[:i_ts] + G[i_ts + 1:]), build_stream(clone()[:i_ts] + clone()[i_ts + 1:]),
         'AssertionError: V4: required target missing from the audit: TurmiteLean.Highways.PlateauTerminalSliding.terminal_sliding'),
        ('S22', 'stream file empty (0 bytes)', 'V1 (LF-terminated)', T, b'',
         'AssertionError: V1: the identity stream does not end with an LF'),
        ('S23', 'stream with N = 0 (header and trailer only) and an empty transcript', 'V1 (nonempty inventory)', b'',
         b'turmite-lean-kernel-identities 1 plateau_terminal_sliding 0\nend 0 0 0\n',
         'AssertionError: V1: Empty plateau terminal-sliding kernel dependency audit'),
        ('S24', 'stream file missing', 'V1 (stream written)', T, None, 'AssertionError: V1: the identity stream '),
    ]
    say('')
    say('=== control: the NOT-edited genuine R-all folder through the repaired block')
    d0 = make_derived(group, 'R-all_NOT_EDITED', RA, f'NOT edited: a byte copy of the genuine R-all outputs {RA}\n',
                      transcript=T, stream=S)
    code, out, err, last, stem = run_block(rb, 'R-all_not_edited_repaired_block', d0)
    expect('X-evidence', f'the repaired block accepts the NOT-edited genuine R-all folder (exit 0, N = {n})', code == 0 and
           f'Kernel dependency audit passed for {n} plateau terminal-sliding declarations.' in out.decode().splitlines(),
           f'exit {code}')
    say('')
    say('=== LABELLED derived copies of the genuine R-all output')
    src_note = (f'source: the genuine R-all run {RA} (transcript sha256 {sha256b(T)}, stream sha256 {sha256b(S)}); the '
                'twelve other outputs are byte copies of that run\'s\n')
    for vid, what, check, tbytes, sbytes, want in variants:
        d = make_derived(group, f'{vid}_DERIVED_{slug(what)}', RA, src_note + f'LABELLED DERIVED COPY ({vid}): {what}; '
                         f'intended check {check}\n', transcript=tbytes, stream=sbytes)
        code, out, err, last, stem = run_block(rb, f'{vid}_repaired_block', d)
        ok = code != 0 and last.startswith(want)
        expect(vid, f'{what}: rejected by the repaired block, {check}', ok, f'exit {code}; last line {last[:260]!r}')
        row = dict(id=vid, what=what, intended=check, folder=d, repaired_exit=code, repaired_last=last, met=ok)
        if vid.startswith('T'):
            code, out, err, plast, stem = run_block(pb, f'{vid}_parent_block', d)
            row.update(parent_exit=code, parent_last=plast)
            say(f'  OBSERVE {vid}: the PARENT block: exit {code}; ' + (
                'ACCEPTS' if code == 0 else f'rejects: {plast[:220]!r}'))
        results.append(row)
    say('')
    say('=== production-only (unmasked) transcript damages: R-prod-stage\'s genuine transcript and stream, OLD\'s twelve')
    PT = open(os.path.join(PS, TRANSCRIPT), 'rb').read()
    PSB = open(os.path.join(PS, STREAM), 'rb').read()
    pn, PG, ptr = parse_stream(PSB)
    pk = next(i for i, r in enumerate(PG) if r['name'][-1][1] not in TARGET_SHORT and i not in (0, len(PG) - 1))
    plast_rec = len(PG) - 1
    disp = PG[pk]['text'].decode('utf-8')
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
    say(f'  record {pk} of the production stream: {disp!r}')
    for vid, what, tbytes in uvars:
        d = make_derived(group, f'{vid}_DERIVED_{slug(what)}', OLD,
                         f'source: R-prod-stage {PS} (genuine transcript and stream of the production sources) and OLD\'s '
                         f'twelve other outputs\nLABELLED DERIVED COPY ({vid}): {what}\n', transcript=tbytes, stream=PSB)
        code, out, err, plast, stem = run_block(pb, f'{vid}_parent_block', d)
        say(f'  OBSERVE {vid} ({what}): the PARENT block: exit {code}; ' + (
            f'ACCEPTS ({[l for l in out.decode().splitlines() if "terminal-sliding declarations" in l]!r})' if code == 0
            else f'rejects: {plast[:220]!r}'))
        code, out, err, last, stem = run_block(rb, f'{vid}_repaired_block', d)
        ok = code != 0 and last.startswith(V5)
        expect(vid, f'{what}: rejected by the repaired block, V5', ok, f'exit {code}; last line {last[:200]!r}')
        results.append(dict(id=vid, what=what, intended='V5', folder=d, parent_exit=code, repaired_last=last, met=ok))
    say('')
    say('=== X-forbidden-b: the genuine X-forbidden output with the PaperReview.ordinaryName record removed from both files')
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
    want = f'AssertionError: V3: record {xlf} depends on an identity outside propext, Classical.choice and Quot.sound: ' + repr(XG2[xlf]['text'].decode('utf-8'))
    expect('X-forbidden-b', 'the repaired block rejects the line-feed theorem itself for its forbidden dependency (V3)',
           code != 0 and last == want, f'last line {last[:300]!r}')
    with open(os.path.join(W,'derived', group, 'results.json'), 'x', encoding='utf-8') as f:
        json.dump(results, f, indent=1, ensure_ascii=True)
    restore_pristine()
    finish(status_before)


# ------------------------------------------------------------------------------------------------ codec
def cmd_codec(argv):
    """codec: the encoder/decoder property over the genuine R-all and R-prod-stage streams: every name decoded by the
    controls' own decoder and re-encoded gives the identical text; the whole stream rebuilt from the decoded records
    is byte-identical; the decoded identities written as JSON (strings ensure_ascii, numbers as numbers)."""
    tag = open_log('codec')
    status_before = git_status()
    RA = find_one('kie_r_all_')
    PS = sorted(os.path.join(W,'stage', nm) for nm in os.listdir(os.path.join(W,'stage')) if nm.startswith('prodstage_2'))[-1]
    out_path = os.path.join(W,'codec', f'codec_{tag}.txt')
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    OUT = open(out_path, 'x', encoding='utf-8')
    for label, folder in (('R-all', RA), ('R-prod-stage', PS)):
        S = open(os.path.join(folder, STREAM), 'rb').read()
        n, recs, tr = parse_stream(S)
        names = [(r['enc'], r['name']) for r in recs] + [(e, d) for r in recs for e, d in zip(r['deps_enc'], r['deps'])]
        bad = [e for e, c in names if enc_name(c) != e]
        hexbad = [r['text_hex'] for r in recs if r['text'].hex() != r['text_hex']]
        expect('codec', f'{label}: {len(names)} encoded names (declarations and dependencies) decode and re-encode to the '
               f'identical text; {len(recs)} texts re-encode identically; the stream rebuilds byte for byte',
               not bad and not hexbad and build_stream(recs) == S, f'{len(bad)} names and {len(hexbad)} texts differ')
        OUT.write(f'=== {label}: {folder}/{STREAM} (sha256 {sha256b(S)}), N = {n}, trailer {tr}\n')
        for i, r in enumerate(recs):
            OUT.write(f'{i} {comps_json(r["name"])} deps {[comps_json(d) for d in r["deps"]]} text {r["text"].decode("utf-8")!r}\n')
    S = open(os.path.join(RA, STREAM), 'rb').read()
    n, recs, tr = parse_stream(S)
    digits = [r for r in recs if len(r['name']) == 5 and r['name'][3] == ('s', 'reviewDigits')]
    hidden = [r for r in recs if len(r['name']) == 6 and r['name'][3] == ('s', 'reviewHidden')]
    for r in digits + hidden:
        say(f'  {r["enc"]}  ->  {comps_json(r["name"])}  ->  {enc_name(r["name"])}', console=False)
    expect('codec', 'reviewDigits: the numeric 7 (n:7) and the string "7" (s:37) decode to different identities and '
           're-encode to their own texts', len(digits) == 2 and digits[0]['name'] != digits[1]['name']
           and {r['enc'].split('/')[-1] for r in digits} == {'n:7', 's:37'}
           and all(enc_name(r['name']) == r['enc'] for r in digits), f'{[r["enc"].split("/")[-1] for r in digits]}')
    expect('codec', 'reviewHidden (same display, the numeric 7 against the string "7"): two identities, each '
           're-encoding to its own text, their texts byte-identical', len(hidden) == 2 and hidden[0]['name'] != hidden[1]['name']
           and hidden[0]['text'] == hidden[1]['text'] and all(enc_name(r['name']) == r['enc'] for r in hidden))
    OUT.close()
    say(f'  decoded identities written to {out_path}')
    finish(status_before)


# ------------------------------------------------------------------------------------------------ parentfull
def cmd_parentfull(argv):
    """parentfull P-lf|P-ls|P-gen: ONE full run of the PARENT entry point (the parent verifier and the parent inventory
    script installed in the copy) on the state with one awkward fixture: it must end non-zero, without
    "verify_parity: PASS", its last line of standard error the reason that the parent's own rules (lines 438-452 of
    06fc1f00, replayed here) predict for the transcript the run itself wrote."""
    label = argv[0]
    assert label in ('P-lf', 'P-ls', 'P-gen'), label
    tag = open_log('parentfull_' + label)
    status_before = git_status()
    parent_sh, parent_ka = open(PARENT_SH, 'rb').read(), open(PARENT_KA, 'rb').read()
    say(f'  parent files: {PARENT_SH} sha256 {sha256b(parent_sh)}; {PARENT_KA} sha256 {sha256b(parent_ka)}')
    apply_state(label, parent_sh, parent_ka)
    ran_parent = sha256(os.path.join(ISO, VERIFIER)) == sha256b(parent_sh) and sha256(os.path.join(ISO, STAGE_KA)) == sha256b(parent_ka)
    ev = 'docs/kie_parentfull_' + label.lower().replace('-', '_') + '_' + tag[:15].lower() + '_evidence'
    E = os.path.join(ISO, ev)
    assert not os.path.lexists(E)
    t0 = stamp()
    code, out, err, dt, stem = proc(['sh', os.path.join(ISO, VERIFIER)], f'{label}_parent_full_run', evidence=ev, nice=True)
    last = last_line(err)
    say(f'  FULL PARENT RUN {label}: started {t0}, {dt:.1f} s, exit {code}; last line of standard output {last_line(out)!r}; '
        f'last line of standard error {last[:500]!r}; output {stem}.out/.err; EVIDENCE={ev}')
    present = [f for f in OUTPUTS if os.path.exists(os.path.join(E, f))]
    say(f'  outputs present: {len(present)} of 13; missing {[f for f in OUTPUTS if f not in present]}')
    expect(label, 'the copy ran the PARENT pair (its verifier and inventory script have the parent\'s sha256)', ran_parent)
    expect(label, 'the parent entry point ends non-zero and never prints "verify_parity: PASS"',
           code != 0 and b'verify_parity: PASS' not in out, f'exit {code}')
    expect(label, 'all thirteen outputs were written (the run reached the final check block)', len(present) == 13)
    transcript = open(os.path.join(E, TRANSCRIPT), 'rb').read() if TRANSCRIPT in present else b''
    want = parent_expected_reason(transcript)
    expect(label, 'its last line of standard error is the reason that the parent\'s own rules predict for its transcript',
           want is not None and last == want, f'predicted {want!r}')
    restore_pristine()
    finish(status_before)


SUBCOMMANDS = {'build': cmd_build, 'observe': cmd_observe, 'prodstage': cmd_prodstage, 'stageall': cmd_stageall,
               'parent': cmd_parent, 'parentfull': cmd_parentfull, 'full': cmd_full, 'evidence': cmd_evidence,
               'codec': cmd_codec}

if __name__ == '__main__':
    assert OPTS.subcommand in SUBCOMMANDS, f'usage: kie_audit_r2.py [OPTIONS] {"|".join(SUBCOMMANDS)} [ARG]'
    SUBCOMMANDS[OPTS.subcommand]([OPTS.arg] if OPTS.arg else [])
